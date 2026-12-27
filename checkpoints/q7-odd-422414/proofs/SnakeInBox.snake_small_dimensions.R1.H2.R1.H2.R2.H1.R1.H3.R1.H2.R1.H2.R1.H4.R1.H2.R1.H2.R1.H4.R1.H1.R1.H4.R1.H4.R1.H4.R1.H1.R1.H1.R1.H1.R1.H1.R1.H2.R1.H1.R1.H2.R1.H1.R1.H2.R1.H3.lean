import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 15101206673) (lf 66528306077785)) (node (node (lf 3154239499) (lf 15033213024) (lf 3154239499) (lf 3154239499)) (lf 4094074931) (lf 66526426882121) (lf 3227941)) (node (lf 14429642887) (lf 103366643826858) (lf 121510733389981) (lf 3539291)) (node (lf 53328528777241) (lf 5973352521) (lf 136904835670185) (lf 9664503824))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 7674638247921714299016) (lf 16913309820) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 136903762043033) (lf 3359031)) (node (lf 7969822186296669536392) (lf 8389107757) (lf 6510338135) (lf 3228009)) (node (lf 1859747) (lf 6107537483) (lf 16980484301) (lf 123155503644696))) (node (node (node (lf 900812294115631238) (lf 15369453626) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288719405) (lf 7852499029) (lf 139104060407996)) (node (lf 12013723795) (lf 31339772813337) (lf 51133398278171) (lf 3473729)) (node (lf 120407060603019) (lf 3825606689) (lf 15101296856) (lf 3424627)) (node (lf 30239724199943) (lf 5436448781) (lf 63228563054643) (lf 123155772080156))) (node (node (node (lf 13624369291) (lf 123159664394326) (lf 13624369291) (lf 13624369291)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 3350935)) (node (lf 47832446984211) (lf 136901614182553) (lf 68725987057755) (lf 3457359)) (node (lf 121506572230797) (lf 1876181) (lf 1941733) (lf 3359103)) (node (lf 7046897705) (lf 1504253957957566478) (lf 68727597867061) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 548910) (lf 1204363) (lf 1204363)) (lf 102266058326154) (lf 63227757764691) (lf 13872528070710125199448)) (node (node (lf 79174434898054) (lf 133055940280416) (lf 79174434898054) (lf 79174434898054)) (lf 7852204085) (lf 53332287332377) (lf 3162407)) (node (lf 1253401) (lf 102816283967642) (lf 139103322218701) (lf 3408225)) (node (lf 2214797329) (lf 99135754527527676485877768) (lf 59930564976683) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 133605092909203) (lf 68727329366109)) (node (node (lf 1204243) (lf 16912449638) (lf 1204243) (lf 1204243)) (lf 1396146674501730326) (lf 136904298930377) (lf 3506487)) (node (lf 50029725442067) (lf 139100906021045) (lf 778327) (lf 3391851)) (node (lf 1482915) (lf 7181262859) (lf 1135037413527748780) (lf 10201415704))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 11879686289) (lf 14295916693) (lf 8658067577)) (node (lf 14161436819) (lf 66524279136281) (lf 12765570287955624935450) (lf 3178821)) (node (lf 12550627467) (lf 1441222253529661472) (lf 1859683) (lf 3277173)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 1666395090623021106) (lf 10469851164))) (node (node (node (lf 112709673787531) (lf 14362165334) (lf 112709673787531) (lf 112709673787531)) (lf 133602945179827) (lf 972895731106496662) (lf 3547567)) (node (lf 10268893331) (lf 1531963) (lf 53332555767837) (lf 3293523)) (node (lf 990895282651873420) (lf 6912811079) (lf 56631493189671) (lf 3473791)) (node (lf 12416589993) (lf 6510223437) (lf 139104933028083) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 827438) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 44533509529617) (lf 1876070) (lf 44533509529617) (lf 44533509529617)) (lf 12148170901) (lf 123709622509781) (lf 3408175)) (node (lf 101715094462601) (lf 4094124061) (lf 139103053652125) (lf 3539297)) (node (lf 1335331) (lf 13490512009) (lf 1630362445917274154) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 133053121708086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 1089988771796639890) (lf 14020102025498824769596)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 828762948696850582) (lf 9150593986187843240136) (lf 3473723)) (node (lf 10404224881745549475850) (lf 139100905971869) (lf 53332555735073) (lf 3539307)) (node (lf 1482925) (lf 13691871370) (lf 1908945) (lf 10469269532))) (node (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (lf 32439284441139) (lf 16443482325) (lf 1056889)) (node (lf 117108525703317) (lf 8120639529) (lf 120960977617098) (lf 3293509)) (node (lf 120409073868939) (lf 680003) (lf 15302680738) (lf 3375481)) (node (lf 100066766635142) (lf 15906611405) (lf 134156727763122) (lf 376867))) (node (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (lf 133602945163411) (lf 118211594469526) (lf 3490065)) (node (lf 14429659287) (lf 1414163272303001642) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 10335993998) (lf 6912794631) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 8560118009301034123400) (lf 6510223377) (lf 139104664576181) (lf 835619)))) (node (node (node (node (lf 2617368583) (lf 16241279022) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 114908697059469) (lf 16242221170) (lf 114908697059469) (lf 114908697059469)) (lf 16443187381) (lf 136904298930391) (lf 3522863)) (node (lf 119309428007049) (lf 68723570860061) (lf 9298167940976811278492) (lf 3424615)) (node (lf 811043) (lf 15638143177) (lf 68726792478765) (lf 102264782405656))) (node (node (node (lf 110510650499207) (lf 117660227125306) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417102) (lf 6241820755) (lf 139104127525053)) (node (lf 10403094675) (lf 101167352037526) (lf 9150593986187843141784) (lf 3350935)) (node (lf 12550643867) (lf 1135011022027194524) (lf 106390194929471084095471648) (lf 3342701)) (node (lf 1368103) (lf 6241755211) (lf 129757943038128) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 16241279043) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 1761367) (lf 3227907)) (node (lf 30238247673875) (lf 101717107875993) (lf 120410617757850) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 893029) (lf 3219847)) (node (lf 2751782921) (lf 5436432455) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 918828891648401546) (lf 14630600794) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929043885775664726162) (lf 48934106603545) (lf 3293467)) (node (lf 12282159251) (lf 103916399648939) (lf 123709890977949) (lf 3359067)) (node (lf 1228942) (lf 1646665) (lf 13282128667113555558440) (lf 102264245534736)) (node (lf 58827831877675) (lf 14027432081) (lf 9150688575524852891828) (lf 16241279011))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 1008921229187940496) (lf 66528306077753)) (node (node (lf 3154239495) (lf 15369764960) (lf 3154239495) (lf 3154239495)) (lf 7852171315) (lf 48934106505241) (lf 3260709)) (node (lf 14429905047) (lf 103366643826842) (lf 139103053766813) (lf 3244381)) (node (lf 2214830097) (lf 7047094345) (lf 1117020815994978472) (lf 15369109520))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 133605361361107) (lf 2072701)) (node (node (lf 936845489248256140) (lf 868454) (lf 936845489248256140) (lf 936845489248256140)) (lf 31339772698647) (lf 136904298930389) (lf 3408183)) (node (lf 972878684850667656) (lf 8389107741) (lf 794719) (lf 3309929)) (node (lf 10773348927599370633250) (lf 7181279307) (lf 16980484269) (lf 10201374744))) (node (node (node (lf 900812294652502150) (lf 12483084346) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719401) (lf 14564368595) (lf 1139544861982818492)) (node (lf 14161207443) (lf 3825655849) (lf 51133398212635) (lf 3506497)) (node (lf 120409073885339) (lf 1441184869865881632) (lf 15101296848) (lf 3473779)) (node (lf 56628540203047) (lf 7315628109) (lf 1666395641519816786) (lf 10469810204))) (node (node (node (lf 13624500363) (lf 14362124374) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3449251)) (node (lf 47832446984199) (lf 833265998702641304) (lf 53332555816989) (lf 3490127)) (node (lf 846763051944411276) (lf 125358554317000) (lf 2007269) (lf 3383707)) (node (lf 11879653543) (lf 1504253957957533710) (lf 112434528969722038816768052) (lf 14630469667)))) (node (node (node (node (lf 1335435) (lf 14362001454) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 63228026200147) (lf 13872528070710125199416)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 66526963769417) (lf 3211559)) (node (lf 48930482233367) (lf 1548349) (lf 123709890863261) (lf 3440993)) (node (lf 53328528744465) (lf 14027399367) (lf 58830516477995) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 133605361344659) (lf 68727329235005)) (node (node (lf 1812127763) (lf 16241279082) (lf 1812127763) (lf 1812127763)) (lf 1396146124410372118) (lf 123709622395033) (lf 3522871)) (node (lf 50031738724379) (lf 103916399599773) (lf 1843297) (lf 3441003)) (node (lf 1417385) (lf 58829979607051) (lf 1941737) (lf 133051108442136))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 11879653521) (lf 14832836821) (lf 8658067553)) (node (lf 7748434236364146507923) (lf 3825639449) (lf 12765570287405265141786) (lf 3195205)) (node (lf 14698111115) (lf 1441222253261226016) (lf 63229100089443) (lf 3309941)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 134706483585203) (lf 133051376877596))) (node (node (node (lf 95118293049483) (lf 133055269191766) (lf 95118293049483) (lf 95118293049483)) (lf 133603213615283) (lf 118761685926038) (lf 3383707)) (node (lf 118207768879251) (lf 33539064487979) (lf 68725987057741) (lf 3342675)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1612345848116297798) (lf 3506559)) (node (lf 11879653513) (lf 5436448785) (lf 136905641320661) (lf 1876003)))) (node (node (node (node (lf 1006706695) (lf 1876014) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 63227757748243) (lf 136905641238713)) (node (node (lf 82209907429036952849072140) (lf 868453) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16443154611) (lf 136903762043093) (lf 3440943)) (node (lf 119307280507017) (lf 8389107771) (lf 9298167940976811344076) (lf 3162467)) (node (lf 319523) (lf 14564335817) (lf 1630361895557480490) (lf 10939990040))) (node (node (node (lf 9740205152083657170950) (lf 136351656640566) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189349391) (lf 1089990970819895442) (lf 14020102025498287898684)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 101167352135846) (lf 8265118743802991411352) (lf 3506491)) (node (lf 10404368996933625331722) (lf 139100905906333) (lf 53332287299617) (lf 3178861)) (node (lf 1876141) (lf 14631395466) (lf 1908913) (lf 10940022812))) (node (node (node (lf 10403029131) (lf 1876035) (lf 10403029131) (lf 10403029131)) (lf 63225610018867) (lf 14832803989) (lf 1056865)) (node (lf 954862087250813074) (lf 8120639513) (lf 990912328639266970) (lf 3342661)) (node (lf 8043618171440365453450) (lf 811075) (lf 1876069) (lf 3424633)) (node (lf 1384489) (lf 14832738445) (lf 1099011914909499570) (lf 1335342))) (node (node (node (lf 112711552868493) (lf 14630559834) (lf 112711552868493) (lf 112711552868493)) (lf 133603213598867) (lf 1777753) (lf 3162391)) (node (lf 100615582834823) (lf 1414163272303001626) (lf 123709890978005) (lf 3473751)) (node (lf 10335993998) (lf 98531217821732469624815622) (lf 1908841) (lf 10939924496)) (node (lf 1400875) (lf 53331750363153) (lf 139104933028053) (lf 1335398)))) (node (node (node (node (lf 4764852231) (lf 16643981358) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 114908697059465) (lf 16643981413) (lf 114908697059465) (lf 114908697059465)) (lf 12685058197) (lf 123709622509721) (lf 3162419)) (node (lf 828746454143238280) (lf 4094074909) (lf 9298154428528259072156) (lf 3457383)) (node (lf 1368227) (lf 14564270217) (lf 59930564993069) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 119859250413626) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 7852433491) (lf 139104597410012)) (node (lf 12013707411) (lf 100617260679318) (lf 9150593986187708924056) (lf 3375425)) (node (lf 14698127515) (lf 4094107697) (lf 106390194929471083827036192) (lf 3285391)) (node (lf 30239724216359) (lf 7315497035) (lf 1990771) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 63225878470707) (lf 48934106587159) (lf 3285391)) (node (lf 47830433718291) (lf 136901614297257) (lf 1810525) (lf 3359055)) (node (lf 86322065875085) (lf 1876169) (lf 958565) (lf 3375485)) (node (lf 7046766631) (lf 5436432399) (lf 66528306159701) (lf 12483584058))) (node (node (node (lf 918828892453707914) (lf 133055537627226) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929061900174174208146) (lf 53332287348809) (lf 3490077)) (node (lf 14429642899) (lf 103916399648923) (lf 139103053766869) (lf 3391835)) (node (lf 10335993998) (lf 5436416071) (lf 13282196222757233557544) (lf 117657408552976)) (node (lf 32438747488267) (lf 15101206729) (lf 9298262528114529304756) (lf 16241680498))))) (node (node (node (node (node (lf 1204359) (lf 12214255662) (lf 1204359) (lf 1204359)) (lf 102266125508770) (lf 1728595) (lf 66528305946681)) (node (node (lf 9731956875) (lf 15033221216) (lf 9731956875) (lf 9731956875)) (lf 4094107701) (lf 66526426882073) (lf 3309861)) (node (lf 118209782145159) (lf 103366643761306) (lf 139103322218709) (lf 3318163)) (node (lf 53328528777233) (lf 7047159881) (lf 59930565173323) (lf 9664512016))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 133605361377491) (lf 70926889558125)) (node (node (lf 936845489248256136) (lf 16241279078) (lf 936845489248256136) (lf 936845489248256136)) (lf 1396146674501828646) (lf 123709622493337) (lf 3424567)) (node (lf 972878684850651272) (lf 95509714816837451367415836) (lf 6376087639) (lf 3342697)) (node (lf 1384611) (lf 7181393995) (lf 15906480301) (lf 15369175064))) (node (node (node (lf 1138699) (lf 12483117114) (lf 1138699) (lf 1138699)) (lf 3288719377) (lf 14832804051) (lf 1056863)) (node (lf 12013756563) (lf 3825655833) (lf 12765570287955625001034) (lf 3522881)) (node (lf 12550627475) (lf 1441222253529727024) (lf 15101264080) (lf 3506547)) (node (lf 56628003266567) (lf 14027432139) (lf 1666395641519816754) (lf 15369207836))) (node (node (node (lf 86321394720907) (lf 15369683030) (lf 86321394720907) (lf 86321394720907)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 3482023)) (node (lf 10256632912558071889926) (lf 1116994424628740264) (lf 68725718605853) (lf 3162451)) (node (lf 990878240020267148) (lf 1630279) (lf 57731273482311) (lf 3408255)) (node (lf 12416524455) (lf 1504253957554880526) (lf 112434676543674628493180980) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 14630469678) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 63227623530515) (lf 13872528070710125068344)) (node (node (lf 44532435656719) (lf 138553498501216) (lf 44532435656719) (lf 44532435656719)) (lf 12416622771) (lf 53332287234073) (lf 3260711)) (node (lf 48932092846103) (lf 4094124085) (lf 139103322218653) (lf 3490145)) (node (lf 6509830169) (lf 14564270279) (lf 1630362445917470794) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 12214648886) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 1089990970954121427) (lf 14020102025498824900700)) (node (node (lf 3422740499) (lf 16643981418) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 136904298930329) (lf 3359035)) (node (lf 50031738707987) (lf 139100906021037) (lf 53332555800657) (lf 3457387)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 1941713) (lf 136349643374616))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 97318323159184) (lf 16443449557) (lf 1056893)) (node (lf 86321931657363) (lf 8120639541) (lf 121510733439131) (lf 3227973)) (node (lf 14698373275) (lf 581699) (lf 106994141352965631956762658) (lf 3342709)) (node (lf 100616656707719) (lf 15906513101) (lf 134156727894226) (lf 136349911810076))) (node (node (node (lf 112710479093899) (lf 136353804124246) (lf 112710479093899) (lf 112710479093899)) (lf 102816619585683) (lf 972895731106496662) (lf 3293449)) (node (lf 10268893319) (lf 33539064422427) (lf 53332555702301) (lf 3359063)) (node (lf 990895282651824268) (lf 6912925767) (lf 1612345848116297766) (lf 3539327)) (node (lf 15637881001) (lf 6510223433) (lf 136905641320629) (lf 1335397)))) (node (node (node (node (lf 2617319431) (lf 835630) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 63228026183699) (lf 136905641107641)) (node (node (lf 82209907429036952849072136) (lf 1876074) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685090997) (lf 119311441764505) (lf 3457327)) (node (lf 119309428007063) (lf 68723570860085) (lf 8265136760400524181660) (lf 3309923)) (node (lf 352291) (lf 15638077641) (lf 1941613) (lf 10200924184))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 25841409253391) (lf 1744981) (lf 139104664527069)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 101167352135830) (lf 9150593986187843240088) (lf 3522875)) (node (lf 10537361555) (lf 851282596235411612) (lf 106390194929471084095537232) (lf 3244397)) (node (lf 1876149) (lf 1679437) (lf 15906709713) (lf 10469359644))) (node (node (node (lf 11476770955) (lf 835651) (lf 11476770955) (lf 11476770955)) (lf 63225878454323) (lf 16443416725) (lf 3162371)) (node (lf 954862087519248530) (lf 101717107974297) (lf 120960977617050) (lf 3211591)) (node (lf 1286173) (lf 11953940565911115726914) (lf 827491) (lf 3449251)) (node (lf 3288670247) (lf 15906480269) (lf 133605831098546) (lf 12214255651))) (node (node (node (lf 112711552966797) (lf 15369715802) (lf 112711552966797) (lf 112711552966797)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3162395)) (node (lf 118207768879239) (lf 1414163272302936090) (lf 123709890977997) (lf 3490135)) (node (lf 1261718) (lf 118210990497927) (lf 66527500755017) (lf 9664053264)) (node (lf 32438747504683) (lf 15101206733) (lf 139104933028021) (lf 868387)))) (node (node (node (node (lf 4764917767) (lf 16912449582) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 792713258540826760) (lf 16644874360) (lf 792713258540826760) (lf 792713258540826760)) (lf 16443220149) (lf 136903762043081) (lf 3277107)) (node (lf 972861642219094152) (lf 8389107765) (lf 9298167940976408625308) (lf 3506535)) (node (lf 1400995) (lf 15638012041) (lf 13429720636300764741676) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 7852466261) (lf 139104597409980)) (node (lf 14161191059) (lf 1515577) (lf 1794139) (lf 3408193)) (node (lf 102814874558611) (lf 4094107681) (lf 123709890961617) (lf 3482023)) (node (lf 56628003282983) (lf 6241787981) (lf 64329148555347) (lf 117658213859356))) (node (node (node (lf 13624270987) (lf 16912449603) (lf 13624270987) (lf 13624270987)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3293443)) (node (lf 47830433718279) (lf 136901614297241) (lf 53332555817045) (lf 3408207)) (node (lf 121506572230805) (lf 1745101) (lf 1876195) (lf 3391869)) (node (lf 3825606697) (lf 5033746447) (lf 66528306159669) (lf 1335363))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 66526963769431) (lf 3178789)) (node (lf 118209782145171) (lf 102816351084699) (lf 121510733455517) (lf 3440987)) (node (lf 18143888220177) (lf 5973286983) (lf 16712016073) (lf 119856431841296)) (node (lf 58827831894059) (lf 123709085524113) (lf 9298276040562678857908) (lf 16643981347))))) (node (node (node (node (node (lf 1335431) (lf 12482723886) (lf 1335431) (lf 1335431)) (lf 94569476931722) (lf 50033618231379) (lf 66527500640313)) (node (node (lf 9731956871) (lf 15033253984) (lf 9731956871) (lf 9731956871)) (lf 3825639445) (lf 66526963769429) (lf 3326245)) (node (lf 7896026202252887867526) (lf 846779546229620890) (lf 123709890928797) (lf 3375457)) (node (lf 6509830173) (lf 5973286921) (lf 59930565173291) (lf 9664544784))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 120410953375891) (lf 70926889492573)) (node (node (lf 936845489248239752) (lf 16643981414) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396146674501828630) (lf 136903762026649) (lf 3473719)) (node (lf 1269787) (lf 103916399665309) (lf 778331) (lf 3359083)) (node (lf 1417379) (lf 6107521035) (lf 139104127393965) (lf 10201382936))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 3288670225) (lf 16443416787) (lf 25636634718)) (node (lf 14161240211) (lf 8120639543) (lf 12765570287955625000986) (lf 3547567)) (node (lf 14698111123) (lf 1441222253529727008) (lf 123709823844560) (lf 3539315)) (node (lf 56628540137479) (lf 14832738507) (lf 1666395641519685682) (lf 10469818396))) (node (node (node (lf 95117487743115) (lf 14362132566) (lf 95117487743115) (lf 95117487743115)) (lf 102816619602099) (lf 118761685926086) (lf 3514795)) (node (lf 10256777027746147745798) (lf 1116994424494424216) (lf 68725987057749) (lf 3277139)) (node (lf 990895282651873428) (lf 5839069255) (lf 57731273482279) (lf 3441023)) (node (lf 11342766217) (lf 1712209) (lf 112434676557187076642734132) (lf 15033172003)))) (node (node (node (node (lf 89070240874630) (lf 15033172014) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 63228026216531) (lf 13872528070709319761976)) (node (node (lf 44533509398543) (lf 835685) (lf 44533509398543) (lf 44533509398543)) (lf 12685058227) (lf 66526963769369) (lf 3359023)) (node (lf 48932092846089) (lf 4094124077) (lf 139103053717661) (lf 3514795)) (node (lf 6509830161) (lf 15638012103) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 12214681654) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 14020102025498824900668)) (node (node (lf 5570224147) (lf 16912449642) (lf 5570224147) (lf 5570224147)) (lf 100617327796375) (lf 136903761928345) (lf 3391803)) (node (lf 50031738707979) (lf 139100906021021) (lf 53332555800609) (lf 3506539)) (node (lf 1876137) (lf 120410282221707) (lf 1941681) (lf 138548666662936))) (node (node (node (lf 5033385995) (lf 14630469699) (lf 5033385995) (lf 5033385995)) (lf 1466419) (lf 14564368533) (lf 8658034785)) (node (lf 99516339658901) (lf 3825541145) (lf 121510733373595) (lf 3260741)) (node (lf 120409073868947) (lf 614467) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 92370185240710) (lf 14027432077) (lf 134156727894194) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 133603213631667) (lf 118761685827734) (lf 3375377)) (node (lf 12282175639) (lf 32439015923739) (lf 68725987057693) (lf 3408215)) (node (lf 10403111055) (lf 5839052807) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 15637749897) (lf 5436416017) (lf 139104664576213) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 868398) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 79724190736521) (lf 16241279077) (lf 79724190736521) (lf 79724190736521)) (lf 12416622741) (lf 123709622509769) (lf 3506479)) (node (lf 119309428007061) (lf 68723570860077) (lf 9298167940976811344028) (lf 3408231)) (node (lf 417827) (lf 14027399305) (lf 68726792478797) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 12482797626) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417126) (lf 5973385299) (lf 139104664395965)) (node (lf 10134659219) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3277117)) (node (lf 10537361547) (lf 1135011022429913260) (lf 106390194929471084095537184) (lf 3309933)) (node (lf 1026919682631073954) (lf 5436448843) (lf 15638077617) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 868419) (lf 13624254603) (lf 13624254603)) (lf 63225475784723) (lf 9003002018649834406036) (lf 3187075)) (node (lf 1237015) (lf 136901614297269) (lf 120960977551514) (lf 3424585)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 860261) (lf 3187075)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 2007157) (lf 12215148598))) (node (node (node (lf 774704907479523466) (lf 14630568026) (lf 774704907479523466) (lf 774704907479523466)) (lf 8929061901273753084066) (lf 66526426882133) (lf 3244315)) (node (lf 118209782161559) (lf 1414162721943142426) (lf 139103322218715) (lf 3539287)) (node (lf 1261710) (lf 13423403142) (lf 66527500754985) (lf 100065222246416)) (node (lf 58827026571307) (lf 123709085556881) (lf 9298276040563618513076) (lf 1335402)))) (node (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 936828446616682632) (lf 16912449637) (lf 936828446616682632) (lf 936828446616682632)) (lf 1499191) (lf 119311441666201) (lf 3326259)) (node (lf 972878684850667668) (lf 4094009373) (lf 6510338139) (lf 3211625)) (node (lf 1466531) (lf 1663051) (lf 13429788191944442740780) (lf 119856968712216))) (node (node (node (lf 900803498022609030) (lf 12483076154) (lf 900803498022609030) (lf 900803498022609030)) (lf 1450033) (lf 5973385237) (lf 139104597278908)) (node (lf 10403111059) (lf 3825655861) (lf 51133398278219) (lf 3440961)) (node (lf 102814874558603) (lf 4094042145) (lf 123709823844560) (lf 3391859)) (node (lf 56628540153895) (lf 7315529805) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3326211)) (node (lf 47832447000599) (lf 136901614280857) (lf 53332555817037) (lf 3440975)) (node (lf 103914386186381) (lf 1876173) (lf 1908965) (lf 3416479)) (node (lf 7046832169) (lf 1504253957957566534) (lf 68727597867093) (lf 14362001443))) (node (node (node (lf 3154255887) (lf 138553095848026) (lf 3154255887) (lf 3154255887)) (lf 3825639475) (lf 53332287348761) (lf 3195173)) (node (lf 12282159239) (lf 846779546229620890) (lf 139103053766861) (lf 3490139)) (node (lf 2214830105) (lf 7047028807) (lf 16712016041) (lf 123154966773776)) (node (lf 58827026554891) (lf 14027399313) (lf 2039929) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa45bc42508cd 0x11aa45cc34d06a6 0x15b245dc2b50b96 0xd8a45ec1930332) (w 0x1d8c35d48bf8726 0x1b1633486c49183 0x1d4a461c1270605 0x231e35f88c58eaa)) (q (w 0x1a3a464c49f06c5 0x1d5438548cb8ec6 0x1d84323470b8ea6 0x1d8c3b0466b8cd6) (w 0x233632387070ea7 0x1d8c35648cf8a76 0x2346332871a8d5b 0x1d4c3a848d38ae2))) (q (q (w 0x1a3e460868e8ea7 0x22fa46ac2bd0569 0x1c3c33848d7878a 0x23660e182368ce3) (w 0x1db246dc76b0c8d 0x11ba46ec6470cd2 0x7f411c48df81ea 0x67c139800e91c3)) (q (w 0x1a6e3ab869a91c7 0x98e0d182630cfa 0xa92472c10302f5 0xc4c1a248e7858e) (w 0x23ae14c85fc91d3 0x23b61c5839308dd 0x9d2477c30b1185 0x88431e48f1851a)))) (q (q (q (w 0x1ab435d48f3843e 0x150c22188d691eb 0x23de26b84d50a82 0x187a47cc4a10c3d) (w 0x12ac2a248fb895a 0x1d743af870891fb 0x23fe2be86188e13 0x5d2480c0f102f1)) (q (w 0x2416405890381e2 0x5d407780f11045 0x24263f0800e920f 0x1b0c386c70f0e19) (w 0x1b82486c5391217 0xfec2a246e18e7a 0x1b8e38786e2921f 0x198c35246978d2e))) (q (q (w 0x1d743af86bc8cc7 0x1be63b186f88d4b 0x199c35949118e0e 0x244e3af86ae8ccf) (w 0x20f2333c6670dfd 0x193444649158ca6 0x24663298870922f 0x1d6a3f2c7e5001d)) (q (w 0x200c007491b8df2 0x1fa63f4800e923b 0x1b4a3edc7db001d 0x247e34383550cc2) (w 0x1aaa3b3c7670c8d 0x14141b148dd91ba 0x125446449218a12 0x149c294885e9193))))) (q (q (q (q (w 0x249633286949247 0x18f2360c6c10476 0x6d42b08563066a 0x14a443049278366) (w 0x1fbc00749298a46 0x52c00747ef86c6 0x1d8c350492b828e 0x231e463860c8d43)) (q (w 0x18ea496c6a10d75 0x235c497c5610ac6 0x24c627b854309a2 0x1bb2378c7550de1) (w 0x1f5c00746ed8ec6 0x1a5439e87688faf 0x24ce11d86958c8e 0x8ec34cc6690d31))) (q (q (w 0x1bc436f49358dee 0x208c163886c926f 0x24ee27f83629273 0x209c411847d1065) (w 0x24fe3af875c927b 0x250641382c71115 0x1a0c132865b0d39 0x21943f081b68cb7)) (q (w 0x1f8636483548d3b 0x250e2b085630c79 0x200e4508803036d 0x19860d186610d0d) (w 0xa1e1aa82870da6 0x514343c0e902e9 0x251e2f4861c928b 0x158c2e74949895a)))) (q (q (q (w 0xc224a6c55d1297 0x5340bd494f80b6 0x254e213846a92a3 0x25560cd819f0575) (w 0x5340a481450fc9 0x25662f485ce92af 0x1b6a4adc14702e9 0x257638386db8ec6)) (q (w 0x1bea4afc3fb1241 0x258e37789618ebe 0xd8c4b2c3f50a7d 0x187c2f9857d1242) (w 0x194443649678c3a 0x20ac4af883492d3 0x25ae2f4861892bf 0x222a4b6c3f50a85))) (q (q (w 0x21da4b7c6530ca2 0x25ce4528971881e 0x25d618983110f9d 0x191c1a488c10ec1) (w 0x1f1a4bbc3230ec3 0x211a4bcc8430622 0x20724bdc7cb0622 0x22ba4bec7b50646)) (q (w 0x3a4bfc7c90646 0x255400749818fa6 0x114c0ae80d492ab 0x152c44349838172) (w 0x261e14880d4930b 0x26262ae85630b99 0x262e288833302d5 0x1daa0e7c19b039d)))))) (q (q (q (q (q (w 0x158c30d476b8e1e 0x11f440d498d8abe 0x1394438498f9016 0x1c9a4c8c7c1111a) (w 0x7f417a47638ec6 0xd2a4cac3191327 0x1b041a54997848a 0x1d02360c645048a)) (q (w 0x149c43849998eaa 0xd1c46087269337 0x9360f4824c8e4f 0x1b02460c6a5068d) (w 0x1d4430746c18386 0x40407d800e933b 0x26862b085a8933f 0x268e14682950605))) (q (q (w 0x19524d2c6bb068d 0x433e89a78eae 0x7dc0ff89a98346 0x255c043877c9357) (w 0x123c30649ad829a 0x26c63af873e935f 0x1c5a4d9c1fd0479 0x22b238bc73f0ebe)) (q (w 0x1a3c1a449b5858e 0x195400049b78472 0x175c31746558cae 0x26e62ec85c68caf) (w 0x1a424ddc1470fd1 0x111428e49bd8ebe 0xb1416387ac8a3b 0x23d647a82f4937f)))) (q (q (q (w 0x270642481fd1035 0x22224e1c2c71009 0x148c41349c58a46 0x27260a684d4938f) (w 0xaa24cdc5231335 0x70c11e49cb8386 0x19a633486b4939b 0x15c235ac2c9135d)) (q (w 0x199435349af8386 0x96c184883c8ccb 0xb1c1a549cf849e 0x274e2eb863a93a3) (w 0x175c4eac30b0c7d 0x24ee27d893a93af 0x30c0ba49d989a2 0x277622685f893b7))) (q (q (w 0x274a39fc9bd0e7d 0x18fa4dec5c30b2a 0x13524e9c4db0bae 0x1cf439649df829e) (w 0x1cf62c986b10e5b 0x2786320829d0c75 0x17e2332c6650e35 0x1c6e320863b053a)) (q (w 0x16424f1c25b05e5 0x1d7c39449e583fa 0x1fa24f3c6a30e53 0x111c21849e98a46) (w 0x27b62a5859293d7 0x1caa4f7c5950c81 0x16343a0c7410eaa 0x19a417849f18b86))))) (q (q (q (q (w 0x27d60e182a493e7 0x1b924fbc4510c81 0x27e636486e58eae 0x18624fdc5d70c19) (w 0x109426c49fd8ae6 0x1c663aa871893ff 0x5da500c4f506c5 0xbc2384a0380be)) (q (w 0x112c1b14a058056 0x28261c6846a940f 0x5ea505c3c709a9 0xe6c1b14a0d828e) (w 0x125c1b14a0f889a 0x88c19a4a118922 0x285625483629427 0x17ea50bc1ab05cd))) (q (q (w 0x286630c861f0532 0x183250dc4f31401 0x7a41714a1d890a 0x26f64de858c943f) (w 0xb8a510c5d70c31 0x1cb42c84a23851a 0x1ac44928238944b 0x289e0f281ce8d63)) (q (w 0x28ae15d8a29856a 0x28b607c8175018a 0x1f923c9c793001d 0x149c43a4a2f8a4e) (w 0x44d386c89463 0x9644d446c986aa 0xa742fe49a784a2 0x149c43e4a338c6e)))) (q (q (q (w 0x28de2228540946b 0x6940074a3988d6 0x28ee1fd8362834b 0x28f630c85631431) (w 0x209251fc08502ed 0x149c3cf4a418a4e 0x29162a485ce9487 0x1502523c26f0575)) (q (w 0x2192524c5450796 0x14a44844a4b8a52 0x293e0ba8025149b 0x68a528c26f0611) (w 0x8fc2dc491f923e 0x150c1c9854094a7 0x295e226863a94ab 0x29661fa85ad06c6))) (q (q (w 0x202a52dc5290ef5 0x17a431d4a5d8a52 0x296c1228a5c94bf 0x202c292880c94c3) (w 0x29960e187a694c7 0x299e31b829d0671 0x203a2a8c55d0aa1 0xd7428c4a698a46)) (q (w 0x109423545178a2e 0x237e46488de8a33 0x1354535c4510b99 0x13dc31f4a6d8846) (w 0x18640f6861c94df 0x2826504847094e3 0x24b6153892d0695 0x68a539c63f1039))))))) (q (q (q (q (q (q (w 0xf4c050465b8cb6 0x282c26c4a758796 0x29de13785d49417 0x183253cc3f70a85) (w 0x17643a9c6470ea6 0x29f6466853694f7 0x131453fc9610ec9 0x192c2708a818c8e)) (q (w 0xe9c3644a838a3e 0x1841d84a858742 0xd1a543c4d509a2 0x17e2544c64d0646) (w 0xd1a545c2930b96 0x16a2463c651118e 0x53418145a987a2 0x164c17785c8951b))) (q (q (w 0x104420386c8951f 0x12ac25283629523 0x28562518a149527 0x183254ac3f51475) (w 0xc0254bc537067a 0x10a54cc293053a 0x2a6e05380a3003e 0x18c254ec4e10991)) (q (w 0x2a5e23e85d9152e 0x2a7e26389110a6d 0x1bfc2e1870f0e89 0x2a8e13785ce9543) (w 0xa9a552c13b02ed 0x2a9e12788dd91ba 0x191a554c08502e1 0xc2c18247698ed2)))) (q (q (q (w 0x2ab60c387b49557 0x14da557c3ed0a75 0x78c0e74ab1891e 0x2ad63b286469567) (w 0x1d763ae8ab78ebe 0x1dae323876b0de9 0x29f255cc75d0c59 0xcbc3da4abb89de)) (q (w 0x2af627084e3103a 0x47a539c4e114e6 0xae255fc79501ae 0x29f216cc1cd05b2) (w 0x136c5394ac189c2 0x1b4e369835494e7 0x1e52561c11f0f29 0x16d430c4ac581ee))) (q (q (w 0x1bd638786f48b6b 0x1134563c4510a81 0xbdc334876c9593 0xddc2334acb8c8e) (w 0x24ae3e9892a959b 0x1c44567c6c51511 0x1aae36386aa95a3 0x1ed2363c05d02ed)) (q (w 0xb42354ad38632 0x63453e4ad588ce 0x2b6616e861c95af 0x150256dc31905e5) (w 0x2b545664add88e6 0x187a56fc473159b 0x126429f4ae185b6 0x2b9601581ce95c7))))) (q (q (q (q (w 0x2b92573c2b3056a 0x2b9615982b5035a 0x150a574c36d08b9 0x7a415c4aeb87a2) (w 0x2bbe06182b495db 0x2bc62f682690b9d 0x1aba366c6cd06a9 0x2ade17a86af956e)) (q (w 0x1862579c29d0605 0x1f4c4cf4af5888e 0x2be624c8acc95ef 0x18c257dc6150569) (w 0x1b441aa4afd8bae 0x2bfe2a485cc8da3 0x17342ea82930bf9 0x15c40ed857a9603))) (q (q (w 0x3ac3ca41db8ad6 0x2c0e239848f08d6 0x5e409a8087001d 0x1ed43ba8137133e) (w 0x1f4c0c3818f120a 0x27e41aa47d388b2 0x27e6253861c933f 0x136237fc70f0dfd)) (q (w 0x194c4074b0582a2 0x115e0688456960f 0x2b32584c4fb0c75 0x29a452e8b0b8922) (w 0x2b46568853694d3 0x2b12357c6af05e5 0x18ea562c9c305a6 0x2c3e2f78b0d8a0a)))) (q (q (q (w 0x1384588c63b1039 0x233429c4b1389b6 0x2c5612782f0919b 0x29fe3238a7f098d) (w 0x2c5e2a1844b0a89 0xf7a58cc9210c75 0x110c51b4b1b86da 0x2c760938174946f)) (q (w 0x1d943af86fb098e 0x1640bc46fb8c8e 0x1dac22e475f82ea 0x2c7e16988c68ecb) (w 0x261a590c2f5100d 0x6842a840bb8176 0x9ee0cf827a8aa3 0x17e20e8c19b03a1))) (q (q (w 0x158c2fd45f98ac6 0x9e60cf82788bf7 0x81a102c19d0409 0x158c2fb4207833a) (w 0x9de0cf82768bef 0x23aa13ac19f04e9 0x158c2fe48eb8ac6 0x8260ce82088bfb)) (q (w 0x23c22c1c55f0b05 0x158c50748f1833e 0x27762b189dc930f 0x28ca507c5631515) (w 0x155c2bc4a3388a2 0x17962ad85e48af3 0xeb21b9c34d06e5 0x155c2bd43ad869e)))))) (q (q (q (q (q (w 0x179e2ad85e68af7 0x9922f1c55b0bc5 0x65c1304265832e 0x7260c981c884c3) (w 0x16722cfc5590b3d 0xd4420d459d8ab2 0x105e1a884168837 0x72a20cc3510831)) (q (w 0x6642a641cb8326 0x153e0cc854e8a9b 0x1ad24c5c0751315 0x3cc16c46b58c9e) (w 0x2a2e28f8a9c85b3 0x26aa131c19704c5 0xd3c54249ab832a 0x296629e8a58950b))) (q (q (w 0x2a4254ec51f1581 0x147c54f4a9186a2 0x259e4c68966953f 0x24bbc64d12ed) (w 0x197c000465d8cba 0x632c80008cbf 0x68a32cc67d0345 0x1a040d1467d8cfe)) (q (w 0x1a0634181a28cff 0xd520d1c6850345 0x1b3c1aa46838d96 0xe2636b838886ab) (w 0xe22323c76d0c8d 0x1c3c33d43898eaa 0x1a163ab87128cf7 0x19d2339c7570ce5)))) (q (q (q (w 0x1d5c34446758eae 0x19f63ac867c8d13 0x1c82341c7590d05 0x1d3c00046cb8e9e) (w 0x19fe3a7867e8003 0x1a32366c74f0d99 0x1cec340468d8e76 0xd5639d83548d03)) (q (w 0x19e2336c7050cd9 0x1c1437446798e0a 0x1976382865c8d9f 0x1a7a368c7050da1) (w 0x1ae432f469f8d72 0x66e0cd800e8cbf 0x3a0d4c1a9001d 0x64400741a18342))) (q (q (w 0x6760ce800e8323 0x3a0cfc19f001d 0x1f7400741a7834e 0x1b5e3f6800e8d73) (w 0x3a374c7f3001d 0x1ecc00747058ff6 0x1c4e3ff800e8e1f 0x3a390c7f7001d)) (q (w 0x1c0db400f8ee6 0x2e00581b6800f 0x1532006c00d036d 0xd4c2a741b786a6) (w 0x6de2aa81b68a9b 0x283a2a6c5550a99 0x158c519454f888e 0x1d3e32688e88e77))))) (q (q (q (q (w 0x2a723aac3fb14b1 0xe9458d47578c96 0x154456485cc8eb3 0x1db64098363146e) (w 0x2b6a3b9c3e70eb1 0xab447847b38256 0x1fb62a885cc8fbb 0x173a010c021039d)) (q (w 0x9c15d47f38192 0x2c003819e8fef 0x1fce3f9842e8ff7 0x136c2a147ff8b9a) (w 0x5d409383f5098e 0x2032474c8db0dfe 0x11944748a0f8a4e 0x10bc202880d1492))) (q (q (w 0x132a474c35d0192 0xc441a34a33874a 0x154447485ce946f 0x1ed2474c7ed0eda) (w 0x136c28584c70256 0x142c3b9854294b3 0x1b8448987b30f6a 0x2ad254ec769156a)) (q (w 0xe945404ac192c2 0x20742d08b189503 0x1db2564c8130c92 0x12643f94b199492) (w 0x1734564881b1632 0x1db41ae855111d2 0x23a6284896c8fe7 0xd742a888131602)))) (q (q (q (w 0x15dc48f4ac98eda 0x940834b1b8aea 0xeac2cc858c9647 0xdac3688a910346) (w 0x75c16081c70ad2 0x23741558461080e 0x9bc40280df08be 0x201c39486f50d56)) (q (w 0x2a7455a88db0c8e 0x12b44058a630f2a 0x93c58c84730932 0x1f4440488110baa) (w 0x1db41da88150aa2 0x17a440e8817101a 0x19aa160c7f31592 0xc64318875b0a4e))) (q (q (w 0xeae26d850b0f6a 0xad415980ff1565 0x142c56986308ad3 0x17c1034a9d89b6) (w 0xc0c18081b11567 0x2b26490873b0bfa 0x2b4e00280c31455 0xc24181821f040d)) (q (w 0x2c9600480c71633 0x2b22593c66b0d75 0xeac4034ac99026 0x204c490881d1592) (w 0x172c2eb880d06ba 0x1fcc16089650757 0x23bc2634ac98eda 0x2ad43ad89610c62)))))))) (q (q (q (q (q (q (q (w 0x101440688ef8cd6 0x203429384db103a 0x1be42938a589653 0x2ca44038a9d0eb6) (w 0x259440e8405101a 0x175c3b68ac90bd2 0x25963f982c10b96 0xfd416083ab0a85)) (q (w 0x20121d5c76d0fe6 0x1bd422f80df15a6 0x298c217879511b6 0xeac24c84ad1016) (w 0x10142e5896508e6 0x1fcc3b6835d0582 0x1924474881c8583 0x20721d5c76d1036))) (q (q (w 0xb041d585e90c9a 0xf142a142c18fe6 0x5341d784d68757 0x1db427a896c8fe7) (w 0x24dc1f242c18582 0x23a60238a908edb 0x17524b2c44514d5 0x5da4b6c5cf088e)) (q (w 0xc0a52cc07d024e 0xc843304a6b8272 0xdbc1b386c8953b 0x5dc02881649593) (w 0x15242c64b29826e 0x2cb6061842e9657 0x34a597c5490ba9 0x5940b480b70536)))) (q (q (q (w 0x142c53c40b782ea 0x2cce02d82069663 0xd2a59ac1df0cc1 0x197c3754b37964e) (w 0x3400389809673 0x10142e84b3b8016 0x2aca59fc24f167b 0x190418183010b4e)) (q (w 0x2d0e00281529683 0x2cba5a2c07d02f1 0x2912597c24f080a 0x3e415a4a45849e) (w 0x93c46a4b4784e2 0xc4c0a188069693 0x2d2e54483470f6a 0x5fc5a6c13b0f69))) (q (q (w 0x2d2e1698b4b169f 0x19aa5a8c3c509a1 0x25f4318875b14d2 0x1764222850709b6) (w 0x141440e82c11032 0x1b7a534c81306c6 0x2a1236fc5c31332 0x29a440d4b53882a)) (q (w 0x2d56362834694d3 0x18c248dc91b098d 0x1bfc38e4b578eba 0xe941b6856b098a) (w 0x103c40b854b0e3b 0x2d6457c880a96b3 0xb0440c86190ae6 0x13cc406844509b6))))) (q (q (q (q (w 0xd8c228844b102a 0xd1a5acca691026 0x2be45314b5b964e 0x13cc2228a6916b2) (w 0x18c2531c81306c6 0x246e18c812b1236 0x13142e185850c59 0xe942624a69927e)) (q (w 0x1ecc2df84c696b3 0x93c2e347b38c62 0x23be55a88ef1362 0x2b0a5aeca630a81) (w 0x2b0e15e8ac505a6 0x2a125afc2d314f5 0x1b443914b6186ce 0x2d9632f872496c7))) (q (q (w 0x1dcc2a585d90dbd 0x1d5440b8815103a 0x202c20788130a86 0x2d7424882c11032) (w 0x206c531881306c6 0x167436887368ee7 0x19f438f857896cf 0x163439686f296d3)) (q (w 0xe941b6854b08ba 0x21c0bc4b6b881e 0x2dbe0a684d696db 0x26025a5cb271695) (w 0x1842358ad5017e 0x10745b8c4d109aa 0xc2c5a78b5a96e7 0xb4c5a5881d14de)))) (q (q (q (w 0x1294226879509aa 0x1dcc4068b5d0886 0x206c531881306c6 0x283c5b98a5c8ee7) (w 0x2d2e07f8178941f 0x1dcc507849114b9 0x1dce531881306c6 0x5d248dc4e51235)) (q (w 0x298e0938a0f81ae 0x2d3e1698313118d 0xd8c3b984a316b9 0x16c457a4b5d9026) (w 0x2dde2f9863a96eb 0x10145bcc39f09a1 0x1bc4371846307be 0x11aa5bdc76711b6))) (q (q (w 0x175c30e4b7d880a 0x2e0631882bd16ff 0x4ac3d94b839512 0x176458847b389ca) (w 0x29245ae4b118bae 0x2b4e0648ad2970b 0xc0a5c3c29d0bf1 0x18c25c4c127049e)) (q (w 0x266437e4b8b92fa 0x2a8655084c48dfb 0x176448d88ef100d 0x23be28587b509b6) (w 0x246e24d8b5f0f29 0x11cc477840f1016 0x150c1fa8b5c91df 0x20645ae88ef16bf)))))) (q (q (q (q (q (w 0x2d72477c81b0582 0x2e1c3204b8d8b42 0xd745c68b878c76 0x20745ae85090582) (w 0x23be5c2880d11de 0x2c05181eb013d 0x17c419983b300ba 0x1c431d864107ae)) (q (w 0xf5e20284668767 0xf9c1f883b30ee9 0x138c3da88150eb2 0x205c406881309b6) (w 0x1f41f243b38b42 0x20541b68177170b 0xe941d984c9024e 0x1b8c55a8961101a))) (q (q (w 0x11721d9c81711b6 0x101436881b706d6 0x19642e681a30d0a 0x16340fc8549059a) (w 0x29cc2ca88070b22 0x202440884df1626 0x1fb21b5c8190fa2 0x17bc1b584c5080a)) (q (w 0x7841d98363086a 0x23144b087290c12 0x1d9c55a87530de2 0x20344098817074a) (w 0xdae405881b1032 0xbcc22e812d1591 0x25b42e6824f080a 0x16341b182010a92)))) (q (q (q (w 0x1684403830b0b22 0x2c4c539863f0b2a 0x204c26d84df0882 0x175c3e888091022) (w 0x84c2cf43b3874a 0x1cd4539c5930b1a 0xfa42e686cd0a92 0x14d4202840707da)) (q (w 0x1ca438683b3098a 0x236c33486f112c2 0xe943238767156a 0x175c40e88091022) (w 0x2034405836b102e 0x270a1b5c819103a 0x16845898ac51176 0x165459543b3857a))) (q (q (w 0x17bc20f8b130b9a 0x22ee40983b306c6 0x13142028ac508d5 0x1d4c4b087291176) (w 0x2cea45dc3a5156a 0x267c20c4ac99026 0x205c45d88188833 0x107c3f648bb9036)) (q (w 0x204c58985a106c6 0x205c2028b589657 0x2cee55a8961159a 0xdac45d85d71656) (w 0x22ee40c881d101a 0x2af626d8abd0c81 0x132c02680ab0cbd 0x137c36983a50b22))))) (q (q (q (q (w 0x117c262836706de 0x1bc44b0872908ba 0x10d41d28767156a 0x16542d08363102e) (w 0x1f4440488111026 0xb4c55f845e9657 0x1d9c3a986f1057a 0x2c4c5c38b1108aa)) (q (w 0x103c59585bb09b6 0x14d255fc80f1036 0x1c3422e84c507b2 0x2ad446d86f112c2) (w 0x103c55f8b2b8ece 0xdca55fc80f1016 0x2b0c3a943738036 0x2c4c5c38b1108aa))) (q (q (w 0x16342a588149623 0x2c425acc3a50b2a 0x2c4626d881b0b76 0x2c445c6cb59102d) (w 0x2afc4078ab50e52 0x15e60f08578957f 0x152c2de87530c12 0x1cd45398767118a)) (q (w 0x102c34186cd0e3e 0x2ad439483a51502 0xfb41f488170b7b 0x204446d870d0a6a) (w 0x2afc40d8a739012 0x2caa55fc81d101e 0x2afc45d4b11881e 0xd1a45dc80d101e)))) (q (q (q (w 0x190422a830b1586 0x136c40d8b13170e 0xf7c2a58372957f 0x205c1d2858d07c2) (w 0x1ca43718abf0b2a 0x191c55a88db0d8a 0x14b434186d50b76 0x202440884df0a5e)) (q (w 0x121c23e848b131e 0x3c423543739036 0xd8a55fc4050dab 0x5ca561c50f0a22) (w 0x2a025c7c12700fa 0x2cea5c8c817157e 0xdce4c7880d06e6 0x2e4e4c78b3b1019))) (q (q (w 0x115e2f7841f08ad 0x190418583b3068d 0xd8c59384db0b42 0x14bc27187b508ae) (w 0xdcc40c8b9309b6 0x22ec4c7848f0f2a 0x203440d880f1026 0x198439c4373903a)) (q (w 0x2ad43948b588767 0x112c52b4457902e 0x206c539880e9177 0x2bfc2c64a5788e6) (w 0x110c1d28ab50e52 0x168440b83630bde 0x2e12539c8130b2a 0x49c238817306ca))))))) (q (q (q (q (q (q (w 0xe9454084c9080a 0x258437180f1102e 0x2b2257fcab511b6 0x2bfc2584b598492) (w 0x206453988bb0976 0x20341b9881d14ae 0x29ce45d8b8694af 0x163222bc5bb08ae)) (q (w 0x15240c682d30e4e 0x204c46485cd0f2a 0x110c31f830b06d6 0x205c1b183a50bde) (w 0x206c40985950b42 0x207440c8473101a 0xad40fc8b1486d7 0x18242ba86d10346))) (q (q (w 0xaf44e182cd158a 0x1d9c3a98669118a 0x74c40a88170c8e 0x12c418583331592) (w 0x190440385d70be2 0xdac55e8b131176 0x138c3da84571032 0x295c26d84df09ba)) (q (w 0x2024408837308e6 0x203440d880f0fa2 0x2a3c265436b903a 0xfb41f485bc86e7) (w 0x6341a344578a6a 0x1c9e3e987948b7b 0x11bc23380c30865 0x167639a859c8fa7)))) (q (q (q (w 0x263c2478b910f29 0x68a4e1c81b08e6 0x18c414281e10b32 0x29ec36886090c5a) (w 0x2a0422b840b0bb2 0x14d41f683e9102e 0x1c34462893f1386 0x204446d8767156a)) (q (w 0x115e40d87d11012 0x2e1a393c18d0e4d 0x2074295836b06b2 0x1ca42dd84bd171a) (w 0x115c27084db156a 0x295e078846e88af 0x68a547c23f0695 0x1c9c53e4aff8642))) (q (q (w 0xf9258ac9c30e4f 0x2e161b78461002e 0xf942c9836d036d 0x2e1432a8047009a) (w 0xfa436887e10e2a 0x1c34264853507da 0x1bc44b087290dc6 0xe943b38ab511b6)) (q (w 0x2cac2088407102e 0x20244088b151016 0x270e4e184570fa2 0x132c09380f102e5) (w 0x1b8c1f0807d157e 0xe9455a88db12c2 0x1e542968473102e 0x270c40d898f091e))))) (q (q (q (q (w 0x183c14485e4962b 0x17bc20f85cc971b 0x2e365c686089723 0x1d4c2f2828b068d) (w 0x48a5c9c6470d8a 0xb4c3ca849f007a 0x2e4c562c2bd158a 0xf7c1f885310eea)) (q (w 0xd543a48b8d0aca 0x16345c8836306f2 0x168440b8551074a 0x202440888130b2a) (w 0x207426e84df1032 0x1ca43b388c509c2 0x205446d86e3156a 0xdac56287749727))) (q (q (w 0xdae295881b031e 0xd24529c3e714a5 0x18242b9836b0a76 0x2c4c18585d70ea6) (w 0x23143868b930c82 0x191c3b388db0d8a 0x207426d84bd1036 0x2c5422b89c309c2)) (q (w 0x16542c8881686d7 0x2af41858b2088af 0x2a4402484570c82 0x2e141ef83e507da) (w 0x1b8c22e84bf0982 0x236c33486f10e52 0xdb43238767156a 0x20441b5880b102a)))) (q (q (q (w 0x207426f84db0fa2 0xdae58a89c309c2 0x2a1a22bc5f10b9d 0xa8c0e449c38b42) (w 0x15bc30781d90026 0xfb42ba838907c6 0x2024408868d06aa 0x2bfa009c8c50e32)) (q (w 0x7842ba82850da2 0x176453d86090c5e 0x13ac00986e70836 0x20442ca89c3103a) (w 0x136c40687d11012 0x1b8c55a893f118a 0x2bc21c840511b6 0x1d9c378845d08c2))) (q (q (w 0xee41ef41d986da 0xd7454342a3877a 0x7242b84389970e 0xe7c2a582c7170a) (w 0x101440d84d1102e 0x202c1b6898f08ba 0x12c00b865e8393 0x722346c3e307be)) (q (w 0x7842ba86830d16 0x20742ec8a7b0c12 0x1b9c20d85bb0712 0x2bc0ec82a30026) (w 0x117423084050872 0x1bc438c88c50dc6 0x20441b6876711b6 0xdac406881b1012)))))) (q (q (q (q (q (w 0x4e4c7880b09b6 0x9f418f82d10345 0x92c56483490696 0x7263e88811047e) (w 0x117423080af0835 0xc7e09d817283b3 0x2bc20d868d0dd5 0x205220dc45d08c2)) (q (w 0xfb436840138026 0x35c03e831e8d17 0x18ec2238b86863f 0x267c0ec43898712) (w 0x72612481c88dd7 0x18324cfc13b09a9 0x26022bcc6090af2 0x5d402e80870186))) (q (q (w 0x2b160bb84d509ae 0x13c6366870309e1 0x105a381c4050b99 0x105e2e285c3016a) (w 0xc8431782190691 0x204429882cd0346 0x12c1d64aff8fa2 0x15942a583e307be)) (q (w 0x1b643728aff082e 0x15d436686d10fc2 0x29ec2ec86090aee 0x191c36288091022) (w 0x24fc3b388c51332 0x13ac46d86e3156a 0x10944cf43ad89ce 0x159627787b509b6)))) (q (q (q (w 0x116440d83ad1029 0x203400985651032 0xe401843ad86d6 0x24ac080808706ea) (w 0xf643ba85710372 0x13c40c3853b07e2 0x176c1cf83a309ae 0x20542a585c30b1a)) (q (w 0x101420e836306f2 0x16542d08817150e 0x202440888130712 0x1c6400984db1036) (w 0x2ad439487671332 0xeb440e88db0e1a 0xc62dd836b101a 0x2a1c2d081c90b71))) (q (q (w 0x1b443a58b8d0ae6 0x136c404881109e2 0x2d3201cc81d101a 0x14c43ba803909d2) (w 0xf9c1f683e907e2 0x109426d84d51036 0x11c201cc80d1032 0xe41ef836515ee)) (q (w 0x134426a839f00c2 0xeb40188819084a 0x236c36288c50dc6 0x4c26d86470ece) (w 0x205a018c36b101a 0x266420b88150a96 0x17643f086e50ece 0x1164404881109d6))))) (q (q (q (q (w 0x11ba01cc4870916 0x1804078856b06ca 0x168454384050b86 0x11cc40d8b73170e) (w 0x203440b854b0b76 0x20543b389990e32 0x4c26d8039103a 0xc4247879506d6)) (q (w 0x10945b840399036 0x72401c88188393 0x136c009803108e6 0x1cd2009c36b101a) (w 0xdb440a40318d96 0x1684543840508ba 0x1c3454b881d0712 0x236c37888c5127e))) (q (q (w 0x203440d8767156a 0x16ec009880b06d6 0xe262818aac8073 0x24fc3868a97103a) (w 0x2ad446d8a7d118a 0x203440d80390ece 0xe6009880b06d6 0x18c21d6c6610e49)) (q (w 0x2ad449f8753067a 0x1b2c2ef86ea8d97 0x2024408881506da 0xe4405836b1036) (w 0xfb43b386f114fa 0x236c386853507d2 0x2de41f240398026 0x10140c387b5063e)))) (q (q (q (w 0x20541b6845d08c2 0x1b8c3b386f114fa 0xe440e838911b6 0xdac406880b14fa) (w 0x61c5a640398026 0xe40098726863f 0xe638485368027 0x2d459c43898c62)) (q (w 0x71c2e185c5082e 0x15ac2b880450c02 0x3dc1b28981100a 0x2c0c235846715aa) (w 0x11f423987d11012 0x71e2478795090e 0x19641d1859b0b19 0x11432f86550da6))) (q (q (w 0x20144c0825d037e 0xdc423780f701ea 0x17742b5856d06ca 0x109c2e185c90c02) (w 0x202440881c7080a 0x121c24584730fa2 0x152c2478795101a 0x1c644cc8729102a)) (q (w 0x206440b8767156a 0xdac40d8013131e 0x3d421286d481eb 0xdac406898f08e6) (w 0x206c009848f0f2a 0x3d60a681748027 0x173a0e3c0251301 0xcb4103436b8bae))))))))) (q (q (q (q (q (q (q (q (w 0x18dc181459b8612 0x23ac57246cb8ba2 0xa3c13c46d98bfa 0xd8a384c309060a) (w 0x1aec1a5472786ea 0x135c0638430931f 0x2b9606282b4952f 0x4c407881311ed)) (q (w 0x150a57fc431018e 0x203c4098b03952a 0x151258ac3590026 0xc4c3b04b218732) (w 0x2dc62ca85b89673 0x13d4406840f1501 0x2d7440b8b5f09b6 0x20644058013101e))) (q (q (w 0xd5c57f8a8696bf 0x13e45c54aff86b2 0x20642ec8aff09b6 0x2d7c009880f1036) (w 0x2bfe55a893f103a 0x103c54084db1629 0x2d7c40b8aff101a 0x117257fc8191016)) (q (w 0xdb45808b15880a 0x204c23988150aa2 0x18c25afc3591016 0x2d7c2a24b738c0a) (w 0xb041fd87670de2 0x2bfe009880f15fe 0x10c4592c0c91649 0x2de61b6846096bf)))) (q (q (q (w 0x2e2e58184910a81 0x150448dc4731235 0x2064009880f15fe 0x2d5a5c9c81b103a) (w 0x2e4c26d84f912fa 0x20642ec8013101e 0x1f4a5cac81b103a 0x243a5cbc3590716)) (q (w 0x23be4778b99892e 0x1dcc5cdcb970a89 0x24fc318897d0a16 0x2e4c26d8ab51236) (w 0x206c40c85d9172a 0x4c4078aff103a 0x1dcc5cc82c08ee7 0x1dce009880f15fe))) (q (q (w 0x2e1a48dc39f09ad 0x150c5ae83cd06ba 0xdbc5424aff94aa 0x117c23184771727) (w 0x49c094817501ae 0x1bc44b084c7098a 0x20442078767156a 0x4a61bc881b0fa2)) (q (w 0x4a440584971735 0x143427b87b5101a 0x204c57f84db1242 0x2064009880f0ee6) (w 0x2bfe1d884d68253 0x2a1c2188009018e 0x2de606b8b78972b 0x13240938175102a))))) (q (q (q (q (w 0x1d9c55a86f112c2 0x11cc4058817074a 0x203426d890f11de 0x4a41608a5509ee) (w 0x4e3b98013101e 0xdaa094c26f0565 0x275c1a3436b8a92 0x2d340b947738ea6)) (q (w 0xf8c29c807d09de 0x2dec370870d01ae 0x23be1b6876911b6 0x1ed44cfc405133d) (w 0x29f437884ef08ba 0xd1a5a6c36d0ece 0x13f41b14b7b857a 0x62c3ba44fd8a02))) (q (q (w 0x5dc57b8795010a 0x14064058175120a 0x5d2482c37508dd 0x18a42c64af78276) (w 0x135c20b839f1733 0x1f845a6813b0dca 0x13bc273852d0f6a 0x152c40688091022)) (q (w 0x2ad439487671332 0x2b125a6c3e907da 0x25f45c14ac58276 0x1b1455a893f103a) (w 0x11cc56287b50c8e 0xfc43ba8b4d14fa 0x2b16009881d101a 0x10141cf8b990b85)))) (q (q (q (w 0x1ed409d84d509ae 0x2b1429c4b4d89de 0x2664394870d169a 0x152c3b38ab511b6) (w 0x207440b880d102a 0x260407d880a958b 0x76c012808506da 0x1b44391817502ee)) (q (w 0xfb4404881109ce 0x2d361f8877507d2 0x3a4405847f0f29 0x94042898101f6) (w 0x29f44c0c17502ee 0x207400985ff169a 0xfc43ba87670e32 0x203c5628818969b))) (q (q (w 0x30c02e81c6958b 0x2bdc26a84d702ee 0xf8a0e3caad0276 0x71c5624aad80fa) (w 0x18ea0e3c80f101a 0x175c5438ac58b42 0x2e0e2e485c5080a 0x135c202839f1379)) (q (w 0x2d2c40249bd89aa 0x24ac403808704b6 0x1ca45c189bd029a 0x152c3b38ab51332) (w 0x205c1f88775102a 0xae4146827a9697 0xdb44054b838576 0x6e4017857108de)))))) (q (q (q (q (q (w 0x96c40280ff0576 0x275c2e24b9b849e 0x11cc4038b9b05e6 0x14ec093814d1256) (w 0x244c394870d137a 0x2ad446d87191332 0x2d2c40a854b0ece 0x275e40688171032)) (q (w 0x2664394831f1379 0x20542a58767156a 0x203c40c81c713ae 0x2b6a0e3c817101a) (w 0x4ec40387b51736 0xc7e093814d1256 0x14e453e8b4d08e6 0x244c3b38719103a))) (q (q (w 0x24ae46d870d156a 0x4ec2808b7902e9 0x275e29981870f6a 0x14040bb836d1559) (w 0x275c29a8473063e 0x244c370870d1256 0x1da446d86f10e32 0x20542a58767156a)) (q (w 0xc7e26d8817103a 0xaf4495c4730c39 0x2b6e1a38a7d155b 0x18d415e8a8f0b71) (w 0x11cc2be86190c3e 0x136c29c8a7d07ce 0x1b1446d870d0026 0x140c3da81870c8e)))) (q (q (q (w 0x204c0e3831f1276 0x71e406880f1032 0xd8a18fc9810ee9 0x14d23dac49d0926) (w 0xd8a4c0c4e708ea 0x2862547c4af094e 0xf2c45f4b4b88a2 0x15f450c48bf8896)) (q (w 0x2a5c2684b4d86b2 0x2de614a8ac8952f 0xd225cdc313068d 0x2e6420b4b9d8626) (w 0x2e660ed836d07b2 0x2e7e2fa82d70c35 0x2e862fa83290c7d 0xc0418280c504f1))) (q (q (w 0xd641ca8a189747 0x2e9e2a081c6974b 0x2d744098ba50a89 0x71c4068ba709ea) (w 0x13dc2a04ba78026 0x71c4068ba71753 0x1d9c4cc85c2974f 0x2eb62028a0a9757)) (q (w 0x128c54b88d70a85 0x20344098a1509ea 0x71c0098ba70932 0x235e13682ba838f) (w 0x187a5d3c2d70c39 0xd745ae4baf83d2 0x165c3644b5d86b2 0x16341b88369009a))))) (q (q (q (q (w 0x20542a5856b0b26 0x1bfc38c87291516 0x1d9c55a840b082a 0x20244088a8111b6) (w 0x205c1d288190fa2 0x2ec62b981c709c2 0x202c50c83591599 0x204c5408405081e)) (q (w 0x138440b88190026 0x203c40e8bb1038e 0x80420a865e9433 0x2af4369880706e6) (w 0x202440884df09ba 0x16342ca85930fa2 0x8041eb8a808403 0xdb41b883691016))) (q (q (w 0x20542a5856b06ca 0x1bfc38c89990e52 0x206446d8767156a 0x203c0e38817074a) (w 0x1e521b9c5731432 0x96c40282dd0b7a 0x175c15e85c505d6 0x2af440386190c3e)) (q (w 0x152c2c685930b2a 0x1aec4cc8729102a 0x20643358767156a 0x203c0e38817074a) (w 0xf5e1b980131432 0x93c1778309100d 0x7cc30c85d70b8a 0x1ca42648593024e)))) (q (q (q (w 0x1d9c55a86ff1332 0xf5c40a854b11b6 0xe9440c801306e6 0x202a1b9c1c7102e) (w 0xf5e1b2836d0fa6 0xf5c2b585731479 0x20542a587670e32 0x71c40b8819097a)) (q (w 0x28661b98b5d0026 0x84c0ed80310b3d 0x16342c98383077e 0x1c6439483df0ad6) (w 0x236c3b38ab50dc6 0x188c40a854b07ae 0xe941b98b5d1432 0x4c2ff8811102e))) (q (q (w 0xc640c81c7097a 0x1d5a109c40b16a5 0x202c2508795031a 0x11cc00984e11622) (w 0x20640e3880f0062 0xf5e0c6853686e7 0x203a50cc40f15d1 0x1e54335870707ae)) (q (w 0x1bd450c880b0942 0x71c239881511b6 0xf5e00980311032 0xe941b883690401) (w 0x641004abd8a96 0xf7c1f2857107da 0xdcc40e83d7157a 0x1ca440b83a50a96))))))) (q (q (q (q (q (q (w 0x1b8c37f87191332 0x205446d8767156a 0x80640c81c7101e 0x132a1b9c76b1431) (w 0x1bd437f845f14c6 0x103c40b83a511b6 0x11cc10084991016 0x4c40c81c70062)) (q (w 0x71e57d85ce8063 0x18c2100c5ed174d 0x9242dc43d79182 0x2c4a2d2c5a50ed7) (w 0x8ac31f48c18b42 0x132413788c2957b 0xc2c18986f9100e 0x63429b83d70e0e))) (q (q (w 0xaf416e879508fe 0xc430c861f0bae 0x1342461c4e10026 0x297a574c3d10792) (w 0x2ba43da4afb89fe 0xe3c5664ae9884a 0xf2c1b14b1188ce 0x2d4e13783029627)) (q (w 0x1bfc54581270a01 0x205c1d288db0eae 0x1406239880f08b2 0xf941f683e911d1) (w 0xe9429a8b851516 0x1b8c37a86ff06da 0x236c40a88170e0e 0x2cac3e888110cd6)))) (q (q (q (w 0x203c27085011016 0x159456b450188e6 0x203c00984a10f2a 0xc4280880d08e6) (w 0xdb458a85cc8acb 0x106a474c8150aa2 0x275c53e49819302 0x275e46d86f5101e)) (q (w 0xfa44eb84e70dd5 0x20541b6898107da 0x236c38386e30dea 0x20342b2880b0cd6) (w 0x2024408881d0a02 0x203c01885bb0fa2 0x2304540450188e6 0x1ed42a885cd080a))) (q (q (w 0x4c2f4880f1026 0x159640b80310a02 0x1bd42b288e91015 0x4c2f4847311b6) (w 0x2bea2b2c0310a02 0x1d92460c7b515d2 0x15441b685cd080a 0x2034460880b102a)) (q (w 0x11cc28085e90aca 0x140600980311026 0x205c2a887031501 0xab446e88048acb) (w 0x4c2be8b3a8ecb 0x202c40784e10a02 0xdf420c48e9903a 0x260629a83df086e))))) (q (q (q (q (w 0x16e43ba81e916b1 0x26044ebc3e707e2 0x2a042cb8a8b0166 0x18b42ca8817074a) (w 0x186430f85d70bda 0x1d6c37186ff11d2 0x204433588db0e0e 0x4c01885bb1012)) (q (w 0x203c40e84e10a02 0x11c00c86c891d3 0x101c20883ed07d2 0x2a043ac8a8b07ca) (w 0x1bfc37184e1074a 0x205c4c0c36d11b6 0x205438c836d0ade 0x202440885730ece))) (q (q (w 0xa92574c80f0fa2 0x15444c085d5049e 0x230c15e8805102a 0xe9454084050c3e) (w 0x20443b38663102e 0x4c01887d11012 0x2ba440784e10a02 0x2c42461c81d11d2)) (q (w 0x93c3b248e9884a 0x187c15e85510baa 0x109423580d711d2 0x230c40685010026) (w 0x14cc1a347658062 0x384330868d063a 0x1e5416e8805037e 0x11fc1da820b0da6)))) (q (q (q (w 0xd8c564847b08ea 0x108c146845d08c6 0x17342e782bd080a 0x202440888130c3a) (w 0x140440780130fa2 0xc4461880d103a 0x1cc05141bf86da 0xfc403e87750b66)) (q (w 0x16141ef83e507ce 0x17b431683631592 0x15bc0df85d70bd6 0x20542a8836d0ad6) (w 0x15cc40b857f0afa 0x203c01880131026 0x19ac3ad86bb103a 0x1c6446d86f50dc6))) (q (q (w 0x6fe3b2880b0ece 0x63c4038143063d 0x14d429c831312fa 0x18c42ca89d7103a) (w 0x187c2eb85ed0c5a 0x1c1c3ad81bf0c32 0x203c00980310cd6 0x230c406881d0a02)) (q (w 0x106c29788ee837f 0x139c2dd87d11012 0x20541b6880f103a 0x6fc26d81c91016) (w 0x203446d86e30dea 0xc7e01885011186 0xc7c1f6852d0dd5 0x2024408881506da)))))) (q (q (q (q (q (w 0x139c46d86f50b76 0x202c407881d09d6 0x20340df84db0392 0x6fe28080311186) (w 0x15920e4c5a30c79 0x4c0df80310bd2 0xd8c2d08a5e863f 0x1596211893b0837)) (q (w 0x17342b2831f1019 0x1864409857d0aa2 0xc428081bf0bd2 0x8ac5bc431f8026) (w 0xc7c26d8a5f0c7e 0x6fc2f48a710c3a 0x6fe00980310a02 0x151218fc26f15cd))) (q (q (w 0x12a448745018716 0x6fc01882c10b0b 0xc643d940138026 0x6fe22383628063) (w 0xd8a346c57f039d 0x1882375c93b16ee 0x176431847658bae 0x1c2e38585368eeb)) (q (w 0x98a3d9c3590a29 0xd942b5427f84fe 0x1b443a585e28fa3 0xf1e1e38a068bc7) (w 0x201e145843d0bc5 0x204621480fd08d5 0x18b631988070c59 0x12c2403c42908d5)))) (q (q (q (w 0x9d2258c35706ba 0x3bc15a48c3851e 0x23be139830891d3 0x14ea4bec24f0b9d) (w 0x110c219498188fa 0x1d1637a874493af 0x2b261ae85a1170d 0x295a574c40f08bd)) (q (w 0x4d40b94a579192 0x2c56207845c95f7 0x5d2595c5d9118d 0x199c17a4b3b81f2) (w 0x126427a8a9696b3 0x93c1594b5d942a 0x98434f86d296ef 0x1a7e2fa861c84c3))) (q (q (w 0x18625bcc45106c5 0x18625d3c63b117e 0x2482563c4a3158e 0x2ec62a285430952) (w 0x1cba5d9c6350c31 0x189c5504bb58dc6 0x103c5b5854b0c4a 0x1264160880b1032)) (q (w 0x192440d84730952 0x205440b8545074a 0x204c5d846258026 0x206a312c625103a) (w 0x4c58386250ca2 0x40c1714625901a 0x2a542d88ac68c4f 0x4c40986491036))))) (q (q (q (q (w 0x20744098754958f 0x14142a04bb7958e 0x20745db8bb9952a 0x204c5838625158e) (w 0x110c54346258026 0x2c1e2d08363158f 0x2c0a5dbc6530025 0x206c50a84a309ea)) (q (w 0x29ca5ddc8130c92 0x13dc40982c1160e 0x2ef627b8542960f 0x2edc4078bbb103a) (w 0x2a5a5dfc6250026 0x285424c84a3078a 0x2efc1c982c1160e 0x203c5dd881d09ee))) (q (q (w 0x18940098813176e 0x194c2a2880e960f 0x15025ddcb070026 0x192c4078a9509e6) (w 0x18940098813103a 0x203a009cbbb160e 0x2ea40094813976e 0x4e4098b070c4a)) (q (w 0x9ea312c44d0bf5 0x204e15982b901f2 0x131a40ec0ef02f1 0x2dfc3184ba98256) (w 0xac061819a96ff 0x20d419787b6976f 0xa1a5ddc4e109c6 0x77410b83c1087e)))) (q (q (q (w 0x1f5a0abc15902ae 0x126c2374159826a 0xa1e2778ad0842f 0x2e721e0c2d31065) (w 0x1d3a21fc4e1121a 0xe94264490d964e 0x2c9e1f8853895a3 0x29f20acc13702b1)) (q (w 0x2c41314bbf891e 0xb3418e83469783 0xd1c14486309787 0x90c32c4bc5863a) (w 0x23d45ce4bc78482 0x141c1b148f58626 0xefc2cf4bc98a16 0xc3416583469797))) (q (q (w 0x90412181a2979b 0x3400587d6979f 0x17325e8c0071056 0x10ba5e9c44d0886) (w 0xa3c31f4bd58886 0x28062258a0097af 0x2cb25ecc13902ed 0xe942c94b2d8886)) (q (w 0x14dc48884c497b7 0xdb43b68a189223 0x132c4b1845c8edb 0x5240a287d697bb) (w 0x12d41ac84b897bf 0x12e64158bd0896b 0x2f460b480b902d9 0x29c0f7839d1535)))))))) (q (q (q (q (q (q (q (w 0x2f8611386409537 0x2f8e13585ed0b9d 0x2f960bc802908dd 0x5940b3822900f1) (w 0x2fa6095899497cf 0xb144a084a10f41 0x2fb649d84d497d7 0x170a5a5cb4b0c31)) (q (w 0xa4c13c47178e2e 0x119c5db846e97df 0x304012819e976f 0xaa4332857097e3) (w 0x2fce34c82388ccb 0x28325fac3c50805 0xa3c19c4a0d81f6 0xabc1844bf78446))) (q (q (w 0x24b6162892c97f3 0x67a5fdc9d708dd 0x11145894bfd8182 0x9d2589c4d909ae) (w 0x2ffe2ea85cd0526 0x27a2600c5990c5d 0x5e40bb81010296 0x2836494899b141a)) (q (w 0xdda4adc0fb12b5 0x11c42358c03871a 0x301e21285d4980b 0x10942e682930ba9) (w 0x302e10789a89813 0x109460482750ba9 0x24b6322892c981b 0x266c0a5814713d1)))) (q (q (q (w 0x40407d87e4981f 0x304e0c6879e9823 0x305618881830691 0x26ea5f5cbeb104d) (w 0x15242c949bb8296 0x96c15d89c6982f 0x1aec35682f3049e 0x9142128c15138a)) (q (w 0xa4188877f08e2 0x20f43e08087004e 0x53409d8c0f02de 0x24a44078645024e) (w 0x27144e7892c82df 0x1dfc4ff82450312 0x27a4042805d00b6 0x3c407d89c70f42))) (q (q (w 0x5d406b81030202 0x266c4948a0d02de 0x3ec0ba416f901e 0x5be291816e901f) (w 0x24a63ce80fb0f25 0x794496c27b0569 0x266e5c181cf035a 0x27160e281bd1351)) (q (w 0x18fc31e83d10a29 0x273e2e782fb138f 0x171a4f4c54b0b85 0x263444e4a0d84b6) (w 0x30564d885c6981f 0xa9260cc699046d 0x1a3c11b4c1b84b6 0xd4c2aa89a88d1f))))) (q (q (q (q (w 0x1cf62a5873c9353 0x30761cc838f08dd 0x300a60fc23105e1 0x300e238846b0052) (w 0x30864cd80271705 0x135a611c2451739 0x2422612c13b0a06 0xc0a613c0ff01f2)) (q (w 0x111426b459b8b36 0x41a582cb050862 0x5ea614c0030012 0x6e45bb4c2b984e) (w 0x1a64334823705e2 0xacc07f8bfc96ef 0x11142184c2d8572 0x30c60e18884985f))) (q (q (w 0x30ce128831505e1 0x190205cc0b902e9 0x176443f45a78b4e 0x2c343ff4c3590f6) (w 0x152c43c4b0d8bd2 0x30e62a585c4986f 0xf8a61dc5e91545 0x1a5411e4c3d86da)) (q (w 0x24ce0e189328d2b 0x1f02618cc31104d 0x27d45834c3f8646 0x2c1e09c817493eb) (w 0x186a620c4ef0a6d 0x5341824c4383d2 0x27ce4f98646988b 0x1c3824c478626)))) (q (q (q (w 0x2102624c8990016 0xc22625c00d128a 0x51c3434c4d829a 0x31462078a9e989f) (w 0x10ca629c1490609 0x23aa62ac4cd088a 0x5e2475c5cf12da 0x31415d4c57804e)) (q (w 0x1c2e385860c98b3 0x27ea62dc2950601 0xcb45d149fb918a 0x317e222842e98bb) (w 0x318626c8a0b0761 0x81a4fbc9f70bf1 0x2af431d48f391e6 0x318e2a784cd157b))) (q (q (w 0x17da62dc28d18b5 0x138c3e745f793ee 0x5143f449f789c2 0xaea632c83d0292) (w 0x51417e819d18ae 0x100a17ec0ef00be 0x123c3cf4c5786ba 0x18542e64c6790fa)) (q (w 0x138c3dc4c6988d6 0x1b6c1f04c6b907a 0x31be1d283de98db 0x203a638c3a507c1) (w 0xf3c0b64c73826a 0x301263ac50b0a86 0x5144074c778852 0x31e60818954901f)))))) (q (q (q (q (q (w 0x255263dc3f10a75 0x31f60818085010e 0x5ea63fc10302e9 0x9e41814c818052) (w 0x32060808c809907 0x21fa641c9a31905 0x27de4fb87bf09de 0x17744008b1b1151)) (q (w 0xc12642c5570bb2 0x321e0a4817700b6 0x146a644c2790611 0xc0a645c5411492) (w 0x18f25f8c17717e2 0x152c4164c8d8bd2 0x32461b6882c991f 0x2a425f8cc8717e1))) (q (q (w 0xc021d0c3a70742 0x67c18443a78652 0x2cf62eb8b3c990f 0x276e00489db18c1) (w 0x324e1ab83590a35 0x29524c8c9f71321 0xff41b14c959926 0x24ec28a4c9787ee)) (q (w 0x114456183cb1242 0xe1c00a80329933 0x5433681a2802b 0x5604980950422) (w 0x76a019c35918ad 0xf408e409386da 0xe1e2be85b88423 0x19b631e8c990c81)))) (q (q (q (w 0x18f262bc5830b71 0x2b5a64cc5f50652 0x14ac0b78ad78ca6 0x327654a853e9937) (w 0x2b4264fc18714f9 0xd8a650cab512c2 0x50c26a4ca387fe 0x1c5e38b856a994b)) (q (w 0x10cc3e9800506ed 0x32a6198863e994f 0x1ab411c804705e9 0x163a655c1fd1196) (w 0x1a5c11d4cad83fa 0x1a6e34d8658995f 0x190a48bc653122d 0x2cda658cac30666))) (q (q (w 0x32ce0c68653058a 0x234e2a588d30ed1 0x32d641984850f2d 0x303a65bc19b1859) (w 0x1e8265cc88308fa 0x222a65dc47d090a 0x32f665d87ad08fe 0x32fe430848f0f39)) (q (w 0x316607c8c591675 0x29242a0839516f1 0x32413d4b798a8a 0x15ba660c2930b96) (w 0x52c0cd4cc386da 0x32fc4364cc5828e 0xa4c1594cbd997a 0x13d41d784d2998f))))) (q (q (q (q (w 0x1eac23f88889993 0x33361bb846e9997 0x333e1ab8a93121d 0x103c57487450b91) (w 0x5240a289548e8b 0x2642668c10311ca 0x23da669c4db09aa 0x28442a24cd589f2)) (q (w 0x336624b8a0099af 0x20ac2948a411046 0x3b43eb4cdb82de 0x11945964cdd81d2) (w 0x31560638c54965b 0x309a2d4c5610b51 0x32ec65f4c278206 0x32fe0778cdc9977))) (q (q (w 0x2e72584c5ef1611 0xfe42d24b9d8c9a 0x1fee00687fa8b4b 0x2ba23bac6490ee9) (w 0x3b45b64ae98a4a 0x1d66293875899bb 0x28625cbc393172d 0xd6c5a64a198a4e)) (q (w 0x2f0e3248bc2969b 0x26a2615c8e51855 0x194c2de49a98332 0x2c064c48b008b7b) (w 0x178a20cc3510831 0x149c1b945e38ab6 0x2de62af8b7886e7 0x300a658c1b31961)))) (q (q (q (w 0x51c4ed4cdf804a 0x29ee3248a7a93b7 0xf5a5c2c5291709 0x147c21f43d78c9a) (w 0x2f762928bdc887f 0x27125e2c64d1789 0x155c58d49c58326 0x32162ed8c849637)) (q (w 0x1c725aec4a316b9 0x149458a471d8a52 0x23d632688f4962b 0x2a02611c64d1845) (w 0x194c21f4a818a4e 0x1db6294876c887f 0x311a59cc64d1671 0x14a45b54c478c9a))) (q (q (w 0x3386188876096d7 0xdb41f8807f07c5 0x17f42e74ce38a42 0xc8c1eb4ce592da) (w 0x339e26d84d487af 0x2d0a674c54b0ad9 0x33ae0bd8b438006 0x1dc2676c3f10f19)) (q (w 0x31413d4cef87e2 0x9ec00281ce99e3 0x33ce1b688a884f7 0x2cea67ac0250571) (w 0x31c2ea4cf7826a 0xad41498cf099f3 0x3e40ce4cf182f6 0x3e45728b3a99f7))))))) (q (q (q (q (q (q (w 0x33fe271877c99fb 0x2392680c0ef02e9 0x24b2681c1031842 0x78c0e7800501fe) (w 0xc643ba492d9026 0x341e19a863e9a0b 0x1c005800d0e25 0x3e45724d09913a)) (q (w 0x342e0a5817695cb 0x34364388ae910c1 0x17644374d0f9112 0xdb44524d1190d6) (w 0xe761ce80429a27 0xc0a68ac0bf0605 0x3dc15a4ab39566 0x34662d186409a2f))) (q (q (w 0x346e137855119c9 0x72268ec40f0b85 0x284268fc5a30bee 0x78c0944d218a16) (w 0x17644504d23863e 0x682692c89d1132 0x1574003800b001a 0x34a613387fa9a4f)) (q (w 0x1ada695c4470bf5 0x176441946b78d02 0x32d665a88229a5b 0x2b52697c4250b99) (w 0x50c26b4d31884a 0x2dfe49f8b7e9a67 0xad269ac26f0601 0x4a613781290056)))) (q (q (q (w 0xac0e68d290569 0x17de2fb863c8057 0x34de2a78c550c7d 0x11ac238838d140d) (w 0x34ee266842e9a73 0x17ea67ac02719e9 0xad22fdc26f04ce 0xbfe13682ff017e)) (q (w 0x339a69ec40f0e39 0x1d743ba4ce7880a 0x2cf4318475d8c92 0x19ac37f875b098e) (w 0xdb42b84b3d91b6 0x186c312861e9a7f 0x350612d82a68c4b 0x2a8a6a1c3290605))) (q (q (w 0x18c4ff4af395e6 0x13cc51d4d4580be 0x5bc3d28a3b89ea 0x15140b74d479486) (w 0x13d45088d471a93 0x1e740b787a51486 0x4044944a438a52 0x3fc3c9492988b2)) (q (w 0x343c94d4781f2 0x1e9400387a50016 0x353659285d09a97 0x353e00680070339) (w 0x152c65687410b89 0x8da6a8c25b0e83 0x186a39fc5c50e7e 0x2d8c2bd4d538bd2))))) (q (q (q (q (w 0x355e1d288709aab 0x356630c853d0c75 0x35642b185f31529 0x279c1524d598b72) (w 0x96c2a581c3195a 0xeec21d8b6293cf 0x17141bf81df0af6 0x15b42b885930b92)) (q (w 0x152c0fe89e7046e 0x1a9c39688d1124a 0x96c15286a31362 0x184c0e446a38386) (w 0x207c0fe882e93cf 0x356e32788cc96c7 0x1e645dfc64f177d 0x1eaa6aec16f107a))) (q (q (w 0x2efe0b78889177e 0x1c3c3f484e30fc9 0x3400387e89abf 0x6043b74d618016) (w 0x193c4674d63830a 0x31be2938c6e9acb 0x20ba519c5271465 0x2c0074c7198e2)) (q (w 0x35864418d609acf 0x2c00680070dd1 0x346244d699122 0x1ac635882f49893) (w 0x1a5e11c869707c1 0x229a60ccc190c8d 0x13526b5c8330386 0x35b62128a0b1a72)))) (q (q (q (w 0x35be1c78399116d 0x35c61c58393116d 0x8ec11b80491815 0x302e34783448093) (w 0x239c2b685d71489 0x231433187190c16 0x35ce1358456948b 0xaaa6bac02502e9)) (q (w 0xa240d14d7784b2 0x25ba144c55b03ae 0x28326bcc9170bea 0x140c31f4a0d881e) (w 0x35ee437885f0f7a 0x12b430e8b790c3d 0x24ae2eb892a96f3 0x26e1cb809b0081))) (q (q (w 0x35f62b1855f0c31 0xf841b683a51145 0x70c4514d7f87c6 0x360611d88e1105e) (w 0x24326c1c74f115d 0x142c549490d8c9a 0x361624d88650f7a 0x12da59bc2c7166d)) (q (w 0x6c450b4d87889a 0x2d665ac84c8942f 0x1b426c4c6c50b79 0xb4c2de4d8b89ce) (w 0x2a7618e8a9c9b1b 0x4e45f8cbf102e9 0x13ac27386d29b1f 0x364e21e85e29b23)))))) (q (q (q (q (q (w 0x2aba4bec5d712f9 0x13ac6c54aaf8916 0x36562dd88129b17 0x8dc11c80190395) (w 0x4f609e89088397 0x72a6cbc0b30831 0x163a0e5c6590d12 0x337448446898e5a)) (q (w 0x1d6c5b98a7c9b33 0x4dc51f4b738cd6 0x19ac5b989a49b37 0x2dce256861c934b) (w 0x325a2cec67f0b39 0x151433fc5410a0e 0x367e5988a931b3b 0x36862ea896d085d))) (q (q (w 0x19aa6d1c3f10ef5 0x16242644da59246 0x325c2a24da78c66 0xcc4199869c9b53) (w 0x36b665e87529b57 0x179a6d7c4e31751 0x252449c443b8876 0x128c2a04949857a)) (q (w 0x10042a14db19606 0x36b60b78dac9b67 0x15042a184a5192d 0x36de2f4863e9b6b) (w 0x23326dcc25b0d5d 0x165432b4dbb89c6 0x15c40fe854c8caf 0x39c00b801d047a)))) (q (q (q (w 0x9645e386850ce6 0xa941548c1b04a2 0xe9409940e78386 0x36fe04186549b7b) (w 0x8f412c8bc7008e 0x8dc6238c3305ea 0x218c426886903fa 0x1a640e183130fbe)) (q (w 0x193443386470cd2 0x191c3628ada808f 0x15c41bf857a95b7 0x11c4374dc18ada) (w 0x202c411883902de 0x1a3e347874e808f 0x183c31985971635 0x1d443ad82510bbe))) (q (q (w 0x19343358c470ea6 0x8b42d445978626 0xe641cd85b9014e 0x165c49185df9402) (w 0x2c0c2a284db08e6 0x9043bd8401162e 0x70c347823f048a 0x21bc3ef8865109a)) (q (w 0x32b22cbc86903fa 0x196438a8599036e 0x96c12c86550cba 0x1d8c65582f11866) (w 0x1aec0e081bb0d5a 0x7f4189874f0d1e 0x24e42cb88668e2b 0x11c405882310da))))) (q (q (q (q (w 0x2dfc34845979072 0x2de43ce4b7f846e 0x2dfa655c2bd058a 0x1e74256854109b6) (w 0x193434782bd058a 0x2a6c2dc468f8626 0x12b41e883d316ff 0x10042a28543142a)) (q (w 0x219411f82450ef6 0x70c65587149b87 0x21a40fe8dc30d1e 0x218c42680470b2e) (w 0x21bc40588230fbe 0xdac31740479072 0x249411e436b995a 0x1a3e27086308b2f))) (q (q (w 0x151238ac1fd13e5 0x142c50a49f3942a 0xd12655c5430a8a 0x1aac38c8d8d01ce) (w 0x191c3b386c50d32 0x218c43689390ca6 0x208c430816f0fbe 0xd142de80e69b8b)) (q (w 0x93c38a4dc78ca6 0x15b42a4895910d2 0x70c2f4861b0ae6 0x372641187670e32) (w 0x21ac12d871510d1 0x1c646e382bd1b92 0x1d9c36286990d56 0x5bc3ef88630c8e)))) (q (q (q (w 0x371441188610ca6 0x219c023880b1072 0x171421d85c89b8b 0x2b5c22085e48877) (w 0x1d34073848f0d6a 0xbac11b82430cc2 0x231438c88e71836 0x191c3b386990d56)) (q (w 0xc3418786530386 0x163c1dd859e81cf 0x39c43345e58b26 0x21846e2886d1272) (w 0x202c023862302de 0x218c3ef88391046 0x1ad62a887fe81cf 0x17a46db850f0a06))) (q (q (w 0x10f42208a9e9b8f 0x171c2eb85e71af6 0xbb400b865d015e 0x8dc11d874d03f6) (w 0xcf419d81a30cc2 0x96c60d82ab0586 0x1a643558dc710d6 0x70c55a86471362)) (q (w 0x188c3ef8863109a 0xc2c430865302de 0xc443de830d061e 0x140c4f742ed8bfe) (w 0x39c1768866953f 0x202c41188391b8a 0x24ec31f40e7808e 0x35ee0fa823685db)))))))))) (w 0x18fa6e2c0c904e9 0xe6c4904dc78bde 0x1f42a28543014a 0xdc990ca))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,770094),(10,203543699398976242476939802418115188018589915515330574),(16,11275657353),(21,68915671629080378624761991),(24,63145348290971402350547985950191345693),(25,123159598211216),(28,115154907121677145612156960),(35,1135024766325276758),(36,3367548648892260790728930442054176270729756678),(73,891425031574011810672575963208),(77,941344690694856838),(91,8117522241875204046988),(92,10067550355),(93,116560246309013),(115,1008923976758902870),(122,14698373270),(148,1094477526137757831),(158,64684431138816591129526358),(171,212523165492200682788326650029407069528578917757329434),(172,819741454247182390),(183,1835103),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(223,1103507267192979656),(227,75264598406563314047271062),(228,139104597016749),(229,411078048925814595148352666896638757109794),(231,11275657350),(232,12215181446),(236,6937420966373282454330931436748870),(237,891425031574011810672575840326),(256,1121529912375042229),(258,12483657899),(259,11544125578),(260,12483649674),(264,7969898747490334834833),(265,284756435538809090376894529542),(267,1013428126947156118),(294,101716705247376),(304,16617053857906804222975521130776256530),(305,282280554095039643588122443794),(306,11289920815357093109778),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,8929061900174174257319),(319,282280554205729115229634494482),(323,316950432568012044582781190173),(324,14905496164052754554914),(337,1504253958830006342),(352,133605763907630),(364,100616656593031),(374,9335151504965135564988),(382,842273747109109913),(383,6936818046012461760659),(399,1094477526137757864),(426,14794739153262386675778),(437,517289350215702010939158209096960151347247),(441,4722884453457749278807),(451,1121526063547621552),(452,2596457949339663019897467078934560),(462,1049431082355728518),(464,247615514129579596624601300998),(467,1139513522210095274),(469,123709823754443),(470,13318999609771288756258),(473,13466573562360965169186),(480,1116992766971658265),(483,1026942225639629000),(491,4612208486565456117789),(523,916177787583101432530488442964),(524,282280555275775397087943393298),(525,76473745663674071199154376),(541,921139219441970303187357696050),(543,37782510941179011878223904),(555,1139544311555596466),(600,1117015867454570701),(602,1117015867454570648),(604,819754099772031030),(632,2515266406971510306941989988876316),(638,1026942225773822109),(640,123709555286215),(651,1135030266232520860),(652,1094495120471548054),(654,9298167940976341516444),(678,194621209395299),(679,136355885244595),(680,227),(690,76473745663674071132037320),(692,101167352135857),(700,931039717589282765552942252104),(701,1621361843598065704),(705,136355079848104),(706,16711950537),(715,1914055682974597134),(717,1139513522008572042),(718,269902968788123804504984715298),(719,1639378441399271468),(722,127557107556497),(723,1139531665762648237),(724,138554371711148),(730,1121530463540412625),(734,1441205211099496473),(751,5111731788788366880851161389596817),(753,297140974714950986839901093940),(754,110025605586145804856688682),(755,13724936103172250435636),(763,9335169527061367193780),(764,1117027414004367540),(765,9298262511619103187123),(766,1135043461982617780),(786,9298280542513306992820),(787,7932933216593492770967),(790,4237315833064303522959802078134545244209348674),(803,28992077918),(810,14351864145614343323654),(811,14020629008228683849788),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,31133455732197912253612054),(819,2842939),(820,3547451),(821,27717009502),(822,9335115476167445512380),(824,3514641),(825,3186967),(826,3186971),(828,3318043),(829,3514653),(830,14499591230488700059682),(831,8412728726288996737169),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,10336018579),(836,1914089222441812010),(837,122407429021691294629068866),(838,136904835391622),(839,114852675792886372848328764),(842,4722789847075960176654),(843,28412708573288342992797710),(844,3547439),(845,11326751249810657181730),(846,963869287847886934),(847,1139547609419415733),(848,3383607),(849,19940752678828459972228400124432670767),(850,3121473),(853,3547447),(854,3383611),(855,4722789854223926706202),(856,18136064226218758803505166),(858,1099011914372661460),(859,11695686131284848214050),(860,80273610948675),(864,255044362147287244147764895758),(866,3547457),(867,13624361099),(868,2028448957264014187361744988487686),(869,76473524203656097062863002),(870,14647165200672710262850),(871,3318099),(872,14942313105852063088706),(873,15052993570294320398402),(874,118761685926041),(875,80273610948709),(876,9298276040561604878514),(877,3383631),(879,1508769654561849426),(880,3481935),(881,3514703),(882,3187027),(884,80273610948710),(885,76473745632148873740386504),(886,3383639),(888,3449175),(890,3514711),(892,3383643),(893,5534599734548390174802),(894,3039579),(895,3514715),(897,134156727894099),(898,1089951383434608754),(900,8929066404872709161106),(901,2596448045819348736855267885908000),(902,3514721),(903,702641815480746012),(905,1116972981198831736),(906,38689574254271261716135983),(907,35063091988392191936053318),(908,3449191),(909,76473708765686722736128212),(910,264950604278852041718247383122),(912,80273610948714),(915,8412683688093364576391),(916,3416427),(918,3481963),(925,136355885326525),(926,11621966739224950030378),(927,287236849347309189185243791398),(928,287236849716500806075570077743),(930,284755831186615783449415794710),(935,1441220604195176496),(937,4722911482202540408888),(938,1139536065151574225),(939,563003285842886688),(940,12322906983029065572432),(942,4612231017210527318076),(943,1228939),(944,576512433376854048),(945,3383659),(946,1121523865061097589),(947,28186771550),(948,28455207006),(949,1062977069368320145),(950,34760417753075723381850126),(953,6490997537324055928356931486810144),(954,14020088512500852293692),(969,684627416971264024),(985,8265136760399987286172),(986,1121521666105204940),(1000,1612398074985767010),(1001,8929206035155875692742),(1003,819735405792378934),(1005,837749804301860922),(1006,837771247530205330),(1008,14315123807345938333762),(1010,981864992377716826),(1012,1008886590141939808),(1014,16376553682),(1015,7822338331537795268742),(1017,990912328303599755),(1019,824256598411174023),(1021,1026919683100868776),(1023,9003105606939157643476),(1025,1135006073687965820),(1027,1094493471136465043),(1031,14429937811),(1032,1094493471136735379),(1033,8929061902373466046630),(1038,12282175630),(1115,1094495120471548102),(1116,196819561537603),(1117,139104060383445),(1118,196819561537571),(1119,125359158403281),(1120,76473745663674071132086487),(1121,851282596369686674),(1122,3449209),(1123,4464634531777025081376),(1124,1026940026482163865),(1125,3383599),(1126,4722803383716721328160),(1127,4722803383716452892704),(1128,3481959),(1129,38689869460746878073749542),(1130,100617260548153),(1131,842273746773524627),(1132,11142297321521979711530),(1133,28723642462),(1134,4722789852024635015190),(1135,8412683683694915035271),(1136,11142315338119512449038),(1137,1094477525801844870),(1138,118209782169742),(1139,1396182408629731366),(1140,101167352135833),(1141,9298276039463032791218),(1142,118211527385238),(1143,1094477525197996179),(1144,837771247731761298),(1145,139104596877450),(1146,4611951757196500664346),(1147,1026944424864342170),(1148,1121523864993988761),(1149,1121523865665077401),(1150,123709018415257),(1151,136905573990601),(1152,14429659278),(1153,14429667481),(1154,972895730502123655),(1155,84672663699510),(1156,963850593868234838),(1157,2892097),(1158,563001634427699248),(1159,15101264073),(1160,2596388618048186549767876863672352),(1161,3416379),(1162,123157785616442),(1163,16913268865),(1164,123159933100122),(1165,120960977158219),(1166,1134987379708313724),(1167,2028448957264014187371642338213922),(1168,1139536065151606984),(1169,14631485535),(1170,3481903),(1171,139103590367388),(1172,968357492902936600),(1173,136901546647641),(1174,8929061902373466046641),(1175,16980418780),(1176,9335065931624279081170),(1177,38689426680315922522431502),(1178,1544761063621574670),(1179,2810191),(1180,1117010367546572857),(1181,1139536064883155144),(1182,9150593984536427307062),(1183,3416445),(1184,1117015865104793657),(1185,16980418748),(1186,12550611091),(1187,1139547611231617208),(1188,626471110423942711376702259257),(1189,133606032556210),(1190,16309330098),(1191,842270997189091467),(1192,120409073827982),(1193,986407080079573139),(1194,824241204979908742),(1195,102814740168794),(1196,1139547611231699122),(1197,14698602643),(1198,2892111),(1199,8302030243598127038518),(1200,3416411),(1201,2842967),(1202,133605831188693),(1203,1139547610023657656),(1204,136353804197974),(1205,1139547611231748312),(1206,133605831123122),(1207,16644833409),(1208,981847947531182163),(1209,1089990963436904531),(1210,138548934582331),(1211,563001633689305117),(1212,102265051201597),(1213,1089973374874959933),(1214,133605830336563),(1215,138548934950973),(1216,871548477747684348347026112544),(1217,121508115734677),(1218,1008869545362612320),(1219,134704738697353),(1220,16309330130),(1221,9334975834338937225364),(1222,16711983288),(1223,1855553418979311648),(1224,1135030266030686301),(1225,11585037196439035699226),(1226,94905289007684416478355482),(1227,11806492698715896414225),(1228,3449203),(1229,8929061901821495361670),(1230,15200693644016407478328),(1231,120960977182803),(1232,138554371571884),(1233,102816753819802),(1234,316950433453469274220672811040),(1235,16616688732438838669006218255830958086),(1236,29922832695026112912244742),(1237,2170465435547780508135207559380998),(1238,842258352066740240),(1239,13208332681418425950255),(1240,3416435),(1241,11142315338119445266446),(1242,136346555850807),(1243,38687840053155602192662542),(1244,13651153631026661179442),(1245,1008926723457204320),(1246,7505387898412236316570225952514146),(1247,136349642858551),(1248,1116994970223206443),(1249,1139541012618371282),(1250,2089335797133173826439968242941962),(1251,76473561110659443088392348),(1252,120960977617083),(1253,11437445227251558113302),(1254,11142297321521912561678),(1255,42041784876348427154792627861454028955),(1256,11806492734450561318944),(1257,139100838338653),(1258,139104597278781),(1259,1089990971155439762),(1260,9335079442422691348680),(1261,1794195),(1262,1117027414004408500),(1263,990912328639144083),(1264,139104060407989),(1265,11585073225236054728730),(1266,13355929156954310008879),(1267,9335174025709970989229),(1268,13651113095330943262802),(1269,1103514963975757970),(1270,13355960682153647882282),(1271,139102986403949),(1272,35063092006408789468790858),(1273,1121521666642018508),(1274,93699757370984193409343538),(1275,1135026963334570077),(1276,1121530461929537689),(1277,15533261962349013303352),(1278,136905573990505),(1279,1094495120404332698),(1280,8412728729038447386824),(1281,11476779147),(1282,118211594215559),(1283,1026942225639637192),(1284,118211594494102),(1285,120410617782426),(1286,111829918476942290041921591),(1287,1261591),(1288,1026944424662982860),(1289,851282596235452572),(1290,1121521666642092236),(1291,136351858401432),(1292,12618090917005437370455),(1293,1026944424931451080),(1294,113643749955257344492765209),(1295,833265998702715032),(1296,136904768684149),(1297,833265998635532440),(1298,1914089222441615402),(1299,12416508038),(1300,824256599552082054),(1301,100617260548230),(1302,12282126470),(1303,981864992377716831),(1304,15369715807),(1305,1558304301049856026),(1306,136354072559711),(1307,11806492700365767835677),(1308,1013428677844312214),(1309,1026944424931451089),(1310,9298280542513307254996),(1311,10335953035),(1312,119858982019126),(1313,121506236194840),(1314,8539496120686536751460354921783334),(1315,1094477526070509718),(1316,15101264077),(1317,15369683039),(1318,963850593868234847),(1319,7895900098164249673823),(1320,1094477526070542490),(1321,129757941997617),(1322,15101296841),(1323,1026938926232289433),(1324,221199),(1325,117657408626704),(1326,14362075182),(1327,1139547611231781084),(1328,117657408626737),(1329,221207),(1330,684577383084515352),(1331,1103503417425625244),(1332,4650209049288385189583074884517069763633700946),(1333,103366643826845),(1334,1094498968963555482),(1335,1139544861244612796),(1336,136905573990569),(1337,9335169527061367455961),(1338,8154384215269987958920),(1339,1094498968359362743),(1340,123709823754385),(1341,4612231017210527285304),(1342,4722803383716721393696),(1343,4722789871818260496410),(1344,576519582350270546),(1345,563003285842837578),(1346,247615514018863101733507317766),(1347,120960977617100),(1348,1441220603993653277),(1349,12765709902292852490266),(1350,120409141239986),(1351,1121521666105114777),(1352,2028466291749516060052333485178886),(1353,1026944424662892697),(1354,125359426797777),(1355,8929215044004330766538),(1356,134702725243050),(1357,8597119583838369095820),(1358,15089999657227509891106),(1359,1139531114865729645),(1360,287236849347507371761057022026),(1361,1099011914909311159),(1362,14698127502),(1363,6604510890821127954454),(1364,84672462856331),(1365,102815746965565),(1366,136905572950073),(1367,106390195037559124553965600),(1368,871548477747684348347361263641),(1369,846779546229637291),(1370,27918336094),(1371,4722789854223926640666),(1372,4722929496601989464156),(1373,38690238350587407785787421),(1374,139104597278893),(1375,118761685459027),(1376,23287824478),(1377,1139536064882999453),(1378,139104597278925),(1379,990912329109119180),(1380,1139547061408727245),(1381,4722789853673566847002),(1382,118761685926088),(1383,1950127361886519325),(1384,12765628835850359627802),(1385,14161469587),(1386,118761685926023),(1387,436900847076179993),(1388,1121530462130856089),(1389,616567888761919252996142104608),(1390,15101296729),(1391,118211594485849),(1392,1121523865061089449),(1393,1121520017039089872),(1394,101167351947411),(1395,101167352135848),(1396,12618090910408166268950),(1397,130307229089997),(1398,824256049930616982),(1399,950360688727310483),(1400,1121529913046130869),(1401,73450582312183786861117594),(1402,1121523865061335251),(1403,14698127510),(1404,1121520016703504584),(1405,86321730314382),(1406,14020628948305098539068),(1407,990912328236220554),(1408,9298276039463033012434),(1409,125359426863316),(1410,599229175598864247485581377675),(1411,12550643862),(1412,1139544312226996437),(1413,1013428127954256072),(1414,626472924476854023359899058390),(1415,1139544312227045589),(1416,128107601912018),(1417,8412701700842472407194),(1418,12618090910408166268998),(1419,15101239504),(1420,102816283836554),(1421,2454431560583041301546289728946210),(1422,1228827),(1423,4464634531777024884761),(1424,128108205834441),(1425,7896026202252887867535),(1426,14161502355),(1427,106390194929471084095078417),(1428,120956816359563),(1429,37783396492985339107278880),(1430,119861331779735),(1431,133597307232307),(1432,123708816728209),(1433,11544125583),(1434,123616539322239865447612450),(1435,4722911470105294929952),(1436,563001634427633696),(1437,12282183827),(1438,4929066279031579845472555744329754),(1439,134156726722611),(1440,9335043405927614472370),(1441,981886983818403975),(1442,1228815),(1443,133603012305043),(1444,100615380738099),(1445,76171514204269013838307544),(1446,1135044011537137865),(1447,37783396497488938667343897),(1448,990912328639324365),(1449,1094478076094898330),(1450,1950129011422593056),(1451,4722929496601049923644),(1452,232760536037143348928926007322),(1453,576512433376919584),(1454,75264561522086766345658570),(1455,1089988771796639931),(1456,2028466291749552949036331521163270),(1457,837769589873303595),(1458,13318846477486608433158),(1459,269902968788159846498022473772),(1460,259998239548003133278107533346),(1461,34760602292582301121052759),(1462,10067517575),(1463,120960977551547),(1464,127557308907629),(1465,1121530462734844057),(1466,1121515068766970065),(1467,1072111691360620170398830813226),(1468,136904298659993),(1469,1441253594174554144),(1470,118761685434451),(1471,8707800048280626405516),(1472,940909693458729988909940834361),(1473,8929061901822569136274),(1474,12619077197077225750535),(1475,9335169527061367455956),(1476,103366642786331),(1477,125359426863319),(1478,7627107077052457967525339046019156),(1479,10066550799),(1480,1139544311555875029),(1481,2028466291749552949036883760136210),(1482,8929215044004330766540),(1483,1089990971021205705),(1484,152227352245898735853438927594917568786319055415146388936003821640),(1485,11806492736649853075488),(1486,1441220604195110944),(1487,1139547610493149365),(1488,1139547609687875765),(1489,8929070911221921120426),(1490,76171514204266814009647305),(1491,76473745668182069678473425),(1492,104575551798932480008347677),(1493,4722888963654916227154),(1494,120410281820243),(1495,1121523865061040297),(1496,1139547610225058000),(1497,9335174027911947329752),(1498,2974031),(1499,972895730300936330),(1500,1139536065151566033),(1501,57128644878783260614418486),(1502,139103322202320),(1503,73148276912643758413807648),(1504,282280554095039643588122443803),(1505,1441220608355901472),(1506,14020966716625668972576),(1507,14315123789751940145186),(1508,1026944424931295389),(1509,1639378441399312428),(1510,11806492700365566509081),(1511,14905419600110645796898),(1512,990895282651816076),(1513,133605831155925),(1514,981904030141407378),(1515,1139544860908757171),(1516,12550643854),(1517,1630361895557619754),(1518,27506309415048039130251290),(1519,842273196279382070),(1520,1139531664621707437),(1521,1121529913046163637),(1522,118761685434503),(1523,66498447057536491931697290),(1524,94905289007702009469853725),(1525,8265118744350733107257),(1526,9335079442422691332250),(1527,1103514961828012178),(1528,12617998490),(1529,1950085030084952078),(1530,1008921229120831632),(1531,1135011021960126620),(1532,6899906535768877908119),(1533,73148055835491134084399250),(1534,98416425255046),(1535,8966135548799832473746),(1536,114852675792886373519163437),(1537,118211594076303),(1538,118211594076294),(1539,1094498968963571890),(1540,1094498968963571893),(1541,38687840089184949303066662),(1542,73450582456316567458594962),(1543,15369437304),(1544,981902926401323098),(1545,981868288160776225),(1546,1878064824006098994),(1547,1630427866859126826),(1548,4722789847626051567654),(1549,11437499272096421175334),(1550,128107534688406),(1551,94902890714777104454901799),(1552,8929061901821495361679),(1553,11806479189566281744401),(1554,139102919409821),(1555,100615448510550),(1556,963870386017198219),(1557,824243403734728790),(1558,101167352037514),(1559,1089992620221554834),(1560,1008906378531954727),(1561,11585118260682304167978),(1562,9298249004114326233178),(1563,981847947598389338),(1564,13651113095330943262770),(1565,9335174031210079281335),(1566,12322888963682485272590),(1567,1008892086827352125),(1568,871548477895258300936769241117),(1569,1121530463204548777),(1570,120409141239978),(1571,563001634427650090),(1572,8929251051358054056050),(1573,6641602578040591900730),(1574,120409074057386),(1575,14698094739),(1576,2596433184796295188168745448374298),(1577,103366643761291),(1578,133055739748507),(1579,9150648024434629542056),(1580,12282282131),(1581,102816753819818),(1582,76473487157030168680571050),(1583,995415378779332754),(1584,120410617364618),(1585,76473708662090184122540187),(1586,1008891537675518010),(1587,9150566928848098377817),(1588,75264598406562216347639958),(1589,8264979100320718872634),(1590,1860038328519835662),(1591,1504261105521393734),(1592,100952020976052764485795854),(1593,14429692051),(1594,1013422628717961364),(1595,1094492917018550406),(1596,968374534997622918),(1597,106390194929471083826642961),(1598,968374534997680271),(1599,14429905050),(1600,118210855911559),(1601,73146948904731627220058258),(1602,623958354122931086016337428524),(1603,6899847980176219652230),(1604,73146911988722732079726738),(1605,9298172442927037055132),(1606,1139547611231781052),(1607,819718361281486902),(1608,100061397180470),(1609,1135028616763613340),(1610,1135030815786868892),(1611,1026944424327389329),(1612,1139547610761617589),(1613,53332488683545),(1614,1026944424864317652),(1615,4722803383716721393693),(1616,4722848419712995123226),(1617,1026937277300441233),(1618,990912328639144093),(1619,73148055839996933675049160),(1620,1139544860908757149),(1621,1121521666642018461),(1622,13355929156955920621615),(1623,1508732266602610702),(1624,9335151509361906786461),(1625,436900844592824345),(1626,9150548930945954291766),(1627,828762946549137542),(1628,1031447472318914647),(1629,1008923974476701785),(1630,1117015867252736089),(1631,84122774093878),(1632,134704335896755),(1633,1612345848116207654),(1634,120407731691654),(1635,1103483076057931942),(1636,8302021236950171861131),(1637,8929233021562488823895),(1638,972895730435014790),(1639,125359426707609),(1640,968376736503939206),(1641,9298167934925336166493),(1642,1026944424796725402),(1643,1026944424528707788),(1644,8412728729038447386839),(1645,995414826875084854),(1646,10268844167),(1647,118211594018951),(1648,4722789853673432547357),(1649,12322888965331752443921),(1650,9298276039463032750258),(1651,120406858768467),(1652,13208386729564038815782),(1653,8043618171440029876359),(1654,1134986279256858705),(1655,702640713217220636),(1656,74055635513298410416554126),(1657,138546787311687),(1658,101167351849095),(1659,12282208403),(1660,1094498966211616915),(1661,824252750187544710),(1662,12349530259),(1663,8043428987816261165072),(1664,12282183833),(1665,8929192507862171205778),(1666,114852565094406981989916701),(1667,76473561092627450245251228),(1668,1116991675178483832),(1669,14698004619),(1670,846818694760842776950768074774),(1671,846824135148410040490903928854),(1672,9298249001915302977622),(1673,133048558084167),(1674,846779546229465235),(1675,968375087236792473),(1676,139102986404013),(1677,9298276039460415529140),(1678,13651113095330339184727),(1679,9335169527058145902765),(1680,8412728729038313152669),(1681,1094477526137757873),(1682,1135043461781430389),(1683,124806650757288),(1684,8412557571359201657000),(1685,1135041812513841332),(1686,9150404784419448447030),(1687,1099011914909573335),(1688,1094495120471548039),(1689,990912328102273181),(1690,1094478076094898346),(1691,76473708765672976156090523),(1692,8412710711340798935190),(1693,8154424767462272884882),(1694,284758551638698846532672381015),(1695,1612345298024849446),(1696,11437499272096421175318),(1697,1139513522210095258),(1698,1094495120404078731),(1699,824242304827080728),(1700,14497218655),(1701,810742502202212376),(1702,1099011912291991699),(1703,8412526040113959207050),(1704,287236849716500806075570118703),(1705,1139547611231748280),(1706,297137347420983308888509530152),(1707,1008926170479853643),(1708,9335174027362191548592),(1709,4464548966684787605536),(1710,67706708771828323725033504),(1711,67707889381477186628796509),(1712,1008905284121591904),(1713,684626314707345437),(1714,4464548966684519170080),(1715,564555065922452710034360025104),(1716,98967590600806),(1717,1116992771199459367),(1718,8966144560948835467414),(1719,1094502817254269129),(1720,1094495120404390089),(1721,1139544311555645621),(1722,10335936647),(1723,11437247068317056942099),(1724,134705208270977),(1725,11142099159290017587238),(1726,16711983320),(1727,12322848429636571496462),(1728,11142653108091565236238),(1729,11807051172558286553136),(1730,8302030247994227081244),(1731,9150688561780017922200),(1732,1950111968992362521),(1733,122408351372412926619615298),(1734,1441218407722090521),(1735,12617998493),(1736,123315045737123898500644930),(1737,297140974714973504838037946420),(1738,6863017558368784269427),(1739,282280555275775397087943393307),(1740,7895895594564756521046),(1741,10537279627),(1742,1026944424595398801),(1743,1026944420635943057),(1744,8966135553199758000274),(1745,963849491604750417),(1746,227063782621312),(1747,517286689427102108695301729244003095109658),(1748,1026944424595849361),(1749,9335016375532414804054),(1750,614085967227338116651662868536),(1751,104575662488404121520398365),(1752,136904500322524),(1753,15101296785),(1754,1026944424863801489),(1755,1139547611231649980),(1756,38689869402176441069002778),(1757,38689205319406831364472861),(1758,85233218223848497688494090),(1759,117570471139428292293156874),(1760,108816532174561988472799270),(1761,9187491976277031002159),(1762,950361788171845811),(1763,1139544311153205436),(1764,626465669851899051026969968655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c17a8a630551 0x273434886931226 0x9143bd84011b92 0x21a40fe8c0b047e) (w 0x2c0a4e6c1c30ca2 0x96c435863f0bde 0x1ef4286830b10ca 0x1dea605c9cd0622)) (q (w 0x8dc6e4c2451b66 0x1a9c492886903fa 0x1ef42868c0b11ce 0x219c0e189cd0622) (w 0x11c073886d1272 0x1a9e41c88231016 0x1ef24e6c50d0c81 0xc2c1888db70a1a))) (q (q (w 0xb144a4879c9817 0xe5449049499046 0x18642a083959762 0x219a6e5c5e9095a) (w 0x10043bd4dcd8386 0x373e43281891762 0x3746127855112b1 0x1a846e88dcd0549)) (q (w 0x1e746e783430d76 0x219460589491b96 0x370c02388231072 0x252640586a701ce) (w 0x2f4432185f501a5 0x128c63a83cf079a 0x32ac2a08a15095a 0xc2c18887bd0a1a)))) (q (q (q (w 0x24842a04bd190ca 0x12b463acccf1817 0x1a846e68c1a9b97 0x1e746e783430d76) (w 0x202c6e188651b96 0x1e721a1cbd11046 0x21ac1a182c51b96 0x208c41c88651292)) (q (w 0x11e35380e7008e 0x1ef409b813512a9 0x61c66e80ef120e 0x36341a3877b0f3a) (w 0x19ac48686bb048a 0x2184329816f053e 0x21b402388390626 0x21c48440e79016))) (q (q (w 0x21ba1a1c1711552 0x362c5e740e781ce 0x1ef409d89068d4f 0x243627084ef10be) (w 0x1dec043805912a9 0x26940c7890702f2 0x194c0b7829f121a 0x3bc41c831310c2)) (q (w 0x21bc0238b47008e 0x39c169879d057a 0x24343ae494990da 0xb4c3ce894910d6) (w 0x11c14f886d01ce 0x21bc189886102de 0xb6c34e40e79072 0xfe4651494985ae))))) (q (q (q (q (w 0x186c32b85b8934b 0x33d401a80a48caf 0xebc30e89090966 0x9c450584d71982) (w 0x15f4573836309fa 0x11c43286570afe 0x37360fe82f09b97 0x373e12582490d39)) (q (w 0x8fc4db807f0ef6 0x374e0b78b389ba3 0x16542d28ca30b71 0x25b42e7836b0c26) (w 0x1d8c49f82f1049e 0xd1c35d86bd0d5a 0xc4c43282bd1292 0xdae41c81fd008e))) (q (q (w 0x2b8432b83930965 0x2b9c4b680ef0afe 0x24fc178824f056a 0x195e35d86bd0d5a) (w 0x5d40bb8085184d 0x13841d28b59024e 0x21840b7883910be 0x2c413f46bd808e)) (q (w 0x364a13fc2f505e2 0x2f1431883ed07d2 0x328e32985390a6e 0x2dc1fc80570761) (w 0x4ec5368dcb09ae 0x136c277890d0f7a 0x1ab4386875b1946 0xd1c35e827f0d66)))) (q (q (q (w 0x9043bd836b0cae 0x37446e982450486 0x2bc4405886903fa 0xa7c431884d0aa2) (w 0xc4c430865302de 0x39c2ff883910de 0x36621b5c0470b76 0x3bc5a38343026e)) (q (w 0x1ef43ce877b05ba 0xdac0c3818d031e 0xdae02380e710c2 0x195e3298afd15b5) (w 0x37041bf8d8b0e45 0x1af62a588d30ada 0x194c335875b0cad 0x13c4e246578626))) (q (q (w 0x1c6417a85930d7a 0x19a412182410e52 0x2ad43b3825f04aa 0x7f438a86471672) (w 0x219c434854b0cae 0x194c0b78863109a 0x21ac2ff831310c2 0x39c43788391016)) (q (w 0x33f46cc436b86d6 0x1dec16e80ef0ebe 0xdac0c6818f0f3a 0x39e430804701ce) (w 0xdae14c82950c79 0x2b0a32bc54b0b91 0x251c6a98db70732 0x243613484568d7b)))))) (q (q (q (q (q (w 0x167a56dc27f068d 0x17bc1b143b38766 0x2b0c320863f0b42 0x219418583110f7a) (w 0x1af40e4894895fb 0xeca35ec8650bd2 0x164c11b83bb037a 0x1da43948925195a)) (q (w 0x1af4435854b156a 0xc3c188830d0f7a 0x1f7c43187610616 0x20e40fe8623008e) (w 0xeec39c859e837b 0x32b42c986611947 0x2ad438a872904aa 0x24226c9c86b0a96))) (q (q (w 0x241c0bc8cdd00b2 0x3666077829f19ee 0x152c55a87290b25 0x19846518cac9b97) (w 0x2b6c12a854b1b96 0x90435d89130e52 0x1d843358ab50486 0x1f7c43188670e2a)) (q (w 0x7f43298047053e 0x1dea651c80b1072 0x1fc6e8c79d1b32 0x20e41a588e105a6) (w 0xef458d4dd3808e 0x29f46b2860f0882 0x1dec6cc8cbd1b5a 0x24946e982450676)))) (q (q (q (w 0x19ac3b486bb0ea2 0x11c3ef884d10ce 0x21b4430865302de 0xc443de830d061e) (w 0x188c651880b1072 0x328e0b7886110d2 0x6e446783db0b2d 0x204c2398dcb0ed2)) (q (w 0x15fc6a98ae110d6 0x11c6d5833105b6 0x251a2cbc83903fa 0xd1c29b82bd08e6) (w 0x297c38686bb09b6 0xbc42d186b30d5a 0x2564486824f066a 0x3702359c30b0ca6))) (q (q (w 0x27146ccc6610e4a 0xea412f82550e32 0x152c6e587150ece 0x9042cb86b310d6) (w 0x219c2a887610486 0x11c3ef8863109a 0x7f465185ff0ca6 0x39c43488391016)) (q (w 0xea6185816f10c2 0x1ca442f8a9f1959 0x152c6e58ab5074a 0x7f402386bd10d6) (w 0x25246a945979072 0x17a464681c90b56 0x165c3de83111b26 0x219c0de82430482))))) (q (q (q (q (w 0x188c02387df10c6 0xea4434883903fa 0x194c0b78ca31016 0x1ef2073c0e710c2) (w 0x61c0c6818f1ba2 0x39e023886101ce 0x6f614782950565 0x2f444708a5905e9)) (q (w 0x28544a489668753 0x165e43285a10b46 0x2792359c5511619 0x17d440946bd874a) (w 0x1ca44f68ada9293 0xe9412182410cd2 0x191c55a86bb03fa 0x219c6d288691672))) (q (q (w 0x11c14f88631016 0x20e442f83130c9a 0x136c48d49e59246 0xbd43ae81271b96) (w 0x90435d866915b6 0x19ac32381fd0486 0x202c43388691672 0x1934023829f10c6)) (q (w 0x279443688390626 0x23d452c89b69237 0x151247ac3130c9a 0x298420085430bbe) (w 0x21a40fe88f5047e 0x246c43788651016 0x21bc073883913ca 0x7f46e188f48bbf)))) (q (q (q (w 0x19fa47ac80b10d2 0x246e5988cab142a 0x27961fb8a150a81 0x20e443788f501cd) (w 0x27942a145df8bbe 0x1a646e987bc91eb 0x21a432386bb19c2 0x194441c880b1b4a)) (q (w 0x1a646e949e590da 0x1a6433483a8953f 0x21ac2a585930e62 0x21a435983a503fa) (w 0x39c023859710ce 0xea641c885f0bbe 0x2ec447a83fd1241 0x27941d4880a8d67))) (q (q (w 0x15141cc8afc8753 0x152c2dc886b15b6 0x1ca435e85930b2a 0xe943238ab50cd2) (w 0x19ac20088670d76 0x904434877b03fa 0x194440582450486 0x11c14f886310da)) (q (w 0x20e442f85df01ce 0x202a4f2c3a9047e 0x39c1d489e51b86 0x191c35d8a9e8753) (w 0x21a4670866b0f7a 0x202c43686511072 0x27946e4880a93cb 0x177c07383a909ee))))))) (q (q (q (q (q (q (w 0x2ddc398859293cb 0x327454b8615073e 0xc2c43585f30a96 0x190452f863b03fa) (w 0x165c405886710d2 0x13dc023883910ca 0x27941d485df01ce 0x16c4308853e953f)) (q (w 0x8fc2cb8d590c76 0xea427b89e5153e 0xea62ef80e7008e 0xc2c32085ad0a85) (w 0x36cc3bd807f136e 0x248c43484f703fa 0x39c41c86451016 0x36ca2cbc3a90bbe))) (q (q (w 0x165c530892309ee 0xea607385df0752 0x12942cbc1890f39 0x36cc2a08b030ef6) (w 0x2a5465545df90ca 0x7f435846458a0e 0x12b42cb877a8d63 0x165e2a0886511ea)) (q (w 0x1e743bd8c9711f9 0x1ef41b1817f0306 0x219427c84f309ea 0x29861fe88fc93cb) (w 0x60c491813b0f79 0x21946da89070ef6 0x309c57b8922953f 0x5fc22787bd1652)))) (q (q (q (w 0x165c54f879d096e 0x165e14f8a550a82 0x165e2cb89e51245 0x177e07385df0751) (w 0x15141b183970239 0x3614283850b02ba 0x31621cbc8650f7a 0x14513cae5144e)) (q (w 0xe5c0aa8153153f 0xa7c07789070ebe 0x39c1d489e5008e 0x21ac2a88b00872f) (w 0xc4c655886d0eba 0x141c437842f192e 0x1dec3de850d19ee 0xe5c3ce818902fe))) (q (q (w 0x21942ef84db13ca 0xea407380471072 0x11c07383a90b2e 0xe5e03f823881cf) (w 0xc121d4c2c70f6d 0x138443e459797ee 0x9144e845df916a 0xc2410f8338920f)) (q (w 0xefc31949d18606 0x279615f8bcf0da2 0x2b6e1a6835108c5 0xb0c123c2470695) (w 0xc9635b832495cb 0x1c6435bc36d135d 0x14dc23e878a935f 0x33bc4c04afd964e))))) (q (q (q (q (w 0x33b44c04b0d8f9a 0x2bf458684ef116a 0x2bf623e8a7c9303 0x17ea586c3f10f09) (w 0x1aec4cb4b2788a2 0xe642594b298cd6 0x2f4630e861b0896 0x2fde3bb82c50edd)) (q (w 0x1e5a5abc4e116ad 0x1df21e0c9bf0782 0x2c6a74c5987e2 0x17d416f861c9947) (w 0x35662f487fe9a9f 0xd8c6c2c5a10c81 0x92c3fd4d939586 0x262444c4da58492))) (q (q (w 0x70c1b688d29b57 0x2ace55983009b5b 0x1e22624c8991891 0x1fc4db4dc380fe) (w 0xcb468c49b7848a 0x1e2c16387769b93 0xd241a382451ba3 0x37561d28a8a9ba7)) (q (w 0x375e3c684e10ef9 0x1b4a6ecc6d1179d 0x215a6edc4ed09d2 0x37761a8884f1502) (w 0x21826efc31b0cc1 0x2cc32a4de18ca6 0x2041ed84c9098a 0xaf430f43db8106)))) (q (q (q (w 0x70c6578c3c9bc7 0x37962a486b6995f 0x34626f3c24f0d5d 0xdec0ec4d198666) (w 0x156c2ab86089bd3 0x6e415e82b89bd7 0x1e1a6f6c23b0696 0x47a6f7c5950d7a)) (q (w 0x4fc09e4df181aa 0x4fe0378168827b 0x350e0058d291a85 0x359e003800d1acd) (w 0x8ba6f9c2930ff5 0x17cc30e4df58616 0x4fe199813e9bef 0x59a6fcc0cf0235))) (q (q (w 0x22b26fdc0cf0662 0x15fc47c49c19382 0xc1bb48f985c2 0x37fe067811e9bfb) (w 0x4c2553c0d7154d 0x1dc2000c0010cee 0x229a098c187031e 0x70c661467799c6)) (q (w 0x27be4f785909c03 0x194c163847d0c1d 0x112c229811c8c1f 0x5c604381709c07) (w 0x22fc0b24e0581da 0x3826193869c9c0f 0x34221d4c3a90f99 0x1c3a705c4b9058e)))))) (q (q (q (q (q (w 0x38360058007001a 0x3382707c1371551 0x7f45ed4e11830e 0x11ec1f688ce9c27) (w 0x96c20785c89c2b 0x38463298e109c2f 0x21cc3f1884f123d 0x386604189a8923f)) (q (w 0x21e2010c1e70041 0x5920f3c8af09c2 0xaa270dc3370452 0x307c60d4e1d81ae) (w 0x3244784c1f84b6 0x197270fc5cd0b9e 0x15fc6a94e21825e 0x38860968e209c47))) (q (q (w 0x328a712c32d0ff5 0x70c6744e27843a 0x38ae23e87529c53 0x38b64518ce30f0d) (w 0x38be4218ce30ef1 0x38c642481fd1159 0x3682719c1fd0f0d 0xa742e74e358ff6)) (q (w 0x1f345f4887c853b 0x2fa642488ad116a 0x23a271bc4051501 0x3bc15c48e9849e) (w 0x17d45e8863e9c73 0x346938e349c77 0x2c00387e49c6b 0x212271ec875001a)))) (q (q (q (w 0x123c3b74e3f891e 0x14dc29c83f10f16 0x390e16b869e9c83 0x33fe1f88cff19dd) (w 0x1dc26b3c7831acd 0x358e6b1878f0316 0x39163d7848f1169 0x1f3271fce3f0f31)) (q (w 0x13846764e4789de 0x3912724c53b0a6e 0x21ba725ce4109c2 0x22d2726c7af08fe) (w 0x392c7244e479c8e 0x393e23f87a69c97 0x204a728c1390609 0x19dc43641bd837a))) (q (q (w 0x344431846778f16 0x34a729c86f10da 0x39560b1816908a6 0x1ffa72bc7fb12b1) (w 0x16042594e5997a6 0x16066a9894717a6 0x301272dc025148d 0x397615c8471005e)) (q (w 0x31ea5e9cbd31601 0x39047258dd718ce 0x39061ae84ba98f7 0x22ba725c3f10f11) (w 0x266a72fc84b03fa 0x39865698b83005e 0x31b638383f118d9 0x398e3fd80071455))))) (q (q (q (q (w 0x12ea4cec66b1339 0x39962358471071a 0x204a635cc6b1075 0x26f213dcae704f6) (w 0x1f1470649bd8a96 0x33d40a98c2a9c1b 0xae421281cf0006 0x2d1c22c81031cba)) (q (w 0x38be71788389857 0x399e67684ef19dd 0x39a63cc847f1071 0x39ae3c7847f0f79) (w 0x5e409b8cf5196d 0x3fc65b4e6d82ea 0x342a5a3cb471cda 0x3fc5b64d0b810a))) (q (q (w 0x31f408181789cdb 0x39c66ae88489cdf 0x2cea739c42519bd 0x4dc0ba4e75828e) (w 0x39e661081789cef 0xe7273dc07f0f15 0x7c04d439d83de 0x24a607889288137)) (q (w 0xa226a3c0ef1a8d 0x14a461e42898326 0x36be28f8dae987b 0x2bca68ac0c11a29) (w 0x148c5574af384ce 0x2abe1ad8ba48a47 0x2d9a5d2c1b11a3d 0x9cc6a64b678ab2)))) (q (q (q (w 0x16762ac859c9a3f 0x35fa1d9c5590765 0x65c4d34d4d8a4a 0x2d5e3258b56934f) (w 0x36b2143c64b050d 0x6b468d4d7f8a52 0x36b63258a7c9a37 0xf6a290c5211301)) (q (w 0x65400a43db8a4e 0x26061ad8cce802b 0x1a3a291c64f0a45 0x149c568468f8c96) (w 0x2abe1c98aae95a3 0x1d12483c651120d 0x194459b45258a4a 0x147e28f8b568e8b))) (q (q (w 0x2792143c187050d 0xfc461e49e58c9a 0x2d5e02e8b04966f 0x333e1e883cb0b71) (w 0x2bfa67dc0ff19f5 0x3184218844506ba 0x216458a884c95ff 0x33ec6434e7d869a)) (q (w 0x5d459d802516ae 0x2fea643c14d02ee 0x1c125fdccdf0052 0x255c6af890918a2) (w 0x31460a481270a56 0x33ae6018ceb1809 0x255273fc12b0f91 0x5e402c8cfd19ea)))))))) (q (q (q (q (q (q (q (w 0x2d5a740c10302ea 0x26c45344e838012 0x15cc2dc4a6992c2 0x17062e085929d0b) (w 0x1492743cd9b0fd1 0x2c5c25b45258a96 0x4ac3e74e898a8a 0x20ec27287b89d17)) (q (w 0x3a3e22184d29d1b 0x2c0a269c05d09a5 0x3a4e2a08e91894a 0x1184574836d10ed) (w 0x3a5e56888689d2b 0x213274cc07f0f19 0x49c5684adb95b6 0x1f1c09588769d37))) (q (q (w 0x3a7e136819e9d3b 0x20e641c847d1079 0x3a8643384850f4d 0x3a8e446847d10dd) (w 0x135a752c4451599 0x40c15a42fb85f6 0x2dde0fe8b769d4f 0x2ea22b3c5671831)) (q (w 0x1ab437c82f3167e 0x5d43af8152967f 0x325c5088a389d53 0x11cc5be43f787ee) (w 0x2df62728d049473 0x2122682c1fd1595 0x138c43e4eab9072 0x1a5e1d286969d5b)))) (q (q (q (w 0x3f42e8844d1cc9 0x3abe214881104e2 0x31424a9c0fd12a5 0x6343cc4c518272) (w 0x15445798ce49d63 0x28a45234af384de 0x3f45154eb384de 0x2f3c3b04eb584da)) (q (w 0x29f46c88d8b153a 0x3ae607b89549d6f 0x1a3a15bc2bd056d 0x211a01cc4e10072) (w 0x18142ec83470626 0x9b451488d69d77 0x368431b84d691af 0xc242a880631546))) (q (q (w 0xcb46a14a298606 0x9bc5144ebd860a 0x3af41018d429453 0x28a60048a289a87) (w 0x67275ec32f1b1d 0x3afe182830304da 0x3b060a281390e1d 0x20444aa4ec38292)) (q (w 0x11cc23e80e7184e 0x59c198800c9d8b 0xec01e8ac3027e 0x34043c9400d819a) (w 0x11f423580e69d8f 0x309c4aa4ec988e6 0x3bc3c74ecb828e 0x6340c38179026e))))) (q (q (q (q (w 0x2fc07787929d9b 0x3b4622f80e69d9f 0xb9a75cceb90f25 0x32dc0d281a90212) (w 0x140c26a4eb99d72 0x3b1e0c68ec69da7 0x2c6a76ac32f1d7d 0x36345e6899d061e)) (q (w 0x363633586bb05a6 0x1e2a5bdc30b16f5 0x10ac2ea4ed7947e 0x28e42634ed984e2) (w 0x28e646d86ff14fa 0x368a76dca2915e5 0x11f465e80ef0686 0x242958d5b14fa))) (q (q (w 0x1f2c23e83728687 0x356e27187c70f7a 0x236c37a8a0f1d29 0x356c42f887b08fa) (w 0x5aa1a1cedb0686 0x17e402a8da388aa 0x18fc18283030526 0x29f472484db065e)) (q (w 0x32f46cd866b0e0e 0x14ac76d83431a02 0xb4c594880c80ab 0x340402a879f0efa) (w 0x333202ac3431b36 0xd0e21983590886 0x23940818eb31806 0x15602a8e498012)))) (q (q (q (w 0x3b760cb81990b91 0x171420a83bf04c1 0x344418e8a691572 0x266455a8e531d46) (w 0x2134335875b0ece 0x235a534c86b10c6 0x152c53448d781f2 0x121c245886710d2)) (q (w 0x264453e88cd08fa 0x2bf44844d118a56 0x21aa57ec52b1abe 0x26446888a7d08fa) (w 0xa7c57e826d0b36 0x3ae257ec2e90a56 0x17741304e539d6a 0x2a45d585c906f6))) (q (q (w 0x24742a5840f08ba 0x79c43788b31152 0x39f46f584dd09be 0x1bd453e8d650eae) (w 0x1d9c4cc88c511b6 0x152c53488cc84c3 0x219c435886909c2 0x11f4243848b1d46)) (q (w 0x986295829f04c2 0x98232bc40f0cad 0x394c1748afd1daa 0x8541a3426180aa) (w 0x22cc42e8c850696 0x26743a986bb09be 0x29a63358a7d0eae 0x154130826f1631)))))) (q (q (q (q (q (w 0xb442ba8eb684c3 0x176453d8bc30c12 0x19ac35d8767118a 0x98446b87e495fb) (w 0x344c230405580aa 0x9864cd80d715d2 0x11f446d86f50012 0x2ada46bc05501ce)) (q (w 0x164c1d9821b0986 0xb34168854b195a 0x29a40f388011152 0x1ca44258e5f1166) (w 0x29f426f8757156a 0x29a6081899a83cf 0x235e02a88d70012 0x40c1a1c3431809))) (q (q (w 0x344e68087a8990b 0x1f62123c2d1048d 0x39f60ca81971596 0x12fc73e8b851521) (w 0x118422f837b0982 0x34043d744c181ce 0x2176400885d1b1a 0x137c26e847d1096)) (q (w 0x31ac6cd8e2e9523 0x37bc3204e2f8a56 0x1c54470830b048a 0x5ec03e80851c5a) (w 0x2a446d0824f1c5e 0x2ad439485510012 0x130406b84db0eae 0x1d9c4628deb09be)))) (q (q (q (w 0x191c34c8a7d1aca 0x11f446d86e30dea 0x1306022801301ce 0xe945c2812d0d91) (w 0x36841278acb1c2a 0x215442188a303fa 0x11400484c10fe2 0x236c37a86e30aa2)) (q (w 0x13743b388c51bd6 0x39c23e8a7d09be 0x130c4f740458026 0x7f438a8acb0616) (w 0xb345e744c189b6 0xc2c261cb5b0ec2 0x153c291863f0da2 0x212c0818a2b180a))) (q (q (w 0x1c3400988370fb2 0x23146f5875711b6 0x137c26e84db0ece 0x137442e49ef94fa) (w 0x3634689485d89be 0x93c26087f510ae 0x27bc42e81031456 0x1d5c53e84dd09be)) (q (w 0x1540098ab50e52 0x2a042968c6e90af 0x217646d86e3108a 0x344a4f7cd011c89) (w 0x13844f74a919502 0x130468949ef9522 0xd9442e89ef1522 0x28ac2378405049e))))) (q (q (q (q (w 0x11cc24781031d92 0x2ad439488d7008a 0x130242ec0550026 0x40c4548a2b049e) (w 0x29f442b88431146 0x235c022885d0eae 0x1540098ab50e52 0x13065698c04808b)) (q (w 0x2cec130485781fa 0x15446d86f501ce 0x98442b8eb884c3 0x39847644261808a) (w 0x11f4073810308de 0x98602a826108e6 0x21761388ad30ba9 0x363246bc5510fb6))) (q (q (w 0x3e46a38adb0322 0x27be46d86f501ae 0x14dc26f84dd02ea 0x2174374866b0e0e) (w 0x11413088d70aa2 0x217475c48d780aa 0x154402288d71523 0x1540228ec504c2)) (q (w 0xb4c50e404584c2 0x385436884c284c3 0x1c6c32084350616 0x7f42a5858f0b2a) (w 0x21e439484db077a 0x21fc55a8a7d119e 0x1f8c439884f15fa 0x21ec41d887710ea)))) (q (q (q (w 0x130e073801308fa 0x1a9a38dc055008a 0x2ce45e1875d0916 0x19ac35d831315fa) (w 0x1c6c42b8a6891af 0x1b3c6f4471b80aa 0x2f0c1218bcf1d6e 0x233c53e8b3909ce)) (q (w 0x1bd433586bb08fa 0xcec2b346cf91b6 0x16547158609195a 0xc2c31f86410bae) (w 0x1ca4335875108fa 0x2f022b3c1fd156a 0xbd416682d10482 0x159c5ad87610e2a))) (q (q (w 0x1b3c43f887903fa 0x191c53e866909b6 0x20ec3f18873109e 0x15ba42bc47d0b76) (w 0x213c58d891f06f6 0x215c009491f8fc6 0x215e43b829f01ce 0x90c13f8231123d)) (q (w 0x2f0c27383470482 0x1aec43983131672 0x19a43b387190cd6 0x29f446783bd0c8e) (w 0x19ac35d8772923f 0x1c5419d8c188ee7 0x345c15c824f0372 0x2f0607b82bd03fa))))))) (q (q (q (q (q (q (w 0x21e43b982d30f3e 0x29f426d891f10fe 0x247e43b85bb053e 0x2f3c3028d8b0c61) (w 0xc4c59c8bc3068e 0x122c335875b0d76 0x271c6cd877c8c0b 0x1c545e0830b1652)) (q (w 0x28ac127854f10f2 0x181443f841f0a56 0x204408187e51d92 0x4c48f847318ce) (w 0x20ec3f18873109e 0x11438d881190ae 0x24582404580aa 0x1566228ebf00c6))) (q (q (w 0x1f7c4358afd10dd 0x1c6e22f8adb10ce 0x64435c8afd0e09 0x239248fc6d70dd2) (w 0x321a56dc30500b6 0x67c2cd4bc198fe 0x2f065e08044990f 0x1bd438d80d71335)) (q (w 0x19ac3a88deb11b6 0x17447284050026 0x2bf238dcbc10012 0x22ba689c9b9032e) (w 0x344e6898e5f1b96 0x22a45ce8bc30d4d 0x1b3a353c7f11086 0x344c42388b30ff2)))) (q (q (q (w 0x11741a6837b0d4e 0x1aec4678a7d01ce 0x1d9c4cc88db0dea 0x344e33587511bd6) (w 0x344c213891f1239 0x135c202839f0e36 0x12f453e84db09aa 0x1c6e0228bc10026)) (q (w 0x211248fc36d0d4d 0xc4c421884713d2 0x1f424f4cebb0c62 0x3dc5d5846f0c02) (w 0x22cc45787af0a96 0x101426d89e91152 0x1aec23984d909ae 0x266438c866b0eb6))) (q (q (w 0x235c42247d18ece 0x65c1a985550a96 0x181246bc9b90b86 0x211c44b88590ff2) (w 0xd4c2aa86a68c0b 0x27a430285c311ae 0x1d6c35d848b1d76 0x1a9e3b389990cd6)) (q (w 0x22cc72f89ed115d 0xc4c71f48d79152 0x3b2426d80f70eba 0x1814353840509aa) (w 0x1ca43e8839f11ae 0x11f4073848f156a 0x1145e080130e36 0x1a9e0648aee8c0b))))) (q (q (q (q (w 0x1e9c3d589bd0f51 0x35c07b8ed08e37 0x1f46569899a81ef 0x1f4246bc29317ad) (w 0x1014169871b01ee 0x29f426d84d50ee6 0x266446d86f5008a 0x181455a87290ece)) (q (w 0x254c53440f79782 0x3dc23e80e708e6 0x48207bc0451782 0x39a1c6c38d0722) (w 0x11741bd834d123e 0x1aec3a886f51bd6 0x19ac46d8a7d119e 0x2bcc00980e708fa))) (q (q (w 0x3dc26a8405084a 0x40c2354605808a 0x11cc23e80e7084a 0x3dc579871b94fa) (w 0x181630284db008a 0x29442cd8d451451 0x1740bd47d184de 0x39c22f80d709ae)) (q (w 0x1f4421288db0dea 0x1dca48fc4d5080a 0x247c0cd819f056e 0x11f437a845f01ae) (w 0x10ac21280e711b6 0x18143e884d5080a 0x1c6a15bc04501ee 0x18143e882b709b6)))) (q (q (q (w 0x2472022c04501ee 0x3de0a287e50eae 0x4f442f8d1110d5 0xa7c72980f708fa) (w 0x1140a482e9008a 0x3b2408180e681ef 0x2bf443f413d88fa 0x37ac427887710f6)) (q (w 0x79e335875103ce 0x4f407380c71909 0x4c73e81e708fa 0x3de022812701ee) (w 0x4f623e8c8501cd 0x4ec48e8abb0e1d 0x3b2a0f3c14b028e 0x10ae23e82b78296))) (q (q (w 0x3de02280f703ce 0x1140a48eb918a1 0x24220f3c045028a 0x1140a486059d72) (w 0x1140a281e708fa 0x130a0f3c045029a 0x29f464281e71ab6 0x1ba41b986048987)) (q (w 0x130c09b87e50e0a 0x289c0f3813d008a 0x3314158413d808a 0x1abc1a3824f057a) (w 0x13b418886bb13de 0x1c3c53e866b09d2 0x52c09d87db0dd2 0x159c55b44c3824e)))))) (q (q (q (q (q (w 0x1c843ed86e903fa 0x4f426180448acf 0x2b2454341e783ce 0x79c0638a7d09b6) (w 0x3de07b813d008a 0x1140f3c459056d 0x114215813d01ee 0x52475c40f7827a)) (q (w 0x29dc4b680c7085e 0x154407b804504de 0x247409b89f6827b 0x31ac68287c8856f) (w 0x3684215c24f026e 0x154429582b70ace 0x138c26d81270eae 0x11f4009885714fa))) (q (q (w 0x235471542b781ce 0x2fc06385d30bae 0x39c2a882b7018a 0xade09e80f7008a) (w 0x40c548842b1455 0x138c0098551024e 0x11409381031472 0x3dc408852b056e)) (q (w 0x31467c413d827a 0x4f40a68044818b 0x1b5c35c86ce856f 0x52c73e891d0fb6) (w 0x341a215c4bd024e 0x35c515854f18c6 0x504268840508be 0x1bc426d856700c2)))) (q (q (q (w 0x11f4093876714fa 0x16ec09e842b121a 0x39c2a880f7008a 0x3140f382b70026) (w 0x11407b8551027a 0x1862258acc808b 0x3de0c7818d0edd 0x5d476380ef147e)) (q (w 0xade022813d9676 0x10ae0a481871d81 0x1c82217c0591d99 0xdb41f284c3874a) (w 0x1da40bc86e100fa 0x1ba43f2818d1d9e 0xadc2178a2d0c0a 0x61c38742b7808a))) (q (q (w 0x4f4217813b0a9f 0x11602282b71cea 0x340a15bc54b17b5 0x1da437086771c92) (w 0x10be022881b0e26 0x1a5a2b3ce491db5 0x22b44e08e7b07e2 0x1e2c122842f0ace)) (q (w 0x11440d871310fa 0x10be0228713147e 0x206c12289c10471 0x10be59d842e8acf) (w 0x3b5a302cadb00a9 0x18141858761048a 0x159a35cc81b0e26 0x206c2b3c78b1cf6))))) (q (q (q (q (w 0x191c34c8a3f0d9f 0x1c4c217813d0d72 0x1f4457946b9808a 0x3b4c21286768e37) (w 0x236c45a87cd0dc6 0x10bc09e8b391c22 0x2124022878b048a 0x1ae438d8a3f008a)) (q (w 0x114389842f1036 0x4f473a842e827b 0x10be12a89c4827b 0x53433bc52901cd) (w 0x1c6e55e8d068d73 0x10746be8c9d02dd 0x41424c846b099a 0x1ae6491816f0d72))) (q (q (w 0x4143e8c49917c9 0x5d235cc16f0d72 0x1ae635c881181fe 0x19da42bc24f1b99) (w 0x17f246ac0ff01ea 0x302469784911262 0x1ae40b784251a62 0x1473c491f91aa)) (q (w 0x23542a8891f020a 0x3d646a810501ea 0x107c39348d59246 0x5bc5088ad508de) (w 0x235408281788e4f 0x24c62938876923f 0x5e44a9c00517f5 0x7b457585b89373)))) (q (q (q (w 0x9a47368e63049a 0xa467a8217142e 0xfd448f80270576 0x1ae40b781050e4e) (w 0x149c61a41ed91aa 0x28c40f689b88d73 0x3d646a810501ea 0x12642488b2d1601)) (q (w 0x9c421485d483db 0x1c9e136859a84e3 0x235600481511609 0x136426b84f30861) (w 0x12646be491f82de 0xebe1d784d09373 0xf261ae83c9152d 0x25524dec52910d9))) (q (q (w 0x5ec26b842700ba 0x271608181e7180a 0x32dc15d80ef05cd 0x6a40d2819b033e) (w 0x40c0f3817493d3 0x27be2a1816e93db 0x16c48f8a510ced 0x29340a5817700ba)) (q (w 0x19de49180f51cea 0xdda48fc323118d 0x3d44f6438f871e 0x149c43f49ed8cee) (w 0x2b4c3af8a2e9453 0x19dc07a8103180a 0x109c4ef40f593da 0xebe1d78a868cef))))))))) (q (q (q (q (q (q (q (q (w 0x33441378149129d 0x149e29387be929f 0xd8a4efcb51150d 0x27b624c8497113a) (w 0x1ae651486b9123d 0x239a03bc05300ed 0x24c4127891f8386 0x1a842a885cf0582)) (q (w 0x2a2446386bb0bae 0x29040b78a290646 0x2fc2160c52701ea 0xc8c4258931829a) (w 0x1dba514c30b12ea 0x4045b64a2f8306 0x1ae60bf86b89473 0x231a520c0f519b5))) (q (q (w 0x34943e2832302fe 0x13dc2398a011142 0x2802526c16f09f2 0xb2452684251312) (w 0x13d44f6849b1486 0x1ae2500c16f0922 0x142c293817f0582 0x11cc51889211422)) (q (w 0x290c5008a350592 0x27bc520816f0936 0x149e12988e68583 0x150a160c2c11a91) (w 0x292c49186b99436 0x11a160c16f0582 0x1dc24f7c14d0a52 0x201a500c17f0312)))) (q (q (q (w 0x28bc3c7480781f6 0x248c24b8544945f 0x21ba51ac2c102de 0x14a43de4a418a52) (w 0x294112807a949b 0x14a44354a69813e 0x208c36088669523 0x3d452e852900fe)) (q (w 0x342c52781768a53 0x276c5808a5b099a 0x5bc27b85510a52 0x5fc5148b2b1522) (w 0x290c4de8a4d1482 0x11cc24b84f709f2 0x23f41e0854514aa 0xb041ac80f502de))) (q (q (w 0x62400742c1946a 0x29c451185ce8a53 0xb8c4c646c18c3a 0x207a4dec1b5035e) (w 0x265641787b7132a 0x5bc2a284991245 0x292c50d4a238582 0x151425484990a86)) (q (w 0xb06511816f0582 0x28c44918ea506c5 0xb041e5816f0a7a 0x288e160816f07f6) (w 0x28c44918b8b02dd 0x28a624d85409247 0x5ba491ca231245 0x107c57c4a239452))))) (q (q (q (q (w 0x16d62da86429453 0x5bc1fd8a1b1715 0x60c1eb43fb8582 0x28d61fd89229463) (w 0x136c27c8a310f89 0x24c44204a3182de 0x2cac5a7830b1483 0x288c23987a50312)) (q (w 0x34943c18a310a82 0x382c6978c490802 0x6bc2b181b3113a 0x5bc51a81b50aba) (w 0x288e49182c101ea 0x248c51188a107f5 0x277c20e8a9487f7 0x5bc1fd84f7125e))) (q (q (w 0x2aba1fdc9230582 0xb0427b8a1b1ae2 0x15040b784991afa 0x248c0b783fb0932) (w 0x13cc5258a9487f7 0xb04491816f07f6 0x292c4f788f68583 0xfec49180f502de)) (q (w 0x52451f40f58582 0xb065008a2e82df 0xfee3cc817f0f71 0x1a5a491c0f50cd5) (w 0x1e3443f8e5f00fe 0x21fa34bc0f5115e 0x21fa4efc8af15a2 0x9423749ef9d16)))) (q (q (q (w 0x19345404a238052 0xfc421f4a2f880a 0xdda21fc8870f0e 0x23942378a319446) (w 0x2a0421f4a358206 0x290e0c7877c887f 0x2b42525c18f0f0d 0x3d459c4a4d94b2)) (q (w 0x1e7c0bf87be949f 0x29760c687a894b7 0x1f6a548c10117f9 0x5d47078cdd026a) (w 0x3ac40c780f10ef2 0x2b6e4878bc8955f 0x2bae5248ea50a35 0x379c59e4aef9926))) (q (q (w 0x25946454af381ea 0x28bc4c44af98aa2 0x2b6c43a88951142 0x144a517c4db15f2) (w 0x1e1a57cc35706b2 0x10fe21f82451502 0x37342c98b2f0989 0x1be435683a503fa)) (q (w 0x222356c0f50ec6 0x10fc00947639446 0x3c4666443f81ea 0x10fc0518a9b1446) (w 0x10fe527823f0b72 0x366c6088be50fc9 0x21e40fe89b70efa 0xf2c1e883d3087e)))))) (q (q (q (q (q (w 0x25945668513080a 0x2be428b84db0aa2 0x4c5178917100e 0x221a21fc0f50626) (w 0x3c46ff4a4b9496 0x175c30e83c11c16 0x1d6c1a28631057a 0x33743904a9b8d76)) (q (w 0x292c0c68d9b0f52 0x2b342028a81110e 0x201c57c851709b6 0x2bf621f8a2f122e) (w 0x92c124866b1535 0x2a6e07a8313047e 0xf4c54d8a310145 0x11bc22285130796))) (q (q (w 0x290c07886d51cde 0x10fc57e88711826 0x201c57c851709b6 0x14e221fca2f122e) (w 0x3d41f8807f18da 0x1e840c4877e9463 0x4dc3b140f781ee 0x1d8e078817502f2)) (q (w 0x1a5a54dc18d0fd1 0xba4676878d048a 0x22bc71b8acc8d2f 0x245c43f8af909b6) (w 0x1a5221fc43f145e 0x178a34ac0f50386 0x10f41f483ed178a 0x1d5c46686c5127e)))) (q (q (q (w 0x3d43238ab50a3e 0x3d46508886887b 0x28be56089de8bc7 0x2bca560c57f15c1) (w 0x2143f74afd8626 0xbcc4be8630960b 0xdde5f2837692fb 0x2bce18c812b15e5)) (q (w 0x1c821fec3fd0a89 0xddc2374b2b810a 0x29241b143778206 0x2332597cacd088a) (w 0x10a47544b3981ea 0xba42a881ed1602 0x2cf621f844b0932 0x26242028a811129))) (q (q (w 0x2cf46908875169f 0x2cf621f84db0c9a 0x2bf648b8b1d15f9 0x173c0428087033d) (w 0x18c409385d702e6 0x244c49f8a4312fa 0x21c41898ab514fa 0x2c04596842915fa)) (q (w 0x3d448b84730aa2 0x2cf421f844b09b6 0x173c334885692fb 0x14dc2eb87110026) (w 0xe26189818d0712 0x93c26286671b99 0x175c2e685cf080a 0xe94356875b0c62))))) (q (q (q (q (w 0x1ab607a88870626 0x175c381c7031501 0x3d456b851f0f52 0x4c2a886ad0626) (w 0x25f425080f5122e 0x136c21f8473167a 0x21c41c488788d5b 0x11cc26d86ad0f3e)) (q (w 0x25f42508b3d122e 0xe2607a8551087e 0x39ba356c2c504fd 0xec053485799ee) (w 0x1fc007497d98ae 0x1afc4fd8b3e95fb 0xb4c0bf83470d76 0x21fc26d89750ca2))) (q (q (w 0x1ebc07a89ef0f9e 0x126424d8d21116a 0xe24450843f08e6 0x5d40938a2e93f7) (w 0x12ec07a891701e2 0x10fc2258af909b6 0x1eba517c9fb0712 0x136c51784a115ae)) (q (w 0x27ec1c4888d08e6 0x1f221c4c0f5087e 0x10fe07a8a811752 0x201c235810317fd) (w 0x2ad44b0843e93f7 0x284c31e443f81ea 0x2a542a24a138b72 0x14344938a2f8a0a)))) (q (q (q (w 0x21f259ec38905d2 0x10144fd4b3f8ca2 0x54c6fe846e96a3 0xd1a5b6ca350206) (w 0x209418882c7030e 0x10fc43e87bf10e2 0xd5c5b689230d76 0x2e444fd8515080a)) (q (w 0x201c4b784db0aa2 0x2ac43d44bc185d2 0x2a043868887115a 0x2ac626d80f511b6) (w 0x21c43cf8c6715ad 0x29744434bd781ea 0x2f5c5588a8114bb 0x1e1a558c96f09b6))) (q (q (w 0xfc41ba81731656 0x131c29c8ac3024e 0x25843868895110e 0x136c55a88db1502) (w 0x39bc3b14be581ea 0x9041868b1a8ec7 0x121c1f483470ade 0x14e416381c30e8a)) (q (w 0x21c443b88250a6e 0xd945f287e310fa 0x236c38684db1bba 0x1d9c38c86470d8a) (w 0x2caa5f2c0f512de 0x2b0c525817306ea 0x2a042638895024e 0x269a595c0f509b6))))))) (q (q (q (q (q (q (w 0x20c04082430482 0x70c34a8c19054a 0x21dc41281fd058e 0x2cac439887d10f2) (w 0x191c4b086ab17ca 0x11bc3b18ddd156a 0x27ec2028ab101e2 0x136c0098bc10aa2)) (q (w 0x2cf44b782e90712 0x2d623b1c0f5100e 0x355c0fe812b0622 0x27ee07a88870f82) (w 0x2cae5ff80c10ba9 0x3ac08e4b3d88d6 0xd5c3d94b59819a 0x41608289048f67))) (q (q (w 0x1efa482c1830ef9 0x35f41ca4bc1830e 0x2f962f483958c32 0x15445b688f10b9d) (w 0x2db64a385e9100e 0x1d8c5f282e90f66 0x10a43ee4bfb8712 0x30742a88b110b9e)) (q (w 0x251c1748bfb1586 0x1d8c2f486191afa 0x154459e47638712 0x2fee24b89208fbb) (w 0x25bc21f840519d5 0x1ecc25d80f109b6 0xba44938bfb0896 0x1efa21fc7630712)))) (q (q (q (w 0x25bc21f8871193e 0xba426d892717f6 0x3d41c4876308e6 0x17340fe8c16887f) (w 0x1ca420285d70026 0x355c55a8a810ea6 0x1e8416980f5110e 0x136c441888b1192)) (q (w 0x25bc288876308e6 0x12ee1c4843f0a1a 0x10142a48b2b1a71 0x7f41d28a810b26) (w 0x29f417488c914ba 0x2ad439484db08e6 0x39bc07b4b2b81ea 0x4c53e8b2b1d5e))) (q (q (w 0x25bc5a788c908e6 0x143428880f509b6 0x10fc3b183890976 0x21d44648bd68977) (w 0x10fc28685110976 0x10fe3b1838909b6 0xd2a25dc92717f5 0x15fc61549278782)) (q (w 0x10a450982750c2e 0x15444ac85cd051e 0xe242f489c705d2 0x112c28a83d10796) (w 0x9d63b1843f0932 0xc2c2628d890e01 0x250c20282bd074a 0x26244c688950f4a))))) (q (q (q (q (w 0x9d4561888310ea 0x128424c838909b6 0x3d43b1843f093a 0xe2607a876084eb) (w 0x10fe32686511169 0x185e551826f0db1 0x1bea36ccaef0a2d 0x154458081ed080a)) (q (w 0x145c26d86d90896 0x2d6a0f6c0f5087e 0x1dba36cc0f50782 0x5fc0c1879302de) (w 0x52451f8a008df7 0x1bee37d878f0e1e 0x4040bc80870581 0x2b3a37dc80f0df6))) (q (q (w 0x2c2a380c647058e 0x1c044124761888a 0x324c2a887610c2e 0x9d441d887f087e) (w 0x145c0f687bf10fa 0x126c575470181ea 0x324c380817f0f3e 0x7b60f687bf0a2e)) (q (w 0x322a380c64d10fd 0x145c64984991452 0x70c3bb41ed83da 0x11cc55f45178f0a) (w 0x21147388a7d1502 0x2c623b0c0f5107a 0x2abc41e476391c6 0x284e54088449313)))) (q (q (q (w 0x7b45a78d2115b5 0x2ac2514c4db087e 0x131c09384051206 0x10145148ab512c2) (w 0x259426d843f1602 0x2b6a514c0f50aa2 0x2d42557c8410932 0x3d46d68a8308e6)) (q (w 0x20f442283a50aa2 0x2abc42584db1312 0x262651481ed04ea 0x2abe24c8d7d15b5) (w 0x2d9a558ca81110d 0x18b421e84890436 0xe0445788930f52 0x23346ee8a81127e))) (q (q (w 0x2ac407a8ab514fa 0x10f648b85ff0b76 0x3d45f58b290efd 0x18442dc8da514fa) (w 0x2b342ea85cd08e6 0x15445f1843d080a 0x136c00980f5122e 0xf2c1da835f15f2)) (q (w 0x2594557851307a2 0x7b409c89030aa2 0x10f607a8a291312 0xddc1378103038d) (w 0x2ff46cd80f686ef 0xcac0808b330612 0x10f40bb8bf102ea 0x2be409c890306ee)))))) (q (q (q (q (q (w 0x15445148989155e 0x93c4fa437783da 0x2b342ea866317d6 0x209c55884050ece) (w 0x10f607a8551110a 0x1a6a0e3cb2d038d 0x18c413285770436 0x175c13e860b1572)) (q (w 0x93c05685cf19ca 0x1d4433188e70552 0x1d9c16381c3127e 0x185c4128ab50cd6) (w 0x16ec26d887d101a 0x21fc3f1887312ca 0x3d438088771076 0x12245e28dd88437))) (q (q (w 0x304c6598ad7091a 0x1f8c439884f0f3e 0x4e4481426581ea 0x24fc35d82650c2f) (w 0x3d441d8ab50cd6 0xc0410e85b884cb 0x38f418f832b0c26 0x29dc55181c71582)) (q (w 0x2034132882504de 0x21c41da83cb07a2 0x86c5f18aaf0a26 0xddc43f883b0e02) (w 0x9d426d855112ca 0x126c2a241c783da 0x86e599817683db 0x3572132cd9b0f25)))) (q (q (q (w 0x29121bbc83d1d62 0x1114030466b858e 0x21243288a8080c3 0x211441d84db17ca) (w 0x21045fd87dd080a 0x1d8234dc275038e 0x1d8648a883d030e 0x1ee428888c90da9)) (q (w 0x2a041bb84050ec2 0x211442084db1092 0x15443814761922a 0x24543b085e9108a) (w 0x1a6c41d81c709b6 0x1ed447f469b84ea 0x22743288b4e8e07 0x3d43b3476190ea))) (q (q (w 0x1f7612785d48ecf 0x136c3b08bfb145d 0x3d43a24761838e 0x1b2c55381748e8b) (w 0x2ad44b08ad1024e 0x3d426d8a81080a 0x29f42028ade8d97 0x1b22427c0f51502)) (q (w 0x20c04080ad090e 0x239c15485750a6e 0x1a84335870d0476 0x1aec35f86c31196) (w 0x3d416381c30696 0x1e1c0f780a68d7f 0x8fc12285b918ae 0xf2c1da84db0d7e))))) (q (q (q (q (w 0x1fd400983d307a2 0x228c45680f51126 0x5e2465c4db109e 0x10144df80f11806) (w 0x1b2e26d8a810d96 0x232c36581870f91 0x10f64b784db087a 0x21c04288ef190d)) (q (w 0x6ac53a89ad1666 0x16e462b877d03de 0x61c35f823f048a 0x1efc43e887710e2) (w 0x1a6c21e88730fc6 0x1ecc0098ddd076a 0x2e4428a83cb07a2 0x25bc26d81c70aa2))) (q (q (w 0x213a0f7c0f50ec2 0x1edc413882f030e 0x1ecc4b781ef104a 0x71a0f7c76109b6) (w 0x7be34d81ef1d7a 0x29fa21ec9230e0d 0x12645f246bf81ea 0x1b0459681748d97)) (q (w 0x154403085cd139e 0x7bc34d87b30bd2 0x71c0f786cb038e 0x256471289c68d83) (w 0x17a434d855100c2 0x1d863d981c703de 0x1d823f1cd271cad 0x35f44a38a7105be)))) (q (q (q (w 0x17a436586c10942 0x1c0a16fc1c703de 0x14442f4832f1286 0xb7c19789431586) (w 0x7be0e3869b03de 0xb7e42486511425 0x12ec16f855116a1 0x194442742df89b6)) (q (w 0x20f426d81871092 0x71c3dc82df0f66 0xb7e13a88451076 0x12ee07a81050089) (w 0x194425d849f06ed 0x1434561883d1092 0x9d426d884105be 0x285a16fc1ef038e))) (q (q (w 0x3ae4103812905fa 0x1cec5a98d3500be 0x9c62a882711546 0x17e5a9805f1a69) (w 0x9c60f7827105bd 0x1014488847316d9 0x1ecc0c385510b9a 0xe942f484db0f72)) (q (w 0x245441e883b108a 0x9d40e382710d96 0xab44ac42df81ea 0x251c30c8c1d0aa2) (w 0xb7c2888ac30f6a 0x71c13885e903de 0xad213ac2751082 0x154461d42df965a)))))))) (q (q (q (q (q (q (q (w 0x71c0f7827104ea 0x2b340308ca683df 0x3d4385427183de 0xbf607a845c84eb) (w 0x14da1bbc0f50a75 0x3d4264445d81ea 0x131e07a84c68977 0x14e2262c0f50989)) (q (w 0x3d429a44c981ea 0x118607a84608a6b 0x117a231c0f508c5 0x3d4265445f81ea) (w 0xf8607a83e08997 0xf7a1f1c0f507c5 0x3d41f243df81ea 0x14de07a897687cb))) (q (q (w 0x29ea29cc0f514f9 0x3d446e453b81ea 0x1b0607a87528d37 0x2ad2323c0f50c8d) (w 0x3d446d46cb81ea 0x1c2e07a87688e07 0x2b2a3a9c0f51541 0x3d40ec476181ea)) (q (w 0xc607a803083b3 0x4a151c0f50545 0x3d4467401381ea 0x213e07a89f48ed3) (w 0x2ea2465c0f5188d 0x3d446948cd81ea 0x234e07a8baa919f 0x338246dc0f51965)))) (q (q (q (w 0x3d463848dd81ea 0x25de07a8ab89207 0x1aba3aec0f50eb9 0x3d46b246af81ea) (w 0x26b607a8da69313 0x36ea38ac0f50e29 0x3d46e549cf81ea 0x284e07a8dac93eb)) (q (w 0x24ca514c0f51831 0x3d4657493381ea 0xa1e07a8286945f 0x3842522c0f5156d) (w 0x3d46dc4a7581ea 0x29f607a8e9494f7 0x31ea53fc0f51881 0x3d44ce4aa181ea))) (q (q (w 0x2a9e07a8aba933b 0x2ca2022c0f50089 0x3d401c4aaf81ea 0x1dce07a87728073) (w 0x4f2488c0f51221 0x1d545dc40f581ea 0x1934459813d9762 0x24bc20d4ab19132)) (q (w 0x2ad637a84608837 0x20d255bc64d10dd 0x19343d74ab98c9a 0x2afe32688a89577) (w 0x106c32688a11605 0xb7c2e94acb8952 0x174e32688a085bf 0x37c0e1893508c1))))) (q (q (q (q (w 0x27bc5d682fc926b 0x1a4c35886f1024e 0x397c425823912ea 0x193474c4acf915e) (w 0x2b2c6be8a9495af 0x17a447f841a95bf 0x2b2c56f853e91ff 0x2b2c251853e9597)) (q (w 0x2b7c2d8861895bf 0x2ac456584a30bd6 0x287e50f85b89597 0x2ae256fc64d115d) (w 0x2afc49a8acf1a46 0x24d6326823f0026 0x1e345968da50ba9 0x24d403e807f02f2))) (q (q (w 0x4c23985d30c9a 0x18542dc8abf06da 0x15443ff85ed0c22 0x2f242568abb156e) (w 0xf4455884a30952 0x2b2c2e98545142a 0x71e5658ab1038e 0x71c54a855112c9)) (q (w 0x71e2e98acb1562 0x286a49ac36d08c5 0x174c0e385858b0a 0x13dc35a41c79596) (w 0xe5235ac5e90a0a 0xe562f486b50932 0x1ad65588acb038e 0xd742d88af5150d)))) (q (q (q (w 0x2ae66be8c9d0a7e 0x199e17a86671199 0x2aee1d28d4d10d1 0x2b2e43b8c3d10bd) (w 0x1b4a4a9c02512a5 0xf8a575c489091a 0x21404e4aef86ca 0x242e485837695eb)) (q (w 0x2c2e16b8cc70c39 0x204a594ce4b0991 0x15f40df48139616 0x31220dfc61f0c3a) (w 0x137c2644b0b8416 0x75c11b4b2b87d2 0x130600284c083af 0x72a485c90b132d))) (q (q (w 0x1a646f641cb83ae 0x4d438241d78d8a 0x2cb67078cdd02ea 0x68c15f830d0689) (w 0x7040fa81fb0cba 0x1a6411d82390376 0x2143824b4f8d8a 0x10f429a4b51810e)) (q (w 0x63c5968788887b 0x6343d581870f96 0x3b46cd870496b7 0x1e245ad8b6781d2) (w 0x61c0c787ab0f96 0x11f421e4b5b831a 0x22fc053443d8c9e 0x58404f4b6d823a)))))) (q (q (q (q (q (w 0x15044c1811c82c3 0x18cc491875a9307 0x60c1fe87889753 0x143449087cb0956) (w 0x2eae5ad88891132 0x60c3e589811791 0x1e245ad88891132 0x2cb65b38b2c975b)) (q (w 0x3bc0bc8a2716a1 0x337416388311a02 0x10042a284ad1162 0x289e5d68b5b1112) (w 0x315a5b3c9230d75 0x2d9c1a24bb98076 0x289c4be823f17af 0x2a4c19183d107a6))) (q (q (w 0x367c2a287cb095a 0x19345d689810802 0x222444c8bab1166 0x22647494a2796b6) (w 0x289e5138b5b1112 0x29c2dc806f1341 0x14345e4839b0732 0x2eae2008db315b6)) (q (w 0x22245988899047e 0x1f2c0c4878916b6 0x2eb651387ab02fe 0x36ca5d5cb311755) (w 0x2d6c4448be58a1a 0x5fc3e581890f12 0x22225f5ca270f56 0x6243c48b5b1b66)))) (q (q (q (w 0x211a60bca270f56 0xd143a7830b1b1e 0x325c65588b105a6 0x248c35d8c170a0e) (w 0x22645f588b30c9a 0x6243c4817f0f96 0x2d6c4448a270f56 0x4dc0b24507975a)) (q (w 0x90413f4b5b80ca 0x2fae0fe8760975b 0xb4c60bc6510ee5 0x129445887ab0a0e) (w 0x306622584730946 0x11cc0c682d30ee5 0x306444486530896 0x1b4c1c18b8c9857))) (q (q (w 0x90c16686610e9a 0x1dcc3a883bd0482 0x248c3b485390712 0x1eac51386530c46) (w 0x1fe442c88971856 0x18fc185843508e6 0x3064444844d0896 0x12fc11885908ee7)) (q (w 0xe0c17e81d90ade 0x2f3c37286d106f6 0xd1c16588a5178e 0x234439686f5077a) (w 0x1da429c83890d76 0x634491870b0e06 0x1ed4253886b0f56 0x222432987731162))))) (q (q (q (q (w 0x18fc2ca830b1832 0x225c44c88ab0c76 0xd7423987f910b2 0x1136225844d086a) (w 0xc22253c7f71455 0x318205fc26d017e 0x2d5c0cf47738186 0x15410f830904da)) (q (w 0xb6c15a47f7829a 0x30f449b8a18944f 0x2d5e2ec8a1c926f 0x1baa5c6c40f0d7d) (w 0x132a60cc3ff07f2 0x8a40534c2b881e 0x152c38e4c358446 0x28541fa8caa8e3b))) (q (q (w 0x310648b85d3087e 0x103c5ee8a590ed9 0x33cc4578701074a 0x16ec2e98b5d1152) (w 0x126455b8473038e 0x272252cc917087e 0x1db4567870116be 0x36cc3c68ad7048a)) (q (w 0x11cc0e385bb0026 0xf1c1cf8c410946 0x296467988a90952 0x126455b85d3142a) (w 0xf1e3268917087e 0xf9c20786df18dd 0x2ae429f85d70e02 0x16ec2e98b4b0c32)))) (q (q (q (w 0x152c55b836d078e 0x10fc0e38adf157e 0x34f4380476d922e 0x16c429f84db1436) (w 0x2b7c2a5876d0ae6 0x174c55b8b4d157e 0x245c21f81c70b76 0x2dd429f4701878e)) (q (w 0x1db65668b2f193a 0x1c040e385bb169a 0x245c2e9843f078e 0xf1e3298d60838f) (w 0x221c44486a3104d 0x194c4408851110a 0x6bc0d983c6887f 0xcb41e345d3836a))) (q (q (w 0x1a8e0e38c990c7a 0x199a380c6511161 0x1f0420783110256 0x1a8a333c6531112) (w 0x194c44249178afe 0x2ade329888694b3 0x222255ccc5b1745 0x163c2a58abf8ca6)) (q (w 0x245455b81fd14b2 0x2b5e3298826959f 0x342256fc6511159 0xb5c1e34b4b8ca2) (w 0x39fa5aec43f05b6 0x27ea5bac8791b9a 0x71c3da85110ca6 0x136c48c85d312de))))))) (q (w 0x3106329888097bb 0x64c1a8841316c9 0xbf40ed80810032 0x1bc438c88e1046e) (w 0x2b3c398872b0d32 0x31044b785ff03fa 0x2adc55f854b05d2 0xedca5906da)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,626466574443091730571835089033),(7,657604719695413264),(9,46),(10,24846642993039092099235815724867576661325478240270),(16,1368201),(21,68915671629080378624761991),(24,7708172398800220013494626989596701),(25,123159598211216),(28,316950433269001831834041417760),(34,9150409292967616389217),(35,117660227911766),(36,3367548648892260790728930442054176270729756678),(42,599229175598801197092744413318),(47,1094478076094898315),(48,121510465020104),(59,774704908217745549),(73,891425031574011810672575963208),(77,114910240563337),(91,8117522241875204046988),(92,10067550355),(93,116560246309013),(95,842273747041968275),(98,133605830647955),(115,14362820694),(122,9150409303963135377505),(123,123155504037921),(130,972895730502393991),(148,1094477526137757831),(152,85771571437601),(158,139104932888801),(159,9335043388333347782801),(171,212523165492200682788326650029407069528578917757329434),(172,819741454247182390),(176,66800826086393288456257672),(183,12550545547),(184,84672462856327),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(222,8929075414271926919334),(223,9187505488183814619320),(227,2064513),(228,139104597016749),(229,411078048925822023393198867443441444667426),(231,11275657350),(232,12215181446),(235,1072111387911986396603986739214),(236,846853145309220565352855535686),(237,40213690451666097509291643396300341295),(243,986406528176316550),(246,123709488234649),(247,133605495619799),(256,1121529912375042229),(258,12483657899),(259,11544125578),(260,12483649674),(264,7969898747490334834833),(265,284756435538809090376894529542),(267,1013428126947156118),(269,11544125594),(291,11806492734449621663761),(294,101716705247376),(304,13872528070710125060121),(305,282280554095039643588122443794),(306,5792962266562240233496),(312,995415378913583304),(314,316949224343182217754622492704),(315,1089973376620331187),(316,1089971177462849682),(317,8929061902373466046632),(319,52174511276858908223245567086349860904),(323,563003285641297949),(324,1819518574713471015),(334,1094498966950027442),(337,183624683593798),(347,13355960682153648021546),(352,85772108693537),(364,100616656593031),(367,604188189753717388217981264050),(374,9335151504965135564988),(381,8117553791813956362419),(382,1540279456911474758),(383,6936818046012461760659),(399,1094477526137757864),(402,2515266397298923014271456770277404),(417,8929206034601757261958),(426,14794739153262386675778),(437,139104060121269),(441,4722884453457749278807),(443,12987084341976047943712),(451,1121526063547621552),(452,70372771102752),(454,7416487435122425118868),(455,15637995654),(458,1139547611231690973),(459,1360113478899417105),(462,128103306305670),(464,247615514129579596624601300998),(467,1139513522210095274),(468,1116992773615460380),(469,123709823754443),(470,13318999609771288756258),(471,120960977617035),(473,37480722140563735033741346),(480,136351656902713),(483,1008905284121591937),(484,8929291605748087439565),(491,4612208486565456117789),(493,7890714018136336801451453955981327),(495,183623811153990),(496,183623811153934),(497,183623811121166),(498,183623408467982),(507,8412728725739240865937),(509,837755302798901281),(510,123709555286161),(523,916177787583101432530488442964),(524,282280555275775397087943393298),(525,9335174031209676832968),(533,842258351462817825),(535,156547004622481810268906287430199360503818),(541,921139219441970303187357696050),(542,544988887400505424),(543,599230685575218345441824800815),(550,9335142491718163513391),(555,1139544311555596466),(558,12987084341976316444704),(559,1540279456911474710),(560,1540279456911376406),(561,1540278906820018198),(595,100617260548239),(600,1117015867454570701),(602,1117015867454570648),(604,819754099772031030),(605,1558296054712582170),(608,118209782136979),(609,657601420891742283),(610,1558296054712647754),(611,1558296054712647706),(612,12987084341976316379168),(613,1558295504352788506),(617,8117553796209653702795),(632,2515266406971510306941989988876316),(638,1026942225773822109),(640,123709555286215),(643,16241279009),(651,819734300173066256),(652,1094495120471548054),(654,9298167940976341516444),(655,563013731606028348),(656,7140032177224344669734709418975264),(657,1585333595798052896),(658,284758551601751309691830812694),(659,11437526324480443850790),(660,5387097863744825597977),(666,12987084341976316444752),(667,68722698223645),(668,576514084792107040),(669,563016481593032760),(678,194621209395299),(679,5756041752418271895585),(680,227),(690,76473745663674071132037320),(691,11142950415492403101743),(692,101167352135857),(700,931039717589282765552942252104),(701,1621361843598065704),(704,5132066197314019215469570044534936),(705,136355079848104),(706,1121521666642125019),(715,76169226524246856866955418),(717,1139513522008572042),(718,32947139636544433371283490),(719,1639378441399271468),(722,127557107556497),(723,1139531665762648237),(724,138554371711148),(730,76473745668173272511553724),(734,1441205211099496473),(736,109412029908191688335450154),(745,15369764993),(751,9298276025712023183453),(753,8264717858556915441690),(754,110025605586145804856688682),(755,13724936103172250435636),(763,9335169527061367193780),(764,1117027414004367540),(765,9298262511619103187123),(766,1135043461982617780),(770,599229174639565999459250823302),(775,13872496536165609562167),(779,118210050629785),(786,9298280542513306992820),(787,7932933216593492770967),(790,4237315833064303522959802078134545244209348674),(802,1121521666642124957),(803,3539072),(810,14351864145614343323654),(811,111829881547431942942285874),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,31133455732197912253612054),(819,4908897768374170732281143832829994),(820,3547451),(821,1042418960044743255793500348454),(822,9335115476167445512380),(824,3514641),(825,3186967),(826,3186971),(827,990912328974688403),(828,3318043),(829,3514653),(830,14499591230488700059682),(831,8412728726288996737169),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,10336018579),(836,1914089222441812010),(837,122407429021691294629068866),(838,136904835391622),(839,14020088509750865256508),(842,4722830383870988599310),(843,76170370064724297943310383),(844,3547439),(845,576491542320398358),(846,963869287847886934),(847,1139547609419415733),(848,3383607),(849,75264635345091306299129985),(850,3121473),(851,116010826260627),(853,3547447),(854,52174511276858908223245561588657487897),(855,576493741612089370),(856,32340979549718945017839630),(857,1139547610225057937),(858,136904298209394),(859,13208332681419566800943),(860,1026944424797143240),(862,13355929156955450859567),(863,576511335945879578),(864,576527280542253112),(866,3547457),(867,13624361099),(868,2028448957264014187361744988487686),(869,3408000),(870,14647165200672710262850),(871,1360223439391162488),(872,14942313105852063088706),(873,15052993570294320398402),(874,118761685926041),(875,80273610948709),(876,9150404799263593168928),(877,3383631),(879,1508769654561849426),(880,3481935),(881,3514703),(882,3187027),(884,80273610948710),(885,76473745632148873740386504),(886,3383639),(888,3449175),(890,3514711),(892,3383643),(893,968376734692081697),(894,3039579),(895,3514715),(896,136355683246194),(897,3506304),(898,1089951383434608754),(900,8929066404872709161106),(901,3473536),(902,3514721),(903,702641815480746012),(905,1116972981198831736),(906,4722848401019082522671),(907,35063091988392191936053318),(908,3449191),(909,9335151500564874297500),(910,284758551638698843234070356050),(912,80273610948714),(915,9334894775043001311370),(916,3416427),(918,3481963),(925,136355885326525),(926,11621966739224950030378),(927,287236849347309189185243791398),(928,287236849716500806075570077743),(930,66524144861216),(935,1441220604195176496),(937,35063091961364546388115530),(938,1139536065151574225),(939,563003285842886688),(940,12322906983029065572432),(942,563016481593065532),(943,1228939),(944,576493191252230170),(945,1094477524124123270),(946,1121523865061097589),(947,3440768),(948,576514084523606048),(949,1062977069368320145),(950,9187505493131952578760),(953,986372990924120202),(954,14020088512500852293692),(969,684627416971264024),(985,1008927827197239452),(986,1121521666105204940),(1000,1121520016703012999),(1001,8929206035155875692742),(1003,819735405792378934),(1005,837749804301860922),(1006,133605831098419),(1008,14315123807345938333762),(1009,76473745663674068514472104),(1010,981864992377716826),(1012,1008886590141939808),(1014,16376553682),(1015,7822338331537795268742),(1017,990912328303599755),(1019,599229175598796691293422608518),(1021,1026919683100868776),(1023,9003105606939157643476),(1025,1135006073687965820),(1027,133605160050835),(1031,14429937811),(1032,12282183815),(1033,75264561468022127991382182),(1038,12282175630),(1052,8265105217604838694970),(1063,11437958663447668777010),(1067,118209782194321),(1070,133605830877331),(1115,1094495120471548102),(1116,196819561537603),(1117,139104060383445),(1118,196819561537571),(1119,125359158403281),(1120,76473745663674071132086487),(1121,851282596369686674),(1122,3449209),(1123,4464634531777025081376),(1124,1026940026482163865),(1125,68723436568618),(1126,12765561280206010277917),(1127,4722884455657577693222),(1128,3481959),(1129,576524531696156754),(1130,8929210537655118815371),(1131,139102986346675),(1132,11142297321521979711530),(1133,53330005327897),(1134,576493191117930525),(1135,8412683683694915035271),(1136,11142315338119512449038),(1137,1094477525801844870),(1138,118209782169742),(1139,1396182408629731366),(1140,101167351930931),(1141,9298276039463032791218),(1142,118211527385238),(1143,1094477525197996179),(1144,837771247731761298),(1145,139104596877450),(1146,1121521666642116753),(1147,1026944424864342170),(1148,136903627448473),(1149,1121523865665077401),(1150,123709018415257),(1151,9335174031209676865748),(1152,14429659278),(1153,12323244746403310125070),(1154,981863889644036125),(1155,11806461172968749006865),(1156,963850593868234838),(1157,316941969755170280864213106705),(1158,1139544311555612853),(1159,15101264073),(1160,316941969902793790644325793824),(1161,3416379),(1162,123157785616442),(1163,75264635345096256584638593),(1164,123159933100122),(1165,1121521666641600657),(1166,1134987379708313724),(1167,11437526317883374059567),(1168,1139536065151606984),(1169,3383424),(1170,3481903),(1171,96723215973969597569564704),(1172,118207634554904),(1173,136901546647641),(1174,8929061902373466046641),(1175,16980418780),(1176,14698381499),(1177,4722830383871055749134),(1178,1540287703248683030),(1179,34760417753075723381899278),(1180,1117010367546572857),(1181,1139536064883155144),(1182,9150593984536427307062),(1183,3416445),(1184,1117015865104793657),(1185,16980418748),(1186,12550611091),(1187,1139547611231617208),(1188,626472924550667999259517182118),(1189,133606032556210),(1190,16309330098),(1191,8966085996559346000006),(1192,120409073827982),(1193,1089990971020664967),(1194,824241204979908742),(1195,102814740168794),(1196,1139547611231699122),(1197,14698602643),(1198,2892111),(1199,8302030243598127038518),(1200,3416411),(1201,2842967),(1202,133605831188693),(1203,1139547610023657656),(1204,136353804197974),(1205,1139547611231748312),(1206,133605831123122),(1207,16644833409),(1208,981847947531182163),(1209,1089990963436904531),(1210,138548934582331),(1211,576529479565672540),(1212,102265051201597),(1213,1089973374874959933),(1214,614089593783652230827212939404),(1215,138548934950973),(1216,15101141145),(1217,68010047157495888950247560),(1218,1008869545362612320),(1219,134704738697353),(1220,544988887132012576),(1221,9334975834338937225364),(1222,16711983288),(1223,1855553418979311648),(1224,1135030266030686301),(1225,11585037196439035699226),(1226,777482566437148365988521435162),(1227,11806492698715896414225),(1228,3449203),(1229,8929061901821495361670),(1230,576527279736946744),(1231,120960977182803),(1232,138554371571884),(1233,102816753819802),(1234,125358554357905),(1235,2028404386284037923462673126735878),(1236,29922832695026112912244742),(1237,2170465435547780508135207559380998),(1238,63145347830456800377835441619514777626),(1239,15532622434706970304559),(1240,3416435),(1241,11142315338119445266446),(1242,136346555850807),(1243,4722636724688629530641),(1244,136904567431383),(1245,1008926723457204320),(1246,136904567079064),(1247,136349642858551),(1248,136351925076011),(1249,1139541012618371282),(1250,990912328974655622),(1251,76473561110659443088392348),(1252,120960977617083),(1253,11437445227251558113302),(1254,1139540463197847709),(1255,4722803382066648186909),(1256,9298001285247925452954),(1257,139100838338653),(1258,139104597278781),(1259,1089990971155439762),(1260,9335079442422691348680),(1261,1794195),(1262,1117027414004408500),(1263,12766281925968196763674),(1264,139104060407989),(1265,11585073225236054728730),(1266,284361177655804617240852458975203653532041354454360098),(1267,9335174025709970989229),(1268,1116993322700849286),(1269,1103514963975757970),(1270,8302012232500166361208),(1271,9298140883638609731611),(1272,35063092006408789468790858),(1273,1121521666642018508),(1274,4722884455657577725994),(1275,1135026963334570077),(1276,1121530461929537689),(1277,554663029812835907590079078447),(1278,136905573990505),(1279,1094495120404332698),(1280,85771570913305),(1281,11476779147),(1282,118211594215559),(1283,1026942225639637192),(1284,118211594494102),(1285,120410617782426),(1286,111829918476942290041921591),(1287,1261591),(1288,1026944424662982860),(1289,563003285909995552),(1290,1121521666642092236),(1291,136351858401432),(1292,12618090917005437370455),(1293,1026944424931451080),(1294,113643749955257344492765209),(1295,71335183583363762073534616),(1296,136904768684149),(1297,118761685377159),(1298,1914089222441615402),(1299,1121496924475957398),(1300,576487143736950822),(1301,100617260548230),(1302,12282126470),(1303,31133049948863736691679246),(1304,38689205310390284046303249),(1305,1558304301049856026),(1306,972895730435285146),(1307,11806492700365767835677),(1308,14429593735),(1309,1026944424931451089),(1310,9298280542513307254996),(1311,10335953035),(1312,125908779761722),(1313,981863890114265121),(1314,576493741612023834),(1315,1094477526070509718),(1316,15101264077),(1317,123154966855713),(1318,1558304301117038607),(1319,68723436552224),(1320,1094477526070542490),(1321,129757941997617),(1322,15101296841),(1323,1026938926232289433),(1324,15033442406),(1325,981870490875019297),(1326,123155503726625),(1327,1139547611231781084),(1328,123708548259985),(1329,221207),(1330,684577383084515352),(1331,1103503417425625244),(1332,62871669594184056575180936),(1333,103366643826845),(1334,1094498968963555482),(1335,1139544861244612796),(1336,136905573990569),(1337,9335169527061367455961),(1338,53330273763357),(1339,1094498968359362743),(1340,123709823754385),(1341,4722884429816101527578),(1342,12618554794363924963350),(1343,106390195055573522660458525),(1344,576519582350270546),(1345,563003285842837578),(1346,247615514018863101733507317766),(1347,120960977617100),(1348,1441220603993653277),(1349,12765709902292852490266),(1350,120409141239986),(1351,1121521666105114777),(1352,118209513709706),(1353,1026944424662892697),(1354,125359426797777),(1355,8929215044004330766538),(1356,134702725243050),(1357,8264798946442770391065),(1358,15089999657227509891106),(1359,12282192019),(1360,7140032177226632102037444595818528),(1361,1099011914909311159),(1362,14698127502),(1363,4722929486155286315037),(1364,84672462856331),(1365,102815746965565),(1366,136905572950073),(1367,576491541783379985),(1368,1121529363222765682),(1369,103366643826860),(1370,1932092624492609558),(1371,15033442410),(1372,8929070911222122463402),(1373,12323388861591386152974),(1374,139104597278893),(1375,133055940403314),(1376,136903694672041),(1377,1139536064882999453),(1378,139104597278925),(1379,990912329109119180),(1380,1139547061408727245),(1381,12323406943610531872782),(1382,118761685926088),(1384,1558304301117038618),(1385,14161469587),(1386,118761685926023),(1387,123157517180982),(1388,1121530462130856089),(1389,1026944424931426461),(1390,15101296729),(1391,16644055146),(1392,1121523865061089449),(1393,1121520017039089872),(1394,11806492698165737947153),(1395,101167352135848),(1396,12618090910408166268950),(1397,123314123386405014953541657),(1398,824256049930616982),(1399,183631797157902),(1400,1121529913046130869),(1401,73446966471072129072193565),(1402,792713258406600840),(1403,14698127510),(1404,1135030266232520905),(1405,86321730314382),(1406,5387097863744825712655),(1407,8929210537651897254026),(1408,9298276039463033012434),(1409,125359426863316),(1410,64080595611957619311370374),(1411,12550643862),(1412,1139544312226996437),(1413,1089970077145382957),(1414,79171683098705),(1415,1139544312227045589),(1416,128107601912018),(1417,8412701700842472407194),(1418,12618090910408166268998),(1419,15101239504),(1420,102816283836554),(1421,2454431560583041301546289728946210),(1422,1228827),(1423,4464634531777024884761),(1424,128108205834441),(1425,7896026202252887867535),(1426,14161502355),(1427,9298262516566905512115),(1428,871582932982233215253380562976),(1429,12987084341976249245728),(1430,1089957431755284594),(1431,8412728729038246043848),(1432,123708816728209),(1433,11544125583),(1434,123616539322239865447612450),(1435,12322888965331752198158),(1436,576514084792041504),(1437,12282183827),(1438,73450582442805770187129014),(1439,136354072633434),(1440,9335043405927614472370),(1441,981886983818403975),(1442,1228815),(1443,1094475876802994314),(1444,100615380738099),(1445,1116991675178483841),(1446,1135044011537137865),(1447,589390329183402363656569190938310137233422),(1448,1089951383904444530),(1449,1094478076094898330),(1450,1950129011422593056),(1451,930969599781064652067789275161),(1452,7969961800084342595720),(1453,990878239617589387),(1454,41377130266582647013642121422848852015),(1455,1089988771796639931),(1456,2028466291749552949036331521163270),(1457,837769589873303595),(1459,2629760),(1460,259998239548003133278107533346),(1461,34760602292582301121052759),(1462,4624936612328326437093035213947016),(1463,120960977551547),(1464,127557308907629),(1465,1121530462734844057),(1466,6369216404555770883881873751531547),(1467,1072111691360831840131811246127),(1468,136904298659993),(1469,1441255797023572000),(1470,114852565094406981922807837),(1471,8707800048280626405516),(1472,940909693458729988909940834361),(1473,8929061901822569136274),(1474,12619077197077225750535),(1475,9335169527061367455956),(1476,103366642786331),(1477,125359426863319),(1478,4722884447410435317786),(1479,10066550799),(1480,1139544311555875029),(1481,2028466291749552949036883760136210),(1482,8929215044004330766540),(1483,1089990971021205705),(1484,152227352245898735853438927594917568786319055415146388936003821640),(1485,11806492736649853075488),(1486,1441220604195110944),(1487,1139547610493149365),(1488,1139547609687875765),(1489,8929070911221921120426),(1490,1139547061408465069),(1491,76473745668182069678473425),(1492,576529479028670524),(1493,1026944421911044241),(1494,427413596380028176164827685574127175155752),(1495,1121523865061040297),(1496,1139547610225058000),(1497,9335174027911947329752),(1498,2974031),(1499,972895730300936330),(1500,614089593783652230827212939401),(1501,57128644878783260614418486),(1502,139103322202320),(1503,73148276912643758413807648),(1504,981870487184031777),(1505,1441220608355901472),(1506,14020966716625668972576),(1507,14315123789751940145186),(1508,1026944424931295389),(1509,1639378441399312428),(1510,11806492700365566509081),(1511,14905419600110645796898),(1512,75264635291046463315312792),(1513,9298276039463033053394),(1514,981904030141407378),(1515,70372771168304),(1516,12550643854),(1517,1630361895557619754),(1518,554663938795141886879371583535),(1519,842273196279382070),(1520,1139531664621707437),(1521,1121529913046163637),(1522,139103321694353),(1523,66498447057536491931697290),(1524,777502516148421481818412220463),(1525,4722848400468722704410),(1526,9335079442422691332250),(1527,1103514961828012178),(1528,12617998490),(1529,1950085030084952078),(1530,1008921229120831632),(1531,819738704729284624),(1532,6899906535768877908119),(1533,9335079445721964552407),(1534,98416425255046),(1535,8966135548799832473746),(1536,114852675792886373519163437),(1537,118211594076303),(1538,118211594076294),(1539,1094498968963571890),(1540,1094498968963571893),(1541,1139536065151566024),(1542,73450582456316567458594962),(1543,15369437304),(1544,981902926401323098),(1545,981868288160776225),(1546,1878064824006098994),(1547,9335043359741414146080),(1548,76473745632148873740427409),(1549,11437499272096421175334),(1550,128107534688406),(1551,6369444173129812637842476311650351),(1552,8929061901821495361679),(1553,11806479189566281744401),(1554,139102919409821),(1555,100615448510550),(1556,963870386017198219),(1557,12765664862997775466522),(1558,101167352037514),(1559,1089992620221554834),(1560,1008906378531954727),(1561,11585118260682304167978),(1562,936852637952909448),(1563,981847947598389338),(1564,13651113095330943262770),(1565,9335174031210079281335),(1566,1504258906229702670),(1567,1008892086827352125),(1568,15033442405),(1569,1121530463204548777),(1570,120409141239978),(1572,1089970077414260850),(1573,6641602578040591900730),(1574,120409074057386),(1575,14698094739),(1577,103366643761291),(1578,133055739748507),(1579,9150648024434629542056),(1580,981863890114265169),(1581,102816753819818),(1582,76473487157030168680571050),(1583,995415378779332754),(1584,120410617364618),(1586,1008891537675518010),(1588,75264598406562216347639958),(1589,8265123232005697019962),(1591,1504261105521393734),(1593,14429692051),(1594,1139536065151565977),(1595,1094492917018550406),(1596,968374534997622918),(1598,968374534997680271),(1599,14429905050),(1600,118210855911559),(1601,73146948904731627220058258),(1603,9334894759099545763974),(1604,73146911988722732079726738),(1605,9298172442927037055132),(1606,1139547611231781052),(1607,819718361281486902),(1608,100061397180470),(1609,1135028616763613340),(1610,1135030815786868892),(1611,1026944424327389329),(1612,1139547610761617589),(1613,53332488683545),(1614,1026944424864317652),(1617,1026919682631098536),(1618,990912328639144093),(1619,73148055839996933675049160),(1620,1139544860908757149),(1621,1121521666642018461),(1622,13355929156955920621615),(1624,9335151509361906786461),(1626,9150548930945954291766),(1627,828762946549137542),(1628,1031447472318914647),(1629,1008923974476701785),(1630,1117015867252736089),(1631,84122774093878),(1632,134704335896755),(1633,1612345848116207654),(1636,8302021236950171861131),(1637,8929233021562488823895),(1638,972895730435014790),(1639,127558181560496),(1641,9298167934925336166493),(1642,1026944424796725402),(1643,1026944424528707788),(1644,8412728729038447386839),(1646,10268844167),(1647,118211594018951),(1649,12322888965331752443921),(1650,9298276039463032750258),(1651,120406858768467),(1652,13208386729564038815782),(1655,702640713217220636),(1656,74055635513298410416554126),(1657,138546787311687),(1658,101167351849095),(1659,12282208403),(1661,100616790794378),(1662,12349530259),(1663,8043483056850581823569),(1664,12282183833),(1669,14698029195),(1670,846818694760842776950768074774),(1671,846824135148410040490903928854),(1674,103366643605651),(1676,139102986281117),(1677,9298276039460415529129),(1678,13651113095330339184727),(1679,134156727574675),(1680,8412728729038313152669),(1682,1135043461781430389),(1683,124806650757288),(1684,8412557571359201657000),(1685,1135041812513841332),(1686,9150404784419448447030),(1687,1099011914909573335),(1688,1094495120471548039),(1689,990912328102273181),(1690,1094478076094898346),(1691,76473708765672976156090523),(1692,8412710711340798935190),(1693,8154424767462272884882),(1695,1612345298024849446),(1696,11437499272096421175318),(1697,76472970648196653763477643),(1698,1094495120404078731),(1701,810742502202212376),(1703,1139547609419391129),(1704,287236849716500806075570118703),(1705,1139547611231748280),(1706,297137347420983308888509530152),(1707,1008926170479853643),(1708,76473745663672971553325268),(1711,67707889381477186628796509),(1713,702645114417979425),(1715,810742502202146832),(1716,98967590600806),(1717,1116992771199459367),(1718,8966144560948835467414),(1719,1094502817254269129),(1720,1094495120404390089),(1721,1139544311555645621),(1722,10335936647),(1723,11437247068317056942099),(1724,134705208270977),(1725,11142099159290017587238),(1726,16711983320),(1727,38689869460746877603864623),(1728,11142653108091565236238),(1729,11807051172558286553136),(1730,139102986543292),(1731,9150688561780017922200),(1733,122408351372412926619615298),(1735,12617998493),(1736,123315045737123898500644930),(1737,9335079438573729448093),(1738,6863017558368784269427),(1739,282280555275775397087943393307),(1740,59485386955573298366970991795922845730),(1741,10537279627),(1742,1026944424595398801),(1743,1026944420635943057),(1744,8966135553199758000274),(1745,74054823978158554413744268),(1746,1026919683100909713),(1748,1026944424595849361),(1749,15369650290),(1751,12765583798204147130397),(1752,136904500322524),(1753,15101296785),(1754,1026944424863801489),(1755,1139547611231649980),(1758,85233218223848497688494090),(1759,117570471139428292293156874),(1760,108816532174561988472799270),(1761,1089950282311655439),(1762,950361788171845811),(1763,1139544311153205436),(1764,139102986395821),(1766,11585037196439035723823),(1767,963869288183242838),(1768,1116992772810154000),(1769,792356585258722914493660520480),(1770,12765709907790813421594),(1771,9298140877039728304144),(1773,123314123386407213708361757),(1775,123616354679154344234074141),(1776,123159664664662),(1777,136904768684089),(1778,13208891130522139811887),(1781,1693423836756484184),(1784,534854176828936406932898627730),(1785,1103507265045233832),(1786,8707655931444491026493),(1787,1139547609419653304),(1788,6789217056979600720008),(1789,9335043392731394293913),(1792,13208337187767973240879),(1793,995412625906122888),(1794,84672664182919),(1795,68916778546300497022845068),(1796,64684505060910222651138134),(1797,9150404814659709632569),(1798,810742502202245148),(1799,86321730297995),(1801,13355924648408021164079),(1803,111829881506892948957519927),(1804,245127845548352407913040568330),(1805,623988277693617491513252724884),(1806,1396198901371297830),(1807,9003105606937009922230),(1808,122407096840672632358789126),(1809,1139547611231355049),(1811,1026919682966642856),(1812,108203104088588605979025455),(1816,1116994970222714923),(1817,648550785088839696),(1818,73450656238788712510881960),(1820,101167352037529),(1821,626472923775778648473661251736),(1822,981883686357368922),(1823,9150422813660022513722),(1824,9150593986187239162008),(1825,1139547609419407541),(1827,9298275991627162722397),(1829,1089950282312065105),(1830,9298122867041077305433),(1831,684603224963620951),(1832,103366643761309),(1834,56826155056903920744022156),(1836,9003105606939157668054),(1837,8965959893569615552647),(1838,968389380955103382),(1839,1135009369000632363),(1842,74961665925842512922214550),(1843,9297861653862831333457),(1844,7896044216647773003834),(1845,7895909108658951888924),(1846,12282110087),(1847,118209782104209),(1849,1094495120403849351),(1850,14698340499),(1851,10537320587),(1852,1089973376687194258),(1853,1116971880478531599),(1856,14429913271),(1857,73148092724462484783751307),(1858,129756332163177),(1859,8264848490437457002592),(1860,9150598488137800417432),(1862,8043618171438351753274),(1863,8117553800061904306330),(1864,1026944424864325785),(1865,125359426863257),(1867,12766110719910909493274),(1869,1558330690402746459),(1870,981870487519322139),(1871,842273747645841542),(1872,963853891262005337),(1875,118209849516210),(1876,981886983818363026),(1877,9150593984536695742522),(1878,9150566911255912357917),(1880,837753100084658209),(1881,1094477526070378630),(1886,16980074653),(1889,102814740168732),(1897,1139531116342124698),(1900,1094498968963309715),(1902,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dac55f85e91cb1 0x25bc23981c71232 0x18c46a4acf9bc2 0x2e525b2c20711ab) (w 0x23c2623c5e90c6a 0xa3406483c705b6 0x25bc0e389590b9a 0x314616d83c691e3)) (q (w 0x186c15e88f116b9 0x4c2a8896f0bfe 0x23544794b5d922a 0x316c6288ba291ab) (w 0x168c5ca863911aa 0x23560e3896f188e 0x1bdc355884f15ad 0x2a8c127840505fa))) (q (q (w 0xaf446a89590b9a 0x168c623861b16ba 0x15444b78473038e 0x213e52c8de106da) (w 0x1a8e4b78c430d45 0x23560d58b651889 0x23541e3821d1889 0x1a8c2f48b950c6e)) (q (w 0x213c4b781c71932 0x23ce1118b5c91ab 0x24540ed85e9191a 0x213c2dc823f11aa) (w 0xe6424e8de1159e 0x71c1ab835906f2 0x29642a8896f08e6 0x2d720edc013156e)))) (q (q (q (w 0x24ec31d8abd0b56 0x2b12427c5d3038e 0x213c56787b517ba 0x15442e9896f038e) (w 0x24540098ab714b2 0x93c2b48ad6909f 0x16846a887410b72 0x184430a8363157e)) (q (w 0x213c2eb85f30bd2 0x174c4b781c7122a 0x76c0098ab714b2 0x20c1b486c88e83) (w 0x8dc11d857103fe 0x1cac20586990e32 0xe942c689f10e62 0x53458c43698a96))) (q (q (w 0xda448c893b0fe6 0x65c12e865310a2 0xed455b8c410ba6 0x29640e1823f038e) (w 0xf742c643698026 0x2344396823b0ae2 0x17143a387430d32 0x15a456b81c306d2)) (q (w 0x2adc52c854b0026 0xbec3204369847e 0xe7c1d289191276 0x17143a1872d0b1a) (w 0x152c2dc8369049e 0x18541b18abf0b42 0x175c2f985e90c22 0x29642e9896f038e))))) (q (q (q (q (w 0xbee3a081db156e 0xda62d985af0d45 0x1a8e4b789170b71 0xd8c567844b158d) (w 0xda435185a10f6a 0x71c0ed874105f6 0x29642a885d312de 0x356433341db956e)) (q (w 0x24640fe8bdd1bc2 0x136c28884ff122a 0xe6431d86a306c6 0x174c4b785b90c22) (w 0x22ec0098ab70aa2 0xbee0e381db0b2a 0x71c1b488f30c79 0x96c39f43698b66))) (q (q (w 0x24b456b45b38386 0x4c48a81fd0b66 0x296455f854b047e 0x1fc329877e8b67) (w 0x1d1c34c82390ccf 0x174c1278da50b8a 0x12744ec46a3847e 0xe7c48c84051bc2)) (q (w 0x164c5ed85c30d6e 0x1a4c39489b10e32 0x2b5c0e182370d22 0x4c2e986a30ad2) (w 0x18542fa85d7047e 0xda42f48abf0a96 0x71c0ed859505f6 0x1a4655b8a5912de)))) (q (q (q (w 0x20c3da8a2f1bc1 0xecc4d583b5077e 0x17141a880b504a6 0x31042e986230b86) (w 0x296455f854b047e 0x2b5c00981f7032a 0x7cc62e83c703a6 0x17a430a85b30d22)) (q (w 0xda42fa8ab70bae 0x25bc0ed859505f6 0x199c11d4693838e 0x92c34987470d32) (w 0x2b5c62e81c3078e 0x16cc11f801314b2 0x25bc2fa85e90c2a 0x16541b485d7038e))) (q (q (w 0x7cc55b82fb03b6 0x40c6f045b38d22 0xf940dc836d0572 0x1a6437086670476) (w 0x36942e287470e86 0x16242d98569049e 0x185455f854b0d22 0xda42eb85f50bd2)) (q (w 0x76c2ca82fb047e 0x71c52c8ab70026 0x24620edc5d312de 0x306452c8abf126e) (w 0x174c4b781c714be 0x124c6f085ad07ce 0x174c45f896f134a 0x245217dc1db08e6)))))) (q (q (q (q (q (w 0x1d1c3348b6f1326 0xc2c2eb854b0b86 0x18ec55b8405024e 0x174c2688b130cda) (w 0x2afc20183cd17ea 0x25bc0e380330836 0xbd40fe8ab686d3 0x164a2b4c9150616)) (q (w 0xe940fe83e1176a 0x162648a8ab70a96 0xecc1298e8115ad 0x16342e2819503ee) (w 0x1b7439489b10b26 0x2adc2a583a507c2 0xf1c2eb861503a6 0x1624194832d0c76))) (q (q (w 0x246449b8de10c82 0xf3455f8a5906d2 0xcc201841b076a 0x11cc0e3862305f6) (w 0x174c45f83e712de 0x76a019c1db0726 0x76c4d288bb0b5a 0xcc33381c70ba6)) (q (w 0x285456f40338026 0x2ac438041d38066 0x194450a88a683b7 0x24bc0e342fb8066) (w 0xcc0e3853d0eaa 0x1eb406f88328727 0x2c5a201c651079b 0x2e5220dc0330726)))) (q (q (q (w 0x136c262453d89ee 0x1bbc2ca896114e6 0xe9450c8b6b081e 0xbec4b4853d167e) (w 0xcc23981c71422 0x6cc5a542fb95be 0x2b222c4c1b5035e 0x162417d85b38a12)) (q (w 0xcc0ed841b038e 0x199e0198a1505f7 0x224426289631431 0x21d426d83a5081e) (w 0x199c4978865112a 0x106c23981c70a7a 0xcc17d849903b6 0x76c1af8bb083b7))) (q (q (w 0xcc17d8393038e 0xbee122878a83b7 0x150a20dc651114d 0xf921c9c0330726) (w 0x1bbc3708961149a 0x199e1b683a50de6 0x100c42e8a771d51 0xbf4230840501ae)) (q (w 0x154420d836d0cce 0x12ac59f81d312d2 0x13dc284850d17f6 0x16241c984db1242) (w 0x71c0ed85bb0d6a 0x150a019c03308e6 0x14342a041d3992e 0x1d642a586de83b7))))) (q (q (q (q (w 0xff46054393881e 0x106e31a8a1e8807 0xb142a581c30cc9 0x1e8456b8ab714b2) (w 0x40c48784ab8ca6 0x11ac566836501ae 0x4c01984670daa 0x25a4432813c8ccb)) (q (w 0x10140e386651bc2 0x2c4430c4665881e 0x19b64878c0a8ccf 0xcc0e3896f0b12) (w 0x3274309841a8b13 0xcc6be8967152a 0x106e0e385f30bea 0x119c1b284ab0025))) (q (q (w 0x1b54333841b01ae 0x106e019846b0206 0x1ad455f85e90fd9 0x19942c48467838e) (w 0xf1454344ab880a 0x2cfc27b84d10a7e 0xf1601981c712de 0x71c0198d7d0cd9)) (q (w 0x101425583c50c27 0x2afc39e85688ccb 0x16840fe88ff0c82 0x2a1c55b8a5906ba) (w 0x49c268839f0066 0x4c48a81c709aa 0x1b1c1d846919392 0x3fc73c4693899e)))) (q (q (q (w 0x13640a3814b034e 0x10fc56083c70d26 0x187c00985f5057a 0x25ac27f85ff0c32) (w 0x174c348893b0afa 0x1a4e48a81c70066 0x71c6bc836b0c41 0x1a4c48c436b8066)) (q (w 0x101425583c50cca 0x31140318c608c43 0x1a8e0a684d9065a 0x1ad600480631911) (w 0x1a8c1e38ac118c2 0xdac310814d09b2 0x1a4449d857d12d6 0xcc33289190ba6))) (q (q (w 0x71c20284ab078a 0x1a4449d857d1766 0xf1433285d31232 0xcc0e384050956) (w 0x534349896e878b 0x2b041e344ab89b2 0x15f44b586a30d6a 0x71c01985d31276)) (q (w 0x1a4c4b78691099e 0x174c49d857d06d6 0x25bc34884ff0762 0x15f45d984ab038e) (w 0xcc0e386911276 0x27c2255c5d312de 0x186452c85d70a96 0x25ac55f8ab70b2a))))))) (q (q (q (q (q (q (w 0x71c1cf896f0066 0x25bc0198618899f 0x2b5c6a880128c43 0x2dbc560891514b2) (w 0x175c2fa8635078e 0x25ac55f84cf0c42 0x168c2ca896f0066 0xf142d581c7156e)) (q (w 0x2c4027842e899f 0x15a4178856d0b26 0x1d0c33488d10e5a 0x170c0fe834d0e8e) (w 0x82c48a80130e2e 0xf1c185832d0a96 0x190455f85d7156e 0x159452c8ac513c2))) (q (q (w 0x15f42bf86eb1276 0x31042e9896f0ae6 0xda4009442f838e 0x19041118a590b72) (w 0x71c1ab84ff0b4a 0x187c52b862686d3 0x16e41c58b9508de 0xcc4b586410446)) (q (w 0x1bac1ac81ab06d6 0x174c4b781c706d2 0x15a631b86188717 0x10c44728103094d) (w 0x4c15e843f15a6 0xcc4b585ff0c3e 0x330421fc1c712de 0xe2c62a85690c7a)))) (q (q (q (w 0x174c1b486eb06b2 0x71c4b7803312d6 0x315421f4369922a 0x2b0413b891509f6) (w 0xcc4b58369078e 0x129e4b781c706d6 0x17cc19a813b087d 0x9dc253863b0c82)) (q (w 0x24541b483c71582 0x133c217896b06d6 0x25bc01983c50956 0x2fbc58c4277838e) (w 0xf1c56086b5164a 0x25ac31d838b16de 0x12ac217836b0066 0x25bc0e384cf078a))) (q (q (w 0x67a1b4c277029a 0xc0c5608d43020a 0x2c945af86371906 0x13ec4b586190c3e) (w 0x9dc0a683691276 0x71c25584cf085e 0x174c4b783c50066 0x10fc58c891484ef)) (q (w 0x315421980090192 0x25bc019896b088a 0x10fc48a4369838e 0x10cc06480c7164a) (w 0xcc4b5863b0be6 0x9dc1b481c712de 0xda6653842c8193 0x297c31d836b8be6))))) (q (q (q (q (w 0x15f413b8033038e 0x35621c5c96f0192 0x11141b481ef0aa2 0x71c064857d0716) (w 0x32613b896f0066 0xcc0e388f1128d 0xdc4710436992de 0x15ac45e88b90996)) (q (w 0x179c38c86ff0e96 0x16344f8872b0e5e 0x24541b48abf0a96 0x17cc222827d1742) (w 0xf1c52c8551086a 0x15cc2be857f06c6 0x17fc2e981c70c46 0xda655b83a512de))) (q (q (w 0xe942a58a2113e1 0x25bc019896b157e 0xda452c838b838e 0x16542d185a1156e) (w 0x24641e281c70192 0x3a1438b40c984ee 0x175c1e3836d0446 0x190431d89e11bc2)) (q (w 0x152c1e281c70836 0x3242338a59156e 0x175c1c9436992de 0xe4e20d863b1bc2) (w 0x24640e3836907ce 0x3242338ab714b2 0x71a1b4c27712de 0x2adc52c89190726)))) (q (q (q (w 0x9dc4b780c908ce 0xf9c5d785b8838f 0xcc1b4857f038e 0x27f438e41c792de) (w 0x106c3a98de10bae 0xe942a581c709b6 0x24641e28033156e 0x25bc064846714b2)) (q (w 0x199c6f041c784ee 0x1cac38c856b06da 0x27c42c685730bae 0x2adc1d2854b0716) (w 0x119c52c81c70b2a 0x25bc13b89190192 0x131a019c3c50066 0x93c09385c70dfa))) (q (q (w 0x162430980328193 0x71e5d985b88067 0x263a102cb650409 0x5246a142779246) (w 0x210c499881e86d3 0x103c263438b9b02 0xf1620784628727 0xcc41e8a370f81)) (q (w 0x1407f8b82878f 0x10b60c48aae8837 0x2bca217c12b1325 0x1bd4231443f89ca) (w 0x129e55d83e088cf 0xe22255cc150d95 0x1b8438544cb8066 0x15a61228388899f)))))) (q (q (q (q (q (w 0x1ef22c4cb550c8d 0x6340bf88611756 0x251448445d390ca 0x24222f3ccdd1b36) (w 0x39c4a28cdd02de 0x174e2e9816f8f3a 0x174c6e783271b1d 0x5fc0b7432781ce)) (q (w 0x1c2a0b7c3270f7a 0x63c4304327944a 0x39a2e9c16f0ef6 0x2f2474945f58272) (w 0x1e743de86139302 0x1dec2e981890306 0x184a0b7c86502de 0x340402345d390ca))) (q (q (w 0x1b1455583488c43 0x13844374627848a 0x5a45b7832f10be 0x189c388463589b6) (w 0x18d40b780330992 0x14402d805d07e2 0x5dc3bd80ed1212 0x18844a285e702ea)) (q (w 0x17d42e988611016 0x17d6270845c8ba7 0x188630a829905c9 0x381a313c32b1c11) (w 0x3340b246358132 0x179e2f380468c6f 0x12b43ce46658f3a 0x1a4615e82c50c3e)))) (q (q (q (w 0x1622349c72d0e15 0x234438546a38616 0x74601381d08d6b 0x199236eca8f128d) (w 0x9dc332c7bd058a 0x1b7e411816f0a6e 0x1bbe6da8a611241 0x1bce15286ab0c8d)) (q (w 0x1dec37ec07f1265 0x1bce12786f28e03 0x196a388c0ad0cb5 0xcc49147178502) (w 0xca454c863c8e3b 0x1cbe0ef8b688e57 0x1b02398c2a11b81 0xc8c332473d8592))) (q (q (w 0x208c0b783490696 0x2bac54e85bc8ccb 0x1ef42f3879d058a 0x1f7c43184eb09de) (w 0x187239fc823109a 0x1d062f9863f16f6 0x179c3de8ddf1bb5 0x24e465e8523068e)) (q (w 0x1cfc437874110da 0x1f7c43182430482 0x2694405816f109a 0x136c200886110ca) (w 0x1d04436473f88e6 0x1cfc36f874510de 0x248c38386bb1046 0x2ce426d8865134a))))) (q (q (q (q (w 0x1004430876908e6 0x1c0239fc3e702de 0x1ad471446df8dbe 0xf2235ac86b10d2) (w 0x2e8a1e4c9a10b52 0x217c1e481b10456 0x163c2c681f3074a 0x21a42a580470b2a)) (q (w 0x1c2c396886b10ce 0x1fc332877a8793 0xf242dc823f1266 0x219c35a857310de) (w 0x248c35d88231016 0x1dec3958dce8793 0x24cc11b807f03e6 0x219c0e1823f0b5e))) (q (q (w 0x13dc59c88608b1f 0xf6442f8b6f09b6 0x16542c6839f074a 0x11c1e4858f0b72) (w 0x21a4467854b02de 0x1ad42b9886b0386 0x1a64411880b10ce 0xf26385872d0c8e)) (q (w 0x1dec03f82450475 0x1a641e4873f0b1f 0x208c43381c30c8e 0xc9a1e4c0331016) (w 0x24e42c44327874a 0xaf471189388b53 0x1bcc55945af8792 0x1a8c01980471046)))) (q (q (q (w 0x35cc0e1869d0b5e 0x5bc405855110ce 0xcc02383c91046 0x17540628d3a8b5f) (w 0x26942dc46a38606 0x8fc3bd85730d6b 0x1d441a589970c16 0x93c15286a10d76)) (q (w 0x154443381c30d46 0x17bc405886d1272 0x72464686410bae 0x5bc2d7832d0b46) (w 0x11c1e488651046 0x15fc2d441c98066 0x2a222d4c03302de 0x21bc019816f16ce))) (q (q (w 0x12b453f88608b5f 0xb1430e879d08e6 0xcc411816f1272 0x1ef4351c1c910de) (w 0xa9415e85a90c4e 0x191c12787070d56 0x202c2e781c31246 0xf24411855110ce)) (q (w 0x16a618580470066 0x13843de8aa510bd 0x1dec6d9886109de 0x136c34a807d00fe) (w 0x18bc318856d0b0e 0x248c385875b11a2 0x161e43388690386 0x72443780331046)))))))) (q (q (q (q (q (q (q (w 0x16a42eb830b0ae6 0x7242d745a98026 0x11c18181390f7a 0x2c1c3de43038b52) (w 0x35c49186bb1512 0x5bc181824f0d36 0x72443780331046 0x5a2181c939008e)) (q (w 0xd8c0a184fd00ea 0x1a8c2218bd50f7a 0x9cc15282bd0c3a 0x208c2e785cd049e) (w 0x1a742be85a910ca 0x15fc1e4804717c6 0x13f619d858680eb 0xd2419185d30f79))) (q (q (w 0x5bc162879d09fa 0x21bc01988230ae6 0x29ac3de44fd8392 0x13f41528a89049e) (w 0x1c1c35580750bae 0x154449186470d76 0xcc411816f0386 0x16a402381c910de)) (q (w 0x1d6009830310ce 0x14e41bb83f31b15 0x187c43081a308e6 0x1a4416182bf0642) (w 0xe243bd886d057a 0x218c332874504ee 0x208c0b7884d0fbe 0x1c1c35d823f00ea)))) (q (q (q (w 0x72443780331246 0x21bc01986de8607 0x2ce21f9c8230392 0x29fc3de44fd89c2) (w 0x21843ce84730bce 0xaf434882c50c3e 0x1aac47382a510da 0x5bc49186470e0e)) (q (w 0x1d40e4886f0066 0x9143bd88230386 0x191a1f9c24f07e6 0xc2c53545878066) (w 0x179c3ce82c5068e 0x208c023803302de 0x1b1441181c30b1e 0x11cc50940478d32))) (q (q (w 0x2a2415e89390c3e 0x5bc02387bd09de 0x1b1403a81c910de 0x136c0e940478b0e) (w 0x25b42e785d712ee 0x10042dc85510b2a 0x2184437803310ca 0x1d418183f3008e)) (q (w 0x1bf2023c3c90392 0xcc023877b048a 0xa7455940479046 0x1d613581b10aa2) (w 0x11e405804710cd 0x20bc0e4c40f1465 0x11ec369429d904a 0x133c3ac430388ea))))) (q (q (q (q (w 0x192c2778b388793 0x163e18884ca87e7 0x2ad438145a98306 0x2f6c41245af86da) (w 0x179e0ac81748ba7 0x2ea2313ccbf02e9 0x7142b846658626 0x126459741c58a9a)) (q (w 0x9da348cae30a9b 0x13943e446a3847e 0x1a4c2c946df915e 0x1bce16388488d27) (w 0x1d82380c0330d95 0x7f4514472b84b6 0x318239fc8471156 0x53e004814f164a))) (q (q (w 0x39423a0c50d0a85 0xe6c5034743865e 0x1efa3a3c11b023e 0x29aa3a5c17f1d7a) (w 0xb141544753865e 0x135c28e84d88ec3 0x914053878c8a3b 0x2fcc32340a7847e)) (q (w 0x1fce4c288848fdb 0x1a3e1a486a50d1d 0x34ac21884430c39 0x208e23f876e8d4b) (w 0x1bc429c8ce708bd 0xdb41e2484f8ece 0x142419685a6878b 0x214607f8e9e8b4f)))) (q (q (q (w 0xfc2d083f90b71 0x7c41cd8113130e 0x21ec61c8878807f 0x219661c87c890bb) (w 0x17ee5938da30bf5 0x9b4195806b1ca9 0x1fec428814901de 0x263413786250afe)) (q (w 0x14e245cc267055a 0x1d9c3788d0f1ac6 0x2bd401984d519a6 0x112c62982231177) (w 0x1a940a480d70946 0xc077839d04da 0x1fec42882030206 0x99c4c686250afe))) (q (q (w 0x22e4239826f055a 0x2054292880c917b 0x149640c880b102e 0x202e3c285af0ef5) (w 0x20362d7897308bd 0x1ef40b782450a6d 0x1bc4405880d10de 0x28fc66485250ece)) (q (w 0x11cc01983630966 0x22f411483048967 0x35c12788b90966 0x9b4352814901de) (w 0x214410181030afa 0x2634312857f0ff6 0x12ce13782ad04ce 0x165a40ac05102ed)))))) (q (q (q (q (q (w 0x1fec42882030292 0x99c4c686250afe 0x22322cbc2ad04de 0x248c3ad86311c9a) (w 0x165c182830b1176 0x20540bb87f71322 0x9b4352814901ae 0x40c00180ef073a)) (q (w 0x1fec42882030066 0x99c4c686250afe 0x187459385d704de 0x17ea2cbc2ad0966) (w 0x14fa035c32b00d6 0x2c9c03585970b62 0x15fc3fd84b30c3a 0x2634133826f0c4a))) (q (q (w 0x1ae4288149055a 0x1aec406816f0691 0xcc3b389230de2 0x1d0c1858a671392) (w 0x11cc08180d7060a 0x8e403f880a84cf 0x15429286470d32 0x92c13381f305f2)) (q (w 0x11cc01f89eb047e 0x15fc56080330c36 0x52403583690356 0x9bc127898d0206) (w 0xabc15680d704da 0x1c0a01fc8510006 0x1ae55a80558066 0x8e62e3840f10b9)))) (q (q (q (w 0x10ca133c6f514f9 0x128c6fb42ad888e 0xbe61918770855f 0x36a213ac64f04e9) (w 0x268c65144b39afa 0xb7c100452583ca 0x80616b82690bda 0xae2134c2dd11f5)) (q (w 0x101417e42df807e 0xbc0168a468b2f 0x16c60138e5a805b 0x17b605f821f1a29) (w 0x87c2928d271295 0xa540f2826f14a2 0x2fc2f682068a4b 0x14945a940bf8012))) (q (q (w 0x149613782b50576 0x2fe00280bf1d65 0x17b6361870d1651 0x18c2cd88d704f1) (w 0x5345b78b250e12 0x6c462e45fb9392 0x13dc5088c9c8d4b 0xd642f982ec8d87)) (q (w 0x1fde23e845c85db 0x1e1a16fc2df0565 0x165a35ac2450d6a 0xb6c16f459786da) (w 0x12444f6480d839a 0x205e2f485cc902b 0x2e6a428c4ff1591 0x192c2fa485d8c9a))))) (q (q (q (q (w 0xbb61b082ec8beb 0xe2022c64f0089 0xc4a740398c96 0x22e63248b568c9f) (w 0x91a393c0090e4d 0x1451642478ca2 0x1861ac80609177 0x2a9a397c5570e5d)) (q (w 0x52430248bd8c96 0x1a3e329868e8c0b 0x1ad246ac9fb10e1 0x18441b546b5847e) (w 0x1946328866a86d7 0xd22335c33b13c9 0x17fc02248f18066 0x19363268664808b))) (q (q (w 0x1302332c1511d05 0x225435a40fd81fa 0xdae2f4836a8983 0x349a35ac0d708bd) (w 0xca631f832d0652 0x3002479c5570ad9 0x10743614317862e 0x1b0e09587c0883b)) (q (w 0x23da47dce5f05e9 0xfd456348f7829a 0x23fe5de892f1606 0x158444c81ef0c75) (w 0x129c56549158ac6 0x8a41158b7e894f 0x136c4b088cc922f 0xb7a48cc6cb081e)))) (q (q (q (w 0xfcc735492d8372 0x129a49bc7691c9a 0x6cc50a4939899e 0x253e122877e9297) (w 0x258e3b48e670a71 0x12ac4d8823912e5 0x3934270879e8473 0x11641bb84c908fe)) (q (w 0x25b6758883c92d3 0x21224b7ce1b02cd 0x17524b9c79905a6 0x2b82214c42904e6) (w 0x78c57649858f6a 0x2cc21b8418930f 0x297c11587fa8167 0x207a20cc9591b6e))) (q (q (w 0x8ac52f44378de6 0xb1c42e422b9b6e 0x1fee4648b588de7 0x25d43dc83231095) (w 0x17c62f88ca892eb 0x1cba4c7c7451169 0xdb417e49939636 0x32745628a109347)) (q (w 0xb3c1a549c9925e 0x135c61784d893c3 0x1c1c36d83de93cb 0x20b406f87a68db7) (w 0x1dfa4f6c9a308be 0x4c609887c10306 0x36424f8c0350239 0x27ee22e837707da))))))) (q (q (q (q (q (q (w 0x55a4fec2bd1d4d 0x4a475941578702 0x284e0a18cd4940f 0x1ae2092c4530249) (w 0x35c34d46b994c2 0x335c508867e943f 0xb745b9467f9662 0x289601982769443)) (q (w 0x2a02516c22317c1 0x29362078a338066 0x21122dbc5b70a89 0x2946093812b060a) (w 0x1c0252cc3a51155 0x296425d8a6792c2 0x13dc43d84db0256 0x3234516850d0f96))) (q (q (w 0x9da52cc223044e 0x9a43d58a6b82fe 0xcc30f82bd1062 0x29cc14f8ba294e7) (w 0x8fc52c88470362 0x89c64687cb043a 0x28b42db850d0446 0x187c15e8bd694b3)) (q (w 0xcc18885b7047e 0x103c12d84aa94e7 0x143453987bf0f6e 0x18642eb8a2d09ee) (w 0x9da539c0330b6e 0x8fc3c784031402 0xcc516850d0366 0x29cc30f82bd04d2)))) (q (q (q (w 0x29ac3cf4a018b6e 0xaf4500891914d7 0xcc53982690c3e 0x13dc52c85b7047e) (w 0x8fc5354919945a 0xcc1348a2d09ee 0x9a62db861f057a 0x131c26283a514a1)) (q (w 0xcc500c6cb12c2 0x136c10e8269081e 0x322134c223145a 0x1efc1828301081e) (w 0x136c10e82690f72 0x18642eb84f70a1a 0x3261118a2d0b6e 0x2802134c6a50f71))) (q (q (w 0x3234134840f09b6 0x874516850d044e 0x9a601980c90446 0x32413486a51075) (w 0x323410e8a591232 0x28b427b8223044e 0x1aec37c8e968193 0xaf4019816f0696)) (q (w 0x217c182861f024e 0x87411f80c901ce 0x88c2db84f709b6 0x140449040c9945a) (w 0x6cc64680c90fa6 0x13dc2828223044e 0xe941f040c9945a 0x48c14b811c844f))))) (q (q (q (q (w 0x14343e2892084d3 0x14062f48a70852f 0x29122dbc2450b51 0xb143cf491983fa) (w 0x21f4130879e9403 0x12aa130c03310be 0x28b62078b8d1712 0x14144908a95070d)) (q (w 0x2e942d1894b0192 0xcb42d381b31b92 0x285c07981788193 0x67464681290b62) (w 0x34d402f80bf0442 0x1aba05fc32d0192 0x233418884050fba 0x32638186ff0256))) (q (q (w 0x1eb43c586ef1115 0x22740bf8183030e 0x4ac1888a4481e7 0x222c0c7878a8253) (w 0xe1e0028c768443 0x169e29c8cff0ed1 0x2d323eec2d30f1d 0x35ec32c48cd8b76)) (q (w 0x252e15f82c3178e 0x285e0fd80810d29 0x1312528c0e11aed 0xefc2c64a59880a) (w 0xa543f14a6b876e 0x36dc4a385011afa 0x107c24a846a8fc7 0x29ce2878dc694e3)))) (q (q (q (w 0x28a435d82a10e9d 0xc4c0fe89230e2a 0x2a6670f861c94ff 0x1e824bbc64b12ed) (w 0x1f02553c78f030e 0x2aae553818d02fe 0x8ac6db8c3b0669 0x152c4214ab1921a)) (q (w 0x323c4174ab5908a 0x2aee23e8768956f 0x150a55fc1fd11b1 0xcc2674ac79792) (w 0x1d9c2c589ae9597 0xdb426783e50d2a 0x26be5308a1a8b17 0x1b223f1c22b0fc5))) (q (q (w 0x102c5ed804d06e2 0xf94535837b082a 0x89c540854b15a2 0x1c2c39686e1074a) (w 0x2f421b8c7030dfe 0x17a436e8947142a 0x34c14d81688817 0x1da20b4c00900ca)) (q (w 0x2a920c5c3f10316 0x47214dc13b1aea 0xc8c3e344158886 0x347443146c99152) (w 0x156c2aa8873112e 0x8e611c86ca8dbb 0x1df43c286570f0d 0xcde61a833690c7)))))) (q (q (q (q (q (w 0x1dfa4a3c6f508bd 0x8fc6fa4acf955e 0x37e256bc34b068e 0x112420a42d585aa) (w 0x5b41168642882b 0x30c292422d8666 0x9bc53b8da1018e 0x2b7e65d8b1e8187)) (q (w 0xfde6be83f70a89 0x15146da83d31525 0x2b8e5e98ad495c3 0x2bb607c80ff0e1d) (w 0x2bce3ee88b90f1d 0x230e461873b0ba1 0x2bd609b81350e25 0x2b32589c4a10da9))) (q (q (w 0x2c7e1ac8493083e 0x2212592cdaf0f91 0x192c27e4b279c9e 0x2e2c51d8cd689fb) (w 0x28ee0a487048c97 0x16223f6cdc30fd9 0x1fe43308a9d0596 0x28ec0bb4b29912e)) (q (w 0x25145a88cdd1477 0x26864d085b89663 0x3a4a382cc4f0e09 0x36c259fc9811436) (w 0xfa44c945858b0a 0xa2c10a84410706 0x9dc360899d0ed2 0x21643fc8589177e)))) (q (q (q (w 0xb4c0c6852b0066 0x19824c9c7ab091e 0x2f142cc8bcf13c2 0x225c42c87f90c5a) (w 0x2c2a2ccc0331032 0x187c34f86610afe 0x1fe415e82cf0596 0x1940b5462d912e)) (q (w 0x34cc1ab80d30762 0x50c2818d930cee 0xbb413e831b0f96 0x162413b830b179e) (w 0x22ac2cc88b30c5a 0x1aec1f48aeb0da2 0x11cc244848d127e 0x14e436589231672))) (q (q (w 0x226444b88590ff2 0x1eac0c680331032 0x326a069c9931162 0x1eac069886b08fe) (w 0xd2c31688b281a7 0x2bac3688bcf0b32 0x206444b88590ff2 0x11cc458818d0066)) (q (w 0x16420b5c48d0912 0x7f40b583b7077e 0x24fc35d8bcd1156 0x1b2c4918b390e5a) (w 0x34c42385390e16 0x1eac0c680331032 0x1d0c42340d39326 0x22cc2c881f303fa))))) (q (q (q (q (w 0x13b427583c30f96 0xe7c5b7416b8772 0xcc38186e307c2 0x35c16289ca876f) (w 0x534472817b1062 0x1aac45283b700fa 0xede40c80330c8e 0x2f3c46e8b9d09e1)) (q (w 0x1b441db8847179a 0x1234296886b02d6 0x21643fc84891996 0x1eac0c6852b112e) (w 0x1b1406984db097a 0x22ac385872d0c8e 0x204a0b5c0331032 0x1cfc41882bd0372))) (q (q (w 0x1b140c688db0696 0xede40c80330c8e 0x31221dfc33b04fd 0x25ec4598e431a32) (w 0x2b041df858910ba 0xba401988971062 0x26a402585908787 0x370412c80170766)) (q (w 0xa9434a82a910ba 0x1c7c1e182c50386 0x904121867d114a 0x22c444b87f9076e) (w 0x1d9c38c86690d56 0x7f4174870b0e5a 0x191c3628bcd1156 0x5e019818d1032)))) (q (q (q (w 0x21741858d851165 0xefa1dbc0330b12 0x90412183b7058a 0x191c33486c5112e) (w 0x206445581fd0066 0x25ec6c988b2876f 0xedc1a48b9d0616 0x226424987b5093a)) (q (w 0xba401986470d8a 0x22cc4a4863e8787 0x20c418582bd0372 0xd241a5873f173a) (w 0x191c362818d11b6 0x124e17488190066 0x113640c844d1729 0x22cc18986ad10b9))) (q (q (w 0x90412183b7089a 0x7f400b83c30926 0x22ac0c688b1112e 0xcc32386690d8a) (w 0x2ca44fd40179032 0x634019889710b2 0x90401987030e1a 0x17ea1dbc8190486)) (q (w 0x10144d1886b130a 0x15fc2dc89c30b42 0x22cc5d08dc91892 0x226411f88a5076e) (w 0x211c38186f51162 0x1da41f383bd002e 0xede26d818d0066 0x6e451481f31889))))))))) (q (q (q (q (q (q (q (q (w 0x20c418582bd05be 0xedc46d83490696 0x1da41de8017108e 0x63406984db02d6) (w 0x1b144c988b10f56 0x5e40c80330c8e 0xa041528231064d 0x16241208243064a)) (q (w 0x22ac32386ab11b6 0xba419786410b2a 0x1f2c26d88970ff2 0xb1427088b309c6) (w 0x34e019818d1032 0x1b4457583ed0ed1 0x90c1868bcf0cc2 0x63446d85890482))) (q (q (w 0x137c0698847058a 0x225c42c87f909ba 0xa92069c0331032 0x229433081c30502) (w 0xfa412082430da6 0x1624244848d0cc6 0x14e43b38b3911b6 0xb1444b88590ff2)) (q (w 0xcc3d5818d1032 0x5c43d87ab01a6 0x17d454e8aea81a7 0x279c2dc416b831a) (w 0x11cc2da43b78b46 0x2ce43b485f309b6 0x22cc1db83e7134a 0x8fc121830b02d6)))) (q (q (q (w 0xb6c1a585bd1892 0x21643fc82bd05ae 0x63440c8899112e 0x248c35d87030e1a) (w 0x12346cb416b8066 0x2a0456884891996 0x190426d88ab08ba 0x14ac44b8c490b46)) (q (w 0x1c0c3868b2b0dfe 0x5c43d8033031a 0x8c466143c38f56 0x1c7c193886b0af6) (w 0x36143418595130a 0x13741f688a50b72 0x14e43b489a509b6 0x186c23988ab0be6))) (q (q (w 0x225c42c857f1582 0x2cac3b387191132 0x22c401987030e1a 0x113640c8243047e) (w 0x22ac27186bd0649 0x390c1d984730a72 0xc2c22683c304fa 0x1c2c39688970ff2)) (q (w 0x2cac4c988b102d6 0xcc0c687030e1a 0x5c43d80d31062 0x90c12088b30f56) (w 0x1374345427d9032 0x198457585390ed2 0x9f41a382cb179e 0x21643fc82410486))))) (q (q (q (q (w 0x2cac49186bb112e 0x63440c87030e1a 0xcc00b887b0f56 0x211c496823684fb) (w 0xf0e40c830f041e 0x1da426e83ed0da5 0x1c345958aeb0a72 0xf0c1c4444d8e06)) (q (w 0x1c2c49288190482 0x2a7413e43c38066 0x1984165834b0b7a 0x113449186bb0ff2) (w 0x5ac1e18859112e 0xcc381870d1656 0x20c44c988b110f6 0x1eac0c6801701a6))) (q (q (w 0x90c1678276802f 0xcc40c801701a7 0x242a00bc7ab031a 0x5ae0c682d3091e) (w 0x1c0c08786710129 0x9140c6818b155e 0xcc40c807f07e2 0x5e3d580170f12)) (q (w 0x25ea04ac2451449 0x9fc1df87ed1236 0x226444b884703fa 0xcc06986470cd2) (w 0x22c416288310786 0xaf440c88ab05a6 0x1eac00b88890a0e 0xbfc7368a3a821f)))) (q (q (q (w 0xc2c03e8dc303e6 0x141c1c4823b046e 0x206401986470d32 0xaf408782df0372) (w 0xb4c45882c51062 0x2d4405242378f56 0x1e2420080211176 0xb7c11b823f048a)) (q (w 0xb4c41888b1021e 0x1eac40c82bd058a 0x21aa010c0171112 0x35c5a885af01f6) (w 0x2294093817502ee 0x151426d847315a2 0x265c3c484011b66 0x191c36285070042))) (q (q (w 0x206445587030dfe 0x21ec00b88890066 0x24c427c897a81f7 0x16243c4830b1b66) (w 0x141c07d8021132e 0x191c36280171112 0x1f2a00bc8190066 0x1bbc45983231b3e)) (q (w 0x22644cb85890f12 0x248c35d80171032 0x146a010c5070066 0x2b8458b897d07a2) (w 0x1bbc35c8a611b6a 0x9143c484010c26 0x5c40c8899047e 0x16cc5498c7481f7)))))) (q (q (q (q (q (w 0x184c3e583231166 0x3ec1c480171132 0x2de207dc5070066 0x5c07d8021057a) (w 0x3ee59680168043 0x5c66e8d0b0e09 0x211c6c787ca821f 0x8de18583130646)) (q (w 0x3ec13bc5690f11 0x9f628380331032 0xcc28382370711 0x9f611b827c859f) (w 0x1e2412285ed0691 0x141c0198819021e 0x9f43e584ef046e 0x55a17fc0211112))) (q (q (w 0x22f41f985890cf6 0x4ac1a4c4ef0e06 0x9143c48b31108e 0x1f2c17f887b059e) (w 0x21643fc823704fa 0x22240198819112e 0x8de00b80210a0e 0x2cc43e5842f108d)) (q (w 0x22ac32380fb0cd2 0x5c01982450f12 0xcc1c4881910f6 0x43c13b427d8a0e) (w 0x141c019881904fa 0xe143038d5484ef 0x6fc543427d83c2 0x21aa167c6410b42)))) (q (q (q (w 0x1d1423e88311d02 0x136c23982cf1162 0xc2c44c8b390ed2 0x9dc55782bd048a) (w 0x2224283810f0f12 0x22cc40c80330042 0x22240878e4b046e 0x2cc44bd410f8042)) (q (w 0x5e13b801701f6 0x22247258dc3044d 0x1b8c00b887b0042 0xcc08788190e06) (w 0xb2415440179156 0x3ee169885c8043 0x2912087c2dd0569 0x12fc1ef42278066))) (q (q (w 0x9de0c389ce846f 0xb3e1698485182d 0xbfe01986030b11 0x1aa1c2c4f709ad) (w 0x10342e4406b890a 0x1cd432a86cd04ae 0x77c2cf83b30e66 0xdfc025801b0432)) (q (w 0x1a64674823d1452 0x26c438588d10c8e 0x152c34983bb0d96 0x8f615e8e808097) (w 0x18c212bc9211591 0x95458d83130872 0x266430483170b8a 0x1d9c46987510eb6))))) (q (q (q (q (w 0x1ebc32485d91246 0x1e4400b854b04ae 0x1e9c1da87a50f36 0x7f400943898f5a) (w 0xc5c163831304fe 0x1b0430481e10c92 0x28441c485bb0f46 0x19a423984970f4a)) (q (w 0x248c3ad87510c8e 0x1eb43d487990c92 0x7bc5c543178932 0xc5c2eb83bf9a5e) (w 0x1e641c485510f5e 0x125c3d28a110f52 0x2e2a18bc4730932 0x1e9424b83171242))) (q (q (w 0x29dc2328a06862f 0xcc36083c1057a 0x248412b89c90bae 0x1544508849708e6) (w 0x1e9424884990f5a 0x346c18f4389862e 0x171412789fc863f 0xaf418f80170a96)) (q (w 0x1e9c3b386c11332 0x1eb43d786490f52 0xc7c1e086c0863f 0x11cc3d687af0c92) (w 0xc5e24c8389062e 0x175c2ec83bf002d 0x15441c487af062e 0xc5e3d284990f5a)))) (q (q (q (w 0x2cba18fc2450edd 0xc5c2a04389921e 0xe2618b87a50712 0x1bf21dfc4cf18dd) (w 0x35c450d43c38066 0xcc36c43f383de 0xc4c5c0885c881b 0x124e2ca86bc885f)) (q (w 0x4ac283ca6715a1 0x150c26d850d0f1e 0x15a65de87a90f3e 0x11ec29983a107bd) (w 0x1b8c1b685af08c6 0x131a1efc7030dea 0xf8a2c8c52f08b6 0x1314542808306de))) (q (q (w 0x11ec29984750a5e 0x137426f87e086df 0x118c05585908b33 0x2ae1b689a306de) (w 0x116c61e808307bd 0x1bd437f80ab0a66 0x14d2055c7030dc6 0x7141d04237846e)) (q (w 0x1a141ed83e5074a 0xfb41f485310fc2 0x1bfc38688d1046e 0x101c20780550e16) (w 0x15437181c586da 0x1e8c3cd87910f2a 0x1e4a11bc7a10ca6 0xe8651c8d9b18e6))))))) (q (q (q (q (q (q (w 0x2a9c11b85318f3a 0x2ac298423781ee 0x1e8c3c882370f2a 0x3dc3d08aa70ca6) (w 0x5a60b48b5a846f 0x2912298cc291c1d 0x7ec0978b4f067e 0x8dc3d345338102)) (q (w 0x39b467b8264846f 0x1bfc1b7845e84cb 0x1c0c05486e30dea 0x1e7406b80870f26) (w 0x1e441d0817502ee 0x14d22c8c7950f46 0x19542cc84c507b2 0x117c17e801d06ce))) (q (q (w 0x1b8c37a86ff06de 0x248c38185330e0e 0x16421b7c6530c8e 0x1e72299cd9b0ca6) (w 0x14bc1d081790d6a 0x194c38186bf0dea 0x4dc09a8793010e 0x2a9c11b8533024e)) (q (w 0x1afa11bc0f70f42 0xdbe329836f025a 0x14ce12082430b39 0x14c414d87730f25) (w 0x4ec0ba80f704ca 0xe8411b879f154e 0x5a132c0f7154e 0x121443e4531980e)))) (q (q (q (w 0x1184231840f0f3e 0x1e8406f8d0e8a6b 0x19b45fd8b8a8b23 0x13dc47f866c8b3b) (w 0x19b44908e908b3f 0x8c02045b59302 0x11a4090838d0083 0x11a62b18df2871b)) (q (w 0x5a2dec4f709a9 0x2adc2e945ed91d6 0x2f6c71e45d3905e 0x17562ea80168bf7) (w 0xbc22fbc5bb0bed 0x35bc50d4607934e 0x3804023462d83de 0x19260f78a5e8c8f))) (q (q (w 0x5a329cce5002d 0x2a6400b45cf8b9e 0x16be01985ae8cfb 0x1634540862911a5) (w 0xcc1d2870b0e5a 0x18a647780168b1b 0x9921c3c387002d 0x133c1f1468381be)) (q (w 0x176446943e38066 0x287a267c033081e 0x1fc28b468b8066 0x1cf44e985388d3f) (w 0x5a356c033091e 0x9ac00b4425884a 0x17362e6801684d7 0x17e22e8c5d1002d))))) (q (q (q (q (w 0x238c00b45f98b76 0xd2e019834a8d6b 0x9e21a2c0330689 0x16ec21942798b76) (w 0xdde01983768867 0x5a22ec03308b9 0x17bc00b45e98bd2 0x1836019860c8bdf)) (q (w 0x182a304c0330c11 0x107c00b460b8066 0x108e2118016883f 0x5a218c5bb0861) (w 0xcc31945cb8b96 0x18be019862e8c67 0x18c2264c0330991 0x9bc00b46318066))) (q (q (w 0x17ae2f5801684df 0xd1a139c273002d 0x27fc00b43478066 0x1b2e2dd89ea8d73) (w 0x28f2366c5bb13b9 0xcc29c46d98b76 0x1bf653680168a73 0x1a6a381cb01002d)) (q (w 0x291c00b469b8066 0x1c7e58780168e0b 0x1f4a39ac5bb170d 0x2e4400b473f8b76) (w 0x1b0601986c08ee7 0x1d9a2bcc0330af1 0xcc38547678066 0x1e264b280168e17)))) (q (q (q (w 0xc23c7cb09002d 0x22dc00b40318066 0x1e6e2dd8b948f2b 0x2a5a3d5c8c1002d) (w 0x16ec5cb47cb8b76 0x15962b280168fa7 0xdca3f6c7ff002d 0x16ec56443738066)) (q (w 0x1ffe0198bcc8ff3 0x266a409cc0d002d 0x302400b48198b76 0x211e2dd8b829063) (w 0x1da242ccc3b002d 0x2f8c00b47698066 0x21ee2dd8c2090d7 0x3152444cc69002d))) (q (q (w 0xcc46748978b76 0x229601988d29133 0x5a455c959002d 0x34bc00b48b19a62) (w 0x22de0198b389167 0x2e92460c5bb1a49 0x2a8c00b48cf8b76 0x2376646801691a7)) (q (w 0x5a471c5bb19e1 0xcc50e445788ae 0x23be2dd8d3691d7 0x5a47fcd53002d) (w 0x351400b490b97fe 0x1abe01986ae9247 0x5a496cd71002d 0x347c00b49499ada)))))) (q (q (q (q (q (w 0x25966b7801692b3 0x1c524bdc0331359 0x36dc00b47158066 0x2436486801692fb) (w 0x5a4c2caf1002d 0xcc4fa49939b42 0x26b60198a289337 0x265a4d8c0331bd5)) (q (w 0xcc49949978066 0x270e0198ae49267 0x14824dbc033136d 0xcc6bf45218066) (w 0x272e2dd8ba29393 0x9ea4e7c03314f5 0x2d1c00b427b8b76 0x6f62dd81bc93a7))) (q (q (w 0x5a4eec0331541 0xcc4ce45818b02 0x19962dd8664933b 0x21424f0ced9002d) (w 0x16ec4a948518b76 0xd0e2dd834292a7 0x3d2488c0331221 0x16ec30240f58066)) (q (w 0x193e32780168c0b 0x28c2062c0c5002d 0x7bc00b49e78066 0x1a56019869483df) (w 0x5a493c033124d 0x17c00b49eb967a 0x1946328801680bf 0x5a35fc0330d7d)))) (q (q (q (w 0xcc21f4807900e 0x1d8c00b443f802e 0x106e2dd841a8ec7 0x2e322d9c5bb0b65) (w 0x16ec10249f58066 0x27fe2dd8afe840b 0x5a29ec5bb0a79 0x16ec55c4a079c6a)) (q (w 0x75e01981d6943b 0xe2a50fc033169d 0x356400b438b8066 0x205e40b80169453) (w 0x5a4b5c96b002d 0xcc2164395872a 0x28c62dd8bee885b 0x28da395c0330e55))) (q (q (w 0xcc6e94a378066 0x1a4e01986929477 0x5a193c033064d 0xcc1e4407580ea) (w 0x1fde01987f68793 0x202a427c033109d 0xcc4b4480b8066 0x18962dd862492d3)) (q (w 0x5a49bc033126d 0x16ec38445258a4a 0x275e2dd89d68e13 0x12aa4b1c03312c5) (w 0x16c400b44ab8066 0x25364a680168b63 0x5a156c5bb0559 0xb400b42018402))))) (q (q (q (q (w 0x1a962dd86a4805b 0x5a4f2c5bb13c9 0xcc49c422b8456 0x169e01985a69273) (w 0x5a2f8c5f1002d 0xcc09444198832 0x162601985888253 0x1cf251ec03317d5)) (q (w 0x140400b473d8066 0x27ee01989fa8a03 0x28b2214c429002d 0x32400b4a2d8066) (w 0xcc50b40c98066 0x1a8e01986a2942f 0x34a522ca73002d 0x102c00b40d38066))) (q (q (w 0x246601989188817 0x5a0b5c03302d5 0xcc56748c39186 0x178e01985e2948f) (w 0x162a1b8c03306e1 0xcc11c458b8066 0x16ec36e42398b76 0x1136019844c8dbb)) (q (w 0x5a3f1c7e3002d 0x29c400b45198a32 0x29860198ad694bf 0x29fa533cae3002d) (w 0x2ac400b4a6d8066 0x62e019818a94e3 0x5a1a4c0330691 0x30c00b4a73963e)))) (q (q (q (w 0x29de73980168187 0x2aea13bc03304ed 0xcc0254a7b8066 0x95e2dd82568097) (w 0x10ba1dfc033077d 0xfcc00b442f8066 0xf7e01983de87e7 0x712055c0330155)) (q (w 0x16ec2c840338066 0x16463168016838b 0x36d200bc649002d 0x1c7435d45bb935e) (w 0xaac33187668c5b 0x1b7e1d286de8c93 0x141a4d7cead1115 0x1094630450789ca))) (q (q (w 0x2a06162858894ff 0xbd254bcc790fad 0x4ac272831912f6 0x25ee1f888b685eb) (w 0x1a26385854b0d11 0x20ba54cc6990b0d 0x15441004327864e 0x1f2444c87c68403)) (q (w 0x211444c88429543 0x222c6d787cc9547 0x210c714881e954f 0x136c29c4aaf908a) (w 0x8de0c682369563 0x3a1a55cca390fd1 0x31ac29c4abb9472 0x1d2421d4ac9907a)))))))) (q (q (q (q (q (q (w 0x2b5e12d8a3c959f 0x1b022f3ccbf0bcd 0x14e2571c5d10bae 0xf0429d4ae58302) (w 0x12c2578c833106a 0x4ac4fa4aff8a12 0x1e5c57288269603 0x20d2572c4a10932)) (q (w 0x136c5724b09917a 0x2ac2572c7b708e6 0x2fec4138b0b88e6 0x2fec41381871056) (w 0x60445e4b0f9056 0x20d4191875c963f 0x136c5728833161e 0x126c4134ae58f6e))) (q (q (w 0x11cc29d88bd0782 0x2d02587c8330f6e 0x1ed45d0867704f2 0x294c26546779056) (w 0x168431d86110ed2 0x209c23986770616 0x19de41587b50932 0x19dc41284e30a71)) (q (w 0x209c0c08ae508e6 0x1edc25087970932 0x1e5c41381811612 0x1edc23984a10932) (w 0x5f453c87768cef 0x2c3c12b883482fb 0xe240be84970cee 0x2b944158a110936)))) (q (q (q (w 0xf0460b417d8f6e 0x20cc239882b1192 0x61c58788350ff2 0x2b9433b817d104e) (w 0x2144412417d8f6e 0xeca12bc81f0252 0x34c34482cb0482 0x1f54416858914ea)) (q (w 0x20bc1da881f0622 0x1e5c0098b63030e 0x20d43db82570942 0x19de009817d16c6) (w 0x19dc413849904ad 0x20d40be87b716c6 0x61c2c442578026 0x1ed446488270782))) (q (q (w 0x1edc188882b1422 0x22f20bec17d103e 0x1edc2398677830e 0x2c3a572c17d04ae) (w 0x126424d838902fe 0x5f412b8ae5104e 0xd5c720417d8f6e 0x2a1c221879a84af)) (q (w 0x136c295817d0962 0x2b963db84e3104a 0x1c644168ab70125 0x5f402388290ece) (w 0xfb436887230bfe 0x13a427688211052 0x1edc239837715ca 0x24c38e87068127))))) (q (q (q (q (w 0x313c68587d68127 0x6143cb877719ba 0x20940498181030b 0x14e2049c7b709c6) (w 0x11cc0498181830e 0x1bbc3bb40938f6e 0x5fc0c1879709d3 0x16cc54944ed9056)) (q (w 0x24c413882b095a 0x249c122801295cb 0x2292493c71d0d76 0x14245628ab70bae) (w 0x103c4158927142a 0x1edc049882709da 0x5f4023882515ca 0x249e26d8db289db))) (q (q (w 0x21c5ef4ae59602 0x2b9440f817902ea 0x2ba406b84ed0eee 0x11c23980550dea) (w 0x5f40498827104a 0x110c3e544ed8f6e 0x20ac2cf44d189a2 0x13b6049882709da)) (q (w 0x285427a83ab09a1 0x1bd457488251056 0x5f4023847300aa 0x2c7c0c288bc8757) (w 0x2ba441283ab104e 0x15437a87b708e6 0x5f402384ed106a 0x11cc33b8826830b)))) (q (q (q (w 0x4a1d5c8350f6e 0x5d447b8127132a 0x161c33484f51056 0x19de58e89f489eb) (w 0x285427a882509ca 0x20ac0c280d70756 0x11c27688350f6e 0x136c581417d82fa)) (q (w 0xf0425283230eea 0x1c743ad87b71056 0x20d40be88330a76 0x24c413847309da) (w 0x5f641586130127 0x6161b183cf016d 0x113c614863517cd 0x5d40c2835d0922))) (q (q (w 0x13e452a854302ee 0x26403c41858276 0x59c0b9822900a2 0x2d84615405182ca) (w 0x35c06d8051024e 0x1bfc17e845f003a 0x11c02a840f0dea 0xd7421a8491089e)) (q (w 0x1e5c23987d51052 0x20ac0be8185104a 0x1d9a028c0930a86 0x36e57480798de2) (w 0x14641580511605 0x22fc2868cab15e1 0x11cc415817d00a2 0x2cd451240518126)))))) (q (q (q (q (q (w 0xbfc30186d3061e 0x164a0b2c5db0bba 0x4c2b58b6307b2 0x20b44178ab70ae6) (w 0x1cb43b387190b72 0x209c3b483e70e16 0x1eda0bec47300a2 0x634413850d02fe)) (q (w 0x13a441342298f2e 0xbfe41581870306 0x63c41343ab8452 0xf3e1d587b70a1a) (w 0x383c10880cd0fad 0x10d66cd8cbe87b3 0xf664158ac307b2 0x3814076815d0421))) (q (q (w 0x5764158ac307b2 0x586702808702c1 0x5cc04f8065197d 0xf64042862687b3) (w 0x57445f816102b2 0x1ddc4158ac3007a 0x8a41d587b7079e 0x56431b87d682bb)) (q (w 0x5dc04c8085010e 0x58666e81588133 0x7a431040998132 0x32fc4f8811b0c7e) (w 0x1940ac815b02be 0x264052809f07b2 0x21404385e68133 0x37ec25c40998132)))) (q (q (q (w 0xd401d8159027e 0x1eda04cc15d0132 0x209a04cc09905fe 0x1e5c0ae818d1b66) (w 0x184c3cb40998132 0x20ac0c78189104e 0x1eda09fc0990eee 0x2643bb813f0306)) (q (w 0x1edc21f881e8133 0x8fc1a2413f906a 0x2b8438e8b6d0d76 0x22fc08a81170232) (w 0x46615e882b1b6a 0x8fc0adc62d0689 0x26441a8323057a 0x14c51f415d8f6e))) (q (q (w 0x380c65f8085013a 0x16ec08c8c8b1b6a 0xc8c0bf87971056 0x60c3bb8099106a) (w 0x5743db8187104e 0x26c0888178813b 0x4642a2809d0076 0x5fc3cb88350646)) (q (w 0x209c0c187770132 0x1d1a04dc7b7030e 0x2c5a04ec35d08a6 0x1ddc0c388270802) (w 0x4fa088c7b70306 0x144089817517be 0x209401a81111916 0x1ddc0c388270b76))))) (q (q (q (q (w 0x5fc3cb882b0306 0x46a088c0990f6e 0x21c65f87d70172 0x1ddc0bf8797010a) (w 0x44404d87b70306 0x22fc0928c968173 0x464570809e8233 0x36d404d81110172)) (q (w 0x60c41387970eee 0x20ac3db818702fe 0x2e665f811a8137 0x44604d816102ed) (w 0x46604280870fad 0x4fe0888125819a 0x49408880850171 0xcda05cc09b0222))) (q (q (w 0x5cc0b18635052a 0x45c08a8b07026a 0x49408c8178824b 0x45404d80991056) (w 0x33743eb41258172 0x59c14780ca82bb 0x110c0ae813512de 0x2c1c08b80990896)) (q (w 0x2682065c09b022a 0xd1411f80cb134a 0x1c744ce86bb0ae6 0x20cc583881f0626) (w 0x1c4032806f151e 0x26441a882b024a 0x45423982bd0136 0x10d404d40b98172)))) (q (q (q (w 0x32c09f811c8197 0x1a1a05cc09b0172 0xd404d811902b2 0x209a01ac1110172) (w 0x26c415818f0c26 0x2b1a01ac0350eee 0x26c2008a551056 0x207c1858d8e8173)) (q (w 0x26441a874f068a 0x2dc431940cb8136 0xf04065823f067e 0x1d6c01a8099106a) (w 0xe64254871d0d76 0x2e426d8bc9117e 0x1dda04cc09b1056 0x1e5c04c80b98312))) (q (q (w 0x367405c4099806a 0xd43cb809b1056 0x10142e640998132 0x2640c688268137) (w 0x335201ac0350f2e 0x2e3c25d40998276 0x35c06e8a8507ca 0xdb42d784070822)) (q (w 0x1e5c3ea882913da 0x15437f86f50dc6 0x20940238cb5105a 0x136c744837909f2) (w 0x19fc48d84010a86 0x5cc82b1b3e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,626466574443091730571835089033),(7,657604719695413264),(9,46),(10,24846642993039092099235815724867576661325478240270),(11,9335174027361251942514),(16,11437526291493953937430),(21,68915671629080378624761991),(22,896319142465953906),(24,940939013525403965817992208413),(25,3724364661107103057658101213277285151936888865),(26,12214255649),(28,37783211944481459865616416),(31,1121499123834839191),(32,900829338156531849),(34,100614307520609),(35,14362787926),(36,3367548648892260790728930442054176270729756678),(37,1382802750310584181911351040286974821047517218),(40,1013429225384730678),(42,428),(47,846779546564911218),(48,14832820437),(53,544983388365463574),(58,12550840434),(59,774704908217745549),(60,343),(73,977381185167450166),(74,30789479956497),(76,125359426855069),(77,134155586125907),(78,8412710710239542059158),(83,76170001111835024124420143),(85,2089335806503787963665918078500897),(89,282280555386464868729455443995),(91,8117522241875204046988),(92,1013409982253768758),(93,116560246309013),(95,1139534413333717165),(97,8338910223695779127410),(98,124255217016946),(100,8338441782257879834653),(105,25841274978329),(109,517963990832963606),(115,14362820694),(121,1139547053219913757),(122,1116993323237687393),(123,123155504037921),(125,11806479223651947511833),(126,14429905043),(130,972895730502393991),(135,1121496924475826326),(148,50031738830877),(152,123155772473377),(158,139104932888801),(167,14698373267),(171,25942769225122153660669548427196984680334556897306),(172,819741454247182390),(173,4026990640),(178,164716107881909672765056276547289361956896),(180,66498742205441671552966795),(181,4464548958985185861649),(183,14362001441),(184,84672462856327),(190,584373289631422130701990281248),(192,53332488683549),(194,68917073739274659877331096),(197,53332219731985),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194621209362531),(222,6973707030560253460595),(223,9187505488183814619320),(226,56829040619362911808916063675453464631),(227,76473745614130626738913456),(228,12765664871794137030682),(229,411078048925822023393198867443441444667426),(231,11275657350),(232,12215181455),(233,1026944424864284817),(235,130872972157180921396854798),(236,846853145309220565352855535686),(237,139103322177693),(243,986406528176316550),(246,123709488234649),(247,121510666362994),(256,1121516166265086066),(258,986405977682436211),(259,11544125578),(260,12483649674),(264,7969898747490334834833),(265,284756435538809090376894529542),(267,1013428126947156118),(269,11544125594),(272,1117015862554853409),(275,32989308600346),(277,1139547609687761010),(278,9335151500564001693844),(283,1008889885925007393),(284,981848498159411250),(286,14429904953),(291,1441218403963764753),(294,101716705247376),(299,1117015867454496920),(304,113648177610738079072419930),(305,282280554095039643588122443794),(306,123155503128600),(307,15828288263189386944534),(308,972877035583225992),(309,102816485367922),(311,102816619585650),(312,995415378913583304),(313,102816350888050),(314,36574286124867380446691360),(315,53332421509149),(316,819754100241612915),(317,6863017558368784285811),(318,31737992514565309171515449),(319,52174511276858908223245567086349860904),(323,563003285641297949),(324,1819518574713471015),(331,1139534415615557660),(333,14698127495),(334,104580126996799920915529754),(337,183624683593798),(342,1103501769634365555),(343,1139547610023633080),(347,13355960682153648021546),(352,85772108693537),(359,9335043359741346840601),(362,6752323568832181616776),(364,100616656593031),(367,1121499123901980838),(374,1139547609620979900),(378,940939013525403961419945697309),(380,702640715096104976),(381,1116971880478548015),(382,1540279456911474758),(385,123314123386405015691821122),(395,1013429227599626264),(399,684626311486234648),(402,2515266397298923014271456770277404),(403,819714511916679210),(404,9335151504415446753448),(417,8043748772530420236403),(418,175925887434800),(419,175925887434784),(420,20771215915279992792381778674554478618),(421,175925618933792),(426,14794739153262386675778),(436,9335079424828693086347),(437,76473745672684019098738888),(439,1115169304772864347427426793576690072384978977),(440,2332742054721878788405403396096014),(441,517970588104065111),(443,1585320401054597152),(450,1139534415481356442),(451,118207567519858),(452,123709487775768),(453,11142671190110039826446),(454,4381532852081048213366829793575056),(455,15637995654),(457,12765664863547799822362),(458,1139547610023698546),(459,1360113478899417105),(462,128103306305670),(464,968360241749172248),(467,1139513522210095274),(468,1116992773615460380),(470,13318999609771288756258),(471,120960977617035),(473,37480722140563735033741346),(475,76473745506026091659526317),(479,58829979648070),(480,136351656902713),(481,463901001410535441),(482,12618090917005437362198),(483,96722330548270654896406560),(484,481941791085092944),(486,9150404799263056519191),(491,4612208486565456117789),(493,7890714018136336801451453955981327),(495,2089335806503787954629580826001414),(496,183623811153934),(497,5369282574),(498,183623408467982),(505,8412728729038178885746),(507,9187491977385200500881),(509,837755302798901281),(510,123709555286161),(513,1139536065151565969),(517,626472923923384140555722621042),(518,1116992773347049504),(522,959382729375531144),(523,916177787583101432530488442964),(524,626472923923406661850783613042),(525,837770147146031219),(526,76472970819353233967440076),(527,118211795902578),(529,120410819158130),(530,120410953375858),(532,1017931725836279922),(533,842258351462817825),(534,30789479899153),(535,940931153109909574209830871072),(536,963886882650996851),(537,981901281160478835),(538,707149264271319094),(539,1116994974383554617),(541,921139219441970303187357696050),(542,544988887400505424),(550,123314123386406113793802265),(555,1139534962686836850),(558,1585320401323098144),(559,1540279456911474710),(560,1540279456911376406),(561,1540278906820018198),(563,1932092074401251350),(564,134702188298408),(585,13356510121307381653551),(595,1504322136671125518),(597,63779392602162),(600,1117015867454570701),(601,1121520016770629777),(602,1117015867454570648),(604,819754099772031030),(605,1558296054712582170),(608,8707908154459804803119),(609,657601420891742283),(610,1558296054712647754),(611,1558296054712647706),(612,1585320401323032608),(613,4026925088),(615,4612231017210795745367),(616,8117553800061971415155),(617,8117553796209653702795),(632,2515266406971510306941989988876316),(638,563003285842821152),(640,1139547609419292786),(643,563008783400542234),(651,819734300173066256),(652,986407080079573106),(654,76170591763467142023053466),(655,563013731606028348),(656,871585959133831136440144814112),(657,1585333595798052896),(658,842273745968218226),(659,11437526324480443850790),(660,5387097863744825597977),(664,1017933926738837618),(665,32947139636544433706885154),(666,846825948315481241548315213846),(667,68722698223645),(668,53332488683552),(669,563016481593032760),(670,76472860111864444965453939),(678,9187505493132288123080),(679,5756041752418271895585),(680,227),(690,76473745596115128382193778),(691,11142950415492403101743),(692,9335065925572601798680),(700,113652309244507546731610184),(701,1621361843598065704),(704,5132066192176010650078611258933362),(705,136355079848104),(706,136904500322523),(707,432),(708,4026990624),(709,3948067150367910387726),(710,4612203991214985011282),(711,32438814507037),(712,8597209682773582471282),(715,1540347077950373975),(716,117269494288334069109948482),(717,1139513522008572042),(718,139103523578071),(719,139103523578075),(722,127557107556497),(723,8043483056850581782560),(724,32438814482449),(727,56630755123222),(728,842273745229897842),(729,1139547060267753587),(730,139103523578009),(731,32438747373585),(734,1139534415481421978),(736,109412029908191688335450154),(741,134704335839346),(743,134155586650226),(744,134154512908402),(745,13356424594147758227498),(746,124258908258418),(751,9298276025712023183453),(753,1008859099263885338),(754,110025605586145804856688682),(756,139104933027954),(757,136905641074802),(758,9298276030114432434290),(759,139104664330354),(760,1139531664151781490),(762,12987070831177367224352),(763,9335169523759611019379),(764,1117027411990839411),(765,896334481541386894354491916330),(766,1135043461982617780),(770,66195625441946407068024947),(771,427411269541433626037819477481425268195334),(772,1693419988130267224),(773,1693419988130267192),(774,1693419988130136120),(775,13872496536165609562167),(777,125359426347161),(779,118210050629785),(784,1103501218134016168),(786,9298280537012527595635),(788,842266599142613106),(790,321),(791,1711436585663037500),(792,1711436585662906428),(795,8117274542246364078220),(802,1121521666642124957),(803,108206756881685172523032623),(804,30239925518358),(805,1026944424797200588),(806,68726725247035),(807,968376736503914610),(808,127243907139973097386860582),(809,9298276030114096889970),(810,14351864145614343323654),(811,111829881547431942942285874),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,8080637777418975797363),(819,1121530462131118290),(820,3547451),(821,34712057819312087065533747433496526225899220492322),(822,139103523578072),(824,3514641),(825,3186967),(826,3186971),(827,675603172198932567),(828,3318043),(829,3514653),(830,75264635300050911911919730),(831,1026944424528289937),(832,14794739135668052885538),(833,8264825939997686505495),(834,3187043),(836,517973337956999210),(837,83016886444082),(838,136904835391622),(839,37783211944481457986469920),(840,9187505493131885412552),(841,58830449360938),(842,463901001343385614),(843,76170370064724297943310383),(844,3547439),(845,30790016974870),(846,963869287847886934),(847,819734300173066255),(848,3383607),(849,11878727712),(850,9334894774494520754291),(851,116010826260627),(853,3547447),(854,76471494611385895008600089),(855,32989308665882),(856,32340979549718945017839630),(857,1139547610225057937),(858,842271545871089778),(859,13208332681419566800943),(860,986406529451376754),(862,13355929156955450859567),(863,50583642456090),(864,66528238829624),(865,8264843959346414444571),(866,3547457),(867,13624361099),(868,138548934918205),(869,1103499570611110003),(870,1117027412326383731),(871,1360223439391162488),(872,14942313105852063088706),(874,118761685926041),(875,80273610948709),(876,9298280537014675341427),(877,194069171617862),(878,1666451723256750181),(879,1134992874246201419),(880,3481935),(881,3514703),(882,3187027),(884,80273610948710),(885,76473745632148873740386504),(886,3383639),(887,1139536065151049873),(888,3449175),(889,11806479223651947700256),(890,3514711),(892,3383643),(893,968376734692081697),(894,1017933926604423282),(895,3514715),(896,416),(897,9298276030116244635762),(898,842273746773524594),(900,6899902032168378056819),(901,424),(902,3514721),(903,702641815480746012),(904,2312442300355490579888528234397719),(905,1116972981198831736),(906,481918149437308975),(907,2312442301262406305528384630046738),(908,3449191),(909,9335151500564874297500),(910,413),(911,1139540463198052466),(912,80273610948714),(915,1139513522344116371),(916,3416427),(917,517946396431958042),(918,3481963),(919,31738066224962816346259490),(920,7302553858654304744000000899833896),(922,9335169523761758765171),(925,136355885326525),(926,544999332492271641),(927,8043753311868605218931),(928,139103322112157),(929,139100771664029),(930,66524144861216),(931,68916926097749931902288020),(933,9335034388826177151001),(935,1441220604195176496),(937,139100771729565),(938,1139536065151574225),(939,563003285842886688),(940,12322906983029065572432),(942,563016481593065532),(943,1228939),(944,1396146123604959254),(945,842257801975742578),(946,1121523865061097589),(947,420),(948,53332220182560),(949,1062977069368320145),(950,9187505493131952578760),(953,1139534964968824946),(954,14020088512500852293692),(964,124259646742642),(967,1139540462795399282),(969,684627416971264024),(970,986407080079966322),(973,8117553798412569772147),(981,76473745596115128784969842),(985,1008927827197239452),(986,1121521666105204940),(1000,1121520016703012999),(1001,981902930294153331),(1003,819735405792378934),(1005,837749804301860922),(1006,702645112874147868),(1008,14315123807345938333762),(1009,1139547609688113266),(1010,981864992377716826),(1012,1008886590141939808),(1014,9003029041347177382002),(1015,7822338331537795268742),(1017,123153020641376),(1019,12987052816778924843040),(1020,1139547059932209267),(1021,68916704736806203980669064),(1023,1441184319908610073),(1025,1135006073687965820),(1027,118761685409906),(1029,963849491000246288),(1030,1121499123834757255),(1031,14429937811),(1032,12282183815),(1033,68312389450507019835555954),(1034,1013429227600052344),(1035,1139547610090717298),(1036,6863013036624933077107),(1038,12282175630),(1041,5608458770086332391440),(1048,1017933926738862194),(1052,8265105217604838694970),(1059,6863013045421294633075),(1063,66194370657973198062354454),(1064,1139547059865100403),(1067,118209782194321),(1068,9335174021861613166706),(1070,1441220604195176480),(1073,111833681743350910123655184),(1074,111831394220984981646622748),(1077,1121520564580032626),(1085,6863013036624933150835),(1092,75263971167721363864731762),(1099,121510196109427),(1100,517972787932479526),(1106,63779392733266),(1109,1139547610090455154),(1112,986407080079450226),(1113,1099002568590942322),(1115,53332488618016),(1116,113643639274792352479641625),(1117,1499283),(1118,563003285641101341),(1119,125359158403281),(1120,1135043460908097651),(1121,614085060385566118166249226354),(1122,3449209),(1123,4464634531777025081376),(1124,1026940026482163865),(1125,68723436568618),(1126,1135044009792184435),(1127,1139547057784463475),(1128,3481959),(1129,1099002566443196530),(1130,67707889381449695750479919),(1131,139102986346675),(1132,11142297321521979711530),(1133,53330005327897),(1134,1139547610761625714),(1135,8412683683694915035271),(1136,11142315338119512449038),(1137,74053569468954403721560179),(1138,118209782169742),(1139,1396182408629731366),(1140,101167351930931),(1141,13872496542762007986201),(1142,118211527385238),(1143,76473708626048742719709299),(1144,175925887369248),(1145,1612345298226266150),(1146,1121521666642116753),(1148,136903627448473),(1149,777502513860601809037712285722),(1150,123709018415257),(1151,1139547610493157490),(1152,14429659278),(1153,12323244746403310125070),(1154,981863889644036125),(1155,11806461172968749006865),(1156,963850593868234838),(1157,8338874179505261527154),(1158,1139534962821079154),(1159,15101264073),(1160,29319845736440270149992480),(1161,3416379),(1162,1139536614437609586),(1163,7674696811761380819089),(1164,481918149437284378),(1165,1121521666641600657),(1166,1134987379708313724),(1167,11437526317883374059567),(1168,1139536065151606984),(1169,986406527370879090),(1170,3481903),(1171,15100682333),(1172,118207634554904),(1173,136901546647641),(1174,986406529921523826),(1175,16980418780),(1176,14698381499),(1177,463901001410535438),(1178,1540287703248683030),(1179,76170222544830296958304288),(1180,119861129379854),(1181,1139536064883155144),(1182,9150593984536427307062),(1183,3416445),(1184,1117015865104793657),(1185,16980418748),(1186,12550611091),(1187,1932092624492707862),(1188,8412701704137785655410),(1189,7870322672225898957079418149060642),(1190,15369388146),(1191,1008885487811043375),(1192,120409073827982),(1193,981902925864427635),(1194,824241204979908742),(1195,102814740168794),(1196,134152969150578),(1197,14698602643),(1198,2892111),(1199,8302030243598127038518),(1200,3416411),(1201,9297861653862831292448),(1202,1049459124130619506),(1203,1139547610023657656),(1204,871585958027008451779867836448),(1205,1139547610493419634),(1206,1008908581313396769),(1208,981847947531182163),(1209,1116994972370288697),(1210,138550948626493),(1211,563013732344275036),(1212,102265051201597),(1213,53332488224785),(1214,1139547609687883890),(1215,138548934950973),(1216,15101141145),(1217,68010047157495888950247560),(1218,1121520564311597170),(1219,100617193595030),(1220,544988887132012576),(1221,9334975834338937225364),(1222,16711983288),(1223,9298275974030614200352),(1224,1135030266030686301),(1225,8338910223695174844530),(1227,1441182670238515217),(1228,3449203),(1229,517972787932512298),(1230,66527433523256),(1231,120960977182803),(1233,1540287703315832914),(1234,125358554357905),(1235,2028404386284037923462673126735878),(1236,29922832695026112912244742),(1237,2170465435547780508135207559380998),(1238,26391433527334),(1239,9150593986731289845789),(1240,206716307021912),(1241,11142315338119445266446),(1242,136346555850807),(1243,270241818984316945),(1244,136904567431383),(1245,1008926723457204320),(1246,136904567079064),(1247,136349642858551),(1248,136351925076011),(1249,1441182120080048145),(1250,990912328974655622),(1251,76473561110659443088392348),(1252,4243233078744013266991),(1253,6936818044912748806259),(1254,1139540463197847709),(1255,517946946456313882),(1256,9298001285247925452954),(1257,828762947287335026),(1258,139104597278781),(1259,981904029939548275),(1260,9335079442422691348680),(1261,1794195),(1262,871585959134110364018242494496),(1263,12766281925968196763674),(1264,1017933924591100018),(1265,11585073225236054728730),(1266,8080637785666051260531),(1267,3579082722150455705617),(1268,1116993322700849286),(1269,68312278770055771986509938),(1270,12618392685118304739410),(1271,9298140883638609731611),(1273,1121521666642018508),(1274,517964540790104090),(1275,1135026963334570077),(1276,1121530461929537689),(1277,1010265462141132823407404531744),(1278,118209782366265),(1279,8080637759277235257459),(1280,981868287690743863),(1281,11476779147),(1282,118211594215559),(1283,68916815462319288170643570),(1284,118211594494102),(1285,120410617782426),(1286,111829918476942290041921591),(1287,1261591),(1288,1026944424662982860),(1289,1026944424796971165),(1290,1121521666642092236),(1291,463903200903553035),(1292,12618090917005437370455),(1293,1026944424931451080),(1294,6936818046562150465651),(1295,71946493676244855658828510660783128590),(1296,1121530462734835865),(1297,118761685377159),(1298,3758489632),(1299,1121496924475957398),(1300,76473745587107379573063794),(1301,100617260548230),(1302,56826413126651923451830359),(1303,31133049948863736691679246),(1304,1103481976277581939),(1305,58830046847058),(1306,972895730435285146),(1307,1441184320109936669),(1308,14429593735),(1309,96723215973965194959642656),(1310,481917599077490714),(1311,10335953035),(1312,125908779761722),(1313,981863890114265121),(1314,1139527816330846322),(1315,8264789916148537090080),(1316,15101264077),(1317,123154966855713),(1318,517972787194454103),(1319,68723436552224),(1320,11437373171306787553299),(1321,129757941997617),(1322,15101296841),(1323,1026938926232289433),(1324,1558361475721683018),(1325,981870490875019297),(1326,123155503726625),(1327,968391028141899890),(1328,96722773211589328304013344),(1329,221207),(1330,684577383084515352),(1331,76171477238713925323776114),(1332,62871669594184056575180936),(1333,1630361895557537869),(1334,4612167936026800947247),(1335,1139544861244612796),(1336,76473745587108477003858034),(1337,136903627808882),(1338,53330273763357),(1339,986406525491798130),(1340,123709823754385),(1341,544988887064903712),(1342,12618554794363924963350),(1343,986406526230020210),(1344,32989040082969),(1345,563003285842837578),(1346,247615514018863101733507317766),(1347,120960977617100),(1348,1441220603993653277),(1349,12765709902292852490266),(1350,120409141239986),(1351,1121521666105114777),(1352,118209513709706),(1353,1026944424662892697),(1354,125359426797777),(1355,968354193495605302),(1356,303),(1357,8264798946442770391065),(1358,15089999657227509891106),(1359,12282192019),(1360,702624768486326300),(1361,837732757307605030),(1362,14698127502),(1363,856729468851143229779579912251),(1364,84672462856331),(1365,123155772538913),(1366,136905572950073),(1367,108205723864023092169228335),(1368,121502545149984),(1369,103366643826860),(1370,102262299713594),(1371,100063276458038),(1372,8265109699215844524128),(1373,8265109705263225643104),(1374,139104597278893),(1375,91277847448039477437923375),(1376,136903694672041),(1377,1139536064882999453),(1378,139104597278925),(1380,67707889516590669651984416),(1381,335),(1382,118761685926088),(1383,990463861641951598581708652594),(1384,1558304301117038618),(1385,14161469587),(1386,118761685926023),(1387,4243233054552609906714),(1388,1121530462130856089),(1389,1026944424931426461),(1390,15101296729),(1391,554661820739554943553971159065),(1393,7748434218219788238904),(1395,101167352135848),(1396,12618090910408166268950),(1397,123314123386405014953541657),(1398,824244503850336284),(1399,183631797157902),(1401,930978063257944152151251673116),(1402,1116979029653635192),(1403,14698127510),(1404,1135030266232520905),(1405,86321730314382),(1406,5387097863744825712655),(1407,9335169515515220246733),(1409,125359426863316),(1410,64080595611957619311370374),(1411,12550643862),(1413,121510598287392),(1414,79171683098705),(1416,128107601912018),(1417,136903627784345),(1418,12618090910408166268998),(1419,15101239504),(1420,102816283836554),(1421,2454431560583041301546289728946210),(1422,1228827),(1424,128108205834441),(1425,7896026202252887867535),(1426,104577839258251313914986555),(1427,1008889886260535383),(1433,11544125583),(1435,12322888965331752198158),(1437,12282183827),(1439,125359426855065),(1441,981886983818403975),(1442,1228815),(1444,100615380738099),(1457,837769589873303595),(1466,6369216404555770883881873751531547),(1467,1072111691360831840131811246127),(1468,136904298659993),(1470,114852565094406981922807837),(1474,12619077197077225750535),(1477,125359426863319),(1481,2028466291749552949036883760136210),(1484,152227352245898735853438927594917568786319055415146388936003821640),(1487,1139547610493149365),(1491,76473745668182069678473425),(1494,427413596380028176164827685574127175155752),(1499,972895730300936330),(1500,614089593783652230827212939401),(1501,57128644878783260614418486),(1504,981870487184031777),(1505,1441220608355901472),(1506,14020966716625668972576),(1507,14315123789751940145186),(1508,1026944424931295389),(1509,1639378441399312428),(1511,14905419600110645796898),(1512,75264635291046463315312792),(1514,981904030141407378),(1516,12550643854),(1517,1630361895557619754),(1522,139103321694353),(1524,777502516148421481818412220463),(1526,9335079442422691332250),(1528,12617998490),(1529,1950085030084952078),(1531,819738704729284624),(1532,6899906535768877908119),(1533,9335079445721964552407),(1534,98416425255046),(1537,118211594076303),(1538,118211594076294),(1543,15369437304),(1544,981902926401323098),(1545,981868288160776225),(1547,9335043359741414146080),(1549,11437499272096421175334),(1550,128107534688406),(1551,6369444173129812637842476311650351),(1553,11806479189566281744401),(1554,139102919409821),(1555,100615448510550),(1556,963870386017198219),(1557,12765664862997775466522),(1558,101167352037514),(1560,1008906378531954727),(1561,11585118260682304167978),(1562,936852637952909448),(1563,981847947598389338),(1567,1008892086827352125),(1570,120409141239978),(1573,6641602578040591900730),(1574,120409074057386),(1575,14698094739),(1579,9150648024434629542056),(1580,981863890114265169),(1583,995415378779332754),(1586,1008891537675518010),(1593,14429692051),(1596,968374534997622918),(1598,968374534997680271),(1599,14429905050),(1600,118210855911559),(1603,9334894759099545763974),(1605,9298172442927037055132),(1608,100061397180470),(1609,1135028616763613340),(1610,1135030815786868892),(1611,1026944424327389329),(1613,53332488683545),(1614,1026944424864317652),(1618,990912328639144093),(1621,1121521666642018461),(1622,13355929156955920621615),(1624,9335151509361906786461),(1627,828762946549137542),(1628,1031447472318914647),(1630,1117015867252736089),(1633,1612345848116207654),(1638,972895730435014790),(1639,127558181560496),(1643,1026944424528707788),(1644,8412728729038447386839),(1646,10268844167),(1647,118211594018951),(1649,12322888965331752443921),(1651,120406858768467),(1652,13208386729564038815782),(1655,702640713217220636),(1657,138546787311687),(1658,101167351849095),(1659,12282208403),(1661,100616790794378),(1662,12349530259),(1664,12282183833),(1669,14698029195),(1670,846818694760842776950768074774),(1676,139102986281117),(1680,8412728729038313152669),(1684,8412557571359201657000),(1686,9150404784419448447030),(1692,8412710711340798935190),(1695,1612345298024849446),(1696,11437499272096421175318),(1697,76472970648196653763477643),(1701,810742502202212376),(1703,1139547609419391129),(1707,1008926170479853643),(1711,67707889381477186628796509),(1715,810742502202146832),(1716,98967590600806),(1717,1116992771199459367),(1726,16711983320),(1729,11807051172558286553136),(1731,9150688561780017922200),(1733,122408351372412926619615298),(1735,12617998493),(1736,123315045737123898500644930),(1737,9335079438573729448093),(1738,6863017558368784269427),(1740,59485386955573298366970991795922845730),(1741,10537279627),(1742,1026944424595398801),(1746,1026919683100909713),(1749,15369650290),(1752,136904500322524),(1753,15101296785),(1758,85233218223848497688494090),(1759,117570471139428292293156874),(1762,950361788171845811),(1764,139102986395821),(1766,11585037196439035723823),(1768,1116992772810154000),(1770,12765709907790813421594),(1771,9298140877039728304144),(1773,123314123386407213708361757),(1775,123616354679154344234074141),(1777,136904768684089),(1778,13208891130522139811887),(1784,534854176828936406932898627730),(1792,13208337187767973240879),(1793,995412625906122888),(1797,9150404814659709632569),(1798,810742502202245148),(1799,86321730297995),(1801,13355924648408021164079),(1803,111829881506892948957519927),(1804,245127845548352407913040568330),(1806,1396198901371297830),(1808,122407096840672632358789126),(1811,1026919682966642856),(1812,108203104088588605979025455),(1816,1116994970222714923),(1817,648550785088839696),(1820,101167352037529),(1821,626472923775778648473661251736),(1823,9150422813660022513722),(1827,9298275991627162722397),(1838,968389380955103382),(1839,1135009369000632363),(1842,74961665925842512922214550),(1844,7896044216647773003834),(1845,7895909108658951888924),(1846,12282110087),(1847,118209782104209),(1850,14698340499),(1851,10537320587),(1853,1116971880478531599),(1856,14429913271),(1858,129756332163177),(1860,9150598488137800417432),(1862,8043618171438351753274),(1863,8117553800061904306330),(1869,1558330690402746459),(1870,981870487519322139),(1871,842273747645841542),(1872,963853891262005337),(1876,981886983818363026),(1877,9150593984536695742522),(1886,16980074653),(1889,102814740168732),(1897,1139531116342124698),(1902,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a065c3130b11 0xf9c2a18d211922 0x154371890307ca 0x20ac412882f074a) (w 0x201206ec82b030a 0x2e43bb80dd00fe 0x20ac56d85408173 0x37430980b881bb)) (q (w 0x13e40f740b99056 0x23c44e18dde81bb 0x1ff43e6878b0606 0x1aec23e885b1136) (w 0x14ac098871d0a72 0x163c62288488223 0x88c09887450f9a 0x6c411f82491c4e))) (q (q (w 0x13dc28181b30356 0xfc41228a2e822b 0x1c2a08cc78b1cf6 0x15cc700811d91a2) (w 0x229c08c83ff0b72 0xa7c023888b1036 0xffc2dc41198b46 0x194403f85730efe)) (q (w 0x30c444287670b16 0x15ba092c29f110e 0x10f438c83e71d0a 0x70c26d836d0ece) (w 0x1f1a09fc5a30026 0x49423e813f0302 0x11c08a81190026 0x140c26d85a3053e)))) (q (q (q (w 0x4560d9893b09ee 0x1cec4858e271889 0x22cc29880c10b72 0x109469c8965125a) (w 0xa7c49d8551022a 0x168c0d981ab0362 0x31426a411589fe 0xb1c36041199216)) (q (w 0x9441218e18827f 0x26cc5288a170d6e 0x30c44428715068a 0x11f441c8941110e) (w 0x1b1414f8047027e 0x1c642c386ab0d32 0x36fc4a5415d8ece 0x285c52880f3068e))) (q (q (w 0x229c6b588491366 0x226c3fe87cd115a 0x1a64362829f10b6 0x32720afc5870d56) (w 0x57c09f815d08e6 0x4c10581b3008e 0x154408c8425053e 0x175c1858d190f1e)) (q (w 0x190414f8dc9157a 0x16e208ac5a3022a 0x88c375857d174e 0x8ac2f488dd09fe) (w 0x4562d181b3022a 0x89430f82bd14c1 0x22dc1f385b91c4e 0x15f40d981ab0362))))) (q (q (q (q (w 0x1a8a08cc5870d8a 0x15f42d185b91bc6 0x8fc1e1801282bb 0x4c15e899682bf) (w 0x5744d2877f0c3e 0x24ec2be84fb0232 0x168c0d984db09ee 0x1a8a08cc5870d8a)) (q (w 0x11742dc87a1058a 0x46423988bf151e 0x13dc49d857d09fe 0x1c1c0d985a309b6) (w 0xffc3b541198e3a 0x584098811882c3 0x168c0d9893b0afa 0x2fb208cc50309ee))) (q (q (w 0x273c2e38127080a 0x15f40098aaf04b6 0x175c0d9829f0ae6 0x2af43b389990e32) (w 0x37242d186410616 0x13020b1c1150232 0x60612d88f10e2a 0x1de40f4c2450995)) (q (w 0x2a5409880130302 0x1b140b185b9134a 0xc2c11185f30b0e 0x190468c8dc9157a) (w 0x4542d181b30232 0x61c2cf883c8233 0x58e3dc84370b12 0x1c544e0891f1145)))) (q (q (q (w 0x19a40b1825b05e2 0xa7c00985870d56 0xccc196830b0366 0x45608a8119119e) (w 0x96c42488390d81 0x47c06b81198d36 0x6ac14f81b105ca 0x1d44574826082c7)) (q (w 0x350435486a10dea 0x58c4b68cbd0d06 0x1eca0b1c29f008e 0x4540b141818666) (w 0x1cd20b1c1b30cda 0xd642d188cf0302 0x315a112c1150303 0x32c409883f90492))) (q (q (w 0x6ac0d885f906c6 0x1f32114c5a30366 0x96c25540f381e6 0x1b0408c883908b6) (w 0x8a422a8cb101e6 0x11c2d18163044a 0x4660d9866d053e 0x4c21e88d51079)) (q (w 0x315c1f38abd09b6 0x32c409880f30492 0xa7c02385a30356 0x175c0d9866d022a) (w 0x6cc33681810232 0xccc4674119822a 0x16e411188ce82c7 0x112c57f83630732)))))) (q (q (q (q (q (w 0x2af42d181b3117e 0x4660d881190d9a 0x6060d8832d0bed 0x221208cc5a30232) (w 0x11f43bf815f82be 0xa7c02382210d82 0x8962d1863d0bae 0x18f42f7812506c5)) (q (w 0x49600981b30b46 0x884092847d0d81 0x175c14f8047044a 0x168c32085110c7a) (w 0x1a2a112c1310232 0x8243a98b07049e 0x8a6037822f1b36 0x14543d983f918ad))) (q (q (w 0x9242d1822884c3 0x6ac112824904c2 0x18f42f78641022a 0x16e2112c1190b46) (w 0x1b02114cc571642 0x3cc54a854508e6 0x175c2f782250a1a 0x168c0d986410c7a)) (q (w 0x2a5411442258232 0x168c0d981ab0e3e 0x30d401e8c568453 0xf611181ab122e) (w 0x1744060809d1555 0x17bc31d84451186 0x8a4098803d134a 0xcb4199822305ca)))) (q (q (q (w 0x6c414f8119044a 0x2762d181b30356 0x232408f84490da9 0xfe455589a501e2) (w 0x168c0d98131007a 0x6ac0d882e50666 0xf60d9829f0b3a 0x190208cc2970c85)) (q (w 0x168c467822583de 0x45404e803d0453 0x2763af81a6807b 0x1bc130c2c701e5) (w 0x168c1248209045e 0xf44df89450012 0x262c3a3816680df 0x1bc09880cd026a))) (q (q (w 0xf44df82bd0366 0x136c1f8843c80df 0x374409882211a32 0x250408a8229008e) (w 0x27466e803d053e 0x1be01e89bf00de 0x2140338a03045d 0x3742033c5a30492)) (q (w 0x3a40d38067031e 0x25044df806f01da 0x26fc2da829f007a 0x982037c03d0366) (w 0xf6037803d0666 0x1be3dc81871079 0x1f1c1b780ab0065 0x61c3d887c30f76))))) (q (q (q (q (w 0x379406440339782 0xcc43887c1110a 0x8ac00b84db008e 0x1b843b38719053e) (w 0x1c545ba40178e16 0x5c12d89cf013b 0x4c2c3866900de 0xccc18581150b46)) (q (w 0x6cc09e803d065a 0x33740d34017807a 0x232413840ab928a 0x1ecc46a8033008e) (w 0x1cc320829f09b6 0x2ac0378209045e 0x1c2c37080670026 0x6cc09882491556))) (q (q (w 0xce2d18115002e 0x3462033c57d02c1 0x168c0d980671586 0x8e43e9804680e7) (w 0x175c2be88dd0b72 0x103c36a80468157 0x18642eb84ab080a 0x14445618a8f0afa)) (q (w 0x9943bc825b1a32 0x6cc14f818f031a 0x290c75e85a311ba 0x454019801700e6) (w 0x57c05540c9807a 0x2b0c547857d0c32 0x3dc12d8d190a22 0x3af4064877f107a)))) (q (q (q (w 0x6cc14f803300e6 0xf42d1801711ba 0x6cc01e813d022a 0xccc2d189cc802f) (w 0x6cc0ae8ac28067 0x11a01ecd19002e 0xefc3ac83650e7e 0x1b844388887110a)) (q (w 0x168c46e870b116e 0xf9c28784db0666 0x5c08a829f007a 0x71201ecd190066) (w 0x11c3b385390de2 0xf423987b5151e 0xcc68c84db0a22 0x168c0d9829f11ba))) (q (q (w 0xce1998017022a 0xf64248abf114d 0x11a039c03302c5 0xf9c11284c9024a) (w 0x182c35185730b72 0x1c744628707058e 0x136c00b81150ece 0x175c32085110a1a)) (q (w 0x168c19980730c7a 0x15cc32340ab853e 0x32614f816103de 0x270c15f8abf0649) (w 0x28ec3c58997048a 0x1b1434c87190192 0x229c6c985870ece 0x2ac44d87fd115a))))))) (q (q (q (q (q (q (w 0x6cc14f86230026 0x55400b81150416 0x1cc3208a450066 0x28da019c3330b46) (w 0x20e456440738d76 0x2a9c43e40ab9092 0x29ec4d787cc819b 0xc444e74125916e)) (q (w 0x1c94398843a827b 0xb0c34086610e92 0x8cc1b8415d857e 0x190426d801317b6) (w 0x57451285890616 0x20dc3ec88451076 0x168c1058623107e 0x1d9c4cc8719002e))) (q (q (w 0x57e08a870b0e5a 0x70c0b0c2431b31 0x289400981c311e6 0x58e3b387190416) (w 0x58c0ae82a111e5 0x175c2e2819704a6 0x188c0af832d0c7a 0x1c6400b85a30416)) (q (w 0x2c420afc7671332 0x15f40b1c61106d6 0x7cc02389ad0982 0x4c0e186a5145a) (w 0x18f426d85d70be6 0x2ad443c832d0c82 0x168c14f815f0a96 0x16220afc1150bfe)))) (q (q (q (w 0x60421b81678616 0x11a0c0c5a3119e 0x269451685b902c6 0x1a8c04a878500ce) (w 0x190426d88770366 0x168c31e85f30bae 0x2c4c0234067865a 0x21dc519840512e2)) (q (w 0x4c03382c50f4e 0x228c196864109b6 0xa7c0c0815f1086 0x19e08a80170b46) (w 0x57e74e813d0f8d 0x6544398c3702b9 0x278c17882c70256 0x82c3118311146e))) (q (q (w 0x19a4362825b002e 0x1d9c4cc87190b0e 0x454019806702be 0x6062a587c882c7) (w 0x168c31e85d710c9 0xb1c0c0815c8413 0x1f0c104830b0b12 0x26640af81630f62)) (q (w 0x19c12d87670e32 0xcc00b820b0c46 0xb1c2c44067822a 0x58e361887082bf) (w 0x6063e6812b10f9 0x154429c84730cf9 0x8ac26d85e90413 0x8940af8180844b))))) (q (q (q (q (w 0x5c08a829f02c6 0x57e17480670066 0x4c48c89b50b11 0x8be0af8229802e) (w 0x221c130c9190025 0x136c2f482e90412 0xa7c0af822f0456 0x132a0afc067002e)) (q (w 0x14546678209847e 0x8be3d987890b06 0x8bc6e484370b11 0x4540d5829f0aa2) (w 0x57c0338033002e 0x7bc0888046845f 0xcb4112883c8223 0xa7c0af822f11ba))) (q (q (w 0x57e03380170b46 0x3a72112c3950455 0x8a438c80471c02 0x4c3b385730b22) (w 0x6cc14f8a950b72 0x168c38f8033022a 0x8a6033815f044a 0x8a411f80170995)) (q (w 0x315c1cc85b88453 0x19041118a95193a 0x1c7c0d981ab0452 0x19c0af82250b46) (w 0x327423988c68447 0x18ec42484370bae 0x168c38f81b31b92 0x23f44df4229844a)))) (q (q (q (w 0x248454a85890457 0x8942d1871f0366 0x19c0af82230452 0x1e2a0afc29f002e) (w 0x1c6445380c9012a 0x1a8c2dc40c98ece 0x2314064860b0ae6 0x175c00b81150ece)) (q (w 0x114454a89210026 0x23740d986410c7a 0x19c2d1815f0616 0x6cc4908a950456) (w 0x18f4228806711ba 0x168c0af830b0c82 0x136c10581108193 0xa7c4a0823f076a))) (q (q (w 0x14541e58c570492 0x1ecc0d5863d08a2 0xcc32081150192 0x168c0af830b11ba) (w 0x315c11f8a2500ce 0x3243d985150796 0x190431e88dd08a2 0xcc033815f0616)) (q (w 0x6ac2d18115002e 0xb0c1218344802f 0x97418089ab0616 0xce0f9824f04a6) (w 0x2e4a033c18d1a19 0x118c26384c5025a 0x22043f386f50dfe 0x11e4438840f00aa)))))) (q (q (q (q (q (w 0x5bc132847f0906 0x32628684db0a06 0x994064807900cd 0x2212033c50d0a06) (w 0x42c0c6887106e6 0x5bc132896d00ce 0x221a033c50d0a06 0x1d2c20782371466)) (q (w 0x1434281826500ce 0x383a033c16f09b6 0x31cc55c40c98d16 0x634162825b0192) (w 0x32442b80348193 0x99407b8ebd12da 0x2a12033c50d00ce 0x155c2ed84c50f22))) (q (q (w 0x1bfc07080e301be 0x15406d899d0d82 0x17fc7448379081e 0x1f12064c54508e6) (w 0x3ca085c7a502fe 0x2aac4f983c10192 0x32614f816f0216 0x19da088c12713e9)) (q (w 0x5da08ac08515da 0x57e534809f00a6 0x5fc3c981111675 0x39b40af8085022a) (w 0x325c0b780c9006a 0x2aac08584030736 0x296c2018a110582 0x1424160810b1242)))) (q (q (q (w 0x136c555850509ee 0x126c36a406780ce 0x52410d87088193 0x359c0c18e0c8223) (w 0x3140608948822b 0x9d2062c8130a62 0x284441988270782 0xd423988c90f6a)) (q (w 0x154441588b30bae 0x109426a84db1416 0x1ddc6d280a082bf 0x13220d5c82b07e2) (w 0x6ae01a81ab0db6 0x209c27b89f30e05 0xe4402e80570356 0x22c43ca87d706ca))) (q (q (w 0x136c1cf892d02be 0x135435c8a0b06c6 0x9cc41884250dfa 0x20ac2a880c50a62) (w 0x20ac0a680c480af 0x15e202bc55100ae 0x18241c186d10e46 0x20944cf89ec82bf)) (q (w 0x14e426d80930eae 0x1444138473006a 0x1ed402387670de2 0x13c20d5c82b151e) (w 0x20b44f68a190812 0x11cc1f688211052 0x144413809302aa 0x1ed40238a8f077a))))) (q (q (q (q (w 0x1da429c81ab1056 0x1444138473006a 0x57a0d5c7670de2 0x208441484e71a5a) (w 0xef4028882708e6 0x235c366415f9066 0x24c5dd87530c7e 0x82e26d8051104e)) (q (w 0x7e412f812d05ed 0x1b4433981a301ca 0x741bd882f0b32 0x232402380db162a) (w 0xf0416982d1059a 0x20ac41087d51052 0x1bc426f84dd0ed2 0x20cc38089130ece))) (q (q (w 0x1d5c41a820b103e 0x14441385390356 0x396412803508e6 0x2674360838302c9) (w 0x20843ea882901ca 0x207c41984df0ed2 0x6ac3ab88350416 0x11cc02888270a72)) (q (w 0x1352072c825006a 0x2324023882d0b2e 0x209c29c84db1056 0x1bc401a847300a2) (w 0x394049813b0ece 0x11942698a9682cb 0x31cc55281750536 0x136c09d8165096a)))) (q (q (q (w 0xd423985390356 0x39402888270126 0x10e455b85c281cb 0x208441484f10882) (w 0x39404983b502aa 0x1444138539097a 0x1d9c4cc803508e6 0xd4239876907da)) (q (w 0x240a0b2c051104e 0xfc403f837712ba 0x5f20d5c805006a 0x190419884b90496) (w 0x144401a8d190b42 0x6ac3bb80e50126 0x20d40b2882508e6 0x364a0b2c051104e))) (q (q (w 0x20d40b2835d065e 0x20ac07283570126 0x105c2a5815e8127 0x18241c183550dce) (w 0x20a43b48833118a 0x1d9c4cc8821076a 0x1d5c696853909ce 0x116401a8473104e)) (q (w 0x20bc02880e50962 0x2e64416415f8126 0x1c640af85ff105e 0x1c0439487671332) (w 0x1b9c6c58723156e 0x1da43ab83ed06aa 0x11cc29c84e71052 0x24c0288827006a)))))))) (q (q (q (q (q (q (q (w 0x14641080e5076a 0x1de2049c6150d99 0x63c6eb40e5831e 0x5965588c1682bf) (w 0x5f6007818f0fd1 0x2520d5c8230efd 0x177c44541f985a6 0x88e2618c2a8417)) (q (w 0x21f2112c2c7068d 0x52c3ed41c98392 0x36c43a4147828e 0x8ae27b892e8453) (w 0x1fba117cd9b0fdd 0x152c2c642499a16 0x21d420788031ad2 0x6bc0da81b30d3a))) (q (q (w 0x97e2ae856311a6 0x205436c4273912a 0x157c1b0835f113a 0x1f1427283230eba) (w 0x200c1398103160e 0x21d40d981b5035e 0x9ce2ae856311a6 0x275c24d82e71cb9)) (q (w 0xd6c2ff80fd04e2 0x157446981b5035e 0x40c1398563125e 0x227440a8d7c84e3) (w 0x303a138c35f04e2 0x19c2c482bd05a6 0x27d40938d010f4a 0x136c18582710d3a)))) (q (q (q (w 0x234c139892f0c7a 0x6bc2b085630aba 0x9c643a81b3036a 0x33dc6b380871609) (w 0x35c085818902f2 0xd7c1ad82290b12 0x6cc0da81af06c2 0x8bc6b342298f4a)) (q (w 0x6d4085818919ee 0xd7c0d981af06b6 0x1a72117c7a506c2 0x6bc0da81b30452) (w 0x35f423985631442 0x2282114c98d057a 0xc2c18983110232 0x4662b0856306b6))) (q (q (w 0x158c2ae82290fd9 0x9c4420811906c2 0x158c2ae87ec8453 0x143419a427386c2) (w 0x158c0da863d125e 0x224213ac5610366 0x9d440184cf0a96 0x6cc139869d10ea)) (q (w 0x8a444e81b5035e 0x56a114c89504e2 0x10046b34275857a 0x6d411f82450b72) (w 0x15842af81b3035e 0xa5411e815a852b 0x8f642081190026 0x4a114c2710452))))) (q (q (q (q (w 0x26347054271852a 0x6cc0d781b5057a 0x26f42568d7c852f 0x273c5318d4085a3) (w 0x161c35582970232 0x37c217bc2291056 0x4443f780ed160e 0x22e423987a51896)) (q (w 0x6bc1ad81b50a76 0xba41b0835f0366 0xbfe138815a8223 0x44445089430616) (w 0x1d9c46282e5052e 0x9cc11482d1113a 0x6bc0da81b30d3a 0x177410689a88223))) (q (q (w 0x4bc0ea82f101c6 0x283470b815b025a 0x273c60d825b1a82 0x9cc08888410232) (w 0x6bc14b88750d3a 0x19a435581b3036a 0x22743b389990b0e 0x446114882b05a2)) (q (w 0x1fba096c2f71081 0x2f646b38a3f12a6 0x1e9437d81890272 0x1d1440784330192) (w 0xd6c0968013052a 0x6d40d7836106be 0xb4444e882b0366 0x2532096c1110452)))) (q (q (q (w 0x4be5838d9b1522 0x4bc420811905fd 0x4b40888229052e 0x85c0208122825f) (w 0x6bc1ad849b01e2 0x85e1388a248083 0x1e0c02087a50312 0x6bc1728297025e)) (q (w 0x44411482d1036a 0xc2c4a188a08083 0x1b1414b85891512 0x1043e282290b0e) (w 0x3c44038df0825f 0x104097810b0936 0xb941b08111025a 0x8a416881b5035e))) (q (q (w 0x210408c85888083 0x4c14a87448217 0x32da088c9b9113a 0x9b46228cf500b6) (w 0x34044e8833905ce 0x534583822b11ca 0x1040d981af036a 0x20ac11e81031372)) (q (w 0xa5c08541118222 0x363c3e2410b853e 0x200c2c4830b0646 0xa7c14b810b0456) (w 0x6bc0da81b30082 0xd8435384308217 0x4be27c8ca4825b 0xc8c114c2710995)))))) (q (q (q (q (q (w 0xaf4096812f0f8a 0x234c1158803042e 0x44402085630aba 0x20ac0d781b50366) (w 0x464114410b8216 0x2902085c10b1082 0xa5c0ad830b0232 0x44600982950082)) (q (w 0x92208cc24f0d5d 0x6d408a8e751cda 0xd7c0d981af06b6 0x456085804106c2) (w 0xd6c73a829b0fdd 0x44408a836106be 0x3404117412d8082 0x45408580030282))) (q (q (w 0x106088812d0082 0x268c15282bd1971 0x35a433186f10386 0x20ac34e87670026) (w 0x234c459824f080a 0x15740da894d1b56 0x1040d98563035e 0x164c1ee86948217)) (q (w 0xce40a1870903e6 0x70c13c88991566 0x4c0d981b5053e 0x1c0439488950a96) (w 0xc245998aa48223 0x6d455983390286 0x326c3d241158366 0x1b6416e84db08e6)))) (q (q (q (w 0x10144608a870c4a 0x45412785c90b8a 0x1d9c4cc81111056 0x22546b4814f0a96) (w 0x220c2af836106be 0x6cc0d7810b0082 0x49c472410b836a 0x97c1b88ad100fa)) (q (w 0x138442987eb0aa6 0x104441810b10ea 0x6d40d981af1006 0x44644a870112c2) (w 0x226400e80330bf5 0xa9415488950a96 0x154c088882b0386 0x6d40d981af10a6))) (q (q (w 0x1d9c33180130216 0x1c7435d87010e52 0x44444840339122 0xcc15e898d1c16) (w 0xce0da81b3035e 0xa9447382bd181d 0x35a40e187670cc6 0x6cc0da81af0026)) (q (w 0x2534469824f1056 0xce2b1855d0066 0x6d40d7827504f5 0x253412788ca8217) (w 0x29b4415810b0223 0x4c42081fd0626 0x21040fe81108217 0x19e40aa81328223))))) (q (q (q (q (w 0xe942fd8bcf0a3a 0x954093839f009e 0x246434987290162 0x4442a587010e2a) (w 0x22546b481fd0216 0xcc42083130026 0x1fac2a9835f1006 0x1040d981b5035e)) (q (w 0x1c0439485fa8067 0x35a419a854b0a06 0x6bc0da8943125e 0x22540fe80330366) (w 0x1fb2085c2e90026 0x250c19a8503122a 0x6d4174810b0c76 0xd840d985630aba))) (q (q (w 0x22da085c0330ac2 0x15842af84cb14a6 0x61c49784db0616 0x21044a1832f0f8a) (w 0x10444180330216 0x152020c6ef0067 0xaf4159410b88ce 0x33606688488223)) (q (w 0x7ba08ac941148d 0xcc33f412d8866 0x161c34f8bf2825f 0xcc1b14133935a) (w 0x50e01989208283 0x24ea0a7c0331191 0xcc3aa41af8066 0x6d601988de8367)))) (q (q (q (w 0x2a5210bc0331421 0xcc50a42298066 0x8be0198a928457 0x1a005c0330015) (w 0xcc3da40078066 0x9260198b8a847b 0x2c0a12fc0330f55 0xcc45f426d8066)) (q (w 0x9ce019856484e3 0x295a13ac033151d 0xcc56142958066 0xb4601989d8852f) (w 0x325a17bc03317d9 0xcc64e42ff8066 0xcce0198d28865f 0x2522015c0330055))) (q (q (w 0xcc65543358066 0xd160198d42866f 0x36921aac03317f5 0xcc50d435b8066) (w 0xd860198d2086bf 0x281a1b1c0331791 0xcc201436b8066 0xdc60198d9c86df)) (q (w 0x19b20e9c03303a5 0xcc3b643838066 0xda601983688733 0x184a0dfc033037d) (w 0xcc66b43ab8066 0xf660198690879f 0x10621eec0330839 0xcc6c943f98066))))))) (q (q (q (q (q (q (w 0x100e0198a1287ff 0x246a203c0330a99 0xcc20544098066 0x105e0198b3e8817) (w 0x192a20cc0330b09 0xcc47a441d8066 0x10fe0198db0887b 0x167a227c0330d65)) (q (w 0xcc4f944518066 0xfce01983f288a7 0x3222ac0330c89 0xcc0c2400d8066) (w 0x2660198098830b 0x312231c0330ff5 0xcc66c40c58066 0xd5c1b1826c8067))) (q (q (w 0x37c010435d86ba 0x119627f840a8043 0x6c416b802b05bd 0xd441a6810a88cf) (w 0x2b2c1f2410b909a 0x70c08e857086a3 0xd4c1a688551012 0x1f8c562823c86a7)) (q (w 0x10ba23cc1ef0bd2 0xd341a8448388e6 0x40c085434d869e 0xd3403e817901ae) (w 0x2ab2085c3531042 0x2034003434d8bae 0xd4e1f484c8869f 0x3992258c8d704f1)))) (q (q (q (w 0x1602225c46b0896 0xb1406544b58aa2 0x86412183b28197 0x90414086608433) (w 0x113434d858901a6 0x42c0c682c511b6 0x113653c82168767 0x265a25cc17f146d)) (q (w 0x366c48e44c18312 0x20432a44c39cda 0x1822263c10b0106 0xdf62ba856b06fa) (w 0xd3a267c2dd1c71 0xcb4182434f88ce 0x13762eb85ce89a7 0xf94046808f0695))) (q (q (w 0x1c2c37083a5077e 0x1fc2047c5870d8a 0x6660c981991a7e 0xdda1a5cb2710cd) (w 0xccc1d343bf88fe 0x77413f43a7800e 0x1b1433488f1068e 0x139654c88e089bf)) (q (w 0x12e2260c2c50981 0x115c17344e9858a 0x70c01042e79156 0xf3c284854288af) (w 0x13c608589aa89db 0x197a27ac10b0cb9 0x42c36844fb8216 0x143e08587e08a13))))) (q (q (q (q (w 0x2c6a28ac10b0ca9 0x42c6c5451d8216 0x12608580488a63 0x269a2a6c10b1b21) (w 0x42c6ed45538216 0xf6e08583da8abb 0x38822afc10b0cd5 0x42c00045618216)) (q (w 0x158e0858aea8003 0xc0a2b2c10b143d 0x42c0ab43038216 0x15c608589fa82af) (w 0xd2213ec10b04f9 0x42c02543498216 0x15e608586068097 0xaa2085c10b0b31))) (q (q (w 0x24a2c1c5870d56 0x14ac11b40938532 0x9f62ab827c846f 0x17a096c12d18bd) (w 0x115421f405f8c0a 0x7160e288608533 0x22b2138c2711d1d 0x22bc41788450de6)) (q (w 0x115621284d4887f 0x3122c2c5150a1d 0xdd448e44298852 0x2f606880bd0282) (w 0x33a2068c245072d 0x338c009411d823a 0x251a1bac86f1596 0x1cf434d80550b7e)))) (q (q (q (w 0xa9a164c2c901be 0xa9e163860d0b7e 0x22d21cbc85d0f19 0x26a2c6c7af05a6) (w 0x134179409b8bae 0xcf4178459185e2 0x161c33186691a82 0x1a222cbc25b0ece)) (q (w 0x11d4542404b8096 0xc8c1a484ca8b33 0xd461b683508693 0xfa41f083b9116d) (w 0x2aea1dcc0550dc6 0x28fc3f443e198e6 0x28e4174880f18ca 0xdbc1aa844c8b3b))) (q (q (w 0x12441b080b686ab 0x7d40fd8552816f 0x161c33482f3044e 0x7ee0f7854283eb) (w 0x372113cc310c91 0x1b0206ec3630fa6 0x12846a742f38a5e 0x221c272883c889b)) (q (w 0x22453b81ee89cb 0x1afc20285d48a5f 0x67c329459f8342 0x126c4c145a38342) (w 0x1e340c7888c8b6b 0x290c0af86be8b77 0x1ac4443415f880a 0x20f43bf8313048a)))))) (q (q (q (q (q (w 0x1f466f85bb02be 0x2bdc0098175024e 0x21c09886170202 0x11cc2eb813e82bf) (w 0x14bc51181b5158a 0x8844a980290006 0x1284511413f806a 0x107c096822c836b)) (q (w 0x288c08b80070b96 0xb6415d8cdf0836 0x185c0af813f0572 0x142da813115ee) (w 0x6d4013801f010e 0x190a08bc10102ea 0x46c310816d07aa 0x33c16a8331052e))) (q (q (w 0x53c24d813102be 0x45c0d68269093e 0x33e00f80870202 0x45e23789d708e1) (w 0x4b63c2818f1109 0x33e08080cf02f1 0x5d209fc1ef0491 0x4042368541112e)) (q (w 0x125c1af824882bf 0x21c07b802902be 0x4040bc8953019e 0x57c1f9824882bf) (w 0x5b651c80cf01ee 0x28e407b815f027d 0x1544381418f819e 0x146421284990922)))) (q (q (q (w 0x3dc0b684ed031e 0x404067815f1472 0x13e40c28540819f 0x5b6524841c82bf) (w 0x124401981d30581 0x3c4081815f02da 0x4f4062403382ea 0x51c0d0870f006a)) (q (w 0x49c0a5813b03ce 0xce4ad80cf0066 0x2bda09ec0f115ed 0x33c3f4818d1252) (w 0x3da0afc03312b6 0xcc0af813d1a16 0x2142a787e8827b 0x2aac09880f102e6))) (q (q (w 0xcc4ad80cf027a 0x4ec2a789ba827b 0x256c019813d0296 0x33c6024033819e) (w 0xcc0a980c701e2 0x2aac07881751556 0x4f40428178827b 0x4f655580f10262)) (q (w 0x8dc608415f87c2 0x10841a1416d81e2 0x33c52f84950daa 0x8dc609417382da) (w 0x57c0198173030b 0x10a0afc13d1b36 0x10e04f80a303d6 0x10a051c13702d1))))) (q (q (q (q (w 0x19c2898af90796 0x21403280a303de 0x19606780f102da 0x18da051c0330309) (w 0xbcc2cf4169826a 0x33320b6c7131c16 0x1374067816d0942 0x6843f2835710ae)) (q (w 0x6940d3819f0352 0x33c707807102d2 0x5b456b872082db 0x1f6c42b80350066) (w 0x33c707807102d2 0x1c82038cb1d0026 0x247412d83130e2a 0x7bc2888c730fb6))) (q (q (w 0x33c051801300e2 0x1947078857006a 0x1c609e803302be 0x28e3ed816912d9) (w 0x10cc0b4ca090281 0xeec299416d8066 0x1934541874f1466 0xfe412880bd09c2)) (q (w 0x161c35d86ab054a 0xaf417281c30e3a 0x101409182110dd2 0x6a40d2814f0722) (w 0x5b414a81690282 0x6840c882370026 0xcc0678c730fca 0x2f67078857006a)))) (q (q (q (w 0x28c57d809708c5 0x33c05e87db12da 0xcc0af80651c1e 0x118a04bc071027a) (w 0x19c0b68135001a 0x1c404b81ef0a26 0x57c09e803300ca 0x5f2006c13d07c2)) (q (w 0x3c473b80cf18e6 0x3609e800d01ee 0x19610b80dd0a81 0x32447684450281) (w 0x150403282c101e2 0x6243bc4071842e 0x4dc03680b6812f 0x126c18b85290936))) (q (q (w 0x33c2858c730a8e 0x151424d82c080db 0x28c03683ce8147 0x924285807080db) (w 0x31c064406d80da 0x24040ba805902a6 0xcc03682c101e2 0x6a4172406d801a)) (q (w 0x108408f803b1cde 0xbfc36a8449082a 0x3c424d83f7019e 0x1f3a01dc49b0a8a) (w 0x25d40bf87cd0eba 0x13b42a184db06c2 0xe242a281fb0932 0x3401984010076))))))))) (q (q (q (q (q (q (q (q (w 0x1004036403380da 0x1a40214071801a 0x7b42a28497042e 0xcc0388085019e) (w 0xe1a006c00d00da 0x24046a5403381d6 0x6a40d281a70312 0x34407800f0112)) (q (w 0x4bc37d4069819e 0xee034800d0076 0xd742018065079d 0x28fc0ba80f10582) (w 0xee006803b0292 0x3c42ce842b02e9 0x340678aab0262 0x6341f040658076))) (q (q (w 0x19430b826501ee 0x1f92006c00d0076 0x1b5c009803b8766 0x3132032c80f0322) (w 0x35c03240699522 0x215c3eb86170742 0x404407819d00d2 0x1962ce8d9b160e)) (q (w 0x2a9406b803b1251 0x31cc0c886d702f2 0x1a540fe87208077 0x1f401d40698dd2) (w 0x4c63987db00d2 0x28e46398d9b0fae 0xee03283e110ae 0x19606b87611251)))) (q (q (q (w 0x5d40748d9b0e41 0x4dc09a872080d3 0x61c3e48cdd00d2 0x1a62958a5d1496) (w 0xc0c230837b06ed 0x2262036c4eb0a9a 0x1a4a00dc0190036 0xdaa026c04d009e)) (q (w 0x5441a2404f8496 0x28e2638bc680e3 0x20b205bcae910f9 0x117a05ec82506e6) (w 0x231433186f1054e 0x764372850e8193 0x1b8415184e707da 0x1c2c29c87690de2))) (q (q (w 0x1bc453e40cf8ece 0x2f605e876701be 0x2de37880c9016d 0x17c2064c37318b1) (w 0x20a406740dd8a06 0x47e12084de81d7 0xc4c52781fd0b0e 0x4d64d8889a825f)) (q (w 0x211209ec2d30971 0x212a0a7c83d1baa 0x54642484370a76 0x54e41e8eab0be9) (w 0x57e2c3811f149d 0xc0a0b6c1fd0395 0x13ac26441738cc2 0x158c2b8417d87d2))))) (q (q (q (q (w 0x5f41658661030b 0x25d4277875c831f 0x15c20c8c84b0f72 0x170451e41a58606) (w 0xbdc1688127073e 0x173a0dac40503fa 0x7f426f41cb8a92 0x178c43841d38482)) (q (w 0x21e4592888683b3 0x21c46ab8c2a83cf 0x11409381c883d7 0x7ac44341c981ea) (w 0x14242ae835283db 0x7ee18d81a30cc2 0x228c44787f102d9 0x8461ba878c82db))) (q (q (w 0x1d3421d82eb0bc9 0xc3418786610e72 0x472110c7671332 0x289411081df03aa) (w 0x1e9a0eac54b0b12 0x1cda116c7c70756 0xe045e584870a12 0x8de45b853914d6)) (q (w 0x305a134c5510189 0x1564317429588e6 0x11f44d142978ab6 0x3b4c22a840501ce) (w 0xf1443e42a38a06 0xe941a842a7914e 0xb561d587ae85a3 0x1de43cc80411095)))) (q (q (q (w 0x25e417683fe85cb 0x127446642f38616 0xc0c217889e862f 0x1d6c35d853908e6) (w 0x97c33343318e3a 0x2c4212fc4250bd2 0x22a21a2c61f037e 0xff41af43539196)) (q (w 0x17ac4fc435d8a82 0x10f4254835e86d7 0x1a4443435d86ba 0x155c2aa856c80d3) (w 0x95418a871486bf 0x210c1e2883a862b 0x1e64010884886eb 0x54c42540218386))) (q (q (w 0x1d5c06741539076 0x18c21bbc36d019f 0x13bc18c88bd1256 0x205a18cc71d0eb6) (w 0x1f321bdc8ab1b8a 0x38fc0c5438195e6 0xb220c5c7990ef2 0x11cc2a242c9890a)) (q (w 0x22d4018887c870f 0x243c1b140319092 0x5ba124c24906c2 0x23411d416f801a) (w 0x15f40a0408d8122 0x5062718ad08123 0x340ba8b2302ed 0xd8e26d8adc86c3)))))) (q (q (q (q (q (w 0x1e121c8c03b1d55 0x1f434a43a18076 0xbbe09382ef02f6 0x196c190824102b5) (w 0x178447382a9015a 0x14ec36086ab0aee 0x210c0e18587133a 0xece16387d9107e)) (q (w 0x38c0fac2ef03e9 0x70c47382a901ae 0x56c12185870d56 0x90c0fa43cb858e) (w 0x56c15280d701c6 0x7d62c386ab0552 0xa560ed850d0529 0x116c5428e8d0989))) (q (q (w 0x20ec1d584770902 0x20fc42587990766 0x35c5a243cf81c6 0x136c185897c87ab) (w 0x654071804887c3 0x70c46c82ab14a2 0x15542e2404985d6 0x15cc3b241958ab6)) (q (w 0xd94202856f0956 0xaac06b846f08d6 0x1d9c38c85870d56 0xfa601d877885d7) (w 0x1d5a175c4a105d5 0x1d6c35d84e10906 0xb0c02443f38e3a 0x132c51288d9050a)))) (q (q (q (w 0x1262c386ab0d32 0x9d41b580910c3d 0x38c27d81a48123 0x210a0d2c17d14a2) (w 0x2541cb42758d6e 0xfde06f87ac872f 0x15921fec9050f7d 0x1abc395833f046a)) (q (w 0x6540c98175024e 0x266406b80e11836 0x161c3b3869b0d56 0x1d3a1ffc25b02de) (w 0x1b143558669183e 0x70415544038626 0x11d42af441581c6 0x293c2c4875b08f6))) (q (q (w 0xc4c38e875709fa 0x1ea427487c8883b 0x108616287a6883f 0x13c4340825d159d) (w 0x2afc19d8c1a8857 0x10be12d87150386 0x7f456b8a630b2d 0x7f421783528867)) (q (w 0x10c4769435384b6 0x12b42a242ed85da 0x131a19bc33707f6 0xd9c17e43fb81c2) (w 0x944571872f080a 0xcfc1208dcd049e 0x161c334899d02de 0x19641fd869a84a3))))) (q (q (q (q (w 0x96426343678aa6 0xdac25943fb9296 0x10ee25682bd0863 0x10f63c381830f91) (w 0x1f1a222c3c90f09 0x5bc22281830792 0x1e340c487ae888b 0x10c625684308893)) (q (w 0x13dc42883dd150d 0xc940e1852687bb 0x11863ec883f1086 0x35c1188b1d0e55) (w 0x188c2308d411836 0x161c35582c70b12 0x4c3a282430482 0x8dc344446182aa))) (q (q (w 0x15d400e855d09e2 0x2a8c05682530cc2 0x211455a87b9155e 0xaa447387d9107e) (w 0xa7c4bc81c31836 0x161c35582c70b12 0x1c0439487670e32 0x8de3a282430482)) (q (w 0x1f6441f81fb0f71 0x118411b83c683f7 0x1c7435d82c70c46 0xe440b242378026) (w 0x19021c8c83d0ef2 0x7bc3c3877d0926 0x4c14f803b018a 0x118e23e816488c3)))) (q (q (q (w 0x2f1c4d98a51098d 0x1f9c44088871862 0x1544230804708c6 0x1aac34c8745053e) (w 0xc2c38087290b0e 0x25411b8391061a 0xe4616385890026 0x2f1c230c4c71365)) (q (w 0x79c05681970502 0xaa4473855703f6 0x27ac0e18651080a 0x1d9c2a8897904d2) (w 0x15438686ff0b12 0x9042c386ab0d32 0x11cc00987450486 0x11c0b2848b090e))) (q (q (w 0x1aec1c883c708c6 0x8dc14f82c70e3a 0x2f1c186857883cf 0x29442638a170106) (w 0x1ff444d803b008e 0x904453829f1ad6 0x7ee122878b0486 0xc4451b83fb0e29)) (q (w 0x35ac4d981fb0f9a 0x226c424829f007a 0x4c71887fd115a 0x1aac34c871d0d76) (w 0x79e0f385870cd2 0x2f1c12c82a108c1 0x161c34c84cb0e2a 0x2ad413a4237857e))))))) (q (q (q (q (q (q (w 0x9d60b783ff04d3 0x196c27882411359 0xaa414180ad01c6 0x70c360857711ce) (w 0x20f44218eab0c1e 0x1d4416387d9107e 0xa062c386ab0e3a 0x5bc09a83cb04a1)) (q (w 0xb1c0ad871d0ea2 0x2212128c715032e 0x94423e88810796 0xd9a141c06902de) (w 0x223c00c80810376 0x2afc47089ad0fe2 0xa0c19f830f061a 0x161c34c82c702de))) (q (q (w 0x25e20ddc06903fa 0xa02141c33f157e 0x1bd438c82750376 0x5bc00680550ece) (w 0xb1c00981e700d2 0x32b412781ca8377 0x18ec18585950e2a 0x7ec4d941cb8c7e)) (q (w 0x1a6414f803d1ad6 0x21242c386690d56 0x1a40dd80f31c62 0x11a0ddc01303ce) (w 0xb943bc845706aa 0x4c311829f1086 0x2042a941e78376 0x70c34a88e70106)))) (q (q (q (w 0x1f244bc87c303fa 0x2540f38a37052a 0x1c7435d82c70b12 0x90c12085870d56) (w 0x7ee00981bb0e8a 0xdbc052839b0285 0x1e2c03e8db30802 0x35ac11f82451366)) (q (w 0x161c34c8849007a 0xa7c0dd8013115a 0x234222403d83f6 0x20ec0e1808b0756) (w 0x211442181e70042 0xf4228816f0026 0x6ec2c386ab0d32 0x2362d6863a8117))) (q (q (w 0x76c23986c10bae 0x79e163850d0e82 0x7ee21e8041083d 0x3a740e18e1d05dd) (w 0x7ec14187151232 0x1144009808b03ce 0x1c7435d82c7007a 0x6ec2c386ab0d32)) (q (w 0x25e04b87988117 0x79e28683ab1b66 0x1ee40bf818305c9 0x72a0c1c62303ce) (w 0x14341d58a551b0e 0x22b407984330706 0x60c380808b0e52 0x4c0dd803d001a))))) (q (q (q (q (w 0x22e06e837a807b 0x15ea06ec2530649 0x90c06e41bb875a 0x162451282a5042a) (w 0x236206ec5870d56 0x5820f3c1f70482 0x162451280dd0636 0x17fc3118ab502ba)) (q (w 0x1c640e1883f0fb2 0x1a640f387671332 0x2114421803d0b0e 0x19f458588d681bb) (w 0x3742f488ab06f6 0x7ee01e829f0aa2 0x4a10ac25f08f1 0xec20fdc83d03f6))) (q (q (w 0x383c1798c2506ae 0x2f3c395856110ee 0x1e143e3830d0462 0x64c0e181c101ae) (w 0x25451b8589144a 0x1c7435d8c1b1a82 0x96c0ca85870d56 0x7ec00987671332)) (q (w 0xcec2c84193807a 0x38c52880490a2a 0x1ea44a582eb008e 0x70c21782ab0fea) (w 0x19a43558699053e 0x266412d81950b0e 0x12616282bd0ece 0x3c407482ed10ed)))) (q (q (q (w 0x1f400c817b0ac2 0x25e40d188e1135a 0x49c185830f0676 0x1e9c0fe8a3d0e2a) (w 0xb0c02488a30fe2 0x6540c982bf058a 0x26642c3869904b6 0x4c01e81fb0ece)) (q (w 0x23742d588fe8033 0x22ac1bd828f051a 0xf414f85510032 0x37606e80128033) (w 0x16243c28be512f1 0x306c00989970386 0x1aac38e86bb0032 0x259a074c0dd0b0e))) (q (q (w 0xc4438a41938932 0x4c02488a3045a 0x37412d80e9058a 0xdea06ec019007a) (w 0x3741ca88ab11ae 0x6401e829f0aa2 0x9d40f3815c8033 0x20fc0098ab51086)) (q (w 0x1a42ff86230fb2 0x266438c85870d32 0x37600c803d0ece 0x1d9c38c82750025) (w 0x1c5400940e98032 0x37412d80e9067a 0xe2a06ec01900d2 0x283c1558013046a)))))) (q (q (q (q (q (w 0xcf44e782f1024e 0x60c12d80e90682 0x161c34c86ab0cd2 0x37600c80dd053e) (w 0xa3446b84651451 0x22ac1bd867d0886 0x154406e85e9102e 0x64006803d053e)) (q (w 0x3aac1f481908033 0x21240a8883d120e 0x4c1a98019053e 0x1c7435d829f087e) (w 0x642c386ab0d32 0x289418e8160807b 0x1c6438e86bb068e 0xb0c6cc40dd8ece))) (q (q (w 0x70c0f380dd057e 0x211455a88431096 0x161c34c87d9107e 0x37600c87670e32) (w 0x12645180490805 0x4c06e8353115e 0x1a64355803d0bfe 0x4a01ec0190b0e)) (q (w 0x1c6401e816f04d2 0xd4c00940e98ece 0x161c34c86ab01d2 0xf601e80690032) (w 0x25d2074c2990879 0x894239877906e2 0x212c06e83b3120e 0x6438e86bb007a)))) (q (q (q (w 0x12421f403d8026 0xa7c01e8353115e 0x1aac34c871d0d76 0xf600980190b0e) (w 0x4c3b3871904d1 0x1452024c03d02de 0x70c4a5859114a2 0x22bc45184030626)) (q (w 0x65420a83530fea 0xf40b7804904b6 0x1aac33489990026 0x642c387670d32) (w 0x1261f383c8807b 0x3aac3bc803b12e9 0x21241d98907044a 0x1c4206ec0191096))) (q (q (w 0xa94154831d0486 0x1c7435d8347144a 0x20ea0a8c5870d56 0x11c2eb80c50a3e) (w 0x15c423983030c3a 0x19843838551053e 0x2441da82bf0586 0x54415e82c50f32)) (q (w 0x21142c3869903ce 0x20fc42588430386 0x20f406e803d0fb2 0x6438e86bb0026) (w 0x1de401d804682bb 0xe2c2b8807f0606 0xed40ae89750676 0xa7c41e80dd0122))))) (q (q (q (q (w 0xaf438e87070d76 0xb0c33082c50f32 0x212c0e18151057e 0x4c0f3803d107e) (w 0x210c00c85870d32 0x24206ec7d9108a 0x37421b84ad1492 0x54415e82c50f32)) (q (w 0x212c00981c303ce 0x1f6441f88451086 0x161c34c803d053e 0xbd443e40dd8032) (w 0x1eb41d584170f9a 0x57600c829f087e 0x58638a8197046d 0x89403e8aa512e9))) (q (q (w 0x7f445488b50d2a 0x6438e86bb087e 0x60e14f801301ba 0x1bcc42e87fd046d) (w 0x1d6c0c18313052e 0x6438e86bb087e 0x60e00980dd053e 0x1f415480d702f1)) (q (w 0x22d40e18695058e 0x7f42c386ab1152 0x6438e86bb087e 0x68e00980dd053e) (w 0x21f401d841d008d 0x222c3fe8be90416 0xc4c14b86f31476 0x1aec14f81830346)))) (q (q (q (w 0x161c334871d0eb6 0x60e00980dd0032 0x131c2a9894b0549 0x11c5288a170106) (w 0xf42a8829f018a 0x70c44f88010d56 0x22bc55f824303ce 0x1a542c3869901ba)) (q (w 0x4c00c8e5f1152 0x131c3998bca8347 0x11c52886bd0792 0x21fc09487cf0076) (w 0x1a54122878d0346 0x22a455f81c303ce 0xa7c45788011cbe 0x1ca42c386ab0d32))) (q (q (w 0x4c06e80190e02 0x69403683308383 0x19840e1817d142e 0x1c1c3fa88871146) (w 0x15437a85870d56 0x9043ad8313052e 0x217415f8a4f0486 0x11c0b0871d0d76)) (q (w 0x60c2a8829f018a 0x1d6c1898297007a 0x1aec0e0885d0026 0x1b606e80190e3a) (w 0x31644383f310f1 0xa5c42e806d02c2 0x1aec0c181c10626 0x4c06e871d0eb6)))))))) (q (q (q (q (q (q (w 0xc3412c80a280db 0x70c34a822511ce 0x227c45488b5157e 0x572051c1fd1002) (w 0x10fc05186f30196 0x1c743ad86bb053e 0x161c33486ab0d32 0x37400c80550dfe)) (q (w 0x1f3a051c06d0026 0x68c14c887f0252 0x4c06e80191cbe 0x1ea20aec0a300da) (w 0xaf40b087870862 0xa5c065885d1846 0x1b4051815d0626 0x1aec01e80dd0026))) (q (q (w 0x7d2036c71d0eb6 0x2051c16f0386 0xf7c0a78a33015e 0x1f4552883b09c2) (w 0x61c2c580810106 0x210c425883d00de 0x1bfc3ec883f0026 0x1a40b7801900aa)) (q (w 0xd040fa400180da 0x22a455f81c3067e 0x1a4a037c16f113e 0x6dc0c3804d1b7a) (w 0x28c3428675110a 0xd040cb8259178e 0x29b44658c331232 0x7f40378313052e)))) (q (q (q (w 0xf403480010026 0x19a434c871d0eb6 0x603680190b0e 0x20ea026c44507f9) (w 0x211442183370092 0x3841e7404982de 0x70c08484170552 0x210c0108849086e)) (q (w 0x161c355829f0fb2 0x5bc00c80550dfe 0x86009800100da 0x22bc45683130795) (w 0xa5c0fa40839126 0x1bc55f83130682 0x20e0b781c30106 0x1e14200838704a1))) (q (q (w 0x229c5368313048a 0x1d6c04188a31152 0x1bd42c386990e3a 0xf400c802100aa) (w 0x86009800100da 0x3a420f843b0145 0x20e14c88931146 0xa5c74e83410145)) (q (w 0x20c037891914da 0xa6420c89750092 0x1c743ad86bb007a 0x8400c85870d32) (w 0x603680010026 0x663c381890f51 0x75a010c13d0f7d 0x366c3e0403d81de))))) (q (q (q (q (w 0x1172036c0f70fd2 0x138c095827702ae 0x19ec1888a75146e 0x1c7435d80550e1a) (w 0x21f457a87cd00df 0x11407a889b0ffa 0x28e4a784e48107 0xb4c09e80950ee1)) (q (w 0x1f32057c71d0d76 0x1140c3871319ee 0x2f5462f87e28197 0x31606288ae81bb) (w 0x75a070c31302bd 0xb745bc40e9848a 0x109c02e8a96829f 0x55e0d782f709ae))) (q (q (w 0x2aa20aec87b02f1 0x16a43e6414b8296 0xa9c7508a7c82bf 0x1f920b0c53506da) (w 0xe6c0524183878a 0x61e73689e8814b 0x2220d1ce751a16 0x2a9414d84d700ba)) (q (w 0x211a0d2c4f90276 0x3f408b8343005e 0xb4c6c141af8206 0x27a20dbc8ad0f52) (w 0x6da0e0ccf71b36 0x56c35d82bd16ee 0x32da0adc71d0b0e 0x340440e8cfd00b2)))) (q (q (q (w 0x63403641b785ba 0x2aac0aa8cf700db 0x63673681b704ca 0x3bc40e887b13a5) (w 0x33dc680813705ba 0xd40c6813101ee 0xd8c4fa418d8002 0xbfc04f40db81b6)) (q (w 0x186c30e839d0946 0xbfc64a8042813f 0x14c04f85eb0bd2 0x33f465b8085147e) (w 0x39b40db840906ba 0x17ac30a84b28087 0x49c06b80da80a7 0x27e0428a3f02f2))) (q (q (w 0xc4c3ba8531179d 0x157206dca4f1786 0x330c42141f58cc2 0x2174120818e83f7) (w 0x5f40c2420b949e 0x89602287e8830b 0x2b7a116ca0f109d 0x3ec3d042358bb2)) (q (w 0x3ee41e888b111a 0x1e1c11bc3f114f5 0x1143894251915a 0x96e166821884b3) (w 0x30943db8a3714ea 0xadc1dd839f104a 0x20bc5b18cad0b26 0x148c06d8835156e)))))) (q (q (w 0x1aec383875b0e5a 0x20b4419871d0e16 0x207c3ea8829104e 0x313c12c40db8002) (w 0x9660778cdd0296 0x82a12fce6d0089 0x1ff43d688b501a6 0x9a612f88491136)) (w 0x1ea213ac87b02f5 0x9de42287c9027a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(3,98967590600839),(5,98967590600843),(6,1761313),(7,657604719695413264),(9,46),(10,24846642993039092099235815724867576661325478240270),(11,16979959863),(12,83572548255777),(13,517972787932028935),(16,96722109052214539704557593),(21,6899911046515666509959),(22,896319142465953906),(24,63145348291008883589319002928257589277),(25,118207768846450),(26,12214255649),(28,37783211944481459865616416),(29,123159732002961),(30,130872972170691720278966286),(31,1121499123834839191),(32,139103321661585),(33,9187491959790866931826),(34,100614307520609),(35,14362787926),(36,9187491978482765217825),(37,20605366676720917908702815054700265506),(38,8043483056851252805665),(39,65894353186206088959238258),(40,119309226369078),(41,9187582054323536928882),(42,428),(43,986406528108871734),(47,8080520683831348519046),(48,14832820437),(50,11437949682642196029478),(51,1139532211961094177),(52,15033253921),(53,544983388365463574),(54,67705454366216856577212441),(55,30226724568576032986365981),(56,9335038892432046751883),(57,1855515485828022301),(58,12550840434),(59,774704908217745549),(60,343),(65,74961444420755551794192416),(69,626472923849588141666990268530),(70,139104597278929),(71,481935192605786129),(72,1121508469750571122),(73,134704738541683),(74,30789479956497),(75,837753103238774817),(76,15101288605),(77,124252666609747),(78,777492236884042209340642680859),(79,8301687931539043344471),(81,8264979093723850072078),(82,8006823787225169404046),(83,76170001111835024124420143),(85,614085967375191324306421792800),(87,47153420172231759823634457),(89,282280555386464868729455443995),(91,1042420474522404676952757035030),(92,123707273224246),(93,116560246309013),(94,8043600134497370824729),(95,1139534413333717165),(97,8338910223695779127410),(98,76171514123196515775635488),(100,539785382701146987553343856721),(101,9150409295167042101281),(102,856729468851422489244722987090),(103,309519467896989797946376110112),(104,166029410254865),(105,25841274978329),(109,74961665795221624677851168),(110,76473745551076383328977010),(112,309519467896818642466153775136),(114,837748702038147105),(115,14362820694),(116,130872972157180370634285070),(117,30242472487586941296367259330657304608),(121,1139547055636545569),(122,1116993323237687393),(123,123155504037921),(125,792357796619873066714697302048),(126,14429905043),(130,972895730502393991),(133,14315123814493904920648),(135,1121496924475826326),(136,100617260679225),(138,74961665777186334172373024),(139,8043748798918967836787),(140,98410317701146),(142,517972787999858726),(143,71946777714159531832676183560560132128),(146,614085967374930066595136536608),(148,50031738830877),(150,123154966822945),(151,309519468155257709832058560544),(152,123155772473377),(153,819734300240240682),(154,206724829847640),(158,1441218405171699737),(159,123709689618546),(160,12765628837499559452698),(161,139103322218696),(163,986390583378493498),(165,120406590759051),(167,136904298651801),(168,170160126987793745119591157619397316853792),(169,7140032177226853760242391315857440),(171,626463856500027076338846318646),(172,819741454247182390),(173,623996739952840676668355248175),(174,837770146072379507),(175,9150287688076464881681),(176,846825948315760485068056485910),(177,8265123215508995792923),(178,9334597490184164933664),(179,12684034080),(180,968390482211733654),(181,4464548958985185861649),(182,6125540257904577696971302927458348),(183,704545),(184,84672462856327),(185,2028481147634597968364542093492258),(190,1585335794821341216),(192,9150566931048664883227),(193,6937123870436884031633703570169878),(194,123323420671525002856890393),(195,1116993322700906634),(197,9150422813663176695866),(198,136904231567393),(199,58488567363354081277899218575065088025),(200,76169189527145128001282106),(201,1139547610023649464),(202,203417369485362),(204,24025686051),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,136354140184721),(210,123709756252304),(211,95117554827398),(212,99515601338502),(213,8264825971336050040848),(215,981902928750502003),(217,139103322185937),(218,7342858740377850935391221648416815),(219,136901479833734),(221,297137347420929252496962289698),(222,6973707030560253460595),(223,1121515068632694968),(224,1116993323439104134),(226,6937138747480824195424324179132471),(227,76473745614130626738913456),(228,7018327807016172796175945795641431),(229,896345062003707906889892716591),(231,11275657350),(232,12215181455),(233,71946777731502781677783662595364216864),(234,492749472769627472280798683270448347889696),(235,130872972157180921396854798),(236,1008926169741623322),(237,139103322177693),(243,11142315362309238022189),(244,32988503212049),(245,856722215074679958388804870170),(246,104580348519858392619737114),(247,121510666362994),(250,2028481148842970277566170609762333),(252,544961395582771217),(253,13208706483487173460006),(256,1121516166265086066),(258,986405977682436211),(259,11544125578),(260,11878760480),(261,479170744280061570974291531741357305757721),(264,9298122862643030843489),(265,284756435538809090376894529542),(266,139104932782194),(267,123709622509772),(268,37480722140563735369343010),(269,11544125594),(272,492749472769627472280687993799906548842530),(273,856698638069803994117000847386),(274,8264965584027298873465),(275,67706560945637868213493782),(276,15101231313),(277,136904298930380),(278,8080367511959618904096),(279,123709622419609),(282,4543789635498581694094957997195289),(283,544988887064510481),(284,981848498159411250),(286,136903762043084),(291,1441218403963764753),(292,15101255837),(294,101716705247376),(296,9150233637186905497632),(299,1117015867454496920),(300,9150571449493914525793),(301,307045703770550163687250190370),(303,100615045718113),(304,58827899101210),(305,282280554095039643588122443794),(306,123155503128600),(307,15828288263189386944534),(308,479170746856294047792856900035496928206880),(309,102816485367922),(310,15101296852),(311,102816619585650),(312,8080651302515938771098),(313,9335174018014933221490),(314,6863013038824224866419),(315,11806753962476912451690),(316,819754100241612915),(317,6863017558368784285811),(318,472926894779105337),(319,52174511276858908223245567086349860904),(323,563003285641297949),(324,1819518574713471015),(331,208915598712892),(332,16711950493),(333,14698127495),(334,104580126996799920915529754),(337,56829628811708835489834911159519338593),(342,1103501769634365555),(343,1139547610023633080),(352,85772108693537),(356,544998782669348889),(359,9335043359741346840601),(360,481941791085092878),(362,1135030811692597272),(364,100616656593031),(367,1121499123901980838),(371,76472896852210410891444338),(380,702640715096104976),(381,1116971880478548015),(382,1540279456911474758),(394,4612203991212367454255),(395,1135044009725075571),(396,75262421235833074935398429),(399,684626311486234648),(403,819714511916679210),(404,9335151504415446753448),(407,123709823844564),(409,842273747646120104),(410,986406526230118514),(417,8043748772530420236403),(418,1121515068901130424),(419,175925887434784),(420,37782621648639761320222746),(421,1008923974476546137),(422,136897050124345),(423,1121499123834781831),(424,56630687907854),(426,139103322169489),(429,98968060436625),(430,136904298946705),(431,196819494412326),(432,819739804778512417),(436,1139513522344231051),(437,1121513417552896114),(439,139103322177681),(441,517970588104065111),(442,103371201195199690250338326),(443,309519468007683778135385104416),(445,76473745587089785239273586),(446,113652235457531251960594505),(448,931005868699490840600908587036),(449,16980386008),(450,1139534415481356442),(452,123709487775768),(454,4381532852081048213366829793575056),(455,15637995654),(457,12765664863547799822362),(458,1139547610023698546),(459,96723363376734269283360800),(460,1121520016770654408),(464,1008924524567904272),(467,76471457997162163891142791),(468,1116992773615460380),(469,15100780697),(471,120960977617035),(475,76473745506026091659526317),(476,53331481591822),(479,12986944724889504055321),(480,136351656902713),(481,463901001410535441),(482,12618090917005437362198),(483,96722330548270654896406560),(484,481941791085092944),(486,9150404799263056519191),(490,188431),(491,4612208486565456117789),(492,1121520016703488200),(493,963221926042033300957154263055),(494,9335169517714377728115),(496,1139547602573566013),(497,5369282574),(498,183623408467982),(505,9187041551993199353888),(507,9150269673679834505239),(508,76473745587108476802629746),(510,981870490338148385),(515,1121520017106198728),(517,76473745564587181741637746),(518,1116992773347049504),(523,15101288601),(524,16711950555),(525,837770147146031219),(528,83569729282103),(529,120410819158130),(530,120410953375858),(532,8338914727844826472562),(533,2268186199260011093222982293004695722995455806136694095878),(534,30789479899153),(538,707149264271319094),(542,85771571511329),(548,1134990678645768225),(549,74961665952865759953879190),(550,1139547609352282265),(551,139104932864145),(553,136904298856652),(554,990912328974418034),(558,1585320401323098144),(559,1540279456911474710),(561,9334597490184097824800),(563,1121499123834855559),(564,134702188298408),(595,1504322136671125518),(600,9335043393282626437235),(602,626472923775778646273631125618),(605,1558296054712582170),(608,1441182120482643985),(609,9297983258202884677756),(610,1558296054712647754),(611,1751926095852224527),(612,1585320401323032608),(613,4026925088),(615,136901479940249),(616,8117553800061971415155),(617,1139513521673158810),(623,8782565638935489725668479102959648),(634,1823976541990764550),(638,563003285842821152),(640,1139547609419292786),(643,563008783400542234),(644,1824012830304206920),(651,819734300173066256),(652,986407080079573106),(654,299613227610234533879222730786),(655,563013731606028348),(656,871585959133831136440144814112),(657,1585333595798052896),(658,842273745968218226),(666,846825948315481241548315213846),(667,68722698223645),(668,53332488683552),(670,76472860111864444965453939),(680,227),(686,15052993577442286829597),(691,11142950415492403101743),(692,9335065925572601798680),(704,5132066192176010650078611258933362),(705,30790016876566),(706,247613398103517339262421909510),(707,432),(708,4026990624),(709,3948067150367910387726),(710,1135043455740772409),(711,32438814507037),(716,16617317566374991582825625049872089094),(717,1139513522008572042),(721,76171477031510404481728626),(722,127557107556497),(723,8043483056850581782560),(727,56630755123222),(728,842273745229897842),(729,1139547060267753587),(731,32438747373585),(734,1139534415481421978),(741,134704335839346),(745,13356424594147758227498),(756,139104933027954),(758,9298276030114432434290),(760,1139531664151781490),(762,12987070831177367224352),(766,1135043461982617780),(779,118210050629785),(786,9298280537012527595635),(788,842266599142613106),(790,321),(792,1711436585662906428),(804,30239925518358),(807,968376736503914610),(811,111829881547431942942285874),(816,15089887040847405711394),(817,3449143),(818,8080637777418975797363),(819,1121530462131118290),(820,3547451),(824,3514641),(836,517973337956999210),(838,136904835391622),(839,37783211944481457986469920),(841,58830449360938),(842,463901001343385614),(843,76170370064724297943310383),(844,3547439),(845,30790016974870),(853,3547447),(854,76471494611385895008600089),(855,32989308665882),(858,842271545871089778),(860,986406529451376754),(863,50583642456090),(864,66528238829624),(866,3547457),(867,13624361099),(868,138548934918205),(869,1103499570611110003),(871,1360223439391162488),(878,1666451723256750181),(879,1134992874246201419),(880,3481935),(881,3514703),(884,80273610948710),(886,3383639),(888,3449175),(890,3514711),(892,3383643),(895,3514715),(896,416),(897,9298276030116244635762),(898,842273746773524594),(900,6899902032168378056819),(901,424),(902,3514721),(903,702641815480746012),(905,1116972981198831736),(906,481918149437308975),(907,2312442301262406305528384630046738),(908,3449191),(909,9335151500564874297500),(910,413),(912,80273610948714),(915,1139513522344116371),(916,3416427),(918,3481963),(925,136355885326525),(928,139103322112157),(929,139100771664029),(930,66524144861216),(942,563016481593065532),(945,842257801975742578),(947,420),(948,53332220182560),(953,1139534964968824946),(954,14020088512500852293692),(964,124259646742642),(969,684627416971264024),(973,8117553798412569772147),(1000,1121520016703012999),(1001,981902930294153331),(1003,819735405792378934),(1005,837749804301860922),(1006,702645112874147868),(1009,1139547609688113266),(1012,1008886590141939808),(1014,9003029041347177382002),(1017,123153020641376),(1019,12987052816778924843040),(1020,1139547059932209267),(1023,1441184319908610073),(1029,963849491000246288),(1031,14429937811),(1032,12282183815),(1035,1139547610090717298),(1036,6863013036624933077107),(1038,12282175630),(1048,1017933926738862194),(1059,6863013045421294633075),(1063,66194370657973198062354454),(1064,1139547059865100403),(1068,9335174021861613166706),(1073,111833681743350910123655184),(1077,1121520564580032626),(1085,6863013036624933150835),(1092,75263971167721363864731762),(1100,517972787932479526),(1106,63779392733266),(1109,1139547610090455154),(1113,1099002568590942322),(1117,1499283),(1118,563003285641101341),(1125,68723436568618),(1126,1135044009792184435),(1128,3481959),(1129,1099002566443196530),(1133,53330005327897),(1134,1139547610761625714),(1137,74053569468954403721560179),(1138,118209782169742),(1139,1396182408629731366),(1140,101167351930931),(1141,13872496542762007986201),(1142,118211527385238),(1143,76473708626048742719709299),(1144,175925887369248),(1148,136903627448473),(1149,777502513860601809037712285722),(1156,963850593868234838),(1158,1139534962821079154),(1160,29319845736440270149992480),(1164,481918149437284378),(1166,1134987379708313724),(1169,986406527370879090),(1170,3481903),(1171,15100682333),(1176,14698381499),(1177,463901001410535438),(1178,1540287703248683030),(1179,76170222544830296958304288),(1180,119861129379854),(1182,9150593984536427307062),(1183,3416445),(1184,1117015865104793657),(1186,12550611091),(1192,120409073827982),(1193,981902925864427635),(1194,824241204979908742),(1195,102814740168794),(1196,134152969150578),(1199,8302030243598127038518),(1200,3416411),(1201,9297861653862831292448),(1203,1139547610023657656),(1204,871585958027008451779867836448),(1205,1139547610493419634),(1209,1116994972370288697),(1210,138550948626493),(1211,563013732344275036),(1212,102265051201597),(1213,53332488224785),(1215,138548934950973),(1216,15101141145),(1218,1121520564311597170),(1219,100617193595030),(1220,544988887132012576),(1223,9298275974030614200352),(1224,1135030266030686301),(1225,8338910223695174844530),(1227,1441182670238515217),(1228,3449203),(1229,517972787932512298),(1230,66527433523256),(1233,1540287703315832914),(1243,270241818984316945),(1250,990912328974655622),(1251,76473561110659443088392348),(1252,4243233078744013266991),(1253,6936818044912748806259),(1256,9298001285247925452954),(1257,828762947287335026),(1258,139104597278781),(1261,1794195),(1262,871585959134110364018242494496),(1263,12766281925968196763674),(1264,1017933924591100018),(1266,8080637785666051260531),(1267,3579082722150455705617),(1268,1116993322700849286),(1270,12618392685118304739410),(1271,9298140883638609731611),(1274,517964540790104090),(1275,1135026963334570077),(1278,118209782366265),(1279,8080637759277235257459),(1280,981868287690743863),(1282,118211594215559),(1285,120410617782426),(1287,1261591),(1294,6936818046562150465651),(1298,3758489632),(1299,1121496924475957398),(1300,76473745587107379573063794),(1301,100617260548230),(1304,1103481976277581939),(1305,58830046847058),(1306,972895730435285146),(1307,1441184320109936669),(1308,14429593735),(1309,96723215973965194959642656),(1310,481917599077490714),(1311,10335953035),(1318,517972787194454103),(1319,68723436552224),(1324,1558361475721683018),(1325,981870490875019297),(1330,684577383084515352),(1331,76171477238713925323776114),(1335,1139544861244612796),(1336,76473745587108477003858034),(1337,136903627808882),(1338,53330273763357),(1341,544988887064903712),(1342,12618554794363924963350),(1343,986406526230020210),(1344,32989040082969),(1345,563003285842837578),(1347,120960977617100),(1348,1441220603993653277),(1349,12765709902292852490266),(1350,120409141239986),(1355,968354193495605302),(1357,8264798946442770391065),(1358,15089999657227509891106),(1359,12282192019),(1360,702624768486326300),(1361,837732757307605030),(1362,14698127502),(1365,123155772538913),(1369,103366643826860),(1370,102262299713594),(1371,100063276458038),(1376,136903694672041),(1378,139104597278925),(1380,67707889516590669651984416),(1381,335),(1382,118761685926088),(1384,1558304301117038618),(1385,14161469587),(1386,118761685926023),(1388,1121530462130856089),(1395,101167352135848),(1399,183631797157902),(1406,5387097863744825712655),(1411,12550643862),(1414,79171683098705),(1419,15101239504),(1420,102816283836554),(1433,11544125583),(1435,12322888965331752198158),(1437,12282183827),(1441,981886983818403975),(1444,100615380738099),(1457,837769589873303595),(1468,136904298659993),(1470,114852565094406981922807837),(1474,12619077197077225750535),(1487,1139547610493149365),(1494,427413596380028176164827685574127175155752),(1499,972895730300936330),(1500,614089593783652230827212939401),(1506,14020966716625668972576),(1507,14315123789751940145186),(1511,14905419600110645796898),(1512,75264635291046463315312792),(1514,981904030141407378),(1516,12550643854),(1528,12617998490),(1531,819738704729284624),(1532,6899906535768877908119),(1534,98416425255046),(1537,118211594076303),(1547,9335043359741414146080),(1550,128107534688406),(1553,11806479189566281744401),(1554,139102919409821),(1555,100615448510550),(1556,963870386017198219),(1557,12765664862997775466522),(1558,101167352037514),(1560,1008906378531954727),(1567,1008892086827352125),(1570,120409141239978),(1574,120409074057386),(1596,968374534997622918),(1598,968374534997680271),(1599,14429905050),(1600,118210855911559),(1603,9334894759099545763974),(1605,9298172442927037055132),(1609,1135028616763613340),(1610,1135030815786868892),(1613,53332488683545),(1622,13355929156955920621615),(1630,1117015867252736089),(1646,10268844167),(1649,12322888965331752443921),(1651,120406858768467),(1655,702640713217220636),(1657,138546787311687),(1659,12282208403),(1661,100616790794378),(1664,12282183833),(1669,14698029195),(1670,846818694760842776950768074774),(1676,139102986281117),(1695,1612345298024849446),(1711,67707889381477186628796509),(1717,1116992771199459367),(1735,12617998493),(1738,6863017558368784269427),(1741,10537279627),(1753,15101296785),(1764,139102986395821),(1768,1116992772810154000),(1792,13208337187767973240879),(1793,995412625906122888),(1801,13355924648408021164079),(1812,108203104088588605979025455),(1816,1116994970222714923),(1817,648550785088839696),(1821,626472923775778648473661251736),(1823,9150422813660022513722),(1827,9298275991627162722397),(1838,968389380955103382),(1839,1135009369000632363),(1842,74961665925842512922214550),(1844,7896044216647773003834),(1845,7895909108658951888924),(1846,12282110087),(1847,118209782104209),(1850,14698340499),(1856,14429913271),(1860,9150598488137800417432),(1869,1558330690402746459),(1871,842273747645841542),(1872,963853891262005337),(1876,981886983818363026),(1886,16980074653),(1889,102814740168732),(1897,1139531116342124698),(1902,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa064b98e3f02c9 0x8841d1821911e1 0x1a2406987ff0b26 0x1eb44568e310a96) (w 0x212444d87fd114e 0x1c7435d862304be 0x9a412c870b0e5a 0x1aec02a870d04b2)) (q (w 0x96c2c7425f8e3a 0x188c61287c1078e 0x142212dc7e7107a 0x170c1be8bcf0872) (w 0x176452783130c62 0xe8c12d888d062a 0x32b40fe8593073e 0x222c44287f3110e))) (q (q (w 0x1aec41e88810fce 0x234438e875b0ea2 0x1d9c4cc870b0e5a 0x2624166801484b7) (w 0x25412380d10476 0x1de403f824507e2 0x1aec02a8671107e 0x9a62c386990e3a)) (q (w 0xa0e3c385b70f91 0xc4451b8b4905e1 0xa0c0fe80d10ee2 0x19a434c871d0d76) (w 0x424134428d8b0e 0xec4612828d0316 0x97c022800301fe 0x42642880db04b6)))) (q (q (q (w 0x6440c5813b1a01 0xa3409d82748317 0x42400280ff0316 0x96c12f8567008a) (w 0x4c06d85870d32 0x62e73680828213 0x39c02281c91159 0x39b402a86ff035e)) (q (w 0x384c443419181b6 0x1cb441e88710fe6 0x21ec40e41c98e16 0x2c3212dc0ef19ee) (w 0x159c23e8a7b0192 0x161c34c81c90322 0x36c08481af01ce 0x14245e740c98026))) (q (q (w 0x52c73a89e881b7 0x31c737410981de 0x40c239846b02ea 0x702055c0ab1592) (w 0x293413b40c79cda 0x136c1aa804101ce 0x1dd4425414b9b66 0x136c41d814b12ea)) (q (w 0x52c01041919b66 0x64420080410ad2 0x8638e86bb0eb6 0xb4c11f8bb90f5d) (w 0x16242658775014e 0x32544ba83d107a6 0x136c00980210a36 0x1c74063875b162e))))) (q (q (q (q (w 0x15140288db30346 0x8606480010802 0xe4c018835501cd 0x212443e81810f9a) (w 0x19a437f80c70042 0x1c742c380550eb6 0x151402881a309b6 0x3246d980010802)) (q (w 0x1c7403987b68043 0x440f80b90782 0x27a402e827080e7 0x150c13685410536) (w 0x29e09d8cf7154a 0x29a0a5c851150d 0x7f44db40a789f2 0x29bc3cc876f0616))) (q (q (w 0x1e6c0738447059e 0x13dc0a5827707ba 0x8403980a710a2 0x1aec00980c9082e) (w 0xb4c18f414b8e3a 0x52c4ba85890996 0x1cc00980a70042 0x57a0a5c0c9082e)) (q (w 0x1e2c00980a7048a 0x84039814b1092 0x1512039c0c9082e 0x15043ad8b7d12be) (w 0x144412871d0f6e 0x440f80b91066 0x1de44b989968297 0x1c7435d839682bf)))) (q (q (q (w 0xb54611876e8303 0x1c7435d818105a6 0x24e41ea8a7c8323 0x1d040ed83e708e6) (w 0x841d5815f0322 0x15437a871d0d76 0x3240a581af01ce 0xb420e0c0730026)) (q (w 0x20ec421884500fe 0x3443b741c98ef2 0xa340fe80ef047f 0x7040e48283015e) (w 0x4c01081af01ce 0x161c34c80c90296 0x91401e407380e6 0xf63bc815f00fe))) (q (q (w 0x3443be81290ee1 0x159a064c5870d32 0x1cc01085870d32 0x1b413240218026) (w 0x55414d813b1a02 0x412d803480db 0x39b46cd8a9a80e7 0x1cc0a5c0f704ca)) (q (w 0x4010803519ee 0x29f41b68ea080e7 0x35c0ae41558a6a 0x5bc02a86f502aa) (w 0x29c1d58cf7001a 0x4010803500e6 0x39b46cd8712814f 0x29c3d681890f16)))))) (q (q (q (q (q (w 0xd467b80730756 0x892039c0010042 0x1640988e6d1176 0xd45558d01103a) (w 0x164065888b0002 0x2aac7368d01103a 0x8400080350262 0x1d7443f40a780e6)) (q (w 0x10426d897513ea 0x49c02c80891b66 0x5bc20b8d01103a 0x1cc0008021006a) (w 0x342c48e4041814e 0x25d464a875d1cea 0x100426d80671d12 0x401a800d1b66))) (q (q (w 0x1cc01080410582 0x105c1604041814e 0x39b40ba8b4300cf 0x32e000803501fe) (w 0x19a43d684170061 0x161c0bf875b0dfe 0x3cc3e6871d00aa 0x1cc05380cb0082)) (q (w 0x2cdc3d340218042 0xf143d340318ede 0x99c02a40418f3e 0x1fc1f88aee80e7) (w 0xec078877708de 0x29e000882701ce 0x338c3bb843502e9 0x14414c8827014e)))) (q (q (q (w 0x1c2c370882d02b2 0x55600980010042 0x164c1dd82190995 0x20bc5b18cad0442) (w 0x34c3ff820b156e 0x1c1c39681550f2e 0x17fc38e870b0d76 0x20a43ea881f031a)) (q (w 0x40108299104e 0x2b2c05341558026 0x5b2053c00100a2 0x1b84142830f19c6) (w 0x1c2c04a84cb0d32 0x1ddc12280a70b0e 0x209c40f818d19ba 0x4c00080210532))) (q (q (w 0xfc41f140a782aa 0x11bc3bb836500fe 0x209c073803b0202 0x27fa0acc00100a2) (w 0x116423f80bd0276 0x14053879702b2 0x441381550006 0x29e00980210532)) (q (w 0x55667b81031031 0x1e4c374847f0b5d 0x5b60d5880a82b3 0x1fc1f883bf0061) (w 0x1c1c0ac8d9b02da 0x39c38586e10e3a 0x5b603f80a28063 0x1fa42d78d9b0356))))) (q (q (q (q (w 0x206406b8031110a 0x6dc0aa80e719ee 0x29c0108299031a 0xdcc3be40318026) (w 0x3a20aac7850356 0x572074c15500fe 0x29c67b803101fe 0xdb4086808e8063)) (q (w 0xdd43cc884506e6 0x1bd43bc883b1086 0x7543e4408f80aa 0x20bc0da85c2814f) (w 0x175c2be8835156e 0x209430e861f0632 0x14441487d500de 0x1d9c4cc870b0e5a))) (q (q (w 0x1edc1888589057a 0xd4010881f0062 0x1512086c0010026 0x1ddc08688270802) (w 0x1edc18884cb048a 0x440f803500a2 0x9ea086c0130062 0x2b0430e8ae70526)) (q (w 0x136456989e482bb 0x24e04988e28313 0x93c3578ab50b91 0x25d42c482bd056a) (w 0x133411e8093158a 0x2814093846f080a 0x206442388e5005e 0xc408180fd10f6)))) (q (q (q (w 0x843b38999021a 0x2894118899a805f 0x36540c482bd073e 0x15cc20d8b9f028e) (w 0xdb4551856b0372 0x23444218ab5108a 0x38ea049c0e70e16 0xae46ca81bd01de)) (q (w 0x1f0c05387c681fb 0x1cb438e86bb146e 0x224c2c240a78e16 0x226420984390102) (w 0x2061b689a306a2 0x90c12082550cc1 0x228c2ae84cb0e2a 0x20444789790f8e))) (q (q (w 0xfb4268839f170a 0x14e43b484db077a 0x66402a86f50dc2 0x11cc073870b11a2) (w 0x22143f98d3e8103 0x3f40dc8081028f 0x24c05382bd02ba 0x23442ff86230332)) (q (w 0x2212040c0e70e16 0x1e9c0ca88a9031e 0x35c077824f0b5e 0x24e15e82b90566) (w 0x22a44578cf31131 0x1f1c1b68aa081fb 0x62445e81468313 0x66404981b901fa))))))) (q (q (q (q (q (q (w 0x90415e815d08e6 0x25d426585890486 0x1c1c01780e70102 0x266438588d10e3a) (w 0xc4009810d0ece 0x35c039402f8042 0x2060ae82b908e6 0x29c5648e69078d)) (q (w 0x1aec2ff82bd05ba 0x1c2c46881990e3a 0x274357409381ce 0x35c18882b5049e) (w 0x6e456480730312 0x19a40ae808108e6 0x188c4ba409d8b0e 0x27415e80930b12))) (q (q (w 0xc401781af01ce 0xbe08680210026 0x24e01784190041 0x35c6d9828d011d) (w 0x12a425680730286 0x6bc073802f08e6 0xc40098093021a 0x29c047409d8042)) (q (w 0x5741b782bd05ba 0x17fc3118199013a 0x39c38588d1005e 0xc4049810d035e) (w 0x39b4146402f8042 0x186c2b9868d03f6 0xad412782390bae 0x11cc0dc807301ae)))) (q (q (q (w 0x162415e815d0102 0x6bc073802f12ea 0xc438588d10126 0xbe08680210026) (w 0x296c0bf809f0e1d 0x1bd406b80410582 0x22ec06580551032 0x5bc0c6814f0832)) (q (w 0xc4010810d005e 0x4ec03c82a28043 0x544c4402f8042 0x344186823b02d6) (w 0x1fc122824707e2 0x20cc41487771476 0x1a6438e866f0d76 0x131c1f240158b0e))) (q (q (w 0xbf40858411097e 0x39c49e836d0fee 0x1bd429180150076 0x1c2c02a87070dc2) (w 0x1f5440f88250e3a 0x441388331052 0x20d41b680ea802b 0x15c01780e7127a)) (q (w 0x4c0108015097a 0x560008833104e 0x90c12082cd03e9 0xc4453a85890a72) (w 0x24f43b483ed005f 0x4c41487d500ae 0x543db8833104e 0xc60108001103e))))) (q (q (q (q (w 0x1f5440f806f1049 0x1edc01880011052 0x560008827002a 0x1edc18884170819) (w 0x207c41680150172 0x24d407340318002 0x98c09f80ad016a 0x1bd410681dd059a)) (q (w 0x15426585890d5e 0xc441281290256 0x5405c87b70622 0x207c4148833105a) (w 0x117a00ac0210002 0x39c02a86f5141e 0x3b4c22a8405197a 0x4ec68080210a06))) (q (q (w 0x40c19a4031802a 0x15c11680e680af 0x1aec07d80210276 0x8402b8cbd0e3a) (w 0xc400a813b1a02 0x112c12b8a868063 0x14642128c03103a 0x15e01080150206)) (q (w 0x11f465e82590acd 0x74c53a406f81ce 0x33bc01e82510622 0x1aec2c380210002) (w 0xbc3ee40798e3a 0x4d41408165005f 0x2eb2040c71d0ea2 0x28dc069858f0622)))) (q (q (q (w 0x21243d68e310f9a 0x9640cc83ed0102 0x1bc09a876900f2 0x1d4435d80e70002) (w 0x161c33486990e3a 0x15c009870b11a2 0x1be01080150062 0xc440fe811f0b1d)) (q (w 0x220441e87c1110e 0xc4000801300de 0x391a037c0210b0e 0x14e41f68199005e) (w 0x32f44b98937026a 0x1c1c073852104b2 0x1c2c468871d0ea2 0x422017c9750b12))) (q (q (w 0x4f43d0807999ba 0x222c41e87c10efe 0x4c2658245005e 0x1c7435d806f12ea) (w 0xbe02b8031002a 0xaf40e589970f0d 0x399415c82bb0b96 0x11400382d9039a)) (q (w 0x15442b3803d0ee6 0x1aec2f880131a32 0x1cb42c386990e3a 0x8401781ef0e16) (w 0xc601d80150206 0xf474082bd0301 0x1c7435d85870026 0x7f406840578076)))))) (q (q (q (q (q (w 0x4c443883d0efe 0x1a6401d80570062 0x2aa018c0150b0e 0x320202bce6d0106) (w 0x101406680451686 0x169c239846b08de 0x40c02a86ff00ae 0xc4408c89fc80df)) (q (w 0x20f43e083c702c6 0x1aec017803100de 0x11a2018c0150e3a 0x346461681cb039a) (w 0x136c15e82510392 0x1fdc23180031cda 0x1cb438e8707008a 0x15444c980e70e16))) (q (q (w 0x54017801319ee 0x159a037c0310042 0x4c03788490316 0x542c38699005e) (w 0x60415e89d280df 0x20c0018e6d0026 0x1c1c017806f02a6 0xc401080150e3a)) (q (w 0x169c23e86ce80df 0x1a64017806f00ae 0xc407380150b0e 0x1dfc0b680128063) (w 0x15e0188015018e 0xaf435788e90f41 0xf1c0b18311027a 0x222c41e80570f82)))) (q (q (q (w 0x5438e86bb0062 0x7f411f402f805e 0x159c0af8277015e 0x1c742c386bb0d32) (w 0x4c20b81a30132 0x76a018c02f002a 0x64402bc7410366 0x4c063856702be)) (q (w 0x1a6438e86bb0756 0x1be00a802f0b0e 0x50c042835b0149 0x10041b789e91326) (w 0x24347368e6f1b66 0x7f406440818042 0x1aec2c3803d0506 0x207425b403d8e3a))) (q (q (w 0x2044f48c93010a 0x7bc45d8545162e 0xf47368db30802 0x1544018806f0026) (w 0x560108015005e 0x1de41d284e113cd 0xbe41d88451096 0xc64ba89ef11f5)) (q (w 0x401a8e7500d9 0x1e4555403d802a 0x5401a803d0262 0x68c033403d8002) (w 0x5401a803d0132 0x28f4072403d8002 0xaec12780690146 0x4dc03e89e9004e))))) (q (q (q (q (w 0x3bc680881d024e 0xd40638cf701ee 0x19e00a80130002 0x207402c8a9f13d1) (w 0x2aac736806d9a02 0x5401a80670262 0x178447540678002 0x90412282630ede)) (q (w 0x56c05883410486 0x159c46582971232 0x161c3a8875b0d32 0x401a816f0e3a) (w 0x1124189801903fa 0x4c0638057012e 0x5401a80670756 0xb0200cc0210002))) (q (q (w 0x22ec0408ea901de 0xd403380190aa2 0x15e01e8001002a 0x34200806d1d11) (w 0x325400080350196 0xf400a801900ae 0x164044403d80ce 0xb040778d0102f2)) (q (w 0x64065803d00af 0x400a803500ce 0x3840458834802b 0x20a440f8b630aa2) (w 0x540098001006a 0xa3c1bd40198042 0x16542a488ab11ba 0xfcc1938693106a)))) (q (q (q (w 0xd440f8021002a 0xf6000882f074a 0x1661a383e108b9 0x20940098b630079) (w 0x6600088270032 0xc442c3811f14e9 0x207c010801316c6 0x1edc41380351052)) (q (w 0x1dda00cc0010032 0xd41ae801303d2 0x6414c87b70622 0xf6000881f002a) (w 0x2094095831104c1 0xa643db881f007a 0x441780150032 0x10944448e5c8033))) (q (q (w 0x339c4d1403d8206 0x1e6473488431936 0x15437a80e7107a 0xfe416d858080cf) (w 0x562036c9850a06 0x39b46cd817501ae 0x844454406f9a02 0xa5c71980e080f3)) (q (w 0x1bc03c83131846 0x2784009818d0002 0x1c743ad86bb01ce 0x4ec680806d00ce) (w 0x5400c8551007a 0x4bc443406f8042 0x1b4037888d1102 0x409d8d0100ce)))))))) (q (q (q (q (q (q (q (w 0x154401e8013031a 0x1b601080150032 0x133420582dd00cd 0xf4538881709fe) (w 0x8400a80190aa2 0x2f140b9406780da 0x22f40be81dd0482 0x212c2c484cb09de)) (q (w 0x20f43dc806712ea 0x4c0c687d9107e 0x1aec2a8803d01ce 0x6438e875b0e0e) (w 0x19e03680150042 0xf1c51b8e6b0a71 0x13fc20582bd05ba 0xf40c68a7109b6))) (q (q (w 0x6438e86bb0aa2 0x19c03680150042 0x227c72f84de807b 0x540c680210002) (w 0x221c18c87c880df 0x1bc14b80e103fa 0x162426582bd0482 0x1b4033803d12ea)) (q (w 0x438e85870eb6 0x540108013031a 0x85401d802e807b 0x8400a803d031a) (w 0x366c3ed402f907a 0xbc07381c91cda 0xbe00c8cf7007a 0x1df43bf83f30f19)))) (q (q (q (w 0xec06281fd01a2 0x1a6401e818d042a 0x5401080130b0e 0x1b606e881680cf) (w 0x33dc01e84c30d2d 0xa5c070406f8032 0x20638e875b0626 0x7f4040806f1119)) (q (w 0xbc033806d018a 0xf40c680010aa2 0x4c67b8021002a 0xd3428f402f8032) (w 0x20ec564884b0b12 0xf400a818d107a 0x39a2033c02f12ea 0x11cc10a85e915b2))) (q (q (w 0x63441e8ac900ce 0x5400c802f007a 0x1e2451440678042 0x8542f4871b0aa2) (w 0x6400a80210402 0x31414b812e80df 0x19c03789750062 0x1c742c3875b0cd2)) (q (w 0x84000802f0026 0xbe01e8015031a 0x19a40fe878104fd 0xa0c0ee8241048a) (w 0xc62c484cb0b0e 0xf600a8419005d 0xaf412280430ef1 0x6402485890996))))) (q (q (q (q (w 0x1bc4ba80210026 0x540178299007a 0xc415e80428093 0x14c3f640318b12) (w 0x15c2008043162e 0x124018800d0196 0x4c00c80010aa2 0xf403789750042)) (q (w 0x600a802f0532 0x9ac000401585d2 0x8635a80008033 0x2017c14d0001) (w 0x4e400040318292 0x10e0a28000807b 0x2024c3010001 0xc1c0004053860a))) (q (q (w 0x1be184800080cf 0x2040c26f0001 0xcb400040838406 0x23e19580008117) (w 0x2049c9450001 0x1c14000409792ae 0x27e5ec8000813b 0x2051c6290001)) (q (w 0x21ac00040a590b2 0x2ae2cd8000814f 0x2056cc450001 0x203c00040af97e2) (w 0x2d619980008163 0x2015c02b0001 0x256400040c591a6 0x3263328000818f)))) (q (q (q (w 0x2065cc870001 0x363c00040cd9d86 0x3864e8800081bb 0x2072c6170001) (w 0x1d8c00040e79632 0x3ee50e800081d7 0x207ec9cb0001 0xda400041098e4e)) (q (w 0x43649880008217 0x208cc7430001 0x1d4000411f9566 0x4a616f800080eb) (w 0x201fc03f0001 0x1c24000412b8a4a 0x4d65468000825f 0x209bc5b10001))) (q (q (w 0x2fc000402d805a 0x4e61948000817f 0x209dcdc90001 0x193c00040c38186) (w 0x51675e8000827b 0x20a3cc4d0001 0x2c1c000405f80be 0x53623380008293)) (q (w 0x20a7ce9f0001 0x2fe40004153869e 0x56e4a8800082b3 0x20aec4d30001) (w 0x1c4000415f874e 0x1c600a87168003 0x168a00ac01502a1 0x1094214883114ce)))))) (q (q (q (q (q (w 0x17f43c483ae82a3 0x20c4459842502a2 0x1e603c888c82a3 0x58e43e82c708c5) (w 0x5962ad855912ed 0x217a0b5c25110d1 0x25a0b6c77d046e 0x33609380cd0a0e)) (q (w 0x21a442f81410f79 0x15ac30088a482e7 0x152c468840f06e6 0x1544443870b0186) (w 0x2184442836d10e2 0x52e0a58aaa82ff 0x1ba205ec47f0179 0x2f402041818306))) (q (q (w 0x25c6af83928083 0x10c018803d024e 0x1e7c66e877c8307 0x60c484418987e2) (w 0x13cc21184d48317 0x20d419188f0831b 0x18b40c8c0b90f6e 0x68e19c8052832b)) (q (w 0x6ae4fa86df1855 0x21fc3df8a011511 0x15437f81ab035f 0x84a0d9c5870d8a) (w 0x12ec35f83790fbe 0x1bfc26d81430726 0x88c48441b580aa 0x60461341b7812e)))) (q (q (q (w 0xa920dec0d701fe 0x6ea0e0c253057e 0x24cc34a81df03ee 0x12e02588988377) (w 0x1d1451281e10855 0x38a44cc801b0466 0x12c0fb87670e32 0x161c35581c30382)) (q (w 0x97400e84f48037 0x6ec16388e70552 0x70400d823b179e 0x7fc2c386ab0d32) (w 0x1c64714837f0096 0x6e0e188990ece 0xd1a00ec02b0571 0x16e2015c2cd0636))) (q (q (w 0x2a741a341bb8b42 0x6141208243031e 0x50c4ea8346830b 0x11ac08282bd055a) (w 0x2fc10b8343003a 0x73c0d68624803b 0x22d2082c1290d1a 0x63e445887d0bea)) (q (w 0x2220e0c19d025d 0x7260bb8175004a 0x72e0bb80850195 0xbc63c895302f1) (w 0x6c410341cf8062 0x6c6073812f04f2 0x221a0e9c08702ed 0x1bfc0c141d59392))))) (q (q (q (q (w 0x4c4555805519ba 0x60e0b7802f007a 0x52e59d8d010295 0x4bc0e0805b02ed) (w 0x70c35580648383 0x2a5c37483430b0e 0x1e144e4878680cb 0x76e2e98133048a)) (q (w 0x13120eec9db0381 0xdcc20784e10b32 0x1e7c3d780e307da 0x25a43c887970f4e) (w 0x1bfc37a80bd0082 0x1ea2020c0550e1a 0x38e3cb87a71392 0x2f441380df044d))) (q (q (w 0x22120efc04701c6 0x2ac020882703aa 0x266436e81df049e 0x2c402381dd0ece) (w 0x70400480a90126 0xc0d840418026 0x2772020c041000a 0x30742dc40a99a02)) (q (w 0x55c4c3863911da 0xa7c08188e5138a 0x114427886c8157 0x1624169888a808b) (w 0xfc65e80450f42 0x5ec0a380d701de 0x22c05580c9040a 0x32c02f80010616)))) (q (q (q (w 0x6020881113b6 0x222c44682350f41 0x3bc01f8cbd008a 0x5ec185814701ae) (w 0x2794064805f00c6 0x20444ed8c7f13fe 0xd0a000c0410002 0x12c43340458206)) (q (w 0x1cc0f987df10d2 0x266436e80d702b2 0x2182025c1b90ece 0x93c08c82390b4e) (w 0x5ec513808500b6 0x4a430d85d70096 0x15fc56082db08e6 0x222a025c10b0c46))) (q (q (w 0x12c07a805f82fe 0x4c08480cb008a 0x57410e83b68097 0x22e0a981290116) (w 0x1e143be86570ef5 0x1d9c4cc816b07e2 0x129c1f3808b00be 0x9c08b80550dc6)) (q (w 0x5ec127807d0052 0xc07f817101ce 0x102025c1090096 0x20c037408b98fe) (w 0x3e401f81bd0016 0x1dea01fc0550dea 0x53c04280e9012a 0xfc51582dd02f6))))))) (q (q (q (q (q (q (w 0xaf416b82db0b0e 0x40258013020a 0x277201fc08b0082 0x32f44f48d0d147e) (w 0x1bd406b80ef01f2 0xfc0ba80550e1a 0x104000804b0116 0x9140aa877a807f)) (q (w 0x4a426782bd144a 0x15438680a8810b 0x9c08b808500be 0x3fc0b8817b0052) (w 0x4025803f000a 0x218a000c0130082 0x2b443904029848a 0x25c6af80550dfe))) (q (q (w 0xf401fc031024e 0x1efa020c02f0086 0x118c1fb404b8692 0x32f41e080b7038a) (w 0x11c02a86f50ece 0x7640b6887c80bf 0x47c25884db13ea 0x17c66e8a3b0616)) (q (w 0xa742c386c5002e 0x17e02a86ff008e 0x1e4400dc54b0035 0x2163d187a90f4e) (w 0x28c42588061138d 0x214540830b023e 0x20ba030c623002e 0x22e3db88250282)))) (q (q (q (w 0x18447c844d000d 0x22c4134061802e 0x93c6b582a48117 0x1624185811f0d5a) (w 0x161c35583c1010a 0xa441c640978c46 0x3f407d88ef035a 0x169c1858473023e)) (q (w 0xf404b8cdd1476 0x40401785870d8a 0x221204bc031040e 0x1f9c44088870036) (w 0x188c0308017012e 0x1bfc04580410086 0x49c017803d00aa 0x3b7435f804a8037))) (q (q (w 0x1860b287671332 0x11cc030840515a9 0x26444ef81d90a72 0x15437f80410036) (w 0x6e093802f007a 0x2f3c11983b90a11 0x1b142c488f1057e 0x27d443b40618b0e)) (q (w 0x12c42b984db1c02 0xc2c08f80fb0c3e 0x11cc23d847500c2 0x38c66e81db0b4e) (w 0x1d9c38c80bd0332 0x17c00b87010e52 0x1d9c4cc86dd0116 0x38c66e81db03e6))))) (q (q (q (q (w 0x1ca402381ed017a 0x17e02a86ff0e02 0x26444ef81ab0095 0x1b740f6819900be) (w 0x1c644cc801b008e 0x10402a87670dfe 0x10c01e81270026 0x73a00dc001005e)) (q (w 0x6c00081030086 0x10c018818a8083 0x11fc0c4404b805e 0x132422e817313ea) (w 0x15438686ff03b2 0xdc12580a080bf 0xf9c29685a7010e 0x15437f8173024a))) (q (q (w 0x221c0f58860806f 0x1fe403d803680c3 0x4ec0a9820702be 0x17c26d806113ee) (w 0x10402a86ff0096 0xf401881270036 0x27fa000c001005e 0x4ba00dc9db0192)) (q (w 0x162c096404180b6 0x27241a5404b82de 0x12c51f81810126 0x35c0b7800d006a) (w 0x5d40bb802500fa 0x1bd400d80730296 0x5dc06b806900aa 0x5bc006801302ea)))) (q (q (q (w 0x600081830002 0x1f5c57e858b0dd1 0x10602081b08097 0xcba02fc19d00dd) (w 0x1f4c2be824d038e 0x12641cc819306b2 0xaa2030c00106aa 0x174c26080698a2e)) (q (w 0x1c0436286ab0e52 0xe1403083c10b0e 0x7cc041806301ae 0xd54020812f02f6) (w 0x41c480130196 0x6740d481a280c3 0x1e32039ca3f034e 0x1ee04a858905f2))) (q (q (w 0xfd40df8083857a 0x126446683d9159a 0x18403980130002 0x25e1e0807a810f) (w 0x1840098073010e 0x1082030c0010492 0x2fdc12281911266 0x1ce2c386c500f6)) (q (w 0x184083804102f5 0x5d406080e680c3 0x112030c0610012 0x40c4aa805d070a) (w 0x28d2022c8e50162 0xbea043c499062e 0x161c03d81d705a6 0x1f463e8045010e)))))) (q (q (q (q (q (w 0x40c47280b10292 0x59c03340458712 0x53c0ce819b0222 0x6ec115406780c2) (w 0x259c2bf81e30452 0x1f616d8129055e 0x1b2c221808d0a7d 0x21e2de84f70a7a)) (q (w 0x21b43bd81f90f39 0x93c01484ca811b 0x16c029806f0616 0x2340b080d702f6) (w 0x1bd44cc85b3010e 0x42c03e80550ece 0xa60008a3f0026 0x414c80830209))) (q (q (w 0xb4c3c540878026 0x1ec29b82450ede 0x28638e87510702 0x1ebc45a8cf300d5) (w 0x6940bd80a101ae 0x1632035c08d0036 0x52403d80a18142 0x234035816101ae)) (q (w 0xa404380550dea 0x1840228067147e 0x18459d80130002 0x74c00181c88053) (w 0x24c02040038052 0xe0018d0102ee 0x20943cf82c910f9 0x28fc5fe80e68053)))) (q (q (q (w 0x1160ba8177004a 0x30a4000829900ad 0x1140bb80250112 0x584001800d02ea) (w 0x5d4006801b01ae 0x5bc02a86f502ee 0x340402040038006 0x9404480090006)) (q (w 0xe022817502ee 0x260b781ab14b5 0x151402381b300a1 0x246d98401080e) (w 0x325409380550dfe 0x247200dc03d005e 0x39b4012c721019a 0xc4000844f0036))) (q (q (w 0x242200dc0030086 0x10639080650096 0x11600081010fa1 0x130416280df00d1) (w 0x114023829d010a 0x6c16086230082 0x161c35586c5007a 0xbc02180550dfe)) (q (w 0x4c00181270062 0x13041c480468083 0x2fdc12281950366 0x161c362804100f6) (w 0x4c01781270002 0xc01e801b0582 0x3c088842c8083 0x2d40a9819b0f26))))) (q (q (q (q (w 0xc4000807d017e 0x6c00980030086 0xc401240458082 0xc02280258086) (w 0x21a408e88668097 0x21e408e887680a3 0x6e42b980510356 0xaf40948e810c4a)) (q (w 0x53402a807b0dfe 0x12c01e802f024e 0x6c1608041008a 0x6e0098003007a) (w 0x11c014892713e9 0xa473681b68053 0x49c1aa80550dfe 0xc01780430062))) (q (q (w 0x332014c0010036 0x136c74489df1472 0x36cc200897f192a 0x15437f80090b12) (w 0xbc01e81270782 0xc40008029030e 0x2600d80030086 0x5c08f84db0961)) (q (w 0x1df43bb830b15a2 0x1bfc04a85890f0e 0x10c09383c100aa 0xb0400d8013005e) (w 0xa6001803d0012 0x66c00781110129 0x10c0188013033e 0x3e001803d0582)))) (q (q (q (w 0x1e2c3be81b5059d 0x1b7400081270ede 0xc01787671332 0x14242ed887c8083) (w 0xa241f783eb036a 0x8ec253820f0c7e 0x8e403f80d10bae 0xaf418582b1049e)) (q (w 0x104122809511e2 0x266400e808d0dba 0x1d9c37186c50d32 0x7342d980550b0e) (w 0x3c00880ff02be 0x401480bf040e 0xbc0218031024e 0x24160801b0026))) (q (q (w 0x25a007c003007a 0x28404640118582 0xb0403d82bd1d02 0x24007803d0022) (w 0x2600180130036 0x3b40bc801f1c05 0xc8c4c78194801f 0x1ec51d83a90676)) (q (w 0x2ea008c5870d8a 0x48c08d82b1094a 0x2425683828037 0x16cc117401d8002) (w 0x2400e80010706 0xc40668720803b 0x1bfc4ef800f0086 0x1504645805509b6))))))))) (q (q (q (q (q (q (q (w 0xbc01e8127095a 0x7400080090006 0x5bc0d583fc801f 0x9466e80110053) (w 0xf409380550dfe 0x33740124011805e 0x1ec37f80288083 0x9c00d82bd00aa)) (q (w 0x20740208089003e 0x74007801101de 0x49c00080130012 0xc017803d0062) (w 0x223c0c288a88003 0x1e5c0c288348007 0x1eda004c829104e 0x3e41a80b91512))) (q (q (w 0x12d45e8813907f1 0xc8400a40118bd2 0xb142c1401b9502 0xd8400280ea803b) (w 0x2aac07b803d147e 0x8ac3f140058002 0x42f48395158a 0xbc21285bc803f)) (q (w 0x51c67d812a804f 0xa60008081005e 0xbc35c86c714fd 0x1161d086c88083) (w 0x3640cb835f00e1 0x1140e182a9054a 0x10b40698a810482 0x400982c511b6)))) (q (q (q (w 0x1c642c386ab001a 0xfb405940458ece 0x13f42fa8a831516 0x1ea43cf817d074a) (w 0x1bfc02287a30f5e 0x438e80550e0e 0x199a022c00d08b2 0x11cc2eb86f914b2)) (q (w 0x2a2414383d70d76 0x1a3a025c4e1001a 0xd142eb83b501b6 0x11cc244848d0c3a) (w 0x26c01c4051801a 0xaf416580511222 0xec3db83230096 0xe9427089e70eee))) (q (q (w 0x20bc3cb8835104a 0x4c02287d51052 0x854020800d0aa2 0xb1400d40398002) (w 0x1e844138c31111a 0x400987e71102 0x3410a80390037 0x1c1c02c40398002)) (q (w 0x27b437b86ed0d8a 0xb8c202850108e6 0x11c0088817057a 0x1c1c0cb80028023) (w 0x236c34d85af0d76 0x11fc06f82c50e3a 0x11d413e80148007 0x33c2b7817d03ce))))) (q (q (q (q (w 0x70c38686990e32 0x1542c3876706da 0x1e443d787a90f4e 0x4c00080030f46) (w 0x20d423f83768007 0xc4148797105a 0x11c03a85510022 0xe0008039000a)) (q (w 0x209c61880df0039 0xe402380030f42 0x248c53f40038026 0x5a2008c02f015a) (w 0x93c2e5869b01ae 0x190431f811f0b42 0x5600080170ee6 0x440f78551008a))) (q (q (w 0x400685890616 0x242478c16803b 0x743ea87971066 0x1c7438386bb144a) (w 0x1624185801103de 0x260008013001a 0x2441380150035 0x1624185801103de)) (q (w 0xf04000800d0aa2 0x147445440098006 0x1104315828b0332 0x26743fb8241077a) (w 0x289400d8a7b0d82 0x1c74383818f0b12 0x6e00987670e32 0x142c4830b0219)))) (q (q (q (w 0x30c200ec0030782 0x1a6c15283cd08c6 0x1aac185811f049e 0x4c00b85870b12) (w 0x118c00d40398036 0x7401c88271066 0x240238cbd000a 0x5d2001c0030782)) (q (w 0xf0a002c1d3020e 0xb145fb87a7048a 0x276c1b0801f00f6 0x2641ae802f0026) (w 0x14dc41a40098006 0x1edc3bb8245003e 0xc1ae80990012 0xbc00989db06c2))) (q (q (w 0x30a402e815a8013 0xcbc25b83570762 0x63401384f7070a 0x1ea00dc001005e) (w 0x154400d8151000a 0xd8400483c10132 0xc000802f13b6 0x3a6c05740058026)) (q (w 0x13a004c30b12fe 0xf4430885b90b4a 0x1e2422985450fda 0x15446d98401027e) (w 0x2fda00dc00100ea 0xb04039807b00fe 0x4c14c801f0036 0x5200ec0050006)))))) (q (q (q (q (q (w 0x10b42c487770616 0x4c1c481ef06aa 0x154400e83c1000a 0x299200ac0030002) (w 0x93c34d82a501be 0x1aac0098017023e 0xf6c5e3401f8b0e 0xac1a883c909b6)) (q (w 0x209441683a5059e 0x20bc3cb88330f6e 0x37400f87d51052 0x162435d86ff0616) (w 0x11c38e8055144a 0xf040028013002a 0x136c0044015803a 0x3740d7807b1b66))) (q (q (w 0x1aec37f830b001e 0x5438e80550b12 0xc1e080050026 0x14143f64009803a) (w 0xb043608db30bae 0xe0c0a2847301e6 0x154400e83c1000a 0x2400680030002)) (q (w 0x32542008e88801f 0x28a00ac00d0582 0x37404783611666 0x3c00a803d013e) (w 0xc002801d0012 0x87c10d40038002 0x15440f282e6800b 0x204081809d056a)))) (q (q (q (w 0x135a004c0010006 0x51c09a80630e76 0x30c052802f0052 0x2040048551018a) (w 0x2eda004c0010006 0xb406285ed0c2a 0xad4021819b0aa2 0x4f408180e7013a)) (q (w 0x4d2007c0010102 0x2040178147000a 0x30a002c0030002 0x2400780050aa2) (w 0x25aa001c0010006 0x205c13984af0afa 0x35aa002c0030002 0x198c34d82ab058e))) (q (q (w 0x28fc07540098ece 0x6844c9400f804a 0x4018802f0042 0x76010805e802b) (w 0x16000800500d9 0x40178d0b01d5 0x72a00fc00319ba 0x24c66e8145007e)) (q (w 0x4007801f0006 0x1ea00fc00319ba 0x31c00240259ba2 0x1600082150bd2) (w 0x187c0908023071d 0xcc23780d50106 0x3c407284a114e6 0x29c009801f0006))))) (q (q (q (q (w 0x8e2a880050002 0x11cc4b189a31109 0x282c20285cb0c3a 0x1d9c378802f01c2) (w 0x30fc6718770804f 0x175c31886c90646 0x9c1b589910fda 0xaf449f86e10122)) (q (w 0xc03d87010e16 0x11c00080a70026 0x1544002802300f2 0x8240f84005803e) (w 0xb842bf861f0226 0xc2c04781d10016 0x3740e4817502ee 0x40538005007a))) (q (q (w 0x162a8801f0006 0x47c2d085cb02d1 0x271c0f7813b0c82 0x1b1451d830b0022) (w 0x407887730b0e 0x1544009801f0006 0x1e2a005c145000a 0x34419d877f08c6)) (q (w 0x28ec38589250266 0x4600985870d8a 0x58c01b845b1465 0x1dc08a816b0b4e) (w 0x8400b8009000e 0xc412780190116 0x2b40298049024e 0x28ec185801103e6)))) (q (q (q (w 0x1c042c389610d8a 0x40a2800b008e 0x1e0028013003e 0x2644012897b1281) (w 0xc072815100f6 0x1400385510026 0x1f02004c001003e 0xc2c19180dd0a42)) (q (w 0x2402380791476 0x161c38e86c50e0e 0x7c0098005000e 0x1bc1278648800b) (w 0x7240bb80d700b6 0xd401e81c302ea 0x7c002812d0262 0x129413640058026))) (q (q (w 0x144c083830286 0x6c04140078006 0x105c1d5801316f2 0x337400740098006) (w 0x652005c0030002 0x1fc364897f0b16 0x2c0128a3b048a 0x11c2c386c50012)) (q (w 0x4c20b83ab027e 0x1c00180050002 0x5451f801c8013 0xc049800119ba) (w 0x2f54381400b801a 0xf9c2a28b17095a 0xeac2a8843d009a 0x4003800b082e))))))) (q (w 0x3400180050126 0x4dc40e40058012 0x43c018804313d2 0x1404080ef0256) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h56 h59 h61 h79 h80 h95 h96 h97 h119 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4015,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u120 Z2057 120),Z3085⟩,⟨⟨(R u39 Z316 39),Z4133,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u18 Z1293 18),Z2231,Z3491⟩,⟨(R u79 Z556 79),(R (R Z1495 u95 95) u125 125),Z2364,Z3741⟩,⟨Z790,(R u34 Z1810 34),Z2693,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2094,(R Z3123 u128 128)⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,Z1343,Z2259,Z3572⟩,⟨Z615,(R u32 Z1515 32),(R u63 Z2388 63),Z3795⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1854 39),(R u120 Z2793 120),Z3931⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1184 32),(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1397,Z2283,Z3617⟩,⟨Z653,(R u32 Z1623 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3837⟩,⟨Z934,(R u34 Z1918 34),Z2932,Z3952⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4115,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1256,(R Z2195 u59 59),Z3328⟩,⟨Z528,Z1440,Z2332,Z3684⟩,⟨Z706,(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u18 Z985 18),(R (R u39 Z1982 39) u55 55),Z2978,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1075 u87 87) u117 117),Z2067,(R Z3092 u59 59)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4138,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u18 Z1303 18),Z2236,Z3498⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2369,Z3759⟩,⟨(R u32 Z794 32),Z1824,Z2710,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),Z2106,Z3194⟩,⟨⟨Z406,(R Z4157 u115 115),Z406,Z406⟩,(R (R Z1366 u31 31) u59 59),Z2266,Z3578⟩,⟨Z625,Z1533,(R u63 (R u39 Z2399 39) 63),Z3803⟩,⟨(R u82 Z903 82),(R u39 Z1868 39),(R Z2804 u117 117),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u120 Z1224 120),(R u98 Z2152 98),(R u63 Z3265 63)⟩,⟨(R u65 Z452 65),Z1404,(R Z2300 u61 61),Z3632⟩,⟨(R u79 Z658 79),(R u32 (R Z1630 u31 31) 32),Z2488,Z3847⟩,⟨Z938,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z277,(R Z4119 u117 117),Z277,Z277⟩,Z1265,(R Z2218 u111 111),Z3339⟩,⟨(R u79 Z539 79),Z1447,Z2342,Z3704⟩,⟨(R Z721 u80 80),(R u39 Z1752 39),Z2610,Z3884⟩,⟨(R u82 Z1007 82),(R u39 Z2013 39),Z2992,Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4026 u87 87),Z88,Z88⟩,(R u18 Z1082 18),Z2077,Z3111⟩,⟨⟨Z373,(R Z4142 u115 115),Z373,Z373⟩,(R u82 Z1322 82),Z2250,Z3538⟩,⟨Z599,(R u32 Z1503 32),Z2375,Z3764⟩,⟨Z830,(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,Z1130,(R Z2114 u97 97),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1388 u95 95),Z2270,Z3594⟩,⟨(R Z639 u15 15),Z1545,Z2450,Z3809⟩,⟨(R u82 Z910 82),(R (R (R Z1901 u97 97) u103 103) u117 117),(R u120 (R u119 Z2891 119) 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4085,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1236,(R u98 Z2160 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z498,(R u32 Z1412 32),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2537 u97 97) u115 115) u117 117),Z3858⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125),(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3397⟩,⟨(R u79 Z545 79),(R (R Z1469 u31 31) u61 61),Z2354,Z3719⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u39 Z1765 39),(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨Z1021,(R u39 Z2020 39),Z2998,(R Z4005 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4031 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z383,Z4148,Z383,Z383⟩,(R u82 Z1329 82),Z2255,Z3543⟩,⟨Z611,Z1510,Z2379,Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2762,Z3924⟩⟩,⟨⟨⟨Z174,Z4054,Z174,Z174⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3223⟩,⟨(R u65 Z437 65),(R (R Z1392 u95 95) u123 123),Z2274,Z3613⟩,⟨(R u79 Z647 79),(R Z1552 u96 96),Z2459,Z3817⟩,⟨Z917,(R u34 Z1910 34),(R (R u120 Z2911 120) u128 128),Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4097,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,Z2170,Z3321⟩,⟨Z515,Z1428,(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨Z695,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u18 Z973 18),(R u39 Z1959 39),Z2966,Z3985⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4128 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1285,Z2227,Z3447⟩,⟨(R u79 Z550 79),Z1478,Z2359,Z3733⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1799,(R Z2670 u56 56),Z3902⟩,⟨Z1032,(R u120 Z2053 120),Z3015,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,(R Z2059 u103 103),Z3086⟩,⟨⟨(R u39 Z319 39),Z4134,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u18 Z1297 18),Z2232,Z3493⟩,⟨(R u79 Z557 79),(R (R Z1496 u95 95) u125 125),Z2365,Z3745⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R Z2697 u115 115),Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),Z2096,Z3177⟩,⟨⟨(R Z403 u80 80),(R (R Z4153 u115 115) u117 117),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1349,Z2261,Z3574⟩,⟨(R Z616 u80 80),(R u32 Z1516 32),(R u63 (R u39 Z2390 39) 63),Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1855 39),(R u120 Z2794 120),Z3932⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4059 u115 115),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1187 32),(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨(R u65 Z447 65),(R u32 Z1399 32),Z2285,Z3618⟩,⟨Z654,(R u32 (R Z1627 u31 31) 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3839⟩,⟨Z935,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4116,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,(R Z2196 u59 59),Z3333⟩,⟨Z532,(R Z1441 u96 96),Z2333,Z3686⟩,⟨(R Z718 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 Z997 82),(R (R u39 Z1983 39) u55 55),Z2989,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4023 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,Z2070,(R Z3093 u59 59)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R u18 Z1306 18),Z2240,Z3500⟩,⟨Z572,Z1500,Z2370,Z3760⟩,⟨Z795,(R u98 Z1826 98),Z2719,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2109,Z3196⟩,⟨⟨(R u1 Z417 1),(R Z4159 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1367 u31 31) u59 59),Z2267,Z3579⟩,⟨Z628,Z1534,Z2435,Z3805⟩,⟨(R u82 Z906 82),Z1872,(R u120 (R u119 Z2886 119) 120),Z3937⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u120 Z1227 120),(R u98 Z2154 98),(R u63 Z3267 63)⟩,⟨Z455,(R u32 Z1406 32),(R Z2302 u61 61),Z3633⟩,⟨(R u79 Z659 79),(R u32 (R Z1631 u31 31) 32),Z2499,Z3848⟩,⟨Z941,(R u98 Z1942 98),Z2948,Z3958⟩⟩,⟨⟨⟨Z281,Z4121,Z281,Z281⟩,Z1268,(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨Z542,Z1452,Z2343,Z3706⟩,⟨Z722,Z1754,(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨(R u82 Z1008 82),(R u39 Z2015 39),Z2994,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4027 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),Z2080,Z3112⟩,⟨⟨Z377,(R Z4143 u117 117),Z377,Z377⟩,(R u82 Z1323 82),Z2252,Z3539⟩,⟨Z600,(R u32 Z1504 32),Z2376,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4048,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1132,(R Z2115 u97 97),(R Z3201 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1389 u95 95) u123 123),Z2271,Z3595⟩,⟨(R Z640 u15 15),Z1546,Z2453,Z3810⟩,⟨(R u82 Z912 82),(R (R (R Z1904 u97 97) u103 103) u117 117),(R u120 (R u119 Z2892 119) 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4088,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1239,(R u98 Z2161 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R Z509 u66 66),(R u32 Z1413 32),(R Z2324 u111 111),Z3641⟩,⟨Z669,(R u34 (R u1 Z1669 1) 34),Z2541,Z3860⟩,⟨Z970,(R u98 Z1949 98),(R Z2962 u123 123),(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z289,Z4125,Z289,Z289⟩,Z1280,Z2223,Z3422⟩,⟨Z546,(R (R Z1470 u31 31) u61 61),Z2356,Z3721⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1770,Z2647,Z3899⟩,⟨Z1023,Z2029,Z3003,(R Z4006 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4032 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z386,Z4149,Z386,Z386⟩,(R u82 Z1331 82),Z2256,Z3553⟩,⟨(R Z612 u80 80),(R u32 Z1512 32),Z2380,Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2763,Z3926⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),Z2275,Z3614⟩,⟨(R u79 Z648 79),(R u32 Z1617 32),Z2460,Z3823⟩,⟨Z922,(R u34 Z1911 34),Z2912,Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1248,Z2174,Z3324⟩,⟨Z516,Z1429,Z2329,Z3680⟩,⟨Z702,(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u18 Z974 18),(R u39 Z1962 39),Z2968,Z3986⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1286,Z2228,Z3456⟩,⟨(R u79 Z551 79),Z1479,Z2361,Z3735⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1800 34),(R Z2673 u56 56),Z3907⟩,⟨Z1037,(R u120 Z2054 120),Z3016,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4017 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1071 u87 87) u117 117),Z2064,Z3087⟩,⟨⟨(R u79 Z328 79),(R Z4135 u115 115),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1299 18),Z2233,Z3495⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),Z2367,Z3756⟩,⟨Z792,(R u34 Z1813 34),Z2706,(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),Z2102,Z3188⟩,⟨⟨(R Z404 u80 80),(R Z4155 u115 115),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1363 u31 31) u59 59),Z2262,Z3575⟩,⟨(R Z617 u80 80),Z1525,(R u63 Z2394 63),Z3800⟩,⟨(R u82 Z901 82),(R u39 Z1866 39),(R u120 Z2795 120),Z3933⟩⟩,⟨⟨⟨Z194,(R Z4060 u117 117),Z194,Z194⟩,(R u32 Z1190 32),(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨(R u65 Z449 65),(R u32 Z1400 32),(R Z2297 u61 61),Z3619⟩,⟨(R u79 Z656 79),(R u32 (R Z1628 u31 31) 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3840⟩,⟨Z936,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z275,Z4117,Z275,Z275⟩,Z1260,Z2200,Z3335⟩,⟨(R Z533 u15 15),(R Z1442 u96 96),Z2339,Z3697⟩,⟨(R Z719 u80 80),Z1746,Z2597,Z3882⟩,⟨(R u82 Z998 82),(R (R u39 Z1984 39) u55 55),Z2990,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4024 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),Z2074,(R Z3094 u59 59)⟩,⟨⟨Z362,Z4140,Z362,Z362⟩,(R u82 Z1316 82),Z2241,Z3503⟩,⟨Z575,(R u32 Z1501 32),Z2371,Z3762⟩,⟨(R u32 Z796 32),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R Z2111 u97 97),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4160 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,Z2268,Z3589⟩,⟨Z637,Z1535,Z2446,Z3806⟩,⟨(R u82 Z907 82),Z1877,(R u120 (R u119 Z2888 119) 120),Z3938⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2157 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z486,(R u32 Z1407 32),Z2309,Z3635⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1663 1) 34),Z2512,Z3849⟩,⟨Z951,(R u98 Z1943 98),(R (R Z2959 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z282,Z4122,Z282,Z282⟩,Z1273,(R Z2220 u123 123),Z3357⟩,⟨(R u79 Z543 79),Z1455,Z2344,Z3716⟩,⟨(R Z723 u80 80),(R u39 Z1763 39),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨(R u82 Z1011 82),(R u39 Z2016 39),Z2995,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4028 u87 87) u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),Z2083,Z3113⟩,⟨⟨Z378,(R Z4144 u117 117),Z378,Z378⟩,(R u82 Z1325 82),Z2253,Z3540⟩,⟨Z601,Z1507,Z2377,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z2753,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,Z1141,Z2117,Z3220⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1390 u95 95) u123 123),Z2272,Z3596⟩,⟨(R u79 Z645 79),(R Z1547 u96 96),Z2456,Z3813⟩,⟨(R u82 Z914 82),Z1905,(R u120 Z2897 120),(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4091 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1242,(R u98 Z2163 98),Z3317⟩,⟨(R Z510 u66 66),Z1423,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨Z293,Z4126,Z293,Z293⟩,Z1282,Z2224,Z3441⟩,⟨Z547,(R (R Z1471 u31 31) u61 61),Z2357,Z3722⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1781,Z2655,(R Z3900 u87 87)⟩,⟨Z1025,(R u120 Z2051 120),Z3004,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4033 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4150,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1332 82),Z2257,Z3559⟩,⟨(R Z613 u80 80),(R u32 Z1513 32),Z2381,Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R Z2776 u56 56),Z3929⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1394,Z2276,Z3615⟩,⟨Z650,(R u32 Z1618 32),Z2472,Z3830⟩,⟨Z924,(R u34 Z1916 34),Z2920,Z3950⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4101,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1251,(R Z2191 u59 59),Z3325⟩,⟨Z521,Z1430,Z2330,Z3682⟩,⟨Z704,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u18 Z981 18),(R u39 Z1971 39),Z2969,Z3991⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,Z1288,Z2229,Z3488⟩,⟨Z554,Z1490,Z2362,Z3737⟩,⟨Z788,(R u34 Z1801 34),(R u120 Z2690 120),Z3908⟩,⟨Z1038,Z2055,Z3017,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1072 u87 87) u117 117),Z2065,Z3091⟩,⟨⟨(R u79 Z331 79),(R Z4136 u117 117),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1302 18),Z2235,Z3496⟩,⟨Z562,(R Z1498 u125 125),Z2368,Z3758⟩,⟨(R u32 Z793 32),(R u34 Z1814 34),Z2707,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),Z2103,Z3191⟩,⟨⟨(R Z405 u80 80),(R Z4156 u115 115),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1364 u31 31) u59 59),Z2265,Z3577⟩,⟨Z618,Z1532,(R u63 (R u39 Z2396 39) 63),Z3801⟩,⟨(R u82 Z902 82),(R u39 Z1867 39),Z2799,(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1199 32),(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z450 65),(R u32 Z1401 32),(R Z2299 u61 61),Z3620⟩,⟨(R u79 Z657 79),(R u32 (R Z1629 u31 31) 32),(R (R Z2487 u80 80) u128 128),Z3841⟩,⟨Z937,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z276,(R Z4118 u115 115),Z276,Z276⟩,Z1262,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨(R Z534 u15 15),(R Z1446 u96 96),Z2341,Z3703⟩,⟨(R Z720 u80 80),(R u39 Z1751 39),Z2598,Z3883⟩,⟨(R u82 Z999 82),Z2011,Z2991,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4025 u87 87),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),Z2076,(R Z3096 u59 59)⟩,⟨⟨Z363,(R Z4141 u115 115),Z363,Z363⟩,(R u82 Z1319 82),Z2242,Z3536⟩,⟨Z585,(R u32 Z1502 32),Z2374,Z3763⟩,⟨(R u32 Z797 32),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4045 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,(R Z2112 u97 97),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z421 1),(R Z4161 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1381,Z2269,Z3591⟩,⟨Z638,Z1536,Z2448,Z3808⟩,⟨(R u82 Z909 82),Z1887,(R u120 (R u119 Z2889 119) 120),Z3939⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4083,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1235,(R u98 Z2158 98),(R u63 Z3270 63)⟩,⟨Z497,(R u32 Z1411 32),Z2311,Z3637⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),Z2513,Z3854⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z1944 98),(R (R Z2960 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,Z1274,(R (R Z2221 u111 111) u123 123),Z3392⟩,⟨(R u79 Z544 79),Z1464,Z2345,Z3718⟩,⟨(R u79 Z761 79),(R u39 Z1764 39),(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨(R u82 Z1012 82),(R u39 Z2018 39),Z2997,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4029 u87 87) u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),Z2086,Z3117⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,(R u82 Z1328 82),Z2254,Z3542⟩,⟨Z607,Z1509,Z2378,Z3786⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2761,Z3923⟩⟩,⟨⟨⟨Z173,Z4051,Z173,Z173⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3222⟩,⟨(R u65 Z434 65),(R Z1391 u123 123),Z2273,Z3602⟩,⟨(R u79 Z646 79),(R Z1548 u96 96),Z2458,Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),(R u120 Z2904 120),Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4093 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1245,Z2166,Z3318⟩,⟨Z512,Z1424,(R (R Z2326 u111 111) u125 125),Z3654⟩,⟨Z694,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u18 Z972 18),Z1955,Z2965,Z3984⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4127 u115 115),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1283,Z2226,Z3445⟩,⟨Z548,(R (R Z1473 u31 31) u61 61),Z2358,Z3724⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R Z1795 u97 97) u103 103) u115 115),Z2656,Z3901⟩,⟨Z1027,Z2052,Z3013,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4151,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1341,Z2258,Z3561⟩,⟨(R Z614 u80 80),(R u32 Z1514 32),(R u63 Z2385 63),Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,(R Z2779 u56 56),Z3930⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4057,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1182,(R u34 Z2132 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R u32 Z1395 32),Z2281,Z3616⟩,⟨Z652,(R u32 Z1620 32),(R (R Z2482 u111 111) u128 128),Z3835⟩,⟨Z926,(R u34 Z1917 34),Z2922,Z3951⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,(R Z2193 u59 59),Z3327⟩,⟨Z522,Z1436,Z2331,Z3683⟩,⟨Z705,(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u18 Z983 18),(R (R u39 Z1979 39) u55 55),Z2977,Z3995⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4132,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1290 18),Z2230,Z3489⟩,⟨(R u79 Z555 79),(R Z1494 u95 95),Z2363,Z3739⟩,⟨(R u32 Z789 32),(R u34 Z1802 34),(R u120 Z2691 120),Z3909⟩,⟨Z1039,(R u120 Z2056 120),Z3071,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
