import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2562403 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12685058197) (lf 136905372803303) (lf 102265050841116)) (node (lf 12282159251) (lf 35738222026781) (lf 134706483716275) (lf 12282159251)) (node (lf 96218610196615) (lf 1044949476249747592) (lf 3187075) (lf 96218610196615)) (node (lf 11879702695) (lf 12765570287955625001034) (lf 3342697) (lf 11879702695))) (node (node (lf 352267) (lf 100617260679318) (lf 130307900334251) (lf 1966192)) (node (lf 102814874558603) (lf 103916399665309) (lf 13724936103172250435636) (lf 102814874558603)) (node (lf 11342766217) (lf 7315529805) (lf 3326245) (lf 11342766217)) (node (lf 97318524526737) (lf 68725718491165) (lf 3424627) (lf 97318524526737))) (node (node (lf 918828892453707914) (lf 106115288719513) (lf 139104127393965) (lf 131953878499386)) (node (lf 121508719763613) (lf 11806492703664571351072) (lf 13872528070710125068344) (lf 121508719763613)) (node (lf 102815948431499) (lf 14027432081) (lf 3522871) (lf 102815948431499)) (node (lf 63225610018867) (lf 14765654176) (lf 3473789) (lf 63225610018867))) (node (node (lf 10403111059) (lf 33539064422427) (lf 13577380161132188991568) (lf 128658296356966)) (node (lf 12953329821) (lf 1630279) (lf 139104664527037) (lf 12953329821)) (node (lf 15906218155) (lf 6241820755) (lf 3293509) (lf 15906218155)) (node (lf 837769598330101906) (lf 15638257891) (lf 131951059927056) (lf 837769598330101906)))) (node (node (node (lf 9799024774) (lf 31339772796967) (lf 136905372803241) (lf 128653330300956)) (node (lf 48930482233367) (lf 68723570860061) (lf 134156727894194) (lf 48930482233367)) (node (lf 127005875364007) (lf 7181393995) (lf 3350935) (lf 127005875364007)) (node (lf 35737416622125) (lf 12765570287405265141786) (lf 3178861) (lf 35737416622125))) (node (node (lf 10403029131) (lf 66524279136309) (lf 1941613) (lf 119858445107246)) (node (lf 120409073868939) (lf 139100906021021) (lf 139104664576213) (lf 120409073868939)) (node (lf 15637815465) (lf 15906480331) (lf 3244331) (lf 15637815465)) (node (lf 132504104607919) (lf 14832853149) (lf 3342709) (lf 132504104607919))) (node (node (lf 385031) (lf 106115288703129) (lf 1135037413930401964) (lf 119859653066816)) (node (lf 8117414157133615939724) (lf 106115557171361) (lf 136905574121656) (lf 8117414157133615939724)) (node (lf 129205167055019) (lf 16174948497) (lf 3473723) (lf 129205167055019)) (node (lf 63225878470707) (lf 63229100089443) (lf 3408255) (lf 63225878470707))) (node (node (lf 14161240211) (lf 103916399648939) (lf 16175145169) (lf 138553901154406)) (node (lf 864779649611399312) (lf 15503777927) (lf 139104597409980) (lf 864779649611399312)) (node (lf 12684992653) (lf 16443416787) (lf 3391835) (lf 12684992653)) (node (lf 3825639475) (lf 15504007335) (lf 85772107743256) (lf 3825639475)))) (node (node (node (lf 13355786375) (lf 1396146124410372118) (lf 1080992019110232232) (lf 138548935098396)) (node (lf 828750302635278472) (lf 68723839311917) (lf 68727597867123) (lf 828750302635278472)) (node (lf 1035927981128999046) (lf 129206375243915) (lf 3547567) (lf 1035927981128999046)) (node (lf 62126769446959) (lf 120960977617098) (lf 3375473) (lf 62126769446959))) (node (node (lf 13624369291) (lf 66524279136281) (lf 68726792478797) (lf 126456051843126)) (node (lf 981886983818403978) (lf 139101174472877) (lf 1135043461982863540) (lf 981886983818403978)) (node (lf 58827026571307) (lf 15906611405) (lf 3522863) (lf 58827026571307)) (node (lf 106114751733905) (lf 14832738461) (lf 3449251) (lf 106114751733905))) (node (node (lf 936845490254913676) (lf 136902151184553) (lf 1974447) (lf 133053792796736)) (node (lf 18143888220177) (lf 106115490054304) (lf 136905574121656) (lf 18143888220177)) (node (lf 3288703019) (lf 14698586323) (lf 3375425) (lf 3288703019)) (node (lf 100617462112403) (lf 16242262243) (lf 3539327) (lf 100617462112403))) (node (node (lf 954862087250813074) (lf 103366643826858) (lf 1085497268139327664) (lf 138554169589866)) (node (lf 1482921) (lf 7047028807) (lf 25636634718) (lf 1482921)) (node (lf 1433647) (lf 14161600663) (lf 3318163) (lf 1433647)) (node (lf 93091568025198314593337364) (lf 62129454243913) (lf 105563317338136) (lf 93091568025198314593337364)))) (node (node (node (lf 84122371432583) (lf 100617327796375) (lf 1630362445917470794) (lf 1572928)) (node (lf 50031738707987) (lf 106115557187765) (lf 68727329415221) (lf 50031738707987)) (node (lf 7046832169) (lf 128656552321162) (lf 3195173) (lf 7046832169)) (node (lf 62126769446953) (lf 990912328639266970) (lf 3482023) (lf 62126769446953))) (node (node (lf 95118293049483) (lf 66524816023577) (lf 13429788191944845393964) (lf 138550679928886)) (node (lf 121506840682651) (lf 9298023808193998979228) (lf 2039929) (lf 121506840682651)) (node (lf 10994736874783114616842) (lf 1504253957957566534) (lf 3359031) (lf 10994736874783114616842)) (node (lf 7084346957107568115856) (lf 14832771233) (lf 3375485) (lf 7084346957107568115856))) (node (node (lf 5570453523) (lf 9150418326558640242840) (lf 131957100691630) (lf 128657491050586)) (node (lf 88521223381137) (lf 1679561) (lf 14020102025498824900668) (lf 88521223381137)) (node (lf 7315365933) (lf 14698569875) (lf 3522881) (lf 7315365933)) (node (lf 102816619585683) (lf 1612345848116297798) (lf 102264245534736) (lf 102816619585683))) (node (node (lf 10268893331) (lf 102816283967642) (lf 1666395641519816754) (lf 136355683172466)) (node (lf 56628540153895) (lf 13490512009) (lf 8658034801) (lf 56628540153895)) (node (lf 3154468903) (lf 1622166) (lf 3424615) (lf 3154468903)) (node (lf 16443154611) (lf 66528037642313) (lf 136349643374616) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 136904835915977) (lf 105563585773596)) (node (lf 12282159239) (lf 68723839311931) (lf 134706483585203) (lf 12282159239)) (node (lf 100616656707719) (lf 1663051) (lf 3227907) (lf 100616656707719)) (node (lf 11745452199) (lf 104575551798932480008470554) (lf 3359083) (lf 11745452199))) (node (node (lf 614411) (lf 1515577) (lf 130307900137643) (lf 1982578)) (node (lf 120407060603019) (lf 139100906021045) (lf 139104933028083) (lf 120407060603019)) (node (lf 15637749927) (lf 7315628109) (lf 3162407) (lf 15637749927)) (node (lf 106114751783081) (lf 14832853205) (lf 3473779) (lf 106114751783081))) (node (node (lf 139271) (lf 136902151184567) (lf 1135039063399416012) (lf 133053390143546)) (node (lf 121508719730837) (lf 11806492703664571285536) (lf 13872528070709319761976) (lf 121508719730837)) (node (lf 129205167038635) (lf 16174948553) (lf 3359035) (lf 129205167038635)) (node (lf 63225878454323) (lf 1704096) (lf 3539325) (lf 63225878454323))) (node (node (lf 12013723795) (lf 1414163272303001642) (lf 13577380161132188991536) (lf 131956831289446)) (node (lf 10805780625) (lf 6912794631) (lf 139104664395965) (lf 10805780625)) (node (lf 12685025453) (lf 7852433491) (lf 3342661) (lf 12685025453)) (node (lf 1089973376620331187) (lf 128108608643271) (lf 133050571571216) (lf 1089973376620331187)))) (node (node (node (lf 319495) (lf 1396146674501828646) (lf 132506789159081) (lf 131951865233436)) (node (lf 101715631349911) (lf 35738221977629) (lf 134156727763122) (lf 101715631349911)) (node (lf 127005875298439) (lf 6107521035) (lf 3449251) (lf 127005875298439)) (node (lf 35737416622121) (lf 121510733439179) (lf 3244397) (lf 35737416622121))) (node (node (lf 11476770955) (lf 35737953558569) (lf 68727060930667) (lf 136351119769646)) (node (lf 837755303000948874) (lf 106115557138589) (lf 139104664576181) (lf 837755303000948874)) (node (lf 12416524425) (lf 14832771277) (lf 3408175) (lf 12416524425)) (node (lf 106114751766673) (lf 16980353237) (lf 3252619) (lf 106114751766673))) (node (node (lf 5436219409) (lf 136902151184565) (lf 1135039063399170220) (lf 126456722931776)) (node (lf 8117414155484147122316) (lf 106115557105825) (lf 16712106168) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 1080978823225868432) (lf 3506491) (lf 129205167022219)) (node (lf 11289668611578937106450) (lf 194621209362531) (lf 3441023) (lf 11289668611578937106450))) (node (node (lf 14161436819) (lf 103916399648923) (lf 16175145137) (lf 131957099724906)) (node (lf 368681) (lf 126457260597382) (lf 139104597278908) (lf 368681)) (node (lf 15906349229) (lf 16443482325) (lf 3473755) (lf 15906349229)) (node (lf 4094074931) (lf 1044962122311188646) (lf 1245208) (lf 4094074931)))) (node (node (node (lf 11208417415) (lf 101717107957927) (lf 1117020816129196200) (lf 1425454)) (node (lf 828750302635262088) (lf 68723839311901) (lf 66528306159701) (lf 828750302635262088)) (node (lf 3288670247) (lf 129207314768011) (lf 3383707) (lf 3288670247)) (node (lf 62125695688721) (lf 990912328639266970) (lf 3408241) (lf 62125695688721))) (node (node (lf 13624500363) (lf 66524816023605) (lf 68726792478765) (lf 128655075131446)) (node (lf 981886983751221386) (lf 139101174472861) (lf 1117027414004367540) (lf 981886983751221386)) (node (lf 58827831877675) (lf 14832738445) (lf 3162419) (lf 58827831877675)) (node (lf 132504104607913) (lf 16980353181) (lf 3539321) (lf 132504104607913))) (node (node (lf 936845490254913672) (lf 136902151184537) (lf 1925351) (lf 136352327729216)) (node (lf 35736342732825) (lf 106115489988768) (lf 2072701) (lf 35736342732825)) (node (lf 4094009387) (lf 16309199059) (lf 3408193) (lf 4094009387)) (node (lf 133602945179827) (lf 1892455) (lf 85771570872336) (lf 133602945179827))) (node (node (lf 954862087519248530) (lf 103366643826842) (lf 1990771) (lf 133057014022256)) (node (lf 1482925) (lf 7047094345) (lf 8658067577) (lf 1482925)) (node (lf 26941189349415) (lf 1720518) (lf 3514795) (lf 26941189349415)) (node (lf 12416622771) (lf 62129454243881) (lf 126454038577176) (lf 12416622771)))) (node (node (node (lf 92919001325703) (lf 101167352135846) (lf 1630362445917470762) (lf 1785946)) (node (lf 50031738707979) (lf 106115557187757) (lf 68727597867093) (lf 50031738707979)) (node (lf 7046897705) (lf 5436448843) (lf 3227941) (lf 7046897705)) (node (lf 62125695639569) (lf 120410617757850) (lf 3539313) (lf 62125695639569))) (node (node (lf 95118293082253) (lf 106115288719541) (lf 13429788193594314162220) (lf 105565599039546)) (node (lf 103914386186381) (lf 1581121) (lf 66528306077753) (lf 103914386186381)) (node (lf 10994736881380184383498) (lf 1712209) (lf 3408183) (lf 10994736881380184383498)) (node (lf 8855301943827497320616) (lf 1802448) (lf 3391869) (lf 8855301943827497320616))) (node (node (lf 10134659219) (lf 9150449853405299277976) (lf 1974385) (lf 131956025983066)) (node (lf 10805813401) (lf 1745097) (lf 14020102025498824769596) (lf 10805813401)) (node (lf 11879686315) (lf 16309182611) (lf 3547567) (lf 11879686315)) (node (lf 133603213631667) (lf 1612345848116297766) (lf 105562780467216) (lf 133603213631667))) (node (node (lf 100615582834823) (lf 1548349) (lf 1666395641519685682) (lf 138554706460786)) (node (lf 56628540203047) (lf 15638077641) (lf 8658034753) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 14094483606) (lf 3457383) (lf 1360113478899417126)) (node (lf 12685090997) (lf 66528037642281) (lf 138548666662936) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 16443154581) (lf 136904835915945) (lf 119857237147676)) (node (lf 819738705199775878) (lf 68723570860085) (lf 133605898215603) (lf 819738705199775878)) (node (lf 127005875314855) (lf 6107537483) (lf 3285391) (lf 127005875314855)) (node (lf 96768768688294) (lf 12765570287955625000986) (lf 3391851) (lf 96768768688294))) (node (node (lf 2885902347) (lf 35737953558581) (lf 15772442795) (lf 2031736)) (node (lf 120409073885339) (lf 103916399599773) (lf 136905641320661) (lf 120409073885339)) (node (lf 12416589993) (lf 14027432139) (lf 3326247) (lf 12416589993)) (node (lf 97318524493969) (lf 14832853197) (lf 3539315) (lf 97318524493969))) (node (node (lf 385041) (lf 136901614297257) (lf 1135039063399415980) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 11806492703664302850080) (lf 136905641238713) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 14027399313) (lf 3391803) (lf 129204227498123)) (node (lf 63225475784723) (lf 14765654176) (lf 3359103) (lf 63225475784723))) (node (node (lf 14161207443) (lf 1414163272303001626) (lf 13577380161132188794928) (lf 133056342933606)) (node (lf 12953329817) (lf 15503794375) (lf 139104127525053) (lf 12953329817)) (node (lf 11879686285) (lf 7852499029) (lf 3490127) (lf 11879686285)) (node (lf 1089971177462849682) (lf 15638257831) (lf 136349106503696) (lf 1089971177462849682)))) (node (node (node (lf 581639) (lf 1396146674501828630) (lf 136904835670185) (lf 133051376877596)) (node (lf 720660063086346376) (lf 68723839311925) (lf 133605831098546) (lf 720660063086346376)) (node (lf 819750800968704134) (lf 129207314784459) (lf 3482023) (lf 819750800968704134)) (node (lf 62125695688745) (lf 121510733439131) (lf 3342701) (lf 62125695688745))) (node (node (lf 13624254603) (lf 35737953558553) (lf 62129722712141) (lf 105565330604086)) (node (lf 981870491076804746) (lf 139101174472885) (lf 139104933028053) (lf 981870491076804746)) (node (lf 15637881001) (lf 15906513101) (lf 3440943) (lf 15637881001)) (node (lf 132504104607917) (lf 14832803997) (lf 3375481) (lf 132504104607917))) (node (node (lf 792721505079361672) (lf 136901614280857) (lf 1974507) (lf 128655746220096)) (node (lf 8117414157133615890572) (lf 106115288670369) (lf 136905574121656) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 1728595) (lf 3522875) (lf 1053937981860438154)) (node (lf 11289920815357093109778) (lf 15705358563) (lf 3473791) (lf 11289920815357093109778))) (node (node (lf 29139004497941) (lf 103916399583387) (lf 16174948529) (lf 133056611369066)) (node (lf 160532187676712) (lf 1646665) (lf 139104060407996) (lf 160532187676712)) (node (lf 15906218125) (lf 14832803989) (lf 3490139) (lf 15906218125)) (node (lf 4094107701) (lf 1908841) (lf 100065759117336) (lf 4094107701)))) (node (node (node (lf 13355901063) (lf 101717107957911) (lf 1925227) (lf 1490998)) (node (lf 1269787) (lf 68723570810909) (lf 66528306159669) (lf 1269787)) (node (lf 3825541159) (lf 128657491853515) (lf 3244315) (lf 3825541159)) (node (lf 62126769446957) (lf 120960977617050) (lf 3441009) (lf 62126769446957))) (node (node (lf 909820593553113227) (lf 35737953443865) (lf 68727060930637) (lf 131953610063926)) (node (lf 1286173) (lf 139100905906333) (lf 1135041812513849524) (lf 1286173)) (node (lf 58827831894059) (lf 5436432455) (lf 3277107) (lf 58827831894059)) (node (lf 132503030800529) (lf 9298154428528259072156) (lf 3187075) (lf 132503030800529))) (node (node (lf 3422740499) (lf 136901614182553) (lf 1925295) (lf 138551351017536)) (node (lf 35736342732817) (lf 106115221553312) (lf 68727329366077) (lf 35736342732817)) (node (lf 4094042157) (lf 133605361361107) (lf 3440961) (lf 4094042157)) (node (lf 102816485367955) (lf 57731273482311) (lf 1179664) (lf 102816485367955))) (node (node (lf 1237015) (lf 103366643761306) (lf 64329148424243) (lf 136355548954736)) (node (lf 12081004712) (lf 14027399367) (lf 8658067569) (lf 12081004712)) (node (lf 3288719403) (lf 1720470) (lf 3342691) (lf 3288719403)) (node (lf 12685058227) (lf 66527500755017) (lf 131951596797976) (lf 12685058227)))) (node (node (node (lf 756688309946753158) (lf 101167352135830) (lf 1630362445917274154) (lf 1884262)) (node (lf 10404224881745549475850) (lf 106115557187741) (lf 68727597867061) (lf 10404224881745549475850)) (node (lf 11879653543) (lf 6241755211) (lf 3260709) (lf 11879653543)) (node (lf 62126769446929) (lf 1810525) (lf 3359091) (lf 62126769446929))) (node (node (lf 112711552966797) (lf 136901614297269) (lf 139104127639725) (lf 126456320278586)) (node (lf 121506572230797) (lf 35738222010417) (lf 13872528070710125199448) (lf 121506572230797)) (node (lf 102816082665643) (lf 7583965201) (lf 3424567) (lf 102816082665643)) (node (lf 8855234388183685070992) (lf 14765654176) (lf 3416479) (lf 8855234388183685070992))) (node (node (lf 10403094675) (lf 1531963) (lf 70926084186217) (lf 136354072559706)) (node (lf 106113677893777) (lf 1745101) (lf 14020102025498287898684) (lf 106113677893777)) (node (lf 12684992683) (lf 133605361344659) (lf 3178821) (lf 12684992683)) (node (lf 133602945163411) (lf 1612345848116068390) (lf 119856431841296) (lf 133602945163411))) (node (node (lf 10268893319) (lf 35738222026805) (lf 1666395090623021106) (lf 138555109113976)) (node (lf 10847144912192706764806) (lf 14027399305) (lf 8657969217) (lf 10847144912192706764806)) (node (lf 97318524510375) (lf 66526426865689) (lf 3539303) (lf 97318524510375)) (node (lf 12416622741) (lf 13282196222757367775272) (lf 1277980) (lf 12416622741))))) (node (node (node (node (lf 1204363) (lf 1499191) (lf 136905372803273) (lf 126454307012636)) (node (lf 1253401) (lf 68723570860077) (lf 134156727894226) (lf 1253401)) (node (lf 100617059360903) (lf 7181279307) (lf 3293443) (lf 100617059360903)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3457387) (lf 1450033))) (node (node (lf 5033517067) (lf 31339772813337) (lf 1062978719843958954) (lf 2064508)) (node (lf 120409073868947) (lf 139100906021037) (lf 136905641320629) (lf 120409073868947)) (node (lf 11879653513) (lf 14832738507) (lf 3162411) (lf 11879653513)) (node (lf 106114751783057) (lf 16980353243) (lf 3277173) (lf 106114751783057))) (node (node (lf 385035) (lf 136901614297241) (lf 1080994218401956012) (lf 138550948364346)) (node (lf 8117414157133615939732) (lf 106115557171377) (lf 16712106216) (lf 8117414157133615939732)) (node (lf 102816082649227) (lf 132505178546321) (lf 3440955) (lf 102816082649227)) (node (lf 32439284424723) (lf 1859683) (lf 3383707) (lf 32439284424723))) (node (node (lf 12013756563) (lf 1414163272302936090) (lf 13577380161131920359472) (lf 136354877866086)) (node (lf 12953329809) (lf 13490512007) (lf 139104597410012) (lf 12953329809)) (node (lf 15906250925) (lf 14832804051) (lf 3359067) (lf 15906250925)) (node (lf 1089973376486105234) (lf 15504007367) (lf 138548129792016) (lf 1089973376486105234)))) (node (node (node (lf 11208302727) (lf 1396146674501730326) (lf 1117024664621465768) (lf 136349911810076)) (node (lf 828746454143238280) (lf 35738221912093) (lf 2007157) (lf 828746454143238280)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 3514795) (lf 1035923583082487942)) (node (lf 35737416622097) (lf 121510733373595) (lf 3285391) (lf 35737416622097))) (node (node (lf 11476885643) (lf 66524816023607) (lf 62129722712109) (lf 119858981978166)) (node (lf 981886983818403986) (lf 106115557073053) (lf 139104933028021) (lf 981886983818403986)) (node (lf 1400875) (lf 14027432077) (lf 3457327) (lf 1400875)) (node (lf 132503030833297) (lf 16980353229) (lf 3424633) (lf 132503030833297))) (node (node (lf 936845489248239752) (lf 106115288604825) (lf 1974503) (lf 131954281152576)) (node (lf 1318945) (lf 106115490054320) (lf 16712007864) (lf 1318945)) (node (lf 1417261) (lf 63227623530515) (lf 3277117) (lf 1417261)) (node (lf 102816619602099) (lf 16242229475) (lf 3506559) (lf 102816619602099))) (node (node (lf 99516339658901) (lf 102816351084699) (lf 132507057856721) (lf 136355146301546)) (node (lf 1417385) (lf 5973286983) (lf 1056863) (lf 1417385)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3539291) (lf 8707709976289488486540)) (node (lf 7852204085) (lf 66528037642343) (lf 102264782405656) (lf 7852204085)))) (node (node (node (lf 13356032135) (lf 101717107859607) (lf 59930564976683) (lf 1523770)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 68727329415253) (lf 50031738724379)) (node (lf 3825606697) (lf 119860459298954) (lf 3178789) (lf 3825606697)) (node (lf 62125695672337) (lf 120960977551514) (lf 3457393) (lf 62125695672337))) (node (node (lf 95117487743115) (lf 66524816023593) (lf 68727060930605) (lf 136351656640566)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 1135043461982617780) (lf 103914654638235)) (node (lf 10994520702001000833034) (lf 614471) (lf 3522869) (lf 10994520702001000833034)) (node (lf 132504104607889) (lf 778331) (lf 3219847) (lf 132504104607889))) (node (node (lf 3422773267) (lf 7084382990303170461848) (lf 1892527) (lf 126458467762266)) (node (lf 35736342700049) (lf 178126521466952) (lf 14020102025498824900700) (lf 35736342700049)) (node (lf 7315267629) (lf 16309248211) (lf 3473729) (lf 7315267629)) (node (lf 133603213615283) (lf 57731273482279) (lf 100065222246416) (lf 133603213615283))) (node (node (lf 30238247673875) (lf 846779546229620890) (lf 1666395641519816786) (lf 138554572243056)) (node (lf 1368103) (lf 15638012103) (lf 8658067521) (lf 1368103)) (node (lf 3288719399) (lf 14094483606) (lf 3359079) (lf 3288719399)) (node (lf 12148170901) (lf 66527500754985) (lf 133051108442136) (lf 12148170901)))) (node (node (node (lf 900812294652502150) (lf 101167352037526) (lf 1630361895557480490) (lf 1917034)) (node (lf 102814874558611) (lf 139101174472891) (lf 13724918087124272185396) (lf 102814874558611)) (node (lf 12416524455) (lf 7315497035) (lf 3309861) (lf 12416524455)) (node (lf 106114751783085) (lf 68725718605853) (lf 3391859) (lf 106114751783085))) (node (node (lf 918828891648401546) (lf 106115288719529) (lf 139104396091565) (lf 128655343566906)) (node (lf 121508719730843) (lf 11806492703664571351088) (lf 13872528070710125199416) (lf 121508719730843)) (node (lf 96218878664843) (lf 16174948557) (lf 3473719) (lf 96218878664843)) (node (lf 1466419) (lf 1802400) (lf 3441021) (lf 1466419))) (node (node (lf 12013707411) (lf 33539064487979) (lf 62129722695729) (lf 138553095848026)) (node (lf 10805813393) (lf 14228750536) (lf 139104664527069) (lf 10805813393)) (node (lf 11611234445) (lf 1089990970819895442) (lf 3227973) (lf 11611234445)) (node (lf 133603213598867) (lf 1612345298024710182) (lf 126453501706256) (lf 133603213598867))) (node (node (lf 12282175639) (lf 35738222026797) (lf 134706483716307) (lf 12282175639)) (node (lf 100617059377319) (lf 15638012041) (lf 3162371) (lf 100617059377319)) (node (lf 11879702699) (lf 66526426767385) (lf 3211625) (lf 11879702699)) (node (lf 16443187381) (lf 13282196226605859799080) (lf 100066027552796) (lf 16443187381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15da33fc35706e5 0x16c429645778b8e 0x171c2a8452d8af2 0x156628885588d03) (w 0x1652341c5b10b5d 0xb122cac5af0b62 0x171427845af833a 0x171c2e246858a26)) (q (w 0x150e2e385428d0f 0x3b42b085710a3d 0x14342bd468985ae 0x16b2346c3df0d17) (w 0x1a3e27886878d0e 0x119c2e285c70b21 0x16ac2c5469189e2 0x10e607684390a36))) (q (q (w 0xb12349c0fb02f5 0x173c27846958322 0x13c428885d08b9f 0x1a66140860a8d2f) (w 0x2234dc07d06f1 0x16d4299469d83be 0x1a7e117820a8a67 0x12da15fc283057d)) (q (w 0xa1426c46a183fe 0x118a142c4f3093a 0xde2351c18d07f6 0x7cc0f046a585ea) (w 0x5740b084e88d4f 0x1aae15482728d53 0x189a289c5130b71 0xb52356c6190566)))) (q (q (q (w 0xd0c1e146af8366 0x15962b985648d63 0x154a285c50b0a79 0x159a29ec5bb0b7a) (w 0x143c2a545678b8e 0x15162de85448a1f 0x16e2287c50f0ad9 0x58c15b454b8ace)) (q (w 0x158a359c2d105aa 0x172c27845638a12 0x1a5e34b85408b97 0x1ad61d783ab05bd) (w 0x2ba297c50d0a5d 0x14e2057c0b1000e 0x144429840b18b8e 0x14e60cf82d28a63))) (q (q (w 0x16f42dd46b78562 0x1aee0cf80f48d73 0x14740e685050a69 0x3b42848520839b) (w 0x142625184ca8a0b 0x9ca290c1a30d75 0xd641ba4535853e 0x1af625184888d77)) (q (w 0x15a235fc3430d69 0x13cc31345698b7a 0x189c35f86208d83 0x13dc27986528d87) (w 0x186427d86248d8b 0xb7c19f83ba8d8f 0x133c25684070d6a 0x128c26346c98996))))) (q (q (q (q (w 0x13e427e86528d97 0x1b3e0d682d28d9b 0x30c03946d18562 0x86a061c20106da) (w 0x606290818103ea 0x184202dc05b0185 0x1712061c2830502 0x80627882c30d02)) (q (w 0xa0430345c58526 0xfbc1ee46818c7a 0x1b561e4861e8da7 0x7dc03946d78c46) (w 0xa640e7827083ef 0x1b6e28685968db3 0x160a36ec32d0895 0x4d413345838b8e))) (q (q (w 0x3cc12c46df8512 0x63c16246e181de 0x16862d885a08dc7 0x16922e3c5c70b39) (w 0x4940dc46e58a22 0x136c29e82c08373 0x1ba629e84da8dcf 0x14ee2cf85bd0a75)) (q (w 0x136c289c5130b39 0x7cc0fd82728b3b 0x1bb62da84fe8dd7 0x167a377c4910c49) (w 0x8bc326459f8b7a 0x1bbc31346f18cde 0x140427f80008ddf 0x140635c859289ff)))) (q (q (q (w 0x17e2379c49108f5 0x18aa2fcc22d045e 0x83a315c645026a 0x14442a646f581f6) (w 0x153624884da8a23 0x16e237bc0fb07bd 0x143429f45438a86 0x14ee29d847a8df3)) (q (w 0x155a37dc22f0589 0x1862286c5970a1a 0x29c1ca46fd845e 0x1c062cc85868dff) (w 0x9922bdc6f90af5 0x16f42c246f98392 0x1c0e11f82ce8b0b 0x13b2382c51104c5))) (q (q (w 0x13bc2d7470786d6 0x1c2621584dc8b5f 0x176a385c2310ca5 0xd5c1cd470d808a) (w 0x1c4621584648e1f 0xb7a2bcc5b10af1 0xe8c1dd45b1874a 0x1c561d283908e27)) (q (w 0x1b962a086e508f9 0xb7a38bc01706f1 0xeec1bc832505ea 0x96e077825a8e33) (w 0x12d238dc36705bd 0x7fe26384cf03fe 0x19322d8c3a30b61 0x131a38ec64b0792)))))) (q (q (q (q (q (w 0x118c26b83ed091e 0x1c7e27785910b72 0x1042390c1f304ad 0x1c8e26384cb025a) (w 0x3a2392c129099d 0x1072393c0a500fa 0x47c08747298e02 0x1cb6110872b843a)) (q (w 0x1cbe16a81fb05a5 0x1cc607880f3037a 0xb5c00086ed0ab9 0x115c22a83cc8abb) (w 0x1cce10184b68ddb 0xd9c1df473589c6 0xd0c16f473786ea 0x1cee1e384888e73))) (q (q (w 0xefa39ec1db0441 0x86a39fc3c30656 0x76c13c47418446 0x1d1614d82748e87) (w 0x1d1e16a816305a1 0x131a3a4c51104c9 0xd5c1ba474b881a 0x1d3e1b584868e9b)) (q (w 0x13aa3a8c355072a 0x4b42654753874e 0x7340764755898e 0xcac199804e839b) (w 0xe6c19383948667 0x19c13580aa8eaf 0x1d6e0ed848c8eb3 0x130627886870981)))) (q (q (q (w 0x15a42e446878922 0x1d7e27883810ebb 0xc16182830b0ab9 0xe541c880310631) (w 0x13dc14982c08abb 0x7e424184b28ec3 0xefc06f834a8ec7 0x1d9616e82db0776)) (q (w 0x1062224c3310891 0x173427847678856 0x1ce23b4c5990b9b 0x16642b5433f867e) (w 0xc2420f83810b0e 0x7e410182708ad7 0x16660ed84888b0f 0x83239cc1bf0915))) (q (q (w 0x123c39c46978d2e 0x1dae111820c8e73 0x43a3b6c14b0e85 0x1724278476f823a) (w 0x1dce2dd85bd0ee3 0x1dcc26b477589b2 0x16ec2de85c88eef 0x16f619d83ba8b77)) (q (w 0x16ee27885bb09b9 0xdca2e4c0e30785 0x14442e8477985d6 0x16562ca84608ef7) (w 0x16ea2a0c55b0a81 0x541ba45bb8512 0x1de63bc801586e6 0xb523bec28904c9))))) (q (q (q (q (w 0x4b416a477f8446 0x1e0607282d0825b 0x165a3c1c245099d 0x1da623085978ed2) (w 0xcc43c2c32d0775 0x43a3c4c2df0f0f 0x86c10e878b8026 0x874078878a8f1b)) (q (w 0xda4391478b8436 0x1e4634784c28f1f 0x87a3c9c3ef07b1 0x8fc10d4795824a) (w 0x157e2af82d68f2f 0x1e66230850109ad 0x131a3cdc20304e5 0x128c273479d8802))) (q (q (w 0x1c5618687148f3f 0x133c3d0c1230821 0x1e9624784da8f47 0x121a2b0c56105ad) (w 0x7e425b47a7878e 0x14923d4c487091a 0x15b216bc2d70ac6 0x2a41cd45258ae6)) (q (w 0x9943bd84f08ac7 0x15ce1d584e68adb 0xe123bdc33b08cd 0x139a3aec4f10eba) (w 0x3dc1ed47ab8d6a 0x1ebe19283ba8f5b 0x8b416247b1864e 0x1ed612184ca8f67)))) (q (q (q (w 0x1cd202fc05f03ed 0x13e435141f786d6 0x1cd61d687648d47 0x22e2c4f70b89) (w 0x140c00045078a0e 0x140e28b80ec8003 0x3b228bc51901d9 0x147407645198a36)) (q (w 0x3b628f80ec8a37 0x13c20f8c53703e1 0x156c0f844f18ba2 0x14762da852283e3) (w 0x145a28fc5b50a4d 0x16ac00045178b6e 0x14662d585188003 0x146a291c5ab0abd))) (q (q (w 0x15c4283451b8b1e 0x149e2b885608a0f 0xafa29bc3690ec5 0xb1c0c042bf89ee) (w 0x11a623484c68303 0xb7c2adc3530ef1 0x158604b877c8abf 0x12fa2b8c2150d4d)) (q (w 0xa04160458f857a 0x16d6184875e8b57 0xfd61fa83f70d11 0x1cb22dbc02f0299) (w 0x5322e8c00500ca 0x1a413c827302ba 0x1a142a8472d800e 0x1d8e2cb84648ebf))))))) (q (q (q (q (q (q (w 0xe423b2c50d08c9 0x1df61ab83a50f5e 0x12323a7c3670e9d 0x111a3d7c48906d2) (w 0x15cc3dbc4eb02d6 0x13742a583868ae7 0x1ee6144839f012e 0xb4a3ddc4a50f39)) (q (w 0xd343d347bd855e 0x1efe06f83c08f4f 0xb0a3e0c3b10682 0x140426c47658eca) (w 0x1f163af82c48f87 0x1cea3e3c34d0915 0xa7c276473b837e 0x1d8e21587628f93))) (q (q (w 0x1de23e5c3250721 0x9ec16947cd86ce 0x136a3e8c1870f9f 0x156416047d38ee6) (w 0x1f5e2a583848fab 0x92c3ecc25101e9 0x1d7e3af82c08fb7 0x136a3bfc1870efd)) (q (w 0x11d41c247d78fae 0x13aa23ac4db0ac2 0x1d41bc45618552 0x1f7e24784768fbb) (w 0x1de23f0c39f0dd1 0x18400447e386a2 0x1f9e1ba80150fcb 0x10d621b84350d11)))) (q (q (q (w 0x12ec16a818708cd 0x58c0de47e98446 0x130a3f5c2d505a2 0x12f42c885ad0fd2) (w 0xa6c16944bd8b5a 0x1edc27344c3835a 0x132a3f4c4ad0f6f 0x1fb626d8223091e)) (q (w 0x11d23f7c2830401 0x119a23ac39f012e 0x133a3f8c2c50a1a 0x1ac2e847f38486) (w 0x1fd610184b28ba3 0x13b23fbc2e106f5 0xe023fac4e70fea 0x14142c647f98612))) (q (q (w 0x1ff621584d68ff7 0xb843ffc34d06e5 0xdcc032835e9003 0x6dc169480386f2) (w 0x8a611484be900b 0x201e2548353090d 0xc62404c4ab0911 0x6dc16a480b8652)) (q (w 0x203e1708378901b 0xc76191831d0831 0xdca191c5050b01 0x12443fe481185ca) (w 0x2a418983968ffb 0x2a418983989027 0x205602f808e8733 0x1e2a40bc29f04e9))))) (q (q (q (q (w 0x9ca3c5c4b70d42 0xba41bc4819814a 0x206e0fa81e485d3 0xb7a40ec27904ea) (w 0x6fc106481f85ce 0x208e05082749043 0x154416248258296 0x66411b82be904f)) (q (w 0x1cb6035872c857f 0xb44048805b0125 0xb6c17a880280b7 0xb6c17288028123) (w 0x20ae1a6847a9053 0x20b619682dd0fe9 0x86a417c7850fe9 0x14a409c483183b6))) (q (q (w 0xb9c1bc41398a32 0x14a612182ce8a33 0x88410f81f303cd 0x20d604182e89067) (w 0x7fa41bc36b03fd 0x133a41cc2db080e 0xa0c160483b84a6 0x20fe14182c2907b)) (q (w 0x4c08f82170219 0x1322420c37907d6 0x13b2421c4af047a 0x13aa422c43d054e) (w 0x792423c4af0546 0x2126138827500ce 0x7fa425c453079d 0x213e16d884d85f6)))) (q (q (q (w 0x4de281851f026d 0x21462e585a108ed 0xdda429c23d0995 0x80c25a4855869a) (w 0x2166202878290af 0x1c8c20880f10969 0x214e253885290b7 0x21760ed814304e1)) (q (w 0x11c21aec35d0919 0x5ac275485f835e 0xcc4194839090c3 0x219619582de90c7) (w 0x132433c1db04e5 0x10fc27448698076 0x21b614d82ce90d7 0x11d2437c1db0f19))) (q (q (w 0x12b439144758512 0x10f4274487185b6 0x1fa63f482de90e7 0x1412268c48f09a1) (w 0xf6a43ac1950332 0x118a1fbc3f701f2 0x132416783ed030e 0x21e612182d090ef)) (q (w 0x21ee1ad808106e9 0x9e243ec1f503c1 0xc9c38d487f83be 0x220616e84468e37) (w 0x99a441c69d04e5 0x6fc10d450f8a1e 0x221e25784ca910b 0x1f6c07a84af0991)))))) (q (q (q (q (q (w 0x99a444c1ad0366 0x7243a4488b8a22 0x22360b384e88e93 0x132c168836b10ad) (w 0x224610184c8911f 0x224e24e849b0869 0x18da44ac14704e9 0x52413c48978472)) (q (w 0x226e01780089133 0x137244ec2930c71 0xfec21a489f8512 0x143438848a187f2) (w 0x8cc14682c08a1b 0x6240c585029147 0xec41d682de914b 0x9d40fa8278914f))) (q (q (w 0xebc44e85fe9153 0x7d4275489d8762 0x22b60d587bc9157 0xb42457c1df04e5) (w 0xaac07a48b18556 0x13b245ac2af1167 0x122245bc16302ce 0x1d9a45cc1d7094e)) (q (w 0xa6407a47a78f4e 0x9c245ec29b1177 0x1c2245fc27500ce 0x150e14486df0a86) (w 0x11e241bc837098d 0x216c0ff48c18392 0x230e0fc81e490b7 0x15ee107857b07bd)))) (q (q (q (w 0x2192462c21904f1 0x21961cd839706ce 0x123424381f903c1 0x23261ab848c918f) (w 0xd5c24381f90919 0x232c0f0848c9197 0x51c40e48cd86ae 0x674286883e919f)) (q (w 0x234618c83928a1b 0x872469c2e505bd 0x43c078811f03ce 0xf2423b48d59066) (w 0x123c3e1846288ef 0x1f0e26784cb07da 0x11ea28fc51f0a05 0x14c40bd48d78b3e))) (q (q (w 0x236e0e4820a91b3 0x21b23d9c1910f65 0xbdc1bc48dd835a 0x7ec164825691bf) (w 0x215a12bc4cb0eaa 0x5b401a48e189c6 0xcc421348e382c2 0x112a472c30d072e)) (q (w 0x63c41f48e782d6 0x98c07b888491d3 0x2216298851102f6 0x1362475c44109d9) (w 0xf2423c48ed8856 0x23c6251859891df 0x3d421e82a709d1 0x132c3aa86a703e6))))) (q (q (q (q (w 0x128c244848700d6 0x23d602285e091e7 0x13c47bc0450ba9 0x23ee19e846691f3) (w 0xc3447ec3a5072d 0x24061ab848691ff 0x240e13a8031062d 0x19da47cc8f90c25)) (q (w 0x13d4230490589fa 0x242647b8612920f 0xbec17f845511f1 0x131c22684530e46) (w 0x58c481842691f3 0xc5a481c14302ce 0x23e40b68427005a 0x1c8c16c83571206))) (q (q (w 0x1a9c0a1844d08a6 0x1d5426581f301ea 0xb6244848700d6 0x13c2473c8e704e9) (w 0x23e614187058e0a 0x4460c284570221 0x240e1c6836706bd 0x13b4274836b0965)) (q (w 0x12243d786a09217 0x243e0fd8270921b 0x12ca488c2a71091 0x114422347078e0e) (w 0x13ac274814d0662 0x218427346a98d52 0x243e0f9890e90c3 0x244e092811f0309)))) (q (q (q (w 0x1222258c7070961 0xc243dc47078dda 0xeec36583b48f73 0x14142ba83ca922b) (w 0x15d618483388797 0xec41e0832f0199 0xe6c3ab8318865f 0x24660838220922f)) (q (w 0x246e37581e504e5 0x19b248ec0450bb9 0x113c1e6491f8922 0x1cfc1da4921889a) (w 0x128c2744923877e 0x1dee3bd83c2924b 0xb42493c3c90c61 0xcc422349298532))) (q (q (w 0x1f1e24787c69257 0x24b616c82db0769 0x94416a492f877e 0x24ce215861e9263) (w 0x24ae274892b09d5 0x21249ac39d077d 0x61249bc375002a 0xb7a080c1a50202)) (q (w 0x1e8a1a0c341068a 0x1e8e26584b505b6 0x64449cc3ef08c5 0x6bc0da80f49277) (w 0x24f614f82ce835f 0x13b249fc40708e1 0xc405549418d6a 0x11c422784129287)))))))) (q (q (q (q (q (q (q (w 0x12bc15184e88827 0x251e20386b4928b 0x133c26f812508e1 0x134c35a86c30e96) (w 0xeea361c40908b6 0x12b43aa474b867e 0x131a361c6c30e96 0x1ad42754949895e)) (q (w 0x101c25781fb1297 0x3d425789490996 0x6bc47b46c38d86 0x2526256833e835f) (w 0xe1a4a6c3090c35 0x123c3e9494f8612 0x200c00282ea8fa7 0x10ac3b4495186be))) (q (q (w 0x4d420d476989ea 0x255620182de92a7 0x86a4abc24310d9 0x1a342e649598486) (w 0x604168468d8792 0x256e11f82d48303 0xb741a5495d8346 0xd34246495f85b6)) (q (w 0xdcc17b82de92c3 0xeec389838d074a 0x258e28984d88e27 0x25961b982f70ef1) (w 0x259e0cf82b1059d 0x87c10d806303cd 0x25ae097818492d3 0xce44b6c8010711)))) (q (q (q (w 0x25be1a488f68673 0x133a4b8c2530f01 0xefa4b9c37305ee 0x1bc04949758752) (w 0x24e1b588e080df 0x20fa470c0691205 0x13d4388483f89ee 0x1536279854c8e23)) (q (w 0x2462384c4f50e11 0x13cc45149038106 0x246627c893a9147 0x14322a1c4f50a85) (w 0x13cc343450d89fa 0x15ae1db856a8d0f 0x1b9a3ccc4f50f31 0x13e425e46e789ee))) (q (q (w 0x1f0e27a87c2897b 0x23a23fec4f90ff9 0x1c46748e989ee 0x1ece27e87b2919f) (w 0x1fba2dac3b70b69 0x13dc47c47ef89ee 0x24ee0b0844691f3 0x1222370c6e110d9)) (q (w 0x20ca4bbc7af096e 0x140554979820e 0xa4c37340ab8006 0x2244168497b8c8e) (w 0xf241ed48918496 0x8ec15682ce92fb 0x260611d82ce92ff 0x260e0f38005021d))))) (q (q (q (q (w 0x12324c2c2eb06f1 0x39c2ea498780d2 0x19f24c5c33d1313 0xeea4c6c66907de) (w 0xb6c16e83670696 0xc8e19183fc931f 0x15321fec3e90911 0xfbc33c49918512)) (q (w 0xfbc33749938cca 0x8ec07a49958cc2 0x2666092819f132f 0xdd24cdc309083d) (w 0x184139499d86d2 0x16de2db8272933f 0x268614c80f30db2 0x872381c1b30e05))) (q (q (w 0x1fc2f549a380fe 0x269e0ed890c934b 0x26a64bb81050799 0x21aa036c06d03e1) (w 0x12fa0f8c43f0962 0x112c21345958b2a 0x9c2225c31311fe 0x4f4435c1850426)) (q (w 0x3d24d5c19f0536 0x67c43649ad839e 0x26c61b484b4935f 0x26ce33b84910ce5) (w 0x26d6307839f0cb9 0xa6436c817d059d 0x153e28d854e82fb 0x26de12881a3059d)))) (q (q (q (w 0x22fc13a80310159 0x26ee1b5885a9373 0x524dec3ef097d 0x123c48049bf86ae) (w 0xa640d880f49383 0x270e16882d50536 0x1c422b1c3130ac5 0x212c21345018a02)) (q (w 0x6ac0d889ac9097 0x271e0ed8270938b 0x8724e4c06104f1 0x272e0ed88310026) (w 0x4c08189ad0439 0x14dc47084ea8027 0x242c44084b2939b 0xe3c4dc48819256))) (q (q (w 0x273e17d84ce871f 0x27460ed81cf0969 0x242a4e9c59f08f1 0x17524eac88102ce) (w 0xc0c1cd49d78326 0x276e040821c93b3 0x277627987730a99 0x16e41c287c709b5)) (q (w 0x1f1e2e786850a4a 0x277e36b83ef07b5 0x16a4f0c4530c3d 0x39416a83bf024e) (w 0x93c07282d4824f 0x27960e4820c93c7 0x3d24b1c96308f1 0x9ca4f3c23d048a)))))) (q (q (q (q (q (w 0x1e6c2cc49e98546 0x27ae09e88be8f37 0x22224f6c23f01e9 0x3d2235c2cf08d6) (w 0x27be15688898562 0x128c264446b88d6 0x27c622889088993 0x133a2ecc0450bb1)) (q (w 0x11ae23589f38812 0x25262388949098d 0x252426284070f55 0x13a23d5c46b058e) (w 0x11b41e14949898a 0xee4238446d859a 0x2524276846d05a6 0x1d2a236c46b0f56))) (q (q (w 0x11b426384ad09be 0x1ad416483c48f57 0x1314203846f1296 0xf16235846d0f56) (w 0x13a2235c29f04e1 0x1142f1446d853e 0x31c014803e88df 0x25c2fe403f819a)) (q (w 0x33615682d0818f 0x19fa262c8d909e1 0xbd433f45e385ee 0x19fc1f189648f57) (w 0x1d5c2f182df0e9e 0x17323abc357072a 0x123c39d48d989ea 0x15e425f869f07b6)))) (q (q (q (w 0x202234fc6830a16 0x644161473b83ae 0x1e403e80089293 0x93411e80849297) (w 0x6ea4fac0070006 0x13ec33a49f7824a 0x10ac4a949f989fa 0x1f1611787c493f7)) (q (w 0x271a4fec1a705a5 0x122a4ffc29b0282 0x18c1ba4a0183b6 0x1bb4212814c9407) (w 0x281e0d582d2940b 0x1d8a12dc0f304b5 0xe1a504c4f5067a 0x59c028450f8a1e))) (q (q (w 0x8409d4a0b82da 0x4ee43a85a88043 0x127a010c02102f5 0xf2a09dc1ef0276) (w 0x3f20f7c491093a 0x1474005c17b0016 0x3ec1ed40fd8a06 0x1476380841a893f)) (q (w 0x13c243ac42b11b2 0xfd41ed488b9116 0xefc1d68340941b 0x67447d4a0f8786) (w 0x137420b83869423 0xd3424787d6870f 0x1f5e07082d2882f 0x129c509c24b0995))))) (q (q (q (q (w 0x5960b280c4942b 0x20aa1b1c3630941 0x128c27544a1891e 0x285e0e4856c9057) (w 0x26f2124c2490f01 0x12bc509478189f2 0x1fbe0c887ee9427 0xf6c1ef82f107fd)) (q (w 0xffe09a870487bf 0x224a382c0750ed5 0xd8c23e476b831a 0x1ac0f0436388f2) (w 0x1efe1a487be9433 0xefa50dc3a7077d 0x74c3c64a1d8d6a 0x21d61e48874943f))) (q (q (w 0x1e8e26581f90f45 0x3cc25781f51255 0x288e0e988089443 0x10ea3fdc7fb0875) (w 0x6441004a25863e 0x28a6257892a944f 0xf7a348c3ef0d21 0x86a515c5050b02)) (q (w 0x24e2516c1f503f6 0x163e27d83ef0b1e 0xefa517c3450d69 0xcfc1e14a3181c6) (w 0x184251ac3ad1467 0x1bea306c60d0922 0x51c41146fb831e 0x9e40ae82b89047)))) (q (q (q (w 0x153c14b4a3784e6 0x9d401580ca852f 0x120c242802c8a9f 0xb7c20684ce890b) (w 0x28ee1b589d09473 0x17b62fc88970bd9 0x17c62fc870b0be1 0x175a2dbc5b704e1)) (q (w 0x1d7a2fcc5e5045e 0x108c405470b845e 0x64430c44238066 0x1741b780728ebf) (w 0x182c149867680bb 0x1854385862480e7 0x15b60df856c8e17 0x133a405c10512d1))) (q (q (w 0x26b43c644018802 0xc00280ac912f 0x3d44d689e8947b 0x183c149867c947f) (w 0xc00280b29483 0x290e25684ca8167 0x2172315c62b0cdd 0x6443e24a45854e)) (q (w 0x22842334a4789f6 0x289e27e8a269143 0x272524c9d10995 0x9ca000c0010a2a) (w 0xa8407a409d83ae 0x1142f34515854a 0x122403586a69497 0x21c451c46a7890e))))))) (q (q (q (q (q (q (w 0x152e2a584d69473 0x23da526c15b01e9 0x3ec4be4a4f8362 0x22040d980f494a3) (w 0x6dc47b4a53853e 0x295e11189e494ab 0x191252cc0450bbd 0x296e31e8641137a)) (q (w 0x297607982ad1255 0xdda4ebc9d70c41 0x20544d1437788fe 0x3cc0de481580fe) (w 0xa6c5034a5f81e2 0x298e11e888694c3 0x1fca532c1ab01e9 0x8fc3574a678252))) (q (q (w 0x29a651689688d5f 0x314064836d00e1 0x32614d885c818b 0x19fa1b6c9c50f19) (w 0x157242ec90d07ce 0x1a8635082dd06d6 0x109c0b58167059d 0xc5c2134a6b828a)) (q (w 0xf60af803d02da 0x57e15782cd02c9 0x22b201cc0390195 0x26a43cb40cb81ba) (w 0xfa41e640dd81e2 0x87439e8243134e 0x20c004416583b6 0xc0c1c9416d8102)))) (q (q (q (w 0x26a609a84c4915b 0x29b633b86870ce5 0x29be32381350ce1 0x19bc31588750ce9) (w 0x21d633e86790cce 0x2682405c0f11015 0x29b433a49a1839e 0x2e41c68a3c94db)) (q (w 0x2236446892a94e3 0x1e42439c2b110e5 0x4741674a7387de 0x157253ac21b0f1a) (w 0x13b4259844106d2 0x7e40f3444189d6 0x21ca53bc78d0f6a 0x12c6158843d0962))) (q (q (w 0x224cec99d0965 0x3d42e8823f1396 0x3242128a230eb6 0x76c139802f08b2) (w 0x22064c29f138e 0x29c63e482d314e2 0x3d21b6c1b106d9 0x29ee3c68a7983a6)) (q (w 0x29c253ec0c704c9 0x9cc0ad816100d2 0x76c4ff89c70eb6 0x59c0de415b853e) (w 0x22864508464837b 0xada538c1f50f19 0xb543a381b1143e 0x260c4b44a1f85a2))))) (q (q (q (q (w 0x26cc47749838f1a 0x247a53fc6730cd6 0x1244476491f8856 0x198c33486650cc2) (w 0x2a06215877691db 0x196a44bc8dd112d 0xcb45054a838e12 0x1b3a196c4450886)) (q (w 0x81402e4445855e 0x8160d88a6480bb 0x28422bac3b70ae9 0x3cc25846cf89fa) (w 0x267e031899e8963 0x1e6a093c24f024d 0x13f434a479b839e 0x24e627c89388d2b))) (q (q (w 0x7c22b9c3ab0ae5 0x36450741f181e6 0xe3e1c7827481b3 0x253a450c4f31141) (w 0x12a42b9494f876e 0x1bee27d86fa8ae7 0x1f120bec23b02f9 0x13d43b147c589f6)) (q (w 0x19d453f86628ec7 0x28460b080f49417 0x3324adc1b112b5 0x8fc49e40cd8476) (w 0x2a1607388f694ff 0x28440b08a5314fd 0x294e14f890b102e 0xe541c881dd1285)))) (q (q (q (w 0x275c47d4943891a 0xe742de4a7f8baa 0x187c4d48616950f 0x10ac2cb89389353) (w 0x24a611d89288b2f 0x212a280c5010ff9 0x1a1c4c64317862e 0xd041e14a898f22)) (q (w 0xa6453380f49517 0x26b42354a8d82c6 0x242c4ea843d1422 0x2c18d82d6951f) (w 0x10ac09a8711083a 0xfbc1fc849b0017 0x1e44260898d07f6 0x1dc42c286850b22))) (q (q (w 0xf2a16bc5cd0a5e 0x10ac4fd86a3050a 0x80c1fe8a2c850b 0x25c2a141d383a6) (w 0x3b41d085268797 0x5c422c43fd913e 0x86c13481848a4f 0x1a8e22b86128a87)) (q (w 0x264e3c88a891325 0x2a26334828911d9 0x17a42fb89910bf5 0x17de22a86128bd3) (w 0x29b22fdc23b05a1 0x114430949919326 0x1da454387089327 0x68c0cf88b294db)))))) (q (q (q (q (q (w 0x14e2459c2d505a2 0x3743c64539855e 0xf340ed89a708a2 0x165c30f4a87889a) (w 0x189447a861d0c4e 0x1eb410d459781ce 0x61c2cb86128f5b 0x81610288f49523)) (q (w 0xeb41d4809105bd 0x2a4e39f83c3077e 0x165e2cb80e713ad 0x12fa4ebc3ef0c39) (w 0x16444eb8463123e 0x179a54ac6850b5a 0x2a5454bc98d11f6 0x23da54ac6850b22))) (q (q (w 0x29fa4e1ca851386 0x1884312861d07de 0x299653288f694ff 0x2a664e1823f0476) (w 0x2a1454dc8bd05a5 0x184c4e1823f1532 0x12441e489629387 0x18844ef861c9533)) (q (w 0x73c4efc21b01ee 0x2a762e585790a42 0xa642a180ff01e9 0x18944d78a9d059e) (w 0xb843ee45439386 0x270c4d580f48fbb 0x150e2a1823f0476 0x20c40c186d912ed)))) (q (q (q (w 0xf342a189a703b6 0x184a2a1c9c308aa 0x43a2cbc2d50b2e 0x87c08e810f8e2e) (w 0x4744c149ab80fe 0x3c453849c392d2 0x165c54882d11386 0x18f454486068b2f)) (q (w 0x29c4499893894e3 0x1a142dc859101c2 0x282c3428591152e 0x61c0df87710b3e) (w 0x165c4ef8543034e 0x2a262a185cb0af2 0x602548c3c90ce1 0x6062a185971512))) (q (q (w 0x19d43378a090bc9 0x61c0d381810cfa 0xf720c0c5430b2e 0x3dc10c806b0fee) (w 0x165e0fa896903ce 0x172c2bc83ef13be 0xd8407b8a0c8fef 0x6fc0e188510436)) (q (w 0x136421884330792 0x19ac505864113ba 0x23b43fb86731366 0x172c2dc859f0af2) (w 0xd8613d86850ee2 0x172c2bc85970f59 0x19c4334898d0792 0x1a22219c67b0cee))))) (q (q (q (q (w 0x3dc1ed83f307e2 0x125c18e813314d2 0x136426e841b0932 0xf242dc868b0e02) (w 0x19bc34288d90856 0x19e433a86670c8a 0xb3c13d843306c2 0x23d2099c1810a86)) (q (w 0x184c07a81ab152a 0x8fc11d82230a42 0x21d20c0c133030e 0x4cc2a181811332) (w 0xd860708a928303 0x38453682890c19 0x190c230833b0786 0x1644248891f0cda))) (q (q (w 0x1a142d684bf0b72 0x10cc377867a8867 0x1a142d683ef097e 0x10ce09982230a86) (w 0x1a142dc836114e1 0x10c41d08776892f 0x70c1b083f50c16 0x282c32084bf06fa)) (q (w 0x19dc4d9866b0bea 0x53c24b84330ce6 0x26442d6859f01ea 0x88c2a186850ee2) (w 0x4cc11f82410476 0xd9424c86888387 0xa2444f84d9063a 0x183c15787d6863b)))) (q (q (q (w 0x10ac1f983f1063a 0x1a142dc814f0792 0xf621b0c8d90e02 0x10641b08769066a) (w 0x10ac1e4868b0e02 0x191433780f511b2 0x19e433e86750cce 0x8ec11f81810386)) (q (w 0x29b2099c5430266 0x61c167827b07de 0x189c30f842b1272 0x187434285910b72) (w 0x13644e086568303 0x70e144889f073e 0xd8630981351109 0x1dea0c0c1810c41))) (q (q (w 0xe86342859107de 0xdfc1be80eb0015 0x19842f982d7050a 0x16141d086690c7a) (w 0x1dc429885910b72 0x148430984f10d0a 0x4cc2398543040e 0x61c120823b0446)) (q (w 0x185a005c181059a 0x12c2e940eb8a86 0x29b407380e10512 0xcec23183c30ed2) (w 0x1a143b486db0b72 0xfbc21580eb11b2 0x3d2025c6270c3e 0x181c07082d3055e))))))))) (q (q (q (q (q (q (q (q (w 0x10ac34285b90386 0x12c334863d0cc2 0x8ec0998543079a 0x18840058181047e) (w 0x13644e089b48017 0x12e3078289113e 0x22cc13d818706c1 0x13c407082d105aa)) (q (w 0xf5c26240eb8c8a 0x118c309862b13f6 0x3841698187033e 0x8ec11f80f5055e) (w 0x1c042dc804b01d6 0x191446c86850db6 0x19f433a866f0856 0xf34099800b0cce))) (q (q (w 0x11543c6400b8a86 0x58c08e82b703ea 0x12e16882d514d2 0xada075ca5f1385) (w 0x165c3c680f101de 0x1154099c0eb059e 0x187446c868b07de 0x6062a1800b01ce)) (q (w 0x2a0e1c34b0785 0x1882025c5430096 0xada025c04b0302 0xb4450f87470e62) (w 0x11543098a8508aa 0x189c00585430096 0x12443478a5a8097 0x11ba0c0c2230c86)))) (q (q (q (w 0x275c25f42858922 0x1a142d680e7050a 0x12c111800b0bee 0x1dac23042858c42) (w 0xb5e1f784bf08ce 0x1994303828913b9 0xe742f4837f05ae 0x9041e183bf0676)) (q (w 0x16e42d682231322 0x60446c86db0d0a 0x17dc2a1804b050a 0xe744ee43618016) (w 0x182c1d0c3bf0512 0x12c0c083610ce6 0x60631382850a86 0x16b41e1833b05ad))) (q (q (w 0x29cc342837f0b22 0xa16111863d0bde 0xcec16b82ed0abd 0x1a142d683c30e7e) (w 0x127444983fc85af 0x13041fd83f90936 0xd8634285b90f22 0x1274449818d1141)) (q (w 0xcec1ce84db113e 0xdfc1be83c3077e 0x17cc144814f06c2 0x16e416b860701ea) (w 0x63646c86850db6 0xb5e49787ab0785 0x88c542818d0509 0x12c11f82410476))))) (q (q (q (q (w 0x2c0c084550c26 0x12e31386210a86 0xfbc46c86db0ef5 0x81430e82d5030e) (w 0x38416882d50556 0x164453f41818c26 0x8fc07a80cb0d0a 0x184c02581810476)) (q (w 0x1894313800b08aa 0x12e54286128017 0x220c0c23f1015 0x20c04080f513fe) (w 0x115c0b280dd1342 0xe4206ec45303b6 0xe7c1e5416586ae 0x185c30f85fd0c36))) (q (q (w 0x121c1f3837a831b 0x81642e86a1042a 0x2c120c4570095 0xb9439f81c2850b) (w 0x1fac082812907d6 0x256c07a41c385aa 0xa6416a81630386 0x114c1e8828505a2)) (q (w 0x26a430941c38016 0x70c53480f708a6 0x2c16882d5030e 0x298407a41c3850a) (w 0x8fc11d82851212 0xa243ba41c38386 0x188c2fe842b0dde 0x188431386170c3e)))) (q (q (q (w 0xd8639b83408557 0x2c22981c30555 0x6360c686208387 0xb540b181d3056d) (w 0xd5c10241d385a2 0x634309420588a6 0x3740e982050c4e 0xa1400581c308a6)) (q (w 0x3d206ec00b08ae 0xb7a0c6c8b50bf6 0x32c0c641c39022 0x374142890912b6) (w 0xb42005c00b08ae 0x1abc26189971176 0x22b2065c00b0096 0x22c206ec095069a))) (q (q (w 0xe8431341d38476 0x32c30b85fd0c46 0x1abc0c640cb8096 0x12c065800b088a) (w 0x31c44540cb8c4a 0x187c30d8289026a 0x81630b85fd0c4e 0x250c142c74f0f51)) (q (w 0x81430942ab86ae 0x2a1c22683cd0556 0x632065c0cb0016 0x12c35780cb088a) (w 0x1144005844f0016 0x27341ba400b8016 0x21b4508846b042a 0x220448589d501de)))))) (q (q (q (q (q (w 0x32e14f89a114a6 0x636166836d1211 0x24f4102c98113d9 0xa7c06584b1031a) (w 0x8fc54740cb8016 0x32c169892905a2 0x2c064800b053e 0x3d411d88968197)) (q (w 0x63614f870303e2 0x9cc017815b0299 0x11340ed89c7079a 0x2c14f80cb031a) (w 0x27540bf86d88197 0x2844435414d853e 0x24f44c0823f1216 0x32c22a829f029a))) (q (q (w 0x1e5c07a414d8016 0xf344048183027a 0x53422a81db138e 0x2c14f80cb08a2) (w 0xb3407380ea8197 0x3ac10282ce81d7 0x2c06584590962 0x3344f682d081d7)) (q (w 0x2c22c84b101d6 0x27b44e182d481d7 0x12c407582ad0096 0x3ae065800b08b2) (w 0x5361ab83a71285 0x1d1c47b81b114f5 0x184c02580eb05aa 0x17f406885d481d7)))) (q (q (q (w 0x299430940d18bd6 0x3ac11f80cd05a6 0x8fc444800b0096 0x2c02580cd01d6) (w 0x56e0d182d481d7 0x185a0c6c0c70c35 0x25b43c942058196 0x186c36b80c70612)) (q (w 0x10a43fa423b8c3e 0xeec19d895f08c2 0x15e436d823b074e 0x173c2e585cd0a4a) (w 0x39c07083ef040a 0x189400580eb08aa 0xcf419c42058c3a 0x175430d80c70612))) (q (q (w 0x173c2b285250c3e 0x8140a684550c2e 0xf3406580e101ce 0x32e00580eb08aa) (w 0x81635b895d01e9 0x2c07580cb019a 0x3ae35b80f48197 0x3d2065c0cb0c41)) (q (w 0x12c35780cd0da2 0x32c22880cb0016 0x8ee1588a068197 0x334484895b01ea) (w 0x32c22b800b0096 0x32e04086ba8017 0x25da19cc75f02f5 0x76c3b683cd0f36))))) (q (q (q (q (w 0x76c395873c86db 0xdf6189845886f7 0x52c42588e511cd 0xdf61e780a906fa) (w 0xdfe110806b1065 0xe8613a82a7147d 0xe861d08141147d 0x9cc1e5c1d90011)) (q (w 0xfd62ac869487e7 0xbaa1fcc3530915 0x7741ae43fb8d4a 0xd7c16d898486bb) (w 0x16d430f43fd86ea 0xfce44a83f28863 0x22aa219c5d111a9 0xdb4004444583f2))) (q (q (w 0x11be22888d486db 0x187a033c067130d 0xf244cd4497929e 0x13060df89608963) (w 0xb7c42d87871281 0x1441944c38e96 0x150c13582208a87 0xd4400b82e70986)) (q (w 0xdd44df8379071a 0x1c8a2a1c8350106 0xd7c1dd836908d2 0xb9c059873d11c2) (w 0x20c1ba8379002e 0x11a600288350a86 0xb9c16f87b111f9 0x20c1ba837906a2)))) (q (q (q (w 0xedc30d446988d2 0x207a234c469076f 0x150e00a837906a2 0xeec2afc34111ed) (w 0x25e430982dd0b2f 0x20c0028543074a 0x17c04645d1937e 0xd0443280a501a2)) (q (w 0xb6406783bd064a 0x186202fc3a505ba 0x6140c382cd0fe2 0xeec1cb833b04de) (w 0x17c22c873f0e32 0x87c111862107de 0xde400b80110442 0x18742a182dd074a))) (q (q (w 0x11a427785d10c4a 0x37c47b40118106 0xb741d2874a802f 0x20d400880830a86) (w 0xd5c38a85428023 0x2ac3e0890880bf 0x20c008854311fe 0x9bc3c3884a811b)) (q (w 0x23fc18687170442 0x4402f808d0a86 0xedc00884550106 0x17e4bd86008023) (w 0xb7a046c14704f1 0x133c3d440ab92e6 0x1d5c1ca8751074e 0x2ac155430d86ae))))))) (q (q (q (q (q (q (w 0xe440a683a50746 0x2418680310146 0x12343ad8375042a 0x2ae1ab801106ba) (w 0x17e02f80c30dcd 0xb5c1118619019e 0x1e2a0a6c9730fe6 0x122c247814d08aa)) (q (w 0xe7438780a30ac6 0xe8c16f86270bc6 0x241898391074e 0xf3438a801110f6) (w 0x9920a6c3570156 0x39c30b86190186 0x1c3c04a82d711ee 0x17dc1ab8391074e))) (q (q (w 0x18943c9857d0a22 0x6fc2408215099a 0x158c17083c7029a 0x18742f1870f0146) (w 0xe441d182df0c42 0x4443d80090626 0xf3438a83750cfe 0xfe2061c3570156)) (q (w 0x1294391414d8952 0x7741ad848c8557 0x30e06183b683bb 0xedc06580110011) (w 0x1e4c4008476861b 0xf242dc85770b8e 0x3cc0b5844086bb 0x15741a887f5088e)))) (q (q (q (w 0xeec41683bd874e 0xad401c43f9874e 0x3a403880f50146 0x1c3f988430f06) (w 0x79c4ac80e88073 0x12bc1cb80a90146 0x1fa439187a1061e 0xefc1a0803905f6)) (q (w 0x1fc1fc88710776 0x30c18683a7000e 0x79e41783bc8073 0xe41dd83fb06f1) (w 0xc0201cc011074e 0xb3a00ec40f003a 0x1ff215ac2b71386 0xc3c1c8435d86ba))) (q (q (w 0x160c36b8766877b 0x13bc21584610b22 0x171c1a6847687f3 0x118418185910722) (w 0x13bc1f7849107f2 0xfe6311861f0856 0x189442787e310b5 0x18741dd833b07f2)) (q (w 0xe41fcc6270c42 0x12441ae43fb8186 0x135c289847686bb 0x4fc01a440f89de) (w 0x3a44fa80f5006e 0x103c24787b50996 0x23841c5807f08b2 0x237c20683c3069a))))) (q (q (q (q (w 0x10ac41b884f12ca 0xc341d282df0752 0xe741ae86250746 0x187c061862307f6) (w 0x187431080390c4e 0x11542cb8612806b 0xc4c1d3839106a2 0x165201bc30d006a)) (q (w 0x189411183ef0922 0xb7c074884f14d6 0x1e1c19d83410dba 0x10cc03f83bb077e) (w 0xbc42584550852 0xe441cb83510146 0xf3c00884ef1026 0x188c310861d0626))) (q (q (w 0xd401b86270186 0x39c0994039861a 0x246425f86190446 0x16fc2bb86db0d06) (w 0x13bc26b85b90b82 0xad2051c3ef0186 0x7407480f1047e 0x17e11c805e803b)) (q (w 0xe6c07383710039 0x51402f802f0c32 0x33c05184291096 0xe74310861d0786) (w 0xe8c1d282df0752 0x235403f85eb0c26 0xe422a800706fa 0x189424880110626)))) (q (q (q (w 0xdc31380c30c46 0xe8c2af830d006a 0xd401c84550c26 0x28e1218a76803b) (w 0xac0a281bb009d 0x166c11183f48057 0x10a407984631306 0x644015884b0896)) (q (w 0x33c051861901d2 0x103417f87130786 0x7441b884f07da 0x184c1be88d500fe) (w 0xe8c1d482df08aa 0x188401b8039074a 0x4427780350626 0xc3400380c3079e))) (q (q (w 0x213c1a5401d876e 0xd610b84ce8057 0xde18780a9072d 0x17c01cca850c31) (w 0x32c237807f0bd6 0x33c22886130022 0x2ac31186270922 0x17e1db801d1242)) (q (w 0x6fc13d859d11dd 0x28e277827904ea 0x6d40dc89ab01d1 0x3d4205870308e2) (w 0x153413d8273039e 0xd3423b85c70b72 0xcc0a0839b0892 0x124402f80a90146)))))) (q (q (q (q (q (w 0xb7c1e188390c4a 0xe941d183a90c4e 0x188c1dd839d074e 0x1144490861f0156) (w 0x2430e801d089a 0x17e00883b70196 0xd0c1db87e3067d 0x1bfa00ec01d00be)) (q (w 0xde01b800906b2 0x2a1430c82390d29 0x17ac3fe85c30ab2 0xde433f807f0c46) (w 0x7406782df05ca 0xe941ce861f0c42 0x17e1d386270746 0x184a051c3bd0ab9))) (q (q (w 0x115c22983c300be 0x17e31283bb003a 0xb94201867f106d 0xe9c1d283a305be) (w 0xedc00e805f0776 0x2ae227801c80bf 0xc4c1c8405f80be 0xd442af40c38aba)) (q (w 0x2422986130146 0x17c00e80cb08ae 0x2782008c011076e 0x189430981930a02) (w 0x1eac42784570c46 0x189c1a082df0baa 0xe741d383a50746 0x741db86210022)))) (q (q (q (w 0x46055805f0676 0x184468401d8c2a 0xc941c9405f800e 0xdd449b806100be) (w 0xc742fe405f8022 0x118408c819707e2 0x1b6c38085b90e22 0xd3423e85a30b8e)) (q (w 0x39c07285d500be 0x740e484ef01c2 0xf24215833b0c2e 0xd14391405f8c3e) (w 0x258c2ea8625091e 0x1864141850d1532 0x72427780cf00be 0x10ac19d8617003a))) (q (q (w 0x187c30e83c90c42 0xfb407b83ea80bf 0x32e3e5855c8157 0x17c099c8f70d45) (w 0x32c1a88341067e 0x25437c405f84ba 0xc94261839704f6 0x1d452b413f85b2)) (q (w 0x4fc16f86a5139e 0x11f42d285410a22 0x184c22b861d0792 0x17c31381e711ee) (w 0x7431181c9077e 0xcfc1a0834d0c3e 0x17e1dd80cb06a2 0x134c1fc83410265))))) (q (q (q (q (w 0xeec0658351067e 0x1f2439382e88267 0xc943c38037072e 0x21044e7413f877e) (w 0x4fc16f82e505f6 0x23a09fc34108ae 0x3d403e82550036 0xaa4153805d01d2)) (q (w 0x130c39183970f92 0xb641928787006e 0xeec1df8341067e 0x24ec235401b908e) (w 0x15642d786190f92 0x88c24784770b4a 0xb7c17d89cf098e 0x79409f861d0036))) (q (q (w 0xefc0f380cf108e 0x17c30b81330c4e 0xf4430f86230022 0xcfc3108359069a) (w 0x32c1a883410baa 0x30c3f2401b8776 0x541ba8715072a 0x17ac0728618806f)) (q (w 0x17600e8231045e 0xd0402fc4551211 0xeec00d803706a2 0xdd403089368037) (w 0xeda01bc011072a 0x1e4004401b8036 0xc44df803706ea 0x6c1ab83950722)))) (q (q (q (w 0xc606583ba8037 0x187200dc01b076d 0x123c201842b081e 0x132c2678621069a) (w 0x174312883912e6 0x188c00d839d0786 0x12fa01bc2230c4e 0x1504341820f0156)) (q (w 0x1ff403a85c30b7e 0x113c172862106f2 0x7400d839d09de 0x1f631384910c3e) (w 0x15ec22880fb0c25 0xdd41b9807505c2 0xe2047c61d003a 0x11440c38613058a))) (q (q (w 0x16b425f83ed08e2 0x16942e384290ab2 0x23c1a68477081e 0xe74277835d0c42) (w 0x189c24883c3019e 0x18741e4801b074e 0xb7c1d3807d0c3e 0xe600d83a50746)) (q (w 0x185c0e486e513c9 0x132c04582571236 0x1d41e4840f091e 0x18741a68359071a) (w 0x100c4b288df0856 0x189441c81ff0c42 0xe7400883c30072 0xf44313801d0c46)))))))) (q (q (q (q (q (q (q (w 0xe8c16f861f006e 0xde00d83a7074a 0x3ec0e4853b0421 0x115413986130c2e) (w 0x237c0fc861d00ea 0x123c42b84b50806 0x132c267834d071a 0xf0c02e862512e6)) (q (w 0xb7c00e8623074e 0xdc00d83a3074a 0x1f7436940398446 0x115430980fb041e) (w 0x16cc2d685410aee 0x113431083ef097e 0x7427784530c3a 0x189c2488039006e))) (q (q (w 0x23e311801b074e 0x7407d8a850671 0x17540c9871e8157 0x186421380e70852) (w 0x15440558695025e 0x83c29f80b10a5e 0x1d422a861301f6 0x237c30e83cf0716)) (q (w 0x7fc310840312ca 0x33c04786251072 0x189c00e839d0786 0xe8c1d282df074e) (w 0xde01c80370036 0x18c4b9808b126d 0xdd400888c90f52 0xe9416f83a705ae)))) (q (q (q (w 0x6c1d483570746 0xe601b89210023 0x16b41068739097d 0x1e4c2be85770a82) (w 0x74277805d07de 0x23e376861280bb 0x25cc111857b01f6 0xe4310805d0c4a)) (q (w 0xea416b8011078e 0xe9c00e837500ea 0x19fc172861d05c2 0x6c1d183a505be) (w 0x1862008c03706ae 0x8c411785eb00b6 0xb7c17e83b90446 0x1f201bc3a3074a))) (q (q (w 0xe6229862307a2 0x11542a086f50c25 0xfbc30f84bf0b66 0xdc01c861d06ba) (w 0x213c03a86250922 0x188c1ce84ef0d4a 0x18841d38627003a 0xe8c1d282df067e)) (q (w 0xb7a00ec0110036 0xe94008801d0f56 0x1c8a008c01b0746 0x1424496401b9376) (w 0xeda00ec0db0116 0xa4c38440118022 0xe6469867e806f 0x132c3aa87210911))))) (q (q (q (q (w 0x175c367863480b7 0x1f63dd855a80bb 0xc62055c2f506e5 0x120c01640b1864a) (w 0x30e0088684805b 0x19da065c5f10c59 0xc52099c4f909e6 0x2a0c32c413f864e)) (q (w 0x65e008870a828b 0x188421584f50f71 0x4430d861f0bfa 0x13cc27a8674836b) (w 0x6ee218861a8373 0x1c220f3c0110b9d 0xa24287420d8fa2 0x85e1848011012e))) (q (q (w 0x196c302842b0b75 0x1c2211fc0110372 0x16e420e894f04c2 0x173c34287010a4a) (w 0x4421584f511b2 0xa0c0a242618612 0x83438842b58c92 0x442b687c6841b)) (q (w 0x187c36f85fc85af 0xd341c2856f0a22 0x24b4063844f0ef2 0x442288613073a) (w 0xba622686270c36 0x11441e180170c25 0xba617483ad067e 0x1e0a17ec1b31261)))) (q (q (q (w 0x98430442ff8812 0x98430f430d8c16 0x986174839d0c42 0xe7413087730569) (w 0xad600882e90372 0xc3e144809705ad 0xdcc18ac34d0375 0xf0c1a0834b05ea)) (q (w 0xc341d683b101c2 0xba40dc839d061e 0xc1c3b3430d856a 0x66c1f7868903de) (w 0x177414387690ec6 0xbb41a281450676 0x1ae424e849b0786 0x2a0407088a70b0a))) (q (q (w 0x6e41ce823f0ee2 0x4432c865d0cb6 0x51617482b5061a 0xb5a0f7c2e90c41) (w 0xc3c3018283018e 0x8fe17481b9073a 0xafc45382ed0869 0x136c24e849b0c32)) (q (w 0x13c42ac839d09ba 0xa1e00887710d72 0xa1c15ac2830c31 0xba40dc81ef047e) (w 0xa1e1a283c2847f 0x17f211fc23f0c49 0xba40dc839d061e 0xb5e1ad81e0857f)))))) (q (q (q (q (q (w 0x66c24d822901d9 0x119c2838305086e 0x2641f7804308c2 0x187430a85d50136) (w 0xdcc1a683850702 0x229c176834505ea 0x15a42c885ad0c42 0xcec22987710d0a)) (q (w 0xe7415f80e10786 0x6e411f800b028a 0x186c312801105d2 0xec44aa84c68087) (w 0x114c1304099875a 0x1c8c14187a48137 0x3b61ce892d0c06 0xbec41e80cf0785))) (q (q (w 0x132c26386190446 0x13c42ac84db091e 0xad400887710d72 0xe7418780ed114e) (w 0x26c00887710d72 0x15c204dc04305d2 0xdd44b9848d00c6 0x1de420b872281db)) (q (w 0x441ce892d018e 0x10ac2a5894e828b 0x8a612389a28337 0x8fe27a84f70c9d) (w 0x210204dc2e90136 0x100c17289cf08fe 0xba422981b484c3 0x70c13083c2836b)))) (q (q (q (w 0xec407088a70132 0x26c22b81b5075a 0xf8c24340998086 0x24cc31041b5898e) (w 0x122412582d684c3 0xad63da84cb090e 0xa24305819b0c11 0x66e1ce80c7028a)) (q (w 0x2cc3ed815f0f79 0x94c1ad808500e2 0x273c07686a50486 0x66c07088a70786) (w 0x1d3c15a848f094e 0x10c04d825d079a 0xf0a038c2e90132 0x131c49682fb01c2))) (q (q (w 0xa242fe40ed8e46 0xba40218099028a 0xf415780c4828b 0x21400180b30fb6) (w 0x94c1b9835b08fe 0x273c17a86a50486 0x51407088a70786 0x97403880ed094e)) (q (w 0x264021809b05d2 0x9443928930807b 0xf427a81ee8087 0x1c60da8372807b) (w 0x186a04cc36706d6 0x37c143403d807a 0xf601e86268137 0x187a059c1330cf9))))) (q (q (q (q (w 0x443f740c58ff2 0x4ce127815a81db 0x125a0a2c3090ecd 0x15a40adc61b018e) (w 0xecc1ce80110ee2 0xa1c068415f807a 0x7be1a285c88337 0x93e36689f90c9d)) (q (w 0x57a157c2e70d35 0x18c246415f8d8e 0x31215fc375118e 0x8e44d240c58022) (w 0x1894140870b0582 0xd341ba86190bfa 0x13c42b48559070a 0xe7400880c70ee2))) (q (q (w 0xba6226824e85af 0xf41d9815f05ae 0x196c513861285af 0x1814140844d08aa) (w 0x1924008803d0766 0x146216bc15f05ae 0x31c3ae42ed8106 0xbd41b9834d060b)) (q (w 0xf41ce86b50786 0xecc00882d7019e 0x3542ee430d807a 0xecc1e186050682) (w 0xba418686490756 0xf40af82d7019e 0x122410a805a82bf 0x237c1e683c3003a)))) (q (q (q (w 0x142435a840305f6 0x57c16bc4a3098e 0x13f43ea42e9807a 0x1864310856f0502) (w 0x4406383850bfa 0xbec1e180cf0c36 0x131c1ce86b5080e 0xd3428482230946)) (q (w 0xba422989650766 0xf40af84a3098e 0xba635a803c82bf 0x184c1748a850d61) (w 0x782186c15f08a2 0x1e61ba848b00f2 0x19aa18cc1350ad5 0x196a18ec66f09f2))) (q (q (w 0x212193c65d09f2 0x54245807900c6 0x44182407986ea 0x13e431243058c36) (w 0x188403c834d060a 0xf3203cca5d04ba 0xb6424383398386 0x238c495435d85b6)) (q (w 0x1444132827b09d2 0xe7406380c50ade 0xf1c18c8612818f 0x2218cc4890e0e) (w 0xc9c18c81bf018e 0xbb418e835d069a 0x2bc03c800b10f6 0xf41ce830d05d2))))))) (q (q (q (q (q (q (w 0x4412e815f027e 0xafa03cc03d0766 0x13e431040af8672 0xd3418280c78c4a) (w 0x2be16c825d015e 0xba405780c70015 0x12a40af839d061a 0xecc008803d00f2)) (q (w 0x39c1434079807a 0x184c35a88f7015f 0x57c03c813f88aa 0x1e4c30e4079807a) (w 0xdca143c6250c42 0x100c1f182df06ce 0x21cc49283cd0662 0xad412580f513de))) (q (q (w 0x128c28484c70eaa 0xf412e815f00f2 0x1e634c864e807b 0x8020afc5ed0589) (w 0x13ec32a42018022 0x1e2a15ac6c50cfa 0x1de2174c59903b6 0xc161ce844f062a)) (q (w 0x512186c92d056a 0x291c5204319878e 0x1ce0088073113a 0x18642f580d30bf9) (w 0xc5618a87a8863b 0x187c3108773006d 0x1e9a193c0110c4e 0x2a042da8585091e)))) (q (q (q (w 0x182c19cc3090ee2 0x186419386110c12 0xc341ce8011056a 0xc9e01e8616861b) (w 0xd7639e871706f5 0x186403985ed0581 0x38c47b4073856a 0xad4278855900e6)) (q (w 0x1d72039c011019e 0xba42128743012a 0x184c15a839d00e6 0x441a683b508aa) (w 0x1f34193844d0ef2 0x248c496830d08a6 0xc3449684530f9a 0xc6424340738c36))) (q (q (w 0x4419c42b5869a 0x104c096847085d3 0xcac1988a8514aa 0x113c30987cd076a) (w 0x4b6039892d08a2 0xd9c1b983e70509 0x2ce0dc80b2850b 0x6e612082851245)) (q (w 0x6e41e687cd0629 0x24b41ce812d0166 0x2a14491412d80e6 0x24b43e684550c26) (w 0x1ce096845300e6 0x1862096c92d0609 0x19220dcc62709ee 0x4b2142c65f09ee))))) (q (q (q (q (w 0x1144025412d8372 0x1f4491812d060b 0x18d203ec073125a 0x25243b085f5045a) (w 0x123c038412d8526 0x1ae406284db069a 0x4b42a885530ace 0x8fc30c85fd0526)) (q (w 0x58c4e340718c4e 0x2b407a802f0666 0x21ec41a8a37003e 0x1c442c885303b6) (w 0x184c30b88f701c6 0x24b401e839d08ae 0x2641da80cf00fa 0x14f44a4401f80e6))) (q (q (w 0x115c14980370c26 0x192432c865b050a 0xe7400f865f0c0a 0x1dc200fc0cf00fa) (w 0x442038c011047e 0x3bc0c28411006a 0xde413882b902c6 0x28f405682eb005e)) (q (w 0x129c22c8617146e 0x1de41ad87230906 0x1cc496803d003e 0x264155401f80fa) (w 0x26627a8620806b 0x1de41a686270376 0xd4491801f0482 0x1cc496839d00fa)))) (q (q (q (w 0x175a01ac44d003f 0x252203ec5df01f6 0x31614986210dd2 0x4460a580ad146d) (w 0x18ec323823f0189 0xf41ce81110c02 0x184c5428613019e 0x120c23f842708aa)) (q (w 0xd4391848f094e 0x1c6c1da89230662 0x114c3bc87cd06b6 0x7e4968073003e) (w 0x220a01aca03126d 0x20c39e40739046 0x27c00440c58216 0x271c433802f013f))) (q (q (w 0x229c00b86b08217 0x446228801f0c26 0xf0a096c0e11465 0x184c00b82858abe) (w 0x5e00f83ad08ae 0x1ce411809f00e5 0x188204fc0a1013d 0xc36313861f028a)) (q (w 0x76c4f381050435 0x2cc1ce81ba820b 0xf343a787a9069a 0xba218ac111002e) (w 0x190427a863f073a 0x15a403842e98c8e 0x120c1398095070a 0x5434d834d00b6)))))) (q (q (q (q (q (w 0x441e6807305ce 0xbec3e984c680b7 0x16c13d80c10786 0x16e00888a7073a) (w 0xdd44b981bf0e09 0x172c1a6850b091a 0x16c33886390b6a 0x4445383cd073a)) (q (w 0xc5401e82e908b2 0x16e00f8111002e 0x1c611f89050ca9 0x1d0c039c1470011) (w 0x7740858459017e 0x16a11fc3cd05da 0xba4453823f00e2 0x7c0888017007a))) (q (q (w 0xb4c290845880b7 0x22e402d829d01c2 0xf400f811105d2 0x186c00b83cd062a) (w 0x17202dc455002f 0x57c31880d907de 0x1a142c88551148e 0x187202ec0110322)) (q (w 0x33c1e1833b0d22 0x2cc310819100ba 0x1a7a02ec6250022 0x15c0004071845e) (w 0xe041c282110616 0xdcc1bc834d00ea 0x3ec36982e105c6 0x193c32586530c5a)))) (q (q (q (w 0x15a4285857900ba 0x2d41ce87710b96 0xf430980110166 0x5c02d811108a6) (w 0x252c3524001803e 0xf0c398812504b2 0x2bc169882505a2 0x229c000829d01c2)) (q (w 0x7c02d8327002e 0x27c1b640018222 0x114c453887b05da 0xc9c00b801f0002) (w 0x82c07d861c8003 0x442e580578a16 0xd9c1b58a0080bb 0x109401689368223))) (q (q (w 0x36c13a88af04e6 0xeb414280c10172 0x4193805b0c26 0x22000c01f002e) (w 0xc9c08580bf0eda 0x229c000887b05da 0x2472000c017003e 0x229c02d86290136)) (q (w 0x172a000c001003e 0x130402e40178022 0x184c1ce83cd0376 0x1864312822f08a2) (w 0x7e30a86c7089e 0x70c1a6824f0375 0x7c1d583af073a 0x1d4410402d8002))))) (q (q (q (w 0x13c41ba848d0a82 0x441ce85b5069a 0x18641e6822f0c3e 0x1f1202dc24f0c4a) (w 0xd4246405d8022 0x7c02d861a8137 0x1c200fc615005a 0x155430e80fb07de)) (q (w 0x1884312822f0d2a 0x113422a8613049e 0x185430c801f08a6 0x17f406a85d4805b) (w 0xeac1e1834100b7 0x1c32038c0cf0002 0x33c03883c30682 0x11541d58613005a))) (q (q (w 0x41d98001003e 0x51c51e8008803f 0xd6c241846b04e6 0x2234370402d853e) (w 0x2038c29f1256 0x28f413940bf8d6a 0xa7c03880850906 0xbec23f83ea8183)) (q (w 0xb4c1e1810d111a 0x30407282af024e 0x113c0e1837906b6 0xb6416d82e508ae) (w 0x2bc4f840c1853e 0x1ab 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138554774364378),(5,1116998822741934174),(8,95),(9,6899911046515666509959),(10,1720455),(11,3440768),(13,76171514204273412019036360),(14,616567589962103741432240218263),(15,9150679556780054806710),(16,747805852612901954708832616486),(21,76171514204273410609610896),(22,5132056293793409725963851672182940),(24,128657626194130),(26,115460936196248),(27,114852565058373786924490781),(28,1094501717742616780),(30,133605495619643),(31,544755279439118145865691332752),(33,136902151053472),(37,12953436321),(43,15533194368767754649647),(45,85771571175457),(46,544971292731113504),(47,1925264),(51,133605830647955),(54,1072091135083769661873400815641),(55,6789217058629136621704),(56,5132063721736688653471193010454680),(57,842269349062525062),(60,8855301932278463569979),(62,8486322008206566809616),(70,842270998598467723),(71,1859630),(72,133055538405577),(73,134706416558269),(76,16107184253),(77,1094498968359321752),(78,1094478076094881946),(79,102814874558598),(81,1053963273782313099),(85,14094573769),(87,13490462865),(88,128656887865482),(89,138555110064257),(95,133605495619784),(96,344406966321064016866246360218265701499036),(97,3383424),(98,1094501715594895495),(99,16644964481),(100,626471110977417097231623184558),(101,9150449851754151936057),(102,1139516820879220896),(104,85772108693537),(106,16174883009),(108,10537345169),(110,990912320115400731),(117,9334921794992907550880),(118,4612194960923368480800),(126,6125540256393235927987932551790632),(128,788223404620783751),(130,75264598429064819509657769),(133,8965964399369407144070),(135,1035923583082487958),(136,1094496219781619895),(147,12953395353),(150,132505379807389),(153,869290946692645017),(155,17531343052985563827470346),(156,32038452888361113923944458),(157,297140974715081595626671513649),(159,139103993307329),(162,13356005721448725102683),(166,139104530112690),(173,12766200861177051578427),(178,133605428519114),(182,12282159242),(190,7121285486199667286183),(192,8929264569304701395113),(198,119857236893723),(203,9150404786065225777184),(205,905311496501919777),(215,132503232192559),(218,9187577560622601748679),(220,16913006721),(221,1053962168162811986),(222,8855504605810728960144),(225,127007821807820),(230,34456525915544702910005266),(233,869295345544462493),(238,133605830877331),(243,3506304),(247,13490135185),(248,9335169527061702738093),(251,136355885326525),(255,1135044011537268948),(256,576496490458251296),(258,9334921796642510594208),(262,7708226831593123118503808989888592),(267,37782879880570133010530333),(276,136901480038553),(285,1139516820207960209),(288,15503728801),(292,106115490029721),(295,136355549544577),(299,9187577530932499062936),(301,1116998273120706712),(304,131957099831405),(323,13208985781440458014790),(331,37478951172067865624117276),(341,9187573055373639852232),(346,896342341883292443312474775635),(351,1094498968359354550),(363,76473745663677369801195712),(374,13490380935),(382,1121528811319795872),(383,136905372393641),(386,16174817441),(390,13356577748428912345179),(391,73446966471072129072193565),(395,73148720008353628869181578),(398,105563586494497),(401,36271648864101102147436584),(403,133605495619770),(406,9298240007368015610001),(407,923341288442667156),(415,16174973137),(416,14228791441),(430,8966153550553756844182),(432,114909703749777),(433,921139219441970303187357696050),(443,1103515514603880598),(445,73450729886136376067539078),(447,8929174493463661822102),(451,517286689427102108695301729244003095109658),(455,8154375214670621786268),(460,8670960626972128403595),(464,9334894775043940892811),(482,139104932995265),(485,842273747645841542),(495,891425031574052344718489354278),(505,6936818045462168944774),(507,13208413748962376736809),(510,8929260079446553149574),(511,38689574254271261716135983),(512,136905372786872),(529,15906463915),(540,37480722275684918531293224),(546,139102986346675),(548,1135037413930541228),(565,1139516821147631786),(566,1139544861982597307),(570,63145348290971402350547985950191345693),(578,9187573052623585460403),(591,13208337187768711438383),(592,1666466566462398514),(600,13355960682153648021546),(606,1020120928945452853645913292880),(610,4722789847626051567654),(612,1139547611231748280),(616,136904768422005),(632,28992077918),(639,213856219643910),(641,213308745809960),(642,224853617901608),(644,139104933011640),(645,3449143),(646,309519165923712737481087778833),(648,3547451),(650,103916399558813),(651,216057524879400),(653,220455571390504),(654,1914089222441812010),(655,164380478373928),(656,106114953126063),(657,218258695880776),(658,3514715),(659,131957100691503),(660,1121502422705299632),(662,2941231),(663,3481903),(664,3547439),(665,3186995),(666,1139516821147631770),(667,136355885244595),(668,869290946961080477),(672,3547447),(674,3416379),(679,66497856896835771717288075),(684,3547457),(685,133606099558600),(686,1053963273782313164),(687,14228791343),(688,1139544860908806301),(689,1058466323049701515),(690,3514703),(691,3383643),(692,3416411),(697,9335147007963584700620),(698,1504261105521393734),(699,3383655),(700,3449191),(706,3416427),(707,134702725243050),(711,7627097171416228316220263823319101),(716,1099011914909311159),(719,3416435),(720,3449203),(725,96718788228419618752167965),(728,14832853192),(731,8633923006042299809964),(734,1802321),(738,4612109392529710120989),(742,28455207006),(748,102264245534767),(753,133606300934345),(758,1116992773347090489),(763,1925166),(764,9150404794861318774800),(832,8486340029205837258813),(833,3449209),(835,4612231017210527285304),(836,3099395317540793450536),(837,3481959),(838,38689869460746878073749542),(841,11142297321521979711530),(842,11806425149669892284448),(843,4722789852024635015190),(846,1094477525801844870),(849,1892398),(851,9003105606937009922230),(852,9335151508261589835914),(853,1139513522008596634),(854,103914385932352),(855,1085473625350676640),(856,16174882976),(857,76169447916704787734986908),(858,16980353224),(859,1139516820342284448),(860,3416445),(862,1139547611231699122),(863,139104395960529),(864,16912490617),(865,139104932995244),(867,16644571265),(868,139104932995256),(869,139104933011688),(871,1657386792259166225),(872,1139543209829310624),(873,13208413754460270542886),(874,128650578813027),(875,133056611278947),(877,3481969),(881,96718788228417968880746513),(885,102816753819802),(886,1859759),(887,138555109056627),(888,9150639008432972570679),(889,13651153631026661179442),(891,13208332681418425950255),(893,96718529974000387191210001),(894,105561236906039),(896,3481963),(900,14020088508102268911676),(910,8634112159971199967296),(913,1121530463741853896),(914,136901547139241),(916,1914089222441615402),(918,1053958323832209555),(919,106115020226720),(921,1135043461982617789),(922,16107872413),(925,1139544311555645621),(926,1094477526070509718),(927,1679520),(928,100617260679225),(929,1094477526070542490),(930,869297544030929050),(931,106115221528736),(932,15975398314778928013338),(933,16175038676),(934,16309248150),(935,133605831188693),(937,139104597270716),(938,16712106153),(940,851278746333962378),(941,1094498968359362743),(944,11806479192865420607517),(945,4612194984015461744688),(946,316946806196318507277968867360),(947,13356005721448725102666),(948,4612194984016132948048),(951,1035925232752582790),(952,27918336094),(956,15436759240),(958,16309248205),(959,106113609965617),(960,13872496542763753201720),(961,136904768413865),(962,15906603213),(963,1941709),(964,15906537672),(966,8486331036855090659496),(967,9187559539076058734792),(969,13208413754460270772294),(970,824256049930616982),(972,37783212016548400826384464),(974,136905574195431),(975,1139547611231781084),(976,1080992019110232231),(977,623997044361407791257462661287),(980,9298276039463033012434),(981,133605361328329),(983,133605831123122),(985,96718234826095207838384153),(986,136905573802167),(987,9335151511563212128460),(991,132505916383377),(992,13758603409),(993,75262421235841874316984368),(998,126458669998280),(999,106114684551229),(1004,1121502422503948460),(1005,136902151184556),(1007,1666466560019808338),(1008,97021019953570592118505501),(1010,85222285721734),(1011,14094131338),(1012,76473745650166570851860680),(1013,72542670448848202592682128),(1014,114857139918467956908458041),(1016,316946806048744554688024018976),(1017,136904768495799),(1018,9335169527061367455956),(1021,37480832969660159670714408),(1023,1622099),(1025,133055538430150),(1026,1085473625686147217),(1027,139104530219221),(1030,1085473625417711761),(1031,1228871),(1034,7822248250200070234248),(1035,1139516821147566234),(1036,986391685037965469),(1037,1089975025887764626),(1038,8929066404872709161106),(1041,846779546028187787),(1042,1058449279075721355),(1043,15200693613226860347424),(1044,133056410894537),(1045,1139547611231649980),(1048,1094477526137757862),(1051,1135044011537268957),(1052,1135044011537342665),(1053,136904768495769),(1054,96718788498638895130804256),(1055,11806479192865622065184),(1058,1139539913106481325),(1060,8929070911221921120426),(1061,1090000867967975594),(1062,9298280542511965020361),(1063,1135044011537080521),(1064,4722888963654916227154),(1065,136905506611381),(1066,13288783955),(1068,136904701305001),(1069,76171514204273412018962632),(1071,8892393620597372199057),(1072,139104597278893),(1073,130306826453197),(1075,1094478076094898330),(1076,6494033124652764766344),(1079,73450729886136926427529384),(1080,1139547611030405333),(1081,1139544861915488429),(1083,7464543302034975121872213387386988),(1084,1121502422705299616),(1086,851282596369686674),(1087,1094477525197996179),(1088,626472622208523650349258932396),(1091,139104932528309),(1094,9335151511563211866289),(1095,76171514204262964175241376),(1096,1121523863517569184),(1100,1058448728716075162),(1101,94018647244934),(1103,114852675792881974466011165),(1105,11806479223652350337056),(1106,1747432393037717551),(1107,14832697501),(1108,102816485294234),(1111,1094478076094660755),(1114,106115557032093),(1115,139102986313901),(1116,1121529913046163637),(1117,869298644482097320),(1118,106115557187752),(1119,103366643761299),(1120,13651113095330338922551),(1121,1103514961828012178),(1122,6899906535768877908119),(1124,133605831172274),(1125,133605831172277),(1126,8966135553747634798738),(1127,8929066404873044705419),(1131,1878064824006098994),(1133,11437499272096421175334),(1134,1085473625619234989),(1135,15638012054),(1140,96718677547955175890878481),(1141,1139531665762648237),(1144,9335174031210079281335),(1145,9335174031210683580598),(1146,131951059927087),(1147,1179695),(1148,4612109392530448465962),(1149,13577380161131920097297),(1152,134156727894235),(1153,100617260753031),(1155,13577366650333306880080),(1156,1425552),(1157,9335169527061367193780),(1158,9298276039463032791218),(1159,102816753819818),(1160,76473487157030168680571050),(1161,101716571013289),(1162,616567590367932117104318840988),(1163,1053962723422060682),(1168,1974499),(1169,1135026967093182620),(1170,1139547611231781052),(1171,8486321992267675230262),(1173,9335151511563211866284),(1175,1135026966354985116),(1176,1121502421899878560),(1178,1310813),(1180,13577348635934797389872),(1181,1080994218401956011),(1182,1139516821147680944),(1183,9187564045973885362352),(1186,1139547610761617589),(1187,1139547611097538781),(1188,96718788444595699669393440),(1190,14630608971),(1191,1558304301117038618),(1192,8929260079450714431688),(1193,13355929156955920621615),(1195,9187347846252058771629),(1196,1121502422369714342),(1197,869295344739156113),(1198,869295345141883040),(1199,131955691233424),(1202,15638249682),(1203,1139516820946280621),(1204,8929061902373466046630),(1205,96768768655403),(1207,16174948399),(1208,136902151209113),(1209,136903292166328),(1210,14698152093),(1214,13208386729564038815782),(1215,1139516820879220912),(1217,599232499111769452597506064552),(1220,12953329680),(1221,106113677533265),(1223,131955691249808),(1225,1974318),(1226,9150639029324163661929),(1230,1117027414004105366),(1231,103366643605651),(1233,101167352135833),(1234,12282159128),(1235,76171477315281164759933111),(1238,842273747646120104),(1239,869297544769167533),(1240,1135041812513841332),(1243,1121502422705234089),(1244,8043694750228364476572),(1246,113643749955257346237980728),(1247,16309248135),(1250,7121285486199533084817),(1251,1094478076094898346),(1252,842270998262898835),(1253,1094477526137757831),(1255,136903225057464),(1256,9298262511619103187123),(1257,1878064824006230066),(1260,120410617364555),(1261,101167352135827),(1262,4612231017210527318076),(1264,1892458),(1265,106114684625049),(1266,11437499272096421175318),(1267,136901614297260),(1268,1139513522210095258),(1269,846779546028318867),(1271,139101174472872),(1273,136905372401833),(1275,8855301948225745174700),(1278,869298093920878737),(1280,1099011913835569335),(1282,124806113878154),(1287,10738704529),(1288,130304208887976),(1289,139104932602037),(1290,136905506693301),(1291,38689869402176441069002778),(1292,950361788171845811),(1293,16980336800),(1294,16980181152),(1296,9335174029561348661427),(1297,1139544311555612853),(1298,13429788193594314154028),(1299,4169387534761486311456),(1300,76473745650166568704188588),(1301,7261399777570449922909246547361830),(1302,103916131229862),(1303,139103053684881),(1304,14765203601),(1306,132505983516829),(1308,76473745650164370754699433),(1309,9298262516566905512115),(1310,119857237680263),(1313,139104932765880),(1314,9335147005211651268781),(1315,36574175430877293685628960),(1316,76171514069136283052466355),(1317,138548129792047),(1318,98967926169768),(1319,106114751733807),(1320,108203104088588605979025455),(1322,132504104607791),(1324,126453501706287),(1326,9335151511563211907253),(1328,869297544030847121),(1329,139104932520117),(1331,1121502422369706153),(1332,8929075414271926919334),(1335,9298212957725321977899),(1338,69520355917831526730317998),(1340,1094475326778867880),(1342,11585257889863274291250),(1344,38690238436166247341867100),(1346,12953329711),(1349,14228390033),(1350,9187347847351838892209),(1352,9298212923639857995875),(1357,869297544232239264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562403,get4 s2562403 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562403 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6038802d0135 0xb4072812701d5 0xf3439d80d508b2 0x7c19380bf0182) (w 0x400f813f0002 0x187a00fc0010766 0x494284402d929a 0x416b801e817f)) (q (w 0x108451e82768183 0x7412b8925010a 0x237c1ad84850786 0x1ad4263896505f6) (w 0x23cc22984a3064e 0x76000801f0182 0x1ad451e808511bd 0x94c5088817117e))) (q (q (w 0x142426387550496 0xc9c00e829f08da 0xecc000801f0946 0xbb444d401d8002) (w 0x7dc35a8867138e 0xc0200fc1dd0b32 0xa8c07a812b0abe 0x184c03f825b1256)) (q (w 0xf841bc847f1062 0x1ad417281c307d2 0x7c1e686ed1242 0x740888001075e) (w 0xbc4e34085864e 0xcd4233402f90ce 0x186c14383ef0706 0x15dc36d86250c3a)))) (q (q (q (w 0x25242a885570ace 0x186400886210322 0x2804309831d069a 0x9ec271809500fe) (w 0x10944e3874306ba 0x7c2298455078e 0x4226824f073a 0x30600e8327010a)) (q (w 0x27dc007804d11ed 0x20c4e586130e7a 0x219c08580b9017a 0x113406082a908aa) (w 0x740428327148a 0x35435a400f8002 0x191400584f90c82 0x3c000803d0022))) (q (q (w 0x5b41bb403d803a 0x1aa400f83cd07ce 0x7401781db08d6 0x4007803d053e) (w 0x113422980c8803f 0x7c0ed846b0292 0x74000800f007a 0xa9c08280f4801f)) (q (w 0x314004802f0546 0x7e2518a0106b6 0xf3452289e70a11 0x3c19388f1003e) (w 0x2542000c001003a 0x3e00087790f9a 0x2200ec829114d 0x7e11089030102))))) (q (q (q (q (w 0x171201ec0110711 0x4434340858022 0x2f600886968173 0x1dc2060c01109e1) (w 0x442e640c98022 0x3ae008847481ab 0x1da2082c01111f1 0x44346410b8022)) (q (w 0x4460088850821b 0xe1a09fc01113b9 0x441ff415f8022 0x70e008876282db) (w 0x291a0eec0110989 0x4451341f78022 0x93e0088a16847f 0x2a129c0111501))) (q (q (w 0x16c4007400b8022 0x4654283c0801f 0x11441dd896f0c25 0x128c4a384c684b3) (w 0xd5c490809a84b7 0xb6c16c812d122a 0x101c3f9883b0686 0x188c12c825b0372)) (q (w 0x26c2d880008137 0xf7a04dc62304b2 0x264313412d81ee 0xa161d380908133) (w 0x1a8a00ec3a90039 0x7444ed41938326 0x2a4462818483a3 0xe743844287828e)))) (q (q (q (w 0xb5e08a817a855f 0x3f2171c11b0645 0x30c2dc40fd85ae 0xb96061855085af) (w 0x2722173c38f1095 0x9ec15742e983b2 0xc062488654855f 0x19ba185c0450c25)) (q (w 0x93407a43158792 0x243c424424d84aa 0x188427e861884ab 0xc8e292894e8633) (w 0xefa065c5ed0195 0x131a193c3b301be 0xcd63ce833392ca 0x184a19cc6b11439))) (q (q (w 0x137c2388451035e 0x1ad420384c7095e 0xc640dc82590d7e 0x30c41341af8d8e) (w 0x96617282c08373 0xb9623c85a1002d 0x119218cc1b90c31 0xe7c187435d833a)) (q (w 0xd9e16b84d8861f 0x6e21b5c2a711d5 0x235c064436d8322 0x74e07081d286e3) (w 0x3521bbc2d70e11 0x1c0406a437d8e52 0x10ac27a83668703 0x79603581e486cf)))))) (q (q (q (q (q (w 0xe0e51881ef0d69 0x7321b6c4fd06d9 0x7ac0e6405580aa 0x7ae07383be839b) (w 0x163a1c2c0f31451 0xf7a1c3c48f0852 0xc241be42098412 0xe26360862486fb)) (q (w 0x29321c5c5b1077d 0xe3616982d1024a 0xeea1c7c747035d 0xa9c07a4391801e) (w 0xb8442a43938546 0xeb60a38912874b 0x3221d8c2030995 0xe0420f43b5835e))) (q (q (w 0xc660d783188703 0xede0b584e50891 0xb521dcc19102f5 0xef61218879151a) (w 0x245a1e7c4f503cd 0xf4600380a70e5a 0x292206dc0db077d 0xf86267841105b6)) (q (w 0x1752172c3c905c9 0x118a1f1c62111f6 0xf9e310862704c2 0xf2a1b5c3af06d5) (w 0xbac3ff40838106 0x167c22686d708fa 0x187407a88dd076a 0x133c20084070812)))) (q (q (q (w 0x20c00181cf037e 0xebe0ed8623042a 0xa1c0b1872501e9 0xc0e780a907e6) (w 0xd7a001c2150106 0x115c4b2428786d2 0xc26584cf050e 0x184c0ec821503b6)) (q (w 0xb9e0a582e68007 0xeea0a0c14102dd 0xb3c4e283698056 0x274416e8a3b075e) (w 0xf2e10a81db0996 0x52c1cc89b91095 0x6443e1842904c2 0x18642fe86270526))) (q (q (w 0x26c41d780030c42 0x73c04184cb1476 0xe661e5821503b6 0xe641b780a10a9d) (w 0x85426589d11476 0x1e1449d40a18106 0x28427683af0296 0x25cc3c4414b8106)) (q (w 0x52c13a80a9050e 0x76c27584ed095a 0x28410a808303b2 0x100c17384588297) (w 0x1ad426584cf09be 0x76c050814b0766 0x5c410a83af0106 0x24c26540a18006))))) (q (q (q (q (w 0x52e188884a8127 0x28404980cf077d 0x2522188c21503b6 0x17f4313861b0fc2) (w 0x132c24786210c32 0x9ec1888735035e 0x132c4d8839513a2 0xebc0018093039e)) (q (w 0x28413581db042a 0xef407383688623 0x132c4e882dd0622 0x8541d780a10126) (w 0x52c22c409383b6 0x133c42c840d05be 0xe8452184cb09c2 0x284134826b0126))) (q (q (w 0x8540ed800302e2 0xed2001c3af0106 0x188c30e86d713a6 0x47405f89688107) (w 0x156434a86208127 0x2fe17982e28143 0x47e08f86eb01e9 0x52e07381a705a9)) (q (w 0x8744d780ff1359 0x58c07a42e3843e 0x29e2179c95b05aa 0x21e416a8a6902c6) (w 0xc464ac824312b6 0x21e21b4c4a31119 0x3d2159c0e10566 0x256c11d836f819a)))) (q (q (q (w 0x80c3da439981ce 0x33417988788407 0xe6405942f38486 0xac40d585288733) (w 0xebe07f89088743 0xf821e5c4af14b9 0x90c2948a7514ce 0x3fc0be80f487c3)) (q (w 0x26bc17180030436 0xe9c056417d8486 0xfae001821e85c7 0x267a1f8c24312b2) (w 0x47a1f9c2e902ba 0x1d6a08fc74302ba 0xba403283f3140a 0x47c4334007800e))) (q (q (w 0x47e0ed821d0442 0x19c37683e906f5 0x140038221023e 0x28430c400783b6) (w 0x192c17286508143 0x244208fc1af0c9a 0x24ec223815d81e6 0x86e1f5821a843b)) (q (w 0x2062081c103048a 0x16c30c42218552 0xb96251848680b7 0x6ba174c305035d) (w 0xb742b9437b8732 0xe6627b883c85bb 0x85a1f4c7db035d 0xef41884217873e))))))) (q (q (q (q (q (q (w 0xaae16d82aa8623 0x110a1f5c2db0f99 0x13d4129421d843a 0xfce27e87f084a7) (w 0xb0a173c82505cd 0x2ca161c2bb035e 0x10141e643e987d2 0xfe61d38a3c87eb)) (q (w 0x2492046c0a90119 0xe4c16f84eb0662 0xcc625184050806 0xefa1c9c6fd0c29) (w 0x102c23843fb81c2 0x179427c85e087ff 0xc2e228830a8803 0xc1618280c70015))) (q (q (w 0x10262f384f30bc9 0x144397816901e9 0x256c1a481b7100a 0x1022028c30506f6) (w 0x1444c9804506de 0x10220b4c3050d5e 0xc140b486d10616 0x814309416980a2)) (q (w 0x10040598045019a 0x2c182805102d2 0x2c12180928017 0x3fc309405181e2) (w 0x101426481808127 0x3d2078c00b0486 0x33616a80cd00a2 0x25fc121850912d1)))) (q (q (q (w 0xe8448441698016 0x606005824312ce 0x14407383af02d1 0xc1644380f4840b) (w 0x8160058243040a 0x332185c6270302 0x1aca066c00b0486 0x21e41c780cd0762)) (q (w 0x13d400582430616 0x60408e83048617 0xc2c10d8627127a 0x2d4005824309ea) (w 0x13d430540b58c42 0x3d40e981818c22 0xb541c7811d019a 0x2d40058243077a))) (q (q (w 0x2d407085fc860b 0x6f44924305860a 0x259c1d08969059e 0x90c07980ef0562) (w 0x2a0dec00b07e2 0x814066430b94c6 0x2c18283f1037a 0x23d427a8a4a819b)) (q (w 0xc444ae8613037b 0x2d4066818101c2 0x3d2102c00b060a 0x3840e98205071e) (w 0x90c05a80cd0302 0x80c07a40b58016 0x21e412182d502c6 0x10e00580430016))))) (q (q (q (q (w 0x3bc09482b70a51 0xbec42d8411142a 0x2c12184cf12be 0x1e6422a8260819b) (w 0x1141dd8613073a 0xfb44c4898b0c4e 0x123c0668243099e 0x10c07380e10f6a)) (q (w 0x982066c6210016 0x189c14484d908a6 0x23ec2c986b90bfa 0x133c0c9848f07da) (w 0x2d400582430f6a 0x1884066804301c2 0x42448440b58c2e 0x10c05a8988819b))) (q (q (w 0x2d4066821a816b 0x10c073800b0486 0x255c45d8528819b 0x5f41f041098016) (w 0x33606680b50016 0xb2c08481230f05 0x10c05a821b019a 0x3d2021c00b0486)) (q (w 0xac40738169075e 0x14a416a897f127a 0x2d600580430486 0x298c07a89671305) (w 0x2c121850900a2 0x1dbc1fc84ec819b 0x29344b38167102e 0x132c08e84af01ea)))) (q (q (q (w 0x2d4066821b053e 0x2c02182b30486 0x86c1f284ce816b 0x33605a800b0486) (w 0x90c02582f30fd5 0x10c06680510016 0x259c18580f48097 0x90c06680510096)) (q (w 0x3d2025c0430016 0x25fc49e82b101e2 0x10c05a804b0a52 0x2032021c00b0486) (w 0x1144021404b81ce 0x144025890880a3 0x2e00580430486 0x1232021c4a50369))) (q (q (w 0x1e52025c35b03be 0xe4c3124051823a 0x18744de8624816b 0x20ac0b5879e819b) (w 0x426117839881e3 0x476310819d0ba9 0xbb400441238c32 0xdd43f283948253)) (q (w 0x5941ab80150626 0x940a8813882d3 0x1892012c26504c6 0x268c09cc5eb0472) (w 0x39450d416b8446 0x6840d280f482fb 0xa7c154831c8303 0x11443e084468327)))))) (q (q (q (q (q (w 0x27f418e83b309da 0xe0c067819308aa 0xb5c01b40ef81de 0x188430f839d0bfa) (w 0x114422a8a3101b2 0x18640d780ef0c4e 0xdf2077c0cf0266 0xe740f541a5825e)) (q (w 0x187c06486b90e12 0x115431083890c4e 0x52c07a825108a2 0x52e13d82990536) (w 0x83c03a836100a5 0x185411680170a16 0x60407b80ff0242 0x6bc30c85150542))) (q (q (w 0xdf2029c5eb0296 0x98430d861f12d6 0x1154029845112ea 0x6bc18e82a10302) (w 0x33c0c986270296 0x3fe0678a0e80a7 0x14c07f89fd0639 0x4cc54d4053819e)) (q (w 0xe741bb40ff834e 0x115451886210c3e 0xe0c313829308a2 0x3fc2fe8619035e) (w 0x14a090c0cf00a6 0x6403740ef81de 0x33c0ea81f30012 0x186c1be861e80df)))) (q (q (q (w 0x9c4139812f014a 0x3fc0d7826100de 0x208c22a8627019e 0x14c09080ef0a2a) (w 0x1144196406f88a2 0x3d409e803b02de 0x1154067806f0302 0xee09080ef0a2a)) (q (w 0x884097894d0701 0x18740fc85870dae 0x1bb422b892b0e76 0x6bc22a861f01e6) (w 0x1be28a845101fe 0x27ac004801910d1 0x208c037818101ea 0x3bc09085150076))) (q (q (w 0x80200cc0cf00a6 0x1ae41da403b823a 0x189c1ce8621006e 0x186445385fd0d6a) (w 0x14e00589e1089e 0x123c2c282b50375 0x188427a82530192 0xe744f08453089e)) (q (w 0x1ad431385b10c36 0x21dc0d2825480df 0xdc30b827b0c32 0x14442b480eb0e12) (w 0x123c37785910b72 0x94c06180c10192 0x186c1ce861f04c2 0x188c45385fd0b62))))) (q (q (q (q (w 0x188427a805300de 0x113c22986b50c4e 0xeac5454037801e 0x3d4156824880a7) (w 0x34402d86b70266 0x14e48483b300a6 0x200a037ca85035d 0xeac35a80ef85ee)) (q (w 0xe9c0b18167124a 0xb3418c40ff916e 0xbd411183c3019e 0x3fc40184cf0d6a) (w 0x58c0b38187124a 0x3fe45b83a70756 0x3cc0b381631216 0x48645b83a70002))) (q (q (w 0x1ad2099c42b120d 0x128c3aa414b8806 0x136026890882df 0x18620c0c16f01e9) (w 0x12cc3db403b8076 0xea0c9c2d905b6 0xcf41ae403b835e 0x21841438374834b)) (q (w 0x5841388003117e 0x1fa2001c2a709da 0xdac00180a90252 0x9d445f843f108a) (w 0xe15384ed02c2 0x282094c19108c9 0x186431289a50472 0x184c00581af0182)))) (q (q (q (w 0x541b982eb08ae 0x64c1df80cf133a 0x218407980030a6e 0x584138843f108a) (w 0xc5a001c2a709da 0xdac21e814305ce 0x28600183a7054e 0xa9c01480ff0281)) (q (w 0x27ac09e8275015a 0xa9c079890b08b2 0x28400183a70766 0x61410c83748053) (w 0x22fc1af827108b2 0xa40b381610756 0xa9c00183a70142 0xa441486b48053))) (q (q (w 0x24fa014c003074e 0x3fc1d586b5067e 0xc01481f1087e 0xecc1714003854e) (w 0x219c003816109da 0xa9c00189c7005e 0xa623988388007 0x28618d83210831)) (q (w 0x2b608d811507b5 0x14240b781fb01e9 0x1a9c26540ff9056 0x18fc1e4863c822b) (w 0x50649386328237 0x22620a1c1350d25 0x7bc2d841618d3a 0x3c607880fe82cf)))))))) (q (q (q (q (q (q (q (w 0x33204ec2990139 0x42c31040ff8dde 0xd0c2ad410b8c4e 0x2ac3bc416f867e) (w 0xb7c02183728157 0x64e15489c68087 0xe2a06fc0df141d 0x8d40dc41a78d62)) (q (w 0xc8421c41b58316 0x4f4001815c8377 0x36e1d980da83a7 0x9d20efc4d508f1) (w 0xc0c0978397055e 0x7ae21587670836 0x148c0e2834f08f9 0x1fec2c4858b09fe))) (q (q (w 0x55c08c845f0876 0x7741788023001a 0x167c06a868b12fa 0xf241c0831f0192) (w 0x8e0058070801b 0xd9a038c289027d 0x4d44c941c58922 0x1d2c1a980aa83bb)) (q (w 0xe9c00041f38776 0x3c40a586ca83f7 0x80e3d585b08297 0xe62102c3b3077d) (w 0x51210cc2830fda 0x80c00041458792 0xac142834a8407 0x21cc1e642218656)))) (q (q (q (w 0x52c2518181022a 0x188a08aca150016 0x2324311418191e6 0x21240fd80f0846b) (w 0x7ee005829f070a 0xefc1d583410bb1 0x90e30f81350786 0x75c092812101e9)) (q (w 0x11ac16882d304aa 0x6bc0058243053e 0x6c40de4121825e 0x113c00741b181ea) (w 0x94e1df86b10487 0xac4478a6107d1 0xf0c39f83bf0406 0x48412980b3035e))) (q (q (w 0x13d412986408057 0x4d4090802b14de 0x2942015c06f0c3e 0x6ba037c6930a5a) (w 0x13cc31b40b394aa 0x6ac0de41218c72 0x2cc0d782d107d2 0x6ac07381bc8357)) (q (w 0xd20d5c0b3035e 0x31c1b4897103ca 0x6bc005888d03f2 0x452059c1ab0166) (w 0x9444928a1103f6 0x6f654282d28357 0x2ce05981f9835e 0x31c26483f505c9))))) (q (q (q (q (w 0x7d40f182c903f7 0x2cc14f887d00d6 0x31a129c1af0016 0xac407a82531262) (w 0x2cc0fa81af0132 0x1ac0fd80f484a7 0x2c14f887d03c6 0x58c0d782c703ea)) (q (w 0x58c0d880b304a6 0x2cc0fa81af04a6 0x78c17e88bc8363 0x2c174809b08e6) (w 0x6c405981f5035e 0x6bc005812083f7 0x7ee0fd83888243 0x42129c3a70729))) (q (q (w 0x121c4b781af09c6 0x78c035844f079a 0x6c40fd829f10fa 0x2cc0fa81af0016) (w 0x1a4c3bf88da8023 0x15242a3852f0a16 0x3ec0d781c904c6 0x2cc48686228167)) (q (w 0xf34008802b0242 0x85c317401187a6 0x18e445a81a70bfe 0x26c128861f0166) (w 0x9ec015800b0022 0xb542ec81af0592 0x1f62008c2e9035e 0x4416a82990536)))) (q (q (q (w 0x461c481af05d2 0x46008844f0c39 0xd240d780e70785 0xba416940118022) (w 0x185a008c011035e 0x11403e40b391b6 0x440db800b089e 0xc24317407d835e)) (q (w 0x18cc0a081a7083e 0x48604d81af0016 0xfb407a8891035d 0x187c52c809b00de) (w 0x5ec29585850242 0x6b40d9844f00fa 0x440db818705d2 0x188a008c02b035e))) (q (q (w 0x441c4402b891a 0x6bc52a81f88023 0x1be0d7801113de 0xedc35a833f07fd) (w 0x4403781b30756 0x26241e04011835e 0x440d7804512de 0x6bc03781b3037a)) (q (w 0x6ba037c0c70023 0x2a1416a407d949e 0x1bc0d7825100fa 0x6bc1e580f480fb) (w 0x26403e806f0022 0x8ec47b406f8022 0x2640d78a85035e 0xefa008c01100de)))))) (q (q (q (q (q (w 0x1be07383c3145e 0x6ba03ec4ab14b9 0x80c426409b93de 0xefc1e183eb001e) (w 0x23da090c01108a6 0x2a1409081af00de 0x138c12b4121835e 0x16c20a0c1af0016)) (q (w 0x31a0bdc0010bc6 0x460908011089a 0x184c063c451018d 0xf140d541218022) (w 0x6ae0d781210496 0x1d4c26380ef0e45 0x4841e288710356 0x184c0d7896708ae))) (q (q (w 0x25ac20d40ef8022 0xde417083d908ba 0x2cc4f280f700ea 0x168c2a0868b0e02) (w 0x3bc24784790b4a 0x67c22b861d0792 0x4841e286210446 0x74c30b81c90c3e)) (q (w 0x18544b381ab0c46 0x6bc00580110c26 0x26dc1c280f48167 0x443098121078a) (w 0x17da059c0b3035e 0x2ce05980ef8022 0x4430981a30135 0x2ca04dc1af0166)))) (q (q (q (w 0x1d22090c1af13de 0x11ec1cb85a5012a 0xeec51c834d064a 0xf14077827b0062) (w 0x49c0a0845704a2 0x26c09089310166 0x123c0d780110c26 0xc625186230392)) (q (w 0xeec05589cf12a1 0x50422b84a30062 0x26c49880b3024e 0x94452180110c26) (w 0x4843aa81af0242 0x18540088613018e 0xa7c30b81af0016 0x114404c81af0166))) (q (q (w 0x304008c0110c26 0x26643f86228063 0x195432681c50c9d 0x186408e83188137) (w 0x28c2060c0b50167 0x3be35880c7806e 0x35e2ea80d70bd5 0x92090c9950cd5)) (q (w 0x45e08b81c9044a 0x188a093c3570c45 0x1224311414183ae 0x6ae2438622833f) (w 0xb120d6c4730965 0x11cc1af41af8022 0x6ce25186228363 0x188a0dbc011097d))))) (q (q (q (q (w 0xd5431141bd86a6 0x78e1ad862283af 0x11920fac4830c45 0x4423041f98022) (w 0x85e008846283f7 0x188a11dc01109b1 0x4416041db83b6 0x94600884668497)) (q (w 0x188a0ffc47303fd 0x1ea431142558eb6 0x2f600880bc84af 0x188a132c2dd0c45) (w 0x11cc3fa42858efa 0xa4e2398802850f 0x30a14cc8070c45 0x4400b40c38022))) (q (q (w 0x32600880c8802f 0x3520f3c01103cd 0x1d3c31140d58022 0xa9e3d786228537) (w 0x213a075c01101d5 0x11cc04842ad88e6 0xabe42986228123 0x188a158c86f0c45)) (q (w 0x232c31142b3919a 0xade4788622856b 0x233a160c8b90c45 0x11cc41b42c588e6) (w 0x436008810c858f 0x442164c8af0c45 0x1af431141118022 0xb364d386228597)))) (q (q (q (w 0x188a16bc9bf0c45 0x11cc0f842dd9202 0xb7e4e5862283e3 0x188a171c9c70c45) (w 0x11cc48542e79062 0xbb6239888085d3 0x57a178c74d0c45 0x440b6415f8022)) (q (w 0x806008820082db 0x188a179c5090c45 0x11cc3d142f59446 0x65e008819685fb) (w 0x2122181c0110dc5 0x44127430588e6 0xc26008889e849f 0x188a155c2ab0c45))) (q (q (w 0x11cc1bf414d829a 0xc4623983fc8617 0x188a033c0670c45 0x31431140018002) (w 0xafe15f8622818b 0x188a0b2c1650c45 0x11cc40d402f805e 0xe601c86228627)) (q (w 0xc3e3118011061d 0x188a00dc4730035 0x440dc43178e86 0xc6623989508373) (w 0x188a172c2e50c45 0x96c311431b8d96 0xc8623988c284b7 0xe02192c0110b55))))))) (q (q (q (q (q (q (w 0x219c311432b8022 0xd0e008837c865b 0x47a10ec4730439 0xcc4311411f88e6) (w 0xd2e00883e28663 0x20721a7c01107cd 0x11cc041435388e6 0x1e00386228107)) (q (w 0x5721aac01106e1 0x5a4311415d88e6 0x966008825882d3 0x6921abc0110ec9) (w 0x4406641a58022 0x12e0258622819b 0x188a0dac0110369 0x27431141938326))) (q (q (w 0x10e0218622813b 0x3fa0b7c16f0c45 0x3c431140ff8022 0x5860b0862281e3) (w 0x792094c0110251 0x11cc0e941e588e6 0x76239801c83a7 0x188a006c0110019)) (q (w 0x52c31141f383e6 0x4600882188297 0x882101c2030c45 0x454311421988e6) (w 0x1f603e8622822b 0x176a0bdc17b0c45 0x59c51842218bf2 0x1e603c864082cf)))) (q (q (q (w 0x19221adc98f0361 0x9d21aec64b0962 0x16e2164c2c900e6 0xc8c0f3435f8186) (w 0x49c48b4323873e 0xda624881b686c3 0x99a1b5c22d04b1 0x25c1cf828902be)) (q (w 0x2f60e480bc812f 0x57e06a83c90a39 0x187430f86d512a5 0xdbe1f7897c84cf) (w 0x2fe0fc80bf042d 0x192c3268a510c59 0x85e141825883f3 0x8ee2a986b90475))) (q (q (w 0x3521b8c3a90001 0xd1c42f43778d16 0x127c3254347880e 0x1604104836286f7) (w 0x8ac28d85050b4e 0x62c5154209844a 0x33c0cd803686fb 0x33c029419b8766)) (q (w 0xdfe0f7803680a7 0xbc2029c0530336 0x66e159823500c6 0x194a117c22f0495) (w 0xd7c38442b38136 0xe06215815e86bf 0xefa1c4c33b03f5 0x6cc391438b8002))))) (q (q (q (q (w 0xe7e0cb8618871f 0x4ea1d0c1b10001 0xd7c12c820106ca 0x48c161413b86ce) (w 0x4c10d435f8c32 0x20fa009c0f3047a 0x3ce1418399022e 0xeea08bc6ed0599)) (q (w 0x3d2166c33f0002 0x4e009833f8206 0x3c21b2c3410775 0x4ac02643678002) (w 0xcfc07a8117024a 0xa84152809f05be 0xb8c0c980b70176 0x27e0d08184809b))) (q (q (w 0x2de1ec83a508f9 0x2ee1a883eb0729 0x45e18e80df01ad 0x85a06bc0d70c31) (w 0x62c3fd4125845a 0xc92095c1570322 0x11c27f40d381a6 0x108c14340478092)) (q (w 0x193c03c82588093 0x55e1e4866a80f3 0xefa026c04d062d 0xf2a0c9c3c30406) (w 0x28d41df41a1878a 0x18fc084866e850f 0x42633886330c9a 0x1b4a025c04b0335)))) (q (q (q (w 0xddc4be42df901e 0xa4411b8502867f 0x154445182010372 0x1a0c00b43778186) (w 0x5060a0802a874b 0xc121d5c00d02bd 0x90c10c4305871a 0x115c0074219855a)) (q (w 0x3e06783bf015e 0x741d983a501fd 0x7f4197803f06e2 0x88c3ed80f50c42) (w 0xb4c16881a30352 0x22405e401d8a72 0xdc41df403f8172 0xb543128223007e))) (q (q (w 0x22d430b81a31262 0x34400e829d0d5a 0x185415d80cf001e 0xda007c5eb0016) (w 0x33c00ec3bf015e 0x3e007861311ee 0xfe453809106e1 0x2261df83a90786)) (q (w 0x185c13d82490609 0x18943138071027e 0xe741e182190bfa 0x3c04483bf00a6) (w 0x33c0c980cf0016 0x35a007c0cf003a 0x1882029c31d01be 0xfc1df407181fe)))))) (q (q (q (q (q (w 0x2260c6824e807f 0x184a034c0690361 0x3c30c40b9830a 0x8141c1805a817b) (w 0x2f400780cf022e 0xefc1bf805a81a3 0x33c00780bd022e 0x3c4ba803e801f)) (q (w 0xe2007c0cf0786 0x184a01cc04305b6 0x6942ea403f827a 0x2f613f80fc8087) (w 0x3ca06bc8a506ed 0x3242a280c30aa2 0x3f6141813a81e7 0x88207fc283032d))) (q (q (w 0x45e161824b033a 0x34a07fc0ff0c4d 0x37c47b40d38472 0x4fe03a82f0827b) (w 0xdd418580f705bd 0x106c512832a830b 0x16342d4836304be 0x168413e827f0a0a)) (q (w 0x44c19f418d802e 0x9640dc818d0232 0x5640dd41138792 0x8dc15e893904a2) (w 0xe220acc3ef0466 0x10b40fd419d8852 0x6741dd40a18142 0x1b6c3c0848f09ce)))) (q (q (q (w 0x92c2aa85570d06 0x8ec125419d87de 0xe1c27541a58852 0x1eda0d4c27b09da) (w 0xe0c06541bb8652 0x5a61d3816883fb 0x6ba10cc0cf0409 0x7420ccc22b0332)) (q (w 0x6cc19a41af847a 0x6cc19941d1824e 0x3cc3384221824e 0x416082866881e7) (w 0x1c8c11bc34d0fbd 0x218c273423b8ef2 0x11f4247834d0f6e 0x2bc2d8423d88f2))) (q (q (w 0xe2057c0e7077e 0x77a01cc127050a 0x77e30e82670792 0x3ec006c00d0ded) (w 0x15e430e82670792 0x4d40648585002e 0x3600689528487 0x7240b681df0485)) (q (w 0x3242c280170b42 0xb2c50c82e483bf 0xd344ec832a8487 0x92600b85a108fa) (w 0x29f20efc1df1325 0x186c10281870f9e 0xfbc1c1817d0696 0x920bec6250c42))))) (q (q (q (q (w 0x3ec07c81870f9e 0x33446d834b092a 0x5f42f58231003a 0x16442d685410a22) (w 0x185c0e480c30062 0x188430e83ef082a 0x1142fb40258c4a 0x940b4838a82fb)) (q (w 0x5f60be8988804b 0xbbc3444025804a 0xcec0fd84bd085e 0x11e424984950786) (w 0x72407c87930142 0xfbc30b836f0daa 0x15e406185910c3e 0x3242c280170b42))) (q (q (w 0x2da050c1930c3a 0x1b540e489e500ea 0x16842bc80310a82 0x7840cf40b7802e) (w 0x2dc03e82bf03c6 0x17ac11880cd091e 0x30c2d680a101ca 0x18941f78025079a)) (q (w 0x2c30b86210c3a 0x1f6037805e804b 0x90c36a81c90479 0x185c00583a70342) (w 0x454032835a8143 0x15d4170837906e6 0x1754050861b067a 0x188430e861f00de)))) (q (q (q (w 0x16840f38565079a 0x96012807d002e 0x184c032c13d0bf9 0x2302037c455061e) (w 0x185c30e86d50dde 0x28600e85d480fb 0xfbc085898b067a 0x188430e86250c3e)) (q (w 0x186c044830e816f 0x3e6057805e8113 0x3ac2fe8a0f00bd 0x1bc07c861b0c4e) (w 0x149430b80f90c36 0xc42888627079e 0x17e31080c30b72 0x1be2fe82890111))) (q (q (w 0x83202fc17d00bd 0x18842ea833d126a 0x2bc1ce815a8113 0x187c0448a0f077e) (w 0x37423e40898c4e 0x1b540e4824f0ece 0x3242c280170b42 0x186c1ce819b0c3e)) (q (w 0x17f404b82890612 0x187c130808901c2 0x185c310861d0c4e 0x79c29283cd0016) (w 0x16e42c880310a22 0x96012805f0186 0x17e30f81df0c2d 0x17c0cd82990599))))))))) (q (q (q (q (q (q (q (q (w 0x9422683cd0016 0x226226802480bf 0xfea057c00b0335 0x186c04b85fd0002) (w 0x16e42d0807d015e 0x30c00b85250a22 0x189c30f81e70062 0x17c04483cd0c2e)) (q (w 0x69c497803680bf 0x98a01bc287077e 0x144430f81c903ba 0x185c2fe82890062) (w 0x25c30d819b0c4e 0x149428885b90bfa 0x79c01880c301c2 0x185c313861f006e))) (q (q (w 0x11341e683c50016 0x1a8a012c02500be 0x9412080a1008a 0x17e0a48612804b) (w 0x184a03ec1070c25 0x68c3094089828e 0x2860c18612812f 0xac2057c17f0c25)) (q (w 0xb1430940dd82e2 0x3e6290861281c3 0x184a080c1010c25 0x26dc30941079206) (w 0x51e0b8878c822b 0x16da00fc01f0c25 0x5c41e8414982e2 0x5fe1d6861282fb)))) (q (q (q (w 0x184a046c08d0c25 0x5c408740198032 0x5860b08612821f 0x184a0b8c1d30c25) (w 0xb24309407380e6 0x27e04f86128307 0x9600580250c29 0x2cc14083270bf9)) (q (w 0x11340c3c61904b2 0x185c07f8207016a 0x3fe10380250c32 0x175408e833d07e5) (w 0x67414085fd01be 0x4761d3862107de 0x259207fc00f01fd 0x64e26784cb0942))) (q (q (w 0x66e07882210001 0x17aa0cec0250c31 0x64a06dc5fd01b6 0x5c2d0836d0446) (w 0x72430c862101fe 0x3442fb80250c2e 0x1e41b6837a8327 0xfb417d83c3019e)) (q (w 0xe3c18d82230766 0x6041e382f301e2 0x17dc00b85790326 0x1e607f8207004a) (w 0xf741aa83ed09a1 0xde41ba82e1069a 0xc42a0821100ea 0x189a03ac0170af2))))) (q (q (q (q (w 0x1d207fc62101da 0x3b4111866901f6 0x6a03ac1c906da 0x6e1e183bf055a) (w 0x4941af81670bd5 0x9430c86270506 0x185c061855100f2 0xd7c06c85ea81db)) (q (w 0x189c0378283024a 0x154430b80ed0c32 0x1be03c80250186 0x1ba03cc0ff0c31) (w 0x1be229844d001e 0x187c06cc3c90c39 0x55c33140ed80de 0xe9c076823c824b))) (q (q (w 0x72403780170b42 0xa0c1af40ed8c2e 0xd3419941578c4e 0x36423c848f08fa) (w 0x5c2d0861901e6 0x36423c86ef0392 0x1684012861901e6 0x185c0e4806f002e)) (q (w 0x2d40c340ed81da 0x123c1998207004a 0x36423e8479069a 0x5c2d081c90c3e) (w 0x19320b3c06f0c2e 0x19543278649028a 0xccc37741458c96 0x11f423c834d091e)))) (q (q (q (w 0x72400b85a101b2 0x1614076814501e6 0x1bc0b380250192 0x254a06cc00f0c2e) (w 0x1c740fc814308be 0x81c325864f0c9a 0x50c15e88da81db 0x3ce0e4816d01f6)) (q (w 0x14c401280ed0c75 0x161400b85790062 0x3b606c806f0192 0x1d9a0a1c00f02cd) (w 0x190432386f7066e 0x15e431e811b0c7e 0x1bc0648585002e 0x4220b3c14301b2))) (q (q (w 0x81c012866b00ea 0x36403780c30aa2 0x1d60b3814301da 0x72409a80f30209) (w 0x3cc007807481e7 0x364076814302ce 0x1a8c01885310a82 0x1ecc14080da80eb)) (q (w 0x18840618551047e 0x36603a819d0c2e 0x67406c80ff0c2d 0xa4405f407580ea) (w 0x3c03a40d98856 0xb2c510824280eb 0x36e03a806f040e 0x3b606d86a30799)))))) (q (q (q (q (q (w 0x36e06d814b0799 0x8941488591017d 0x6441b6823f0186 0xa042fe40bf83ee) (w 0x94060819701be 0x306103819d0c2e 0x189a076c06f01da 0x3f430f40f3842e)) (q (w 0x30425c86270c42 0x1d430b819d01da 0x1d406d40ed80de 0x9403c80c100de) (w 0x1d600780ed0c2e 0xecc3df40799326 0xc942ea85fd0183 0x33c19c40db8df6))) (q (q (w 0x1894061855101b6 0x941038617016a 0x36e03c819d00ea 0x5b445281c7008d) (w 0xa5a023c2250402 0x82c0aa818b0382 0xc42a082590372 0x4c40c4869281db)) (q (w 0x3b4145837c81fb 0x46c10482590372 0x12e4269807508b6 0x5c2d0857901f6) (w 0x36c018853101fa 0x18fc012863b0c7a 0x7441b340ed80de 0x4d407d800c81fb)))) (q (q (q (w 0x15e4326864b0e3a 0x3600b80c90b0a 0x1a02076c0ed00f1 0x3ec12c85df0182) (w 0x236c03c800d0606 0x134c03a806f004a 0xc42a080c30aa2 0x1b2403a400d81da)) (q (w 0x3606d800d0446 0x96c16584450485 0x1bc10383cd001a 0x1d422780db00ea) (w 0xc0408f400d81a2 0x62c02a40758ca6 0x6e4105820f051a 0x150406185510496))) (q (q (w 0x3431340558062 0x1e4023861e801b 0x154400683990506 0x67430b806f0186) (w 0x8641a7400d801e 0x18841f7805b0246 0x16e0068614808f 0xdb4298827d0179)) (q (w 0x1be0c88031047e 0x61203cc1ed01b1 0x189402d80d50d16 0x17f205ec6210c3a) (w 0x2f44d280d301be 0x15442c886cf0baa 0x186431080c307de 0x9430e86250c2e))))) (q (q (q (q (w 0x4431340bd80b6 0xd141dd839d074e 0x156430f83c90476 0x168406185b90062) (w 0x8dc3db4011802e 0xb641dd82ad0156 0x30600b85a10476 0xf2406083a702ad)) (q (w 0x67430b80110c3e 0x17dc01280310ab2 0x187a008c61d017a 0xb8407b85f7021a) (w 0x16c1ba83790616 0x189c075861a8183 0x7fa06cc6170bfa 0x37c39a835b12ca))) (q (q (w 0x56c30b40d981b2 0x2ac1dd839d0766 0x3642fb88710362 0x144429280c10102) (w 0x30c01881e70b72 0x187400880bd00b6 0x4e408e80f28023 0x186431282f100fe)) (q (w 0x4402d80250c2e 0x259410a84ce8103 0x23c1788127046a 0x1874008805b0102) (w 0xaac000836480b7 0x17f406985ea8103 0x430c80df1462 0xc42ac80250c2e)))) (q (q (q (w 0x3060f780c6817b 0x1b6c36780bd0ba9 0x186431080d507de 0x16c00880250c4a) (w 0x1754286861e817b 0x16f4313819d0c2e 0x17dc000808101e2 0x188405e805b0022)) (q (w 0x2ac1dd40118c3a 0x3042ea405b824e 0x1161b680450272 0x188411f828100c9) (w 0x46008819d0c2e 0x4d44f040658d46 0x185c30c83d300de 0x440328025001a))) (q (q (w 0x87a008c00f0c42 0x42032c07b00fa 0x37c47b806f9326 0x175407180ee80f7) (w 0xa040088201031e 0x4e401286170c32 0x1ec2fe828104b2 0x9403786170c32)) (q (w 0x2f609c825880f7 0x87a03dc00f00f5 0x31e12389f3021e 0xdc41d98407058d) (w 0x34e00883bb0722 0xc1c0b681e90ff5 0x44c056841f031a 0x187c36a8267026a))))))) (q (q (q (q (q (q (w 0x134c361844d029e 0x185c25c801108b6 0xed42c2861d0c32 0x36606a868b004a) (w 0x31e2f589a5018d 0x23a41c883490ba9 0x3642a886270052 0x186430b80110186)) (q (w 0x123c0d24029804a 0x133c26383470446 0x5ec07a828301d2 0xdc313839101a6) (w 0x3f40b781f3055e 0x31c04382ff0052 0x186430b801100de 0x1ec0068615004a))) (q (q (w 0xda006c011089e 0x34067801101a2 0x46119812a801b 0x24aa012c25d0019) (w 0xa2c3fd40298642 0x8bc147832b063e 0x19ac09283f702be 0x18d433186750c16)) (q (w 0x35434580c30aa2 0x199c1c0867c806f 0x484378836880df 0x16b4319866f0ce2) (w 0x1bc33a407b8186 0x26c117863880df 0x45407a4087838a 0x26e0068a13053e)))) (q (q (q (w 0x245a063c00d02ba 0x22a413c80e103ca 0xe0431340cf801a 0x34e1e4866881a3) (w 0x3206cc1cf0019 0xa8c00640db83aa 0x3ae150800c81c7 0x3202fc05f0019)) (q (w 0x29c00640a98152 0x296052800c814f 0x32076c26f0019 0x9c400640ef84d6) (w 0x3f613a800c81e7 0x3207fc2770019 0xaa4006410584e6 0x43e13c800c8213))) (q (q (w 0x32089c0250395 0xfc006411583b6 0x226044800c807f 0x3208dc29f0019) (w 0x9a4006411d83b2 0x486152800c823f 0x32091c26d0019 0x1d14006412584aa)) (q (w 0x37606e800c8257 0x3204cc0990019 0x22fc0064131856e 0x50e160800c826b) (w 0x32070c0e10019 0x2514006414b902e 0x5564d6800c829f 0x4da0abc5630019))))) (q (q (q (q (w 0xb8c0064137804a 0x576173800c82b7 0x32010c0250041 0x314006416793d2) (w 0x8e011800c818b 0x32017c02f0019 0x524006416d862e 0x5be196800c8293)) (q (w 0x320bdc17d0019 0x874006417d82fe 0x236046800c82ff 0x32081c1030019) (w 0xcc400641818436 0x61e1a9800c830b 0x3200cc0190019 0x158400640038006))) (q (q (w 0x27604e800c831b 0x320c7c5350019 0x5c4006416182c2 0x64e0f5800c82e3) (w 0x320cbc8a90019 0x60c006407380e6 0x4e009800c8307 0x32026c04d0019)) (q (w 0x1aac0064007800e 0x360a0800c833b 0x1520a0c0250399 0x3b41b04025804a) (w 0x47c4954055846a 0x220d0c1b30596 0x12e093804b002a 0x12c25b829b0145)))) (q (q (q (w 0x12e15a82dd024e 0x28e12280930301 0x2e20d1c2fd0301 0x696004816300fa) (w 0x19a20d3c3150ccd 0x69e0d384911522 0xbb20e2c27b01e5 0x18d206dc11f01b6)) (q (w 0x3f2043c087045e 0x17430c41c784f6 0xa4079405d8c2a 0xfc04d4135826a) (w 0x21c403441c98296 0x4c039406986ea 0xfc0d04013807e 0x48407a41a19326))) (q (q (w 0xe4c03840eb81d6 0x1cc1ac891680e3 0x17dc067412180be 0xe5a0e5c0e10242) (w 0xaca024c3a70092 0x1bcc0694087810e 0x9ec08281bf0492 0x154403d806f010e)) (q (w 0x2dc00b85a10186 0xd341a880491326 0x61c097805f122e 0x1be07081cb000a) (w 0x34e1d181d70729 0x95c1e6815702c1 0x34c0938253002a 0xe5c05883ba81a7)))))) (q (q (q (q (q (w 0x55e399819e8163 0x264c27381bb072d 0x1bc0694161874e 0x6ee08f82ec80df) (w 0x92a0e5c35d0c99 0x72c08bc11703fa 0x1544082818f04f6 0x41606a87010186)) (q (w 0x264c097862101b6 0x1ce01f85f700e6 0x63c08280370395 0x35438084d3033a) (w 0xdc1898028806f 0x17dc03980051326 0x1601f812f00de 0xa630e80d10c3d))) (q (q (w 0xde31085f7025e 0x186a002c993000a 0x1ce30e861f0962 0x17dc002814b016d) (w 0x30c2a8811681a3 0x3f4310827b0c32 0x21a06dc0d1000a 0x34406d807b038e)) (q (w 0x18942fb80c30aa2 0x52002c993000a 0x63c011818303ea 0x25c4f1805f0236) (w 0x2dc01f809d01ea 0x6a200ac05f000a 0x188430c82590002 0x164430e86250726)))) (q (q (q (w 0x1bc011c0c30b5a 0x189200ac005002a 0x47c0ab405d80ba 0x186c130834280f7) (w 0x54043c61f0c4e 0x264c02f812f00de 0x8e0a58022802b 0x17dc01180b7073d)) (q (w 0x5407e827b00de 0x1882002c993000a 0x1e1c0bf40158052 0x541d384ed0047) (w 0x48c09789930053 0x1ca037c05f000a 0x17c03780d50e02 0x1c4312405f825e))) (q (q (w 0x46c1cf406f816e 0x17c0b8813504f6 0x30c2d6806f0bee 0x157202fc9930bee) (w 0xe9c27681650652 0x49c11a804b0eb2 0x17dc1e680a9014a 0x3ca025c00500be)) (q (w 0x3e4167406f82ae 0x123c0668223016a 0xac00681ab01de 0x186c016803d069a) (w 0xf3402f89930c42 0x30c2d681e70a4a 0x17dc00280950096 0x640234005801e))))) (q (q (q (q (w 0x52006c61d0c4a 0x4bc01f809b1326 0x11e2fb8019800a 0xc32025c5f7019e) (w 0x1c0430e861b0daa 0x52c4c9805f81aa 0x662fb804b0032 0x4bc0448055010d)) (q (w 0x12e04785f71326 0x42c10883d70325 0x187c31386211316 0x16e4380861d0c2a) (w 0xc406180d50a82 0x49c4b9877880ab 0x17dc4c9805480e3 0x4ac07a8931037e))) (q (q (w 0x15609f810f013a 0x262c08583d50ae9 0x187c30d8621061a 0x3542b287010c3a) (w 0x24c402a809783ce 0x12c09580f901ea 0x264c04e85f70392 0x6a00cc0050032)) (q (w 0x6e0238005018e 0x89c14a849900d9 0x54401381370382 0x4cc0e187670232) (w 0x17ac4c585fd0daa 0x187c00a86270c42 0x6c072861d0c2a 0x30c06a85910e02)))) (q (q (q (w 0x11c00280c70062 0x264c00c85f7014a 0x17dc063805e8037 0x264c00280470036) (w 0x19c16b80088037 0x6c00c808f0152 0x3e404b82d2808f 0xd3401582e501de)) (q (w 0x149430d802d007a 0x50c4c9809503ce 0x17dc0238019011e 0x5200cc0050036) (w 0x33c09780b1074e 0x6e4c980e10bee 0x17dc09781230051 0x40400440298036))) (q (q (w 0x9ec07180f50076 0x2a40538171026a 0xa400c801b0bee 0x65401381368053) (w 0x1d840428767044a 0x189c2fe86d50332 0x187c00a86190c42 0x1564014861d0c2a)) (q (w 0x17dc1da80310b0a 0x264c00d80a50032 0x24418c80aa802b 0x93402780e88037) (w 0xbe41d984cf0082 0xeec1e182d905ee 0x2bc149801b0722 0x64002817110e2)))))))) (q (q (q (q (q (q (w 0xdd2013c0e1002a 0x61c087806300d6 0x1e3c00d4027804e 0xa4a00dc0910156) (w 0xeec16d82c705ee 0x9c014c01b0722 0x1f9a013c015000a 0x6c44b980f502fa)) (q (w 0x21c40308391029e 0x5c4034801b0046 0x9c00a85f7000a 0x264c00a80050052) (w 0xf0c0458034802b 0xbc411a80710406 0x54047805b024e 0x2641d0401b800a))) (q (q (w 0x684172826501e2 0x8e04785f71326 0x21c13d812f01f9 0x186431086270276) (w 0x6425c80230c3e 0x542fb801b1326 0xe840784023800a 0x10a013c2e504ca)) (q (w 0x30c2fe859101be 0x1884313842b0646 0x9c30f861b0c32 0x6c011809500ce) (w 0x544c985f7011e 0x1600780050032 0x88c11c89a30bd5 0x3fc13d82b304b2)))) (q (q (q (w 0x84c17e40158016 0x11f40d383548033 0x245c083834d037e 0x2ec04481210092) (w 0x1406980170b42 0xbe407588148037 0xde410f82eb0126 0x8e42f5806500fe)) (q (w 0x58403a82590446 0x43c13d81ad037e 0x6c31280fd032e 0x2c00780d30176) (w 0x45200dc5f7000a 0x962011c0d90376 0x24c00f40278e82 0x14011816701ea))) (q (q (w 0x8e044803f0bee 0xa9c03d402b806e 0x14015811502de 0x8e01185f7079a) (w 0x1862015c07d0011 0x9ec005807f017a 0x14405c402d801e 0x43c0aa8093005a)) (q (w 0x14011800301fa 0x19403f8310805b 0xd611182390bd6 0x47401a81c704b1) (w 0x514312800f002a 0x2c0b680d50e02 0x17dc00d8023005a 0x6bc07a4015800a))))) (q (q (q (q (w 0x14051803f0026 0x58c00c80b88027 0x3f408781550006 0x54009816d0146) (w 0x7a009c993000a 0x3b404480050142 0x41c00440158026 0x4c05480a7000a)) (q (w 0x36407782ec8033 0x2c01386188037 0x38c07a8093001e 0x4c00d80f304f6) (w 0x1400185f7002a 0x57411180cc8037 0x3d200fc0c30b5a 0xbd4247801f0126))) (q (q (w 0xc00d8115033e 0x17dc0028621079a 0x15640b5824a8037 0x51400a81c50062) (w 0x354380801b0032 0x34002800b0bee 0x1406185910016 0x1bbc041400d8bee)) (q (w 0x6c00681bf0033 0x36002800b0bee 0x3408a82a700dd 0x17dc1e680050036) (w 0x38c07a400d802a 0x3200dc00301e6 0x28c00d400d9326 0xae40b180b88037)))) (q (q (q (w 0x29c054802b145a 0x4c014800b014a 0x1400680150036 0x56a00dc01501e6) (w 0x3a4491401f834a 0x7c04682290102 0xa9c02680670572 0x6c0ad81430596)) (q (w 0x4c2fb83cd0016 0x4e00a8005001a 0x2c007809f0165 0x68c1098223002a) (w 0x45405181550006 0x264c0098005001a 0x15c00b40058d46 0x4e47b8004801b))) (q (q (w 0x560a9851f0041 0x6e0e082250415 0x9ec10080110495 0xcac214831f05d2) (w 0x30c2a884d302be 0x8ac00a83b88023 0x560c8823f0d2a 0x7e0dc8223099d)) (q (w 0x23dc00ec0e70039 0x11343104021800a 0x142c00d80150047 0x35400b85510a5e) (w 0x8430c84150186 0x1854002861d01f6 0x5d400f805c802b 0x1b543808337083e)))))) (q (q (q (q (q (w 0x3543458a5107da 0x187407d861f021a 0x1400a80210c32 0x6e1d5810c802b) (w 0x113c00ac0150c29 0x1ecc1c185ea803f 0x188406185510c32 0x23dc00e800511ee)) (q (w 0x7e30a801f000a 0x1862013c4530029 0x188413080bf003a 0x189c013801507a6) (w 0x113c00288f7003e 0x1e8200ac615002a 0x9143c18181081a 0x189453180f5003b))) (q (q (w 0xdb411f859102b2 0x1426980030186 0x540058619082a 0x7e229861d0c42) (w 0x2142fe813d0009 0x18840c8801f0c4e 0x1400a800b0c32 0x8fc2c88078803f)) (q (w 0xe12013c0c306da 0xa600180f501c6 0x216401480270c4d 0x64400f861f0972) (w 0x14310800b0c32 0x1864022801507a6 0x1431080150016 0x7e002801f0a4e)))) (q (q (q (w 0x15fc0964027889e 0x88c05685170302 0x8040dc8291051a 0xa600b85790972) (w 0x6a015c44d003d 0x25f200dc17502ee 0x4600884bb02f2 0x43a001c0030d85)) (q (w 0xb648b839b0066 0x40c3b08223028d 0x2a405280090bfa 0x2c30c817b005a) (w 0x88c26a8258805b 0x3dc0b9818102be 0x126428b857f07be 0x62400b85790972))) (q (q (w 0x1ca019c0290316 0x6fc1a68175005a 0xa401980830222 0x15642c280030c4e) (w 0x187c36a80310192 0x186400f845b089a 0x187400280150016 0x440414003804e)) (q (w 0x7c40a481bf01b2 0x6c10081b904f6 0x2c30c801f0c4e 0x187c0018625002a) (w 0xac00b85790daa 0x46013861d000a 0x164089853301ad 0x124445180190222))))) (q (q (q (q (w 0x1b542ac801109a6 0xc312802b0062 0x1430c80270c3a 0x3c00a800b040e) (w 0xc229819a8007 0x13b408480e88017 0x4a40de84290682 0xeec1df833b0156)) (q (w 0x434a85570db6 0x3c30c800302d2 0x1400580cb08a6 0xd0407440118046) (w 0x123c1df83bb031a 0x187431283ef036e 0x1434a85550d06 0x430c813900a6))) (q (q (w 0x4540b4814d0c42 0x44001844d08a6 0x8b430a400b8016 0x62401240118bd6) (w 0x187431380fb0372 0x1400580030c2a 0x186400884530c32 0xdb4002400b801e)) (q (w 0x7406e40118046 0x186400882230272 0x2c2268453000a 0x83a005c00f0006) (w 0x3407d814100ee 0x18840c4844f0c3a 0xdb40dc836b0a82 0x140018031036a)))) (q (q (q (w 0x3c30a85eb045a 0x614263400d8c32 0x53409881b3079a 0x7ca008c003022a) (w 0x49411a82a70742 0x454003844f1242 0x5ac1b640158006 0x188408a8011002f)) (q (w 0x140078003002a 0xcec13d83568023 0x400483bb005e 0x1c2938039018a) (w 0x44313842b0322 0xc00a86210c3e 0x186400b8005001e 0x1400780150c42))) (w 0x2c0068003022a 0x980c10042 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h79 h95 h103 h107 h108 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u39 := (R (R (R Z3969 u15 15) u79 79) u103 103)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2562403 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1331 82),Z2678,Z3945⟩,⟨(R u107 Z554 107),Z1503,Z2947,(R u107 Z554 107)⟩,⟨Z949,(R Z1850 u108 108),Z3318,Z949⟩,⟨(R u119 Z1162 119),(R Z2297 u61 61),Z3800,(R u119 Z1162 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1393 u95 95) u123 123),Z2733,(R (R Z3977 u15 15) u79 79)⟩,⟨Z652,Z1532,(R Z2991 u50 50),Z652⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),Z3496,(R u82 Z999 82)⟩,⟨Z1211,Z2349,Z3837,Z1211⟩⟩,⟨⟨(R Z298 u66 66),Z1426,Z2799,Z4061⟩,⟨Z713,(R Z1629 u31 31),(R Z3094 u59 59),Z713⟩,⟨Z1057,(R u112 Z2052 112),Z3579,Z1057⟩,⟨Z1239,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3877,Z1239⟩⟩,⟨⟨(R u65 Z443 65),Z1455,(R Z2880 u55 55),Z4153⟩,⟨(R u112 Z819 112),Z1746,Z3221,(R u112 Z819 112)⟩,⟨(R u82 Z1109 82),(R u34 Z2122 34),Z3639,(R u82 Z1109 82)⟩,⟨(R Z1282 u81 81),(R u119 Z2621 119),Z3914,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1343,Z2691,Z3956⟩,⟨Z572,Z1510,(R (R Z2960 u123 123) u125 125),Z572⟩,⟨Z961,(R u39 Z1866 39),Z3328,Z961⟩,⟨Z1184,(R Z2302 u61 61),Z3810,Z1184⟩⟩,⟨⟨(R u65 Z225 65),Z1398,Z2753,Z4024⟩,⟨Z664,Z1536,Z2997,Z664⟩,⟨(R u82 Z1009 82),(R u98 Z1937 98),Z3521,(R u82 Z1009 82)⟩,⟨Z1217,(R u112 Z2359 112),Z3849,Z1217⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),Z1432,(R Z2804 u114 114),Z4069⟩,⟨Z721,Z1644,(R (R Z3119 u123 123) u128 128),Z721⟩,⟨Z1064,(R u112 Z2057 112),Z3594,Z1064⟩,⟨Z1248,Z2499,Z3882,Z1248⟩⟩,⟨⟨(R u65 Z450 65),Z1478,(R u119 Z2891 119),Z4157⟩,⟨(R Z824 u79 79),(R u107 Z1792 107),(R (R Z3225 u125 125) u128 128),(R Z824 u79 79)⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3735,(R u82 Z1119 82)⟩,⟨(R u18 Z1290 18),(R u119 Z2633 119),Z3918,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1367 u31 31) u59 59),(R Z2696 u114 114),Z3960⟩,⟨(R Z616 u108 108),Z1515,Z2966,(R Z616 u108 108)⟩,⟨(R Z967 u81 81),Z1888,Z3339,(R Z967 u81 81)⟩,⟨Z1191,(R (R Z2323 u111 111) u125 125),Z3826,Z1191⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2761,Z4044⟩,⟨(R Z668 u79 79),Z1541,(R Z3013 u114 114),(R Z668 u79 79)⟩,⟨Z1027,(R u98 Z1948 98),Z3543,Z1027⟩,⟨Z1225,(R u112 Z2370 112),Z3861,Z1225⟩⟩,⟨⟨(R Z403 u71 71),Z1438,(R u127 (R u119 Z2841 119) 127),Z4076⟩,⟨Z788,(R (R Z1655 u95 95) u128 128),(R (R Z3123 u108 108) u128 128),Z788⟩,⟨(R u18 Z1077 18),(R u107 Z2091 107),Z3614,(R u18 Z1077 18)⟩,⟨Z1264,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3886,Z1264⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),(R Z2911 u128 128),Z4161⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z907 82)⟩,⟨Z1129,(R u107 Z2211 107),Z3756,Z1129⟩,⟨Z1311,Z2653,Z3925,Z1311⟩⟩⟩,⟨⟨⟨Z172,Z1381,(R (R Z2721 u55 55) u61 61),(R (R Z3966 u15 15) u79 79)⟩,⟨Z637,Z1527,Z2972,Z637⟩,⟨(R u18 Z983 18),(R (R Z1901 u97 97) u103 103),Z3489,(R u18 Z983 18)⟩,⟨Z1200,(R Z2327 u125 125),Z3830,Z1200⟩⟩,⟨⟨Z281,Z1413,(R Z2778 u50 50),Z4049⟩,⟨Z701,Z1552,Z3071,Z701⟩,⟨(R Z1046 u17 17),(R (R u39 Z1979 39) u55 55),Z3572,(R Z1046 u17 17)⟩,⟨Z1229,(R u112 Z2476 112),Z3873,Z1229⟩⟩,⟨⟨(R u1 Z426 1),Z1444,(R u119 (R Z2855 u103 103) 119),Z4128⟩,⟨Z814,(R u98 Z1735 98),(R Z3199 u61 61),Z814⟩,⟨(R u18 Z1094 18),(R u107 Z2103 107),Z3619,(R u18 Z1094 18)⟩,⟨Z1273,(R (R Z2615 u55 55) u59 59),Z3902,Z1273⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z1499 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z4165⟩,⟨Z926,(R u98 Z1829 98),(R u63 Z3269 63),Z926⟩,⟨(R u7 Z1141 7),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3787,(R u7 Z1141 7)⟩,⟨(R u82 Z1323 82),Z2664,Z3938,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),Z2681,Z3946⟩,⟨(R u107 Z558 107),Z1504,Z2948,(R u107 Z558 107)⟩,⟨Z951,Z1852,Z3321,Z951⟩,⟨(R u119 Z1168 119),Z2298,Z3801,(R u119 Z1168 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1394,Z2736,(R (R Z3978 u15 15) u79 79)⟩,⟨Z653,Z1533,Z2992,Z653⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z3498,(R u82 Z1000 82)⟩,⟨Z1213,(R u112 Z2356 112),Z3839,Z1213⟩⟩,⟨⟨(R u39 (R u7 Z307 7) 39),Z1427,(R Z2800 u114 114),Z4062⟩,⟨Z716,(R Z1630 u31 31),(R Z3096 u59 59),Z716⟩,⟨Z1058,(R u112 Z2054 112),Z3589,Z1058⟩,⟨Z1242,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3879,Z1242⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R Z2881 u55 55),Z4154⟩,⟨(R u112 Z821 112),(R u39 Z1765 39),Z3222,(R u112 Z821 112)⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3641,(R u82 Z1113 82)⟩,⟨(R Z1283 u81 81),Z2623,Z3915,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1363 u31 31) u59 59),Z2692,Z3957⟩,⟨Z597,Z1512,(R (R Z2961 u123 123) u125 125),Z597⟩,⟨Z963,(R u39 Z1867 39),Z3333,Z963⟩,⟨Z1187,Z2307,Z3813,Z1187⟩⟩,⟨⟨(R u65 Z226 65),Z1399,Z2755,Z4032⟩,⟨(R Z665 u79 79),Z1538,Z2998,(R Z665 u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),Z3538,(R u82 Z1010 82)⟩,⟨Z1222,(R u112 Z2367 112),Z3854,Z1222⟩⟩,⟨⟨(R u7 Z363 7),Z1433,(R Z2805 u114 114),Z4073⟩,⟨Z722,Z1646,(R (R (R Z3120 u108 108) u123 123) u128 128),Z722⟩,⟨Z1069,(R Z2060 u103 103),Z3595,Z1069⟩,⟨(R Z1256 u17 17),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3883,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z452 65),Z1479,(R u119 Z2892 119),Z4158⟩,⟨(R u18 Z890 18),(R (R Z1795 u97 97) u103 103),(R (R Z3226 u125 125) u128 128),(R u18 Z890 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3738,(R u82 Z1120 82)⟩,⟨(R u18 Z1293 18),(R Z2644 u123 123),(R (R Z3919 u15 15) u79 79),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1369,(R Z2697 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z617 u108 108),Z1516,Z2968,(R Z617 u108 108)⟩,⟨(R u18 Z971 18),Z1898,Z3341,(R u18 Z971 18)⟩,⟨Z1192,(R Z2324 u111 111),Z3827,Z1192⟩⟩,⟨⟨(R u65 Z239 65),Z1407,Z2762,Z4045⟩,⟨(R Z670 u79 79),Z1542,(R Z3015 u114 114),(R Z670 u79 79)⟩,⟨Z1032,(R u98 Z1949 98),Z3553,Z1032⟩,⟨Z1226,(R u112 Z2371 112),Z3864,Z1226⟩⟩,⟨⟨(R Z404 u71 71),Z1439,(R u127 (R u119 Z2843 119) 127),Z4077⟩,⟨Z789,(R (R Z1656 u95 95) u128 128),Z3177,Z789⟩,⟨(R u18 Z1081 18),(R u107 Z2093 107),Z3615,(R u18 Z1081 18)⟩,⟨Z1265,Z2594,Z3896,Z1265⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),Z2912,Z4162⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R u63 Z3265 63),(R u82 Z910 82)⟩,⟨Z1130,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3763,Z1130⟩,⟨(R u82 Z1316 82),Z2654,Z3934,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z175,(R (R Z1389 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),(R (R Z3971 u15 15) u79 79)⟩,⟨Z638,Z1528,Z2977,Z638⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z3491,(R u18 Z985 18)⟩,⟨Z1201,(R (R Z2328 u111 111) u125 125),Z3832,Z1201⟩⟩,⟨⟨Z287,Z1421,(R Z2779 u50 50),Z4050⟩,⟨Z705,Z1606,Z3086,Z705⟩,⟨(R Z1048 u17 17),Z2011,Z3574,(R Z1048 u17 17)⟩,⟨Z1230,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3874,Z1230⟩⟩,⟨⟨(R u65 Z434 65),Z1446,Z2859,Z4129⟩,⟨(R u112 Z816 112),(R u98 Z1736 98),(R Z3200 u61 61),(R u112 Z816 112)⟩,⟨(R u82 Z1103 82),(R u107 Z2106 107),Z3620,(R u82 Z1103 82)⟩,⟨Z1274,(R (R Z2616 u55 55) u59 59),Z3903,Z1274⟩⟩,⟨⟨Z546,Z1500,(R (R Z2935 u59 59) u61 61),Z4166⟩,⟨Z935,(R u98 Z1837 98),(R u63 Z3271 63),Z935⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3789,(R (R Z1151 u31 31) u55 55)⟩,⟨(R u82 Z1325 82),Z2665,Z3939,(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1334 82),Z2682,Z3951⟩,⟨(R Z559 u79 79),Z1507,Z2958,(R Z559 u79 79)⟩,⟨Z952,(R u39 Z1854 39),Z3324,Z952⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2299 u61 61),Z3803,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1395,(R u119 Z2739 119),(R (R Z3979 u15 15) u79 79)⟩,⟨Z654,Z1534,Z2994,Z654⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z3506,(R u82 Z1007 82)⟩,⟨Z1214,(R u112 Z2357 112),Z3841,Z1214⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),Z1429,(R Z2801 u114 114),Z4063⟩,⟨Z718,(R Z1631 u31 31),Z3112,Z718⟩,⟨Z1059,(R u112 Z2055 112),Z3591,Z1059⟩,⟨Z1245,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3880,Z1245⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R Z2883 u55 55),Z4155⟩,⟨(R u112 Z822 112),(R u107 Z1780 107),Z3223,(R u112 Z822 112)⟩,⟨(R u82 Z1114 82),(R u34 Z2134 34),Z3686,(R u82 Z1114 82)⟩,⟨(R Z1285 u81 81),(R u119 Z2627 119),Z3916,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1364 u31 31) u59 59),Z2693,Z3958⟩,⟨(R Z613 u108 108),Z1513,(R (R Z2964 u123 123) u125 125),(R Z613 u108 108)⟩,⟨(R Z964 u81 81),Z1886,Z3335,(R Z964 u81 81)⟩,⟨Z1189,Z2309,Z3817,Z1189⟩⟩,⟨⟨(R u65 Z227 65),Z1400,Z2756,Z4035⟩,⟨(R Z666 u79 79),Z1539,Z3003,(R Z666 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z3539,(R u82 Z1011 82)⟩,⟨Z1223,(R u112 Z2368 112),Z3858,Z1223⟩⟩,⟨⟨(R Z400 u71 71),Z1436,(R u127 (R u119 Z2834 119) 127),Z4074⟩,⟨Z723,Z1649,(R (R Z3121 u108 108) u123 123),Z723⟩,⟨(R Z1072 u81 81),Z2064,Z3596,(R Z1072 u81 81)⟩,⟨(R Z1260 u17 17),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3884,(R Z1260 u17 17)⟩⟩,⟨⟨Z471,Z1481,(R u119 Z2895 119),Z4159⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R (R Z3227 u125 125) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3739,(R u82 Z1121 82)⟩,⟨(R u18 Z1299 18),Z2647,Z3923,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1370,Z2700,(R (R Z3964 u15 15) u79 79)⟩,⟨Z618,Z1519,Z2969,Z618⟩,⟨(R u18 Z972 18),(R (R Z1899 u97 97) u103 103),Z3445,(R u18 Z972 18)⟩,⟨Z1197,(R (R Z2325 u111 111) u125 125),Z3828,Z1197⟩⟩,⟨⟨(R Z244 u71 71),Z1411,Z2767,Z4046⟩,⟨Z671,Z1546,(R Z3016 u114 114),Z671⟩,⟨Z1038,(R u39 Z1959 39),Z3559,Z1038⟩,⟨Z1227,Z2380,Z3866,Z1227⟩⟩,⟨⟨(R u1 Z420 1),Z1440,(R u127 (R u119 Z2847 119) 127),Z4078⟩,⟨Z791,(R (R Z1657 u95 95) u128 128),Z3195,Z791⟩,⟨(R u18 Z1087 18),Z2096,Z3616,(R u18 Z1087 18)⟩,⟨Z1267,Z2597,(R (R Z3897 u15 15) u79 79),Z1267⟩⟩,⟨⟨Z512,(R (R Z1497 u95 95) u125 125),Z2922,Z4163⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R u63 Z3266 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u7 Z1132 7),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3774,(R u7 Z1132 7)⟩,⟨(R u82 Z1319 82),Z2655,Z3936,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z1390 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),(R (R Z3975 u15 15) u79 79)⟩,⟨(R Z639 u15 15),Z1529,Z2978,(R Z639 u15 15)⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z3493,(R u82 Z997 82)⟩,⟨Z1202,Z2329,Z3833,Z1202⟩⟩,⟨⟨Z293,Z1424,Z2788,Z4059⟩,⟨Z706,Z1617,(R Z3092 u59 59),Z706⟩,⟨Z1051,(R u39 Z2021 39),Z3575,Z1051⟩,⟨Z1231,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3875,Z1231⟩⟩,⟨⟨(R u65 Z437 65),Z1447,Z2870,Z4131⟩,⟨Z817,(R u98 Z1739 98),(R Z3201 u61 61),Z817⟩,⟨(R u82 Z1107 82),Z2109,Z3632,(R u82 Z1107 82)⟩,⟨Z1277,(R (R Z2619 u55 55) u59 59),Z3908,Z1277⟩⟩,⟨⟨(R u107 Z547 107),Z1501,(R (R Z2938 u59 59) u61 61),Z4167⟩,⟨(R Z941 u17 17),(R u98 Z1838 98),(R u63 Z3273 63),(R Z941 u17 17)⟩,⟨Z1156,Z2239,Z3792,Z1156⟩,⟨(R u82 Z1328 82),(R Z2671 u50 50),(R (R Z3940 u15 15) u79 79),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1341,Z2690,Z3955⟩,⟨Z565,Z1509,(R (R Z2959 u123 123) u125 125),Z565⟩,⟨Z960,(R u39 Z1855 39),Z3325,Z960⟩,⟨Z1182,(R Z2300 u61 61),Z3806,Z1182⟩⟩,⟨⟨(R u1 Z213 1),Z1397,(R Z2751 u125 125),(R (R Z3980 u15 15) u79 79)⟩,⟨Z663,Z1535,Z2995,Z663⟩,⟨(R u82 Z1008 82),(R u98 Z1936 98),Z3517,(R u82 Z1008 82)⟩,⟨Z1216,(R u112 Z2358 112),Z3847,Z1216⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),Z1430,(R Z2802 u114 114),Z4064⟩,⟨Z720,Z1643,(R (R (R Z3118 u108 108) u123 123) u128 128),Z720⟩,⟨Z1063,Z2056,Z3593,Z1063⟩,⟨Z1247,Z2488,Z3881,Z1247⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),(R Z2884 u55 55),Z4156⟩,⟨(R u112 Z823 112),(R u107 Z1781 107),(R (R Z3224 u125 125) u128 128),(R u112 Z823 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3733,(R u82 Z1115 82)⟩,⟨(R Z1286 u81 81),(R u119 Z2632 119),Z3917,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1366 u31 31) u59 59),(R Z2695 u114 114),Z3959⟩,⟨(R Z615 u108 108),Z1514,Z2965,(R Z615 u108 108)⟩,⟨(R Z966 u81 81),Z1887,Z3337,(R Z966 u81 81)⟩,⟨Z1190,Z2311,Z3823,Z1190⟩⟩,⟨⟨(R u65 Z237 65),Z1401,Z2757,Z4040⟩,⟨(R Z667 u79 79),Z1540,Z3004,(R Z667 u79 79)⟩,⟨Z1023,(R u98 Z1944 98),Z3540,Z1023⟩,⟨Z1224,(R u112 Z2369 112),Z3860,Z1224⟩⟩,⟨⟨(R Z402 u71 71),Z1437,(R u127 (R u119 Z2837 119) 127),Z4075⟩,⟨Z777,(R (R Z1654 u95 95) u128 128),(R (R (R Z3122 u108 108) u123 123) u128 128),Z777⟩,⟨Z1076,Z2074,Z3602,Z1076⟩,⟨Z1262,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3885,Z1262⟩⟩,⟨⟨Z497,Z1490,Z2897,Z4160⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u63 Z3235 63),(R u82 Z906 82)⟩,⟨Z1126,(R u98 Z2163 98),Z3741,Z1126⟩,⟨(R u18 Z1303 18),Z2652,Z3924,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1375,Z2710,(R (R Z3965 u15 15) u79 79)⟩,⟨Z628,Z1525,Z2971,Z628⟩,⟨(R u18 Z981 18),(R (R Z1900 u97 97) u103 103),Z3488,(R u18 Z981 18)⟩,⟨Z1198,(R (R Z2326 u111 111) u125 125),Z3829,Z1198⟩⟩,⟨⟨Z276,Z1412,Z2768,Z4048⟩,⟨Z700,Z1551,(R Z3017 u114 114),Z700⟩,⟨(R Z1044 u17 17),(R u39 (R u7 Z1971 7) 39),Z3570,(R Z1044 u17 17)⟩,⟨Z1228,(R u63 (R u39 Z2396 39) 63),Z3868,Z1228⟩⟩,⟨⟨(R u1 Z423 1),Z1441,(R u127 (R u119 Z2850 119) 127),Z4127⟩,⟨Z794,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3198 u61 61),Z794⟩,⟨(R u18 Z1089 18),(R u107 Z2102 107),Z3617,(R u18 Z1089 18)⟩,⟨Z1268,Z2598,Z3901,Z1268⟩⟩,⟨⟨Z515,(R Z1498 u125 125),(R (R Z2933 u59 59) u61 61),Z4164⟩,⟨Z917,(R u98 Z1828 98),(R u63 Z3268 63),Z917⟩,⟨(R u7 Z1135 7),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3784,(R u7 Z1135 7)⟩,⟨(R u82 Z1322 82),Z2656,Z3937,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z1392 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),(R (R Z3976 u15 15) u79 79)⟩,⟨Z650,Z1530,(R Z2989 u50 50),Z650⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z3495,(R u82 Z998 82)⟩,⟨Z1210,Z2339,Z3835,Z1210⟩⟩,⟨⟨(R Z296 u66 66),Z1425,Z2794,Z4060⟩,⟨Z707,(R Z1628 u31 31),(R Z3093 u59 59),Z707⟩,⟨Z1052,(R u112 Z2051 112),Z3577,Z1052⟩,⟨Z1235,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3876,Z1235⟩⟩,⟨⟨(R u65 Z440 65),Z1452,Z2872,Z4132⟩,⟨(R u112 Z818 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3220,(R u112 Z818 112)⟩,⟨(R u82 Z1108 82),(R Z2115 u97 97),Z3635,(R u82 Z1108 82)⟩,⟨Z1280,(R (R Z2620 u55 55) u59 59),Z3912,Z1280⟩⟩,⟨⟨(R u107 Z548 107),Z1502,Z2946,(R u107 Z548 107)⟩,⟨Z948,(R u98 Z1841 98),Z3317,Z948⟩,⟨(R u119 Z1159 119),Z2243,Z3794,(R u119 Z1159 119)⟩,⟨(R u82 Z1329 82),(R Z2673 u50 50),Z3944,(R u82 Z1329 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
