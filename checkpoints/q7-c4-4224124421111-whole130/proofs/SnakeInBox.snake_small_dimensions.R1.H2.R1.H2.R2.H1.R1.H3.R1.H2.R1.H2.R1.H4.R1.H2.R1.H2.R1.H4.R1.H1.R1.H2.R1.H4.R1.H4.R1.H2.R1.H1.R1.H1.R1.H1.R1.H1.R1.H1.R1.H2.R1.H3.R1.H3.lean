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
private def s2575758 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449614) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879702695) (lf 7852466261) (lf 3359031)) (node (lf 936845490254913672) (lf 1482901) (lf 8929260084949279064226) (lf 3457393)) (node (lf 102814874558603) (lf 16980123835) (lf 9298240007367613317292) (lf 136349643374616)) (node (lf 56628003266567) (lf 13490512009) (lf 16712106168) (lf 105565330604086))) (node (node (node (lf 10134560903) (lf 16242221170) (lf 10134560903) (lf 10134560903)) (lf 106114751783085) (lf 66526426865689) (lf 3473729)) (node (lf 14161436819) (lf 101167352135830) (lf 15638257891) (lf 3219847)) (node (lf 10805813397) (lf 1135012671294636188) (lf 16175145169) (lf 131951865233436)) (node (lf 3825606697) (lf 129207314768011) (lf 8658067577) (lf 12482887738))) (node (node (node (lf 900812294652502150) (lf 138554572243056) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284441139) (lf 68725718605909) (lf 3342675)) (node (lf 10268893319) (lf 136901614297269) (lf 136904835915977) (lf 95667175669776)) (node (lf 10805813401) (lf 811075) (lf 134156727763122) (lf 14630469667)) (node (lf 58827026571307) (lf 14832738445) (lf 3547567) (lf 126456722931776))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 9298154428528259072156) (lf 3539303)) (node (lf 828750302635262088) (lf 9150449853405299277976) (lf 15772442795) (lf 10200834072)) (node (lf 1859747) (lf 1630279) (lf 139104664576213) (lf 100067235512366)) (node (lf 8633913990596238000266) (lf 63228026200147) (lf 3260709) (lf 16107044931)))) (node (node (node (node (lf 1597575) (lf 128657491050586) (lf 1597575) (lf 1597575)) (lf 35737416622125) (lf 16443416787) (lf 3506487)) (node (lf 3422773267) (lf 31339772796967) (lf 860261) (lf 3391859)) (node (lf 120409073868939) (lf 16980074669) (lf 1925351) (lf 95667980976156)) (node (lf 100617059377319) (lf 1044949476249747592) (lf 2072701) (lf 119858981978166))) (node (node (node (lf 13355901063) (lf 16913309820) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 12765570287955625000986) (lf 3178821)) (node (lf 117108525703317) (lf 35737953558581) (lf 15504007335) (lf 3441021)) (node (lf 221207) (lf 1441222253865271328) (lf 1990771) (lf 11677319203)) (node (lf 12416524455) (lf 7315497035) (lf 8658034753) (lf 126456320278586))) (node (node (lf 614411) (lf 32439284424723) (lf 14832853197) (lf 3473755)) (node (lf 819738705199775878) (lf 101717107875993) (lf 136905372803241) (lf 13087408144)) (node (lf 106113677861009) (lf 1859779) (lf 2007157) (lf 15435874339)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 3211543) (lf 136352327729216))) (node (node (lf 5301985297) (lf 8929043885775664726162) (lf 14832771233) (lf 3342697)) (node (lf 3959660571) (lf 172627285393450) (lf 62129722712141) (lf 102264782405656)) (node (lf 1482915) (lf 12027736542807803314182) (lf 9150688575524852891828) (lf 13087653934)) (node (lf 7315267629) (lf 14698586323) (lf 3309863) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 16443416725) (lf 3440955)) (node (lf 10403094675) (lf 1396146674501730326) (lf 1908965) (lf 3277173)) (node (lf 981886983818403978) (lf 12953428125) (lf 1974385) (lf 10469531676)) (node (lf 100617059360903) (lf 58829979623499) (lf 1711438235534524508) (lf 128655075131446))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833297) (lf 121510733439131) (lf 3342661)) (node (lf 1677910035) (lf 66524816023607) (lf 62129454243913) (lf 3408255)) (node (lf 2214830097) (lf 12953526433) (lf 1666395641519816754) (lf 12482723875)) (node (lf 11879653513) (lf 14027432139) (lf 3195139) (lf 136351925076026))) (node (node (lf 11476770955) (lf 92487031301390908245950482) (lf 121510733455517) (lf 3514795)) (node (lf 84626873552489231146975240) (lf 136902151184565) (lf 9150634525732254580904) (lf 15369109520)) (node (lf 864779649611399312) (lf 1745091) (lf 68727329415221) (lf 16107044899)) (node (lf 102816082665643) (lf 62127843434513) (lf 3359007) (lf 14630469699))) (node (node (lf 647175) (lf 7852204085) (lf 14765654176) (lf 3506539)) (node (lf 50031738724379) (lf 12550824107) (lf 68727060930637) (lf 10201186328)) (node (lf 1482925) (lf 1035937878814244998) (lf 66528306077753) (lf 15369355310)) (node (lf 1941677) (lf 16309248211) (lf 3359023) (lf 14630469710)))) (node (node (node (node (lf 188423) (lf 15705350250) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 1720470) (lf 3350935)) (node (lf 12013723795) (lf 101717107859607) (lf 1612345848116297798) (lf 3424633)) (node (lf 10805813403) (lf 16979959965) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 8486322021408760414342) (lf 99740291233316286277107722) (lf 16980549853) (lf 138550679928886))) (node (node (node (lf 110512261177481) (lf 136355146301546) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607889) (lf 120960977551514) (lf 3293515)) (node (lf 3691175943) (lf 66524816023593) (lf 66528037642313) (lf 3539327)) (node (lf 4362346513) (lf 1597507) (lf 134706483716275) (lf 1335363)) (node (lf 15637749897) (lf 14832771277) (lf 3350935) (lf 12885540928))) (node (node (lf 13624500363) (lf 133602945179827) (lf 14832803997) (lf 3408231)) (node (lf 720660063086346376) (lf 136902151184537) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 811043) (lf 1745101) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 102816082649227) (lf 14027399313) (lf 3522847) (lf 15435874371))) (node (node (lf 792721505079361672) (lf 16443154611) (lf 63229100089443) (lf 3285391)) (node (lf 6107127819) (lf 102816283967642) (lf 139104127639725) (lf 126454038577176)) (node (lf 1368103) (lf 7047028807) (lf 13872528070709319761976) (lf 133052584837166)) (node (lf 3288719399) (lf 8929206032956583854226) (lf 3522863) (lf 15704342606))))) (node (node (node (node (node (lf 1138823) (lf 14630559834) (lf 1138823) (lf 1138823)) (lf 11745452199) (lf 7852499029) (lf 3408183)) (node (lf 1204243) (lf 2007221) (lf 8929278099347788546210) (lf 3482023)) (node (lf 120407060603019) (lf 12550840477) (lf 1974507) (lf 138548666662936)) (node (lf 56628540137479) (lf 15638077641) (lf 136905574121656) (lf 12214362166))) (node (node (node (lf 11208302727) (lf 16643981413) (lf 11208302727) (lf 11208302727)) (lf 97318524526737) (lf 66526426767385) (lf 3506497)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 128108608643271) (lf 3375485)) (node (lf 14832378013) (lf 1581121) (lf 132507057856721) (lf 133051376877596)) (node (lf 7046832169) (lf 1053954476615417994) (lf 8658067569) (lf 119859250413626))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 63225610018867) (lf 68725718605853) (lf 3359067)) (node (lf 12282175639) (lf 106115288719529) (lf 136904835915945) (lf 100065222246416)) (node (lf 106113677893777) (lf 1630403) (lf 1099011914909499570) (lf 14631067738)) (node (lf 58827831877675) (lf 44535523139655) (lf 3383707) (lf 128655746220096))) (node (node (lf 139275) (lf 133603213598867) (lf 6376087631) (lf 3178857)) (node (lf 1269787) (lf 1531963) (lf 1062978719843958954) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 139104664576181) (lf 102266258800686)) (node (lf 1417261) (lf 63227623530515) (lf 3309861) (lf 16107724912)))) (node (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (lf 62125695688749) (lf 14295916693) (lf 3522871)) (node (lf 5570256915) (lf 31339772796951) (lf 893029) (lf 3424627)) (node (lf 837755303000948874) (lf 16980074653) (lf 1925295) (lf 100066027552796)) (node (lf 96218610196615) (lf 1663051) (lf 70926889558125) (lf 12214640694))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 12765570287955624935450) (lf 3195205)) (node (lf 954862087250813074) (lf 66524279136309) (lf 1044962122311188646) (lf 3539325)) (node (lf 1288081172622163990) (lf 1441222253865205792) (lf 64329148555347) (lf 11678277678)) (node (lf 11342766217) (lf 6241787981) (lf 8657969217) (lf 128655343566906))) (node (node (lf 2885902347) (lf 63225878470707) (lf 16980353243) (lf 3490139)) (node (lf 1253401) (lf 136901614297257) (lf 136904835670185) (lf 9664315408)) (node (lf 10805780625) (lf 630857) (lf 68727597867123) (lf 15436374118)) (node (lf 58827831861259) (lf 1712209) (lf 3424537) (lf 138551351017536))) (node (node (lf 385035) (lf 8929061900174174208146) (lf 1802448) (lf 3359083)) (node (lf 6107144219) (lf 172627285393434) (lf 62129722712109) (lf 105563317338136)) (node (lf 1417385) (lf 15503794375) (lf 9298262528114529304756) (lf 11677581358)) (node (lf 1417387) (lf 16309199059) (lf 3162411) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 15435874405) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 14161600663) (lf 3473723)) (node (lf 12013707411) (lf 1396146124410372118) (lf 1941733) (lf 3342709)) (node (lf 981886983751221386) (lf 16980123821) (lf 62129722695761) (lf 13087506460)) (node (lf 127005875364007) (lf 58829979639883) (lf 1711438235534458972) (lf 131953610063926))) (node (node (node (lf 110510650499207) (lf 138553901154406) (lf 110510650499207) (lf 110510650499207)) (lf 106114751733905) (lf 120960977617098) (lf 3162439)) (node (lf 1677910023) (lf 66524279136281) (lf 62129454243881) (lf 3441023)) (node (lf 4362346525) (lf 12953460897) (lf 1666395641519685682) (lf 12483584058)) (node (lf 15637815465) (lf 14832738507) (lf 3227907) (lf 138550948364346))) (node (node (lf 13624254603) (lf 92487031319405306755432466) (lf 139103053766861) (lf 3309923)) (node (lf 101715631349911) (lf 136901614280857) (lf 1925227) (lf 126453501706256)) (node (lf 319523) (lf 1679561) (lf 68727597867093) (lf 16107462768)) (node (lf 96218878664843) (lf 16174948557) (lf 3408159) (lf 14631329882))) (node (node (lf 647215) (lf 12416622771) (lf 1704096) (lf 3178861)) (node (lf 3959644179) (lf 12550824091) (lf 68727060930605) (lf 119856968712216)) (node (lf 1876141) (lf 1646665) (lf 13872528070710125199448) (lf 126455514972206)) (node (lf 1433647) (lf 14698569875) (lf 3408175) (lf 827470)))) (node (node (node (node (lf 319495) (lf 16107044965) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 14094483606) (lf 3375425)) (node (lf 14161207443) (lf 100617327796375) (lf 1612345848116297766) (lf 3449251)) (node (lf 10537361557) (lf 864793395117523100) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 1384489) (lf 129207314784459) (lf 139104597410012) (lf 105565599039546))) (node (node (node (lf 110512261243017) (lf 138554169589866) (lf 110512261243017) (lf 110512261243017)) (lf 8855301943827497320616) (lf 990912328639266970) (lf 3359055)) (node (lf 10256632912558071889926) (lf 66524816023577) (lf 66528037642281) (lf 83572547584016)) (node (lf 35736342732825) (lf 581699) (lf 134706483585203) (lf 1597603)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 3449251) (lf 119859653066816))) (node (node (lf 909820593553113227) (lf 133603213615283) (lf 16980353229) (lf 3424615)) (node (lf 828750302635278484) (lf 136901614182553) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 1368227) (lf 1876173) (lf 139104933028083) (lf 16644333688)) (node (lf 129205167055019) (lf 16174948497) (lf 3178789) (lf 15436636262))) (node (node (lf 936836693155217544) (lf 1515701) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 6107389979) (lf 12953542837) (lf 139104396091565) (lf 128653061865496)) (node (lf 56628003282983) (lf 7047094345) (lf 136905641238713) (lf 136351119769646)) (node (lf 3154468903) (lf 1744981) (lf 3178801) (lf 16107044942))))) (node (node (node (node (node (lf 1204359) (lf 15369715802) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 7852433429) (lf 3424567)) (node (lf 3422740499) (lf 16443154581) (lf 1876069) (lf 3539313)) (node (lf 120409073885339) (lf 16980074677) (lf 1974503) (lf 10469269532)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 16712007864) (lf 13087719478))) (node (node (node (lf 13355786375) (lf 16644874360) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 1794139) (lf 3522881)) (node (lf 29139004497941) (lf 100617260679318) (lf 15638257863) (lf 3391869)) (node (lf 14832345237) (lf 35737953509409) (lf 132506789224625) (lf 136349911810076)) (node (lf 7046897705) (lf 5436448843) (lf 8658067521) (lf 12483076154))) (node (node (node (lf 221195) (lf 138554706460786) (lf 221195) (lf 221195)) (lf 63225878454323) (lf 68725718491165) (lf 3391835)) (node (lf 12282159251) (lf 106115288719513) (lf 128108608430249) (lf 102264245534736)) (node (lf 10805813393) (lf 1663171) (lf 1099011914909499570) (lf 1876003)) (node (lf 32438747488267) (lf 5436465223) (lf 3178761) (lf 131954281152576))) (node (node (lf 385041) (lf 6863008549520194945170) (lf 778331) (lf 3228009)) (node (lf 1946378259) (lf 32439015923739) (lf 1941613) (lf 95667712540696)) (node (lf 1384611) (lf 56630151012359) (lf 139104933028053) (lf 105564793733166)) (node (lf 3288703019) (lf 63228026183699) (lf 3326245) (lf 16241279043)))) (node (node (node (node (lf 1335435) (lf 133055537627226) (lf 1335435) (lf 1335435)) (lf 35737416622121) (lf 16443482325) (lf 3359035)) (node (lf 5570453523) (lf 1396146674501828646) (lf 958565) (lf 3506547)) (node (lf 981870491076804746) (lf 12953493661) (lf 1892527) (lf 102265050841116)) (node (lf 100616656707719) (lf 50033081294923) (lf 14020102025498824900700) (lf 15369420854))) (node (node (node (lf 9740205152083120300038) (lf 131956831289446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106114751766673) (lf 12765570287405265141786) (lf 3227973)) (node (lf 954862087519248530) (lf 35737953558569) (lf 1908841) (lf 3359103)) (node (lf 1318945) (lf 11806492703664302850080) (lf 64329148424243) (lf 12214255651)) (node (lf 15637749927) (lf 7315529805) (lf 3162371) (lf 131953878499386))) (node (node (lf 5033517067) (lf 63225610002451) (lf 14832853149) (lf 3539291)) (node (lf 31337759301653) (lf 136901614297241) (lf 9150666052579048063144) (lf 119856431841296)) (node (lf 12953329817) (lf 11953940565911115726914) (lf 66528306159669) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 62127843434573) (lf 3375389) (lf 639043))) (node (node (lf 647179) (lf 1482805) (lf 14765654176) (lf 3391851)) (node (lf 50029725442067) (lf 172627285327898) (lf 68726792478797) (lf 10201096216)) (node (lf 1482921) (lf 13490512007) (lf 9298276040562678857908) (lf 119858445107246)) (node (lf 1450157) (lf 14295916691) (lf 3244331) (lf 16912449603)))) (node (node (node (node (lf 873787397950750854) (lf 15436914790) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688721) (lf 1720518) (lf 3506491)) (node (lf 14161191059) (lf 101717107957927) (lf 2007269) (lf 3252619)) (node (lf 1286173) (lf 16980123805) (lf 62129722695729) (lf 10469621788)) (node (lf 6715398561535624495238) (lf 50033081278475) (lf 139104664527069) (lf 133053121708086))) (node (node (node (lf 92919001325703) (lf 131957099724906) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607913) (lf 990912328639266970) (lf 3211591)) (node (lf 3691192343) (lf 35737953542169) (lf 66527500755017) (lf 3473791)) (node (lf 2214797329) (lf 106115288670369) (lf 1666395090623021106) (lf 12885426211)) (node (lf 12416524425) (lf 15906480331) (lf 3293443) (lf 12885450816))) (node (node (lf 11476885643) (lf 102816619602099) (lf 139103053766813) (lf 3342691)) (node (lf 101715094462601) (lf 106115288604825) (lf 59930564976683) (lf 128652524994576)) (node (lf 352291) (lf 1745097) (lf 68727597867061) (lf 16241279011)) (node (lf 129205167038635) (lf 14027432081) (lf 3473695) (lf 1876035))) (node (node (lf 9961593105863934033926) (lf 1482931) (lf 14765654176) (lf 3244397)) (node (lf 6107127827) (lf 12550758555) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 1876149) (lf 5436416071) (lf 13872528070710125199416) (lf 128654538260526)) (node (lf 26941189349415) (lf 16309182611) (lf 3440943) (lf 1876046)))) (node (node (node (node (lf 581639) (lf 16108003440) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 1622166) (lf 3408193)) (node (lf 12013756563) (lf 828762948696850582) (lf 1612345848116068390) (lf 3539321)) (node (lf 10537361549) (lf 1135012671697354924) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 3825541159) (lf 120410282221707) (lf 1056863) (lf 12482797626))) (node (node (node (lf 756688309946753158) (lf 133057014022256) (lf 756688309946753158) (lf 756688309946753158)) (lf 8855234388183685070992) (lf 120410617757850) (lf 3457359)) (node (lf 10268893331) (lf 106115288719541) (lf 108807751488355205353373736) (lf 85771570872336)) (node (lf 35736342732817) (lf 614467) (lf 134156727894226) (lf 639011)) (node (lf 1400875) (lf 14027432077) (lf 3482023) (lf 12885729344))) (node (node (lf 95117487743115) (lf 102816619585683) (lf 14832738461) (lf 3457383)) (node (lf 828746454143238280) (lf 7084382990303170461848) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 1400995) (lf 1876181) (lf 136905641320661) (lf 16912449571)) (node (lf 129205167022219) (lf 1080978823225868432) (lf 3195173) (lf 15704342595))) (node (node (lf 936845489248239752) (lf 12416622741) (lf 133606435250403) (lf 3408241)) (node (lf 102814874558611) (lf 12953542829) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 56628540153895) (lf 14027399367) (lf 16712106216) (lf 138550143057966)) (node (lf 1360113478899417126) (lf 6241820755) (lf 3162419) (lf 16241279054))))) (node (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 14832804051) (lf 3473719)) (node (lf 5570224147) (lf 1499191) (lf 827491) (lf 3359091)) (node (lf 120409073868947) (lf 12550774941) (lf 1974447) (lf 10940022812)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 136905574121656) (lf 12214452278))) (node (node (node (lf 11208417415) (lf 16912449637) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 12765570287955625001034) (lf 3547567)) (node (lf 86321931657363) (lf 1515577) (lf 15504007367) (lf 3416479)) (node (lf 8117288054694580748428) (lf 1441222253865271344) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 11879653543) (lf 6241755211) (lf 8658034801) (lf 15369453626))) (node (node (node (lf 352267) (lf 138555109113976) (lf 352267) (lf 352267)) (lf 63225475784723) (lf 14832853205) (lf 3440987)) (node (lf 12282159239) (lf 136902151184567) (lf 136905372803273) (lf 105562780467216)) (node (lf 12953329821) (lf 1728707) (lf 133605831098546) (lf 1876131)) (node (lf 58827831894059) (lf 5302214727) (lf 3244303) (lf 133053792796736))) (node (node (lf 647185) (lf 8929061901273753084066) (lf 778319) (lf 3309929)) (node (lf 1946378251) (lf 1414162721943142426) (lf 68727060930667) (lf 100065759117336)) (node (lf 1417379) (lf 12027628456416746422278) (lf 139104933028021) (lf 11677491246)) (node (lf 7315234859) (lf 12470512450370236071954) (lf 3211559) (lf 16241942642)))) (node (node (node (node (lf 1597579) (lf 136354072559706) (lf 1597579) (lf 1597579)) (lf 62125695688745) (lf 14832803989) (lf 3391803)) (node (lf 10134659219) (lf 1396146674501828630) (lf 1876195) (lf 3539315)) (node (lf 981886983818403986) (lf 16980123829) (lf 131957100691630) (lf 105563585773596)) (node (lf 127005875314855) (lf 58829174317131) (lf 1711438235534524524) (lf 126456051843126))) (node (node (node (lf 84122371432583) (lf 133056342933606) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607917) (lf 121510733439179) (lf 3293509)) (node (lf 1237015) (lf 35737953558553) (lf 66528037642343) (lf 3383707)) (node (lf 2214830105) (lf 12953526449) (lf 1666395641519816786) (lf 12215148598)) (node (lf 12416589993) (lf 7315628109) (lf 3187075) (lf 133053390143546))) (node (node (lf 10403029131) (lf 63225878437907) (lf 139103053766869) (lf 3318163)) (node (lf 48929945346069) (lf 106115288703129) (lf 8855486620552901755048) (lf 9664503824)) (node (lf 12953329809) (lf 1646787) (lf 68727329415253) (lf 15704809578)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 3522845) (lf 1597518))) (node (node (lf 385031) (lf 3825639475) (lf 1802400) (lf 3457387)) (node (lf 50029725442059) (lf 1414162721943142426) (lf 68726792478765) (lf 13087473688)) (node (lf 1876137) (lf 15503777927) (lf 2039929) (lf 11677769774)) (node (lf 1417357) (lf 133605361361107) (lf 3309867) (lf 16913031292)))) (node (node (node (node (lf 1105927) (lf 15704342629) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 14094483606) (lf 3522875)) (node (lf 10403111059) (lf 101717107957911) (lf 1892455) (lf 3375481)) (node (lf 10478164982626875818004) (lf 16980025501) (lf 62129722499121) (lf 119857237147676)) (node (lf 8486285992611741450374) (lf 58829174300683) (lf 16980549869) (lf 136351656640566))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 132503030800529) (lf 120960977617050) (lf 3342663)) (node (lf 3691175955) (lf 66524816023605) (lf 66527500754985) (lf 3506559)) (node (lf 4362346521) (lf 106115221553312) (lf 134706483716307) (lf 12886237248)) (node (lf 15637881001) (lf 13758980237) (lf 3326211) (lf 13087801408))) (node (node (lf 13624369291) (lf 100617462112403) (lf 16980353237) (lf 3359079)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 417827) (lf 1876169) (lf 112434528969722038816768052) (lf 16241680498)) (node (lf 129204227498123) (lf 16174948553) (lf 3490079) (lf 1876163))) (node (node (lf 114910844559497) (lf 12148170901) (lf 1859683) (lf 3342701)) (node (lf 3959644171) (lf 102816351084699) (lf 110016824881924623227781164) (lf 15369175064)) (node (lf 1026919682631073954) (lf 5973286983) (lf 13872528070710125068344) (lf 131953073193006)) (node (lf 3288719403) (lf 133605361344659) (lf 3457327) (lf 15435874382)))) (node (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 91882494582086001678942224) (lf 14094483606) (lf 3440961)) (node (lf 14161240211) (lf 101167352135846) (lf 1612345298024710182) (lf 3187075)) (node (lf 14832345243) (lf 1135009372759752860) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 7046766631) (lf 129206375243915) (lf 25636634718) (lf 13087752250))) (node (node (node (lf 900812294115631238) (lf 136355548954736) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466419) (lf 1810525) (lf 3490127)) (node (lf 100615582834823) (lf 101717107974297) (lf 136905372803303) (lf 10939924496)) (node (lf 88521223381137) (lf 680003) (lf 134156727894194) (lf 1335374)) (node (lf 32438747504683) (lf 15906611405) (lf 3514795) (lf 15369502784))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 16980353181) (lf 3506535)) (node (lf 828750302635278472) (lf 9150449853405433594024) (lf 130307900137643) (lf 85772107743256)) (node (lf 1466531) (lf 1026937276964864194) (lf 136905641320629) (lf 16912769148)) (node (lf 8633859947400709554314) (lf 1728595) (lf 3227941) (lf 15705071722))) (node (node (lf 936845490254913676) (lf 16443187381) (lf 8634112179769926238370) (lf 3441009)) (node (lf 120407060603027) (lf 12953542813) (lf 9298226494919463764140) (lf 133051108442136)) (node (lf 56628540203047) (lf 15638012103) (lf 136905574121656) (lf 102266795671606)) (node (lf 11879702699) (lf 7852433491) (lf 3309875) (lf 16643981390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d92424c3f10829 0x1b1a425c215043a 0x212e42586c10426 0x213619d83410931) (w 0x213e0a981590935 0x1b4a428c84b0a3d 0x1abc32b485380ca 0x174635785d08caf)) (q (w 0x215e09588558c36 0x17d632d869b0be9 0x4aa42cc6af0c35 0x1704312485b81f6) (w 0x1a6634d86988c4b 0x17c242ec21d0659 0x12bc2b945f18d5e 0x201c07d87a890bf))) (q (q (w 0x170c356859e90c3 0x219635786ac90c7 0x178a306c6af0c19 0xd340b1862f0c9e) (w 0x21a62de865c90cf 0x219434b486b893e 0xa82436c59f10cb 0x17042ec486f854e)) (q (w 0x21ce0bf81fc90e3 0x167a43ac2130659 0x170435c46b78d6e 0x17662ec88778b3e) (w 0xa9243cc0af0541 0x12bc428487b82f2 0x57c131801490a3 0x176c34f85fc90fb)))) (q (q (q (w 0xa32128c16304a2 0x9fc2b645fd8562 0x16842aa858e90ff 0x83c25d851a9103) (w 0x22161be841c9107 0x186a443c27304c9 0x112c3e548898c1a 0xbfc3d9488b8f76)) (q (w 0xc2c3cd488d8f96 0x1a8a446c88d062a 0xb2406b488f8b86 0x2246341863c81af) (w 0x125441282d90b0d 0x8d419b48938922 0x225e1eb8472912b 0x181231fc6510c7d))) (q (q (w 0x1a9c30e45bb8b76 0x1abc32146058d4a 0x22662df86148c3b 0x174c307c6a70c1d) (w 0x226644c864a9137 0x1d0e3e987430029 0x5244ec61d0d45 0x5244fc75f0fde)) (q (w 0x5239bc7b70e6e 0xc7a399c79f0e66 0x167a450c33703da 0x21dc30546b38d66) (w 0x116c22b835e90ef 0x17de2de85f69147 0x22960b981750635 0x43a453c2a70521))))) (q (q (q (q (w 0x42a087c1110016 0x52088c00f0026 0x10ca3a3c35f0e8e 0x1802454c345068e) (w 0x8fc17546018d5e 0xa442df86089157 0x12542cd46098bae 0x1cbc00a48ad8926)) (q (w 0x17042fc472f8f0a 0x114e229835e8bf3 0x175a457c6a70d49 0x8840bb45bf8b7e) (w 0x20a43af877d0baf 0x22c4112877c9163 0x22ce314834c9163 0x1d7e414875f02ed))) (q (q (w 0x16e60b185b90bc9 0x175a2f2c55b0b01 0x125429f45d7844a 0x22de1f98418916b) (w 0x22e60ad815f0549 0x22ee1a18347083d 0xbac45ec60f0c05 0x156c29f48bf8526)) (q (w 0x18ee447863a9183 0x1f22461c6a70c89 0x11aa462c5a50b42 0x131c451835f07a6) (w 0x231e2c085850aca 0x1f22464c55b0af9 0xa7a465c5a70b56 0x2b2466c15b02be)))) (q (q (q (w 0x496140840f024a 0x175c1008275053d 0x23c0924201919a 0x2336233876a8baf) (w 0x167c19588590d59 0x2166257849c8d5b 0x52467c4670ffd 0x52395c72b0ed2)) (q (w 0x5245cc8bb1172 0x2b239fc7cf0e7e 0x125429e427784ee 0xfb420c48d1891e) (w 0x23560ad819691a7 0x235e3d480e90e39 0x236624884950afd 0x140246dc5bd0d01))) (q (q (w 0x19aa46ec4930776 0x71c176466b8d5e 0x2386108832c91bf 0x1a1a345c69b0d15) (w 0x181419446af8d5e 0x18142c848e38b22 0x1a1e447868691cb 0x9ec18f488f8b22)) (q (w 0x23a634f85ac91cf 0x23ae0b180010bb6 0x1a220e4c1c10392 0xac43e148ed8d4e) (w 0x8fc14e48ef9072 0x16bc2d68000853b 0x16be457867c8b5b 0x17ca33ec54b0a65)))))) (q (q (q (q (q (w 0xac438048f18d4e 0x222417648f3855e 0x71c3bd48898652 0xac43b248f58f62) (w 0x5fc14848f78ec2 0x17062e0861691f3 0x127a30bc54b0b21 0x123c24048fb82fe)) (q (w 0x1834351448182c2 0x23fe2de860691fb 0x16f634085bd0c41 0x114a480c8bd0519) (w 0x23c43444453889e 0x23c608384368d13 0x1972481c6830cdd 0x92c175465d91fe))) (q (q (w 0x19b6353866c91ff 0x170417449058c06 0xd141a3843c920f 0x242e2a588009213) (w 0x1b5a42ec59d10b9 0x84c486c7770422 0x212c486490f83e6 0x24462738592921b)) (q (w 0x1ee2489c2b30f91 0xfc421e491588ce 0x2466273851c922f 0xd7a32dc69b0cb5) (w 0x111c235491b8892 0x247e2248432923b 0xd7a490c02b0839 0x11ac20e83b106fa)))) (q (q (q (w 0x249611f82a49247 0xd7a493c16b05c1 0x9fc2b54929880e 0x246a495c57d0b0a) (w 0x11e43e1491b888e 0x15242be492d8f82 0x1a8c28d858d095a 0xb72497c59d0cf6)) (q (w 0x6dc267493184e6 0x1612499c57d0b02 0x3040a849358366 0x240c26d4937820a) (w 0x24e60d488d489b7 0x24f6152893b8542 0x1b8e37786e30029 0x5c411e827b066d))) (q (q (w 0x1a8c2c9493f82da 0x23a431445c38b86 0x11fa314c34d0002 0x23aa474c50d0a16) (w 0x15b2120c2410492 0x11824a0c5990506 0x11ba4a1c30105fe 0x524a2c419080e)) (q (w 0xf5c1af416582ca 0x15f424a892a928f 0x252e23b853e9293 0x11ba4a6c25f0549) (w 0xa7a4a7c4730772 0x12b42bf4951854e 0x255612f82f892a7 0x5b415e8197053d))))) (q (q (q (q (w 0x255e0f68336832f 0x11fa4acc5c105d5 0xe41af447f891e 0xfc420c495b82de) (w 0x257e206853c92bb 0x16024b0c3ef086e 0x1b0a4b1c57d036e 0x1f24b2c76100ca)) (q (w 0x10da1e0c3b90782 0x42a4b3c43d0766 0x151a4b4c09d05e6 0x1a9c2e9496b84be) (w 0x53c1ea847092db 0x167c432857692df 0x1ac2432c54b0aef 0x167c21389719186))) (q (q (w 0xe341ca862892e7 0xe5644d82ec871b 0x10dc21980570745 0x25d62d283289137) (w 0x11ac237814507b9 0x13fa4bbc35906aa 0xb9429a44ff877e 0x170c32142e589ba)) (q (w 0x135a321c4270b87 0x25b4322497989ce 0x1ad635a859e92db 0xf4c4a3497b8d06) (w 0xe4c075842a928f 0x19bc341864892fb 0xe4c26e84270cdf 0x25fe074812a8d07)))) (q (q (q (w 0x260635d81310dbd 0x192c29786510d19 0x26160da803e9307 0x15024c3c25f0a7d) (w 0x21dc1474989847e 0x262e03386c090ef 0x4aa4c4c5491311 0xa9c147498d8bb2)) (q (w 0x26460ee8954931f 0x1a9c4c9c6b10b3d 0x265e2c789958d4a 0x16322ecc5d910b5) (w 0xb241514999932a 0x1f4360499b831a 0x1a9435386b0933b 0x18c6318834c8d4b))) (q (q (w 0x11aa4cfc0c30dc9 0x148c2be49a18796 0x167c35285929347 0x26960a584728d4b) (w 0x1da44d3c3710829 0x26ae1e583c89353 0xbbc4d6c5c10d71 0x18944ba49af8b3e)) (q (w 0x182e313860a9363 0x26ce20a80290831 0x26a24dac3db1315 0xa9c19b49a99366) (w 0x26e60db8336936f 0xa4a4ddc5091351 0x26cc4d349bd8c16 0x26fe1658584934f))))))) (q (q (q (q (q (q (w 0x1464340c97b0d01 0x270e1dd846a9383 0x271e1af89c5877e 0xa844e4c02711a9) (w 0x5b44e449cb853e 0x24ca4e4c29f0542 0xfac4e349cd8812 0x27364e6835e938f)) (q (w 0x1dc43b489c71375 0x15e64368578939f 0xd7a436c14b0dc9 0x12bc24c49d187d6) (w 0x27560d782a293a7 0xd324ebc2c3053d 0x12fc2be462d8c5a 0x276e204857c93b3))) (q (q (w 0x166a4eec2c70545 0x3ec17749df8ab6 0x1df445189de85df 0x27863b487710b46) (w 0x133a48fc39b123d 0x27962c289e3835a 0x1b024f3c5490b21 0xf544c549e9828a)) (q (w 0x10aa4f6c46b13d7 0x27a423a49ef81f6 0xd324f4c3cb07a2 0x11dc29e462f8c5e) (w 0x151c13c856c93e3 0x4ec19449f38a7a 0x67c25e49f58576 0x1daa0cfc499093e)))) (q (q (q (w 0x194432549f79316 0x1946084843c8c97 0xbac4d6c9ad0b3d 0x23dc15d899e93f3) (w 0x115c2cd48f78eca 0xf244bd863c933f 0x25ee1e5851e8c7b 0x25c62cf89710851)) (q (w 0x228c2cd49fb81e2 0x1914075842893fb 0x19162cf86b10d4e 0x1daa353c1790935) (w 0x27ac3b546b193da 0x28061d8846a93ff 0x10fc3224a038766 0x1912502c45d0e12))) (q (q (w 0x1174384843f07be 0x1dc43b483eb06be 0x26ec3b5876d08c6 0x1dc41f5835f0d62) (w 0x26ec1f889bb0ed2 0x27842d3877a8c8b 0x140c3bb86450d63 0xb1c2c04645939e)) (q (w 0x12061a48480939f 0x11fa049c09304ed 0x57c135427782c2 0x6560ad819484d7) (w 0x15aa23fc4950ad1 0x5842414569892a 0x9a60af82688907 0x7821fcc34707f1))))) (q (q (q (q (w 0x5740ef41e182ba 0x6660ad819883bf 0x99a1b8c34306e1 0x57c132426782be) (w 0x15ae24a887e84cb 0x13f22b6c4950ad9 0xd141d144fd8926 0x133624884cc8747)) (q (w 0x1402267c491099d 0x124426845018926 0x21fe0af888689a3 0x23a2443c3231219) (w 0x10344a048e982c2 0x73e0aa81ce921b 0xda242fc5a710bd 0xcf41cc43698676))) (q (q (w 0x12f624484bc8733 0x155a2acc48d0ab1 0x55c1294557891a 0x6160a9818484a7) (w 0x13d227bc48b09ed 0xcfc1f344f58916 0x7360aa81cc87cf 0xd9a0c3c153030d)) (q (w 0x56423d43678676 0x234e05e88d288f7 0x266a42dc46510b5 0x169c4414941817e) (w 0x9460ab82509107 0x25da0b4c169032d 0x5540e4419788b2 0xe3619e838c8393)))) (q (q (q (w 0x1ab2463c8d9118d 0x4d442d49778b4a 0x16d62da80009337 0x22dbc5b70001) (w 0x16cc00045b18b62 0x16ce2ed81628003 0x58a2edc5dd02c5 0x17840b145dd8bbe)) (q (w 0x58e2f181628bbf 0x167a1a6c62b0699 0x1a6c2e5459f8d72 0x173e31385ce8b97) (w 0x17aa2f0c69f0c65 0x1a842d845e38d3e 0x176e35085da8b63 0x19921a6c6a10699))) (q (q (w 0x1a5400045eb8d2a 0x177634a85dc8003 0x177a313c6950c59 0x193c31c45df8cf2) (w 0x16d632785b48c57 0x16da316c64f0c5d 0x56c00a45b78c32 0x5860b0801482b7)) (q (w 0x520aec15d0029 0x59c00a415f82be 0x186639c801482cf 0x52317c74b0029) (w 0x1d4c00a46338eae 0x193e38380148c73 0x52332c75b0029 0x1afc00a46798e9e)))))) (q (q (q (q (q (w 0x1e0038176802b 0x5da006c00d02ed 0x1cec0bb40118022 0x121c1a0847a82ef) (w 0x1a561a4827688f7 0x23a2241c48f0905 0x1254486469b891e 0x5861a481608d3f)) (q (w 0x5da30cc3390c31 0x1f6c31741778fae 0x18ce3f386328c5f 0x193a31cc7e30c71) (w 0x1fac332464f8e26 0x19e63ef86788ccb 0xc9a00ac6c90029 0xcbc10046a18b4a))) (q (q (w 0x1ae62d388508403 0x139427389fd0ef9 0x1dc43b484af0a32 0x15f235fc6450eea) (w 0xfac4d447078a42 0x1ce63b4877106be 0xbaa39dc60f05d5 0xa5c43f474b81e2)) (q (w 0x1da413b853c8e9f 0x119443147538c8a 0x8e01188d48eaf 0x1d6e006800702bd) (w 0xf2c1e986bf0eed 0x1f6e232876c8d7f 0x236c35f8a0508d5 0x1afe1ef84650d6a)))) (q (q (q (w 0x1ce2428c2bb0651 0x1d4c3b9876d0d7e 0x230c4c946bf8ef6 0x24361c9897291d3) (w 0xf4c235843f0ed6 0x1dc449983df08ca 0x1d4c32287750e72 0x27da35fc76d0d7e)) (q (w 0x16943b28753829e 0x1da44e389fd0efa 0x9dc29e894f0ee2 0x1ce435f86450ed2) (w 0x1afe1e9850e84ef 0x219a4b9c2bb0659 0x1a8a4d4c4b5096e 0x10fc2c847578eae))) (q (q (w 0x1404d893c938f 0x2816431861a93c3 0x228c3be8757138d 0x15243b687710ed2) (w 0x1d5c35f846a8eaf 0x1afe39c82770c8a 0x1d5e43186a30b21 0x27da503c6810a39)) (q (w 0x1df43b2845b12de 0x25be3bd85a10b52 0x253c4fbc14f1315 0x16d42ff4a098ed6) (w 0x169450487648bff 0x1afc4b7855b0efa 0x10ca13bc73904ee 0x9dc1f884491402))))) (q (q (q (q (w 0x1ac43bb42778e72 0x174a35fc3bb07a6 0x101c4af47398e76 0x14fc20485468e77) (w 0x1df42d0877a92bf 0x25f24b7c5610aba 0x1dda500c6b70c96 0x240c4bc8a098a0a)) (q (w 0x1df43b583930d6a 0x11943ba876d08ee 0x111c22b873b0eda 0x25e448186b49417) (w 0x18f2506c7750eee 0x1db41c9841506c2 0x11ac1e5876b1136 0x1dc41af82771416))) (q (q (w 0x18f632287750ed2 0x267c27ec1f109f9 0xd7c1f5863c933f 0x1db231ec7690ee2) (w 0x1dac23183eb1136 0x1914505863d0ed2 0x1da43b8835f04ee 0x282e425832a8c7b)) (q (w 0x25f2507c55d13b1 0xf7c4f84a118886 0x139c2e1897c93e3 0x282422e8709087e) (w 0x1dd431e827713da 0x1c222e1c76b0c8a 0x51423849e993d2 0x285622e83d51427)))) (q (q (q (w 0xcb250bc5af0b1d 0x1c3954a19940a 0x150250dc00d0022 0x27fc31e4a1d87be) (w 0x18f422d846b13ff 0x252a2e1c5c30efa 0x139c352494b847e 0x21be11f886e8d4b)) (q (w 0x11aa503c4e7140d 0x18f42e1876d0892 0x69c14f45c393fe 0x27fe1d884328c7b) (w 0x1dea2e1c8cd0b85 0x168c2d08777141e 0x1df4282899e943f 0x1da41af896f143e))) (q (q (w 0x170c13b86450ee2 0xefc3588a088c8b 0x11ac2e1864504ee 0x9de2e186450d7e) (w 0xd7c2e1c407134d 0xe32322c7690ee2 0xd841e446b187ca 0x25be44e84288d7f)) (q (w 0xf22504c8f70651 0x139c1c9858d0c76 0x18ec28487748c77 0x18ee20a876b06c2) (w 0x101c1e5877d087e 0x1dec2a584470eda 0x115c3be82770ef2 0x19143b4877106be)))))))) (q (q (q (q (q (q (q (w 0xf443b54a1f8eee 0x18ee0a7863b0d82 0x1aac3128a090831 0x4b431d87650b22) (w 0x10fc3be854b08e6 0x1ddc13b87790ef6 0x111c3b68407143e 0x1da43b8835f08ae)) (q (w 0x19143ed85050c8a 0x1da43b8835f088e 0xd7c20689328c77 0x191631d87690ee2) (w 0x190e27383930c85 0x28262be84a50829 0xd7c20684070c8a 0x191631d87690ee2))) (q (q (w 0x170a502ca0512e9 0xd7c206864513b2 0x18ee31d87690ee2 0x1dc416882d71435) (w 0x26de10389b68c8b 0x1d924b7c96f0b21 0x14b421449d993ee 0xca250fc5910e96)) (q (w 0x186c1944a2190aa 0x1b94511c8630576 0xf740a7814b0eca 0x18ec237812d08d6) (w 0x1afc20a4a258ef6 0x28a60a2884a944f 0x1072515c63b08dd 0x8fc43c4a2d815e)))) (q (q (q (w 0x28be2a4852e90f3 0x1daa333c62d0ccd 0x28ce2358a31936a 0x28ca51ac505134d) (w 0x269a512ca250c76 0x25c3954a3387d2 0x10dc02b84191366 0x265a51bc3e90866)) (q (w 0x28dc3ed499789ce 0x1da43b8835f144a 0x5144c547db8c76 0x13cc2788866944b) (w 0xcdc0f6823c89e3 0x15f420489a6847b 0x11ac1ee85050a42 0x28e63b4877106be))) (q (q (w 0x140c28489cd134d 0x27363ed87690ee2 0x160451dc2a712e9 0x192c5088708947b) (w 0x18ec51c86b7028a 0x28ae3b58a2b0fb6 0x15942cd89a309f9 0x18ec2358a2b0efa)) (q (w 0x1da43b8835f0fb6 0x1f6e3b689cd0eea 0x15944e6c4fd0b35 0x18ec51b87da9457) (w 0x18ee3b4877106be 0x10623edc5650b35 0x15242c04a3787be 0x110c0788a1e9473))))) (q (q (q (q (w 0xcb42de851e943f 0x29061638584947f 0x10a231dc8cd0c75 0x2782521c0eb0886) (w 0x230c4be49e18142 0x291628189930eea 0x1d9442589730dc9 0x25ce09681470282)) (q (w 0x25ca523c28308fd 0x260c2134973828a 0x107e1b0841e9307 0x286a523ca470b35) (w 0x741b44a1b8ee2 0x2926194876486d3 0x1632525c5b90ced 0xf7c20a4a4d89ce))) (q (q (w 0xfe2528c361149f 0x294e20e84150136 0xf2227ac67509e9 0xfac29e436986d2) (w 0x30c20e4a558ac2 0x158e2b1853e94af 0xcda52cc3b50745 0x1241cc4a5b8472)) (q (w 0xd8420e43998792 0xebc1d384d694bb 0x17ae2f5867494bf 0x2932530c36b0829) (w 0x40c48b4a4d8a96 0x4241d0843a94c7 0x299e04980dc94cb 0x27262b6856b1391)))) (q (q (q (w 0x1072534c2830ad9 0x9d4134436f86de 0xd7a536c2f914d7 0x8fc1474a6f86da) (w 0x29ce30d832c94e3 0x10dc2a080e31155 0x86c15c86a09157 0x2896512846094eb)) (q (w 0x262a505ca0b0ec9 0x29e62358a7787b2 0x282a4fac9f50e11 0x1b043848765027a) (w 0x282c4fa886c9417 0x139c3ba486d8eca 0x212c3b9851d0a12 0x9dc1e583d90d72))) (q (q (w 0xae410d832693eb 0x16442aa855309e2 0x25cc4364a0b8b26 0x37c2eb80e090db) (w 0xf5c1e9863a8baf 0x21b4237497388d6 0x167c31289730eee 0x10fc3ab486d8ef6)) (q (w 0x1df43bc854b10da 0xdf452949738ef6 0xdac5294a7b86aa 0x29ec2394a7d86aa) (w 0x11cc34089f494ff 0x1df43bd88970eee 0x2812340c97304ee 0x1dec1f8841911ee)))))) (q (q (q (q (q (w 0x4b44b987650efa 0x2bc51b48f78d02 0xd4c47b8a2493eb 0x1a044b9827706aa) (w 0xf7c299468190da 0x1a044fb846e90db 0x152c4c988af138e 0x23de3be87790ef6)) (q (w 0x10a407d89430ec5 0x1db421f89931186 0x10541ef83f11287 0x1a04237847306fa) (w 0x23dc13b835506a6 0x291a340c68113ee 0x29fa1ddc3bb06b2 0x1da423788a30896))) (q (q (w 0x291a47bc6810ee2 0xd6434089739386 0xe324e1ca790c76 0x4ac1f083e50166) (w 0x1b9407584290856 0x4b4394876f0296 0x16fc32580b39316 0xdcc384876d0d6e)) (q (w 0x10fc451845f0896 0x1dc43b488f71386 0x29121c6c7790d02 0x1db422f8709087e) (w 0x1ca6340846f0896 0x1dcc35c8a4f1285 0xdf450087750a12 0x1dec23983cb07b2)))) (q (q (q (w 0x1c2421f835506a6 0x11bc225876d08be 0x236c340838d04ee 0x1ae639487770d6a) (w 0x2b2394c25f053d 0x23e06f80e1011e 0xe361c68a7904ed 0x3ac4c689f50851)) (q (w 0x10fc09689931186 0x112c3b6845f0e12 0xe3634086b9071a 0xca2340c5b90d25) (w 0x17b40e746b98c4a 0xdb420e45ed8bba 0xa8c139826a91ef 0x31c1b74943854a))) (q (q (w 0x270e16c83369317 0x24aa4e3c40d1255 0x24aa4fac355098e 0x10bc5134a058982) (w 0xb642c24a258716 0x6a414c8194944f 0x65620e84ab004e 0x29162b382c10afd)) (q (w 0x12b426385190eed 0x19c030899c949f 0x138c10381d503ba 0x293c3bb84e50a3e) (w 0x12b426383870706 0x1424240499d871a 0xd541c1892a94ff 0x2a044f5863a9503))))) (q (q (q (q (w 0x27ae1c6846b0ee2 0x1d944bb85170b25 0x1a8c1e886c1029e 0x1d8a28bc12d10c6) (w 0x2894057899d12fe 0x1ddc0968517083a 0x24ac4fa847306fe 0x1c2421f877d1502)) (q (w 0x218c33d8481089a 0x281435b863f0b7e 0x27ac22384490c76 0x26763b8838d0eda) (w 0x178e2d985e30399 0x1ddc28b84e7149d 0x2a0449589f508e6 0x19ec21f877d0eea))) (q (q (w 0x111c224863b10c6 0x1dc41c6876d13d6 0x112c4f64517933a 0x18ea4cec76d0a2e) (w 0x112c235899d14ee 0x14ba28bc76d0a2e 0x16024cec6b30d16 0xa0c2b449eb8582)) (q (w 0x289626189be940b 0x293e1aa83590c75 0x24cc267816d0ad1 0xdfc281850914ef) (w 0x10943b8892b14a6 0x2a0e527838d0a2e 0xdfc31d88a313d9 0x294c54187710ed2)))) (q (q (q (w 0x27b65278517084a 0x253c09683311491 0x1c2231dc2a70c76 0x11cc21f845f0166) (w 0x18ec1b98a7b08d6 0x1adc30d85bf0c96 0x1de428b842510c6 0x2a0c4f6838d0b0a)) (q (w 0x18ee1e586be8167 0x1afe21f844313d1 0x1afc486852b0b19 0x283433d86a30a32) (w 0x145c1c9877910c6 0x2cc3ba877709ce 0x1dc449584ad097e 0x14ae3be8a4f071a))) (q (q (w 0x252235fc36114a5 0x196c35f8499095a 0x14ac3b984790d66 0x2cc3ba8779084a) (w 0x14ae527838d0a2e 0x18fc235863b14a5 0x1dd41c984250d6e 0x228c52785170166)) (q (w 0x13043b487710a56 0x26ac235463b871a 0x29f40ca88a306c2 0x10943b886b70c7e) (w 0x1dd41c987690906 0x161429585170166 0x13da31dc38d0c76 0x144c0f3819f0bd6))))))) (q (q (q (q (q (q (w 0x135c26e837b075a 0x196c33683c90932 0x1adc35989930c7e 0x18ec3b984790d7e) (w 0xe4c527852b0b12 0x15bc3b780b30eea 0x1de428b8425071a 0xdee1f086b08167)) (q (w 0xf864dd837f0829 0x151a28bc55f13d5 0x2d409543f787ee 0xefc1da84328a57) (w 0x18ee1dc835e8bd7 0x11cc23081471451 0x218c33d851f08d6 0x12b41a98a4f084a))) (q (q (w 0x1ac605982770706 0x11ac239814508c1 0x109435883d10d82 0x9dc1c18353149e) (w 0x21243b646b18166 0x2cc13b837f0d62 0x1afe12f89ca8d63 0x15f4360c5490ead)) (q (w 0x1df41c686b10eaf 0x139419a85268d63 0x1a8c4ba858d0eca 0x225c09688630c36) (w 0x15f42c28549054e 0x1ac43bb8947098e 0x9dc52787710ed2 0x1ac63be838d0166)))) (q (q (q (w 0x9dc358843f14f1 0x1ae432646b18166 0xb1c3b280eb0852 0x117c384812d054e) (w 0x11cc235844b0eda 0x156c2c0857d0706 0xe3405982770d62 0x1d8c27082f88d73)) (q (w 0x10a429f80e301e2 0x1adc43b864b047e 0xf7c05786b90ec2 0xa9c1bf83e1083a) (w 0x1db422f87090b02 0x15f41c1846b0896 0xe3405982770ab6 0x1304263850f0d62))) (q (q (w 0x9dc358855b0afa 0x11ac21f838d0166 0x1ac42ad857d0706 0x2ce1c680b304ee) (w 0xe361aa85651265 0x15f21f0ca2b06bd 0x1f6c1af46b18706 0x15242c3445388a6)) (q (w 0xd361a686348d73 0x1d8610b821b0b71 0x5f625b817d0935 0x155a3b7ca370851) (w 0x31420c46818d02 0xa5c2a149ab87ea 0x27a613a82649377 0x24a24f5c26305f1))))) (q (q (q (q (w 0x72c26e43b38766 0x226644c82ec8397 0x15f2494c23f053d 0x2cc3b549ed8b2a) (w 0x28362b385808167 0x191450d85670afd 0x11ca322c22f046a 0x16ac4ec49f793ee)) (q (w 0x11bc515c0b31453 0x19c631f86709493 0x2cc2d289f70ec9 0x1dac515847293ef) (w 0x106406981509457 0x260c50d83df0462 0x149c23c8645035e 0x156c2b385950ef2))) (q (q (w 0x1dd42be83930a92 0x140c46384c70ee6 0x11cc51587770a0a 0x1da43b888a3087e) (w 0x27dc3be846b08be 0x2762322c76d0ed6 0x11cc322877b0b52 0x1dda322c0b30ed6)) (q (w 0x260e2d18775936a 0x170417649b58166 0x9dc2ad86b093ef 0x28c452487769457) (w 0x228a524c6450ed6 0x1da45158a4914f6 0x19144da877d0ee2 0x169c3ba49b58ed6)))) (q (q (q (w 0x1dac32289b50ef6 0x92c4ac46458166 0x1df42d289d88eeb 0x2cc23584730896) (w 0x16b24dac76b0c8a 0x260c3be49d9849e 0x260e4da876b0166 0x1dda515c2d70b09)) (q (w 0x112c237876b1452 0x28a605986451306 0xf5c2b289a308a5 0x260c514894707a6) (w 0x26d432287710ed2 0x169c518877687a7 0x2cc1e9877b136a 0x16042068a048167))) (q (q (w 0x114e141857e87a7 0x19162aa855309e1 0x10a202fc3b700bd 0x26c0ad476981e2) (w 0xaec3cb4983804e 0x28a60ed82f8936b 0x13c625c84bb09e1 0x1e1a2dec5bd1231)) (q (w 0x3dc2db4a3180e6 0xadc1944a4981e6 0xca41388590949f 0x82410685b294f3) (w 0x3d407c85b49507 0x117422c835e950b 0xad615a8328950f 0x2a26104820d02c5)))))) (q (q (q (q (q (w 0x1b0a545c27505f1 0x343974a8d80ce 0x2a3e003878d0022 0x942548c0670f0d) (w 0x1e345474a93811a 0x8cc16a8336951f 0xc441868a8e952b 0x1cbc43e83f6952f)) (q (w 0x157c29f4a998f0a 0x1a43c34a9b84b6 0x27c64f88978953b 0x2a7e17e82fb151d) (w 0x2a8616782d5151d 0x2a8e46f88fd1221 0x24aa4e3c9c70af9 0x260c20e4a7794ee))) (q (q (w 0x197424f4983882a 0x9d4190465d8522 0xbe2553c1ed154b 0x2640af4aa98536) (w 0x10e4203863a9557 0x9e4132463b887a 0x812556c5470a7a 0xfc42a34aaf840e)) (q (w 0x14f413c85469563 0x9942a34ab387e2 0x29b255ac3f11566 0x16f41954ab783b2) (w 0xe8c21a45bd843a 0x2aee09e832a9573 0xd7a480c90105d5 0x9ac1504abd86d6)))) (q (q (q (w 0x250c46a816d0352 0x6040bd88ea957f 0x2b0623c852e8303 0x146a561c2150d89) (w 0x16042568549142e 0x23644124a178b0a 0xcec1a68366958b 0x2b1e4768532869b)) (q (w 0xa32564c5f903f9 0x121c4754acb8496 0xdfc20e4acd8682 0x7d60fa82e8959f) (w 0x258c13d833105b9 0x166450242dd8b02 0x10e41df84e295a3 0x7c42804ad38736))) (q (q (w 0x2b5e567858495ab 0x7f417481791251 0x2492494c5f90b82 0x139c2c7492582f2) (w 0x2b6e23c853095b3 0x1d6a56ec55b130d 0x21fc13984910612 0x2842c089630afa)) (q (w 0x156c29f853d068e 0x2b7e03386d684e7 0x19c3624ae18ff6 0x1b5a572c7a115c7) (w 0x2ba63fd8ae780d2 0x1cc575c0650d95 0x2bbe46680b295db 0x10e2578c3d10a3d))))) (q (q (q (q (w 0x2bd61cd8af38892 0x2bba57bc3f10a79 0x2bee2858af980e6 0x3a438a4afd8fea) (w 0x3a43904aff8f42 0x16ac4204b018f5a 0x2c165768aee9607 0x167a583c2130f71)) (q (w 0x1cc3dc4907920e 0x7342da85ee9613 0x1b6411487c6839b 0x3400386329617) (w 0x8840034b0d9042 0x8843ad4b0f844a 0x1c3994b11844a 0x662589c7a7001a))) (q (q (w 0x2c4a0ccc2050a1a 0x101c1fc4b138022 0x4439b4b158862 0x2c5e3df8007001a) (w 0x2c6629f895f0ad5 0x166a58dc3f3082d 0x6a41024b1d83e2 0x1a6c29f4b1f835e)) (q (w 0x11ac46484609643 0x2c9603487a09647 0x1062593c3930791 0x2c7c0cc4b2987ea) (w 0x10f44b383a29657 0x2cbe0c882a4965b 0x2cc616882d7000d 0x2cce36680690fe1)))) (q (q (q (w 0x1b6259ac90b0ff9 0x1a5259bc6dd0a96 0x118259cc5030a0a 0x11ca59dc46f129e) (w 0x11e43c7497b92f6 0x2041de8060967b 0x152450e43bd80f2 0xd4c1aa8460943b)) (q (w 0xcda5a0c46f167f 0x10fc2374b4385ae 0x10644d980c8968b 0x2d261788b1e968f) (w 0x62e113818b0409 0x89e1ea83d906bd 0x16042b4835513c9 0x4b41e5847293cb))) (q (q (w 0x2d36257851a9697 0x13425a7c0570215 0x228a268c5270a0a 0x251c2354b51898e) (w 0x2d562b2894696a7 0x10da5abc3930855 0x141b84b59820a 0x27025adc3f914a6)) (q (w 0x13624e0c5a309ce 0x2c641504b5d838e 0x2d86260835e96bf 0x1ad25b1c2c7053d) (w 0xcda435c47910d6 0x2d9e1128b658586 0x2da61aa835907b9 0xa7a5b5c3931075))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1af4b6d84f2 0x24742188449082a 0x27c20c491d88d6 0x2dc6343858e96df) (w 0x2dce20a837f134d 0x9aa5bac6590935 0x2dde151829f0132 0xfa5bcc1bd0409)) (q (w 0xf6c5764b7b870a 0x14ae097852a96fb 0x2dfe20a837f0b09 0x2e0611a822f151d) (w 0x11ba5c1c05300c1 0x2a443614b85889a 0x120e1a484829523 0x2b4234dc3490d35))) (q (q (w 0x27c58a4ad1881a 0x17e029805e962b 0x278a27fc49309fd 0xb1455049e38922) (w 0x2a560a48a949543 0xcaa1d9c3470765 0x11944f74b878b4a 0x24662d1891893df)) (q (w 0x185a3adc0110eb5 0x168c48846178b42 0x2cbe0638b2e9223 0x290a4bec46312f9) (w 0x118c5084a4388ca 0x27d61ab89f49423 0x2b32527c5a1149d 0x22a444d4acd82b2)))) (q (q (q (w 0x27ce46889f29713 0x2a8a1c6c35d0719 0x16ac2de4aa38b46 0x18ee484863a8b7b) (w 0x21920e6c1550399 0x118c34148658b42 0x238e2d288e28d07 0x29e2278c48909e1)) (q (w 0x122c3224a798b4a 0x54e0a981808c8b 0x248a0c0c4891351 0x168c50b49239176) (w 0x1d6e0bb875a9353 0x2ada50bc5a71499 0x118c4864a4d8016 0x2ade2d28906921b))) (q (q (w 0x600085c700e9 0x14fa03ac7a71625 0x1d8a2b6c95f0ada 0x6444a145c780e6) (w 0xc002810a8ec7 0x81c356879a8217 0xe0403d807d029e 0x89c236407b86fa)) (q (w 0x171c28683709627 0x13e233804f00f6 0x1ccc03dc09716dd 0x13e09687a1009e) (w 0x1694235844b0f65 0x1e6c0a2810f009e 0x114a027c37d029e 0x11e424d445385a2))))) (q (q (q (q (w 0x9ac00288d48b8f 0x2dbe1b8841c8e67 0x211a5c5c09f0a8d 0x11aa5c6c833095e) (w 0xd541ac840707ba 0x6162f38184971f 0x210a2f3c4a90a7d 0x20e25c8c82f095e)) (q (w 0x18ba5c9c82b095e 0x884587800d0022 0x443324b0f844a 0x2e564128007001a) (w 0x13725cbc3930859 0x22742c84b998726 0xe1c0204b9b9486 0x2e7e06182a0973b))) (q (q (w 0x13725d0c25f1631 0x63c34a466f8cde 0x14042714ba38ada 0x1ca2280c3a115ea) (w 0x20a235fc6bf034e 0x2e9641288210a96 0x199444f854b1619 0x2e94003800d0022)) (q (w 0x340088160913f 0x1d6a5d3c48f000e 0x440ad4ba984aa 0x2eb60bb800d1757) (w 0x20f25d7c4090ad1 0x203a5d8c8410a96 0x29da5d9c7250886 0x12bc2ba4bb5881a)))) (q (q (q (w 0x2ee61f889b2976f 0x19425ddc54915ed 0x16bc48c46518742 0x2ea248cc9110b5f) (w 0x138a5dec2f9060e 0x25c17c4a7f94fe 0x1ca401382a0977f 0x2ea41504bc184be)) (q (w 0x16125e1c027031a 0x6cc1024bc58706 0x97c12a8568978f 0x2f262ed81848ad3) (w 0x185a5e5c0c50541 0x16425e6c5a1132a 0x1a8c50ec429143a 0x2f3e35b88630c96))) (q (q (w 0x175a5e8c4c91481 0x53419b846f0362 0x2f4e0a683368363 0x92c1474bd585aa) (w 0x2dc65b8853097af 0x2f6616082cb174d 0x245a5edc283130d 0x1bc25eec05500b2)) (q (w 0x443714bdf88ce 0x1bdc00386f7001a 0x34003867897c3 0x5725f1c8190022) (w 0x15b25f2c011000e 0x2f9e16382c3174e 0x4400680070e7d 0x5fc3c34be98fea)))))) (q (q (q (q (q (w 0x3a438b4beb8fee 0x2fbe57680b297db 0x1a26298868903f9 0x240c24f83c709b9) (w 0x71c174861310d2 0x2f8c5f4847902fe 0x14142818a1b0c5e 0xc0403a824b0a0e)) (q (w 0x2e9c3ad88c1161a 0x2b14008800d000e 0xf1e18783130ade 0x56c1e3829f151d) (w 0x343ad8011000e 0xc4c0bb856f158a 0x156c2bf43c7861e 0x2fc62838bee9437))) (q (q (w 0x201a592cb250d89 0x1a43624bf388f2 0x2fb607d8bec97eb 0xf1e1e384c90b09) (w 0x149c2be849516a9 0x15ec26389fc96ab 0xcbc0bb8b550922 0xf1c16b82d10626)) (q (w 0x15942ca8b5293fb 0x13ec0bb84930afa 0xf1c16882d713fa 0x228c19884748b2b) (w 0x5dc2ca84c70a46 0xb444fe849309f6 0xa321e3c3c705ae 0x11e40bf8b5d120a)))) (q (q (q (w 0xffc33344fb8496 0xde40d184bd0752 0x127c26e85350a62 0x71c27d81fd0936) (w 0x240c43485f708f2 0xa3430188ed0c0e 0x1ff227dc17f0496 0x1c32291c6d900d2)) (q (w 0x3400a459581d6 0x44003862e8c07 0x241640a8667801a 0x1b524fec0111619) (w 0x2b242cf4b0d80ca 0x1e5c0bf88309593 0x2fde03286da96ab 0x21225fcc37f1091))) (q (q (w 0x128c5b94bfb86fa 0x2fe41af873b1092 0xfc421b89671212 0x2ffe2d186b497fb) (w 0x252a600c0e90a55 0x15d42fe849b0a92 0x252e34c85bb0cb6 0xca2601c2130655)) (q (w 0x322602c2af026e 0x2c00182d30582 0x302607489f8980f 0x302e24a84910af9) (w 0x212e487884b0f89 0x243e3508b03064d 0x30362d585a9107d 0x2862607c4e716b9))))) (q (q (q (q (w 0xd444f94a198562 0x2e6a608c349068e 0x2fa25cdc4430b4a 0x1502609c2d305b6) (w 0x26420c4c1584be 0x1a6c27081de982f 0x249e0b8892683bf 0x30662d183d1140d)) (q (w 0x1a4a44cc8990855 0x306e13885570ec2 0x61e0fe801b030d 0x126a60ec38b13dd) (w 0x240c26c4c1f82fe 0x308e07b85ac9843 0x167a27ac5dd09e9 0x60424d45dd93ee))) (q (q (w 0x11bc22c822693ef 0x8745784c2588e6 0x164c26a842a95e3 0xf7c2a4896e89ab) (w 0x22bc4618a1c92df 0x309e0bc8204943b 0x1602614c8db17fd 0x16b2615c55f05a2)) (q (w 0xffc2ac4c2d8172 0x21b62a4886c985f 0x2eda618c24b13f1 0x84c4bb4c338b4e) (w 0x127c1bc84bc986b 0x3cc61144bd8936 0x30b605b8c2c9847 0x263a483c1c7120d)))) (q (q (q (w 0x83c322498f815e 0x229e05788a6986f 0x30be2988c2f0a69 0x30e6037806b0b69) (w 0x284a61dc0a104c9 0x112c2374a1387b6 0x30fe451846e987b 0x272a620c2d90b01)) (q (w 0x9e44f24c4384b2 0x21e417549e58b02 0x1744306885b10f3 0x183607d832b0c36) (w 0x13da2b1c2590ac5 0x84c3564a4b9496 0xea433b84f6988b 0x19de5ae84dd0b72))) (q (q (w 0xa7a623c6690979 0x2f32624c27504f6 0x9bc5494c4b968a 0x313661c8a889527) (w 0xa8a627c18916ed 0xf644514c51815e 0x31560a5846e98a7 0x272a62bc94708e5)) (q (w 0x316616384bf0456 0x316e391854b0e4d 0x94a62ec2b10e15 0x19c3dc42538bfe) (w 0xbe40f583208bff 0x3186039880098bf 0x1c52631c0730ffd 0x23a45214c6580e6))))))) (q (q (q (q (q (q (w 0x55c044825298cf 0x31a603987f884a7 0x16ca635c0730165 0x132c2c24c6d8552) (w 0x17fc3634c6f86be 0x31c603286dc8bff 0x31ce35e80670e29 0x1ff463ac0670db1)) (q (w 0x31e603987fc98ef 0x2386431861b11c1 0x1b9a63dc0730ff5 0x1baa4dac8f3136a) (w 0x2f92479c8f31226 0x1602489c177001a 0x4325f2c56705a6 0x27f263ec011001a))) (q (q (w 0x1cc5f449fd9042 0x1b6c15886c298ff 0x16426f8a589903 0x29660ad829e89bf) (w 0x2c22641c007001a 0x10440564c858426 0x3ac40540918122 0xdc420d44118e42)) (q (w 0x244c63e82f8990f 0x1f4448687dc9913 0x1cc3d04c8b867e 0x1cc57f898c991b) (w 0x324664680b2991f 0x1c52649c23f13f1 0x177264ac7f101e2 0x325e07d897703ee)))) (q (q (q (w 0x43225fc4bf0b09 0x3264cc003000a 0x1d6c6444c9b860a 0x424083873e9913) (w 0x1c0088602993b 0x327e13c875a8c07 0x44e00180050225 0x1602650c0fb0efd)) (q (w 0x1d6c6414ca38aca 0x29660af8a589907 0x2ea47ac8f51071 0x9645cf40bb8b92) (w 0x84c50c42bf857e 0x13c428f45c98b52 0x325e2d28c9689e3 0xb7a622c5ab1889))) (q (q (w 0x5e456442df835e 0x10ac1bd8428994b 0x10ae20780d886f7 0x1fea653c0470b69) (w 0x1b72654c7f909ce 0x31743924cab80d2 0x1e1c15887fe98bb 0x2a3c1588b94995b)) (q (w 0x1c008864e995f 0x4431c4cb1801a 0x219a659c00d000e 0x32d63a8881b0fc2) (w 0x49a011c1ab0045 0x2b2a0d5c31d03de 0x1c3a0fac24b03ea 0x2c243b2488d911a))))) (q (q (q (q (w 0x31be1c68c6e8ecb 0x10ee1c5843f0875 0x27ba177c1c705dd 0x25e2337c1c70cde) (w 0x8cc57646718ce2 0x32de0bf85c693df 0x1fda65cc23915d9 0xa9c5eb4cbb80e6)) (q (w 0x32fe03987f0997b 0x3306189830f174d 0x237a661c2830a7d 0x1ec43928cc581d2) (w 0x5dc0088c82998f 0x30c5338b9e9907 0x2b0e56187ac94cf 0x2004664c0670db9))) (q (q (w 0x1b1407486bc9997 0x333e352871e999b 0x1d0a668c2bd1729 0x1d0e008800d000e) (w 0x1d0a659c81d1965 0xb045064743900a 0x180e368860299a7 0x335611682391965)) (q (w 0x45a66bc0730fe9 0x6cc52040cf819e 0x336e075871499b3 0x200244ac2c31129) (w 0x31245bb4cdd9952 0x2004654859299bf 0x338e562875a99c3 0x2bfa672c75b1181)))) (q (q (q (w 0x2e22673c12b00e6 0x15ae2b58359081a 0x33a6646885b197d 0x33ae0eb81f109c5) (w 0x33b63d980fb1021 0x19436680fb0d89 0x2e8c4eb4cef8256 0xaf45f349d782da)) (q (w 0x2f9e66388389747 0x331e42088651079 0x33c63d981c71075 0x27844a1802b157d) (w 0x20fa4f0c419083a 0x1c5d54cc7998e 0x15e25d5c00d02ee 0x9e41354cf3895e))) (q (q (w 0x2d8a67ac9cb139e 0x329267bc01102b6 0x1d45f18207038e 0x13c6278851c994b) (w 0x24a28ec9ad17cd 0x2e7c20c80db0816 0x9d44e549ad8186 0x33e601588d497cf)) (q (w 0x255c1198c43063d 0x1ccc5bb4c43866e 0x139c5a647339396 0x1b7467dc6d50dae) (w 0x20d45d88ada99fb 0x152c56c4cff907a 0x20b4419882f1056 0x1ffc03386da9a03)))))) (q (q (q (q (q (w 0x25fc42d87169a07 0x341e27389989a0b 0x1ca417d84a90ad9 0x1c6c6584d0984be) (w 0x342e56d88149963 0x202a034c0690fed 0xe140204d0d9222 0x2e72687c07900fe)) (q (w 0xa1404841b98372 0xa160f9884a8123 0x3352425c49117f9 0x20545874b9d8466) (w 0x2c9e2318b26961f 0x6c2578c5ab15e1 0x16ac43a41b185aa 0x2ff62648c5890eb))) (q (q (w 0x2a025a6c5a71699 0x5542f14a8186ae 0x13d624584f48bc7 0x292a09fc13f1849) (w 0x55c1204a4b8916 0x279646c89e48483 0x13c248ec4911239 0x16ac50544f18b42)) (q (w 0x2d5e2318b569417 0x28622b0c561133d 0x168c503499f8b52 0xdee231837a940f) (w 0x2f8c4fe889f1a15 0x20b2231c23f0eb6 0x2d9250cc83f19fe 0x53c5764b658466)))) (q (q (q (w 0x3356225846a98b3 0x10dc2198261169d 0x10fc4d04b4f8a8e 0x342e1a3853c99ff) (w 0x1c9a2d7c5af142d 0x110c3864d1181e2 0x21945c64d138f46 0x4d435e4d158af2)) (q (w 0x346609787209a2f 0x346e17e82fb1729 0x2e5268ec12f12fd 0x89c2394d1f861a) (w 0x348e62a84471a43 0x26064c0812f1a2d 0x338c003800d19ed 0x15bc17d8cd902ee))) (q (q (w 0x33660f682c711b2 0x9d41418bfd0afd 0x139c5a64bfd858e 0x1afe68486be99ef) (w 0x96414185e71891 0x22424382509a13 0x71c1768c0f1102 0x18b2440c4e7120e)) (q (w 0x18b62c98163088a 0x812607c1f30a1d 0x2ca68bc29f05e2 0x19c3fb4d258a1a) (w 0x34545c84d278da6 0x185c3814d158af2 0x142c0594d298dfe 0x331e68a8cc69a57))))) (q (q (q (q (w 0x244268ac5070165 0x347a67fc9c119fe 0x347e19b82250442 0x272a68ccd190df9) (w 0x97c5d0850713ae 0x33f2696c5030d2a 0x19ec5fb885300ca 0xa7a67ec14f10c6)) (q (w 0x2e7457446a78d4e 0x207468388189a5f 0xd0c1af8ba51052 0x11642268a7b14a6) (w 0x253c239846f087e 0x2cdc56c86d4974b 0x53c57482150dba 0x2cde43186a319fa))) (q (q (w 0x20fc0a782150db5 0x214a59bccfd166e 0x53c5fb4cfd895e 0x2f8c44f89969a63) (w 0xbec5b28c7e932f 0x34ce62c895715da 0x1d7a69ac22d18fd 0xbf468d89fd1896)) (q (w 0x34cc15e82c318b2 0xbec2b64d338166 0x34e612f86951a6f 0x110c2578a1d16e9) (w 0x1ddc3bd877d0ee6 0x42462c87090eda 0x2644080847701c6 0x56c0bc83370ada)))) (q (q (q (w 0x1ca435f8bcb02d2 0x34e417e8ba31782 0x5a6699825f1822 0x2dc235fc0670da9) (w 0x32ca384c54b08f2 0x81c5878be319ee 0x19ec17d8773844a 0x8123bec2fd10c6)) (q (w 0x227c56c4b7583b2 0x345c0c48be31966 0x218c351877d05f6 0x2dd40af477d85fa) (w 0x97412a8b11018e 0x126c0bc829f0546 0x20ec4198b8d08f2 0x211441487ef1082))) (q (q (w 0x10e256cc6b30cb6 0x10fc5d9829f05e6 0xbfc68d89110312 0x20e423c89790716) (w 0x1df4421883f1062 0x218c351816915b2 0x1dca3bec9930cda 0x12bc48247738442)) (q (w 0x2b66659889f0aea 0x2b62516c3611459 0xa9c431869705fa 0x346c3be82c3057a) (w 0x34da3bec77d0586 0x142c34a877d04be 0x2cdc059416982d2 0x248446a477d866e)))))))) (q (q (q (q (q (q (q (w 0x2ddc0d38732966f 0x2dd40b68be696eb 0x30a43b9477d8efa 0x8940f988b11966) (w 0x11e441d47738442 0x1dcc0ba82009163 0x1ffa100c1690efa 0x20fc41c86db1832)) (q (w 0x81c1148201108e 0x1272100c1690efa 0x5e414d80a1083e 0x107e13a8b7704d6) (w 0x2f8c4bf83110e3d 0x154c1a64ba38f56 0x163c1d583c506ea 0x7427389111382))) (q (q (w 0x25fc186871e869b 0x121c1a687ab1746 0x5e40c4849b093a 0x107c150829f015e) (w 0x1a8c2cf8871095e 0xd36359865b10c6 0xa7c1fe817913ed 0x11e411f8245133a)) (q (w 0x2f342c784ed09de 0x2ec441a8a190f5a 0xd3441e87510fc2 0x1a8c476865b1a02) (w 0xd3643189930d66 0x1acc32d841f0d4d 0x20ec4198b8d08f2 0x219a1d5c8451082)))) (q (q (q (w 0x5e424d84b30962 0x153c52f81c319be 0x163c2c984d90aa2 0x11e435188691206) (w 0x20e44318bff09ce 0x208c41f88310f62 0xd3442187590fd2 0x1df419b812d0756)) (q (w 0x2e92100c20102d2 0x33fc41b434d828e 0x1a5c2ba86a30a96 0x2bc68e43ab90c6) (w 0xd341b08c5b083a 0x1c0c3d9847913a6 0x15d41d588451076 0x167c43882c5095e))) (q (q (w 0x1acc32d88630d2e 0xeae10082a702d2 0xf1643186a31a01 0x1c8427684451331) (w 0x1084122834d0302 0x1bf450c87ad0aea 0x1f844208bb1106a 0xf141d5883d0ea2)) (q (w 0x1a5c4768ad903c6 0x5a44318993198e 0xb0c16282bd054e 0x154443341818402) (w 0x164c2c78a5f0806 0x1fa43ac84b30962 0x78c23c84e71046 0x2ffc48188630d46))))) (q (q (q (q (w 0x12641e187fe869b 0x240c26b834d1382 0x2ffc273847910d2 0x20fc4188839172a) (w 0xb0c0c08843108e 0x344a0c0c201057a 0x163c2c9854915ee 0x8040a18ac28403)) (q (w 0x81c10583371102 0x14a42738b4d1106 0xcdc0a786dc8287 0x33c44948207042a) (w 0x53c58642018f66 0x147c1e584730417 0x50c1058337040e 0x12bc34a82870402))) (q (q (w 0x1a8c33d859f0b82 0x50e4c9866d10c6 0x266a100c4af19fd 0x2044381820b815e) (w 0x2acc15f86dd0542 0x1a543b9822904b2 0x8fc604434d8f66 0x3a443c43ab973e)) (q (w 0xeac38183c39a3a 0xeae2cf85c110e2 0xcdc1d581470e4d 0x167c43887b3069a) (w 0x202410586fa869b 0x2acc15f8cfb0542 0x81c3b9822904b2 0xf0a1d5c7ab0d2a)))) (q (q (q (w 0xf0e2cf85c110e2 0xf0e1e1814d0df5 0xcdc1e181470e3d 0xd3410087ab0756) (w 0x19ec35181430166 0x5a42cf886310e2 0x71c49441438302 0x201c10586f88403)) (q (w 0x2acc15f86d30542 0x2cc587822904b2 0xd3643882070402 0x201c22181470e39) (w 0x24442c7854915ee 0x218c351834d066e 0x1ea441584e70b3e 0x5a434a81431066))) (q (q (w 0x2eec40341438302 0xd362c984430b1e 0x34721d5c2010165 0x1be446b83c390f2) (w 0xf1638e87a9029a 0xa84405820b0df9 0x96455982bf0dae 0x1eb434a87730452)) (q (w 0x21c441a82070756 0xf0a105c7ad0b3e 0x1c840a686fd1602 0x1eb42cf85c110e2) (w 0x50c1058337028e 0x10620a1c18102d2 0x1a8c67f420b9376 0x33a15fc4af10c6)))))) (q (q (q (q (q (w 0x1c7c07d8d050886 0x33e404812d028e 0xfac3a5823f0a85 0x11bc18884610e3e) (w 0x2bdc40480cf129e 0x170434b85750a92 0x218c67988710b9e 0x1eac37d8be30b3e)) (q (w 0x6040b48695057e 0xb0c16282bd054e 0x332a067c4af0286 0xfac10542bf829e) (w 0x253c237831108c2 0x15d42a48af7057e 0x33c3af88630d2e 0xa9c0c08695095e))) (q (q (w 0x33e0a182c3057a 0xd3438e83110ccd 0x20ac27388630d46 0x1a540678833102a) (w 0x50c16182bd0302 0x2bdc1f8856a819f 0x3c426a85dc8417 0x2104105880b0886)) (q (w 0x230c43186a3106a 0xc44390420b9326 0x33c3d68cb30416 0x1a540a182bd0586) (w 0x2eca067c18102d2 0x50e2c9858f1776 0xcdc68f82070755 0x82e3d8859f028e)))) (q (q (q (w 0xaf416183111729 0x218c35181430416 0x211c41f883909ce 0x5a434a8181019e) (w 0x9d428589ca819f 0x337c0f681a7063e 0x5ac18f4143866e 0x60620f89cb02da)) (q (w 0x2ffc43484af0a16 0x167c43885c1078a 0x11ca105c169019e 0x50c067434d87ba) (w 0x53c570414382d2 0x50e0a1820b0757 0x310c4ab893f063d 0x142c0598c590a16))) (q (q (w 0x50e06781690286 0x50c2858c610165 0x152c2914143819e 0x82c67e85748417) (w 0x34ac4318697029e 0xeac0a182a7019e 0x147c61b85188417 0x12bc426884f0aea)) (q (w 0xf0c5e6882e8787 0xf2c21f8d290846 0x331c162847308de 0x218c3518697054e) (w 0x82c5ff886911b6 0xf160678d2b0286 0x20f220fc43f1799 0x82e10583c51896))))) (q (q (q (q (w 0x58c68e80b11871 0x1fb43ae80b3041e 0x142c3d98727104e 0xafc23983cb0a3e) (w 0x1a5c43885750a9a 0x78c431859f0cf6 0x2e343af8703108a 0x33c0b4820b1082)) (q (w 0xb0c16282bd054e 0xf2c1e140b18286 0x19ec34b865b08e6 0x33cc43186b30846) (w 0xdcc4e889a68417 0x11cc4a783cb0786 0x218c34b820b0dee 0x1554322862c8417))) (q (q (w 0x15dc25d84b90aa6 0xf0e43186a30af2 0x1554322820f09e1 0xf2c21f85910b26) (w 0x108c210847308de 0x241437c81e30786 0x1d243ec88130e3a 0x236c43486a30416)) (q (w 0x269a107cbff10c6 0x2fec23943c387d6 0xfc44d343c59682 0xa9c62c820e8967) (w 0x50c16182c5057a 0x2c428580b31822 0x53c56f4143819e 0x2f3c11f874a841f)))) (q (q (q (w 0x12cc405844301e2 0x167c2e0820f078a 0x50c3d687210ff6 0x50e0b480b11822) (w 0xf1425983c31675 0x2c46088143057e 0x50e0b68c4e8163 0x2dd41128c4b13f9)) (q (w 0x51c19b8311061a 0xd7a15fc1690162 0x5cc53d8a530686 0x11bc56c844d08b2) (w 0x218c34b894f08e6 0xaf415380b1028e 0x2dd215fc2bf0586 0x8943af44b9861a))) (q (q (w 0xcdc188830d16ea 0xc4456c44bb828e 0x12ec15382bd0586 0x5a415f88630d2e) (w 0x236c4bd41698162 0xcdc10384af17fe 0xc3469780b31976 0xafe0598147066e)) (q (w 0x2ffc46d88690415 0x82c18889048417 0xaf415380b31822 0x51c28582c3058a) (w 0x2cc05882bf18f6 0x318406781690a16 0x2c6067850b0166 0x5a668f84b9066d))))))) (q (q (q (q (q (q (w 0x33c2858c630165 0x31643a940b18162 0x15b417e8ba6819f 0x142412f89d705f6) (w 0xafe1f884328417 0x2ca25cc0e905d5 0x2c428684bb98b2 0xdac4a7834c89db)) (q (w 0x8f40c781b30956 0x2d944cb423d866e 0xbec19b81ed047a 0x2c4284848309da) (w 0x13c6119823c869b 0xbec19b8b9d0479 0xd34278875e847b 0x142417d8483047a))) (q (q (w 0x13b419b81ed0162 0x8061008c68847b 0xd3637f812f0e45 0x2cc64682010b3d) (w 0xcdc103823d0a12 0x1d7a100c4ed0162 0x2f8c237843f1a0e 0x142417e8cb3113e)) (q (w 0xb0c15e84ed0162 0x2514113423d8402 0x31c68744f19176 0x7bc0b9807f09e2) (w 0xb1415e8d3511ce 0x1fe57680b30586 0x8f4059820109da 0x7b4684831e8403)))) (q (q (q (w 0x82c059807f066e 0x143427680b10402 0x329466f407f8162 0xd7a100c337061a) (w 0xc3463f420b94c2 0x13b45f78b650622 0x2c4286807f0166 0x2c616289ac80ff)) (q (w 0x8f64e582fb08c5 0x267444b83df134d 0x27f444f890508f2 0xaf615e817717c6) (w 0xbf44c988ed047a 0x1fc28180cf112a 0x339c05789e0847b 0x118e05986b70b7e))) (q (q (w 0x1c8c3d78cc5106d 0x118e4c0846289db 0x118c1ed841f08e1 0x170405880b309da) (w 0x33c03f85030b3e 0x107e0598c61047a 0xc4444a82bd0401 0x8f4059850300fe)) (q (w 0x80603f80cf083e 0x147211ec8951a35 0x33440b442bd8a06 0x225411e82bd0622) (w 0x1fc100877b1a62 0x185a0b4c07f0a0a 0x1cec4f942018886 0xaf61f88b4f047b))))) (q (q (q (q (w 0x33bc592812911bd 0x167c2df85c1161a 0x239a20fc9810d6e 0xf6c19b84d103e2) (w 0xf14058841f0472 0x12ec44a82bd0166 0x1fc69685030d2a 0x8fc2b640b182d2)) (q (w 0x107e2cf85c105de 0xfc455888d10eb5 0x1d45f1841f0e86 0x22540588311061a) (w 0x34b434a80b30976 0x141403f81690a06 0x1fe03f850700fe 0x1fa058c2c30285))) (q (q (w 0x112c5a741698602 0x118e31e89ca883f 0x107a177c23f05dd 0x8cc63f441f87e2) (w 0xc3c19b895715da 0x12ee059807f019e 0xb0c276c31318fd 0x1fc059830f0976)) (q (w 0x147603386ba8977 0x127a2a1c225066d 0xf7c1b08535124a 0x1d6a2a8c419083a) (w 0x2fe41c08b110376 0xa6c1b883430626 0x21244688419052e 0x158c1f88ab11772)))) (q (q (q (w 0x53c57241bb9356 0x21ea2b5c1690aa7 0xd841fc88590142 0x2bc20c841d171e) (w 0x139452345779a0a 0x11ac1e58b690a32 0x196c46d85770896 0x1adc35986b50b7e)) (q (w 0x51c09684af0ad6 0x15422b5c07f029e 0x2634476865b015e 0x11e407489930d66) (w 0x210c41c87b10e4a 0x142c0b48d270ad6 0x53c0a3812d0976 0x5e419882a28aa3))) (q (q (w 0x2bc20e836110b2 0x1acc2df865b1a0a 0x340c0968ae50d6e 0x53c2a8841f1a4e) (w 0x142c34a8169028e 0xfe22a8c07f0976 0x11bc062844b08ae 0x274c1b0841d082a)) (q (w 0x196c5f189fd08f2 0x3c45ab456b8d66 0x10fc22f87431962 0x15ac5f4846f0376) (w 0x1d45ca86b70c96 0xc4c5b3890517c6 0x1a540b48551061e 0x6ee03f84bb0a16)))))) (q (q (q (q (q (w 0x2c418783131965 0xc4c5b38cb28163 0x2c42b187fb041e 0x12ec28586950376) (w 0x13b2058c16900fe 0x2cc0678895061e 0x2c428380b100fe 0x1fc28684ba80ff)) (q (w 0x5a612e8bca8163 0x7f20ddc0c5116d 0xa0c2b644bb990a 0x304412f869b1642) (w 0x1a545ed856c89db 0x25322a8c25f1322 0x143a2b5c25f1276 0x2b4c56a45778742))) (q (q (w 0x4242bb81dd14fe 0x31449e45778902 0x2e8452c457984ba 0x250a316cc1102c2) (w 0x326a31ec2a50142 0x2c7c39446678612 0xc240848c7d0312 0x97c0ec82f9060a)) (q (w 0x1d4e0da80808d4f 0x1dce3d085d90fe1 0x10da3bdc62510e9 0x22141b8477d88aa) (w 0x1eec5cb87b8909f 0x6465348678f86 0x1154392487982c6 0xfde13083f690f7)))) (q (q (q (w 0x22061fc835516dd 0x220e0398cdb1319 0x1f043e3886b0f85 0x22064408418916f) (w 0x18b2473c38101b9 0x141c55f45518aa2 0x27604e8b8a924b 0x1ee4494c4791731)) (q (w 0x24f6062895c9277 0x1854194886f05d5 0x144a146238c46 0x21bc17982a490df) (w 0x31c5dc841d0056 0x1024383893290df 0x253458a83f908d6 0x302c015836d0226))) (q (q (w 0x21bc0638419083a 0x2bca089c0051316 0xfa41b6835f1406 0x31c20c841d1816) (w 0x1fc2089c1130012 0x44c232c46508ce 0x1c1e57688cc8227 0x29ba437c4670fe9)) (q (w 0x244d9841d07d2 0x250e23387f6927f 0x11ac4a2c22715d9 0xd644378009132f) (w 0x4dc378499b919a 0x11243b1899a935b 0x31c002886f127e 0x119c3fd499b9772))))) (q (q (q (q (w 0x260404980d89377 0xec4113863b020a 0xd641a9812d08da 0x28fc48a40938892) (w 0xbdc1028207066a 0x248c23584390796 0x12bc049850f129e 0xa9415182a71376)) (q (w 0x112420e802b004a 0x21bc4a1893f06b2 0x242ce899b119e 0x2bb2049c0c70226) (w 0x11245a94113828a 0x31c49f83590012 0x24e4c5809310de 0xfc448f88d1127d))) (q (q (w 0x42c50a8706866b 0x24c437893f15ea 0x21bc49f410b818e 0xbdc4e28a7e88db) (w 0x2bd41cd8921054a 0x24c19a810b08da 0x1194049850b018e 0x42e0ec82f88127)) (q (w 0x1cfa19acb7f06bd 0x16144f9439b88ce 0x212c21b89610896 0xcd415e446d87e2) (w 0x10cc20f8449088e 0x3c23680570206 0x25ac20c82970736 0x234404983f70a8e)))) (q (q (q (w 0x119c40042bd87e2 0x245409688e2866b 0x2dfc52083c5054e 0xfdc28589c887ef) (w 0x245c08185410a92 0xd7c19a8bf9087e 0xe84219844b088e 0x247c04989ab02c2)) (q (w 0x234415e83490d2a 0xbac02743f787e2 0x245c07183c515da 0x13e1f884330896) (w 0x13c20fc50b15dd 0x233c4e986610b82 0x8fc29c82970b06 0x19441b0847707ee))) (q (q (w 0x250c5fc89170206 0x10cc223835f1376 0x24c4d581610742 0x1a5448f84191092) (w 0xfc446882bd0692 0xfde599876c809f 0x151a236c55d1265 0x1192130c26107ea)) (q (w 0x24c1cd404f809e 0x2b0229cc4650376 0x195c35789d314a2 0x291a2c1c4790d46) (w 0x112c44d83e909fa 0x112c23583bb09fb 0x54418c800c8777 0x18ee5208a45137e)))))))))) (q (q (q (q (q (w 0x40c1358b6302a1 0xe742b384390212 0xe0c1f0893313c6 0x11ac23782270c76) (w 0x3c06183bb071a 0x14e422588ad0016 0x25cc27e426b809e 0x11ac427841c8777)) (q (w 0x9ae049844b04d6 0xf6266803d0711 0x10ca266c583142d 0x119c3fe44fd873a) (w 0x19ac4bc84790b07 0x167427385190cf6 0x19ae23387f88c77 0x10cc35783df1581))) (q (q (w 0x18ec28c838b0cf6 0x139c2ce84af0a96 0x29da31dc5830cd6 0x18ec4678a811466) (w 0x250c437846b0796 0x3c31dc3351376 0x213e027826b0a72 0x2b02266c54b0999)) (q (w 0x1a1e2ce858d0d0e 0x3402e81d300b5 0x273c2c08151180e 0x30c28786870a92) (w 0x11cc1ef8b15085e 0x2a045b98acf0996 0xd7c22684e7138e 0x111c29c800f0892)))) (q (q (q (w 0x10fc26688cf10de 0x19ac0278583109e 0x250c4dd826b066a 0x142c4cb88cc80bb) (w 0x3c225843307d2 0x14e402e886f0742 0x11ac67588dc83a7 0x120421c805514fe)) (q (w 0x1740e9804f0742 0xa9c0c0426b8a72 0x1aa432b86990aea 0x13c2ce858d0d46) (w 0x5b418f4181895e 0xaec471403d807a 0x53c209803c909f 0x213c02a8915087a))) (q (q (w 0x6042728a7f03ae 0x26ec4a18473025a 0x11241af844d087e 0x2f7c4378447001e) (w 0x2c2bb8abf0186 0x24c1d0826b0a16 0x13c2c188cf0a96 0x14e402e81d3066a)) (q (w 0x111c437800f128a 0x14e4135850b119a 0xb1c67a403d80ba 0x75c11d807c8303) (w 0xa9c3bd405180a2 0x5c428d87330d0a 0x14453f850109ca 0x60448a81510426))))) (q (q (w 0xe1c48e8473025a 0x271c54084ad0996 0x15dc55f80c3007a 0x11341af850b119a) (w 0x74c1358449088e 0x1741d0886f1376 0x13c24080930b3a 0x119429c800b001e)) (w 0x7b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933850118),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,126455515504777),(30,131956831871071),(47,111611974123661),(52,126450682683409),(58,837768498281513018),(61,1269907),(63,9150620994589386866782),(71,64079857652130375701569672),(72,134700644655253),(73,12282028127),(78,133605830647955),(88,1116998822741934174),(89,11677712430),(93,14462490561363849658374),(103,12953436321),(107,55314591967526261657600136),(133,842270998598467723),(135,119859250954395),(136,107214867234971),(137,10805813295),(146,14832279698),(159,1026927378205712529),(161,8929061902373466005673),(169,2089335797133173826439968242941962),(173,873790146729820294),(174,873792345753075846),(175,873796743799586950),(176,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873793445264703622),(180,102816686727315),(187,107214464712872),(190,13208413748962376736809),(194,14462490573459618586630),(195,747804643539490373091471999016),(197,788223404620783751),(202,8560329705973257543854),(203,16107872413),(204,6715407572583371309190),(207,7302553858654636807934968194465862),(213,5111711971772808855189187672096916),(216,12953395353),(220,128103306305670),(221,14698340499),(228,2170465435547780508135207559380998),(229,13355924648406880313355),(230,163425616307353245215308726278),(231,10994736874783114616842),(239,124806113878154),(240,1053944578930204810),(250,777520040665255826518918438959),(256,14020088512500852285469),(261,8523422699331180396738),(263,1080970024246444111),(275,1026937277300359313),(286,9298276039463033086162),(288,2028404386284037923462673126735878),(296,282280554095039643588122443794),(297,282270278373146871828672757766),(304,133605830877331),(306,837769598330101906),(307,1089973376620331187),(308,1089971177462849682),(313,1139547611231699126),(315,133604085973038),(322,1080969473349263407),(334,828762947891413043),(346,11806492703664101392409),(350,1094498968963309663),(351,133605428519114),(366,1121530459848974488),(367,9150449853405433594033),(370,7505387856700126030729720984199195),(375,11585361481452877209647),(410,16912449631),(422,1089956881932107809),(435,1468216364308684806),(436,827042477460491789297842208840),(439,15503376519),(440,126457260597382),(445,57491443542417847953778846112267059206),(454,1139547611030405333),(458,157783878352922),(460,6775141880085588885621298107613254),(461,80273610948703),(465,128656552321162),(469,131954348662896),(473,1026942225236975816),(477,5132063721132225743678723977806018),(478,53199082463666751790989448),(480,995408229403074696),(481,1094501167584051394),(482,1135040710250332316),(483,139104932995265),(489,1135044011537178808),(496,5132066196407620016681475903127746),(499,1522279351851835410),(507,119858445549658),(508,1089990970819895442),(520,1080983767806246939),(527,1925166),(533,8154420235271450837128),(541,986403777450582091),(553,136904768495797),(561,8486331036855090684078),(562,1785951),(566,75264598469620858676224200),(573,194621209395299),(575,1117027414004367540),(576,16242229475),(577,16242262243),(601,1094501167986704578),(604,172627285393437),(605,11142698173774585741350),(606,891425031574052344718489354278),(607,136905372786872),(614,37783396492999086157127772),(615,1080992019110232232),(616,74962293209714411527602344),(618,63145347830456800377844449370605707290),(621,1914089222441615402),(623,15906463915),(630,9298276039460415529135),(632,1026935624744222865),(634,277331515939561726010775109666),(635,13429788193594314162220),(637,163354646046384696539016463816118745096239),(638,990912328639291531),(639,1135037413930541228),(651,136905506611381),(654,83572548034584),(657,133050571571247),(661,10551960978765352484889),(673,869295894897696928),(680,5111781311830436381587432015020166),(681,106115355648058),(683,13724918087124272185396),(684,13724936103172250435636),(688,9335147007963584700620),(689,1139544311555612853),(692,9298262511619103187123),(693,73450729886136376067539078),(694,9298276039463032750258),(700,8486344547653704114310),(705,16241279071),(714,837755298705260571),(719,28992077918),(726,14351864145614343323654),(727,309521584070648513798452412464),(728,14499438098204019736582),(729,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,3449143),(734,37783101309046965024325649),(735,3514655),(736,3547451),(737,1035949424625909954),(739,13208386729564038815782),(740,36574175430877293685628960),(741,3449113),(743,3547421),(744,3383583),(747,995396683457306760),(748,4722789871266356789270),(749,14499591230488700059682),(750,576512433309696026),(751,14794739135668052885538),(752,3187015),(753,247605539200129040543652315146),(754,139104933011640),(755,1099011915244781735),(757,130306826453197),(758,2150183021712667094620374800023562),(760,3383599),(762,2941231),(763,3481903),(764,3547439),(766,11437526296992653131814),(767,12886081600),(768,3383607),(769,810742502202146832),(770,3121473),(772,1292563883072208918),(773,3547447),(774,455617247536043656621444169760),(775,3416379),(779,1711436585998639196),(780,80273610948675),(782,3383643),(785,1059731987519132603201649639450),(786,3547457),(787,14647165200672710262850),(788,2028448957264014187361744988487686),(789,3318091),(790,623996742166607659126263726214),(791,1035908187906162790),(792,15052993570294320398402),(793,1089951383434608754),(796,1080944184179867760),(797,5111766455643418359940880325427295),(798,8929174493463661822102),(799,3514703),(801,2596457948433337590067969590444111),(802,2535600817311215543840439949131810),(805,3514715),(807,702641815480746012),(808,1058466323049701515),(811,3383655),(813,3449191),(814,31133455732197912253612054),(818,1116972981198831736),(819,1139536062601035915),(821,15704342623),(822,3416427),(823,32342381650910975959195695),(824,12359881541468409315402),(827,33067857343278268256500813882572209388418291269666),(828,1053922586415644778),(830,13651153631026661179442),(832,2434178864865468816020628893401122),(833,32342381650910976496230442),(835,2535588437306175303799484397092946),(836,287236849347309189185243791398),(837,3449203),(842,15705358563),(844,3449209),(845,1859759),(847,16645005533),(848,1441220604597829680),(850,4722929494952654913628),(851,626471110534501579180253347979),(854,576512433712398368),(855,3383667),(856,136905573933257),(857,28186771550),(858,28455207006),(859,28723642462),(860,136904768422005),(863,128652524994639),(864,1103452285839327324),(881,684627416971264024),(899,11678122079),(900,316950433453550346711553859634),(916,1094477526137757862),(917,783706608773414958),(919,819735405792378934),(921,599232499111769452597506064552),(923,864771402066083904),(924,157783878418458),(925,133605831188693),(927,80273610948686),(929,981883686357368922),(931,64080595611984007657504902),(933,1414180314733232157),(935,837771247530205330),(937,7674678797362602967185),(939,9187523454198040215644),(941,1026919683100868776),(943,1135006073687965820),(944,123616834470152191827386402),(945,73146875099735434166681735),(946,12886327360),(948,104575551798932480008347677),(951,12765822490634336559130),(953,65893319934305144559370262),(954,1950121864529895450),(958,1139531116342124698),(1005,1139547610761887957),(1060,16309248198),(1061,133606300934298),(1062,196819561537603),(1063,37783396497491138093252633),(1064,11806492734451232276505),(1065,126453501706287),(1066,2629919),(1067,1445707159580131350),(1068,13208413754460270542886),(1069,1288079525166710806),(1070,96718234961208694821617681),(1071,13872496542763753201752),(1072,1035947773545725979),(1073,27717009502),(1074,4612231017210527285304),(1075,856725237389575764985283870746),(1076,3481959),(1077,38689869460746878073749542),(1078,1666466566462398514),(1079,1876063),(1080,3547423),(1081,11142297321521979711530),(1082,11806425149669892284448),(1083,4722789852024635015190),(1084,2028404384168011874736454016098322),(1085,9335169515515353694236),(1086,8965991420966902775942),(1087,837771247731761298),(1088,8929260079446553149574),(1089,47152829754841803365023766),(1090,14027399318),(1091,1080959577744744497),(1092,38688024570140882991579162),(1093,995401079087382592),(1094,864759302471499804),(1095,1670905838888190044),(1096,3481935),(1097,125907034644600),(1098,1085473625350676640),(1099,16174882976),(1100,28413151371721600143802394),(1101,8634067138824709439682),(1102,3121499),(1103,76171477310752275358351477),(1104,76169447916704787734986908),(1105,1139536064882999490),(1106,125906967806108),(1107,1396217599444312102),(1108,14765744323),(1109,94909679945352030904270907),(1110,16980418780),(1111,3416445),(1112,9298212923639857995875),(1113,14315123807345938333762),(1114,133606032556210),(1115,4908922549542408554641803662852134),(1116,824241204979908742),(1117,1597590),(1118,2580791),(1119,2176963526167573512214),(1120,1139547611231699122),(1121,3416411),(1122,136352327803005),(1123,1139547611097219256),(1124,139104933011688),(1125,136352327802993),(1126,11677720622),(1127,16643981407),(1128,16309330130),(1129,14295441555),(1130,1035923583082487942),(1131,1035930179346415643),(1132,16711983288),(1133,3481969),(1135,1414189110826229786),(1136,38689094508318756245340177),(1137,4612208486566060294176),(1138,1445725857519665244),(1139,7416487435122425118868),(1140,23287824478),(1141,2028404384168011861222355525255174),(1142,3416435),(1143,9150639008432972570679),(1144,990912328639144083),(1145,1116998270905163831),(1146,9150639005139001606187),(1147,13490110599),(1148,11437445227251558113302),(1149,13208332681418425950255),(1150,3121467),(1151,1414193508872806426),(1152,2176968032516785356826),(1153,3481963),(1154,1035926881885814886),(1155,4722848419710780194863),(1156,14698438810),(1157,1134973634403524686),(1158,4722848418613416312911),(1159,11807051246225968267312),(1160,1711436585461702748),(1161,1026919682631098536),(1162,12885680192),(1163,133605361270938),(1164,4612194984015327526960),(1165,1026942225773822146),(1167,129207314825421),(1168,11208409223),(1170,599235825281095878511418294406),(1171,1116998273120706712),(1172,109412029908202684592807978),(1173,9298280542513307353300),(1174,8634112159971199967296),(1175,1020137852615619341748288585776),(1176,7084382990303103352984),(1177,9187577558973267345608),(1178,136901547139241),(1179,542275772546145510935867031687),(1180,1035929630799093894),(1181,896326621125189899971633610794),(1182,133605361115283),(1184,100616656593031),(1185,15435874399),(1186,1026937277300359215),(1187,1085492868750647490),(1188,1135044011537268948),(1189,69955552220664109067963232467118645286),(1190,1094477526070509718),(1191,1679520),(1192,100617260679225),(1193,136905573728361),(1194,1094477526070542490),(1195,106115221528736),(1196,238048227246106),(1197,7822338328240803946633),(1198,16309248150),(1199,133605831123122),(1200,1094498968963555482),(1201,16712106153),(1202,100067236249654),(1203,120410617782426),(1204,98416760938634),(1205,1094498968359362743),(1206,2842911),(1207,606654394809750490895824412698),(1208,4722789871818260496410),(1210,1441220604597829664),(1211,563001634830286880),(1212,13356005721448725102666),(1213,13577524284566937600048),(1214,12765628834750780792861),(1215,10551960980964577091606),(1216,85772108693537),(1217,108864671637642),(1218,900821639964467334),(1219,1099011914909311159),(1220,133604756594739),(1221,15503646855),(1222,576512431497625622),(1223,1396217599444312114),(1224,8966176068551893532811),(1225,27918336094),(1226,25569525854),(1228,4722929496601989464156),(1230,4722888963654916227154),(1231,4464535439940503601184),(1232,1802321),(1233,1121530463809020113),(1234,13959897233),(1235,126457931694274),(1236,9187307279765853798448),(1237,16308953235),(1238,83568118734881),(1239,4722789853673566847002),(1240,1950127362490695712),(1241,1720455),(1242,1116992773347090489),(1243,106113609965617),(1244,1049444827861950624),(1245,16107044959),(1246,1950088878576943126),(1247,136904768413865),(1248,4612194984016132948048),(1249,1121502421899804825),(1251,9298280542513307353309),(1252,623996742240588306150480822446),(1253,8486331036855090659496),(1254,9335151511563212128460),(1255,136905573802167),(1257,13208413754460270772294),(1258,824256049930616982),(1260,963152109616575732607795412998),(1261,136904768659667),(1262,1121502422369616022),(1263,1139547611231781084),(1266,623997044361407791257462661287),(1267,1711502557166149724),(1268,102266796662930),(1269,1094477525197996179),(1270,1139547610829095133),(1271,106114751733807),(1272,896342341883292443312474710090),(1273,9298276039463033012434),(1274,1135044011537342665),(1276,576512433309761562),(1277,38689094629935189986861085),(1278,1089970077414260850),(1279,990912328639324365),(1280,38689574254288856049901597),(1282,138554908754132),(1283,4612194984015461744688),(1284,136905574113490),(1285,517282369375258677201055587897399556186146),(1286,139104932528309),(1287,1121529914053157077),(1288,12765709907790410670109),(1289,132505916383377),(1291,114852565094406983399596124),(1292,7505115550093248009750285254524978),(1293,1139547611231748280),(1294,8458366497383761163935109322858522),(1295,63145348290971402350547985950191345693),(1296,1292603466162044960),(1297,4722911470105965887513),(1298,136904701305001),(1299,136904768495769),(1300,1058448728716075162),(1301,136904768495785),(1302,581655),(1303,1666466560019808338),(1304,12214255663),(1305,1035948325114282178),(1306,132505245647042),(1307,1228883),(1308,16711614581),(1309,1441253593973268512),(1310,11807037737630136016928),(1311,316946806048744554688024018976),(1312,136904768495799),(1313,1558314196654506013),(1314,1139547610493149365),(1315,9335169527061367455956),(1316,15089733922307694616582),(1317,307042983687456028022492430370),(1318,8929066404873044705419),(1319,11806479223652350337056),(1321,133055538430150),(1322,139104530219221),(1323,13289054361),(1325,1085473625417711761),(1326,1228871),(1327,1630361895557636173),(1329,1094495119531548811),(1330,8670960626972128403595),(1331,7822248250200070234248),(1332,138555110105300),(1333,133053122240658),(1334,8929066404872709161106),(1336,1396214294534086678),(1337,15200693613226860347424),(1338,11806479223655571660841),(1339,623997044361407791260415721672),(1340,114859759342597481028821024),(1341,133055538405577),(1342,133056410894537),(1343,1090000867967975594),(1344,1135044011537080521),(1345,117269494144196338226946082),(1346,14942272563556993163270),(1347,1026942224498704541),(1348,122105197422654854925770786),(1349,102816485294234),(1350,100065222451254),(1351,819754099772031030),(1352,12214992950),(1353,282280555164973319511150526504),(1354,106114214731921),(1355,869294794916208694),(1356,601707171482019217629267410998),(1357,1121529913046163637),(1358,100059182391313),(1359,869297544634892342),(1360,869296444452053046),(1361,37783101309053561691562010),(1362,1135012671227527324),(1363,1135012671227568284),(1364,6899906535768877908119),(1365,873796744135131270),(1366,8966135548799832473746),(1367,96218677297201),(1368,133605831172274),(1370,8966135553747634798738),(1371,4612109392530448465962),(1372,70730278001252019729547402),(1373,11806492703663765823505),(1374,8523422699330777702594),(1376,13651113095330943262802),(1378,15369437304),(1379,1878064824006098994),(1380,4722789847626051567654),(1381,11437499272096421175334),(1382,29922832695026112912244742),(1383,15638012054),(1384,16443654365),(1387,136902688047254),(1389,13651113095330943262770),(1390,9335174031210079281335),(1391,131951059927119),(1392,16107307120),(1393,102264245706810),(1394,12483428410),(1395,1080943082922958895),(1396,131951059927087),(1397,9664315439),(1398,1179695),(1399,1425454),(1400,13577312602188029632529),(1403,134156727894235),(1404,1425487),(1405,1925199),(1406,1925349),(1407,102265051004955),(1408,1080966175620202523),(1409,1135039056150757441),(1410,1425552),(1411,864753256096997423),(1412,12885426223),(1413,8929021365024385925136),(1416,564559297937638673671957897362),(1417,8412706206090830020753),(1419,864790096045736000),(1420,9298276039463032791218),(1421,120409812025491),(1422,139104597278893),(1424,1099011912761753775),(1425,616567590367932117104318840988),(1426,102264245534767),(1427,12322906976431257542726),(1428,16308682899),(1429,6826115059173484216454),(1430,1053962723422060682),(1431,100617260753031),(1432,9187505475537685807239),(1433,119856431841327),(1434,1135040155125456974),(1435,1035923583082487958),(1436,1974499),(1437,1135026967093182620),(1438,8486321992267675230262),(1439,1135028616763613340),(1441,1121502421899878560),(1442,1310813),(1443,115460935975058),(1444,842274847157772457),(1445,663585),(1446,13577348635934797389872),(1448,76473745654669621260427458),(1449,1085492869287542978),(1450,9150620988537844391975),(1451,12765628834750780792858),(1452,990912328639144093),(1453,8929260079450714431688),(1454,13355929156955920621615),(1455,76171477315281164491440278),(1456,75264229494205887253414082),(1457,1121502422369714342),(1458,869295344739156113),(1459,869295345141883040),(1460,131955691233424),(1461,9298212923638247186507),(1462,1103483076057931942),(1463,126457260195974),(1464,38690238436167346920636466),(1465,128108541395138),(1467,8929061902373466046630),(1468,96768768655403),(1469,941344690761965702),(1470,16174948399),(1471,136903292166328),(1472,8892199938323725557814),(1473,918845935957803149),(1474,14698152093),(1475,1441220604597764128),(1476,1053963273782313164),(1479,131955691249808),(1480,9150675058121249792105),(1481,9150639029324163661929),(1482,1116991675178483832),(1484,13355924648408021327914),(1485,4612208486017445404701),(1487,101167352135833),(1488,76171477315281164759933111),(1491,124806650757288),(1492,8412557571359201657000),(1493,1026919682631073959),(1494,8412526040113757872262),(1495,1135041812513841332),(1498,5111783788315420822729689170419912),(1499,113643749955257346237980728),(1500,16309248135),(1502,68915671624569631903293594),(1503,842270998262898835),(1504,1094477526137757831),(1505,68915671629080378624761991),(1506,136903225057464),(1507,1049434931854647462),(1508,2028374673607142817089751238328326),(1509,101167352135827),(1510,563016481593081948),(1511,601692661014597149105536589850),(1512,1121528811319910569),(1513,106115221553305),(1514,106114684625049),(1515,11437499272096421175318),(1516,1121521114201645228),(1518,133605361016971),(1519,10201325592),(1520,810742502202212376),(1521,1053941280395296874),(1522,139104932503705),(1524,98967590600782),(1525,1035927975088218151),(1526,119857236893723),(1528,16174415966),(1529,8486484121854260568154),(1530,837748700830187567),(1531,136349106503727),(1533,133605361328329),(1534,9187564022332707479729),(1535,233104854622302),(1536,10551960980966120595481),(1537,11806492730053185888288),(1538,1441222253865263129),(1541,2040037),(1542,136355549028417),(1543,131957100691503),(1544,138555110088899),(1545,1121498023584800846),(1546,1099011913835569335),(1547,14094327955),(1548,37783101309054662545375249),(1549,19940793260981850140194676532354359330),(1550,1558357077675171899),(1551,13208337187768711438383),(1552,1914089222441812010),(1553,14351864159359312551942),(1554,1026927378407071889),(1555,96768768688167),(1557,136905506693301),(1558,14351864157160289263626),(1559,921139219441970303187357696050),(1560,4722884448507799199770),(1561,13872496542763753201720),(1562,4612194976866689736736),(1564,1823994136123162642),(1565,950361788171845811),(1566,16980336800),(1567,1139536063473664160),(1568,136905573802137),(1570,508958439301832736),(1571,1010267275345448851108805279782),(1572,12282405030),(1574,247607957531410640065261748242),(1576,101167352037399),(1577,9335079443522135802001),(1578,14765203601),(1579,1085492868750524576),(1580,12953329711),(1582,9150404801458388541468),(1583,76169411027718040785748122),(1584,16912449583),(1585,16643981359),(1586,10469367836),(1587,4722929484506220609565),(1588,15704342575),(1589,11677712463),(1590,960671696029278924051612762146),(1591,5132066196407472442720089462472873),(1592,138548129792047),(1593,10470162460),(1594,133050571571279),(1595,16241524850),(1596,16241279023),(1597,16107044911),(1598,68916815309192502525001883),(1599,98967590600751),(1600,9150404794861318774800),(1601,8412544060560386654376),(1603,1035943376439132294),(1604,68916815340722098231640220),(1605,8634058081589755764803),(1606,12482723887),(1607,56220806572743686508249110),(1608,102266259095610),(1609,806214708352213018),(1610,981870485908709403),(1611,37782400260706323283697696),(1612,119857237680263),(1614,986391133134307406),(1615,1103507265045233832),(1616,837769592356388891),(1617,139104932765880),(1620,1080992561818869838),(1621,1134986279256711215),(1622,1116992768381034553),(1623,74960116241692341310070841),(1624,810742502202245148),(1625,1080962878159519856),(1626,594245071879327059109264850984),(1627,108203104088588605979025455),(1628,132504104607791),(1629,15435874351),(1630,11437814554856864014358),(1631,14630469679),(1632,139103456207016),(1633,133605830860978),(1636,138548129792079),(1637,16912613500),(1638,837755302261776400),(1639,579403091215452434142386159644),(1641,139104932520117),(1642,16980336848),(1643,1876015),(1644,1121502422638190769),(1646,1135039063197065294),(1647,1089973376754573478),(1648,114857251103395483231158350),(1649,6789212565475876470904),(1650,626472924476817994559859818664),(1652,10552519497138366054422),(1654,1135026965348057115),(1656,9298212957725321977899),(1657,38690090848697360352739384),(1660,1035937327380496551),(1665,16644178040),(1666,86446239585475346231984150),(1667,38690238436166247341867100),(1669,134156727894211),(1670,114856808282398597606768730),(1672,9297861642867312123931),(1674,16174006318),(1676,1080949682677350433),(1680,1026937276293447825),(1681,8412701692593316241553),(1682,15502917678),(1683,15436218470),(1685,15771353134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575758,get4 s2575758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e1a383430829 0x1612028ca8107b9 0x42421c405d8532 0x316448a4181873a) (w 0x30c5ef884f03a7 0x233404981bb124a 0xcd42a5812d0a0e 0xf459c82bd0b06)) (q (w 0x223c56d41d788ca 0x8ee2ce82f9047e 0x2b0435786a30c2d 0x8ec02c843d07be) (w 0x233c2a581d70212 0xcd41af847313ea 0x10fc2258449088e 0x19ac15e858308d6))) (q (q (w 0x21bc01e85031672 0x6ec1cd800f1286 0x251a02cc09308ca 0x6ec1cd800f1466) (w 0xf5c049886f08ca 0x23c201ec03d00b2 0x1660c0839b07e6 0x316448a82bb10e9)) (q (w 0x2f7c50b86ab0c4a 0x107442480c30b06 0x4b4027835f06d6 0x19ac4dd886f007a) (w 0xcd42238449087e 0x4c1cd41818896 0x119c3d041d7801e 0x9ae27e8b888477)))) (q (q (q (w 0x142423981811199 0x233c235803d0a1a 0x130442489c68303 0x1124223835f06d6) (w 0x302c235804f0896 0x606232803d0302 0xaf638a84b90f41 0x6041a1c5050079)) (q (w 0xe1e23386ca8303 0xe765c483a10865 0x233413583e91289 0x6ec286839b0a12) (w 0x11944378181007a 0x19aa209c09303ae 0x233410a85af0a12 0x2a042868583119e))) (q (q (w 0x89c1af838717f6 0x112c2248447066a 0x75c4dd8413087e 0xf4049886f08ca) (w 0xf61a181810796 0x24e01e84670f0d 0x60600580971571 0x10d20ebc00903ad)) (q (w 0x2d1c04b81810762 0xaf20c0c03d0832 0x14d434785c108ce 0x51c0a6818107be) (w 0x11e411d80930496 0xf6449941818cd6 0x2dc41c388cf0a92 0x60448a85bd0e12))))) (q (q (q (q (w 0x92c437859d025a 0x139c1e5823b0126 0x19ac4a184791376 0x12b40bc84aa8303) (w 0x104e4ff889a8687 0x2bb421ec50d15dd 0xfa411389470302 0xb8c0eb886f0826)) (q (w 0x10e407188fe8303 0x2bc65e44678762 0x119c1af8885178a 0x14d4347860b0b82) (w 0x2bbc286894308f2 0x60419a83bb15da 0x24c2c1824b08de 0x251c11383df0cd6))) (q (q (w 0x11ac0eb841307d2 0x1434383418190de 0x18ec43781d7044e 0x104c1f489470b12) (w 0x119e0eb846b10de 0x10e4180893706dd 0xdbe23783b100b2 0xdac1c181951789)) (q (w 0x89c286836f06be 0x3721b7c1d710de 0x1c06082db006a 0xc2c184809102a2) (w 0x16449984390602 0x89c4a383530762 0x21bc0eb846b08de 0xc0448a4059860a)))) (q (q (q (w 0x2b04347862510ba 0x2f142be82a70a92 0x250c02c835f0706 0x11bc1dd812d06de) (w 0x60411d8467066a 0xf7c241866b0b06 0x89c1c389471376 0x11ac437841307d2)) (q (w 0x25c1cd405983ae 0x106448f8437073a 0x53448a40919366 0x24c15982b117be) (w 0x8ee057828e8303 0xfa4113850b0e0d 0x11ac43780590122 0x25c5a3405983ae))) (q (q (w 0x24601e84370832 0xe6a02cc05908c9 0x2ee40488419017a 0xfc421b843300ae) (w 0x104c235405980b2 0x16423240919152 0x139c343894280b3 0x26ec1ef85490982)) (q (w 0x27d45bf85810b0a 0x10fc2398181119e 0xa9c19a858300b2 0xa441a1857486df) (w 0x1aac354860b0d32 0x26ec20e8a17015e 0x10fc2ce850506d6 0x152c335809300b2)))))) (q (q (q (q (q (w 0x5fc4664343866a 0x2bc1b0865d0a0e 0x250c0498419082a 0x233419681d28737) (w 0x12b42938507040e 0x139431286970aea 0x2b04343868f0d5e 0x13344dd839b07be)) (q (w 0x11cc096843f0b3a 0x16422583350a96 0xd0c335894308f2 0x21bc223835f0896) (w 0x74e02c844903ae 0x15242c080d305b9 0x139c4a183df0d0e 0x26ec2608b73159e))) (q (q (w 0x74c46789f51256 0x160c21f803d08e6 0x19ac1b78483066a 0x75c437844706be) (w 0x74e02c844b0892 0x6044678a050b01 0x164223844b08e6 0x28b442c436f854e)) (q (w 0x142c466817f0522 0x1a7434b860b0cae 0x140c4dd84af0aea 0x24c2ce85091286) (w 0xcd42a5836f03a6 0xe6e2c180590896 0x24c0bf8c590975 0xe1c10a892e873b)))) (q (q (q (w 0x2454271814f09ca 0x186c1ce8875037a 0xa4430386010bee 0x2bc28588cd02fe) (w 0x2b3c4a18481085e 0x24ac4dd84c116e6 0x4b41cd88cf13ea 0xcd4049843f08e6)) (q (w 0x11240eb835f0896 0x74c4378059088e 0x34c5a341d386de 0x27cc04c8b7f06df) (w 0xf1420c803d1562 0x111c224835f0896 0x16422683f111a2 0x74c0eb8b39007b))) (q (q (w 0xa3c4c48574870f 0x198432b860b0d2e 0x16740c084af13a6 0x1a6c57741818126) (w 0xa9c32e817f051f 0x26ec0c088cf16fe 0xf1401e8477070e 0x24c20c80af089a)) (q (w 0xdac4a183610896 0x11240eb835f1092 0xfc44688059088e 0x175c5ef403d83a6) (w 0xe1423482a70566 0x606223844906be 0x14242c184830685 0x182c47c88cc83a7))))) (q (q (q (q (w 0x19ac2ba869d0a16 0x74c4a184cd095e 0x2bc467854b0302 0x10fc2ce88851502) (w 0x112c19a80930b06 0x75c1af89471376 0x21bc02c84470892 0x23441af4093807a)) (q (w 0x24c1f88bfb009e 0x1642238449007a 0x1665da8932807b 0x50406985e5167d) (w 0xf601e84648127 0x105a0c0c21d1231 0x13c55e41d386da 0x24c429f41d79092))) (q (q (w 0x1eb219ac58112c6 0xd0e36287a115e2 0x1eb41b6c9110f65 0x283c1e143878f56) (w 0xe761be84148737 0xd7a1d1c3b10745 0x2ab21ddc81d0fc6 0xf0e1a483470026)) (q (w 0x2b2055c0950155 0x104e06c80df04fa 0x10be5eb88bd11fd 0x10ce374813b0e19) (w 0x1e02232c03d10c5 0x1684420446791e6 0x2d5c40844818b4e 0x2042241c83b1002)))) (q (q (q (w 0x343440444ab9a22 0x230c24184290977 0x1af2266c03d115e 0x168c41f44fd80ce) (w 0x4cc35e45018b42 0x19c366451b8272 0x1dcc01e85d90a73 0x3ec2144577807a)) (q (w 0x5146644583807a 0x11cc1138cc88b3b 0x24322cec59d0b5f 0x25b42c1460187be) (w 0x19c368460790b6 0x185e4a383db0fea 0x133231dc03d0d6d 0x25da266c0af146e))) (q (q (w 0xf4474465d807a 0x1c3c09786ea8cc3 0x1a1609b86de8cd7 0x1a1e01e80f11131) (w 0x168c352469d8726 0x227450846a5807a 0x1ecc3d5870d070e 0x1aa609b87b6870f)) (q (w 0x1abe4d383df13f5 0x1c1e01e8c93179d 0x192c3b483df1469 0x141c57788df0c2a) (w 0x1fc438a8c950ff2 0x1cc68a4615807a 0xf421f8b3f0c2a 0x1c262838af88c2b))))))) (q (q (q (q (q (q (w 0x2bba30ac5030c29 0x185c28384730226 0x2d442b477388b2 0x1b1a3bdc03d180a) (w 0x1dcc30a484f80ce 0x1dce11a8b428c2b 0x200442bc601134d 0x8dc118874290bb)) (q (w 0x1404c8c86846f 0x223e474848290df 0x21fa44ec4c9137d 0x15044e7858110de) (w 0x82a437c407081a 0xf4321420b91a2 0x10fc07d87068c87 0x22f630a850110ff))) (q (q (w 0x22f4466c9950975 0xf430a8501087e 0x1c1e0788706919f 0x160a46ec3d908e5) (w 0xf7c46fc9931186 0x5d4247856c91d3 0x23ce1fa826491e3 0x201c31583630731)) (q (w 0x13cc2aa850902c6 0x164c2c8834b079e 0x22bc31f8a751416 0x167c4c986b70c4a) (w 0x200c3e884d3087e 0x140401e87f10e82 0x2cea1a5c80f1016 0x300420386f3029a)))) (q (q (q (w 0xf459f8717134e 0x147c10a8d2a8733 0x11cc1ec83cb0d9a 0x1e241cc8147150e) (w 0x201c25788050162 0x167c438880f0a12 0x185440588630cf6 0x233c1a587bb007a)) (q (w 0x85645e86150a02 0x11746058b610af9 0x4b4239434b88b2 0x1fec55187f88733) (w 0x1614286819489e7 0x13041b58537032b 0x11741a58a870416 0x1d3e04c874e8c57))) (q (q (w 0x3ec4d3896f1265 0xf4605843f167e 0x233e1668b9e917b 0x1f1247ccc0b1265) (w 0x21fc48ac5a30b4a 0x21bc59d487f8c2a 0x1cc279486f967e 0x3ec21f850d0166)) (q (w 0x13ce30a8509007a 0x128e2be84a30a79 0x11dc2e082ef0a7d 0xe4c5ab866f0c9a) (w 0xb4447942ef81f6 0x273c2c0853d0a7e 0x3241888b308cdf 0x51c239491d87ea))))) (q (q (q (q (w 0x24cc2be8b3f0706 0x2d4385491f9816 0x85427988bc9247 0x247420a48bd8c2a) (w 0xdf444282c705b2 0x51c5438473178a 0x85443f8c0b117a 0xb5c49a8b42917b)) (q (w 0xb8c107886e923b 0x181a107c6150ff6 0x2bc37e83df026a 0x221416c86d7082a) (w 0x11cc5e2822706fa 0x10341078147150e 0x22f42d184f3123e 0x185421f887f1816))) (q (q (w 0x84c692420f842a 0x13ce01e812d170e 0x101c20684a30829 0x1aac31284f28947) (w 0x10fc2848b3b0976 0x128c31587bb1016 0x83c40282150c2a 0x2cfc36088f88977)) (q (w 0x185440585a3087e 0xf410a820f0976 0x13ce0a285388977 0x8742a488e5121d) (w 0x2f14366857d054e 0x13cc23982270706 0x10fc25d8459150e 0x168c3f88805042a)))) (q (q (q (w 0x83c3dd86151016 0x13ce2868c6a8977 0x18ae01e820f0fe2 0xb8c437814f0a71) (w 0x5fc69546c18fe2 0x341c30588090522 0x2bc15387890b3e 0xe0c4428bc51482)) (q (w 0x1b040a38a8708e6 0x18ac403891f0a92 0x202c2d18805087e 0x85425d8615041e) (w 0x12ac447420f807a 0x21042d5843f0a12 0x85601e8615041e 0x12ae48685091075))) (q (q (w 0x116422e820b07be 0x2044400843f042a 0x185410788410b56 0x1c9a10ac20f0f96) (w 0x204421f8b3f0d5e 0x185442087cb0b56 0x85601e820f042a 0x167225dc14511b9)) (q (w 0x2004414821508b2 0x13cc4004215841e 0x33222cec03d041e 0x101c59d8615829e) (w 0x18ae4008b3f134e 0x16ba240c481108d 0x20a43158459028e 0x167410a820f1002)))))) (q (q (q (q (q (w 0x8560998684841f 0x30d22cec0b104c9 0x8945a145af807a 0x150e16a85428c57) (w 0x27ca342c39312f1 0x20ec34a86af8c02 0xaec0e388888d83 0x1c5437887f90276)) (q (w 0x20a63dc87ff192a 0xf448687690e3d 0x1da601e89931186 0x202c36684af15e1) (w 0x19ec40787bb100e 0x21be01e88630ed2 0x1eec38b8abb0d99 0xf42cf87690c4a))) (q (q (w 0x14344374285850a 0x3452142c2850166 0x20a6384803d1052 0x264c05788c30edd) (w 0xb8c3f88c950aee 0x52c5f8476f807a 0x229445188971052 0xf410782e308be)) (q (w 0x1ffc51186f09053 0x3412437c03d0f72 0x1da41ef8419015e 0x1ade01e86b70b7e) (w 0x203c37988510f75 0xf42cf86250d6e 0x23744c0476990de 0x14e23b4c769025a)))) (q (q (q (w 0x269229cc76f0d6e 0x4e436546b787b2 0xf7c142876f8f72 0x4b4239837d082a) (w 0x20a43b486b70a72 0x117c45288a3087e 0xa1601e820f05c6 0x14e63dc85a90ffd)) (q (w 0x1da64658c0d0f89 0xa1614285390e12 0xf423388770f01 0x2ab404c85469053) (w 0x182409548518832 0x2f406c4609807a 0x2bc2ec486f814e 0x230c21483df0832))) (q (q (w 0x10fc01e80fb1326 0x2226281876890ff 0x2ca43fc28510fe 0x140c285880b188a) (w 0xa1443f87bb007a 0x223e06388f690ff 0x229617188a51145 0x11cc1be88e90829)) (q (w 0x4b4107843f114a 0x83c22f803d10fe 0x89c09e86cc914b 0x115c22f84730e2e) (w 0x222445288050f76 0x83c142887f025a 0xa161098326827b 0x24c29f82970669))))) (q (q (q (q (w 0xe0c567869508e6 0x302c2f288a30982 0x4f443fc55b0afa 0x28844bf4889841e) (w 0x1eec38b880b0b56 0x11cc057812d0c0e 0x228c2638383159e 0x156c2be8c0b087e)) (q (w 0xf7c01e85e5054e 0x22242848b7308be 0x83c09e855b0afa 0x1fec1778834827b) (w 0x71c44c46079016 0x1c6c40c80f10726 0x228c01e88050fea 0x10fc10785070166))) (q (q (w 0x316444b4889807a 0x4f428380b31112 0xfd42ce4889807a 0x234441285a70a7e) (w 0x228c1dd8175091e 0xeee01e845b08ae 0x10642a080bd04c9 0x222417183ba8b3b)) (q (w 0x1a0a44cc20f027a 0x169c3fd4683838e 0x169c41a48a58ffe 0x169c40548bd9072) (w 0x23cc29e48cb901e 0x239628686951642 0x15042ce80990191 0x237a064c4191366)))) (q (q (q (w 0x203a2ceccbf007a 0x169c45288bd05de 0x181c06483df0b3a 0xc3c17188e50166) (w 0x82c34a40c9807a 0xd541a9853d05df 0x160c4ac864c8b3b 0x2ca303c43f01f6)) (q (w 0x14fc59084770d06 0x8fc3034683807a 0x16741ef88cb0d06 0x32405888a5117a) (w 0x83c21f88891132 0x83c22f803d027a 0xbbe17788508193 0x3222cec1310029))) (q (q (w 0x12541af40c98d3e 0xeee22b845b0776 0x20b2303c14f11b9 0x2bb2341c8310b4e) (w 0x2cc1dd88518c0e 0x32428182e30a16 0x32601e820f027a 0x156c4b18cc10cdd)) (q (w 0x83c171813d0192 0x234430088188193 0x26d4196413d8fea 0xc3c4e788e4841f) (w 0x8cc5a143bb8ab6 0x32602780c88c03 0x1b7a337c03d0d59 0x10a407588831246)))))))) (q (q (q (q (q (q (q (w 0x2cc09689931186 0x16a43e54883807a 0x215a444c8c5108e 0x10fc3d087ab0a0a) (w 0x97c4e448579112 0x141c4418899930e 0x14144d3869507be 0x2cec42b8889087e)) (q (w 0x1c3a42bc0c9167e 0xf43dc87c31402 0x141c57682769107 0x2cfc59d88570296) (w 0x215c2038a3490af 0x8543354857967e 0x1c54486871e842b 0x13b627688988cd7))) (q (q (w 0x231601e899519c1 0xf44c984cd1319 0x3ac6678726899b 0x10fc01e84cd0822) (w 0x27c2266c8571112 0x341c486866d0a92 0x1c8446ec3931326 0x4cc39387150e3e)) (q (w 0x133401e88891106 0x319a266c857087e 0x142459f89a707be 0xf4064870d0f66) (w 0x167c15889b090af 0x1334444885691bf 0x2534490856a90af 0x1d944da832891cb)))) (q (q (q (w 0x52c57648e99112 0x22242cf862511d2 0x23a601e850b025a 0x13844aa80e312e1) (w 0x222421f88e91132 0xf7c59f850b04ee 0xf4451f48e9807a 0x215c47489a691e7)) (q (w 0x2cfc26685090b86 0x2cfc28485c31676 0x237c3c444cd899a 0x141434a85c309da) (w 0x1e8c4088889167e 0x13343dd880f0192 0x170c59d44ed807a 0x2cfc276812d0a0a))) (q (q (w 0x2044444843f119a 0x3112276c03d099a 0x202c28582770266 0x1c5c3dd84ed0a06) (w 0x133601e8b3f099a 0x19aa276c03d11b9 0xf44c988c31486 0x13444dc85268cd7)) (q (w 0xee41df8c591972 0x141413b85c308c2 0x215e2668b3f0a0e 0x8f620a84a70479) (w 0x1434253cc5904ed 0x8f246fcb3f11bb 0x1404240423d880e 0x237c11e8b3a8903))))) (q (q (q (q (w 0x19ac3608800847b 0x1a542e189f307be 0x10fc42b8481047a 0x233211ec4cd167e) (w 0x204440785a110ae 0x8f601e843f047a 0x1c943cb80eb0a55 0x2cea280c03d0e02)) (q (w 0x142c59f827718b2 0x14242668b3f0b86 0x152451e423d847a 0x189435184cd8b22) (w 0x1694213864d0c3a 0x1eac3d9879b0726 0x215e01e87a30f42 0xf7c335885d1075))) (q (q (w 0xabc379485d934e 0x186c36689750296 0x1e2435688630422 0x4b442e88110f76) (w 0x141c13b839b1676 0x21c409546ad807a 0xf407184290c9a 0xf040dc852690bb)) (q (w 0x31c0a8885d046e 0x233c62f88e5015e 0x11841df86ad04be 0xf7c42b85071536) (w 0x251c2828695134e 0xe6c59d812d1816 0x2cfc11e843f0192 0x31842d28b088373)))) (q (q (q (w 0x20442d287ba846f 0x9dc11b81b88d5b 0x1c520dccb3f0a0e 0x290c38f42379486) (w 0xf421382370726 0x6e428384a690af 0x8f459f839b1676 0xe1e1c387a08373)) (q (w 0x1dea0c0c3d10301 0x1c54378878701d6 0x318448a80730f72 0x31f40f683c08737) (w 0x97c4c58c5f0082 0x52c1cd8a250a2e 0x143413b838715da 0x302c59f80c9087e))) (q (q (w 0x128c230812d0372 0x18146014041847a 0x1ab4286891104ee 0x20443dd88091016) (w 0x6e459f843f0082 0x1740cc4041825a 0x7b40b58205099e 0xdc402a841d0642)) (q (w 0xe1c62f8c99021a 0x23e429d855f0a1e 0x238a02ac9a707ea 0x52c379812b019a) (w 0x38c08b81810d9a 0x1aac43885cf18be 0x1eec404880b1222 0x1fc440887a30e2e)))))) (q (q (q (q (q (w 0x15242af853b00aa 0x4b402088f9134e 0x8f459f80c9087e 0x11b2020c03d0372) (w 0x163202acc0b0946 0x17665487fb0b46 0x17433585a315bd 0x332c42b861d0d46)) (q (w 0x139c2d1899880bb 0x17440888091016 0x23e44d3854907be 0x2cec020814f11ba) (w 0x2cfc21f81b900aa 0x140c020c03d047a 0x1b4c0bf86c280ab 0x7740868c5e80bb))) (q (q (w 0x1e6c5cd87b2819b 0x32406687a30e1a 0x138c285827718b2 0x15242af853b0a6e) (w 0x2cec1df805511f2 0xf7c1fa83b308c2 0x10428489a70b86 0x10659f823d1816)) (q (w 0x2d1a02acbf50165 0x24343d540cd982e 0x44c44b410d8f42 0x10409e80b3150e) (w 0xf421f88890a0e 0x6e60648c908303 0x302c5438123112d 0x6060208181047b)))) (q (q (q (w 0x17f411f89e70a7d 0x1acc0bf88af0b76 0x1db444c87891326 0x1cec21f880f0a0e) (w 0x201c3dd87a31022 0x60411e803d0d5a 0x10406485050d2a 0x1a5439d86ae8303)) (q (w 0x1ecc3d885a10a0a 0x32421f87a10f56 0x9de020818105fe 0x9da1c3c14718ad) (w 0x1e8a11ec041047a 0x32411e827785fe 0x82a0c0c0410302 0xf7c11ec45908ba))) (q (q (w 0x1eac3d987ad0c86 0xe6e444843f0f42 0x218c457861b1415 0x20e43e188351326) (w 0x24343ee874d102e 0x2a1c1b988c50956 0xf7c444843f091e 0x190c40e43b3807a)) (q (w 0x2d2c50343bf9032 0x1fec3c382130b92 0x20043dc87ff0ff2 0xecc11e43c1807a) (w 0xece4a28472847b 0x116428680b30226 0xf0425583bf007a 0x1434444843f0166))))) (q (q (q (q (w 0x116411e89f307be 0x1a7c4c34113807a 0x44e11e8113077f 0xe6a11ec0fd02c1) (w 0x60402080c90226 0x13041b581948227 0x82c6058537150e 0x65622c845d0696)) (q (w 0x1cfa105c1010479 0x44a11ec10101fa 0xe22089c041032a 0xf4426286cd0072) (w 0xc1c48c87430796 0x14343b682130606 0x201421f8a8706d6 0x202c40487bb1022))) (q (q (w 0x32408987f10f46 0x1eb201cc1810082 0x1e843d587b309da 0x32421f82ff0902) (w 0x9dc01c81810082 0x65401c80410192 0x10fc08640398082 0x191441a410d8902)) (q (w 0x164c2c8874d1072 0x22bc48683730336 0x1b046458a870eb6 0x15b409e8993118a) (w 0x120421f8303060e 0x1a5439d89f307be 0x27cc1ef810d007a 0x60401c86950e76)))) (q (q (q (w 0x2332086c0c90082 0x120401e8113887e 0x4360c0810d1022 0x1e843d5843f09d9) (w 0x6563d987ad0b46 0x8fc153823b159d 0x16ec29f85810afa 0x1e1c4cc86b30a92)) (q (w 0x7644aa423b807a 0x98439f823d0a1e 0x32a448a823b111e 0x1d5a11dc6951002) (w 0x10fc09184730706 0x8f601e8c0b150e 0x10645bf823f131d 0x1acc1ef85bb0a8e))) (q (q (w 0x8f441d8799121a 0x302c5438695087e 0x302c543823b007a 0xe408680c9032a) (w 0x8ee21f80410302 0x8f648a8b030f95 0x255413bc1d902b9 0x223c130850f023e)) (q (w 0x8f411d42618d2a 0x6546058a8704c2 0x60401c80c9021a 0x6040ca82ff0082) (w 0x44a01cc0c90082 0x20440c0880b0b46 0x142c01cc03d0072 0x44e01e81b9021b))))))) (q (q (q (q (q (q (w 0x1fea0c0c5030071 0x1f3439e88011416 0x186c4c988af0fe6 0x1cc01e848110c6) (w 0xac44a5419598c6 0xdcc21f81948373 0x2a142144195950e 0x11ec20a865307be)) (q (w 0x216424d836106ca 0x1f243c084af02fe 0x1ee43da87c50f82 0x230c32d81950e6a) (w 0x14a421f89930d66 0x2cc01e848109a6 0xe408681810a12 0x44c17f803d0082))) (q (q (w 0xbfc3df41958082 0x12bc0bf86b30372 0x20543c68771104a 0xe42848195103a) (w 0x1204020810d0226 0x15420c0c03d0302 0x2a1c4d5888f0416 0x97c28488f11132)) (q (w 0xe402084590302 0x305201cc10d0226 0xeca089c407081a 0x2cc60584590246) (w 0xf40208039021a 0x48e2858c908073 0x606416817f0f25 0x4343b684bb1665)))) (q (q (q (w 0xe44028041150e 0x1ec42d4890c8073 0x1e8c21f879b10fe 0x115c17783df0f56) (w 0x169c486404188b6 0x152086c5070f5a 0x4343d84055807a 0x10430380550776)) (q (w 0x10fc17787ab07be 0x228c22b845b0f46 0x16a43bd40418f4e 0x1adc21940558266) (w 0x187c33f832d0686 0x1eb425782130372 0x14243d4817f0a06 0x16a4158850b0166))) (q (q (w 0xf43cd877f0f62 0x11cc04982dc821b 0x24e2be8acf0706 0x1e9c451810d0ab6) (w 0xe43d0804108be 0x324592410d8192 0x181c01e850b0166 0xe44518041021a)) (q (w 0x10606487a10f4e 0x1bc2086c0c90245 0x182c0a58291016a 0x2fac470859f0d96) (w 0x225c0598505025a 0x65601e87870a0e 0xf428682850165 0x3b41c886288477))))) (q (q (q (q (w 0xf7c214842701de 0x60c2a484010a7a 0x33cc25781b90aea 0x230c11d86950fee) (w 0x1acc4c986250d32 0xdcc0ca87fb0b3e 0x14e465687871146 0x1ee43ff87150ff2)) (q (w 0x1f3439e87f50fe2 0xf401c843f0fe6 0x1efc2d4813c81db 0x1aca077c805104a) (w 0x8fc2a3413d807a 0x2cc03980ec832b 0x280211dc03d0a0e 0xf427942618b52))) (q (q (w 0x29c21a1c0ed05df 0x10642a3860b015e 0x10fc48683df0b3e 0x874479434b807a) (w 0x1bec35b86d506cb 0x4cc07584af00aa 0xd2c38f882b106a 0x20e21a5c6950562)) (q (w 0xe4601e87251402 0x1da41c8834b1105 0xf44cf434b887e 0xe6e06685468723) (w 0xca406885cb0c3d 0x17142d9802d014a 0x85c10d80710b5a 0x39407380670722)))) (q (q (q (w 0x200c37980b500aa 0x203c09982b10e82 0x1adc1b286cc805b 0xac409984af005a) (w 0x203c3dd88071016 0x1da4645834b0e2e 0x228c1b980ed0476 0xe421f834301de)) (q (w 0x1c2c5008790805b 0x3b421f802d0f12 0xb601e823b0ed2 0x2fac43a81b90c3d) (w 0x1563fb84af0f0e 0x6e4096867f12f5 0x12bc1098beb00aa 0x32b43c387fb0fee))) (q (q (w 0x2be43b487b90ffe 0x1424281850b0166 0x1c6a016c03d005a 0x117c01640558266) (w 0x181c5f8402d8072 0xb41808040814b 0xf44b8402d8072 0x2ce0d785e48083)) (q (w 0x228a068cba719c9 0x9cc247855b0126 0x1ec2016c039005a 0x1c343d087ab04c2) (w 0x1e8c21f803d0f36 0x24e01c845f0192 0x2e9c0da89450711 0x2bbc0618927060a)))))) (q (q (q (q (q (w 0x12a4250841d0e52 0x1a5434d88a306d6 0x44c01c83bf091e 0x48c049c093005a) (w 0x300a072c03d0192 0x1ee43fd812b10aa 0x85403980e7807a 0x38c05780c315de)) (q (w 0x142c270895511ca 0x140c3b483bf0a12 0xc2c01680e50126 0x228a049c03901ca) (w 0x2c42d387ad014a 0x32401e87b10f4e 0xc0401680930072 0x21fc049c0390126))) (q (q (w 0x29601e810d0072 0x2b741848bd90bc9 0x3244e780a48193 0xe401680930ab6) (w 0xe6057841a805b 0x146a016c04f0059 0x24e096847307b6 0xb44d385c316b5)) (q (w 0x32659a87fe814b 0x39610088fd0e95 0x572076ca7d150d 0x3be1528b2f018a) (w 0x10a2086c03d0255 0xf42164113807a 0x4ae01e83c88247 0x25fa0dcc03d10c9)))) (q (q (q (w 0xf443b4201807a 0x98601e859e8477 0x1ad21a1c03d1325 0xf41b4434b807a) (w 0xda601e89ae86cb 0x287a1b5c03d1319 0xf455b4389807a 0xeee01e89c08767)) (q (w 0x26721dfc03d10d5 0xf429543c1807a 0x100601e8bcc8793 0x3002213c03d13f1) (w 0xf460c4429807a 0x10ce01e8bfe885b 0x241a22ec03d09a9 0xf450344a1807a))) (q (q (w 0x129e01e8a1c8947 0x1772255c03d1591 0xf464b44bb807a 0x131601e85c88983) (w 0x30c226ac03d1889 0xf468244e1807a 0x13ce01e8d1489db 0x2c228bc03d191d)) (q (w 0xf445b40b1807a 0x14de01e88668a57 0x176203fc03d00fd 0x1984508403d807a) (w 0x53c63a45518b4a 0x246c052455f8ffa 0x148e29187788b1b 0x31d22cfc4c91455))))) (q (q (q (q (w 0x31e43bc45c587b6 0x342a2e5c5070b93 0x96467145cf8692 0x176662c847084b3) (w 0x141c2358b7d15dd 0x20042d287b88bbb 0x18764618a108c0b 0x18162838af90c09)) (q (w 0x173c6058b510af9 0x2ce41cd46298ab6 0x302c1c38b2307e2 0xf5c1aa8353069e) (w 0x18142638a41144e 0xe1e2e585dd0c52 0x24240bb82fd0221 0x167c605844d1236))) (q (q (w 0x18141c3802d1856 0xe1e2e585dd0c52 0x246c1cdc0730f9d 0x14a41e38c0b13ea) (w 0xf5e2838aef070e 0xd6429089db1711 0x140c6058b5308d6 0x24221ebc3d71152)) (q (w 0x216c2ca41118222 0x31642794521821a 0x32cc2d1875e8b2b 0x18a616b82d10b3f) (w 0x190e66585a315c1 0x3b2322c44b14f5 0x300c21e40ed889a 0xb045b685808ca7)))) (q (q (q (w 0x95e12b8bca8cc3 0x7640848aa90409 0x19fe56784ce8cd7 0x812355c0790db1) (w 0x4145de46ad83da 0xb5416789fc8d5f 0x11bc3038a868d67 0x1ad609687e71042)) (q (w 0x1bfc35a81350db1 0x4c4391434d869a 0xf6c36c846f150e 0x1f9c41088970732) (w 0x119435146b5825a 0x148a38bc5930d83 0xcdc1198741844a 0xa0406d474b825a))) (q (q (w 0xcdc0f6874b13fa 0x16a140c34d025a 0xbc319864b183a 0x43c06c80a30c76) (w 0x246c2078407101a 0x4c436c83d9044e 0xc443d782670e46 0x208417e81ef03d6)) (q (w 0x16e21f812d0fce 0x28e110822d0a45 0x169c237805b08e5 0xb6416786b31086) (w 0xd340968281058a 0x1aca02dc6b5107a 0x1aaa051c34d0146 0x7bc18887230262))))))))) (q (q (q (q (q (q (q (q (w 0x4b435980d50146 0x172202dc05b069a 0xc8c39181311616 0x28e096805b066e) (w 0x4fc186874113f9 0x16c19b81ed0146 0xd3409687e71042 0x16c09c87c680b7)) (q (w 0x4fc39140a38db2 0x1f1c3f388210266 0x186a051c0a300b6 0x4dc37f40d588ca) (w 0x16e02d87c70146 0x2efa051c1c706d1 0x4d4375410f84ba 0x41c04d8b2c83df))) (q (q (w 0xb1628587c28503 0xa840c8825d02b5 0x152c3e542cf8546 0x2a9c0b58198869b) (w 0x3ac4464199954a 0x11e441c452381f6 0x1aae4b681228c67 0x1f1a11ec6050479)) (q (w 0x244a302c83d0b56 0x2c5a169c2db05a6 0x9ec16dccb30b56 0x1c842d5870e8d67) (w 0x1eec2d5880a8d6b 0x1d2e3258b568e83 0x1a260bf824b0d11 0x20b2233c9b508cd)))) (q (q (q (w 0x1fea3abc7c10b56 0x11ba3b6c7b90b56 0x2bba3b8c45f028a 0x14bc0398479058a) (w 0x3ac08986470d16 0x230c038837a858b 0x1064057810d0ba6 0x1524162877987be)) (q (w 0xdfc075812d0afa 0x1ad430284730eae 0xdcc53d8a7d14a6 0x228c22b845f005a) (w 0x1edc3df823d087e 0x1da421287350f7a 0x2c9c28487c2858b 0xdc408685d51122))) (q (q (w 0x26cc057836106fa 0x11ac1e58419082a 0x3ac162846f025a 0x1efc113884e8bab) (w 0xb143bdc46b0f6e 0x109428485368f5f 0x2bc252841c884b 0x10943268871021a)) (q (w 0x1ebc2b2838d0afa 0x8f407585d507be 0xb14237812d0ed2 0x1ad40a2884e884b) (w 0xb16162846f084a 0x1624162888b0ef5 0x258c3594425847a 0x10942b28b1d0b02))))) (q (q (q (q (w 0xb142c4888b0ed2 0x16ac56f42c5847a 0x13e416d4425858a 0x8f42cd83e104f6) (w 0x15942c089630ed2 0x8f41ec83d5044e 0x11ac40e87e30ed2 0xb6e16285ab084a)) (q (w 0x1de2212c0ad01b1 0xdcc21f881b0ea2 0x11cc09686050e82 0x2074451802d14f6) (w 0x16ac22584110fc6 0x8f416d845f058a 0x2bbc2858834894b 0x14bc039847909f3))) (q (q (w 0x129408986470d16 0x117c3a0843f0822 0x152453e87570c0a 0xb4529837f0afa) (w 0x1f8c45184570896 0x1da416285ab103a 0x30fa089c23d05b6 0x140c3ef42c5912e)) (q (w 0x44e384811285b7 0x2d4a252c9ed0a4d 0x8f43fa87cf0fb6 0x268c089876d0a72) (w 0x14e42358b530aca 0x44c3b687cf0fea 0x141c3b6452f847a 0xc243d045658226)))) (q (q (q (w 0x159c27d8be90bab 0x231c2be82a7035e 0x1fcc3c3856515de 0x1ee42d585a90f9a) (w 0x228c2638469094a 0xe1c29785030ff2 0x1fd43e782c50a72 0x44c3fb823d0eda)) (q (w 0xb34118815089f7 0x2274522858517d2 0x11a4252845f09f6 0x1f3c45184c7058a) (w 0x1db429c852f0fea 0x1db4282823d0226 0x119453941138226 0x13b429087a28463))) (q (q (w 0x11a606a8328847b 0xc6437887150276 0x2fa42c082a7059a 0x12aa252c89d19a6) (w 0xea4525820d02f6 0x19b40e38b5d09ba 0x141c3b5417b8686 0x11e4298824502f6)) (q (w 0x4f434585030ff2 0x78c39e85110b12 0x15242ad87fd0baa 0x334c5f487f7094a) (w 0x141408987b9113a 0x14c4345813c82f7 0x8ec1b0803883c7 0x160425682a70932)))))) (q (q (q (q (q (w 0xf7c09e865b0afa 0x92c29885350a92 0x1e1c09e868b0fee 0xe6089850502f6) (w 0x304c194813b0de1 0x1c542648587054e 0xc14184830b17d2 0x1614453841a894b)) (q (w 0x126c1df84ad06c2 0x1fdc283876b17d6 0xf7c09e865b0b76 0x141408985490782) (w 0x12943fe817b0f0e 0x186c3fe80390f42 0xe608987b908ca 0x304c050830904c9))) (q (q (w 0xcd429e853f17ca 0x9960bd85e50ab6 0x9943fe84790071 0x14143fb84d30d2a) (w 0xe428187f88073 0x99622187068073 0x129a19ac5a31001 0x1b042c7441b8886)) (q (w 0x129e0998714894b 0x8c2264c3070652 0x2b1c1a144ed8426 0xf2607583c889f7) (w 0x11ba26dc4db0695 0x35a290c897150e 0x2b201ac035017e 0xd5421240d7881e)))) (q (q (q (w 0x14be481834a884b 0x129627385a30949 0x28413445398a92 0x315435b88a28acb) (w 0x13b62d584ec8acf 0x14822c3c11308c9 0xa2425e45218282 0x175631f863a8b53)) (q (w 0x25d226dc39309b5 0x2ce466140d581aa 0xe4c091460584b6 0x1ace0a78a8c8c8f) (w 0x1f0235ac91b08dd 0x70c47546c193a6 0xdac17680470032 0x18c2383c3430c1e))) (q (q (w 0x9a21e6c3cf079a 0x44a134c3f307e2 0x163423543cf92ae 0x1d0609983288e13) (w 0x62418283091965 0x32cc13d82a08eaf 0x1da60c4881d1752 0x4cc15082a701a9)) (q (w 0x44c3ab884105e6 0xc1c39082fd0f8a 0x279450c40d58ed2 0xca415382a1047e) (w 0x4f4130868b0c4a 0x1db609987208ed7 0x3544aa850b0ed6 0x7ac18381130f8a))))) (q (q (q (q (w 0x1d5c0c9876905fa 0x44c163848081ab 0x3f408086388327 0x1da606a82a28eaf) (w 0x1f140898aaf064d 0x1dac16380b08ed7 0x1dae15384650c36 0x1dac08983010325)) (q (w 0x1dae18084808327 0x1de606a89dd0162 0x1da440e8b491751 0x4f43458a190612) (w 0x3544a6850d0a16 0x1dee3bc8113047e 0x44c09b8aaf0461 0x1bf415387790f8a))) (q (q (w 0xb2c65981d1059a 0x35412a87690ef6 0x3ba06ac0d5054a 0xa643f1820503b2) (w 0x32cc0d780d5052e 0x7440c9476984f6 0x64e06a82990ed2 0x4cc1b54299853e)) (q (w 0x32ca3b4c1130f8a 0x1c843b482fb05fa 0xa640c481910eae 0x35405782f901c6) (w 0x1fe3b5807e8533 0x19bc59682070cd5 0x1c843b481330822 0x14d450c83df0616)))) (q (q (q (w 0x354057813d0d16 0x142c41a882d08f2 0x1fc3e28113107a 0x97c179823f0a1a) (w 0x31c555407f8532 0x1fc0ec8203053e 0x1fe0c980d50fc6 0x35406280c70c71)) (q (w 0x1d5e14185808533 0x202a3b4c1130685 0x2ebc390826b1422 0x1da418082ff1082) (w 0x14c434688ed0c96 0x20b4285883508f2 0x95411f883d0532 0x2b442a487fb053e))) (q (q (w 0x15fa135c1930e52 0x764286826b178e 0x9ae0c9807f0532 0x207413586ad1751) (w 0x64c14f829903b2 0x210430e85d284d7 0x32cc0998309021a 0x40440582830e42)) (q (w 0x19ac2c0883501c6 0x2bc28587fb05f2 0xa640ec807f0326 0x9ac0c480d50536) (w 0x1d5c65940d58f8a 0x64c06a81ed0533 0x356135818900fe 0x62406a82fd0531))))))) (q (q (q (q (q (q (w 0x1fe0c9807f04d6 0x1e6a06ac52f09b9 0x32220c9c7b10562 0x3ec3d6426b85f6) (w 0x1a7c21b42999016 0x14be4de82608537 0x7f21b4c24b06d1 0xacc36d457f8426)) (q (w 0x336419b461d8d76 0x135c3ee468d858e 0x155a34fc33d0682 0x1a8c38b858f0806) (w 0x4a4175455788ca 0x8ec6118c6c8253 0x1704120812906d6 0x4a6191811304c2))) (q (q (w 0x1ab619181130cdd 0x168441e83871085 0xddc1b347178b46 0x1de605a803c8ed7) (w 0x78a3bdc14108dd 0x13c0af41e388f2 0x1cc395415f84ba 0x2e0a395c73f0a1a)) (q (w 0x31ec3bb43b7876e 0x148c3dd477780fe 0x57e063815e8f5f 0x954184889d0eb5) (w 0x269a3edc29711b2 0x3c2c08baf098e 0x9543ed84bf0b0a 0x12fe0af829704be)))) (q (q (q (w 0x19ac0f689350eb5 0xa5c46c815f04aa 0x19ae20483f8898f 0x1614335850d16e5) (w 0xa5c12f84c70b02 0x2bbc12e815f001e 0x1fec4d48800898f 0x29943f8466b80e6)) (q (w 0x1c5440080eb1952 0x1ee23edc10d00e6 0x186c03987fb1806 0x2bc33587db0ba2) (w 0x1cc58387fa8cd7 0x19ae2c08baf0cd6 0x16023edc05108d5 0xe7c53f47df95a2))) (q (q (w 0x200e096846e873f 0x215e14b825f0fbe 0x215c0cb81130cd5 0x1f7c12a85810ad2) (w 0xa5c0af84bf098e 0x53c3ed425584be 0x15a41ac82550d1a 0xa5c25f87df0b02)) (q (w 0xe7c287425584be 0x161451284cb06be 0x199c65185810b2e 0x131c0f982f104aa) (w 0x3c14b825f11b2 0x320a0afc4bf02be 0x9562b782c7158a 0x2ce0d380b316ed))))) (q (q (q (q (w 0x2bc150823f084d 0x6a413d8912873f 0x131e1668584897f 0x132e0a78229066d) (w 0xdd61ba83790a31 0xa8417e81891751 0x12943fc45698546 0xc4c28587fb1002)) (q (w 0x6242a4827919c6 0x15bc15182a10b02 0x160213cc0b1058e 0x200428587f90a72) (w 0x1fec05882c70626 0x16041418be88a73 0x14e405882c70312 0x23643308b108ccf))) (q (q (w 0x2d8c04c87cf058e 0x51c18f46618162 0xcdc6248cdf0bca 0xb1c29c86670cc2) (w 0x2eb213cc2790162 0xc7e5b2833703da 0xcdc66f81ed04b1 0x2d8c163856f16ca)) (q (w 0x9d40f68ce284b3 0xb1c2b7833716ca 0x9e613c8b048a73 0x2fa4330c283139d) (w 0x53c19b8b6503da 0x9e605882c704f2 0x20040a7830f063d 0xb1c46c87fb0b46)))) (q (q (q (w 0xb1c5b182a1004e 0x169c5ca402784f2 0xc3c189831f9966 0x12040a78b650ccf) (w 0x9c0a785388cd7 0x2c12013c2790cd6 0x9c15185398312 0x9c29c47db8586)) (q (w 0x2bfc39c8200804f 0x4b418a87a10e2a 0x8fc50d81b3066e 0x2bc0138b6316ee) (w 0x9e161816d0fb6 0x9c0d9c3350ff5 0x9e13c88a504f2 0xb0e189830f17d1))) (q (q (w 0x9e13c81b3004e 0x9e663885a117ed 0xcd65ca85a10ebd 0xb0a38bc7171089) (w 0x33e01380cf112a 0x2c4161c5a10ffd 0x2ff41178be88e73 0x31641638895066e)) (q (w 0x9c06788010e72 0xe7c1b540cf95de 0x9c28380ce873f 0x33e17d8bac804f) (w 0x57c14f81890322 0xb1c46c82fd0ad2 0x1f6e45280b08ad3 0x2ba22b4c0270ad2)))))) (q (q (q (q (q (w 0xa8a3efcbf70b4e 0xb1c5b1815f82be 0x53c2b48b0490af 0x15a601387db0d1a) (w 0xbf45e18bd1019d 0x9c16388d910ae 0xc0440087390ad2 0x15ec2b64027804e)) (q (w 0x7c418481ed0a4e 0x97c29f816b1396 0x15b42cb8526819f 0x14fc0d782cb036e) (w 0x165c27f8b5282d7 0x1ca423181ad0a4e 0x140c0678be902d6 0x14fc28385050c0a))) (q (q (w 0x97c59c895f128e 0x2532067c7cf0fea 0x43a014c02b0052 0x2a143f8402b83d6) (w 0x1cf43e6810d17ba 0x2e9c45a416b815e 0x97c4aa81eb097e 0x25aa0dbc27b0352)) (q (w 0x12fe0ae8161068e 0x26c01581df12d5 0xa92015c00b021e 0x26e12f82a1036e) (w 0x27434d84a90ad5 0x1401582a50136 0xc4c1402b84be 0x1a6c254893919f2)))) (q (q (q (w 0xa9415081a90692 0x138c287400384be 0xa6014841c821f 0x1ee44008b9b0e29) (w 0x40408483090fe2 0x9c014815b175a 0xa940d4809b0056 0x15244b583df068e)) (q (w 0xc29f827f092a 0x2f02001c25f0542 0x1fc42648c9d054e 0x174c2e8841b0c36) (w 0x1c544008133021a 0x317c07181130f72 0x5c4184825f060e 0x2352014c0af004e))) (q (q (w 0x31242e78b210bce 0x2bba0dbc16d0506 0x39e089869b01ce 0x12542cb86a7021d) (w 0xc8410a80e70a7e 0x2bc013810100ae 0x97c0db80cf0052 0xc06182f501c6)) (q (w 0x143a02bc02b0e7e 0x255425f899103b2 0x15e067802b00ae 0x6f40b585e9030d) (w 0x43403780e312aa 0x186c09b85d10be2 0xa9c16483270de2 0x84c0cd818f0e52))))) (q (q (q (q (w 0x1fec3dc8be90e7e 0x15c24b850d15de 0x9c0898287036e 0xa4057802b04be) (w 0xc06380cf0006 0x1f040f187c68007 0x1f2014c1130f86 0x57c14f40338066)) (q (w 0x33e0c682cb00af 0x1b1a073c3e91135 0x43e28d870f0262 0xe20afc55b0a79) (w 0x16540894039878e 0x61e335811282d7 0x15e20c6c3590ac1 0x16ac601418f800a))) (q (q (w 0x77e3148112836f 0x1a720f1c3d70225 0x2c140427f8886 0x96634682588503) (w 0x271a141c04f134d 0x13c5b942c99816 0xf5e1aa846c8693 0x17b220dc3550b85)) (q (w 0xe14212446d82aa 0x29602780a4884b 0x29da25fc5ab0ca5 0x44c41444c99816) (w 0x166605805889c7 0xcaa27fc04f0b19 0x1202191c3230226 0x44c29541df83be)))) (q (q (q (w 0xf5e1ae83d68a1f 0x1a521a8c3510835 0x424085441b8986 0x130e0a3846e8217) (w 0x146e36d85a70dad 0x124c410802d0b35 0x13cc28d452b892a 0x158428381868ac3)) (q (w 0x9c039806715de 0x15860338602830f 0x1eca058c1870161 0x1c820c3c7b10b42) (w 0x1ec22b4c7250b4e 0x2ca2b5c7ad0b4e 0x2ce0b680b1058e 0x2c20c4c18915dd))) (q (q (w 0xc3c059825584aa 0x17945bb40b3866e 0x14e4058830f058e 0x28342b04539829e) (w 0xb1c013814f0a72 0x185418985398162 0xb1c0594579804e 0x1d5c45040b38162)) (q (w 0x15e42bdc3cf0166 0x15e62d180b1058e 0x15e434683010c29 0x45405880270b46) (w 0x1a342bd43ab8756 0x2c416381150756 0x1c9c2d18720822b 0x2cc12a830d0757)))))))) (q (q (q (q (q (q (w 0x1a3419b83cf034e 0x15e608a80b1058e 0x9c0a7814709f9 0x2ca27ec579022a) (w 0x13f442b83130a72 0x168c65540b38162 0x2d9c577853995ce 0xeac0a38259004e)) (q (w 0x2c427e81150166 0x9641e7825484b3 0x2cc1d58147061a 0x2ce05882c7022a) (w 0xcdc0f6866104a9 0x2c448e80b1058e 0x9660338026822b 0x96435e80e9073d))) (q (q (w 0x4b40a78147058e 0x2b8c05880b3022a 0x9e08a814f004e 0x2ce17e82fb04a9) (w 0x15c05981ad137d 0x9e05882c7004e 0x9a059c14f14b5 0x2cc58241158a0e)) (q (w 0x2c401382c7022a 0x242408f88a8804f 0x33b424140b18222 0x1ba415d87b08167) (w 0x1fc407d87a0822b 0x6b607d8646823f 0x9561fa82630a8d 0x20020d3c1a713a9)))) (q (q (q (w 0x1cc64687f10982 0xb1e5b5881084b3 0x277a0c9c1930efd 0xac44ba41f183e2) (w 0x198a1fac80f079f 0xec04744838bc2 0x23e1d08a628077 0x2aac04b81610a8d)) (q (w 0x26cc1d08419086e 0x11b204bc2bf07e2 0xba402582bf83ca 0x9c3b4404b85d6) (w 0x39612580e489fb 0x193a166c2cd0b01 0x2400780130b3a 0x8fc2a288208af3))) (q (q (w 0x10421384e107be 0xc0454785a70f4e 0x1bdc3df80271126 0x207409780eb0266) (w 0x12540b9871b100a 0x10fc0ba848f02de 0x159a2a2c44b08be 0xc3c189854302ee)) (q (w 0x2f8411387528af7 0xc4c187857b0dde 0x15ee22b82290996 0x4bc2bd87b71a41) (w 0x15ee2a284570266 0x15ec2c6c7131a41 0x15162a2845708be 0xc3c30181311961))))) (q (q (q (q (w 0x260408783130a86 0x228a2a2c45f0a8a 0x5b40b782d50076 0x2c1201dc45708be) (w 0x1494267416d8a8a 0x316408942d58706 0x14961bf8a52899f 0x9f606f827d01b1)) (q (w 0x1c322a2c56117d1 0x228a2bdc0eb01f6 0x228a2cac7b70f7e 0x165e22f871b0e26) (w 0x15ee5f6857b0f45 0x2022ceca9502ed 0x258a040c23312b6 0x71c25d45ab8ab6))) (q (q (w 0x174c30788fe8b87 0x1bcc15787ba8b9f 0x1e603c8b048bc3 0x3422f3cca10f11) (w 0x2bc436c45e98b56 0x135a2f6c7c7107a 0x1f0c1c9834b1206 0x225a2f8c1130f76)) (q (w 0x9c3874605829a 0x18a615982bb0e16 0x1b7a323c9ad0f71 0xeb426b46298c52) (w 0x67424d43a5874a 0x9ec068419d834a 0x3462f285ab1816 0x1ea20d2c3eb0831)))) (q (q (q (w 0x1e4213dc7ab08f2 0x71c43943ad967a 0x194e43e8a288b57 0x342330c6b71235) (w 0x14840f740d183e2 0x7be3df87b70d8e 0x1aec36486d10a41 0x7bc09b813903e3)) (q (w 0x19ae07d812283df 0x1c02346c4e71065 0x215442d469d826e 0x143b1472992ea) (w 0x102c0908a668e73 0x8c06f80dd0832 0x8e06182a30a0e 0x193a02ac0550f7d))) (q (q (w 0x1c9206ec7370266 0x87433741218802 0x53435e870f0817 0x2d142d3812d0296) (w 0x31ca327c7250242 0xd9438a4753829e 0x1d8431b8631074e 0x1d4c387820f149e)) (q (w 0x1c443828719050e 0x108431d863f0c36 0x119434b8bb70846 0x11bc096854b0b4e) (w 0x10fc36f846b0796 0x193c31481b90242 0xca438741b98e4a 0x4b40dc870b004e)))))) (q (q (q (q (q (w 0x186c327862908de 0x10fc39285a708ca 0x1e0c38341218242 0x554042828b0f16) (w 0x109c1b5821904de 0x169432e84690976 0x1b5410e87c28373 0x8661ce8282841f)) (q (w 0xd963b086930aad 0x203a1cec1451849 0x2343ff83a7835a 0x9bc0d082511562) (w 0xcac19481c3047e 0x230c30d82ed05d6 0x208c2e985d10c1e 0x1f2408982871086))) (q (q (w 0x23641c80270d2a 0x192c1ef83f1074d 0x44c3ff86230832 0x2bc41c80270f92) (w 0x236294808d021a 0x91412781a10e0d 0x210c213866f08d2 0x208c3f48759011a)) (q (w 0x20e401387c90226 0x25843be89f2811b 0x3ec392880f07e2 0x1a5404680e301d2) (w 0x94644b86b4811b 0xe9e19b81b50779 0x48a120c06f0481 0x192c07a836b010e)))) (q (q (q (w 0x142c2e440f58c76 0x108e28685c88843 0x1d84252827108d1 0x16962e5883c8aaf) (w 0x193e3f38821187d 0x244435ac5071079 0x1194351846f087e 0x157c32788450e2e)) (q (w 0x1a022afc8370b92 0xfec27782b1055a 0x29e42c8859308d2 0x11bc4a7843f06be) (w 0x1f9c410881f0eaa 0x186c3e3883700b6 0x157c08984650d46 0x193c61f88448c9f))) (q (q (w 0x1bfa327c7e71042 0x119430d814b180a 0x44c3e3864f18ee 0xabc234455f8abe) (w 0x157c02d86b70dfe 0x1a0622f877a8c9f 0x16c327840b0db1 0x181c63b440b8b4a)) (q (w 0x102e20587c70abe 0x31da2d2c14d08e5 0x25f43fe464f87b2 0x1c461e485d31186) (w 0x20dc388843f08d5 0x169437f81470e46 0x169466a880c8b4b 0x193c38b811308e6))))) (q (q (q (w 0x102e210840b0abe 0x44c3e3805b0cdd 0x10862058795004e 0x87436c838d044d) (w 0x108c3f388210842 0x102c3ca80270f8e 0xaec234455f8a22 0x2e442f685670dfe)) (q (w 0x2084288855f1086 0x19ec3e3805b0fce 0x1e54013811308ca 0x157e21187fd0816) (w 0x1ff42af85c51079 0x44c02d84688abf 0x102c3ca80270f8e 0x17b42b386fe8b4b))) (q (q (w 0x1f9c41084af0576 0x9c3e38423105e 0x14443fe840b0f2a 0x228c22585248b8b) (w 0x210c651846b0b0a 0x20842d282a70b8a 0x119433d855f0fce 0x102c3ca80270226)) (q (w 0x2442292c5c90d6a 0x1494422846b087e 0x20f408984650d46 0x102c3ca80270b96) (w 0x157e2e4850b106e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,193138595101796551330933850118),(1,133603213631566),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1085493966383014041),(19,1581239),(20,73148646198845036336513074),(21,133603213631635),(22,16309264602),(25,7674750854955030118535),(26,6752269527285920596103),(28,139104932995150),(29,76472712425310316846645401),(30,576510784042172438),(32,576511335945879578),(37,6368939089060275454118814315561000),(39,195),(40,76171514204273410609610896),(42,125906967560225),(43,1121499123901980838),(44,76171514204273412019036360),(45,16241279009),(46,8486322008206566809616),(47,111611974123661),(52,126450682683409),(58,837768498281513018),(60,792729202667389064),(61,1269907),(63,1080966727188471920),(64,524949448326766583789735116945),(70,614091710363202360096061874208),(71,1094503916765421707),(72,128657626194130),(73,132501620662305),(75,1094503916833038530),(77,1094477526070411414),(78,133605830647955),(81,4722848400468722704410),(82,126458670039240),(85,954879131560116373),(88,14698438842),(89,104581381609640745281486940),(93,14462490561363849658374),(100,1135043461780512846),(102,115460936196248),(103,1121499123834757255),(104,139104933011676),(106,576519582752784426),(107,995394484165582994),(110,7084252366119948566561),(114,37783396492986988307603485),(115,8634067138824910766274),(118,8929264588548503781533),(119,58639654561377445085495434),(122,576510785048805395),(133,986391134678147211),(134,157232310468630),(135,105563586428961),(136,120409610993820),(137,1572993),(138,9150422813657874776121),(143,119859250315291),(144,9150287690829002579996),(145,1558295504352788506),(146,14832279698),(148,136123914217843328727649065152280560484358),(149,1504246261309063238),(158,3440768),(159,1026927378205712529),(161,8929061902373466005673),(169,2089335797133173826439968242941962),(173,873790146729820294),(174,873792345753075846),(175,1139547611231699154),(176,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873793445264703622),(180,102816686727315),(181,16174555265),(182,9335133486714375503905),(187,107214464712872),(189,9335174030108285919310),(190,13208413748962376736809),(192,8855473083357954695207),(194,14462490573459618586630),(195,1135043458022514746),(196,100616656707630),(197,788223404620783751),(198,1139544312495554773),(199,1035930730914758803),(201,9150449853955188408377),(202,133605831098419),(203,16107872413),(204,623979814954594244131797827718),(206,1612345298024603689),(207,7302553858654636807934968194465862),(210,16309198998),(211,100617193595030),(213,5111711971772808855189187672096916),(214,12765628834200420999227),(216,12953395353),(217,138554572283982),(219,1441214007527989280),(220,450647957179637375412354629649),(221,14698340499),(228,2170465435547780508135207559380998),(229,13355924648406880313355),(230,163425616307353245215308726278),(231,10994736874783114616842),(233,115462211027079),(235,8966158076695788814540),(239,1135039059909247105),(240,1053944578930204810),(241,136905372688513),(247,1085473073849827361),(248,1085453831522942992),(250,777520040665255826518918438959),(256,1288061931168702486),(261,1022419930287661190),(263,8633940996796946661425),(266,105563586494497),(268,15436759249),(275,1026937277300359313),(280,576496490189815840),(283,12765849529274463830094),(285,576491542320398358),(286,10552519497145680920598),(288,2028404386284037923464322662858762),(296,1085492869220286624),(297,282270278373146871828672757766),(298,133605830910099),(299,101167352160403),(300,9298140900127324626976),(304,3539072),(306,8965694149300729634845),(307,1089973376620331187),(308,986404329086156979),(309,68916815367747544286560412),(313,1139547611231699126),(315,7158178969948368552070),(316,1135043455203942447),(317,8634112156672665083962),(318,815239503753166984),(319,37782879876059936313393181),(320,1053962721878532243),(321,15436759240),(322,11806492730053185962031),(327,1859630),(332,1080983769819512859),(333,1117027412460847258),(334,828762947891413043),(346,11806492703664101392409),(350,1414232548045340722),(351,262473513392673069347169959946),(353,136348099911758),(354,1139543212178292896),(355,9298212975317508284491),(356,1135044011537268957),(358,136905573720217),(359,58639802162356030840946826),(361,9187505471138766872729),(362,1049465171041722536),(365,16174833770),(366,1121530459848974488),(367,9150449853405433594033),(370,7505387856700126030729720984199195),(375,1892431),(399,9150666023438097121409),(401,175926222913568),(410,9298276004824792498305),(417,3408000),(420,15638249682),(421,3473536),(422,9298023770806375309376),(424,15436849365),(434,174245343485126069527058789795625162907682),(435,1468216364308684806),(436,4722884429266077171738),(437,70370891874326),(438,114857250860134581490384954),(439,7748465776955439112338),(440,126457260597382),(442,13577380161132188737607),(445,57491443542417847953778846112267059206),(451,136905371951218),(452,7708172398800220013494626989596701),(454,1139547611030405333),(456,544971292731113504),(458,157783878352922),(460,1703969),(461,1597487),(462,125357345972369),(463,6789226048229627658266),(465,128656887865482),(466,1630361895557537869),(467,477898054246660987459260784778),(469,1135039057962737692),(470,8634112154473641828406),(473,562985691509047338),(475,111611974221965),(477,563012083009781840),(478,53199082463666751790989448),(479,4722884455657577693222),(480,576524531696156754),(481,133603750527158),(482,1135040710250332316),(483,139104932995265),(484,1288079524898250777),(486,123314603015258981840576578),(487,11806479223652350353440),(489,1135044011537178808),(491,1121529913986040021),(496,5132066196407620016681475903127746),(499,1522279351851835410),(506,792356586586802898517442879520),(507,119858445549658),(508,1089990970819895442),(512,68727597850716),(517,16241279031),(520,1080983767806246939),(521,64078972100324597892792456),(525,1121524965713928361),(527,1925166),(528,16241279024),(529,16242237554),(530,517519691585273118271856623762),(531,70372704010266),(532,1288061932712206361),(533,8154420235271450837128),(534,4612194984014454849553),(535,4243016880121228509206),(537,28455182449),(541,986403777450582091),(542,1892398),(553,136904768495797),(558,7708172342585058639872490431930394),(561,8486331036855090684078),(562,3383424),(563,1116998272919207993),(564,70373106712608),(566,262473513392659557448776220682),(573,194621209395299),(575,1117027414004367540),(576,138555110064257),(577,2957639),(592,576519580135342127),(593,563012083009585200),(594,68727262290027),(595,85767141990433),(597,576487143736950822),(601,1094501167986704578),(604,172627285393437),(605,70372703944730),(606,891425031574052344718489354278),(607,1441278881935400992),(608,4612095881731566329888),(609,14765531293),(610,4464621008333423632416),(611,136904768413849),(612,76171514204273412018962632),(613,106115221545105),(614,940931153109513257442622316576),(615,10805583919),(616,74962293209714411527602344),(618,62126769430560),(621,4722852930459380867114),(623,15906463915),(624,576523978181894170),(625,74960485185570012660121622),(630,508942495779250208),(632,1026935624744222865),(633,1974318),(634,277331515939561726010775109666),(635,13429788193594314162220),(636,131948912394286),(637,576524531696025650),(638,3408055),(639,126459139825864),(640,86447346507247450219020379),(647,73148646198845033249505318),(651,6862891427333721554966),(653,1117024658647949328),(654,83572548034584),(656,1085492867542261913),(657,864759304283488283),(658,16980525170),(661,139103590629490),(663,576490992228941846),(667,104580717454782197068726298),(668,9298239956233677824047),(673,869290946692645017),(674,98967590600848),(680,4612167953620597743645),(681,106115355648058),(683,67959377742452257339824210677961343008),(684,13724936103172250435636),(687,16242049138),(688,810742502202146895),(689,1139544311555612853),(690,1089987120515678387),(691,1139536063070675089),(692,1117024659453255708),(693,1117024661466521658),(694,9298276039463032750258),(699,65893320006381429019901974),(700,107212853870625),(701,119859250954267),(703,11142342363015744405542),(705,1558296054712647739),(707,3383488),(710,8412670148703958474780),(714,1139532215182950464),(715,139103053611036),(718,7195099482442398113937),(719,9298239976027773534337),(724,59822521210098784730594229708680224808),(725,91277847448039477437923375),(726,14351864145614343323654),(727,563012080190742560),(728,14499438098204019736582),(729,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,3449143),(734,37783101309046965024325649),(735,3514655),(736,3547451),(737,576519580135317530),(739,13208386729564038815782),(740,16241770610),(741,16242319474),(743,1292596318933803034),(744,3383583),(746,2744448),(747,995396683457306760),(748,120960239280175),(749,14499591230488700059682),(750,1974492),(751,14794739135668052885538),(752,8043645190834743615543),(753,247605539200129040543652315146),(754,139104933011640),(755,981886985562406939),(756,9335174031210213441708),(757,130306826453197),(760,70730204092622452745166912),(762,2941231),(763,3481903),(764,3547439),(766,11437526296992653131814),(767,12886081600),(768,1121502421430042769),(769,810742502202146832),(770,132504641609881),(771,13490462865),(772,2066283055127843782678),(773,3547447),(774,455617247536043656621444169760),(775,3416379),(778,1135013219774988367),(779,132505379938498),(780,80273610948675),(782,9150269686871960772624),(785,1059731987519132603201649639450),(786,3547457),(787,14647165200672710262850),(788,702645112874147868),(789,1121502421832769696),(790,623996742166607659126263726214),(791,1035908187906162790),(792,15052993570294320398402),(793,9150638968851158327395),(796,1080944184179867760),(797,3506304),(798,8929174493463661822102),(799,3514703),(801,138554572406913),(802,1139543761464467657),(803,105563317452833),(805,3514715),(808,1058466323049701515),(809,601709890642776143012215996550),(811,3383655),(813,3449191),(814,68723839205408),(816,8412710713538748031121),(818,1116972981198831736),(819,9335169525958969720961),(821,1558295504352788539),(822,3416427),(823,70373106647072),(824,12359881541468409315402),(827,33067857343278268256500813882572209388418291269666),(828,1053922586415644778),(830,13651153631026661179442),(831,1080992019109970070),(832,16979828889),(833,1117024664419311718),(834,109412398870107956041179215),(835,3394610777814538207261),(836,2353044271366085089298874074783786),(837,3449203),(838,9298194903193631940710),(842,15705358563),(844,3449209),(845,1859759),(846,1116976278525190177),(847,199027308986435),(848,1441220604597829680),(850,68727060914268),(851,626471110534501579180253347979),(852,107215268880409),(853,1292583126337929242),(854,4362469408),(855,68916852234211894783967389),(856,136905573933257),(857,869294794445807670),(859,13490135185),(860,136904768422005),(863,128652524994639),(864,886434588447054839993682411584),(881,684627416971264024),(899,174242352316368502826975080877633447346194),(900,1035953272581062850),(916,37782289463144991978422294),(917,127003392032902),(919,819735405792378934),(921,599232499111769452597506064552),(923,864771402066083904),(924,8929061901823173116039),(925,133605831188693),(927,80273610948686),(928,1441222253865271325),(929,981883686357368922),(931,64080595611984007657504902),(933,15827788350986566361114),(935,102266997989527),(941,1026919683100868776),(943,1135006073687965820),(944,123616834470152191827386402),(946,12886327360),(948,3408064),(949,1468222412025290758),(950,1080949679992610849),(951,105562780581921),(952,16979828881),(953,1121528811319795872),(954,1950121864529895450),(955,131953946189936),(956,4722776342875020197913),(957,14765236377),(983,981890280205058075),(1007,1117024658647949359),(1025,1802273),(1060,16309248198),(1061,133606300934298),(1062,196819561537603),(1063,105562780590144),(1064,13490462767),(1065,126453501706287),(1066,2629919),(1068,13208413754460270542886),(1069,1288079525166710806),(1071,13872496542763753201752),(1072,1035947773545725979),(1076,3481959),(1078,1666466566462398514),(1079,720662262310920328),(1080,3547423),(1081,11142297321521979711530),(1084,2028404384168011874736454016098322),(1085,9335169515515353694236),(1088,8929260079446553149574),(1090,14027399318),(1091,1080959577744744497),(1096,3481935),(1099,16174882976),(1103,76171477310752275358351477),(1105,1139536064882999490),(1106,136355549028430),(1108,14765744323),(1109,94909679945352030904270907),(1110,16980418780),(1111,3416445),(1112,9298212923639857995875),(1113,14315123807345938333762),(1116,824241204979908742),(1117,1597590),(1118,1117024664687747178),(1119,2176963526167573512214),(1120,1139547611231699122),(1121,3416411),(1123,1139547611097219256),(1124,139104933011688),(1125,1117024663614005338),(1127,136901480038553),(1128,16309330130),(1129,14295441555),(1131,1035930179346415643),(1132,16711983288),(1133,3481969),(1139,7416487435122425118868),(1142,3416435),(1143,9150639008432972570679),(1146,9150639005139001606187),(1148,1121530463741853896),(1149,13208332681418425950255),(1151,1414193508872806426),(1152,2176968032516785356826),(1153,3481963),(1154,1035926881885814886),(1157,1134973634403524686),(1160,1711436585461702748),(1161,1026919682631098536),(1163,133605361270938),(1165,1026942225773822146),(1166,136902151053472),(1168,11208409223),(1172,109412029908202684592807978),(1174,8634112159971199967296),(1181,896326621125189899971633610794),(1182,133605361115283),(1184,100616656593031),(1188,1135044011537268948),(1190,1094477526070509718),(1191,1679520),(1192,100617260679225),(1193,136905573728361),(1194,1094477526070542490),(1198,16309248150),(1199,133605831123122),(1200,1094498968963555482),(1201,16712106153),(1202,100067236249654),(1203,120410617782426),(1204,98416760938634),(1210,1441220604597829664),(1212,13356005721448725102666),(1216,85772108693537),(1218,900821639964467334),(1219,1099011914909311159),(1232,1802321),(1237,16308953235),(1241,1720455),(1242,1116992773347090489),(1243,106113609965617),(1249,1121502421899804825),(1254,9335151511563212128460),(1257,13208413754460270772294),(1260,963152109616575732607795412998),(1263,1139547611231781084),(1266,623997044361407791257462661287),(1268,102266796662930),(1269,1094477525197996179),(1271,106114751733807),(1273,9298276039463033012434),(1284,136905574113490),(1285,517282369375258677201055587897399556186146),(1288,12765709907790410670109),(1289,132505916383377),(1293,1139547611231748280),(1300,1058448728716075162),(1303,1666466560019808338),(1304,12214255663),(1308,16711614581),(1309,1441253593973268512),(1315,9335169527061367455956),(1316,15089733922307694616582),(1317,307042983687456028022492430370),(1318,8929066404873044705419),(1319,11806479223652350337056),(1321,133055538430150),(1322,139104530219221),(1323,13289054361),(1326,1228871),(1327,1630361895557636173),(1331,7822248250200070234248),(1332,138555110105300),(1333,133053122240658),(1334,8929066404872709161106),(1341,133055538405577),(1344,1135044011537080521),(1345,117269494144196338226946082),(1347,1026942224498704541),(1348,122105197422654854925770786),(1349,102816485294234),(1352,12214992950),(1353,282280555164973319511150526504),(1355,869294794916208694),(1356,601707171482019217629267410998),(1357,1121529913046163637),(1358,100059182391313),(1359,869297544634892342),(1360,869296444452053046),(1365,873796744135131270),(1366,8966135548799832473746),(1367,96218677297201),(1368,133605831172274),(1370,8966135553747634798738),(1381,11437499272096421175334),(1382,29922832695026112912244742),(1387,136902688047254),(1389,13651113095330943262770),(1391,131951059927119),(1392,16107307120),(1394,12483428410),(1397,9664315439),(1398,1179695),(1399,1425454),(1400,13577312602188029632529),(1403,134156727894235),(1405,1925199),(1406,1925349),(1407,102265051004955),(1408,1080966175620202523),(1412,12885426223),(1416,564559297937638673671957897362),(1417,8412706206090830020753),(1419,864790096045736000),(1420,9298276039463032791218),(1421,120409812025491),(1424,1099011912761753775),(1426,102264245534767),(1427,12322906976431257542726),(1428,16308682899),(1429,6826115059173484216454),(1430,1053962723422060682),(1431,100617260753031),(1435,1035923583082487958),(1437,1135026967093182620),(1441,1121502421899878560),(1442,1310813),(1443,115460935975058),(1446,13577348635934797389872),(1449,1085492869287542978),(1450,9150620988537844391975),(1451,12765628834750780792858),(1452,990912328639144093),(1453,8929260079450714431688),(1454,13355929156955920621615),(1455,76171477315281164491440278),(1460,131955691233424),(1463,126457260195974),(1468,96768768655403),(1469,941344690761965702),(1470,16174948399),(1471,136903292166328),(1472,8892199938323725557814),(1474,14698152093),(1475,1441220604597764128),(1479,131955691249808),(1481,9150639029324163661929),(1482,1116991675178483832),(1484,13355924648408021327914),(1487,101167352135833),(1488,76171477315281164759933111),(1492,8412557571359201657000),(1493,1026919682631073959),(1500,16309248135),(1504,1094477526137757831),(1505,68915671629080378624761991),(1506,136903225057464),(1508,2028374673607142817089751238328326),(1513,106115221553305),(1514,106114684625049),(1518,133605361016971),(1520,810742502202212376),(1521,1053941280395296874),(1524,98967590600782),(1525,1035927975088218151),(1526,119857236893723),(1529,8486484121854260568154),(1530,837748700830187567),(1533,133605361328329),(1538,1441222253865263129),(1541,2040037),(1543,131957100691503),(1544,138555110088899),(1547,14094327955),(1549,19940793260981850140194676532354359330),(1551,13208337187768711438383),(1552,1914089222441812010),(1553,14351864159359312551942),(1554,1026927378407071889),(1555,96768768688167),(1557,136905506693301),(1558,14351864157160289263626),(1559,921139219441970303187357696050),(1561,13872496542763753201720),(1564,1823994136123162642),(1565,950361788171845811),(1566,16980336800),(1568,136905573802137),(1571,1010267275345448851108805279782),(1572,12282405030),(1574,247607957531410640065261748242),(1576,101167352037399),(1577,9335079443522135802001),(1578,14765203601),(1580,12953329711),(1582,9150404801458388541468),(1583,76169411027718040785748122),(1585,16643981359),(1586,10469367836),(1588,15704342575),(1591,5132066196407472442720089462472873),(1597,16107044911),(1598,68916815309192502525001883),(1599,98967590600751),(1600,9150404794861318774800),(1604,68916815340722098231640220),(1606,12482723887),(1612,119857237680263),(1615,1103507265045233832),(1617,139104932765880),(1623,74960116241692341310070841),(1624,810742502202245148),(1625,1080962878159519856),(1626,594245071879327059109264850984),(1627,108203104088588605979025455),(1629,15435874351),(1636,138548129792079),(1637,16912613500),(1638,837755302261776400),(1642,16980336848),(1643,1876015),(1646,1135039063197065294),(1652,10552519497138366054422),(1654,1135026965348057115),(1656,9298212957725321977899),(1665,16644178040),(1676,1080949682677350433),(1681,8412701692593316241553),(1683,15436218470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c31884451221 0xeec1fd81970962 0x155c2af83cb044e 0x87428586d9106e) (w 0x20f423286a30842 0x1f1c29288450b96 0x102c3ca80270226 0x172402d8423105e)) (q (w 0x1f9440f88210fce 0x9c584405b8eaa 0x102e1c582e487f7 0x189c12383e30a69) (w 0x292c33986750b5a 0x7a40d1851509ee 0x12ac1bc8049003a 0x23b41a588690b8e))) (q (q (w 0x11e406a83a90686 0x91e03986e48347 0x22aa1d4c6f10a1a 0x1aea1f1c05b07e2) (w 0x152c2524421873a 0x111628e86f08847 0x149623784f7829e 0x11ac5a983eb0431)) (q (w 0x16960a7851c8abf 0x91a2e2c5d5164d 0x246a123c6f10a0e 0x44c23445c997f6) (w 0x3a436f45cb8dd6 0x1aec1cf85d5873a 0x1bbc37b832b043a 0x1bac08982470dfa)))) (q (q (q (w 0x172c15384670bdb 0x1aec2ea84e08b97 0xcac2f6821d0dce 0x1bf437786f7054e) (w 0x119430d86eb048e 0x874210432b8226 0x1bdc3a082310dbe 0x44c12386fd0dde)) (q (w 0x119430d832b0dd6 0x117c237432b8226 0x189e09682150bab 0x1972195c05b0656) (w 0x1b9a327c21d0272 0x3a415384e10bda 0xe7436f82150e82 0x119430d864f0d76))) (q (q (w 0x1bbc37b832b0e06 0x1bac08982470dfa 0xc9428f432b80b6 0xcac37443258aea) (w 0x85409c84208657 0x108637586ef0dee 0x186c21085cb0dd1 0x89c28e451f8b0e)) (q (w 0x147c1eb846b0a3b 0xcac12386ef0dee 0x306a28fc6f10752 0x3a408b8a0b080a) (w 0x1b7c5c389750b22 0xdcc225844d0e06 0x147c21f84ff005a 0x161c30d85cd0d46))))) (q (q (q (q (w 0xcac29484210752 0x1bd437686e10dd2 0x44c12386fd0dee 0x107c37d41178dd6) (w 0x186c48881b70657 0x4342e985d1115e 0x257422680af042a 0x10fc37582470dfa)) (q (w 0x1b921d4c703005a 0x3b410a850d09aa 0x91c37e86ef0dee 0xdfc02c40ed8dd6) (w 0x1c041ef84150592 0x1bcc07684010082 0x1c0c21f8113048e 0x2b5a020c3a900b6))) (q (q (w 0x11a438080af054e 0x1bac089840106d6 0x113448d821500b6 0x1bbc37b83a90082) (w 0x1bea020c703087e 0x22bc57789110a16 0x113410a876909aa 0x10fc37582470dfa)) (q (w 0x252438040ed8e06 0x1164529837f0802 0x1bcc07586df150e 0x1bbc37b805b01da) (w 0x3b60208703087e 0x1b8a1d4c44d0059 0x2ee44d5825f0216 0x3345148280880b)))) (q (q (q (w 0x1cc5778405168e 0x1bcc1f8895d0de2 0x38c08b86df01d6 0x10602080ed0752) (w 0xdea076c4790d09 0x18ec1b580190c96 0x1bd4370805b0de2 0xdcc313843f0226)) (q (w 0x3ac37b86ef1146 0x117c36f844b0de6 0x104225802d0082 0x86420489cc8083) (w 0x1cc577850d0a16 0x1bdc11383d50de2 0x10423582470dde 0x11bc18581508503))) (q (q (w 0x45e08b80410502 0x87403284a30655 0x154407386f28503 0x6dc577850b0df6) (w 0x89c1ea86f10dbe 0x189414086bb073a 0x44c37786f704c2 0x1c0c12386fd0dd6)) (q (w 0x4b423583cb022e 0x16a020c04108de 0x228c01687030802 0x181c237891b087e) (w 0x10437786f7029e 0x102073c701088a 0x13dc02041178602 0xcae2e4802c8503)))))) (q (q (q (q (q (w 0xf4c16882fd17c1 0xa04239891d0656 0x39c02086ef0dee 0x39e0208525022e) (w 0x45e19585a508dd 0x1bc402086ef0dee 0xb4629280408503 0xee4028864507b9)) (q (w 0x168c07884e080a3 0x228c36f86f30e06 0x144303839d1236 0x1bdc140805b05a2) (w 0x10401386e70dde 0x91c37e80e70dd2 0xa042d284728503 0x1c0a140c0410de2))) (q (q (w 0x246c45186f301ca 0x65c0a786df08de 0x1bbc37b835516d2 0x10401386e7048e) (w 0xa0438080e70dd2 0x1bbc37b805b0a3a 0x1bdc37881170de2 0x11ca072c0410dde)) (q (w 0x39602080e509ee 0x16a08bc27300b5 0x19c45242479562 0x28c457742818a36) (w 0x115c1138bf485a3 0x1e8423787a70f3e 0xc0463481c708e6 0x5bc19a43738226)))) (q (q (q (w 0x14e40d9437b82ea 0xee62cf82330753 0x20021eac0650c05 0x141427f42c38586) (w 0x1012210cc0b080b 0x11bc44b842106f6 0xdee1b9811305fa 0xcac1e982fd03bd)) (q (w 0x13c239846f1816 0x1e4a202c4810226 0x44c01387990b46 0xdcc1bd8404888b) (w 0x11bc44b842086f7 0x33c40c385a30f5a 0x31a40e3837306f6 0xdce05a80e6830f))) (q (q (w 0x9c3c985a70f2d 0x534073437b8226 0x61e267818681cf 0x101643985f5196d) (w 0x125464f445992a6 0x1e642d08796899f 0x34642d1870289ef 0x39228dc3ab025e)) (q (w 0x53c3ef451d816a 0x202292c1130a3f 0x44c113847108b6 0x6ce03981b28103) (w 0x1f7c50d841b02bd 0x99c0a783310837 0xc044f480a104ea 0x1f7a22dc113004e))))) (q (q (q (q (w 0x1d6c22d8b430102 0x4c050818d11a2 0xc0418989e904ce 0x9d408980270366) (w 0x1d6c119841a88b7 0x27a413380a111a2 0xcbc13a80270602 0xee422d81ed0226)) (q (w 0x9d4089845b03da 0x5fc07586088773 0x1d0c1b982a7025e 0x2a7c5f08cb1120a) (w 0x1dcc4e1833703c6 0x99c28282ff05fa 0x9c0b583870a52 0xdce1dc82750226))) (q (q (w 0x106e089802709ed 0xdcc161c0730585 0x141422c890486e7 0xcd45f184cf070e) (w 0xcbc0f682351702 0x44c0138373040e 0xcd61dc8275030e 0x17621b9c44b086d)) (q (w 0x14f45be81130b32 0x99c05085050d2a 0xee419a830113d2 0x99e13a8113004e) (w 0x16ec43989b71595 0xba430986110bee 0xba60bf81130496 0xba419acb1900b5)))) (q (q (q (w 0x1a5413381870836 0x9fc3c34267892e 0x2a5c128870b0f12 0xba43c687850f32) (w 0x99c1c382d718d2 0x44c1988187004e 0x5ac0898337164a 0xbf416b83d484cf)) (q (w 0x5ac133833705f6 0x214a133c2790226 0x11ca133c2670a0a 0x99c1ed8113029e) (w 0x1a6282806884cf 0x8e4013850500ba 0x2a7213fc11304ce 0x8e402e827f02fe))) (q (q (w 0x44c013850504ce 0x1e241c9878680bb 0x1e441d6825109ba 0x44c013878d0f0a) (w 0x2e643a1427f870e 0x44c0f182fb17d2 0xba6229811283c7 0x1d7c03a858b0d11)) (q (w 0x136425681e305d2 0x19b41c38479080a 0x1b4a0f1c1fd0be6 0x9fc63481e300d2) (w 0x1740fe85f30cda 0x5ac11782350a0a 0x44c1338239040e 0x151c02d405d830e))))))) (q (q (q (q (q (q (w 0x99c11c827880d3 0x228a02ec05d0226 0x1743e7811310a2 0x1764089405d8fea) (w 0x43202ec05d16fa 0x1cc02e416b8b9e 0x78e22588a880bb 0x232a0fec05d0a49)) (q (w 0x2292117c0f1187a 0x112c46586870726 0x15ac0fe846f087e 0xc542b488bd030e) (w 0x61e02e81130902 0x12040c383010225 0x27bc089418780ba 0x7f462c833683fb))) (q (q (w 0x61e0c3811305ae 0x61c089830f18fd 0x44a0c3c05d0366 0x1740c381b30626) (w 0x11cc629846e80bb 0x5cc18f4187829e 0x44a0d9c17502de 0x5cc2cf41fd8cce)) (q (w 0x1eca11ac17502de 0xa0a11cc7ad0b46 0x44a133c347069e 0xe0c4a442799856) (w 0x11cc1a884ff0656 0x17411a850908de 0xc4c2f4427f809e 0x9c1398279091e)))) (q (q (q (w 0x61c57642738226 0x9e6027827f0226 0x3c448082a711b1 0xc0403a817f0496) (w 0x22b440288150b2e 0xd5c0b781730f1a 0x9cc02d827902ea 0x44c013827f0a12)) (q (w 0x112c2cd427380ba 0x8d624a8493046a 0x11bc48d86070751 0x44c1398235187a) (w 0x316402e8503009e 0x166416e42358226 0x1bf2139c113004e 0x140c02e42798b4e))) (q (q (w 0x169c16d87e284ff 0x17216dc4d30fd6 0x8d40fe42dd8a12 0x1202174c05d0a06) (w 0x8d402e82e90a06 0xb0e11a82c285d3 0x10ba13cc2790e01 0x44c19b822f054e)) (q (w 0x6fc120431f86f6 0xc540894241838a 0x1fa44118240869f 0x182430782b305da) (w 0x22fc214812f0ba6 0x1a0c0cd837b02fe 0xc042b5822f05ba 0xba41a785690226))))) (q (q (q (q (w 0xdec05a82c3046a 0x8d4089851f046a 0x17411a850304f2 0x12042b387de8337) (w 0x17416d819b0366 0x49406d405d84fe 0xe1401f80050042 0x11bc23985d700ee)) (q (w 0xb640a689c30362 0x86089819b00ba 0xa0201fc8d918dd 0x84279405d8a0e) (w 0x66e010841e824b 0x11cc5e2894f07b9 0x8a4199832f03fa 0x84577822b044a))) (q (q (w 0x8fc59041b38226 0x170447f82eb00b6 0x1d0c0788b570c9a 0x32c421f85990896) (w 0x66c5f18177062a 0xc3c0108aef17d2 0x8120bbc1130626 0x5dc45689131756)) (q (w 0xc4c0d9802115de 0x1dd20bbc113061e 0x14cc21c868f01c6 0x11ac01f83df0762) (w 0x66c18080b10122 0x9cc28682d7078e 0x6cc0bb8b430362 0x1524089802115de)))) (q (q (q (w 0xfe2ad805b0496 0x11ac10c8bc516b5 0x9cc286855b007e 0x2bbc0d98b430362) (w 0x5dc16b8ca30042 0xfe0bb89630226 0x8457784cb00ba 0x141c0fe405d8226)) (q (w 0xa02048c02115de 0xcc4283818d0102 0x5bc0cd834700ba 0x84577803f0122) (w 0x1d3c594405d8226 0xc040138547155a 0x84577850d0d2a 0xbaa040c19b0226))) (q (q (w 0x4342e9860f032a 0xc542b4851d01d2 0x4b40cd850d0d2a 0x2f5402e8081066e) (w 0x84577803f0122 0x2bbc28381130366 0x3a40b5405d8042 0x4b409285690a3a)) (q (w 0xfc0488bd5062a 0x17402d81b30226 0x15a428e831e8103 0x2f5418a80810a0e) (w 0x84577803f0122 0x17402d81b30226 0x1e140c38a90807f 0x44c013803f0f1a)))))) (q (q (q (q (q (w 0x8942a98b42807f 0xc4c03a802115de 0x44c180803f061e 0x174283856a80bb) (w 0x845778301007e 0x141c240403f8226 0x17601f802115de 0x8e40748c270c11)) (q (w 0xc4417e83ab0a36 0x270c15381df0a3a 0x44c0108aef066e 0xfc092844500ba) (w 0x2040a786428103 0x20601f81250226 0x172048c0210879 0xfc110859f1856))) (q (q (w 0x44c0408225024a 0x1720b5c02115de 0x20411081df0b0a 0x4940108aef0226) (w 0xf4c23a4177807e 0x5ac0bb82d50666 0x89411081df0122 0x8457781250102)) (q (w 0x17602e803f0226 0x7ac0ef84cb0c85 0x44c0108aef00ba 0x984010c125007e) (w 0x17606182e0807f 0x20657b82690535 0x48c075839d0e49 0x340c1b0841507be)))) (q (q (q (w 0xe4c3f588250b8a 0x192c40787ff1072 0x246010850b0c76 0x1b6c62a839d0a01) (w 0x18ec2df809107a2 0x2094040880f005a 0x20fc34d87ff0fd6 0x2a2c17c80210a0e)) (q (w 0x250434e408192aa 0x8140f68b950cde 0x9c3e48191155e 0x20453582750042) (w 0x2aac20c4091800a 0x24433280a10fd6 0x44e283883e8123 0x79c1f280710399))) (q (q (w 0xe4c5cc853509ae 0x240c285883908f2 0x203c09e834b0d16 0x1ffc0f982e30fd2) (w 0x20c402d823f0086 0x24601080910102 0x44c488843b12f1 0x14d41ef8373108e)) (q (w 0xd2c34586a31206 0x20e423c813d08ca 0x20c411f80910a16 0xbe4010808100b6) (w 0x2094290851c8103 0x27ac02d40918fd6 0x496594805a8227 0x1f2c3e184230f89))))) (q (q (q (q (w 0x1f143b6866e82d7 0xb462a41778042 0x66e02781959a46 0x66a0d9c4a70f71) (w 0x8540878055025a 0x7f66328aee83bf 0x1aea115c0210509 0x1c82117c139026e)) (q (w 0x2e4c41a42358242 0x90607d82ea8473 0x1ea2134c6c10f89 0x12a139c7ad13a6) (w 0x9e60d0824b0552 0xda412581fb0a5d 0x92c15e41fb8042 0xc340398a31191a))) (q (q (w 0x9c17d82610b82 0xfc402d42618042 0x96e12d805a84ff 0x16a140c53f00b5) (w 0x11f402d42858a82 0xaf6294847e8537 0xc9a161c0210659 0x14a41fc42d58042)) (q (w 0xb762ad805a85b7 0x15d2170c0210ae5 0xfac02d42e98042 0xc9e1f7805a863f) (w 0x1462196c53b00b5 0x842c7432f8042 0xcce01085908663 0x16a12fc25f00b5)))) (q (q (q (w 0x98c02d434f8aba 0xca6010832884c7 0x25221b4c91700b5 0x258402d437b8a52) (w 0xea64f9805a870f 0x16a11dc0210475 0x253402d43ab93be 0x6360c6805a8763)) (q (w 0x294a1dcc529148d 0x295402d43c78a52 0xf4e010846487a3 0xd0a09ec0210279) (w 0x8431d43438042 0xd2e010834a87ab 0x16a1f2c73b00b5 0x841b543eb92be))) (q (q (w 0xe26010838886d7 0x2a021f7c84900b5 0x14a453d43f18a52 0xad601082b487f3) (w 0x1322202cab500b5 0x2a6c02d44158a52 0x10a62948a4c8837 0xb22217ca9900b5)) (q (w 0x841df42c98a52 0xf0601083c0877f 0x16a21dc8c100b5 0x15b402d44459742) (w 0x11665dc805a88a7 0x16a22dcaf700b5 0x14a444f44659782 0x11fe4c3805a88fb)))))))) (q (q (q (q (q (q (q (w 0x16a240cc1100b5 0x84213449797ba 0x129e0108c04884f 0x16a264c84b00b5) (w 0x257402d44cf97f6 0x1176010845c89bb 0x1832250c0210941 0x179402d44f78042)) (q (w 0x146e2b1805a8a33 0x16a28fc52913c9 0x84255452596be 0x12ee01084ba8957) (w 0x1cca270c02109c1 0x12cc02d452f8a52 0xf161e2805a8967 0x145a299c0210b25))) (q (q (w 0x14a40a145178042 0x143e294850e8287 0x188a1ebc3d700b5 0x8401e45398042) (w 0x14ee294863c807b 0x16a29ec5291101 0x1a9c02d453f8c5a 0x151e49e805a8a83)) (q (w 0x16a04ec09d00b5 0x75c02d402d805a 0xf0e1e1805a83af 0x99602d802104c9) (w 0x1622a8c0210aed 0x14a406440598a52 0x154e4aa805a8193 0x2d6a118c0210461)))) (q (q (q (w 0x57c02d455b8a52 0x1576464805a82bf 0x1c1a2b1c0210e81 0x843bc45698042) (w 0x35601080d48ad7 0x16a26dc02109b5 0x841cf40038006 0xa62948028873f)) (q (w 0x16a1bac02106e9 0x14a4536409b8136 0xae015805a8adb 0x16a27dc02109f5) (w 0x842344097812e 0x28e01080a288d3 0x16a047c08f00b5 0x842e1425584aa))) (q (q (w 0x236046805a8ae7 0x16a2bac5290e71 0x194c02d40d181a2 0x6960d2805a8aef) (w 0xd922b2c5290ac9 0x8407a43658042 0x155e010855681eb 0x16a0d1c0210345)) (q (w 0x84192455f8abe 0x8601084cc864b 0x142195c32b00b5 0x65402d40518a52) (w 0x66e0cd805a832b 0x1b1a02dc1df00b5 0x198462a41df9902 0xb9c0f28322899b))))) (q (q (q (q (w 0xab4154828b0b66 0xb6a173c5c10c4a 0x24ec3dd4529971e 0x1d2c1ea45878f82) (w 0x230c1a1458b8886 0x164613f8b2c8b1f 0x11a22c9c54b05d1 0x11741764599855e)) (q (w 0xcca078c0f10886 0x92c11d42ed8a92 0xd2c23c8c2088bb 0x16863fb87f90b3f) (w 0x240c26d8bf309b1 0xf4c30d45a38696 0x1eac1df87a88b4b 0x170e0a6851c8b4f))) (q (q (w 0xa22e2c4af0b8d 0x1e022e4c7810496 0x172e3e087c3196e 0x1e1a051c24b0145) (w 0x159c36145cd8d66 0x174621187928b9f 0x1b9c22f812f0e15 0x1e3409885ce8baf)) (q (w 0x1c2a2e7c5d70f0a 0x173e40185cf08be 0x4c43738c550d85 0x3822ebc70b025e) (w 0x1de11680771542 0x2f4c16c84010f2d 0x11cc113840f00ee 0x4b43c2878d032a)))) (q (q (q (w 0x175c21f85cf0f32 0x4bc37381310d86 0x169416a40778e16 0x1dc099878081c3) (w 0x1e3409f40778e16 0x2c4a116c0770f0a 0xde01b8a870152 0xe72116c22d1521)) (q (w 0x1dc2d2c78d0f0a 0x1dc09a86c280ef 0xdaa03bc22d0dce 0x1694548422d81c6) (w 0x175e226802c8b4b 0x1f022ecc8690695 0x16a461745e5983e 0x177c2dc86910cd2))) (q (q (w 0x1e6a2d4c2a9055a 0x261421545df88d2 0x1c6a207c40f01b6 0x16322f4c6f7025e) (w 0x115c2f480e5025e 0x115e22f812d1302 0x4ee37b813b0e35 0x115c096860502d9)) (q (w 0x4c4368416d821e 0x15e40b685971146 0x1d407584e082db 0x5d40b988050602) (w 0x4b4225803b0ace 0x4cc2ca80270b9e 0x13c22b86b70b2e 0x26426e403b82da)))))) (q (q (q (q (q (w 0x11ca03ac405048e 0x112c1d4858506de 0x10dc4b3835f099e 0x9fc3c284c9070e) (w 0x1a5403a824704c6 0x75c39786510f1a 0x9fc26e896708b2 0x1e3403a824704c6)) (q (w 0x42422c842e82db 0x5b2131c07503af 0x10da0b6c26307ca 0x9fc03a816d03ae) (w 0x5b434d82d082db 0x75e158832882db 0x1f22131c4230ebd 0x4b44ba42d182d6))) (q (q (w 0xdbe22588ac86bf 0xc6a1c3c4e70b3d 0x5cc0ba88ad08be 0x186c153822a8637) (w 0xf4c577852f103a 0x2c5c28585030a12 0xf960b9817502de 0x84429383db0c05)) (q (w 0x5cc0b78175040e 0x84c40e84930922 0x10be1e5832e880b 0x123c213823f0501) (w 0xb5222bc0fb092a 0x141c1038463054e 0x19c30183db09a2 0x2c5c24983570fea)))) (q (q (q (w 0xb560b9817502de 0xf9418d82631031 0x20740b9817502de 0x8fc1e9861b05aa) (w 0x3ec4128457084e 0x108c40c42638f4e 0x302c131880485ab 0x1bdc09b84d484c7)) (q (w 0x63c16d84190186 0x2c5c1ae850b15de 0x11fc0ba816f02e6 0x63e247849504c6) (w 0x11e44e98361078d 0x20941ae818f1032 0x11fc09e865b1816 0x2414247849504c6))) (q (q (w 0x63e0ba816f02e6 0x5bc58b840509e5 0x11ca131c17302ea 0x4b402a81ef07b6) (w 0xaec01186f683df 0x98c0f782c3054e 0xfc312818f103a 0x5bc58b8c0b104a)) (q (w 0x2bba011c17302ea 0xc6e286818f99ae 0x236465740238046 0x5cc0b78175054e) (w 0xc6e18d881487b7 0x2c5c13181ef0721 0x1e340b9817502de 0x11ba1f2cc0b104a))))) (q (q (q (q (w 0x186c1af8457805a 0x5bc58b83db07a6 0xd7e011817302ea 0xd7c23e8c330635) (w 0x5bc58b83db0ebe 0x4f434c817302ea 0xf9440e8c0b104a 0xec234431b8046)) (q (w 0x2c5c1ed88ad08be 0x8c0b9817502de 0xe7a011c31b0a56 0x142c16a431b854e) (w 0x10141318aef103a 0x302c4128b170d5a 0x125422d836f0ebe 0x5bc0ba848f0046))) (q (q (w 0x11345ac426382e6 0xc941e5847485ab 0x7bc226881d095e 0x2094286890500aa) (w 0x236c22d8c0b08fa 0x123c09e834b0d32 0x5d40b78b17092a 0xdbc131812d02e6)) (q (w 0xf6c07041ef8046 0x2c5c0f78aef080a 0x3860b9817502de 0x8fc0618b370549) (w 0x5bc247847f0cfa 0x37a192c3df092a 0xa9c3a3802f017e 0xc940d586a1012a)))) (q (q (q (w 0xd6c1ab81370dee 0x98c09687d706ba 0x2bbc202836f0ebe 0x5d40b78b1703de) (w 0x186c09e868b01c2 0x17c1db843707a6 0x20940b980230872 0x2ac093405f9816)) (q (w 0x4b41ae81750276 0x2094192831c812b 0x2c5c2488095098e 0x8c1b7875f04c6) (w 0x2560ba817302de 0x10e404a805300bd 0x3840f78023086e 0xa02029c13d0d16))) (q (q (w 0x7140df85b313b2 0x5c13782b9047e 0x1d1c35084270976 0x123c08280ff0f4e) (w 0xd741ad849506ae 0x1f5c3ea8745090a 0x5cc0b7836f0ebe 0x154071840502ea)) (q (w 0x5d40b78b17104a 0x2bbc131802302e6 0x17e1e9861b03de 0xb3409d81050639) (w 0xdbc131849500be 0x5d40b78b170046 0x15202fc0e102e6 0x8c029805f0206))))))) (q (q (q (q (q (q (w 0x154131405384c6 0x154226805280ab 0xf2c25140538046 0x207428484711032) (w 0xdbc3af8263025a 0x5bc58b8aef080a 0x154226817302ea 0x7bc02985050046)) (q (w 0x14e06385748047 0x29202ac507031d 0x63c1ab836f0a1a 0x17c352875e80bf) (w 0x5bc0ba846f087e 0x206402a881d02e6 0x53c2b0405595fa 0x5cc0b7817500aa))) (q (q (w 0x159a011c7f50046 0x2e1202ac02303c6 0x3ec355405f828a 0x29615d8468812b) (w 0xc8a04ac09510b5 0xb7447c40ab910e 0x3fe16d802c81c3 0x228a081c0230739)) (q (w 0x8c00841278046 0x36011800c8023 0xf82003c023000d 0x8c3ad413b8046) (w 0x5be0118b10828b 0x2d4a0b9c023044d 0x8c5d441758046 0x6ae0118bc2831f)))) (q (q (q (w 0x322209fc023027d 0x8c63e41bf8046 0x7be0118912838b 0x246a113c02309e1) (w 0x8c54342638046 0xb4e01182d2859b 0xb1216ec02309fd 0x8c35742c58046)) (q (w 0xc960118520863b 0x159a135c02304d5 0x8c38443578046 0xd760118baa86b7) (w 0x9421afc0231849 0x8c0c342518046 0xdbe01184cc830f 0x6521cec0230abd))) (q (q (w 0x8c0cd41958046 0xcae011832a8337 0xda1cfc0230a81 0x100c60d40238046) (w 0x129435284690d5a 0xb040d58056806f 0x1cc3e6417182e2 0xd042a583c08357)) (q (w 0x71c06a43b7867e 0xf6e1a0833d15de 0x1cc3b343e18f3a 0x25d413c8b8687cb) (w 0x101628187dc84f3 0x116e19f833d0cd5 0x1d9c0bf85d9093d 0xcec28287d90a0e))))) (q (q (q (q (w 0x6ac3b344638682 0x1f442c7845a8357 0x144c285869e88b7 0x224448184990256) (w 0xcec09e834b0cb6 0x1f340d58341067a 0x118e23187e10fb2 0xcec09583cb19a9)) (q (w 0x14342314471867a 0x1cc00144638356 0x1e0c1ed879d08fb 0x14243ee876708c6) (w 0x11c43e643db8a1a 0x18fc33689790fda 0xcec4e9865f0cb2 0x141c3f08341067a))) (q (q (w 0xeac272869e88e3 0xcf44bc87ed0896 0x1e0a1d5c7dd0682 0xeac336846309fa) (w 0x1f843ee84710fd2 0x142c1ed87d90a0e 0x113c09d43ab8356 0xf6e34d84448277)) (q (w 0xf8628383e10809 0x101630b802d08d5 0x1012222c12d08d1 0x97c281869507d6) (w 0x1e0c19c850507c2 0x4aa1f0c3ab08c6 0x3441e587ed0ce2 0xd0419e833b08d6)))) (q (q (q (w 0xeac01683e10fc2 0x118c3c187dd0006 0x142c23e87668797 0xf2e23187830796) (w 0x25e43ec829b0fb9 0x1924434890313a6 0x26c29280e30246 0xcfc1a0833d0676)) (q (w 0x1e0c12f83e10fc2 0x1fb41e587e908c6 0x11a204dc3ab0fa2 0x30c37682bb026e) (w 0x1e0c01387b50136 0x26e1e587e908c6 0x1864185839f07c9 0x118c3c180c7018a))) (q (q (w 0xec214dc7cd0136 0xc241ae439f8952 0x6a404d839f0a36 0xa6c1d8825f0542) (w 0x4aa04dc4630f06 0x274c32f863f1342 0xcec016809b0fb2 0x1fa41d58341067a)) (q (w 0x1f341f087e10796 0x1e741d5845a8137 0x1114162409b8136 0x21344e985710fc2) (w 0x4f41db865b0fda 0xd0419c833b0782 0x1e0c01387b5067e 0x1fa43ec809b08c6)))))) (q (q (q (q (q (w 0x6a628681aa8257 0x12b42be412b8256 0x4f42a4865b109a 0xd040d487d90782) (w 0x26e095809b067e 0x4ae0b880cf03dd 0x1a0b8c17308d5 0x6d403c40cf819e)) (q (w 0x33c00383db035e 0x2154194407988ca 0x4dc4a880af021a 0xd1c371815b1172) (w 0x1cdc29f8069119e 0x40407e80e30416 0xc1c03c825f004e 0xc2c08c811d0606))) (q (q (w 0x33e111820480f3 0x46610e81390461 0x4761f48351086d 0x8ba09bc07317d5) (w 0x4320d4c2150206 0x4d436341ab872a 0x1bba0d7c22f0dd6 0xddc170420b8d52)) (q (w 0xee2111c4b50932 0xc6c234422f89be 0x21bc0da80da8463 0x15a2053c0a70282) (w 0x5dc2b181a1056a 0x18943c980270f8a 0x1d441b5803f016a 0x26c39087ad1036)))) (q (q (q (w 0xa6e23487c4836b 0x1eb40bb81f70975 0x7940d0887885c3 0x12ec14d8177048a) (w 0x206c3a8836b084e 0x26c3e2876d0f5a 0x1fec57d8b2c82ef 0x5da005c07b0016)) (q (w 0x3134255407b9602 0x6d441a41778136 0xce623c8834836b 0x492005c3f30015) (w 0x2bc1b54125817a 0x2b82150c2a10677 0xdaa19ec0130206 0xcfe005833d0822))) (q (q (w 0x1fec2c58c7b09f1 0x4c436b83571082 0x202c009833f1a32 0x2c19e84110e42) (w 0x52c1138472867f 0x2b7c19f851d015e 0x9c03d433f8ff6 0xcfc3c987770106)) (q (w 0x5cc1ee433f867a 0x11cc4a78bc5069e 0x5360a682d91882 0xdaa092c33f0249) (w 0x9c16cc7930a3a 0x2bbc28581b48683 0x1bf4041802b05c2 0x10440928d190682))))) (q (q (q (q (w 0xb6419e833f0016 0x2c20881251a32 0x26c0e4402b867a 0x6d604d85b4824b) (w 0x22ca0e4c09b0b6d 0x26c31842d98136 0xcfe04d85ac867b 0x29221a0c09b0b61)) (q (w 0x26c0e643518136 0x54e04d8152839b 0x30b21bbc09b1871 0x26c61143958136) (w 0x94e04d8252873f 0x4a21d5c09b0ad1 0x26c1e641298136 0x604d8000876f))) (q (q (w 0x129a04dc09b0345 0x68e3c983d30c36 0x202c1e482ff0e41 0x1f141ea85bf0f26) (w 0x2c5a341a38346 0x68e06581a304fe 0x68a03cc0790aa5 0xcac23743b98eee)) (q (w 0x32c07383c988e6 0x39c0d186fc81cf 0x42a073c0270fc6 0x125c57785530332) (w 0x116431c87fb00e6 0x9fc16a800b06e6 0x1f14099822d01ce 0x9fc16a872101ce)))) (q (q (q (w 0x1bf2005c4dd015e 0x315456f40e78772 0x2c07387fb005a 0x39e013817a8017) (w 0x1aca0bdc26706b5 0xb8c2a84199804e 0x8b615382c28347 0x20e216ac0e90975)) (q (w 0x20ec3c887c3079e 0x1b5405186c486b7 0x28e577806512ca 0x20ea1dcc24d0525) (w 0xf2e3ae88270756 0xea21e6c27f086d 0x297442c43db8d2a 0x135c0f381cc87c3))) (q (q (w 0x171a0f3c3931732 0x1cc32343e58bb2 0xb8658082e0880b 0xdaa0e5c3970395) (w 0x11b21cbc4270516 0xacc3784445808e 0xcfc2d9444f8ffe 0xc44186860288b3)) (q (w 0x118e1cd8aee88b7 0x1a2232c0af1175 0x5740b0834705e2 0x11b604d859e82c3) (w 0x1f4a238c46302b9 0x3543f7839303c6 0x1cfc31c8479070e 0x11c428585070cf2))))))))) (q (q (q (q (q (q (q (q (w 0x18bc0ae81bd02c2 0x7ac0f041618e56 0x57423181610a16 0x22a422a811082bb) (w 0x2cbc009815c8223 0xad42ac40ef81de 0x1eec07d879a82c3 0x1c41a080ba83c3)) (q (w 0x116a05dc06d10b6 0x4820f5c61d123a 0x4862b784010886 0xad626582291655) (w 0x1461f8842100a1 0x11bc303850d05b9 0x8fc19a4421825a 0xcdc34d845d0476))) (q (q (w 0xc541128b430d8a 0x2d40f5845b05fe 0x4b40138077026a 0x4d6210898101ca) (w 0x40a0b1c37702c5 0x4d40fe41eb809e 0x2bb407281eb025e 0x18d2097c13515de)) (q (w 0xfe42eb41358682 0x113423981eb859a 0x1c9a0fec04f08de 0x100436e4235846a) (w 0x14411a81310db6 0x11bc01d843f08e6 0xb72028c12d03fa 0x11bc02888970a0a)))) (q (q (q (w 0x7f42bc83c9025a 0xbf41354051825a 0x7ec646413186de 0x6c4098857b087a) (w 0x2bc16e836f0336 0x181c239846f044e 0x4bc028804f0263 0x1de0138077025a)) (q (w 0x4fc18683110b39 0x146097805100ee 0x1de10a8103035d 0x4b408782cd08dd) (w 0xe641c2800900a2 0xbc0818214825f 0xbe0048051025e 0x4be004805100ed))) (q (q (w 0x113416680ff03a5 0x2400280a908de 0x4b409780c101b2 0x35c23740a9805e) (w 0x30413e80d90152 0xbc002812d025e 0x2a60f5846e805f 0x2dea06bc1330e19)) (q (w 0x4b405e886f014e 0x4e439b40a7805e 0xc5c0064015802a 0x27c16d400d8632) (w 0x3661028aee813f 0xcf2097c20b00ed 0x5cc239419b8b72 0x74e027812d11a6))))) (q (q (q (q (w 0x13c0e9810301b9 0x11ca06ec02f00a2 0x3740878015014e 0x4bc0178051025a) (w 0x32c03b401580a2 0xbe0288015001e 0xf643dc82ef05b9 0x10462a80510732)) (q (w 0x1dba017c051005e 0xbe028802f109e 0x6a42ea8357021d 0x540078051025a) (w 0x282447c4077805e 0x101c2068133046a 0x43c04986b702e6 0x6a4239846f0656))) (q (q (w 0x3c0968051005e 0x2a2017c077002a 0x4b4239802f170a 0x11ca00ac015001e) (w 0x1c41a8402f8152 0x6c00e83be80a3 0x1de05785388037 0x1b32049c1d115dd)) (q (w 0x9e2053c8110c9e 0xd0c30783d30c36 0xca410e81de8153 0x72432a40dd8646) (w 0x3d419f410f88f6 0x1e2c3c882d90726 0xd5c28e412f80da 0x1fac3cb8d030353)))) (q (q (q (w 0x74e3c582be83a3 0x1c2c1ab89b50ac5 0xd5c36241df9522 0x1e1c1e7880083d7) (w 0x2a220fdc7b90ffe 0xc940d9420b86ee 0x12fa0d9c6470f9e 0xbbc3fd803f0c4a)) (q (w 0x16940ef42158a0a 0x85600a821483bf 0x85610a82ef0f71 0x89e0e4864107cd) (w 0x9e607a826b87fa 0x9f632e83910f31 0x6d60e781b50bdd 0x86c03680710251))) (q (q (w 0x2bba0e7c6ad042e 0x158a15fc507191a 0xf4c30d80e9072e 0x4460888480859b) (w 0x722028c05106d5 0xb6602880b9016e 0x17e28b805f15d9 0x137216ec39f1505)) (q (w 0x147427142ef815e 0x15241f142ff8f02 0x1e6c29984a5087e 0x1c3a186c7cb09ce) (w 0x168c2d043118402 0xc5e5bc8aee862b 0x38c074887b0871 0xcd61ef840a8633)))))) (q (q (q (q (q (w 0xf821a0cc2715dd 0xd4620c853b02f2 0xe660e184ef09b1 0x3cc122815302ed) (w 0x23d42b984a101ee 0x20e43ac882315de 0x3ec1b9880e82a7 0x93c12283ab01c6)) (q (w 0x208c1e0853107be 0x5de09e868b0eb2 0xf860e181e909b1 0x1ab41f0850702a5) (w 0x140c418883908f2 0x8543b4866d0f62 0xf8e26a841e82a7 0x160c1c58319101d))) (q (q (w 0x14b420183ab05ca 0x1c046178161049e 0x1b6c3b083570d26 0x1ab40bb821d04e2) (w 0x1fac3ac8823033a 0x192c1e9861b108e 0x4f4345865b07aa 0xf8c41c846908f2)) (q (w 0x54c41f87690cda 0x58610a88310f62 0x5de362806509e5 0x19da138c3570d79) (w 0x1c1438c8479038e 0xb52172c71f0e3a 0x2bbc10482e503ee 0xadc35685110a0e)))) (q (q (q (w 0x7c2172c4690572 0x284c2838aef0422 0x1ab415d82e508be 0x1da433682bf08d2) (w 0x7c62818161042a 0x3a425c824f0795 0xae438183250e4e 0x170423482b70576)) (q (w 0x7c43d987ef007e 0x7aa0f8c1610a06 0x11a43568115043a 0x8463d681eb8f3e) (w 0x40c36942e583e2 0xe2e22282d48633 0x18a21e5c4e5085d 0x85c35d838b0ee2))) (q (q (w 0x1bf437a821d0426 0xf8e15c82bb056e 0x1c84389821d04e1 0x6412781b484e3) (w 0x5540fb81e5008e 0x16fc16a82010972 0x6d601f85c107aa 0xf8c0da868104e1)) (q (w 0x58426984690d5a 0x6121f1c2e503e2 0x84c2ed89d3003e 0x1be423c85c507c2) (w 0x1bec37e86f50dc2 0x5e42e28812830b 0x2bbc102807b0756 0x15cc0aa81bd049e))))) (q (q (q (q (w 0x3a416a84b9036a 0x170409e865b04e2 0x11a415c82b7007e 0x61434086ad040e) (w 0x75c15b82bb0572 0xb941f184690d5a 0xf4c30d81f102c2 0x1da4336813d0cb6)) (q (w 0x4fc11a407b842a 0x8740da87030dba 0x134c23486ad0576 0x21043f787b302c2) (w 0xcba0c2c1f100f6 0x2f22102c3a509d2 0x135415b82b9042e 0x7c23486ad03ae))) (q (q (w 0x20ec23c85c513a6 0x209c3ae8841030a 0x186c32d807b1066 0x58410a83d3027a) (w 0xf2c235407b83e2 0x236c61985490b36 0xca430f86210d32 0x10fc2ee4161895e)) (q (w 0x54e03d81530802 0x61641f85af083d 0xcf425883750931 0x12942ab8a5f0a9e) (w 0x20e427384790d4a 0x236c4348903030a 0x20c441f84330cba 0xa720c2c8230eb2)))) (q (q (q (w 0xf7c42c867d02f2 0x30c52b841906c2 0xba41538193022a 0x12bc34b865b0d16) (w 0x1ea43d683d3027a 0x8fc5cf41938a96 0x13d20f8c5af0096 0x8d42d281f10ea2)) (q (w 0xfc2e08589036a 0xadc15882a70342 0x10041d7848b08d2 0xf4c351833103d2) (w 0x6d632e81850a96 0xf0411183fd1969 0x6d4273882d08f2 0xcc41d781e90082))) (q (q (w 0x196c0d082b70576 0x11a420086970d46 0x152c1e9813d0cba 0x8540a981850326) (w 0x10e40f0404180f6 0x1ee0f0844b01c6 0x109c04282450755 0xcd41b9415386d6)) (q (w 0x1e6c07181e100f6 0x1da4336813d0d16 0x1ec2b984f280f7 0x1e6c281892d0f86) (w 0x61602087cb042a 0x1040c9c50b0ec9 0x167c1038316836b 0x4ba0f8cb4d16ba))))))) (q (q (q (q (q (q (w 0xd5c1fe83510a3a 0x17fc29b836316ae 0x192c39a87b70f72 0x19ec3b4866d040a) (w 0x12bc24d801f07a6 0xf5409e865b0f82 0x1f0c03d836b015e 0xba200fc7bb125a)) (q (w 0x166c2a48153033a 0x7c4272801f0896 0x9a424d817900f6 0x19b40da892d0f86) (w 0x12bc33d86970cb6 0x1f141e9813d0ed2 0x1ef439a87cb030a 0x1043e087c90f36))) (q (q (w 0x2c24279401f842a 0x16240da82d10082 0xe7200fc041003e 0xa62020c45f0f3e) (w 0x15ec10a804103d6 0xfda020c01f19da 0x47a03dc5071426 0x12bc08186cd15e2)) (q (w 0x19ec22f807b1016 0x203c40387d307a6 0x33b42bd804101f6 0xafc1084041842a) (w 0x9fc1b9412f8f66 0xf320c2c0e3003e 0x3a40c28727089a 0x7c02080e3025e)))) (q (q (q (w 0x6161da89cc8083 0x318c577850b0119 0xb340488724811b 0x246046836b0f2e) (w 0x1b410d82170251 0xe5417341b58d5a 0xdac01f811900c6 0x20fc0da87fe80c7)) (q (w 0x1e5c1b580b90122 0x8544118759011a 0x2360978041003e 0x140c03985730ff1) (w 0x1b4a048c50715de 0x31ea08cc6f906ae 0xf4c30d81b5836e 0xaec14d41eb883e))) (q (q (w 0x7c656f83570dfa 0x349c0b0c31b02c1 0x22ec01681f102e2 0xdac057869507a2) (w 0x7c610a801f0122 0x7c43fd81610fed 0x24410a802d03d6 0x7c020812f011a)) (q (w 0x1e4c0d486d68123 0x22ec0eb81de82c3 0xdac05783d30c36 0x236020808d0122) (w 0x1e3c05a80630231 0x18e1b588130e92 0x6b2048c35708cd 0x20ec05982c704f2))))) (q (q (q (q (w 0x2004577806d0a16 0x204400c875d04b2 0x4bc1b583d50c96 0x236046801f0082) (w 0x104059c2ef06d5 0x1ffa020c01f011a 0x284c0bb408d95f6 0x4be646841e8233)) (q (w 0x11d414c8173014d 0x30c0d2814100f6 0x3ec23482bb0de6 0x1624240802d025e) (w 0x8c43d0407b8af6 0x234020807b15f6 0x75c2f3407b803e 0x1dfa0bbc3d30c36))) (q (q (w 0x77e1e9861b03ae 0xf3c25d82b903a5 0x1b40ef827d12ea 0x186c52784d300e6) (w 0x1ec046817707a6 0x186c0fd80410b12 0x1042c4807b07a6 0x85c10d85e280f7)) (q (w 0x32342738b4d09b6 0x1e9401681190532 0x293c33d87ab0f52 0x15ec3d883d30c36) (w 0x23608f87a301f2 0x3d40918441044d 0x192c036839316ae 0x1e841b583d50032)))) (q (q (q (w 0x1cc43d187ab011a 0x7c03d8041042a 0xa6401180a6811b 0xc940a080db01be) (w 0x1bcc06187d30af6 0x203c23482a70576 0x234118858901f6 0x3ec1fa40238082)) (q (w 0x2ec3c440a78bce 0x21402380190002 0x12ec2b9839702ae 0x29c0dc836b084e) (w 0x2344ba84670196 0x186c1ad83d50b7e 0x1ec020858907a6 0x45423440238046))) (q (q (w 0x7c01184dd0186 0xddc54486ac80f7 0x2361e9861b149e 0x199422883a107b5) (w 0x29407240a78e4a 0xf3406180c7014e 0x9fc2a384dd06d2 0x122c19840a581c6)) (q (w 0x3a405240a7891a 0x8c00f8589042a 0xcca052c04100f6 0x1a542a48097087e) (w 0xbac11f8247050a 0x2ee13f860f115e 0x174c08680af0831 0x29413f81110176)))))) (q (q (q (q (q (w 0x10400f821500f6 0x141c139407b8046 0x186c039865715de 0x1e841f781d706c2) (w 0x8c10a807508ee 0x1ec3bf87b1003e 0x30405e8664814b 0x1a5462e808f09ba)) (q (w 0x5b403a82cd079e 0x119c1e9861b08d2 0x8c03d80a508d2 0x8e10a801f0082) (w 0x64a020c43f05d9 0x21c135407b8046 0x1ee429b8b5700da 0x643e181e10e6a))) (q (q (w 0x192c3cd87bb007a 0x7c03d808f87aa 0x113404b407b8046 0x1e6c3db80e90e1e) (w 0x10dc226870e814b 0x9fc05980e301d2 0x7c011807b0f36 0xd5c3d9401f802a)) (q (w 0x8e3cf86c50dd2 0x1ee156821b0585 0x2a4a059c2c104ad 0x183c27b82410436) (w 0x2542e982a70386 0xa1c42d87290356 0x2ee1658142812b 0x68410f839f0bf5)))) (q (q (q (w 0x19744ba83990462 0x1d4441a884108f2 0xb7205ec3d30c36 0x7dc1d984bb048a) (w 0x1bc01c88010cba 0x1e843f9850715de 0x2bfa060c01f0e7a 0x2ec3d08231001a)) (q (w 0x6ec029873f003e 0x8c40798000801b 0x6c00688010c9e 0x1cfc021850b0ff2) (w 0x1e843fb81f300a6 0x360dd87fb0e7a 0x20ea021c3490af9 0x28ba065c8170152))) (q (q (w 0xa0c47c80db87be 0x27342f5859a81bf 0x14c429a854907be 0x130c2e1823c81e7) (w 0x101c23040f988de 0x1064237894f005e 0x44602780af0b86 0xb41ea85bf01f1)) (q (w 0x46622684c2822b 0x47e237860704c5 0x48e3c381991522 0x47a0a1c1190a2d) (w 0x61c3cc411f829e 0x16020bbca910712 0x7442c4187869e 0x60e09e865b0306))))) (q (q (q (q (w 0xd9a087c159021d 0x4d605c80b7026a 0x1bc12682430249 0x64e09e85bb0526) (w 0xa4c148826f04a5 0x434022817f00de 0x104a022c8710c16 0xf741c2837d1636)) (q (w 0x7f4239894f16d2 0x2bc28e85c306de 0x9c058810d8246 0x49c00884248163) (w 0x4c2091c30f08be 0x2bbc0398aeb027e 0x14742e188bb0a16 0x5dc3854127815e))) (q (q (w 0x49c3c285a50f12 0x1a8c32585c10162 0x9c1e983d5007e 0x2bec3c340b1825e) (w 0x9c05882ef022a 0x49e0a1841e8163 0x68c2bd87d30205 0x2c4093836b007a)) (q (w 0xf600a8503025e 0x2bfc033811f1999 0x9c086811906d6 0x43612880b1802a) (w 0xdac57f80671999 0x47c2e185cc823f 0x464013810d029e 0x4340968250821b)))) (q (q (q (w 0x51c0fe40b18162 0xdac098851c821b 0x49e058810d0af6 0xf543258b4516ad) (w 0x49c3c887890f0e 0x4342bd803d004e 0xc4c09141278162 0x253c2a18b6908c2)) (q (w 0x147405180f908e6 0xdac2df80af022a 0x15ec01e802707aa 0x2a4409380b1021a) (w 0xdaa01ec027024e 0x28e0a78a910b86 0x4342bd8027007a 0x105a01ec0150162))) (q (q (w 0x101c215840f004a 0x3e444b82c51676 0xf54057851d0b7e 0xf4086857b06d6) (w 0x49c54881270162 0x28a012c015004e 0x4342bd8025025a 0x10d2012c0270162)) (q (w 0x3a43e98713089a 0xd141a380e301f6 0xf4232836a807b 0xad4364403d8f3e) (w 0x9c039806715de 0x3c004801302ba 0x23ea004c0250f9e 0x242c56d400f8136)))))))) (q (q (q (q (q (q (w 0x2d72009c7f70ffe 0xc41de400f801e 0x10ec61d815e804b 0x12cc22683c48063) (w 0x8a45774097812e 0x2c60ed8aee8137 0x2bba07cc19115dd 0x894577411583b2)) (q (w 0x49e1018aee8247 0x2bba097c1ff15dd 0x10a457741318442 0x50e0b78aee827f) (w 0x2bba0aecb2b15dd 0x2cbc577416f8316 0x3be0778aee82ef 0x2bba0c5c2cf15dd))) (q (q (w 0x42c577407f80fe 0x6462658aee8217 0x2bba0ccc57715dd 0x9dc57740818102) (w 0x2ae0f980aa8347 0x2bba067c0cf15dd 0x14c57740bb8176 0x360068aee80a7)) (q (w 0x7a0d5c62b15dd 0xec02d41b98012 0xee09685d508de 0x16142c0886d0691) (w 0x123424385308377 0x74e0048b088387 0x40c0b98cd50479 0x162401186c5016a)))) (q (q (q (w 0x8a0ecc7a100ce 0x243cd859900ca 0xa4c0d486c68047 0x1edc3e0817f00ca) (w 0x6ea0d4c03f0c16 0x4f434584ed054e 0x1f8c0b041bb8372 0x6ec0c0829300ca)) (q (w 0x24011824b0352 0xfc3058589050e 0x13543d64023883e 0x1b1a0b0c0090f36) (w 0xec011418186ae 0x13b42f240238012 0xe0c239812d0536 0x3842ae82a7095a))) (q (q (w 0x8c08b84770a32 0x2420f813d0cb6 0x1ae2011c1b9050e 0xf7c24e84fb095a) (w 0x2bc20e841906c2 0x196c01f860b0526 0x1bc09440e1827a 0x5fc070411780d6)) (q (w 0x16bc15388330253 0x213a0d4c24b09da 0x76e3db81bb8206 0x1c3c0ddc1bb0f71) (w 0x1e6c12587b70972 0x77e004803f0b82 0x11cc23783f100b1 0x8740a586c480b3))))) (q (q (q (q (w 0x7862cc86ad0dd2 0x6e401187ad00b2 0x73c40041eb83be 0x2a43ae81f19082) (w 0x92c09e868b0386 0x77c01184d303d6 0x4e41af86c48153 0x35e096879f01ae)) (q (w 0x31ea054c0150151 0x58401181d30352 0x1e6a054c1b90152 0x2a206bc00901ae) (w 0x7424e40a9802a 0x73c00085150fee 0x4f432d864f06ca 0xaa435180a70cba))) (q (q (w 0x186c4ba839701ee 0x43c623400187a6 0x20b43fd807100a2 0x196c1cb80f70002) (w 0xa2c1448157027a 0x1704154804b0492 0x25d432e81a1007e 0xf4c35180a70c36)) (q (w 0x8c0f080968003 0x1e6c05482870786 0x115a00ec7ad0012 0x1e6c3d6801d03c2) (w 0x29200ec0a90012 0x209c0f8404b8012 0x12c000c0010eba 0x15bc26982ef06d6)))) (q (q (q (w 0x7405480230372 0x1c3c0a0802e8097 0x1eec2b582650dd6 0xa1c1e180090f96) (w 0x8c2b784d30002 0x12c00e81b90152 0x76177805e8003 0x115c0a580ab0bfd)) (q (w 0x2400e8ce90a3a 0xfc43883d30c36 0x5405480010047 0x129c38140018a06) (w 0x2017c3d30c36 0x7d435040018a12 0x12e312860b0b82 0x4ea028c0090bfd))) (q (q (w 0xe340ec405f86aa 0xfc4388009003e 0x85c2f140978f3e 0x1342ef86ad0552) (w 0x25c3d9838712f2 0x1eac3cd87ad00f6 0x243d287a904f6 0xd0c33683d30c36)) (q (w 0x73c3fc404d8002 0xabc0a086f880f7 0x11e4234806311ae 0x92c0e1828700f6) (w 0x24b40ac813d0d16 0x20b2031c0010012 0x3cc03180978672 0x1a2c61e81e30896)))))) (q (q (q (q (q (w 0x1341258001027a 0xedc25883ba80c7 0x153c1c782d9067a 0x24b42e489790396) (w 0x1f2c3e287b90f86 0x19b414387350f82 0x1a2c12581c30686 0x73c3fb40a5827a)) (q (w 0x70c0ac809708f2 0x2a609e868b0496 0x152429a83df0085 0x29406580a90a62) (w 0x6e4125813d0d16 0x18c02680010012 0x15341b1819a80c7 0x10c3e489d302fa))) (q (q (w 0x13ac27483df07fe 0x17242f885350a92 0x1f143dc87c3125a 0x196c14387350f82) (w 0x4f4345824b0386 0x1d3403d8834814b 0x152402181b880f7 0x2a429a853107be)) (q (w 0x1a2c12581c300f6 0x18c02680a5027a 0x1f0a026c0090002 0x1f143dc87bb01da) (w 0x132031c7c10f96 0x1ee0b0804d802a 0x172c2d5851516b9 0x1f043e287c3125a)))) (q (q (q (w 0xa9c07040a5850e 0x20d4415822b02fe 0x29412583d30c36 0xd0c336804d00f6) (w 0xfc2fc813d0cb6 0x131441c80090002 0x13403d80a5106a 0x4f432d83430cda)) (q (w 0x24000803f0bf2 0x2a612584a0814b 0x1ec12584a10149 0x1a92026c015009a) (w 0x1e6c0f0846f087e 0x2400087ab0f66 0x2960ed87b880f7 0x13602680090429))) (q (q (w 0xc621d82750061 0x6e4147804d050e 0x2ac03d87ac8157 0x2426a879a80f7) (w 0x1ee06b87ad00f6 0x1c3c18680f10f75 0x1f0c3e2807b009a 0x17041e986a30f96)) (q (w 0x41ea864b007e 0x2ac3db81bb0012 0x5041e440cb8012 0x1c64382803681af) (w 0x35c393871f0e42 0x1ec026803d059a 0x2ac0dc856f0196 0x1b8401b407b8002))))) (q (q (q (q (w 0x166405386fb0dfa 0xf4c351807b005e 0x32c05581b90ade 0x8a017c001009a) (w 0x8e00a802f009a 0x824439402f89e6 0x16a423440378382 0x1624011851104f6)) (q (w 0x196c3d287310ade 0x17e401b813d0d16 0x1e6c3d481b9007e 0x13600087ab0012) (w 0x24b40e3817f001d 0x196c39a87c30f82 0x92c0e183430cda 0x4a2007c13d0d16))) (q (q (w 0xba03dc2a70496 0x11a4007404d809a 0x16240008009005e 0x231c011400f809a) (w 0xf40dc800f054e 0x414386950062 0x3e01185050372 0x3e00780090075)) (q (w 0xc63e4834d0051 0x4f43458a390a61 0x92c25087c2809b 0x20ac03d804a814f) (w 0x17242a480428097 0x14d401883df050e 0x243cd892d0496 0x4007813d0d16)))) (q (q (q (w 0x47c145804c8087 0x1e8450887a306de 0xabc37483250e1a 0x2400f8469054e) (w 0x10c1ea864b0046 0x413d87ab0f3e 0xd6a021c00f0f66 0x29c054883b0096)) (q (w 0x186c14380090086 0x4007803f07a6 0x177a021c015005e 0x1040ba404b8012) (w 0x12c1538581030e 0xf4c3518043003e 0x3c3d980090f3e 0x1d404740418046))) (q (w 0x434a82870012 0x83408b404b8086 0x33c44198873006e 0x17e441d875d104e) (w 0x104000800f007e 0xc04b005e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1035930177198546976),(1,102816619053134),(3,98967590600839),(4,1581242),(5,131953945624688),(6,326709291991302869652789654825566621515808),(8,98967590600851),(9,916151800548438076766691115058),(10,33),(13,63229100089351),(14,986390580626317344),(15,16644571322),(16,114859759901061978576658464),(17,16107651127),(18,435806883874417444444850700423),(19,1581239),(20,70730646814484620961644594),(21,16107331696),(22,14832844914),(23,12482699310),(24,623996741834759925529190072370),(25,7674750854955030118535),(26,6752269527285920596103),(28,139104932995150),(29,16980115489),(30,13087752224),(31,432),(32,1035930172769361952),(33,126456320385079),(34,1072090532207288853196399968278),(37,1035930173172015136),(39,195),(40,12483428416),(41,837770145065492526),(42,139102919008401),(43,1121499123901980838),(44,9298280541413660950643),(45,105563586183201),(46,74960485199097861758058647),(47,626472924366164547869290889410),(49,7342856270845887814179474625159232),(52,124258908258418),(59,129361814499862712909250583),(60,842273747042017394),(63,1080966727187955758),(64,74961887160647514367918126),(70,309521583517029985815810539538),(72,76473708549489748278911033),(73,102815948431406),(74,16717318928734647122754835636966733362993586978838),(75,8855491124144945102947),(77,106114751537198),(78,124255217016946),(79,981901281160552563),(81,869294794445422618),(82,12886188096),(88,129205167022126),(89,136901480063123),(93,9187316318854703898670),(94,270903580796654790720041403071241525699094225581375494),(96,72844865019238470088400928),(100,1135043453391888462),(102,115460936196248),(103,779216205164716078),(104,139104932823154),(106,58830449360938),(108,96768433111086),(109,1666466566462398562),(110,792356585627828941553341571104),(111,111834825873892273845854306),(114,1245208),(115,1139547611097129038),(118,896306371617738378730550288463),(119,6752310065730753216558),(122,50032745381907),(124,100616522227758),(127,995415378645115026),(129,13020405905),(133,986391134677852206),(134,1581213),(136,1135026965817253911),(137,842266599142613106),(138,102815813951534),(140,14698422429),(142,126458535780506),(143,837755302261817366),(144,5755947167478973341787),(145,106114751733806),(146,264949393471234821048244518918),(147,11476983854),(149,9187320822454533054599),(151,11879669806),(152,106114751766574),(154,23576710133417695477161994),(155,126456051392551),(158,420),(159,6899902023371278147630),(161,58640023505268317957013550),(162,98968060395688),(166,9187559519283506782322),(169,284758551490926703669661663258),(173,873790146729820294),(174,6826115059173148377134),(175,1139547610090717298),(177,30225064163442769587879954),(178,873791246241448070),(179,873793445264703622),(180,102816686727315),(181,76171182126824892633342016),(182,120408737988662),(183,765704855117422638),(184,120960507723921),(185,116562259886225),(187,100617260425262),(189,15436742856),(190,13208413748962376736809),(192,9334926305188127440912),(193,544997684231462919),(194,76473561182727483963441355),(196,100616656707630),(197,58639802162356029163126830),(198,1139542662825287794),(199,842273747646120104),(200,106115221299246),(201,2332742053813524014039424399884310),(202,873786298908942450),(203,16107872413),(204,581890458266155952502844833838),(206,1612345298024603689),(207,7302553858654636807934968194465862),(209,7158178967747667476526),(210,14295416946),(211,100617193595030),(213,1121502421430042670),(214,12765628834200420999227),(215,105563317993505),(216,12953395353),(217,132504036687905),(218,1441283826516353056),(219,1441214007527989280),(220,2031802),(223,8043622688235273388188),(226,8043591158639566749851),(228,1841990940500246534),(230,17531121683048928624328710),(232,1139547057381376023),(233,12482773039),(235,1441218405574565920),(237,105563653005376),(243,60149737269758787654810196241998233606),(247,98967590625448),(256,1288061931168702486),(261,30225543801309433421905938),(263,8633940996796946661425),(268,15436759249),(278,1441253589946597408),(279,76473708666594335116320883),(280,824194469896388634),(282,9298276037809067155484),(283,12765849529274463830094),(284,9150666053128802877545),(285,30790016974870),(286,10552519497145680920598),(291,124259512238194),(297,34456525915544701768908806),(298,124257364500594),(301,102816485367922),(303,102816619585650),(304,106115019726895),(305,121510733349058),(307,1884355),(317,8634112156672665083962),(319,14698569842),(320,134155586650226),(321,15436759240),(327,1859630),(332,1080983769819512859),(336,828762948695752730),(350,1117027411990839411),(355,9298212975317508284491),(356,1135044010866090099),(360,76171477301774764259303488),(361,1121498023584948377),(362,3959767069),(365,981901281160478835),(367,9150449853405433594033),(368,8855301948774091194415),(375,14697775127),(383,9150449851754151936050),(392,86445280354767020660883478),(394,70730646931577661048053802),(396,1035934577460035600),(398,8080516178031825715357),(399,14295916658),(401,175926222913568),(402,132504171552921),(403,120410819158130),(404,175926222979104),(405,121510062211186),(406,134704335839346),(408,208915598835820),(413,10133700634),(415,1751918947952836614),(416,96768432128039),(420,15638249682),(421,424),(430,98967590600871),(435,1468216364308684806),(437,2147696662),(438,114857250860134581490384954),(439,120409543614609),(440,126457260597382),(441,139102919475354),(443,222654259019794),(445,1135044010866016371),(451,4612203994514123972650),(453,262473513650940997178052902941),(454,1139547611030405333),(456,544971292731113504),(458,1751930493898776586),(459,265743717787500570),(461,1597487),(462,1085493968799023218),(465,128656887865482),(467,477898054246660987459260784778),(468,9298276030116244635762),(470,8634112154473641828406),(472,842273746773524594),(476,11437499269896189689875),(479,517972787932479526),(483,119860996128883),(489,413),(490,428),(491,1121528264047370354),(498,517972787999858726),(501,124259109585010),(504,1135044009322422387),(508,119860794826867),(509,12281446447),(514,105563317198881),(520,1080983767806246939),(522,76171514195260713998024819),(525,1121520564580032626),(527,1925166),(529,563016481593237611),(531,3959832602),(534,4612194984014454849553),(541,1139547610090455154),(542,1892398),(551,1116976275706552375),(553,9298276030114096889970),(556,247603725516224686323537100806),(564,4362534944),(566,20605366676720917908702815054700265506),(577,2957639),(594,68727262290027),(597,26391433527334),(606,891425031574052344718489354278),(608,4612095881731566329888),(618,62126769430560),(621,486447589735653418),(622,14698070130),(630,508942495779250208),(633,1974318),(637,63779392602162),(640,86447346507247450219020379),(647,70730646814484068185931814),(653,1139534962821079154),(654,10200997911),(655,623997044287575753677247668339),(657,864759304283488283),(660,8855419056107627348083),(667,104580717454782197068726298),(669,7785363769252576936051),(670,8486484141098331586675),(674,98967590600848),(681,842273747041992818),(685,8486484175187554664563),(689,175926222979101),(690,950359589014364275),(694,6899902032168378056819),(703,11142342363015744405542),(707,896338109720888330699430953002),(712,1053962719663833202),(713,13872514559911175979064),(716,35737819152409),(719,517973337956999210),(720,8634112117639532363818),(722,12215099446),(723,70730646787462470421659686),(733,3449143),(734,37783101309046965024325649),(735,3514655),(737,106113677058071),(739,13208386729564038815782),(741,7261682063566002567025611843829807),(744,72542264354737062352347190),(752,8043645190834743615543),(763,3481903),(766,11437526296992653131814),(767,12886081600),(768,1121502421430042769),(773,3547447),(778,1135013219774988367),(786,3547457),(793,9150638968851158327395),(805,3514715),(808,1058466323049701515),(813,3449191),(830,13651153631026661179442),(831,1080992019109970070),(837,3449203),(838,9298194903193631940710),(842,15705358563),(854,4362469408),(856,136905573933257),(859,13490135185),(863,128652524994639),(929,981883686357368922),(943,1135006073687965820),(949,1468222412025290758),(957,14765236377),(983,981890280205058075),(1068,13208413754460270542886),(1071,13872496542763753201752),(1072,1035947773545725979),(1076,3481959),(1080,3547423),(1081,11142297321521979711530),(1090,14027399318),(1112,9298212923639857995875),(1127,136901480038553),(1131,1035930179346415643),(1139,7416487435122425118868),(1143,9150639008432972570679),(1148,1121530463741853896),(1149,13208332681418425950255),(1153,3481963),(1154,1035926881885814886),(1168,11208409223),(1172,109412029908202684592807978),(1174,8634112159971199967296),(1192,100617260679225),(1204,98416760938634),(1210,1441220604597829664),(1232,1802321),(1241,1720455),(1254,9335151511563212128460),(1288,12765709907790410670109),(1304,12214255663),(1309,1441253593973268512),(1331,7822248250200070234248),(1332,138555110105300),(1348,122105197422654854925770786),(1349,102816485294234),(1352,12214992950),(1382,29922832695026112912244742),(1391,131951059927119),(1394,12483428410),(1398,1179695),(1412,12885426223),(1419,864790096045736000),(1430,1053962723422060682),(1437,1135026967093182620),(1446,13577348635934797389872),(1450,9150620988537844391975),(1463,126457260195974),(1471,136903292166328),(1487,101167352135833),(1514,106114684625049),(1521,1053941280395296874),(1524,98967590600782),(1526,119857236893723),(1543,131957100691503),(1547,14094327955),(1572,12282405030),(1576,101167352037399),(1583,76169411027718040785748122),(1585,16643981359),(1597,16107044911),(1612,119857237680263),(1625,1080962878159519856),(1627,108203104088588605979025455),(1629,15435874351),(1636,138548129792079),(1637,16912613500),(1642,16980336848),(1646,1135039063197065294),(1665,16644178040),(1683,15436218470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3e01780430039 0xe5c5f683250bc1 0x8c004803d0982 0x3c1e9861b12ea) (w 0xbc020804b0002 0x14140114001802a 0x6740a940018002 0x761ac805e801f)) (q (w 0x79410d826f0715 0xb54356842708d2 0x11e4007402381d2 0x8c074856310d2) (w 0xf4c385834b0c36 0x1cb43c585a50f1e 0x400487810efe 0xdf466a837a801f))) (q (q (w 0x19fc20e83e906e2 0x76c188402f8832 0x21c4004879b0f72 0x112c1b64037807e) (w 0x37c1ec846b087e 0x107c36287ab04f6 0xf4c35187a100ce 0xf60dc813d0d16)) (q (w 0x1c7a006c0090019 0x1c9a011c8170046 0x10fc22580210402 0x11e406f83d908d6) (w 0x189413381030046 0xf4c351803f10e2 0x2732020c13d0d16 0x11ac1f8821901b6)))) (q (q (q (w 0x4f434580df06a6 0x10c226811e8087 0x3402086bf08f2 0xbc0578037007a) (w 0x3c20f80bb00a6 0xc6446b400d8372 0x1fdc133836b00ce 0x2ec01780af001a)) (q (w 0x360dc800f00a6 0x169c1df845f0045 0x5e420f846b0a1e 0x156c1bd836106fa) (w 0x14f420e853b07da 0x2ec00484190cfe 0x340dc800f00a6 0x14a41a4837a8047))) (q (q (w 0x99c11e8103032e 0x11ac22f823c805f 0xbc1c682db0432 0x21c401180af018a) (w 0x340dc800f007e 0x2411887c08047 0x3401188610f52 0x112c05e400d801e)) (q (w 0x1f14021807100ce 0x20b43fd87ad0012 0x107c04b834b1206 0x340dc80010f26) (w 0x3c14c8230801f 0x343c987c50f5a 0x5b2006c0010012 0xa5c2c2400f8002))))) (q (q (q (q (w 0x137413f82470692 0x3400781b9051e 0xf5c0168170801f 0x7c03386c30047) (w 0x400487850f0e 0x1fe200fc00f001a 0x252017c6cb0b7a 0x6b41c9864b00ee)) (q (w 0x1b3436786d501f6 0x144572802f00ce 0x2684665821907be 0x99c01180d108d6) (w 0x3c006841f005a 0x2b7a00fc1b9003e 0x7c3fd87e30046 0x36007800d0372))) (q (q (w 0x3e13f821908d5 0xb8200fcaed0019 0x2400f810309aa 0x341cd800d03a6) (w 0x13540e9800d887a 0x540068c7b001a 0x2fc07c82a2801b 0xbe279800c803f)) (q (w 0xe72000c0011461 0x2004010843f0182 0x186c006800901ce 0x403983d30d46) (w 0x14140dc802f03a6 0x1cc0d94001801a 0xbc00680090002 0x6006850504ce)))) (q (q (q (w 0x75c41f400985c6 0x361e9861b0f26 0x864188387108d 0x20ec11c88ef0b25) (w 0xf4c34b87911072 0x86010883e805f 0x108c0b581d70f31 0xf61808000806f)) (q (w 0xbe409f85651659 0x2020c0011516 0xbec000404b84b6 0x1461828000809b) (w 0x2029c3030001 0x774000405f83aa 0x1de058800080eb 0x203dc1090001))) (q (q (w 0x414000408f820e 0x29e17b8000812b 0x2054c2f30001 0x3f400040ab8202) (w 0x2ee18580008163 0x205ec2f90001 0x24c00040bf84be 0x30608a80008127)) (q (w 0x2062c2fd0001 0xbc400040cb84ba 0x36e183800081af 0x206fc2f50001) (w 0xc2400040e18762 0x3a6089800081cf 0x2078c41b0001 0x240e640f3827e)))))) (q (q (q (q (q (w 0x3ee0c7800081ef 0x94a07ec6510001 0x5a400041018012 0x41e62f8000820b) (w 0x2084c5530001 0x6fc000410f8316 0x45618e80008227 0x203fc07f0001)) (q (w 0x42c00040038006 0x15e02b80008217 0x208bc56d0001 0x664000411f84aa) (w 0x20604080008253 0x209cca8b0001 0x4ac000413b8346 0x1e603c80008257))) (q (q (w 0x79a000c00b0001 0x24022400b8012 0x21c1d685348013 0x1642022c0b7010a) (w 0x10ea09fc247014e 0xd04149415381ae 0xb2c0c4805682af 0x15e28f805682b3)) (q (w 0x59c0f680f901b1 0x5a6319883082c3 0x5a42a588b11065 0xdc0eb879282d3) (w 0x1e3c1c38798806f 0x202c49487fa82d7 0x1c40054171905a 0x10641c6809e82eb)))) (q (q (q (w 0x4d4331819e813f 0x3d40054187872a 0x11e403680710017 0x63e66e85a08317) (w 0x20ec16384790015 0x1b41a589031066 0x24c095813a8017 0x1b423c81748257)) (q (w 0x14c06d81ee82eb 0xfcc5964115822a 0x1020cbc0770276 0x6660798197083e) (w 0x66e225822f0871 0x8401bc03705a1 0x861e9861b005e 0x1b6c36b84230db9))) (q (q (w 0x53c012419f8d7e 0x1340038067033e 0x8408c812f000f 0xfa40cd84f3031e) (w 0x6f403b8093165a 0x3cc0cc8005022e 0x111c19384368043 0x1a5407e8128804b)) (q (w 0x9fc1b989b30752 0xe8c2354025804a 0x29a414040fd8872 0x166c0c284388233) (w 0x92094c44b09e6 0x161c3e140218042 0x3740488328830b 0x186c01e81850123))))) (q (q (q (q (w 0x3761a5890307a6 0xf406e800d0309 0x107c279834b1206 0x2022006c1bd0042) (w 0x3764038811070e 0x1c428081210015 0x43402681ef17aa 0x3741ea85bf0126)) (q (w 0xac0c7841f037a 0x107c0de800d0276 0x1b4a090c12f0042 0x1afc033800b01da) (w 0x1c61a5890300e2 0xc540ccc9290d19 0xac06e8121005e 0x240c00681bd031e))) (q (q (w 0x4ec010841f0696 0x374405412189e6 0x107c086800681bb 0x5c2003c0c10126) (w 0x1c04d86bf00e2 0x3740c7834b1206 0x5c2003c41f037a 0x1c01783150332)) (q (w 0x240c0de818f01ba 0x484279841f0696 0xa4a003c021001a 0x2f411f8a910b86) (w 0x3640c8833702f2 0x3601f860b02ba 0x48c08b81390021 0x45a006c00d0262)))) (q (q (q (w 0x1c002c00d000a 0xf4c30d8090801b 0x1f040ba87c28023 0x44038c7b90f76) (w 0x1c08b80830056 0x8420f834b1206 0xdc017402b801a 0xf4c30d800d0056)) (q (w 0x13cc0038081083e 0xf406b8452800f 0x1dc34a8007009a 0xae08f813a801b) (w 0x1eec1ef85230a6d 0x162406b801100d2 0x1a5400083d50c96 0x1c0108077001a))) (q (q (w 0xbe06b8118801b 0xde3f882371001 0xac4d9831f005d 0x1c03b8695001a) (w 0x19c0c0400d89e6 0x400887b905fe 0xacc11d402b807a 0x28443c340778222)) (q (w 0x20e3c8870b0f32 0x2f5407280770f12 0x4e408680c50226 0xf5432580bd047e) (w 0x3d40f280f680ef 0x139c1c984db169a 0x1f0c3dc806d0306 0x75c3dd87c10f96))))))) (q (q (q (q (q (q (w 0x1b61e9867b0c36 0x20e3c485a50105 0x20c000807700d9 0x1f1203bc3d50c96) (w 0x75c03b814300da 0x186c09c80e90106 0x2f41ea864b07a6 0x204010841f0056)) (q (w 0x1c00680bd047e 0x5ac3c9400789e6 0xe1c369400d8f22 0x8666486d70daa) (w 0x40c35b8c9916dd 0x1b606f80068057 0x14740eb80550bfd 0x1e4c008878080ab))) (q (q (w 0xdac02a81d080ef 0x38c03b83d30c36 0x15601e84f3000e 0xb440d8804d0a89) (w 0xdbc048cd0303ae 0x17443cc409b8a3a 0x36206fc7970f22 0x26c0b381ed1242)) (q (w 0x38c1b580af01be 0xf4c30d808f00f6 0x1c02a806d083e 0x75c038405589e6) (w 0xf4c30d803d00ee 0x74420f834b1206 0x4f4345836b008a 0x15400380e3083e)))) (q (q (q (w 0x75c06282d080e3 0x14740158d030122 0x38c041836b015e 0x192c1e9861b000e) (w 0x1c402a841f07aa 0x25a4123402b89e6 0x107c34a807b012a 0x14da02ac0070056)) (q (w 0x192c03483df0022 0x401e80a907aa 0x572008c0e309e6 0x2b41b888e705be) (w 0x464025877b1932 0x44428e841d034a 0xdac05780110106 0x1c07183d50c96))) (q (q (w 0x47c02a802d00da 0x54015841f0d2a 0x1340d581ee800f 0x19c01040118126) (w 0x13cc0c78011029e 0x107c00381bd007a 0x1c7a015c41f0082 0x3ac393871d070e)) (q (w 0x342e1836b0822 0xf40a384f301ba 0x1400381bd0022 0x1852002c41f0056) (w 0x104401b86bf094a 0x192c041851d06d6 0x4fc0a3814f07aa 0x1a414083df0a92))))) (q (q (q (q (w 0x13cc060801101ae 0x2a42006c28f083e 0x4601f860b02ae 0xae13f8b7f0505) (w 0xbbc05e823f0021 0x3140a282d70322 0x4201bc0bd009a 0xf5432580830a3a)) (q (w 0x51416b8191006e 0x2f4062823f0286 0xf40a6800d01d2 0x14279804d083e) (w 0xf402c4005800e 0x1474548400d800e 0x28c006401186d6 0x36279800501c6))) (q (q (w 0x5341b5851d02d9 0x34279800501c6 0x8c0084037800e 0x13cc0a680e30023) (w 0x1c0068037000a 0x65c0978032800b 0x98c033802102e6 0x6f4225818f088e)) (q (w 0x104049844d00c2 0x107c07980fd0892 0x11e4107400d89e6 0x25c4968d270646) (w 0x1894235804302e6 0x107c225801d007e 0x105200ec007000a 0x10c41f4846b07e2)))) (q (q (q (w 0x38c1b580af0832 0x13cc0068007003a 0xfe42ad8218801b 0xb4c03e8150803b) (w 0xe0422f858500c2 0x11ac239835306fe 0x4bc1e3801d02f6 0x1400380e7071a)) (q (w 0x1062010c0f3001a 0x45c05e80990142 0x102447c40218042 0x761fc8219003a) (w 0xd54164837f078d 0x7600e817b08d6 0x8600680070042 0x1c071833b013d))) (q (q (w 0x1c00e8021001a 0x332006c4f3001a 0xac195847301a6 0x3c13f84dd048e) (w 0x3e003800d051e 0x63406880e901fd 0x107c279815302be 0x16640524021851e)) (q (w 0xae083814101ca 0x1692019c6b111f1 0xcc19681070056 0xb4237846b0432) (w 0xa3c07884f3000a 0x1c006800f0042 0x50464c8370800b 0x11bc235841d110a)))))) (q (q (q (q (q (w 0x441b5802d015e 0x13cc007800501c6 0x1600a8007001a 0x32cc5f480ed0ebd) (w 0x1e3a1890517c6 0xa9c15d8b9f01c9 0x3601382d108d2 0x13ea007c2950a3d)) (q (w 0xf7c11f853502d2 0x65c0cd8b2d02ee 0x4f4345811d0182 0x299a008c005004a) (w 0xdc40c48381022a 0x7c061841d0546 0x11a415382bb01ca 0xaf411f81290062))) (q (q (w 0x440408139017a 0x9c00a8025023a 0x11a2008c41f000a 0x624077402192a2) (w 0x1406b805103de 0x43a012c0c10126 0x5c063800b1476 0xfc31280dd002a)) (q (w 0x11a2005c005083e 0x2c09d8105054e 0x63c1a58903030a 0x6f4008841f004e) (w 0x1400a80250182 0x2fc1f5802e8017 0x107c34a80050016 0x3e40ad400b804a)))) (q (q (q (w 0x81c35687ae802f 0x9c057836b01b2 0x69c06c4025802a 0x2f407d8189004a) (w 0x2c008858901ce 0x30c29e4025800a 0xa9c15d80e5003e 0x5400680cb08d2)) (q (w 0xd2c48180630102 0x2c01280270212 0x2e002841f0022 0x24c09580b303dd) (w 0x362006c00502b2 0x3ec07381ed001e 0x340848159017a 0x2e27980050016))) (q (q (w 0xa7c1528c4900b9 0xe4c0c5400d804e 0x1f043e187b90f76 0xdaa007c34b1206) (w 0x49c07740118032 0x2c05380c1000a 0x7e103822c8033 0x5dc0ad81650019)) (q (w 0x2c03d808f000a 0x9600580a9001b 0x540138021001d 0x2ec01281c50312) (w 0x107c00580a900a2 0x382007c00501ce 0x6241ae40258676 0x1e428d805b004a))))) (q (q (q (q (w 0x1a5401380e7001e 0x1400c800b01c6 0xa9c150400f883e 0x38c01f86250652) (w 0x3c00680630016 0x9c20f834b1206 0xd40d74025800a 0x36c003816502de)) (q (w 0x14013811b00a6 0x2ac058812d083e 0x9409982350016 0x64013800d00c6) (w 0x141a58903001e 0x31441b54007883e 0x3400f80d8801b 0x2a006c03f0c4a))) (q (q (w 0x462003c0070152 0x3c00380bf07d6 0x1e20f8695000a 0x14458b835d0041) (w 0x1a007c02701ce 0xec007400789e6 0x362007c159004e 0x5c624832103da)) (q (w 0x9c04a808f00f6 0x64007800b003a 0x2cea007c005000e 0x42c467802302a2) (w 0x1e404e832102c2 0x3c078843b07d6 0x2c20f8695004e 0x3e00c8005000e)))) (q (q (q (w 0x1f2c3dc842d0d8d 0x36400682070f86 0x38c0138015019e 0x2c00c841f00fe) (w 0x3ec0738057052a 0x1400380bf02b2 0x1621e84f3001e 0x8cc086814f074d)) (q (w 0x1d402f81ef15da 0x1e0028c0f000a 0x159408b8c170179 0x12003c007017a) (w 0x2bb4002400b9612 0x17dc09b857e801b 0x1354584400f8696 0x90c154828c802f))) (q (q (w 0x1400b8c7a8033 0x1e00a8007003b 0x1534014401f8a06 0x11405c81250486) (w 0x12dc1df846d0326 0x1ef43e185cb02fe 0x1f043e487810e6a 0x4f4345834b10d2)) (q (w 0x2d540fc83908043 0x9341bb4023800a 0x20e440b8a890bfa 0x1cf423640258e9a) (w 0x941df83e50912 0xd2c2fb887300e6 0x9609e85bb0032 0x9601281f70d59)))))))) (q (q (q (q (q (w 0x17f41c8824d0415 0x943a488131062 0x16ec2c480230032 0x145188005027a) (w 0xf42c4801f0042 0x1cc01c4019800a 0x6600380050032 0x8612182ab0519)) (q (w 0x12ac0f4873d02c5 0x9340be81250b3e 0x1fe400987f308f2 0x21a4010806f00e6) (w 0x4f434585bb0696 0x14631800502fe 0x1162009c0051976 0x35400d84ef0092))) (q (q (w 0x4c518401b8b3e 0x8600c8005003e 0x23ec24d837906cd 0x49400d402382fe) (w 0xa4c044826f033a 0xde40c3836b0522 0x1cf423c8cb7077e 0x1ac3fc88010fe6)) (q (w 0x14440bf806f00e6 0x16ec1a588690ade 0x1465d8005027a 0x1c0108019003e) (w 0x1e00a80051462 0x3c5844019809a 0x1c09c81bd18f6 0x4d2007c019000a)))) (q (q (q (w 0x5fc255401986f2 0x7e65d80048037 0xee2010c503001d 0xc8c3e14025816e) (w 0x18dc0118479009a 0x9403780730392 0x6c023815502fe 0x21a41e9861b000e)) (q (w 0x7c09e85bb0696 0xcfa00dc021000a 0x2b3425e86630e7a 0x1ac584820d0412) (w 0x9b4012806f00e6 0x16ec1a588690a22 0x6c026817f027a 0x3c00380130ade))) (q (q (w 0x144002801f0042 0x540028a31000e 0x3e1308004800f 0x4e30080c517d1) (w 0x1ffc42f876b10b1 0x72431b80130192 0x1b2c378873d0292 0x2dc3fb817f18f6)) (q (w 0x44039800f016a 0xd2c43483d30d2e 0x140c035806506d6 0x1e1c002800701c6) (w 0x2c22007c00500e6 0xf4c30d800f036a 0x2c22007c0050a06 0x186c63d803d036e))))) (q (q (q (q (w 0x3c002850307a6 0x32dc00c83be801f 0x7c0bf87f90e7a 0xdac039834b10d2) (w 0x1c071800f00d6 0x11b41df4007800a 0x140038a30801f 0x1c282801c800f)) (q (w 0x14240034011807a 0x53c02680128033 0x31ec26a8b090027 0x6e0028aed00e6) (w 0xf4c35180c90661 0x6c039880119ba 0x141400280190022 0x1cc0024007800e))) (q (q (w 0x1c1fd80048023 0x1401380168033 0x5e0028c7b000e 0x120c1b3401b8a0a) (w 0xefc2e384bd06f2 0x83423c806f03f2 0x1fe4356813d0cb6 0x6c00887f70f72)) (q (w 0x9c002856f0a06 0x1e00b8511000e 0x23404580890cf9 0x7609e868b06d6) (w 0x234042808709f5 0x140c00b401d803a 0x7dc0fc800e802f 0x1fcc39e87f90d5a)))) (q (q (q (w 0x1400b80110fee 0x72007c0190036 0x1fcc39e87ff0192 0x64007858900e6) (w 0x1e00a8005000e 0xe00380110005 0x3e37882af0f0d 0x2d4004c009007d)) (q (w 0x4437887870fee 0x1fda00bc005000e 0x13b400085050012 0x443c3800f0a3a) (w 0x10140058005000e 0xf4000c003000a 0x401380168007 0x4c57640098a12))) (q (q (w 0x2e00080050022 0x1ac08085550949 0x1fec11d836b00de 0x1ffc22787f91002) (w 0x24001851d0022 0x1c282800b000a 0x400280271462 0x540008027002e)) (q (w 0x1c0a581948003 0x27800d0002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h79 h94 h95 h103 h107 h108 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2575758 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4113 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u119 Z1162 119),(R u34 Z2131 34),Z3572⟩,⟨(R Z404 u71 71),(R u94 (R u82 Z1331 82) 94),Z2538,Z3829⟩,⟨Z652,(R u94 Z1530 94),Z2805,Z3938⟩,⟨Z936,(R u98 Z1829 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4035⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1210,Z2239,Z3617⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),(R u119 Z2621 119),Z3868⟩,⟨(R u94 Z709 94),(R u94 Z1552 94),(R u119 Z2891 119),Z3957⟩,⟨(R u18 Z981 18),Z1898,(R u63 Z3265 63),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4164,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1236,Z2335,Z3706⟩,⟨(R u107 Z547 107),Z1424,Z2681,Z3900⟩,⟨(R u112 Z816 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨Z1027,(R u98 Z1949 98),Z3339,Z4073⟩⟩,⟨⟨(R Z298 u66 66),Z1277,Z2380,Z3792⟩,⟨(R Z617 u108 108),Z1446,(R u119 Z2739 119),Z3920⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2997,Z4017⟩,⟨Z1074,Z2070,Z3493,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1184,(R u98 Z2151 98),Z3578⟩,⟨(R u1 Z423 1),Z1343,(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z664,(R u94 Z1535 94),(R u127 (R u119 Z2843 119) 127),Z3943⟩,⟨Z948,(R Z1850 u108 108),Z3177,Z4040⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,(R Z2299 u61 61),Z3632⟩,⟨Z498,Z1395,(R u119 Z2633 119),Z3876⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R Z1629 u30 30) u31 31),Z2912,Z3981⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R u63 Z3271 63),Z4059⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1247,(R u112 Z2357 112),Z3738⟩,⟨(R Z559 u79 79),Z1428,Z2691,Z3905⟩,⟨Z820,(R u98 (R u65 Z1695 65) 98),Z2965,Z4005⟩,⟨Z1039,(R Z1979 u55 55),Z3424,Z4077⟩⟩,⟨⟨(R u7 Z310 7),Z1285,(R u112 Z2476 112),Z3800⟩,⟨(R u15 Z621 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2756,Z3924⟩,⟨(R u82 Z903 82),(R Z1770 u43 43),Z3015,Z4021⟩,⟨(R u18 Z1089 18),(R u107 Z2091 107),Z3505,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1190,(R u98 Z2163 98),Z3593⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R Z668 u79 79),(R u94 Z1540 94),Z2859,Z3947⟩,⟨Z960,Z1860,(R (R Z3200 u30 30) u61 61),Z4045⟩⟩,⟨⟨⟨Z173,Z4156,Z173,Z173⟩,Z1224,Z2309,Z3641⟩,⟨(R u15 Z513 15),Z1401,Z2653,Z3882⟩,⟨(R u15 Z779 15),(R u94 Z1644 94),(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),Z3319,Z4063⟩⟩,⟨⟨(R u65 Z226 65),Z1259,Z2362,Z3763⟩,⟨Z586,Z1433,Z2697,Z3911⟩,⟨(R Z824 u79 79),(R u98 Z1732 98),Z2972,Z4009⟩,⟨Z1051,Z2021,Z3460,Z4083⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R u18 Z1303 18),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3808⟩,⟨Z628,(R u94 Z1478 94),Z2767,(R Z3928 u103 103)⟩,⟨(R u82 Z910 82),(R Z1795 u103 103),Z3086,Z4027⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u107 Z2102 107),Z3536,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4144,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1199,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3613⟩,⟨(R u65 Z446 65),Z1375,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u94 Z700 94),(R u94 Z1546 94),(R Z2880 u55 55),Z3953⟩,⟨Z967,Z1877,(R u94 Z3222 94),Z4049⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,Z1228,(R (R Z2326 u111 111) u125 125),Z3668⟩,⟨(R u15 Z529 15),Z1412,Z2664,Z3886⟩,⟨(R u15 Z785 15),Z1659,Z2947,Z3991⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z3328,(R Z4067 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1265,(R u112 Z2368 112),Z3786⟩,⟨(R Z613 u108 108),Z1439,(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2991,Z4013⟩,⟨Z1063,(R u112 Z2055 112),Z3467,Z4091⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1323 82),Z2499,Z3823⟩,⟨(R u15 Z633 15),(R (R Z1499 u95 95) u125 125),Z2788,Z3934⟩,⟨Z917,(R u34 Z1802 34),(R Z3096 u59 59),Z4031⟩,⟨(R u7 Z1135 7),Z2115,Z3543,(R Z4109 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4125,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u119 Z1168 119),(R u34 Z2134 34),Z3574⟩,⟨Z406,(R u94 (R u82 Z1332 82) 94),Z2539,Z3830⟩,⟨Z653,(R u94 Z1532 94),(R u127 (R u119 Z2834 119) 127),Z3939⟩,⟨Z937,(R u98 Z1837 98),(R (R Z3121 u108 108) u123 123),Z4036⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1211,Z2243,Z3618⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),Z2623,Z3873⟩,⟨(R u94 Z713 94),Z1606,Z2897,Z3958⟩,⟨(R u18 Z983 18),(R Z1901 u103 103),(R u63 Z3266 63),Z4055⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,Z1239,Z2339,Z3733⟩,⟨(R u107 Z548 107),Z1425,Z2682,Z3901⟩,⟨Z817,(R u98 (R u65 Z1689 65) 98),(R Z2962 u123 123),Z3998⟩,⟨Z1032,Z1959,Z3341,Z4074⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1280,(R u63 Z2396 63),Z3793⟩,⟨Z618,Z1447,(R Z2751 u125 125),Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,Z2998,Z4018⟩,⟨Z1076,Z2074,Z3495,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4129,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1186,(R u98 Z2152 98),Z3579⟩,⟨(R u1 Z424 1),Z1344,(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨(R Z665 u79 79),(R u94 Z1536 94),(R u127 (R u119 Z2847 119) 127),Z3944⟩,⟨Z949,Z1852,Z3188,Z4042⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R Z2300 u61 61),Z3633⟩,⟨(R Z509 u66 66),Z1398,(R Z2644 u123 123),Z3879⟩,⟨(R (R u15 Z747 15) u31 31),(R (R Z1630 u30 30) u31 31),Z2920,Z3982⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R u63 Z3273 63),Z4060⟩⟩,⟨⟨(R u1 Z211 1),Z1248,(R u112 Z2358 112),Z3739⟩,⟨Z565,Z1429,Z2693,(R Z3906 u103 103)⟩,⟨(R u112 Z821 112),(R u34 Z1719 34),Z2966,Z4006⟩,⟨Z1043,Z2011,Z3434,Z4078⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1286,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3801⟩,⟨(R u15 Z622 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2757,Z3925⟩,⟨(R u82 Z906 82),(R u107 Z1780 107),Z3016,(R Z4022 u103 103)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u107 Z2093 107),Z3517,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R u107 Z2211 107),Z3594⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨(R Z670 u79 79),(R u94 Z1541 94),Z2871,Z3948⟩,⟨Z961,Z1866,(R (R Z3201 u30 30) u61 61),Z4046⟩⟩,⟨⟨⟨Z174,Z4157,Z174,Z174⟩,Z1225,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨(R u15 Z517 15),Z1404,Z2654,Z3883⟩,⟨(R u15 Z780 15),(R u94 Z1646 94),(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z3321,Z4064⟩⟩,⟨⟨(R u65 Z227 65),Z1260,Z2363,Z3773⟩,⟨Z597,Z1436,Z2700,Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2977,Z4010⟩,⟨Z1052,(R u112 Z2051 112),Z3462,Z4084⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u82 Z1316 82),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3810⟩,⟨(R u15 Z630 15),(R u94 Z1479 94),Z2768,Z3930⟩,⟨(R u82 Z912 82),Z1799,(R Z3092 u59 59),Z4028⟩,⟨Z1129,(R u107 Z2103 107),Z3538,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4145,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3614⟩,⟨(R u65 Z447 65),Z1381,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u94 Z703 94),(R u94 Z1547 94),(R Z2881 u55 55),Z3954⟩,⟨Z970,Z1886,(R (R Z3224 u125 125) u128 128),Z4050⟩⟩,⟨⟨⟨Z187,Z4161,Z187,Z187⟩,Z1230,(R Z2327 u125 125),Z3680⟩,⟨(R Z536 u43 43),Z1413,Z2665,Z3895⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),Z2948,Z3992⟩,⟨Z1021,(R u98 Z1943 98),Z3333,Z4069⟩⟩,⟨⟨(R Z244 u71 71),Z1268,(R u112 Z2369 112),Z3787⟩,⟨(R Z614 u108 108),Z1440,(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2992,Z4014⟩,⟨Z1064,(R u112 Z2057 112),Z3488,Z4092⟩⟩,⟨⟨(R Z401 u71 71),(R u94 (R u82 Z1325 82) 94),Z2513,Z3826⟩,⟨(R u15 Z634 15),(R u94 Z1527 94),Z2794,Z3935⟩,⟨Z924,(R u34 Z1811 34),Z3112,Z4032⟩,⟨(R u7 Z1141 7),Z2117,Z3545,(R Z4110 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2137 34),Z3575⟩,⟨(R u1 Z420 1),(R u82 Z1334 82),Z2541,Z3832⟩,⟨Z654,(R u94 Z1533 94),(R u127 (R u119 Z2837 119) 127),Z3941⟩,⟨Z938,(R u98 Z1838 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,Z2276,Z3619⟩,⟨Z471,(R (R Z1393 u95 95) u123 123),(R u119 Z2626 119),Z3874⟩,⟨(R u94 Z716 94),Z1623,Z2904,Z3959⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R u63 Z3268 63),Z4057⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4166,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1242,Z2349,Z3735⟩,⟨(R u107 Z554 107),Z1426,Z2683,Z3902⟩,⟨(R u112 Z818 112),(R u98 (R u65 Z1692 65) 98),(R Z2963 u125 125),Z4002⟩,⟨Z1037,(R u7 Z1965 7),Z3351,Z4075⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1282,(R u63 (R u15 Z2398 15) 63),Z3795⟩,⟨(R u15 Z619 15),Z1464,Z2753,Z3922⟩,⟨(R u82 Z901 82),Z1765,Z3003,Z4019⟩,⟨(R u18 Z1077 18),Z2083,Z3496,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1187,(R u98 Z2160 98),Z3589⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨(R Z666 u79 79),(R u94 Z1538 94),(R u127 (R u119 Z2850 119) 127),Z3945⟩,⟨Z951,Z1854,(R Z3198 u61 61),Z4043⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4154,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1222,(R Z2302 u61 61),Z3635⟩,⟨(R Z510 u66 66),Z1399,Z2647,Z3880⟩,⟨Z777,(R Z1631 u31 31),Z2922,Z3983⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z3317,Z4061⟩⟩,⟨⟨(R u1 Z213 1),Z1251,(R u112 Z2359 112),Z3741⟩,⟨Z568,Z1430,Z2695,Z3908⟩,⟨(R u112 Z822 112),(R u34 (R Z1729 u2 2) 34),Z2969,Z4007⟩,⟨Z1044,Z2014,Z3451,(R Z4079 u103 103)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1288,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3803⟩,⟨Z625,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2761,Z3926⟩,⟨(R u82 Z907 82),(R u107 Z1781 107),Z3017,Z4024⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u107 Z2094 107),Z3521,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4142,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1192,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3595⟩,⟨(R u65 Z441 65),Z1369,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z671,(R u94 Z1542 94),Z2872,(R Z3949 u103 103)⟩,⟨Z964,Z1867,Z3220,Z4047⟩⟩,⟨⟨⟨Z175,Z4158,Z175,Z175⟩,Z1226,(R Z2324 u111 111),Z3644⟩,⟨(R u15 Z518 15),Z1406,Z2655,Z3884⟩,⟨(R u15 Z782 15),Z1649,(R (R Z2938 u59 59) u61 61),Z3987⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),Z3325,Z4065⟩⟩,⟨⟨(R u65 Z237 65),Z1262,Z2365,Z3774⟩,⟨Z599,Z1437,Z2710,Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2978,Z4011⟩,⟨Z1058,(R u112 Z2052 112),Z3464,Z4088⟩⟩,⟨⟨(R u7 Z323 7),(R u94 (R u82 Z1319 82) 94),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3813⟩,⟨(R u15 Z631 15),(R u94 Z1481 94),Z2776,Z3932⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R Z3093 u59 59),Z4029⟩,⟨Z1130,(R u107 Z2106 107),Z3539,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3615⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u94 Z705 94),(R u94 Z1548 94),(R Z2883 u55 55),Z3955⟩,⟨(R u18 Z972 18),Z1887,(R u63 Z3235 63),Z4051⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4162,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1231,(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨(R u107 Z542 107),Z1421,Z2673,Z3896⟩,⟨Z791,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨Z1023,(R u98 Z1944 98),Z3335,Z4071⟩⟩,⟨⟨Z276,Z1273,(R u112 Z2370 112),Z3789⟩,⟨(R Z615 u108 108),Z1441,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2994,Z4015⟩,⟨Z1069,(R Z2060 u103 103),Z3489,Z4093⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1328 82),Z2525,Z3827⟩,⟨Z650,(R u94 Z1528 94),Z2802,Z3936⟩,⟨Z926,(R u98 Z1826 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4033⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2122 34),Z3553,(R Z4111 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u98 Z2148 98),Z3577⟩,⟨(R u1 Z421 1),Z1341,(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z663,(R u94 Z1534 94),(R u127 (R u119 Z2841 119) 127),Z3942⟩,⟨Z941,(R u98 Z1841 98),(R (R Z3123 u108 108) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R Z2297 u61 61),Z3620⟩,⟨Z486,Z1394,(R u119 Z2632 119),Z3875⟩,⟨Z719,(R (R Z1628 u30 30) u31 31),(R Z2911 u128 128),Z3960⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),(R u63 Z3269 63),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4167,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1245,(R u112 Z2356 112),Z3737⟩,⟨(R u107 Z558 107),Z1427,Z2690,Z3903⟩,⟨(R u112 Z819 112),(R u98 (R u65 Z1694 65) 98),(R (R Z2964 u123 123) u125 125),Z4004⟩,⟨Z1038,(R u7 Z1971 7),Z3385,Z4076⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),Z1283,(R u63 (R u15 Z2402 15) 63),Z3799⟩,⟨(R u15 Z620 15),(R (R Z1468 u30 30) u31 31),Z2755,Z3923⟩,⟨(R u82 Z902 82),(R Z1768 u43 43),Z3004,Z4020⟩,⟨(R u18 Z1083 18),(R Z2088 u43 43),Z3500,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4131,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1189,(R u98 Z2161 98),Z3591⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3841⟩,⟨(R Z667 u79 79),(R u94 Z1539 94),(R u119 (R Z2855 u103 103) 119),Z3946⟩,⟨Z952,Z1855,(R (R Z3199 u30 30) u61 61),Z4044⟩⟩,⟨⟨⟨Z172,Z4155,Z172,Z172⟩,Z1223,Z2307,Z3639⟩,⟨Z512,Z1400,Z2652,Z3881⟩,⟨(R u15 Z778 15),(R u94 Z1643 94),(R (R Z2933 u59 59) u61 61),Z3984⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z3318,Z4062⟩⟩,⟨⟨(R u65 Z225 65),Z1254,Z2361,Z3756⟩,⟨Z569,Z1432,Z2696,Z3910⟩,⟨(R u112 Z823 112),(R u98 Z1730 98),Z2971,Z4008⟩,⟨Z1046,Z2017,Z3458,(R Z4080 u103 103)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u18 Z1290 18),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3806⟩,⟨Z627,(R (R Z1473 u31 31) u61 61),Z2762,Z3927⟩,⟨(R u82 Z909 82),(R u107 Z1792 107),Z3071,Z4026⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2096,Z3524,Z4102⟩⟩⟩,⟨⟨⟨⟨Z88,Z4143,Z88,Z88⟩,Z1197,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3596⟩,⟨(R u65 Z443 65),Z1370,Z2594,Z3858⟩,⟨(R Z694 u30 30),(R u94 Z1545 94),Z2875,Z3951⟩,⟨Z966,Z1868,(R u94 Z3221 94),Z4048⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,Z1227,(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨(R u15 Z524 15),Z1407,Z2656,Z3885⟩,⟨(R u15 Z783 15),(R (R Z1657 u95 95) u128 128),Z2946,Z3988⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),Z3327,Z4066⟩⟩,⟨⟨(R u65 Z238 65),Z1264,(R u112 Z2367 112),Z3784⟩,⟨Z612,Z1438,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2989,Z4012⟩,⟨Z1059,(R u112 Z2054 112),Z3465,Z4090⟩⟩,⟨⟨Z398,(R u82 Z1322 82),Z2488,Z3817⟩,⟨(R u15 Z632 15),Z1490,Z2779,Z3933⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R Z3094 u59 59),Z4030⟩,⟨(R u7 Z1132 7),Z2109,Z3540,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1205,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3616⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u94 Z707 94),(R u94 Z1551 94),(R Z2884 u55 55),Z3956⟩,⟨(R u18 Z974 18),Z1888,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4052⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1235,Z2329,Z3686⟩,⟨Z546,Z1423,Z2678,Z3899⟩,⟨Z814,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨Z1025,(R u98 Z1948 98),Z3337,Z4072⟩⟩,⟨⟨(R Z296 u66 66),Z1274,(R u112 Z2371 112),Z3791⟩,⟨(R Z616 u108 108),Z1442,Z2736,Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R Z1745 u66 66) 98),Z2995,Z4016⟩,⟨Z1072,Z2064,Z3491,Z4094⟩⟩,⟨⟨(R Z403 u71 71),(R u82 Z1329 82),Z2537,Z3828⟩,⟨Z651,(R u94 Z1529 94),Z2804,Z3937⟩,⟨Z935,(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z4034⟩,⟨(R u119 Z1159 119),(R u34 Z2125 34),Z3560,(R Z4112 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
