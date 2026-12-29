import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2572782 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 786467) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 53331750363153) (lf 25636634718)) (node (node (lf 114910844559501) (lf 14362001475) (lf 114910844559501) (lf 114910844559501)) (lf 92487031319405306755432466) (lf 1777753) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 6510338139) (lf 3342697)) (node (lf 2214846487) (lf 12027664485213765386246) (lf 62129454063665) (lf 10200793112))) (node (node (node (lf 13355786375) (lf 12885426222) (lf 13355786375) (lf 13355786375)) (lf 94569476931722) (lf 120410953392339) (lf 3293443)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 136903762043081) (lf 3440961)) (node (lf 7969822186296669536392) (lf 172627285393434) (lf 1859683) (lf 3359091)) (node (lf 53328528777233) (lf 14564270279) (lf 134156727763122) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 119858981978166) (lf 1138699) (lf 1138699)) (lf 3154468903) (lf 6241853525) (lf 3211543)) (node (node (lf 954862087250813074) (lf 16912449632) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146124410372118) (lf 121510733439179) (lf 3342667)) (node (lf 50031738707987) (lf 16980123829) (lf 66528037642343) (lf 3391869)) (node (lf 811043) (lf 13758980235) (lf 139104664576213) (lf 133051376877596))) (node (node (node (lf 95117487743115) (lf 12483117114) (lf 95117487743115) (lf 95117487743115)) (lf 106114751733905) (lf 48934106587207) (lf 3227941)) (node (node (lf 47832446984199) (lf 16241279088) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023607) (lf 68725987057749) (lf 3375457)) (node (lf 10478164982626875818004) (lf 12953526449) (lf 1630361895557480490) (lf 9664053264)) (node (lf 30239724199943) (lf 13758980237) (lf 136905641107641) (lf 917534)))) (node (node (node (node (lf 1204363) (lf 868387) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 14027399313) (lf 8658067521)) (node (node (lf 936845490254913676) (lf 868419) (lf 936845490254913676) (lf 936845490254913676)) (lf 102816619585683) (lf 66526963769431) (lf 3277113)) (node (lf 101715094462613) (lf 106115288703129) (lf 6376087583) (lf 3457387)) (node (lf 18144022470681) (lf 118210990497927) (lf 13577380161131920359472) (lf 100065759117336))) (node (node (node (lf 891803995751907463) (lf 786478) (lf 891803995751907463) (lf 891803995751907463)) (lf 7315267629) (lf 133605361377491) (lf 3482023)) (node (node (lf 14161207443) (lf 14630568026) (lf 14161207443) (lf 14161207443)) (lf 16443154611) (lf 136903761928345) (lf 3547567)) (node (lf 17044376608787) (lf 12550824091) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 53330676293657) (lf 15638077641) (lf 66528306159701) (lf 10469359644))) (node (node (node (lf 352267) (lf 12214681654) (lf 352267) (lf 352267)) (lf 62125695688749) (lf 14564368595) (lf 3490073)) (node (node (lf 30238247673875) (lf 16241279077) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 120960977617098) (lf 3342675)) (node (lf 102814874558603) (lf 16980025501) (lf 66527500754985) (lf 3359103)) (node (lf 1859747) (lf 1679437) (lf 1117027414004367540) (lf 1335326))) (node (node (node (lf 112710479126669) (lf 138550948364346) (lf 112710479126669) (lf 112710479126669)) (lf 105564995911824) (lf 12617996333166656897046) (lf 3359023)) (node (node (lf 118207768879251) (lf 138554706460786) (lf 118207768879251) (lf 118207768879251)) (lf 35737953542169) (lf 68725987057693) (lf 3490145)) (node (lf 10805813403) (lf 614467) (lf 62129722712109) (lf 9664225296)) (node (lf 100616656707719) (lf 15906611405) (lf 1121530463204868280) (lf 376867)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 63228026200147) (lf 8657969249)) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (lf 6863008549520194945170) (lf 66526963769429) (lf 3391803)) (node (lf 101715094462601) (lf 136902151184553) (lf 53332555800609) (lf 3285391)) (node (lf 18144022437905) (lf 5436416071) (lf 64329148424243) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 917550) (lf 92919001325703) (lf 92919001325703)) (lf 11611234445) (lf 981902380739747986) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 136354072559706) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482901) (lf 1794139) (lf 3260741)) (node (lf 32437539397651) (lf 12953542813) (lf 893029) (lf 3252619)) (node (lf 106113677893777) (lf 15638012041) (lf 68727597867093) (lf 10469531676))) (node (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (lf 62126769446959) (lf 14832836821) (lf 3522845)) (node (node (lf 30238247673863) (lf 917606) (lf 30238247673863) (lf 30238247673863)) (lf 101167352037526) (lf 120410617757850) (lf 3539287)) (node (lf 120409073868939) (lf 1135009372759752860) (lf 136904835670185) (lf 3473791)) (node (lf 1417385) (lf 6241787981) (lf 66528306077785) (lf 12885426206))) (node (node (node (lf 2080514055) (lf 12885688384) (lf 2080514055) (lf 2080514055)) (lf 63225878454323) (lf 119311441748119) (lf 3162419)) (node (lf 118209782145171) (lf 66524279021593) (lf 121510733455517) (lf 3309923)) (node (lf 121506840682645) (lf 11953940565911115726914) (lf 68727060930605) (lf 9664503824)) (node (lf 3825541159) (lf 1712331) (lf 68727329366109) (lf 12482723875)))) (node (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 58827026554891) (lf 63228026183699) (lf 3187075)) (node (node (lf 3422773267) (lf 14362132566) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 66526963769369) (lf 3522875)) (node (lf 119309428007049) (lf 9150449853405299277976) (lf 106390194929471084095537184) (lf 3457393)) (node (lf 53328528793617) (lf 7047094345) (lf 1666395090623021106) (lf 10201382936))) (node (node (node (lf 110512261177481) (lf 102266795671606) (lf 110512261177481) (lf 110512261177481)) (lf 1941677) (lf 1744981) (lf 3490067)) (node (node (lf 86321931657363) (lf 868448) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796951) (lf 12765570287955625001034) (lf 3211591)) (node (lf 50029859659795) (lf 12550774941) (lf 1612345848116297766) (lf 3539321)) (node (lf 105563922071696) (lf 58829979607051) (lf 112434676557187076642734132) (lf 10469810204))) (node (node (node (lf 13624500363) (lf 119859250413626) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 14832803989) (lf 3490079)) (node (node (lf 47832446984211) (lf 917610) (lf 47832446984211) (lf 47832446984211)) (lf 31339772813337) (lf 68725987057755) (lf 3490139)) (node (lf 981886983818403978) (lf 1441222253865271344) (lf 59930565173291) (lf 85771570872336)) (node (lf 1368103) (lf 7315496973) (lf 13872528070710125199416) (lf 786462))) (node (node (node (lf 3154370567) (lf 12885819456) (lf 3154370567) (lf 3154370567)) (lf 63225610002451) (lf 118761685926038) (lf 3359031)) (node (lf 963870386017198226) (lf 101717107974297) (lf 139103053717661) (lf 3424615)) (node (lf 14832345237) (lf 14228750536) (lf 15906472108) (lf 133050571571216)) (node (lf 11879653543) (lf 1712209) (lf 1711438235534458972) (lf 14362001443))))) (node (node (node (node (node (lf 1138823) (lf 1335392) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 62128917192721) (lf 8658067577)) (node (node (lf 792721505079361672) (lf 14630469699) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619602099) (lf 53332287348821) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 6510338135) (lf 3359083)) (node (lf 2080595991) (lf 12027736542807803314182) (lf 13577380161132188991568) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 548910) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 133605092925651) (lf 3326211)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 12416622771) (lf 119311441666201) (lf 3473729)) (node (lf 7969822190145161576584) (lf 172627285327898) (lf 63229100089443) (lf 3391859)) (node (lf 53330676293661) (lf 15638012103) (lf 133605831098546) (lf 138548666662936))) (node (node (node (lf 106507) (lf 12214599734) (lf 106507) (lf 106507)) (lf 1360113478899417126) (lf 7852466261) (lf 3277079)) (node (node (lf 954862087519248530) (lf 835685) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 121510733439131) (lf 3178833)) (node (lf 85232590831888008332066826) (lf 12953428125) (lf 62129454243913) (lf 3416479)) (node (lf 1368227) (lf 120410282221707) (lf 139104933028053) (lf 136349911810076))) (node (node (node (lf 112709673787531) (lf 12483166266) (lf 112709673787531) (lf 112709673787531)) (lf 105564995944616) (lf 48934106587159) (lf 3260709)) (node (node (lf 84023517438318590189256710) (lf 16643981424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772715033) (lf 53332555767837) (lf 3408225)) (node (lf 10478164982626875817996) (lf 12953460897) (lf 1941613) (lf 100065222246416)) (node (lf 56628540203047) (lf 14832771277) (lf 136905574121688) (lf 16241279006)))) (node (node (node (node (lf 1335435) (lf 1335402) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 114912656949392) (lf 8658034801)) (node (node (lf 936845490254913672) (lf 917571) (lf 936845490254913672) (lf 936845490254913672)) (lf 133603213631667) (lf 53332287348761) (lf 3309881)) (node (lf 119307280507029) (lf 136902151184565) (lf 6376054815) (lf 3178861)) (node (lf 18144022470673) (lf 14430036103) (lf 1990771) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 827438) (lf 1122313) (lf 1122313)) (lf 7315234829) (lf 120410953375891) (lf 3514795)) (node (node (lf 12013756563) (lf 14630600794) (lf 12013756563) (lf 12013756563)) (lf 1515701) (lf 1117012018962530504) (lf 3178821)) (node (lf 17044376608779) (lf 102816283967642) (lf 1859746) (lf 3277173)) (node (lf 53330676293649) (lf 14027399305) (lf 66528306159669) (lf 100066027552796))) (node (node (node (lf 614411) (lf 12214730806) (lf 614411) (lf 614411)) (lf 35737416622121) (lf 14832804051) (lf 3277083)) (node (node (lf 17044108140551) (lf 16643981413) (lf 17044108140551) (lf 17044108140551)) (lf 101167352135846) (lf 990912328639266970) (lf 3359063)) (node (lf 120407060603019) (lf 16979959965) (lf 66528037642313) (lf 3383707)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 1135041812513849524) (lf 376862))) (node (node (node (lf 918828891648401546) (lf 12885450816) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 12617996333166656798742) (lf 3440943)) (node (node (lf 100615582834823) (lf 138555109113976) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023605) (lf 68725718491165) (lf 3514795)) (node (lf 121506840682651) (lf 680003) (lf 68726792478797) (lf 117657408552976)) (node (lf 100066833784994) (lf 14832738445) (lf 136904768684216) (lf 1335342)))) (node (node (node (node (lf 188423) (lf 16241680498) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 63227623530515) (lf 8657969217)) (node (node (lf 1812127763) (lf 119861129461846) (lf 1812127763) (lf 1812127763)) (lf 8929061901273753084066) (lf 53332287332377) (lf 3440955)) (node (lf 119307280507017) (lf 136902151184537) (lf 53332555735073) (lf 3375473)) (node (lf 35736342749209) (lf 5973286983) (lf 1666395641519816786) (lf 119856968712216))) (node (node (node (lf 110511187370119) (lf 16241279022) (lf 110511187370119) (lf 110511187370119)) (lf 1450157) (lf 1089988771796639890) (lf 3211535)) (node (node (lf 46731190509587) (lf 138553095848026) (lf 46731190509587) (lf 46731190509587)) (lf 2007221) (lf 51133398278219) (lf 3293509)) (node (lf 32437539397643) (lf 16980123835) (lf 958565) (lf 3375481)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 68727597867061) (lf 117658213859356))) (node (node (node (lf 10403029131) (lf 105565599039546) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 16443449557) (lf 3359007)) (node (node (lf 47832447000599) (lf 16241279078) (lf 47832447000599) (lf 47832447000599)) (lf 100617260679318) (lf 1810525) (lf 3211609)) (node (lf 837755303000948874) (lf 1135012671294636188) (lf 16644907176) (lf 3506559)) (node (lf 1482921) (lf 7315529805) (lf 66528305946681) (lf 548894))) (node (node (node (lf 3154255879) (lf 12885729344) (lf 3154255879) (lf 3154255879)) (lf 63225475784723) (lf 119311441649815) (lf 3277107)) (node (lf 118209782145159) (lf 94298575369917379513745432) (lf 139103053766861) (lf 3342691)) (node (lf 10805813389) (lf 1679561) (lf 68726792233005) (lf 9664512016)) (node (lf 3825606697) (lf 1712327) (lf 14020102025498824900700) (lf 12483584058)))) (node (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 102157552558725185994768402) (lf 3195139)) (node (node (lf 5570256915) (lf 14362165334) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 6789122479188201341064) (lf 1531963) (lf 106390194929471084095471648) (lf 3482023)) (node (lf 53330676293663) (lf 7047159881) (lf 134706483585203) (lf 10201415704))) (node (node (node (lf 900812294115631238) (lf 105565330604086) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189349415) (lf 5973385299) (lf 3178773)) (node (node (lf 117108257235091) (lf 917600) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3342663)) (node (lf 32437673615371) (lf 16980074669) (lf 1612345848116068390) (lf 3187075)) (node (lf 319523) (lf 12175256454401242972170) (lf 139104933028083) (lf 10469818396))) (node (node (node (lf 909820593553113227) (lf 12483035194) (lf 909820593553113227) (lf 909820593553113227)) (lf 62126769446953) (lf 16443416725) (lf 3522847)) (node (node (lf 30238650327047) (lf 16241279082) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 53332555816989) (lf 3539291)) (node (lf 981886983751221386) (lf 1441222253865271328) (lf 1630362445917470794) (lf 9663922192)) (node (lf 30239724216359) (lf 14027432139) (lf 13872528070710125068344) (lf 827422))) (node (node (node (lf 1215988393138274310) (lf 133053792796736) (lf 1215988393138274310) (lf 1215988393138274310)) (lf 63225878437907) (lf 972895731106496662) (lf 3408183)) (node (lf 963870386017198214) (lf 136901614297269) (lf 139103053652125) (lf 3457383)) (node (lf 8117288054694580748428) (lf 1630279) (lf 62129722695761) (lf 136349106503696)) (node (lf 12416524455) (lf 62128917192781) (lf 16980549853) (lf 14362632278))))) (node (node (node (node (node (lf 1204359) (lf 835619) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 12396716465226405969936) (lf 8658067569)) (node (node (lf 936836693155217544) (lf 786499) (lf 936836693155217544) (lf 936836693155217544)) (lf 133602945179827) (lf 66526426882133) (lf 3178809)) (node (lf 88520954929301) (lf 136901614297257) (lf 6510338079) (lf 3391851)) (node (lf 10551960966121102983190) (lf 14430052551) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 14362001454) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 118211795902611) (lf 3350935)) (node (node (lf 10403111059) (lf 14630518874) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 136903762043033) (lf 3506497)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 35736342700049) (lf 13490512009) (lf 2007157) (lf 10469228572))) (node (node (node (lf 2885787659) (lf 12214640694) (lf 2885787659) (lf 2885787659)) (lf 1450033) (lf 7852499029) (lf 3375385)) (node (node (lf 1237015) (lf 868453) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 121510733373595) (lf 3244369)) (node (lf 102814874558611) (lf 16980123821) (lf 62129454243881) (lf 3473789)) (node (lf 1400995) (lf 14698504331) (lf 139104933028021) (lf 138548935098396))) (node (node (node (lf 112710479093899) (lf 133053390143546) (lf 112710479093899) (lf 112710479093899)) (lf 97318323159184) (lf 47834326425623) (lf 3309861)) (node (node (lf 84023517546404981246148614) (lf 16912449648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136297) (lf 68725987057741) (lf 3440993)) (node (lf 10478164982626875768844) (lf 106115221553312) (lf 68727060930667) (lf 102264245534736)) (node (lf 56628003266567) (lf 15906513101) (lf 136905574121656) (lf 16643981342)))) (node (node (node (node (lf 1335443) (lf 917539) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1728595) (lf 8658034785)) (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133602945163411) (lf 66526426882121) (lf 3326265)) (node (lf 101715631349911) (lf 136901614280857) (lf 53332690018385) (lf 3244397)) (node (lf 35736342749213) (lf 117661167575174) (lf 64329148555347) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 835630) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 133605092909203) (lf 3547567)) (node (node (lf 14161240211) (lf 14630649946) (lf 14161240211) (lf 14161240211)) (lf 12416622741) (lf 977398781112287384) (lf 3195205)) (node (lf 32437673631771) (lf 12953542837) (lf 827491) (lf 3309941)) (node (lf 88521223381137) (lf 15638143177) (lf 68727329415253) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 133053121708086) (lf 2885902347) (lf 2885902347)) (lf 62125695688745) (lf 16443416787) (lf 3391773)) (node (node (lf 30238650343447) (lf 16912449637) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135830) (lf 120960977617050) (lf 3424599)) (node (lf 120409073885339) (lf 864793395117523100) (lf 66528037642281) (lf 3408255)) (node (lf 1384611) (lf 6241755211) (lf 1135043461982617780) (lf 12214255646))) (node (node (node (lf 918828892453707914) (lf 117660629778496) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3457327)) (node (lf 118207768879239) (lf 66524816023593) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 10537361549) (lf 811075) (lf 68726792478765) (lf 119856431841296)) (node (lf 92370185240710) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 12214255651)))) (node (node (node (node (lf 319495) (lf 16643981347) (lf 319495) (lf 319495)) (lf 32438747488267) (lf 63228026216531) (lf 8657838145)) (node (node (lf 3422740499) (lf 14362083414) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3473723)) (node (lf 119309428007063) (lf 136901614182553) (lf 53332287299617) (lf 3408241)) (node (lf 53328528793625) (lf 7047028807) (lf 1666395641519816754) (lf 10201333784))) (node (node (node (lf 92919001391241) (lf 16643981358) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 1089990970819895442) (lf 3244303)) (node (node (lf 10182981059645284720658) (lf 827488) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1499191) (lf 51133398278171) (lf 3342661)) (node (lf 50031738724379) (lf 12550840477) (lf 57731273482279) (lf 3424633)) (node (lf 88521156264080) (lf 1663051) (lf 112434528969722038816768052) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 12482797626) (lf 13624254603) (lf 13624254603)) (lf 35737416605713) (lf 14564368533) (lf 3408159)) (node (node (lf 30238650327059) (lf 16643981414) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 53332555817045) (lf 3359067)) (node (lf 981870491076804746) (lf 1581121) (lf 15638003880) (lf 3539327)) (node (lf 1482925) (lf 5436448781) (lf 66527500640313) (lf 14362001438))) (node (node (node (lf 3154370577) (lf 12885737536) (lf 3154370577) (lf 3154370577)) (lf 32439284424723) (lf 118211661586583) (lf 3309875)) (node (lf 819738705199775878) (lf 94300641436780481642561560) (lf 121510733389981) (lf 3359079)) (node (lf 14832378013) (lf 1745097) (lf 110016824868412175078228012) (lf 9664544784)) (node (lf 7046832169) (lf 1663175) (lf 1711438235534524524) (lf 12885426211)))) (node (node (node (node (lf 10134560903) (lf 12214255662) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 102158438002440724053245970) (lf 3227907)) (node (node (lf 5570453523) (lf 14362214486) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 136903762043093) (lf 3375425)) (node (lf 7969714099905612644488) (lf 32439015923739) (lf 106390194929471083827036192) (lf 3506545)) (node (lf 35736342732825) (lf 7047028745) (lf 134156727894226) (lf 10201464856))) (node (node (node (lf 900812294652502150) (lf 12214362166) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288719403) (lf 6241820755) (lf 3326229)) (node (node (lf 99516339658901) (lf 16241279072) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3162443)) (node (lf 50029859659787) (lf 16980074653) (lf 1612345298024710182) (lf 3219847)) (node (lf 352291) (lf 12175328511995280900106) (lf 136905641320661) (lf 10469851164))) (node (node (node (lf 9887797121270329483274) (lf 12483076154) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62126769446929) (lf 9003002018649834406036) (lf 3178789)) (node (node (lf 47830836371463) (lf 16643981418) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558569) (lf 68725718605901) (lf 3244381)) (node (lf 1286173) (lf 1441222253865205792) (lf 1630362445917470762) (lf 9663963152)) (node (lf 56628003282983) (lf 14832738507) (lf 13872528070709319761976) (lf 835614))) (node (node (node (lf 1215997189231296518) (lf 136352327729216) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 92484965266054652776169490) (lf 118761685827734) (lf 3424567)) (node (lf 963870385950048390) (lf 106115288719529) (lf 995415378645057692) (lf 3178857)) (node (lf 18144022454295) (lf 56630687899719) (lf 62129722695729) (lf 138548129792016)) (node (lf 11342766217) (lf 53331750395921) (lf 139104597410012) (lf 14630469667))))) (node (node (node (node (node (lf 1335431) (lf 1335398) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 14027432081) (lf 8658067553)) (node (node (lf 936845489248239752) (lf 835651) (lf 936845489248239752) (lf 936845489248239752)) (lf 102816485367955) (lf 53332287348809) (lf 3211577)) (node (lf 84122774184073) (lf 136901614297241) (lf 6376087639) (lf 3441003)) (node (lf 1318945) (lf 13490512007) (lf 13577380161132188794928) (lf 10200924184))) (node (node (node (lf 13356032135) (lf 14630469678) (lf 13356032135) (lf 13356032135)) (lf 7315234859) (lf 133605361361107) (lf 3449251)) (node (node (lf 12013723795) (lf 14630559834) (lf 12013723795) (lf 12013723795)) (lf 12148170901) (lf 136903762026649) (lf 3522881)) (node (lf 1269787) (lf 12550824107) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 53328528744465) (lf 14564335817) (lf 68727597867123) (lf 10940022812))) (node (node (node (lf 221195) (lf 12214648886) (lf 221195) (lf 221195)) (lf 35737416622125) (lf 7852433429) (lf 3424537)) (node (node (lf 17044108140563) (lf 917605) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 120410684874907) (lf 3162451)) (node (lf 120407060603027) (lf 16980123805) (lf 66527500755017) (lf 3539325)) (node (lf 1466531) (lf 119860459298954) (lf 1135043461982863540) (lf 286750))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (lf 105564995944592) (lf 12617996333166656897094) (lf 3326245)) (node (node (lf 100615582834835) (lf 136355683172466) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 53332555702301) (lf 3473761)) (node (lf 88521223397525) (lf 581699) (lf 62129722712141) (lf 105562780467216)) (node (lf 56628540137479) (lf 14027432077) (lf 136905573990584) (lf 16912449566)))) (node (node (node (node (lf 89070240874630) (lf 1335408) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 63227757764691) (lf 8658034753)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 133603213598867) (lf 66526426882073) (lf 3359035)) (node (lf 119307817394327) (lf 106115288604825) (lf 53332555800657) (lf 3342701)) (node (lf 53328528793629) (lf 1646665) (lf 64329148555315) (lf 10201096216))) (node (node (node (lf 110510650499207) (lf 868398) (lf 110510650499207) (lf 110510650499207)) (lf 1417387) (lf 133605361344659) (lf 3383707)) (node (node (lf 14161436819) (lf 133055537627226) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 1117012018828214424) (lf 3227973)) (node (lf 50029859676187) (lf 12953542829) (lf 860261) (lf 3342709)) (node (lf 106113677893785) (lf 14564270217) (lf 68727329415221) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 35737416622097) (lf 14295916693) (lf 3490077)) (node (node (lf 47830836387863) (lf 868454) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 120960977551514) (lf 3490135)) (node (lf 120409073868947) (lf 1135012671697354924) (lf 108807751488355205353373736) (lf 3441023)) (node (lf 1417379) (lf 7315497035) (lf 2039929) (lf 12482723870))) (node (node (node (lf 2080514059) (lf 119859653066816) (lf 2080514059) (lf 2080514059)) (lf 63225610018867) (lf 119311441748167) (lf 3522863)) (node (lf 118209782161559) (lf 66524816023577) (lf 139103053766869) (lf 3162467)) (node (lf 14832345243) (lf 696393) (lf 68727060930637) (lf 9664462864)) (node (lf 1384489) (lf 14027415751) (lf 2072701) (lf 12215148598)))) (node (node (node (node (lf 581639) (lf 16644333688) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 63227757748243) (lf 3162371)) (node (node (lf 5570224147) (lf 14362124374) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3506491)) (node (lf 119307280490633) (lf 9150449853405433594024) (lf 106390194929471084095537232) (lf 3441009)) (node (lf 35736342749201) (lf 5973352521) (lf 1666395641519685682) (lf 10201374744))) (node (node (node (lf 110511187435657) (lf 16912449582) (lf 110511187435657) (lf 110511187435657)) (lf 1417357) (lf 1089990970954113170) (lf 3326223)) (node (node (lf 10182981059645553156114) (lf 835680) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 31339772796967) (lf 51133398212635) (lf 3162439)) (node (lf 32437673615379) (lf 16980074677) (lf 1612345848116297798) (lf 3449251)) (node (lf 105563922071704) (lf 58829979623499) (lf 112434676543674628493180980) (lf 10469769244))) (node (node (node (lf 13624369291) (lf 117660227125306) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 16443482325) (lf 3440927)) (node (node (lf 47830836371475) (lf 16912449638) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558581) (lf 53332555817037) (lf 3391835)) (node (lf 981886983818403986) (lf 35737953509409) (lf 59930565173323) (lf 83572547584016)) (node (lf 98967590600866) (lf 7315628109) (lf 13872528070710125199448) (lf 14630469662))) (node (node (node (lf 3154370571) (lf 12885770304) (lf 3154370571) (lf 3154370571)) (lf 63225878470707) (lf 118761685926086) (lf 3326259)) (node (lf 963853893275631750) (lf 106115288719541) (lf 139103053766813) (lf 3408231)) (node (lf 10537312397) (lf 1745101) (lf 110016824881924623227781164) (lf 9664593936)) (node (lf 7046897705) (lf 13960298694) (lf 1711438235534524508) (lf 12886237248)))) (node (node (node (node (lf 11208302727) (lf 12482723886) (lf 11208302727) (lf 11208302727)) (lf 102266125508770) (lf 102158438020455122562727954) (lf 3260675)) (node (node (lf 82814444134824463330082835) (lf 133055269191766) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825639445) (lf 119311441764505) (lf 3408193)) (node (lf 7969822190145161576596) (lf 172627285393450) (lf 106390194929469984315408416) (lf 3539313)) (node (lf 53328528777241) (lf 14027399367) (lf 134156727894194) (lf 133051108442136))) (node (node (node (lf 900812294652559497) (lf 117659958689846) (lf 900812294652559497) (lf 900812294652559497)) (lf 3288719399) (lf 7852433491) (lf 3162391)) (node (node (lf 117108525703317) (lf 16643981408) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3244363)) (node (lf 50031738740763) (lf 12953493661) (lf 1908841) (lf 3375485)) (node (lf 417827) (lf 14698520779) (lf 136905641320629) (lf 10469900316))) (node (node (node (lf 86321394720907) (lf 12483084346) (lf 86321394720907) (lf 86321394720907)) (lf 106114751766673) (lf 1761367) (lf 3195173)) (node (node (lf 47832447049751) (lf 16912449642) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 68725718605853) (lf 3318163)) (node (lf 51129237069845) (lf 11806492703664302850080) (lf 1630362445917274154) (lf 10939924496)) (node (lf 56628540153895) (lf 15906480331) (lf 136905641238713) (lf 868382))) (node (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 118211594469526) (lf 3473719)) (node (lf 1253401) (lf 106115288719513) (lf 1135028616360984732) (lf 3211625)) (node (lf 2214846491) (lf 56630687883271) (lf 62129722499121) (lf 85772107743256)) (node (lf 15637749927) (lf 62128917192777) (lf 1056863) (lf 14631067738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a2476c42908ed 0x2082477c76f04a6 0x1d9a478c25304ba 0x23c6478876104a2) (w 0x23ce1b3836d0a6d 0x23d60dd81c10a71 0x1dca47bc3a706f1 0x1d2c37a48f980ea)) (q (w 0x194e3a5865291f7 0x23fe0c288fd8d3a 0x240645b8541117d 0x1504481c4990f31) (w 0x241e3a5869c920b 0x238c45d84990f39 0x242e09f81849213 0x1f9443385010336))) (q (q (w 0x18b4353490d9162 0x235448188b68d4f 0x243e39b87349207 0x1cdc38b46a18d42) (w 0x4fc42d47178e6a 0x244e1d384ae9223 0x19a248ac4a306f1 0x194c39949178e96)) (q (w 0x246e39b86e49233 0x141428e47358e6a 0x15042eb491d8336 0x22a409f885e923f) (w 0x248e32986e09243 0x249631787490c01 0x1d22493c74b0e65 0x180437089298e96)))) (q (q (q (w 0x1cca496c51d1257 0x150448f853711f6 0x1a3e3a5868e925f 0x24c646884030ee5) (w 0x24ce3f084030eb5 0x72c35986df0cc9 0x18a437d493586e2 0x1f7249cc53d126f)) (q (w 0x24a4399493b91f2 0x247c49ec6011253 0x19a64838668927f 0xb32493c9270cf1) (w 0x1d2c389494185aa 0x18042c487491287 0x101c2048378928b 0x2526316865a928f))) (q (q (w 0x15d435787310e19 0x78c121457586e2 0x2536128835e9297 0x253e45684db0f7d) (w 0x1d524a8c7530c01 0x196c4a9c6010c5a 0x255606282cc8cb7 0x1f5a4abc0ed08f9)) (q (w 0x1f624acc5010a0a 0x25664ac88a50a12 0x256e0cd81970edd 0x14742eac5d50b11) (w 0x1a74370871306be 0x71c147800e92bb 0x197439d867092bf 0x1732338c1cb04fe))))) (q (q (q (q (w 0x16cc2fa4961855e 0x15342c249638c06 0x7c01e4965849a 0xe7c1d3847c92cf) (w 0x1bd64a186f4873f 0x1c5c2c249438b06 0x180c2b285410bba 0x25ae151829092d3)) (q (w 0x17aa4b6c68f0d39 0x16ec2d0496f894a 0x21fc198886892e3 0xd1c19e885292e7) (w 0x1d0c371497392e6 0x1fec00749758e82 0x25e6181811a92ef 0x1a944bdc6eb0dd1))) (q (q (w 0x19f24bfc51b12fb 0x248c28d49818c4e 0x1d043a1869e9307 0x1b563a586d4930b) (w 0x1d0c34849878dc2 0x3a4c4c6550d23 0x206c00747ff8ffe 0x1fde3fb800e9317)) (q (w 0x3a4c6c803001d 0x1d3c30047f38fe6 0x254e4a986828e9f 0x263e27983bf099d) (w 0x19b248ac49f1229 0xb5415f466d8c52 0x56400481569323 0x56649382be82af)))) (q (q (q (w 0xc824c9c6a10bb5 0x18ac340499584d6 0x266632c82bf132f 0x195c4cdc7370d99) (w 0x1d2c365499d88d6 0x267e4c086568d97 0x19ba3f7c7ef001d 0xb84450466f8c5a)) (q (w 0xde24d0c86d107e 0x122442749a389e6 0x1b824d2c843107e 0x1d0c3a046cb8d96) (w 0x26a61898124934f 0x179a315c62b0cb1 0x7fc0eb4659894a 0x21c417088be9357))) (q (q (w 0x1cf432f49ad9086 0x75a4d7c1cb0d0e 0x1aac1b847fb8ff6 0x206e40d81d69363) (w 0x18960e586250ccd 0x179a333c3c5099d 0x140c3ec49b38b76 0x16fc4d549b58a16)) (q (w 0x26ae0e185e70bd6 0x11e24dbc97d06b9 0x71c16949b98856 0x1a4433d49bb8386) (w 0x147a4dec2c10642 0x16ec2cf49bf92ea 0x270e3a186d69383 0x22fa4e2c5bb0bc5)))))) (q (q (q (q (q (w 0x22fa4e3c6070c06 0x30a4e4c60b0c22 0x5e6158845902f2 0x22a2158c3c50991) (w 0x272e4698459882a 0x18041ae89070e91 0x27362a0853a8e93 0x3a4e7c6f50b11)) (q (w 0x26ec00749d18fd6 0x225428287d49377 0x14143ee49d3936a 0x148c3ef49d5916e) (w 0x22e24ecc7e313af 0x141445e89db8a46 0xa9c06149dd93b2 0x200c28287c8854f))) (q (q (w 0x1edc09788a49007 0x127c212847893bf 0x7b60e181ec93c3 0x217c3ee812d0f75) (w 0x1d4e375875293c7 0x272445d860d11c5 0x39c14482cc9393 0x279e314871893cb)) (q (w 0x27a641284891069 0x1edc46084df1149 0xdd41bb840a93d7 0x27be3a5870293db) (w 0x1c5c2ee49f18e66 0x85c19147178b06 0x27d6127835e93e7 0x1a4c4fbc7370e49)))) (q (q (q (w 0x1d2c39049f98b2a 0x1c0e48387028e43 0xa23a5c1fb03d5 0x26141ad49078716) (w 0x78c45449fb8bee 0x1c8438949fd9082 0xecc210837893ff 0x1c8c3a1867a9403)) (q (w 0x281610483b29407 0x17fc2b285410e2d 0x281e39d86168e2f 0x28260e580010cba) (w 0x176a505c2110432 0x12642ed4a0d8b52 0x28462d387e4941f 0x21da391c7430e45))) (q (q (w 0x1f9a509c8dd05c2 0xed42ad4a119422 0x186430b8000942b 0x18664d387148c2f) (w 0x177250bc5a70b2d 0x13fa493c2bf124e 0xb843d04a198896 0x25b41914a1b85be)) (q (w 0x7ae0e181ea92db 0x7ac48383ab007d 0x7440e983508757 0x219c10b8834943b) (w 0x156c2b287e0943f 0x288e13b83249443 0x17da316c62d0d31 0xb9c50746998b4e))))) (q (q (q (q (w 0x28960f1853c941f 0x19fa513c68f0e7d 0xb841af4a298c52 0x100c12985889457) (w 0x1772517c5ff145b 0x18a43514a318a82 0x28ce2d285fc8d47 0xd7c351c6a30e31)) (q (w 0x1e042828794946b 0x28e617087d0946f 0x28ee42185050f99 0x13244d1c4ef1345) (w 0x200e401800e947b 0x28fe2c985631465 0x290641485050f95 0x1f64521c0750edd))) (q (q (w 0x291e0a784cc948b 0x1f7a524c3851345 0x1c22525c8b90a0a 0x1a5634a87098e36) (w 0x1bea526c2b30bf9 0xacc2e44a299452 0x9dc1904a4f8bfa 0x1c163a1870494a3)) (q (w 0x1a5619186950ab9 0x20a529c44d0865 0x148c2b04a5584c2 0x1c9439b870694af) (w 0xc7a392c5930ac2 0x279c5174a598c5a 0x1b1e39d86c694b7 0x14fc29b4a5d8d56)))) (q (q (q (w 0x1af639d86bc94bf 0x29861b883bb0d56 0x298e418824f0eed 0x23c45314a6584a2) (w 0x28c62ff8a3094c7 0xb32533c5650bf1 0xb9c43e4a6984d6 0x29b628287d094d7)) (q (w 0x21c2537c38508f9 0x10a42684a6d94da 0x29ce2b2858694e3 0xde237cc7370df1) (w 0x11fa53ac3f7070a 0xde253bc023004e 0xe7c23c8a7988a2 0x9c1fb4a7b87c6))) (q (q (w 0x29fe1df837894fb 0x90c29c85590b09 0xb9c168883a9503 0xe2c23f4a8385aa) (w 0x2a1e13582d2950b 0x214a544c1d10631 0x112c1bc4a8b842e 0x17ac15785ca951b)) (q (w 0x123c2ed4a8f8bc6 0x9a40e882669523 0x9a626083f684cf 0x21da549c26b0655) (w 0xfda54ac8750a46 0x28fc2ad4a97877e 0x28a651482be947f 0x1c4c33586fb1501))))))) (q (q (q (q (q (q (w 0x19fc31786270c52 0x150415f86790cfa 0x189e0f185ff05ce 0x178c2f382090aa9) (w 0x18be10285ea8c53 0x7b2313c2530c4d 0x19e6166866b83f6 0x1e14007467d85a6)) (q (w 0x1e161f984768cff 0x1aaa540c2ab06c9 0x1aae1b88001140e 0x2822503c2a50521) (w 0x14e254cc26d04ea 0x273e2a081e3139e 0x17ec54dc2b30b99 0x273e2ff89ce953b))) (q (q (w 0x1a520e6c1cd001d 0xa2c1694695842e 0x114c2bc85fc953f 0xa2c1954aa186f2) (w 0x2a9611983649547 0x178a553c4530bf9 0xacc1a94aa98aa2 0xe41bc4aab8bf6)) (q (w 0x26de4db85188073 0x1c72556c4030a39 0x10a423c471d8dd6 0x255e48a8956955f) (w 0x1334558c4570b39 0x8242f34ab3884e 0xe8423c42098bc6 0x1d43b14ab588fe)))) (q (q (q (w 0xfac0434ab7903a 0x248c28c4ab987c6 0x134c55ec1851577 0x10a453884c9024e) (w 0x13441ee84cc957f 0x142c06781849583 0x2b1614585a29587 0x176a563c7430ca9)) (q (w 0x169c494c6011252 0x2b2e49585189593 0x12e4566c9c30e99 0x140430384d90c02) (w 0x26264c48322959f 0xd6a568c12d1586 0x166c2e44ad38c12 0x264c1ad4ad58552))) (q (q (w 0xc742cc49938c1e 0x15942ad4ad78ac2 0x841d2803c95b3 0x1b5a56dc2070043) (w 0x12f448586d7958e 0x1d443004ac7827e 0x1bec38dc71b0ea3 0x2b76491851c8df7)) (q (w 0x267256fc12d0309 0x2b8656180cf0916 0x2b8e207826f1269 0x1462572c4d90979) (w 0x1ba24c3c4bb130e 0xa2c2cf46e98e3a 0x150c1ff85828e3b 0x254e4a982bc95cf))))) (q (q (q (q (w 0x6124cbc9970d9d 0x267c15e4ae98cb6 0x1b3448d851895d7 0x246e56e81848d9b) (w 0x267606f899d0309 0x146256ec1950f95 0x9841b24aed8932 0x2bc62698aca95df)) (q (w 0x1802579c1f903d9 0x1d043a18af58e9a 0x2be60ca878695ef 0x1d4e30087530d9d) (w 0x196c4854afb88d6 0x2bfe2748aca95fb 0x20dc580c33d0f51 0x17ca581c4d909b6))) (q (q (w 0x13645654af795ee 0x1d043a1874c960b 0x1ad635a83708e83 0x14da3a6c0df15f5) (w 0x1bee41885410df6 0x1b3a4a1c9430a6d 0x1d042fc46cf8dd6 0x18b43aa47418c02)) (q (w 0x2c1e300832515f7 0x254a341c6a90d05 0x11e2584c0d305ce 0x2b2a585c477004a) (w 0xb541b24b0d8352 0x2c4634182c0961f 0x1c62589c3050bd5 0x1c6e2c187198e36)))) (q (q (q (w 0xb2c166802303d9 0x2c5e09f8b06962b 0x61258cc6f90a6d 0x24f42ee4b1b81be) (w 0x2c762d28628927b 0x16dc35986df0e59 0x150429b4b1f86e2 0x1b944cd84689643)) (q (w 0x2c9617e82ca9647 0x1f2a3a9c75308cd 0x1abc1b84b278336 0x2ca62dd85fc8d5f) (w 0x3a457ccaf90f95 0xc923f5c7eb001e 0x7fc2aa4b2b827e 0xdc2597c5eb165b))) (q (q (w 0xaa42e646b38d66 0x15d2598c59d0b46 0x1cd42eb45758452 0x11e407487869667) (w 0x207a59ac4810932 0x2c0609f812f1602 0x208252eca5d06e1 0x129c2f34b3786ba)) (q (w 0x1b6637586d89673 0x180259dc15109a1 0x6545654afb95f6 0x2cfe2408b3d8f96) (w 0xaf25a0c3451041 0x24fc4184b4381be 0x1bee37d882c968b 0x11725a2cb451059)))))) (q (q (q (q (q (w 0x2bec190445d817e 0x2d26495851a968f 0x2b363008acd0975 0xb2a5a5cb451069) (w 0x179a5a6c2cd0046 0x7f44b34b4f8602 0xa9e05082a692cf 0xa5a295c1c90a55)) (q (w 0x71c14a4297838e 0x87e0e2821e852b 0xa4a110c1c50441 0x71c1484293838e) (w 0x25ae0e3896a8523 0x1d2a531c35514c5 0x115c54e474b8386 0x247e305891e953b))) (q (q (w 0x24722dbc5330b6d 0xda41de491d8c2a 0xeee1b483ba877b 0x16e22a7c52f0a9d) (w 0x14cc2da45b98a66 0xa060df82808b6b 0x9f213fc1bf04fd 0x14c42bb427d837e)) (q (w 0x107e1b5841e8aef 0x107220dc36b0835 0xd9c1c1441d86d6 0xe061b383808707) (w 0x1492293c1c10a4d 0x70429445258382 0x278607489e08a53 0x242a507c60d141d)))) (q (q (q (w 0x1404572490b8a12 0x2596305896495cb 0x281a497c60b125d 0x18445564a07838e) (w 0x19c60df8670955b 0x282a541c2ef1505 0x18544db4a0b837a 0x2c162808b04936f)) (q (w 0x246a570c50515c1 0x14044c3491b8a0a 0x2d463048748930f 0x2b8a4aec60f12b9) (w 0x18840004ae386d6 0x188e31180008c43 0x230dc61b0001 0x187c000461d8c3a))) (q (q (w 0x27e31c809e8003 0x72a30fc65d0395 0x19840e546398cbe 0x197e33181ca8cbb) (w 0xdc20e5c6650395 0x1ac41b846618d5a 0x18063aa860086e3 0x191a326c7430c99)) (q (w 0x1bac32446478e6e 0x193e375864e8c93 0x194204fc6eb013d 0x1cec37746518d52) (w 0x199639d86b68cc7 0x186a31fc73b0c7d 0x1cf431c461b8e7a 0x198639e86608c73))))) (q (q (q (q (w 0x197230ec7310c39 0x1cc4357465d8e62 0x638880008d53 0xdc232fc7110cbd) (w 0x1b7c31043718e22 0x1ab636f86b28c43 0x18f231bc69b0c6d 0x1a6c33b463d8d36)) (q (w 0x1a3634d868c8cef 0x3a311c69b0c45 0x72400741c38386 0x7160e2800e8393) (w 0x3a0e3c1c7001d 0x1f2400741cf839e 0x1abe403800e8d37 0x3a358c813001d))) (q (q (w 0x1e9c00746b3901e 0x1b7e40b800e8d6f 0x3a375c80b001d 0x1c0eb400f8ebe) (w 0x2e00581d6800f 0x149a006c00d03ad 0xdb429241d786da 0x149e1b685288a4b)) (q (w 0x14920ebc52d03ad 0x14b429345258a5a 0x14a62268ad48a4f 0x2c6a377c60906b1) (w 0x142456347118a16 0x1cde0c48ad08e63 0x2b8239dc6071609 0x142c3a6473d832a)))) (q (q (q (w 0x1d360df8ae28e87 0x16723aac2c512d5 0x7c0f6475f8a56 0x2c00381c68f4f) (w 0x201e1da83f68f93 0x167a405c6291069 0x24d2407c431015e 0x19f2409c5470a92)) (q (w 0x88240bc0050152 0x2b461958ac7845e 0x1a7256ac009015a 0xdec1fb4ae1924a) (w 0x249439f85f695c7 0x1c6638c8586960b 0xaf233ac6210ce9 0x4bc3884b1b8d06))) (q (q (w 0x2ac62258ab096a7 0x2d562cf844d0b45 0x20c456c87090ea1 0x8e42bc4b57905e) (w 0x2d6e054843096b3 0xd7a30cc6190be9 0x1a842ee4b5d95c2 0x188c36446a186be)) (q (w 0x3400389d08d93 0x10342d04b5f8016 0x2d8e109893496c3 0x20bc41885650e81) (w 0x2d9609f87ca8e83 0x274238cc5650e31 0xeea5b3c0f101e6 0x3bc23c4b6980a2)))))))) (q (q (q (q (q (q (q (w 0x49c20684cc96d7 0x2b1c5514b6d88d2 0x196e32d8ac2958f 0x17da570cae106b5) (w 0x31457445918b22 0x2dc60c287ca96df 0x2b624aac26b12a9 0x169c291891f13e2)) (q (w 0x2c2c05289d093e3 0x133402b8b7388f2 0x15bc49a4b758992 0x8cc1324b778ae2) (w 0x1aec1c1426586ca 0x2d642fe4b798c46 0x133a5bec5c316f7 0x103423c4b7f824e))) (q (q (w 0x2e0e18085ea9703 0x2e1609784df0975 0x107240bc0af102d 0x13ec1bc441d94ba) (w 0xd1c4104a5d89f2 0x1f2c0c7819b0f52 0x1704211845c970f 0x1c3e312870e9713)) (q (w 0x293e5278451154d 0x12fa553cad7097d 0x6a41ad4b6596ca 0x2e362b285f29717) (w 0x10d25c7c40d08ed 0x2e4623e84770152 0x20825c9c35f1041 0xa842db4b95964e)))) (q (q (q (w 0x108c2ce4b978bba 0x2e5c2eb4b998b82 0x2e6e077847c972f 0x119c2358097083d) (w 0xd041308b5e883f 0x1d863b0834506ca 0x13b635486dd09d9 0x16542c9809d0835)) (q (w 0x1b7619f800a8837 0x2be25cec3e10109 0x2dc23f5c7eb01da 0xf5c2ba4af9818a) (w 0x15d62a085830b12 0x156a5b8c37b08f9 0x2dd21e6c3d7079a 0x52c27f4b758852))) (q (q (w 0x25d64ba8518973f 0x165420d809d0d91 0x1042e881e70b26 0x274440e85370a7a) (w 0x11dc58580ef06f6 0x1fa44118b3508f2 0x1e1c24884890902 0x169c5c646c98932)) (q (w 0x2e861538120966b 0x2e8e195833b0441 0xa52591cb230a31 0x2e9e1958ba5854a) (w 0xaf24c1c9830309 0x15c1954ba984d6 0x2eb634e835e9757 0x2ebe07680e913a1))))) (q (q (q (q (w 0x10ca5d8c0b90161 0x26525d9c4cf015a 0x2ed626685a1024e 0x2b525dbc5d30bed) (w 0x96c1ac4ad5815e 0x16cc2d88b7705da 0x2c125dcc5f90bee 0x15bc2c14bbb8b4e)) (q (w 0x2ef60628b808adf 0x2efe135840d0b2d 0x2d7a5e0c28b0595 0x13a428d4bc38676) (w 0x13d42788378978b 0x10341da8a3e978f 0xa5a51fc4cd099e 0xa8e16982d10546))) (q (q (w 0x1e1a5a0c1a31681 0x17ac5e4c8210626 0x2f3624085e69797 0x2f3e250849d06f1) (w 0x2f4625484a706f1 0x23da5e9c31306c9 0x179a47bc45107c6 0x2ecc2644bd58b96)) (q (w 0x2f5e18985ea9767 0x17925ecc1470999 0x20c25edc5c505f6 0x2a3a5eec53f0b06) (w 0x164a5efc3750752 0xb4a5f0c74f13ee 0x14fc29d4be38512 0x2f9e15985ca97cb)))) (q (q (q (w 0x172a5f4c0350245 0x2d7a5f5c55503a6 0x188a5f6c3490696 0x207c553821b0832) (w 0x135c26a8b030d6a 0x15843f488231056 0x2fbe29f8a8e954f 0x168a5f8c1870109)) (q (w 0x2d043d44bf3885e 0x2d061558bed16be 0x13225afc0cd0309 0x2ca21f4c3e907be) (w 0x6a428e4bf589e6 0x10a41f48bce97ef 0x2fe61f1837887d3 0x1e1c410848b17ed))) (q (q (w 0x1cea5fbc3070602 0x2fee252878715ba 0xfa65e783e917e9 0x20a5fac3131729) (w 0x2d0428d4bfd80ce 0xaac5e14bff8dc2 0x203e407859c9787 0x1552600c28b1629)) (q (w 0x5f43e54c03840a 0x1b3c36c84690976 0x105439d8951180b 0x12045fd4c07904a) (w 0x29825fdc481180e 0x15742d6805180a2 0xfec5ab8a618be6 0x20c4291856507fe)))))) (q (q (q (q (q (w 0x1cfc3828517105a 0x2fec4928af50dc2 0x20cc24088231056 0x2fee4148837105e) (w 0x301e2528b3d0f0d 0x2b2a604c4811052 0x1054602c951180a 0x20a460488251817)) (q (w 0x301a604c4811066 0xefc5d94c078902 0x129c4d18379181b 0x2cfc3c34c0f8952) (w 0x30244138c07181e 0x14da59fcbfb1052 0x20da5fdc37b0a46 0x170c31447418e82))) (q (q (w 0x301a604c379180f 0x2c9c5e54c0786ea 0x207259ecacb167a 0xee4180862303ce) (w 0x15ec1af855b1042 0x126c56e851b0b02 0x1ad433086d3167a 0x164c16a84110832)) (q (w 0x150c1e485a50bd6 0x14f41bc86290a7e 0x2e441bd83850a6e 0x20b44188523180e) (w 0x1be44fb8705105e 0x1d3c57a869d0dc2 0x1fa4411882b124a 0x117c41984b10b9e)))) (q (q (q (w 0x2f5c5ca4b3d8e82 0x20a459f8b3c972b 0x2e5629f8b94967b 0xef64d886bd0779) (w 0x185c29f837f0a6d 0x16642d280990bc6 0x16e25e5c5230b26 0x303e2c98599053a)) (q (w 0x20b41db8bcb1361 0x12e425d804f105e 0x120c36c86f913ee 0x302c4a8874f090e) (w 0x10543f488231056 0x2fd42f3404f9066 0x2e4a1dbc5930b4a 0x20925c9c2d50626))) (q (q (w 0x2cfc4148b3d009e 0x2cf65be8378809f 0x188a5e5c3771819 0x166440e804104f2) (w 0x103407787eb0d76 0x6c23b847d0702 0x14dc29c837b0726 0x2fd641287e91046)) (q (w 0x145c56e8787172a 0x15945304c0b8a36 0x1cfc411882b16ae 0x20bc57a8705124a) (w 0x1fac5654a619062 0x19841fb8443078a 0xe0420686b90b26 0xdec00d847708fa))))) (q (q (q (q (w 0x208c41585370a72 0x1d3c4fb86f9104a 0x11dc52484c88fd7 0x16941da8593081a) (w 0x14fc2bd85e30ab6 0xffc53088370fd6 0x302c1fc883107f6 0x1b8437c89f70e0a)) (q (w 0x148c492874f15ea 0x20cc4138825105e 0x15fc5a08b368fd7 0x1a742f38bff0626) (w 0x178c1e58bdc966f 0x17cc57385a514c2 0x1c4c2918b570aca 0x20bc41689250e7e))) (q (q (w 0x122c56545f39062 0x179c59b87871682 0x77c3a64a61924a 0x165413582cb103a) (w 0x29842d285df0b26 0xde42b385690aa2 0x2b8c1da83bf0ab6 0x14dc29c837d03b2)) (q (w 0x1be4291882b0a7e 0x2bd4382874f13ee 0xd7c5e44a619066 0x146c56585810916) (w 0xb5449286e10d3a 0x2b740d18bc8966f 0x13dc29b87a9166e 0x1be422f8bb315c6)))) (q (q (q (w 0x2d045654b378e9e 0x2fdc40e4bc988c2 0x14dc2a2857b0e9a 0x15a41c782071792) (w 0x156c1bc83b30ace 0x2cdc1da83bf07ea 0x17ac2d285930b2a 0x20dc6038a610bc6)) (q (w 0x148c41588310be6 0x27dc37c89250dc2 0x20bc57a87050e9e 0x20cc413882d0fd6) (w 0x11845ca85368be7 0x145c56e8787076e 0x27dc2f983f90a36 0x24943a786e10df2))) (q (q (w 0x20b43f5882f0a46 0x2cfc4198829009e 0xede2d285ec809f 0x133a2f9c6e90b0d) (w 0x9bc2ca474d978e 0x641c147eb8b5e 0x2e4200cc46908ce 0x2c21c1c375070a)) (q (w 0xfbc26440bb8176 0x1cd639a851894c3 0x198400d86b90701 0xffc1fd85a90a72) (w 0x20c437d8b450a82 0x1be441688231056 0x1b8429185170e9e 0x117c41a882d124a))))))) (q (q (q (q (q (q (w 0x2c0658087ca966f 0x2fd441b847d15f2 0x1bec2a08b3506f6 0x249439f85231062) (w 0x27dc37c89510c56 0x117c419882d0e9e 0x12643c38481104e 0x2cfe4198835166e)) (q (w 0x20c435c83fb0cc1 0x2fd400d851b0702 0x164c2e885370a72 0x12643648787081a) (w 0x2cdc24084950922 0x208c4158b3f0962 0x1be449286e10a46 0x20d4416874f13ee))) (q (q (w 0x1572364c45f1066 0x72c2b48585044a 0x177429c86ad03e2 0xffc1fd85a90b56) (w 0x20ac4188b450a82 0x1c4c29187e91046 0x1d3c37c89250e66 0x2cde4168af50e0a)) (q (w 0x1b8436489e90a2e 0x20cc4178835124a 0x2cfe33086b88d93 0x13e02786c91051) (w 0x208420182d50ec1 0x1892364c5170bba 0x14e212bc25704b6 0x19c20efc54903be)))) (q (q (q (w 0x1cb42da45498536 0x8245a047618d5a 0x2b743c384a50bce 0x1d042dd892b0a32) (w 0x2d06414804f106a 0x2ca25a2c3dd14f1 0x2e561df84c116b2 0x2e541fb837b0ea5)) (q (w 0x16742068c05104e 0x24ac28b83f90a56 0x1d042dd8b41104a 0x1d4e0278829106a) (w 0xf143e58add157d 0x3140778b670f0e 0x2d0605584cc957f 0x2c9c37087330d91))) (q (q (w 0x15045658925030e 0x1d4c3a08831105a 0x3c423c46c99052 0x16f42ce4753885a) (w 0x209a5b3c423164f 0xfdc1da8b950972 0x167420689510db2 0x18a429583a30752)) (q (w 0x20d43a085bb0bc6 0x2e563648481009e 0x2f2629c801b0701 0x24943708b870a35) (w 0x14ec0f3807c97eb 0x2ebc1bd881d0082 0x79e23c847701de 0x79c2068b010975))))) (q (q (q (q (w 0x100c1fd86b50c6e 0x1504411882b17ea 0x20c424a8491105a 0x1d3c37c89510db2) (w 0x173c4f484990f0e 0x29245ba41e78902 0x79c4134a4991da 0x173c4f487411492)) (q (w 0x20a43648481172a 0xddc255404f809e 0xf7454641e786e6 0x9f6339827c8d93) (w 0x142339c6ad0e59 0x1c144f3855d15ce 0x148c57a875116ae 0x20c42b288231056))) (q (q (w 0x1394270882d105e 0x20cc414804f09b2 0x2dbc5424051906e 0x49c0a387cb13a2) (w 0x134c21482b1099a 0x209c02884e90f52 0x20a4027883709b2 0x29262178bd88e83)) (q (w 0xed42af804900f9 0x107c1bd837f07ee 0x1ad44d886370d8e 0x20c42b28aad07fe) (w 0x139427088231056 0x1c144a886cf0b16 0x1b8428e83f915ea 0x1364028882f124a)))) (q (q (q (w 0x20944168837009e 0x23c220fc8290e82 0x161c5eb83b30812 0x24942b2871317ba) (w 0xde441883870066 0xefc213882f13a2 0x20dc26784cd078a 0x188c02483228c6f)) (q (w 0x2bd4574869101ae 0x207c4e887cb0022 0x18dc093814d0296 0x121c24586b50f0e) (w 0x107c240850f13d2 0x1443a088251492 0x138427288270f52 0x20ac41b84d909d2))) (q (q (w 0x134c41487e91046 0x112421a4051809e 0x14e400d8536883f 0x12cc2ad8aa70af6) (w 0x17bc2918b37181e 0x1c144a886d9105a 0x1d3c37c8af50e46 0x20c41ff86ad0e5a)) (q (w 0x135c26a88231056 0x1474417804f1052 0x20a402889250dc2 0x15d231bc8271066) (w 0x11e23a0c50f092a 0x164c20684b515f2 0x20d429f85e30b4a 0x120402786fb0a6e)))))) (q (q (q (q (q (w 0x1c8c4a8862b0a46 0x20b43a786f915ea 0x15045c78c0e93a3 0x1cb41c0801b0a72) (w 0xe4c4d886ad0cca 0x20ac41889d106f6 0x135c02885ef1046 0x2094414804f09aa)) (q (w 0x2bd439185230902 0x20bc416874f0df2 0x274641388330c6e 0x2a364a886d916c9) (w 0x1c9a553cb330a39 0x1c8c6074af98d9e 0x20b4417852315ea 0x122424386ad0e5a))) (q (q (w 0x13544e884150c6e 0x208c415882709ae 0x1442f7804f1052 0x86c40f46379066) (w 0x208420b83330c46 0x169400d835d0836 0x15ec2fe85370a72 0x15842ad85630afe)) (q (w 0x1ad44d883b50d8e 0x20ac206843d0992 0x12c426987e91046 0x303a20dc523079a) (w 0x164c22286c78ce6 0xf3459b83ff0836 0x1c1439186f90a3a 0x2bd43a7869d0dc2)))) (q (q (q (w 0x20bc4188523124a 0x13c41488231056 0x20b431b80510bde 0xac45b9441b9066) (w 0x2c065e4853693a3 0xdec1c286fb1015 0x131c2c983f70b4a 0x17aa37dc9d1081a)) (q (w 0x14dc29f857d1726 0xed4607855b08c2 0x1ab43c38bb30e5a 0x1224243848b180e) (w 0x208c415882513d2 0x148c41884810bde 0x2d62405c82d1066 0x164c2d285fd07ca))) (q (q (w 0x202c4e886fb081a 0x1c8c37c83cd147e 0x2bd43a7869d0e0a 0x11044178523124a) (w 0x18dc416841b0902 0x13c26988291066 0x16ec5a5441b80a2 0x23ec58046378b4a)) (q (w 0x12243a085270e26 0x189237dc541092a 0x7bc41085d905d6 0x17f45f683470b4a) (w 0x1c4c2c185630ad2 0x1bec3a78925121e 0x134c3f488310a82 0x14420d858b0bde))))) (q (q (q (q (w 0x1ad428784db0f52 0x26c43328663105a 0x13544158823092a 0x1bee027882909ae) (w 0x2a3434884b70641 0x207c206826b15ea 0x106c581859d0b3e 0x12de2958829009e)) (q (w 0x16ec31b86fb1069 0x209c25b841b00a2 0x17742c0835e896f 0x25ec487869d0a3a) (w 0x1bee4a8874f124a 0x20740c28919141d 0x11fc0628abf0f96 0x167425785a5070a))) (q (q (w 0x24543c3852b1732 0x133441a83bf024e 0x10a424083e90992 0x13c269882916ea) (w 0x1d0625b80510836 0x100c55686e90b11 0x2f0c11c834c8dd3 0x1e1c5f6830d0626)) (q (w 0x16ec59482090bce 0x209424089e90916 0xca45a3881e8f53 0x9ac2bc898f024e) (w 0x18dc2fe859f0472 0x12dc3a087a90a56 0x134c41480510836 0x2f4c41a4051809e)))) (q (q (q (w 0x160c2c38541048a 0x66c41089250e26 0x20b441887cb0aca 0x20dc56e8787105e) (w 0x13c0288513030e 0x1054234404f9052 0x12de20a84668837 0x20a40288b87009d)) (q (w 0xe142168476809f 0x10a41c2847680a3 0x1d0613582ca8c6f 0x17923c3c46f07ed) (w 0x23dc2f147a988a6 0x18b419147cb8bfa 0x202e34182be8fd3 0x20a402786111061))) (q (q (w 0x207e0a984cc809f 0x1794413c4530b95 0x100c2f98aac9057 0x16cc2d88b768be7) (w 0x20be4d685d8905b 0x246601180a90385 0x1eaa4e8c38b08f9 0x136426d8851067a)) (q (w 0x2a3626c89b693d3 0x213a4dbc4e9136d 0x25fc1ae4abf85de 0x15345bb497f89b2) (w 0x1a8c539454d8a96 0x2b7604c86708d47 0x2c0609b813b0c45 0x17da581c2eb06b5))))))))) (q (q (q (q (q (q (q (q (w 0x187a599c35b0542 0xd7259bc2470496 0x1e430b496d92da 0x4e409e86209697) (w 0x2d66174835a96af 0x2d96123824b0395 0x1fba5b7c2a50655 0x2dce003800d0016)) (q (w 0x2dd622984490b39 0x93c4bf4b8786f2 0x11242184b8f8356 0x133c05684c89727) (w 0x2d6e2248b5a972b 0xd92339c673172d 0x25425d7c261061e 0x80c0104bc38c2a))) (q (q (w 0x2dca5e4c0850112 0x1a825ecc343067e 0x247a350c2510a82 0x257c5f94bdd921e) (w 0x8dc0354bed8fde 0x4d44f9406b82f6 0xc241878b7297eb 0x1f9c4f887e097ef)) (q (w 0x28c43f04bff8fca 0x158c2ad8707121e 0x162c2918bff149e 0x292c26283b50902) (w 0x28dc5e787e505ce 0x274c4ac83bf122a 0x31458d4bff8a0a 0x200c5078a850e72)))) (q (q (q (w 0x167413580ab0b4a 0x14ac5ff87e30b46 0x1f9417384c7078a 0xefc48a8a37179e) (w 0x1f7428289d312b2 0x2a1c51d47398a0a 0x290410b8a23064a 0x81c01f4a0f9496)) (q (w 0xd74536403f8232 0xeac10183650233 0x273c3f284a5036a 0x68401f82d11476) (w 0x283c3e7814d0f4a 0x11f43ec85ff120e 0x10a44ee87e30716 0x27544e98959150a))) (q (q (w 0x1d6c129812707f2 0x18b435387e11482 0x172c1998118807f 0x273c0e987e50bca) (w 0x17fc51d874b03d6 0x27544ee8a410fc2 0x1c1978a6c8233 0xca416682ab06ba)) (q (w 0x1e940d0811903d2 0x90c10b87cf029a 0x19bc01f81d9165a 0x10843ec85ff0d4e) (w 0x256454284291496 0x1d6c12989d307f2 0x1f9a01fc7e11482 0x1ca453985931466))))) (q (q (q (q (w 0x94c01f81198e3e 0x101c1f284cf0eb6 0x11f42ff83f911ee 0x1f843f1840d0716) (w 0x10a44ee8a4b1482 0x27544e98959150a 0x17fc08c403f86e6 0xeae0d087a48233)) (q (w 0x274c1c5803f07ed 0x245448983f6807f 0xe2c23e803f179e 0x274c4ac8a850842) (w 0x4663f48118807f 0x1ca623f8a7b14c1 0x108426484510f09 0x1e164e9895906f2))) (q (q (w 0x1ce440180f31475 0x11dc47b84cd014a 0x1ca43c283c507de 0x274c1bc84210fb2) (w 0xfbe203840912b2 0x250a394c0a51005 0x148c508892f0a1a 0x14363f285410bfe)) (q (w 0xfda3c2c4c912b1 0x277434a492f8716 0x53c05587cf0b46 0x299a4e7c12712b2) (w 0x1f3c507c9f3144e 0x14ac4e7880302a2 0x27544ac85ff0aca 0x134452589cf824e)))) (q (q (q (w 0x1f9c520878509a6 0x24bc3f08959147a 0xfda3c2c9d307de 0x274c3c28a23870a) (w 0x158c34a478587de 0x5441f687cf0d2b 0x2c62519c1270986 0x157454787070a7e)) (q (w 0x8343f385650a1a 0x18c519805b131e 0xde45208a4b13ba 0xfdc1bd838508de) (w 0x1f841f789d50fb2 0x1e1421487e30842 0x1e12286c9d312b2 0x1e164e989590856))) (q (q (w 0x24bc3c2850d1005 0x1332286c3ef13a6 0x56451847859346 0xb9c4ea8a4103c6) (w 0x31424087e102b3 0x11dc5e787e508fe 0x256428683bf13a6 0x3c4079880294c3)) (q (w 0x298451d4a7b93a6 0x11fc2518a3714f6 0x256428683c508ee 0x28fa530c9d3070a) (w 0x1f9251fc7050e46 0x14fc2a083b3179e 0x2c6653d8a3a950f 0x14e40ec81e3120e)))))) (q (q (q (q (q (w 0x277451f86f7150e 0x1f8c01789d51482 0x131c21484c11006 0x274c1c28a610856) (w 0x25641e283bf07de 0xbe3f0850d1496 0x11dc23f87391631 0x29864ac83c513a6)) (q (w 0x23ec39989411461 0x2e644ee85410a6e 0x108423c84810a56 0x1f744a0c95913a6) (w 0x127439c87e51476 0x200c05280ab08f2 0x1334530837b0716 0xbc1bc89a30842))) (q (q (w 0xf141df87d913a6 0xbe3f089590a1a 0x1f8a24ec3f50a19 0x29c3f289f10b46) (w 0x11dc23f8481179e 0x2acc5984a318856 0x12644f887e30852 0x14e24f8c7e70fca)) (q (w 0x78c383c7070df2 0xde451d8a8715b2 0x108453d801d13ba 0x2f3c23b847d11da) (w 0x255c51b8a4113e2 0x274c2958a311006 0xefc1da83ef0fb2 0x14345258959078a)))) (q (q (q (w 0x127401787e70fc2 0xbc2638a60805f 0x2564286849d13aa 0x100c38b402f8fb2) (w 0x29ec51d82e70fc2 0x1f9c017875b0fb2 0x1f9423f84811496 0x11dc48a8a37179e)) (q (w 0x11445cf43ef93a6 0xfbc1e284c909a2 0xfbe4e9847712b2 0x132424ec8f707ed) (w 0xfbc1df850d88ee 0x299a1f7c95913a6 0x273a38bc403137e 0x13443f08a4109a6))) (q (q (w 0x292c3f389590992 0xfd44e983ef0716 0x2fac31443ef87de 0x27fc2c149bf951e) (w 0x1f9450885410b26 0x2f3c5ef49cf8bfe 0x13a438b49f186f2 0x200c0d3814b0f4a)) (q (w 0x11c4252803f146e 0xf8c26789bf0902 0x17fc4f88373077e 0x1f9c017875b0fb2) (w 0x256421484210856 0x256238bc7e113a6 0x84431249f1952e 0xe0435d8a4103ba))))) (q (q (q (q (w 0x15742c9801b0b5e 0x23ec4f787210a72 0x17fc4a185830e26 0x100c3ed87c7136a) (w 0x15943ec802f0eb6 0xde45e7838f17de 0x273c210871713e2 0x1f64017875b0806)) (q (w 0x1f8452587e70aca 0x256421487e313ba 0x1c5e1f7840d13a6 0x1c5c1c2846f137d) (w 0x1f842018565139e 0x10a421087e313ba 0x274c52583ef081a 0xbc3ad87d912b2))) (q (q (w 0x9ec04f43ef8fce 0x187435480b30262 0x1c9439383bb0d7e 0x1f943e585a50b26) (w 0x28bc2c385410ace 0x1f6c3e987c70bfe 0x27e10b82530806 0xeec14e865d0d7d)) (q (w 0x16640ee85670ad2 0x90c2ae85610b26 0x1c4c33789ef0e42 0x3141cf40b38e3e) (w 0xfdc05983a9013e 0x1f1c3e7821700e6 0x1ce1c782530fb6 0x1f945e785fb0bc5)))) (q (q (q (w 0x166204fc53f0a82 0x2cc390820d1526 0x1f1c04f8a2f0e26 0x27e12987e30fb6) (w 0x2ce2b180b30b0d 0x27c3e78073042e 0x268c27984f70f4a 0x1f1c25885ff0986)) (q (w 0x10a43f1840d0fb6 0x462039c2530806 0x5443e782170166 0x10403984cf024e) (w 0x1f6c3e384b10bfe 0x100c21487e3081a 0x280c15f407384a6 0x17ac2d282d50b26))) (q (q (w 0x1bd429c409f8bc6 0x1f9404f853f145e 0x28dc51d81e30c4e 0x3b407980c508e2) (w 0x29040398803007e 0xbc3ad87d90fc2 0x1f8c215840d1496 0x274c4ac842913ba)) (q (w 0x94c08c403f87de 0x28cc1fc83e50fc2 0x85c0298127081a 0x1d6c26781510f9e) (w 0x27743f18a4b005e 0x10ac1c588030852 0xe141bc83ef1346 0x25644e98421007e))))))) (q (q (q (q (q (q (w 0xccc3e7403f9482 0x1c941ae821714da 0x161c2b185fd0b4a 0x1f842ff840304a6) (w 0x290451f869f0e2a 0xe144ab8a37034e 0x131c26083791006 0xfc1da83bf078a)) (q (w 0x10a421087e313ba 0x1f644e9840d0856 0x292c4ac802f0eb6 0x1ca423c403f87de) (w 0x133453087390716 0x25644e982b10992 0x2ac4a087e480e7 0x29ec4018b3d06f2))) (q (q (w 0x28ec1bd838b070a 0x133403983bf14c2 0x1f644e982b10992 0x1f8401f83ef12b2) (w 0x2a1c52d86e680e7 0x120447b83af0a3e 0xe143d284770342 0x134c4d184f309ee)) (q (w 0x17fc3f0840300e6 0x1d6c3ec895913a6 0x290401f83ef005e 0x246423e402f8fba) (w 0x1d4520403f88ee 0x5440a7880280e7 0x49c2698a0f10b6 0x28f426884c91182)))) (q (q (q (w 0x11fc542838507ea 0x22ec4ac89d30bfe 0x292c520802f0a0a 0x24bc47b8b0a8167) (w 0x131405281511006 0x466059895913a6 0x4c645f8159146d 0x28ec2408bcf122a)) (q (w 0xf141fa8a7b08ee 0x25644e98ac109a2 0x31401785051176 0x11cc28641598166) (w 0x256426280b313a6 0x283c46041a182b2 0x68423b83851346 0x17fc269811910b6))) (q (q (w 0x141445d895913a6 0x49c5258a41005e 0x2f3c098411982b2 0x28ec58580ed0902) (w 0x132453d8803077e 0x56405281190562 0x274c45d80b3018a 0x2ce017850512b2)) (q (w 0x158c2b28a4f1181 0x14e411d855c8233 0x279c49b87090b0a 0x101c52141318bfe) (w 0xfdc1d3837902b3 0x108401785051482 0x2cc26389d308de 0x76438341a192b2))))) (q (q (q (q (w 0x240408c80290ab6 0xde45e78803075e 0x133c1da83bf078a 0x68452589d513ba) (w 0x10a4215802f0a0a 0x11c423789590842 0x141445d80b313a6 0x10245214119805e)) (q (w 0xfdc520802f0a0a 0xfda0d0c9d3070a 0xf964e980b308ea 0x5441f6869510b5) (w 0x11f41c5880300a6 0x49c520842b07ca 0x10a44ee81a106f2 0x46426789d51496))) (q (q (w 0x25644e980b30842 0xde40ac802f0a0a 0xbc2828a410342 0x25644e980b30842) (w 0x23020d0c3f102b3 0x1c1451f83e595b2 0x27740f185390dee 0x14fc45d89d51482)) (q (w 0x7451d81a10766 0x200c1c2847d14f6 0xf142638a4b06f2 0x4640ac83b5077e) (w 0x10a445e84210856 0x14144e989590166 0x288c4d14119805e 0x256405981190982)))) (q (q (q (w 0x4c43a2415993a6 0x22fc4808565166a 0xe1423789bf1176 0x10842ff8a4107ee) (w 0x277452584d3117a 0x46426089d50852 0x23044e989590166 0x4c6017850502b2)) (q (w 0xde420480730edd 0x2cc210811907c6 0x1414098895913a6 0xfac02d402f805e) (w 0xa941a94073899e 0x71a08cc2330167 0x112c5fc4131814e 0xa420acc4d1099e))) (q (q (w 0x6862d1859d0552 0x168a1f7c56d0be9 0xaa42d144c58852 0x168a286c4290b3a) (w 0x147e214850d0522 0x17fe12e86a306b9 0xe2c542844908f9 0x197612888ba8c4f)) (q (w 0x74c0fd82970599 0x22fa34ac2a303da 0x77450446a3923e 0x94c3b246bf83ca) (w 0xb041068a928dcf 0x18642c246f58486 0x17ac2f3853f0b4a 0xd9c59f83808c33)))))) (q (q (q (q (q (w 0x1c1e39185968def 0xaea38ac66f0485 0x19a4121471784ee 0xeb41d1847c8cd3) (w 0x8ee11d831e8e43 0x17630e863100b9 0x2dc2318c5fb17cd 0x169c2ec47258902)) (q (w 0x10cc22584ce8e4f 0x134c26747299676 0xc7c0ec87408e73 0x1d06337862d0486) (w 0x22da3a2c44b0865 0x9b418f47cb83c6 0x85c291855c9007 0x250652f85e29233))) (q (q (w 0x17d24a1c3a30719 0xe841c649598aca 0x273e2918594936b 0x210a4e9c5bb0e39) (w 0x37c23447cb8f96 0x1f440cc876693ab 0x4b43df49dd90e2 0x14624f7c8630fc2)) (q (w 0x296430049f189d2 0x2c00386b093ff 0x2c00387f28d63 0x2c003869a9407) (w 0x345014a23801a 0x130c22584349407 0x2c00687f6945f 0x2d544b04a31800e)))) (q (q (q (w 0x1cd42ed49618b3e 0x28ce22584308e6b 0x28de26c84db0f89 0x28ee3e184990efd) (w 0x28fe45884990f25 0x290642d84db0f59 0x292e31286f303ad 0x28dc3da84e91165)) (q (w 0x1df42d38778946f 0x297e14a832a94b7 0x211a366c6cd0835 0xf9c0364a618a46) (w 0x2d82536c0830116 0x28dc4f54a7b8b4a 0x28de188836493d7 0x3d2543c5650fbd))) (q (q (w 0x2cb2549c4791616 0x2c662f285e7075a 0x172c2298375165d 0x18142fa4b1b9632) (w 0x2cfe0a584ce965f 0x9445b0c5410b09 0x2e7e01b811c96e3 0x2c325efc9f70b31)) (q (w 0x2f9e0178b0d8c2a 0x13325f5c9d90fb9 0x159438d4bef829a 0xbc546471b8c0a) (w 0x2fe610b855c951b 0xb325ffc4d90fad 0x18344754c0592c2 0xb2a605c9c71182))))) (q (q (q (q (w 0x24e43a84c118602 0x123c3c549398a46 0x123c3ca4c1390ce 0x122c45f4c158912) (w 0x1e4260bcc150f42 0x1e0260cc8950932 0xbf41b24c1b8932 0x166c0578296983b)) (q (w 0x30644504c1f8552 0xaa41654c21982e 0x22e4245879a9847 0x309e29585a2984b) (w 0xb4416580a7052d 0x1e942018bc49853 0x61c0d981af0eb6 0xd0c19f8a22978b))) (q (q (w 0x2e3e3038b8e9857 0x17aa5afc18916bd 0x3082616c4770746 0x27aa617c4810bd6) (w 0x1f62618c4d3099a 0x256e4ad875b0356 0x1b2582c4d91609 0x4b43d54c3380aa)) (q (w 0x97c1308b72986b 0x30e655b87cc986f 0x188a61dc0bd0249 0x30ea61ec6b500ee) (w 0x2d6a61dcbd1061a 0x115c3184b5b88e2 0x28be0568a2e8c63 0x27725fbc2ff17ed)))) (q (q (q (w 0x6cc5d749dd92b6 0x305660a8c18987f 0x29ca60cc60906b9 0x343e44a738c0a) (w 0x1a6630186988f93 0x2752533c60514cd 0x141c20d49d58a16 0x2e2624f8b888837)) (q (w 0x13a5c2c5091709 0x180c5814c41805e 0x2f0e2828bc29607 0x2e2a5b8c60b16e1) (w 0x12846164b8b8c2a 0x10761b5841c985b 0xef23b0c5330ec1 0x1814507436986d2))) (q (q (w 0x17fe30985fe877b 0x2e3a4dbc1a3136d 0x182c49f4a0f8a02 0x2b263018ac8927f) (w 0x2dda4fdc60913f5 0x14044bf4b778a62 0x17ce30885f292ff 0x2cca2a6c52f0a99)) (q (w 0x14c44164b338c12 0x1afe0dd86be905b 0x2a9a409c52f1025 0x18445e24aa78c1a) (w 0x196e285865a971f 0x3ea30cc6050c31 0x2b9a07cc0f9000a 0x13e45c440fb8c22)))))))) (q (q (q (q (q (q (q (w 0x12de28384b689f3 0x2cd2283c4a10705 0x18544bf4ae78c16 0x2cd630489fe92ff) (w 0x15d2350c6130d41 0x18d403e45758c16 0x63c3e2407d8c3a 0x17342cf461d9182)) (q (w 0x140a9463596aa 0x134c2664b898006 0x310e2918538978b 0x149a622c97b0a31) (w 0x140f64c478de6 0x2b42d14c49852e 0x21fc2b2855c9897 0x313e00581c2989b))) (q (q (w 0x1a1e31c868705e5 0x314646b854111d5 0x2c82629c1f91851 0xb3247dc71311f6) (w 0x239a62ac5e50552 0x237262bc8d30a82 0x1b7a62cc8cf0a82 0x316e003800b001a)) (q (w 0x225262ec5650be5 0x317e45e88a50836 0x1405281ed0591 0x318607782cc8593) (w 0x18d2631c28b12c1 0x319e1458c658a56 0x1e92634c4150b25 0x7e45e04c6b8362)))) (q (q (q (w 0x340e44c6d9802 0x1f22637c0070016 0x340e14c718506 0x11342e54c738016) (w 0x23942d388e098eb 0x1f0c26f88b098ef 0x31ee2d3884e98f3 0x176263ec457137d)) (q (w 0x10a42ce4c7f8a82 0x320e2148b0a9903 0x321609581290c45 0x3202643c14d099d) (w 0x9845114c898b4a 0xd94197832d1917 0x2dae2068b6a991b 0x323e195833918e1))) (q (q (w 0x324612f826118e1 0xb32649c0a50655 0x32561458bc10046 0x8c0f48c710599) (w 0x326612b86b4992f 0x11e423f83a114f1 0x2fae5f5859494f3 0x326e1d483a70bd5)) (q (w 0x165a64ec38707ed 0xa0c2e54af995f2 0x3bc3c04c9f8516 0x328e39185949943) (w 0x2f12652c2530eb5 0x6cc6464bc5881a 0x180e3018bba991b 0x29ee25d8a7b0bed))))) (q (q (q (q (w 0x254449286d90e7e 0x20ae4158b829777 0x1f7a653c0f305a1 0x181c492873f14ce) (w 0x1f9c3ec84e9005e 0x1f8419887a50666 0x179441385ea9953 0x123c0698926904f)) (q (w 0x9dc15e492785ce 0xbec1828c6e9957 0x32be159871c995b 0x1c005800d0cfd) (w 0x2c00386ea9963 0x1c0e24cb3801a 0x31bc31a4cb5801a 0x1ed265bc30105fa))) (q (q (w 0x16ec2f24cb9825a 0x32e609f8cb89977 0x1e4265ec27710c1 0x212265fc0df019a) (w 0x1ffa660c839042e 0x330e35b898d09b6 0x2c00680071319 0x331e306892c998b)) (q (w 0x332609a813f0f49 0x20fa665c12f0f59 0x32fe65f8789019e 0x6460c881950edd) (w 0x2c00680070d5d 0x1ac600686b0999b 0x333e3ba80750fbd 0x33463b680750fad)))) (q (q (q (w 0x20a4669c0750fb1 0x1c5430048298ede 0x213c0f188d48e2b 0x1de403a87e299ab) (w 0x1dec03a87e499af 0x2b0453c84cc99b3 0xeb44764cdb8852 0xf140e34cdd8746)) (q (w 0x115c64185a1014e 0x29c466e8379168a 0x10a42668ac119b6 0x337e302875099bb) (w 0x2dc2670c0df057d 0xd7251ac251146a 0x339634e8ce384a2 0x339e16f819306b5))) (q (q (w 0x24c674c2750581 0x7c415081ca99d7 0x1b3c62f4ced8a66 0x16d433b872e98bf) (w 0x21e213fc29d04fe 0x98a33bca6511e2 0x15945fc48f18402 0x214101826299df)) (q (w 0xb845ae4cf18112 0x33ce14585a096bb 0x1b92544c1d51511 0x1d43ea46478c8e) (w 0x33d641286e58ed6 0x2e2a67bc4e10d59 0xfec2b74cf985de 0x33ee12b872e8adf)))))) (q (q (q (q (q (w 0x33f627284e10d69 0x33ee1508cfb0b69 0xb4267bc4e519ed 0x162c6144cff81d6) (w 0x75e37881d69a03 0x292e2d385b31495 0x340e17282db0c49 0x146a682c7090ab9)) (q (w 0x188c67e4d0789b2 0x124424a8b769a13 0x343609d86169a17 0x66c282860915c1) (w 0x344609687b29a1f 0x344e2b28d0519bd 0x2b823f4c7e90c01 0x225268ac5050336))) (q (q (w 0xae45744d178336 0x2d542184d19968e 0x270c53d4d1b8b46 0xd0c3fd4a7b934e) (w 0x347e18787fa9a3b 0x179a68ec33f1a39 0x341a185c5bf0616 0x185a683c6050806)) (q (w 0xe5c3554d2181b6 0x10c22380910026 0x146428d85f707aa 0x1cfc0b18161030a) (w 0x1a3c327862b12f6 0x4b427483210d2e 0x260a021c6070a0a 0x181c282813f09b2)))) (q (q (q (w 0xf561fd8c988123 0x24a2223c6150e91 0x10fc2dc464f9842 0x193e017864e9933) (w 0x3112691c277168d 0x31fa622c69709b6 0x100c5a44d258c16 0x34a626d8b489a4f)) (q (w 0x17b2695c3450ff5 0x4ec5a54d2d8aa2 0x1d2468c8b37026e 0x34525a5c19b1a2a) (w 0xb5c68a4d1985aa 0x9445a84b4b9696 0x34c6128889c9a5f 0x90c699c2171135))) (q (q (w 0x34de0f188989a6b 0x306434e89171a6a 0x215c3ea8d311a2e 0x21b44518825107e) (w 0x18fc00980e2922f 0xafc1368275166e 0x153a071c1e30576 0x153e29c853d072a)) (q (w 0x1a0c13a8ceb168d 0x1d43b5463f8c02 0x33ae3d981b11833 0x34c617281db0575) (w 0x1dac15f81b1161d 0x90c12280750306 0x4b43d9889903c6 0x20fc44d82170646))))) (q (q (q (q (w 0x1a0c3378917104a 0x225430386010c5a 0x245e42b802f1146 0x27fa69ac1830581) (w 0x245c3ea4d339a66 0x343609b8d0c922f 0x348269cc5650b09 0x76c54c4d2181aa)) (q (w 0x76e107821503c2 0x14f20f0c21713fd 0x1bce37980170a4e 0x2a643118c4703bd) (w 0x18545a541df84ea 0x33e4071835893ff 0x185430086a70d06 0x220445089a113fe))) (q (q (w 0x225401787f9112e 0x38a4d0c83f10da 0x38e30a83591716 0x270444d826b03c1) (w 0x179429f85390a42 0x1d3c37c81e30b76 0x4c31049ff907e 0x8541078b8b8396)) (q (w 0x227c13b831f0582 0xb5416e82d713fe 0x1a44353868301c6 0x2bd45a586010c7e) (w 0xbc3fc88971102 0x20fc0f188950c2a 0x245c41288571342 0x66c3ea40e390da)))) (q (q (q (w 0x165464c85989343 0x198c39785251697 0x2262623c61f0c4a 0x60c3ea40e381c6) (w 0x1ecc09687d49933 0x1bca69dc323068e 0x77c00982bf1a06 0x220469d8215041e)) (q (w 0x77e0f187f9112e 0x2e2a379c2171a75 0xb0410a820f05b6 0x220418f8d310576) (w 0xb6e0f187f9112e 0x1bcc16d827703bd 0x18fc34886830df2 0x78c57a86010e9e))) (q (q (w 0xb6e1a08d2a83bf 0x226231fcc990581 0x16520efc60d03be 0x1bc40e585250b56) (w 0x20fc0ef88568a4b 0x38c0178917104a 0xb6a0efc8951142 0x2942379c9ff0622)) (q (w 0x1bcc44f82770c7e 0x2bd430086910d06 0x2274308883f03c6 0x209401788571132) (w 0x2254071891703be 0x1e403b862081c7 0x18fe107824283bf 0x1f52379c0af0521))))))) (q (q (q (q (q (q (w 0x77c0e54917997e 0x136409f8a7a93ff 0x326630a8d149717 0x265609f89951715) (w 0x126e33086d30935 0x2c52330c217063d 0x2642a446d3850a 0x344a2a4c323063e)) (q (w 0xaa458d4b8b8a46 0x185468c4d159632 0x34ae29185989a33 0x300a4bbc0e712ed) (w 0x300e4d98cbb075a 0x17142aa83ad0bcd 0x24946724bdb97b6 0x1c3e387857699cb))) (q (q (w 0x2512223c251088d 0x1c142b04d318a82 0x227269dc52315ea 0x1c042a74447888e) (w 0x111c4124d3d8c4a 0x2684436802f112a 0xb2a223c86d112a 0x2d924d0c2a50556)) (q (w 0x5a42664d3f83be 0x21b468b87d49a83 0x350e1198cf09a2f 0xf64022822b00b9) (w 0xc8c2fc80c70196 0x18b44d38adf02c6 0x1bb437189490ca2 0xbf468e4045825a)))) (q (q (q (w 0x347202ec0e3088e 0x111c02e836504c2 0x111c17e82da80bb 0x98416d40cb81c6) (w 0x32e22380cb06ca 0x58e3e085a70f89 0x8ae43f873b10dd 0x22c2140c6750501)) (q (w 0x1f9a33ac8eb09b2 0xaac18b4d1d80ea 0x3516244873a862f 0x351e195822f06a5) (w 0xa060df80990501 0x352616e825906bd 0x2bae06f8aeb0e21 0x17da6a5c40311c9))) (q (q (w 0xb5c30f4d4d89b2 0x354603a87769a9f 0x1d626a9c0750ef9 0x12243bd4d5580ea) (w 0xee1d8803a9aaf 0x1f8255ec12f1579 0x12244714d279a4e 0x356628d85190806)) (q (w 0x327a6abc0751aad 0x1d43bd4d5b88ae 0x249434e89f49abb 0x357e30288ba93eb) (w 0x179422883ad0959 0x2afc3c444518bce 0x29ac3c64abf9436 0x34c3c04a6b9436))))) (q (q (q (q (w 0x32d26b0c45f197e 0x37c55b4cb58016 0x359603a87669ac7 0x16ec4074d678fa2) (w 0x2d4c26d8aba9ad3 0x1b6423184ba9577 0x34005815488c7 0x251620189449ad7)) (q (w 0x10ec1e580791879 0xe5c25d84bd0832 0x2bd45a48acb1386 0x202420cc12f09b6) (w 0x236c3de88c51112 0x25442318ae8987b 0x136c55e44639596 0x1b3c25a8468957b))) (q (q (w 0x254425acacb15d2 0x35be5b287489adb 0x35c63bd82e10ec5 0xb2a6b9c2e115c1) (w 0x13643b64d758386 0x2ffc3f34d778efa 0x1efc09788ac97ff 0x231c20c88e09af3)) (q (w 0x222c3f088ad101a 0x35ac1954d7b8f7e 0x138c35a4d6b996a 0x35cc3f24d7d89ce) (w 0x1d43b64d738f9a 0x118e09f84629aff 0x1d926c0c0751aed 0x9ac5a34d8380ea)))) (q (q (q (w 0x361e11e87e89b0b 0x2d426c4c2170fd1 0x175a6c5c13f1b0e 0x2c526c6c5330a5e) (w 0x37c4204d8f854a 0x4e43554d919126 0x365603480849b27 0x2d244e183cb0979)) (q (w 0x2c526cbc4d715ea 0x140aa4c7198e2 0xcdc0054d998006 0x35ae3e48d6a9b37) (w 0x21426cecd430111 0x4fc41c4d9f8e76 0x368e01b80849b43 0x5ea6d2c06902f5))) (q (q (w 0x36a62788da7817e 0x35d26d5c0bd0235 0x12d45e14d75838e 0x237225ac19b0c2a) (w 0xc0c5f44dad943e 0x190632080e497d3 0x2d723b0c3990ec1 0x362a6d7c60f04a2)) (q (w 0x17c0424d8b8c12 0x36ce3098ce49b63 0x46a64fcc9f0bcd 0x148429e4db5806a) (w 0x36de0ec87148a43 0x36e607580e70d35 0xc3618685bf0bcd 0x18822dfc4d911ad)))))) (q (q (q (q (q (w 0x68c3a44dbb8092 0x1c00686b69b7b 0x343594dbf8016 0x36f26e0c00b000e) (w 0x222c49a4dbd8c2a 0x1ad26e1c80d118e 0xdc6d84dc589aa 0x1e9e0fe87a69b8f)) (q (w 0x372646f84d91155 0x372e1a7823702f5 0x3736041805f0d35 0x8ee13b823b0e2d) (w 0x44c5e880630105 0x25ce4b987ae8227 0x1eba4d7c9af05e9 0x37460c78dcf867a))) (q (q (w 0x1ad26e9c40f0d55 0x6040c186231b2e 0x2c5a6eac07700f2 0xa2c4298b17842e) (w 0x63c3d74dd784d6 0x2cae10b8b2a9bb3 0x12fa6edc4db0f5d 0x1fda1dcc13d0772)) (q (w 0x63c3d64ddd8292 0x37860f18c429bbf 0x1dd24b7c31312dd 0x6643ac4de380ea) (w 0xd0462d4de5831e 0x32943f04de7868a 0x1f0c5fa88b0994b 0x27ca6f4c86711ba)))) (q (q (q (w 0x1f0c3f28deb825a 0x6643b24ded90ce 0x184430388e49bdf 0x37ce30e87e69be3) (w 0x37d6431821711b1 0x318223dc48108f5 0x29625d0c0ef1742 0x1d6a52cc6ed042e)) (q (w 0x1f9a1d5cde50756 0x1b9c4314df794e6 0x37e60c78ade8dcf 0x215a0c5c18b0f6d) (w 0x4b43f44d119a22 0x347668e877c9bf7 0x2aea6fec1b31485 0xcbc3fd4abb831e))) (q (q (w 0x35466a887e09bff 0x43c1684e018c22 0x66c0ca878c9c07 0x66c0d487809c0b) (w 0x227425a88ac8353 0x122c0678d6c896b 0x381e1a48a309adb 0x1ffa704c0750ead)) (q (w 0x382e006800b000e 0x38364588abd0f85 0x383e0ca818f0efd 0x383c3c0819f0f49) (w 0x384e24c88669c23 0x38563d1849911d5 0x1e2a70bc9eb1595 0x13a43e14e139c26))))) (q (q (q (q (w 0x386e1e38c9c9c33 0x38763d1848b1145 0x23aa70fc25f1b81 0xd0c70b4e199c32) (w 0x9840d88a369c2f 0x388e0d883649c43 0x7e41028bc11055 0x1e02712c2fd03a6)) (q (w 0x1d5a0d3c199034e 0x389e0d3875b032a 0x3422714cac90d61 0xffc03b8079026e) (w 0x38ae19f86b09a13 0x1d3c574899b16d9 0x32ca716c0cf16db 0x38c63de8e2f8686))) (q (q (w 0x2a92719c3431445 0x6547164e358362 0x382a716c19515e2 0x317271bc343067e) (w 0x35dc6e488ad04a6 0x270262ec5ef09b2 0xeb42aa4e398f92 0x12b271dccbb1366)) (q (w 0x32ec4d98b750aa2 0x38fe1808c009c7b 0x3dc00480a5158d 0x39061458c95059a) (w 0x19ca716c48b1c59 0xffc1e8890f088a 0x2b2c3a78541127e 0x34244564e43998e)))) (q (q (q (w 0x21643fe8883114e 0x2ba4565892d1166 0x33c24581951ada 0x10bc07b48839c5a) (w 0x2c9416685a303d2 0xac440f4d0985fa 0x4b41a387b4903f 0x38b46b68ae910b2)) (q (w 0x220e06781951106 0x38b4565833113d5 0xccc441848b032a 0xd0c3d948839106) (w 0x225c42b80431c5b 0x1fec45187f91102 0x391e5ba8b309c8b 0x2a92699cd3310ad))) (q (q (w 0xa143e4804319d6 0x22043fc8b1504d6 0x9ac6994ceb912e 0x14ac18089611a67) (w 0x1760d8805c9c93 0x10c3d980750ed6 0x39246758d0904d6 0x220444b88570a56)) (q (w 0x21a675c8a30ff2 0x23dc029803d04be 0x5ac0a98b89036a 0x29fc2148a710992) (w 0x30b45b385551706 0x13143e48aa5051a 0x13220b5c50d0852 0x2dd455888ed07ea)))))))))) (q (q (q (q (w 0xc040b54b678852 0x10a42958b671662 0x29c40b784c882d7 0x30b450e8a7f0852) (w 0x10a42958b671662 0xac4098416f85fa 0x33ac0b7816a96cf 0x5be441819501fe)) (q (w 0x2d3c2f284a10aa9 0x8dc0434ceb8602 0x6d2725c25f1c93 0x1f245528e4b0686) (w 0x9c00f847d1226 0x37a2725c0f305a2 0x194c34886e115da 0x32da576c9eb0caa))) (q (q (w 0x2d3a65bc2f70f92 0x28726f4cc1f16b6 0x1072711c2611c46 0x146404e8493092e) (w 0x270c3708b2b0976 0x195432983cb0d22 0x65448587310122 0x3912048c13f09b2)) (q (w 0x314166826b050a 0x225c42b889b0122 0x162c0ca88931146 0x35dc62e8d4a813b) (w 0x1dd2398c51d0a32 0x1d43b687651656 0x317639886ed0c5a 0x352e434813f1165)))) (q (q (q (w 0x25244d381850bee 0x27ac28c86ed0dc6 0x2e0c2408c5d1c6a 0x37a42d28c2d0aaa) (w 0x33ac13582850f92 0x3572722c0c5162a 0x65462e8e4d8932 0x384c6fc8a3a9c9f)) (q (w 0x38d44f58aed1596 0x9ac1428e4f0f92 0x5bc0ca80ff162a 0x38d419f8c4e95db) (w 0x6547228aec989f 0x314441816f013a 0x2424683877a95db 0x3fc70a8499147e))) (w 0x1c8b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,846849518089057878094811643976),(16,109412682498185),(23,95),(28,954875282531164297),(29,1049431081818857606),(31,972895730300936330),(33,20771215915279992755492794126762762269),(34,32245807291462555348314668855016078309596625838096),(39,770094),(40,1094493471136882835),(46,7896075760540889260118),(53,544755278406032920444406988938),(57,8080597253270478733451),(62,19948973277228446670471174),(72,95792390556947835113050410017784430292354188045393942),(78,12656126847351786552863749050400817540576353498588021640126489),(79,5050894460773731803735194545209366),(89,1135012671227527324),(93,64383048328715367900954771),(101,9335016373882610393174),(113,117660227911766),(124,117659959230615),(125,13577312604388663763017),(137,616559730283808044541407273099),(140,1135012671227568284),(152,98416425255046),(171,119859250954395),(172,986403230916870298),(177,9298248970029465772060),(181,5111768925175935234797945666994328),(183,2810224685867037018254571388817872584045748249),(188,14832279698),(197,702614320642777105),(200,79167052046361),(208,8966135548799832473746),(211,83569393541137),(212,83569393803297),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(235,222109000056931),(237,2028404386284037923464322595741730),(239,14942159963120948469778),(240,4722848419710780194863),(243,136354006221005),(245,12215189671),(246,11275657350),(260,136905573990569),(271,12483657899),(272,11544125578),(277,76170370280882236046180384),(285,777520040665255826518918438959),(299,123616834470152191827386402),(306,869295894427861136),(307,12886352016),(308,995415928333795526),(318,14757656497436332810258),(319,36272091640008663909163026),(320,282270278373146871828672757766),(328,837769598330101906),(329,1089973376620331187),(330,1089971177462849682),(331,1089973376486105234),(337,8929061901822569136274),(339,116560246309013),(344,120960977617035),(356,6789226075724734226579),(365,1139528366422294614),(389,1121529912375124149),(390,1121529912375025817),(395,1116998273120780456),(436,32040223946946570214768650),(440,14794739153262386675778),(448,1468220762355195910),(449,1089990971088363721),(463,118211527385238),(469,85771571437601),(475,1121523865061097589),(476,104576031423285595711201291),(477,1486237360156401674),(478,37783101309053561691562010),(486,1630361895557636173),(490,153824247165813226898073070772647151149090),(498,109417084343102678267330634),(500,9335174031209609765079),(503,14020102025498824892461),(524,1427404239212061086554714628327254987391623197),(525,12618090910408166268950),(526,282280555275775397087943393298),(527,1089990971155439762),(547,14362869846),(552,9187577548526832779416),(556,981847947531182163),(558,73752592536779443454320793),(561,2596388618048186549767325564010527),(573,968389381894357081),(589,2434136767347830231678982132613144),(590,121510599147718),(602,4422095165786380336124821997084694),(603,12618090910408166268998),(610,1094498968963571890),(630,2515266406971510306941989988876316),(636,9335146994218279608473),(643,1121529362753708233),(646,1094498968963571893),(655,73450582456316567458594962),(656,1612413468081176614),(658,549957784193497929607120731413282958934050),(659,194621209395299),(660,136355885244595),(661,227),(676,6368958896100904042723409526079528),(678,2535600816102142132265419658395682),(679,891425031574052344718489354278),(695,111225898334040836526579789),(698,4103505916690493054526937070523963172245274690),(699,13429788193594314162220),(712,114852675792885822756905011),(730,13724918087124272185396),(731,13724936101522781667380),(732,13724936103172250435636),(735,1134963187700703323),(746,911162559004888571988586995760),(761,279807093454717274161278091281),(767,37783101309046965024325649),(768,28992077918),(769,563016481593081948),(779,14351864145614343323654),(780,75263602093181567148851248),(781,14499438098204019736582),(782,1134992876326101023),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,15089887040847405711394),(787,118211795402887),(788,136905573990600),(789,3514655),(790,3547451),(791,1121515066820534441),(792,16443654365),(794,9298276039463032750258),(795,1094495120471548105),(796,14499591230488700059682),(798,3350805),(799,11142099159290017587238),(800,118477903405421912725274630),(803,2892057),(804,3514649),(806,3416349),(807,74961296707188076745490488),(808,3547421),(809,3383583),(812,1121530462063755417),(813,4722758313631493079065),(814,52780920610863),(815,14794739135668052885538),(816,1414189110826254383),(817,3187043),(818,3187015),(819,120960977158283),(820,1445681871819456550),(821,12416508038),(822,3481903),(823,3547439),(824,282280554095039643588122443794),(825,4192714342501109059612010883309064809450373186),(826,9298276025712023183453),(827,105562780344367),(828,824256599552082054),(830,100617260548230),(831,684627416971264024),(833,3547447),(835,2028399433919380983149711151349784),(838,3350841),(839,3383611),(840,3416379),(842,8929061901821495361670),(844,1711436585998639196),(845,80273610948638),(848,299615645461891771489036132384),(849,113648177151315388454928472),(851,3547457),(852,14647165200672710262850),(853,2028448957264014187361744988487686),(854,14942313105852063088706),(855,80273610948710),(856,1089970077414260850),(857,80273610948720),(858,15052993570294320398402),(859,702641815480746012),(862,3187019),(863,2089335797133173826439968242941962),(867,503638508511097500995821946896978467684418),(868,121510196502728),(869,2892119),(870,21269980649851854681295169527417667606),(871,3514711),(873,1094475876803190952),(874,3383643),(875,2842911),(876,3514715),(878,869289297358069899),(879,1116972981198831736),(882,117657408553007),(883,837748699420827695),(884,2596428235151942711924780267995153),(885,80273610948714),(887,1441220604597829680),(889,950361788171845811),(890,6288294749438710112992674367979542),(891,30226318708690562383929350),(892,3449191),(893,2596448044912654372142095438118944),(897,2974017),(898,3416427),(899,1878064824006098994),(900,3481963),(903,2515296122368525333366585419956258),(904,10551929453568162258970),(906,4722789847626051567654),(907,11437499272096421175334),(908,38690238422652149052342320),(909,4612194984016132948048),(910,1099011914909311159),(912,128107534688406),(913,3416435),(914,118207567044679),(915,113643749973274493660758072),(916,599229175598864247485581377675),(920,58491143521541801809449655582419443744),(922,2596448045819348736855267885908000),(923,3209999204295301636121),(924,120410080493661),(925,563003285842886688),(926,3579060201952221806617),(928,130873009199293903900368938),(929,4722762847470307696671),(930,1089992620221554834),(932,576512433712398368),(933,12416630951),(934,986399382491603098),(935,28186771550),(936,28455207006),(937,1094493471136735379),(938,837771247530205330),(943,16376553682),(944,2434178864865653283477311055216692),(962,1139531116342476954),(963,977399330801057994),(979,1368201),(980,1121523865128444088),(996,98968060395688),(997,100062000963623),(1012,576512433309696026),(1013,13651153627726985224245),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1021,963869287847886934),(1023,981864992377716826),(1025,1414162722278776874),(1027,13960265803),(1029,1950089428668301334),(1031,9003105606939157643476),(1033,2454431560583041301546289728946210),(1035,14161469587),(1037,1135006073687965820),(1039,8117553796211801292946),(1043,9298280542513306992820),(1044,1179744),(1045,623997044361371742119478616244),(1046,2535600817311215543840439949131810),(1047,7626800087267668160892827654226016),(1089,477883544369476190741188567065),(1142,1094495120471548102),(1143,79172421287985),(1144,105565532856492),(1145,196819561537603),(1146,196819561537571),(1147,14832836817),(1148,79171682689055),(1149,13614242124081880907846),(1150,2629919),(1151,11843233051280771596310),(1152,136347026006112),(1153,136349643227225),(1154,5608355196092069716057),(1155,968365189417205895),(1156,136349643309145),(1157,10551947470165694996502),(1158,708176663915671775896394014742),(1159,3449209),(1160,837722313356206107),(1161,1117012018828288152),(1162,119311441690777),(1163,963870386016665623),(1164,109412029912708484048576559),(1165,316941969755170267668999782422),(1166,12986944725439260139551),(1167,13872496542763753201752),(1168,981886980193509403),(1169,2892063),(1170,27717009502),(1171,38690090808156164995727385),(1172,4722911482202540408888),(1173,23690477662),(1174,4722803383716452892704),(1175,118211460284551),(1176,79171683098705),(1177,79171347423262),(1178,2028448957264014187371642338213922),(1179,3481959),(1180,38689869460746878073749542),(1181,9664512047),(1182,4722911475605470642232),(1183,4464634545523806421080),(1184,108208048433055081740124230),(1185,128107467563142),(1186,38689795660256485818368017),(1187,14228791441),(1188,3547423),(1189,11142297321521979711530),(1190,96718788444595699400957984),(1191,981870488190722141),(1192,28723642462),(1193,4722789852024635015190),(1194,101167351095319),(1195,968386083359498375),(1196,14020102025498824941675),(1197,9664208929),(1198,8356652372349728772538716756770848),(1199,1094477525801844870),(1200,9298276039463032791218),(1201,1711436585998581813),(1202,13577348635934796931113),(1203,109962371203209),(1204,309521583996834513706558095408),(1205,837771247731761298),(1206,38688024570136484945068058),(1207,1121523864994062489),(1208,1139547611231568050),(1209,864759302471499804),(1210,115154907121677145612156960),(1211,64684283546847403920375894),(1212,55314591967526261657600136),(1213,3514721),(1214,2892097),(1215,37782510941179012280877088),(1216,3449143),(1217,2596388618048186500197491214073878),(1218,3121473),(1219,316941969902793790644325449754),(1220,157783878352922),(1221,1134987379708313724),(1222,80273610948704),(1223,139102919434394),(1224,1396217593001721878),(1225,4464634531777360625696),(1226,69292378558581835830669463462978478111),(1227,2810167),(1228,1292563883072208918),(1229,3449175),(1230,232759326963731764560974307354),(1231,2547999),(1232,12282405030),(1233,139103053766856),(1234,1117010367546597430),(1235,3416445),(1236,75263602133733207933354120),(1237,9187573042176412975271),(1238,1116998272918749241),(1239,2434136759790973803798492227059736),(1240,14315123807345938333762),(1241,1139547611231617208),(1242,119311374540934),(1243,37782510954694209209499677),(1244,986407080079573139),(1245,824241204979908742),(1246,2176963526167573512214),(1247,9298280542512233480392),(1248,1139547611231699122),(1249,3416411),(1250,1139547611231748312),(1251,16644055165),(1252,2031745),(1253,1089990963436904531),(1254,13208413754460270542886),(1255,13651113095330943262770),(1256,118761685434503),(1257,9335174031210079281335),(1258,12617969311018801094687),(1259,63228831621150),(1260,133047819984926),(1261,63228831621216),(1262,12886081569),(1263,981870487116439579),(1264,118211795427475),(1265,102265051201563),(1266,842274297670213779),(1267,3481969),(1268,6899901992032109551670),(1269,138553096110173),(1270,14295900304),(1271,102265051283483),(1272,871548477895258300936769241117),(1273,1414189110826229786),(1274,38689094508318756245340177),(1275,3449203),(1276,1418697662014439474),(1277,4612208486566060294176),(1278,981884780365078567),(1279,2028404384168122559704495900844050),(1280,4706061311074321844431722932387976),(1281,837768498281513018),(1282,65289669010057027776749704),(1283,102266796662930),(1284,2028404384168011861222355525255174),(1285,2170465435547780508135207559380998),(1286,113643749955256794804297784),(1287,37782510941179012280868881),(1288,1135043453391888414),(1289,1116998267818156087),(1290,1630414672786972770),(1291,13651153631026661179442),(1292,1135028616293875868),(1293,1116976274834137143),(1294,138550948733084),(1295,1116994970223206443),(1296,13356005718149586042910),(1297,98967590600734),(1298,13208332681418425950255),(1299,3121467),(1300,1616823056242884630),(1301,96718788480624496352821280),(1302,111225898279992692725637137),(1303,133055739748507),(1304,864790096045736000),(1305,995415378779332754),(1306,2596448044913060241031468706816032),(1307,1121502421899878560),(1308,864757652734271518),(1309,9150287705671201398812),(1310,1139531116342493384),(1311,9150566928848098377817),(1312,837755298839748666),(1313,79171280035871),(1314,9664462895),(1315,990912328639144083),(1316,1094495670428213395),(1317,2535600817310809674953263623241762),(1318,139104060407989),(1319,9335169527061367455961),(1320,1414193508872806426),(1321,1103514963975757970),(1322,7121204408759574691976),(1323,13355960682153647882282),(1324,1589829496293703727),(1325,9298248963432396005392),(1326,139103053611165),(1327,73146911988722732079726738),(1328,819718361281486902),(1329,9664208945),(1330,79169199677487),(1331,1711436585461702748),(1332,101167351906355),(1333,1116998270905163831),(1334,53199082463666751790989448),(1335,118761685852310),(1336,1094495120404332698),(1337,13577366650333239574576),(1338,968390482077515978),(1339,118211594215559),(1340,995413729243398294),(1341,8458366497383761163935109322858522),(1342,114362766647431),(1343,120410751983816),(1344,106115020226720),(1345,7084297404314104045593),(1346,118211594076295),(1347,68727060930590),(1348,1116998273120706712),(1349,7084387452663326171179),(1350,37782510941183410327388192),(1351,9298280542513307254996),(1352,113643749955257344492765209),(1353,7969961829223346929810),(1354,105560834596928),(1355,120410483564742),(1356,16616688732438838669006218255830958086),(1357,138555110105300),(1358,16645005533),(1359,1094477526070509718),(1360,9335043412525758087340),(1361,1094477526070542490),(1362,106115221528736),(1363,299616552193190518950048956448),(1364,1121530462131003561),(1365,1103503417626951836),(1366,106389641527148872540094481),(1367,1094495120471548054),(1368,133605831188693),(1369,1094498968963555482),(1370,118211594494102),(1371,100065222246431),(1372,995408229403074696),(1373,2596388618048149642768378994352157),(1374,2596388618048149642738140813959190),(1375,1116992773347090489),(1376,120410617782426),(1377,10551929440923711389721),(1378,1094498968359362743),(1379,1094477526070411402),(1380,4612231017210527285304),(1381,4722803383716721393696),(1382,4722789871818260496410),(1383,563003285842837578),(1384,102816283836554),(1385,1441220604597829664),(1386,14161502355),(1387,7505387856700126030729720984199195),(1388,13356005721448725102666),(1389,109413823348873),(1390,282280554095039643588122443803),(1391,86441664356061815668711446),(1392,576512433712463904),(1393,13960298567),(1394,12765709902292852490266),(1395,114852565094406983399596124),(1396,4722789838828884672534),(1397,26296202859679909463449626),(1398,188590985963374493521532761698824347751697250362056729),(1399,869295894494970001),(1400,8154037394664548139040),(1401,11879637126),(1402,27918336094),(1403,4722929496601989464156),(1404,1544798451580682290),(1405,21140340830),(1406,38689094625413994817773590),(1407,38690238350587407785787421),(1408,123615100291544634567647238),(1409,11806479223652350337056),(1410,4722929496601251266651),(1411,4722789853673566847002),(1412,38690090763120168722120729),(1413,118761685926023),(1414,3579091739248066830361),(1415,106114684551225),(1416,1950088878576943126),(1417,1121523865061089449),(1418,101167352135848),(1419,316944992291129787567034458143),(1420,136905573728423),(1421,9298280542510085734567),(1422,136903694811253),(1423,2515308503280075497729613917339700),(1424,13208413754460270772294),(1425,2596388618048186536256528225402902),(1426,869295345343209638),(1427,1121529913046376658),(1428,1139547611231781084),(1429,94904624852840169098043423),(1430,15638003879),(1431,1711436585663078508),(1432,9298276039463033012434),(1433,114859759342597481028821024),(1434,4612109392530448465962),(1435,117269494144196338226946082),(1436,1121530461929537689),(1437,986403780672577675),(1438,1139547609688015048),(1439,990912328102027403),(1440,990912328639078547),(1441,11437373169657520209951),(1442,121510599155912),(1443,576512433309761562),(1444,4722803383716721328160),(1445,921139219441970303187357696050),(1446,101167352135815),(1447,1121530462130938039),(1448,563001634830286880),(1449,86441553801710807428620317),(1450,133605831123122),(1451,122407096840658888262115334),(1452,11806492703664101392409),(1453,119861331779735),(1454,38690090763108074094198816),(1455,86441664338046867269173273),(1456,111225898316026438285582384),(1457,145657470096019569166547312004427082432546),(1458,122105197422654854925770786),(1459,8117553796211331489926),(1460,1486237360156401707),(1461,972895729294188627),(1462,4462672369229669101747390197784598),(1463,102816485294234),(1464,111225640025577860217970735),(1465,819754099772031030),(1466,133605831155925),(1467,2535581007851665260734022372622370),(1468,252561531298705554139634548742),(1469,139104597278924),(1470,1139547609688088780),(1471,120960977551387),(1472,118761685434451),(1473,1121523865061171383),(1474,12765709898993713274909),(1475,1094498968829264072),(1476,102265051635847),(1477,37783175123059703584374826),(1478,114852675792886373922201692),(1479,7139886074005461652203005257957406),(1480,8929206035155875692742),(1481,981904030141407378),(1482,120960977551507),(1483,7627107077052457967525339046019156),(1484,1139544311555875029),(1485,972895730301067417),(1486,7674768884197953249416),(1487,65289410570967669760229521),(1488,534855084556336815274632355976),(1489,1139513522008572042),(1490,133053122240658),(1491,8929066404872709161106),(1492,1396214294534086678),(1493,914333540640178315),(1494,15200693613226860347424),(1495,869287647553724561),(1496,63475173277808086433841299),(1497,8929215044004330766538),(1498,94909679945352030904270907),(1499,114852675792889121291837497),(1500,4237577170420660731499775367793933014593445922),(1501,601692661014597149105536589850),(1502,118761684885527),(1503,1666447872617250931),(1504,1094477526137757862),(1505,235301998436383),(1506,120406858768467),(1507,121510733349021),(1508,7674741838960152158348),(1509,1089992070801309901),(1510,136905573728345),(1511,136903762043084),(1512,136903761952921),(1513,1121502421899804825),(1514,76171514204260216671240372),(1515,1121523865061171353),(1516,869294794916208694),(1517,9335173998771600531624),(1518,15532703509397612847192),(1519,1896078671618916402),(1520,4722888963654916227154),(1521,842273746773524627),(1522,1612416766616059942),(1523,436899747295928345),(1524,65288746528717261354746001),(1525,13651680549434284195870),(1526,601707171482019217629267410998),(1527,990912328639144093),(1528,936828446482432033),(1529,1094498968963268755),(1530,11585037213481465929757),(1531,869296444452053046),(1532,13355929156955920621615),(1533,13208765036330985783399),(1534,6494033124652764766344),(1535,1135026959375114270),(1536,1094477526137757864),(1537,1139547611231355057),(1538,76171477315281164491440278),(1539,139104932790485),(1540,1139547609419579592),(1541,16913465473),(1542,8929215044004330766541),(1543,921139219441970303187357958226),(1544,1121502422369714342),(1545,9150422813659485626426),(1546,117657945710681),(1547,136349643120727),(1548,963849490866233375),(1549,684613670324084766),(1550,869295345208991904),(1551,134704335896755),(1552,136353804386393),(1553,1103483076057931942),(1554,83569997979735),(1555,16309174450),(1556,8929061902373466046630),(1557,106114147655710),(1558,1121514518809747640),(1559,1044952773643403353),(1560,1135022565288525917),(1561,918845935957803149),(1562,6715317436811363737627),(1563,7121262966551994310710),(1564,12214992950),(1565,75263159357832243644145800),(1566,40212311245336564986295176087545839647),(1567,106114214731921),(1568,46),(1569,13208386729564038815782),(1570,779940913955108980018349604893),(1571,4125806661722910743014263376384913609589063714),(1572,8929061900174174257319),(1573,1094498966211616915),(1574,896344757853309730557782392874),(1575,477900471950717255278740512902),(1576,1135043453861634153),(1577,73146875104243433854083241),(1578,9187523484988258820246),(1579,1117025756146180201),(1580,136347026014313),(1581,1116991675178483832),(1582,2810190652146285460097830427133171854548926495),(1583,129666223359703027364331542),(1584,968375087236792473),(1585,76171477315281164759933111),(1586,1135043461848137906),(1587,9298276039460415529140),(1588,13651113095330339184727),(1589,869283248499572764),(1590,1094477526137757873),(1591,124806650757288),(1592,842274297670369448),(1593,810742502202335366),(1594,1135041812513841332),(1595,1135040155125457008),(1596,9150566931049000927325),(1597,9150404784419448447030),(1598,76171514217785309808754888),(1599,113643749955257346237980728),(1600,1099011914909573335),(1601,1094495120471548039),(1602,123615100178952994481725446),(1603,990912328102273181),(1604,1094498968963571829),(1605,7121253957703136583710),(1606,7121285486747543805982),(1607,6899906535768945041562),(1608,7121285486199533084817),(1609,842270998262898835),(1610,1094477526137757831),(1611,6899911046515666509959),(1612,53330676482079),(1613,136903225057464),(1614,114362766925959),(1615,623997043402050974995499638963),(1616,968374535332282392),(1617,1878064824006230066),(1618,79168125919262),(1619,968375087236694151),(1620,12953542686),(1621,11437499272096421175318),(1622,1121521114201645228),(1623,1094498966815826101),(1624,810742502202212376),(1625,98967590600810),(1626,98967590625448),(1627,76171292622637906038980776),(1628,981870484633411611),(1629,1139547611231748280),(1630,837732759723499571),(1631,963870386016215063),(1632,837769589873303595),(1633,8043483057952845250653),(1634,98967590600800),(1635,4464548966684519170080),(1636,85768014356507),(1637,6862891406993494630427),(1638,98967590600806),(1639,9664544815),(1640,119856431841327),(1641,6442835985),(1642,1116992771199459367),(1643,133050571571247),(1644,136349106503727),(1645,1094495120403939478),(1646,1094502817254269082),(1647,233104854622302),(1648,11437373169657520111647),(1649,11806492730053185888288),(1650,4722875441308947046432),(1651,11806492703664235601945),(1652,11437247068317056942099),(1653,9187577545226888601768),(1654,14905496164052754554914),(1655,109412398870107956040917039),(1656,7674710320360367202444),(1657,1099011913835569335),(1658,14362476630),(1659,122408351372412926619615298),(1660,1441218407722131481),(1661,19940793260981850140194676532354359330),(1662,123315045737123898500644930),(1663,828762947891437703),(1664,6863017558368784269427),(1665,123617129618052973334986786),(1666,1914089222441812010),(1667,871547570758171732196060299281),(1668,4929185148781697604563276813115544),(1669,20771641885508748052392930660361502754),(1670,117570471193471488694116358),(1671,563003284097794079),(1672,7896044218846057586715),(1673,4612194984015730294826),(1674,9298280542510085726375),(1675,117660629778465),(1676,101711335661599),(1677,8966135553199758000274),(1678,138548129792047),(1679,64684652625860011387723862),(1680,117570471175457090184601610),(1681,4722884448507799199770),(1682,13872496542763753201720),(1683,38689205319407377899044881),(1684,38689205319406831364472861),(1685,13651108587333000773682),(1686,9187577545777181294761),(1687,4612194976866689736736),(1688,38690090848697360352673840),(1689,64684394344392789152415791),(1690,11437229051169768464411),(1691,963817602948653095),(1692,111225898334040836727963696),(1693,38689869460746878073782314),(1694,487304290122605574901487157182466651111458),(1695,2028404388097315963414624241704978),(1696,990912328638931101),(1697,7674710323109146271884),(1698,4612231007314721300512),(1699,76169411027718040785748122),(1700,96718788228417418722279441),(1701,9298140900131283918875),(1702,14020102025498824810587),(1703,960671696029278924051612762146),(1704,9664593967),(1705,1134986279256449055),(1706,702640709861367836),(1707,74958713915298335143878687),(1708,7140022237434078857253164008341521),(1709,9298262516566905512115),(1710,1116971880478531615),(1711,8658067552),(1712,819738700904062999),(1713,819734302857355287),(1714,864770297587687455),(1715,105562780467247),(1716,76473745663672971553325268),(1717,8043622688235273388188),(1718,316941969976580766386052390937),(1719,8194410422751945679639216694509600),(1720,9150404794861318774800),(1721,74960116007462272820838430),(1722,828762946549137542),(1723,9298140877039728304144),(1724,981870488190181403),(1725,4908882913093662504304989176193056),(1726,123314123386407213708361757),(1727,981863889644150815),(1728,76170370064709454267801631),(1729,837748699420811295),(1730,806214708352213018),(1731,4722789853673499779098),(1732,4722848419710780170266),(1733,309513422935706200340051525663),(1734,1693423836756484184),(1735,101167352160424),(1736,8043744286519219970071),(1737,136128068440738034159215693611858126782470),(1738,7674768860558251925640),(1739,38689205319406831163146266),(1740,119857237680263),(1741,1139513521606033547),(1742,936854286347935884),(1743,76169041687463665823301664),(1744,6863008500583537827867),(1745,7674750846159474008204),(1746,66498483964537087903039633),(1747,66498779112442267255906444),(1748,66196547657538609962229900),(1749,55617266144289887205113992),(1750,136351925076011),(1751,36574175430877293685628960),(1752,7674566196924947456136),(1753,508958439301832736),(1754,55616823422429918951276689),(1755,6161789033051561779242),(1756,824242854582894622),(1757,14942159960921925107718),(1758,436900845263912989),(1759,810742502202245148),(1760,98967590600816),(1761,33853022344527157685223464),(1762,1010189298781447905144931418178),(1763,62871558931740610635374731),(1764,1135026959979126877),(1765,5111711971772808855189187672096916),(1766,435803256654173686345596190750),(1767,1139516271390883868),(1768,76471642482576060695453727),(1769,156546505898354161178027518096747805097990),(1770,11693128267952328516968421654941751426121109528594),(1771,330786365831175203159243917802190783504415),(1772,7084252339176946802719),(1773,7084252339178893434944),(1774,58035339130936131205513280),(1775,6862891410292029530143),(1776,108203104088588605979025455),(1777,79171951124511),(1778,702640713216827423),(1779,1139547058119966840),(1780,616560033806683670290162409623),(1781,11585037195888474447901),(1782,94909827262564250803855407),(1783,6862837367096501084191),(1784,16912490593),(1785,138548935098401),(1786,102262097961003),(1787,111230473072524620821037086),(1788,86441775194167088290963478),(1789,4722789853673029885981),(1790,7121168376110975934495),(1791,7896075761092188766294),(1792,79173495037999),(1793,8006715690937836904601),(1794,864774697848676383),(1795,9334917286994763817024),(1796,684626311351885848),(1797,981883686357368922),(1798,337596332612828941804275562976772607959062),(1799,702645111263338527),(1800,85772108308513),(1801,9150422813660022513722),(1802,9298275989428407902297),(1803,5111707020314403319004009452994592),(1804,9298275991627162722397),(1805,8043717277023533613191),(1806,9298122867041077305433),(1807,7121253957702868148336),(1808,1121502421430018193),(1809,9298028310144627318929),(1810,76171513983567890065268905),(1811,83572548182049),(1812,4908788834487855891948499601391672),(1813,8929093420972781052018),(1814,963876434739904540),(1815,869293695404580970),(1816,869293695404163100),(1817,869293695404580894),(1818,869295894763380881),(1819,981890832914423898),(1820,76473745663672969002844328),(1821,1139547611231355048),(1822,626472924476808980763803721880),(1823,9187573029532230672552),(1824,8966081492959786098840),(1825,1427416492866838577283415079489927483971092512),(1826,58491143595840569884531153074871599129),(1827,9298276039463033053394),(1828,936845491127328904),(1829,337595835288306411816410208400257659895943),(1830,74958713915298332459393049),(1831,2810231491348079856679913436800765905307164697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572782,get4 s2572782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c60f8ceb1c95 0xa1416881ed150a 0x3fc04e8aed059a 0x226a04ec16f1106) (w 0x228c44b88570122 0x14ac4b040919126 0x2bb604e8301058a 0x1d428c80451c59)) (q (w 0x215c3fd8c2109b2 0x224c45187f91102 0xc92022c19501fe 0x39143984e2d8306) (w 0x30141358e4e8e63 0x3012722c52b02de 0xebc23e4c058a56 0x11f256dc03d15b6))) (q (q (w 0xfcc2048407170e 0x2b6c0308086970f 0xebc2574adb9376 0xe2c313847d120e) (w 0x1f2412f8b8715b6 0x3914602828d0586 0x3fc57680450a56 0xc0417b816f1106)) (q (w 0x11c42d14045813a 0x74459289ab0a56 0x5a402d409d85fa 0x28dc0e683f502e6) (w 0x12045c18477040a 0x2741358de918ba 0x3c407981d1043e 0x1db409f8764813b)))) (q (q (q (w 0x2524161c18500ea 0x24404e87310dda 0x162c4418195018a 0xbf47118a1d02de) (w 0xf0402d4091808a 0x39140e889ab179e 0xd940b981691832 0xa340f481f91376)) (q (w 0x87c04882cd05a2 0x7444418a1d1c46 0x12ba022c04505fa 0x74c632409186ee) (w 0xc042958c62813b 0xcb471f8c6482df 0x10a45ad41738516 0x14ac5c18ac51c82))) (q (q (w 0x2c940ff8c67059a 0xa2c196817305fa 0x2c52022c0ff008a 0x4b41de41738602) (w 0x1acc37586b709d2 0xa5a398c7f31316 0x5cc053898b854a 0x38a462d4173808a)) (q (w 0x2bb670b8adb9036 0x237236ec3430db9 0x34445744c059bda 0x2b243be4c5d80ba) (w 0x393403a87790ef6 0xfdc010808698cb 0xf14030892d07f2 0x2bb412f83430e62))))) (q (q (q (q (w 0x287c5c5402195b6 0x242448188e711ba 0x3cc0108e150932 0xbdc6328c5d01e2) (w 0x65407f8b1505aa 0x5cc06280451106 0x1860a584ca8043 0x29c16389a1052d)) (q (w 0x262a010c0450042 0x34541684173800a 0x262e18082cd0e63 0x287e62d849915b5) (w 0x2b6e4728ac911c1 0x17740b184e918a1 0x58e3a7890f1252 0x2bb6434821711bd))) (q (q (w 0xb34168817303d9 0x38640b18ada82e7 0xef446e41638a32 0x242451d812d1c32) (w 0x58c7098e150932 0xbdc50f83431256 0x844c5817305aa 0x86022819501fe)) (q (w 0xfec1ff84930d69 0x36b45c588e282e7 0x23ac47388d511ba 0xa8c0138694877b) (w 0xa8e23c847d102e 0x1df43b285651231 0x1d43ba87770ef2 0x331c57a89310e0a)))) (q (q (q (w 0x6547118b1b077a 0xbf402281d31852 0x2e0c6ae43bd8042 0xbf40e98c2903fe) (w 0x126417e8e230902 0x860228021077a 0x238a1dec32f18e1 0xeb45ea491995b6)) (q (w 0xa0c415855506ea 0x247a495c301162a 0x1dec498877714b6 0x287c1a181629317) (w 0x25ec1de82d505ee 0x1140ca892b12a2 0xf1403641638042 0x27ac04384cf07c2))) (q (q (w 0x24b456583f909a6 0x30441988329036a 0x20ac58d8a370416 0xbf40e881d31c4a) (w 0x1b400e8086943f 0x205c1e283bf039a 0xcc44f584cd099e 0x49c03a898b04c2)) (q (w 0xfe40e880c515d2 0x1ccc56584d3125a 0x199c4f5498b924a 0xa244dd83310652) (w 0x262c16882cd03d2 0xbf450f8acb09a6 0x654022802102c6 0x1e4311416381fe)))))) (q (q (q (q (q (w 0x161c1fd86f6943f 0x1574120823d0a7a 0x1e446e85230aca 0x249438988e31196) (w 0x1d3c37c8af50e0a 0x28ee70a890311ce 0x8402280ff1256 0x58c24c84970926)) (q (w 0x273c46f4adb9106 0x1c8c2fb88e911ae 0x30c44928af50e7e 0xcc4194844d04d6) (w 0x2c6c2d285cb1822 0xbf40e984810bce 0x125c24c8adb1476 0x11401081630926))) (q (q (w 0x19f2010c88301fe 0xa5a022c7c9000e 0x34cc68441638682 0x224a16dc52b05b6) (w 0x28ee42b82db15fa 0x32042dd8a9d16cd 0x167256dc429098a 0x2d6e2dd89b316b6)) (q (w 0x2d9e3dd8abd1151 0x363422288f30ce5 0xfec1ff893f0a82 0x24b44a787330df2) (w 0x2d9c56589250e9e 0x2b6c5ad83471c1a 0x17bc2958a3b01e6 0x228251dc0c50b16)))) (q (q (q (w 0x24fc357464f8c9e 0x2e2e0058c5b1b82 0x2e2c1a189291c19 0x169432780f3098a) (w 0x14ac2d1859f102e 0xbdc18082fd058a 0x3fc0628a3b05aa 0x193e0108883032a)) (q (w 0x11e423f83a1095d 0x10a45cc85bb0743 0xb6e29582db1902 0x215c44d8b171125) (w 0x28ee2dd8b189127 0x244c1b983c714f9 0xc1c5803f095e 0x18c02a8a74807f))) (q (q (w 0x6d2257cb87010e 0x7e41b284af068e 0xfc4dd81ed03fa 0xb6c4498b991476) (w 0xb44135828d0a56 0x8444180ff059a 0x150449e42db8c9e 0x226444e88a11127)) (q (w 0xb4c01f867c9227 0xfc1a287c8807f 0x244c5cc83a10852 0xbdc18082fd0a56) (w 0x3fc32782db05aa 0x242a01fc0211106 0xb6e51f813f1312 0x384c6d680f315b6))))) (q (q (q (q (w 0x31424089b31842 0x131416d464f8a56 0xb146108e131b5a 0x314295864f0602) (w 0x1d4257877a85b7 0x259c36f81ed03f2 0x11f45cc83850716 0xb341688c21051a)) (q (w 0x12be29584811366 0x12bc18082fd1bcd 0x3fc01f849905b6 0x58a01fc021032a) (w 0x1414b42db815e 0x30a40ff81ed162a 0x12be5c185e70b8a 0x1ecc0f284e30ded))) (q (q (w 0x15ec02e85390a6e 0x100c1fd8bf90ed6 0x148c1ff87050df2 0x2bd43a7892d1596) (w 0x226444e88571136 0xa5a327c897113e 0x1b7e58a8ceb0b8a 0x2f3a3b5c2b10385)) (q (w 0xfe466183f70782 0x18c43b5892d1596 0x74c6148b19068e 0x3c423984710dbe) (w 0x198236fc4af01e6 0x219445787c1188a 0x287c35a476b91b6 0x7041b6852d087a)))) (q (q (q (w 0xffc3b585950b2e 0x2b2c03b8723129e 0x263c1a38af5125a 0xf2414b808f0156) (w 0x2c645e785a50b8a 0x1b7c16682d104d6 0xa5e0ca84af0c9e 0xb2c26783c50385)) (q (w 0x3c45748163024e 0x2d022e2c0c501e6 0x58e1668163102e 0x32143d645c58b8a) (w 0x23cc22286b51602 0xffc2a0893f11ea 0x38344a78b671b1a 0x1ccc574834700f2))) (q (q (w 0xf443a786f9124a 0x216236fc92d1596 0x744550476b9482 0xe840f6838506ee) (w 0xb6c542847908fe 0x1b7c06282cd05a2 0x193c56584d30b8a 0xa5e0ca80ff052e)) (q (w 0x31457480791601 0x1cb4607840d08f2 0x15841e786ad0d6a 0x148c382872317f2) (w 0x232c6d688dd15ea 0x240c473888f102a 0x12bc16dcc211c26 0x120424984970932))))))) (q (q (q (q (q (q (w 0x17bc0ca80ff052e 0x11d42388a00852f 0x49c015898f099a 0x19240628ae90206) (w 0xd14022402b92a2 0x2d9a015c02b008b 0x2b2c706894f1126 0x11244fc195068e)) (q (w 0x134c015889f018a 0x193c4968acb07f2 0x154c17b82d5032a 0xae14b830105fa) (w 0x124c24b849905b5 0xa5c180802b0902 0x220c0ca80ff007e 0x8419980210bde))) (q (q (w 0xae7108c2a8043 0x38ca01fce231855 0x1d6a022c2f705fa 0xa5e70881a70056) (w 0x1f8465285f30eb5 0x13a452c851885b7 0xac58a87a504d6 0x1f9c2b282db1c46)) (q (w 0x843f083010f9e 0x1d6a015c0210fbe 0x2e0c29f8ca5128a 0xa5c01584810fc2) (w 0x30b216dc02101fe 0x388c58a8555183e 0x2e0c2f387d505b6 0xa5c01584810916)))) (q (q (q (w 0xae01080ff0602 0x2d8467b82490395 0x17c41ff871305e2 0x2b2c492893d0b66) (w 0x1f742a0893f198e 0x1f9c3ed87c70fa6 0xb6e3f087e50932 0x288a01fc045007d)) (q (w 0x1d6a022cb15050a 0xb6c70881a7007e 0xae01080ff0056 0x14ac5ad83e91c79) (w 0x28ec1d682d10aaa 0xfe1808cbb1366 0x85c5fc857f0e81 0x2bd438287df13b2))) (q (q (w 0x12bc240892d0c02 0xa5c3f087dd007e 0x843e780ff0602 0xd1c708403f8056) (w 0x1f6c3e98e42834f 0x1f842c584990bde 0xfc3f287dd0056 0xac07f81a70042)) (q (w 0xbf41a28a2285b7 0x9243a0455385ee 0xbc435681cb041e 0xffc49e85a90b56) (w 0xf443f08541127e 0x1f1c3e98cc71596 0x1f8c30084990fb6 0x1f943ee87cf05b6))))) (q (q (q (q (w 0x3fc0d38021007e 0x8401585530056 0x38ba010c0211952 0x70c608402b867e) (w 0x784501403f801a 0x91410b8db6834f 0xd946148a031966 0x70e0d7833f0686)) (q (w 0x301216dc33f1961 0x1a444f942f195f6 0xd452a45538caa 0x17ce0108e088b57) (w 0x1a52327c5411459 0x11e41688027015e 0x220e0778c6108fa 0x2e8244fc38b03d9))) (q (q (w 0x11e4168842303fa 0x314c1b2491381de 0xdc42b880fa928b 0x16cc17986890cbe) (w 0x1ccc48f893d0b62 0x249438985410ade 0x10c4aa8df885e7 0x1e0c3cb8e0f0efe)) (q (w 0x388c16d49678f1e 0x1b4c1a842db9c6a 0x1b4e1b28aa504c2 0x26ee58a8c491851) (w 0x280650e8b15054a 0xb6e01082db0be5 0x1dfc4b3812d0aa5 0x1e2c3d1879b05b6)))) (q (q (q (w 0xd0c0d342db8042 0xa140d3c26b0056 0x7843ba4553962a 0x9ac03a85f38eca) (w 0xd940fc82cb12cf 0x2c522a9c553035e 0xcfc1b28261034e 0xa143e441a7835e)) (q (w 0x69c2a94a1f962a 0x259c58a41a785b6 0x287a2a9c1a7143a 0x28740d983650466) (w 0x69e16d81a70aa6 0x238446c8c77139d 0x233c2d389588aa7 0x256646888d711a6))) (q (q (w 0x6bc0e181d31289 0x28020e1c1a705b6 0x29ca0d3c1c3034e 0x1f843ad871f0806) (w 0x30ac12282610e82 0x1f7c0d7821706ca 0x1f3c3f380210f02 0x81402241c3834e)) (q (w 0xd942d282330bca 0x1b8439f8b8f0bee 0x1163d284e9124a 0x2e3c32786d30eb5) (w 0x1f9449286e10e26 0x1e040e187e1008a 0x69c3ee87e70042 0x12a450e8554808b)))))) (q (q (q (q (q (w 0x1f942d28b4f0bca 0x1e9427486030bee 0x1f8c492873f0386 0x69c3c087e7008a) (w 0xd0c65840458042 0x11417f82fd05ee 0x5ac3c941a78042 0x1e7c5658bbb1842)) (q (w 0x10c096826b0c06 0x69c707877f09d2 0x1e043c587a30f42 0xbf43cb87830f1e) (w 0x8402282ff0602 0x2c1a022c3470087 0x85c0b5cae912aa 0x4b46c4879a834f))) (q (q (w 0x1e2c3c080450efe 0x380c5e941c38042 0xbfc4d98c031476 0x4b46d6816a85b7) (w 0xb6c43387c3031e 0x10c0e182ff008a 0x2b2c2698b6c82d7 0x12242e786d38dbe)) (q (w 0x4b43d88e428dbf 0x363419089e313de 0x249430087330c5a 0x314166826b0e3f) (w 0x1142f784890dbe 0x10c2c581c305fe 0x34440d346df82d6 0xbfc02286df1136)))) (q (q (q (w 0x94c37441a78386 0x215c2448e428dbf 0x217442a886310be 0x10c2c585ef034e) (w 0x227c23e41a782d6 0x1ba607782d11226 0x1c7e2c585ef0e3d 0x21544318e4310bd)) (q (w 0x1ba4240871f10ba 0x17bc0d38c6104d6 0x162c0e182ff008a 0x36fa0b5c16b0086) (w 0x2a941a081a784c2 0x61c0c78de506ca 0x114021816b0e3f 0x32a0b5c1c305fe))) (q (q (w 0x242c3da40cb8366 0x30f445547b195be 0xd040fc87c8913f 0xc92489c365154a) (w 0x85c0c180c514d2 0x106442c49458f62 0x217442a87ad10ca 0x18ac44f89450fe2)) (q (w 0x227e300862d12a2 0x1f0c4c78bd1095d 0x18ac5748df9024e 0x38b24a2c2ff12a2) (w 0x244c0d98de3042e 0x31416682d104d6 0x227c300862d128a 0x268c606491385fe))))) (q (q (q (q (w 0x129c25284a917a2 0x227c4898867095e 0x70c0b5804505fe 0x32c37249138086) (w 0x134c06281628197 0x173c2448acb0da6 0x17142408af082c7 0x227c0b180cb1106)) (q (w 0x70c17f80450086 0x295a065c16b1226 0x1c7c0654163842e 0x70c17f80450086) (w 0x122437487d48197 0x390c3f282ff0902 0x162c16d87e50fc2 0x70c02280430bde))) (q (q (w 0x32c3ee87db0fa6 0x136c60687d682d7 0x12945e88acb09a6 0xbfc2578481094e) (w 0xd141a08c8a85b7 0x1f92257c1b306ca 0x249416d87130c9e 0xeac0b587dd0fc2)) (q (w 0x32c3d284af0eb6 0x10c02281c305fe 0x1e6a022c3310087 0xcc43bf84e914ce) (w 0x1e8c3ce89250e7e 0x22b2065c0430042 0x231c47087bf0832 0x2bda0b5c88b101a)))) (q (q (q (w 0x2e0c04e41c38aca 0xb340ff8365021e 0xa2c5e08c0118da 0xb6e02180cb05fe) (w 0x100c39f85f70ef9 0x13340b58b49124a 0x16945298d5b1862 0x6cc08780ef0bce)) (q (w 0xd9460882d10652 0x24ac0e98e251636 0x10c17f833113ca 0xcb41978c5a895f) (w 0x12bc03a877b187e 0x32e065804305b6 0x36fa16dc3311c1d 0x2f4c196832f1c4a))) (q (q (w 0xcc43e144af8662 0x61c0c782db095e 0x32c2065c0430196 0xa2c196832f013a) (w 0xb6c301879e85b7 0x10c022877f09d2 0x32c01087a30b9e 0xa2c04e8c00808b)) (q (w 0x11417f80cb0b9e 0xbfc1de409d8086 0x306216dc043008a 0x10c077898b0912) (w 0xb6c02280cb0b9e 0x310c3bc43bd813a 0x154c32785410eea 0xb4413581d912b2)))))))) (q (q (q (q (q (q (q (w 0x11417f83bd059a 0x1c8c492873f0e26 0x2743a786f915ea 0x6cc577409d8196) (w 0xbfc16d809d0197 0xcc41d5409d808a 0x69a16dc043013a 0xcc41b2832d065e)) (q (w 0x61c16d818f034f 0x10c02282ff013a 0x349a022c0430666 0xcc41d587a509d2) (w 0x1143ad80430fce 0xb6e17f8c8c813b 0x1e0416d83330139 0x860108043008a))) (q (q (w 0x2272021c3c51ae9 0x1efa022c79d0916 0x226a04ec7590806 0x122c3d942db984a) (w 0x1b7c47243bd8efe 0x12be4728c510efa 0x33b22e2c5a7127d 0xad46b046d38376)) (q (w 0x1c7e1308e1e8dd3 0x37e202ec05d088d 0x14241dc48838a0a 0x227e17d8c548773) (w 0x15ba489c6131299 0x182c5b0456f8c0a 0x25162808d069257 0xb22327c60b0c9d)))) (q (q (q (w 0x70452542c98156 0x76e0df81da929b 0x2aea285c50b1339 0x14c438749558a02) (w 0x69e0d981a68e1f 0x28d2282c5051305 0x6fc54c49598c26 0x260e3038b0492cf)) (q (w 0x35624c5c5011579 0x140436645038a06 0x20ae180882a8d9b 0x2652339cd8d0ce5) (w 0x184c5dc49958a02 0x10662808418933b 0x25324f1c6071a99 0x183c5ae494d8a66))) (q (q (w 0x1c6630287189403 0x262a280c5011305 0x43c0894983831e 0x262e30389948227) (w 0x1062284c5091bad 0x154c4684419831e 0x15943ba455391c6 0x10c26749958b0a)) (q (w 0x28b61168220943b 0x29e251ac2611839 0x159445c4a2f945e 0x1dc20b8b789483) (w 0x152c234846b00f2 0x1e5449f85d7019e 0x200445f8885182e 0x1d3c4cd89250e66))))) (q (q (q (q (w 0x8445f85a71bfa 0x29560d88a429497 0x230445e8a4b1175 0x292e01088950fb2) (w 0x216c2068a9d19e5 0x277c096846916da 0x1edc4a88ae90d9e 0x30843ca80cf14aa)) (q (w 0x292c3ec8895030e 0x843ec8dfd0042 0x295601087d89497 0x295e096833310b5) (w 0x6c43ca87b71586 0x18ac03a876f0366 0x61c010889512a2 0x29a60968d8294b3))) (q (q (w 0x292e52a8a591495 0x157252ac0211485 0x148c29f8585047a 0x22ec45b882b0aca) (w 0x33c56f885b065a 0x6cc0d887950f6e 0x279c384862b14aa 0x22e43ec875112a2)) (q (w 0x230444a8a4b030e 0x1f6252cc021117a 0x1eda52ac02114aa 0x1e540678ae914ae) (w 0x29540d981b10fb2 0x8444a818714b2 0x26ac0878e4094af 0xa2c5e082cd065e)))) (q (q (q (w 0x33c56f49ab8602 0x6c43ec87950f6e 0x25443158a550366 0x22540c389ab10b6) (w 0x26ae0108a4b14ae 0x1d02525ca870b09 0x1f3c3ef8217194a 0x137c3d64a558c02)) (q (w 0x2b246284a5790b2 0xd0c62d4a59927a 0x1cfc52085f494eb 0x230445d85a7124a) (w 0x2a1e01088bf117a 0x2a66197832d0d61 0x2b7a550c33f1989 0x2c01f4aa58312))) (q (q (w 0xcb471287c9000e 0x814415403f8466 0x34627482b83a6 0x363c1a88c29000e) (w 0x20ac01f823304ca 0x2a1c4d5830106ca 0x846298cc486a3 0xd04199834506ca)) (q (w 0x3312415c9ab06a2 0x20ac17e8abb868a 0xd461a883410042 0x78442d482b996e) (w 0x78446c4abd9172 0x1d452a4adb90c6 0x7e4592826b0be6 0xd8463689ab146a)))))) (q (q (q (q (q (w 0x8cc1b08a1f06a2 0x25a442f436186a2 0x218c434886705aa 0xbfc42b8c1310c2) (w 0x26ac1b0836502de 0xb5449e45f386a2 0x72c1e686ac943f 0x16cc2d8894d14ce)) (q (w 0x2bd4494873f0e0a 0x287c2a0854b124a 0x304c11185f3049a 0x1fc44318a0310c2) (w 0x219c434885d10aa 0xbf416a8a8110ae 0xd841b2816f05fe 0x25a22f9c3511356))) (q (q (w 0x22dc45f88b9182a 0x1f1439b87e6929b 0x1cde4518aed0f46 0x1cdc16a80211299) (w 0x17cc17e882b0686 0xd9417f835102de 0xc8a39bc9ab06c2 0xd0c39b8df513de)) (q (w 0x2bd434882fd1056 0xd841b2816f0be6 0x19c239bc3511356 0x33bc4b180990a5a) (w 0x15940f082170646 0x1ab427585f89057 0x24f40e5854b0a9a 0x2a4424785b30b62)))) (q (q (q (w 0x22244628e310f36 0x1ccc415889b1012 0x1c1434889250e7e 0xd0c17844eb95ea) (w 0xbc60b782fd18b6 0x784191829d15b9 0x237c57687a31522 0xbc427588cd1146)) (q (w 0x162c15a824d0492 0xbfc17e82d51502 0x2bd434889250e66 0xd444d5836502de) (w 0x24f40fa867085e3 0x88c24785b30132 0x37043ce8a910646 0x22744638df515b6))) (q (q (w 0x1cdc17888e311ca 0x249457a87330d22 0x2a042c582b50be6 0x5bc17f82fd05aa) (w 0xd444d5836106ca 0x2c941358abc82df 0xbf4199836503f2 0x2aec01089ab02de)) (q (w 0x5be0b783410042 0x216a178c289038d 0x9f21a8c8570912 0x296462b427d8002) (w 0x169c3d14361927a 0x1dbc0c587d889d7 0xd8448c418b8756 0x230424488a286c3))))) (q (q (q (q (w 0x5be0b7804e8757 0x22ea2f9ce4311ad 0x6c37b473791de 0x2a1c027401b8a72) (w 0x22260c487b690af 0xa2c295832d0c69 0x1aec1c0491990ae 0x16946408a568d77)) (q (w 0x1b9a4a6c5f50bf2 0xd94415894d0362 0x24ac4b282450492 0x22e2373c58b0aca) (w 0x8446086e70042 0x1804316852b056a 0x1c14492873f0e26 0x100c6bb46e795ea))) (q (q (w 0x5bc373804e9057 0x1d02373c8571232 0x1d06122804f042e 0x320445484d9116d) (w 0x1cfc53385f50b4a 0x235c4678565124a 0x215c295816f0dce 0x17d464488a88dcf)) (q (w 0x20c24a6c5f909be 0x1b9e37388bb0042 0x143c4b1c3431989 0x16946408a6713d6) (w 0x1c6c399873f0bb2 0x14ac0b789251126 0xbf417b82d510ae 0x22e24b4c5410dce)))) (q (q (q (w 0x25a43cd88930932 0x25a637382ff05aa 0x230241bcd1d106d 0x25a444989ab9c2a) (w 0xbfe37382ff05aa 0x25343dd83431999 0x233c2b289250e7e 0x14ac0b782ff11ae)) (q (w 0x1b9c17e82f710ae 0x9ac26288ac85ff 0x236441881e117ea 0x1efa418c6010c5a) (w 0x218c6e088310686 0x1b9c17b82fd05fe 0x215c48c852b02de 0x17d46448c7885ff))) (q (q (w 0x134c6a046e78bf2 0x100c4588b490852 0x6c445f877b128a 0x249437088e3030e) (w 0x20c43a083649063 0x29d23a0c8670c02 0x1b9c3a082f705fa 0x15940b789250e7e)) (q (w 0xbfc47588e311ba 0x5be48c852b10ae 0x132217bcb77165d 0x12045c042ff8852) (w 0x236c6f587e28dcf 0x1f723a0c7c110ca 0x20c63f087e5127e 0x2caa42bc33302dd))))))) (q (q (q (q (q (q (w 0x85c6fd491984d6 0x216c45c87d90f6e 0x215c1a3804f0042 0x122445d416f82de) (w 0x219a42bc8e3113a 0x1504393435186a2 0x385448487330f3e 0xd8449284991206)) (q (w 0x168422983a08e4f 0x10b43a9828d01e2 0x19fc17786a0929b 0x25a635787f70d66) (w 0x287e70281a90fa1 0x22c043805f036d 0x7f60fe81ec94ab 0x21e443f85c510f5))) (q (q (w 0x17143cf4a5790ea 0xbbc3ce87a30f32 0x5bc1b08a5994ae 0x32bc31a4a759842) (w 0x2a7a540c28b0a56 0x1d9a33cc28b0cf2 0x2d446638a878806 0x12be02784af0cee)) (q (w 0x2aee39d8d2f10dd 0x363455d88910be5 0x133a2f9c9250e66 0x17cc448c3c515e2) (w 0x13c610816f0b16 0x1f841778d0e9577 0x2aec43c88e50f3a 0xfda55dca7502de)))) (q (q (q (w 0x6dc66383f91792 0x308425785f30296 0x15c029804f0b16 0x13842d98812895f) (w 0x24f41238cc707a2 0xbbc5a88b0d1252 0x222c47288d10f3a 0x2af60278879101a)) (q (w 0x29d455e84af1575 0x309a257c16f1842 0x12bc4b4828d085e 0x162c0278abd0be6) (w 0x12be6108a7502de 0x12ba53ac3f915c5 0x1c9a257c16f143e 0x3c433e4a5994b2))) (q (q (w 0x15945974abb8512 0x126470a89090f36 0x1c9c52c873f0ba6 0x25a2393c16f124a) (w 0x253426684c900ae 0x2b2c2f984d30852 0x1c9c2c5816f157a 0x5bc50f804f095e)) (q (w 0x2d445818256895f 0x15bc4ce86b50a22 0x24944f3869d0e7e 0x1e0c3c7878d19be) (w 0x385448489050f2e 0x12bc24c8491092a 0x19ac5f144af82de 0x36cc02745f393ca))))) (q (q (q (q (w 0x17ce07385f28cd7 0x1f743f185c50fcd 0x295c33585c58336 0x524333466b82de) (w 0x2b2c3df88ad09a6 0x1f82393caff0e76 0x239439389058336 0x12bc2f9866b0d66)) (q (w 0x35ba335c16f14ae 0x19f2393cacb19ee 0x25360778479177e 0x21fc43d886d0b4e) (w 0x12242408db312d3 0x296657a8723009e 0x162462b860318a1 0x12044b44abd84a2))) (q (q (w 0x145455e49698912 0x1c4c0278a590a22 0x2bd43918969124a 0x253442b496982de) (w 0x1c8c4b48c7711c2 0x19ac24084af15ea 0x5442958d1a8cd7 0x19ae540866a929b)) (q (w 0x1c9a2e2c5c51b65 0x31dc2eb8547120a 0x203444588e511a2 0xd846c682eb0b8a) (w 0x2494399804f14ae 0x3bc151436182de 0xd842408489088e 0xa8e33584af02de)))) (q (q (q (w 0xd8626c897513c5 0x25942e2c56510ed 0x21fc66f82f313ce 0x21ac43987f510ea) (w 0x5bc07f8db305e7 0xffc4164727856a 0x23d449f892b0b12 0x2494389854111e6)) (q (w 0xbb43f3874f0df2 0x1c9c0cd87dd1126 0x5bc07f82f304a2 0xbce257804f056a) (w 0x1522393c14b0e99 0xd6c12582471bea 0x1a74463858b16a2 0x218c300862d124a))) (q (q (w 0x239415a804f120a 0x19ac0b782f310f2 0x50430b42f38546 0x273425d89b103ca) (w 0x279c49b86d90ade 0x337c02084d912a2 0x214c3fb886f0a82 0x21cc3fa887510fe)) (q (w 0x34c43ee414190d6 0x79612885150336 0x124402781411b66 0xdec2068753092a) (w 0x3bc23c842908fa 0xbcc2408489088e 0x5bc257866b0546 0xf3c0ee8dc28283)))))) (q (q (q (q (q (w 0x17e429d86ef0452 0x1be42e885d30b66 0x1d3c280869d0e7e 0x12440278acf124a) (w 0x22b426c88d1092a 0xdec0a0887911ca 0x11e423e840d0852 0x1204244844701de)) (q (w 0x5bc25782a305e6 0x346c2fd84ce8283 0xcac29580590e3a 0xbce19d8d9a8547) (w 0x1ca2257c4db0d99 0x12bc43785d1878a 0xa8a257c86d10f6 0x10241fb42a38516))) (q (q (w 0x134426784751346 0x1e46c945d3878a 0x2ba42d484d707fe 0x19ae49f8acb198e) (w 0x21cc43585d310de 0x150436f87670fea 0x1043e880c5009e 0x21cc43585ef1c86)) (q (w 0x1ebc4c1886e8d9b 0x1b3438ec14902a2 0x1e3424c87f701ee 0x2e8a366c7d1018a) (w 0x1b340048289014a 0x7f452a46cd90ea 0x331c54183f915e6 0x150436f87671126)))) (q (q (q (w 0x13c3c6849910ea 0x21ba366c6cd0fee 0x544479c7af0832 0x53c5d148f58292) (w 0x21b43e88d6d10de 0x1b3400482891576 0x373a366ca1f0f1a 0x1c7415184af895e)) (q (w 0x31407780e70fee 0xf341ff86b48e3b 0x2b2c66387050b52 0x21dc2918af5127e) (w 0x12bc06b80dd0c46 0x1fd4439886b10da 0x12be020887b10ea 0x21ac20cc4191b9d))) (q (q (w 0x4824b2c7f510e6 0x263c267891502f2 0xc0c01a8969878a 0x12bc4b2886f05e6) (w 0x1b7c3b3871d0fee 0x17cc43d88750a82 0x13c3e8871d0cf2 0x21cc43588f4895f)) (q (w 0x51447948f58fea 0x12bc47a87f7029e 0x21ac38e867910f6 0x13c3e887f510e6) (w 0x1c766b2804e895f 0x21cc435841910dd 0x2e8220cc87b0fea 0xc0c01a8be9035a))))) (q (q (q (q (w 0x1c7420c842105e6 0x3bc23c87f70cf2 0x1204244886d0be6 0x106602787d1095e) (w 0x3772257cdd10fa1 0x1f440c787af028a 0x1b3425784188be7 0x1d5a20cc14102de)) (q (w 0x150435086df05de 0xa8e00482a2895f 0x1e7a257c4af1275 0x1e3c3c187970cd6) (w 0x3394027466b8f26 0x126470446cd8832 0xe144c783788e3b 0x25da47ac42111e7))) (q (q (w 0xcf43d2496581de 0x1b340cd81a30282 0x32643f044198832 0x5bc43c879d05de) (w 0x174425a46cd8832 0x3bc42b82a30fc2 0x240b78879018a 0x25d619e816a896b)) (q (w 0x25a22e8c0090ba1 0x174416881fd0012 0x25d417983030cf2 0x1b3425a86790fc2) (w 0x7f620c8141009e 0x2e8a179c66906b9 0x7f435984b58512 0x215a0fec4190282)))) (q (q (q (w 0x3144c1890901de 0x1efc456816b0cf2 0x13c0a481510fc2 0x51433c8d7a82d7) (w 0x5ac35980a5029e 0x241420c804f03fa 0x5ae0b7841910f2 0x390a0fec89110dd)) (q (w 0x1a8417787970f1e 0x2bf42e9886e8833 0x150424c86df0ece 0x21d4429878d0fa2) (w 0x19ac3c045d1818a 0x1a8420c82ef0b16 0x1f7457e88a88833 0x2bf43c0466990be))) (q (q (w 0x106424c8e13147e 0x174c25744198cd2 0x1e042e9871c895f 0x174420c84af0932) (w 0x5042f7816f01ee 0x104004816b009e 0x2bf40fe4419818a 0x7f624488530fa2)) (q (w 0x133c20684d31645 0x33940fe44af89a2 0x31420c80ef088e 0x7f60b5804f02de) (w 0x188c20cc3ff1b89 0x1264063851d0a32 0x17461a58cf0818f 0x136c3d781ad00be))))))))) (q (q (q (q (q (q (q (q (w 0x174e28e851907f2 0x273404a8241160d 0x124424a86f71baa 0x31c3c685d30912) (w 0x1b8437c876700f2 0x24943a780751b2e 0x1f44437813f15fa 0x21cc3fa887510a6)) (q (w 0x174e020804f10d6 0x174a334c58b0d29 0x5ac027816f19ca 0x23d423e45d38282) (w 0x1204244844708f2 0x5bc0fe85d31122 0x369c1bc41fd8282 0x1744204840714ba))) (q (q (w 0x63c3d785d180be 0x193c3b38a1f0fa2 0x13c43a89250e26 0x17443d245d3830e) (w 0x68c0cd8a1f13ba 0x5bc0fe81870ba6 0x106428e41fd8282 0x190c072848908c6)) (q (w 0x1dc06386230002 0x24946cb86e100f2 0x21da063c13f15fa 0x133c0b1c3b502c6) (w 0x21ac28c8e4309a6 0x1c1449286e110e6 0x3bc4dc441995ea 0x122424c84470f1a)))) (q (q (q (w 0x31c43784190902 0x13c2f782b50fa2 0x214c3fa887310d6 0x10660b787f7011e) (w 0x174601a834b1c0d 0xbe4181834b0019 0x1ebc05c85d10236 0x27743e880e7031e)) (q (w 0x1fdc20c8187143e 0x5ac0a0816f10ea 0x6b408d441983fa 0x36cc20c45d18172) (w 0xd2400645d3809e 0x39c2e880350696 0x1a6c50f89dd0f4a 0x14542a0893d05aa))) (q (q (w 0x68c0cd87dd1a62 0x7f420c82510ba6 0x7f6027814102de 0xfe41fb8bfb10ed) (w 0x21cc4358cc71c86 0x10663a786f90a82 0x143c2c185570ae9 0x12442a084bf0976)) (q (w 0x10a434a4515892a 0x103429b851510de 0x3bc23e847906f6 0x122424c84470f1a) (w 0x1b6437c84190902 0x24944a8874f0e26 0x1504439886b0bde 0x49c02b800910ea))))) (q (q (q (q (w 0x21ac06387d08833 0x31e04787f510e6 0x31c43781631729 0x17bc5658e4309a6) (w 0x2bd4382887310d6 0x122423c8446818f 0x2b406381638902 0xad420c87f7014a)) (q (w 0x31e43a8853009e 0x106669883f91b39 0x106412682490d0d 0xad449e893f0542) (w 0x3fc2a087f510e6 0x2494389864f0ece 0x12ea28ac875009e 0x1224288844716d6))) (q (q (w 0x254436c85150902 0x1ebc0a5886f030e 0x14c50f87d1031e 0xb2228ac0c7024e) (w 0x287c0ab85d1006a 0x37643e842c9814a 0x1d9a335c1470ba7 0x1c4c16a864f0592)) (q (w 0x58c3358925127a 0x14543fb80a5015a 0x13c43a8541018e 0x5bc0fe8db3018f) (w 0xb260b58141009e 0x9444ee84190fb9 0xb240cd8187009e 0x5bc0a0816b018e)))) (q (q (q (w 0x13a20cc1fd00a6 0x10fc1b441e583ca 0x1f5a28ac4bd0976 0x145434d87a5028e) (w 0x1b643f48215042e 0x254428983fb07fe 0x1f3c3ed88311a62 0x49c0f284190fba)) (q (w 0x66c0d1804f04a2 0x5ac0fe80c70592 0xc8a063c16f0282 0x4fc300862d1bea) (w 0x13c45681e590c6 0x1efc6c38dbc83fb 0x133c27b89ef0593 0x13c3f081fd078a))) (q (q (w 0x504431816f10f2 0x1f820fec0c702d6 0x13c0f2c8ad03ca 0x10640a582c88833) (w 0x49c4318879009e 0x5ac063816f03fa 0x23646fa8d3a83fb 0x13341da842f11c2)) (q (w 0xb2656584d3099e 0x215c4b2842b02c5 0x79416484891212 0x3920f2c6b302de) (w 0x14dc177858d08ce 0xe4449e85d7172e 0x190c202836f0a8e 0x185c000872d0d86)))))) (q (q (q (q (q (w 0x1d403c807703be 0x1be41e887e115d2 0x331c56587330d9e 0x203449289510e9e) (w 0x58c093808f1116 0x1acc0f280a5015a 0x5042f782b503fa 0x5ac0b78879009e)) (q (w 0x21e448280c711a2 0x1682027c16f018e 0x376c43740c78846 0x68c0cd87a481cb) (w 0x66c34d41418ba6 0x5ae27b84cc82c7 0x79643a819b0fb9 0x58a0fec1630fed))) (q (q (w 0x58e0a085f3028a 0xb260e580131b75 0x5bc43e8db311c5 0x10721b7c04f106a) (w 0xa345f94419812e 0x16360cd87e48a2b 0x5bc027887d06de 0x6fc0e08598809f)) (q (w 0x174e20a8d2a86df 0x21d443d893910ed 0x190e39d88688be7 0x1eba335c8170d29) (w 0x19c2343c87f09d2 0x2ac6254695844a 0x5040a481628d87 0x105e20b8dd282c7)))) (q (q (q (w 0x3252366c0f119b5 0x2a5c1bc46df98c6 0x189c21a8a848e3b 0x1704063478f800a) (w 0x12d60a784b4818f 0x170600481510e51 0x1612394c2ef12b1 0xf142e0479784a2)) (q (w 0x1ba637489168b83 0x18a240bc5691269 0xf1c1fb483198fa 0x224611a806c906b) (w 0x186247ac0850116 0x27cc41c46198aca 0x299c45149179092 0x30249ac89b113a))) (q (q (w 0xab406140a38146 0x2492060c11d0246 0x29ac41d4925805e 0x25a60178d7292b3) (w 0x25d6017813f0975 0x1f624a8c02f12a1 0x64671387950322 0x25de45c819b10ed)) (q (w 0x26e63eb819b10dd 0x2d424bbc9770fbd 0x6243e849f3805e 0x1dfa52bc7af0f1a) (w 0xbc565477f8326 0xbc6c28bba94b3 0x339c06688fe94d7 0x269c5db48ff805e))))) (q (q (q (q (w 0xbc57a8acb1932 0x26e64dc88a49503 0x1d5209ac13514d5 0x1a444c54755814e) (w 0xc443178a369317 0x30fc19f881a8c5f 0x2a0e0178b4894d7 0x1dfa535c34314d5)) (q (w 0x290445d477f831a 0x2a5e0178d2e9483 0x20ea55ec38912ad 0x2b2e017895912a6) (w 0x21c43db818d0fb1 0x29c2d14adb8282 0x61256ec4790342 0x4724ccc02f1332))) (q (q (w 0x187a571c0b901d2 0x9441ac4af185d6 0x184430a887895f7 0x1f9430587e0960b) (w 0x28de1308a36961b 0x1e923a4c02f0e91 0x295c3bf8781033a 0x213c0978b5e833b)) (q (w 0xbc3d087c30fca 0x295e4c28ce28eff 0x2c5e3b981e30ec5 0x2b42591c19b0f9d) (w 0x2c8c42d4b2592be 0x29044604b2390a6 0x295e52b8a66965f 0x212a5a0c3390015)))) (q (q (q (w 0x23025a4c8d103c6 0x1f3a5a7cdf11abe 0x1d3a5a8c78b032a 0xbc500474f805e) (w 0x16362c688be9403 0x2d76421819b0f99 0x38e2566c02f1599 0x289c34c4b6198de)) (q (w 0xbc39a4a278642 0x61601781848e6b 0x1472233c02f08cd 0xbc28c451d805e) (w 0x12f601784bc8a33 0x12e225dc02f0975 0xbc28d44b9805e 0x145e01785168a37))) (q (q (w 0x11b2235c02f08d5 0xbc234446d805e 0x12fe01784be88d3 0x2ab24aec02f12b9) (w 0xbc5644aad805e 0x2b7e0178ade9593 0x2c224a9c02f12a5 0xbc4944b09805e)) (q (w 0x180601786009253 0x1d4257ac02f15e9 0xbc5834751805e 0x2ba60178ae8960f) (w 0x24b200cc02f0031 0xbc59a492d805e 0x26de01789b6966b 0x24e238dc02f0e35))))))) (q (q (q (q (q (q (w 0xbc5f04939805e 0x2a9e0178aa696cf 0x2d7a49fc02f127d 0xbc5c74b5f805e) (w 0x2bde0178af696d7 0x2d1a301c02f0c05 0xbc6634b47805e 0x2dde0178cde96db)) (q (w 0x7825c0c02f1a25 0xbc38c41e1805e 0x29ee0178a7a8e33 0x34ea5c1c02f1a51) (w 0xbc38a4b87805e 0x118e01784628e2b 0x1fa25c5c02f1b2d 0xbc6c547e9805e))) (q (q (w 0x2e5e0178d6c971f 0x36ca5d0c02f1b5d 0xbc6914bb7805e 0x2eee0178e429773) (w 0x224a010c02f0041 0xbc0e14893805e 0x1ec601787b08387 0x2a92161c02f0585)) (q (w 0xbc4f84aa5805e 0x24f6017893c93e3 0x5ba57fc02f15fd 0xbc027416f805e) (w 0x27d601789f4809f 0xd822f9c02f0be5 0xbc37d4361805e 0x2efe0178d308df7)))) (q (q (q (w 0x12ba57ec02f15f9 0xbc57044af805e 0x2b8630888e0805f 0x1de43f180751065) (w 0x2f86367846a97ab 0x1ba665f86e90f99 0x214a5f1c5bd0411 0x12ea5f9c8770cc2)) (q (w 0x332a5fac6551386 0x31025fdc1851216 0x17c0bd4c0180ea 0xbec61185e69807) (w 0x146c1eb8586981b 0xf5e1fd86e10e26 0x15524e8c0f313a1 0x2407b4c138e42))) (q (q (w 0x26c3554c158006 0x7c4121409b887a 0xe8c59682d08d57 0x1294183847d0bd6) (w 0x30660cd87e28747 0x12244a8897b0a2d 0x9847154c1d8c1a 0xc3c18486b09847)) (q (w 0x308c0338365184b 0x1ac2611c7c100ce 0x308c1a1833f0b56 0x23dc09245ab8f82) (w 0x16ac3bc4c2382f6 0x6540cc818f0f3e 0x306443d81870fc6 0x2bbe57786b08b57))))) (q (q (q (q (w 0x306608e88f70119 0x1802613cdb50d61 0x16ac45e4c2d9292 0x30f6492873e8b57) (w 0x1cfc4ce4c458bf2 0x182430089250d4e 0x5ec08b808c933b 0x9143a4411780d2)) (q (w 0x312e10b8b069893 0x21ba307c60f005d 0xaac18c4c4f8836 0x314e1448c928633) (w 0x346c1a98175099d 0x5d6145852b0546 0xa8e5ad83e91365 0x12da1f4c4151599))) (q (q (w 0x4bc4b94c558d9e 0x105425f4973827e 0x12fe36b84be98af 0x2c1445d861310e1) (w 0x2c161558cb48daf 0xc8a3afc5bb0ebd 0x2afc4ac4227844e 0x2afe13b82c092b3)) (q (w 0x297e004805914bd 0x12ea5d6c9251759 0x49c5744c5d882a 0x2162632c4cd18c3) (w 0x2c523d8c7b117f6 0x64c47f45df8bbe 0x1624492871291ff 0x319e1be853697f7)))) (q (q (q (w 0x31b624780cf08d1 0x1d445d689e70ba9 0x4d626f81348bab 0x2b0a53dc4df14f5) (w 0x1b3c2364c718326 0x31f6341860098f3 0x254261ecc3d0be9 0x16945b34c898dae)) (q (w 0x32361288bac9917 0x2d7a383c70715e9 0x6243ea4b5f825e 0x6263d9830f0f22) (w 0x1f543d9818f1129 0x324e196805d80ba 0x9841b283310311 0x1741978c930ff6))) (q (q (w 0xb45f8405d830e 0x33d402e8d168313 0xc4075897880bb 0x1fee26c85188063) (w 0x5ea47ec8fd0309 0x2fc4a349798172 0x324e1968dfe97e3 0x2f8a64cc7090ea1)) (q (w 0x181461e4be396ea 0x32be2d28c3d8aca 0x1bd633786830de9 0x26ca649c2611925) (w 0x1745db4cb797a2 0xd92661c82510da 0x4a45744c939926 0x226a663c05d01aa)))))) (q (q (q (q (q (w 0x1c5444088971416 0x331c0ef81cb0492 0x1fe444b82d905c6 0x1ecc03c81e31102) (w 0x324c0d987910362 0x27c40b9851a85c7 0x25ec19988a309d2 0x266415f8c850d02)) (q (w 0x1ecc3c886e905c6 0x330c64981b10366 0x18443ea86e500f2 0x22043fc889701c6) (w 0x209441f81e300ba 0xddc5be4173912a 0x5cc44c42e389de 0x1e46201851a82e7))) (q (q (w 0x1743fcc6131919 0x22060b982d5104a 0x38c440833310d9 0x22661848d1e9103) (w 0x20fc3748c7d057d 0x2204451860505aa 0x5cc071832f1132 0x38e412883f1a6e)) (q (w 0x18140718c8d10d9 0x5cc16a88811146 0xa02071c05d104a 0x13a449a417385b2) (w 0x153a16cc7b31146 0xb9c49447b3856e 0x38e071889c904b 0x10c241fc6d7005d)))) (q (q (q (w 0x130e22584c3015a 0xeea440c4d91505 0x84c50448998796 0x2ba419180490026) (w 0x1ad2451caf50d22 0x2bd2494c483090e 0x1b2c20d49358d22 0x2a0a365c48b0a3a)) (q (w 0x1d22504c60709d2 0x1b5c3a44b7d84ba 0x2f865f0895098fb 0xd6c12a825915e1) (w 0x10044d8425586ba 0x148c46843fd87fa 0x1c8466d8a8e95e3 0x2a3e19d8dc08e43))) (q (q (w 0x6343f04c8d866e 0xc0c6e0418d8f7e 0x3cc3594c9385f2 0x1b5c57a4cc381e2) (w 0x326664c8560998f 0x12dc2358d910fad 0x219c17088529997 0x1b5c5d687d0999b)) (q (w 0x73c0e6826299bf 0x22b409f886299cb 0x33ae702887099cf 0x2c1a588cb110c01) (w 0x9441214ced84ee 0xc0401f836499e7 0x102e1d3840a807f 0x31142fa84450b69))))) (q (q (q (q (w 0x21a2dac9250e7e 0xe61bc8039074e 0xc8267bc2170e29 0x34346a74d078306) (w 0x259c6838ae912a6 0xd5436b86010c5a 0xf6e1ed8b9c9a0f 0x4825cec0cd15f9)) (q (w 0x6b45cf4d098066 0x25960758964973f 0x232687c9230309 0x2864268408d8366) (w 0x11c44184a19899e 0xdd41d68c9e9a23 0xa0c14588270aaa 0x2be657c8468993f))) (q (q (w 0x344e3f086110fb1 0x331c574872317d5 0x6543cc4beb8dae 0xd9268bc7dd116e) (w 0x64c6754c919922 0x287c3ca87d919d7 0x61c0c88c91143f 0x276e4ed88b69923)) (q (w 0x278a68fcd5b08a1 0x179a4c2c35d130a 0x31d663a84330892 0x1f9c3d2848b15fd) (w 0x2d3c57487810faa 0x49c5f78c91018a 0xa241418c75099a 0x3ac0798d1f0516)))) (q (q (q (w 0x1142691c2c505e2 0x2ba409384cd0bf6 0xb8e36b82e30866 0x11463f08bb70fa1) (w 0x3244691833305c6 0xb1406282890516 0xb8e17880f301d6 0x266c52c8bc508d1)) (q (w 0x94453945fb8e9e 0x21c45db88ba978b 0x3ac3ca87d919d6 0x3192675c2f105c6) (w 0xccc68f8c75169e 0xb8c3ec8ceb1922 0x31414182890516 0xbc407980eb058a))) (q (q (w 0x1b2c43642e39882 0x94443d886f0f1a 0x30bc022853f0b12 0x1f42365c6d70a3a) (w 0xd745f5886f12e6 0x814043867719ae 0x26fc2d285550bde 0xf8425685e70bd6)) (q (w 0xfdc1e3837306ee 0x180435386cb07f2 0x25444bd875113ce 0x3ac648801d0dae) (w 0xbc4079802505c6 0x9ac14580c5058a 0x27dc4ed85988d97 0x225445284150e9e)))))))) (q (q (q (q (q (q (w 0x3cc13586cb117a 0xbc436b828b05c6 0x277c1f446cb9882 0x27ac45e8895114a) (w 0x2d3c1988ca90042 0xb8c620828b0666 0xb8e17886cb01e6 0x1b2e3f08a4b0fcd)) (q (w 0x30ca44ac2511881 0x8c4110497387c2 0x2edc6204231810e 0x21ec627886c9497) (w 0x1f8412887d097d7 0x2f3c5e880f6985f 0x22bc4e788aa9867 0x1f044e787bc989f))) (q (q (w 0x22a2632cc4f025e 0x1c8c63287bb025e 0x319636b8cc715d2 0x21c445d8b2f0f2d) (w 0x11445d47978dae 0x165c20a8c4e98eb 0x32462268434989f 0x21fa675c35d10f1)) (q (w 0x179a68fc8e504a2 0x1f62691c41f1922 0x9444c24d2797fe 0x1f643e887e70fae) (w 0x52460149858fc2 0x34a60c38adb13ba 0x17c10582050105 0x2b6c4ee8149191e)))) (q (q (q (w 0x20c4ee4c8f830e 0x16244704d2b830e 0x14ec29b823f0a46 0x34bc2df88a89a5f) (w 0x1c4c37c87971b92 0x16fe1bd89250e9e 0x34be0a8814913d5 0xa0c1458c8f104d)) (q (w 0x323e19382e3058a 0x323e647833d15b5 0x61c6478333007d 0x10c0398a18807f) (w 0x31040108ae913be 0xca41988ca9169e 0xfc00180c5064e 0xccc162828905c6))) (q (q (w 0x323e57487d880e7 0x1f744ec8ca3198d 0x54450e4ca38fc6 0x11cc1c64a1d8006) (w 0x16c1f383f69a63 0x30cc1b983c11a62 0x319465143e78006 0x16943188a1d18cb)) (q (w 0xcf406283e70bce 0xfc13583270652 0xa2416282e300e6 0x34442674ca38516) (w 0x5442e080431676 0x101c52a40438006 0x1e5a688c0031866 0x29541fc85bf0a36))))) (q (q (q (q (w 0x14fc0778d1108ee 0x1c4c644897b104e 0x16fe69186d7124a 0x116c09281ad18c9) (w 0x44c2f389bf0b4a 0xc06285bf01ee 0x1df44ca87768227 0x44c33b86cb00ea)) (q (w 0x82c49287130086 0x9ac64f82050aa2 0x1b5c01f82e30512 0xa0c16288270a7e) (w 0x328c14580731882 0x1e8c1288d38807f 0x1cc2021c79d0f36 0xa0c14587c9060a))) (q (q (w 0x183439a4073807e 0xb8e0f088b88227 0x216a2dfc25f06c9 0x2d1a171c02105c6) (w 0x1b2e06282cd04d6 0x160c68f82510b89 0x118a2e2c6d70b12 0x6143f0473189b2)) (q (w 0x1cd635389491226 0xb42413c1fb1609 0x4b4574499594fa 0x38843ec885b0f6e) (w 0x22e252ac365030e 0x216c45d88ef19ee 0x2bcc58a8a551882 0x3104010816f0602)))) (q (q (q (w 0xb1c01181d9018a 0xd941198c72858f 0x27ac53348ef946a 0xb8e13582e294ab) (w 0x3104163816f1822 0x2c1611987c8858f 0x31961b281f904c9 0xd9451a82a51609)) (q (w 0xb8c1664a358602 0x31040b78301058e 0xc041a088ee858f 0x55c1f38d7485c7) (w 0xc0407b8471103e 0x13341b9883482af 0x2a44a384ad136a 0x55c00480f1014a))) (q (q (w 0x28ec58986310b86 0x31cc0ff821f1632 0xb8c0d98341068a 0xb340118b4f068e) (w 0x29616383011822 0x28ec2d289cf11c1 0x31416888d11632 0x1a4c31589f7154a)) (q (w 0x1f8419088d90d2e 0x218c3ce87bf13de 0x2d3c0d881b304d6 0x272418080a5146a) (w 0x276c2ca4157858e 0x2c6451d85a5117a 0x27dc55280c505a2 0xc8434b86930c56)))))) (q (q (q (q (q (w 0x1edc3ec8795025a 0x2d3c0ab861110b6 0x9ac51a81b30362 0xb1c4e48301014a) (w 0xb1c3088829014b 0x6d608781b482af 0x14ac1518be30959 0x26cc1b2810f075a)) (q (w 0xb446148cbb040a 0x1982151c2fd03a6 0x6d4166826b13f2 0xd1c2d288e10a46) (w 0x319458c8a3b1626 0xa8c0ff88d11882 0x2940ab886311b2 0x55e1638b4f05fa))) (q (q (w 0x182c3bd8c010fc9 0x310403a8b0c836b 0x55c0dac1b50eee 0xb1a0abc0a5058e) (w 0x37020dac0a5036a 0xb1c5a78341068a 0x38ec4dd42a382ae 0x55c180834105c7)) (q (w 0xa8c3028837036a 0x5ba052c2c7014a 0x1b2c57441579816 0x6d619980a482df) (w 0x1cc1658caf1631 0x22ec0ab8301065e 0x310401088c11172 0x8605281b5169e)))) (q (q (q (w 0x2a7a01fc03f05a1 0x314a039c027004a 0x8bc41340a5845e 0x6a43ec41579546) (w 0x6d636b87d1130a 0x2462980a50441 0xb340ab82d2814b 0x29433c41578516)) (q (w 0x122c4db40a5800a 0x1d9c3ab877d0eb2 0x1d466f42a38ede 0x19dc0ce86e50546) (w 0xa8e26383f7128e 0x1784183847d1a36 0x29419d83390dbe 0x2b145aa815705aa))) (q (q (w 0xabc00380731882 0xb4c16681fb0b3e 0x8433c81578516 0xa8c6cc41fb8a56) (w 0xa2c5aa807301e6 0x290a039c52b158a 0x251c69781b50a0a 0x15c23a83f707f2)) (q (w 0x1cc0e780f702a2 0xb542d28307033a 0x2b142cf8b5518c6 0x1b5c620852b162a) (w 0x49c0e880c5014a 0xcec14583391a8e 0x2682039c02103aa 0x22a0dac1d303da))))) (q (q (q (q (w 0x434088800f128e 0x31046728d7500ea 0x8434d81c916aa 0x253405280f70516) (w 0x73e14581fb014a 0x2912151c8fd19c5 0x13c62083f7128e 0x14ac56289d308ea)) (q (w 0x52402b8353018e 0x6d403980210dae 0xabe0fd81cf0516 0x19fc0c982a31881) (w 0xabc3fb86b30d36 0x1b5c09381cf01de 0x7ec06280a50042 0xc140278a44839f))) (q (q (w 0x359c17981d91782 0xfdc4a386770322 0xa8e36b80f708ea 0x5e427a8c330249) (w 0x28743d38a9d1556 0xc0c0ba8d1b1782 0x2d5465a82a301de 0x14ac6208ac50b3e)) (q (w 0x2a8c10681c500b2 0x1cc0528021039e 0x5d614581b503f6 0x264c36884691141) (w 0x196c43641b58e6a 0x30840da87d10f1a 0x534003819d060a 0x346c093840d0b4a)))) (q (q (q (w 0x14ac5638ac50b3e 0xa2c01086d71882 0x325416a8003014a 0x325407580f30556) (w 0x7ec062807302ea 0xc1c5e88d0880e7 0x6762a885de82eb 0x247a0dac4f31795)) (q (w 0x122428c41c58912 0xfe01f82ca839f 0x1e120fdc0090969 0x28ba151c3750842) (w 0xc1401f42af89e6 0xb40db42c783d2 0x2b6a179c089010e 0x244c62042fd82d6))) (q (w 0xc0e2dd859c8603 0x2aea1a9c60713e1 0x184c67143e7800a 0x15463088790896b) (w 0x2e1c6070ff5 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,103375185313602399407587400),(13,59485062437019639940397353019881619527),(16,1581239),(21,106114147655786),(23,70373106712608),(24,6752269527285920596103),(28,65592048052411977927106700),(29,1049431081818857606),(31,1121499123901980838),(33,911200036849062320302736138264),(34,963853890657984601),(39,1116993321895460961),(40,1094493471136882835),(46,14362001441),(48,8117553796212875042955),(53,544755278406032920444406988938),(57,16308986039),(62,19948973277228446670471174),(70,62871263855890825760309384),(72,1117012018358452376),(77,16617236416925606785221221818539524102),(78,702640713217220636),(79,5050894460773731803735194545209366),(81,954879131560116373),(82,133603213631635),(89,1135012671227527324),(93,64383048328715367900954771),(96,534854175943384603354314457224),(99,1139544310817661106),(101,869295894494912657),(113,14362787926),(114,8043645193034236928064),(124,117659959230615),(125,13577312604388663763017),(137,36574286124867380446691360),(139,36558171682014199202284711022618157201),(140,1135012671227568284),(152,98416425255046),(154,8965694149300729634845),(160,105563586043937),(171,73450582334703984155213959),(172,986403230916870298),(177,7084391982655930638369),(181,1139531116342124698),(183,55617339787097109776556058),(185,18942837722587165978532398015749111814),(186,616555802197335083473429495943),(188,14832279698),(194,1288047087694594070),(196,7674534665130150518817),(197,10470162465),(198,85769423691809),(200,10201727009),(206,9187582058722657493170),(208,8966135548799832473746),(211,7121285486747543805980),(212,83569393803297),(218,1139543761330290893),(225,4722929496602325114972),(226,113643491678320666228826199),(227,98416089710726),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,106390195037559124419862560),(235,222109000056931),(237,247607957310063223079140941863),(239,14942159963120948469778),(240,576519580135342127),(242,105559962165281),(243,136354006221005),(245,12215189671),(246,11275657350),(253,1139531114798833811),(254,7084207325725359611937),(260,136905573990569),(271,12483657899),(272,11544125578),(275,1414190210337841178),(277,76170370280882236046180384),(280,7674638262215566770312),(285,777520040665255826518918438959),(298,7870367246532081557997139387482129),(299,123616834470152191827386402),(306,869295894427861136),(307,12886352016),(308,995415928333795526),(318,1338782651207984607975840436797446),(319,36272091640008663909163026),(320,282270278373146871828672757766),(328,837769598330101906),(329,1089973376620331187),(330,1089971177462849682),(331,9187347827004832751646),(337,1139531116678127770),(339,116560246309013),(343,76473487310172899324944534),(344,120960977617035),(353,708167595791243854139286085654),(355,1121499123834757255),(356,2028404384168011874736454016098322),(364,14020660520783570542678),(365,117657945587801),(369,76473745406944700699934888),(376,842273747645841542),(377,62871226962404327608647815),(379,63140865388220204789723465664258441250),(382,9335038905077034336289),(383,1094495670428688586),(384,1441214007528063008),(385,1139547611231699154),(389,1121529912375124149),(390,1121529912375025817),(395,1116998273120780456),(396,1116998273120665752),(424,1117010367815032890),(425,12987070831177165439005),(432,38690238436157450175053856),(436,32040223946946570214768650),(439,203417369329699),(440,14794739153262386675778),(448,1468220762355195910),(449,1089990971088363721),(463,118211527385238),(464,9150553451042148909206),(465,1121514516997415062),(469,1135024762164027481),(475,1121523865061097589),(476,12765628834200420605963),(477,1486237360156401674),(478,7895909108658951888924),(486,1630361895557636173),(490,153824247165813226898073070772647151149090),(491,124524082295749764014538784),(493,923349534779777160),(498,109417084343102678267330634),(499,118210050842771),(500,4722884447410435317786),(503,14020102025498824892461),(510,117269494288329120636485649),(517,119311039037584),(523,19109680895795185690677187267669344262),(524,282280555275775397087943393303),(525,12618090910408166268950),(526,282280555275775397087943393298),(527,1089990971155439762),(547,14362869846),(552,105556270645278),(556,981847947531182163),(558,73752592536779443454320793),(561,316941969902793790093026131999),(563,1540279456911474758),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(573,968389381894357081),(589,2434136767347830231678982132613144),(590,121510599147718),(599,4442347877523953975019148354519062),(602,1441214007527989280),(603,12618090910408166268998),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1292583126337929242),(609,121510397894811),(610,1094498968963571890),(629,9297843626821280489496),(630,2515266406971510306941989988876316),(636,9335146994218279608473),(640,68727262158939),(641,871584745780527203154688999441),(642,316941969902744220258676195350),(643,1121529362753708233),(644,40379195047750879291899890658758221855),(645,26599578080272879938953242),(646,1094498968963571893),(650,1094498968963309715),(651,12987084341976316444752),(652,12987084341976316444704),(653,12987084341976316379168),(654,12987084341976047943712),(655,73450582456316567458594962),(656,1612413468081176614),(658,549957784193497929607120731413282958934050),(659,194621209395299),(660,136355885244595),(661,227),(676,6368958896100904042723409526079528),(678,2535600816102142132265419658395682),(679,891425031574052344718489354278),(680,12987016787981905428497),(681,13651725658006848667698),(695,13577366650333038387277),(698,4103505916690493054526937070523963172245274690),(699,13429788193594314162220),(710,136347495440417),(712,114852675792885822756905011),(725,16241279009),(730,112434824153659314663161908),(731,13724936101522781667380),(732,13724936103172250435636),(735,869295894763405457),(736,1089991520709730443),(737,12987070831177367224352),(738,111230473428312291529064495),(744,55616380669045303061651592),(745,111829881547431942942285874),(746,316949224232465717916732882976),(761,8929088893177320439846),(765,542264285573855104046893105174),(767,37783101309046965024325649),(768,3539072),(769,68727597850716),(775,66524816015392),(779,14351864145614343323654),(780,75263602093181567148843056),(781,14499438098204019736582),(782,1134992876326101023),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,15089887040847405711394),(787,118211795402887),(788,136905573990600),(789,3514655),(790,3547451),(791,1121515067424448672),(792,16443654365),(794,9298276039463032750258),(795,1094495120471548105),(796,14499591230488700059682),(798,3350805),(799,11142099159290017587238),(800,118477903405421912725274630),(801,76169189261416255499747360),(803,2892057),(804,3514649),(806,3416349),(807,111225640025575111036100625),(808,3547421),(809,3383583),(812,1121530462063755417),(814,52780920610863),(815,14794739135668052885538),(816,1414189110826254383),(817,3187043),(818,3187015),(819,120960977158283),(820,6863013036624933077107),(821,8929174493463661691014),(822,3481903),(823,3547439),(824,282280554095039643588122443794),(825,511805950012342414503419243233543486767170),(826,9298276025712023183453),(827,105562780344367),(830,100617260548230),(831,684627416971264024),(833,3547447),(835,9298023790046486437952),(838,3350841),(839,3383611),(840,3416379),(842,2312442299146564760276648040136722),(844,1711436585998639196),(845,80273610948638),(848,299615645461891771489036132384),(849,113648177151315388454928472),(851,3547457),(852,14647165200672710262850),(853,11142090152090762821673),(854,14942313105852063088706),(855,80273610948710),(856,1089970077414260850),(857,80273610948720),(858,15052993570294320398402),(859,702641815480746012),(861,1837515931799576582),(862,3187019),(863,2089335797133173826439968242941962),(865,133605830647955),(867,503638508511097500995821946896978467684418),(868,121510196502728),(870,8966104026351018393747),(871,3514711),(873,1819518574713471015),(874,3383643),(875,1572993),(876,3514715),(878,106114147655819),(883,118207567044691),(884,117659959230487),(885,80273610948714),(887,1441220604597829680),(889,950361788171845811),(890,1072112596985051201050039861270),(891,30226318708690562383929350),(892,3449191),(893,316949224232501751111798423584),(897,2974017),(898,3416427),(899,576524531696025650),(900,3481963),(903,307042983687456028022492430370),(904,10551929453568162258970),(906,576487143736950822),(907,11437499272096421175334),(908,563012083009585200),(909,563012083009781840),(910,986404880586965190),(911,869293696008462448),(912,5111783780456443651942878536745110),(913,3416435),(914,118207567044679),(915,986399382491603083),(916,299615645646426766219938103321),(920,316950432567998533234344591391),(923,9664462897),(924,120410080493661),(925,563003285842886688),(926,3579060201952221806617),(928,11585645251664473374767),(929,4722762847470307696671),(930,1089992620221554834),(932,70373106647072),(933,12416630951),(934,986399382491603098),(935,3440768),(936,3473536),(937,1094493471136735379),(938,102266997989527),(943,139104933011666),(944,2434178864865653283477311055216692),(949,981886983817895994),(959,86447346507247450219020379),(962,1139531116342476954),(963,977399330801057994),(967,1089990971020722311),(971,13577938650916423729199),(979,1368201),(980,1121523865128444088),(984,86446239720617418101612566),(985,59822521210098784730594229708680224808),(996,98968060395688),(997,100062000963623),(1012,70372703944730),(1013,13651153627726985224245),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1020,508942495779250208),(1023,981864992377716826),(1025,1414162722278776874),(1027,13960265803),(1029,1950089428668301334),(1031,9003105606939157643476),(1033,2454431560583041301546289728946210),(1035,153825742750172195953045889649568328777762),(1037,1135006073687965820),(1039,8117553796211801292946),(1042,4722911482202137485337),(1044,1179744),(1045,76170370064718250629636177),(1046,2535600817311215543840439949131810),(1047,7626800087267668160892827654226016),(1048,9298280542512569057480),(1055,105557478801440),(1067,136353804058713),(1088,4722929486155488034848),(1089,10551974491763392094230),(1092,702614320642777113),(1096,918831641232777354),(1097,4722911480553876947000),(1098,7583834161),(1100,1486237360491945994),(1103,1121523862846480534),(1105,1427393350175690775158579862549573200995631122),(1142,1094495120471548102),(1144,105565532856492),(1145,9335038907827155951770),(1146,62871669612204502599942280),(1147,14832836817),(1148,79171682689055),(1149,13614242124081880907846),(1151,4722659247084074647577),(1152,136347026006112),(1153,136349643227225),(1154,61579161247777),(1155,968365189417205895),(1156,136349643309145),(1157,10551947470165694996502),(1158,708176663915671775896394014742),(1159,3449209),(1160,837722313356206107),(1162,119311441690777),(1163,11585393047879471718426),(1164,94907281256061970101428255),(1165,316941969755170267668999782422),(1166,12986944725439260139551),(1167,13872496542763753201752),(1168,981886980193509403),(1169,2892063),(1170,3383424),(1171,38690090808156164995727385),(1172,123314123386405015691821122),(1173,13577348635934797389872),(1174,576514084523606048),(1175,118211460284551),(1176,79171683098705),(1177,79171347423262),(1178,2580608),(1179,3481959),(1180,4722884455657577693222),(1181,9664512047),(1182,576527279736946744),(1183,544999334170386520),(1184,108208048433055081740124230),(1185,128107467563142),(1186,106390084321065885076029457),(1187,14228791441),(1188,3547423),(1189,11142297321521979711530),(1191,981870488190722141),(1192,3506304),(1193,576491542320398358),(1194,316941969865886791146456473629),(1195,968386083359498375),(1196,1116998272919207993),(1197,9664208929),(1198,1020099166546597742856454406176),(1199,1094477525801844870),(1200,9298276039463032791218),(1201,869293695404580960),(1202,824242854582894678),(1203,2028404386284037923462673126735878),(1204,9150404786065225547806),(1205,837771247731761298),(1206,38688024570136484945068058),(1207,1121523864994062489),(1208,1139547611231568050),(1209,111611974221965),(1210,12765561280206010277919),(1211,12885770273),(1212,66496823744058005826723980),(1213,3514721),(1214,2892097),(1215,37782510941179012280877088),(1216,3449143),(1217,38689205305894379926560790),(1219,316941969902793790644325449754),(1220,157783878352922),(1221,126039482375448200147853343),(1222,80273610948704),(1223,139102919434394),(1224,1396217593001721878),(1226,7674755362955254218887),(1227,2810167),(1228,16926990787607296603275286),(1229,3449175),(1230,2535600816101810032318700660989986),(1231,2547999),(1233,139103053766856),(1234,1117010367546597430),(1235,3416445),(1236,75263602133733207933354120),(1237,1135043455740772441),(1238,1116998272918749241),(1239,2434136759790973803798492227059736),(1240,14315123807345938333762),(1241,1139547611231617208),(1242,119311374540934),(1244,119859653066785),(1246,2176963526167573512214),(1247,9298280542512233480392),(1248,1139547611231699122),(1249,3416411),(1250,1139547611231748312),(1251,16644055165),(1252,2031745),(1253,1089990963436904531),(1254,13208413754460270542886),(1256,118761685704839),(1258,12617969311018801094687),(1259,63228831621150),(1260,133047819984926),(1261,7718330464),(1262,12886081569),(1263,981870487116439579),(1264,118211795427475),(1265,1711436585662947419),(1266,842274297670213779),(1267,3481969),(1268,6899901992032109551670),(1269,138553096110173),(1270,14295900304),(1271,102265051283483),(1273,68723839205408),(1274,4722659247634904252433),(1275,3449203),(1277,4612208486566060294176),(1278,981884780365078567),(1279,2028404384168122559704495900844050),(1280,544971292731113504),(1281,837768498281513018),(1282,65289669010057027776749704),(1283,102266796662930),(1284,563003285104230429),(1285,2170465435547780508135207559380998),(1286,113643749955256794804297784),(1287,37782510941179012280868881),(1288,1135043453391888414),(1289,1116998267818156087),(1290,1630414672786972770),(1291,13651153631026661179442),(1292,9298145413631751454874),(1293,1116976274834137143),(1295,12886147105),(1296,13356005718149586042910),(1297,98967590600734),(1298,13208332681418425950255),(1299,37783396492987538063376410),(1300,1616823056242884630),(1301,96718788480624496352821280),(1302,11879669898),(1304,864790096045736000),(1305,995415378779332754),(1307,1121502421430042769),(1308,864757652734271518),(1309,1139547611231355047),(1310,1139531116342493384),(1311,9150566928848098377817),(1312,8389501024),(1313,79171280035871),(1314,9664462895),(1315,990912328639144083),(1316,1094495670428213395),(1317,7583834144),(1318,139104060407989),(1319,9335169527061367455961),(1320,1414193508872806426),(1321,1103514963975757970),(1322,114857251004273410274369643),(1323,316950433158366403936270016544),(1324,576514084792107040),(1325,9298248963432396005392),(1326,139103053611165),(1327,73147502307052189104947339),(1328,819718361281486902),(1329,9664208945),(1330,79169199677487),(1331,1711436585461702748),(1332,6862837339606898417691),(1333,9298028294199628144764),(1334,53199082463666751790989448),(1335,118761685852310),(1336,1094495120404332698),(1337,13577366650333239574576),(1338,13556654151),(1339,118211594215559),(1340,995413729243398294),(1341,1032515441575166157706720682010),(1342,114362766647431),(1343,120410751983816),(1344,316950433453469273119349014559),(1345,576514084792041504),(1346,118211594076295),(1347,7084198304779726364736),(1348,1116998273120706712),(1349,7084387452663326171179),(1350,37782510941183410327388192),(1351,1139513522142904432),(1352,113643749955257344492765209),(1353,7969961829223346929810),(1354,105560834596928),(1355,563012080190742560),(1356,1089977225246474354),(1357,138555110105300),(1358,16645005533),(1360,869289297358069856),(1363,36574286156395326617550880),(1364,1121530462131003561),(1366,12987016787981636993041),(1367,1094495120471548054),(1368,133605831188693),(1369,1094498968963555482),(1370,118211594494102),(1371,100065222246431),(1372,995408229403074696),(1374,968386083560824967),(1375,11437499272096353927190),(1376,120410617782426),(1377,10551929440923711389721),(1380,563016481593032760),(1381,614076294640189578897028169750),(1382,576511335945879578),(1383,563003285842837578),(1384,102816283836554),(1385,1441220604597829664),(1386,14161502355),(1387,7505387856700126030729720984199195),(1388,13356005721448725102666),(1389,12886179873),(1390,73450582442805770187129014),(1391,10551803340134145040406),(1392,133049564938337),(1393,65289927079803932852248712),(1394,12765709902292852490266),(1395,114852565094406983399596124),(1396,576478346570055702),(1397,26296202859679909463449626),(1398,1135009369000632363),(1399,599221316474133020535635976306),(1400,63229435666531),(1401,11879637126),(1402,3408000),(1403,576529479565672540),(1404,35063091916325800731099158),(1405,11806492730053185962031),(1406,4722776342873476685846),(1407,4722929486155286315037),(1408,123615100291544634567647238),(1409,11806479223652350337056),(1411,576493191252230170),(1412,4722911466257004249113),(1413,118761685926023),(1415,106114684551225),(1416,576490992228941846),(1418,101167352135848),(1419,819734300173066256),(1420,136905573728423),(1421,9298280542510085734567),(1422,136903694811253),(1423,2515308503280075497729613917339700),(1424,13208413754460270772294),(1425,105565598990369),(1426,1094477524124123270),(1427,1121529913046376658),(1428,1139547611231781084),(1429,94904624852840169098043423),(1430,15638003879),(1431,16912326752),(1432,9298276039463033012434),(1433,114859759342597481028821024),(1434,562985691509047338),(1435,117269494144196338226946082),(1436,1121530461929537689),(1437,986403780672577675),(1438,1139547609688015048),(1439,990912328102027403),(1440,842272097640358027),(1441,11437373169657520209951),(1442,121510599155912),(1443,70372704010266),(1444,100063074705447),(1445,921139219441970303187357696050),(1446,101167352135815),(1447,2064513),(1448,837753100084658209),(1449,86441553801710807428620317),(1450,133605831123122),(1451,122407096840658888262115334),(1452,11806492703664101392409),(1453,76473745663672971553079447),(1454,100059920646177),(1455,10551947467966604615705),(1456,9335174031206992150696),(1457,145657470096019569166547312004427082432546),(1458,122105197422654854925770786),(1459,576524531696156754),(1460,1486237360156401707),(1461,871568124268244830591187165214),(1462,544988887132012576),(1463,102816485294234),(1464,111225640025577860217970735),(1465,819754099772031030),(1466,133605831155925),(1467,28455182449),(1468,252561531298705554139634548742),(1469,139104597278924),(1470,576522879072731153),(1471,120960977551387),(1472,563012083009732650),(1473,4722803382066648186909),(1474,12765709898993713274909),(1475,4722884455657577725994),(1476,102265051635847),(1477,4722803382066446860314),(1478,114852675792886373922201692),(1479,37782289463144991374442527),(1480,8929206035155875692742),(1481,981904030141407378),(1482,120960977551507),(1483,38689205305893830237872153),(1484,1139544311555875029),(1485,972895730301067417),(1486,38688983800832165461352473),(1487,65289410557456870878118033),(1488,4464621008333423632416),(1489,1139513522008572042),(1490,133053122240658),(1491,8929066404872709161106),(1492,1396214294534086678),(1493,914333540640178315),(1494,576496490189815840),(1495,869287647553724561),(1496,63475173277808086433841299),(1497,8929215044004330766538),(1498,94909679945352030904270907),(1499,62126769430560),(1500,576523978181894170),(1501,174245177351909006016041879820547385737248),(1502,118761684885527),(1503,4722911480553876881456),(1504,1094477526137757862),(1505,235301998436383),(1506,111225787599529898595065903),(1507,121510733349021),(1508,7674741838960152158348),(1509,1089992070801309901),(1510,136905573728345),(1511,136903762043084),(1512,136903761952921),(1513,1121502421899804825),(1514,16241524850),(1515,1121523865061171353),(1516,869294794916208694),(1517,9335173998771600531624),(1518,15532703509397612847192),(1519,1896078671618916402),(1520,576509136654090262),(1522,1612416766616059942),(1523,436899747295928345),(1524,65288746528717261354746001),(1525,846824134927031085112714854422),(1526,601707171482019217629267410998),(1527,990912328639144093),(1528,941338644052091025),(1529,11585420071676930310191),(1530,1292583676697788442),(1531,869296444452053046),(1532,13355929156955920621615),(1533,576522881690370096),(1534,6494033124652764766344),(1535,1135026959375114270),(1536,253969),(1537,66496823744058005491163275),(1538,11585672273262237646895),(1539,139104932790485),(1540,1139547609419579592),(1542,1121515066753458342),(1543,921139219441970303187357958226),(1545,128107534418070),(1546,117657945956491),(1547,136349643120727),(1548,4482848325663525781442146834940040),(1549,684613670324084766),(1550,544988887400505424),(1551,134704335896755),(1552,136353804386393),(1553,4239479217460481894408915371786376),(1554,8929093428119875035250),(1555,40212879281571180919325734689263722610),(1556,8929061902373466046630),(1557,106114147655710),(1558,2351232),(1559,105556404985886),(1560,1135022565288525917),(1562,6715317436811363737627),(1563,7121262966551994310710),(1564,12214992950),(1565,75263159357832243644145800),(1566,68727262290027),(1567,106114214731921),(1568,46),(1569,13208386729564038815782),(1570,70377133670492),(1571,4125806661722910743014263376384913609589063714),(1572,97315369525280),(1573,4722848400468722704410),(1574,896344757853309730557782392874),(1575,916148777126570985413392654386),(1576,1135043453861634153),(1578,15827824379233628250182),(1579,12765664862997775466522),(1580,136347026014313),(1581,1116991675178483832),(1582,12765664863547799822362),(1583,129666223359703027364331542),(1584,698128313134342166),(1587,13208337187768711700553),(1588,13651113095330339184727),(1589,869283248499572764),(1590,12618117929806504124441),(1591,124806650757288),(1592,10551929459065653248025),(1594,117657945636953),(1595,1135040155125457008),(1596,1932092074401251350),(1597,9150404784419448447030),(1598,105557478735904),(1599,113643749955257346237980728),(1600,1099011914909573335),(1601,1094495120471548039),(1602,123615100178952994481725446),(1603,990912328102273181),(1604,3506368),(1605,1103452285168271442),(1606,139100771647600),(1607,576513531009253398),(1608,1103514964244193426),(1609,833266547921461360),(1610,1094477526137757831),(1611,6899911046515666509959),(1612,576519582752784426),(1613,136903225057464),(1614,114362766925959),(1616,968374535332282392),(1618,79168125919262),(1619,968375087236694151),(1620,12953542686),(1621,11437499272096421175318),(1622,1121521114201645228),(1624,810742502202212376),(1625,98967590600810),(1626,98967590625448),(1627,9335174031208602861721),(1628,981870484633411611),(1630,837732759723499571),(1631,963870386016215063),(1632,837769589873303595),(1633,968374535333167216),(1634,98967590600800),(1635,3408064),(1636,85768014356507),(1637,846816881224395287228716867654),(1638,9150449853946866901047),(1639,9664544815),(1640,119856431841327),(1641,6442835985),(1642,1116992771199459367),(1643,133050571571247),(1644,136349106503727),(1645,1094495120403939478),(1646,1094502817254269082),(1647,864721918002200606),(1648,11437373169657520111647),(1650,864788445033218182),(1651,981886980864598043),(1652,11437247068317056942099),(1653,11806780968678828933152),(1654,4722884429266077171738),(1655,109412398870107956040917039),(1656,7674710320360367202444),(1657,11142342363015744405542),(1658,14362476630),(1660,1441218407722131481),(1661,19940793260981850140194676532354359330),(1662,123315045737123898500644930),(1663,828762947891437703),(1664,6863017558368784269427),(1665,123617129618052973334986786),(1666,1914089222441812010),(1667,1115127105272572548936901141727482352897179654),(1668,65289410679054060817121415),(1669,20771641885508748052392930660361502754),(1670,117570471193471488694116358),(1671,1589788262728417302),(1673,1056798),(1674,9298280542510085726375),(1675,10201382945),(1676,101711335661599),(1678,138548129792047),(1680,117570471175457090184601610),(1681,9187568539678109270162),(1682,13872496542763753201720),(1683,138553095594014),(1684,8117432186374928293921),(1685,864787894874734625),(1686,9187577545777181294761),(1690,11437229051169768464411),(1694,487304290122605574901487157182466651111458),(1695,2028404388097315963414624241704978),(1697,7674710323109146271884),(1698,4612231007314721300512),(1700,96718788228417418722279441),(1701,9298140900131283918875),(1704,9664593967),(1705,1134986279256449055),(1706,702640709861367836),(1707,74958713915298335143878687),(1713,819734302857355287),(1714,864770297587687455),(1715,105562780467247),(1716,76473745663672971553325268),(1717,8043622688235273388188),(1720,9150404794861318774800),(1722,828762946549137542),(1724,981870488190181403),(1726,123314123386407213708361757),(1727,981863889644150815),(1728,76170370064709454267801631),(1738,7674768860558251925640),(1743,76169041687463665823301664),(1744,6863008500583537827867),(1745,7674750846159474008204),(1746,66498483964537087903039633),(1748,66196547657538609962229900),(1749,55617266144289887205113992),(1750,136351925076011),(1752,7674566196924947456136),(1754,55616823422429918951276689),(1756,824242854582894622),(1759,810742502202245148),(1760,98967590600816),(1761,33853022344527157685223464),(1763,62871558931740610635374731),(1764,1135026959979126877),(1765,5111711971772808855189187672096916),(1766,435803256654173686345596190750),(1775,6862891410292029530143),(1776,108203104088588605979025455),(1777,79171951124511),(1783,6862837367096501084191),(1785,138548935098401),(1786,102262097961003),(1787,111230473072524620821037086),(1792,79173495037999),(1797,981883686357368922),(1800,85772108308513),(1802,9298275989428407902297),(1804,9298275991627162722397),(1805,8043717277023533613191),(1806,9298122867041077305433),(1808,1121502421430018193),(1818,869295894763380881),(1819,981890832914423898),(1822,626472924476808980763803721880),(1827,9298276039463033053394),(1828,936845491127328904)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd822efc60d009d 0xdcc55e43618c0e 0xf5e30883d68c27 0x13a32dc60514ad) (w 0x15c52f46798dae 0x1b2e05784788d27 0x70a368c195172d 0x181c57f41c38c0a)) (q (w 0x1b7e3058bbe8c0b 0x45a04dc36b0135 0x117c6654117835a 0x105e1b584168dcb) (w 0x1bea39ac6d719d5 0x1b5c56546fb8c2a 0x185630a8a808f23 0xd72390c4a10e41))) (q (q (w 0x177a3fdc3550dae 0x182c44945df8b9e 0x17ce36b85f28c17 0x3112365c0a70d95) (w 0xbec5ed48278c12 0x5d60758174906b 0x14221d1c0ef0745 0x129464145098dae)) (q (w 0xc3c1848006906f 0x23be1c383789127 0x1f32061c1670185 0x307c58c41679472) (w 0x387450483bc91fb 0x93c3b74913925a 0x25ec34e851d06ba 0x22aa1aec6970d1e)))) (q (q (q (w 0x237c3ba88b9141e 0x93c54646978cc2 0x216c434876510b2 0x272a1aec35d0d2e) (w 0x1a5e3838723189e 0x222670888890f29 0x25363c980cd1081 0xb9c4c2c0cd12a5)) (q (w 0x210c3ec8795117e 0x1e2c17788669327 0x1f9c4bf87d09343 0x2e7442d497f8fae) (w 0x1f6445288430f2a 0x10b414785a2936f 0x272e14d82809377 0x21ba4e7c2c1057e))) (q (q (w 0x18ac3e888531216 0x17524e9c9510e92 0x240441745d584ba 0x20be4e488bb117e) (w 0x1f924f8c58d10f9 0x333441c49f982ce 0x21e417088e2941f 0x31fc3f24a1d9096)) (q (w 0x12644124a2f8fba 0x8e4594460d8c1a 0x28d61708ad28473 0x9743ad4a399162) (w 0x25fe4bf87d10fc2 0x2b8a2e8c0e90ba1 0x3a40584a57922a 0x133c3a284d08163))))) (q (q (q (q (w 0x297e19f818a8e8b 0x1c9a37ec6650df9 0xdec29d4727878a 0x252c0f1858107ee) (w 0x265c236453b87f2 0x2f445eb49978582 0x111c01080e29503 0xcc0618122888f)) (q (w 0x30e0ba80eb060e 0x1d2247dc8fb1255 0xbbc3f2492b94c6 0x320c2234a8d8f02) (w 0x70a54fc4810912 0x28ac46e4aa38b4a 0x1e92515c8771092 0xab408e4aa580ea))) (q (q (w 0x33243d642ad8246 0x2aae65c8859025e 0x82255dcbf50309 0x85c3f44abd8b76) (w 0x2b1e6d08840958b 0x1b5c1ad84b51439 0x2b8e12885869597 0x99e11a808504cd)) (q (w 0x123e3f2848f0f01 0x187a00dc01b0a6d 0xb5c16e8b370c7e 0x2bfe06c8ce88c7f) (w 0x1f9c3f084031411 0x62c6698aa500ea 0xaac5b04a0980fe 0x11e2155c9b3157a)))) (q (q (q (w 0x2bda552c423093e 0x148c42f4b058c0e 0x29844244b0d90c2 0x2c4e244892c94c3) (w 0x1fda5b0c2171295 0xaaa5cbc0e901da 0x15046f042ab8472 0x2efe4988a82973b)) (q (w 0x33fa01dc20b0075 0x28541fb420b860e 0x2ff22bdc3f90af6 0x61c56d8a158466) (w 0x21c401086d70a3a 0x28c400f89250dc2 0x8c2a0887d113e 0x310c2bd81e90a7e))) (q (q (w 0x1c24013893703b2 0x21ec29186d70ea2 0x9e010887710f2 0x12042308c8b0bc5) (w 0x14fc2a0887d004e 0x21b40ec8c431272 0x21ec43b852310f2 0x8436b8751126e)) (q (w 0x1e342458870804f 0x120401085eb060e 0x2b6439785b88af7 0xfdc11183b50c4a) (w 0x18a455484091462 0x16642d2829d0886 0x7741bd846116ce 0x15ec29f8c430a6e)))))) (q (q (q (q (q (w 0x1fd443985cf181a 0x21dc29188791042 0x1c2449b887b10ea 0x1b5c57a87230ea2) (w 0x21c20eec4810042 0x840ee887d0912 0x21c4444851883bb 0x6d45bd84d309ee)) (q (w 0x31407587d117d6 0x16942d382d110fe 0x21d4305891f05aa 0x249439986e110f2) (w 0x6d601086d710f6 0x17ea111c021143d 0x33c5618beb024e 0x21b43c682230fa2))) (q (q (w 0x1b5c4a886cf0c56 0x21f410588710042 0x1b3c01381dd036a 0x1fdc36b887512a2) (w 0x21c2013c02110da 0xaac43e40cf8042 0xf1c2408a9f09a6 0xf8443f851d1506)) (q (w 0x21c2b2857f030e 0xed4122855f0116 0x76400f8a7d0e2a 0x214c43b821710f2) (w 0x1c2449286e11042 0x7120dac6d70ea2 0x2ca42fe887d0b4a 0x21f4105878c83bb)))) (q (q (q (w 0x1b5c28c81cf0916 0xf1c27b81410042 0x21fc0ee84d307ba 0xed42af85630aca) (w 0x1eba0eec02110ee 0x21bc093812d0e9a 0xb4c13585091896 0x7741fb8c9d004a)) (q (w 0x85c43c88750fa2 0x1b84410885310ee 0x1d4438489250e66 0x6d401086d700e6) (w 0x1f420dac02100e6 0x49c0ac886f0a12 0x251c5aa826b1896 0x14ac0da840907e2))) (q (q (w 0x214c36b882110ee 0x9c067802100e6 0x9e01087f710da 0x840138d671881) (w 0x27740108c7c804f 0x31045328021004e 0x215c5b640cf804e 0x2dea0dac8e31176)) (q (w 0x1a8c45b41dd880e 0x110e4928733125a 0xb409082d50601 0x6d42218c2101d6) (w 0x114c22d8bef15b6 0xfe40ee85a514a6 0x1b5c03986010d4e 0x268c59e89470042))))) (q (q (q (q (w 0x38620eec409080e 0xb42448121060e 0x113c48982d901d6 0x249439f84c9190e) (w 0x25ec28e84811506 0xfc401086d712a2 0x310216cc3f9128e 0x1b5c59788bb15c6)) (q (w 0x112408e43018042 0x3ac0168bef017e 0xb640c3822315b6 0x24943898301128e) (w 0xb661fc80210dae 0x134c5e38adb1505 0x1c4c0ee830105b2 0x1b5c1fc8409124a))) (q (q (w 0x1c2451041dd8042 0x1f9c3a28751076a 0x7940a687df13b2 0x8436b81410336) (w 0x22e44ed83e48283 0xed43a887091176 0x8436b814d0e8a 0x50456d80730b56)) (q (w 0x50601380730042 0x2e1a118ca2d0461 0x238446888d9047a 0x26541da8bb70e6a) (w 0x1804353835b05aa 0xb6601086d700e6 0xb2c1358bb70aa5 0x2bd43918023007e)))) (q (q (q (w 0xb6403980210dae 0x1a9c620835b05aa 0x77401086d70c02 0x8e0a08027019e) (w 0x5061fb80251329 0x3ac00e81b711e9 0xb66001802105a2 0xa0c0c38a4b151d)) (q (w 0x7a400f8b1511ea 0x5041df800305b2 0x9c0ee82d5067a 0x8c0018005019e) (w 0x8a067c003000a 0xba011c0050006 0xc01380cf15b6 0xcf400280210dae))) (q (q (w 0xea470d40238046 0x225a067c00306e6 0x14b445388c918d2 0x844ee41dd8a66) (w 0x1804353835885b3 0x9c01086d70cee 0x310416a8003000a 0xd6634b8af48603)) (q (w 0xf963b985d30ee9 0x1f743eb85d30fbd 0x35fc03a83e48887 0x1c8c6208cf50886) (w 0x8c01086d715ea 0xf960398c4119ae 0xc041f2826b1699 0x25444968c5e8603))))))) (q (q (q (q (q (q (w 0xb545318bac87cb 0x22fc35088ba8887 0x116e45f879505de 0x118630086a719f1) (w 0x228445886d10fc9 0xc002802708c2 0x8e01180210dae 0x116c0118bb70f39)) (q (w 0x88c0018005004e 0xbbc37d40239842 0x235446888b70f32 0x9c1118c210046) (w 0x238a011c003000a 0x182c3f0445b976e 0x8e0118c4088c3 0xa40f3845511dd))) (q (q (w 0x98c0fc803117d2 0xb4075808b04ce 0x312401341e78042 0x8436b8003000a) (w 0x8c18081e7030e 0x5045258c9283f3 0x7e4043823712e6 0x9c0f38187035a)) (q (w 0xc040168003000a 0x2edc0da40238046 0x1b7c0f28900836b 0x163436b825117f6) (w 0x1f840cd88ba83cf 0x6d40f3c1e703f3 0x9c010802307f2 0x8e6208003000a)))) (q (q (q (w 0x1c0dac33b1a29 0x325401f82cd0506 0x8c16380eb060e 0x325c64a81b484c7) (w 0x6d61638b15007e 0x8441f40238046 0x88c0018005004e 0x8e01182d504c6)) (q (w 0x2c1a131c9f31181 0x2bb445987e7027e 0x190c42c426793e6 0xbca131c26304ce) (w 0x45e1228a65022e 0x48a133caed160d 0x13fc1d8817502e2 0x2f4418380eb06f2))) (q (q (w 0x1324240835c82e3 0x155416c83e30bd6 0xfc464d894706f2 0x310401086d707f2) (w 0x1b5c531826282eb 0x310400280270042 0x98a141c0230006 0xf6c0d68b89022e)) (q (w 0x9c01086d70506 0x31040118003000a 0x12041f083bf07ba 0x61c04282d8822f) (w 0xf842aa85eb022e 0x5d40a0801f06e6 0xaa41718b1b0b7a 0xb341358b19183e))))) (q (q (q (q (w 0x8c10581e901d6 0xc1c0018005004e 0x30c0b884cc803f 0x2f441bc83c70bd6) (w 0x16f40ba8141003e 0x307c15482e31636 0x7a41668b1904d6 0x9c07583070416)) (q (w 0x7e0118003000a 0x218c43082510c31 0x21a2061c9350642 0x30e09380c304ce) (w 0x10c3cb848b17cd 0x133426989250e26 0xaa406782e30186 0x179c29f8555183e))) (q (q (w 0x9c01086d70bd6 0x8c2238003000a 0x2c54135801f1882 0x22ec54b88c08087) (w 0x2edc5a388628187 0xf1c60f84cd024e 0x326c1d68c9d0bca 0x1ea2067c26b0006)) (q (w 0x33a08bc4ad0aaa 0x30c52c84d306e6 0xeb42f282a905c6 0x2c540218481022e) (w 0x1401380210dae 0x88c62080230006 0x34346384043803e 0x218c5ac8b370fc2)))) (q (q (q (w 0x1e7444588c7101a 0x2eb431586a704a2 0x8436b8c890c02 0x10c16a8c410022) (w 0x111c0018005004e 0x10e00f82230046 0x2edc6fa8b3511c9 0x45e5db8862819f)) (q (w 0x30a41358e3d019e 0x74c0f483050596 0x9c111852b0086 0x31040118003000a) (w 0x28ec6c04043803e 0x10a44998a5905a2 0x3cc54280210dae 0x33e02189d10902))) (q (q (w 0x5040678a7f0f1d 0x1284079862707f2 0x1b5c496804313a2 0x10c4e884810042) (w 0x33e01086d70886 0x128449683f90e39 0xe2c313878f0902 0x8436b89d101e6)) (q (w 0x170c43441418086 0x14646e4866110b2 0x1a74352868f12f6 0x1b24135823906b6) (w 0x1c4a3892f0b3e 0x12842f084290a56 0x2a1431380730902 0x50402189d101e6)))))) (q (q (q (q (q (w 0x1b5c16a82fb060a 0xb32067c0cf0042 0x3cc54282d111fa 0x33c0da80430283) (w 0x2b4c381855e819f 0x230459782d5042e 0x1cc594814110b6 0x2d141df83df083e)) (q (w 0x251c49788b9076a 0x3cc3138a85000a 0x33c4e88bcf0942 0x33c52241719882) (w 0x10e02181711882 0x1c115834b01c9 0x24bc17d8305077e 0x24b452c83f90282))) (q (q (w 0x2f3c24088710dae 0xc002802713a2 0x24ba067c0430042 0x1e3c49683bf07f2) (w 0x1b5c29580cf02ae 0x2f3c24080f310e2 0x10c013802113a2 0x2742021c003000a)) (q (w 0x10c111801f094a 0x251c1ed892e803f 0x61c016838b12ae 0x36aa021c0eb0c4e) (w 0xe1c25540cf85f2 0xc45f48029017e 0x33c50a800703d2 0xb64016804315b6)))) (q (q (q (w 0x3ac00f8021030e 0xe1c01983b28063 0x33e0798a848087 0x2b6a018c0310445) (w 0x391c58540e58042 0x55e35685248283 0x5c617582ed05ed 0x1f0c2d38c3d0f79)) (q (w 0x252c0ef81d682eb 0x9344ff41b5842e 0x6d667781b50492 0x75e3f3871b0fc1) (w 0x7a63f085ff0fa1 0xae4422883d1145 0x96414d81bd012a 0xbc3f48b4715d2))) (q (q (w 0x1682105c60913e6 0x32111ca07153a 0x17b212cc33f0686 0x249c45f403b8076) (w 0x2202131c8430f2a 0x1cbc2da42678c0e 0x2cd412b858f0507 0x1c242b288030aba)) (q (w 0x30f4300862d16ee 0xa0e12b82828553 0x2b4c5a3817d0579 0x1a0c35382d704da) (w 0x1d842c242c78c02 0x157459a82a90b1e 0x2ddc38489e71006 0x30f422286010c5a))))) (q (q (q (q (w 0xaa62b2882707a2 0xf44154839916c5 0x1bbc38c858505ba 0x18043538b7713ce) (w 0x15944138c3d088a 0x223c40a88950553 0x219c46e89c71196 0xb6416387e485b3)) (q (w 0x3432163c867138e 0x2a9a038c18500e2 0xb662be857f1a16 0x309a171c32f1849) (w 0xb8e0d982e3065e 0x29b2179c32f15dd 0x1ac413082070662 0x2f32179c2f3065e))) (q (q (w 0x13342698a590c62 0x22f45708b5f115e 0x30b4010884d0f3e 0xb9c47388bd15c2) (w 0x1f04570898505aa 0xbcc0c381b1117a 0x2845ea82e30f3e 0x2ac0538287015e)) (q (w 0x9ac010884d0012 0x12241a942e38fc6 0x841718ba485e7 0x30940658a9885c7) (w 0x20cc03a8779065e 0xcc43e042f78fc6 0x2134300894916be 0xbdc3cf87e30042)))) (q (q (q (w 0x2b8445e42f9915e 0x269c39c85f885f7 0x2b4457a85650d26 0x23a4630832d11b6) (w 0xb8c17d82f90666 0x8442680cd11c2 0xbdc3cf87e30b56 0x23a440181b485c7)) (q (w 0x4b409b87c1068e 0x2ba433687090d22 0x33417d875115ea 0x223440888e10fc6) (w 0x16ac010884d1192 0x219441988db042e 0xd0c3a042f785c6 0x252c1228365184a))) (q (q (w 0x85c337862d11a6 0x6cc17d88db0c02 0x2194010884d1066 0x2f5417b879f05c6) (w 0x21ec2d58bb685c7 0xb8e470883305c6 0x2b8c1cd81f7102d 0x11043a889e717f6)) (q (w 0x100c1eb8551155a 0x249437089f5049e 0xbde24c86fa849f 0xba17cc2e7057d) (w 0xbe12b8c3d0542 0x20fa12bc0ef05a1 0xbbc30742fb86aa 0xc161da8ad68603)))))))) (q (q (q (q (q (q (q (w 0x1aa413984130b31 0x1c3c385870d0c2e 0x8a40fa857d0aee 0x1c541ca804b002e) (w 0x1c8c3a889371886 0x148c64c83cf15ea 0x9ce5b88c4083eb 0x169419dc4291769)) (q (w 0x169c61e435d85c6 0xeb63968c0e8737 0xec612e819713e5 0x26c21efc12f0f25) (w 0x1e52209c4d509ae 0x9d40da41a98352 0x19bc384827704da 0x6d6300875103c2))) (q (q (w 0x1e7220fc4c505c5 0x292454944438c22 0x2a6c2e3842308a6 0xd0c19f8cb11c42) (w 0x6a43c683470042 0xcfc7108cb088ab 0x1e3422a8343153a 0x5f44a944558352)) (q (w 0x29e2256c2771772 0xcec2d084f50eaa 0x12b431682e30852 0x1e2c3c082d50c02) (w 0xd9401087890662 0xd0c19f8cb104c2 0xd1c3d1860708aa 0x1e540d4878d030e)))) (q (q (q (w 0xcee3ca8e110322 0xb8a22ace110f29 0x2ee43d184ad9316 0x2bd43c0813f068e) (w 0x1e2422a833b0f26 0x1e3401087950886 0x184442141a98352 0x110c3ca433b9096)) (q (w 0x1dec28188be8887 0x150413144559392 0x22fc3e588b71176 0x34c42542639392) (w 0x6543e644c58f3a 0x35545348ae88a07 0x1496291854e8a13 0x281c14980af0ebd))) (q (q (w 0x844e48b4f0666 0xb8a149c2a50dae 0x168c171457792c2 0x218c308885a8af7) (w 0x1efc30887b68b1b 0xb8c29589c08b47 0x37043088cc48b57 0x1d4700876e8b6b)) (q (w 0x3344de45b99a26 0x4b4221c2770886 0x16342d183110196 0xd1419983470b6a) (w 0x14ac3e589c105c6 0x344c010833b0526 0x27245a783410b72 0x32c22145a38dae))))) (q (q (q (q (w 0x37042c689ef0622 0xcec1a28333068e 0x344c5a786d70042 0x14ac5a489c105c6) (w 0xa4c2dc85a30c22 0x27245a783410042 0x5e408f40cb8dae 0xa4e4b882e282f3)) (q (w 0x30b4065c0cb1881 0x1802221c7110677 0x168e341858d8196 0xe6c43c45b58582) (w 0x1d222dcc87f10ee 0x171e0658879031a 0x2d1c566873f0b21 0x21f22c8c0cb124a))) (q (q (w 0x32c57d45b98b72 0x17860658bfa8ba7 0x178e3ad81930ead 0x178c0d281970f01) (w 0x6960ba87be832f 0xc822f1cc5911b1 0x2f1c03045ed827e 0x9045884061878a)) (q (w 0x17f60658ced04ee 0x1f922ffcbe50bd5 0x10a417146019836 0xa1614282e28853) (w 0xb8a2cfc59f05c5 0x1684171459d8b3a 0x17262c585c88b43 0xb8a2e5c58b0b95)))) (q (q (q (w 0x32c1af460792be 0xa562c5829486bf 0x147221ac58b0869 0x32c28c451d8196) (w 0x16ee2dd82e28a33 0x17722edc0cb0bb5 0x32c2eb45dd8196 0x176606585d88baf)) (q (w 0xb8a211c42305c5 0x162c2194427884e 0x10de2c584368867 0xb8a217c42f05c5) (w 0x166c171442d885a 0x161e06585868b37 0x17e22c1c0cb0b05 0x32c2c245f98196))) (q (q (w 0x17d606585f48b0b 0x145a28dc0cb0a35 0x32c2fb45178196 0xa2e14582e28bef) (w 0xb8a2dec5bd05c5 0xa34171428f851e 0xd6e065835a851b 0xb8a2c4c0cb0b11)) (q (w 0x162c529460994e2 0x18660658a0c8c23 0xb8a313c0cb14b1 0x2cc417146439566) (w 0x1a5e06589528d27 0x246a350c0cb1611 0x32c4c346a38196 0x1ac606587428d4b)))))) (q (q (q (q (q (w 0xb8a36bc58b1721 0x32c49247039732 0x13e627c82e28e17 0x2bd2386c0cb0e9d) (w 0x32c4a8471d8196 0x1cd606587508e5f 0xb8a39cc0cb160d 0x2d5417147419562)) (q (w 0x1d3e0658ae88e87 0x2eca3a8c8ed05c5 0x203c17147558b16 0x1d4e3a982e28ebf) (w 0x293a1c1c58b0705 0x2dd417147618b16 0x14602882e28ef3 0x141a31bc63705c5))) (q (q (w 0x32c5ac45078b16 0x1ea652482e28f3f 0xb8a28fc51f05c5 0x32c496450d8a1a) (w 0x1f8e2c589be8f83 0xb8a339c0cb0ce5 0x162c318480f97da 0x204606589388c63)) (q (w 0x2d9a40bc58b1635 0x270417148278196 0x20fe2c58a5a9067 0x1d2231ac63505c5) (w 0x320c17147498196 0x219664082e2909b 0x141243dc0cb1505 0x162c63b45058196)))) (q (q (q (w 0x222e5e082e29103 0x2bda446c0cb1521 0x684171488f8196 0x225e0658b468343) (w 0xb8a44fccdd05c5 0x32c0f048a199b6 0x22be4d982e283c3 0x2e1a45ec0cb1705)) (q (w 0x32c38a48c98196 0x234e06589688e2b 0x2552231c0cb08c5 0x32c4c148db8196) (w 0x239e0658b8a91c3 0x35223f4c0cb0fd1 0x32c36848e98196 0x23b60658bb88da3))) (q (q (w 0x154a477c0cb1775 0x2d6c17145538b16 0x244e51d82e291fb 0x17ca48dc0cb1279) (w 0x32c02745f38b16 0x145628a82e2809f 0x19aa063c0c705c5 0x32c57e466b8b16)) (q (w 0x12be06584ae924b 0xb8a3c7c58b0f1d 0x162c2e046cd8d9a 0x1b0e36182e28b83) (w 0xb8a47fc0cb11fd 0xbfc171492795ba 0x24b60658acc85ff 0x4d617180cb0269))))) (q (q (q (q (w 0xb8a418c58b1061 0x32c1f44935964a 0x24e60658bac87d3 0xb8a49ecd6905c5) (w 0x271417143038606 0xc2e18582e292a3 0x33b24a9ccb705c5 0x32c45149558196)) (q (w 0x95606582549147 0x2f2a4abc0cb1931 0x32c0e7495f8b16 0x17ee06585fa839f) (w 0x2f824b0c0cb191d 0x32c39849698196 0x1ce03982e28e63 0x5ba4b8c58b1a45))) (q (q (w 0x32c53d416f8196 0x162c5d3498385c6 0x20de41b82e2930b 0x1c1a052c0a505c5) (w 0x162c64847078196 0xfbe06583ee930f 0xb8a157c58b055d 0x162c3a2498b964e)) (q (w 0x8e611c82e28e8b 0x2df2495c0cb1255 0x32c2ea49958196 0x26ce0658c4a8bab) (w 0x28ba4dec0cb1719 0x32c41249bf8196 0x264e0658992904b 0xb8a4e0c0cb13a5)))) (q (q (q (w 0x2a7c17149c5957a 0x26de06589b6938f 0x28aa4ddc9bb05c5 0x32c56249c98196) (w 0x88e11182e293a7 0xaa24ecc0cb177d 0x32c1ac42a98196 0x162c0ee43598b16)) (q (w 0xaae15582e283bb 0xb8a4facaaf05c5 0x32c12749ff954a 0x5060a082e2849f) (w 0xf92141c0cb0505 0x25b21f2c0cb0b16 0x32c017458b8196 0x25b60658b12805f))) (q (q (w 0x6d20fac0cb03e9 0x32c28441b58196 0xb8e18682e28197 0x21c2186cd710ecd) (w 0x21ec46040c38186 0x2836385873e8a13 0x176250ac5a50bee 0x1d243c84a218b4e)) (q (w 0x1cd42918d048f23 0x229424488b09457 0x2184408885e945b 0x1f644998586945f) (w 0x9c43304a318fc2 0x310a51dc58d0c5a 0x74c41a4a498a82 0x217c6f08838906b))))))) (q (q (q (q (q (q (w 0xffc1ea4a4f90c2 0x294e269862687ab 0x2d2a52ccde11075 0x20d46804a5b8e56) (w 0x21d452c887694cb 0x1ef40c787de94b3 0x29b613b89b294d3 0x189c538c18f0f99)) (q (w 0x1204269884314f7 0x18144284a7d8f56 0x2a0e0cf860494ff 0x20ec547cbb71095) (w 0x2a6662083331523 0x2a6254fc4db0c4d 0x12943c48843033e 0x210c0cf8a7f0f56))) (q (q (w 0x1eac24084a50f12 0x2a66274860294ff 0x2142552c84f0f56 0x2a3a552caa50666) (w 0x210c552883b0346 0x29fe3d58c4114fe 0x2262048c3730121 0x2984515855b0436)) (q (w 0x1af439a8709108e 0x226641e88451362 0x21241c784810f82 0xde42298b7a951f) (w 0x1d842b18091151e 0x134c26d84e709c6 0x1204541862710a2 0x67c07f8a7f1072)))) (q (q (q (w 0x303a547c7ab1086 0x1cac2648a61081a 0x212c1ff8371077e 0x134c26d84e31082) (w 0x2a0c31387c113ee 0x120441e88450e1a 0x173c3d58843033e 0x67e5478bcf0792)) (q (w 0x2262264ca710a31 0x212453887c107fe 0x138c42587610ac6 0x214453e84c909b6) (w 0x213c38586e11532 0x1e2448a84a50792 0x29fc41c8843033e 0xe20cfc7ab0902))) (q (q (w 0x25cc5268b73186e 0xe65bd84530af2 0x2f440968cbf0e9d 0xe40ea85c90f9a) (w 0x257c5bd84530eaa 0x21042698aad0ec6 0x20e424087ab09b6 0xe6425819f0666)) (q (w 0xed42ad857f0e91 0x2cf41ba875514c2 0x1cd4384884912be 0xbac1ea874888a7) (w 0x212c229884f0df6 0x211428e80391076 0x67c240883d0fda 0x136c42084e309a6))))) (q (q (q (q (w 0x1c2c37040398f56 0x1eac5388039033f 0x1eac2408a7a8073 0x1f3201cc8430072) (w 0x1812229c1270e9e 0x1eac240884314e2 0x212a01cc03910a2 0x266c38644c98736)) (q (w 0x2b222bfc41b0af3 0x1726240884f12b2 0x1d560718cbf0bf5 0x5ec2e483e1179d) (w 0xcc419a88510146 0x321c5f78449067a 0x1d545298039029a 0x210c2408789032a))) (q (q (w 0x2142051c039029a 0x212419e84c98992 0x28c01c84a5109e 0x214416a8ac88eab) (w 0x2e41d7833d0236 0x2fbc22484330956 0x189c2fd84d3018a 0xe40a688430902)) (q (w 0x20ea255c84f01c6 0xe4255819b0662 0x12ae3aa80a31086 0x1d3421983e112f1) (w 0x12a42538ac109ea 0x28c3aa84ab17a2 0x189a051c039029a 0xcc441d819b13d2)))) (q (q (q (w 0x12ae42180390902 0x185c09e804b18ad 0x2db431383910826 0x1b642bf80d701ba) (w 0x12ac3e647558e5e 0x28e3e680a31082 0x2142046c0350119 0x213c01c83470d32)) (q (w 0x12ae41d870b0e7e 0x152c2b8827102ad 0x212c2a6893f0736 0x20f43f688450bea) (w 0x139427085d703ee 0xd1c4288c7b1592 0xe4240883b0956 0x1cfc399884f1086))) (q (q (w 0x55e38689f70e16 0x1a7442585810ff5 0xf543fd44ab8e16 0x175c17585a91096) (w 0x20f43f688450bba 0x2474399869d109e 0x66c38586e10902 0x247425588430f9a)) (q (w 0x1c2c37081570336 0x20e43e688430902 0x5dc04140a38146 0x1eac538884282af) (w 0x20ec19f8c3682ef 0x20ea1eac17716ba 0xf5404544ab96ba 0xd9441d454b830e)))))) (q (q (q (q (q (w 0x1536040818716ba 0x152c2a683d50105 0x2fdc25543d5830e 0x152e1ea817700ce) (w 0x20a119c233069d 0x12ac0c38309186e 0x12aa1a7c54b07aa 0xd3c01a817717b2)) (q (w 0x140c42141779872 0x1d3a1a7c1770f12 0x17c443d43d5824e 0x140e24486268957) (w 0x23b22a5c9370e69 0x28046b3454d825a 0x16a62a585388b03 0x1cac38087b31695))) (q (q (w 0xb5c16e865f0c4a 0xbec429470185f6 0xb8417d472b941e 0x15ce2b985f88ec3) (w 0x27723d9c3fb0a2d 0xb4092489994be 0xc3c005491d9126 0x63c35b495f8612)) (q (w 0x66400746b7931a 0x12243054973931a 0x2f241d7847692f3 0x38443ec43af810a) (w 0x1ed40c788a4941f 0x6040bf85fc8f6b 0x1b0c05388a0949b 0x2a7228fc51f083e)))) (q (q (q (w 0x2b042958865179e 0xde431b8429099a 0x14ac21486431582 0x195c5ee884a8d87) (w 0xc0c4278847030a 0x120406285a5069e 0x1f3409388650ea2 0x294e214847f099a)) (q (w 0x294c4288d0f06a5 0x13343d581270f9a 0x11fc062834f17de 0x1d4442184810852) (w 0x314542447f8a3e 0x194c3e6834f030a 0x213424085190dc2 0x1b0c0938151101e))) (q (q (w 0x134c28f8429069e 0xe2c40746c39086 0x1b0c266847f02a2 0x2a1223fc4290a3e) (w 0x14ac23f46c38852 0x1594515884688ff 0x214440e88491982 0xefc01c84f5190e)) (q (w 0x156c10d83ba94a7 0x20e44238a611456 0xe41bc844917de 0x134c42485650962) (w 0x26c435e871d0e0a 0x189c1e884e107fe 0x210c240834f0f82 0x156a52fc83d108a))))) (q (q (q (q (w 0x211c5308a2b16d2 0x212c35e85651092 0x20f4422838f1362 0x297c425455b9092) (w 0x1c143e083d10ab6 0x210431384e10e3a 0xd3c24088430e76 0x103c22288268ab7)) (q (w 0x1ab420a83ac8d7b 0xffc53086bd09da 0xe40ae883d108a 0xd3c3e0862707a2) (w 0x1c344fb88430902 0x156c5e780e30b9e 0x156e1cc8c66875b 0x204a1d6c3ad1095))) (q (q (w 0x16542eb829b07de 0x156c2768c7b1592 0x21144238a610d7a 0xe40ae883d0fda) (w 0xd3c3e0862707a2 0x1be448788430902 0x1c744d3870d13ee 0x62409c849109e)) (q (w 0xd1c01c4019882a 0x2104421873b10a2 0x1b9252fc34f0902 0x33e43c44a718eaa) (w 0x20ec53880e3122a 0x1a7442787cd14be 0x1c3438583ad1336 0x1fb442284811082)))) (q (q (q (w 0x297e421834f107a 0x186448d839909d9 0x20f442285c912b2 0x1c34487803902ba) (w 0x210c31387c107a2 0x1726427834f0902 0x18663b184031095 0x245405185c90362)) (q (w 0xeb452f84b10072 0xd3c24088430f82 0x172440980e28b93 0xeb61d68a5f0962) (w 0x111421e8a610b25 0x57441e884509da 0x12c41d680390792 0xd3c24088430c4e))) (q (q (w 0x212a0aec70d13ee 0x12043e0815d07fe 0x28a0aec843069e 0xeb40488039035a) (w 0xd3c24087c10c32 0x12cc36340919086 0x255c20084d513ee 0x29843e086270e1a)) (q (w 0x21241a7883d108a 0x173c1e4881d1982 0x330453089568147 0x100640e83b51092) (w 0x158c4248cc11455 0xfe420083ed108e 0x1204051876300d2 0x13ec0ae88410122))))))))) (q (q (q (q (q (q (q (q (w 0xeb440e88510072 0xd3c24087c11086 0xe4428833d1086 0x17bc52983ac8073) (w 0xd3c01c873b1082 0xe642588430902 0x2460a3814b0fdd 0x22fa051cd9f1085)) (q (w 0xb841ad415d8cea 0xfb663c872e875b 0x73a200ca0d14cd 0x28aa259c3ad12fa) (w 0xb540b744ed8aca 0x13ee1fc871882df 0x26322b1c0f30f1d 0x7c24745c983fa))) (q (q (w 0x10da247c69b1b72 0x10c230cc0730b82 0xf142f389710b7a 0x14fc0eb46c787ee) (w 0x251c2268c070bd2 0x12041bd86c707f2 0x1c344cd846908da 0x1b1e3ea840d0fbe)) (q (w 0x10cc45781e90fcd 0x1d6c05483f913da 0x23f44bf41e993ba 0xfdc1e289711266) (w 0x11b4240837b03d2 0x1f7c386899b08d2 0xc1c36389dd0a56 0x3143ec85df0fca)))) (q (q (q (w 0x3ac3ea8021081a 0x11a20f4c0a91b72 0x3054247846d8af2 0x2a420680c503d2) (w 0x122423641e98faa 0x1f64247c7d50fca 0x1f9454682f68af3 0x32843e887e10c52)) (q (w 0x3bc0108a1f0fb2 0x7a42388375089a 0x1f4444a87e085ef 0x22bc16288328d8f) (w 0x14ac6208a970fce 0x274401087d1009e 0x1f641e284350fc2 0xbdc0778021143e))) (q (q (w 0x2a423889d10d36 0xba4127478f83d2 0x1f6c3ad87df19be 0x32843e887c70fa6) (w 0x1f840778a1f0fb2 0x7a462080210d8e 0xba64a383f6849f 0x11d417b878f049e)) (q (w 0x197438c41e983d2 0x230445c88bb10e2 0x112c3148b7b009e 0x101c2048c41089a) (w 0x841fb83f9128e 0x307a127c47113a2 0x17ac59682cb007e 0xbbc3bd85e71936))))) (q (q (q (q (w 0x24e416a80750eae 0x3bc23881e9032e 0x31046b280210cee 0x7a4010824f07ee) (w 0xb2e0108d64849f 0x1d2217bc13f097d 0x310433b82cb032e 0x65e0f480ef0042)) (q (w 0x330a165c2f71215 0x19fc0c98c410ff2 0x7a401080a90fee 0xb54077847113a2) (w 0x29042b28dc88327 0x352c67389fb0bea 0x1a7c32989a7030a 0x167c2d2835b0d3a))) (q (q (w 0x261c31442f79066 0xcac16a82f70706 0x81c18c42f78a56 0x81e54488f1010e) (w 0xbdc43782cb10a5 0x287c1958021081a 0xed401083f1040e 0x31402b8055078a)) (q (w 0x3bc23881e90152 0x93c0c98197058a 0x64e127819300b2 0x22dc3ca8b2f0e51) (w 0x2dec45f88711176 0x261c4b8844b009e 0x65e4e880210dae 0x22ec3ca82ef0ff1)))) (q (q (q (w 0x8402788bf10e2 0x17ac2cd819c840f 0x2aac3a7419d8bce 0xde40ce8206858b) (w 0x31044e881970846 0x2a41e083c5143e 0x93c07784710042 0x27440c98d750326)) (q (w 0x1fe20c9c0a908e2 0x3ac6ba86b305aa 0x308423441978152 0x7c223870d1336) (w 0x314620819701ee 0x64c0548027081a 0x287c075898c81ef 0x2a401380f70336))) (q (q (w 0x3de0c981e90042 0x27741fb840902b1 0x841e280e50296 0x13c0f3887081cb) (w 0x31041fb862907f2 0x277402f817b00ae 0x8456d81870006 0x15402b817a832f)) (q (w 0x113c226819680af 0x2e4c519843106ea 0xcec16140e581ca 0xf540bd41979882) (w 0xb140cb81ad00be 0x28cc218844f0c32 0x3dc60a80e5018a 0x81e05481e90326)))))) (q (q (q (q (q (w 0xf1417480cb1881 0x8402780c2849f 0x672162cc410006 0x13dc16284a9060e) (w 0x93c0a58727099e 0x305407280c5084e 0x64c054861903d2 0x67607b8207078a)) (q (w 0x112c127cb7f0e9d 0x394062819d0866 0x3dc10383c503d2 0xfb207bc1930152) (w 0x64e223837b081a 0x3de07b8475018a 0x1dd20cec1ad1805 0x7a63b187731bc2))) (q (q (w 0x1f343ef8de10fb9 0xa52103c1e900ea 0x2614568822103aa 0x354438c877c83ab) (w 0x1d243e8429580ea 0xa5614a8de2858b 0x27746208677058a 0xbde1d588ea858b)) (q (w 0xc66438896d10f9 0xeae24485d50edd 0xc641d589950ef5 0x1cbc367846910ae) (w 0x62a18cc9dd01c6 0x112c03543ab80d6 0xefc03545d586ee 0x25ac2bb406b899e)))) (q (q (q (w 0xe9c09283311502 0x13dc27a83f70752 0x10cc03584c1178e 0x18bc31a406b8baa) (w 0xcc41328a07068e 0x2fc084810b0866 0xd142e641098152 0x120409283131126)) (q (w 0x1cbc2cf86cf08d2 0xfdc50389ed0866 0x42403584c7029a 0x3144ee818b1132) (w 0xc07c80e3081a 0x3f4012852b003a 0x1ae0c380f70152 0x42666a84890f95))) (q (q (w 0x1b3c3418469057e 0x18a416a872f0b1a 0x1124227844d024a 0xe9e20689470812) (w 0x15de092891d11e1 0x11b230cc449089e 0x3142bb846d8902 0x740c380e3081a)) (q (w 0x197605480fd01f2 0x81600382050085 0xde432e80bd0216 0xefc44882350c32) (w 0xe9c1fb80850116 0x3140c3817700d6 0x7400180f901c6 0x310405480fd004a))))) (q (q (q (q (w 0x2f4102406b81ee 0xefc448823506f2 0x251c1fb80850116 0x94001844f0216) (w 0x8d42bb40bd803a 0x562102c0850116 0xfc420483a708a6 0x11b410243a79882)) (q (w 0x103406280bd074e 0x3f400e80f901c6 0x2f603580f70152 0xcac08c8e490165) (w 0x301424480c28167 0x2b7c3e140b38166 0x2b44247848906a2 0x2dec2d28529105e))) (q (q (w 0x1ccc1188c410166 0x1634316862b0e16 0x103439786cf08d2 0x70c43f40b381c6) (w 0x17145db850f10ee 0x1d3a061c70b0e26 0x1e5c06187e113de 0x166c29f85ab15a2)) (q (w 0x179c2f585a50c22 0x1c4c36784690166 0x13041df870b0e5e 0x38c20683f7098e) (w 0x2582059cc410006 0x18a4093824f091e 0x1024226844b02b2 0x6b405983f1128e)))) (q (q (q (w 0x2f40d9810f021a 0x7407c840d018a 0x3dc05480fd004a 0x93c65440b380d6) (w 0x5a426181b91712 0x6bc27b82c4817b 0x32c43d87d88187 0x30c0dc84ff0666)) (q (w 0x564267837309a6 0xfe41f889ed017a 0x32c2bc40bd9882 0x5a619989530187) (w 0x1f840eb84030fb1 0x17e20ebc7df0eb6 0x1c2c2b284e90e7e 0x1dd4201877d040b))) (q (q (w 0x354a04ec09d0806 0x354404e8de30e36 0x14fc0b481d71486 0x103421383790086) (w 0x179c061409d9882 0x6e404e861103aa 0x2766208003081a 0x2dec3088953091d)) (q (w 0x1f6420187190fce 0x10343ef875b0fc2 0x1594155877c8187 0x35442c28ccf0ef6) (w 0x17ec389848900ea 0xde4021853f0e16 0x31045218677084e 0x179c6ab85fa8087))))))) (q (q (q (q (q (q (w 0x30c52180430c22 0xefc04e81af0cee 0x2f41fb84c70982 0x38c062810f021a) (w 0x2a407e802501f2 0x2cc03580f71882 0x17542c08c04813b 0x131c3168ab703aa)) (q (w 0x112c127858d0c52 0x18441ba8449089e 0x2f662086770866 0xfc402184810bf5) (w 0x310452184c70982 0xb144a883188087 0xfdc1fc840b0752 0x38c20683790086))) (q (q (w 0xf8c1274043884e 0x2f402183bf07ee 0x18bc13240438006 0x122415f877b05aa) (w 0x1d42348b170902 0x16343678683156e 0x103452180430e5e 0x27a021cc4101c6)) (q (w 0x14fc51882ab0ab2 0x178438984d30902 0x123c38a887b0f82 0x329438c87e70e16) (w 0x1f843ec875b0806 0x1f343ef87dd03c6 0x1ac059809d0086 0x3e420680c51882)))) (q (q (q (w 0x3dc05480fd004a 0x10e4f683f6804b 0xeaa035c90d10f9 0x424160409d830e) (w 0x1b3c3418469134a 0x1d0c397858d04d6 0x38c3148c410a56 0x10c421b844d06ea)) (q (w 0x103406280251726 0x5ea012c0f70152 0x14fc04f40b3835e 0x178429181e30fca) (w 0x24cc65287dd0c9e 0x1f7c3ad87d90fc2 0xedc3bd409f8f9a 0x148c524853f104e))) (q (q (w 0x1be403a877503d2 0x78c4c881e30e1a 0x23e455b858d0d06 0x27e04f80bd9aa2) (w 0xba4620870b0e26 0x11c407b840d018a 0x94214842108ea 0x31405e8c408187)) (q (w 0x9f205ec471081a 0x2b5c023829d0132 0x443a788270b32 0x1fbc1a7884914c2) (w 0x1c344fb87ed107a 0x2f204cc71d0e0a 0x2f6012842901ee 0x1fcc2918ad714d9))))) (q (q (q (q (w 0x335207cc6eb0d5e 0x16943cc85e705ce 0xb042cb82d503c6 0x14fc52782771956) (w 0x3e400e80ed0766 0x27dc38281d51882 0x1c7404c86830df2 0x2f44a3858d0e1a)) (q (w 0x11c4054840d018a 0xde426383b508ea 0x30c1e28421077e 0x266012842901ee) (w 0x9dc10689850f9d 0x27dc38285990ac2 0x1f74386871d13ae 0x131c04c87cd0fbe))) (q (q (w 0x103421480c3076a 0x26601280f70152 0x2f65ff81c30fcd 0xfe46208ca50b11) (w 0x30e3f083f705d2 0x136c07cc3470f49 0x150406183b50972 0x20cc3f289bf02ce)) (q (w 0x1c4c29587d7081a 0x1cbc36c870b0e66 0x1f7c3ee87e1017a 0x30e0f18c40817b) (w 0x2f4084c26b0582 0x1a0c3ec8475018a 0x2643e687dd0b1a 0x2f6012842301ee)))) (q (q (q (w 0x1f3406281090b3d 0x1a0c29580bd0b4a 0x2f607b87dd0b1a 0x14fc16a85e90fc9) (w 0x78c6f082bf1492 0x1f8405e89871882 0x1f7c23880a9018a 0x1c3437c858d0d06)) (q (w 0x26407b87cd0fba 0xb2c41c40bd804a 0x6743d841099082 0x15c021410f8586) (w 0x17f43b54043833a 0x10c55587b50976 0x15e0878187069e 0x18a449685410ce9))) (q (q (w 0x216c527886316f6 0xd3c2fe885910be 0x1be402b8127030a 0x1cbc386862b0db2) (w 0x31400180f51882 0x261c1c180bd081a 0x112c22783770152 0x26423884750dae)) (q (w 0x2f7a02bc0f7004a 0x1fcc291870d04ee 0xd920b3c6eb0d5e 0x20434181699322) (w 0x31040f1817b0b1a 0x24bc68b8889143e 0xd3c04e816701da 0x2f420680c5030e)))))) (q (q (q (q (q (w 0xf1c07b844b089e 0x11c423a86d706ee 0x2a402b815b004a 0x99c51f40818132) (w 0x2dec3148d4b0f82 0xfdc1fc874f136e 0x1fba04ec0c501da 0xf1c040809d02ce)) (q (w 0xe0c05e840d00ae 0x112c1bb80a9130e 0x26423884750dae 0x75202bc0f7004a) (w 0x2a4062874f024e 0x20602b80f7017a 0x3b44448331143d 0x1adc19881fc813b))) (q (q (w 0x2f4040809d131a 0x20602b80250152 0x35e204ec1490085 0x2e143de873f14ce) (w 0x1ed44f5861d125a 0x61c6948333013a 0x27639786d90e16 0x1d3c09380591309)) (q (w 0x146c5bd89ea82b7 0x277c0ad83f707f2 0x56e3a7870b0dc2 0xafc29f85e90619) (w 0x2c5c0f4810d035e 0x56c0ce8043156e 0x2743a7812700ea 0x163438686830df2)))) (q (q (q (w 0x20400180f51882 0xddc227844b00ae 0x103406286d7130e 0x11d423880f70152) (w 0x10e05e80250132 0x1e43b48b17139d 0x1046208ab700ea 0x1d3c34180578636)) (q (w 0x5240ce80818b1a 0xc07a80bd018a 0x27602180a901ee 0x2eac2cd8b7b0231) (w 0xdc04280870366 0xf0402c805506f2 0x166040894705d2 0x108c05e80c5013a))) (q (q (w 0x3d401284750086 0x27605480f70006 0xa5202cc42300b1 0x2a1c43c410d8cee) (w 0xcf4086892b10e2 0x36c2086cc410662 0x41c02c810d128e 0x11d4062809d020a)) (q (w 0x940218423017a 0x2a407b800301ea 0x6b46d186c880b3 0x2764a382e900be) (w 0x18a208cc423021a 0xba4040415b8b76 0x16408c84fd0782 0x108c05e8099018a))))) (q (q (q (q (w 0x3d401284750086 0x16605480f70006 0x1d3c555809d032d 0x41c6d840818846) (w 0x310408782c3020a 0x1d3c31581271556 0x65a04ec0c50e5e 0x164040809d128e)) (q (w 0x108c05e8099018a 0x3d401284750086 0x16605480f70006 0x1d743ba81b50ef9) (w 0x2063b287690ee2 0xd1c6208d5100ea 0x251c04ec9dd0316 0x940218423017a))) (q (q (w 0x41607b8059069e 0xf0402a8da306f1 0x41404e805585d2 0x11d40218423017a) (w 0x2a400180f5004a 0x3dc02c834f030e 0x2774198818a813b 0x1564a38054820b)) (q (w 0x61c02a81050139 0x2a400180f500b2 0x10c211847501ee 0x3b40c84059804a) (w 0x3140cb409d92e6 0x2f402c809d0132 0x3a082c0a9004a 0x5cc15f400f9802)))) (q (q (q (w 0x78c3b487570582 0x1a0c0238ab700ea 0x310447c858d0e9e 0xc6c007801101da) (w 0x2a4062809d020a 0x10c02c80bd01ee 0x27a425c400f804a 0x27642088430212)) (q (w 0xc7414d88550501 0x252c16082bf0dea 0x49c023809d03c6 0x1d3c36c866f0d06) (w 0x44206872f0b1a 0xd8c3148790813b 0x914195826b0b36 0x49c25f8184820b))) (q (q (w 0x22a4165885f020a 0xf6c0438245013a 0xf1c620837307c2 0x3b44978231076a) (w 0x3dc20680c5003a 0x16405e809908e2 0x10c211800f128e 0x24d43f9409d804a)) (q (w 0x1ffc3a78925024e 0x26405480c5013a 0x2760218059017a 0x167c5eb83471535) (w 0x3d409886b70aaa 0x22400e820319ca 0xf1c1b983e107b6 0x11c407b80a907ee)))))))) (q (q (q (q (q (q (w 0x14ac05e809908ea 0x108c007894700b2 0x2740c380250086 0x1f444fc87f8801f) (w 0xefc218401d8fc2 0x94c5b0402586ee 0x1dbc45b885b1176 0x21ec33788431172)) (q (w 0xfb453a80438b1a 0x16c10e8cf080b3 0xcc44ee805f0133 0x26204ec149030e) (w 0x52402f81ad0662 0x524193805a8133 0x41646987d0817b 0x1941bc810d1316))) (q (q (w 0x14ac2bd8331017a 0x181c04e8a930132 0x14ac4938b0b0af6 0x11dc1c283f307ea) (w 0x78c4084099801e 0x2763f786af0dd6 0x28bc1218abf1981 0x1c4c062809e817b)) (q (w 0x27e62080990e16 0x22401a86dd1a85 0x17c54981ad1b62 0x2741f9809f020f) (w 0x310423b837b0132 0x41a04fc00f1616 0xdec04c809d07e6 0x3c5858c4108ee)))) (q (q (q (w 0x277433b89c0820f 0xf5c24d8aac8213 0x2d2420885410a86 0x334449d8b170f96) (w 0x5244c2820d0e2a 0x81c07f852f0212 0x1c2c22f8a9313ba 0x1c3437c872f12f6)) (q (w 0x2c2c23b837b013a 0x264062867706d6 0x41c04f800f1882 0x1f340f180bc813b) (w 0x1dd204fcca50fba 0xd3c0f180751022 0x18ac04f88f90586 0x19bc38689810e5e))) (q (q (w 0x41c04e83310b1a 0x11dc620837b0132 0x11da04cc00f018a 0x18603083850946) (w 0xb0413b8def10b5 0x23e4161834f03c6 0x1c344c0872f0c56 0x1f3c0f18abe813b)) (q (w 0x260404e87dd0f9a 0x8404c409d8e1a 0x3f407a800f00c2 0x88a04cc0210006) (w 0x840598331013a 0x19603280611882 0x52404e852b0341 0x127c1e082e900ca))))) (q (q (q (q (w 0x11cc08584a5122a 0x3c62080610132 0xc07a80fd018a 0x169c17b40618042) (w 0x2a4a032c5d90bba 0x9dc0f04099979e 0x27e06982f8813b 0x33ea059c54d10b5)) (q (w 0x100417d8749088a 0x11bc4da40bd987a 0x3f606f83ec81eb 0x221c1b683671449) (w 0x41e411870d0df2 0x1d22084c4d90c29 0x221443587d30336 0x41e083883d0042))) (q (q (w 0x14f4083823f1045 0xdb41b3870d0df2 0x6cc5e94107910e 0x230419988708217) (w 0x43e54a8956821b 0x1e543ec80cd0e9d 0x133c5ca81528233 0x59e2168ab482a7)) (q (w 0x189a05dc4250175 0x26240c241738932 0x65e04d84688323 0xb0467080471395) (w 0x41c4a486830e22 0x189c41588e4833b 0x1c2c370851d0e76 0x23041d888ba8373)))) (q (q (q (w 0x75643887d90ede 0x41c26b84d5163d 0x944125870e83d3 0x65446041fd8452) (w 0x1a7456542078fce 0x93e1aa82318e16 0x24e403c823f0339 0x201a0cec0df0b1a)) (q (w 0x5c5bc425387f2 0xfb424380470272 0x41c20a857f0e9e 0x14dc1c985d684cb) (w 0xaac6e4427d8a8e 0x16942cf429589a6 0xb161e483788587 0x1472165c16f05f5))) (q (q (w 0x267c0c242f98916 0x54435942bd857a 0xbec43c430d829e 0x171c11e87e88633) (w 0x14ac28a431d90c6 0x8940f982c886c7 0x1fa418c85c704e2 0x231c406874f112e)) (q (w 0x21e40c688630fc2 0x23c0108363020e 0x6360a3814f024e 0x53c431812711d9) (w 0x107a164c18d1096 0x227218cc0ab0a56 0x49c18c83638886 0xb240c6884b0fc2)))))) (q (q (q (q (q (w 0xb260c788ba831b 0x6341b3c7bf0fc2 0x7cc2a4418d828e 0x1a9c31687fb06b6) (w 0xb9c0ca811286d7 0x120425088e31176 0x65445d411389a6 0x44c028436d8fc2)) (q (w 0x16842d2845706f2 0x3a405387e10f3a 0x6342668ac11142 0x1142fd4051885e) (w 0x14444e818d098a 0x1c41fe40459096 0x8d46e04071820e 0x21461d81250402))) (q (q (w 0x1ddc0d680370116 0x27bc5e380b900e2 0x1d3c31583f90906 0x2034397887b0c4e) (w 0x2f4443184d3118e 0x1143f080df0fc2 0x6342668ac11176 0x212c028889d085e)) (q (w 0x21e401b89a8808b 0x2e40cc819b0eee 0x2f1c3ce88bb17a2 0x61c3f0836706da) (w 0x6342668ac1008a 0xd0c6e04045885e 0x6c40928309061e 0x3062038c0370172)))) (q (q (q (w 0x45438f8dc100ce 0x22e0d88309061e 0xcfc08ac71f06c9 0x2e401b80710116) (w 0xdb42fd40718362 0x17ea045c7e101be 0x1e7403887770332 0x6342668bc70116)) (q (w 0x22743f080df085e 0x1c602888571176 0xd9c56f8923039d 0x134c45d80710f7e) (w 0x218c217818d099a 0x22743f080df11c6 0x66c259407180a2 0x1f8445d807110f2))) (q (q (w 0x10bc0c684cd09a6 0x1464718051113a 0x10bc1468a150b41 0x114028407191ca) (w 0x215c31340459096 0x134c03882931176 0xa340c686cd099a 0x21e40fc842f008a)) (q (w 0x15ea022c0450042 0x11400286070a56 0x3102022c009085e 0x236446888c91bea) (w 0x13441da8051808a 0x1492038c18d015e 0x18e44688b490dfe 0x17e42fb856d0b5e))))) (q (q (w 0x20346e081ef0c06 0x3104385873f118e 0x1cd449b88d911ca 0x134c1998045065e) (w 0x1c41438289148e 0x8fc3a4408b815e 0x1c344c080df0582 0x22720f7c8790fc2)) (q (w 0x31040fc81ef14f2 0x4c4135808b10f2 0x2b0452380050012 0x2bc03882891096) (w 0x71831a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1728663),(12,846849518568709254457613541448),(13,7261360160768999016161786257309768),(14,9150449851747105243166),(15,16711606407),(16,1581239),(17,117660295028871),(18,963886332492996754),(19,963870935370252352),(21,106114147655786),(23,8295815047059457006203898740097056),(24,12282028065),(28,119309226369078),(29,75264635254997320633229446),(31,1121499123901980838),(33,56221765875492016145948704),(34,120406389178480),(39,136351723864161),(40,986390582841442378),(42,7822311287950268309643),(43,6288010021718148644468338418999318),(44,33566779872409104025497296987658387478),(46,14362001441),(48,869281049879920779),(50,931007081019790585770514645048),(53,708176663915698833779585720342),(56,120408536932464),(57,12550856818),(62,19948973277228446670471174),(64,623978000163614969031750311952),(70,62871263855899622390243468),(72,8080493645739030790198),(76,75263565316830445381550226),(77,2028471242300489109506482273075206),(78,517972784979566639),(79,11437526309087280939033),(81,9297978718315480530976),(82,102816619323506),(88,64987511238522682488291475),(89,6862706762157350182941),(93,64987621918987124745617555),(94,2535598340524442599377112110743584),(96,534854175943384603354314457224),(97,6912663591),(99,1139528917520367730),(101,56220806644775441016283158),(103,118211594346631),(113,14362787926),(114,64685316767195107609894945),(122,119311173214342),(123,14161469591),(124,139101173170204),(125,13577312604388663763017),(126,391858252256043039),(130,1116998272918224926),(131,67),(132,37783396411922195417399327),(133,1121502421899747473),(134,102812659482688),(135,7084067697090454093866),(137,4482949853371247936614731251703833),(138,7121271973750108201072),(139,837705268711514144),(140,684599923609698330),(154,563012631691485213),(160,76171477238713925323776114),(169,8117553791813754781834),(171,6493974576207804637320),(172,986403230916870298),(173,1139547609419546738),(174,1135043460169924701),(177,7084391982655930638369),(179,968384430870782066),(180,93698872256067711965380630),(181,1139531116342124698),(183,6751774074693939879962),(184,517249969361719402061063636216117371281442),(185,544988887400054809),(186,9150287690829002579996),(187,100065826226209),(188,66801121355898407064092818),(194,1288047087694594070),(196,7674534665130150518817),(197,10470162465),(198,120406926319728),(200,2176904969476343283734),(201,117661905772566),(203,3813563557349565451057300626683036591835922438),(206,2312410116030310727779912348074015),(207,353),(208,8338874179505261527154),(210,1116978477884399644),(211,7121285486747543805980),(212,968357486728060952),(218,20771479611373917140677596261455773727),(220,76170370064709454133919776),(225,563013732679901276),(226,113643491678320666228826199),(227,98416089710726),(228,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,12987052816778924843040),(234,138551351181408),(235,138548129628190),(237,247607957310063223079140941863),(238,1666451723256750181),(239,14942159963120948469778),(240,58827831918639),(242,105559962165281),(243,9150449795673220309025),(244,2515308503280075556285756197109812),(245,12215189671),(246,11275657350),(250,1382802750310584181911351040286974821047517218),(253,1139531114798833811),(254,307042075775556668590215520290),(258,563012083009724445),(259,138546786869273),(260,136905573990569),(261,3691708065215589379378009461702673),(271,12483657899),(272,11544125578),(273,74961555222845776997793906),(275,1414190210337841178),(277,76170370280882236046180384),(280,9150449851748313325600),(281,1135012671697354929),(284,1139547609687761010),(285,777520040665255826518918438959),(295,1116992767508471840),(297,13288218699),(298,960738189015586725192555298833),(299,968375087236694169),(300,106114147655827),(305,9150404799261445906479),(306,2332729673507765141238047370895382),(307,563003285842821152),(308,995415928333795526),(313,13577348635934797389889),(318,113652235457531251960594505),(319,36272091640008663909163026),(320,282270278373146871828672757766),(321,20771621605576233810990790559838642210),(322,100617462112370),(325,102816619585650),(326,100617327632498),(327,102816350888050),(328,837769598330101906),(329,1139547609016713330),(330,75263676024267002279108701),(331,9187347827004832751646),(337,1139531116678127770),(339,116560246309013),(340,1393959929221801902705929776795895486736629794),(341,1139547609688113266),(342,7969808679346279465096),(343,76472712537912401219207283),(344,120960977617035),(350,16926990841650492131721238),(353,124256760275058),(354,14228717645),(355,74960263567918360487796791),(356,61574866001949),(357,6751801097391215730714),(364,1393961290849851801629038911756614519897735200),(365,117657945587801),(369,1121515066619011186),(372,116561790156945),(376,842273747645841542),(377,106390084357094681826557981),(379,1135043459901522009),(380,12986944724889504055321),(381,4362534944),(382,9335038905077034336289),(383,990912328974811250),(384,66524815818777),(385,1139547610090717298),(386,7505387883296789250697935456788507),(389,1121515067424546930),(390,986391133134307440),(395,1116998273120780456),(396,986406526297202802),(398,7084387479604582277146),(413,287),(423,12214255649),(424,1117010367815032890),(425,12987070831177165439005),(428,981848498159411250),(429,175926222979104),(430,94908794393547346163941435),(431,1441187618644951072),(432,4612208489316584456224),(433,7895710896944671088666),(435,10469900321),(436,32040223946946570214768650),(437,8782565638935674193109216198475808),(438,7516463129),(439,203417369329699),(440,14794739153262386675778),(448,1468220762355195910),(461,563016481593237611),(463,118211527385238),(464,9150553451042148909206),(465,136903627563161),(470,1441218405574565920),(471,532377693172994132397702389900),(476,12765628834200420605963),(477,1486237360156401674),(478,7895909108658951888924),(486,1630361895557636173),(490,85214298890262),(495,8043464980325101428760),(498,65894352893423178737778710),(499,118210050842771),(500,517964540790104090),(502,47834259308566),(503,1711436585663029293),(512,68727060914268),(521,117269494288334069109948482),(523,2332724718724998253256490438705158),(524,282280555275775397087943393303),(525,12618090910408166268950),(526,282280555275775397087943393298),(527,1017933926738837618),(529,118211795902578),(531,120410819158130),(532,120410953375858),(534,118211661160562),(535,120410684416114),(538,981901281160478835),(545,391843406298734618),(547,1753174),(552,105556270645278),(554,106394622359732250525491232),(556,981847947531182163),(557,1116958682648010784),(558,73752592536779443454320793),(560,544992185666699294),(561,29319845736439718850330655),(563,1540279456911474758),(564,1540279456911474710),(565,1540279456911376406),(573,968389381894357081),(575,986406528108871734),(589,2434136767347830231678982132613144),(590,121510599147718),(597,4612212999513684181024),(598,126035128894307208792596511),(599,542278793642921171429886263318),(602,1441214007527989280),(603,12618090910408166268998),(606,1558296054712582170),(612,9297978734809967321142),(629,9297843626821280489496),(630,4612203994514123972650),(636,9335020892325443477618),(637,941321049181347888),(640,68727262158939),(641,544988887400505376),(642,29319845686869884500394006),(643,1121516168412733555),(644,1134975281992957984),(645,26599578080272879938953242),(646,1017933926738862194),(650,1017933924591100018),(651,1585320401323098192),(652,1585320401323098144),(653,1585320401323032608),(654,1585320401054597152),(655,8338914727845095194738),(656,1612413468081176614),(659,194621209395299),(661,227),(669,7261850414945949700073882244210730),(677,359),(678,517946396431867933),(679,891425031574052344718489354278),(680,12987016787981905428497),(681,13651725657998325841970),(685,13208332681419567013961),(689,981902928548782195),(695,13577366650333038387277),(697,1711436584052170797),(698,4103505916690493054526937070523963172245274690),(701,124258908258418),(703,517963990832963606),(705,1657386792527921232),(706,1657386792527921200),(707,1657386792527724592),(709,2398342468351354470426),(710,432),(712,4612203982968177778714),(718,134155586912370),(719,134155586650226),(720,134154512908402),(721,311),(724,57181517660198),(730,30239925518358),(731,13724936101522781667380),(732,1135043458425053248),(733,139104933027954),(734,136905641074802),(735,869295894763405457),(736,986405978688807027),(737,12987070831177367224352),(740,864771402066083873),(741,1135041810500321395),(744,64986551913254707258335368),(745,1441214007528063023),(747,1693419988130267224),(748,1693419988130267192),(749,1693419988130136120),(750,1693419987324829752),(751,100614307520609),(753,16643866729),(758,1414180314733232159),(761,864754355071877158),(762,208915598835820),(763,208915598835804),(764,208915598770268),(765,66194370657973198062354454),(766,4243016879570935824406),(767,108208048306936699987476518),(768,1116976276981882910),(769,68727597850716),(770,563003285641101341),(771,842271545871089778),(772,986406529451376754),(773,544997684231733304),(774,544999333096251417),(775,66524816015392),(777,118210990121095),(778,37783396411922745173213215),(779,14351864145614343323654),(781,14499438098204019736582),(783,14315123789751604543522),(784,14942159955973048975366),(785,15089733908562725388294),(786,15089887040847405711394),(787,53332488683552),(788,136905573990600),(789,3514655),(790,3547451),(792,16443482227),(794,9298276030114096889970),(795,986407080079990898),(796,14499591230488700059682),(798,3350805),(799,64473683330876377718920003313610309666),(800,118477903405421912725274630),(801,1017933926604423282),(803,2892057),(804,3514649),(806,3416349),(808,3547421),(809,3383583),(812,1121530462063755417),(813,37783101309053562094215200),(815,14794739135668052885538),(816,1414189110826254383),(817,3187043),(818,3187015),(819,120960977158283),(820,6863013036624933077107),(821,7785363769251503063155),(822,3481903),(823,3547439),(824,282280554095039643588122443794),(825,62476231120297846563851675032787419202),(828,1116998272986169441),(830,100617260548230),(833,3547447),(835,9298023790046486437952),(838,3350841),(839,3383611),(840,3416379),(841,9298276030116244635762),(842,2312442299146564760276648040136722),(843,30790016974870),(844,1711436585998639196),(845,80273610948638),(848,544983387359035417),(849,29319698112917294823981078),(850,29319845736440270149648410),(851,3547457),(852,14647165200672710262850),(853,11142090152090762821673),(854,14942313105852063088706),(855,80273610948710),(856,396364600662482975),(857,80273610948720),(858,15052993570294320398402),(861,1837515931799576582),(862,517967839459205205),(863,2089335797133173826439968242941962),(865,986406525961560178),(869,118761685672083),(871,3514711),(872,436899197472727065),(873,1819518574713471015),(874,3383643),(876,3514715),(879,544997684231667760),(882,103371201177185291808202822),(883,118207567044691),(884,117659959230487),(885,80273610948714),(887,1441220604597829680),(889,950361788171845811),(891,30226318708690562383929350),(892,3449191),(893,36574175444400737622622240),(894,2957639),(896,276899572657911084732245871725231149004963929179570208),(897,1139534964968824946),(898,3416427),(899,63779392602162),(900,3481963),(901,413),(902,420),(903,307042983687456028022492430370),(904,10551929453568162258970),(906,26391433527334),(907,11437499272096421175334),(908,563012083009585200),(909,563012083009781840),(910,416),(912,623997043512744963981675020438),(913,3416435),(914,118207567044679),(915,120409946300555),(917,9150449853955188408352),(919,428),(920,37782510941182860168790047),(922,424),(923,9664462897),(924,32438948806682),(925,563003285842886688),(926,3579060201952221806617),(928,124259646742642),(929,124259109585010),(930,8080637785666051260531),(932,4362469408),(933,12416630951),(934,986399382491603098),(935,17594266632214),(936,986407080079966322),(937,972895729294139506),(938,1349351631017203898130793459167348180023246879),(943,9003029041347177382002),(944,66524816007200),(956,124259378307186),(959,86447346507247450219020379),(962,1139531116342476954),(963,977399330801057994),(975,1441187618443493401),(979,1368201),(980,990912325082046578),(985,12987016787981905887309),(986,981870486713802783),(992,53332220182560),(996,98968060395688),(997,100062000963623),(1009,9298280528218313785459),(1012,3959767066),(1013,13651153627726985224245),(1015,819735405792378934),(1017,837749804301860922),(1019,864771402066083904),(1020,508942495779250208),(1025,1414162722278776874),(1027,13960265803),(1029,1950089428668301334),(1031,559615093345517799776568885302),(1032,517972787932479526),(1035,9298280510623979987059),(1037,1135006073687965820),(1039,8117553796211801292946),(1042,544999332492271641),(1043,63779392733266),(1044,1179744),(1045,76170370064718250629636177),(1046,2535600817311215543840439949131810),(1047,13873068541702501728352),(1048,9298280530967361290355),(1049,1139547610090455154),(1050,139104932520117),(1051,9187464955233519591538),(1055,9297807598024261525520),(1062,986407080079450226),(1067,136353804058713),(1074,1099002568590942322),(1085,53332488618016),(1088,1134973634403524720),(1089,10551974491763392094230),(1092,85772107784223),(1093,842274297670320242),(1094,13872496542762007986201),(1095,68727262249052),(1099,3959832602),(1103,1049459124130234482),(1104,986406526230118514),(1105,145657469730894100293893100078064612884498),(1111,1139547609419415666),(1118,436899197002973213),(1133,29319808829440772280672285),(1136,3579078226246335963158),(1139,436899196801646618),(1140,11806208971389213605905),(1142,63225878470682),(1143,20605488388512722794080815482061471776),(1145,9335038907827155951770),(1146,62871669612204502599942280),(1147,14832836817),(1149,36574175493948582075613232),(1151,292764214429433881),(1152,136347026006112),(1153,136349643227225),(1154,61579161247777),(1155,968365189417205895),(1156,136349643309145),(1158,708176663915671775896394014742),(1159,3449209),(1160,837722313356206107),(1161,1139547607271792754),(1162,119311441690777),(1163,11585393047879471718426),(1164,94907281256061970101428255),(1165,66527433523256),(1167,13872496542763753201752),(1168,981886980193509403),(1170,409860003831472150),(1171,68312278770055771986509938),(1172,123314123386405015691821122),(1173,9664208928),(1174,50583642456090),(1175,118211460284551),(1176,79171683098705),(1177,79171347423262),(1178,842257801975742578),(1179,3481959),(1180,35737886392352),(1182,76473745587107379573063794),(1183,544999334170386520),(1184,108208048433055081740124230),(1185,128107467563142),(1186,106390084321065885076029457),(1187,14228791441),(1188,3547423),(1189,11142297321521979711530),(1190,8043600154838469697559),(1191,981870488190722141),(1192,1139547610493419634),(1194,517946396431958042),(1195,58830449360938),(1197,9664208929),(1198,1020099166546597742856454406176),(1199,869296444452053131),(1201,869293695404580960),(1202,824242854582894678),(1203,2028404386284037923462673126735878),(1204,48384350666774),(1206,544988887064903712),(1207,1121523864994062489),(1210,12765561280206010277919),(1211,12885770273),(1212,4464621029226963460152),(1213,3514721),(1216,3449143),(1217,126037084298727963754733594),(1218,6899902032168378056819),(1219,1103501769634365555),(1221,1121520566325100658),(1223,139102919434394),(1225,1116992773347344434),(1227,26297162157928486757777430),(1228,16926990787607296603275286),(1229,3449175),(1230,2535600816101810032318700660989986),(1232,9150422813657874776121),(1233,139103053766856),(1234,1117010367546597430),(1235,3416445),(1237,1135043455740772441),(1238,1116998272918749241),(1239,2434136759790973803798492227059736),(1240,14315123807345938333762),(1241,481917599077490714),(1242,119311374540934),(1244,119859653066785),(1245,1017931725836279922),(1246,14020088509751939129436),(1249,3416411),(1250,1139547609419292786),(1251,8080281956762583310425),(1252,96723216019022085041291296),(1254,13208413754460270542886),(1256,118761685704839),(1257,58827831894042),(1258,12617969311018801094687),(1259,63228831621150),(1260,648574427944681504),(1261,7718330464),(1262,12886081569),(1263,981870487116439579),(1264,118211795427475),(1265,1711436585662947419),(1266,842274297670213779),(1267,3481969),(1269,138553096110173),(1271,102265051283483),(1272,136352327729185),(1273,68723839205408),(1274,986407080079573106),(1275,3449203),(1276,1116998272918429726),(1278,981884780365078567),(1279,968391028141899890),(1280,544971292731113504),(1281,837768498281513018),(1282,65289669010057027776749704),(1283,102266796662930),(1284,138548934467601),(1285,2170465435547780508135207559380998),(1286,381),(1287,85772107784222),(1288,1135043453391888414),(1289,1116998267818156087),(1291,13651153631026661179442),(1292,9298145413631751454874),(1293,1116976274834137143),(1294,1116998272918880313),(1295,12886147105),(1296,13872514559911175979064),(1297,98967590600734),(1298,13208332681418425950255),(1299,37783396492987538063376410),(1300,1616823056242884630),(1301,517973337956999210),(1302,1117012560395837527),(1303,837732757307605030),(1305,995415378779332754),(1306,11806479223652350353440),(1307,1121502421430042769),(1308,792356586586802898517442879520),(1309,517972784979550255),(1310,1139531116342493384),(1311,9150566928848098377817),(1312,8389501024),(1314,9664462895),(1315,990912328639144083),(1316,108203325485551235583762470),(1317,7583834144),(1318,4243016879570935881759),(1319,108205723864023092169228335),(1320,1414193508872806426),(1322,114857251004273410274369643),(1323,64987289796530653948436616),(1324,108205945224951976683896879),(1325,990463861641951598581708652594),(1326,139103053611165),(1328,100063276458038),(1329,9664208945),(1330,76473745406944700699820147),(1331,1711436585461702748),(1332,85769021300769),(1333,9298028294199628144764),(1334,4243233054552609906714),(1335,118761685852310),(1337,13577366650333239574576),(1338,13556654151),(1339,118211594215559),(1340,995413729243398294),(1345,563003285641076761),(1346,118211594076295),(1349,7084387452663326171179),(1352,864791187637526560),(1353,7969961829223346929810),(1354,105560834596928),(1355,563012080190742560),(1356,563016481593106461),(1359,436899197539844125),(1360,869289297358069856),(1361,1103450635766685788),(1366,12987016787981636993041),(1371,100065222246431),(1372,995408229403074696),(1373,27808651527870649867649046),(1375,11437499272096353927190),(1376,120410617782426),(1379,8043618185727237677083),(1380,563016481593032760),(1383,563003285842837578),(1384,102816283836554),(1385,1441220604597829664),(1386,14161502355),(1388,13356005721448725102666),(1389,12886179873),(1391,10551803340134145040406),(1394,12765709902292852490266),(1395,114852565094406983399596124),(1397,26296202859679909463449626),(1400,63229435666531),(1401,11879637126),(1404,35063091916325800731099158),(1407,11437373171306787553299),(1408,123615100291544634567647238),(1409,11806479223652350337056),(1410,563013732344275036),(1413,118761685926023),(1414,102262299713594),(1415,106114684551225),(1420,136905573728423),(1422,136903694811253),(1424,13208413754460270772294),(1425,105565598990369),(1429,94904624852840169098043423),(1431,16912326752),(1433,114859759342597481028821024),(1434,562985691509047338),(1436,1121530461929537689),(1437,986403780672577675),(1438,1139547609688015048),(1439,990912328102027403),(1440,842272097640358027),(1441,11437373169657520209951),(1442,121510599155912),(1444,100063074705447),(1448,837753100084658209),(1449,86441553801710807428620317),(1451,122407096840658888262115334),(1455,10551947467966604615705),(1456,91277847448039477437923375),(1458,122105197422654854925770786),(1461,871568124268244830591187165214),(1462,544988887132012576),(1463,102816485294234),(1464,111225640025577860217970735),(1469,139104597278924),(1472,563012083009732650),(1474,12765709898993713274909),(1479,37782289463144991374442527),(1481,981904030141407378),(1483,7932964726946336424000),(1485,972895730301067417),(1486,886401642377635721902182293551),(1487,65289410557456870878118033),(1488,4464621008333423632416),(1489,1139513522008572042),(1492,1396214294534086678),(1495,869287647553724561),(1496,63475173277808086433841299),(1499,62126769430560),(1502,118761684885527),(1505,235301998436383),(1506,111225787599529898595065903),(1507,121510733349021),(1511,136903762043084),(1512,136903761952921),(1515,1121523865061171353),(1527,990912328639144093),(1528,941338644052091025),(1529,11585420071676930310191),(1532,13355929156955920621615),(1538,11585672273262237646895),(1539,139104932790485),(1540,1139547609419579592),(1545,128107534418070),(1547,136349643120727),(1548,4482848325663525781442146834940040),(1550,544988887400505424),(1551,134704335896755),(1552,136353804386393),(1553,4239479217460481894408915371786376),(1557,106114147655710),(1559,105556404985886),(1560,1135022565288525917),(1562,6715317436811363737627),(1566,68727262290027),(1567,106114214731921),(1568,46),(1569,13208386729564038815782),(1571,4125806661722910743014263376384913609589063714),(1574,896344757853309730557782392874),(1576,1135043453861634153),(1578,15827824379233628250182),(1579,12765664862997775466522),(1581,1116991675178483832),(1582,12765664863547799822362),(1589,869283248499572764),(1590,12618117929806504124441),(1591,124806650757288),(1592,10551929459065653248025),(1594,117657945636953),(1602,123615100178952994481725446),(1606,139100771647600),(1614,114362766925959),(1618,79168125919262),(1619,968375087236694151),(1620,12953542686),(1621,11437499272096421175318),(1622,1121521114201645228),(1625,98967590600810),(1626,98967590625448),(1630,837732759723499571),(1631,963870386016215063),(1632,837769589873303595),(1634,98967590600800),(1635,3408064),(1639,9664544815),(1641,6442835985),(1642,1116992771199459367),(1644,136349106503727),(1648,11437373169657520111647),(1651,981886980864598043),(1655,109412398870107956040917039),(1657,11142342363015744405542),(1662,123315045737123898500644930),(1664,6863017558368784269427),(1665,123617129618052973334986786),(1667,1115127105272572548936901141727482352897179654),(1668,65289410679054060817121415),(1670,117570471193471488694116358),(1676,101711335661599),(1678,138548129792047),(1680,117570471175457090184601610),(1682,13872496542763753201720),(1683,138553095594014),(1684,8117432186374928293921),(1685,864787894874734625),(1686,9187577545777181294761),(1690,11437229051169768464411),(1694,487304290122605574901487157182466651111458),(1695,2028404388097315963414624241704978),(1698,4612231007314721300512),(1701,9298140900131283918875),(1704,9664593967),(1713,819734302857355287),(1715,105562780467247),(1717,8043622688235273388188),(1722,828762946549137542),(1724,981870488190181403),(1726,123314123386407213708361757),(1738,7674768860558251925640),(1746,66498483964537087903039633),(1748,66196547657538609962229900),(1750,136351925076011),(1752,7674566196924947456136),(1754,55616823422429918951276689),(1759,810742502202245148),(1760,98967590600816),(1761,33853022344527157685223464),(1763,62871558931740610635374731),(1764,1135026959979126877),(1765,5111711971772808855189187672096916),(1766,435803256654173686345596190750),(1775,6862891410292029530143),(1776,108203104088588605979025455),(1777,79171951124511),(1785,138548935098401),(1786,102262097961003),(1787,111230473072524620821037086),(1797,981883686357368922),(1800,85772108308513),(1802,9298275989428407902297),(1808,1121502421430018193),(1818,869295894763380881),(1819,981890832914423898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572782 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b42045c00915a1 0xed402880090512 0x19aa028c18d09a2 0x1c52057c0a9000a) (w 0x2ba098c1071a7e 0x1662057c04515aa 0x2bc425827715e2 0x103446c871d0e46)) (q (w 0x2be0228ad510c6 0x142098c1310fc1 0x7844314051815e 0x3104028884b04ee) (w 0x11643188d9008a 0x22a028c60311c5 0x1160388045031a 0x3702038c52311b1))) (q (q (w 0x27a045c30f0612 0x3143a7409f83c6 0x636353835a815f 0xb320f7c52b1279) (w 0x8443c828d1a32 0x7e607388bb0fc2 0x10fc316827f0641 0x170c1b086a50dda)) (q (w 0x218c14988e509b2 0x22b404785cf014a 0x66c14682b5008a 0x22ec3f0802110f2) (w 0x2963a98481085a 0xe84063810911c9 0x10b407880a511c6 0x66c1468045115a)))) (q (q (q (w 0x22ec3f0802110f2 0xe540f440a583f2 0xbbc446873d0bba 0x195c48788c711c6) (w 0x194c37085c30a32 0x31e0cd889d18e2 0x2a46568913059d 0x31c14982391066)) (q (w 0x170c26988e50f3e 0x194c34e86e10a32 0x29444e8c7518e2 0x21e40cd81f90f3a) (w 0x1144568021051a 0x3702052c8bb0fc2 0xc4c092830b006a 0x964130808c8153))) (q (q (w 0x2a45e88069080e 0x1efc1898e350172 0x63c43c879d0eee 0x61c0cd81950332) (w 0x29442588bb06c6 0x6bc08a408d8fc2 0xd1c47240a983a6 0x1c4432986e10b86)) (q (w 0x236c3df87770332 0x31c0548258818f 0x23442b88db0f7e 0x212c02288ad1176) (w 0x31e3f0889d014a 0x14642e1829d03d1 0xe4448786e10bb6 0x1a8c57586570ca6))))) (q (q (q (q (w 0x3c606f87110a16 0x1efc063830f04b1 0x22ec046885711b6 0x2944258045115a) (w 0x3c2063c7e1113a 0x231c43c8a1d0336 0x3c2084c8e31096 0x31c3ce819505ce)) (q (w 0x23447188570212 0x11445688c7113a 0x29442588bb0fc2 0xa741cc81e8811b) (w 0x176c2ee85190b86 0x195c329890f0dc2 0x31e0c286a3057a 0x3484362806f0809))) (q (q (w 0x41c26a84130d52 0x3c41cc891a81e3 0x22b4463880d0a3a 0x11e448a819f0792) (w 0x3343ce842d018a 0x22b445d88e3018e 0x212c3f088c7008a 0x22ea063c08d014a)) (q (w 0xd1c50e40f18c4e 0x253c26c80c711ca 0x22ec02288ad01e2 0x22c05440c7814a) (w 0x1ddc3df834304b2 0x6640c788790f3a 0x1f84063819b032a 0x3a423c408b9176)))) (q (q (q (w 0x22c24089090153 0x12f2045c08d085a 0x195420e89c30796 0x13640c28abb0a0a) (w 0x23940ca8493092e 0x29c07482930f3a 0x23c2408479018a 0x22ec3f088ad118e)) (q (w 0x114046842d08be 0x23fc43c408f8116 0x1b842e188e5068e 0x61447086530f7e) (w 0x2a2063c195019a 0x23c063879d094a 0x212c046842d0116 0x1f8402288ad014a))) (q (q (w 0x10b4058408b9176 0x23e0838a0a811b 0x1882000c1070001 0x41c31140a5820e) (w 0x3c60838574818f 0x1ab2084c10706e1 0x41c4d84115820e 0x6be08386b4833f)) (q (w 0x186a0f4c1070c2d 0x41c5ab41f9820e 0x8e6083882c846b 0x19ca13fc1071601) (w 0x41c35f4289820e 0xb3e0838c84859b 0x77a185c10719f9 0x41c69041df820e)))))) (q (q (q (q (q (w 0xd8e083896686c3 0x76a1b8c1071a19 0x41c6be41db820e 0xa0608382808707) (w 0x26721d0c10711dd 0x41c45143a7820e 0xec60838d068757 0x24a21d9c1070935)) (q (w 0x41c03e43b7820e 0xaa608382a880fb 0xb620b8c10702e1 0x41c0da42d9820e) (w 0x7d608381f4836b 0x1d521e0c1070825 0x129c0f74107820e 0x212c16f879d094a))) (q (q (w 0xb542f281ff1116 0x146437686a706b6 0xccc4a7820910f2 0x23942dd833d191a) (w 0x16320f7c73b0962 0x212c6208b491016 0x22c1988d7883ff 0x1d3a045c6b3008a)) (q (w 0x1843df8d790592 0xb26062808b0012 0xb2421483c51675 0x2282045c7e10116) (w 0x253c49642c9861a 0x189a1adc8ad1af2 0x253c1ad818f0dce 0xb2445d83310f7e)))) (q (q (q (w 0xcc43df408b8116 0x22c3f042c996be 0xd9c05786c30117 0x22c002800302aa) (w 0x2be3f08331024e 0x2a14206833106b5 0x22c07688bb0fc2 0x18ac16487e082ab)) (q (w 0x22b40aa879d0e5e 0x2ea20aac0211096 0x169437685a10d06 0xdb417381130a32) (w 0x1e743f088bb11c6 0x3b42698b450132 0x13345608481018a 0x10a442684d11142))) (q (q (w 0x22c00280af02aa 0x1bb2045c0211096 0x212c28c8a1b031a 0x3cc07684d30132) (w 0x10a445084cd1582 0x66c4268481008a 0xa2c07982d28133 0x44e0768a84815f)) (q (w 0x26409388ff0f3a 0x212c45d808b10f2 0x1f842148a77015e 0x2be1e284d08133) (w 0x10a404c830d0d66 0x241443c4099808a 0x17e20c6c8bb02ab 0x239426c8acf0aae))))) (q (q (q (q (w 0x14f446c824f02b6 0x31044d386f91692 0x1cc468871d0e1a 0x2644568879070a) (w 0xdec045818d1176 0x56e23e8479081a 0x21e4145c24f1881 0x56c24081ef00e6)) (q (w 0x63445d8099115a 0xdec29040998116 0x129413584770af6 0x260437c879d0582) (w 0x2d2438682df143a 0x21e44688c4103fe 0x26400780c50116 0x182045c0731096))) (q (q (w 0x222450740618012 0x56e0108a068133 0x310409380210639 0x9ac5db8bf283df) (w 0x7bc38e86910cfa 0x2b6c07b80730006 0x7be62080210296 0xb2600980d7018d)) (q (w 0xedc3b382e90326 0x21ec31383fb0806 0x134c26884270082 0xf143048447099e) (w 0x21e43e888730fea 0x64e01088710042 0x1c9c02f83a50109 0x277456d80e5128e)))) (q (q (q (w 0x840048193030e 0xf1426884270c12 0x287c4a38dc681cb 0x61c56d872712b6) (w 0x21c116821e8327 0xba402f83a500b6 0xb42169c3c5128e 0x75416a804f1632)) (q (w 0x298c33e8c1f1272 0x3940c980f70006 0xb4c26784f70042 0x1cc1e284d1084e) (w 0x8bc11b805a81cb 0xc33e8285069a 0x134407b80730042 0xfda072c0e5078a))) (q (q (w 0xc0728159071a 0x216a072c3c50c12 0xc0c02788b91366 0x31042bd826b09fe) (w 0xc1b983750a56 0x240a5881f024e 0x3de03980e503de 0x218c434865b10c1)) (q (w 0x12d4472419390a6 0x1a7439f85f710fe 0x9ac0c983210d1e 0x31042ce857b0b4a) (w 0x134c56d81270a56 0x3dc51e8009103e 0x1cc01081ef078a 0xc72072c0e50296))))))) (q (q (q (q (q (q (w 0x846208127176e 0x844e9887681ef 0x8462080f710a6 0x3de0108adb024e) (w 0x19a20c9c4ed10e9 0x2400184d1001e 0x3dc0eac0e5078a 0x3dc0a581d481ef)) (q (w 0x31044958d6681ef 0x13c41441d593ba 0x8be01081d483df 0x276c45b825111f5) (w 0x21c445d8b2f117e 0xe1407a8831009e 0x8411782e906f6 0x2cec21080031882))) (q (q (w 0x17040a883c5099e 0x7ba117c0e501ee 0x23cc174847d179e 0x2cec4c782a3001e) (w 0xf1400185c102a2 0x39607b822f01ca 0x3de42988ed1075 0x212c42185510ec5)) (q (w 0x23cc1cf83f683df 0x133c268844b001e 0x98c60b84ae845f 0x254406082378dd2) (w 0x112c4da8943074a 0x38c26784f709a2 0x28d446e42638e8a 0xa1646f884910ee)))) (q (q (q (w 0x2063bb80810eb5 0xe1447987271412 0x310402183f907ee 0x7bc00487450896) (w 0x134c268872f12f6 0x10e07283c5099e 0x275a151c0751421 0x276c4ec85231bc6)) (q (w 0x20fc3bd42d19882 0x5643c342a38546 0x310415187210fc6 0x1d1400784cf0896) (w 0xccc1e284d10012 0x75402182d1104e 0x134426784d3081a 0x26d424e4043878a))) (q (q (w 0x37c02b80588547 0x7bc43d89330e22 0x1634315897b0d06 0x10a407188290e5e) (w 0x134c2068c410086 0xf1426880e5099e 0x32944998df68087 0x334c0cc87e10fbe)) (q (w 0x15e38580810e26 0xd3c0c584f70662 0x133c0ea8c410086 0xfb2021c3c501ca) (w 0x17e446040598dd2 0x2b9c6024081965e 0xd9c53480f51062 0x268c04082e91be6))))) (q (q (q (q (w 0xc269844b178e 0x18b40578c41078a 0x10c385873f0b1a 0x16e2040c3c5099e) (w 0x2ae401e81b30462 0x87c0e8822d0112 0x3d441883eb00b6 0x268c0ac8a1905d2)) (q (w 0x204333844b178e 0x310407283c50006 0x5e202dc0af0086 0x20600481b312be) (w 0x214446b853b0a11 0x100430188dc82f3 0x1be42c6866f02f2 0x14447241798e1a))) (q (q (w 0x244c2820d02f2 0x20404c405189a6 0x3d4418805115b6 0x56410e89a307ee) (w 0x16c4c284cf0e4e 0x2400180af001e 0x10c62080e5078a 0xba41c2874480a3)) (q (w 0xf14004805106ea 0x36c450c40518086 0xe341d28373128e 0x109c17486090006) (w 0xf14021805109a2 0x38c0d6805880b7 0x394206805b09fe 0xe341b9837b099e)))) (q (q (q (w 0x109c17486090006 0xf14021805109a2 0x1b3c4d2846680b3 0xfb4397801d01be) (w 0x761bd80e3081a 0x98c00e81b3046d 0x18241c680e309a2 0x61c0608098803b)) (q (w 0x16427b8951003a 0xba41c68943074a 0x133c00784270546 0x10c028860909a2) (w 0x3941e280090006 0x29b43b2401d9882 0x310403a8ab70eea 0x38c6b180ca8087))) (q (q (w 0x49c07280430a3e 0x14ac00e81510296 0x1d2441d40439882 0x21c04281b3048a) (w 0xe341d286e901be 0x109c4a382e90e9e 0xc28f80e30342 0x14c09383c50012)) (q (w 0x740a8852b0086 0x159c1dd404381ca 0x31c5fc89570d82 0x21244258cc11072) (w 0x37c06b87ed14c2 0x245a028c71d0e0a 0x5442c6862d024e 0x14e62080e5003a)))))) (q (q (q (q (q (w 0x31c2a186bb1021 0x217c3f88a4f03c6 0x218202cca6d10c6 0x14c06a805911da) (w 0x1d3c37c801300a2 0x10425880430e1a 0x740a88c41024e 0x274c3e7404381ca)) (q (w 0x62a029c7df00a3 0x10341f6837b05d2 0x56c06f81a10e86 0x2428f8adb01c6) (w 0xd3c295814b078a 0x49c0a880530086 0x16e0728c41003a 0x17f43d6818f10b5))) (q (q (w 0x10c1a780e301be 0x394620812700a6 0x740a8805b0296 0x16413c82c08103) (w 0x217c430807903c6 0x1be42c686830bfa 0x20422f81810e1a 0x14c021834f00b6)) (q (w 0x49c62080e50082 0x7600e804382a2 0x310466087e91071 0x16621484cc80a7) (w 0x1a4a02dc9bb0a3d 0x29ac6f940818a56 0x21fc0cd88c0810f 0x81c3d187e7010e)))) (q (q (q (w 0x1df40cc88c0810f 0x2732043c7e7010e 0x2732057c60b0e4a 0x27d41bd80c51452) (w 0x152c62140c18ea2 0x39616a82fa8197 0x5c1c883d10135 0x1c4417c8627008e)) (q (w 0x18ac38586e1032a 0x1cbc36780d308d2 0x1c4c29a858481a7 0xc720acc70b0e2a) (w 0x134190415b93de 0xae43a7404d863e 0x89c2fc4179912e 0x25444e28c128343))) (q (q (w 0x7465458876835b 0x7563f3819b10fd 0x1682103c307023d 0x7d4515421d8b7a) (w 0x106c28883e883eb 0x214a0c0c18102fe 0xf0210fc86f027e 0x7e4320422d83d2)) (q (w 0x3b401682ac846f 0xa8e13b8a2684c7 0x1f92156cddf0f9d 0x1f7215cc7a1032a) (w 0xb9c0ca860108c2 0xa5c010834f0572 0x29341a74297832a 0x6a43c542b98042))))) (q (q (q (q (w 0x6a670882970662 0x173c30184df02e9 0xa5e71a8aa082eb 0x216c46081b51175) (w 0x20046208331068e 0xd3c45c87d9116a 0x16d20d4c1a90042 0x6a404c42d18f96)) (q (w 0xb4e0fc86b88353 0x7320d2c1a50f89 0x46a0e6c0ed00c2 0xc3c2e881cd02ae) (w 0x61c0d48261006a 0xcfc1a1881a8237 0x73608d834702af 0x136414b830912c5))) (q (q (w 0x46c0d481cd1c6e 0xc4c5648c5a839b 0x147c288836505aa 0xd0c0ab8c6f198a) (w 0x61c0e68347067e 0x73608d81a90042 0x5f43418b0f1955 0x316c34c8a270e8e)) (q (w 0x280c28f82770216 0xd0c615815718de 0xd3c0d48347067e 0x73408d81870042) (w 0x5f6206892c8217 0x316c0be82a30af5 0x4fc1b28c6f0626 0xb0c4f1417d9406)))) (q (q (q (w 0x1b54316873f14a2 0x4fc63789750db6 0x5f40ab42979406 0x30ac12c8e37140e) (w 0x42c1a3833f0686 0x841a78187039a 0x42e198811b0352 0x841a78a4d0a3d)) (q (w 0x15ea0becc6f1406 0x136415c8297081a 0x31bc662817d1c16 0x96450381571406) (w 0xcc41a3833f1856 0x46c085825f1882 0x3312085c021069e 0x46e6df8a23031e))) (q (q (w 0x182c3eb84810181 0x2a643ee81e3026a 0x2bc06282be8183 0x3043f040af83c6) (w 0x1e94156834f1882 0x1f941a2832f1be6 0xb5418783130236 0x42c3ec81a90042)) (q (w 0x2ac07488a08183 0x10a42d285a1140e 0x4d439f87d70bee 0x61c2df40ab8e16) (w 0x30fc51140c18182 0x6a2060c1a90182 0x4d6085811b187e 0x1eda0abca691171)))))))) (q (q (q (q (q (q (q (w 0x5fc47640b38166 0xd3c06080b3055a 0x4d4085832f0042 0x37cc0da88b88167) (w 0x2004010834f068a 0x3104060885b116a 0x30fc08d41358216 0x42c0d4813502fb)) (q (w 0xd744f541359176 0x100461e862d09a6 0xd146f981570b1a 0x5f40c787bf055a) (w 0x30408581a9026a 0xcbc0be40b38166 0x2ce08581a90166 0x1c7421484ad0f69))) (q (q (w 0x63c15681a50b42 0x2a6405540c19be6 0x1e943e787e509d2 0x10a445240ab8fb2) (w 0x1c7447689830b42 0x3043db885b025a 0x6a4010834f0156 0xacc15286591be6)) (q (w 0x6a405983090682 0x2ae059832d0216 0x23043be81990fcd 0x31042f780568167) (w 0x62c010834f0662 0xd1c0c540578156 0x15e05580570166 0x2ae0e481c70c69)))) (q (q (q (w 0xde400383891409 0x2772033c06900ce 0x15c50f80570312 0x30602b8a1e8167) (w 0x48c08e80bf00cd 0x3b44ee802d04c6 0x15c0c380b30182 0x22da033c05715b6)) (q (w 0xb46ca40b383ca 0x61c48a8adb13ba 0x15c50f806700ae 0x30602b89dc80cf) (w 0x15c060802d143d 0x3b45f8811c8217 0x2b6c50f810b030e 0x3b6033805713ba))) (q (q (w 0x2774076849f128d 0x19e02b8067143e 0x132a076c39b12ed 0x1722085c42b028e) (w 0x2b6c033810b167e 0x742e4410b80ae 0x4d602b80670247 0x2e45e38915173d)) (q (w 0x42c27a813501d2 0x15c4ee8adb143e 0x51c17e80868217 0x21e02b8adb0856) (w 0x48a09ac1d51181 0x21e02b8067010e 0xfe412287190319 0xde401b80850106))))) (q (q (q (q (w 0x17c1e18da912ee 0x277456d8a1f030e 0xdc52b412380ae 0x372a0abc4f5178e) (w 0x10ac0588157054a 0x61c09185c90172 0x277456d8a1f00ce 0x1722058c5ef00ae)) (q (w 0x21c058814b028e 0x19c02b8adb0216 0x224101803c810f 0xd418b403d810a) (w 0x23aa058c11f023a 0xd24005410b858e 0x15bc1b4411d8696 0x48e2a084950e36))) (q (q (w 0xb0414c81f1135d 0x168413582910d2e 0x68409189f10b7a 0x1c4c3418ae50a2e) (w 0x1b644bd8691134e 0x1cbc663870b0b1a 0x3bc26c8041069e 0x278409a80c5172e)) (q (w 0xfe427c842313fe 0x3fc4dc8b2315b6 0x21c405989470872 0x21c10f88730fea) (w 0x277450f88790fa2 0x13642c8404180ae 0x26e45918c07026a 0x1f44043821f10e2)))) (q (q (q (w 0x13c07b412380ae 0x21c410f80410246 0x251c04380670fa2 0x287c4ee8407122a) (w 0x3c058404180ae 0x169409a8a5d08ba 0x144424a8d25074e 0x1504385891b0e66)) (q (w 0x61c4f8804f13f2 0x2b6c50f80bf13ba 0x5540cd87c70fb6 0x2c7428040b18166) (w 0x19c0588c07026a 0x872058c0571372 0x3bc10340f78846 0x9ac07b88ed02ee))) (q (q (w 0x2b6c05f81870bda 0x287c6638691027e 0x79c62040f780ae 0x10405887d901ee) (w 0x101c2048947122a 0x287c4ee8b231372 0x1061fc808700ae 0x19f2058c00f08ed)) (q (w 0x10b423c40f78d96 0xb540f187170247 0x2e407b811f069e 0x3104033818701d2) (w 0x19f448c87d881ef 0x2d840bb80ef0bbe 0x17c0448977048a 0x1a0c62080f70b92)))))) (q (q (q (q (q (w 0x331c2c686910cde 0x1040608067030e 0x21c4dc8b2315b6 0x3de02b80b313e2) (w 0x29240bb81d904ad 0xb542d2859d1bc2 0x1be42a0860b123e 0x14ac620818d0e66)) (q (w 0x2cc385870d12ee 0x274c4bb411f80ae 0x27c4240811e8297 0x284208fc05701ee) (w 0x134c52e86d912ea 0x148c0bd872f104e 0x25dc05c842d015a 0x103407a80550b92))) (q (q (w 0x2cc1bc8069023e 0x128c56d8b231372 0x15c0c380f7093e 0x287c060808700ce) (w 0x18940d7405580ae 0x18a4551818c8183 0x25dc01b8a5d026a 0x2b6c50f81871b62)) (q (w 0x48a01bc4d313ba 0x19c01b85c901d2 0xde02b8a1f094a 0x2b6c2838a5d1061) (w 0xdc02b8a1f094a 0xde40568da4806f 0x3a405c89e108f2 0x261c1bd8940815b)))) (q (q (q (w 0x8ca07ac47908fa 0x44432c82b3023a 0x148c38686f901ea 0x36c40448977006a) (w 0x141c05685c900be 0x2cc4ee8adb00ce 0x61c01b8a1f094a 0x21c020805500ae)) (q (w 0x17c119808881eb 0x277456d81870b92 0x3a40b380ac81ef 0x3d415582e301ee) (w 0x2b6c0438067006e 0x10450f84a513ba 0xde02a8057030e 0x181c0a280b90119))) (q (q (w 0x287c01b80670b92 0x308a020c05715b6 0x214041820117e2 0x17c19a8b41006a) (w 0xdc0c380410292 0x15c4ee8adb143e 0x2b6c19c80368083 0x3b40c6405580ae)) (q (w 0x287c02084a513e2 0x2b6c01b833d026a 0x8244f8408580ae 0x2c0c6804101da) (w 0xddc2e5805700aa 0x21e02b8041026a 0x18c42e580bf1a51 0x23656d833d143e))))) (q (q (q (q (w 0x61c09282011a55 0x2b64ee8a1f006a 0x15c0c680ed0081 0x27c418a8d2c81db) (w 0x2b405f837901da 0x4d40428087011a 0xcd40058041067a 0xdc02b8a1f15b6)) (q (w 0x80460c404180aa 0x5ec00680350ba2 0x51407480b9066a 0x19c0c380410b92) (w 0x277456d8a1f006e 0x2ea020c05500ae 0xd41bc800d050e 0x51407480b9173e))) (q (q (w 0x1a42e4891514ae 0x277402a804100be 0x15c0c38a1f15b6 0xf2006c03700ce) (w 0x144c2fc4035875e 0x160a01bc2390b06 0xdc1ff8c1d0be2 0x1c4c39982e50bae)) (q (w 0x1c74385891b134e 0x2ebc65940378912 0x25dc0c3833f0686 0x1e6c0ca87de807b) (w 0x6643ef403d807a 0xf6534803d0eea 0xc2c2b88d030bb1 0x125407885830956)))) (q (q (q (w 0x231440488dd0bc6 0x110446c88cf007a 0x16c0a886ea8083 0x15641b889f0a3e) (w 0x1ef402bc33110c1 0xecc21d8b8512ea 0x223c1cb83d30db2 0x231439d82670e5e)) (q (w 0xa543ef80ff007a 0x237c29580551156 0x173c22f8021115e 0x19642d284a517ae) (w 0x2ef449640558626 0x13a42fb40678e9e 0x1c2c39f85a511be 0x196419887bd0666))) (q (q (w 0x1843de40698626 0x3140748adf0dd6 0x1c1c20684791616 0x18ac034886104ee) (w 0x19642d280550e5e 0x212401e84a50626 0x1baa02ac7df0042 0x11e458580e900c2)) (q (w 0x1a61a388de80c3 0x1c8c030840d142e 0x212443082770e3a 0x21842a687bd0042) (w 0x23743ef80211092 0x216198806180aa 0x237454c833311bd 0x2143de806100aa))))))) (q (q (q (q (q (q (w 0xd1c2a687bc80c3 0x169c46f833310c2 0x212446788d9127e 0x15446e87df0042) (w 0x162030c0610902 0x37243de851f029a 0xf4313860509a6 0x124408a408591be)) (q (w 0x237c042856f092a 0x14e429383330de2 0x1c2c38687130df2 0x8442488c503c6) (w 0x2364295806111ba 0x21e02a85e3119e 0x67c33185270035 0x2142b784950922))) (q (q (w 0x237422f88c511be 0x1c4c2f188d90a56 0x233c38686f90e16 0x2160438c408037) (w 0x1204033850f0081 0x1c4c39985ef0742 0x22ac09f870b0036 0x236404288610a3e)) (q (w 0xf4462852b119e 0x23743ef80211092 0x1ef200dc06100aa 0x22ac47080418662) (w 0x212400d889b01be 0x218202ac7df0042 0x269c2fb4061924a 0x16943de8b530caa)))) (q (q (q (w 0x237418985e70662 0x237c6e484810912 0x226c01e833300aa 0x1f7c01088490036) (w 0x37c01e80611156 0x84424801b1136 0x1ef202ac8ab0fbe 0xf43a74061868e)) (q (w 0x1f7c00d889b01be 0x182042c0211092 0x21843ef8085025a 0x1a242b98108810f) (w 0x17da046c2f5135e 0x23604680ad8542 0x103c2d6848315f1 0xf424386268173))) (q (q (w 0x16d205dc01b1136 0x283405d808d03e2 0x237c05c835501fe 0x37c4308277010e) (w 0x21243ef801b1136 0x1a6440488c50042 0x1a5c04388df141a 0x212406f886104ee)) (q (w 0x6c44d87df0042 0x2e603c8c40811b 0x231440483b704fe 0x2ee3ef801b1136) (w 0x14741c880170135 0xf405d87108137 0x226c3ef80211092 0x218419d80bb8036))))) (q (q (q (q (w 0x21c46f808d09ca 0x275404d846a817f 0x4ec39786cf12f6 0xf405f833b0e22) (w 0x1f7c00d889b01be 0x212443088c51012 0x237c04684e50042 0x2361988087810e)) (q (w 0x7c417a829f02c1 0x193406f8aeb0582 0x1c4432b89810caa 0x9bc05a81608137) (w 0x18f4346809b04f2 0x195432680ff06aa 0x26e01088490e22 0xeda05fc3fb11b1))) (q (q (w 0x141424180bf0136 0x1ef41a982f309d2 0x1c4432986e1011a 0x226c06f803d118a) (w 0x237c3ef80211092 0x23600d80870666 0xb040f880ad05e9 0xb3a04dc0df1686)) (q (w 0x202419887bd0172 0x2b604680870fbe 0x6c44d803d0a05 0x3c601e862681db) (w 0x2d40b283d90bf1 0x18ec342809b04de 0x1a0c4d380b903d2 0x146c37686e30ca2)))) (q (q (q (w 0x3c424183b7017e 0xcc43de812b0252 0x231440480ad01da 0x844248355007a) (w 0x237c44d87df01fe 0x23400d80870666 0x2342748040811b 0x106043833311be)) (q (w 0xe3c185827f0885 0x9437583790022 0x13342678427078a 0xf446288090f52) (w 0x13a43de84d31136 0x6c3ef80211092 0x13a43de833110c2 0xf41ea80550082))) (q (q (w 0x212400d889b01be 0x17ea012c7df0042 0x940344087824e 0x1ef4096808480d3) (w 0x237c199886100d2 0x2ea012c7df004a 0x21ec582862b07a6 0x9401e88610e5e)) (q (w 0xc4c2f385a511be 0x6c44d848911ba 0x31c1db40698902 0x11c05c8129017e) (w 0x2314404874f10f6 0x8442480df007a 0x6c44d80250fbe 0x1a603483310f7a)))))) (q (q (q (q (q (w 0x1bb44a480870e21 0x9401e851900aa 0x1f7c010884901be 0x1a2012c01b1136) (w 0x122446e8313115e 0x1204020801b1136 0x34c358401b804a 0xb541bd85fe804b)) (q (w 0x31400782bf08ee 0x10ac1c586ea8083 0x15600e847908fa 0x24b4567813d06d1) (w 0x10423c840d0fbe 0x124c16d849707f6 0x1cec26c82670902 0x6c3cd803d118a))) (q (q (w 0x310446781e311b2 0x1be42c686831092 0x182034c0210e1a 0x1cbc315884916be) (w 0x1a446f87df0042 0x152030c01b0f36 0x10624082db0082 0x9ac5d18cbd0a3d)) (q (w 0x9416081271136 0x20243ef80cd0e9e 0x74295879b118a 0x1be403088ab0082) (w 0x78c2c686830e1a 0x212400d88cf1882 0xaa012c021007a 0x237c54187bd1c42)))) (q (q (q (w 0x1045568775004a 0x1a0c37c80611156 0x1c2c2c6870d0dc2 0x236400d879b007a) (w 0x212462088cf03c6 0x76c0c840258042 0x33417382bd1332 0x9430688dc8057)) (q (w 0x6c3cd80211092 0x40438586448083 0x1e41b8863b016e 0xb9c620803d1012) (w 0x33401288dd0932 0x6c3cd80211092 0x1042d985b1026e 0x2374620802b11be))) (q (q (w 0x21243ef88c5004a 0xf400d879b0042 0x1ef402b87bd068e 0x4cc10a83228057) (w 0x1a44063833310c2 0x1c741cc838311be 0x2db448d86270c0a 0x310401e88c51012)) (q (w 0x9446e849905ce 0x212406480d10056 0x10600d879b0042 0x1cb42db829d0d2d) (w 0x191c0814055822a 0x1541cc839d0a3a 0x10424c82e71236 0x6c3cd802511ba))))) (q (q (q (q (w 0x231401e80211092 0xac27484e709c6 0x9446e8499104a 0x84424801b0f36) (w 0x9446e84990c4e 0x15601e801b0f36 0x1e6c012817311b9 0x294202bc03d0036)) (q (w 0x1924348810102be 0x18665586810cf6 0x237c030833310c1 0x10402a805709d2) (w 0x237417384990056 0x212400d879b004a 0x204200dc03d0042 0x1aaa00ac015002e))) (q (q (w 0x41c62a402b83e6 0xf440cb40419786 0x1b3c1c88017008e 0x1cbc4b4874f0c4e) (w 0x1ff445383e5114a 0x109c4c540558afe 0x6433283c080af 0x1f0436784b70722)) (q (w 0x17d200cc72f0c4e 0x9445c4061965e 0x1a61dc81e8804b 0x2afa042c9111149) (w 0x114359408d81be 0x239c16483b68137 0xee200cc01904ca 0x4fc39780190db2)))) (q (q (q (w 0x22a422c88cf10be 0x1a200cc7dd100a 0x118c1e080d701ba 0x1f9446e8815082a) (w 0x12241a88a2d00d6 0x21da034c447090e 0x1ae45588090082 0x21e440680411159)) (q (w 0x24fc3698a48815b 0x156c08a80ad12f2 0x1be403585230d7a 0x189c3e083d10e1a) (w 0x2d61ff87c0815b 0xe82052c0a516c9 0xe8442740b78912 0xda05cc847108a))) (q (q (w 0x5543fa80378a82 0x349c20040bb8336 0x24cc43d40bf826a 0x32614182a8818f) (w 0xa3407381471761 0x91c1b540d1885e 0x376176893881a7 0x10622383510081)) (q (w 0x3102073c1e904a9 0xd8430f40ed8296 0x974201895c81e3 0x14bc298858481eb) (w 0x249406b83aa81ef 0xbb442287ed1092 0x3fe09f82e105d6 0x2362043c0870e9d))))))))) (q (q (q (q (q (q (q (q (w 0x33cc4064101976e 0x3442e441038376 0x2874170810a81a3 0xe441b7822c820f) (w 0x1b3c25b841500ee 0x189c38689f70e5e 0x1ac46e41098f82 0x42e1d6883880d7)) (q (w 0xc12088c27b046d 0x21740204115881a 0x216442d88670fe2 0x22b42b480ac8083) (w 0x1040848bf91162 0x15403580d70a46 0x111c0ee801900d2 0x13c00885631882))) (q (q (w 0x27dc39786d90c56 0x6666387050e1a 0x1c2c34e810b10cd 0x1f447483b08083) (w 0x29b44aa82130436 0x213c09f80db01aa 0x205445888dd121a 0x18ac385869d1196)) (q (w 0x287417d40698e5e 0x3fc177811080d7 0x31043fc8b2b00ee 0x1fb44208925002a) (w 0x16343168849108e 0x64020806900d6 0x640208069075a 0x22ea00cc70b0d3a)))) (q (q (q (w 0x6600c80699496 0x1c3a035c45b1881 0x28ec11381fd01ba 0xed41e784cf024e) (w 0x148c27b89570aba 0x234446c815b1bea 0x163431685ef101a 0x1ac5db8cc70e0a)) (q (w 0x6600c8c41022e 0x124424a81710bb1 0x1c2c49f87330e7e 0x21a442f85410b4e) (w 0x2b63f8886710c6 0x120417b8b9b1355 0xb4075802881bb 0x3742ee82ef0f46))) (q (q (w 0x37662888eb0bbe 0x194062840d08f5 0xb8434b85990df6 0xdec06e885104ee) (w 0x2924590877d03b2 0x23942918c5101ea 0x1ccc46b88eb11be 0x1c344fb86f90e16)) (q (w 0x159407d830a81bb 0x23744718a67005e 0x1c4c465881511aa 0xb62017c70b0e7e) (w 0x9f2075c8d91012 0xe6c4688dc30a46 0x1394270822901d6 0x169c58186150bea))))) (q (q (q (q (w 0x27cc56981f3005e 0x1ccc39f86f901ba 0x2b4385870d0d3a 0x10f4060402f8032) (w 0x9f41f781f3079a 0x1c1417d86031606 0x1a74399873f0df2 0x1c3466389f3104e)) (q (w 0x22dc46085a70e16 0x22e440088b5117e 0x6600c802f13b6 0x45409384cf043d) (w 0x4b43d784f702d6 0x27dc4298127043e 0xbe66387050e1a 0x9ec13882cd1041))) (q (q (w 0x21cc08787390096 0x2fe4620404b90ea 0x12c10b8c40815b 0x14e401780ad0ad2) (w 0x2a5438686f90a82 0x214c43a8cc70e0a 0x21f443f887910ee 0x27442ef404b8032)) (q (w 0x12c2f785b8815b 0x2b408540198032 0x339c1d0848106a2 0x1a7442f886710ba) (w 0x12e42d80190e16 0x67c4ff86130589 0x125451f844712ca 0x22b41d084890922)))) (q (q (q (w 0x177c001801106e2 0x1d8456388a70ffa 0x21409f88b11152 0xbea025c0190096) (w 0x60c2fd40dd935a 0x189c240863681d7 0x10a402c878509a6 0x111c24480ea81eb)) (q (w 0x12c093806b01ea 0x88a034c0690032 0x16445080e9009e 0xbdc4d589c70852) (w 0x239446688d70742 0x12c03580691182 0x177a025c1270032 0x2b2034c8a101e6))) (q (q (w 0x217442d83a10902 0x1ae433886310be 0x1ac22380b710b5 0x219c431885f10ba) (w 0x162a035c0190e56 0x238c62082511b5a 0x39a074c06b0096 0x5bc307406f80de)) (q (w 0xa2c025806b01d2 0xc6406787f28097 0x107a035c01d0852 0x7421480cf038e) (w 0xac40e340e78a2a 0x14ac28f40e98af6 0x213c0bc82fa81e7 0x218c2b2827281eb)))))) (q (q (q (q (q (w 0x217c430870b0e26 0x310207dc04b10ce 0x2142ef8011014a 0x229c4f982fb05d6) (w 0x4ec09b88b10ffa 0x12c07d82cb027e 0x1cec2408066810b 0x21402040a589b2)) (q (w 0x2b1c09f8a388083 0x124009807c81ff 0x1fa44e981bf012a 0x3fc105874f112e) (w 0x1c2c34e82850082 0x106042804b0bde 0x228407789a105f5 0x216c1a880ea810b))) (q (q (w 0x49c0428447024e 0x2282042c0190082 0x2d943a4406b80d6 0x1c2c34e8b0303be) (w 0x111c06b8c4101ff 0x2143a780c500d6 0x217402080190096 0x202035c8670fe2)) (q (w 0x1e52040c7c309e2 0x3bc04080690602 0x49c21488a100b2 0x31046d680d280b3) (w 0x232c2c689f3056a 0x1bc07f807c80d3 0x5c2448801116a 0x1c2c34e83ed08d2)))) (q (q (q (w 0x10340c1872f0d9e 0x49c29586430d26 0x1a422381370276 0x5e2f7812d00b2) (w 0x16629985310be9 0x1ac0208019002d 0x14ac07340178096 0x89402c867080d3)) (q (w 0x7cc39f80d70536 0xbec3a788970fd2 0x1a422389f30e16 0x6415a806b002e) (w 0x213a00bc0410096 0x5c17d85ef020e 0x269407540698096 0x49c0348a3501ba))) (q (q (w 0x3cc223870b0d3a 0x640258041002e 0xbac04a86948083 0x5e444b87e90e9e) (w 0x1cfc02c804101ea 0x27cc38582fb03e6 0x64025801701f6 0x24545378378802f)) (q (w 0x124420c892c8083 0x8ac26c8731092a 0x239c492887310fe 0xee41b0404b90de) (w 0x249c0cf883b081a 0x120424a8491015a 0x21e405b83a1088e 0x64473804b0bde))))) (q (q (q (q (w 0x21d443e88730fea 0x249443b852b043e 0x1cbc36c885310de 0x12e00b8871002e) (w 0x9a034c0e70a3d 0x21c06f883b0a2a 0x7403484470912 0x14ac00c804b10fa)) (q (w 0x5e00b8871002e 0x66246848502e1 0x9e2b383d10b05 0x66c42d817f01d9) (w 0xc433c404b802e 0x30c046406990e2 0x3402e887510a6 0x12c00b80691076))) (q (q (w 0x1ecc013887680d7 0x150449f843f0512 0x275403588790176 0x1ccc367898106fa) (w 0x1c3435886e10e26 0x122443a870b0e5e 0x3402e887d10e2 0x12c00b80691076)) (q (w 0xb7412d835e802f 0x20245c08818804f 0x21a025c1bd0382 0x29045fc40698912) (w 0x2ce2035c85b1182 0x5b4041406f8b7a 0xf445c407d805a 0x20661f8a02807b)))) (q (q (q (w 0x6643b28343067e 0x2142041c2ad16a2 0x21244258cc11702 0x6c45c408594c2) (w 0x21604e80848037 0x251c47a83a507ed 0x54c27789a309e6 0x1d41da8763068e)) (q (w 0x1c1410b8a610ac2 0x7401080850e3a 0x78c1a387ba811b 0x9dc5368d35025a) (w 0x2143868981011a 0xabc117408d8042 0x220c4d180c50dd2 0xd1c0d987ab02a6))) (q (q (w 0x158403a83b50ec6 0x18ac10b8a611086 0x21438e87050e5e 0x6c046801d0042) (w 0x1d40d88772810b 0x34d409681e30f76 0x234042827714da 0x21638689810036)) (q (w 0x2360108ac713a5 0x29b459589fd1a69 0x18b4042808d04ee 0x84386858d1302) (w 0x32743f740858036 0x13443a6842f0812 0x1f437440ad803a 0x2b409380910e9e))))))) (q (q (q (q (q (q (w 0x14a03ec0210362 0xed4122807d186a 0x1594677855f02b2 0x1c14042851f10a2) (w 0x1d43b188470e3a 0x310400d82171096 0xa42029c0210a56 0x213c1818833085e)) (q (w 0x14c2f78341016e 0x211c42288431096 0x214010851f088e 0x235a029c52b1882) (w 0x233203ec8c3036a 0x924160836300b2 0x1f45b081e3049a 0xbd203ec13b0096))) (q (q (w 0xac401868b0916 0x7fc0ef85fb00d2 0xd5403e880d1176 0x1cfc00d82170042) (w 0x19bc38689810e16 0x49c06f858d0c5a 0x18ac03c8711026e 0xd8a015cc410e5e)) (q (w 0x27bc03ec24d0492 0x1ee45b081e30582 0x1e401583470f76 0x37c3888adf0276) (w 0x147c223801b00a6 0x1cbc3158c41010a 0x1634337870d1302 0x274a015c0210a56)))) (q (q (q (w 0x310400d802b02fe 0x3104046801a8057 0x1e403e40538056 0x2d840f188a71a6a) (w 0x248409f813b19ce 0x1634337870d1302 0x310400d805313a6 0x29446b402b8056)) (q (w 0x125405a40539152 0x3401b805c80fb 0x3541698380806f 0x7d2042c0df01b6) (w 0x9bc047408d89da 0xb0403c809184f2 0x1e2a056c70d1302 0x37c066844712de))) (q (q (w 0x1514433808d015a 0x293c5178a490a7e 0x1be443087f110ba 0x8441c81e30e1a) (w 0xd1404040b590be 0x60c05288690682 0x111c3c5851f10b2 0x14ac42d80df019a)) (q (w 0x8441c80750eca 0xac4318c41016a 0x2ee14d82808103 0xb0415f807900ee) (w 0x78c05a80810e9e 0x260441c885f1882 0xac43180210e1a 0x275428881c28103))))) (q (q (q (q (w 0x20205ac40d0b4a 0xae015885b0106 0x9bc046837f011d 0xb04517854504f2) (w 0x1fc442e81e3149e 0x2604430883910be 0xafa040c70d0df2 0x78c03c82c10176)) (q (w 0x2144e64083808e 0x24540588040811b 0x612020c379070a 0x20e4a486830106) (w 0x1ee03d81f90c65 0xac3e740b18026 0x11c04980b08177 0x78c5b0824502d2))) (q (q (w 0x1fc05d80479882 0xac3ee87df0f8e 0x19bc02387dc8127 0x1fc05d858d0d06) (w 0x11e01587df0f8e 0x310400d802b00a1 0x19846204047808e 0x1f3c13b858d0c5a)) (q (w 0x2d82028c01b0056 0xac3e787dd194a 0x6c2c6866f1882 0x22f407c4047808e) (w 0x1fe01587d71266 0x1d6c3f089450fcd 0x11c3e640b18fae 0x2a2023c02b0042)))) (q (q (q (w 0x13a42fc40a98856 0x1fa061c5650177 0x111c300851f0366 0x842f780b70742) (w 0x1f6c2958051008e 0xac3ee87e50fc2 0x75c0618c6a80ff 0x150439f807f0fce)) (q (w 0x1f843f287dd0e16 0x1fe015801b008e 0x2de41986f30605 0x1fc01083410a56) (w 0x147c223407f80a2 0x6c449980b105f2 0x30c5b587a50f02 0xac01087e10fce))) (q (q (w 0x1cbc385897b0e7e 0x144023807f0a56 0x11e01587d90036 0xc8a028c00d00b9) (w 0x18b4341866f0126 0x1f7c3e782170b1a 0x31045b08ca50056 0x19bc3ef87dd030e)) (q (w 0xac02387cf0b1a 0xae01580210f9a 0x3022023c9ff0081 0x165202ec507179e) (w 0x7a203fc5330a5a 0x78c57f82c10026 0x6f41078c470c3e 0xb7416b804d063e)))))) (q (q (q (q (q (w 0x9dc03f80510ba6 0x38402681e88127 0x2c631f82c115fe 0x30e54b8b8f1159) (w 0x3840a180010c95 0x1a5c44b804d01b2 0x2c8a000c58d0c5a 0x78c160404d8056)) (q (w 0x18b411d86ee81a7 0x161206ec6a70d06 0x129405440e784a2 0x1c603888d08153) (w 0x23c32f827914b5 0x214c25a886281d7 0x3104385869d0056 0x2d842be8bf881db))) (q (q (w 0x21e443b8a9514b2 0x404077c2b510ea 0x1c743828c4101da 0x1634337870d0df2) (w 0x9dc0f080f38056 0x214a07acc4101da 0x1634337802b01de 0x1c74382870d0df2)) (q (w 0xa7441340ef9882 0x33cc232808f0b32 0x28942a280e101b2 0x2184431808103c6) (w 0x217442f8b0d149e 0x1be42c6866f056a 0x3bc620870d13ee 0x24c17085d28103)))) (q (q (q (w 0x1a0c385869d11b2 0x1c344fb858d0c5a 0x2042f780ef1882 0x20404e80f500a2) (w 0x20662080f500a2 0x2f14049c37b04a5 0x21a451280e195b2 0x217c586886110c6)) (q (w 0x1c3437c870b0e26 0x3bc620871d0e0a 0x2c402840f58102 0x233c07980dd03c6) (w 0x1fc04e880911be 0x3bc04080f504ee 0x1a0c31689f71882 0x1fe2c6870d0cde))) (q (q (w 0x2064d1898f1679 0x27646c82511391 0xad441982a5016d 0x3b2058c52b00fe) (w 0x1d843f2404d809a 0x2de01580170fa2 0x1f744f889f912f1 0x20ba06ec0510fb2)) (q (w 0xad406e40ed838a 0x1f8405b802b002e 0x174a05bc02b002e 0x2c405b40dd93f2) (w 0x1fd40da87d08163 0x21dc43c804d10e6 0x310401580b110fe 0x3ce6208bb701df))))) (q (q (q (q (w 0x9b413a82b70261 0x231c4068b3505f6 0x13407988e51bea 0x3ce62080ef0162) (w 0xd5c141826d0001 0x100428984d90e32 0x68c0cd804b0aca 0x144385873f00b2)) (q (w 0x601e813502aa 0xb5c1368b430fb1 0x22ec59788c10192 0x1a0c0008801116a) (w 0x173c028803d0b1a 0x1fc02680b1016e 0x6079802b01de 0x12e46c8a9711bd))) (q (q (w 0x13610882471295 0x2b6202cc2dd1a79 0x21e443b887f152a 0x2c600781ac80ff) (w 0x1f6205bc4d90bf1 0x1142064c0310bbe 0x3be620802b002e 0xac00b80010f99)) (q (w 0x3d601581d081e7 0x3cc07780c90fc9 0x1f8200bc02b002e 0x1f4462080c9976e) (w 0x20ec1a78bb681df 0x4620884b0056 0x3ce52588628003 0x1d3c13580c50cf9)))) (q (q (q (w 0x21fc348802f064a 0x3d454a84ed198e 0x214c43a87d110ee 0x7c04d8c410056) (w 0x3d600e8001002e 0x5c00f8a4b0135 0x3d607a801d0002 0x3e643b821f13a5)) (q (w 0x310401588530fa2 0x339c19140fb81ea 0x331c3488a4b1bea 0x3ec0798c410056) (w 0x310407d80c901ea 0x26c5db87f68193 0x7c015801d0a2a 0x26e2958c41002e))) (q (q (w 0x310401580f910a5 0x3e63bc8c0681eb 0x2edc6fa8ce70e71 0x3cc295883304d6) (w 0x5c04d8c4101ea 0x352c4e9804a81f7 0x3d407980c301f6 0x72a025cc410136)) (q (w 0xb3412181df049a 0x32402580008137 0x12e620802b08a2 0x30e5c98a330555) (w 0x326146842f0525 0x3240e481c70b3d 0x3262dd801f003a 0x9ec13880770135)))))))) (q (q (q (q (q (w 0xac3fa802f1366 0x14c4291858d0cde 0x310410b8a2b0ad2 0x33cc0ec8d00805f) (w 0xc1c0598835005e 0x25dc10b8001143e 0x31042c6866f1646 0xac0258017031a)) (q (w 0x26e409f89d2805f 0x13b40aa806a8137 0x2c8c4bb82170a46 0x4d46208cc70e0a) (w 0x2cc035c04b0056 0xbe015804b005e 0x32606480f91279 0x26c00e85150b91))) (q (q (w 0x26e4bb801f0a56 0x34650f801d01a1 0xac591802f0135 0x402580171882) (w 0x2cc532806a805f 0x7640008a1f060e 0x1f3c3ef82170e2a 0x1f8412880170096)) (q (w 0xbc620802b0fa2 0x14ac06480be80d7 0x3443ef87e1001a 0x4035801f15b6) (w 0xbc015804b002e 0x5e06183028003 0x23aa015c31b0001 0x2882017c8d509da)))) (q (q (q (w 0x237446f85e31426 0x12e38587331092 0x28aa017c02f11c5 0x2035c8b7165e) (w 0x13b43f3409b8662 0x1ae03588b8817f 0x2061c32d0001 0x181c00040c9866e)) (q (w 0x3ce0a7800081a3 0x207ac14d0001 0xcf400040f98652 0x406195800081f7) (w 0x2083c3330001 0xa3c0004109865e 0x43e19380008217 0x2088c9e50001))) (q (q (w 0x291c000411595aa 0x47659d8000822f 0x208fcba30001 0x2fbc0004123901e) (w 0x4a66548000824b 0x2095c1a70001 0x58c000412d87ce 0x4ce56880008263)) (q (w 0x209bc9350001 0x1cc000413b9ad6 0xfe01f800080e7 0x209fc9850001) (w 0x26ec000414383f6 0x8e0118000828b 0x20a3cb6f0001 0x434000414985e2))))) (q (q (q (q (w 0x52e015819c821b 0x20a000c08b0001 0x29842cc402b8056 0x20e06a8095012e) (w 0x213c42882f30f55 0x14340a080aa8117 0xac202dc42900b6 0x10a402d85cd0e82)) (q (w 0x214204ac50d10ca 0x111a055c84709da 0x1f8442580010e22 0x212c533884881ab) (w 0x21044d28a9e8283 0xec090414d8f56 0x1f7405f87de8077 0x22cc27688aa817f))) (q (q (w 0x352090c8ad1152 0x2ac42540d59af2 0x2fc3f040ab9092 0x53e2768772817f) (w 0x21220a8c7770eea 0x20ca0a9c84f0992 0x26f43de40f981f2 0x1d3a0aacd790f8a)) (q (w 0x10c35740138026 0x105407e404381e6 0x38c3728a2d134a 0x21da07ec72f0d9e) (w 0x20ac4564157989a 0x12244b686270372 0x1204097806682b3 0x57e3bf88b082b7)))) (q (w 0x57c3ce81750f45 0x30fc0a88d1c82c3 0x4845af807502c2 0x4240d2801d0016) (w 0x2fc055809b0266 0x3104087872f0c56 0x5c107041a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429339760),(3,98967590600839),(5,74960522079073560423514227),(6,1761313),(7,1728663),(9,17594266632199),(10,63229100089351),(11,76473745587107379572523122),(12,63140865400600512946929708399694651426),(13,1581162),(14,1794187),(15,16711606407),(16,1581239),(17,14362796167),(18,16711688298),(19,11806425149669825126432),(21,1072090532207275337998464704534),(23,9298275971835617959978),(24,12282028065),(26,532377693172809480414463885446),(27,309521583996816496007298957345),(28,119309226369078),(29,5050924171337220551279333185028230),(30,868385),(31,136901547188390),(32,118211728736409),(33,120406926213222),(34,14698045552),(35,968386080339574898),(37,9298276011422532919402),(38,91277847448042775972798509),(39,136351723864161),(40,704545),(41,623987674189560028024740765722),(42,539806538902922684068173963286),(43,1121520566727778418),(44,32702437332454480851705718958593374329127213252642),(45,623996741539562493402816790642),(46,9335174017465445875827),(48,1711506405255446624),(50,931007081019790585770514645048),(51,65289926773522866186215450),(52,66193153172863779785138198),(53,138546183405610),(55,1121513417552896114),(56,7718436963),(57,1499250),(61,1254513714897749098502),(62,544997683828957216),(63,13356577722032647127104),(64,1139547609620873370),(65,13651410332901248786451),(66,21763284438438465184653322),(67,66192267688615845080326166),(69,7140032177225303954452694742515744),(70,487304456296387449155555720233660247629834),(71,264949393471234821048244518918),(72,2332742053813524032056022133964806),(73,5436432455),(74,76171477238716124682961010),(76,10470228001),(77,1581213),(78,792356585627828920659399270432),(79,93696215596118192817561625),(81,9297978718315480530976),(82,64984374927203939310100506),(84,1121516718168154259),(85,1135007169373454378),(86,19109822904840388723010964683852341270),(87,7261870225915882372859095769604143),(88,9335174016365934305394),(89,12885737505),(90,465546989835112676602930390821519132729375),(91,1711436585126076507),(92,5030488229360820918221381906645024),(93,1711436585126076445),(94,2535598340524442599377112110743584),(95,138546182963230),(96,247613398103517349159771635746),(97,1581237),(99,648571678829576222),(100,2072757),(101,517972787999858726),(103,118211594346631),(104,98415552807026),(105,11437445226701466755094),(106,708167595643723981584146366495),(110,792356585627828924507689967646),(112,7464823040515358640388476471091247),(113,14362787926),(114,12415672352),(115,13577312604388730609711),(116,68312426362022757487657074),(117,2268186199260011093222982293004695722995455806136694095878),(118,7626800087267668129364881282228311),(119,12885164062),(120,2028377149487147582856308617043978),(121,14698111123),(122,14698127515),(123,202317723639856),(124,1139547610090266738),(125,2072733),(126,74961444560393529729794079),(127,2535600812171509643803119940001810),(128,11946770586),(129,1360122824748253219),(130,1116998272918224926),(131,2072769),(132,1581229),(133,12013690994),(134,8322285632),(136,101167351931027),(137,118211594100871),(138,1728659),(139,120960977617043),(140,684599923609698330),(141,810742502202245153),(142,120410617757835),(143,139100167553162),(144,1135026960583049258),(145,68312389301861840631775286),(146,120960977617053),(148,1581086),(149,869295893421105180),(150,14429905043),(152,864776349599670305),(153,11946639498),(154,138551351017505),(155,84671657459826),(157,981883686357368988),(159,819748601005752435),(160,1711467922348277814),(161,139102919254163),(162,124259243548786),(163,12148097178),(164,100617327558790),(165,282276625491972282262648782879),(166,614084153838743818088273592352),(167,43525941710121164412895248),(169,1135043457753964598),(170,7707939637059647668374928439345179),(171,109417084698890347364220970),(172,76170370064722648676098080),(173,64983157415072377203843101),(174,1135043460169924701),(175,86447346669391330724216952),(186,5755947167478973341787),(192,103367400765086945106993183),(197,10470162465),(198,12885819425),(201,58033051545496714509549610),(207,1747451636638908488),(210,1135043456009134108),(225,563013732679901276),(226,113643491678320666228826199),(229,14905419600110310195234),(231,12987052816778924843040),(238,1666451723256750181),(245,12215189671),(246,11275657350),(247,12987327562194717425696),(250,20605366676720917908702815054700265506),(255,100063074779158),(258,563012083009724445),(272,11544125578),(277,76170370280882236046180384),(280,9150449851748313325600),(282,14942272545964605792262),(295,1116992767508471840),(308,995415928333795526),(339,116560246309013),(360,6715047218634429947926),(379,1135043459901522009),(381,4362534944),(383,990912328974811250),(385,1139547610090717298),(423,12214255649),(428,981848498159411250),(432,14351814606019314769930),(435,10469900321),(436,32040223946946570214768650),(448,1468220762355195910),(461,563016481593237611),(464,2515318406800869481699318296150048),(465,136903627563161),(470,1441218405574565920),(478,7895909108658951888924),(495,8043464980325101428760),(512,68727060914268),(523,2332724718724998253256490438705158),(525,12618090910408166268950),(527,1017933926738837618),(532,120410953375858),(538,981901281160478835),(552,105556270645278),(554,106394622359732250525491232),(575,986406528108871734),(602,1441214007527989280),(629,9297843626821280489496),(630,4612203994514123972650),(637,941321049181347888),(643,1121516168412733555),(661,227),(679,891425031574052344718489354278),(680,12987016787981905428497),(681,13651725657998325841970),(689,981902928548782195),(701,124258908258418),(703,517963990832963606),(707,1657386792527724592),(710,432),(719,134155586650226),(721,311),(724,57181517660198),(733,139104933027954),(745,1441214007528063023),(761,864754355071877158),(765,66194370657973198062354454),(769,68727597850716),(770,563003285641101341),(773,544997684231733304),(787,53332488683552),(788,136905573990600),(789,3514655),(792,16443482227),(796,14499591230488700059682),(812,1121530462063755417),(813,37783101309053562094215200),(822,3481903),(823,3547439),(833,3547447),(835,9298023790046486437952),(845,80273610948638),(848,544983387359035417),(871,3514711),(872,436899197472727065),(876,3514715),(879,544997684231667760),(884,117659959230487),(891,30226318708690562383929350),(892,3449191),(894,2957639),(896,276899572657911084732245871725231149004963929179570208),(897,1139534964968824946),(898,3416427),(900,3481963),(901,413),(902,420),(904,10551929453568162258970),(906,26391433527334),(910,416),(913,3416435),(919,428),(922,424),(923,9664462897),(925,563003285842886688),(932,4362469408),(933,12416630951),(935,17594266632214),(943,9003029041347177382002),(979,1368201),(996,98968060395688),(997,100062000963623),(1013,13651153627726985224245),(1019,864771402066083904),(1020,508942495779250208),(1027,13960265803),(1032,517972787932479526),(1035,9298280510623979987059),(1037,1135006073687965820),(1043,63779392733266),(1049,1139547610090455154),(1051,9187464955233519591538),(1067,136353804058713),(1074,1099002568590942322),(1085,53332488618016),(1088,1134973634403524720),(1104,986406526230118514),(1147,14832836817),(1152,136347026006112),(1153,136349643227225),(1155,968365189417205895),(1175,118211460284551),(1176,79171683098705),(1179,3481959),(1180,35737886392352),(1183,544999334170386520),(1187,14228791441),(1190,8043600154838469697559),(1192,1139547610493419634),(1195,58830449360938),(1211,12885770273),(1213,3514721),(1216,3449143),(1223,139102919434394),(1225,1116992773347344434),(1227,26297162157928486757777430),(1229,3449175),(1234,1117010367546597430),(1235,3416445),(1238,1116998272918749241),(1254,13208413754460270542886),(1256,118761685704839),(1259,63228831621150),(1261,7718330464),(1262,12886081569),(1263,981870487116439579),(1267,3481969),(1269,138553096110173),(1272,136352327729185),(1275,3449203),(1280,544971292731113504),(1294,1116998272918880313),(1295,12886147105),(1298,13208332681418425950255),(1301,517973337956999210),(1307,1121502421430042769),(1314,9664462895),(1316,108203325485551235583762470),(1317,7583834144),(1322,114857251004273410274369643),(1324,108205945224951976683896879),(1328,100063276458038),(1331,1711436585461702748),(1337,13577366650333239574576),(1338,13556654151),(1340,995413729243398294),(1345,563003285641076761),(1352,864791187637526560),(1353,7969961829223346929810),(1354,105560834596928),(1361,1103450635766685788),(1376,120410617782426),(1388,13356005721448725102666),(1389,12886179873),(1401,11879637126),(1420,136905573728423),(1424,13208413754460270772294),(1433,114859759342597481028821024),(1444,100063074705447),(1449,86441553801710807428620317),(1464,111225640025577860217970735),(1469,139104597278924),(1486,886401642377635721902182293551),(1488,4464621008333423632416),(1499,62126769430560),(1506,111225787599529898595065903),(1511,136903762043084),(1512,136903761952921),(1552,136353804386393),(1559,105556404985886),(1560,1135022565288525917),(1567,106114214731921),(1568,46),(1569,13208386729564038815782),(1576,1135043453861634153),(1579,12765664862997775466522),(1582,12765664863547799822362),(1590,12618117929806504124441),(1591,124806650757288),(1619,968375087236694151),(1626,98967590625448),(1631,963870386016215063),(1634,98967590600800),(1635,3408064),(1639,9664544815),(1641,6442835985),(1642,1116992771199459367),(1644,136349106503727),(1648,11437373169657520111647),(1657,11142342363015744405542),(1668,65289410679054060817121415),(1678,138548129792047),(1685,864787894874734625),(1698,4612231007314721300512),(1704,9664593967),(1722,828762946549137542),(1754,55616823422429918951276689),(1760,98967590600816),(1766,435803256654173686345596190750),(1776,108203104088588605979025455),(1802,9298275989428407902297),(1808,1121502421430018193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2572782 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x277c1de848b07bd 0x61c09480550e9e 0x388461f8a370dd2 0x277c08c405581c6) (w 0x4bc2d28154821f 0x1cfc28380670c52 0x2d4c1de40678e16 0x189c240806701c6)) (q (w 0x6cc0d8806b13d6 0x484397862b0156 0x1d40a74067830e 0x1ae68e8ccf1aa2) (w 0x46600e81090441 0x19c0848a371969 0x2c08c806b041a 0x3104083820d017e))) (q (q (w 0x299c70a86268017 0x1c2c39f801b1326 0xc3c0d98db480cf 0x19e4f5806680d7) (w 0x61c66a81cf0f95 0x38c37480890582 0x134c53c806d07e2 0x2408b8ac109a2)) (q (w 0x19e00680668013 0x38c1ac86a109d5 0x1ac004815f00ce 0x1cbc4bd862b04c2) (w 0x4243e4809b1302 0x4fc05380a1022a 0x404135855302a6 0x1c344fb800b020e)))) (q (q (q (w 0x295400d40099882 0xe6c0ba88aa80cf 0x237c6288de080db 0x134c08b408991ae) (w 0x3364044806d0c06 0x9ac0a985530012 0x26c09f8101022a 0x1cd449b800b020e)) (q (w 0x26620870d13ee 0x34a036c08910a1 0x29e442888d70dd2 0x11408b8ac114ce) (w 0xe4313810e808b 0x11402a84790902 0x61c01281291862 0x1c2c39f8a3700d6))) (q (q (w 0xe608a870d1302 0x333a01dcbd10075 0x134c318803b008a 0x1c2c39f81171582) (w 0x14620870d1302 0x34740338d50800b 0x29c1888039000a 0x1f2408a826b0142)) (q (w 0x26c084813f0202 0x24385873f020e 0x21e2002cc410016 0x28746704009849e) (w 0x64a005c7e11692 0x2ac004806d1742 0x1cd449b804b005e 0x20ec5ce88768073))))) (q (q (q (q (w 0x24dc118887510fa 0x1462080090e6a 0x16a42c780ec8077 0x37c0f185410582) (w 0x1ccc3e8887510fa 0x310438689810e16 0x66c4d685d2808b 0x1a7402280dd1882)) (q (w 0xd3c0288c410e16 0xd3c38689810016 0x14620803b00a2 0x38c252847c8017) (w 0x31406680df0f1a 0x15141bd81f5015a 0x78c43b8a590be6 0x21d441d87f510e6))) (q (q (w 0x17bc00580050fa2 0x2edc6208735126e 0x134380403b9882 0x1cd4391866d126e) (w 0x21e403888d9198e 0x2034463884b11a2 0x1462085ef0076 0x2b201dc00b0b9e)) (q (w 0x151410c8045810a 0x78c27688110a86 0x21cc43f887714b2 0x1cd449b88750fea) (w 0x24c4084055976e 0x21245e28ad90482 0x214441d8a610156 0x331c3828055108e)))) (q (q (q (w 0x2042033c70b0e26 0x1f440f189d701c2 0x1f34035c7df0fce 0x1c1438980670fba) (w 0xaea033ccc70e16 0xbea044c26f05ae 0x1c446c804d00b2 0x24dc4c0808900b3)) (q (w 0x21e439a870d0cda 0x231c42588d11692 0x310401d8067101a 0x2e00585cf000a) (w 0x310201dc0fb15b5 0xdfc04840678f96 0x13b440885450582 0x21fc43b8a5903c6))) (q (q (w 0x25da048c87510e6 0xb7413c8079011e 0x33840448cf30582 0x9440cd80f700ce) (w 0x14462080df0122 0x19b43858713069e 0x1c344c08735126e 0x19c03587dc80cf)) (q (w 0x1c2c38287130076 0x6341a78c41198e 0x51a002c0050016 0x2edc41d400b841a) (w 0x212035c84b0186 0x15140224093872a 0xe542978219037a 0x204439a89371bc2)))))) (q (q (q (q (q (w 0x12c01c800903c6 0x231c02c88788013 0x242e78055101a 0x19b414c81e30192) (w 0x21d2004c735126e 0x2401cc8d1176e 0x25c2cc40098186 0x5404782790582)) (q (w 0x151406187d119e6 0x1f7c4eb81e31bc2 0x243ed87dd0fc2 0x1cd449b866d0532) (w 0x2638689f71302 0xdec1fc880712ad 0x292459086df0482 0x1aa022c735126e))) (q (q (w 0x260028c410012 0x2c025c1e30e29 0x2406180b28017 0x2c1a74059800a) (w 0x16462080050012 0xd5c04888788017 0xd3c02880df19c2 0x1c344c08735126e)) (q (w 0x1640f1800b185e 0x241a780050186 0x1600280c91882 0x2646884b510e9) (w 0xb461f81eb120d 0x10c02988b68017 0x1d43b987990016 0x38c3a780cd018a)))) (q (q (q (w 0x3104397862b0e22 0x150c042400b824e 0x14e2016cde11022 0x20340388a250126) (w 0x10e0f18735126e 0x21423e84a50f05 0x3784408854306f6 0x78c06680c50036)) (q (w 0x14bc2a2808e80a7 0x3784524802f0fd6 0x14c036801b0a46 0x4c39a89370086) (w 0x1d3c38689f70106 0x18ac38880e300ee 0x2c0f181270e5e 0x3102005cc41000a))) (q (q (w 0x15402140138072 0x1d3c03b800b0026 0x2e6208005024e 0xed411e84fb07ed) (w 0x1c243f080bf15b2 0xdec3f389d70e6a 0x1f740f187df1022 0x22005cc410016)) (q (w 0x2042004cc41020e 0x40c3fa401383ea 0x78c016402f837a 0xb45db8876805b) (w 0x240838043005e 0x1a74093874f00ee 0x1be42c6866f0e16 0x3aa004cc410e1a))))) (q (q (q (q (w 0x8f4500893903ee 0x1be46f089f7002a 0x22400982110e1a 0x562c6868303c6) (w 0x275c00a81070fa1 0x1f743e387db0fbe 0x1400585ef0012 0x2a4462040099882)) (q (w 0x14f2005c1070012 0x8f42c383b514ea 0x2ac2b28ad90482 0x1be438587131096) (w 0x298438e87050e1a 0x2c4288849108e 0x8d2004cc410012 0x21f2005c1cb01b6))) (q (q (w 0x5643788711a8a 0xb645982f70835 0x153c1ca86fd0701 0x1e411f88111886) (w 0x1c3437c824b0a46 0x8f411f80128073 0x764072803e8027 0x16bc31c86ff0a9e)) (q (w 0x91c38686f90b9e 0x1fda021c7490496 0x14e010801d0286 0x18c01a80fb036d) (w 0xddc20387f7086a 0x841d1805d025a 0xfa01ac009003e 0x1e342d283071632)))) (q (q (q (w 0x21b420a86d10b26 0x1c344fb8871006a 0x21bc03a8767152a 0x84620801f00a6) (w 0x39c46340358012 0x1d22029c52f0a62 0x2edc46888d90026 0x17bc017803500a6)) (q (w 0x163433780211882 0xd6004870b0e26 0x8f42f98a7514e5 0x21d41da84ed0482) (w 0x1c4c620887900fe 0x21fc38e87050e16 0xd4004802110ee 0x1665db88e480ab))) (q (q (w 0xfc0f681d3102d 0x17662087f905aa 0x28ac1be856b082d 0x8f401c88271022) (w 0x1c43a48043047e 0x16402e88d911a2 0xbc029807700f2 0x7c2e780211882)) (q (w 0x1c2c389858d0cde 0x7e004803500aa 0xd600e81490265 0xbc2f780130089) (w 0x21f4439858d0cde 0x4e010887910ee 0x2924009824102ad 0x21dc43a8879152a))))))) (q (q (q (q (q (q (w 0x1c3437c802110fa 0x112009c71d0e0a 0x22e445f89db04a2 0x310400988b71176) (w 0x4e004801f009e 0x182c0ec82d5194d 0x21dc43a88791492 0x47a01cc02110fa)) (q (w 0x24bc440826b098e 0x1c44a388270b32 0x1d45db88e30eee 0x103422484810072) (w 0x8c06789d10ac6 0x1be44fb80130006 0x7c0048c410e1a 0x4e06b80fe8007))) (q (q (w 0x114200ac01510fd 0x2462080030042 0x26084811a8007 0xfa00fc0c30136) (w 0xc401a4023860e 0xc56d80f5000a 0x61c51b801e806b 0x22fc52488b6803f)) (q (w 0x7c0d2818f0f96 0x41c010803d0316 0x3d41b3870d0df2 0x310401a8021000a) (w 0x17c69540358006 0xa01cc7a715e6 0x19c0c6403d8076 0x35d201fc03d0006)))) (q (q (q (w 0xc1c01181110072 0x2b6c4ee803f0062 0x21c201cc003143e 0x169c0e2893f0032) (w 0x150401e813500ca 0x2cc0c6803913e2 0x34385873f0e66 0x1442c6866f005e)) (q (w 0x62a00ccc410006 0x22c200fc01f0136 0x22a445688a5006e 0x1f2c06540378ffa) (w 0x13741b488b71202 0x60442b83930882 0xdc2bf8c5d18ae 0x1b3c00f80fd005a))) (q (q (w 0x27dc0ee872f0db2 0x1dc00681070e1a 0x144010834f01be 0x640108005024e) (w 0x660018c41006a 0x1ec28880d90835 0x1243eb801118ba 0x12c09380f50262)) (q (w 0x2b6c3e3834f000a 0x1f4412887d90356 0x1f8439786d90d9e 0x1f7400180511882) (w 0x2bcc6e640058032 0xc1c01181110f4e 0x287c56d89dd030e 0x14018804f0062))))) (q (q (q (q (w 0x4a400c87d90006 0x13a432d40038032 0x43439b8a72800b 0xc03940119176) (w 0x7e015858c8033 0x1fe44254023819a 0x20ec0118874805b 0x1cc62087d10f1a)) (q (w 0x23dc17f40238006 0x2f3c1c583bf07ee 0x51420f8a9301a2 0x7400180730852) (w 0x1e7416f81fe8063 0xd63748a4b1096 0xd401bca4b0001 0x8e00180730046))) (q (q (w 0x8a01ac5a3013d 0x1cfc05b4023943e 0x21dc2b2886f0e16 0x1ba42fd403990fe) (w 0x1eac23f80f501c6 0x1e240518a831082 0x8a01ec84310a2 0x2ec3dd403f820e)) (q (w 0x234445b809b0aca 0x3104066802b11ae 0x1c2c39f858d0006 0xc405b87928087) (w 0x1e742b2802b197e 0x10c3d187990f2a 0x14ac01f80211882 0x1c2c39f858d004a)))) (q (q (q (w 0x8c09480030046 0x210426c8140804b 0x210c24580e30062 0x21443c4852b007a) (w 0x84012870b0e7e 0x960018023007e 0x240c45b873b1151 0x21c45b403191ae)) (q (w 0x38c3748c210056 0x14ac01f8003012a 0x840128c410b1a 0x1254046403d8046) (w 0x29439d813d0002 0x1e0c3d187a10f2a 0xac65f80cd129a 0x1be401e803103c6))) (q (q (w 0xc620870d0b1a 0x8c0108025007e 0xc00f8c408063 0x1f540578000803f) (w 0xd417389810df2 0x1e043ee87e50e1a 0x940018c410062 0x103463680e28063)) (q (w 0x1eac420812508fe 0x189c302873b09a6 0x210c386899b0932 0x1f343c4884f10a2) (w 0xc01f80250062 0x1df2012c0230042 0xc643d81c30806 0x94011809b0131)))))) (q (q (q (q (q (w 0x29409c80fe8047 0x22a46a288d6804b 0x37c00f88d5116e 0x21fc3438400806b) (w 0x25441d48268807b 0x12a45bd837b007f 0x37c040898f132e 0x2194135840d01c6)) (q (w 0x16ec419830301f2 0x78c29580230006 0x21e401e8c4110ea 0x2284071403d90ee) (w 0x7c021c0c501be 0x21c443a803d01ea 0xe1c01f403d8006 0x263c06884a916f6))) (q (q (w 0x16ec011801d0102 0x20cc18180f90006 0x13fa01fc52b0006 0x344074811d07ba) (w 0x20dc21480a9083e 0x11600180570046 0x7c34e84b511a1 0x38c06f80498e16)) (q (w 0xfc620852b008a 0x3d40218048807f 0xf40018c41007e 0xcc3a58028807b) (w 0x48c2548d09070e 0xa9c00e8081001e 0x2144419830301f2 0x8c62087ab000a)))) (q (q (q (w 0x15c42488431076 0x1642580030a56 0x1407d80bd10a1 0x21143f685cf1096) (w 0xf400188491076 0x5c25280b0800b 0xc41983030216 0xe443c400f8046)) (q (w 0xc01b401790e2 0xa6295800f002e 0x37c525801f11a1 0x3c00b802901c6) (w 0x196a00bc0050a56 0x212c007885109b2 0x21242958c411082 0x1400b883b1086))) (q (q (w 0x1a443e400581de 0x4c034400f90e2 0x5e11588708027 0x107c00e811301a1) (w 0x14ac01180030852 0x1a400f88d48053 0x7c45b403381be 0xa407180df0066)) (q (w 0xe844254033800a 0x213c23f8847134a 0x17bc01988451086 0x2352019c0050006) (w 0x7c0a5803785c2 0x310400180df001e 0x213c0098850801f 0x1fb4422883b1086))))) (q (q (q (q (w 0xcc04a80e3001e 0x14620852b0006 0x273424886f6801f 0x41e483a100fa) (w 0x37c06d80e3008e 0x1c3400f86f9018a 0x21c443e887503c6 0x3104011800310e6)) (q (w 0x3c2009c5ef000a 0xb5c03b801f009a 0x2e843fc802711aa 0x404e8053005e) (w 0x1c2c389869d0006 0x9e62087350cda 0x37c0a5802b006d 0x4c2c6802701c6))) (q (q (w 0x4e0028c410006 0x2dc424885690181 0xbb4175807d0172 0x10401680010792) (w 0x14ac01180030e06 0x212442287ed0bde 0x1c2c3898847109e 0x3ec0a640279882)) (q (w 0x4c41d8843004e 0x67a009c00f000a 0x2941e4813d06c2 0x125407180c5008e) (w 0x5c00a801f0922 0x21f443f887510de 0xc3fa887310e2 0x3c00980050046)))) (q (q (q (w 0x2ccc16e800a802b 0xbec00f804d014a 0x237447588b102ba 0x232c46a8815117e) (w 0x1cd4336870b0d3a 0xeb401a80e31882 0x1a7466389a7002a 0x1400780130e16)) (q (w 0x1cec01289a48017 0x210c42788511082 0x2c3f688451076 0x14620800f0026) (w 0x1600c8005020a 0x167c2bd80b50319 0x2cc0f182c104d6 0x21c406f89770a56))) (q (q (w 0x1c344cd8981026a 0x31040018adb01f6 0x2e0028051069e 0x9ac2cf85a500c1) (w 0x1cfc06f852b05a2 0x66c07d81350e16 0x31040018adb0016 0x2e0028051069e)) (q (w 0x1002007c03b0009 0x1c2c3898bc50a26 0x1f8400289771882 0x1f443ec800f026a) (w 0xc03980050016 0x189a005c107000b 0x1dbc3b6875902b6 0x334a006c00d0eb6)))))))) (q (q (q (q (w 0x30c637400f8aa2 0x8c0028c3f0212 0x464f380108027 0x1461f80c30011) (w 0x30c09d40098046 0x8c0028c3f0212 0x5e04d8004802b 0xd5439a887b0021)) (q (w 0x30c0024011800a 0x26c00980448033 0x16a009c00b000a 0x8400180130a56) (w 0x4e00e800b000a 0x370466282051035 0x30c084812b0036 0x6cc0058313146e))) (q (q (w 0x1a6a012c023000a 0x4dc09380f30e22 0x6400340278006 0x8c0028c3f0212) (w 0x18ac071801d004e 0x4c00280210e5e 0x1c00b808a800f 0x38c005872f12f6)) (q (w 0x4c0028021004a 0x4c00388428027 0x22003c0050042 0x26c00a8007002e) (w 0x37c0154007800a 0x31043d287bb0f56 0x2600280210006 0x4e62084e91a39)))) (q (q (q (w 0x4406f801f1261 0x2400980c703de 0x2914397858d12f6 0x1c0058c410036) (w 0x14010802901c6 0x19645518d1c8013 0x1c0058c410002 0xc00d80230626)) (q (w 0xc406a4011800a 0x1cbc06385a50c56 0x14ac008875f148a 0x3104189806f0036) (w 0x1401080230006 0x2c00489eb000e 0x344bd800e8023 0x1c00180010e5e))) (q (w 0x3104005800913d6 0x5644bd84548003 0x40718a450e5e 0x310400489eb0022) (w 0x1c00580050042 0x62a000c0050136 0x38001002e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h94 h95 h97 h103 h111 h112 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2572782 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3999 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),Z2029,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z395,Z4081,Z395,Z395⟩,Z1260,Z2223,Z3578⟩,⟨Z588,Z1427,(R u63 Z2385 63),Z3800⟩,⟨(R u7 Z729 7),(R Z1768 u39 39),Z2878,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4019 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1072 u87 87) u117 117),Z2091,Z3325⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),Z2257,Z3616⟩,⟨Z615,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2488,Z3833⟩,⟨Z792,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z3938⟩⟩,⟨⟨⟨Z194,Z4040,Z194,Z194⟩,(R u7 Z1141 7),(R u34 Z2128 34),Z3424⟩,⟨⟨(R Z509 u66 66),(R Z4140 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2307,Z3670⟩,⟨Z637,(R u94 Z1539 94),Z2652,Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1882 103),Z2997,Z3958⟩⟩,⟨⟨⟨Z276,(R Z4060 u117 117),Z276,Z276⟩,Z1225,Z2172,Z3491⟩,⟨⟨Z532,(R Z4162 u120 120),Z532,Z532⟩,Z1401,Z2341,Z3758⟩,⟨(R Z694 u30 30),(R u94 Z1643 94),(R (R Z2726 u55 55) u61 61),(R Z3900 u87 87)⟩,⟨Z934,(R u98 Z1938 98),Z3113,(R (R Z3977 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4007 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R u103 Z2044 103),(R u63 Z3268 63)⟩,⟨⟨(R Z403 u71 71),(R Z4093 u117 117),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1273,Z2229,Z3585⟩,⟨Z594,Z1432,(R u63 Z2398 63),Z3806⟩,⟨Z778,Z1781,(R Z2884 u55 55),Z3923⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4025 u87 87) u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1089 18),Z2102,Z3335⟩,⟨⟨(R u65 Z447 65),(R Z4127 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1323 82),Z2269,Z3620⟩,⟨Z619,(R u94 Z1479 94),Z2513,Z3841⟩,⟨Z796,(R u98 Z1837 98),Z2968,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4045 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1186,(R u98 Z2145 98),Z3437⟩,⟨⟨Z515,Z4147,Z515,Z515⟩,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z652,(R u94 Z1545 94),Z2656,Z3880⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R Z3015 u114 114),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,(R (R Z1233 u87 87) u120 120),(R Z2193 u59 59),Z3536⟩,⟨⟨Z542,Z4166,Z542,Z542⟩,Z1406,Z2345,Z3762⟩,⟨(R u94 Z700 94),(R u34 (R u1 Z1666 1) 34),Z2757,Z3904⟩,⟨Z951,(R u98 Z1948 98),(R Z3121 u123 123),(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,Z1027,Z2070,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1282,Z2235,Z3591⟩,⟨Z599,Z1438,Z2448,Z3823⟩,⟨Z782,(R u34 Z1800 34),Z2922,Z3929⟩⟩,⟨⟨⟨Z175,(R (R Z4030 u87 87) u120 120),Z175,Z175⟩,(R u82 Z1108 82),(R Z2112 u97 97),Z3375⟩,⟨⟨Z455,Z4131,Z455,Z455⟩,(R u94 (R u82 Z1331 82) 94),Z2276,Z3637⟩,⟨Z624,(R u94 Z1529 94),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z817,(R u98 Z1841 98),Z2977,Z3947⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4049,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1191,(R u98 Z2154 98),Z3458⟩,⟨⟨Z520,(R (R Z4154 u115 115) u120 120),Z520,Z520⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z664,(R u94 Z1551 94),Z2693,Z3884⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3085,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4070 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1242,Z2200,Z3553⟩,⟨Z554,Z1414,Z2362,Z3773⟩,⟨Z710,(R u34 (R Z1729 u2 2) 34),Z2768,Z3910⟩,⟨(R u18 Z972 18),(R u119 (R u103 Z1987 103) 119),Z3194,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4015,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,Z2083,Z3318⟩,⟨⟨(R u1 Z423 1),(R Z4118 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2242,Z3596⟩,⟨Z611,Z1446,Z2458,Z3829⟩,⟨Z786,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z186,Z4034,Z186,Z186⟩,(R u94 (R u82 Z1120 82) 94),Z2117,Z3408⟩,⟨⟨Z486,(R (R Z4136 u112 112) u117 117),Z486,Z486⟩,Z1344,(R Z2297 u61 61),Z3644⟩,⟨Z631,(R u94 Z1534 94),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R (R Z827 u79 79) u112 112),Z1872,Z2991,Z3953⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4055,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,(R u98 Z2161 98),Z3465⟩,⟨⟨Z528,(R (R Z4158 u117 117) u120 120),Z528,Z528⟩,Z1397,Z2332,Z3739⟩,⟨(R Z668 u79 79),(R (R Z1628 u30 30) u31 31),Z2707,Z3896⟩,⟨Z917,(R u34 Z1924 34),(R Z3093 u59 59),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4075 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨(R Z561 u79 79),Z1423,Z2374,Z3787⟩,⟨(R u94 Z716 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2802 u114 114) u117 117) u120 120),Z3915⟩,⟨(R u82 Z997 82),Z2011,(R (R Z3201 u30 30) u61 61),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4000 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),Z2031,(R u63 Z3265 63)⟩,⟨⟨(R Z400 u71 71),Z4083,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1262,Z2224,Z3579⟩,⟨Z590,Z1428,(R u63 Z2388 63),Z3801⟩,⟨(R u7 Z735 7),(R Z1769 u39 39),(R Z2880 u55 55),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4020 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2093,Z3327⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1316 82),Z2258,Z3617⟩,⟨Z616,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2499,Z3835⟩,⟨Z793,(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4041 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3427⟩,⟨⟨(R Z510 u66 66),(R Z4141 u115 115),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,Z2309,Z3689⟩,⟨Z640,(R u94 Z1540 94),Z2653,Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),Z1887,Z3003,Z3959⟩⟩,⟨⟨⟨Z277,(R Z4061 u120 120),Z277,Z277⟩,(R (R Z1230 u87 87) u120 120),Z2174,Z3493⟩,⟨⟨Z534,(R Z4163 u120 120),Z534,Z534⟩,Z1402,Z2342,Z3759⟩,⟨(R Z695 u30 30),(R u94 Z1646 94),Z2753,Z3901⟩,⟨Z935,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4008 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R (R Z2063 u112 112) u120 120),(R u63 Z3269 63)⟩,⟨⟨(R Z404 u71 71),(R Z4095 u120 120),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1274,Z2230,Z3586⟩,⟨Z595,Z1433,(R u63 Z2401 63),Z3810⟩,⟨Z779,(R u103 Z1790 103),Z2912,Z3924⟩⟩,⟨⟨⟨Z141,(R Z4026 u87 87),Z141,Z141⟩,(R u18 Z1095 18),Z2103,Z3337⟩,⟨⟨(R u65 Z449 65),(R Z4128 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 (R u82 Z1325 82) 94),(R Z2270 u112 112),Z3632⟩,⟨Z620,(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2537 u97 97) u114 114) u115 115) u117 117),Z3847⟩,⟨Z797,(R u98 Z1838 98),Z2969,Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4046 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1187,(R u98 Z2148 98),Z3446⟩,⟨⟨Z517,Z4149,Z517,Z517⟩,(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3716⟩,⟨Z653,(R u94 Z1546 94),Z2664,Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R Z3016 u114 114),(R (R Z3963 u79 79) u87 87)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4065,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,(R Z2195 u59 59),Z3539⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,Z1407,Z2349,Z3763⟩,⟨Z701,(R u34 (R u1 Z1668 1) 34),Z2761,Z3907⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z2074,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z417 1),Z4114,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1283,Z2236,Z3593⟩,⟨Z600,Z1439,Z2450,Z3826⟩,⟨Z783,(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨Z176,(R Z4031 u87 87),Z176,Z176⟩,(R u94 (R u82 Z1113 82) 94),(R Z2114 u97 97),Z3384⟩,⟨⟨Z466,Z4132,Z466,Z466⟩,(R u94 (R u82 Z1332 82) 94),Z2281,Z3639⟩,⟨Z626,(R u94 Z1530 94),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z820,Z1850,Z2978,Z3950⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4050,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,(R u98 Z2157 98),Z3460⟩,⟨⟨Z522,(R Z4155 u115 115),Z522,Z522⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3726⟩,⟨(R Z665 u79 79),(R u94 Z1552 94),(R (R (R Z2695 u114 114) u115 115) u120 120),Z3885⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3087,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1245,Z2205,Z3559⟩,⟨Z558,Z1415,Z2363,Z3774⟩,⟨(R u94 Z711 94),(R u98 Z1735 98),Z2773,(R Z3912 u115 115)⟩,⟨(R u18 Z981 18),(R u119 (R u103 Z1990 103) 119),(R Z3198 u61 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4016,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,Z2086,Z3319⟩,⟨⟨(R u1 Z424 1),(R Z4119 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),Z2247,Z3613⟩,⟨Z612,Z1447,Z2459,Z3830⟩,⟨Z787,(R u34 Z1813 34),Z2948,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4035,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1130,(R u34 Z2119 34),Z3412⟩,⟨⟨Z489,(R (R Z4137 u112 112) u120 120),Z489,Z489⟩,(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3651⟩,⟨Z632,(R u94 Z1535 94),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1874 u39 39),Z2992,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4056 u112 112),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1200,(R u98 Z2163 98),Z3467⟩,⟨⟨Z529,(R Z4159 u117 117),Z529,Z529⟩,Z1398,Z2333,Z3741⟩,⟨(R Z670 u79 79),(R (R Z1629 u30 30) u31 31),(R (R Z2721 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨Z922,(R u98 Z1932 98),(R Z3094 u59 59),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R (R u7 Z322 7) u39 39),Z4076,(R (R u7 Z322 7) u39 39),(R (R u7 Z322 7) u39 39)⟩,Z1254,(R Z2220 u123 123),Z3574⟩,⟨(R Z563 u79 79),Z1424,Z2375,Z3789⟩,⟨Z719,Z1746,Z2871,Z3916⟩,⟨(R u82 Z998 82),Z2025,(R u94 Z3222 94),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4005 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R Z2034 u39 39),(R u63 Z3266 63)⟩,⟨⟨(R Z401 u71 71),(R Z4085 u112 112),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1265,Z2226,Z3581⟩,⟨Z592,Z1429,(R u63 Z2392 63),Z3803⟩,⟨(R Z747 u31 31),(R u103 Z1777 103),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4023 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2094,Z3328⟩,⟨⟨(R u65 Z443 65),(R Z4124 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2259,Z3618⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),Z2511,Z3837⟩,⟨Z794,(R u98 Z1829 98),Z2965,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4042,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1182,(R u34 Z2134 34),Z3432⟩,⟨⟨Z512,(R Z4143 u117 117),Z512,Z512⟩,Z1370,Z2311,Z3691⟩,⟨Z650,(R u94 Z1541 94),Z2654,Z3877⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1893 103),Z3004,Z3960⟩⟩,⟨⟨⟨Z282,Z4062,Z282,Z282⟩,(R (R Z1231 u87 87) u120 120),Z2185,Z3495⟩,⟨⟨Z536,(R Z4164 u120 120),Z536,Z536⟩,Z1403,Z2343,Z3760⟩,⟨(R Z697 u30 30),(R (R Z1657 u95 95) u128 128),Z2755,Z3902⟩,⟨Z936,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4009 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z2064,(R u63 Z3270 63)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1277,Z2231,Z3587⟩,⟨Z597,Z1436,Z2440,Z3813⟩,⟨Z780,(R (R Z1796 u97 97) u115 115),Z2920,Z3925⟩⟩,⟨⟨⟨Z172,(R (R Z4028 u87 87) u115 115),Z172,Z172⟩,(R u82 Z1103 82),Z2106,Z3339⟩,⟨⟨(R u65 Z450 65),(R Z4129 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1328 82),(R Z2271 u112 112),Z3633⟩,⟨Z621,(R u94 Z1527 94),(R u34 (R u18 Z2551 18) 34),Z3848⟩,⟨Z814,(R u98 Z1839 98),Z2971,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4047,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1189,(R u98 Z2151 98),Z3452⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z654,(R u94 Z1547 94),Z2665,Z3882⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R Z3017 u114 114),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4068,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1236,(R Z2196 u59 59),Z3540⟩,⟨Z547,Z1412,Z2354,Z3764⟩,⟨(R u94 Z705 94),(R u34 (R u1 Z1669 1) 34),Z2762,Z3908⟩,⟨(R (R Z966 u87 87) u115 115),Z1955,(R Z3123 u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z2076,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z420 1),(R Z4115 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,Z2240,Z3594⟩,⟨Z601,Z1440,Z2453,Z3827⟩,⟨Z784,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z184,(R Z4032 u87 87),Z184,Z184⟩,(R u82 Z1114 82),(R Z2115 u97 97),Z3385⟩,⟨⟨(R Z483 u2 2),(R Z4133 u112 112),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1341,Z2283,Z3641⟩,⟨Z628,(R u94 Z1532 94),Z2598,Z3860⟩,⟨(R (R Z825 u79 79) u112 112),Z1852,Z2989,Z3951⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4051,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1196,(R u98 Z2158 98),Z3462⟩,⟨⟨Z524,(R Z4156 u115 115),Z524,Z524⟩,Z1394,Z2330,Z3733⟩,⟨(R Z666 u79 79),Z1606,(R (R (R Z2696 u114 114) u115 115) u120 120),Z3886⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3091,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4073 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1247,Z2211,Z3560⟩,⟨(R Z559 u79 79),Z1420,Z2364,Z3784⟩,⟨(R u94 Z713 94),(R u98 Z1736 98),Z2778,(R Z3913 u117 117)⟩,⟨(R u18 Z983 18),(R u119 (R u103 Z1996 103) 119),(R (R Z3199 u30 30) u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4017 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z2088,Z3321⟩,⟨⟨(R u1 Z426 1),(R Z4120 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2252,Z3614⟩,⟨Z613,Z1464,Z2460,Z3831⟩,⟨Z789,(R u34 Z1815 34),(R (R Z2959 u123 123) u125 125),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4036,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u7 Z1132 7),(R u34 Z2122 34),Z3420⟩,⟨⟨Z497,(R Z4138 u112 112),Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3661⟩,⟨Z633,(R u94 Z1536 94),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1875 u39 39),Z2994,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4057,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1202,Z2166,Z3488⟩,⟨⟨Z530,(R Z4160 u117 117),Z530,Z530⟩,Z1399,Z2337,Z3745⟩,⟨Z671,(R (R Z1630 u30 30) u31 31),(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨Z924,(R u98 Z1936 98),(R Z3096 u59 59),(R (R Z3975 u79 79) u115 115)⟩⟩,⟨⟨⟨(R (R u7 Z323 7) u39 39),Z4077,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1256,(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨(R Z564 u79 79),Z1425,(R Z2377 u112 112),Z3793⟩,⟨Z725,Z1754,Z2872,Z3917⟩,⟨(R u82 Z999 82),Z2026,(R (R Z3224 u125 125) u128 128),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R u103 Z2041 103),(R u63 Z3267 63)⟩,⟨⟨(R Z402 u71 71),(R Z4091 u115 115),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1267,Z2228,Z3582⟩,⟨Z593,Z1430,(R u63 Z2394 63),Z3805⟩,⟨Z777,(R u103 Z1779 103),(R Z2883 u55 55),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1083 18),Z2096,Z3333⟩,⟨⟨(R u65 Z446 65),Z4125,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1322 82),Z2265,Z3619⟩,⟨Z618,(R u94 Z1478 94),Z2512,Z3840⟩,⟨Z795,(R u98 Z1836 98),Z2966,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4044 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1184,(R u34 Z2137 34),Z3434⟩,⟨⟨Z513,(R Z4145 u120 120),Z513,Z513⟩,Z1381,Z2320,Z3697⟩,⟨Z651,(R u94 Z1542 94),Z2655,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1903 u97 97) u117 117),(R Z3013 u114 114),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,(R (R Z1232 u87 87) u120 120),(R Z2191 u59 59),Z3496⟩,⟨⟨Z541,Z4165,Z541,Z541⟩,Z1404,Z2344,Z3761⟩,⟨Z698,(R u34 (R u1 Z1663 1) 34),Z2756,Z3903⟩,⟨Z937,(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4010 u120 120),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,Z2067,(R u63 Z3271 63)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,Z1280,Z2233,Z3589⟩,⟨Z598,Z1437,Z2446,Z3817⟩,⟨Z781,Z1799,Z2921,Z3926⟩⟩,⟨⟨⟨Z174,(R (R Z4029 u87 87) u117 117),Z174,Z174⟩,(R u94 (R u82 Z1107 82) 94),Z2109,Z3341⟩,⟨⟨(R u65 Z452 65),Z4130,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),(R Z2275 u112 112),Z3635⟩,⟨Z622,(R u94 Z1528 94),(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨Z815,(R u98 Z1840 98),Z2972,Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1190,(R u98 Z2152 98),Z3456⟩,⟨⟨Z519,(R (R Z4153 u115 115) u117 117),Z519,Z519⟩,(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z663,(R u94 Z1548 94),Z2673,Z3883⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z3071,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4069,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1239,Z2198,Z3543⟩,⟨Z548,Z1413,Z2361,Z3765⟩,⟨(R u94 Z707 94),(R u34 Z1720 34),Z2767,(R Z3909 u112 112)⟩,⟨Z970,(R u103 Z1985 103),Z3177,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1038,Z2080,Z3317⟩,⟨⟨(R u1 Z421 1),Z4116,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,Z2241,Z3595⟩,⟨Z606,Z1442,Z2456,Z3828⟩,⟨Z785,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨Z185,(R Z4033 u87 87),Z185,Z185⟩,(R u94 (R u82 Z1119 82) 94),(R Z2116 u97 97),Z3390⟩,⟨⟨(R Z484 u2 2),(R (R Z4135 u112 112) u115 115),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1343,Z2285,Z3642⟩,⟨Z630,(R u94 Z1533 94),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R (R Z826 u79 79) u112 112),Z1860,Z2990,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4054,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R u98 Z2160 98),Z3463⟩,⟨⟨Z525,(R Z4157 u115 115),Z525,Z525⟩,Z1395,Z2331,Z3735⟩,⟨(R Z667 u79 79),Z1623,Z2706,Z3895⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1922 34),(R Z3092 u59 59),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4074 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1248,(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨(R Z560 u79 79),Z1421,Z2365,Z3786⟩,⟨(R u94 Z714 94),(R u98 Z1739 98),Z2779,(R Z3914 u120 120)⟩,⟨(R u18 Z985 18),(R (R u103 (R Z2006 u71 71) 103) u111 111),(R (R Z3200 u30 30) u61 61),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4018 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1071 u87 87) u117 117),Z2089,Z3323⟩,⟨⟨Z429,Z4121,Z429,Z429⟩,(R u18 Z1302 18),Z2253,Z3615⟩,⟨Z614,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2461,Z3832⟩,⟨Z790,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4039,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u7 Z1135 7),(R u34 Z2125 34),Z3422⟩,⟨⟨Z498,(R Z4139 u112 112),Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3665⟩,⟨Z634,(R u94 Z1538 94),Z2647,Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1880 103),Z2995,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z275,(R Z4059 u115 115),Z275,Z275⟩,Z1222,Z2170,Z3489⟩,⟨⟨Z531,(R Z4161 u117 117),Z531,Z531⟩,Z1400,Z2339,Z3756⟩,⟨Z678,(R Z1631 u31 31),(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨Z926,(R u98 Z1937 98),Z3112,(R (R Z3976 u79 79) u117 117)⟩⟩,⟨⟨⟨Z353,Z4078,Z353,Z353⟩,Z1259,(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨Z565,Z1426,(R Z2381 u112 112),Z3794⟩,⟨(R u7 Z726 7),Z1766,Z2875,Z3918⟩,⟨(R u82 Z1000 82),Z2028,(R u63 Z3235 63),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
