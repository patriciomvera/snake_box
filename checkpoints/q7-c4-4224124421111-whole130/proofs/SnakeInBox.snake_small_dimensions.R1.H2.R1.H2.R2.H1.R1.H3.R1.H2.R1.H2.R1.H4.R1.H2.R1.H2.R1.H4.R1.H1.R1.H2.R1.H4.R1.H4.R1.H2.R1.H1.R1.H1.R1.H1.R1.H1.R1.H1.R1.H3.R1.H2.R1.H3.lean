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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 131957099724906) (lf 286731) (lf 286731)) (lf 3288703019) (lf 62127843418129) (lf 16980549853)) (node (lf 7674638256168252833928) (lf 92484965266054652776169490) (lf 103972048106303450790821912) (lf 3219847)) (node (lf 50031738740763) (lf 136901614297269) (lf 1908841) (lf 786462)) (node (lf 1482915) (lf 696393) (lf 132507057856721) (lf 12482953274))) (node (node (lf 11208302727) (lf 3288719403) (lf 63228026216531) (lf 3178789)) (node (lf 14161436819) (lf 3825639475) (lf 53332555816989) (lf 136349106503696)) (node (lf 10537361549) (lf 9150449853405299277976) (lf 136905372803241) (lf 1335363)) (node (lf 127005875314855) (lf 5973286983) (lf 134706483716307) (lf 128655746220096))) (node (node (lf 2885902347) (lf 35737416605713) (lf 7852499029) (lf 3178821)) (node (lf 100615582834835) (lf 30790016974886) (lf 53332488683600) (lf 128653061865496)) (node (lf 35736342749209) (lf 12550840477) (lf 129758144315562) (lf 16644333688)) (node (lf 12416524455) (lf 58829979623499) (lf 136905641320661) (lf 15435874390))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 48384350765126) (lf 3211609)) (node (lf 7969714099905612644488) (lf 66524279136309) (lf 958565) (lf 10469810204)) (node (lf 106113677861009) (lf 1135009372759752860) (lf 130307900154029) (lf 138550143057966)) (node (lf 90068884478223274941366282) (lf 15906480331) (lf 66527433523256) (lf 15704342624)))) (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 12396716465226405969936) (lf 3195139)) (node (lf 3422740499) (lf 100617462112403) (lf 136354006204616) (lf 10939924496)) (node (lf 85232590957988797898440714) (lf 101717107875993) (lf 66527500755017) (lf 16107044894)) (node (lf 98967590600866) (lf 1745101) (lf 132506990739632) (lf 126456320278586))) (node (node (lf 891803995751907463) (lf 96768768688294) (lf 102157552558725185994768402) (lf 3309861)) (node (lf 954862087519248530) (lf 12416622771) (lf 68725987057749) (lf 10200834072)) (node (lf 8117288054694580748428) (lf 3959832602) (lf 1117020816129196200) (lf 1335386)) (node (lf 127005338427527) (lf 5436416009) (lf 133605831098546) (lf 138551351017536))) (node (node (lf 13624254603) (lf 106114751783085) (lf 16443416787) (lf 3342661)) (node (lf 100065759912070) (lf 101717107957927) (lf 1859683) (lf 138548666662936)) (node (lf 53330676293663) (lf 16980074653) (lf 68726792478797) (lf 102266258800686)) (node (lf 11879653513) (lf 13758980235) (lf 134706483601589) (lf 16643981398))) (node (node (lf 3154370571) (lf 8855301943827497320616) (lf 1777753) (lf 3318163)) (node (lf 7969822190145161560200) (lf 31339772715033) (lf 57181517660230) (lf 133051376877596)) (node (lf 1335331) (lf 4362534960) (lf 1080994218401956012) (lf 12214517814)) (node (lf 129204361732267) (lf 14027432077) (lf 136905574121688) (lf 16912449632)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 1450157) (lf 14027399313) (lf 3293443)) (node (lf 10403094675) (lf 102816619585683) (lf 50583642456138) (lf 105562780467216)) (node (lf 102264984453258) (lf 136902151184565) (lf 66528037642281) (lf 11677319203)) (node (lf 30239724199943) (lf 56630687883271) (lf 1085497268139327664) (lf 136351925076026))) (node (node (lf 110511187435657) (lf 11812593830) (lf 16242073746) (lf 3244331)) (node (lf 47832447000599) (lf 1515701) (lf 105181121517887267174711324) (lf 102264782405656)) (node (lf 2080595991) (lf 12550824091) (lf 59380809351210) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 66528306159669) (lf 15704342595))) (node (node (lf 909820593553113227) (lf 97318524493969) (lf 14564368533) (lf 3342663)) (node (lf 3246879176145877778452) (lf 828762948696850582) (lf 106994141370980030466244642) (lf 95667980976156)) (node (lf 53328528777233) (lf 16980123821) (lf 110016382146554406048989228) (lf 11677679662)) (node (lf 15637749897) (lf 6241755211) (lf 1135041812513849524) (lf 15435874394))) (node (node (lf 5436219409) (lf 8855301943827363070096) (lf 53332287348809) (lf 3342697)) (node (lf 32437673631771) (lf 66524816023605) (lf 128108608643271) (lf 1335326)) (node (lf 811043) (lf 12953526449) (lf 62129722695761) (lf 126456051843126)) (node (lf 102816082649227) (lf 14027415751) (lf 2072701) (lf 16241279077)))) (node (node (node (lf 319495) (lf 1941677) (lf 1080978823225868432) (lf 3162391)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 1810525) (lf 126453501706256)) (node (lf 88521223397525) (lf 136902151184537) (lf 132506789404841) (lf 12482723875)) (node (lf 100617059377319) (lf 13490512007) (lf 63779392733266) (lf 12885639232))) (node (node (lf 1138699) (lf 35737416622121) (lf 7852433491) (lf 3309875)) (node (lf 47830836371463) (lf 1499191) (lf 53332555800657) (lf 10201284632)) (node (lf 18144022470673) (lf 12953542837) (lf 130307900137643) (lf 16107044899)) (node (lf 3825541159) (lf 14564270217) (lf 112434528969722038816768052) (lf 16912449603))) (node (node (lf 112709673787531) (lf 132503030849681) (lf 48934106587207) (lf 3244369)) (node (lf 119307817394327) (lf 100617260679318) (lf 133056612294818) (lf 10469531676)) (node (lf 53330676293649) (lf 864793395117523100) (lf 132507057873101) (lf 128654538260526)) (node (lf 58827831877675) (lf 5436448781) (lf 66528305946681) (lf 16643981402))) (node (node (lf 936836693155217544) (lf 63225878454323) (lf 48934106505241) (lf 3309941)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 127558852821190) (lf 12885426206)) (node (lf 1859747) (lf 581699) (lf 62129655578704) (lf 136351656640566)) (node (lf 6862972516324592599178) (lf 13960298694) (lf 8389558364) (lf 131956831289446))))) (node (node (node (node (node (lf 286739) (lf 133056611369066) (lf 286739) (lf 286739)) (lf 7315234859) (lf 62128917192777) (lf 139104597410012)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 103972048137830297449857048) (lf 83572547584016)) (node (lf 50031738707987) (lf 106115288719529) (lf 66528037642343) (lf 827422)) (node (lf 1417385) (lf 11953940565911115726914) (lf 132507057856689) (lf 12482986042))) (node (node (lf 11208417415) (lf 3288719399) (lf 50033618214931) (lf 3195173)) (node (lf 86321931657363) (lf 7852171315) (lf 68725718605909) (lf 138548129792016)) (node (lf 10805813389) (lf 1531963) (lf 132506789159081) (lf 704547)) (node (lf 127004935774343) (lf 7047028807) (lf 134156727894226) (lf 131954281152576))) (node (node (lf 5033385995) (lf 62126769446957) (lf 6241820693) (lf 3195205)) (node (lf 100615582834823) (lf 30790016974870) (lf 53332488683552) (lf 131951596797976)) (node (lf 53328528793625) (lf 16980074677) (lf 129207784521898) (lf 16912449571)) (node (lf 11342766217) (lf 58829979607051) (lf 136905641320629) (lf 15704342614))) (node (node (lf 2080514059) (lf 132503030800529) (lf 48384350765078) (lf 3293529)) (node (lf 7969822190145161576596) (lf 35737953558569) (lf 1892455) (lf 126454307012636)) (node (lf 88521156264080) (lf 1135012671294636188) (lf 139104396091597) (lf 102266795671606)) (node (lf 90068884532266470469812234) (lf 13758980237) (lf 136905641238745) (lf 16107044960)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 1417387) (lf 16174948557) (lf 3227907)) (node (lf 5570224147) (lf 133602945179827) (lf 119311240331416) (lf 95667175669776)) (node (lf 102814874558611) (lf 136901614297257) (lf 66527500754985) (lf 16241279006)) (node (lf 1368103) (lf 14228750536) (lf 1085497268139327664) (lf 128655343566906))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 102158438020455122562727954) (lf 3326245)) (node (lf 1237015) (lf 1482931) (lf 68725987057741) (lf 10939990040)) (node (lf 18144022454295) (lf 3959767066) (lf 1117024664621220008) (lf 786467)) (node (lf 127005875298439) (lf 7047159881) (lf 2007157) (lf 704579))) (node (node (lf 11476885643) (lf 97318524526737) (lf 14295916693) (lf 3162439)) (node (lf 100065692762246) (lf 101717107957911) (lf 63229100089443) (lf 10469228572)) (node (lf 35736342732825) (lf 12953493661) (lf 68726792478765) (lf 105564793733166)) (node (lf 15637815465) (lf 15772246155) (lf 139104933028053) (lf 16912449622))) (node (node (lf 3154370567) (lf 8855234388183685070992) (lf 53332287348821) (lf 3162467)) (node (lf 1269787) (lf 66524279136297) (lf 57181517660198) (lf 136349911810076)) (node (lf 319523) (lf 4362534944) (lf 1135037413930401964) (lf 12214550582)) (node (lf 102815948431499) (lf 15906611405) (lf 136905574121656) (lf 15435874405)))) (node (node (node (node (lf 89070240874630) (lf 138555109113976) (lf 89070240874630) (lf 89070240874630)) (lf 11879686285) (lf 16174948497) (lf 3326211)) (node (lf 12013707411) (lf 133603213631667) (lf 50583642456090) (lf 9664380944)) (node (lf 1286173) (lf 136901614280857) (lf 108807751456828358694338600) (lf 11678277678)) (node (lf 56628540203047) (lf 12027664485213765386246) (lf 1990771) (lf 138550948364346))) (node (node (lf 110512261177481) (lf 11745444006) (lf 1744981) (lf 3326251)) (node (lf 30238650327059) (lf 16443187381) (lf 139103053717661) (lf 105563317338136)) (node (lf 17594266632214) (lf 12550758555) (lf 58830449360938) (lf 15436374118)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 68727329415253) (lf 16107044931))) (node (node (lf 15944059559947) (lf 132503030849705) (lf 16443482325) (lf 3162443)) (node (lf 3246879176145877778440) (lf 101167352135846) (lf 133606435250403) (lf 100066027552796)) (node (lf 53330676293661) (lf 16980123805) (lf 110016824868412175078228012) (lf 11677728814)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 1135043461982617780) (lf 15704342618))) (node (node (lf 114910844559497) (lf 1466419) (lf 66526963769431) (lf 3244397)) (node (lf 50029859676187) (lf 35737953443865) (lf 128108608643239) (lf 11677319198)) (node (lf 1368227) (lf 12953526433) (lf 62129722695729) (lf 128655075131446)) (node (lf 129205167055019) (lf 1712331) (lf 68727329366109) (lf 16643981413)))) (node (node (node (lf 581639) (lf 15906218125) (lf 1728595) (lf 3162395)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 53332555817045) (lf 128652524994576)) (node (lf 10805813403) (lf 136901614182553) (lf 136904835915977) (lf 12483584058)) (node (lf 96218610196615) (lf 15503777927) (lf 63779392733234) (lf 12885688384))) (node (node (lf 221195) (lf 35737416622097) (lf 6241853525) (lf 3178809)) (node (lf 47832447049751) (lf 31339772796967) (lf 53332555800609) (lf 10201333784)) (node (lf 35736342749213) (lf 12953542829) (lf 129207851638955) (lf 16107462768)) (node (lf 3825606697) (lf 15638012041) (lf 112434676543674628493180980) (lf 737366))) (node (node (lf 112710479093899) (lf 106114751766673) (lf 48934106587159) (lf 3162451)) (node (lf 119307280507017) (lf 1515577) (lf 827491) (lf 10469687324)) (node (lf 88521223381137) (lf 1135012671697354924) (lf 132507057873069) (lf 131953073193006)) (node (lf 32438747488267) (lf 7315628109) (lf 66528238960728) (lf 16912449626))) (node (node (lf 936845489248239752) (lf 32439284424723) (lf 66526426882073) (lf 3342709)) (node (lf 50029859659795) (lf 94300641436780481642561560) (lf 127558852821158) (lf 548894)) (node (lf 10773348927599370633250) (lf 614467) (lf 62129655578672) (lf 138550679928886)) (node (lf 8633859947400709554314) (lf 1712209) (lf 8389492828) (lf 133056342933606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136355146301546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288702989) (lf 53331750363153) (lf 3162371)) (node (lf 5570207763) (lf 92487031319405306755432466) (lf 136903762026649) (lf 85771570872336)) (node (lf 50031738707979) (lf 106115288719513) (lf 62129454243913) (lf 15435874334)) (node (lf 1482921) (lf 1679561) (lf 132506789224625) (lf 12483035194))) (node (node (lf 13355901063) (lf 26391433527334) (lf 63227757748243) (lf 3227941)) (node (lf 99516339658901) (lf 3825639445) (lf 68725718605901) (lf 85772107743256)) (node (lf 14832378013) (lf 32439015923739) (lf 136904835670185) (lf 1335382)) (node (lf 100617059360903) (lf 5973352521) (lf 134156727894194) (lf 133053792796736))) (node (node (lf 10403029131) (lf 62126769446953) (lf 14564368595) (lf 3227973)) (node (lf 83573018345606) (lf 30790016876566) (lf 53332488618016) (lf 133051108442136)) (node (lf 35736342749201) (lf 12550774941) (lf 1941613) (lf 16912769148)) (node (lf 15637749927) (lf 12175328511995280900106) (lf 139104664576213) (lf 16107044950))) (node (node (lf 2080514055) (lf 132504104607889) (lf 48384350666774) (lf 3244381)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 57731273482311) (lf 128653330300956)) (node (lf 105563922071704) (lf 1581121) (lf 139104396091565) (lf 105565330604086)) (node (lf 102816082665643) (lf 14832771277) (lf 136905641107641) (lf 16241279072)))) (node (node (node (node (lf 1204363) (lf 138554572243056) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 14027432081) (lf 3260675)) (node (lf 3422773267) (lf 133603213615283) (lf 51133398278219) (lf 100065222246416)) (node (lf 102814874558603) (lf 136901614297241) (lf 57731273269289) (lf 16643981342)) (node (lf 30239724216359) (lf 1630279) (lf 132506990543024) (lf 131953878499386))) (node (node (lf 92919001325703) (lf 96768768688294) (lf 133604958691475) (lf 3326247)) (node (lf 30238650343447) (lf 12148170901) (lf 68725987057693) (lf 95667712540696)) (node (lf 2214846491) (lf 32438948806682) (lf 1925227) (lf 1335392)) (node (lf 6715398561535624495238) (lf 14564270279) (lf 68727597867123) (lf 737347))) (node (node (lf 13624369291) (lf 132503030849709) (lf 14832836821) (lf 3211591)) (node (lf 1253401) (lf 101717107859607) (lf 106993846205060452603936802) (lf 10469269532)) (node (lf 53328528777241) (lf 16980123829) (lf 68727060930637) (lf 11677491246)) (node (lf 12416524425) (lf 128656552321162) (lf 139104933028021) (lf 786522))) (node (node (lf 1215997189231296518) (lf 8855301943827497320592) (lf 66526426882133) (lf 3309923)) (node (lf 17044376608787) (lf 66524279136281) (lf 57181517430822) (lf 138548935098396)) (node (lf 352291) (lf 4362469408) (lf 1135039063399170220) (lf 12214599734)) (node (lf 129205167038635) (lf 15906480269) (lf 136905573990584) (lf 15704342629)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 132505178579089) (lf 3350935)) (node (lf 14161191059) (lf 133602945163411) (lf 50583642390554) (lf 9664413712)) (node (lf 414348759850500116) (lf 106115288604825) (lf 136905372803303) (lf 12214255651)) (node (lf 56628540137479) (lf 12027736542807803314182) (lf 64329148555315) (lf 12885450816))) (node (node (lf 900812294115631238) (lf 1450033) (lf 5973385299) (lf 3162419)) (node (lf 47830836371475) (lf 2007221) (lf 139103053652125) (lf 10201096216)) (node (lf 1318945) (lf 102816351084699) (lf 130307900334283) (lf 15704342563)) (node (lf 8486322024707295297670) (lf 14027399305) (lf 68727597867093) (lf 16241279043))) (node (node (lf 86321394720907) (lf 106114751783057) (lf 14832803989) (lf 3293515)) (node (lf 119307280507029) (lf 101167352135830) (lf 128658297348258) (lf 102265050841116)) (node (lf 53328528744465) (lf 16980025501) (lf 110016824881924623227781164) (lf 11677769774)) (node (lf 1400875) (lf 6241787981) (lf 2039929) (lf 16107044954))) (node (node (lf 114910844690577) (lf 32439284441139) (lf 53332287348761) (lf 3342701)) (node (lf 32437539397651) (lf 66524816023593) (lf 128108608413863) (lf 12214255646)) (node (lf 1400995) (lf 12953460897) (lf 62129722499121) (lf 131953610063926)) (node (lf 129204361715851) (lf 1712327) (lf 68727262249052) (lf 16912449637)))) (node (node (node (lf 4764917767) (lf 1433647) (lf 50033618231379) (lf 3244315)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 53332555817037) (lf 131951059927056)) (node (lf 86322065875085) (lf 7084382990303170461848) (lf 136904835915945) (lf 12885426211)) (node (lf 127005338443943) (lf 126457260597382) (lf 63779392602162) (lf 12885729344))) (node (node (lf 352267) (lf 62126769446959) (lf 7852466261) (lf 3211577)) (node (lf 47832446984199) (lf 31339772796951) (lf 53332555735073) (lf 10201374744)) (node (lf 53328528793629) (lf 12953542813) (lf 129758144512202) (lf 16241680498)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 112434676557187076642734132) (lf 786518))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 48934106488855) (lf 3277139)) (node (lf 119309428072601) (lf 35737953558581) (lf 860261) (lf 10469720092)) (node (lf 106113677893785) (lf 1135012671697354908) (lf 139104127639757) (lf 133052584837166)) (node (lf 58827831894059) (lf 14027432139) (lf 66528238960696) (lf 827488))) (node (node (lf 936845490254913676) (lf 63225878470707) (lf 53332287332377) (lf 3252619)) (node (lf 32437673615371) (lf 106115288719541) (lf 127558852591782) (lf 704542)) (node (lf 1384611) (lf 680003) (lf 62129655382064) (lf 105565599039546)) (node (lf 8633913990596238000266) (lf 62128917192781) (lf 139104664527069) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 138554169589866) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 62128917192721) (lf 3187075)) (node (lf 1812127763) (lf 102816619602099) (lf 136903761928345) (lf 9663922192)) (node (lf 85232590831888008332066826) (lf 136902151184567) (lf 62129454243881) (lf 15704342558)) (node (lf 1482925) (lf 1745097) (lf 132506990739664) (lf 12483076154))) (node (node (lf 13356032135) (lf 97318524510375) (lf 63228026183699) (lf 3260709)) (node (lf 117108525703317) (lf 7852204085) (lf 68725718605853) (lf 10200793112)) (node (lf 14832345229) (lf 3959832618) (lf 1080992019110232232) (lf 737315)) (node (lf 127005875364007) (lf 7047094345) (lf 134156727763122) (lf 136352327729216))) (node (node (lf 11476770955) (lf 62126769446929) (lf 14832804051) (lf 3293509)) (node (lf 100065759912082) (lf 30239925518358) (lf 53332220182560) (lf 136349643374616)) (node (lf 53328528793617) (lf 16980074669) (lf 68727060930667) (lf 100067235512366)) (node (lf 12416589993) (lf 15772262603) (lf 139104664576181) (lf 16241279062))) (node (node (lf 3154370577) (lf 7084346957107568115856) (lf 47834259308566) (lf 3293533)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 56631493189671) (lf 131951865233436)) (node (lf 105563922071696) (lf 35737886392352) (lf 132507057627309) (lf 12214362166)) (node (lf 96218878664843) (lf 15906513101) (lf 136904835801273) (lf 16643981408)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 16174948553) (lf 3285391)) (node (lf 5570256915) (lf 133602810945683) (lf 51133398278171) (lf 102264245534736)) (node (lf 85772310036618) (lf 106115288703129) (lf 66528037642313) (lf 16912449566)) (node (lf 56628540153895) (lf 56630687899719) (lf 132506722107568) (lf 133053390143546))) (node (node (lf 92919001391241) (lf 11812593834) (lf 14228807826) (lf 3162411)) (node (lf 47830836387863) (lf 16443154611) (lf 68725718556701) (lf 100065759117336)) (node (lf 2214846487) (lf 12550824107) (lf 59380809351242) (lf 1335397)) (node (lf 8486322024707362447522) (lf 15638012103) (lf 66528306159701) (lf 786499))) (node (node (lf 13624500363) (lf 106114751783081) (lf 16443449557) (lf 3293511)) (node (lf 48932092911641) (lf 100617327796375) (lf 106994141352965631956762658) (lf 10940022812)) (node (lf 35736342732817) (lf 12953428125) (lf 68727060930605) (lf 11677646894)) (node (lf 15637881001) (lf 5436448843) (lf 136905641074869) (lf 827482))) (node (node (lf 1187857) (lf 8855301943827497287824) (lf 48934106603545) (lf 3342691)) (node (lf 17044376608779) (lf 35737953542169) (lf 56631426072614) (lf 286750)) (node (lf 417827) (lf 35737886392352) (lf 1974385) (lf 12214640694)) (node (lf 129204227498123) (lf 8707854109071898132620) (lf 136904768684216) (lf 16107044965)))) (node (node (node (lf 188423) (lf 1417357) (lf 132505178546321) (lf 3244303)) (node (lf 10403111059) (lf 133603213598867) (lf 50033282596890) (lf 9664462864)) (node (lf 414348759850500108) (lf 136902151184553) (lf 132506789404873) (lf 12215148598)) (node (lf 88858040197222780681601030) (lf 15503794375) (lf 64329148424243) (lf 12885606464))) (node (node (lf 900812294652502150) (lf 35737416622125) (lf 6241820755) (lf 3277107)) (node (lf 30238650327047) (lf 16443154581) (lf 121510263619740) (lf 10201251864)) (node (lf 18144022470681) (lf 102816283967642) (lf 130307900334251) (lf 15704809578)) (node (lf 1384489) (lf 15638143177) (lf 68727597867061) (lf 16643981379))) (node (node (lf 95117487743115) (lf 132504104607919) (lf 16443416725) (lf 3342667)) (node (lf 101715631349911) (lf 101167352037526) (lf 133056343859362) (lf 105563585773596)) (node (lf 53330676293657) (lf 16979959965) (lf 139104396091627) (lf 126455514972206)) (node (lf 32438747504683) (lf 7315529805) (lf 66528306077753) (lf 16241279066))) (node (node (lf 792721505079361672) (lf 63225610018867) (lf 66526426882121) (lf 3285391)) (node (lf 50031738724379) (lf 66524816023577) (lf 127008828350631) (lf 12482723870)) (node (lf 1466531) (lf 106115221553312) (lf 62129454063665) (lf 133053121708086)) (node (lf 129205167022219) (lf 1663175) (lf 8389558380) (lf 128658296356966)))) (node (node (node (lf 10134560903) (lf 26941189349415) (lf 63227757764691) (lf 3326235)) (node (lf 14161240211) (lf 1482805) (lf 68725987057755) (lf 133050571571216)) (node (lf 121506572230805) (lf 9150449853405433594024) (lf 136905372803273) (lf 12886237248)) (node (lf 100616656707719) (lf 5436416071) (lf 63228495937586) (lf 126456722931776))) (node (node (lf 614411) (lf 62125695688721) (lf 5973385237) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 30239992635415) (lf 53332287299617) (lf 126454038577176)) (node (lf 18144022437905) (lf 16980123835) (lf 129758144512170) (lf 16643981347)) (node (lf 11879653543) (lf 1663051) (lf 139104933028083) (lf 827478))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 47834326425623) (lf 3342675)) (node (lf 6789122479188201341064) (lf 31339772813337) (lf 893029) (lf 10469769244)) (node (lf 106113677893777) (lf 1135012671697289372) (lf 139104127639725) (lf 136351119769646)) (node (lf 58827831861259) (lf 14832738507) (lf 66528238829624) (lf 15435874400))) (node (node (lf 936845490254913672) (lf 63225610002451) (lf 66526963769369) (lf 3187075)) (node (lf 50029859659787) (lf 101717107974297) (lf 127008761233574) (lf 737310)) (node (lf 1417379) (lf 811075) (lf 62129386946608) (lf 12482797626)) (node (lf 1417261) (lf 53331750395921) (lf 16980549869) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2a40ac4df0aa5 0x1a4211fc23f048e 0x8fe11f868b047a 0x1f9a40bc3b10715) (w 0x4ca40cc7df0a06 0x1e440a4881b8202 0x1e1240ec7d90e1a 0x134c27c481f8202)) (q (w 0x208e0a484c69043 0x1a1a412c5030bb5 0x18a2413c709080e 0x20a60bd86470cd2) (w 0x714295482b8706 0x1034208838a905b 0x191433e8672905f 0x8ca2a9c3830aa6))) (q (q (w 0x69416b483183e6 0x8f41b748338186 0x1f5425086e6906b 0x20e605d881a906f) (w 0x7cc37b483b8292 0x30416a483d8de6 0x210605582d4907f 0x210e0a481450d2d)) (q (w 0x21160bb82970025 0xa0c310867f0c69 0xb9c160428382f6 0xebc27a85288c6b) (w 0x211e15985d289eb 0x8ba424c5b70bed 0x21360f4884b849a 0x161a427c2a90531)))) (q (q (q (w 0x16fc2d348518aae 0x21562ab853c90a7 0x215e3d4833d0f25 0x1df242cc30f0311) (w 0x215e42b83530692 0x37a42dc7250025 0xd4c387485d8612 0x9841bb485f8df2)) (q (w 0x1e141a487e890c3 0x1ca6394801290c7 0x21963c1810b021a 0x4a433c7450025) (w 0x1cb4009471f8e3e 0x1c6e38d80128e5b 0xca242cc31510b1 0x25c065486984e6))) (q (q (w 0x1c5e38b801290d7 0x1f22436c1e7045d 0x21be3cb876905ce 0x1c32438c1a705b1) (w 0x1de2439c70108e6 0x21d63b6876908e6 0x1f9a43bc1c50311 0x21e63b6879b05ce)) (q (w 0x5ec31e86810c45 0x18f618682d48c47 0x18da43dc2490311 0x183e31382850c1e) (w 0xe0a392c7250311 0x1d140c4487d8c82 0x5ec30a862a8e8b 0xe0c15288288c2b))))) (q (q (q (q (w 0x18ae0f88232854b 0x21ea414c5bf0bd9 0x170c43b487b849e 0x21de0b985ed0bde) (w 0x21fe3a981f10e59 0x1692440c1f30455 0x134c29f48838b7e 0x221e0d38230910b)) (q (w 0x1ffe3ff85151019 0x1f02444c5bf0bd1 0x1632445c7c50a2a 0xb6c2f6488d8ac6) (w 0xad40e58188911f 0x224610885ed0bde 0x224e0b9817705a5 0x69c43d82ab05a5))) (q (q (w 0x69c27e487b9126 0x22560d382329127 0x1fec44bc4210fa1 0x2266210870a8ff7) (w 0xbe63f9862305f1 0x2a2311c7130025 0x47e0488455023e 0x1c2c22ac4cb0e0d)) (q (w 0x227626587e09137 0x1f3244fc2ad0151 0x8ba450c6df01e6 0x5cc0d848a383e2) (w 0x22960e2858e8363 0x16342c483b30a51 0x6641278230914f 0x30414882d49153)))) (q (q (q (w 0xec41db858e9157 0x1d3c239875e915b 0x1fa425387cc915f 0x8642a048b18dbe) (w 0xf9c2b648b38416 0xe1c1c48418916b 0x22e60ee832a916f 0x8c245dc23b06dd)) (q (w 0x19c3a948bd846a 0x11e0238076917f 0x1624460c3e70ad5 0x71c13348c38b1e) (w 0x1dac0c987d0918b 0x23260f2822e918f 0x1884465c67f0c09 0x1c32466c17b000a))) (q (q (w 0x114405448cf8b5a 0x233e467870e91a3 0x181630386050009 0x7f2303c5ab0bed) (w 0xb9c36348d38412 0x5cc0d748d585ca 0x1e440ee875e835f 0x2366207838a91af)) (q (w 0x17e246dc5450bf5 0x5e426b48dd8b5a 0x9f419b878489af 0x15142fb48df84e6) (w 0x238e173836e91c3 0x180a472c5570a7d 0x91c3f148e78b56 0x23ae0f9822e91d3)))))) (q (q (q (q (q (w 0x1be2476c5570c05 0x19c34b48ef85ce 0x180a479c70111e3 0x84411748f5856a) (w 0x8ba47cc20b11ef 0x9f419448fb837e 0x196e33f865a91fb 0x1a72329c67f0ca5)) (q (w 0x8f447fc75b0476 0x8fc47f4901843a 0x240e2a385fa91ff 0x13e2482c27305a9) (w 0x151c2be4907872e 0x242e226838a9213 0x16ac2d685e90f4d 0x9c60c38270921b))) (q (q (w 0x161c2c681cb0a51 0x24460c18320921f 0x17a42f782b30ba1 0x245623d85de9227) (w 0x9b6137818304d9 0x149a137c5011219 0x24362f485ed039e 0x8ca48bc1cb0bdd)) (q (w 0x86445a491983ea 0xb540e081b0916b 0x1aac009491b85b2 0x247615883768d57) (w 0xe0c00288cb0c81 0x232e15582988c83 0x247e13a827b1199 0x4a490c2b50ba5)))) (q (q (q (w 0x13242d2417d82fa 0x249614982d89247 0x180a493c293066d 0x3dc36d4929889e) (w 0xcc1c5492b8f76 0x24b620384c68067 0x17b2229c4530b45 0x1a32497c5e9039e)) (q (w 0x5ea498c74700ce 0x2bc099460f8c1e 0x24d614985a89267 0x177a49bc28905a9) (w 0x127c24849398b5a 0x24f626985a29277 0x180c15882190311 0x167a49fc5ed125e))) (q (q (w 0x16224a0c533064a 0x14542c7494384c2 0x108c20e8640928b 0x8d4280858e928f) (w 0x252617b836f0bc2 0x22b42c485670715 0x253607881329297 0x8ca4a7c49f0929)) (q (w 0x18fc32b48fb91f6 0x195e00283c50c26 0x25461e3855d0a79 0x15e24a9c2930b49) (w 0x14aa282c5050806 0x17242e081890ab6 0x134c1e5854292ab 0x7dc2e4829892af))))) (q (q (q (q (w 0x134c4ab85a30b52 0x15b24acc00d0e26 0x22cc1328189069a 0x22cc42c495b86ee) (w 0x257e079813292bb 0xaa44b0c55b0311 0x258e2f6892f121a 0x131a4b2c3fb07f1)) (q (w 0x25a61fc896787f6 0x25ae37987530286 0x258c23484850d5a 0x25b638985c10b4e) (w 0x37a4b4c9690ea5 0xddc05383f900e6 0x1a2c3a586d112ba 0x4d40a38149027a))) (q (q (w 0x22bc4b586ad12d2 0x1d4c379871312da 0x2564006839d0196 0x104c1a988b492b3) (w 0x4f4345874b0da2 0x130a45ac1470292 0x2ec099496b8942 0x25be0fb892692db)) (q (w 0x6844b8c51909f5 0x17140c4856d12e7 0x255c2d181ef0b92 0x255e1c4871309a6) (w 0x1ab405781430265 0x17042d38963090a 0x1d4c37989758e26 0x256c12f837692ef)))) (q (q (q (w 0x1a2c3a5830512f3 0x50c0a381490d5a 0x25dc4578969026a 0x1d4437987530202) (w 0x1d243a783890e26 0x25644ab839d12de 0x1bcc075897492d3 0xfec263875292eb)) (q (w 0x1d4c4ba88af116a 0x25a43a783f90de6 0x22d64ac8957073a 0x16ac2e285f70ec1) (w 0x256629a85a312af 0xcda45ac545116a 0x25a642285a90a6e 0x1a2c3a5895d12f1))) (q (q (w 0x50c0a381490d5a 0x1d4c05d881b026a 0x1d3c38987510de6 0xe244b4874912bb) (w 0x25d624f85f492d3 0x25de2a287510ea6 0x1d824bcc4ad0985 0x169c2d585c512ee)) (q (w 0x22d40098969013a 0x255c2d349698e26 0x15144b48747052a 0x256438988b50026) (w 0x206c3a448b58a8a 0xd2436849578de6 0x127c250876112d3 0x50c4ab84c312ef))))))) (q (q (q (q (q (q (w 0x1ab43a886f3015e 0x258c23484850ea6 0x1c4c2e085a70e9e 0x25ee16d836a92c7) (w 0x1d2c169897d8292 0x43c0c4833d033e 0x169c19b85c91166 0x1c4c49a82930a6e)) (q (w 0x25fe3798009000e 0x16ac2e289750ec1 0x260e18482d69303 0x127c2614985833e) (w 0x6242af8761130f 0x2ac05786ad130a 0x255e379871312ae 0x30c4c2830512b5))) (q (q (w 0x524356868b0e96 0x255c09a8143028e 0x25fc4c085a70516 0x1d441c485450e26) (w 0xcf436849578de6 0x130c0a4813d0e96 0x1d1c4ae874912ee 0x1bcc3a988af12ae)) (q (w 0x255e1c4874f0ea2 0x1192324c6490705 0x258c4ab495b8176 0x255e2a28959116a) (w 0x6242b681a312e1 0x13e401384fa8347 0x17140d1818312aa 0xe2426985a30b92)))) (q (q (q (w 0x68e38988b512ae 0x22d63ad850309d1 0x255649789611219 0x21124abc84f0bd9) (w 0x21641bb495983ee 0x25760ab84c290b3 0x17ba4b0c30d0bd9 0x16ac2fa49638616)) (q (w 0x25fe1ce83f892e3 0x17ea4c0c1f9000e 0x1d842a28989893e 0x68e0d1838b0aba) (w 0xb4c16a80230361 0x2636080832c9317 0x68e3a881a30ea5 0x1b424c7c4690981))) (q (q (w 0x264609a813d0252 0x11a445785ab1219 0x2544c884c30bea 0x10bc379849f013e) (w 0xe240d185450ea2 0x15743b083ed07d6 0x264e10c856c9323 0x19a433c49958be2)) (q (w 0xa9c1c185bb0c8e 0x15e42ed85e107fa 0x22bc4ca85030a0a 0x1114224890d0ebe) (w 0x1d344c8838b0866 0x68c2a285930eaa 0xb5a4c8c75b0eae 0x26443a94995838e))))) (q (q (q (q (w 0x1d2c23a895c9323 0x255418983110d5a 0x112422287130bda 0x155c3b0849f0e9e) (w 0x26442ac838b0ea2 0x99442c49558346 0x50c3a5868b0d5a 0x1c4c09a8149028e)) (q (w 0x1bcc4cbc4c310b3 0x156c24f8955115e 0x26442ab87610ea2 0x26c16a49558ea6) (w 0x13ec0e085ee9323 0x68427d49998a3a 0x16924cec51d1337 0x24fa4cfc5c30516))) (q (q (w 0x16fc1c58445088e 0x19141c1493f8aba 0x15142d589748c8b 0x1c4c0d1893f0ec2) (w 0x10bc1c4899292eb 0x134c4ba85a50142 0x1c4c0d1893f12aa 0x13fa49fc7510ea6)) (q (w 0x20b427f49758736 0x22bc230482d89f2 0xe340d1841b0e9e 0x2554269893f105a) (w 0x14542f4493f8ea6 0x127c45789969343 0x1d444d086f30ea6 0x1d841c584450892)))) (q (q (q (w 0x24fc2ab855b0ab2 0x180a0d1c9550346 0x22441bb493f8b7e 0x524356874b0632) (w 0x131423481350286 0x2246389849f0982 0x149a4aac13d0985 0x268e2f78997838a)) (q (w 0x169a4d2c5ab0bf1 0x24324d3c5c30516 0x13a4234857112e2 0xe341fc49a992b6) (w 0x22441fd89a91357 0x26a624f87570eb6 0x24342f5830d0915 0x14042b885f50b56))) (q (q (w 0x26b44d584e8935b 0x1d5c3ad889107f6 0x1d4c4d48747093e 0x1bcc29e84c90e9e) (w 0x26a60d1838b078e 0x1d424d6c1010929 0xcbc4c049a99352 0xf7c1f288b30a82)) (q (w 0x1d842df893f0b4e 0xe2c0d187131352 0x191e32383829303 0x26a62d584c90b45) (w 0x26be281882509d2 0x168c2d482af0ba5 0x26ce16b87469363 0x239a4dac4990c05)))))) (q (q (q (q (q (w 0x239e26088250932 0xfe22a9c2070aa5 0x51c1c6868b081a 0x127c1e384c3135e) (w 0x26de3af87570de6 0x26bc1c6896511cd 0x22bc4db8761078e 0x1d4c3af875b0eae)) (q (w 0x1d440d1838b1302 0x259620a858c91cf 0x22cc2c385210311 0x169c1ef83e50556) (w 0x255a4c0c5bf127e 0xa3c261895788d2 0x170c4d385a7051a 0x1484104818910b2))) (q (q (w 0x1bcc2a085870b1a 0x1d8424f83c70816 0x68c1c588e71302 0x169a4c0c7530e26) (w 0x25a43a449af8556 0x243a4b4c10101e6 0xe2c0d189810816 0x1d2a473c75111ce)) (q (w 0x994345498186da 0x26de0a481470e96 0x11a437981430985 0x243424286ad121a) (w 0x255a4dcc49f0b82 0x130c4d3828d051e 0x148410489b70312 0x22441fd85870b1a)))) (q (q (q (w 0x1bcc24f85a70e26 0x17a41fd898e9123 0x116427485010b0e 0x26dc24f893b0986) (w 0xefc1f986f30b1a 0x68c4dc88910a82 0x239c2e085a30992 0x22463a987570e9e)) (q (w 0xefc4abc0f70929 0x6241a388b30e92 0x12cc155892f0da2 0x1d8449f8499089a) (w 0x169c0d187131122 0x1d2a448c8e70b82 0x22443a8498f86a2 0x26de412875a9123))) (q (q (w 0x1d5a45ac8b50ead 0x52426149b7936e 0xaac0c449b9893e 0xb6c1bb825b04be) (w 0x51c3a5868b0bc2 0x1c4c4c389b9026a 0x12cc4aa86d09373 0x26e43b086030932)) (q (w 0x25563ab875b0a06 0x104c3458147098d 0x22bc4aa890f07f6 0x169c3a886f30ea6) (w 0x68c47388910ebe 0x26e61fd84c092ab 0x1d4424f89b7121e 0x17143b08753115e))))) (q (q (q (q (w 0x22443af89550b56 0x1312448c1a311ce 0x126426248e7893e 0x26ee280858892ab) (w 0x26f6197820b03f1 0x161a4dfc3c70715 0x13c4de49c18a2a 0x221429e87130b52)) (q (w 0x68e0d1889109a6 0xb4a389c9b70ebd 0x17b2448c2d50046 0x24c44f49c3860e) (w 0x13560bc84d48127 0x6b214ec1770539 0x5cc0da41ad82e6 0x13660bc84d8836b))) (q (q (w 0x7e214dc1770535 0x5d40fe41f982ea 0x7ee0ba81fa83fb 0xa620d9c1730365) (w 0x5dc427429982ee 0x227e1b288fe909f 0x26f2469c17511a5 0x5b40f048ff82ee)) (q (w 0x16ee27085ba83c3 0x78a1e2c37b0789 0x137428941e382da 0x16f627085bc8a27) (w 0xa122dcc4e10b71 0x5bc140428582de 0x65e0b581968503 0x15422aac4df0aa9)))) (q (q (q (w 0xdf4215455189be 0x10a61be84288857 0xe4a1cac3790729 0x5c4267439386f2) (w 0x13360b884cc899f 0x2612268c17109a1 0x5dc46549858186 0xa0e0b782829197)) (q (w 0xbe243dc37110f5 0xdec32b42f98e7e 0x251e1be89468caf 0x12308c6110009) (w 0x182400246138c26 0x182e30580048c13 0x5ea002c60d0009 0x18940bd460d8c42))) (q (q (w 0x1896313817a8c43 0xe0a0bdc62902f5 0x19fc33543838c86 0x18a633f864a8c4f) (w 0x186a30cc67f0c31 0x19fc317461b8cfe 0x182634086088c5f 0x182a1c1c6810705)) (q (w 0x19f4310460b8cfa 0x190e33e86448c43 0x1892002c6770009 0x19a432746258cee) (w 0x192e33486548c8b 0x199a327c6690cc5 0x19a430846558cd2 0x191e33486468c23)))))))) (q (q (q (q (q (q (q (w 0x18b230fc63f0c3d 0x18fc319462d8c7e 0x184e31f86128c67 0x4a0b9c1730025) (w 0x5e400941818302 0x5a60b4801282f3 0x4a0bac1750025 0x5fc009417782ee)) (q (w 0x18fe390801282ff 0x4a331c72f0025 0x1ccc00946678de2 0x19ae39e80128cd3) (w 0x4a33bc73b0025 0x1d04009467d8d9e 0x1a0639b80128cff 0x622009c6890025))) (q (q (w 0x3c0c4400b8016 0x460088188801f 0x13320c4c37f099d 0xdfc26844cd86fe) (w 0x62626d8188899f 0x133a266c4db0999 0x71427a44cf89b6 0x11dc236864689a3)) (q (w 0x13d607b832888db 0x1a26007800b02ed 0x1692367c1011265 0x20aa378c42f0142) (w 0x246a390c5090a16 0x7ea397c0090136 0x3404f83370416 0x18e630886388e67)))) (q (q (q (w 0x25b2236c46d02f5 0x111c229473781e6 0x169422485a8888f 0x15a610c856888a7) (w 0x10ba39dc5c11341 0x6ac16b473d8136 0x4400586228e83 0x106c2d34623801e)) (q (w 0x26f60ec882a9237 0x1f2491c2731245 0x240c3ad49c5846a 0x13cc16949c78eb2) (w 0x8d41b649c98bd6 0x273628a858f1397 0x273e1c680ab08cd 0x27462fd85450b19))) (q (q (w 0x17e427a85970925 0x2756210849293a7 0x4ca4ebc5450a79 0x83c2b649d98156) (w 0x2c423149db8a86 0x277e2d5859893bb 0x24ca4f0c5470bed 0x153441549e3827e)) (q (w 0x84413549e58a9e 0x19441ca426b86ee 0x3ac09946518c26 0x15a62b4860293cf) (w 0x156c2c449e98b96 0x27b62d585ec93d7 0x274a4f7c5f905b6 0x17ba4e9c4a701ee))))) (q (q (q (q (w 0x129c24949f1860e 0x28439749f381e6 0x27d60a984c28e5f 0x12ce25984b50715) (w 0x52436883530e95 0x27e637989f7827a 0x24a24c1c1a11305 0x250424b4929889a)) (q (w 0x13ec0df858e9283 0x27f60ab836a93f7 0x1b422a8c6730aa1 0x16224ffc74b069e) (w 0x1d2a500c58d0766 0x134c4d84a0386de 0x281e269853c940b 0x176c2f082a70b75))) (q (q (w 0x28262e385a48b77 0x10aa505c38d09f1 0x283623084650116 0x12c2507c25f0c45) (w 0xdda332c6430cca 0xf6c2a94a1184ca 0x14ba2a9c5790afe 0x19c21e8c3db07a2)) (q (w 0xe1c0d1452f8c2a 0x82c0fc4671940a 0x13fc1d784fa9427 0xcdc155829a875f) (w 0xec41db8850942b 0x91417a8368942f 0x17662ec85f89433 0x15e2399c0a10e65)))) (q (q (q (w 0xa4c169454d8a9a 0x287630a867a9437 0xb6c50fc5ab0bd5 0xfec2624a218bf2) (w 0x7824e6c9cd1447 0x6b2512c6210c62 0x289e27d84f9004e 0xb6416b82a90539)) (q (w 0x263e0a9898e9453 0xb6c515c4690bd9 0x28be1b584c3145b 0x28c621280b508cd) (w 0xe2a519c5590a79 0x146c27c4a358a3e 0x121c242838a946f 0xd3c1a58a0e9473))) (q (q (w 0xdda507c31906ee 0x11a42614a3b8632 0x11341f28816947b 0xe1c28f891287cb) (w 0x173418d8622902f 0x154c28085e90bde 0x10ec23a84710d5a 0x1d343aa84c5098e)) (q (w 0xc642f745538be2 0x173418085ea947f 0x290e2ba85fa9483 0x17b2522c29105b1) (w 0x71c2f74a478602 0x29262ab85210b12 0x14fa525c02f01cd 0xd5c3114a4d8992)))))) (q (q (q (q (q (w 0x109c3094a4f86aa 0x19243a4894103be 0x1d5424e849b12ee 0x250629987110e9a) (w 0x1b42528c4f305ad 0x2942529c4a106ae 0x170c52345e78bce 0x29464cc8a26948f)) (q (w 0x29562508a4f0da1 0x293c311898f0da1 0x30c3a0498f8562 0x170c14685a68e83) (w 0x296602e807694af 0x168a4c7c98f0989 0xa4c4c546f18de2 0x2976098849294b7))) (q (q (w 0xe2a52fc1cb0a4d 0x83c0fc4a618ab2 0xe1c2e5890c94c7 0x21f432983c4921b) (w 0x148428a81b094cb 0x14041c884e894cf 0x16ac04685e90c0a 0x29a626585990b3e)) (q (w 0x16642cf82a30b79 0x29b62e5838a94d7 0x280e16d83191405 0xb6c18c836b0e95) (w 0x29be2fc85ab0bda 0x156c538c25d0b19 0x277623a89dc94e7 0x29462f7830d14a1)))) (q (q (q (w 0x1ab45288515138d 0x27a41c54a7588ea 0x29de23a84c293d3 0x118c230801d0729) (w 0x28ce1e38a3294f3 0x185225bc387096d 0x13aa121c243048a 0xb0a285c50b031e)) (q (w 0xa841414a7b8b2e 0x29fe216838a94fb 0x2a0632386790b71 0x22d21efc3df1215) (w 0x16e245ac9b71352 0xb8c0bd490b943a 0x263c25f836a9353 0x1ab418c874b05b6))) (q (q (w 0x11a449785ed08ea 0x236620588d8931f 0x155c50b89290715 0x285e0e3858e936f) (w 0x28761c283890911 0x250a3a3c96d0e8d 0x16ac2d349438a32 0x241e28b89069507)) (q (w 0x124c542c0ff14c9 0x24ec238846b07fa 0x1d5421084c311ce 0x1d4437987530e9a) (w 0x1d6c3a7875d0ec2 0x23743af4a878a5a 0x21f453487569513 0xff41e18a750926))))) (q (q (q (q (w 0x24ec234847108d6 0x1d6426c84c311ce 0x1c443a68755150e 0x1d6c544874f0842) (w 0x1d4c3a887610eba 0x1d2c50786d094d3 0x52409e86ad0d16 0x29a409a8143028e)) (q (w 0x1d8437987531512 0x18dc1404a698eba 0x11d453786ac8503 0x1d843a9898708d2) (w 0x294231bc74f0ea2 0x22bc4c34a518a2a 0x1d443b087530c6e 0x216409e89fe8c6f))) (q (q (w 0x1d4c53486370292 0xf3c54249ff8de6 0x1252534c4910926 0xe4430980ff007e) (w 0x19c445a86490eae 0x1d5420d8423083a 0x19c63af87110e9a 0x118c45ac12b0925)) (q (w 0x13041fe84030ce2 0xd3c42c89c70eb6 0x1d2c3688a0f115e 0x52409e86ad0d16) (w 0x18dc09a8143028e 0x1d3c3a9876113fe 0x131231bc7510de6 0x130c238846b14d2)))) (q (q (q (w 0x10843a687550a5a 0x4c400d84668ce3 0xf0c07d86490c26 0x1314248849307fa) (w 0x1d64261847108d6 0x1084388874d0eaa 0x19c63a786710eb6 0x280c5198a6d0bd9)) (q (w 0x145428f823509ae 0x13141fd88510b1a 0x11d435688af0aae 0x1a2e3a784c308d2) (w 0xf0442cc6470cf1 0x1d5c265849114d6 0x11ac23a86ad14a2 0x11a423988af08e2))) (q (q (w 0x1a2c3ac84d90986 0x1d543ae84210ce2 0x1d44379874f0e9a 0x16fc4c746718be2) (w 0x19c43a784c3115e 0x18dc4fb87530c6e 0x13f231bc7530de6 0x1d42338c1ab0736)) (q (w 0x18dc3a98761093e 0x14fc1e581f88d17 0x155c52989770a7a 0x13e41db882c8ec3) (w 0x21f43148a78931f 0x27de20184c6938f 0x27fe2638403138d 0x280e3a687550eb6))))))) (q (q (q (q (q (q (w 0x1d4c31b849b093a 0x1d443ae874f0842 0x13244ef4a0f89c6 0x1264507876111da) (w 0x1d3c21087530c6e 0x283e34587510eba 0x1bcc04380ff0c25 0x19241fc83bf092e)) (q (w 0xfec201801d071a 0x1d6c263846308c2 0x1d5450784d70ec2 0x127434587110e9a) (w 0x10843a986370936 0x283e3a8875d0e9e 0x12843688519149d 0x13ec0df8a5494d3))) (q (q (w 0x280c4b38a690b1e 0x126c24e868b09c6 0x1d3c21087530c6e 0x283c26c87510eba) (w 0x25041e1861294df 0x741c780890c92 0x132c23184610b3e 0x283c3ac8a6f0eae)) (q (w 0x1274388874d0eaa 0x10843a986370936 0x763a8875d0e9e 0x14744a0c31b0bdd) (w 0x1d4c31b8a55141f 0x1d842a9875a94df 0x1d4c345852d14a6 0x132c53545538c6e)))) (q (q (q (w 0x1d5c26b85530eb2 0x191c356867914de 0x11cc457847108ea 0x108400e84690972) (w 0x1d4424e849b0e9e 0x18dc3a9874d0eaa 0x763ae868b0be2 0x188a2a9c397146d)) (q (w 0xebc15784f9038a 0x68c2d485a3072e 0x103c42846ad89a6 0x168452781a30a46) (w 0x1b4424c876111da 0x106c4ff440f8942 0x1d343aa84e30d5a 0x1d6c529849b093a))) (q (q (w 0x18dc345801d081e 0x141c0cb45a18ea6 0x117c05c84e909de 0x65e247896d0266) (w 0x184c1df80ff092d 0xe341c880b507f2 0x133c0cb846108c6 0x192443e862d0c4e)) (q (w 0x1d5426383fb0806 0x742c987110e9a 0x1d4c31b849b093a 0x1d3c37985a10eae) (w 0x1d44207875b0a5a 0x1d4c31b868b003a 0x189c0c48532832f 0x100c4a3887d007a))))) (q (q (q (q (w 0x123c09984c70172 0x1d543ad8a03091a 0x742c987110e9a 0x1d4c31b849b093a) (w 0x626379874f0eb2 0x4cc4b680ab1365 0x29544b481bf038e 0x1d1a207ca690b1e)) (q (w 0x13f452a89690342 0x1bcc3a7840f07ea 0x1a2c271818914d2 0x1c4a0c4c7530c6e) (w 0x1d22207c5ab0b7e 0x25dc2d2896910d2 0x188c1308980891b 0x161c2c78565046a))) (q (q (w 0x103c3af85db0a02 0x12342d585bf0b8e 0x62426a84c707f6 0x18dc00e868b0de6) (w 0x6263a881970ea6 0x22bc2df892f14a9 0x1a2c00e875108d2 0x763a981890c6e)) (q (w 0x131c2f0857706dd 0x65e21084628313 0x1a2a207c42108c1 0x763a9801d13f2) (w 0x99a246c27305a5 0x17342f642678422 0x161c2f186028a0f 0x113c2e845778ac6)))) (q (q (q (w 0x17aa316c5eb0b43 0x12b42fc4637856a 0x1ab60ea85308d17 0x1b462db85b513c9) (w 0x20b2388c0f70925 0x26c0b9471389a6 0xd2436947478046 0x1d2624f84a10ef6)) (q (w 0x8141ec843f0549 0x45608b81150376 0xcda102c2f70ef1 0x11fc4c342a583e6) (w 0x10fe269854287b3 0xcac3a6c1d5045d 0x143c28889e48eab 0x1d66178836a8eaf))) (q (q (w 0x1d6e1b582a70bf1 0x1d7611b82390c19 0x18423afc06b0c09 0x27d23b0c0fb01fe) (w 0xbbc1b5482d8942 0x223620a888c92d3 0x25de11b823902f5 0x1c5a4c0c2ab066d)) (q (w 0x8aa38bc011001e 0x128424949b384ae 0x1c5e005871693f3 0x27fe22784450b45) (w 0x8ba501c1f500a1 0x134c4ff4a3784b2 0x294e222842e949f 0x295647d81b30465)))))) (q (q (q (q (q (w 0x8ca534c03f0cad 0x8c2469c23111a6 0x67427d4a6b84b2 0x1cf6222873c94df) (w 0xdda42cc8590b75 0x2a1612f8a75862a 0x2a1e1a7834b0e2d 0x276a544c1c50365)) (q (w 0x16924edca0709a6 0x8aa545c28d0b86 0xce438b4a8d833a 0x8442c64a8f8676) (w 0x2a4e07b88b89523 0x166a54ac1510d95 0x83c1174a9784fa 0x60c12688a69533))) (q (q (w 0x2a7604c81769537 0x234a2a5c54b0bed 0x69c16b4a9f834a 0x5d40b982329543) (w 0x2a96172836e9547 0x13e427f81c50359 0x1f542098694835b 0x1a5a553c23d0476)) (q (w 0x8f411d87e30826 0x2aae131807e9553 0x298e2a18a630a79 0x1672556c3b709f9) (w 0x14042bd4aaf84fa 0xb02559c5ef1563 0x136c4664ab584fa 0x101c40448cd86fe)))) (q (q (q (w 0x2ae611d836c956f 0x894193818b0919 0x2aee28a84fa891b 0x2af62d6847f0bbd) (w 0x2ab255fc275064d 0x22b45304aad872e 0x2b06265859a94c3 0x1bc2561c51f0b0d)) (q (w 0x2b1e4ff8ac58b7e 0x213c15483470d11 0x28456385ed125e 0x2b1e2df85a50b46) (w 0x2b2629f83e10a85 0x118a565c9ff0de1 0x51c3484acd8176 0x17aa567c79b0df2))) (q (q (w 0x156c29f4ad1838e 0x2b5610c853e95a7 0x24bc154868903da 0x169405085ed109e) (w 0x1b9a56bc5a31596 0x264c29f4ad981e6 0x9543d24adb9592 0x2c3354add8d3e)) (q (w 0x9240054adf801e 0x9243444ae1849e 0x2c38d4ae3849e 0x2c3334ae5801e) (w 0x8aa573c011001e 0x3c005817502e6 0x2b960088ae495d3 0x8ca574c01115d1))))) (q (q (q (q (w 0x4438f4aeb834a 0x7940f8800b15db 0x2c0078aec95df 0x69406182d895db) (w 0x1694229884695e3 0x2bce1058336908f 0x13fa57ac39b0051 0x134c27d4af789a6)) (q (w 0x71c0e0822a95f3 0x2bf61c684fe95f7 0x2bfe20d85a90f49 0x234a580c2190c05) (w 0x2a6a581c23303d2 0x157c29f4b058aca 0x8c2584c1e9160f 0x2c360e38b0b8382))) (q (q (w 0x2c3e24f84a10dd9 0x1b52588c17305b1 0x1622589c7850942 0x127c3bd4b158aae) (w 0x1b7425687da962f 0x16b434f4b19961e 0x234406f4b1b8d46 0x66c11848d181ce)) (q (w 0x20c258fcae7163b 0x16ac48d4b218046 0x22c658c88b09237 0xdda591c1f315f5) (w 0x151c3834b25862e 0x8ac0f988c2964f 0x2cae25686ca9653 0x5d2596c1a90461)))) (q (q (q (w 0x8bc0f281f1163e 0x2cbe0118230963f 0x2cc6129824d15cd 0x2b4a599c2151191) (w 0xedc4cb4b3583d2 0x268a4cbc5eb0bda 0x265c2e8844f070e 0x2cde281857a9347)) (q (w 0x98c5734b39847a 0x6fc5734b3b84ba 0x2cf62c3858f0aca 0x162259fc2b511d9) (w 0x82c1174b418a2a 0x2d1625084c49687 0x1a1c0a787010dfe 0x1be41ab86cb07f6))) (q (q (w 0x17aa0a7c41306a2 0x18044974b478562 0x2d262908a168c03 0x17f42c34b4b87ca) (w 0x18041f28b4b0bd6 0x27f435345fd8a42 0xb6c18b831b0df2 0x27f2300c5210bd6)) (q (w 0x158c51c86a705ca 0x8d42c44b4b8dea 0xd24365815306da 0x259c2c84b4b9696) (w 0x1b2c0a9836d046a 0x22b41c545918692 0x2d3644d859a92cf 0x13ec169870504e6))))))))) (q (q (q (q (q (q (q (q (w 0x158c26c8967037e 0x164438585210aae 0x2d2c2f285ab08d2 0x148430085bf0b96) (w 0x164419f86f88b23 0x23642c745918e02 0x24bc2f785cb038e 0xd0c57385210b22)) (q (w 0x1c1413e8b4c8b23 0x70418584fb0dea 0x148452485ef09b2 0x17962df870b0b56) (w 0x1bda300cb4d0e15 0x179649785910bca 0x259e2e682b10bd9 0x20aa2f2c5e515ce))) (q (q (w 0x13a40ec82f3071e 0x130c1ea853106d6 0x1b2c37c814b098e 0x27fc1aa834d1136) (w 0xe2c37e86a70866 0x180c2a285631472 0x11a438186fb0dde 0x147c380829f0a02)) (q (w 0x178c476870709aa 0x1be20a5c5150e0a 0x12cc365834d13ea 0x2b9c380814b0932) (w 0x164437b85210a3e 0x2d1a0a5c5e508d2 0x17f457344338b9a 0x1be22fec14b0866)))) (q (q (q (w 0x17ac16d831713fa 0x158c51c86a70e02 0x77429849f58c06 0x1c14379889b168f) (w 0x2cf427d85451662 0x16fc26c85870b1e 0x1bdc428870713ea 0x17ac2e588d893eb)) (q (w 0x131a59ec9f5038e 0x17ac18b86f902ae 0x2d3618b85ea9697 0x1a9c38085cb1695) (w 0x16242b18a390716 0xec41fd8469167a 0x17942c88ae713ea 0x52c21985fd0296))) (q (q (w 0x10ce44d87048297 0x15e22c8c4170715 0x127c37f45e58a8e 0xedc1d688208bfb) (w 0xa640068a629137 0x2b9c4fac1a1033a 0x168c2d485c312b2 0x106c2304a6389a6)) (q (w 0x134c564846914c6 0xf1c50385610dfa 0x178c27d8a4f0716 0xe6c1c684d31596) (w 0x266457345e3872e 0x1bc2565c4d30b86 0x2b9a59ec4d30712 0x276c563828b133a))))) (q (q (q (q (w 0x28433383cb167a 0x178c56585a51342 0x29fa2f1c39b09a6 0x7bc5038667078e) (w 0xe5c1cd85e3041e 0xe2c21686668bc7 0x178c2a18ac90796 0x178e1cb839b09a6)) (q (w 0x2b9c53fc51d09f5 0xf1c503856114c6 0x17042e1838b1592 0xe6c26985e30b46) (w 0x248437845e3872e 0xe241e38a070aba 0x11cc230492189a6 0x1bf420d870114c7))) (q (q (w 0x14644fa84fa9597 0x276c107895915ce 0x25662698a070a86 0x2cc457385190b15) (w 0x162e29c88ff166a 0x2b4c573851913f5 0x289a2c5c3cb0b16 0x23fe0c181e90a56)) (q (w 0x67427d81cb0461 0x23fc57381f913eb 0xa542c58993110a 0xfc41e58667108a) (w 0x168c2e485c512b2 0x24841c584531596 0xe6c1cb85e30e1a 0x22121cbc38d09a6)))) (q (q (q (w 0x2b9c2af83f18416 0x2b1c2d2828b133a 0xe2a2c5c4d30b7e 0x276a28bc5590a2e) (w 0x171c28b852b070a 0xa2c2d284530b86 0x7bc50381ad15ce 0x714003804f03ea)) (q (w 0xe5c41084d309fe 0x199c0d481f88bc7 0x168c2d280a1051a 0x134c27f8187056a) (w 0x2b9a2f1c5e3072e 0x13fc0e285e30416 0x178e1cb882109a6 0xb020a7c14f0b19))) (q (q (w 0x8c07286a705da 0x13fc0c5821d035a 0xf2c33341ad8dea 0xab40d686f30352) (w 0x1694139828b0552 0x263c57383bb0b8e 0x155c2af870d0a56 0x208427f81c50b16)) (q (w 0x178c29f8543072e 0x178c56d41ad89a6 0x114a0d6c1ad09a6 0x2b4c28b8ae70556) (w 0x208427f81c5035a 0x134c2f1853f072e 0x2b9c1478452835b 0x13fc0e28ad30a2e)))))) (q (q (q (q (q (w 0x178c29f83971042 0x1c4a156c1ad09a6 0xe2a28bc3870b82 0x157c28b89b10a36) (w 0x28414785a315ce 0xe5c41084ff038a 0x134c2f18ac90a7e 0x174a0d6c2ad035a)) (q (w 0x15b2147cae70abe 0x146c14781870b8e 0x6b42d284530716 0x178c29f8ac9055a) (w 0xe5c41084ff038a 0x13408841ad89a6 0x11cc2f7870c809b 0x61c1af428f88d2))) (q (q (w 0xc1c16942ad86ba 0xd7e0ab8aa486bb 0x8ba1cbc4cb09dd 0x22bc3a945178492) (w 0x178e1d9852a8b17 0x1c4e239847b0d75 0x1c4c36384750fcd 0x1ef423f86b69043)) (q (w 0x23fe1818376915f 0x2a642c44921849e 0x22bc3e44959849a 0xabc16948219042) (w 0x1b1423a87e4931f 0xb4c04c829c9327 0x11cc3d349b185ae 0x27ee0f4822e93b7)))) (q (q (q (w 0x2a661a7834b15cd 0x1c2a565c1f5045d 0x2cf63828b31835a 0x230c2f5844f14c1) (w 0x7141184a618bde 0x230a5a7c1cb1697 0x17bc4104b518a42 0x5643804b5388d2)) (q (w 0x17e2421c8430d0e 0x173c1c54b55893e 0x2d6605280e896af 0x2d6e32480690c25) (w 0x2d6651c831316b1 0x2d761c283890915 0x2a12567c843159d 0x1c4c4574a8582c2))) (q (q (w 0x1a2600886888e27 0x2a02457c1711199 0xdec53248cd89c2 0x2a060a9897894cb) (w 0x27925a8c18316a1 0x13743ab49e589be 0x1b4626f86d08eaf 0x322390c4dd0e41)) (q (w 0x584063c0c70012 0x182c30b806c8193 0x1fa409e86ec80db 0x114c2e985a48c2f) (w 0x2d860d28a2896bf 0x13aa5b1cb4f15d1 0x83c0fe4b658996 0x15aa5b3c539009e))))) (q (q (q (q (w 0x62c118456b870a 0x2dae33784ce96d3 0x19025b6c2ab05a9 0xbf43114b6f884a) (w 0x240d84b718606 0x6644534b73853a 0x14a25bac231034e 0x69c4cb456b8ad6)) (q (w 0x2bb40f3817e96ef 0xb5a5bcc28b052a 0xebc2954b7b96ee 0x17403e43af89f6) (w 0x14f402781f896fb 0x13c10481f896ff 0x144a0fcc885140e 0x6fc4d845138a5e))) (q (q (w 0x281e28a85ea8a5f 0xb4a5c0c38f128d 0x2b242b64b838516 0x445514b858a7e) (w 0x93c5708b87801e 0x4433f4ae18492 0x1ef25c4c00b001e 0x1f945c5c7cd032e)) (q (w 0x1f1c2d687ca971b 0x2e460f2884a971f 0x43a0a7c565029d 0xeec01b4b93812e) (w 0x2e5e2098162972b 0x2ba21f6c3ed00c1 0x16225ccc33b0672 0xa4c4234b9b8a6e)))) (q (q (q (w 0x2d7c0d084d4973b 0x16625cfc2931436 0x6fc50d4ba18842 0x16b456f4ba394b6) (w 0x3c008867f10ce 0x440bc4ba58016 0x1a225d3c00b001e 0x440b94ba9850e)) (q (w 0x20342d688089757 0x2ebe0578196975b 0x3be07780ed0c25 0x14e0218053022d) (w 0xcec19c825f15cd 0xbc573411786ee 0x45c3434bb180fe 0x54c37c813502a2))) (q (q (w 0x5461a28ba8822f 0x97c5d44bb3866e 0x25c19b4bb584b6 0x286c01182d4812f) (w 0x2ea416a4bb78526 0x19225dcc023033e 0x6941184bbb8486 0x2efe23d8196977b)) (q (w 0x17b25e0c1f11129 0x166a5e1c5cb089a 0xec42f744338866 0xe641fc4bc58766) (w 0xa4c14385d0978f 0x2e1410a853e8ba3 0x2f2e0cc82309793 0xb4a2b5c56b1185))))))) (q (q (q (q (q (q (w 0x6845d44bcd834e 0x17e25e7c2d505ae 0x14fa48dc4931236 0x180630088e191c2) (w 0x14844f8c62d13e1 0x2f4e1278a8c97a3 0x53408b83150d4d 0xce4573833d0d96)) (q (w 0x11cc26141178676 0x24ba5ebc6fd17ab 0x2f662618469134a 0x45c5ec8bd70e19) (w 0x12b419d833915ce 0x1b2c19f870f0e02 0x6b43834117867a 0x16842f74bd78e16))) (q (q (w 0xc5c28e8bd98bd6 0x2f4e0f98bd297b7 0x27943ab84770bb5 0x2f7613e82c288ef) (w 0x17ac5a68311174d 0x3c00886aa969b 0x2c34046ab8016 0xb5a5efc011001e)) (q (w 0x5d25f0c3090332 0x16225f1c0110016 0xb4a5f2c5eb0bfe 0x3c436e4be78512) (w 0x289e28a8a2697d3 0xc9a50fc501143d 0x2fb613e8beb83ba 0x2f7c5f689b30c45)))) (q (q (q (w 0x5d419f8ae511ca 0x2e9c344888315be 0x44007800b02e6 0x1c5a4d9c34d06a2) (w 0x2c0b989b305a6 0xd4400786890022 0x16fc2f549b3869a 0x14841308be497db)) (q (w 0x4045f449b39366 0x2b940c98ab497cb 0x19a44418adf067e 0xc1c38b82db02ee) (w 0x26cc1888317174e 0x26cc18b83110016 0x26cc1888317001e 0x26cc18b83110022))) (q (q (w 0x2e9c183821d144e 0x2fa64d98311062e 0x2fa4311825715d1 0xd444d983170622) (w 0x2ec05686b69367 0x1b1423f84c297d3 0x1284394447f8fca 0x2c5f7c67d0e5a)) (q (w 0x1cb25f8c00f0022 0x2fce00780110016 0x2fd607b81010d95 0x1ac437b80af0f01) (w 0x1abc057876897ef 0x50c34b4be997d2 0x3c0094bf9827e 0x44005866897f7))))) (q (q (q (q (w 0x4456f4bfd801e 0x1a3c03386f695bf 0x1a5403386fe97ff 0x300e033870c9803) (w 0x2ae2602c4130b1d 0x301e3cd8697159e 0x8ca604c0bb0589 0x7cc47d4c0b837e)) (q (w 0x13ac2d58922981b 0x20c231ac5dd0c6a 0x7b45834923834a 0x303e0ea8224960f) (w 0xb5a608c23d06d9 0x9ec1634c139772 0x2f241174087810e 0xca402081e09793))) (q (q (w 0xa9c0bd4c15864e 0xda260bc4e10372 0x56c4784c198446 0x2abe2108aae9837) (w 0x130c60ec5ab1455 0x30862568c1f8bf2 0x8fc3d14c238f7a 0x71c134423f9202)) (q (w 0x1e40e482689203 0xa4c2d341c980fa 0x24460c3891084d3 0x309610d821500f9) (w 0x309e34980670df9 0x12a43234c298e9e 0x30b617b89fc9857 0x1532617c3fd0c91)))) (q (q (q (w 0xf40f1454d87fa 0x1cce39985a883c7 0x1c82618c2430cf5 0x78c11247218956) (w 0x290e52184c483c7 0x1c92619c4bd1205 0x233261ac24b04a2 0xdac25584a9054e)) (q (w 0x30de2a389030bee 0x30e625584a90c91 0x14162a38505186d 0x30c61538c310b71) (w 0x26c2615c4ab1855 0x6a44ba4c378b26 0x30ee28786488353 0x205261ec86f06d5))) (q (q (w 0x15fc2bd83fd0406 0x13ec5a783ae8407 0xbac1708614902b 0x3106085885a987f) (w 0x310e2bd85d70bed 0x20c2622c19309d5 0xd0c3924c47834e 0x1f1c5c78a969893)) (q (w 0x240c25686da952f 0x17642614c4b867a 0x40419545d986d6 0x313e07e8604989b) (w 0x1eea628c14906d5 0x31560ea8c53989a 0x134c53fc19d14fd 0x1546310855098af)))))) (q (q (q (q (q (w 0x230a62acc550df9 0x14c262ccb41041e 0x31543c04c5b8a8e 0x151446c858c98ab) (w 0x8d428285f70f8a 0x5243d587c106da 0x94c12687248a0b 0x317e0ea832698bb)) (q (w 0xefc3dd8101129d 0x318662887bc929f 0x21bc6304c638dfa 0x319e37e8c658f2e) (w 0x1eea634c3c70a81 0x1ef40a48c6b930e 0xf742c64c6d88d2 0xe2c2ad824d0a82))) (q (q (w 0x1704290851f0e4a 0x31b42f685ef0b86 0x31be37e8c6305b6 0x208c26783a109d1) (w 0x90c2ba866f1872 0x5241b685f70bf2 0x1c8c3df87ab0f7a 0x17b42f785ab0a02)) (q (w 0x318c16d82dd18da 0x1bf43e08c6f0f8a 0xe2a2bac5930f86 0x2b242298c6d8aa6) (w 0x1da4633857509a6 0x8ba2bac7c30f2e 0x31843cb4ac9846a 0x18c460a4c618dfa)))) (q (q (q (w 0x5241b682010c42 0x1c8c3df87bd064e 0x1e5c63082e305ba 0x1da43e3827d0dfa) (w 0x1ef22bac21d0aea 0x169422985ab0a0a 0x1da426a8c6305ce 0x1bf42c9852d0f2e)) (q (w 0x18c624f87ba8a0b 0x16e24e6c149139a 0x90c2fb84a90cf6 0x27343e285471486) (w 0x164c39187bf06da 0x8ca4e6c7bd0292 0xb9c4e64c1589e6 0x1414631886f05ba))) (q (q (w 0x15d437e87970ed2 0x16cc32e84288a0b 0x4042cd859f0c4a 0xc9c19481d901f2) (w 0xb0c095836a8853 0x6416345b38652 0x76407c88af016e 0xc9c194842903be)) (q (w 0xb7413e87230f7e 0x14143e38c6105c6 0x1e5c3b48c550aea 0x4ca0efc6fd0f02) (w 0xca2214c329057a 0x141637e87bb0202 0x15d62d48453085d 0xb1a312c1d51591))))) (q (q (q (q (w 0x127c48d465d8316 0x1c924e6c101115f 0x27343de4c55869e 0x1c92637c6fd0f76) (w 0xddc1a78c71862a 0x8c2639c15d0696 0x31bc3c04c75833a 0x93c124872498df)) (q (w 0x782639cc730696 0xeac2a786490c66 0x15f4193843b0956 0x131c26289090afe) (w 0x1ef4194840701fa 0x1f1434987bf0f56 0x87411a825704aa 0x1f1c3b486fd04fa))) (q (q (w 0x62c11441e18f02 0x31cc0ea8be9058e 0xca407886db064e 0x7843b487c704fa) (w 0x8ba0f0c7810dfa 0xd2c62a43ab98be 0x77c63781e08c67 0x1b6c63986b683c3)) (q (w 0x7843de813d0286 0x17b20efc1df0dfa 0x234a0f0c5c30622 0x101c4734c558046) (w 0x31de41084c298df 0xe2a63cc0b70c09 0x105420b8a390e76 0x5243de4c7b928a)))) (q (q (q (w 0x31fe078832898fb 0x1e040ef82730a09 0xd541ab872483bf 0x2fb429087c48a0b) (w 0xdb416d886f048e 0x2c52640c79706d6 0x32043494c838a32 0x77c3e5850504a2)) (q (w 0xc6c5a58bec9903 0x77c3e5850518ca 0x2eea640c6fd1902 0x272c3cb4c8587fa) (w 0x32260788754990f 0x320437e8c8b8db6 0x1e5a640cc870f02 0x1e5c35b82e506d6))) (q (q (w 0x1c42640cc810ed2 0xdb43cb4c8d8942 0x10e621c85bc991f 0x18140ca80b7058d) (w 0x804546860d0f82 0x3e407e832703aa 0xdb42d9832905ba 0x9f439187bf0f56)) (q (w 0x1bf428281b70f8e 0x77c3e58797190e 0x17ba05bc7810ed2 0x158c29085b39472) (w 0x320405b4c918636 0x9f463f86fc816f 0x2dc36d87690f8e 0x1e5a05bc7811902)))))))) (q (q (q (q (q (q (q (w 0x8d41b34c81987a 0x1bf463e80b686cf 0xd3439240b78f2e 0x77c3e58249049e) (w 0xd4c3e54c7d816e 0x31f464580b703be 0x131205bc6fd0f02 0xd4439241df880e)) (q (w 0x3e407e875e98fb 0x31441b684290eba 0xb7462844298292 0x151430344298852) (w 0x2fa3afc88515ae 0x9ec3ae8619002e 0x64c16082c504ea 0x9ec0438328817f))) (q (q (w 0xda415d8224810f 0xfac1c54619864e 0x1d7a645c58d115a 0x19c349475f89a6) (w 0x32561328c049927 0x1c8264bc1010f75 0x17ec42484eb0b6a 0x151426481930bee)) (q (w 0x10fc2a085430f82 0x253c62981d503ae 0x1d3c3b487230f56 0x1c863e587bd0f92) (w 0x253e175818d0581 0x1c863c080b70e41 0x1c843e181dd18a5 0x1c863c080b70e9e)))) (q (q (q (w 0x238264cc131058d 0x9f419381d50992 0x23840ee87c291c3 0x2e3c54b827d064e) (w 0x1da43e487210f8e 0x1bf43c080b70e9e 0x314c3c047218f96 0x2a5e07c8c4e91c3)) (q (w 0xe4a627c5470af5 0x133c27584ef0a1a 0xca4336864d123e 0x1ac64b86110c12) (w 0x1d7c3e08193010e 0x1da439187bf0f56 0x75c0ed81d50b26 0x23843e581dd0f86))) (q (q (w 0xe4e05b874f0f02 0x1f1c37e8c9711f9 0x1e043b487210726 0x2cc63c43938dfa) (w 0x6440c6891e8a1b 0x22ba0c6c1d703b6 0x13ba390c32904e6 0x133e337801b099e)) (q (w 0x247c3098b6b0a15 0x2fc1b444ef84f6 0x1f244378429185a 0x1ef439187bf0f56) (w 0x2fa285c7690f2e 0x2b1a05fc36913fa 0x17ac28084eb0992 0x19be3b481930b7e))))) (q (q (q (q (w 0x22be0bd80170c21 0xc9c16381db03ae 0xb7433787c704fa 0x21c05f82db05c6) (w 0x1c8c3df87ab0852 0x142c3b481930f7a 0xe4c05b874f0f02 0x87c1b440bf8f2e)) (q (w 0x142e0a486fc8853 0x8d411e8b410f89 0x77429882250a8a 0x2b1c26484d30f86) (w 0x157444248e18f82 0x2fac0ea8a390f86 0xaec19388290d6e 0x1da463182db05ca))) (q (q (w 0x1d3c1c987c111c2 0x167a470c781016e 0x19ec266859b0872 0xb7430686150c4e) (w 0x10a4160443985c6 0x2fac19381d70872 0x1efc47087c704fa 0x1d3c3b487810e46)) (q (w 0x17541c985f1016e 0x10e62698ac68853 0x1e5c05f842918cd 0x10a609886fc817f) (w 0x238619583531255 0x5c1628c3f099d 0x23840ed81d709de 0x64c39187bf0f56)))) (q (q (q (w 0x13be0ee88e0899f 0x76c0eb82e1115d 0xc9c4a782c1058e 0x64c39187bf0f56) (w 0xb0413e84ce8583 0xb060c9808709de 0x1eea170c34d18f9 0xc9421f83bf092e)) (q (w 0x16a420d88e103aa 0x13bc3e184d304e6 0xb1a192c2c10f82 0xc9419484298852) (w 0x1eac0c688e0864b 0x1f12267c7230f7e 0x23942a285010af6 0x87c269888509f6))) (q (q (w 0x2fac19387c303aa 0x1f04192818b099e 0x9f421443258582 0x13342d8859a899f) (w 0x1bf2277c66d02f6 0x644277861101f2 0x253c0ed81d7099e 0x9f447e8beb064e)) (q (w 0x1eac16083250f8e 0x1da43c087230f7e 0x2fc1c980b70e9e 0xc5c17040f98f92) (w 0x10a447e42c18cde 0xb043e3832584fa 0x2d32160c7690326 0xb861a882e10a3a)))))) (q (q (q (q (q (w 0x10a62df87c11106 0x27a2267c5bf05c1 0x13be1c38389088e 0x168c050834d0531) (w 0x10a41c985bf099e 0xe4c05f82c10f82 0x3e43c080b70e9e 0x166c2d582e08853)) (q (w 0x151455842e18992 0x87c170853f09f6 0xc9c0ea83250316 0x1f1c13e8beb0f86) (w 0x1e0416087c10852 0x1f1405b874f0ed2 0x2fc1c980f91366 0x1ac0348610816f))) (q (q (w 0x3e60508298817f 0x1bf214cc5570b19 0x113464542c197d2 0x52431885d885c3) (w 0x1f243e587bd0dfa 0x40443489cc864b 0xc0418587248727 0x133e29087248853)) (q (w 0xe0e1c186610901 0x120610482150a81 0x16342c785671469 0x159c20a85908acf) (w 0x1646145898a8acf 0x1986131825d0e49 0xcac193808d14f9 0x22be4d28a2e8cdf)))) (q (q (q (w 0x8d43a78c970ea9 0x238637e878106da 0x1f2c3de8631115d 0x268a192c797064a) (w 0xc924a7c997055e 0xc963de87970a16 0x1eea4e6c4cb0b3d 0xa5421749fd8942)) (q (w 0x169441485a313fe 0x30442d4a358b7e 0x2386470879694fb 0x20a45f683b714bd) (w 0x149c1db85ec94bf 0x1c92558ca410b9a 0x73c4cd4b4d8422 0x6142c880b69337))) (q (q (w 0x135c5bf88e48b23 0x25ec10e81870b22 0x238419285570f2e 0x1a4c11d8c8e8b23) (w 0x23b42e2838b082a 0x28040c183590966 0x1e5c6438299114e 0x164447083250aae)) (q (w 0x14f40278a12882b 0x105426b88e50b23 0xc942ab88e1043a 0x28061458a08882b) (w 0x12646438a230531 0x282619287bd167e 0x2214641820b0e49 0x14ba0fcc55703f2))))) (q (q (q (q (w 0x8740fc80b712f6 0x13cc4d8452f969a 0x320c392820b11ca 0x28240fc852f162a) (w 0x25ec10e80b7082a 0x7e63cb832511c2 0x1f1220ac18b09d9 0x1e5c0fc852f9822)) (q (w 0x19bc1b541f991c2 0x1c940db836d046e 0x77405b82b90f7e 0x309a0dbc5930f02) (w 0x60c2b288a704ba 0x2dc50081b69413 0x16342098692836f 0x15141b682350476))) (q (q (w 0x6dc3e384cb168e 0x14bc3c087c11412 0xa0a0dbc7c309aa 0x1b6c193832b01ea) (w 0xae43df829f06aa 0x164c3c081dd016e 0xa0e28c8c0481eb 0x3d614180f50e49)) (q (w 0x1594500c4130b19 0x24ac3c040f581ea 0x25cc3c085050656 0x8dc34980f509b2) (w 0xdb411a823b0472 0x1e043e181dd016e 0x1e5c0fc852f036e 0x1b6a07ac8e1064a)))) (q (q (q (w 0x148428287bb168a 0x8d414c8b1507f6 0x25ec51a41b786da 0x19d42aa41f9816e) (w 0x2d1c299861507a6 0x1f1c2658beb04f2 0x17c439187bf03f2 0x8e43c081dd0ade)) (q (w 0x1f0c26a836d046e 0x1c920dbc7c1036e 0x2d0434985650506 0x29041b682350476) (w 0x1ef40db80b70a2a 0x23843cb80f50a5e 0x121c2f740f5864a 0x14ca0dbc30d0a36))) (q (q (w 0x142c07a41f98996 0xb4a07ac7970f7a 0xc9615582798562 0x26c2282c0bf12ed) (w 0x2941ad452f8332 0x155610881c88a67 0x18ca33aca610b11 0x238605b80f50606)) (q (w 0x23841bb825f0c65 0x16b437648e181ea 0x261c3cc492b8dd2 0x230a509c7a91413) (w 0x18e41424a3596c6 0x18e61738c08850b 0x29063cc876b0dfe 0x1c3a530c48f1599))))))) (q (q (q (q (q (q (w 0x127c3d4877b0c72 0x127c3ec46399482 0x130c31c8a419026 0x39231cc2310316) (w 0x4d431c4b638042 0x2dfe123836c96d7 0x2e245a788c31016 0x8bc0f981e50682)) (q (w 0x2dac23987a7187f 0x230a5b5c167026a 0x9040bd4c5383ca 0xdac1b682dd05c6) (w 0x31e611d88e28483 0x1be263ec0670de9 0x31f463cc06718f2 0x322e033870e98fb))) (q (q (w 0x74601cc7d1805 0x16725b5c13516d6 0x261c3b54c7d8842 0x325c4718a08992f) (w 0x238c3bd4a09846a 0x282611a8a090f52 0x282440989870fb1 0x184c07d896c9413)) (q (w 0x127c26283ff0c92 0x1c3403180650fb2 0x1edc3f9873f1026 0x11cc238846b10ea) (w 0x18e09a8b6b1412 0x1ca25b5c9870dfd 0x228c11881a5130e 0x22ac5b58067003a)))) (q (q (q (w 0x8c40cc8bb29937 0x2ef443381f1021a 0x327e033801c993b 0x22ac64d870f193a) (w 0x21941138bb29937 0x94c5d48af105a6 0x24b424f87d5049a 0x2eca578c3230986)) (q (w 0x302e0f8810d1816 0x22ac4198af110ce 0x2bc464f8b6a95e3 0x2ac0cb4c9d9936) (w 0x7464e8c8a9943 0x1be2578cc9b15e2 0x4345d94c8b80ce 0x8c433f819903e2))) (q (q (w 0x11cc3868c9f177a 0x20cc605867e9937 0x1c3464d8c9f1156 0x18c4558af108e6) (w 0x3022031c13502ce 0xb9c1b54af196d2 0x1a4409a868d16d3 0x4d44c386949817)) (q (w 0x1a8c35084731937 0x18e400e406380c6 0xc7a601ca091806 0x162a18fc1c70562) (w 0x1c3418f8067187e 0x1d2a18fcc0308e6 0x11cc63c8a090c72 0x59c18f87a70eca))))) (q (q (q (q (w 0x1a8218fc063026a 0x2c4218fc31f1816 0x2ea4008800b001e 0x18e61a28aec8b17) (w 0x59a504c473130d 0xc2417f858b068a 0x18e03180d7063e 0x232218fc9790da5)) (q (w 0xb9c18f4b118496 0x272c5784c0388e6 0x1b2c239831f15e3 0xc7e2398c0312f2) (w 0x300e19b820b06c5 0x302e09980f30fb5 0x1bb43878c3f8176 0xc7e18f8c798ef6))) (q (q (w 0x4d464ec7370fb1 0x1de40ad86eb0e1a 0x4d4031815b063e 0x1b5c2398978863f) (w 0x1b4a651c7a90f4e 0x422652c4731502 0x261c305c60b0c3a 0x1b340c88069011a)) (q (w 0x302416181330db2 0x329417380bb12f2 0x25e4365461d88e6 0xc8c63c84730c3a) (w 0x1de464e870c8c3b 0x7430e8c798dd6 0x56c09a8ca3063e 0xcd4117431f80c6)))) (q (q (q (w 0x3ac09980ab05aa 0x187645884c2866b 0x272c1174c9d88e6 0x327433f81f1194b) (w 0xbe2653c8ab1066 0x314411c82370eb6 0x7415c80cd06da 0x1bac256870d194e)) (q (w 0x4d40ad8c9d1026 0x1d6e21089f285f3 0x4d418f82f91945 0x1e9a17cc06302b6) (w 0xbe416d8c9d06d6 0x18e09a806302b6 0xbe63cd887906d5 0x2614455806710fd))) (q (q (w 0xd041a28bf30612 0x23743f2431f866e 0x1f8a651c31f0526 0x15cc00e823516ea) (w 0x17dc603836d0a8a 0xa4c3f285ad0f36 0x1f9c34b8701063e 0xa4c3f285ad0bb6)) (q (w 0x1f9c34b8701063e 0x2dd61a28bf28ae7 0xdb41ed820708d9 0x328c236c7590bee) (w 0x1ebc39587dd05ea 0xc7c14987e50b5a 0x1f9c09a857306d6 0x15ce3cd87010d2e)))))) (q (q (q (q (q (w 0x2dd245fc833117d 0x1cb44c288bf05fe 0xbe42b9810d0216 0x1a5c3f481350e02) (w 0x4ca2b9c16700c6 0xb5405588bf9142 0x1f8c4dd85da96eb 0x12bc2a2847708da)) (q (w 0x17e42fb82f5046a 0x16b41b5875906da 0x1f745ba82930fca 0x1e6c36f87af0e56) (w 0x11b63cd897b0fd2 0xbe223bc91b0fc9 0x15cc0ad870108da 0x18e09a80630fce))) (q (q (w 0xbe638b85210ee9 0x10ac084861f0cbd 0xec566846d811e 0xbe22b9c76b12da) (w 0x42232fc68d048e 0x5ec30f80038006 0x119c1bc8c2b0c92 0xb744b6803b08da)) (q (w 0x137c103865f0176 0x17b42f785ab0bee 0x127c2b9846908e2 0x6ec45784ab0952) (w 0x4001410986da 0x30ac324817b0c3e 0x624f84a90956 0xe1bc837d08cd)))) (q (q (q (w 0xdb426380710d29 0xdfc1be859880e3 0x81c16e896d0002 0x17dc0dd865f09be) (w 0x17b42f785ab06da 0x127c038846908e2 0x66288109115e 0x62c11182310039)) (q (w 0x2341424071846a 0x19c34a410982de 0xd041a28000840f 0x163a000c1130646) (w 0x81c00e42858a42 0x18c0ad800088db 0x11a464b4001826a 0xffc323824089bf))) (q (q (w 0x261c262847108d6 0x1bec37786ff093e 0x56c34381350e06 0x2b9a000c0010dea) (w 0xc4c18d8c51068a 0x6031800105b6 0x3ec03286110481 0x15ce099824181fe)) (q (w 0x4d43ed824112d9 0x1a8c3a187f50f72 0x43bd870f02b6 0x253c1268ba88003) (w 0xb5c19a8aa10332 0x4cc03380ab003a 0x906186829301d6 0x30c2348b6305ad))))) (q (q (q (w 0x4d412080131936 0xb52120c30d1156 0x464120833593b2 0x56c09a80eb021a) (w 0x7140a84119861a 0x17b42f580d905ae 0xd140054151861a 0x8ac44f836c8483)) (q (w 0x2ea40e281cb0a42 0x16842f78345065e 0x4d4149828702a2 0x5d230fc30d02b6) (w 0x30c2f781c5001e 0xb4c1a0834501b2 0x46430f833705aa 0x4031830d1156))) (q (q (w 0x1c1426b86008233 0xd141978ae70a3a 0x5442d585a10bde 0xc341398293050e) (w 0x18060e285ee82eb 0xd041a280d915ce 0x4640ba82d505a6 0x4660318001061a)) (q (w 0x7140e5822b193d 0x17bc1a2832f1752 0xa4c14381510b42 0x1c3c0ad86a3061a) (w 0x364300874482eb 0xb541698341068a 0x4186811902ea 0x180c6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5111642645618529158585177627877441),(1,5839020054),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,1425454),(25,954875282531164297),(35,6494024117452704669832),(38,111612913737874),(41,3394538697128742625291),(49,76171477085576141542203479),(54,19948973277228446670471174),(56,401447),(67,32439284318227),(73,116560246309013),(75,842270998262898835),(91,12483739734),(95,14942159963120948469778),(99,12215058583),(100,869294794446397585),(119,123615100178952994481725446),(122,12886425686),(124,950361788171845811),(132,282270278373146871828672757766),(138,1115162498626862568999740343115066684305809434),(139,12953542686),(143,121508115734677),(165,1139547611097038878),(167,1139543208688459806),(168,616567890939022409995698544793),(180,80273610948643),(185,91819019944070),(187,98416089710726),(188,124804368777350),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(196,36574175444400737622622240),(198,2028404386284037923464322595741730),(203,517963990832963606),(209,8966176081197418266670),(212,127008761045127),(214,133606435250206),(215,1035927981531660455),(216,1035923583082487942),(217,1035927981128999046),(218,1035927981531652230),(219,1121523314298642585),(228,594274090083935937877033230476),(239,508960090381090833),(240,1121529912375124149),(241,90068884532268669761585190),(252,517972787932512298),(253,1053937981860438154),(254,1053944578930204810),(257,901257829469606493030952861739),(258,9150404751430072582169),(259,79170877382687),(287,8855301942176215605295),(288,842272097640358023),(289,123616834470152191827386402),(307,864788446912512144),(308,1099011913835569335),(309,72542670448848202592682128),(310,1080969475564880016),(311,65289078371928562471870528),(312,8855301946026721869968),(316,100617462104230),(320,14757656497436332810258),(321,1085494515601842321),(322,1121528812326486185),(327,8560117965864955469854),(332,1139543212648169648),(333,1089971177462849682),(334,1089973376486105234),(338,1058448728716075162),(342,138551351525532),(352,100065759379479),(368,1085489020795486384),(380,75264229273503114548084790),(399,3793263735740232762587353840869393),(402,12282405030),(410,6789226075715606405146),(430,1121502422369714342),(431,436884901674221593),(435,97311141593120),(449,2434136767347830231678982132613144),(457,8965680623108684734495),(458,1468229558448218118),(459,517972787932479526),(469,96768767778866),(471,9150666051479267508390),(482,1486246156249423882),(488,58830449516621),(492,4612231007314720849945),(495,121510599155912),(498,14832836817),(502,1067447680156934282),(504,1094504467595583661),(519,517963990832963654),(522,91816201084998),(532,1121498024323154006),(533,12470512453668838203410),(537,73148646198803254827434014),(540,9335174031210683621558),(543,1094503917571096746),(547,133605831188693),(553,133605831123122),(554,1053905541636317214),(566,95667176030239),(571,53801811172332565915459610),(575,8928908745346887942176),(576,129206173704365),(582,6789226010295738425386),(601,139103053611165),(603,121509726724252),(614,194620672491619),(615,9187564044322738634838),(616,136355079839911),(618,15705358563),(619,16242229475),(620,16242262243),(623,8006706651848113569824),(631,76473745663680669208559829),(634,50031738896413),(642,2028404388097315963414624241704978),(643,1139547609419415733),(645,53332085841953),(646,117570471175457090184601610),(649,2434149150677748454006948261855266),(651,106114617548970),(663,73146875104243433854066857),(665,76169411023210041702555797),(677,68727262240813),(678,563012082808397901),(680,2271899778577775211286597128749090),(681,136904701657289),(682,594274090083949449775426969740),(691,9187564032777598115985),(692,9335151511563212128460),(693,5111781311226231937892171847663784),(697,16617195810013112972840089553792581649),(698,133605830836370),(699,76473745654662473696542925),(709,6899906541266771706006),(712,8707921672960638042283),(720,1135041812513890484),(729,1121523864255791257),(732,13724918087124272185396),(733,112434676561689027271131220),(734,13724936103172250435636),(744,9298262511619103187123),(748,4612231007314788229152),(753,1117024664621293736),(754,563012083009781840),(755,75264229494205337832972438),(766,68725987057694),(770,14351864145614343323654),(771,16442695788),(772,14499438098204019736582),(773,1825580289944514897476308764278790),(774,14315123789751604543522),(775,2312442300355490579888528234397714),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,1134992876326101023),(780,2398342472200047943722),(781,3186971),(782,1134992874514612256),(784,14647165183078376472610),(785,810743601982406702),(786,11744452651),(787,3187043),(788,3187015),(789,102816082608267),(790,76171514204269013099806900),(791,3186987),(792,68725987057750),(793,106114147655766),(794,601675432936124829964601581606),(795,136904768422069),(796,7084391996402108178496),(798,1121496924475826326),(799,80273610948675),(800,2028448957264014187361744988487686),(801,14647165200672710262850),(802,3318087),(803,14942313105852063088706),(804,15052993570294320398402),(805,3318091),(807,3318105),(808,252561531298705554139634548742),(809,3187019),(810,3318109),(811,32039338462675541940060166),(813,3187027),(814,91812912316438),(816,1085466478122246230),(817,80273610948709),(818,2515266406971510306941989988876316),(819,80273610948638),(820,1035908187906162790),(821,1089951383434608754),(823,282280554279529603972622270504),(824,127558852468871),(826,76171514199765411257778348),(827,1080944184179867760),(830,702641815480746012),(831,1116972981198831736),(832,1053922586415644778),(836,98968060395688),(837,68727262158877),(853,810742502202212376),(854,94015492808802),(871,3357699267020460384281),(872,2535600817311215543840439949131810),(888,134156727894228),(904,414381199000559645),(905,10201538649),(907,819754099772031030),(909,837749804301860922),(911,864771402066083904),(912,8965680623108684734490),(914,98967590600790),(916,80273610948698),(918,80273610948704),(919,1035943925054292115),(921,73450877635731550503288979),(923,3357699264821437128733),(925,9187573055923462799573),(926,14564352151),(928,1040432681274515591),(930,1135006073687965820),(931,116009685147786),(932,6899901992032109551670),(934,11812593707),(938,96768767778842),(939,2535600816102142132265419658395682),(941,4612203982418153299997),(942,117269494144196338226946082),(943,75264598447103407207825533),(944,122407096840658888262115334),(1021,1089997560506671187),(1023,9298280537558256320614),(1034,9150666051479267565734),(1035,9298280542513911234761),(1036,1117019159009239136),(1037,409860003831472150),(1038,9150422796067836272662),(1039,837722313356206107),(1040,16644243545),(1041,436897547735801887),(1042,544999334170386520),(1043,1080943081916342302),(1044,1139547611231617208),(1045,2028448957264014187371642338213922),(1046,436899197540114461),(1047,14228791441),(1048,129205167055014),(1049,828762948495417479),(1050,508942495779250208),(1051,1080949679992873053),(1052,3357699267022003896351),(1053,29319808824925078294028319),(1054,1058439924568932382),(1055,828762948696744083),(1056,101167352135703),(1057,9664208929),(1058,1094477525801844870),(1059,9298276039463032791218),(1060,68727597793333),(1061,132502896615594),(1062,132506923163821),(1063,837771247731761298),(1064,1139543212648366288),(1065,1139547611231568050),(1066,1139543212648317130),(1067,86319984803898),(1068,20605488388510002600252167781001789506),(1069,80273610948694),(1070,55314591967526261657600136),(1071,86319984803870),(1072,1085473625417785504),(1073,86319985066042),(1074,707150362641645626),(1075,1134987379708313724),(1076,12012970010),(1077,100065961238662),(1078,96768768712843),(1079,1116998272918667321),(1080,1040432131183337622),(1081,136345415245854),(1082,136351656386614),(1083,9187573042176412975271),(1084,1116998272918749241),(1085,1040437629077037231),(1086,14315123807345938333762),(1087,6899852479376994861102),(1088,1058448728581857446),(1089,1139547611231699122),(1090,1094504467595583658),(1091,127005875372207),(1092,1139547611231748312),(1093,1121524407836917846),(1094,1139543210634641553),(1095,136905573990457),(1096,101167352135815),(1097,1044962120432017583),(1098,127005875364010),(1099,1035891143059628115),(1100,1089921143441874974),(1101,1094503917571219657),(1102,1053905541636317280),(1103,1080959577744744497),(1104,85768349671451),(1105,102816149790859),(1106,1085481871218122919),(1107,9150670557827942449320),(1108,106115154436265),(1109,842274297670213779),(1110,132505715417264),(1111,9187041551993266511904),(1112,16912711773),(1113,15772237997),(1114,3394610782210839797783),(1115,131955691233424),(1116,58827831894042),(1117,292764765259038737),(1118,11745411121),(1119,702614320575668246),(1120,1135037413930442924),(1121,9298244509318241452204),(1122,7084382987553988771984),(1123,1035927975893524519),(1124,102816149790893),(1125,102266796662930),(1126,297140974714950986839901093940),(1127,1135043453391888414),(1128,455616342022563348727372857480),(1129,1053944579131490442),(1130,1116976274834137143),(1131,9150422825756194070571),(1132,16174973137),(1133,15905824860),(1134,68727597850716),(1135,6272586602632224104499),(1136,837757502158413910),(1137,544971292731113504),(1138,1139543212648317098),(1139,563003285842821152),(1140,1080916691489529873),(1141,129205167063215),(1142,1139544862318485724),(1143,864757652734271518),(1144,79171280035871),(1145,9664462895),(1146,139104060407989),(1147,11745468586),(1148,1433773),(1149,11745444009),(1150,63225878470682),(1151,869295345208991904),(1152,8855301948225745174700),(1153,68727060914268),(1154,101167351906355),(1155,132506655146185),(1156,563012083009585200),(1157,2434178864865468816020628893401122),(1158,9335174029561080512725),(1159,9150670557827942711496),(1160,1116998273120706712),(1161,9298280542513307254996),(1162,544999332425170969),(1163,1121515066820534441),(1164,129204361674891),(1165,8965919329282165530650),(1166,106115020226720),(1167,16616688732438838669006218255830958086),(1168,869295345141883040),(1169,1058448729051619463),(1170,1094477526070509718),(1171,1094477526070542490),(1172,139104060383445),(1173,9298248970029465772060),(1174,508960090112655377),(1175,136905573990569),(1176,819750799357165599),(1177,391830761847865369),(1178,1094498968359362743),(1179,828762948898046099),(1180,563016481593032760),(1181,563003285842837578),(1182,1099011915513651410),(1183,1139547611231781084),(1184,1121523865060974745),(1185,1085497268072095913),(1186,1121528813870252208),(1187,2028466291749516060052333485178886),(1188,72845455022300008735309849),(1189,8892375597952793968813),(1190,265729972281516054),(1191,623997044361407791257462661287),(1192,139103993348301),(1193,1099011914909311159),(1194,121502545084448),(1195,414381198463688733),(1196,132506721837229),(1197,396364600662482975),(1198,436899747295928345),(1199,409845160357371926),(1200,1121530462130856089),(1201,1121523865061089449),(1202,1085497266327126161),(1203,139104932790453),(1204,35737684934681),(1205,436899197539844125),(1206,391843406298734618),(1207,8966176068551893532811),(1208,134698563895388),(1209,1085494518957400233),(1210,127008760971399),(1211,122105197422654854925770786),(1212,563003285641101341),(1213,12415672352),(1214,101711335661599),(1215,1035942277062131846),(1216,102816485294234),(1217,1040432130579177622),(1218,100616656593031),(1219,563003285842886688),(1220,68726725288027),(1221,8486331036855090659496),(1222,409860005039521823),(1223,1103483076057931942),(1224,950360688727310483),(1225,1089954680358510679),(1226,824256049930616982),(1227,9187577558973266985127),(1228,1121523315976634537),(1229,1040455771153162409),(1230,1121523315976364201),(1231,1121529913046130869),(1232,1121530463808970968),(1233,623997044361407791257462669479),(1234,16442695772),(1235,1121529911972389045),(1236,1000285777286411092848921640994),(1237,13960298567),(1238,414381198463688735),(1239,134156727763125),(1240,8929061902373466046630),(1241,139104932995265),(1242,139104597409885),(1243,1139543212648243404),(1244,114905475416152),(1246,145657470096019569166547312004427082432546),(1247,129206845006024),(1248,1121528814205984976),(1249,1121530462130938039),(1250,936836693155217457),(1251,2069053394179905602635720538259522),(1252,75264635322574957228515506),(1253,11878801440),(1254,517972787932577842),(1255,109411541114962),(1256,1085481871217762396),(1257,563013181447299101),(1258,517964540790104090),(1259,129207784521837),(1260,83015275634714),(1261,9150449805020680085568),(1262,436896998114123801),(1263,134697892724818),(1264,68727262290027),(1265,391830211756498961),(1266,2535581007851665260734022372622370),(1267,85214298890262),(1268,76473745650166570851860680),(1269,1085496718383251629),(1270,136903694680181),(1271,1121515062860415033),(1272,623997044361371742119478616244),(1273,562999986703556637),(1274,127008761045161),(1275,508960090112991264),(1276,436899197137166362),(1277,129204428857517),(1278,53332555776029),(1279,133605831155925),(1280,132506990280849),(1281,8670879537985821442187),(1282,76171477315286115515269330),(1283,1121530463808970936),(1284,4612231007314721300512),(1285,127558852821063),(1286,102158438020457321854566470),(1287,1121523315305160857),(1288,1085473625417711761),(1289,9298023757610289201184),(1290,8929066404872709161106),(1291,1085495067505270953),(1292,66528037314601),(1293,1094477526137757862),(1294,16644776141),(1295,136901546647657),(1296,1121523858953437241),(1297,114905475416096),(1298,2150183021712667094620374800023562),(1299,75264524642109965081100456),(1300,8929061901822569136274),(1301,136905573728345),(1302,136905572950073),(1303,9187577480348923600928),(1304,517961790601289747),(1305,132506923581645),(1306,76171219020306446674157740),(1307,132502896590993),(1308,136903761952921),(1309,1121502421899804825),(1310,119303521927200),(1311,1121523865061171353),(1312,1135043453593067613),(1313,4612194978517769134112),(1314,842273746773524627),(1315,1121529912375042229),(1316,9335174030111171870889),(1317,65288783422205408773849233),(1318,129758144053347),(1319,1094503917571219669),(1320,75264524642109967362801817),(1321,14564352146),(1322,1035927981598785670),(1323,1121529911972421813),(1324,6494033124652764766344),(1325,73450729886136926427529384),(1326,414381199000330263),(1327,76473745663680668939780273),(1328,28110883009826143105966107),(1329,544988887064920134),(1330,32040223946946570214768650),(1331,9187564044322335940742),(1332,3911052058432072990726),(1333,132502896558225),(1334,1139547611365736648),(1335,1044962122311000233),(1336,1085497266528428177),(1337,1085496716772614289),(1338,869291496448458905),(1339,436899747228549145),(1340,12027736551604970209352),(1341,4317056072838673784854),(1342,6752197464743073595478),(1343,1121523315976298665),(1344,563003285641371677),(1345,133604757094517),(1346,106114214731921),(1347,869294794916208694),(1348,1049465169229701254),(1349,1121529913046163637),(1350,1040428282691272873),(1351,869297544634892342),(1352,132506990543021),(1353,481935191867514909),(1354,702614870398582801),(1355,117570471193471488694116358),(1356,106114147655710),(1357,9150670557827942441133),(1358,98416425255046),(1359,8633913996643820191879),(1360,1040432681274695830),(1361,96217066455174),(1362,292764215570333721),(1363,941301804506161199),(1364,941305103041044527),(1365,8892267485169968095368),(1366,127008157278374),(1367,4280162589091381600311),(1368,626472924366146514227314466984),(1369,9187451427389522673712),(1370,517946396499173414),(1371,8929305058264664907793),(1372,35737282281489),(1373,1121528813870399654),(1374,4612231017210728349721),(1375,32439284441130),(1376,522480785875066930),(1377,1121528814205796553),(1378,1139547611231699156),(1379,1139547611231699126),(1380,11745443889),(1381,129204428857483),(1382,396364601467789343),(1383,12886081569),(1384,1121530463204548777),(1385,1085496717980573866),(1386,129207784284330),(1387,9187577560622870315190),(1388,8855139778501212889115),(1389,1135039063265132714),(1390,8929021365024385925136),(1391,1089970077414260850),(1392,106114953126063),(1393,7121253958802984001682),(1394,837768498281513018),(1395,98967590600734),(1396,810744701695393960),(1397,100617059385479),(1398,864790096045736000),(1399,58035339234529919429312576),(1400,52893714634373617651286047),(1401,102816283992218),(1402,1040422783455133831),(1403,1094503917571063974),(1404,1094503917638443174),(1405,101716571013289),(1406,127008760971335),(1407,8338793110309358428224),(1408,139104597278893),(1409,837765749569536138),(1410,9335169526511208620205),(1411,1139539913509134509),(1412,1139539913509036205),(1413,101716638163113),(1414,12416573609),(1415,1134992874514653275),(1416,102816082665617),(1417,837755298839748666),(1418,1139543212648366256),(1419,9297978721614351261750),(1420,138548934877277),(1421,9298248963432396005392),(1422,96768768680071),(1423,6899893028269067485214),(1424,1058448728514551943),(1425,1058448729185837225),(1426,1121502421899878560),(1427,1053911039865626654),(1428,623994626140594960057253593254),(1429,702630267856855070),(1430,127005405601927),(1431,96768768532615),(1432,129208119345182),(1433,130304678682797),(1434,1085496717980590253),(1435,544997684567400496),(1436,4464621031976145002543),(1437,1085466478122246174),(1438,129200267509790),(1439,1139543212648267957),(1440,1121528814205984944),(1441,11812593837),(1442,436899197002973213),(1443,486447590205251631),(1444,1121528812326559913),(1445,128104917229737),(1446,98967926145110),(1447,15637799081),(1448,9298280541963685331113),(1449,127555698098265),(1450,68727262158939),(1451,1121531011081502901),(1452,75263159357832243644145800),(1453,16617053857906804222925970538349346822),(1454,14564303000),(1455,9298276039463032750258),(1456,73146875099735434166681735),(1458,517972787999858726),(1459,130305752514731),(1460,66524816007200),(1461,563003285641101342),(1462,101167352160406),(1463,156546505898356639173873874174679359504390),(1464,7121276478999942758446),(1465,599232499111751435999570624679),(1467,75264635363083714307678375),(1468,4929100957977402469016370397888576),(1469,75264635363083714307678358),(1470,7674638263316085186705),(1471,62126769307665),(1472,17115838912022541379696567684838801414),(1473,1094475876803190950),(1474,9298240006267967209642),(1475,810744151738220678),(1476,1116991675178483832),(1477,63228361768982),(1478,133047350132758),(1479,1135040155125456982),(1480,132503701938349),(1481,85772310077578),(1482,1049431082355728518),(1483,1085482419967197336),(1484,869297544232296616),(1485,8892389116999019921579),(1486,76171477315281164759933111),(1487,5111781311830583955540573393682601),(1488,522480785270988887),(1489,73450729886136926427553966),(1490,76171477310752275358351477),(1491,124806650757288),(1492,842273747646120104),(1493,6641602578041531351174),(1494,9298249016208954138736),(1495,4243161012903637934105),(1496,515037464498629473723766415390),(1497,6899906535768945041562),(1498,7121285486199533084817),(1499,1094477526137757831),(1500,6899911046515666509959),(1501,18777373889419200718953653516160606242),(1502,100617126535303),(1503,4464630029828476837910),(1504,1040434330542137483),(1505,1139547609755197624),(1506,136903225057464),(1507,114362766925959),(1508,9298240006267967234218),(1509,100617126535337),(1510,1040432681274720431),(1511,8523238036351483216022),(1512,5111783787408689352836095596200105),(1513,8671010152272834715817),(1514,544988887400505376),(1515,127001244287006),(1516,9298280542513306992820),(1517,76171514204268461733347497),(1518,517946396499173398),(1519,1053941280395296874),(1520,824254950418882710),(1521,810742502403670154),(1522,85765866643483),(1523,828762948898177171),(1524,100065758928919),(1525,58827831918639),(1526,1139547611231748280),(1527,702641815480746077),(1528,810742502202245213),(1529,98967590600800),(1530,85768014356507),(1531,102264782405655),(1532,79167052046361),(1533,54408008319304680359378960),(1534,1035926881885814886),(1535,102264245534767),(1536,9664413743),(1537,76169411027718040785748122),(1538,132506721845393),(1540,391843957598109727),(1541,9297717477097674612758),(1542,129205167055017),(1543,94011465785382),(1544,62126769430560),(1545,6899911046515666370695),(1546,1049465722005479594),(1547,14905496164052754554914),(1548,35737886384167),(1549,5940558740995055149087),(1550,136901546647641),(1551,9187307279764779925536),(1552,9187307279764779434013),(1553,9187307279764041236509),(1554,1067467472507240593),(1555,9664380975),(1556,11678122070),(1557,122408351372412926619615298),(1558,66526963572761),(1559,1010193227901060127682560852034),(1560,19940793260981850140194676532354359330),(1561,4612194984015663079457),(1562,810745251450986582),(1563,6863017558368784269427),(1564,123315045737123898500644930),(1565,1010195646232350740450671951938),(1566,9150449851749722759200),(1567,76166901820095324274024477),(1568,6899789433930282745942),(1569,4612231016111954927664),(1570,468430992672481327),(1571,1058472918575931567),(1572,1139513521606033494),(1573,58337570441701508061601878),(1574,50031738830879),(1575,563012083009781808),(1576,53330676482079),(1577,623994626214584604382704558251),(1578,8633913992244163068039),(1579,9187573052624927580329),(1580,623997044324487282614945054891),(1581,563012083009732650),(1582,1085466478122491990),(1583,11476099122),(1584,12885606456),(1585,5771894840),(1586,1116998272918667295),(1587,136352328237142),(1588,129758144340138),(1589,563003285641543712),(1590,1121523315976601804),(1591,4612194978517701885969),(1592,7121276477350540943446),(1593,869290945887281238),(1594,127005405601961),(1595,1116976276981907488),(1596,9150404801462079774752),(1597,75264598474125004569256081),(1598,522480784801194034),(1599,32438948716573),(1600,1116998272918667296),(1601,9335137998015349260457),(1602,153824247165813226898073070772647151149090),(1603,105564995239968),(1604,792729745644314653),(1605,105557411618833),(1606,436899197137412125),(1607,105558888022048),(1608,9335174030111305703577),(1609,79170608947231),(1610,132506721984657),(1612,247725469846462491),(1614,9297861641218447564832),(1615,11677196305),(1616,680106771759169623),(1618,96218676469792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ba08cc5610a81 0xb744bb41758496 0x18064b686d28ac3 0x98c30fc5210ce9) (w 0x1d6645888ae8cbf 0x18c00087b9826a 0x17ac2d5868a9377 0x8641088b4096c7)) (q (w 0x1bb409a8c3e96eb 0x44dd877b0e1e 0xb5406c8a469377 0x301e18682931806) (w 0xb5415a80d90bd9 0x1f6a61fc30d1806 0xa4c40880eb13aa 0x159e12e8566992f))) (q (q (w 0xcd264bc8b1192d 0x1c3c075830d026a 0x325e3dc8c970f72 0x1f6c64dc0f313a9) (w 0x1c3c4588ca38dda 0x1ee464b8c071022 0x603180011376 0x17aa3dcc49f0f31)) (q (w 0x19c3a58b4f134a 0xd1457687b90636 0x1ea437c86910682 0x1cdc3cc47b982b6) (w 0x17b24ddc6d7026a 0x325e15a8c07947a 0x1d943dc89bb0df1 0x16723dcc00100c6)))) (q (q (q (w 0x10840a889bb8b56 0x329e13982930f4a 0x17b40e282b50c71 0xb5416980d90bde) (w 0x59c3cc8ca7061a 0x18e600087b900c6 0xa4c3d28c9b0f31 0x56c36b84ad0df2)) (q (w 0x2ac4f34ca78f52 0x329c61fc2d5187e 0x56c37c830d026a 0x18c00087b90c72) (w 0x118c60e859c8003 0x108431cc2c305b6 0x4d42b987cc8f73 0x1c043d7872b0fba))) (q (q (w 0x1db43cd87010176 0x19722b9c0010d2e 0x2ec45f465d84e6 0x56c3808135183b) (w 0x15ce000876d0ae6 0x434653c0c30e59 0xc7e455831f05aa 0x6642d089170461)) (q (w 0x21fc0868bb302a2 0x19c00e88330e5a 0x1c0418f8293050e 0x18c18688ab0002) (w 0x434b81670ae6 0xa4c3ad87e482a3 0x30fc18fc7e90f9a 0x1b7c380830d026a))))) (q (q (q (q (w 0x18c000815102b6 0xc6460f40018ae6 0x18c03386a280c7 0x118a031c01d1162) (w 0x18ec2348605011e 0xa7c15782fb0bda 0x6e400c823115c2 0xc01d818b02d6)) (q (w 0x2ec4b682c70586 0x5462ea827306ca 0x5443698c210ef5 0x574066813500c6) (w 0x8aa031c31902c2 0x18c08b4151865e 0x1cdc033868480c7 0x7449882070373))) (q (q (w 0x15ce5ea87d885f7 0x2f54375463b826a 0x18ee31d81350e6e 0x130a3adc15d1162) (w 0x22c43ad887f90ea 0x1d6e031815d026a 0x1c3c3868b2b17a9 0x4d4031875b183f)) (q (w 0x2d3c5b1406382ba 0x1d6e36e83751732 0x1b9c2038a431211 0xdd45cc86e516a2) (w 0x3ac342833703e6 0x4d43ad896d0e6e 0x1d6e18c816102ba 0x2ec3ad8c0b0dd9)))) (q (q (q (w 0x2a3a3adc15d026a 0x1dec26f8a3f169e 0xbec45881350eb6 0x4d40ae816100c6) (w 0x137e51e8a3e80c7 0x45a30fc2610c3d 0x18ec43f406380c6 0x18c60f88b1026a)) (q (w 0x2ea2031c15d026a 0x18ee51f833b0a42 0x130c20384690faa 0x20223adc695098a) (w 0x1a7a43fc6e71936 0x302e3428a8f9936 0x31bc234863b10fd 0x1d6c60582930986))) (q (q (w 0x5840ae81350526 0x5cc15a800e8c77 0x30c51f89c3038a 0xb54169833b01b2) (w 0x20423adc3051156 0x1d6c149863b1946 0x4031815d1162 0x22a45708ae88c77)) (q (w 0x19c00e833b0eb7 0x1a5260fc2871817 0x22c460f8685151e 0x257c3ec4a8f8526) (w 0x2e9a60fc4730dd6 0x15d40b9896f173e 0x307c2614b9f85a6 0x2a3c45882d50156)))))) (q (q (q (q (q (w 0x5840ae81350c76 0x45c0008063060a 0x30743b640638002 0xce45f9463b8e02) (w 0x574031863a983b 0x302a60fc1350002 0x1a5c3808c1f0672 0x6000816100c6)) (q (w 0x122a031c4750d65 0x17ac2268c0b876e 0x98c2c74c1f8bda 0x1aba610c4130a42) (w 0x1a9a102c8d5040a 0x1ae246acbe90162 0x7b45694c3f930e 0x32a6047860a95a7))) (q (q (w 0x8c2655c2511795 0x32be0cc8cad932a 0x74658cc110fa9 0x2f8e0078be29967) (w 0x173465ac3130bd9 0x24c04c80e4996f 0x24bc41485cb0536 0xa6e65b802f0636)) (q (w 0x1b3437489470b39 0x3cc07f806b0dc2 0x19c3484cb98266 0xa6c1a386889977) (w 0x465b834902ce 0x25ac3694cbd88d2 0x32dc14d8688997f 0x33066108cb28537)))) (q (q (q (w 0x330e1a383430d12 0x135451c855d18d1 0x16fc5f686f10a3a 0x2ec3dc4cc5890a) (w 0x130c25087490dd2 0xa6c06e8689198a 0x330c1a38343065e 0x409a834902ce)) (q (w 0x1b2a06eccbd04e6 0x1ee637f829b92d6 0x409a80dd0692 0x56c65d40dd997a) (w 0x330e39b86d6997b 0x1be43b28799197a 0x7406e8cbd826a 0x331e39b86de81bb))) (q (q (w 0x1f34664c76d1836 0x7409a80dd0e02 0xbc18d80e481bb 0x333622d84929997) (w 0x16fc441892f174d 0x44007810e999f 0x8f405d877499a3 0x3344610836d0266)) (q (w 0xd1c65b801d01d6 0x26fe4df853c99a7 0x3406580a901c9 0x14944df81fb000e) (w 0x17bc2e585ff09ae 0xbc18d892f141e 0x333c669833717c6 0x7ee2348cb7068e))))) (q (q (q (q (w 0xd1c0a58c110e11 0x1e620fdc01d03f6 0x7ec37c87651986 0x330e075896c83f7) (w 0x330c19b8cc117c5 0x1d242614cc18ed6 0x1d2619b80eb12da 0x30844b58c110dcd)) (q (w 0x74660874917c6 0x32f43dc8343068e 0x1db23a4c01d026a 0x1d2431d47b9998e) (w 0x3741a4816703f6 0x1c2a06ec1350002 0x17b42d586ff18fa 0x18ee1a4800083f7))) (q (q (w 0x15fc2ce83fd16dd 0x1d2611e806b00d2 0x104c12e85650b19 0x743a487d516df) (w 0x17bc28085ed0b56 0x32f63d687270f9e 0x2ea461087490fa9 0x1eb43cc87d7197a)) (q (w 0x9cc00e87cf0e4e 0x14042f685ab0526 0x29723a4c30d0bde 0xf5c25c8cb908b6) (w 0x9cc11e857b0afe 0x326a22dc4710526 0x297636b87a50942 0x116c37384a110fd)))) (q (q (q (w 0x14042f685ab003a 0x2dbc14984690bde 0x2b6243fc29314ba 0xa4c52e813308b6) (w 0x17bc28085ed0b56 0x308466580ab08d2 0x743a4887f1752 0x11a42f685cb0126)) (q (w 0x116e2358471061a 0x1f923a4ccb30f31 0x16ac22d87cd18fa 0x9cc18684690bda) (w 0x30843a4487f8526 0x59c09a83471752 0x128463e86e88e93 0xa4c1398a5d8986))) (q (q (w 0x2b6618685ed0b56 0x30844cb85ab14b9 0xa4c1398ba9179e 0x3641a3830d05ae) (w 0x2976000813515b2 0x1f9413989bb0bd9 0xf244bf49bb8526 0xb5c5e78bb90e5a)) (q (w 0x121c51c840d068e 0x108409980ab1376 0x1d2452e87e51142 0x22ac000813510fe) (w 0xa4c31d8167061a 0x28f40fd474981ba 0x1c0437f86cb0942 0x4d413982930e92))))))) (q (q (q (q (q (q (w 0x7ee31d80dd061a 0x5cc3a4c347001d 0x36465b85ef038a 0x7ec16a82d31122) (w 0x406e830d1156 0x108442987a481bb 0x56c64941fb8836 0x1b6a4ddc01d10ff)) (q (w 0x29763de897d1846 0xf3c034850d10f9 0xe942498495086a 0x128409984c50986) (w 0x1efc3d5850d81e6 0x1eec3de8ad98e46 0x4d43b486db0dfa 0xf3c0358b5a96df))) (q (q (w 0x124c24a8427086a 0x128426284c3074a 0x2d6e3e3842781e6 0x26ec36d8b6f0526) (w 0x1efc3d5801d026a 0x1ef437e87bb0e46 0x21fc37e49bb81ba 0x1bf43cb813514ba)) (q (w 0x21fe06e801d0f96 0x1da400e8ad90df9 0x4d41a486db0f76 0x7143a44a5d8f7a) (w 0x36442d8cb70bde 0x22ac16a82d31122 0x26ec43f8a5d061a 0x2da43cc40dd81ba)))) (q (q (q (w 0x4d43a4c7d90ed6 0x3cc17386ea90ff 0x9cc05d81330586 0x97413186889377) (w 0x26ec43a8cbe94bb 0x1b5c39b87649377 0x25aa4ddc9bb15b3 0x308e3658b6f88e6)) (q (w 0x18ec4dd8c9b8e1a 0x18ee06e813510fe 0x21fe40585571009 0x25cc291804912fd) (w 0x98c26c8c0500f6 0x131c65983fb0aae 0x2ea401789850e52 0x11cc1488135068e))) (q (q (w 0x1632291c2930fb2 0x131c65983fb04c6 0x26ee1e5854092e7 0x148c1a389731751) (w 0x148e09a87d908e6 0x1cfc3758427101d 0x109a4b9c7b70fe6 0x1b943f687b10e6a)) (q (w 0xe3420747b19006 0xfec37483cb07f2 0x130c26384a117de 0xa441a38ba9130a) (w 0x1fb6149897308e6 0x167c1cf84cb138d 0x1b843748421081e 0x128424e849b0db2))))) (q (q (q (q (w 0x1ec63d884c3098e 0x148c4b984730fda 0x9cc000801d026a 0x109c3d245238526) (w 0x1c743ca87990dae 0x7409a85230f3a 0x18ec149834902ce 0x1bfa291c0dd0002)) (q (w 0x148c31dc70d1846 0x406e81350692 0x200e03888e28a47 0x271e604807106dd) (w 0x1f643b5879905ce 0x14343754bef8dfe 0x1fcc39f87790e1a 0x3142611c01d0f6e))) (q (q (w 0xa6c2398cbf05ce 0x1be2611cc2308e6 0xd245f78c2315b2 0x2b6600080dd026a) (w 0x11b637f815b08d9 0x162e18482ff0b15 0xb6c60281c505a5 0xdb46288bf1046a)) (q (w 0x1bfc2618cb30686 0x7dc4dd4cb9868e 0x11b465c81669377 0x4d43ec879908e6) (w 0x2b64291800101ba 0x130c666813288db 0x3cc25081351973 0x32e265ec70d0dd6)))) (q (q (q (w 0x33062508cbf81e6 0x118a2c5c58b05a9 0x130c0998cc3891e 0xa6c665c473198f) (w 0x25f416a4ccd88e6 0x11cc14d8ccb0156 0x162a14dc135197a 0x257c0558cbd868e)) (q (w 0xd2414d86f90dae 0x4d42918ad908da 0x332214dc00101ba 0x306c00e446d826a) (w 0x16c44bb836c8a47 0x4cc05a859d017e 0x9cc14987e50842 0x1ebc39587dd003a))) (q (q (w 0x16c638088a10f9a 0x2ac56cc97b05a9 0x22842d88c1b8266 0x1f343f3846d0a46) (w 0x4d414d87010f36 0x1b6a14dc0dd003a 0x148e0ad846d8a1a 0x1f2c2d8c49f0bb1)) (q (w 0x33263e48797026a 0x309a665c3fd0c81 0x1eac09a87690a46 0x1eec37e87230f7e) (w 0x148e00e829b0f7a 0x333e00e829b184d 0x1b6c079813513b1 0x32f437e87bb02b6)))))) (q (q (q (q (q (w 0x1b6c21387c70526 0x33242918ccf02b6 0x1c8c3de87bb0dfa 0x37414d87ab0f7e) (w 0x162206ec135003a 0x14fa14dc52104c6 0xa3a291cba717c6 0x324414d428f8a02)) (q (w 0x32f60b982d28537 0x304a664c00b001e 0x1a52609c30d0186 0x24a667c6a3093e) (w 0x17f43874cd388ae 0x1b9c07987d499ab 0x1a245f1833699af 0x32442b28bf299b3))) (q (q (w 0x2f8c66883369923 0x1bd45b4870c99b7 0x337e2ec87da99bb 0xc2413188a505ad) (w 0x33865d4858a914b 0x1a3a671c1011971 0x24c403380bb1036 0x741038ce5803a)) (q (w 0x4d4674c0f519cf 0x2ae43434ceb81ba 0x7409a8ceb1573 0x1e0c28686d499d7) (w 0x1d8c38c877f0f0e 0x33be209885099db 0x1dac36e80bb1299 0x404250860099e3)))) (q (q (q (w 0x746768cf119c6 0x1f3441c87848c03 0x180607a86010eda 0x28bc13e85bf0e15) (w 0x1284457870f0652 0x1bfc36586f717ea 0x56c30087010dea 0x33c606e813519d6)) (q (w 0x8f4384814f0295 0x33ce1b6814f846a 0x1c34387847316d5 0x33de033868e99eb) (w 0x2fbc40d87370da9 0x20e43e64cf98176 0x4042508cb899f7 0x1d8c369876b19fb))) (q (q (w 0x33e607a8cf90eda 0x1c343808b6f0dfd 0x56c07a8cf90d96 0x37409a8cf119d6) (w 0x1a44645801c96df 0x1432675cb6f1917 0x1e643ca871d0f3a 0x56c36b86f90eca)) (q (w 0x4d45b7879b19d6 0x2ffc00e4b6f803a 0x32fc36a4ceb81ba 0x1e0c67ccb1319e3) (w 0x1bdc07a813519ff 0x33ae06e8ceb02b6 0x81c680cccf19c5 0x340434a4d0380ce))))) (q (q (q (q (w 0x3416681801c9a03 0x14544c583570d11 0xc342f78cb70a42 0xb54139832c9a0f) (w 0x227c1108d0701b2 0x4d4103810106da 0x59c682830d003a 0x2dbc06e80f5026a)) (q (w 0x21044a64d0799d6 0x1b74684cc7f04e6 0x34364588ce31a17 0x3084687c8691315) (w 0x8f455387d5128a 0x3c41b6801d046a 0x7741964d118dba 0x25144c586e504e6))) (q (q (w 0x1b9c2098c210532 0x12841b68235047a 0x3446688810119c6 0x4d4683815b1a1a) (w 0xc3406e80f5003a 0x22ba675cceb16de 0xdb2683c70f19aa 0x4d4683814f026a)) (q (w 0x17ea675c01d19d6 0x16340ad85451162 0x8f411d87e30d2e 0x1fa41b682351552) (w 0x28e465b4d13826a 0x1f8c2c68c910ac6 0xdb411a8aa9047a 0x33ac00e81351a26)))) (q (q (q (w 0x33ae67b801c9553 0x1e0c675815b19f1 0x33ae06e80f5026a 0x338c66fccdf0fb1) (w 0x4d4681815b1632 0x344e0d089b099f3 0x404110c2210655 0xdb411d86951a2b)) (q (w 0x28361cf8a0c9a2f 0x16342ab88b90fa5 0x1b7455387d501e2 0x1b9268cc23d046a) (w 0x1b9c20982991172 0x34640808ce30942 0x56c1b68235047a 0x4d46758cf91a2e))) (q (q (w 0x2aa406e80f5003a 0x404110836c99d7 0x306e4348c1a8443 0x346e3e68cf98202) (w 0x37409a8ceb0f0a 0x13742ed4b6f96de 0x56c55c4ceb89c2 0x11cc26184a10d96)) (q (w 0x7409a86ff0e1a 0x2dbc55480dd01ea 0x2fca554cb6f0e02 0x262a538cc9114e2) (w 0x29c42e68a070556 0xa6e186829b0826 0x32ec0ad8cfd0dad 0x3d400e81350f32)))))))) (q (q (q (q (q (q (q (w 0x374554877d0f36 0x17ba06ecaa90df2 0x2ec3b54a718a2a 0x333c4574aa98f76) (w 0x7403383490d46 0x3ec3204ab98292 0x32e41d283cf08d6 0xd243514b6f9276)) (q (w 0x1a4c3508473130e 0x2ae40a4820700ce 0x5243ac4ab9803a 0x20a452982689923) (w 0x33043424d1d8b7e 0x52464f86930d2a 0x5241b64ab99572 0x2b32690c23d1a3f))) (q (q (w 0x5246594ca99952 0x23464c4d238ade 0xc8c0a481330c16 0x1c9c089806900d6) (w 0x34963b581930f5a 0x2e9a654cca90265 0x251412e8d278682 0x1f542098c21144e)) (q (w 0x2aa469287d11a46 0x3ec6654d23803a 0x11ac2388cb9098a 0x34960a48cb89997) (w 0x19244fbc47113ed 0x184c692849d0936 0x2d40a480690262 0x1d9c38a876f0172)))) (q (q (q (w 0xd045f14d258176 0xbc02e83371a53 0xb1c03f807d04e6 0x347c07583fb046a) (w 0x34ae0a48cb9098a 0x1fd25bec25d16f9 0xa843b089770692 0xb1c604800302de)) (q (w 0x34b60a481331a3e 0x1ac0c98d2b093e 0x34be1a1877a9a57 0x30845be83410e2d) (w 0x348469587750826 0x11a44c38d2e9a57 0x1c5c18980a501c6 0x1dd4610841316fa))) (q (q (w 0x348469580ab0176 0x348400e4d2b8292 0x52424f88ae9a5f 0x34ce038836c9a63) (w 0x1ac0a48d311a5a 0x2df46934d2d803a 0x1dc42098c21144e 0x34ac6978d2d0eea)) (q (w 0x281a693c01d1a46 0x2e9c1898d2d856a 0x104c6108a2716fa 0x2ec3b88d250eea) (w 0x348c693801d1a56 0x34961a087249a47 0x1f142098c2116fa 0x348e691801d1a42))))) (q (q (q (q (w 0x349e68f85611811 0x3b405f8d2b9a66 0x1b7405d81490266 0x743e787270f5a) (w 0x2ec0a4813281db 0x1b3405f8d269a67 0x3cc07d86d90dc2 0x1bb2366c01d1a66)) (q (w 0xc4c50385cd1922 0x289c4e08c25174e 0x335c37184131842 0x1b340c98d3301e6) (w 0x7406e80ed1a5e 0x1dac66086d281db 0x2ae4691814901da 0x52428640ed81ba))) (q (q (w 0x1b6c39187bf0f56 0x348c07687690f76 0x3b655c801d01ba 0x1eb43ec84731951) (w 0x44c19181490e4e 0x1d8469546cd8176 0x1ac05d81490266 0x11cc39f87f30f6e)) (q (w 0x4cc53084c28db3 0x1b3436c86e38176 0x52400e806b00d2 0x261c1a4877a8d9b) (w 0x1b3443a876b0292 0x5242d846cd81da 0x52440182c48b63 0x200e1e784948db3)))) (q (q (q (w 0x1f2a530c49d098a 0x1f243dd85b10692 0x2fba2d8c0ed0d9a 0x1da2366c1491846) (w 0x1efc39187bb08da 0x3b42d886cd0f56 0x15d2076c149003a 0x11b61498bb702f2)) (q (w 0x20342d8c49f1971 0x3ac68f823d0faa 0x6fc03b46cd8292 0x2e9c02a8bef805e) (w 0x15d42368341068a 0x308e45582931436 0x239c4c3842116dd 0x1ecc4068809093e))) (q (q (w 0x34843ea87390fde 0x2df46704b6f8292 0x4cc2098c210156 0x1b360a480eb0d9a) (w 0x30845be8d291765 0x1ac3668b6f0826 0x1b361868c2300d2 0x17451c840d00f1)) (q (w 0xac0618c1301ce 0x34c43e54b6f861a 0xd2400e86cd0f76 0x52414983348d9b) (w 0x1d6465c87da9847 0x1d660758b190292 0x135415a84f30bd5 0x15d4236896f1806)))))) (q (q (q (q (q (w 0x1ba2601c2931436 0x328a648c7d7197e 0x1d646018c91115e 0x2c6418688ab0292) (w 0x37455c80ed0d9a 0x1d6445787ca8eb3 0x3b436681491632 0x21023acc0dd1572)) (q (w 0xc34261813308b6 0x251422d898a9083 0x8d426184131842 0x5244208d1f19ae) (w 0x30845f8445b861a 0x116c41b8343068e 0x109c36d445b9a5e 0x1eac3df87230f76))) (q (q (w 0x347422d88418f8e 0xc3445586cd0eb2 0x2ae40a4801d01ba 0x6ac57a445b81da) (w 0x3102366c02b0186 0xbfc1204759821a 0x15d423681790612 0x906085810d0526)) (q (w 0x47426383fb00f1 0x2bd607380df08d2 0x3ac43285b110cd 0x2a9c473880c8b63) (w 0x8d403f83fb0826 0x2bd416d836f106a 0x4cc05585b10056 0x1e22d8c0eb0292)))) (q (q (q (w 0x131467083fb00ba 0x127c01580c3130a 0x16c43dd87cb0eb2 0x42c08683230292) (w 0x3045cf45b18692 0x2e9c2c58309130a 0xd041498b5f068a 0xb5c1a28bb88b17)) (q (w 0x3c39448658186 0x2a9e5d2874516aa 0x19fc4338a090e51 0x14419782d290cf) (w 0x1e403b83f3037e 0x2a9c017886700aa 0xd044558865068a 0x21960a4897d0b16))) (q (q (w 0x1f243e58b8f16a9 0x16c42c588650f76 0x43a2d8c01d0692 0x3342432c0070012) (w 0x2d6c36d48678686 0x2bd658c8cde954f 0x1eac3df8723154d 0x2c640a48af51972)) (q (w 0x2d6e0758c22954f 0x2d6a5cfca2307f1 0x52400e8aa712f6 0xd1c4334b5b81d6) (w 0x6fc19882d290cf 0x114433802f00ee 0x219e5ad88ab021e 0xc2417f834719a1))))) (q (q (q (q (w 0x116c2d88b5b10ce 0x219e06e8ab901da 0x22ac33f8c9d10b5 0x37c228809296b7) (w 0x30c448809381ce 0x13dc5cf44518056 0x25bc19b84d5009e 0x2c641498a1b0aea)) (q (w 0x5242288b5b1156 0x1b6c64e86ea96b7 0x2d6c5538af501e6 0x52400e897b0292) (w 0x2ae4076845b0b62 0x2f8a553c86701ba 0xcdc1a184d50342 0xa4c50d857512de))) (q (q (w 0x198c213496f868e 0x1ca4335863f02d2 0x3a0b4c46d0cfa 0xfec555463f8686) (w 0x1f6423984c71966 0x2ac48287b08cc7 0x198c4b98ccd08e6 0x198a3d8c149003a)) (q (w 0x1ec40fb83370fda 0x25bc31f802f1082 0x22ac2288169068e 0x5a62d88149003a) (w 0xd1c228c68919b5 0x5a418482ff0cc7 0x116c2d88867154e 0x3b60768ab901ba)))) (q (q (q (w 0xcdc1a28bef17c5 0x1541a082931436 0x116e239893882d3 0x16c6005801117f5) (w 0x1ec61a1834719b1 0x224416b80210125 0x18b44b140938186 0x3c01780470396)) (q (w 0x442023c30d03d6 0x2df2316c0070012 0x3c08847ed8826 0x52467348678022) (w 0x10342aa807c920b 0xfba2aac05d1472 0xe2c026840d184a 0xc405380a3023e))) (q (q (w 0x1742aa80e701c6 0x47e3f6862d10d6 0x47451c840d0391 0x308401780df01ce) (w 0x18b4435811f10ce 0x47e4c3877a823b 0x3d40998aa90176 0x294071846901d6)) (q (w 0x18b44358149023a 0x3744be80f5120a 0x2d5c2f643ef81da 0x15565ac8a390062) (w 0x174435c21100f9 0x25564aa812892df 0x10344aa80a70715 0x5244b783fb0822))))))) (q (q (q (q (q (q (w 0x4043b1495580ba 0x24144aa835a92df 0x25ce07680f501ba 0x1264094805f0aa9) (w 0xad418980a5145e 0x52406e890512e6 0xfbe1f780ed01ea 0xd5c08e831b10cd)) (q (w 0x4760a48ce906aa 0x32a482c03100f1 0xc429280e70016 0x17bc2f685cb0716) (w 0x17c0e449739472 0x4a24b9c973145f 0x121c51c84b300be 0x28c008802f01d2))) (q (q (w 0x172c2f644b392e6 0x1044206838b1472 0x2ec40d872892e7 0x1c5c008800f0016) (w 0x25cc2598c2115ca 0xd5c4be80f506aa 0xfbc0a48ce9023a 0x17ba08ec0ed01ba)) (q (w 0x14cc09443ef8a42 0x746828cf68967 0x27441f45338292 0x29c4ec80e2813b) (w 0x104651c84110716 0x1f241fc30d10d6 0x52441f840d1396 0x7242068410907f)))) (q (q (q (w 0x34b44bf44118292 0x308403c88670062 0x14cc41f84110826 0x274088804d008a) (w 0x3d406e80eb0c5a 0x11608e830d01da 0x6dc29286891315 0x15541ad404d861a)) (q (w 0xaac3444411861a 0x30844e0898b0aab 0x17c25983eb0392 0x14cc4aa8411081a) (w 0x3b407a80dd008a 0x37a022c11d061a 0xb3c07343eb814a 0xe2c0db83bb1316))) (q (q (w 0x28e42f785ed0b96 0x13453641b7861a 0x28e465b85ef0bda 0x7144d8404d861a) (w 0xcd21ddc5ef1052 0x219c1dd8cc5053a 0x274088804b01d6 0x2c0b9404b861a)) (q (w 0x20a41dd89b1001e 0x4463448cc8813b 0xb5c14e81c517d9 0x16c09480d505aa) (w 0x274088898502fa 0x37a02dc4b5061a 0x30400882d70386 0xd54025805b0146))))) (q (q (q (q (w 0xc340a48357009a 0x47407680dd008a 0x2c01083ea808b 0x12e061898505ae) (w 0x180202dc1771979 0x27607680450292 0x2c640a48cf10f05 0x35618681491a1a)) (q (w 0x19c34a8cfd0d09 0x52400e811d99ee 0x34440a48cfe8253 0xc340a4801d0252) (w 0x3d4022809d01aa 0x1c9c48f404581da 0x40464c80030f9e 0x4cc03580690446))) (q (q (w 0x8e411b80bb0292 0x2ec17386d8813b 0x1f6206ac7630f22 0x52409988e30202) (w 0x1daa04ec0bb013a 0x7406a809d0442 0x102204ec0f50292 0x1e4206ac6430cb2)) (q (w 0x4a63c987831412 0x204c111c49f19c5 0x283461544098fb2 0x18340bd85ad0cb6) (w 0x140425482f10bb6 0x30142ec8c51098e 0x1c9c3d687db0faa 0x345423981490f9e)))) (q (q (q (w 0x8d411e82370472 0x4a468184091a3e 0x52466344098292 0x2b9414f85048823) (w 0x104c452858d0aca 0x8f411d878d0d1e 0x2ac05a8d1f046a 0x1e0c3c884730822)) (q (w 0x102438c877f0f0e 0x235c6264411803a 0x202c209858d10fe 0x1f6468f8235047a) (w 0x52400e84091a2e 0x25dc32a84b08967 0x176c2f082a70882 0x140426184c707aa))) (q (q (w 0x34643ea8113180a 0x1c9c68f8235047a 0x7468b85f10f9e 0x12cc11084730292) (w 0x52400e84090822 0x3b4022809d01ea 0x27605a8132808b 0xdaa076c3091495)) (q (w 0x29407144098ac2 0xd1402a81c88823 0xc344558b6f0e5a 0x1ac3b084088963) (w 0x1f7400e813306da 0x1f3405d87af0e56 0x102602287bd0eda 0xbc1b6823500ed)))))) (q (q (q (q (q (w 0xd1402a834117e6 0xc344558b6f0e5a 0xc3418f83348967 0x1f8a18fc8a10dbe) (w 0xc7c14d83359822 0x7406e88f10966 0x102402287e70f7a 0xe842518482863f)) (q (w 0x108c56684670926 0x102605d864f017e 0x128c241c3a71199 0x15ec2fb857d094a) (w 0x1d8420444b38bf6 0x183431781e30322 0x6462a7854702f6 0x2acc2598469032d))) (q (q (w 0xda417182dd0322 0x2fca0c8c0bb047a 0x1f8c61087ed0682 0x1cac3ee80cd0322) (w 0x1f9c3e683230f5e 0x1f8a0c8c7bd003a 0xda45f9823d0fda 0x78e16d83130636)) (q (w 0x740f1819110c5 0x1b7c42187e70646 0xc7c06e876d0276 0x11c0284191808a) (w 0x308425883f312e6 0x1540b4834117e6 0x2dbc396810d068a 0x1b7c0c8830d1156)))) (q (q (q (w 0x1f9c18f813b1086 0x238a023c04501ba 0x98c1414051847a 0x2fc3b0809c82d3) (w 0xbc40bd809d80d6 0xdb41b582370472 0x1ebc39587dd003a 0x11402387cd0f7a)) (q (w 0x7460c8c088323 0x175443c87bd0eda 0x1cb20f1c045008e 0x15fa131c10d0216) (w 0xfec2fb84a30eae 0x1f9403c85ad11ba 0x98c396858b00aa 0xd045f9804b005e))) (q (q (w 0x22ac43183450692 0x8f41b482db05e2 0x175419187af0e56 0x4ec36f88430f9a) (w 0xbc555404b803a 0x104c1a2834117e6 0x11c06e804b0fc6 0x64409d86df1086)) (q (w 0xb12023c1e3008a 0x9d40c680bf1352 0xcac19481d704f6 0x1ebc39587dd003a) (w 0x1143b687cd0202 0x63611087cc8097 0x64616a80c10ae9 0x125c24984a50789))))) (q (q (q (q (w 0x5ec32580bf0846 0x8f450c836905e2 0xcac0eb81dd03b6 0x13dc1ce41e38202) (w 0x1e42a183f90062 0x30439680550796 0xc644882d305aa 0x2ec023804b0f09)) (q (w 0x12e02287bd0eda 0x11c3c2818d0039 0x15b42a0418d808a 0xfcc209840d1166) (w 0x77413987e10062 0x404195832903aa 0x25cc51742218f9a 0x8841ab804d0536))) (q (q (w 0x1e1400e80dd061a 0x2fcc2098a7284c7 0x78c18482ff0fc6 0x1cac3ee87e90442) (w 0x78e3e687bd0f5e 0x15043f185451671 0x6841f984130fbe 0x2fcc18482d30062)) (q (w 0x1f840f1835706aa 0xca40ea81dd04e6 0x37413187e70656 0x12c0c68843003a) (w 0x11c3c287cd0202 0x4ec68d4031808a 0x1e1402580310dbe 0x17b2018c045008e)))) (q (q (q (w 0x54c1b640458ba2 0x12e01886fe808f 0x233c38582410b15 0x63638786ff16aa) (w 0x78e06180c10ccd 0x89427581d51499 0x127c4e842218326 0x1c2411a86ff0826)) (q (w 0x90611d8687047a 0xc6c1f742638e1e 0xc4c2e185ec84f7 0xa6e2ac89648507) (w 0x14242c78c391371 0x178430a87050a02 0x177c38585b7035a 0x8e411b82351272))) (q (q (w 0x1c2438186fb0dde 0x1c34239870f047a 0xb9c23985e0863f 0x10262e78cb487df) (w 0x128e4848c331821 0x147428082210e09 0xb6c2a28ae70bd6 0xda42fd83450682)) (q (w 0x2d5402385ab0d96 0x128c38386ff19aa 0x140c59e42218e1e 0xb9c23985e11272) (w 0x12c4110870c8963 0x1bcc38484a30e0e 0x2d4438642218e1e 0xd041738ae71676))))))))) (q (q (q (q (q (q (q (q (w 0x210c3658369068a 0x2b9a258c36d008e 0xd0451c84b384f6 0x210c365829b068a) (w 0xa6e258836d008e 0x210c36583411675 0x88414d836d008e 0x88601886fd0dea)) (q (w 0x88438682e706d1 0x22ba110c0310dea 0xa6e3658b2b02a6 0x12c61a2834115cd) (w 0x1bcc37b82630441 0x11c36542218062 0x337225ac0310692 0x19f227bc6cb02a6))) (q (q (w 0x1416007800b0022 0xd2425a814f09ed 0xc437b80310de6 0x14742f542218442) (w 0x33ca25ac5bf0636 0xa6a27bc6cb02a6 0xb4a14dc70f068a 0x17ac24281bf0ba2)) (q (w 0xc34290827b0cea 0x1c1c46d89ba8a67 0x1c2402584a3093e 0x199c38784b10a66) (w 0x22ac379829b1826 0x12e0188221061a 0xd8c54082b51455 0xa6c387804b0d96)))) (q (q (q (w 0x12e0188221061a 0x19d45d48a6705a5 0x8d411e87090a66 0x1bcc14d8c130096) (w 0x12e110830d0062 0x1c3436581531939 0xc402586fd031a 0x128437f404b8442)) (q (w 0x63636581530986 0x632110c41300fd 0x1bf427b870d08e6 0xc4379804b0692) (w 0x1192025c0310dee 0x2f400d84ed051e 0xb8c16e860d0c0a 0x1bbc112836903b6))) (q (q (w 0x64c04387030df6 0x23c2108106810f 0x133413e88fd0b3e 0x1d7c313861b0e16) (w 0xb7438287070c1a 0x7540ed81dd05c6 0x1bbc30c8369010e 0x18640eb86f50e06)) (q (w 0x15644e040878dea 0x2c0088676820f 0x10842cf418d801e 0x16ac55741db84fa) (w 0x1c9c3d6882a844b 0x31a4383428f8f9e 0x123214dc1d503ba 0x17c206829b138a))))) (q (q (q (q (w 0x17ec2f685451472 0x210c5aa86cb0b56 0x1bfc3878cd502a6 0x15421b1c30d1a0e) (w 0x16d41eb86470806 0x33545aa84c10bf6 0x5ec38786fb0dfe 0x7740eb86ef0e06)) (q (w 0xb6c17882f5091a 0x1c34131847306d2 0x29e40d6889884c7 0x80c281850f0e0a) (w 0x21a101c70708e6 0x44c120836905b6 0x1c3c19180f5055a 0x162410c88c2810f))) (q (q (w 0x8d411e87090227 0xfbc1b4831f0a02 0x1bd4043870d05ce 0x98a043c32301ea) (w 0xc4379808706c6 0x12c19180f501ba 0x201c24f87d2810f 0x98e17f8b6c8483)) (q (w 0x2fb42f582250e15 0x1bfc4b98bb10396 0xd5c1aa8ae70dea 0x1b2c421836905b6) (w 0x3d40a7804706da 0x1bcc043804b0646 0xa6a112c0dd0062 0xd5c383804d0aba)))) (q (q (q (w 0x11c24686cb03ba 0x21c112830d029e 0x53e01886f30096 0x9cc13e84530e15) (w 0x2d1c5f5838b0992 0x163c2a28707082e 0x1c242c4888d162a 0xfbc11a823d0a02)) (q (w 0xb9c66e884306d2 0x2802112c70d0dea 0x80c38485571676 0x19cc38385f10dfe) (w 0x75c0bd86210c8a 0x210c246835503ba 0xb6c17882f50d96 0x1bbc1b4804706da))) (q (q (w 0x75e112870d0e06 0x2fac5a385950cdd 0x15142ed85e103ba 0xa642c685010e0e) (w 0x1a1c3818413180a 0x8dc11d82390e12 0x11cc0eb8235047a 0x53c11282b90e1a)) (q (w 0xc8c07a80310de6 0x14fa025c0870096 0x28442740878b22 0x16920a7c5a30b4a) (w 0x1da07cc5a301f2 0x16606d8a3900b2 0x17ac24284f30de1 0x41430840db8bda)))))) (q (q (q (q (q (w 0x80e2908bec83af 0xc6018804b0e01 0x2e9a025c10303ad 0x13641a18347096a) (w 0x128442b86d683af 0x31343cc42258be2 0x17b211bc6f903ba 0x1e9423484cb13be)) (q (w 0x7ee0fd8883159a 0x11cc566819715fd 0x9cc3cc81fb0f4e 0x2ec60482c705b6) (w 0x7ee3cb81930df2 0x13ac2cc846904dd 0x8e621084cb032e 0x8e43d287330ae9))) (q (q (w 0x2ec16382730f32 0x8dc3be81930df2 0x1ea43cb874b0f42 0x13543d0874b03f6) (w 0x15744df41fb8f3e 0x2bb429282378716 0x17bc2f685cb160e 0x11a423987a7196e)) (q (w 0x1e6413e81970efa 0x8ee23984628473 0x2b1c2d487a70836 0x9cc3b282390f4a) (w 0x1e8c6778ace8473 0x1e9c23985030dc6 0x135c275850117da 0xb1c3cd82390992)))) (q (q (q (w 0x1e7c60482db0176 0x8e63cc86f90eca 0x29942f683d312e1 0x11a4238846b0086) (w 0x10840cb893b0926 0x11a4071426f893e 0x106c04a809b08c6 0x276a071c5a90aea)) (q (w 0xa6e3ce819704de 0x28843d385d70bf1 0x38c26484eb0a02 0x1ea424f829b0f4a) (w 0xb6c13987990472 0x1e6c05d8c09058e 0x1d9429681930df2 0x3740fd87970f3e))) (q (q (w 0xc43b2874b0f36 0x11c413f865083f7 0x10840cb863908ce 0x294c52884ee8473) (w 0x220c2d186f10142 0x3084513429b8b7e 0x294c44782c2855b 0x16942d182730142)) (q (w 0x1e8c2a385f50b56 0xa6c3d4849f055a 0x1a434882390f4a 0x1e5438e806700d6) (w 0x1e5c05d874b09c6 0x1e6c3d087990eca 0xab601886f903f6 0x1e9427f865d0b51))))) (q (q (q (q (w 0x118c0cb838d0836 0xab43d3847312b6 0x1e5c05d81fb0f36 0xc43cc87650df2) (w 0xc7e0ee8c4c855b 0x1df21b1cccb0985 0x1e843cc831f03ae 0xf4e2e185ea83af)) (q (w 0x308412e8aed0626 0x1e8a12ec51518f6 0x1ea424f825d1206 0x1e64033869103ae) (w 0x1be43cd84d90f42 0x130424f85ba83af 0x19341ca839f0746 0x1a405f86090cf2))) (q (q (w 0x103620e842300d6 0x11cc20bc95b08c6 0x13642c981d70f4e 0x1e5c3cc80bb055a) (w 0x1d2c3cd87950e3a 0x138c01886f90eca 0x62c57e41d783f6 0x1e5438e8238855b)) (q (w 0x1e643cb84e30eca 0x17d41e389d68473 0x16ac2e0849f0716 0x134c56b87a90aa6) (w 0x1e6411c87a50872 0x1e640cb87968473 0x11cc05d8416883b 0x8e43d38473083a)))) (q (q (q (w 0x1e6427187950e3a 0x1ac3b287970176 0x75c3a586f900d2 0x75e0fd80310f36) (w 0x265a0fdc41f0c81 0xb4c2f5898b0a42 0x29843244239861a 0x1ac09781310c26)) (q (w 0x65c1c780b500d2 0x1e9c23985af081e 0x167c2d582730472 0x1e7426584210b32) (w 0x1e7c3a587950e3a 0x108e0ee898c882f 0x123613982930efa 0x12342d4872f0ae9))) (q (q (w 0x1e6437c84170f4a 0x1e6c3d084d50f2e 0x105e018874b03ae 0x299432b838f1461) (w 0x124c24b849b093a 0x9bc42b44a38842 0x276c296879d061a 0x40409886d7032e)) (q (w 0x1a403584a301e6 0x128e296871d0f3a 0x13658389510099 0x1e643a584a30f49) (w 0x128e3cf87970df2 0x8e62df88690471 0x40411c83930f51 0x60c02c88768473))))))) (q (q (q (q (q (q (w 0x2e8c50d82d508da 0xc3414988ab14b6 0x16411c877c80b3 0x1d2c03386910f32) (w 0x118c5c0846480b3 0x192428485ba8473 0x274309849b0cf2 0x4bc05a89870986)) (q (w 0x11cc03580690472 0x13040968802813b 0x11cc04e849d0986 0x1c743ce80590f4e) (w 0x1e5c3cc874b0f2a 0x1be425185930f3e 0xc43cd81d7082e 0x4f436b405981ba))) (q (q (w 0x16ac13989c8813b 0x273c16b412d8b3e 0x32845b6412f89fe 0x8e61868cb708d2) (w 0xd5c36b813d084d 0x13644ce823915da 0x1e5438e879d0f4a 0x257a11cc74b0f2e)) (q (w 0xd5c36b8417827a 0x147405589a715da 0x2fb414d85e70e7a 0x1e6418682391052) (w 0x1c7c0f58aec8473 0x1df445583411766 0x124c36b80eb0202 0x1364210899d13e6)))) (q (q (q (w 0x1e5c18687410f4a 0x1be412e8cba83d7 0x1df4139842284bb 0x36a14dca1b05a6) (w 0x1e8c2a3829b12e2 0x1ea424f81eb04ba 0x164186879b0472 0x1e843a586f903ae)) (q (w 0x21a0f5c0310f32 0x267409781b70aba 0x1e94210830d009a 0x1662026c7970f32) (w 0x108402684c9025a 0x1e643cb830d0f4a 0x16fc24286f0809b 0xc3402684d31052))) (q (q (w 0x3fc0958362809b 0x127c13780b90926 0x2364083412b8842 0x14542f784851472) (w 0x4ac3d24107861a 0x1e5c3ca871d0f3a 0xf2c0f7843e8257 0x64457682950e3e)) (q (w 0x4ac269899d133e 0x1343d481070f46 0x1e6437c81eb0a5a 0x1e6c06e830d0e82) (w 0x13602c81d70062 0x169428082c909f5 0xb6c2ef85ab0bc2 0x89445a84c281bb))))) (q (q (q (q (w 0x2ac16a82730846 0x11cc3d28421032e 0x103423241078f42 0x123416a80ab08c6) (w 0x1c7408385930257 0x1e8423984e30f2a 0x108445a8196820f 0x4b409587a4825b)) (q (w 0x41c3d4849f130e 0x1be427187950e3a 0x1e643cb879b08e6 0x282c20741078f42) (w 0x125a095c7a509b2 0x1942096c0ff0786 0x2e405a812d0746 0x169c20d846308c2))) (q (q (w 0x16ac280812b091a 0x41c16d85df0bc2 0x1e5c3cc86f908e6 0x1e6c3ca871d0f42) (w 0x16427181d70e96 0x41e018804d0f4e 0x167c26680bf0cd9 0x2ac05a82d504e6)) (q (w 0x1c7421084e3032e 0x1e5c296874b0f2a 0x11cc095c6f90f32 0x4be3d287a70f2e) (w 0x177c2d589b50925 0xd1c2af877d0202 0xb6c18482ff15da 0x1e9c23986f9025e)))) (q (q (q (w 0x1e643d287970842 0x4ac16d8938825f 0x11cc3d2812f0f52 0x75c02c81070f2e) (w 0xc43cd804d0f4e 0x10fc0ea832c8257 0x1df438f81010796 0x6441398293052a)) (q (w 0x134c37c87990e82 0x134c3cb847301ba 0x1343d381070256 0xc43cd81d700b2) (w 0x1361048be28063 0x2d9202cc13d0da9 0x12844ab40dd8326 0x1432083c6cb0dee))) (q (q (w 0xd345d3412b827a 0x6fc27d412f86a2 0x6de18a83770396 0x75e09e81470d09) (w 0x15d2070c02301c1 0xad42d241eb8d12 0x2a4c3ec41ef8556 0x8963c888050dd6)) (q (w 0xc545d38689108d 0xd2c1bb834f0473 0xa6e30b870e84bb 0x44211cc23906ed) (w 0x58450841118022 0x75c54a868686c7 0x108e47e8476881b 0x109e5d38be31709)))))) (q (q (q (q (q (w 0x17ec3bd88fd1021 0x7541df85410a8a 0xefe5fa832b092a 0x1b7a21fc13d1299) (w 0x3040b9446d8272 0x123616a82d31122 0x77428280f10655 0xd4c5738ae517be)) (q (w 0x177224ac351069a 0x86411c8b89174a 0x2474280858d05b6 0x301420983631476) (w 0x4d4603423982c2 0x33d2251c361056a 0x2dc25182fb85f6 0xc40ae88b1026a))) (q (q (w 0x864511858c8947 0x4d40ae88b10946 0x19aa251c03106ee 0x2c0088b8908b6) (w 0xd3c12e8745001e 0x97420682fa84bb 0xb6c18c830f06e6 0x125411c80b70946)) (q (w 0x8e44798031003a 0x116e018801d092a 0x9f408080e30fad 0x7745f5832b04e6) (w 0x2b945ef8ba70176 0x38e1a58a871532 0xd8415a8c0705f5 0x2dc07188b1081a)))) (q (q (q (w 0xdc41ba801d092a 0xc422d82650422 0x7422d826511e6 0x2ec21f41dd8062) (w 0x1c5c5728ae70a0a 0xd441a6835317e6 0x28ec16d825c85f7 0x9761a5815d06ee)) (q (w 0x1b9c384812b0fa9 0x1dd439c87ef0f66 0x1a3c680868688b7 0x4d40b084c5080e) (w 0xa6c2b885fa892b 0x11cc26184c10bc2 0xddc51d82db044a 0x974458845b092a))) (q (q (w 0x22e2112c0b705f6 0x1bfc38386f717ea 0x4f448186e484bb 0x128e458829b04ba) (w 0x338c3e989030fb5 0x116c251825d19da 0xdc410880e31162 0x2dc17d822506ea)) (q (w 0x1c0418f87cc81c7 0x77407187e10f0a 0x33b2071c031003a 0x1a1a0eec40d1a06) (w 0x4bc043422583be 0x2624394431f8aae 0x1514007800b0022 0xd3c5d38745010e))))) (q (q (q (q (w 0x14c53240878696 0x1a1c1ff840508d6 0x1bfc38186cb020e 0x10340ee84c50986) (w 0x41e132823880a7 0x22c4029c52d00a5 0x41c05b801d010e 0x23cc01880e3063e)) (q (w 0x38c18f801d020e 0x4f439b40878062 0x8e64348422820f 0x99605b82fb0061) (w 0x130217dc34f084d 0x1c343438473080e 0x4a218fc70919aa 0xbea094c68f028e))) (q (q (w 0x21c07180310696 0x1c841df42fb84ca 0x1bfc37b870f17ea 0xefc48d829a87ff) (w 0x1b521dfcce317ea 0x1c643bf87870256 0x10fa1dfc3bf0ec6 0x10163c186dd1552)) (q (w 0x85c45983f300f9 0xefc15583610422 0x14c24a83ff080a 0x2dc018801d08b6) (w 0xbec458808701c6 0x228411c405384ca 0x1e1438087cd0fd2 0xbec45880530eda)))) (q (q (q (w 0x4ac3dd405384ca 0x21e39187ab0f7e 0xcf4071c33b08a1 0x21c3b4412b8672) (w 0xc40958052842f 0x5840008c2680a7 0x38e19c80e28257 0x114211cc33b0e49)) (q (w 0x99619c8a3b0422 0x1bfc36584a10449 0x339420242fb881a 0x103400e845b05f6) (w 0x14c4d98a8506a6 0x1b2a1dfc0b70062 0x24c21ffc6ff0942 0x130c1ff84050372))) (q (q (w 0x103400e8c7908e6 0x14c1a98a85016e 0x1a521dfc3bf0062 0xbec203868d0372) (w 0x1c220dcc40d098e 0x11cc63c42fb85f6 0x103422d81b9080b 0xc419f83be8373)) (q (w 0x14c542801d11e6 0x85c36d43bf8062 0x5741b08001022e 0x60c0c2826106ee) (w 0x2d5442f4217862a 0x2d543ea44238dfe 0x2d543514427901a 0x12560a3892c88b7)))))))) (q (q (q (q (q (q (w 0x109c24a845b0d29 0x28fc2d584690846 0x57459281cb0bd6 0x108e542831506ca) (w 0x137a112c2250e11 0x7740008b250396 0x108c458840d044a 0x8946498a85042e)) (q (w 0x2a1421188b1081a 0x51c41c41dd842e 0x108e3ba87d50d3a 0x1a8422d83931635) (w 0x1252213c0670d46 0x116e3ec869508e6 0xc7c0948423084e 0x1b6a094c33d016e))) (q (q (w 0xbec49881b9010e 0x7410b81dd0252 0xefc0188053150a 0x5740008360810f) (w 0x21c479412986ee 0xc400e8053150a 0x10344d9863a80a7 0x21e182835306c6)) (q (w 0x6e61a8834d0221 0x6e20eecce319e1 0x85e0188053060a 0xd4c206811d010d) (w 0x14c00e8c27067e 0x21e0188217150a 0x47217dc35305f5 0x2a1417d833f081a)))) (q (q (q (w 0x21c018821706a6 0x85c5428c29003a 0x2a1447840878062 0xc43808217023b) (w 0x1032043c0870ea6 0x145468742179532 0xbee3658bf516c6 0xbec1dfccf50df9)) (q (w 0xd8c10b80e30dee 0x2a64043870f0dfe 0x85e0188053060a 0x1c2c46e826f0e19) (w 0x6c45b681ad0156 0x44412e83250a5a 0xddc049825b022e 0x33543818135081a))) (q (q (w 0x21c38786ff0dfa 0xc402983051532 0x96c64b8360835b 0xc1454c816106ee) (w 0x99212eccd5044a 0x6b41df825d0002 0x14c37e8a99042e 0x442000c0870062)) (q (w 0x6b6182834b069e 0x103410381dd1925 0xc141b180e3042f 0x14c0d688b10002) (w 0x9ba12ec0870062 0x36c05586e91172 0xc9415a8b6d0362 0x1b6c12d81010222))))) (q (q (q (q (w 0x24c36a86e10dba 0xa6c09e840d06ee 0xc140d68001026a 0x24e043803100a6) (w 0x1e0206dcd0b0f05 0x36c0ee86db1a12 0x22c400083050126 0x21c0188053035a)) (q (w 0x24c09582648127 0xc40298087035a 0x2d541c9892a8127 0x4f436a86dd0dd6) (w 0x6b40ee40db8536 0xe4c42042658ae6 0x9943e587bb0f02 0x6b4458800101b6))) (q (q (w 0x24c043803100a6 0x9ac12d81108003 0x409583770672 0xc4029830504ba) (w 0x2d543874001810e 0xe4c34740938dfe 0x81c06dc0670d46 0x24e2f585ab0126)) (q (w 0x1f52095c31f0df9 0x206a06dc0db08b6 0x1eec3c08693028e 0x2ac049812b01b6) (w 0x72c0df82d71362 0x57419e837704c2 0x24e5428185060a 0x1b2c09481cb16c5)))) (q (q (q (w 0xc1437e870f077e 0x2a142068183030a 0xb4c547821681b7 0x6141828129037e) (w 0x36c54288b10306 0x2a1404980db1926 0x21c01880530002 0xd3c08e8bf28003)) (q (w 0x9cc23b40538696 0x1e12049c4f513a6 0x2284458809301c6 0x1f343f480530dbe) (w 0x21c00e80010e02 0x4380811d0062 0x1aca000c031003a 0x1ac2018c1490286))) (q (q (w 0x1a9a029c6b91036 0x331a043c14902ae 0x1e5c049c475015e 0x1e6437c86b30062) (w 0x7aa06dc21d0002 0x1ca2071c011174e 0x476008800f0016 0x24c36e894d0f05)) (q (w 0x12840ee405380a6 0x4a605786a50d72 0x25ac3dd412b80a6 0x208409581ad8db6) (w 0x4029412b867e 0x8740008129043a 0x6e41dd8469035a 0x4ac183833f069a)))))) (q (w 0x14e10e800106a6 0x1bf435383ff14ed 0xd4c10e800100a6 0x50c09e86a480a7) (w 0x1a9c0a686ca8253 0xd4c02981298252 0x14e06d821d0002 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,1425454),(24,864774697848676383),(25,954875282531164297),(34,623997043402050974995499638963),(35,53330676416541),(37,122407096840672632358789126),(38,98967926169768),(40,4464621008333423632416),(41,1139511317548761135),(44,6862891410292029530143),(45,828762946549137542),(49,7084234324780115484736),(54,19948973277228446670471174),(56,401447),(67,83569393803297),(73,3579078225696647274521),(75,842270998262898835),(78,7084252339176946802719),(91,12483739734),(95,14942159963120948469778),(99,12215058583),(100,869294794446397585),(106,277328795044833385046067396624),(110,4243233079294842822703),(112,65288156192370657376403591),(113,133602743779496),(118,65288746528717261354746001),(119,123615100178952994481725446),(122,12886425686),(124,9003105606937009897652),(131,3579078225698190778397),(132,282270278373146871828672757766),(136,828762948831117480),(137,1135039612953886896),(138,1115162498626862568999740343115066684305809434),(139,12953542686),(140,1058458625931321514),(142,98967590600794),(143,76169041687463665823301664),(148,85772108308513),(150,481935193410887691),(151,139103456207016),(165,1139547611097038878),(167,9003105606937009922230),(168,842271548421562534),(180,132506654679185),(185,91819019944070),(186,96218878656657),(187,98416089710726),(188,124804368777350),(189,14905419600110310195234),(190,92918531571846),(191,95117554827398),(192,99515601338502),(196,36574175444400737622622240),(198,1080962878159519856),(200,8966135534505979953305),(203,517963990832963606),(209,8966176081197418266670),(212,127008761045127),(215,1035927981531660455),(216,1035923583082487942),(217,1035927981128999046),(218,1035927981531652230),(219,8523413681683813367961),(228,594274090083935937877033230476),(235,702640713216827423),(237,4243192539750297198647),(239,508960090381090833),(240,1121529912375124149),(241,824242854582894622),(247,16309305525),(252,517972787932512298),(253,156546505898354161178027518096747805097990),(254,1053944578930204810),(257,9335174031211085889705),(258,1116992773347090489),(272,1085464277958140040),(273,37782510941182860168790047),(274,8855085727059414351902),(283,1139539913509339336),(284,869297544500674646),(285,544988887064920086),(287,8855301942176215605295),(288,1135035756072149085),(289,123616834470152191827386402),(305,100617461899414),(307,864788446912512144),(308,1099011913835569335),(310,1080969475564880016),(312,8855301946026721869968),(316,100617462104230),(317,1121528812863299737),(320,14757656497436332810258),(321,1121529912375025817),(322,1121528812326486185),(327,27203930336646697224339496),(332,1139543212648169648),(334,1089973376486105234),(338,1058448728716075162),(342,127008760193063),(352,100065759379479),(368,1085489020795486384),(380,75264229273503114548084790),(402,12282405030),(410,1080916691489513504),(430,1121502422369714342),(431,436884901674221593),(435,97311141593120),(449,2434136767347830231678982132613144),(458,1468229558448218118),(459,517972787932479526),(469,96768767778866),(471,9150666051479267508390),(477,626472923480504640305651679401),(479,1135043452049031198),(482,1486246156249423882),(488,58830449516621),(489,1121529913448792245),(492,4612231007314720849945),(495,121510599155912),(498,14832836817),(501,55617266144289887205113992),(502,1067447680156934282),(503,4464580493531110973495),(504,1094504467595583661),(514,74960116133564713265717280),(516,1121515068766724249),(518,85771571437601),(519,517963990832963654),(520,65288783476248604570755222),(522,91816201084998),(523,436899193714614294),(526,864754356279836694),(532,1121498024323154006),(533,12470512453668838203410),(537,73148646198803254827434014),(540,9335174031210683621558),(543,436881601528569878),(547,133605831188693),(552,842272097908883612),(553,133605831123122),(554,1053905541636317214),(566,702614320642777105),(575,8928908745346887942176),(576,129206173704365),(577,2434178864865653283477311055216692),(582,828762948696744074),(600,102815612772382),(601,75264524574530681231843358),(603,121509726724252),(614,194620672491619),(615,9187564044322738634838),(616,136355079839911),(618,15705358563),(619,16242229475),(620,16242262243),(643,1139547609419415733),(645,53332085841953),(649,2434149150677748454006948261855266),(651,106114617548970),(657,1062978716756705448),(663,73146875104243433854066857),(677,68727262240813),(678,563012082808397901),(682,12013895848),(691,1121528812594897041),(692,9335151511563212128460),(693,5111781311226231937892171847663784),(698,133605830836370),(699,76473745654662473696542925),(720,1135041812513890484),(728,810742502202146832),(729,1121523864255791257),(732,13724918087124272185396),(734,13724936103172250435636),(744,9298262511619103187123),(753,1117024664621293736),(754,563012083009781840),(766,68725987057694),(770,14351864145614343323654),(771,16442695788),(772,14499438098204019736582),(773,1825580289944514897476308764278790),(774,14315123789751604543522),(775,2312442300355490579888528234397714),(777,15089733908562725388294),(778,15089887040847405711394),(782,1134992874514612256),(783,76171514199743970781003945),(785,810743601982406702),(786,11744452651),(787,3187043),(788,3187015),(789,102816082608267),(792,68725987057750),(793,106114147655766),(794,601675432936124829964601581606),(795,136904768422069),(798,1121496924475826326),(799,1139513521606033547),(800,2028448957264014187361744988487686),(803,14942313105852063088706),(804,15052993570294320398402),(808,252561531298705554139634548742),(809,3187019),(813,3187027),(815,76171514199739022173347985),(816,1085466478122246230),(817,1139513522142904476),(818,2515266406971510306941989988876316),(819,80273610948638),(820,1035908187906162790),(824,127558852468871),(826,76171514199765411257778348),(827,1080944184179867760),(831,1116972981198831736),(832,1053922586415644778),(836,98968060395688),(837,68727262158877),(853,810742502202212376),(854,94015492808802),(870,1040432129505370247),(871,3357699267020460384281),(872,2535600817311215543840439949131810),(888,134156727894228),(904,414381199000559645),(905,10201538649),(907,819754099772031030),(909,837749804301860922),(911,864771402066083904),(914,98967590600790),(916,80273610948698),(918,80273610948704),(925,9187573055923462799573),(928,1040432681274515591),(930,1135006073687965820),(931,116009685147786),(932,1116998272918700064),(934,11812593707),(938,96768767778842),(940,842259452384034902),(941,869295345477476524),(942,117269494144196338226946082),(944,122407096840658888262115334),(984,139100771647642),(988,55011880609012222674599967),(1014,1085462628690796689),(1021,1089997560506671187),(1023,9298280537558256320614),(1034,9150666051479267565734),(1035,9298280542513911234761),(1036,1117019159009239136),(1037,409860003831472150),(1038,9150422796067836272662),(1039,837722313356206107),(1040,16644243545),(1041,436897547735801887),(1042,544999334170386520),(1043,1080943081916342302),(1044,1139547611231617208),(1045,2028448957264014187371642338213922),(1046,436899197540114461),(1047,14228791441),(1048,129205167055014),(1049,828762948495417479),(1050,508942495779250208),(1051,1080949679992873053),(1052,3357699267022003896351),(1053,29319808824925078294028319),(1054,1058439924568932382),(1057,9664208929),(1058,1094477525801844870),(1060,68727597793333),(1061,132502896615594),(1062,132506923163821),(1064,1139543212648366288),(1065,1139547611231568050),(1066,1139543212648317130),(1068,20605488388510002600252167781001789506),(1069,80273610948694),(1070,55314591967526261657600136),(1072,1085473625417785504),(1074,10470252679),(1076,12012970010),(1078,96768768712843),(1079,1116998272918667321),(1080,1040432131183337622),(1081,136345415245854),(1082,136351656386614),(1083,9187573042176412975271),(1084,1116998272918749241),(1085,1040437629077037231),(1086,14315123807345938333762),(1088,1058448728581857446),(1089,1139547611231699122),(1090,1094504467595583658),(1091,127005875372207),(1092,1139547611231748312),(1093,1121524407836917846),(1096,101167352135815),(1097,1044962120432017583),(1098,127005875364010),(1099,1035891143059628115),(1101,1094503917571219657),(1102,1053905541636317280),(1103,1080959577744744497),(1104,85768349671451),(1105,102816149790859),(1107,9150670557827942449320),(1108,106115154436265),(1109,842274297670213779),(1110,132505715417264),(1112,16912711773),(1115,131955691233424),(1117,292764765259038737),(1118,11745411121),(1119,702614320575668246),(1120,1135037413930442924),(1121,9298244509318241452204),(1122,7084382987553988771984),(1123,1035927975893524519),(1124,102816149790893),(1125,102266796662930),(1126,297140974714950986839901093940),(1128,455616342022563348727372857480),(1129,1053944579131490442),(1130,819738700904062999),(1132,16174973137),(1134,68727597850716),(1135,6272586602632224104499),(1136,837757502158413910),(1137,544971292731113504),(1138,1139543212648317098),(1139,563003285842821152),(1140,1080916691489529873),(1141,129205167063215),(1142,1139544862318485724),(1143,864757652734271518),(1144,79171280035871),(1145,9664462895),(1146,139104060407989),(1147,11745468586),(1148,1433773),(1149,11745444009),(1150,63225878470682),(1151,869295345208991904),(1152,8855301948225745174700),(1153,68727060914268),(1154,7674750846159474008204),(1155,132506655146185),(1156,563012083009585200),(1157,2434178864865468816020628893401122),(1158,9335174029561080512725),(1159,9150670557827942711496),(1160,1116998273120706712),(1161,9298280542513307254996),(1162,544999332425170969),(1163,1121515066820534441),(1164,129204361674891),(1165,8965919329282165530650),(1166,106115020226720),(1167,16616688732438838669006218255830958086),(1168,869295345141883040),(1169,1058448729051619463),(1170,1094477526070509718),(1171,1094477526070542490),(1172,139104060383445),(1174,508960090112655377),(1175,136905573990569),(1177,391830761847865369),(1178,1094498968359362743),(1179,828762948898046099),(1180,563016481593032760),(1181,563003285842837578),(1182,1099011915513651410),(1183,1139547611231781084),(1184,1121523865060974745),(1185,1085497268072095913),(1186,1121528813870252208),(1187,2028466291749516060052333485178886),(1188,72845455022300008735309849),(1189,8892375597952793968813),(1190,265729972281516054),(1191,623997044361407791257462661287),(1193,1099011914909311159),(1196,132506721837229),(1197,396364600662482975),(1198,436899747295928345),(1200,1121530462130856089),(1201,1121523865061089449),(1203,139104932790453),(1204,35737684934681),(1206,391843406298734618),(1207,6863008500583537827867),(1210,127008760971399),(1211,122105197422654854925770786),(1212,563003285641101341),(1213,12415672352),(1215,1035942277062131846),(1216,102816485294234),(1217,1040432130579177622),(1219,563003285842886688),(1221,8486331036855090659496),(1223,1103483076057931942),(1224,950360688727310483),(1225,1089954680358510679),(1226,824256049930616982),(1227,9187577558973266985127),(1228,1121523315976634537),(1229,1040455771153162409),(1231,1121529913046130869),(1232,1121530463808970968),(1233,623997044361407791257462669479),(1234,16442695772),(1235,1121529911972389045),(1237,13960298567),(1238,414381198463688735),(1239,134156727763125),(1240,8929061902373466046630),(1241,139104932995265),(1243,1139543212648243404),(1245,129758144192651),(1246,145657470096019569166547312004427082432546),(1248,1121528814205984976),(1249,1121530462130938039),(1251,3210026233591257890847),(1253,11878801440),(1254,517972787932577842),(1258,517964540790104090),(1262,436896998114123801),(1263,134697892724818),(1264,68727262290027),(1265,391830211756498961),(1266,2535581007851665260734022372622370),(1267,85214298890262),(1268,76473745650166570851860680),(1269,1085496718383251629),(1270,136903694680181),(1271,1121515062860415033),(1272,623997044361371742119478616244),(1274,127008761045161),(1275,508960090045882400),(1276,436899197137166362),(1277,129204428857517),(1278,53332555776029),(1279,133605831155925),(1280,132506990280849),(1281,8670879537985821442187),(1282,76171477315286115515269330),(1283,1121530463808970936),(1287,1121523315305160857),(1289,9298023757610289201184),(1290,8929066404872709161106),(1291,1085495067505270953),(1293,1094477526137757862),(1294,16644776141),(1295,136901546647657),(1298,2150183021712667094620374800023562),(1300,8929061901822569136274),(1302,136905572950073),(1305,132506923581645),(1306,76171219020306446674157740),(1307,132502896590993),(1308,136903761952921),(1309,1121502421899804825),(1310,119303521927200),(1311,1121523865061171353),(1312,1135043453593067613),(1313,4612194978517769134112),(1314,842273746773524627),(1315,1121529912375042229),(1316,9335174030111171870889),(1319,1094503917571219669),(1321,14564352146),(1322,1035927981598785670),(1323,1121529911972421813),(1324,6494033124652764766344),(1325,73450729886136926427529384),(1326,1085466478256726161),(1327,76473745663680668939780273),(1328,436899196801646618),(1329,544988887064920134),(1332,3911052058432072990726),(1333,132502896558225),(1335,1044962122311000233),(1336,1121528813870317752),(1337,1085496716772614289),(1338,869291496448458905),(1340,12027736551604970209352),(1341,4317056072838673784854),(1342,6752197464743073595478),(1343,1121523315976298665),(1344,563003285641371677),(1345,133604757094517),(1348,1049465169229701254),(1349,1121529913046163637),(1350,1040428282691272873),(1352,132506990543021),(1355,117570471193471488694116358),(1356,106114147655710),(1357,9150670557827942441133),(1358,98416425255046),(1359,8633913996643820191879),(1360,1040432681274695830),(1361,96217066455174),(1362,292764215570333721),(1364,100061598179351),(1366,127008157278374),(1367,4280162589091381600311),(1368,626472924366146514227314466984),(1370,517946396499173414),(1371,8929305058264664907793),(1373,1121528813870399654),(1374,4612231017210728349721),(1375,32439284441130),(1376,522480785875066930),(1377,1121528814205796553),(1378,1139547611231699156),(1379,1139547611231699126),(1380,11745443889),(1381,129204428857483),(1382,396364601467789343),(1383,12886081569),(1384,1121530463204548777),(1385,1085496717980688557),(1386,129207784284330),(1387,9187577560622870315190),(1388,824256598410534944),(1389,1135039063265132714),(1390,8929021365024385925136),(1391,1089970077414260850),(1392,106114953126063),(1393,7121253958802984001682),(1394,837768498281513018),(1395,98967590600734),(1396,810744701695393960),(1397,100617059385479),(1398,864790096045736000),(1399,58035339234529919429312576),(1400,52893714634373617651286047),(1401,102816283992218),(1403,1094503917571063974),(1404,1094503917638443174),(1405,101716571013289),(1408,139104597278893),(1409,837765749569536138),(1410,9335169526511208620205),(1411,1139539913509134509),(1412,1139539913509036205),(1413,101716638163113),(1414,12416573609),(1415,1134992874514653275),(1416,102816082665617),(1417,837755298839748666),(1418,1139543212648366256),(1419,9297978721614351261750),(1420,138548934877277),(1422,96768768680071),(1423,6899893028269067485214),(1424,1058448728514551943),(1425,1058448729185837225),(1426,1121502421899878560),(1427,1053911039865626654),(1428,623994626140594960057253593254),(1430,127005405601927),(1431,96768768532615),(1432,129208119345182),(1433,130304678682797),(1434,1085496717980590253),(1435,544997684567400496),(1439,1139543212648267957),(1440,1121528814205984944),(1441,11812593837),(1442,436899197002973213),(1444,1121528812326559913),(1445,128104917229737),(1446,98967926145110),(1447,15637799081),(1448,9298280541963685331113),(1449,127555698098265),(1450,68727262158939),(1451,1121531011081502901),(1454,14564303000),(1455,9298276039463032750258),(1456,73146875099735434166681735),(1458,517972787999858726),(1459,130305752514731),(1460,66524816007200),(1461,563003285641101342),(1462,101167352160406),(1464,7121276478999942758446),(1465,599232499111751435999570624679),(1466,136905372786861),(1467,75264635363083714307678375),(1468,4929100957977402469016370397888576),(1469,75264635363083714307678358),(1471,62126769307665),(1473,1094475876803190950),(1474,9298240006267967209642),(1475,810744151738220678),(1476,1116991675178483832),(1477,63228361768982),(1478,133047350132758),(1479,1135040155125456982),(1480,132503701938349),(1481,85772310077578),(1482,1049431082355728518),(1483,1085482419967197336),(1484,869297544232296616),(1485,8892389116999019921579),(1486,76171477315281164759933111),(1488,522480785270988887),(1491,124806650757288),(1492,842273747646120104),(1493,6641602578041531351174),(1494,9298249016208954138736),(1495,4243161012903637934105),(1497,6899906535768945041562),(1498,7121285486199533084817),(1499,1094477526137757831),(1500,6899911046515666509959),(1501,18777373889419200718953653516160606242),(1502,100617126535303),(1503,4464630029828476837910),(1504,1040434330542137483),(1505,1139547609755197624),(1506,136903225057464),(1507,114362766925959),(1508,9298240006267967234218),(1509,100617126535337),(1510,1040432681274720431),(1511,8523238036351483216022),(1512,5111783787408689352836095596200105),(1513,8671010152272834715817),(1514,544988887400505376),(1515,127001244287006),(1516,9298280542513306992820),(1517,76171514204268461733347497),(1518,517946396499173398),(1519,1053941280395296874),(1520,824254950418882710),(1521,98967590625448),(1522,85765866643483),(1523,828762948898177171),(1524,100065758928919),(1526,1139547611231748280),(1529,98967590600800),(1530,85768014356507),(1531,102264782405655),(1532,79167052046361),(1534,1035926881885814886),(1535,102264245534767),(1536,9664413743),(1538,132506721845393),(1540,391843957598109727),(1541,128107668996248),(1542,129205167055017),(1543,94011465785382),(1544,62126769430560),(1546,1049465722005479594),(1547,14905496164052754554914),(1549,6751801097391215730714),(1550,869297543963803744),(1551,1121530462466408600),(1555,9664380975),(1556,11678122070),(1558,66526963572761),(1559,1010193227901060127682560852034),(1560,19940793260981850140194676532354359330),(1562,810745251450986582),(1563,6863017558368784269427),(1564,123315045737123898500644930),(1565,1010195646232350740450671951938),(1566,9150449851749722759200),(1567,5608373201693344792600),(1569,4612231016111954927664),(1570,468430992672481327),(1571,1058472918575931567),(1572,1139513521606033494),(1573,58337570441701508061601878),(1575,563012083009781808),(1576,53330676482079),(1577,623994626214584604382704558251),(1578,8633913992244163068039),(1579,9187573052624927580329),(1580,623997044324487282614945054891),(1581,563012083009732650),(1582,1085466478122491990),(1583,11476099122),(1584,12885606456),(1585,5771894840),(1586,1116998272918667295),(1587,136352328237142),(1589,563003285641543712),(1590,1121523315976601804),(1591,4612194978517701885969),(1592,7121276477350540943446),(1593,869290945887281238),(1594,127005405601961),(1595,1116976276981907488),(1598,522480784801194034),(1599,32438948716573),(1600,1116998272918667296),(1601,9335137998015349260457),(1602,153824247165813226898073070772647151149090),(1603,105564995239968),(1604,792729745644314653),(1605,105564794388544),(1606,436899197137412125),(1607,105558888022048),(1610,132506721984657),(1613,74959156637157203684622366),(1615,11677196305),(1618,96218676469792),(1619,6752197464743610499168),(1621,100617059377297),(1622,824254950418989206),(1623,100617059377302),(1624,1080913392954630176),(1627,1139547609419391129),(1632,3579078225696647274525),(1633,3431504273660417630230),(1639,1134986277444886544),(1641,134702188167317),(1642,138544975421470),(1646,1116992767508348958),(1648,6899906536868456636566),(1649,29319845736439718850330655),(1653,8121000024),(1659,837748699420811295),(1660,6751918194281874194463),(1661,3542166707759099412511),(1673,73148535320217816925634729),(1682,842267699593846870),(1684,842267699795263645),(1686,1121528813870055605),(1689,3579060199205053390874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0a06dc3010a0d 0x33dc08080671266 0x1a9c23a8b6a8257 0x4ae613812b0e1e) (w 0x1f2a0a6c3cd178d 0x1c320d6c6c908ea 0x28f44e141b987b2 0xad44588c771162)) (q (w 0x77610e80010696 0x11a40d689a51385 0x22c410e80010986 0x774088834f03d7) (w 0x4741a7861c840f 0x1aac3678ae4842f 0x85c30e834f0c66 0x81c10bc3bf1042))) (q (q (w 0x77610e800103ba 0x77419c833b0221 0x874000821683bb 0x2e7455e8ade840f) (w 0x1d143558ba71712 0xbf418382070676 0x87400081dd05b6 0xd3c0a186aa83bb)) (q (w 0x774094834b1532 0x2c920eec21d0002 0xdda103c25f02be 0x300210bc25f02be) (w 0x85c10e80010256 0x4ae0ee8303067a 0x6fc0e58a1b13e1 0x7aa12dc303030a)))) (q (q (q (w 0x22c463b41eb8256 0x874000812b03d6 0x51c0aa86a68257 0x1a1c0a1868282ab) (w 0x4a410b815582aa 0x40ee83030256 0xc0c430412b843a 0x7ae23a86be83bb)) (q (w 0x1e6212ec3251361 0x1be401886b30126 0x87400080530256 0x14e029812b0f2e) (w 0x220a095c1431531 0x149424542658d12 0x9ae5f6882913fe 0x100c1ea844110b1))) (q (q (w 0x131c2618503104a 0xa6e1b2805284df 0x238217dc33d1161 0x4043ed431f82be) (w 0xaac14e43638f26 0xefe4108c6a8727 0x2f421ecc1851a25 0x2eaa1ffc303030a)) (q (w 0x265a211c00f0016 0x140c2f044278b7e 0xa76157829c88b7 0x230a23bcb130f05) (w 0x60c13084958a32 0x12d65fa83288947 0x2b9a26fc33d0251 0x5cc1ae44ef8676))))) (q (q (q (q (w 0xd2c2d844f58022 0x1aaa0ebc14703ae 0x30449b44f78696 0x262c5b989b08a0b) (w 0x20045d68ac08a0f 0x206c36e45099012 0x151c2fa450d929a 0xce419d8b888a67)) (q (w 0x1546212860a8a9f 0x1f122a9c1cb09f5 0x1b9a2afc6c308ea 0x1e022b0c685080e) (w 0x1b6a2b8c6b108ea 0x1ae22b9c6a508ea 0xed401b458b88ea 0x2e521dac07700fa))) (q (q (w 0x86c1f6459183a2 0x8fe10e823e8437 0x23520b5c16b182d 0xc7c07a43ed8572) (w 0x16be0c28bda863f 0x144a1ffc9b307fd 0xc2c1dd44dd89ba 0x144e0c1865e8777)) (q (w 0x27c22d8c16f123d 0x26cc30f45bb860e 0xeee0c283ba8bb3 0x142640585090ff1) (w 0x202c3e28bad1229 0x128434245e78d86 0x83c5f146018d2a 0x184612f88fe8c17)))) (q (q (q (w 0x1ae230bc5470fc1 0x186637f8695027e 0x1f943f488b111b9 0xd3c5c4461b8fce) (w 0x18861a58bf28c3f 0x1a24005800f09e9 0x84419c825b09eb 0x143c200882a84b7)) (q (w 0x66444044018a22 0x144614881768a1f 0x1e12316c1a7075d 0xa02317c78108e6) (w 0x3c44994005800a 0x15ae2b588a68503 0x103434b846d0e01 0x95c48e8ae888db))) (q (q (w 0x1f2a0eec1dd003a 0x15aa319c7e908e6 0x1b7a2b5c8c31696 0x101c6674639826e) (w 0x190e1a78bf28c77 0x2fca297c1850a5d 0x19163928b8908e6 0x202c3e284730fc5)) (q (w 0x18be31787908c97 0x1f62327c24f06ed 0x62c5b246558942 0x2fd45f286fe8caf) (w 0x19760f28be28cb3 0x1be232fc2f71069 0x26aa335c031010e 0x524384466f87f6)))))) (q (q (q (q (q (w 0x18fe1a3863e8ce7 0x37a33ec2930ae9 0x1be206fc0a302b6 0x524365409d813a) (w 0x199a04ec09d02a6 0x52438246858292 0x1a1438f468d8f3e 0x10d41508bba8d0b)) (q (w 0x130c53083290806 0x3dc5a28c8d06d6 0x1c32023c4a1008e 0x5c42cf469d8292) (w 0x10844e6417182de 0x1a8e1298bca8d43 0x8aa36cc2f71229 0x1b8e12986e18332))) (q (q (w 0x2642379c2ff05a9 0x52457640a18142 0x7ee21281fa8e43 0x1972212c1ab12e9) (w 0x19761188233038e 0xf62397c23d0af5 0xfb416043d99336 0x84e10980608583)) (q (w 0x1f141f6c9030f95 0x7c452a47338f86 0x1cf608087988e6f 0x1c023a9c1010925) (w 0x5560aa86bb17f2 0x1d5e3f081490f41 0x1d7e37f81490f31 0x246a3c0c7570e0d)))) (q (q (q (w 0x964443480390d2 0x20ae3af87cc900f 0x258a41fc9ef18a1 0x3dc40148418a42) (w 0x200e593870881ef 0x211e18b89171649 0x2c9230bc6170fc5 0xc54327484f849e)) (q (w 0xd2c1a78ba70c9f 0x40437c485782ba 0x1b7c09d870090b3 0x12da42fc09d0f36) (w 0xcbc2d244b7870a 0x12560c1849490c3 0x1df43c281490ded 0x219e0058b8690c7))) (q (q (w 0x3a30bc6170fd1 0xb9c31a4869868a 0x21ae11a8c0e8c6b 0x21fe3fc81930ee9) (w 0x1f9a446cac906dd 0x52437a469d8d3a 0x93c344488f8eda 0x22960e38a5e9133)) (q (w 0x2132cba704c9 0xac416a48af845e 0x22d607584969167 0xb065f482c10de9) (w 0x22e618b831115d1 0x2ee406283390021 0xffc5d482d506ba 0x17b21ffc3070676))))) (q (q (q (q (w 0x592467c301131e 0x15f246ac07b00ba 0xf6e1fe84c507b6 0x14ba2bec2110451) (w 0x14ec26c48d7838e 0x31246dc3f909fe 0x190246ec007001a 0x190221bc437011e)) (q (w 0x2a42041c4430106 0x235403f44438aca 0x23862e589a091ab 0x23fe4e082151289) (w 0x2b7a48ac4730981 0x245e1bb8315061e 0x2b7a48fc3e70a81 0xbfc56f492b9616))) (q (q (w 0xde1dc80369263 0x1b1249bc9870fad 0x43e3894d8126 0x89c46d49518fca) (w 0x236e1588320844f 0x31204bc291012d 0xa440b9495595d6 0x255e16b82d5034a)) (q (w 0x13fa4afc30b05a9 0x14c3cd4965834e 0xb1c156846692d7 0x1484568858e855b) (w 0x25ce51c827a92e3 0x1c324bac421092d 0x312407a497d8296 0x26264268866930b)))) (q (q (q (w 0xac4497820b17c5 0xac45f1498d8bda 0xc6c1898be2931f 0x267613e878c9323) (w 0x26a635980b10ec9 0x13624dac27d058d 0x148444489991492 0x2e9c2b18c6c9373)) (q (w 0x173446c88ff1382 0x23864d088e11372 0xb6c11a868506dd 0x3c0058bf315da) (w 0x15945a485cd0022 0x163c2c385ef0bd2 0xdbc3428bf291ff 0x188c2758531043e))) (q (q (w 0x17b426582db045a 0x5cc44185cb15be 0x2f7c5768bfd0716 0x44007800b0d12) (w 0x155c2c1860b174e 0x14042a285650ac6 0x87e47f85210a3e 0xdbc355815717e5)) (q (w 0xbe408882db061a 0x140431184eb0326 0x220c56f84cb15da 0x52a0abcba70d12) (w 0x166c15d836f028a 0x16ac02d82f909d6 0x132c57685010bda 0x1a04344888315be))))))) (q (q (q (q (q (q (w 0x2f8c5d388e50016 0x15bc290800f0022 0xdbc0ac8bf28577 0x96400982bb05b6) (w 0x2ff4472868102ae 0x3c0058be315da 0x14842b78ba70022 0x87c2c6823511fe)) (q (w 0xdba0abc9670886 0x23840ab415985b6 0x1a4447c8c9e82af 0x2b3c1b586f915da) (w 0x17b416d82b10826 0x87e46c85cb125e 0x55a15dc4c5117d 0x504552421f843e))) (q (q (w 0x13a61c784e88887 0x3da2b1c07109d5 0x7a411940f7894e 0x129e253891a8c47) (w 0x8c20bac1e902e9 0x504499468595c2 0x62c26484fa917f 0x23fe0a0836a91c3)) (q (w 0x2b524d7c2b5135d 0x27ac39249b983d2 0x31741158a8d09e6 0xac03f49bf83e6) (w 0x271653a8b989383 0xc5435b81370df9 0x435b49c98db6 0x142e28587bc939b)))) (q (q (q (w 0x1bf436d813d0f79 0x273e19c831f863e 0x97c1bb833d1391 0xc7c19d89cf0e4a) (w 0x142c3cb431f826a 0x31cc614431f863e 0x1a4c37e81450f2e 0x4e437e450b863e)) (q (w 0xc7c349850b0db6 0x1adc09f86fc8273 0x4e618f86930272 0x4fe01680c310b9) (w 0x349218fcb110001 0x11a4263450b868a 0x1f24437818890bb 0xfec03c805f1472))) (q (q (w 0x1ef40ad8139098e 0x2dc19e8797005e 0x20d42f7886e9393 0x1d3c4e487970272) (w 0xcf412881c70396 0xfec41149c9816e 0x1ef40ad89c900fe 0x2dc19e8797005e)) (q (w 0x198411048238dfa 0x6140ad88230f8a 0x25ec0744221805e 0x1e5c017815b0272) (w 0x88423480b7067a 0x208c053882e9047 0xe2c01283bc9393 0x15402f80e702fa))))) (q (q (q (q (w 0x1fc03c81c70396 0x208c05380a31392 0xbc0ad822108d2 0x18da02fc0b70a16) (w 0xd1c3e542218562 0x31243e543bd8a8e 0x145a1dec547077a 0xc441e9451783ca)) (q (w 0x1c940ce868487a7 0xce411c46378a2e 0x208e000848a8473 0x14744cc84f9075a) (w 0x8d4356822a875b 0x13cc608836d003a 0xef419c82210f2e 0x2a2c26484d30f86))) (q (q (w 0x1ab609c80b7030a 0x17dc16e84af1215 0xdb4122836b0e66 0x7fc1a386db0f96) (w 0x1efc392850b077a 0x15bc2c981390e46 0x2a32122c7c30baa 0xdb411a853103aa)) (q (w 0x19745f643bd8a8e 0x67426483bd0f96 0x1f0c122851d14fe 0xef631b87970272) (w 0x10e4257c1f31791 0x2dc3b483bd09a6 0xfc21dec6ad0ade 0x17041d687250432)))) (q (q (q (w 0x1e5a1d6c4d315ae 0x9160c1833b048a 0x27821f8cc110f2d 0xcfc2f587cb0b56) (w 0x1c9428e83f1062e 0x1d3c1d687c3048a 0x2dc3b48139077a 0x312c64042458d5a)) (q (w 0x91405b81390f7a 0x2da1d6c7cb0f86 0x31941d683bd867e 0xefa1d6c6fd048a) (w 0xcfc3e587bd0002 0x1443e443bf8272 0x1e5c3b481390e9e 0x14605b8245077e))) (q (q (w 0x1c940ce85531519 0x1440f988851666 0x2dc1d684d303de 0x1e5c437888c80a3) (w 0x7cc5c28ac7067e 0x9162b780b70272 0x1e5c09c886f06dd 0x11a449687bc875b)) (q (w 0x72c34983ad0bde 0x8d461a824f038e 0x4e41b643ad8272 0x228c58e8aa2877f) (w 0xeb405b83f1852e 0x142c30385a48a17 0x9143e187cb0a8e 0x8aa122c1ef0306)))))) (q (q (q (q (q (w 0x220c1978afb084e 0x9141de8797187a 0x1442b78139075a 0x23da122c0b703de) (w 0x91439283ad83ca 0x323a122c0b703de 0x142e05b81390672 0x142c5a681bf1061)) (q (w 0x14412284d5046a 0x13540f9822f016e 0x91602880b7048a 0x20a2285c25f0471) (w 0x142c1bb45539472 0x1ac0778c2e8a17 0x4cc26283a508fa 0xcfc3e584ad12f2))) (q (q (w 0x57c35b82c10db6 0x30a428581610f7a 0x1eac39187bf016e 0x3be37e874f0272) (w 0x1ef4000835f0d6d 0x3bc3cb823d0ed2 0x4e441a40ef8e9e 0x57e07782db0e9e)) (q (w 0x2dc0af833f0f2d 0xd7e1878c7082bf 0xb6c3b482c10589 0x3bc05b833b06be) (w 0x1f1c38989388a17 0x142c0c987c100a2 0x8e4592835f0f92 0x2dc1b883730676)))) (q (q (q (w 0x3bc16d874f0ed2 0x1e5a028c15f0f96 0x3bc16d8051106a 0x2232028c1390e9e) (w 0x3cc37e40ef83e6 0xe0c21a87bb0926 0x1314261840307fa 0x1eac3df87bd13fa)) (q (w 0x1da417382e50272 0x1a4a0afc6db0f2e 0x1adc0af805f16fe 0x1e5c3b4813905ca) (w 0x1f2a0afc79718c6 0x1f0c05b833f1896 0x1421afc7bd02be 0x2f4c26b4245848a))) (q (q (w 0x7cc19f8239170a 0x57c1af82450a2e 0x14605b80510ade 0x57e3928c5d18e9) (w 0x2392122c13911c5 0xfd42c7435f83e6 0xef4640437389a2 0x16221c1c1390baa)) (q (w 0x14c42a28343099e 0x2dc11781d503ca 0x3172267c0510f8a 0x1f0426584cf0686) (w 0x1443e287c3016e 0x29fc5c88984899f 0xe0c3e489b3099e 0x1f1405b87c706be))))) (q (q (q (q (w 0x110c37e438380a2 0xc444618797046a 0x23240af4443830e 0x110c35b415f98ba) (w 0x14542f5815f0626 0xacc0af44438f92 0x29c415a85a082bf 0x1da405b844302be)) (q (w 0x1443e287c90706 0x110e1588d2c82bf 0x29fc0af8b350e4a 0x57e02887c50f92) (w 0x1443e28583045d 0x150c1fb84f8899f 0x14fc26780b703e6 0x1e5a267c0b703e6))) (q (q (w 0x4e411a825711c6 0x134602887c50ed2 0x1754633450b845e 0x175443785dc8b07) (w 0x230c28082390bbb 0x142c0f284d1092a 0x2dc0af8b8f099e 0x57e1c180510f8a)) (q (w 0x17540f981e50ad5 0x95c117449584ae 0x1443e280b7092a 0x230c28085dc892b) (w 0x1f1405b81f303ca 0x912267c22f00a2 0x12543cb84cf046a 0x9160af83830ed2)))) (q (q (q (w 0x158a24ac235077d 0x230c1df84cb0a02 0x8bc0f981e50f86 0x2dc3e38797092a) (w 0x1f041c180510f8a 0x2d4411c44cf82be 0x95c117825703e6 0x9143e484cf0a17)) (q (w 0xe0c02887c5016e 0x1f1428580b6848b 0x13143de44cf80a2 0x15142f9858d07f6) (w 0x7cc3e184cb0a62 0x4e405b822f03aa 0x1f2c3e080510f8a 0x1f2426787971396))) (q (q (w 0x1f2c0af82450b5a 0x57e3e381390706 0x281c11784d10f91 0x135c4df82b1056a) (w 0x13640f980510f8a 0x321a0afc0b702be 0xd1c3928c831286 0x2dc26b81390686)) (q (w 0x1443e284d90aae 0xe0e1b3858c848b 0x8d4267c3bf0f2d 0x142e17685de89a3) (w 0x158e3e48b8f0bed 0x8e44a185af0a8a 0x135c02887c5016e 0x1ef22d7c2450f96)))))))) (q (q (q (q (q (q (q (w 0x1f2c2a285fb0c62 0x281c2d08a708c0f 0x2dd433088c50b43 0x181c5b487c91682) (w 0x181e3cb84d70272 0x177c389805f184d 0x1da4173815f0e9e 0x9145c785af0f2e)) (q (w 0x1f2c3de868b0db6 0x181a02fc245171e 0x1f140af82450b5e 0x1f22303c76900a2) (w 0x16bc267405f80be 0x1ef442e89a0899f 0x163c33a83fb0566 0x17c28a84cf046a))) (q (q (w 0x135c1228607030e 0x17e02887c50272 0x104c122c15f1851 0x158a267c0510f8a) (w 0x158e3e582390a42 0x158a2d7cb8f0bb9 0x13442c745638a8a 0x134626780510f8a)) (q (w 0x1f142688c950489 0x4e41c1424580a2 0x16bc2b28c488707 0x2dc3cb886f0706) (w 0x1f2428c8501099e 0x1443e282450a2a 0x91428c82388707 0xe0c05b80510f8a)))) (q (q (q (w 0x1f1c06e87c28707 0xa6443588e481bb 0x1d84059813289a3 0x25dc37e806b017e) (w 0x16342ad8725053e 0x1f2429083bf046a 0x1c8c3df87970b5e 0x13443dd81390f56)) (q (w 0x64c122850101ba 0x133c1c187c10ed2 0x1f140af874f00be 0x21ac29f40b380a2) (w 0x134405985630b1a 0xe0c3e0819301ba 0x2dc26782450a02 0x1d3c02887c50ed2))) (q (q (w 0x318202fc05f02be 0x80c43740b3877a 0x1f1439280b305b6 0xd0c1de805f00a2) (w 0x2ce05b8347016e 0x1e5c63082e51399 0x25e206ec21d0ed2 0x4e40b087bd1042)) (q (w 0x73c36d8377184e 0x8e419e82610a42 0x1f1405987cb01ba 0x8e206ec0b700a2) (w 0x2dc06e801d169e 0x8bc26a886082bf 0xb6c4378235140e 0x4e4296836b06da))))) (q (q (q (q (w 0x7402887c500be 0x57c3cb80b701ba 0x1e5c09c8ca48327 0x64c3e181f302be) (w 0x57e05b80dd003a 0x14643e482390b05 0x1f1405b87c11116 0x14845af419380a2)) (q (w 0x7cc197872509aa 0x7462e822f03ca 0x1f14059805f01ba 0x57c15a80b700a2) (w 0x8e202fc19309c6 0x1f1424a879704c2 0x1f1206ec0b700a2 0x37402f8051180a))) (q (q (w 0x314c117415f984e 0x2cc02f88eb0327 0x1d3c06e80510f8a 0x2ba2028c0b702be) (w 0x190202fc3450682 0x26b40458435007e 0x4cc00b8a610e22 0x131426183a501e2)) (q (w 0x11ac23886488117 0x2de0cb876a8167 0x131206ec1c70099 0x251c230415f895a) (w 0x8e626585988407 0x6641a183470319 0x2ea4459818c848b 0x4ec56c42618332)))) (q (q (q (w 0xcec3d183310e12 0xcc613083450dce 0xb54139894f0a11 0x1c221c1c36b05b6) (w 0x14fc1c186e70276 0x1e8c198892709ae 0xcec10c820b068a 0x91612281a704c2)) (q (w 0x42e085810d0ced 0x632086c24505ad 0xac41158afb0422 0xa1c122865c84c3) (w 0xc240c6410d821a 0x43416c433185fe 0x23fc384410d848a 0x1b0c18182db0f46))) (q (q (w 0x9161588331031a 0xb3412281e504c1 0x9861698245821a 0x1c243d1813b0265) (w 0xce419d818c8277 0x69408586e70276 0xcdc07582610332 0x8ca085c10d0156)) (q (w 0x42e086810b059e 0x66417b87b10bcd 0x91424682d30d86 0x1e8c199832f1016) (w 0x24d209dc10b03e2 0x286c0d3874709aa 0x1d6a130c1f103e6 0x9840f2813b0672)))))) (q (q (q (q (q (w 0x42e085810d048a 0x2edc13080970ced 0xdb209dc245021a 0x2cbc36182350282) (w 0x1f52130c10d0186 0x16ac26585990842 0xb4c0d38b770ff2 0x9140868261153a)) (q (w 0x200409d88090216 0x2bac33b413b8f8a 0x25e08681f3012e 0x1c2404b813b0f45) (w 0x2ddc15a818c812f 0x2a7416981990277 0x914085833b021a 0xa1c5718150831b))) (q (q (w 0x634004802305a6 0x25e04b8245021a 0x43604b81f111f5 0x7c4086857d1751) (w 0x43612282d3012e 0x4ea04bc8a3012d 0x42c12280970422 0x1bfa04bc10d0332)) (q (w 0x42e20784651552 0x4363c882e70ef9 0x4ee3ea81010f19 0xdda018c0310f35) (w 0x87a0a8c30704b6 0xec420c418d936e 0x17dc22085b8848b 0xec403d425b8bf6)))) (q (q (q (w 0x150a019c38b0066 0x1ba2130c3cb03ea 0x2b440d433181e2 0xa640e588508667) (w 0xe0e0618a7c8533 0xb821dec53907f1 0xedc02242e187ca 0xa4c5ec8527070e)) (q (w 0x9343444045850e 0xa1c371822b077f 0x10d600080c487cb 0x1186288832f15d5) (w 0x125603c83490425 0x97c24a834902c9 0x9b42ff8ac2892b 0x7414d88f284db))) (q (q (w 0xe140e9849504da 0x9b61db85eb178a 0x2a24ac1330865 0x2f6413684cf868e) (w 0x7c1678293076e 0x144406182cb08c2 0x1494267401f850e 0x7c2f685ef0ba2)) (q (w 0xa1c28883870596 0x9b65da8376803f 0x1aec38081410061 0x55413684cf8cd6) (w 0x123c658426d826a 0x174424a859d02ae 0xe2424585ed0b56 0x14c1fd83f9079a))))) (q (q (q (q (w 0x2e3426184c70536 0x7c01280ab04e6 0x144416580c304da 0x30442af41578526) (w 0x11a414d8053043e 0x125644e87de80a7 0x166c24a80530359 0x55c23485ed0b56)) (q (w 0xb2c061826d04e6 0x25443eb40538a22 0x118414980530e16 0x144416580c304da) (w 0x1f1c4c9893680a7 0x162c31844d18fca 0xfe41fd84c5093e 0x166c1c48495079a))) (q (q (w 0x11a42f685ab0ba2 0x17c4012827302ae 0xb2c136805309a2 0x14e14985110186) (w 0x4cc034855108c5 0x30443cc415792f2 0x172c476833f0faa 0x13463ed82371786)) (q (w 0x131c26184a10ac1 0x86c1f981c9171a 0xcbc1a4854302ca 0x23b419f860308d2) (w 0x2c1c5e185cb0bda 0x1b220e4c4d7046e 0x1fa438787cb0126 0x118405584d10392)))) (q (q (q (w 0xb2c061826d003e 0x1444149805309ae 0x1484569800a803f 0x1f3423a81568393) (w 0x55e35c86ff0f76 0x1140c1832f1709 0x7c2f88bd90392 0x135c165828700a6)) (q (w 0x118400e82930a22 0x14e09986fc803f 0x14c0cb894d0e15 0x1c9c0ab87da80a7) (w 0x18720abc7d70f5a 0x2e3402980eb1766 0x2d540d640538526 0x1f945d087bc8437))) (q (q (w 0x11a42f685ab0436 0xa4c191815700a6 0x7413680150156 0x7b41a382cb0186) (w 0x147426484d9174e 0x118400f84ff09fa 0x9416782870526 0x11d4341401f8a22)) (q (w 0x1f3445089d480a7 0xa6c45887e50f7a 0xa4c19f833d022e 0x304400e4157803a) (w 0x8de1ee891e8437 0x10d2136c1f107c9 0x7c13680070522 0x2b043e9426d859e))))))) (q (q (q (q (q (q (w 0x185c39743dd8fae 0x1f8a1f2c79b0fc6 0xfb43e144618abe 0x10841ee43ed9116) (w 0x72c02243dd8b3a 0xa4c5ec88950452 0x9b416782cb050e 0x1c02114c01f03e2)) (q (w 0x1314380426d99aa 0x13461a4885e8597 0x10d2219c4330e15 0x1c197863f11f6) (w 0x10d2284c291003e 0x7c00385090452 0x2bc35d42298522 0xb2c1f682bb098a))) (q (q (w 0x1dc1fd83f30902 0x217c458816500f2 0x1474344886900ae 0x1c000859109c6) (w 0x8f611e8c4e80f3 0xa4636186c10d92 0x1f2c3e2823d0f85 0xb2e5b5870e8577)) (q (w 0x1f6c3e9823d0fa9 0xaec23a82cb0126 0x2b6a11ec3e50522 0x19ac11e41f783ee) (w 0x1e426b81f707ca 0xa4c143801d12d6 0x1e60ab85010002 0xb5c0b181c510d1)))) (q (q (q (w 0x8f20abc30702a2 0xb5c4d184f303ee 0x744b581550a02 0x8fc0ac800102ae) (w 0x5540ab801d12d6 0xa1c14980790002 0x15c1da40798452 0x217c11f836e80af)) (q (w 0x5944b5836700ae 0x1a24434801d10be 0x2f642dd82db0616 0xa1c149800100f2) (w 0xb240224057800e 0x7c447d88950466 0x212c433404580ae 0x15e14381f10d46))) (q (q (w 0x25ec16b85a10361 0xa1c149886910be 0x744b580070452 0xc2c2908bd880f3) (w 0x41ff807902af 0xa1c149804500ae 0xb5c5e7894e808b 0xa4c344830b02ae)) (q (w 0x186a02bc229050e 0x93c37040798536 0x720abc2870d12 0xcbc19e815700f2) (w 0x1e619f833b0526 0x1e20abc1f30a7d 0x15e19d833f00ae 0xce403cc1990221))))) (q (q (q (q (w 0xc1c19c811082cb 0xe14030803283ef 0xcf424588dd02c6 0x2f644b185eb0b82) (w 0x7dc0c281c5037e 0x59400082d502a2 0xc1c02b835d0676 0x228448d4151867e)) (q (w 0x1fa43e688b10c36 0xcf400e81170536 0xcec0a88165067e 0x2e6202bc05705a6) (w 0x2dc20a8c30306e2 0xc0c17e8bf30536 0x15e02b81510676 0x4420a8c4470de1))) (q (q (w 0x1d6a0b2cae906e2 0x1f620fbc351069a 0x187a11ec70d0d9e 0x1f2211fc34b1242) (w 0x4d40ae86c7047a 0x8f602b8791047e 0x1edc3f9808b0e19 0x1bac409849f0e7e)) (q (w 0x1c3211fc0570f22 0x8f4375823f027a 0x103211ec1f70fb2 0x4d4182837704aa) (w 0xd3c0b2423f8252 0x8fc09a89210696 0x11cc3924165803a 0x22a43a2849f0986)))) (q (q (q (w 0x1efc04586da847f 0x2f543d587230dfa 0xaee14586f28523 0x8fc11e834b0521) (w 0x740fb823d02ca 0xa441a588b08523 0x7dc11e8165047e 0x261c3c9423f803a)) (q (w 0x740fb8165047e 0x15c11f862f00ae 0x2e5a0b2c01d11f2 0x77412b858d01b2) (w 0x23e410e89971386 0x7dc07b861a83ef 0x1b7c5e682d50f9a 0xaac19282b50fd2))) (q (q (w 0xbf43c2834d0696 0x23e402b88a917e6 0x8fe40d87cc81ef 0xa4609a80ab0e02) (w 0x246414584d90c59 0xbf40d38bcd119e 0x15c14887848557 0x1f7c59b87e68523)) (q (w 0xc9415a887b132e 0x7741bb87e3046a 0xbf407b8545043a 0x3de47c88a917e6) (w 0xbf407b829116d9 0x3de47c88a917e6 0x1a52148c2fd16d9 0x1f54281857f080e)))))) (q (q (q (q (q (w 0x87411e81650fa2 0x95412b823501ee 0xb2628686fe847b 0x1e4c31789790da9) (w 0x15c0b281350592 0xd341a580f7043a 0x1ea164c2910156 0x1844cb81f70b02)) (q (w 0x122c0b188dd0712 0x270c28f80d9006e 0x23e41648221132e 0xd2c5de8291030a) (w 0xbf41ba82b5064a 0x3641558180806f 0x2f9c14881851066 0xdc0d3888704ae))) (q (q (w 0x178c5e340d985fa 0x22dc11341f78a56 0x7dc4e1851b0916 0x234c44984ff0a76) (w 0x31446e8955004a 0x95c5f3818500ae 0x3645e6828b055e 0x69c44382550522)) (q (w 0x8f201bc2fd006e 0xc9415a887b132e 0xbf401b81dd06ee 0x13d201bc8f9043a) (w 0x47206cc03711f2 0x23e410e81651152 0x36201bc03701ee 0x1ef201bc0371152)))) (q (q (q (w 0x1c0206cc81b015e 0x18440aa40f78536 0x190c36f4165826a 0x7407b813702ca) (w 0x59601b80010d76 0x59407b80d90f99 0x743c280010d76 0x7414d8057006e)) (q (w 0x121418e40f7806e 0x159c2e0873b140e 0x263a0b2c183030e 0xe8c2bc41dd8382) (w 0x4dc06c41f7873e 0x1c043e6834b0dbe 0x414d87850d76 0xde01b80f7003a))) (q (q (w 0xda06cc22905ad 0x94492403780ae 0x82c0ee4057804e 0xa4c16a82d9124e) (w 0x776417807e81ef 0x1e5c3d286a10f31 0x31d2113c7a10f3e 0x11cc412422984a6)) (q (w 0xa465a785ee847b 0x364169429b8636 0x67c18482d081b3 0xc2c06c42ab8186) (w 0x79c11942af833e 0xb264d9821e83cf 0x141209bc1370501 0x2ccc0ab428185fe))))) (q (q (q (q (w 0xb2e18b85d882af 0x6320b6c16d1449 0x50c049418d9366 0xbf61be84368127) (w 0x11a0fdc37d03f5 0x60c165404782a6 0xc0e1808ab08597 0x2302182c5150ce9)) (q (w 0x5965a0894502ca 0x2e9a183c51d09a9 0x1bd218ec3470686 0xdac37c435d91de) (w 0xc165ba830486e3 0x8442c685c111b1 0x60c0c385070432 0x27fc41143a396ea))) (q (q (w 0x13541f98540876b 0x8442c6820b076a 0x60c0c385070432 0x147c1d185ed16ea) (w 0x1f9424a84ea8747 0x20fc21943b58fbe 0x11a42f685ab035a 0x25ac13988b10982)) (q (w 0x3640c583b5006e 0xd1452d8001003a 0x135c0e4818316ea 0xe8c06c8a5b0362) (w 0x8440c3858d07f6 0x2dd40c1898b0432 0x8442c441b18a02 0x24fa0d8c1b10432)))) (q (q (q (w 0xd1c283882905c2 0x8440c181870362 0x6c647c821916ea 0x7262ce83dd0ff5) (w 0x11d40d6849f0d71 0x1aea170c4c7098a 0xdaa1d1c1290c72 0x6e438743dd85ca)) (q (w 0x6e635386ff0e02 0x1db435d83330f09 0x26521f2c7010f9a 0x8c400043ed837e) (w 0x79e0f388d287ff 0x4ca219c26d0989 0x1db435d8435815a 0xb141508108886f))) (q (q (w 0xc840884109858e 0x1a743d34111806e 0xd761ae870c8543 0x22a086c10d0ec5) (w 0xc7c567408b8942 0x174a18fc33b0cd6 0x86449f4447889e 0x12061288b1c8433)) (q (w 0x13d62c68537045d 0x286a219c4330e01 0x14160cc850f038e 0x141e2c681cb0b0d) (w 0x1352284c16711a1 0x94c1df450d98ea 0x143e1a5846c877f 0xbfc140883300b5))))))))) (q (q (q (q (q (q (q (q (w 0x1dc405d87048a37 0x3d401b80508a3b 0x4d43278ace81eb 0xa1612982848a73) (w 0x14fe2e1899f15ad 0x5da20ac5010829 0x8040b645439232 0x10619483270082)) (q (w 0x5b635382f70e19 0x55208ac3a50229 0x94457342018a72 0x14e647583298496) (w 0x1782268c33f09a1 0x12ac25d82431876 0x16dc2da890306d2 0x1bbc37d870713c2))) (q (q (w 0x154638486f90e06 0x2ca42a8883d0459 0xc6c0e081cf0e1a 0xc8c0c1821d05b6) (w 0xd7422d422d8e1e 0x28e438287090e1a 0x11a41f4819d0326 0x1fc03b8231169e)) (q (w 0x2c7c05180e91956 0x8b429c885f005e 0x134409a864f0e02 0x137c26740778652) (w 0x13ba051c70100ff 0x1da116c64f0672 0x217a03bc0a3030a 0x8b609a80a3045a)))) (q (q (q (w 0x8b21f4c02b14b1 0x1b5203bc0770962 0x2f943c180f317ea 0x13462df892e845b) (w 0x13be35c82e50f31 0x285229cc96f0ed5 0x1ae22a8c00910ca 0x1eec3cc87d90db2)) (q (w 0x286c0e784fc8ab7 0x1a843fc41a18342 0x1f1440487d51002 0x1c3423d86a68abf) (w 0x23e4131886688f7 0x15865f08ce084c7 0x9922b1c593102d 0x99641484d10562))) (q (q (w 0x1e220a7c14f0bd9 0x131a2b2c78b0996 0xea4041457d88e6 0xea617f8aec8107) (w 0x307a132c21904c9 0xe2a2a9c5bf0aa6 0x3822c1ca4f1136 0x24c35940e18056)) (q (w 0x8c4655804d0a36 0x1e6400e81a50466 0xdc4b586f90f36 0x16861088a588b23) (w 0x16be06c839305a5 0x1e5a2dbc037099d 0x164601b871f0b22 0x25aa2dcc101092d))))) (q (q (q (q (w 0xdc42c45bb806e 0xb4417f804c8ba3 0x1acc13980c30556 0x75401b89e3065a) (w 0x8cc118877d0d22 0x1be401b871f034a 0x17443cc42ab806e 0xdc3be82ab006e)) (q (w 0x16ee2dd801c8557 0x248c2dd42ab8556 0x1e5c2c882ab0e3e 0x164464545bb806e) (w 0x180c3d445d1806e 0x15144ea84990be6 0xf0c0028531011a 0x1654212879f03f2))) (q (q (w 0x1e5415c87a509b2 0xc8c00a87970e3a 0x16ac01b87990f42 0xac432e408d8546) (w 0x2342e9cbb70787 0x2360d2823303aa 0x89a2e9c1a50ba5 0x2342e984d9084a)) (q (w 0x8e43cf408d806e 0x1e843d284d9084a 0x1e94210808d006e 0xdc3cb87990ba6) (w 0x164415585bb0ba2 0x23601b87970e3e 0x734113c2870641 0xa416c82d70056)))) (q (q (q (w 0x192c26341cd806e 0xecc0a642398fc6 0x1efa0a6c007070a 0x136c3e787f11742) (w 0xdc56742ab89c2 0x1a64350869a870b 0x1bfc350870689b7 0x131c5c644e18e0a)) (q (w 0x1a7c26d86948b23 0x8c400e88bb0d26 0x9cc26c842506ce 0xb5c16c892505b6) (w 0xe140038009011a 0x1a0c049869686cf 0x136e34986950d0e 0x2244385827309c1))) (q (q (w 0xb6c613806714b6 0x426d801d1176 0x2341b381a50356 0xabc1c280070012) (w 0x2bcc1a28b9286cf 0x7c06c83010016 0xabc00383670046 0x24441588110803f)) (q (w 0x109426c8bb70342 0x44600080370736 0x22ec033c06702d9 0x74000816d89b6) (w 0xe140038009011a 0xefc04b4367803e 0x2e3414384db125a 0x2ac4108bb71122)))))) (q (q (q (q (q (w 0xb622e8c23502b2 0x17446578957044e 0x6941188007006e 0x89c0618560844f) (w 0xd9c0d2823303ca 0x1c004808d003e 0x73c5d4401f870a 0x1642113c2d705b2)) (q (w 0xfe41fd82270156 0x19c41c281ed0a76 0x248c0008821084a 0x7c0d5839b15ee) (w 0x15042c0841883db 0x89e1f983b3046e 0xdc28c82670b19 0xdbc03384da846f))) (q (q (w 0x400e8237113e 0x7b411383f90a6a 0xe140038009011a 0x7c1cd86711246) (w 0x227c1b74067884a 0x19c06c851505b6 0x2404681ab0ce2 0x7c4918385000e)) (q (w 0x7445d84da80cf 0x89e06c81ed85b6 0xc0408783450845 0x240038bb701ee) (w 0x268a11bc023055e 0x2ee41438b0715a6 0x8dc26b81ed1122 0x19c0b68001044e)))) (q (q (q (w 0x7c491801d0002 0x1c004808d070a 0x19e0e788da803f 0x46c090890100f9) (w 0x14d44938587021e 0x1c01b83f90a76 0x15e02b8bb70012 0x131c090c8350fc5)) (q (w 0x19c02b83fb0826 0x15d42db882109aa 0xa4c00082db1222 0x240468037176e) (w 0x15e00e801f000e 0x8e43f3865f0d75 0x104c2db8821098e 0x1c004808d07f6))) (q (q (w 0x482033c01d003e 0x4863f386bb05ee 0x1f640b6c0930e19 0x23461687c903db) (w 0x1b0a113c0070012 0x23409082271822 0x4862db80070012 0x1f643638baf0e19)) (q (w 0x72113c7c9101e 0x126c06a41218242 0x131c261838f07aa 0x16dc41086bb081e) (w 0x1af435f86b50d8a 0x7c03786b90d6e 0x20844a4406f8ade 0x24046806f0b6e))))) (q (q (q (q (w 0x5b43f340d5800e 0x1bc06a87c90fb2 0x402b80670242 0x20840d0859080af) (w 0xfec20985e30b6e 0x73405586cd0ce2 0x7c02b839b0356 0x1f145df87d480cf)) (q (w 0x1be404880b0d86 0x29cc0058ba904f1 0x2bdc608806f02d2 0x2ac03381110b6e) (w 0x6ac1cd86cd039a 0x24046801d00ae 0x14aa02bc01f000e 0xbdc3554067829a))) (q (q (w 0xb6c1698227050e 0x2342db882106de 0x8d458880070012 0x15c0d28cab0462) (w 0x1354004867d003e 0x32ac53580670ce2 0x15c0d2801f1062 0x2ea417f82d080cf)) (q (w 0x2c4403380c3009a 0x6941198cab0462 0x17b202bc01f00ae 0x39c072815b19a6) (w 0x121c242882280cf 0x255c00f802b00ce 0xc3406182d5000e 0xd1c4a7406780ae)))) (q (q (q (w 0x172c4cb406f8ace 0x297446a40d5929e 0x8403780d50826 0x3644c58bb9050e) (w 0xabc00f8037176e 0x23200fc06700ae 0x16dc003800906d6 0x7e00f82db00ce)) (q (w 0x1be38480930fc5 0x20d436187c50faa 0x19c406c851505b6 0x2342db801f0356) (w 0x19c02b80070012 0x16dc0ac401f803a 0x69411880d9046a 0x23402b8067003e))) (q (q (w 0x2a00fc0070012 0x694003801f1606 0x19e5f6835a80af 0x15c0e581c711ae) (w 0x1c00f8b03006e 0xc9202bc1a50462 0x402bc057034a 0x2fdc09986f681ab)) (q (w 0x1c2454b88be8223 0x1e0a090c9690eba 0x25740888bf71986 0x23435887850ae2) (w 0x35407a80070012 0x1ce40904111803e 0xdb436187b30fde 0x23400a81111822))))))) (q (q (q (q (q (q (w 0x35407a80070012 0x5600f8057003a 0x1c004897b0119 0x4460048b6080af) (w 0x224414581b10015 0x1c3c36786c88243 0x4841c9414d8fb6 0x224400f8009033e)) (q (w 0x2600485ae82b3 0x4840c1852100cd 0xdc0ac80091706 0x16dc02b4009803e) (w 0x2600a800901aa 0x2600480d50b6d 0x122200ac2ff07d5 0x3b401480a70732))) (q (q (w 0x1684005819f027e 0xe14015885f002a 0x30c0048037026a 0x1a4449687a2802b) (w 0x1c54f402b8f36 0x5600a85b680af 0x15d404f809b01ed 0x1cda033c293126a)) (q (w 0x2a2411840a7800e 0x82c0fe8675000e 0x8aa06ac257045e 0x3b60d281e5049a) (w 0x9c2090ca4306d9 0x73c1d7413f830a 0x30c088415989f6 0x5a62348acc8223)))) (q (q (q (w 0x5b62118ba71575 0x67e2908a170bdd 0x15d20d0c1eb0fbd 0xdd45cc41a58516) (w 0x6c6107884a8357 0x96a06ac51501a9 0xc9c12185950cf6 0x27842a38abf0a62)) (q (w 0x1654241857a839b 0x2afc2988327039a 0x17ec1ea89e10882 0xe9c4de41cd8a8e) (w 0x15ec17183d5039a 0x278422083691212 0x2a5a0e6c5470bf6 0x229a0f5c13300ca))) (q (q (w 0x5ea107cb15169e 0x24c3e3417b85be 0x1c2c3f280010d8a 0x264c3e342378fae) (w 0x57c08a836a8473 0x1e920afc4ad12f2 0x228c11b424386da 0x99e18985b284b7)) (q (w 0x8dc11a82570485 0x1ddc5f082628487 0x2ac05780bb0d8a 0x98e3e382370266) (w 0x245a138c5550de5 0x1e9456e86e9069e 0x52409e81470d8a 0x9e611b81350286))))) (q (q (q (q (w 0x1f5a143c22f046d 0x98c157c78f0202 0x268a168c7e504f2 0xd0402f819d16a2) (w 0x203c16881f30692 0x8c40c582c505ce 0x245c3d28287046e 0xd04157405f82b6)) (q (w 0x17c3bb8cab15be 0x1f9413c8263046e 0x1f9413c82630262 0xa1e184893080bf) (w 0x8dc02f82b11255 0x3cc3eb405f8d3e 0x98c02f82d18dd2 0x42202fc7e504f2))) (q (q (w 0xec03282310316 0x98c09882370f6a 0x16a032c7e504f2 0xa1c4558bbd04b6) (w 0x8dc19180650eee 0x9e413182af00be 0xdbc3d2405f8fca 0x1962f78a3f05b6)) (q (w 0x19440784730f8d 0x11a411a857f0a02 0x1963f28279098e 0x9e403282431011) (w 0x2ada032c7e500be 0x8dc3d28add04ae 0x8d4032836d0213 0x17e3f2827900be)))) (q (q (q (w 0x9e40848239098d 0x1f9413c836d0fca 0x1f5a032c23500be 0xf5c4664109893e) (w 0x17e42fd83a508fa 0x1ed426284c308fe 0x9e408487e50d8a 0x17c40881098fca)) (q (w 0xcc43c74239853e 0x8e41a183550487 0x8e63f2827904c6 0x8dc5e583dd0eed) (w 0x17c36287e504f2 0x19611c8adf00ca 0x1e9419f83530485 0x1f9413c826300ca))) (q (q (w 0x9d416f82c28473 0x8e4408878f0212 0x17e02f86c5015a 0x98c02f833d05a1) (w 0xdc3bb87e504f2 0x17c03287a480bf 0x17c47c823680bf 0x196154887080bf)) (q (w 0x1c2a084c1531689 0x145462c405f80be 0x8de0ae864e82a7 0x3411881a70195) (w 0xbdc1b54239965a 0x71c1928be28487 0x69c44a81e90462 0x32b4190425b979a)))))) (q (q (q (q (q (w 0xdc14480991362 0x33412d8c47034e 0x28a446e85ba8133 0x33462381a70132) (w 0x2c0c57640998baa 0x3414489b10616 0x1e9c623825b034e 0x2baa04cc0370132)) (q (w 0x26448c871f18be 0x96c139877d034e 0x225204cc037188e 0x235c12d8289009a) (w 0x150c01b874b188e 0x1acc088825b034e 0xdc3a58c470132 0x26601b874b110e))) (q (q (w 0x13457682151109 0x2be414588870396 0x26412d81a7006e 0x233a04cc0370e96) (w 0xe343cb846508d2 0x69c04c84d912ca 0x33605580370e96 0x1e6437c8acf1035)) (q (w 0x3341d7825b84b2 0x1340068a290156 0x1df41ec823111a6 0x1d2c04c84d9034e) (w 0x2bba066c32f006e 0x8c2131c037064a 0x1df4055815904b6 0x21c45e6899b04c6)))) (q (q (q (w 0x69c04c84d9019a 0x8c20acc0370e96 0x266c0d38301009a 0x26426c80cd179a) (w 0x22540ac80370e96 0xefa066c0370e96 0x5665e688870516 0x96e46983c31435)) (q (w 0x98e01b81c70751 0x2f34139873d0659 0x75437c80c504c6 0x3400382310412) (w 0x33412d81f10efa 0x2643a58895034e 0xfb45bc4209806e 0x8c444a80cd10e2))) (q (q (w 0x82401b874b034e 0x33404c825b000e 0x26601b874b034e 0x163a066c5ad13c1) (w 0x5141b642099696 0x27bc1b5425b848e 0x9d657b805e84c7 0x9e624d849d10f9)) (q (w 0x1aaa043c0870d75 0xd3c27b4287840e 0x2c43ba4289840e 0x50c37a42a98d86) (w 0xb462d4805e855f 0x17a16fc41b08c5 0x10e452f42f790a6 0xc965a785ea8643))))) (q (q (q (q (w 0x17a198c96d00a1 0x93c63a40f981f2 0x63c0ca85b086cf 0xdd60a7805e831f) (w 0xe16375813d0fcd 0xe142a78ca50f4d 0x23ec1088b890682 0x310a1c2c70d045e)) (q (w 0xda417882f513ca 0xbd61288aec85e3 0x1e621c9cb1119c1 0x1b5c37c885f1982) (w 0x2f221ccc79b0f2e 0xbd4567439b83d2 0xfc457642f59132 0xa3409a82f51476))) (q (q (w 0xe8c143868285eb 0xa1e14682f50062 0xbd6018834f0745 0xa1c28b8b11159d) (w 0xa1e0a381430292 0x4018833d0745 0x28c018c149050e 0x21c4d440a38002)) (q (w 0x21c35942878162 0x23e459284228753 0x4d4335868515c2 0x28ec28b88988767) (w 0xefc03b8ace877f 0xa3401880a30766 0x26c5414031826a 0x1e8c38f80df13c2)))) (q (q (q (w 0xbc24085131146 0x1ea4576831b04a2 0xc7c03b81490eae 0xc60188acf013a) (w 0xc601883410139 0x28ec19e825508d9 0xc603f81350062 0x426f8001099d)) (q (w 0x4ac14440318062 0x1fe0948155040e 0x27600084cf0002 0xca2051c07f0cd5) (w 0x37e5e688870516 0xca40c882730755 0x1bdc06f84d5133e 0x28c186809d0062))) (q (q (w 0xdc5bc822e8257 0xc344198bcb0322 0xa2610e809909aa 0xa24128824b15d9) (w 0x52404c84d5133e 0x28c04e821d0256 0x4ae01b8acf006e 0x8041a781d715cd)) (q (w 0x274567840d0a1e 0xc7e12a8a3a8513 0x92c12887210651 0x1ea462787a28757) (w 0x1c221d9c1490eae 0x1c3c37b86f5039a 0x1c0c37d86ef0e0e 0x17ac28083b30df2)))))))) (q (q (q (q (q (q (q (w 0xeac14f83130b86 0xc42ea823504b2 0x28c144831f0256 0x17ea0e6c135013a) (w 0xa7e38788030bfa 0x16942b385c315d1 0x754193827308a6 0x5945a884d5045e)) (q (w 0xc409586f7053e 0x2740518289063e 0x2bb214fc1cd026a 0xc9e2e185c10ace) (w 0x53c20d846908c5 0x1354193814f8b46 0x13720b2c16516a2 0x256c0de84e503ee))) (q (q (w 0x12f425d89090bca 0x53c2d5854b0a66 0x1d3455f8c5b0992 0x2ec0b287a30a8e) (w 0x1d9438e87a90efa 0x73414f81490eae 0x4ac01881390baa 0x2740518289063e)) (q (w 0x92c4334031826a 0x62c0f3409d84a2 0x28142e4893c8147 0x9f416e80408257) (w 0x221402f40418376 0x596269853e829f 0x17a0ddc28b00bd 0x170c02f41bd851a)))) (q (q (q (w 0x7de2e3805e839b 0x17a144c5a500bd 0x169c02f428b8b46 0xa7e269805e851b) (w 0x1362193c84500bd 0x16fc02f43ab8b26 0xefe2e2805e8767 0x10c21e1c42d00bd)) (q (w 0xa4c02f43d78b26 0xf662e0805e8527 0x17a14bc29700bd 0x21dc02f4295852a) (w 0xfc62c984d687d7 0x17a20cc5931225 0x68c02f4425934e 0x10b6229805e8347))) (q (q (w 0x17a218c6f100bd 0x27fc02f4453948e 0x11fe2c989a288fb 0x17a241cb5f00bd) (w 0x286c02f44ad92a6 0x9a6134805e89a7 0x17a26bcbed00bd 0x20a402f44d994ae)) (q (w 0x13764cf805e89b7 0x17a26fc57500bd 0x315c02f44398872 0x6460c8805e89cb) (w 0x17a0f7c1ef00bd 0x164c12e44f7927a 0x9ae135805e84bb 0x14ba213c42700bd))))) (q (q (q (q (w 0x18d402f44fb8b26 0x14be452805e8a27 0x17a071c0e300bd 0x222402f4535958a) (w 0x7860f0805e8a7f 0x17a2a1caf900bd 0x26bc02f43d387a6 0x5460a8805e8a97)) (q (w 0x17a253c4a700bd 0x164c1da40f781ee 0x153e2c9855e876b 0x154210cc21900bd) (w 0x134402f45518b26 0x1416282805e89a3 0x17a2a9c55300bd 0x160c02f41a5834a))) (q (q (w 0x7262c981c88aab 0x89a155c5930555 0x164c08842278b26 0x996132805e8223) (w 0x17a14ec5930539 0x164c2c8406780ce 0x5660ac805e8abf 0x17a190c32100bd)) (q (w 0xaec02f42838506 0x37e06f805e8577 0x17a018c03100bd 0x59402f412b8256) (w 0x26cc12b830480bf 0xc1632a87e682cb 0x3a2b3c36d0055 0x1f622bac2510496)))) (q (q (q (w 0x2d922bfc7cd08e6 0x61418145818a06 0x160e2018c848607 0x130a2c8c4990985) (w 0x1c022c9c78508ee 0x26da199c76d0666 0xfc4ba45778aee 0x9e430280ff0b2b)) (q (w 0x2e426384c3073e 0x1db22d0c197016a 0x168e36986f5027a 0x1c5a2d2c33908a1) (w 0x169e1a5834f0c9e 0x4d4000888f0eca 0x4d42d345a98b46 0x9cc14645a38b46))) (q (q (w 0x1abc157876c8b4f 0xb0440d42af8b52 0x23f22d7c2af0dea 0x2ad437b45b181e2) (w 0xc1437545b39812 0x2b3a182c4c50afa 0x29ac000450f8a1e 0x1cb40a380128b6f)) (q (w 0x16ee3278ae68027 0x1c022dfc47308b5 0xd345f941298252 0x2a404a82d08b83) (w 0x25622b82b719a6 0x1bd2054c5ab0b4d 0x166215bc76b0126 0x13a222bc41f0882)))))) (q (q (q (q (q (w 0x108453c44e9874e 0x1442d0810a8b4f 0x1dbc234876b0dea 0x1db415787670e2a) (w 0x1f402a81728b87 0x15612c8a6b1382 0x24e22e2cb4f10cd 0x65c3ed87d905da)) (q (w 0x47c3b645c78162 0x1e140588bdc823f 0x8a457245c98eda 0x128447e86d28b97) (w 0x2622e8c9d51626 0x14c34b409992d6 0x2684159816c80a7 0x5b6129824d14e2))) (q (q (w 0xace3b282af06d9 0xa1c4d488350551 0x27743cd42878586 0x174e27782e50842) (w 0x176617384730311 0x199c0f1800908f5 0x106c05588dd08c6 0x1c320f1c09b0dfa)) (q (w 0x258438086fd0476 0x294c217844903c6 0x78e04d841b0156 0x118a23dc82f07f1) (w 0x2400f80f51042 0x26c20d80ab018a 0x12b440d8ae48bbb 0x5e40bf81810e52)))) (q (q (q (w 0x11242ee80c302fa 0x26c055842f07ae 0x329c26744ad83c6 0x26c04684ad0292) (w 0x3a2046c1e3006e 0x1ce2ba807305fe 0x8e45f184d50349 0x1cc117886d1596)) (q (w 0x1ce46e80011956 0x1974071898903cd 0xd407482ff059a 0x1c03988b70d46) (w 0x10bc225838714a6 0x2374000809b07ae 0x46c5014035811a 0x3c0d284d50246))) (q (q (w 0x1a8c0ac852912b2 0xe1c01b88b702ce 0xb3c26a84de80e7 0x8c456588870237) (w 0x35c2f6807300ea 0x112452983f9006a 0x404d83d7085e 0x8ca01ac08d11ba)) (q (w 0xf2c02788950236 0x23446e8001006a 0x119a01ac09b07ae 0x2039c38d0836) (w 0xa8203ac0f51782 0x1cc03a408d92c2 0x2ac2178387073a 0xd404d8025018a))))) (q (q (q (q (w 0x106c233885a80e7 0xd40128073071a 0x204a01ac0ab0136 0x22dc1fc40738c66) (w 0x14ec465842c80eb 0xf3400082331642 0x8c00380c700ea 0xf5c01a80cb004a)) (q (w 0x1d604d842f0712 0x14ec5b38375121d 0x94011827507f2 0x46e40e87a681af) (w 0xdb43cd41238476 0x35c2c285e90246 0x8cc11a8257159e 0x2c8401180ab165e))) (q (q (w 0x31c028841b0002 0x112403a8a53070e 0x26c06583d7085e 0x13540f740d7806a) (w 0x161402684fd03c7 0x4597823304a6 0x8c00383cd07f2 0x31c03a80d7004a)) (q (w 0xe241eb80350196 0x16da03ac09b085e 0x95409140d78046 0x48e000809d0506) (w 0x48c43c83690f35 0x14ac27e81e31642 0x8d412a809d0506 0x35c0008b2f0902)))) (q (q (q (w 0x10bc1eb838700ea 0x31c011802514a6 0x106c05580cb00a2 0x21f2011c0350136) (w 0x1c9c3e7878303d6 0xd8c24f84ab0f5a 0x4cc263843b199e 0x4c3334025898a)) (q (w 0x3354299870e8027 0x132c13e859e806b 0x1d634086690e36 0xf2402489050715) (w 0x2ba2024c82f08f6 0x63c162409b869e 0xddc12785c0818f 0x93c31040cb86a2))) (q (q (w 0x10da06bc34f06ee 0x1b7c19d878501e2 0xc5c5f9834f05ea 0xdc1b283110632) (w 0xf4c2d887848247 0x15ec5f985010672 0x8d412782490dbe 0x185c091837701ae)) (q (w 0x1f8c38080370eda 0xc4418b8bf28247 0x48e09180cb06a2 0x8d459b88150fbd) (w 0x132448e87e70fc6 0x185c11981d50a62 0x2b4162818b069a 0x1c043b6830f0d76))))))) (q (q (q (q (w 0xb6c09180370fc2 0x78e47c8bf2831f 0x1b7a0c7cb0d031e 0xad424140d781ae) (w 0x100434b41eb8512 0x8d412a857b1212 0x7644f085b5045e 0x7ac264853103aa)) (q (w 0x21243ee87af0e56 0x1e1430b87e90fce 0x1f8c091818f0196 0x31fc06b41d98fc2) (w 0x1c043c281d904e6 0x92460e40d7831e 0x63c06b8377049e 0x63c06587e9019a))) (q (q (w 0x1f843f181230fce 0xddc58681e28197 0x32e0658257123a 0xb0c09980fd018d) (w 0x1ebc3ef88c90f0a 0x31e0ff876d0fba 0x2b406381531095 0xb6c45c83190d76)) (q (w 0x4d438080370eda 0x2b64d982570196 0x2b408981ab01a9 0x32c01b89b316a2) (w 0x95c2b540ad84ae 0x3c419840ad815a 0xcfc1a987850dbe 0x2b2063c0370eda)))) (q (q (q (w 0x4d438080c71686 0x1b7a056c2570196 0x2fcc3c2834b1912 0x32c38084a30356) (w 0x31e47c80ad04ae 0x31c1a68c7517e5 0x2b612b80ad11f2 0xcf43f488b11205)) (q (w 0x1f8405687e3067e 0x1db467d8050815b 0x1e1409a8701006e 0x30c2056c0cb015a) (w 0x240c1b5836d0882 0x20c06940c793c2 0x992041c3d501a2 0x131438684690932))) (q (q (w 0x209c219857d098e 0x16ea065c6fd0e02 0x3360ae834f0696 0x210a069c1170ded) (w 0x2ec23340d580ee 0x26a06bc6fb0f56 0x26e12b82370696 0x14645468b9b14dd)) (w 0xdf41bd85b881e3 0xdf41bc8a6281fb 0x227 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,1338782651207984607975840436797446),(4,16711606407),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413281),(10,12282028065),(14,1425454),(15,12550856839),(17,1728663),(18,5111627777339743643101474496700438),(21,8855301925679783215136),(24,9298280538107340922913),(25,65592048052411977927106700),(26,9297681492835977404446),(27,1581239),(32,2332739577933814432211241909231662),(34,9298280512273448853643),(35,2292159902540304564310505339240477),(36,7822311287950268309643),(37,122407096840672632358789126),(38,98967926169768),(40,1491030),(41,684626314170916880),(42,596749969535254341279116574865),(43,1053944579668435079),(44,6862891410292029530143),(45,828762946549137542),(47,1121525515335147634),(49,7084234324780115484736),(50,8523229028602338467990),(51,124257364795506),(54,19948973277228446670471174),(55,1080925489327693849),(56,401447),(57,138555109113945),(58,4746653355892999837050313785360439),(59,842269347316768798),(60,6789226076824715755687),(63,1121502420288675873),(65,9135422337762727841154466430157850411435349327878),(67,83567246057496),(69,2028481148238286038349670804348957),(70,73752444854723966221090849),(73,436899197472727065),(74,1103506163989913714),(75,1080966727188471920),(76,127006479409216),(77,1085473624813707417),(78,98967926202513),(80,116010826260627),(81,1053944579131547687),(83,1035930730847658123),(84,115456573587507),(86,128655813894240),(89,123314123386405015691821122),(91,6715132805171774930966),(95,14942159963120948469778),(99,2535598340524442599377112110743584),(100,869294794446397585),(101,1080943083056791582),(102,869290945887281182),(105,12952485918),(106,842269341948059678),(107,45084674908215),(108,1121499123901980838),(109,1139547609419407541),(110,101716906614955),(111,69822255308818908762226718),(112,65288156192370657376477319),(113,98967590600818),(118,8892172917275381571719),(119,8670811983985437507616),(120,8892389116445841547433),(122,1523798),(123,842273745968218226),(124,9003029023752843591794),(126,50032275841055),(131,3579078225698190778397),(132,436899197003243549),(133,819718360006320198),(134,9150449853955188408377),(136,6863013050369298194547),(137,66526963753027),(138,136128234695661932878630309250599389208602),(139,12953542686),(140,1058458625931321514),(141,9150449853951027978262),(142,98967590600794),(143,9297978718315480530976),(144,4612194978517769265184),(148,85772107784222),(149,76171477279255118063509618),(150,481935193410887691),(151,139103456207016),(155,391845605254864921),(156,704545),(157,1080966172666748955),(159,1080969475833340048),(165,1139547611097038878),(166,9297843628468534206496),(167,1062978720179241074),(168,134155587002482),(170,10201727009),(171,1058470169796796589),(172,8892371076209278574706),(175,20771215915279992976849219411649994778),(178,9187564043224099520687),(180,977328953398583327),(181,1819518574713471015),(182,9187564043225642967215),(184,7718191139),(185,91819019944070),(186,129204361732241),(187,98416089710726),(188,124804368777350),(189,1000285776991254174422194733081),(190,92918531571846),(191,95117554827398),(192,99515601338502),(196,36574175444400737622622240),(198,1139547611097555148),(200,8338757084265414074482),(201,76171219020335034714685615),(203,517963990832963606),(207,1121528812863619241),(208,1035911484024758359),(209,8670915580528077717550),(210,1017914133247574130),(212,127008761045127),(213,869297544165130401),(214,1134990677303369817),(215,1035927981531660455),(216,132507057381549),(217,1035927981128999046),(218,1035927981531652230),(219,8523413681683813367961),(220,1135043455740018718),(221,100617462112370),(222,102816485367922),(228,8634112118189758013490),(230,136905640812658),(235,58337017233051122510602271),(237,4243192539750297198647),(238,954859888764395656),(239,508960090381090833),(240,1121515067424546930),(243,1053944579131547814),(246,1116958684795822105),(247,15168086130),(251,139104664068210),(252,517972787932512298),(253,2332724718724998253256490438705158),(254,1053944578930204810),(256,96218610008097),(257,16617195864489124568339110882378334214),(258,1116992773347090489),(259,1121502421430018193),(260,1085481871218172073),(263,626472622171612148355904700591),(265,918831641232777354),(267,869295894494945425),(268,1139547609687761010),(269,95665095450656),(271,1139547611097399488),(272,16712007861),(273,37782510941182860168790047),(274,8855085727059414351902),(275,1116976278525599832),(276,132506654728361),(278,102265050619931),(286,4464634545523806445655),(287,432378001968324630),(288,1135035756072149085),(289,66524815818777),(290,1080983221607956624),(301,62126769299473),(302,837770698042949747),(304,129207784300683),(305,9187451394952520015904),(306,1139547609688113266),(307,1121523864255766681),(308,1098993770350174322),(309,76473745587088684855001202),(310,16912195614),(311,20605488388512722794080815482061471776),(312,6752323577079525482646),(316,117269494288334069109948482),(317,1121528812863299737),(320,100617461899411),(321,1121515066619011186),(322,1121528812326477993),(323,4868253728863219482280894323376175),(324,134155586650226),(325,134155586912370),(326,134154512908402),(327,27203930336646697224339496),(328,1121515066820518057),(329,102816619585650),(330,100617327632498),(331,102816350888050),(332,1139543212648169641),(333,1121515066216489113),(334,1103484175300837491),(335,129208120270962),(336,136352327729185),(338,1058448728716075162),(340,8855256894083166822423),(341,942181),(342,69823804402924402805981206),(343,12214255649),(345,105565330522160),(347,819708464334290969),(349,824258247879999602),(352,12215058455),(356,139104932995288),(357,136905372475561),(360,124258908258418),(367,116004383023126),(368,9297843613625127403552),(376,2535600816101219646433050805796898),(379,1139547609016713330),(380,75264229273503114548084790),(381,138551418642525),(382,2028471242300489109506482273075206),(385,9335174029561080242357),(386,9150287675433960472608),(387,1121524965713928361),(398,139103456157864),(399,9187347839653445312657),(400,626472924366169032225384177778),(402,1121530459983306921),(403,842271545871089778),(404,810745251450986526),(409,6715047238426243104793),(410,1080916691489513504),(430,1116998272918429726),(431,9335137998015013806255),(433,1135009369000501275),(435,127006546452649),(440,105556874625054),(441,1117025212095135911),(449,824242854582894678),(450,1116995523670524024),(457,56524034363537195648860305),(458,1468229558448218118),(459,517972787932479526),(460,12886179904),(461,9298240006267967234221),(465,85772107784223),(468,105563317084184),(469,15705333875),(470,12550791341),(471,9150666051479267508390),(473,139104933027954),(474,8634112117639264075814),(477,9335174016363987919017),(478,1067482318263337131),(479,139104664330354),(481,117112149532786),(482,1486246156249423882),(488,58830449516621),(492,136905641074802),(493,508960089374588960),(494,35737819152409),(495,121510599155912),(498,837769596450373664),(500,53199119357155449502834823),(501,9187451427393482580082),(502,100617193595030),(503,4464580493531110973495),(504,15436898419),(511,11812520089),(514,74960116133564713265717280),(516,1121515068766724249),(518,85771571437601),(519,517963990832963654),(520,65288783476248604570755222),(522,128104312660038),(523,436899193714614294),(524,9298280537014675341427),(526,864754356279836694),(529,98967590600871),(530,1121511768218574962),(531,76473745650164369412382834),(532,1121498024323154006),(533,12470512453668838203410),(534,124259109585010),(536,134155586928754),(538,247715573772009497),(540,9335174026812368273522),(543,436881601528569878),(545,136905372786869),(547,1135043461982658740),(552,842272097908883612),(553,1121515066753458290),(554,1053905541636317214),(555,517967839459205205),(557,544997684231733304),(560,131951596798041),(566,10470162465),(571,102265051127866),(574,124259378307186),(575,623997044287575753677314777203),(576,96218610016391),(577,9298276030114096889970),(582,828762948696744074),(586,1053968764360220768),(595,6567603902872291614746),(599,9298240006267967332527),(600,102815612772382),(601,75264524574530681231843358),(602,85768014356530),(603,14832705692),(614,194620672491619),(615,12886147105),(616,1139547609419292786),(617,842274297670320242),(618,15705358563),(619,1139547610493157490),(620,1121511768487010418),(621,1139547609419415666),(622,1121520564311597170),(623,124256760512626),(624,8634112117638122848286),(626,9187537021625127215218),(628,463924643528056905),(631,864774697379110967),(634,8892389114248965783727),(635,1099007517198532722),(637,6863017558368448749683),(642,8670811988390866919538),(643,132506990543017),(644,3894678260242995697281561525354632),(645,544999332492271641),(646,1053967119187042473),(647,12147884065),(648,842273747645841542),(649,36574212369422328770519078),(651,106115422871725),(653,824258249356419210),(654,1035927976699158551),(657,1062978716756705448),(663,76473745650164368942637170),(665,563013732679901276),(666,1139547610090733682),(668,837769589873172507),(671,1139547610493419634),(673,1058473471284396146),(677,14094344306),(678,563012082808397901),(679,8855491124144945102898),(680,6899902032168512184435),(681,9335174019113974956146),(682,1058472920589369458),(685,1116998270905647194),(687,517962341028200470),(688,6899906538517992513686),(689,9298280541962477576307),(690,8634112156672665083962),(691,8855301925679783084064),(692,9335151511563212128460),(696,837753100084912186),(697,702645111263797276),(698,810745251450986635),(699,76473745654670720235151568),(702,544988887064903712),(703,136345482371159),(704,4464630041924447559718),(705,18777373921608059924054163248659177506),(709,684600475714789463),(712,121502545149984),(713,837755298503933984),(714,517963990765355019),(720,156546506101198067882503672122308911431711),(721,7121262963801603883041),(722,869297543963803804),(723,98531697509146426612572232),(724,100065826226209),(727,819738701172531254),(729,6862706757209615163430),(731,132502292471953),(734,13724936103172250435636),(735,4464621029226963460152),(737,119309226369078),(738,128105185665196),(739,76171476738744539442241561),(740,56221765744889826445295641),(741,72846303865311960071766074),(744,460568706494856046176872620058),(745,58034047669662397818658841),(748,36574175444400187866800160),(768,702640713217318928),(770,14351864145614343323654),(772,14499438098204019736582),(773,130304208887976),(774,14315123789751604543522),(775,2312442300355490579888528234397714),(777,15089733908562725388294),(778,15089887040847405711394),(780,83572548124705),(782,1134992874514612256),(784,869289297358069856),(785,129204361732262),(786,11744452651),(787,3187043),(788,3187015),(789,102816082608267),(791,136351924822074),(797,9297807593624872656977),(798,1121496924475826326),(801,869293695404580960),(802,1116991675178483801),(803,14942313105852063088706),(804,15052993570294320398402),(807,869290946692645017),(808,252561531298705554139634548742),(809,3187019),(811,752164366870970471),(812,10469466139),(813,3187027),(817,1139513522142904476),(818,2515266406971510306941989988876316),(823,13556654151),(825,1080925489730166817),(826,76171514199765411257778348),(831,1116972981198831736),(834,106114953109670),(838,1035933474257379361),(848,4243233078744281964594),(849,132503433502889),(853,810742502202212376),(871,3357699267020460384281),(872,2535600817311215543840439949131810),(889,824258249557745814),(907,819754099772031030),(914,98967590600790),(916,80273610948698),(918,80273610948704),(928,1040432681274515591),(932,1116998272918700064),(937,414381199000559647),(938,96768767778842),(939,1053947873034772511),(940,842259452384034902),(943,105559626563617),(960,128655746220065),(984,139100771647642),(988,55011880609012222674599967),(1014,1085462628690796689),(1023,9298280537558256320614),(1027,1085494516071653521),(1036,1117019159009239136),(1037,409860003831472150),(1039,837722313356206107),(1040,16644243545),(1041,119311240331438),(1042,544999334170386520),(1043,1080943081916342302),(1045,12885639201),(1046,436899197540114461),(1047,14228791441),(1048,129205167055014),(1049,828762948495417479),(1050,508942495779250208),(1051,1080949679992873053),(1052,3357699267022003896351),(1053,29319808824925078294028319),(1056,1121528812863414441),(1059,1121515067424448672),(1062,132506923163821),(1063,1121502421832769696),(1066,1139543212648317130),(1067,1022423230030520473),(1071,12886179873),(1073,105565598990369),(1075,98967791960232),(1078,96768768712843),(1081,136345415245854),(1082,136351656386614),(1084,1116998272918749241),(1086,14315123807345938333762),(1087,8855473083357954695207),(1088,1058448728581857446),(1091,127005875372207),(1094,788223397640732704),(1098,127005875364010),(1099,1035891143059628115),(1104,85768349671451),(1105,102816149790859),(1109,842274297670213779),(1110,132505715417264),(1111,11812552857),(1112,16912711773),(1114,85218258731082),(1118,11745411121),(1119,391848903789723673),(1123,1035927975893524519),(1127,1121515066753458342),(1129,1053944579131490442),(1132,16174973137),(1135,6272586602632224104499),(1136,127558851780647),(1138,1139543212648317098),(1139,563003285842821152),(1140,1080916691489529873),(1141,129205167063215),(1144,79171280035871),(1145,9664462895),(1146,139104060407989),(1148,1433773),(1149,11745444009),(1150,63225878470682),(1151,35737886253081),(1153,68727060914268),(1154,7674750846159474008204),(1155,132506655146185),(1158,9335174029561080512725),(1159,9150670557827942711496),(1162,544988887400505424),(1166,106115020226720),(1172,139104060383445),(1174,508960090112655377),(1175,136905573990569),(1177,391830761847865369),(1181,563003285842837578),(1184,1121523865060974745),(1189,8892375597952793968813),(1196,132506721837229),(1197,396364600662482975),(1198,436899747295928345),(1199,1121496924475957398),(1200,1121530462130856089),(1201,1121523865061089449),(1203,139104932790453),(1204,35737684934681),(1205,105565397712943),(1206,391843406298734618),(1208,1121530463808782505),(1209,1121528812057993369),(1210,517963990765748250),(1212,563003285641101341),(1214,1139543208419590174),(1215,1035942277062131846),(1216,102816485294234),(1217,1040432130579177622),(1219,563003285842886688),(1220,1085496714893582504),(1222,136905573990571),(1224,1121498023584948377),(1227,9187577558973266985127),(1228,1121523315976634537),(1230,8855274888140710928435),(1234,16442695772),(1237,13960298567),(1242,517946396431925270),(1243,1139543212648243404),(1244,129207784300717),(1245,129758144192651),(1250,7121285482350973812889),(1251,3210026233591257890847),(1253,11878801440),(1258,517964540790104090),(1263,134697892724818),(1267,85214298890262),(1268,76473745650166570851860680),(1270,136903694680181),(1274,127008761045161),(1275,508960090045882400),(1276,436899197137166362),(1277,129204428857517),(1280,132506990280849),(1287,1121523315305160857),(1289,9298023757610289201184),(1294,16644776141),(1295,136901546647657),(1302,136905572950073),(1305,132506923581645),(1306,76171219020306446674157740),(1307,132502896590993),(1308,136903761952921),(1312,1135043453593067613),(1314,842273746773524627),(1321,14564352146),(1322,1035927981598785670),(1328,436899196801646618),(1332,3911052058432072990726),(1341,4317056072838673784854),(1344,563003285641371677),(1357,9150670557827942441133),(1358,98416425255046),(1360,1040432681274695830),(1361,96217066455174),(1364,100061598179351),(1366,127008157278374),(1367,4280162589091381600311),(1370,517946396499173414),(1382,396364601467789343),(1383,12886081569),(1394,837768498281513018),(1395,98967590600734),(1396,810744701695393960),(1400,52893714634373617651286047),(1401,102816283992218),(1405,101716571013289),(1408,139104597278893),(1409,837765749569536138),(1410,9335169526511208620205),(1412,1139539913509036205),(1415,1134992874514653275),(1416,102816082665617),(1419,9297978721614351261750),(1420,138548934877277),(1422,96768768680071),(1424,1058448728514551943),(1425,1058448729185837225),(1432,129208119345182),(1434,1085496717980590253),(1439,1139543212648267957),(1445,128104917229737),(1447,15637799081),(1448,9298280541963685331113),(1449,127555698098265),(1450,68727262158939),(1451,1121531011081502901),(1454,14564303000),(1458,517972787999858726),(1469,75264635363083714307678358),(1477,63228361768982),(1480,132503701938349),(1481,85772310077578),(1484,869297544232296616),(1491,124806650757288),(1507,114362766925959),(1509,100617126535337),(1510,1040432681274720431),(1513,8671010152272834715817),(1514,544988887400505376),(1515,127001244287006),(1518,517946396499173398),(1520,824254950418882710),(1521,98967590625448),(1523,828762948898177171),(1524,100065758928919),(1529,98967590600800),(1534,1035926881885814886),(1535,102264245534767),(1540,391843957598109727),(1541,128107668996248),(1542,129205167055017),(1544,62126769430560),(1546,1049465722005479594),(1549,6751801097391215730714),(1550,869297543963803744),(1551,1121530462466408600),(1563,6863017558368784269427),(1564,123315045737123898500644930),(1567,5608373201693344792600),(1570,468430992672481327),(1576,53330676482079),(1578,8633913992244163068039),(1591,4612194978517701885969),(1594,127005405601961),(1598,522480784801194034),(1606,436899197137412125),(1613,74959156637157203684622366),(1621,100617059377297),(1627,1139547609419391129),(1646,1116992767508348958),(1648,6899906536868456636566),(1649,29319845736439718850330655),(1653,8121000024),(1660,6751918194281874194463),(1684,842267699795263645),(1689,3579060199205053390874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35a07ec0fd0f59 0x10c206bc37d06f2 0x22d407b412388fa 0xdec1bc84670156) (w 0x1eb406b876706fa 0x119c3d540f78f56 0x98458180e282a7 0x69c14f84e509ba)) (q (w 0x3dc07e877e831f 0xdfc2cf40f78df6 0x54a07bc0f706fa 0x3f6055837d06f2) (w 0x1ad4089863d0f6d 0xc07b80af04e6 0x1bec3d780fd0f56 0xdba001c0d70ece))) (q (q (w 0xa540b940d7917a 0x16ac51640f7885a 0x3f62ce82c3032e 0x44e35d84350e01) (w 0x516123814506dd 0x6ca0a9c0970f19 0x219a0b9c831181a 0x7cc60688f91302)) (q (w 0x130c11f878483b3 0x7ae410895c83c7 0x60c106822f035d 0x2ba2030c0610426) (w 0x139402f822f03d2 0x8361e1838a835f 0x152c2f6851f14a6 0x84e0e682b10442)))) (q (q (q (w 0x135c0e58bcb0435 0xc2c3cc875f06b6 0x86e0c18185006e 0x101c26384710049) (w 0xd4c10b8695028e 0xb6c1924025862e 0xdac0a3c3b3003a 0x1e643af835b1822)) (q (w 0x2aa421f86dd004a 0x60c0c283230436 0x135a012c7bb0dfe 0x51c628421b969e) (w 0x1e0c19f87991822 0x9637f87cd004a 0x31441b682dd0b05 0x85c3cc8cab0ed6))) (q (q (w 0x130c36e863b0952 0xa442348979098e 0x943ed87cf0e4e 0x118a0a3c0030dfe) (w 0x1ac261822185fa 0x24cc20183fd00d2 0x1ae41708475015e 0x1c9c0a3801d0002)) (q (w 0x1bfc01287bb0f9e 0x35c00e40258f9a 0xc5c0e08799106a 0xb12012c02505b6) (w 0x1dac46384ef0162 0x272c33a40698d72 0x60c034830b09ae 0xb2c3cc85210f76))))) (q (q (q (q (w 0x43a880250faa 0x2ab41ec882280d3 0x163c0cf8971037e 0x162c263406b8a42) (w 0xfec3e68001028f 0x1f543dd806900d6 0x11d42634069804a 0x1f344b9814680d7)) (q (w 0xa142c483fb07ce 0x1f54290806904a6 0x1d7a012c7bb004a 0x1a63e681350c9e) (w 0x1e6435c81410dfd 0x4d442780690283 0x97c30c4069804a 0x40a0831706ee))) (q (q (w 0x96012813500d2 0xddc034c25f02a9 0x5062678135062e 0xfac2f781cb07fd) (w 0x51e0a0831b0306 0x804128802f03b9 0x12140cfc001026a 0x1a5a0a0c141028e)) (q (w 0xc6c10d414791d2 0x130c31d880c83bb 0x159a100c4c7130e 0x17bc23482350282) (w 0x94c12782510396 0xac0a385668437 0x17bc23481478402 0x2d440128b4f046f)))) (q (q (q (w 0x1ea11cc21b0282 0x20bc4bf8a3907c6 0x17bc03dc487090a 0xc6c0178481169e) (w 0xa42017c00118ea 0x8e4056820108d2 0x77410d8b51005e 0x418d8141004a)) (q (w 0x61442b8360805f 0x96c3f141dd8306 0x86e3cd87010d2e 0xf9c29e81dd028d) (w 0x1ec33a83c712fe 0x66c23484871472 0x30342f784d70386 0x940c18b4f0462))) (q (q (w 0xbc272831b0282 0x14bc11b407b8002 0x94c12782510396 0x401784e500f6) (w 0xbe18d8141004a 0x32c19e881b17fd 0xfdc014407b82c6 0xcbc14b81770a82)) (q (w 0x85c06483611376 0xddc01b8183030a 0xa4160807a8053 0x17ac4cb828d03a2) (w 0x5040128445089e 0x155401b831706ee 0xb2c5ae81830ada 0x1840194029805e)))))) (q (q (q (q (q (w 0x1c160807b042e 0xedc1dc81d3036a 0x2d742aa80290916 0xb2c01b8141004a) (w 0xc5c1bb821d005e 0x22845aa86ec8053 0xd8408b813301e6 0x1ec0c18185042e)) (q (w 0xb2c18b8141004a 0x24bc2d582c1005e 0xdc18b83770052 0x8044784029805e) (w 0x72c12f8b530196 0xc5c0a080250052 0x12d2014c02f0596 0x122c22282f704e6))) (q (q (w 0xd4c23485250b26 0xa426884d7067e 0xbc18b8141004a 0x180c29b822a8053) (w 0x109c1908c1f003a 0xdc1d9826b0872 0x1e12019c2cb062e 0x7145a9881b0402)) (q (w 0x85c06582c10d0a 0x940c1818506c2 0x7416583170282 0xdc014802f0066) (w 0xa6014801d181a 0x3cc45085730985 0xb0408b80338266 0xbc01b8141004a)))) (q (q (q (w 0x802030c33d1162 0x2b41278b4b16a6 0x14a03dc2cb062e 0x8041708461080e) (w 0x14403d801d11e6 0xd82029c2cb006e 0x6140308053042e 0xbc0a080250306)) (q (w 0x15a2029c029062e 0x13441d98b5d183e 0xc5c165802900a6 0xc1c26b4029805e) (w 0xfd44b8405384d6 0x2ab4245844d13d2 0xecc2688b5d09fa 0xbc02981c1039e))) (q (q (w 0x18623e853480a7 0x1344030805309a9 0xdac143876480a7 0x2bec02881a300f7) (w 0xa40a082db0616 0xe1c0178b5d136e 0x18402989290a6e 0x134422282f704e6)) (q (w 0x1e7c62287648193 0x1b0c17282f88197 0x14403d80cb1822 0x1ee2808183030a) (w 0x3d4608806f0d85 0x68c03d826912d6 0x32426b84270456 0x24a417b853704e6))))) (q (q (q (q (w 0x5040128387088a 0x14bc03084c90052 0x2d7402989b70aaa 0x1be26883b3005e) (w 0x21fc3ba82a90589 0x1be203dc051106a 0x1ec3cd86b30126 0xdac015407b80a2)) (q (w 0xd6409381250102 0x2bec59185370c06 0xb6c185807b003a 0xec41db83b909ae) (w 0x1554297806f0916 0x2d740308053136e 0x61426883b308d2 0xbc0a080250306))) (q (q (w 0x11a408f402b8052 0x504234898680a7 0x23fc380406f804a 0x1e6c35d807b85ca) (w 0xac014805300de 0x14e0128141005e 0x1b24037c0930e1d 0x9402880530fd2)) (q (w 0x92029c02b005e 0xbc36487e900de 0xcd2040c02b0f96 0x122c45680c9930e) (w 0x17ac00e83d912d6 0xfb416b81c50332 0xa40a08295018a 0x94040830b08d2)))) (q (q (q (w 0x3160298009005e 0x19d4064c0c912d5 0x7140df8199003a 0x940c180c505a6) (w 0x11a401580290282 0x14e02980810616 0x1182040c0c90039 0x744b580811822)) (q (w 0x2040a687928103 0x72c26980f51796 0xc2c42085ef07d6 0xbc0a080250306) (w 0x206029802b0052 0x1dec172836b0f51 0x1e6a062c6c90f52 0x2d5435d876d07ba))) (q (q (w 0x20449785ab018a 0xbc014802b00a6 0x1ea2014c0250282 0x20343f480730312) (w 0x284c4c3811f05ce 0x8c2015c05108e6 0xaa017c7a71396 0x8d41b4402b8052)) (q (w 0x14e3cd887918ea 0x7bc0ab8c0d01c5 0x3ec00d865080e7 0x4cc23384710076) (w 0x3160018421032e 0x13541db83df0231 0x135c26d820b0aa6 0x3261d9821902a2))))))) (q (q (q (q (q (q (w 0x32e09581f709ed 0x16ac2a484ab0be9 0xb8c16e85ed051e 0x1f6c018836b05b6) (w 0x53a08bc7d303fe 0x4660d781e9042a 0xecc0a8820b1829 0x46408b853f04ca)) (q (w 0x47e48685348233 0x1e6408b84d5043e 0x45c10889fa822f 0x1e64012811d0232) (w 0x79444640258ed6 0x4662e28940822f 0x11ac00082830049 0x96234805108e2))) (q (q (w 0xd04092c34501c5 0x11a424f8262824f 0x6843e0412b9042 0x4ac03187968283) (w 0x58418f4063806e 0x258c0e280d88257 0x2f9c61b414d8616 0x25b407581d8829f)) (q (w 0xe5c15f846682af 0x174417890482c3 0x34cc3d1416382b6 0xc30941778eea) (w 0x66600186648307 0x21f20cdc0030c8d 0xc32441a18006 0x6be00186048347)))) (q (q (q (w 0x1b420dac0030c11 0xc61c41bf8006 0x2fe00180be8383 0x9ba025c0030095) (w 0xc02341c58006 0x2ce00180b2808f 0x1b2045c0030115 0xc2c1406d8006)) (q (w 0x45600181148397 0x57a002c0030009 0xc13c415f8006 0x74600182f0839f) (w 0x20a0e9c0030b41 0x18408f40038006 0x1e8a018c4d50062 0x2a416140618ce6))) (q (q (w 0x9c1fc40838bbe 0x2a619180f4804f 0x26208fc75901e9 0xe8c0944099806e) (w 0x77627a84d48253 0x60a045c13d0115 0x1a3a00bc017016a 0xd741b8413d880e)) (q (w 0x1c3c131870c83d3 0x53c28086568403 0x284529414f8bde 0x28622984250602) (w 0x7d4130889507e1 0xb0c2cb8462842b 0x85e17680b10a16 0x6c1cf83d505f9))))) (q (q (q (q (w 0x25b403584c30076 0x1ae05884630286 0x8ae1738a7b0bbd 0x1ea211bc3ab09fd) (w 0xdb211cc70f0292 0x26743ba415f82be 0x1960328aa08477 0x1314628811506d9)) (q (w 0x2c241cd41158986 0x91e0758af2847f 0xeea12fc9690b79 0x4043be4265829a) (w 0x924567426b8f32 0x75c06642498496 0x75e12a8249081a 0x23f202cc0590ded))) (q (q (w 0x2ba41a780590cb2 0x4d432789c5123a 0x193c0eb80370b46 0x1c3202cc001026a) (w 0x1f320a1c6c70286 0x130438087850ea6 0x2c007801283af 0x92634687de8027)) (q (w 0x37611880dd0465 0x15a119c2390fd1 0x12f42fd4239803e 0x15e20dfc1bf0af2) (w 0x6fc20189150be6 0x11cc2f082eb0bb6 0x11941cf84c6837f 0x70625581c10166)))) (q (q (q (w 0x4ca035c06b12b5 0x6c1cb426f81f6 0x173c20c40198032 0x9cc12342758bd2) (w 0x338c63e89d50ae2 0x12fc25c86b90d4e 0x1aea13cc6bb0d6e 0xd441d44285898a)) (q (w 0x12841ab86a4850f 0x9e435d86b9050a 0xa1c2d588210766 0x1ada13cc6bb035a) (w 0x15ca142c6b9155e 0xb041a4813301e6 0x15c419f83a90d4e 0x99435786bb050a))) (q (q (w 0x1aac35c84691042 0x16ac1d985cd04f2 0x99635d81ad1042 0x1adc21087530d4d) (w 0x9e43d8857084f3 0x1aec0d689d501d6 0x11a44108265125e 0x1aaa13cc6b70d72)) (q (w 0xa1649789671602 0x994142849904f1 0x11a441086bb035a 0x126467186a684f3) (w 0x1aec0d68265050a 0x1adc358882108d2 0x24bc09783a8850f 0x542097c28502a2)))))) (q (q (q (q (q (w 0xa1c35c4151863a 0xa1413c8151025e 0x6b41328469125e 0xf12097c8210d76) (w 0x60c09880c50032 0x1adc35486a701f6 0x194c02186b90d76 0x239c1e780b30342)) (q (w 0x11ac35e80370752 0x2754210893b08e2 0x4bc35c86bb093e 0x26944c640438d6e) (w 0x3f42b88273066e 0x1abc35382c10202 0x11a44ea80eb0086 0x4bc35d849f1042))) (q (q (w 0x10e35c86b70842 0xea2022c0450a21 0x49c01940fb80fe 0x88c2b880630582) (w 0x1ae424f86b70d4e 0x10c014812f0d76 0x1fc35d40339042 0xce01983a91042)) (q (w 0xc04021c2b50bd9 0x3ee07d86ba80c7 0x142097c15f0ae5 0xd1c07a415f80c6) (w 0x11d40af872504cb 0x6b423488210066 0x3ac08f812e84f3 0x1c8c07a804515e6)))) (q (q (q (w 0x14401b87970f7e 0x1c9413c80090be2 0x11a4410815f00a2 0x3d40a6803308ea) (w 0x2084234847500a2 0x1b3c380412f8066 0x4bc3de87cd0066 0x22fc1a488a082bf)) (q (w 0xdc3cd80330e02 0x4bc0af87850f7a 0x2fcc12388be84f3 0x240318701008a) (w 0x11a40af878504f2 0x1e6c3de80331042 0x34a2031c12f006e 0x3ac45088df15e6))) (q (q (w 0x1e1413987010226 0x1f340af842101fa 0x18c3b680b11042 0x18e09787bd0066) (w 0x44c2e9833d1141 0x119c27382c50e02 0x1db44cc80b10282 0x1e142cc814d0992)) (q (w 0xcc3e6815f0842 0x24bc2d5812f0f7a 0x18e234882100c6 0xd3c4238c1d0b91) (w 0x11a42678129006e 0x11d406781351042 0x18e03181390066 0x1c9410c83b302a1))))) (q (q (q (q (w 0x14407a814d08a6 0x49c2538572819f 0x114c3928af301d6 0x3d40288293029a) (w 0x11a441080cf035a 0x18c01984750f76 0x185425281a2819f 0xdac17982ef04c6)) (q (w 0x2fcc0ff82790fd2 0x11a401b84530f36 0x11bc23c87dd0e56 0xa43e680330f7a) (w 0x4be067882100c6 0x1f3401987850666 0x1ec3cd4141819e 0x1ee3b6846903c2))) (q (q (w 0xb0c05f82e902f5 0x2bcc47c8273003a 0x1c04089826f01d6 0x1ef405887dd0e56) (w 0x1ec5f9801d83fe 0xa40a0812f0eda 0x18c01988210f9a 0x211c3214033819e)) (q (w 0x4d4267812903c2 0x11a403180cf0066 0xac402140339042 0x4dc1ea81988087) (w 0x107c1cf81eb0b5a 0x156c37f87d90f06 0x119420e855f1716 0xaac019819708c6)))) (q (q (q (w 0x90c37c406381ea 0x2bc019822700f7 0x3d401b8063017f 0xb0410b80b680c7) (w 0xcc03180b7844e 0x65c3ec406381ea 0xabc0588217019f 0x3d403184cf006e)) (q (w 0x90c3cb40638066 0x90c3ec41138f92 0x2fc0198197083a 0x14205fc0370226) (w 0x2de01980bf016e 0xdc19f85c7055d 0x18c05b8139099e 0x50c3f340638066))) (q (q (w 0xd441a68716816f 0x44e01b8112817f 0x1e6203dc07b0e19 0x1ec04987d90486) (w 0x1f9a03dc113006e 0xdc03d879b0486 0x14203dc037099e 0x1d8a089c07b03da)) (q (w 0xbb43b5812f8b5e 0x20c097842a826f 0x118c068841b010a 0x196c02880330582) (w 0x177c1d384410342 0xf5467581370bc2 0x18c01984c3098e 0x83a042c11300f6)))))))) (q (q (q (q (q (q (q (w 0xd3407140d18aae 0x1ec102836a8227 0x4de14f8072825f 0x50637c833f0371) (w 0x50e39387cf00d5 0x21409780930281 0x6e20a0c07b00a2 0x1dac3cc833f00d6)) (q (w 0xcc0a087270f9e 0x4bc042807b00a2 0x20e16f808280d7 0x1f9c3b682ed0162) (w 0x144031803300d6 0xbb4041406b80f6 0x2c40318033016e 0x1ac03d8051055e))) (q (q (w 0x1ae4c386c880c7 0x103a03dc22b08c5 0x33e4358408583a6 0x81425086a50692) (w 0x1aec019836b0986 0x1a9c35c86b3010e 0xcc61f408780c6 0x1aec03180870d92)) (q (w 0x21e03183a900c6 0x1adc01981970d71 0x21c01b80630582 0x3cc19e86a48163) (w 0x18c40d81330d62 0x1ae4043803717d2 0x2de03186a700c6 0x8442a580690d55)))) (q (q (q (w 0xb6c56683770836 0x1adc36380330106 0x4d403180b10d5e 0x21c01b8be9016e) (w 0x1b6a031c0630d4e 0x114579811f1502 0x18c01980090f7a 0x1163e580f500a2)) (q (w 0x130c25083490db5 0x1ef407a80330f76 0xcc4c387bc80d3 0x1a603487bb0f96) (w 0x6c01d83d50441 0x119409984c3073e 0x1c9c3e7855f0f9a 0x1a40578087832e))) (q (q (w 0x49c36d40698066 0x1eec04087bd082e 0x2c607a805100c6 0xb5421482650089) (w 0x3d414980b10156 0x1a43cb805100c6 0x2c60508062808b 0x78a05bc3d911b1)) (q (w 0xecc10c82690932 0x1f340c181c081e7 0xd8c24787270f9e 0x118c047803b03c6) (w 0x23e232801b0266 0x3cc047829315e5 0x4cc07584630836 0x20401980b101c6))))) (q (q (q (q (w 0x1a402280af00c6 0x23c1aa822c8103 0x302c2f540f38266 0x136402182b1088a) (w 0x734057803301e6 0x114034811f80c6 0x50624c8218825f 0x1db20a6c1e3011e)) (q (w 0xa00ec7cd003a 0xadc39387cf09de 0x7404984c3098e 0x4cc01d84650036) (w 0x4bc071814d0102 0x1a402280af0052 0xb12001c03300c6 0x51a022c0d70316))) (q (q (w 0x362034c24d0496 0x3034433407980f2 0x169c31481ce8103 0x130c263840f073e) (w 0x2be37f87010127 0xcc27186fd0e06 0xc0c573412f8006 0xd5c139814b12be)) (q (w 0x66c33c825f18fa 0x128420786cb071e 0xb04387849b093a 0x65c4c384c30156) (w 0x1c0c03185d50066 0x1c0437c86fd0e0a 0x4be001812f0dfe 0x18c01985910431)))) (q (q (q (w 0xd541ee86d2828f 0x1c3c01984c30942 0x1c0401980b1130e 0x261c387814701c6) (w 0xa438086ff0066 0xc37c8063025e 0x21c37f4003899e 0x261c0374087832e)) (q (w 0x144019808680df 0x44a097c0370582 0xf9426184990432 0xa401b8033067e) (w 0x1bfa089c063025e 0xcc15b806f0286 0xc089803700a2 0x47c00e80e280df))) (q (q (w 0xa4037870107ca 0x4bc01b805100c6 0x81c310401d8006 0x1fc0948155069e) (w 0xe00e800300c6 0x1af401980930d71 0xc35b83a90d76 0x4b40d7401d89c6)) (q (w 0x1b0403fc1cf00df 0x87c2078577071e 0x2e4364849907f6 0x261c26184c7016a) (w 0x1aa435e8063010e 0x108435383a90d76 0x1afc01986b70d72 0x125a00ec003003a)))))) (q (q (q (q (q (w 0x73c0d780ff007e 0x131c05a80b90806 0x7436180870986 0x1af401986b90842) (w 0x1adc1d486bb0d52 0x1ac200ec0030d4e 0x86424c815119c6 0xea435d86b70766)) (q (w 0x7401480030d72 0x1aec019806b00c6 0x1aac00186b90752 0x3cc1a486c8807f) (w 0x41c35283a9130e 0xcc00e80b10d5e 0xc35d86b70d72 0x1a9c00e80b10582))) (q (q (w 0xa4353803f0006 0x760018063003a 0xcc4c381130d91 0xc35c801d0d76) (w 0xe001806301f6 0x18ac00ec8ab00b5 0xce00180d705b6 0x3d43cb801f034e)) (q (w 0x1d0400e401f80a2 0x206c16d862f0c56 0x40d3809901ae 0x19406e401d8006) (w 0x74055803f9542 0x760018001034e 0xeac0da816f0559 0x6c1ca81d90c9a)))) (q (q (q (w 0xec075862f0742 0x25b441c846704de 0x400e88750176 0x21cc21084e30006) (w 0xc000801f0afe 0x21e44e3879a8037 0x69c01f401d8eda 0x7201fc0030002)) (q (w 0xaac05d876b0126 0x21c055803f015e 0xc000801f0556 0x97200dc01b09c6) (w 0x418681a701b2 0x219a00fc01b0006 0x1e0a02dc04311f2 0x166c2cc827d0842))) (q (q (w 0x15340d08627099a 0x9d42f685010b56 0xc65b831306c6 0x12e42bc40638556) (w 0x151c28085ab0bea 0x18c1b182750bda 0x11a40018cb70626 0x1e0a031c47108d6)) (q (w 0xb1c0b7827d018a 0x18c43381e70316 0x14409985390276 0x19640f87cc80c7) (w 0x11a4507805b0001 0x25d2035c0030036 0x4c4057ca6114d2 0x1c5405c80b50a5a))))) (q (q (q (q (w 0xf0424840b18176 0x2aa4049876c81af 0x1ac15580870176 0x7e271801f00a2) (w 0xa72020c04117b9 0x25845e680d90182 0x418681a7007e 0x2c3c4ea403f8006)) (q (w 0x2b9c07584b1068e 0x1bdc37e8043054a 0x32dc1a38ae680d7 0xb6c2f685ab006a) (w 0x62c28a82c50e12 0xeac38384ff09f2 0x9cc13e86f700d6 0x108423380fd071a))) (q (q (w 0xc50786fd0dfe 0x66c0258a60806b 0x3ee0ed84cd0cda 0x9cc16d89ed18f9) (w 0x3ec37b806b01de 0x1bbc38184e30a5a 0x1ae0018a0f0dfa 0xc4c2d980a315cd)) (q (w 0x2abc2d585ed05b6 0x283c37f86fd0dee 0xb240c940a38006 0x1c3a077c51502da) (w 0xd1c07dc26d1206 0x3bc384804315ce 0x2f403587070146 0x283c01f86f5006a)))) (q (q (q (w 0x24c234846b08e2 0x1be438086fd0dfe 0xc000801f0e06 0x104200dc01b09c6) (w 0x2643b2401f8626 0x4e42398149159a 0xeac10a851a806b 0x32ac11883af009a)) (q (w 0xc0d38807112a 0xe344188236807f 0x2f74233862f0316 0x21e405d8acd1812) (w 0xa8401a803f0b52 0x108456780030002 0xd600d81391056 0x9cc43180650659))) (q (q (w 0x2f340a480d903aa 0xc3404c81a7112a 0x16a026c0030002 0x16a45668469141e) (w 0xc0008035009a 0x6c09c882b0842 0x2ad428088e0806b 0x16a41ae83ef03b6)) (q (w 0x2b3c09c82a1007e 0x35443187011056 0xfe00180010df2 0xc18681a704b9) (w 0x12ec06b80b2809b 0x16cc16e85bc80d7 0x13fc0eb818b093e 0x169c1c68381073e))))))) (q (q (q (q (q (q (w 0x1934266806b081e 0x6d40c1866d0cf2 0x132407e80bd0096 0x2abc13e8103020a) (w 0x1342d488fd03b6 0x354431803f0baa 0xd437786f90e02 0x4155882b0842)) (q (w 0x6c09c84e30006 0xd604e82308037 0xfe05580dd1541 0xc07a83830ac1) (w 0x13605d81968097 0x1443c1862f0ec6 0x107403d80ce8147 0x3c203dc0a90176))) (q (q (w 0x17643ea40a984a6 0x106020836c817b 0x280451b83730779 0x412c84130b6e) (w 0x12c02840cf8006 0x26240608be08097 0x356001851b1546 0xc28d86a315d1)) (q (w 0x3be05d89b481af 0x99c2f6851f16ad 0x28e4572831301e3 0x3c2081c00312e6) (w 0x28e44578ae91322 0x3c6001800112e6 0x4162ab8b3f0a45 0xfc4088826101a9)))) (q (q (q (w 0x35600180010036 0x4145f18355096d 0xfcc0c68299121e 0x28cc2ab88e510aa) (w 0x400d83f1166a 0x28c37b41058006 0x11cc41c870c8147 0x2c5c249410790ea)) (q (w 0x1c3a089c10100f6 0x41c089811f930e 0x1ec3b541138842 0x28c08986ff0afe) (w 0xfc41308b350096 0x35400180010036 0x2ec07e407b820a 0x44e210877b04fa))) (q (q (w 0x44c094c49f0ea5 0x10241c541138842 0x9ec2b1811315ce 0x98459a804b1466) (w 0xc000801b07e2 0x35428d8080825f 0x6c1f88b3504c2 0x47206ac0030002)) (q (w 0x158c097838b0812 0x1ec08189731472 0xfc459a8a33020a 0x35400180010036) (w 0x1e1441c876c80f7 0x1ec081c7cd0e02 0xfc41308b350096 0x35400180010036))))) (q (q (q (q (w 0x1bfc13689d480f7 0x29407285c302ae 0x3ac2a88b210042 0xac44c081731062) (w 0x1ec0f9808106be 0x98459a804b01aa 0x6c1f880030002 0xc18484fa80f7)) (q (w 0x146c040886701ab 0x1c22075c2610006 0x1be4386835d0312 0x2e438a80ae820b) (w 0x4040cb80bb016a 0x622057c107020a 0x1f643ea876b05ce 0x28c05787990afe))) (q (q (w 0x3ac130804b0a5a 0x6c1f8807b047e 0x77a057c0030002 0x3fc0d7806d039e) (w 0x4cc13783a10722 0x1d8c05d8467010e 0x1e343c487870e32 0xc000821d0dee)) (q (w 0x46438b412f8842 0x44c65b88390006 0x1ec11f804b01d6 0x400d83f104c2) (w 0xc4c57341138006 0x16742d585ed125e 0x3ac08986f504fa 0x1ec11f804b0842)))) (q (q (q (w 0x400d83f104c2 0x48438741138006 0x1be4384811984da 0xf1c29e855d009a) (w 0x44c23485c31472 0x3ac130804b025e 0x6c1f8807b047e 0x13605780030002)) (q (w 0x1e0c3b58aa90081 0x1343cc86ff0f9e 0x8fc075852d043a 0x400d83f100f6) (w 0x98402581030006 0xfc403d823f01d6 0x10600180010036 0x1040408343095d))) (q (q (w 0xc000807b047e 0x1a82020c01b07e2 0x191440286f304e6 0x406a80f508e6) (w 0x6c454d404d8006 0x6ba03dc0030002 0x233a057c0b50172 0xc18685ef082a)) (q (w 0x11644ef89608207 0x2ca089c00308d2 0x24c0628a61002e 0x4c60558270802f) (w 0x4ee5fe8003032e 0x17bc06d81290ffd 0x4ec23484730ffa 0x225c3c48bfd05fe)))))) (q (q (q (q (q (w 0x3d400187050fa2 0x134055811a8253 0x13607a857f08e6 0x3d4098c131010d) (w 0x406a8129009a 0x10400d856f0006 0xc43380008277 0x1f4c1208ce28287)) (q (w 0x44c26584550aca 0x3d4234810301b6 0x14045b2824081b7 0x4ec06d81308207) (w 0x35409480f50286 0x1042b780030002 0x4b400b41138036 0x225c3fb87890202))) (q (q (w 0x1fac094c7310fa2 0x3d4020801b0e0a 0x1ee00d807a8277 0x1e2c35082730919) (w 0x9020a3c0f50006 0x1c1c3728ce306ae 0x2d9450f85988297 0x51c646814b0996)) (q (w 0x30dc0c580f50842 0x51e0c38003061a 0x53c28084851295 0x51c3e9872916ca) (w 0x1ec1868c370316 0x21b40c381110082 0xc0008113049a 0x19460d407b8276)))) (q (q (q (w 0x1ec3cd87850e02 0x2ac4f3898080f7 0x15840f888fb001e 0x12e37e80030096) (w 0x7c41c241119722 0xad403c41138cfe 0x11cc089830d12c2 0xc2b080c108d2)) (q (w 0x8e42b080ab010e 0xc000811100f3 0x30600180011722 0xc00080c30065) (w 0x3b4315872c8067 0x40198561148a 0x22413740c38006 0x4b42cc82a3000a))) (q (q (w 0x1f3438084210d42 0x30c0c583970722 0x1cac3f087df092a 0xc8c06087bd0f36) (w 0x10400d82b900f6 0x1ee1298208800b 0x15fc386883b0f4d 0x14423980a310ea)) (q (w 0x8c42c2897e8113 0x87c0d985ef0ac6 0x11a4044827b1322 0x400d8a55009e) (w 0x28e00280070006 0x28c263866f0215 0x40038a55009e 0x6c00280510006))))) (q (q (q (q (w 0xc52a8000800f 0x13e02081fd0036 0x39c07280a502cd 0x2c62a80210626) (w 0x8bc12c804f11a6 0x4234808904f6 0x1c0fe80050006 0x1452a40218082)) (q (w 0x10400381fd0036 0x161a027c0030002 0xf341f088f50206 0x234c005818b004e) (w 0x12641fd807b009e 0x21c26184c70a3a 0xc00080070042 0x1402880410036))) (q (q (w 0x93410588ae800f 0x1e0018001000e 0x1db424a81db0f99 0x6c00380218f0a) (w 0x1e00280510082 0x1cc43e8851d0189 0xf040d040278e0a 0x6413781af03f2)) (q (w 0x2ec210812d03aa 0x15fc1c288050e7e 0x66155805110ea 0x400c827b00b5) (w 0x12ca027c4690006 0x11c4027870d0086 0xc234847308d6 0x1fc3b9408980a2)))) (q (q (q (w 0x2b3455480b50e2a 0xaf41b5407f80a2 0x1fc37c86f509c2 0x42c1c7839108be) (w 0x9c04480870986 0x45c880510556 0x6c00380050006 0x10f402740898082)) (q (w 0x16640b085d50742 0x1084350801d159a 0x1db424a87cd0e02 0x10404487e10fbe) (w 0x6c003800500a2 0x1e0cd816a800b 0x132027c1290e09 0xaac07a804f01b6))) (q (q (w 0x406a801b0286 0x50c09880410006 0x3d4001800101aa 0x2d405c806e809b) (w 0x1cfc2108ce3039e 0x15fc08d870d100a 0x3d423884730c5e 0x1f4c22e881a80df)) (q (w 0x2d9427684550aca 0x30dc280818b09d6 0x11a4037830d0bde 0xaac07a804f0006) (w 0x1340c3801b0082 0x108426589de80df 0x29043ec88051602 0x1cd404240898932))))))))) (q (q (q (q (q (q (q (q (w 0x2143ea40a38fa6 0x5ac2c040858e72 0x66c04285bf104a 0x28c265845709d2) (w 0x21626184c707aa 0x16fc41280070b01 0x1c24383849b0806 0xf5415580850dfe)) (q (w 0x722003c4c3098e 0x2dec31e85ab04e6 0x1c0448085861a 0x1bc04384c30156) (w 0x3d4027804d03fe 0x1415580030002 0x422026c01b0082 0xd1434986db080e))) (q (q (w 0x1e5c3dd804b1622 0xc03c80008097 0x3641a3847e809f 0xc2398385061a) (w 0x1f42037c1e5030e 0x2141c240798126 0x21c0558079000e 0x13c0ff81e500de)) (q (w 0xaac02680970096 0x6c00280030002 0xb6c0a240078082 0x2ac139806d05aa) (w 0x1a8405a80b9025a 0x1f3438084211036 0xc000821d0f0a 0xb62025c72b0f7a)))) (q (q (q (w 0xc344cb40338066 0xcc0c583b51032 0x1a842cc82730b56 0x125402587cd0842) (w 0x1e6c3f087df0fc6 0x1400180070f7a 0x7ea003c0410036 0x167c038803b07b6)) (q (w 0x9f44b680ef032a 0xee11d854e8067 0x1dcc3d0883b0f15 0x1c54057404b8fa6) (w 0x338c40d81cf025a 0xaac210812f03b6 0x13602880270996 0x1c9c3c180330ed5))) (q (q (w 0xaac02584cb009a 0x1c01d8051004e 0xce00d8041000a 0x1bd422a81db0ded) (w 0xca025c0510dfe 0x9c01d804b13ee 0x144020801b000a 0x10400d8021000e)) (q (w 0x16a010c00700a2 0x64019c0030536 0x6623480030002 0x24bc16d811715cd) (w 0x10c2cc85ab0bda 0x1be422a870d0842 0x11ac23880190dfe 0xc000846908e6))))) (q (q (q (q (w 0x10402880270042 0xdba010c01b000e 0x126c13b82bd0396 0x1be437a870909c2) (w 0x117c03f86ff0dde 0x131c085838f0722 0x9c01080870986 0x10400d80050556)) (q (w 0xca002c00700a2 0x1c04210801d02d2 0x144002876d0f9a 0x160018001000e) (w 0xc00089b901d5 0x7f2003c01b07e2 0x104c3f68055001a 0x232006c003146e))) (q (q (w 0x4e4001846908e6 0xe4c00680608043 0xb5415082db0b7e 0x840cb80ab0c7a) (w 0x16641398cab0b56 0x2b3c21086a10996 0x1e04415868d10be 0x6c0018001000e)) (q (w 0x860028139026a 0x62c4cb85810541 0x6c3ef800505a6 0x843f180070fc2) (w 0xa840c585808067 0xcc17f830d01ba 0x1400180010fc6 0x1c3f0801b0fbe)))) (q (q (q (w 0x228c06b40338042 0xcc12c87ed001a 0x1a842cc82730b56 0x217c567882b0842) (w 0x4e409a80030002 0x12543f087df000a 0x1e00d8021000e 0x28cc12c80f1019d)) (q (w 0x86001800102ea 0x11cc2df8acd06b9 0x219a019c2af0542 0x7e001801f125e) (w 0x42c41783c71355 0xee23484851472 0x3f42d580ab003d 0x7e210827d155e))) (q (q (w 0x7c43180430101 0x8403080330076 0x2b3c41581750842 0xc000868d10be) (w 0xabc09c813507e2 0x7e00d8005000e 0x2b34096818300d5 0x584431839100ee)) (q (w 0x1a840ed816f04fe 0x132c41582ab0842 0xc000868d159e 0x1e0400382af0272) (w 0x7e00d8005003e 0xabc431806511f9 0x1400f8701000e 0x20405280e08043)))))) (q (q (q (q (q (w 0xc0ba883102e6 0xf041e884908067 0x9fc0d7843d0342 0x1254350812d0b32) (w 0xe4401080330fc2 0x10842348467071e 0x2b3c05d882b1716 0xc000870110be)) (q (w 0x1c1578139026a 0x1f7c3ee872b000a 0x1a52002c01b003e 0x124a003c6ff04b6) (w 0x10843b680bf1632 0x25b4002803700a2 0x8b4002803700a2 0x6c55481328037))) (q (q (w 0x95c05488eb045a 0x1401b80030136 0x14e42ca80168037 0x5e21081710eda) (w 0x2ec4b680c500c9 0x10841558171002e 0x1084646401780a2 0x1401b876d00a2)) (q (w 0x215c0db8716803f 0x1b4c1a5834f02ba 0xdc0018763003e 0x8b4099401f800a) (w 0x215c0db8ae48043 0x841a5834f02ba 0xc00f80bb1072 0x7e002803700a2)))) (q (q (q (w 0x145c5e988570b49 0x14001833f095e 0xdc55480208067 0x6dc08e4021800a) (w 0xd2c1a7815d10ae 0xc019801f0042 0x219a00dc01b000a 0x193c12a891d02ea)) (q (w 0x44009401f8006 0x193c287846d069e 0x7c009c003026a 0x6e002801b026a) (w 0x1daa00fc9d500a1 0x7e458801f12da 0x8b401b8051069a 0x8600280030136))) (q (q (w 0x845748351003d 0x26c01b8051045a 0x8a400282570006 0x1412b82291732) (w 0x15fc5078062803f 0x5c554808708d2 0x138c01b80510006 0x7c002801b015a)) (q (w 0x7e19c8004802f 0x1142010c33b0009 0xd9c002833d003e 0x16400280170042) (w 0x6c0028003015a 0x2ba200bc0030002 0x95c00dc8af0416 0x1db200fc0030002))))) (q (q (q (q (w 0x4cc05d8aa90ba2 0x8b4002803700a2 0x206c05880748067 0x4400587170842) (w 0x4745f9800f15ca 0xd2c1a7815d0c9e 0x1401b80510066 0x2e0018001002e)) (q (w 0x193c12a891d0035 0xc00081350026 0x6140408a34801f 0xcfc12b89c50356) (w 0xc0008021000a 0xe9423580188023 0x9c26284c317aa 0xfc419f84af015a))) (q (q (w 0x2c00880030002 0xdc0288017001e 0x2c19f82fb000a 0x27e2005c005001e) (w 0x1bdc36584210cb2 0xdc02886ff0e02 0x14066800b000a 0x4600180010016)) (q (w 0x44191800b01a5 0x6ec1694005800a 0x1400181a705fe 0x1d8c04586d28017) (w 0x2aa43b787150eda 0x8b407a81330176 0x1406e81588023 0x14544ac4013834e)))) (q (q (q (w 0x6614a817e802f 0x135402b886d0906 0x38c4268b05049a 0x71200dc0050d46) (w 0x1b52010c4730446 0x1e1c38c8477022a 0x8b460d822d0f0a 0x15f2013c3990022)) (q (w 0x221c54e8575027a 0xb6c3a08bcd1542 0x1e4431781530312 0x2c04c80f50f0a) (w 0x79a019c0030002 0x40d3803b8c46 0x24b434a40418006 0x206c12887d50afe))) (q (q (w 0x38c4c180ab110e 0xcc07a80050082 0xc000800b0026 0x1f3401f881a8083) (w 0x4c01981a70082 0xce00180010016 0x2c002803b01c5 0xee0018001034e)) (q (w 0xa40c781e701c5 0x140d3800b0066 0x4ca019c0030002 0x8bc11a836d04d6) (w 0x5e405584d503ea 0xa0415d81a51066 0xc000800505fe 0x1064c381c4807f))))))) (q (q (q (q (q (q (w 0x1e1c3c8862f02a6 0x143c287830f12 0x33e4021c0030002 0x12e00180010036) (w 0x110420181cb03a1 0x2f540e2845b054e 0x15fc3ea823d0afa 0x1f3c3e687d10fb2)) (q (w 0x6c07a804b0e4e 0x40028033007e 0x843d1404b8006 0x1e6c3cc879f0f4e) (w 0x6c021804b0f3a 0x3d40018001007e 0x1632010c0050066 0x58c347403f849a))) (q (q (w 0xfc0a9852718de 0x16ac1ec85f50a8a 0xfec23485ed0bde 0x1e4c24f88e7130e) (w 0x43c287830192 0xa40718003061a 0x642021c0050142 0x93426a886d0032)) (q (w 0xc1868001109a 0x28401480e30012 0x2cc0344019800a 0x5fc01e886d0306) (w 0x18f41398295065a 0x206c05580b50172 0x127410c87430fea 0x41118ce30932)))) (q (q (q (w 0x38c00480f50006 0x10c08080a10052 0x1401380330042 0x8467c80428013) (w 0x90201ec0270066 0x1f6c0ba8121018e 0x1f343ea80c9000e 0x6401e87270f9e)) (q (w 0xc18685d50002 0x84050802901c6 0x1e62003c0050066 0x1e003879b0012) (w 0x43431780bb0105 0x3d400287630f22 0x88c1aa877a8013 0x2440d801d0176))) (q (q (w 0x80a00cc74901ea 0x1dd41c680390806 0x8a427e854311a6 0x1438b85c5033a) (w 0x23e438a876f01ea 0x2ec05c8875098e 0x40440d801d14c2 0x3d400180010012)) (q (w 0x602004c7490032 0x28cc0d48907041a 0x1414f80cb04c2 0x261c4b6877a8033) (w 0xce41c87648043 0x3d4010883b10e9 0x8607a80330202 0x14114835701c5))))) (q (q (q (q (w 0x8fc4fa80e28067 0x2201cc005053e 0x2bc2004c027000e 0x43b1877d021a) (w 0x236201ec0f50006 0x143403d80f9077e 0x2c14071825301a2 0x7143bc4043800a)) (q (w 0x20e4025c7710ede 0xd54021810702ee 0xc00080210be2 0x2407a8005004e) (w 0x74003803d0202 0x112004c00701ea 0x1dac55487d905ce 0xc00080090f32))) (q (q (w 0x5c2e54009800e 0x11a404740218886 0x14001828306aa 0x183c163403d81ea) (w 0x79c16e82e30316 0xe40ff826f008a 0x4010803d01c6 0x1e0c00280290006)) (q (w 0x3d405d87190f0e 0xa0c23480f28043 0xf607a80050006 0x18341638195035d) (w 0xf407181ff0c1e 0x11407f82dd05c6 0x843c4826f0266 0x1df43c387190176)))) (q (q (q (w 0xc00087830ec6 0x86002802901ea 0xa4221801701c5 0x1244694017800a) (w 0x13cc118813f02b6 0x121409185eb09e2 0xa0c0e6831300be 0xc0008005002e)) (q (w 0x338c0a0877a807b 0x10e00288390446 0x1f8c3f480c70fc1 0x1163cd872b0fba) (w 0x1f543ed80c70fa5 0x10c3cc87270f9e 0x38c01c8357008a 0xc0008017007a))) (q (q (w 0x8401485d501ea 0x1401380070012 0x1264b682b28073 0x8d4024836d04d5) (w 0x149c2ac88d90b1a 0x28e409185eb09aa 0x7341898487090a 0xa407a80030506)) (q (w 0x2dc07c4049800a 0x27ec30584d5007e 0xc000824d115e 0x5d410d403f800a) (w 0xc0008005008a 0x2aa4012814c808b 0xfc1ab80450086 0x8401c804901c6)))))) (q (q (q (q (q (w 0x1c00485d50052 0x1407a8003004e 0xaec011854a800f 0x20ba004c0050006) (w 0x8603e84d501ee 0x1740ba886d0462 0xec00480e3013a 0x4d400080151956)) (q (w 0xc567800510be 0x5600c800c8013 0x66002829f03dd 0x14cc0df85d70105) (w 0x11cc030849f0e3a 0x9605d80050292 0x21e41b486250655 0x643ab80250f36))) (q (q (w 0x400a83550466 0xc567885f026a 0xa84431882b0202 0x3d40038009055e) (w 0x67447c8422802b 0x400a809d0462 0x560038003159e 0xc00080cf0019)) (q (w 0x1c7428181be801b 0x144a00cc14900c2 0x1f8c40c836900e2 0x1400c879b10f2) (w 0x6612482af0542 0x8cc1aa809d0ea9 0x2400a800d0032 0x217c09a80f50002)))) (q (q (q (w 0x20ac0808003159e 0x38a00ac00710c6 0x217c000803d11f2 0x5401480070006) (w 0x9640ee4019800a 0x48c2f5882f0a4e 0x7341898487090a 0x1401480030506)) (q (w 0x21b401081b2804b 0x8c41f4805d02ea 0x64012809d01c6 0x217c56780150052) (w 0xc0008007026a 0x2c0f44007800a 0x1b2a00ac0030002 0x11cc37f86f9105a))) (q (q (w 0x15f200cc7010e1a 0x4c18480df104e 0x3d400180010076 0x4e002870d0e02) (w 0x4144c380330e1d 0x400a80190026 0x1c3423986ff0006 0x4e003870101ea)) (q (w 0x8c14681f7023d 0x1400182bb0376 0x10438440158dfe 0x5400d40198e06) (w 0x3d423987050032 0x5600286ff0e1a 0x4c00a835d06d5 0x1c0437c80030002))))) (q (q (q (q (w 0x9b44814013800e 0x82c5d340158466 0xca407c822f0a1a 0x2f5c598801506aa) (w 0x16fc2ef82490b56 0x241ae800d0e12 0x4c09a885f159e 0xc000870d08e6)) (q (w 0x1c380800501ea 0xf402386ca8013 0x1bbc38187010df2 0x5c38486f70dfe) (w 0x1c00180010012 0x1b2c1ab80fa801b 0x1c240068ae7008e 0xc000801717ae))) (q (q (w 0x1bbc38187010df2 0xa400386f70dfe 0x47a006c0050012 0x121c2f5852712fa) (w 0xa0c0e6831308d2 0x175437f8003030e 0x802009c0050052 0x1c3c136898708d2)) (q (w 0x175437f830d0192 0x1be4380801315ce 0x5600280290006 0x11c36583570231) (w 0x2b9c00a803f0e12 0x1c0437c800d0026 0x1bdc37f86ef0e06 0x140048029000e)))) (q (q (q (w 0x1fb40ba80308027 0x2b3c006802515ce 0xa4009813510be 0x400387010012) (w 0x42003c0050006 0x2600380370696 0x3600380370021 0xd3c0ae864f01c5)) (q (w 0x40028009001a 0x1c00780070006 0x1bfc0668c9a8013 0xc00080090e02) (w 0x36003800f01ea 0x141a5834f01c5 0x7bc20581dc8023 0x95c0b2801f0426))) (q (q (w 0x1c0437f84a1044a 0xa400880090d96 0x3c00683190256 0xc0008005000e) (w 0x2c06e84d2800f 0x1142004c005034e 0x2e11483431722 0x3602884050985)) (q (w 0x217c00480119162 0xc00080070016 0x241a180108017 0x4e0018001000e) (w 0x200ac663000d 0x180200bc003006a 0x3441b84b9125a 0x1c0048051060a)))))))) (q (q (q (q (q (w 0x217c00580030002 0xc000819d002e 0x42005c85f0026 0x217c009800b002a) (w 0xc00080070012 0x461a080068017 0x2e4407140138016 0x1c00282290026)) (q (w 0x492009c0030002 0x661a08015800a 0xac3cc80bd0ed5 0x5c5678349005e) (w 0x4c1a08019033a 0x1400480510016 0x2e00380030002 0xa0c1a184690c39))) (q (q (w 0x2c002885f000e 0xeb407140138006 0x4c0028029002f 0x1c00580030002) (w 0x2c0148007024e 0x3384053400b800a 0xa3404f8023021e 0x6f426a82b5054a)) (q (w 0xc0c2818703de 0x1400b4013800a 0x141426a40178026 0x135200dc00500ce) (w 0x8600b801f981a 0x236428385ff0905 0x5f414b842d0512 0x6c0538253163a)))) (q (q (q (w 0x9145e34025800a 0x287423e8489079a 0x8c145809501d2 0xb40e381670a12) (w 0x1cc0be8b1d0902 0xc0008005000e 0x3374566804a8047 0x12e441b85f10836)) (q (w 0xc14006848305a2 0x840128023052e 0x5c00d8051014e 0x1442f83990026) (w 0x2c00380030002 0xc00b80008043 0x840148017800e 0x49c010c00b000a))) (q (q (w 0x23ea011c005000e 0x8c00f84df065e 0x400280070016 0xd2424140258006) (w 0xa400f8025052e 0x841a080050046 0xc00080070016 0x1c00487b88017)) (q (w 0x442f87010f9a 0x8600587bd0006 0x8400380150022 0x4401480528023) (w 0x1c00180010012 0x72004c0050016 0x217c00b80290036 0x1400380030002))))) (w 0x2c3de80090e02 0x23 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,152),(2,115),(3,186),(4,1892544),(5,1572961),(6,9150404801460536311840),(7,1581089),(8,1573020),(9,1035930730780549276),(11,15436415132),(12,12550733981),(13,1035930730914767017),(14,74960485185539227877900319),(15,1035952721415757993),(20,16711491698),(27,1581239),(83,1035930730847658123),(86,128655813894240),(113,98967590600818),(155,1058472918575865970),(190,92918531571846),(207,116559575195681),(326,134154512908402),(338,1058448728716075162),(403,842271545871089778),(534,124259109585010),(547,1135043461982658740),(577,9298276030114096889970),(618,15705358563),(651,106115422871725),(1084,1116998272918749241),(1088,1058448728581857446),(1112,16912711773),(1422,96768768680071),(1481,85772310077578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x67a00ac019000d 0xb0c00e8273085a 0x21e43b6801f0176 0x4400a80290036) (w 0x400287010012 0x2c3de80070006 0x2419c80068013 0x38c014800c8017)) (q (w 0x428b80370016 0x22c400780050006 0x2e0038009067e 0x2b2006c005026d) (w 0x2419e800d0016 0x2e0018001000e 0x70c146844701c9 0x22045c9809f0122))) (q (w 0xc9c24184d5054a 0xc541278b1d02fa 0x29c00b80130052 0xcfc01b80050016) (w 0x40038009067a 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h64 h79 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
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
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4158,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u18 Z1077 18),Z2027,(R u94 Z3222 94)⟩,⟨Z405,Z1256,Z2247,Z3868⟩,⟨Z634,Z1424,Z2647,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z903 82),(R u34 Z1720 34),Z2897,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u7 Z1132 7),Z2076,Z3488⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),Z2333,Z3916⟩,⟨(R u94 Z705 94),Z1446,Z2691,Z3991⟩,⟨Z952,(R u34 Z1801 34),Z2946,Z4074⟩⟩,⟨⟨(R u1 Z211 1),Z1196,(R u34 Z2134 34),Z3632⟩,⟨Z541,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3935⟩,⟨Z783,(R u94 Z1532 94),(R (R Z2750 u119 119) u125 125),Z4014⟩,⟨(R u82 Z998 82),Z1860,Z2994,(R Z4118 u107 107)⟩⟩,⟨⟨(R Z298 u66 66),Z1226,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3726⟩,⟨Z613,Z1398,(R u34 (R u18 Z2561 18) 34),Z3953⟩,⟨Z820,(R u94 Z1551 94),Z2789,Z4033⟩,⟨Z1046,(R u98 Z1937 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R Z2034 u39 39),Z3319⟩,⟨(R u1 Z420 1),Z1264,(R (R Z2270 u107 107) u112 112),Z3899⟩,⟨Z643,Z1428,Z2655,(R Z3977 u79 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1739 98),(R (R Z2907 u119 119) u128 128),Z4059⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1176 u71 71) u95 95),Z2086,Z3495⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),Z2341,Z3920⟩,⟨Z719,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z2697 u114 114),(R Z3998 u109 109)⟩,⟨Z962,(R u34 Z1812 34),(R (R Z2964 u123 123) u125 125),Z4078⟩⟩,⟨⟨(R u65 Z227 65),Z1210,(R u98 Z2151 98),Z3641⟩,⟨(R (R Z563 u79 79) u107 107),Z1369,Z2488,Z3939⟩,⟨Z787,(R u94 Z1536 94),Z2761,Z4018⟩,⟨(R u82 Z1008 82),(R u103 Z1882 103),Z3001,(R Z4122 u107 107)⟩⟩,⟨⟨(R u7 Z314 7),Z1230,Z2223,Z3756⟩,⟨Z617,Z1402,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3958⟩,⟨Z830,(R (R (R (R Z1628 u30 30) u31 31) u64 64) u160 160),(R Z2802 u114 114),(R Z4039 u107 107)⟩,⟨Z1053,(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u103 Z2044 103),Z3325⟩,⟨(R u65 Z437 65),Z1273,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3903⟩,⟨(R (R Z670 u79 79) u109 109),Z1433,Z2665,Z3981⟩,⟨Z934,Z1766,(R Z2911 u128 128),Z4063⟩⟩,⟨⟨Z185,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3521⟩,⟨Z522,(R u94 (R u82 Z1325 82) 94),Z2354,Z3924⟩,⟨(R u7 Z735 7),(R u94 Z1479 94),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4005⟩,⟨Z966,(R u98 Z1836 98),Z2969,Z4093⟩⟩,⟨⟨(R Z244 u71 71),Z1214,(R u98 Z2158 98),Z3651⟩,⟨(R Z588 u140 140),(R Z1388 u95 95),Z2513,Z3943⟩,⟨Z792,(R u94 Z1541 94),Z2776,(R Z4024 u109 109)⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),(R Z3016 u114 114),(R Z4127 u109 109)⟩⟩,⟨⟨(R u7 Z363 7),Z1234,Z2228,Z3800⟩,⟨Z621,Z1407,Z2623,(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u94 Z1643 94),Z2871,Z4044⟩,⟨Z1063,(R u103 Z1985 103),Z3177,Z4147⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 (R u82 Z1120 82) 94),(R Z2063 u112 112),Z3422⟩,⟨(R u65 Z446 65),Z1282,Z2329,Z3912⟩,⟨Z698,Z1439,Z2680,Z3985⟩,⟨Z948,(R u103 Z1779 103),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4069 u109 109)⟩⟩,⟨⟨Z194,Z1187,(R u34 Z2125 34),Z3560⟩,⟨Z530,Z1341,Z2446,(R Z3930 u109 109)⟩,⟨Z779,(R u94 Z1527 94),Z2736,Z4009⟩,⟨(R u18 Z972 18),(R u98 Z1840 98),Z2989,Z4101⟩⟩,⟨⟨Z277,Z1218,Z2172,Z3691⟩,⟨Z598,(R (R Z1393 u95 95) u123 123),(R (R Z2539 u97 97) u114 114),Z3947⟩,⟨Z797,(R u94 Z1547 94),Z2782,Z4029⟩,⟨Z1032,(R u34 Z1918 34),Z3087,(R Z4131 u109 109)⟩⟩,⟨⟨(R Z401 u71 71),Z1242,Z2232,Z3848⟩,⟨Z630,Z1418,(R (R Z2641 u119 119) u123 123),(R Z3966 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4048⟩,⟨Z1070,(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R (R (R Z3200 u30 30) u61 61) u64 64) u190 190),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4159,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z1083 18),Z2028,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z411 1),Z1259,Z2249,Z3895⟩,⟨Z637,Z1425,Z2652,(R Z3973 u79 79)⟩,⟨(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),Z2898,(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u7 Z1135 7),Z2077,Z3489⟩,⟨Z486,(R u18 Z1297 18),Z2335,Z3917⟩,⟨(R u94 Z711 94),Z1447,Z2692,(R Z3995 u107 107)⟩,⟨Z953,(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R u1 Z212 1),Z1197,(R u34 Z2135 34),Z3633⟩,⟨Z546,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3936⟩,⟨Z784,(R u94 Z1533 94),(R (R Z2752 u119 119) u125 125),Z4015⟩,⟨(R u82 Z999 82),Z1872,Z2995,(R Z4119 u107 107)⟩⟩,⟨⟨(R u7 Z302 7),Z1227,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3730⟩,⟨Z614,Z1399,Z2594,Z3955⟩,⟨(R (R Z825 u79 79) u112 112),(R u94 Z1552 94),Z2793,Z4034⟩,⟨Z1048,(R u98 Z1938 98),Z3111,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u103 Z2040 103),Z3321⟩,⟨(R u1 Z421 1),Z1265,(R (R Z2271 u107 107) u112 112),Z3900⟩,⟨Z650,Z1429,Z2656,(R Z3978 u79 79)⟩,⟨Z917,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2908 u119 119),Z4060⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),Z2089,Z3496⟩,⟨Z512,(R u94 (R u82 Z1319 82) 94),Z2343,Z3921⟩,⟨Z725,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z2699 u114 114),(R Z3999 u112 112)⟩,⟨Z963,(R u34 Z1813 34),Z2965,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1211,(R u98 Z2152 98),Z3642⟩,⟨(R (R Z564 u79 79) u107 107),Z1370,Z2499,(R Z3940 u79 79)⟩,⟨Z789,(R u94 Z1538 94),Z2762,Z4019⟩,⟨(R u82 Z1009 82),(R u103 Z1894 103),Z3003,(R Z4123 u107 107)⟩⟩,⟨⟨(R u7 Z317 7),Z1231,Z2224,Z3765⟩,⟨Z618,Z1403,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R (R Z1629 u30 30) u31 31) u64 64) u160 160),(R Z2804 u114 114),(R Z4040 u109 109)⟩,⟨Z1057,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4167,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1114 82),(R u103 Z2047 103),Z3327⟩,⟨(R u65 Z440 65),Z1274,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3907 u107 107)⟩,⟨Z671,Z1436,Z2671,Z3982⟩,⟨Z935,(R Z1768 u39 39),Z2912,Z4064⟩⟩,⟨⟨Z186,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2117,Z3525⟩,⟨Z524,(R u82 Z1329 82),Z2374,Z3925⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u94 Z1481 94),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4006⟩,⟨Z967,(R u98 Z1837 98),Z2971,Z4095⟩⟩,⟨⟨Z249,Z1215,(R u98 Z2160 98),Z3661⟩,⟨(R Z590 u140 140),(R (R Z1389 u95 95) u123 123),Z2525,Z3944⟩,⟨Z793,(R u94 Z1542 94),Z2778,(R Z4025 u112 112)⟩,⟨Z1021,(R u34 Z1911 34),(R Z3017 u114 114),(R Z4128 u109 109)⟩⟩,⟨⟨Z398,Z1235,Z2229,Z3813⟩,⟨Z622,Z1411,Z2624,(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u94 Z1644 94),Z2872,Z4045⟩,⟨Z1064,(R u111 (R u103 Z1986 103) 111),Z3194,Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u82 Z1121 82),Z2064,Z3441⟩,⟨(R u65 Z447 65),Z1285,Z2330,Z3913⟩,⟨(R u94 Z700 94),Z1440,Z2681,Z3986⟩,⟨Z949,(R u103 Z1791 103),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4070 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1190,(R u34 Z2128 34),Z3581⟩,⟨Z531,Z1343,Z2448,(R Z3931 u112 112)⟩,⟨Z780,(R u94 Z1528 94),Z2745,Z4010⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2990,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨Z282,Z1222,Z2174,Z3697⟩,⟨Z600,Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3950 u107 107)⟩,⟨Z814,(R u94 Z1548 94),Z2783,Z4030⟩,⟨Z1037,(R u34 Z1922 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4132 u109 109)⟩⟩,⟨⟨(R Z402 u71 71),Z1247,Z2233,Z3849⟩,⟨Z631,Z1420,(R (R Z2642 u119 119) u123 123),(R Z3967 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4049⟩,⟨Z1072,Z2011,(R (R (R (R Z3201 u30 30) u61 61) u64 64) u190 190),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4160,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1088 18),Z2029,Z3317⟩,⟨(R u1 Z415 1),Z1260,Z2265,Z3896⟩,⟨Z638,Z1426,Z2653,(R Z3975 u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),Z2904,(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2080,Z3491⟩,⟨Z497,(R u18 Z1302 18),Z2337,Z3918⟩,⟨(R u94 Z713 94),Z1464,Z2693,(R Z3996 u107 107)⟩,⟨Z960,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4076⟩⟩,⟨⟨(R u65 Z225 65),Z1200,(R u98 Z2145 98),Z3635⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3937⟩,⟨Z785,(R u94 Z1534 94),Z2753,Z4016⟩,⟨(R u82 Z1000 82),(R Z1875 u39 39),Z2997,(R Z4120 u107 107)⟩⟩,⟨⟨(R u7 Z305 7),Z1228,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3745⟩,⟨Z615,Z1400,Z2597,Z3956⟩,⟨(R (R Z826 u79 79) u112 112),Z1606,Z2794,Z4035⟩,⟨Z1051,(R u98 Z1942 98),Z3113,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),(R u103 Z2041 103),Z3323⟩,⟨(R u1 Z423 1),Z1268,Z2281,Z3901⟩,⟨Z652,Z1430,Z2657,(R Z3979 u79 79)⟩,⟨Z922,Z1746,(R (R Z2909 u119 119) u128 128),Z4061⟩⟩,⟨⟨Z175,(R (R Z1178 u71 71) u119 119),Z2100,Z3506⟩,⟨Z518,(R u82 Z1322 82),Z2345,Z3922⟩,⟨(R u7 Z726 7),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2700,(R Z4000 u112 112)⟩,⟨Z964,(R u98 Z1827 98),Z2966,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1212,(R u98 Z2154 98),Z3644⟩,⟨Z565,Z1375,Z2511,Z3941⟩,⟨Z790,(R u94 Z1539 94),Z2767,Z4020⟩,⟨(R u82 Z1010 82),(R (R Z1903 u97 97) u109 109),Z3004,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1232,Z2226,Z3773⟩,⟨Z619,Z1404,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z2805 u114 114),(R Z4041 u112 112)⟩,⟨Z1058,(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128),Z4143⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),Z2053,Z3328⟩,⟨(R u65 Z441 65),Z1277,(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3908 u109 109)⟩,⟨(R (R Z694 u30 30) u142 142),Z1437,Z2678,Z3983⟩,⟨Z937,(R Z1769 u39 39),Z2921,Z4065⟩⟩,⟨⟨(R Z190 u66 66),Z1182,(R u34 Z2119 34),Z3553⟩,⟨Z525,(R u94 (R u82 Z1332 82) 94),Z2375,Z3926⟩,⟨Z777,Z1490,Z2732,Z4007⟩,⟨Z969,(R u98 Z1838 98),Z2977,Z4097⟩⟩,⟨⟨Z275,Z1216,(R u98 Z2161 98),Z3668⟩,⟨Z595,(R (R Z1390 u95 95) u123 123),(R (R Z2537 u97 97) u114 114),Z3945⟩,⟨Z795,(R u94 Z1545 94),Z2779,Z4026⟩,⟨Z1023,(R u34 Z1916 34),Z3071,(R Z4129 u109 109)⟩⟩,⟨⟨Z399,Z1236,Z2230,Z3817⟩,⟨Z624,Z1412,Z2630,(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u94 Z1646 94),Z2875,Z4046⟩,⟨Z1065,(R u111 (R u103 Z1989 103) 111),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1129,Z2065,Z3445⟩,⟨(R u65 Z449 65),Z1286,Z2331,Z3914⟩,⟨Z702,Z1441,Z2682,Z3987⟩,⟨Z950,(R (R Z1796 u97 97) u107 107),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1191,(R u34 Z2131 34),Z3582⟩,⟨Z532,Z1344,Z2450,Z3932⟩,⟨Z781,(R u94 Z1529 94),(R (R Z2747 u119 119) u125 125),Z4012⟩,⟨(R u18 Z983 18),Z1850,Z2991,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z287,Z1224,Z2179,Z3703⟩,⟨Z610,Z1395,(R u34 (R u18 Z2557 18) 34),(R Z3951 u109 109)⟩,⟨Z815,(R u94 Z1549 94),Z2787,Z4031⟩,⟨Z1038,(R u98 Z1932 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4133 u112 112)⟩⟩,⟨⟨(R Z403 u71 71),Z1248,Z2236,Z3854⟩,⟨Z632,Z1421,(R (R Z2645 u119 119) u123 123),(R (R Z3970 u79 79) u107 107)⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4050⟩,⟨Z1074,Z2025,Z3220,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4161,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),Z2031,Z3318⟩,⟨(R u1 Z417 1),Z1262,Z2269,(R Z3897 u79 79)⟩,⟨Z640,Z1427,Z2654,(R Z3976 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z130 65),Z1156,Z2083,Z3493⟩,⟨Z498,(R u18 Z1303 18),Z2339,(R Z3919 u79 79)⟩,⟨(R u94 Z717 94),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R Z2696 u114 114),(R Z3997 u109 109)⟩,⟨Z961,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4077⟩⟩,⟨⟨(R u65 Z226 65),Z1202,(R u98 Z2148 98),Z3639⟩,⟨(R (R Z561 u79 79) u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3938⟩,⟨Z786,(R u94 Z1535 94),Z2755,Z4017⟩,⟨(R u82 Z1007 82),(R u103 Z1881 103),Z2998,(R Z4121 u107 107)⟩⟩,⟨⟨(R u7 Z308 7),Z1229,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3747⟩,⟨Z616,Z1401,Z2610,Z3957⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R Z1627 u30 30) u31 31) u160 160),Z2795,Z4036⟩,⟨Z1052,(R u98 Z1943 98),Z3117,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),(R u103 Z2043 103),Z3324⟩,⟨(R u1 Z424 1),Z1271,Z2283,Z3902⟩,⟨(R (R Z666 u79 79) u109 109),Z1432,Z2664,(R Z3980 u79 79)⟩,⟨Z926,Z1754,(R (R Z2910 u119 119) u128 128),Z4062⟩⟩,⟨⟨Z184,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3517⟩,⟨Z519,(R u82 Z1323 82),Z2348,Z3923⟩,⟨(R u7 Z729 7),(R u94 Z1478 94),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4003⟩,⟨Z965,(R u98 Z1828 98),Z2968,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),Z1213,(R u98 Z2157 98),Z3649⟩,⟨Z584,Z1381,Z2512,Z3942⟩,⟨Z791,(R u94 Z1540 94),Z2768,(R Z4023 u107 107)⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),Z3007,(R Z4125 u109 109)⟩⟩,⟨⟨Z353,Z1233,Z2227,Z3774⟩,⟨Z620,Z1406,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3961 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2859,Z4042⟩,⟨Z1059,Z1955,(R (R Z3122 u123 123) u128 128),Z4145⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 (R u82 Z1119 82) 94),Z2056,Z3385⟩,⟨(R u65 Z443 65),Z1280,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3909 u112 112)⟩,⟨(R (R Z695 u30 30) u142 142),Z1438,Z2679,Z3984⟩,⟨Z938,(R u103 Z1778 103),Z2922,(R Z4068 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),Z1184,(R u34 Z2122 34),Z3559⟩,⟨Z529,(R u82 Z1334 82),(R (R Z2377 u109 109) u112 112),(R Z3929 u107 107)⟩,⟨Z778,(R (R Z1499 u95 95) u125 125),Z2733,Z4008⟩,⟨Z970,(R u98 Z1839 98),Z2978,Z4099⟩⟩,⟨⟨Z276,Z1217,(R u98 Z2163 98),Z3670⟩,⟨Z597,(R (R Z1392 u95 95) u123 123),(R (R Z2538 u97 97) u114 114),Z3946⟩,⟨Z796,(R u94 Z1546 94),Z2781,Z4028⟩,⟨Z1025,(R u34 Z1917 34),Z3086,(R Z4130 u109 109)⟩⟩,⟨⟨(R Z400 u71 71),Z1239,Z2231,Z3823⟩,⟨Z628,Z1413,Z2636,(R Z3965 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1657 u95 95) u128 128),Z2878,Z4047⟩,⟨Z1069,(R u111 (R u103 Z1995 103) 111),(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1130,Z2067,Z3449⟩,⟨(R u65 Z450 65),Z1288,Z2332,Z3915⟩,⟨Z704,Z1442,Z2690,Z3988⟩,⟨Z951,(R u34 Z1800 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4073⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1192,(R u34 Z2132 34),Z3613⟩,⟨Z534,Z1355,Z2453,Z3934⟩,⟨Z782,(R u94 Z1530 94),(R (R Z2748 u119 119) u125 125),Z4013⟩,⟨(R u82 Z997 82),Z1852,Z2992,(R Z4116 u107 107)⟩⟩,⟨⟨Z288,Z1225,Z2185,Z3706⟩,⟨Z612,Z1397,(R u34 (R u18 Z2560 18) 34),(R Z3952 u112 112)⟩,⟨Z817,(R u94 Z1550 94),Z2788,Z4032⟩,⟨Z1043,(R u98 Z1936 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩⟩,⟨⟨(R Z404 u71 71),Z1251,Z2242,Z3866⟩,⟨Z633,Z1423,(R (R Z2646 u119 119) u123 123),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4051⟩,⟨Z1076,Z2026,(R u94 Z3221 94),Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
