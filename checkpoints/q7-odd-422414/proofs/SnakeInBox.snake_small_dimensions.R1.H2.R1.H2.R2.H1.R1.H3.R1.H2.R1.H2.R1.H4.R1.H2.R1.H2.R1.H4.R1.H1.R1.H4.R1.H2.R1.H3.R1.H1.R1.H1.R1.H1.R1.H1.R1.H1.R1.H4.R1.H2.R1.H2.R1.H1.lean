import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 103366643826842) (lf 16980517101) (lf 141838208024582)) (node (lf 117108525703317) (lf 14698520779) (lf 136905641238745) (lf 117108525703317)) (node (lf 864779649611399312) (lf 16443482325) (lf 3408215) (lf 864779649611399312)) (node (lf 133602810945683) (lf 8265136760400524181660) (lf 126456051843126) (lf 133602810945683))) (node (node (lf 110511187435657) (lf 103916399599773) (lf 7583965233) (lf 110511187435657)) (node (lf 7969714099905612644488) (lf 14966989003) (lf 139104597278908) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 66526963769369) (lf 3309923) (lf 15503646887)) (node (lf 12685058197) (lf 1013431976714764496) (lf 126458467762266) (lf 12685058197))) (node (node (lf 86321394720907) (lf 1441187618644951072) (lf 1108019665061036242) (lf 86321394720907)) (node (lf 837755303000948874) (lf 14027432081) (lf 3260709) (lf 837755303000948874)) (node (lf 11611234443) (lf 122610379350227) (lf 3441021) (lf 11611234443)) (node (lf 1107986125593821334) (lf 135805190037671) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1812127763) (lf 15503777927) (lf 1135043461982863540) (lf 1812127763)) (node (lf 53328528777233) (lf 133605361361107) (lf 3522875) (lf 53328528777233)) (node (lf 15906349229) (lf 123709890978005) (lf 105563585773596) (lf 15906349229)) (node (lf 136901614297241) (lf 136904835915945) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 9799024774) (lf 35738222026781) (lf 16980484269) (lf 9799024774)) (node (lf 1677910023) (lf 14698504331) (lf 1121531563521933496) (lf 1677910023)) (node (lf 160532187676712) (lf 188022394601542) (lf 3359067) (lf 160532187676712)) (node (lf 133603213598867) (lf 1843423) (lf 119859250413626) (lf 133603213598867))) (node (node (lf 2885787659) (lf 139101174472885) (lf 16175169768) (lf 2885787659)) (node (lf 7969822190145161560200) (lf 13624729743) (lf 3162371) (lf 7969822190145161560200)) (node (lf 3288670247) (lf 136903762026649) (lf 3391859) (lf 3288670247)) (node (lf 1499191) (lf 1859683) (lf 126458870415456) (lf 1499191))) (node (node (lf 9731956875) (lf 106115490054304) (lf 2007157) (lf 9731956875)) (node (lf 51129237069845) (lf 16175079633) (lf 3309867) (lf 51129237069845)) (node (lf 12550758539) (lf 999920078253801626) (lf 1179664) (lf 12550758539)) (node (lf 66524279136281) (lf 1108013067185963174) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 10403111059) (lf 14564270279) (lf 16712130803) (lf 10403111059)) (node (lf 53330676293657) (lf 119860996235410) (lf 3408193) (lf 53330676293657)) (node (lf 1392782) (lf 139103053766869) (lf 138548935098396) (lf 1392782)) (node (lf 106115288604825) (lf 1117020816129196200) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 10134610055) (lf 68723839311901) (lf 1135039063399170220) (lf 10134610055)) (node (lf 100615582834823) (lf 14832738507) (lf 2072701) (lf 100615582834823)) (node (lf 12081004712) (lf 1777753) (lf 3539291) (lf 12081004712)) (node (lf 4094074931) (lf 1585320401323098192) (lf 133053390143546) (lf 4094074931))) (node (node (lf 10403045515) (lf 139100905971869) (lf 1990771) (lf 10403045515)) (node (lf 50031738724379) (lf 114362766901390) (lf 3449251) (lf 50031738724379)) (node (lf 11342766217) (lf 136903761928345) (lf 3408249) (lf 11342766217)) (node (lf 101717107957927) (lf 1892455) (lf 138553498501216) (lf 101717107957927))) (node (node (lf 1171595) (lf 178126521466952) (lf 136905641320661) (lf 1171595)) (node (lf 103914654638235) (lf 123709085556881) (lf 3408183) (lf 103914654638235)) (node (lf 3288703019) (lf 53332555817045) (lf 105563317338136) (lf 3288703019)) (node (lf 106115288719541) (lf 1908841) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 14161240211) (lf 15638077641) (lf 16577880247) (lf 14161240211)) (node (lf 123705863938201) (lf 6241853525) (lf 3547567) (lf 123705863938201)) (node (lf 1466419) (lf 139103053766813) (lf 1785946) (lf 1466419)) (node (lf 9150418326558640242840) (lf 15906463915) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 13356032135) (lf 106115557187741) (lf 7584194641) (lf 13356032135)) (node (lf 84628054252200188107210772) (lf 15906513101) (lf 1711436585126035516) (lf 84628054252200188107210772)) (node (lf 11342766215) (lf 8120967257) (lf 3440993) (lf 11342766215)) (node (lf 16443154611) (lf 123710025212121) (lf 131954281152576) (lf 16443154611))) (node (node (lf 13624369291) (lf 9298023808193998979228) (lf 1666395641519685682) (lf 13624369291)) (node (lf 120407060603027) (lf 1712209) (lf 3490073) (lf 120407060603027)) (node (lf 1044936279962468488) (lf 1558296054712647754) (lf 3187075) (lf 1044936279962468488)) (node (lf 828762948696850582) (lf 6912794663) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 936836693155233932) (lf 14228750536) (lf 134706483601589) (lf 936836693155233932)) (node (lf 1318945) (lf 132505178546321) (lf 3359035) (lf 1318945)) (node (lf 7315267629) (lf 68725718605853) (lf 136349643374616) (lf 7315267629)) (node (lf 106115288719513) (lf 136905372803303) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 86321931657363) (lf 1663051) (lf 1693419988130267224) (lf 86321931657363)) (node (lf 106113677861009) (lf 14295916693) (lf 3342663) (lf 106113677861009)) (node (lf 100617462112403) (lf 123709890863261) (lf 1982578) (lf 100617462112403)) (node (lf 1414163272302936090) (lf 129757540335786) (lf 1414163272302936090) (lf 1414163272302936090))))) (node (node (node (node (lf 1138823) (lf 103366643761306) (lf 16175177933) (lf 1138823)) (node (lf 954862087519248530) (lf 1794251) (lf 136905641238713) (lf 954862087519248530)) (node (lf 1008894837687255184) (lf 14832803989) (lf 3424599) (lf 1008894837687255184)) (node (lf 102816619585683) (lf 9298154428528259072156) (lf 131953610063926) (lf 102816619585683))) (node (node (lf 900803498022609030) (lf 139100906021037) (lf 62129722695729) (lf 900803498022609030)) (node (lf 7969822190145161576596) (lf 14027415695) (lf 139104060407996) (lf 7969822190145161576596)) (node (lf 15503515783) (lf 66526426767385) (lf 3309933) (lf 15503515783)) (node (lf 16443220149) (lf 1013431976714764448) (lf 131956025983066) (lf 16443220149))) (node (node (lf 112710479126669) (lf 106115557171361) (lf 1108019665061036210) (lf 112710479126669)) (node (lf 981870491076804746) (lf 15101206729) (lf 3309861) (lf 981870491076804746)) (node (lf 1417387) (lf 122610245066955) (lf 3506557) (lf 1417387)) (node (lf 1515577) (lf 127008828350631) (lf 1515577) (lf 1515577))) (node (node (lf 10134659219) (lf 126457260597382) (lf 1117027414004367540) (lf 10134659219)) (node (lf 53330676293661) (lf 133604958691475) (lf 3277117) (lf 53330676293661)) (node (lf 15906218125) (lf 123709890977997) (lf 119857237147676) (lf 15906218125)) (node (lf 106115288703129) (lf 136905372803273) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 2617319431) (lf 68723839311931) (lf 15906480301) (lf 2617319431)) (node (lf 3691192343) (lf 1679437) (lf 1121531563521802424) (lf 3691192343)) (node (lf 1417385) (lf 188022394601494) (lf 3391835) (lf 1417385)) (node (lf 837769598330101906) (lf 1827035) (lf 123157785346106) (lf 837769598330101906))) (node (node (lf 2885902347) (lf 106115557073053) (lf 132506990739664) (lf 2885902347)) (node (lf 1269787) (lf 14966939791) (lf 3187075) (lf 1269787)) (node (lf 3825606697) (lf 136904298930377) (lf 3424627) (lf 3825606697)) (node (lf 1396146674501828646) (lf 23757373539) (lf 131956428636256) (lf 1396146674501828646))) (node (node (lf 9731956871) (lf 12953551008) (lf 68727597867123) (lf 9731956871)) (node (lf 51131384569877) (lf 15101206673) (lf 3326251) (lf 51131384569877)) (node (lf 1532075) (lf 990912328639266970) (lf 1245208) (lf 1532075)) (node (lf 66524816023605) (lf 1044962122311188646) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 12013723795) (lf 15638012103) (lf 16712130791) (lf 12013723795)) (node (lf 53330676293649) (lf 133055135768722) (lf 3440961) (lf 53330676293649)) (node (lf 1360014) (lf 121510733455517) (lf 1490998) (lf 1360014)) (node (lf 136902151184553) (lf 1117024664621220008) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 11208351879) (lf 95509714816837451367415836) (lf 925799) (lf 11208351879)) (node (lf 83573018345606) (lf 15906480331) (lf 1711436585663037532) (lf 83573018345606)) (node (lf 1368103) (lf 6510288981) (lf 3318163) (lf 1368103)) (node (lf 7852204085) (lf 1585320401323098144) (lf 138550948364346) (lf 7852204085))) (node (node (lf 11476787339) (lf 139100905906333) (lf 64329148424243) (lf 11476787339)) (node (lf 50031738707987) (lf 122059750981774) (lf 3514795) (lf 50031738707987)) (node (lf 15637749927) (lf 1008925627771322520) (lf 3424633) (lf 15637749927)) (node (lf 101717107957911) (lf 7047274567) (lf 138553901154406) (lf 101717107957911))) (node (node (lf 1171591) (lf 1679561) (lf 136905641320629) (lf 1171591)) (node (lf 8117288054694580748428) (lf 132505178579089) (lf 3424567) (lf 8117288054694580748428)) (node (lf 3020251149) (lf 53332555817037) (lf 119856968712216) (lf 3020251149)) (node (lf 101717107974297) (lf 66527500755017) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 14161436819) (lf 14027399305) (lf 16577781943) (lf 14161436819)) (node (lf 106113677893777) (lf 14564368595) (lf 3178821) (lf 106113677893777)) (node (lf 63225878470707) (lf 139103322218709) (lf 1835104) (lf 63225878470707)) (node (lf 1531963) (lf 15839543498) (lf 1531963) (lf 1531963)))) (node (node (node (lf 7305658333200028598407) (lf 139101174472891) (lf 7584194609) (lf 7305658333200028598407)) (node (lf 84628054252200188107210760) (lf 15906611405) (lf 139104664527037) (lf 84628054252200188107210760)) (node (lf 15503532199) (lf 6510288921) (lf 3490145) (lf 15503532199)) (node (lf 12685090997) (lf 123710025212065) (lf 133053792796736) (lf 12685090997))) (node (node (lf 13624500363) (lf 1441187618913452080) (lf 1666395090623021106) (lf 13624500363)) (node (lf 102814874558603) (lf 62128917192721) (lf 3522841) (lf 102814874558603)) (node (lf 1400875) (lf 1558296054712647706) (lf 3375485) (lf 1400875)) (node (lf 1107986675685277862) (lf 128108608643239) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 936836693155233928) (lf 1630279) (lf 139104933028053) (lf 936836693155233928)) (node (lf 35736342732825) (lf 132506252353681) (lf 3391803) (lf 35736342732825)) (node (lf 12684992683) (lf 68725987057749) (lf 138548666662936) (lf 12684992683)) (node (lf 136902151184567) (lf 132506789404873) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 99516071190675) (lf 181424519471114) (lf 1693419988130267192) (lf 99516071190675)) (node (lf 123705863905425) (lf 14832836821) (lf 3162443) (lf 123705863905425)) (node (lf 133602945179827) (lf 139103322218653) (lf 2031736) (lf 133602945179827)) (node (lf 1414162721943142426) (lf 15168258218) (lf 1414162721943142426) (lf 1414162721943142426))))) (node (node (node (node (lf 1204359) (lf 102816283967642) (lf 16175177901) (lf 1204359)) (node (lf 1237015) (lf 14698504331) (lf 136905641107641) (lf 1237015)) (node (lf 1008911880453062800) (lf 16443416725) (lf 3490135) (lf 1008911880453062800)) (node (lf 133603213631667) (lf 9298167940976408625308) (lf 136351656640566) (lf 133603213631667))) (node (node (lf 900812294115631238) (lf 139100906021021) (lf 132507057856721) (lf 900812294115631238)) (node (lf 7969822186296669536392) (lf 14966988999) (lf 2023647) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 136904298930389) (lf 3285391) (lf 127005875298439)) (node (lf 16443154581) (lf 1013431976714698912) (lf 133055537627226) (lf 16443154581))) (node (node (lf 918828891648401546) (lf 106115490054304) (lf 1108019665060905138) (lf 918828891648401546)) (node (lf 981886983818403986) (lf 16174948553) (lf 3162407) (lf 981886983818403986)) (node (lf 12550774955) (lf 122610245066907) (lf 3539325) (lf 12550774955)) (node (lf 35737953558553) (lf 135805189808295) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403094675) (lf 5436416009) (lf 1135041812513849524) (lf 10403094675)) (node (lf 35736342700049) (lf 133605361344659) (lf 3350935) (lf 35736342700049)) (node (lf 11476983951) (lf 139103322218715) (lf 123155772080156) (lf 11476983951)) (node (lf 136902151184565) (lf 136905372803241) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 2617434119) (lf 68723570860061) (lf 139104396091597) (lf 2617434119)) (node (lf 3691175943) (lf 5436448843) (lf 1121531562716496056) (lf 3691175943)) (node (lf 1482921) (lf 188022394503190) (lf 3440987) (lf 1482921)) (node (lf 1089971177462849682) (lf 1843297) (lf 126456320278586) (lf 1089971177462849682))) (node (node (lf 5033385995) (lf 139101174472877) (lf 16175169744) (lf 5033385995)) (node (lf 32437539397651) (lf 14966907023) (lf 3293443) (lf 32437539397651)) (node (lf 7046766601) (lf 123709622395033) (lf 3506547) (lf 7046766601)) (node (lf 1396146674501828630) (lf 16309346531) (lf 133055940280416) (lf 1396146674501828630))) (node (node (lf 9731956871) (lf 12953518240) (lf 68727597867061) (lf 9731956871)) (node (lf 85837127663781805736280084) (lf 16174948497) (lf 3162419) (lf 85837127663781805736280084)) (node (lf 1400971) (lf 999919527894007962) (lf 100065759117336) (lf 1400971)) (node (lf 66524816023593) (lf 1108013067185733798) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 14161207443) (lf 13490512009) (lf 16712130743) (lf 14161207443)) (node (lf 88521223381137) (lf 133055538421906) (lf 3506497) (lf 88521223381137)) (node (lf 11409866894) (lf 139103053766861) (lf 1523770) (lf 11409866894)) (node (lf 136902151184537) (lf 15906660555) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 13355835527) (lf 106115557187765) (lf 1974385) (lf 13355835527)) (node (lf 100065692762246) (lf 13758980237) (lf 1711436585663037500) (lf 100065692762246)) (node (lf 1324114368224616454) (lf 8120901717) (lf 3375457) (lf 1324114368224616454)) (node (lf 12416622771) (lf 1585320401323032608) (lf 119859653066816) (lf 12416622771))) (node (node (lf 13624270987) (lf 9298023808194401697964) (lf 1666395641519816786) (lf 13624270987)) (node (lf 50031738707979) (lf 122059750949006) (lf 3547567) (lf 50031738707979)) (node (lf 15637881001) (lf 1117012018828214424) (lf 3449251) (lf 15637881001)) (node (lf 135802102669491) (lf 7047274535) (lf 138554572243056) (lf 135802102669491))) (node (node (lf 720655664502898824) (lf 1745097) (lf 139104664576213) (lf 720655664502898824)) (node (lf 8117414157133615939732) (lf 132506252353737) (lf 3506487) (lf 8117414157133615939732)) (node (lf 7315234859) (lf 68725987057755) (lf 123155503644696) (lf 7315234859)) (node (lf 136901614297269) (lf 66527500754985) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 7748434236364146507923) (lf 15638143177) (lf 1117028513516142774) (lf 7748434236364146507923)) (node (lf 123705863938193) (lf 14832804051) (lf 3293509) (lf 123705863938193)) (node (lf 11289920813158069854226) (lf 123709890928797) (lf 1884262) (lf 11289920813158069854226)) (node (lf 1414163272303001642) (lf 15839543466) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 84122371432583) (lf 103916399665309) (lf 7584161873) (lf 84122371432583)) (node (lf 119307817394327) (lf 15906480269) (lf 139104597410012) (lf 119307817394327)) (node (lf 127005875314855) (lf 8120901705) (lf 3514795) (lf 127005875314855)) (node (lf 12416622741) (lf 123709890896033) (lf 138551351017536) (lf 12416622741))) (node (node (lf 7453250302387237781643) (lf 1441187618913452064) (lf 134706483716275) (lf 7453250302387237781643)) (node (lf 120409073868947) (lf 15101206733) (lf 3391773) (lf 120409073868947)) (node (lf 163830185680906) (lf 1558296054712582170) (lf 3391869) (lf 163830185680906)) (node (lf 1107986675685277846) (lf 135805324288199) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 936836693155217544) (lf 1468229558448218118) (lf 139104933028021) (lf 936836693155217544)) (node (lf 53328528777241) (lf 1728595) (lf 3440955) (lf 53328528777241)) (node (lf 11611234445) (lf 68725987057741) (lf 1277980) (lf 11611234445)) (node (lf 101717107875993) (lf 132506789404841) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 117108257235091) (lf 14698520779) (lf 1693419988130136120) (lf 117108257235091)) (node (lf 123708011454617) (lf 16443449557) (lf 3342667) (lf 123708011454617)) (node (lf 102816485367955) (lf 139103053717661) (lf 2064508) (lf 102816485367955)) (node (lf 103916399648939) (lf 1941613) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1204363) (lf 1548349) (lf 16980484301) (lf 1204363)) (node (lf 1677910035) (lf 1663115) (lf 1121531563521933528) (lf 1677910035)) (node (lf 368681) (lf 5973368855) (lf 3539287) (lf 368681)) (node (lf 133602945163411) (lf 15101321435) (lf 105565599039546) (lf 133602945163411))) (node (node (lf 900812294652502150) (lf 106115557138589) (lf 132506990739664) (lf 900812294652502150)) (node (lf 7969822190145161576584) (lf 14966988943) (lf 2015454) (lf 7969822190145161576584)) (node (lf 1035927981128999046) (lf 123709622493337) (lf 3359091) (lf 1035927981128999046)) (node (lf 9002857885867424759956) (lf 1013431976446263456) (lf 138553095848026) (lf 9002857885867424759956))) (node (node (lf 918828892453707914) (lf 12953551032) (lf 1108019114164240562) (lf 918828892453707914)) (node (lf 981886983818403978) (lf 14027399313) (lf 3309863) (lf 981886983818403978)) (node (lf 11611234443) (lf 999920078253867210) (lf 3383707) (lf 11611234443)) (node (lf 66524816023607) (lf 1108013067185963206) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 14161191059) (lf 14027399367) (lf 1135043461982617780) (lf 14161191059)) (node (lf 53328528744465) (lf 133055538430163) (lf 3375425) (lf 53328528744465)) (node (lf 1392806) (lf 123709890977949) (lf 133051376877596) (lf 1392806)) (node (lf 136901614280857) (lf 1080992019110232232) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 4764917767) (lf 68723839311925) (lf 139104396091565) (lf 4764917767)) (node (lf 100615582834835) (lf 7315628109) (lf 1121530463204868280) (lf 100615582834835)) (node (lf 1482925) (lf 188021991850006) (lf 3490139) (lf 1482925)) (node (lf 1089973376486105234) (lf 53332555800609) (lf 131953878499386) (lf 1089973376486105234))) (node (node (lf 9597722763) (lf 139101174472861) (lf 16175136976) (lf 9597722763)) (node (lf 32437539397643) (lf 122059750981830) (lf 3326211) (lf 32437539397643)) (node (lf 12416524455) (lf 136904298930329) (lf 3375481) (lf 12416524455)) (node (lf 1396146674501730326) (lf 16242229475) (lf 136354475212896) (lf 1396146674501730326))) (node (node (lf 1187983) (lf 630857) (lf 139104933028083) (lf 1187983)) (node (lf 85837127663781805736280076) (lf 132506252353741) (lf 3359031) (lf 85837127663781805736280076)) (node (lf 12550758539) (lf 1810525) (lf 102264782405656) (lf 12550758539)) (node (lf 66524816023577) (lf 1108012517094375590) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 12013756563) (lf 14564335817) (lf 16577880295) (lf 12013756563)) (node (lf 106113677893785) (lf 1744981) (lf 3522881) (lf 106113677893785)) (node (lf 62126769446929) (lf 121510733389981) (lf 1572928) (lf 62126769446929)) (node (lf 136901614182553) (lf 15906660523) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 11208417415) (lf 106115557187757) (lf 7584194665) (lf 11208417415)) (node (lf 1253401) (lf 14832771277) (lf 1711436585662906428) (lf 1253401)) (node (lf 12282306727) (lf 6510288969) (lf 3408225) (lf 12282306727)) (node (lf 12685058227) (lf 1585320401054597152) (lf 126456722931776) (lf 12685058227))) (node (node (lf 11476885643) (lf 9298010295745849426076) (lf 1666395641519816754) (lf 11476885643)) (node (lf 102814874558611) (lf 122059348295822) (lf 3383707) (lf 102814874558611)) (node (lf 15637749897) (lf 1794139) (lf 3539321) (lf 15637749897)) (node (lf 100617327796375) (lf 6913024071) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 936828446616682632) (lf 1745101) (lf 139104664576181) (lf 936828446616682632)) (node (lf 8117414155484147122316) (lf 123709085524113) (lf 3522871) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 53332555816989) (lf 131951596797976) (lf 4094042157)) (node (lf 106115288719529) (lf 66528037642313) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1220629) (lf 14564270217) (lf 2039929) (lf 1220629)) (node (lf 123708011454621) (lf 16443416787) (lf 3293511) (lf 123708011454621)) (node (lf 102816619602099) (lf 139103322218701) (lf 1966192) (lf 102816619602099)) (node (lf 1414163272303001626) (lf 15839346858) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 92919001391241) (lf 139100906021045) (lf 7584161841) (lf 92919001391241)) (node (lf 6789122479188201341064) (lf 14027415751) (lf 139104597409980) (lf 6789122479188201341064)) (node (lf 12282290311) (lf 8120901657) (lf 3539297) (lf 12282290311)) (node (lf 16443187381) (lf 123709622460577) (lf 123159932829786) (lf 16443187381))) (node (node (lf 42333143965709) (lf 1441187618913386528) (lf 134706483585203) (lf 42333143965709)) (node (lf 120409073868939) (lf 16174948557) (lf 3178789) (lf 120409073868939)) (node (lf 12550774955) (lf 1558295504352788506) (lf 3416479) (lf 12550774955)) (node (lf 1107986675685179542) (lf 128108608413863) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 1204243) (lf 15503794375) (lf 136905641074869) (lf 1204243)) (node (lf 35736342732817) (lf 7718264915) (lf 3506491) (lf 35736342732817)) (node (lf 15906218155) (lf 68725987057693) (lf 102265050841116) (lf 15906218155)) (node (lf 136901614297257) (lf 136904835915977) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 99516339658901) (lf 1679563) (lf 1693419987324829752) (lf 99516339658901)) (node (lf 123708011454609) (lf 14564368533) (lf 3359063) (lf 123708011454609)) (node (lf 133603213615283) (lf 139103053652125) (lf 102266795671606) (lf 133603213615283)) (node (lf 103366643826858) (lf 1639371844329504812) (lf 103366643826858) (lf 103366643826858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaca2dbc26f04b1 0x13ba2dcc2b704ce 0x14d429944ef896a 0xf1a2dec4eb0b77) (w 0x14d428c45bf875a 0xe5c2e1c5330b83 0x151c29745c588fa 0x13662a384d88b8f)) (q (w 0xaec2a445c98a2a 0x144c26145cb8aee 0x130e128810909ea 0xd1a2e3c5c7099d) (w 0x4cc1f545cd8506 0xb0416382588b9f 0x24408f81be8583 0x174e0c281fe8ba3))) (q (q (w 0x222eac14b0ad9 0x14e426645d78312 0x5d60848175097e 0xfa2266c1c70355) (w 0x8ea2ecc26b077e 0xafc12c45db8416 0xd41fb45dd84ce 0x6540c545df82d2)) (q (w 0x178e26c84e68bc3 0x10a22f2c401084d 0x10041f945e787b2 0x14f429f85168bd3) (w 0x17b616483a68bd7 0x14ea2f7c0f10ae5 0x147428d45f1896e 0xe542fac4ed0be7)))) (q (q (q (w 0x17e616a83a68bef 0x13a2269c4b109a5 0x14222fdc53d0a7e 0x17fe28a85fd8a8e) (w 0x136a300c4b309bd 0x180428744db8a7e 0x2dc05d80088c03 0x18162fe853a8c07)) (q (w 0xdcc303c2c304b1 0x18261d183a706ee 0xe92303c3630c0d 0xc9c12c8377057a) (w 0x182e1c48609065a 0xdce1bb837304b1 0x59a1bbc22d0495 0x17d411f460d8242))) (q (q (w 0x31c00380c48c1f 0x31e15e8258818b 0x11f2267c547099d 0x12cc26a46118b7a) (w 0x184e29a85028967 0x14bc27fc54709fd 0x185e09081c08c2b 0x14521b6c36d04b1)) (q (w 0x14fc29e461989fe 0x186e09981108a7b 0x129a279c4f304a1 0x85c123461d88e2) (w 0x1234229861a8c3f 0x52c0b3461b8916 0x188e0a583f68c43 0xfd2312c4db09a1))))) (q (q (q (q (w 0xe242534627875a 0x18ae29f850a8c53 0xb7c19d462d8a02 0x18c6206842c8c5f) (w 0x5b2319c0fd0499 0x8242b446358242 0x57c0b346378416 0x1440a481688c73)) (q (w 0x17762ee842e8c77 0x10b4214827107d1 0x18fe08b816a8c7b 0x19061378275085d) (w 0x15942d883590b3d 0x56c0b083f68acb 0x190e13082b48b63 0x149a295c5350a55))) (q (q (w 0x151e27385358a8e 0x191624b85fb0479 0x14a4323c53f09a1 0x149e2f885268c93) (w 0x14cc24b84b10a81 0x14ce29e85308963 0x11f22f8c47b0926 0x112c2bd464b8642)) (q (w 0x14a629f85288c9b 0x9217fc2ff0105 0x19342be464f84ee 0x12ac25480008c9b) (w 0x12ae13382628953 0x19460d785c708fd 0x12ae15b84ab0565 0x15621c2c2f50709)))) (q (q (q (w 0x91a329c1c5038e 0x42c0868655846e 0x15fe0e2857e8caf 0x138232cc2c504b1) (w 0x112c24b44b5896a 0x192e0e4864a89c3 0xfea32dc4d90a75 0xada32ec0370072)) (q (w 0xd41fd465f8506 0x52c0b440358066 0x112410384a08cc3 0x189631281aa8cc7) (w 0x15ba332c4010939 0x11a41d74667838e 0xda41b6466988d6 0x128c0d1849c86db))) (q (q (w 0x19b60ad81688cd7 0x7da337c03702d9 0x75c123467182e6 0x19d618084a28ce7) (w 0x181a27dc53909f5 0xe8c1d3860786c2 0x19e616483a08cef 0x4e233dc3d108fd)) (q (w 0xf1a136c26d04d6 0xd8c12c467d84be 0x1a0617d82588cff 0x10b2341c363068d) (w 0xcac12c46858592 0x142e323850a8657 0x1192323c3fd0859 0x1a1e243848d033e)))))) (q (q (q (q (q (w 0x11f233fc3610cfd 0x4d41f34689863e 0x5b2345c4870916 0xb0c063468d829a) (w 0xb0e16482ae818f 0x1a3e126819b0495 0x12de25b853b0931 0x812348c2d504b1)) (q (w 0x9bc1d14693830a 0xbf424e4695874a 0x9b613682628d2f 0x1102307c60f0725) (w 0xa0c15746998602 0x1a761b284a08d37 0x1a7e24381350915 0x6f2350c3c3075d))) (q (q (w 0x142c0d646a382f2 0x142e16f81730676 0x8f2352c2110479 0x12dc28446118c22) (w 0xe2416144b78672 0x14261ec842e8587 0x1a9e1868619072d 0x1222354c0ef0491)) (q (w 0xc9c12c46ab88d6 0xf4421746ad865a 0x1ac60e7847f0d5f 0x1a42195c3250655) (w 0x68c0ff42cf859e 0x17fc1c946918332 0x147429646b38676 0x13f235ac50f086a)))) (q (q (q (w 0x413d84af09ca 0x9fc20383f28d6f 0x12ce25985048d73 0x140e28185c10725) (w 0x1aa22e0c14f0d25 0x3f430546938432 0x1aee23484a68d53 0x141235ec5eb0925)) (q (w 0x8c09c45058a3a 0x147c27786a48047 0x135e27884d68273 0x1afe1598015055d) (w 0x7da360c1e10915 0x4d412646c3841a 0xdcc25046c5885e 0x14742a184988d8f))) (q (q (w 0x1afc131451b8a36 0x98c1584543855e 0x1b2e18883a08d93 0x1b3628c86130615) (w 0xfea367c06d0379 0x4741e446d184f2 0x5ec22146d387c2 0x173c1e746d588a6)) (q (w 0xf6424345cf878e 0x1b6613f85428daf 0xf9a341c2810d05 0x5ec22246db8266) (w 0x13d412846dd88a6 0x111c0cc846684a3 0x170c23c44f58882 0x1b861c584a68dbf))))) (q (q (q (q (w 0xe4a287c51d0a1d 0x16f411e41398272 0x91a372c47f0dc7 0xbec1d346e7840e) (w 0xe1c25346e9874a 0x19e61c486788dd7 0x109a376c46f094d 0x5c0dd46ef87b2)) (q (w 0x76c24546f1837a 0x1b5e23586d68de7 0x1732369c46d0da5 0xe2430445cd8716) (w 0x186e234861a8c13 0x2256c4ad0001 0x12fc0844001895e 0x4262608108895f))) (q (q (w 0x12e225ec53f0979 0x13c425d44b98a3a 0x12fe29c84c48977 0x13da084c5250211) (w 0x144c25644c18a26 0x9462898250895b 0x2262c4e50995 0x4cc2ec400189ca)) (q (w 0x139605886c28997 0x10b2278c2090479 0x1cc22144f78536 0xf54261451385d2) (w 0x185418543d387a6 0xbd434c43d588fa 0x110c17b84468987 0x1264302833c8a3b)))) (q (q (q (w 0x149610683590162 0x6fa29cc22b0495 0x16f423f4125824a 0xb74222453f8482) (w 0x1b9a2ecc1710b7b 0x81c12546058386 0xf5604583d48d33 0xe24361c46b094d)) (q (w 0x1394219833a8dcf 0x57c2084433892e 0xfcc37bc3fb0deb 0x1bee045830a8df3) (w 0xf5237ec0130011 0x12c423e43d58392 0x112c1ac82110963 0x8f4331847c8dff))) (q (q (w 0x141c27f84ef0a5e 0x1c0623984a68cc7 0x9461ff82510a45 0x2921ffc3b70869) (w 0x85c1254523804a 0x1c1622d849c8e07 0x10ca37cc2830df1 0x128a219c3590162)) (q (w 0x1ad419c47078346 0x1c261cc84a68d6b 0x10b2385c29107e5 0xdfc12c470d852e) (w 0xbec34b470f86fa 0x1c46074823c8d2f 0x109a389c22f0495 0x10a238ac26b04ce))))))) (q (q (q (q (q (q (w 0x13d2138c42d04e2 0xfca38bc46f075a 0x115c2214719875a 0x100c14083f28e37) (w 0x1c7e2f583928e3b 0x17d41c94721892e 0x9ac1e44723847a 0x1b341c94725879e)) (q (w 0x80c0cb818c8d9b 0x9d42f24727840a 0x2ec10145e584de 0x1c417540bb829e) (w 0xa04341814f8692 0xbae1c3825706c6 0x16fa341c2cf0749 0x51420845bf88de))) (q (q (w 0x962394c3fb07e6 0x1bd21b5c36f06d6 0xdbe1f983fb0536 0xe5237ac1db048d) (w 0x6540c7472b8a36 0xfca0e0c1c1037e 0xf7c1e3472d8806 0xcc419482588e5f)) (q (w 0x1b5c18086868e63 0x16da399c3d908d6 0xd1a2dbc2fb052e 0x16c4251414f829e) (w 0x7b424647358812 0x1ce6105823c8e6f 0x128239dc20b047d 0x63239ec45d043e)))) (q (q (q (w 0x6360ff820300de 0x128a39fc1d50915 0x1d0e20487418466 0x1d1620083e50851) (w 0x1d1e1f3810d08c9 0x1cfa307c20b0c1d 0x49239fc46908a6 0xa5c12c41258122)) (q (w 0x6160c282008e93 0x1d2e229817f0889 0x127a3a6c469090d 0x144c220474f881e) (w 0x10ce10684328a27 0x1be41b78257029d 0x1d4620182588df3 0x1d4e15782690a85))) (q (q (w 0x9723aac2f30b99 0x435b84f9049e 0xcec007802d00c2 0x618583090672) (w 0x18627984fb04f5 0x1732127c409093d 0x1bea27cc30105ee 0x1c1412c44fb8636)) (q (w 0xb403046b786da 0x1be614186f88df7 0xc2c184800f04b9 0x11e420b8492801f) (w 0xb7c000425d8896 0xfec01982b28003 0xbec3aa4417850e 0x1d5612f82ae8e0b))))) (q (q (q (q (w 0x146429e85bb04b9 0x90212ec3910a2e 0x1cb23abc47f083e 0x170c1c9472d84fe) (w 0x124c29984788b87 0x112c12e8419083a 0xdb427c866484bb 0x14ce17182588833)) (q (w 0xf323acc2910d01 0xa1c159475b87a2 0x1d7e22884408ebb 0x1d8617280bd0699) (w 0x10ba32cc2bf0cb1 0x964162876387c6 0x1b6612986d88ecb 0x10042f2869704b1))) (q (q (w 0x19f61ed867c8bcb 0x20c4c1890409 0xe4c28a84ff0bfa 0x1a5e18c83968003) (w 0xe5a3b3c261056d 0x141429646df8dbe 0xf840f7848c8ed3 0x97c397476b88d6)) (q (w 0x1db616f830a8e5f 0x18423b7c2df0611 0x175c10047718896 0x1dd623786288ee7) (w 0x109a3bbc45d0941 0x142a3bcc2590536 0xaf4195450b8116 0x1df60f5848c8ef7)))) (q (q (q (w 0x1dfe24482fd08c9 0x1c823c0c46d094d 0x2c419d478386be 0x1e1e236848c8f0b) (w 0x222e7c3ad0b9d 0x183a3c4c01700da 0xd7c09c460f86aa 0x16160e785848273)) (q (w 0x1cea3c5c14b0409 0x12622fbc3550bee 0x73c391478d841a 0x64c24b47238642) (w 0x5a20c9c20f047a 0xdd412c420f809e 0x65c102478f86f2 0xe2c34d47918406))) (q (q (w 0x1e561ab86b28f27 0x1e5e17e82f30881 0x80a3ccc4030859 0xeb43cb479b8296) (w 0x1e7e02980088f3b 0xba23d0c051056d 0x5340b447a385e6 0x11bc3ce47a580a2)) (q (w 0xe461aa83908f3b 0x1a823d3c2bf0f31 0x1c41a346a18862 0x46c1e443478692) (w 0xe4c2ff83388f53 0x1eae16583a48bff 0x9223d6c1e90499 0x1ec611387af83c6)))))) (q (q (q (q (q (w 0x5aa3d9c2270491 0x9ac2a147b5809e 0x49a1dec4a5077a 0xeb437b47b78266) (w 0x46c0b346f78e32 0x80c03781fe8f73 0x78c0f481108f77 0x386070855c83c7)) (q (w 0x1d1e34387470d15 0x19423dec2c5055d 0xf1c1e783d10226 0x1efe085863c878f) (w 0x1d223e0c06b0011 0x1d261a6834905ea 0x7da3e1c121037d 0x99c3a446258c4a))) (q (q (w 0x10e2133c2b70566 0xff41fb47c582e6 0x1f260b981aa8f8f 0x560098015079d) (w 0x12c23e3c13b0f8d 0x31a258c44b0642 0x1d423e5c3a706ea 0x9ac13147518c82)) (q (w 0x1f360cb818e84d7 0x62a213c3e3084d 0xa440cb83f903fa 0xa46203849d093e) (w 0x12821a1c343094d 0xfec0fe84a70682 0x144c24485e10686 0x1cc148825904ea)))) (q (q (q (w 0x1e5c22784430882 0x88c24f429188d2 0x17840ca81110812 0x1cc148848b0d3e) (w 0x11a422784430882 0xfd414983fa8523 0x4340a5818a8527 0x1104039827507ce)) (q (w 0x96414984690886 0x62e234879704ea 0xfe21a0c4690dd5 0x7bc088840b028a) (w 0x65412982810666 0xfe41a1872887f3 0x17843cb82910682 0x1104039818b0912))) (q (q (w 0x1e5c28984690886 0xe2c289418b88d2 0x62c23487970dda 0x1c7432082588317) (w 0x11a43cb818b0a26 0xd0620283f48317 0xe4004801502d1 0xfd40b083fb0406)) (q (w 0x4440a283410d16 0x122c2f0869f032a 0x11040c5844300e6 0xd0c28943f988d2) (w 0xfec1fc82550882 0x65408885e1028a 0x1cc0c5869f0916 0x62e23484430882))))) (q (q (q (q (w 0xd2420882570a25 0xec01b836f07e6 0xd0e3dd80088077 0x5a40b380310df9) (w 0x4fc3dd813f07f3 0xfe22f0c13f0406 0x442375c2030f76 0x170c23e46ed8bc2)) (q (w 0x8140ad82008b87 0x1ca60cd81fe8dfb 0x6323e7c12f02cd 0xbd417447d18446) (w 0x118e33a84628fa7 0xfd233ac40f0f7d 0x1f5e0a187d58812 0x1182394c1950e51))) (q (q (w 0xd5c2b4446188c6 0xb3c217446386aa 0x1f6e20084288fb3 0x169a3eec3550d65) (w 0x118e231856306be 0x27a281c5030ed9 0xfea17fc0a705fe 0x11242de45638296)) (q (w 0x8543e781108b7b 0x9541c147df842e 0x118c2b247e184a6 0x1f8e3f086948acb) (w 0x9323f2c14b0f9d 0x17540ff47e783d6 0x1fae091816a8fd3 0xb5c12c4015802a)))) (q (q (q (w 0x5c0b542d185a2 0xb5e3e080178022 0x1fb625281bf0376 0xa5c1b9836d0701) (w 0xd021c0c3010e1e 0x9d436d47ef8286 0x2236dc4890916 0x19923f8c049009a)) (q (w 0x128a383c4010e0e 0x9c21c0c49f0702 0xeec0b347f3881e 0x112418c86de8feb) (w 0xda435b849d0af6 0x15cc32c82bf0572 0x1ade21483d10592 0x17f419e82790b61))) (q (q (w 0xd5c05883950a2a 0xb242b986b70ae2 0x157415c854901be 0x88c2b6856f0466) (w 0x103c3f98381045a 0x87c24f46b7859a 0x10ba36fc40108ba 0xb3c1d047f387ca)) (q (w 0x1b7c3a281108fef 0x1fe60ef87868dbf 0x66c3fdc401093d 0xe4a3fec45d091e) (w 0x8f427685f30636 0xd3c387855d0412 0x1b1c2b980e90942 0x7940f3856f0a96)))))))) (q (q (q (q (q (q (q (w 0xf8c22e81c30336 0x7dc10387fa8d8f 0x2c43c28511096a 0x1c3c2b8855d05be) (w 0x19942bc834f06da 0x11a42b5857902e6 0xf8c363848b08da 0x1d14088845d0ffa)) (q (w 0x1992288c6df0ada 0x18c412c46c78902 0xf8c36385b705f6 0x962288c7db0a22) (w 0xd542b8463185b2 0x114c08d81108d8f 0xeb423784410dbf 0x241c5803a8ff7))) (q (q (w 0xee039843f0f46 0x1fec01d86df0885 0x102c1d6829308de 0x96413f8719080e) (w 0xec221443f8f3a 0x10fc1e4403b8882 0x1c64203803b0902 0x1e7412c872d04fe)) (q (w 0x97c13083ad08de 0x10fe1f087a88077 0xeb423784530222 0x105e1c584168903) (w 0x11bc12b82990a26 0x1b7e1438719075a 0xa440bd86d30221 0x2414386df0dee)))) (q (q (q (w 0x120422186d700e6 0x9841d6846f0076 0x2413f85328077 0xec0af81470e32) (w 0x2201dc25f04c2 0xa4c143825905c6 0x9841d6803b07f6 0xf841e4403b84be)) (q (w 0x1c6420587fb0222 0x1144229825904fe 0xeb4237803b0882 0xc7437d403b84be) (w 0xc2419c833b062a 0x124c29d84ff0bfa 0x15c406b855d06b2 0x51e16e82e500e2))) (q (q (w 0xa46004841705d1 0x112423381a3028d 0xa4417280670a26 0xa64203857d09ea) (w 0x1c641fe829b053a 0x11bc12b828b04fe 0xfea0a3c57b075a 0x24148c287029a)) (q (w 0x1ea214cc3ad05c6 0x1bdc0af811107ba 0xeb4237871907f6 0x4441ee842a8613) (w 0x10ba18ac3f10fde 0xc541a0811107ba 0x58406b855c862b 0xff4208852502c6))))) (q (q (q (q (w 0x46c0b541638afa 0x58c31381430222 0x175c037856d062a 0xaa414f82870012) (w 0x11542b8830904f2 0x11042e68459060a 0x964261851d0532 0x98412f803b028e)) (q (w 0xee12d83ad08de 0x220a3c1430221 0xf520b1c2e50512 0xf6c12c4289863e) (w 0x94c37b42998806 0xa7e22b829907d6 0x110c03981230011 0x11bc22982a98882))) (q (q (w 0xaa623782a8860b 0xc141548459053d 0x4cc0af83f10222 0x16fc1d6846f079e) (w 0x35214fc14d0076 0xd3c1aa855d0bde 0x35619f83390162 0x28c2b980fd0add)) (q (w 0x11ec1888319038e 0x35428685bb08f2 0x1c42b882890a96 0x48c2ea800902c6) (w 0xb743c481bd0ad6 0x69422b84f50afa 0x11640cc81a3033e 0xc14154857b0892)))) (q (q (q (w 0xf441d6846f079e 0x9e40a6803b0b7e 0x128a06ac29f0e32 0x1adc2164163869e) (w 0x4cc06a8146834b 0x16fc1d6846f079e 0xa1c00440d58076 0xec23783cf0246)) (q (w 0xa7e1d680d507f6 0xa6408881810a39 0x11bc1e781330682 0x3541fa803b0b7e) (w 0x173a14cc29f075a 0xaa6237825508a2 0xaa427a83df04b1 0x60422081110812))) (q (q (w 0x11bc1e7813300e6 0xa4c1fa803b0b7e 0xa6414f83ad01aa 0x44420484668303) (w 0x43c22b8410853f 0x147412c83df053e 0xa4c14c81810886 0xf3c09980d507ea)) (q (w 0x11bc1d6803b0b7e 0xd841a380088077 0xadc063805100a6 0x35614183890d36) (w 0x60618c831f0aa9 0x6042ac831b0b5d 0xa66190854a8303 0x6ea14fc1d70499)))))) (q (q (q (q (q (w 0x8b412341998332 0xce01981668553 0x6fc0dd806b031d 0x59c090863c831f) (w 0xc16085815b02c2 0x5aa184c14d0bbd 0x1ab42fc40338066 0x794088431584a6)) (q (w 0xec2bc431d83d6 0x122417e8750867f 0x1da421d43d5891a 0x5aa205c2df0eda) (w 0x131427e44178266 0x1524075857288ab 0x12060a5869081d7 0x1dc0b88449034d))) (q (q (w 0x14f406681f7092e 0x1de10684bd09b6 0x33612982570665 0x15ba0d3c46b0e5d) (w 0x3bc3d8425381d6 0x131607c87ac8987 0x109a27ac46d0db9 0x11b437944fd858a)) (q (w 0x14ce0a181688a1b 0x1c8a133c38b04cd 0xe2c37c455981d2 0x70608f81c08b7f) (w 0x173e00180050181 0x99a2efc2110c89 0xefc3db45ef8506 0x8a412340198032)))) (q (q (q (w 0x91a313c1d1077f 0x744088469183a2 0x1f843fb469b83ae 0x48408b863c8d6f) (w 0x6e423887cc8da7 0x460028011037e 0xfaa1fcc03707f1 0x1522238c3c90e4a)) (q (w 0x15c207fc57301fe 0x68c24446dd8716 0x1bce02880088dbf 0x11cc3e146f780a6) (w 0x1bee10684e08df3 0x10422dcc2830b71 0x12aa208c3f50526 0x167a38cc003050e))) (q (q (w 0x1baa2cfc5ad0eda 0x103c0d245ad8296 0x1c8e03480c2834b 0xd22392c14302cd) (w 0xb24081472f870e 0x13c02b4751859a 0x85c10a811080af 0x10b415183f28f13)) (q (w 0x1ec61f784288f3b 0x1f0e20784610e9d 0x1a6e12185e10d35 0x1a6e34d87890495) (w 0x11923e6c14b07e9 0x424271446585ee 0x138e0f582468213 0x1eec10180390185))))) (q (q (q (q (w 0x1d1e18087468073 0xd323b3c0530ecd 0x36412647f78716 0x59a3fdc0e30ade) (w 0xc7c3b647fd827e 0x814018866c8fff 0x4840dd480183fe 0x149c270480388e6)) (q (w 0xcec2de84968a4f 0x20163a8842e8b7b 0x17ae1c985eb09c1 0x1ee2403c2c9085d) (w 0x7a42a548098baa 0x8642ae80dd0ff6 0x1fee10b82150222 0x2024405c4130ae9))) (q (q (w 0x4cc31048098aee 0xff415c872a8267 0x20240998429085e 0x44410381f30ff6) (w 0x15cc1af8217042a 0x8642ae821b0afa 0x1fee15183fa8267 0x20261c582830a85)) (q (w 0x1942406c1e90c65 0x19460e4831f0116 0x6fa407c1730359 0x4fc3dd4811822e) (w 0x8b411481109027 0x113c2444815848e 0x1cc4247481788d2 0x10bc15f84290936)))) (q (q (q (w 0x91c3f3822f0206 0x201240cc81507ca 0x1f9c40c80f9045e 0x2016123881507ca) (w 0x10bc24d839f091d 0xf943f388050852 0x4421cfc247102a 0xe7c0f581e5081e)) (q (w 0x205618e839e900b 0x2066089813b02cd 0xe7c21484830e9d 0xe7e4028815045a) (w 0x1f02241c0b10ab9 0x5fc38d474f8122 0x1f560a287d48e37 0x7d40fb802b0279))) (q (q (w 0x1df61f0877c8057 0x59a3e2c2df0f89 0xcd20d8c1ff0362 0x1004216480585fa) (w 0x18e60908638902b 0x1c4240dc11902d5 0x5f41004711839e 0x2076006811482fb)) (q (w 0xf261e4841708e1 0x190a238c1491001 0x12fc08a404d809a 0x12fe1aa8394822b) (w 0xd1a321c05102d1 0x47c0b548018506 0xa0c35f481f80a6 0x20861ec86aa8d7f))))))) (q (q (q (q (q (q (w 0x10fa411c32f0915 0x9fc1fb4825875a 0x20a616d842e904f 0x20ae1c482cb074d) (w 0xe5424c82b90c8d 0x14f431585bc8c8f 0x114c0f2848a8b7b 0xaee15d84be905b)) (q (w 0x1ab225fc1c50359 0x65412342bd857a 0xf743ed482f832e 0x1ede00987b69063) (w 0x1e12063c0c70741 0x1cc4246483386ae 0x206640c81f4906b 0xe8a3ecc3e30fb1))) (q (q (w 0x1992192c683064a 0xc9c16848378892 0x1f6a168c3a3074a 0xa6c12c4839826a) (w 0x17b241dc42d0c82 0x79412445ed8712 0x17e619585f88493 0xcaa41ec32b074d)) (q (w 0xde61d283a706f2 0x20ea41fc45b0cb1 0x4840b5483b85f6 0x6ec019874e9083) (w 0x1d3e23981210df2 0x1b52421c14307ed 0xb4c31846d588da 0x6ec01982d685a7)))) (q (q (q (w 0x1fb216bc1210df2 0x1fb608b86318066 0x10ba422c2ab0cd9 0x6ea16cc3db05b2) (w 0x1a121edc1970336 0x45c0c746858802 0xb4607d82d0908f 0x10a2424c2730141)) (q (w 0x112c2b443d587aa 0x71c11e45678ace 0x212e16f84388ad3 0x1742426c11f0c61) (w 0x14c3f545d1894a 0x15dc01d880a8fd7 0x42608482128077 0xf52109c355092d))) (q (q (w 0x14c0b6449787ca 0x214618c8392909f 0xf32429c4a5092d 0x9d419943cd87c2) (w 0x2156245848905f6 0x5a242bc3550a05 0x16142a64859827e 0x22c2a5454d8ca6)) (q (w 0x194e25286f08b0b 0x129422e81e70915 0x209e20388268de3 0x216e111821f0221) (w 0x15f23adc25b0eb5 0xc406146c78d8e 0x21761ec848c8063 0x28a42fc3e50919))))) (q (q (q (q (w 0x2dc004486180fe 0x2196047800890c7 0x217e25281ef10bd 0x219e0f384530915) (w 0x21a60e3831908fd 0x21ae110821d0221 0x20619480810145 0x10ea436c4030ddd)) (q (w 0x12b221dc17305be 0x1222059c0b3016a 0x68c221486f88a6 0x1eba221c4a5032e) (w 0x3842a447af8452 0x215642a84a081c3 0x63a074c0e90a95 0x129408e83e1102e))) (q (q (w 0x152c06e855c831f 0x21c618d854a81bb 0x1f9a439c7510859 0x39c2a5487581e6) (w 0xd438c40e78a92 0x21de0798538806b 0x1024230822d049d 0x23c351424f845a)) (q (w 0x155e18d855688c3 0x9a351c31b0a9d 0x15602a805904e6 0x197a139c46b0ef9) (w 0x11ac412465f8716 0x93e087824e8efb 0x1f0a008c0130021 0x9543ec47c3821e)))) (q (q (q (w 0x63e0ef818e8fb3 0x11061d6846f0881 0xb5a3a5c4690e95 0x4340c742d788e6) (w 0x4e60718138831f 0x1e52412c15f0221 0x103c21647958162 0x5560aa81f490f3)) (q (w 0xcd20dac1b503fd 0x1a0a19ac3a70dd2 0x1042193c3a3064e 0x45c31043a782c2) (w 0x21ee0c180088d07 0x16ac43ec4130b51 0x2206405857690ff 0x2202035c06b0125))) (q (q (w 0x52c20848838e02 0x6d42534885842e 0x221e2028110836b 0x19cc12381d10c7a) (w 0x1e22444c7011106 0x222e44486838d06 0x126424a835f0acd 0x5a41f884aa8acf)) (q (w 0x47c081804f111b 0x195c31e81030f6a 0x220c44482431116 0x10941628022911f) (w 0x9b43ce83f1055e 0x45c31f81670022 0x3cc113822b0222 0x222c38083af111e)))))) (q (q (q (q (q (w 0x8e44188890486 0xcc0dc801110c9 0x954173426d82d6 0x314217807507d2) (w 0x23c1fd82830546 0x5940288009075e 0x684136811f111a 0x1c0431e8161046e)) (q (w 0x18f40b08237105e 0x1c0401180ef0cae 0x220c44482431116 0x44409f81b48047) (w 0x1a0c33982470d22 0x686135842e818b 0xfc400882c30ea2 0x1ada008c16702d6))) (q (q (w 0xfa43c982550c82 0x443a8842f0996 0x90c38086570c7a 0x3dc07e80c51112) (w 0x92a008c8830046 0x932011c3af110a 0x1c0401140c583b2 0x3842b940238022)) (q (w 0x5841d783f4836b 0x8dc0ad860d02b6 0x442121c68f0496 0x934115826d83ae) (w 0x8c121868f0496 0x14438c40238022 0xb0e34781108487 0xc14125460d853e)))) (q (q (q (w 0x187400880230c1a 0x7dc2ec87848023 0x211a011c4d90bfa 0x7443d94305821a) (w 0x19061ac86fa8bb3 0x15c2341c34f0b99 0x10043ce46918906 0x187408883af0c7e)) (q (w 0x4444086750c4e 0x45c01940118e02 0x5a40ae80548d6f 0x576074856e80ab) (w 0x1bee1aa871f0425 0x1b3238fc3570a05 0xd341a482dd069e 0x1d76024875c8d9b))) (q (q (w 0x8123d9c01f0221 0x1d5a0c1c14b0306 0x147c28c84ef0b76 0x108420e853e8eaf) (w 0x157220ec757072e 0x14fe2b780e381c6 0x193e051864f013d 0xd62e083af0069)) (q (w 0xd42e0c1830011 0x1d5e10586fa806b 0x11e2423c5b30896 0x13fc2dd876f0766) (w 0xd541c985150a32 0x16342c885930896 0x193421a458d8632 0x1b1c1c985150a6a))))) (q (q (q (q (w 0xe4a1dbc2df076e 0x1dbc27f85150d8e 0x165a1dbc319076e 0x163418c83b7108e) (w 0xede2bc80350022 0x164608b879d02d5 0x1e7620087070222 0xd3c2ff82df0af1)) (q (w 0x10041f982790f3a 0x220418c83b70cea 0x221dbc61d075e 0x45c0b3479d8f4a) (w 0x1efe20287be8f4b 0x35c3da872d0089 0x5e40888235022e 0x3b40124045800e))) (q (q (w 0x95417980a3014a 0x6e403a811705ce 0xd3c2b28079008a 0x73c2a9808f0e42) (w 0x112c10587710386 0x16242ca838d0b4e 0x18f2022c3190b4a 0x11403ac4010b22)) (q (w 0x44440879d0f7e 0x18741d78035076e 0x19640d082ae806b 0xa0c1a6834905ea) (w 0x1ce03986ce808b 0xd644080450069 0x1162ce835f0ac1 0x1f7203cc00707f1)))) (q (q (q (w 0x159c2d340d785be 0x9e41fe8207067a 0x52c1fd83f50f76 0x145428b85fd0a7a) (w 0x2405b84630726 0xc641d7865d0156 0x2f400440ed806a 0xebc01a865d01da)) (q (w 0xebc32e803481db 0x166c06b859c82f3 0x7340a8817481af 0x12d411e81f703f2) (w 0x17ac226851f09de 0x82c1aa86fb0726 0x163406b857d0c1e 0x1b4a02fc05f0156))) (q (q (w 0xf4a06bc165111a 0x1cec0fc847902a2 0x150427784b50b76 0xfd41fe84950a8a) (w 0xd741ad81b901ae 0x184439081c30396 0x169c2c4844b0416 0x17c2ca85a10b4a)) (q (w 0x22041d780ab0352 0x5e4004806900de 0xc6401a801101da 0x35e10685ea80bf) (w 0x166c2ce8561008a 0x8443c140458b0e 0x18dc341872082a3 0x15e20a8c1510abe))))))))) (q (q (q (q (q (q (q (q (w 0x7e20a8c1510896 0xd3c09d83930b92 0x18dc14185cd07f6 0x2e402281510b26) (w 0x1974055800900e2 0x3b402f8319075e 0x1d201ac0350022 0x18744408035075e)) (q (w 0x1bc0388446806b 0x17e166875c808b 0x10aa03ac0b90011 0xb3415a888d04d6) (w 0xd41c68253009e 0xcaa01ac0111102 0x34434e40ed84fa 0x5d62e3880e82a3))) (q (q (w 0x1a2a0bcc03907f5 0x67404141a18e8e 0x15ca041c0a1014e 0x89c12440e781ce) (w 0x10b41f28886833b 0xa5c27b41cb885e 0x8d61f287f8839b 0x442124c0f706f1)) (q (w 0x130c29c826b8f5a 0x15ca14bc0ef04fb 0x100413842e78a7e 0xd6e06c824a85eb) (w 0x1572011c0b10045 0x2c62b7854b01b6 0x218a06dc0bb0ee5 0xde2e98185006e)))) (q (q (q (w 0xf320c2c41707d5 0x218c06d435d8236 0x81c37540db8176 0x37c2a443b7847a) (w 0x196c27240df8aba 0x196c27043cd8c82 0x16142b541f783ee 0xb24076875287a7)) (q (w 0x101421640ed870e 0xfe6234882c87d7 0x4e0b48013024d 0x5a2215c67f0741) (w 0x5e2226c1670f6e 0x67c23244638296 0x2082232c6d710ba 0x24a0ccc1d50332))) (q (q (w 0x1b5a272c003000e 0x10142f3455388b6 0x158641d83a48abf 0x1e4a013c277004d) (w 0x1bca2b3c26f04d2 0x18543444585909e 0x6f22c3c7ff0896 0x217a2c6c4a503a6)) (q (w 0x1da418745918e62 0x1656288857a861f 0xcea2cdc5330221 0x1bbc36c459d8156) (w 0x13f627e865904b2 0x1892009c01302cd 0x103c3a045a582e6 0x154c32c85088b4f))))) (q (q (q (q (w 0x17cc1ca85728aa7 0x94c2b7823d09da 0xb3416482b9040e 0x11b422645c7902a) (w 0x1964214845b0916 0x70c200811102b6 0x154e2a988150b8e 0x1444162840f0701)) (q (w 0x154e3a288150aa6 0x154e2a9810f0a21 0x154c1a7883f0cc9 0x10041c04553902a) (w 0x1726394848a8b8f 0xeda2f3c1df0fd9 0x115409e46118296 0xd642de413d84f6))) (q (q (w 0x68c0cb844484f7 0xb342164197894a 0x1bac3ef824c88ab 0xa0c3fb45bd8296) (w 0x12c00e805a8c2b 0x18963d687888097 0xc9e18a878f064d 0x1a4a31bc3550725)) (q (w 0x864101464183d2 0x196e0cd86de8433 0xba232ec1e510dd 0x111c28e8071068a) (w 0x8060bf84430402 0x213a1a2c1610b59 0xaac1fd44478246 0x132c152842e8d07)))) (q (q (q (w 0xc9e07883268997 0x11340b487fb085d 0x1a4e029881a8d17 0x8343c687c703f1) (w 0x10b41f685428d3b 0x14bc35843ed894a 0xe5c30c876c8d63 0x100431146198636)) (q (w 0xad413487588d9f 0x11cc30b42b38566 0x1b7e3bf87868c2f 0xb2c02782b31055) (w 0xe2416583a50712 0xb2e3b785708567 0x6c2375c46b10b9 0x6c630f813f042e))) (q (q (w 0x154a10bc4b3101d 0x100c27e44b38bca 0xb1420c86588807 0xbe01780468833) (w 0xc227ec04f0cc1 0x9dc340403180de 0xac2037c09f0146 0x3e402e409f87e2)) (q (w 0xd241c2834c80bb 0x3e623686de8147 0x21ea019c1b70065 0x15ca0d9c1b3109a) (w 0x17ec10941b782ba 0x6cc3c04213847e 0x9de2ab85aa8367 0x15ca019c0330365)))))) (q (q (q (q (q (w 0x1e9408841b38d8e 0x6c412381fd02ee 0x5de0d8817704da 0x8120c1c0690305) (w 0x60c004814900f2 0x5dc32984a5037a 0x1e40eb869a80f3 0x526154811080f3)) (q (w 0x5240e184490b85 0x5240ec818106b6 0x127c251834f0c4e 0x75c31841498ce6) (w 0x8a40bbc111022e 0x5260a48181845a 0x60433986270221 0x5262bd81490812))) (q (q (w 0x3120c0c5390221 0x602062c0dd01b2 0x36414f80c50bb2 0x6060bd858c818b) (w 0x212a0c1c82f0379 0x65c2bc41b18896 0x1dc21982dd032f 0x12d4241855d0d66)) (q (w 0x14f428a85fd0a3e 0x91a03bc3930a2e 0xc6403b81d7844e 0x3140bb81d10afa) (w 0x159203bc1490af6 0x74419b807703ae 0x1e42b6814902ee 0xfec01d83ae80ef)))) (q (q (q (w 0x1c9409081650556 0x1e415383ea80f3 0x1c9203bc0770a66 0x104c2d140798242) (w 0x104c3df85a2818b 0x1dc1c580790b42 0x19b415585b08293 0x1b4a0ebc6f502cb)) (q (w 0x57e0b5816902be 0x16aa0a4c1d70291 0x16a4153842d0826 0x1bd416b81610cda) (w 0x21f20ebc14903b6 0x1e60a485ab00f2 0x57c0a4c2a70859 0x1e420281d700f2))) (q (q (w 0x10b404e875080f3 0x129436d850d0c1a 0x12940c1415f80f2 0x1dc36e418383a2) (w 0x109402b40778ae6 0x11c25286db02be 0xccc08184e504ae 0x14341f1809d004e)) (q (w 0x1e403b865b0db6 0x89c4268183021a 0x91c0d184a507b6 0x9340e882d703a2) (w 0x1e40bb402783a2 0x22c1864027804e 0x1294236801080ef 0x2ac0694011894e))))) (q (q (q (q (w 0x441c4802680f3 0x9e01981be8023 0x15c42ae827b0af9 0x8f42b7403389d2) (w 0x43c3e840338066 0x11b401381ba813b 0x34e235843e804f 0x21920afc0df0add)) (q (w 0x11ac1ae41778122 0x68e0a283408307 0x11920dfc1d308c1 0x11b40cc41d188d6) (w 0x75e25282008333 0x1f3207dc0fb0565 0x7ac42941d9868a 0x7f61cf84b283b7))) (q (q (w 0x197202ac10b00a9 0x11dc01a420188d2 0x8161ec83d4806b 0x15aa136c6630615) (w 0x17d4428427b8cce 0x15bc2b9823d053f 0x55c09481088553 0x6c42bd41098322)) (q (w 0x4ec36841298ae2 0x646077853882af 0x15b42be85f70add 0x50c00941b18ae2) (w 0xa7414a83f28567 0xb5e13d857a853b 0x1ce217ec2fd08cd 0x5bc2a4430d838e)))) (q (q (q (w 0x5be0d8856f0aee 0x10b421783ef0899 0x2ac103879a8363 0xbfe08282fe8683) (w 0xd162ad86b10b69 0x6d20b6c58502d9 0x5b21a6c0e70986 0x48404787c1029a)) (q (w 0x221aec6f91006 0x12940e981bf0ba2 0xe160f283be83a7 0x1de21dfc7310e6d) (w 0x94a1edc2fb0b6e 0x62a1f5c0d90f5a 0x219a21fc4530daa 0x564257446188d2))) (q (q (w 0x8f409584990326 0x73c2bd412b847e 0xfac07341598a96 0x8fe20985768327) (w 0x1a92076c0ed0855 0xfae2b7855d0162 0xf6e1ec83db0e65 0xfaa215c4730c51)) (q (w 0xfae2b7854b039e 0x107c06f88290aed 0x11ec11d823d07a2 0x1e14300867081bf) (w 0xf3220fc20d0906 0x16743c543cd82e6 0x1196270853b0bfa 0x15b423282070fd1))))))) (q (q (q (q (q (q (w 0xd04270446585be 0x14d4287853b0676 0x11940b881290a5a 0x15ec1e6856d05be) (w 0x19fc2b8834f0dce 0x15e42b5878f0aba 0xdcc2be842b0eea 0x724319854a8253)) (q (w 0x15ec2b581c305ae 0xf441fe85f08683 0xa22215c42f085a 0xe74215428985be) (w 0x19342bd857d069e 0x201a215c57906e6 0x93434781f1026a 0x15ec2a581c90856))) (q (q (w 0x2c42ef442b8ad6 0x8fa232c55d0ade 0x152c0e484650856 0x15d42be878f069e) (w 0xdcc326857b0252 0x92a11fc56b0af2 0x2034088442b81fa 0x3f4381842b042a)) (q (w 0xc4406c85ec8857 0x10ac2b786ff0bbe 0x8fc20985770682 0xd3c2b583cd0ada) (w 0x15742be867f0ae2 0x15ec09485750f1e 0x8fe2bc83730c9a 0x4dc35b81770149)))) (q (q (q (w 0x1ab4181880707d2 0x37c0e681c304b2 0x15dc27785bb07d6 0x138420985450a82) (w 0x8fc008856f0422 0x15f41a7857b0c9a 0x15e43c7855d06e6 0x1c2a06fc1290aea)) (q (w 0xebc18082590536 0x784411423f8252 0x1d643a9429b88da 0xd0609483990b6e) (w 0x14f421981a30ad9 0x139c27484d90bfa 0x70c0ea823d0222 0x2c41a082350916))) (q (q (w 0x19fc2b8823f0536 0x11b409483af0af2 0x442b7821101be 0xdcc2be878f0aba) (w 0x68c38481a08347 0x37c094837308da 0x68e09488808343 0x8462b682df083d)) (q (w 0x68c11ac3410bd9 0x17543f98012847f 0x68c0d080df0252 0x8440f9823f073a) (w 0xd3c2bc81a10ad6 0xdcc2be867f0ae2 0x158a06fc78f0aba 0x129c1f6817907e2))))) (q (q (q (q (w 0x1e3424c856d040e 0x15742be867f069e 0x10b41fe839b0f1e 0x5e61ce83730252) (w 0x52c0d0c44d100d 0x37c1cd81290c3a 0x7e41f681568347 0x83424180230a4a)) (q (w 0x14ec25a81a30ada 0x10b41fe81790a8a 0x15f433f8571069e 0xdcc094878f0aba) (w 0x8e11a839d01be 0xc0412c82cf09ed 0x37c01d80238046 0x4a6342888081bf))) (q (q (w 0xc6101803103fd 0x1a7a017c02f00b5 0x45c0dd4157889e 0x47608e802682f3) (w 0x68e2bd831f0a95 0x4960f084730249 0x6ee21487f507e9 0xb7c3b6862d0f09)) (q (w 0x84612b84028407 0x8d6382856704b1 0x1e8211fc5d70f15 0x112c3e2429b850e) (w 0x173c1b585cc8603 0xb8612a85ef05c2 0x702050c2f30141 0xbe405041c1800a)))) (q (q (q (w 0xbce1c586be8143 0x1a603680690c29 0x2c417380fb02bd 0x4561da811485f3) (w 0x8ee11d84230929 0xfd2048c0910381 0x76420841c1874e 0xaac0b441d98296)) (q (w 0xe9415e83a28683 0x106c210872a857b 0xe662fa873886e7 0xce21cdc13b03f5) (w 0x11ac009439d8a1e 0xfae312824a874f 0x19fa1f6c14b088d 0xe1c19283630bf2))) (q (q (w 0xe1e2b085ec86c7 0x6ba190c3210839 0x79c41a44038392 0xfc09e441f894a) (w 0x7e419e81530052 0x12f426d862b019e 0xfe18f80768053 0x1de1c480fd0579)) (q (w 0x44067c10b0565 0x205417a85c6827b 0x10b2159c20702a7 0x6ea138c2710702) (w 0x1a0c0b441bb880a 0x6560ca8616863f 0x10bc0b580190569 0xad612f87bc8033)))))) (q (q (q (q (q (w 0x15ba1c0c8310221 0x48401344218022 0x12d440c87c8804f 0xcea211c17309ae) (w 0x13ca183c38f060e 0x15521a8c35106a6 0x67408840e981d2 0x16b20cec87510ee)) (q (w 0x22c2cf421b8436 0xb3c1bc43538aaa 0xb241c342cf86ea 0x14742bc43758712) (w 0x10ae35d857886f3 0xb420c4c1890af1 0x1782168c31501be 0x154218ac11110b6))) (q (q (w 0x67407340e981d2 0x15f42ed856c833b 0x3942a5444d8ade 0x5140c640e58a92) (w 0x1102087c10f0b62 0x1fb20a2c71708b2 0xeb421f41dd83ba 0xa6614c857a887f)) (q (w 0x15e2227c4690af1 0x5fc2bc417b82f6 0x114e229857882ff 0x15e222bc4570af1) (w 0xeb42bc4445888a 0x11662eb8578875b 0x15e221ec43d0af1 0x10c417642e385c6)))) (q (q (q (w 0xb96172857885db 0x11d2232c46f0af1 0x11442bc44678862 0x61e0c3857888a3) (w 0xeba234c61b0af1 0x10c434343af8862 0x11d630e857888df 0x53a241c4f50af1)) (q (w 0x144c2bc414f8862 0x12be39f8578893f 0xbaa259c7610af1 0x1e5c2bc42eb8862) (w 0x138621885be897b 0x1f0a0c5c18b0af1 0x174c2bc44e58862 0x13d640b857889e7))) (q (q (w 0x15e227bc74b0af1 0x1df42bc450d8e36 0xee01d85788a27 0x15e20c6c4310319) (w 0x10c412744438886 0x11062208578849f 0x15e2182c4310609 0x36c2bc4045808a)) (q (w 0xde01b857881b7 0x15e20e8c43103a1 0x75c2bc43f987f2 0x806100857883af) (w 0x1c9a07cc43101f1 0xcc2bc451d8862 0x276218809c8067 0x15e2292c75f0af1))))) (q (q (q (q (w 0x10c41ed415782ae 0x246218809087b7 0x15e211fc23f0af1 0x1d342bc42e185c2) (w 0xd4e21883528a73 0x15e2230c4610af1 0x10c408741818302 0x5160a28578821f)) (q (w 0xe8a218c43f0af1 0x133c40743a38712 0x794123443f89ce 0x9f606c827c8a8b) (w 0x128430486951009 0xe8a250c0f7045e 0x104c2c145538f96 0x106c24a45558b02))) (q (q (w 0x13a429e84948aaf 0x9243bd85528ab7 0x762124c38901ee 0x119433a4561875a) (w 0x139611984e48af3 0xb2406c837705cd 0xb9a272c4e510f2 0x3641bb83890466)) (q (w 0x8cc20782708467 0x8cc2bc84a68467 0x504321423389ca 0x71c371847a8283) (w 0x6b440e81aa838f 0x8c6118877684e3 0x11521a6c34d04a5 0x1396129840f8802)))) (q (q (q (w 0x1392037c1e300dd 0x1722bcc0d90e26 0x17616982590042 0x1f6a206c40d0e19) (w 0x80c19f84c507d2 0x21410d856d0632 0x1f41b4806f0ae2 0x157406e805d04aa)) (q (w 0x103402385950ae6 0xb9c0da839f0466 0xd3c06c80070af2 0x2a411487b2800f) (w 0xbec18181e3048a 0x174010802e808f 0x37402382d304b2 0x3640da840d0ae6))) (q (q (w 0xbe173839f0466 0x11e017822f06b5 0xb4c01087f100b5 0x1c06c8253036e) (w 0xbc1be837f04b2 0x3742b94007808e 0x16402080088043 0x8a442a402f8096)) (q (w 0x192421d404788ba 0x149c180405d8f92 0x1f618c800080df 0xd4a017c2b9005d) (w 0x37628285f30726 0x80e12a83df08dd 0x2201ac81f0069 0x1bda024c2530092)))))))) (q (q (q (q (q (q (q (w 0x8a60bb871900da 0x8a4119c81f0125 0x82c2ac422980da 0x8ca122c57d0366) (w 0xbc17342d380da 0x18dc1c880d904a6 0xbc332857c805f 0xc2c27f85150076)) (q (w 0x15cc008857b0632 0xb4c0bb80510d82 0x1f4c17482ed05ee 0xe241c586dd0f46) (w 0x1b416e8085094a 0xbc4208228805f 0x1b4119817700a2 0x15ec0ac8320805f))) (q (q (w 0x1b400b809482ef 0xa040a7402f805e 0x22c201406d84ae 0x161c250857c829f) (w 0x11dc1d282c90076 0x8a607b854b0712 0x161c01d82c5070d 0x8a406f837b0afa)) (q (w 0x8a62a5838901ee 0x15bc297823b08f5 0x1e6c10c8535040e 0x111c1d48603086a) (w 0x112c248814b03b2 0x13ac2bb84130aea 0x82c2ab42198a82 0x13ac248856f089a)))) (q (q (q (w 0x8a2119c56d0a82 0x8cc008807707a6 0x15dc22582df0432 0xcdc1ac81b30aba) (w 0x1a3203bc34f0922 0x98427080090786 0xa0c1a386f7056e 0x124403b85710dba)) (q (w 0x15dc2098575069e 0x11cc048835c80ef 0x11dc2b7827b02b2 0xf040b340918386) (w 0xe2c1fd84a70433 0xf4c30c42298506 0x8ee2e582338a96 0x4cc27185450dd9))) (q (q (w 0x13f407542578ada 0xd3c39e81b281d7 0x1ee43d887a88503 0xc72169c4a507ba) (w 0x15a2174c2050abe 0x20dc0e342b38566 0xbd41e882070e1e 0x71e200842902a6)) (q (w 0xbb61fd80ab0735 0x44217ac2830e92 0x14343ea82f78f72 0xeb423285610296) (w 0xc06202884285f7 0x5f2181c4bd093d 0x77c07c417d843a 0x117c12c40f987c2))))) (q (q (q (q (w 0xd241a380c0843b 0x10c40a3831e8183 0x9620a3c513075a 0xf8c3d182e385c6) (w 0x66c32d81970916 0x1f9a0cbc4a508a6 0x3942b7419b81b2 0x66c1c481b6863f)) (q (w 0x5ac00b80488337 0x2a405380630712 0x1f9c234848d026e 0x7bc06c810b094a) (w 0xb0402d40178336 0x3640c9801f009e 0x66c00b8329065e 0x1cc414a8056802f))) (q (q (w 0xca402782c10d92 0xa5c32a40498662 0x21fa02bc10b021a 0x1b2415c805702de) (w 0x1cc402483d504fe 0x13d409881190662 0x105c0b58661091a 0x144c0f78017094a)) (q (w 0x15e2e5816e8093 0x12415387f30075 0xfbc0b340498712 0x144c0ed888080c7) (w 0x3342f2803a814f 0xe2402484a502ae 0xec03184288153 0x121409781350316)))) (q (q (q (w 0x436252830280c7 0xff413784270075 0x112422884930666 0x12241f2803a8233) (w 0x18dc28b853d0232 0x18c18884a506aa 0x15c400b80490712 0x104c24b85aa8233)) (q (w 0x60a09bc5a9094a 0x1224228833304d2 0x46409b815787c2 0x1241c48063094a) (w 0x18c25281568233 0x16d209bc0490712 0x16cc2528413092e 0x2a40318119026e))) (q (q (w 0x61c049881080c7 0x207c02481df094a 0x77c252817900c6 0x144c2d9406380c6) (w 0x153a049c5b50826 0x13bc30782410afe 0x165a08cc6370a3e 0x124c20d81190a26)) (q (w 0x18dc28b84130a7a 0x144c2d4411986aa 0x24c08c81378826 0x82c1b982128233) (w 0x1a8c18d855102af 0x24c08c813706aa 0x16643ab858e8233 0x24c08c82770b56)))))) (q (q (q (q (q (w 0xd5435e86368127 0x24c32c87f28233 0x129434f84510892 0x52c23481668127) (w 0x179c049810b0fca 0xe2405380a900c6 0x5e2b880170092 0x1262b182ab0cc1)) (q (w 0x18e0a284570881 0x24e0a183410601 0x35a053c31b072d 0x13c2f740a986be) (w 0x4de252820281af 0x1e3a0a2c43f09e1 0x3c42a982bd065a 0x5be1c487aa81e3))) (q (q (w 0x14920bcc38b0b71 0x11ac102418b889e 0x66e23582e88327 0xe9a063c389018d) (w 0xb3c19241ef88da 0x3b61c580ec8407 0x99a102c38b05e9 0x12ac3d083c50cde)) (q (w 0xe2c142800300a2 0xaa42bd40038dc2 0x2004004405185ae 0x1e8a109c0030716) (w 0x12bc24181d500e6 0x666090819880e7 0x872133c3890ced 0x1cc40f3848b026e)))) (q (q (q (w 0x4843da413788d6 0x10bc09a81f084d3 0x84a0f8c24d0d1e 0x154161426f85e6) (w 0x13c04b81230236 0x1a3c0e581f080ab 0x15d42098577059a 0x39c00887b500aa)) (q (w 0x25c1c680d9036e 0xe3413e80e680ab 0xb7c187409781c2 0x3861d483ad0876) (w 0x25e1c6809704a5 0x17c166804d0011 0xf2c235818480bf 0xe3c1ce411b879e))) (q (q (w 0xea421d840b0a5a 0x9e404282df0236 0xadc00d81730ae2 0x48c2b582c70cbe) (w 0x207c0268261003a 0xcfc1c6805501d2 0x6e04b84fd0ada 0x141428783070edd)) (q (w 0xea4070843b0a5a 0xf42b580ab07f6 0xa1c12d86350ae2 0xa6c0a680410006) (w 0x13f42b6801b0012 0x25c02f853f067e 0xd2a00dc097009e 0x7612a80b906d6))))) (q (q (q (q (w 0x94c00f82cd00b5 0x7e06c815d071a 0x7c1c6804f04a5 0x7e4300862e803f) (w 0xd3c25181b2807b 0x1360ca86f88083 0x16e33885e30ad1 0x59c0e181130355)) (q (w 0x7ec103813b048e 0x5cc26a84df0ce2 0x63c0ef811c80bf 0x1a442d240e181f2) (w 0x56c0b381130ada 0x93408881c30456 0x1eb410383eb0d1e 0x3a6008856b01b2))) (q (q (w 0x14ca07cc3cd0ab9 0xc4423e411b809e 0x4b408a8350823b 0x214423f82650016) (w 0x1454297809b029e 0x141c27f84bb09ae 0x724045803f0d4e 0x32406586708017)) (q (w 0x134425c84db0132 0x8204cc80f09aa 0x21c42b9409b833a 0x32e15386608193) (w 0x12940a584810b91 0x3261c480c8822b 0xb7c281834f04d9 0xae421641238ae2)))) (q (q (q (w 0x13fc15c8344825b 0x3243b686190b0e 0x82c3b8414d839e 0x59e383838082bb) (w 0x1f41a785a7069e 0xb7c3ca855d0762 0xa84216407d8ae2 0x6161d785e90802)) (q (w 0x5742be407d80fa 0x5dc0e7857700fa 0x15ec008856d0ade 0x32c216407d8192) (w 0x5342b840cb8802 0x53606481cf083a 0x32c32681b30b85 0x15bc0bb8577039e))) (q (q (w 0x1f42bd80c90022 0x53203ec38b0ae6 0xf4c064854d0246 0x48e0e4856a8197) (w 0x15b40a6c2170ed9 0xa220bbc56b0ae2 0x86c2b585710c9a 0x32c09181770ade)) (q (w 0x15ec03e80c907a6 0x15ca03ec38b0ae6 0x18da03ec07d00aa 0x13bc38840cb8732) (w 0x171c05382070a3e 0x100421682b9058a 0x73c20e8577014f 0x9142b641238192))))))) (q (q (q (q (q (q (w 0x48e2bd84210246 0x1572053c0a70075 0x156409c8207006e 0x73c05381b30afa) (w 0x44091856f103e 0xe2c064807d0af6 0xde00881b70ae6 0x105a053c3ad078d)) (q (w 0x20543ed863d054e 0xee432841238802 0xcfc2ba800b0766 0x1294053400b8ad6) (w 0x2e0058570814f 0xdc03e857b0192 0x1261d680488273 0x4e61c581390ae5))) (q (q (w 0xb340f8405580aa 0xde20bbc4130b56 0x135c12c81ad02e2 0xfc02c85070086) (w 0x96c12f82ad054a 0x5dc2d483ad014e 0x12940db802101ce 0x16bc0e4808b01b2)) (q (w 0xdc09c856b00aa 0x15b2010c0c900fa 0xe2401040378c22 0x41ff876e8043) (w 0x13fc1aa82df0896 0xfe31b85150a6a 0x1ca010c0210a95 0x200a021c021094a)))) (q (q (q (w 0x215c2c9405580d6 0x15402640598b12 0xc12026c1d5103e 0x1fbc062405583be) (w 0x12fc2b5406b8b42 0xc2c16e844502e2 0x32425284d30c26 0x82039c02108a6)) (q (w 0x203c2b6407d828e 0x140c28384d70502 0x15ac1e981c509f6 0x13616f8573009a) (w 0x18e40b582ab1085 0x8407081110242 0x6b408481ae8117 0x135c11e8241101e))) (q (q (w 0x1c7c283835509de 0xf4c0e284fb0a06 0xb7c026808b0ad6 0xe241c586dd0ae6) (w 0x13601080c90ade 0x12a42b6820b0255 0xb4277853d0ac6 0x145c043808904f2)) (q (w 0x140c2ff86b30a3e 0x14442be81b30c6e 0xb7c20985770fde 0x1b742b9856f0aea) (w 0x1341d783890716 0x1462026c0210192 0x15f41e9863700e6 0x32408885110086))))) (q (q (q (q (w 0xec01080170ae6 0x1b742b7803b0126 0x6dc02683890716 0xe1408840438712) (w 0xea40d3404d8042 0x112422d84350666 0x9cc0f583e10912 0x1db42808529009a)) (q (w 0x8406484a505be 0x11a026c01107a6 0x11e01084a503ca 0x15cc28184090081) (w 0xf4c064804d045a 0x162a026c5710022 0x1b1c281405980b2 0xf4c06480738ae6))) (q (q (w 0x15c4021804d0022 0x17a026c38b00fa 0x164348856b01ba 0x91c11382150aca) (w 0x11c01081e50192 0x11e021801107a6 0x76c088807300d5 0xebc01080c9073e)) (q (w 0x11c440801107a6 0x11e1c5804d0086 0x9d41f38197048d 0xfe410081e5019a) (w 0x44202cc021002e 0x10c0268059027a 0xe2c0238021002e 0x26c01040478712)))) (q (q (q (w 0xe2402380d90086 0x67c2cd40218a96 0x2182021c6d70dd6 0x101c335404783ce) (w 0x166252867c809b 0x112424e83ef0f71 0x1ae1d4852b086a 0x840f0812506b9)) (q (w 0x10c153850880e7 0x1964436404385a6 0x8402183290e62 0x634422810e8087) (w 0x1ad4336816280fb 0x121c13c82ab0892 0x10241d483bb07ee 0x1c940a184a50fae))) (q (q (w 0x2263878230810f 0xfb411280bb0685 0x442045c56d0baa 0x15dc169809b8e0e) (w 0x22c0f98091083a 0x6cc1ab855d0e86 0xe2c1d88001069e 0x15cc18c86dd0ade)) (q (w 0x24605b817c8117 0x9a045c08b0af5 0x1f4088402783c2 0x9c2ea876b022a) (w 0x6ca03ec0210ada 0xc443988001104e 0xec401085d500fa 0x1f636e85730716)))))) (q (q (q (q (q (w 0x6cc2be844902ad 0x12940f386f10916 0x15a053c5730042 0x29c08880870236) (w 0x15cc2b7838b0ed6 0x10c2bb86dd05be 0x22c03e81f30042 0x1ac26e81f480af)) (q (w 0x44402083f3040e 0x209c02684070276 0x9fc1a781b30e6a 0x15c18887310002) (w 0x1f4039856b02e6 0x15cc1c583b10042 0x10604586dd05be 0x11540b484cb013d))) (q (q (w 0x13602782cd0f6a 0x14bc165875b10d1 0x14b429a81130a0a 0xc64252843b00ba) (w 0x3c1eb886880af 0x135426785050a5e 0x148408984c1099a 0x15c1d483ab0792)) (q (w 0x15ac0b9804d0aee 0x15ec134831904f6 0x15b42b983b1094a 0x13c1c5856f01d6) (w 0x10436e82df04a6 0x1841458136801f 0xcec088802d0de2 0xc4c18b876b0672)))) (q (q (q (w 0xb7c0108311071e 0xb0413f82b0805b 0x79c02380810e62 0x21412d81830222) (w 0x143c016840b0596 0x36421d852d0a0a 0x5cc02785330716 0xb601080730ad6)) (q (w 0x4ec1b780790079 0x1044105827f053a 0x1fc2be81b3026e 0x34c0d381110112) (w 0x3c021802d0752 0xe2c02786dd0a66 0x15cc12982e701b2 0x842b780eb0ada))) (q (q (w 0xf8c10e400f8082 0x4440f3841f0916 0x8425285910e62 0x1060078184805b) (w 0x15f2021c3190af5 0x10e021857b007e 0xb4020838b0ae2 0x3c1d787ef0e5a)) (q (w 0x10742bb40418ae6 0x11e2b7857b05ae 0x10600780411101 0x17840b481610291) (w 0xb40264057827e 0xb602785330e5a 0x25c2ba84130aee 0x1ae020800f075e))))) (q (q (q (q (w 0x94c209802d0b55 0xebc020806b0b52 0xc3401b400f801e 0x3e1c4800e805b) (w 0x1eb4027868f0b35 0x64408840378042 0x1eb41a681b50083 0x36401b802101b2)) (q (w 0x18f40f68246806f 0x4c088882502b6 0x17a035c0210022 0xb7c34888330a1e) (w 0x15ac14b856d0aba 0x3c00885730ae2 0xd6a02fc38b0042 0x1ce010800f01d2))) (q (q (w 0x10a01fc319007d 0x7cc2b9857104ae 0x1cc007805f0436 0x82007c3890716) (w 0x24c088404383ba 0x19643cc40438086 0xca4398848907ce 0x79c23084530662)) (q (w 0x1ce0a0800880bf 0x1c9408f8021011e 0x6f40c3807280f3 0x1c9408f800f094a) (w 0xb8c004407380f2 0xa44396801500b2 0x3c25283ad00c6 0x16615f81b0802b)))) (q (q (q (w 0x5c252805f0041 0x3c19f405f801e 0x115c08c857c80c7 0xc2422283fd0892) (w 0x6040bd81d3005e 0x15c40078021094a 0x15ec18c803b0086 0x48c2be4043801e)) (q (w 0xec02182d70196 0x15c42b7800f00c6 0x15cc2bd83190ada 0x94c026803a8087) (w 0x1ca021c00f0086 0x8402f811103c2 0x444067800f002e 0x10c00b806300be))) (q (q (w 0x1a742be4043801e 0xcf413c80630246 0xec25a85fd0a7a 0xe4c28f85150a2e) (w 0x1574348831906ae 0x15c42b682970af6 0xdc00780210ae6 0x130c02040378086)) (q (w 0x16422140418042 0x64c123806b032e 0xdc0f680170076 0x8400780430022) (w 0x5402b8110806f 0xda00ac03705a6 0x414327404385f6 0x3c00a8042809b)))))))))) (q (q (q (q (w 0x88422380da802b 0x132021c111027e 0xeec0b5804d809e 0x1e8c244800500f6) (w 0x118422981e7005e 0xdc25284f703ae 0x8400a800f002e 0x3c00b8314800b)) (q (w 0x2ac1038032805f 0x70c21e86fd03fe 0xbe4252848d0a72 0x19b2019c13f001e) (w 0x1c8c0618065009a 0x10f437e847103fe 0x13bc1db81c30d56 0xcc18883930a3e))) (q (q (w 0x15bc17c87fd0776 0x5c088813f088e 0x140178565001e 0xbe01b80150042) (w 0x25404180a10315 0x622019c00f0042 0x11600784a5008a 0xcc17f84850219)) (q (w 0x11404a8105004a 0x3c00b8111027e 0x2162012c0370042 0xbc0d38025009e) (w 0x14088813f088e 0x5c0108037004e 0x1182002c00f002a 0x8427b80910f46)))) (q (q (q (w 0xdc0028043001e 0x160078015002e 0x1114038863b0185 0x12940bf84810f16) (w 0x5942794015801e 0x4fc009813f001e 0x1112012c0150222 0x188c11c80710936)) (q (w 0xc4004823f08b2 0x52c33080530556 0x42c00a800f094a 0x1401b80250c76) (w 0x960128036800b 0x19840298603047d 0xdc002800f0c76 0x3c02440058ae6))) (q (q (w 0x843208040804f 0x9e0138036805f 0x4c422282fd0149 0x1884391807100ca) (w 0x1a4c00484590f16 0x9400a801703d2 0x3c25280270c76 0xdc002802f0436)) (w 0x58042 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34760380886611373018775584),(1,1794187),(2,15034212570),(3,1139543211910078497),(5,539796867717843795010918809625),(8,1581239),(9,126456052400296),(12,1085489569947107470),(13,8523395666734004052001),(14,8080633286467691716755),(15,1085473074654748705),(17,132506252452040),(20,8457992613195251348008216243159057),(21,11585897383967863488556),(22,96718677800160054162677792),(24,8043627195683057139855),(26,1035949972367810657),(28,8043694750228364476572),(29,1966194),(30,34760011924690706729615386),(31,4612231017210728636448),(35,74962256118053579940102176),(37,936836693692129415),(40,74961665822243220898676768),(42,9187586536482553536627),(45,299616248522722925113529073690),(46,34760233285619041287200806),(48,378344155174731786),(52,14698078355),(54,999920078253826163),(55,309521584070553929408036954167),(58,986374640459923590),(59,126946066059707925521997880),(75,9664471073),(76,19109538921396585914690949577579896854),(77,1139543211641241768),(78,9334894774494520754291),(81,623989487837070846992120512666),(84,309521584070576445756839034909),(88,105563586494497),(89,1824007880823758854),(96,67103500542403732950974602),(99,123709823844564),(106,15101288646),(107,14698102929),(111,15101305032),(113,85768417058849),(114,83572547919905),(115,123155504037921),(118,75264524637605818181222600),(120,123709957578905),(124,47152719195987748139262007),(125,15100747921),(127,106113677393936),(142,1693472765024043064),(148,16980426977),(150,16175169617),(153,123158255870139),(158,15436619949),(162,284745856257174233466464870422),(166,34759975017691210471366678),(167,1396182408629633049),(168,76473561115163589048770715),(169,16980517052),(170,11585046203638290464813),(172,136349642924089),(174,309521584070535900715809177632),(175,105563586428961),(179,1139543212379832492),(182,11409866898),(183,123709823385745),(186,13909362977973501091862),(188,14698487950),(204,1121528813870047413),(205,136905372786881),(208,1085493969134469290),(209,16644243545),(210,16980517037),(217,138553499271261),(219,123158188458017),(221,132506654711978),(223,1107986125795041427),(224,1135039062660849834),(227,76473450128400489617219616),(229,136905372598452),(230,16175046861),(232,76171514199764863649734771),(236,138554573078715),(241,106115288629401),(247,136905774940328),(248,74962293083605374415929496),(251,309521584070553912365539541018),(254,139104932995276),(257,9187564039927510597789),(258,94909015754472937713262642),(263,1392785),(264,136905372713165),(265,14765744262),(268,135805190037674),(269,16980123835),(276,15503941802),(281,55011733120631324721938464),(282,14698619084),(285,594266230590233777561502703648),(289,15436857483),(292,136904298733725),(295,1139547058120007795),(296,4132561611054912176172),(297,123158188392481),(302,37783396492999085485949016),(307,123709756735648),(308,15503646865),(309,869293695673041049),(310,5131994359914411224210022936608790),(311,14765744336),(312,93702598165047054264844328),(317,105565331071033),(324,4464634546622512422937),(328,1851531),(329,15168282794),(331,12953297049),(332,136349643186265),(335,1445722007349723168),(345,96723400707105666021908512),(346,1085494518689120457),(349,106390084321065885076029457),(360,8892344075500691595409),(363,136352328237113),(364,132506654941329),(368,8080633273269525471346),(370,120410684416114),(371,123158188490785),(373,123709756645491),(374,11585573202866460909618),(377,14698545287),(379,127005674012842),(380,12886179873),(390,96718677800160054364004384),(398,136902151184556),(399,105563317993505),(402,9187564039927511089312),(403,1085491220153868441),(405,136904298930380),(410,74961702850853658038632600),(415,1892466),(433,1121528813467689120),(437,121510733349021),(438,139103053766856),(442,16175079584),(443,139101174341792),(451,1085491220154286240),(463,139104932995265),(465,123709823844512),(471,15436898419),(478,1112517215025447111),(479,9187586561772730458265),(486,37783396492986988307603485),(489,12215058455),(493,76171514199764863985188979),(519,16980517009),(524,139104395944145),(526,36574175444400737622622240),(528,1499200),(529,15975398314778928021559),(533,16711925874),(537,940939013525403965817992208413),(547,15503540359),(554,16175169681),(561,1017933375171158172),(563,1117028512710443123),(570,14899667058),(598,222652312666118),(600,309521584070576447955929595929),(601,8191340768108660023410),(602,3547451),(603,37782916774058281973399612),(614,11437526296992653131814),(615,3383607),(620,3383611),(621,3416379),(626,1139543211909840929),(632,11806208973589243494429),(636,16443465941),(645,284754017687061764280986845209),(647,3514715),(653,1589839395187032124),(654,6899902032168378056819),(657,4381495706021261461097490666356870),(661,3449203),(665,1417358),(666,3383667),(670,3416445),(673,1035949974046195912),(675,3039553),(682,131956831862838),(684,4464548965583463874585),(685,1445724207648178236),(687,136905372786861),(689,15168258235),(691,14698619081),(726,1540283),(733,3449209),(734,12953542816),(736,842273745968119942),(737,36574286124867380446691360),(738,36574286124865180886564896),(741,131951059804241),(742,14765744338),(750,132506722140359),(757,309521584070576447957808676896),(758,132506252411040),(761,3514721),(762,2892097),(766,3383643),(769,102814874558598),(770,12952510521),(771,123709890978001),(772,139103322177696),(773,139103321718937),(778,14698561690),(784,1532070),(788,2015457),(795,12987070831177367224352),(797,1532043),(798,1117025214578606248),(799,12282306702),(802,37783211921949166198521888),(803,940940824220908743104622198816),(805,13872496542762679066649),(806,138555109056627),(811,9298028310144627318940),(812,16174973137),(815,14698463374),(820,16712130787),(828,132506252443864),(829,1693481561116835896),(831,123709890977992),(834,16980517089),(836,1693419988129873945),(837,1085493969201578154),(839,12953493664),(840,119857236893723),(843,1585333595798110240),(844,12953321533),(848,124807925784691),(852,139103321989273),(854,123709622419609),(855,16174940265),(860,16980394189),(865,16711999710),(866,1085481872358973600),(867,138553095626845),(869,1013431976714698841),(870,549711573584510956456020017174),(871,139104395804859),(876,126458737066189),(880,2015451),(882,36573843362462369485094944),(884,1013431976244936864),(891,1196175),(896,15503966391),(906,132506990485703),(910,132506319544525),(913,981870491076845706),(916,102816753819818),(919,1013430877135913114),(924,11806479192865622130720),(935,127005942538393),(938,1040453573673566409),(945,136905372598473),(946,136905372631244),(947,127008492830855),(960,16711925943),(964,106115557187752),(967,123709890822301),(968,102816485294234),(969,14698545350),(970,29319808829438023770046493),(975,9799065738),(978,12282314921),(979,1974477),(982,106114214789273),(983,1139516820744831129),(988,15503540393),(989,103366643761299),(994,13651113095329869160503),(996,11437499272096421175334),(998,15839543483),(999,12416532649),(1004,136905372737737),(1008,1135028616763613340),(1009,76170628670473784838586524),(1013,1892487),(1017,136905372598441),(1019,120410617757850),(1024,122060556427411),(1027,16175136993),(1028,126458535739592),(1029,1884273),(1033,103366643785875),(1034,16980517072),(1039,1499271),(1052,139104395665577),(1054,9187491980683266064544),(1060,65289705903524282327285908),(1064,1585333595798208544),(1077,103916399558813),(1080,10201342041),(1081,1085497263374172312),(1085,842273747645841542),(1088,1966310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x12007c51b10a1 0x16a002c3890716 0x1423a40158412 0x860028700802f) (w 0x11e2012c005094d 0x12542a085bb0d5e 0x112c105842d07fa 0xbe18c841c804f)) (q (w 0x5ba019c26904a5 0x1415a403786f6 0x10641b6826e8083 0x11600287668087) (w 0x13e40a840498426 0x1824063872f0182 0x14001828306ca 0x19fc3038754809b))) (q (q (w 0xb1c1574053800a 0x12202bc00504be 0x62024c3670506 0x5bc18f4019809e) (w 0x16600280d901e2 0x13201ac0050069 0x156c11e404d846a 0xd841de85dc80bf)) (q (w 0xa0c370826f0f26 0x1b2c01340638592 0x141934027800a 0x1c615c826e80d7) (w 0x1ce4288697069e 0x1e0203cc0050d85 0x145c1ca407b800a 0x14cc31f811080fb)))) (q (q (q (w 0x156236805480ff 0x1fda040c0050855 0x10dc16e83a905da 0x192a041c2830872) (w 0x21622581c902ea 0xf6c11a81d10b99 0x1414180410422 0xbac11a82668083)) (q (w 0x39c0338848810f 0x159c02b86150f26 0x3641b580b904be 0x3c2033c0690506) (w 0xb841314069800a 0x2260bc865f04b2 0x6600282cd0031 0x1b32045c22f02a5))) (q (q (w 0x18142e1408f8506 0x9240f840918bd6 0x24e164801101ee 0x934347812f0221) (w 0x256027816b0a66 0x15242bb82bb0af9 0x1a640fa409f8ae2 0x8a428f813b096a)) (q (w 0x15d4361857b00e6 0x15cc2b685770826 0x1c543c940a1800a 0x10e20c80430802) (w 0x10c01d81730141 0xd3c12e40a18ada 0x1fac2bd82130632 0x15dc20985750d86))))) (q (q (q (q (w 0x119a052c0050076 0x129c09e824d063a 0x20a053c0050022 0x147c28a84b50a6a) (w 0x1042bd864d00e6 0x2942b68173014e 0x7432c40418afa 0x1bdc11b86c505ca)) (q (w 0x224347824b0222 0x10419f87a7027a 0x15cc2be8283014a 0x1ebc135401d8142) (w 0x2541bb85cb0466 0x15c42b980110076 0x1a3c41c81108083 0x10602081a5049a))) (q (q (w 0x10cc2ae82970465 0x145c25a85fd0a7a 0x172c04f851f0a2a 0x15c4008803b012a) (w 0x12c42a540838afa 0x444103857b0f5a 0x1a3c12581c3063a 0x15c204fc13d049a)) (q (w 0xefc438403f807e 0x11ac1ec82110002 0x27c1d8803f0af6 0x15b4041857d0ae2) (w 0xff42144001800a 0x4441038135001e 0x934347824b0af6 0x419f813d0856)))) (q (q (q (w 0x1042be81b30106 0x142b9856d003a 0x7615c807c8003 0x600880010ad5) (w 0x7d410381e3048d 0x93c039851f096a 0x4ec2b686c30af6 0x15c08180050452)) (q (w 0x114109837106da 0x15cc00084130aea 0xfe141856d02e6 0x15cc01f80a50af9) (w 0x3cc11d403f8aee 0xc643ca855d01de 0x44361857b05be 0x104c2ba80050ada))) (q (q (w 0x15cc2bb803f0ae2 0x7201dc03b0002 0x81c40a83570052 0x22c0a9855d0d22) (w 0x10c20785710a92 0x6ca00ec56d0076 0x2442e2834f00e2 0x15ec32682990392)) (q (w 0x23a01fc54b0afa 0x8cc1e985710636 0x89c06881cb0572 0x152c01f831d048e) (w 0x74008800101de 0xfe002813d0076 0x2ac141871d0145 0x5cc1e681f70ae2)))))) (q (q (q (q (q (w 0x142be855d041a 0x17cc29d86468083 0x4ec0fa84df09b2 0x15ec0f686570026) (w 0x40c1af820d0082 0x5cc1d7803f0aba 0x742be856d0002 0x4e008803b0032)) (q (w 0x22436680b90ded 0xf4c00580050506 0xc6400880ef0a96 0x18f409a86568017) (w 0x83400783fd0852 0x15ec005855d06be 0x400987a70856 0x742be856d0076))) (q (q (w 0xf4c042400b800a 0x152c19f857d0af6 0x400880ef0336 0x2c00e856d0076) (w 0x15ec18c80a88003 0x42ae800b067e 0x66c00e857d0ada 0xe82000c03b0016)) (q (w 0x141d2400b800a 0x4e00282b6801f 0x1b6200ec0050a85 0x14259403b800a) (w 0x10600287e2807f 0xcd2022c0050dd1 0x141214057800a 0x1f6002821080e3)))) (q (q (q (w 0xb42041c0050649 0x141c34085800a 0x22e002883c8113 0x1b2047c0050405) (w 0x14400406d800a 0x27e00280c08123 0x15ca002c0050035 0xc04f40018002)) (q (w 0x4a4000401b8506 0x1ab40498382813f 0x17b4022800f0076 0x14c433d403b8592) (w 0x83401488070346 0x157434881c906b2 0x3f407b80ff0a96 0xe3403185710076))) (q (q (w 0x15f42b688810002 0x37a049c09f0af6 0x23c04183630082 0x7bc1f8801c8083) (w 0x18a43f988730fb2 0x10407b80fd0592 0x1f4045401d873e 0x1d8c07640418592)) (q (w 0x74049407d8592 0x132041c0011102 0x532026c36500da 0x152c18883d30392) (w 0x15b400886a90c12 0x15ec0268571067e 0x21c19f404d867e 0x1a4144854a80db))))) (q (q (q (q (w 0x1934036857101f2 0x15ec2b6804d0afa 0x14c00d404d867e 0x13407b801b8506) (w 0x68c04c850a80a7 0x7242b6801107a6 0x15c4348857b0a96 0x3f407b855d00a6)) (q (w 0x20c000833f009a 0x25404b40538ada 0x19343e2406d81b2 0x15cc0368000810f) (w 0x108c29b847c8003 0x44000856a80db 0x132045c1290003 0x1e4000805301b2))) (q (q (w 0x1362bb84130aea 0x14e02686850001 0x8c29b811d0745 0x70c10382d50846) (w 0x4126824b0112 0x1a22047c56d009a 0x8340e484230a6e 0x3dc07e855d0a96)) (q (w 0x14c2be864d011e 0x14e2bd856d0002 0x22c03180d90075 0x4029833f0106) (w 0x1e400e403b809a 0x15ac000804d0076 0x82401440018022 0x71c2ae869106ae)))) (q (q (q (w 0xacc27484550a92 0x15b4021857109ca 0x1004000856f0ae6 0x1ca00ec57b1102) (w 0x15ec39c84ed0be6 0x42b7856d05ae 0x35c17980748053 0xa40718253059a)) (q (w 0x42b785730006 0x15bc10580508007 0x5ac02581268053 0x94c166801f009e) (w 0x15642a5802901b2 0x15ec2b980030366 0x15bc2b6857d0416 0x7420980010aee))) (q (q (w 0x1a5a001c1a90aea 0xed4372401d825a 0x1c5406a4029829e 0x37c24c87e107fa) (w 0x1ac3568679069e 0x68c014403b8afa 0x14f43d3803b0a96 0x139c2748577099e)) (q (w 0x15f4105830d0826 0x15d42b680030252 0x6a400082d70ade 0x202c1ba85768053) (w 0xe001802901b2 0x1140e682350705 0xa616485ed001e 0x15ba001c0030af5))))))) (q (q (q (q (q (q (w 0x1ae40fe403b8002 0x94426c81548087 0x70c39c803a808b 0x109426c848f09ce) (w 0x95427c8809040a 0xfcc00187a7046a 0x15f43b288810506 0x15b40b983af0086)) (q (w 0xee44080030f4e 0xfd413c83fd096d 0xc5c030404b87f6 0xce431b8395051a) (w 0x137c05a850f0be6 0x12c09d81f5007a 0x1b1c2b8820b05be 0x10c177856f0ae6))) (q (q (w 0x15f43b28173075e 0xebc02180010076 0xc44087a70ada 0x94a01dc0030102) (w 0x6a4000803b0032 0x1f643c740199102 0xec3f080228077 0x1e9c195867903fa)) (q (w 0xc440801900fa 0x6606c80408007 0x15ec2b98319008d 0x9b201dc0010352) (w 0xdec03481a307a6 0x151c186403d8af6 0xb7c01e857d010e 0x15ec0d480490ae2)))) (q (q (q (w 0x1a4400a855c807b 0x15b42b7803d0036 0x4001857b04f6 0x24200ac1a90076) (w 0x2cc0fd401b80ce 0x13441d584db0a42 0x44c09d87c900ba 0x5cc046816b02d2)) (q (w 0x6c2b8814d009e 0xb9c2b98319000a 0x9ec00a83b104a6 0xc2b681a90af6) (w 0x14ac03b40058002 0x15f4043820b00de 0xdec02c401b8af6 0x9ec02485710036))) (q (q (w 0xbe42b781a90af6 0x4001856d000a 0x17d400e4005802a 0x5742be84010566) (w 0x6a42bd827b0632 0x26a00ac5730ade 0x1b2003c1a5000e 0x1c2be864d0416)) (q (w 0x15cc00a801f0632 0x15bc0d4857b04f6 0x6941bd8166800f 0xc8c1478044802b) (w 0x17c32284e705e2 0x1934186820b02ba 0x1ac2a580150afa 0x560b9857b082a))))) (q (q (q (q (w 0x132413881070055 0x133400684ad098e 0x2bc05684cf09b2 0x13c40a2805b09ce) (w 0xec400a855d0412 0x15a006c1730af6 0x36407282db05b2 0x1ac042815e802b)) (q (w 0x1c00680d9002a 0x15ec13d856d0ade 0x1400080030352 0x1419f8002800b) (w 0x1403c8002800b 0x1607a80368007 0x57a003c2db0111 0x15ca006c01500d6))) (q (q (w 0x15ac00ac57b006a 0x1d3c0ac401b8006 0x15bc2b9802f0386 0xc2b585770af6) (w 0x155200ec8810002 0x1ec00e401f8006 0x7600e8079003e 0x2402781bf00fd)) (q (w 0x7e40f8253036e 0x400180330ad5 0x15aa00ec01d1102 0x18a400e402b8006) (w 0x76440802b08e6 0xbe2bd80350055 0x564031806b0fc1 0x9c1a780230c8a)))) (q (q (q (w 0x1a142be864d0416 0x15b401785730592 0x74000857b0ade 0x9c03d802a804f) (w 0xac010802b002e 0xae2af8110804f 0x3c072832d0045 0x15bc16480070bda)) (q (w 0x36400e801b000f 0xca007c001004e 0x3c2108269001a 0x9c2b5801d0002) (w 0x1c400f400d8006 0x74000846d0032 0xc013856b001a 0x40cc802a8003))) (q (q (w 0x15ac00e800d00aa 0xc2b580170006 0xc7c00280b08003 0x2001c0d90c16) (w 0xfc3cf40058436 0x52c31d828302d2 0xa0c2b183af0002 0x87c000400d8002)) (q (w 0x660a58000801f 0x200dc0bf0001 0x7fc000401d817a 0x8e1128000803f) (w 0x2013c2230001 0x1eec000402b8c42 0xce3948000805f 0x201ac0390001)))))) (q (q (q (q (q (w 0x4cc00040378f12 0xee40980008073 0x201ec6030001 0x1704000403f90d6) (w 0x10e23180008083 0x2022c5bd0001 0x16b400040478f9a 0x12e36780008093)) (q (w 0x2026c51d0001 0xc4000404f813a 0x1460ec80008063 0x2029c7910001) (w 0xe4024400190f6 0x12610782528073 0x12c0b482a31029 0xa7c016404b8032))) (q (q (w 0x15f401c82d70ade 0x12c2bd856b0d8e 0x1a2a016c00d1102 0x6401680250cd2) (w 0x122016c5731102 0x6401680d9008a 0xb403d8015005b 0x444013803a802b)) (q (w 0x640d08880804f 0x14001402d802a 0x1e06c80068007 0x44408b87cf0371) (w 0x7c011800f0e46 0x1f8429140238032 0x44400580650066 0x1ab407d87230186)))) (q (q (q (w 0xa2005c2c900d2 0x2c107803f0202 0x58401180510f4a 0xa440008041003e) (w 0x5c1d780470526 0x5440f8011001a 0x9a000c019005a 0x13402980010f72)) (q (w 0xf04015400b8032 0x40058051004a 0x442005c001067e 0x2c3dc80530376) (w 0x1912005c0190002 0x15f4326855d06b2 0x362b782d70ae2 0xe002800305cd))) (q (q (w 0x1600e801b0011 0xd40b686a10025 0x26021802f0062 0x24027800f05ed) (w 0x42238005007a 0x702007c0190016 0x3c008c0250432 0x111c002803d0012)) (q (w 0x3e00c800b0002 0x4e00084470079 0x2410380370019 0x111c002804b0026) (w 0x6400787b90016 0x44004400d8002 0x111c002803d0006 0x3400c800b0002))))) (q (w 0x1c00982e68007 0x3406c8003008a 0x419f80190016 0x403c80010042) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h23 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1496 u95 95) u125 125),(R u117 Z2781 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z498,(R u117 Z1886 117),Z3111,Z498⟩,⟨(R Z824 u79 79),(R u98 Z2160 98),Z3718,(R Z824 u79 79)⟩,⟨Z1271,Z2377,Z4044,Z1271⟩⟩,⟨⟨Z185,Z1534,(R u55 Z2869 55),Z185⟩,⟨Z613,(R u103 Z1986 103),(R (R Z3226 u125 125) u128 128),Z613⟩,⟨(R u87 Z961 87),Z2242,Z3773,(R u87 Z961 87)⟩,⟨(R u82 Z1331 82),(R Z2482 u128 128),Z4127,(R u82 Z1331 82)⟩⟩,⟨⟨Z275,(R (R Z1631 u31 31) u64 64),(R Z2959 u125 125),Z275⟩,⟨(R Z665 u79 79),(R u103 Z2041 103),Z3493,(R Z665 u79 79)⟩,⟨(R u87 Z1052 87),Z2303,Z3876,(R u87 Z1052 87)⟩,⟨(R Z1393 u95 95),Z2635,(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),(R u103 Z1791 103),(R Z3013 u114 114),(R u1 Z417 1)⟩,⟨Z792,Z2096,Z3596,Z792⟩,⟨(R u82 Z1120 82),Z2356,Z3946,(R u82 Z1120 82)⟩,⟨Z1430,Z2682,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1503,(R u117 Z2788 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 Z521 43),(R u117 Z1898 117),(R Z3119 u128 128),(R u43 Z521 43)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3733,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1280,(R u127 (R u103 Z2416 103) 127),Z4055,Z1280⟩⟩,⟨⟨(R u1 Z200 1),Z1539,(R (R (R Z2907 u88 88) u119 119) u128 128),(R u1 Z200 1)⟩,⟨Z617,(R u103 Z1997 103),Z3317,Z617⟩,⟨(R u18 Z971 18),Z2265,Z3835,(R u18 Z971 18)⟩,⟨Z1341,Z2488,Z4135,Z1341⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1655 u95 95) u128 128),Z2965,(R u103 Z330 103)⟩,⟨Z678,(R u103 Z2045 103),Z3524,Z678⟩,⟨(R u87 Z1063 87),(R Z2326 u125 125),(R (R Z3897 u15 15) u79 79),(R u87 Z1063 87)⟩,⟨Z1404,(R Z2642 u119 119),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1827 98),(R u127 Z3045 127),(R u65 Z443 65)⟩,⟨Z796,(R (R Z2112 u97 97) u107 107),Z3615,Z796⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2361,Z3960,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨Z1437,(R Z2697 u114 114),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1516,(R Z2805 u114 114),(R u65 Z125 65)⟩,⟨Z546,(R u98 Z1936 98),Z3177,Z546⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2223,Z3741,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1293 18),(R (R Z2456 u47 47) u64 64),Z4062,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1545,Z2912,(R u65 Z231 65)⟩,⟨Z628,(R (R u103 Z2007 103) u119 119),Z3333,Z628⟩,⟨(R u82 Z999 82),Z2269,Z3859,(R u82 Z999 82)⟩,⟨Z1369,Z2594,Z4140,Z1369⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2994,(R u103 (R u87 Z342 87) 103)⟩,⟨Z700,Z2052,Z3574,Z700⟩,⟨(R u18 Z1077 18),Z2330,Z3925,(R u18 Z1077 18)⟩,⟨Z1421,Z2647,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1837 98),(R u127 Z3057 127),(R u65 Z450 65)⟩,⟨Z816,(R u34 Z2128 34),Z3620,Z816⟩,⟨Z1235,Z2365,(R (R Z3971 u15 15) u79 79),Z1235⟩,⟨Z1444,(R u117 Z2736 117),Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1529,(R u55 Z2862 55),(R u65 Z130 65)⟩,⟨Z588,(R u98 Z1943 98),(R (R Z3201 u61 61) u64 64),Z588⟩,⟨(R u87 Z949 87),(R u43 Z2229 43),Z3760,(R u87 Z949 87)⟩,⟨(R u82 Z1323 82),Z2462,Z4075,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1552,(R (R Z2935 u59 59) u61 61),(R u65 Z238 65)⟩,⟨Z651,Z2011,Z3437,Z651⟩,⟨(R Z1021 u88 88),(R (R Z2297 u47 47) u61 61),Z3866,(R Z1021 u88 88)⟩,⟨(R Z1388 u95 95),(R u55 Z2613 55),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R Z403 u88 88),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3001,(R Z403 u88 88)⟩,⟨Z777,Z2056,Z3589,Z777⟩,⟨(R u18 Z1089 18),Z2339,Z3938,(R u18 Z1089 18)⟩,⟨Z1426,Z2678,Z1426,Z1426⟩⟩,⟨⟨Z486,Z1852,(R (R Z3092 u59 59) u64 64),Z486⟩,⟨Z820,(R u98 Z2152 98),Z3651,Z820⟩,⟨Z1264,Z2370,(R (R Z3978 u15 15) u79 79),Z1264⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R u117 Z2751 117) u125 125),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1497 u95 95) u125 125),(R u117 Z2782 117),(R u65 Z24 65)⟩,⟨(R Z510 u66 66),(R u117 (R u103 Z1892 103) 117),Z3112,(R Z510 u66 66)⟩,⟨(R Z825 u79 79),(R u98 Z2161 98),Z3719,(R Z825 u79 79)⟩,⟨Z1273,Z2380,Z4046,Z1273⟩⟩,⟨⟨(R Z189 u66 66),Z1535,Z2872,(R Z189 u66 66)⟩,⟨Z614,(R u103 Z1988 103),(R (R Z3227 u125 125) u128 128),Z614⟩,⟨(R u87 Z962 87),Z2243,Z3816,(R u87 Z962 87)⟩,⟨(R u82 Z1332 82),(R Z2484 u128 128),Z4129,(R u82 Z1332 82)⟩⟩,⟨⟨Z288,Z1644,(R Z2960 u125 125),Z288⟩,⟨(R Z666 u79 79),(R u103 Z2042 103),Z3495,(R Z666 u79 79)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2313,Z3878,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1394,Z2636,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1796 u97 97) u107 107),(R Z3015 u114 114),(R u65 Z434 65)⟩,⟨Z793,Z2100,Z3602,Z793⟩,⟨(R u82 Z1121 82),Z2357,Z3951,(R u82 Z1121 82)⟩,⟨Z1432,Z2690,Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1504,(R u117 Z2789 117),(R u1 Z91 1)⟩,⟨(R u43 Z522 43),Z1905,(R Z3120 u128 128),(R u43 Z522 43)⟩,⟨(R u82 Z906 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3735,(R u82 Z906 82)⟩,⟨(R Z1282 u81 81),(R u127 (R u103 Z2422 103) 127),Z4056,(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1540,(R (R Z2908 u88 88) u119 119),(R u1 Z211 1)⟩,⟨Z618,(R u103 Z1999 103),Z3318,Z618⟩,⟨(R u18 Z981 18),Z2266,Z3837,(R u18 Z981 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4137,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2966,(R u87 Z332 87)⟩,⟨Z690,(R u103 Z2046 103),Z3525,Z690⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z2327 u125 125),(R (R Z3919 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1407,(R Z2643 u119 119),Z1407,Z1407⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),(R u127 Z3049 127),(R u65 Z446 65)⟩,⟨Z797,(R (R Z2114 u97 97) u107 107),Z3616,Z797⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2362,(R (R Z3964 u15 15) u79 79),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨Z1438,(R Z2699 u114 114),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1525,(R u63 (R u55 Z2811 55) 63),(R u65 Z126 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64),(R (R Z560 u79 79) u107 107)⟩,⟨Z917,(R u43 Z2224 43),Z3756,Z917⟩,⟨(R u18 Z1303 18),(R (R Z2458 u47 47) u64 64),Z4064,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1546,Z2922,(R u65 Z232 65)⟩,⟨Z637,(R (R u103 Z2008 103) u119 119),Z3337,Z637⟩,⟨(R u82 Z1000 82),(R Z2271 u107 107),Z3860,(R u82 Z1000 82)⟩,⟨Z1370,(R u55 Z2600 55),Z4157,Z1370⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R u98 Z1735 98),Z2995,(R u103 (R u87 Z345 87) 103)⟩,⟨Z719,Z2053,Z3575,Z719⟩,⟨(R u18 Z1082 18),Z2331,Z3930,(R u18 Z1082 18)⟩,⟨Z1423,Z2655,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1838 98),(R u127 Z3062 127),(R u65 Z452 65)⟩,⟨Z817,(R u98 Z2145 98),Z3632,Z817⟩,⟨Z1248,Z2367,(R (R Z3972 u15 15) u79 79),Z1248⟩,⟨Z1447,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1447,Z1447⟩⟩⟩,⟨⟨⟨Z139,Z1530,(R u55 Z2863 55),Z139⟩,⟨Z590,(R u98 Z1948 98),Z3221,Z590⟩,⟨(R u87 Z950 87),(R u43 Z2230 43),Z3762,(R u87 Z950 87)⟩,⟨(R u82 Z1325 82),Z2465,Z4076,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1628 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),(R u65 Z239 65)⟩,⟨Z652,Z2031,Z3439,Z652⟩,⟨Z1023,(R (R Z2299 u47 47) u61 61),Z3873,Z1023⟩,⟨(R Z1389 u95 95),Z2624,(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R Z404 u88 88),Z1746,Z3003,(R Z404 u88 88)⟩,⟨Z789,Z2057,Z3591,Z789⟩,⟨(R u82 Z1107 82),Z2341,Z3939,(R u82 Z1107 82)⟩,⟨Z1427,Z2679,Z1427,Z1427⟩⟩,⟨⟨Z488,(R (R (R Z1875 u33 33) u39 39) u53 53),(R (R Z3093 u59 59) u64 64),Z488⟩,⟨Z821,(R u98 Z2154 98),Z3661,Z821⟩,⟨Z1265,Z2371,(R (R Z3979 u15 15) u79 79),Z1265⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1499 u95 95) u125 125),(R u117 Z2783 117),(R u65 Z25 65)⟩,⟨Z512,(R u103 Z1893 103),Z3113,Z512⟩,⟨(R Z827 u79 79),(R u98 Z2163 98),Z3722,(R Z827 u79 79)⟩,⟨Z1274,Z2381,Z4048,Z1274⟩⟩,⟨⟨(R Z190 u66 66),Z1536,Z2897,(R Z190 u66 66)⟩,⟨Z615,(R u103 Z1989 103),(R u127 Z3258 127),Z615⟩,⟨Z963,Z2261,Z3823,Z963⟩,⟨(R u82 Z1334 82),(R Z2485 u128 128),Z4130,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1653 u88 88) u95 95),(R Z2961 u125 125),(R Z296 u66 66)⟩,⟨(R Z667 u79 79),(R u103 Z2043 103),Z3498,(R Z667 u79 79)⟩,⟨(R u117 Z1058 117),Z2315,Z3879,(R u117 Z1058 117)⟩,⟨Z1400,Z2640,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1812 34),(R Z3016 u114 114),(R u65 Z437 65)⟩,⟨Z794,Z2109,Z3613,Z794⟩,⟨(R u87 Z1167 87),Z2358,Z3952,(R u87 Z1167 87)⟩,⟨Z1433,Z2691,Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1510,Z2793,(R u1 Z102 1)⟩,⟨(R u43 Z532 43),(R u34 Z1906 34),(R Z3122 u128 128),(R u43 Z532 43)⟩,⟨(R u82 Z907 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3737,(R u82 Z907 82)⟩,⟨(R Z1285 u81 81),Z2435,Z4059,(R Z1285 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),Z1541,(R (R (R Z2909 u88 88) u119 119) u128 128),(R u1 Z212 1)⟩,⟨Z624,(R u103 Z2002 103),Z3325,Z624⟩,⟨(R u18 Z986 18),Z2267,Z3840,(R u18 Z986 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u117 Z2525 117),Z4138,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2978,(R u103 Z333 103)⟩,⟨Z694,(R u103 Z2047 103),Z3553,Z694⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z2328 u125 125),Z3923,(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1412,(R Z2645 u119 119),Z1412,Z1412⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1829 98),(R u127 Z3051 127),(R u65 Z447 65)⟩,⟨Z814,(R (R Z2116 u97 97) u107 107),Z3618,Z814⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2363,(R (R Z3965 u15 15) u79 79),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1439,(R u117 Z2732 117),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1527,Z2859,(R u65 Z127 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1938 98),(R (R Z3199 u61 61) u64 64),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R Z940 u17 17) u23 23),(R u43 Z2226 43),Z3758,(R (R Z940 u17 17) u23 23)⟩,⟨(R u82 Z1316 82),(R (R Z2459 u47 47) u64 64),Z4069,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1548,(R (R Z2933 u59 59) u61 61),(R u65 Z233 65)⟩,⟨Z638,(R (R u103 Z2009 103) u119 119),Z3339,Z638⟩,⟨(R u82 Z1011 82),(R Z2273 u107 107),Z3861,(R u82 Z1011 82)⟩,⟨Z1371,(R u55 Z2601 55),Z4164,Z1371⟩⟩,⟨⟨(R Z400 u88 88),(R u98 Z1736 98),Z2997,(R Z400 u88 88)⟩,⟨Z720,Z2054,Z3578,Z720⟩,⟨(R u18 Z1083 18),Z2332,Z3931,(R u18 Z1083 18)⟩,⟨Z1424,Z2656,Z1424,Z1424⟩⟩,⟨⟨Z455,(R u98 Z1839 98),(R Z3068 u107 107),Z455⟩,⟨Z818,(R u98 Z2148 98),Z3639,Z818⟩,⟨(R Z1259 u17 17),Z2368,(R (R Z3975 u15 15) u79 79),(R Z1259 u17 17)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R u117 Z2748 117) u119 119) u125 125),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z172,Z1532,(R u55 Z2865 55),Z172⟩,⟨Z598,(R u98 Z1950 98),(R (R Z3224 u125 125) u128 128),Z598⟩,⟨Z952,(R u43 Z2231 43),Z3763,Z952⟩,⟨(R u82 Z1328 82),Z2476,Z4078,(R u82 Z1328 82)⟩⟩,⟨⟨Z244,(R (R Z1629 u31 31) u64 64),Z2947,Z244⟩,⟨Z663,(R u103 Z2039 103),Z3452,Z663⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R Z2300 u47 47) u61 61),Z3874,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨(R Z1390 u95 95),Z2628,(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z1769 u33 33) u39 39),Z3004,(R Z405 u88 88)⟩,⟨Z790,Z2064,Z3593,Z790⟩,⟨(R u82 Z1108 82),Z2343,(R (R Z3940 u15 15) u79 79),(R u82 Z1108 82)⟩,⟨Z1428,Z2680,Z1428,Z1428⟩⟩,⟨⟨Z489,(R u103 Z1880 103),(R (R Z3094 u59 59) u64 64),Z489⟩,⟨Z822,(R u98 Z2157 98),Z3670,Z822⟩,⟨Z1267,Z2374,(R (R Z3980 u15 15) u79 79),Z1267⟩,⟨Z1478,Z2753,Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1500,(R u117 Z2787 117),(R u65 Z28 65)⟩,⟨(R u43 Z516 43),(R u117 (R u103 Z1894 103) 117),(R Z3118 u128 128),(R u43 Z516 43)⟩,⟨(R u18 Z890 18),(R u43 Z2174 43),Z3724,(R u18 Z890 18)⟩,⟨Z1277,(R u127 Z2411 127),Z4050,Z1277⟩⟩,⟨⟨(R Z191 u66 66),Z1538,(R (R Z2906 u119 119) u128 128),(R Z191 u66 66)⟩,⟨Z616,(R u103 Z1993 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z616⟩,⟨(R Z967 u81 81),Z2262,Z3833,(R Z967 u81 81)⟩,⟨Z1337,(R Z2486 u128 128),Z4132,Z1337⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z2964 u125 125),(R Z298 u66 66)⟩,⟨(R Z668 u79 79),(R u103 Z2044 103),Z3505,(R Z668 u79 79)⟩,⟨(R u117 Z1059 117),(R Z2323 u125 125),Z3881,(R u117 Z1059 117)⟩,⟨Z1401,(R Z2641 u119 119),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1826 98),(R Z3017 u114 114),(R u65 Z441 65)⟩,⟨Z795,(R (R Z2111 u97 97) u107 107),Z3614,Z795⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2359,Z3958,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨Z1436,(R Z2696 u114 114),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1513,Z2794,(R u1 Z103 1)⟩,⟨Z541,(R u34 Z1922 34),(R Z3123 u128 128),Z541⟩,⟨(R u82 Z910 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3739,(R u82 Z910 82)⟩,⟨(R Z1286 u81 81),Z2448,Z4061,(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),Z1542,(R (R (R Z2910 u88 88) u119 119) u128 128),(R u65 Z221 65)⟩,⟨Z626,(R (R u103 Z2005 103) u119 119),Z3327,Z626⟩,⟨(R u82 Z998 82),Z2268,Z3858,(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4139,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R u34 Z1719 34),Z2992,(R u103 (R u87 Z336 87) 103)⟩,⟨Z695,Z2051,Z3572,Z695⟩,⟨(R u117 Z1069 117),Z2329,Z3924,(R u117 Z1069 117)⟩,⟨Z1413,(R Z2646 u119 119),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1836 98),(R u127 Z3055 127),(R u65 Z449 65)⟩,⟨Z815,Z2117,Z3619,Z815⟩,⟨Z1202,Z2364,(R (R Z3966 u15 15) u79 79),Z1202⟩,⟨Z1440,(R u117 Z2733 117),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1528,(R u55 Z2860 55),(R u65 Z128 65)⟩,⟨Z565,(R u98 Z1942 98),(R (R Z3200 u61 61) u64 64),Z565⟩,⟨(R u87 Z948 87),(R u43 Z2228 43),Z3759,(R u87 Z948 87)⟩,⟨(R u82 Z1319 82),(R (R Z2460 u47 47) u64 64),Z4073,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1551,(R (R Z2934 u59 59) u61 61),(R u65 Z237 65)⟩,⟨Z650,(R (R u103 Z2010 103) u119 119),Z3341,Z650⟩,⟨(R u82 Z1012 82),Z2276,Z3864,(R u82 Z1012 82)⟩,⟨Z1381,(R u55 Z2606 55),Z1381,Z1381⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z1739 98),Z2998,(R Z402 u88 88)⟩,⟨Z722,Z2055,Z3579,Z722⟩,⟨(R u18 Z1087 18),Z2333,Z3936,(R u18 Z1087 18)⟩,⟨Z1425,Z2664,Z1425,Z1425⟩⟩,⟨⟨Z459,(R u98 Z1840 98),Z3071,Z459⟩,⟨Z819,(R u98 Z2151 98),Z3649,Z819⟩,⟨Z1262,Z2369,(R (R Z3977 u15 15) u79 79),Z1262⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R u117 Z2750 117) u119 119) u125 125),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨Z184,Z1533,(R u55 Z2866 55),Z184⟩,⟨Z612,(R u103 Z1985 103),(R (R Z3225 u125 125) u128 128),Z612⟩,⟨(R u87 Z960 87),(R u43 Z2233 43),Z3764,(R u87 Z960 87)⟩,⟨(R u82 Z1329 82),Z2479,Z4124,(R u82 Z1329 82)⟩⟩,⟨⟨Z262,(R (R Z1630 u31 31) u64 64),Z2948,Z262⟩,⟨Z664,(R u103 Z2040 103),Z3488,Z664⟩,⟨(R u87 Z1051 87),(R (R Z2302 u47 47) u61 61),Z3875,(R u87 Z1051 87)⟩,⟨(R Z1392 u95 95),Z2630,(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨Z406,(R u103 Z1778 103),Z3007,Z406⟩,⟨Z791,(R u43 Z2076 43),Z3595,Z791⟩,⟨(R u82 Z1109 82),Z2345,Z3945,(R u82 Z1109 82)⟩,⟨Z1429,Z2681,Z1429,Z1429⟩⟩,⟨⟨Z497,(R u117 (R u103 Z1881 103) 117),(R (R Z3096 u59 59) u64 64),Z497⟩,⟨Z823,(R u98 Z2158 98),Z3716,Z823⟩,⟨Z1268,Z2375,Z4034,Z1268⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2776 u50 50) u53 53),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
