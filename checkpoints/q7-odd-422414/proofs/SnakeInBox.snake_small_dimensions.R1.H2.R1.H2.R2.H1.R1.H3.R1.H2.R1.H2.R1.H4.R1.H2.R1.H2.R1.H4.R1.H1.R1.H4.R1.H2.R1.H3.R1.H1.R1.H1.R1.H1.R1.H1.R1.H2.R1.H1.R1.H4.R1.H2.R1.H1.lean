import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2456429 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874339) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 1080978823225868432) (lf 1117027414004498612)) (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 101167352135830) (lf 66526963769431) (lf 3195173)) (node (lf 119309428007063) (lf 1507488) (lf 53332555735073) (lf 3391835)) (node (lf 1368227) (lf 120410416455883) (lf 1630362445917470762) (lf 11678122000))) (node (node (node (lf 9597689991) (lf 1425504) (lf 9597689991) (lf 9597689991)) (lf 32439284441139) (lf 133604958691475) (lf 1990891)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 12416639145) (lf 136903762043033) (lf 3359031)) (node (lf 6107127827) (lf 56630687899719) (lf 827491) (lf 3359079)) (node (lf 56628540153895) (lf 7315628109) (lf 7584194637) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 6863008549520194945170) (lf 7852433429) (lf 1056889)) (node (node (lf 99516339626131) (lf 16107044965) (lf 99516339626131) (lf 99516339626131)) (lf 32439015923739) (lf 14698569931) (lf 3326269)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 128108608413863) (lf 3506545)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 16175169768) (lf 10469269532))) (node (node (node (lf 95118293049483) (lf 136351925076026) (lf 95118293049483) (lf 95118293049483)) (lf 12685058197) (lf 12617996333166656897046) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 4094074909) (lf 105180088500219139439820828) (lf 3342667)) (node (lf 2214830097) (lf 14027399305) (lf 108807751456828358694338600) (lf 3375485)) (node (lf 102816082665643) (lf 53331750412305) (lf 16309313747) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 16107044899) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 63228026200147) (lf 66528306077785)) (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 31339772813337) (lf 66526963769429) (lf 3211559)) (node (lf 6789122479188201341064) (lf 680003) (lf 106390194929471084095471648) (lf 3244381)) (node (lf 434221) (lf 120410416439435) (lf 15906726091) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 15704899690) (lf 11208351879) (lf 11208351879)) (lf 63225878470707) (lf 1089990970954121427) (lf 1925307)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 136901614297241) (lf 977398781112287384) (lf 3506487)) (node (lf 85232590957988797898440714) (lf 56630687883271) (lf 1876195) (lf 3539303)) (node (lf 100617059377319) (lf 13758980237) (lf 132507057873101) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 4094074931) (lf 14295916693) (lf 8658034785)) (node (node (lf 954862087250813074) (lf 16643981413) (lf 954862087250813074) (lf 954862087250813074)) (lf 1414162721943142426) (lf 53332555817037) (lf 3195205)) (node (lf 8117414157133615890572) (lf 5973286983) (lf 1044962122311188646) (lf 3424627)) (node (lf 7046832169) (lf 114912858300615) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 918828891648401546) (lf 786499) (lf 918828891648401546) (lf 918828891648401546)) (lf 31339772698647) (lf 119311441748119) (lf 3244303)) (node (lf 118209782145171) (lf 12685107373) (lf 121510666272924) (lf 3490127)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 132506789404841) (lf 3506557)) (node (lf 129205167055019) (lf 62128917192777) (lf 2007157) (lf 12215148598)))) (node (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 11745444006) (lf 63228026183699) (lf 13872528070709319761976)) (node (node (lf 720655664502898824) (lf 126458199326806) (lf 720655664502898824) (lf 720655664502898824)) (lf 66524279136281) (lf 53332287234073) (lf 3244331)) (node (lf 7969822190145161560200) (lf 1679561) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 1417385) (lf 1053962173263995018) (lf 15772442795) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 92487031319405306755432466) (lf 1089990970954113170) (lf 7852630077)) (node (node (lf 12013723795) (lf 15704342624) (lf 12013723795) (lf 12013723795)) (lf 12416524441) (lf 1794139) (lf 3309881)) (node (lf 120407060603019) (lf 118211393167559) (lf 1892455) (lf 3391851)) (node (lf 100617059360903) (lf 15906611405) (lf 1067481769849749676) (lf 10201333784))) (node (node (node (lf 11476770955) (lf 119859250413626) (lf 11476770955) (lf 11476770955)) (lf 7852236853) (lf 16443416725) (lf 3195139)) (node (node (lf 1677910023) (lf 133056342933606) (lf 1677910023) (lf 1677910023)) (lf 12550824107) (lf 6241869901) (lf 3342661)) (node (lf 1812127759) (lf 7047159881) (lf 66528037642343) (lf 3252619)) (node (lf 15637749927) (lf 114363102478534) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 5301739535) (lf 16107044931) (lf 5301739535) (lf 5301739535)) (lf 1396146674501730326) (lf 972895731106496662) (lf 3522845)) (node (lf 963870386017198226) (lf 12685058205) (lf 794719) (lf 3342675)) (node (lf 10805813401) (lf 58829979623499) (lf 136905372803241) (lf 3408255)) (node (lf 8633913990596238000266) (lf 132505178595533) (lf 7852679253) (lf 13825064995)))) (node (node (node (node (lf 4764852231) (lf 1425475) (lf 4764852231) (lf 4764852231)) (lf 96218677297294) (lf 120410953392339) (lf 136905574121688)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 11511308765289616048152) (lf 136903762043093) (lf 3211569)) (node (lf 3959660571) (lf 125358554317000) (lf 1053968771944571042) (lf 3539297)) (node (lf 1876141) (lf 7315497035) (lf 7584194667) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 119858981978166) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816485367955) (lf 7852433491) (lf 1711438234930348092)) (node (node (lf 14161436819) (lf 15435874405) (lf 14161436819) (lf 14161436819)) (lf 9150418326558640242840) (lf 12765570287955625001034) (lf 3473723)) (node (lf 1286173) (lf 118211393151111) (lf 1612345848116068390) (lf 3375473)) (node (lf 8486285992611741450374) (lf 44535523139655) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 16443154611) (lf 48934106587159) (lf 3326211)) (node (node (lf 5838659603) (lf 136355146301546) (lf 5838659603) (lf 5838659603)) (lf 4094124085) (lf 6510321741) (lf 3424585)) (node (lf 1288081172622131214) (lf 15638012103) (lf 66527500754985) (lf 3506553)) (node (lf 58827831877675) (lf 1712209) (lf 16443662563) (lf 126454307012636))) (node (node (node (lf 96216999387275) (lf 13825212494) (lf 96216999387275) (lf 96216999387275)) (lf 101717107859607) (lf 1777753) (lf 3473695)) (node (lf 101715094462613) (lf 12617973920) (lf 6376054863) (lf 3490135)) (node (lf 319523) (lf 58829979607051) (lf 1925227) (lf 3539327)) (node (lf 7315234859) (lf 132505178595473) (lf 112434528969722038816768052) (lf 14631067738))))) (node (node (node (node (node (lf 1138823) (lf 15436374118) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 1728595) (lf 1103514964915290292)) (node (node (lf 113811198697611) (lf 131955220676686) (lf 113811198697611) (lf 113811198697611)) (lf 101167352037526) (lf 53332287348761) (lf 3227941)) (node (lf 119307280490633) (lf 12617973920) (lf 53332287299617) (lf 3440987)) (node (lf 1400995) (lf 129206509478091) (lf 1630362445917274154) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 1425509) (lf 11208302727) (lf 11208302727)) (lf 63225610018867) (lf 133605361377491) (lf 1990875)) (node (node (lf 3422773267) (lf 128657491050586) (lf 3422773267) (lf 3422773267)) (lf 12416639129) (lf 136903762026649) (lf 3408183)) (node (lf 3959644171) (lf 56630687948871) (lf 860261) (lf 3408231)) (node (lf 56628540137479) (lf 7315496973) (lf 7584194605) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 8929043885775664726162) (lf 14564368595) (lf 1056881)) (node (node (lf 117108525670547) (lf 16108003440) (lf 117108525670547) (lf 117108525670547)) (lf 1414163272303001642) (lf 990912328639266970) (lf 3350935)) (node (lf 8117414157133615939732) (lf 1035945575462789254) (lf 127008828350631) (lf 3539313)) (node (lf 2751782921) (lf 12322848423588720623630) (lf 16175169744) (lf 10940022812))) (node (node (node (lf 112710479093899) (lf 13825065027) (lf 112710479093899) (lf 112710479093899)) (lf 16443220149) (lf 12617996333166656798742) (lf 3547567)) (node (lf 118207768879251) (lf 4094009373) (lf 121510733455517) (lf 3359055)) (node (lf 6509830173) (lf 15638143177) (lf 108807751488355205353373736) (lf 3391869)) (node (lf 96218878664843) (lf 62127843434513) (lf 16309313715) (lf 1425443)))) (node (node (node (node (lf 1335435) (lf 16107462768) (lf 1335435) (lf 1335435)) (lf 15906218125) (lf 63228026216531) (lf 13872528070710125199448)) (node (node (lf 44533509398543) (lf 14362083414) (lf 44533509398543) (lf 44533509398543)) (lf 66524279136309) (lf 53332287332377) (lf 3260711)) (node (lf 7969822190145161576596) (lf 811075) (lf 106390194929471083827036192) (lf 3318163)) (node (lf 10773348927599370633250) (lf 129206509461643) (lf 15906726059) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 16107552880) (lf 13355835527) (lf 13355835527)) (lf 63225610002451) (lf 981902380739747986) (lf 1794235)) (node (node (lf 12013707411) (lf 827488) (lf 12013707411) (lf 12013707411)) (lf 12416622745) (lf 1117012018962530456) (lf 3522871)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 1908965) (lf 3178857)) (node (lf 127005338443943) (lf 14832771277) (lf 132507057873069) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 7852171315) (lf 14832836821) (lf 8657969249)) (node (node (lf 954862087519248530) (lf 16644874360) (lf 954862087519248530) (lf 954862087519248530)) (lf 103916399648939) (lf 6510321755) (lf 3227973)) (node (lf 2214813719) (lf 7047028807) (lf 127558852591782) (lf 3506547)) (node (lf 7046897705) (lf 114912858300559) (lf 64329148555347) (lf 10469531676))) (node (node (node (lf 1171471) (lf 1876035) (lf 1171471) (lf 1171471)) (lf 30239992635415) (lf 119311441649815) (lf 3211543)) (node (lf 118209782145159) (lf 12685107357) (lf 6510338139) (lf 3539279)) (node (lf 53328528777241) (lf 1663051) (lf 136904835915977) (lf 3539325)) (node (lf 129204361715851) (lf 53331750363153) (lf 8121131123) (lf 12482723875)))) (node (node (node (node (lf 1006706695) (lf 16644333688) (lf 1006706695) (lf 1006706695)) (lf 96218677297294) (lf 102157552558725185994768402) (lf 136905641238713)) (node (node (lf 936828446616682632) (lf 128657222615126) (lf 936828446616682632) (lf 936828446616682632)) (lf 66524279119897) (lf 66526963769369) (lf 3309867)) (node (lf 1269787) (lf 1745097) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 1482921) (lf 1679437) (lf 15772246187) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 102816619602099) (lf 1744981) (lf 7852499005)) (node (node (lf 14161207443) (lf 16107044960) (lf 14161207443) (lf 14161207443)) (lf 16711622825) (lf 51133398278171) (lf 3359035)) (node (lf 981886983818403986) (lf 127007486189767) (lf 57731273482311) (lf 3457387)) (node (lf 127005875364007) (lf 14832738445) (lf 1974385) (lf 10201374744))) (node (node (node (lf 10403045515) (lf 12483035194) (lf 10403045515) (lf 10403045515)) (lf 12416622771) (lf 9003002018649834406036) (lf 3227907)) (node (node (lf 3691192343) (lf 136354877866086) (lf 3691192343) (lf 3691192343)) (lf 12550758555) (lf 6241869853) (lf 3162439)) (node (lf 1288047087359016974) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3375481)) (node (lf 15637881001) (lf 114363102478478) (lf 1666395641519816754) (lf 10469769244))) (node (node (node (lf 5301723147) (lf 16241279043) (lf 5301723147) (lf 5301723147)) (lf 1396146124410372118) (lf 118761685926038) (lf 3359007)) (node (lf 963870386017198214) (lf 12684992669) (lf 6376087639) (lf 3359063)) (node (lf 10805813393) (lf 58829979639883) (lf 8855486620552901755048) (lf 3441023)) (node (lf 1417261) (lf 114912858316945) (lf 7852679221) (lf 13825761358)))) (node (node (node (node (lf 2617434119) (lf 13825851470) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 1543675923) (lf 14630518874) (lf 1543675923) (lf 1543675923)) (lf 12416639157) (lf 119311441764505) (lf 3244337)) (node (lf 6107144219) (lf 1630279) (lf 1089997568963535010) (lf 3162467)) (node (lf 1876149) (lf 6241787981) (lf 62129722712109) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 12214599734) (lf 1138699) (lf 1138699)) (lf 102816619585683) (lf 6241853525) (lf 1711438234393477180)) (node (node (lf 7748434236364146507923) (lf 15436914790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 12765570287955625000986) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 127007486173319) (lf 1612345298024710182) (lf 3408241)) (node (lf 8486322021408760414342) (lf 44535523139599) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 12685090997) (lf 48934106488855) (lf 3350935)) (node (node (lf 3691175943) (lf 133057014022256) (lf 3691175943) (lf 3691175943)) (lf 33539064438813) (lf 53332555702301) (lf 3162443)) (node (lf 1288081172219478030) (lf 13490512009) (lf 66528037642313) (lf 3539321)) (node (lf 58827831861259) (lf 53331750412365) (lf 16443662515) (lf 128653330300956))) (node (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 100617327796375) (lf 53332287348821) (lf 3490079)) (node (lf 101715631349911) (lf 1540280) (lf 778327) (lf 3539287)) (node (lf 352291) (lf 99739700883462732043010058) (lf 59930565173323) (lf 83572547584016)) (node (lf 4094042157) (lf 132505178579089) (lf 136905641320661) (lf 786467))))) (node (node (node (node (node (lf 1204359) (lf 15704342563) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 50033618231379) (lf 1117027413064843444)) (node (node (lf 113811198697607) (lf 133054732320846) (lf 113811198697607) (lf 113811198697607)) (lf 100617260679318) (lf 66526426882121) (lf 3309861)) (node (lf 101715631349897) (lf 581699) (lf 106390194929471084095537232) (lf 3490139)) (node (lf 1466531) (lf 113813212455051) (lf 1630361895557480490) (lf 102264245534736))) (node (node (node (lf 13355786375) (lf 1876142) (lf 13355786375) (lf 13355786375)) (lf 63225878454323) (lf 120410953375891) (lf 1990843)) (node (node (lf 5570256915) (lf 131956025983066) (lf 5570256915) (lf 5570256915)) (lf 16711622839) (lf 136903761928345) (lf 3424567)) (node (lf 6107127819) (lf 47834057990151) (lf 893029) (lf 3424615)) (node (lf 10846928731713944436742) (lf 14027432139) (lf 7315497005) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 131953610063926) (lf 5033287691) (lf 5033287691)) (lf 8929061900174174208146) (lf 14832804051) (lf 1056865)) (node (node (lf 117110136348821) (lf 16241279077) (lf 117110136348821) (lf 117110136348821)) (lf 1414163272303001626) (lf 1810525) (lf 3547567)) (node (lf 8117414157133615939724) (lf 1646665) (lf 127558852821190) (lf 3359091)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 16175136976) (lf 11678220316))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 16443154581) (lf 12617996332616565440534) (lf 3383707)) (node (lf 118207768879239) (lf 11658617006051033448476) (lf 121510733389981) (lf 3440975)) (node (lf 2214797329) (lf 14564270217) (lf 136905372803303) (lf 3416479)) (node (lf 129204361732267) (lf 62128917192781) (lf 16309182643) (lf 1425571)))) (node (node (node (node (lf 1335443) (lf 16241279011) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 50033618214931) (lf 13872528070710125199416)) (node (node (lf 114908697059465) (lf 14362124374) (lf 114908697059465) (lf 114908697059465)) (lf 31339772715033) (lf 66526426865689) (lf 3309863)) (node (lf 7969822186296669536392) (lf 630857) (lf 1859683) (lf 3375457)) (node (lf 1417379) (lf 981897982156300426) (lf 130307900137643) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 16241770610) (lf 11208417415) (lf 11208417415)) (lf 63225878437907) (lf 1089988771796639890) (lf 133056612221114)) (node (node (lf 14161191059) (lf 1876064) (lf 14161191059) (lf 14161191059)) (lf 16711622837) (lf 1117012018962432152) (lf 3211577)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 1941733) (lf 3211625)) (node (lf 100616656707719) (lf 15906513101) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 113262180548666) (lf 9597722763) (lf 9597722763)) (lf 4094107701) (lf 16443449557) (lf 3162371)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 12685107379) (lf 53332555816989) (lf 3260741)) (node (lf 2214813711) (lf 5973352521) (lf 127008761233574) (lf 3539315)) (node (lf 12416524455) (lf 114912858267791) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 1140973579) (lf 15435874371) (lf 1140973579) (lf 1140973579)) (lf 1396146674501828646) (lf 118211661586583) (lf 3244315)) (node (lf 819738705199775878) (lf 103916399665309) (lf 6510338135) (lf 3162451)) (node (lf 53328528744465) (lf 50033081294923) (lf 136904835915945) (lf 3359103)) (node (lf 8633913991695816810658) (lf 62127843385361) (lf 66528306159701) (lf 12483584058)))) (node (node (node (node (lf 1543626759) (lf 12215238710) (lf 1543626759) (lf 1543626759)) (lf 11745443982) (lf 102158438002440724053245970) (lf 136905641107641)) (node (node (lf 936836693155233928) (lf 131955757547606) (lf 936836693155233928) (lf 936836693155233928)) (lf 66524279021593) (lf 66526426767385) (lf 3326251)) (node (lf 1946378259) (lf 1876169) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 1876137) (lf 5436448843) (lf 1062978719843958954) (lf 128652524994576))) (node (node (node (lf 92919001325703) (lf 113261912113206) (lf 92919001325703) (lf 92919001325703)) (lf 100617462112403) (lf 5973385299) (lf 1711438234930479196)) (node (node (lf 12013756563) (lf 16241279072) (lf 12013756563) (lf 12013756563)) (lf 16711622809) (lf 51133398212635) (lf 3391803)) (node (lf 981886983818403978) (lf 127008023060679) (lf 1612345848116297798) (lf 3309933)) (node (lf 127005338427527) (lf 15906480269) (lf 62129722695761) (lf 15369175064))) (node (node (node (lf 11476787339) (lf 12483076154) (lf 11476787339) (lf 11476787339)) (lf 12685058227) (lf 1761367) (lf 3260675)) (node (node (lf 5838675991) (lf 131957099724906) (lf 5838675991) (lf 5838675991)) (lf 846779546229620890) (lf 6510321749) (lf 3211591)) (node (lf 1288081172622163990) (lf 14027399367) (lf 62129454243881) (lf 3424633)) (node (lf 15637749897) (lf 114363102445710) (lf 1666395641519685682) (lf 10469810204))) (node (node (node (lf 5301723143) (lf 16643981379) (lf 5301723143) (lf 5301723143)) (lf 101717107957927) (lf 118761685827734) (lf 3408159)) (node (lf 963870385950048390) (lf 851282596235411612) (lf 6376087631) (lf 3408215)) (node (lf 10805780625) (lf 50033081278475) (lf 9150634525732254580904) (lf 3473791)) (node (lf 3288703019) (lf 132505178595529) (lf 8121131093) (lf 14362632278)))) (node (node (node (node (lf 4764917767) (lf 14362722390) (lf 4764917767) (lf 4764917767)) (lf 1369121227708629008) (lf 118211795902611) (lf 136905573990584)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 101717107974297) (lf 136903762043081) (lf 3162419)) (node (lf 50031738724379) (lf 47834058006599) (lf 1089999767986790562) (lf 3309923)) (node (lf 1026919682631073954) (lf 7315529805) (lf 7315742797) (lf 85772107743256))) (node (node (node (lf 1006739467) (lf 12214640694) (lf 1006739467) (lf 1006739467)) (lf 133603213631667) (lf 7852466261) (lf 1056863)) (node (node (lf 86321931657363) (lf 15704342629) (lf 86321931657363) (lf 86321931657363)) (lf 33539064487979) (lf 12765570287955624935450) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 127008023044231) (lf 128108608643271) (lf 3457393)) (node (lf 1384489) (lf 44535523106831) (lf 13577380161131920359472) (lf 133051108442136))) (node (node (node (lf 9887797121270329483274) (lf 131953878499386) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416622741) (lf 47834326425623) (lf 3449251)) (node (node (lf 5838659591) (lf 136355548954736) (lf 5838659591) (lf 5838659591)) (lf 4094124077) (lf 6510321693) (lf 3195211)) (node (lf 1318945) (lf 14564335817) (lf 66528037642281) (lf 3187075)) (node (lf 10994520700901422022666) (lf 53331750412361) (lf 134706483716307) (lf 131951865233436))) (node (node (node (lf 96216999387271) (lf 15369617486) (lf 96216999387271) (lf 96216999387271)) (lf 828762948696850582) (lf 66526426882133) (lf 3522847)) (node (lf 119307817394327) (lf 12617973920) (lf 778319) (lf 3211609)) (node (lf 417827) (lf 99740291179273090748661770) (lf 59930564976683) (lf 85771570872336)) (node (lf 7315365933) (lf 132505178546321) (lf 136905641320629) (lf 1335392))))) (node (node (node (node (node (lf 1335431) (lf 15704809578) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 63227757764691) (lf 2039929)) (node (node (lf 927820697673220230) (lf 136353267253326) (lf 927820697673220230) (lf 927820697673220230)) (lf 1515577) (lf 66526426882073) (lf 3326245)) (node (lf 119309428072601) (lf 614467) (lf 106390194929471084095537184) (lf 3539291)) (node (lf 1859747) (lf 129207314800843) (lf 15906726115) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 15436464230) (lf 10134610055) (lf 10134610055)) (lf 32439284424723) (lf 133605092909203) (lf 1925339)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 101717107875993) (lf 1117012018962530504) (lf 3473719)) (node (lf 6107389979) (lf 56630151012359) (lf 958565) (lf 3457383)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 110016382146554406048989228) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 133053121708086) (lf 2885902347) (lf 2885902347)) (lf 3825639475) (lf 16443416787) (lf 8658034801)) (node (node (lf 810733705035423890) (lf 16242221170) (lf 810733705035423890) (lf 810733705035423890)) (lf 1414163272302936090) (lf 53332555817045) (lf 3178821)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 127558852821158) (lf 3391859)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 132506990739664) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 14630469699) (lf 112711552966797) (lf 112711552966797)) (lf 1499191) (lf 119311441748167) (lf 3244301)) (node (lf 118209782161559) (lf 12685107381) (lf 121510666338460) (lf 3457359)) (node (lf 6509830169) (lf 15638012041) (lf 132506789404873) (lf 3441021)) (node (lf 102816082649227) (lf 53331750395921) (lf 1099011914909499570) (lf 12214255651)))) (node (node (node (node (lf 89070240874630) (lf 16241680498) (lf 89070240874630) (lf 89070240874630)) (lf 96218677297294) (lf 63227757748243) (lf 13872528070710125068344)) (node (node (lf 114909770817679) (lf 15369683030) (lf 114909770817679) (lf 114909770817679)) (lf 66524279136297) (lf 66526963769417) (lf 3162411)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 63229100089443) (lf 3408225)) (node (lf 1482915) (lf 1053955576194228362) (lf 15772442827) (lf 9664462864))) (node (node (node (lf 13355901063) (lf 16644423800) (lf 13355901063) (lf 13355901063)) (lf 92484965266054652776169490) (lf 1089990970819895442) (lf 7852630109)) (node (node (lf 10403111059) (lf 15435874400) (lf 10403111059) (lf 10403111059)) (lf 136901614280857) (lf 1117012018828214424) (lf 3277113)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 2007269) (lf 3309929)) (node (lf 127005875314855) (lf 14027432077) (lf 1080994218402152620) (lf 119856968712216))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 7852204085) (lf 16443482325) (lf 3187075)) (node (node (lf 1677910035) (lf 131956831289446) (lf 1677910035) (lf 1677910035)) (lf 12685107371) (lf 6241869909) (lf 3293509)) (node (lf 2214780943) (lf 7047094345) (lf 1908841) (lf 3309941)) (node (lf 11342766217) (lf 113813078204559) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 1140973575) (lf 15704342595) (lf 1140973575) (lf 1140973575)) (lf 1396146674501828630) (lf 118761685926086) (lf 3490077)) (node (lf 963853893275631750) (lf 103916399599773) (lf 6510338127) (lf 3277139)) (node (lf 88521223381137) (lf 58829174317131) (lf 136905372803273) (lf 3383707)) (node (lf 8633859947400709554314) (lf 62128917192721) (lf 66528306159669) (lf 1335363)))) (node (node (node (node (lf 2617368583) (lf 12483674170) (lf 2617368583) (lf 2617368583)) (lf 11745411214) (lf 102158438020455122562727954) (lf 136904835801273)) (node (node (lf 936836693155217544) (lf 133055269191766) (lf 936836693155217544) (lf 936836693155217544)) (lf 11511025036863824265240) (lf 103972048106303450790821912) (lf 3178801)) (node (lf 1946378251) (lf 1745101) (lf 133606435250403) (lf 3514795)) (node (lf 1482925) (lf 6241755211) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 117659958689846) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602945179827) (lf 6241820755) (lf 1711438234930479164)) (node (node (lf 14161240211) (lf 16643981408) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 50033349713947) (lf 3440955)) (node (lf 981886983751221386) (lf 127008023109831) (lf 1612345848116297766) (lf 3285391)) (node (lf 6715398561535624495238) (lf 1695823) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 13624270987) (lf 15369453626) (lf 13624270987) (lf 13624270987)) (lf 12148170901) (lf 48934106587207) (lf 3293443)) (node (node (lf 3691175955) (lf 133056611369066) (lf 3691175955) (lf 3691175955)) (lf 1548349) (lf 53332555767837) (lf 3342663)) (node (lf 1288081172622163982) (lf 14564270279) (lf 66527500755017) (lf 3449251)) (node (lf 1400875) (lf 113813011087502) (lf 1666395090623021106) (lf 15369207836))) (node (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 101717107957911) (lf 118211594469526) (lf 3440927)) (node (lf 1253401) (lf 12685090977) (lf 778331) (lf 3424599)) (node (lf 88521156264080) (lf 58829174300683) (lf 9150666052578913616040) (lf 3506559)) (node (lf 4094009387) (lf 114912858284177) (lf 8121131061) (lf 14630469667)))) (node (node (node (node (lf 4765048839) (lf 14631157850) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 120410819158163) (lf 136904768684216)) (node (node (lf 3422740499) (lf 15369715802) (lf 3422740499) (lf 3422740499)) (lf 136901614297269) (lf 119311441666201) (lf 3309875)) (node (lf 3959644179) (lf 56630151028807) (lf 1876069) (lf 3342691)) (node (lf 1368103) (lf 5436448781) (lf 7315742765) (lf 10200834072))) (node (node (node (lf 2885787659) (lf 15369420854) (lf 2885787659) (lf 2885787659)) (lf 133602945163411) (lf 7852499029) (lf 25636634718)) (node (node (lf 117108257235091) (lf 15705350250) (lf 117108257235091) (lf 117108257235091)) (lf 33539064422427) (lf 12765570287405265141786) (lf 3244349)) (node (lf 6936696433977169445004) (lf 963883583378350214) (lf 128108608643239) (lf 3482023)) (node (lf 3288670247) (lf 43435743043599) (lf 132506990739664) (lf 136349643374616))) (node (node (node (lf 112709673787531) (lf 133053390143546) (lf 112709673787531) (lf 112709673787531)) (lf 16443187381) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 5838921751) (lf 136355683172466) (lf 5838921751) (lf 5838921751)) (lf 4094124061) (lf 6241820701) (lf 3244363)) (node (lf 2214830105) (lf 15638077641) (lf 108807456308923179341512744) (lf 3219847)) (node (lf 10994736873683535806474) (lf 62128917192783) (lf 134706483585203) (lf 133051376877596))) (node (node (node (lf 113809185431687) (lf 126457662455886) (lf 113809185431687) (lf 113809185431687)) (lf 101167352135846) (lf 53332287348809) (lf 3178789)) (node (lf 101715094462601) (lf 1540256) (lf 53332555800657) (lf 3359067)) (node (lf 811043) (lf 99740291233316286277107722) (lf 1630362445917470794) (lf 10939924496)) (node (lf 7315234829) (lf 941365585509941392) (lf 136905641074869) (lf 1876003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d2470c42308dd 0x14da471c3050616 0xc62472c17902fe 0xd541e948e786ba) (w 0xc6c23748e987ae 0x1dbc39048eb8a6a 0x19ce3b786728e43 0x23b64578551116d)) (q (w 0x1eea477c4930f6d 0x23c646e88b30926 0x204479c3f307a5 0x234c47788ae91eb) (w 0x23de3ab875491df 0x151247cc12710a5 0x127c18c48fb8a2e 0x23fe3ab871091fb))) (q (q (w 0x240628587558eaa 0x2162481c5510c15 0x1c32482c8a1024e 0x1db431f49078ce6) (w 0x1dbc3a946658cca 0x242e3b7870c9213 0x1c34486c76f0ed9 0x142c488c63f121f)) (q (w 0x14d439087529227 0x1aca48ac5511206 0xfbc3c946b38ede 0x1c2c3424917919e) (w 0x2466187818b0d9e 0x14ec48dc65f0e4d 0x24364868752923b 0x2486481891f8c7e)))) (q (q (q (w 0x1a82491c7530c19 0xa1c14049099212 0x249e0e88576924b 0x239a494c02707a9) (w 0x24b61ea892b874a 0x24be3b6876f0e71 0xfce1f983f70631 0x8621fbc6630cf9)) (q (w 0x1ddc31f493183d2 0x18fc33187789267 0xf5233ec67d126b 0x33414049378636) (w 0xfbc0b6850a9273 0x24f609381569277 0x226a496c92d07ad 0x228249fc4f109ee))) (q (q (w 0x1a724a0c889066e 0x15042ba469d8eba 0x97c302494386b2 0x17dc16c86368c0b) (w 0xeb42e049458c82 0x8c01c49478b8a 0xd541ae84749293 0xd041f883189297)) (q (w 0x34c0ac494d86aa 0x94c120494f82ce 0x25462b285c08483 0x1b2a495c4431255) (w 0x138418787090ea2 0x1c26250861e89c3 0x1c3a4a9c2ab0339 0xbea4aac7630eca))))) (q (q (q (q (w 0x1c5c38a4957856a 0x256e39f86e692b3 0x1a92374c7170dd1 0x241c28446a58cba) (w 0x1bfe3b786fe92bb 0x1d9435a495f8e1a 0x3a4b0c6750d6b 0x1bfc3b047f98ff2)) (q (w 0x25963fe800e92c7 0xf423f6c7ed001d 0x1dcc31f4967866e 0x24d649a86aa8ee7) (w 0x23f24a9c2b112a5 0x6cc10848fd8936 0x4d4004813292d3 0x4d63b786a08267))) (q (q (w 0x1aa2350c90904e1 0x19ec138896b8cc2 0x25be3ab86f692db 0x1dbc37949718cee) (w 0x19da4b9c7530de7 0x1fa400749758d4a 0x25de39f87748fd3 0xa124bcc1e30429)) (q (w 0x1204424497b8366 0x1c324bec83b106e 0x1d943b1497f8de6 0x1986330867a9303) (w 0x67233dc4a10c39 0x1d7c340498383a2 0x672340c18b0d5a 0xc3a356c88f0fea)))) (q (q (q (w 0x196c34347f58d8e 0x17f44c1465b8316 0x60430e861f0a5e 0x6040c282848d0f) (w 0x261635a86a29307 0x1c34371c76f0dc5 0x26263b28700930f 0x14e24c5c33107a9)) (q (w 0x173c29d498d8e4a 0x26464ad8678931f 0x19744c64993878a 0x191432088b68cbb) (w 0x6ac2b4854a931b 0x13ec27b8888932b 0x234420588a0932f 0x266e2a885389333))) (q (q (w 0x3a4cec7e5001d 0x1fcc00749839306 0x13ec278888a8fe7 0x268627888ae933f) (w 0x22d44d1c50f1161 0x95c06549a589e2 0x269e27888ac8197 0x226a3fec4f10ff9)) (q (w 0x8524d4c7d30236 0x11ca4d5c08303ce 0x6e24d6c49b083a 0xd7c2ba41b98302) (w 0x85a4d7c5c30b82 0x4643ec49b18352 0x1c5c3bb49b390b2 0x26d633e81588eef)))))) (q (q (q (q (q (w 0x26de295852f0c35 0x26e61ae83630b89 0x20ba32fc65f0e79 0x226a39ec81d0902) (w 0xda24ddc7d309a6 0x10021b4c3f50ace 0xf524dec313062e 0x65c15c49bf8676)) (q (w 0x1d5c3a449c18322 0xf5c1d283908e93 0x1dbc3a249c387aa 0x27162cb85c08e8b) (w 0x17142e083ad0b61 0x1a8a4e3c19503a6 0xf52351c7470eca 0x14b42d849c987b2))) (q (q (w 0x27363ae864c9397 0x273e0c580010cfe 0x1d1a4e8c4930c1d 0x1a8c13749d38eca) (w 0x1d9439146a38ba6 0xd9401b47478e8e 0x193c326800093ab 0x193e17482fa8c9b)) (q (w 0xf5239dc9810e75 0x17ac2ea49d7805e 0xb0c4c2827293b3 0x242430849db8452) (w 0xbd417d49dd84e2 0x27860c8819313bf 0xc624f1c38107ad 0x198c35e49e587ea)))) (q (q (q (w 0x1af62f586388cc7 0x146a4e8c29113a1 0x18d228dc1870a52 0xe1c1eb49e789ba) (w 0x27a627e8878870f 0x18424f5c7550c21 0x13c44f449ed8aa2 0x26164c2826c93d3)) (q (w 0x20ea4f7c4f10f61 0x8a42eb49f189e2 0x1ff63fe800e93e7 0x11c24fac4f11041) (w 0x19fa238c8fd01c6 0x27de0c586ed0eba 0x22c24fcc08313e9 0x1cfc39949fb89e2))) (q (q (w 0x8524fec6b90e67 0x8a416249ff8402 0x1cc63b287309403 0x27f616389fd0b01) (w 0x16fa501c2a105f5 0x1d743764a058b2e 0x14d2503c6c70ddb 0x1d7436d4a098a9e)) (q (w 0xc3c1bd86c70db7 0x27b631e89ec9417 0xa02506c5990c75 0xd5c1a04a0f843e) (w 0x16ea508c47708e6 0x1d5c3924a138b32 0x285619b83d68e4b 0x11d2350c6a10c19))))) (q (q (q (q (w 0xce423b492b9256 0x187c12f8602942f 0x121c3074a198c32 0xf261e4846e9437) (w 0x28762a785e90c31 0x186430e81d30ae5 0x28863998582943f 0x3a511c20905fd)) (q (w 0x96c17f47a18f42 0x27343634a258602 0x273a363c30f0002 0x4fa110c221044e) (w 0x2862030c06105e6 0x186a113c6190a5e 0x9c429b82870a9e 0x14662948518939b))) (q (q (w 0x139e273831709d1 0x1d02274c3ef0a15 0x108c23947418e2e 0x5544838506944f) (w 0x13ec06a81549453 0x28b63b286749457 0x243631f890d0c1d 0x24442834a2f8bd6)) (q (w 0x28ce4c487709463 0x132c51ac63f0972 0x1b1a51bc4eb0c8a 0xb1a51cc36d06ea) (w 0x4645158a3b92c2 0x9bc4ba8158947b 0x16c61d885b0947f 0x29062c282c10bad)))) (q (q (q (w 0x1712521c5990afd 0x25fc2854a458aca 0x49c0aa497f88c6 0x29260b882fc948f) (w 0x291c380ca2d0e01 0x1b1a516c127097a 0x1712525c40d080a 0x4640aa4a4d8a9e)) (q (w 0x124c4808610949f 0x5843ce49018aa2 0xcdc23b4a518ef6 0x295626584bc94a7) (w 0x295e25d895f0a0d 0xdf432c86c30dc1 0x1d0438a4a598002 0x154c1f485b68e83))) (q (q (w 0x24d649a826e94b7 0x18fa4b5c96b0df1 0x1b9c39f87758eea 0x19f40aa46e7878e) (w 0x25d64ba826e8e7f 0x141a52ec0711369 0x16da37bc6f711fe 0xf7428548ff87be)) (q (w 0x29860b387a294bf 0x1dde31f87770df1 0x1dc431f4a6388c6 0x299e26e8a3094cb) (w 0x2922534c4cb1461 0x1d943b84a6b85d6 0x1d9631f87638ec6 0x1b4418747718c6a))))))) (q (q (q (q (q (q (w 0x298e06f8a628da3 0x14d431f89770e4d 0x562393c82b0aa2 0xf64284497780d6) (w 0x1db4485850494db 0x1be638b86f89217 0x1d8e31f87630c75 0x1de2537c3d90781)) (q (w 0x18fc1648a718cc6 0x254e4a9830094e7 0x11ca355c6c50d55 0xf4253ac46f005e) (w 0xac1e84a7787b2 0xa1c3064a7987a6 0xce401383d694f7 0xb7c1624a7d942e))) (q (q (w 0x2a06143830094ff 0x1c5438b87690c75 0x29d41a0846e8e2b 0xf4453c83428ed3) (w 0x2a160b487809507 0x18fa543c0df02a9 0x154429a492f925e 0x59c4a987a29513)) (q (w 0x254e41287e502ba 0x15b42a381cd0c3d 0x1b2e365830e9517 0x1cee2db873b0c69) (w 0x15142a38031067d 0x1514493854c951b 0x2a3e2b28618924f 0x1f9400780e314c1)))) (q (q (q (w 0x2a4615a83008fcb 0x5740b38a938f46 0x1dbc3868509152b 0x1db6265863f0eda) (w 0x187c3b7c1d10ae5 0x2a662f48638952f 0x12f254dc0d50f45 0x39c2574a9d824e)) (q (w 0xc3a54fc46f08ee 0x13dc31f46cf8d9e 0x14ec0e285629543 0x38c3d141c58a6a) (w 0x158e23c849308e6 0x1422485c90b0c7d 0x261e03883c3130e 0x1c12503ca07061d))) (q (q (w 0x29c431f47058e2e 0x2a8e06f826e94e3 0x209a552c9211055 0x2a9441347278e4e) (w 0x2a9e53882c4954b 0x254c554c191135d 0x243c2844aab904a 0x1422487c4cb1542)) (q (w 0xb5c17d4aa19222 0x18fc51984ba955b 0x2abe19183c09467 0x11ba558c54f0c15) (w 0x1c40ab4ab3866e 0x1c44c98156956b 0x2ade152861c9327 0x32a0e7c1cf1291))))) (q (q (q (q (w 0x61c28c40cb8156 0x9160c282448a33 0x180a0dbc181036d 0x61c28e46038a5e) (w 0x90e0c282428a3b 0x7c20f6c18303d9 0x60c0f741f18306 0x6ee0c081ba83df)) (q (w 0x18024a1c52b1285 0x14bc30246018a5e 0x15ce29585728c0b 0x16ba2bbc52b0aed) (w 0x14ac2ba45af8a5a 0x9060c282408aeb 0x240a0efc17b03bd 0x148c2af49038c8e))) (q (q (w 0xcbe182832e8abf 0xdf21bfc30706fd 0xc1c1bd437d860e 0x1586291856086f7) (w 0x8c22fcc5270bf1 0x5f4117423182fa 0x6960bc81a4845f 0x105a2d3c5250b4d)) (q (w 0xc2420944178612 0x105618484148827 0x69a0eec17b03b9 0xc1419641a782f2) (w 0xcae182832a865b 0x1442289c17f0a25 0x5fc28a451182fe 0x2526278894e8a2b)))) (q (q (q (w 0xda24a7c0e31359 0x19244e843698666 0x274627b8a46935b 0x24ea523c4eb14a9) (w 0x191c48a493b8c96 0x13a632584e8922b 0x25fa52ac30714b1 0xc1c51c44ed89da)) (q (w 0x28e62758a6892ff 0x295a525c3091495 0x13f44c94a5789d6 0x243e278890e9327) (w 0x2480c6491201 0x196400046578cae 0x194632880008cb3 0x2329c6530001))) (q (q (w 0x19fc0c540018caa 0x19fe341818a8cab 0xc3a0c5c6850315 0x1b3418746838d92) (w 0xd4e36c8352861f 0xd4a31fc7790c7d 0x1c5c33743538eae 0x19c636286708cdf)) (q (w 0x1b4a342c75d0e35 0x1d7434746c58eba 0x1b263af86dc8d1f 0x1a0a328c75f0ca1) (w 0x1d4432946838ebe 0x19fe3a8867e8ca7 0x1a2a365c7510d95 0x1cdc000468b8e6e)))))) (q (q (q (q (q (w 0xc3e39b830e8003 0x1b3a32bc70b0cad 0x1b0c34a46cd8e16 0x1b0636186c08d2b) (w 0x3a32cc6c30cb1 0x63c00741818302 0x61e0c3800e831f 0x3a0c1c183001d)) (q (w 0x6340074185830a 0x1b0e3f7800e831b 0x3a367c803001d 0x202c00746d3901e) (w 0x1b763e1800e8db3 0x3a385c813001d 0x1dfc0074717900e 0x1e003819c801f))) (q (q (w 0x672005c00b0339 0xc2c289400d801a 0x14461858510833b 0x672289c30b0a29) (w 0x1484288419d8a42 0x144e29085128a23 0x250a28ac5290a39 0x13ec543451d83a2)) (q (w 0x1cde27b8a2c8e37 0x28e23a8c15f1479 0x13ec53147578c8a 0x1d7e322890e8ebb) (w 0x1de6242847d0d99 0xf1a3bfc31b07a1 0x256c25f846502a2 0x1dcc3ba898912de)))) (q (q (q (w 0xdcc55747c394ca 0x200e2cc85b68fdf 0x272c0c885750b89 0x29fa405c5c3100f) (w 0x9dc120480f823a 0x2c00381849027 0x28b61d885c29287 0x28d251cc98914c9)) (q (w 0xd3448c4a3586e6 0x155c2ac8918947b 0x298e49785ba94b3 0x1a7a534c2bf0b05) (w 0xe045414a7f8cae 0xf4402b8390950f 0x1ccc3ba4aaf87aa 0x2ae6414882b1486))) (q (q (w 0x2aee06e80d90cb1 0x17ec5474abd82b2 0x2b0617982fe957f 0x2b0e41585990ec5) (w 0x10aa497c92f0b6d 0xb5c31d4ac58166 0xdcc4b3881a958f 0x19643784ac986d6)) (q (w 0x34003899c9597 0x2b0c4144acd8016 0x2b3e2cc882a9587 0x207a556c2871559) (w 0x16645314ad18c46 0x3a4075899c94c7 0x2b56025837a95a7 0xbfa56bc565128d))))) (q (q (q (q (w 0x10444bf4ad985ae 0x2b6e27a84bb097a 0x12ea56ec9810e45 0xb7c08e863912c6) (w 0x2b7e3b2863892c7 0xf52570c11d1465 0x2b8e02b80030686 0x18e440785cd0975)) (q (w 0x2b9617582fe901f 0x2462573c0cd08e9 0x25142ad855d03f6 0x1d842db85bb0c6e) (w 0xa40c04ae98e72 0x24e610f893895d7 0x1cd2576c6cd0e5d 0x7f4577c5a70d9a))) (q (q (w 0x2bce02b899c95e3 0x24de231806b126d 0x18e24b1c4d312c5 0x168448c4af585ae) (w 0x2a043084af78b46 0x2bee16b82fc95f3 0xcb257ec2e905fd 0x2a3257fc6590dae)) (q (w 0x100c2394b018aca 0x2c162f4861c9607 0x203a583c27908e5 0x187a407c4d3023a) (w 0x134c25d4b09854a 0x1d243814b0b8236 0x2c3e18d8476961b 0x2c46305854f0b7d)))) (q (q (q (w 0x2c4e1438afb0c71 0x1052566c8251599 0xee42824b15940e 0x26244ac845f0972) (w 0x1dcc532893312de 0x2c6600c832e962f 0x157a58dc3df1215 0x2434305855f8396)) (q (w 0x2c7e2058b16963b 0x12f41e1814d0a11 0x24cc4c486e912b2 0x20a40a6c37314ca) (w 0x1b5458c4b218c42 0x13fc34183c30782 0xf642e14b23891e 0x16f40e3860c964b))) (q (q (w 0x15442884b278aba 0x92412685d30c1a 0x1b3438e8b270316 0x18d431c85a30b42) (w 0x260432f848f0912 0x1dd458d874911ee 0xf7c2f5877314ca 0x2cae2cc86349653)) (q (w 0x260426585eb1652 0x20643f1882f14ca 0x5c43d14b299046 0x142c26684930f8a) (w 0x10ba596c15d0a12 0x2cbe23a846f0166 0x1704181854f14f5 0x18d431c859705ae)))))))) (q (q (q (q (q (q (q (w 0x26043b988f70bd6 0x169a181c82f14ca 0x169e31a863903fa 0x2b6a181c3031055) (w 0x46c39f8157002a 0xf843c0816f0f8a 0x1f8c411815d0a12 0xcd42b3854494f7)) (q (w 0x1e8c53d830295b7 0x2ca424784890926 0x24cc4ac87050cc2 0x153c5024303905e) (w 0x17ac53dc60b0c6a 0x29944c0877311ee 0x2564598c50507b2 0x20ac41783031266))) (q (q (w 0x39c0db43039652 0xc0a599c02d1653 0xcd42a243038996 0x2cde3108828966b) (w 0xf7c1818b211059 0x48437784149643 0x26241ed84bd061e 0xdcc51a8a65029a)) (q (w 0x123c59b88191046 0xc0c41684890902 0x2c641e0414d905e 0x18844164b198786) (w 0x165c21c86349673 0x2941ee83db162a 0x26044ac84bd0a0a 0x28d453289331312)))) (q (q (q (w 0x208c59c882906e6 0x2ce259dc4551032 0x10e45884b3d8606 0xf641ee83db162a) (w 0x256425e8505014a 0x299449988f71312 0x20a41b98a350ee6 0x208c22a8b3b167a)) (q (w 0x534181882f1032 0xf1a588cb211056 0x2c861928463002a 0xf1c2c283230339) (w 0x2c843268041008e 0xf6c36687f50e3a 0x256425e850507ba 0x25bc4c487310dd2))) (q (q (w 0xdcc3b98a651266 0x10342028b391052 0x2c4458bc81d162e 0xc0c3f188191046) (w 0x6920a6c4cb029a 0x18440e1801304d2 0x155c1a983c50a72 0x208c345830f07ba)) (q (w 0x4e47b87251032 0xa1c16b8a491535 0x105c2f58a2f0c6e 0x13643e280130dde) (w 0x29944c0859709ba 0x28421b89330dd2 0x1dcc4b7845f08c6 0xe5c1e041a58646))))) (q (q (q (q (w 0x5432c41c38736 0xc0e1e283c1008a 0x118c22f80a1164a 0x1f8c40e83230e7a) (w 0x182c2ab86d11032 0x4c37784170bd6 0x10dc05081a50386 0x23dc374845f08c6)) (q (w 0xc8c3b9893312de 0x53441788191046 0x105a009c73d103a 0x69622f84630142) (w 0xe3a1a9cad11059 0x23dc58e4417874e 0x188c416468b8ee6 0x1a0c396868a9537))) (q (q (w 0x118c0a783c48d17 0x1a2c1ee831d0a16 0x208c1a984d90bd6 0x20740a6882f1032) (w 0x25bc00985b30e7a 0x24cc4ac86e90ee6 0x281c0d2401389aa 0x182c2af860e834b)) (q (w 0x157e0b982fe86a7 0x1cb6341872d06a5 0x168c2dd81fb0c6d 0x14442e982470316) (w 0x182c2ad86cd0e3a 0x1d242f58a2f164e 0x29944c0877311ee 0x182a588c7750cbe)))) (q (q (q (w 0x2ce258ec5b70c5e 0x206441185791622 0x7ec1724b218fc6 0x28bc31b8ae9049a) (w 0x25140ee4ae98bd6 0xddc0fa818b128b 0x2ba40ce8ab90b02 0x2c8441485990b76)) (q (w 0x19943f188191046 0x197c53289810e62 0x154438e882b0eea 0x1b2c36686910d7e) (w 0x135458e855d0ab6 0x206441184dd09b2 0x1dd432f877311ee 0x1cf4009882b07be))) (q (q (w 0x29c2094013905e 0x2a58ec5d30ba2 0x5741804b2185e2 0x1a2c1ee850b1673) (w 0x208c51785eb050e 0x16cc49989591032 0x207c4178a9b0a62 0x2cee26a84d9029a)) (q (w 0x1e0459ec1730601 0xa1c26e87c507c2 0xf04022837e967f 0x14cc2878b41878a) (w 0x1b7c3768b3f163a 0x182c2ab86cb0fea 0x20644118a2f0bd6 0x1ba43b988f70e92)))))) (q (q (q (q (q (w 0x14ce26a84d91266 0x208c1ee83df0d16 0x17ac26a84d91032 0x2cec29988268d17) (w 0x188c4168455105e 0x14ce0a6881f0026 0x166435f8ae90b75 0x240c2ad8b110d96)) (q (w 0x182c34585331056 0x1354311882d0bd6 0x206441184dd09b2 0x53440f882f0fc6) (w 0x23dc332801308aa 0x197c53289810ee6 0x39453045338eea 0x10944ce468b8fca))) (q (q (w 0x1f960b882fe8d7f 0x2c8c2bd863705ae 0x208c31388290a1e 0x136424484551032) (w 0x1e8c26e87c50bd6 0x1ba458e881f0926 0x299449987491302 0x17ac3fa86ed0ee6)) (q (w 0x115440c882309b2 0x552574c489091e 0x2ba42994b11819a 0x4e0a68013105e) (w 0xe861d083970afd 0x207c31180131059 0x2c4c4864013829a 0x14ce0ae8a651302)))) (q (q (q (w 0x28c429985eb1535 0x53440f8013105e 0x2a6e313881e8a67 0x2c742bd8b251631) (w 0x1a0c3fa86d50dda 0x1ba431a85970b3a 0x299449987491302 0x14c454d88290ee6)) (q (w 0x120424788191046 0x2ba641685eb0912 0x169e36687350b4d 0x142439ac15d05fd) (w 0x208c2bc85a707b6 0x16cc244848f1032 0x169e2f5863905ae 0x143c2ce8a071639))) (q (q (w 0x256431a85a71052 0x299449987491302 0x17ac57488270ee6 0x123c40c8823105a) (w 0x4c31184890902 0x20bc299814d103e 0x2c740538aca8a67 0x18240d185d10ba6)) (q (w 0x205429a853b0076 0x29d4073831b133a 0x20642b1847308de 0x122424084790fc6) (w 0x19322b1c4930f46 0x53454d45a78076 0x2b2e2f58b2a940f 0x26044168a071052))))) (q (q (q (q (w 0x4c299882b14ca 0x53440f8623105e 0x32e065810c8027 0x5362a683590a8d) (w 0x90a299c33d08e9 0x25740aa4a0784aa 0x394071899c95d3 0x29a653484bc9627)) (q (w 0x117a58cc0dd12fd 0x3544da4b238646 0x12e40908b189657 0x20a258cc4bb08ca) (w 0x16da59dc6210b32 0xcd45974b3f8b42 0x3345814b438626 0x2d1e20185d4968b))) (q (q (w 0x29ee4c088f714f5 0xc62009c0131041 0x77a5a4c4e509c6 0x15825a5c67f0d22) (w 0xd4426a84d915da 0x16ec284850b0392 0x24cc32f89590b6e 0xa9417d4aed8eea)) (q (w 0x2d3e317857e969b 0x14225a8c4670985 0x2d4e26e82df0e2a 0x151c2a28031036d) (w 0xcd424e847496ab 0x2d662b7831896af 0x2d6e24e84990631 0x2cd25aec56b0a89)))) (q (q (q (w 0xd5c546456b8ad6 0x128c18c43578a8a 0x113c50c44a5894a 0x112c1d588e6966b) (w 0xc4c2b78a1891cf 0x2d8615a861e96bf 0x16dc3d18b638a9e 0x10645834b6582ce)) (q (w 0x2a3430f854716aa 0x15945af8a8b1432 0x2bb439c8b64960f 0x181c40c88230cca) (w 0x1afc2374b658a62 0x20ac1ef8b648d7f 0x4c41283b7160e 0x2094583882b0b32))) (q (q (w 0x2912583c013076e 0x1994386850b07b2 0x12843d181670026 0x4c1db856506ae) (w 0x20a428a8b0708f2 0x2bb454a8012960f 0x2c1c41583df0b32 0x181c40c88230a62)) (q (w 0x18da583c8290026 0x174c2cb8581057a 0x20b430c85e90b82 0x1cfc1df8a40857b) (w 0x1dcc3a4850f136a 0x1fd2520ca650e62 0xe4c520868b0b4e 0x175c18c85f1045a))))))) (q (q (q (q (q (q (w 0x100c20c80cd0ba2 0xc7c40e846f08ea 0x14d418d8323064e 0x2d7c40b82bd0a9e) (w 0x206441188250c56 0x1d8428780130fc6 0x1dcc3a487250cca 0x2c1c4138a650e62)) (q (w 0x8b6414882d1042 0x7742f982250ba5 0x1f8c41186950cb6 0x13542f88634857b) (w 0x7d42aa82bd0da2 0x296c2c085b70b76 0xf7c2cc837706de 0x2064411882b1572))) (q (q (w 0x19943b087390a1e 0x299439887730e92 0x2d3c58e42bd9052 0x1bb40e283230772) (w 0x135436687f50e5e 0x142c51883dd07b6 0x1c94332870d0a1e 0x299439887730e92)) (q (w 0x16cc1168479152a 0x208c5838827057a 0x20b400986071032 0x2a6c4148821103e) (w 0xc4c1af8a18845b 0x195434781dc86df 0x1dcc3a485d086ef 0x3a411d82848773)))) (q (q (q (w 0x1a562a785388b4f 0x197c31a8a1d0b6d 0x1c4e38789810e26 0x180a50ec29f0c39) (w 0x2a2c5664a4184c6 0x17fc2e085870b56 0x20942b28a8f1432 0x20ac1ef876c8b0f)) (q (w 0x208411680130b0e 0x11fc23d8b188b0f 0x208c2058b1f0646 0x24cc38286f90fc6) (w 0x1da2583c82d045a 0xf7c201882b16be 0x2074093876d0976 0x209c4998705160e))) (q (q (w 0x132c31488170b0e 0x8b400983b7104a 0x49c40b45879042 0x15cc0c98602960f) (w 0x16642e5873a9633 0xdcc4158ab907be 0x20b411684cb146a 0x1674363473b9052)) (q (w 0x15fc193831f008e 0x209c28785350b0a 0x1cc4523873b0aca 0x102420887050e4a) (w 0x28d4499877314ca 0x4c3f188191046 0x132c4148373105a 0x20aa39dc54f045a))))) (q (q (q (q (w 0x18d42cb85990b82 0x19943b086190bd2 0x8b426588290026 0x161e2c388210e76) (w 0x5b43c083fb0b89 0x2d6c25087a30eae 0x2c7c415881d0aca 0x20b400988251636)) (q (w 0x8b4265858708f2 0x16a42e14b4f9042 0x20ac40e83d916b6 0x132c58d8b1f0a0a) (w 0x161c23c8013104a 0x8b4332870d1042 0x102c5914b1f905a 0x208458f873a9647))) (q (q (w 0x2d961ec85c68e77 0x208426582bd0a0a 0x161c23c86650e1a 0x143c2bf85970e76) (w 0x209c4168a650e62 0x2c7c4148373169e 0x1ddc591422d845a 0x161e3a48772857b)) (q (w 0x287239dcb250a09 0x2a2c5aa47778bfa 0x2a2e0698154943b 0x1e8c58fc1670ead) (w 0x11e441080130942 0x2d3e310822c9647 0x208c2658b23162d 0x8b42e487e31032)))) (q (q (q (w 0x200a58bc4791042 0x2c5c5684b2387be 0xf645024b17845a 0x1c343b085050c6a) (w 0x17a43328a058996 0x2c6c4158565151e 0x20842658b170026 0x2d9e5918b369637)) (q (w 0x1594332882b0e72 0x208411680130a9e 0xf741a483c096d3 0x291c21a80a5162a) (w 0x20a41b98a350b3a 0x18642f486350c42 0x24cc3b086e90e0a 0x172440c88230cca))) (q (q (w 0x132c58b8013045a 0x2c6e5b48b1b1042 0x20a451a84030ed1 0x20845b3882a96d7) (w 0x8b42a786650e72 0x15bc3108b6a96cf 0x4c11683b716ce 0x207441084cb162e)) (q (w 0x2cec31a4b1b9636 0x2c5c58d86190bd2 0x20842658013045a 0x2c5259dc6650ec2) (w 0x14141e084350692 0x167452380a516ca 0x2d3c4148373146a 0x18d42cb8b3b1056)))))) (q (q (q (q (q (w 0x1c1458d86190bd2 0x24cc38687610dd2 0x172440c88230cca 0x132c58b8013045a) (w 0x5c3634b1b9042 0x10341ee83db0082 0x1fbc52383c7080a 0x1ba42658373146a)) (q (w 0x2cdc19189330e0a 0x209c39283230a72 0x208c2a78b690ee6 0x208411687e31032) (w 0x2c5c30c8012880b 0x16fc22b8a6e8027 0x1d8431a8597140a 0x28d42cc882b0996))) (q (q (w 0x18d45a7882906e6 0x1d8437480130bd2 0x208426586651266 0x8b45688b1b080a) (w 0x8b62b785c48027 0x1dfa202c4a114c1 0x102c51b845f06d6 0x1dfc202881c8eff)) (q (w 0x1c3437c850507b2 0x11e43ab86651266 0x1016009881b105a 0x2a6a3bfc2df101d) (w 0x2c7c40f4405880a 0x203e23c84a10f46 0x1c14230814b0975 0x102c3ab89330df2)))) (q (q (q (w 0x203c568c81d14df 0x203e40f882d08f2 0x12843d181671461 0x29844104b1788f2) (w 0x159457d8ac29637 0x2c6c2518319150e 0x185c009881b104a 0xf64518815d06c6)) (q (w 0x2084332870d0a0a 0x10144078b1708f2 0x16a418c44059042 0x203e19b85448b53) (w 0xad430d8a4105f9 0x5740b387a30946 0x282a251c4791462 0x10142514a0b8096))) (q (q (w 0xc3419644059042 0x27432c8a550dae 0x12e425d801d0092 0x1bcc37f846108be) (w 0x2a62186c5050e1a 0xad417e861d05ae 0x5740b387610f46 0x24f2251c7570cca)) (q (w 0x291a54cc3d300d6 0x2c5e1b58afb824e 0x209c58dc50f0a69 0xf444b38b378636) (w 0x2acc59b846e9677 0xdac51b8b378806 0x2a6440d4b4f9676 0x140c3b64b658026))))) (q (q (q (q (w 0x18a440b8b1716ca 0x2d9e49987050cc2 0x4c40d8b4f1052 0x1dcc39284a30a9e) (w 0x49c25d4b4f905a 0x2dae239840316d3 0x11d22ffc5ff0c39 0x128a494c3391252)) (q (w 0x20ac2cc882916ce 0x1d8431a85970b7e 0x2d3c30c85e90cca 0xdac59b84b88947) (w 0x1ec1eb4b379676 0x128c1ec876c969f 0x1532251c821080a 0x203c2b684751666))) (q (q (w 0x1ec4ce476d866e 0x3344e84b3380fe 0x1bfc314881716d6 0x142438c870d07ee) (w 0x1b6c1be4b6787b2 0x52c232437d8fea 0x18725b5c3d10636 0x18d45b6c5e9056a)) (q (w 0x15e41be839916df 0x2dc602488191046 0xf4c5b5806b1579 0x4c40d87e31032) (w 0x1594401882a957b 0xa9450e48038a9e 0x14d2401c8030c3e 0x1864326854f0652)))) (q (q (q (w 0x17442eb85e90146 0x200c4134b6b8a1e 0x1b4455e83d916d6 0x20a428a83710fea) (w 0x1f8c40c882316e2 0x1ce423d847f0026 0x1be433086650ec2 0x1e8c3b987490e4a)) (q (w 0x1241b58a6f0906 0x24cc38284b90976 0x174255ec82d0816 0x5b45494b6d96da) (w 0x2af440e4a9382ba 0x128e20288210946 0x59c1c08a6d1675 0xc642a7870d0e4a))) (q (q (w 0x203c33287730f46 0x20a428a876d0ad6 0x207455984190c4e 0x4c40d882d104a) (w 0x2a6e2518a9a94db 0x159456182d712ad 0x187c1548a1c92af 0x20ac2cc8b6e943b)) (q (w 0x2af63d18a1d0aca 0x20a433287610906 0x28c40b38abc96df 0x20a4332876116de) (w 0x20845368a9b0a2a 0x29b6251881f080a 0x17a431a85c5159d 0x1afa54dc8290c32))))))))) (q (q (q (q (q (q (q (q (w 0x2cec29a83890636 0x2a6a35fc9290a1e 0x20b441486bf0a9e 0xec1158658957b) (w 0x1a2c36b85d7102a 0x11d4195840301ce 0xc6c1a4801f08de 0x1f8c40c85350a6e)) (q (w 0x1e8c5b18acf903a 0x2dbe284850502ce 0x1d245b783d91579 0x1dcc38687610e4a) (w 0x189c414850f0cca 0x207c009881b103a 0x165c2e14abd905a 0xf441b58ab90afe))) (q (q (w 0x2a6c2a785350636 0x1d8428780131036 0x1cc43b987250cca 0x189c416882914ca) (w 0x14d254dc81f104e 0x1e8c5b6845716c6 0xf64284850502ce 0x1c3439287491536)) (q (w 0x20a428786650ee6 0x29b44138abd0c4e 0x20b441084a3103e 0x2bcc1ea4405880a) (w 0x128e19b89671252 0x562536c3f91509 0x12e42018477019a 0x1c6438683f70dfe)))) (q (q (q (w 0x23f43d181670a0e 0xf541b5838300d6 0x206c412833712ce 0xcb2542c4790026) (w 0x2a6e230845f003a 0x208423c8a8515a1 0x2cc23a4abd905a 0x128e55983370946)) (q (w 0x29be40e873d14dd 0x10144108abd0946 0x2af641680131036 0x2b461ec84791215) (w 0x1074599858f07ad 0x2d0c5978927137a 0x163e4128ab3066e 0x207439e840b0619))) (q (q (w 0x2af41ec8ad10b1e 0x206c3f188190a62 0x15e420288210026 0xbf2186c82d103e) (w 0xb5c143858f82ba 0x2c5c31c860d16ca 0x198431488170bd6 0x1dcc47b89330e0a)) (q (w 0x2af64168a651302 0x2b462f58af505fd 0x2b42579c68b08e9 0x256455e83d9165a) (w 0x20b453289811266 0x20ac18688270aa2 0x207c202882f1042 0x242e1ec890a861b))))) (q (q (q (q (w 0x199447b8ab11409 0x29ec3884a058ee6 0x17ac5024a7b8e1e 0x2ac64178479105a) (w 0x2af61898331165d 0x1dac1fb89531531 0x165c2c485ab0c6a 0x205c009881b0b86)) (q (w 0x20b441785eb0c52 0x1e040b48b668b13 0x4c40d858907f2 0x1541e945899562) (w 0x29bc2c4881e9563 0x1014410881f061a 0x128a186c627105a 0x1626009881b150a))) (q (q (w 0x124c23a8b130f45 0x24a44ce4a6f88f2 0x23dc4928610950b 0x100c05c84b90e06) (w 0x6dc18b8ad3153e 0x15c0148391133a 0xf54564847906c6 0x101441784a312ce)) (q (w 0x15340e8854f1052 0xc3428a880f066e 0x1c0e40f80131036 0x1c4447b85eb0c15) (w 0x20bc41089258a0a 0x10141ec854f105a 0xc3428a880f0e06 0x2ca2381c0131036)))) (q (q (q (w 0x29bc23a87a30006 0x294a537c4790926 0x6dc20c8a9f81d2 0xe240148319133a) (w 0x259c1ea83630702 0x74419b88250946 0x2b241ec89249593 0x153c0e88a6f0e06)) (q (w 0x208419b880f0a9a 0x14544168405105e 0x1c0e009881b061a 0x20ac33287611595) (w 0x293430549259052 0xb5c31c876711ee 0x29ec283815d05fe 0x242c41689250bd6))) (q (q (w 0x20bc41087030e7a 0x249a381c30d080a 0x1d54283492586be 0x7c36a832a8eab) (w 0xf942f685370d06 0x1c9c552855107d2 0x4c40c88231056 0x1c9e3b98725104e)) (q (w 0x12e4345840308ed 0xf441ea836b00ae 0x29ee52685348d17 0x209c3458ad18636) (w 0x28c428287270d17 0x1c3428780131036 0x1c9449987050cca 0x115441788270ee6)))))) (q (q (q (q (q (w 0x20ac2a88b3695a7 0x24cc38280131036 0x20b441387730e4a 0x11ca57ac479103e) (w 0x15fc20184b71622 0x170c30485970ba2 0x11e457a868b166e 0x4c40d881f15a6)) (q (w 0x24cc38286610a1e 0x1cc43b987490e4a 0x20b4417882714ca 0xe2447e8af28d17) (w 0x1e8c41283d10702 0x14143938ad102ce 0x143c009881b1462 0x1dcc39286650e1a))) (q (q (w 0x1c9e22a882f104e 0x100c2e886090d7d 0x12c439384790ac6 0x143c009881b0d16) (w 0x209c3b987490e4a 0x20aa2b1c82d105e 0x1e8c567855114da 0x141428484790926)) (q (w 0x206c22a856307b2 0x1994386850f0026 0x209c3b987490e4a 0x16022b1c82d105e) (w 0x62c2cd85b903ea 0x184429b86cd0382 0xfa41f285ed0bde 0x208c4158aa50aa2)))) (q (q (q (w 0x1ce428787e31032 0x1dcc39286650ea6 0x2cc44138a650e62 0x1c342b1873d0a0a) (w 0x20b4414882f0cca 0x17b634186d48ac7 0x208418687030ac5 0x68429b430d880a)) (q (w 0x37c0ac44058ab2 0x1a2e310830c8ac7 0x17e6366874f0bf1 0x1cd2196c0190659) (w 0x2b0c35fc75705ae 0x1c0e3118621103e 0x145c47d89250b11 0x4c40d8337104a))) (q (q (w 0x2084381830c8a2f 0x1db453085088b13 0x2acc25185e107b2 0x18642ec8a1c8bc3) (w 0x207424187a312ae 0x11e431089110bc2 0xf4a2ecc0131036 0x176441745e180d6)) (q (w 0x10f41b885f88bb3 0x1cc452d863514d2 0xb6439c87610e0a 0x2b0c332893314ca) (w 0x205c40f88290b32 0x208c31286230c42 0x209c41585c91032 0x10f42fc45d98bb2))))) (q (q (q (q (w 0x3a4239443d84a2 0x10f431a45f9884e 0x17642c4443d8c76 0x16da2ecc821061a) (w 0x199431a87390c12 0x145c41485990eca 0x207c25183d91056 0x4c40d833711c2)) (q (w 0x145e303873d08f2 0xcac00e801902b1 0x62c36a81bf0a72 0x7ec2fb86cd0d06) (w 0x16e431a850307ca 0x1d8433087250b6e 0x24cc3b98ac30e72 0x1a2c41485990cca))) (q (q (w 0x123c3f188191046 0x154400984890902 0xc342c48517104e 0x6fe2ec882b1042) (w 0x2a62281c38311e5 0xfc44f24517870a 0x2acc2ee880e8b13 0x179a2ecc565151e)) (q (w 0x17ec239861d04ee 0x145c542468b8836 0xfd4116451787e2 0x2a54518422d8632) (w 0x188c1c847039042 0x8b41898a8315c6 0x29c2be82c88e4f 0x10d41a68b15087a)))) (q (q (q (w 0x1c3425d84bd0a12 0x19cc35a89891302 0x5a4093893d0cea 0x207c035807b0f02) (w 0xe141c9862307a6 0x1a2c4ce8817045a 0x208c41285f90c4a 0x146422a85c91032)) (q (w 0x20bc31088290bb2 0x4c40d84791252 0x109c2bd88ea80f7 0x205c40f851715f6) (w 0x16fc2a786250c46 0x14241a6843d0b2e 0x1c342e488191046 0x1c1433086650ec2))) (q (q (w 0x209c3b987251266 0x11e431088290bb2 0xe4c009881b105e 0x902053c82f152a) (w 0x18742f386250162 0x106c2fd824188e6 0x209403d80a7045a 0x11e42ec86210a32)) (q (w 0x1ee009881b105e 0x106c2fd868b0481 0x146403d83f1045a 0x206c41285d90c42) (w 0x1ee23c882f0026 0xdac25e8625160d 0xc445438a83103e 0x291449987050e4e))))))) (q (q (q (q (q (q (w 0x20bc03d88250c42 0x2a8203dc0131036 0xf641fc87811526 0xc34410870300f6) (w 0x6fc41780131036 0x1cd43b08ac680f7 0x170c2cb8a310cca 0x242c23c81bf1042)) (q (w 0x129a053c4791042 0x1622120c311062e 0x209455984a30836 0x29a41b58b64870b) (w 0xf642e185970c76 0x299439889890a12 0x2aaa251c63f07ee 0x1cd416b863b0b2e))) (q (q (w 0x145e1988aae894f 0x1c343b084a70945 0x205c40f88290cca 0x181c31286230c42) (w 0xe16009881b070a 0x2be2251c3a7100d 0x1c4447b85c50a9e 0x170a253ca3102ba)) (q (w 0x1cea2bdc3d1074e 0x170a2ecc9530b5a 0x1cf42ec45f98b5a 0x17a450245d98c0e) (w 0x2b3451185c28d17 0x1a2c2f3830104a6 0x171455785690a7a 0x28c40ae84a70bb2)))) (q (q (q (w 0x181c39e80131036 0x129e311881f0c42 0x2da229ec57b155d 0xc6c22f86f51312) (w 0x207c25384030a7a 0x206c3128623102e 0x181c39e881d0026 0x128c2e144a78c42)) (q (w 0x4c40d84a71506 0xf5a251c6210c0e 0x242c25144a786d6 0x1712251c6070e7a) (w 0x188c3108aaf06b2 0xe1425183f50622 0x6fc1868821014e 0x1ee03d80131036))) (q (q (w 0x142a053c91f0c21 0x2b241ec85b70e82 0xcdc407854d0a9e 0x160452d8a0a837f) (w 0x1dd455c87310cbe 0x2064411850f14ca 0x20a441585990026 0xf5c1fb8976861b)) (q (w 0x16dc26080cd0e86 0x11e427f846f08ea 0xcdc40781bf0a9e 0x4c40d807b1042) (w 0x118c19689b4837f 0x55a196c77312de 0x76c0918583008a 0x1b1455d832c870b))))) (q (q (q (q (w 0x13fc1f486d10fea 0x142a196c4d909aa 0xe141968aed0902 0x199439883f70e1a) (w 0x6fc40e8a650c7e 0x20ac2cc830d104e 0x4c3f188191046 0x18ac40b84d909aa)) (q (w 0x132c40f86271052 0x203a0dfc82100f6 0x2b441ea430d8aca 0x11dc1e784c2865b) (w 0x18bc1608580879f 0xf3c20185d10bae 0x26d40ab80cd0226 0x209c287832d00d6))) (q (q (w 0x1c3428583d9061a 0x1cc44e9872507ee 0x29943b9863f0cca 0x20a43158817098a) (w 0x207c3138515037e 0x20b4410807b0996 0x15fa1fac0131036 0x1b6c287838506f6)) (q (w 0x16fc3fa872d0b2e 0x142c2a7834f07b2 0x23dc1fb870d0c16 0x1dcc31f86650e62) (w 0x20bc2f585b314ca 0x206441183f5070b 0x18ac40b84d909aa 0x189c28a81bf1052)))) (q (q (q (w 0x208403d84cb103e 0x130a1fac013105a 0xfc411684190792 0x1cfc0358113065a) (w 0xf263b98725136a 0x28644a6854f1675 0x11d420c84c10672 0x143c1e480cd08e6)) (q (w 0xc343b988270e4a 0x189c28a8829104a 0xc36009881b105a 0x203c2a6856914dd) (w 0x161c58e43c9866e 0x1bb41e488270a1e 0x20bc2f5848f0fea 0x20741fa8479061a))) (q (q (w 0x135426288191046 0x20a4009881b09b2 0x207c3138515037e 0x20b4410807b0996) (w 0xf261a78534861b 0x48c32c86d1068e 0x26d40ab80dd01b2 0x209c287832d00d6)) (q (w 0x1c3428583d9148a 0x18fc332872507ee 0x1f8c40c88230ee6 0x20b441480131036) (w 0x135440c8823070a 0x18ac40b801309b2 0x189c28a81bf1052 0x208403d84cb103e)))))) (q (q (q (q (q (w 0x2daa009c82d061a 0x115c22d873f0246 0x200c413850f038a 0x1dd44e987250cbe) (w 0x20644118a650ee6 0x1cf424084790fc6 0x1b34397847f08aa 0x4c27f847f0fea)) (q (w 0x14540df85b3061a 0x18ac31388171052 0x136426a88191046 0x208403d84cb103e) (w 0xcec1eb4013905a 0x207c3118012837f 0x4e03d88210996 0x2aca186c443085d))) (q (q (w 0xcb619b84750166 0xcee2a28363124d 0x1d2a1c2c7530c15 0xccc5ae43f58df2) (w 0xbfc179895288af 0x4c26e87c502ba 0x1182009c82100f6 0x102c22f407b8816)) (q (w 0x15ee06689b48947 0xb1a2c3c0d3147d 0x191400945bf8cc6 0x188c50c40139042) (w 0x1a2e159861e8bb3 0x141a227c44f1481 0x113430147038e2a 0x186a38ac61b0e23)))) (q (q (q (w 0x17d457b472784c6 0x1124261472d8bee 0x1cf608e84ba8e77 0x6023a0c2cd04fd) (w 0x18ea3a1c02d0166 0x75c10a474f85be 0x11d4221892c8edb 0x2bda3c0ca170672)) (q (w 0x19623e2c55b0aba 0x195a3f1c11f0246 0x23d2401c121024a 0x2c3f443838706) (w 0x1742403c83f001a 0x1c40348178bd6 0x206e3118514900f 0x295240fc08307ad))) (q (q (w 0x7c41084821808a 0x20962c585c29047 0x2b12413c5971649 0xc4c25648298886) (w 0x20fc40344ab8956 0x201e1588300895b 0x238617882ab05f9 0x12b2475c12b0285)) (q (w 0x23aa479c2f305e2 0x7440dd48eb8182 0x242e0d5821091f7 0x12b615582b10959) (w 0x244608d84f702ad 0x54a492c9f90ff9 0xb1435d86610bc2 0x67c10c415393d2))))) (q (q (q (q (w 0x253614289f08bc3 0x254e26180af0ff9 0x255e19c807f07a9 0x267c07480eb0ff9) (w 0x267c53e895292ef 0x130a4a9c93f13d2 0xf441eb88e700a6 0x239c4a9499d8712)) (q (w 0x279659a861892a7 0x287a4fcc21513e9 0x2532502ca191632 0x175c0cf821f0452) (w 0x1ce439087450a6e 0x1ff24a6c63d0b6e 0x24fa505c083010a 0x1d0c23a4a178c4e))) (q (q (w 0x189c28a4a1988de 0x67c4ee4a1d8a9a 0x27762a2854d0a9e 0x27bc45b82911036) (w 0x189c31e849b0932 0x25dc4f88479019a 0x13c419b8ab3133a 0x267c52989a7127e)) (q (w 0x188c49f481b93d2 0xe044a9896694c3 0x14542a283630632 0x189c4ce881b14c2) (w 0x269c19b8a531566 0x206e49f89e9133e 0x267423b895307a1 0x27a449f899f08de)))) (q (q (q (w 0x18ac4294953934e 0xa44066826f0452 0x25dc4f88b5b116e 0x23f44f78477133a) (w 0x24fc4f489530702 0x267c23784f1134e 0x1d4c2f5860e94d3 0x29a423c863d026a)) (q (w 0x27c45ad88b70522 0x27bc23b899d12ee 0x11bc4a9838111fa 0x27a449f84f1116a) (w 0x24fc31189a7133e 0x272c1028214826b 0x26760f8821492a7 0x202c1e689531552))) (q (q (w 0x17ac48a88b313ea 0x11cc23c8b5b116e 0x22d4198831b134e 0x268453089a5062e) (w 0x267c4f481351036 0x202e278893f0c56 0x24562f582910d45 0x1a9c30c891b1411)) (q (w 0x1a8e351826f0bd2 0x14d43a3c7470ba5 0x187c30e854f0bd2 0x245445b86a3050e) (w 0x11ac4bb89f10452 0x18ac429880b019a 0x24fc3fe894f13de 0x267c09a83390636)))))))) (q (q (q (q (q (q (q (w 0x269427888b513d2 0x1a8e40d89a114c2 0x138c31c82df0fa5 0x8540dc480b898a) (w 0x14c02c827f03a2 0x8a44f8880b0986 0xce431e85d3043e 0x27a43518389116a)) (q (w 0x274c278893f133e 0x153c29a87231302 0x4d418d8a61134a 0x187c582881b1342) (w 0x27e20dcc99f0932 0x138c3e9491583ae 0x253e08981190986 0x198c2c08631058d))) (q (q (w 0x18c639187310e52 0x18c44fa80831229 0x27a44d0854f0a6a 0x14c02c89f88c63) (w 0x29844f289158986 0x267c4f483890932 0x254e35189a7127e 0x4c412e80f9018d)) (q (w 0x260440584c308a6 0x184c31885350e46 0x6e44a789530a9e 0x26944fd831b0c7a) (w 0x2440d89a114c2 0x27a409a86a30712 0x126423984f1127e 0x15644fb40c7933e)))) (q (q (q (w 0x14d458e81d9044a 0x1c843a282c7058a 0x1dac3b082df0cc6 0x18f4271880b0fa6) (w 0x22ac49f84b109f6 0x17ac21984f10ff6 0x253c06388b7122a 0x1a8c1c4862b10a6)) (q (w 0x268449f89fb134a 0x27a409a831b1036 0x189c2788a61116a 0xa9445b40c7927e) (w 0x14ec390875313da 0xa14140819f050e 0x1d8450641b989e2 0xb1426186b3098a))) (q (q (w 0x2d631e821f016a 0x246c25088ed0a69 0xb1406986b90f62 0x6e44f8822902a6) (w 0xf4c04187fd016a 0x27ec45a83390636 0x26845308627134a 0xb7c23984791036)) (q (w 0x1e3c0b0862b10a6 0x31c18c838111ea 0x269c4cf81350662 0x2d627889e9127e) (w 0x75c05a83cd13f1 0x26844d282df13fa 0x27ec2cc862b10a6 0x298427881350c4e))))) (q (q (q (q (w 0x2d64f4893f1036 0x130c098812d0ff9 0xc641c083391692 0x267c09a8331018e) (w 0x6e649f89e9134e 0x17ac29a8add0c6d 0x11ac50288b711da 0x22cc2cc89f5016a)) (q (w 0x27ec45a831b0c7a 0x26845308627134a 0x1f4c16f81191036 0x31c31588530372) (w 0x267c4f481350662 0x2d627889a7127e 0x25dc4f8822902a5 0x17ac45b44e3819a))) (q (q (w 0x1ec43a484a10ba6 0x54c16280d30d6e 0x54e278899f0452 0x6a44a386170ae9) (w 0xb1410f82850502 0x27c453d87290cc6 0x584271847302a6 0x27d447a80830f1e)) (q (w 0xb7c05a83f107a6 0x214c0dc87d30232 0xe0431389a50c56 0x298445a80c70632) (w 0x269c09a831b0662 0x13c449f89e9133e 0x24b205ac81b1342 0x10944f489a71416)))) (q (q (q (w 0x267c233893f0832 0x2492063c9f5016a 0x4d623a83d7004e 0x267c49f80b5084a) (w 0x25320a9c9e9018e 0x281442988ed0b32 0x106420189a70c56 0x24fc05a8423116a)) (q (w 0x268427888b3133e 0x268450b89fb134a 0xfc40a9833708da 0x31c21189e907b2) (w 0x267c05a84190632 0xf4a0a9c9a7127e 0x27a40a98929124a 0x267c49f80b5084a))) (q (q (w 0xcc409a4153818e 0x2d421289e902a6 0x31e063893f133e 0x31c49f84c10169) (w 0x31e1d283fe816b 0xf5209ac0b10309 0x167c31b41539256 0xcc61c784c28373)) (q (w 0x8621c7c1b30505 0x852271c1830302 0x6da2acc3d300b6 0x6de2a2854d03a2) (w 0x1fb2318c9850589 0xcdc2a6463d8452 0x6de19b81b68d47 0xcaa35bc9b71195)))))) (q (q (q (q (q (w 0x10022f6c3050bda 0x274c2ea44018756 0x1c86114826c8d73 0x14a4295880f1175) (w 0x28540a98a528e47 0x119c4964153866e 0x14844e7476b8886 0xd6423a47fd8616)) (q (w 0x199c02e480b86c6 0xac2a6405d8ca6 0x17ac30646678052 0x252c28b481b91ee) (w 0x15942a349158622 0x16a64dc85a8924b 0x174a494c5990c6d 0x37c230492b8a1e))) (q (q (w 0x213408c87cc927f 0x253626e8506928f 0x16da4a7c0df147d 0xf7c1e149538c86) (w 0x23fe32588fe92ef 0x1a4a32ec65d0dc9 0x1b4a372c1dd0cae 0x2616463800b000e)) (q (w 0x267e108820103e1 0x2c00381830421 0x268600580070302 0x215c00580070fd9) (w 0x8440298aea934b 0x344d249a7842a 0xb543128242934b 0x27960f38182939f)))) (q (q (q (w 0x272a4d0c00d1341 0x27a62e085c5075a 0x258a4f6c2cf0421 0x27be20589638bd6) (w 0xcfa4f8c7550c1d 0x734108433f829a 0x27de23a842a93eb 0x27e61f083ef1105)) (q (w 0x27ee3f084930f39 0x27f645484930f5d 0x2402504c80b0ae9 0xf3423b490187de) (w 0x24060b689009417 0x285e42984cd0f91 0x284251fc3730781 0x13743e84a61884e))) (q (q (w 0x17ac3cc4a698996 0x29be191883494db 0x29ee16a80b1139d 0x210237bc6f700f5) (w 0xdb45254a7d8a1e 0xecc034436d86ea 0x26ee53489ba8767 0x85a541c2b30601)) (q (w 0x2a1e3338a85836a 0x2a4e013802d042d 0x188428d4a95826a 0xd8c3b74a998b2a) (w 0x2a5a552c61b0c3a 0x2a94301844d0626 0x9341cd8a3c952f 0x18d42db81fb038e))))) (q (q (q (q (w 0x71e32185b90c6e 0x14222dbc31707fd 0x1540f84a3d87be 0x7340c889f5042e) (w 0x2abe2a885b89557 0xdcc49986e90785 0x1ac10a4ab989ea 0x2b0e2b885c49577)) (q (w 0x12f2562c25305f5 0xff418c4ac786e6 0x1bd64c086f487fb 0x10bc59780050681) (w 0x190c2cc892e8683 0x2b262b68546925f 0x193a566c1750601 0xa9413f4acf854a))) (q (q (w 0x143c48e877495a3 0x218424387a6923b 0xc0188a1895a7 0xd7e1af857695bb) (w 0x2b8e3d084870e15 0x2bae0cc8209135d 0x1ec2576c2a50601 0x22da579c481090e)) (q (w 0x2bd657987bf0906 0x2be644584930f59 0x91257dc2a10601 0x177e12c85df0172) (w 0x2c1657a8af91131 0x852583c5df0501 0x1ee2588c05900a6 0x22d2589c8b10906)))) (q (q (q (w 0x84258bc7bd0906 0x2c41224b1980aa 0xbea594c28304fe 0x6cc4d74b2d84c6) (w 0x64410082090422 0x2cce0c889de9663 0x85a2acc0830ab1 0x11342d44b199632)) (q (w 0x16a630f89e90c36 0x85a3a0c7411651 0xe444744b3583a2 0x15c44f44b378622) (w 0x2a2e0af8a8a9677 0x2d7615a82eb05f9 0x2d8e42283df1069 0x16c2414c4691051))) (q (q (w 0x14ac3b745b18a5a 0x12b615184ac8edf 0x201a470c17111c1 0x2bcc57c4b6582ea) (w 0x2be60b88b5c95e7 0x284a54ec4f71539 0xbb44754a138c86 0x250e006894291d7)) (q (w 0x283235ec6410d79 0x13ec49f4b5d8c86 0x1ee279807a927f 0x1fba5b3c1e50429) (w 0x13dc58547ef89ea 0x2ad627e8ab49617 0x2d7a49ec4f71279 0x2d40094b5f862a))))))) (q (q (q (q (q (q (w 0x158e27d856296d7 0x28f23fec17f0ff9 0xc2458a4a3d8c96 0x2c8e3258b22962b) (w 0xaf21bec30706f9 0x5ec37242bd89ea 0x2a964db8aa48dcb 0x248259dc1911675)) (q (w 0x190451749218c8e 0x2c9e3238b26945f 0x1f1257bc52515ed 0x149439647c58a46) (w 0x29662918a588e5b 0x1c4a3e1c4fd0f85 0x1407947138c86 0x192c52d40f181e2))) (q (q (w 0x128e27984a281e7 0x25da24ec49d1579 0x13bc51e497789de 0x296e3238aca947b) (w 0x2b12554c1991551 0x5cc5724acb84aa 0x28d627a8a3496db 0x1da5a9c64516a5)) (q (w 0x26925b7c6530cd2 0x143c29b49a590ae 0x2dce4e082fa96e3 0x2dd6018854111f5) (w 0x1d6426e89590a0d 0x2c6410281f08eb3 0xa6c17d4b778422 0x2dee18889ca96f3)))) (q (q (q (w 0x1ac5bec19f042d 0x1c7e38f851296ff 0x17025c0c5930429 0x199a5c1c52b0a5a) (w 0x9c1414b858bc6 0x2dee5bd8574970f 0x2e26387898116b9 0xd0a5c5c1b31549)) (q (w 0x2e2c1414b37966e 0x2e3e2c88514971b 0x5362a3814d0aed 0xf522bbc3231115) (w 0xf8c43c4b918102 0x9641404b938f1e 0xb7c35e4b958c36 0x2e6631388a8972f))) (q (q (w 0x2e6e468855111bd 0x2e76466855111b1 0x1c2a5cfc00d09c5 0x232c003800b001a) (w 0xcfe19f854c9743 0x22d444d807b1115 0x2e962f588969747 0x9f25d3c3730b09)) (q (w 0x26840d482110596 0xb2e17d864f05ce 0x18425d4c62913d1 0x2bc07647558eaa) (w 0x2eb60d4827e9757 0x27a45c18b7b135d 0x2ebe1fc817696f7 0x2ec617482e71341))))) (q (q (q (q (w 0x2c2430d844d1481 0x14525d9c571169a 0x39c1404bb58c52 0x2ee620585d0976f) (w 0x231a1f6c3ed15ed 0x26125ddc8cb0bd6 0x2c006870b0bd6 0x61a5decbbb000e)) (q (w 0x14a4003800b001a 0x2f060d9814c977f 0x6025e1c2331285 0x2f1e0058bc5801a) (w 0x236a5e4c4470c05 0x134c4544bcb8bd6 0x17ac4244bcd8fc2 0x2f4615982fa979f))) (q (q (w 0x18325e9c0830429 0x2140df4bd58aa2 0x45c08a8658837f 0x45e0688658822b) (w 0x2f5e175812b05a9 0xa02584c4791611 0x6b601681ad1786 0x1ea5ecc1e10421)) (q (w 0xa45c34bdb890e 0xfd61fa85d4970f 0x8423a3c7470a6d 0x3a41404bdd8352) (w 0x2f860d9827e97bf 0x2f8e32087650d79 0x255628389550d79 0x187a5f2c5f70315)))) (q (q (q (w 0x2fa630d8be78e22 0x9ba5f5c2b30ada 0x111c53a4bed8452 0x1e825f7c7110c06) (w 0x1c3da800b001a 0x1c38b4bf18f6a 0x2fce45f800d0016 0x2fd600680070305)) (q (w 0x3400580070fe5 0x4643e847f390fa 0x2fde0ab893d10fb 0x22825aac56516a9) (w 0xdcc44d4bf98a1e 0x49c43e4bfb90f2 0x2ff61b9873690fb 0x2c625ffcb831341))) (q (q (w 0x300e0c68c018376 0x301606f80d30f59 0x28c2603c6491541 0x22d43de86490926) (w 0x1c4b24c09816a 0x2672605c00b001a 0x1f224cec0030052 0x3544274c0d8236)) (q (w 0x35441b4c0f8f4e 0x1e3a602cc050f4a 0x22a2608c16502ce 0x301e05a889b180e) (w 0x302a609c00b001d 0x1c3674c0b915a 0x22ec60ac00b001a 0x26160068984982f)))))) (q (q (q (q (w 0x9c260cc6430ee9 0x4645454c1b81be 0x704127818a983b 0x15b43454c1f8a4e) (w 0x2e8e37c8ba29843 0x2361b0808d006d 0x14be297852b0c31 0xf0c19183731199)) (q (w 0xc8c1e24c23878a 0x2de05b89a6984b 0x1b32613c91f0c19 0xf9459f4c2989aa) (w 0x30ae26c8a58967f 0x30b626c84d50da1 0x30a252fc48f14bd 0x6c0d34c2989b2))) (q (q (w 0x151c59a814c8037 0xa3c145865a985f 0x1fe03f89be9863 0x1422619c7330b01) (w 0x13743e74c358996 0x30de16b82eb16ba 0x1d0a61cc085042d 0x10d420a4c3b8712)) (q (w 0x30f6091864c882b 0x2b2261fc5650c35 0x8144f44ac98356 0x30cc60c4c4192a2) (w 0x16fc31f4c438b32 0x311652c85368b7f 0x9ca4e2c54f1389 0x15f425e4c47833e)))) (q (q (q (w 0x1f94602457d8c76 0x312e17986ac9893 0x1db2624cc4913a1 0x55c1638c4d80d6) (w 0xbcc15886ac989f 0x5c447082ff0602 0x314e035821698a3 0x29c633e8a71189d)) (q (w 0x29c2627c19f0421 0x222444581270c8a 0x191431f4a718c46 0x1f3c62483f71116) (w 0x265c53882d705be 0x265e42786231112 0x2524139806b0bc1 0x31440eb87ad180a))) (w 0x1aac33187cf0586 0x2a9c31f811907ee 0x8a405a888b0c8a 0x2f0c837112e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425502),(13,1324114368224616471),(46,1541626551262151097847801211600902),(48,6383294111765882896523),(61,12618090910408166268950),(63,1040445877024596103),(70,941344690694856838),(83,4722911475605470642232),(90,95),(91,116010222174363),(99,941365585442832528),(101,534854176828931903333271257224),(120,117659959230615),(121,13577312604388663763017),(138,15089733908563463725062),(139,123615100178949695544115210),(153,119859250954395),(154,98416425255046),(166,9150666051479267508390),(169,8523422700980246069390),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(197,14905419600110310195234),(198,95117554827398),(199,99515601338502),(206,194621209362531),(210,3813582614325309221811945441273082303073534018),(211,1324114368224616454),(214,68915671629080378624761991),(219,69823804979453883109982342),(220,14020102020550418202669),(221,1035927981128999046),(223,1040445326933483655),(225,12322848430735546228806),(226,7302553858654636807934968194465862),(227,4237642502641024136902981601790237691821367330),(231,109962371203209),(238,1342104577746755594),(239,1342130966025822218),(246,1053944579064430763),(247,1053937981860438154),(248,1053944578930204810),(272,16616688732438838669006218255830958086),(275,1121529363693240532),(278,9187564041576107335884),(279,11289668611578937106450),(280,11289920815357093109778),(288,136354006221005),(289,1089971177462849682),(290,1089973376486105234),(350,38689869442725882091987023),(357,8412557571909225930902),(385,67963555842068352477073370509482319890),(390,1089990971155439762),(391,14794739153262386675778),(405,12027664488512367419398),(406,1040450275608486035),(407,12027736550504451858438),(408,579422437386256546727319519370),(413,74962256293719262833090758),(415,8523413693231168536710),(416,4908912642396202648349303235002568),(425,7627077366491404415415201427030088),(427,8560329705974532849870),(431,1117024664621293736),(436,8892371093803075444872),(438,2028466291749516073564784185065478),(439,9187568545176003158217),(443,247605539200120032794440384522),(445,12175256455500821782538),(446,262473514573395310948597170186),(447,12175328519691929477130),(449,1058459725644292241),(450,15200693644017212915800),(451,1058466322848465038),(455,1040432681274695830),(464,1630361895557636173),(473,995390085313699978),(476,4722888963654916227154),(484,13208332681419164295238),(487,544759813907237043329574289551),(502,2292182181531633852519286414000145),(505,1026937277300465809),(506,1544798451580682290),(507,3547423),(510,8892357580805304320145),(512,1080985420631179408),(514,13208413748962376736809),(521,12470404365078758055954),(522,12470512453119216607250),(523,1067481768373346442),(542,517250467801930458530140274575428035346498),(551,134706416558269),(555,1121523315976560841),(568,68916704763853643288092819),(590,9187568539678377894089),(593,12618090910408166268998),(594,1121521666105114777),(595,113812742193227),(597,136354006220952),(598,101716369547318),(624,2028478672963555933725056765018140),(625,788210208669253766),(627,14832844956),(628,106389641527148872540094481),(630,316941969755201819257287737366),(641,1058459725644046478),(648,194620672491619),(649,194621209395299),(650,16242262243),(651,70730204196260227071967433),(652,15705358563),(653,16242229475),(654,136355079839911),(663,16711983320),(665,1040450275608019079),(670,8892384605701536342214),(684,114363102257291),(687,12617752721),(688,13282196222757367775272),(689,1288077325875019790),(693,1121523315976626377),(697,1080992019110232232),(698,1117020816129196200),(699,963826951549214791),(701,680113918785617934),(702,63145347830451359732031829871780257818),(707,28411823044005510519136270),(708,1085492868750647503),(711,12617973793),(723,968376736504135827),(724,75264524669134864467296428),(727,131957302050988),(728,130307833176236),(731,959381633421082768),(735,4722789854223926640666),(748,9187523509179930837204),(751,134704335896755),(752,73147908112899957978529851),(758,247614002861602096447494873094),(764,132505111470253),(767,1121515068766748853),(768,136355885498548),(769,134706416484532),(770,136355885252793),(792,18136064262251954405949466),(798,56220437682920203387068467),(799,28992077918),(806,14351864145614343323654),(807,12550865069),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,1508763056686546982),(815,3481969),(816,3514655),(817,3547451),(818,27717009502),(819,127008760782983),(823,3514653),(824,3547421),(825,3383583),(829,1121530462063755417),(830,19261292638),(831,14647165183078376472610),(832,11548112178695171801122),(833,14499591248083033849922),(834,3187043),(835,9187573042176412975271),(837,136904768684201),(839,3186987),(842,1612416766616059942),(846,3186995),(848,316949224343213723158590046230),(849,1040455773166624934),(850,3449143),(853,3547447),(854,963869287847886934),(857,3383611),(858,3416379),(859,15369437304),(860,1878064824006098994),(862,1711434386572542012),(863,53332421574717),(864,3350845),(865,80273610948675),(866,3187015),(867,2028448957264014187361744988487686),(868,3219787),(869,14647165200672710262850),(870,14942313105852063088706),(871,1035908187906162790),(872,15052993570294320398402),(873,1089951383434608754),(876,1080944184179867760),(877,3187019),(878,702641815480746012),(881,3383631),(882,19949416044135956002979846),(883,4722789864670293966862),(884,3514703),(886,3187027),(889,3383639),(890,3121495),(891,21269980649851854681295169527417667606),(892,3514711),(895,3383643),(896,2842911),(897,316945294633278684609959657504),(898,3514715),(900,1121523864993988761),(901,1116972981198831736),(904,134706416525492),(905,106696891032379381192032336),(906,9187568547375093317812),(907,1053922586415644778),(909,1288077325875019802),(911,224308023345251),(912,11437499272096421175334),(913,125908511481958),(914,3449191),(915,1121523863249158325),(918,299616854756740847033538379810),(920,3416427),(921,3481963),(922,1540129),(923,3394610777814538125334),(925,8117553797862142460053),(926,104575551798932480008347677),(927,576512431497625622),(928,8929075413172348158118),(929,116009685147786),(930,3383667),(931,35063091988392191935791142),(932,3449203),(935,14020102016151365050397),(936,3210003717241516040217),(938,2596448042192571278011380361789472),(939,53332421574688),(940,113945981302062516168556573),(942,576509136654090295),(943,53332421509152),(945,576520132240310332),(946,25569525854),(948,8486475169637500305608),(949,8412692696942356586638),(950,11745214507),(951,1080992019110232231),(952,576524531226361948),(953,28186771550),(954,28455207006),(955,1121529912375042229),(956,122408203798455938494070850),(959,7708172398800219968447085843800093),(960,8412683685340961161351),(976,684627416971264024),(993,38688983926947801589170246),(994,299615645683329272013247643682),(1009,15089733922307694616582),(1010,12617752729),(1012,819735405792378934),(1014,837749804301860922),(1015,100949254004974105169363023),(1017,927840490828922958),(1018,14315123807345938333762),(1020,981864992377716826),(1022,29922832695026112912244742),(1025,14942272563556993163270),(1027,11342708889),(1029,128107534688406),(1031,1044962122311327951),(1033,837771247530205330),(1035,1666398390298886226),(1037,15532735037343917735992),(1039,932356186829086859),(1040,262466865186225991416331493382),(1041,8633913992245572583562),(1042,132506923434155),(1043,16174129233),(1044,119861331779735),(1086,119857236893723),(1136,12147990681),(1137,196819561537603),(1138,196819561537571),(1139,125359158403281),(1140,113813011112078),(1141,8117409665079062012051),(1142,1117019159009239136),(1143,1117019161626460249),(1144,1117024659184681049),(1145,851280396406726710),(1146,932357836364963985),(1147,3449209),(1148,102261024579611),(1149,1049465169229701254),(1150,1026940026482163865),(1151,13577312604388730871887),(1152,299615645461932319828600889361),(1153,13872496542763753201752),(1154,1035947773545725979),(1155,2892063),(1156,3088695),(1157,127005338452137),(1158,4722911482202540408888),(1159,576514084724932640),(1160,1288079523354746894),(1161,4722803383716452892704),(1162,8634058129426230091926),(1163,8855473062466563088465),(1164,2028448957264014187371642338213922),(1165,3481959),(1166,38689869460746878073749542),(1167,25301090398),(1168,4464634545523806421080),(1169,15200693644017212915768),(1170,1121528813870399654),(1171,74962256293719262832951494),(1172,14020102020550821240892),(1173,13651113095330943262770),(1174,8412692695292820635790),(1175,508965588745044048),(1176,1058448728514674830),(1177,28723642462),(1178,4722789852024635015190),(1179,846813858651195502013163159567),(1180,101167351095319),(1181,106389641527148872540037137),(1182,1288079525166710798),(1183,1540279456911474743),(1184,8043712770668483002454),(1185,1026919683100868776),(1186,940924499295048782534328803338),(1187,927843788289327131),(1188,1288082823433101326),(1189,118211527385238),(1190,106390194929471083826642973),(1191,28412966746644430125793294),(1192,136905372827879),(1193,1657386792527921232),(1194,2596448045517117281951610592264224),(1195,968388282986668167),(1196,3514721),(1197,3481935),(1198,86745150360733360006496288),(1199,2892123),(1200,2580767),(1201,316949224306275218258162835485),(1202,80273610948704),(1203,1040449725382910154),(1204,127005875364010),(1205,2810167),(1206,1292563883072208918),(1207,3449175),(1208,2810143),(1209,3088727),(1210,1292563883072307222),(1211,12322934001327489499150),(1212,96218878427275),(1213,1040432131183337622),(1214,1117010367546597430),(1215,2028466290842674116885172300431366),(1216,3416445),(1217,824241204979908742),(1218,8929251051358054056050),(1219,2596388618048186500223332623056913),(1220,3416411),(1221,968388282987126926),(1222,2031745),(1223,108203104070562660382826534),(1224,2744607),(1225,2951834874649145196561),(1226,1085494517078286505),(1227,73450139585821868045287456),(1228,8929260079443331440723),(1229,13208413754460270542886),(1230,8633913992245572591751),(1231,8633927509091969974410),(1232,1026919682832433320),(1233,1053905541636317280),(1234,837768498281513018),(1235,96218677207186),(1236,119857237196827),(1237,113812004266123),(1238,13872496542762679066649),(1239,9150670557827942875304),(1240,100617059377294),(1241,1035930179346415643),(1242,576512431497592846),(1243,16711983288),(1244,16175014089),(1245,14631010397),(1246,131955691233424),(1247,1040445877024571527),(1248,1116994424628682904),(1249,8634058125027579117706),(1250,16174129257),(1251,1085496165473288361),(1252,113812742193233),(1253,130307833036972),(1254,7261870236196289693586831184281622),(1255,56826413423925238221193362),(1256,1288079525166710806),(1257,3416435),(1258,977373487780929670),(1259,936862532081139847),(1260,1666398390298755122),(1261,34758831188952051322503190),(1262,4685796227187843842207020426387478),(1263,837770697841672348),(1264,102266930798748),(1265,986402131606552718),(1266,842269349062525062),(1267,14020102020550485614621),(1268,132506856521900),(1269,13023977843318680387640),(1270,103916399616166),(1271,316949224306275218258498379805),(1272,2596448045819348736855267885908000),(1273,13651108582383788974135),(1274,101716571013289),(1275,65894427117316265315844242),(1276,1080977166776803345),(1277,9150287705671201398812),(1278,9150566928848098377817),(1279,103915594293390),(1280,11585073225236054728730),(1281,12617965737),(1282,616567288431679170618536394952),(1283,1089975025887764626),(1284,9150634525731381903510),(1285,7933045822529712865423),(1286,14020102018901151023164),(1287,101167351906355),(1288,8486470663288824971398),(1289,1657386792460615728),(1290,1040449725315760270),(1291,837755298839748666),(1292,972895730300936330),(1293,113643749955257344492765209),(1294,1089998118115131558),(1295,75264635363109006095352008),(1296,1914089222441615402),(1297,15906218144),(1298,1482912),(1299,1094495120471548054),(1300,316941969976585270535435534358),(1301,1288077324331466777),(1302,132505983910093),(1303,544998783139381304),(1304,4722803383716721393696),(1305,4722789871818260496410),(1306,4722848418613416312911),(1307,53332421525578),(1308,23287824478),(1309,1292566082363932698),(1310,12987016787981905813536),(1311,100949253964441708053258310),(1312,134706416484541),(1313,1630365194696540234),(1314,136905372786896),(1315,1558298803491651610),(1316,103366442328217),(1317,2028466291749516060052333485178886),(1318,16174940265),(1319,10551960980964577091606),(1320,702645114417455128),(1321,1040449725517127830),(1322,262466865186225991416331452422),(1323,316941969902793790644325449754),(1324,2454431560583041301546289728946210),(1325,14020070494803673833564),(1326,4722789864667475001361),(1327,871548477747684348346489184288),(1328,73450730012249808406995078),(1329,4722875448457719054384),(1330,27918336094),(1331,4722803383716452499485),(1332,119857237205085),(1333,102816686514329),(1334,1089950282781990928),(1335,7600878270131204579382),(1337,4722789853673566847002),(1338,118761685926023),(1339,113813011087441),(1340,114363102478471),(1341,56826413423925238221193367),(1342,8486321992267675230262),(1343,11326598117525976858630),(1344,1310777),(1345,16711491744),(1346,127005338222727),(1347,127008761045127),(1348,13208413754460270772294),(1349,10551960978765352484889),(1350,8560329705974331457736),(1351,1121530463808970968),(1352,16711418009),(1353,11745288327),(1354,98418035974282),(1355,616567288431679170616388649127),(1356,1062978720112394410),(1357,6937391252185562137352696987500616),(1358,1558296054712582203),(1359,8523364151436311453843),(1360,4722803383716721328160),(1361,1396163716999209010),(1362,9187577558973266985127),(1363,4722789854223926706202),(1364,1117025214578606253),(1365,1053944579802652841),(1366,499769),(1367,111225898316026438285582384),(1368,936862535503929483),(1369,1040450275608510671),(1370,1288072926284955665),(1371,136905573990583),(1372,4722848418062922276878),(1373,11745443855),(1374,8929206035155875651785),(1375,9187573055923462799573),(1376,11611144349),(1377,136905372598441),(1378,12617949363),(1379,104576031423286146071388186),(1380,1121523315976298665),(1381,1482931),(1382,12349284497),(1383,136901748514989),(1384,136901480038566),(1385,9150422813659485626426),(1386,12175256455500821782571),(1387,136905372786893),(1388,1310781),(1389,1085494518957662409),(1390,118761685573767),(1391,576524530286821436),(1392,38689094629935189986861085),(1393,74959009283906837427200087),(1394,12550668445),(1395,118761685827607),(1396,316941969976585266137389023254),(1397,9150670554526656077992),(1398,16711606432),(1399,2271899778577775247328590166507564),(1400,2271899778577775247328590166507581),(1401,117657945710681),(1402,136349643120727),(1403,279807395206457740615961870370),(1404,136901748301977),(1405,12282306720),(1406,12550774944),(1407,2068998919981883390543564107759622),(1408,75264524642109967228846280),(1409,118761685434451),(1410,136353804386393),(1411,9039854957905986379926),(1412,136904768413785),(1413,190221619183645),(1414,3039579),(1415,118211594076231),(1416,11745321099),(1417,1053925882802675799),(1418,282280555275775397087943393298),(1419,1089954680358510679),(1420,11745411211),(1421,13208386729564038815814),(1422,916177787583101432530488442964),(1423,53332421574681),(1424,8412566572510404124811),(1425,13577312603838975057999),(1426,16175169617),(1427,113652604392412726822567977),(1428,8929061902373466046630),(1429,4722789869065521537038),(1430,16443179189),(1431,8929206035155875692742),(1432,74962293173675168007315629),(1433,837770697841647772),(1434,128104850071694),(1435,4746653365566915461945481910894726),(1436,1507361),(1437,136905372811433),(1438,12349317265),(1439,13577380161131920498765),(1440,6775141880085588885621298107613254),(1441,8929264583050610270409),(1442,118761684885527),(1443,1666447868389384242),(1444,1026942225773822109),(1445,262473513392650549699564290058),(1446,16711647415),(1447,932356186828841099),(1448,66499000730108219589451930),(1449,32644576221327636767703069),(1450,75264524642109965081100456),(1451,1121523315238314134),(1452,9187564044325960188108),(1453,1121521666105204940),(1454,1711429987989159996),(1455,1121529364297220297),(1456,136904768684185),(1457,8855364996965891448886),(1458,11342651537),(1459,129204361732238),(1460,12765570287955625001019),(1461,174),(1462,12550643857),(1463,193138594659002634868287946758),(1464,13208386729564038815782),(1465,1116996073896124568),(1466,128106460790951),(1467,1067481767030939814),(1468,12617965749),(1469,9150670556728430788776),(1470,11745214503),(1471,11744370703),(1472,129206240796814),(1473,1974501),(1474,1094501715057696903),(1475,101167351849095),(1476,1589832798050156604),(1477,75264635363083714307678375),(1478,75264635363083714307678358),(1479,16242204843),(1480,936862535235526801),(1481,927820695659610193),(1482,9187523484988258820246),(1483,14020070494802264154141),(1484,136355213410394),(1485,9150675058121249792105),(1486,9150639029324163661929),(1487,564555066033151200969620537478),(1488,1116991675178483832),(1489,129666223359703027364331542),(1490,1089988765688963158),(1491,13355924648408021327914),(1492,132506721935532),(1493,819740354534367366),(1494,828762948696924329),(1495,8892272009660383592600),(1496,1026924631440089256),(1497,9187568552320681042089),(1498,16242204859),(1499,968375087236792473),(1500,13651113095330339184727),(1501,136355684065397),(1502,9150675030637351862389),(1503,124806650757288),(1504,74962256293718160435437736),(1505,8412557571359201657000),(1506,68915413320611904489603206),(1507,8412526040113757872262),(1508,134706416476340),(1509,1090003059340124272),(1510,1117012564825276509),(1511,1116992770998689846),(1512,16711647401),(1513,113811198918795),(1514,113643749955257346237980728),(1515,842270998262947987),(1516,102816082665638),(1517,103367622207080622914215958),(1518,100617059385513),(1519,968375087236792467),(1520,1040432681274720431),(1521,544998783139414076),(1522,122105972420119519293669410),(1523,9187582063672540201140),(1524,1121529363692978356),(1525,1121529363625836713),(1526,11437499272096421175318),(1527,1103514964042612871),(1528,810742502202212376),(1529,1053941280395296874),(1530,8412526040113959207050),(1531,86446239585475346231984142),(1532,8486484121854260568154),(1533,981897975645864011),(1534,32342160285471893740584982),(1535,1085466477988249768),(1536,8486322025257118032006),(1537,69519950030909061643518086),(1538,117659959230487),(1539,9150566895862279700512),(1540,8928908745346887942176),(1541,98967590600800),(1542,837755298705260571),(1543,963872585039691799),(1544,9663946777),(1545,564555065922452710034360025104),(1546,8486529193589024817254),(1547,1035926881885814886),(1548,28455084126),(1549,1396163716999208998),(1550,10551960980966120595481),(1551,14905496164052754554914),(1552,136904701575337),(1553,6774904233074746505169469876854798),(1554,100949106390486919353589774),(1555,4722911482203211546680),(1556,14942313113000029519938),(1557,20106703344300203978451324000880918562),(1558,15052993577442286829634),(1559,74962256293718159898493070),(1560,123617129618052973334986786),(1561,1914089222441812010),(1562,106390194929471084028362784),(1563,940899114361949886706298396758),(1564,113811198886023),(1565,8080624277619236724887),(1566,117570471193471488425607174),(1567,1121530463808970936),(1568,9187564044875984593067),(1569,508965588342390826),(1570,487304456093550977346198510397108112375842),(1571,1396207697397170198),(1573,7896057742844583190614),(1574,11744403471),(1575,11745443879),(1576,117658281517142),(1577,11745411087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456429,get4 s2456429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d444586451269 0xbc46254a71850e 0x17862f0884e9893 0x31446028a7105f5) (w 0x178416b82df0f9e 0x20dc4cb88970452 0x31443d645e1909e 0x222c0b181670f9e)) (q (w 0x2a822f0c5e1132f 0x2d444583ef09ba 0x17f4156861c94e3 0x190c1f78c349897) (w 0x29c63218a70986b 0x1b1a62ac0db0c99 0x110404d8015069a 0x142431c839f007a))) (q (q (w 0x4ec0ab81550a0e 0x19844ac8761027a 0xb1435d86b30cde 0x13c416f811909ba) (w 0x132c574403d8c8a 0x26e32284f1024e 0x4ee1b383610b89 0x24321b0c02911f5)) (q (w 0x17a45a3439f960a 0xe7e05a839e8883 0x1006474840107a5 0x2ad2337c64717a9) (w 0xec418c467d8cfa 0x30f21d8c5c31372 0x35c62a46b3823e 0x30f62478504968f)))) (q (q (q (w 0x174a2f0c5e11039 0x1c740c585110bde 0xec622583b08bdf 0x112e34186fd092d) (w 0x170c2e285ad16b1 0xff61fd83fc892f 0xf741e04497892e 0x1b84368837f063e)) (q (w 0x9fc58c8a94863f 0x2a5a37ec1b3071e 0x175a54acaa504b2 0x2c644114b598a1e) (w 0x9fa62ac1a91047 0x2ca262bc25504b6 0x16a42e04c598352 0xfc0ff805c8b53))) (q (q (w 0x18ec06780d10746 0x2604527813d058e 0x1c3c1fb86710cc6 0xfe08c82df0e32) (w 0x8c202ec5eb0fbd 0x132c454413d94fe 0x8c6101814683ff 0x4a6329866d0251)) (q (w 0xe8e182830908c9 0x28e0be80a30279 0x2cea09ec0851509 0x25d438d466d83d2) (w 0x1440a3467181be 0x25d626586388e1f 0x29fe03980750251 0x862542c20912a1))))) (q (q (q (q (w 0x15944224219810a 0xd9c01b4c5b9082 0x1e241ef879686cf 0x46c5144c5d93f2) (w 0x152e2b6854a9453 0x21da2b6c6431165 0x141c28584cb07c2 0x2b7e2658ade98bf)) (q (w 0x4a2630c1e10429 0x3bc1414c638fee 0x2fd60058bf498cb 0x1cfc38284590975) (w 0x28a222cca311266 0x12cc2304a29899a 0x24cc518873f0df2 0x261646389848967))) (q (q (w 0x105e02d858d082d 0x1e322c6c18104fd 0xeac1ff4c678996 0x1f7408d88a498d3) (w 0x136c26b86d098d7 0x1166093845889af 0x1f3226dc1270e7d 0x2ca2636c877023a)) (q (w 0x148c30541af835e 0x159430f4c6f8a4e 0x222406f883898e3 0x31d609086c698e7) (w 0x2bc263bc6611221 0x2bc631a8639073a 0x2a844c483950979 0x304a63cc4c914ca)))) (q (q (q (w 0x1f7a609c007001a 0x1409b4c7b89ba 0x49c4184c7d8006 0x32060e88b2898ff) (w 0x3822c6c1850b19 0x8a455340e18cd6 0x1f341b987da8cd7 0x30f61ee8c3c9907)) (q (w 0x220a642c3230a75 0x1b72643c8810b32 0x32260058007001a 0x322e23f83dd1225) (w 0x2c003800d0db1 0x23044388918991b 0x8244f44c8f9012 0x132c4514c918b82))) (q (q (w 0x1a0634082989927 0x1b1a64ac5fd0c35 0x8242e04c97880e 0x4941bc84be9933) (w 0x326e0b187c886f3 0x216442e8bd510c1 0x13344ae8910993b 0x58c0b4877c993f)) (q (w 0x328e0ba82fe9943 0x32e07380cb176d 0x1f4a652c163149d 0x1d5c41c4ca782c2) (w 0x120c06a84b29953 0x2c00387f88967 0x58c3ce4cab801a 0x230c6464cad82ce)))))) (q (q (q (q (q (w 0x1eac2498886991b 0x22a40938860995f 0x32ae44f8caa9963 0x1dea659c49310c1) (w 0x32bc1f0879b0926 0x304a65ac5070a12 0x32cc3d34cb78f22 0x32e626e87e09967)) (q (w 0x1f7265dc4dd0f99 0x132c65a4cbd89ba 0x33065d785c2997f 0x2f92661c1731505) (w 0x1fac42588611006 0x5640ab893d01a2 0xf7c47848038a4e 0x2f962838509195e))) (q (q (w 0x32be0b481670ef5 0x1f72662ca2f1309 0x2ca2663c7bb02d6 0x321c31d4cc998ae) (w 0x333635b89429997 0x1dcc4da896f126d 0x24da667c0d5126f 0x3346489893787b2)) (q (w 0x334e17982f11955 0x244a66ac44d08e5 0x27f462f4cd787be 0x27f665a8cbf18ce) (w 0x11d262fcc9905f5 0x5cc5604cb58676 0x12be18b84ae99b3 0x336e07480eb030d)))) (q (q (q (w 0x2e8266ec2f116f1 0xbcc5904cc5998a 0x337e09884c29643 0x338644283e10f31) (w 0x22544488ba51241 0x236a671c899160a 0xf7c65d4ce5945e 0x32d265dc5070a16)) (q (w 0x17265ac3370e46 0x1f62673c90d09ba 0x32e2674c05d1206 0x2d3a673c50719ce) (w 0x30ec4b34b4f8716 0x249c1af8ab31686 0xcdc391880f0676 0x32d219dc14d0a62))) (q (q (w 0x1d5c454435f8a62 0x6be0c981ae924f 0x240a5a1cce511b9 0x1e6c48b879714da) (w 0x2ece1508bb29877 0x1f7c26e8b890a0d 0xcdc23a4b8991ae 0x2c0038bc4996b)) (q (w 0x33ae2a880a6978b 0x216442e89010f09 0xcdc496490190c2 0x1fcc66b8c8c925b) (w 0x285e50b88508fe7 0x33b60c8856913d1 0x32843c888e11825 0x2c8417c4c1382d2))))) (q (q (q (q (w 0x46c4284cef82e2 0x11ca679c7c919e3 0x17960738bb70bca 0x33d64db8a971651) (w 0x236c46a8bcb1255 0x23342f589289257 0x1f4267bc8cf11a2 0x28c267cca4f13a2)) (q (w 0x1c3465d8cfb997a 0x16643b84cbb8cca 0x32263eb8c8899fb 0x244c61d83ef1979) (w 0x32f633287531462 0x1e2c44a8a710f9d 0x32f63038cbd0902 0x33fe3be83ef0fb9))) (q (q (w 0x3172680cb5d1149 0x224a681c3d907aa 0x120c4274b139626 0x120c3e74d058f4e) (w 0x137467f4d078f3a 0x2482684ca311226 0x24043d34d0b8bd6 0x326664c82fe9203)) (q (w 0x1b3c3858ceb0db1 0x237c3bf88a88db3 0x232686c8610fc2 0x5e460f40218042) (w 0x176629785d8811b 0x28fa27cc4f91849 0x13c46524a3f89ea 0xde627b8378983f)))) (q (q (q (w 0x2faa27bc29f1729 0x190c59f4b958326 0x297e2778a5e967f 0x2aba4f3c64513cd) (w 0x13ac61a4aaf8c8e 0x30963248c3c97d7 0xdba4d7cb83135d 0x5ec1bb4315862a)) (q (w 0xdde2928aee86df 0x318a27dc4fb129d 0x13c4574494f90ce 0x13ce2798c2289e3) (w 0x88201ec1630079 0x66424b422182fa 0x2b7e3228ade892f 0x1bda514c4eb1451))) (q (q (w 0x13ac64f46f789d6 0x2a5e4db8a9695d3 0x1b9a577c1911805 0x26dc54a46e789ea) (w 0x13f627e867c952b 0x297a2d4cb830b51 0x13bc612467d8c92 0x25d6322897494bf)) (q (w 0xc5227ac4f5158d 0x190c531431586ba 0xec65c183b086bb 0x28a2275c4eb15bd) (w 0x58c5744a2982c6 0xc7e277831e94c7 0x233a277c3130b6d 0x30ea2dbc8dd1256))))))) (q (q (q (q (q (q (w 0x8145fa492b87de 0x322c19181a4958f 0x1e2c3c387930f12 0x1be451889130736) (w 0xa8464041a59266 0xb123c3ca090326 0x22c2383c7070cc6 0x1f1431b47898b32)) (q (w 0x23dc4c084df0c16 0x1dcc5328be30526 0x2b7e2f582df145e 0x17dc2fa829507d9) (w 0x182c30885b90b7a 0x1ec40b887d287db 0x214a574c0d50232 0xa040ab823d0232))) (q (q (w 0x26d449980cd0cc2 0x26d457481569807 0x2ba6499866102ba 0x13e2611c0d5149d) (w 0x1dfc44d4c2592b6 0x2b4e569884e986b 0x2f34430840b15c1 0x121c4864ae19152)) (q (w 0x2fc45de8ba10d5a 0x1b6657186d89877 0x2f5a570cae10fc1 0x5943be4ae38476) (w 0x5860b089108efb 0x2f5e14382a11875 0x30ee17882f31741 0x30f617482e71741)))) (q (q (q (w 0x2e82631c15f149d 0x1df2640ccd905e2 0x22823beca5102be 0x118c03d8a518646) (w 0x24cc3308bf69917 0x32961f184f8993f 0x2bce57988ed014d 0x1c005800d0db1)) (q (w 0x6a43a046d98d5a 0xbec0c98b6b1a1f 0x249c45b4d118542 0x33943a9892a924f) (w 0xa1c0ae86651226 0x1c346734ce5960a 0x57467281730cca 0x33961518b05050e))) (q (q (w 0x3394673ca2f1169 0x33961518b05050e 0x1d4c65c81731255 0x23743328a311226) (w 0xa8c5828ce5116e 0x2f04672c15d05f6 0x344e5b58d110a2a 0x1d4c265892b1149)) (q (w 0x5743328a311226 0x342c457492b960a 0x214a685c8b51166 0x1f4a68ac84f0902) (w 0x22d444d885313de 0x24aa4f7ccbd1116 0x26ec518492b8c4e 0x16441084d17960a))))) (q (q (q (q (w 0x33942c8c1b3029a 0x33966888b6b1a26 0x344e0538a2f1735 0x214268cc5eb0f79) (w 0x1bcc03d8d1b8c4e 0x121c2f589030ea6 0x217c42e8859181e 0x1bce43087a7109e)) (q (w 0x240e3ce8b970f79 0x347628a8bc10025 0x164668e85910025 0x24842f58b891169) (w 0x2e2467d88b29713 0x19943b08cf7160a 0x24840e3860c9713 0x2f8c2f5859909be))) (q (q (w 0x22cc3e988b111da 0x22ac43487fb116a 0x33dc5c48175197a 0x199439c87530ec2) (w 0x35466844df82ba 0x2c146058bf10fe6 0x5c462482f105e6 0x137e16b815d09be)) (q (w 0x30ec45b8cb90ec5 0x137c46e88d90b32 0x189c4f744df85ae 0x1ec24f7c15d0fe7) (w 0x21a43fd88b515be 0x19943a98ce914ce 0x137401f850695bf 0x202443887bb0fba)))) (q (q (q (w 0x2243798adf1166 0xfe0ae8b0513de 0x57401f81750fe5 0xbcc4958c0a807f) (w 0xfc0b8817305e2 0x237c3138ae0807f 0x18a401f8c3b1132 0x315c3a0403f89be)) (q (w 0x2dac01f84df8366 0xfe67282f71a22 0x4a379c6271149 0xa8c17d47f38dfa) (w 0xf644898ce69257 0x27be053854f0b8a 0x27bc44c8b2b0f7d 0x2684102821500d6))) (q (q (w 0xa1c14d89af1706 0x280c0ae801305f6 0x27be01f892b160a 0x170c2a683cd067d) (w 0x26841028b8f0cce 0xa6c10882171706 0x27bc00982fb0366 0x2ec24f7c03f1406)) (q (w 0xfc0098b831a1e 0x2b7e4f782e705ee 0x1c0e45b8cb90e05 0x299c3b0805d0c6d) (w 0x1d444294b2b8cca 0x2cac44587b10fa6 0x1d462cb821503ae 0x2cac4458ae910a5)))))) (q (q (q (q (q (w 0x165c0ae875100d6 0x5744d785970e06 0x2784582801305ae 0xfc4f782f715be) (w 0xbcc68789a08e07 0x137c5c1870305e2 0xfc4f782f70026 0x4ee09d80368e07)) (q (w 0x2dec31389bb0ec5 0x27844d785970412 0x4c26f870302e2 0x27bc16b82f715be) (w 0xa84662403f807e 0xbfc18082e9050e 0xc0226fcb05144a 0xfc26f87038546))) (q (q (w 0x3284653878e89bf 0x236465c8a0c8ea3 0x2d0c3b08d13116e 0x32b468b47638cca) (w 0x237a4f7cb051a16 0x1d8c31389ef15c2 0x25a458282d719c6 0xbd414382a30402)) (q (w 0x1d8e51282ff0602 0xc0417982a317ad 0x137c3b18a2505fe 0x2d0a26fc03f16d6) (w 0x28945ff47639a26 0x4a4b4cafb0026 0x25a40cc82ff1662 0x1f2201fc03f09be)))) (q (q (q (w 0x15440b986110eb2 0x217442988591202 0x1f6226fc86102ba 0x244c533891702e6) (w 0x5742a88af30eb3 0x28c2480cb05014e 0x17dc2fa81f31856 0x21c44678c8d1166)) (q (w 0x29c48689011012 0x1e6a480cb0502ba 0x28c42748cb902e6 0x240445b88dd122f) (w 0x57458286650e1a 0x218461187e09203 0x24024f7c8990f7e 0x2de414382a30542))) (q (q (w 0x299c3e4490185f6 0x308c3d84a0d90a6 0x2b7e499866114ce 0x244c65d80d5126d) (w 0x24de56f87d30f3a 0x24dc4458a670f9d 0x1e1249bc15d141a 0x1dea506c85309d2)) (q (w 0x6941ec878b199e 0x1c34489875709d2 0x22c49741a58cca 0x1ec445883ed15d2) (w 0x28340d2888b0f1e 0x23942fa893702e6 0x5742a8892111c6 0x1dcc39287390e1a))))) (q (q (q (q (w 0x2c14332875318de 0x1d5c31188a4834b 0x24de0ae83ed9166 0x1d660ae8759115d) (w 0x1d640d28917116d 0x5742e48b05126e 0x2aba0d2c6650e1a 0x18840d249178116)) (q (w 0x245a0d2c03f0c4a 0x22c44978c030b32 0x34242a8878f0fa6 0x199439c815d0eb2) (w 0x1f3c538878a926f 0x166448b892e941b 0x12043c788b115d2 0x5c40ba815d141a))) (q (q (w 0x245e2a886650e72 0x283448b8481115d 0x5d40ae89371a2a 0x1204684491782e2) (w 0x57448b88951166 0x2d7248bc17102ea 0x22dc46e88d91972 0x5c43328761122e)) (q (w 0x240416b82f7034a 0x69601f86250c42 0x2f042f1857b0509 0x85c03586fd0542) (w 0x4c0ae81a50366 0x7cc0c541a5807e 0x22ec5188c290db2 0x15742ad880110da)))) (q (q (q (w 0x18446758af30bee 0xa1c14d82a1073e 0x19943a98c6f0602 0x188c454457b960a) (w 0x15ec45b87570bef 0xfb458281a5007e 0x2bca2bdcb05007e 0x240618088b7050e)) (q (w 0x33ac45d8ac10db1 0xc04143829b0542 0x2bec64046d9960a 0x1efc49d879b05fe) (w 0x1c344808cad0db2 0x15ec0d28b050cca 0x33645128c8c8db3 0x5b4663879715f6))) (q (q (w 0x15ec36c87bb1166 0x188c5e6457b834a 0x2c644cf46d98e9e 0x15ea480c1b305fe) (w 0x18840d289010e06 0x69601f86250026 0xbec4f08aeb16f5 0x213c60784608af7)) (q (w 0x179c2018bf70e07 0x1dcc4b7890d0bd2 0x2b4a480c9330cc2 0x19844f7890117ee) (w 0x1ac28c815d1266 0x2ddc10a82751446 0xa844d089af040a 0x2e0c2bd82870536)))))))) (q (q (q (q (q (q (q (w 0x24360e888229203 0x222a48bc9e916f6 0xf64381891315d2 0x153c2f385c50806) (w 0x5741cf80a70bd2 0x249c3b9896f160a 0xbec582828704ea 0x240456082f302ba)) (q (w 0x8540358b770a32 0x188c48b8aa9040a 0x69431086250026 0x2e14142439f807e) (w 0x1c0e0d982171526 0x1d56430875510a5 0x24063ad83f702b1 0x184445b809b1151))) (q (q (w 0x51c26287551202 0x2c1406180cd015e 0x8fc6608589050a 0x23c3818183010e) (w 0x80410182ff02ba 0x1ac2a783d9050e 0x17042e186fd03e2 0x2ddc1088b19042e)) (q (w 0x189400981b31706 0x694310839f0c46 0xbcc48b40c3807e 0x189400982fb0af6) (w 0xa8c3f9823f8c42 0xfe01f81a50186 0x30e29b801f0bd9 0x309a0d2c15f0fa5)))) (q (q (q (w 0x22cc45b85eb11da 0x9e44c1439f916a 0x1d564d580850422 0x2fcc6468bbd1251) (w 0xb5c17387410352 0x193c332876105f6 0x154460b47f38026 0x23b66468bbd0c1a)) (q (w 0x9d423980b705a9 0x11e401f821104f2 0x23b40f082e90ec6 0x1fcc143829b0542) (w 0x2de00986650ea6 0x194a480c31b15cd 0x55c0ac809d01a2 0x12c0ee806b0d22))) (q (q (w 0x290c2c0821502ba 0x16640f981e105fe 0x23645d08c3d0a1e 0x21d446e88d30f7e) (w 0xa8405b88df1022 0xfdc39887f30536 0x4c15d863f14ca 0x1d1a05bc6290c4a)) (q (w 0x2f0c45d85510a1e 0x2fcc4c28c8d177a 0x4c32781a91742 0xa0c0cf8233043e) (w 0xa8c5db823d01ce 0x2de314803f016e 0x14e2119c8ef0eb1 0x67c13d80b9161e))))) (q (q (q (q (w 0x8f612a8b29048a 0x2fcc52782f30fb5 0x17d42f6424590b6 0x18dc1cd83bd068e) (w 0x642cc8b5d125e 0x293c17887da84ab 0x148412a885b048a 0x6a429b8539136a)) (q (w 0xa0413f80cd033e 0xfdc22a8551047a 0x1c9433287610c7e 0x311211ec2d70ee6) (w 0xee413f8437033e 0x167c287821f044a 0x21745f186370b3a 0x21c45e588d50b6e))) (q (q (w 0x33dc11e88db1012 0x1dcc3b089d30e4a 0x89616b866514ca 0x14dc2aa85531231) (w 0xe840ec8cc9033e 0x18ec2c085f30be2 0x1d8448d87330c6e 0x199460c85990a1e)) (q (w 0x2374469886111b2 0x237c40888751192 0xbec0ae82d7044a 0xfc05b80130602) (w 0x1ef4249839e844b 0x1d4c30687630bd6 0xa1c15185510cca 0x1d8c47788f1044a)))) (q (q (q (w 0x8f611282a3050e 0xe8421f85f31231 0x91616f874f0c6e 0x62c37685f31639) (w 0x2a841d08c290fea 0x13a45f583ef0916 0xbfc3cd815d116e 0x9143f082f319b2)) (q (w 0x21d440885550aa6 0x7cc28785991192 0x1ccc33287610e1a 0x91653289d31832) (w 0x75c1228c4f0a6d 0x143c48d87330b02 0x20bc5d08c190b32 0x234c3df886111b2))) (q (q (w 0xa8411e88df11ba 0x1154112829b0546 0x285a112c0b7007e 0x2d7211ec63b0c46) (w 0x319a122c2d71376 0x86c401425587de 0x1e3c44d81bd0116 0x5cc12a8c0b0f62)) (q (w 0x24bc122817105e6 0x18dc5ae815d0aa2 0x26ea0dec59905ae 0x2d7431181bd05e2) (w 0x2abc18082fb05ae 0x283c16241bd8b32 0x86e6318119019a 0x86a122c49314cd)))))) (q (q (q (q (q (w 0x86e31f866307ee 0x2edc10f803d1161 0x86e45e821b0f72 0x1e54458849309d1) (w 0x1f6c0b881730f72 0xbec0ae82d70436 0x23940de885b0602 0x1ce43b0872511c6)) (q (w 0x19943b983f70e1a 0x2dc01f85510c7e 0x132c45741bd844a 0xb5c5ae86231142) (w 0x2334332876105f6 0x22820dec225037a 0x86e3a784d30c46 0x299c23c85e511e1))) (q (q (w 0x1f740ae803f1166 0xfb647883ec84f7 0xc040ae827b02e2 0x137a0dec225037a) (w 0xa8c14388531966 0xb5c179823c84f7 0x1664112827b05fe 0x6f4150829b134a)) (q (w 0x124c429423d816e 0x8f43b388f70c22 0xa8c14380b70f4e 0x1f4a11ec551037a) (w 0xfbc3bd427b93f6 0x22c49e44df8926 0x5cc26f889b0f1e 0x1d3c13d408b82ba)))) (q (q (q (w 0x24bc2cc808b1376 0x13fc1798c0a8117 0xbfc16b8b5d1376 0x1d842dc86230116) (w 0x33ac497865f07ee 0x8f460c863f0cca 0xa6c14382250b32 0x15440de82a10546)) (q (w 0x33ac24988b08117 0xa8c143808b0f72 0xbcc60a408b837a 0x86c3ec823305fe) (w 0x23342cc86650ec2 0x2dc04588bb10b2 0xa84151829b044a 0x5ac122408b837a))) (q (q (w 0x4742be85be82d7 0xb7c31188a509a6 0x2624332876111aa 0x5741f6421b94ca) (w 0x86c3ee82f305fe 0xa84045885d191a 0x2dc0de829b0546 0x1b643f0408b844a)) (q (w 0x86e5f585f6837b 0x5740b988b70f36 0xc04332870d11ba 0x57410d88b6847b) (w 0xa845d08cd90f36 0x2e8417982ff0536 0x6f411e829b0542 0x2184332870d0ec2))))) (q (q (q (q (w 0x22c46e88d90b32 0x2f8a045c0b7044a 0x217c26e82fb05ae 0x6f605b87c910a6) (w 0xb7c53684eb0f19 0x1f4a10dccff07de 0x240a112c8b5186a 0x141c10d849302ea)) (q (w 0x189c4dd82250a12 0x18fc331815d0116 0x262433287610e1a 0x1bca10dc1bd14ca) (w 0xb7c3ee8be309a6 0x86c46d82258fba 0x188404581bd0602 0x247c64e41bd8116))) (q (q (w 0x2dc143885f0bd6 0x258c450421b837a 0xc6c4cd88d10fb2 0x9e423984750806) (w 0x7941088627033e 0x11e43a988ed0026 0x306468986651236 0xa1c045803f0436)) (q (w 0x6f60de82a10536 0x6f446d822510b9 0x22c31080b70116 0x86e0c98c58837b) (w 0x2ef45f884931241 0x8f617982fa844b 0x8f411282f105f5 0x71a112c0130436)))) (q (q (q (w 0xa4c24a848d15ee 0x1ec468585eb052a 0x8941cf88b51156 0x15443b088e311ca) (w 0x8cc332865f1236 0x34620e3c1711832 0x344c1cf860d0926 0x71c2a88753050e)) (q (w 0x71e0b882330cca 0x89605b81bd0602 0x344c2498ac117e1 0x2dc0de81c7073e) (w 0xa84151829b050e 0x1d5c45241c7844a 0x5c445988f10c4e 0x896180808b02ba))) (q (q (w 0x854452806b1279 0x1d6c0f2862707ee 0x574478860f1056 0xa6c64682a3050e) (w 0xa846468ac10542 0x2f2c42e82250536 0x2dc0de808b038e 0x34320dec08b0c42)) (q (w 0x18fc331808b0c4e 0x29944c486650ec2 0x2e6205bc1bd016e 0x5cc45b879b17d6) (w 0x2b045d041c782ba 0x71c180829b0542 0x22c332870d016e 0x22c31081bd11ba))))))) (q (q (q (q (q (q (w 0xd7c0e8833a8117 0x1bf205bc80f0d46 0x4c5e081bd8542 0x71e04586290a2a) (w 0x71c2c882a1035d 0x46416241af8116 0x336c14241c785be 0xa845e08b190bc6)) (q (w 0x6bc00981b30dfa 0x15d2045c08b007e 0x2dec31585ad0a2e 0x6be5d78cc10b8a) (w 0x2e5a112cafd12d1 0xa84599423389a6 0x209c3af42458326 0x46c3f0805d0ee2))) (q (q (w 0x301c413877080bb 0x9ee45488a70bd6 0x26ec13d805d1351 0x24ac166828080bb) (w 0x2cd2073c0e70546 0x17144888a0900d6 0xf6433089fb019a 0x1d7c49987570e7e)) (q (w 0x6bc04089b0850b 0x5ac3d541af8c52 0x13d444388790f9a 0x22c20b5c9330e0a) (w 0x5dc0d7816b050a 0x26ec13d805d01ce 0xfc009862b0c52 0x2eb202ec15d0116)))) (q (q (q (w 0x39e17b8bb1059a 0x1d54043812f05a9 0x85457181b104ea 0x17456381730422) (w 0x280c17d8b79135e 0x22c0098b8301ce 0x171202ec08b044a 0x8540bb8787011e)) (q (w 0x2ddc10282a304f2 0x9144d789170af6 0x1c2c11986d281cf 0x1d9436e87f90fda) (w 0x2f7c5db817700f2 0x854565829b0362 0x16ac2c589a10422 0x26bc5c180e70c4e))) (q (q (w 0xfc009805d048a 0x106450540e78116 0x17144a5831907fe 0x2ddc10a82790f0e) (w 0x2aa411e82050b5a 0x4be5c1862d122e 0x26820b5c2a10435 0x5cc09785ab19ba)) (q (w 0x5ac4d78b8301ce 0x22c009803f00ba 0x39c511896881cf 0x4c02e816b135e) (w 0x33542f3405d8116 0x17144a583190836 0x2ddc13c82751412 0x245c1508aa90b5a))))) (q (q (q (q (w 0x1884312823f0a32 0x4c5c1803f00ba 0x199c043405d8116 0x2a7a073cb8f0d46) (w 0x1c0c0c18087084e 0x170c17f808f01ce 0xa6c4d08ac70402 0x85c58c81bd0dfa)) (q (w 0x2e0c02e81b30422 0x4e01f808b0026 0x13a201fcd1510c1 0x6a458c405d82d2) (w 0x20144378af68117 0x213426d887681cf 0x42c4ea8108825f 0x5f40bf85d682d7))) (q (q (w 0x6be02d8ab082fb 0x2d620dec0790429 0xdac53b421b8816 0x8ce2c483d0844b) (w 0x325a11fc50f174d 0x25e40054245881e 0x9e629585c484eb 0x1a8a065c2a90195)) (q (w 0xcdc1968a19030e 0x1f340e3884c84f7 0x240578330850b 0xa564848bec8527) (w 0xb1a073c59901cd 0x9e4116429b98da 0xa8668088a284f3 0x11d2151cb770b85)))) (q (q (q (w 0x2372015c02b004e 0x2d400986410c86 0xcc632188828553 0x136c4da80710f19) (w 0x34c3da433b816a 0xcec097439f907e 0x2d45b4412f816a 0xfb64e887010677)) (q (w 0x2564246c0b51265 0x32bc60887b0892b 0x13a66098c0a89bf 0x145e27a80b51471) (w 0x160c27a82bf16b9 0x199439987050ec2 0x16643218c191266 0x28c22bdc373016a))) (q (q (w 0x25222c8c0b50c8a 0x239c1d845ad80e2 0x178e14889dc8763 0x2d41f0895d1569) (w 0xeae1d58a2c8bcb 0x287a2f9c0b11025 0x2d433245f78a5e 0x1b6605a8aa08ccb)) (q (w 0x2292379c7891165 0x290a381c87707be 0x25b40aa474786e6 0x46c5454755816a) (w 0x2d43df87e11092 0x2d41f089868eb3 0x1d9e2448b148ecb 0x152a3c3c64510f1)))))) (q (q (q (q (q (w 0x6d42a6454b8356 0x5a43b2433d867a 0x1a6634c821c8a9b 0x28ca2b6c6450ad9) (w 0x20a41404765816a 0x1fce05a89f08f13 0x5620aac0b502a9 0x2d422f4159816a)) (q (w 0x142e05a850a88bf 0x55a283c0b50a0d 0x2d40ad4157816a 0x12f605a84bc82b7) (w 0x12e225dc0b50975 0x2d428444b9816a 0x141605a85048a13 0x1192231c0b508c5))) (q (q (w 0x2d42304465816a 0x12fe05a84be88c3 0xf121e1c0b50785 0x2d41e043c5816a) (w 0xf1e05a83c68783 0x28c2401c0b51369 0x2d45174813816a 0x20a605a8a4e904f)) (q (w 0x18fa415c0b51269 0x2d43b9463f816a 0x20be05a8a648ee7 0x2d023bac0b50ee9) (w 0x2d418148bb816a 0x238e05a8a728607 0x1dfa39fc0b50e7d 0x2d40e1477f816a)))) (q (q (q (w 0x239605a8b528387 0x244a476c0b51535 0x2d439e4903816a 0x242605a892e8e7b) (w 0xee2489c0b51239 0x2d449043b9816a 0x246605a8a8a922f 0x2fda3b8c0b50ee1)) (q (w 0x2d45f1491d816a 0x248605a8aa6923f 0x310a493c0b51839 0x2d42be4929816a) (w 0xd7605a835c8afb 0x31e222cc0b508b1 0x2d42df492b816a 0xe8e05a83a28b7f))) (q (q (w 0x32fa497c0b514b9 0x2d45f24933816a 0x12ce05a84b2926b 0x19aa2c3c0b50b0d) (w 0x2d43b1466b816a 0x24de05a8cea8ec7 0x327a49dc0b519f9 0x2d4645494b816a)) (q (w 0x258e05a8cf892bb 0x25324b4c0b518c5 0x2d44fe494d816a 0x29e05a80a692f3) (w 0x4a4c1c0b514cd 0x2d44aa4013816a 0x261e05a8cd692ab 0x17226dc0b509b5))))) (q (q (q (q (w 0x15945f3405d816a 0x31dc24640b5987e 0x26d62b8868a933f 0x26d22ffc2ad0bfd) (w 0x64c2b882b30e2a 0x275637c84628e2b 0x11923c4c7890bcd 0xc8c232497192e2)) (q (w 0x1f6416f885893bb 0x27c61098b6a93df 0x27ee10a80290375 0x6ec58c8087042d) (w 0x19d44c484ba93fb 0xacc15689a09407 0x8441b082149413 0xdcc279889286c3))) (q (q (w 0x5544e88c0c89e7 0xa945838ab69417 0x283e0388158941b 0xf1250fc38112cd) (w 0x241c28449019202 0x122c24886d0920f 0x2cea511c7e30917 0x18ac42f4a2d8c52)) (q (w 0x8d45ef4a2f914e 0xf6c2648508846b 0x5dc0de81809463 0xbc45658bb717be) (w 0x1b4a0dec1b10602 0x15ca075c0eb01d2 0x82c0a345739016 0x202e08c81568417)))) (q (q (q (w 0x28ce001800901dd 0x29621b80a50d8d 0x254221bc42514a5 0x25642824a398b56) (w 0x293e3248481091a 0x297615882ab1309 0x1f7c5608a658602 0x1ef2533c15d02c6)) (q (w 0x18fa533ca6702ce 0x29ce0ad8a6d87ee 0x20ba533ca671169 0x40c04b4a779302) (w 0xe204bc0650282 0x7ec32d403986ca 0xd9610689c28207 0x2f6c2f589731435))) (q (q (w 0x286e01889c292e7 0x12fa545c21116d5 0x1c0425f4a9b8816 0x2a7e48d8b1a8e03) (w 0x2d9c0058007173d 0x15662ac8b6a9543 0xabe15b82af17e9 0x217215bc9fb0421)) (q (w 0x20c5b549fb8452 0x7f40fc82c6954f 0xd061a084289553 0x26461e189911569) (w 0x2abe09387011279 0x1192558c21516d5 0x282c4284ad38816 0xd542a2496392c6))))))))) (q (q (q (q (q (q (q (q (w 0xc8429a4a0b951a 0x2b7e37c8464951b 0xf0a570ca770c6d 0x1ae441744f389e6) (w 0x12fc1bc8c748d73 0xc744c484d1099e 0x1f0c4178a35064a 0x2c64043431d86e6)) (q (w 0xee2192c9b10352 0x1612268c5270a42 0xc72571c17b02fe 0x102c3e184d1060a) (w 0xdcc417873115c6 0x56c1df8464863b 0x46c48c415b897e 0x24f40b287ac877f))) (q (q (w 0x224c314884f18a2 0x1c41f183c306e6 0x1f4019809482cb 0x2564038bb08067) (w 0x1dd2268c15d1449 0x132c2834a219442 0x15361b9854c95c7 0x1c9a573c5690b89)) (q (w 0xab464a472784b6 0xb9c17486ac95d3 0x2bce399877495d7 0x2b862cc864315c1) (w 0x2bde29b891b0ee9 0x142257dc0b90485 0xf7c2854b0787de 0x2c5631485e0961f)))) (q (q (q (w 0x1e2a58dcc511809 0x265c5388c371946 0x2c6c3e78c051116 0x1a9441b85e104e2) (w 0x19943b088930ee6 0x224c61b82fa94e3 0x1d84538888b050e 0x18a432185e10cca)) (q (w 0x132c4454a718bc2 0x225c449889914b6 0x19943b0862b1112 0x17843128643162a) (w 0xab45ec86ac94b7 0x207452d8bd105f6 0x296e538819f0bc2 0x296c538819f13d9))) (q (q (w 0x55a4f6c5e1103a 0x152252dc9970226 0x6ac10b85c5079a 0x8522a4c6ad0ad2) (w 0x152452281e1079a 0x152644c85650a8a 0x186c5478357055a 0x2c021abc8990aca)) (q (w 0x185412f8b5f0a92 0x65c2d445499132 0xd5c2a48c710e22 0x225444c85650bc2) (w 0x296c16a435793da 0x854035826d043e 0xfdc3558211033e 0xbec143860d0eb6))))) (q (q (q (q (w 0x1784320883715d6 0x15141e68a0a8a93 0x242c2a4854f0b8a 0x15264f68895042a) (w 0x1eb43ad83f7077d 0xbec14382ab0c1a 0x1fca1dfc641106e 0xa1c4458b050996)) (q (w 0x181c4cb88e105f6 0x22241df87cf0c82 0x27a42a7862b059e 0x27b444a8ced0d5a) (w 0x248a1dfc5e103c2 0xefc2a445698cca 0xd5e1ab8ba5162a 0x7844f4854f0ad1))) (q (q (w 0x2ea21dfc64103d2 0x152615b83610322 0x1f3c44584dd123d 0xa1c17d82d705d6) (w 0x22542f08549077e 0xefe1ab889713da 0xbea30ac6e90919 0x78459d8a0915d6)) (q (w 0x15262a4888f03d2 0x22542f083bf1132 0x17821dfc35713da 0x22644f688950a92) (w 0x225c1ab83bf0bd6 0xd5e40e85e1176a 0x4521dfc3731441 0x4560ab815901b6)))) (q (q (q (w 0xd5a2a4c9eb1299 0xbea1abc5e10c4a 0xdcc25f45e18556 0x20d4421840b0c37) (w 0x29dc31d46ad9072 0x10d402286c68e23 0x24ac39e8a9d0142 0x19840ab80150e0a)) (q (w 0xd3408c873f091a 0xdea3adc6d91026 0x8645b547ad872a 0x11ec23f86d0903b) (w 0x223e0388990906f 0x1b623f7c6150fdd 0x1232491c64509ba 0x2756191899193aa))) (q (q (w 0x1fd24f6c5eb0ee1 0xb1a505c3e707d6 0x1ad44c489810afa 0x217416f893d0cea) (w 0x2886310862511aa 0x223a52dcb030975 0x23544418c5d06e6 0xb9c5bc4a718f2e)) (q (w 0x2a7626987da94ef 0x118a2c2caf30b09 0x1f6a575c4a318e6 0x299c2b14af38236) (w 0x49c42e4b03908e 0x1143264b15914a 0x2ca611488e29637 0x25ae231896b17d9)))))) (q (q (q (q (q (w 0x49c39b822509e1 0x37c0a98896844b 0x77a595c8c7019a 0x25c42b146938d26) (w 0x188c3c4497181be 0x9dc16682fa9663 0x2cce1ef835c84ef 0x1eda1fac3f508c1)) (q (w 0x22ba5a0c8af02ce 0x2bcc39f49a39346 0x2b4a579c64315c2 0x26642304ad38646) (w 0x111c217499993aa 0x22ca186c30d0c3a 0xd0a217cc5d1726 0x19243f9446b88d6))) (q (q (w 0x2d0e536893c8fe7 0x2d4e20584cb07d9 0xf125acc4cb08b1 0x1e243bb43e387c6) (w 0xa7e14f82370bfa 0x31c422689b90951 0x282417d444d987e 0x8545d8877783c2)) (q (w 0xe3c2ed8a948f13 0xa941418281171a 0x31544d049b98026 0x1f742698a20952b) (w 0x288631188a518d6 0x27fc5b3c06b1005 0x188c28c829f152a 0x1bf406689b70c42)))) (q (q (q (w 0xa9417d830102ba 0x98c67a4b698026 0xbec5b48cc91716 0x26e400982a50dfa) (w 0xf5c1d283d49373 0x2da631088b0874b 0x26e62b689b916d5 0x2ba456883630edd)) (q (w 0x4a1b1c2371896 0x17344ba476f931a 0x26244c082c50676 0x24f409386750d6a) (w 0x3342784ae98996 0x209456583d90502 0x2ba403582151542 0x221443b84cb024e))) (q (q (w 0x21e45c186210c4e 0xb5c576815d054a 0x20963c38013169a 0x170c03583d914c5) (w 0x8f410489ff0f9a 0x21dc316829f1342 0x14645a688791706 0xa9437e884d104a)) (q (w 0x26e45b587870026 0x1cfc49c8920853f 0x153c11e89e89273 0x1c9449c8537128e) (w 0x33243b9850f033e 0x57414f8623110a 0x21fc5a682d715da 0x1e1c00982a50dfa))))) (q (q (q (q (w 0x2dac42688251102 0x15c42d4429f9372 0x4c152829f0322 0x1dba14fc9b90f0e) (w 0x2e440bb4787854a 0x2adc07e846b175e 0xbc40d882810ade 0x315c565872704c6)) (q (w 0x1e1c37e830105f6 0x17ec2c4446b8ede 0x2bc08648258c5a 0x113c2618451134e) (w 0x20943118bc90c06 0xf2c54c84a5156e 0x170c660813b07e2 0x27fc1048081010a))) (q (q (w 0x11ac4d0823d0402 0x1bf417d8b830ede 0x1d02227c7870602 0x6440d48a950c42) (w 0xbec5c1844f0326 0x26e45b5829f0f0e 0x113e53b8bc6853f 0x9dc13f81a90362)) (q (w 0xa944db864f0596 0xa0a154c29f0552 0xa9413bcad104ee 0xaa61548b6a8597) (w 0x113a235c625053d 0x2b3c0d6846b1766 0xa7c15289b70596 0x190461e41ad8552)))) (q (q (q (w 0xaa41678bdc8553 0x4c14f8b6b05f6 0x2daa009c787035a 0xce44f141ad83ce) (w 0x1204283429f810a 0xb2e0428b6a8553 0xbe219cc52d158d 0x11ae0ba844f8562)) (q (w 0x2c1a301c6451299 0x191457147418c96 0x20963258b0e8f0f 0x32a1d8cb830761) (w 0x2cc14940cb8942 0x17960b485e48527 0x2d2a49cc64112e5 0x59c259494782f6))) (q (q (w 0xcc61988cca8967 0x260a49dc6431275 0x19044aa494d8c8a 0x29618480a492ab) (w 0x152204bc16f012d 0x115457545498c92 0x91618482448c93 0x281211bc2371661)) (q (w 0x19043b149738a5e 0x6f60de82fa8ec7 0x2a642e0853f0b29 0x8442d5821500ae) (w 0x191c49b498383ca 0x2d60cb80b4926f 0x261a320c64113d9 0x17f411b464b8c96))))))) (q (q (q (q (q (q (w 0x17f63038762846f 0x1d8e15882ab000d 0x1fca4c3c5650b51 0x37c4ee49b98902) (w 0x278e03589c293bb 0xcdc001892d1431 0x6de0db86a30cce 0x6e22eec5dd08dd)) (q (w 0x294444441b985ba 0xbfa279c4f3078a 0x5944a5492d93fe 0x1e2c44a884f132e) (w 0x21f467841659112 0x33345e2827e9113 0x1dbc15286070d6e 0x2b3c5a682e704ff))) (q (q (w 0x2e1c10b49ed8ede 0x6cc5f0838f026a 0x2daa1c7c76f054a 0x1dbc15282831526) (w 0x2b4414180b10b1a 0x13ca058c76f054a 0x28f41ef870d0dc6 0x2814579889a940b)) (q (w 0x3342c68a2101d2 0x176c31189bb0502 0x57454a8a97047a 0xc044f682d704c6) (w 0x181c35b806b169a 0x6c40d480130ada 0xa940588aa50bd2 0x3a63b78b6b071e)))) (q (q (q (w 0x2d322edc59911c9 0x1dbc1b1827f13fe 0x2dac1c780b10352 0x2cb454b40e981d2) (w 0xe3c1528aa501d2 0x3a65b580b10ede 0x18843148b2d19e9 0xe3c0588aa501d2)) (q (w 0x2c65b5876f054a 0x214c44d857b16d1 0x341a074c9bb1166 0x32921c7c9031246) (w 0x15cc27b457b8c2a 0x33d40c98803019a 0x13de2b6876f054a 0x226c5fd8127111d))) (q (q (w 0x18844588623076e 0x1c42bd888b09ee 0x1e3c42988af1726 0x4c1db856d1166) (w 0x239631184f6911f 0x1eda502c01300e2 0x33d4470880301aa 0x22442b6876f054a)) (q (w 0x6a40b88c649123 0x22441b1827f0602 0xa942ed87d9047a 0x2c400480030ede) (w 0x1a1c54b436396d6 0x2adc140828304b2 0x314411e847901de 0x15ec2ed87cf1206))))) (q (q (q (q (w 0x1dbc1528a0506c6 0x317405880090006 0x1c42b6888f076e 0x239444940ef8026) (w 0x15b407788cd0af6 0x3be313801300e2 0x198444884f902c9 0x1dd4246894b12b6)) (q (w 0x223c62e856d09ee 0x13ca0b2c013076e 0x283450842838c2a 0x283c41280cd08f2) (w 0x1bac37183f70e1a 0xd8e3b78013076e 0xa0450885df1719 0x1dbc1528013076e))) (q (q (w 0x2c8a279c0b10006 0x11e4649861f0a9e 0x197c38688250e82 0x3340ac86790ce6) (w 0x594310828309e6 0x31743b782a501de 0x15b44478b6b076e 0x29c2077c01300e2)) (q (w 0x5944528b150c42 0x4c038888f076e 0x30943ba416581de 0x59447288cf112a) (w 0xedc62e807101de 0x3be2b6888f0026 0x2424481854f1611 0xedc62e87950ede)))) (q (q (q (w 0x1e5c2b6888f0026 0x13cc3c541658c4e 0x319c04d8459019a 0x317407781650f1a) (w 0x223c5b58013076e 0xdcc42840ef8ada 0x1884311897710b6 0x15ec42784f706c6)) (q (w 0x15b444780b10006 0x1e14038885910ba 0x27b2077c0ef0026 0x59613b8b6b0352) (w 0x3be3b782a501de 0x5963b782a502c9 0x2a940d4826304e9 0x2c403c86070d6e))) (q (q (w 0x3bc3b782a5169a 0x83c0f182f48353 0xc040b981a918ae 0x1dbc1528079169a) (w 0x2dac0b280ef0162 0x2c63b782a51672 0x1dbc15286fd16d5 0x2a144c340b18162)) (q (w 0x6f40f5858c81df 0x14e4191888b046a 0x22bc00987270a9e 0x33240d8819f0dfa) (w 0x1dbc15282fb0c42 0x31a0d4c16516d6 0x170c2ca838d07f6 0x15bc2d581e51306)))))) (q (q (q (q (q (w 0x4c1db8be904fe 0x188428d87150c4e 0xa945b580b10dfa 0xfdc4e840c78ede) (w 0x6a41408729019a 0x189c44d80c71596 0x1dbc152830102ba 0x25a2063c16510a6)) (q (w 0x268c29b872907ee 0x8dc07e88b50f62 0x1f4c2a78ab7019a 0x1c9c1318281033e) (w 0xbec5658c5705e2 0x146445788530602 0x5945b586fd018e 0x15da0d4c76f054a))) (q (q (w 0x5dc08c89930196 0x23c01084ef0f1e 0x8243e985c307b2 0x6a413f823d13fe) (w 0x214c45780c71676 0x1bf417d8013076e 0x5945b5830102ba 0x31e3b782a50162)) (q (w 0x4640d4c4dd0bc9 0x6f63c587cf0c8a 0x7ae191865d09f1 0x1e4c3ec86450351) (w 0x6f442741a99366 0x5dc06581a903d6 0xf64047802109de 0x8442e1854f033e)))) (q (q (q (w 0x8041048c5f00d6 0xedc0c8823d13fe 0x1bf418082fb0026 0x1dbc152816516d6) (w 0x1b72010c0b1018e 0x180c3e740cb8c06 0x19cc38680cb17be 0x31c180815d02b2)) (q (w 0xa040668b8700d6 0x18ea065c76f054a 0x26ec32289990dea 0xc5c4e586210c4e) (w 0x165c06584550952 0x5dc03c808f0b86 0x2adc066847901fa 0x1c9c13182810ade))) (q (q (w 0x1bf400982f51596 0x2dac18082fb05ae 0x31c3b782a502ca 0x9fa065c0210162) (w 0x32c59e82f1064a 0xbec00983b7170e 0x843b782a516d6 0x2d6c1fd80928027)) (q (w 0x258a028ca3300a2 0x26ec283871907ee 0x5dc02881f10c4e 0x33423c80fd0072) (w 0xbc41318281156e 0x6c45fa86451596 0x4c10b82151362 0xbec30386b70042))))) (q (q (q (q (w 0x5945b5830102ba 0x31c3b782a50162 0x22d44d18af68027 0x6943d84021915e) (w 0x201c5a04039995a 0x27ac3c3405182ba 0x1ebc06988388163 0x4cc0278148818f)) (q (w 0x5d401b404f826e 0x2b02065c10d0216 0x49c426413382e2 0x49c30d413790ee) (w 0x5960f282b68293 0x69648e8cf302ad 0x21a0d4c0d30ea9 0x1cfa0d8c0050012))) (q (q (w 0x20ec3d881bd81a6 0x83e17582fa83d7 0x1d6a11ac0d302a9 0x49c2df4237899a) (w 0x9de1aa83fe84eb 0x1e6c38c83f70b59 0x1efc0b3888712f2 0x13e027814284ff)) (q (w 0x321a0a1c32308bd 0xa062de85b907be 0x2d82141c0df1081 0x4c1ab42a5894a) (w 0xd8e03a8158864b 0x201a1c6c3df10b9 0x29bc14143fb82ba 0x13ce230845f127e)))) (q (q (q (w 0x141c28583dd1859 0x11c0fa894689ef 0x137a162c2c50586 0x165c38843fb87f6) (w 0x1d844c4857c8a37 0x49c332882f04ea 0x15de1b983c284eb 0x33ca2bdc59912a5)) (q (w 0x280c0aa458d90fa 0x2fb45568a008b2b 0x19dc35286750d6a 0x16b663f88388b57) (w 0x177e48885630f8d 0x186e52d84790f0d 0x188c3e889bb0fa6 0x19cc38686751312))) (q (q (w 0xf642ac465d82ba 0x2ff432284f10f9a 0x39436e89bb0fa6 0x1f440ae80cd01c6) (w 0x16343e486210fb6 0x163432e86230c4a 0x18943e48623123a 0x191422c455982ba)) (q (w 0x188c3e889bb0fa6 0x1564192815d0f92 0x14d222cc7df0c4a 0x4c3e340c38186) (w 0x3c405d45598522 0x19760028a6081e3 0x15fa2acc5590f39 0x14da1cac395073a)))))))) (q (q (q (q (q (q (q (w 0x11ca29bc1cb0382 0x1dc224dc41b0936 0x824605465f8c8a 0x143c42c467984b6) (w 0x29f4421468790b6 0x1bae24089028dc7 0x1b1a37ac6e9078d 0x10245d38047064e)) (q (w 0xf1c1ca83470822 0x15dc51a850f09ea 0x1dd4399895b06e6 0xd9a1cac48d0e0a) (w 0xe2c40f41d583aa 0x15de2658a4e86cf 0x5b61f0816d1205 0x2232388c127097d))) (q (q (w 0x148444e88c51772 0x240c5d145218a4e 0x18945da4727891a 0x1d6e3598a2a8e53) (w 0x14f23b7c02713ad 0x207c5b5453d8b12 0xc47d8b188f17 0xadc10081f10b52)) (q (w 0x2daa3c9c2fb1676 0x26ac5b547978102 0x151c0e9814c904b 0x14142da8640909f) (w 0x33fa2dac6650e1a 0x222e14385b3159a 0x18dc2dd824d0205 0x1f1412385ee8207)))) (q (q (q (w 0x222c08185990b46 0x72c2ad8c2d1852 0x1f043ea89170c16 0x156426a85eb0f96) (w 0x19943b087530e72 0x156e32387730e92 0x16ee0098c310f8d 0x30b459381030b46)) (q (w 0x1d842ad848f09fe 0x1f5433287390ea6 0x17ac32387cb0f82 0x1f2416e85ba8207) (w 0x1f822adc7c10faa 0x28420945bb904e 0x9243e389d904de 0xd740fd865b0026))) (q (q (w 0x1d2458e851115c2 0x157431f87730d56 0x19943a9860d17aa 0x30a43fa871d0dda) (w 0x120424784ff185a 0x135426c81030b76 0x1f2c3e087d50996 0x1f4c3f085eb0c8e)) (q (w 0x1f1412485ee8207 0x191c3068bd50aba 0xb92124c5a30bd6 0x924126855b0576) (w 0x168436886cd0d82 0x247c32087490b46 0x1f2c3e087d50ee6 0x1d4c2f5893b0c8e))))) (q (q (q (q (w 0x191c244848f0cca 0x92608187d30fc2 0x92433285b50709 0x17ac32387d30206) (w 0x177456d41038fc2 0x2a3c2e2831906aa 0x2e0c56b8b5b157e 0x2efc49242498aca)) (q (w 0xe9418c42e5978a 0x18742f985e686ab 0x8b420d85fb08e6 0xd52116cb5b0a32) (w 0x12e21aac3370e46 0xbcc006438592be 0x2a141b0441b85e2 0x2e9c40245118402))) (q (q (w 0x9da2adc17b02fe 0x189428a8545079a 0x2bf410a82b7011e 0x27a41d6819103c2) (w 0x9de00985c10b8a 0x21c0d88053139d 0xba410882150052 0x1686009819703c2)) (q (w 0x2e0c5d885e11341 0xd8416782fa8b6b 0x16ee2da8ced03a6 0x16862d082770026) (w 0x16d204ac09505fd 0x16d659d82b50c9e 0x1f1c4be85491091 0x19dc3528c1b1076)))) (q (q (q (w 0x1ac65a83570bbe 0xa1c07d8107033e 0x193c108821506c2 0x9dc2a7801303c2) (w 0x2e0c04a817102ba 0x4c2d085bb0b6a 0xb4c4d340fb84ee 0x124c05845a18256)) (q (w 0x4f413f88488163 0x4f43d5427f8e16 0x1ee43bd87a10a9a 0x12c4265827f0162) (w 0x21e40cf86a284ff 0x17ac49783570d42 0x22dc45a80d31272 0x26343c7883b0f62))) (q (q (w 0x1254499454d8a2a 0xd5c23c832c892b 0x1ef42f589b90fe6 0xd92196c4cb0162) (w 0x1bda1b2c6a3066e 0x34c1b28357160a 0xcb43df884911be 0x1534265827f092a)) (q (w 0x79c28a898d0962 0x2b2c31285a105aa 0x74c4e082b916f6 0x5dc17582fb050e) (w 0x3ec13b854f0026 0x1ddc15b40fb82ba 0x3ec59d85651762 0x3ee13b8b830026)))))) (q (q (q (q (q (w 0x289457e81d31341 0x22d20f3cb830602 0x246431286771036 0x20ec3d888b71352) (w 0x15a213fc98d0fa6 0x2c605887bd0bd6 0x1f84069811b0e7d 0x9fc05887bf1092)) (q (w 0x4c504898d0c4a 0x2db40ae854f1706 0x79c14380fb02ea 0xd82058c4b104ee) (w 0x2c40f089c10aca 0x79c07d81750026 0x146c2e140b184ee 0x2cd44c6808f04ff))) (q (q (w 0xbec16b8bb10ae2 0x3ec5b689bb0162 0x2e0c258827703ce 0x2dec0e88b188163) (w 0x3ee1b0820103e2 0x11645a18a6310a5 0x23c0bb862d0b92 0x82403585c307b2)) (q (w 0x574258823d13fe 0x2c417d898d0602 0xb5c13a88b083a3 0x1b6425889bb131a) (w 0x9de25889bb131a 0x263413b86d910a5 0x9fa13bc4b11376 0x57416b827707b2)))) (q (q (q (w 0xbc44dd898d0602 0x33b45c181d11342 0x4c0588c9101f6 0x21e207dc4b105f6) (w 0x30020e8c8b10a2e 0x144415b81f10006 0x324407d8b3b0aca 0x3ee058801305f6)) (q (w 0x20ec3d881270351 0x67c1ec875f10a6 0x57415a80b1050e 0x8142e1851105fe) (w 0x2824009856506c2 0x51a13bc0fb1706 0x13bc1ff80c90756 0x1461c8c7d02ee))) (q (q (w 0x26c41d40c9811e 0x179c10f84fb1062 0x8b42108357180a 0xfc43168aef0b12) (w 0x2c400984b1010e 0x2e0c50482b5050e 0xf640ae851901f6 0x85c064808f00d6)) (q (w 0x80c17f85c304ee 0xd8428881e3040a 0xad45048613055a 0x4c25885650ade) (w 0x21e07d80b11706 0x5640aa806f0d65 0x12c4a2867e8193 0x6742c0857f02f6))))) (q (q (q (q (w 0x1a5c34d86850d1e 0x7242918551043a 0x2424399898103f6 0x16643ba882f06ba) (w 0x5ec0bf858081f7 0x131c1ee86d0843b 0x28c424588131206 0x12fa116c48d12b2)) (q (w 0x1c14090873f0142 0x9c49840a1891a 0x1db42c1402d805a 0x1e6404083d306d6) (w 0x191445a4277905a 0x71c4b0880a84ff 0x8540eb85be838f 0x1f7c08c82df105a))) (q (q (w 0x202a196c85f04fe 0x574196806b14da 0xcb642f87df04fe 0x229a1d5c3df1245) (w 0x4c436944218c4e 0x2ec41964459825a 0x124c3198506892b 0x237c3de88b5135a)) (q (w 0xbec4238a0914ba 0x1c3416382d70026 0x19dc33986b511ee 0x9fc41688c70cea) (w 0x144613f85be89df 0x1e6228bc06b02ad 0x29b41968173156a 0x221413f82bb05fe)))) (q (q (q (w 0x1082288c51105ae 0x2cac39f44218996 0x145a28dc013108e 0x144413f851b14da) (w 0x64410082b68a23 0xcb417f8a2505ea 0x1ef228dc013105a 0x4c4238133037a)) (q (w 0xa1c0d487bc837b 0x4c42382fb0fca 0x5c411a87bc8353 0xbc44c281cd0602) (w 0x145c10b819f0352 0xaec28d81bd09de 0x4c423882d04fe 0x64448641a98a22))) (q (q (w 0x103406c815a837b 0xf5c02d89c282b7 0x1914533890e80b7 0x116411882b6846b) (w 0x2b845f7898505ae 0x97c1598451112e 0x187c1138b170bd2 0x15842988b610c32)) (q (w 0x131423c882d0c0e 0x248c3ef8235114e 0x4c614872f0a9e 0x21cc36c890306a2) (w 0x1ce450989090392 0x299c32288d70cca 0x1c41f141c9918a 0xc6c40780fb110a))))))) (q (q (q (q (w 0x18242a2889715c2 0x72446f8b9b0902 0x145446b89090a9e 0x299c481877512b6) (w 0x8d445386270c8a 0x299c21086d881f7 0x5c453241c98c8a 0x8c62b28c40844f)) (q (w 0xd2400c87e31859 0x8142e0854f0a72 0x67c4628873101a 0x8540eb81a9042e) (w 0x20b4315885f00d6 0x8d653384cb114e 0x267412fc0130375 0x85c11888d1046a))) (q (q (w 0x18ac392806b042a 0x1dcc48181c91676 0x229c07d88db105a 0x191453386d90996) (w 0xc12f8b18846b 0x200a12fc82d03e2 0xc6c50c889708b6 0x1c94533819f0a72)) (q (w 0x9fe23c86450ee6 0xf8e533845b16cd 0xac075858913f9 0x225c23a846f0832) (w 0x11e4463831b07c6 0x1cea047c08f105a 0xf1444285890796 0x153c13f8217011e)))) (q (q (q (w 0x170c2e08145028e 0x81410081e30406 0x75c0d4811304be 0x13143ba895b118e) (w 0x72459d862b10be 0x20b448189230fbe 0x132c45380fb11b6 0x8d43228a670db2)) (q (w 0x4c15b408f91a2 0x20b40e48b3b011e 0x82a047c0fb11b6 0x116464889e908a2) (w 0x15944a88a8f0632 0x2d7c0478ad7150e 0x240c2628479118e 0x145441680fb11b6))) (w 0x229c49187df0392 0x191453386d90996 0x11f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,183),(13,1324114368224616471),(16,73148646198809851159380006),(21,118761685377159),(22,1058448728514551943),(25,7674633752569162375303),(28,10470228001),(30,30226724455986043375861789),(31,1117010367815032890),(39,544759510679549847462585991314),(40,126455179427873),(45,8634058125027579355278),(46,1585329197751664657),(48,6383294111765882896523),(61,12618090910408166268950),(63,1040445877024596103),(67,9187564044876051243099),(69,100617059377291),(70,1819518574713471015),(71,1121529355773419600),(74,1026923531123032217),(75,544759209186050273497125691537),(77,3579078221850168524822),(80,576510785048805395),(81,282270278373146871828672757766),(82,2028471242300489109506482273075206),(83,576527279736946744),(88,1085496165607530587),(90,9187568552323835166893),(91,74962330121229603585056975),(97,59485062437019639940397353020015870024),(99,981884784526180375),(100,963203791195364248659031146513),(101,534850550051423518200377278598),(112,118477903405421912725274630),(115,70726329902555008782991400),(116,73451098960631086766096463),(119,1121528813870096568),(120,529901812135089093925043077267),(121,13577312604388663763017),(129,1116978477213294620),(138,1012721392766761445256486690830),(139,123615100178949695544115210),(148,1825580289944514897476308764278790),(151,539804123670973337397513945110),(153,11611119769),(154,98416425255046),(155,981897980947316763),(157,1085459878837821574),(158,127007485976711),(161,12618036865563303231567),(164,12765628834200420999227),(166,9150666051479267508390),(169,8523422700980246069390),(170,157232310468630),(171,157232310468622),(172,157232310435854),(173,856757880895007686586643202067),(176,1288079523153321998),(178,8671005642625088069800),(181,455612715245090992391564951686),(182,4722803380417313579025),(190,203417369329699),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(197,14905419600110310195234),(198,95117554827398),(199,99515601338502),(206,194621209362531),(210,10552519497145680920590),(211,1324114368224616454),(214,12550758539),(215,114363102224523),(216,113259563843727),(219,571997215260460432665081200814),(220,14020102020550418194477),(221,1035927981128999046),(222,1053970418393014441),(223,1040445326933483655),(225,1504253408134668358),(226,7302553858654636807934968194465862),(227,265739867953274894),(231,109962371203209),(232,70729761082527710091894810),(234,128102769434758),(238,1342104577746755594),(239,1342130966025822218),(243,1085495615851716768),(245,6715299460348823994394),(246,1053944579064430763),(247,1053937981860438154),(248,1053944578930204810),(255,1117012562409168989),(263,12550865053),(268,932341341542989959),(269,111829881547431942942285874),(270,199018853261347),(272,2028404386284037923462673126735878),(274,4198949050900658098745571769843734),(275,1089965678360993906),(278,8275540061166663158907882950623257),(279,11289668611578937106450),(280,1121528814071767211),(281,8892357580805170086086),(283,2596396046595079620666413895909405),(286,12349448349),(287,109412029908202684592807978),(288,136354006221005),(289,1089971177462849682),(290,2332724718724998253256490438705158),(292,1121529914053157079),(298,8043428996612623147089),(314,4722848418613416132667),(315,896341736129479846557486243856),(316,9187564032779745878220),(317,8523368657784717525126),(320,7464521016092432781081596798967856),(321,1035927976699158551),(322,11585483122077887742002),(329,70730278001249820706267283),(330,13909362977973501091862),(333,777492238729148972721857060906),(335,8080642292017880490119),(336,114856808354507317928738876),(337,8892384600202501546150),(338,1121523865866567833),(340,106390195037559124419862560),(343,9187505471138766872729),(347,1035927981598785704),(350,38689869442725882091987023),(354,6368939089060312379133258705018920),(357,13892706439),(370,75264524642111064458494120),(385,8296332496021207130562548075782162),(390,9187568539678109270162),(391,14794739153262386675778),(394,136905439715529),(398,4722884455656772526159),(399,4549806655356813774617112663118893514687528970),(402,1753174),(405,12027664488512367419398),(406,1089973375210848370),(407,12027736550504451858438),(408,114856808354500720858873916),(412,130304208887976),(413,1558296054712647739),(414,1040455773166362759),(415,8523413693231168536710),(416,599232500292505204447992463560),(425,7627077366491404415415201427030088),(426,69823399137573463825432678),(427,14362787926),(430,62129588273200),(431,74962256293718162583183510),(432,1049465169229766826),(433,1288072926284922887),(434,4746655843864993281921077015306378),(435,1058459725174530187),(436,8892371093803075444872),(438,2028466291749516073564784185065478),(439,30225285546889652440727562),(443,277331515939597768003812868140),(444,1558304301049856011),(445,12175256455500821782538),(446,262473514573395310948597170186),(447,12175328519691929477130),(449,1058459725644292241),(450,1589821252104241226),(451,1058466322848465038),(454,8855274878243026100282),(455,64683287418151176841592864),(458,174243681686432774924282416076835116040206),(463,125906296438807),(464,1630361895557636173),(465,188022327369750),(466,113813212414094),(469,508960089508675613),(472,16175046873),(473,995390085313699978),(476,576524531696156754),(479,4722852930459380867114),(480,1504246261309063238),(481,1504246261309063182),(482,1504246261309030414),(483,1504245711217672206),(484,13208332681419164295238),(487,544759813907237043329574289551),(502,3394610782212584636438),(505,1026937277300465809),(506,35063091916325800731099158),(507,3547423),(509,11342577697),(510,1085492868750647441),(512,8855432564711244300430),(514,13208413748962376736809),(521,12470404365078758055954),(522,12470512453119216607250),(523,130305953980587),(525,1026924630164873363),(535,131955220938833),(539,8523382168583599734931),(542,517250467801930458530140274575428035346498),(544,1666466566462398514),(549,2434136767347830231678982132613144),(550,9187564043225508806808),(551,103365435719833),(555,1121523315976560841),(559,1540279456911474758),(560,1540279456911474710),(561,1540279456911376406),(562,1540278906820018198),(565,103365435662481),(568,68916704763853643288092819),(581,123314123386405014953541657),(582,3506304),(586,599231894759499569080917262450),(587,1121528812594897041),(589,1094492921246458006),(590,9187568539678377894089),(593,12618090910408166268998),(594,1121521666105114777),(595,113812742193227),(597,136354006220952),(598,101716369547318),(599,1117012018358452376),(601,576514084724989977),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(616,1482785),(619,123314123386407213708361757),(621,576510784042172438),(623,10201727009),(624,2028478672963555933725056765018140),(625,788210208669253766),(627,14832844956),(628,6641602578040591876129),(629,63778184716348),(630,316941969755201819257287737366),(632,38689205310393581574504470),(633,103371644007166285533864018),(634,12765628834750780792858),(635,8276094666766854454064430677770272),(636,12322888959833724805134),(637,3209985700644520198158),(638,576504185160417297),(641,1058459725644046478),(642,12987084341976316444752),(643,12987084341976316444704),(644,12987084341976316379168),(645,12987084341976047943712),(649,194621209395299),(650,16242262243),(651,157239759601690),(652,15705358563),(654,136355079839911),(656,1666464917665529957),(663,16711983320),(665,1040450275608019079),(667,1612345298024603689),(670,72846414734948479882879174),(676,36573843403007410246516765),(677,1121523314097250473),(684,702645112874147868),(685,1630431714076123171),(687,12617752721),(689,1288077325875019790),(693,1121523315976626377),(694,1966209),(697,8855486620552029077654),(698,1117020816129196200),(699,544988887333396560),(701,1657386792460812368),(702,7708172342584394489531290641326106),(706,576519582752784426),(707,2066283061724913541134),(708,1085492868750647503),(710,119859250954267),(711,12617973793),(712,53332488683552),(714,3394610782210772647958),(723,968376736504135827),(724,1121528813937164460),(725,10588949044705714454550),(726,981886985562406939),(727,131957302050988),(728,130307833176236),(731,916150591401302634678472015922),(735,576493741612023834),(748,1121523865262686420),(749,34156102444238196309229597),(751,86444911419900391755874318),(752,12617949337),(753,4685796227187843842207020359032854),(754,4722803382616336842769),(758,247614002861602096447494873094),(763,9187577558973267247304),(764,132505111470253),(766,8929305122037949988920),(767,136903694917813),(768,136355885498548),(769,1585320401054203933),(770,136355885252793),(778,2744448),(781,7140264899977870736787841149567002),(792,18136064262251954405949466),(798,56220437682920203387068467),(799,3539072),(800,66528171884636),(804,103371201177185291808202822),(805,508960090113040416),(806,14351864145614343323654),(807,12550865069),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,8966153565948462940307),(815,63778922963036),(816,3514655),(817,3547451),(818,3383424),(819,127008760782983),(821,4722884429816101527578),(822,9187564019033635643561),(823,13872496542763753201720),(824,3209985700644520198170),(825,3383583),(828,1067457027952148576),(829,1121530462063755417),(830,12987052816778052313120),(832,297135834677144667480610062360),(833,14499591248083033849922),(834,3187043),(835,8634112156672665083962),(837,136904768684201),(839,3186987),(841,1819512526527094794),(842,1612416766616059942),(844,1765437994917232656),(846,3186995),(848,316949224343213723158590046230),(849,1040455773166624934),(850,3449143),(853,3547447),(854,7018293144695921571928420030791706),(857,14351864159359312551942),(858,3416379),(859,15369437304),(860,576524531696025650),(862,1711434386572542012),(863,53332421574717),(865,80273610948675),(866,3187015),(867,2028448957264014187361744988487686),(868,3219787),(869,14647165200672710262850),(870,14942313105852063088706),(871,1035908187906162790),(872,15052993570294320398402),(876,576514084792041504),(877,3187019),(878,702641815480746012),(881,8634112154473641828406),(882,19949416044135956002979846),(883,4722776353871411855374),(884,3514703),(885,4722911471756710117408),(889,131957099700320),(890,1932087675817869326),(891,2596433184796295188168745448374294),(892,3514711),(894,127005942538415),(895,3383643),(896,1292583126337929242),(897,8855419053355559501905),(898,3514715),(899,1562782060006227994),(900,1121523864993988761),(901,1116972981198831736),(903,66497856824778177679360139),(904,1558295504352788539),(905,106696891032379381192032336),(906,136905439977641),(907,1053922586415644778),(909,1288077325875019802),(911,224308023345251),(912,11437499272096421175334),(914,3449191),(915,599228873367076023025069719574),(916,1859771),(918,299616854756740847033538379810),(920,3416427),(921,3481963),(922,1540129),(923,3394610777814538125334),(926,12765561280206010277917),(927,70370891874326),(928,12987016787981905428497),(929,116009685147786),(930,3383667),(931,13355951674954057736271),(932,3449203),(935,14020102016151365050397),(936,10470162465),(938,2066283055127843782678),(939,53332421574688),(940,86447346507247450219020379),(941,7890565463819542844999709120208902),(942,576509136654090295),(943,53332421509152),(945,1026922431410020487),(946,576511335945879578),(947,20106885878558996460207921833785753618),(948,8486475169637500305608),(949,8412692696942356586638),(950,11745214507),(951,114363102060679),(952,70376529690716),(953,3440768),(954,3473536),(956,122408203798455938494070850),(958,85772108693537),(959,940939013525417476616874319901),(960,8412683685340961161351),(963,1585320401255989280),(964,9187505472238479802510),(965,113813011087499),(969,616566985978863314984836186287),(971,13892722831),(982,12175256457150223441930),(993,38688983926947801589170246),(994,299615645683329272013247643682),(1009,15089733922307694616582),(1010,12617752729),(1012,819735405792378934),(1014,837749804301860922),(1015,38689574294820702671994959),(1018,14315123807345938333762),(1020,981864992377716826),(1022,29922832695026112912244742),(1025,70370891841550),(1027,11342708889),(1029,1288061931168702478),(1031,1044962122311327951),(1035,1666398390298886226),(1038,113810863341703),(1039,932356186829086859),(1040,262466865186225991416331493382),(1041,1053944579131539622),(1042,13893066891),(1043,66528171720760),(1044,1288061931168702486),(1045,576491542320398358),(1047,3408000),(1051,123314123386405015691821122),(1063,9150666051479267647654),(1086,119857236893723),(1092,981886983817371675),(1117,827043686533867342118183862342),(1136,12147990681),(1137,576493191252230170),(1139,125359158403281),(1140,113813011112078),(1141,8117409665079062012051),(1142,846849518089030855946956030024),(1143,1117019161626460249),(1144,1117024659184681049),(1145,851280396406726710),(1146,932357836364963985),(1147,3449209),(1148,102261024579611),(1149,1049465169229701254),(1150,1026940026482163865),(1151,13577312604388730871887),(1152,100953275899579284265820174),(1153,576514084523606048),(1154,1035947773545725979),(1155,10589007612394074669088),(1157,127005338452137),(1160,1288079523354746894),(1161,4722884455657577693222),(1162,8634058129426230091926),(1163,544999334170386520),(1165,3481959),(1167,66528171753532),(1168,576493741612089370),(1169,53331682918429),(1171,1288061932712206361),(1172,62129588420650),(1173,4722803382066446860314),(1174,96218878574734),(1175,576504185160384529),(1178,7140022271288023457899419850735648),(1179,544997684231733304),(1181,63779258589276),(1182,1288079525166710798),(1183,1540279456911474743),(1184,8043712770668483002454),(1185,1026919683100868776),(1188,1288082823433101326),(1190,53332219789341),(1191,539769060099315557196938428422),(1192,136905372827879),(1193,1657386792527921232),(1194,36574249231379233027620896),(1195,968388282986668167),(1196,3514721),(1197,3481935),(1198,846820508149126327687409426454),(1201,10552519497145680920598),(1202,80273610948704),(1203,1040449725382910154),(1205,284752808613717738307371589654),(1206,1292563883072208918),(1207,3449175),(1208,3210102802481504583694),(1209,75264561576132710451806408),(1210,1711431636585504828),(1211,12322934001327489499150),(1212,7140022264638931450027757563289632),(1213,1040432131183337622),(1214,1117010367546597430),(1215,2028466290842674116885172300431366),(1216,3416445),(1218,1089970077414260850),(1220,3416411),(1221,968388282987126926),(1222,2031745),(1223,108203104070562660382826534),(1224,576509136654090262),(1226,1085494517078286505),(1227,14362001441),(1229,13208413754460270542886),(1230,8633913992245572591751),(1231,576510782230208526),(1232,1026919682832433320),(1234,837768498281513018),(1235,96218677207186),(1236,119857237196827),(1237,113812004266123),(1238,13872496542762679066649),(1239,1117025214578606248),(1241,1035930179346415643),(1242,136905372663977),(1243,16711983288),(1245,14631010397),(1246,131955691233424),(1247,1040445877024571527),(1248,1116994424628682904),(1249,8634058125027579117706),(1250,16174129257),(1251,1085496165473288361),(1252,113812742193233),(1253,130307833036972),(1254,7261870236196289693586831184281622),(1255,56826413423925238221193362),(1256,1288079525166710806),(1257,3416435),(1258,4722830402015615115286),(1260,1666398390298755122),(1261,34758831188952051322503190),(1262,12618036865013211848759),(1263,837770697841672348),(1264,102266930798748),(1265,8634058125027579084815),(1266,842269349062525062),(1267,1711431637323751453),(1268,132506856521900),(1271,1035930179346415677),(1272,11409866894),(1273,13651108582383788974135),(1274,101716571013289),(1275,65894427117316265315844242),(1276,1080977166776803345),(1277,8855274888140710928435),(1279,103915594293390),(1280,11585073225236054728730),(1283,1089975025887764626),(1284,1121521663957393580),(1285,117269494288329120636485649),(1287,1288072926284922897),(1290,1040449725315760270),(1291,981886983817895994),(1293,70730204160208885702017159),(1294,1089998118115131558),(1295,8523382168583667310797),(1297,16617317561419301641935026824428068870),(1298,1482912),(1299,1094495120471548054),(1300,4722803382067185033238),(1301,1288077324331466777),(1302,136905372426409),(1303,133048558108730),(1304,106390194929469433955590176),(1306,4722848418613416312911),(1307,53332421525578),(1308,1121528814138876077),(1309,1292566082363932698),(1310,12987016787981905813536),(1311,12322906976431257542726),(1312,134706416484541),(1313,1630365194696540234),(1314,136905372786896),(1315,1558298803491651610),(1316,103366442328217),(1317,2028466291749516060052333485178886),(1318,16174940265),(1319,544988887400505424),(1321,1040449725517127830),(1322,262466865186225991416331452422),(1323,316941969902793790644325449754),(1324,2454431560583041301546289728946210),(1327,12987052816778924777545),(1330,1089965678562320498),(1331,16241279009),(1332,119857237205085),(1333,102816686514329),(1337,70370489188366),(1338,118761685926023),(1340,114363102478471),(1341,56826413423925238221193367),(1343,1825612478804273427330400673480719),(1344,1310777),(1345,16711491744),(1346,1121528813870096557),(1347,127008761045127),(1348,13208413754460270772294),(1349,1392806),(1350,13208337187768711700553),(1351,1121530463808970968),(1352,16711418009),(1355,75264561576132708304060583),(1357,12765664862997775466522),(1358,1053928081825964123),(1359,15680250435441118732358),(1360,8670996634326321660046),(1361,1396163716999209010),(1363,13892706443),(1364,1414190210337841178),(1365,1053944579802652841),(1366,499769),(1367,3357676757270472687630),(1368,1392782),(1369,1040450275608510671),(1370,1288072926284955665),(1372,4722848418062922276878),(1373,11745443855),(1374,8929206035155875651785),(1376,11611144349),(1377,136905372598441),(1378,12617949363),(1380,1121523315976298665),(1381,1482931),(1382,12349284497),(1385,103367400792108542871592982),(1386,12175256455500821782571),(1387,136905372786893),(1388,1310781),(1390,118761685573767),(1391,1932092074401251350),(1392,63779258589244),(1394,12550668445),(1395,132506654998697),(1400,517250467720795867750913541548476402827330),(1402,136349643120727),(1404,136901748301977),(1405,1089987120515678387),(1406,12550774944),(1407,2068998919981883390543564107759622),(1408,75264524642109967228846280),(1409,10552627581334896435214),(1410,136353804386393),(1413,190221619183645),(1414,3039579),(1416,11745321099),(1417,1053959970750283865),(1418,1080983769819512859),(1420,11745411211),(1421,117570803266390011985125382),(1423,53332421574681),(1424,1026924630164873355),(1425,13577312603838975057999),(1426,16175169617),(1428,4722884429266077171738),(1431,8929206035155875692742),(1433,508965588275159088),(1434,128104850071694),(1435,4746653365566915461945481910894726),(1436,1507361),(1437,136905372811433),(1438,12349317265),(1439,1657386792259428429),(1440,126454038577185),(1441,576510784042172430),(1442,118761684885527),(1443,14351864157160289263626),(1444,1026942225773822109),(1447,1058459725174284427),(1448,66499000730108219589451930),(1449,34760196392146287232024598),(1450,75264524642109965081100456),(1451,1121523315238314134),(1452,4722803382067118170144),(1453,1121521666105204940),(1454,1711429987989159996),(1456,136904768684185),(1457,8855364996965891448886),(1458,11342651537),(1461,174),(1462,12550643857),(1463,193138594659002634868287946758),(1464,13208386729564038815782),(1465,1116996073896124568),(1466,128106460790951),(1467,1067481767030939814),(1469,9150670556728430788776),(1470,11745214503),(1471,11744370703),(1472,129206240796814),(1473,1974501),(1482,136905439895721),(1486,9150639029324163661929),(1488,1116991675178483832),(1491,13355924648408021327914),(1493,819740354534367366),(1496,1026924631440089256),(1501,136355684065397),(1502,9150675030637351862389),(1506,1026919682631073959),(1508,134706416476340),(1509,1090003059340124272),(1511,1116992770998689846),(1513,113811198918795),(1525,12987016787981838319633),(1526,11437499272096421175318),(1528,810742502202212376),(1529,1053941280395296874),(1530,1026919682631098536),(1532,8486484121854260568154),(1533,981897975645864011),(1538,117659959230487),(1540,8928908745346887942176),(1541,98967590600800),(1544,9663946777),(1547,1035926881885814886),(1549,1396163716999208998),(1551,1288082823701569558),(1552,136904701575337),(1556,14942313113000029519938),(1558,15052993577442286829634),(1559,74962256293718159898493070),(1560,123617129618052973334986786),(1561,1914089222441812010),(1564,113811198886023),(1566,1116996623987441784),(1571,1396207697397170198),(1573,136905506881717),(1574,11744403471),(1577,11745411087),(1581,9187527987483609186358),(1584,102816082665614),(1587,981863890114289680),(1588,995410430440046736),(1591,1693423836756484184),(1592,1121528813870317752),(1593,981902378725490711),(1597,1089956879381831773),(1601,8634004053787322966044),(1602,13208332681419566997542),(1603,1080992567254687822),(1604,810742502202245148),(1606,1080962878159519856),(1607,594245071879327059109264850984),(1608,132506856521917),(1609,1053962166686457949),(1612,132506721820832),(1613,837755299107913761),(1614,7626800101776549144912080545464376),(1617,12617719953),(1620,8043600124601765904416),(1621,981883686357368922),(1622,85772108308513),(1624,1117012566838542363),(1626,1040450275608486038),(1627,810742502202146832),(1632,8892393606850322595992),(1633,136900540342417),(1641,981888633891168346),(1644,11611119761),(1647,8117553796212875042955),(1648,8929151952371149709393),(1654,132506856513705),(1655,8412544052312505786507),(1665,8855328947281171587153),(1666,7896044216647773003834),(1677,129205099249722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456429 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a075c171100d 0x237c24987bd0266 0x240c49187df011e 0x1252047c64514ce) (w 0x282451282fb167a 0x170c1b082050672 0x231c2e28ac3148a 0x9da07dc013105a)) (q (w 0xf4c5c088d70b32 0x236c1ef88850102 0x1ccc416879901f6 0x23c1ec86450eea) (w 0x2ec4178832c81f7 0xce45048a2505f6 0x29142e18361040a 0xfbc46d85c51586))) (q (q (w 0xf6441688c701f6 0x302207dc013011e 0x299c0ba817318f6 0x26120d4c0fb11be) (w 0x6a451282ff0412 0xf7c46d85c319c2 0x6a604783d9110a 0x2b340e4c9490f79)) (q (w 0x6a459a81d300d6 0x33841ef88db0b8a 0x1234330882d110a 0x4c42383d90c8a) (w 0x12043ae41a9811e 0x266c4688337112e 0xc6c28e85c511b6 0x20410b83d5033e)))) (q (q (q (w 0x19143b98725105a 0x237c009884707b2 0x3ee0d4808f01f6 0x80e10b8b7507a9) (w 0xf4413d83a711f9 0x28ba105cb7511f6 0x5c43ef811b1016 0x82c108820514ca)) (q (w 0x145c03585c3118e 0x80c042808314ce 0x72441680130b8a 0x80c0358b03112e) (w 0x1e641f788db0b8a 0x4c42381a901f6 0x1234330808f07b2 0x1712047c645105a))) (q (q (w 0xf342a240fb8406 0x22d20d4ca450aca 0x17ac48b408f811e 0x80e310808e8393) (w 0x2a2a105c93d0f4d 0x188c0474227833e 0x97e16f891e846b 0x160213bc5eb15c1)) (q (w 0x23a13dc59b03b2 0xcb62f5827f8c4a 0x4c6488b7313d1 0xf8e30a8a3e8797) (w 0x1d1a016c02d16d5 0x240450744218a1e 0xb7c490445180e2 0x1fd222cc2290c86))))) (q (q (q (q (w 0x141224ac4c70992 0x2682264c4c907b6 0x1e8c1808a251556 0x1ed4315862719b2) (w 0x1ec465684df02ba 0x141665687b089df 0x2fc42df81d713e9 0xc0439a8a2505ae)) (q (w 0x13bc3d7812719b2 0x5743d886450a0a 0x1c441a44ef8f46 0x19143d845058f06) (w 0x1e6c0b488b68a23 0x1ebc24388a88a2f 0x121e23184650816 0x22ba28dc6451815))) (q (q (w 0x1914434451d8c8a 0x153632288aa8a8b 0x158617482e70a35 0x20ea2b4c6451161) (w 0x214a2b7c0130c8a 0x19143e945718c8a 0x46451d89268b43 0xb9c17885710b42)) (q (w 0x5522dac2d70ade 0xd6429e45bb8b56 0x226a1acc5750626 0xab428d453d8c8a) (w 0x25b40ac45758566 0xbfc0f38c908bbb 0x17be54282b683cf 0xadc0c882b30b51)))) (q (q (q (w 0x2dac4c6801306c2 0x3be07782fa8be7 0x19dc3528271050e 0xa9428880d302b2) (w 0x5742f9856515ae 0x8440cf8b83131a 0x15bc5b5821500d6 0x2a0c2f78574854b)) (q (w 0x4c152830105fe 0xa962b68b6b131a 0x6860d081a30441 0xc0417f82011411) (w 0x2dac5c182a5131a 0x14f420183788443 0x87c0d086230bce 0x1ad44c4808f0592))) (q (q (w 0x5543aa86750b56 0x15342a2815d03ae 0x15a40f0857103e6 0x14742e08613050e) (w 0x79410289510a32 0xbec15a851101a6 0x15bc5b582a50402 0xde64c6856d0442)) (q (w 0x246c0358b7d16e1 0x2fb411486a70b0e 0x15a40f0857102ba 0x17042a7828703ca) (w 0x34c10289510a3a 0x80417d82b50a22 0x8842b78b6b054a 0x8d429e41e5931a)))))) (q (q (q (q (q (w 0x15c41bc812703ca 0x7961528b6b03c2 0x98c28d43798ada 0x15d417d861d136a) (w 0x276a28cc56d131a 0x1aec330856316fe 0xa940eb82290586 0x15bc06f815d16d6)) (q (w 0x19b42b0451d8442 0xde61bc85188a7b 0x26345b5853d0549 0x146431087928a33) (w 0x7942ba82fb089a 0x11364c68b6b0026 0x15c408c8a3b1051 0xbec2d082d70a32))) (q (q (w 0x15bc2ba817101be 0x8840f2844d02ba 0xa940eb898d0ada 0x1e4a110c01306ae) (w 0x79412486250aea 0x4c110856d0c42 0x146a110c98d16d6 0x128438a85110b6a)) (q (w 0xa940eb822106f2 0x26340f2857505f6 0xa9428e8356854b 0xbec16b85190ae2) (w 0x263400981e50aea 0x7962b68221011e 0x12343308abb02ad 0x22da110c1e50226)))) (q (q (q (w 0x884152c7e102c6 0x286c10c42218256 0x83c3f04219810a 0x22a4246866102c2) (w 0x1ac040879b0c56 0x5860f289f5042a 0x193c5d0420f987a 0x58410782d50472)) (q (w 0x13ec44c420f8442 0xadc0ae806b14a6 0x212415c8095042a 0x8ec09a80b90472) (w 0x2400288cb043e 0x30f416a4005850e 0x8840b0820f000a 0x2f4c10c870a800b))) (q (q (w 0x16002862b0c52 0x79446c8ab91151 0x28d431783b8826b 0xdcc3ba87330afe) (w 0xf241f1416183ca 0x1b9434883270d96 0x1c941b9858503ba 0x4d2107c1e50ee6)) (q (w 0x10241078043164a 0x16742cf81610822 0x10842bf88dd0b2e 0xdcc3ba85850e66) (w 0x2364315850f1152 0x234c312808f0c52 0x221c15d88c910ea 0x1c2a0b0c1e5000a))))) (q (q (q (q (w 0x22da03cc07d00f2 0x221c035813507c2 0x1d62107c62b0c52 0x232c009809516da) (w 0x22a4246866102ba 0x794107879b0c56 0xe5432e808e8433 0x117444c832f0a62)) (q (w 0x20444648875146a 0x256c1e3801d019a 0x79444383730eea 0xe6c26787f48443) (w 0x193432c86d70442 0x55c1a3801d024a 0x200c4ad8661078e 0x21d409a8775091a))) (q (q (w 0x22a41b988111192 0x79404c888711b2 0x83c3cd80790432 0x1e6314806b0c56) (w 0x9f4153829d17e9 0x35442487bf0476 0x26606688cb01be 0x1b443f082a50229)) (q (w 0x237405d8553017a 0x174c2e384030872 0x14d4135854f0bae 0x1ac18d83cd0a76) (w 0x1c2c40888c910ea 0x1efc0668083010a 0x107423840bb81a6 0x166446e823307e2)))) (q (q (q (w 0xb4c46580bb07a2 0x169c42480d30f7e 0x19843b987490e4a 0xe642cb836b091a) (w 0x16143ba87330b02 0x1a8c469808f0a1e 0x21438580991132 0x145410681e10106)) (q (w 0x75c31488d90c4a 0xb440f28079000a 0x200a04cc079000a 0x20404c81e50a2e) (w 0x23aa03cc06b00f2 0xbb4060813f0766 0x1df204cc1970256 0x66c0ae8099012a))) (q (q (w 0x5745608038812b 0x2134599885c8133 0x79424640bb90b6 0x4d65ce88d48257) (w 0x283a09fc12102b5 0x56e0f283e1120e 0x337a107c1630bb5 0x187a10cc3891692)) (q (w 0x108c04742218d2a 0x9f62f3808e8477 0x90a14ec5c90a29 0x79428542438b92) (w 0xa9e0f28506854b 0x1842197c1e50c1d 0x794305437983ca 0xece0f2860c872b))))))) (q (q (q (q (q (q (w 0x10b21e4c5c90851 0x172421843cd8b92 0x1076213808e8823 0x18ea210c1e50c69) (w 0x7942dc442383ca 0x10a60f28636884f 0x18e2216c1e50a11 0x1724316443183ca)) (q (w 0x11762e48600889b 0x200a238c1e50b79 0x794276448d83ca 0x13b60f2882a899f) (w 0x1d72283c1e514ad 0x1724597450983ca 0x14460f287c28a17 0xd4a28ac1e50cc9))) (q (q (w 0x79431f435383ca 0x14660f287728a2f 0x1dd228dc1e5105d 0x79451a451d83ca) (w 0x15160f288e28a7b 0x1dfa2a6c1e50e7d 0x79421e455383ca 0xc562e48314887b)) (q (w 0xaf22b0c5c91579 0x172424e42bd83ca 0x15a60f28902893b 0x29022b6c5c912e5) (w 0x794489456f8b92 0x15d62e48a968ae3 0x1b621dcc1e50771 0x794278458783ca)))) (q (q (q (w 0x16762e48bba89e3 0x2ef22d0c5c91795 0x17245ca45a78b92 0x16d60f287708b57) (w 0x1b9a2dcc1e51241 0x7942be45bd83ca 0x13f60f284fc8afb 0x28a22e3c1e518dd)) (q (w 0x79457845db83ca 0x17be0f2892a8bcf 0x1bda2dfc1e50b7d 0x79449745f383ca) (w 0x18060f289348bf7 0x3272259c1e50965 0x794335460983ca 0x17f62e485fc8c17))) (q (q (w 0x25e205bc5c9016d 0x17242db460d83ca 0x29e0f280a68b6f 0x136a307c1e50e9d) (w 0x7942f244db83ca 0x18462e48a068bcb 0x1d922f1c1e50bc5 0x794097461383ca)) (q (w 0x18562e48714825f 0x28c205ac5c90169 0x17241a0461983ca 0x187e625808e8683) (w 0x2ca2310c5c91791 0x794112462383ca 0x18960f289d4844b 0x267a18ec1e50639))))) (q (q (q (q (w 0x794350462d83ca 0x16160f285848c67 0x8da1dfc1e5077d 0x7943f7423783ca) (w 0xaa60f282a88c6b 0x264231bc1e514e5 0x7945ac463983ca 0xc362e4830c8c77)) (q (w 0x821c7c1e5071d 0x23a010c1e50b92 0x79435c40e981d2 0x6e60f281b88c7f) (w 0x2d0a13ac1e504e9 0x79427b464383ca 0x7ae0f281ea89ef 0x742140c1e50501))) (q (q (w 0x172429041d183ca 0x8b60f2822c8a43 0x23a322ca27011d 0x172457d449b8936) (w 0x23e124808e8c8f 0x1c9a0b6c1e502d9 0x282124c1e50b92 0x79437540a183ca)) (q (w 0xf8e0f283e28cbb 0x28720f2c1e50991 0x154c07444c98b92 0x262435a88530272) (w 0x3a644d851b1302 0x1d822a9c191138d 0x17ac1d945c98a2a 0xb7c2be82c68ccb)))) (q (q (q (w 0x1c3a08ec11d09a6 0xefc41a42c780b2 0x14742878c328afb 0x19b643f88810cd7) (w 0x1ccc1df8bf90b01 0x1204454467f8a3a 0x165c33f46959136 0x23ec4f4467f83ae)) (q (w 0x1a5e00180131632 0x1a6e0f881ed0b5e 0x8142c5867f0c56 0x165c0eb858b0cda) (w 0xd061a087688cff 0xd0423c87350ead 0x18ac45182cf1162 0x272c18b83110cfe))) (q (q (w 0x18721a0c58b040a 0x197c46c85e9055e 0x2c4c4588c930902 0xd0444982bd08f2) (w 0x814296862b1146 0x23342cb81d70cda 0x1a6a157c58b0cfe 0xabe2c582af040a)) (q (w 0x7b402a81b3042d 0x113202ac58b040a 0x51a0d9c58b035a 0x2c445140c18182) (w 0x7bc0f885af0683 0x6ce2c581b3040a 0x197e3908aad0585 0x27643a686ab0cc6)))))) (q (q (q (q (q (w 0x2c64118819f11b2 0x100c421822903ae 0x16bc02c84c300aa 0x7c40f6885b0b62) (w 0x8142c581b30c56 0x197a0d9c2af082e 0x2ab421444178452 0x2f3c424865f8766)) (q (w 0x198c47b8761082e 0x145c28c85150d56 0x23dc3b0865e882f 0x218428c85150bd6) (w 0x153c58c819f082e 0x16bc02a823113d2 0x7b415781d70b2e 0x51a02ac58b040a))) (q (q (w 0xefc42840c5818a 0x6b402a4417909a 0x197e1df88a880ab 0x146447b8665110e) (w 0x75c2cb82fb050e 0x153c118862b0366 0xb3c2d782af13d2 0x8142c5805503e2)) (q (w 0x6ce20b885a80ab 0x2a74157c3bf0f99 0x320c25c466589a6 0xabc3ed467f8e7a) (w 0x19fc37f87610c1e 0x2c6429f827d0806 0x1a5c2f083cb0cca 0x16bc0eb85970366)))) (q (q (q (w 0x272c18b8605046a 0x16c412e82c704a6 0x2aac19c825b03e2 0x9fc2c5820503da) (w 0x21f42df41b380aa 0x21443e882df055f 0x96c12e82c70366 0x7b40eb8aab0672)) (q (w 0x8142c581f10b62 0x6ce02a827f046a 0x7c404586fd16f5 0x162c2d7827f03da) (w 0x11d4192408b840a 0x9c43bc8479019a 0x67c5ba871d06f2 0x27a45bb819d0a9e))) (q (q (w 0x1ccc2c086970a62 0x145c28e87530d56 0x227445188390a2a 0x7c40eb859710ce) (w 0x272c1c985af03da 0x9fc11a858b040a 0x67602a81b30116 0x9f212dc57d1085)) (q (w 0x9c410f80cd13ee 0x17a423c825b04da 0x145c1d983790d56 0x2dd429f8009046a) (w 0x165c2a78b19033e 0x9fc0f881ed03ae 0x162c10289cb062e 0x67402a81b30116))))) (q (q (q (q (w 0x162c2d789e90ea6 0x7c434b8515040a 0x8142c585af03da 0xa6a0cec05504fe) (w 0x19fa0d9c417077e 0x100c0d9885b153a 0x2b2c13182f104fa 0x6f447d83390a7e)) (q (w 0x75c2cb8b1913d2 0x7c400185af03da 0x198c16b82050b16 0x8d409587050a2e) (w 0x22c17d805504fe 0x6ce02a819d050e 0xbec67782d7055d 0xa443d7869715ce))) (q (q (w 0x22c0d988511072 0x75c296819d050e 0x9fc0f681f1046a 0x1544e583ad0b5e) (w 0x2362045c58b040a 0x165c04588870cbe 0x15411a858b03ae 0x162c10285af0462)) (q (w 0x9fc0f681f10d2e 0x162c02a82050b5e 0x250454f851c80ab 0x1f62045c31b1146) (w 0x18b43ed419d9222 0x246c0ce85350a1e 0x25428b851d07ee 0x16c456183390182)))) (q (q (q (w 0x204035831b076a 0x22c16782d30306 0xc4453c834308aa 0x7bc1e989e90a9e) (w 0x6bc0f8862b04fe 0xc5c1d3823307e2 0x15410289cb0a5a 0x74c17d408b8b16)) (q (w 0x18ac296808b06b2 0x6bc4f481f1059e 0x162c02a89cb07e2 0x25ec2ef408b840a) (w 0x24440ac87cf019a 0x12044bd883a833b 0x11942518971019a 0x134c21041b38816))) (q (q (w 0x25bc0d987cf0bd6 0x67433a86771302 0x25ec639419d84fe 0x26ec21041b3819a) (w 0x56433a898103a7 0x2540ce85eb0366 0x33b403c83390182 0xa7404583650462)) (q (w 0x18ac13f82cf05a2 0x1ac040818305a6 0x29e40f881ef0636 0xed40d7823307a6) (w 0x272c18b83f1074e 0x162c2cb852d0b62 0x216202ac055040a 0x16ba045c85b0ae2)))))))) (q (q (q (q (q (q (q (w 0x1562c5820500aa 0x272204ac55116e1 0x192c42640c180d6 0x13b20c1c85d10a6) (w 0x58c3ed419d8452 0x6ce18884ae835f 0x97a0f6c64b1089 0x301431241ef89ba)) (q (w 0x58c4a642059082 0x96e3e384791076 0x1ee03d896f0a31 0x209a12fc0451535) (w 0x9f642484791502 0x20ea14dc1691075 0x328a157c7c702c6 0xabc59c82b111e6))) (q (q (w 0xabc14d8782855f 0x1e940b3883a8537 0x1ac246429b8536 0x33465a8c04855f) (w 0xb4631385ac858f 0x2f4a1a1c62f0b0d 0x78415b435983c6 0x169421143658322)) (q (w 0x9bc00d826c86f3 0xaac158800a8037 0x25940b186dc875b 0x25940b4800e876b) (w 0xefe2408936801f 0x105e3e881631135 0x21245e78a4d0729 0x23dc23c883f16b6)))) (q (q (q (w 0x1cbc1a944af8a32 0x14fe1ec85688a5b 0x15f641d84790536 0x172c51582bf15c1) (w 0x130c1b58a430b06 0x1fc47687e9025a 0x19842be85990a62 0x189c421812b0df2)) (q (w 0xfbc3c1851b0e62 0x13541f487f50d8a 0x20cc41e85690736 0x12943d28b5b06ae) (w 0x110c31588310432 0x131412d883f0632 0xa6c23c883b0b22 0x76c1bd407f876e))) (q (q (w 0x2104371866b0afe 0x12c4315883100fe 0x1cc431388430b32 0xfa43fa86db0a36) (w 0x15a42c8839b09aa 0x20ec1db84790536 0x15fa03fc833107a 0x2104371866b15aa)) (q (w 0x211436d85991086 0xd1422b82790fea 0x20d4419883d0626 0x1fd213cc29d1086) (w 0x14d419083290eb6 0x153c2b28c5b0dc6 0x211431588310b8a 0x20d4313827900fe))))) (q (q (q (q (w 0x15f441987e7107a 0x146439285690736 0x4ac330851b0e62 0x12943d28b5b06ae) (w 0x20e42c884d5107e 0xa6c23c883b0eae 0x11e4102835680ff 0x12945ad857d148a)) (q (w 0x1fc1ef8845107e 0x20ec23c829b0ad2 0x101c21f83b880ff 0x9e61a78a8c840b) (w 0x103c52c81b9045d 0xee42e98395048e 0x1b345e788270d3e 0x2104371820504f2))) (q (q (w 0xe6c41987e7107a 0x11e414d85690b22 0x1d2439288f71076 0x212428d89810a32) (w 0x93414b41b99086 0x1ac4397835304ee 0xe541a781cb0d9a 0x20f426a8bcf104e)) (q (w 0xe6c41d84791066 0x102c47641cb9092 0x30a45e7852c840b 0xa5e4248833107a) (w 0x203c0e580f70955 0x189c2a78843053a 0x1d5c5e78839072a 0x15a42c888350a62)))) (q (q (q (w 0x23dc41d84790536 0x72e03f88490a32 0x20e4190c7571075 0x2112194c29b08f2) (w 0x5cc3c183ef095e 0x1fc2be825b04fa 0xa6c23c883b0ad2 0xd4e03f827c868b)) (q (w 0xf840e586270371 0x12ac1a9816f0f06 0xca412d834506ae 0x20ec23c829b0ad2) (w 0x5bc13e407f80fe 0x6e603f81b304b6 0x11e414d862b1951 0x2b5c42241cb9076))) (q (q (w 0x1fa2194c83507be 0xcc098c12d0262 0xf843c1816f012e 0x15a41ec8591098a) (w 0x1f8a019c4790536 0x118c0ab86d101ba 0xc6c03584d507d6 0x23d41e883d30f06)) (q (w 0x20f401988350702 0xe4c12d88330fce 0x12a40e58831102a 0x164403f83170622) (w 0x4ac330851912de 0xa6c1ab856907b2 0x2a6a04bc83b08f2 0x7406c87f51636)))))) (q (q (q (q (q (w 0x190c2638127068e 0x25c41c864900f6 0x146c2b4896f1312 0x11e41ab85910a32) (w 0xa6c41987e7107a 0x20c403f83931076 0x1614421401d8396 0xb2425f85030b9e)) (q (w 0x10c0228783106a 0x1ad4093806d00e6 0x190c035851b1312 0x282c5b740978536) (w 0x25c32c864d045a 0x136c26380d1019e 0x20f42c885690c86 0x11e414d88330fce))) (q (q (w 0x72c418807f1076 0x34600e84a10f4a 0x5be1ec8a1f0651 0x20d4039865909ed) (w 0x554008829f019e 0x20f4089813102ae 0x1fc12d88330fce 0x7425087a5102a)) (q (w 0x11e414d80d11072 0x198428a870d1076 0x73c04943298256 0x189c24b81f10426) (w 0x1e0c422806500fa 0xa7c41a816d0c96 0x1e9418b83110006 0x19614d856907b2)))) (q (q (q (w 0x2b0c31381bb0545 0x20d41c088f480fb 0xa6c03e88450c96 0xe045a883d080fb) (w 0x1f43c183e1106a 0xf640b7832900ca 0x34441c84e50ad2 0xa6c23c801d0942)) (q (w 0x205403f883b04b6 0x119c1e7401d8396 0xa7c1e883d30262 0x9f441a80fd0702) (w 0x90440a825b0066 0x1644262807f0366 0xa6c00e856907b2 0x1412019c83b08f2))) (q (q (w 0x15a41ec81b907a6 0x72c418864300d6 0x7441d80331072 0x1932032c29b08f2) (w 0x1e0c1b58a0b0142 0x131c00a81b900ca 0x20e432184db012e 0x742c885690066)) (q (w 0x20f423c81cb1062 0x20ec14d88330fce 0x3a43e9401d80fe 0x7b441d403390f2) (w 0xf22032c29b106a 0xd4084407d888a 0x1fe56f812a806b 0x230a049c5c916b9))))) (q (q (q (q (w 0x166433540979706 0x132c35f809281a3 0x80c45f8235113e 0x124c3f287b481d3) (w 0x3a423c852f1196 0x14543b0811d0fae 0x198c42b851b1312 0x132c04982d70a2e)) (q (w 0x80c45f8235113e 0x1f1423840e9812e 0x10a416283ef09aa 0xb5c3c8891f04ee) (w 0x1ed43eb8a49159a 0xa44147828b03de 0x147c14386b70bd6 0x20fc114886b0ffe))) (q (q (w 0x215c28a87610e72 0x4c28b866301d2 0x26dc15a839e82df 0x1aac41f816f17da) (w 0x215c00980e90a2e 0x232c2ce866e8367 0x67c2a38c170366 0x14ac294816f0e42)) (q (w 0x215c28a8753107e 0x66428b86ab01d2 0x25c0ca819b0026 0x11e458f87b4812f) (w 0x169c29789b7056a 0x132c5c188c31276 0x9fc314889f117e 0x6640ca80970c56)))) (q (q (q (w 0x10b204bc8ad0336 0x49c38040e9870a 0x226c429816f93a2 0xbc26083d6832b) (w 0x4c05980f5004e 0xf5c10183908333 0x3d4013802f0006 0x10ac18b84110026)) (q (w 0x3a207ac0b30332 0x1dbc1eb83d906d6 0xbe2658027005e 0x2cc07680271701) (w 0x3b401383d716d6 0x3d423680b30026 0x5060b8814081d3 0x25943f684cb0449))) (q (q (w 0x6663148b6b06ce 0x6643fc836716d5 0x14c02681408333 0x1d44007838b07ae) (w 0x33407480e50332 0x142c22284490166 0x3d4234846d0406 0xfb431487ec809b)) (q (w 0x3944b287f90996 0x3d40598403019a 0x1ebc511885081d3 0x136443387f7113a) (w 0x15342c38569005e 0x3340ca8011019a 0x1344ab83d9005a 0x11b401383d706d6))))))) (q (q (q (q (q (q (w 0x2cc00980e901da 0x1c1a008c40301ea 0x49c114833b05ae 0x132c31487ed009e) (w 0x3944b287f9076a 0xa6c0ae84490806 0x11b428584450022 0x4c07a820308d2)) (q (w 0x164c40e40118166 0xbe0b387a6805b 0x3b4013802d07ad 0x1d0c00980b30022) (w 0x1345a780f508da 0x4631380f508da 0x143c2eb862b0c79 0x9c38b87e90d9e))) (q (q (w 0x1d241eb80b30806 0x4c3a186a30a32 0x11b4008823b053a 0x3d4236878b01ea) (w 0x16c5e940278982 0x2b9401c402d8106 0x9c0168b6a8073 0xb607a846d0022)) (q (w 0x1363c2833b0f19 0x13e00780e509bd 0x33402789e30919 0x44013846d0166) (w 0x270a027c0f5005a 0xb40278b6b0102 0x3d42368011004e 0x10ac1e682348023)))) (q (q (q (w 0xb6389842c804f 0x404027c1710601 0x2ce009800301da 0xc07680ff009d) (w 0x25c590404f8026 0x44403083ac81d3 0xc0768171009e 0x13e04b80b30026)) (q (w 0x3b402780f91491 0x3b2027c0130006 0x3a4009800301d6 0x164558404f809e) (w 0x2682027c04f00a6 0xc62029c0970266 0x25c0064059812e 0x2e04b800a801b))) (q (q (w 0x2d6a003c097000d 0x25c4734061812e 0x3a604b8b488167 0x54a076c0970f01) (w 0x25c4a140f5812e 0x40604b876a81f3 0x2682088c0970b11 0x25c5d84141812e)) (q (w 0x65604b8bf482a7 0x2a820ccc0970465 0x25c1fe419b812e 0x6e604b8a088367) (w 0x1e220e5c09707e5 0x25c5e241cf812e 0x6de04b81b683db 0xb92109c0970ec5))))) (q (q (q (q (w 0x25c20d4225812e 0x86604b82188467 0x50204bc0970759 0x90651283011556) (w 0x6ea08ec11d1135 0x96e0098b3b0462 0x7aa0d0c1a104e1 0x1f4c17488530232)) (q (w 0x302c560809905fe 0x4c15682b50566 0x214c08c860a83d7 0x7ae0f5830084fb) (w 0xa7e108820105fd 0xca162c20d1259 0xce1af827f1582 0x2fec20e881f0319))) (q (q (w 0x150c521847706d6 0xadc0da80330a1a 0xd5c0668235058a 0xa7c0cf8c1b04e2) (w 0x1cc428c86a5050e 0x7ac5128c0b0a36 0x22c445980131076 0xcc56c82768067)) (q (w 0x7ac45b88b11166 0x314c01c848c8067 0x4c41d87b101a6 0x2aac01981cd0562) (w 0x26ec13a40338066 0xce01983008073 0x8d401cc0391135 0x1f4c08c86310452)))) (q (q (q (w 0x20ec45882b900a6 0x214c14382d70026 0x302c1008211033e 0x289418081e71556) (w 0xd820f5c03305fe 0x170410081eb12a2 0x79c55586791816 0xcc17f8a250602)) (q (w 0x48c0d040338026 0x1464276854d0d4a 0x21a4457836510a6 0x6860f9883b1156) (w 0x844035819f0bb9 0x34c0d08231042a 0xa1c0dc82b50f62 0xcc0ae80131076))) (q (q (w 0x54c2b287928343 0x2cec0d082fb1922 0x9a41d941a18026 0x226c11a85eb0042) (w 0x23dc03580b102b2 0x153c59a81bd0cc2 0x32445bd812b0a32 0x4c019815d1076)) (q (w 0xd82010c1a1116e 0x4c64880210402 0x8d408e402185f6 0x1ad44c48981023b) (w 0x71c40582290cea 0x214c3e981bd80d6 0x22c4327823d13fe 0xcc0ae80131076)))))) (q (q (q (q (q (w 0x6f410a41c785f6 0x6f40eb85be837b 0x214c17887d30232 0x22c467681531816) (w 0x4c019815d1076 0x71c01082fb05ae 0x2c4315889a8043 0x17ac11a889a837b)) (q (w 0x34c3aa8633024e 0x153c2f0819f0f62 0x20ec4f48c0b1046 0x68445b801302ba) (w 0x154c01982f7050e 0x71e0de88530042 0x46441d860b0469 0x4cc3e982df0072))) (q (q (w 0x6f442981c71382 0x8400981a11162 0xe62a98b7a8043 0x146447b832d0cdd) (w 0x8445981b9116e 0x4c1b28287115e 0x24c31589ba8343 0x22cc17d82d705d6)) (q (w 0x6860d088b10042 0x12d421782c70a99 0x13841ae8b6d02e2 0x62c17181fb0fa6) (w 0x1b34346801b0446 0x22ac43487fb072e 0x1464352853102ba 0x6e45980131076)))) (q (q (q (w 0x35c11181250ff9 0x9b40ab889b01b6 0x67c035862b04e2 0x75c0fb8211042a) (w 0x157400d8a430b06 0xecc23c83510876 0x17ac3208277104e 0x23dc095866102ba)) (q (w 0x146c39885190d4a 0xa1c45980131076 0x34c246401b85f6 0xacc0e787b100d6) (w 0xbec00d88b7056a 0x6e0ae80131076 0x54c13b8ac9116d 0x22c414e801b05ae))) (q (q (w 0x1bcc0d088b30066 0x9ea00dc27f0042 0xa240d386550a1e 0x8a45f68273051a) (w 0x1bc3288689046a 0x5cc3d8878f0192 0x47c44d87d302e2 0x136c24688290246)) (q (w 0x22ac43487fb0a9a 0x214c0ae80131076 0x1464352812b0cc2 0x22c4459851b0e62) (w 0x47422c88528343 0x1ec40b887d30232 0x198c3b081a101a6 0x4ac28b85150e0a))))) (q (q (q (q (w 0x22c445980131076 0xcc010801b10a6 0xc2418588168037 0x18ac2cb81d28043) (w 0x27a42e083cb0266 0x1d8414383b30a9e 0x1d140a982fb0ea6 0x33b42f580211032)) (q (w 0x4762bc860704fe 0x18ac5aa80b110cd 0x33b4133827f053a 0x2c608e88750af2) (w 0x133c03583d901f5 0x47606f82670ac6 0x1ea20d0cac10481 0x5740b8811d0906))) (q (q (w 0xc1460f87cb0342 0x37c1d186fb07ee 0x32d208ec01b1096 0x21d20decab30022) (w 0xe0414e80610bc6 0x2eac43384c3046a 0x4407e816f0f52 0x99c1848307019a)) (q (w 0x3f60de8479066e 0x2abc361843710cd 0x3f407a806b0106 0x152207ec309060e) (w 0x2a1464c88750a9e 0x68414381410f96 0xcc17f8301144a 0x11e419b899501fa)))) (q (q (q (w 0x47443281bd0762 0x1f2a07ec13d1096 0x57401981a102c6 0x2aec1e3403381fa) (w 0x4ac2c286e903ae 0x2c45b5803310c6 0x15e41858307060a 0x2c603081bc8067)) (q (w 0x3f607588e100a5 0x476019862710dd 0x47443384cd0c25 0xc24314884b0232) (w 0xcc3e5886910de 0x26b407e87a8823b 0x17ac01087450ea6 0x3bc51c81b88043))) (q (q (w 0x474101802110ea 0x86019886f10d2 0xce184830b13e5 0x1c42077c6291095) (w 0x206208ec309060e 0x47443340218042 0xcc3a587050c4e 0x15fa019c0ef0406)) (q (w 0x1c943998535138a 0xc1c18285190a3a 0x21b4019886f0616 0x21407640218042) (w 0x14743998a42810b 0xc2c183803310de 0x259a010c02110e2 0x20ca019c1bd0166))))))))) (q (q (q (q (q (q (q (q (w 0x55a010c0210026 0x45a059c073024a 0x592067c021019e 0x29423040ed8322) (w 0xcdc284835681df 0x6457f41178636 0x1fc23f80410242 0x102c03d848d0a9a)) (q (w 0x14dc137407f8042 0x7e4372836f01b6 0x173425b85850afe 0x1a9428d87310a1e) (w 0x48409285190e4a 0x68c4e6411d8042 0xd241ca416581b6 0xb20b7c5570a6a))) (q (q (w 0x70c363402d8b32 0x16f425c84bf0082 0x102c242847d12fe 0x321440041c78042) (w 0x25520e7c17902fe 0x2a420e9c4dd05be 0x2d1c24a41eb82ea 0x164433083dd0166)) (q (w 0x7ce010812b0ad2 0x13fc24a834907c5 0x128405b423d8042 0x3245054267837a) (w 0xef42b4426f8042 0x68c32b42778c72 0x37c5518273011a 0x201c119427b8042)))) (q (q (q (w 0x2352119c1711492 0xaac64642898a1e 0x1c343c3428d8562 0x84329429f8ce6) (w 0x60108000858b 0x196216fc0210cad 0x8418742e38042 0xbde01086cc85cb)) (q (w 0x1b42182c0210fe9 0x8434143078042 0xc2e010864c8613 0xc0a187c0210ca1) (w 0x8421e43038042 0xc6601087c48623 0x1f8a194c0210e59 0x84372432d8042))) (q (q (w 0xd4e0108376868b 0xf21aec0211859 0x8418f403d8042 0xd7e0108b46863f) (w 0x135a1b0c0210d65 0x8409443678042 0xdde01085e68253 0x29fa051c0210145)) (q (w 0x8424543858042 0x45601081148717 0x20da1cfc0210895 0x8411b43a38042) (w 0xeb60108b6e846f 0x8b21d8c02109ed 0x84064422d8042 0x8601084948193))))) (q (q (q (q (w 0x23ca1dac9e516d5 0x4e444443b98026 0x13e004804e8273 0x14a0adc16902b5) (w 0x2674411405381d6 0x8de0b1823681d7 0x6ea097c2bb025d 0x8644ef41918322)) (q (w 0x64c0e688e90832 0x8540f18b190376 0xe2450a89ab0006 0x210a10cc0130106) (w 0xb0c47782290ae2 0x6c0b882d7054a 0xfec4ef82fb0602 0x256433182190396))) (q (q (w 0x27a42ba812b0a2e 0x2dd40e6808b0326 0x78c58c819f0376 0x8d4313821503ae) (w 0xf6440f831b0006 0xe2450a89ab07a6 0x20ea001c0130106 0x210c41887c7041e)) (q (w 0x57449682408327 0x736041862b0c4e 0x26f420080270985 0xe2404183d30012) (w 0xe3a004cb110006 0xd64120817302ea 0xf4c1ec801b0012 0x20c1c4862b0c4e)))) (q (q (q (w 0x27a2001c1cd0006 0xc58c835916ea 0xe24313881f0026 0xc0417980968007) (w 0x154c4f04009828a 0xe0018b6a804f 0x1882041c30b0609 0x27fc5b5409784ca)) (q (w 0x15fc0fc8344828b 0x2daa0e6c373174e 0x246c28e41e3842e 0x7a45b541f996e2) (w 0x83e13b848c83d3 0x86616e8aa90845 0x23845608807196d 0x11fc23d897e8483))) (q (q (w 0xaf4205813f0a22 0x1c1437c86610646 0x64410b42658256 0x1bd4095419183e2) (w 0x27ec42242778646 0x2b5c0308a8e8587 0x159405a85a88603 0xa1c0cf826c816b)) (q (w 0xb5c0eb82fb0422 0x1aa435d8a010592 0xe5c2c3426d8452 0x4ac37483db0786) (w 0x1d4090830a86b3 0x2cc067848d0a9a 0x821c4c12b0cc2 0xf0c00c83490616)))))) (q (q (q (q (q (w 0x2cc09084b50782 0x38618780e0871f 0x16421cbc4cb0c81 0xc121e0c3050912) (w 0x2cc1af81f30912 0x1efa1e1c12b0cc2 0x13bc3d343c782ce 0x32b40b3873505d6)) (q (w 0x80c00d43c989be 0xf2c540819c8797 0x6c069862910a6 0x1ec4009829b02ba) (w 0xc3c36a419d8792 0x6760ce8b6a8793 0x672081c1030fb9 0x2daa1e6c15d100e))) (q (q (w 0x328c0ce405380a6 0xf3c1788052879f 0x58c60543cf833a 0x6c5b543d19912) (w 0xb86170891e87af 0xfce1e783cd07a1 0x8421fec1af1161 0x2dac0a586ab188e)) (q (w 0x326c11485b90a2e 0x1f4a0a5c0130536 0x4c14d814b04fa 0xf3c10082e905ae) (w 0x2daa0a5c73507e6 0x26ea108c14b0796 0x80c1fe8093046a 0x8440b187dd05ae)))) (q (q (q (w 0x8460a58735079e 0xf4213ecb6507a1 0xf2e0ae8afd100e 0x1ac11a858d0c6d) (w 0x126c06680ff0122 0x57456685c30366 0x67410883cb0296 0xf3c39a8209040e)) (q (w 0x2461e7819d04fa 0x24207fc1630fb9 0x3fc459409189a2 0x1d44470819c81ff) (w 0xd4003414b8122 0x5aa01ac0e50426 0x3a072c15d07f6 0x1d440ce80e3009e))) (q (q (w 0xac4274416b8122 0x6720d9c75105e6 0x3960b5809101ca 0x81e24f835b08e9) (w 0x81c01b82b101c9 0xde0b58091033a 0xdc08481b305fd 0x674048814b02d6)) (q (w 0x2b0401a403782ba 0x5743a8814b006e 0x3a01ac091033a 0x162003c0070016) (w 0x940ea400b866a 0x132007c10f08ea 0xbcc17c402598ce 0x2f40a5815d000e))))) (q (q (q (q (w 0x2440ce8751006a 0x4cc0034037879a 0xd405e80370562 0x2440a58751033a) (w 0x12ec58689d8800f 0xde59a8b6a806b 0x136212812d0985 0x17da048c1c10d01)) (q (w 0x40423b40bd8bd2 0x7ec21140e588ea 0x254c213818b0a02 0x17d459f832905ee) (w 0x293c31789528203 0xa2c1ca810107d2 0x260439c8753051e 0x120428d8515014e))) (q (q (w 0xbc45b28bf2814f 0x4262c7810185e6 0x4241558cd917e5 0x1ee2080c10108d6) (w 0x1e52080c10102ce 0x4060d7810102d2 0x1874541826317e5 0x30c41d9410985fa)) (q (w 0x254c1a1835d0b46 0x201446c8135091e 0x43e46a8101117a 0xcec3ed8a6b10b5) (w 0x1c141cf84351616 0x4ac2da834d073a 0x40445e87570ebe 0x8d44518c9301ee)))) (q (q (q (w 0x19ec2f4860708aa 0x2d1431f412d856a 0x210c42d822909b6 0x52e45185e90026) (w 0x5ae2a68b450c25 0x2be43ed811b099a 0x19ec08088a30296 0x18ac09684a1056a)) (q (w 0x1c5c02787da8297 0x29d406680e31052 0x18fc2018473033b 0x19840a5885b0452) (w 0x19ec2f4812d0256 0x210c08084a1056a 0x13c38b412d8026 0x38e2398a7501c6))) (q (q (w 0x274c071840313b1 0x210c42d82290a36 0xb7c349414b8026 0x182c02182db035f) (w 0x46406d80d70c46 0x1f6a0d9cc1f1016 0x201442d81b30296 0xfdc00988430202)) (q (w 0x52e09688d90a2e 0xd4c0248a3d06f9 0x123c244839d03fa 0x13ac2108a3702d6) (w 0x324c2f587570ebe 0x38c201862b1146 0x4b446c8101117a 0x52c28a87610e1a))))))) (q (q (q (q (q (q (w 0x52e14783b281c7 0x12241bb80e70632 0x248c4f384dd091e 0x22f440285eb129a) (w 0x14543b087530202 0x38c3ed84dd05c2 0x4b446c80131086 0x39e315834081c7)) (q (w 0x40407e81d30fb5 0x38c23c812d11b2 0x192c44041b396d6 0xa7408088d504ce) (w 0x216c0738b6a83a7 0x11e40e981b38366 0x72446a41d381c6 0x23640e988cd0366))) (q (q (w 0x38e0718479025a 0x4042c882351925 0xadc02a89ae8367 0x2dac13f80fd004e) (w 0x9e071812d0026 0x30c1ef810f1479 0x122418286850a26 0x22f40d98b3f091e)) (q (w 0x236422a88430202 0x1ce4386813511aa 0x146439285150ea6 0x4b40098027119a) (w 0x18641e1402781c6 0x43e28a870d09b6 0x191209ac0e30365 0x43c451823b033a)))) (q (q (q (w 0x11e424781bd1102 0x20140958661026a 0x4c4218101117a 0x9c071812d11b2) (w 0x9e071827f10b6 0x216a071c0df09b5 0x210c08080e304fe 0x228c01388930026)) (q (w 0x236457c87da81c7 0x17cc2ca84810236 0x210c06f81011926 0x228c071840b0026) (w 0xfb2087c0271126 0x102c087885b1926 0x37c08088a301c6 0x4c42180271126))) (q (q (w 0xaa416c809081c7 0x1c34500821904e6 0x19cc35a89810d4a 0x1c6c33886750cee) (w 0xb92048c22901be 0x1a0435782dd06f2 0x93c218410f8532 0x11fc087c10f049a)) (q (w 0xaa415381c108f6 0x1a943868bed04e6 0x19d433b86731302 0x11ec1fa411b8452) (w 0x78a096c4070be2 0x1aac09ac273033e 0x40423f82a70e32 0x210c013889301be))))) (q (q (q (q (w 0x1e520cec06b0026 0x72613781b383d6 0x9cc3548959085a 0x67446c810f0382) (w 0x3dc08d85630b92 0x37c42d8229025a 0x4c42180271126 0x43e40288bd0202)) (q (w 0x62c139801705bd 0x1af438c82dd0d56 0x43c154828f0516 0x48c08d85630b92) (w 0x8a407b8091023e 0x9c44980df10b6 0x22f408080131086 0x72446c4091900a))) (q (q (w 0x1aa44ac82a9085a 0x201408d80911546 0x4b407b8101117a 0x210c06f885b0452) (w 0x24601388930026 0x11fc18280c90365 0x37c08088bd100a 0x4c42180271126)) (q (w 0xd1c00c80a48193 0x25ac49f80a5854a 0x19c427d804101be 0x2a8c35489590df2) (w 0x32446c40f78452 0x198407b80c98902 0x22f44028aa30d52 0x216c114812d0202)))) (q (q (q (w 0x224c009884301be 0x3de04884d9004e 0x32601380c91125 0x5c5b5832d04d9) (w 0x19dc33086a504e6 0x22f440283a30192 0x37c42d8229025a 0x9c44980131086)) (q (w 0x2202064c09109b2 0xc6c1de83d907aa 0x25bc3868463054a 0x1ac08086770ce6) (w 0x24fc0528462821f 0x48c09586f912b2 0x404064810f0e36 0x2014013889301be))) (q (q (w 0x4c421885b117a 0xa92052c09109b2 0xd741d18463068e 0x4cc08440c989b2) (w 0x118c23c848111b2 0x9c44980df003e 0x4260b880131086 0x280416e82d90cb5)) (q (w 0x7040648109065a 0x1a944b7870d04e6 0x19d433b86730d6a 0x3dc14380a50ac6) (w 0x8a401e87db0122 0x40445e880510b6 0x210c013889301be 0x9e071862b0026)))))) (q (q (q (q (q (w 0x8d2048c2e30745 0x85a013c0e3004e 0xcb2015cadd0056 0x2df413940a580ea) (w 0x145c24686ab00d6 0x8a408080d30193 0x4c421823510b6 0x38e01387b90c56)) (q (w 0x3de11881a90429 0x2522084c1730341 0x4043ab410f80d6 0x210a08dc0e31146) (w 0x9c3dc8013021e 0x170419c82b6821f 0x1134043808f0c3e 0x228c0098b3b01ce))) (q (q (w 0xe24010408791b2 0x22041ef822d0b0e 0x228c08088bd100a 0x124c04388d50922) (w 0x11e40138b130f72 0x6ea043c0e30236 0x4c56e88fb0d16 0x4ac330810f042e)) (q (w 0x124c46c8087037a 0x1ee408d84791626 0xc6c1104027804e 0x44138846f050e) (w 0x9c5b54011819a 0x21e090854c804f 0x38e00b80190ae1 0x11e02380490b09)))) (q (q (q (w 0x9ca073c0df04e5 0x116c181410f8452 0x7845b5411b81b2 0x62e2a58b6a825b) (w 0x9e20cec3c7116d 0x6ce1b682e30e3e 0x64020839b01dd 0x12342c886f9068e)) (q (w 0x226c09586390a9a 0x1ec3fb889d0492 0x6ae0d58b6a81df 0x820ddc0190759) (w 0x128c1a382050d8a 0x4ac2c885690df2 0x74e31288788393 0x1ee03d895d10ed))) (q (q (w 0x3b2013c0271161 0xb7c34640ed8026 0x78600b81d5834e 0x55a0f1c8f91135) (w 0x19842f78a9b1042 0x18da0fdc12b0e0a 0x1a2418780730246 0x2fb4139828f034e)) (q (w 0x69e28b86ab0452 0xb8a087c0df021d 0x17bc1d180d901ba 0x1fa0e4c1c900fe) (w 0x7f640088a10506 0x7e2102c3e90ad1 0x75c0cf866b138a 0x210c18e883883f3))))) (q (q (q (q (w 0x72412f8642840f 0x1c1441d88310b5a 0x146c4e9817d0256 0x1fc0f141c98816) (w 0x5f40e480df0e36 0x146c33089d30a42 0x1fe1ab840b0256 0x1ab2032c97d00c9)) (q (w 0x8040a041c98e36 0x20c411b87c68403 0x31cc41e87e71076 0x1634192854d01be) (w 0x29e2a880a68413 0x234c46c83df0c69 0x84644388a911ba 0x20e2109c5c71191))) (q (q (w 0x1f9c41887c7046e 0xeec25e4219907a 0x86441d42218b0e 0x20c433e83c28433) (w 0x256430c885510c2 0x132c11042378256 0x886095866102ae 0xc1a11dc47908a1)) (q (w 0x8dc42942498912 0x297c3b3853c846f 0x2154430885b0552 0x48430c84cb0f0e) (w 0x15da126c1e3024e 0x1a8a127ca470776 0x1c1411041818302 0xfa110c1270256)))) (q (q (q (w 0x10b212fc479037a 0x8ea131c3db09b2 0x4ac2b483f70dd2 0x23fa11dc3e10a2e) (w 0xec2133c5230a4a 0x98c33e83070912 0x56606d815884df 0x29624680a50a99)) (q (w 0x29406d80d705c5 0x7460e8889a84f3 0x21442c68a170979 0xa0e039815684fb) (w 0xa2e0ec859f0b01 0xa661ef838f1479 0x72e0e5898b00b1 0x1d5a042c08516d5))) (q (q (w 0x11e40b542db88f2 0x186a16ec4cb0eae 0x19d433989890e1a 0x3740e342e18996) (w 0xaf4191813f15a6 0x1c1437c86e90cc2 0x1214525413f8256 0x53c03a80730c4a)) (q (w 0x1c4cb84bf04ee 0x13d41b981c3038f 0x9de00389970646 0x53c06e81b309f1) (w 0x73c13b862506ea 0x1c9409587050dd2 0x1c4cb840d0a32 0x4fc0f28143038e)))))))) (q (q (q (q (q (q (w 0x1c3400389970902 0x4ac38286f90a2a 0xcb40678362827f 0x1d7c42841438246) (w 0x6ce1c6884c829f 0xd241a8857b1175 0x5620e3c6c90612 0x49c16e415980ea)) (q (w 0x284059830a839f 0xdcc330823d064e 0x4ac2b483e30b0e 0x216442681b310b6) (w 0x53a0f2c8550fd6 0xb74192414f8366 0x1d5c20a8a36847b 0xe8c231427788aa))) (q (q (w 0x9dc192832301be 0x56400082e30dde 0x1be405086190166 0x4ac1b9870d0cc2) (w 0x2134418885b0a2a 0x28642a87eb10b2 0xc04030862108e5 0x1314261427795ae)) (q (w 0x5fc4948804857b 0x6845b5417f82f6 0x7040bc81d485cb 0xa943c3870282f3) (w 0x157c6618cd28383 0x7564e889630f1a 0x23c0d9802d10b9 0x1f240b982e4805b)))) (q (q (q (w 0x9c01684790bb6 0x132c426815b0f0a 0x23e101885310a2 0x9c3d384a10059) (w 0x132c047820301a6 0x752016c85310a2 0x4ac330812f0112 0x8ec0f580248113)) (q (w 0x100c0a4889b018e 0x4ac382801308e6 0x1d5c3d84025819a 0x23e23c84a1018e) (w 0x21dc43c84cb0675 0x23c23980250806 0x33410180d3004e 0xb409587050112))) (q (q (w 0x186404840258026 0x21441078159010e 0x1c3433088550fd6 0x2240f181370082) (w 0x12342a685150256 0x96012832501be 0x1454052870d04dd 0x21dc26d889d0fee)) (q (w 0x9426d88a91136 0x1534386824c805b 0x214442682030a2a 0xa0a016c025005a) (w 0x22741378279065a 0x1c3411088a90fee 0x24609586610a2a 0x4be06d820307ae))))) (q (q (q (q (w 0x21dc43c813705b9 0x4be0168025025e 0x1fac42882371099 0x94009802d025e) (w 0x1a541078876805b 0x2132097c4db1136 0x4bc01f8853041e 0x94016832501be)) (q (w 0xb60f587a4804b 0x20e441a82211061 0x4c012803f9076 0x31c0e787b0804b) (w 0x17542f4861d056a 0x4c04784730806 0x4be06685190e92 0x22406f80d3064a))) (q (q (w 0x1e9a044c0250452 0xb8c3c2822d03d6 0x1fac42a8087141e 0x52609586610166) (w 0x14cc06580ad0619 0x2d5c15a8c2108e6 0x7cc19287a708f2 0x52406680df01a6)) (q (w 0x214c428884d02b2 0x198404488550fd6 0x69a044c0250256 0x4dc08f87f7002e) (w 0x153426d82731962 0x8a428c86a5091a 0x2442bc801a815b 0x182c0fb8b6b03be)))) (q (q (q (w 0x190c02182c50d22 0x188c0bd80d701b6 0xb7443c4137824e 0x21da09bc127026e) (w 0xc9409b889b0122 0x14c405680df01b6 0xf02012c089004a 0x8dc043830b0042)) (q (w 0x19f430c81590166 0x21844298851109a 0x22401288550fd6 0x1454095870d0cc2) (w 0x4c01f40218026 0xf645228b62804b 0x84012403f8026 0x8431383d68043))) (q (q (w 0x188c62681568113 0x2465b5812b0cc2 0x149c1ee85f10609 0x5f42ea83c506c2) (w 0x11cc23a84030636 0x14643a4812b0dd2 0x1f0407e879e815b 0x2cc196835c8167)) (q (w 0x15a42c8821307ba 0x4641ac80ad08f2 0x3345b5809102a2 0x1d4c11480d301b6) (w 0x3f43e440918a2a 0x9bc1718073022a 0x19845b587eb10aa 0x35c28a812b0e1a)))))) (q (q (q (q (w 0x2443d3886101b6 0x34c04480df064a 0x11d420c800a8123 0x1ac09a400b88e6) (w 0x146424686a5015b 0xb8c13741358452 0x85c0cf82730456 0x1ac039807516d6)) (q (w 0x1464246870d0d4a 0x21843f588550a2a 0x1d60448091026a 0xa12044cacd085d) (w 0x198c426822901fa 0x34c3d58b6b0a2e 0xa3c0f0409180ea 0x13b41398041023e))) (q (q (w 0x1a94048848d0a9a 0x21343f882290a32 0x1d62988075110e 0x1d603a82350041) (w 0x128433d844108e5 0x1ec41148091856a 0x5c4120413590a6 0x1e72084c1090ef6)) (q (w 0xf63d9879f007a 0x19ec23980970195 0x42401e82b50942 0x189c2d5829d067a) (w 0x8ec1148b6b16ae 0x7ac3c2403d864a 0x4d411d803d0f4e 0x33406f80d3064a)))) (q (q (q (w 0x1d428c87490042 0x47c0bc8272807b 0xe1204bc22917da 0x8ac05a82c30756) (w 0x67c1388273050e 0x6c04b87eb042e 0x1ac0398b6b0c4e 0x56401e848d0a9a)) (q (w 0x8425885310026 0x1464352812b0cc2 0x2443d5403d80ea 0x33406f80d3064a) (w 0x25a048c84d0452 0x9cc02080b5802e 0x8a4048848d0a9a 0x1a943a4803d109a))) (w 0x8d403a85310a32 0x3d8042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,9150517408498885935224),(3,1761313),(4,66496823744058005826666635),(5,8523382169133892862102),(6,98967590600851),(7,576945348234175100076168495248),(8,59489240974911546821687636308655530022),(9,183),(13,15704907872),(14,119309226369078),(16,1040451374515961888),(18,981897980947120160),(19,1917034),(21,118761685639303),(22,1121496372504608792),(23,837753100084658209),(25,1040453024387555530),(26,36574249208860684732219418),(27,15637749902),(28,9150670556728430895276),(30,1040444776102944800),(31,9187518993477487173686),(35,58830448975883),(38,8117553798961654112403),(39,10537328779),(40,126455179427873),(41,12080881817),(42,1941675),(44,14228750536),(45,8634058125027579355278),(46,1585329197751664657),(48,136903762043084),(50,9150666042132076609590),(60,1116995523670302840),(61,846820508149536170096974290966),(62,995415378779332723),(63,4422095188154644040071282854314016),(65,247613398103517339262421909510),(66,118211392749703),(67,50029926727699),(68,1080977172615864401),(69,70730646787462470421659686),(70,1819518574713471015),(71,616560034028143676157321216023),(73,62129588371516),(74,108203325485551235583762470),(75,6287831734170838832573440768163846),(76,11611078689),(77,3579078221850168524822),(80,38884584341005147117950924416277233696),(81,34456525915544701768908806),(82,15089792469102850474006),(83,2454451367624260258028184068702241),(86,1396146124410241039),(88,1121523315238363340),(89,96209616470040),(90,51509917566327511716495672717911121930),(91,74962256293718162583183475),(93,72544183180948030882267184),(94,9187559539076259971189),(96,113812741693455),(97,59485062437019639940397353020015870024),(98,66498779238556251163148428),(99,981884784526180375),(100,788160174715306006),(103,1841990940970115082),(104,517976086736068650),(112,212942008510136900825406062598),(113,517972787932028935),(114,968387732626915470),(115,1396163716932059174),(116,121510733349021),(117,1053944579131539591),(118,129208052736173),(119,65894352893423179207540758),(120,529901812135089093925043077267),(121,13577312604388663763017),(122,1040449725315334286),(123,75264524655623515695341743),(124,98968060395688),(125,8892267506062165663886),(126,11745337497),(127,131951865233441),(128,128649974784033),(129,1117024659453141020),(132,8633913992244564787216),(135,11437499287489785290790),(136,132505379938511),(138,123623216840922668328001550),(139,8523328116590300037175),(141,1012735900725291188677219991575),(142,159271257541911482531857003821347266527259),(148,222846737750257574251306500102),(149,428),(150,12550774955),(151,5050859798150400182525860878942231),(152,8080493645739030790198),(153,11611119769),(154,7505108112477307844922293300420632),(156,119859249913883),(157,1085459878837821574),(158,127007485976711),(159,38217759305424248015462674257787756570),(160,98967791960232),(161,1012721393246394805571444498457),(162,12684992654),(165,13872496542763148828713),(166,9150666051479267508390),(167,72543592885137672176615456),(169,103916399616168),(170,157232310468630),(171,157232310468622),(172,1288072927828508679),(176,9150620991290315456632),(178,886458769066929894236673728519),(181,7969961764346053001242),(182,436897547668365329),(183,113652235457531251960594505),(190,203417369329699),(191,15704399907),(192,69823804979453880693768326),(193,8855364999164310536224),(194,98416089710726),(195,124804368777350),(197,136904701427881),(198,95117554827398),(199,99515601338502),(200,4746653355894328169277149863297158),(201,70729023455992128345866294),(202,98967590625448),(204,1085484072322023622),(205,1058444880223993998),(206,136349643374625),(208,1053944579131441309),(210,10552519497145680920590),(212,9187564043226314301583),(213,15503532199),(214,12550758539),(215,32038157726939636452900870),(216,113259563843727),(217,8855364999164914704442),(219,69823804979456633566838958),(220,136901614231724),(221,23576673073276019672211466),(222,127008090284239),(223,1040445326933483655),(224,106394327545140722933628960),(225,1504253408134668358),(226,7302553858654636807934968194465862),(227,534985032062125982989581180713570436505676),(228,57494912166266088324436146942078353434),(229,7933054828629254611086),(230,7342497225312352008643820904333318),(232,8634058124470977789978),(233,7600522481912418852886),(234,708176966147126646014220615696),(238,1342104577746755594),(241,119859250462747),(242,4868357730335621983838402091892768),(243,1085496165607530656),(244,15772115115),(245,16711360657),(246,98967590600871),(247,544998783340470301),(248,1053944578930204810),(252,8892100850881223549031),(253,156547503022194906266844687028741608718342),(254,4665494005707380626330798604795936),(255,1117012562409168989),(256,851279297364975784),(257,1925234),(258,508960090112991264),(259,70730204047590304023961654),(260,8043744288724418265120),(261,86445058975838579231752206),(263,3579064714900919287830),(264,5030631863655118179298559530901591),(265,206724829847640),(268,981886985563242550),(269,111829881547431942942285874),(270,199018853261347),(274,9187564043223227007144),(275,1392679),(279,11289668611578937106450),(280,1121528814071767211),(281,101165607100563),(282,1794162),(285,968327251500466193),(286,436899197405626394),(287,109412029908202684592807978),(289,819754100241612915),(290,2332724718724998253256490438705158),(292,123314898163171308555829320),(295,856691080770604718462530174991),(298,8043428996612623147089),(301,9187564044871890428038),(303,9150625505885796638778),(305,1585320400450592800),(306,2332732150294759455681992286552070),(307,1657386792058101839),(310,15791201120256044490778),(311,123323420653510604347793440),(314,481935743770918971),(315,75264524642103917632733299),(317,51509958133631061579194132508990128138),(318,12766128785990827458618),(319,1532018),(320,911196413097220790224933363760),(324,8855491060922825105507),(325,1630361895557357613),(326,1080965626938466416),(329,70730278001249820706267283),(330,13909362977973501091862),(331,511825889608644089368301604118825305440310),(332,3925385819705789055910756245440643864077795355),(333,12214255649),(334,15705333875),(335,1292586425476907040),(336,114856808354507317928738876),(337,8892384600202501546150),(339,1585320401323098144),(340,12987052816778924843040),(343,9596829718),(347,1035927981598785704),(350,986403780672307293),(354,1787947744971800582),(355,8523368653384993406999),(357,13892706439),(360,1058448179227705371),(365,119303521919008),(366,968327252305772570),(367,1823976541990764550),(368,86748360332894614919053338),(369,1841990940500246534),(386,1747451636638908488),(387,1837523629186318408),(389,1751918947952836614),(391,1769933346462318598),(392,7707612789455434058513330266013768),(394,136903225057395),(399,555396320233986056471815510634630555992074),(400,819705165866516512),(402,1753174),(405,12027664488512367419398),(406,1842004685469474822),(407,1693419988130136120),(408,114856808354500720858873916),(415,8523413693231168536710),(418,2140020494574620327942),(426,69823399137573463825432678),(427,14362787926),(428,436892599731879950),(430,1837523630058872904),(431,1751930493898776586),(434,1035930730847658157),(435,15052993577442286829597),(436,8892371093803075444872),(439,30225285546889652440727562),(443,7707602885330583078687521311957064),(445,12175256455500821782538),(446,262473514573395310948597170186),(447,12175328519691929477130),(449,1058459725644292241),(451,1058466322848465038),(453,15052993577442018426905),(455,3724613747799689189566023328769629919654445083),(458,1693419988130267224),(459,544998784078979163),(464,1630361895557636173),(465,15052993577442018517068),(466,113813212414094),(469,508960089508675613),(470,23575307942155871548686342),(474,102815814008966),(476,103915124400182),(479,4464621029226963460152),(482,1504246261309030414),(484,1472695771055865862),(491,1917024),(502,3394610782212584636438),(507,3547423),(509,11342577697),(514,13208413748962376736809),(521,12470404365078758055954),(523,119857237147681),(526,118211661160562),(534,1585320401323032608),(535,131955220938833),(539,8523382168583599734931),(551,103365435719833),(555,1121523315976560841),(558,136355884990579),(559,1540279456911474758),(562,1540278906820018198),(579,846825948315481241548315213846),(582,2147663886),(589,968391028141899890),(590,9187460451637516640371),(595,113812742193227),(598,101716369547318),(601,53332421566489),(604,1558296054712647754),(612,1040451923734741107),(621,50031738748950),(625,788210208669253766),(627,14832844956),(630,30790016974870),(632,3579082725447983906838),(633,103371644007166285533864018),(638,43432856993809),(642,927841588460568591),(643,29319845736440270149648410),(650,413),(651,432),(652,420),(653,416),(654,424),(656,1666451723256750181),(665,1040450275608019079),(671,114905475383328),(674,32438948806682),(678,2147696662),(684,702645112874147868),(685,1630431714076123171),(687,12617752721),(688,8043753311868269699187),(689,1288077325875019790),(692,53332220182560),(693,1121523315976626377),(694,75264487744112722489966707),(695,134704403030131),(696,517972787932479526),(697,8855486620552029077654),(706,58830449360938),(707,53332488618016),(710,119859250954267),(712,53332488683552),(720,1080930438875078768),(726,981886985562406939),(730,7785513052),(731,916150591327488634579128811570),(733,4243016879569929191446),(735,32989308600346),(748,1121523865262686420),(752,12617949337),(754,436899746691629073),(758,247614002861602096447494873094),(759,436899196801646618),(763,9187577558973267247304),(764,132505111470253),(765,43432856961041),(766,8855473049823051710520),(767,136903694917813),(768,871584749913088801011032358944),(769,1585320401054203933),(772,931005871798895159290219675704),(773,517946946456313882),(774,871584749101432061770966245408),(776,851280397144834163),(778,136905372278899),(783,136903694655602),(784,134704335847539),(785,517946396431958042),(786,463919145969901590),(795,1745010702),(796,48384350666774),(797,436899197472956448),(801,50031738748942),(803,950359589014364275),(805,508960090113040416),(807,12550865069),(810,14315123789751604543522),(814,544988887064903712),(816,3514655),(819,127008760782983),(821,517973337956999210),(822,70730646877534465519370282),(830,12987052816778052313120),(835,8634112156672665083962),(839,3186987),(843,8892384612296391229579),(844,1765437994917232656),(846,3186995),(850,3449143),(853,3547447),(858,3416379),(862,1711434386572542012),(881,8634112154473641828406),(884,3514703),(889,131957099700320),(892,3514711),(898,3514715),(900,1121523864993988761),(909,1288077325875019802),(914,3449191),(916,1859771),(920,3416427),(921,3481963),(922,1540129),(923,3394610777814538125334),(928,12987016787981905428497),(932,3449203),(939,53332421574688),(943,53332421509152),(950,11745214507),(971,13892722831),(982,12175256457150223441930),(1012,819735405792378934),(1020,981864992377716826),(1027,11342708889),(1029,1288061931168702478),(1035,1666398390298886226),(1039,932356186829086859),(1042,13893066891),(1044,1288061931168702486),(1063,9150666051479267647654),(1136,12147990681),(1143,1117019161626460249),(1144,1117024659184681049),(1149,1049465169229701254),(1154,1035947773545725979),(1157,127005338452137),(1162,8634058129426230091926),(1165,3481959),(1169,53331682918429),(1174,96218878574734),(1188,1288082823433101326),(1191,539769060099315557196938428422),(1196,3514721),(1201,10552519497145680920598),(1203,1040449725382910154),(1210,1711431636585504828),(1211,12322934001327489499150),(1214,1117010367546597430),(1216,3416445),(1223,108203104070562660382826534),(1227,14362001441),(1229,13208413754460270542886),(1234,837768498281513018),(1235,96218677207186),(1236,119857237196827),(1238,13872496542762679066649),(1239,1117025214578606248),(1241,1035930179346415643),(1245,14631010397),(1247,1040445877024571527),(1248,1116994424628682904),(1249,8634058125027579117706),(1250,16174129257),(1255,56826413423925238221193362),(1262,12618036865013211848759),(1264,102266930798748),(1267,1711431637323751453),(1268,132506856521900),(1271,1035930179346415677),(1272,11409866894),(1276,1080977166776803345),(1279,103915594293390),(1287,1288072926284922897),(1291,981886983817895994),(1293,70730204160208885702017159),(1295,8523382168583667310797),(1298,1482912),(1302,136905372426409),(1307,53332421525578),(1310,12987016787981905813536),(1313,1630365194696540234),(1314,136905372786896),(1316,103366442328217),(1321,1040449725517127830),(1322,262466865186225991416331452422),(1332,119857237205085),(1341,56826413423925238221193367),(1346,1121528813870096557),(1347,127008761045127),(1348,13208413754460270772294),(1349,1392806),(1357,12765664862997775466522),(1363,13892706443),(1365,1053944579802652841),(1367,3357676757270472687630),(1368,1392782),(1370,1288072926284955665),(1376,11611144349),(1378,12617949363),(1380,1121523315976298665),(1381,1482931),(1382,12349284497),(1390,118761685573767),(1402,136349643120727),(1404,136901748301977),(1408,75264524642109967228846280),(1410,136353804386393),(1416,11745321099),(1418,1080983769819512859),(1420,11745411211),(1425,13577312603838975057999),(1433,508965588275159088),(1434,128104850071694),(1435,4746653365566915461945481910894726),(1436,1507361),(1437,136905372811433),(1438,12349317265),(1440,126454038577185),(1449,34760196392146287232024598),(1454,1711429987989159996),(1456,136904768684185),(1457,8855364996965891448886),(1458,11342651537),(1461,174),(1462,12550643857),(1464,13208386729564038815782),(1469,9150670556728430788776),(1470,11745214503),(1471,11744370703),(1525,12987016787981838319633),(1526,11437499272096421175318),(1528,810742502202212376),(1529,1053941280395296874),(1538,117659959230487),(1544,9663946777),(1547,1035926881885814886),(1552,136904701575337),(1559,74962256293718159898493070),(1564,113811198886023),(1577,11745411087),(1581,9187527987483609186358),(1584,102816082665614),(1588,995410430440046736),(1592,1121528813870317752),(1593,981902378725490711),(1603,1080992567254687822),(1604,810742502202245148),(1606,1080962878159519856),(1607,594245071879327059109264850984),(1613,837755299107913761),(1617,12617719953),(1621,981883686357368922),(1624,1117012566838542363),(1632,8892393606850322595992),(1641,981888633891168346),(1654,132506856513705),(1665,8855328947281171587153),(1666,7896044216647773003834),(1677,129205099249722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456429 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5cc27280090f49 0x7bc13787c7019e 0x4c3f3883d1622 0x1fa45b5805f0076) (w 0x2c2398783084a 0x7441a85330476 0x4c28a870d1092 0x16cc14b4009819a)) (q (w 0xc94032897d0552 0x20c401085310012 0x1454386867d0ea6 0x4c42488351076) (w 0x2941374009807a 0x212428a870d0012 0x20c441e88351076 0x26009803d0fce))) (q (q (w 0x2dac2ec85411631 0x11cc18b84250fd2 0x4c299800b08ea 0x46c0e183068017) (w 0x1ba423d847f08b6 0xc9409585870ad2 0x20d401080cd0016 0xfc00e87e7107a)) (q (w 0xf4009883b0012 0x17e1dc855e8077 0x19608c84dd09e1 0x13414983a9028d) (w 0x3a402787e90152 0x1943e381310772 0x189c14e802b0ad6 0x74610803f1062)))) (q (q (q (w 0x840058b6b0026 0x4c41d8009003a 0x1e0a005c03b007a 0x83c2fd8483005a) (w 0x2401d800b064a 0x4c01e88351076 0x31a004c021046a 0x1ac009864301fa)) (q (w 0x20a005c0cd01ea 0x1e1409284c707d6 0x35c040800b10a2 0x14643a4817d01b6) (w 0x16441cd8a530806 0x55c0d281e30ad2 0x3d4035812b0cc2 0xc940de8479019a))) (q (q (w 0x205a005c00901be 0x32c400581b70a1a 0x19843a4821302ae 0x145409585190ea6) (w 0x110c20184790026 0x3d403581bd14a6 0x2406680df064a 0x860c381808017)) (q (w 0x10dc01080290991 0xcdc07a800b0006 0x2406680df064a 0xf5429f81e28017) (w 0xa60de833708f2 0x15340f1848101dd 0x1ac6588029064a 0x2c004848d0a9a))))) (q (q (q (q (w 0x123406085688057 0xee313801a805b 0x97c01ec1170059 0x4c01d80c90452) (w 0x2dac005802b0012 0x1ac10580c68017 0xc940de80f50942 0xae06680df01a6)) (q (w 0x1fc42880b5021d 0x1ac0208029064a 0x4c015848d0a9a 0x198400483b70a62) (w 0x2c28c86a50256 0x4d429f8a1e8057 0xc940de847900c2 0x2406680df01a6))) (q (q (w 0xac00585190e92 0x6f424c83548077 0x279c3e4403f8a62 0x341430e82330bd2) (w 0x34142cc82b508f2 0x138c07b822910ba 0x14543b0813d0192 0xa7422b803f0006)) (q (w 0x189c1eb803d004e 0xec015848d00d6 0x2dac00980090016 0x4c03f88388017) (w 0x5d403687828057 0xa1c1a7810b048a 0x114c2f4832f072a 0x16422f841f017e)))) (q (q (q (w 0x1fa41c0831b0666 0x1ac4df83d307aa 0x4c00e87e7107a 0x2daa01dc3d90006) (w 0x202c3e3803f81fa 0xaa4262839b0076 0xac41d897d0cba 0x14c406680dd058e)) (q (w 0x14543a9870d076e 0x4ac37c86611062 0x2400e81bd064a 0xee00580131092) (w 0xb631c831b0059 0xc9401d883b12fa 0x2c004801d037a 0xee4524403b8026))) (q (q (w 0x64c2a08d02809b 0x316c40a81eb042e 0x1ac009883b0a62 0x1343e3880b0c4e) (w 0xad45b0802b18e2 0x20c41db8531058e 0x240de812b0cc2 0x2c00e803b1842)) (q (w 0xad4026402b8026 0x1e94241802c809b 0x20a43e3883b009a 0x198401d8c210056) (w 0x740de83250256 0x24009800b1062 0x20c431d88388017 0x2c11a883b0026)))))) (q (q (q (q (q (w 0x82015c3250026 0xdac5b581bf103e 0x1ac201841d155e 0x8d407a8a531072) (w 0x24066802b066e 0x8600988310016 0x1534015c2350b59 0x86009800b0042)) (q (w 0xf2016c00b0469 0x37c00480130902 0x22a444d80210077 0xc9406f802d09b6) (w 0xec192404d8042 0x214c02688610042 0x2143fc403b809a 0x1ac20e80570c86))) (q (q (w 0xf6407a8a5312ce 0x4c01e8569019a 0x11e401680210016 0x2401d804d837a) (w 0x1ac321889a809f 0xa202bc0cd01ea 0x15c246854d00d6 0x24016803b009e)) (q (w 0xec16d81bc8053 0xa401688510012 0x2daa014c02910a6 0x32ac01dc171125a) (w 0xec4d2404f8f5e 0x308402781271a0a 0xf423c84830c3e 0x1534035858d03c6)))) (q (q (q (w 0x4c19280df091a 0xa4010800b0012 0x24026803b805a 0x2e005820307ae) (w 0x214c3d3829f1291 0xe94035800b10a2 0xcdc05884790942 0xa4016803b037a)) (q (w 0x1f4a004c0090042 0x26b2005caf501fa 0x1ebc2f58291052a 0xa606380219152) (w 0x20e2016c0fd0b19 0x2d8201dc83b16a6 0xa1c59c403d8942 0x37c114804d89da))) (q (q (w 0x1c4cb80130536 0x201c0a0404f8012 0x15e0ae8ac111c2 0x1c4cb80df0099) (w 0x2daa026c29b0452 0x19664d802f00ae 0x24027807590a6 0x1fe08088b0809f)) (q (w 0x9d2041c04f0469 0x105c534873505ae 0x59c0b4807f0212 0x20c5b580090036) (w 0x2692027c04f0406 0x1d2041c8e116ca 0xaf2004c009009e 0xdac2eb8b5d0806))))) (q (q (q (q (w 0x34452182c1057e 0x8d408988410dc6 0x14543b08845004e 0x146c39885190e92) (w 0x342027c0130012 0x21045b580270eda 0x1ac0048013108a 0x19840278157046a)) (q (w 0x5ac192404f8256 0xc8431d84cb08f2 0x20e42d68b6b0036 0x682027c013009e) (w 0x3c384407582e2 0x26cc03a87b6801f 0x10e420940758012 0x143c042c5d70ba6))) (q (q (w 0x34c19686f100ea 0x14643a480df01b6 0x5fc114811f024e 0x166c0ec866a80eb) (w 0x25c28785d3011a 0x2fb4139801705be 0x1a940bf8075091a 0x47c09185190e92)) (q (w 0x59400040758452 0x17a421c84130dde 0xa2c2eb85d304f6 0x233c40485b70a1e) (w 0x1c94352822900ea 0x146c39885190e92 0x47c09181270012 0x13c5b58027046a)))) (q (q (q (w 0xafc3d6858280eb 0xd741508587147a 0x14543b0870d0dc2 0x166444e851b0e62) (w 0x7544cd8cb0811b 0x68c246806f0032 0x3cc046832d01b6 0x241458a87f70b32)) (q (w 0x9c093812300ea 0x145439c8b6b0036 0x1464392812b0cc2 0xf203ac009009e) (w 0x52a01ec8d30ae6 0x113c01e85eb0aba 0x1edc16c81710caa 0xb5c19288b913de))) (q (q (w 0x1bbc042850f119e 0x5ec0ed830b0002 0x182c114862303ee 0x14543a984b1046a) (w 0x228201ec5190e92 0x1d0403b408d85ba 0xb8c334835d147a 0x10c2c14077858a)) (q (w 0x3cc44e8077008a 0x1ce4386859905ba 0x55c28d87310a2a 0x3a048c12b0cc2) (w 0x4c04782b503d6 0x5fc048400f819a 0x36c06b801b004e 0xb74452408f8a9a))))))) (q (q (q (q (q (q (w 0x34c01e808d011e 0xc9406680d701b6 0x9c03a871b0a9a 0x4ac3308b6b0036) (w 0x305a01ec009009e 0x23840998171100e 0xe641bd404f8fb2 0x13e0278b4080eb)) (q (w 0xacc156809917e1 0x1f82046cb39056a 0xefc046819d00ae 0x1c4cb8b39050e) (w 0xa3202bc16702c6 0x57407f87bb1582 0x13c0b380571672 0x2dac01e801b02c6))) (q (q (w 0xf6313801b8012 0x13e11480d3025d 0x1a9402780ad0919 0x32aa027c2290a32) (w 0xa40b888e1100e 0x6c0768013009e 0x49c01e858d0012 0x11fc00b80768053)) (q (w 0x31cc0778563021e 0x1fdc44e8029064a 0x48c093803d162a 0x198428a870d023e) (w 0x4c28c86a50256 0x5e00d801305a2 0x68c24680191335 0x6628c872501b6)))) (q (q (q (w 0x5e00d80170405 0x5c014c62703c5 0x7dc0d740178036 0x188c06b817b0086) (w 0x20e2021c0150c16 0x55c021883b047a 0x15e42a6812b0cc2 0x9940fd404f8026)) (q (w 0x20ec41c804f01b2 0x10c420883d0fce 0x15343308157002a 0x15e400480130256) (w 0x80c01e80170036 0x18842fb40178036 0xf618985ff08e6 0x2daa027c48f0409))) (q (q (w 0x5e009804d002e 0x13600380a7132d 0x5e00d80170405 0x143c4d980fd0f6d) (w 0x2cc19686f1010a 0x2406f80db01a6 0x47c09381190452 0x8a428c87490192)) (q (w 0x151202bc0270037 0x55c035821503ae 0x15c047c26d0cc2 0x50c1c540578452) (w 0x20d4282835902da 0x19843c187e7107a 0x1d42c240978256 0x1bc404282c10cd6))))) (q (q (q (q (w 0x1d2406a80cf0dc2 0x47c09181270a32 0xc4253858480eb 0x85410b819103ae) (w 0xc03a848d00d6 0x3f43d28097076e 0x210408c85ad0f8e 0x2400986e30fce)) (q (w 0xd2c22d85ec8007 0x2dc42b484330732 0x44433585850ae2 0x3ec0eb819f07b2) (w 0x542828215042e 0x15340ab8ab500d6 0x146433087250006 0x20f437187830256))) (q (q (w 0x2400980571082 0x31a001c017004e 0x4c11a802d805a 0x27fc34b81f08063) (w 0x67c138828705f6 0x12340358215042e 0xc400485190d4a 0x15e00b8003024e)) (q (w 0xbec56e8617135d 0x170416b88fb166a 0x85c0eb80550b7e 0x55c192806b042a) (w 0x4ac2a6866101be 0x15c03ac0090026 0x4c0154057802e 0x301407e82088057)))) (q (q (q (w 0x4c11a883905ba 0xc02b802b0a9a 0x8a400d808e8007 0x2cf4555805e8037) (w 0x15e4e2866a8057 0x1ac10b81f90429 0x198401587c71016 0x4c00d88410256)) (q (w 0x96c3f0401b8012 0x2b344ff855901d6 0x9c414382fb167a 0x1ac10b8215033e) (w 0x17e28c848d0d4a 0x2061fc808101f5 0x464093803100bd 0x8d410c403180ea))) (q (q (w 0x6c018802b0026 0x2dac01380170006 0x4c313802c8007 0x6e466982fa8037) (w 0x163407e80210c2a 0x49c004801b01da 0x80c00180170c4e 0x10c0ab401b8006)) (q (w 0x862dd826d0cc2 0x80c00d80030af2 0x4c168401b8006 0x15ba015c01b0006) (w 0x187423982fb088e 0xb6009801d0372 0x1b404f849301c1 0x55c01a8507002a)))))) (q (q (q (q (q (w 0x115423982e10806 0x743f384cb019a 0x4c066802d1092 0xddc2e682c8802b) (w 0xdf435a89810096 0xfac1f386750812 0x26c0aa83ed0e6e 0x2043c180150996)) (q (w 0x189c41c8025076e 0x3b400b85790b66 0xac00d883d0006 0x30e200ac0090026) (w 0x43441a813b0046 0xbd426e82610bca 0xbec07e87c713c2 0x4c2568acd0f06))) (q (q (w 0x8e00980cd180a 0xc9401186270075 0x3b400b801d002a 0x4c004801b0006) (w 0x2dac00182030056 0xc01483d68007 0x4c010883a802b 0x5400183d70af2)) (q (w 0xc1eb401596d6 0xada001c0150406 0xbfc5128aab0402 0x57400480131672) (w 0x6e001801596d6 0x20458286250f55 0x50402883fb0562 0x2ce404680ed144a)))) (q (q (q (w 0x1c4cb80df02ba 0x2dac00ec0130536 0x5c00481670036 0x2040e9401b8006) (w 0x6e4608815f0016 0x37c59c801d01da 0x4c14d8007132e 0x6c1eb8b6b115e)) (q (w 0xe00b80090006 0x4a41e2834906cd 0x7940d98183147a 0x1c344298855109a) (w 0x217409586e90a2a 0x35c06d82e302a2 0x216c34380471062 0xd2c195400b8fd6))) (q (q (w 0x216c42c808b16e2 0x6241a28584802f 0x175c042811d096e 0xedc00b826b0ba6) (w 0xc3c37786d50016 0x37c06d80d70002 0x20c442c87eb10aa 0x11c28c87490e4a)) (q (w 0x1a62000c85b0d0e 0x2c8c0e381f50aaa 0x216c42a80bb01a2 0x4ac37485150e72) (w 0xe840d9884d10ba 0x60c51e85fb0876 0x1c34429884d03ca 0x217428d87310a2a))))) (q (q (q (q (w 0xc42c885b0d0e 0xd2c1b3400b8012 0x4a40458b710e82 0x8ac0cf83ad05c6) (w 0x215425880c9042e 0x1c9428a870d0fd6 0x1ac34380470a32 0x216442d848d01c6)) (q (w 0x2fac1d64017876e 0xedc00b8851010e 0x424680e30016 0x21643f58687008e) (w 0x1c3442d88531062 0x217400480130a2a 0x3cc12440018006 0x3c2cc875710c2))) (q (q (w 0x214c004885910aa 0x34c3d380df064a 0xc42880131062 0x53c48a80590726) (w 0x126c0b8812505c6 0xc943d388510b1a 0x36c069823501ae 0x20c43f580cd01be)) (q (w 0x145439c885b10a6 0x4001885d0026 0xa6411a88508017 0x1fac42a884d0c96) (w 0x1ba433085150e1a 0xc42007c85d0256 0x3cc1d683e50032 0x2fac3af87570996)))) (q (q (q (w 0x1d8439c870d0b32 0x8d442880870a2a 0x1234020800f076e 0x1fac42a80010016) (w 0x214c009883110b2 0xc42e885b0012 0xc1433e88608003 0x10ec1d0835f03d6)) (q (w 0x13f451e80730f0a 0x1fac42a884d0306 0x1454386885b10a6 0x55c42e851b0e62) (w 0x34c3d3812b0cc2 0x4c41880010a9a 0x2e00180090d0e 0x2df4045831b01c9))) (q (q (w 0xc942a680cd0016 0x55c03588310e36 0xc09586610002 0x242005c0090026) (w 0x35c192800b046a 0x42a6871b01b6 0x214c41888590fd6 0x4c095866110b6)) (q (w 0x6001885d0012 0x36c06b83c90655 0x91c051400b81be 0x60008b6a801f) (w 0x1e140f5804d10c1 0x21740008169005e 0x20c442c87eb10aa 0x2400188530026)))))))) (q (q (q (q (q (q (q (w 0x14e418d81988003 0x170c02c854f074e 0x5e08889150b8a 0x6e11a80a110a1) (w 0x5c088819f0545 0xc943d382350936 0x33406f80d30036 0x1c94429883110b2)) (q (w 0x2400980030a32 0x9c200bc00116d6 0x1e140cf806f001e 0x1ac020805f042e) (w 0x123411a80c90272 0x20c45b580170a9a 0x4c00185190d4a 0xf64491400f8002))) (q (q (w 0x12c17140178546 0x161c335857f06ce 0x17142e083d90b2e 0x22c5b8834b0a9e) (w 0x3f43e48017033e 0x34c06b87a716d6 0x21643f5885501b6 0x1c9442d88531062)) (q (w 0x4c28d87310a32 0x2400786870002 0x15c5b840178006 0x85c10a819f03ae) (w 0x5c246806b16d6 0x1c9442d8859001e 0x400480030a32 0x3e1018001802a)))) (q (q (q (w 0x1c94027800b1335 0x15842b640158a32 0x5e250803d0c4e 0x218400a81251a35) (w 0x21643f583b7002e 0x2174004800f10a6 0x1e9c06f8325019a 0xc009883101a6)) (q (w 0xb8c18f401b8002 0xd6414c843b0092 0x21340c18a3d12ee 0x1fac42a81510036) (w 0x42bc885310b2 0x198428a870d10ba 0x36c004812b0dd2 0x4c001883101ae))) (q (q (w 0x1e14041827c8037 0xc6c0368045070e 0x5c430899b002a 0x214c42c87eb076e) (w 0x1c94382885d001e 0x37c19280cd0a32 0x3b441880d30f4e 0x55c035800116d6)) (q (w 0xc09586610036 0x218200ac0090026 0x1e1417181eb04de 0x5442684fd00e6) (w 0x1fac42a801b02ae 0x198428a870d10a6 0x1e9c06b80db0256 0xc009883101a6))))) (q (q (q (q (w 0x21842f58608802b 0x14543a9800f002e 0x37c19280cd0012 0x9a400080d30f4e) (w 0x4c0018831002a 0x55c0248976802f 0xd641bf401b80e6 0x1c340a8829912ee)) (q (w 0x1984374801b0a2a 0x314c0ab401d8256 0x6c16286df003a 0x67c00b884d0306) (w 0x36c06b8b6b002a 0x214c41887eb10aa 0x198442e80010af2 0x4c001812b0dd2))) (q (q (w 0x7ac00c8860802b 0x1fac5f58785075a 0x21c386885310b2 0xedc000862710a2) (w 0x1454246854d0082 0xc418800910ba 0xf200bc0150026 0x11e41c181cb0022)) (q (w 0x21845f587570f0a 0x1e9c2598291064a 0x21645bf8271002e 0x217400788531062) (w 0x1c9435285150e1a 0x431388510a32 0x4c001848d00d6 0x265b580150012)))) (q (q (q (w 0x21340c182991a35 0x215400a854d0012 0x217400088530fd6 0x1ba433085150e1a) (w 0x214c03280030256 0x189c0d240098006 0x161c3138a16801f 0x3c03580fb07b2)) (q (w 0x4004885301fa 0x34c3d3812b0cc2 0x2dac00180131062 0x2d94512819a8023) (w 0x1ac038878502ea 0x198400080fd001e 0x20c406987a70256 0xc008884d0026))) (q (q (w 0xf643af400f96d6 0x214c31380fb10a2 0xc000848d00d6 0x26004800f0026) (w 0x1e1459e862712c5 0xa1c004884d141e 0x20c410b819f04e2 0x1a9409586610002)) (q (w 0x3c246806b0a32 0x1945b580130006 0x20e2000c00310a6 0x6f447740038ebe) (w 0x2daa004cb0508f2 0x8345b5400f836a 0x564d38b6a8023 0x2daa00bc15316d5)))))) (q (q (q (q (q (w 0x2b245b5401998c2 0x860dc8b6a803b 0x2daa011c90b16d5 0x30e45b54025950e) (w 0xae0b08b6a8053 0x2daa016c07916d5 0x30bc5b54005800a 0xc61b28b6a805f)) (q (w 0x2daa01ac1e716d5 0x1c4cb403b8102 0x1062698092807b 0x270a021c289119d) (w 0x167c6474049966e 0x4ac37c807a809f 0x15e15d800080a3 0x234a02fc6290001))) (q (q (w 0xeac43f406581a2 0x452037c0d100db 0x9bc49185850776 0x202446088830086) (w 0x1454386806f108a 0x2372037c51707ee 0x1bcc335406580ca 0x89c04a4071915e)) (q (w 0x274023834480e7 0x27c40358157091a 0xa040cf801f03ea 0x143c2a880951512) (w 0x145c1fb85150e72 0x1b402b851d1236 0x1224027401f80de 0x180c202822313ce)))) (q (q (q (w 0x16dc2d082630cfa 0x211444188cf0086 0x14543b0870d003e 0x14643a4851d1236) (w 0x11e0b3808c803f 0x22c2027c62b0001 0x8e4000406d80e2 0x1d6173800080e3)) (q (w 0x203cc2ed0001 0xb4c000407b83d2 0x20e17580008103 0x8ba042c2d50001) (w 0x15c0ee408780ae 0x23613f80008117 0x2047c2cf0001 0x6b40004091825a))) (q (q (w 0x25e1748000812b 0x204cc2cd0001 0x2094000409b85de 0x28602b8344813f) (w 0x2051ca7b0001 0x2be400040a58c9e 0x2a602b836e814f 0x200bc0170001)) (q (w 0x15c4a740ad8e52 0x6600c80008163 0x2059ca2d0001 0xac00040b596da) (w 0xb601680008057 0x2002c0050001 0xc400040bb876a 0xd601a80008063))))) (q (q (q (q (w 0x202bc0570399 0x11c1eb4001939e 0x234c4ee8886817f 0xd5c279897d0902) (w 0xb2c50d80288183 0x2606880088053 0x31e15582b10329 0x17f4063800911e1)) (q (w 0xbec0eb8065050e 0x2602f8091004e 0x3264508599072d 0x1832004c08f0011) (w 0x1832065c17102e6 0xfe081803f016a 0x17c28a870d00de 0x31cc028406f80ca))) (q (q (w 0xf406084810816 0x9c032806f000e 0x17c036812b0df2 0x1e02781d70012) (w 0x212004c0730191 0x16dc4ba821f05ae 0xf5c00488a50b42 0x1d84015805f004e)) (q (w 0x1d2428e891b0a2a 0x32c17f402b8a32 0x1c3400f803e80a3 0x1c015401f8a2a) (w 0x1e5c1e94007809e 0xfe133887a8057 0x232001cb630005 0x1960408007800e)))) (q (q (q (w 0x1d5c06d84350bd9 0x5bc2e8826b0a76 0x10c2a685ef0e36 0x229442285a10b6e) (w 0x9c00488c1119e 0x145c1fb83b70226 0x246c28a8753000a 0x17c28c87490a3a)) (q (w 0x234027800700ca 0x40c04182fe8013 0x24046816302ba 0x229411f88828013) (w 0x7fc51e406d919e 0x9c00f88dd110e 0x17c03285150e1a 0x7e046804f0012))) (q (q (w 0x134450824f10fd 0x37c31b8599043a 0x1474399812b0e0a 0x4fc4414027807a) (w 0x9c40488cf114a 0x1fc10884810426 0x44c28a875300be 0x2400f829b007a)) (q (w 0xf5a003c007009e 0x1e003800980be 0x15343828a9b18e5 0x12200fc3570256) (w 0xfdc2b1806b0052 0xe8c02e40278a2e 0x21141d682e30bde 0x31cc06c80dd0fce))))))) (q (q (q (q (q (q (w 0x55438d8157008a 0x145c1fb8357003e 0x1d2429085150e1a 0x156c1c7401f8a32) (w 0xfdc1ef864b147a 0x1ba428a870d0a2e 0xfc28e87330256 0x2c2014c5150e72)) (q (w 0x27406d83ef1246 0x1e5c0ab848d0f1a 0x75c0258ab100d6 0x228c28780d11486) (w 0xfdc41c88a51142 0x17c28e87330a2e 0x24c0fb80a0808b 0x28dc0be8a5501a2))) (q (q (w 0xf9423c84730806 0x36c3af87570996 0x1d241db848d019a 0x12609281210a32) (w 0x68c51b898f04e5 0x22f41e9807706d6 0x3441ec83e9100a 0xc6c55881d70ebe)) (q (w 0x12403581511386 0x1c3428b86ab013e 0x17c28e891b0a2a 0x12602281250242) (w 0x132c2da84790179 0x12e46685990eae 0xdac1ec802b0f05 0x1b8c521875f17d6)))) (q (q (q (w 0x1c3402580491086 0x17c28e87330a2a 0x712015c49d008a 0xd7c00580498e56) (w 0xc2c18d80488017 0x123403580e31386 0x1d7c3ab834d0016 0x233c422804311aa)) (q (w 0x49401588091182 0x27c1db86070242 0x11402f851d1236 0xc12005c04505ba) (w 0x92c04383710d3a 0x290c2e8847f08f6 0x210c37183210436 0x102c0138121108a))) (q (q (w 0xd5c290801f03fa 0x27c1db80450016 0x14643a4851d0e66 0x234003804f00be) (w 0xc14347808a8017 0x2ccc26a80f303ea 0x28f400d80d10b32 0x229445088a304c6)) (q (w 0x145c1fb8877113a 0x1ba428a87390e1a 0x321c336401b8256 0xf7c03688d4803f) (w 0x1554061401f803e 0x7dc12885f10152 0x220419885b50a1e 0xa41f2887f190e))))) (q (q (q (q (w 0x1d8439c805f007e 0x1d7c28e891b0a2a 0x15a013c1250996 0x10c44188d502b2) (w 0xb740908125004e 0x145c1fb805f08aa 0x6ea013c51d0e66 0x49425c84650776)) (q (w 0x102c06f85630242 0x5ec01383570392 0x132c4fc834d003e 0x1ccc0e0801b0ebe) (w 0xfdc38686f90e0a 0x1454095851d0006 0x2c046805f0a2e 0x240038047009e))) (q (q (w 0xb453486bc8007 0xbec01b82d70106 0x1d845bd803913d2 0x17c00180310a2a) (w 0xbea003c08d009e 0x2659d8021002e 0xc018805f000e 0xd2001c05f07ae)) (q (w 0x4c001400782ba 0x2e3cb80188007 0x661ab8c05090d 0x6e3088ac50485) (w 0x55c00fc06b1561 0xbfa013c1130043 0x178400c4029811e 0xbc18d81ab03da)))) (q (q (q (w 0xa7405b809100b6 0x4442782fa8033 0xa7437c808f0032 0xc027812b00be) (w 0x660ae80288023 0x222008c0110119 0x29a4300842d018e 0xf5c047804f00a2)) (q (w 0x4409589590122 0x7b2008c01900be 0x53400cc075012e 0x4404280ad0046) (w 0x95445240298006 0x120432e85910eae 0xb600d80288057 0x34005802b07ad))) (q (q (w 0x2dc1ab802d00e2 0x8c02f829d000a 0xa4008804f0006 0x10b406589ba800b) (w 0xbfc65183d7085e 0x1c400680a51382 0x1409589590036 0x17c0148099009e)) (q (w 0x1cd400880030046 0x1604680290132 0x314019807d01e1 0xfc4088839100d2) (w 0x1ec001803b1982 0x15402780950122 0xf5c4dd85868023 0x51a014c3d9016a)))))) (q (q (q (q (q (w 0x5dc1ff8c69075e 0x9405d80110052 0x97402780550b86 0xbec2f08acb0ace) (w 0xd40ca801713d2 0x244002800319da 0x20d2008c07b053a 0x1c0084025840e)) (q (w 0x212003c00500f6 0x1c0018023002e 0x4442fc80588023 0x139c0d8845306d2) (w 0x4140298ca3020e 0x2ac07c845d0572 0x2ac417d804f0172 0xd400d80171596))) (q (q (w 0x1c00180050046 0x16046801100be 0x9c00240078102 0x460958661000e) (w 0x44c06f801f0c6d 0x44003829b007a 0xbea002c013000a 0x740ca808f055a)) (q (w 0x244001807b053a 0x2a9c0c64007800a 0x1046444011828a 0x446468bf31956) (w 0x17c00082d70106 0xc02780070046 0x4404f818e8023 0x28c3238a528023)))) (q (q (q (w 0x62c006809b010a 0xabc558401b866e 0x1400d80a7180a 0x6e00880070006) (w 0x29417f82b502ed 0x340058a8b0032 0xc00280070046 0x212005c0110036)) (q (w 0x44005807100ea 0x20c000400b800e 0x13142c883d68003 0x11e40338011828e) (w 0x26c002847300c2 0x6e07380248033 0xcfc0cf85170d56 0x191c055801906ae))) (q (q (w 0x26c04280a3043e 0xa740118001001a 0x13c003800300be 0x26a40e840018016) (w 0x11cc23c82a7001b 0x5c04280a30c8e 0xc01180011376 0x17c0958959000e)) (q (w 0x212000c04f0016 0x419f81ed012e 0x17c14e80230016 0x6a00bc0070006) (w 0xcfc0cf8017043e 0x145c00086ab06ae 0x13c001805f053a 0x18c00840018016))))) (q (q (q (w 0x2140c2805f00c2 0x46002861d08f2 0xd5c19f819f0035 0x94c28b86ab0022) (w 0x87c038825704b2 0x13c0018079010a 0x1c000805f015a 0x164400640118016)) (q (w 0x94c30e84791376 0x17c03a808504b2 0x13c00580010022 0x82000c007000a) (w 0x4089812b0cc2 0x2b43334001800e 0x12005c00f13e2 0x2c000805f017e))) (q (q (w 0x60468003000e 0x9dc05180af0029 0x2ac418a81a91602 0x2cc1128a45150a) (w 0x17c046829d0462 0x65c00440038006 0x14000805f0006 0x26)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h15 h23 h31 h55 h59 h61 h62 h79 h88 h95 h96 h97 h112 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456429 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4005,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),(R Z2063 u112 112),(R Z3013 u126 126)⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,(R (R Z1390 u95 95) u123 123),Z2229,Z3489⟩,⟨Z601,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z2450,Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,(R (R Z2722 u55 55) u61 61),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4025 u23 23) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1236,Z2100,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1425 96),Z2259,Z3572⟩,⟨(R u15 Z631 15),Z1754,(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨Z926,(R u34 Z1922 34),(R u62 Z2767 62),Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1282,(R u34 Z2137 34),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z491,Z4145,Z491,Z491⟩,Z1464,(R u125 Z2319 125),Z3604⟩,⟨Z719,(R Z1795 u97 97),Z2630,Z3831⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z281,Z4063,Z281,Z281⟩,(R u82 Z1331 82),(R Z2193 u59 59),Z3337⟩,⟨Z536,(R u62 Z1519 62),Z2351,Z3670⟩,⟨(R u15 Z779 15),(R u98 Z1838 98),Z2671,Z3873⟩,⟨Z1051,Z2020,(R u125 Z2955 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4009,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z2070,Z3085⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,Z1397,Z2235,Z3500⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2459,Z3745⟩,⟨(R u18 Z894 18),Z1893,(R u125 Z2734 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4029 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1248,(R Z2111 u97 97),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1430,(R Z2271 u112 112),Z3578⟩,⟨Z643,Z1766,(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨Z948,(R u98 Z1938 98),Z2782,Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1293 18),(R u98 Z2152 98),(R u63 Z3270 63)⟩,⟨⟨(R Z509 u66 66),Z4149,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3633⟩,⟨Z723,(R u34 Z1801 34),(R Z2643 u119 119),Z3837⟩,⟨(R u18 Z983 18),Z1985,Z2912,Z3945⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4085 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1349,Z2200,Z3385⟩,⟨Z554,(R u96 Z1528 96),(R (R Z2379 u112 112) u126 126),Z3686⟩,⟨(R u15 Z786 15),Z1850,Z2680,Z3878⟩,⟨Z1064,Z2028,Z2965,Z3984⟩⟩⟩,⟨⟨⟨⟨Z88,Z4013,Z88,Z88⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2083,(R Z3096 u59 59)⟩,⟨⟨(R Z400 u88 88),Z4118,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1404,Z2241,Z3521⟩,⟨Z617,(R u98 Z1735 98),Z2511,Z3760⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R u125 Z2744 125),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1260,(R Z2116 u97 97),(R u62 Z3195 62)⟩,⟨⟨(R u65 Z446 65),(R Z4136 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1437 96),Z2276,Z3586⟩,⟨Z653,Z1777,Z2594,Z3803⟩,⟨Z960,(R u98 Z1948 98),(R Z2804 u126 126),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1306 18),(R u98 Z2163 98),Z3319⟩,⟨⟨(R u15 Z517 15),Z4155,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u125 Z1491 125),(R u62 Z2337 62),Z3641⟩,⟨(R u15 Z735 15),(R u34 Z1813 34),Z2652,Z3854⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4095,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1366 u31 31) u59 59),(R Z2218 u111 111),Z3458⟩,⟨(R Z561 u79 79),(R u96 Z1538 96),(R u63 (R u15 Z2392 15) 63),Z3706⟩,⟨(R u96 Z815 96),Z1860,Z2691,Z3882⟩,⟨Z1074,Z2040,(R u62 Z2971 62),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4020 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1181 u95 95) u119 119),Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,(R Z1420 u32 32),Z2252,Z3546⟩,⟨(R u15 Z621 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2537 u97 97),Z3764⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R u62 Z2755 62),Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4040,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1267,(R u34 Z2125 34),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R u65 Z452 65),Z4141,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1444,(R Z2297 u61 61),Z3594⟩,⟨Z671,Z1790,(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨Z966,Z1959,(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1323 82),Z2174,Z3327⟩,⟨⟨(R u15 Z525 15),Z4160,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u62 Z1507 62),(R u62 Z2343 62),Z3654⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1828 98),Z2656,Z3863⟩,⟨Z1032,Z2011,(R u125 Z2943 125),Z3955⟩⟩,⟨⟨⟨Z329,(R Z4105 u112 112),Z329,Z329⟩,Z1375,Z2223,Z3464⟩,⟨Z594,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u63 Z2399 63),Z3722⟩,⟨(R u18 (R u1 Z833 1) 18),Z1872,Z2700,Z3886⟩,⟨(R u18 Z1083 18),Z2047,Z2989,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2064,(R Z3016 u126 126)⟩,⟨⟨Z342,Z4110,Z342,Z342⟩,(R (R Z1392 u95 95) u123 123),Z2230,Z3491⟩,⟨Z606,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z2453,Z3737⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,(R (R Z2724 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4026 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1239,Z2102,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4128,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1426 96),Z2265,Z3574⟩,⟨(R u15 Z632 15),Z1763,(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z937,(R u34 Z1924 34),(R u62 Z2768 62),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1285,(R u98 Z2145 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z492,Z4146,Z492,Z492⟩,(R (R Z1469 u31 31) u61 61),(R Z2324 u111 111),Z3613⟩,⟨Z720,(R Z1796 u97 97),Z2636,Z3832⟩,⟨(R u18 Z973 18),(R Z1982 u55 55),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨Z282,Z4079,Z282,Z282⟩,(R u82 Z1332 82),(R Z2195 u59 59),Z3339⟩,⟨Z542,(R u62 Z1520 62),Z2362,Z3680⟩,⟨(R u15 Z781 15),(R u98 Z1839 98),Z2673,Z3874⟩,⟨Z1052,Z2021,(R u125 Z2956 125),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1121 82),Z2076,(R Z3092 u59 59)⟩,⟨⟨Z363,(R Z4115 u112 112),Z363,Z363⟩,Z1398,Z2236,Z3503⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2460,Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),Z1894,(R u125 Z2735 125),Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4030 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1251,(R Z2112 u97 97),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z440 65),(R Z4133 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1432 96),(R Z2272 u112 112),Z3579⟩,⟨Z650,Z1768,(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z950,(R u98 Z1942 98),Z2783,Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1297 18),(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨⟨(R Z510 u66 66),Z4150,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1478,(R u62 Z2332 62),Z3635⟩,⟨(R u15 Z725 15),(R u34 Z1802 34),(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨(R u18 Z985 18),Z1988,Z2920,Z3947⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,Z1355,Z2205,Z3424⟩,⟨Z558,(R u96 Z1529 96),(R u63 Z2385 63),Z3688⟩,⟨Z790,Z1852,Z2681,Z3879⟩,⟨Z1065,Z2029,(R u62 Z2966 62),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4014,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1178 u88 88) u119 119),Z2086,Z3112⟩,⟨⟨(R Z402 u88 88),Z4119,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1410,Z2242,Z3524⟩,⟨Z618,(R u98 Z1736 98),Z2512,Z3761⟩,⟨(R u82 Z907 82),Z1905,(R u125 Z2746 125),Z3912⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,Z1262,Z2117,(R u62 Z3196 62)⟩,⟨⟨(R u65 Z447 65),(R Z4137 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1438 96),Z2283,Z3589⟩,⟨(R Z667 u79 79),Z1778,Z2597,Z3806⟩,⟨Z961,(R u98 Z1949 98),Z2859,Z3932⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4056 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1316 82),Z2166,Z3321⟩,⟨⟨(R u15 Z518 15),Z4156,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u125 Z1493 125),(R u62 Z2339 62),Z3642⟩,⟨(R (R u15 Z745 15) u31 31),Z1824,Z2653,Z3858⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4097,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨(R Z563 u79 79),(R u96 Z1540 96),(R u63 Z2394 63),Z3716⟩,⟨(R u96 Z817 96),Z1866,Z2696,Z3883⟩,⟨Z1076,Z2041,(R u62 Z2972 62),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4022 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z408 1),(R Z4124 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1421 96),Z2253,Z3547⟩,⟨(R u15 Z622 15),Z1746,(R Z2538 u97 97),Z3765⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),Z2757,Z3916⟩⟩,⟨⟨⟨Z194,(R Z4041 u112 112),Z194,Z194⟩,Z1273,(R u34 Z2128 34),(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,Z1447,(R Z2299 u61 61),Z3595⟩,⟨Z694,Z1791,(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨Z967,Z1962,(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1325 82),Z2179,Z3328⟩,⟨⟨(R u15 Z529 15),Z4162,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1508,Z2344,Z3661⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1829 98),Z2664,Z3864⟩,⟨Z1043,Z2013,(R u125 Z2945 125),Z3956⟩⟩,⟨⟨⟨Z330,Z4106,Z330,Z330⟩,Z1381,Z2224,Z3465⟩,⟨Z597,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R u63 (R u15 Z2401 15) 63),Z3724⟩,⟨(R u18 (R u1 Z836 1) 18),Z1874,Z2706,Z3895⟩,⟨(R u18 Z1087 18),Z2053,Z2994,(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2065,(R Z3017 u126 126)⟩,⟨⟨Z345,Z4111,Z345,Z345⟩,(R (R Z1393 u95 95) u123 123),Z2231,Z3495⟩,⟨Z608,(R u34 (R u1 Z1663 1) 34),Z2456,Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,(R (R Z2726 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1242,Z2103,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4129,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1427 96),Z2269,Z3575⟩,⟨(R u15 Z633 15),Z1764,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R Z938 u23 23),(R u98 Z1932 98),(R u62 Z2773 62),Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1286,(R u98 Z2148 98),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z504,Z4147,Z504,Z504⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3620⟩,⟨Z721,Z1799,(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,(R u82 Z1334 82),(R Z2196 u59 59),Z3341⟩,⟨Z547,(R Z1521 u32 32),Z2364,Z3683⟩,⟨(R u15 Z782 15),(R u98 Z1840 98),Z2678,Z3875⟩,⟨Z1053,Z2025,(R u125 Z2957 125),(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2077,(R Z3093 u59 59)⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,Z1402,Z2239,Z3505⟩,⟨Z615,(R u34 Z1719 34),Z2488,Z3758⟩,⟨(R u82 Z902 82),(R Z1900 u97 97),Z2736,Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4031 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1254,(R Z2114 u97 97),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R u65 Z441 65),(R Z4134 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1433 96),(R Z2274 u112 112),Z3582⟩,⟨Z651,Z1769,(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z951,(R u98 Z1943 98),Z2795,Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4053,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1299 18),(R u98 Z2157 98),Z3317⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u125 Z1480 125),Z2333,Z3637⟩,⟨(R u15 Z726 15),(R u34 Z1810 34),(R (R Z2646 u119 119) u123 123),Z3841⟩,⟨(R u82 Z998 82),Z1991,Z2922,Z3949⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4091,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1363 u31 31) u59 59),Z2211,Z3445⟩,⟨(R Z559 u79 79),Z1532,(R u63 Z2388 63),Z3697⟩,⟨Z795,Z1854,Z2682,Z3880⟩,⟨Z1071,Z2030,Z2968,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4017 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2088,Z3113⟩,⟨⟨(R Z404 u88 88),Z4120,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1414,Z2243,Z3525⟩,⟨(R u15 Z619 15),(R u98 Z1737 98),Z2513,Z3762⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R Z2749 u119 119),Z3913⟩⟩,⟨⟨⟨Z175,Z4038,Z175,Z175⟩,Z1264,(R u34 Z2119 34),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u65 Z449 65),(R Z4138 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1439 96),Z2285,Z3591⟩,⟨(R Z668 u79 79),Z1780,(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z962,(R u98 Z1950 98),Z2871,Z3933⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4057,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1319 82),Z2170,Z3323⟩,⟨⟨(R u15 Z519 15),Z4158,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1494 u95 95),(R u62 Z2341 62),Z3644⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1826 98),Z2654,Z3860⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4099,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1369,(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨(R Z564 u79 79),(R Z1551 u126 126),(R u63 Z2396 63),Z3718⟩,⟨(R u96 Z820 96),Z1867,Z2697,Z3884⟩,⟨(R u18 Z1077 18),Z2043,(R u62 Z2977 62),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4023 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1203 u23 23) u32 32),Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1423,Z2257,Z3553⟩,⟨Z628,Z1751,(R Z2539 u97 97),Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),(R u62 Z2761 62),Z3918⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4042,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1274,(R u34 Z2131 34),(R u63 Z3235 63)⟩,⟨⟨Z486,Z4143,Z486,Z486⟩,Z1452,(R Z2300 u61 61),Z3596⟩,⟨Z695,Z1792,Z2623,Z3829⟩,⟨Z970,Z1965,(R Z2884 u55 55),Z3937⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4061,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1328 82),Z2185,Z3333⟩,⟨⟨(R u15 Z530 15),Z4163,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u62 Z1509 62),(R u62 Z2345 62),Z3663⟩,⟨Z777,(R u98 Z1836 98),Z2665,Z3866⟩,⟨(R Z1044 u23 23),Z2016,Z2946,Z3957⟩⟩,⟨⟨⟨Z332,Z4107,Z332,Z332⟩,(R Z1388 u95 95),Z2226,Z3467⟩,⟨Z598,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u63 (R u15 Z2402 15) 63),Z3726⟩,⟨(R u18 (R u1 Z838 1) 18),Z1875,Z2710,Z3896⟩,⟨(R u18 Z1094 18),Z2056,Z2995,(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1119 82),Z2067,Z3071⟩,⟨⟨(R Z348 u79 79),Z4112,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1394,Z2233,Z3496⟩,⟨Z610,(R u34 (R u1 Z1666 1) 34),Z2458,Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,(R u125 Z2731 125),Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1247,Z2106,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1428,(R Z2270 u112 112),Z3577⟩,⟨(R u15 Z634 15),Z1765,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R Z940 u23 23),(R u98 Z1937 98),Z2776,Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4047,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1290 18),(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨⟨(R Z506 u66 66),Z4148,(R Z506 u66 66),(R Z506 u66 66)⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3632⟩,⟨Z722,(R u34 Z1800 34),(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),(R (R Z2911 u88 88) u128 128),Z3944⟩⟩,⟨⟨⟨Z293,Z4083,Z293,Z293⟩,Z1341,Z2198,Z3375⟩,⟨Z548,(R u96 Z1527 96),(R (R Z2378 u112 112) u126 126),Z3684⟩,⟨(R u15 Z784 15),(R u98 Z1841 98),Z2679,Z3876⟩,⟨Z1063,Z2026,(R Z2962 u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4012,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1176 u88 88) u95 95),Z2080,(R Z3094 u59 59)⟩,⟨⟨Z388,Z4117,Z388,Z388⟩,Z1403,Z2240,Z3517⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z2499,Z3759⟩,⟨(R u82 Z903 82),(R Z1901 u97 97),(R u125 Z2743 125),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1256,(R Z2115 u97 97),(R u62 Z3194 62)⟩,⟨⟨(R u65 Z443 65),(R Z4135 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1436,(R Z2275 u112 112),Z3585⟩,⟨Z652,Z1770,(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z952,(R u98 Z1944 98),(R Z2801 u126 126),Z3930⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1303 18),(R u98 Z2160 98),Z3318⟩,⟨⟨(R u15 Z513 15),Z4154,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u125 Z1482 125),(R u62 Z2335 62),Z3639⟩,⟨(R u15 Z729 15),(R u34 Z1811 34),Z2647,Z3848⟩,⟨(R u82 Z999 82),Z1997,Z2932,Z3950⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4093,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨(R Z560 u79 79),Z1534,(R u63 Z2390 63),Z3703⟩,⟨Z814,Z1855,Z2690,Z3881⟩,⟨Z1072,Z2031,Z2969,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4018 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2089,Z3117⟩,⟨⟨(R Z405 u88 88),Z4121,(R Z405 u88 88),(R Z405 u88 88)⟩,(R Z1415 u32 32),Z2247,Z3545⟩,⟨(R u15 Z620 15),(R u98 Z1739 98),Z2525,Z3763⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2753,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4039,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1265,(R u34 Z2122 34),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R u65 Z450 65),(R Z4139 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1440,Z2294,Z3593⟩,⟨(R Z670 u79 79),Z1789,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z964,Z1958,(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1322 82),Z2172,Z3325⟩,⟨⟨(R u15 Z524 15),Z4159,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1500,Z2342,Z3651⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1827 98),Z2655,Z3861⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4104,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1370,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z565,(R u96 Z1644 96),(R u63 (R u15 Z2398 15) 63),Z3719⟩,⟨(R (R Z825 u79 79) u112 112),Z1868,Z2699,Z3885⟩,⟨(R u18 Z1081 18),Z2044,(R u62 Z2978 62),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4024 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,Z2097,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1424,Z2258,Z3560⟩,⟨(R u15 Z630 15),Z1752,Z2541,Z3774⟩,⟨Z917,(R u34 Z1918 34),(R u62 Z2762 62),Z3920⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4043,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1277,(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z489,Z4144,Z489,Z489⟩,Z1455,(R Z2302 u61 61),Z3601⟩,⟨Z718,(R Z1794 u97 97),Z2624,Z3830⟩,⟨(R u18 Z971 18),Z1971,(R (R Z2906 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨Z277,Z4062,Z277,Z277⟩,(R u82 Z1329 82),(R Z2191 u59 59),Z3335⟩,⟨⟨(R u15 Z531 15),Z4165,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u62 Z1510 62),(R u62 Z2348 62),Z3665⟩,⟨(R u15 Z778 15),(R u98 Z1837 98),Z2670,Z3868⟩,⟨(R Z1046 u23 23),Z2019,Z2948,Z3958⟩⟩,⟨⟨⟨Z333,Z4108,Z333,Z333⟩,(R (R Z1389 u95 95) u123 123),Z2228,Z3488⟩,⟨Z599,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z2446,Z3733⟩,⟨(R u18 (R u1 Z840 1) 18),Z1877,(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨(R u18 Z1095 18),(R Z2059 u112 112),Z3007,Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
