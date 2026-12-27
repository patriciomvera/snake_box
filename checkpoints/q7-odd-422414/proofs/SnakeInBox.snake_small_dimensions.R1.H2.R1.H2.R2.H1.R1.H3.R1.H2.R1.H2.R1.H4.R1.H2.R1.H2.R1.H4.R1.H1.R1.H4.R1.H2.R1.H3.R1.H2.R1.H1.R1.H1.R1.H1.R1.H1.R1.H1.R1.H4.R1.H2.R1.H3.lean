import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2049254 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133053121708086) (lf 155655) (lf 155655)) (lf 15906218125) (lf 44535523139655) (lf 139104127525053)) (node (node (lf 5301723143) (lf 131956831289446) (lf 5301723143) (lf 5301723143)) (lf 102816485367955) (lf 1810525) (lf 3440961)) (node (lf 6107389979) (lf 1116998273120764072) (lf 1080992019110232232) (lf 3424627)) (node (lf 100616656707719) (lf 11953940565911115726914) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 12885540928) (lf 10134560903) (lf 10134560903)) (lf 96768768688270) (lf 14027399313) (lf 3326211)) (node (lf 936845489248256140) (lf 7852204085) (lf 14765719760) (lf 3457359)) (node (lf 990895282651873420) (lf 103366643761306) (lf 129207784521898) (lf 3359103)) (node (lf 7046832169) (lf 5436416071) (lf 68727597867061) (lf 12482723875))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 97318524526737) (lf 14564368595) (lf 3195173)) (node (lf 14161436819) (lf 1396146674501828630) (lf 1612345848116297798) (lf 3178845)) (node (lf 4362313745) (lf 103916399665309) (lf 139104396091565) (lf 9664315408)) (node (lf 58827026554891) (lf 8560262142083443769480) (lf 1135043461982617780) (lf 16107044899))) (node (node (node (lf 86321394720907) (lf 16643981398) (lf 86321394720907) (lf 86321394720907)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 3309875)) (node (lf 5838921751) (lf 31339772715033) (lf 66527500755017) (lf 3342697)) (node (lf 1417385) (lf 1581121) (lf 132507057856721) (lf 12885426200)) (node (lf 8633913991695749628042) (lf 6241755211) (lf 136905574121656) (lf 126455514972206)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 26941189316623) (lf 1504246261309063182) (lf 139104060407996)) (node (node (lf 79174434898054) (lf 131957099724906) (lf 79174434898054) (lf 79174434898054)) (lf 133603213631667) (lf 12839492372788570325020) (lf 3178821)) (node (lf 102814874558603) (lf 33539064422427) (lf 59930565173291) (lf 3178869)) (node (lf 127005875364007) (lf 14228750536) (lf 133605898215603) (lf 10469720092))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 35737416622125) (lf 1728595) (lf 3514795)) (node (lf 1812127763) (lf 16443154611) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 221199) (lf 35738222026797) (lf 62129722712109) (lf 3473791)) (node (lf 15637749927) (lf 7047094345) (lf 136905641320661) (lf 1335363))) (node (node (node (lf 5033517067) (lf 15435874382) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 14832836821) (lf 3211559)) (node (lf 98966516703378) (lf 101717107957911) (lf 128108608643271) (lf 3162467)) (node (lf 319523) (lf 139100906021021) (lf 1080994218401956012) (lf 126453501706256)) (node (lf 96218878664843) (lf 58829979623499) (lf 66528305946681) (lf 16643981347))) (node (node (node (lf 112710479126669) (lf 15704342618) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 66526426882121) (lf 3473719)) (node (lf 3825410071) (lf 66524816023593) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 1368103) (lf 4362543153) (lf 132506990739664) (lf 737304)) (node (lf 4094042157) (lf 7315628109) (lf 70926889558125) (lf 136351119769646)))) (node (node (node (node (lf 89070240874630) (lf 12483076154) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899384334) (lf 62127843434573) (lf 8658067521)) (node (node (lf 1187857) (lf 133057014022256) (lf 1187857) (lf 1187857)) (lf 8929061901273753084066) (lf 14832738461) (lf 3342661)) (node (lf 102264984453258) (lf 1414163272302936090) (lf 1630361895557480490) (lf 3375481)) (node (lf 8486322024707362447522) (lf 56630687948871) (lf 133605831098546) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 63227757748243) (lf 3244301)) (node (lf 10403094675) (lf 12685058197) (lf 133056343859362) (lf 3490135)) (node (lf 237593) (lf 68723570860077) (lf 110016824881924623227781164) (lf 85771570872336)) (node (lf 12416524425) (lf 15638012103) (lf 134706483601589) (lf 1335382))) (node (node (node (lf 13624254603) (lf 16643981390) (lf 13624254603) (lf 13624254603)) (lf 106114751766673) (lf 16443416725) (lf 3309867)) (node (lf 3691192343) (lf 828762948696850582) (lf 127558852821158) (lf 3408231)) (node (lf 1368227) (lf 139101174472877) (lf 62129722695761) (lf 136349106503696)) (node (lf 129204227498123) (lf 99740291179273090748661770) (lf 13872528070710125199416) (lf 100067235512366))) (node (node (node (lf 1171471) (lf 16912449626) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 16711885001) (lf 3391803)) (node (lf 3959660571) (lf 136901614297269) (lf 136904835915977) (lf 3342701)) (node (lf 56628540203047) (lf 106115490054320) (lf 1085497268139327664) (lf 16107044888)) (node (lf 12684992683) (lf 15906480331) (lf 68726792364093) (lf 12214362166)))) (node (node (node (node (lf 2617434119) (lf 133053390143546) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 16174948557) (lf 3162371)) (node (node (lf 114910844559501) (lf 138554706460786) (lf 114910844559501) (lf 114910844559501)) (lf 3825639475) (lf 1135028616360984732) (lf 3490125)) (node (lf 121508719730829) (lf 103916399583387) (lf 129758144512202) (lf 3219847)) (node (lf 3288670247) (lf 15436677319) (lf 66528306159669) (lf 11677319203))) (node (node (node (lf 110510650499207) (lf 737347) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446957) (lf 7852433491) (lf 3490079)) (node (lf 12013723795) (lf 31339772796967) (lf 893029) (lf 3440987)) (node (lf 532505) (lf 106115557187765) (lf 139104127639757) (lf 100065222246416)) (node (lf 32438747504683) (lf 14027399305) (lf 139104664330421) (lf 15435874339))) (node (node (node (lf 11476885643) (lf 15435874390) (lf 11476885643) (lf 11476885643)) (lf 132504104607913) (lf 47834326425623) (lf 3457327)) (node (lf 3691175955) (lf 31339772813337) (lf 1908841) (lf 3539303)) (node (lf 10773348927599370633250) (lf 7084401006900703232156) (lf 13577380161132188991568) (lf 1335320)) (node (lf 129205167022219) (lf 13691871370) (lf 136905641238713) (lf 11677581358))) (node (node (node (lf 43433863553039) (lf 16241279077) (lf 43433863553039) (lf 43433863553039)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3522875)) (node (lf 3959644179) (lf 136902151184565) (lf 136905372803241) (lf 3482023)) (node (lf 88859811120682653817520134) (lf 581699) (lf 63228563054643) (lf 10469269532)) (node (lf 11879686285) (lf 14027432077) (lf 14020102025498287898684) (lf 12214640694))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136351656640566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 44535523106831) (lf 139104597410012)) (node (node (lf 5301985295) (lf 133056342933606) (lf 5301985295) (lf 5301985295)) (lf 133603213615283) (lf 68725718605909) (lf 3473729)) (node (lf 50031738707987) (lf 1531963) (lf 1117020816129196200) (lf 3473779)) (node (lf 127005875314855) (lf 1679561) (lf 134706483716307) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 12885606464) (lf 11208302727) (lf 11208302727)) (lf 96768768655502) (lf 132505178546321) (lf 3350935)) (node (lf 936845489248256136) (lf 12416622771) (lf 1859683) (lf 3490127)) (node (lf 8117414155484147122316) (lf 102816283967642) (lf 1941613) (lf 3383707)) (node (lf 11879653543) (lf 5973286983) (lf 112434676543674628493180980) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 704590) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 14832804051) (lf 3227941)) (node (lf 7748434236364146507923) (lf 1396146674501730326) (lf 1612345848116297766) (lf 3244381)) (node (lf 4362280977) (lf 139100906021045) (lf 132507057627309) (lf 9664380944)) (node (lf 90067113590792198824411146) (lf 1663051) (lf 2039929) (lf 16107462768))) (node (node (node (lf 95117487743115) (lf 16912449622) (lf 95117487743115) (lf 95117487743115)) (lf 8855301943827497320592) (lf 1777753) (lf 3359031)) (node (lf 10134634630) (lf 66524279136297) (lf 66527500754985) (lf 3359083)) (node (lf 1482921) (lf 35738222010417) (lf 132507057856689) (lf 548888)) (node (lf 1417261) (lf 7315497035) (lf 136905573990584) (lf 128654538260526)))) (node (node (node (node (lf 1204363) (lf 12482887738) (lf 1204363) (lf 1204363)) (lf 25841409253391) (lf 1504246261309030414) (lf 3129472)) (node (node (lf 95667176464522) (lf 133056611369066) (lf 95667176464522) (lf 95667176464522)) (lf 133602945163411) (lf 16980353237) (lf 3227973)) (node (lf 85772310036618) (lf 32439015923739) (lf 1630362445917470794) (lf 3277173)) (node (lf 127005338427527) (lf 1630279) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 13355835527) (lf 128655746220096) (lf 13355835527) (lf 13355835527)) (lf 62125695688749) (lf 50033618231379) (lf 3547567)) (node (lf 3422740499) (lf 12685090997) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 188431) (lf 35738222026781) (lf 68726792478797) (lf 3506559)) (node (lf 12416589993) (lf 7047159881) (lf 136905641320629) (lf 639011))) (node (node (node (lf 9597722763) (lf 15704342606) (lf 9597722763) (lf 9597722763)) (lf 106114751783057) (lf 16443449557) (lf 3309863)) (node (lf 116560313360530) (lf 100617327796375) (lf 128108608643239) (lf 3309923)) (node (lf 352291) (lf 106115557138589) (lf 1135037413930401964) (lf 128652524994576)) (node (lf 129204361732267) (lf 58829979639883) (lf 70926621024345) (lf 16644333688))) (node (node (node (lf 112711552966797) (lf 16107044954) (lf 112711552966797) (lf 112711552966797)) (lf 32439284441139) (lf 48934106505241) (lf 3506487)) (node (lf 5972893719) (lf 66524816023577) (lf 136905372803303) (lf 3506539)) (node (lf 30239724216359) (lf 11806492703664571351088) (lf 132506990739632) (lf 827416)) (node (lf 7315267629) (lf 100344827939109294114947084) (lf 70926889492573) (lf 138550143057966)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 62127843434569) (lf 8658034801)) (node (node (lf 114908697059469) (lf 136355548954736) (lf 114908697059469) (lf 114908697059469)) (lf 8929043885775664726162) (lf 16980353181) (lf 3162439)) (node (lf 1286173) (lf 1414162721943142426) (lf 130307900334283) (lf 3424633)) (node (lf 8486285992611741450374) (lf 47834057990151) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 7305658333200028598407) (lf 138551351017536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 14228807826) (lf 3408159)) (node (lf 12013707411) (lf 16443220149) (lf 133056612294818) (lf 3539287)) (node (lf 237585) (lf 68723570860061) (lf 139104396091627) (lf 9663963152)) (node (lf 15637881001) (lf 13490512009) (lf 139104933028053) (lf 737315))) (node (node (node (lf 10403045515) (lf 16912449614) (lf 10403045515) (lf 10403045515)) (lf 132504104607917) (lf 9003002018649834406036) (lf 3359023)) (node (lf 5838675991) (lf 101167352037526) (lf 1044962122311188646) (lf 3424615)) (node (lf 1400995) (lf 139101174472861) (lf 62129722695729) (lf 138548129792016)) (node (lf 102816082649227) (lf 99740291233316286277107722) (lf 13872528070710125068344) (lf 102266258800686))) (node (node (node (lf 25839664226311) (lf 15435874405) (lf 25839664226311) (lf 25839664226311)) (lf 63225610002451) (lf 136354006204616) (lf 3440955)) (node (lf 6107144219) (lf 106115288719529) (lf 136904835915945) (lf 3285391)) (node (lf 56628003266567) (lf 12953551032) (lf 1990771) (lf 16241279000)) (node (lf 11611234445) (lf 13758980237) (lf 14020102025498824900700) (lf 12214452278)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 96218744414351) (lf 14027432081) (lf 3187075)) (node (node (lf 792713258540826760) (lf 138555109113976) (lf 792713258540826760) (lf 792713258540826760)) (lf 4094074931) (lf 1810649) (lf 3359055)) (node (lf 846763051944411276) (lf 102816351084699) (lf 129758144512170) (lf 3375485)) (node (lf 3825541159) (lf 13423403142) (lf 68727329415253) (lf 11678277678))) (node (node (node (lf 110512261177481) (lf 15704342595) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 6241853525) (lf 3522847)) (node (lf 14161207443) (lf 31339772796951) (lf 958565) (lf 3473755)) (node (lf 532497) (lf 106115557187757) (lf 139104127639725) (lf 102264245534736)) (node (lf 58827026571307) (lf 15638143177) (lf 1135043461982863540) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 15704342614) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 1540279456911474758) (lf 3506479)) (node (lf 5838659603) (lf 66524279136309) (lf 66528037642343) (lf 3178857)) (node (lf 1384611) (lf 9298023808194401697964) (lf 13577380161132188991536) (lf 11677319192)) (node (lf 6862972516324592599178) (lf 15705137290) (lf 136905641107641) (lf 11677646894))) (node (node (node (lf 3154239499) (lf 16643981413) (lf 3154239499) (lf 3154239499)) (lf 102816619602099) (lf 1558296054712647706) (lf 3309885)) (node (lf 6107127827) (lf 136902151184553) (lf 132506789159081) (lf 3539313)) (node (lf 100617059377319) (lf 614467) (lf 1666395641519816786) (lf 10940022812)) (node (lf 15906250925) (lf 15906611405) (lf 139104664527069) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 43435743043599) (lf 139104597409980)) (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 133602810945683) (lf 68725718605901) (lf 3522881)) (node (lf 50031738707979) (lf 33539064487979) (lf 1117024664621220008) (lf 3506547)) (node (lf 127004935774343) (lf 1745097) (lf 134706483716275) (lf 10469621788))) (node (node (node (lf 13355786375) (lf 12885639232) (lf 13355786375) (lf 13355786375)) (lf 96218677297294) (lf 16174948497) (lf 3449251)) (node (lf 936845489248239752) (lf 12685058227) (lf 63229100089443) (lf 3539279)) (node (lf 990895282651824268) (lf 1548349) (lf 68727060930667) (lf 3408255)) (node (lf 12416524455) (lf 7047028807) (lf 112434676557187076642734132) (lf 12885426211))) (node (node (node (lf 5033287691) (lf 737358) (lf 5033287691) (lf 5033287691)) (lf 106114751783081) (lf 16443416787) (lf 3309861)) (node (lf 117108525670547) (lf 1396146124410372118) (lf 1612345848116068390) (lf 3318163)) (node (lf 1297071878934036496) (lf 103916399599773) (lf 139104127393965) (lf 9664413712)) (node (lf 90068884478223274941366282) (lf 50033081294923) (lf 66528306077785) (lf 16241279011))) (node (node (node (lf 95118293049483) (lf 827482) (lf 95118293049483) (lf 95118293049483)) (lf 8855301943827497287824) (lf 66526426882133) (lf 3408183)) (node (lf 12215050386) (lf 66524279136281) (lf 66528037642313) (lf 3391851)) (node (lf 1482925) (lf 4362575929) (lf 132507057660081) (lf 639000)) (node (lf 3288703019) (lf 6241787981) (lf 136904768684216) (lf 131953073193006)))) (node (node (node (node (lf 1335435) (lf 12482953274) (lf 1335435) (lf 1335435)) (lf 1360113478899417126) (lf 1504245711217672206) (lf 8658067577)) (node (node (lf 95667176464518) (lf 136355146301546) (lf 95667176464518) (lf 95667176464518)) (lf 133603213598867) (lf 14832803997) (lf 3260741)) (node (lf 102265051635858) (lf 1414163272303001642) (lf 1630362445917470762) (lf 3342709)) (node (lf 127005875298439) (lf 47834058006599) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 63228026216531) (lf 3383707)) (node (lf 3422773267) (lf 12416622741) (lf 133606435250403) (lf 3424599)) (node (lf 1812127759) (lf 68723839311931) (lf 68727060930637) (lf 3539327)) (node (lf 11879653513) (lf 14027399367) (lf 139104664576213) (lf 1335374))) (node (node (node (lf 10403029131) (lf 16107044942) (lf 10403029131) (lf 10403029131)) (lf 132504104607919) (lf 16443482325) (lf 3326247)) (node (lf 1237015) (lf 101167352135846) (lf 128108608413863) (lf 3342691)) (node (lf 417827) (lf 139101174472885) (lf 1135039063399170220) (lf 131951059927056)) (node (lf 102815948431499) (lf 50033081278475) (lf 66527500640313) (lf 16912449571))) (node (node (node (lf 918828891648401546) (lf 16241279066) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 66526426882073) (lf 3522871)) (node (lf 5973155865) (lf 66524279021593) (lf 132506789404873) (lf 3539307)) (node (lf 56628540153895) (lf 106115557171377) (lf 132506990543024) (lf 15435874328)) (node (lf 7315365933) (lf 14027432139) (lf 68727329366109) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 62127843434513) (lf 8658034753)) (node (node (lf 114910844559503) (lf 138554572243056) (lf 114910844559503) (lf 114910844559503)) (lf 8929061900174174208146) (lf 139103053717661) (lf 3162443)) (node (lf 6241624093) (lf 103916399648939) (lf 130307900334251) (lf 3449251)) (node (lf 8486322021408760414342) (lf 56630687883271) (lf 68727597867123) (lf 136349911810076))) (node (node (node (lf 13745036271623) (lf 639043) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446959) (lf 16242073746) (lf 3440927)) (node (lf 14161191059) (lf 16443154581) (lf 827491) (lf 3359067)) (node (lf 532509) (lf 68723839311925) (lf 132507057873101) (lf 10939924496)) (node (lf 15637749897) (lf 14564335817) (lf 139104933028021) (lf 1335386))) (node (node (node (lf 11476787339) (lf 737366) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 48934106587207) (lf 3408175)) (node (lf 47830433718279) (lf 100617260679318) (lf 127558852591782) (lf 3457383)) (node (lf 1466531) (lf 139100905971869) (lf 62129722499121) (lf 10469212184)) (node (lf 129205167055019) (lf 129206375243915) (lf 13872528070709319761976) (lf 105564793733166))) (node (node (node (lf 3154255887) (lf 15704342629) (lf 3154255887) (lf 3154255887)) (lf 63225878437907) (lf 51133398212635) (lf 3473723)) (node (lf 32437539397643) (lf 136902151184567) (lf 128108608430249) (lf 3375473)) (node (lf 56628540137479) (lf 12953551024) (lf 64329148555347) (lf 16643981336)) (node (lf 15906218155) (lf 14832771277) (lf 14020102025498824900668) (lf 12214517814)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138550948364346) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 792729753094504590) (lf 132505178579089) (lf 3227907)) (node (lf 936828446616682632) (lf 7852171315) (lf 1810641) (lf 3408207)) (node (lf 990878240020267148) (lf 103366643826858) (lf 129758144315562) (lf 3391869)) (node (lf 7046766631) (lf 15436669062) (lf 68727329415221) (lf 12214255651))) (node (node (node (lf 109962438189190) (lf 16107044931) (lf 109962438189190) (lf 109962438189190)) (lf 62126769446929) (lf 7852466261) (lf 3326241)) (node (lf 12013756563) (lf 30239992635415) (lf 1892455) (lf 3490139)) (node (lf 1946361873) (lf 106115557187741) (lf 130307900154029) (lf 105562780467216)) (node (lf 32438747488267) (lf 14564270217) (lf 1117027414004367540) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 16107044950) (lf 13624500363) (lf 13624500363)) (lf 132504104607889) (lf 1540279456911474710) (lf 3522863)) (node (lf 3691175943) (lf 35737953558553) (lf 62129454243913) (lf 3228009)) (node (lf 1417379) (lf 9298010295745849426076) (lf 13577380161132188794928) (lf 12214255640)) (node (lf 8633859947400709554314) (lf 1679437) (lf 136904835801273) (lf 11677679662))) (node (node (node (lf 5301723147) (lf 16912449637) (lf 5301723147) (lf 5301723147)) (lf 100617462112403) (lf 1558296054712582170) (lf 3350935)) (node (lf 3959644171) (lf 864792845495992488) (lf 136904835670185) (lf 3359091)) (node (lf 96218610196615) (lf 680003) (lf 1666395641519816754) (lf 95667980976156)) (node (lf 12684992653) (lf 15906480269) (lf 139104664527037) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 1504246261309063238) (lf 139104597278908)) (node (node (lf 96216999387271) (lf 138553901154406) (lf 96216999387271) (lf 96216999387271)) (lf 102816619585683) (lf 68725718605853) (lf 3547567)) (node (lf 102814874558611) (lf 33539064487963) (lf 1925227) (lf 3539315)) (node (lf 100617059360903) (lf 1745101) (lf 134706483585203) (lf 10469687324))) (node (node (node (lf 10134610055) (lf 12885729344) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 1080978823225868432) (lf 3482023)) (node (lf 1204243) (lf 12148170901) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 221207) (lf 35738222026805) (lf 62129722712141) (lf 3441023)) (node (lf 11342766217) (lf 5973352521) (lf 139104933028083) (lf 12886237248))) (node (node (node (lf 5033385995) (lf 827470) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 14295916693) (lf 3326245)) (node (lf 117110136283283) (lf 101717107957927) (lf 1612345298024710182) (lf 3514795)) (node (lf 1335331) (lf 139100906021037) (lf 1135039063399416012) (lf 9664503824)) (node (lf 102816082665643) (lf 58829174317131) (lf 66528306077753) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 15435874394) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827363070096) (lf 48934106603545) (lf 3424567)) (node (lf 12215050374) (lf 66524816023605) (lf 66528037642281) (lf 3441003)) (node (lf 98967590600866) (lf 4362575921) (lf 132506789224625) (lf 704536)) (node (lf 7315234859) (lf 7315529805) (lf 2072701) (lf 133052584837166)))) (node (node (node (node (lf 1335443) (lf 12482986042) (lf 1335443) (lf 1335443)) (lf 1360113478899417102) (lf 1712209) (lf 8658067569)) (node (node (lf 95667109314694) (lf 138554169589866) (lf 95667109314694) (lf 95667109314694)) (lf 6863008549520194945170) (lf 16980353229) (lf 3293509)) (node (lf 102265051635850) (lf 1414163272303001626) (lf 1630362445917274154) (lf 3252619)) (node (lf 6715398561535624495238) (lf 56630687899719) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 133053792796736) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 50033618214931) (lf 3522823)) (node (lf 10134659219) (lf 16443187381) (lf 128658297348258) (lf 3473751)) (node (lf 157231907782670) (lf 68723570860085) (lf 68727060930605) (lf 9663873040)) (node (lf 15637815465) (lf 14564270279) (lf 139104664576181) (lf 704547))) (node (node (node (lf 11476770955) (lf 16241279054) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 14832803989) (lf 3244331)) (node (lf 30238247673875) (lf 101167352135830) (lf 127558852821190) (lf 3359079)) (node (lf 811043) (lf 106115557073053) (lf 1974385) (lf 133050571571216)) (node (lf 129205167038635) (lf 58829979607051) (lf 13872528070710125199448) (lf 16912769148))) (node (node (node (lf 918828892453707914) (lf 16643981402) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284424723) (lf 16711885013) (lf 3359035)) (node (lf 1269787) (lf 106115288719541) (lf 132506789404841) (lf 3244397)) (node (lf 30239724199943) (lf 106115490054320) (lf 132506722107568) (lf 15704342552)) (node (lf 11879686315) (lf 14832738507) (lf 68727329366077) (lf 105565330604086)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 12396576851988690042896) (lf 8657969217)) (node (node (lf 114908697043081) (lf 136355683172466) (lf 114908697043081) (lf 114908697043081)) (lf 1482805) (lf 139103053652125) (lf 3342667)) (node (lf 103914386186381) (lf 103916399648923) (lf 130307900137643) (lf 3187075)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 66528306159701) (lf 138548935098396))) (node (node (node (lf 92918464454791) (lf 704579) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688721) (lf 1744981) (lf 3473695)) (node (lf 10403111059) (lf 1499191) (lf 860261) (lf 3391835)) (node (lf 204817) (lf 95509714830349899516968988) (lf 132507057873069) (lf 95667175669776)) (node (lf 1400875) (lf 15638077641) (lf 136905641074869) (lf 1335397))) (node (node (node (lf 13624270987) (lf 827478) (lf 13624270987) (lf 13624270987)) (lf 106114751733905) (lf 48934106587159) (lf 3440943)) (node (lf 47832447000599) (lf 1515577) (lf 127008761233574) (lf 3506535)) (node (lf 1859747) (lf 139100905906333) (lf 70926083956785) (lf 286744)) (node (lf 129204361715851) (lf 15705145547) (lf 136905641238745) (lf 11677491246))) (node (node (node (lf 5301739535) (lf 16107044965) (lf 5301739535) (lf 5301739535)) (lf 92484965266054652776169490) (lf 50033349713947) (lf 3506491)) (node (lf 50031738724379) (lf 136901614297257) (lf 136905372803273) (lf 3457393)) (node (lf 88858040197222780681601030) (lf 12953518256) (lf 64329148424243) (lf 16912449560)) (node (lf 12685025453) (lf 15906513101) (lf 14020102025498824769596) (lf 12214550582)))) (node (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (lf 96768768688294) (lf 16174948553) (lf 3293443)) (node (lf 7674638247921714299016) (lf 4094107701) (lf 1777873) (lf 3440975)) (node (lf 990895282651873428) (lf 103366643826842) (lf 1062978719843958954) (lf 3416479)) (node (lf 3825606697) (lf 1646665) (lf 68727597867093) (lf 12215148598))) (node (node (node (lf 109962438246537) (lf 16241279043) (lf 109962438246537) (lf 109962438246537)) (lf 106114751783085) (lf 7852499029) (lf 3178789)) (node (lf 14161240211) (lf 1396146674501828646) (lf 56631493189671) (lf 3539291)) (node (lf 4362313753) (lf 139101174472891) (lf 139104396091597) (lf 9664225296)) (node (lf 58827831894059) (lf 15638012041) (lf 1135041812513849524) (lf 15704809578))) (node (node (node (lf 9887652997286160605194) (lf 16241279062) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 8855301943827497320616) (lf 1540279456911376406) (lf 3162419)) (node (lf 5838659591) (lf 66524816023607) (lf 62129454243881) (lf 3309929)) (node (lf 1482915) (lf 9298023808193998979228) (lf 13577380161131920359472) (lf 12482723864)) (node (lf 8633913990596238000266) (lf 5436448843) (lf 136905574121688) (lf 11677769774))) (node (node (node (lf 3154239495) (lf 128658296356966) (lf 3154239495) (lf 3154239495)) (lf 133602945179827) (lf 1558295504352788506) (lf 3375425)) (node (lf 6107127819) (lf 1116994424628740264) (lf 1117024664621465800) (lf 3391859)) (node (lf 127005338443943) (lf 811075) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 15906349229) (lf 8707854109071898132620) (lf 139104664395965) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227611b823d0fa9 0x227439b82350e79 0x227e03a820e913b 0x195a367c7230d9d) (w 0x228e36988a18e2a 0x1a12452c7230cfd 0x3bc18f46858c56 0x1c4e38a8712914f)) (q (w 0x12b426748a98d02 0x22b639186529157 0x182a457c4db0b9d 0x174a316c62d0e42) (w 0x1c8c39048b185d6 0x130436787109167 0x19ba45ac4db115e 0x189c36a466f8e46))) (q (q (w 0xb540d282ce916f 0x22ce45987109173 0x22f645788bb8c16 0x1412329c8a50ca5) (w 0x1c8c37a48a58352 0x182c2af8721117f 0x230e315863a9183 0x832462c1d50449)) (q (w 0x22b437a48c782e2 0x232e144831c9193 0x18a4466c72b0c15 0x1be431b48cf8c72) (w 0x6fc10748d18cb2 0x554146801091a7 0x18fc38b865e91ab 0xafa13cc15904f2)))) (q (q (q (w 0x1334281465f85be 0xcb41b548d78762 0x236e15785c091b3 0x8c611884e70ab5) (w 0x147246ec0230079 0x14dc46fc22100ae 0x229a470c1cb0486 0xa8c14748a7864a)) (q (w 0x7c40fa860491c7 0x239e299856891cb 0x1342474c70f0d15 0xcf440e48eb8312) (w 0xd2440348ed9066 0x1a82476c8ed06a6 0x9641bb48ef8df2 0x23ce36386a291e3))) (q (q (w 0x189433348f58cb6 0x41c08480108c4b 0x1ad639186b491ef 0x19c247cc6290ced) (w 0x23f631988fb8e3e 0x4247cc8f90d79 0x1e9c00847b58f6a 0x1e8e3d180108f4f)) (q (w 0xdcc1bb81f706b9 0xe04311869091ff 0x1c9c30549018c8e 0x123c24583889207) (w 0x241e0fd8374920b 0x87a484c3510c12 0x189c32c490b8312 0x1a0c487c211121b))))) (q (q (q (q (w 0x43c005810c9223 0x43e3918662821b 0x1ab2331c6290cd5 0x245631a89138e2a) (w 0x245e38887230d51 0x4248cc6250c69 0x1be4394479f8f3e 0x84432cc60b0cb2)) (q (w 0x1976315865c9237 0x1a7a48ec6b30422 0x8fc1ba491f9226 0x2182491c3511243) (w 0x249641187f505be 0x1c72493c18905a9 0x18a431c49298e3e 0x24b60d481669257))) (q (q (w 0x196a497c23f02cd 0x18a631c82110c52 0xe023d8c7b102cd 0x1f3c0b349318d12) (w 0x56431186468f9f 0x4402982248c47 0xc8418e80bd058e 0x169c2f14647838e)) (q (w 0x24be122892e9267 0xcec1b881ef0639 0x17942d5892c926b 0xc72496c1510bc6) (w 0x87a49bc31f00b2 0x75428e493983aa 0x24f612683709277 0xc3c49fc8fb0cc9)))) (q (q (q (w 0x169c2c64941858a 0x2516256851a9287 0x1ada4a3c7230d35 0x252e35589498e3e) (w 0x20c24a6c4ad0b21 0x20c24a7c6110c1a 0x21624a8c6130c2e 0x1aba4a9c85d09d6)) (q (w 0x22843334955916e 0x228612983748ccf 0x183c3b8495786a2 0x55416649598eee) (w 0xa94166495b82a2 0x257e38a869e92bb 0x256c0c4895d125d 0x256e0c484d4925f))) (q (q (w 0x219a4aec1890449 0x20ba4b0c883085a 0x13124b1c825085a 0x1e6c008496589b6) (w 0x1eb63d6801092cf 0x64a4b4c5430ad1 0x914111419382a2 0x1b1c395496b82f6)) (q (w 0xed41dd856e8e57 0x25be31386f692db 0x25c602d851d0965 0x25ce0f881ff0a39) (w 0x1b8a4bac3f70a99 0x6fc18846e38e46 0x59417f49778666 0x1c54380497982c2)))))) (q (q (q (q (q (w 0x13c02a809a92f7 0x1bf639186fc92fb 0xd724bfc4db0ab1 0x1c442ea49818556) (w 0xa8c155831e9307 0x261e0f78166930b 0x7724c4c6670425 0x262e18f832303e2)) (q (w 0x18fc4c6c7170c31 0x7044c7c1590006 0x13642e841bb8376 0x264638f86fe8383) (w 0x1b4637f871f0da1 0x186630d86190005 0x77a30dc5950afd 0x1c7c32a499383de))) (q (q (w 0x1dd24cbc671132b 0x6424ccc2dd05be 0x6fc3f4419182a2 0x5c4109499b9036) (w 0x18ae3158678933b 0x146233cc5950bed 0x5c4263499f8946 0x12c60ab84b09343)) (q (w 0x1482313c6270cd1 0x146a4d1c05900b6 0x14824d2c1b70a46 0x260a4d3c05500ae) (w 0x136c2ea498389b6 0x26ae299851a9353 0x1a6a4d6c5930af9 0x22fe2af869b917e)))) (q (q (q (w 0x181a4d7c2e50ec9 0x180a4d8c593064a 0xb943b349b38a66 0x26de22585bc936b) (w 0xc3237fc9950dfd 0x1be43744995927e 0x180a4ddc6751373 0x8824dec6090566)) (q (w 0x8824dfc1f103ee 0x189c36a49c18346 0x180c15985bc8c4f 0x9c418749c38c12) (w 0x271e0df850e938b 0x6fc28789bb0621 0x1b9638f86e49377 0x15942a449c98cca))) (q (q (w 0x1c0438a86e69397 0xc32380c57b0a16 0x13b42b449cd8c56 0x2326464820e939f) (w 0x18224e8c5230ad1 0x1c5c34a49d3889a 0x27562ca88528d2b 0x262e19181531315)) (q (w 0x1d324ebc33f0c0d 0x81411a87e50466 0x276e29285f893b3 0x20ca4eec2e51061) (w 0x14942ae49df8c12 0x278e38a86d293c3 0x15a42b681af0a05 0x2796333820c8a07))))) (q (q (q (q (w 0xc024f3c4710711 0x147441549e982c2 0x27b6221838893d7 0x177c2f282af0b7d) (w 0x27c623685d293df 0x58413149f38b2a 0x1294415426384ca 0x189e31382c284cb)) (q (w 0xa8c17e49f5898a 0x178c0d9850093ef 0x6bc2f249f98bbe 0x27f64dc850e93f7) (w 0x241e4ba81ff120d 0xb5416781a50325 0x1d663ac801093ff 0x28061bb82ab06e9))) (q (q (w 0xe04001898d0d11 0x263615283728d13 0x263a501c8e3051e 0x1702502c26b04de) (w 0x1262503c5ff0566 0x42504c33f067a 0x6ac17f415b82b6 0xe22505c37506e6)) (q (w 0x13642f04a0d883e 0x28461448322941f 0x562509c33b0641 0x7dc1b949019202) (w 0xc943044a1586ee 0x28662258602942f 0xc3a50dc5a70c05 0xec1c44a1d8c56)))) (q (q (q (w 0x28861d7839a943f 0x162a511c28905a9 0x6cc2f14a25889a 0xa242c84a278bbe) (w 0x182c45985d29453 0x1c92515c5951167 0x182c23c8a2d9292 0xf141e68688945f)) (q (w 0xedc1d684d49463 0x28d6256858a9467 0x180c15581ff02cd 0x152a51bc5e3144e) (w 0x9642b54a3987f6 0x28f6292850a9477 0x1a9a51fc4eb0add 0x105e20b838111d2))) (q (q (w 0x1a9e217842b0d11 0x131c26084df02ed 0x23a6394860a89bf 0x290e36a8a418df2) (w 0x187c362864b09be 0xf341c880df0006 0x1374353846101b6 0x131c260840b002e)) (q (w 0x1be435686d30d42 0xe4439387290e2a 0x15ba00bc3c5079a 0x11bc4f344dd89b2) (w 0x279e20c8a0c89bf 0x28361e580f308f9 0x15bc2b481fb1471 0x1ba437c86ba9473))))))) (q (q (q (q (q (q (w 0x440e481668dd3 0xc72522c18b02fe 0x1d52523c2a90566 0xf2524c72f0266) (w 0x292e05280a1003e 0x15324e0c9c10449 0x68c190856f0bfa 0xaa40c7828f02c2)) (q (w 0x293e29d85c0949b 0x60c16381670bca 0x162c2c882a9149a 0xec41d6843309a2) (w 0x146c1cd8a21070a 0x14dc2824a4d895a 0x16c42d4816714a3 0x59c2f18a5094a7))) (q (q (w 0x1634220827f058e 0x6a41c48a530b16 0xaa4527816694a3 0x13c4219858b0b22) (w 0x6a40c78a51070a 0x12b43cd84cf09ae 0x146c1ea805b149a 0x2c256879b0a42)) (q (w 0x7642d8828e949b 0x12b4526858b0b22 0x163a527c00b0f36 0x198c3584a5184d2) (w 0x294252ac2c10cc7 0x19ac2e982c10b26 0x1ac439186c70e22 0xe44236845f0d52)))) (q (q (q (w 0x293c3f080d10fb6 0x1aa63e8875b05ca 0xb02528c31f0fa5 0x14cc3f54a579232) (w 0x1aa635487d894b3 0xa8c52dc53702cd 0x29762f18a2713f2 0x13642f082d70581)) (q (w 0x1b1c33586d70982 0x9a43e8845f0d62 0x297c06b875a94bf 0x297423187db0722) (w 0x16a42c5858f0946 0x297e3f087d10f36 0x184c3068a590fc9 0x297c3f486a914b3))) (q (q (w 0x11f2354ca4f0fb2 0x1a9c518840707ca 0x204234842f149f 0x297e097845f08c2) (w 0x1342530c1d91421 0x29960c18a6389de 0x16c42d681670a9a 0x12b4526858b03a2)) (q (w 0xdda533c3870f36 0x137c52e4a6984ae 0x1e6c535c5a90b1e 0x29be5338a6d870e) (w 0x13842604a718d52 0x1b1436584ab1462 0x68c0c944e18c3e 0xc270840c94e7))))) (q (q (q (q (w 0xe4406f80db0256 0x1b4c3508a5f09c3 0x1be431d86b70d5a 0x1ca4343871f0e2a) (w 0x40439687250e4e 0x29c43f487dd0c16 0x29843e987d90722 0x15cc3ef87990fae)) (q (w 0x1f6c02084370a0e 0x297e3548a670fc2 0xb3a530c35306e5 0xd7c0b382f301c6) (w 0xc742d885ad12e6 0xd7e47b82890b1e 0x1dc25084250e6d 0x117c09787e508c6))) (q (q (w 0x1b4c26084e109b6 0x18e435186b10e2a 0x182c24686c70e4e 0xd7c3ee810d119a) (w 0x1f641c88a6f0fd2 0x3bc02c85210946 0x1e643eb87db14be 0x141c2b987df0f36)) (q (w 0x1f84020800b086e 0x1fa2020c6a914ce 0x1041afca5914d6 0xe1c3cd86a914ce) (w 0x1386392860a8083 0x1aa638e86a38e3e 0x121c19281230ef9 0x1c6c47bc5f30bea)))) (q (q (q (w 0x296430587210e46 0x114422687e90fd6 0x162c2c985a90b5a 0x14402d85130fba) (w 0x137a020c5230082 0x12b42c78a5d070e 0x297e3cd85a90b16 0x1cae305872b0d61)) (q (w 0x14541914a6788be 0x293a535c8d50b22 0x118403e808108d2 0x1ab4350812f08be) (w 0x1c5437c863b0d6e 0x1c9c39486870e3e 0x384080872d0e4a 0x1f641c887dd0c16))) (q (q (w 0x1e643eb8a6b0fa6 0x4405384370fbe 0x1f6c3f087e90f36 0x17cc24286a6814f) (w 0x1c6c03e808108d2 0x1c8c097845f08c2 0x1b1c39086390d62 0x1f7407088cd0c16)) (q (w 0x16b43f587d90722 0x3bc05e858f0b26 0x1f5c3f087db014e 0x4429187df0f32) (w 0x297c3f4879b0082 0x23540fa81da814f 0xd7a31cc5910a42 0x117a1afc3870f36)))))) (q (q (q (q (q (w 0x1d6c363846d0d62 0xa2c06180cd119a 0x27fa061c79b0022 0x1f641c880c3016e) (w 0x16a422887e90fb6 0x29c3e8828b0b1e 0x18e425687e106be 0xf643cd80410022)) (q (w 0x1df2020c041070e 0x34c3ad40a78692 0x1c7438f87248187 0x18ee35485f28c73) (w 0x117a348c6910701 0x1c54356871d8186 0x1d6a527c60b0e4e 0xe445278a5f88da))) (q (q (w 0x29b43f487d90fb6 0x6145314a6b8fc2 0x13420c2c1670a9a 0x58452984cf0062) (w 0x162c2d885ad030a 0x29aa2d8c387095a 0x1e6c02085b106be 0xd7e52184c08083)) (q (w 0x290e3f285b189b6 0x294e5138a5b13f1 0x148252dc5610bbd 0x1b1c3584a6b83ea) (w 0x29b60708a668d63 0x37c537c081025d 0x182c31c85f894e3 0x29d60ec88d48c73)))) (q (q (q (w 0x29de147800b03b5 0x182c189862b0e59 0x19b6343866c94f3 0x29ee30582c10e5a) (w 0xc3a53ec0d705ca 0x1be43574a7f8666 0xb5c1bb4a8188be 0x1bde52086f69507)) (q (w 0xc743e94a858ab2 0x2a2633682c4950f 0x1792545c4df13f1 0xb40c94a8d85ee) (w 0x2a4616682cf151f 0x2a4e53684630941 0xa243e9810114f1 0x14840db8a930fa2))) (q (q (w 0x118c5274a9584d2 0x16c43f44a4f93f2 0x2a542518585149e 0x16c63f087e50c1e) (w 0x118c36aca810da9 0x5a449680cd098e 0x59c17b82cd059e 0x58c547492d8b56)) (q (w 0x236c2e082cd059e 0x2a4c3e8892d149f 0x16c42c785910946 0x1e6c3ec87db0722) (w 0x14f41fb83fb07e2 0x14e43f587e50c1e 0x1041c485350fc2 0x29d453b45b18fba))))) (q (q (q (q (w 0x133c26880310306 0xaa40b385c109e6 0x12b42c585910a42 0xfc429c853d0b62) (w 0x1063cd80410712 0x16c6192832d150d 0xe2426f844513f1 0x29d645d85d4925b)) (q (w 0x130253bca5f08b5 0x1fa42518a8189b6 0x164c23189f90b1a 0x1ab436988f708b6) (w 0x1c9c39187150e36 0x30405a860b0e42 0xff421987eb017e 0x148c1c3853907f6))) (q (q (w 0x1f743f280410852 0x1f843ed87d90722 0x2a1e0d582d291ef 0x29de3f4872b14ed) (w 0x10421488f7125a 0x1f843ed87d90722 0x1fac29c892c91ef 0x23dc52c860f0fd2)) (q (w 0xd7a47bc0410fca 0x297426c858d0946 0x4b423f492d8bbe 0x37c06d8a31081a) (w 0x1adc35686a108c2 0x1ca438f87150df2 0x29da52ec7250e4e 0x1e6c3ec8391125a)))) (q (q (q (w 0x1f6c22284410852 0x10447b85350712 0xbe4529492d8fc2 0x18443f487d50bc6) (w 0x1104222892d14b2 0x14cc29a87eb0712 0x23de020879b11ee 0xb52496c3c30a41)) (q (w 0x1792529c4d7005e 0x296627984d1034a 0x16ac1c4853d02cd 0x76c2904a77888a) (w 0x2a560c184d0951f 0x2a5e2d5827f0b19 0x11042218a370c0d 0x28de29c85a70712))) (q (q (w 0x2a661ec80050735 0x29da345c68b0701 0xe6c2c684cf09e6 0x29de25680070182) (w 0x14841ec80051499 0x10cc1c3854d03ea 0x28dc47b84ad14ee 0xe6a51bc79b0082)) (q (w 0x133c526c4d10062 0x135a54dc4d914ef 0xc42452c4cf114a 0x1a8c3384a9d8202) (w 0xc7a351c3110ce3 0xc541474a9f8566 0x6142c685210c0e 0xe1c222844307b2)))))))) (q (q (q (q (q (q (q (w 0x58c0b082d30866 0x6cc0028007005e 0x29dc1cd85050352 0x28dc45280410f36) (w 0x177a0c2c8f7095a 0xf645474a3789d6 0xe6c0c784d6951f 0x9fc1418a8f000a)) (q (w 0x12b453b84ef02ce 0x14d41c484450b1a 0x1043cd81850a6e 0xc4a020c8f7095a) (w 0x241450d41858202 0x286a47bc60f0fd6 0x1402547c7eb091e 0x1dc39b4aa18352))) (q (q (w 0x2a96065811c9547 0x15444fc85930be5 0x1c6c53684c108c6 0x1c5436987210e46) (w 0x1302553c60b0e4e 0x14641d58aa98946 0x101c04083c31462 0x12045494aab8816)) (q (w 0x1b1436584ab154e 0x103c20983810d1e 0x1184217842b1556 0x1be435686d30d42) (w 0x182c39387290e2a 0xe4428380e114da 0x2a9e231871c9527 0x1f4c555c10108f9)))) (q (q (q (w 0x2ab628c8a290786 0x13042a88017080d 0x1f5c2f98aad0946 0x1f441c887df0f32) (w 0x1adc39087230e36 0x1c5436987250e3e 0x1ca437c86a10e4e 0x2abe20784a0955b)) (q (w 0x101c1e1899f002d 0x164c5568481155e 0x1ab43508aa713f2 0x1c9c39487150df2) (w 0x1f641c88a930c16 0x15cc3ef87990fae 0x23dc3ed838907ba 0x1f743f080410fca))) (q (q (w 0x5e1c48041151e 0x29d24cfc68f0701 0x128c2c54a8f85ca 0x22bc26085931527) (w 0x1c8c38a87110da6 0x136c30987210e4e 0x164415485c08e43 0x1c8430547238b16)) (q (w 0xe441af47218c26 0x2ab645d85ce915f 0x1b1436584ab06bd 0x11a423283810d1e) (w 0x1f5c3ec83910e42 0x141c2b987df0f32 0x1fa426d861307ba 0x5c3ed87e10fca))))) (q (q (q (q (w 0x67427440178712 0x140a0cec4c1098e 0x13e40b3435f8832 0xfd415289730ad2) (w 0x286c2c7860507de 0x26342c7468f8b4e 0x94c0b385ab05f2 0x146c2d589868e43)) (q (w 0x1b4c26084a30b16 0x184430587270e2a 0x136427c87210faa 0x1f642b4856d0722) (w 0x1a3c3f584190fb6 0xe243f080410f36 0x29c3e9468f802e 0x140a053c10101e6))) (q (q (w 0x5c020868f13ce 0x1a3e36386bc802f 0x177c3ec84d9115d 0x162c251838709be) (w 0x1f843ed80170b52 0x2cc1a780c88d7b 0x59c24e845306ea 0x178c39082a30ada)) (q (w 0x18443ea84df144e 0x16a42c783870f36 0x1fac2458a1a8193 0x16a41c38a8b0192) (w 0x1c8607082c08193 0x5c02080c90d79 0x1af645e87e48193 0x1f82457ca430fc1)))) (q (q (q (w 0x1741ec46bd8d7a 0x261e28d8519117b 0xc3a45aca5f1169 0x2a043f246718ce2) (w 0x257c369498d8fc2 0x290e245860292bf 0x18343f58a5f8b5a 0x1a8403b840a9563)) (q (w 0x109437c840f0e6e 0x182c45787290a06 0x1faa37cc7e91562 0x3843e847298c06) (w 0x1f641c886f89567 0x162c25187db0fc2 0x1be602080170192 0x1f641c888b50fc9))) (q (q (w 0x290435048b58fc2 0x1dc520c40b0d43 0x140c212840f0e6e 0x261c1c884a3116a) (w 0x164c3f087e90fb2 0x1fa455887db0df2 0x3240208017070e 0x3261928370802f)) (q (w 0x1be63058a2d08f5 0x180a45ac33d063d 0xe444574a2d920a 0x2ac61c88406915f) (w 0x76a45ec3871179 0x128255ac31503e2 0x18243918a770bae 0x22f41c483ef07da)))))) (q (q (q (q (q (w 0x146402e8ab50b16 0x5c4a284ad0b22 0x15a200bc79b0082 0x3cc23d479b89d6) (w 0x182c392871f0d6e 0x1c7e16787d08d6f 0x1c96167802d0599 0x22f647b86130fd1)) (q (w 0x1474191805b07b1 0x1094551840a91ef 0xbd42f14ab7881e 0x1042c489869573) (w 0xeac2604abb802e 0x1c5435686d308b6 0xe443058a5d0e4e 0x2aec2c684a30fb2))) (q (q (w 0x1f5c1c48437088a 0x5c21487df0f32 0x1ab63ee87e10fb6 0x12ba369c1a711b9) (w 0x55414a44af82ae 0x63e0a8818e852b 0xa4a259c1570965 0x54c0ed429382aa)) (q (w 0x77e0a981de83b7 0x6520eec15303b9 0x554148419582a2 0xa3e0aa828e8523) (w 0x238a0f0c15303c1 0x54c4c9471582aa 0x23762268a068e4f 0x712471c1551569)))) (q (q (q (w 0x12ec2d141c58296 0xf4e1bd83d28b47 0x13a21e8c37b07a1 0x12ec2d244e9896e) (w 0x9de0a682768b4b 0x14c20bbc14902ed 0x52c0e145318972 0x5e60a481788387)) (q (w 0x12a21cbc379072d 0x53c25344a9829e 0x12ae0a784aa894f 0x280a118c6130461) (w 0x53413c499382aa 0x24be1b6892e84f3 0x25c2501c1531489 0x52c0dd497182ae))) (q (q (w 0x281e1bd8a308377 0x191a353c37d0d4d 0x187c001464782ba 0x188631080028c3f) (w 0x72001c61d0005 0x18fc0ac401d8c5e 0x18be32081588c3b 0x56231fc64302b1)) (q (w 0x1a341c041598c8a 0xfae34c83ea8703 0xfaa305c72d0c15 0x1a1c00e43eb8d8e) (w 0x190638b86c8803b 0x18ba321c7170d25 0x1c3c36e462f8e32 0xe38780028c8b))))) (q (q (q (q (w 0x1a2a31fc70f0c7d 0x1bcc1c046878e1e 0x187e362861e8703 0x18f2345c6c5133d) (w 0x19f4326463d8cfa 0x188633e86208c9b 0x420a8c1510021 0x55c008415f82be)) (q (w 0x51e0a3801082af 0x420a9c1530021 0x574008415582aa 0x19f63d4801082bb) (w 0x42346c7b70021 0x1f1c00846938f76 0x1b163e180108d33 0x42363c77b0021))) (q (q (w 0x1efc00846c98f96 0x4639a80108dbb 0x59a004c00902cd 0x3c0b3400d801a) (w 0x59e1bf84a8801f 0x12aa253c37f094d 0x12d40b344a986fe 0x129e25a84a682cf)) (q (w 0x235a254c4b50951 0xfdc4e544ab8352 0x1c3e30888d88de7 0x130238bc05912e1) (w 0x35c230871992aa 0x1d6c3e883910946 0x136417a87d9130e 0x1fa43ea85df0bc6)))) (q (q (q (w 0x10a4356860d0c22 0x1fac3f087db0882 0x5c1c48445145a 0xd7c4c646ad8082) (w 0x118c26c85df0fd2 0x244c4f1845b0982 0x1042c684a31206 0x1f8400b86ad0852)) (q (w 0x11a4232868a86bf 0x1f4239ac45b0e5b 0x4b420642d185a2 0x23bc3bdc47f08c2) (w 0x240c47489491226 0x14641e187a989c2 0x10a4020835f0b06 0xe1c21980c10fba))) (q (q (w 0x1f641c880170d5a 0x3a1afc7e10fb6 0x146c2c681ef0b56 0x1abc45b84c10946) (w 0xb543e880e108c2 0x15a426c81af0326 0x1f9420c856d0a06 0x3041c8835f117a)) (q (w 0x10cc3ec80070176 0x5c21480410fb6 0xd7e35683870fc2 0xabc30481f1001d) (w 0x63c16785d911b6 0xe6c2c684d70352 0x10cc00380bb0182 0x29dc1ec838707de))))))) (q (q (q (q (q (q (w 0x12b44a2851900ba 0xd7e020801706be 0x1f422c1c3cb1561 0x3dc53f46ad85ea) (w 0x8e01181928f6f 0x5523ddc0c10b19 0x10ca3dfc00d0012 0x13823ddc58b0f76)) (q (w 0xf2c51747c39292 0x1f2e1fd856c8f8f 0x1fac3f2853f1459 0x77246bc60d0c26) (w 0x2ec4ff48d980b2 0x3cc3be4971800e 0x2c05f898a931b 0x17dc453847a933f))) (q (q (w 0x138438d8949114f 0x1bdc2ae49cb8c5a 0xc26184850e8def 0x28be2e9891708b9) (w 0x1cac518c0d308b9 0x106445e87e4948b 0x247c2064a5d87ee 0x2ac629f850294ff)) (q (w 0x110c5124ab58fca 0x16342228590944b 0x160c2258aae888b 0x23a421488ef0b16) (w 0xe441e58a250f52 0x1244506877c9577 0x2af63ee87d90902 0x20435383a70e39)))) (q (q (q (w 0x1ac42c1840d00fa 0x1ea447488cd11de 0x1f7c55d838907ba 0xe441e584af0f32) (w 0x1f743f087db0fb2 0x1fa238ec35f0fc6 0x16b42d487eb0c1a 0x11fc47c830e9577)) (q (w 0xc9419f80a70fa6 0x18543f587d50c0e 0x3843564abf8c1a 0x244c30884610faa) (w 0x2adc521869f0fd6 0x128455d85e314b6 0x110455f87e91516 0x9a455d858b0852))) (q (q (w 0x12bc1c48a25088a 0x1f6c3ec83910796 0xd7c3f187dd0fc2 0x97455146ad8e3a) (w 0x15b43ea8a8b881a 0x1aec3f2861111de 0x241455e88bd0fd6 0x1f8c3ee83cb07f6)) (q (w 0x1f6c3ec839106be 0x1c743568a5d0fc2 0x184c55a8722956f 0x2a2a55ac3870b86) (w 0x175c357856f11de 0x1f943ea84a1154e 0x169c3f5860f0c22 0x12bc2c58ab50fd2))))) (q (q (q (q (w 0xd7c3f187dd0796 0x1f843ed87d90722 0x2adc38e86ad14ba 0x11844a5847e8e3b) (w 0x1f443e980e10202 0x10cc0608971133e 0x1ab41c3871d0852 0x1f643ee83cb0722)) (q (w 0xd7c3f187e10fb6 0x23343478a0c8d5b 0x70e08181c28e3b 0x15a42b781fb0a95) (w 0x267e4dc88e892e3 0x2a2e3f187e5147a 0x24c432881c30c31 0xe340f383e90d16))) (q (q (w 0x11e423f80430726 0x1024203850b0a22 0x233447789b90d1e 0x1e643eb87df11d2) (w 0x7fc2a440438796 0xfa652181c38c0e 0x128c203838b1149 0x19464668a8b11e6)) (q (w 0x1a2255ac5a9146d 0xdd255bc393071a 0x13944804abf869e 0x28343748a3c9583) (w 0x1234512877d0946 0x2a12374c3cb0902 0x19442d485df09b2 0x2abc3f187e50a4a)))) (q (q (q (w 0xe2435687e50dd2 0x1f8c3ee87d90796 0x1c743be465186be 0x1022374c481091a) (w 0x103c2128aa39546 0x2b162438a0c9587 0x23344798ac30941 0xf2c1c486510dd2)) (q (w 0xd7c3f187dd0fb2 0x142c2148a928ca3 0x13844a486e508fe 0x181c52180a70a46) (w 0x19443f589050b5a 0x1f743ec83cb0712 0x11f2328c35f0fc6 0x40418787eb0be2))) (q (q (w 0xa2429187d31486 0x252437287d10a16 0x9a42708a7d11f6 0x163c3ad87e90946) (w 0x110426f844b0b16 0x1f643ee83cb0ca2 0xd7c3f183890fb6 0x1ba63e18abc8ca3)) (q (w 0x2a6a38ec4870e39 0x28f42ac8a438946 0x1a744a386e50dea 0x106c2504a938a4a) (w 0x2a4c20480770e6e 0x194435686e9155e 0xd7c3f187d90796 0x2a6e05d84329527)))))) (q (q (q (q (q (w 0x106425086e90fc5 0xd7c3288a930fca 0x2a4e1c384728dd3 0x59c55ec6210d99) (w 0x2b263508408958f 0x1ea2565c05503b9 0x1c8c45284290716 0x1f6c2f38a8b0946)) (q (w 0x2a2a566c7e30796 0x2b3e2ee8a770946 0x4bc55384030ab9 0x18b449586b10dea) (w 0x4043ad80d3119a 0xdcc113833d0fa6 0x1df41e58acf06ee 0x1f8c3f285250e3a))) (q (q (w 0x19441c387d9159a 0x1f6c374835f0d5a 0x1c7609c87d48807 0x259a201c75b0806) (w 0x259e006800f0012 0x1cda566c4290b1d 0x2b463ad8acf826e 0x11cc51f8ad384ba)) (q (w 0x194420c83870dd2 0x1352201c6ad0806 0x4e43ad46e982d2 0x100e2018ad58faa) (w 0x2a8e207841b1545 0x123c2508a930ca1 0x1fac46688f31546 0xd7c3f183cb0806)))) (q (q (q (w 0x1df2549c6510fb2 0x1c74551c3530262 0x2a4c2d386070eb6 0x100c3f58651091e) (w 0x1f9429286388807 0x132c16646398fc6 0x13ac51c46518bc2 0x28e6099877c8e3b)) (q (w 0x1822549c6e50a15 0xb5c0644ad7867e 0x2b6629286f68193 0x2b6e39b81430eb5) (w 0x1fa2201c4030fb9 0x183c30687e5156a 0x2b76224848b0fd6 0x1fa455ac46f1569))) (q (q (w 0x2b7e307860d0fca 0x1f54551caa30eb5 0xfa455a87e90c2a 0x2aec56e860706be) (w 0x100c1c48adf0fd6 0x1c743f44abb8d5a 0x22f43f587e50c1a 0x1ab41af83fb120a)) (q (w 0xd7e2018abb14ba 0x15a41a884ef12cd 0x1f942d7853f0c12 0x184c46b87eb0faa) (w 0x2974356860d0c2a 0x1c761af84031576 0x1f542d38aa30c0d 0x100c30786170fd6))))) (q (q (q (q (w 0xd7e38e87e906be 0x1fac3088ad30fa9 0x13ac51f85690a7e 0x1c743f4835f0fca) (w 0x100c55d8a5d0d5a 0x100e29185f286bf 0x34c23d894b08b9 0x1f8a38ec42d08da)) (q (w 0x128c2918525130e 0x235e2918986917b 0x1c6c2bd85f30946 0x11ec35c86b512f6) (w 0x28be06b8a2e8d6b 0x1ada52ec2d706e5 0x1df424087db085a 0x1f9c1c487dd091a))) (q (q (w 0x2a4c34e46b786be 0x129429285830796 0x1f743ec89870fc6 0xbe417d89669527) (w 0x2a0e1138a829547 0x17dc3db857708f5 0x156434d84068f6f 0x2aee134857e8d37)) (q (w 0x272e27089cb1322 0x10b435a81010fa6 0x2b4e1af87e70b2a 0x15340fa892d0d35) (w 0x136c1c889870a46 0x1f643f287e10962 0x1b2c1c58734925b 0x15ec25184a7114a)))) (q (q (q (w 0x138446689910d62 0x1284207892d097a 0x1fac2ca8ad3090a 0x1fa435b87d70fbe) (w 0xd7c3f3842d0a0e 0x1d6c079871c8e6b 0x2b4e38e875a925b 0x181c3be8451023d)) (q (w 0x2b7607780a701e6 0x116a56fc1310eb5 0x1b0c3438469071a 0x11fc56f83c50912) (w 0x138446689490d62 0x1f5c3ef8add15a6 0x1f642f3842d086e 0x1fa435b83890e6a))) (q (q (w 0x1a1e3ed835f0fce 0x15340fa85b10be9 0x9a425189870a46 0x16c63f5857f0af6) (w 0x1484361c1f50a99 0x2b4e45287e08e6b 0x10c3d484a50716 0x1f6c3ec842d0796)) (q (w 0xe2421b84a1081e 0x12cc3f187e70d6e 0x1562343c68706be 0x542570c6030a46) (w 0x118c5224ae38052 0x1f6c2168a458eb6 0x2b9e1af87e715cb 0xb9451746878d0e))))))))) (q (q (q (q (q (q (q (q (w 0x2ba61c68a06945f 0x10945684aeb8726 0x1b7e34586de95a3 0x1adc576cad10941) (w 0x290c2e746878d0e 0x2b9c3434a438af6 0x2b9e29989868d0f 0x1aba55ecabd094d)) (q (w 0x129422d850b1372 0x2bbe21683cb0722 0x2b4e1c5839115a5 0x2b0e46688f31585) (w 0x2b4a343c6870fb9 0x14b44804af18946 0x89c2af452f8a5e 0x2bce16b85c706ee))) (q (q (w 0xddc1b981f704c1 0x1c4457985d495eb 0x2bce38885cf0dea 0x2a8a57bc9290be9) (w 0x9a42f188f7039e 0x25ec2bd85810b26 0x241c4c389030946 0x94c19d837491ef)) (q (w 0x17942b3837695f3 0x23de47b8af91546 0x9c42c98ab90fa1 0x128c4bd85810af6) (w 0x1f4c48389871206 0x10b42508ad111ee 0xd7c3f387db0fba 0xe24343846f0d6e)))) (q (q (q (w 0x49c1c6846091ef 0x17b4311847b0d22 0x15640f5823b0a5a 0x16742ef84d90abe) (w 0x25ec34785b10b26 0x233437a871b1226 0x1f7c3f2862d1206 0x10b43ec87990fae)) (q (w 0x3bc08f45b18bce 0x16c42128ada9573 0x10dc2f388f70faa 0x1f6c3ee84a1081e) (w 0x11bc35b835f0fce 0x2a122d8c3890d0e 0x1f9426c88f78a46 0x16cc4d985df0c06))) (q (q (w 0x128420785b10fd6 0xe24343846f0d6e 0x1fac29285588b63 0x11fc2678add09b2) (w 0x1a3c3f2838b0fc2 0x2b0c3d484a50dea 0xf2c021862d119a 0x10b42d887e30966)) (q (w 0x103c3ed87d90fba 0x10dc1af87e70942 0xe24343846f0d6e 0x70e0e186028087) (w 0x13ac53b45b18b66 0x1ade2c985e28d0f 0x1ede24380f70f6d 0x1204248892d0ef9))))) (q (q (q (q (w 0x24b61af87e70086 0x2b0e079848708f5 0x1ca62c985950e51 0x23cc2bd8af10815) (w 0x1ca448188cd12f6 0xfdc20c873700ee 0x24b4250840f0836 0x1f6402187db085a)) (q (w 0x1ca61af87e70fd2 0x1f72496c2b30c11 0x9a418f47298e52 0x25ec35c4ad181de) (w 0x2b76113837495b7 0x49409080b10195 0x25ec3898a4295e3 0x2ab235ec6bd1206))) (q (q (w 0x165429a856909b2 0xe4452187e0955b 0x240c3d4897b0e26 0x1af455687e30796) (w 0x10c24f87db085a 0x1f9c2ca84630fb2 0x116a35ec7e906be 0x12cc481891315a6)) (q (w 0x10c1af85390a7e 0xd7c3f387db085a 0x123c1af83871386 0x1f6435e87eb0086) (w 0x1af639484630fba 0x261c394c3ef0a31 0x2ab604086889487 0x125624a84970711)))) (q (q (q (w 0x3cc053877d0c12 0x2b4e2148478814f 0x2bee28c83c308f1 0x2bf600b84ad0852) (w 0x2942224c4491431 0x270a50cc0ef01ee 0x67c2e844498892 0x17ca0cfc4e70abe)) (q (w 0xaa418f4a518a4a 0x2c0612e837495ff 0x15aa581c383130d 0x2bf2582c56d076e) (w 0x15ba57ec4ad1606 0x12b43914b0784ba 0x2c2e25685189613 0x173c2ea82a10b45))) (q (q (w 0x2c3e2d7858c961b 0x2c461f283e1080d 0x101c02280150c41 0x13645864b138816) (w 0x59c32084cf0e12 0x259a384c4a30fc2 0xaec38f4b0d8696 0xb5c066857f04d2)) (q (w 0x30e061845c8e3f 0xf4a58ac25d06ed 0xf4e2058407008a 0x1bba58bc3f30139) (w 0x1c7c22e46458c8a 0x2c241c280168ddf 0x7d41c1854c802f 0x12b458585210082)))))) (q (q (q (q (q (w 0x135c1d884d08083 0x2c660b0818e8e3f 0x1a2258dc33f0641 0xfbc4c34b1d80fa) (w 0xa4a58fc4ad1616 0xc8c1908b21854a 0xed41dd88e69647 0x2c9e0d28966964b)) (q (w 0x764594c1090641 0xe4406f84609657 0x11fc2538275140e 0x25ec4a4857b0afe) (w 0x1b2c48184e11226 0x1ad424284830d16 0x1af41c1839f0202 0x141c3cc87d70fbe))) (q (q (w 0x1f7421687eb0b2a 0x9d63f387e90fb6 0x1ad61e5810108fd 0x13844a487dd085a) (w 0x1f9c3ed82750fc6 0xba438742758fa6 0x154c2e84b2d8476 0x22be45787e0965f)) (q (w 0x63c2c682af059d 0x14dc05d80c1001e 0x10cc2b781a30062 0x13b438f88ab130e) (w 0xe141c184ad002e 0xf3453886a69663 0x29c623e847b078a 0x252455384a10902)))) (q (q (q (w 0x240c27088c31226 0x2cc43f083910c16 0x1f6c3cc87df0202 0x279c3ee839f0fa6) (w 0x2cce13a835f070a 0x11fc59ac4290e45 0x25c42768101095e 0x1f8c1e584e11292)) (q (w 0xe0c3e989e71666 0x1f7413a835f070a 0x5c1e18ad29667 0xf143964ad38082) (w 0x1c8c214845b08f2 0xe4425184a90d96 0x141c56987e1115e 0x1f6c3f487d70fbe))) (q (q (w 0x9d41af83850ae6 0x252448189130fba 0x11f2396cb3309c2 0x18e41e585250612) (w 0x1f4c3f5872d0fc6 0x138437289490fba 0x10ca184cb330fca 0x10400b83d90016)) (q (w 0x1fa428384a9115e 0xe141c185730fb6 0x120c34586cb1666 0xc2424287d70fbe) (w 0xd7c1cf87dd0fd6 0x128c59a401784ea 0xf2c51e847f0083 0x1b9400b87e30202))))) (q (q (q (q (w 0x2ccc3f284e11292 0x9d41af83850fba 0x272a00bc7eb0fa6 0x37c50342758902) (w 0x291413a84a08613 0x1f7421686bd083e 0x1fac3f487e70b2a 0x116a13ac0170fb6)) (q (w 0x293c2c746398722 0x116c3e884290512 0xc22396c7db14da 0x11ec230847901f6) (w 0x171420185688613 0x1c8c25184c109b2 0x1cb423283090852 0x24a455384a10902))) (q (q (w 0x138448989e31292 0x1f7c3f083911206 0x1f6c3f587e90f32 0x107c1cf8385002e) (w 0x100e3ee827506be 0x100c2768b3112e1 0x9d41af8383083e 0x118c3778a2a84eb)) (q (w 0x1654481897b1226 0x1bbe45587e08807 0x14bc174823b06d5 0x17e42fb85a10b3e) (w 0x1f1c0208a3c8e5b 0x10627086e50796 0x272e2ca842d1395 0x241c2678a930fc1)))) (q (q (q (w 0x128420783b7075a 0x10b42bd84030946 0x25ec3f287eb0b2a 0x100e1c187dd1206) (w 0x1f8c2518a071479 0x22ac267842b085e 0xe4c06987e108ba 0xeec553875b0722)) (q (w 0x1e643ef8463075e 0x1bbc3f14a45873e 0x102420583cb0722 0xedc1d6873700ee) (w 0x1284527c40f0842 0x1fa420187e7148a 0x240c48987db0fd6 0x233447984e10dca))) (q (q (w 0x1f7435e82750fca 0x235c2ad440395aa 0x1f8445784db0946 0x89c02087e315a6) (w 0x28244e583750fce 0x1fa456a84030902 0x252400b87db0fd6 0x1f94474896f09c2)) (q (w 0xe141c187dd04ea 0x73c19040178d7a 0x14b42ac40418676 0x13b44b842758822) (w 0x14fc4e144038706 0x261c27684b091af 0x133a4e5c53311ce 0xe4425087e10776))))))) (q (q (q (q (q (q (w 0x1f1c3d484810716 0x272c3f184b30796 0x5c35e8383083e 0x1f9c3ee87db085a) (w 0x28cc1558b269397 0x1f841ba890906ee 0x157426d8227113a 0x291620784210ab2)) (q (w 0x2912061c4630185 0x1fa44e184a10a46 0x263423d4a45870a 0x30c52284810926) (w 0x23a4358868f12de 0x1af44e587e5119a 0x1f743ed842d002e 0x19340bb46bd8fce))) (q (q (w 0x1b3417682e501aa 0x12a42ea84c508be 0x1f8445784db0722 0x15cc3f485071156) (w 0x1c4c4f189130d7a 0xb3206ac7e51206 0xe4c55445d58512 0x281c28c84d90fc2)) (q (w 0xf0c29988e715fa 0x11f43f1842b085e 0x1df40798a0d08f6 0x1e643ef84810926) (w 0x107c3ee87db073e 0x1c24285464d86be 0x10ac1c885230796 0x30c55385690fc6)))) (q (q (q (w 0x118c1d783bb164a 0x2524372864d0942 0x138448989e30e26 0x15cc2f387e91206) (w 0xd7c20f87dd0fb6 0xd7a326c0170d7a 0x1f409748af949e 0x142c29386a701fe)) (q (w 0x3543848a070fc6 0x10bc22c83910726 0x30c553875b0856 0x1f7c23183af0776) (w 0x5c2f387e90f32 0x1af41af839f0ae6 0x1c4c48987dd0fb6 0x24ac27086e51206))) (q (q (w 0x30e32687e5119a 0x124c3be80f314e1 0x22bc06184a10902 0x23344a488ef1256) (w 0x1e643ef84e111d2 0x1af41af839f002e 0x1b0a00bc7dd0fb6 0x30e28c852107f6)) (q (w 0x71206ac5930bc1 0xdc20e2c63f0c9e 0xc40c7463f85ea 0x193e29f86028c9b) (w 0x1936268864d099d 0xb5416982a30529 0x10c406d84608d7b 0x1c2627b83888d87))))) (q (q (q (q (w 0x1f4402082710fa5 0x29da020c2f51546 0x2ab23e8c4cf075e 0x11344f7498d80fa) (w 0xe1427b89ee9397 0x293e29a8568948b 0x259a538c4f113dd 0xbc42f04a938356)) (q (w 0x187c3254aa78b6a 0xd1c304417782ee 0xd0c3034aa98a76 0x2f41494aad8b6a) (w 0x27ba569c31d0642 0x15ea56ac385076e 0x281a592c90312f6 0xa1c16a4b2781f6))) (q (q (w 0x2cce17885e29663 0x2cd61a0827b063d 0x182259bc2b30b7d 0x2cee29d8b3986ae) (w 0x15ec4b384a314b1 0x2a3259ec5930b6a 0x6ac2f24b3f89e6 0x14cc27c856b1683)) (q (w 0x7bc2da89669687 0xfb41f7856d1366 0x2d0c28c89870a36 0x12042504b438a66) (w 0x23343478afb168b 0x10644f784eb0962 0x291402183870a6a 0x1f743f3842d002e)))) (q (q (q (w 0xe141c38042948b 0x11840558b1295f7 0x1b2c366868b071a 0xaf41e681769627) (w 0x101c05581990032 0x129c1c88461098a 0x17b42bd857f1626 0x120c557855f0ab2)) (q (w 0x1e643eb87df0902 0x1282055c275085a 0x17b61fd817787ee 0x1f7c20984010611) (w 0xc2621684790f32 0xe3423080150815 0x8e430e852f0c32 0xc242af85590476))) (q (q (w 0x2b42f180410faa 0x16042c9859b0b3a 0x1f7c28c84a30af6 0x11c07787990fae) (w 0x10b423c83c308f6 0x1a3c53880430bda 0x240c4f1897b0156 0x1bd446688f30d62)) (q (w 0x2bec4f784d90c5a 0x5c3f58a450fca 0x1063f387dd0a0e 0x1d6a11cc413140d) (w 0x1f7c209869108ce 0x4b420543098fae 0x2a400c86210612 0xe4422d8461098a)))))) (q (q (q (q (q (w 0x11e402380410fc2 0x25ec13a80ab08f6 0x23cc358868f13c6 0x18b446689030dea) (w 0x29144f787e509b2 0x5c28387990fae 0x1f9c21687eb15f6 0x58c2df40198fba)) (q (w 0x643ed40418a02 0x7c4251851a8033 0x180c2c98b3d0af6 0x10c48285390c12) (w 0x2ae2518986808f 0x164c59e857b0a76 0x11c1c184f10bbe 0x6400b890312f6))) (q (q (w 0x11e3ee87e7085a 0x16d42f182f11565 0x10c27e896684eb 0xb42184c5390a76) (w 0x17642bf8269057a 0xb460b480cd0b26 0x11e447283c30a3d 0x180c513848112ce)) (q (w 0x10b413a830905a2 0x2aca168c4d9098a 0xf0c23f430985ee 0x1df43e9851f01ee) (w 0x182459d8aa903e2 0x28643be44018a76 0x120424985ff08f6 0x9a418489670802)))) (q (q (q (w 0x177c2f285930afe 0x1184168842d04ea 0x1ac434789e312f6 0x12c41c888cd1206) (w 0x1f7421680470fc2 0x6600c80170fce 0x1f6a023c9e711cd 0x120455740198032)) (q (w 0x1f1c2ba85f284eb 0x1bd438d855904ea 0xf2c3f3862d1516 0x1f8c3f285250fba) (w 0x27bc26c84eb0032 0x9d63f58afb002e 0x27ba168c3910fb5 0x278c16884c109b2))) (q (q (w 0x9d43f084a51206 0x5c00c87e30fce 0x29c23f427595f6 0x1f8c1e587e7085a) (w 0x1f6c13a87dd0032 0x10c466868f02ee 0x5c2788275120a 0x101c1c584ce8087)) (q (w 0x10b43e38481155e 0x10c3f388cd11e6 0x12cc3f187dd0796 0x14c2021c7db0032) (w 0x15440f3819d0c8a 0x142c28883a907ce 0x278c37284070982 0x233448184e111e6))))) (q (q (q (q (w 0x10c3f084a505a2 0x1f8c1e582750bce 0x5c2e187df0032 0x18e200cc7e70fba) (w 0x279c5274043885a 0x1f9c5728018814f 0x1cac02140198fba 0x6764bd890282ef)) (q (w 0xc720f3c5ab1665 0x181a13ac289039e 0x7e409242d183fe 0xa2418f430983ee) (w 0x16ac141858e8803 0x128c45b84c08a3f 0xe4437745758d5e 0x19c04d45ed8716))) (q (q (w 0x15bc29b8a928c8b 0x14fc50d46ef8ad2 0x128c3dd472b8712 0x278c3ed83910982) (w 0x1f8426c8afb1206 0x641af87d389e2 0x22f426047d7802e 0x240c38d89e30be6)) (q (w 0xe0c3ed83910c5a 0x13c43f084d90fd6 0x164c00b801906be 0xcec1b847d78fae) (w 0x23961448a90917b 0x1a9c230812d08f5 0x101c20583cd0102 0x14943f187db0bda)))) (q (q (q (w 0x1ac434785f30a5a 0x18b4466871b11e6 0xe7c3cc87df0fba 0x1f5c2ef85930fd6) (w 0x5c00c835f08e2 0x1f8405584c08f33 0x15443f185ed15fa 0x278c2f985230a4a)) (q (w 0x2334481871b0d1e 0xe0c3ee87db0c5a 0x1f5c2ef85930fd6 0x5c00c835f08e2) (w 0x1bbc4b840ab8f32 0x13dc2ef85e50b56 0x2bec05587e513ce 0x641af84710706))) (q (q (w 0x22bc25040ab802e 0x1f7446688f30fb6 0xd7c23880ab0902 0x177a055c0170032) (w 0x11c405585a70fa6 0x5e00b801906be 0x140200cc3330f6d 0x49c23d40ab835e)) (q (w 0x17b629a83888aa3 0x1302377c1f503b5 0x16dc2f14799894a 0xe142d989f88f6f) (w 0x24c434a83d08fa7 0x13e4275819287a3 0x1f5e29d86048d2b 0x2a7a2d8c5b10711)))))))) (q (q (q (q (q (q (q (w 0x6c1cb47df8552 0x270a1cbc45d08b6 0x259a457c3890a72 0x130a50cc351069a) (w 0xdca0b6c4e302da 0x164c3dd44e385ea 0x293e0d5856e948b 0xdca538c2a5051d)) (q (w 0x2a2e2e088db0566 0x15b4549c1ff06e9 0xc8a559c253153f 0xfbc4f64ae5851a) (w 0x2bf627885de93db 0x235a589c6b10e09 0x15044b348d7870e 0x2cf61c385489667))) (q (q (w 0x2b825a3c42d08b9 0x10b422d4ae18b26 0x2d2e46a831e9693 0x11824c1c62d1305) (w 0xc425a6c4791296 0xe0c23948f991f2 0x22be48288ae88e7 0x1f625a7c5fb0f75)) (q (w 0x28ec50c4017802e 0x2bbc3f14a3b8c12 0x118c26f85350fb6 0x18343f4860f0fca) (w 0x14e43014b518a46 0x2d562d7860696a7 0x180a5abc5af0c09 0x2d6629f85690bae)))) (q (q (q (w 0x287638382711439 0x2b3a5adc2fb0bc9 0xddc1b98a1904ae 0x1fac3ea89091546) (w 0x2c32567c60f0c2e 0x17741bb837304a6 0x1f443f04b0d89f2 0x15a40538b510966)) (q (w 0x2b0c3ea877d161a 0x137c24f87d90c22 0x1f94355894908de 0x1f9c216845d159e) (w 0x34c231847106be 0x5c24d87db0eb6 0x2c345ac87ea961b 0x137c3ad8acf0fca))) (q (q (w 0x2b3e00b849f0936 0xddc1ba81b31431 0xd7c2248563161b 0xabc1b944498776) (w 0x28644b3860716a3 0x2424224856f04b2 0x184c3f587d50fca 0x2b3c3f4860d0c2a)) (q (w 0x1f7400b849b093e 0xdcc0d78a188893 0x1fac4848aa306ee 0x5c30b87d50c1e) (w 0x17944848aa2959f 0x183c3f58449159e 0x2b3e00b86170faa 0x1df25aec1fb0c09))))) (q (q (q (q (w 0x1fac567849315be 0x2bb2567c0170c1e 0x2b7e56787e50892 0x2a4e1298a930ad5) (w 0x2cda576c5e51546 0x2d7e2f18373089a 0x12745af8ab31545 0x13ac27b8adf0d5a)) (q (w 0x1fac30887d515da 0x2b3c3f28449002e 0x1ac4347877a9547 0x129426086d711e6) (w 0x2d0c21687e30796 0x1ab425883910fce 0x136427584f70fc2 0x2a8c3ee87db0fb2))) (q (q (w 0x1ab62248acf0fca 0x15bc2b481ab1665 0x17942d985b513ce 0x1f9455186ad0bbe) (w 0x2c32356c449159e 0x18123bdc4a10ace 0x94c2b18967055e 0x13ec50c837506e6)) (q (w 0x1fac224877b120a 0x1f9430a87d50c1a 0x5c35687e90c26 0xdd41a98a388ef7) (w 0x128421285650e6e 0x1fac3bd8a3b0892 0x1f5430987e50c1a 0x5c35687e90c2a)))) (q (q (q (w 0x1df409987368893 0x112424e8493160e 0x1fac3ea87e50ef6 0x1fa430686150c26) (w 0x16fa00bc0170d5a 0x1ab62f084498896 0x167e2d0859f0a5d 0x229239bc0f708f5)) (q (w 0x2ec0a8477b895a 0x74c190477d805a 0x200c236875c8fbb 0x1f9617588028fc3) (w 0x14823f4c1d50645 0x92c1114a19895a 0x28ee4bc836e9473 0x2a8e27284e70a5d))) (q (q (w 0x2b3e07c80fd0c41 0x2b7e114822d0c39 0x2bb607d80ff0c3d 0x2c36248848d0711) (w 0x2cce114822d02b1 0x2d0e19082a50645 0x1e7e007800d0f3d 0x1e7a5b0c24d043d)) (q (w 0x11042c5479f8012 0x21c1114b638896 0x2d9e25184ce96cb 0xc825b4c0d30eb9) (w 0x12b45b14b6b83aa 0x2dbe121822096db 0x8925b8c2a50c0d 0x137a393c2230e4e)))))) (q (q (q (q (q (w 0x88a5b9c46f014e 0x110454d4b75849e 0xe4453f80429537 0x146c1f883d88087) (w 0x94455f4a7f8a42 0x2dde146831e957f 0x1e7a5bcc34b06e5 0x4925bdc34f0696)) (q (w 0x292a5bec1210162 0x2dfe05281b5077e 0x2e060fb81fb0c11 0x1cd25c1c1a90329) (w 0xe2239acb0b095a 0x12b45b687d10776 0x2e160bf821e96db 0x2e1e19d83390f3d))) (q (q (w 0x2e2619080bd0639 0x1b25c5c1f70ad9 0x2e3608e811f03fa 0x8425c7c16909ad) (w 0x272c2ef4b9182d2 0x27bc02089f89397 0x1b46368857a8083 0x83a5c9c2a90525)) (q (w 0x6fc4644b958cba 0x2e40aa48c993c2 0x162c154828e93c3 0x6241694b978b22) (w 0x54c0a882249733 0x2e760fa856a9737 0x133c26b81a9031d 0x265e4cb8310973f)))) (q (q (q (w 0x14625d0c1ab06e5 0xb12377c5210dde 0x199e0b8899d0cce 0x1cea5d1c3bb09a9) (w 0x9c42bf4ba5846e 0x2ea64c8857e974f 0xafa5d5c65d0419 0x194c1064bad84e2)) (q (w 0x2ebe12988bc8ca7 0x2ec633f810f057d 0x15322ffc5ff166d 0xac26b4b3783fe) (w 0x11b44584bb38052 0x2ed627584d09163 0x182226ec40f09b9 0x25b42f64bb78a8a))) (q (q (w 0x25b6101800c8bdb 0x15a25dcc4a50af9 0x169c3dd4bbb89ee 0x146c1f88520977b) (w 0x20c03a874087e3 0x102a5e0c0a3177f 0xe640194bc38722 0x2f1e20a855e978b)) (q (w 0x246a32cc6590425 0x38422e4bc982e2 0x2f36092810a9797 0x2f3e40580f10f09) (w 0x17825e8cb630f75 0x14dc28d4bd38356 0xc8402d8bcc97ab 0x146c10081ff0a42))))) (q (q (q (q (w 0xfc41c48447144a 0x289c15187bf039e 0x163406085e30e2a 0x22525e8c58b17a2) (w 0xe143dd4bd78c2e 0xe442064bd197a2 0x20825ecc84d1102 0x2cdc1904bdb846a)) (q (w 0x182a59bc3f10a36 0x20c41049cd939a 0x1d3c125882e97bb 0x34004869897bf) (w 0x91411f80088d33 0x91411f87be97c3 0x87c0f881de97c7 0x3400487a297cb))) (q (q (w 0x54c0a8821e8f47 0x2b8a5f3c00d0012 0x2b8e110821f00a6 0x2b8a3d1c00f0f45) (w 0x3c5f34be99712 0x2fa65f4832097cf 0x11342de4beb838e 0x1e9a5f6c6090c0a)) (q (w 0x2fbe004800d001e 0x2fc62c6844511b5 0x15ac2b783f70a95 0xc8c0f8831e97e7) (w 0x2fde38f839a97eb 0x208a5fcc4ad09ad 0x13425fdc8290722 0xaac18e4bfd895a)))) (q (q (q (w 0x6ac0d2821e97ff 0x300e1c584d69803 0x10ca602c34715a5 0x274c2de4c078886) (w 0xb46168860293a7 0x302611281cb0e4d 0x72c605c53b0a35 0x2ffe1518bfe981b)) (q (w 0x15ba2ddc9d30b75 0x14cc2b549d393ce 0x188c3668166981f 0x304e1e584069823) (w 0x2260ac3cb0811 0xc7a60bc2f905f6 0x7341904c198526 0x30664c28c189837))) (q (q (w 0x21b24eac9d5109d 0xa4c1914c1d8b2a 0x30862d38604983f 0x1fea611c3910fe5) (w 0xfe40374c25894a 0xdca613c09b0146 0xf143534c298672 0xfec2a44c2b879a)) (q (w 0x30be0d28222985b 0xdca618c1d514fd 0x2b32619c33917fe 0x30045f34acd8b26) (w 0x126261ac33b0672 0xdda61bc383070a 0x30dc2504c3985f6 0x2ddc05f858e9877))))))) (q (q (q (q (q (q (w 0x18146168606987b 0x87c0ea8bf2985b 0x310619f8374987f 0x310e5d9818b0445) (w 0x8720bec17d16c9 0x2ec41b54c45810e 0x106c21083889763 0x9c0168222988f)) (q (w 0xb34625c9e11893 0x72c5ea4c4d85a6 0x178c1dd8aa0989f 0x2a842f24c518bc2) (w 0x31442df844b070a 0x2d9e1c58b6698a7 0xacc5238059063d 0x7ec10f4c558552))) (q (q (w 0x1540ef4c5783ea 0x5846008c598446 0x156a62dc1ab034a 0x317e11a8c5d89b6) (w 0x100a630c33f06e1 0x26ca201c38513ce 0x1822496c533125a 0x13ac2b54c63920a)) (q (w 0x319e1e58ac898cb 0x1782634c3c312e5 0xf2c23e4c6b85f6 0x31be211838898db) (w 0x13024afc95f0981 0x149454246d18da2 0xd543034a858c1e 0x31ce0df850c98e3)))) (q (q (q (w 0x88a63ac4f309a1 0x10ca63bc4d1035e 0x84263cc39b000e 0x2fc41674c7b91ea) (w 0x28be2368a2e98fb 0x179263fc2d3051d 0x3206278871f058e 0x320e29a84ed0711)) (q (w 0xb32642c05b0221 0x10b45a64c8785ea 0x206c236875e969b 0x322e1db85049913) (w 0xdda646c2f50bc9 0x32461228c8f85e6 0xedc28085670441 0xe141c384269927))) (q (q (w 0x325e1e5888e992b 0xdc264cc2a90599 0x87a64dc23f06a2 0x2e414a4c9d80aa) (w 0x237a64fc2d3059a 0x327411148df83ae 0x1341fe806c993b 0x328608f81250c12)) (q (w 0x17b2651c425177d 0x17945f985e10896 0x2d1c58985808bdb 0x6a41114b13885a) (w 0x13e45f94ca5835e 0x3400786dc994f 0x305e17d82f9182e 0x32a6257817f17cd))))) (q (q (q (q (w 0xc7c19081d313c1 0x964129879e9957 0x94412b879e995b 0x2da65b487f4995f) (w 0x17fa379c1fb0de5 0x3c3df45ff889a 0x19e630686788f7f 0x317a4edc60f13b5)) (q (w 0xdec1e84c5f8c26 0xf460b08ca686f7 0x67a515c60d1455 0x12e4297419f8c26) (w 0x2a8e25b8aa28a5f 0x2bca2cfc4b90b3d 0x140464af38c26 0x1c073408b8116))) (q (q (w 0xa3461e408d81ca 0x39e3068a8e81cb 0x1522464c60f1191 0x17042c64a8f83ea) (w 0x61c35e4c3d888a 0x22ac2568a4c994f 0x32c625284c2949b 0x133601884cd1705)) (q (w 0x2e0e177834d06e1 0x87c64e81f503bd 0x2f9c17783709967 0x32de1c884c4996b) (w 0x12a265cc1690445 0xfb41ec4cbb8d9a 0xa540038192997b 0x214c1c88886997f)))) (q (q (q (w 0x330e01382d29983 0x572662c18918a1 0x9fc1458bef0392 0x134438f8504998f) (w 0x13641c5895a9993 0x221c26d889a92b7 0x146402e81da9997 0x7bc0ed4ccd8a36)) (q (w 0x333e4a28b0b00ba 0x1782668c4510195 0xaa41674cd38566 0x9fc1664cd58bc2) (w 0x146c1f8854c99af 0x220c26d889699b3 0x21fc26d888c99b7 0x2e6e0078b9a99bb))) (q (q (w 0x8fc1228be1001a 0x3400786c897c3 0x2fdc26b46c98012 0xf0c1e589ea97ef) (w 0x337e1e5847e93d7 0x25c2670c3cb0a21 0x42a4b8c56907fa 0xff40374ce3816e)) (q (w 0xcec19c8be699cb 0x33a605b831e99cf 0x2b5a46cc8d9063d 0x14542b54ceb8a66) (w 0x33be1448bf099db 0x12ba678c5410c11 0xa242ea8c3d0306 0x33d6216857a99e7)))))) (q (q (q (q (w 0x2f8267bc1f50639 0x55a67cc24b0112 0x33ee004800d001e 0x54267ec27b0f7d) (w 0x34060068cff801e 0x213a681c23f1179 0x2242682c74f082a 0x1a22683c8950b2a)) (q (w 0x8541b84d098a4e 0x20042ca88029a17 0x343e12283709a1b 0x16c0854d1185f6) (w 0x2d1a689cb890642 0x1f843fa4d1581a6 0x345e2528a808fc3 0x2fa268cc4db0ba1))) (q (q (w 0xd1467e4d1b83aa 0xc8a68ec3230642 0x34861678d1f816e 0xa242ea802d059d) (w 0x60467e82ce9a47 0x11b45a34d25805a 0x34a6249810a9a4f 0x30b45f68b3d0b79)) (q (w 0x330e0148cc2967b 0x34ae1db83b50bc9 0x34b6144827b0b7d 0x34be1918053137d) (w 0xc72698c1870449 0xa1c6904d2f9a5e 0x34ce05b82ce9a43 0x231269ac2870639)))) (q (q (q (w 0x7ec5f64d37934e 0x7ec28d4d39967a 0x6241664d3b99b2 0xb4c0c18cfc9a7b) (w 0x1aa433c4d3f859e 0x2b342fb46798c1a 0x18b4347871b08f6 0x1ab46464acd919a)) (q (w 0x32361228b848d5b 0x35062f084490bc9 0x32326a1c2fb09e6 0x11a42e74c8d83aa) (w 0x3516306852f1546 0x33ea6a3c2710581 0x33ea6a4cbff1802 0x31ae2f08c6b05f2))) (q (q (w 0x352e17882f719f5 0x10326a6c343063d 0xdaa6a7c8cd11e6 0x3c3ac49119222) (w 0x1b726a8c009001a 0x354e007800d0012 0x54a6aac1c71711 0x1eb26abc00f0012)) (w 0x1eb6007800d0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,1425454),(12,7708172398800220013494626989596701),(14,130868802688602808906743815),(17,1035923583082487945),(32,623997044361407791259610415304),(33,284757342233196325944452268046),(35,1139543212648366292),(69,11678122127),(70,1491095),(83,1085496718383546573),(85,1080992019110232241),(97,9298240006267967611082),(100,106114683740217),(106,136904768422005),(114,1099011912359174291),(115,4612231011162810408985),(134,12483526811),(135,3383607),(163,80273610948643),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,194621209362531),(182,13208413748962376736809),(187,38689869442725882091987023),(188,10847144912192706764806),(190,792729753027223687),(194,1414180314733232170),(199,819750800968704134),(200,1035927981531660455),(201,1035923583082487942),(202,1035927981128999046),(206,3039360),(207,113652604392412726822567977),(221,2170465435547780508135207559380998),(224,13873000952519625441336),(225,9335151511563212128460),(226,2150183021712667094620374800023562),(237,837765199746654346),(238,1053937981860438154),(239,1053944578930204810),(240,1053944579064422538),(243,1121529912375042229),(280,13577348635934796931113),(284,18777373906752779452688152241375428614),(305,1080969475564880016),(306,8633940980853356912704),(314,8966176069101918019757),(315,11289668611578937106450),(316,282280554095039643588122443794),(327,837769598330101906),(328,1089973376620331187),(329,1089971177462849682),(330,1089973376486105234),(360,139104597278893),(388,990889236411687060),(431,133604085973038),(445,262473514573395310948597170186),(448,14794739153262386675778),(459,846849518089030855946956030024),(488,9298280541963685331113),(489,827043686533867342118183862342),(500,76473561182725833756418252),(501,129661279064764051601571852),(504,129207784546474),(512,1094478076094898330),(513,1135039612953878729),(523,247613398288011824690650169360),(546,133605831123122),(548,1135041812513890484),(569,136354006204621),(586,139103053611165),(595,194620672491619),(596,194621209395299),(597,136355079839911),(599,15705358563),(600,16242229475),(601,16242262243),(614,128106460790951),(622,132502963167313),(623,16711885004),(624,3408000),(625,136902151209143),(628,13282196226605859799080),(641,9150670557827942711496),(655,1121529911972421813),(663,2535581007851665260734022372622370),(664,13429788193594314162220),(680,1558296054712647703),(698,1544859473737998406),(705,100949254004974105169363023),(719,2535600817311215543840439949131810),(721,13724936101522781667380),(722,13724936103172250435636),(728,76473745650166570851860680),(733,9150688575525389566132),(746,1094477526137757862),(758,623997044324500793410673049772),(767,134706416558269),(773,3539072),(780,14351864145614343323654),(781,13651153631026661179442),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,3449143),(787,1616823056242884630),(788,1292559484488826894),(789,3547451),(790,3383424),(791,14499591230488700059682),(796,12618036865563303231567),(797,576529479565672540),(798,3350817),(799,1121502422705299632),(800,3187043),(801,3187015),(802,6494033123002691993736),(803,56826413437437686706446470),(806,8560329705972183711912),(807,1139544862318362829),(808,75264635322574957228515506),(809,1445681871819456550),(812,576486593645559822),(814,3547439),(815,11437526296992653131814),(817,2810167),(819,31131869222130632009891854),(822,3547447),(823,3383611),(824,576493741612089370),(828,563016481593065532),(830,80273610948675),(834,3547457),(835,1121528813870399688),(836,2028448957264014187361744988487686),(837,14942313105852063088706),(838,80273610948709),(839,3514715),(840,15052993570294320398402),(841,1035908187906162790),(842,9187564044322335940742),(844,8929034874177625145458),(845,316946806196426601916638249030),(848,2744448),(849,576493741612023834),(851,2028466291749516060052333485178886),(852,3121280),(854,623997044361371742119478616244),(856,3514711),(858,12765628834200420999227),(859,136903694680181),(862,8929061901822569136274),(865,1540294300318351379),(866,1080944184179867760),(867,702641815480746012),(868,1116991675178483832),(871,3383655),(872,35063091988392191936053318),(873,13423141001),(874,1616840650576674838),(878,1053922586415644778),(879,13318999627365622546498),(881,3383659),(882,3416427),(884,127558852591655),(887,8670987639222433071242),(889,130307833077937),(891,576522881958805552),(892,576511335945879578),(894,3383667),(895,3039535),(896,35063092006408789468790858),(900,1121528814004502732),(903,11806479192865622130736),(905,3449209),(906,837771247731761298),(907,1090000867430719627),(908,1544791853705740358),(910,36574249208860685067567129),(911,127008761258150),(912,1396163716999209010),(913,9298276039463033012434),(914,101167352135815),(915,8633913992245169733770),(916,1062978719844114637),(917,76473745663681218024734920),(918,34714232180086052712446159812967899255549509206050),(922,76171292834334579537576138),(923,12765561280206010277917),(940,80273610948632),(957,74962367014719950362837190),(958,116009685147786),(972,13208386729564038815814),(973,1121528814205984976),(975,819754099772031030),(977,837768498281513018),(979,864771402066083904),(980,38688983926947801589170246),(982,98967590600782),(984,98967590600790),(986,80273610948698),(987,1121515068766748853),(989,134156727894228),(991,98968060395688),(993,2842752),(995,4722848418613416312911),(997,1085489020191482032),(999,1135006073687965820),(1000,127558852821209),(1001,9335174029561080512725),(1003,1139544861915447469),(1006,846779546028163211),(1007,134702725243034),(1008,136351656386614),(1010,9150404751430072582169),(1012,1058448728716075162),(1102,864786795631353905),(1103,1360113478899417105),(1104,132504104698029),(1105,2941231),(1106,9150666051479267770566),(1107,63145347976549744055532091523723911250),(1108,3088705),(1109,1094503917638443206),(1110,3383599),(1111,9335169527061300281544),(1112,113643749955257344492838937),(1113,576527280542253112),(1114,869297544366366874),(1115,3481959),(1116,100617260703894),(1117,3088512),(1118,869297544769175725),(1119,12359895052267089952816),(1120,576522881690370096),(1121,3547423),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,309519165923712734181814820878),(1125,1094478076094898346),(1126,3506304),(1127,2351232),(1128,2482463),(1129,11142315338119512449038),(1130,1094477525801844870),(1131,9335169527061703000269),(1132,70729097265498520043225259),(1133,1135043461982617785),(1134,136355885326525),(1135,1062978716488294539),(1136,1085496714558021771),(1137,851278747542053002),(1138,73450729886136926427529384),(1139,1139543212648366288),(1140,3473536),(1141,1044962122311065775),(1142,851266649557827642),(1143,3481935),(1144,132504104665257),(1145,3514703),(1146,2744623),(1147,1067423488015138896),(1148,1562782060006162458),(1149,3416379),(1150,2580767),(1151,9298028310144627409052),(1152,2028448957264014187371642338213922),(1153,3440768),(1154,16980353224),(1155,1135039063399211201),(1156,139102986444973),(1157,1040432131049119914),(1158,3481903),(1159,1914056233065955342),(1160,316932297315487604913977212942),(1161,3449175),(1162,2810143),(1163,3088727),(1164,2547999),(1165,576487143736918030),(1166,1544761063621574670),(1167,2810191),(1168,106115489980589),(1169,139101174358189),(1170,1116998272918667321),(1171,1040432131183337622),(1172,3416445),(1173,3514655),(1174,1139543212648267957),(1175,8523265060698026549423),(1176,14315123807345938333762),(1177,1139547611231617208),(1178,869297544769192109),(1179,103366643826827),(1180,1058448728581857446),(1181,1062978718233223343),(1182,1085473625686343855),(1183,2580791),(1184,18136064257745605194104854),(1185,1139547611231699122),(1186,1094504467595583658),(1187,3383631),(1188,3416411),(1189,2842967),(1190,1094503917571162290),(1191,136352327803005),(1192,136352327802993),(1193,1121524407836917846),(1194,2941271),(1195,139104395731117),(1196,138554572283928),(1197,1040432130981437511),(1198,1040432130981970062),(1199,1508763056686776390),(1200,1089997560506671187),(1201,1089976668779077696),(1202,13208413754460270542886),(1203,810743601982406702),(1204,1085495067505434797),(1205,869295345141883022),(1206,584364524697841970863217410187),(1207,3481969),(1208,9298244509318241714317),(1209,129206173802669),(1210,1135039063399211180),(1211,94905289007684416478355482),(1212,136351858475181),(1213,3449203),(1214,792727552393306248),(1215,111225898316026438285582416),(1216,9298010295746184970396),(1217,4722911480553876947000),(1218,102816753819802),(1219,129758144512204),(1220,1400645325454360590),(1221,8633918497494601515146),(1222,2028448958170856153064497570005007),(1223,2028404384168011861222355525255174),(1224,3416435),(1225,869296994879168658),(1226,1400652473420890154),(1227,1364623676401860634),(1228,136343804387383),(1229,9150422825756194070571),(1230,11142297321521912561678),(1231,2973824),(1232,13208332681418425950255),(1233,129207784136843),(1234,129207783759915),(1235,129207784038539),(1236,113643749955255696299327544),(1237,1139543212648317098),(1238,1666466560019808306),(1239,66525688438839),(1240,139102985822269),(1241,1139544862318485724),(1242,66526225309751),(1243,1117027414004408500),(1244,3481963),(1245,32644945066126123295170586),(1246,139104060407989),(1247,103915594293390),(1248,96218677321870),(1249,9335169527061367455956),(1250,11585073225236054728730),(1251,13355929156954310008879),(1252,2974007),(1253,9298280542513307295960),(1254,576493741612089386),(1255,1085497268072218825),(1256,132506722107501),(1257,132506722140336),(1258,1135040155125456974),(1259,1139544860908855483),(1260,1080943079768596527),(1261,14020088508102268911676),(1262,9150449786876590481433),(1263,8707854100274663620672),(1264,98416425255046),(1265,3449191),(1266,1400645875545751590),(1267,16174973137),(1268,1116998273120764077),(1269,71333707672649395509747776),(1270,121510196502728),(1271,9298280542513307254996),(1272,113643749955257344492765209),(1273,930969599781064652067789275161),(1274,31435871654542306642804758),(1275,864792845495984296),(1276,9187577558973267247304),(1277,1121515066820534441),(1278,1914089222441615402),(1279,8486326530506415587462),(1280,12953493680),(1281,8523206506205483950226),(1282,16616688732438838669006218255830958086),(1283,2028466290842674116885172300431366),(1284,8154415755863763951803),(1285,1116998823077920948),(1286,12765628834750780792861),(1287,136905573728361),(1288,1094477526070542490),(1289,869297544030929050),(1290,12953518253),(1291,139104060407869),(1292,1094503917571096746),(1293,1139547611231781084),(1294,13688002049638943612954),(1295,954875282531164297),(1296,14564253830),(1297,1094477526070509718),(1298,133605831188693),(1299,136905573990569),(1300,1094498968359362743),(1301,563016481593032760),(1302,139104597409992),(1303,38690090862199362336251929),(1304,1540279456911474713),(1305,127007620407462),(1306,1099011915513651410),(1307,1121530463808970968),(1308,869290946491195534),(1309,9150454358654328373421),(1310,13356005721448725102666),(1311,1121528813870252208),(1312,576504738070708238),(1313,129758144512221),(1314,133605831114869),(1315,134702725243050),(1316,10470162456),(1317,7674746351356946292876),(1318,1094503917638443208),(1319,1085495067505270953),(1320,114852675792886373922201692),(1321,8523413676186859257991),(1322,1544765462205054998),(1323,1292563883072307222),(1324,1121523315976634537),(1325,9187577559523492823249),(1326,12953550905),(1327,139104530301141),(1328,139101174431901),(1329,1085494518957285542),(1330,1085494518957400233),(1331,576509136654090262),(1332,106115221495953),(1333,1067482319471329453),(1334,576509136654090295),(1335,1288072925882269703),(1336,851282596369686674),(1337,1035925232752582790),(1338,576527279736946744),(1339,127558852821192),(1340,576493191252230170),(1341,576491542320398358),(1342,4722911466257004249113),(1343,129207784259722),(1344,13208413754460270772294),(1345,12952477745),(1346,563012083009781840),(1347,824256049930616982),(1348,1950088878576943126),(1349,1135043461982617793),(1350,1121523865061089449),(1351,1080994218401956011),(1352,8486331036855090659496),(1353,132506721984685),(1354,1044962122311065769),(1355,1121529913046130869),(1356,112163810771143),(1357,14564352151),(1358,1414180314800414762),(1359,1085481872359030957),(1360,1080992019110232231),(1361,2535600816102142132265419658395682),(1362,66498742309026112384155788),(1363,1139547610493149365),(1364,1139539913106481325),(1365,1558296054712582203),(1366,1139547609687875765),(1367,14765719633),(1368,76473708761179823231574216),(1369,132505111371949),(1370,1121529914053157077),(1371,16617114724944771795730637837180223498),(1372,990895282651824155),(1373,1666430276203339858),(1374,262474119589653374185372729350),(1375,106114483200145),(1376,164715443065075300034506961113725666656290),(1377,1558314196654506013),(1378,12765709907790410670109),(1379,282281160218219458583758716934),(1380,576504738070741006),(1381,1053937981860438159),(1382,601692661014597148005957599258),(1383,15089733922307694616582),(1384,103366642786331),(1385,8929070911221921120426),(1386,9298280542512233455817),(1387,1139540462862344379),(1388,4722929494952654798896),(1389,3039579),(1390,12953550897),(1391,117269494144196338226946082),(1392,911200341589274425134576107600),(1393,792729753094414482),(1394,1094477525197996179),(1395,1139543212648317132),(1396,16617195862012337906097615151594356742),(1397,2028466291749552967052931537059858),(1398,14942272563556993163270),(1399,284758853980834210783664201807),(1400,8117522258919379148940),(1401,124526480408516941180502096),(1402,8855306451275415355536),(1403,15385161086953331720252),(1404,132504104689837),(1405,117109666349102),(1406,1121530463137759433),(1407,1103485275349622938),(1408,132504104698001),(1409,129758144512201),(1410,132506990485680),(1411,1085495067505336465),(1412,76171477315286115515269330),(1413,1094504467595583690),(1414,14832697501),(1415,1139544311555596466),(1416,1504253408134668358),(1417,34760233285634986286137366),(1418,132504104665233),(1419,7674768884196946591880),(1420,819750801304248454),(1421,1139516821147566234),(1422,16617053865335653605904364093481017350),(1423,1094504467595583709),(1424,1089975025887764626),(1425,8929066404872709161106),(1426,576524531696156754),(1427,2028466290842674116885172300505094),(1428,846779545692643467),(1429,1058449279075721355),(1430,96718677800186443045756969),(1431,930969599633468180381940777009),(1432,842273746773524627),(1433,122105197422654854925770786),(1434,842273747780214938),(1435,76171182131347188388020378),(1436,1139540462862180509),(1437,1139539913106366621),(1438,626472622208523650349258932396),(1439,1121523315305275561),(1440,1121523865061040297),(1441,102816485294234),(1442,14497218653),(1443,12618090910408166268950),(1444,12618090910408166268998),(1445,8965964399367460831366),(1446,34760011924705551143452694),(1447,9335147006313780453588),(1448,134703127953589),(1449,1139544861915709645),(1450,1139544311153000629),(1451,1139544312226742453),(1452,76473745654662473696542925),(1453,1121523865061171369),(1454,1139544858761240749),(1455,76171514204262965718819000),(1456,1085473624813813926),(1457,133605831155925),(1458,792729752825897095),(1459,127558851780679),(1460,12214255639),(1461,1058449279075868826),(1462,1094503917571219660),(1463,1085463729074946190),(1464,1139544860908757171),(1465,1121528814138884313),(1466,1085463728604979342),(1467,1094478076094660755),(1468,106115221594269),(1469,7121294492848293650486),(1470,990895282651816076),(1471,1049453074198962316),(1472,139102986313901),(1473,1139516820879220912),(1474,1040428282691272873),(1475,7121294495598012334134),(1476,103366643761299),(1477,1085497266528559277),(1478,66498447057536491931697290),(1479,127008761233447),(1480,1360178899908419598),(1481,1103514961828012178),(1482,1950085030084952078),(1483,8966135548799832473746),(1484,1040432681274695830),(1485,54408119017795615619891334),(1486,1085495065357689003),(1487,8523413684433464967302),(1488,106115489996969),(1489,1040450824424702118),(1490,6862837375892594237487),(1491,13651113095329265180727),(1492,1878064824006098994),(1493,1950085030084952102),(1494,11437499272096421175334),(1495,1085473625619234989),(1496,316932297315487608762469318694),(1497,127008760782983),(1498,1121528813870399654),(1499,1139531665762648237),(1500,13651113095330943262770),(1501,1121528814205796553),(1502,1139547611231699156),(1503,9664061455),(1504,7674638246272043442191),(1505,12322888959833724805134),(1506,69520614073150672412409991),(1507,111225898279992691517685777),(1508,4722830383871055749134),(1509,1540279456911474743),(1510,66497856752715635302170762),(1511,102265051004955),(1512,9187577560622870315190),(1513,1121530463204548777),(1514,1085496717980573866),(1515,1135039056150757441),(1516,100954161410866409458188302),(1517,864753256096997423),(1518,105557411618831),(1519,8929021365024385925136),(1520,869293696008708238),(1521,7121253958802984001682),(1522,70729134154481968390389898),(1523,810744701695393960),(1524,846779546095444138),(1525,846779546095444141),(1526,9335169527061367193780),(1527,864790096045736000),(1528,9298276039463032791218),(1529,9298244509318241452204),(1530,102816283992218),(1531,127008760971398),(1532,1094503917571063974),(1533,1035933472713662528),(1534,1094503917638443174),(1535,102816753819818),(1536,101716571013289),(1537,127008760971335),(1538,76473487157030168680571050),(1539,14832787602),(1540,6862977020473640075402),(1541,1139539913509019818),(1542,1139539913509036205),(1543,1139543212648366256),(1544,282281160255261575416230772770),(1545,12322906976431257542726),(1546,12322906976431257542670),(1547,9187532497135450030186),(1548,73146948904731627220058258),(1549,846779545893945483),(1550,1089939837421527130),(1551,73146911988722732079726738),(1552,1139547611231781052),(1553,819711762869313590),(1554,8486321992267675230262),(1555,53199082445646305766228104),(1556,106115422945461),(1557,2028466291749516073564784185065478),(1558,9335151511563211866284),(1559,833262699832221838),(1560,1058470169796796554),(1561,106115422920874),(1562,58337644507940566846529706),(1563,138553297805468),(1564,136902151110825),(1565,1135025867313455260),(1566,9298276039463032750258),(1567,623994626140594960057253593254),(1568,139101174456496),(1569,1040455770549117063),(1570,6494042137350181625991),(1571,14228791441),(1572,96768768532615),(1573,806241102067851402),(1574,6789226074625692450954),(1575,1085496717980590253),(1576,9187577558973266985127),(1577,623997044361407791257462669479),(1578,134702725243019),(1579,130303873360038),(1580,70729023428980979902275750),(1581,1053944579802652841),(1582,111225898316026438285582384),(1583,111225640025577860217970735),(1584,1139516821147680944),(1585,139104060244156),(1586,1121528814205984944),(1587,4722848418062922276878),(1588,129205301256267),(1589,9187577554575019221164),(1590,12765628834750780792858),(1591,1085484072456257681),(1592,1139544860908757149),(1593,13355929156955920621615),(1594,1121523315976249510),(1595,8523413671788208767118),(1596,116562394153159),(1597,1508732266602610702),(1598,76171477315281164491440278),(1599,56221839824645732097507474),(1600,75264155684704996470218931),(1601,8892398125847945208020),(1602,111612913737874),(1603,1121502422369714342),(1604,1116994968142667834),(1605,1117024664621293736),(1606,8671010152272834715817),(1607,106115154444457),(1608,106115154436265),(1609,70428415436174596618125454),(1610,131955691233424),(1611,9298212923638247186507),(1612,1103483076057931942),(1613,1139516820946280621),(1614,96768768655499),(1615,8929061902373466046630),(1616,76472675504789025985822864),(1617,132505177284623),(1618,128104850071694),(1619,73146875099735434166681735),(1620,70730536080009972552138919),(1621,6936818041062713122950),(1622,8892199938323725557814),(1623,7121262966551994310710),(1624,13208386729564038815782),(1625,8744810635517526139046),(1626,58337607596433073048486056),(1627,13208337187767973437478),(1628,96768768458791),(1629,224308023345251),(1630,14027415690),(1631,599232499111751435999570624679),(1632,1135033558256771143),(1633,101167351849095),(1634,75264635363083714307678375),(1635,4929100957977402469016370397888576),(1636,9150666051479267508390),(1637,9298276032309361516649),(1638,8707921672960638042284),(1639,73450951463264431780536494),(1640,134702255218834),(1641,1121523863249158325),(1642,9187523484988258820246),(1643,1094475876803190950),(1644,9298240006267967209642),(1645,9150675058121249792105),(1646,9150639029324163661929),(1647,12765628834200420999194),(1648,13355924648408021327914),(1649,85772310077578),(1650,1067447680156934282),(1651,7121294495597609738408),(1652,846779546229465235),(1653,9335137998014611202235),(1654,8892389116999019921579),(1655,76171477315281164759933111),(1656,1139543211641372845),(1657,5111781311830583955540573393682601),(1658,13651113095330339184727),(1659,1067456478330634413),(1660,7121253957703337853062),(1661,124806650757288),(1662,842273747646120104),(1663,6641602578041531351174),(1664,810742502202335366),(1665,869297544769167533),(1666,1089950282312196177),(1667,9298249016208954138736),(1668,153825742750172195952898288657786420150278),(1669,7121289990348647784615),(1670,9150675031733708955702),(1671,869298094524981417),(1672,1121502422705234089),(1673,914334090999971996),(1674,12618090910408166268953),(1675,108203325485551235583762502),(1676,113643749955257346237980728),(1677,1058449279075877039),(1678,6899906535768945041562),(1679,842270998262898835),(1680,842274297670353043),(1681,1094477526137757831),(1682,6899911046515666509959),(1683,103367622207080622914215958),(1684,1139532212162674826),(1685,136903225057464),(1686,9298262511619103187123),(1687,6899884020519922909323),(1688,824254950485901447),(1689,828762948696760467),(1690,846779546565165203),(1691,8670987630975357599883),(1692,626472622208523650349258932401),(1693,9298240006267967250602),(1694,1040432681274720431),(1695,8523238036351483216022),(1696,9298280542513306992820),(1697,76171514204268461733347497),(1698,4192710258614144095408718211193115768867061794),(1699,11437499272096421175318),(1700,8375664084311025746090),(1701,1121521114201645228),(1702,1139513522210095258),(1703,576504187979350030),(1704,98967590600728),(1705,1053941280395296874),(1706,846779546028318867),(1707,810742502403670154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049254,get4 s2049254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x356642481710fe5 0x19326adc0f10f11 0x1bfc1064d5d89d6 0x136406a46ff8afa) (w 0x22dc4bd84c30afa 0x19d433984a502e2 0x6fc6ae830d0d26 0x35613882b7040a)) (q (w 0x354c06a8b6112cd 0xcfc3d183251356 0x1efc4a1869902a6 0x34004815119f6) (w 0xdcc1a68351001e 0x354166879e81ab 0x1efc007800902a2 0xdcc1a68351001a))) (q (q (w 0x2d862d385e081ab 0x356a6afc4a510cd 0x96461c4d5b8202 0x128206ac0d51ac3) (w 0x272415f4d6393ce 0x9c4252817118e6 0x359619f831c9393 0x13a41f184390dbd)) (q (w 0x16042be83a50342 0x83426184c70a22 0x243425281bf1392 0x264433489b9116e) (w 0x5c413882bf0cca 0x1b7c4d58c168dbf 0x250c34c8d650f46 0x54c346867d0d26)))) (q (q (q (w 0xb5c2e1854f02aa 0xbec67d82f50f3e 0xbe400480d505f2 0xbec00680d505f6) (w 0xbe400780d505f2 0x8146ae80d505f6 0xbe417d8cfb05ea 0x9345f346df81aa)) (q (w 0xbec17c86df12ce 0x3443b340d581aa 0x255c06a46df81c2 0x259e0b889f481ab) (w 0x24fe160893f0625 0x27263f681bf0ff9 0x49408f804d00d9 0x2da636f8b6893eb))) (q (q (w 0x359e3fe8c150fe5 0x1a4a008c00d0021 0x1a4e006800f0012 0x1a626b4c34d06e5) (w 0x23d42044699801e 0x2eac30548f5841e 0x35ae13888969757 0x10326b6c60f11d1)) (q (w 0x35c61c88d6f8106 0xafa6b9c0e10585 0x194c1b54d7593ca 0x302e0e78c0a8ca7) (w 0xb126bac1711ae9 0x15326bbc0a904de 0xa840ac4d7987fa 0x5420cdc4bb0336))))) (q (q (q (q (w 0xb41598c5519d2 0xaa415782cd059e 0x315603d861e8543 0x25b25d3c42d174d) (w 0x21fa02ac0550096 0x102c20483910796 0x276444e882c92db 0x27660d5825e913b)) (q (w 0x35ee30b86151125 0xa3a6bec52518e5 0x6b412f4d7f8016 0x1db26c0c0a1013a) (w 0x92c1ba4d838272 0xc74163821e9b0b 0x3626144858e9b0f 0x27a26c5c25106e9))) (q (q (w 0x23e423e49e982ca 0x36360c48c5691f3 0xdaa6c7c4810241 0x15cc64f48a99152) (w 0x16542d08c109b23 0x34be0e98d2e9823 0x364e2e885ef0ab5 0xe226cac1390ecd)) (q (w 0x27a40ef4d978e3e 0x366e5d98bf69b33 0x88a6cecce9059d 0x12b45314d9f830e) (w 0x298e0b4817110b2 0x18626cacd951045 0x13ac2f040fd81fa 0x31d60bf8c749b43)))) (q (q (q (w 0x320c2b64da3895a 0x369e07887869b4b 0x2d126d4c4250ad9 0x311c45985f708c6) (w 0x1c6c2c684450b26 0x2da46a34b458c5a 0x2f1a6d5c6730c4a 0x11142194bc7847a)) (q (w 0x5a41624dad8b22 0x36c65b482c29b5f 0x1ec26d9cab513cd 0x31645c24db5869e) (w 0x36de15689f498b3 0x4ba6dac34b1b69 0x1d9a47ec31111fa 0x92c6dcc743026e))) (q (q (w 0x36f608088549b77 0x88c0db807111f9 0x36d40d28dbd043e 0x1d9c5b481310f0e) (w 0xdd41928377101a 0x178a6ddcd951b76 0x18626dfc5ab05f2 0x2da41604dc181ba)) (q (w 0x1ec26e2c7f51b87 0x303a6e3c35506ae 0x164c0e04dc989de 0x371c5aa87b08383) (w 0x10e621c85a49b8f 0x274a2d2c4250941 0x169c3034dcb89ee 0x373e13886709b9b)))))) (q (q (q (q (q (w 0x1d9a6e8c2af0c0d 0x1e1a6e9c7870262 0xd443d84dd58262 0x254c55a89d29baf) (w 0x13a24a9c85910ba 0xe9626184c7074a 0x19b41378d770ce1 0x12a40b64d778c16)) (q (w 0x186430f861d0d96 0x376e1fd83889bb3 0xafa5bfcb7f0ae1 0x158c3264995932a) (w 0x263a6eec4ad199e 0x3746ec498f85c6 0xc2e135830b025e 0xafc06e82db131d))) (q (q (w 0x5c46bb830b058a 0x182c33688cd1256 0x6e40de890313c6 0xc2e56e820c85b7) (w 0x263e171816b057d 0xc2e19281bf0615 0x2b7607c826f14f1 0x216a185c16b0615)) (q (w 0x6842614d77837e 0x1864366861d0952 0x84c03d807f0c42 0x4ba6ecc171041a) (w 0x3f26efc213057a 0x36f435140f981f2 0x218c430860d101a 0x12b45f8837281fb)))) (q (q (q (w 0x20dc2838dd910b2 0x15cc3ed87af10ae 0x3f41978331064a 0x182c32e87f515ba) (w 0x29e4134890313c6 0x36ec43188610c1a 0x2b764068d951b7a 0x1ec03f830b1409)) (q (w 0x197456e885b1bbe 0x23343058a791256 0x1fd43d78857106e 0x18346de8dbb0fb6) (w 0x218c07e833110c2 0x1d0a07ecd95101a 0x2d145028211045e 0x37415d82bd095a))) (q (q (w 0x20dc16d812f10b2 0x6f42b987af10ae 0x24ac0df885b0372 0x9a4305865d119a) (w 0x36c215dc60d0ce2 0x1fc1058a0505c6 0x215c41b86710576 0x6f46de87f50f5e)) (q (w 0x1834305866d0372 0xb6e06c8dc08577 0xb6c097820b0589 0xcbc182898f0c3a) (w 0x182c495866d0576 0x1ebc42b8837119a 0x6f43068dbd0fea 0x1f6c43080fd0372))))) (q (q (q (q (w 0x3f64068dbb10c6 0x84c113817112a5 0x20c421420b841e 0x1384307820b0577) (w 0xb8e33a88fb121a 0x182c495865d1bbd 0x2da4097430b919a 0x196c198c92b065f)) (q (w 0xc2c307820b15bb 0xb8c18982bb0fea 0x2332105cdbd0fea 0x12a41d242e38662) (w 0x254c31186cd0dc2 0x215c1088227045e 0xc2e2e185730f5e 0x6f40b7816b1409))) (q (q (w 0xb6c09743a58372 0x8bc36c861d1186 0x1ebc42b88370616 0x28043d8422f8422) (w 0x2c1c2b684f90a6e 0x89c1178743084a 0x183c42e83a50422 0x215c41b826b05c6)) (q (w 0x6f46de87f50f5e 0x8be0df885b0372 0x36f418783310ced 0xb6c56e822e85b7) (w 0x298c6ee422f9b7a 0x5c442e885912a6 0x189446682c50c1e 0x2da409786351256)))) (q (q (q (w 0x36f43fa822f060a 0x3f410581bf10b6 0x1f6c40688631b2a 0x36ec3ed82bb1b76) (w 0x82e52e8d4681fb 0xc3c19287f516d2 0x18cc31a88fb0c4a 0x217c1388dbd065e)) (q (w 0x3f43ed87f50576 0x3f66ca8dbb101a 0x2732117c2f906e5 0x2a0c16142db837e) (w 0x25e44c042e38422 0x188465d816c8617 0x21720b6c26f140a 0x10e42c0432f981e))) (q (q (w 0xcc638684a70afa 0x12b42c681c109a1 0x10e64f2865e8383 0xcba33bc10510a9) (w 0x131411384d909b6 0x6e00a801b0422 0x273a197c34d1bad 0x182442e84951466)) (q (w 0x59c63985230a52 0x19dc30f8a050d96 0xc4442d8da706a6 0x9bc15c83a50382) (w 0x1ebc42b883704d2 0x5bc0b488590ae6 0x156c42e449582d6 0x13444d5852309b2))))))) (q (q (q (q (q (q (w 0x15f2370c4ad128a 0x1b2c0ac84a70b32 0x1c3611382108b33 0x31524a9c0151409) (w 0x6e4106407f80fe 0x304147497983d2 0x2154022847e939b 0x10a42e881a1140a)) (q (w 0x12b42c685910b26 0x1a3c3d78857106e 0x9a44818713119a 0x19b41618015041a) (w 0x36ec3ed82130fea 0x56406860b0cba 0x143c6398045158d 0x6860f481ed11a6))) (q (q (w 0x14c44698593165d 0x148c1f180450c0a 0x1bc40b38c730a22 0x281430e86230c82) (w 0xae40e0885b0342 0x9a4135826f060a 0x179c3d78857106e 0x5bc0b48859064a)) (q (w 0x29e20d0c57302d6 0x1b8442d42b99b7a 0xae40db81bf040e 0x138437288590342) (w 0x240c389860b0cba 0x6860b4862d0dea 0x15b2103c6cd0661 0xcc621282b98a66)))) (q (q (q (w 0x8d4119885d0e86 0x6c1614531844e 0x22b408786cf02da 0x194c33f81bd0372) (w 0x20dc42d853106d6 0x5c430a87af10ae 0x1ebc41b807e8037 0xc4409382c282db)) (q (w 0x195432b88fb0c4a 0x194c599816d133a 0x9ac137801b037e 0x5c430a87af10ae) (w 0x26542988d768037 0x9c400d416d9762 0x6e0b8861502da 0x217445686f518bd))) (q (q (w 0x148c2988533041a 0x11411689528d9f 0x143c10682130586 0x182c372865d0cda) (w 0x1b3c42d822d89c2 0x20dc18286090a46 0x5c430a87af10ae 0x1e1c2498329064a)) (q (w 0x182a00dc01b0656 0x1bc632f86cf8cda 0x6e30a81710036 0xb0c42e84e712a5) (w 0x43c38989ab0ba2 0x6dc0de81b90b26 0x194c2c6867f0d02 0x14c4256836b1222))))) (q (q (q (q (w 0x18543d78857106e 0x1a06138885f04d2 0x10942b685230459 0x8cc114885d0e86) (w 0x6fc3298227046a 0x215c41b868110b6 0x6c42c86150f5e 0x3f44308823124a)) (q (w 0x20343fa8dbb0fb6 0x14c445481c08ca7 0x18b433f46818c2a 0x3d418848a986d6) (w 0x371c37687870c56 0x13b42778c73120a 0x15b42b785230a82 0x2814320842502ce))) (q (q (w 0x8a456f885d0e86 0x22a411382350466 0x5ac1d2868110b6 0x217c329816902de) (w 0x20dc134827104d6 0x216430a87af10ae 0x218441189250036 0x1fd46dd87db01fa)) (q (w 0x1b8442f40f5901a 0x6f40dc861f0b32 0xc3c18680a9036e 0x19bc37e896f0582) (w 0xdac33f8683021e 0x215c41b885b0a62 0x5a400d88590f5e 0x18540b6816b02de)))) (q (q (q (w 0x249430a80f505b6 0x1f6c07e88611046 0x3d640687f51b76 0xe2438f81690029) (w 0xca430a84ad0a72 0x6c42c8305060e 0x36ec3ed8861124a 0x124c30385ad0c12)) (q (w 0xc94411832b0f0e 0x1fd4138885f01ea 0x8b200ac0fd101a 0x18543d78857106e) (w 0x59c4cf8c72821f 0x43c0b5861d0c82 0x1824291801510b6 0x1ebc42b8271060a))) (q (q (w 0x2184492801b0c2a 0xc943fa8dbb0fb6 0x1e1c24983270652 0x208c40680f50656) (w 0x16b46cb401581fa 0x6742be410f895a 0x1904253810f10be 0x10e40b4816b0c3a)) (q (w 0x216430a87af10ae 0x1d9a0b6c59310b6 0x5bc0ac861f019e 0x1b3c32f898f0582) (w 0x181c29c816d037a 0x20dc42d85310c12 0x6c30a87af10ae 0x1854378401b8926)))))) (q (q (q (q (q (w 0x2a433b861e819f 0x1ebc41b8a7b14f2 0x5b624986088153 0x5bc0b580a902b1) (w 0x5400d81bf019e 0xca419583270f0e 0x249430a80f5064a 0x20343d788571046)) (q (w 0x3f46dd87db0fea 0x36f4188401590c2 0xb0a00dc65511f6 0x23ec3368311025a) (w 0x279a054c4e10c16 0x33e29982b914be 0x5c442c88bb0381 0x36c207ac85f02d2))) (q (q (w 0x3d4305812d8cda 0x2d5c3d840f58fea 0x33c1298259065e 0x3d442d40cf8a66) (w 0x3d63fa827104d2 0x6fc00d80a90425 0x1b9438984948153 0x217c270890311f6)) (q (w 0x3d4054817104e2 0xaec10940a98fea 0x23f200dc1bf0036 0xaf44218dbd0106) (w 0x33c42d81bf0036 0x217c054861310ba 0x1fd200dc7f504e2 0x682054c60b025a)))) (q (q (q (w 0x6c42f80a902e2 0xcda054c7f504e2 0x84c098807f0cf6 0xb0c334890d12f2) (w 0x1ebc41b876716d2 0x1fe1b085e70fea 0x15ba07ac4931ba9 0xe243d884ed04b2)) (q (w 0x14fc2d685af13ce 0x3d430486070a82 0x1d9c03f817110b2 0xc14054861310ba) (w 0x9ac430801b064a 0x1fd4138885f04de 0x1fe467812e8037 0x1fd440689b50035))) (q (q (w 0x218407e8dbb0fb6 0x18946e1401b802a 0x1b3c6e240a98ce6 0x36f45b4893e81eb) (w 0x33c42d81bf0fea 0x26d407a861310ba 0x36ec3ed87f5101a 0x6c00a886101fa)) (q (w 0x2a605489c4802b 0xafc30f81710b31 0x6fc0de81b9131e 0x264433680dd01b2) (w 0x13843058a7b14f2 0x217c6de80a8819f 0x128c4d640a98fea 0x216c29989ab0c0a))))) (q (q (q (q (w 0x264418981b7037e 0x19946e140d991f6 0x2174054832501b2 0x20dc6de80cf0c26) (w 0x21843fa87af10ae 0x544da87db10be 0x1fd440688610036 0x12ba00ac0fd1b76)) (q (w 0x122c3dd84df15fa 0x373429d8545120a 0xbec19787b11842 0x1eea00dc5a705f2) (w 0x14e419784f3095e 0x11bc2478a2d1b9a 0x24cc5b084df08e2 0x5407e85a70036))) (q (q (w 0x36ac4e240159b2a 0x1e1a00dc7f51b7a 0xb5c3b3813114c2 0xaec097401b8036) (w 0x2da4105866b1256 0x1fd46de801b064a 0x20346ca801510be 0x5607e8dbb0fb6)) (q (w 0x2aaa00dc4ad17ed 0x7ec28e40a98796 0x1c2206cc1ef019f 0x3762b6856f0a86) (w 0x37606e841d18dd 0x2e641668c9d1895 0xaa462940f58312 0xaac30240fd98a2)))) (q (q (q (w 0x3274626412d855e 0x676252858082d7 0x24cc5b083bb0155 0x14041dd85e28157) (w 0x2a520d0caa70b6a 0x108c4e741bd8366 0x82e0b484c48383 0x16f2087c539021d)) (q (w 0x136c460422988a2 0x13843728510845b 0xaac1664233894a 0x13ec1c442bb854a) (w 0xafe2408aaa857b 0x234a16dc3cb138d 0x15aa182c1bf132e 0x362c3d843078bda))) (q (q (w 0x365417782f31b6a 0x95c6da4327802a 0x3654193837306ee 0x13ac1268a90864f) (w 0x16543cb432985ea 0x61c0b5432b8f26 0xcde0e98b28865f 0x24006815105a9)) (q (w 0xc8220eccfd001e 0x1182211c1ff03ea 0x5a21cc37906fa 0x5a410484958446) (w 0x1472104c22700e2 0x12b43c745318a7a 0x16661c889a08a7b 0xc1e12d84f9060d)))))))) (q (q (q (q (q (q (q (w 0x17b62c3858917a1 0x194e0ff81f718c9 0x1342298c1cf0a61 0x7bc509465f8b0a) (w 0x6a4169466f917a 0x19ee27984d48cef 0x71c340c2410441 0x26643f2875c8d07)) (q (w 0x26644ee87608d9f 0x1bc60e78bd48dc3 0x1bf6123817b0445 0x1c260bd8a870445) (w 0x42a3d7c00d1aad 0x323f2c00f001a 0x22323fac937068e 0x33da454c8930a66))) (q (q (w 0x236418e48ad868e 0x33ec3d7851a917b 0x23f61a38cf091b3 0x24463a882df0e71) (w 0xb32492c4ef14ed 0x24006893382a2 0x254e11a8bdc927f 0x25e63c880f310d5)) (q (w 0xc8a4c7c34115fd 0xc8a4cac7bf0f5e 0x17923f2c7af0fca 0x31ec5e1499785ae) (w 0x9a4338499982e2 0x267e0c18c9e933b 0x55a4d0c4eb0bc9 0xa246918dad126e)))) (q (q (q (w 0x215407087f69357 0x1a2607d8688935b 0x26d618e88ad0f5d 0x42a4e3c0670241) (w 0x146a4e7c005000e 0x35324eec423039e 0x1f924f2c00d19fa 0xd1460d47e58f7e)) (q (w 0xc7c59588d4940b 0x2400780109427 0xd0c1a389948023 0x298615487be932b) (w 0x298e00280070221 0x271a553c0690239 0x125c5db49c786ae 0x1efc49f449786ae))) (q (q (w 0x24ce0aa8932927f 0x54a4cdc99b1119 0x2b1e18e89370e4a 0xb1256ecaa30abd) (w 0xf6428e49899312 0x6cc0d284d095bf 0x2bfe0b88cb695fb 0x2ca642585251099)) (q (w 0x2cbe3f982df10a1 0x34004800f0d8d 0xd5c1aa87a28d8f 0x2400786c49667) (w 0x10b42c04b45801a 0x24025d8c27116af 0x240643287b31072 0x472011c1a70045))))) (q (q (q (q (w 0x3332607c35b03fa 0x1c5260dc51b03e2 0x1c562c5858d0182 0x27362c589cd0b19) (w 0x1e0a625c1ff0a35 0x16ac2f04c4d91da 0x31561c1877a98a7 0x612601c1691805)) (q (w 0x15445a34185837e 0xf3c23f4551885a 0x7bc3d743cf81fe 0x32c2637c1af18bf) (w 0x3c6d64c7b82e2 0x1efc6d64cf18f7e 0xa94159858c99ef 0x25de07889769aaf))) (q (q (w 0x35de40d889b0f2a 0x22226cbc4d5095d 0x24fa6d3c817037e 0x594130493f801e) (w 0x2e9440b4dab82c6 0x213411b8740974b 0x33ec3d78a7e9b77 0x33642c283229b7b)) (q (w 0x370e19d8d8a9b83 0x24de18f89370215 0x33de0078cfb19ed 0x3c00680090f69) (w 0x37161c888808f6b 0x33f46b2c7af1ac9 0x375605980ca9b8f 0x2c2e50c81f51615)))) (q (q (q (w 0x1ab26ebc2571871 0x58c0d181af0baa 0x4c43cb4dd985e6 0x23c26efc7771bbb) (w 0x2ca442948f185e6 0x378e15d8c9e9bc3 0x37964298b290bf1 0xf0c1e58b0b1055)) (q (w 0x48422780ca9bcf 0x9441b7444f8236 0x250e3df894286df 0x21c26f4c0271445) (w 0x22326f5c81d0202 0x28ac4484d779aee 0x28ac4294ded912a 0x6fc4474def909e))) (q (q (w 0x58c4cf4df1903a 0x37be6f78850933f 0x14826f6cded1125 0x2467f4df383b2) (w 0x2d746164cff801a 0x16ec1a887d696bb 0x21223ebc3510a76 0x13bc5f94c2d89b6)) (q (w 0xc3a6fac16104b2 0xbc5104df78202 0x37ee0fd82609bf3 0x37f63c080f3101d) (w 0x15726ffc34f06e5 0xa945484add95ba 0x2a4465f8c9e9c03 0x380e13f87be997f)))))) (q (q (q (q (q (w 0x18ea450c34f1141 0x6bc2684e058a4a 0xcec1b74e078306 0x382619f837286df) (w 0x26c05083b90079 0x225c00c886e8773 0x382e40d889b0f2a 0x35e2672c20119c9)) (q (w 0x81444e4d798402 0x66e0a4819a913b 0x2cca502c1091409 0x185c5e34b338692) (w 0x1f5e0b287d6978f 0x33a266ac2f119a9 0x58c6a140b98172 0xca627c832899d3))) (q (q (w 0xfa262ec61318b9 0x53c60843e98916 0x350e1c28dca9823 0xc1a1d2c14d0749) (w 0xbd4356430782c2 0x33ce0b18cf28d5b 0x1cb256ec60d15b9 0x16b41f4472d8c2e)) (q (w 0xed61da8ad487d3 0x2b6256ac4bb1821 0x95406e4ad98c1e 0x217468389f081bb) (w 0x1eba608c7711126 0x1efc6b24d0783ea 0x372e0f781dc9acb 0x35a2647c257191d)))) (q (q (q (w 0x23bc5e14d6985de 0x369c11b874a9c1b 0xbbc6144da7837e 0x3226644880c9c1f) (w 0x1e02708c0f70f2d 0x332a407c80f090e 0x1dd2709ca751456 0x1dda70ac751026e)) (q (w 0x4dc3a54e17826e 0x34c6934e198ede 0x1d1409b87689c37 0x1dcc09887929c3b) (w 0x388609b87309c3f 0x388e6a881310d8d 0x38963a981330f2d 0x389e3a781330f25))) (q (q (w 0x1d3a714ce170ea5 0x327a715c773026e 0x4c43c84e2d8346 0x38c619c8e229c5f) (w 0x38ce19d83390d91 0xddc57a8dab1c59 0x29240988e209b57 0x321a710c4251493)) (q (w 0x24006800f02a2 0xce46ec8e2d8f7e 0x6bc3564dd983ee 0xca42f046ad82c6) (w 0x38d617a82a50566 0x117c5a3839110cd 0x38e609b87709c6f 0x232271dc4151785))))) (q (q (q (q (w 0x10e441b48c9882a 0x1e04098875e9c7b 0x3906041840a9c7f 0x2fda721c1ff19b1) (w 0x24006800f02a2 0x1dba722ccfb02a3 0x1d7a723c85b08da 0x371a724c73b027a)) (q (w 0xcfc465837503de 0xa1c0aa4dc79ad2 0x39360c48cc89c97 0x336e53a8e1319b5) (w 0x384e42c846d0ed9 0x17e42fa84870655 0xdca195c5f5183a 0x33ec4978c1d85de))) (q (q (w 0x24be11f82451c9a 0x37b2727c1310f19 0x4c43ca4cdb99b6 0x28045f34ded8eea) (w 0x23c400b824d1ca3 0x395605d80e29ca7 0x1dc2490c34f1241 0x32745f24e579c5e)) (q (w 0x24be497818906ea 0x2f963a481370ed9 0x1dda72cc1b70621 0x72c1104e5b8262) (w 0x397e55f87a29cbb 0x2322730c1370e99 0xbcc4cf48c9846e 0x399609987529cc7)))) (q (q (q (w 0x1e4c40c89771115 0x399e1778b7892ef 0x2e4213bc59d04ed 0x40bc459d844e) (w 0x53431782790c92 0x12d425c8c728003 0x7a414d81990002 0x234c0c283110426)) (q (w 0x1b944868001837e 0x404319863711f6 0x9e62de8b5c830b 0x18be52482511c45) (w 0x371a324c2f317cd 0xdd41b98d3905e6 0x362a469cd69067e 0x2dc6554b5d86a2))) (q (q (w 0x85418e4b9181c6 0x71c3d74d39859a 0x34e667e8d389b17 0x371e11081f30771) (w 0x254e10689530425 0x2792226c44d0b1d 0x2792734c321068e 0x54a0e6ce69039a)) (q (w 0x2796190831f050e 0x2082734c0d30ed9 0x39ae415882519be 0xe220cec42d0339) (w 0x5ec10f4ab19562 0x1f744f24e6d8492 0x2dc61548b708fbb 0x1642737cbfb1041))))))) (q (q (q (q (q (q (w 0x3382738c0bd017e 0x20944158821094a 0xf2c6b84e73905e 0x39de09c87649ceb) (w 0x88c11281ab1b15 0xe0c29c8a2c9b17 0x39e64f482d2945b 0x267a73dc25f013d)) (q (w 0x1294368499f837a 0x39fe113821e9cfb 0x289439189ed0185 0x232603c88c893db) (w 0x1d920a0c1410e5d 0x50c3984e8188da 0x5043aa4e83827e 0x13440d183d08283))) (q (q (w 0x17926aecd5d09d6 0x296427585b705fa 0xc2c1ba4e85946e 0xdfc55e430b86ee) (w 0x5067418140957b 0x2252741c6e10fdd 0x21c2743c6130c1a 0x3a26447885318da)) (q (w 0xf5a708ce1110e1 0x2efc00b43d787de 0x183430788929d17 0x20c51c80169d1b) (w 0x25fc4244a3980e2 0x3a34594884d10a2 0x3a3e080847a92ff 0x1cf2748c34b045d)))) (q (q (q (w 0x4c43b04e93849e 0x4d43c74e958f06 0x3a6609c87549d2f 0xf2c07b833311f1) (w 0x2a6054886a91f3 0x1d924cec99d1599 0x28da74dc85105d6 0x5c432c4e9d8b56)) (q (w 0xfd61fa87ca8cb3 0x1cba3e5c3ef01b2 0x3a8609d8e9f8272 0xcce19980f71339) (w 0x3a8e3c481310ed1 0x3a9630786111059 0x3a9e17d89fb1871 0x226a754c13b0ea5))) (q (q (w 0x4fc3c44eab9d0e 0x3a6209fc769104a 0x91461c4e99826a 0x264e4c9858e9d5b) (w 0x28f2054c0a91111 0x4ec3a04eaf8796 0x18544124eb19042 0x35ec4164eb390de)) (q (w 0x14cc582495192a2 0x35ee11a836a960b 0x3ad642886131099 0x3ade44686131111) (w 0x3ae63c481330e89 0x3aee44286131101 0x253c44d86151065 0x3a6674c8e949d7b))))) (q (q (q (q (w 0x3afe3cb81351065 0x1d92755ce8d1d55 0x1e3a760c7850262 0x223a761c76f0262) (w 0x3b164298797141a 0x21243f982e51305 0x1032763c8510eca 0x20ac39e83cb00f2)) (q (w 0x18444124ec99042 0x2b0c3c24ecb90e2 0x3b3e099873c9d9b 0x2ca4426860f0be5) (w 0x1d240b887388be7 0x20a432c87ee9da3 0x71c3df465997ba 0xcdc5a54ed38506))) (q (q (w 0x110e221844c9697 0x11361908ed3063d 0x2c325b2c18b16c9 0x23544c54ed38806) (w 0x18403381dc9dab 0x16408381529daf 0x55a76cc8cb0802 0x2ca42864edb820e)) (q (w 0x19ea76ec8531096 0x54c18e4edf82fe 0x2d2c770c8d5020e 0x42476d4b4b866e) (w 0x3b8e0d284d49db7 0x32770c1091dc1 0x4e43b44ee5940a 0x3a945eb88329dcf)))) (q (q (q (w 0x3ba609d874897af 0x83a775cbbf041d 0x24a44534eed8106 0x4ec3a248a79292) (w 0x3bc609a88249ddf 0x3bce12b82510fc9 0x250a77ac1ab0155 0x13e42b4494399f6)) (q (w 0x100402c88ca9def 0x3bee2498e989df3 0x214277ec4250281 0x2ffc16749d593aa) (w 0xb4a20ec41d19fa 0x107620e817b1802 0xb2c0aa80270449 0x9c6984eff850e))) (q (q (w 0x3c0606987729a63 0x1a625accb5909bd 0x177c2f285b50356 0x350c5dd84f703f6) (w 0xaac34c4f0388e2 0x16cc51385e30c0e 0x3c1629f85410712 0x13e40fb82b30d31)) (q (w 0x15a42b686090c06 0x24145ac89051e0a 0x44c70f4f039e06 0x228474886989e0f) (w 0x3c1c3c98e919ac2 0x3c0c44c8611105e 0x16cc78286029e07 0x3a4441786111132)))))) (q (q (q (q (q (w 0x107c58689e708de 0x3c166c580169d23 0x2d6a783c221002d 0xbe43db4b5b89f2) (w 0x1094099874e8f6f 0x3a467818e910f26 0x31ac6a581ab13ed 0x12bc2758da10ade)) (q (w 0x1b624fbc5430a6a 0x13040b880d71512 0x1d8441187ef1052 0xb744b34a899cde) (w 0x3304402888701ae 0x2a2430888630eee 0x32140918e9892cf 0x259c472828b0196))) (q (q (w 0x7e406c824306be 0x11c43958cfb03ee 0x239625784a304d2 0x1b52544c6b108bd) (w 0x1fbc41484c101ae 0x1d4a36ace6f0ec2 0x184475441438286 0x259c00b824f0daa)) (q (w 0x2394141827f002a 0x9a4238872b08c6 0x13c28e46d58946 0xcc0ab83d507fe) (w 0xa140c8808b011a 0x94c01f87bf04fe 0xe6436a825d049a 0x12bc26c84f90bba)))) (q (q (q (w 0x27dc2b6879b0ad2 0x163c2c589e709be 0xe445f2403f88e2 0x356428e83c3081a) (w 0x23bc1078211036e 0x117435986af0cba 0xd7c5b48db9177e 0x118c12e824d0652)) (q (w 0x208a0c8c22708e2 0x116a194c8630c22 0x3304443835f8e32 0x39bc1af882887ab) (w 0x64419483d50c22 0x2dcc29a84d90ada 0x279c2518463095e 0xf2c765419189be))) (q (q (w 0x117435789b90a16 0x20843f7835f81ae 0x214a1eac7611056 0x223c3bb880506be) (w 0x352c19483d50c22 0x12b4291854318d6 0x6443cd84eb1b42 0x128c2c489e709be)) (q (w 0x10a4238872b08c6 0x295422e403f807e 0x1d8430887768323 0x221c308882886bf) (w 0xfe01f87ba87ab 0x1ddc3e7825b0285 0x1cf20a1cbf30c22 0x16263b08543826e))))) (q (q (q (q (w 0x33dc12c85dd84b6 0x175c5f985ab0286 0x25a4238872b007e 0xfc2eb89e709be) (w 0x5c448e845e8287 0x2dcc0a146d581ae 0x33c201fc03f0bae 0x358a0a1c7bb0b56)) (q (w 0x6ac67b403f807e 0x7ec2ef85e50b56 0x1c666a18bbb09ee 0x1cae1c8895f0819) (w 0x239642986111041 0x163c5b4842908c1 0x236448ecd4b0546 0x238412a8e8a91b3))) (q (q (w 0xf64395856d11b2 0x1b5c35883c30a26 0x9561c884a30982 0x144e29b80d90ad9) (w 0x954289891d19f5 0x12bc26086d70d62 0xd7a12ac3910946 0x11bc25046d781a6)) (q (w 0x2284524472b807e 0x1edc2128cf7123b 0x11bc2d4872b144e 0x4e42a147b7807e) (w 0x296c50d87b706be 0x16a4237872b084a 0x178a01fce91007e 0x126451285a904aa)))) (q (q (q (w 0x12bc3e588d884ab 0xfec1c385e30f76 0x20ac506878286bf 0x1ede4728ec50c22) (w 0x146467d85ab06bd 0xfec1f787cb1dee 0x9542d48a2686bf 0x184471242558932)) (q (w 0x90c47780171d92 0x1edc0a186bb01ba 0xf541c88ecb095e 0xd7a3dbc32911ca) (w 0x13e43db85190aea 0xfec1f783f50ad2 0xe442408255070e 0x95619488e507aa))) (q (q (w 0x177c2b485a91bb5 0x136427582548653 0x126c38c8b0d0652 0x95601f8e91093a) (w 0x1c62194c91508c1 0x123c4f3890509be 0x13dc482435f8916 0x228467b43d58bbe)) (q (w 0x177c2d58b5b186e 0xfc1af825509ee 0x38842b645759d22 0x289425785370e33) (w 0x33dc1298ab5091a 0xd7c12a8b5b1b7e 0xfd41c4803f1d22 0x15d45ad8cf704a6))))))))) (q (q (q (q (q (q (q (q (w 0xfc1af82551b7e 0xd7e01f849b1d22 0x1b520cac0290329 0x261a1fac39100f2) (w 0x2f9a2bac4190ac2 0x15d236ac2fb05f2 0x10b476647b78962 0x1f2e4218853108a)) (q (w 0x23661e5896d10b5 0x23964338bc310a9 0x24565a2860f0f9d 0x38ea4afc2fb05f2) (w 0x344c290496780ee 0xabc17e496983aa 0xf2c0df88f493ef 0xbf40d589d291eb))) (q (q (w 0x295615780d50b66 0x178a5adc1390ee5 0xe6a5f2c2f11932 0x3b7c2388b99005e) (w 0x1a62635cb3f05ee 0x87a642c341068a 0x3682678c23f0396 0x38a64cc2f11932)) (q (w 0x2e2a689c0050016 0x3bc68e4b8b8a82 0x1e6c0fd8a3e9a87 0x37466e88a0a8f37) (w 0x117a6edc2570d31 0x376c1bb4e8b8716 0x3a46077812e9bb7 0x4ba754cc2b08f9)))) (q (q (q (w 0x1c6c3964ec59256 0xcb4305862d0d0a 0x148c37b4ec98c22 0x3b2e5ad882e8def) (w 0x5c4e0c1d51381 0xf61de803c9def 0x227a1dec6251ae5 0x7a4311489f846e)) (q (w 0x3c0e5a388248c47 0x347a784c9850601 0x34c3b04d1f850e 0x3c3609b87609e17) (w 0x34ba787c94908fd 0x2b6c23f4d2f858e 0x165448b89f09e23 0x62426b49179a4e))) (q (q (w 0x3c561c58e6f1e27 0x360278bc42d0df1 0x123c24e81c100de 0x18220e0c493120a) (w 0x25a278cc987091e 0x284a4b4cc31066e 0x2c3408f4a139dc2 0x5a40b888290e3e)) (q (w 0xc6c1498989054e 0x6dc00b8bdd04d2 0x3b8641187ef01c2 0x84c1c58b8f1cdd) (w 0x18dc489890d08c2 0xc7c077812f0c6a 0x10b43f780e11dc2 0x2f74412882f1046))))) (q (q (q (q (w 0x294a5c7c1b7002e 0xca40974a53831a 0x2fec770cf0b0653 0x208418f8a5301de) (w 0x20944178823085a 0x6cc1838ebc9e37 0x20b467e85330ade 0x155c0e7873d0a32)) (q (w 0x89c09b83c3081e 0x83c2068e411ce6 0x197447789b9119a 0x118435986af0d62) (w 0x20a45fd876101a6 0x2094411842d1042 0x2f7478d81b7105e 0xc1e0038b8f002e))) (q (q (w 0x6cc5f781f30241 0x13440178b0d05a6 0xc1c0c684d70e3e 0x2e3c78d831b04f6) (w 0xc1e00b8bdd000e 0x63426b838b1dc1 0x300c4c44b8f885a 0x2e3c3f780e10652)) (q (w 0x9a4183878301e6 0x10b419081b7063e 0x2f74412882f1046 0x268475e4b8f802e) (w 0x2f2c302846317ae 0xc7c3f78c191726 0x20944178823085a 0x2bb4069812e9727)))) (q (q (q (w 0xadc0bc864b0ec2 0x84c10781991726 0x197446186b109c2 0x160438387051322) (w 0x2e3c25184b30a2a 0x207c3d2801717ba 0x6dc18f8269097a 0x10b400980070642)) (q (w 0x5e641788251046 0x181c28785eb1065 0x2d3435784811372 0xaa43f780e108c2) (w 0xe2c3d48bef19fa 0x135c6cd83cb194a 0x71c41584b309a2 0x10b40bc81d50316))) (q (q (w 0xc7c4178823104a 0x318a0bcc321036e 0x1822325c533160a 0x135c04785150382) (w 0x102c414838b02f2 0x20b444e85571786 0x73c41088230c96 0x5c5ee832103b2)) (q (w 0x15b20bcc22716d6 0x706632856b0f6e 0x2fdc3f781711051 0x70428a830713ca) (w 0x2f5c75e8ac30f06 0x89c0b481791066 0x5c5ee820f0426 0x1a7c32b8b6b03b2)))))) (q (q (q (q (q (w 0x10b419081b70d72 0x5e6411882f104a 0x148c24085eb13bd 0x20ac1e5850f08f2) (w 0x2094410842d02f2 0x1ae4373882f1046 0x12520bcc321036e 0x15ba183c0710106)) (q (w 0x20ba24ac4f917a6 0x142c5a384a3161e 0x1aec35c89b91226 0xe2c2678bfa8aaf) (w 0x192e331845e8bd7 0x2a342ef8a550bc9 0x127c5ac46e789f2 0x1252373c6e70936))) (q (q (w 0x1c1e0b1849f0892 0x6ac2b784250a85 0x15cc37387070bca 0x1cf2383c35f09f2) (w 0x1ede09b84a1188e 0x1eda4efcc470941 0x16cc09887830926 0x1ede3838bd7144e)) (q (w 0x26ec5b08c5b0fa9 0x20ac08084f30796 0xc944768349095e 0x37343dd85230a72) (w 0x27964128a1b0b4e 0x14e447681011cd5 0x295641286030c0e 0x6dc1928a9d11d9)))) (q (q (q (w 0x20ac29c83f11e32 0x128c3e88829094a 0x29542c985d70af6 0x1aac31589491322) (w 0x20bc2168b470d66 0x11bc098878313ca 0x1edc231849b09be 0x34c3838bd71d4a)) (q (w 0x1d8441088251046 0x29c2778ab08e0f 0x29e1c183870832 0x3902023c2bd008d) (w 0x103c47787b78716 0x239c38184d5002e 0x13bc2bd81a30492 0x20bc258842d1b92))) (q (q (w 0x261c251804714be 0x20944118533014e 0x1c1c4a88ebd1042 0x172c3588b488e07) (w 0x12942bd86d10e0a 0x208453b85eb1052 0x172e4128823085a 0x1c164148e6f1cf9)) (q (w 0x10b42e584d909de 0xe142d6882f0966 0x3af441888251046 0x1c0c415870712a2) (w 0x1c1c4a88d630b26 0x4040798c4c8b97 0x17ac20784068e07 0x142c25188ef0942))))) (q (q (q (q (w 0xf2c30185231372 0x25442e589b31056 0x208441287071d7a 0x87c6b8801693cb) (w 0x13bc0d781a91052 0x26e428781b713ca 0x180c291882311de 0x172c4d9882b0796)) (q (w 0x20943838ebd12a2 0x1dc20449e59042 0x23cc20784250e7a 0x128c28586eb0942) (w 0x10a4216882f0b16 0x1c0c4f286bb08fe 0x181c291882b0796 0x208c2e586031366))) (q (q (w 0x253c75e8821104a 0x3af477d870712a2 0x17742b745cb8e0e 0x172c24f870712a2) (w 0x2bbc5b1882e8bbb 0xae4291882b095e 0x6bc41485031562 0x127c2ee84ef09f6)) (q (w 0x3af44a885cb08c6 0x208441288230e0e 0x1776216847e8b97 0x1c0c2c78557105e) (w 0x11040698607054a 0xe245f787610896 0x148c29f85410796 0x208c15c856d1056)))) (q (q (q (w 0x118c2e58821104a 0x155e2f3849f0936 0x18244de8b8b17dd 0x126c2e585570ac6) (w 0x1f522abc3bb093e 0x10c6b880771d26 0x14d40e085190786 0x22dc26084a51056)) (q (w 0x12c422d86af11de 0x1cac21688291cde 0x3af412a84eb09be 0x208441288230aae) (w 0x127c24d846309b2 0xd5409887828087 0x181c3b0854517de 0x2f5c2eb84df0c06))) (q (q (w 0x172c24d804312a2 0x178c15586068087 0x10b438245578b6a 0x16c4417859309e2) (w 0x15146e686071056 0x155c5f781ff0a76 0x13642e588251046 0x1c165eb89510086)) (q (w 0x1c12383cea908f5 0x178a382cbd71df6 0x292395c5b5025a 0x1b424a7c1f703fa) (w 0x12c4216898704ca 0x18146108593105e 0x39bc099873d129e 0x1e0c27883bf1052))))))) (q (q (q (q (q (q (w 0x124c482848f093a 0x2fbc26c88251046 0x25445eb87050e56 0x11fa132c5cb0086) (w 0x27964128e6b18d2 0x11840df8f150fa9 0xb3c28d80cd1056 0x15ec3f782690946)) (q (w 0x25ec4e28df70622 0x1afc35c862b1226 0x20bc403842d13ca 0x7c438185930bb2) (w 0x180c50d8325068e 0x1cac5f782650c12 0x25445eb8ea50e0a 0x10c2e588251046))) (q (q (w 0x1c0e767878284cb 0x2fbc5c58357084a 0x3bec2e58609137a 0x20ba4f2c2650e0b) (w 0x1aec3dd88b70f32 0x28344148e6f095e 0x24142fd878309da 0x209424084930916)) (q (w 0x14cc41584d91042 0x12823ccc26513ca 0x9944f287990ac2 0x277441547998086) (w 0x263c3688bef094a 0x10b426c85cb0b26 0x12c473788291046 0x3af427582550ae6)))) (q (q (q (w 0x201c07782650f32 0x5e2368c8250202 0x11845f78913068a 0x1b442f186d7130a) (w 0x172c0778101100e 0x95421685730086 0x13ac73788251046 0x10e13287991d7a)) (q (w 0x1f54262824f1971 0x1dc5ee88b70e7a 0x118419486af00e2 0x95421684d91042) (w 0x39bc41488251046 0x9943cc8ebd09d6 0x208c0218f0b02f3 0x3cc36b81788087))) (q (q (w 0x208c3cc80430f06 0x252c7354043904a 0x12cc21685eb08c2 0x20844128823105e) (w 0x125c5f741798086 0x17942f084df0b6a 0x181c1558bee84cb 0x124c26f85db092e)) (q (w 0x2cec7858178892f 0x177c2ab85a717de 0x172c4118265092e 0x99674a84930086) (w 0x33407082cf0fdd 0x181c2d782af02f2 0x15045f7835516e2 0x9944a887050a66))))) (q (q (q (q (w 0x3a542e588230926 0xad44b8812484cb 0x127c5b984490566 0x125e2f285e10936) (w 0x2fbc29b83090ad5 0x27bc4e582af08a2 0x1b5c0bc8b730bbe 0x3af412a8573092e)) (q (w 0x208c74a826517ae 0x15aa0bcc0430b96 0xd14211832103de 0x15cc24b898517de) (w 0x172c5eb8ebd04aa 0x40440380ef0086 0x20940bc80f30f06 0xc844c78d068087))) (q (q (w 0x124c59986090c0e 0x3cc40387830086 0x172c0bc80ef0202 0x3c442bf4043904a) (w 0xf2c6e68891085a 0x2544435884d10ba 0x1efc59d85411112 0xc844da80ef04d2)) (q (w 0x181c2c980430c2e 0x5e624986091a0e 0x5c3ff8d8d1101 0x142c16d8ba7094a) (w 0x1aec35c89b912f6 0x22441e5842d08fe 0x205c59d8dcd1112 0x185c5a28951109a)))) (q (q (q (w 0x164c30485230086 0x5e46ca84930c0e 0x185c43588170202 0x358a0bcc1790086) (w 0x150436485b309be 0x10c30a81790a7e 0x5e624986070c12 0xe1425289251109)) (q (w 0x10b425985bd0e02 0xf2c43085930ae6 0x4ec3a8425590a2 0x13ec4e9825b04cb) (w 0x95444b85ad0712 0x14cc37388a910de 0x148c30b86150a7e 0x1dc212ac6070c12))) (q (q (w 0x5e412a83098272 0x5e624980430c2e 0xc2212aca1d174d 0x289a24bc0430c2e) (w 0x2f9a24ac495093e 0x26ec2ef80170ac6 0x1eb46a984df0796 0x250227dc523092a)) (q (w 0x200c4e680e11ad6 0x32cc0b4817b1952 0xf2c4dd80170492 0x13ec36488a910a2) (w 0x206a27dc5230202 0x3aca2e5c7a30dce 0x172c27d87b50dce 0x185c4d9864f0c06)))))) (q (q (q (q (q (w 0x10c30a84971b2a 0x172e37387b489f7 0x15a42b5849f1681 0x176449f464f89f2) (w 0x279c12a85690f3e 0x172c3278b330202 0xc94249803f0b66 0xfe2fe859306ae)) (q (w 0x6bc2b6842504c9 0x95440142658c2a 0x6ac2d68897193e 0x15a42b589e70346) (w 0x21bc40d810104ca 0x164c2fe803f0d92 0xd5c6ca849709f6 0x18540bc83250692))) (q (q (w 0x128201fc4930086 0x129444284ed0fa2 0xe2421684b30e02 0x225c4f385070796) (w 0x224c437885111ae 0x16bc2dc88611152 0x148c30385930b6a 0x124c01f89bd06aa)) (q (w 0xfe02186170c2a 0x5e630a81350f29 0xd62132c1350085 0x125e4de83598fca) (w 0x125c24d872b06b1 0x12542fe864e86b3 0x3684577878c892b 0x1e3c2ab82ab08c6)))) (q (q (q (w 0x14cc30085fd0d8e 0x2e2a24bc52303fe 0x125424b83591dfa 0x9943c287890f0e) (w 0x10c01f817906be 0x12745dd890484cb 0x17ec1ea43598c12 0x4d436343d58936)) (q (w 0x150430385b50dce 0xd641ea817906b2 0xfc021826502f2 0x99609a879082f3) (w 0x10c30b803f02f2 0x5e609c8776807f 0xfe0218611007e 0x2e6a021c3ef07b1))) (q (q (w 0x2dba1acc00d0012 0x1eba1eac243173a 0x178c1558a2703e2 0x2174216886a87df) (w 0x125e5ff8ad2892b 0x1bfa276c225002d 0x3a0a27dc17104e2 0x9c40c845578d9e)) (q (w 0x16e609c882c8323 0x172e005805d183d 0x2f9a2fdc083002d 0x150459c4601985e) (w 0x1846216847a8a83 0x2c9230ac42d08c1 0xfb44c34617885a 0x176454846cf8a32))))) (q (q (q (q (w 0x148c4c38b288da3 0x1f4c2ae84b110a6 0x21444b785df0b52 0x2134424822d11d2) (w 0x164c30b884e8daf 0x275230bc5df0b52 0x10b459285930c06 0xfa46f046ff909e)) (q (w 0x157429186ff149a 0x128c30b88e912de 0x127420786d714ee 0x210c422884d093e) (w 0x185e623841b0842 0x103c30b84d91181 0xd3c7604617909a 0xbdc0bd816a8e03))) (q (q (w 0x293461685d08e0b 0x210c48186ff0e26 0x11a4297472b90a2 0x212426d89830ab2) (w 0x1bfc3958a4d0b42 0x20d420786cf0946 0x10dc1c288430f56 0x2114474896f10a2)) (q (w 0x118406d86188e57 0x1241e486a71262 0x13942868a3d0026 0x2a14251838b0736) (w 0x212c5948a7709aa 0x1b944b7872b12fe 0x233427088e90d62 0x211c207885312ea)))) (q (q (q (w 0x211442687ab106a 0x214421b83851086 0x1cae0cb81611d6a 0x12cc2528afd1091) (w 0x212c1f4884f0dfe 0xe1c42188450a92 0x17423c1c1611d6a 0x1714592479995c2)) (q (w 0xe2c4278b49085a 0x29dc26a8a4d0946 0x25bc3cc84db1092 0x240c47486b10e26) (w 0x1cac3c18843119a 0x103c16b81b3034a 0xe14422884d093a 0x2082395ceb510a2))) (q (q (w 0x1e661bb87839cee 0x32543cc82270c2d 0x133a30bc72b1d6a 0x1d92395ca77075a) (w 0x62473f4799826e 0x148c28a87f30aba 0x12b442786ff1762 0x25bc481897b0946)) (q (w 0x24bc3f947d191d2 0x2540978eb101c2 0x256112821f00e2 0x1434192852318c5) (w 0x2540db86a31dba 0x2334495880b1466 0x212c75a84e10dca 0x1fcc4d78d72812b)))))))) (q (q (q (q (q (q (w 0x1f4404a81690312 0x128c2078851109a 0x1894422880b0202 0x1a8a04aceb51206) (w 0x6fc4298523142e 0x2b023e8cd7d18e6 0x165c14e83e10456 0x1604118855d0ab2)) (q (w 0x3c5c2918b2508fe 0x12b442786ff085a 0x25400b87d11096 0x1a3c4bd86e512de) (w 0x240c27088e90202 0x20d4423880b119a 0x2144422884d0f56 0x256251840f1d6a))) (q (q (w 0x27542ae89d717b5 0x2c944b785230b26 0x213c21688e90dfe 0x151c4848bda8457) (w 0x148c1fb85490aba 0x1eb214ec40f109a 0x208430b8c331b86 0x36ec11a81b7188e)) (q (w 0x103c426855d0a1a 0x23a44b784e10dca 0x311c75843e19d6a 0x2ca44298ad714be) (w 0x25bc14e83e10b2f 0x8ac256884b11d2 0x103c75a8845109a 0x210c24e80950946)))) (q (q (q (w 0x127429185968457 0x208416f8d72853b 0x5a40c48ce70fe6 0x6dc10f8be9170a) (w 0xa742ae850d044e 0x23a431286e512de 0x212c259890309c2 0x103c75a8851109a)) (q (w 0x210c24e80950946 0x1f9214ec22b0fb2 0xd241a18227170a 0x27542ae86071552) (w 0x2c944b785230b26 0x213c21688e90dfe 0x1f6414e84ad03aa 0x213425180950456))) (q (q (w 0x103c75a8843108a 0xddc7584095893a 0x185c0d78afd188e 0x25439583b70a0a) (w 0x213c25286fe812b 0x214c2ac83e90a46 0x212c4748a8512de 0x103c75a8843108a)) (q (w 0x25442484db093a 0x311c20d8851109a 0x8ac47b86ce8457 0x212426d840f1d6a) (w 0x8ae428884d012a 0x8ac14ec7990e81 0x20847408af28457 0x212426d86d7046a))))) (q (q (q (q (w 0x1eba1f0c62d109a 0x14bc10f82970396 0x66442987d9044e 0x148c52f83e10abe) (w 0x130c2ac838f02d2 0x23a44f1896f0982 0x13fc21b86171206 0xa74210841b188e)) (q (w 0x8ac25184af0962 0x127c04a884909b6 0x21343d58835081e 0x25675a88511086) (w 0xb5c17583771041 0x666421846d14ea 0x1d92115c38f0981 0x136c11381998332))) (q (q (w 0x2cbc6b9438f90a2 0xf860b481890fe6 0x212c28685530331 0x1b9442881b703aa) (w 0xf845fb84a309c2 0x2d9442189030c4a 0x66611382350fb2 0x202c08083670621)) (q (w 0xf8410f81b70332 0x210c42282350fb2 0x23ec4818625044e 0x11b4745419989c2) (w 0x6943b28b6909aa 0x21444218c8f0366 0x121c199884e87c3 0x214c40587850f96)))) (q (q (q (w 0x1eb41a8833b069e 0xdd41bb8a0107c2 0x1ac434781991042 0x89c1c78849119a) (w 0x4647604199908a 0x2940158a210942 0x6940d884d50146 0x280438087ad0366)) (q (w 0x24ec405438f86ea 0x153456c8ec91096 0x10c037849310a6 0x23c1c1839f0902) (w 0x2884025839b0942 0x135405180a50056 0x211c0d981a50362 0x21340cc87ab106a))) (q (q (w 0x3ad404a838f1042 0x11942e943e190a2 0x4b44298aa30b3e 0x157427284e70a46) (w 0x23a4389896f0abe 0xb5c3d588351206 0x1eb4421812d852e 0x21340cc885107c2)) (q (w 0x2541c789e91d6a 0x190c2158396871f 0x149c30e81590d16 0x181442941598a52) (w 0xc9429185930bde 0x214c19a8aa2872f 0x118c23284a10926 0x4d43c283970ba6)))))) (q (q (q (q (q (w 0x157c2ae8e9b06d6 0x18b4389896f0cfe 0x1eac41a890311d2 0x2d3a1f0c8511086) (w 0x149e2568b1f0916 0x25475a83e11099 0x6641c783771042 0xe3e424884d1d6a)) (q (w 0x12842498b1f1bc1 0x148c1cb85d308c6 0x4d42ae836b0f0a 0x18b4389896f0cfe) (w 0x2144426890311d2 0x214a1f0c0951d6a 0xa6c250852f0926 0x174c2bf846308ca))) (q (q (w 0x1e141cb84e509ce 0x4d41b5855f0aba 0x1a14389897b12de 0x10b4305890311d2) (w 0x1eac41a83e1109e 0x21444218845109a 0x2d2214dc0951d6a 0x171c2e68b2516ce)) (q (w 0x1ac44b7855f09b2 0xe5e21688cd11d2 0x212c2568b031499 0x13942e6852302b2) (w 0x25bc2af855d09b2 0x213c46688e90d62 0xa6c17482e7072e 0x21343d58835108e)))) (q (q (q (w 0x3ad44288843108a 0x19e442741599092 0x214c3c28487133a 0xd341a5880b179e) (w 0xdcc3d683250672 0x6640ac882104ae 0x21144288eb5109a 0xcd456e4159871e)) (q (w 0x37bc1b5885308ca 0x213c2dd83970c0a 0xa6e42887ab106a 0xe3c0ac82510f05) (w 0x214c0b6878482b3 0x20844258ad9026a 0x7dc0f78251128a 0x4b43d6416d83f6))) (q (q (w 0x5b60d5884302da 0x7dc128829b1041 0x1a144b787ad03f6 0x5b430588e9025a) (w 0x21241c781590356 0x6644288843108a 0x3b02096c84d1d6a 0x8b409641598926)) (q (w 0x3ad4428884d0332 0xdd41b38820825b 0x89c2aa85f9064a 0x138449488530902) (w 0x26ac46d8d8882db 0x5c0038d590866 0x12c449d84c31426 0x2cac4c380430946))))) (q (q (q (q (w 0x66625e8491091a 0xe84107807b06f5 0x24ec26081b7002e 0x27b41e184a30a3a) (w 0x3cc427842b08fa 0x1e143e58ecd186e 0x136c2408843108e 0x240c4f188cd0d1e)) (q (w 0x14941f38523121a 0x23a44b78c5d1652 0x21444268eb5108a 0x1cb4410407b90a6) (w 0x6641cf83251412 0x1ec248848d161a 0x5b462e85231652 0x278c494896f0cfe))) (q (q (w 0x240c27088e90c5a 0x211c26d815910a6 0x214442687ab106a 0x1ee240812d1d6a) (w 0x17e44278523163d 0x3ad442886791bca 0x229a0acc8530902 0x213c4ea842d1576)) (q (w 0x10043f9419990a6 0xa6e23d8bcb01de 0x362413487210fe5 0x171c14d84290b1e) (w 0x17cc2ad85930b8a 0x2144421884d1652 0x291431d429b9d6a 0x2c7c2568523144a)))) (q (q (q (w 0x56419281990536 0x18944bd892912de 0x23a40b686b10d1e 0x214c466890309c2) (w 0x3ad44218845109a 0xf2420b41598902 0x1be4347842b08fa 0x213c293884b119a)) (q (w 0x1e141cf80f31e2e 0x21240ac8493120a 0x211441a884700f6 0x4b40488eb51086) (w 0xccc429407b8902 0xe7c58689050f0a 0x213c21583df082e 0x1a3c78b86f908fa))) (w 0x1ec40588cd0202 0x211441a88470902 0x4b40488eb51086 0xf7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(10,12483739734),(11,1425454),(12,7708172398800220013494626989596701),(13,1094503917570801798),(14,130868802688602808906743815),(17,126455515504777),(30,119308287025286),(31,1572993),(32,623997044361407791259610415304),(33,14832722058),(35,9335137998014074421417),(42,71333560143779537324466315),(61,1117024663815462990),(63,70370489188366),(69,11678122127),(70,1491095),(74,136355549683790),(83,9335169526511544410281),(84,104580938887724695827374139),(85,76473745663680668939780273),(92,103366643605651),(97,9298240006267967611082),(100,106114683740217),(103,1058456974986158250),(106,139104932995265),(108,129206173704365),(110,1121528812594897041),(114,1099011912359174291),(115,4612231011162810408985),(122,1040432681274704047),(124,14351864159359312551942),(126,623997044361407791257462661287),(134,12483526811),(135,76473598089726430331855014),(150,1117024658714656846),(159,12886179930),(160,10470162497),(161,9187573047675850162344),(163,80273610948643),(168,1040455770817527976),(169,94018043199622),(170,98416089710726),(171,124804368777350),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,194621209362531),(181,828762948562706598),(187,38689869442725882091987023),(188,16912449601),(190,792729753027223687),(194,5821333838919515698717910599327758),(199,819750800968704134),(200,284752808613771781502900035606),(201,1035923583082487942),(202,1035927981128999055),(205,1819518574713471015),(206,111829881547431942942285874),(207,113652604392412726822567977),(208,626472924366146514227314466984),(221,2170465435547780508135207559380998),(222,1040455771153162409),(224,9187568552324171129008),(225,9335151511563212128460),(226,2150183021712667094620374800023562),(230,9334894775043940892811),(237,837765199746654346),(238,1053937981860438154),(239,1053944578930204810),(240,1053944579064422538),(243,1121529912375042229),(259,8276139231400080858977336694308914),(260,3288653839),(261,1612380482799722566),(276,1117027414004105365),(277,13208337187768711700553),(278,4722911480553876881456),(279,136902151209141),(280,13577348635934796931113),(281,4722884455657577725994),(284,18777373906752779452688152241375428614),(298,287236849089221411937397956634),(305,1080969475564880016),(306,131951865233473),(314,8966176069101918019757),(315,757657087291571744494617780242),(316,5132063721132225743674323850657969),(327,837769598330101906),(328,1089973376620331187),(329,1089971177462849682),(330,1089973376486105234),(334,1179726),(336,134702725259445),(348,1139543212648169648),(349,103916131229862),(350,1085495617529675945),(351,1558366973212573755),(360,139104597278893),(365,109411771653779054783848495),(369,767614105377007611212613206030),(386,32340979549718945017839630),(387,96768163962895),(388,16107044929),(389,76171477090079192823234716),(403,102265118662742),(404,3210102802479558344718),(405,7707939644313202640124046998339644),(407,828762948562706567),(408,1139543212647907473),(409,73446966471072129072193565),(411,846779546028187787),(428,810744151738220686),(431,136905371951218),(439,869297544769151121),(448,14794739153262386675778),(466,247607957310063223079140941863),(474,1135044011537080521),(476,6494010598407284031622),(478,1896063275637334054),(487,1558304301049856011),(488,9298280541963685331113),(489,827043686533867342118183862342),(490,1085495065290580110),(491,15705284811),(500,9335147007963584700620),(501,129661279064764051601571852),(503,1121530462130905259),(504,129207784546474),(506,2089306092920087690501150726103057),(512,1094478076094898330),(513,1135039612953878729),(523,247613398288011824690650169360),(526,6899906538517992652950),(529,130304678666394),(540,188022327369750),(545,133605495578802),(546,133605831123122),(548,1135041812513890484),(550,8965964399368870363290),(551,6936786505969716838540),(569,136354006204621),(586,131949113770067),(587,8929070911222122463402),(595,194620672491619),(596,194621209395299),(597,136355079839911),(599,15705358563),(600,16242229475),(601,16242262243),(614,128106460790951),(622,132502963167313),(623,16711885004),(624,3408000),(625,136902151209143),(628,13282196226605859799080),(630,93469629595694),(637,2353044271366085089298874074783786),(641,9150670557827942711496),(649,1085496716772851885),(655,1121529911972421813),(664,1058458625931436205),(670,8966158076141804273692),(672,1139543211641249949),(673,105562780467225),(680,104584701487576381735501911),(683,136352328237113),(698,1085496718450770129),(705,100949254004974105169363023),(708,12886081600),(716,108202661326189092844003375),(718,1360184405452513294),(719,2535600817311215543840439949131810),(721,13724936101522781667380),(722,132505916866705),(728,76473745650166570851860680),(732,131954281152537),(741,73147502307052189104947339),(746,1094477526137757862),(750,12765664862997775466522),(757,8560307169275436130368),(758,9187573052623585460403),(765,11677589519),(767,134706416558269),(768,6826106051974229491854),(773,3539072),(776,12765664863547799822362),(778,12618090910408099020822),(780,14351864145614343323654),(781,13651153631026661179442),(782,14315123789751604543522),(783,14942159955973048975366),(784,15089733908562725388294),(785,123616354679158742884614178),(786,3449143),(787,1616823056242884630),(788,1292559484488826894),(789,3547451),(790,3383424),(791,869293696008650908),(796,12618036865563303231567),(797,576529479565672540),(798,3350817),(799,1121502422705299632),(800,3187043),(802,6494033123002691993736),(803,56826413437437686706446470),(804,58337496915970829881565356),(805,1400667868462891030),(806,8560329705972183711912),(807,136905372827817),(808,75264635322574957228515506),(809,1121528813870096557),(812,69520318997290987234385962),(814,3547439),(815,9039999098385983758502),(817,2810167),(819,31131869222130632009891854),(822,3547447),(823,869297544769151130),(824,576493741612089370),(827,1049439880529387670),(828,563016481593065532),(829,1121523314097201318),(830,80273610948675),(832,788225053955334286),(833,842269349196734606),(834,3547457),(835,1121528813870399688),(836,16617195854582279560451134473835200518),(837,14942313105852063088706),(838,80273610948709),(839,3514715),(840,15052993570294320398402),(841,1035926881885814886),(842,9187564044322335940742),(844,1089970077414260850),(845,316946806196426601916638249030),(848,2744448),(849,576493741612023834),(851,2028466291749516060052333485178886),(852,3121280),(854,76171514204247570341306537),(856,3514711),(858,12765628834200420999227),(859,136903694680181),(862,8929061901822569136274),(865,1540294300318351379),(866,1080944184179867760),(867,810742502202245148),(868,1116991675178483832),(871,129758144512209),(872,616568194867789439816921628840),(873,13423141001),(874,9187347845152077373612),(878,1053922586415644778),(879,450583),(880,136352327213111),(881,3383659),(882,3416427),(883,139104932995241),(884,127558852591655),(887,8670987639222433071242),(888,1085496717980688557),(889,130307833077937),(891,1067423488014942256),(892,576511335945879578),(894,824254950418817166),(896,106115557072974),(897,105563586428992),(898,1121496924341788841),(899,57491139286466450171127546258141691910),(900,824254950418858126),(902,1360184397399375886),(903,11806479192865622130736),(905,3449209),(906,9003105606937009922230),(907,1090000867430719627),(908,132506990280860),(910,36574249208860685067567129),(911,127008761258150),(912,1396163716999209010),(913,9298276039463033012434),(914,101167352135815),(915,8633913992245169733770),(916,1062978719844114637),(917,127558852821201),(922,76171292834334579537576138),(923,12765561280206010277917),(940,80273610948632),(957,74962367014719950362837190),(958,116009685147786),(961,1572942),(972,638993),(973,1121528813870252205),(975,819754099772031030),(977,837768498281513018),(979,864771402066083904),(980,38688983926947801589170246),(982,98967590600782),(983,98967590625448),(984,98967590600790),(986,98967590600794),(987,1504311682318065711),(989,134156727894228),(991,98968060395688),(993,2842752),(995,4722848418613416312911),(999,1135006073687965820),(1003,9335169527061300125869),(1006,6936818045462168944774),(1007,134702725243034),(1008,136351656386614),(1010,842272097908883612),(1012,1058448728716075162),(1018,9334894773395344654475),(1031,837755300987248698),(1102,1080969473349263407),(1103,1360149213027319825),(1104,132504104575133),(1105,2941231),(1106,9150666051479267770566),(1109,1094503917638443206),(1110,1139541010403442861),(1111,9335169527061300281544),(1112,113643749955257344492838937),(1113,576527280542253112),(1114,869297544366366874),(1115,3481959),(1116,100617260703894),(1117,3088512),(1118,8633923006042299809964),(1119,12359895052267089952816),(1120,576522881690370096),(1121,3547423),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,37783101309046414865981457),(1125,1094478076094898346),(1126,3506304),(1127,2351232),(1128,2482463),(1129,76473708756678421620678839),(1130,1094477525801844870),(1131,9335169527061703000269),(1132,827014676888993624897587077134),(1134,136355885326525),(1135,1062978716488294539),(1136,1085496714558021771),(1137,851278747542053002),(1138,12323460918635668299790),(1139,1139543212648366288),(1140,3473536),(1141,1044962122311065775),(1142,851266649557827642),(1143,3481935),(1144,132504104657065),(1145,3514703),(1146,264946674421302480245042307086),(1148,309517351981630540618521722909),(1149,3416379),(1150,1139543211641364653),(1151,9298028310144627409052),(1152,27203930336646697224339496),(1153,3440768),(1154,16980353224),(1155,1135039063399211201),(1156,139102986444973),(1157,1040432131049119914),(1158,3481903),(1159,1914056233065955342),(1160,9150404794861318774800),(1161,3449175),(1162,9298239976027773534337),(1163,2596457950851484363688857282224150),(1164,2547999),(1165,576487143736918030),(1166,132504104575120),(1167,2810191),(1168,106114617548957),(1169,139101174358189),(1171,1040432131183337622),(1172,3416445),(1173,3514655),(1174,1139543212648267957),(1175,614090803668842158225796554927),(1176,14315123807345938333762),(1177,828762946549137542),(1178,869297544769192109),(1179,846779546229506194),(1180,1058448728581857446),(1181,1062978718233223343),(1182,1085473625686343855),(1183,828762948831117480),(1184,18136064257745605194104854),(1185,9335174031206992150696),(1186,1094504467595583658),(1187,3383631),(1188,3416411),(1190,1094503917571162290),(1191,936852637952909448),(1193,11142698173774585741350),(1194,2941271),(1195,139104395731117),(1196,138554572283928),(1197,1040432130981437511),(1198,1040432130981970062),(1199,76171514195240371220742273),(1200,1089997560506671187),(1201,1089976668779077696),(1202,13208413754460270542886),(1203,12322934004626561294353),(1204,1058470169864003759),(1205,869295345141883022),(1206,827014676888993628745944915982),(1207,3481969),(1209,129206173802669),(1210,1135039063399211180),(1211,777499493317219479498777313327),(1212,131951865233435),(1213,3449203),(1214,792727552393306248),(1216,9298010295746184970396),(1217,4722911480553876947000),(1218,102816753819802),(1219,129758144512204),(1220,16624574905800796888285198),(1221,8633918497494601515146),(1222,2028448958170856153064497570005007),(1224,3416435),(1225,73753441059974239602786450),(1226,1139514622124294298),(1227,136904768684089),(1228,255041945181199821217651351566),(1229,9150639005139001606187),(1231,8929264587446643253417),(1232,1121528813870317752),(1233,129207784136843),(1234,129207783759915),(1235,129207784038539),(1236,113643749955255696299327544),(1238,12214550551),(1240,139102985822269),(1243,1117027414004408500),(1244,3481963),(1246,139104060407989),(1247,103915594293390),(1248,1058448728514699406),(1249,9335169527061367455956),(1250,11585073225236054728730),(1251,9335043388333347782801),(1252,8633913996085943459883),(1254,9003105606937009897652),(1255,10470252679),(1256,132506722107501),(1257,132506722140336),(1259,1139544860908855483),(1260,8855301948225745174700),(1261,14020088508102268911676),(1262,1058470169796780186),(1263,120960776306833),(1264,98416425255046),(1265,3449191),(1267,16174973137),(1268,136352328261805),(1269,71333707672649395509747776),(1271,9298280542513307254996),(1272,113643749955257344492765209),(1273,930969599781064652067789275161),(1274,66498447197157976588845200),(1275,1103487474238668968),(1276,9187577558973267247304),(1277,1121515066820534441),(1278,1914089222441615402),(1279,8486326530506415587462),(1280,12953493680),(1281,8523206506205483950226),(1282,102815948316811),(1283,2028466290842674116885172300431366),(1284,8154415755863763951803),(1285,1116998823077920948),(1287,136905573728361),(1288,1094477526070542490),(1289,8966176069101917806726),(1290,12953518253),(1292,1094503917571096746),(1293,1139547611231781084),(1295,954875282531164297),(1296,14564253830),(1297,1094477526070509718),(1298,133605831188693),(1299,136905573990569),(1300,1094498968359362743),(1301,563016481593032760),(1302,139104597401805),(1303,38690090862199362336251929),(1304,1540279456911474713),(1305,127007620407462),(1306,1099011915513651410),(1307,1121530463808970968),(1308,869285997279043599),(1309,9150454358654328373421),(1311,1121528813870252208),(1312,576504738070708238),(1313,129758144512221),(1315,134702725243050),(1316,1278096),(1317,7674746351356946292876),(1318,1094503917638443208),(1319,1085495067505270953),(1320,114852675792886373922201692),(1321,1040455771018903687),(1323,1292563883072307222),(1324,1121523315976634537),(1325,9187577559523492823249),(1326,12953550905),(1327,139104530301141),(1328,134702188298408),(1329,12483518599),(1330,1085494518957400233),(1331,576509136654090262),(1332,106115221495953),(1333,1067482319471329453),(1334,576509136654090295),(1335,1288072925882269703),(1336,851282596369686674),(1337,1035925232752582790),(1338,576527279736946744),(1339,127558852821192),(1340,576493191252230170),(1341,576491542320398358),(1342,4722911466257004249113),(1343,129207784259722),(1344,13208413754460270772294),(1345,12952477745),(1346,563012083009781840),(1347,824256049930616982),(1348,1932092624492609558),(1349,1135043461982617793),(1350,1121523865061089449),(1351,1080994218401956011),(1353,132506721984685),(1354,1044962122311065769),(1355,1121529913046130869),(1356,112163810771143),(1357,14564352151),(1358,1414180314800414762),(1359,1085481872359030957),(1360,1080992019110232231),(1362,66498742309026112384155788),(1363,8117490716677812420753),(1364,1139539913106481325),(1365,1558296054712582203),(1366,1139547609687875765),(1367,14765719633),(1369,132505111371949),(1370,1121529914053157077),(1371,16617114724944771795730637837180223498),(1372,990895282651824155),(1374,32040297801453765893636102),(1375,106114483200145),(1377,1558314196654506013),(1378,12765709907790410670109),(1379,6936818046012461826194),(1380,576504738070741006),(1381,1053937981860438159),(1382,601692661014597148005957599258),(1383,15089733922307694616582),(1384,103366642786331),(1385,8929070911221921120426),(1386,37783396502000237560561704),(1388,563012083009585200),(1389,3039579),(1391,1062978718367301770),(1393,792729753094414482),(1394,1094477525197996179),(1395,1139543212648317132),(1396,16617195862012337906097615151594356742),(1397,2028466291749552967052931537059858),(1398,14942272563556993163270),(1400,8117522258919379148940),(1402,8855306451275415355536),(1403,15385161086953331720252),(1404,132504104689837),(1405,117109666349102),(1407,108202698242195238399959087),(1408,132504104698001),(1411,1085495067505336465),(1412,76171477315286115515269330),(1413,1094503917571096749),(1414,14832697501),(1416,1504253408134668358),(1417,34760233285634986286137366),(1418,132504104665233),(1419,7674768884196946591880),(1420,819750801304248454),(1421,1139516821147566234),(1422,16617053865335653605904364093481017350),(1424,1089975025887764626),(1425,8929066404872709161106),(1426,576524531696156754),(1427,2028466290842674116885172300505094),(1430,96718677800186443045756969),(1432,842273746773524627),(1433,1139514620849135674),(1434,842273747780214938),(1435,76171182131347188388020378),(1436,1139540462862180509),(1437,1139539913106366621),(1438,626472622208523650349258932396),(1439,1121523315305275561),(1441,102816485294234),(1442,1080962878159519856),(1443,12618090910408166268950),(1444,12618090910408166268998),(1445,8965964399368870273158),(1448,134703127953589),(1449,1139544861915709645),(1450,1139544311153000629),(1451,13651108582384393183282),(1453,16241279041),(1454,139101174341777),(1455,76171514204262965718819000),(1456,1139547611231748280),(1457,133605831155925),(1458,1040428282691068039),(1460,1490967),(1461,1058449279075868826),(1462,1094503917571219660),(1463,1085463729074946190),(1464,139102986346675),(1465,1121528814138884313),(1466,1085463728604979342),(1467,1094478076094660755),(1468,106115221594269),(1469,7121294492848293650486),(1470,990895282651816076),(1471,8892393607401084952716),(1472,139102986313901),(1473,1139516820879220912),(1474,1040428282691272873),(1475,7121294495598012334134),(1476,103366643761299),(1478,66498447057536491931697290),(1480,846779546028138630),(1482,1950085030084952078),(1483,8966135548799832473746),(1484,1040432681274695830),(1487,8523413684433464967302),(1488,106115489996969),(1489,1040450824424702118),(1490,8855274904080005603375),(1491,111829918476942290041921591),(1492,1878064824006098994),(1493,576487143736950822),(1494,11437499272096421175334),(1495,1085473625619234989),(1497,127008760782983),(1498,1121528813870399654),(1499,1139531665762648237),(1500,13651113095330943262770),(1502,1139547611231699156),(1503,9664061455),(1504,7674638246272043442191),(1505,12322888959833724805134),(1506,69520614073150672412409991),(1507,13577312602188029632529),(1508,4722830383871055749134),(1509,1540279456911474743),(1510,66497856752715635302170762),(1512,9187577560622870315190),(1514,1085496717980573866),(1516,100954161410866409458188302),(1518,105557411618831),(1519,8929021365024385925136),(1520,869293696008708238),(1521,7121253958802984001682),(1522,1121515066753458342),(1523,810744701695393960),(1524,846779546095444138),(1525,846779546095444141),(1526,9335169527061367193780),(1527,864790096045736000),(1528,9298276039463032791218),(1529,9298244509318241452204),(1530,102816283992218),(1531,127008760971398),(1532,1094503917571063974),(1533,1035933472713662528),(1534,1094503917638443174),(1535,102816753819818),(1536,101716571013289),(1538,76473487157030168680571050),(1539,14832787602),(1540,6862977020473640075402),(1541,1139539913509134509),(1542,1139539913509036205),(1543,5111711971772919562686222809907348),(1544,931007081019916751981895352376),(1545,12322906976431257542726),(1546,12322906976431257542670),(1547,9187532497135450030186),(1549,8707921672960839467182),(1550,106115490046133),(1552,1139547611231781052),(1553,819711762869313590),(1554,8486321992267675230262),(1555,53199082445646305766228104),(1556,106115422945461),(1557,2028466291749516073564784185065478),(1559,833262699832221838),(1560,1058470169796796554),(1561,106115422920874),(1562,58337644507940566846529706),(1563,138553297805468),(1564,136902151110825),(1565,1135025867313455260),(1566,9298276039463032750258),(1567,623994626140594960057253593254),(1568,139101174456496),(1569,1040455770549117063),(1570,6494042137350181625991),(1571,14228791441),(1572,96768768532615),(1573,1058470169930997930),(1575,1085496717980590253),(1576,9187577558973266985127),(1577,1121529913448792245),(1578,74962367014719950362878150),(1579,130303873360038),(1580,579425760714622238660811366566),(1581,1053944579802652841),(1583,98967926169768),(1584,1139516821147680944),(1586,1121528814205984944),(1587,4722848418062922276878),(1589,1121523313090617513),(1590,12765628834750780792858),(1591,128105185681579),(1592,1139544860908757149),(1594,1121523315976298665),(1595,8523413671788208767118),(1596,116562394153159),(1597,108203104088588605979025455),(1598,76171477315281164491440278),(1599,56221839824645732097507474),(1600,75264155684704996470218931),(1601,8892398125847945208020),(1602,8929075414820608778354),(1603,1121502422369714342),(1604,136351924822074),(1605,1117024664621293736),(1606,8671010152272834715817),(1607,106115154387089),(1608,106115154436265),(1609,70428415436174596618125454),(1610,131955691233424),(1611,9298212923638247186507),(1612,9187564043223428407462),(1613,1139516820946280621),(1614,96768768655499),(1615,8929061902373466046630),(1616,76472675504789025985822864),(1617,132505177284623),(1618,128104850071694),(1619,73146875099735434166681735),(1620,70730536080009972552138919),(1621,6936818041062713122950),(1622,8892199938323725557814),(1623,7121262966551994310710),(1624,13208386729564038815782),(1626,58337607596433073048486056),(1627,13208337187767973437478),(1629,224308023345251),(1630,14027415690),(1631,599232499111769452597506064552),(1632,1135033558256771143),(1633,101167351849095),(1634,75264635363083714307678375),(1635,4929100957977402469016370397888576),(1636,9150666051479267508390),(1637,9298276032309361516649),(1638,8707921672960638042284),(1639,73450951463264431780536494),(1640,134702255218834),(1641,1121523863249158325),(1642,1121523862846480534),(1643,1094475876803190950),(1644,9298240006267967209642),(1645,5111781311528574055189794104475704),(1646,9150639029324163661929),(1647,12765628834200420999194),(1648,13355924648408021327914),(1649,85772310077578),(1650,130302598029450),(1651,7121294495597609738408),(1652,9298280542513239957673),(1653,9335137998014611202235),(1654,8892389116999019921579),(1655,76171477315281164759933111),(1656,1058452027049615526),(1657,623996742166819330510323900585),(1658,13651113095330339184727),(1659,133602743779496),(1660,7121253957703337853062),(1661,124806650757288),(1662,842273747646120104),(1663,98967590600871),(1664,810742502202335366),(1665,869297544769167533),(1666,1089950282312196177),(1667,130304208887976),(1668,153825742750172195952898288657786420150278),(1669,7121289990348647784615),(1670,9150675031733708955702),(1671,869298094524981417),(1672,1121502422705234089),(1673,1237131),(1674,12618090910408166268953),(1675,108203325485551235583762502),(1676,113643749955257346237980728),(1677,1058449279075877039),(1678,6899906535768945041562),(1679,842273747041968275),(1680,842274297670353043),(1681,1094477526137757831),(1682,6899911046515666509959),(1683,103367622207080622914215958),(1684,1139532212162674826),(1685,136903225057464),(1686,9298262511619103187123),(1687,56524108186546137139044491),(1688,824254950485975175),(1689,828762948696760467),(1690,846779546565165203),(1691,8670987630975357599883),(1692,465521978842596042451436535976),(1693,9298240006267967250602),(1694,1040432681274720431),(1695,8523238036351483216022),(1696,9298280542513306992820),(1697,6899906535768945041435),(1698,4192710258614144095408718211193115768867061794),(1699,11437499272096421175318),(1700,8375664084311025746090),(1701,1121521114201645228),(1702,1139513522210095258),(1703,576504187979350030),(1704,98967590600728),(1705,1053941280395296874),(1706,846779546028318867),(1707,133605830926517),(1709,10469466139),(1710,623997044324487282064853745838),(1711,1035891143395270746),(1712,136905372475561),(1714,9334921798841533825192),(1715,100953939833753197487767566),(1716,139101174423733),(1718,28455182449),(1719,1504245711217672239),(1720,12322888959833657655343),(1721,1396163716999208998),(1722,31131906138138427236147242),(1723,777502516148493539412450148399),(1724,138554573168781),(1725,96718788444595699669467183),(1726,109412398870107956040917039),(1727,837769598330101899),(1728,594274090083935937876026572940),(1729,15435874369),(1730,106115489980561),(1731,56826413437437686773571754),(1732,1099011913835569335),(1733,6899915548466227757198),(1735,846763051944345693),(1736,6863017558368784269427),(1737,62481180045575623294736281731837919280),(1738,1572950),(1739,1053969871388852390),(1740,74962034757126900354998410),(1741,127008760971407),(1742,6936818046012461826195),(1743,824255500577259655),(1744,1121530463808970936),(1745,9187573052624927580329),(1746,72846451650961772264423600),(1747,594281947880267333963476230187),(1748,132506990280849),(1749,599235521684581913951588434064),(1750,133605830836370),(1751,1396207697397170198),(1752,1396215943801528358),(1753,1121529914053157073),(1754,869298643206905942),(1755,544755279439176704206725947536),(1756,1179734),(1758,1058444880022667402),(1759,1121529912375124149),(1760,5111773884190569820362239156502682),(1761,106115422855313),(1762,8855473044873370263623),(1763,53199193202684586273915014),(1765,1053939631262097546),(1766,1139547611231649980),(1767,4722884429816101527578),(1768,76473708666583888749338806),(1769,1278038),(1770,116560313606293),(1771,136902151053457),(1772,76171513983568989845381297),(1773,73147133358658815983231090),(1774,138548935098393),(1775,16912711804),(1777,8929075414271926919334),(1779,601708681643106455508897849408),(1780,8965959893569615552647),(1781,138550948364315),(1782,16644276344),(1784,9298212957725321977899),(1785,1058470170803527819),(1786,9298244509318174482601),(1787,1414180314800414770),(1788,14564253847),(1789,8855504605810728960144),(1790,102265050841115),(1791,106115221528733),(1792,69520208325863988654358696),(1793,1094475326778867880),(1794,4722929496602325114972),(1795,1040455771018895529),(1796,139101174456504),(1797,63145348291008883589427089321730506872),(1798,15680196381248863199246),(1799,106115422937269),(1800,1134992876326314011),(1801,126451958202457),(1802,16644178040),(1803,16912449553),(1804,15704653930),(1805,12618117945200271351833),(1806,1179738),(1807,16241623154),(1808,16174948508),(1809,98967590600860),(1810,138548935262332),(1811,133051377123442),(1812,16912613500),(1813,16241524850),(1814,9187347844052834156712),(1815,131951865233433),(1816,7121294495597341245596),(1817,9150454359204419666040),(1818,75264524470952838343073969),(1819,103371643597287042329468950),(1820,16107044881),(1821,100949475365900790123339790),(1822,22951780374),(1823,12483526714),(1824,1504246261309030447),(1825,76171182140359338062487722),(1826,127005674012840),(1827,128650981490777),(1828,102264245534749),(1829,842273747645841542),(1830,74962256293718160435437736),(1831,126454307012633),(1832,869291496851210408),(1833,1085473625350701102),(1834,14161207430),(1835,16107405424),(1836,1414224295265525786),(1837,16912449565),(1838,1058442681200779406),(1839,58337533795941580073476154),(1840,131951059927065),(1841,8929264569304701395113),(1842,138548129792029),(1843,106115154485405),(1844,126450683011095),(1845,12766200846878434131994),(1846,1085468127255675049),(1847,126456722677824),(1848,133605830647955),(1850,100949254004974105169354799),(1851,639041),(1852,9150449852305317871766),(1853,39881059090166605439738300584648867976),(1858,616566985868164852638690050230),(1859,138554572284025),(1860,12766281934764289785882),(1862,136355549028477),(1863,1558296054712647739),(1864,157240564826126),(1867,128653330300993),(1868,1573020),(1870,9187573055923462799541),(1871,9664208912),(1872,1179713),(1873,1278042),(1875,136903694753961),(1877,138555110064257),(1878,136902151102633),(1879,109412398870107956041179215),(1880,12886081614),(1882,136355549028430),(1883,1117024664687747178),(1884,10470162522),(1885,1117024664419311718),(1887,138551351279740),(1888,1278030),(1889,15704752234),(1890,235846989168654),(1891,74961887138106423735156814),(1893,16241918066),(1896,8486322008206566809616),(1897,9298244509318174711965),(1898,73450877460084016599351430),(1899,8633859946850014077069),(1900,8965964399369407144070),(1901,1022419930287661190),(1903,1121523314097250473),(1905,1044962120432033961),(1906,842272097640358027),(1907,737345),(1908,126453501706305),(1909,1360166255524700202),(1910,1360130521396797482),(1911,9664413761),(1912,12885639197),(1913,7121285484550131253393),(1914,76473745663680668939722921),(1915,1058448728111824942),(1916,1094478076094898315),(1919,56524034381555443589898378),(1920,133048558084119),(1921,103370241644737440403423254),(1922,6899915548465623580718),(1923,96768432914478),(1924,9150449854505146450074),(1925,105558955261975),(1926,12885426193),(1927,1878051077896093722),(1929,1040455772025577647),(1931,4722884447410435317786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac422f80d30ec9 0xe9c1d08843119a 0x1fcc1348a7c82b3 0x12842258d890b1e) (w 0x23343478aab1016 0x210c216884f0852 0x1ba46b9416d908a 0x11b43f98ec705ca)) (q (w 0x17020ccc8510eca 0x36242008b350692 0x202c25083bb0332 0x2aac3c2838b01de) (w 0x1894098845f08fa 0x233448186b10d1e 0x34c428846d108a 0x5b41c488430eca))) (q (q (w 0xf741ef83e50eca 0x10ac4278159082e 0x20d44238429085a 0x2444288843108a) (w 0x5b62368a3082b3 0x56446686b10eca 0x210c426812d00f6 0x1ee04a8eb510a2)) (q (w 0xcca04ac23d0ab9 0x1ec14e412d890e 0x355c0bf800c80f7 0x25a402b8d37137e) (w 0x7542568a1914fe 0x33246cd8c7682b3 0x8f630788528333 0xdd214dc2f50f05)))) (q (q (q (w 0x4dc3a0429d8e02 0x1d9414e825105cf 0xba60e58680853b 0x1eb214ec29d0f05) (w 0x4e441082fb05f2 0x1ee03d829d0eca 0xb9a14ecbe10445 0xb9e03d87ad14d2)) (q (w 0x1ec1b9834b1d81 0xb9c6ff8ec08667 0x1ee3b2807b0666 0x1d9403d81391041) (w 0xb9e358846080f7 0x17d2199c377007d 0xd1c5db43678d52 0xe3e01f88cc86f7))) (q (q (w 0x178c24d8b5309bd 0x3bc240847a872f 0xd1c456831f0c12 0xd1419d8ebe8743) (w 0x11fa1ddc347074f 0x2fd407783a1192e 0x120475b86f88743 0x338444786091842)) (q (w 0x7d41d086bb1372 0x1ec1dd831d036e 0x128c1448bf501de 0x1f8c0b489528743) (w 0x338c6708a231112 0x124c0db81c711a6 0x22b43048c21063a 0x2fd403d83470fea))))) (q (q (q (q (w 0x26e435f865d0512 0xe9c18e43bb8d76 0xeec4478ce1036e 0xa2403d86bb1372) (w 0x116420643bb8946 0x230c1e4c8f3025e 0x1fac37686eb0106 0xc740db81c719c2)) (q (w 0xf2c5fa80ef074e 0x128c03d8863111e 0x1e3c09a8de6874f 0x124c636847d11a6) (w 0x22b43048c210902 0xe841dd83a7068e 0xa245fa80ef00f6 0x234c09f43a1895e))) (q (q (w 0x22b43048c210926 0xe9e1448871068e 0xe841ddce711b59 0xe861448bf5074e) (w 0xfc00b889d1755 0x7cc04782f50142 0x2fb424e81b703de 0x22b43048b891aaa)) (q (w 0xb3c0058007068e 0x2fd405b82d502d2 0x1d4c6e1803e874f 0x11fc4a4813309c2) (w 0x22643cb83cb085a 0x41c1d38863111e 0xe9e5fa80ef00f6 0xfc75582f51269)))) (q (q (q (w 0x10b423f894909c2 0x218c44788990796 0xf7e5fa80ef00f6 0x1fd44568d290c11) (w 0xe841d383df068e 0x138c09f43a797ea 0x22b43048bed0926 0xe841d38871068e)) (q (w 0x2fb42718ef0874f 0x7ec6208ef087bf 0xf7e3c4834707be 0xdd41f0cee71049) (w 0xf7c249860903f6 0x24221efc3470742 0x138c46943e58926 0xe405243e7868e))) (q (q (w 0x5c041820f113a 0x6dc0e381ef03e6 0x7be0aa810b0642 0x31b442d8f171115) (w 0x24140f781cd01de 0x138430589490cba 0x1ec240849d0926 0xe9c1438347007e)) (q (w 0x5942f383df0742 0x236420441cd82c2 0x23cc250840f03df 0x320404188cd0743) (w 0x2fa42de801709be 0x12cc0b2803f070a 0x233453b83a0874f 0x112c57d85050106)))))) (q (q (q (q (q (w 0x1ec1c485b117d2 0x7ec2a286070966 0x18240b281611a0e 0x2ea427043a1868e) (w 0xf7c01f83a0882f 0x5840b285e707ce 0x11fc1e786888743 0xe344a484850906)) (q (w 0x1ea427087c70726 0xa942c743cf8796 0x72c62543df8566 0x130e1798d0e8897) (w 0x340c2618d3906e1 0x10b41e744c38672 0x1b740a3868d0cfa 0x34004869919b2))) (q (q (w 0x179c67b87af001e 0x2d143078cfb0f62 0x12d459241478f6a 0x53c28845278976) (w 0xde41e745298296 0x14a421687a90a4e 0x149e1e584e10dca 0x399c0db84970029)) (q (w 0x36d4292850f06e6 0x2b14293885d0f0e 0xf2c27089490dca 0xbe4693888c8a53) (w 0x399c1b98b690ede 0x1ac4561878f0696 0x10b427088cd1292 0x20c097452f90b6)))) (q (q (q (w 0x3bc2a9c0170a8b 0xc7418f855583aa 0x2d1c3f08d471912 0x2da416b82f90546) (w 0x1d522cbc34b06e6 0xb5c17c8795122e 0x1e041388df68b77 0x16ec1b983250672)) (q (w 0x165e2cb877f01c2 0x16ee097840508c1 0x40406685c588fe 0xce41528781059e) (w 0x165c1778e6706e6 0x2b1a2cbc42d1586 0x203467e83391b3a 0xbbc73387870032))) (q (q (w 0x30cc2aa89848b8f 0x5419c8b6906e6 0x1ac431285970b8e 0x23ec4a489291256) (w 0x14bc27088cd1206 0x387a00ac1470a52 0x2f7c00b45299cce 0x4bc09980831402)) (q (w 0x14be070836101e6 0x13642aac38b09a9 0x11b40738cdb08be 0xbe46b9889702d2) (w 0xd2c1b9877305ae 0x2004070852f0f26 0x24ac35886250a52 0x5442f88cd1206))))) (q (q (q (q (w 0x355a00ac1470bce 0xdcc1e7878d0a7a 0x11843bc878b0722 0x38f427089491586) (w 0xf7a073c8cd0d62 0x39e07383730852 0x378a1e7ce671ba5 0xdcc3d8833d0346)) (q (w 0x2922294cdff06ee 0x14be0d187b104a2 0x327c77981330e85 0xf3c29487870a5e) (w 0x30d41bb43cf86ee 0x14a60ea824d17d2 0x374a297c3271ba5 0x14bc580853d867a))) (q (q (w 0x165c09c88228b2f 0x383c3d845978ece 0x171e2978dc3191e 0x20c10788d1025d) (w 0x3bc5ff81b700f6 0x1f6c1138b69130a 0xdcc2cb8a010496 0x165e2e3852f0672)) (q (w 0x1ec412b853d06e9 0x14be2978dc30b2e 0x2a9a29ec9fd11d1 0x14bc6ca45978922) (w 0x171e19e83208a5f 0x15ba297c52f1b71 0xaac66945cd89de 0xcec11f8be88ba7)))) (q (q (q (w 0xbe462945f3838e 0x185e015839a8c0b 0x190e2ef89f70bc9 0xd9e292860f06cd) (w 0xc7a33ec0bf0865 0xeee1418d570776 0x1a060ff81fb1a35 0x6561108195043d)) (q (w 0x88c26983ad0c2d 0x134e277817f0b9a 0x2682344c2e51165 0x282a224cda10892) (w 0xcf445083731b6e 0xa0c603858e8d1b 0xf2c29e40e581ca 0x14f61e184088507))) (q (q (w 0x39aa354c4ad0e55 0x26b409746bb92c6 0x1ff42168cde8daf 0x1b7640087f70fe6) (w 0x2f2c6a385c9174d 0x244c35f866d01c2 0x1ba621686b912f6 0x8441098da71749)) (q (w 0x1bb654088288dd7 0x200c30989a90ff5 0x160e35085828df3 0x317a37fcb470fed) (w 0x1c061ba83730356 0x18ea396c39114cd 0x6ac5a247798b2a 0x181c1b98375055e))))))) (q (q (q (q (q (q (w 0xfc249835307ca 0x1eae7558e2f0f17 0x1dc23e5c4c11101 0x2de45a247ab8f56) (w 0xfc55f8dd712be 0x1eac72b878b1cc2 0x285401f478b8ee2 0x1f462568a7e8f57)) (q (w 0xb3a3e9c46d1165 0x5ec67e8b450556 0x1f6e09a882c8fb3 0x1f641a287910676) (w 0x1f8e132882c8fb3 0x1f663ec81870fb9 0x1f7608381090d89 0x1f660c387d91cae))) (q (q (w 0x17723f5cd0b1a69 0x4ec41647f58d1e 0x2f8c423c74d106b 0x17cc32448a7810a) (w 0xa1c5f1864982d6 0x2572454c7d904f6 0x22a42dc48d19766 0x1f663ec82d50ee2)) (q (w 0x2d143b882f30b71 0x89404282669153 0xbbc2dc4267993a 0x16e2454c7711152) (w 0x27a2469c77105ea 0x71c18e88d30676 0x22a63ec82c91152 0x24d45a248d3859a)))) (q (q (q (w 0x1f743c887db0672 0xc8c469817b030e 0x229c77f47dd9152 0x9ec1658225043e) (w 0x1f763ec8d1f0fba 0xb2c11280531dfd 0x8745f187da914f 0xc7419b80530f22)) (q (w 0x229c19043378642 0x1f6e3ec87dd063a 0x18b44ca87111821 0xb343b8817b05d6) (w 0xc6418a88931152 0x1f763ed882d007e 0x6243be84af1451 0x1df60e981d50baa))) (q (q (w 0x1f7419c896b06b1 0x1f64454877d038e 0x16e43b8477d8fb6 0x86c10b816a8b73) (w 0x85e3ed88a90efa 0x1df63ec80271721 0xa1c13d8be30b71 0x1df44548223059a)) (q (w 0x1fac2dc477d842e 0x85c3be81870d8a 0x85e3ed88a903a6 0x2d123bec52710d5) (w 0x5ec66287eb0566 0x1f644f086c5059a 0x1b1645482171a06 0x2f8c68883150439))))) (q (q (q (q (w 0x9c166827b19fa 0x340c3628007005a 0x16e410b88a90fb2 0x1f6e01f84e08d8b) (w 0x26443ed8be302d5 0x34dc44484a50afa 0x1b1400588810962 0xb3413d82691122)) (q (w 0x5ae45485d50b26 0x1f7659f8df91dbd 0x2143a68c391069 0x5ac2f081af043a) (w 0x1b140e987d90fba 0x1f8a0b5c8a9042e 0x5ac67e8d1d1a06 0xb3436281d3062e))) (q (q (w 0x2c19b416b9152 0x9ec362816b03a6 0x9920b5c8a9059a 0x1b140e983230212) (w 0x20b40b587d90596 0x33145238b44843b 0x5ac0bd821d1a06 0x22a410b86c503a6)) (q (w 0x1e3c09a882a82d7 0x8760b4891a842f 0x9964358101102d 0xdda18bc1711ae5) (w 0xcde17a84e31bb2 0x32d2362c2491709 0x5ec32447d999ce 0x5ee2f987d902c6)))) (q (q (q (w 0x361a261c2ef0985 0x340c11f81c70676 0x44122817a8c93 0x1cf20bdc4c30c92) (w 0x5ee0bd84c39d3e 0x35c22f86631a8d 0xb743b9464988da 0x22441af88968cc7)) (q (w 0x1ba3ecc60f0c1a 0x12e05180a50096 0x2c5a0d3c1a70135 0x111c09147dd87da) (w 0xae40d788e68fd7 0x181c5238ad2906b 0x2e142588c309127 0x27040ea8247010a))) (q (q (w 0xdcc15187009153 0x236602b8cbc91a7 0x87c46dc2430f7d 0x1bda473c27b1cda) (w 0x241403d8609082a 0x17946a0816b08e2 0x1bf40d7824902f6 0x89c62f803f062a)) (q (w 0xa24197829d1a62 0x392c66182cb04f6 0x734250432f8592 0x242588c0b07ce) (w 0x34b427e84f709e2 0x34ac26f85e30bca 0x9ec1448383070a 0xe820e6c2c91c96)))))) (q (q (q (q (q (w 0x2ae21d0caa911fa 0x20c74c812f0692 0xfc46680171256 0xf9e2d883870196) (w 0xc5428d867b0961 0x16cc1c485390c12 0x1ec70483e7072e 0x24141d087bf0dce)) (q (w 0xb2c066827b050e 0xf9e14482c9005e 0x1b3a27bc89d1dd5 0x13dc05185b192ea) (w 0x29fc30581b70cba 0x6bc27984f90962 0x9ec1448d4102c2 0x182a33dc017007e))) (q (q (w 0x350c74c46f7972a 0xfc5df88cf025e 0x806100851c91ef 0x23dc051809b197a) (w 0x8433d8009039e 0x7341f380171986 0x392c164827b065e 0x1f741ec4905819a)) (q (w 0x73c47b890501b2 0x33400b867b0012 0x7341f380211986 0x9ec1648e4b065e) (w 0xcbc0e683e7066e 0x674421467b9c96 0x2114427884b1092 0x15fc5e189608fbb)))) (q (q (q (w 0x178c2508593081e 0x21b22bfce3708c6 0x15fc441888b1cea 0x20c74c852f161a) (w 0x264448988f30fba 0x1f6c48188cd002e 0x12cc26b8337007e 0xa2413483e70cf6)) (q (w 0x392c01782cb019a 0x7360e6832f0592 0x20ac164c1390edd 0xcbe1c886148597) (w 0xf9e04f81f303b9 0x1ddc2bfc1391065 0x19ee78188228c2b 0x123c1bd47dd905e))) (q (q (w 0x220e1a48e9886f7 0x2c3474c48f78c12 0x245e0e988e6920b 0x24964368bb910d1) (w 0x24d63a4872d0e85 0x252e396896108b9 0x21124a8ca89071d 0x1407149619c6e)) (q (w 0x20ca0e6c1cd050e 0x220a4b1c895046a 0x113c74c4969867e 0x25c6774882892d7) (w 0x25fe0ec89a3166d 0x18e00280630771 0x64e16984490325 0x112617b84f91a81))))) (q (q (q (q (w 0x64c17a8ee51d31 0x9ec2248005039a 0x2ebc74c41938512 0x245c20e8ee5058e) (w 0xa24224819303a6 0x1efa0c9c1cd04f6 0x73413d82d305ee 0xb1c69f80fc883b)) (q (w 0x3f60e68289083a 0x3f450283371d31 0x75428d40fd8326 0xcec380831c8327) (w 0x112651287ba883b 0xdda48bc5931165 0x3bd464f498f85ea 0x12c4666499d8346))) (q (q (w 0x8d4292882a9353 0xfc2af855912c6 0x26be12080169357 0x102a4d9cdb30f35) (w 0x26143d749b5882a 0x2ecc60449bb834a 0x272e0c48bf7000a 0xcda4eac24b06ed)) (q (w 0x179219bc4e3067e 0x69417f49e189be 0xddc0fb8d0093cb 0x7dc70149e9991e) (w 0x323c27183771bc6 0x138a4f6cc8705ea 0x35a43df49f786a6 0x2bd24fecc8f16ba)))) (q (q (q (w 0x472502c3770346 0x27a42714a0d81de 0x1b224f4c2f51ad2 0x2d7450acb450c26) (w 0x285e7558c8f1ad2 0x28761a882510c7d 0xdca11ec23d1099 0x1f3a518c2ef0576)) (q (w 0x1b263648a3d8c1a 0x21423ecc7d91131 0x4cc3a04a458c1a 0x228454f8785084a) (w 0x228447887ac9143 0x4cc3c248a19402 0x9643a087ad1cce 0x1ec450825304ba))) (q (q (w 0x22860e682d28f0b 0x38ca52ac2f5190e 0x307451ec339147a 0xa46f44a678d92) (w 0x347c0f880b89513 0x28440f889ba9523 0xa2416782d50802 0x26ee1a28e988803)) (q (w 0x1d663d381390eb1 0x3012368c4fd0da1 0xaf44e94a9f82ca 0x2a3c54f8548857b) (w 0x228645082cc951f 0x4ba54fc18105ee 0x1c0a551c6b31186 0x285c01f41418282)))))))) (q (q (q (q (q (q (q (w 0xfa61c383e88e07 0x3a624afc95f007d 0x121c47c462f8c5e 0x27ce30689f291f3) (w 0x18a0c9c6810325 0xcdc4f6406382c2 0x27b619f8a3c8d03 0x172a0e2c14b0389)) (q (w 0xb9432445cb80b6 0x229e18d88a68c93 0x1b4250bca67007d 0x2a3c2a346d189e2) (w 0x299e7558c10947b 0x8b2547c60f1c09 0x924269422d8c26 0xcae306832a89a7))) (q (q (w 0x364a553c1611b8d 0x3a1c66d4ab18c26 0x2a562798a949573 0x3aaa55dc1d50441) (w 0x27b401f495f92be 0x260e309898293db 0x1a023bcc60d0ef1 0xbc40d049e993d2)) (q (w 0x2a9e1208aa68343 0x2ae232cc03f0cb1 0x4040004ab98b86 0x2b060b687768003) (w 0x2b1e1a3834319f5 0xe2430383fb1841 0x169c27984f1158e 0x2b1e7718b6087f7)))) (q (q (q (w 0x1b2256bce0111fd 0xdcc1ba82ef04a6 0x184c3a64add9d56 0x12fc6704ae18ea2) (w 0x21bc3068870897f 0x20c72e801695df 0x18343a84af380e2 0x7bc4724afb8ea6)) (q (w 0x20d41298cf683df 0xd345aa42b98572 0x2b844ab8e52906b 0x26fc72948e595f6) (w 0x5c4728d850e06 0x1c43c2808300ee 0x255e03b801091cb 0x1d0c3a980e70029))) (q (q (w 0xb3c06680770e8a 0x399c6b48373054a 0x5c648895705de 0x564728785177e) (w 0x39e11f89bf06e9 0x5c0738e530029 0x260a00ac071177e 0x39c72848e588da)) (q (w 0x5464780710496 0xb5200ac7850bf6 0x33fc00487bf01c6 0x280447880e3801e) (w 0x7fc5bf45fb84ba 0x2c042fd895783fa 0x20722fdc42504ba 0x1e5257ec81b0c1a))))) (q (q (q (q (w 0x2bbc07b8e110c1a 0x2c062fd891c81ef 0xddc51882270439 0x394c00a898106ba) (w 0xbbc711421d9602 0x23c410e898186e6 0x23c44c0421d9602 0x23c410e8e311602)) (q (w 0x18a4097421d9602 0x28c416780cd02d2 0x280411382ef002a 0x2b7436482a51ca6) (w 0x23c450b8afd01ee 0x354207bc21d1602 0x87600886c7027a 0x17ec47880f71ad2))) (q (q (w 0x4dc6a840f79602 0x3dc73385fb0022 0x36f207bcb0111e2 0x51c3e7400d801a) (w 0x17ee07b87851aca 0xf0c1e5851d1119 0x18a6216847f0c36 0x18a443789f30ed1)) (q (w 0x1c4c2978e2b1c52 0x138448189491322 0xc8418e80ef04d2 0x7ec16b8bed1d56) (w 0x1c041ba83731196 0x3dc3c28dc30676 0x186c3ca46299c1e 0xf3c75c842d01e6)))) (q (q (q (w 0x24ac7128e27025e 0x33427088cd1322 0x3aac16682d304d2 0x281419f833d0baa) (w 0xbcc6478c9106e6 0x5470786290bf6 0x3dc6d543cf81ee 0x3bc6c745fb879e)) (q (w 0x386230dc47f08f2 0x7e430d83c30a3a 0xd3c1ba870103f6 0x149c5248e67028e) (w 0x14bc2708949085a 0xbcc3c280f71d1a 0x38ac70e82050bf6 0x18a60808ec48c37))) (q (q (w 0x387409b873b119a 0x2692363ce8d01a6 0x1db42ae889f095a 0x8b44b7890d0ede) (w 0x105411b8d6d1192 0x1cbc3ba87710ebe 0x219a116ce8d0d8e 0x8b429742379c76)) (q (w 0x1e141e780f7002a 0x24840a3422d8c36 0x324407b87851cce 0x24bc2568e4c8c37) (w 0x1b1e64883cf01ee 0x21543a2823710d5 0x8dc0968e48846f 0x1e32464c8e911de)))))) (q (q (q (q (q (w 0x1cc63c887311c76 0x23a446488ef0f0e 0x3a3400a87850d8e 0x5c30d83cf01ee) (w 0x643a746c7845a 0x14bc39881330e76 0x252449488ef046e 0x6627088e911f6)) (q (w 0x6245188cf1028d 0x186c3638019125e 0x1e1411680171922 0x3dc74683cf002a) (w 0x2ae42928e468033 0x12c4705844b0656 0x24a44a488fb064a 0x8b62f38e8d09c2))) (q (q (w 0x23641ec83831495 0x8b461e84af12e6 0x2140c482c71cae 0xb5c0f880e7043e) (w 0x186c500835d03fa 0x3dc1258d8513aa 0x6464783cf0bce 0x7c02b808e845b)) (q (w 0x1024207894f0142 0xdd40fe89730786 0x2b5c1b9405784a2 0xf461d432b879e) (w 0x253c0508a4b003e 0xdd40f781fd081e 0xbbc0a3825100ae 0x179c07b80150656)))) (q (q (q (w 0x1e141168019191e 0x399c55f8146807b 0x6464780f70f0a 0x28042ce8a3085df) (w 0x4b43c7432b802a 0x35f2225c869102a 0xd9c118880f15aa 0xc94225852513b6)) (q (w 0x15c72b83751aee 0xcac0a381e304a2 0x2434477803d097a 0x23ec372892912de) (w 0x3a3400a84e111d2 0x6464785e701ee 0x1e141e7822d002e 0xd9c723403d85de))) (q (q (w 0x25dc19285951456 0x94402b8a6706ea 0xcac47f814705ae 0x243447787131c16) (w 0x240c47d89491252 0xbbc01e84e111d2 0x64647822d002e 0x543c285e71d1a)) (q (w 0x377c00cc3cf01ee 0xbcc64785fa807b 0x78e3eb800c828f 0x10b424089490e6d) (w 0x1e3c42d890909c2 0x3adc4458869102a 0xf46b481e31aa6 0x8140a383cf01ee))))) (q (q (q (q (w 0x122c13c837483c7 0x3c3a116c90906a2 0x13846ad842d0796 0x1a643d187b50f62) (w 0x1e1401e822d142a 0x8b628383cf01ee 0x3aac6f881691755 0x28046b48a31044e)) (q (w 0x51c0f18507045a 0x81400c83cf01ee 0x425f8212828f 0x116423f4001837e) (w 0x20343c080f3025e 0xf2c20683cb0002 0xf3c00a82b71d46 0x252447d81470ae6))) (q (q (w 0x23bc48684e10dca 0x1e14466892b11d2 0x184c3c840019d86 0x2b8409981e38f2a) (w 0x2d7467b422d8e06 0x8b40004231991e 0xcac67b400181ee 0x182c479865d00ae)) (q (w 0x1e141028015119a 0x292464780f70e06 0x388a000c1470002 0x92c500803d1246) (w 0x5600080171922 0x324401e89230439 0x600a8001002e 0x640008d691c49)))) (q (q (q (w 0x33dc1144001802a 0xdcc3038ca10356 0xd4c24983e506ea 0x473380191c52) (w 0xf2c3fa8698802b 0x354c0808231119a 0x343d187b50f9e 0x1c0c6478abf064e)) (q (w 0x640008e67002a 0x61e780f70f0a 0x58c00082f51339 0x663078e5a802b) (w 0xbd42798b611cc5 0x38b4000403d8002 0x5601e801480af 0x3de1bb8d6900ae))) (q (q (w 0x417a8019066e 0x6600082f50f56 0x3de00082f501ed 0x6608980191cad) (w 0x51e3cb860f0f21 0x68c07b80571cce 0xbd419b83770f56 0x3082114c0190002)) (q (w 0x287464f83711bf6 0x5940b083511936 0x8b60008a5505ea 0x41148a5501ee) (w 0x38ec48f845e8463 0x221c03c8cc104f3 0xbbe307875310c6 0x118c2c28a950f16))))))) (q (q (q (q (q (q (w 0x324475385e1002e 0x3346438785035e 0x327c340837705a6 0x6411881471cce) (w 0x417a822914aa 0x8a43d580568453 0x6411881471cce 0x1e1200cc00105ea)) (q (w 0x28c466280170106 0xddc0fb80570566 0x246c00084e305ea 0x5a41598cc5002e) (w 0x138c0fb80571462 0x417a8377044e 0x1cb444042298032 0x11dc22e423190ba))) (q (q (w 0x19c447786b10812 0x10544338d6d119a 0x1cb4443874900f2 0x423184e3064a) (w 0x5c647852f0f0a 0x2a5411882691922 0x321c0d785e10b0a 0x68c16980cd0d5a)) (q (w 0x3a9c23182f506ee 0x1e1400c80010452 0x1e41c8827885e7 0xbcc39d8813101a) (w 0x3342c28a950462 0x118c64382d30bc2 0x68c35681af002e 0x8a46478c911d4e)))) (q (q (q (w 0xbd43c2833706ee 0x29fa00cc0190002 0x8c64bf8229839e 0x32fa13cc98f0001) (w 0x540d080571936 0x2ae00082f50156 0x326c58d89cf14e5 0x68c2da805718be)) (q (w 0x9e405588a118a2 0x400c89f705ea 0x68619b80008157 0xbd40c689e915e9) (w 0x68400a80ab0002 0x27f413042798032 0x413c8c87045a 0x5600c81a1002a))) (q (q (w 0x68400a8c9b01ed 0x5600c800105ea 0x31841a8803d00ad 0x2ac00a863f1706) (w 0x5600082f50032 0x7ba00cc6a11c75 0x3834474403d8d42 0x3de12683768157)) (q (w 0xddc0fb8e3500ad 0x417a84e31ac2 0x14c0314001802a 0x15e0008e98802b) (w 0x68647981ef1d61 0xe3c4798bc31d61 0x10946518d9512e2 0x7dc000856d081e))))) (q (q (q (q (w 0x2dbc00b865303fe 0x7dc28e856d11b2 0x2702116c1ff03e2 0x2dc43df4261934e) (w 0x9861308c3084f3 0xbce62784d30019 0x30343e88d7f1879 0x3472681cb0326)) (q (w 0x1472179c4ad05e6 0x90c2b682f5997a 0xc9e29b81cb11c2 0x15a2195c54d130d) (w 0x14d4367856d18de 0x47c74c433787e2 0x29fc4d18320879f 0x12fe6f58e888897))) (q (q (w 0x444086804d0249 0x138e607811e821b 0x15363af82eb1035 0x2d2a2b4c33d1415) (w 0x22b4304459d8692 0x72c3e845fb868e 0xff41f985188c37 0x18fe0d18a8687e7)) (q (w 0x442340c10d079d 0x72411246ad80a6 0x1c45df80170e4e 0x1c0e73886ac8d8f) (w 0x1cc6003800b0111 0x138e27187378196 0x10223c2cc9710e1 0x1e1e63683cb0252)))) (q (q (q (w 0x2b9a3cbc3531415 0x7fc50d4337866e 0xf2c28547b19b9a 0x2bcc4d787448fa3) (w 0x5f23ebc08300ee 0x22ec68c417d848e 0x203e041884c901b 0x5842578ca918b1)) (q (w 0x22ee2d78c70915b 0x236a086c10d023d 0x341c29048c98492 0x290c25048db8a32) (w 0x23c606b876c91c3 0x1fea48dcdc51099 0x255423048f191e2 0x12b452c88da923f))) (q (q (w 0x16ac54b8bd0925f 0x82e26c820a92ab 0x116c5e58c2311e1 0x75c133497788ba) (w 0x3be40ee88ca84cf 0xd246918ed892ff 0xc7c2288dd49303 0x6dc141498f823e)) (q (w 0x294042806e933b 0x354462381b10146 0x92c4ea8923069a 0x123c24584931b0a) (w 0x43f086f89247 0x19b4389831705ae 0x20c5e186a50d3e 0x4cc39c431785ae)))))) (q (q (q (q (q (w 0x59431746f98efe 0x26965c0849302c2 0x24da4d7c3911a2d 0x317c19040b98172) (w 0x4043c08985132a 0x26560d580ef01e6 0x276e07981010f01 0xdd24f4cd5b1bf9)) (q (w 0x1d6a4d2c351134a 0x292476080831246 0x230c489812f02da 0x120423d86bf0d72) (w 0x124c0008b690a5e 0x11ec2168e1e88f7 0x1ae66f684930a5e 0xd341b9899505f2))) (q (q (w 0x37b235fc4931402 0x1afc2c7842908f6 0xa8c5008493132a 0xd341b982f9055e) (w 0x12a23dc4931d46 0x2924025c257143e 0x269424e847b19ee 0x1afe249848b091e)) (q (w 0x282c50489db0d71 0x11ec75180011d4e 0x124c245848f0936 0x269423d8e230d7e) (w 0x11ee2498e990926 0x1aea245c5a7144d 0xf22247c03f0f86 0xe4454043c99256)))) (q (q (q (w 0x1ae6433886f0927 0x1e7450384691005 0x37c06d82cf0ff2 0x118421d80cd01c2) (w 0x20c783445b88b6 0x341c0fd86bb80e2 0x279c15c46bf99ee 0x11ec299892d14be)) (q (w 0x1d6e29f82bc8573 0x182400081fb1475 0xdd474c47c388f6 0x20d43e18cf71742) (w 0x248e74c85a708f6 0x23324cac2571491 0x5fc0cc49a59d76 0x12a4edc4ad199a))) (q (q (w 0x292462384a108e6 0x248c1a88cf70097 0x3a6441a85a70b5a 0xe2c771447388f6) (w 0x13bc2078e4106ee 0x122a491c2590b9a 0xc5c4d249f389be 0x300409780171256)) (q (w 0x395c12b8a690d76 0x12842078b691492 0x467b89e90a5e 0x294005806e862f) (w 0x29a42c781b1051e 0x12c524844104ae 0x12b428a8317093e 0x273430182b90a72))))) (q (q (q (q (w 0x11cc1688cf70002 0xae623d8e99106a 0x12a18bc2590b99 0xb4467b82b907d2) (w 0x11ec74c883508e6 0x12c71083168097 0x44e682b9095e 0x20d423982d119ee)) (q (w 0x30e2025c47b1d32 0xb4467b804b132a 0x11ec74c883508e6 0x3244e2404b9d82) (w 0x189431988fb1a8e 0x349c40140c98c6a 0x244c00080c90fee 0x101409740c98c6a))) (q (q (w 0x324374864908fe 0x1e4c3ca877f085a 0x32600081310f12 0x1ad43b783311491) (w 0x1dd43b9842d0dd2 0x14bc06487690eba 0x45b4804b13d2 0x38fc74c80d51d82)) (q (w 0x1dfc1388a7c8193 0x30e409881e30f2a 0x373a0f1c0010a5e 0x1ba43098e8f022a) (w 0x1dc43ae8775085a 0x30e40f187690eaa 0x40648e3f1c3e 0x14bc02589e91d32)))) (q (q (q (w 0x1ad2064ce99132a 0x3a8c216819d15b6 0x78e1388ec10a5e 0x387a15cce4f0ed9) (w 0x21b20f1c04b03c6 0xc4c6b782710796 0x18cc31b88fb11de 0x5c04181bf025e)) (q (w 0x135c002838b0e4e 0x78c15c8d9b17ee 0x3a640008b6913d2 0x3b0c02584b31d82) (w 0x1d74098877e83c7 0x3a6400081e3062f 0x27144d88ba683c7 0x225a198c99111f6))) (q (q (w 0x342da88cd0c26 0x181c299853b1122 0xd4434c43e98c12 0x24ac19883e9069a) (w 0x28e4524434d8c66 0x321a8c9e9025e 0x181c437853b0b6a 0x351c19282e50c12)) (q (w 0xd343b4886d138a 0x14bc23d81e3062e 0x23ec064804b13d2 0xd4431a86250c66) (w 0x3a640008b691d82 0x199416240c99c7e 0x11ec70f82710662 0x2da4297804b13d2))))))))) (q (q (q (q (q (q (q (q (w 0x3240b48e990002 0x418b8ea31c7e 0x41c7404b9d32 0x24ac29786dd0193) (w 0x320f1c6331292 0xdd41b981ab055e 0x233401f83530c0e 0x12c23d81e31676)) (q (w 0x3243fb41e39256 0x78e49581e30202 0x1fdc00081391049 0x34cc3f743318202) (w 0xad41b9810d023e 0xd361aa8607055e 0xd345f780010f3d 0x2cec247434d84f2))) (q (q (w 0x1bf400b43e99212 0x1c43f78bdd0e7a 0xdd465787388883 0x58c220800106a6) (w 0x4bc09b83e9069a 0x11ec0f183310272 0x47a0f1c04b0a5e 0xad4167810d016e)) (q (w 0x9e41aa8607055e 0x298c553410d9aa2 0x5c37e810d138e 0x4ec03880830e5e) (w 0x1d843b48101025e 0xfc467810d8002 0x78c3b2875d0002 0x2c920f1c04b08f6)))) (q (q (q (w 0x10ec0bb82b5894e 0x1b043658489087e 0xf141e686190c3e 0x1a3c35a847f1d1e) (w 0xfc080842d0192 0x1da43ab87630ee6 0x34c06d80010eca 0x179c0f18b6901be)) (q (w 0x326297804b0226 0x181c67b83530881 0x1e5a089c8bb05a2 0x1afc59c41e38002) (w 0x78c4108441069a 0x4bc09b81130b4e 0x14bc06983310272 0x11ec02580c91176))) (q (q (w 0xf2c35f83c88227 0xd5c3b786090d6a 0x1a3c45d8cf71676 0x32a198c7690202) (w 0xc9430386810b5a 0x22e4134828b061e 0x408680cd0662 0x1d943b4875d0202)) (q (w 0x182c495862b0226 0x32445d852f119a 0x78a086c47b0096 0x11ec45d83531b9a) (w 0x44c01f810c8227 0x2232064c04b0192 0x21ba086c76f13e2 0x43416d876913e2))))) (q (q (q (q (w 0xb0c0b48c57002e 0x148c372866d0e26 0x18243ed860b1206 0xd5c2c986e100f6) (w 0xb443d885411676 0x14bc06486df08f6 0xcc60258113007e 0x1f40408b110d4d)) (q (w 0x4bc63683ab08aa 0x40435a85d11166 0x1d943b4876b0eea 0x1c4c46688f31256) (w 0x4e4418434d9206 0x2524086834d13e2 0x53448187130fb6 0xfc36f86e114f6))) (q (q (w 0x70c1ee8380821b 0x13542d184ef0e16 0x11741c583a3087a 0x163c257842908c2) (w 0x43425d8593139a 0xb0c134826b02d2 0xadc2f386e114f6 0x10e4305866d0ae6)) (q (w 0x1b7c01f88cd0d62 0x13cc1c58ac6821b 0x273423184af08be 0x1ac408685a7144e) (w 0xfc36f82b7119a 0x286c29c89f2821b 0x22cc442426b88f6 0x4e43ba434d8e5a)))) (q (q (q (w 0x1dc21abc83106ab 0xd5c2368e131a32 0xfc4818713069a 0x1ec2c989db0dc2) (w 0x1b7c0538a2d0a72 0x22ec67b826b0a5e 0x29e025811308f6 0x1f4c3b8880d0ed9)) (q (w 0xd3601f852f06ae 0x11e2998a5f008d 0x4e441689831051 0x278c540438188da) (w 0x1dc43b689030722 0x164c4e684a30702 0x1ec370803f069a 0x9ac1ab80a7008e))) (q (q (w 0xcc467b82b7021a 0x12c089847b1176 0x12821a6c52f0192 0x273408781a90e56) (w 0xd342568b6d13b6 0x43413580a7008e 0x22ec089833119ee 0x32415b804b08f6)) (q (w 0x9c476540478a5e 0x1b84053c03f14f6 0x43602380c90dbe 0x4341a98dd106e5) (w 0x32415b804b08f6 0x3437984a0821b 0x181c0d585db05f2 0xd4c1ba83730c12)))))) (q (q (q (q (q (w 0x29a087c47b07ca 0x2092135c6df05ae 0x3b2a198c76905ba 0x29c4c88331174e) (w 0x14bc2c986df0fb6 0x43408780470192 0x2d1c331434d8096 0x29c35883310fba)) (q (w 0x9ac2f18463119a 0x434087803f069a 0x14bc06486df008e 0x4e440340478096) (w 0x11e02380a78ebe 0x43c30382af03c5 0x11ec023835306e6 0x185c26a40478096))) (q (q (w 0x6409d88288097 0x1ce200cc077007e 0x2092064c7ef0276 0x329400b410d9dde) (w 0x78e2458942821f 0x39bc48d8bc70e91 0x2ccc18e426b8722 0xc0c3f282790f5e)) (q (w 0xbdc33b85e484f3 0x73618e8ad3039a 0xcc6513831b131d 0x11c1a4847b1941) (w 0xc7c08380cb13be 0x78c1a481cd0662 0x2ab413c8a270b66 0x43a0e6c47b008e)))) (q (q (q (w 0x73474c410f80e2 0x78e17d8e08839b 0x11ec2ed89690c0d 0xfec2574331808e) (w 0x169c5de8b61072e 0x1ac44a5434d808e 0x2284466852f16d2 0x14ba1a9c4f30352)) (q (w 0x5dc3b643819296 0x14bc06987690ee6 0xd3446686b10702 0x78c01f846308de) (w 0x12ca1c0c331008e 0xe0453b84df0a72 0x11bc1a6835308e2 0x78c01f84630662))) (q (q (w 0x25a43044331808e 0x1ec023847b0662 0x9e40f181cd0dce 0x736023847b155a) (w 0x2c8c0b589b502f5 0xe2c015815700a6 0x6bc46684d511e6 0x32340bf8b85007e)) (q (w 0x270425880710e62 0x5ee0ea88a904c2 0x78e02989690641 0xac130c1b309a9) (w 0x60c0f1808f1986 0x10341e185210962 0x5ec038838f11e6 0x12c2198c04700f6))))) (q (q (q (q (w 0x60453f81b309aa 0x23a1a6c0051986 0xcc41c5834d03c6 0x78e023807b02f6) (w 0x11c0d98d131a7d 0x28841d684a08663 0x56a1a6c47b0736 0x13540d983311a42)) (q (w 0x272198c0470306 0x39ba01dc4210076 0x103c2ae8407046a 0xc841a481411b02) (w 0x148c4d183c300a2 0x12c428d8a7f0a42 0xe3c479834d0662 0x1bd403d817b002e))) (q (q (w 0x9e40f1803f0c5a 0x1352198c47b008e 0xfc2ac84d90f6e 0x1d0c5ab8744869b) (w 0x18fc13480a31a0a 0x103c012802f1172 0x156c051889c86a7 0x135426c81af036a)) (q (w 0xd34207841506a6 0x1ec1ec851d0a46 0x23cc3ed8991007e 0x12c42518181071e) (w 0x22ba1a9c00514fe 0xcc41a98383070e 0x9e40bd801703c6 0x1bd4023807b08f6)))) (q (q (q (w 0x78e0e6803f0c5a 0xcc600389cf1645 0x15741a68227034d 0x148c0a08d81081e) (w 0x14c4d187170962 0x23cc591810b009a 0xfc31686f5071e 0x5c0f188930692)) (q (w 0x1ec23d827902f6 0x127c6c0404d808e 0x1bc28e85fd08a6 0xd2423d838707b2) (w 0x339401d406f808e 0xee03789c3115e 0x11ec05880bf0282 0xd240e6807b02f6))) (q (q (w 0xea037c00b008e 0x73403d817b08f6 0x2cc0a080470692 0x23c03783230182) (w 0xd24198804d0016 0x9e40bd81e31126 0x16e4023807b08f6 0x419f88928077)) (q (w 0x11c23d803b009b 0x6bc20780a28077 0x366c5fb834d004a 0x1bd403d88a514ee) (w 0xfc46688f30c5a 0x1be11a8eec804b 0x5cc11c40b18cb2 0x20a43618d6f0816))))))) (q (q (q (q (q (q (w 0x20944138bdd0bd6 0x1bc0a48823105e 0x254c0b4802509fe 0x233435888f300f6) (w 0xfc305865d09ee 0x16f41c284370b72 0x182430385230a2a 0x11ec13c817b002e)) (q (w 0xec0db804700f6 0x960238883039a 0xec012833f0e01 0xb340584025808e) (w 0x16e44a981691992 0xfc30580170cba 0x6dc0ea851506e6 0xd0c303831d055e))) (q (q (w 0x940b189bd16e2 0x1ec0e6804708f6 0x21ac1418888804b 0xe4422d847e8077) (w 0x222c43f8f17085a 0x1f6c4a4828310b6 0x1be01f88cd0d62 0x21b435c8d5f10d1)) (q (w 0xec03780b190aa 0x353428280ef14ee 0x58c5b88383036e 0x148c2a482af148e) (w 0x12cc3048607167a 0x220c01f890313c6 0x1ec012847b008e 0x16f40e1406f839a)))) (q (q (q (w 0x2cf2085c383070a 0x1bc4eb833f16a2 0x734023847b004a 0xabc61782fe804b) (w 0x361449e824d0e62 0x1be00088bd126e 0x5ce23d8b710e01 0x40378d850d19)) (q (w 0x11c0268173117a 0x181c0e6802511ae 0x2abc01e404d88f6 0x39b453280170106) (w 0x291c5698279136e 0x11ec30384b3008e 0x734012804d007e 0x21bc458876880df))) (q (q (w 0x5ce01f8855104a 0x222c7238d150edd 0x1ba0bdc88d10b6 0x5ec3048523133a) (w 0x164c316871102e6 0x2334358847b0c0e 0x1be0e6804d007e 0x213c4288e1b0ec9)) (q (w 0x1ac40b9806f1086 0xfc31688cd0e22 0x11ec3038593009a 0x1360238969039a) (w 0x134675853311ed 0x96023847b004a 0x1752026c969008d 0x3bda037c18304c2))))) (q (q (q (q (w 0x3a5a0bdc07117ba 0x69e47489b90fa2 0xe2c73784f51155 0x232c28a8a288387) (w 0x30ac517876083c7 0x78c3f786a1081a 0xfc00380130866 0x1e9441388251046)) (q (w 0x78e1c4839f1042 0x70c0f18a131d31 0x182429c817b0712 0x16bc13c85ad0b26) (w 0x94023804d0c0e 0x5ee0e6883108f6 0x5a40388bdd09d9 0x3bc07082c500fe))) (q (q (w 0xc7419087ef04d2 0x182c0db866d1196 0x20840bd882b0506 0x11c01f8823104a) (w 0x1343048523004a 0x44c524417b88f6 0x11c12b8c408227 0x181c2d782790226)) (q (w 0x11ec0238025009a 0xa2405c88b88227 0x1dc411a86f68173 0x1ec01f80830272) (w 0x14cc0db81d5002e 0x134304811302f6 0x112a0e1c47b008e 0x70c0f1c31d0b0a)))) (q (q (q (w 0x11ec0268607008e 0xf2478741c3804a 0x20c1e587db071e 0x1b5c16f8a568473) (w 0x8e443787f7135a 0x4ba198c52f0106 0xb7c07087211232 0xcc444687fd0106)) (q (w 0x38403f43318a5e 0x1c4297803f0192 0x2fa412381a3044a 0x9a403d8331002e) (w 0xcfe19080ef063a 0x232400b83311d61 0xcfc29f82bd04b6 0xc74190826901de))) (q (q (w 0x9e40bd85ad0c12 0x11ec02686070b5e 0x73401281130386 0xa0c3a241cd808e) (w 0x157420a82bd8e96 0x89c124807b0076 0x25620a8094867f 0x9e42d6875b0c11)) (q (w 0x11ec02686070b5e 0xaf21a1c047004a 0xd0c03d803b012a 0x5ec3048523067e) (w 0x25bc45e81cd036e 0x16bc13c81c311d2 0x11c012804d0c0e 0xee089803f08f6)))))) (q (q (q (q (q (w 0x128c28681a710d1 0x54c1a18e7100f6 0xec0be82470b3a 0x16445e87db0dca) (w 0xfc30485230636 0x181c2d7827902f6 0x44c0e1847b009a 0x7340db8047004a)) (q (w 0x74c0be81548077 0x15241fe8d80812b 0x9e412d834282ab 0x9402686070b5e) (w 0x2b2c0aa847b008e 0x16b43048c47012a 0x11ec30385af04f2 0x2ddc0e681130386))) (q (q (w 0x13401d831f004a 0x4ec15e403b808e 0x6dc01d803f1d62 0x5ec3048523039a) (w 0x44c0e1847b009a 0x3b640d58c488077 0x22e44bf80b91302 0x9e40e1803b0512)) (q (w 0x9402686070b5e 0xe82012c04708f6 0x11c01285fb0512 0x7ec5f5403b88f6) (w 0x11ec02383470c12 0x8e4415404d804a 0x5c3e18331104a 0xdec2978a3d1b9a)))) (q (q (q (w 0x9a455488fd00f6 0x182421180ef0bf6 0x11c012847b068e 0x2494433404d809a) (w 0x32043ed83a71322 0xec259810b09be 0x7d402680010512 0x1ec134860903f6)) (q (w 0x17ec1bd83470b26 0x59416888fd1552 0x9623d8047004a 0x219a01dc2350ab9) (w 0x21bc4348855135e 0x3c5c5688416809b 0x2741314095885a 0x149c42e40b983f2))) (q (q (w 0x2134448886b1112 0x42e01f8963046a 0x44e0fe81f31195 0x5561ca8175098d) (w 0x249a0bac2f91851 0x204a0bdc28b016e 0x1ff20d3c815094a 0x2fec6a741c3984a)) (q (w 0x209441583cb007e 0x14cc3948ae6839b 0x19c41d286a283a7 0x98e4798c1484b7) (w 0x162213cccfd05a9 0x164c54742bd9d42 0x32c158812085a3 0x3c32158c00b00c2))))) (q (q (q (q (w 0x4198c73d0002 0x8cc2928886867f 0x372c1f342338a1e 0x21e467a88568687) (w 0xd1e25d84b510ca 0xd363a4819d0e95 0xb4c16a81b319f9 0x21bc68a877486a7)) (q (w 0x11721bdc861112e 0x1c65343818d62 0x2fc05d8400872f 0xe861448a291b5a) (w 0x61c0e38243043d 0x73c38b8ade8747 0x35121d3c5371156 0x33221f2c5f5165a))) (q (q (w 0x14121f3c4d10366 0x188a0dac3bf036a 0xa7e2fa855d053e 0x1c821dfc4850d21) (w 0x390c28d43e985be 0x64e0c98cd887f7 0x2ed20c8c42d0321 0x17921feccff19f6)) (q (w 0x3a21cc4f9149e 0xad2007c34b069e 0x187c50386cb0b36 0x36b215ac3cd0796) (w 0x1554205443d84fe 0x1ef210cc0710432 0x10fe0a5814f19c2 0x280457c81b317cd)))) (q (q (q (w 0xd24465444186ee 0x305411386ba8897 0x120c636445b95b2 0x59c365868b15da) (w 0x20fc3e283930722 0x10bc4c6416790f2 0x59c3d4840d0856 0x6dc22d84110826)) (q (w 0x217c1e582831d5e 0x21e441f87c500f6 0x233434788f30a4a 0x22443ec88e91372) (w 0x10ac3e341679132 0x7540c944118906 0xdbe1b78dda8327 0x1a6417d85691c3d))) (q (q (w 0x38ac1b78dc30002 0x2c841b942818502 0x414082930546 0x8be11787008503) (w 0x9407787d900fd 0x20040688e1f116a 0x213c04187730002 0x1f62068c2810fce)) (q (w 0x217a023c0d1008e 0xc9452e428181c2 0x8441d2825b14f6 0xdbe305865d041e) (w 0xc9416b825b0585 0xdbc113837506ee 0x200212dc60b0cda 0x96a140c0010502)))))))) (q (q (q (q (q (q (w 0x200443c883f0106 0x206408082810002 0x3443f3884f10da 0x291a023cecb008e) (w 0xf742a540d183aa 0x15b431086910846 0x10941278393071a 0xf2c0b38411081a)) (q (w 0x21e441f87c51116 0x213c4368899008e 0x1f6447488ef10be 0x22a4642425b804a) (w 0x4a440c825b16d6 0x3bc08080fb01fe 0x4d43c9886d008e 0x2792094c13b0e9e))) (q (q (w 0x27541118a010daa 0x11c4178bdf0002 0x1c41748b5b0122 0x3c040974135808e) (w 0x2334495885f026a 0x171209ac0250fb2 0x267212dc42f01b6 0x36a41e486bb0a46)) (q (w 0xf2c0b3847f049e 0x11c71581351116 0x252442f884f10da 0x943ec88cd09c2) (w 0xcf446988b4808f 0x206441781358b8e 0x3cc08081290f26 0x11e436804701de)))) (q (q (q (w 0x134c36284ef19d9 0x68c26a41298492 0x7dc6a44167835e 0xbe42e983728503) (w 0xe962d48c4686df 0x90c69e8bff17dd 0x87c00088e70d8a 0xa0418e43dd8312)) (q (w 0xa060c4821f1a7a 0x1d84206c2410a85 0x165441888a11a92 0x9a427089910afa) (w 0x179c0c984a30502 0xf740c4821f007e 0x22fa208c00103aa 0x105426a840909b2))) (q (q (w 0x191c1e1873d0056 0x33f40fb80d90482 0x2314038803f0356 0x624410821f044e) (w 0x40ea83dd105a 0x20cc1a4814087bb 0x24cc2088b6b010a 0xf745cc8cc3114e)) (q (w 0x23141438289008e 0x1e9a042c0010312 0xa0405b8d311346 0x75404289270fd2) (w 0x344c49340858002 0x86626c82188503 0xa0600082810f4d 0x20943ee81011545))))) (q (q (q (q (w 0xf7608d8e988693 0x20c42c7846d0691 0x10345f782f1055e 0xa0405d88230ec2) (w 0x257410f8c0100e2 0x404288070312 0xa0649380cd1a7a 0x11b44188d4b1b35)) (q (w 0x103600088230312 0x201c206894d0691 0x72c0668d3d010a 0x75c3d387610176) (w 0x1c400089270502 0x1c7424083ce8693 0x208c3b088250202 0xaec4188a35008e))) (q (q (w 0x6ac3d782f1055e 0x2dc05783490446 0x72c0eb87a70176 0x21440381890502) (w 0x2de69e89270002 0x352c418846d14e9 0x135c3b0882309b2 0xbc0138c0909aa)) (q (w 0x34f416b80b7000a 0x624000803f124e 0xfc53a40b7810a 0x412783308503) (w 0xc340f6861c8663 0x1bd431580f90ab6 0x20b4316860b14f2 0x136414082ed0662)))) (q (q (q (w 0x34c411384d5036e 0xa5c0098c49005e 0xfc14a86bd0f4e 0x624413881f0f4a) (w 0x21405b8269100e 0x2c4c41240f98002 0x327c18081bd0946 0x2140c4800104fa)) (q (w 0x34c02380b704d2 0x1af468980f8837b 0x208c0428189037a 0x157a07cc5c30002) (w 0x23a437a88ef0432 0x208411384150c5a 0x2324120882d0e7a 0x6f60e58c09043e))) (q (q (w 0x9f464f82f717de 0x2dc0c4803f0016 0x407c8831010a 0xc342f7857c8397) (w 0x18ac4c882070ab6 0x182c2708acf0dea 0x13642518a790c5a 0x34c426a84d7036e)) (q (w 0x89c3d38013005e 0x326407a882d04ce 0x58c0b2829705e2 0x20c40e582950d7a) (w 0x207c3d2803f01f2 0x201c2838189097a 0x21402380b704d2 0x2c0de40f98002)))))) (q (q (q (w 0x2f9459f829517de 0x3e4231846d1062 0x208c05b8189007e 0x1f543b08001010a) (w 0x6cc66340858002 0x407a821f1886 0x7ec4a240f98312 0x3e40d78c5f17de)) (q (w 0x45fe84ad04fe 0x1f5404280b70312 0x6245fb40858002 0x2ecc00087d5016f) (w 0x2f9207cc0850966 0x12cc78981891bf2 0x6f600087d5010a 0x6f4664824f0b11))) (q (w 0x1c9c62f800b0d7a 0x6244cf80f90446 0x43ea80850966 0x32ac7038c4881f3) (w 0xc5418d8cfd06a6 0x23ac0c480f9038e 0x43ea80850966 0x1f3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,14647012050793696149510),(4,98967590600839),(6,129204697268392),(7,869298643206906003),(8,810742502202146832),(10,792728652576071819),(11,1425454),(12,8486367027163094966289),(13,1094503917570801798),(14,130868802688602808906743815),(17,126455515504777),(18,253),(29,111225898279994890608189487),(30,8634112124784478904334),(31,1572993),(32,623997044361407791259610415304),(33,14832722058),(35,1982578),(37,1044962120566096015),(38,886440030163260501476472733775),(42,71333560143779537324466315),(43,1499292),(49,792728651904958603),(55,8966158060200966676649),(61,1966158),(63,70370489188366),(66,1058472918306521134),(69,11678122127),(70,1491095),(74,465521976776258930930501771351),(83,12886425658),(84,104580938887724695827374139),(85,4722830401465389539342),(88,886440030458426484276253638735),(91,1040455771018879110),(92,594274090083949449776299360392),(97,9298240006267967611082),(100,105565331259446),(103,1058456974986158250),(104,1103511113872875695),(106,139104932995265),(108,129206173704365),(110,1121528812594897041),(113,100617394946216),(114,9003105604188365086901),(115,106114617548942),(122,1040432681274704047),(123,132504104665263),(124,73148535306704268458197038),(126,9298280512273448853643),(133,623994928667409446865096548399),(134,12886081626),(135,128104446410767),(137,1094477526070567053),(148,1085496718316134569),(150,8965694149300729634845),(154,106115422724250),(159,12886179930),(160,12886179984),(161,9187573047675850162344),(163,1135039057962737692),(168,1040455770817527976),(169,94018043199622),(170,13208332681419566800903),(171,124804368777350),(172,1094503917570973871),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,127006882013353),(181,1080966727188471920),(182,1540297598853333017),(185,1693489812219002970),(186,136902151200949),(187,38689869442725882091987023),(188,16912449601),(189,8966158051953823932563),(190,96218610016391),(194,5821333838919515698717910599327758),(199,819750800968704134),(200,284753715345052498620337020950),(201,9298240006267967332527),(202,8486322025807343861928),(204,9150666051479267565734),(205,1819518574713471015),(206,111829881547431942942285874),(207,113652604392412726822567977),(208,129665928265828952133206030),(211,8634112156672665083962),(218,136355549880457),(221,2170465435547780508135207559380998),(224,9187568552324171129008),(225,8634112154473641828406),(226,262473513392659557448776220682),(230,8634112159968783761422),(233,1139543212648317149),(237,837765199746654346),(238,1053937981860438154),(239,1053944578930204810),(240,1053944579064422538),(241,9039999100032365584554),(243,1121529912375042229),(247,12323479009999991726094),(256,1058456974717698189),(260,3288653839),(261,1612416770911297606),(267,128655746629738),(270,810742502202245264),(276,1058470169796780170),(277,13208337187768711700553),(278,9187564045422854332589),(279,136902151209131),(280,9298240006267967332525),(281,7342856267819662037427588050796586),(283,100954161410884001845600270),(284,58032387354609374378450970),(286,138554572283982),(298,287236849089221411937397956634),(301,856757880895007686586643202067),(304,1040440377990258854),(305,15827788350436072349710),(306,131953878499355),(309,7464521014882990524685548851421255),(314,8966176069101918019757),(315,757657087291571744494617780242),(316,6899906536868456743062),(321,4722852930459380867114),(327,837769598330101906),(328,1089973376620331187),(329,1089971177462849682),(333,136901614297166),(334,869293695874416782),(335,37363873246775840956120998896548033385493688549410),(336,134702725259445),(344,66498742205441671351640203),(346,95792390568091402064855578647472985836203183930753030),(348,15436316774),(349,103916131229862),(350,1573008),(351,1558366973212573755),(356,15704342593),(357,15705047146),(360,1103450635766685788),(365,109411771653779054783848495),(369,767614105377007611212613206030),(371,1932092074401251350),(372,1058442131310518414),(375,5111736716064381496813969981431830),(377,74962366992199749779972264),(378,1062978718702846090),(386,32340979549718945017839630),(387,96768163962895),(388,16107044929),(389,76171477090079192823234716),(395,12215091254),(403,132506923163821),(404,3210102802479558344718),(405,9298240006267967471788),(407,103367400792108542871592982),(409,12349472897),(411,1139543212648317108),(415,12282101824),(417,579418808948415062281202778248),(419,24832262245),(422,7505070978808051422927532427984912),(424,86445317383419238504062998),(425,8597025012095827361942),(426,16643981377),(427,16644571256),(428,810744151738220686),(431,136905371951218),(435,563013732679901244),(439,136904768495797),(445,1540367428243882072),(448,1932092624492707862),(455,3506368),(459,8929061901823173116039),(464,133605830910135),(465,8892172917275381571719),(466,1121531013698822289),(467,40047760313751450884016660335352455323),(474,1135044011537080521),(476,6494010598407284031622),(477,133605830910133),(478,1896063275637334054),(479,1010196854678500961020067512386),(484,129660504260980009196535822),(487,990897483755503764),(488,9298280541963685331113),(489,827043686533867342118183862342),(490,1085495065290580110),(491,15705284811),(494,864794492884123788),(495,133604757184693),(496,1572954),(498,19084694388333093486258842992169239596609037684083387621867554),(499,9150666051479267647654),(500,11437526309087952166962),(501,129661279064764051601571852),(503,1121530462130905259),(504,129207784546474),(505,129207784546445),(506,2089306092920087690501150726103057),(509,9298240006267967348906),(510,9187564043223227007144),(512,1094477526070411414),(513,1135039612953878729),(523,576524531696025650),(526,869297544500756653),(529,130304678666394),(540,1121528812863619241),(542,1094498966547374226),(543,1630431714076123171),(544,8892380088356604084399),(545,133605495578802),(546,133605831123122),(548,134156727894237),(549,9335146978823103660189),(550,8965964399368870363290),(551,6936786505969716838540),(557,826995330202162629387800412239),(583,8929278079547182940186),(585,108203325476538538166771791),(586,131949113770067),(587,8929070911222122463402),(595,194620672491619),(596,194621209395299),(597,136355079839911),(599,15705358563),(600,16242229475),(601,16242262243),(607,12766281934768450797660),(609,12886081552),(614,128106460790951),(622,132502963167313),(623,16711885004),(624,3408000),(625,41875144522282265323305459226606960783),(628,13282196226605859799080),(635,11142914389993918423082),(637,2353044271366085089298874074783786),(641,9150670557827942711496),(649,1085496716772851885),(655,1121529911972421813),(659,38690238431659348105814095),(660,1085496715766096047),(663,86),(664,1058458625931436205),(670,1504313881341321230),(674,1288072927291588630),(678,1116994966531817529),(680,104584701487576381735501911),(681,1288125156241391638),(683,136352328237113),(698,1085496718450770129),(703,138551351017497),(705,38689574294820702671994959),(715,923324245609709713),(716,108202661326189092844003375),(719,2535600817311215543840439949131810),(722,132505916866705),(728,9298240006267967512748),(732,16107700336),(733,846837428277405361447641497622),(741,8929138465216331677835),(745,136904768463029),(746,1094477526137757862),(750,12765664862997775466522),(758,9187573052623585460403),(761,106115422871725),(767,134706416558269),(768,6826106051974229491854),(770,1121529913448865973),(773,3539072),(776,12765664863547799822362),(778,16913006716),(780,14351864145614343323654),(781,8966176092740612628618),(783,14942159955973048975366),(784,15089733908562725388294),(786,3449143),(787,1616823056242884630),(788,1932094271880609806),(789,3547451),(790,3383424),(791,98967926145180),(796,12618036865563303231567),(797,576529479565672540),(798,3350817),(799,100617193595030),(800,3187043),(801,9187523502581048852648),(802,6494033123002691993736),(805,1400667868462891030),(806,8560329705972183711912),(807,136905372827817),(808,75264635322574957228515506),(809,1121528813870096557),(814,3547439),(815,9039999098385983758502),(819,31131869222130632009891854),(822,3547447),(823,869297544769151130),(824,576493741612089370),(828,563016481593065532),(829,12618437700773613142038),(830,14228807835),(832,8117432186927234318482),(833,842269349196734606),(834,3547457),(835,1121528813870399688),(836,4722911482202137485337),(839,3514715),(840,15052993570294320398402),(841,1035926881885814886),(842,9187564044322335940742),(845,316946806196426601916638249030),(848,2744448),(851,2028466291749516060052333485178886),(852,1094503917638443217),(854,102264984453263),(856,3514711),(858,12765628834200420999227),(859,136903694680181),(860,886440030015159618383001608271),(861,96768432398351),(862,8929061901822569136274),(867,8633913991145658122255),(868,9298276004824792498305),(871,129758144512209),(872,75264672225056010184048814),(873,13423141001),(874,9187347845152077373612),(879,450583),(881,3383659),(882,3416427),(885,747788327911460538984306098190),(886,886434588447054839993682411584),(887,8670987639222433071242),(888,1085496717980688557),(892,100066028290102),(894,824254950418817166),(895,103369872709855966212309014),(896,106115490021547),(897,1094498966748487823),(898,1121496924341788841),(899,57491139286466450171127546258141691910),(900,824254950418858126),(902,1360184397399375886),(903,11806479192865622130736),(906,9003105606937009922230),(908,132506990280860),(911,127008761258150),(912,1396163716999209010),(913,9298276039463033012434),(914,101167352135815),(915,8633913992245169733770),(917,127558852821201),(918,4722830402015615115286),(920,9866182799),(922,76171292834334579537576138),(923,954862087049445519),(940,105562915291270),(956,563016481593196636),(957,74962367014719950362837190),(958,594249909095414194049538252879),(961,1572942),(962,1135035757279961163),(963,104584406303642405363646543),(965,16107184240),(972,638993),(973,1121528813870252205),(975,819754099772031030),(977,837768498281513018),(979,864771402066083904),(981,12349448321),(982,98967590600782),(983,98967590625448),(986,98967590600794),(987,1504311682318065711),(989,134156727894228),(991,98968060395688),(997,108207716328554185647472710),(999,1135006073687965820),(1003,1058441026228314127),(1005,3408064),(1007,134702725243034),(1008,136351656386614),(1009,131954281513072),(1010,842272097908883612),(1013,66498779342142890883367052),(1018,15827824379233561034778),(1031,131948911910927),(1059,131954281414768),(1102,1080969473349263407),(1103,1360149213027319825),(1104,1121499123901980838),(1105,2941231),(1106,9150666051479267770566),(1109,1094503917638443206),(1110,70730536107033769406750889),(1113,576527280542253112),(1114,869297544366366874),(1115,3481959),(1118,8633923006042299809964),(1120,576522881690370096),(1121,3547423),(1122,1058448728514674830),(1123,11142297321521979711530),(1125,1094478076094898346),(1126,3506304),(1127,2351232),(1128,8523413676186657964167),(1129,106115490013355),(1130,1094477525801844870),(1132,14027415695),(1133,1058470170803470504),(1134,136355885326525),(1135,1062978716488294539),(1136,1062978719844073680),(1137,851278747542053002),(1138,4464621029226292117529),(1140,3473536),(1142,851266649557827642),(1143,3481935),(1144,1035927976699158551),(1145,3514703),(1146,264946674421302480245042307086),(1148,37782879876059936313393181),(1149,3416379),(1151,9298028310144627409052),(1152,27203930336646697224339496),(1153,3440768),(1154,14832697536),(1155,1135039063399211201),(1157,1040432131049119914),(1158,3481903),(1159,1914056233065955342),(1160,9150404794861318774800),(1161,3449175),(1162,9298239976027773534337),(1163,1103452285570842680),(1166,132504104575120),(1167,1616840100485316630),(1168,106114617548957),(1169,100954198308902692228554799),(1171,1040432131183337622),(1172,3416445),(1173,3514655),(1174,1139543212648267957),(1175,75264598447103409489789108),(1176,14315123807345938333762),(1178,69518547866643542013296656),(1180,1058448728581857446),(1181,1062978718233223343),(1183,828762948831117480),(1184,18136064257745605194104854),(1186,1094504467595583658),(1187,3383631),(1188,3416411),(1191,936852637952909448),(1192,864739512805802006),(1193,11142698173774585741350),(1194,1121529913650462901),(1195,8892267496166158344337),(1196,138554572283928),(1197,1040432130981437511),(1198,1040432130981970062),(1199,1135039059909247105),(1200,103371643597288141908271126),(1202,13208413754460270542886),(1203,12322934004626561294353),(1205,7084396500000795934860),(1206,827014676888993628745944915982),(1208,126456723275878),(1209,129206173802669),(1210,1135039063399211180),(1211,12618608874393092939858),(1212,131951865233435),(1213,3449203),(1214,792727552393306248),(1217,544997684231733304),(1218,102816753819802),(1219,129758144512204),(1220,16624574905800796888285198),(1221,8633918497494601515146),(1224,3416435),(1225,73753441059974239602786450),(1227,136904768684089),(1228,255041945181199821217651351566),(1229,9150639005139001606187),(1232,1121528813870317752),(1233,129207784136843),(1235,129207784038539),(1236,73148720008360224731021484),(1237,7464550728467797665528642026471471),(1238,12214550551),(1241,1121529914053157037),(1244,3481963),(1245,105565801373869),(1247,103915594293390),(1250,11585073225236054728730),(1252,8633913996085943459883),(1253,8523413677836462317741),(1254,9003105606937009897652),(1255,10470252679),(1256,132506722107501),(1257,132506722140336),(1258,106115221545105),(1260,8855301948225745174700),(1262,1058470169796780186),(1264,136904768585912),(1265,3449191),(1267,16174973137),(1268,12483526683),(1269,71333707672649395509747776),(1270,9150436343705391923329),(1271,9298280542513307254996),(1272,113643749955257344492765209),(1274,66498447197157976588845200),(1276,9187577558973267247304),(1277,1121515066820534441),(1279,8486326530506415587462),(1280,12953493680),(1281,8523206506205483950226),(1282,8855306451275415347344),(1283,2028466290842674116885172300431366),(1286,990878239617548315),(1287,136905573728361),(1288,1094477526070542490),(1292,1094503917571096746),(1295,954875282531164297),(1296,14564253830),(1297,1094477526070509718),(1298,133605831188693),(1299,136905573990569),(1301,563016481593032760),(1305,127007620407462),(1307,1121530463808970968),(1311,1121528813870252208),(1312,576504738070708238),(1314,136348099911758),(1315,134702725243050),(1316,1278096),(1317,7674746351356946292876),(1318,1094503917638443208),(1320,114852675792886373922201692),(1321,1040455771018903687),(1324,1121523315976634537),(1325,9187577559523492823249),(1328,134702188298408),(1329,12483518599),(1332,106115221495953),(1333,1067482319471329453),(1334,576509136654090295),(1335,1288072925882269703),(1336,851282596369686674),(1338,576527279736946744),(1339,127558852821192),(1340,576493191252230170),(1341,576491542320398358),(1342,4722911466257004249113),(1343,129207784259722),(1344,13208413754460270772294),(1345,12952477745),(1346,563012083009781840),(1348,1094477526070321287),(1349,1135043461982617793),(1350,1121523865061089449),(1351,563013732679901276),(1352,842273747243294867),(1353,132506721984685),(1355,1121529913046130869),(1356,112163810771143),(1357,14564352151),(1358,1414180314800414762),(1359,1121499123834757255),(1360,1080992019110232231),(1362,66498742309026112384155788),(1363,788225052277588102),(1365,1558296054712582203),(1367,14765719633),(1368,7627097172625338603273428251639856),(1369,132505111371949),(1370,1121529914053157077),(1371,16617114724944771795730637837180223498),(1373,1058448728581857422),(1374,32040297801453765893636102),(1375,106114483200145),(1376,12618707921701272477778),(1377,1558314196654506013),(1378,12765709907790410670109),(1380,576504738070741006),(1382,601692661014597148005957599258),(1385,8929070911221921120426),(1388,563012083009585200),(1393,792729753094414482),(1394,1094477525197996179),(1396,16617195862012337906097615151594356742),(1397,2028466291749552967052931537059858),(1398,14942272563556993163270),(1399,138555109154906),(1400,8117522258919379148940),(1401,1058442681065791503),(1403,15385161086953331720252),(1404,132504104689837),(1405,1135043455203942416),(1406,1135043458022514746),(1407,108202698242195238399959087),(1411,1085495067505336465),(1412,76171477315286115515269330),(1413,1094503917571096749),(1414,14832697501),(1416,1504253408134668358),(1417,34760233285634986286137366),(1418,132504104665233),(1420,819750801304248454),(1422,16617053865335653605904364093481017350),(1426,576524531696156754),(1427,2028466290842674116885172300505094),(1432,842273746773524627),(1434,842273747780214938),(1441,102816485294234),(1442,1080962878159519856),(1443,12618090910408166268950),(1444,12618090910408166268998),(1445,8965964399368870273158),(1455,76171514204262965718819000),(1456,1139547611231748280),(1457,133605831155925),(1458,1040428282691068039),(1460,1490967),(1462,1094503917571219660),(1463,1085463729074946190),(1465,1121528814138884313),(1466,1085463728604979342),(1468,106115221594269),(1469,7121294492848293650486),(1470,990895282651816076),(1475,7121294495598012334134),(1476,103366643761299),(1478,66498447057536491931697290),(1483,8966135548799832473746),(1487,8523413684433464967302),(1489,1040450824424702118),(1491,111829918476942290041921591),(1493,576487143736950822),(1494,11437499272096421175334),(1497,127008760782983),(1503,9664061455),(1504,7674638246272043442191),(1505,12322888959833724805134),(1506,69520614073150672412409991),(1508,4722830383871055749134),(1509,1540279456911474743),(1510,66497856752715635302170762),(1512,9187577560622870315190),(1514,1085496717980573866),(1516,100954161410866409458188302),(1520,869293696008708238),(1522,1121515066753458342),(1523,810744701695393960),(1525,846779546095444141),(1527,864790096045736000),(1528,9298276039463032791218),(1529,9298244509318241452204),(1530,102816283992218),(1531,127008760971398),(1532,1094503917571063974),(1533,1035933472713662528),(1534,1094503917638443174),(1536,101716571013289),(1539,14832787602),(1540,6862977020473640075402),(1545,12322906976431257542726),(1546,12322906976431257542670),(1547,9187532497135450030186),(1549,8707921672960839467182),(1555,53199082445646305766228104),(1556,106115422945461),(1557,2028466291749516073564784185065478),(1560,1058470169796796554),(1561,106115422920874),(1563,138553297805468),(1564,136902151110825),(1567,623994626140594960057253593254),(1569,1040455770549117063),(1570,6494042137350181625991),(1571,14228791441),(1578,74962367014719950362878150),(1581,1053944579802652841),(1583,98967926169768),(1586,1121528814205984944),(1587,4722848418062922276878),(1589,1121523313090617513),(1590,12765628834750780792858),(1594,1121523315976298665),(1596,116562394153159),(1597,108203104088588605979025455),(1598,76171477315281164491440278),(1599,56221839824645732097507474),(1600,75264155684704996470218931),(1601,8892398125847945208020),(1604,136351924822074),(1605,1117024664621293736),(1609,70428415436174596618125454),(1610,131955691233424),(1614,96768768655499),(1617,132505177284623),(1622,8892199938323725557814),(1623,7121262966551994310710),(1624,13208386729564038815782),(1627,13208337187767973437478),(1629,224308023345251),(1630,14027415690),(1632,1135033558256771143),(1633,101167351849095),(1637,9298276032309361516649),(1639,73450951463264431780536494),(1640,134702255218834),(1642,1121523862846480534),(1643,1094475876803190950),(1646,9150639029324163661929),(1648,13355924648408021327914),(1652,9298280542513239957673),(1655,76171477315281164759933111),(1657,623996742166819330510323900585),(1659,133602743779496),(1660,7121253957703337853062),(1661,124806650757288),(1662,842273747646120104),(1663,98967590600871),(1668,153825742750172195952898288657786420150278),(1670,9150675031733708955702),(1678,6899906535768945041562),(1681,1094477526137757831),(1682,6899911046515666509959),(1685,136903225057464),(1687,56524108186546137139044491),(1688,824254950485975175),(1693,9298240006267967250602),(1694,1040432681274720431),(1698,4192710258614144095408718211193115768867061794),(1699,11437499272096421175318),(1700,8375664084311025746090),(1701,1121521114201645228),(1703,576504187979350030),(1704,98967590600728),(1705,1053941280395296874),(1707,133605830926517),(1710,623997044324487282064853745838),(1712,136905372475561),(1715,100953939833753197487767566),(1720,12322888959833657655343),(1721,1396163716999208998),(1722,31131906138138427236147242),(1724,138554573168781),(1725,96718788444595699669467183),(1729,15435874369),(1730,106115489980561),(1732,1099011913835569335),(1733,6899915548466227757198),(1736,6863017558368784269427),(1739,1053969871388852390),(1740,74962034757126900354998410),(1741,127008760971407),(1743,824255500577259655),(1744,1121530463808970936),(1745,9187573052624927580329),(1746,72846451650961772264423600),(1750,133605830836370),(1751,1396207697397170198),(1752,1396215943801528358),(1753,1121529914053157073),(1758,1058444880022667402),(1759,1121529912375124149),(1760,5111773884190569820362239156502682),(1761,106115422855313),(1765,1053939631262097546),(1771,136902151053457),(1774,138548935098393),(1782,16644276344),(1784,9298212957725321977899),(1785,1058470170803527819),(1786,9298244509318174482601),(1801,126451958202457),(1802,16644178040),(1803,16912449553),(1804,15704653930),(1806,1179738),(1809,98967590600860),(1820,16107044881),(1824,1504246261309030447),(1826,127005674012840),(1827,128650981490777),(1829,842273747645841542),(1834,14161207430),(1835,16107405424),(1836,1414224295265525786),(1839,58337533795941580073476154),(1842,138548129792029),(1844,126450683011095),(1847,126456722677824),(1848,133605830647955),(1851,639041),(1852,9150449852305317871766),(1853,39881059090166605439738300584648867976),(1858,616566985868164852638690050230),(1863,1558296054712647739),(1864,157240564826126),(1868,1573020),(1870,9187573055923462799541),(1872,1179713),(1875,136903694753961),(1877,138555110064257),(1878,136902151102633),(1879,109412398870107956041179215),(1880,12886081614),(1887,138551351279740),(1888,1278030),(1896,8486322008206566809616),(1897,9298244509318174711965),(1898,73450877460084016599351430),(1899,8633859946850014077069),(1900,8965964399369407144070),(1901,1022419930287661190),(1903,1121523314097250473),(1906,842272097640358027),(1907,737345),(1908,126453501706305),(1922,6899915548465623580718),(1924,9150449854505146450074),(1925,105558955261975),(1929,1040455772025577647),(1931,4722884447410435317786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da0dec0011b31 0x3e47898927005e 0x43ea80850966 0x12cc46880b681f3) (w 0x1f5407c8085016f 0x256c22f40f98002 0x11b44668a750d62 0xbc43b088311046)) (q (w 0x249c69e80cd05ae 0x9041238bef04fe 0x3e400087d5007e 0x3c240de41cb867e) (w 0x7cc1ee41bd8002 0x3d40de8d4b03e2 0x249c057808502f6 0x3e43d3828b17ee))) (q (q (w 0x2d940c4821f193a 0x43ea833f0396 0x36242368916815f 0x2bc17b8c5b1062) (w 0x249c05d88230ec2 0x2d9416b87a70516 0xcfc0e580f5193a 0x1f540c4808501f2)) (q (w 0x4ba042c001007e 0x3d60c280af8202 0xd6a07cc46d12a1 0x1a84609417b8ca6) (w 0x6f62528eae830b 0x1fca0e5cbf9008d 0x1ffa0f6c73900ee 0x21ba103c77101ae)))) (q (q (q (w 0x1184216876908da 0x20c194421988be 0x2da421683910202 0xfc000852f1096) (w 0x12cc4348d5d10fe 0x81406a835f0ae6 0x356444803f0002 0x37c2127c64b0585)) (q (w 0x3544cd860d004a 0x30a2133c205102a 0x358457c8d53182e 0x94447860d111a) (w 0x99e01f888904ce 0x99c3078025111d 0x9f6619803e84cf 0x51a140c131028d))) (q (q (w 0x6cc5f94295827a 0x2be43648259052f 0x1eb2176c03f1d56 0xb0c33488b70b32) (w 0x35c3498171094a 0x33ec6a8879f1aba 0xfc000835f15f2 0x35c3bb4301840a)) (q (w 0x14bc30782ef100a 0xbbe3c5803f0002 0x2e2406581250529 0xca63b8874d052b) (w 0x183c3bb82950ea5 0x370c1ba81f90652 0xbec18089150676 0x99c16b82ed08de))))) (q (q (q (q (w 0xfc297849b04fa 0x399214ac1b7004a 0x4f43a643018c1e 0x95c180c3010ee2) (w 0xca601f8915028e 0x357434983f50f59 0x32b467d8d510022 0x8141948d61162a)) (q (w 0x4297827d08c6 0x89c3d581b7004a 0xa541b9833d06ee 0x9643644329807e) (w 0xddc3d583291d56 0x6dc01f827d052a 0x29144294295804a 0x96414b83768653))) (q (q (w 0x9f43644297807e 0x1662198c03f15f2 0x12940b880d70c4e 0xbe43cf86931aa2) (w 0xd2601f800105ae 0x26621eecb5f007d 0x1a4c03c83dd155e 0x89c19c8b870022)) (q (w 0xd241bb8373162a 0x15cc01f8af90002 0x5d43d6401186be 0x15cc2598d5d0022) (w 0x414b833106be 0x9413381b7040a 0x14bc14a803f15f2 0x3a9c19d89148023)))) (q (q (q (w 0xfc000827d15a6 0x183c3a6427d9d56 0x183c3ff42978ea6 0xcc601f8001100a) (w 0xa5a13ec1b704f9 0x24546e183dd9c2e 0xfc7558dbf1d4e 0xfd43078e3887eb)) (q (w 0x3a9c48a8dc3052e 0x44755827d1b7e 0x46012803f052a 0x19a445b85991015) (w 0xe5400e86d884fb 0x1cec039803502aa 0xb841398b150376 0xb0c16282d705b2))) (q (q (w 0x204401f80d704fa 0x1d7c0b881bf1012 0x6fc4098afd06be 0x12cc6ae81a70a5e) (w 0x183c40b835f0ae6 0x444e48df115fa 0x81401f8001004a 0x1dd2008c267037e)) (q (w 0x31ea00ec7770c1a 0x283c01ac8c71146 0x35746ba869280e7 0xa8c6568cfb0d92) (w 0x44102800105ae 0x94c12c822704d2 0x18344014155807e 0x5541b941bb900a)))))) (q (q (q (q (q (w 0x1dda0aac03f004a 0x4c472b81bf8c1e 0x1c842974267828e 0x1d410786570c4a) (w 0xb5c4af8251052e 0xcc4113826906e6 0x940aa803f0022 0x5561ba803e80eb)) (q (w 0x1614259407580ea 0x2202139cd5d1b42 0x51a13ec8870c1e 0x29c41808c39001e) (w 0xa56755803f0002 0x1c005808f0771 0xcec0fe8a71052a 0x33a432f85e0852b))) (q (q (w 0xdb40fb87bf035e 0x245216cc2a5007e 0x9f416c8c39052a 0x20c4c4866702d2) (w 0x14bc755833101c2 0xfc000802500f6 0xa941348011040a 0x3584711429580ea)) (q (w 0x15cc148833d0676 0xa9401f800106be 0x1c6216cc29500ea 0xfc36481ff069e) (w 0xb6414a8075054a 0x2d8c2d28b8c85c3 0x2cc3918a25070e 0xd7400580bd0182)))) (q (q (q (w 0x584152800114e2 0x2f601f8df5095e 0x30601f80010375 0x20c5b486670571) (w 0xfc06080010652 0x4405e81bb867a 0xb846fa807504d2 0x2f616c8295007e)) (q (w 0x37d405e81bb0521 0xfc00082d905c2 0x1d415282690022 0x1cc34940bd852a) (w 0x354c530835f04e6 0x7dc12c8cad0d92 0x405e822706da 0xa940088205007e))) (q (q (w 0x1ce012829500ea 0x18944638a831759 0xc3433a8673121a 0x1d60b8803f04e2) (w 0x30403a8bf1008d 0x12f425780730022 0x1fdc47c87f2817b 0x1d44028b7b0efe)) (q (w 0x2f41af82fb01aa 0xc942a780110002 0x4f43c04075807e 0x1d7c17d87a3069e) (w 0xaac03a8afd0e76 0x2f601f8377007e 0xcec19e82fb0439 0xfc05e83770672))))) (q (q (q (q (w 0x195c3128db0817b 0x5c419480790426 0xb5c05e80c115f6 0x4401f800106ee) (w 0x221c3068884817b 0xcec4f68df50377 0x33ec6ae421d807e 0xce410e8d610d26)) (q (w 0x87601f80010676 0x1a4a139ca01007d 0x103c1a7857109f2 0xb6c60a878d0a46) (w 0x9cc424807911f2 0xc3433a88ef1372 0x1fec43f827110ce 0x357444387491026))) (q (q (w 0x41af85730966 0x8741928011007e 0xc2a148c205017a 0x1b2214ac03f0002) (w 0x37d414a834b069e 0x2f410e82910376 0x221a05ec205007e 0x23b43e78df500ea)) (q (w 0xddc5008361069e 0xbb41ae421d807e 0x417f829182c2 0x255c3e74295807e) (w 0xddc10e82951ac2 0x2f4212803f1402 0x1eb41a4852e843b 0x354c1af8a3f06ee)))) (q (q (q (w 0x255c212803f0d92 0x2f605e8273084a 0xfc1bb8d610521 0x206a139c0bd04e6) (w 0xddc6b0888500ea 0x2f46fa821d0c1a 0x55401f8273067a 0xd2c099878c80eb)) (q (w 0x96434982f906e6 0x12cc6ae807504a6 0xfc000835f0ae6 0x357476880bd840a) (w 0x41af85730966 0xfc03a825d040a 0xd2c099877e82ab 0x5c465682f906e6))) (q (q (w 0x1d412e8ed102aa 0xd7c2b984b31aba 0x556102803f0002 0x14443fb83cb0fe5) (w 0xfc00087fd0386 0x30a440a41c386be 0xfc6a98c1701aa 0x1eb467087b481ab)) (q (w 0xfa10ec03f02ea 0x17a427d427386de 0x87413987cf0f46 0x129401a850d09b2) (w 0x83432a86e506be 0xd405e8748806b 0x195437281c301aa 0x12cc6ae8155041a))))))) (q (q (q (q (q (q (w 0x814000835f0ae6 0x89c12982590a9e 0x4401f807504ba 0x8144f688bc806b) (w 0x1d4129825900e6 0x11a039c035007e 0x38409740bd8b22 0x14bc57780c10202)) (q (w 0x1e4107865b1256 0x97457d8011044e 0x1cc57e803f00ea 0x9401a8329006a) (w 0xd64798bc28023 0x2222039c95f06e5 0x245203ac88f0c1e 0xcec19c895f14d2))) (q (q (w 0x183c43540d5807e 0x128c2bc80bc82ab 0x35c0df41c38852 0xcc401f8001040e) (w 0x24541a78266837f 0xfc5008c3906ea 0x4401282079d56 0xc14041823c843b)) (q (w 0x9444af8373064a 0xfc0788133052e 0x89c008802500ea 0x3540394075843a) (w 0xc04039c03f04a2 0x9403a881d01e3 0x205a133c21d0022 0x99c307807501e2)))) (q (q (q (w 0x1d610e8011004a 0x2452078c0110f15 0x944133c95f16f2 0xf74755803f1bae) (w 0x1d40a380f10c1e 0x460088025043a 0x1d640b860f1039 0x21c2078c4ad1a75)) (q (w 0x187c0cd415582aa 0x5bc08281030372 0xb14187830d174e 0x19b43158991064a) (w 0x1aac0a7837f06e6 0x2d1c58982d70d66 0x40e138803f0322 0xc9408086b704a9))) (q (q (w 0x40c231803f06e6 0x33c1ba41038662 0xc4c19283c3036e 0x9c401f89c50bba) (w 0x199434788fb0202 0xb5c4af82c10cd6 0xcc400882710206 0x10543c540cf837e)) (q (w 0x7ec667827d1332 0xa5c1ba8079044e 0x81401f8abf069e 0xa5a081c3310022) (w 0x1182082c147027a 0x22dc35885990386 0x2504334866b04d2 0x9f40b883910586))))) (q (q (q (q (w 0xc940f881ff128a 0x40c082825106ea 0xfc16b895f0202 0x8f40df83030662) (w 0x440aa80cf008e 0x41625685008207 0x18146df895508e2 0xbba09ec03f02c6)) (q (w 0x5be0d7846317fa 0x24540d18ea704ae 0x40c3d58377027a 0xfc0678047047a) (w 0x2bfa067c1550022 0x136411e8391123e 0x265c16141038662 0xe4423086b30cda))) (q (q (w 0x5c42978103047a 0x1cc17741038662 0x19b416182d706ee 0x118c5a386b3047a) (w 0xcc413e81710206 0x14bc023842d037e 0x8bc24b4103807e 0x64601f800106e6)) (q (w 0xcf419c833b0fc9 0xfc0818ce90322 0x5bc753410382aa 0x257c48a8377140a) (w 0x81401f80d50676 0x5c448740d58022 0x2514160827d0cd2 0xa5c0fd826900f2)))) (q (q (q (w 0x1cc16b895f063a 0xdd41b9822f044e 0x40c09e823d01aa 0x14bc0df80cf00ea) (w 0x94008803f0662 0x94c29b81c080e7 0x13ac2b189a880eb 0x28041b983390ba6)) (q (w 0x81403a800d05f2 0x15cc01f8d610022 0x1ce039807586be 0x1cc03a802512b1) (w 0x355c151837080e7 0x320c2b1800d088a 0x12b432689870a6e 0x44102803f0002))) (q (q (w 0xb94236824e80eb 0x137203cc60d0eee 0x8445e18aff044e 0x1abc32e88ef116e) (w 0x13a2067c1710d66 0x190453086db032e 0x128c254858b0b22 0x3b416140d58ae6)) (q (w 0x144c06a41038cda 0x166457f83c3081e 0x1a9436c8d711786 0x117c214846b0206) (w 0x1e43ba80cf08c2 0x4428381710722 0x20c755854f0182 0x106429a88e080f3)))))) (q (q (q (q (q (w 0x40c352892300ea 0x44256803f08c6 0x10a41c38b08819f 0x1acc491845d00ea) (w 0x3aac01f852f0d4a 0x1d600880250652 0xfc32e866d05c5 0x354067807481ab)) (q (w 0xca404180c11d56 0x238c4694075804a 0x140038a7f1b5a 0x12b403a81690036) (w 0x14bc10280790376 0xca401f800116d2 0x1cc012801d0022 0x1d609b8afa8023))) (q (q (w 0x244c10c407984ba 0x248c26a869f0716 0x45b4852f09de 0x11c1948eab007e) (w 0x5c40dd81690022 0x33e01280730182 0x436482ff0f55 0x1e45004103807e)) (q (w 0x3aac06780798206 0xfc0398025003a 0x6ec4918078819f 0x1a9435984610722) (w 0x11c21680cf01aa 0xca4041801d0022 0x2da475580c115de 0xfc00080250a5e)))) (q (q (q (w 0x10a41c0401180e6 0x1e604180ae80e7 0x4400b80f71d55 0x1d2060c025007e) (w 0x3040d9856f084a 0x3aac01f824d003a 0x760088017004a 0x3aac1268a010205)) (q (w 0xfc0088017004a 0x194c0ca401d803a 0xddc1ba8d610daa 0x4400b8001049a) (w 0x81c03ac01d007e 0x8fc13340c1804a 0x3041228075004a 0x33e0088017007e))) (q (q (w 0xa5c0678133028d 0x5c01f80c10496 0x1d601280750022 0xddc1ba81f10da9) (w 0xfc1268075003a 0x1c02060c011002e 0xccc4af82f903e2 0xfc1a58280819f)) (q (w 0x33a06ac02512b2 0x74012803f0182 0x3541b9401d80ea 0x257c03a82450f5e) (w 0x5c00e824d047e 0x46012803f0022 0x44305401d919e 0x2234633886e807f))))) (q (q (q (q (w 0x2b9402340758022 0x291c05f84528183 0xff2063c0c71686 0x1122067c79b1d3a) (w 0x103c250848105a2 0xa0c25181b708b6 0x26e447785251d5e 0x4ba06ac01111d2)) (q (w 0xbc466b40f793d2 0x6244ae822318be 0x1c4041801718d6 0x261c2b182208207) (w 0xe1c0eb89a7114a 0xa143dd815f070a 0x5fc25682f30552 0xcaa00dc01b099a))) (q (q (w 0x33da09ec4ad18aa 0x12b41dd86f109de 0x12ec25c863a828f 0x2bdc34e41558022) (w 0x57e0088c150a4a 0x109449783a513f1 0x149475f416f8842 0x123c37a803b042e)) (q (w 0x14bc4f4862d0fc6 0x9041ac403b8022 0x7cc0924191848e 0x6565f38221137e) (w 0x32f20cdcd7303d9 0xef448141b980b6 0x2efc52041bb8022 0xe2c0158223002e)))) (q (q (q (w 0x6fe008807b09aa 0x1c446c88db03dd 0x10b409f41d7881e 0x4fe0088047164a) (w 0x273426588cf06a1 0x2da417e8abf1b86 0x10844fc85df00f6 0x127c5138cf7084a)) (q (w 0x446bd42078022 0x85c4f58824842f 0x1bd434289470812 0x1ec01289ab0df6) (w 0x1ec08182178b72 0xfbc48580170002 0x1364207832503ee 0x230210ec49f0bbe))) (q (q (w 0x40c47a422f8022 0x8bc444886b102e 0x18c5538227002e 0x484356811114c6) (w 0x1274207821d16fa 0x106c012854700f6 0x1364212842113f2 0x3a64033849f0bbe)) (q (w 0x111c092423d8002 0x19c11e83451b12 0x33dc10380011d32 0x127c24e85a9144e) (w 0xee2103cc4705ae 0x16a451389f901e2 0x1441c4800500ba 0x81c0b78cbd11b2)))))))) (q (q (q (q (q (q (q (w 0x9421284210836 0x247417e40f1893e 0x4840e8811082df 0xbd20e8cb7d0406) (w 0x9d40e881f300ca 0x5bc000822d1d32 0x127464a85670a6e 0x289c67b85df01e2)) (q (w 0x279c082416f893e 0x289c1db816f0f76 0x1022082c49f0bbe 0x23cc1e18017177e) (w 0xdd446680d9047e 0x5be008840f1d32 0x7e465e805b0241 0x4820e8c49d01b2))) (q (q (w 0x19665e805b00ca 0x19457881f30401 0x2b22032c49d02de 0x32f446f8017177e) (w 0x7dc4b981ff0786 0x4403d840f00ca 0xd1419d8e9880cb 0x78e0e781e302df)) (q (w 0x1962d489e700c9 0x27d4036800b0195 0x3220ffcaf107f2 0x2efc44e89711332) (w 0x274c462807b002e 0x2ff40d5840f0e62 0x25d2064c52f034a 0x2e3418c851d13ce)))) (q (q (q (w 0x80624e8025197a 0x76408489d31b81 0x32c10041d9804a 0xd6c0ec8a8d0192) (w 0x3a64012849d03fe 0x19467b81ab1d4e 0x4142d485d901e2 0xd432d40c9893e)) (q (w 0x5c27b8bbf12e2 0x1ec28e893b036e 0x32f4064841907ee 0x14bc0ff835b03b2) (w 0x6940d58e9917fa 0x17640328cf71d4e 0x103c01281050b52 0xd6078849f093a))) (q (q (w 0xc6411187370239 0x19624e81ff03ba 0x3b52064c1bf1789 0x22c064815b020e) (w 0x69420780651802 0x6cc5f98e990362 0xe0c04680250356 0x424552406587f2)) (q (w 0x12741fc80650016 0x2efc78240659d32 0x233447981ef00e2 0x1ec03284271466) (w 0x289c5468bf30b52 0x3a9c0d981a50356 0x3c424f840f19ee 0x1960088025006a))))) (q (q (q (q (w 0x12bc6d98c9515e1 0x3a6417e83a10226 0x58401a80f1093a 0x2922064c06502de) (w 0xdd464a81f915e2 0x1940b780c915f2 0x264a032c0f1093a 0x2bc2064c0010866)) (q (w 0x29241a7837503f2 0x1c52082c49d0197 0x32542d48ab5095e 0xd40788001020a) (w 0x1a844b6410580ca 0xb1c363810d1d62 0x325455a84af088a 0x14bc01a80f1081e))) (q (q (w 0x58408282fd00ca 0x160c70c41138022 0x4ec415411d8022 0x40c0af41bf8e96) (w 0x1d343a4873d065a 0x1ec012873b0ea6 0x4dc09d876082bf 0x874578415f82be)) (q (w 0x140421383f707f2 0x127c24e85df076e 0x57a0ecc9e702c2 0x7642c98e1d023a) (w 0x44c4f3807b037e 0x5840828e9905fa 0xd407882d7081e 0x7fa01ac0650a5e)))) (q (q (q (w 0x289c74c835b0b52 0x19401a8cf71d4e 0x127c24e802501e2 0x38745df8262806b) (w 0x272c0df8017119a 0x4403d840f0d9e 0x25cc5788e9880cb 0xfe472280650966)) (q (w 0xbf421383f707da 0x16fc0d989e713f2 0xed424f849d13de 0x442032c035004a) (w 0x7240f98121018a 0x5c64989bf032a 0x103c0eb81ef1946 0xa6c2b38161093a))) (q (q (w 0x704466814111e6 0x28dc52d85670962 0x325401a849f0bbe 0x440b082fd00ca) (w 0xf546518016818b 0x23cc14d81d703de 0x12c40b0840f119a 0x1b3a078c011006a)) (q (w 0xd425880f10a6e 0x15ac0e8813e81e3 0x5ec25184b30a6e 0x164c2ec80f10e56) (w 0x940b082fd018a 0x19464a852f006a 0x38e07182fc818b 0x1144078c9f51491)))))) (q (q (q (q (q (w 0x3141ad80e3144e 0x127c24e8065070e 0x3a441914065804a 0x44466892b0a2a) (w 0x56c2e58df2818b 0x31474283990066 0x193c5b4808d0526 0x4bc5068e98818b)) (q (w 0x24ac062800b00da 0x22c00b8bbf119a 0xe1c64a8c3f07a2 0x2a344f7845116d2) (w 0x6940d581b1144e 0x127c24e81610366 0x1940128035076a 0xe9c259406d8022))) (q (q (w 0x2cc44ff86950e56 0xa1c548839b17ea 0x106401283b5000e 0x319429b84b28117) (w 0x1bc40d040c58d0e 0x2efc06284b1119a 0xd1457840c58022 0x109c1fc8e99020b)) (q (w 0x941da849d192a 0x3f42288bcc8227 0x159c190831d0bbe 0x279c62f81f903ee) (w 0x5c089808b018a 0xed424f849d081e 0x34bc044408b804a 0xe8c1218b6f043e)))) (q (q (q (w 0x14c405b4089838e 0x3254213804107da 0xed424f81c70112 0xbf4071808b004a) (w 0x10601a806500da 0x419d8701092d 0x94c64a80ca80cb 0xd3c524406d893a)) (q (w 0x1b6020806d06ea 0x1f3c3da85271aa5 0x1b43d68089801a 0x940208ea70a5e) (w 0x4401a8047093e 0x4401280888083 0x32f446c806280db 0x26c369835080c7))) (q (q (w 0x2260008b6900f6 0x24ac044807101ed 0x2afc1ba81fd119a 0x2da4036806504a2) (w 0x127c0008ea70a5e 0x9401a83b5008e 0x44020842500f6 0x5c26c821680cb)) (q (w 0x23cc0eb890b0e56 0xbf403d82d7081e 0x106c012854702c2 0x7c40fb8325084a) (w 0x44466408980e2 0x844dd86bc8117 0xee404d80070da6 0x7f40fb808b0112))))) (q (q (q (q (w 0x226259816105fa 0xea05bcd9f154d 0x26c32281f3063a 0x109420786d3058e) (w 0xee01280b7002e 0x8416a831b14c5 0x191409082030772 0x3a640b0849d00ce)) (q (w 0x106c01285470076 0x294c4fc403b884a 0x1ab418d845102ba 0x2bc45be8121024a) (w 0x24c02a82031d32 0xbf424f849d0076 0x106c2a384b302c2 0x1040328089084a))) (q (q (w 0xee01a8025076a 0x136400888c10b71 0x2bc409284510bbe 0x3a6424f849d081e) (w 0x22401d82270132 0x10940128035076a 0x18ba01dc0650082 0x1560b081f703a2)) (q (w 0x1bd42c085590929 0x9a43ed862d1322 0x1364101831d0a46 0x114408885df039e) (w 0x2df40908125002a 0x12742078e9900ce 0x128c4b98425008e 0x15403188db188e)))) (q (q (q (w 0x58401d803500ca 0x560088041093e 0x5c46688f31c81 0x13541c5839b16ca) (w 0x7ba01dc0110962 0x296446688f3060e 0x6940d5803b0656 0x19400a80e30366)) (q (w 0x104212841b00f6 0x103c0128035076a 0x16e200ac011093e 0x18b437a80171356) (w 0x225201ac011004a 0xee00888890efa 0x1fdc40285270ff9 0x310c5fb81690586))) (q (q (w 0xd401d855f044e 0x18b448186f50c4a 0x2da429780470966 0xd6008802500f6) (w 0x25c05f803302ad 0x132c26480610126 0x16342c78125023e 0xf3a019c49d1d32)) (q (w 0x311c2298435017e 0x127421289f90066 0xaac15682a305f2 0x177c1db82f1011a) (w 0xce24f8015055e 0x109c1fc81251491 0xedc15582ad093a 0x127c00a82af0bbe))))))) (q (q (q (q (q (q (w 0x106407840418066 0xab415580330082 0x5624e801502ca 0x1c46518195002d) (w 0x11440e0803d093a 0x3ac44f385b70b52 0x268421285e3081e 0x159c1bb84f90ac2)) (q (w 0x4400a849f0bca 0x159c1bb84250282 0xce24f80150bca 0xf0c0858a4711b5) (w 0x84c2048211036e 0x1ec041807b004a 0x182c32e88cd11e6 0x148c36740418022))) (q (q (w 0x10441685591356 0x132c00b862d0dea 0x5a40d48aa10312 0x178c20780251142) (w 0x542f284d91a56 0x1060088033093e 0x20ac25182310b61 0x20942168527164a)) (q (w 0x178c2c980251066 0xcc03d849f002a 0x156008852f008e 0x136455083690069) (w 0x1c46cd81ee806b 0x5c36780350446 0x156411382350a46 0x1364695840f045e)))) (q (q (q (w 0x1ec24f80150bca 0x1bd402a80410066 0x4446688f30c5a 0xd602a80330612) (w 0x128c592842d1dcd 0x164c2978055006a 0x11c24f80150bc6 0x34c03c40358022)) (q (w 0x8d43b08807104a 0x233449585b9045e 0x10600884d9002e 0x40421685bb0bb9) (w 0x1d84403882501a6 0x244c3ed8949008e 0x44466892b1206 0x12413681c480ab))) (q (q (w 0x40418886710bba 0x1ddc3b4832d150a 0x81402381390ebe 0xd1c4a488fb0082) (w 0x15640f587db1322 0x15411d862d0dea 0x179426c807b045e 0x16e4207849f002a)) (q (w 0xcc01a852f004a 0x8bc5a240358022 0xdcc11381f70566 0x103c01a83771d4e) (w 0x542f284d90bc6 0x33da01ac033093e 0xddc753837303ee 0x542f180350b56))))) (q (q (q (q (w 0x7dc5784049893e 0x19c213406383f2 0x311c271406580d6 0x87c11084cb0e06) (w 0x4140f8852f0082 0x33dc031806515e2 0x127420780250a02 0xcc03d8d2b0bca)) (q (w 0x542f185a90b56 0xd40248e99093e 0x102c720810e8083 0x233437a88f304d6) (w 0x1ec26c840f0c5a 0x179402084f30092 0x44019849f002a 0xe9401a40338a5e))) (q (q (w 0xcc24f80150bc6 0x404104812e802b 0x1d4c39d8d730e1e 0x94070813b1222) (w 0xd6c0ff40338a5e 0xd674c849d004a 0xaac09283f913e9 0x1aa44154041855a)) (q (w 0x20cc39e80d50032 0x66297849f004a 0x1ec423810d1d42 0xd40b189e71916) (w 0x644124035802a 0x1d2200cc07b105a 0x1d2c4f184ad0926 0x1d343a980d51206)))) (q (q (q (w 0x43400c813b0ea2 0x1eec645807b0946 0x5940b085c113ce 0x14bc00a849f006a) (w 0xf9200cc011004a 0x1c4438d826d0906 0x18b420b8f170cfe 0x1cfc2ca832d0202)) (q (w 0x1d3439987530e76 0x4421687510e7a 0x54297810d0276 0x11c03d8055004a) (w 0x6600c89e70a5e 0xdcc01ac34b1491 0x10452440498032 0x12740b280490083))) (q (q (w 0x385426a8e128093 0x5417f81b3034a 0x11741c583910002 0x279c03d852f08c2) (w 0x6448189130092 0x12b447840558022 0x1ce40f68d6712ce 0x19607089ad0ffe)) (q (w 0x1fdc3f681ed015d 0x10a42c7826914f6 0x24ac479806500aa 0x4297840f119a) (w 0x2a2c3dd89e700f6 0xb5c01280150032 0xe2c6cb40558022 0x28140d78e410a3a)))))) (q (q (q (q (q (w 0x7dc007801703b6 0xddc1b988ff19f2 0x12446688f300aa 0x324003800b197a) (w 0x241c03d840f0f76 0x5400c8a8b13ce 0x5a007c011004a 0x12612281670f6e)) (q (w 0x7dc024803519f5 0x1ec207837706e6 0x6446688f313ce 0xd6008800f0962) (w 0x862020c1650081 0x6945b484d50716 0x1fb2024c0010366 0xb0c0cd87f7015e))) (q (q (w 0x102c21687d680ab 0x5a426a838b08c2 0x244c312852f00aa 0x2334479892b1206) (w 0x343459240658022 0x3844d68805085a 0x12467d8c8b00ca 0x12c401a82d70082)) (q (w 0x127420784a30966 0x11c4f3807b0a5e 0x44818913001e 0x4401280150032) (w 0x26b40f68d66806b 0xa7400b404981c2 0xf9c01e8071177e 0xb5c020805502d2)))) (q (q (q (w 0x240c312807b093a 0xd436780491256 0x233447989e7120e 0x640008025002a) (w 0x106008840f0a5e 0x2c4665852719b9 0x89c2af84d90e56 0x1b3c01d804106ee)) (q (w 0x240c37a89e3006a 0x54297840f0c5a 0x644f3890700f6 0x440078047004a) (w 0x12b42ba8a4c801f 0x102406f8ae88033 0x1a3c097825b0816 0x2334489892b11e6))) (q (q (w 0x4043d288271206 0x14bc03b810d0276 0x426180110002 0x3ac4207800f086e) (w 0x4ec40340358002 0xd600080350e76 0x3843ce87f9140d 0x106080812f04b6)) (q (w 0x1e840708b2700fd 0x387402087ed1022 0x102c204838d0726 0x240c489852f00ee) (w 0x233434788f31256 0x10dc20787990022 0x1802020c035001e 0x93407383771402))))) (q (q (q (q (w 0xcc03880170e7a 0x404070807f00f2 0x1d043a2873b0e72 0x19fc312892b0082) (w 0xd43168903119a 0x54297800f192a 0x11045f9400f8022 0xce57c8529049a)) (q (w 0x1d2c14185f10f0d 0x894462836b036e 0xb7c0cd81690412 0x1d143a987410a5e) (w 0x1894316867f0e72 0x233434788f31206 0x945df801700e2 0x35402340358022))) (q (q (w 0x14bc24f85270083 0x30cc5f040558022 0x1543a581d51576 0xd439e80330e9a) (w 0x103c0388bbf002e 0x1d0400a8751001e 0xd63a280250ea6 0x3ec503846508b9)) (q (w 0xe341c9847700cb 0xd4205840900fe 0x240c466891311e6 0x1d1c00a8751081e) (w 0x3843a287330e82 0xd6008852f0e72 0x2b8c2b281b91275 0x127c24e80c71686)))) (q (q (q (w 0x6ec3fd406b83aa 0x87c0b485570156 0x1ac00682490252 0x754019832713ce) (w 0x14bc007840f004a 0x4401a8077002a 0x1ae00880aa8067 0x23cc2058ae90811)) (q (w 0x1fe44f388cd086e 0x36c07080df0f3a 0x4ba044c011081e 0x24ac5038417015a) (w 0x233421b80471a1a 0x1fec35389e70032 0x1ac3ce87f9100a 0xe34044841f081e))) (q (q (w 0xf141e6852f0726 0x5244c440198022 0x279a046c14b029a 0x55443e4093886e) (w 0x3ec23a8093140e 0x441c9838d00fe 0x10240448019011a 0x103c29788cd11e6)) (q (w 0x102423b84610022 0x244c49588f3025e 0x5c0448903119a 0x5401a80770066) (w 0x44012840f0a5e 0xce0088a408033 0x2260128b0b0279 0x5944b981cf15a5))))))))) (q (q (q (q (q (q (q (q (w 0x9a445a87908127 0x6dc2c084f7113e 0x24ec28e84a3002e 0x11c04989750b62) (w 0x24e01a800f004a 0x22143dc8465140d 0x1174049808910e6 0x4bc077847701f6)) (q (w 0x25ec495865d0266 0x240c466860b1226 0xe2c00c806b0786 0x1dc0198393071a) (w 0x14bc2078015006a 0xd403b8ac90022 0x11a049c011081e 0x11641e182b50112))) (q (q (w 0x102c204838b071a 0x1fc440288cd11e6 0x37c478879d0ff2 0x6404980db01c2) (w 0x5401a807700d6 0x44012840f0a5e 0x21d435380648033 0xe4c1e683c5025e)) (q (w 0x12460a843f071a 0x23cc4dc840b0812 0x233447489131256 0x103c00c80751206) (w 0xd403b80150a5e 0x4d43c440198022 0x1fc099810d01de 0x1dc00c89ad0022)))) (q (q (q (w 0xd43cc8035001e 0x66750833e801f 0x2bb412d400f801e 0xa0c25486cb0c3e) (w 0x1f404086bb036e 0xd6008837f029e 0xf0c3678a6b0b61 0x103c0128409007a)) (q (w 0x44007842500f6 0x22042c188888093 0x89c120855d0b62 0x18b437a840f006a) (w 0x1a3c49589031226 0x23cc0248083002e 0x3c212807b119a 0x220201ac011004a))) (q (q (w 0x942c1888701aa 0x109403d849f081e 0x2222032c011001e 0x148c01a406b99ba) (w 0x19403580358d9e 0x109400a84d90e56 0xd203ac573001e 0x82426240358ae6)) (q (w 0x240c117839113c6 0xd401e888910fe 0x109403d840f00ca 0xd60088075001e) (w 0x66400b80830065 0x141445281a90716 0x5420780350e56 0x3c212807b0842))))) (q (q (q (q (w 0x5842d888688067 0x103c26c8505150a 0x944388421002a 0xd6007842510d6) (w 0x58434d83c311b5 0x1b3c2d8852302ca 0xe4426d8a8510d2 0x21ac01a872b10ce)) (q (w 0x94019886f10e2 0x109403d8015081e 0x14f2019c011001e 0x7d40fd88db0d76) (w 0x1b3c2d8816502c2 0x109403d840f004a 0xcb4447403d801e 0x40435a8311091e))) (q (q (w 0x39c11081a7036e 0x10b400b81910d06 0x1240eb80b10106 0x5940b08c8b0e56) (w 0x1a3c48189e3002a 0xf401d860b0c56 0xcc02388cd11e6 0x94007842500f6)) (q (w 0x32dc43f40758022 0xf2c119407780d6 0x82411740898022 0x2c4044806b00ee) (w 0x278c00a840f0092 0xec47489b91206 0x11c46688f3007a 0x94007842500f6)))) (q (q (q (w 0x66476b406b8022 0x6bc04d897d184e 0x6d4255839b0056 0x1ac39588a50a0a) (w 0x10842128015036e 0x2334479803d001e 0x1aec20540778022 0x2294282838b035e)) (q (w 0x108400a840f0e56 0x226007842500f6 0x1574117850919b9 0x12403586bb044e) (w 0xec03a80770112 0x233437a88f3007a 0x9401980470c5a 0x109403d8015081e))) (q (q (w 0xce2978011001e 0x4421685951649 0x404196830e8077 0xe841f487fc8093) (w 0x1ae4348049102a 0x43fe8a7d0edd 0x1114134806b1056 0x223c623803b008e)) (q (w 0x3c00a8869111a 0x240c312852f0066 0x44012860b0c56 0x221c01d804680d7) (w 0x322c3958065110a 0x6dc00b86bb048e 0x160c60a8ce10106 0x109403d8015081e)))))) (q (q (q (q (q (w 0x26e42978033001e 0xf4035802511d2 0x1cac35c403d8022 0x278c01e886b006a) (w 0x109403d80151206 0x442978033001e 0x2152019c0110d42 0xf8c31d40358d72)) (q (w 0x188434b83d31622 0x101c20580450102 0xf600888cd11e6 0x89c1b183771049) (w 0xa646a2855d0bea 0xf422a8a2b05ae 0x2c942be819f0862 0xd425680470b2a))) (q (q (w 0x1c4438d89e312f6 0x21ac31689030dea 0x21bc41c87b310e2 0x311c21b84a310aa) (w 0x3c212807b0066 0x141c012840f002a 0xf3423f40358022 0x3ec12d403d81fe)) (q (w 0x3cc0f4805e808b 0x11f42fc83eb0aba 0x1a4431884850a5a 0x102403e86210006) (w 0x1ee44398045140e 0x1a3c02384ad1102 0x1c6c489892b11e6 0x240c466803b0dea)))) (q (q (q (w 0xe441bc84a30c5a 0xe0088393071a 0x281c31083bf08f1 0x24ac3478045007a) (w 0x10b448188cd1226 0x1f2444284ad008e 0xe341c9800310f6 0xe00883790722)) (q (w 0xc941968d851061 0x3c40d81010622 0x1bb4416405f802a 0x205c540881280cb) (w 0xc946c2806480d7 0x128c0078425065a 0x12b40358a9d0066 0x18ac02f803b008e))) (q (q (w 0x128c481860b13c6 0x25d428e81b71276 0x1c4720801705d2 0xc20383c30816) (w 0xcc6238437006a 0x3c048842500f6 0x44012840f002a 0xee57584088007)) (q (w 0x2b0202fc0831c82 0x226c2568047085a 0x23cc48189130006 0xcc01a8015119a) (w 0x130201ac011004a 0xd466588871982 0x278c2518003112a 0xcc46688f31206))))) (q (q (q (q (w 0x9400a800f084a 0x20aa001c52f0022 0xd616b82df13aa 0x29b40098469140d) (w 0x441c5839b080e 0x65c234859e80cb 0x14142ac85d114ea 0x5a403284d509b2)) (q (w 0x17c00b80351ae6 0x24ac479868f008a 0x1bd438886251226 0x22343de88751076) (w 0x1ff43168903119a 0x311c21b842100aa 0x54007842500f6 0xcc00184af081e))) (q (q (w 0xb2a01ac0110a5e 0x127c01a80d50002 0x12cc007842500f6 0x51201ac0330006) (w 0x2a3c4f88115066a 0x168431e829f06ce 0x7941e389010d22 0x139c272850b0a1a)) (q (w 0x1bd4388871b1372 0x23a4542852515b2 0x20e43d988690c5a 0x24401a886f10ca) (w 0xcc62384370946 0x54007842500f6 0x442978003081e 0x1142958b1c802b)))) (q (q (q (w 0xe341c9850b0812 0x24ac479868f1372 0x23a40c283cb1226 0x21dc4448903119a) (w 0x54435883d0f82 0x311c21b84a30a5e 0x3c212807b0066 0x560088003081e)) (q (w 0x114285807d1a11 0x26e41c68393182a 0x244c49588f30d1e 0x240c46688e9030a) (w 0x21c444a888f0f0a 0x218c43e87cd1082 0x10dc2518003002a 0x109403d8033188e))) (q (q (w 0x44012840f001e 0x1ee44398a068007 0x564a28046801f 0x11a019c4ad12a9) (w 0xa14023403584fe 0x17e2d5804680ab 0x11a032c58b008d 0x12b4023406b8b1e)) (q (w 0x1de46a804680eb 0x173a040c01106d5 0x161c02340898022 0x24e00885f88123) (w 0x17da04bc0110be9 0xa2402340998022 0x2b62d480468157 0x11a058c28d008d))))))) (q (q (q (q (q (q (w 0x15cc25840b78516 0x3162b989ee817f 0x29ea063c723008d 0x288c02340c98022) (w 0x3560088a6c8197 0x11a071cb09008d 0x4431640e79156 0x3ce00888b281e3)) (q (w 0x138207bc0111205 0x4447440fb8022 0x42e0088a78820b 0x11a086ca25008d) (w 0x1eec023410f888a 0x44e0f380468223 0x11a08ac01102ed 0x15cc5af411d8ef6))) (q (q (w 0x4a62b986bc824b 0x11a099cbd1008d 0x15cc2ff41358e6a 0x5066778046827f) (w 0x11a0a2ca4d008d 0x232c02341499a46 0x53e2ea80468297 0x33a20aaccf3008d)) (q (w 0x362402341578ae6 0x5765b0804682b7 0x11a0afc51f008d 0x2b340234177972e) (w 0x446a7417b8022 0x64654b8046830b 0x11a0cacdad008d 0x31f402341979432)))) (q (q (q (w 0x66e6d180468333 0x2f220cfc0111755 0x39c402341a18022 0x69e5a58046834b) (w 0x11a0daced9008d 0x4409641b9889a 0x17b4023412d808e 0x7060088f168377)) (q (w 0x11a0e2ca11008d 0x50c02341c999ee 0x7466df80468287 0x11a0eac3bb008d) (w 0x44396415982b2 0x766008852683af 0x11a0f2c605008d 0xf7c02340e581ca))) (q (q (w 0x1fe008807e83cf 0x11a0f4c0111269 0x26cc02341eb8892 0x7ee200804683db) (w 0x11a0fec011082d 0x1bc02341ff9512 0x80630d804680df 0x11a101c573091d)) (q (w 0x44528420792aa 0x85e00886888413 0x11a04ac0110129 0x10f4023421d8896) (w 0x8865b68046843f 0xdea116c573068d 0x15cc1cb422f8ae6 0x4600882b48463))))) (q (q (q (q (w 0x11a119c3a1008d 0x33c023423b8886 0x40e0818046819f 0x11a00dc01b008d) (w 0x51c023413d827a 0x78e0f18046828f 0xb32019c033008d 0x5940b182af14c2)) (q (w 0x8f65df86ea808f 0x1ce211fc0f10cfd 0x244c07b4243826e 0x6c43cf4245968e) (w 0x4e43f78377157e 0x1aa124c75d062e 0x4e43f7424b84d2 0x1fb4314808a849b))) (q (q (w 0xdd45b487f7067a 0x28c038824d062e 0x9263ae82490006 0x1d741248caf0499) (w 0x93609c875c8493 0x90e3ae82490485 0x113a124c1ab13f5 0x364021800b00b6)) (q (w 0x16e0fc81f70942 0x9440287e11455 0xdcc17c880305ae 0x9343f783170696) (w 0x10a403540d98486 0x14bc04586b102da 0xa8c15782f91006 0x4e43f7834b06e6)))) (q (q (q (w 0xc5c3ae824301b2 0x5b60c9864c81b3 0x4120c9c42d03f9 0xebc5d141fd916e) (w 0x2d605a80bc8487 0x8aa125c5930495 0x2ba423c422b8752 0x13c41218642849b)) (q (w 0xbc46a581508487 0xb9c045415185ee 0x20611f8080849f 0x3161c284f10189) (w 0x8fe1b982b311fd 0x2072128c46301a9 0x1c6c04b8871015e 0x2be04580f11256))) (q (q (w 0x102a129cbbf00fd 0x3494450403b8076 0x93a12ac16505e2 0xdf41bc88370dbe) (w 0x97609c876284b7 0x207a0a0cd490281 0x96c3f8800104ba 0x29840f1828e84b7)) (q (w 0x51c377425d8552 0xe141c3811d07b2 0x1d40ca825d0222 0x62c0c680e70352) (w 0x47600280070396 0x474099825d0329 0x1c07381a900ea 0x6a08ec1cb031a)))))) (q (q (q (q (q (w 0x1d40bb81950376 0x43c6d2813c8037 0x3410a80550066 0x6c005820114fe) (w 0x2e7c001802502b2 0x72c07381a900ea 0x2d4091400d823a 0xfcc60d80b7034a)) (q (w 0xf64021851702a6 0x6e11986ef14fe 0xce2198c070fd5 0x1702021ccd10245) (w 0x10c0868b0d09e2 0x2f541fd803300ca 0x236c67f805100ba 0x6c00589a3043e))) (q (q (w 0x6a403a80251d32 0x624000811d01ce 0x38a006c1cb001a 0xb1c53089e10a76) (w 0xe2438f80150306 0x5b200ac07507e2 0x940718a59019e 0x654219801502ee)) (q (w 0xec41ec81110016 0x8840cb8389075a 0x56006807507e2 0x341f88a99032d) (w 0x5603a8015070a 0x6e15981f106b5 0x19407185d70289 0x94006807518f2)))) (q (q (q (w 0xbc2ec8c7e8067 0x78c05e80070062 0x44463c839b028a 0x1d41038a590392) (w 0x38a017c033001a 0xe0c017c02f18f2 0x940068075130e 0xcc1c389868067)) (q (w 0x88c377403380ea 0x2ecc0188563028e 0x341cd8145000a 0x941c38135070a) (w 0x1d400a80330a2e 0x94017800c8087 0x2c0ed402f8086 0x298432681950466))) (q (q (w 0x274c08881a3042a 0xe0c38f83b1026a 0x145c012800d00ea 0x10c00a803303ea) (w 0x8cc58c400d805e 0x296200ac1e103ba 0xbe5cf818f1442 0x4119801b12d5)) (q (w 0xaa40638a03005e 0x16402781950866 0x6e08880050016 0xce119818903c1) (w 0xe24337890507fd 0x7cc32684f10bb2 0x4440ee816103ea 0x10e00680330006))))) (q (q (q (q (w 0xc54021817f0371 0x10cc06381770636 0x6c01983db032a 0x2fd43d74043801a) (w 0x13e0d281d50162 0x176458683711d31 0xc1c48a7707fe 0x16608d849880a3)) (q (w 0x1762148b69049d 0x48c5b480c90df1 0x2f413480b300b2 0xecc16b809f00ba) (w 0x13c426785e50716 0x1704028838308e2 0x5940fa81f3137e 0x85410d804f03be))) (q (q (w 0x1c0d2801502fe 0xf6c00180330086 0x444297800d0036 0x6e2788642802b) (w 0x155a019c0b70712 0xb5c267837309e2 0x19b41278d730716 0x2c3406c803f01c2)) (q (w 0x2a2c2ec8a768087 0x7ac74c8c37047e 0xc9404c84be809f 0x3ec021868f1252) (w 0x16e2021c4810116 0x252449484bf0412 0x28c11e81bf0caa 0x50c26783b30172)))) (q (q (q (w 0x66400b808f0da2 0x10c00081890306 0x3040278b0d0806 0x2c5fb8169002a) (w 0x24405d867d000e 0x43424084290866 0x7ac2c9852f0006 0x1244019400b801a)) (q (w 0x2fdc017804f1242 0x391400380b70162 0x29640f580bd0552 0x126c086800b018e) (w 0x7cc38f8050805f 0xc84211801518be 0x273a00ace4502de 0xce38f8bf7161a))) (q (q (w 0x2c342ec83731d31 0x1da021c1eb14ee 0x13c477284cf0062 0x5bc0198043186e) (w 0x29640f582a91c8a 0xf5c0bb80150936 0x29640f580bd0552 0x43400580c70936)) (q (w 0x241200ac02f001a 0x31c00a80011902 0x43424d800b017a 0x292c0fb825e8017) (w 0xbe54f8008802b 0x32c04d80cd04a5 0x6040d581b1002e 0x52401780090282)))))))) (q (q (q (q (w 0x41c3ac403183fe 0xd1401880010212 0x52c10e81170682 0x80c411403181de) (w 0xf2c3fa808a8067 0x14bc09c876f0ed2 0x4021c0330f06 0x1461208c44809f)) (q (w 0x10e202cc16b102d 0x17627c800316e6 0xbec1bb82571c39 0x10540f4406587c2) (w 0x281c01d84d517b2 0x10ac1c58393071a 0x23bc22e845f085e 0x12e407b81051226))) (q (q (w 0x2efc046833d015e 0x164c03d8b691492 0xc9400b815d0bc2 0x36423181a3035e) (w 0xddc12b83731d5a 0x417d8d611d4e 0x20a201dc52f00ca 0x1a40eb809d0096)) (q (w 0xc29784df01a6 0x202025c47108c6 0xd6c45080d905ba 0x137c0348af1064a) (w 0xaf43c181610096 0x6b40d581a3044e 0x924237849b035e 0x360a025c02502c6)))) (q (q (w 0x3540d0838b09aa 0x2bc41ad88a101b2 0x1d8426f808300d2 0x118c24d846f0096) (w 0x68c0d58249035e 0x14bc0b08163044e 0x12e15e8783004a 0x2940158061011d)) (q (w 0x287c27e83c10146 0x12840568491161a 0x165a030c003144e 0xdc04780530562) (w 0x137c03480a50142 0x12c030849b08de 0xc74c8017057a 0x378076))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,209),(4,98967590600839),(5,1135034114858786930),(6,15772475506),(7,4665206776114060220146751226658822),(8,11419263973348417458889450578661860031988794277894),(10,4868293348386119001673459907567756),(11,1425454),(12,1499280),(13,75264155639660753255317672),(14,287),(17,126455515504777),(18,253),(23,9187320822455069933703),(24,6899906535768206827634),(25,1053947873639006234),(26,100617462112370),(27,136900875985010),(29,136902151053426),(30,1558295504352829451),(31,432),(32,65286606458680889930637391),(33,128655746293786),(34,104584702257691367991533587),(35,134702456807590),(36,11585118278275161350194),(38,886440030163260501476472733775),(39,128655142314010),(40,6457139642003507781767),(42,99517816004722),(43,1499292),(44,1080964527627829306),(45,71032361832646996959535261),(46,136905372819625),(47,136905640812658),(49,8117522254521131442333),(53,134154512908402),(54,6641602578038041272399),(55,8523287577596651708530),(57,1932160244524965910),(60,10551947481162623344662),(61,1966158),(63,1745010702),(64,35738154893360),(66,127005874454574),(68,1693419988130267224),(69,428),(73,1711436585126035516),(74,56826413126651923451830359),(75,1711436585663037500),(76,1711436585662906428),(83,12886425658),(84,104580938887724695827374139),(85,102816619585650),(86,136905641074802),(95,15436898419),(97,9298240006267967611082),(98,9298280536464919437427),(99,9298276030116244635762),(100,30790016974870),(101,842273746773524594),(103,75264524642104469267742834),(104,1103511113872875695),(106,48384350666807),(108,1490998),(110,1121528812594897041),(114,9003006506854553919602),(120,413),(121,66528238829624),(122,2312459644815663473045342135697422),(123,420),(124,7084094707692833284118),(125,416),(126,9298280512273448853643),(129,9187518980834244288527),(130,424),(133,32438948806682),(137,1121515066753458290),(138,4243215057748501389391),(146,76171514109684623221391475),(148,6863013045421294633075),(150,563012631691485213),(159,134705007009907),(167,842274297670320242),(168,1121523313224900780),(170,623996741834566266351730892914),(171,9298280536463375671411),(173,1098993770350174322),(175,1121511768487010418),(179,127006882013353),(183,12685107373),(185,1693489812219002970),(186,136902151200949),(188,16912449601),(189,53801811172330366824841242),(190,96218610016391),(194,43435675926542),(200,1121520564311597170),(201,522480784801194034),(205,9187537021625127215218),(206,111829881547431942942285874),(207,26391433527334),(211,6936818041062914310258),(218,6936818045460960821362),(222,896306371617738378730550288463),(223,128655746531434),(224,517964540790104090),(225,97863179329587),(226,842273747041992818),(228,98967590600818),(230,8634112159968783761422),(232,1121515067424546930),(233,1139543212648317149),(235,463919145969901590),(236,4612203991214515216463),(237,837765199746654346),(242,1121523863517569138),(243,115461405974642),(244,8486150840636548497424),(246,1121528813869965426),(247,12323479009999991726094),(253,842273745968218226),(254,359),(255,842273745229897842),(260,14020088509751939129436),(261,1612416770911297606),(267,544999332492271641),(268,12618689902352678830102),(276,1058470169796780170),(277,13208332681419567013961),(278,24831221861),(279,1540367420056559704),(280,6863013050369096867955),(281,124257364795506),(283,100954161410884001845600270),(284,58032387354609374378450970),(285,121510330515570),(289,75264155572101810371231910),(290,517963990832963606),(292,136903694622889),(293,115456573587507),(294,3858165047580534045098486754903426179899998214),(295,47834259308566),(296,119302850658359),(298,1121499123834855559),(301,67),(304,1040440377990258854),(306,131953878499355),(315,757657087291571744494617780242),(316,6899906536868456743062),(336,134702725259445),(349,103916131229862),(350,1573008),(351,1558366973212573755),(356,15704342593),(407,103367400792108542871592982),(411,1139543212648317108),(417,579418808948415062281202778248),(422,7505070978808051422927532427984912),(425,8597025012095827361942),(426,16643981377),(427,16644571256),(428,810744151738220686),(435,563013732679901244),(448,1932092624492707862),(455,3506368),(465,8892172917275381571719),(484,129660504260980009196535822),(496,1572954),(503,1121530462130905259),(505,129207784546445),(526,869297544500756653),(529,130304678666394),(551,6936786505969716838540),(595,194620672491619),(596,194621209395299),(599,15705358563),(607,12766281934768450797660),(623,16711885004),(635,11142914389993918423082),(641,9150670557827942711496),(663,86),(674,1288072927291588630),(678,1116994966531817529),(680,104584701487576381735501911),(681,1288125156241391638),(683,136352328237113),(703,138551351017497),(716,108202661326189092844003375),(732,16107700336),(761,106115422871725),(776,12765664863547799822362),(778,16913006716),(780,14351864145614343323654),(783,14942159955973048975366),(784,15089733908562725388294),(796,12618036865563303231567),(799,100617193595030),(801,9187523502581048852648),(808,75264635322574957228515506),(814,3547439),(822,3547447),(828,563016481593065532),(829,12618437700773613142038),(832,8117432186927234318482),(839,3514715),(856,3514711),(873,13423141001),(881,3383659),(882,3416427),(894,824254950418817166),(895,103369872709855966212309014),(898,1121496924341788841),(899,57491139286466450171127546258141691910),(900,824254950418858126),(902,1360184397399375886),(914,101167352135815),(915,8633913992245169733770),(956,563016481593196636),(961,1572942),(997,108207716328554185647472710),(1007,134702725243034),(1008,136351656386614),(1031,131948911910927),(1102,1080969473349263407),(1104,1121499123901980838),(1110,70730536107033769406750889),(1115,3481959),(1121,3547423),(1122,1058448728514674830),(1134,136355885326525),(1137,851278747542053002),(1138,4464621029226292117529),(1144,1035927976699158551),(1145,3514703),(1149,3416379),(1158,3481903),(1161,3449175),(1173,3514655),(1174,1139543212648267957),(1176,14315123807345938333762),(1180,1058448728581857446),(1183,828762948831117480),(1191,936852637952909448),(1193,11142698173774585741350),(1200,103371643597288141908271126),(1202,13208413754460270542886),(1203,12322934004626561294353),(1211,12618608874393092939858),(1212,131951865233435),(1213,3449203),(1217,544997684231733304),(1218,102816753819802),(1219,129758144512204),(1221,8633918497494601515146),(1224,3416435),(1244,3481963),(1256,132506722107501),(1260,8855301948225745174700),(1262,1058470169796780186),(1265,3449191),(1283,2028466290842674116885172300431366),(1295,954875282531164297),(1296,14564253830),(1299,136905573990569),(1301,563016481593032760),(1317,7674746351356946292876),(1329,12483518599),(1332,106115221495953),(1335,1288072925882269703),(1343,129207784259722),(1349,1135043461982617793),(1350,1121523865061089449),(1353,132506721984685),(1357,14564352151),(1359,1121499123834757255),(1365,1558296054712582203),(1368,7627097172625338603273428251639856),(1369,132505111371949),(1371,16617114724944771795730637837180223498),(1374,32040297801453765893636102),(1375,106114483200145),(1377,1558314196654506013),(1378,12765709907790410670109),(1396,16617195862012337906097615151594356742),(1400,8117522258919379148940),(1401,1058442681065791503),(1411,1085495067505336465),(1414,14832697501),(1418,132504104665233),(1434,842273747780214938),(1444,12618090910408166268998),(1460,1490967),(1466,1085463728604979342),(1503,9664061455),(1504,7674638246272043442191),(1505,12322888959833724805134),(1509,1540279456911474743),(1522,1121515066753458342),(1525,846779546095444141),(1527,864790096045736000),(1530,102816283992218),(1533,1035933472713662528),(1540,6862977020473640075402),(1557,2028466291749516073564784185065478),(1560,1058470169796796554),(1583,98967926169768),(1590,12765628834750780792858),(1594,1121523315976298665),(1604,136351924822074),(1624,13208386729564038815782),(1627,13208337187767973437478),(1629,224308023345251),(1633,101167351849095),(1642,1121523862846480534),(1662,842273747646120104),(1678,6899906535768945041562),(1688,824254950485975175),(1699,11437499272096421175318),(1704,98967590600728),(1721,1396163716999208998),(1724,138554573168781),(1729,15435874369),(1733,6899915548466227757198),(1736,6863017558368784269427),(1743,824255500577259655),(1751,1396207697397170198),(1758,1058444880022667402),(1765,1053939631262097546),(1774,138548935098393),(1782,16644276344),(1784,9298212957725321977899),(1785,1058470170803527819),(1801,126451958202457),(1806,1179738),(1826,127005674012840),(1827,128650981490777),(1829,842273747645841542),(1834,14161207430),(1836,1414224295265525786),(1839,58337533795941580073476154),(1844,126450683011095),(1847,126456722677824),(1851,639041),(1852,9150449852305317871766),(1853,39881059090166605439738300584648867976),(1863,1558296054712647739),(1868,1573020),(1872,1179713),(1875,136903694753961),(1879,109412398870107956041179215),(1888,1278030),(1897,9298244509318174711965),(1901,1022419930287661190),(1903,1121523314097250473),(1907,737345),(1908,126453501706305),(1925,105558955261975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2049254 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x734025c1d71b05 0x1b4c038835b1272 0x2da405280a115e2 0x3b7c26f870500d2) (w 0x1e0c123817d1442 0x126c2378471057a 0x118c01280031d32 0xec297816102c6)) (q (w 0x69c4564053806e 0xe7408c819b18ea 0x287c27e83c1014a 0xaf42488b0d02fa) (w 0xc74c84a10492 0x14c51380ad02c6 0x2da201bc03b006e 0x24b201dc0cd05a6))) (q (q (w 0x954017405383a6 0xd041a281c8805f 0x7644434061836a 0x21244338859004a) (w 0x6a4450406590fe 0xcda03ac2f7151a 0x1214498405380a6 0x186400884790876)) (q (w 0xf4127838d0726 0x10b44bb88f1008a 0x24ac358868f10b2 0x219c43987b90116) (w 0x96c05f8053110e 0x1de12d8ab68023 0x121403b8e69049d 0x11443987b90906)))) (q (q (q (w 0x1a3c01e892b0d62 0x1de4442408d8116 0x14646de852300ba 0xf0c4ee8df3166a) (w 0x3a3c23c80ef1026 0x2b0c3c6808d0382 0x2164216808b0d1e 0x2fc029888710ce)) (q (w 0xc9409040118022 0x30c6bc85230126 0x179c05f80110a32 0x128403b82508023) (w 0x14e2408483090a 0x3406a83ab0f95 0x2a42028c2b0952 0x14c747847d18da))) (q (q (w 0x29bc03e86210d9a 0x1f0440b826500fe 0x230c070886b10ee 0x22dc045868f007e) (w 0x1c1a029c25b020a 0x121c347838d0726 0x22543ff808b01aa 0x3a6403d80250002)) (q (w 0x1e4443588770f82 0x96c30f405d92f2 0x1fe12d862080fb 0x322018c0310389) (w 0x18a046c0f30496 0x634094406382ca 0x246122800c811f 0x1852049c1fd1961))))) (q (q (q (q (w 0x15dc1c0409b8002 0x35c10b80c90116 0x2ac440d409f85ca 0x20437a8711065a) (w 0x40411c40a181e2 0x2a640388251056 0x2b6033894f089d 0x298c00180af857a)) (q (w 0x330c16a82a3003e 0x1c01380291d32 0x2846f8401f8002 0xd546c1820f09b6) (w 0xf6428e81cd046a 0x76c22780691af2 0x16e415e817d002e 0x15bc03d8105121a))) (q (q (w 0x6ac0d9803709aa 0x3a6400f81c906b6 0xb5409482d70546 0xa401580271986) (w 0x1c002800100e2 0x7e53180250006 0x11b464480490eed 0xd541f08d831306)) (q (w 0x23ec00085b90a5e 0x2ac43bb402b81f6 0xd546c1813909b6 0x3c438886f50102) (w 0x8d46cf801680d3 0x20c2034c069044e 0x1a4414876111ca 0x14bc16b80010b72)))) (q (q (q (w 0x1da2034c025003e 0x4e4040c7770092 0x23ec015854d0143 0x1c94134802501f6) (w 0x8942a9402b80d2 0x42c16981b7019a 0x20944b2810102d2 0x201c414882d1062)) (q (w 0x1c94134802b17f6 0x41449588b700d2 0x1ec00f80010116 0x23c06680788057) (w 0x2a4045800d1256 0x201c042882500d3 0x1ec29780070002 0x37c400b40b18056))) (q (q (w 0x9a4393810b0092 0x1404782d5001a 0x4040c6801f000e 0x23e01280fb11f6) (w 0x5c1968e590449 0x23c06685450eee 0x3ec49588fb0272 0x63400f80250116)) (q (w 0xac03d80b38202 0x4e43af402b8162 0xf84058802b016b 0x2cc3c1402b8002) (w 0x1a441040b18002 0x14bc0038001010a 0x1a600080a70162 0x1a4058c00107c1)))))) (q (q (q (q (q (w 0x1d0465b8ee880d3 0x2ce2b780a309b2 0x89c10880831ced 0xc0b480230166) (w 0x122059c13b040a 0xb5404d804984d2 0x2cc73b8079019a 0x14bc00f802b0162)) (q (w 0x2434000838f1256 0x3ec47d8105116e 0x1e2034c02500d2 0x24ac03488211e16) (w 0x14bc0588001071e 0x61c5ba82bc80d3 0x7c0008069002e 0xae00080a70056))) (q (q (w 0xaf4041870d0145 0x41448680010f06 0x8c0b4801f0006 0x9a40504069802e) (w 0x23ec05a806905aa 0xd62034c02501f6 0x1c2411882d5006a 0x1e600281871812)) (q (w 0x1a4058808f0169 0x364200fc01f00f2 0xac004803705ee 0x126c153811e8013) (w 0xaec1788be50e4a 0x22015c02b14c6 0xb402b802b015e 0x1c000801f0042)))) (q (q (q (w 0x113a004ca630006 0x2b40338039002a 0xafa00ac165000e 0x11ac34784a11856) (w 0x75c045824f08c6 0x1e940018e6f1052 0x34c4128821104e 0x21400e8544803f)) (q (w 0x1d8408080d3003e 0x244038821104a 0x2600980010a5e 0x76055800d1315) (w 0x2ba403b848508f1 0x10b433d824f08ce 0x151407780ff003a 0x24009800501a6))) (q (q (w 0x11410288270f4a 0x24ac41186b10d1e 0x9441988250116 0x1d840008821010a) (w 0x76455e401d8002 0x11401e85810f92 0x1ac4347897b0b2a 0x22c07b81931256)) (q (w 0x9dc2c0401f885a 0x1b3433084a70af6 0xf43ab807f00fa 0x10b409c81d9008a) (w 0x22c34786b11256 0x4c15b80f712f6 0x5e425e80090606 0x7473b8025003a))))) (q (q (q (q (w 0x4e00e8ee70a5e 0x1ac0728a9b0941 0xc6c582bb008e 0x53c06581ff0156) (w 0xae0098009031a 0x8401583431d41 0x7fc74c800d0062 0x63400e80130196)) (q (w 0x2400180050002 0x1e0c19783e08027 0x22c358801d8a5e 0x4257823300ca) (w 0x746c188288057 0x334000808b0d62 0xe14219806a803b 0x6ac62f8503008e))) (q (q (w 0xe6001800113b2 0xbc01c80a30579 0x3a6401881cf0a2a 0x740a780ab0466) (w 0x8401680270056 0xc0038001019a 0x7600982050012 0x254c109856d101d)) (q (w 0xfc0cf865d044e 0x5a425781b70a2a 0x32c1198e990062 0x4c00480030002) (w 0xa473d4021803a 0x9e00080230302 0x276467e81b10149 0x13dc01382d305aa)))) (q (q (q (w 0x261c1c183f30a06 0x81400480030002 0x6dc01f865d003a 0x4c01080bf14fe) (w 0x35e42274027800a 0xc6c31f856f1d32 0xd4c13d8cfd11c6 0x1c002800105aa)) (q (w 0x8140048003004a 0x89c5e04007803a 0x8c014820d0426 0x6dc013800702d2) (w 0x814001800514fe 0x8401f865d017e 0x49c02140078026 0x2400080070056))) (q (q (w 0x39e4003c0210026 0x2efa013c01d0002 0x89c0fc8211013a 0xae01f865d0006) (w 0x19740018bc10421 0xc051402d807e 0x24c16480328063 0x15bc21184d901de)) (q (w 0xb4018889d0ada 0x5a401180290056 0xc0008065004e 0x4c01082050012) (w 0x140038229000e 0x4c01080bf0012 0x8c0148342800f 0x5474c4023800a))))))) (q (q (q (q (q (q (w 0x13dc01182d50636 0x6dc6e581f50ada 0x7410280030002 0x8a454f803f0cba) (w 0x8405f8007005e 0x5600280090026 0x3a6468e80ef009d 0xbc1148a9f0002)) (q (w 0x4c01080bf000e 0x1e00a80050012 0x9a420a834d0a5d 0x1c416a823703de) (w 0x1641128d3100a2 0xc0c1d181c700f6 0x23cc0038017030e 0x8cc07b897b0116))) (q (q (w 0x560098009095e 0xb54134819d037d 0x61c000832f019a 0x218c0de885a803b) (w 0x21c37e82788043 0x84197801d019a 0xc0c03d8059009a 0x1940038017030e)) (q (w 0x26e445b808b0d62 0x8cc07b897b020a 0xbc0128013095e 0x2dd200ac009002a) (w 0x540c38019010e 0x7fa00ac007002e 0x5461888c5017e 0x4c0038017030e)))) (q (q (q (w 0x612002c0050012 0x3bc5fa40078722 0x209408088068013 0x15402f806a8027) (w 0xabc151806a802b 0xbac04285568033 0xbc415085e2803b 0x8e07e8e4a8043)) (q (w 0x178a013c41d0391 0x82014c9850fbe 0xe4c126402188c6 0x86421680450057) (w 0x3ac43788510f92 0x3222016c46d08ce 0x3a3c2ca8325012a 0x1da43bb8679085a))) (q (q (w 0x1204012802d0eea 0x24ac23180030942 0x8b4045868f0d62 0xb629780fb1322) (w 0x4c017c1c11049 0x1e0472f873a8063 0xbe475380d91a8e 0x12040188001024a)) (q (w 0xc6297803f0cda 0x2fbc01180090c21 0x1403a8021104a 0x128424080250002) (w 0x22c34784630006 0xba004c02d0a5e 0x86014817501de 0xc8c18f813f07dd))))) (q (q (q (q (w 0x3a9c20e806c8047 0x3bc0e083e1108a 0x32413480210046 0x4dc018800901b2) (w 0x14bc01281390262 0x118c00184a10902 0x2607680eb005a 0xcbc58680c50021)) (q (w 0x49c3aa876f0786 0x2b0c0ec847901de 0x1ddc3b2842d0c22 0x1c6c01680090ed2) (w 0x22c07886b10d1e 0x1284240852f004a 0x2052004c4630006 0x9440e88170082))) (q (q (w 0x72476d8bf48023 0x44c05582331d32 0x8601b8001000a 0xb14011c2690385) (w 0x93a014c1710b32 0x1ac02284290056 0x9a449586b10d1e 0x1234064808b1516)) (q (w 0x4c400087950fc2 0x21ec42887c906ae 0x1204004802510de 0x3ac23180030942) (w 0x14bc233846d01da 0x4bc02d8af28057 0x22c020892b1056 0x20cc24680dd105a)))) (q (q (q (w 0xf8415e801317de 0x40898e990f06 0x118c00184a1004a 0xac004803701d6) (w 0x29bc61540138272 0x4045558e8f10ea 0x128c00880531d5e 0x3400580cf097e)) (q (w 0xc2508481004a 0x11407d86e5006e 0x22c347892b0d62 0x74455f81c88023) (w 0x201c3c0873b005b 0x3c25b84c0805f 0x29bc22a8023140e 0x440808aab1d1e))) (q (q (w 0x118c00184a10902 0x22c347892b029a 0x3e13780f713c6 0xf8470e802d0f11) (w 0x46004803708c6 0x1ac58a85d9160d 0x10a403d87830e82 0xbc0088e8f001e)) (q (w 0x32404582690d1e 0x4c409b801301b2 0xc25084810272 0x11ac07680eb08c6) (w 0x2401b852f08ce 0x90c586400f8056 0xdc00184a11d32 0x24015800f0042)))))) (q (q (q (q (q (w 0x744013401188c6 0x1304011824e8027 0x4426c88291cde 0xb0c0b480130c86) (w 0x3dc134866d13c6 0x3ac09c80c9007e 0x8406c803701da 0x118c004802b001e)) (q (w 0x115c537400f8a5e 0x4045558e8f1856 0x7ec72a815a8023 0x3a640da8edb11ba) (w 0x2400080050466 0x24ac34780111912 0x1d943ba84690116 0x3c3b587570ed2))) (q (q (w 0x118c00184a10902 0x3b4c3aa40138a5e 0x128c7578ac50ee2 0x24006800b1c8e) (w 0x1da423180030942 0x22c34787650eee 0x9400780fb0dca 0x5c06885c0804f)) (q (w 0x9a40b884af00d6 0x123406482c3018e 0x19b40048e990aae 0x1a3c0088c89007e) (w 0x1da4234808b1256 0x1284240876b0eae 0x10a43f084630006 0x9c7098391049e)))) (q (q (q (w 0x2da429787750eca 0xae012800f0026 0x17241b983250131 0x2a2c035402d85ae) (w 0xb406482690476 0xe4412784290056 0x1f845b480271c26 0x1dd4078871b0026)) (q (w 0x1284240852f0012 0x943bb84630006 0x2c32009c00f0eca 0x4b40088755073e) (w 0x1284240852f0012 0x1d5c3b584630006 0x24ac3b287770ed2 0x94007808b0d1e))) (q (q (w 0x128c75787708023 0x3400580cf0ede 0x1da423180030942 0x4c01b87650eee) (w 0x3c07d86e50012 0x90415e4027804a 0x7240b785f317d6 0x10a4014815f002e)) (q (w 0x9c3b68391049e 0x1d7c0108b6901b2 0x3dc33689e30022 0x1d940098037007e) (w 0x118c004852f001e 0x2da404f86fe8013 0x3e04586b1045e 0x1fcc3fb81150ff5))))) (q (q (q (q (w 0x4e06981d68023 0x5e04580730119 0x16540b9402185ca 0x3c400088710e22) (w 0x2212013c00f048a 0x20a2009c8510026 0x3a014c82103ae 0x14bc00483570002)) (q (w 0x9c0748a2a8057 0x9400480010afe 0x24007802b0a5e 0x12c014400f8a5e) (w 0xa606980278f06 0x14bc007800d0002 0x8406c402b8012 0x4c015802196d2))) (q (q (w 0x24297800f001a 0xb60aa80608057 0xdcc534834b1c89 0x5a4130402f957e) (w 0xb5c00c8d731c8a 0x1d442148abf005e 0xe2c6f6813708ba 0xfc06a86b10cda)) (q (w 0xd5c00088030116 0x24297801301a6 0xb40544013801e 0xbac2ab801d000a) (w 0x3c74c801305ae 0xac29780270f06 0x18200ec009004a 0x3e4054838b00de)))) (q (q (q (w 0x14bc0028139010a 0x5c06c402d9d32 0x1e0c013801d005a 0xac2978013001e) (w 0x7629780d30012 0x4c00e80010041 0x3e004852f001e 0x1da40eb80910ed9)) (q (w 0xb3c134801e8027 0x7416b8a2a803b 0x1d9c3ba8009022a 0x8aa00ec00f0eee) (w 0xf34615807f1976 0x18e409580071786 0x3dc47986b113c6 0x74006876d0116))) (q (q (w 0x3345b480db01be 0x1da401287650026 0x1d9c3ab876b0012 0x1d92003c00f0a0e) (w 0x1dbc3b3876903b2 0x943bb800f000e 0x1243af4013801e 0x1dc200ec15b00d6)) (q (w 0x13641b3809713a2 0x24079808906ca 0x1c4400187770ec2 0x1dd43b780f10e36) (w 0x7e003800f004a 0x9a43ae85570191 0x1174214806b003a 0x1ddc00987610012)))))))) (q (q (q (q (q (w 0x23ec04586b10ed2 0x3c012876701f6 0x11fa00ec01f0b26 0x74093812b0792) (w 0x1e0c1e5808b0d1e 0x1c3b787670ed2 0x259c3b64007801e 0x59c397807b0ee2)) (q (w 0x79c6a8825704b2 0xddc1b9842903ee 0x1ac41c582d71796 0x22c06a801711e6) (w 0x1d743b387750012 0x45b4800f0026 0xd43284007800e 0x54449f805f0322))) (q (q (w 0xec1058cd4801f 0x3dc0eb89e3019a 0x4e00382f10012 0x14bc00480d30489) (w 0x126c340401787c2 0x5403585e3054e 0x10a40af801903ce 0x2da407b891308ba)) (q (w 0x24722800f00be 0x3e00380370a5e 0x21441580f5100d 0x14bc09c80d30206) (w 0x292a00ac2b7097a 0x1284238846f00c6 0x18400a401980ce 0x6c0068037000a)))) (q (q (q (w 0x3c00c849b161a 0x3a6415e80030f06 0x1c00b803707c2 0x14bc0048028802b) (w 0x9144b04015802a 0x4407b80d71226 0xbe40f383728023 0x8c6d784d6802f)) (q (w 0xbe4722401b8946 0x4c43c48abf005e 0x7600a80071c3a 0x1c0048157048a) (w 0x429780d901ae 0x240088025002a 0x4600a80010a5e 0x13ac0f28a930391))) (q (q (w 0x3abc3c7401f806e 0x1ec0988ddd00ba 0x3abc3a64021804a 0x8455f874b0ea6) (w 0x6c00b8e45026e 0x117c22e838b0852 0x3dc372866d1226 0x7c03d80fb007e)) (q (w 0x35c004800d003a 0x54000852f01b2 0x1c0088037004a 0x3b0458a81e8802f) (w 0x11c41b985010696 0x240e881e505f2 0xdc29780d901ae 0x5c09b80070022))))) (q (q (q (q (w 0x1e3200ec0150002 0x1ec0f48abf03ae 0x4dc00e81c91566 0xc01b80170262) (w 0x14bc06c80d70022 0x1c00480150002 0x2d242418ae88023 0x1ac4347855108fe)) (q (w 0x22c06d80df024e 0x1dac004842d048a 0x1ddc3b487670eae 0x560088765004a) (w 0x1b8c2c9871b0411 0x128c2788eaf0bbe 0x126c0058b0d0ee2 0x3c00c81ed0902))) (q (q (w 0xc006876f057a 0x1d9401287770ed2 0x4400a80371d32 0x12040bd400b800e) (w 0x20415e82690032 0x35443af8101065a 0x23ec002801300c2 0xe440eb80fb16d2)) (q (w 0x3a6401b800b0eda 0x1c0048761002a 0x1ddc3b480030ece 0xe0088765004a) (w 0x6c757801f0ee1 0x1ac4372866d1796 0x3ec01f876f0716 0x5400680d50116)))) (q (w 0x1d745b481d70eda 0x1ddc3b280030002 0x443b380250ed2 0x9000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h55 h59 h61 h76 h79 h95 h97 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have good : Claims4 f s2049254 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4047,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),Z1959,Z3223⟩,⟨⟨(R u15 Z318 15),Z4154,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1267,Z2329,Z3616⟩,⟨(R u15 Z634 15),(R Z1446 u76 76),(R Z2696 u114 114),Z3837⟩,⟨Z951,(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4067 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1179 u95 95) u119 119),(R u112 Z2055 112),Z3327⟩,⟨(R Z403 u80 80),(R u18 Z1303 18),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3684⟩,⟨(R Z721 u80 80),(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3880⟩,⟨(R u18 Z983 18),(R u34 Z1800 34),Z2978,Z3985⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,Z1211,(R u98 Z2145 98),Z3489⟩,⟨(R u65 Z452 65),(R (R Z1364 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3742⟩,⟨(R u16 Z791 16),Z1532,Z2794,(R Z3906 u103 103)⟩,⟨Z1039,Z1850,(R Z3017 u114 114),Z4009⟩⟩,⟨⟨⟨Z275,(R Z4122 u107 107),Z275,Z275⟩,Z1231,(R (R Z2196 u47 47) u59 59),Z3560⟩,⟨(R u15 Z531 15),Z1402,Z2655,Z3800⟩,⟨(R u82 Z906 82),Z1606,Z2897,(R Z3925 u76 76)⟩,⟨Z1075,(R u34 Z1910 34),(R (R Z3119 u123 123) u128 128),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1135,(R (R Z1982 u47 47) u55 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4158,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1274,(R Z2355 u48 48),Z3632⟩,⟨Z652,Z1455,Z2707,Z3842⟩,⟨Z961,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2958,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1184,Z2064,Z3337⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),Z2512,Z3716⟩,⟨(R u16 (R u15 Z726 15) 16),Z1502,Z2757,Z3884⟩,⟨(R u82 Z1000 82),(R u34 Z1811 34),Z2994,Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4108 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,(R u98 Z2154 98),Z3500⟩,⟨(R (R Z506 u66 66) u76 76),Z1370,Z2623,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),Z1536,(R Z2802 u114 114),Z3912⟩,⟨Z1052,Z1860,Z3087,Z4013⟩⟩,⟨⟨⟨Z288,(R Z4128 u109 109),Z288,Z288⟩,Z1235,Z2231,Z3577⟩,⟨(R u16 Z571 16),Z1412,Z2673,Z3806⟩,⟨Z917,(R u16 Z1623 16),(R (R Z2906 u119 119) u128 128),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z1087 18),(R u34 Z1922 34),Z3188,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4057,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1154 u31 31) u55 55),Z2014,(R u63 Z3268 63)⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,Z1283,(R u112 Z2370 112),Z3641⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1471 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z965,Z1763,(R (R Z2964 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2080,Z3375⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),(R (R Z2538 u97 97) u114 114),Z3722⟩,⟨(R u16 (R u15 Z778 15) 16),Z1509,Z2779,Z3896⟩,⟨(R u82 Z1010 82),(R u98 Z1828 98),Z3001,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4112 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1222,(R u98 Z2163 98),Z3524⟩,⟨(R u15 Z518 15),(R Z1391 u123 123),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R u82 (R u65 Z859 65) 82),Z1541,Z2871,Z3916⟩,⟨Z1059,Z1875,(R Z3093 u59 59),Z4017⟩⟩,⟨⟨⟨Z300,(R Z4132 u109 109),Z300,Z300⟩,Z1248,(R u112 Z2266 112),Z3591⟩,⟨(R u15 Z621 15),Z1424,Z2681,Z3817⟩,⟨Z935,(R (R Z1654 u95 95) u128 128),(R Z2911 u128 128),(R Z3936 u76 76)⟩,⟨(R u82 Z1107 82),(R u98 Z1937 98),Z3197,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4062,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u112 Z2051 112),Z3317⟩,⟨⟨Z395,Z4166,Z395,Z395⟩,(R u18 Z1290 18),(R Z2380 u109 109),Z3677⟩,⟨Z717,Z1481,(R (R Z2747 u119 119) u125 125),Z3868⟩,⟨(R u18 Z971 18),(R (R (R Z1793 u97 97) u103 103) u107 107),Z2969,Z3981⟩⟩,⟨⟨⟨Z174,(R Z4083 u109 109),Z174,Z174⟩,Z1197,(R u34 Z2125 34),Z3465⟩,⟨(R u65 Z446 65),Z1343,(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨(R u16 (R u15 Z783 15) 16),Z1527,Z2787,Z3901⟩,⟨Z1025,(R u98 Z1838 98),Z3010,Z4005⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4118 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1226,Z2185,Z3540⟩,⟨(R u15 Z524 15),Z1397,Z2647,Z3792⟩,⟨(R u18 (R Z900 u2 2) 18),Z1547,(R Z2880 u55 55),(R Z3921 u76 76)⟩,⟨Z1069,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3112,(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z310,Z4147,Z310,Z310⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3596⟩,⟨(R u15 Z630 15),Z1433,Z2691,Z3830⟩,⟨Z941,(R u34 (R u1 Z1663 1) 34),Z2932,Z3941⟩,⟨(R u82 Z1114 82),(R u98 Z1944 98),(R Z3201 u61 61),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4048,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,Z1965,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4155,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1268,Z2335,Z3617⟩,⟨Z637,Z1447,(R Z2697 u114 114),Z3839⟩,⟨Z952,(R u98 Z1735 98),Z2946,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4068 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1180 u95 95) u119 119),Z2056,Z3328⟩,⟨(R Z404 u80 80),(R u82 Z1316 82),Z2488,Z3686⟩,⟨Z722,(R (R Z1499 u95 95) u125 125),Z2753,Z3881⟩,⟨(R u82 Z997 82),(R u34 Z1801 34),Z2990,Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4103 u103 103) u107 107),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R u98 Z2148 98),Z3491⟩,⟨Z455,(R (R Z1366 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨(R u16 Z794 16),Z1533,Z2795,(R Z3907 u107 107)⟩,⟨Z1044,Z1852,Z3071,Z4010⟩⟩,⟨⟨⟨Z276,(R Z4123 u107 107),Z276,Z276⟩,Z1232,Z2223,Z3572⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1403,Z2656,Z3801⟩,⟨(R u82 Z907 82),Z1617,Z2898,(R Z3926 u76 76)⟩,⟨Z1076,(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4053 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1141,(R (R Z1983 u47 47) u55 55),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4159,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1277,(R u112 Z2367 112),Z3635⟩,⟨(R (R Z666 u79 79) u109 109),Z1464,(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨Z962,Z1746,(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1186,Z2065,Z3339⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),Z2513,Z3718⟩,⟨(R u16 (R u15 Z729 15) 16),Z1503,Z2761,Z3885⟩,⟨(R u82 Z1007 82),(R u34 Z1813 34),Z2995,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4109 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1216,(R u98 Z2157 98),Z3505⟩,⟨(R (R Z509 u66 66) u76 76),Z1381,Z2624,Z3773⟩,⟨(R u18 (R u1 Z836 1) 18),Z1538,(R Z2804 u114 114),Z3913⟩,⟨Z1053,Z1866,Z3088,Z4014⟩⟩,⟨⟨⟨Z293,(R Z4129 u109 109),Z293,Z293⟩,Z1236,Z2232,Z3578⟩,⟨(R u16 Z572 16),Z1413,Z2678,Z3808⟩,⟨Z922,(R Z1628 u31 31),(R (R Z2907 u119 119) u128 128),(R Z3932 u76 76)⟩,⟨(R u18 Z1089 18),Z1929,Z3191,Z4033⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),Z2017,(R u63 Z3269 63)⟩,⟨⟨Z383,Z4163,Z383,Z383⟩,Z1285,(R u112 Z2371 112),Z3642⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),Z2732,Z3860⟩,⟨Z966,Z1764,Z2965,Z3958⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,Z1190,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3462⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),(R (R Z2539 u97 97) u114 114),Z3724⟩,⟨(R u16 (R u15 Z779 15) 16),Z1510,Z2781,Z3898⟩,⟨(R u82 Z1011 82),(R u98 Z1829 98),Z3003,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4113 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1223,Z2166,Z3536⟩,⟨(R u15 Z519 15),(R (R Z1392 u95 95) u123 123),(R Z2643 u119 119),Z3787⟩,⟨(R u82 (R u65 Z862 65) 82),Z1542,Z2872,Z3917⟩,⟨Z1063,Z1877,(R Z3094 u59 59),Z4018⟩⟩,⟨⟨⟨Z306,Z4141,Z306,Z306⟩,Z1251,(R (R Z2273 u76 76) u107 107),Z3593⟩,⟨(R u15 Z622 15),Z1425,Z2682,Z3823⟩,⟨Z936,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2912,(R Z3937 u76 76)⟩,⟨(R u82 Z1108 82),(R u98 Z1938 98),(R Z3198 u61 61),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1167,(R u112 Z2052 112),Z3318⟩,⟨⟨(R Z400 u80 80),Z4167,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1293 18),(R u112 (R u111 Z2462 111) 112),Z3680⟩,⟨(R Z718 u80 80),Z1490,(R (R Z2748 u119 119) u125 125),Z3873⟩,⟨(R u18 Z972 18),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2971,Z3982⟩⟩,⟨⟨⟨Z186,Z4093,Z186,Z186⟩,Z1200,(R u34 Z2128 34),Z3467⟩,⟨(R u65 Z447 65),Z1344,(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨(R u16 (R u15 Z785 15) 16),Z1528,Z2788,Z3902⟩,⟨Z1027,(R u98 Z1839 98),(R Z3013 u114 114),Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4119 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,(R (R Z2191 u47 47) u59 59),Z3542⟩,⟨(R u15 Z525 15),Z1398,Z2652,Z3793⟩,⟨(R u82 Z901 82),Z1548,(R Z2881 u55 55),(R Z3922 u76 76)⟩,⟨Z1070,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3113,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4149,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1262,(R (R Z2299 u47 47) u61 61),Z3603⟩,⟨(R u15 Z631 15),Z1438,Z2692,Z3832⟩,⟨Z948,(R u34 (R u1 Z1666 1) 34),(R (R Z2933 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1115 82),(R u98 Z1948 98),Z3220,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4049,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,Z1971,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,Z1271,Z2337,Z3619⟩,⟨Z638,Z1452,(R Z2699 u114 114),Z3840⟩,⟨Z953,(R u98 Z1736 98),Z2947,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4069 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2057 112),Z3333⟩,⟨(R Z405 u80 80),(R u82 Z1319 82),Z2499,Z3688⟩,⟨(R Z723 u80 80),Z1500,Z2755,Z3882⟩,⟨(R u82 Z998 82),(R u34 Z1802 34),Z2991,Z3987⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4104 u103 103) u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1213,(R u98 Z2151 98),Z3495⟩,⟨Z492,(R (R Z1367 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R (R u16 Z803 16) u48 48),Z1534,Z2799,(R Z3908 u109 109)⟩,⟨Z1046,Z1854,Z3085,Z4011⟩⟩,⟨⟨⟨Z281,(R Z4125 u109 109),Z281,Z281⟩,Z1233,Z2226,Z3574⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1404,Z2664,Z3803⟩,⟨(R u82 Z910 82),(R u16 Z1618 16),Z2901,(R (R Z3928 u76 76) u103 103)⟩,⟨(R u18 Z1077 18),(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4054 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z1984 u47 47) u55 55),(R u63 Z3265 63)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4160,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1280,(R u112 Z2368 112),Z3637⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z963,Z1751,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2076,Z3341⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2525,Z3719⟩,⟨(R u15 Z735 15),Z1504,Z2767,Z3886⟩,⟨(R u82 Z1008 82),(R u98 Z1826 98),Z2997,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4110 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1217,(R u98 Z2160 98),Z3506⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),Z2630,Z3774⟩,⟨(R u18 (R u1 Z838 1) 18),Z1539,(R Z2805 u114 114),Z3914⟩,⟨Z1057,Z1867,Z3091,Z4015⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4130 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,Z2233,Z3579⟩,⟨(R u16 Z584 16),Z1414,Z2679,Z3809⟩,⟨Z926,Z1643,(R (R Z2909 u119 119) u128 128),(R Z3934 u76 76)⟩,⟨(R u18 Z1094 18),(R u98 Z1932 98),Z3194,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,Z2021,(R u63 Z3271 63)⟩,⟨⟨Z389,Z4164,Z389,Z389⟩,Z1286,Z2374,Z3661⟩,⟨(R u16 Z687 16),Z1478,Z2733,Z3861⟩,⟨Z967,Z1766,Z2966,Z3959⟩⟩,⟨⟨⟨Z146,(R Z4079 u103 103),Z146,Z146⟩,Z1191,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3463⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R u16 (R u15 Z780 15) 16),Z1513,Z2782,Z3899⟩,⟨(R u82 Z1012 82),(R u98 Z1836 98),Z3004,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4114 u107 107) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,Z2172,Z3538⟩,⟨Z521,(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u82 (R u65 Z864 65) 82),Z1545,Z2875,(R Z3918 u76 76)⟩,⟨Z1064,Z1888,(R Z3096 u59 59),Z4019⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4143,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1254,Z2285,Z3594⟩,⟨Z626,Z1427,Z2683,Z3826⟩,⟨Z937,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2920,(R Z3938 u76 76)⟩,⟨(R u82 Z1109 82),(R u98 Z1942 98),(R Z3199 u61 61),(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4064,Z113,Z113⟩,(R Z1176 u95 95),Z2053,Z3321⟩,⟨(R Z401 u80 80),(R u18 Z1297 18),(R u112 (R u111 Z2463 111) 112),Z3682⟩,⟨(R Z719 u80 80),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3874⟩,⟨(R u18 Z974 18),(R (R (R Z1798 u97 97) u103 103) u107 107),Z2972,Z3983⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4095,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1202,(R u34 Z2131 34),Z3475⟩,⟨(R u65 Z449 65),Z1355,Z2594,Z3739⟩,⟨(R u16 Z788 16),Z1529,Z2789,Z3903⟩,⟨Z1037,(R u98 Z1840 98),(R Z3015 u114 114),Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4120 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1228,(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨(R u15 Z529 15),Z1400,Z2653,Z3795⟩,⟨(R u82 Z902 82),Z1551,(R Z2883 u55 55),(R Z3923 u76 76)⟩,⟨Z1072,Z1905,Z3117,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4151,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1264,(R (R Z2300 u47 47) u61 61),Z3613⟩,⟨(R u15 Z632 15),(R Z1441 u76 76),Z2693,Z3833⟩,⟨Z949,(R u34 (R u1 Z1668 1) 34),(R (R Z2934 u59 59) u61 61),Z3943⟩,⟨(R u82 Z1119 82),(R u98 Z1950 98),Z3221,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R (R Z1979 u47 47) u55 55),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z332,Z4157,Z332,Z332⟩,Z1273,Z2339,Z3620⟩,⟨Z650,Z1453,Z2700,Z3841⟩,⟨Z960,(R u98 Z1739 98),Z2948,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R Z2060 u103 103),Z3335⟩,⟨Z406,(R u82 Z1322 82),Z2511,Z3691⟩,⟨(R u16 (R u15 Z725 15) 16),Z1501,Z2756,Z3883⟩,⟨(R u82 Z999 82),(R u34 Z1810 34),Z2992,Z3988⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4106 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,(R u98 Z2152 98),Z3496⟩,⟨Z495,Z1369,(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨Z830,Z1535,(R Z2800 u114 114),Z3910⟩,⟨Z1051,Z1855,Z3086,Z4012⟩⟩,⟨⟨⟨Z287,(R Z4127 u109 109),Z287,Z287⟩,Z1234,Z2227,Z3575⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1407,Z2665,Z3805⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u16 Z1620 16),Z2904,(R (R Z3929 u76 76) u107 107)⟩,⟨(R u18 Z1083 18),(R u34 Z1917 34),Z3177,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4055 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1153 u31 31) u55 55),Z2011,(R u63 Z3266 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4161,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1282,(R u112 Z2369 112),Z3639⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z964,Z1754,(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2077,Z3349⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),(R (R Z2537 u97 97) u114 114),Z3721⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1507,Z2768,(R Z3895 u76 76)⟩,⟨(R u82 Z1009 82),(R u98 Z1827 98),Z2998,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4111 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,(R u98 Z2161 98),Z3521⟩,⟨Z515,(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u18 (R u1 Z840 1) 18),Z1540,Z2859,Z3915⟩,⟨Z1058,Z1872,(R Z3092 u59 59),Z4016⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4131 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1247,(R u112 Z2261 112),Z3589⟩,⟨Z618,Z1421,Z2680,Z3813⟩,⟨Z934,(R (R Z1653 u80 80) u95 95),(R (R Z2910 u119 119) u128 128),(R Z3935 u76 76)⟩,⟨(R u82 Z1103 82),(R u98 Z1936 98),Z3195,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,(R Z2033 u48 48),(R u63 Z3273 63)⟩,⟨⟨Z392,Z4165,Z392,Z392⟩,Z1288,Z2375,Z3670⟩,⟨Z705,Z1479,Z2736,Z3866⟩,⟨Z970,Z1769,Z2968,Z3960⟩⟩,⟨⟨⟨Z173,(R Z4081 u107 107),Z173,Z173⟩,Z1192,Z2117,Z3464⟩,⟨(R u65 Z443 65),Z1341,(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨(R u16 (R u15 Z782 15) 16),Z1526,Z2783,Z3900⟩,⟨Z1023,(R u98 Z1837 98),Z3007,Z4003⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4116 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1225,Z2174,Z3539⟩,⟨Z522,Z1394,(R (R Z2646 u119 119) u123 123),Z3791⟩,⟨(R u82 (R u65 Z866 65) 82),Z1546,Z2879,(R Z3920 u76 76)⟩,⟨Z1065,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3111,Z4020⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4145,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1256,Z2294,Z3595⟩,⟨Z628,Z1429,Z2690,Z3829⟩,⟨Z938,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2922,(R Z3939 u76 76)⟩,⟨(R u82 Z1113 82),(R u98 Z1943 98),(R Z3200 u61 61),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2054 112),Z3325⟩,⟨Z402,(R u18 Z1299 18),(R u112 (R u111 Z2466 111) 112),Z3683⟩,⟨(R Z720 u80 80),(R (R Z1496 u95 95) u125 125),(R Z2751 u125 125),Z3875⟩,⟨(R u18 Z981 18),Z1799,Z2977,Z3984⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4097,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1210,(R u34 Z2134 34),Z3488⟩,⟨(R u65 Z450 65),(R (R Z1363 u31 31) u59 59),Z2610,Z3741⟩,⟨(R u16 Z789 16),Z1530,Z2793,Z3904⟩,⟨Z1038,(R u98 Z1841 98),(R Z3016 u114 114),Z4008⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z4121 u107 107),(R Z268 u2 2),(R Z268 u2 2)⟩,Z1230,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨(R u15 Z530 15),Z1401,Z2654,Z3799⟩,⟨(R u82 Z903 82),Z1552,(R Z2884 u55 55),(R Z3924 u76 76)⟩,⟨Z1074,(R u34 Z1906 34),(R (R Z3118 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4153,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1265,(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨(R u15 Z633 15),(R Z1444 u76 76),(R Z2694 u114 114),Z3835⟩,⟨Z950,(R u34 (R u1 Z1669 1) 34),(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨(R u82 Z1120 82),Z1955,Z3222,Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
