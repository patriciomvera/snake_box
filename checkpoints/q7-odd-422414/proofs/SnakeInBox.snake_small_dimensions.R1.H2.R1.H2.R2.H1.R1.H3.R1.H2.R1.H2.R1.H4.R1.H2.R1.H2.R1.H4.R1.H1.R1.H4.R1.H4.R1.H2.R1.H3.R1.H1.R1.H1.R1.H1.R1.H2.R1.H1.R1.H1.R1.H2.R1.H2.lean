import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1966182 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885729344) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 614411) (lf 68727597867061)) (node (lf 112710479126669) (lf 96218677297294) (lf 16443449557) (lf 3195173)) (node (lf 30238650327059) (lf 101167352037526) (lf 106994141352965631956762658) (lf 15369109520)) (node (lf 990879889489035404) (lf 68723570745373) (lf 129758144512202) (lf 12483584058))) (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 15906513101) (lf 9298262528114529304756)) (node (lf 3154370575) (lf 63225878454323) (lf 66526963769429) (lf 3277107)) (node (lf 396347555212083208) (lf 101717107974297) (lf 57731273482279) (lf 13087473688)) (node (lf 319523) (lf 811075) (lf 132507057873069) (lf 16241279011))) (node (node (node (lf 110510650499207) (lf 15435874405) (lf 110510650499207) (lf 110510650499207)) (lf 129205167055019) (lf 7584096337) (lf 136905573990584)) (node (lf 936828446616682632) (lf 133603213598867) (lf 6241804363) (lf 3211609)) (node (lf 7969822186296669536392) (lf 9150449853405433594024) (lf 62129454243913) (lf 105563585773596)) (node (lf 1384611) (lf 1876181) (lf 62129386946608) (lf 131953073193006))) (node (node (node (lf 5033385995) (lf 138553901154406) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 16309199059) (lf 3162371)) (node (lf 10403111059) (lf 12416622741) (lf 68725987057741) (lf 3252619)) (node (lf 102814874558603) (lf 12550815898) (lf 136904835670185) (lf 548894)) (node (lf 56628003266567) (lf 7047159881) (lf 134706483716275) (lf 138550679928886)))) (node (node (node (node (lf 1597575) (lf 131954281152576) (lf 1597575) (lf 1597575)) (lf 3825541159) (lf 1053954476615417994) (lf 139104933028083)) (node (lf 918828892453707914) (lf 35737416622097) (lf 16443416725) (lf 3326245)) (node (lf 100615582834835) (lf 66524279136309) (lf 8929260084949279064226) (lf 133050571571216)) (node (lf 2080587790) (lf 35738154893360) (lf 1941613) (lf 1597603))) (node (node (node (lf 11208302727) (lf 16643981379) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 15906480269) (lf 66528306077753)) (node (lf 95667176464522) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3178821)) (node (lf 101715631349911) (lf 136902151184567) (lf 56631426072614) (lf 126454038577176)) (node (lf 1368227) (lf 1859779) (lf 139104396091597) (lf 16912449571))) (node (node (node (lf 92919001391241) (lf 16107044965) (lf 92919001391241) (lf 92919001391241)) (lf 8633859947400709554314) (lf 62128917192777) (lf 68727329366077)) (node (lf 1204243) (lf 1482805) (lf 6174687306) (lf 3342691)) (node (lf 32437673631771) (lf 9150449853405299277976) (lf 66528037642281) (lf 10469810204)) (node (lf 1482921) (lf 6912794631) (lf 16175169744) (lf 102266795671606))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 1744981) (lf 3227907)) (node (lf 14161240211) (lf 31339772698647) (lf 138553297895628) (lf 85771570872336)) (node (lf 102264984453258) (lf 35738222026805) (lf 9150634525732254580904) (lf 1875998)) (node (lf 100617059377319) (lf 15638012103) (lf 134156727894194) (lf 12483035194)))) (node (node (node (node (lf 1335443) (lf 786499) (lf 1335443) (lf 1335443)) (lf 7046897705) (lf 6241755211) (lf 139104664576181)) (node (lf 2080514063) (lf 62126769446957) (lf 1777863) (lf 3244331)) (node (lf 12282175639) (lf 66524279136297) (lf 893029) (lf 10200793112)) (node (lf 106113677893785) (lf 1581240) (lf 68726792478765) (lf 1876003))) (node (node (node (lf 13355835527) (lf 827488) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 5436399631) (lf 66528238960696)) (node (lf 360314359609671688) (lf 100617462112403) (lf 16711885013) (lf 3293509)) (node (lf 119307280490633) (lf 106115288703129) (lf 127008828350631) (lf 136349643374616)) (node (lf 335907) (lf 1646787) (lf 8855504637150434525356) (lf 105564793733166))) (node (node (node (lf 900812294115631238) (lf 16643981413) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 131955422757064) (lf 68727262117948)) (node (lf 5570224147) (lf 4094107701) (lf 1810525) (lf 3178861)) (node (lf 2080595987) (lf 33539064422427) (lf 132506789404873) (lf 136349911810076)) (node (lf 1876149) (lf 15503777927) (lf 64329148555347) (lf 12214599734))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 26391433527334) (lf 6241853525) (lf 3326211)) (node (lf 117108525703317) (lf 30790016876566) (lf 53332555800657) (lf 95667175669776)) (node (lf 88521223397525) (lf 68723570860085) (lf 59380809351242) (lf 16241279006)) (node (lf 127005875314855) (lf 14027399305) (lf 133605831098546) (lf 128655343566906)))) (node (node (node (node (lf 1006706695) (lf 15435874371) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 14832738507) (lf 136905641074869)) (node (lf 3154239499) (lf 91882494582086001678942224) (lf 14161600663) (lf 3211569)) (node (lf 1253401) (lf 35737953443865) (lf 1941733) (lf 100065759117336)) (node (lf 105563922071704) (lf 12953518240) (lf 110016824868412175078228012) (lf 15704342563))) (node (node (node (lf 7305658333200028598407) (lf 16107044960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 4966629390) (lf 136905641238713)) (node (lf 114909770817679) (lf 133602810945683) (lf 16711884953) (lf 3342663)) (node (lf 119309428007049) (lf 136902151184553) (lf 127558852591782) (lf 10940022812)) (node (lf 434221) (lf 1745097) (lf 62129722695729) (lf 11677769774))) (node (node (node (lf 1812062219) (lf 128658296356966) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 1728595) (lf 16980541676)) (node (lf 10134659219) (lf 7852236853) (lf 6510321693) (lf 3285391)) (node (lf 3959644179) (lf 32989308600346) (lf 128108608430249) (lf 11677319198)) (node (lf 56628003282983) (lf 5973286983) (lf 63779392733234) (lf 128655075131446))) (node (node (lf 95117487743115) (lf 96218744414351) (lf 14832804051) (lf 3211543)) (node (lf 1237015) (lf 101717107859607) (lf 6510280784) (lf 9664225296)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 130307900334283) (lf 11678277678)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 66528306159669) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 15369502784) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 7181262859) (lf 112434528969722038816768052)) (node (lf 112711552868493) (lf 35737416622125) (lf 14564368533) (lf 3227941)) (node (lf 30238650327047) (lf 100617260679318) (lf 106994141370980030466244642) (lf 126453501706256)) (node (lf 17044242358287) (lf 95509714816837451367415836) (lf 129758144512170) (lf 12885426211))) (node (node (node (lf 4764917767) (lf 16107724912) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 14027432077) (lf 9298276040562678857908)) (node (lf 96216999387275) (lf 32439284424723) (lf 53332287332377) (lf 3309875)) (node (lf 84122774184073) (lf 136901614297269) (lf 57181517660230) (lf 10201333784)) (node (lf 352291) (lf 1630403) (lf 139104127639757) (lf 16241680498))) (node (node (node (lf 92919001325703) (lf 15436914790) (lf 92919001325703) (lf 92919001325703)) (lf 129204361715851) (lf 6510223377) (lf 136904768684216)) (node (lf 936836693155233932) (lf 6863008549520194945170) (lf 6241804315) (lf 3318163)) (node (lf 7969822190145161576584) (lf 9150449853405433594008) (lf 66527500755017) (lf 10469531676)) (node (lf 1417379) (lf 1026937276964864194) (lf 132507057856721) (lf 133052584837166))) (node (node (node (lf 10403029131) (lf 131957099724906) (lf 10403029131) (lf 10403029131)) (lf 15906218125) (lf 14295916691) (lf 3187075)) (node (lf 12013723795) (lf 16443187381) (lf 68725987057693) (lf 3187075)) (node (lf 85772310036618) (lf 12550750362) (lf 9150666052579048063176) (lf 1597470)) (node (lf 56628540137479) (lf 5973286921) (lf 134706483585203) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 133053792796736) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 128656485138570) (lf 136905641320661)) (node (lf 1171471) (lf 62126769446959) (lf 9003002018649834406036) (lf 3162407)) (node (lf 10268893331) (lf 35737953558569) (lf 8929278099347788546210) (lf 136349106503696)) (node (lf 2080555022) (lf 4362567736) (lf 68727060930667) (lf 786467))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 8707854109071898132620) (lf 66528305946681)) (node (lf 95667176464518) (lf 92487031301390908245950482) (lf 66526963769369) (lf 3195205)) (node (lf 119307280507017) (lf 101717107875993) (lf 128108608643271) (lf 128653061865496)) (node (lf 1400995) (lf 827465) (lf 139104396091565) (lf 16912769148))) (node (node (node (lf 110511187435657) (lf 16108003440) (lf 110511187435657) (lf 110511187435657)) (lf 8633913990596238000266) (lf 62128917192721) (lf 68727329235005)) (node (lf 1812111379) (lf 3825639475) (lf 6174687258) (lf 3178857)) (node (lf 2080612379) (lf 1531963) (lf 108807456308923179341512744) (lf 128653330300956)) (node (lf 1876137) (lf 12027736542807803314182) (lf 16175136976) (lf 105565330604086))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 5973385299) (lf 3260675)) (node (lf 14161436819) (lf 30239992635415) (lf 121510263619740) (lf 9663922192)) (node (lf 1286173) (lf 35738222026797) (lf 9150666052578913616040) (lf 15435874334)) (node (lf 96218610196615) (lf 13490512009) (lf 134156727763122) (lf 12483076154)))) (node (node (node (node (lf 1597587) (lf 1597536) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 7315529805) (lf 134706483601589)) (node (lf 3154255887) (lf 35737416572945) (lf 1777815) (lf 3309867)) (node (lf 12282159251) (lf 66524279136281) (lf 958565) (lf 10200834072)) (node (lf 106113677893777) (lf 12953518240) (lf 68727060930637) (lf 1335397))) (node (node (node (lf 11208417415) (lf 1876064) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 5369315398) (lf 66528238829624)) (node (lf 79724190736521) (lf 133602945179827) (lf 14564368537) (lf 3342661)) (node (lf 119309428007061) (lf 136902151184565) (lf 127558852821190) (lf 138548666662936)) (node (lf 368675) (lf 1679555) (lf 9298226494919463764140) (lf 11677491246))) (node (node (node (lf 900812294652502150) (lf 16644874360) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 114912656949392) (lf 68726725247036)) (node (lf 3422773267) (lf 3825639445) (lf 6510321749) (lf 3244397)) (node (lf 32437673615371) (lf 32439015923739) (lf 132506789404841) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 1035937878814244998) (lf 64329148555315) (lf 12214640694))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 26391433527310) (lf 7852466261) (lf 3350935)) (node (lf 810733705035423890) (lf 30239925518358) (lf 53332488683600) (lf 100065222246416)) (node (lf 121506840682651) (lf 68723570860077) (lf 59380809351210) (lf 16643981342)) (node (lf 127004935774343) (lf 15638143177) (lf 2007157) (lf 131953878499386)))) (node (node (node (node (lf 2617319431) (lf 15436636262) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 15906480331) (lf 139104664330421)) (node (lf 25840603750407) (lf 1466419) (lf 1630359) (lf 3244337)) (node (lf 48932092846103) (lf 66524816023593) (lf 2007269) (lf 102264782405656)) (node (lf 105563922071696) (lf 581699) (lf 110016824881924623227781164) (lf 15704809578))) (node (node (node (lf 1122313) (lf 16241279072) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 1712209) (lf 136905641107641)) (node (lf 114909770817673) (lf 102816619585683) (lf 136903762026649) (lf 3162451)) (node (lf 6789122479188201341064) (lf 136902151184537) (lf 127008761233574) (lf 95667980976156)) (node (lf 827437) (lf 1876169) (lf 62129655578704) (lf 15369355310))) (node (node (node (lf 2885804043) (lf 131956831289446) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 7718215763) (lf 16980541660)) (node (lf 10403094675) (lf 12416622771) (lf 8389369933) (lf 3277173)) (node (lf 3959644171) (lf 32438948806682) (lf 136905372803273) (lf 12214255646)) (node (lf 56628540153895) (lf 7047028807) (lf 63779392602162) (lf 131953610063926))) (node (node (lf 95118293049483) (lf 11745444006) (lf 16443416787) (lf 3277079)) (node (lf 17044108140563) (lf 100617327796375) (lf 1859683) (lf 13087408144)) (node (lf 990879889489084564) (lf 35738221912093) (lf 130307900334251) (lf 12214255651)) (node (lf 127005875298439) (lf 1663051) (lf 68727329415253) (lf 12885450816))))) (node (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 129206375243915) (lf 112434676543674628493180980)) (node (lf 112711552966797) (lf 35737416622121) (lf 16443482325) (lf 3260709)) (node (lf 10256524826167014998022) (lf 1515577) (lf 133606435250403) (lf 128652524994576)) (node (lf 17044175241230) (lf 1581121) (lf 129758144315562) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 16241279043) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 15906611405) (lf 2039929)) (node (lf 96216999387271) (lf 63225878470707) (lf 66526426865689) (lf 3277117)) (node (lf 101715094462613) (lf 106115288719529) (lf 57181517660198) (lf 10201374744)) (node (lf 417827) (lf 1663171) (lf 139104127639725) (lf 16643981347))) (node (node (node (lf 110511187370119) (lf 15704342629) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 7583965201) (lf 2072701)) (node (lf 936836693155233928) (lf 8929043885775664726162) (lf 6241738779) (lf 3162467)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 66527500754985) (lf 13087506460)) (node (lf 1482915) (lf 1630279) (lf 132506990739664) (lf 136351119769646))) (node (node (node (lf 11476770955) (lf 133056611369066) (lf 11476770955) (lf 11476770955)) (lf 129753983303820) (lf 16309182611) (lf 3195139)) (node (lf 14161207443) (lf 16443154581) (lf 139103053717661) (lf 3219847)) (node (lf 102265051635858) (lf 102816283967642) (lf 9150666052579048063144) (lf 786462)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 133605898215603) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 136352327729216) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 1679437) (lf 136905641320629)) (node (lf 17043571204103) (lf 62125695688721) (lf 1777875) (lf 3309863)) (node (lf 100615582834823) (lf 35737953558553) (lf 827491) (lf 138548129792016)) (node (lf 17044175241230) (lf 4362567728) (lf 62129722712141) (lf 1335392))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 5436432455) (lf 66527500640313)) (node (lf 95667109314694) (lf 92487031319405306755432466) (lf 66526426767385) (lf 3227973)) (node (lf 101715631349909) (lf 136901614297257) (lf 128108608643239) (lf 131951596797976)) (node (lf 1466531) (lf 827469) (lf 132507057627309) (lf 100067235512366))) (node (node (node (lf 110512261177481) (lf 16241279077) (lf 110512261177481) (lf 110512261177481)) (lf 8633913991695749628042) (lf 132505178579089) (lf 68727262249052)) (node (lf 1812127763) (lf 4094074931) (lf 6174621722) (lf 3211625)) (node (lf 3959660571) (lf 33539064487979) (lf 108807751456828358694338600) (lf 131951865233436)) (node (lf 1482925) (lf 15503794375) (lf 132506990739664) (lf 12214362166))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 6241820755) (lf 3285391)) (node (lf 86321931657363) (lf 30790016974886) (lf 138553297895580) (lf 9663963152)) (node (lf 51131384569883) (lf 35738222026781) (lf 1925227) (lf 15704342558)) (node (lf 127005338443943) (lf 14564335817) (lf 1099011914909499570) (lf 15369453626)))) (node (node (node (node (lf 873787397950750854) (lf 1597541) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766217) (lf 7315628109) (lf 139104933028053)) (node (lf 25840603750411) (lf 62126769446953) (lf 1728711) (lf 3326251)) (node (lf 12282159239) (lf 35737953542169) (lf 1876195) (lf 10939990040)) (node (lf 106113677861009) (lf 1581216) (lf 68727060930605) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 15435874400) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 5369315342) (lf 66527433523256)) (node (lf 88520417992845) (lf 102816485367955) (lf 16711885001) (lf 3162439)) (node (lf 101715631349897) (lf 136901614280857) (lf 127558852821158) (lf 10469228572)) (node (lf 434211) (lf 1745091) (lf 9298240007367613317292) (lf 13087653934))) (node (node (node (lf 900812294652559497) (lf 16912449637) (lf 900812294652559497) (lf 900812294652559497)) (lf 3020251149) (lf 131955422757008) (lf 139104664527069)) (node (lf 5570256915) (lf 7852204085) (lf 6510321741) (lf 3309933)) (node (lf 2080595979) (lf 32989308665898) (lf 136904835915977) (lf 286750)) (node (lf 1368103) (lf 1646665) (lf 63228563054643) (lf 15369420854))) (node (node (node (lf 7453250302387237781643) (lf 138555109113976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26391433494542) (lf 7852499029) (lf 3293449)) (node (lf 954862087250813074) (lf 101717107957927) (lf 6510313560) (lf 102264245534736)) (node (lf 86322065875085) (lf 68723570860061) (lf 59380809154602) (lf 16912449566)) (node (lf 100617059360903) (lf 14564270217) (lf 68727597867123) (lf 133053390143546)))) (node (node (node (node (lf 1543626759) (lf 15704342595) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 13758980237) (lf 9298276040563618513076)) (node (lf 2080497671) (lf 32439284441139) (lf 118761350283414) (lf 3309873)) (node (lf 48932092846089) (lf 66524816023577) (lf 1892455) (lf 105563317338136)) (node (lf 105563922038928) (lf 614467) (lf 139104396091627) (lf 16107044899))) (node (node (node (lf 9740205152083657170950) (lf 16643981408) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204227498123) (lf 6510223437) (lf 136905574121688)) (node (lf 720655664502898824) (lf 133603213631667) (lf 136903761928345) (lf 3277139)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 1908841) (lf 100066027552796)) (node (lf 827445) (lf 1745101) (lf 62129655578672) (lf 126455514972206))) (node (node (node (lf 5033287691) (lf 133056342933606) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 7718199315) (lf 16980476124)) (node (lf 12013707411) (lf 12148170901) (lf 8389369885) (lf 3309941)) (node (lf 85231410240267290920763402) (lf 102816351084699) (lf 136905372803241) (lf 12482723870)) (node (lf 30239724199943) (lf 5973352521) (lf 63228495937586) (lf 133053121708086))) (node (node (lf 112711552835723) (lf 11745443982) (lf 14295916693) (lf 3244315)) (node (lf 17044108140551) (lf 101167352135846) (lf 63229100089443) (lf 9664462864)) (node (lf 990879889489084556) (lf 68723839311917) (lf 130307900137643) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 630859) (lf 68727329415221) (lf 13087801408))))) (node (node (node (node (node (lf 1335431) (lf 128655746220096) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 112163810721930) (lf 112434676557187076642734132)) (node (lf 918828891648401546) (lf 62125695688745) (lf 14832803989) (lf 3309861)) (node (lf 10256632912558071889926) (lf 35737953558581) (lf 8634112179769926238370) (lf 131951059927056)) (node (lf 2080587798) (lf 35738222010417) (lf 129207784521898) (lf 1597475))) (node (node (node (lf 10134560903) (lf 16241942642) (lf 10134560903) (lf 10134560903)) (lf 58827831877675) (lf 14832738445) (lf 66528306077785)) (node (lf 79174434898054) (lf 63225878437907) (lf 66526963769417) (lf 3350935)) (node (lf 88520954929289) (lf 106115288719513) (lf 57181517430822) (lf 15369175064)) (node (lf 811043) (lf 1728707) (lf 130307900154029) (lf 16644333688))) (node (node (node (lf 110512261111943) (lf 15705350250) (lf 110512261111943) (lf 110512261111943)) (lf 6862972516324592599178) (lf 62128917192781) (lf 68727329366109)) (node (lf 936836693155217544) (lf 8929061900174174208146) (lf 5570650139) (lf 3309923)) (node (lf 1269787) (lf 9150449853405433495704) (lf 66528037642313) (lf 10469769244)) (node (lf 1417385) (lf 6912811079) (lf 16175169768) (lf 138550143057966))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 1433647) (lf 1089987672217763986) (lf 3219847)) (node (lf 12013756563) (lf 1499191) (lf 139103053652125) (lf 83572547584016)) (node (lf 102265051635850) (lf 102816283967642) (lf 8855486620552901755048) (lf 827422)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 134156727894226) (lf 13087752250)))) (node (node (node (node (lf 1597579) (lf 138551351017536) (lf 1597579) (lf 1597579)) (lf 7046832169) (lf 5436448843) (lf 139104664576213)) (node (lf 25840603766799) (lf 35737416605713) (lf 14564352151) (lf 3162411)) (node (lf 10268893319) (lf 66524816023607) (lf 860261) (lf 85772107743256)) (node (lf 88521223381137) (lf 4362534960) (lf 68726792478797) (lf 827427))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 5436432399) (lf 66528238960728)) (node (lf 360314359609671692) (lf 102816619602099) (lf 12691900403601361141784) (lf 3260741)) (node (lf 119307817394325) (lf 136901614297241) (lf 128108608413863) (lf 133051108442136)) (node (lf 1859747) (lf 11953940565911115726914) (lf 139104127393965) (lf 102266258800686))) (node (node (node (lf 900803498022609030) (lf 16242221170) (lf 900803498022609030) (lf 900803498022609030)) (lf 1417261) (lf 132505178546321) (lf 68727262249020)) (node (lf 3422740499) (lf 7852171315) (lf 5503533082) (lf 3309929)) (node (lf 32437673615379) (lf 33539064487963) (lf 136905372803303) (lf 133051376877596)) (node (lf 1876141) (lf 13490512007) (lf 1990771) (lf 13087719478))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 216198623455920142) (lf 7852433491) (lf 3293443)) (node (lf 99516339658901) (lf 30790016974870) (lf 138553297830044) (lf 10939924496)) (node (lf 414364153013288980) (lf 68723839311931) (lf 59930565173291) (lf 16107044894)) (node (lf 100616656707719) (lf 15638077641) (lf 1099011914909499570) (lf 126456320278586)))) (node (node (node (node (lf 1105927) (lf 1876163) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 14027432139) (lf 139104933028021)) (node (lf 2080497675) (lf 62126769446929) (lf 1728663) (lf 3178801)) (node (lf 819738705199775878) (lf 66524816023605) (lf 1908965) (lf 95667712540696)) (node (lf 88521156264080) (lf 12953518240) (lf 110016382146554406048989228) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15704342624) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 5369282574) (lf 136905641238745)) (node (lf 88520417992841) (lf 133603213615283) (lf 14564270233) (lf 3211591)) (node (lf 119309428072601) (lf 106115288604825) (lf 1044962122311188646) (lf 10469269532)) (node (lf 827433) (lf 1679561) (lf 1974385) (lf 11677728814))) (node (node (node (lf 1138699) (lf 16913309820) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 131955422724240) (lf 139104597410012)) (node (lf 5570453523) (lf 4094074901) (lf 8389402717) (lf 3342701)) (node (lf 3959676955) (lf 32989308665882) (lf 136904835915945) (lf 1335326)) (node (lf 30239724216359) (lf 5436416071) (lf 63779392733266) (lf 126456051843126))) (node (node (lf 86321394720907) (lf 25841342136334) (lf 14564368595) (lf 3162391)) (node (lf 954862087519248530) (lf 101717107957911) (lf 6510313552) (lf 105562780467216)) (node (lf 720662262378037388) (lf 35738221977629) (lf 58830449360938) (lf 11677319203)) (node (lf 127005875364007) (lf 15638012041) (lf 66528306159701) (lf 136351925076026)))) (node (node (node (node (lf 4764852231) (lf 15705071722) (lf 4764852231) (lf 4764852231)) (lf 1044936279962468488) (lf 14832771277) (lf 9150688575524852891828)) (node (lf 3154239495) (lf 63225610018867) (lf 1777753) (lf 3162419)) (node (lf 396347555212083220) (lf 106115288719541) (lf 57731273482311) (lf 10201096216)) (node (lf 1335331) (lf 680003) (lf 132507057873101) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 16912449632) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 6510223433) (lf 136905574121656)) (node (lf 7674566190327676371080) (lf 133602945163411) (lf 1117012018828214424) (lf 3342675)) (node (lf 7969822190145161576596) (lf 7084382990303170461848) (lf 66528037642343) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 1876173) (lf 62129655382064) (lf 128654538260526))) (node (node (node (lf 2885902347) (lf 136354877866086) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 12470512450370236071954) (lf 139104597410012)) (node (lf 14161191059) (lf 16443154611) (lf 68725987057749) (lf 3342709)) (node (lf 102814874558611) (lf 12550815914) (lf 132506789159081) (lf 12885426206)) (node (lf 56628540203047) (lf 7047094345) (lf 134706483716307) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 11745411214) (lf 14832836821) (lf 3178789)) (node (lf 30238650343447) (lf 101167352135830) (lf 106993846205060452603936802) (lf 9664503824)) (node (lf 990878240020267148) (lf 68723839311901) (lf 129207851638955) (lf 12482723875)) (node (lf 8486322024707362447522) (lf 876619) (lf 68727597867093) (lf 12885688384))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21de37e828d0f6d 0x21e614682970f61 0x21e4378828b0ded 0x21ee220843290f3) (w 0x21f61cd83a10a45 0x20f243fc3ed0785 0x1ca2440c8350a7e 0x221629f88838956)) (q (w 0x21b441c84ab0e59 0x22260ab8186910f 0x220e42f88831069 0x14ca445c14706c1) (w 0x12dc1e1488d8a0a 0x224629f862e911f 0x6fc35886c30d0d 0x84c17f4893875e))) (q (q (w 0xd7a44bc303112b 0xea42c048998482 0x85c2b5489b874a 0x227e21583c2913b) (w 0x1b4a450c0e70be1 0xebc2cc86ad0dc2 0x228e11083628b33 0x7d418048a5828e)) (q (w 0x177c2c048a7821a 0x22ae145838e9153 0xbfa456c4d90e99 0x55c0c448af8212) (w 0x1d7411482729163 0x18b42e048b38eb2 0x22de1c784f9116b 0x22e60d682c10029)))) (q (q (q (w 0xaac33f86e30d3d 0xc3c17642ab837e 0x22ee1b783888d3f 0x16f245ec2e30c45) (w 0x802143c2870a92 0xf4a45fc037079a 0x1b42c248c187ca 0x3fc0c548c384fa)) (q (w 0x231e16d82c2918b 0xe2a464c2610cb1 0x16742e248cb86de 0x233e0fb8534919b) (w 0x17aa468c4b90c85 0x16742c048d38c12 0x235e19881d291ab 0x199e33386c1095d))) (q (q (w 0x20be3d5882f0029 0x1e163fe87850029 0x1e363c688130029 0x1e063f387810029) (w 0x223a46bc33711ad 0x7dc13d488f8966 0x59c005816491b3 0x59e14d835682cb)) (q (w 0x236e28c851b0cad 0x1df63e7877d0029 0xc0a46ec23504f9 0x12e432048df83ee) (w 0x238e10b81d291c3 0x1f443ff830f1079 0xab433686a091cb 0x1aa41d7466d8d0a))))) (q (q (q (q (w 0x6ac0d6835e91cf 0x23ae28d865891d3 0x23a446b88ed8a32 0x215c3d581d291af) (w 0xcc419b88d70f57 0x6fc339868891d3 0x1a2603482808ce7 0xd7c07382f5002a)) (q (w 0x1902477c23306c6 0x183447148f18c12 0x6a432086430a36 0x145428d85e891c7) (w 0xd84037835e91e7 0x1edc11f878c91eb 0x23e6120827a91ef 0x17a247dc2410b09))) (q (q (w 0x14142c148fd8c12 0x24060fb827e91ff 0x240e430854f10dd 0x1722482c6090c79) (w 0x154c29c49078b52 0x199c355490983da 0x7dc29c4667875e 0xdbc1b687529217)) (q (w 0x243e1bf838c921b 0x2446406853f1011 0x244e1d183a90a75 0x1a2611f868906c5) (w 0x24563bc87b50029 0x245e3b884fd0ed9 0x3da48cc4fd106d 0x52c3a3491b85ba)))) (q (q (q (w 0x145428d85e6923b 0x248611f827c923f 0x802460c8c10b95 0x85c2e542018352) (w 0x171c1f785689247 0x146c31f49258b92 0xaec17f49278a2e 0xfcc2e549298212)) (q (w 0x137441f492b87da 0x10842da492d8e8e 0x8a41ac492f8a32 0x7241a1493186ea) (w 0x7341a24343868e 0xa241c74347838e 0x19403580bc9267 0x171c21085b2926b))) (q (q (w 0x24de0e5821b0b96 0x16ca49cc5c910d5 0xb6c1b045b38a32 0x24f637186609277) (w 0x24fe0df80010cfe 0x18ca112c2250456 0x17d43b949418956 0x251624180f69287)) (q (w 0x24a1c9430ee9 0x176a330c6630cc2 0xc3c39846638bea 0x6a40ff4947861a) (w 0x1eb418787b083ff 0x252e0ef82769293 0x25024a6c5890ca5 0x1454284494f8626)))))) (q (q (q (q (q (w 0x1c42c34509835e 0x1484176495180de 0x17241f7845292a7 0x1b42c349558b8e) (w 0xc3c1c7495780d6 0x256e2ce858292b3 0x9f24aec48509d5 0x17cc32d495f8482)) (q (w 0x258e2ce865692c3 0x20aa4b2c30f0ebd 0x187a4b3c7fd061e 0x13444b049698902) (w 0x25b6114857492d7 0xe424b7c5f30cb1 0x162432e4971864a 0x25d62a885c492e7))) (q (q (w 0x17124bbc1df05d9 0x121432e49798b12 0x1aa437186ba92f7 0x25f62e588088d77) (w 0x25fe3e082890e0d 0x25fa4c0c2670516 0x162c329497f90f2 0x2616189880c9307)) (q (w 0x8024c3c58b0b7d 0xdd43a04989912a 0x263623f83c29317 0x17cc2fa863d1019) (w 0x12041fa83c2931f 0x264e0e383489323 0x18824cac4790785 0x265e31e864305c6)))) (q (q (q (w 0x159a4ccc2db067d 0x266e31e86410436 0x524cec9890605 0x1aa238ac7210e2a) (w 0x1aa61d78001127a 0x24f614e82a3127d 0x17a20e0c1c10029 0xaf4181499f89f6)) (q (w 0x268e15e83669343 0x141a4d2c4810cad 0x1341e145078a2a 0xef4277404d8396) (w 0x112c27c44ed89da 0x13be15e83608897 0x18f24d3c4850bcd 0x19024d4c561096a))) (q (q (w 0x1f1a4d5c63d0436 0x19b40df49ad8cb6 0x107c21380c08cdb 0x44c08a8014935f) (w 0x26ce15e85f09363 0x18ca4dac2b105fd 0x135c26449b78bea 0xff420086a89373)) (q (w 0x26f628285e69377 0x187a4dfc37f0715 0x18ba4e0c2df0bc6 0x110421a49c38be6) (w 0x271e2c58570938b 0x272601583eb00a5 0xe4a4e5c54f0b95 0x55c26649cd8322))))) (q (q (q (q (w 0x274629e85ca939f 0x13324e9c31d0c6a 0x15da4eac3ff0296 0x8d40e949d787fe) (w 0x27660fc81ed002a 0x24ac2e385ad0785 0x277616f835e93b7 0x61a4efc0910311)) (q (w 0x12ac31a49e18292 0x9402949e38a7e 0x13324f2c0c70186 0x2840c449e789ae) (w 0x27ae15e85e893d3 0x11262a084490b75 0x74c2a0c5a10ad5 0x15024f6c6130c16))) (q (q (w 0xacc17a81d30c82 0x27b42f385e908ee 0x16ea2a0c2170786 0x1f043db89ed8882) (w 0x85c0fe85410aa2 0x1de4299853b0a7a 0x162428287b50f76 0x27be26b864c8a83)) (q (w 0x27c62f9860f0f8e 0xf342f387b70786 0x10142c48541092a 0x1ed43dd85870b06) (w 0x184c16145418a0a 0x15042f385f1048a 0x27ce00587790a0a 0x3fc24e84b30e2d)))) (q (q (q (w 0xc4c09049f581f2 0x1d644fa87170956 0x1e40e949f78f5a 0x17ac2bd861300ea) (w 0xa6c17749f98be2 0xe4c4a489f913f7 0x22c04886f10092 0x62c3d687bb0ef2)) (q (w 0x27dc259849d024e 0xf4c3ac89f50076 0x1edc3d687b513e6 0xb8c16d85ea8077) (w 0x14c09a83950682 0xee312803b0432 0x1204093c9fb0bd5 0x1d6408b80ff093a))) (q (q (w 0x1eb438b83130016 0x27e60a5818693ef 0x27f607889fb8e76 0x27f40a2818f13f5) (w 0x5e4242812693fb 0x49409489fb00ee 0x4963d689fd060a 0x1bc4093c0910315)) (q (w 0x12744fa803b024a 0x27dc3d684b30eb2 0xee3da89f307a6 0x266c16d85a103a5) (w 0x17ac25886411356 0x1eec3bc81258c16 0x27dc01d87c493ef 0x27d40c3403b93e6))))))) (q (q (q (q (q (q (w 0x136427a49f78eb2 0x51c4fb87ac93f7 0x27cc3da83d30076 0x182c4de81248077) (w 0x1cec03b8074824b 0x62426c86f10116 0x55c2bd84f513be 0x13bc24087af0bce)) (q (w 0x27ce3db8759093a 0x27ca4d1c2451345 0x61c07c849d093e 0x268c3ac87af02ae) (w 0x27ce01d87b507a6 0x27de0f885530a69 0x184c30781d30b6a 0x14142a085e7047a))) (q (q (w 0x27f61de87bb0ef2 0xebc4ffc43f09f1 0x13d435384d50d66 0x3f407d80010ce2) (w 0x127424f84b30e2e 0x1ee43bb87b301f2 0x28063db875908d2 0x61a501c4ab09e9)) (q (w 0x27cc0a387591402 0x27f402b87b507a6 0x11043e0403b8076 0x135c3e3859d09f2) (w 0xd8c16149f389ea 0x3e444449fd8ef2 0x268c3d7849d0eb2 0xf4c309848113fa)))) (q (q (q (w 0x15e42a085e70be2 0x2c01d807300e2 0x1eec092403b8f6a 0x15ec1b341258ef2) (w 0x1ebc0a388b90be2 0xf4c4fa8889030e 0x15063da803b0eb2 0x161c45c8261048d)) (q (w 0xf4c24e49f58be2 0xafc2f584811362 0x27d428285410f5a 0x1de43da803b002a) (w 0xef43da803b080e 0x150626b89ac8077 0x13d24d6c32b0601 0x13442a049b189ae))) (q (q (w 0x3140c780888a83 0x1f0437885a10182 0x13dc21d84410886 0xac01889f10a82) (w 0x12ac38b810f093a 0x16243db89f3093e 0xee01d8003077a 0x1f122a0c6b3075d)) (q (w 0x101a01dc1250076 0x14fc29141258f6a 0x27c608887168d67 0x18f24f9c43b09ed) (w 0x91445c49f58b86 0xb0c005824693fb 0x28164e987b09403 0xc02503c37506ad))))) (q (q (q (q (w 0x190a504c037006a 0x11042df4a0b865a 0x283e2f9864c941b 0x13ca508c7c70bce) (w 0x284e3dd899b093e 0x28563e2853f0b75 0x28442f084411426 0x1f1c26b87bd0f82)) (q (w 0xf0c2d1859f0b12 0x28463dd87b50076 0x135c5088a0f0bd5 0xf0c2d187c70b12) (w 0x28463dd87b50076 0xbfc509c0330401 0x55c1ad4a1785fa 0xbfc0e48a129433))) (q (q (w 0x28443db4a1385fa 0x7c44fe8a009423 0x155c2998535006e 0x161c16f81d30c46) (w 0x284428285e70be2 0xf0c20d85a30b4e 0x1ed43dd87790076 0x167c23083c28077)) (q (w 0x17cc4cd8a149403 0x168c3e384d70c9a 0x118424683c30882 0xec2c487b50f76) (w 0x1b72508c7c10f7a 0xebc30286b10d86 0x18bc31a844705aa 0x285629f84490b76)))) (q (q (q (w 0x1ed45008a110f6d 0xbfa508c03b0f76 0xd41814a1b81ca 0x84c32140358a76) (w 0x287e2ab8535143b 0x1254299853d13d9 0x288e0f885349443 0x1ab41d74a258aae)) (q (w 0x14142c48a208d5b 0x1edc01d87c11422 0x14cc44e853a9423 0x28862a7863c913b) (w 0x1ed43dd8a011421 0x182432b403b8076 0x28461e2849c9403 0x13da513c33b1399))) (q (q (w 0x124c4714a2989ae 0x28b624f84f49457 0x28044cd8a2f89a2 0x110451487c70c12) (w 0x1f043dd803b0f6e 0x28ce01f80be9463 0x194251ac2170acd 0xacc2f54a378be6)) (q (w 0x1ac41d74a398c1a 0x28ee22084f28d63 0x188a51ec4fb0bcd 0x28fe2f385f105be) (w 0x224426885f30cad 0x11045144a4189e6 0x291612d85989487 0x16ec2e084a70942)))))) (q (q (q (q (q (w 0x14fc3dc87b31482 0x10343e084410f8e 0x1edc521856d0f7a 0xec51887c10f8a) (w 0x28c63dd87b50786 0x1962520c44d0b91 0x24421a4a478c12 0x1722525c4431493)) (q (w 0x293e5148a4d8876 0x28a4528c65d0f8d 0x172421d841f0f6e 0x1eec3da83c30076) (w 0x1aec1d74a319462 0x1ef444887c08d77 0x29562c985ba94a7 0x101a52bc0f10915))) (q (q (w 0x29662c1858100e6 0x1ec44a4831d13e1 0x135c32b87c69293 0x290c3e049f189a2) (w 0x297607c849c94b7 0x195c52fc4d109ed 0x110452d8a618f8e 0x28a45304a638f82)) (q (w 0x298653185c90876 0x183c3e38a4f14b5 0xec51887b714c2 0x293e0a684ca9463) (w 0x492530c21b0721 0x160447f83bd00e6 0x496518803b0a0a 0x1ebc3d8836f0ca1)))) (q (q (q (w 0x18e40e9823b0722 0x17cc3dd87790aae 0xafc0fe4a6385be 0xdc2488015143e) (w 0x135c53185330a6a 0x179c32e87c7147e 0x1de447f85f100e6 0x4941e184190f6e)) (q (w 0x14142c087bb0f6a 0x1712092ca310076 0xf1421b47798a9e 0x298e186838e9463) (w 0x299617f803305f9 0x1422533c3290c81 0x37448d45098752 0x141e0d785069237))) (q (q (w 0x7f2163c1ad058d 0x146c30f41fd8352 0x188628d86208c3f 0xb12285c1af0a15) (w 0xe9c23342c5835a 0x91e0d5824688cf 0x922125c1ab0495 0xe9420342498356)) (q (w 0x80e0d48202880f 0x18721e9c3a307a5 0x6b4161461d8a36 0x22f628d88bc8587) (w 0x932311c51b0c45 0xe94204424d8356 0x16c628c85b08813 0x1592205c3a50815))))) (q (q (q (q (w 0x145c2b145658a2e 0x159e28b85668ac7 0x16d22b5c5170ad5 0x145c2b445b58a32) (w 0x231e0d688c68ad3 0x26424bfc38512fd 0x146c4b449918a36 0x270628d89c092d3)) (q (w 0x22fa117c1a3045d 0x143c2a548bf8352 0x181628986048a97 0x8c21e5c39b0795) (w 0x143c2a642318346 0x181e28986068a9b 0xab2301c5130c05 0x69415442ad834a))) (q (q (w 0x166e288859a8553 0x117a2cbc5110b2d 0x68c116445f873e 0x79e0d081e6845b) (w 0x14020f2c1a103c9 0x69c27f4501834e 0x140e0d3850289ff 0x2762155c1a50555)) (q (w 0x68c11249d98356 0x26ee1ce89ba844b 0x2302477c1c311dd 0x19bc00048c18746) (w 0x19c633880008cdf 0x2332c6650001 0x19ac00046698cd2 0x19ae33f81be8003)))) (q (q (q (w 0x6fa33fc681037d 0x1a140df46818d06 0x6fe34381be8d07 0xeba342c6ab075d) (w 0x1b8c36243af8d5e 0x1aae37186b48d0f 0x1a2a33bc6e30ced 0x1b8c347468b8dc6)) (q (w 0x199637286648d1f 0x1a1233fc6e50cfd 0x1b8433446858dca 0x1a0637086808cd3) (w 0x2356c6e10d59 0x1b6434140018db2 0xebe36c83ae8d07 0x19ba33ac6c30ce9))) (q (q (w 0x1b0c358466f8d86 0x1a5635386948d5f 0x52338c6a70ce1 0x71400a41a98352) (w 0x6be0d78014838b 0x520cfc19f0029 0x6b400a41ab8356 0x70e0e18014835b)) (q (w 0x52353c7930029 0x1e5c00a46b18eae 0x1b0e3d180148d6b 0x52362c79f0029) (w 0x1e9c00a46d98e72 0x1b8e3cd80148dc3 0x74a00ac6ef0029 0x340e94007800e)))))))) (q (q (q (q (q (q (q (w 0x4600881d2801b 0x14020e9c78903a5 0xe8427f45018742 0x140e1d0850289ff) (w 0x13fa280c50d0a01 0x143428144ff8a1a 0x1b961d485068a07 0x2702285c5150a15)) (q (w 0xea40d746ef88f6 0x67e3c3819e835f 0x74a353c8150d4d 0x1d8c35841d3902e) (w 0x1ad640d86b48d63 0x1b12361c8270d85 0x1d1436c46c59046 0x1b8641586e08db3))) (q (q (w 0x52371c81f0dc5 0x7ec16140158df6 0x71c2b485ca8e73 0x281a3a2c5c90b66) (w 0xbdc4634757829a 0x1e2601482008f0f 0x1e4e00680070359 0x13223cbc36d0715)) (q (w 0x10942e4479b87fe 0x150c2a288928f3f 0x1e8e03782488a87 0xbfa3d3c0e906c1) (w 0x19bc351448f891e 0x205e23c89a6902b 0x269e2f4847b0be1 0x194a4e0c37d0ce5)))) (q (q (q (w 0x2272503c37509ba 0x182c5104a69878a 0x29b626e89d494d7 0x15c251ec4591479) (w 0x188c2f54a6f89f6 0x29ce107867294e3 0x3400880071229 0x29de22c85ea94eb)) (q (w 0xd22155c31b0555 0x29e64d082ff03e2 0x29ee04884450869 0x24524cfc29b133d) (w 0x11744dd4a7d87a2 0x2a0626584cd14ff 0x29d2541c5890c99 0x2a163dd83330672))) (q (q (w 0x196c39d848902f5 0x1602543c1470296 0x9842da4a898b12 0x6a2546c5871517) (w 0x1abc3674a8f805e 0x2a460a581888d9f 0x2a4e2cb86af0da9 0x1b342a54a9584ba)) (q (w 0x61c3ac4a978cfe 0x5040f880509533 0x16542c988929537 0x2a7e2c585ba953b) (w 0x1902550c6150cb5 0x2a8e32883050be6 0x132a552c36f0719 0xd82553c14b09ba))))) (q (q (q (q (w 0x134432d4aa98536 0x1eec1e1860f1557 0x11043e184f30f6a 0x1adc1e54aad8f82) (w 0x151c00f8685155f 0x1104317887b086a 0x1ecc3dc84d31563 0x294c28e840d0f82)) (q (w 0x110427983ff0f8a 0x29f2559caad0f82 0x11942c0889d080a 0x1efc01d81250a0a) (w 0x1f143dd8a531566 0x13ca529caad0f86 0x29f63e084411556 0x29f2556c4190b01))) (q (q (w 0x1972529ca530be6 0x95c2cd4ab389a2 0x197255ac5770ae2 0x2ae62688ab78b52) (w 0x179c55dc58914dd 0xf0c307846113e2 0x2af63dd87b51572 0xf0c27d860f0bcd)) (q (w 0x17142c485a90ae2 0x132427984590876 0x1ed4317853d157a 0x29d255fc3ff0f76) (w 0x16a432c4a758f76 0x1aee35d845e9583 0x1f0a561c5890ae1 0x107c4b14abf957e)))) (q (q (q (w 0x1972562c5df0b92 0x2b14563c5810832 0xec09284610786 0x1eec3da8abf0f7e) (w 0x196255fc7c30f8a 0x1efc27d83ff1586 0xf0c23081250bce 0x294c55f85f31582)) (q (w 0x1f0c3e387bb0f6a 0x2afe00f83ca94a7 0x2b0e220843510f6 0x13fc4b584c10bad) (w 0x1adc3638ac307fe 0x14fc2a386850d5e 0x13543d987b90b76 0x25cc562c44109a6))) (q (q (w 0x2b2e26887c51593 0x10fc02d809d0d51 0x14cc1e284330872 0x11742e8862f0a7a) (w 0x1ef43ac8a87099e 0x15c42ba83c309fa 0x1ee43dd85890b52 0x142c1ff87770f66)) (q (w 0x1efc3da85cf0ada 0x1f145598acd8b3a 0x1f0426984d509a2 0x152a565c7b71596) (w 0x1744319862f0422 0x1b343698ab509fa 0x1e6c22d86850d5a 0x2b2c27a46cd87fe)))))) (q (q (q (q (q (w 0x15c2565c7c70f6e 0x16743df83ff09fa 0x2b2c5294acf8b12 0x13f455f4a538f6e) (w 0xffc2b884350866 0x2b143e0859d0f7e 0x1adc3e28ab30b12 0x1ee426a84f10d0a)) (q (w 0x1f1425084a70f66 0x7c33886b89597 0x10d4561845d00b2 0x110426484cd10f6) (w 0x139427383c295a3 0x1cec56ac65d15a7 0x2b6622084f695af 0x275454384e50e75))) (q (q (w 0x1efc1ff84cd0eb2 0x1ed42d4859d0786 0x293427b4a878f76 0x2b643e08a8715b7) (w 0x1ed40a58ad6950f 0x2b5e26687590f76 0x1322543cacb150d 0x1164565c58107f6)) (q (w 0x179a56ec1250a0a 0x183c2308a6f94de 0x16a43df83c307fe 0x1eec3da85890076) (w 0x1f0c56c87c115b6 0x16ea56fc7c7150e 0x15c4561887b0a3e 0x162401d87bf07fe)))) (q (q (q (w 0x1f0432e8ac3894e 0x1adc27884d10f86 0x1ecc3dc84d50d0a 0x295a570c4a70942) (w 0xf0a52bc60f08c2 0x1cec5708a571572 0x1f0c56f84d109b2 0x294c2558717150e)) (q (w 0x1f143db87bb0f6a 0x127c51d4a538f8e 0x1b5a52bc7c10f6e 0x2b143db46d78ce6) (w 0x13444b987c10f8a 0x28542f98ab0950f 0x1f1c3d987b914fa 0xec3df83ff0f82))) (q (q (w 0x28563e187c50b12 0x19724d6c1f11359 0x13542698a87142a 0x1f1c3db8a5709a2) (w 0x25bc3174a15893e 0x13cc21d85c50a7a 0x11fc4d24a578f8e 0x11dc1ff8a6e934b)) (q (w 0x16a43df83c30c1e 0x1eec3da85890076 0x29f651687b694df 0x2b3432e4a8794a6) (w 0x1f0a558c49f0f8a 0x2ac432e87c714de 0x2a1c26884d509a6 0x1f1c3db8a53142a))))) (q (q (q (q (w 0x10cc35b8abe942b 0x129c2788685086a 0x10fc21e86cc94a7 0x17d432646cd89e6) (w 0x1704105863094df 0x14fc27f4a878a92 0xb3416885d90c62 0x1abc3638a87037e)) (q (w 0x193432885950b26 0x17d451d84a70942 0x125444e45938882 0x2ae62c5864c9563) (w 0x164e26b85f50b26 0x63c3d88879116d 0x12ac39d87170322 0x2b1627b84f909b2))) (q (q (w 0x1f1c56c84d11591 0x1ecc3bb87c50b26 0x167456d45938f72 0x194412e85969593) (w 0x1f1c2fa825d8c9a 0x10f435686d31592 0x1f043d987b909ee 0x1efc3e284a1094e)) (q (w 0x62400e8a80959b 0x1d640a581871503 0x110c378818f0e76 0x2b7e3bb87b909ee) (w 0x14ca570c6d30b2d 0x2ad2571c3cd0aa2 0x285457187bd09fa 0x173c2b6850b0f82)))) (q (q (q (w 0x2743384ae58f6a 0x2ba62c485c895cf 0x2b942fa8aeb8c9a 0x1b4c3e283ff0f82) (w 0x13dc21d843d0d5a 0x12ac38b8adf159a 0x1ecc3dc84a70942 0x295a369c7c50b26)) (q (w 0x25e252bc7c70b3a 0x17d4317864d0a7a 0x295e279843b14ae 0xb441088591037d) (w 0x1abc317864d0ca2 0x1b3422d85f5136e 0x10f452b87bf0f36 0x1ee436984f3087e))) (q (q (w 0x1f043e287770f66 0xb7c1b042118b26 0x1b3622c84ca8b23 0x1b4e0ab8a811111) (w 0x2b3c3df83ff14a5 0x13543d987b90b3a 0x295e26b87c709a6 0x295c26b8ab30f8d)) (q (w 0x164c3e082110f8a 0x64c502871694af 0x10ec22186f1031e 0x1ef45718a1509f2) (w 0x1ed42ce8acf0a16 0x29443e287c70b9e 0x135c26c873b09a2 0x295c2c987c10422))))))) (q (q (q (q (q (q (w 0x164e1e685328423 0x2b643e04a058a0a 0x295e1db8a5894a3 0x117a540c3ff0f7d) (w 0xebc3ac81510d7a 0x1e6c27b843d099a 0x2b363d987b907fe 0x117a567c50515c5)) (q (w 0x10b44dc89e701aa 0x1af436385030a46 0x13dc21e83af0d5e 0x1ecc3dc864d0c4e) (w 0x1ef42ce87c70b12 0x2b343df803b159e 0x2b6c3e184a70942 0x1af63e2821114a2))) (q (q (w 0x1b1e2e483ef0b8d 0xbfa566cacf0075 0x2afc2194acf8642 0x295c56e4abf886a) (w 0x13d252bc7b50a0a 0x141451f46bd8d7a 0xffc44687be95bb 0x14fc3de8a53079a)) (q (w 0x13c456185bb0a7a 0x1ee425386850d6e 0x162426984d50f66 0x130c0688a989587) (w 0x133c0a887589533 0xf2402d86711532 0x15d45298433086a 0x1f042ce87bf07fe)))) (q (q (q (w 0x1f1c3bb85891586 0x129c2a084f109ae 0x134c26a87b30f72 0x2a66282858094a7) (w 0x1f1c2688a530cb9 0x1f1410887c309ae 0x281401d4a538d7a 0x1adc55f83ff0f7e)) (q (w 0x16ec29e85470d0a 0x1ef43d987b90b12 0xedc534887a8a8f 0x14142c08a5907f6) (w 0x1ef42a38abf1502 0x11043e287bb0f6a 0x1ee434286b70f82 0xb5430245478f66))) (q (q (w 0x14fc44886b78c6a 0xf541d786db0a8e 0x1f042208ac5142a 0x13543e287b30f72) (w 0x1f0c35e84d709a6 0x179a2a3ca530422 0x28562408a0588c2 0x15c427d8ae31579)) (q (w 0x162456687bf07fe 0x134432e84d70f8e 0x8443e184d70f8e 0x2812534c6bd0a8e) (w 0x1adc3174a818c1e 0x2af64b086328d6f 0x12c0a14ac38f8e 0xc7438b84b7031e))))) (q (q (q (q (w 0x1c5e18287b11292 0x1c5c1ccc1930731 0x110c3788ac3060a 0x1b6c35b851f0866) (w 0x2a041e183d5075e 0x1efc28383ff0ae2 0x1ed42c4859d0b52 0x1f0c3d987b90f76)) (q (w 0x1cec26984d509a2 0x1ef426b87c709b2 0x1f142a38a690cba 0x1af426b87c709a2) (w 0x14e2108ca530422 0x18442f443af879a 0x102620d84088a3f 0x179a2a3c43f0d5d))) (q (q (w 0x105452246bd88b2 0x1b6e29f85bb0b82 0x97635786d504b9 0x50236ac5f51571) (w 0xfa429a46f19236 0x178c1b047178a76 0x22f4509473b8cb6 0x10ec2e249498c46)) (q (w 0x167445489629427 0x2a6420c8a589153 0x178432c49638a0a 0xfb41f988cc948b) (w 0x29a60b0836294a7 0xc6c45d4ac3848a 0x18ac3284ac5852a 0x1e9e07587a6959b)))) (q (q (q (w 0x2a7418d82950711 0x194c32886010bfe 0x160411d85b48713 0x8ec1b14adf8b0e) (w 0x84610887b695cb 0x2a2a576c2bd05f9 0x2a2e2c08587084a 0x1532577c9f31395)) (q (w 0xca41c8454d8d9e 0x14cc01b81fc8d9f 0xb6c1634af18a6a 0x1902579c3030602) (w 0xe2c27a8305093e 0x2bde182838e95eb 0xf0a57cc55b0785 0x164a57dc4b50962))) (q (q (w 0x12ec1e145938aaa 0x12144cb4afd897a 0x21fa57fc54f1442 0x265a43fc47f083e) (w 0x19724cbc3b90ab6 0x169432e4b018b3a 0x2c162d183c29607 0x110427c4b078cba)) (q (w 0x13e2585c49f1613 0x153c2e28b0d8876 0x190a587c49f0b3a 0x83c2a64b118676) (w 0x17ee2fd864c8a9b 0x2c4e30b83230c7d 0xb1258ac6170cb5 0xd7c58bc36301ce)))))) (q (q (q (q (q (w 0x17cc54185c69633 0x2a0e3e3854f1442 0xc0a544c3fb1511 0x10ec4e54b1b8576) (w 0x1f1c26b8a82963b 0x1272541c2110f6e 0x1904180847b0a5e 0x2c7e19781110c86)) (q (w 0x1272590c3230c81 0xabc1b04b2388b2 0x1f1c5418a5a964b 0x51c0c34a838f6e) (w 0x1eb41b080ff164f 0x12bc53a832305b6 0x1b043d786411356 0x1a1436985a10be6))) (q (q (w 0xef42348a5904ba 0x1ddc3d987b90f6a 0x1f0c2b682110c4a 0x167c2e4425d8f82) (w 0x1ed44d8825d0786 0x10fc21d84d70f76 0x28a422087c1087a 0x28a422087c1132e)) (q (w 0x1eec3ac8a830a12 0x9763db87c70422 0x27ca257ca1f14e9 0x153c2e2868589a2) (w 0x8443db859d1602 0x1b4e2d1865c8d83 0x84c29c83cd160d 0x185c53a85570c86)))) (q (q (q (w 0x13445508b030cb6 0x1f0456c87bb0f6a 0x8443db825d0d82 0x2c4c1968a748d83) (w 0x16942dd853d0c86 0x155c50549978b12 0x16742ae85c69507 0xb344a985d8960f)) (q (w 0x1ec4148838b037e 0x14f432183050672 0x16fc2dd87ad0d5e 0x1ee42c489970892) (w 0x1f0410287770f66 0x1240a14449960e 0x1104224865c8f5b 0x185c53a8b070f82))) (q (q (w 0x134c581865b0be6 0x8443db84d109aa 0x1b043de87c304ba 0x296420b85c88893) (w 0x29443da859d0b02 0x97436085090892 0x13ec2c1425d8f6e 0x1b062208a9e8893)) (q (w 0x1aa24a9c7bf0f82 0xf241e3805f0b1e 0x13f429185770ae2 0x279c4a9854f0f7a) (w 0x1ee43cd845b08ba 0x1f0c10887770f66 0x14f426b87bf07fe 0x162c2e387c092a7))))) (q (q (q (q (w 0x18f42f9864d0b12 0x254c26b87bf0422 0x265e12e87b70f8e 0x2acc51d83d915a1) (w 0x110443d85bb0b12 0x1ecc28e854f0f82 0x1edc1ff82110eee 0x9743df853d132e)) (q (w 0x16245594a518f86 0x55c1164a598ae2 0x17c33786930eb2 0x29643cd84cd08ba) (w 0x15dc2b883c904ae 0x29443de84fd0a46 0xffc3e187770f66 0x14f44cb825d0f7e))) (q (q (w 0x12be2d584ae8eef 0x16fc2dd83db0a99 0x12bc3e0844110f6 0x18943d987b90b12) (w 0x185c55984af8a3a 0x153626984d50c7a 0x15343de84fd14b1 0xffc3da850b0f86)) (q (w 0x265c3db825d0f7e 0x2b5a2a6c7770422 0x164c1e1840d095e 0x1f0c3dd879b08b6) (w 0x1efc1ff87b50a16 0x18542a687b704ba 0x8443bb863d0c2e 0xd9c3d744af932e)))) (q (q (q (w 0x17cc2ec829b06a6 0x15dc0a382210c7a 0x12bc3de84fd099a 0x1f0c10887770a9a) (w 0x97612e87bf07fe 0x26c21a9c45b14fd 0x153612e84af893e 0x16ec26885890cbd)) (q (w 0x153c3e084411476 0x97424f853d0c6e 0x1dde108854d0f8e 0x1f024cbcb0b04b9) (w 0x9741088997161e 0x1f024cbc54d0f8e 0x233621d8441119a 0x142c528c4910a65))) (q (q (w 0x9743da8777132e 0x15343db47778f6e 0x168c4f884f48a9b 0x127c3dd87b515f6) (w 0x15343e386370f6e 0x13d24cbc21104ba 0xffc27e87c714b2 0x1edc4cb87bf12a6)) (q (w 0x1f0c24f87770f7a 0x2acc279495384ba 0x15343e385a3119a 0x1ed43dd8afb0f6e) (w 0x254c12e8211093e 0x254e4d887b6919b 0x29f412e4997893e 0x13f42a687c714b2))))))))) (q (q (q (q (q (q (q (q (w 0x1ef446687bf07fe 0x2c8212ec7c30eee 0x8ec1af454d8c1a 0x2bc2466c2bd0eef) (w 0x12342f349f1943e 0x29f62c4865894b3 0x17aa53fc0ff030d 0x1f1a559c60d056e)) (q (w 0x2b043e04997932e 0x182424f87b71476 0x2aac12e89970422 0x9744cb82110c12) (w 0x8443dd87b515f6 0x193421d8978932f 0x28842f984d709e6 0x84451d87c10a9e))) (q (q (w 0x25e63db84d7132e 0x16ec3df858914ad 0x153c3e084410d82 0x135c12e82110a7a) (w 0xf642194ad18f6e 0x11ac06a86bb087e 0x1e6c2c78ad793ce 0x162452b87bf07fe)) (q (w 0x1ee431e85f30c9a 0x84412e85cf0f66 0x25e43db84d7132e 0x1af43cd497995a2) (w 0x295e3df85070d7b 0x296e3e38a5b0f6d 0x13ec291842d09ed 0x116426483fb0b02)))) (q (q (q (w 0x156c52b81250076 0x84412e87b514b6 0x25e43de87b709ae 0x2b2a01dc53d0f8e) (w 0x49609284590bbe 0x1efc1ff8ad70f35 0x156c1e1840d024a 0x19342c48ad90f82)) (q (w 0x1ed401d85f30c16 0x173c3d987b90f76 0x1edc26b821104ba 0x1eda01dc7c712a6) (w 0x4923ddc7c71486 0x49612e84d70d8e 0x10cc23583d90d75 0x279c06a8a1309e6))) (q (q (w 0x1efc1ff879b0b1e 0x16243dd87c1024a 0xec31e85f30c9a 0x9742e787b30f72) (w 0x1f1c26b89970422 0x29f42dd403b8f6e 0x18f429e87b70882 0xec12e89970c12)) (q (w 0x16ac32c41258422 0x153c3da8a568f73 0x182431e81250f82 0x84401d825d132e) (w 0x1eee2ce86588f6b 0x182409287c10f6a 0x2aac108825d0076 0x84412e803b0c12))))) (q (q (q (q (w 0x4962cf83c28077 0x224a108c261048d 0x19fc34c425d840e 0x18544cd467f8532) (w 0x11ec1e146998772 0x15742a782008f6b 0x177416786068f7f 0x169432c42cf8bae)) (q (w 0x254e2d085c88f8f 0x25e6321832f13e1 0x19424cbcaa10785 0xee42754a138bea) (w 0xa4414a867294af 0x29f60a3818894b7 0x180a550c3c50a45 0x2632301c6af0dba))) (q (q (w 0x14f429c498d8832 0xb6423986029597 0x118430585e695a3 0x194c568864c95af) (w 0xaf44c489a095a3 0x294c4d283c2961f 0x154c2e349a58b3a 0x2c86160836694a7)) (q (w 0x2652594c2b90bd5 0x1a8415449958832 0x2cae2a789788d43 0x1b72596c5550c79) (w 0xf7c2914b2f8d5e 0x11de23b84669663 0x2cce29983f31139 0x2cd62ab833d0c85)))) (q (q (q (w 0xd8259bc3bd0b61 0x42c09e4b399172 0x2cf614d82fc9677 0x2bea59fc6170c81) (w 0x21fc31e4b418b52 0x2d1607f82ee9687 0x190a5a3c033022d 0x12043104b498672)) (q (w 0x18042ff8a9c9697 0x2d3e282889c969b 0x6a25a8c8e50c61 0xd8a072c03301ca) (w 0x8841394b53847e 0x2d5e18e87de96ab 0x26c25acc24106cd 0x14142c34b5b8956))) (q (q (w 0x2d7e25587de96bb 0xe2a5b0c31d0715 0x2d9618b8b6386f2 0xde41c582d50ca1) (w 0xa0c142866a96cf 0x5440aa866e96d3 0xda418a838a96d7 0x2dbe226890696db)) (q (w 0x2dc61418285037d 0x1f54008800d0ef9 0x29413f4b73800e 0x2dde120836296eb) (w 0x14d25bcc52d04fd 0x106c2034b7b83da 0x2dfe2c38b7d8b06 0x2dca35bcb2f0d6d)))))) (q (q (q (q (q (w 0xcdc1cb4b2f8faa 0x2e06160836096e7 0x2e0e0be80db0301 0x31c10e83f713c9) (w 0x2e1e10b8202970b 0x2a3654c85051519 0x2e2615b860d0bd1 0x271a313c6270c99)) (q (w 0x7b413d4b8b947a 0xd8c073835e971b 0x24c60a68930971f 0xc3447284b90e45) (w 0x2e4e0ea82749723 0x16fa5cac2a50bb1 0x98413e4b978b12 0x71c4924b998b66))) (q (q (w 0x2e7620b84529737 0xb0a5cfc0e30359 0x2e862f885e705be 0x24fa450c4651141) (w 0x7dc1804ba384a6 0x6ac0d48280974b 0x2ea613085c6974f 0x14cc29d821703f9)) (q (w 0x2e465c887d09757 0x16025d6c3cd1755 0xf0a108c5870422 0x76449f4baf879a) (w 0x109427541d983c2 0x214a0f0c65b0cb2 0xa941764bb1924e 0x2ed61458a629767)))) (q (q (q (w 0x14ea5dbc26906a9 0x2cf25dcc02f0062 0x2cf6138835503aa 0x14d25ddc1df1069) (w 0x10ec4e84bbd8a9e 0x2efe2d7865c93a3 0x802092c92b0249 0x18244f54bc18a5e)) (q (w 0x2f162d186589787 0x179c5e283a715f5 0x14645234bc58c12 0x1f1c3c94bc5978a) (w 0x26ac31e82db0a2e 0xe9c0758bc50c82 0x2f1630485e90bce 0x2f1e2c1841b0b0d))) (q (q (w 0x2f2604980a10dd5 0x62a5e5c4450b81 0x77c13a4bcd8142 0x2eee5dd87d0979f) (w 0xf0a5e8c5a10b05 0x1c42034bd395ae 0x2f565e3858706c6 0xb6c3c988c70476)) (q (w 0x18f428b89ab0c82 0x179c1d380eb14b2 0x3045e44a598bd2 0x2f661b7835497af) (w 0x1a4a5edc0a10ebd 0x1b0a5eec22d0cde 0x2f7e427800d000e 0x1fb400680070f01))))) (q (q (q (q (w 0x6ac0d4827a97c3 0x2f8e0e9800d000e 0x1a5f2c7690019 0x2f943584be78ed2) (w 0xffc4e24be597ce 0x9ec0348a8e97cf 0x445f04a8f84fa 0x2fa65c78a8e97c3)) (q (w 0xd8a5f1c01117c5 0x2fae1198be997d2 0x2fb63b1876917c6 0x2f963b4801117c9) (w 0x2fbe32c84850c3d 0x4441814bf18cba 0x34008878497e7 0x22f25fac803000e))) (q (q (w 0x16ca45ec5e9134e 0x2fde2e385cb0842 0x84c16d82f50681 0x2fee282853497f3) (w 0x17aa5fec6090589 0x84c13d4bff81d2 0x16945f78b029803 0x300e1e2853a97df)) (q (w 0x2e6a4bdc97b0c3d 0x16942c14c058b56 0xd8a604c237180f 0xb6c1af4c0b8466) (w 0x18764bd861c981b 0x25ee26b84d90ea5 0x303e3a884ab0e1d 0x1cfa608c457113d)))) (q (q (q (w 0x171a609c7e909b2 0xffc2194c158b3a 0x30661ff8434982f 0xc0a60dc3c50871) (w 0x17d43844c1d83ea 0x108c0444c1f8e1a 0x4ea211c0bd018a 0x22624a2c143128a)) (q (w 0x10942d84899856e 0x308e1208b7e9843 0x29da612c2410b0d 0x25ec4964a778be6) (w 0x309e19c8396925b 0x1db25ffcbff1701 0x308432d4c298b16 0x7e413f4c218cb2))) (q (q (w 0x7ac5ba4c2b9772 0x8fc0d58be5185b 0x6a2617c7630466 0x9f413d80a50146) (w 0x1142617c763185e 0x30c621083ef0b86 0x30ce016803304fd 0x30d626b865d0ee9)) (q (w 0xbf461bcc33173d 0x107c2754c398602 0x232461dc48515a6 0x2fb261ec2610cba) (w 0x2f4261fc1c7039a 0xfcc51a4c41846e 0x190a621c63f0c82 0x188424083b9146a))))))) (q (q (q (q (q (q (w 0x6c01e4c459886 0x19d40df401b87c6 0x2bc05882550036 0x11541db84568037) (w 0x2be5148764807b 0x1dd424e860908cd 0x1401683b9015e 0x84c13f806b014e)) (q (w 0x1bac14487591802 0x232c3ae42558c76 0x2f942d5877517da 0x108422983e504aa) (w 0xf421d86390b8e 0xb8c37582890eb2 0xffc0a384ce84ab 0x127422c873b07c7))) (q (q (w 0x1ac12580a7005a 0x2f94600821304fe 0x1d6432a85ab0eda 0x1bac14486c7182a) (w 0xb8c1dc861f0c46 0xef422944558c4a 0x2be057877488af 0x30f413d46758876)) (q (w 0xd042b48be503ee 0x114c2d485c70436 0x1cee3b48763007a 0x1cec1f683ef08a9) (w 0xf41c782890eb2 0x189417186eb070a 0x107c32e44558cea 0x11541f284530b52)))) (q (q (q (w 0x1dd222ac03d0cea 0x9541c7467589ae 0xd8212ac4550ee6 0x115616f89dd00de) (w 0x92a39dc26104f5 0x3004623c27f00d6 0x1422624c213038e 0x12c09e4c4b8bc2)) (q (w 0x196461d865c989b 0x313e2a785c69877 0x197426889f30ec9 0x22c13e4c518b56) (w 0x315626c84f698a7 0x97262bc6170cb1 0x14942b88259081e 0x12a41c7838b09ee))) (q (q (w 0xcd43af871109ea 0x190448b83050666 0x1d9c3b087551712 0x18f429e876d0592) (w 0x11fc510876b0a0e 0x13443b184eb08d2 0x2b4c39a876502d6 0x1da43b185cb0ab6)) (q (w 0x162458a84250c2e 0x2d0a12ecc570b3a 0x9743b487630b86 0x97630b8b1518ae) (w 0x26ac32a89f30b99 0x141e3b284d10aba 0x21fc2ae8b410b99 0x141e28387630ed2))))) (q (q (q (q (w 0x1da43b18b410cad 0x1da43b18b408b87 0x141c62cc65d1687 0x316e24983008a0f) (w 0x16a41e1844f04a9 0xce43af85c70b96 0x26ac3218615060a 0x9745f2855d0a0e)) (q (w 0x176212ac7690ec6 0x1d6c3b582a5122e 0x142c109832d0a6a 0x15743b18b070c86) (w 0x1d7430487710be6 0x18f212ec9ab04aa 0x1e5c39a45078c2e 0xccc3af865b15a6))) (q (q (w 0x185c3b48763060a 0x185c28386410ab6 0x9543ae825d17ca 0x97631b85c284ab) (w 0x97423f8ac10785 0x1da43b1855b0c6e 0x2d0c2e2425d84aa 0x9543b1876910fe)) (q (w 0x13e43b2425d84ba 0x316412a4507893e 0x17bc3b8425584ba 0x170e48b876a84bb) (w 0x13d22f7c3ff0999 0x113c1e14ac189a2 0x31661f9856a9687 0x223262ec2290ae5)))) (q (q (q (w 0x1d9262fc3f307ce 0x2c1084c6190f6 0x318e0f881ed0586 0x17c430689fd17ca) (w 0x319628287630bce 0x14d2633c17f0e69 0x27f45f2855318c6 0x2a642c38a8d04c2)) (q (w 0x28fa631c5050ec6 0x258c203865d077a 0x14143b4876301d6 0x1ac2634c0730afa) (w 0x31a60398c6907a2 0xf44635c4650d61 0x1cc63485f118db 0x13746334c698a0a))) (q (q (w 0x1dd42f984890c9a 0x1c42308a810bce 0xf0c40b840700ce 0x160c5e38589079a) (w 0x14143b4876318d2 0x179c3098c6298cf 0xef44d384611502 0x22f417f4c638a0a)) (q (w 0x15ac57882b318d3 0x86c1804c6f8392 0x17a416181f10a6a 0x1264637862317ca) (w 0xf0c2cf85a3147e 0x2c121824518c6 0x9843b487630006 0x141463385871532)))))) (q (q (q (q (q (w 0x318c5828a3e8933 0x1da43b183d118da 0x12646338a990a0a 0x2f5e5eb82768933) (w 0x10dc22285cb0edd 0x318e06086eb1792 0x319224cc3cd0931 0x2f942ab8535006e)) (q (w 0x12642828a9904c2 0x1dbc1e28c6098cb 0xfec20b841b0ef2 0x1d8c1e18bc718ca) (w 0x1264306860b0ed2 0x106e63683cd0a0a 0x141420d8c6d0bcd 0x31862828bc48837))) (q (q (w 0x319628284950bcd 0x155438b82f50c85 0x319430583c307ce 0x28945f2823d178e) (w 0x106c3b487630566 0x27c2512c5050932 0xf9c2aa8a1f17da 0xb0c4fe8bc70786)) (q (w 0x1da43b1860b0c1a 0x106c00580030a0a 0x289452c8a250932 0x318a4f8c4990a0a) (w 0x2f944978759042a 0x2896130824300ca 0x1da43b18bc7175d 0x2ebe28289f1134e)))) (q (q (q (w 0x2a644ab83c51449 0x2f942ab853500e6 0x318420d8baf047a 0x12644f885e90c1a) (w 0x24ac50f4a258a0a 0x2f94512859f0786 0x2ebc039823d1532 0x27c42f489a70c1a)) (q (w 0x1da43b184990836 0x15441e1441b8a0a 0xedc54644998b3e 0x27c630884990ad6) (w 0xacc2f489a70c1a 0x8f454c8bab17ca 0x1d8c00180730486 0x141429d82170ed2))) (q (q (w 0x1ac2512c41b111a 0x17a412380eb03f2 0x2ebe3068b890bce 0xadc35881f9048d) (w 0x2fb62f385e901d6 0x2ebc5f6861313e1 0x1d8c130857d17ca 0x141429d82170ed2)) (q (w 0x27c6512841b111a 0x7ec3ad83130c61 0x10745eb4c638ee6 0x1d8c2a883c3082e) (w 0x5043884bd78ed2 0xa45eb8b3318c6 0x14f43ac8bab1772 0x2a6411081d5111a))))) (q (q (q (q (w 0xbfc17285f313e2 0x1da43098a3f01ca 0xb7c17187630c22 0x28940e68baf17da) (w 0x396282841b0a76 0x28fc07281f918d5 0x2ebc5f686130c22 0x141429d8769039a)) (q (w 0x1ac2072ca250836 0x2ebe07587398e72 0x26543b28c350991 0x17a44d386230aaa) (w 0x1da43b18459175e 0x27c454c83fb144a 0x3945f286450476 0x2234282853b042e))) (q (q (w 0xafc5d54baf8836 0x1ce629d8739000a 0x1ce45ebc4650be1 0x2f9411d8a25046e) (w 0x141429d821701ca 0x17225f6c41b111a 0xa341384c3598a2 0x1ac45dc80c10dd6)) (q (w 0x15ac5f683ef07ee 0x1dd43048c350ede 0x1ce42f485f1175e 0x97c11b823b0eb2) (w 0x28944f880e517ca 0x14ec10b81d50442 0x39620d888d0a0a 0x504388831305d9)))) (q (q (q (w 0x7541338bab0066 0x1baa4f8c75b0a76 0x19c2dd84450182 0x1d640fc86b112ae) (w 0xacc16d82dd13e2 0xfdc30885e90536 0x15ac5998be507de 0x16742d287730ede)) (q (w 0x85c29e876918c2 0x161c20d888d0a76 0x141407285830b12 0x7dc61f82c293e3) (w 0xa3413a4a25839a 0x255c06086eb1792 0x106c29d81d50e72 0x16f239cc7590a0a))) (q (q (w 0x2ee406086eb051a 0x1d6439c82bd1756 0xfdc31185e9144a 0x14f42b583b907de) (w 0x106c446853b042e 0x98c0e6876f0b12 0x160c4f88bc70b6a 0x2f4a2dec50501ca)) (q (w 0x1da43b185bd0aaa 0x3945e3841b111a 0x184c50245bd8a0a 0x16f45e8849917ca) (w 0x14ec10b87690ec6 0x3942c1841b111a 0xae44d345bd8a0a 0x1d8c5e8849917ca)))))))) (q (q (q (q (q (q (q (w 0x223429d82170ed2 0x141407285830836 0x182c5a747398b7a 0x15541e149f18772) (w 0x2f942d289f1147e 0x1d8c07582b90bce 0x223429d82170ed2 0x3945e385830836)) (q (w 0xae639c85bd0a0a 0x16f65f285a50c45 0x16f40e686110b69 0x17a44d383c30aaa) (w 0x160c5e387390572 0x223429d821701ca 0x1da43b185050836 0xae6321877281cb))) (q (q (w 0x1c4220dc14d0999 0x3ac16345bd8956 0x17c239cc2df0bc6 0xffc43449f188b2) (w 0x289616f82fc940b 0x9ea5a7c3f70181 0x38c1634baf80d6 0x12725e9c30105fa)) (q (w 0x43c0a14bed87a6 0x2ebc13f4c3f8086 0xce41998be4975f 0x1dac072877098c7) (w 0x18fc240812498cb 0x9fa092c64317ee 0x15745fb4c67842e 0x1b940f68be298d7)))) (q (q (q (w 0x8fc5cf4c6d8a2a 0x2225cfc36106c6 0x2543384c6f80ce 0x186c1e14c718a82) (w 0x31ce1b6838c8c37 0x28d2285c3a90a15 0xe944c64a358a2e 0x26561d38994931b)) (q (w 0x30123c9c0110f25 0x45460e4c05839e 0x2e461c28b90983b 0x12625f7c1cd17dd) (w 0x247c51f44998a32 0x1aee1cf86ba947f 0x180a34cc3c10d31 0x68c5ee46038a26))) (q (q (w 0x310e4938c4297bb 0x276a635c1c718d5 0x12c458f49db839e 0x2a762888a9c963f) (w 0x7625a6c5111699 0x143c2a141d98342 0x2a400180aa8a87 0x160c03984068153)) (q (w 0x74c3c940ab8b02 0x2ffe1608bfe8f27 0xe525cdc1cf1735 0x9842d84c758326) (w 0x2f863f68be098ef 0x31e64d386230bd1 0x1ebe3ae89e90f5d 0x149263dc1f515e5))))) (q (q (q (q (w 0x14bc5c34c7d89fa 0xc7c1c84c7f806e 0x320e221870c9903 0x92a642c4430dd1) (w 0x321e13d8baf04c2 0x2f8a644c4430dd5 0x16ca645c325063e 0x4c3c245b3876e)) (q (w 0x75413f4c8d801e 0x101a648c08b191f 0x14640554c93882e 0x145464bc3bf192b) (w 0xc9418f8a749933 0xb1c00282009937 0x145c28c85c6993b 0x328605c80a6993f))) (q (q (w 0x328e0fb81e91249 0x32965d780a704fd 0x310a2d9c5b30ad1 0x8d40e14ca783ee) (w 0x323415982bf17ea 0x329e6538300991b 0x15aa654c06f151d 0x6aa655c5350e2e)) (q (w 0x97c0614cad8226 0x218429f8874995f 0x32ce2a7863e9963 0x1bf265ac1f50351) (w 0xb7c17f4cb7888a 0x4443884cb98c7e 0x160c5e385b49977 0x217429f8870997b)))) (q (q (q (w 0x33060088ba6997f 0x1c00680110dc1 0x133a662c8531987 0x16ac61a4cc787fe) (w 0x33260708162986b 0xd8a665c3f700a5 0x3841b04ccd80d2 0x1e8e3d18360999f)) (q (w 0x171a668c11105fd 0xaf445e4cd38af6 0x335e2d5865c99ab 0x33662d5861d0f71) (w 0x322a66dc26106bd 0x17d442b4c8b8a2a 0x2f7a42bc853109e 0x44370882f0bea))) (q (q (w 0x215e42b8007001a 0x1c0068011035d 0xabc3c94cdd8a2a 0x338600881a899bf) (w 0x1dc2341c6830d49 0xce41c846a59286 0xd8c038816299c7 0x14fc3184ce5971e)) (q (w 0x33a61208be899cf 0xea41d283b315bd 0x33ae07e867095bf 0xd7a676c0a50501) (w 0x44c17f4cef857a 0x2bb401982fe99e3 0x18ec24e4cf3857a 0xf4c074849c99eb)))))) (q (q (q (q (q (w 0xb8c63b865899ef 0x86c2b58345076e 0x2fc459b861e99f3 0xf4429c4b379842) (w 0xb8c59b4cfb8dca 0x170e2e185d8966f 0x33f61f783ed0c85 0x33fe15e82af0c41)) (q (w 0x1d92680c2bb19e1 0xa343754d0389c6 0x16ce2d98bf69a0b 0x337a683c1f705f9) (w 0x342617f830103e2 0x1942685c49b0a75 0x1db253bc4cb14ee 0x2d2c3214d0d81ca))) (q (q (w 0xbba688c63f1a1f 0x32841ca4d13854a 0x10842d085ab1732 0x45c2e5800b0b8e) (w 0xcc66e833f03fa 0x14e4171821305f2 0x126c3218a210a66 0x337217cc54f0926)) (q (w 0x33725cccc0d1802 0x1902650c323065a 0x4438a4d15867e 0x1c9c0038727001a) (w 0x3400386e29a2f 0xc02423c8470022 0x22c268cc32b03d2 0x1c0d54d1b8122)))) (q (q (q (w 0x337463c4d1d8022 0x172c2d484529a3f 0x77c2924d218b8e 0x349627e8c5c9a47) (w 0xd52693c54f15e1 0x182431f4d298452 0x34b61ff89ce9a57 0x2f845f18c5d1509)) (q (w 0x153c35a84fd06be 0x211c0e981ab0b12 0x4400386c30b3a 0x14643c988fd001a) (w 0xccc19c85ab19ba 0x9ec53a4a858722 0x3400381ab0352 0x14642d5801103a6))) (q (q (w 0x31761c883390666 0x1ad4692835f17c1 0x2a1462e826715e2 0x211c47e86c30356) (w 0x343c98011000e 0x16742d58cdd03a6 0xca419985190b12 0x2eca542c3910672)) (q (w 0x2f7c1af8be103be 0x6b40d586b511fa 0x33741948b2f060a 0xe44199833903a6) (w 0x3174475800698bb 0x2a141c883390666 0x3174475800c98bb 0xe441998339150a))))) (q (q (q (q (w 0x3174475801098bb 0xe4419c8333150a 0x337419482671a4e 0x23ae1c883330672) (w 0x23ac53a8c9f17c5 0x23ae1c883390666 0x70c53ac203175d 0x171c31c87b898bb)) (q (w 0x23ae54288eb0722 0x2a163f48a030e35 0x349641d8a030e5d 0x3400880070f19) (w 0x5ec03180869a5f 0x55c39a4d318302 0x52c39f4d33829a 0x77c07f87289a6b))) (q (q (w 0x34e660c87d89a6f 0x34ba69dc00d0029 0x77c1384d2f9066 0x2f7e0088bde9a7b) (w 0x1fbc3ae808f179d 0x77c42f4d3f8dea 0x4c0b44d418fbe 0x17cc4cf4d43801e)) (q (w 0x267e318869f0a4a 0x301a6a2c2b70a3d 0xa2c1c64c078476 0x3526186838a9a8f) (w 0x6aa6a5c4290b69 0x6a26a6c10b021e 0xbfc0198455199e 0x353e16f82e305fa)))) (q (q (q (w 0x1fa26a8c9bf0e8d 0x145c31e4d539162 0x21e44044d558a36 0x2c16148799302) (w 0xd7c17a827a9303 0xe9c1da8a3e9aaf 0xaf42f54d598752 0x264e0e689929ab7)) (q (w 0x1cea222c445130d 0x7ac13f4d5d83ee 0x55c04781889abf 0x27061bc89c09ac3) (w 0x22e252ac44714a9 0x358e5d7827f014a 0x15026b2ca5b0dbd 0x27fa26fc4e109be))) (q (q (w 0x17fc35744e1894e 0x35a62e78bd29acf 0x79215ac2b506c1 0x189c27941e58042) (w 0xc4418486728c4f 0x35ae11f835e8613 0xf0a6b6c0d50d75 0x10542cc4d6f8e2e)) (q (w 0x35c6121827c8b33 0x28c4904d7392ae 0x35d618485409243 0x137c566cacd09e9) (w 0x2d941c584e10ce6 0x2b36566838a89bf 0x2b826bbc1530cc1 0x9845fb4ae18d02))))))) (q (q (q (q (q (q (w 0xa5c5e54d79989e 0x35ee22184f69797 0x27326bec08b04fd 0x311c5c64d7f8662) (w 0x183419986409b03 0x361608186609b07 0x361e1ba814906ad 0x132a6c4c2db0721)) (q (w 0x1b1c5694d8b8d76 0x363e2d58d8d8cba 0x36461fb83f10b95 0x181a5c3c02f170d) (w 0x182432d460788de 0x36562c489ec9b27 0x365e10d8c151891 0x9dc29482290a05))) (q (q (w 0x19dc082801d0046 0xa741518b690d0e 0x77c17682f11766 0x24ac21283c2820b) (w 0xba40c5429d8b92 0xc440eb82ec8547 0x9dc175818c85d3 0x53e0a78d7685d7)) (q (w 0x4046c246778cd6 0x361625384f29aef 0xf0a6ccc4d70ca1 0x181c2ee4d9b8b52) (w 0x3ac16146078bb2 0x367e2ce85c89b3b 0x35be282860f1add 0x19aa14ec47f0539)))) (q (q (q (w 0x29da6d0c2231aee 0x137a6d1c4d702ae 0x59c6d14da58506 0x16b457c4da382ae) (w 0x2d0a57cc5c90b96 0x369e57c8b43889a 0x2e9417e8baf186d 0xb7c6224c3783ee)) (q (w 0xb8c32c4c459886 0x30e65d78c389b53 0x34ac6c983f315a5 0xfcc3204dab91e2) (w 0x2c4e58986170ace 0x147a511c21b1445 0x36b6282851f8566 0x17026d7c44f12e9))) (q (q (w 0x168c6b74db18882 0x18d423986049adf 0x1b5c2cd46058c62 0x154422785ca8b37) (w 0x2b566d78ad48daf 0xcbc2aa84bd0c85 0x36be1e38522897b 0x22c26d9c21b0b8d)) (q (w 0x157c1e14db58142 0x25b61ff896c9b6f 0x171a6dcc1e917a5 0x17d43a94125824a) (w 0x26c44074dbb8e9e 0xab640a82ac9b7b 0x50240ac4d710e9 0xa244ac4dbf8052))))) (q (q (q (q (w 0x370e5b581be9b83 0xc0411081d504dd 0x62c0a380f906c6 0x7d461c426f8312) (w 0x8fc5344dc58012 0x340d4830294d3 0x337c0e98011000e 0x372612f817e9b8f)) (q (w 0x2dc435784130ca5 0x19bc5b84dcb860e 0x373e13083629b9b 0x37463ff88e5137d) (w 0x374e597855d0fb5 0x9b46eac27f0075 0xab26ebc08b03aa 0x172a069c1a501a6))) (q (q (w 0xa4c1c74dd98aba 0x37241b14ddb8616 0xe0e34183829b93 0x19040a0860b1235) (w 0x37762828bc68d07 0x4926efc5a70b09 0xc1c3354de18aba 0x33b61208cec9bc7)) (q (w 0x13da51bca3715e9 0x8ec6ef4af5925a 0x15be2b785d89bcb 0x379e22184410e0d) (w 0x32691c5031a45 0x85c1804de988aa 0x37b62ab85389bd7 0x33fa6f7c17306c1)))) (q (q (q (w 0x110c27c4df1890a 0x37d6119827c9be7 0x9f25a7ccfd169d 0x2d5c38c4df78146) (w 0x261438e4b57928e 0x8ec5e84947928e 0x37e60f4827e930b 0x34760e9800d1a39)) (q (w 0x5cc58a8d930589 0xcd43204dfb82be 0x21a6ffc6171bfb 0x3b4124817f0b46) (w 0x197416282610016 0x38c0a04e019b26 0x23c430a82c51236 0x37fc024833d1356))) (q (q (w 0x380e6aa8dff0f26 0x3816024833d0281 0x58a703c9ab19b9 0x1722704c011001a) (w 0x2adc1e14e0b8b56 0x156c707cad31c1b 0x384632086430c2a 0x254709cd7711cd)) (q (w 0x1334548846b081e 0x13dc27a83dd0996 0x2560a584d9030e 0x11ac207809b18e1) (w 0x132c2668a9108ba 0x136427b84f507ba 0x199433c409b8296 0xc144994c71820e)))))) (q (q (q (q (q (w 0x1c1270ac28904de 0x26a70bc7070b3a 0x1d2c422881d0f32 0x375c0c54e1990ca) (w 0xc846e34e1b92b2 0x353c32c4e1d8656 0x387670e82fe9a9f 0x63c37e808f1c29)) (q (w 0x38041b04e1f8076 0x7341308b169c03 0x1e8e3d1835e962f 0x160a5efc84f17bd) (w 0x2bf2710ccdd1a3a 0x297c32e4e238b46 0x1c2c18786f29c4b 0x25ae4b584f49c4f))) (q (q (w 0x157c2e54e298c66 0x1cc2be84089c57 0x15f61458a0c8813 0x34506c1a905f9) (w 0x373c5f84e2d800e 0x23b41b08793057a 0xf0427588da9c5f 0x71c7174e31877e)) (q (w 0x38d626b879a9c67 0x38de0c487750eda 0x1d9271cca29101d 0x8ec71b8e3b8312) (w 0x11ec31085e306be 0x144015849d08b2 0x71c0e6814107ee 0x12e432088d11792)))) (q (q (q (w 0x43c0c286b08057 0x57c0b8802b01f2 0x51c0cd8bc902c2 0x12c6d385668057) (w 0x58c341860b001e 0x7341af8b8f058a 0x19040c781cf038e 0x12745a783d28097)) (q (w 0x58c00287a7015a 0x63c025806f04be 0x10e2025c8d10972 0x218c050818587fe) (w 0x12741e28ad90ede 0x2e3c16285e30d07 0x12e432081cd06be 0x58c3d386829c6f))) (q (q (w 0x12c2a78e3700de 0xec46884b9031e 0x369c5a785668097 0xb142f0860b1756) (w 0x19040e781c7039a 0x3c03c806911ea 0x43c085849b02c6 0x234425c818f0096)) (q (w 0xb142f085868097 0x1a0e1af8b8f19ca 0x1e9e0e6818f0476 0x1d943a389d5106d) (w 0x19043d3804b169f 0xac0c7892d0972 0x21e4139402b8076 0x1c323d3c03b0097))))) (q (q (q (q (w 0x28c424e4e3789ae 0x18842f18d4d1463 0x10ec22983bd0766 0x2f243d3855b0b92) (w 0x190425c803b0442 0x8e413084b911a2 0xac0e6836306c2 0x1e9e0508a908c43)) (q (w 0x38fe3b78e3d8e9a 0x122448d4e4195b2 0x391654887409c87 0x3902723c75f17b6) (w 0x39260c7803b15b6 0x392e3b287a70e8d 0x63c01d892d1c92 0xae01586211b9e))) (q (q (w 0x2be2310cde709ed 0x2704004854108d2 0x5421d843f087a 0x1be437686ff0e1a) (w 0x24cc1c584f7050a 0x1d7a724c1cf071e 0x57c3108e490312 0xec5e4814702c2)) (q (w 0x172420f84529c93 0x5fc3108e4d8d8e 0x39246e7836304be 0x37260a38dc89c93) (w 0x134433a8e4f8312 0x392601d8bc91c92 0x39243ff89330df9 0xac09683050076)))) (q (q (q (w 0xdfc4374e498336 0x1a40b14e518e9a 0x2e3c72ac0c11ca7 0x39442e4826104c6) (w 0xe2c45584f70876 0x1cd41bf8a369caf 0x2543e54e598eea 0x1e0c3fd875f0e82)) (q (w 0x395e72b8e5b9002 0x22ac27b8a4d1ca1 0x52c3a64e5d8716 0x395c6e78e5c9cbf) (w 0xec4968e470076 0x35466a887fe9caf 0x39240c78e57107e 0xae0158305026a))) (q (q (w 0x4d66f38a2910dd 0x2bae27b843b15d5 0x4d42ae87ab0be6 0x6240a3859115b2) (w 0x39266bd86ea826b 0x4d601d8bc9026a 0x395e5aa8a7d06c5 0x4d471b86750512)) (q (w 0x234425c86411792 0x135c6bd41358076 0x398e40786f71cc3 0x34741af4135826a) (w 0xcf4733c7931ccb 0x12e46aa8135066a 0xa8c13a41358056 0x1bf4151c2891266)))))))))) (q (q (w 0x39a63b287ff0fa2 0x4d601d8bc9026a 0x58c002810b19ed 0x39ae3c9836099ef) (w 0x153c6f48cf70b22 0x1904720855d0ab6 0x164625c8d5511a2 0xcf467bce091cd5)) (w 0x12e46aa8591066a 0x4d40c78e4b125a 0x15c03b0056 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1115158413742489773173568690765328274136637454),(21,623997042516494666717306560665),(26,8523413676186859257991),(29,1425454),(30,16107839632),(37,72542633510307558104317966),(38,7822338328240803946633),(74,247617326743419651287282868253),(77,284756435760093442672030900253),(84,11678122127),(85,129758144512204),(87,16912089118),(105,282270278373146871828672757766),(114,133606435250206),(130,140212951839876676484306725434290480594968),(146,623997044324478273214184095916),(147,2080555025),(167,117570471193471488694116358),(178,12483526811),(179,98410317701146),(194,7181221902),(207,80273610948643),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(236,2089335797133173826439968242941962),(240,139104597213340),(242,10847144907794660253719),(243,10847144912192706764806),(254,819750800968704134),(255,1035927981531660455),(256,1035923583082487942),(257,1035927981128999046),(264,8670987639222433071242),(274,2170465435547780508135207559380998),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(294,1053944579064422538),(298,1139547611097038878),(302,9003029036946714148894),(311,56524071292988162274746382),(323,544997684566941737),(334,8892357585753643548866),(337,2398324453402350854158),(340,11289668611578937106450),(341,20106885878549323872915251850792763410),(342,2312358120432819174024336059219974),(346,102816485163155),(348,1044953873154768926),(353,837769598330101906),(354,1089971177462849682),(355,1089973376486105234),(359,112434676557185976996888658),(372,544965794837422121),(373,16624611799288943837659150),(380,1121528813869793431),(388,123617129618052973334986786),(417,1116998273120780440),(419,1116994424628682904),(425,34760307036575336273035270),(449,2515266397298923014271456770277404),(452,20771641885506027784754795814830178338),(460,106115221397649),(471,127558852616358),(485,1468229558448218118),(489,126457260597382),(497,10402750546),(515,13691871370),(516,15906463915),(517,15705137290),(525,50582501416989),(529,51989713904173907562283144),(546,563012083009323025),(548,129758144053347),(549,62128917250065),(554,134702725243019),(555,117112015749264),(559,1522279351851835410),(563,133055135768722),(571,133055471313042),(583,977397129965658290),(588,72846525446946367144100034),(599,14563647585),(606,1121523314298642585),(623,20771641853318679109707977365339308066),(624,8120967241),(630,16913244316),(631,133603213631642),(639,194620672491619),(640,194621209362531),(641,194621209395299),(643,14563278878),(644,16242229475),(645,16242262243),(655,1139544311555612853),(672,15052993570294320398402),(673,2454431560583041301546289728946210),(675,122407429021691294629068866),(677,13282160193960348811304),(678,1121529912375042229),(689,1117024664621465800),(690,1117024664621465768),(691,1080992019110232232),(692,1117020816129196200),(693,1117024664621220008),(695,4280162598988328353835),(702,508966138030858287),(713,136904701657289),(715,13429734148749316948012),(716,2515288693821595332952751874785324),(717,2515296122368525333366585419956258),(728,1080994218401956012),(729,623996742093045890855977975976),(730,1135039063399170220),(734,684613670324084766),(737,73148646198803254827434014),(759,7181402138),(765,563013182588420181),(769,297140974714950986839901093940),(770,112434676561689027270869044),(771,112434676557185976996626482),(781,76473598022154291630325941),(782,1117027414004564148),(783,1117027414004367540),(784,131951059804252),(785,1135043461982617780),(787,37783396461469490047844432),(816,14351864145614343323654),(817,563016481592983602),(818,14499438098204019736582),(819,297135835857880420980431011864),(820,14647012050793696149510),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,138544975421470),(827,16616688732437931716369072554770653190),(831,2271877479334687806636249575604240),(832,14647165183078376472610),(833,74055377263383878397411484),(834,14832771169),(835,3187043),(836,102816082608267),(837,3186983),(839,3186987),(842,3350827),(844,9335174029561080512725),(847,544971292731129894),(848,14757656497436332810258),(850,1135043461780512798),(851,80273610948709),(852,2028448957264014187361744988487686),(853,3187015),(854,14647165200672710262850),(855,14942313105852063088706),(856,80273610948638),(857,544997684231815238),(858,1035908187906162790),(859,20605488388510002600252167781001789506),(861,34458075586179676921987090),(862,1099011914908655708),(864,563012083009781857),(865,1089951383434608754),(866,1080944184179867760),(867,16175169737),(870,14160723994),(871,16711688375),(873,139103993299149),(874,4612231017211802509404),(875,132506654941329),(876,702641815480746012),(877,168800160858396484364908356664655144878146),(880,1116972981198831736),(881,1053922586415644778),(882,15705358563),(887,136355885244595),(888,534854176828931903333271257224),(906,684627416971264024),(907,127008761258150),(924,134704335896755),(925,130303873360038),(930,623996742093032377856596476104),(939,68723436568605),(955,129205167079597),(956,1121528814205984976),(958,819735405792378934),(960,837749804301860922),(962,864771402066083904),(963,837771247530205330),(964,1035923583082487945),(966,80273610948704),(969,1026919683100868776),(971,35738087784477),(973,7181402194),(975,132505983910093),(977,1053945129088696492),(979,3154370589),(981,1135006073687965820),(982,65288783422205408773849233),(983,102266258800666),(986,9039931532844889342146),(988,139104597450925),(989,139104597450987),(991,9187564044322335940742),(995,139104597401773),(1034,1135043453593067613),(1035,133605831188693),(1047,1134987379708313724),(1059,1053941280395296874),(1067,76171477310752275358351477),(1083,783705507583754289),(1084,8855301942176215605295),(1085,62128917135430),(1086,6980165699),(1087,1026942225639678146),(1088,1117019159009239136),(1089,1117019161626460249),(1090,69518842983037269615321177),(1091,1117024659184681049),(1092,3959676950),(1093,12550815771),(1094,1094503917638443206),(1095,1026940025743884441),(1096,544999334170386520),(1097,2028448957264014187371642338213922),(1098,824256599686439062),(1099,100617260703894),(1100,1094503914618134703),(1101,15839617219),(1102,74962256293719262832951494),(1103,4787213233618450788608549353701516),(1104,133605830647955),(1105,12550619179),(1106,12549709851),(1107,828762948495417479),(1108,76473524293741835720483018),(1109,62126769504303),(1110,1080949679992873053),(1111,828762948696744083),(1112,3959676942),(1113,6862972480582209224718),(1114,4464621021529240969264),(1115,4464621025927287545904),(1116,8965991420966902775942),(1117,562985691509096496),(1118,9298276039463032791218),(1119,905332938186752167),(1120,1085495068981780614),(1121,1062978716421144715),(1122,30238650343438),(1123,837771247731761298),(1124,139104596893867),(1125,68723839295544),(1126,1094503914618151085),(1127,1044962122311065775),(1128,136904768422041),(1129,1139547611231568050),(1130,1139543212648317130),(1131,9334921798841869369497),(1132,127005875364010),(1133,16980418780),(1134,96218878427275),(1135,1040432131183337622),(1136,136905573728409),(1137,9187573042176412975271),(1138,1116998272918749241),(1139,14315123807345938333762),(1140,7121285487298574753916),(1141,139104932995265),(1142,2072805),(1143,58639802166859630468505734),(1144,1139547611231617208),(1145,16309330098),(1146,12550815883),(1147,6899852479376994861102),(1148,129205167055014),(1149,1062978718233223343),(1150,1139547611231699122),(1151,1094504467595583658),(1152,127005875363982),(1153,9298280537558256320614),(1154,1139547611231748312),(1155,139104395854029),(1156,1085494517078286505),(1157,1044962120432017583),(1158,1134992872366907451),(1159,68723839205405),(1160,9150666030030670061632),(1161,15503745190),(1162,783706608773414958),(1163,1089999759597133854),(1164,1053905541636317280),(1165,116560246309013),(1166,85768349671451),(1167,16309330130),(1168,102816082436235),(1169,132505111175335),(1170,9150670557827942875304),(1171,16711983288),(1172,842274297670213779),(1173,16175014089),(1174,16912711773),(1175,1135039063399211180),(1176,563008781253206045),(1177,35737886384145),(1178,770203506942501000),(1179,9298244509315087302825),(1180,1090000866155315312),(1181,102816753819802),(1182,16616688732438838669006218255830958086),(1183,2028404384168011861222355525255174),(1184,544999333096259609),(1185,1135043453391888414),(1186,455616342022563348727372857480),(1187,1116998270905163831),(1188,623996742240588306150480822446),(1189,463901001343385614),(1190,130300517253180),(1191,544999333096251417),(1192,129207784136843),(1193,132506923434157),(1194,132506990510224),(1195,129207784038539),(1196,66524816007216),(1197,1139543212648317098),(1198,134705007132828),(1199,129205167054990),(1200,16980344949),(1201,8966180598543021744322),(1202,864757652734271518),(1203,1116999922856960055),(1204,1117027414004408500),(1205,139096073445464),(1206,59380809031727),(1207,16980476021),(1208,12953510057),(1209,16980344941),(1210,1085497268072218825),(1211,463901551636135983),(1212,75264192600716640590872729),(1213,138548934877277),(1214,1044949475645063232),(1215,1080959577744744497),(1216,837769598330101899),(1217,563012083009683516),(1218,1085496717980688557),(1219,563012083009585200),(1220,69519986937908557633470598),(1221,7084252354570109820987),(1222,1026942225639629000),(1223,70125667395848190443806784),(1224,1103501219409182857),(1225,1116998273120706712),(1226,1026942225236975816),(1227,76473745596115677668245698),(1228,7084382990303103352984),(1229,75264635363109006095352008),(1230,8486326530506415587462),(1231,601675432936124829964601581606),(1232,1094477526070509718),(1233,8966176068551893532811),(1234,76473450479740094625972418),(1235,133605831123122),(1236,136905573867689),(1237,136905573990569),(1238,1040432130579177622),(1239,995408227322675336),(1240,8389402712),(1241,1094498968359362743),(1242,828762948898046099),(1243,563016481593032760),(1244,68725986967626),(1245,30226244881179669325561862),(1246,1099011915513651410),(1247,68723839270941),(1248,123617277192009961460531234),(1249,134698295427160),(1250,62128917135374),(1251,563012083009732682),(1252,109412682498185),(1253,136905372786896),(1254,106115221397657),(1255,50582501416991),(1256,16174096465),(1257,8892267458776856535065),(1258,58830046355485),(1259,7181451306),(1260,571997214079711165617330774162),(1261,8892375597952794116269),(1262,134702725243050),(1263,2080587793),(1264,32437673631766),(1265,4464621029226963206169),(1266,62871522074282909435568268),(1267,68725986902042),(1268,3154370586),(1269,1099011914909311159),(1270,62129655578721),(1271,68727262249057),(1272,133605830836307),(1273,14026547292),(1274,9187577559523492823249),(1275,1085494518957400233),(1276,2080612374),(1277,6510280733),(1278,73450914385104509913620614),(1279,6510280777),(1280,1139547611231781084),(1281,66526963793945),(1282,138554169589835),(1283,68726724976669),(1284,109413756493959),(1285,1121523865061089449),(1286,58639691477385238230941830),(1287,134698563895388),(1288,118761349890119),(1289,563016481593065532),(1290,133605831155925),(1291,8486331036855090659496),(1292,32438948806687),(1293,950360688727310483),(1294,1121523865060974759),(1295,1121523315976634537),(1296,1121530463808970968),(1297,1040455771153162409),(1298,1103483076057931942),(1299,136902150955161),(1300,8389402704),(1301,9187573024583421583511),(1302,14563418204),(1303,14832836705),(1304,972892978299928590),(1305,62870046267194771252543623),(1306,1080992019110232231),(1307,9187041551993266511932),(1308,1121529911972389045),(1309,62128917282904),(1310,134156726853715),(1311,9298276039463033012434),(1312,132506990518417),(1313,8389533793),(1314,1139544312227061939),(1315,139104933011692),(1316,43985431420945),(1317,53331280257041),(1318,16175169617),(1319,50583038287901),(1320,127558852821209),(1321,132506990731433),(1322,563012082808397901),(1323,121509726724252),(1324,9187577560622870315190),(1325,123616834470152191827386402),(1326,118761350283287),(1327,14831853648),(1328,15637946537),(1329,35737819283481),(1330,101167352135815),(1331,1121530462130938039),(1332,102816082534539),(1333,9187573055923462799573),(1334,68726657638429),(1335,563016481593196636),(1336,76171477315273469722001586),(1337,123616539322239865447612450),(1338,8486322025257118032006),(1339,8965919329282165276698),(1340,41210997066852412905024768521708699798),(1341,62127373279249),(1342,10402127886),(1343,30238650351641),(1344,139104530219221),(1345,1121523315305275561),(1346,837753101695549498),(1347,544999334170198057),(1348,129207783759947),(1349,9298240006267967611082),(1350,76171292834334579537576138),(1351,873794546387083410),(1352,2080612366),(1353,2271899778577775247328590166507564),(1354,2271899778577775247328590166507581),(1355,2271889873848535090615370251567138),(1356,1094504467595583690),(1357,314456800247770870948035793811314557714566),(1358,2535581007851665260734022372622370),(1359,563012083009781840),(1360,109408387129442),(1361,9187451394952519974969),(1362,68723839295536),(1363,68724979916829),(1364,12550619187),(1365,16980541533),(1366,1062978719844114637),(1367,1765467133854670854),(1368,74962256293719262833041608),(1369,1121529911972421813),(1370,110016824881923523581935690),(1371,139104395952333),(1372,563013732679901276),(1373,130307362480202),(1374,1139531660124684344),(1375,1468229558985113672),(1376,14831853656),(1377,129205166907531),(1378,4612231016109069262889),(1379,1139540463869247693),(1380,1139543212647260252),(1381,127006881923177),(1382,4612231007314788229180),(1383,824258249557745814),(1384,20771621605574722358532351492748804162),(1385,9335079443521531822237),(1386,626470506366937860168909824145),(1387,136905506963669),(1388,7584096348),(1389,132506989633628),(1390,623996742166823858302160109778),(1391,1135039063264878779),(1392,2271899778577775211286597128749090),(1393,132506655146185),(1394,129205167038618),(1395,123615100178952993743429642),(1396,16174940269),(1397,1085436237458448476),(1398,1094477526137757862),(1399,1121528813869342812),(1400,8560329705972183711912),(1401,8929061901822569136274),(1402,138548934877264),(1403,12415672368),(1404,75264524628591471362588845),(1405,1121521666105114818),(1406,9187505488733100589209),(1407,623997044361412295409798979800),(1408,139104396075228),(1409,139103993299117),(1410,76473302905787504613982402),(1411,1139547611097555113),(1412,7584096344),(1413,14563549281),(1414,14026547288),(1415,73450729886136376067539078),(1416,1121523865061171353),(1417,626472924366146514227314466984),(1418,139104932823221),(1419,8929291587603662266541),(1420,1089973926376145066),(1421,842273746773524627),(1422,136905372786769),(1423,1121523315103948953),(1424,1094477525197996179),(1425,118760544583763),(1426,102816619602074),(1427,10402127894),(1428,1099011913835520147),(1429,75264524642109967362801817),(1430,1121530463137759433),(1431,819754099772031030),(1432,463924643125338182),(1433,74962256293719262833090758),(1434,1121523315305160857),(1435,626472622319213125292392915116),(1436,8965991420965225054342),(1437,7969714099905478418568),(1438,55617339480852336189235242),(1439,1139547609419415733),(1440,76473745654671820283650242),(1441,8892357580805304238225),(1442,252231819058208793),(1443,819746951604134034),(1444,1121523865061171369),(1445,1135041812513890484),(1446,2535600817311215543840439949131810),(1447,128653330219100),(1448,74960485185552973719994464),(1449,102816082509963),(1450,94011465785358),(1451,1116992773347090489),(1452,1058448728716075162),(1453,68727597703193),(1454,1094503917571096746),(1455,9150404769024406110233),(1456,66524816048153),(1457,68723839270965),(1458,68727597441077),(1459,68725651284021),(1460,117269494144196338226946082),(1461,14942159955973921529862),(1462,35738087759897),(1463,139104395829393),(1464,122105197422654854925770786),(1465,106114214789273),(1466,96218408689799),(1467,129205167055002),(1468,1049465722005479566),(1469,1044962122311000233),(1470,1058470170870497418),(1471,129207784259722),(1472,133603213394067),(1473,990879889489027212),(1474,8597119575042276073612),(1475,1049465169229701263),(1476,1121529913046163637),(1477,73753440677124285508771914),(1478,127005338452137),(1479,12550750355),(1480,977381181140508729),(1481,91812442529806),(1482,522480785270726711),(1483,130299711848496),(1484,8375664084311025746090),(1485,1117025214578606253),(1486,114912589840528),(1487,7158178969947227742342),(1488,8966135548799832473746),(1489,16616688737389691836617105506075492358),(1490,1040432681274695830),(1491,7158124910807975280774),(1492,132506721820843),(1493,8523413684433464967302),(1494,8523413686082732408966),(1495,11745411211),(1496,15369437304),(1497,517946396499173414),(1498,508942495712141337),(1499,2213875028714240466983),(1500,127008760782983),(1501,1035927976296177703),(1502,1121528813870399654),(1503,139102986543277),(1504,8597079050343285055622),(1505,9335174031210079281335),(1506,1139547611231772898),(1507,129207784546474),(1508,9664061455),(1509,62129386823697),(1510,3154370582),(1511,463901001410535438),(1512,1085496717980573866),(1513,8929061902373466046630),(1514,129207784399018),(1515,133605830836371),(1516,562985691509047338),(1517,105557411618831),(1518,163425616307353245215308726278),(1519,1089970077414260850),(1520,837768498281513018),(1521,1026919682832433320),(1522,98967590600734),(1523,62129588412430),(1524,106665178685610),(1525,106665178685613),(1526,8486475166888049688710),(1527,1139547061408850093),(1528,1139547061408858292),(1529,100617260679321),(1530,864790096045736000),(1531,1135039612953886892),(1532,1116998273120755879),(1533,1094503917638443174),(1534,76473745672655979001831570),(1535,134156727574675),(1536,101716571013289),(1537,127008760971335),(1538,1139547061341700269),(1539,1139539913509134509),(1540,1139539913509036205),(1541,102816082665626),(1542,102816753819818),(1543,9150287705671201398812),(1544,39881627086781094637875797660085125260),(1545,102265051127866),(1546,139104396075240),(1547,7181303878),(1548,7181303822),(1549,13355270158),(1550,100617260753031),(1551,9298248963432396005392),(1552,1139544862251368620),(1553,1058470169796796554),(1554,1058470170803527855),(1555,136902151053472),(1556,1053911039865626654),(1557,127008761045127),(1558,96218610016391),(1559,6899893027717365506078),(1560,15906709713),(1561,11745288327),(1562,139104395567134),(1563,1040438178900009135),(1564,873799495061987494),(1565,9335115476167445512386),(1566,76472970747285193159450795),(1567,7969822195093433688199),(1568,1085496717980590253),(1569,9187577558973266985127),(1570,5111783787408652626005323712716967),(1571,8633913992245572624550),(1572,1053944579802652841),(1573,134705611301043),(1574,65289410570967669760229521),(1575,136905372827879),(1576,1139543210903052318),(1577,11745443855),(1578,6510215197),(1579,139104932954293),(1580,1117024664621359272),(1581,119309361143974),(1582,569511057688929303852668305542),(1583,1094503917571219657),(1584,1139547611231772903),(1585,1121502422503882782),(1586,129200267509790),(1587,128104850071694),(1588,76171477315281164491440278),(1589,1135044011470176425),(1590,8634098642579275219111),(1591,918845935957803149),(1592,163424406938721689829441093638),(1593,35738087718941),(1594,12953297041),(1595,1080994218401956011),(1596,9298276039463032750258),(1597,73146875099735434166681735),(1598,517972787999858726),(1599,128106460790951),(1600,12953510069),(1601,1134986279256858705),(1602,702640713217220636),(1603,1067481767030939814),(1604,79171347423262),(1605,8375691105909326864556),(1606,4929100957977402469016370397888576),(1607,11745214503),(1608,11744370703),(1609,14027415690),(1610,129207986045132),(1611,15772459234),(1612,1925349),(1613,7121276478999942758446),(1614,599232499111751435999570624679),(1615,1974501),(1616,1121521114201645228),(1617,74962293209725405503021223),(1618,96218408681606),(1619,75264635363083714307678358),(1620,873794545380376715),(1621,9150666051479267508390),(1622,7158160953349493571718),(1623,7674624751417691349134),(1624,9298276032309361516649),(1625,1121530463808970936),(1626,7158160955549590634634),(1627,79172421288017),(1628,9187523484988258820246),(1629,100615447625752),(1630,9298240006267967209642),(1631,9150675058121249792105),(1632,4624869764775942602002249773301894),(1633,9150611980242568675448),(1634,1116991675178483832),(1635,7181320218),(1636,85772310077578),(1637,1049431082355728518),(1638,102815746875531),(1639,102816283811987),(1640,101167352135833),(1641,1085496718383669419),(1642,76171477315281164759933111),(1643,139104395952301),(1644,9335169527061702672557),(1645,130304678707373),(1646,124806650757288),(1647,8412557571359201657000),(1648,564559297457987292910505246854),(1649,16711688361),(1650,111612980969628),(1651,544999334170386488),(1652,129205636915375),(1653,1012654900665982928595003260938),(1654,8670811983992216232071),(1655,133603213631658),(1656,101167352135827),(1657,1094477526137757831),(1658,9187582046078072463510),(1659,8412557569709464420508),(1660,5132063720527541468419681311613080),(1661,1053969871388590215),(1662,136903225057464),(1663,9298262511619103187123),(1664,102816686727315),(1665,68725718106141),(1666,648580472037040158),(1667,1040432681274720431),(1668,69823878640316744065187990),(1669,127008760971415),(1670,133606165790750),(1671,76171514217785310546690228),(1672,9298280542513306992820),(1673,517946396499173398),(1674,616567892008974100318041473176),(1675,810742502202212376),(1676,824254950418882710),(1677,3959676945),(1678,1026919682631098536),(1679,76171477315255875388407976),(1680,1139543212446777488),(1681,106994141370982229757845551),(1682,1089954680828477532),(1683,75264524642109965081100456),(1684,481918149437308975),(1685,1139547611231748280),(1686,58830046584863),(1687,98967590600800),(1688,66498447125093785481150608),(1689,10469466139),(1690,837755296490446875),(1691,69518842685763405895426071),(1692,1053942373731975182),(1693,564555065922452710034360025104),(1694,463901001410535466),(1695,69520097465186833368743983),(1696,9150620988537844391975),(1697,13087752347),(1698,1139544311555645621),(1699,62126769537071),(1700,35738154885145),(1701,1135039063398908045),(1702,873792346222944394),(1703,9335115457474271305909),(1704,864776898751496248),(1705,102261024088078),(1706,16711983320),(1707,842274847426207914),(1708,138555110088899),(1709,1099011913835569335),(1710,1067480117562171565),(1711,96218609991815),(1712,32438747389969),(1713,73449401720560870023807121),(1714,112736502093620529255030818),(1715,1002769215217660021804796280898),(1716,6863017558368784269427),(1717,102816284008587),(1718,34458075586179676921987099),(1719,5132056293794110810345937164583078),(1720,129204361478283),(1721,129207784300683),(1722,20106601885204116591857456178595725346),(1723,117570471175457090184601610),(1724,76171514199766513991082155),(1725,6510313489),(1726,11745411087),(1727,106115020071065),(1728,70730683680983610035609766),(1729,1121529912375124149),(1730,544988887400448073),(1731,562982392370028573),(1732,12953493683),(1733,282280555497136322123898503186),(1734,9335137998564903895197),(1735,9335137994164575510685),(1736,16174882953),(1737,139104933011676),(1738,130299712045153),(1739,9335137971074227364009),(1740,68727262158908),(1741,76473450488747293545136322),(1742,950361788171845811),(1743,139104396075216),(1744,1115127104275570415033066199727847730701328394),(1745,8965680623106604359711),(1746,170161290062386619266727750579608860557346),(1747,75264524628591470422892689),(1748,139104060121269),(1749,76473745663674069454094493),(1750,9335147005214604058805),(1751,57181517660233),(1752,62129387085872),(1753,132506990354601),(1754,3959808031),(1755,72846377841457033391915177),(1756,73146875104243433854066857),(1757,9298248970029465772060),(1758,1135012665723912256),(1759,65288783413194361027068039),(1760,544971292731105297),(1761,2028404384168011861222356397809670),(1762,101167352111239),(1763,68915671624575129729958038),(1764,8117409660680814100507),(1765,93545240200359732375862656399881901963303197692256290),(1766,16616688747293212372292601787174699014),(1767,130304678666394),(1768,9150449851752340258845),(1769,75264229273503114548084790),(1770,11141234734),(1771,3288653839),(1772,136905372598441),(1773,35737819226129),(1774,1094503917571121322),(1775,1058458625931321514),(1776,623997044324460240123305754793),(1777,960671696029278924051612762146),(1778,1058458625931436205),(1779,131951059804241),(1781,1049439880529387670),(1782,1121523314097201318),(1783,995398333932773533),(1784,9298262516566905512115),(1785,6510280721),(1786,102816082665614),(1787,96218677125259),(1788,100617059377294),(1789,626472922410575466881732550811),(1790,1121530462130839705),(1791,1139547609419391129),(1792,2821383225409140227459529631821209950691205264),(1793,5132066189152146416907261819691153),(1794,75263602025642968384438417),(1795,9187577551825501847724),(1797,139104395853997),(1798,76473450448210498852290754),(1799,76473450448206100000424093),(1800,626472924403031012768403095709),(1801,16617053857906804222961999335368351754),(1802,56524033868074707996254222),(1803,9335119933581074186256),(1804,73148645865531383635894303),(1805,4464404830052677836822),(1806,68915671624574030218207382),(1807,3793263734531454530436113224966175),(1808,8707921674059747000488),(1809,626472924255488591974731628697),(1810,139104059400272),(1811,9150404794861318774800),(1812,1139477232688496696),(1813,132505111437481),(1814,4624869765985163605556354891448466),(1815,76473708517959602950963354),(1816,16980418716),(1817,76473708517959602951004314),(1818,68726658179154),(1819,1134986277444886544),(1820,1135012665723846720),(1821,6442663950),(1822,1080949679992463391),(1823,131951865233455),(1825,134702188167317),(1826,864776894657323022),(1827,105563585773615),(1828,79171347513374),(1829,10469769263),(1830,132506990649488),(1831,66497819940297229111386126),(1832,9298239962829606625341),(1833,85772310036623),(1834,62869898702249930788012168),(1835,842199521751719950),(1836,76171513816885219721486366),(1837,7084369465205066301487),(1838,623993112179009972413598728239),(1839,1080949679992332315),(1840,8389402641),(1841,1135012668878102592),(1842,8412557569709867106472),(1843,1026923531458674856),(1844,7084369458607929286670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966182,get4 s1966182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde409ac6af16e1 0x26c41c589590942 0x1bb437f870b061e 0x110c21f843d0df2) (w 0x3984379459189ee 0x1c322c8c5911bd3 0x164443a87e11b82 0x1dcc6e086ea8b23)) (q (w 0x25643f04dc18eb6 0x38dc14484d710ea 0x2f247348e630b22 0x1e9404a87508b23) (w 0x4d204ac82910a2 0x10f43a187490e6e 0xdfc1bc84a1094e 0x256456689b11452))) (q (q (w 0xdfc5664095812a 0x25439e87df026b 0x2545488752812b 0x4d439a40958142) (w 0x25409ac7750ee6 0x1d1a04ac92d1cb6 0x63c04a883f1ba2 0xae01d802b0b22)) (q (w 0x9dc0ef89cb0e05 0x6240a383630442 0x25615184f70876 0x18822c8cd7b0de5) (w 0xe0a04ac03b012a 0x2547244dd184a6 0x25601d8bc90b22 0x254704cd7b0ded)))) (q (q (q (w 0x38067008362812b 0x1e8c110859d0095 0x38046fd8cdb06be 0x2f2404a84d10cba) (w 0xec25c8dff0336 0xebc690404b8056 0x244c6c787930aa6 0x1a7c0ea81df0e06)) (q (w 0xe0c1b082c9059a 0x6241418285028e 0x1c2c187838f0716 0x164415186ed0dfe) (w 0x23b40b586450696 0x25601d86211c12 0x2541d7cdc10ebd 0x10d204ac03b1792))) (q (q (w 0x16461ff8e2909e2 0x1c2c18788ab1c2e 0x3486268865d0546 0x9cc18d83171ba1) (w 0x37061448933071a 0x1f4c3bd86f30fbe 0x10d2690c6451a42 0x110c0c48dd1898a)) (q (w 0x2541d78d210dee 0xd2c0cd8bc902d6 0x12e015804b0076 0xec37e80930545) (w 0x12c3b287d10ffe 0x2b640b681888097 0x25614580a1071a 0x19621d7cb1719b5))))) (q (q (q (q (w 0x1a0e2d2823b0d06 0x347408580db1c09 0x23d41af836102c6 0x36e25c8dff1c06) (w 0x2b6426883af0cb9 0x12e4455830511e2 0x172422684ea875f 0x1ee42d586151a43)) (q (w 0xebc7234dfb99ae 0x38c406d8dfb1c7e 0x24740c440db831e 0x63c06d8e4a875f) (w 0xc3c04a875081b7 0x2a4439e40959156 0x25605080951bf7 0x16ac66b84851a41))) (q (q (w 0x306c24e4d218f72 0x116407c849f1c03 0xffc3cd82ef1c52 0x2843d1874b0536) (w 0x2572701c30f0076 0x367c32e8659089a 0x1644701495d8b3a 0xc3c690895d0e96)) (q (w 0x164601d80a10ea2 0x25761cf879b1039 0x380e0d181a104ed 0x37ec01d87a70b21) (w 0xec05080951c7a 0x15041bb8672812b 0x1284253843d0716 0x38a427b8283050a)))) (q (q (q (w 0x1cd418784d912b2 0x1d543b087670ee6 0x396c01d80950eb6 0x2a443a840958076) (w 0xe2a71ec0a10b23 0x1d6c3b98e41861e 0x36c04a8e4a9cb7 0xec015804b031e)) (q (w 0x3c46df82008057 0xc0410b84b9163e 0x12e19788d10222 0x12e40cd864119fe) (w 0x36e015832f19a2 0x22fc2978e110acd 0x12c233849d0746 0x66c15e8301042e))) (q (q (w 0x334425c811111a2 0xcbc493892901b6 0x119c24e40db8056 0x80458f88bf8a5e) (w 0x85c7218141007e 0x234415e86410602 0x63c66884b90222 0xac197892901b6)) (q (w 0x36fe5c9830081b7 0x9be1c7830504dd 0x384615e850518d1 0x398e3858e150ee5) (w 0x9da734cbc904dd 0x26841108e6b83aa 0x307c5754e6d99de 0x25fc144870d1cda)))))) (q (q (q (q (q (w 0xec5e481111cd2 0x2bac70a8e3695d7 0x35ea575c03b1792 0x2bac60fc6eb0cea) (w 0x2bae01d8bc91cc6 0x2bac37e8e150ec9 0x39b2575c03b1792 0x17e43184e158222)) (q (w 0x172c339853d062e 0x129c21d843d0a82 0x1c2427a84f70942 0xa1437c86ed0dfe) (w 0x188413782830512 0x9be01d8bc91c2a 0x3c401b8a9b07a5 0x25a430f849d0772))) (q (q (w 0x334418082af0dde 0x16ac4bf46f98222 0xcac190838f1b8e 0x197432d86f9060a) (w 0x44470a826f09a2 0x9be01d88ed1792 0x1d543b38dc10dd5 0x5ac5e4834b04de)) (q (w 0x1d92137c03b0c8a 0x2bac731826f1c3e 0x2f240cd80db0056 0x336c70e426f8076) (w 0x1be43778a308df3 0x134424f865d0cb6 0x28a440784f709f2 0x200c3ff86f70886)))) (q (q (q (w 0x36c01d8bc904de 0xe2a137c02b0222 0xc6c4e046ef860a 0x10f42c485411cba) (w 0x28a432684a1094e 0x1d2439b8dbb1362 0x28c6566837f0e86 0x1ea43a9809b10e5)) (q (w 0x26e518882d10aa 0x20fc3a3837f1425 0x164470a809b1076 0x1d9204dc92d0142) (w 0x26e496809b026a 0x172a09ace3d0075 0x8413b459193e6 0x5541b186710442))) (q (q (w 0x6242a08147019a 0x62c25084a7087a 0x1d2439b84f509ee 0x28454880a10e86) (w 0x19c401184389463 0x3340aa84c50a82 0x1cdc0c5818909c2 0x135426987430e92)) (q (w 0xebc0508a3109b2 0x4d601d80a1026a 0xc144558d211c7d 0x44415e8cd11c3a) (w 0x248c18043af9c62 0x337c70e47438656 0x28c60e68cd89247 0x11043b787431246))))) (q (q (q (q (w 0x13641d784f70876 0x38c409a87650e6a 0x44406d803b0136 0x391c137818f0056) (w 0xae01d826f031e 0x9d204dcc8309ed 0xda46ed82730036 0x6e144838d09f2)) (q (w 0x36e3b78c3504a9 0x3e46df41358516 0x9ac458426f8316 0x55c1b78aa506b2) (w 0x144c287862e84d7 0x2a6e4ef86fc875f 0x16146cf86c71739 0xcbc6df4aeb8b3a))) (q (q (w 0xa2415187c90222 0x1fdc5148dc08547 0x1fac37a84430546 0x66c0b58bc90efe) (w 0x75418283008547 0x36fe13a8dbb871e 0xac01d8db50545 0x37066da87e88547)) (q (w 0xa8e015803b0546 0x36d46edc7a70e7d 0xac70fc03b1c2b 0x6a151c2a3031e) (w 0x110c3b387550232 0x12740028bc08037 0x23c410b8739058e 0xc04468864119a2)))) (q (q (q (w 0x6c3ad8111065e 0x2a943ba84b91bfe 0x6e3ae803b0512 0x1d6c08882891b7d) (w 0xa2400d877312b2 0xec3b286eb1792 0x36a00dc02b0546 0x1cd426c8e5915b2)) (q (w 0xc140b38cd081b7 0x36c72d8e3d8716 0x63c39a8d3306da 0xa8c3b2875d0036) (w 0x2f6c458401b8056 0x6c06dc7e30ebe 0x190a00dc02b0076 0x104c54a402b8a9e))) (q (q (w 0x3472151c64d0ca2 0x1e4a54ac35f19b6 0x2a564768a95162e 0x2c5e1d483a30a65) (w 0x388471fc23b1631 0x2cd46ff8c61152a 0x103c2664a9591da 0x622630c4d509ee)) (q (w 0xde45b88e2196d6 0x391e26b8acd12b2 0x58a72cc23906c5 0x160a72ec003000a) (w 0x120c48d4e638476 0xd82734c1430276 0x97c0bb4e6f99be 0x4469d4e7186c6))))))) (q (q (q (q (q (q (w 0xa47344d3b800e 0x39a60868a650602 0x39ce001800502d1 0x33740068d270d69) (w 0x3132693c0070022 0x2e0c2738ad315fa 0x313603f81cf01da 0x22ba73ac55d0c85)) (q (w 0xbec0a148af81ce 0xf0c25e83f7142e 0x2bf432186410c2a 0x2efa73bc32f124e) (w 0x85c5e94e7989ce 0x38b273dc64311e2 0x6b45064e2d8f26 0x39f60508e56941b))) (q (q (w 0x20846e64e7f8076 0x3732740c28b1092 0x762741c8411032 0x1934741851310fa) (w 0x172c4e585890a7a 0x6840108e810b92 0x5441b1822104ee 0xde40c4814702aa)) (q (w 0x62c5148a370876 0x76605084d70506 0x34744648c4d17f9 0x397c6ff8b351226) (w 0x355443c886f10b6 0x240c6ff8d26946f 0x17242e58dcf0aba 0x374427b49039aaa)))) (q (q (q (w 0x51c4818a3697fb 0x77c3e68c709207 0x7540d080211206 0xd8c1b0822104ee) (w 0x51c07c84b90232 0x5540a88bfd0876 0xa2c050818b0312 0x6c73f81d90076)) (q (w 0x22fc10041d98076 0x85c01482bd0912 0x23443208143027e 0xcbc18082ff1252) (w 0x6c25c81d90222 0x2f340818e2083b3 0xde4481cb71117f 0x2843d288511052))) (q (q (w 0xe2c1838902946f 0x1e944288829146e 0x154c2e549038142 0xbb421d8d41146f) (w 0x1f7c050818917fa 0xc1c661838b059a 0x363c45f8b710592 0xa2443a870b012a)) (q (w 0x39f4145886d1206 0x1e9442888531052 0x1f7c01d80a11056 0x373c66f490383b2) (w 0x10ec1b087430b92 0x31360c48bfd028e 0xa2c436811110a6 0xec48180a11cfa))))) (q (q (q (q (w 0x363c69041d983b2 0x1eb619587ac9207 0x2b52661c8a304ed 0x21ba56ac6d71b36) (w 0x349e1458e8116ca 0xe0c4dc839f1c8d 0x128428982d91376 0x350605086350c62)) (q (w 0x172c36588211aed 0x77c6a0853d0a96 0x10ec11082771c06 0x51c0aa8bfd06c6) (w 0x40c548818909c2 0x2841a58bcd0202 0x1b2e4e886308a97 0xa0c14283870a95))) (q (q (w 0x76401d8e7f0516 0x2dac0108cc28a97 0x2dc40c4818b028e 0x330e050837913a3) (w 0x1b2e0c486cb17f9 0x5ac1c18d4185b2 0xd2c66187e1012a 0xa1414180a10c4a)) (q (w 0x1f343bd87d3070e 0x152c379828b0fb6 0xec0ec8e7f0512 0x8c44a583ca812b) (w 0x2dac33886930d72 0x152e1cd815102aa 0x2742349c679020d 0x1f4c1c580a1062e)))) (q (q (q (w 0x39043bd87cd071a 0x25601d81d9012a 0x846938c9f1899 0x5441b1822104ee) (w 0x2f340c4814702aa 0x44472b86450142 0x24e8c03b0142 0xcac33d8e2f105a)) (q (w 0x7540108301020e 0xd8411082af04ee 0x51c0aa815106c6 0x28408c8bcd0312) (w 0x44431289d105ce 0x31343ce467b8076 0x395c145867b0f22 0x25401d81110142))) (q (q (w 0xaf470e409583b2 0xa45e0849c83b3 0xc040a18739042e 0xcbc4688cd10c82) (w 0xdf42cb864c8cf7 0x165c6cf87f88b2f 0x11cc235879b0fe2 0x239c36884d309ea)) (q (w 0x10f421f8d770fe6 0x1f240aa843b0882 0x2ff43bf87e50fd6 0x2845e68db50312) (w 0x2da22cbc03b012a 0x1f240aa83071aee 0x6243bf87e50fd6 0x2f341c6838b1b6a)))))) (q (q (q (q (q (w 0x2542cb87918142 0x169452345978076 0x44425c867a93a3 0xc841598cd08cf7) (w 0x19ec6da87f69783 0x25401d801b0b2e 0x2dc46a087f28b2f 0xc3c4ac88bf0516)) (q (w 0x1dfc3f287eb0f92 0xec3c88db50142 0x28457b826e8f23 0xe0c21e8d6684df) (w 0xb645fe84e116e2 0x1f943bf87af0d96 0xa1414180a10fd6 0xec14587f3070e))) (q (q (w 0x1e446ed816b04de 0x2542cb8db50076 0xffc11846cb8076 0x8c118c2770872) (w 0x2da433081d50d1e 0xc5c0aa81510602 0xe2c5e687af060a 0x2843f587e50efe)) (q (w 0x4441c6803b0506 0x55c71e47af8f22 0x165c3c886cb0f5e 0xa2c4ac4095812a) (w 0x23d453281aa8b2f 0x57c3c646cb86be 0xc8450b479182c2 0x2d8a3d7c1c9055e)))) (q (q (q (w 0x6245b581bf060e 0x22fe0508bcd0206 0x300a532c44d111d 0xa1445f4af789f6) (w 0x20c441f8e7f0506 0x1f4401d88110f16 0x39f43f448bf812a 0x20d40788ad496c7)) (q (w 0x9dc02481df027a 0x240c11082c91a5e 0x51c5b5836316e2 0x40c54881890e8e) (w 0x1e2c4188bcd01f2 0x28440988331022 0x1bf414588390fd2 0x1bf45b7888f0512))) (q (q (w 0x2d8c14582891072 0x20cc00d87d1117e 0x2543f4803b1026 0x22fe67f864081e3) (w 0x3342137c26f0075 0xcbc025864119fe 0x9bc078404b8972 0xc0473487be84df)) (q (w 0x44419788d10096 0x8c01082308f7f 0x2dc45b48b6b0d1e 0x2f340c48b6502aa) (w 0x284408878b1062 0x8e41e883f0506 0x4443d68a650e85 0x940b080ac8463))))) (q (q (q (q (w 0x172406380c31b9e 0x1efc011468f80fe 0xec137828b1072 0x2543f480f10036) (w 0x1bf411889231206 0x9bc14582891072 0xec00d80f10222 0x2543f488131066)) (q (w 0x169420385848047 0xd7a04ace790476 0x84c29a40f18af6 0x36d4011426f8436) (w 0x19f40ae40238076 0x19a606a815d8cd2 0x135c487879b13ce 0x1efe115867d87fe))) (q (q (w 0x243e62b8e231bfd 0x29965f882df0cb1 0x13442b88a3d0f35 0x18245238d930b12) (w 0x37fc7034a3d87fe 0x2f142d285a315fa 0x9c256ac609148e 0x4243584b6383aa)) (q (w 0xaf41228e1d021a 0x2fc2601ccef119a 0x23340ec4c4d9a9e 0x1efc04f827483b3) (w 0x1641394c5784e2 0x7743df867d13ce 0x1d543ba83ff18ae 0x32ba33ec75b0ec2)))) (q (q (q (w 0x2cd42c98be5187a 0x77c0458bc90ed6 0x2c64110827104e6 0x12e451e8dff0a16) (w 0x1db43ad87690ec6 0x28f64ac87728f7f 0x19f43ad875d0f7e 0x884224467d8eda)) (q (w 0x11260ef82710a4a 0x1dac2a78db10edd 0x17cc32685890892 0x19d446886410a7a) (w 0x1daa224c4b90eea 0xa6c07282ed03be 0x2f9411d835f1632 0x11241828335067a))) (q (q (w 0x11263ad8a3d0eb6 0x2c643b582211a79 0x12e456a890f152a 0x1efe3ad87690ec6) (w 0x132a487c43f1b09 0x28f21a9c4cd06a6 0x1d6c33e84490f7e 0x36ec62b44498eba)) (q (w 0x1dd408887610eaa 0x4fc7218cd08cfb 0x12e4197804b0c82 0x39e45f2404b8222) (w 0xc0472182151cee 0x190409f8cd10286 0x1d8c25c832f1bfe 0x8845b147bf8222)))))))) (q (q (q (q (q (q (q (w 0x371a51eccef1342 0x245c66c876b13ee 0x15f42b882af0ede 0x142c62685890df2) (w 0x1db43b48763147a 0x1db41ff867d0f7e 0x398a33ec1110eba 0xcac2ec8be509f6)) (q (w 0xc0c180829b055e 0xd8c0a383528df3 0x9c413a8221013e 0x129c2c486f903aa) (w 0x250c3b989b10c9a 0x1d5433a87750096 0x300c3b881110ece 0x15f43b746f98ed2))) (q (q (w 0x1efc62685890b3a 0x112433e8c030df2 0x1d643ae87630ed2 0x39d2224c01b0046) (w 0x167c520467d867a 0x1efe26b88608df3 0x30ea2c8c4d70b21 0x30546cf859d07de)) (q (w 0x137e1c384de93ef 0x15d451ec58915b5 0x279c0a383630442 0x19d43ba876d07fe) (w 0x2f942f98dfc9483 0x2ac2c485a10c9a 0x1dac0ef852509f6 0x2a5629e854f0aba)))) (q (q (q (w 0x3943438d230ed5 0x250c300877116d2 0x2a543b9830f0c62 0x1be444785910a7a) (w 0x1dd433a8a410ada 0x1da43b387550ec6 0xa24375828b0ede 0x2bdc3b54a418eb6)) (q (w 0x9b40ef85770872 0xa6c17681d504d2 0x27dc3b687a307fe 0x4d44818773061e) (w 0x1da43b1875b1482 0xa24375828b0ede 0x250c6ad8770826b 0x14f422c86310be6))) (q (q (w 0x1d542c884df0f36 0x1dcc3ba87670ec2 0x18c460186a49207 0x137c481853d0eda) (w 0x19d402587730b22 0x8c44918c350eea 0x1dbc37581350222 0x1d543b087670ed2)) (q (w 0xa24142875d0ec6 0x1d64224828b0506 0x1b6209ac01b0046 0x112600680070022) (w 0x378226fc22913ad 0x4436246a5924e 0x224a481c00d000e 0x27de3ce88491042))))) (q (q (q (q (w 0x2b82520cc4b1885 0x2b862798653087a 0x21a23c4c2150f11 0x2edc5d94af789ae) (w 0x3ac4634b63854a 0x17a25b4c5e70bd2 0x31925dbc5e71b3a 0x1d54187810516c6)) (q (w 0x2b4c27541058ece 0x196432e86c7090a 0x16744b6876c96c7 0x1bac5b78b630b12) (w 0x1d8c14582890ede 0x12843174b638ed2 0x1afc523845f0ee6 0x19c448b84fd0a42))) (q (q (w 0x133438b80d50ed6 0x17cc2688ad30f36 0x75432c865d09f6 0x26404f85890aee) (w 0x22cc4b683ff04e2 0x1d8c1a5876d0452 0x117e3b487610eaa 0x1da43b18d8f04a9)) (q (w 0x176427d80aa8c5f 0x196432e85f309ce 0x18bc3b7857d0b12 0x1d6c56a8771054a) (w 0x1da43b1834b0cf6 0x1d8c2ce8d8c8c5f 0x110445b46bf8ed2 0x18bc3b986bf0ede)))) (q (q (q (w 0x2d8c639873508be 0xa6c27d825c88bf 0x34a42bb84590ba2 0x17cc11483ff0f36) (w 0x19ec54a875a84bb 0x17463b48763111e 0x1d6c07282311249 0x1dcc4a181050ee2)) (q (w 0x16442e4844d0ba2 0xa2c144876f0dd6 0x1da43b1834b0232 0x9743b686530b12) (w 0x19d43ba836f1b32 0x1d6c1118b3c820b 0xc3c18d838915c2 0x23843b9890f0c56))) (q (q (w 0x41445d830505aa 0xdbc6cc85f304ba 0x1d9c22f87750cea 0x8c3ac87550ec2) (w 0x842082c1350036 0x4d61d4800f074a 0x162412eca4506bd 0x142c2bb85710442)) (q (w 0x4143b242d589f6 0x2b1c05540238046 0xc6e2ce8c4e820b 0x77c1148bdb04ed) (w 0x2a046db8bf48713 0x15c427e880b1a8a 0x172c2c485a90b56 0x10d4404843b0b92)))))) (q (q (q (q (q (w 0x200c5ed83ff138a 0x117e1c487e30ffa 0x279a2c8c14706c5 0x2f6c1ff8277114a) (w 0xe243f1845f101e 0x1b9440387b103be 0x27144044389900a 0x117e2c3895b07f6)) (q (w 0x24422e8c4b91209 0x149429e85d1182a 0x201422f84fb0a12 0x10fc1e4854a8ba3) (w 0x279c21a8439139e 0x189c568462f89ae 0x173c1ed842d09e6 0x14242c485250a52))) (q (q (w 0xff42c3858509f6 0x203c26b862f07f6 0x9dc11082510ba2 0x1e0c4008bdb179e) (w 0x77c3af87ff0ff6 0x10b62b687cb100a 0xe22279c5610785 0x1f2c3d887ff085a)) (q (w 0xa406243898046 0x1bdc5d5853b1772 0x10d41e2843b0886 0x6c1ff842d8872) (w 0x1ec45ed83890ffe 0x162452645298046 0x10d42b888090c4f 0x1ffc317c3ff138a)))) (q (q (q (w 0x201c29484fb17b6 0xbca294c0230f62 0x2a244f646bf8536 0x2024452c42d0eb3) (w 0x12e44bc8b2b0a7a 0x14a41c487ff0036 0x22ce01187b117b6 0x8ec2f98b950fc5)) (q (w 0x27141fd85851192 0x2fd42d2831b1012 0x2cd43e587ff1bfe 0x2fd471f87e28637) (w 0x23442ec8335054a 0x12e43e5880b131e 0xd4c0ab854a9223 0x1614110827703ba))) (q (q (w 0xfec1ec85890b2a 0x271451d89ed086e 0x14f42a788090882 0xc6c40784d71222) (w 0x1e0c40084b9166a 0x2f6c2b6875f0ffe 0x141440584fb0f62 0x1f2c29483891166)) (q (w 0x135c32941dd8046 0x1abc16481bf04b2 0x154c407846917ea 0x10f421f859d0932) (w 0xf1445284371012 0x75c29a853b0a7a 0x984139827703aa 0x161c2c082210b12))))) (q (q (q (q (w 0x1e0c400842d07f6 0x1f2c3fe87b10ff6 0xa944b785d883af 0x88417585d88637) (w 0xd841af85f3028e 0xc6c3f18a650cb2 0xbae2ce880b0ebe 0xd6c0c685f91b41)) (q (w 0xa940ab82e90bb2 0x131c55485dc85d3 0x2f6c3af818d028e 0x2aaa18dc7e30f62) (w 0x129c48783db1386 0x40c33886b90796 0x1004174831b0202 0x1ffc3fd87831002))) (q (q (w 0x10dc3d88bdb0ebe 0xbac4048441138a 0x1ec45ed851d0ffe 0xd4a174c80b101a) (w 0xd840a3818d0206 0xa943f184d7121e 0x203c2fa85d90536 0x13ec282880b05d2)) (q (w 0x1ffc3c1880103ae 0x1ec45ed875f0f96 0x27f45e341d7901a 0x6c0ee81d685d3) (w 0x75e29483890046 0x18ba0eecbdb0f61 0xbae3d884fd17b6 0x9844b68cef0fc5)))) (q (q (q (w 0x8c45fa8a4d0b12 0x271422188090dee 0x200c5e083ff086a 0x202c0ee87b10ffa) (w 0x201440387ff05d6 0x77600d802303ae 0x24a410e8c071c59 0x23440a187af0096)) (q (w 0xcbc25c81110cf6 0x75c3fe88030036 0x8c6284802303ba 0x1624175c5f513dd) (w 0xc6e22f8583101e 0x1e4c11d8a190fc5 0xc0414d832b0642 0x88413b81d50606))) (q (q (w 0x4443af8bdb0636 0x202c2848231101a 0x1ec40eb87ff1006 0x12a118c02303ba) (w 0xcbc25c867b11e2 0x19321c4c1d70036 0x161435d85890bfe 0x132c1fd83fd01a2)) (q (w 0x203c26b89e7121e 0x55c110818d0ba2 0xaf40ea87e304ee 0x173c4008cd10602) (w 0x1ec21e5c75f0222 0x1f8a1edc75f1b6a 0xcac5fa83db119a 0x2f6c5e087b10796))))))) (q (q (q (q (q (q (w 0x1ffc1188389101a 0x77401181d70f62 0x8c61148a1883bb 0x34244948e7901ed) (w 0x19ec1e18dff027e 0xcbc58f84b90222 0x6c33d804b097a 0x75c01187fd1006)) (q (w 0x1a3c690404b83ba 0x202411887e31a12 0x10ec22184410dee 0x1d7c3ff88031832) (w 0x334414d87b117b6 0x75c08881dd0036 0x16ac526401b8046 0x27521c4c4411012))) (q (q (w 0xe2460c43cb89b2 0x6c195832117ea 0x201c0eb87ff17b6 0x9da00dc0230f62) (w 0x202c2fa864d0ade 0x8c43f143db901a 0xa6c0ea83db057a 0x1d7c0888cd10602)) (q (w 0xf1424f8b228463 0x202c21c89b71372 0x39b43f143db901a 0x8c418283db139e) (w 0x1d7c5ed83ff09ae 0x12c0eb87ff0222 0x201c00d880f0f62 0x100c267401b8046)))) (q (q (q (w 0x26342c2423182aa 0x223c25b85a30cba 0x11642fa849d101e 0x13ec29885dd0bb2) (w 0x75413b82210636 0x200c66883010536 0x202c40681110ffa 0x16142dc8b548637)) (q (w 0xfec1fe85891526 0x243c25086310c9a 0x135c4db85f507b6 0x2fd41278bef101e) (w 0xc6c182832b0642 0x2004405811117b6 0x75c3d887ff0ff6 0x15b4025880d03ba))) (q (q (w 0x41218dc0230036 0x14146d68bf50b4a 0x2d741fd89e687b7 0x10b6110835a8807) (w 0x1f8c14d81570806 0xf6c4078e1118d2 0x1414088875f135a 0x7740eb87ff0636)) (q (w 0x6e011801b0096 0x77c63e40238722 0x75e26385dc8097 0x1db20eec0a104ed) (w 0x6441ca431b9c32 0x100e6da876c87b7 0x1cd43ae84d90835 0x12f60ea8bb288bf))))) (q (q (q (q (w 0x1baa263c1490311 0x10d42218c850796 0xc6e5e4831b07fe 0xc6a294c33b0721) (w 0x6c1ca8191032a 0xe5400d431b8076 0xc6c1ed8e4a8a97 0x29ea18dc03b0036)) (q (w 0x165641c856f87fe 0x1fc43b68d610e09 0x17465488c848b73 0x2f241ff845f086a) (w 0xf6c1ca81950b72 0x218c673886688bf 0x339c3fb45b990b2 0xea2ffc7ef0fe6))) (q (q (w 0x127222fc01b08be 0x393466b462f88ca 0x19141c888e90b56 0xa340c486ea8cf7) (w 0x16246e785bf028e 0x13dc26888ad0cba 0x1dba347cde71792 0x9d40c487af9a0a)) (q (w 0x8c34788e8914b 0xe540c881950cf6 0x6c22f86450076 0x22ce0ca83948d1f) (w 0x22c43ba467b8cf6 0x1e4c68f49118ff2 0x25e6198839092df 0x25bc4c7c3370721)))) (q (q (q (w 0x62464449ad993e 0x10ec2e48dcf028e 0x14a44d6892d09ee 0x2f244bc81950322) (w 0xec00d854b032a 0xc6e22f868f0636 0x2bd222fc49f0939 0x6440ca89ad9bce)) (q (w 0x6c347831b0a96 0x1d945e484c68637 0xe540c881950e8e 0xc6c01d801b0fd2) (w 0x20dc33d85948d1f 0xc6c3b286fd0d1e 0x165600d854b032a 0x1d942ca8a6d107d))) (q (q (w 0x20dc2a581910e8e 0x38b218dc01b0636 0x33422a5c1d30022 0xe422cac1110de2) (w 0x2843ae467b864e 0x1bc60a489de8d1f 0x1bf40c887470eca 0x174427b49c3832a)) (q (w 0x22c439a45d19792 0x1cfc548875c948b 0x13645228c1294cb 0x29166f38bc909ee) (w 0x2bac6cf86c71879 0x4140ca851519ba 0xcc419b859d072a 0x340c5094105826a)))))) (q (q (q (q (q (w 0x1dd439a87730ee2 0x112427185d0826b 0xcc419b8be50f56 0x1cd41ba81348893) (w 0x13da09ac8b10eea 0x4d439f87f909c6 0x249421d8b9d1532 0x11242d085c90d8e)) (q (w 0x64464f8bc9066e 0xec19d88b3072a 0x6c18d8023020a 0x17d454c883a826b) (w 0x14f421a863107f6 0x17242e389250876 0x20f469780a10b42 0x4d441f88330eca))) (q (q (w 0xc1401d831b020a 0x8c19883370676 0x22cc00d41058036 0x1d1c37886fc826b) (w 0x64452287e90eca 0x41401d8135072a 0x2d7449241058036 0x8ec2d08b1919ca)) (q (w 0xcdc1988c9f19ee 0x4d61ed83910676 0x112666e8c9719ed 0x33745bf8c971a39) (w 0x6c09a831a89c7 0xf6c00d4135820a 0x112619884488ba3 0x6543108a9b0ec9)))) (q (q (q (w 0x51c341892d072a 0x1744224833115ca 0x41400d831b0046 0x6545b94023826a) (w 0x4d65cb8e24820b 0x8e00d898f0045 0x1d9441c8a7b0df9 0x6c33d80228637)) (q (w 0x7343088c208037 0xd8447a81628047 0x1c6c6da87108893 0x1a0e5288a1e8ba3) (w 0x27a2378c84b1205 0xc7c7178903828e 0xe4470a83251427 0x12ac7144a458d9e))) (q (q (w 0x1c4418283290ee6 0x99c00d8a450722 0xe540c98de6948b 0xc941948a1294a3) (w 0x294652884f89427 0x1fda53dcbc90311 0x16ac4aa4a8982ae 0x33124aace7918ea)) (q (w 0x294652889551c52 0x36d454ac4ab0fed 0x284c52885d18ba2 0xc1418f8329064a) (w 0x284e52282670036 0x110c38584ab0dcd 0xe42528c4f509ee 0x112c3b74a139426))))) (q (q (q (q (w 0x31d44aa84ab0dd6 0xca41928be50ee6 0x6c3888a45063e 0x25561c88a1304ce) (w 0x13445818c19100d 0xe265fa838909ee 0x13e421d844112f9 0xcb410d880d0956)) (q (w 0x25f6133801b0e3a 0x280a509c8b10fc5 0xc8c32d880d09a2 0x1c744be838905c6) (w 0x99c00d895517b6 0x51c5928a128713 0x228c3f1497d8312 0xc040ea88b104ee))) (q (q (w 0x62c0c480f9028e 0x25543af8bdb0712 0x228e1918b3e8713 0x2a62380c7011a75) (w 0x38da4aacb5d04c2 0x13e427a844318ea 0x1ccc25588749427 0x135c63a8a50948b)) (q (w 0x99c00d8a13148a 0x24b427a4a998652 0x2a5654a871a9553 0x11cc1118a930ca5) (w 0x11041ce83ff0a26 0x31846cc835907ba 0x34cc1ba84f70836 0x6c6078a45152a)))) (q (q (q (w 0x2a64554892d04ce 0x135c64142238652 0x2942549c4f909ea 0x2a4e5498a4509ae) (w 0x13e2111c2230721 0x284c4bd4a999bce 0x332c72a4a1389ea 0x9841318e5d171e)) (q (w 0x327c2e48cf71b9e 0x13dc443843b0b96 0x284c63a897b15b2 0x88c133801b1526) (w 0x88e1c88329063e 0x88a4bdcb5b0ee5 0x64c613422392e2 0x13dc22088869427))) (q (q (w 0x2b644044aab89ea 0xe2411180da958f 0x1d7c5ed897c95ab 0x203a4bec3890446) (w 0x29f46e74ae189ae 0x13dc56c8809149a 0x25f45fa8ae117b6 0x2b541c482230ebe)) (q (w 0x5f424380f492fb 0x15745634ad582ee 0x127c255880d1416 0x1c7440784d71b7a) (w 0x99c00d83890446 0x55c3fc422392fa 0x25f620f84e88713 0x2bae0898115035d))))))))) (q (q (q (q (q (q (q (q (w 0x1d4258fc4430e11 0x2cae3fb88751b0e 0x2cd643789b710d5 0x21b259ec5170a65) (w 0x1c4ce4b35966a 0x1c670499d8f26 0x18d25aac00d03a6 0xc944ce4b5d8a7e)) (q (w 0x28ec32385ba933b 0x2d8e220853f1122 0x2dbe0e3855317ed 0x33525b9caeb1341) (w 0x26d25cbc8cd0dca 0x32745e941098212 0x91450649b5942e 0x2f1e1c28222973b))) (q (q (w 0x14a5e9ca850fed 0xfc605e80c307e2 0x352a601c21d1995 0x99c43c4c3d84c6) (w 0x31360b08e5890f3 0x28c2341c5570d05 0xc8c65c4c5791d6 0x31a60718cce98cb)) (q (w 0x252639c1cd1c65 0x327c4924095989a 0x16662888598924b 0x39ea642c51b1add) (w 0x71c3524c97865a 0x166e288859a8d4b 0x2be249ec1a51279 0x73c6d34af9839e)))) (q (q (q (w 0x31760e38c5c993b 0x363a622c9271889 0x23ac6f04caf839e 0xb562b682d49973) (w 0x1ada092cc9f0249 0x72464b46b7875e 0xa7664f829c992f 0x10d265cc1cb1971)) (q (w 0xee422b4cc38886 0x2e7656f8b9c88af 0xe4a665c2611a39 0x26741c84ccf863e) (w 0x162c41b499d91da 0x33861d385e699b3 0x32c631a89b71961 0x32aa681c1e911f1))) (q (q (w 0x2b7c5f44d0583ee 0x43504d1f8482 0x18d46588cbe8003 0x7dc4898c368d43) (w 0x16ce2d989249963 0x2cd265fcd9100a1 0x303c3a346a18d42 0x34865e68764966b)) (q (w 0x36e2691c23704f9 0xa342224d278392 0x1db44988734888b 0x39243b249318eba) (w 0x34ee68d86fc9a53 0x2a4269ecbaf15d5 0x23e39f86f5011e 0x27b26a0c817147d))))) (q (q (q (q (w 0x1e4c2f44d4b8a7e 0x1f1c32c8cdd0a32 0x311e623827a9ac3 0x112e3b2844b0dd5) (w 0x1d726b3c4d915b1 0x7a45d7408f811e 0x361615f8cf09adf 0x32f26b8c0a31ae1)) (q (w 0x97c1f84d878356 0xc7438a4d8d84fa 0x1dc0cc47858f0a 0x28326c7c0c50182) (w 0x36466ac81af19aa 0x366e18180eb15e5 0x262615d89891635 0x36761b182391cdd))) (q (q (w 0xd8c1b082bb0355 0x3b40c7813a9b43 0x18166b286049b4f 0x5da6b2c4610bd5) (w 0x12240bf4177831e 0x36c60cd813c9b5b 0x36de3f188890ebd 0xe3a483c9070785)) (q (w 0xa8c357862b16e2 0x2d944dc84f7081e 0x36e625384a109ae 0x2e6a6ddc1e904f5) (w 0x2d4c6d04b9b8b42 0x286e0758a1a96a7 0x196a6dec18f027d 0xfac0a04dd185be)))) (q (q (q (w 0x1341fc43e787ce 0x674698404d8abe 0x37862f7876c9bb7 0x13f44eb4dfd8cea) (w 0x384640b84e89c07 0x368a4f8c29b13e1 0x33546794e1986de 0x38861bf873e9c3b)) (q (w 0x183c6b24e2386de 0x38b646e800c9c53 0xc02717c2bf17ad 0xcbc2ca4e339326) (w 0x145c28c85c48b2b 0x38fe1f483d29c7b 0x2272599cb3d1665 0x2a2a59ec3b10746))) (q (q (w 0x265640b8a3f132a 0x2a2e0d781c31b0d 0x19044d589990bd1 0x197e4fa865e9333) (w 0x27d642588230785 0xea41d380131741 0x391e2ce80aa9b0f 0x17ba4a3c9470f95)) (q (w 0x1d044038e4b829a 0x321c2e44e4d8fc6 0x203c2c58a069cab 0x281e4048741100e) (w 0x395e04580a11ba9 0x132a72cc79b0ed9 0x11643cd4e5f82ae 0x1c745ad87fe9cc7)))))) (q (q (q (q (q (w 0xdbc5b04e69901a 0x39be22b897c9cdb 0x20dc1ff89cf0ec9 0x49a73bca511ceb) (w 0x39b43884e7b81fe 0x2f3a73ec75f0ee6 0x1f6442c8e7f8142 0xdbc72d4e818eda)) (q (w 0x34cc2664e838ebe 0xd444c14e8587fe 0xd462c585750bde 0xd42743c0ff1111) (w 0x34b43b7435187fe 0x3a2e0b38a769d13 0x13a264ac5151929 0x26e2746c3b70772))) (q (q (w 0x38243ff4e8f88b2 0x3a460fb8e549c13 0x3a0c749c1571d15 0xdbc26889cb1d2b) (w 0x13a45358e949d2f 0xdbc2688e97083e 0x1e7e20f879e9d2b 0x1b9440b8e9789d2)) (q (w 0x369274ace951d33 0x1d543b98aa5050a 0xdbc3b287670ec2 0x3a4401d426b84d6) (w 0x36961a589cb04d6 0x2ebc24e80310355 0x7dc17b827f04f6 0x9ac15f803b186e)))) (q (q (q (w 0x11e42428a6b0bd6 0x3a646d2841f09d2 0x34b4403426b9d2a 0x9ae268826b0ebe) (w 0x30de05282bf0355 0x258c28284251c21 0x1724268894c9b4b 0x25ba4a6c36f1cde)) (q (w 0x4443d68b9b1782 0x1da473e8e83031e 0x10fc5b386028f5b 0x26c427b8473087a) (w 0x16845f244739b32 0x38462e585c90aba 0x1d843d6862508e5 0x13b42e784d10eca))) (q (q (w 0x1344749894d06de 0x9ae1b7826b1b4a 0x22c4239c42f139d 0x13444a6ca290f5b) (w 0x9ae135875f0ffe 0x10f46fe81590d75 0x26c427b846b094e 0x173c26887671cb2)) (q (w 0x350273ec7730eca 0x29ac4be4d4189f6 0x39f474c897d9396 0x3a0e2f788369cfb) (w 0x3a46268894d02ae 0x39f274ac4591cbd 0xf6c3884e7d9d22 0x13b43b989b10956))))) (q (q (q (q (w 0x115a748c76504d6 0x19041998e1118ea 0x3a443cf84e9090a 0x39f673e826b09da) (w 0x13a440b8c8b0721 0x2f1c01d8b9b0f3e 0x277c63a86fc9737 0x9ac2768c8b82ae)) (q (w 0x134473e894d1cfa 0x140718bec84d7 0x2ba65748ad09cfb 0xd2c27b84731221) (w 0x157450544738eea 0x20fc26884729d23 0x39f4463426b84d6 0x12142f58a670c82))) (q (q (w 0xdbc40348c788f2 0x1db274dce8b0bde 0x3a2a74ec76f06a2 0x39620a6c375029a) (w 0xd447444e9f9cbe 0x634050822e86a3 0x35c068869506b6 0xff41b986bb0a82)) (q (w 0x397c6d184a10802 0x28ec4878157139e 0x211443188670eda 0x173c4ae8351106e) (w 0x2d320c6c26b09a2 0x1d943b08755121e 0x2b143af422f82ae 0x19440ab876f045e)))) (q (q (q (w 0x2a1a117ce8b0ca6 0x27b42508a9d0c92 0x14fc2208a3b121e 0x1fec40488050ffe) (w 0x8bc1b783710f06 0x203470c8772845f 0x13446d2822f107a 0xb0a117c18d04d6)) (q (w 0x76c178435188ca 0x25343b743118622 0x2a4c54d43719072 0xe540c981911a52) (w 0x19c21b9c4ed09a2 0x13ec2a086b30792 0x14fc4ca84a114aa 0x1d543b48b63121e))) (q (q (w 0x1d943b3876b0ec2 0x13440ad815702b2 0x8bc268837106e6 0x9ac0c68da51d1a) (w 0x20f456c886c831b 0x9ac268818d045f 0x3a6c0ab8e9c831b 0x36941b8c26b09a2)) (q (w 0xff62f9899a86e7 0x3662324c3e11b5d 0x1d943b4836f07fa 0x134422c8e5f0ebe) (w 0x192435d43fd9d1a 0x28ec1ad846b01ae 0x13ec11081571cbe 0x20243af88050ffe))))))) (q (q (q (q (q (q (w 0x103420c85810b0a 0x13a42c4851106de 0x17cc242864d0ca2 0x3a341fe891f1336) (w 0x173c268837306e2 0x1e1a0c6c18d04d6 0xcbc668437181c6 0xff66aa899a86e7)) (q (w 0x192631e852b0bcd 0xd42359cc290edd 0x19042f385e90666 0x2f1c3ad435194ce) (w 0x1dac3b287af179e 0x1e1e2208a5e8ed3 0x2a6a4cac76f0eca 0x13440c98157129a))) (q (q (w 0x9ac2768995072a 0x2b6441f418d831a 0x9ac43784d1129b 0x13d473a418d831a) (w 0x265666c883884d7 0x1ffc1b78e930ec9 0x3a1c3e8499b9362 0x127c268826a94ab)) (q (w 0xf6c4cd426b831a 0x13b424f84d1097e 0x266e0c6847f1d1a 0x218a52fc6370bcd) (w 0xffc4e34a679d12 0x13d45ec87fe950f 0x171431b85eb0536 0x247c43f849f09a2)))) (q (q (q (w 0x329a54ec5850442 0xc1401d82ff1896 0x2a943e888cb0516 0x1c8c41c836f1a92) (w 0x134454e84f50ffe 0x266c25c8493093e 0x263413585811b4a 0x1094746848d123e)) (q (w 0x2a760c6847f09d2 0x9ca562cdb50ec9 0x290417f4b4d9792 0x1d92520c3290602) (w 0x13d452ac72314aa 0x160454e829d1482 0x266c25c826b1b4a 0x13a443f898d084a))) (q (q (w 0x1234249891f1d1a 0x63423f849f09a2 0x9ae7318a3e831b 0x13440c68473107d) (w 0x219c501872a831b 0x1db2239c79b106e 0x13dc2f7842f1162 0x26366998e75099a)) (q (w 0x357432c499b89a2 0x341466e83030bc2 0x2f040888d1903ee 0x15442e54a418036) (w 0x11045338e3d15a6 0x266c0c684f70876 0x1b1a54ec4d11cea 0x38f42f38ad30caa))))) (q (q (q (q (w 0x110474f8a6708b2 0x2a7437284f70876 0x266c0c684d11cea 0x247c24a8532953b) (w 0x2cea5b1c5150a2e 0xc3c1554b3b81da 0x30a62ce86c68557 0x30a441c88810c09)) (q (w 0x19141c5838f06d2 0x181641e878b1062 0x14142128a8109d5 0xb4c1554ca792c6) (w 0x33c128816f0716 0x61c1ab8359071a 0x173c268874706da 0x3a544de416f9062))) (q (q (w 0x63426889630caa 0xc3c18e8c708557 0x18140688401013a 0x61c72f89cf1162) (w 0x55c0b78ad30556 0x1e2c41e87ff0eca 0x173c26888331022 0x295a0b7ca9d031a)) (q (w 0x11043b742ab876e 0x18162688ac885a7 0x258e22088b10edd 0x181427b84cd085e) (w 0x18160c684d11a66 0x295e2ce8c3b0b91 0x222407c8b231cbd 0x13dc3d682d29593)))) (q (q (q (w 0x13941e184d11852 0x5bc30284e7192a 0x1d1a0b7c18d153a 0x1e5c3a34b23949e) (w 0xdc446947978ffe 0x11e40f04371892e 0x2da4295849d11a7 0x1926324849c98e3)) (q (w 0x23c41b8860911a6 0x2a040f048d38696 0x234e30488d30dca 0x39d411188ab14cd) (w 0x1e4c464827b0076 0x17a45b482f505b6 0x2b4c2ad85550dca 0x35541a584d111a6))) (q (q (w 0x18f447883051356 0x234e0c6816f0c12 0x329c1fe859d148d 0x1d925b4c6090556) (w 0xb4c27b4cd99592 0xfa466c8ac91a53 0x234c5b48ad30ab6 0x5bc3048d550c7a)) (q (w 0x17c2469c18d09a2 0x39f41614cd99cfa 0x3a2653f87229b33 0x34cc30287d10eca) (w 0x3a4e30287649d17 0x3a4c30288b31535 0x13444c68d331d16 0x64473b498d91a6)))))) (q (q (q (q (q (w 0x263426883950326 0x3a1c3914a9b91a6 0x13445558a549cef 0x32545698c2907b6) (w 0x263454d818d09ce 0xdc72b498d91a6 0x1d9456483d31522 0xaac26886050e8e)) (q (w 0x18160c6899b194e 0x320464f8caf17c5 0x88c73a499b92e2 0x266c01d838509a2) (w 0x6344698605131a 0x32546148ad2931b 0x6344c6899b89ce 0x34ec3b2498d8c0a))) (q (q (w 0x31d43108c7514ab 0x2634469860509a2 0x11e41b8849c8c0b 0x10942aa852b0786) (w 0x33743e38a470dca 0x18f44d583510666 0x181430488f11aaa 0xd460c6834b11a6)) (q (w 0xe3a302ca3b1095 0x3fc6db47c796ae 0x26362688e7491a7 0x36ba4d2c79f1349) (w 0x11bc2f386b709f6 0x103422c88910be6 0x13ac59188351102 0x19142e784d1194e)))) (q (q (q (w 0x204441e847f093e 0x263441989a51072 0xe42237c18d06a2 0x20d45ae86b7860a) (w 0x20e42378ad318be 0x2634419883d134a 0x6340b78351093e 0x17aa0b7c351145e)) (q (w 0x11fc0f0446f891a 0x5bc0c686091123 0x8841ac498d86a2 0x139c64a8ad2934b) (w 0x5bc25a8a9d131a 0x13a20b7c18d06a2 0x207a0c6c3b3076a 0x63432a85810bde))) (q (q (w 0xe942f3876302ae 0x13440b783a9074e 0x27ac15e894882df 0x1d044ea875e86a3) (w 0x17cc5c5498d900e 0x28ee1ff8ab90f36 0x29fa54dc76d0ede 0x1dcc3ef8a9d8296)) (q (w 0x1dba564c7310ea2 0x252a591c86314da 0x252c3e54b8b8142 0x1f6a62fcbdb100a) (w 0x1cb43b78d3b918a 0x11fc4e584be9b5f 0x8cc3c94db79d1a 0x37bc1b18e8b856e))))) (q (q (q (q (w 0xffc5254e9382e6 0x1d7437a87e91d2b 0x172c2a98e930fe2 0x2ce271ece6f1c7a) (w 0x13dc3b24e9b94d2 0x3a7e07f8bcc9d3b 0x10f435d81510bdd 0x13dc3cd84a1094e)) (q (w 0x1e7c57d4ea19362 0x1fdc752c97d1d47 0x173c268875d1d42 0x1fa43fc87eb0fda) (w 0x3802753c16f0fe2 0x1e6c093845901f2 0x1d9437e83ff0122 0x1bfc7504e01906e))) (q (q (w 0x392473087050e16 0x18046e185ee9cc3 0x18cc14782930206 0x38044ac8127093e) (w 0x1d9437e87d111ca 0x20c4408878b106e 0xa3e7048e61107a 0xa4e1b18e8b06c1)) (q (w 0x370e2e784d1051d 0x36444c9823f1731 0x2bb4089811119aa 0xaf40fb8c1d0606) (w 0x370c04d883e9733 0x272c75384d11732 0x30b41494d919cde 0x12846b64dc39d36)))) (q (q (q (w 0x1dcc3b38e591bfa 0x2dd60fc8b749bfb 0x5840af81ab151d 0x2dd4704ce9b1c03) (w 0x36462768ea71b22 0x2f4a730c28f0135 0x5bc6c884d10036 0x3a2e0b787ed1d4a)) (q (w 0x40c0aa8b671b99 0x1e6c5e6818901aa 0x1d943e880a112b2 0x1e2c41b87ff107a) (w 0x13d25b3c8311022 0x3a7421e843f1bfa 0x10e422c8a109b9b 0x37f61ff879b1423))) (q (q (w 0x36e474ec4a10d75 0x37f43cc884510ce 0x10f407c818902a2 0x2f344ae849f07ba) (w 0x2842e784f509ee 0x16dc2e78dcd1b73 0x13446c8803b16ce 0x2d9c00d8e6896cf)) (q (w 0x10f435d4b679b22 0x2f3423580d1094e 0x21d43cd84f509ee 0x21544348775107e) (w 0xec2e784d116ce 0x4544d04b679b22 0x57c0d54d9183f6 0x39a667784ef00de)))))))) (q (q (q (q (q (q (w 0x13b45b38ea19b22 0x107c6db4b679d16 0x25f423f84b909d2 0x1c8a5b3cb6712fb) (w 0x1e6c41b4db78036 0x2d9e5b38e989d17 0x20d43e88e7f0ec9 0x31d471e83949cff)) (q (w 0x1e7c27488170dca 0x163c2b84e3d82de 0x11a440b86bb09f6 0x243c06a879f09d2) (w 0x13443f489b90bde 0x1fc41ff87eb0b9e 0x5bc3fb816f0ff2 0x1e8c15b896e8b1f))) (q (q (w 0x5cc27783469d4b 0x2d8c75283950722 0x163c74c8b6f0036 0x163e2768b671c7a) (w 0x1c8c37e8e7b0ec9 0x37f43824b678fa2 0x2f3424f844301f2 0x2d9c72484f509ee)) (q (w 0x163c4be8e989c7b 0x25f674983948b1f 0x1e6c22c8d41150d 0x13443f887f90fe6) (w 0xd9611083649a83 0x3a6c724c15f035d 0x398441f4e9994d2 0x2dd474c428f851e)))) (q (q (q (w 0x173c6a08b99051e 0x2ac451f4b9989a2 0x2ac65b18b99102e 0x20fc41b8a3b1071) (w 0x201c51d88089733 0x36e44374d41901e 0x2e646a08dcd15b2 0x26825ccc03b0b9e)) (q (w 0x13445cc4d41892e 0x13b42c78e8d1562 0x11044314ab182de 0x1b2452d89869b73) (w 0x11041bc89c70a02 0x1fcc3f483ff1306 0x1fc43f587f90fc6 0x20e26e6c51d0efe))) (q (q (w 0x398641f8837150e 0x155c140823319b9 0x7e424e8539005a 0x3a6e5598e9907a2) (w 0xd84752c1470995 0x134474d84590bca 0x337411982649d37 0x3a640fc8cfb0aae)) (q (w 0x37b60f68dec9d33 0x10942138ab31d31 0x145474d8afb091a 0x3a6626885cf1b9a) (w 0x22e40af81ab06bd 0x3a646158e089d37 0x5bc2e784d11b9a 0x37362768ab10b1e))))) (q (q (q (q (w 0x1fc43fc8a870fe5 0x3a6627a8e60950f 0x3922753c49f09f6 0xffc6dc4e4982c2) (w 0x15f26dcc439086e 0x2b6443146b38d66 0x3a962688ea49d53 0x26ac32081cd067d)) (q (w 0x26564ca883e9d57 0x17942f08ea70c91 0x39245c08361022e 0x21e45a64b819cd2) (w 0x109c05f82211d4f 0x13a46f7835f083e 0xcfc32084850bc2 0xb401985390aae))) (q (q (w 0xf44559849d004e 0x5bc27d8a871b22 0x1e8a05fc01b0076 0x2fc2f285df1d56) (w 0x13ec5438d910036 0x127c74c40bf82de 0x2a1c00d8b81017e 0x13b45588dcd09f6)) (q (w 0x2fe268816f0b1e 0xec543c58b0af9 0x1fe43f187f30fd2 0x58474d4b818fe2) (w 0x3a6e626800c9d33 0xd82755ce991671 0x11642f18ea59d4a 0x14ec4cc8033093a)))) (q (q (q (w 0x3aac5c083d11b22 0xefc00d86831d36 0x1c8a5c0cb811712 0x1f443b28b899d3e) (w 0x3ab674f872c9d57 0x14ca757c7db0ede 0x2e04246849114be 0x373405f881709d2)) (q (w 0x163c276816f1562 0x1fe451d87f2817f 0x15c1164a5f8fe2 0x1b2423286950f02) (w 0x94c40b8a3f1856 0x271c2ba84fb0a02 0x1fcc1ff858b1306 0x173c26887f10ff2))) (q (q (w 0x15aa02bc2670a3a 0xf440fc853914c2 0x38f202bc0571c12 0x1a560c985019792) (w 0x39a400d803b072a 0x163c746805714be 0x13b405f84d102de 0x9241a383909563)) (q (w 0x6c1ca817306c6 0x297c55880031b22 0x5bc2688e8d00ae 0x15e05f858f09da) (w 0x1d7463a8a4b0de9 0x297e3f887e907fe 0x25f2558c1730729 0x1a525c0cce316c6)))))) (q (q (q (q (q (w 0xec513839509a2 0x297c5c08ea10d2b 0x13b40b780bf00ae 0x2fe3cd87f080af) (w 0xa2c4314a2789a2 0x2945194a5f9d02 0x3874239828f031e 0x134470486e50b9e)) (q (w 0x13b451f8459144e 0x13a4213841f02de 0x2e6402b86e5102e 0x2732147c58f09a2) (w 0xa4c2398a33866e 0x1f62239c4cb028e 0x1e6c05088591296 0x132c0a383630442))) (q (q (w 0x11cc1a88e590076 0x289c27483bf051e 0x1164276816f09a2 0x15c3728817147e) (w 0x1fc42688a3a851f 0x201a1a8c7f90fe6 0x8fc0d5447394be 0x51c6e1870690b3)) (q (w 0x2a6c41c89e71496 0x218a513c3ff1476 0x289e51388371486 0x289c4a6c94d10dd) (w 0x1b9440b84e9077e 0x163c02b816f06a2 0x1f6a513c4d109da 0x11cc51d8a9b1d5a)))) (q (q (q (w 0x289c01d801b129a 0x11ce2c7805709a2 0xaf44d984591d49 0x5bc2c7835108e6) (w 0x25f2239c0570dca 0x1b3c34a497d99c6 0x13a41df847312fa 0x163c276816f06a2)) (q (w 0xa3c02b86e5102e 0x140c103852480af 0x18ac34389c1071e 0x150c15188e70a82) (w 0x2d9421e837d0942 0x13dc2708acd09ea 0x1f8c6d287e90fde 0x15c2b685cf09a2))) (q (q (w 0x1fdc3f287eb0efe 0xa3e2db816f0ff2 0x2e6c2f58d891b31 0x1fa423c848508fe) (w 0x1e7c2748e8d1b4a 0xa3e02b816f051e 0x1fcc2688ad90fd1 0x1c6a147c16f051e)) (q (w 0x106447d42a3918a 0x2b6441e4351884a 0xa3c674805686fb 0x140e187899e88e7) (w 0xbb40ef8d370ed5 0x2d7c27a458f85de 0x163c343c7d10e32 0x251c4bb458f96ae))))) (q (q (w 0x163e2c788050f96 0x11e424285eb0536 0xec00d879f09d2 0x15c6d2847309a2) (w 0x39bc2bd85c88d2b 0xe540b9819306c6 0x1a543cf84e9102e 0x1a5602b828f09da)) (q (w 0xe7c06b84010559 0x3a6426584cd002e 0x173c1bc8361028e 0x2d5c1c5829b034a) (w 0x1af 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,1425561),(17,1139544312495554741),(21,1121528813870317752),(26,8523413676186859257991),(29,1425454),(30,16107839632),(37,4243233079294842822703),(38,40047374898444427758836872034806734993),(43,1135040712465424578),(71,837755302262030383),(74,1139539910891774109),(77,1134986279256858716),(84,11678122127),(85,129758144512204),(87,16912089118),(95,1053944573560766522),(105,282270278373146871828672757766),(107,2765623191316016580774638492884913054642815027),(109,105565599039535),(114,133606435250206),(120,1067482319538315442),(130,106114214731921),(132,828762948898070675),(146,76171514199765411928932524),(147,2080555025),(154,1139472834641920048),(166,1094443435102265373),(167,117570471193471488694116358),(174,1338782645162543749576811622776838),(178,12483526811),(179,98410317701146),(183,16309264443),(187,5792971277609987088524),(194,7181221902),(198,16913244355),(207,80273610948643),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(223,14905419600110310195234),(224,873791246241448070),(225,873793445264703622),(226,873797843311214726),(233,107214464712872),(235,517967838250942491),(236,73450914538226897512505494),(238,25841342136351),(240,139104597213340),(242,10847144907794660253719),(243,10847144912192706764806),(254,819750800968704134),(255,1035927981531660455),(256,1035923583082487942),(257,1035927981128999046),(264,8670987639222433071242),(273,100611824025647),(274,2170465435547780508135207559380998),(278,10994520702001000833034),(279,136355548954716),(280,58829375266827),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(294,1053944579064422538),(298,1139547611097038878),(302,9335147005764091469994),(309,76171477315281166437015644),(311,127008761127081),(323,544997684566941737),(327,9298276039462697320634),(329,8966144543353965183130),(334,1085489020795486402),(337,6862873374452841963534),(340,11289668611578937106450),(341,14832705692),(346,102816485163155),(348,1044953873154768926),(353,837769598330101906),(354,1089971177462849682),(355,1089973376486105234),(359,112434676557185976996888658),(361,131947905556510),(362,1139535512844722250),(372,601709891823448838970495361158),(373,563016481593196641),(380,1121528813869793431),(388,123617129618052973334986786),(392,544992183451983894),(397,131951059796042),(417,1116998273120780440),(419,1116994424628682904),(424,1058467422225785007),(425,34760307077106081101725702),(434,102816283836459),(440,9335174031207394910359),(441,136901480038553),(446,136347495833692),(449,2515266397298923014271456770277404),(452,1135009369000501275),(460,106115221397649),(471,8121000024),(485,58830381899805),(489,126457260597382),(493,12953297049),(497,10402750546),(499,7416487435122425118868),(504,50780788066544879878111366),(510,9187577558973267247304),(513,128649974472751),(515,13691871370),(516,15906463915),(517,15705137290),(525,50582501416989),(529,51989713904173907562283144),(534,94012204007450),(546,563012083009314833),(548,102816283852946),(549,79172421222430),(554,134702725243019),(555,14295900304),(559,115462009700441),(563,133055135768722),(567,134156727820466),(569,9298276039462697320623),(571,133055471313042),(583,977397129965658290),(588,72846525446946367144100034),(599,14563647585),(606,752164363649351735),(611,32437673631758),(623,58830449238063),(624,8120967241),(625,1058444880022667402),(630,16913244316),(631,133603213631642),(633,75264229480686291741327529),(639,194620672491619),(640,8633895965200799727663),(641,73446708122085550532780070),(643,14563278878),(644,16242229475),(645,16242262243),(655,1139544311555612853),(660,16711688345),(672,15052993570294320398402),(673,2454431560583041301546289728946210),(675,122407429021691294629068866),(677,8412544060560386654376),(678,1121529912375042229),(689,1117024664621465800),(690,1117024664621465768),(691,1080992019110232232),(692,1117020816129196200),(693,1117024664621220008),(695,62129587871761),(702,508966138030858287),(711,614087779804545920533218607151),(712,12550750235),(713,136904701657289),(714,75263602219314245438480520),(715,544997681681326127),(716,307042076882487431396084695084),(717,307042983687456028022492430370),(728,1080994218401956012),(729,76171477306278366437277864),(730,1135039063399170220),(732,74962256307231153843945528),(734,684613670324084766),(737,73148646198803254827434014),(744,74960263689502904432320543),(759,7181402138),(765,563013182588420181),(767,74962256289192566078259256),(769,297140974714950986839901093940),(770,1080989811160612952),(771,112434676557185976996626482),(781,76473598022154291630325941),(782,1117027414004564148),(783,1117027414004367540),(784,131951059804252),(785,1135043461982617780),(787,16174129233),(791,1094493469995614355),(804,75264635376620353927921814),(815,76473745668184817652138193),(816,14351864145614343323654),(817,563016481592983602),(818,14499438098204019736582),(819,297135835857880420980431011864),(820,1683603422718953213516427619811334),(821,14315123789751604543522),(822,2312442300355490579888528234397714),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,138544975421470),(827,16616688732437931716369072554770653190),(829,12953510041),(830,1121528812863299737),(831,2271877479334687806636249575604240),(832,14647165183078376472610),(833,136904701657257),(834,14832771169),(835,1116992773347311670),(836,102816082608267),(837,3186983),(839,102258474082319),(841,14462490561363849658374),(842,76171477315289413378916534),(844,9335174029561080512725),(847,544971292731129894),(848,623996742129952887595940380728),(850,9298280541961001042089),(851,80273610948709),(852,2028448957264014187361744988487686),(853,3187015),(854,14647165200672710262850),(855,14942313105852063088706),(856,80273610948638),(857,594281945629624966274257117214),(858,1035908187906162790),(859,1581113),(861,34458075586179676921987090),(862,1099011914908655708),(863,98409981984790),(864,563012083009781857),(865,1089951383434608754),(866,1080944184179867760),(867,16175169737),(869,7158178974896976445586),(870,14160723994),(871,16711688375),(873,139103993299149),(874,4612231017211802509404),(875,132506654941329),(876,702641815480746012),(877,168800160858396484364908356664655144878146),(880,1116972981198831736),(881,1053922586415644778),(882,15705358563),(887,12415672380),(888,1080962878159519856),(892,132506923409553),(896,810742502202146832),(906,684627416971264024),(907,127008761258150),(924,134704335896755),(925,130303873360038),(929,8892267492867153535126),(930,623996742093032377856596476104),(939,68723436568605),(940,8670987590288662077515),(948,72544035548425552950181902),(955,129205167079597),(956,1121528814205984976),(958,819735405792378934),(960,837749804301860922),(962,58034047809302028981575737),(963,14831984737),(964,126455515504777),(966,80273610948704),(968,842259452384034912),(969,1026919683100868776),(971,864776896805036088),(973,7181402194),(975,16175046861),(977,1053945129088696492),(979,3154370589),(981,1135006073687965820),(982,50582971179039),(983,1080943078694838302),(986,9039931532844889342146),(988,139104597450925),(989,139104597450987),(991,1135033556780458077),(995,1116992773347090480),(1034,1135043453593067613),(1035,133605831188693),(1047,1134987379708313724),(1059,1053941280395296874),(1067,76171477310752275358351477),(1068,7158178969948368552070),(1083,783705507583754289),(1084,1080969473349263407),(1085,62128917135430),(1086,6980165699),(1087,1026942225639678146),(1088,1117019159009239136),(1089,1117019161626460249),(1090,69518842983037269615321177),(1091,1117024659184681049),(1092,3959676950),(1093,12550815771),(1094,1094503917638443206),(1095,1026940025743884441),(1096,1139544860976160924),(1097,2028448957264014187371642338213922),(1098,824256599686439062),(1099,100617260703894),(1100,1094503914618134703),(1101,15839617219),(1102,74962256293719262832951494),(1103,4787213233618450788608549353701516),(1104,133605830647955),(1105,1139547609419407541),(1106,8855085699567999729678),(1107,828762948495417479),(1108,76473524293741835720483018),(1109,62126769504303),(1110,1080949679992873053),(1111,828762947153240211),(1112,3959676942),(1113,12953264273),(1114,4464621021529240969264),(1115,4464621025927287545904),(1116,8965991420966902775942),(1117,562985691509096496),(1118,9298276039463032791218),(1119,623997043402050974995499638963),(1120,1085495068981780614),(1121,1062978716421144715),(1122,30238650343438),(1123,5050921699689747691992854635749562),(1124,139104596893867),(1125,68723839295544),(1126,1094503914618151085),(1127,1044962122311065775),(1128,136904768422041),(1129,7084387429023222063129),(1130,1139543212648317130),(1131,9334921798841869369497),(1132,127005875364010),(1133,16980418780),(1134,96218878427275),(1135,1040432131183337622),(1136,136905573728409),(1137,9187573042176412975271),(1138,1116998272918749241),(1139,14315123807345938333762),(1140,7121285487298574753916),(1141,139104932995265),(1142,2072805),(1143,58639802166859630468505734),(1144,1139547611231617208),(1145,16309330098),(1146,12550815883),(1147,6899852479376994861102),(1148,129205167055014),(1149,1062978718233223343),(1150,1139547611231699122),(1151,1094504467595583658),(1152,127005875363982),(1153,10402258975),(1154,1139547611231748312),(1155,76473450448206100537344194),(1156,1085494517078286505),(1157,1044962120432017583),(1158,1134992872366907451),(1159,66526963793993),(1160,138550948364302),(1161,15503745190),(1162,783706608773414958),(1163,1089999759597133854),(1164,1053905541636317280),(1165,116560246309013),(1166,85768349671451),(1167,16309330130),(1168,102816082436235),(1169,68915671624570731414888598),(1170,1117025214578606248),(1171,16711983288),(1172,842274297670213779),(1173,16175014089),(1174,16912711773),(1175,1135039063399211180),(1176,8633913981797057028126),(1177,35737886384145),(1178,770203506942501000),(1179,9298244509315087302825),(1180,1090000866155315312),(1181,102816753819802),(1182,2028404386284037923462673126735878),(1183,2028404384168011861222355525255174),(1184,544999333096259609),(1185,1135043453391888414),(1186,455616342022563348727372857480),(1187,9150449851754151936057),(1188,623996742240588306150480822446),(1189,463901001343385614),(1190,138554572243036),(1191,544999333096251417),(1192,129207784136843),(1193,132506923434157),(1194,1094503917571096749),(1195,129207784038539),(1196,66524816007216),(1197,1139543212648317098),(1198,15704227907),(1199,129205167054990),(1200,16980344949),(1201,1080917242319167502),(1202,864757652734271518),(1203,1116999922856960055),(1204,1117027414004408500),(1205,139096073445464),(1206,59380809031727),(1207,76171477315282263801692328),(1208,12953510057),(1209,16980344941),(1210,1085497268072218825),(1211,463901551636135983),(1212,12953493657),(1213,1116961433574424601),(1215,1080959577744744497),(1216,837769598330101899),(1217,563012083009683516),(1218,1085496717980688557),(1219,563012083009585200),(1220,69520134534379144305860742),(1221,7084252354570109820987),(1222,1053947876390699072),(1223,12953395353),(1224,1103501219409182857),(1225,1116998273120706712),(1226,1135039063197065312),(1227,76473745596115677668245698),(1228,616567893005251421378190950552),(1229,9335137998014678319261),(1230,626467180234297730427923038358),(1232,1094477526070509718),(1233,8966176068551893532811),(1234,94012271190042),(1235,133605831123122),(1236,136905573867689),(1237,136905573990569),(1238,1135039057962860641),(1239,995408227322675336),(1240,8389402712),(1241,1094498968359362743),(1242,599232499111769452597506064552),(1243,563016481593032760),(1244,68725986967626),(1245,30226244881179669325561862),(1246,1099011915513651410),(1247,68723839270941),(1248,123617277192009961460531234),(1249,869283249036984379),(1250,62128917135374),(1251,563012083009732682),(1252,109412682498185),(1253,136905372786896),(1254,106115221397657),(1255,50582501416991),(1256,1139547611231772845),(1257,8892267458776856535065),(1258,58830046355485),(1259,7181451306),(1260,571997214079711165617330774162),(1261,8892375597952794116269),(1262,134702725243050),(1263,2080587793),(1264,32437673631766),(1265,4464621029226963206169),(1266,62871522074282909435568268),(1267,68725986902042),(1268,3154370586),(1269,1099011914909311159),(1270,62129655578721),(1271,68727262249057),(1272,133605830058035),(1273,14026547292),(1274,1080980472493310064),(1275,594245071879327059109264850984),(1276,2080612374),(1277,6510280733),(1278,73450914385104509913620614),(1279,6510280777),(1280,1139547611231781084),(1281,66526963793945),(1282,138554169589835),(1283,76171182126824894981734459),(1284,109413756493959),(1285,1121523865061089449),(1286,7158165463545855164550),(1287,134698563895388),(1288,972859988454752270),(1289,1121502421430018193),(1290,133605831155925),(1291,8486331036855090659496),(1292,32438948806687),(1293,116010826260627),(1294,1121523865060974759),(1295,1121523315976634537),(1296,1121530463808970968),(1297,1040455771153162409),(1298,1103483076057931942),(1300,8389402704),(1301,9187573024583421583511),(1302,14563418204),(1303,14832836705),(1304,1139547061408899245),(1305,106114214764697),(1306,1080992019110232231),(1307,132506654998697),(1308,1121529911972389045),(1310,132498466807900),(1311,9298276039463033012434),(1312,76473708770192521587777689),(1313,8389533793),(1314,9298275989428407902297),(1315,139104933011692),(1316,43985431420945),(1317,53331280257041),(1318,16175169617),(1319,50583038287901),(1320,1116976280136065116),(1321,132506990731433),(1322,9664462907),(1323,9335137998015148130498),(1324,9187577560622870315190),(1325,123616834470152191827386402),(1326,118761350283287),(1328,15637946537),(1329,35737819283481),(1330,102265050841102),(1331,1080992560946315323),(1332,102816082534539),(1333,9187573055923462799573),(1334,68726657638429),(1335,563016481593196636),(1336,76171477315273469722001586),(1337,123616539322239865447612450),(1338,8486322025257118032006),(1339,8965919329282165276698),(1340,41210997066852412905024768521708699798),(1341,79167991570458),(1342,10402127886),(1343,30238650351641),(1344,139104530219221),(1345,1121523315305275561),(1346,837753101695549498),(1347,4612194984015662948399),(1348,1116994970222583835),(1349,76171182131329593450250374),(1350,76171292834334579537576138),(1351,873794546387083410),(1352,2080612366),(1353,1135043455740936289),(1354,9150422813660022513722),(1355,2271889873848535090615370251567138),(1356,131951059804248),(1358,30238650376217),(1359,563012083009781840),(1360,109408387129442),(1361,9187451394952519974969),(1362,68723839295536),(1363,68724979916829),(1364,138548934877272),(1365,1117024659184558172),(1366,1062978719844114637),(1367,1765467133854670854),(1368,121508988166299),(1369,1121529911972421813),(1370,110016824881923523581935690),(1371,139104395952333),(1372,563013732679901276),(1373,130307362480202),(1374,1139531660124684344),(1375,1468229558985113672),(1376,14831853656),(1377,129205166907531),(1378,6442934319),(1379,1080969470195499072),(1380,1116992773616238712),(1381,127006881923177),(1382,4612231007314788229180),(1383,824258249557745814),(1384,20771621605574722358532351492748804162),(1385,9335079443521531822237),(1386,54407565547911714012545164),(1387,136905506963669),(1388,7584096348),(1389,132506989633628),(1390,623996742166823858302160109778),(1391,1135039063264878779),(1392,1135012665723953216),(1393,132506655146185),(1394,129205167038618),(1395,123615100178952993743429642),(1396,328066764175273427115351537018946521202754),(1397,124806851911818),(1398,1094477526137757862),(1399,1121528813869342812),(1400,8560329705972183711912),(1401,8929061901822569136274),(1402,138548934877264),(1403,1135035756072149085),(1404,9187564032779745771693),(1405,1121521666105114818),(1406,9187505488733100589209),(1407,623997044361412295409798979800),(1408,139104396075228),(1409,139103993299117),(1410,76473302905787504613982402),(1411,1139547611097555113),(1412,7584096344),(1413,14563549281),(1414,14026547288),(1415,73450729886136376067539078),(1416,1121523865061171353),(1417,626472924366146514227314466984),(1418,139104932823221),(1419,15571148995),(1420,1089973926376145066),(1421,842273746773524627),(1422,136905372786769),(1423,1089950282312065105),(1424,1094477525197996179),(1425,1080992561818894365),(1426,102816619602074),(1427,10402127894),(1428,1099011913835520147),(1429,76171477058537498595442719),(1430,1121530463137759433),(1431,819754099772031030),(1432,463924643125338182),(1433,9150666051479267909830),(1434,1116978479696125980),(1435,626472622319213125292392915116),(1436,8965991420965225054342),(1437,7969714102104837218440),(1438,9150666051479402201283),(1439,1139547609419415733),(1440,76473745654671820283650242),(1441,8892357580805304238225),(1442,252231819058208793),(1443,819746951604134034),(1444,1121523865061171369),(1445,1135041812513890484),(1446,79168058810410),(1447,128653330219100),(1448,74960485185552973719994464),(1449,7158178974346683564166),(1450,1026919682631073959),(1451,1116992773347090489),(1452,1058448728716075162),(1453,68727597703193),(1454,544997684231733304),(1456,66524816048153),(1457,16309346533),(1459,100065759854688),(1460,626472924476849517010888442012),(1461,14942159955973921529862),(1462,35738087759897),(1463,1135039612953878697),(1464,122105197422654854925770786),(1465,8966140039754874667146),(1466,127005338247303),(1467,129205167055002),(1468,1049465722005479566),(1469,1044962122311000233),(1470,1058470170870497418),(1471,129207784259722),(1473,990879889489027212),(1474,8597119575042276073612),(1475,1049465169229701263),(1476,684599923609821215),(1477,463901001343385631),(1478,127005338452137),(1479,12550750355),(1480,977381181140508729),(1481,91812442529806),(1482,522480785270726711),(1483,623996742166801316111881527469),(1486,5111761502370369742772638516920454),(1487,7158178969947227742342),(1488,8966135548799832473746),(1489,16616688737389691836617105506075492358),(1490,1040432681274695830),(1491,7158124910807975280774),(1492,132506721820843),(1493,8523413684433464967302),(1494,8523413686082732408966),(1495,11745411211),(1496,15369437304),(1497,517946396499173414),(1498,508942495712141337),(1499,9003105606937009897652),(1500,127008760782983),(1501,1035927976296177703),(1502,1121528813870399654),(1503,139102986543277),(1504,133602945179801),(1505,9335174031210079281335),(1506,1139547611231772898),(1507,106115153797167),(1508,9664061455),(1509,62129386823697),(1510,3154370582),(1511,463901001410535438),(1512,1085496717980573866),(1513,1116994972370567226),(1514,129207784399018),(1515,133605830836371),(1516,562985691509047338),(1517,105557411618831),(1518,163425616307353245215308726278),(1519,1089970077414260850),(1520,837768498281513018),(1521,1026919682832433320),(1522,98967590600734),(1523,62129588412430),(1524,106665178685610),(1525,106665178685613),(1526,8486475166888049688710),(1527,1139547061408850093),(1528,1139547061408858292),(1529,100617260679321),(1530,864790096045736000),(1531,1135039612953886892),(1532,1116998273120755879),(1533,1094503917638443174),(1534,53331682877454),(1535,134156727574675),(1536,101716571013289),(1537,128103306305670),(1538,1139547061341700269),(1539,1139539913509134509),(1540,1139539913509036205),(1541,102816082665626),(1542,102816753819818),(1543,9150287705671201398812),(1544,39881627086781094637875797660085125260),(1545,102265051127866),(1546,139104396075240),(1547,7181303878),(1548,7181303822),(1549,13355270158),(1550,100617260753031),(1551,138548129570846),(1552,1139544862251368620),(1553,1058470169796796554),(1554,1058470170803527855),(1555,136902151053472),(1556,139104396075209),(1557,127008761045127),(1558,96218610016391),(1559,6899893027717365506078),(1560,15906709713),(1561,11745288327),(1562,139104395567134),(1563,4929105909737559610537468450955402),(1564,873799495061987494),(1565,9335115476167445512386),(1566,138554573168781),(1567,7969822195093433688199),(1568,1085496717980590253),(1569,9187577558973266985127),(1570,623997044361407791257462661287),(1571,1053944579131539622),(1572,1053944579802652841),(1573,134705611301043),(1574,102815948316811),(1575,136905372827879),(1576,1139543210903052318),(1577,11745443855),(1578,6510215197),(1579,1139543762806513837),(1580,1117024664621359272),(1581,119309361143974),(1582,69520392784293127911522438),(1583,8486367065094702358570),(1584,6510190618),(1585,1121502422503882782),(1586,1121523862846480534),(1587,128104850071694),(1588,12550594707),(1589,1135044011470176425),(1590,8634098642579275219111),(1591,918845935957803149),(1592,2821376423584265408744178364979396657401790614),(1593,9335169496821240537242),(1594,12953297041),(1595,1080994218401956011),(1596,9298276039463032750258),(1597,73146875099735434166681735),(1598,517972787999858726),(1599,128106460790951),(1600,12953510069),(1601,1134986279256858705),(1602,626471715551038917278556504230),(1603,1067481767030939814),(1604,79171347423262),(1605,869281046188220447),(1606,4929100957977402469016370397888576),(1607,11745214503),(1608,11744370703),(1609,14027415690),(1610,15772459212),(1611,9335174016363987919017),(1612,1925349),(1613,7121276478999942758446),(1614,9187564032778806075537),(1615,1974501),(1616,1121521114201645228),(1617,74962293209725405503021223),(1618,96218408681606),(1619,76473524266718038999974044),(1620,873794545380376715),(1621,9150666051479267508390),(1622,7158160953349493571718),(1623,1139543209896419485),(1624,127005942538415),(1625,1121530463808970936),(1626,7158160955549590634634),(1627,79172421288017),(1628,75264524475458637060735145),(1629,100615447625752),(1630,9298240006267967209642),(1631,1085459878837821574),(1632,4624869764775942602002249773301894),(1633,53331280142350),(1634,1116991675178483832),(1635,7181320218),(1636,85772310077578),(1637,1067478468093370536),(1638,102815746875531),(1639,106115154485408),(1640,101167352135833),(1641,1085496718383669419),(1642,76171477315281164759933111),(1643,139104395952301),(1644,73450730061794905893175443),(1645,130304678707373),(1646,124806650757288),(1647,8412557571359201657000),(1648,134156727894211),(1649,16711688361),(1650,111612980969628),(1651,544999334170386488),(1652,129205636915375),(1653,1012654900665982928595003260938),(1654,8670811983992216232071),(1655,133603213631658),(1656,101167352135827),(1657,1094477526137757831),(1658,9187582046078072463510),(1659,8412557569709464420508),(1660,5132063720527541468419681311613080),(1661,1053969871388590215),(1662,136903225057464),(1663,9298262511619103187123),(1664,102816686727315),(1665,1058448729051619497),(1666,74962256293718160435437736),(1667,1040432681274720431),(1668,69823878640316744065187990),(1669,127008760971415),(1670,133606165790750),(1671,76171514217785310546690228),(1672,9298280542513306992820),(1673,517946396499173398),(1674,616567892008974100318041473176),(1675,810742502202212376),(1676,824254950418882710),(1677,3959676945),(1678,1026919682631098536),(1679,1135039063264813231),(1680,6442835990),(1681,129204361732238),(1682,1089954680828477532),(1683,8929061902373466005673),(1684,131947905646622),(1685,1139547611231748280),(1686,58830046584863),(1687,98967590600800),(1688,66498447125093785481150608),(1689,10469466139),(1690,837755296490446875),(1692,1053942373731975182),(1693,8855256872087497941006),(1694,1022417732472455319),(1695,69520097465186833368743983),(1696,1094490720478617766),(1697,13087752347),(1698,1139544311555645621),(1699,62126769537071),(1700,35738154885145),(1701,544997684567400545),(1702,873792346222944394),(1703,9335115457474271305909),(1704,864776898751496248),(1705,102261024088078),(1706,16711983320),(1707,842274847426207914),(1708,138555110088899),(1709,1099011913835569335),(1710,1067480117562171565),(1711,96218609991815),(1712,9335151513212546351272),(1713,73449401720560870023807121),(1714,134156727787698),(1715,7584096285),(1716,6863017558368784269427),(1717,102816284008587),(1718,34458075586179676921987099),(1719,100617059377291),(1720,129204361502859),(1721,129207784300683),(1722,20106601885204116591857456178595725346),(1723,117570471175457090184601610),(1724,76171514199766513991082155),(1725,6510313489),(1726,11745411087),(1727,106115020071065),(1728,70730683680983610035609766),(1729,1121529912375124149),(1730,133603012305043),(1731,133603750527158),(1732,12953493683),(1733,282280555497136322123898503186),(1734,433331305990408097205903802502),(1735,62871226854311889036468360),(1736,1094501715594895495),(1737,139104933011676),(1738,130299712045153),(1739,9335137971074227364009),(1741,8929174493463661822102),(1742,8412557571358463312011),(1743,139104396075216),(1744,7158178974345274146950),(1745,8965680623106604359711),(1746,9298253517067185266882),(1747,55616380669045303061651592),(1748,139104060121269),(1749,76473745663674069454094493),(1750,9039895505144227512460),(1751,1080963976328511502),(1752,534848131166699065170480726152),(1753,132506990354601),(1754,3959808031),(1755,11677728792),(1756,1080992559939502094),(1757,100617059385513),(1758,65288783368158364753363089),(1759,6752183906659150979086),(1760,102261024219167),(1762,101167352111239),(1763,68915671624575129729958038),(1764,8117409660680814100507),(1765,93545240200359732375862656399881901963303197692256290),(1767,130304678666394),(1768,139102986346675),(1769,75264229273503114548084790),(1770,11141234734),(1771,3288653839),(1772,136905372598441),(1773,544755279586692096805764759696),(1774,1094503917571121322),(1775,1058458625931321514),(1776,128649034711066),(1777,960671696029278924051612762146),(1778,1058458625931436205),(1779,131951059804241),(1780,819734305408032822),(1781,1049439880529387670),(1782,1121523314097250473),(1783,995398333932773533),(1784,9298262516566905512115),(1785,6510280721),(1786,102816082665614),(1787,96218677125259),(1788,100617059377294),(1789,819740897712529422),(1790,972859990065512462),(1791,1139547609419391129),(1792,7158178969947429101702),(1793,63229100089386),(1794,75263602025642968384438417),(1795,9187577551825501847724),(1796,8965991420966634496134),(1797,139104395853997),(1798,76473450448210498852290754),(1799,76473450448206100000424093),(1800,9187564045424129376286),(1801,16617053857906804222961999335368351754),(1802,102265050751007),(1803,9335119933581074186256),(1804,8965680623106939904031),(1805,4464404830052677836822),(1807,102266259603487),(1808,6862891425685662310458),(1809,837755300987019325),(1810,139104059400272),(1811,9150404794861318774800),(1812,139104530112690),(1813,132505111437481),(1814,8412526041763025109131),(1815,133605830877331),(1816,16980418716),(1817,74960485190085164005523606),(1818,68726658179154),(1819,1134986277444886544),(1820,1135012665723846720),(1821,6442663950),(1823,128108541304966),(1824,66524816048183),(1825,134702188167317),(1826,864776894657323022),(1827,1139543212648317132),(1828,1022419930287661190),(1829,58830046584861),(1830,8633941019889576411200),(1831,66497819940297229111386126),(1832,9298239962829606625341),(1833,85772310036623),(1834,8892384600202501546150),(1835,11140325391),(1836,128649035137054),(1837,1116992767508578334),(1838,10470252679),(1839,50583038287903),(1840,1135039063196975200),(1841,14160846940),(1842,8412557569709867106472),(1843,1026923531458674856),(1844,8965991420967171367046),(1845,91812375379982),(1846,563016478237351961),(1848,6899861494274374975636),(1849,12483518599),(1850,128649303654459),(1851,684599923878322207),(1852,139101979648157),(1853,30238650343441),(1854,8486475166888049926291),(1855,1035927976296185903),(1857,128649303654426),(1858,85769088368699),(1859,32439284260889),(1860,684599923609690138),(1861,128649303654482),(1862,16913244361),(1863,116006866133066),(1864,1121528812863414441),(1865,601707776018715997392415760541),(1866,58830381899793),(1867,138554640146644),(1869,8412557569709195894923),(1870,2454453842597533747582325095989266),(1871,30239724134425),(1872,8966158058001943421085),(1873,9187564041576711397570),(1875,1080969473349247018),(1876,1080992560543703132),(1877,100065759461423),(1879,1080963976328511535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c4048ad90ffd 0xec00d858f129a 0xa3c276816f09a2 0x1a5402b8da508e6) (w 0x2aac43b8e7e81af 0xe52156c1931d5e 0xab41ca494d9bde 0x35c00d803b09a2)) (q (w 0x369423984ed0d2a 0xf0427440d780ae 0x12146ad42ad877e 0x2f24452469588f2) (w 0xbc27780c3028e 0x125c58789a103aa 0x13b46f7803b0f3e 0x356c2748427083e))) (q (q (w 0x15c6d286951292 0xa3c23980d7057a 0xa3e145827081af 0x216c3ed8b8b0edd) (w 0x11ce27a8838884f 0x13d473f8c7510ed 0x2ba43f9447388e6 0x2b6421d843d087e)) (q (w 0x1fe43f484f509ee 0x39c243bc7eb0fca 0xb047498cdd151e 0x205c55985eb1356) (w 0x2bec23c8487090a 0xab4120835109d2 0x2acc4d58d14890f 0x222a452c479090a)))) (q (q (q (w 0x229474b488b856e 0x13b4243801b1d46 0x35c3128877055a 0x13442e7816f00ae) (w 0x2bec24283fc890f 0x25f61568e8d09d2 0x8842138ad91d55 0xd442c2801b0076)) (q (w 0x121c4be84250832 0x5bc2e784d110ee 0x15c6d280d70c4a 0x13a457d88c6890f) (w 0x15c6d28e8d01ae 0x1fca43bc487055a 0x267e3cf88c795b2 0x5bc26887e910ee))) (q (q (w 0x289e5588ae490ef 0x121440b8ab31c0d 0x28ee3cf84e908f2 0x28ec14ec87f0539) (w 0x309a513c2ad144e 0x18346258cdd1bde 0xec239849f07fa 0x10641a885811bca)) (q (w 0x21dc513897d084a 0x35c27684d1090e 0x11ce02b8da51d1a 0x3a445f085a115b5) (w 0x5bc3f484d10a9a 0xab402b80d71d46 0x13443f488c708e6 0x34045ce42ad82de))))) (q (q (q (q (w 0x16146f28ca119e6 0x109420c879f0b02 0x35c156869509d2 0x1d7202bc47300ae) (w 0x10f474e40d793aa 0x17bc06a84f709ea 0x13443fb879b121e 0xab63f887e90fd6)) (q (w 0x11ce3f886e50d79 0x1fa2243c3cb0eb9 0xdc463844e9945e 0x182427488f10c7a) (w 0x2b4c57d8b2c89d3 0x182423984e909ce 0x15c2e784d1055a 0x1cfa156c16f0fda))) (q (q (w 0x5bc3f487f1090e 0x1fa4268899e88e7 0x1674463448782de 0x121c27584850cb2) (w 0x1fa4243c05709a2 0xe0a274c16f055a 0x30a446344ed85b2 0x15c26884e915a6)) (q (w 0x5bc3f482ad0fda 0x219c4ea8772855b 0x4046c544e98ea2 0x61c63083dd0942) (w 0x19c235ec4f709ea 0x150404b809d0202 0x8402c8bdc90ef 0x275c2f7837b04da)))) (q (q (q (w 0x3441c5869f1bfa 0x1e6c4ac82ef01f2 0x1e9c14c426d861e 0x211c10286810d36) (w 0xe2c1bd83770f72 0x1db40a589df071e 0xadc1368799108a 0x38a423f84fb0536)) (q (w 0x1e7c2758485102e 0xc3c268895d0b6e 0x10f421f8e9c84db 0x1af427b84f502a2) (w 0x1d2c39a87470f36 0x173c268826d0e92 0x5bc4c684d109d2 0x9b6156805709a2))) (q (q (w 0x275a1bbcbaf1171 0x179c27d8be90442 0x1d321bdc79b08b2 0x13dc22082d313aa) (w 0x13441368b4f1d52 0x1cf41e5875a84db 0x2b643ed44e98fa2 0x9b427487d88d03)) (q (w 0x13a6653805684db 0x295a281c53f0a05 0x1af602b8e310556 0x1d343b78a9d0e59) (w 0x1d2c2cb837c8e97 0x1344674803b0036 0x1a0634087d086fb 0xab426886bd06fa)))))) (q (q (q (q (q (w 0x1af4563437d84da 0x9b41be87ff09a2 0x20f42cb883884db 0x20e40ef850286fb) (w 0x1cec12e4597906a 0x156401180070466 0x7e46158cfb0aa2 0x1402011c8ed1c12)) (q (w 0x2aac1be425d8dae 0xec00d868704ba 0x13dc745425d8046 0x30cc21d849d08b2) (w 0x1c2af85cb1256 0x1b946a284d1180a 0x17cc318437d879e 0x239441c888106f6))) (q (q (w 0x3aa21bdc837107a 0x43c24e84590f36 0xdec1e78aab096e 0x2b4c12e8e0906fa) (w 0xab4136805711da 0x3a7c395437b89a2 0x27c42c7437d8eda 0x1b941be85018f36)) (q (w 0xdf428087d886fb 0x1b941bd803b0036 0x23b456984d104ba 0x97602b826d055a) (w 0x37d46a28d5f000d 0x382401180a50dca 0x1564271402391da 0xf34282888d1a8a)))) (q (q (q (w 0x8bc555859686f7 0x6c1bd8c290d02 0x2b0c04a8ce90076 0x23b456984d104ba) (w 0x8be02b826d055a 0x6c2808ae31555 0x1bdc01182d50076 0x1ffc40383ff1496)) (q (w 0x167456340238ebe 0x3a7c38e425d91f6 0x101c12e803b0036 0x1ffc3af80231586) (w 0x23b4569822f0f96 0xab413684e709a2 0x178c224402380ae 0xffc3b6422f88ca))) (q (q (w 0x10dc21980a104bb 0x2e41e2827f0076 0x84c2e585390876 0x38a415b87930aa6) (w 0x23b40cb879f09d6 0x9b61ca8391068e 0x9b416acaab169d 0x15c156802309a2)) (q (w 0x107c48382d484db 0x9b43728a8109d6 0xaac02b88ed09a2 0xe445f588d684db) (w 0xab4011826d0036 0x29445b3426d80ae 0x9b426883950326 0x8c13683db0046))))) (q (q (q (q (w 0xb564768a5684db 0x39742328c6917d9 0x38a41b08449097e 0x109422880c086f7) (w 0x58c031858500d2 0xdf6155836319ca 0x107e2f0857b0cb1 0x13ac20c84250b01)) (q (w 0x8641be45019502 0x107c0cb8d610722 0xadc16083950bc2 0x6c28082ab06f6) (w 0xaac27482d519d2 0x9b402b82ad0046 0x35142bd8da886f7 0xfe410b803886fb))) (q (q (w 0x19542f3848d092e 0xf4054841f0156 0x11c0b9819306c6 0x22e43c98395079e) (w 0x2b4c273894d056e 0x33a4561899b11da 0x8c136837b012a 0x1d92011c057055a)) (q (w 0x20dc41c86fd0ade 0x78423f88a4812b 0x2fac67b41738c12 0x12e46ff801b1356) (w 0x18241568e3102e6 0x17120b9c0570046 0x397408b426d8aba 0x7841fe84790c92)))) (q (q (q (w 0x332c1b18b8f0556 0x23c44d583330676 0x1964476842515f6 0x1824156817311d6) (w 0x6a0b9c0570046 0x31dc372899917d2 0x2bec31e85550ab6 0x33721bdc60911da)) (q (w 0x2f142d2857b181a 0x139c6d589a906f6 0xdee4768ad30c12 0xccc6658ab106c5) (w 0x2b4c6d589a906f6 0x18240b98a4711da 0x8e02b82ad0046 0x113c5718abb12e9))) (q (q (w 0x1d0c6028be082e7 0x1b94542851f0222 0x292c37a844f02e6 0x1fa43f887f70eba) (w 0x1fa43f883ff118e 0x13443f6847315a6 0x5ce011805702de 0xab6277806f19dd)) (q (w 0x58a1bdc2bd14f1 0xab459c837b0226 0x10946c88a411a9e 0x58a1bdc69509d6) (w 0x1b9471784ef055a 0x15c275879f06f6 0xdee01181730d2a 0x33cc124801b1325))))))) (q (q (q (q (q (q (w 0x39a467782ad183a 0x8c0b982bd06f6 0x5bc3f4848702e7 0x231c614805686f7) (w 0x1fb43f4837b15a6 0x5cc02b816f09a2 0x26840f78b0e86f7 0x353c1228cf715d6)) (q (w 0x109420c83510b0a 0x38c42808ca709d6 0x15c01188cd0d2a 0x7bc1be834886a3) (w 0x45467989a103b2 0x139c64a8e6919de 0x15c0b9837b06a2 0x2a5427a41738046))) (q (q (w 0x8c0b987e90cf6 0x12720ecc4d102de 0x1b94298837b897e 0x44c7178b1b064e) (w 0xaac224822f1a02 0x253434a82bd03c2 0x76415e805702e6 0x4544ce41138046)) (q (w 0x37bc7508e69199e 0x44c466824106a2 0x5cc0ec82bd06be 0x1272089c02300ae) (w 0x18f41b883e91cc6 0x139c5698afb11e2 0x13443f880d70e7e 0x1fb402b81130c12)))) (q (q (q (w 0x15345f040d782de 0x27445698afb1352 0x5ce3f6860909ce 0x44c6cf887f16d1) (w 0x44c0b987ed00ae 0x7660b780570046 0x329c0ec889107f9 0x5bc06b81730556)) (q (w 0x15c08986090046 0x364415681ae81af 0x18246ad84651786 0x328424788f082e7) (w 0x356c0b986e5119a 0x35c3048bc3057a 0x8e02b80230226 0xbbc31980f908bd))) (q (q (w 0x1df41d1896700af 0x2400780131366 0x179c2f985f10536 0x35e41583a9074e) (w 0x15c00a83050731 0x207a089c3ff1496 0x13ac3b181130b02 0x182441580d71026)) (q (w 0x1df414d85f30caa 0x6344d985f10bce 0x4c1d283b30fce 0xe9c1d183b5001e) (w 0x5bc01183a90012 0xc0c60e8cac8047 0x44e595877281af 0x343a0b7c6ef1749))))) (q (q (q (q (w 0x313c659854f0b56 0x337c60682fe82e7 0x3004180418d9b8e 0xea0ecc18d03d2) (w 0x15745a441e184fa 0xd461d48ce0845f 0x280430485a90786 0x34fc3e4437191b6)) (q (w 0x106e26e841a86fb 0x34a20fc1df05e5 0x374079445f813a 0x26aa079c48b0bda) (w 0x3a143ae44738c16 0x2a4439f44798eda 0x121e017820288ff 0x2f8a245c2031949))) (q (q (w 0x9f2247c3390666 0x34d2274c27b170e 0x3002280c1871112 0x12a42a0451f8af6) (w 0xb8c19f45598946 0x165e26985988b1f 0x17161918a250c81 0x662158c2b119e1)) (q (w 0x1aea2f6c0c100fe 0x10542df464988d6 0x1ed2223c44709ee 0x16fe32186410ab6) (w 0x1a0621e84d509ed 0x492343c41708a1 0xcb474885c71682 0x2e8a34ac1c70aba)))) (q (q (q (w 0x33402f80210412 0x62c0c4827504e6 0x17b4062402185a2 0xb4630a8a208413) (w 0x861c780210719 0x3ec08f80cb030d 0x17b6040888e8197 0xe5c19b833117bd)) (q (w 0x1af60058ca8872f 0x4c60bc8131018d 0x3d23a1c32117bd 0x5f424182dd025e) (w 0xd8c1b0806502fe 0x16123a5c1610016 0x28c6fa479f99ca 0x1ed619682fe8f4f))) (q (q (w 0xd23dcc2230ffd 0x2bf433e403583f6 0x205e12a87728fdb 0x330220cc419080d) (w 0x9f243fc00d000e 0x303458c48919752 0x231e2a78b16914b 0x207a466cb57128d)) (q (w 0x2c1c28548d79136 0x23c62ae8905143e 0x226e2ce889b1875 0x23ee2c084170155) (w 0x160403984190cb9 0x30e2039c59d12b6 0x2416196841983d2 0x53245ac8b5071d)))))) (q (q (q (q (q (w 0x104063414d89ba 0x68c0d385768083 0x3f42568352920f 0x13740a58187136e) (w 0x251e296827a921f 0x2536052803f0189 0x3140ba802d0279 0x1dba062c03f018e)) (q (w 0x5d639a87651ace 0x163e31e858f0c85 0xbc2327c58b0c9d 0x301c68f495d9bae) (w 0x9f4243827a92eb 0x19b6067866c890f 0xe2c17682f106f2 0x25f61c782950522))) (q (q (w 0xbb417882cd0cd9 0xe3c14a82910716 0x73430b8c208cdb 0x26664ee8658931b) (w 0x2a5a4cdcda917e1 0x2d2c015499d841e 0xffc2ba499f9966 0x27c65a185ca93a3)) (q (w 0x344235805d0d51 0x746308a4f139e 0xf740a481870312 0x24fa02ec4f709ea) (w 0xd6402d801d044e 0x24fa02dc1870312 0x83400c825905ae 0x4841c780cb023e)))) (q (q (q (w 0xdbc32940cb8316 0x8362828b7e823f 0x379c113c3ff1491 0x27da16bc70710c6) (w 0x18cc10783e108e2 0x584362446b8c62 0x32c1c5493f82be 0x1dbc0c5818700b2)) (q (w 0x2024424879d1042 0x273e119835e8197 0x32e404831d0195 0x1f8a50fc08b0315) (w 0x1dd2512c7f7061e 0x55c3f949319262 0xc141c888e4944f 0x28ee152835a945f))) (q (q (w 0x2906139818b0f5d 0x293e1c882331aad 0x19bc1ab8369037d 0x4040818097127a) (w 0x622337c1870312 0xc1c185836b0cee 0x62c1c7838d0206 0xd5c1b4866a8cef)) (q (w 0x378a52bc1831aee 0x295c0c382ef029e 0x25c04e814f927a 0xe3c33b836b0616) (w 0x96402d430b871a 0x404185866f0372 0xd341c5405b830e 0x6e6103820b05da))))) (q (q (q (q (w 0x394a022c0450281 0x2dc09f420b81ce 0x28421c434d8282 0x19de4e2883e8cdf) (w 0x2e7a0b3c16705fd 0x295e034800f005a 0x159c1dc83f3117d 0xfce15782bd1a22)) (q (w 0x22c07c818b0d61 0x2f3448a48bf8576 0x9fc15d86b101f2 0x170a45fc8bf05f6) (w 0x24bc47d45c3830e 0x246648c8834922b 0x22fa497c41d18dd 0x124c32048bf822a))) (q (q (w 0x2f4448b85d90be6 0x1dac3c982390ee2 0x34444cf855d0a12 0x249c45f82af0536) (w 0x170a48bc2bd05ee 0x51c03885f30b0a 0x8e46ce87790cb2 0x9540e385ab18a2)) (q (w 0xaf414d8771122e 0xbdc49388bf01f2 0x71c5938d9c8ef3 0x11342e64917924e) (w 0x4ac4c8804f0b52 0x3a4431f821f07ea 0xabc48b87930aba 0x3c00182fb01f2)))) (q (q (q (w 0x1de417b8927117e 0x3e42c88186809f 0x15743c982390ef2 0xaf4157804f1a22) (w 0x13e45f82f7124e 0x4ae6f88dad19fd 0x22fc11f82fb0501 0x119a226c8bf14ae)) (q (w 0x113401d447b88f6 0x5fc00d80f4889b 0x190c2b08ad30b23 0x139c3a54779924e) (w 0x308430a877915f6 0x36741b181c700ca 0x249c0078ac302c2 0x2f342e187708e97))) (q (q (w 0x170c0b687348b87 0x379c5e6838d09ee 0x31c43c80950446 0x8741c8801b0332) (w 0x16bc21487931506 0x3e415782bd0536 0x13c2268267124e 0x190c61886410be6)) (q (w 0x51c2e1416d85ee 0x31dc1e183630aaa 0x3c07c829b02da 0x190c32086150be6) (w 0x99c157874b0926 0x22fc0278927089a 0x5b617b82bd0576 0x2c0c2d184f30f25)))))))) (q (q (q (q (q (q (q (w 0x190c007865d02da 0xabc24986410c2a 0x5b617b88bf124e 0x170a111c2450f3d) (w 0x13ce32085f31506 0x38ea2e1c1890edd 0x1d922e1c5c315b2 0x2843bcc76f15b2)) (q (w 0x9943c945c38b86 0xd8c0a3806309e6 0x195411180f90536 0x5b449384930c82) (w 0x13c22682670e96 0x22fc15d82af05ee 0x2f245204223857a 0x158410e83c3135e))) (q (q (w 0x884035835d1b3a 0x190c30a816d0446 0x3c07c84930c82 0x113417b8927117e) (w 0x28b4320416d809e 0x13446f88d210447 0x5b417b844d01f2 0x4bc24180f489e7)) (q (w 0x4ac0bf817d0c82 0xd8a095c2af0576 0x13cc0b0812b00ca 0x4ae17b816d117e) (w 0x4be11089351d4d 0x4bc1b181470b85 0x4ac00d8199125a 0x99c45f821d0722)))) (q (q (q (w 0xbdc688804f089a 0x4ae15e816d055e 0x4ac1f9850b1a15 0xbdc02782fb057a) (w 0xb4c2dd412b82da 0x16240c3876f0eca 0xd8c0a380710b0a 0x344429e812b048a)) (q (w 0x3e415782bd02da 0x13e02782f7117e 0x4ae437828b101d 0x4be23b847b0c81) (w 0x1d940b0c6750ef1 0xfce33a876482db 0xdfc3b78d470ebd 0x11363af87350eea))) (q (q (w 0x11de6f38cb71071 0x1dd223dc3ef0d0d 0x1dbc3b2875f0d66 0x9144a883628907) (w 0xc03c83f089e7 0xcb42ae8d1080f3 0xc046848c448ac3 0xaf43c9832d0ac2)) (q (w 0x1ef22b0c04f055e 0x1f143db87c11a96 0x15cc2fc82248b87 0x3f407d82870c62) (w 0x20dc48c8881030e 0x20c441d87231072 0x2f1c408883d0eca 0x142c0a38cab0b86))))) (q (q (q (q (w 0x266c5f78c730b12 0x71c18282f50652 0xaf462b8a4f0036 0x284433142258722) (w 0x127c25684a51376 0x2f3400b863301f6 0x20fc391878d0bea 0x1d94418878b1076)) (q (w 0x31d45e38bc9107a 0x243c3198b351d36 0x20ec41f87230bea 0x20f43b288310f16) (w 0xaf414d803b178e 0x73c0e382af0576 0xbdc1828a4f0036 0x89611283910652))) (q (q (w 0xabc47689710f25 0x3e40c54287844a 0x215c4a08d168577 0xc9c1928d2f198a) (w 0xabc15e8391060a 0x15822e1c287044a 0x170c31283291762 0x212a112c225050e)) (q (w 0x233c4218c9f16ba 0x1c9c5e384ab1936 0x73c28b88531066 0xc9c18286cf0a2a) (w 0x293c73242878722 0x326a2b0c325063e 0xc9418f8d2f178e 0x20ec27e85728b87)))) (q (q (q (w 0x24b232acb97106a 0x29bc28580350f22 0x20dc32a883f0b9e 0x8841b08bc70476) (w 0xa1c2b085c306be 0xd63678391044a 0x20ec63c84fb0ae5 0x20dc1108995006a)) (q (w 0xd7c11d831f178e 0x89414385610b86 0x127201ac6cf0722 0x22844d089890a62) (w 0x332472e84bf01d2 0x183c6f782ab0892 0x23d432c8bf10cba 0xd841ca832704c2))) (q (q (w 0x15842e1835f063e 0x1b3c1c88225050e 0x31e42968b728ae7 0x198e2fa86308cab) (w 0x249429e86551076 0x15cc41f80350b8e 0x98447a8305178e 0x1b3c2b085c306be)) (q (w 0xc94112831f050e 0x2f1c41e40358722 0x158401d86cf006a 0xd61128391050e) (w 0x3204112c0230c39 0x30e2143c6590cba 0x2f8a18fc1e9064a 0xa1c4b885191902)))))) (q (q (q (q (q (w 0x2a5445887108ac3 0x1fca2b9c4f90956 0x15ca2e1c7ef1a96 0x9f404585c312c6) (w 0x16ac6ae8261064e 0xa1c2c485610722 0x131c3a84287806a 0x1c2a2b0c08b18ea)) (q (w 0x9f43b985610ade 0x1694130886d10ce 0xa1c01a87f70b56 0x73411286588ac3) (w 0x3312112c5610cba 0x89414389711902 0x1c2c68d8772844b 0xd43fb83950326))) (q (q (w 0x214402e8772850f 0x21d426b87a51052 0xa1c01a87f70ea2 0x356461c4287844a) (w 0xc960f483251a4e 0x12ac5f18c9f0c09 0x2b6442545619a2e 0x1584193854b193e)) (q (w 0x320419287ab09ae 0xd401d8225050e 0xd433d8a94864b 0x8dc37288bc8ac3) (w 0x9fc13e81f705ea 0x135c2b084f48adf 0xd401d82250ff2 0x1cbc36a872a8ac3)))) (q (q (q (w 0x2914255888709ae 0xc9c2b78ca30d42 0x7dc1308237060a 0xa1c13f827d0722) (w 0x1c422b7c1cf044a 0x13d425588b10cf6 0xa1e2b7808b050e 0xa1c2b9c4d71221)) (q (w 0x15bc0458225006a 0x89601d83250ac2 0xa1e21d85c91bcd 0xb4a192c44110dd) (w 0x328a2b0c43b0b92 0x15be13f827d04c2 0x170e36782670449 0x131a302c9e30e35))) (q (q (w 0x12b447346558116 0x163431a8661094a 0x8dc41b809713a2 0x3ec00e827d0442) (w 0x204426389e10116 0x12963f4878b1062 0x1d942528c8b0e8d 0x1c8c41e87e91102)) (q (w 0x22c4588764894b 0xc9c25281f704fe 0x1fa441c8391060a 0xc9e36780350b86) (w 0x20da252c1cf0add 0xd46a944ad9832 0x1b3c19384a50116 0xc9e2e187650b86))))) (q (q (q (q (w 0x106e2c083fb0835 0x1fa2252cc811a5d 0xc7c25244c794aa 0x152a18fc3271026) (w 0x18941948bb112e2 0xc7c1938267044a 0x55c1ab42259902 0xc9e5e38764863f)) (q (w 0x59a194cac50fd1 0x2f1c6e0416781f2 0xd4112803b064e 0x21bc591874c806b) (w 0x237c6b58cc8844b 0x32cc25d833e864f 0x73464e860b14d6 0x37d401d44a5838e))) (q (q (w 0x208a25dc08b0142 0x123c1c8456f918e 0x170e13e858d8466 0x19ee5f181e9188d) (w 0xc020b3c167030d 0xe9c4d9404f809e 0xbf2343c1ab035e 0x1b6c56c404f809e)) (q (w 0xcb402746a18882 0x146466546b383de 0x1b5630485e68d9f 0x1af2084c3210211) (w 0x137472546bd801e 0x1b6e0e587ec89bb 0xa72393c8c717d5 0x71c03c429d993e)))) (q (q (q (w 0x1d2e4768c3a80f3 0x16523bcc3391971 0x74c43f45958972 0x3ae0758e7c83a7) (w 0x26722dfc3a70b7d 0x63c062479f8a1e 0x129646384a4818b 0x1a52026c3b90099)) (q (w 0x71c6c646958396 0x1ef61c38dca8f6f 0x1f0611b85a11185 0x1de23e2c98512e9) (w 0x7340b94779838e 0x1fb61918b1282e7 0x260a026c44f0099 0xcc4003484389ae))) (q (q (w 0x28401d4331866e 0x215e1db856290a7 0x1d6a43fc19b0289 0x63c05e48bd92ca) (w 0x204447813c917f 0x243e24d83009187 0x175626785d513ad 0x22c0508d230075)) (q (w 0x213c0118656922f 0xbf228cc51b0a32 0x326400649279726 0x53439a400d89c6) (w 0x258e0ea804e89c7 0x1bf203cc06900f1 0x6740bd4227844e 0x25c6458847e92cb))))))) (q (q (q (q (q (q (w 0x1364266497582ea 0x1cd43ae8d3307fe 0x260e4b887650eda 0x11e6496897108f1) (w 0x26263b28a030ee5 0x1dbc50085ab04a9 0x13643b28ad91312 0x1d924c8c7650e6a)) (q (w 0x182c079499b9362 0x3274079c6e508c2 0x3a443758be512a6 0x1dbc21d844315de) (w 0x127c2a68ad909ee 0x25ec26c87631336 0x1cd401189910eea 0x35224cdc7110eca))) (q (q (w 0x2be24cec75b06fe 0x272c5f28e1101e6 0x13dc3b7843b045e 0x1d7c6c1876315b2) (w 0x25ec26c899b133a 0x1cd401189910eea 0x26c424f87110eca 0x1c443b289910eea)) (q (w 0x255c4af40f38046 0x26460fb853a845f 0x9f24cdcdd10f25 0x35cc0d6499d92ae) (w 0x141423285e91856 0x308a4cfc351137a 0x126465e422f845e 0x714446824311fe)))) (q (q (q (w 0x2b746ac8465092a 0x32640e686130c22 0x2dea309c5051856 0x26be620800d0aa6) (w 0x3024106898118f1 0x3468282370f8a 0x171a4ddc505135e 0x324c2c2451f8a3e)) (q (w 0x168411b87c10b92 0x22e471483c28f83 0xf446438baf0b52 0x7b42e38b6f079a) (w 0x2aa484c5531212 0x23ec2e449bd8b6a 0x28421b49e18b3e 0x22341e28a370876))) (q (q (w 0x168401d800d0aa6 0x3941de80ab135e 0x21e45e48dbe911b 0xd43dc89c90412) (w 0x26ec161801b0076 0x71c005895709e6 0x16d4228849b080e 0xee4446889d151a)) (q (w 0x2a0456b89a70782 0x3ca446c3bd0156 0x6c01d80f9179a 0xf4c13e817f093a) (w 0x2dfc001895712a2 0x8c2da8c3d04c2 0x11842f384891502 0xee444683bd0156))))) (q (q (q (q (w 0x3e45e645b5942a 0xc1e9849d135f 0x91a508cb7f1377 0x26ee1338a111376) (w 0x1dd43b98e6d0eb9 0x6c4dd8a118e22 0x26ee01a82670f72 0x6ac17b80310939)) (q (w 0x7a46b7827f1872 0xaf44dd803b1b76 0x118456b8a81076a 0xee44d3888d01d6) (w 0x16d42d0800d142a 0x1dd22dac3bd0156 0x25ee388876512f6 0x193426b8bbb04ed))) (q (q (w 0x1ccc07f87e09377 0x2845e689bb145b 0x16245ea822112f6 0x2ac117803b0036) (w 0x223407585b51742 0x2a0450a83bd0772 0x179c2f98ad7134e 0x253c3f045b588c2)) (q (w 0x223641f88750e66 0x1c8c41e83131689 0xfcc26b87d11377 0x293e446864d1483) (w 0x2956018803704fd 0x2fa252bc10f093a 0x295c0d68a5f847e 0x223253cc0eb0036)))) (q (q (q (w 0x26ec3b2488d9482 0x2aac21d87449377 0x26ec3e8474589ee 0x29e444687451483) (w 0xa6c1de83b51742 0x11842f385f315ae 0x269c0758a810b6a 0xc7a53cca150772)) (q (w 0x20fc3f487ff06de 0xc74319431f8eca 0x135c3998a45101e 0xf4a3a2c745102a) (w 0x6c088849d14aa 0xd415e831f0e8a 0x28541de83b914f2 0x17cc4d3829b15ae))) (q (q (w 0x2a042da84610bce 0x7dc5d781ac8e8b 0x269c1da8e2f14f3 0x2a0e3a2801b1856) (w 0x29c1a6821b0681 0x1d4a1a0c53504fe 0x1ea442a87f900ba 0x2434710405d905a)) (q (w 0x5d4542c05d159a 0x24b40898e4d0b96 0x4fc028818f0176 0x7b42978bf90282) (w 0x2c071849d0682 0x6c6158a831742 0x269c14d8a150772 0x11842f3848915ae)))))) (q (q (q (q (q (w 0x2ee3a28a810b6a 0x293a1a0c07f02fd 0x2aac14d888d147a 0x2b5c4d3829b111a) (w 0x2a0423085e70be6 0x18c0c04a3d8176 0x2a4a0b2c16902ca 0x293e05d8a8115ae)) (q (w 0x3cc01d80a11305 0x28c63383489507 0x6b468588cf174a 0x1fe2467cc2b03ee) (w 0x1fda546c7751b6a 0x13d254bc71b063a 0x233c01d897b0ba2 0x2b5c4d383b5149e))) (q (q (w 0x38bc05d87451502 0x135c54640bb947a 0xec6158a788ba3 0x28f471780bb0ba2) (w 0x1d144d38a81076a 0x233e1a283908177 0x2aaa51ec97101e5 0xa6c44688cf16de)) (q (w 0x16d42f385f315ae 0x2ec01a8a810e8a 0x1882467c461134e 0x9f429786cf0b8e) (w 0x6c45980a704fe 0x293e1ed892d038e 0x293c4b7824b1719 0x38c24e88cf0036)))) (q (q (q (w 0xd45d080050016 0x2a0450a83c10176 0x16d423089a715ae 0x6440bd40bb8e8a) (w 0x22844dd814d0e8e 0x1fa401a8ba10fa2 0x1ffc1b78356919f 0x20fc3f48157119e)) (q (w 0xa6c01180bb0eca 0x179c2448ad7134e 0x1d1a05dca8108c2 0x6c6158a6d1c12) (w 0x20fc41b87d11376 0x2b5c14d83b50eca 0x2ec15e87450b6a 0x22e2467ca81134e))) (q (q (w 0x1d141da8c2b14be 0xd8a4ddc9a70176 0x1272481c2391206 0x293e1e8853b0066) (w 0x25ba53ccb6f03f9 0x154c74d80f31206 0x22e45558a790a6a 0x6c01d888d149e)) (q (w 0x2ec15e88cf1376 0xa6c2f985b50e8a 0x2a044d38ad70bce 0xf041da8461142a) (w 0x7b45f5896e8177 0x28fc24a853b1756 0xaf45b180bb1ab2 0x1e4c66b8aaa876b))))) (q (q (q (q (w 0x7b448983768783 0x1e4a1e0c3c10b6b 0x1d1666b85a914a6 0xe8c1e683c31556) (w 0x2ec01183c11756 0xf061da82bd16c6 0xba41e1822f1759 0xba615e8b630176)) (q (w 0x178c1e68b330939 0x2d8c011865b0786 0x233e1898632911b 0x233c481cb090fb5) (w 0x3a7c3b9496f8956 0x21ea4d3c96f0fbe 0x26ee395872d07fe 0x25bc26c8e090ea1))) (q (q (w 0x17cc4dd89a70076 0x22741e284950bce 0x45c5b1888d076e 0xf0a4b7c2c1057a) (w 0xba44b78ae30e8a 0xed45b180bb0046 0xe8c1bd42e98782 0x2ec17483b1074e)) (q (w 0xba616082bd022e 0xd441bdc6370939 0xed61d383a3162e 0x2eaa1bdc37b0bcd) (w 0x2d8c341879317d6 0xb0415e8117076a 0x51c03c8a7a8783 0x66401d823906c6)))) (q (q (q (w 0x14bc31c86890722 0x1e45f58af080f3 0x3cc1e084950bce 0x1e4c1da88b91d36) (w 0x2d8c08b82e90d06 0x36c203cc2c1057a 0x3a6c72187a700a2 0x14cc58888b90936)) (q (w 0x12e42c9801b162e 0xba65b186830f26 0x1e9c721805110fd 0x1e4c00d83911d36) (w 0x20bc36086c4876b 0x14f431c83b50dc6 0xb042f386d505d2 0x1c9c3e284b90b26))) (q (q (w 0x6c5b186830f26 0xe9c5f542e980f2 0x2d8c341879305d2 0x2faa174c0790036) (w 0xed63c9801b001e 0xe8c6ac8cd71139 0x1e4c1da88b90762 0xba403c8b630046)) (q (w 0x1e603c801b0b6a 0x6c11f8b8d0769 0xb0403c878d16c6 0x3a6c48e818685d3) (w 0x3fc160878d16c6 0xaf43e882e90e46 0xbba1dac0790eca 0xed4341883d0626))))))))) (q (q (q (q (q (q (q (q (w 0x1f44174872301fe 0xaf414d80790eca 0x75407f86be80f3 0x372439e42e98a76) (w 0xba425d8a910312 0x1c3a174c2bd0046 0xba40508e4f1522 0xb0405d80f50046)) (q (w 0x14ec5b181f30f26 0x30ac00d803b07a2 0x364c1f941f380f2 0xc4c08d877309ea) (w 0x1d6c174c2ed05e6 0x75475581f30e22 0xf4400d803b0a76 0xa6c15e80791856))) (q (q (w 0x331c68640798046 0xed61f1836083e7 0x51c1da8af70995 0x336c32e43b586c2) (w 0x17c422c83b48783 0x8321dac0230782 0x20da1f1c9510476 0xf8c1da85b5998e)) (q (w 0x85c5aa8361028e 0x116424a85330a76 0x1e65b180790be2 0x5a45d58235151d) (w 0x2a943af43b59ce6 0x9f21f1c75d0eea 0x16ec513406d80da 0x34341f9879a8d7f)))) (q (q (q (w 0x7ca35fcde70d7e 0x10ac2c486bf0312 0x1d404580a3007a 0xc03e8bab00da) (w 0x14cc10b8b550a7a 0x27a40f9406d8a76 0x55c26b80be80eb 0xb4c54f407d8712)) (q (w 0x2fe68687750ede 0x153c05f807d00e9 0x70a03ac53d11fa 0x116461589d900da) (w 0x18e417f83b511fa 0x164c1e184970bd2 0x85c5aa854f0176 0x125429d8b630a66))) (q (q (w 0x1e42f883a708ca 0x1d401d406d8046 0x1254299845900da 0x2d32036c0790be2) (w 0xa406d820912fe 0x6c01d83911772 0x101411082370356 0x1b44aa8ddd082e)) (q (w 0x164c1e185e90c72 0x85c5aa854f0176 0x125429d8b630a66 0x1e42f883a708ca) (w 0x8dc2c8874680db 0x37742d3841b083a 0x20fc0ab85b512aa 0xed403687650fd2))))) (q (q (q (q (w 0x23f431c83c305fe 0x1e405d80230b26 0x119424b8459074e 0x14cc10b8b550bd2) (w 0x17c424a853b16c6 0xbfc00d834880db 0x331a03ac03511be 0x1fa441b807d82ae)) (q (w 0x165c4f640bf8eca 0x1f440e88631cbe 0x13542698d7481b7 0x1d6c3b98e590c62) (w 0x7ce3b087550ece 0x110455f83090d71 0x1f243f983ff0c62 0x1dfc3f587f10fee))) (q (q (w 0xf542a881f301b6 0xf0a0f9c53d0a3a 0x191412781f3177e 0x14cc10b8b55017e) (w 0xe9c22c84950a76 0x14cc29d821700ea 0x31e45818497092a 0x14ec10b8b5500da)) (q (w 0x17a424a85f30a66 0x2d8c05d80230be2 0x2f24458406d80f2 0x5fc0608075811e) (w 0x8f403388ff1862 0x3944aa895112ae 0x1a4060819c817f 0x2a0c072c17f0302)))) (q (q (q (w 0x6c01182631862 0x6c54141f3806a 0x5fc03782648613 0xc2403d802303e6) (w 0x2ec07a8c03017e 0xe9c0fd82f5141a 0xec5b181f10f26 0xb0c29d81f70036)) (q (w 0x1b424a853308ca 0x223205fc02300f2 0x16bc65582fb167a 0x19740e38b630b56) (w 0x243a0f9c0230c12 0x7ee29a853b0c72 0xed6248852f0c85 0xed4202c37b0a65))) (q (q (w 0x179c0fd82fb05ea 0x7c4685830083f7 0x188c0f9879304de 0x1b45b180bb03f6) (w 0x26ea0f9c0bf0bce 0x2e3401d8a41134e 0x321432e41fb8496 0x154c10e814103f6)) (q (w 0x361c2f9829b0f26 0x14ec1e285350c12 0x361c38b83c3177e 0x86c5df87928837) (w 0x14ec1e184910836 0x2ec01187170a6a 0x3740058d8716c6 0x1e40f98ba101c6)))))) (q (q (q (q (q (w 0x106e05f85e700da 0x7ea2a8cae31c19 0x6c12383c5041a 0x71c10b81ed0a66) (w 0x1e4c5df888c83f7 0x182420d855103f6 0xa6c5b180bb0046 0x2c6c385e70be6)) (q (w 0x2fc0f98ba101c6 0x28f20fdc06d00f2 0x2d4132441b8116 0x1fca05ac0a704f2) (w 0x1fa43fc87f11086 0x275439f435586aa 0x3cc50c85338fe2 0x88412f817f125a))) (q (q (w 0x2d601180b504fa 0x98c13e817f0835 0xcfc1ca80b50d9e 0xe2a05ac1fd0046) (w 0x5d42998a07121a 0x2140bf441b925a 0x2d4588841b0aa3 0x83205ac3050046)) (q (w 0x16b42e34591846e 0x14bc1da8591016a 0x391205ac49103fa 0x3cc1aa8a65121a) (w 0x2e4110839502f2 0x20c1a6842b04f6 0x1cec13f808b014e 0x28f2041c40b0046)))) (q (q (q (w 0xec2a889310142 0x20e01180830036 0xe4402982091d4d 0x88400d803b015a) (w 0x2554106859108f6 0x14d42a786390106 0xf0c2028491016a 0x28fc34185930f26)) (q (w 0x228406e80e303f6 0x361c5d080050016 0xa6c05f85e703e6 0x2ec5b1807900da) (w 0x1134458837c80db 0x3d40bf88791792 0x13cc4a889571b1e 0x98c1c88b7f0016))) (q (q (w 0x33f41fb80ab0d9e 0x6c0e38567076e 0x10a42c040798076 0x2e1449a892f0112) (w 0x87411081991d4e 0x245401d801b0722 0x18e403c800d197a 0x8c05d806d14b2)) (q (w 0x20d45c587d08107 0x2b646d740b58eca 0x30f405540bf816a 0x2f2406081f38102) (w 0xa3413941fb8116 0x135c09542099c6e 0x2fc1048a1304e6 0x20c05a81fb1b5e))))) (q (q (q (q (w 0x24540068221043a 0x6c01d8079197a 0x18e403680bb0046 0x1d6421a407994b2) (w 0x3a1c39640838882 0x1fa205fc7db0fe6 0x1f44391812b9d0e 0xfcc05f808303f7)) (q (w 0x8260fd87648107 0x2b64139c0bf0edd 0x20e041828d8412 0xd560068237090d) (w 0x3da041c22f0105 0x131a1dace4317ae 0x346c3fc4405831e 0x2b64226ce3709ae))) (q (q (w 0x14be45887f288f7 0x63c202816108f6 0x35340a08143076a 0x361c52c80bb0106) (w 0x32f45d7808b045e 0x71c10b821d18ce 0x18dc31c807906aa 0x1e652c806d0a7a)) (q (w 0x20e214841d0b01 0x2fa23dc49f1531 0x13e42c8c2d30882 0x190c468849f0412) (w 0x119466c4597845e 0x5a40bf8af48b4f 0xedc04185a701ea 0xcf41048591137a)))) (q (q (q (w 0x32f412185970c76 0x8c1178355038e 0x164652c806d0176 0xce462f88ab084d) (w 0x71c65e8221060a 0x165e4c08246884f 0xd7407a817f1551 0x12342f885970582)) (q (w 0x2d42138643093e 0x32f44de82210106 0x1b405d8023038e 0x109e2c8803b0036) (w 0x3cc2cbc0a11389 0x39cc07a817f04e6 0x6c05d8023000a 0x11ec2d345ad8076))) (q (q (w 0x2b40298a8b0182 0x2ac1fd83b70b5a 0x2d46c3821111f6 0x8ec11e825f04c2) (w 0xec00d806d0442 0x165c1044053801a 0x3d40bf80f3017e 0x13cc4a883fb00ce)) (q (w 0x14c5bf85870016 0x164400d803b084e 0x14e05d802300f2 0x5fc03cc92d1555) (w 0x3d405a89bd0106 0xec110823b06ba 0x13cc1178b7f0036 0x188c51f8bb708ca))))))) (q (q (q (q (q (q (w 0x2ec011805318f2 0x1acc68e405380da 0x2dfc0d589490476 0x13cc56f82bd13d6) (w 0x30c75344279932 0x25444ab817f0332 0x24544de82470106 0x3d401a803b0046)) (q (w 0x14c71784270036 0x20e11080bb00da 0x6641db89e51d4d 0x5a40bf88fb0156) (w 0x71c11e825f04c2 0xec01182210106 0x109c00d80f5006a 0x2ec03680531c5e))) (q (q (w 0x24742be8a268107 0x6641f88bc90312 0x19c2c4817f01e6 0x71c001895112ae) (w 0x32f45bf85870b06 0x3d43dc84270106 0x2ec011801b0076 0x14c01a8e2f00da)) (q (w 0x37e4691800c8107 0x14c07989710116 0x5a211ec083045e 0x7cc0bf442792a2) (w 0x3d411e817b033a 0x38bc21380bb0046 0x14c01a8083045e 0x8dc4ce8b7e83e7)))) (q (q (q (w 0x7cc0888d19001a 0x25c2029c0530106 0x1acc31140838116 0x7ce71789eb0d0e) (w 0x67421d8d3115e9 0xf3c05a804d07f2 0x1de41e18afb008e 0x8c002800901ea)) (q (w 0x88401d801b00da 0x2ec5bf824703e6 0x2ac2d0800d0aba 0x11e0298c9913c2) (w 0x1df43588e9f0e29 0x119416085f0847b 0x2d40268a92884f 0xf0c51f83cf091a))) (q (q (w 0x109c11e8009008e 0x2dfc123822103e6 0x1684006806d0176 0x6c64c89e10156) (w 0x3ca023c0530076 0x376c5e4808f1162 0x123424a8779009a 0x8c5db8ba10c46)) (q (w 0xec05585a1001a 0x14c4f0800f0786 0x2ec00580f51932 0x23e02382450036) (w 0x123424a804d00e9 0x7ce57d8a0a80eb 0x5fc0798075147e 0x914032808f00eb))))) (q (q (q (q (w 0x3d44a8803b0046 0xf0c2af801b0016 0x3405d8047001e 0x32644f080ab0b42) (w 0x268c03a406580a6 0x3d44a8803b0046 0xf0c2af801b0016 0x168400680bb001e)) (q (w 0x14c64c89e10156 0x11c032858700ce 0x10ec5e4843480cf 0x123424a804d0b96) (w 0x3c1e1855f0076 0x2ac2d0800d0176 0xfec0298c9913c2 0x19602380650b0e))) (q (q (w 0x28fc57d88c10939 0x157c033811700ca 0xc007800b0786 0x1b405d801b008e) (w 0x278405585a1001a 0x2bd2023c0531932 0x6740028e7315aa 0x90c13f80a7010e)) (q (w 0x84c21d8b430412 0x1de43218dd91802 0x188c2af892b0db6 0x2ec6c38bb70786) (w 0x16840068047045e 0x14c64c89e10156 0xa6c549831e80cb 0x6ac06b832b014a)))) (q (q (q (w 0x36ec71786951872 0x9fc11780351ade 0x34023806503d2 0x14c4f080ab0b42) (w 0x1d6458876280cf 0x9fc04580670fce 0x11c117806503d2 0x278405585a1001a)) (q (w 0x86c6f5404780a6 0x31ac51f849717ee 0x2f342414053838e 0x19ec07c80658076) (w 0x71c01a8aed0602 0x2ec02380530396 0x284455852e80cf 0x21e01d87b90906))) (q (q (w 0xc141968cd50cf6 0x23e0e581c7006a 0x284297828b04e9 0xd401d87b90906) (w 0x26cc24b8b0e848b 0x7540f781e9048a 0x2ec023805300da 0x9166a089b283df)) (q (w 0x125c2f882f700cd 0x23c180406783de 0x2ec02981ef00ce 0xf940724053808e) (w 0xe8c0e183d300f6 0xf3c2a883c280cf 0x1b401180671ce6 0x38bc05d80f5006a)))))) (q (q (q (q (q (w 0x127402989c90746 0x1e4c31d832f0836 0x2ec48f85e7147e 0x9140298035008e) (w 0x19e18083050606 0x22c05289651305 0x2ebc13f81c302d2 0x1e4c04380350046)) (q (w 0x2ec1978d5501ea 0x14c01a8e2f008e 0x12341d38301060a 0x21e181824500ce) (w 0x73c047c3f9113d 0x92c12f8025007a 0x321c20581ad014a 0x6c5d7827f04f6))) (q (q (w 0x125404383490aca 0x8c03383a7091a 0xd4023806d0176 0xc0c12280531c5e) (w 0x321c00d40678602 0x11e2043c349124a 0x5a4045825f02fe 0x3965d7827f04f6)) (q (w 0xe9c1d18cf506a1 0x7be0b2817a8387 0x32740ce8bc91306 0x3d4072803b0386) (w 0x327c3c98087065e 0x1b405d802300ce 0x14c01a8e2f008e 0x19e1808303048a)))) (q (q (q (w 0x192034c06902d1 0x1a40ce8281193a 0x6046a1816900de 0x5ea032c03502fe) (w 0x1fc03d819d02d2 0x11c011806500df 0x3d407c8245006a 0x14c48f87931c5e)) (q (w 0x2ec24b8a3f0be2 0x3ca032c0670222 0x3e408880650a02 0x17c2032c24500ce) (w 0x6a2033c2fb092e 0xe9c54181f511ba 0x38bc47985f116aa 0x260c045806500a6))) (q (q (w 0x1edc528407b808e 0x211c71a87aa810f 0xc7c18481f5010e 0x116424687390c82) (w 0x22c01a8199125a 0x21e17a829b1306 0x20bc37184dd0f01 0x7d413e82350db2)) (q (w 0x21c48f87931506 0x11c4c1808b00f6 0x1ee03280531c5e 0x23441fb85e317d9) (w 0xcbc2ca83730972 0x19c03680bb0c46 0x21e032801b03ea 0x37dc11a879b108d))))) (q (q (q (q (w 0x1164246813f0336 0x17a42f381a905ea 0x6c0fa808706a2 0x2ec49680f700f6) (w 0x14c7178035008e 0x2f8203dc06500ce 0x8d464687ab17b2 0x21e14d80350442)) (q (w 0x3963b688b10fe1 0x9f404589111c6a 0xa6c22c831f010e 0xd442f485e70352) (w 0x14c01a8e2f008e 0x21e032801b03ea 0x23442f18e3f0939 0x188c19783730972))) (q (q (w 0x2ec00d81f5010e 0x21e032806700da 0x9f40bf823502d1 0x1ac4458878081ef) (w 0x3da0b4c08b0146 0x123448f41c380de 0x5a40e142459aaa 0x1bc0fa8181033a)) (q (w 0x39cc0bf41c3806a 0x1be03781c30402 0x1b4011824516aa 0x1ec0328053006a) (w 0x38bc05d808701ea 0x1be01a806e8387 0x2f845fa8e6d1989 0x70c03787ab1a2e)))) (q (q (q (w 0x8c03d808701ea 0xd4717806d0176 0x120a037c06500a6 0x98401d85c703ba) (w 0x6a467781f50442 0x2d540ea80351d36 0x39746b5820080f7 0xe9c31c807b02c6)) (q (w 0x13bc28d862305fe 0x1bc4f582bd1366 0x38bc029806500ce 0x14e023806d0176) (w 0x5d429984f70f2d 0x10ec01e88bf125a 0x121c130825f011e 0x71c2c781cf038e))) (q (q (w 0x822032c643060a 0x19419d8c7515ea 0x97c047843b007a 0x190c448848704c2) (w 0x1960e781c70046 0x3d410480f71359 0x121c12f80c10046 0x12340328a3507de)) (q (w 0x2edc31180051742 0xdc001840b17d6 0x2ec02381ff0012 0x14c1018029005e) (w 0xfca037c1c700da 0x10146f384f7089a 0x1bc0228143076a 0x18e4243825f0182)))))))) (q (q (q (q (q (w 0x12340328a3507de 0x2edc31180051742 0xc205803317d6 0x24014802f006e) (w 0x14c0e381ff0406 0x1be05d806d008e 0x3d410480f715e9 0x9f412f80050046)) (q (w 0x188c0378af90876 0x240178beb176e 0x1b40e381ff0406 0x199a03dc0bb00a6) (w 0x149c29283d90a1a 0x11c43df808790fa 0x23e29e84f709f2 0x3de3b28227106d))) (q (q (w 0x10ec03d8119011e 0x32742df8af9081a 0x1894032863900de 0x2edc5d08623091a) (w 0xbc01b840b17d6 0xc00280090052 0x2ec0ea81ff0406 0x71c029804700da)) (q (w 0x2ebc00d4037839e 0x28a42024065806e 0x43c0228143076a 0x22c4888065014e) (w 0x18dc01b801b04fe 0x14c5db86230c72 0x71c2b383f70176 0x2a7c395404580da)))) (q (q (q (w 0xdea032c2730e66 0x121c62e8d4d08ca 0x11413f80a3014a 0x159c1f480650036) (w 0xdc0e3804700da 0x14c5db86231b0e 0x3752022c53d0176 0x15cc032c08b1792)) (q (w 0x327407b806f89ee 0x361c01b8047008a 0x2ec0298bb70c46 0x1ee2b984f6808b) (w 0x1be1048c9d00dd 0x2a7c3fc8e870fc1 0x9cc27b83f315ee 0x11408c820900de))) (q (q (w 0x188c6c38037008e 0x14f405d8053176e 0x1be27c8208808b 0x25c2047c8a100d1) (w 0x11e20e1c1751cae 0x11c0e18c9d00ca 0x2edc3118d87006e 0x3da0e1c0bb00a6)) (q (w 0x11c0e18c7509ee 0x361c1468af90876 0x14c5db86230a52 0x15cc10442278176) (w 0x70c63a8065044e 0x14c5db86230a52 0x29a032c0370176 0x3d4113c0050016))))) (q (q (q (q (w 0x17c2122c19d02f6 0x5a4232817f01ba 0x23c011807f014a 0x39546f3840484eb) (w 0x4b446880450876 0x9ec12f817d02fe 0x9fc0478275048a 0x188c01b80470046)) (q (w 0x70c05d8053176e 0x3745eb403780ca 0x22840b2408f81ea 0x70c011819d02f6) (w 0xdc00d808f00ca 0x1104022412d8176 0x12342c7820904e6 0x1940e388a11742))) (q (q (w 0x188c64e80370036 0x14c6c380bb176e 0x4b403f817f025a 0x70c01b801b011e) (w 0x66201bc0bb0046 0x2d2022c19d0682 0x2464e822515b2 0x5fc11e892d032e)) (q (w 0x97c11c83450076 0xd8c1c882210466 0x11c0368023008a 0xdc21381c700a6) (w 0xf0a022c0bb011e 0x17242158de70082 0x102c27b80090876 0x97c11c823d016a)))) (q (w 0xa4c1b1803b0442 0x39c449681cf038e 0x1b40118dcf008a 0xdc2138053008e) (w 0x1f42020c0bb011e 0xfcc27b40459d12 0x1cb453f87da80cb 0x16b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,129204697268392),(8,1026919682631073939),(10,657604719695413264),(13,1425561),(16,247607957531392624566368198670),(17,1990877),(21,1121528813870317752),(26,1581239),(27,9298253512116362707117),(29,1425454),(30,16107839632),(32,76171292771253944291901592),(34,819738701507846170),(35,1135040712532574388),(37,4243233079294842822703),(38,596752388456989396940082192529),(39,1121499123901980838),(41,1135040711928242356),(43,63475910985420550999302194),(45,17780452848011347374333268836898562074),(46,76169189527146776060723231),(50,138544975314974),(51,1094498966547259543),(52,102264984453263),(54,133606166773940),(55,837769596450308176),(57,139104396075234),(58,13086711822),(60,9298276037809067458657),(61,1135009367188963342),(62,58829375496223),(65,102265051537439),(67,297137045300231392069924732952),(71,8966135549898941202581),(74,131957099987040),(77,1134986279256858716),(84,11678122127),(85,129758144512204),(87,16912089118),(90,8855256894083166363674),(93,133605831123124),(95,8855274924977035280415),(98,65289668811875002524770439),(101,72542633271599188418961430),(105,282270278373146871828672757766),(107,58639654561377445085495434),(109,39881586264435296071115389054212210719),(114,128655343566862),(117,1035946674974253203),(120,1067482319538315442),(121,133601133002782),(123,128652524912720),(130,106114214731921),(132,100617461899411),(137,9298276008122253246514),(143,563009333223759931),(146,76171514199765411928932524),(147,2080555025),(149,837722310940287001),(151,1121529362283692178),(152,4462667441650463633521819805425804),(154,1139472834641920048),(166,133599051866141),(167,1115127105272572548936901141727481802067623942),(174,1338782645162543749576811622776838),(176,138554572021790),(179,6789226010846232305690),(180,6862977005628823822470),(182,16913399838),(183,8523220017002955939900),(185,9187568552323835166893),(186,16107405342),(187,5792971277609987088524),(194,7181221902),(198,68915671624570731549229206),(207,80273610948643),(212,873790146729820294),(213,873792345753075846),(214,873796743799586950),(215,124804368777350),(220,2398342472200115019817),(223,14905419600110310195234),(224,873791246241448070),(226,873797843311214726),(233,8412526041763293757582),(235,517967838250942491),(236,68915671624572380950904982),(238,25841342136351),(240,11409670190),(242,10847144907794660253719),(243,10847144912192706764806),(247,8117405149934361149586),(249,75264192587193745604534441),(253,837769596450373663),(254,819750800968704134),(255,1035927981531660455),(256,1035923583082487942),(257,1035927981128999046),(260,102266796441696),(261,98416760938639),(262,1094503917570834570),(264,8670987639222433071242),(273,1121530459982667868),(275,9866182799),(278,10994520702001000833034),(279,129207784399023),(280,58829375266827),(291,837765199746654346),(292,1053937981860438154),(293,1053944578930204810),(294,1053944579064422538),(298,1139547611097038878),(302,15704088606),(309,76171477315281166437015644),(310,1121528814205796521),(311,127008761127081),(313,1080966177365360752),(323,129752036548689),(327,508942495175229478),(334,132505983983810),(337,6862873374452841963534),(340,11289668611578937106450),(341,14832705692),(342,133603213631627),(344,101167352160403),(346,102816485163155),(348,1044953873154768926),(349,10133692430),(353,837769598330101906),(354,1089971177462849682),(355,1089973376486105234),(359,112434676557185976996888658),(360,9335174030110903435477),(361,131947905556510),(362,1139543212648104130),(363,8855491076865743659039),(372,601705353591689693975082680345),(373,563016481593196641),(380,1121528813869793431),(388,1094503364795154588),(389,247607957531442168561255333919),(392,544992183451983894),(397,131951059796042),(399,1135012671696666674),(402,1135039055814991953),(403,69822365989285002300588187),(404,12483035183),(408,8412584594056007590023),(416,8117346601489736564881),(417,1116998273120780440),(419,1116994424628682904),(422,65288783350142316842197135),(424,16376553667),(425,34760307077106081101725702),(426,8671005642625423630504),(434,102816283836459),(440,76473745663681218024734920),(441,136901480038553),(443,73449401720560870023807110),(446,69520097636370898410143791),(449,2515266397298923014271456770277404),(452,1135009369000501275),(459,8929093420972244148338),(460,106115221397649),(471,8121000024),(474,74055672586945935891988629),(480,1139531664554606765),(485,58830381899805),(489,126457260597382),(493,12953297049),(497,1135012671696273438),(499,7416487435122425118868),(504,50780788066544879878111366),(505,16912195614),(510,9187577558973267247304),(513,128649974472751),(515,13691871370),(516,15906463915),(517,15705137290),(524,873799495061987497),(527,463901001544753174),(529,51989713904173907562283144),(531,133605830910099),(534,94012204007450),(546,563012083009314833),(547,62128917159984),(548,102816283852946),(549,79172421222430),(554,134702725243019),(555,14295900304),(559,2312358120432819174022687395799050),(563,133055135768722),(565,39879294332345460507829644890776936492),(567,134156727820466),(569,1121529912375287977),(571,16107307089),(572,1135035761441341454),(575,837755296490446862),(577,9298240005715928670238),(579,1035927981598785704),(581,8486322025257118072966),(583,9187505475537685831852),(588,72846525446946367144100034),(594,616567590700032046229385224337),(598,128649303556110),(599,14563647585),(605,102815947284495),(606,752164363649351735),(611,12483428448),(623,58830449238063),(624,8120967241),(625,1094460479747088414),(628,1049465169229766826),(630,2515308499047396165929477815418908),(633,129207784398987),(639,194620672491619),(640,102265050619926),(641,73446708162617947179114534),(643,14563278878),(644,16242229475),(645,16242262243),(652,16980418674),(655,72846451646455971801587881),(660,16711688345),(663,1080966172666748942),(672,15052993570294320398402),(673,2454431560583041301546289728946210),(675,122407429021691294629068866),(677,8412544060560386654376),(678,1121529912375042229),(684,123314123386405014953541657),(688,129748882300958),(689,1117024664621465800),(691,1080992019110232232),(692,1117020816129196200),(693,1117024664621220008),(695,136904701403248),(710,9187505475537820049579),(711,75264192533143952200892568),(713,136904701657289),(716,307042076882487431396084695084),(717,307042983687456028022492430370),(728,1080994218401956012),(729,76171477306278366437277864),(732,74962256307231153843945528),(734,684613670324084766),(735,75264524628593670587252920),(737,9187505475537820049550),(738,1121515066753458342),(744,1135009367189069871),(746,4243233062798678638618),(758,68916778478746502545154189),(759,7181402138),(765,563013182588420181),(767,74962256289192566078259256),(769,297140974714950986839901093940),(770,460559638259927847398076268600),(771,112434676557185976996626482),(777,74962440815207044082999471),(781,76473598022154291630325941),(782,1117027414004564148),(783,1117027414004367540),(784,131951059804252),(785,1135043461982617780),(787,16174129233),(791,1094493469995614355),(804,34458075608697675058839570),(807,563013732679901244),(810,78619041062941),(815,76473745668184817652138193),(816,14351864145614343323654),(817,563016481593163832),(818,14499438098204019736582),(819,297135835857880420980431011864),(820,1683603422718953213516427619811334),(821,14315123789751604543522),(822,2312474499490712752606993862410274),(823,40686628233247),(824,15089733908562725388294),(825,15089887040847405711394),(826,138544975421470),(827,1134975283402194958),(829,70730573000523566361731244),(830,1121528812863299737),(831,2271877479334687806636249575604240),(832,794701),(834,14832771169),(836,102816082608267),(837,3186983),(839,102258474082319),(841,14462490561363849658374),(844,9335174029561080512725),(847,544971292731129894),(848,20605488386034727095325729330939101250),(850,9298280541961001042089),(851,80273610948709),(852,2028448957264014187361744988487686),(853,3187015),(854,14647165200672710262850),(855,14942313105852063088706),(856,80273610948638),(858,1035908187906162790),(859,1581113),(861,34458075586179676921987090),(862,11745321099),(865,1089951383434608754),(866,1080944184179867760),(867,16175169737),(869,7158178974896976445586),(870,14160723994),(871,130304208887976),(873,139103993299149),(874,1139547611231699154),(875,132506654941329),(880,1116972981198831736),(881,1053922586415644778),(882,15705358563),(887,12415672380),(888,1080962878159519856),(892,132506923409553),(896,810742502202146832),(906,684627416971264024),(915,9187564043223696793773),(925,130303873360038),(929,73146838206245638688153714),(933,1139540462124204226),(939,68723436568605),(948,72544035548425552950181902),(955,129205167079597),(956,1121528811387101353),(958,819735405792378934),(960,837749804301860922),(962,58034047809302028981575737),(963,14831984737),(964,126455515504777),(966,80273610948704),(968,842259452384034912),(969,1026919683100868776),(973,7181402194),(975,277330306866150144393750085666),(977,1053945129088696492),(981,1135006073687965820),(982,50582971179039),(983,1080943078694838302),(986,1121496924475957398),(988,105565397712943),(989,139104597450987),(990,11419096704145475143537921923813695223855988465698),(992,132506923163821),(995,1116992773347090480),(1014,76473745650164369345388712),(1034,1135043453593067613),(1035,1139543208419590174),(1047,1134987379708313724),(1057,563012083009724476),(1059,1053941280395296874),(1065,11677196303),(1067,1117024664621465805),(1068,7158178969948368552070),(1083,16617053857906804222961999335368351759),(1084,1080969473349263407),(1085,62128917135430),(1088,1117019159009239136),(1089,1117019161626460249),(1090,69518842983037269615321177),(1091,1117024659184681049),(1092,3959676950),(1093,133603213615131),(1095,1026940025743884441),(1096,1085495065290580110),(1097,2028448957264014187371642338213922),(1098,824256599686439062),(1099,100617260703894),(1100,1094503914618134703),(1101,9335137998015148204232),(1102,74962256293719262832951494),(1105,1139547609419407541),(1106,1089973926577488042),(1107,828762948495417479),(1108,76473524293741835720483018),(1109,62126769504303),(1110,1080949679992873053),(1111,828762947153240211),(1112,3959676942),(1113,12953264273),(1114,4464621021529241034800),(1115,4464621025927287545904),(1116,8965991420966902775942),(1117,562985691509096496),(1118,864791192133902366),(1120,1085495068981780614),(1121,37886933063521479356941617020387041416),(1122,30238650343438),(1123,136905372786883),(1124,139104596893867),(1125,68723839295544),(1126,1116998272919207993),(1127,544999332492271641),(1128,136904768422041),(1129,7084387429023222063129),(1130,1139543212648317130),(1131,15839289450),(1132,127005875364010),(1133,16980418780),(1135,1040432131183337622),(1136,136905573728409),(1137,9187573042176412975271),(1138,1116998272918749241),(1139,14315123807345938333762),(1140,7121285487298574753916),(1141,139104932995265),(1142,2072805),(1143,58639802166859630468505734),(1144,9335174030110903435433),(1146,12550815883),(1147,6899852479376994861102),(1148,129205167055014),(1150,1139547611231699122),(1152,127005875363982),(1153,1080963972637327414),(1154,1121502972125503657),(1155,7181254691),(1156,601711705507443278376089280681),(1157,1044962120432017583),(1158,1134992872366907451),(1160,138550948364302),(1161,15503745190),(1163,129204226351119),(1164,1053968764360220768),(1165,116560246309013),(1166,85768349671451),(1167,16309330130),(1168,102816082436235),(1169,68915671624570731414888598),(1170,1117025214578606248),(1171,6789226075716680278030),(1172,842274297670213779),(1173,16175014089),(1174,16912711773),(1177,35737886384145),(1179,9298244509315087302825),(1180,1090000866155315312),(1181,102816753819802),(1182,2028404386284037923462673126735878),(1183,8855279414832968810608),(1184,544999333096259609),(1185,1135043453391888414),(1186,455616342022563348727372857480),(1187,1049465722005479594),(1189,463901001343385614),(1190,7674633752569162375303),(1191,544999333096251417),(1193,132506923434157),(1194,1094503917571096749),(1196,66524816007216),(1197,1139543212648317098),(1198,252231818991026191),(1199,129205167054990),(1200,16980344949),(1201,1121499123901980711),(1203,1116999922856960055),(1204,1117027414004408500),(1205,139096073445464),(1206,59380809031727),(1208,102265050619918),(1209,16980344941),(1210,131953878859790),(1211,463901551636135983),(1212,12953493657),(1213,138555109343262),(1214,20771499908638801226874592310742794274),(1217,128655343976462),(1218,1085496717980688557),(1219,563012083009585200),(1220,136345616105497),(1221,7084252354570109820987),(1222,1139547611030438069),(1223,12953395353),(1224,1040455772025577647),(1225,1116998273120706712),(1226,1135039063197065312),(1227,76473745596115677668245698),(1228,1139540460647653546),(1229,9335079442970366541992),(1231,1099011915513651375),(1232,1094477526070509718),(1234,94012271190042),(1236,136905573867689),(1237,136905573990569),(1239,10133823519),(1240,8389402712),(1241,1094498968359362743),(1242,599232499111769452597506064552),(1243,563016481593032760),(1244,68725986967626),(1247,68723839270941),(1248,123617277192009961460531234),(1249,869283249036984379),(1250,62128917135374),(1251,563012083009732682),(1253,136905372786896),(1254,106115221397657),(1255,102816284008621),(1256,7248633898),(1257,8892267458776856535065),(1259,7181451306),(1261,8892375597952794116269),(1262,134702725243050),(1263,2080587793),(1265,4464621029226963206169),(1267,68725986902042),(1268,3154370586),(1270,62129655578721),(1271,68727262249057),(1272,8892375604000108069009),(1273,14026547292),(1274,1080980472493310064),(1275,594245071879327059109264850984),(1276,2080612374),(1277,6510280733),(1278,73450914385104509913620614),(1279,6510280777),(1280,1139547611231781084),(1281,66526963793945),(1282,138554169589835),(1284,109413756493959),(1285,1121523865061089449),(1286,7158165463545855164550),(1287,134698563895388),(1288,9298276008121984360478),(1289,1121502421430018193),(1291,8486331036855090659496),(1293,116010826260627),(1294,1121523865060974759),(1295,9596821526),(1296,1121530463808970968),(1297,1040455771153162409),(1298,9150449853946866901047),(1299,1080966172666748955),(1300,8389402704),(1301,9187573024583421583511),(1302,9297978751853000908823),(1303,136351656443961),(1304,1139547061408899245),(1305,106114214764697),(1307,132506654998697),(1308,1121529911972389045),(1309,517946396431958042),(1310,1094476974502641678),(1311,9298276039463033012434),(1312,1116992773347344434),(1313,8389533793),(1314,9298275989428407902297),(1315,139104933011692),(1316,43985431420945),(1317,53331280257041),(1318,16175169617),(1322,13356097671),(1323,972892979978248327),(1325,123616834470152191827386402),(1326,118761350283287),(1327,106665178685579),(1328,15637946537),(1329,35737819283481),(1331,1080992560946315323),(1332,102816082534539),(1333,9187573055923462799573),(1334,68726657638429),(1335,563016481593196636),(1336,76171477315273469722001586),(1337,123616539322239865447612450),(1338,8486322025257118032006),(1339,8965919329282165276698),(1342,10402127886),(1343,30238650351641),(1346,623978000606372878690562875423),(1347,4612194984015662948399),(1348,1116994970222583835),(1350,138550948364335),(1351,873794546387083410),(1352,2080612366),(1353,1135043455740936289),(1354,9150422813660022513722),(1355,9150422813657874776121),(1358,30238650376217),(1360,109408387129442),(1361,9187451394952519974969),(1362,68723839295536),(1363,68724979916829),(1365,1117024659184558172),(1366,1062978719844114637),(1367,1765467133854670854),(1369,1121529911972421813),(1370,110016824881923523581935690),(1371,139104395952333),(1372,563013732679901276),(1374,1139531660124684344),(1375,1468229558985113672),(1376,14831853656),(1380,1116992773616238712),(1381,127006881923177),(1382,4612231007314788229180),(1383,824258249557745814),(1384,20771621605574722358532351492748804162),(1385,9335079443521531822237),(1386,54407565547911714012545164),(1388,7584096348),(1392,1135012665723953216),(1393,132506655146185),(1395,123615100178952993743429642),(1397,124806851911818),(1398,1094477526137757862),(1399,1121528813869342812),(1401,8929061901822569136274),(1403,1135035756072149085),(1405,1121521666105114818),(1407,623997044361412295409798979800),(1408,139104396075228),(1409,139103993299117),(1410,76473302905787504613982402),(1412,7584096344),(1413,14563549281),(1414,14026547288),(1418,139104932823221),(1419,15571148995),(1420,1089973926376145066),(1422,136905372786769),(1423,1089950282312065105),(1424,1094477525197996179),(1426,102816619602074),(1427,10402127894),(1428,1099011913835520147),(1431,819754099772031030),(1432,463924643125338182),(1435,626472622319213125292392915116),(1437,7969714102104837218440),(1439,1139547609419415733),(1441,8892357580805304238225),(1442,252231819058208793),(1443,819746951604134034),(1448,74960485185552973719994464),(1449,7158178974346683564166),(1450,1026919682631073959),(1452,1058448728716075162),(1453,68727597703193),(1454,544997684231733304),(1456,66524816048153),(1461,14942159955973921529862),(1462,35738087759897),(1463,1135039612953878697),(1464,122105197422654854925770786),(1466,127005338247303),(1467,129205167055002),(1468,1049465722005479566),(1469,1044962122311000233),(1470,1058470170870497418),(1473,990879889489027212),(1476,684599923609821215),(1478,127005338452137),(1480,977381181140508729),(1482,522480785270726711),(1488,8966135548799832473746),(1490,1040432681274695830),(1491,7158124910807975280774),(1493,8523413684433464967302),(1495,11745411211),(1497,517946396499173414),(1498,508942495712141337),(1499,9003105606937009897652),(1501,1035927976296177703),(1502,1121528813870399654),(1504,133602945179801),(1506,1139547611231772898),(1508,9664061455),(1509,62129386823697),(1510,3154370582),(1511,463901001410535438),(1513,1116994972370567226),(1514,129207784399018),(1517,105557411618831),(1518,163425616307353245215308726278),(1519,1089970077414260850),(1520,837768498281513018),(1521,1026919682832433320),(1522,98967590600734),(1523,62129588412430),(1524,106665178685610),(1525,106665178685613),(1526,8486475166888049688710),(1529,100617260679321),(1531,1135039612953886892),(1533,1094503917638443174),(1534,53331682877454),(1535,134156727574675),(1536,101716571013289),(1540,1139539913509036205),(1541,102816082665626),(1543,9150287705671201398812),(1544,39881627086781094637875797660085125260),(1545,102265051127866),(1546,139104396075240),(1547,7181303878),(1548,7181303822),(1549,13355270158),(1550,100617260753031),(1551,138548129570846),(1552,1139544862251368620),(1553,1058470169796796554),(1554,1058470170803527855),(1556,139104396075209),(1557,127008761045127),(1558,96218610016391),(1559,6899893027717365506078),(1560,15906709713),(1561,11745288327),(1562,139104395567134),(1563,4929105909737559610537468450955402),(1564,873799495061987494),(1567,7969822195093433688199),(1569,9187577558973266985127),(1572,1053944579802652841),(1574,102815948316811),(1575,136905372827879),(1577,11745443855),(1578,6510215197),(1580,1117024664621359272),(1581,119309361143974),(1584,6510190618),(1585,1121502422503882782),(1586,1121523862846480534),(1587,128104850071694),(1588,12550594707),(1589,1135044011470176425),(1590,8634098642579275219111),(1594,12953297041),(1597,73146875099735434166681735),(1598,517972787999858726),(1599,128106460790951),(1601,1134986279256858705),(1603,1067481767030939814),(1604,79171347423262),(1606,4929100957977402469016370397888576),(1607,11745214503),(1608,11744370703),(1609,14027415690),(1611,9335174016363987919017),(1614,9187564032778806075537),(1615,1974501),(1616,1121521114201645228),(1621,9150666051479267508390),(1623,1139543209896419485),(1624,127005942538415),(1626,7158160955549590634634),(1629,100615447625752),(1631,1085459878837821574),(1633,53331280142350),(1634,1116991675178483832),(1635,7181320218),(1636,85772310077578),(1638,102815746875531),(1640,101167352135833),(1641,1085496718383669419),(1643,139104395952301),(1646,124806650757288),(1647,8412557571359201657000),(1649,16711688361),(1650,111612980969628),(1651,544999334170386488),(1652,129205636915375),(1653,1012654900665982928595003260938),(1654,8670811983992216232071),(1655,133603213631658),(1660,5132063720527541468419681311613080),(1661,1053969871388590215),(1665,1058448729051619497),(1667,1040432681274720431),(1670,133606165790750),(1673,517946396499173398),(1675,810742502202212376),(1676,824254950418882710),(1677,3959676945),(1679,1135039063264813231),(1682,1089954680828477532),(1684,131947905646622),(1685,1139547611231748280),(1686,58830046584863),(1687,98967590600800),(1689,10469466139),(1690,837755296490446875),(1692,1053942373731975182),(1693,8855256872087497941006),(1694,1022417732472455319),(1699,62126769537071),(1700,35738154885145),(1702,873792346222944394),(1704,864776898751496248),(1705,102261024088078),(1708,138555110088899),(1710,1067480117562171565),(1711,96218609991815),(1713,73449401720560870023807121),(1714,134156727787698),(1715,7584096285),(1716,6863017558368784269427),(1718,34458075586179676921987099),(1720,129204361502859),(1721,129207784300683),(1723,117570471175457090184601610),(1724,76171514199766513991082155),(1725,6510313489),(1726,11745411087),(1727,106115020071065),(1728,70730683680983610035609766),(1729,1121529912375124149),(1730,133603012305043),(1731,133603750527158),(1732,12953493683),(1736,1094501715594895495),(1737,139104933011676),(1738,130299712045153),(1739,9335137971074227364009),(1741,8929174493463661822102),(1743,139104396075216),(1744,7158178974345274146950),(1745,8965680623106604359711),(1747,55616380669045303061651592),(1753,132506990354601),(1754,3959808031),(1755,11677728792),(1756,1080992559939502094),(1757,100617059385513),(1758,65288783368158364753363089),(1759,6752183906659150979086),(1762,101167352111239),(1767,130304678666394),(1768,139102986346675),(1769,75264229273503114548084790),(1771,3288653839),(1772,136905372598441),(1773,544755279586692096805764759696),(1775,1058458625931321514),(1776,128649034711066),(1778,1058458625931436205),(1779,131951059804241),(1780,819734305408032822),(1782,1121523314097250473),(1785,6510280721),(1786,102816082665614),(1788,100617059377294),(1789,819740897712529422),(1791,1139547609419391129),(1792,7158178969947429101702),(1793,63229100089386),(1794,75263602025642968384438417),(1796,8965991420966634496134),(1797,139104395853997),(1799,76473450448206100000424093),(1801,16617053857906804222961999335368351754),(1802,102265050751007),(1803,9335119933581074186256),(1804,8965680623106939904031),(1805,4464404830052677836822),(1807,102266259603487),(1809,837755300987019325),(1810,139104059400272),(1811,9150404794861318774800),(1813,132505111437481),(1814,8412526041763025109131),(1815,133605830877331),(1817,74960485190085164005523606),(1819,1134986277444886544),(1820,1135012665723846720),(1823,128108541304966),(1824,66524816048183),(1827,1139543212648317132),(1828,1022419930287661190),(1830,8633941019889576411200),(1832,9298239962829606625341),(1835,11140325391),(1836,128649035137054),(1837,1116992767508578334),(1838,10470252679),(1839,50583038287903),(1840,1135039063196975200),(1843,1026923531458674856),(1844,8965991420967171367046),(1845,91812375379982),(1848,6899861494274374975636),(1849,12483518599),(1850,128649303654459),(1851,684599923878322207),(1852,139101979648157),(1853,30238650343441),(1857,128649303654426),(1859,32439284260889),(1860,684599923609690138),(1863,116006866133066),(1864,1121528812863414441),(1866,58830381899793),(1869,8412557569709195894923),(1871,30239724134425),(1875,1080969473349247018),(1877,100065759461423),(1879,1080963976328511535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1966182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3782096c4bb0311 0x51c096816587e6 0x10601b80470082 0x6c096c233090d) (w 0x1b40e380370082 0x26544e8403780a6 0x281433b4041906e 0x35ec382417b90de)) (q (w 0x379c60c81c395ee 0x9ec04582210082 0x89600d804704fe 0x1c3211cce3709ed) (w 0x8f63ba8a051496 0x1c0471b8dd904d5 0x8f4514843b0886 0x191c31841c38386))) (q (q (w 0x274422c8a2f0f36 0x14f41108a3f107a 0x20dc5fb827b18d6 0x8940e18d2f107e) (w 0xdc02980470176 0x29447b42258036 0x8f6133827f04f6 0x35640c584b914b9)) (q (w 0x2940e083a70746 0x9fc5d78c2f0116 0x1e4c2f842458036 0xffc4dc8459123e) (w 0x8f412288470f56 0xdc023801b044a 0x247c0e94225884e 0x62c01d84590116)))) (q (q (q (w 0x3fc1ff8bcd1372 0x211c3d58be51a2e 0x23143be4245965e 0x30bc04580a50e2a) (w 0x28fa135c27f175e 0x1164396827598d6 0x1cac1ff89b9138a 0x10e41e4815c8503)) (q (w 0x8ac72c816b01aa 0xfcc079816507fe 0xa0446287610eda 0x19a20aec94b0346) (w 0x27c04c8e5902d6 0x1d541f980f302ca 0xb2c06940998ec2 0x26204fc2f305e2))) (q (q (w 0x1cca04cc15d0142 0x1ca20aec7751d3e 0x57404c876b1d3e 0x116413a87da8133) (w 0x2841ff89b9138a 0x2643ad87d90fc2 0xd2c05d826b0076 0xdc1128245084e)) (q (w 0x266036804700a6 0x1cca0aecde90fc1 0x38dc0ae8a291cf6 0x70c6f384f700ca) (w 0x14c02380bb0132 0xea04cc225006e 0x49c5e686fd047a 0x1d943e8872301fe))))) (q (q (q (q (w 0x109c02982250132 0x23945c888e28133 0x7542e787ff12fa 0xe443e8878b1062) (w 0x85c1098bf71072 0x5961a58d2f107e 0x199a0e1c2130721 0x19b41e3830f061a)) (q (w 0x11043408c1709a6 0x21543f0880f1612 0x135c430882d0f52 0x1922112cad915ee) (w 0x26e426683dd01aa 0x1a0426b89b11452 0x218c437884907fe 0x85c5fb81c3044a))) (q (q (w 0x3560ea834b0b9e 0x10ec22085cb13e9 0x28a41dd83bf0a2e 0x59406a87ab16aa) (w 0x11c03680bb0132 0x2ae204cc03700a6 0x211c3d586f109ae 0x38dc082880e81ab)) (q (w 0x292402d84f70e66 0xe2450284411d0e 0x21543fc87e110d2 0x290c3ba882d0f52) (w 0xffc4f34165840a 0x218c43781c382ae 0x3540b287f30ede 0xdbc67187fe81ab)))) (q (q (q (w 0x20dc3f488390c9e 0x35606a8d2f107e 0x1de40ab805b0ffd 0x20dc3e887e9040a) (w 0x20c4408878b1a5e 0x3a3c5d041658eca 0x211c00887ab07fe 0x5945db851b18d6)) (q (w 0x2edc2f9862301aa 0x14c01b80991b0e 0x1f201bc0bb008e 0x2f945f08ba108b2) (w 0x1982023c8470022 0x239c60b8435003e 0x18c431983e109e2 0x6c62489cd117a))) (q (q (w 0x205c3ad894f0e22 0x5640ad87610ece 0x135426981571a66 0x10d2029c3ff120e) (w 0x239c2788661013a 0x1f8c18784e1157a 0x1c6c00d8c49139a 0x304c1188151129e)) (q (w 0x1f943f587c90fee 0x133c48380530eba 0xffc3cd84d309aa 0x13a44f8822680a7) (w 0x25cc4b6409984fa 0x1f244a787f681ab 0x6c01d80d50e36 0x2e84005824b0132)))))) (q (q (q (q (q (w 0x14e6c3805308b2 0x100444484e11c25 0x397c26784d309aa 0x55c3cc8845103a) (w 0x2c125809881ab 0x35422c8ba102b3 0x219c4a7872b0036 0x14c3b687d90fe2)) (q (w 0x173c28c80231b0e 0x2e8422c84ce80a7 0x77206acd8702b2 0x35401d8bbb0452) (w 0x20dc3f4815707fe 0x2ec02380530eca 0x2edc30485cf0a32 0x8c66b806d006e))) (q (q (w 0x28044924047806e 0x1b401181c70b56 0x2d0c7154053806e 0x1e1441540d58786) (w 0x152c06a8009001e 0x152a0acc035060a 0x260a0adc0350692 0xd40118bc91bb6)) (q (w 0x250441541658036 0x56406a88130e42 0x19742d4815b02ca 0x19ec00d803b011e) (w 0xdc28c80bb0046 0x11c0298e2f0b9e 0x1e4c5f9815a808f 0x26a43c9415996aa)))) (q (q (q (w 0x11c47e860906e2 0x146405d802300a6 0x8c4b085cf006e 0x8c32d4047806e) (w 0x1cb20b2c03700a7 0x1ee46a3886d16c2 0x19ec01d4225806a 0x8960e382250453)) (q (w 0x8ae00d81111a31 0x2f2418082150181 0xe3c6df83050116 0x17fc6da876e8463) (w 0x1ee411883870516 0x71c01a867b0076 0x1db44b6875c8463 0x3e4114823d979a))) (q (q (w 0x16c421084290462 0x17cc112865d0b12 0x1464036802302ca 0x71c02385cf006e) (w 0x123464b42258456 0x89601b82250daa 0x1d943b682d31831 0x1fc45f387f28453)) (q (w 0x2f45e442318fd2 0x39cc0bf89830332 0xec1008789011e 0x1b405d827d0036) (w 0x197413186cf006a 0x8940118d9302b2 0x2f62e780370a32 0x8a2122c2971169))))) (q (q (q (q (w 0x11c04582311162 0x2f400d8e328453 0x1b3c01a822904fa 0x8c6c981590cba) (w 0x173c01b8519044a 0x321c11e803a817b 0x162405e80f900ce 0x19e01b80230cba)) (q (w 0x2f631988850c61 0x1f7c3b98e870e61 0x17fc1048273017a 0x17cc112c8cd02b3) (w 0xdc5db860900da 0x2d42114c067008e 0x8f641c883d1102 0x9ae35d80c91741))) (q (q (w 0x10542cc807d08b2 0x27b42e0851104b6 0x9d62e78ad90882 0x96c13a839f01b5) (w 0x36e22085c113da 0x10dc42f8dd7010d 0x105406d83d909c2 0x11c422089ed0b82)) (q (w 0x199a043cad91612 0xf8406dc8290d02 0x1dca140c50f0c5a 0x28943e4428d917a) (w 0x21c23882808527 0x21b2140cad91612 0xb2e3ed8809061e 0xa0614682930502)))) (q (q (q (w 0x289c318854500b5 0x1e74410880910da 0x1dbc42d87db1092 0x55c02d42f58bfe) (w 0x1e543eb880505ef 0x143c67385491032 0x21c28783e101b6 0x2c2423885ff0b72)) (q (w 0x339c3b9408795b2 0xbd404380db8ed6 0x46411e82810b72 0x1b42f986450452) (w 0xdc0338bb70c12 0x21dc4444087808e 0x1e543eb86811162 0x339c41e42299032))) (q (q (w 0x143c1144281906a 0x18c467384a70942 0x135413542f58c66 0x17bc22c846d078e) (w 0x21440ab807d182e 0xa0422082f510be 0xb5a03ec5cf01b6 0x1dbc53388ad18ea)) (q (w 0x16e42ff807d1072 0x182403680870d6e 0x11c0338bb70be6 0x30240064047806e) (w 0xc140ac801b066e 0x11c5db85f30722 0x36a033c06d006e 0x8a203ec76f051a))))))) (q (q (q (q (q (q (w 0x21e67384e11082 0xe3c06dc291029d 0x1e944148851101a 0x27404b80870fbe) (w 0x302400682051162 0x2c2427b801b08e2 0x1f422085ff02b2 0x12846308876810f)) (q (w 0x22c44448633094e 0x1e74410886d144e 0x21c3f987db1092 0x128413a408780fa) (w 0x2014584853f094e 0x1284350414f8ff6 0x1f343e98b09094e 0xa4c0a7830f0fae))) (q (q (w 0x36c185414f8596 0x2034458809d012e 0x1f7c3d2882910a2 0x3410282cb029e) (w 0x2334149801b1812 0x1f42b68645010e 0xdc0338bb70be6 0x1bf2033c06d008e)) (q (w 0x302400689df020a 0x8f418987230036 0x20e441e815719ce 0x1d9441a87d10fd2) (w 0x1b4023803700ce 0x37e2033cbb70be6 0x36d4458803b0116 0x21e3b287e900fb)))) (q (q (q (w 0x1f8c54b8a9516b9 0x36e01a807d0fe6 0x53e42d88831611 0x1c440acc31d13c5) (w 0x53c06d876f0ebe 0x1fda06dc035010e 0x8ac06d877300fa 0x1cc05585a5001a)) (q (w 0x1b401180670da6 0x2f1401b804700e6 0x364a023c037008e 0x1f601b80678046) (w 0x21b44068bb50e61 0x2a3c1b340ab8fbe 0x4f4052819a81b7 0x7040f580430072))) (q (q (w 0x2ec1da80db047e 0x125c1d38047084e 0x6c0b285e3092a 0x6244e8876c81b7) (w 0x88401c808b029f 0x16240f58043028e 0x1974704836106be 0xe9c01b802301b6)) (q (w 0x6c1178495092e 0x36e0b285e3008e 0x109c06d8a330891 0x36e0b285e3008e) (w 0x8a602384270891 0x203438e89e31011 0x2d211ec7ff100a 0x9ae466823d1156))))) (q (q (q (q (w 0x2d405e8cc710cd 0x9ac01d822f008a 0x1346ed40b5919a 0x1360e385a90786) (w 0x1dbc05ec4ab1611 0x1d94135c7730e22 0x51c32e804d016a 0xc4c4f140b586c2)) (q (w 0x1dcc388876f04eb 0xa063b2876b0eb6 0xa463198ce71105 0xa0414889df0e15) (w 0x21b4443863285af 0x30540a742d785ae 0x86401c808b05ae 0xe4418282130436))) (q (q (w 0x88405a83950326 0xd7c2c481470382 0x8a432e836111ea 0x2ec01180db011e) (w 0x173c01b851900da 0xe9c03e8047084e 0x17cc24a849708b2 0x268205ac1650bc6)) (q (w 0x5942f180b5112a 0x114a05ac047092e 0x172c2d48b4307ca 0x197206dc3a30b8e) (w 0xe8c1f283c30842 0x6c52b8376829f 0x16c20b2c5f1008e 0xc1e983b709e6)))) (q (q (q (w 0xd8c0a382d68453 0x8c0a781650182 0x26cc03e806d0176 0xe8c18285e70be6) (w 0x11c2e780370a32 0x9fc21485a30492 0x22e41e780310786 0x2ec1d180db0452)) (q (w 0x17c42e7851900da 0xb5a0a7c037008e 0x5960a38cc90326 0x3cc72b82ef1bf5) (w 0xf0c1fc803d18ea 0x5941b182490b46 0x173c01b85190176 0x3e4182806d008e))) (q (q (w 0x59603e8343072a 0x6243ad80570ee5 0x2d0c1b18bc9028e 0x59403985cb0492) (w 0x240878c330076 0xa6c2e785190176 0x11c4d985f30be2 0x179c01b830500fa)) (q (w 0x1df20b2c14f093a 0xa6c213816505de 0xc1402389b30be2 0x5960a7849d01f2) (w 0xc344801b022d 0x19740a7849d02ca 0x8c109821b0432 0x26cc0e38427006e)))))) (q (q (q (q (q (w 0x259a0a7c047016a 0x1b843be80570722 0x26cc03e84271172 0x17cc2f8829b008e) (w 0x3c52f41658bce 0x6c0878165001f 0x126c0a78047016a 0x13442b85b08433)) (q (w 0x71c12483631992 0x1f6c5a2872c809b 0x1cc11e88ab0ede 0x233401d865d009a) (w 0x8c1c8827f043e 0xa6c2e780370a32 0x53c036807d0be2 0xc05d808f0936))) (q (q (w 0x9c01680330012 0x2d44d98219022e 0x357a001c047084e 0x71c11488b90062) (w 0x36a013c65d0746 0xe8c2d483c30abe 0x8c32e80270067 0x17c42e780370a32)) (q (w 0xc24e806d008e 0x1c62013c0bb016a 0x1f7a026c72912ee 0x77c174408f9282) (w 0x1340478b450ed6 0xe44026ca41119a 0xa6c01180270076 0x26cc2f385f30be2)))) (q (q (q (w 0x53c036807d008e 0xc413f4027816a 0x8a452a88b8811f 0x71c011865d0066) (w 0xe8c013801b00da 0x2d42f88003093a 0x173c01b8519008e 0x3c0b140038176)) (q (w 0x1df41828056801f 0x1f421381650dc2 0xa6c02389b30922 0x12342f385f30be2) (w 0x20f4584886c804f 0x66c09d83050c66 0xe444780a50b52 0x9c004804303d6))) (q (q (w 0x124c24f85cf0a32 0x197403e85f30922 0x179c1da8023006e 0x3c1b1823f0176) (w 0x11c2138003091a 0x71c4748390801f 0xd74099817e8067 0x10a42b18be9043e)) (q (w 0x10c0f5888f0b52 0x3c53480270012 0x191403684b70066 0x17c403e85cf0a32) (w 0xdc32e8003091a 0x16c2004c0470046 0x2425f83b71256 0x1f402380bb045e))))) (q (q (q (q (w 0xdc32e8003038e 0x18cc05540098046 0x3e01d801b119a 0x217c39880ff083d) (w 0x64c07986330fbe 0xc1410980390152 0x27f400783950722 0x71c49585b117aa)) (q (w 0xa6c2488493093e 0x11c4d985e70be6 0x8c01b865d00da 0xec424685f10076) (w 0x6c25f83f5076e 0xc03e80bb0012 0x196c2f9804c8007 0xaf41a2803b0722))) (q (q (w 0x253c59740098536 0x34bc662815b1a2e 0x242f483c10be6 0xaf424340098036) (w 0x2473383c10466 0x1464023807d0006 0x8c2e7806d006e 0x33741d48bea8007)) (q (w 0x27a44bd40098006 0x51c007c01b0076 0x33741d48beb06c6 0x8c00185e10cb6) (w 0xfcc5248e36804f 0x159a019c3ff099a 0x12d46ef841712a6 0xcfc320863f15f6)))) (q (q (q (w 0x16140318c92806f 0x11e2d082650b92 0x18c2c2841d080d 0x124401c404d84c6) (w 0xff405480550926 0x33940d783b718ea 0x6c1b18071080e 0x2f245e687688073)) (q (w 0x3e408b802d0182 0xfdc61883e9093a 0x161457d863d07fa 0x11c02680391bca) (w 0xea428281ff006e 0xb042f28cdd0a2a 0x6c0138363057a 0xc2f080090076))) (q (q (w 0x6240198d0c805b 0xde5e480951bce 0x27a42418c7501e5 0x12c44ed4037806e) (w 0x1b9401b8a210a9e 0x2400d803b005a 0xea41b18147004e 0xc2f0865b19ba)) (q (w 0x2d1439940098046 0x23344bd8a290fc2 0xd14520843b0722 0x5ea013cc4f0b92) (w 0x3abc0508ad909ae 0xde4eb8d0c805b 0xec0138eab005a 0x8cc13086e50036)))))))) (q (q (q (q (q (q (q (w 0x13ec00482210476 0x196c15e829b19ba 0x2601180030bc2 0x9e0018cdd0eee) (w 0x88412f83f11d4d 0x66447a835f015a 0xd8472e801b0076 0xb60018cdd0012)) (q (w 0xb201cc18901e5 0xc66e8009139e 0x6c4ed858e805b 0x272c252872708ae) (w 0x3e40c340478a9e 0x19042ef804d893a 0x2c3421540558906 0xcfc02a849f15f6))) (q (q (w 0x98412f801b0076 0x102c1af83d10466 0x11c0168c4d1c92 0xd840a385150752) (w 0x8c66e80090782 0xb600180270dca 0x3042023c63b08dd 0x58c230855518ea)) (q (w 0x8c5ff85eb0c7a 0xea437283610a2a 0x97c13088f50816 0x1561c8804706be) (w 0x127429c8c69168d 0x10ac49689f280af 0xf341e883c31c92 0x177c305863900ae)))) (q (q (q (w 0x97c627804700aa 0x23d41af840b04c2 0xb45f583910036 0xf041b085150752) (w 0x1b940118cdd0012 0x3a016c003004e 0xd840a3802d139e 0x8c66e80090782)) (q (w 0x6c744400f8006 0x1d941b08147139e 0xc66e800f0fa2 0x27a4079400f8012) (w 0x3924193801b0076 0xd840a3800f1b22 0xc01386e50012 0x127407c85008013))) (q (q (w 0x2dd429881a908ca 0x11c0cb827f1c5a 0xe441ca808b068a 0x14541d480f3147a) (w 0xc3728009006a 0x2e9c094862e801f 0x14541d483951c5a 0x7e41c880830006)) (q (w 0xc37280090a62 0xb6041827e804f 0x11e24684b314e1 0x9e00480270059) (w 0x1dd4016c4e30eb9 0x3c2948047004e 0x34b437a400f8012 0x55c3f840278e0a))))) (q (q (q (q (w 0x9e01389df1d2a 0x38dc1ff8c831491 0x9e0138af709ae 0x3c63a8055983e) (w 0x14141aa400f8012 0x3dc58e834480af 0x31d41ed83910636 0x18e41b83ff006a)) (q (w 0x1fa4031892d1ce9 0xc02b86e5001e 0x9a007c009006a 0x1d74347847f18ea) (w 0x9c26f8402804f 0x1f22013c4fb0652 0xd4031c8b10546 0x31d4644406d8142))) (q (q (w 0x1b43b280f300ca 0x24007801b0076 0x13d473a87e8801f 0x9fc298849d093e) (w 0x179402b86e50106 0x2416180e30006 0x387c496800f006a 0x1d5c39a406d8012)) (q (w 0x2403687750eba 0x9a036c00f0536 0x9f4203803b0b0a 0x89c12f8263010a) (w 0x3740368c7502fe 0x3c161800b01ce 0x240018cdd0046 0x4a424e400f806a)))) (q (q (q (w 0xf0c1a28137079a 0x177c30786e50722 0x196c6c985a50b5e 0xd400783950cba) (w 0x337428a83a90046 0x62c0ba400f8006 0xf41fc812302fe 0x42c0d78a8f0146)) (q (w 0x7e424e808b01f2 0xf0c13e852d0a62 0x1cec2ef860f111e 0x16ac2d786cf04c6) (w 0x14541d4865d0cb6 0xc66e86e50036 0xcc43440278046 0x307c3b240338712))) (q (q (w 0xce5148032807b 0x293404a406d850e 0x1b601e806d01ee 0x10ec2e489950ae1) (w 0x9f2038c83707fe 0x20e045807d934a 0xdbc0ab8071095a 0x1c641f87e90ffe)) (q (w 0x2e0c0be86bd035d 0x1d32042c18f00fe 0x256220886314da 0x13dc21d85c9064a) (w 0x396a054c92d00e2 0x1dd43af84a506fe 0x21405481750e6a 0x1b9427d806d16ea)))))) (q (q (q (q (q (w 0x12cc4ed89748153 0x214232810b093a 0x14c429683a902d2 0x8c054873b03f2) (w 0x216045801b0dca 0x1fa43f88e950de9 0x22c042803d1162 0x8c05486cf04fa)) (q (w 0x24007801b004e 0x1dba013c00319ba 0x15c01340858a5e 0x2b52013c0030036) (w 0x22c1138971151e 0xf4367826304fa 0xea4054c05700da 0xca2055c19d19ba))) (q (q (w 0x2f3c3b5405580aa 0x2b61be88b10eb6 0x2f24056850500a9 0x2400180ab0076) (w 0x359202ac00f004e 0x2e0c07a84890586 0x11e403682630302 0x240018cdd0046)) (q (w 0x3c5e48027033a 0x10ec031806480db 0x1b42d085c90412 0xc66e8bc910f2) (w 0x1540138009001e 0x154054803a80ab 0xc66e83a9033a 0x156013800f0012)))) (q (q (q (w 0x127424f8b091aa5 0x14bc23280d900db 0x5fc070806c8153 0x2e42e5852f0152) (w 0x98c01189711706 0x119439d85310a5a 0x24367827d02d2 0x337402b86e516ea)) (q (w 0x232a036c0550006 0x1d743af8711061a 0x1c8a054c75b0eea 0x2a2055c7d1118a) (w 0x9c007800900da 0x6ac05c8b8280db 0x14b44a38b79175e 0x11e42e385c900fe))) (q (q (w 0x2b63728b750752 0x290c05aca051389 0x2b404280a900e2 0x2427d802300da) (w 0x337402b8027001e 0x21a202ac00300aa 0x70c431406d93ae 0x1c40368a430fe6)) (q (w 0x88413088910152 0x22c13f827d0a5a 0x9c00784fb00aa 0x337402b86e50012) (w 0x28403140558006 0x15401d80a900af 0x15600780270012 0x1b60118b030dc9))))) (q (q (q (q (w 0x1f22038c0570075 0x12ac55e40ad9162 0x1d9438887730173 0x3a1c3ef40bb919a) (w 0x15da06cc0b90fee 0x25640ab805b0372 0x1c7c38d873107fe 0x1c9438e87190e26)) (q (w 0x1b428280d90e56 0x364c05d88cd09f6 0x9c02a800319ba 0x7ec0118009001e) (w 0x9c02a8d930176 0x9e00780090046 0x1563ae84df1a19 0x1b94658803b179a))) (q (q (w 0x3e432e84fb0b4a 0x264c32d85e105fe 0x22c202dc0231b26 0x254c3f9406d922e) (w 0x135c27b8ad90876 0x1b603687e90ff2 0x158206cc6e500b6 0x38e27b80db8b12)) (q (w 0x1d743af80f5823e 0x1d9407bc77507e6 0x1dca06cc05b01b2 0x210c5b0876f15de) (w 0x1d7c3888d0d06de 0x1d943ba83f30eba 0x284480803a822f 0x29aa091c8b10116)))) (q (q (q (w 0x1fcc37a8c9d0962 0x1fc43fb8a431d2a 0x48e28283a90246 0x313c04580b510dd) (w 0xec6ae81f704fe 0x14140918a8d10ea 0x394543852e816b 0x174456640e58142)) (q (w 0x48e54687b906de 0x48c3128a951361 0x264c658803b151a 0x2d608b80b50c4a) (w 0xec0b781f71a79 0x1fa43ff832906de 0x16c06c80b5107e 0x4cc0bf897080b7))) (q (q (w 0xf44052849d007a 0x2ebc13d81ad04be 0xafc04580690cae 0x2e9413f85e10bca) (w 0x8c6ae81f711be 0xf6088801b0752 0x188c02383b917d9 0x119415f85eb06e6)) (q (w 0x9c02d803d0222 0xc66e8009001e 0x1dbc14b86ea80d3 0x1b41f180b58ebe) (w 0x6c01e86e50f82 0x24007802700b6 0x9ea036c00319ba 0xafc0368d71196a))))))) (q (q (q (q (q (q (w 0xf437282370752 0x3374007805b0036 0x3660048003004e 0x1a40d78d7100d9) (w 0x1b9400d80d9183a 0x3c013805b007a 0x2c0c0018cdd0012 0x9c02d803d0dca)) (q (w 0x8c66e8009001e 0x30dc13d40098006 0x7a46fc8aeb0606 0x3e00480030752) (w 0x9ec013c57b0cb9 0x369a01ec0030046 0x1a64b8805b8216 0x9f2036c9610449))) (q (q (w 0x1a4045865d0af6 0x140c3b7406980da 0x1d6c3af876b0ee6 0x30b40e0802300d2) (w 0x305410a81d50752 0xf410b82131a56 0x35c400780030a0a 0xc1d48ce90012)) (q (w 0x1a668f8970807b 0x1b61208e491641 0x63c5c185ed1675 0x1a403680630092) (w 0x70400785150046 0x35c400183a9185a 0x2a52034c03d0012 0x2c2411e8a451c32)))) (q (q (q (w 0x82458588e3119a 0x85410981c700b6 0x13d418f40d98012 0x12742f5849f0536) (w 0xedc1de83d30c46 0xf942284117925a 0x22444780c1093a 0x66408588d1022e)) (q (w 0x84c10a80d90846 0x22c633895f04fe 0x14140e3851500d2 0x30b40e08465001e) (w 0x246b880030752 0x368c3f94069807a 0x20244378e511a3e 0x1240c78b3a8113))) (q (q (w 0x127c044806d017e 0x20e443784d709ea 0x30b40e0800f00d2 0x246b880030752) (w 0x15ec2744069807a 0x132036c5c90b96 0x13e4514849f0712 0xdbc041404d88ca)) (q (w 0x1ffc3f48d5302ae 0xee41e9804d107e 0xc28a83a901aa 0x11ca026c009185a) (w 0x2d6402640838962 0x1194075849d01c2 0xee41e9803d0382 0x354036843b185a))))) (q (q (q (q (w 0x1a428a83a90df2 0x35c400780030a0a 0xb04037404d8012 0x127c25984810bd6) (w 0x354036843b009a 0x141428a80690df2 0x30b40e08465001e 0x246b880030752)) (q (w 0x1b421d8064809b 0x1343b281610eca 0x14146b8800f007a 0xa341c7400f8006) (w 0x26a4582403d8ebe 0x1363048a010106 0x1dbc14b80af007a 0x1d943af86eb05a6))) (q (q (w 0x2428a83a90046 0x8c02640658006 0x2400185150752 0x1bdc68d87e2809b) (w 0xa4c14b838e80d3 0x1be0348d1b0fe6 0x1c0c3838e2719cd 0xd7c034806f0e16)) (q (w 0x17842f985050af6 0x8c026865b0cba 0x1be00780650006 0x2dda044ce390ffd) (w 0x22c44ef87e9028e 0x2dda05fc6fd0122 0x24445887f914fa 0x3c05f8a290e1a)))) (q (q (q (w 0x196007806500de 0x1b9a037c3a91209 0x2fe385870302b2 0x346c3b982450895) (w 0x2fe0018505017e 0x13e2034c0690ebd 0x2fe23b80bf110e 0x2a5c3f786050fe5)) (q (w 0x1bc03480bf0fee 0x1941158d03098e 0xc282800908ee 0x15ec6d94065801e) (w 0xea40f48dbb1872 0x1274454807a80d3 0x1be01184f9093e 0x354c3b2407b8482))) (q (q (w 0x22c619803100f6 0x9fc120857f014e 0x1fa2018c27b175e 0xbca03dc8b119d2) (w 0xa6c2f2849d01f2 0x17ac24b806e817f 0x1ec0ae80bf16b2 0x114c547808b07da)) (q (w 0x15e42cf809904fa 0x230405786230af6 0x85c0f58c150b8e 0x14541d4803103aa) (w 0x194034806d08ae 0x3c00185050012 0x13428f8124801f 0x71c00183a90aba)))))) (q (q (q (q (q (w 0x10ec00740318012 0x194034806d0062 0x3e00185050012 0xc627c8a291489) (w 0x2e243e840658036 0x196057806500d3 0x1be00d803b182a 0xea03dca291459)) (q (w 0x157c16a801b00ca 0xc00483a900de 0xc40434065801e 0x171c2bd8cef00df) (w 0xb540374099982a 0x85c10d855f15da 0x241d480650132 0x196007801b0006))) (q (q (w 0xf942ef82bb0939 0x2f2457d83c31356 0x172c2e38b430b3e 0xc28a83a9015e) (w 0x20c2ae800f0076 0x196032804d0012 0x1574136859f03e5 0xc044d78a1080df)) (q (w 0x172c10b821b19de 0x1ee46cf801b0af6 0x10ec037800f0076 0xea428a800900ca) (w 0x2f344bd406f8006 0x220c550849c8133 0x3e451689b1093e 0xf0c03484610132)))) (q (q (q (w 0x14f42ae855f12f6 0x141428a84fb0752 0x367c007801b0076 0x1724037859f0006) (w 0x172c00480650876 0x1cca032c0650876 0x2aa037c7e1118a 0x1be057806f1452)) (q (w 0xb4c2208d3b0e59 0x2ae05587648133 0x1d92037c06f0132 0x2840b040998142) (w 0xf2037c06f0132 0x32a01ec76f0516 0x1f6c436888701fe 0x8f401e88ab0e5a))) (q (q (w 0x1414037804d119a 0x3c00d803b0006 0xc7455e403d80ca 0x1be396886d110e) (w 0x249c15e8db5152d 0x1bc14588ab060a 0x1be3dc80230142 0x1ba057c31d071d)) (q (w 0xec01e80650036 0x1dca037c04d001e 0x1dac3b7871102b2 0x1414026806f0eca) (w 0x1ee4032801b0006 0x1be007803b007a 0x2fe4d58c4318b5 0x17843da8a2b05f9))))) (q (q (q (q (w 0x71c0018ca1017e 0x26bc0b640bf8012 0x194007803b00de 0x32e01e8009112e) (w 0x28404284410061 0x2fc06582bd010e 0x19401e806f02da 0x1414007801b0076)) (q (w 0x2a32007c0090006 0xf6194848301ca 0x196c5b740658cb6 0x19ec01d87b900ca) (w 0x8c18189a10bc2 0x1b940f881c70a2a 0x1be0048003001e 0xec2f080650f71))) (q (q (w 0x86c5d782fd15da 0x126c57585390aa6 0x2401181f100de 0x196001800f0dca) (w 0x13ec02a826700e2 0x1be00780030dca 0x1d7c3e588d30e39 0x37b42488642810b)) (q (w 0xd3c54a40878aae 0x13e41c5818705de 0x1caa05fc30d01fe 0x1c94389871f05ee) (w 0x110405f40cb8e36 0x2a205fc0cb0256 0x3a1c3f940a98176 0x1f6a05fc0cb017e)))) (q (q (q (w 0x1f7c3e88719017a 0x2a41028085017e 0x1bc01d8c49010e 0x3c37280090046) (w 0x22c2037c0650006 0x22c411840859afa 0x129c44940a99afa 0xdac1b484d509a6)) (q (w 0x1dcc72d84f71612 0x1d94169876f0eba 0x2a43b087550ece 0x2143f140a9840a) (w 0x7b404380a90ebe 0x24037801b1892 0x194001800f0dca 0x13d458488ac80df))) (q (q (w 0x239455e883c810b 0x127424f8047010a 0x87c232805b0a56 0x2dd40248d630356) (w 0x353403780650046 0x7b41d48baf171a 0xc00786e50012 0x1260cd8944808f)) (q (w 0x1ffc41c8bcb0df9 0xd8202dc47709f2 0x12740a081710bca 0x12402d849f187e) (w 0xf4467d80430a7a 0x353402380a7044e 0x1bc5d78b8d04fe 0x2400786e503da))))))))) (q (q (q (q (q (q (q (q (w 0x102021c0030752 0x12742ef865b0062 0x88405383d11866 0x11dc5d78b8d04fe) (w 0x3c37281ed0046 0x11e02180030012 0x62c3e580ff0e39 0x2161d48e088093)) (q (w 0x3cc054ca7d06c1 0x9fc0458085017b 0x7b40378b751ac6 0xea4004800f0dca) (w 0x16a021c0430006 0x11c24f84911596 0x1b9400481ed0086 0xda021c003001e))) (q (q (w 0x88404588b90152 0x300413f8baf19f6 0x13ec1d480430436 0x1b9400481ed00de) (w 0x2f2021c003001e 0x21c13f808b067a 0x26ac2f0806f03da 0x3c3728ded0922)) (q (w 0x382400180430012 0x155c67d806f0752 0x1b9400481ed0086 0x10da021c003001e) (w 0x1d7a023ceaf0882 0x1c4c01040498092 0x34e414588c50e4a 0x1d6c531871080b7)))) (q (q (q (w 0x1104145805b00df 0xe6c75780ab0092 0xec055800f008e 0x11e03280430036) (w 0x2f6c14580a100dd 0x124050876e8093 0x10c00d803b008e 0x17843d1404380ca)) (q (w 0x2dbc024c65b008f 0x10c48481c70046 0xc37283a90a2a 0x2ea02dc009001e) (w 0x24ac1b8406f80e2 0x8c037808311e2 0x10c484801b00b6 0x19400483a90a2a))) (q (q (w 0x2dbc00780030dca 0x3c00186e50086 0xd4038400f8012 0xec02480550087) (w 0x1b945b789090036 0x71c28a84fb0046 0x3c00183a90012 0x367c614889a80ab)) (q (w 0x15428a897b00b7 0xc1d480090ef2 0x24740224065801e 0xec018806880df) (w 0x172c2bd843b04f6 0xe44109821b0b8e 0xea4004877900aa 0x19400780350006))))) (q (q (q (q (w 0x154001851500b6 0x1560078009131e 0x71c3728c6d1b01 0x3c4c7800880cb) (w 0x20e1c8800e80d3 0x8c04180271801 0x3ca013c0030012 0x2a22041c0691c2a)) (q (w 0xe4418281890522 0x17cc13982811792 0x20c1ca865b0326 0x13402a80690046) (w 0xd401d80030a0a 0x3c2013c027001e 0x9c32d865d0bc2 0xe2013c0030046))) (q (q (w 0x51c0458cfb1c12 0xd841c8827f19f2 0x17843048c6d171a 0xea4011865b0092) (w 0x3c01a8009038e 0x9c372806900aa 0x1c413540398006 0xec01a8d930652)) (q (w 0x8c013803900ca 0x15400780090006 0x1114375402780d2 0x1dbc4bd87751426) (w 0x15402181751a1a 0x19401d86e500d2 0x9c00780030012 0x10e27d8e608073)))) (q (q (q (w 0xce431f8087008d 0xe437281c70aae 0xe60018009001e 0xe540c984770061) (w 0x154021803900f2 0x9c001800f00d2 0x9c02a816c8073 0x135c6718aaa8087)) (q (w 0x24007806900aa 0x9d46718874808f 0x1f84437873310c2 0xd40348055008e) (w 0x14140048027001e 0x1bf2001c0030072 0x1d1c63a8009824e 0x1f4439180ff153a))) (q (q (w 0xd403480430006 0x386c3ff4003801e 0xbc4004874718ea 0x1c8c18980ff153a) (w 0x32440c540098eca 0x1fa2007c76505e2 0x9e46581891116 0x38240c0803f1185)) (q (w 0x3bc00d81d10046 0x11aa01cc18f0006 0x14b42f989c717ee 0x17c42f583ff09f6) (w 0x136c1068465106e 0x29dc5ba80a302d2 0xa6c243827b04fa 0xd641ab822104a2)))))) (q (q (q (q (q (w 0x1fa445d836f02ae 0xb240e681c90072 0x3e43ff87651026 0x1f44004801b001e) (w 0x3e41f8d510006 0x3c37e8091004d 0x1d9400187ff11ca 0x1fa2007c83f107a)) (q (w 0x17bc0a688371132 0x35fc4968747123a 0x1f44004801b001e 0x20fc41e87650006) (w 0xec0fa80d68013 0x26467782ad1cd2 0x354446580270fd2 0x1ffc15987651026))) (q (q (w 0x17aa007c003006a 0x341c46f82e3092e 0x3a013c0030566 0x2f043ff8723063a) (w 0xc41f8009006a 0x184432d4009907a 0xc0118009001f 0x62c0aa845e8013)) (q (w 0x3fc743818705de 0xcd43e887230087 0x1234320854d060a 0x1d9416485cf0bd6) (w 0x24001860d1022 0x1f444708e76808f 0xadc15982db0fd2 0x1d94004860d008e)))) (q (q (q (w 0x196c43a40098006 0x18343088874808f 0x1c340c987528093 0xe2407f89df13f2) (w 0x12e455987330726 0xccc3ba87e1091a 0x13600180671b06 0xb242e783130085)) (q (w 0x1c3202ac82d0eea 0x35fc4968d7b1166 0x196c3f080550e66 0xc011804d008e) (w 0x24b404d40478012 0x233a026cd7f032a 0xe4c0268733148a 0xb8c30880490fc2))) (q (q (w 0xc02385f30c1a 0xb8c1c840478012 0x2a743a8404d8006 0x1cc454983950326) (w 0x15632287730fbe 0x12ac27a8c751259 0x116455340658c8a 0x64c16d870f0bd6)) (q (w 0x15403283950722 0x19144bd86451526 0x1542578d8280ab 0xc0048047009a) (w 0x1965ff844880ab 0x10bc4f34069856e 0x13dc28089710306 0x24b4004802d00f3))))) (q (q (q (q (w 0xc6bf80690c8a 0xb60268055008e 0x502023c4650891 0x512026c48d092e) (w 0x50a02ac13b0926 0xb742f5848d092e 0x156001805505ca 0x1409f84b700a1)) (q (w 0x11544ee84491a9a 0x20e17282df0392 0x19615b82e300c9 0x11e00182b7008d) (w 0x2acc2f58d590105 0xadc0328055008e 0x32fc31040478006 0x127c09f8c3300cb))) (q (q (w 0xc0e482e509ea 0x154496801b0012 0x192041c02d0336 0x19600480030392) (w 0x96014802504fd 0x267c23b803302e9 0x20c012848b197e 0x2400181c900aa)) (q (w 0xb40cd80470036 0x4f401280648053 0xb842f5848d092e 0x24b401482e305b6) (w 0xb40cd801b0006 0x943088052804b 0x25402e40258006 0x88411f803709ee)))) (q (q (q (w 0x28c296827d17ee 0x1b945ba81c5175e 0x172014c92d039a 0x24940b0803380f2) (w 0x267c24382410af6 0x6c00480030392 0x2ca2023c053125a 0xa202ac00308ca)) (q (w 0x6c0048003008e 0x1540298351004a 0x39347118acc8053 0x80c01b8d7100ba) (w 0x9fc01f8221038a 0x44c1a6804d04fa 0xb7416d848d092e 0x17a42f3829b056e))) (q (q (w 0x2400181c90052 0xd44012801b005a 0xa602a8053125a 0x35c47268a851cb1) (w 0x44c026803f038a 0xadc16e82db08b2 0x13ec2f485e70536 0xb400480030052)) (q (w 0x24b41a880250036 0x2382014c05500a6 0xa60018029066a 0xde3ba80f50eb9) (w 0x9fa019ce4d0066 0x1b9424e834d0a62 0x112423284270216 0xb8c16f80250066))))))) (q (q (q (q (q (q (w 0x24b427a849f05ca 0xc01486110036 0x9fa019c009005a 0x5041a6803f0406) (w 0x184c6b884871a9a 0x24b427a849f0066 0xb8c17286111ab2 0x6c01280290c1a)) (q (w 0x9600480030392 0x26fc56484ab0e39 0x233427a8a45181e 0x24b4012802d0012) (w 0xa60018023001e 0x17ac24686ef0c81 0xce01480030c1a 0x2401982db0445))) (q (q (w 0x19c49680030c1a 0xdfc3fc40338052 0x112201fc90d0e7e 0x19c019803f056e) (w 0xc014860d00aa 0x1c7454e87408053 0x9407980290f96 0x6c02b4025805a)) (q (w 0xa600182b704ce 0xce3f08e190f91 0x135c3d640478d3e 0x13640787e30112) (w 0x11c43a8e190fed 0x29fc3994047809a 0x127c4d887e10712 0x2402388e10c82)))) (q (q (q (w 0xa6c011800f005a 0xc16d82b705be 0x18c6eb87c6808f 0x256455287f680a7) (w 0x35341a686f480af 0x9ec5d7827f1162 0x190402980571bae 0x28a44d88443093e)) (q (w 0xb7c1a882db05ba 0x11c0ea80290076 0xc00782b7009a 0xa6004802d0046) (w 0x1fe44888dd70615 0x684014882d10aa 0x3c15b804d008e 0xb400480230006))) (q (q (w 0x3c15b804d0066 0x2401680230006 0xce1f980368053 0x2415b802901ed) (w 0x8c001800f005a 0xde3668ab28053 0x25ec00d82411bc1 0xd841af8147006e)) (q (w 0xce3af83f30066 0x62427b842f0999 0x1ccc4e9886e806f 0x10ec2788441008f) (w 0x38dc01c803109ae 0x20540c380f913be 0xd840a38d59006e 0x3c01680290066))))) (q (q (q (q (w 0x240118003004a 0xb4019803715c2 0x8c00781470012 0xde014800306c2) (w 0x1ec267842f0311 0x12343208335030e 0xdc3068ab308b2 0xa40198361028e)) (q (w 0x240168023001e 0x1540f740378006 0x63c47384e10092 0x1ccc71b8d7701de) (w 0x3a1c0c389df012e 0x21541c487f91222 0x13543f0882d0f52 0xa401984d709a6))) (q (q (w 0x94007802d006e 0x9600480230006 0x1fc4513850500d9 0x397c265879b15b2) (w 0x10ec2f485eb08b2 0x150c3cf403989ee 0x1284318825b0093 0x1a0456c864d00ae)) (q (w 0x1f943fc82930fee 0x1eb43f1877f0f92 0xf7416485f30c1a 0x1c2026c4f509ee) (w 0x9402680390036 0x8c00780290066 0xdc0018009005a 0xec0ee897a801f)))) (q (q (q (w 0x634734822103ea 0x2f040e881cd0392 0x754246854d074e 0xbfc171865b0606) (w 0xc00782b3092e 0x35c40e240258046 0x22c4050803b183a 0x11941d38bc117a6)) (q (w 0xbfc17185e90dca 0x12342a682b3092e 0x11a014c00f0006 0x13c422086330c96) (w 0x20541c580310876 0x196c1828bc10052 0xacc24b82ff05c6 0xc246854d0046))) (q (q (w 0x1c72014c009001e 0xa4407880d16b6 0x153401a8bc10012 0xbfc171865b091a) (w 0xc00782b3092e 0x27c401e40298046 0x1414296803b0f72 0xd40e88029004e)) (q (w 0x196c1818461074e 0xbfc17185e90046 0xc00782b3092e 0x7bc4bd819d004a) (w 0x11945e08035004a 0x196c170848d0a9a 0xacc24b82ff05c6 0x960118003001e)))))) (q (q (q (q (q (w 0x17a401385050611 0xbfc012844905c6 0xc00782b3092e 0xa4549402788ca) (w 0x940798449004e 0x153417f82e30cb6 0x8c246849708ca 0xc5e082b30012)) (q (w 0x2c9c0bf4025801e 0x25ec549850100ee 0xbfc36580f915d6 0xb943088d591b0a) (w 0x17ac51c85f105c6 0x3c1598bc1004a 0xe01180030012 0x296c004c319071d))) (q (q (w 0x199c3578541037e 0x16043678586801f 0x177414d88de804b 0x9e2e784fb0a12) (w 0x1dca014c3330721 0x3344016c711063a 0xb8409e4031860a 0x82c1af40338286)) (q (w 0x55c69a403786c6 0x2094021872e8073 0x2840f0403d8fba 0x352440540438116) (w 0x22c633803a808f 0x218a026c18b179a 0x2744382405393a2 0x15e171865a80ab)))) (q (q (q (w 0x161a02ecd191245 0x18e12083a9074a 0x104c2b8406599d2 0x10844e54067881e) (w 0x13f43f7406d989e 0x121c00d40718fe2 0x16745568e4680f3 0x17c1e486a880f7)) (q (w 0xf5c22e845b13ae 0x13f42f7843900ce 0x17e1ff8c190f36 0x337a033c8db1335) (w 0x145c18083030436 0x2160028c7a8107 0x32aa030c06101a5 0x212043c5350436))) (q (q (w 0x33745de4089821a 0x275c3cc409596aa 0x121a04cc1a3034e 0x26e0e382330e4e) (w 0x26c1a38191006d 0x8cc1ca839104fa 0x29a01bc03517ee 0x9ec13e802f199a)) (q (w 0x25e45f1402f8466 0xbc01b8a61193e 0x35ec00a402f8c8a 0x22c13f81f90f22) (w 0x25ec0af81470312 0x5610d83470b66 0x25ec00a84d70089 0x36241b08a69028e))))) (q (q (q (q (w 0x86c01a802f068a 0x65c32280370722 0x16342434015805e 0xd400a8c6b0a9e) (w 0x563228037193e 0x2b245ad86630e5d 0xbc0378764805f 0x123c5f182e300d2)) (q (w 0x31d429e8c9f006a 0xe541828015032a 0xbe32280370436 0x8cc1a3854f09d1) (w 0x540ca8035005e 0xe443228037072a 0xbe0a5874e802b 0x1cbc01a88c50fb9))) (q (q (w 0x1dc201bc01b0ee2 0xde3e180370142 0x11d41ef843d0091 0x18d427c82d904b2) (w 0xe2c692838f0c66 0x202c18e88250f42 0x2742024c72f0956 0xe0c16682ed04d2)) (q (w 0x298c1c58283050a 0x19742c4859d10ca 0x134442687a10696 0x21ac26b887309b2) (w 0x202c3e1830d1156 0x15644ff4069806e 0xda45b886730d5e 0x298c1c58283050a)))) (q (q (q (w 0x135403487f5061a 0x213441287a109a6 0x1a601b880b0f86 0x19cc0ef82cd05d9) (w 0xa144e5854110ba 0x12a421d843d0506 0x298c1c588710946 0x1e8402484f509ee)) (q (w 0x22ac435884d104a 0x202c39787c3061a 0x1a63978069006e 0x94c3fa8963051d) (w 0xc54223800f06d6 0xa2c4558d47060a 0x1f0c42688250f42 0x12a425180371016))) (q (q (w 0xb1a007c4ab10e2 0x80407582df009e 0x1be0158a170c82 0x26e4d889c10ab1) (w 0x1854268849f0cbd 0x10ec5a184f709f2 0xa1404d88731c16 0xcb41c7838b17be)) (q (w 0x20943d083050646 0x1f0c413884f109a 0x35b204dc0371016 0x1e6c2f784a30952) (w 0x2614268886509ea 0x16ac28489b50cba 0x26c4268bdf02e6 0x1a042db804910e2)))))))) (q (q (q (w 0x1cbc03487dd006e 0x134455b81f28153 0x1574748849f09ea 0x2ae4388827109e) (w 0x219426c896d0705 0x166c24f87bb09ea 0x2a416488a30c2e 0x21c442687a10156)) (q (w 0x1f7434085b70092 0xa14141887300d2 0x2a601b880b0f86 0x13d427c84d30a8d) (w 0xc545b886730ab2 0xa0c14280a90716 0x1a0442688250f42 0xdc405872f0f86))) (q (q (w 0x1fd44b182708153 0x202c3e1836b04a6 0x10fc2a040ab806e 0x156427a84f909a6) (w 0x2ac1c640bb8d02 0xdc40587c30506 0xe2c4e080a88157 0x1e843398315071e)) (w 0x2ac412884d0176 0x12443886810136 0x1cbc03487dd0b6e 0x24c0371016)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,243),(3,1026919682631073927),(4,35737349464089),(6,129204697268392),(7,599218293790351832473280389145),(8,1026919682631073939),(10,8892384591956231446653),(13,1425561),(16,247607957531392624566368198670),(17,1990877),(18,1058470170803470504),(19,8375646064413279936594),(20,16711688373),(21,1121528813870317752),(22,1116976274834137118),(23,1089956879381291035),(24,9150409317152643817502),(25,7969808679346279465096),(26,1581239),(27,133053860397170),(28,102265050619931),(29,1425454),(30,73146727386137714628132895),(31,1135009371148263485),(32,1135039063196958762),(33,11408760847),(34,819738701507846170),(35,8929088885480067883033),(36,599235823214907398975480668200),(37,4243233079294842822703),(38,128104446287894),(39,1121499123901980838),(41,1080992560946446378),(42,1053921484889997328),(43,139102986379445),(45,139104396075236),(46,68915671624572380950765718),(47,284758551601791844286090985486),(48,282272998751415932072799461382),(49,129205704024239),(50,15772115119),(51,1139531664017686696),(52,8929007841581120364599),(54,136905372786893),(55,41377130308681978557712464895098028166),(56,8634112156672665083962),(57,139104396075234),(58,13086711822),(60,1035927981263224985),(61,1139543212648317149),(62,788208004142424090),(65,8597025012095827361942),(66,8929061901823173116039),(67,9150666051479267647654),(68,8929061901823173140615),(71,109413152374919),(74,75264524642111064458494120),(76,1916963),(79,2312358120432929795938135138451462),(86,837769589873172494),(87,66524815949849),(90,1080969473349263390),(92,9335043359742018125849),(93,1837523630058651673),(98,65289668811875002524770439),(105,282270278373146871828672757766),(107,58639654561377445085495434),(109,59929893937182),(113,59929894027294),(130,106114214731921),(132,100617461899411),(143,563009333223759931),(147,2080555025),(150,8486344547104015622312),(151,1121529362283692178),(152,4462667441650463633521819805425804),(154,1139472834641920048),(179,6789226010846232305690),(187,5792971277609987088524),(194,7181221902),(207,80273610948643),(212,873790146729820294),(213,873792345753075846),(215,124804368777350),(223,14905419600110310195234),(226,873797843311214726),(233,8412526041763293757582),(235,517967838250942491),(236,68915671624572380950904982),(242,10847144907794660253719),(243,10847144912192706764806),(247,8117405149934361149586),(254,819750800968704134),(264,8670987639222433071242),(277,12282306713),(278,10994520702001000833034),(279,129207784399023),(284,1134986277444780048),(291,837765199746654346),(293,1053944578930204810),(294,1053944579064422538),(298,1139547611097038878),(302,15704088606),(311,127008761127081),(326,1116998272918429726),(334,132505983983810),(340,11289668611578937106450),(341,14832705692),(344,101167352160403),(346,102816485163155),(348,1044953873154768926),(354,1089971177462849682),(355,1089973376486105234),(357,9150666030035837517881),(359,112434676557185976996888658),(360,9335174030110903435477),(361,131947905556510),(373,563016481593196641),(380,1121528813869793431),(392,544992183451983894),(408,8412584594056007590023),(416,8117346601489736564881),(419,1116994424628682904),(422,65288783350142316842197135),(425,34760307077106081101725702),(434,102816283836459),(459,8929093420972244148338),(460,106115221397649),(471,8121000024),(485,58830381899805),(489,126457260597382),(493,12953297049),(499,7416487435122425118868),(505,16912195614),(515,13691871370),(516,15906463915),(524,873799495061987497),(534,94012204007450),(563,133055135768722),(571,16107307089),(579,1035927981598785704),(583,9187505475537685831852),(588,72846525446946367144100034),(599,14563647585),(606,752164363649351735),(624,8120967241),(628,1049465169229766826),(630,2515308499047396165929477815418908),(639,194620672491619),(640,102265050619926),(643,14563278878),(644,16242229475),(645,16242262243),(672,15052993570294320398402),(688,129748882300958),(692,1117020816129196200),(693,1117024664621220008),(695,136904701403248),(713,136904701657289),(728,1080994218401956012),(729,76171477306278366437277864),(734,684613670324084766),(735,75264524628593670587252920),(737,9187505475537820049550),(738,1121515066753458342),(746,4243233062798678638618),(759,7181402138),(765,563013182588420181),(769,297140974714950986839901093940),(771,112434676557185976996626482),(781,76473598022154291630325941),(782,1117027414004564148),(783,1117027414004367540),(787,16174129233),(807,563013732679901244),(810,78619041062941),(816,14351864145614343323654),(817,563016481593163832),(818,14499438098204019736582),(819,297135835857880420980431011864),(821,14315123789751604543522),(823,40686628233247),(824,15089733908562725388294),(825,15089887040847405711394),(826,138544975421470),(830,1121528812863299737),(831,2271877479334687806636249575604240),(832,794701),(834,14832771169),(837,3186983),(841,14462490561363849658374),(844,9335174029561080512725),(847,544971292731129894),(850,9298280541961001042089),(851,80273610948709),(853,3187015),(854,14647165200672710262850),(855,14942313105852063088706),(856,80273610948638),(858,1035908187906162790),(865,1089951383434608754),(866,1080944184179867760),(867,16175169737),(871,130304208887976),(875,132506654941329),(881,1053922586415644778),(888,1080962878159519856),(906,684627416971264024),(925,130303873360038),(929,73146838206245638688153714),(933,1139540462124204226),(958,819735405792378934),(960,837749804301860922),(963,14831984737),(966,80273610948704),(969,1026919683100868776),(981,1135006073687965820),(983,1080943078694838302),(988,105565397712943),(990,11419096704145475143537921923813695223855988465698),(992,132506923163821),(995,1116992773347090480),(1014,76473745650164369345388712),(1035,1139543208419590174),(1047,1134987379708313724),(1065,11677196303),(1068,7158178969948368552070),(1085,62128917135430),(1092,3959676950),(1095,1026940025743884441),(1097,2028448957264014187371642338213922),(1102,74962256293719262832951494),(1105,1139547609419407541),(1106,1089973926577488042),(1107,828762948495417479),(1110,1080949679992873053),(1111,828762947153240211),(1112,3959676942),(1114,4464621021529241034800),(1115,4464621025927287545904),(1118,864791192133902366),(1122,30238650343438),(1123,136905372786883),(1124,139104596893867),(1125,68723839295544),(1126,1116998272919207993),(1127,544999332492271641),(1128,136904768422041),(1130,1139543212648317130),(1131,15839289450),(1132,127005875364010),(1135,1040432131183337622),(1136,136905573728409),(1138,1116998272918749241),(1139,14315123807345938333762),(1141,139104932995265),(1142,2072805),(1143,58639802166859630468505734),(1148,129205167055014),(1153,1080963972637327414),(1154,1121502972125503657),(1157,1044962120432017583),(1160,138550948364302),(1161,15503745190),(1164,1053968764360220768),(1165,116560246309013),(1166,85768349671451),(1168,102816082436235),(1169,68915671624570731414888598),(1172,842274297670213779),(1173,16175014089),(1174,16912711773),(1177,35737886384145),(1179,9298244509315087302825),(1180,1090000866155315312),(1181,102816753819802),(1182,2028404386284037923462673126735878),(1183,8855279414832968810608),(1185,1135043453391888414),(1190,7674633752569162375303),(1191,544999333096251417),(1193,132506923434157),(1194,1094503917571096749),(1196,66524816007216),(1197,1139543212648317098),(1198,252231818991026191),(1199,129205167054990),(1200,16980344949),(1203,1116999922856960055),(1204,1117027414004408500),(1205,139096073445464),(1208,102265050619918),(1212,12953493657),(1213,138555109343262),(1219,563012083009585200),(1220,136345616105497),(1221,7084252354570109820987),(1222,1139547611030438069),(1224,1040455772025577647),(1226,1135039063197065312),(1227,76473745596115677668245698),(1228,1139540460647653546),(1237,136905573990569),(1240,8389402712),(1243,563016481593032760),(1248,123617277192009961460531234),(1249,869283249036984379),(1253,136905372786896),(1256,7248633898),(1259,7181451306),(1263,2080587793),(1267,68725986902042),(1268,3154370586),(1270,62129655578721),(1271,68727262249057),(1275,594245071879327059109264850984),(1277,6510280733),(1281,66526963793945),(1282,138554169589835),(1284,109413756493959),(1285,1121523865061089449),(1286,7158165463545855164550),(1287,134698563895388),(1293,116010826260627),(1294,1121523865060974759),(1295,9596821526),(1296,1121530463808970968),(1297,1040455771153162409),(1299,1080966172666748955),(1300,8389402704),(1304,1139547061408899245),(1307,132506654998697),(1309,517946396431958042),(1312,1116992773347344434),(1313,8389533793),(1315,139104933011692),(1325,123616834470152191827386402),(1329,35737819283481),(1335,563016481593196636),(1337,123616539322239865447612450),(1338,8486322025257118032006),(1352,2080612366),(1358,30238650376217),(1361,9187451394952519974969),(1367,1765467133854670854),(1370,110016824881923523581935690),(1374,1139531660124684344),(1375,1468229558985113672),(1376,14831853656),(1383,824258249557745814),(1384,20771621605574722358532351492748804162),(1385,9335079443521531822237),(1388,7584096348),(1393,132506655146185),(1395,123615100178952993743429642),(1399,1121528813869342812),(1401,8929061901822569136274),(1403,1135035756072149085),(1405,1121521666105114818),(1407,623997044361412295409798979800),(1408,139104396075228),(1409,139103993299117),(1412,7584096344),(1418,139104932823221),(1419,15571148995),(1420,1089973926376145066),(1423,1089950282312065105),(1426,102816619602074),(1431,819754099772031030),(1432,463924643125338182),(1435,626472622319213125292392915116),(1439,1139547609419415733),(1441,8892357580805304238225),(1449,7158178974346683564166),(1450,1026919682631073959),(1456,66524816048153),(1461,14942159955973921529862),(1462,35738087759897),(1464,122105197422654854925770786),(1466,127005338247303),(1469,1044962122311000233),(1470,1058470170870497418),(1478,127005338452137),(1482,522480785270726711),(1490,1040432681274695830),(1491,7158124910807975280774),(1493,8523413684433464967302),(1495,11745411211),(1497,517946396499173414),(1510,3154370582),(1518,163425616307353245215308726278),(1519,1089970077414260850),(1521,1026919682832433320),(1522,98967590600734),(1524,106665178685610),(1525,106665178685613),(1531,1135039612953886892),(1533,1094503917638443174),(1534,53331682877454),(1535,134156727574675),(1541,102816082665626),(1545,102265051127866),(1547,7181303878),(1548,7181303822),(1549,13355270158),(1550,100617260753031),(1552,1139544862251368620),(1553,1058470169796796554),(1554,1058470170803527855),(1557,127008761045127),(1558,96218610016391),(1559,6899893027717365506078),(1562,139104395567134),(1564,873799495061987494),(1572,1053944579802652841),(1575,136905372827879),(1577,11745443855),(1578,6510215197),(1580,1117024664621359272),(1584,6510190618),(1585,1121502422503882782),(1586,1121523862846480534),(1587,128104850071694),(1594,12953297041),(1598,517972787999858726),(1599,128106460790951),(1606,4929100957977402469016370397888576),(1607,11745214503),(1608,11744370703),(1611,9335174016363987919017),(1614,9187564032778806075537),(1615,1974501),(1623,1139543209896419485),(1624,127005942538415),(1629,100615447625752),(1633,53331280142350),(1640,101167352135833),(1641,1085496718383669419),(1643,139104395952301),(1647,8412557571359201657000),(1651,544999334170386488),(1652,129205636915375),(1653,1012654900665982928595003260938),(1654,8670811983992216232071),(1665,1058448729051619497),(1673,517946396499173398),(1675,810742502202212376),(1676,824254950418882710),(1682,1089954680828477532),(1684,131947905646622),(1687,98967590600800),(1689,10469466139),(1702,873792346222944394),(1710,1067480117562171565),(1715,7584096285),(1716,6863017558368784269427),(1720,129204361502859),(1721,129207784300683),(1723,117570471175457090184601610),(1724,76171514199766513991082155),(1725,6510313489),(1726,11745411087),(1727,106115020071065),(1731,133603750527158),(1738,130299712045153),(1739,9335137971074227364009),(1741,8929174493463661822102),(1743,139104396075216),(1744,7158178974345274146950),(1747,55616380669045303061651592),(1754,3959808031),(1755,11677728792),(1756,1080992559939502094),(1758,65288783368158364753363089),(1762,101167352111239),(1767,130304678666394),(1768,139102986346675),(1769,75264229273503114548084790),(1771,3288653839),(1772,136905372598441),(1776,128649034711066),(1779,131951059804241),(1785,6510280721),(1786,102816082665614),(1788,100617059377294),(1791,1139547609419391129),(1792,7158178969947429101702),(1793,63229100089386),(1794,75263602025642968384438417),(1799,76473450448206100000424093),(1803,9335119933581074186256),(1810,139104059400272),(1819,1134986277444886544),(1823,128108541304966),(1824,66524816048183),(1837,1116992767508578334),(1845,91812375379982),(1848,6899861494274374975636),(1851,684599923878322207),(1852,139101979648157),(1853,30238650343441),(1857,128649303654426),(1864,1121528812863414441),(1869,8412557569709195894923),(1871,30239724134425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1966182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c22004c2850011 0x24024886b001e 0x1cbc3e180690fba 0x2c2007c0371016) (w 0xa246f98933023a 0x202c3e180930886 0x1cbc0078709006e 0x344267400f9076)) (q (w 0x4c201bc151030e 0x6c0074049831e 0x641a780d2801f 0x484177805905b2) (w 0xc4c462894f030e 0x66255882501fe 0x248438481270ee1 0x1f40074069801e))) (q (q (w 0x1d3c3b8814906ea 0x1dc432a87f510e6 0xd6203ec7f50e9e 0x277c384409386de) (w 0xe5403e81930ee2 0x24c40586450696 0x24e3a585c880fb 0x2a6413809b8d8e)) (q (w 0x16242ce89d110c9 0x2a603e88730152 0x19742a083e11b29 0x7404b84d10ce2) (w 0x318445884f708e2 0xd6c2208b09019e 0x2a4439886b030e 0x20943d087f500fa)))) (q (q (q (w 0x21ca00ec83b109a 0x134426b85890cba 0x90443285ef13a2 0x20ec0078221003a) (w 0x740218188803b 0x127c5608178803b 0x3e46d3834d0166 0x63c41d801d028e)) (q (w 0x29405186c301da 0x9f4045818b001e 0x55c3fa407d801e 0xa6c1b0801d014b) (w 0x9fc0ea814705e6 0x2a600e8a1f001e 0x37e45ef8b250149 0x3c50f80a90fba))) (q (q (w 0x24e2054c01d028e 0x10ec22080ab8b12 0x9044328c1913a2 0x2a40c188b10fea) (w 0x74007807d0442 0x110414c407d9076 0x21945ef8c19040a 0x1fd434e8ce91276)) (q (w 0x1e8408188b116d6 0x3c1338827104a 0x20ec00e8183028e 0x1f7468c87428153) (w 0xe2c1c782590152 0xe5c405800f01f2 0x1c2403e8305031e 0x2c619587428153))))) (q (q (q (q (w 0x2ce0a3893b0149 0x84c05eca1f04fd 0x1f405480b317be 0xbc384801d001e) (w 0x75404f402f803a 0x22c02c808d04fe 0x16600788250316 0x60c66184c51af5)) (q (w 0x16641d801d00b2 0x371450680f900d1 0x1f74058892900ba 0x209c427834b00b2) (w 0x74052802f001e 0x13dc58f883a805f 0xa743f640599076 0x21c465888a3162a))) (q (q (w 0x298c182831d0fba 0x7240078827071e 0x127c451887080d3 0x1f641d84f51a4a) (w 0x23658a80b910e1 0x234268807d0079 0xbc3978069070e 0x21c201ec83b0592)) (q (w 0xd401487dd0032 0x1cbc41d803d1016 0x135c02c4019805e 0x135c41d403d9076) (w 0x2b640558ad080b3 0x349421d83dd087a 0x21cc02c84f709ea 0x20ec42688250032)))) (q (q (q (w 0x104c3014019805e 0x194432983dd0946 0x209427b84f51a4a 0x20ec26b883b0e5e) (w 0xb24017887300b3 0x2d8440540698032 0x2c5402b88710722 0x1f740148046811b)) (q (w 0x1344692807d10e2 0x1cbc00c8069011a 0x35f44624019805e 0xd41c887dd0426) (w 0x134455e4029801e 0x20ec692831d0956 0xc344ae40478e5e 0x1f7407f88c514c6))) (q (q (w 0x202c0238871120a 0x1cbc00788270052 0x11e00c8bdf005e 0x2f7c01780290e5d) (w 0xc3417740298032 0x2d4c14d87dd01fe 0x1a6007882706c2 0x1fd41b78b6d00b1)) (q (w 0x3c01e8c2d00d2 0xbc397801d028e 0x11c439801917be 0x29200cc0291016) (w 0x209c007801917d6 0xb6c46f400f803a 0x3e00787708033 0x224a00ec54f1af1)))))) (q (q (q (q (q (w 0x9641ee84a105b2 0xa61c586350c62 0xe2a017c1f919d9 0x90446c403d8c52) (w 0x236412180d6808f 0x16601a81f70ffa 0x9ec615821b1919 0x14140fb80351962)) (q (w 0x1a602c81f717f6 0xf141ad81d70871 0x288c10d84fb1216 0x88411b808b0f26) (w 0x32c413d827f05b6 0x16414d8069001e 0x7dc40180470fc6 0x201a023c0350f62))) (q (q (w 0x26441e28047030a 0x142c04580350f62 0x1ec40fb827f008e 0x193a023c003006a) (w 0x2a8c46540598bea 0x130c2ed406986de 0x134c26a88e680fb 0x27e59b8c20811b)) (q (w 0x3782001c003001d 0x2c5c40d40a59a66 0x2ae57d8b3e8153 0x2c60ed81e31279) (w 0xf243568b31182d 0x15dc1168bdd0d22 0x37d449140b387fe 0x2fe05087628173)))) (q (q (q (w 0x32e255896b119d 0xb1a068c5bd0ee5 0x173c30f40d38b9e 0x3662e7850a81ab) (w 0x119a070c5cf0589 0x173c28440e58b9e 0x3c62e7896881d7 0x2bca079c5cf15fd)) (q (w 0x173c30e40f58b9e 0x4365ff800e81ef 0x3a089c5cf1461 0x25540074117948e) (w 0x4862e78d9a823b 0x3a011c023001d 0x173c452400f9b0e 0x4962e78b188247))) (q (q (w 0x212093c5cf025d 0x173c04440858b9e 0x1be2e7806e8113 0x175204fc5cf013d) (w 0x71c49b412987fe 0x92c6e883608257 0x16a430d412f839a 0x4c60e8865d0cb6)) (q (w 0x1f62099c30f1765 0x7243f6413793a2 0x1cf424f89fa8277 0xc1455e413d8fa2) (w 0xe3a0a1c49f0726 0x18a42a0836b14e6 0xf62fb85f9007a 0x5162ad85ab0b99))))) (q (q (q (q (w 0x5362ad844f0b99 0x73c0a68ad319ad 0x13f45ca414d8b56 0x15bc46b881b0fce) (w 0x15da0a7c5ab0b6e 0x17bc27e814706ca 0x206c0a780e107fe 0x514569801311ae)) (q (w 0xb9c4e586590be6 0x16ac08b81cf039a 0x1d92070ccd709a2 0x53460c86fd0122) (w 0x1ec27b8813106e 0x13442d5811701d6 0x16ac070843b189e 0x1ee001811319ae))) (q (q (w 0x24a070c3b309d5 0x196424280e10556 0x1ee03d85ab0cba 0xbb2049c1c70259) (w 0x2bea070c2ef03ca 0x1bca089c7d50f9e 0x4f40a181930886 0x1f7c27a84d109f2)) (q (w 0x1f444d887e10226 0xf42764117893e 0x18cc107825907be 0x23343e38b610c6a) (w 0x45c3e5888f0e32 0x44c4d884d50fbe 0x1f4c24f84f509f2 0x1f543e787cd0ef6)))) (q (q (q (w 0xf63e8813d02d6 0x1f3c1de8e0f1205 0x127c3e887d5076e 0xf601e87e1027a) (w 0xf601e84af0fa1 0x253406180770351 0x319c0e9407784fe 0xec42b580a88227)) (q (w 0x2e3412080d88153 0x1ee4023411784de 0xfc4c5880e808f 0x4f61828166825b) (w 0x72c4768a430f55 0x327c42581d1039e 0x14f42e041439066 0x4b401f87e2828b))) (q (q (w 0x4b611c86fc807f 0x53649680390995 0xf0a011c0e50045 0x50c447414f8286) (w 0x56e0a1889c82b3 0x1a008c1430021 0x50c07940078286 0x5760a18afa81e7)) (q (w 0x2b4a0b0c143132d 0x50c3c941638286 0x59e0a18be282cb 0x248a0b4c14319bd) (w 0x50c74d416b8286 0x5be0a18b4282db 0x123a0b8c14303b1 0x50c2df41738286))))))) (q (q (q (q (q (q (w 0x5e60a185c282eb 0xcc20bdc14316a9 0x50c02e417d8286 0x2560a1809480bb) (w 0x16a05cc1430171 0x50c055405b8286 0x44e0a181128157 0x61c0a980b105e1)) (q (w 0x20d404987e905de 0x93c3e888311022 0x7450f827c8163 0xcec39180ff0162) (w 0xd43e8830502e6 0x2c61c888eb0eca 0x50e69789791ced 0xe443b287e91892))) (q (q (w 0x1ee01a87d100f6 0x48c2c4822113a1 0x204c03d80030136 0x1ee1c88035106e) (w 0x54e03d8015107d 0xd43b281430fa1 0x1fa41c8807b0256 0x24b4741412b82a6)) (q (w 0xd1c1ed87470292 0x1ec0a987e90256 0xe4401a80b10eca 0x5cc04f800280f7) (w 0x29040308044813f 0x21642ba801702fa 0x17d40868be90442 0x265467385f30c02)))) (q (q (q (w 0x5cc41e809f107e 0x20e43b288111026 0x20d41a5883700f6 0xd40498305006a) (w 0x31d423b40178722 0xe0412c8747130e 0x1a34070829f037e 0x20443c584110d5e)) (q (w 0x1f4428e82671062 0x48a022c839006a 0x152402285750442 0x26dc31883e108e2) (w 0xd42fa8a6f00b2 0x1161c883051072 0x5e4391808b1189 0xe44022883d0676))) (q (q (w 0x20dc3b280350fa2 0x1ec4ca883f002e 0x27c1c840178006 0x1ec409801717d6) (w 0x11644487e8802f 0x11407f89c30e45 0x5c3f480350fa2 0xe2a00bc3950eca)) (q (w 0xa143de85411382 0x2fac6318390808b 0x10e202cc75d0ec6 0xe6c2bb822118a6) (w 0x1d82030c3a1073a 0xec1ce839b0cde 0x334c5bd406180c2 0x132203dc553171a))))) (q (q (q (q (w 0xe742ce865d09a2 0x55c4f34093873e 0x2074049882d073a 0x1943f2409380c2) (w 0x186030881d0126 0x2042032cb8d0019 0x19bc3d9406180c2 0x1d841ce839b00c2)) (q (w 0xe6c43d881080c3 0x1860308821073a 0x24e04b81550311 0x27e03080fb19d5) (w 0x61c0c5815115cd 0x1c7405d8093013e 0x1d7c3ff87831002 0x2e9c42940b180c2))) (q (q (w 0x1c42086c08b0d62 0x34427a41239312 0x287413f412b89a2 0x2ec00486728287) (w 0xad40b2400980c2 0xd841b18c0b10b2 0x17dc2fc89f68293 0x4f609e838a82a7)) (q (w 0x5ce0498d770119 0x18427c84f5087e 0x2341ec8c1682fb 0x13a0bfc06109e2) (w 0xcb45058181842e 0x199421f8aae8307 0x62c08184350872 0x5540a8818580c2)))) (q (q (q (w 0xbc49f8362831b 0x57c6d0402f8482 0x160058013000a 0x2ad20afcd130fe5) (w 0x1840b9419787fe 0x666030867082e7 0x1aba0cdc0610d59 0x184473419d80c2)) (q (w 0x6b603085408347 0x19920dcc0610cc1 0x1845b541bf80c2 0x70e0308bdc8383) (w 0x820e5c0611aed 0x184333402180c2 0x17e030805e839f 0x205dc0610175))) (q (q (w 0x184014400180c2 0x2ce03080b28053 0x112046c0610119 0xd4023404580c2) (w 0x15c412b81c2808f 0x1dba030c3ff13ae 0x1fcc1b4866b0396 0x6e20e1c79d1092)) (q (w 0x2eaa0e8c08d012e 0x3c0d541d38482 0x28ec0ab86b0801f 0x9320ebc7810442) (w 0x75c3e789910422 0x6ac1d283a3035e 0x93408e824683af 0x6bc0eb800f1322)))))) (q (q (q (q (q (w 0x3e0d583a50746 0xec05f8e6b1225 0x8840d783a31322 0x74c4c640bf8356) (w 0x14da08ec3a3118e 0x90446a81fd0ad6 0x7660d7815a83af 0x17220edc58913a1)) (q (w 0x1e340ed865d0d0a 0x75c371822103b2 0xe9405f81c9023a 0x6bc0d583b10746) (w 0x85c0bd411d801e 0x2eac58b853b0466 0x3c0d781d78746 0x47608e80bf0356))) (q (q (w 0x5600a81790151 0x2a641589670cc5 0x2a42b7858b13a1 0x1b8c28e8003002a) (w 0x14ec29e82790392 0x74c0eb8bab162e 0x6ac1d181af0442 0x20bc05f877d001e)) (q (w 0x55404f400f823a 0x1c545e689e90176 0x1a9c0cf878d0036 0x41a00ac6b10076) (w 0x66433c88130176 0x28ec1ad82a7037e 0x9043c081571112 0x67c1108e03103e)))) (q (q (q (w 0x1ad400a81ab0d4e 0x27404b8003001e 0xa054c1ab0ec6 0xffc110857709fa) (w 0x18c371800f0d6a 0x1d2007c0150356 0x6ac00787810152 0x35c60e8013001f)) (q (w 0x134432e83f2802b 0x1d6531875a80c7 0x22f465d805d0035 0x205c12a89890246) (w 0x1d7462a838f05a6 0x1cd426c838d06da 0x1272054c3850eca 0x139425b83e70046))) (q (q (w 0x444077806702c6 0x7243b1802d0062 0x2aa011c3050562 0xa32018cb1509ce) (w 0x1d8c18280310046 0x8e054838f070a 0x141c3218181192d 0x1d9412a832d05a6)) (q (w 0x3440958abc8063 0x8ac0188773005a 0xb4c0a2402d8eca 0x205c18288d10ede) (w 0x25641c787110ee6 0x2f94016875b00ea 0xae2011c7650046 0x22dc182849f0a7a))))) (q (q (q (q (w 0xc61c78b090b82 0x19e06c859302c1 0x30d43b782d30061 0x4d2011c7650046) (w 0x1cd2018c76f05a6 0x13e426c80d107b6 0x1c4203ac76509ee 0x1bac1ca81950196)) (q (w 0x1d6c3b280750886 0x30d412a8817006a 0x8c3af803100eb 0x12f439d40238eca) (w 0x34401d8c6300b2 0x64c0c883050f5e 0x1cd432e83950722 0x2c2427b84d109b2))) (q (q (w 0x1d6c03a876f05a6 0x1d94001875f006a 0x38429085d88063 0x16614f830705da) (w 0xd5a002c005185d 0x1d741b482a100fa 0xb2402c875b000a 0x2340d6868b14b6)) (q (w 0x16242f985bb07c2 0x134c26a80630cb6 0x315427b873509a2 0x1d543b387651612) (w 0x2d4145803b052a 0x1d94001876f05a6 0x160118031070a 0x1a6c31984a10335)))) (q (q (q (w 0x138433f829905b2 0x1d9c72d82590d02 0x18e1c288bd0eaa 0x9742c485d30ae1) (w 0x18c404d869f0eda 0x18c107820700b6 0x9542db87650ec6 0xe1445e875b0006)) (q (w 0x18e61a88170062 0x9f4031808b1985 0x274400d822104ce 0x1db412e85890e22) (w 0x1d6c02d809b0196 0x30d440b87650ec6 0x13f446c876a80b7 0x18e4e885710442))) (q (q (w 0x16242ce876d04ba 0x1c4203ac7630136 0xec00d82830012 0xb45f282c900ea) (w 0xc43aa87670eca 0x1402d8003186a 0xb6c00a40058046 0x7dc65882430047)) (q (w 0x308c3ae402d91b2 0x1bac2c48d71023e 0x3ac51484430ac2 0x1d9433a8003005a) (w 0xd43af80050eea 0x31f46eb805e805b 0x32c45d780228063 0xc43b588d903ee)))))))) (q (q (q (q (q (q (q (w 0xb43b68bf70a7a 0x19d43aa87670006 0x18ca016c765000a 0xc143b9894301a2) (w 0xc20c832d0456 0x16e3b280050ec6 0x97451480db00c5 0x2f9202fc7c10eda)) (q (w 0xc02d805f005a 0xb600287750eca 0x2202dc32d0d49 0x1d543b38be50592) (w 0x127202fc0350ebe 0x1bc0ba8a09022a 0xde400440638006 0x12c403183050716))) (q (q (w 0x17c64e83b9077a 0x1bac501877300b6 0x6c14482830e22 0x1d9c3b1802d0076) (w 0x1dd43b286750eaa 0x34a401a875f000a 0x2600287650cea 0x2ecc3b68c250eb9)) (q (w 0xc1410380310812 0x19fc3b580eb09d2 0x17f412c89cb0c82 0x193432987730be6) (w 0x172c2c4853d14de 0x110c1698561093e 0x28a427a843b0882 0xec3ad87550ece)))) (q (q (q (w 0x1dd43b286750006 0x318a016c009000a 0x17cc3b6864112a6 0x1dac326875f0096) (w 0x272c2c480450a7a 0x158424f84a30b96 0x10ec21f843d05a6 0x28a427a871112f6)) (q (w 0x1d6c01682670036 0x1d543b380030012 0x143ba87650cea 0x294092875c8013) (w 0x1bac63a826112a6 0x158401a8c630666 0x28a43af843b0886 0x19d40018305071e))) (q (q (w 0x2400287750eca 0xb60718a6e8013 0xb43b980091a51 0x1d9400286750eea) (w 0x283c32040098006 0x13d42b0849f0b12 0xb43b980091452 0x1dd43b286750006)) (q (w 0x14b447c4005800a 0x5740154009845e 0x8ba015c8c700da 0x2e92016c07b01d6) (w 0x5a400a40198032 0x23640fb8233047e 0x28a43138a6e802b 0x3ac4cc80648063))))) (q (q (q (q (w 0x1f04120895b0b3a 0x12e0b18130808b 0x1f4c02dc1990175 0x3a7c07e80fb0ef6) (w 0x66202fc093179a 0x62c0c3809d02a2 0x1dec3e980bb013e 0x1bb402d40638126)) (q (w 0x2c40a883990dfe 0x23141868187013a 0x24c03180ff1cf6 0x16a032c3050232) (w 0x2743a4873702a2 0x3fc4628a9d030e 0x16e032809300c6 0x3fc4628c9105e1))) (q (q (w 0x16c02f80630076 0x35a424985c480b7 0x10d420884f680bf 0x5440dc4063887a) (w 0x27c0c58187013a 0x254c00640658126 0x2b6421d832313ee 0x135c51489ab0c82)) (q (w 0x2642ec86070be6 0x6cc0d881b50f4a 0x1b7403281a5034e 0x1a0405d819d0346) (w 0x12a425184ab093e 0x222404e8000801b 0xa62036c0930316 0x1a5c0ab8db513be)))) (q (q (q (w 0x46c0dc8001071e 0x175c22e806d01fa 0x6f43c789ed0bb2 0x143428881bb036e) (w 0xb9c00685130a1e 0x10c429140018126 0x272c26188410312 0xebc42485d710a2)) (q (w 0x10ec289850f0a1a 0x1ea4580879c801b 0x2ec0d180650132 0x1344269843f001a) (w 0x26c427a8b0909f2 0xd434080b10002 0x464002800300b6 0x12c06c8ae28003))) (q (q (w 0x19a006c0031602 0x16e0018b031cf2 0x2a44032c09d06a5 0x1940c440678296) (w 0x254244834080cb 0x3a4451082d101e6 0xbe40b78c650962 0xc4e588c70a9e)) (q (w 0xc54166838a80db 0x13c02f406f8552 0x13e00181f7174a 0x8202fc01b065e) (w 0x438987250516 0x1cb203ac0050142 0x13c01d80750056 0xae000805f008e)))))) (q (q (q (q (q (w 0x272c2d5843b1c49 0xac19683231a2e 0x16a027c05f0002 0xc8c68b87210f0e) (w 0x13c396802b065a 0x1c3a015c05f0002 0x13c396802b1ace 0x1cb2015c05f0002)) (q (w 0x1ccc26b8a4315de 0xae000805f0056 0x1c6c64e8b251a2d 0x1940348469028e) (w 0x73c373872d1bb2 0x2b6421d843f093e 0x135c51489b11af6 0x1c9401a871d0c4a))) (q (q (w 0x13e34087210e26 0x6e404e83c90871 0x13f40cb80370da2 0x1cb4039872b07fe) (w 0x16e39980930e26 0x345a02fc183192d 0x17c1ea814f1cf2 0x127c38781cf0d32)) (q (w 0x2c2409d8c5509a6 0x16c2db844115b2 0x1ca4340804f0e66 0x3ac31287250e42) (w 0x127450d8126809f 0x229c46884b91c7e 0x13c00d8111065e 0x400280030056)))) (q (q (q (w 0xe421680708057 0x63c05c827d1ae2 0x4fc0a08051016e 0x39450683b908fa) (w 0xe9c22c8a1b0bba 0x5b4069404f914e 0x37448d82dd141a 0xe8c1e983b907ce)) (q (w 0x229c14d804f093a 0x44400d800319a2 0x35cc6dc404f8456 0x6a411a85cb0086) (w 0xe8c1e280f502f6 0x17e477816a80a3 0x1461d1832100a2 0xf142e580431b71))) (q (q (w 0x3046f3812c80d3 0x172c6dc808b0122 0x94034825f1192 0x1440058011080e) (w 0xee41f283eb01aa 0x6c71f83d3076e 0x1461e2832101d6 0x6c02881f5011d)) (q (w 0x2145f5800680a3 0xc11581110036 0x175c2fb80b2800f 0x1fbc03887f10fee) (w 0x1a604981570fd6 0x62c0318189019a 0x5dc71b84ca80c7 0x37c340814d00d2))))) (q (q (q (q (w 0x196408680c901d2 0x1b3c12f823501ee 0x99c03180910086 0x5ec1278459074e) (w 0x18e00d80030242 0x9411b8d7316f9 0x17c090817b00c6 0x14424e83a7000e)) (q (w 0xc075804f0642 0x44400d802b000a 0x39c0bb40078456 0x3d4053803f01da) (w 0x3dc32c825f0112 0x236400a827f175e 0x11c01a80030716 0x35745d2830503ee))) (q (q (w 0x6411588df02ca 0xac003801b0222 0x31643e080d8800f 0x64485899102ca) (w 0x22bc362401591be 0x25342e580a30272 0x1fc06180c70092 0x196c4968e37031e)) (q (w 0x3d200cc4d10036 0x6402e801102f6 0x7ba008c01b01e2 0x37444968e37031e) (w 0x42456782af05ba 0x10ec22184d10022 0x15a427c8b0909ea 0x127c24884b7002a)))) (q (q (q (w 0x6c088822b000e 0x16a003c02b0006 0x1ca40758b091362 0x16c26b80308023) (w 0x3ac39886810e5a 0xc5c67340158e52 0x110445a8a5b0bf2 0x4425081ad002a)) (q (w 0x1a0438987250e52 0x9a00ac73109c2 0x2afc07c80870982 0x23435580bd1962) (w 0x13842db844115b2 0x365a00cc1f70a3a 0x3468b8419022e 0x1344399870f19ae))) (q (q (w 0x1cb427b8a2918aa 0x1c8439880150032 0xac01a871d0e4a 0x1c0008003000a) (w 0x2ebc0118348801b 0x10ec6588a3711b2 0x7dc00c872d001a 0x1c740028003002a)) (q (w 0x1c3988725006a 0x20a006c0010056 0x17246e78d17042e 0x2c945fe843b0b96) (w 0x3e40a3871b0e5a 0x2f344f48db50516 0x3401d80a10042 0x1c38e87250e26))))))) (q (q (q (q (q (q (w 0x1e0008005006a 0x14f417682070051 0x25641b085cb0536 0x17ea006c43b061e) (w 0x162402d81cf09e2 0x172407587290022 0x10ec34087251396 0x1cc4220872d087e)) (q (w 0x1c3c63a871d001a 0x51c0ab814b0e36 0x1c6434087130e4a 0x110c37384410e5a) (w 0x560b980648023 0x10fc0088019830e 0x4638c87130e4a 0x2c5468b81130285))) (q (q (w 0x138439587311606 0xec04581a302fe 0x61c4f481890396 0x24c34087130e4a) (w 0x8e24f847109a2 0x7c1ec81b90119 0x5442628433086a 0x13e43998023003f)) (q (w 0x24c0088a2909ee 0x4638c87250e26 0x1400fc093003d 0x149a011c4f909ee) (w 0x130416784ff191e 0x13841ec83e10866 0x1b7c514808d02fe 0x25c0cc81b90d92)))) (q (q (q (w 0x62408181010116 0x4400d8023030e 0xc0028001000e 0x8e27c84f708e2) (w 0x176a012c1bf0d25 0x94067845d12c2 0x1f840c38189013a 0x8c5148093003e)) (q (w 0xc0028001000e 0x7e27b84d109f2 0x18ac2f988e10f49 0x1dec17685d9060a) (w 0xc0d281a1034e 0x1fac02288448047 0xa944fb88550ae2 0x17644f68a290982))) (q (q (w 0x6f41d587d30bae 0x14441d681bb036e 0x7c289850f0a1a 0x13dc27c84710046) (w 0x400380110036 0x27ba00fc003000a 0x37fc47087e10be6 0xc01e8dd3066a)) (q (w 0x1f6c2e485890b96 0x1b5c0258b2e8047 0x88439e84e9171a 0x367c3ec81370796) (w 0x8c3ef82eb0fc2 0x17242c485cb0f9e 0x1400080110036 0x10ec22186f30006))))) (q (q (q (q (w 0x1c00f84410fb6 0x49402180ac8047 0x172401181cd04c2 0xc00280070fb6) (w 0x8e00f84410876 0x32bc17587c11409 0x1fdc3f987e7031a 0x22c40c489710efe)) (q (w 0x49403c80430a3a 0x6c0e681c704c2 0x28dc0b340258b12 0x96412081c2804f) (w 0x39044ac80bd00a6 0x2e340f688090442 0x11dc3788205020a 0x10ec00d802710da))) (q (q (w 0x1a5c3458058804f 0x19fc14c802902a6 0xb2c720895904b2 0x1bc410281051012) (w 0x21b423b88490f3a 0x1d02014c01b04ce 0x1d4439b8749001a 0x30b40078da70e7e)) (q (w 0x172c10e821b020a 0xb437a400d8876 0x6240a3800d00aa 0x3e41108a911162) (w 0x134274808b00d6 0x10f421d85cb0226 0x9c01481670886 0x110c21e843f0036)))) (q (q (q (w 0x110401285890126 0x3a4155812e801b 0xcc24e818f01ca 0x24841178d4d0b66) (w 0x724243800301d6 0x6c49583b90762 0x53402b8140804f 0x116407280df0556)) (q (w 0xc019849d031e 0x29d46a640298772 0xfdc0138029021e 0x15a41d8892b07d2) (w 0x9e00d81c9090e 0x22c3f3818f00ed 0x42c0c588890a02 0x1c008801b01f2))) (q (q (w 0x7c21d80050002 0x28c03b40298006 0x1fda015c18f038a 0xb6458891105d6) (w 0x12640ac84630939 0x30c1258c7f0102 0xb4045804304fe 0x63c025802b0016)) (q (w 0x9c5ba86d70b12 0x94006843b0b96 0x6c011801f0882 0x1400080070022) (w 0x304a005c0290006 0x10c26682211476 0xae01c8971085e 0x1f9c41581d50265)))))) (q (q (q (q (q (w 0xf6c00589130ffa 0x10ec2e580270056 0x7c2208025001a 0xc00080110046) (w 0x612005c005000e 0x3c1ff8043006e 0x2640498013103e 0x4e0a382b4801f)) (q (w 0x128427a402d8312 0x21140e881a30063 0x6e411089d110ce 0x324016809d0086) (w 0x248404c800f038a 0x14745ba800b0012 0x10ec00d85cb004e 0x1624049843d087e))) (q (q (w 0x8c0068441004a 0x1c0008011003e 0x1c0a004c003000a 0x1ba427e804b15c6) (w 0x3641ff83cb0ae2 0xbac386859d1c2e 0x110400486fb0e16 0x8c00685890886)) (q (w 0x1c0008011003e 0x4fa004c003000a 0x63c077849b0922 0x10943a6815b00ae) (w 0x218c2d883cb076e 0x8c006802501b2 0x1400380010022 0x21b4175886f08ee)))) (q (q (q (w 0x7c22080030b12 0x540af400b8012 0x35fc01782cb144e 0x8c006843f0036) (w 0x1400380010022 0x1e7442484770006 0x2c00f84410012 0x1d3445680668017)) (q (w 0x68a007c79d1092 0x560e5817d0942 0x256412c867f0622 0x2c404885b1c82) (w 0x21243ce800f1afe 0x34164800910da 0x1c008801b04ce 0x10f421f84410002))) (q (q (w 0x14049801f0886 0x52004c0030046 0xc40d6400b8126 0x2740a8819903a2) (w 0x1e74005818b030e 0x10fc220886d1092 0x242e48093087a 0x8c00f843b000a)) (q (w 0x1542cf814e8013 0xaa005c5890df6 0x2c17280291b7a 0x1b3c19a88e10c32) (w 0x13a411084b90cfa 0x1c008801b1396 0x172c2ad80050002 0x8c21d85c90012))))) (q (q (q (q (w 0x2e00f84430006 0x1932006c0c51c01 0x2c117886915ee 0xcd46ff88e10be6) (w 0x13a411086cf13a2 0x172c4e5858901d6 0x10ec00d867d0b92 0x4400484b9003e)) (q (w 0xc0028001000e 0x381473886f08017 0x1b1408580ed056a 0x208c25c8921001a) (w 0x3600d818f129a 0x289a00ac43f0031 0x1e740078015001a 0x2400584771092))) (q (q (w 0x1400080070022 0x7c21f84410876 0x10a000c0030046 0x55c0c48a3b0442) (w 0xe3c14a8838800f 0x6e418280730cd6 0x4a415382ff106e 0x7dc1ad80eb0536)) (q (w 0xdbc13f8221107e 0x10c07c836b06d2 0x4f40458097013a 0x20c43c588b11112) (w 0x1f4401a87ff02ae 0x40018005000e 0xea003c0010fd2 0x1fa40ab800713d2)))) (q (q (q (w 0x12003c001000a 0x1cc48c40098312 0xde416c883f0bb2 0x2dc403783150716) (w 0x62c07e81c10d46 0x1bf4391806d01d6 0xa2c144801b1072 0x20c43c5800304ce)) (q (w 0x1ffc17380070696 0x54448e8147006a 0x34ba005c001000a 0x2c01d890517d6) (w 0x51c0008b251026 0x34ba005c0070012 0x380c41a400d9816 0x36441b822104de))) (q (q (w 0x7a468181711872 0x2c94409800d038e 0x9dc29081e6801f 0x17e411086310bb2) (w 0x1a8c5b8836300de 0xc7407e81c10d1a 0xec00d82850e46 0x20f40c580f9001e)) (q (w 0x240a381510016 0x20c43c580050006 0x1ffc17380070696 0x82004c001006a) (w 0xd43ff88310f16 0x20f2005c001000a 0x8ac4828723015e 0x2c94005803b001a))))))))) (q (q (q (w 0x1ffc0038813028e 0x6240048001006a 0x24642bb4009800a 0x9fc41b81f707fe) (w 0x10c01d82210482 0xc004808b0142 0x260038001000a 0x1974472801d0081)) (q (w 0x3a0c09484d105da 0x88441b89d10b12 0x1e3469780130fa2 0x15dc48c8b7503da) (w 0x75400b883707fe 0x1bf41108233047e 0x244021827f12be 0x7e40a4400b8116))) (q (q (w 0xffc60d400d83da 0x23e406c88370a76 0x182006c813001a 0x3ac11788371232) (w 0x40c0808147001a 0xec005818b0312 0x2e3e880930696 0x2c1338e9f1b6d)) (w 0x1400180090fa2 0x70002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h31 h39 h45 h55 h59 h61 h64 h88 h94 h95 h107 h111 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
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
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s1966182 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4071,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u45 (R u39 Z1867 39) 45),Z2978⟩,⟨Z288,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3489⟩,⟨Z524,(R (R Z1392 u95 95) u123 123),Z2512,Z3911⟩,⟨(R Z723 u94 94),Z1520,(R (R Z2747 u119 119) u125 125),Z3986⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R u98 Z1943 98),Z3016⟩,⟨(R u39 Z320 39),Z1242,Z2235,Z3559⟩,⟨(R (R Z590 u16 16) u140 140),Z1423,Z2598,Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2783,Z4011⟩⟩,⟨⟨⟨Z174,Z4141,Z174,Z174⟩,Z1064,(R u39 Z2019 39),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z402 u88 88),Z1280,(R u45 Z2281 45),Z3726⟩,⟨Z615,Z1442,Z2653,Z3946⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4030⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4157,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),(R u107 Z2093 107),Z3317⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),Z2343,Z3854⟩,⟨Z652,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2693,(R Z3967 u79 79)⟩,⟨Z936,(R u34 Z1813 34),Z2947,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4075,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z972 18),(R Z1903 u109 109),Z2992⟩,⟨(R Z298 u66 66),Z1190,(R u98 Z2163 98),Z3496⟩,⟨Z541,Z1398,Z2538,Z3915⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2753,Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1950 98),Z3086⟩,⟨(R (R Z350 u79 79) u103 103),Z1256,Z2241,Z3632⟩,⟨Z597,Z1427,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1695 65) 98),Z2793,Z4015⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,Z1072,Z2028,Z3195⟩,⟨Z406,Z1288,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3774⟩,⟨Z621,Z1446,Z2665,Z3953⟩,⟨(R u82 Z907 82),(R u39 Z1765 39),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4034⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,Z2117,Z3321⟩,⟨(R u65 Z450 65),Z1349,(R (R Z2376 u109 109) u112 112),Z3896⟩,⟨(R (R Z670 u79 79) u109 109),Z1501,Z2697,(R Z3974 u79 79)⟩,⟨Z948,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),(R Z4056 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4085 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z985 18),(R u34 Z1910 34),Z2998⟩,⟨(R u39 Z309 39),Z1197,(R u111 (R u107 Z2201 107) 111),Z3521⟩,⟨(R u107 Z548 107),Z1403,(R u34 (R u18 Z2560 18) 34),(R Z3919 u79 79)⟩,⟨Z815,(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z2762,Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4133 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R u39 Z1965 39),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R (R Z378 u16 16) u136 136),Z1264,(R u107 Z2252 107),Z3639⟩,⟨Z606,Z1432,Z2636,Z3938⟩,⟨(R u18 Z885 18),(R u98 Z1730 98),Z2802,Z4019⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4149,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),(R (R Z2058 u103 103) u112 112),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2329,Z3810⟩,⟨(R u45 Z631 45),Z1455,Z2679,Z3959⟩,⟨(R u82 Z914 82),(R u107 Z1792 107),Z2920,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3327⟩,⟨Z498,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2446,Z3900⟩,⟨Z698,Z1507,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3978 u79 79)⟩,⟨Z952,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4091,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z3007⟩,⟨(R u39 Z316 39),Z1205,(R u107 Z2211 107),Z3546⟩,⟨Z565,Z1411,(R u98 (R u82 Z2586 82) 98),Z3923⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R Z1658 u88 88) u94 94) u128 128),Z2778,Z4007⟩⟩,⟨⟨⟨Z139,(R Z4137 u112 112),Z139,Z139⟩,Z1057,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3112⟩,⟨Z388,Z1271,(R u107 Z2259 107),Z3651⟩,⟨Z611,Z1438,(R (R Z2645 u119 119) u123 123),Z3942⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2872,Z4026⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4153,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),Z2064,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),(R u45 Z2333 45),Z3823⟩,⟨(R u45 Z637 45),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2683,(R Z3963 u79 79)⟩,⟨Z924,(R u34 Z1801 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4045⟩⟩,⟨⟨Z276,Z1167,(R u98 Z2148 98),Z3424⟩,⟨Z512,Z1375,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3904⟩,⟨Z719,Z1513,Z2732,Z3982⟩,⟨Z962,Z1850,Z2969,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4072,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u45 Z1872 45),Z2989⟩,⟨Z289,Z1184,(R u98 Z2158 98),Z3491⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),Z2513,Z3912⟩,⟨Z735,Z1525,(R (R Z2748 u119 119) u125 125),Z3987⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R u98 Z1944 98),Z3017⟩,⟨Z329,Z1247,Z2236,Z3560⟩,⟨Z593,Z1424,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),Z2787,Z4012⟩⟩,⟨⟨⟨Z175,Z4142,Z175,Z175⟩,Z1065,(R u39 Z2020 39),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z403 u88 88),Z1282,(R u45 Z2283 45),Z3756⟩,⟨Z616,Z1443,Z2655,Z3947⟩,⟨(R u82 Z902 82),(R u98 (R Z1745 u66 66) 98),Z2897,Z4031⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4158,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1121 82),(R u107 Z2094 107),Z3318⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2345,Z3866⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2694,(R Z3968 u79 79)⟩,⟨Z937,(R u34 Z1814 34),Z2948,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4076,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R (R Z1904 u103 103) u109 109),Z2994⟩,⟨Z300,Z1191,Z2166,Z3498⟩,⟨(R u107 Z542 107),Z1399,Z2539,Z3916⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2755,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1955,Z3087⟩,⟨(R (R Z351 u79 79) u103 103),Z1259,Z2242,Z3633⟩,⟨Z600,Z1428,Z2623,Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1721 34),Z2794,Z4016⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,Z1074,Z2031,Z3196⟩,⟨(R u1 Z411 1),(R u18 Z1290 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3793⟩,⟨(R u45 Z622 45),Z1447,Z2670,Z3956⟩,⟨(R u82 Z909 82),(R Z1770 u43 43),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4035⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,(R u34 Z2119 34),Z3323⟩,⟨(R u65 Z452 65),Z1355,(R (R Z2377 u109 109) u112 112),(R Z3897 u79 79)⟩,⟨Z671,Z1502,Z2699,(R Z3975 u79 79)⟩,⟨Z949,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4086 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),(R u34 Z1917 34),Z3001⟩,⟨(R u39 Z310 39),Z1199,(R u111 (R u107 Z2203 107) 111),Z3524⟩,⟨(R u107 Z554 107),Z1404,(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨Z817,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2767,Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4134 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z380,Z1265,(R u107 Z2253 107),Z3641⟩,⟨Z607,Z1433,(R (R Z2641 u119 119) u123 123),Z3939⟩,⟨(R u18 Z886 18),(R u98 Z1731 98),Z2804,Z4020⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4150,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),(R (R Z2059 u103 103) u112 112),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z423 1),(R u18 Z1302 18),(R u45 Z2330 45),Z3813⟩,⟨Z632,Z1464,Z2680,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1795 u103 103),Z2921,Z4042⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3328⟩,⟨(R Z506 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3901⟩,⟨Z701,Z1509,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3979 u79 79)⟩,⟨Z953,(R u98 Z1839 98),Z2965,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z3010⟩,⟨Z317,Z1235,(R u111 (R u107 Z2214 107) 111),Z3547⟩,⟨Z575,Z1412,(R u98 (R u82 Z2587 82) 98),Z3924⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),Z2779,Z4008⟩⟩,⟨⟨⟨Z141,(R Z4138 u112 112),Z141,Z141⟩,Z1058,Z2011,Z3113⟩,⟨Z397,Z1273,Z2265,Z3697⟩,⟨Z612,Z1439,(R (R Z2646 u119 119) u123 123),Z3943⟩,⟨(R u18 Z896 18),(R u98 Z1737 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4027⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4154,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R u45 Z2070 45),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),(R u45 Z2337 45),Z3847⟩,⟨(R u45 Z638 45),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2690,(R Z3964 u79 79)⟩,⟨Z926,(R u34 Z1802 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4046⟩⟩,⟨⟨Z281,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2151 98),Z3427⟩,⟨Z513,Z1381,Z2488,Z3905⟩,⟨(R Z720 u94 94),Z1514,Z2733,Z3983⟩,⟨Z963,Z1852,Z2971,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1888,Z2990⟩,⟨Z293,Z1187,(R u98 Z2160 98),Z3493⟩,⟨(R Z534 u43 43),Z1394,Z2525,Z3913⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z1606,(R (R Z2750 u119 119) u125 125),Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4097,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u98 Z1948 98),Z3071⟩,⟨Z332,Z1248,Z2239,Z3602⟩,⟨Z594,Z1425,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3932⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1692 65) 98),Z2788,Z4013⟩⟩,⟨⟨⟨Z176,Z4143,Z176,Z176⟩,Z1069,(R u39 Z2021 39),Z3177⟩,⟨(R Z404 u88 88),Z1285,(R u45 Z2285 45),Z3765⟩,⟨Z617,Z1444,Z2656,Z3948⟩,⟨(R u82 Z903 82),Z1746,(R (R Z2906 u119 119) u128 128),Z4032⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4159,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1126 u88 88) u94 94),(R u107 Z2106 107),Z3319⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),Z2374,Z3868⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1498 u94 94) u125 125),Z2695,(R (R Z3972 u79 79) u112 112)⟩,⟨Z940,(R u98 Z1826 98),Z2958,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4077,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),Z1905,Z2995⟩,⟨Z305,Z1192,(R u111 (R u107 Z2197 107) 111),Z3505⟩,⟨Z546,Z1400,(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2756,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,(R u39 Z1959 39),Z3091⟩,⟨(R (R Z352 u79 79) u103 103),Z1260,Z2243,Z3635⟩,⟨Z603,Z1429,Z2624,Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1724 34),Z2795,Z4017⟩⟩,⟨⟨⟨Z186,Z4147,Z186,Z186⟩,Z1075,Z2053,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3794⟩,⟨(R u45 Z628 45),Z1452,Z2671,Z3957⟩,⟨(R u82 Z910 82),(R u107 Z1780 107),(R (R Z2911 u88 88) u128 128),Z4036⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,(R u34 Z2122 34),Z3324⟩,⟨Z486,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2378 u109 109) u112 112),Z3898⟩,⟨Z681,Z1503,Z2700,(R Z3976 u79 79)⟩,⟨Z950,(R u98 Z1836 98),(R Z2962 u123 123),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4089,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z999 82),(R u34 Z1922 34),Z3003⟩,⟨Z314,Z1200,(R u111 (R u107 Z2207 107) 111),Z3525⟩,⟨(R u107 Z558 107),Z1406,(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨Z820,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),Z2768,Z4005⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4135 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z381,Z1267,(R u107 Z2257 107),Z3642⟩,⟨Z608,Z1436,(R (R Z2642 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨(R u18 Z887 18),(R u98 Z1732 98),Z2805,Z4021⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4151,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1082 18),(R (R Z2061 u103 103) u112 112),Z3220⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R u45 Z2331 45),Z3816⟩,⟨(R u45 Z633 45),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2681,(R Z3961 u79 79)⟩,⟨Z917,Z1799,Z2932,Z4043⟩⟩,⟨⟨⟨Z244,Z4167,Z244,Z244⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2134 34),Z3357⟩,⟨(R Z509 u66 66),Z1369,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3902⟩,⟨Z702,Z1510,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z3980 u79 79)⟩,⟨Z960,(R u98 Z1840 98),Z2966,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4093,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z3013⟩,⟨(R u39 Z318 39),Z1236,(R (R u107 Z2220 107) u123 123),Z3550⟩,⟨Z585,Z1413,Z2594,Z3925⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),Z2781,Z4009⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4139 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1059,(R u39 Z2013 39),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z400 u88 88),Z1274,Z2269,Z3703⟩,⟨Z613,Z1440,Z2647,Z3944⟩,⟨(R u18 Z898 18),(R u98 Z1739 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4028⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),(R u45 Z2083 45),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),(R u45 Z2339 45),Z3848⟩,⟨Z639,Z1490,Z2691,(R Z3965 u79 79)⟩,⟨Z934,(R u34 Z1810 34),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4047⟩⟩,⟨⟨Z283,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2152 98),Z3445⟩,⟨Z517,(R (R Z1389 u95 95) u123 123),Z2499,(R Z3909 u112 112)⟩,⟨(R Z721 u94 94),Z1515,Z2736,Z3984⟩,⟨Z964,(R u45 (R u39 Z1854 39) 45),Z2972,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),(R (R Z1900 u103 103) u109 109),Z2991⟩,⟨(R Z296 u66 66),Z1189,(R u98 Z2161 98),Z3495⟩,⟨(R Z536 u43 43),Z1395,Z2537,Z3914⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z1617,(R (R Z2752 u119 119) u125 125),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R u98 Z1949 98),Z3085⟩,⟨(R (R Z348 u79 79) u103 103),Z1254,Z2240,Z3613⟩,⟨Z596,Z1426,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1694 65) 98),Z2789,Z4014⟩⟩,⟨⟨⟨Z177,Z4144,Z177,Z177⟩,Z1070,Z2025,Z3194⟩,⟨(R Z405 u88 88),Z1286,(R u45 Z2294 45),Z3773⟩,⟨Z618,Z1445,Z2664,(R Z3952 u112 112)⟩,⟨(R u82 Z906 82),(R u39 Z1752 39),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1129,(R Z2115 u109 109),Z3320⟩,⟨(R u65 Z449 65),Z1341,Z2375,Z3895⟩,⟨(R (R Z668 u79 79) u109 109),(R (R Z1499 u95 95) u125 125),Z2696,(R Z3973 u79 79)⟩,⟨Z941,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z983 18),(R u34 Z1906 34),Z2997⟩,⟨Z308,Z1196,(R u107 Z2200 107),Z3517⟩,⟨(R u107 Z547 107),Z1401,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z814,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2761,Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,(R u39 Z1962 39),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R (R Z377 u16 16) u136 136),Z1262,(R Z2247 u43 43),Z3637⟩,⟨Z604,Z1430,Z2630,Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2799,Z4018⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4148,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1076,Z2056,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3799⟩,⟨Z630,Z1453,Z2678,Z3958⟩,⟨(R u82 Z912 82),(R u107 Z1781 107),Z2912,Z4037⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1150 u31 31) u151 151),(R u34 Z2125 34),Z3325⟩,⟨Z497,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2379 u109 109) u112 112),Z3899⟩,⟨(R (R Z694 u16 16) u142 142),Z1504,Z2707,(R Z3977 u79 79)⟩,⟨Z951,(R u98 Z1837 98),(R Z2963 u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨Z88,Z4090,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1932 98),Z3004⟩,⟨(R u39 Z315 39),Z1202,(R u111 (R u107 Z2209 107) 111),Z3545⟩,⟨(R Z559 u79 79),Z1407,(R u98 (R u82 Z2583 82) 98),Z3922⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2776,Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4136 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3111⟩,⟨Z384,Z1268,(R u107 Z2258 107),Z3644⟩,⟨Z610,Z1437,(R Z2643 u119 119),Z3941⟩,⟨(R u18 Z893 18),(R u98 Z1735 98),Z2859,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z194,Z4152,Z194,Z194⟩,(R u18 Z1083 18),(R (R Z2062 u103 103) u112 112),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R u45 Z2332 45),Z3817⟩,⟨(R u45 Z634 45),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2682,(R Z3962 u79 79)⟩,⟨Z922,(R u34 Z1800 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4044⟩⟩,⟨⟨Z275,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3422⟩,⟨(R Z510 u66 66),Z1370,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3903⟩,⟨(R Z718 u94 94),Z1512,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3981⟩,⟨Z961,(R u98 Z1841 98),Z2968,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4094,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1021 u88 88),(R u98 Z1942 98),Z3015⟩,⟨(R u39 Z319 39),Z1239,Z2223,Z3553⟩,⟨(R (R Z588 u16 16) u140 140),Z1421,Z2597,Z3926⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),Z2782,Z4010⟩⟩,⟨⟨⟨Z172,(R Z4140 u112 112),Z172,Z172⟩,Z1063,(R u39 Z2016 39),(R (R Z3119 u123 123) u128 128)⟩,⟨Z401,Z1277,(R Z2275 u112 112),Z3706⟩,⟨Z614,Z1441,Z2652,Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4029⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4156,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),(R Z2088 u43 43),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z441 65),(R u82 Z1323 82),Z2341,Z3849⟩,⟨Z650,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2692,(R Z3966 u79 79)⟩,⟨Z935,(R u34 Z1811 34),Z2946,Z4048⟩⟩,⟨⟨Z287,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2154 98),Z3488⟩,⟨Z518,(R (R Z1390 u95 95) u123 123),Z2511,Z3910⟩,⟨(R Z722 u94 94),Z1516,Z2745,Z3985⟩,⟨Z965,(R u45 (R u39 Z1866 39) 45),Z2977,(R Z4070 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
