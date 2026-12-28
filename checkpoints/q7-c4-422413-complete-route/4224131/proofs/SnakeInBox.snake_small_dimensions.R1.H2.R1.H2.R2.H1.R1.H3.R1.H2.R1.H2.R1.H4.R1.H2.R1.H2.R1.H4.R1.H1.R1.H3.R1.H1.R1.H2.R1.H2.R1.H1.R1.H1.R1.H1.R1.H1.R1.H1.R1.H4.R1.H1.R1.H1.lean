import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828646) (lf 1908841) (lf 3359091)) (node (lf 5838675991) (lf 35738222026805) (lf 132506990739632) (lf 15369207836)) (node (lf 352291) (lf 50033081294923) (lf 8658067569) (lf 138550679928886)) (node (lf 11879686315) (lf 14430027926) (lf 3408193) (lf 136353804124246))) (node (node (lf 11208351879) (lf 66524279136309) (lf 1925227) (lf 3219847)) (node (lf 48932092846103) (lf 95507501207548606221221916) (lf 68727597867123) (lf 13825761358)) (node (lf 1368103) (lf 1941709) (lf 3547567) (lf 13087801408)) (node (lf 106114751783085) (lf 1794261) (lf 3342667) (lf 16242221170))) (node (node (lf 10403045515) (lf 136901614297269) (lf 62129722712109) (lf 85772107743256)) (node (lf 50031738707979) (lf 1663171) (lf 9298262528114529304756) (lf 16912449571)) (node (lf 8486285992611741450374) (lf 63227757748243) (lf 3227941) (lf 14631329882)) (node (lf 63225610002451) (lf 778319) (lf 3440987) (lf 138554572243056))) (node (node (lf 12013723795) (lf 9150449853405299277976) (lf 1974479) (lf 131951596797976)) (node (lf 156134677913620) (lf 56630151012359) (lf 16712007864) (lf 136351119769646)) (node (lf 58827026554891) (lf 7852433491) (lf 3309875) (lf 119860592590926)) (node (lf 8929061900174174208146) (lf 1908965) (lf 3228009) (lf 8929061900174174208146)))) (node (node (node (lf 1597575) (lf 101717107957927) (lf 13282196222757368004648) (lf 3506547)) (node (lf 5838921751) (lf 33539064504349) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 8657969217) (lf 113262180548666)) (node (lf 1433647) (lf 66526426882073) (lf 3522881) (lf 126458467762266))) (node (node (lf 13356032135) (lf 31339772715033) (lf 1630362445917470794) (lf 3441021)) (node (lf 1269787) (lf 175926223011896) (lf 68727329415221) (lf 14631067738)) (node (lf 30239724199943) (lf 113813011087502) (lf 3424537) (lf 15369502784)) (node (lf 132504104607917) (lf 16980336797) (lf 3178833) (lf 16913309820))) (node (node (lf 13624500363) (lf 101717107875993) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 120407060603019) (lf 1646787) (lf 70926621024345) (lf 105564793733166)) (node (lf 11879653543) (lf 102158438020455122562727954) (lf 3211559) (lf 15436636262)) (node (lf 102816619602099) (lf 106994141352965631956762658) (lf 3318163) (lf 102816619602099))) (node (node (lf 14161436819) (lf 33539064422427) (lf 1925295) (lf 10469269532)) (node (lf 19193348118) (lf 113812943986823) (lf 70926889558077) (lf 12214362166)) (node (lf 102816082665643) (lf 14295916693) (lf 3473719) (lf 128656685744206)) (node (lf 4094107701) (lf 56631493189671) (lf 3391851) (lf 4094107701)))) (node (node (node (lf 1335443) (lf 828762948696850582) (lf 136904835915977) (lf 3252619)) (node (lf 118209782161559) (lf 68723570860061) (lf 134706483585203) (lf 12214255651)) (node (lf 1417379) (lf 129207314768011) (lf 3227907) (lf 15369453626)) (node (lf 20267261990) (lf 1558297154224275482) (lf 3227973) (lf 136354072559706))) (node (node (lf 1138699) (lf 66524816023605) (lf 15906726115) (lf 3383707)) (node (lf 6107144219) (lf 175930450911288) (lf 112434676557187076642734132) (lf 15704342563)) (node (lf 88858040197222780681601030) (lf 925773) (lf 3359007) (lf 133053792796736)) (node (lf 1080969475564880044) (lf 1679517) (lf 3293523) (lf 136354877866086))) (node (node (lf 113259295359110) (lf 136902151184565) (lf 139104396091597) (lf 13087473688)) (node (lf 837755303000948874) (lf 1876169) (lf 13872528070710125199416) (lf 117659421818926)) (node (lf 15637815465) (lf 120410953375891) (lf 3326251) (lf 16107724912)) (node (lf 133603213615283) (lf 8929260084949279064226) (lf 3342691) (lf 133603213615283))) (node (node (lf 46731190542357) (lf 1414162721943142426) (lf 1080992568866095278) (lf 102265050841116)) (node (lf 19193905174) (lf 118211393151111) (lf 1711438235534524476) (lf 119858981978166)) (node (lf 129205167055019) (lf 12617996333166656897094) (lf 3359035) (lf 138552290541646)) (node (lf 16443154611) (lf 1612345298024710182) (lf 3244397) (lf 16443154611)))) (node (node (node (lf 319495) (lf 100617260679318) (lf 136904835670185) (lf 3449251)) (node (lf 963853893275631750) (lf 68723839311917) (lf 134156727763122) (lf 12885426211)) (node (lf 1482925) (lf 1679437) (lf 3416479) (lf 133053390143546)) (node (lf 11879702695) (lf 14698569883) (lf 3211591) (lf 15705350250))) (node (node (lf 1197998185629564939) (lf 66524279021593) (lf 1062978719843958954) (lf 3506559)) (node (lf 3959644171) (lf 614467) (lf 139104664576181) (lf 16241279011)) (node (lf 100617059360903) (lf 63227757764691) (lf 3490079) (lf 13826023502)) (node (lf 63225610018867) (lf 6376087631) (lf 3490135) (lf 136355146301546))) (node (node (lf 82814444134824463330082835) (lf 136902151184537) (lf 8855504637150434525356) (lf 10201374744)) (node (lf 1279055281468424212) (lf 1026937276964864194) (lf 16712106216) (lf 126455514972206)) (node (lf 58827026571307) (lf 8043744303020015894674) (lf 3457327) (lf 16644595832)) (node (lf 133603213598867) (lf 860261) (lf 3457383) (lf 133603213598867))) (node (node (lf 1237015) (lf 12550815898) (lf 1657395039200706664) (lf 113260167282716)) (node (lf 1581213) (lf 8486466157489704943750) (lf 16980541676) (lf 128655075131446)) (node (lf 1417261) (lf 118211661586583) (lf 3277117) (lf 126458199326806)) (node (lf 31339772796967) (lf 15638257831) (lf 3408241) (lf 31339772796967))))) (node (node (node (node (lf 1138823) (lf 1396146674501828630) (lf 66528037642343) (lf 3391859)) (node (lf 47832447000599) (lf 35738222026797) (lf 1990771) (lf 126454307012636)) (node (lf 417827) (lf 58829979639883) (lf 8658067521) (lf 105565599039546)) (node (lf 15906218155) (lf 118211594469526) (lf 3440961) (lf 138552827412566))) (node (node (lf 13355835527) (lf 35737953558569) (lf 59930565173291) (lf 3375485)) (node (lf 10330573028832560988180) (lf 95509714830349899919687724) (lf 66528306159701) (lf 14362001443)) (node (lf 30239724216359) (lf 1695823) (lf 3383707) (lf 113262583201856)) (node (lf 132503030849709) (lf 1794253) (lf 3457359) (lf 16643981413))) (node (node (lf 11476787339) (lf 106115288719529) (lf 68726792478797) (lf 10200834072)) (node (lf 85232590957988797898440714) (lf 1728707) (lf 9298276040562678857908) (lf 16912769148)) (node (lf 3825541159) (lf 63228026183699) (lf 3260709) (lf 1876035)) (node (lf 63225878437907) (lf 1859683) (lf 3473755) (lf 136355683172466))) (node (node (lf 14161207443) (lf 1531963) (lf 1974447) (lf 133051108442136)) (node (lf 1286299) (lf 12027664488512300269574) (lf 136905574121656) (lf 138550143057966)) (node (lf 58827831861259) (lf 7852466261) (lf 3359031) (lf 13825253454)) (node (lf 1482805) (lf 1941733) (lf 3309929) (lf 1482805)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 13282196226605860028456) (lf 3539315)) (node (lf 118207768879251) (lf 68723570860085) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 14167680481138641338432) (lf 117660227125306)) (node (lf 166029410254886) (lf 66526426865689) (lf 3547567) (lf 128657491050586))) (node (node (lf 891803995751956615) (lf 66524279136297) (lf 1630362445917470762) (lf 3473789)) (node (lf 1946378259) (lf 1441222253865304120) (lf 68727597867093) (lf 1876131)) (node (lf 56628540203047) (lf 7583948877) (lf 3244315) (lf 126456722931776)) (node (lf 132504104607913) (lf 2072789) (lf 3211601) (lf 128658296356966))) (node (node (lf 112160656171146) (lf 136901614297257) (lf 110016824881924623227781164) (lf 102264782405656)) (node (lf 120409073885339) (lf 1745091) (lf 70926621024313) (lf 11677491246)) (node (lf 12416524455) (lf 120410953392339) (lf 3162411) (lf 15704342595)) (node (lf 100617462112403) (lf 106994141370980030466244642) (lf 3514795) (lf 100617462112403))) (node (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 1892559) (lf 10940022812)) (node (lf 157236471218198) (lf 127008023060679) (lf 68727329366077) (lf 13087719478)) (node (lf 102815948431499) (lf 2007253) (lf 3506487) (lf 131955220676686)) (node (lf 7852236853) (lf 1612345848116297798) (lf 3457387) (lf 7852236853)))) (node (node (node (lf 1597587) (lf 101167352135846) (lf 136905372803273) (lf 3375481)) (node (lf 118209782145171) (lf 35738221977629) (lf 133605898215603) (lf 12215148598)) (node (lf 1417385) (lf 8043708269824413548682) (lf 3293443) (lf 126456320278586)) (node (lf 166029410254886) (lf 1558297154224209946) (lf 3260741) (lf 138553095848026))) (node (node (lf 2885902347) (lf 35737953443865) (lf 15906726059) (lf 3408255)) (node (lf 50031738724379) (lf 12953526449) (lf 139104933028083) (lf 15704809578)) (node (lf 100617059377319) (lf 184725470298188) (lf 3408159) (lf 136352327729216)) (node (lf 1080969475564880040) (lf 2072733) (lf 3359063) (lf 138553901154406))) (node (node (lf 1204243) (lf 136901614280857) (lf 139104396091565) (lf 113259898847256)) (node (lf 981870491076804746) (lf 1745101) (lf 13872528070710125068344) (lf 119858445107246)) (node (lf 15637881001) (lf 133605092909203) (lf 3359023) (lf 16241279043)) (node (lf 102816619585683) (lf 8929278099347788546210) (lf 3359079) (lf 102816619585683))) (node (node (lf 86321931657363) (lf 102816351084699) (lf 1974385) (lf 105563585773596)) (node (lf 157236471218198) (lf 127008023044231) (lf 1711438235534458940) (lf 12214640694)) (node (lf 129205167022219) (lf 12617996333166656897046) (lf 3391803) (lf 119861129461846)) (node (lf 16443187381) (lf 15638257891) (lf 3342701) (lf 16443187381)))) (node (node (node (lf 2617434119) (lf 1515577) (lf 9150666052579048063144) (lf 3473785)) (node (lf 963870386017198226) (lf 68723839311901) (lf 1099011914909499570) (lf 12886237248)) (node (lf 1876141) (lf 630859) (lf 3449251) (lf 136351925076026)) (node (lf 11745452199) (lf 14698504347) (lf 3162443) (lf 16107044965))) (node (node (lf 9597722763) (lf 94300641436780481642561560) (lf 1941613) (lf 3539327)) (node (lf 6107127819) (lf 680003) (lf 139104933028053) (lf 16241680498)) (node (lf 127005875364007) (lf 63228026200147) (lf 3522847) (lf 14362001475)) (node (lf 63225878454323) (lf 778331) (lf 3539287) (lf 138554169589866))) (node (node (lf 10403094675) (lf 136901614182553) (lf 9298226494919463764140) (lf 15369175064)) (node (lf 156132597514260) (lf 1630279) (lf 136905574121656) (lf 128654538260526)) (node (lf 58827831877675) (lf 8929188018558074372242) (lf 3506479) (lf 16912449603)) (node (lf 6863008549520194945170) (lf 893029) (lf 3506535) (lf 6863008549520194945170))) (node (node (lf 1677910035) (lf 12550750362) (lf 16175177961) (lf 117658213859356)) (node (lf 1581209) (lf 15638012103) (lf 1056863) (lf 131953610063926)) (node (lf 4094009387) (lf 14430126278) (lf 3326269) (lf 128657222615126)) (node (lf 31339772796951) (lf 15504007367) (lf 3441009) (lf 31339772796951))))) (node (node (node (node (lf 1204359) (lf 1396146674501730326) (lf 66527500754985) (lf 3424627)) (node (lf 3691175943) (lf 35738222026781) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 811043) (lf 50033081278475) (lf 8658034801) (lf 12482797626)) (node (lf 15906250925) (lf 66526426882133) (lf 3473729) (lf 14630559834))) (node (node (lf 11208417415) (lf 35737953558553) (lf 59930564976683) (lf 3391869)) (node (lf 12416393367) (lf 1581121) (lf 66528306159669) (lf 14362632278)) (node (lf 56628003282983) (lf 5302214727) (lf 3391755) (lf 117660629778496)) (node (lf 106114751783081) (lf 2072795) (lf 3490127) (lf 16644874360))) (node (node (lf 11476885643) (lf 106115288719513) (lf 68727060930637) (lf 10939990040)) (node (lf 102814874558611) (lf 1859779) (lf 2039929) (lf 100067235512366)) (node (lf 7046766631) (lf 102157552558725185994768402) (lf 3309861) (lf 1876163)) (node (lf 92484965266054652776169490) (lf 63229100089443) (lf 3490139) (lf 138554706460786))) (node (node (lf 12013756563) (lf 33539064487979) (lf 1925351) (lf 136349643374616)) (node (lf 1286293) (lf 118211393167559) (lf 2072701) (lf 102266795671606)) (node (lf 90067113590792198824411146) (lf 1745107) (lf 3408183) (lf 15369617486)) (node (lf 4094074931) (lf 2007269) (lf 3342697) (lf 4094074931)))) (node (node (node (lf 1335435) (lf 101717107859607) (lf 136905372803303) (lf 3309941)) (node (lf 100615582834823) (lf 33539064438813) (lf 134706483716307) (lf 138548935098396)) (node (lf 1859747) (lf 129207314800843) (lf 3162371) (lf 119859250413626)) (node (lf 166029410254886) (lf 1794139) (lf 3178821) (lf 131956025983066))) (node (node (lf 204807) (lf 66524279136281) (lf 1630362445917274154) (lf 3539325)) (node (lf 1946378251) (lf 1441222253865304120) (lf 68727597867061) (lf 15435874339)) (node (lf 56628003266567) (lf 647245) (lf 3391773) (lf 128655746220096)) (node (lf 864788446912544936) (lf 1745053) (lf 3162451) (lf 131956831289446))) (node (node (lf 113811198697611) (lf 136901614297241) (lf 139104396091627) (lf 105563317338136)) (node (lf 120409073868947) (lf 1679561) (lf 66527500640313) (lf 13087653934)) (node (lf 15637749927) (lf 118211795902611) (lf 3244331) (lf 15705071722)) (node (lf 133602945179827) (lf 133606435250403) (lf 3162467) (lf 133602945179827))) (node (node (lf 15944596496403) (lf 1414163272303001626) (lf 1892527) (lf 95667980976156)) (node (lf 157236471218198) (lf 118210990497927) (lf 1711438235534524524) (lf 113261912113206)) (node (lf 129205167038635) (lf 1745045) (lf 3522871) (lf 133054732320846)) (node (lf 12416622771) (lf 1612345848116297766) (lf 3506539) (lf 12416622771)))) (node (node (node (lf 873787397950750854) (lf 101167352135830) (lf 136905372803241) (lf 3408249)) (node (lf 118209782145159) (lf 68723839311925) (lf 134156727894226) (lf 12482723875)) (node (lf 1482921) (lf 8634004080183119200394) (lf 3326211) (lf 128655343566906)) (node (lf 97318524510375) (lf 12765570287405265141786) (lf 3293509) (lf 15436914790))) (node (node (lf 5033385995) (lf 66524816023593) (lf 130307900334251) (lf 3441023)) (node (lf 3959644179) (lf 12953518256) (lf 136905641320629) (lf 16107044899)) (node (lf 100616656707719) (lf 1728595) (lf 3440927) (lf 138551351017536)) (node (lf 1466419) (lf 1135026967093543068) (lf 3408215) (lf 131957099724906))) (node (node (lf 1812127763) (lf 106115288604825) (lf 132507057627309) (lf 117657945423896)) (node (lf 981886983751221386) (lf 1876173) (lf 13872528070709319761976) (lf 11677769774)) (node (lf 1400875) (lf 133605361344659) (lf 3408175) (lf 16241942642)) (node (lf 133603213631667) (lf 1876069) (lf 3408231) (lf 133603213631667))) (node (node (lf 954848893111279762) (lf 102816283967642) (lf 7584194665) (lf 10469531676)) (node (lf 12953297049) (lf 8486430125394151096454) (lf 1711436585663037500) (lf 15369420854)) (node (lf 8633859947400709554314) (lf 12617996333166656798742) (lf 3506491) (lf 14362124374)) (node (lf 1098979476296319124) (lf 128108608643271) (lf 3285391) (lf 1098979476296319124)))) (node (node (node (lf 4765048839) (lf 35737953558581) (lf 8855486620552901755048) (lf 3539321)) (node (lf 963870386017198214) (lf 68723570810909) (lf 133605831098546) (lf 1597603)) (node (lf 1876149) (lf 893005) (lf 3482023) (lf 138550948364346)) (node (lf 11745452175) (lf 120410684874907) (lf 3195211) (lf 16108003440))) (node (node (lf 10403029131) (lf 106115288719541) (lf 68727060930667) (lf 3277185)) (node (lf 6107389979) (lf 811075) (lf 139104933028021) (lf 16643981347)) (node (lf 127005875298439) (lf 63228026216531) (lf 3178789) (lf 14362894422)) (node (lf 32439284424723) (lf 6376054863) (lf 3359067) (lf 133057014022256))) (node (node (lf 12013707411) (lf 7084382990303170461848) (lf 1974507) (lf 126454038577176)) (node (lf 1279055281468424212) (lf 56630687948871) (lf 16712106168) (lf 131953073193006)) (node (lf 32438747488267) (lf 8929206032956583854226) (lf 3522863) (lf 16913031292)) (node (lf 8929061901273753084066) (lf 958565) (lf 3539303) (lf 8929061901273753084066))) (node (node (lf 1677910023) (lf 102816283967642) (lf 16175177905) (lf 119857237147676)) (node (lf 12886179992) (lf 15570903238) (lf 25636634718) (lf 133053121708086)) (node (lf 7315234859) (lf 118211594469526) (lf 3350935) (lf 131955757547606)) (node (lf 31339772698647) (lf 15504007335) (lf 3457393) (lf 31339772698647))))) (node (node (node (node (lf 1335431) (lf 1396146124410372118) (lf 66528037642281) (lf 3473779)) (node (lf 5838659591) (lf 68723839311931) (lf 1666395641519816754) (lf 131951865233436)) (node (lf 1368227) (lf 58829174300683) (lf 8658034753) (lf 13087752250)) (node (lf 1062946280693907596) (lf 48934106603545) (lf 3506497) (lf 15369715802))) (node (node (lf 13355901063) (lf 66524816023607) (lf 58830516477995) (lf 3416479)) (node (lf 101165338640532) (lf 70922862567481) (lf 68727329415253) (lf 14630469667)) (node (lf 56628540153895) (lf 1504253957890457670) (lf 3424531) (lf 119859653066816)) (node (lf 132504104607919) (lf 1794205) (lf 3539279) (lf 16912449637))) (node (node (lf 13624369291) (lf 136902151184567) (lf 68727060930605) (lf 95667712540696)) (node (lf 102814874558603) (lf 1459221260487196738) (lf 66528305946681) (lf 102266258800686)) (node (lf 7046897705) (lf 102158438002440724053245970) (lf 3326245) (lf 15435874371)) (node (lf 92487031319405306755432466) (lf 106993846205060452603936802) (lf 3539291) (lf 138555109113976))) (node (node (lf 14161240211) (lf 33539064487963) (lf 1925327) (lf 138548666662936)) (node (lf 6375563287) (lf 127007486189767) (lf 70926889558125) (lf 105565330604086)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 3424567) (lf 126457662455886)) (node (lf 7852171315) (lf 1892455) (lf 3359083) (lf 7852171315)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 132506789404873) (lf 3342709)) (node (lf 118207768879239) (lf 68723570860077) (lf 134706483716275) (lf 11678277678)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 3187075) (lf 12483076154)) (node (lf 20267261994) (lf 1558297154224275530) (lf 3195205) (lf 133055537627226))) (node (node (lf 335897) (lf 35737953542169) (lf 1630361895557480490) (lf 3359103)) (node (lf 3959660571) (lf 175930450911292) (lf 112434528969722038816768052) (lf 15436374118)) (node (lf 56628540137479) (lf 925775) (lf 3522845) (lf 131954281152576)) (node (lf 1080961229026328744) (lf 2072781) (lf 3277139) (lf 133056342933606))) (node (node (lf 95667109314694) (lf 106115288703129) (lf 139104127639725) (lf 10201096216)) (node (lf 120409073868939) (lf 1745097) (lf 13872528070710125199448) (lf 113261375242286)) (node (lf 12416589993) (lf 133605361377491) (lf 3309867) (lf 16107044931)) (node (lf 102816485367955) (lf 8634112179769926238370) (lf 3309923) (lf 102816485367955))) (node (node (lf 29139004497941) (lf 1414163272302936090) (lf 1695919) (lf 100066027552796)) (node (lf 19193905178) (lf 127008023109831) (lf 14020102025498824900668) (lf 117659958689846)) (node (lf 102816082649227) (lf 1761367) (lf 3211577) (lf 136353267253326)) (node (lf 12148170901) (lf 1612345848116068390) (lf 3539307) (lf 12148170901)))) (node (node (node (lf 1105927) (lf 101167352037526) (lf 132506789159081) (lf 3424633)) (node (lf 819738705199775878) (lf 35738221912093) (lf 134156727894194) (lf 12483584058)) (node (lf 1876137) (lf 8634058123378647646346) (lf 3350935) (lf 131953878499386)) (node (lf 11879702699) (lf 14698569931) (lf 3342661) (lf 15704342629))) (node (node (lf 5033517067) (lf 66524816023577) (lf 15772442795) (lf 3473791)) (node (lf 6107127827) (lf 581699) (lf 139104664576213) (lf 16107462768)) (node (lf 127005875314855) (lf 50033618231379) (lf 3473695) (lf 13825065027)) (node (lf 32439284441139) (lf 6376087639) (lf 3424599) (lf 133056611369066))) (node (node (lf 3422740499) (lf 136902151184553) (lf 9298240007368016167116) (lf 119856968712216)) (node (lf 1286173) (lf 1876181) (lf 136905641238713) (lf 15369355310)) (node (lf 32438747504683) (lf 8929206034056162730178) (lf 3440943) (lf 16643981379)) (node (lf 133602945163411) (lf 827491) (lf 3424615) (lf 133602945163411))) (node (node (lf 954862087519248530) (lf 12550815914) (lf 8657969257) (lf 13087506460)) (node (lf 1286297) (lf 8486466154191170060422) (lf 16980549869) (lf 126456051843126)) (node (lf 8633913991695749628042) (lf 12617996332616565440534) (lf 3522875) (lf 15369683030)) (node (lf 1499191) (lf 15638257863) (lf 3375473) (lf 1499191)))) (node (node (node (lf 10134610055) (lf 31339772813337) (lf 9150634525732254580904) (lf 3187075)) (node (lf 48929945346069) (lf 68723570745373) (lf 2007157) (lf 13825064995)) (node (lf 1026919682631073954) (lf 1679563) (lf 3514795) (lf 12885450816)) (node (lf 792729753094504590) (lf 120410617757850) (lf 3244363) (lf 16241279077))) (node (node (lf 13624254603) (lf 101717107974297) (lf 62129722712141) (lf 3342721)) (node (lf 50031738707987) (lf 1630403) (lf 9150688575524852891828) (lf 16644333688)) (node (lf 6715398561535624495238) (lf 50033618214931) (lf 3195173) (lf 14630469699)) (node (lf 63225878470707) (lf 778327) (lf 3391835) (lf 136355548954736))) (node (node (lf 10403111059) (lf 9150418326558640242840) (lf 1974503) (lf 128653061865496)) (node (lf 156134677913626) (lf 47834057990151) (lf 136905574121656) (lf 133052584837166)) (node (lf 58827831894059) (lf 1744981) (lf 3162419) (lf 117661569302606)) (node (lf 8929043885775664726162) (lf 1876195) (lf 3211625) (lf 8929043885775664726162))) (node (node (lf 3691192343) (lf 102816283967642) (lf 16175145137) (lf 10469810204)) (node (lf 319523) (lf 1663051) (lf 8658067577) (lf 136351656640566)) (node (lf 7315365933) (lf 14430126230) (lf 3375425) (lf 133055269191766)) (node (lf 30239992635415) (lf 1044962122311188646) (lf 3482023) (lf 30239992635415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfaa3e4c34f06f5 0xfb23e5c2b7057a 0x174a3e6c0ff020a 0x18c429845d38c62) (w 0x155a3e8c57f0f9f 0x18c42bf47d38c32 0x1f5e05e80ec8fab 0x16223ecc043009d)) (q (w 0x186429a45898a42 0x147c2c347db8bae 0x9e22c3c5390562 0x186430b47dd8152) (w 0x185c30c85fa8fbf 0x1f8631885528bf7 0x13f23f1c403099d 0x18ba3f2c5230c5e))) (q (q (w 0x18c42b847e78c62 0x1fa628e85d88ae3 0x52c10a47eb87e2 0x1f9e3f386128fdb) (w 0x1fc63f187ef89fa 0x17da3f9c7d50aa5 0x148429d47f58c62 0x150430885f08fef)) (q (w 0x4ac0c644498892 0x1fe60aa827a8a83 0x3bc0c787fb8152 0x1ffe3f085f68ffb) (w 0x63a400c1d504ed 0x13f2401c5230aa6 0x148431d48058c72 0x14da29dc53b09fa)))) (q (q (q (w 0x1a1a403c5590bfe 0x4ac0c84809850a 0x203603c82149017 0x3ba047c08f0701) (w 0x6cc0c3480f817a 0x47c021804d0076 0x57c0c74811801a 0x42c0ec80149027)) (q (w 0x157e30f855e902b 0xaaa40bc2270401 0x7cc2614819850e 0x12b414584ee9037) (w 0x101c23c428b89fe 0x13542fd8478903b 0x20860f681da903f 0x15fa411c18309f1))) (q (q (w 0xab413588258ae2 0x20a62ab8190904f 0x20ae39383a50e69 0x3c2416c4b30931) (w 0x93c08f482f8fa2 0xb6420984d89063 0x1cf435280149067 0x20de2918622906b)) (q (w 0x169241cc5ff0b45 0x146c2b345a58b96 0x14c641b85309077 0x20f631286270b01) (w 0x18c42de483f855e 0x210e28f85749083 0x14cc422c6270ae5 0x210e42185c4908f))))) (q (q (q (q (w 0x1aa63a086a90029 0x52424c8410c45 0x52425c6c30eba 0x5234dc7210d36) (w 0x165a34bc7070d2e 0x21362a382c70a2e 0xb6231ac63509f9 0x20c2427c3af0756)) (q (w 0x14742ac483184aa 0x214e2c2819110a3 0x21561f183e509f1 0x154e29185530321) (w 0x215e391846f0d91 0x1d7a42cc3bf0f05 0x4c068485b877e 0xefc392485d801e))) (q (q (w 0x216e1e0885a90bf 0x158a355c6ab0029 0x218e2bf88618c62 0x8142b5c51f0ad5) (w 0x18642db48658a72 0xdd4433c5350b6f 0x16ce31885b290d3 0x81a435c83b0a69)) (q (w 0x15ae0df85390ad6 0x1a4e37586930029 0x13f42ac85ff0c6d 0x1572437c19110db) (w 0x21c60c8855d8a42 0x1c9437782270f01 0x21d6313862490e7 0x14fa43bc51f0a71)))) (q (q (q (w 0x15be087856f0c42 0x1b0c37181a1023d 0x21a407548798f52 0x64428f855a90f7) (w 0x694371451f8a72 0x1a9408f487990f2 0x42c13b46a58eee 0x2154418487d8212)) (q (w 0x1b0c08f483190fa 0x95441886c38f52 0x145c2a3424f849e 0x12cc26e4255821e) (w 0xad40c082768a2f 0x20c602282768a8f 0xe0a43ec35106fd 0xad243fc2bf0586))) (q (q (w 0x11240874881834e 0x220e42285648893 0xaba442c4b3092d 0x189c2df488790a6) (w 0x3a22dac5b51113 0x13fc399488b90d6 0x104c427488d8a06 0x1362448c4e1111f)) (q (w 0x142439948938966 0x20e429b48958a0a 0x1df42068778912f 0x1f4e3e985669133) (w 0x226e33385010cc1 0xbda44ec3bf0da1 0xefc3bb42f7857e 0x147429b80f0913f)))))) (q (q (q (q (q (w 0x21a407845598ab2 0x22861e086ce90d3 0x228e1df83bb0ee5 0x1e22452c3bf0e79) (w 0x1a32453c7af067a 0x18ba454c287050a 0x18be27e82af0faa 0xa1434147d58536)) (q (w 0xa1438c48ab8e26 0xa6c37148ad8d12 0xeec3c848af8cda 0x22ce20183ee9163) (w 0x1e0245ac3c10edd 0x161c07848b7877e 0x1a3c36680149173 0x1ce435080148d1f))) (q (q (w 0x1de0f780768d43 0x7be1ef83e50929 0x5022acc5590321 0x2bc3414141820e) (w 0x172c31c48bb8e26 0x3c229cc5390c73 0x72413b48bd8a76 0xf841f284da917f)) (q (w 0x230e28e85fc9183 0x9ba462c6310bcd 0x97a463c29102be 0x11e2464c1130232) (w 0x186430247ff8ffe 0x179e3fa85e68c0b 0x10aa318c6310c01 0x148430545e78bce)))) (q (q (q (w 0x6b60a781ac8feb 0x20f6278883d0559 0x232e378812b0f11 0x159630186270ac9) (w 0x1802466c1b504ed 0x20de2788601906e 0x116a467c61309a9 0x7b413c48d187c6)) (q (w 0x13b443a861491a7 0x15fc156461589a2 0x235e412826c91ab 0x23660c987d30401) (w 0x23623e9c7d30325 0x143246cc1bf02be 0x429e88db8c3e 0x5640b088dd821e))) (q (q (w 0x2386313860291bf 0x1752471c5650405 0x3a2472c6030c4e 0x89c39648e790ee) (w 0x1fcc15748e98f72 0x23ae27d8287031e 0x1436287850d0001 0x1222287c8750bf1)) (q (w 0x209415745f98942 0x15cc313855491db 0x23c614382ae91df 0x23ce11282270cc9) (w 0xad2412c82504dd 0x57c37048f58356 0x89c36448f78e36 0x6fc13848f98d8a))))) (q (q (q (q (w 0x1486290857691f7 0x19f22bbc4a109e1 0xf7c1e848fd8522 0x15c431143d1821a) (w 0x240628e856891ff 0xac22b2c5650911 0x100c4674903844e 0x17f428e8584919f)) (q (w 0x218c10145fd8562 0x222c1014863855a 0x17aa482c22d00fe 0x24042ec49078bfe) (w 0x24260df826c9203 0x17a2485c15f0859 0x127c27c45e98c4e 0xad2487c43b121b))) (q (q (w 0xf1421749118486 0x2456290826a9227 0x245e16082c3073d 0x16b62c6861f0b59) (w 0x146628c8555031d 0x187c2cd46038c06 0x166e16383090b1a 0x1cca48cc43d09e5)) (q (w 0xf04391491b845a 0x247e1728380923b 0xe02490c3bb0e4d 0xcbc39749238052) (w 0x249e1a7839e924b 0x6422ebc6190bad 0x1fb40a047ff8ffe 0x24a61d182d88fdb)))) (q (q (q (w 0x19ca495c09306fd 0xa4194492d8522 0x1fd4245492f8042 0x247c39147f58ada) (w 0x24ce02f837e9263 0x6341f6842308f1 0x1f4e3e982048847 0x98228cc5190ae5)) (q (w 0xd9416c42618226 0x13840f984c08ae7 0xf04498493589b2 0xe841d182d910be) (w 0x24c639387290e42 0x24c249bc3a11251 0xe2426949318776 0x6cc08981b09273))) (q (q (w 0x6ce2eb88288363 0x1b9c200812b07da 0xf1407e809105fa 0x215c233872b0e5a) (w 0xdec1a7846b0e62 0xe9c498832305ca 0x1ca41d183a105b2 0xf1439648298e42)) (q (w 0x20dc24448578e56 0x20de27d81bf0522 0x972414c8291239 0x127c26c491d829e) (w 0x11e427689318802 0x24ee27d85f70c46 0x17dc2ab85d90845 0x15a4291851b0a3a))))))) (q (q (q (q (q (q (w 0x100c10285630ace 0x108e09584fb045a 0x248228dc1ed04b9 0x54c20e451d9052) (w 0x10b22b1c4d909ba 0x147442f4567920e 0x1766428818e8a3b 0x52414c7ed0431)) (q (w 0x13ca322c6510c8a 0x1632291c5230c46 0x1636163800111b6 0x28c038806d005a) (w 0x11b423483ce8147 0x6dc0de88dc90bf 0x13641f28934836f 0x24861e1849691b7))) (q (q (w 0x86249ec32f0f19 0x23bc47d493f83aa 0x25060ea827e91f7 0x9ba426c84d021d) (w 0x25160af89438a32 0x19ea4a3c151035d 0x1b4a4a4c7730166 0x191a4a5c6d1076e)) (q (w 0x13624a6c6c5044a 0xf7c1e7494f8832 0x25461a7837e879f 0x1b3c4a9c32f0db9) (w 0x255e233845d12ab 0xaba4acc36b0929 0x54c26e48d791ae 0xc7c1cf495b89b2)))) (q (q (q (w 0xefc04080ec92bb 0x25860ea849c92bf 0x3ba4b1c6270a65 0x259e1368965908e) (w 0x1f9e27e87e709a5 0x222431949698942 0x25b627e838f12d7 0x25be18083050b19)) (q (w 0x9ba4b8c3cd0929 0x21ac0784973908e 0xa6c15649758406 0x124425f49778a06) (w 0xc8422d497983e2 0xe3c29185bc88b7 0x16f621e84288a47 0x1f5c4b1c9630b7d))) (q (q (w 0x16324bdc0bd0726 0xac219fc33f066e 0x2c41c9497d846e 0xacc48e497f8606) (w 0x11fc26c84e1096a 0x17ac2ff85c2923b 0xc0c217838f0bd7 0x260e0f882769303)) (q (w 0x3ba4c2c0af01d9 0x182229cc4fd0a72 0x18262e284850b96 0x12624c3c1d5092d) (w 0x80a4c4c49f036a 0x262e076886b90d6 0x3c24c6c21b0405 0x3b24c7c37310ce))))) (q (q (q (q (w 0x5cc4a049918a76 0x165e2cb82c69327 0x13f24cac1490281 0x189431389978c66) (w 0x16e24cdc4ef1333 0x1f5a31cc4fd0c72 0x189c319453b8a76 0x266427646258c4a)) (q (w 0x267e0488646933b 0x13ca2dcc5cb0b71 0x18ea312c4fd0c4a 0x13f413889a18a42) (w 0x17fc2d183269347 0x25da2ffc6370b47 0x162c2b649a58b12 0x13f4101863b0adb))) (q (q (w 0x26a6148866c934f 0x26ae1bd802706fd 0x17024d6c29104d9 0x1b1a30bc6170c32) (w 0x13f24d7c29104ee 0xbd41bd45ff8bfe 0x119c4aa49b19356 0x26d601281409367)) (q (w 0x1b3a4dbc213042a 0x18dc27e49b9865e 0x85408a89b48c6f 0x22407649b58426) (w 0x26f620183ea9377 0xb1a4dfc2430425 0x22410145918b22 0x270e28784ec9383)))) (q (q (q (w 0x85a4e2c40d09b1 0x2f413849c7848e 0x272e0a6841c9393 0xb1a4e6c0bd0725) (w 0xf0c24a45958b2a 0x12740f884c2939f 0x51420549d1892a 0xb1a0a2c3eb07e2)) (q (w 0x17121a4c3490b5a 0x33c1cf45ad8b96 0x9b44d084fc8b8b 0x1b644de86dc8b97) (w 0x23e411b899e9343 0x25ac1c848f98d92 0x54c15a496b89fa 0x267e177837a82a7))) (q (q (w 0x16fc4e9c0b10721 0x18ce27e86330c4e 0x3ba4eac3b10cda 0x16fc31389d78a66) (w 0x276612384dc8b7f 0x1da1e8c2c507a1 0x4341e7405d80ba 0x78608581e080ef)) (q (w 0xd6209fc107027d 0xf9425f43598586 0x12fe1f284c0879f 0xbe21e9c10d07a5) (w 0x42c0ef42f9857e 0xd76161835c83bf 0xc4a0bac10902e9 0xb0c1ab43138582)))))) (q (q (q (q (q (w 0xd6e161835a86af 0x77217ac2bf05e9 0x42c0ed41dd8216 0x13061f2881a83b7) (w 0x5da261c3e50985 0xb0418b41778212 0x11661f18458862f 0x106a18ac2c10629)) (q (w 0xf8420e441b87c2 0x115e1f18456883b 0x208220fc3e1083d 0x43442f481b8216) (w 0x217e1f289789043 0xc2a3f1c5050fc5 0xae4184430b8572 0x59e08081668613))) (q (q (w 0x102a204c3d90811 0xf74258440b87b2 0x12be1ee84ae8963 0x7120e3c103038d) (w 0x3fc09841c58206 0x112e1ed844a8263 0xd1a1a2c2bb0689 0x4040b243478576)) (q (w 0xb8e15b82e282cb 0xf1a1e4c1050791 0x4141e543c7820a 0x1f5e1dd87d68797) (w 0x237a4bcc5051039 0xae44b748df8202 0xcfe15d833e92df 0x1f52448c8c11121)))) (q (q (q (w 0x144c00049db8a06 0x145628a80008a27 0xe2000c5110001 0x149c02c40398a4a) (w 0x144629e810e80b3 0x43a292c53f021d 0x151408745278a86 0x14f62c782c6821f)) (q (w 0x13f2163c593058d 0x18f428544fd8c76 0x142e31f850a8a7f 0xe2296c6270a59) (w 0x186429440398c4e 0x16630c80588a53 0x1732297c58b0a5d 0x187c2a545438c3e))) (q (q (w 0x152e310859c8a8b 0x14f2292c6210a49 0x18442f0453d8c42 0x630880008b17) (w 0x149a2c7c6110b21 0x17d416345278bea 0x16462e485b0858f 0x1652289c5c90a25)) (q (w 0x15f42a845938b92 0x15ee2be857a8aa3 0x5228ac57d0a29 0x43400a4107820e) (w 0x4260848014821b 0x52085c10b0029 0x1abc00a41118222 0x165635d80148afb))))) (q (q (q (q (w 0x522cec6b70029 0x1afc00a45b18cd6 0x5635980148b93 0x47a003c007023d) (w 0x4408f400d801a 0x47e34e811e8023 0xf1a1e4c2bd0791 0xaf41e543c7857a)) (q (w 0xf261eb83c88797 0xf2a1e3c3d7078d 0x1d1435543cb87ae 0x178616280768b9b) (w 0x20821e9c3df07a5 0xd9c42f45f587be 0x436162810c8c23 0x15f208fc745023d))) (q (q (w 0x1d542ca457d8e92 0x16763a8859c8b2b 0x17222d8c6770b61 0x1d3400a45c98eb2) (w 0x18662818818802b 0x25ea30fc3bf1375 0x2cc4d646218776 0x18ee105881a8c4f)) (q (w 0x255c36680770929 0x1b5c16c836b0c7b 0x230c23c463f8d9a 0xb641b2863e8cd7) (w 0x125a31fc6cd0dae 0x1c085469d80d2 0x1a741ac46ab801a 0xeec45e469d892a)))) (q (q (q (w 0x269a357c37f00f2 0xeec36946b380fe 0xcd41dd89d48d6f 0x1afe14282ac8d77) (w 0x18f436986bb0c7d 0xe44059866c8c7b 0x22244cb46bb8762 0x2066181896c8e8b)) (q (w 0x1b3427f884f0dc5 0x1fc4ba48218dae 0x91c32386c510bf 0x1b8c28186c901f6) (w 0x1b5c36681b5109e 0x1b8426e821b09f6 0x1b3403b84971042 0x274231ec63d12ae))) (q (q (w 0x208616986d7075e 0x13c4316852f01bd 0xec433682910166 0x1dc410496d8dc6) (w 0x20864ab863f0d9a 0x252a4bdc4051099 0x1b4c31187e50d5e 0x26b626b82b48d5f)) (q (w 0x3ec0ea891d0902 0xa4436e86c90d8e 0x13b4278843d0536 0xc841d8866d0d5e) (w 0x12cc371849f0db6 0x1dc24e863d1042 0x1abe31f89570d9a 0x20861d889a909e1)))))))) (q (q (q (q (q (q (q (w 0x46448ec04502e9 0x213c261827904ee 0x1403188289353 0x275606982789377) (w 0x15fa4eec06704f1 0x1b5c4d449df8fca 0x25b436349a98d9a 0x1b5c366884f1352)) (q (w 0x127c4ab86d305a6 0x18fc31e86af0922 0x22243ee839092db 0xcd436987dd932e) (w 0x1aea4d4c6d30776 0x208431188410776 0xcd436989a90d8e 0x18fc4b684b30dc6))) (q (q (w 0x18f43578491093e 0x201443b880e8d5f 0xebc37146bb8776 0x18fc410c6e109fe) (w 0x25fc4b1895e92db 0x19b407d86470162 0x1b4423086cf0762 0x1b3436d84611362)) (q (w 0x1b74364863f12ae 0x12cc37185010a06 0x16fa4b6c4fb12da 0xec41c7866d0162) (w 0x1b4c23086cf0606 0x140436e83350db6 0x25b441084b30dc6 0x255c31e86af09f6)))) (q (q (q (w 0x257a31ec6d30c7e 0x9b2357c80510ee 0x18e41b94821815e 0x25b60ea86c50106) (w 0x18f24d4c08101e1 0x187a31ec63f0746 0xd944ac463f8162 0x125c1b3849c92b3)) (q (w 0x278e044897493c3 0x3ba2d1c5a30b85 0x1b3a4f2c327112e 0xee44a5899f933e) (w 0x16f4483863693cf 0x9524f4c6db0dba 0xb6c19349eb8532 0x14c629884f293db))) (q (q (w 0x191a4f7c74512fd 0x3e407b86c912fa 0x273e19a89ce93e3 0x18f4235845f12a9) (w 0x16fe2df897e8c7b 0x20445e49f38162 0x27de07b864713eb 0x13ba4fcc46b1371)) (q (w 0x277c158450f8a1e 0x44003868e93f7 0xcd424c468f801a 0x24860da892093fb) (w 0x1b74312c43d0c49 0x86c15a49ff8db6 0x280e0ea82789403 0x13c2502c9a90c8d))))) (q (q (q (q (w 0xd0c4b74a0790ea 0xe4430b87e29413 0x175230bc33d0712 0x10f44d084ed10ea) (w 0xb6c23386db078a 0x185c36889b106f6 0xd9407d86470162 0xe8436983ad0cda)) (q (w 0x1b8c31e86df0942 0x1b3436b82d90756 0x13c230bc6dd0db2 0x1b24505c8af1332) (w 0x1b7c25083ad0c2e 0xb641d586e30c7a 0x1b4c1dd86cd0dae 0x1b3436b82d90742))) (q (q (w 0x28362c482ac8c2f 0xdca507c8490721 0xe2404083910b6a 0x11844d845b5867a) (w 0x16d4509c6d11423 0xd9407d86470162 0xeb4336863d0dbe 0x1b8430b83a10da6)) (q (w 0x16d636686d705b2 0x12141e2845d0db5 0xdfc47c82ac942b 0x18c450a833d0da2) (w 0x13c431686230b12 0xd942da86c9115e 0x1b6431e86df0942 0x1b4c1d586e3075a)))) (q (q (q (w 0xb6437086170742 0x1b4c1dd86cd0dae 0x1b3436b82d90742 0x13b4424838e8b6b) (w 0x1b6c367843d0606 0x1b4230bc46508d6 0x185c19e832f133e 0x1b7c37086e30942)) (q (w 0x1b4c1b286dd0c7a 0x1b5c16c83ab0742 0x1b4a30bc5b50d9a 0xcf4319499f93ce) (w 0x267c22f86168c67 0xb641d083650b6a 0x158a2dac6cd0dae 0x1b3436b82d906d6))) (q (q (w 0xc0c29146178b6a 0x1b6c3678523887a 0x1aba4f3c46508d6 0x1abe07d86470162) (w 0x1abc36488af13cd 0x1abe33686e3067a 0x1abc36883f706f5 0xd941d5861709b2)) (q (w 0xe8436983ad06d6 0x1b7c36686d705b2 0xfde36e85b50c7a 0xe841fb899f0ac5) (w 0x1b5c16c836b06ca 0x176a1fbc5b50d9a 0xb741f5838f0b5a 0x277c4bb45db8606)))))) (q (q (q (q (q (w 0x1b7c3198a128c2f 0xe8436983650c7a 0xfdc4e283ad0cda 0x1b3436b82d906d6) (w 0x95c34746338b6a 0xab2357c6d704a2 0x258c1c8499f93be 0x3ec32380b112be)) (q (w 0x18cc508894a93bf 0xd942da83f7138a 0x1b5c16c83a106d6 0x283c27843f78d9a) (w 0x18ce3e882ac8b6b 0x14e2075c86701d5 0x252e33687d18162 0xe524c5c1bf1315))) (q (q (w 0x1e41c049e79112 0x20360da880c941f 0x28461c48081131d 0x21ea4f3c9e7132d) (w 0x10f44cd4a1385ba 0x285605780ee9337 0x213250bc0f90cda 0xdfa50cc447088a)) (q (w 0x1a44dd4a1b866a 0xfdc1d8894a9377 0x6d413c4a1d8da6 0x18142e04a1f8152) (w 0x1826304838e9443 0x10a2347c6d70d1d 0x9542f94a23878a 0x289621e84ec8be7)))) (q (q (q (w 0xe041bd806306b9 0x28a625c8496944f 0x17922c5c58b0be1 0xbac1bd45f184aa) (w 0x28b62508a249457 0x3c202ec05d014d 0x13044da4a2f8112 0xbcc1c049b58986)) (q (w 0x28c617682d885e7 0x5cc519c0c704f5 0x28de143862e946b 0x28e6369833d1031) (w 0x22bc36480fb1409 0x128436883a709e2 0x1fdc37186e10dbe 0x28e44cb887509fa))) (q (q (w 0x1b7c368845d0db6 0x28e616e8370940b 0x22bc4bb84c709e1 0xe2432380fb0d92) (w 0xb744e8833506e2 0x21d422f86d900ee 0x18d44cb85890b6e 0xe9c336845d09fa)) (q (w 0x1b8c37086d70d9a 0x281431e82cf0da2 0x28ec4fb83b49477 0x18f416782cd0da2) (w 0x1a44ee49f7940a 0x27de4fb8952940b 0x12ac50c82350555 0x28ee27984f1095a))))) (q (q (q (q (w 0xbf251ec16d04f5 0x282a207c40f05d6 0x1b7c25086c9074e 0x289a505c6e10dc6) (w 0x27ea51fc2cf05d6 0xed407b8647046e 0x1b8450e82cd059e 0x185a505c6c91416)) (q (w 0xe9c1bf866d11f2 0x1b2437186e1069e 0x286a30bc9f71416 0x23e645e881900f2) (w 0x185c369845d0db6 0xbac4d0461793ee 0x27441bd83c305b6 0xb3c37086d7069e))) (q (q (w 0x185e30b89529343 0xdfc0da83350911 0x1b1c0548a0b84f2 0x21dc03c8a1701de) (w 0x18d440288bd0c0a 0x1b7c250861713ee 0x268250bc6e10dc6 0x3c429a85d708ba)) (q (w 0xdfc175807900ee 0xed41a789d106f6 0x18f416682cf01f2 0x1b344fb8617142e) (w 0x11744a946178dae 0x27de0ea82129343 0x252a4b6c33512d9 0x252e1d286d30766)))) (q (q (q (w 0xbb41c046178c2e 0x286e12382b4942f 0x86410b81ed03c1 0x290616e8326943b) (w 0x24d2179c09505e5 0x104c49a4a4386d6 0x12fc26e4a45859e 0x292612c84e0948f)) (q (w 0x4fa525c0791179 0xffc012814b041a 0x1940ef413f8702 0xf42106c27704f6) (w 0x29144a94a4d88ca 0x185c36983a307ee 0x15140b24a4f8dae 0x181424245458a22))) (q (q (w 0xe945274a518c6a 0x74c10c4a4f8da6 0x295612084dc94a7 0x138252bc0a91321) (w 0xb4c1fb4a598496 0x45425f43f7859e 0x10344a94a5b883a 0xfdc30b86d7126a)) (q (w 0xb7451386d094bb 0x100446d4a5f85b6 0x18d42eb8a5f07d6 0xe3452e86d9078a) (w 0x293c4d086db0dbe 0x254a52ec3f70c2e 0x162c2254a6188be 0xc7423a817d028a))))))) (q (q (q (q (q (q (w 0x17a41f58429085e 0x297c31a89970bae 0x139453086d9078a 0x1b6c18183f714ba) (w 0x185c26286d51342 0x11d636f8a4f071a 0x28e22c5c33b1411 0x295231cc639067a)) (q (w 0xd5424e49a1896a 0x28e603f80ec9413 0xc9a1c1c0790705 0x114c27c4a4f8606) (w 0x29760ea89b694ab 0x6d40ea86b30d89 0x20f414386c704f2 0x38c07c86470d92))) (q (q (w 0x1202359c47501ee 0x1b2421d8a5f8566 0x15fc311897709da 0x86c359866d0fca) (w 0x104c26c84e1093e 0x11d431e832f0dba 0x1442359c6e30c2e 0x11c24bbc3cb0a86)) (q (w 0x1044209832312ae 0x18f435984b309b2 0x166a23ac61708ea 0x13b421584a7006e) (w 0x185e1e283ea8b37 0x12ee16784bb0ac5 0x166a359c44f09f1 0x1b2c36a89e9087a)))) (q (q (q (w 0x17a43f2862308ea 0xc6c36e86db132e 0x255e24f84e28b37 0x298616782e5144d) (w 0xfb22ccc53d0b31 0x11e2531c405024e 0x18342574a658802 0x16b41c944af8b26)) (q (w 0xd8c257460d900a 0xd4c495436383d6 0x13cc1b184ec895f 0x15ce18f857286c7) (w 0x2642495c41109b1 0x104417e4a6780f2 0xb4e169845894d3 0xdea1b9c33d06e5))) (q (q (w 0x9e2535c2e506a6 0xcf44c74a6d902a 0x1f94467498f8102 0x210e421826e919f) (w 0x18dc4618a6511b5 0x119c36d843d07ee 0x11d436784610dba 0x280c4a64a658dc6)) (q (w 0x162414382b10d8e 0x38c36484fd13fe 0xb341da80f901ee 0x11841fb8a650c7a) (w 0x1b8c23a86cf08ce 0x118451686dc929b 0x2534370899710ea 0x11d436784670db6))))) (q (q (q (q (w 0x27c41da4a658dc6 0x299436f863d059a 0x253437084fd0b12 0x166c4f443f787ee) (w 0x11ac36c86df078a 0x1b3c23084670db6 0xfdc1c686e308ea 0xd3c172837a8b37)) (q (w 0x13141988362929b 0x1b821b1c6cb0daa 0x191c4b683630712 0x127c07d8495092e) (w 0xa4427686c90d8e 0x265c4ff8875115e 0xe9c336894d0da2 0xfdc2cd84830c7a))) (q (q (w 0x1b6c03b86dd087a 0x1b8c233846b08c2 0xd8e36684750d9e 0x13521fbc1b50425) (w 0xcd44e944758fde 0xd8a2cdc2e506f6 0x12f426e43639296 0x1a3c25e84da8d8f)) (q (w 0x1a3e0d481ab0d5e 0x13e236ac33d13bd 0x27cc33647ef8972 0x1b2422e86db01f2) (w 0xd8c28085030dba 0xdfc05280fc915f 0xcd419e86d11297 0x12041e2868f0c12)))) (q (q (q (w 0x127c25984f70dbe 0x1b6436d84d90606 0x117c22e88910826 0x1b5c42789b90dba) (w 0x22bc37183b30d9a 0x1b6a347c6d30d9e 0x141436e845d13e6 0xecc336868f0dc2)) (q (w 0x1b3c36988af0dc6 0x1484137468f86c6 0x3e436a866c915f 0x25b623086dc8dab) (w 0xd8c371868f0a02 0x1b24284896c9373 0x1b84282896c93bf 0x298436a86d092db))) (q (q (w 0x213c34786d30dbe 0x1b5636686d71372 0x1a7407689630b35 0x1044362807700fe) (w 0x137423384d9048e 0x191c05886d50966 0xeac34786d301f6 0x19b436686d7109e)) (q (w 0x1a3c4ef89b90766 0x1a3c1b1896d06c6 0x14cc43a84f480ef 0x60c07881b5135e) (w 0x120403f89750876 0x91c35782b30d8a 0x1364270849f0436 0x1b2420980fb0c8e)))))) (q (q (q (q (q (w 0x13fc28186dd0dc2 0x1b8c16c866d0a02 0xe941d083a70746 0x1dc1b186d70d9a) (w 0xd8e12b84e080ef 0x6ba2cdc18509f1 0xe42347c1150232 0x123c21c46af8166)) (q (w 0x9403181068d9b 0x1b5e17883808dab 0x1bea4b6c16f04f5 0x5540c749af865e) (w 0x277e19786ec9373 0x9fa4f4c2370dfd 0x11408449f182e2 0x27fe14d870093e7))) (q (q (w 0x2862532c29109e5 0x1fcc0c74a6f880e 0xa1c41288f094e3 0x2dc05d8512904b) (w 0xec41d682d8816f 0x44006869294e7 0x27fc3374a758dea 0x29d24ffc3b1075e)) (q (w 0x2044344a75800e 0x29de0e8827690d3 0x9e253ac6f514e9 0x20545044a7983b2) (w 0x125a349c6eb0d26 0xe0253dc1d1096a 0x273c2de4a7d8046 0x9ec0328276939f)))) (q (q (q (w 0x2a062ae818e94ff 0x2a0e05883bb01dd 0x2462473c8e70ae9 0x23fe14888c711fe) (w 0x1362542c1210321 0x296c2b14a439486 0x7c40ef4a5b926a 0xdec36a8380950f)) (q (w 0x81448083f09513 0x239647284869203 0x64a545c4fb0cd5 0x57c4754a8d8aba) (w 0x2a3e545862a91d7 0x218e27d822510c5 0x76a548c0610215 0x2a4e24e849503e2))) (q (q (w 0x127254ac34f0939 0x2a5e1a7849503e2 0x63a0bdc17b11b9 0xbac16c48fb91f6) (w 0x52c0f082149533 0x2a6e50e8141022a 0x2a76096812511b9 0x122254fc3c50909)) (q (w 0x143c23c4aa1837e 0x138426e8401093e 0x2a8e46087a48a1f 0xb8e15b859905c5) (w 0x13e22ccc8e10911 0xf5c46e4aa583e2 0x6a415a48dd857a 0x2aa617d8380954f))))) (q (q (q (q (w 0x2aae22f845d0bc1 0x13e2431c28710c5 0x9ec13c84330c22 0x1ed447587c08867) (w 0x1252308c7170dba 0xd941ad48eb8966 0x1162556c5c506b7 0x2abe15a84f9030a)) (q (w 0x634135812107ed 0x9aa1fbc55d0a42 0x16ac19948ed91da 0xa7446f4ab18a7a) (w 0x12cc1d5869c9567 0xbde17d82f6956b 0x13ba55bc1870019 0xf142434ab9887a))) (q (q (w 0xf8435986aa9577 0x13744ad84d903da 0x125c24a82c300d2 0xcbc3844abd8966) (w 0x2b064508076957f 0x21ba436c86d0319 0x2bc33c486f8256 0x2bc3434ac38e12)) (q (w 0x14243e04ac58e2e 0x2b2607183b4958f 0xb3455e881b04f6 0x11942b1834f059e) (w 0x1aac40d816d08ba 0x1a44ad84dd03da 0xf8424b84950586 0x29043d64acb89b2)))) (q (q (q (w 0xe6413d4acd8ed6 0x158c1678acb0d3a 0x1aac0b6845d08ca 0x136440d81ed07c2) (w 0x1a416184dd12b6 0x13f2565c497092a 0x153a48ac287122a 0x16522a7c1650a26)) (q (w 0x2b3e3d0800d000e 0x2b460d281a1000d 0x2b4e0d281a10d55 0x1c4400680070d2d) (w 0x2b5619787168d2f 0xd7234bc0110d2d 0x2b661cc8ad786ca 0x13e456dc36b079d))) (q (q (w 0x34008869a95bb 0x130234dc729000e 0x126256fc49713c2 0x113c56e4ae180ce) (w 0x1dbc19787be95c7 0x2b9e0f6827695cb 0x862574c32f0b39 0x17d424b4aeb820e)) (q (w 0x2bbe44983b495db 0x1c5a578caa9083d 0x17441e44af3957e 0x11bc55f43c984aa) (w 0xe7c4ae831495eb 0xe3c16d85a295ef 0x2be609c82188b47 0x9e21a6c34d05b1))))))))) (q (q (q (q (q (q (q (q (w 0x5ac13d4afb83be 0x234e4698afa95fb 0x13e257dc4a10f6d 0x117c2f04aff88fa) (w 0x2c0e25984f89603 0xcfa582c3c50ded 0x194a583c3050602 0xc8422c4b09865e)) (q (w 0x2c2e27c817108b3 0x1ed24fec49f13f9 0xcbc3434b0d865e 0x1e341978760961f) (w 0x2c4e19787649623 0x2c5616682cf0769 0x13e2570cae114f1 0x2c5e0f9845988b2))) (q (q (w 0x2c661bf89ab012d 0x12fc16789cb09c1 0x140423c4b1b89ba 0x260c0228278963b) (w 0x100c23c4b1f83e2 0x2c8e20984809643 0x107e240845f083d 0x1202592c4bd09f1)) (q (w 0x256c27084f7029e 0x95c15a4b27882a 0x2cae11289fa9653 0xe4a596c52d01bd) (w 0x1417a4b2f8606 0xaaa598c35d144e 0x57c4014a7194e2 0x2cce0af842a9007)))) (q (q (q (w 0x15a22afc55f0a21 0xb62335c2010cd6 0x91c1094b358822 0xf143f58636966f) (w 0x1836059860c8fd7 0x2ce638d83890c95 0x2cee37f83890c91 0x2cf632283890b91)) (q (w 0x78259fc24709c1 0x2d060f8849100d2 0x2d0e1bd82fb1361 0x7825a2c1a10569) (w 0x2d1e10b821300c2 0x2d261bd82fb09c1 0x17d21e9c2c507a5 0xb0c36a45f5858a))) (q (q (w 0x2b660338ad88dab 0x272a22dc3e308b5 0xb0c2b949cb87c2 0x23c628188f08ae7) (w 0x1aaa4e6c3bb1399 0x13fc2bb46ab8022 0x246628089188aef 0x2be21b9c3b706e5)) (q (w 0xee44bf43b7812a 0x274e1dd89d292ff 0x203a57cc3c101dd 0xb445224b4b8776) (w 0x28be1df8a2e948b 0x2b8a46ec10511b9 0x14145904ae38232 0x27460f789d09643))))) (q (q (q (q (w 0x18e216bc2d70975 0x140447f44bb8772 0x153e080854e8c73 0x25a23f8c5050fe1) (w 0xee44c048ff89fe 0x26061df8a1092d3 0x286241ec5031079 0xf645374a1187b6)) (q (w 0x263e1dd898e9433 0x25ea537c0ff1539 0xefc434497b87b2 0x284e1de8a1290d3) (w 0x17fa2edc3bd0bb5 0x140428745ff8782 0x2a76283897c8a1f 0x26e04d80050139))) (q (q (w 0x2b8204ec11f0d55 0x141451641d983b2 0x209628188248d57 0x28da40cc3b91031) (w 0x140c48a4a2d8a06 0x28de142862e922b 0xc5a570c8c90569 0x1a5a5a6c0470736)) (q (w 0x130c24b46978e22 0x140684b4f93c2 0xa6c41e40d18006 0xfb25a9c71d16a3) (w 0x8f415a4b55878a 0x2d6616e83ee96af 0x2d6e0f080050281 0x2d763b882dd0f65)))) (q (q (q (w 0x85a5afc2f50701 0xcbc3b34b61803e 0x2d96197876e96c7 0x2d9e3d984030f8d) (w 0x10225b4c5490261 0x11fc26d44098be2 0x270e4e184788be3 0x2dae3d784030f85)) (q (w 0x2db63d584030f71 0x2b4400680110af9 0x17225b7c1a50342 0x1e94003800d0022) (w 0x1dfc250878296e3 0x2dd6181842e96e7 0x286a5bbc04104f5 0x17c13c4b798352))) (q (q (w 0x247648e827896f7 0x24425bec119117e 0x24410a4b7f8356 0x2e0e0ea8ade9703) (w 0x17822f5c5eb085d 0x29525c2cb4f026e 0x5244fb4adb95b6 0x12843d44a5d94ba)) (q (w 0x2b3a5c3c7a50f42 0x442e4884b0942 0x2e265c38007001a 0x9da5c5c04b030d) (w 0x2e3e0cf8b8d8412 0xcbc3b64b918082 0x440864b938f7a 0x2e561ef8007001a)))))) (q (q (q (q (q (w 0x41a5cbc1c90139 0x2e6608f800d0022 0x1ef25cdc367097d 0xad25cec7c10942) (w 0x2e8645f8b9f832a 0xad25d1c4a10dfd 0x2e9e12b8ba5834a 0x29fc13d804701a5)) (q (w 0x2ea61b58a5a808f 0x13425d5c4911631 0x19c24e4bad8806 0x2ec61a78494975f) (w 0x14525d9c34f1355 0x171228ac0ad0156 0x293421c45c58622 0x27dc0128214949b))) (q (q (w 0x2e5c10a4bb583aa 0x2c5a5dbc025026a 0x20045714b178232 0xe241b94bb982da) (w 0x2ef61cc83589777 0x116456e82d3079d 0x11e1cd804685a7 0xca21cdc02116c1)) (q (w 0x72425f42e985d2 0x23941f64b6183aa 0x2efe02f827e91cb 0x2b725e0c1d304ed) (w 0x2da25e1c2d3030a 0xcf42ed4b698a4a 0x2f1617f839e8bb7 0x15da5e3c0930429)))) (q (q (q (w 0x13c24ccc4ff1332 0x188c4fec39113fa 0x2f2640287e50b5a 0x13ba5e5c415167d) (w 0x14042508403151e 0x6fc1014bcd887a 0x2f461df8654979f 0x10f43558403151d)) (q (w 0x18c424f8a9e951f 0x2a3c332893b13b2 0xca400f809701fa 0xcd40318397087a) (w 0x118448f837b0cc2 0x1f2423386630cbe 0xb643338bd105ca 0xe9c1d083a3074a))) (q (q (w 0x11ac32e86510cb6 0x2f461dd8656951f 0xf043294a8f951e 0xaaa547ca8f17a7) (w 0x443224bd590a6 0x196c003865b001a 0x3400380148c8b 0x29fa5ebc7990022)) (q (w 0x1c0844bd982d2 0x2e545a74bdb8022 0x1a825eec2470486 0x1d94008800d000e) (w 0x1d9c09586ec97bf 0x2f8e2ae881297c3 0x19f25f2c8511025 0x3bc5a58be7815e))))) (q (q (q (q (w 0x2fae1e285da97d3 0x2fb615a847f09c1 0x1a125f7c6050a69 0x9ac136815f015e) (w 0x2fc65f48533108a 0x1e225f9c4b309b5 0x2f45f34bf5878a 0x297c26b84f897cf)) (q (w 0x13dc26c4bf797da 0x47c4478bf717f3 0x9445fb83e308a6 0x18825f6cbed04ae) (w 0x4ac46c4bf78606 0x5de0bb8b8a91b3 0x2e2e044807f0ca9 0x220e101888304e1))) (q (q (w 0x2fee372815f0df1 0x1c2a5fec0b10ce1 0x1bba5ffc64b0102 0x30065c586490102) (w 0x2d2a601c88912fd 0x15f2602c18f100e 0x1e540068011000e 0x2b3e0088ace980f)) (q (w 0x302603f812b0ab1 0x2a0a605c64b0e26 0x4ac3d84c0d8a3e 0x57c6024c0f8dfe) (w 0x1f22609c7b71823 0xf044f24c1585f6 0x305e1e0853893cb 0x28e260cc5010c6d)))) (q (q (q (w 0x17f45904c1b815e 0xfb424f89208bfb 0x20ec2eb84d1102e 0x74451449218fbe) (w 0x307e0b68800983b 0x14da156c2250559 0x258c4e945d98bb2 0x2a8619e8aa09843)) (q (w 0x1e0c3b983a90cf5 0xf941f084d89847 0x10c01d8ab6984b 0x1be409587aa984f) (w 0x1efa614c1911026 0x2cca615c5090a0e 0x89c4fd4b33887a 0xb0c16589d0985b))) (q (q (w 0x5ac40042cb858a 0x30c6030837e985f 0xe4a130c11904c1 0x161c4af48439086) (w 0x1bbc600898a8b0f 0x171c3fb8b4a9317 0x27ae14a89ea9867 0x30d625084ad0791)) (q (w 0x886115822104a9 0x13ae26884eb08f1 0x121261bc12b07d9 0x241c2154c39866a) (w 0x4ac22f87789877 0x2e605c850c987b 0x23b261fc40d09b5 0x1dea476c2870a06))))))) (q (q (q (q (q (q (w 0x2bc33d4c4188d2 0x311651687249887 0x266a457c8af09f9 0x118c237877d10b6) (w 0x311e237885a9337 0x39e5e780e704d9 0x140c43085710fca 0x23543bf81bf050e)) (q (w 0x1df2624c2870a06 0x127c4cd4c4b88c6 0xa1c28185e1092e 0x143a4cdc4210e4a) (w 0x21cc2708899087a 0x11b44cd450f8436 0x16bc1a2499b9882 0x121c2458527094e))) (q (q (w 0x23840ad80b5017a 0x140c4cb89150b96 0x88c10e8c47050e 0x1dd43bc83c51892) (w 0x1dfc0df87250d46 0x15c4073415b8dde 0x267c46a81bf10c2 0x1c94143850301cf)) (q (w 0xf9c28786ef0efe 0xa1c620899b02b6 0xd620adc70b0e4a 0xe4a1a2c49d13c2) (w 0x16d2212c4f3084a 0x279a287c335093e 0x1dec28083350606 0x17d4234877d093a)))) (q (q (q (w 0x2f4237875f08c6 0x21d444489fc8b5f 0x1dcc45185ae8b6b 0x2bc1d3867a8b5f) (w 0x13f43fb80ef11ab 0x24542808c4a922b 0x16be623870b0b5e 0x1f5c48ac0fb1801)) (q (w 0x2f4136857510ee 0x22043be499b8ee6 0x262c4c8821b0a02 0xa4433d80f51802) (w 0x1dcc45180bd1336 0x3a24cdc6ef037e 0x245407649e79802 0x311c136857510ee))) (q (q (w 0x1bbc4cd81bf11aa 0x19ea4cdc70b0efe 0x266c4fec29101f2 0x56e0ad85af0e16) (w 0x16be137884701e5 0x235605e88d50ee5 0x30624cdc32f0ebd 0x94426e4c419186)) (q (w 0x235a626c4b51893 0x314633d8c4f815e 0x30041568863105d 0xa1c28186ef0caa) (w 0x20bc07b8c50905f 0xa1c281815b036a 0x20be07c870b0e4a 0x19ec14880af12cd))))) (q (q (q (q (w 0x56c0da870b105e 0x141c616415b988e 0x218e235875e905f 0x1d7a4b3c96312fd) (w 0x15fc3e78af908de 0x118c3be8509055e 0x3dc33d8285015e 0x11e2623c70b0e4a)) (q (w 0x2bc29c490f921e 0x314e2848c4a98a3 0x31560ad83b30f05 0x1f3c2bf8c530559) (w 0x19ec14280af01d2 0x311c32a8c0118aa 0xab639286ef0e16 0x14ca623c0a901d1))) (q (q (w 0xd842584b2d965a 0x1dfc0df8c4e8963 0x313e39282850dde 0x314e2ba887715f1) (w 0x19ea62ac3a51145 0x31661428c578766 0x316e10d851710e5 0x195254ec57f1539)) (q (w 0x28e262ec22d01f6 0x19543778c55165a 0x16440388346965b 0x6f4093810f01b6) (w 0x1abc10182050ef2 0x14b4444883b08da 0xa2414685330a6a 0x195451c8c011316)))) (q (q (q (w 0x317407d8c55165a 0xe9433d87731292 0x1c2c35187750766 0xab40ad87830dde) (w 0x1fdc57c43478f02 0x2cb625e8c488b23 0x1dfc25985f50929 0x1a945a2821b1316)) (q (w 0x22243578335165a 0x3ec32a8c1b0a66 0x19ec3b98949174e 0x1c2c62a83b3074a) (w 0xab40ad87830dde 0x31143c1415b868e 0x11ac3bc42ad8e16 0x15fc3f081910256))) (q (q (w 0x1c2c156885b11e2 0x1e0c0ad86d10dde 0x102c1f642ad8e4a 0x102e05e826c868f) (w 0x2e24a4c8130ef5 0x2e628880b5816a 0x23540ad89430da1 0x1e0c38589fd0e16)) (q (w 0x13fc29c4943855a 0x119c42d498b91aa 0x57c3bd898b188b 0x1e0c36887811286) (w 0x9ba4a1c70b02b6 0x262e46a851913fa 0x31262e783cb07d9 0x1de452485130802)))))) (q (q (q (q (q (w 0x1194600808503fe 0x18d443b85d701e6 0x1bbc351873b100a 0x6da62fc77b0906) (w 0x55c0ae81290246 0x1dd439d819118c3 0x1df2631c6ef0d46 0x23542e5850108ba)) (q (w 0x1004624889898cb 0x30040428a490a26 0x14042eb887701e6 0x318c62f85570ab6) (w 0x1cec63281bd18c2 0x120c37786a30eea 0x57c3bd815d11aa 0xab44a1898b13fa))) (q (q (w 0x56c368870b0f06 0x262c0af877b188a 0x56c15687830da2 0x1464138415d8e16) (w 0x1dfc37781bf11aa 0x21144fe826c8a33 0x1e0c46a80ef0a66 0x3114377877f037e)) (q (w 0x57428c815f0ef6 0xab40ad86d10e16 0xab603c898c82bb 0x12c624384b10915) (w 0x9542a1860f078e 0xf3455e45198a22 0x150e2328948879b 0x43c1e384a5090d)))) (q (q (q (w 0x1a40ed48998b9e 0x15742a187789287 0x11943bd454389fa 0x262e2838bd49293) (w 0x57c2a0498d8256 0x263662c898c93fb 0x1e0439288731315 0x29c24c5c15b0da2)) (q (w 0x1dd439d898b18c2 0x1c9443985070d46 0x1bbc0ad86d10f02 0x25243bc498b8e16) (w 0x57c4134949931a 0x21cc283898b1292 0x1b440ae87810e4a 0x209e38586ef02b6))) (q (q (w 0x209a439c4650ef1 0x574392870b18b2 0x211446a826e904f 0x21ca2aac1930aaa) (w 0x1dec62a86ef10de 0x15560af855490e7 0x7fc46a88e704dd 0x1bbc439815f0aaa)) (q (w 0x7fc46a85ae90e7 0x11743bd815f0aaa 0x21cc27d85050efa 0x315427e45558dde) (w 0x150a439ca8d0b5f 0x994439812b18aa 0x1f4a2a1c6ef0aaa 0x30f407d86ef1802))))) (q (q (q (q (w 0x9942a185050efa 0x317437787810aaa 0x56c36886ef0e16 0x996413878102ba) (w 0x16ba2a1c9150405 0x150c37745558ada 0x300444145438aaa 0x1dec0af86ef11aa)) (q (w 0x14143be845d01f6 0x1bbc3858c5d0a86 0x1e040ae815b0da2 0x1dea132c265104e) (w 0x2114138815f08ba 0x2bc05e8c228a87 0x216c4cb455589ca 0x1de4137846b108a))) (q (q (w 0x1cec5ea812b18c2 0x155437786a30eea 0x223c26c45af98b2 0x12cc39e87770fa7) (w 0x16bc413c5090efa 0x15fc41382aa8b5f 0x316c2d7826d0ae2 0xaae392855518b2)) (q (w 0x39e3778c5901cd 0x1df42aa854313ad 0x6fc07384fb0a12 0x313c33d40e78dde) (w 0x2594484454381ee 0x15542a184fb054e 0x1dfc07382250caa 0x1b44377870b0556)))) (q (q (q (w 0x1c94132815d02b6 0x1a7449585e081cf 0xe94227884f0756 0x94412b86a51606) (w 0x145c259873d0eee 0xa9e073826502ba 0x3ec600888b179d 0x279a155c8d50dde)) (q (w 0x24242ba80fb10ee 0x14622a1c8d50dde 0x57c0ab82070256 0x14d447d88e11076) (w 0x8a40df80e90a66 0x7a407d86551802 0x1a8c3ba82ab0a86 0x235437784c509ca))) (q (q (w 0x99407382a70efe 0x5740ad86d10e16 0x56e18189cc81cf 0x57615788030afd) (w 0x1f5a132c15f04d5 0x7c458d426b80f2 0x7cc27c42a789ba 0x150e1e2848a8557)) (q (w 0x112a2aac1cd1451 0x17a4217444b8be6 0x20922b8c3c5132e 0x3dc32a45af82be) (w 0x24c427745f3846e 0xa1c281815c8eef 0x200e0eb8a0882bb 0x242a413cb011569)))))))) (q (q (q (q (q (q (q (w 0x117441348738606 0x1b440ae877a904f 0x1e0c392846308ba 0x222e237899a9107) (w 0x1dec447c4671335 0x1f8444586d11026 0x220c3be88f10afe 0x220e392870b0f06)) (q (w 0x141c46aca3718ad 0x1c2c44187250f02 0x1df428488d491e3 0x2f8c2f748d588c6) (w 0x57c3bf83c5085e 0x1de43bd88270606 0x118422f845d0ebe 0x209e38587731106))) (q (q (w 0x223c47dcc110ef5 0x235436888270efa 0x220c392870b11e2 0x209e44183a50ee6) (w 0x216a447c5090c5d 0x315441348d588c2 0x128434648279106 0x89c33748838d12)) (q (w 0x1fe63fc818e91e3 0x28ca485c33d0911 0x292c10b492b82de 0x1c0068aea9263) (w 0x25265cb811f0022 0x30e000852b0185 0x14ae07888070325 0xac22dac5b50a65)))) (q (q (q (w 0x21ac30f48078446 0xa6c33c461f8112 0x259624f8a0690d7 0x262e24884931595) (w 0x2a0a4c6c41909c1 0x60413d499b8fee 0x2c7c00649d7856a 0x85c4288a8493cf)) (q (w 0x281e45e80790c6e 0x1922504c36b16c1 0x19324f4c8f313d2 0x2f6a479c8f31236) (w 0x1a7248dc11f001a 0x8fc4a44a338966 0x2a0a11fc2150492 0x26e413b424990ee))) (q (q (w 0x247648e82769293 0x2062538c7a1159d 0x41c1094a85867a 0x2ad6003800d151b) (w 0x34a567c9250e45 0x2c43c64aeb8082 0x259c5414b018d0e 0x1cfc40c874a963f)) (q (w 0x2e5c11f4bd58576 0x1c343e88670847f 0x4ac0d983ee8fa3 0x281c03b41b385ba) (w 0x2f8e0da85ca97b7 0x308e3b080b30cf1 0xac4090821b042d 0x10342704c3d8322))))) (q (q (q (q (w 0x1dcc04486f0988b 0x313e5cb89b69893 0x315e001800501a5 0x27262ccb9704f1) (w 0xa6c3e34c5b83e2 0x1406a4c5d8d16 0x27455a40d58006 0x2a360858a8c956b)) (q (w 0x19e247bc8f70f71 0x303c0c84c5f9506 0xadc15c89e498c7 0x6d4428894893cb) (w 0x176407749498a6e 0x2d865b084dc98cb 0x319e0da8079134d 0x30f62c4855d1879))) (q (q (w 0x162e1c9858b0721 0xfc25acc12b16b1 0x4c2be4c6985ba 0x10f43b54c6b801e) (w 0x23c43454c6d8ed2 0x1bb4113876e91e3 0x1c00885b098df 0xb743414c71801a)) (q (w 0x1c008859c98e7 0x1cfc4264c75801a 0x213263bc7850d4e 0x213635a879b0e9e) (w 0x125424b80691035 0x2fc060851298f3 0x3062b7823a817f 0x8ee13b81b5040d)))) (q (q (q (w 0x14da2b7c3390b19 0x57c4e4458d97ca 0x57c2f589cc9393 0x27360c0891a8bd7) (w 0x215416981ab0139 0x31f6437807698f7 0x13f42ae881300ed 0x15743fb87fc98ff)) (q (w 0x266c2e347fd89fa 0x1ed45f687b89337 0x441a24c818f76 0x203c38a4c83813a) (w 0x321608c8458901f 0x1da2643c0af118d 0x1ed2644c7091026 0x1c72645c71702be))) (q (q (w 0x4455a4c8d9696 0x1745c04ab5823e 0x2bc57c405d8122 0x1dc419787c0991f) (w 0x310e621870a9923 0x299a407c80f0f15 0x1c3544a678152 0x2642649c011001a)) (q (w 0x1e7463a4c95815e 0x325e62180ee98eb 0x324a64cc2dd0f59 0x9043634c938f0e) (w 0x327648d82769937 0x261264fc855172e 0x27c06e4ca18102 0x3760588678813f)))))) (q (q (q (q (q (w 0x1dc2651ca830d19 0x2a8c04e4ca598da 0x32a604e8884994f 0x24fa56dc11915b5) (w 0x6bc5ab4cab803e 0x84c1fe849c995b 0x13061b584c0995f 0xff45a781191959)) (q (w 0x1e4a656c45f0426 0x2f43c94c8d991a 0x2e144df4cb18e3a 0x8f45ee4b85822a) (w 0x32ce1fe85e097bb 0x85449f82471706 0x18e433c4cb583aa 0x1f0447f87bc996f))) (q (q (w 0x220c3f186829973 0x1c740af87ba9977 0x28740148a9a997b 0x32fe1bf83811376) (w 0x91c4608b79189d 0x2df60e48b7c9983 0x291a65cccb90f7d 0x72459f841d059e)) (q (w 0x1e52523c247136e 0x2dc45cb8b890fe2 0xe02661c1c918ea 0x6a424042ef85de) (w 0x20a2663c453198b 0x331c664c09d000e 0x2fb45788aab0aaa 0xe6462b4cc788be)))) (q (q (q (w 0x166c22c4ccb81c6 0x333e0a482b4999b 0x782668c213136e 0x334e4db89d903e2) (w 0x335619a8a4b06fd 0x26ec1218bb50211 0x15544b0891b0586 0x21542388c1f086e)) (q (w 0x20040ea8279008a 0x332e665810899af 0x85410b8149172d 0x332a66cc855056a) (w 0x20044b0827900ce 0x2512617c1d5185e 0x2b143438ccb8522 0x33760c281ae99b7))) (q (q (w 0x337e33880b10e19 0x314638e8c510d19 0x286a670c40d167d 0x2c6c5a34ce38d1e) (w 0xa40a04b1b9182 0x26dc5ad8b4699cb 0x1ed45ce8aba96b7 0x10f457d4ce78f7a)) (q (w 0x1eac2508ab895f7 0x2ae63d687b30f5e 0x33a64c287d70cf9 0x201443b8be90fa1) (w 0x32bc00686d48fa3 0x1194551854716fa 0x27dc09b81d5042a 0x32be21e899c826f))))) (q (q (q (q (w 0x11940ea8b851959 0x31c63408c70995b 0x313e42a8aa7189d 0x33ae160830f1519) (w 0x2b7a676c9190f19 0x2d3256fc21907fa 0x1e545b74b4d863e 0x279e1f289e696df)) (q (w 0x2dea677cbed15b5 0xef45204b7b80c2 0x33c61e085589483 0xac2679c1c904f1) (w 0xf642044cf58a12 0x1026080854487b3 0x278a2a2c1051869 0x40c63049e3877e))) (q (q (w 0xef61de89a8986b 0x17f21edc3db0895 0x40c0db444b8a12 0x6de1e088bc8207) (w 0xa9a023c04704f5 0x142451d42a79182 0x26a61dc8b2e8bfb 0x240a2a2c3dd0a89)) (q (w 0x8f45d049038a0e 0xee61dc858a9477 0x162e3df8ce70f59 0x24e21adc35b15ed) (w 0x19843df877d173a 0x2cbe0c1891a9273 0x2d5a5d0c09d1939 0x11f45524c618d1e)))) (q (q (q (w 0x12ac11c8a10954b 0x133c26a8479095a 0x13564fa86408473 0x32763338b5d10d1) (w 0x27d633289f50f01 0x17da673c3890ccd 0x31ec4884cf78fca 0x9ec13c8b2f0306)) (q (w 0x22f2488cadd10aa 0x3bc26a80af17fe 0x1ff44028877192e 0x86226ac0f901f6) (w 0x4c02f8c2f1966 0x1140ba83a501a6 0x31ee0ea880104f2 0x1aba64bcb090cc1))) (q (q (w 0x57c1fb4cb392c6 0x2c6e6718b1a99f3 0x2c82671c2c30929 0xc4a67bc43d19ee) (w 0x1c2a189ca4d08ce 0x2cc3464cfb9672 0x33fe4618b2099fb 0x23fe23a88ff16cd)) (q (w 0x34063c78a830d11 0x340e19784670ed9 0x1e22682c151167d 0x21dc5f44d0785ba) (w 0x10f45904d09900a 0xa2c1eb83c89a17 0xa2e21e8b3312f2 0x197a1e4ccad14b9))))))) (q (q (q (q (q (q (w 0x1e22599c77b0712 0x1da656c6830166 0x90c26a82b5034a 0x2c842fd87e29a1b) (w 0x3ae05880ea8bf7 0x128421e83890bf5 0x1b4436c86470bf7 0x1b7437086db0dc6)) (q (w 0x17c10846db8dbe 0x9e40ca816f01a6 0x179c590421184ee 0x199c2f3c3c5087a) (w 0x1de2687c65d0cc6 0xe243c1877f0bce 0xe2433045e79a1e 0x65c13b4d0f8efa))) (q (q (w 0x2dba661ccc31a23 0x55445f88791a16 0x330c5998d0f0bce 0x1f942fb84d50342) (w 0x11d447f8b6a8bcf 0x1de41c4865c88eb 0x198c2508666917f 0x100c2688b730712)) (q (w 0x86c49c8475117e 0x1f9430985e7056a 0x135407d86db1a1a 0x1c4a2f3c0fb13ea) (w 0x1c7438c87170bf6 0x17ee38a864b0e16 0x199c36dc0af12bd 0x2c843f8843d16e6)))) (q (q (q (w 0x1ecc1488ab891ff 0x23fc57d87ba9273 0x32ec49c8b210fe2 0x10f4673878291ff) (w 0x23fc59988bf1642 0x1984562895e917f 0x21dc45f88ff8efa 0x20142fb86130c46)) (q (w 0x32522fdc5fb0fca 0x199438d868b0102 0x3e42f385fb0f02 0x11a403b45e781f6) (w 0x1b722f3c4d50bce 0x13542f3846d13f2 0x198465086868bcf 0xe2414886408bf7))) (q (q (w 0xa4438548bf9672 0x1da45fc8bf0cf6 0x27d626a895f88c6 0x22ec07745e78bce) (w 0xe2464e87829177 0x11d623a8cb893f3 0x2ae65a78a3b13ed 0x75403b85f51706)) (q (w 0x22fe45f89189673 0x1c4c32e8ca10d05 0x17ec38b4c958ef2 0x328434545fb8efa) (w 0x32763c086650e36 0x8e265cc2390c95 0x8e63f286130bee 0x32e411c8a150c81))))) (q (q (q (q (w 0x21dc3f286130bee 0x100c3e687cb100a 0x1c7211cc6350bae 0x1e0c34686671942) (w 0x8e445f8b328f9b 0x32542fd87cd193a 0x2014311887701f2 0x2ce403b84690fca)) (q (w 0x11b407d85e709aa 0x26da11cc4d500ee 0x7545c18463170a 0x8e22f3c45d0bc2) (w 0x1aac3d5423993ea 0x13422fdcb6b0806 0x17dc2fd847915f6 0x17ee3f286230c26))) (q (q (w 0x26f41f6801d05c5 0xf141c5832f0662 0x1eec3d9866716ce 0x175c2fd87c50f4e) (w 0x335452842e38c6a 0x2e743da87ad078a 0xdbc23a82e30f7a 0x168418442e38436)) (q (w 0xcc40b0812d0a2a 0x6440778a830b7a 0x17a44288877031e 0x265c31b8805065e) (w 0x1ee407c83c50d16 0x1d5c3e387bf0f62 0x281c17187c30d7a 0x1e52171c0770472)))) (q (q (q (w 0x2e2466484d10806 0x1e451e8c7516e2 0x21dc07780f10152 0x90c3f288050c26) (w 0xb8c503821b047a 0xb8e171846712aa 0x7542f08b7d169d 0x2f741e482b48663)) (q (w 0xb8c0ea8331183e 0xf262378b6485c7 0x2dbc5eb8d0b18e9 0x295c13a45a1834a) (w 0x8541098079032a 0x1f942fb85a10392 0x24c22fdc2b5168a 0x2d9c1e283ed0242))) (q (q (w 0x1f143e087bb0f66 0x9d23e6c6350bae 0x6945cb821514ce 0x10ac0aa82b50f4a) (w 0x1ec43dc83c5087a 0x1f342fd87c30f7e 0x265c2f482e3168a 0x16860d085a084eb)) (q (w 0x2e242688403180d 0x29f402845fb98ea 0x9ec13b80410416 0x16845c7816908de) (w 0x17ec0b485f70472 0x9d410d823d0486 0x14617187e50c26 0x3c43e6c2db141d)))))) (q (q (q (q (q (w 0x1ecc5b383c507d6 0x1443e287c10f76 0x175c27e87f70472 0x1f400040518c6a) (w 0x153407780f100aa 0x16f4215803702ca 0x2dc41e2843d02f2 0x1efc3d886650f72)) (q (w 0x1f0c35e87570f8e 0x9d411e824300a2 0x13f44cb87f70bd2 0x146171818904c6) (w 0x1445c181d51571 0x14617184690bc2 0x5240b2c9230281 0x14213ac091042e))) (q (q (w 0x5245ad405181f6 0x31042d042e3968e 0x6940c4887918ea 0x24e4341454d8342) (w 0x66450e45a18e26 0x1442a681cb1496 0x21e4525821490f3 0xf143dd487997b6)) (q (w 0x21e41e487be917f 0x10221e4c2b517b6 0xa444414409806e 0x1edc38c80f91232) (w 0x184c26886230942 0x1e44c248798fca 0x3e416d88830702 0x1eec38e83c5137a)))) (q (q (q (w 0x100c26888790f8a 0x184c27e87f70472 0x14431a85d70fca 0x168243cc3c90436) (w 0x16863f2862301f2 0x6ec4bd84431339 0x162c38b84d10716 0x1f045ce87b50cc2)) (q (w 0x21e43de86b50e9e 0x23842fd81790b42 0x1f944cb84750c26 0x91411e821b00a2) (w 0x1a2a1e4c3c90486 0x188c21e8a6501f2 0x1efc38d87b90fca 0x1441e484438f8e))) (q (q (w 0x85413587928793 0x17842a681cd152e 0x13f43fb82b50e3a 0x854135878a88eb) (w 0x17842a681cd152e 0x11d468582b50e2a 0x1fdc2fb8a0700ee 0x14411c84fd0fca)) (q (w 0xa3c1fb44758792 0x1e22145c15f0516 0x73454b821504d6 0x120c145807716de) (w 0x188c15a87f70d5a 0x13f43f288c3120e 0x1ecc38987ab1832 0x1442f0823908ea))))) (q (q (q (q (w 0x9ac3c6428b8792 0x15340e68a97042a 0x1a1a0e6c7170bc2 0x33e4148826b81f2) (w 0x1ed43e081cd00ee 0xad438b84fd0fee 0xf2402882390516 0x33a4148809e839b)) (q (w 0x1e2c07c8685017a 0x184c268849f1762 0x1f9446787f70a5e 0x33dc38a865f09fa) (w 0xf2402885e10472 0x100c0e682450436 0x127c5d88c8c813f 0x1f943fb861309a2))) (q (q (w 0x8e4201809f09fa 0x86c1e480510bc2 0x3e4341409f839a 0x10f43f2862314ca) (w 0x27c3d987130f56 0x13045d8409f80a2 0x2cc21288ae8517 0x1f04148828b0f1a)) (q (w 0x22243f286230f6a 0x27c38b826b132e 0x1442f08239039a 0x27e02884430792) (w 0x1dac0e6cac515f1 0x9ae27e87f708ce 0xa2e04f846917b5 0x22ea1e4c4a11a05)))) (q (q (q (w 0x1fdc1e484d10806 0x27c3f2861309fa 0x9ac14580510436 0x1446288051013e) (w 0xa2e03c895084d7 0x13f43fb88bd17d2 0x9ac11c8467157e 0x732135c051013e)) (q (w 0x9ac3b584fd0fee 0x146028809f08ce 0x142135ca111639 0x119c572405181f2) (w 0x1da028c051013e 0x27e028846d0ffa 0x1fdc077832f1585 0x2bc60b43c989fa))) (q (q (w 0x14423583c887ef 0x2b1429c4051813e 0x2082028c09f00a2 0x3e4028409f8522) (w 0x32f4602879280a3 0x110e51582d88793 0x120223ac4a11415 0x11d43d0827b165e)) (q (w 0x3bc03c80a915e2 0x8f412182b3117a 0x2384402887717b6 0x11d60288239132e) (w 0x122c52884a50389 0x144c1bf8561066a 0x1e402a807d015a 0x199c1e288bd01de)))))))))) (q (q (q (q (q (w 0x1eec3d9868d0f8a 0x238423a86c10eb6 0x3ec402899710ee 0x8e422e826303ee) (w 0x6da23ac0f900a2 0x1e465f44c180f2 0x14be402887701e2 0x1a2438c8c870f6d)) (q (w 0x11d429782388a73 0x294425481c488eb 0x1ee419a83c50916 0x144c22e856106fe) (w 0x1ec03e80af015a 0x238445e80ef00f2 0x1994402899710ee 0x7dc07c80fb0d16))) (q (q (w 0x1d5c35e80510472 0x11d43d887c30f8e 0x19c203ec05108be 0x27420e2c70d1506) (w 0x12a61a7847592b2 0x8e422e85e10fa2 0x3e403e80510bce 0x144231805108be)) (q (w 0x191c1c4881e80a3 0xad421d821b048a 0x100c5be8add1786 0x1b444d986e10dba) (w 0x135436c805109aa 0x82c56c837e80fb 0x44c15a8b2f04ee 0x24441698add1786)))) (q (q (q (w 0x336211cc85516fa 0x8e457182b31496 0x327a297c05100fa 0x14bc15a8b570486) (w 0x14403e823915c6 0x14be1618c2e80fb 0x119c2f0817512c2 0x200466b8279008a)) (q (w 0x1f6028807d03aa 0x2b6c64f823d189d 0x14bc0ba454d96fe 0x178413c849d008a) (w 0x153422e81d51002 0x84203ec05100fa 0x6945cb80f9074a 0x1f442a82b30342))) (q (q (w 0xe94069421180a2 0x2e3c02080f90a5f 0x327c4888b2f17b2 0xad45ab824315ba) (w 0x1f402888550422 0x327a108c07d08d2 0x28a40cd8169137e 0x11a40ea88010bc2)) (q (w 0x1f6028807d0422 0x213a108c1b51391 0x27424b454d923e 0x1acc27c8b9507c6) (w 0x3ae0758bba8ac3 0x1f422d0c0f90399 0x204c3d545e781f2 0x1441d285e68bf7))))) (q (q (q (q (w 0x204075407d80fa 0x1b7c33686470da6 0x135436883a50dc2 0x1f42328c7b0472) (w 0x8e607d80f900a2 0x31fc3b483f70d09 0x1f4232846b15e6 0x319211cc23901f2)) (q (w 0x8e21fbc15f17ce 0x1f422f807d08da 0x8e60e98bc680fb 0x1356109819504ed) (w 0x13522f3c1691235 0x24c43e44d5972e 0x27dc0cd89828db3 0x17d45768b83169e))) (q (q (w 0x2d3a3e8c2cb03aa 0x7544c985e119e6 0x7543f6893e8ffb 0x33c0b9827a903f) (w 0x4345c18a8c9043 0x1fb452942cb8596 0x9ec0b58c588fdb 0x9e40e9810890f3)) (q (w 0x74c13f487d84f6 0xb743b648af82e2 0xd741678b5e9177 0x6dc06e8990919f) (w 0x6de0e987ec81bb 0x1eba2a1c33d0a85 0xdce1b983751176 0xdfa3f6c53b0e05)))) (q (q (q (w 0x17ec38948bb919e 0x75c4dd849c8bf7 0x2446409878a919f 0x124491c00b1559) (w 0x24e64b6887c9263 0x245c43e893104f5 0xb2e3fe82ca9263 0x2eba3fec4631535)) (q (w 0xf145ba495580ca 0x15ba4d9c7231327 0x16442e343418682 0x11ac42d456f9352) (w 0x24ba179c2f30b23 0x178424e8219073a 0x235a497c2f308ce 0xefc41348d789f6))) (q (q (w 0x3461d380d0937f 0xe7400f80270651 0x17840ea8961125e 0xbcc068885b08ce) (w 0x21d43bb8a8a925f 0x10f415785810b0a 0x1dec3bbc4fb0536 0x27d61df867b0efa)) (q (w 0x91c5238d050569 0x315442c89f50a3a 0x11bc2338461125e 0xbcc06880cb10b6) (w 0x197 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(28,1878041729362509835),(35,111612980969628),(40,9298276011972355948638),(44,127242468005662085500534803),(46,7933054815983461695641),(59,11677712430),(62,1116998822741934174),(71,118210788794503),(77,117659959230615),(78,1026919683100868776),(79,1414199006430904349),(81,381132868086438622484051445136945460723722),(90,14351864159359312551942),(91,14942272563556993163270),(92,2028404386283927211470834052063238),(95,122407096840672632358789126),(96,2434136759790973803798492227059736),(97,1825580289944514897476308764278790),(101,75263712908785886883274847),(106,119859250946183),(110,7600761190285258219542),(115,117660227911766),(117,299616249592773708368549453846),(129,2028404386284037923462673126735878),(131,873790146729820294),(132,873792345753075846),(133,873796743799586950),(134,124804368777350),(135,14905419600110310195234),(136,873793445264703622),(143,107214464712872),(152,10846928735012546469894),(155,601708681680063045185370964088),(159,70126220951342272520593582),(160,1035923583082487942),(162,891425031574052344718624047174),(169,128106058088617),(173,1558304301049831483),(174,563008781655957551),(178,8486470643495065673878),(179,10994736881380184383498),(186,1053937981860438154),(187,4787228084062259559890915496788106),(189,16616688737389691836617105506075492358),(214,864792845160399020),(216,131954281685166),(217,3837386685927263756335),(219,69520134534379144305860742),(226,1288149352678916154),(227,11289920815357093109778),(230,10552618576337483726927),(236,134156727574675),(237,837769598330101906),(238,1089973376620331187),(239,1089971177462849682),(240,1089973376486105234),(247,16309330130),(262,1089973926376145066),(264,11585361481452877209647),(272,123617129618052973334986786),(284,968376736571383955),(285,11437823592292419944470),(287,68915671624570731414888598),(292,28790448157),(295,7121285487298574753916),(298,15089887040847405711394),(304,1116998273120706712),(306,11585037196439035723823),(309,7464236253309627766300575099322402),(314,69521167556555821282607257),(325,133605361377303),(339,623997044361407791257462661287),(341,139104060121269),(342,1396217599444312114),(355,1805998431794724930),(357,5111781311830436381587432015020166),(361,76473708765688922161709228),(363,1139547611030405333),(369,599232499111769452597506089134),(372,932356187030143111),(375,127008023109782),(378,1035941177416278150),(379,1049465171377447046),(380,1035945575865442438),(388,12175256455500821782538),(389,12175328519691929477130),(393,73148720008353628869181578),(394,1053955576194228362),(395,1053962173263995018),(408,623996742166819354150025224366),(415,247615514129579597171806781446),(416,2332724718724998253253191903821830),(418,8966135553199758000274),(419,891425031574052344718489354278),(420,282280555423349349677619757074),(422,68916704768357243050016915),(427,1089990970954121427),(428,981902380739747986),(429,599233709255209296722970951818),(430,1089990970819895442),(433,136904768495785),(441,6937183316948720518830955654995990),(449,118211594469399),(461,101167351849095),(475,968374537145409671),(476,856689267492555756559959015430),(478,157236001890329),(483,194620672491619),(484,76170960693835115746779183),(485,194621209395299),(486,1139547611231772903),(487,1117027414004367540),(488,16242229475),(489,16242262243),(492,36271648864090106494255138),(493,307042983687456028022492430370),(507,8043483036509415104559),(516,247610677356250354299502420008),(517,1414180314800414770),(519,132506655056073),(525,1117024664621465768),(526,1080992019110232232),(527,9150670557825929183400),(529,2454451368833296749082463522988054),(530,63145347830456800377844448818769518618),(537,9335169523211398766746),(545,69823878766432928606552258),(548,2515288693821595256373964144181282),(549,4464621031976145002552),(555,1135039063399416012),(556,1139544862251368620),(557,138554371817644),(570,1135043461848514770),(596,9298276039463033069783),(599,133605092679827),(600,921139219441970303187357696050),(605,38689869442725882091987023),(607,1135041812513849524),(608,10134487119),(609,1135043461982617780),(618,564557181985426464443366473896),(629,7627097173532180577970737516093496),(638,28992077918),(645,15053124196676699816000),(646,14351864145614343323654),(647,606654394809750490895757049882),(648,14315123789751604543522),(649,14942159955973048975366),(650,15089733908563463725062),(651,139104933011640),(652,4125806661722910743014263376384913609589063714),(653,7084382990303103352984),(654,12885680192),(655,19260629030),(656,3547451),(657,2596457948433337590067419230625852),(658,14499591230488700059682),(659,14794739135668052885538),(660,3449113),(661,423364206314962966),(662,3416349),(663,1139496478034772106),(664,1292603470189002812),(668,777499493317219479498777313327),(669,576512435457318934),(670,1769969634775760962),(671,14757976291497346990144),(672,1360143716006092842),(673,111829881547431942942285874),(674,37783396502000237560561704),(675,869297544769192109),(677,3219787),(678,9335079440223466700950),(679,163425616307353245215308726278),(680,3350827),(681,27716345894),(682,1139544311555612853),(684,51680200933398),(686,3547439),(687,11326751249810657181730),(688,9335151513212546351272),(689,9187577558973267345608),(690,1400683263504826418),(691,1914089222441615402),(693,10588949044705714552854),(694,3547447),(695,58829979639834),(696,38689869460746878073782314),(697,125358487199944),(699,1711436585998639164),(701,3350845),(702,1035908187906162790),(707,4722758331775112658969),(708,3547457),(709,7505115550093248009750285254524978),(710,157787099717679),(711,1787984033285242946),(712,15503900767),(713,1824012830304206914),(714,1089951383434608754),(715,1837523629186318402),(716,1878064824006098994),(717,139104596926637),(718,1080944184179867760),(720,10552618580187787690063),(721,7342227529734657007690),(722,3514703),(726,3514715),(727,4612167939325604257818),(728,702641815480746012),(729,3383639),(730,5821653248909044008821966588313626),(731,3449175),(732,3514711),(734,13356005721448725102666),(735,3948026620171897774106),(738,1058466323049701515),(740,1116972981198831736),(741,4722789854223926706202),(742,125903880405126),(745,3383655),(747,3449191),(748,19260629034),(749,284758551638698846532605239375),(752,15705358563),(755,8412557569709665771688),(756,3416427),(757,3948044634570071957551),(760,1121530463808585905),(761,7895913595215410634809),(762,1859759),(764,13651153631026661179442),(765,11142887389289694150703),(766,63144820480378256494269466650385809442),(767,70374046384198),(768,3121523),(769,24897773610),(770,3449203),(772,35063091961365645899743306),(774,4722789871267363643421),(776,623994323982922527991430635585),(778,38690238458685894813351992),(779,13208386729564038815814),(780,1441220604597854264),(783,391843957598208026),(784,50032745603094),(786,4722929494952654913596),(787,11585118278274758623261),(791,70375052943420),(792,3383667),(793,1292603466162077752),(794,28186771550),(795,28455207006),(796,37783101309035418944249882),(797,837771247530205330),(798,133604085973038),(799,1288079527045947421),(802,810742502202212376),(821,316946806196426588720887906342),(839,131953543487662),(841,601707171482019217629267410998),(843,837768498281513018),(845,864790096045736000),(846,9003105606939157643476),(848,927821796849270862),(850,963869287847886934),(852,981864992377716826),(853,14020088512500852465771),(855,12765570287405265018909),(857,139104597401773),(859,119858445148206),(861,8590680123),(863,11806492703664504242205),(865,1135006073687965820),(867,139104932528309),(870,74055672631994578025996458),(874,116009685147786),(875,118211392749703),(876,120410953146515),(877,1288077326143430681),(930,23287824478),(955,75260244465994681654190109),(996,133605361377478),(997,196819561537603),(998,14428987415),(999,3383583),(1000,9298276039460415529135),(1001,9335174031760842064066),(1002,576529478088925213),(1003,157236270161942),(1004,95668988403846),(1005,2941215),(1006,6899883994676097409106),(1007,3449209),(1008,3383599),(1009,13872496542763753201752),(1010,27717009502),(1011,4722911482202540408888),(1012,3481959),(1013,38689869460746878073749542),(1014,58035302106810055796457494),(1015,139104530301109),(1016,4464634545523806421080),(1017,2629935),(1018,1400682712608161842),(1019,3547423),(1020,166038806413359),(1021,12549709851),(1022,599235825281095878511418294406),(1023,4722875449008145686566),(1024,133603213631658),(1025,1094498968963309715),(1026,28723642462),(1027,1441222253865263145),(1028,8855139778499468304443),(1029,166033168457775),(1030,101167351095319),(1031,10552591572333918765150),(1032,4868362681491353136107567184994443),(1033,166033436925999),(1034,8965991420966902775942),(1035,11437526296992653131814),(1036,576519582283087951),(1037,837771247731761298),(1038,13577380165530571079721),(1039,73450729886136376067539078),(1040,129207314636939),(1041,139104596893867),(1042,562985691508981786),(1043,117660630597718),(1044,8486326530506415587462),(1045,105561438502976),(1046,1139547611231568050),(1047,66526762246199),(1048,102816283844747),(1049,75264635367611505137254594),(1050,963850593868234838),(1051,309520072913292916972581216285),(1052,3481935),(1053,3449143),(1054,563013729458290744),(1055,209465555558460),(1056,3383643),(1057,28413114401664562478006298),(1058,3416379),(1059,2580767),(1060,3121499),(1061,1134987379708313724),(1062,72539681625894415052931112),(1063,139103523373250),(1064,3481903),(1065,21542330406),(1066,2072805),(1067,8634112159971199967296),(1068,138552827412575),(1069,14362984543),(1070,107214867234971),(1071,423369154989801497),(1072,3383607),(1073,127007955009614),(1074,1292563883072208918),(1075,2810143),(1076,48384350666777),(1077,7600761188634916823101),(1078,576512432504389670),(1079,576517383460937775),(1080,29058523174),(1081,109411771653779054783848495),(1082,3416445),(1083,3514655),(1084,8412557571358463312011),(1085,3468384250458057949206),(1086,7158178974345274146950),(1087,14430003350),(1088,132504104665263),(1089,9298248970029465772060),(1090,1139547611231699122),(1091,576496490458243110),(1092,3416411),(1093,117659489149014),(1094,136352327803005),(1095,62128715735100),(1096,1139547611097219256),(1097,139104933011688),(1098,136352327802993),(1099,2744607),(1100,549957784193497929607120731413282958934050),(1101,1135039057694302232),(1102,117659421892654),(1103,15369683039),(1104,113261375381550),(1105,14631485535),(1106,14362894431),(1107,8929260079443331440723),(1108,1134992872366907451),(1109,8486340029205837258813),(1110,8929061886975671803965),(1111,8670811988390866796691),(1112,136354072559711),(1113,13208413754460270542886),(1114,136353267253343),(1115,136353804124255),(1116,576512433712463894),(1117,599232500292500697545736077446),(1118,8590704662),(1119,9298212923639857995875),(1120,16711983288),(1121,3481969),(1122,3383659),(1123,94905289007684416478355482),(1124,1116994424628682904),(1125,8486484158686758821927),(1126,12550750259),(1127,8966153571994233585811),(1128,1135037413930401964),(1129,8929066406522781909138),(1130,16174989407),(1131,3505174140969902555162),(1132,34760565381055563587575855),(1133,1135044011537268948),(1134,29922832695026112912244742),(1135,2170465435547780508135207559380998),(1136,3416435),(1137,1670866251771428886),(1138,35063091988392191935791142),(1139,21139505174),(1140,9150639008432972570679),(1141,1139547611231699154),(1142,562985691509047338),(1143,2580783),(1144,9150404801458388541468),(1145,1116998270905163831),(1146,132504104665257),(1147,9150639005139001606187),(1148,7932676471277591683151),(1149,8634040046849878351919),(1150,8043483046404751335483),(1151,86447051503473951885164656),(1152,31133455732197912253612054),(1153,175929981149239),(1154,544965794837250073),(1155,3481963),(1156,11585073225236054728730),(1157,13651113095329869389874),(1158,16980476021),(1159,13577943119332551565416),(1160,11142887382686181580847),(1161,13355960682153647882282),(1162,117660697673751),(1163,14698438810),(1164,1711436585461702716),(1165,1026919682631098536),(1166,1053945129088696492),(1167,118211393167510),(1168,69955552220664109067963232467118645286),(1169,8929210537655118815371),(1170,131954280882240),(1171,1094495120404332698),(1172,1026941125792432322),(1173,102816082534539),(1174,7084252354570109820987),(1176,73148092724462486729998470),(1177,118211594117267),(1178,9298280542513307353300),(1179,125359024046274),(1180,7158178974346683564166),(1181,15201238581770946707551),(1182,131956025802831),(1183,1094477526070509718),(1184,1094477526070542490),(1185,950361788171845811),(1186,481918149437284378),(1187,1080992015553249452),(1188,157792468361263),(1189,968389381491990684),(1190,1094495120404373705),(1191,136905573867689),(1192,133605361377430),(1193,131953072922670),(1194,133605830647955),(1195,136904768422005),(1196,16309305557),(1197,16712106153),(1198,120410617782426),(1199,16174006318),(1200,1094498968359362743),(1201,2842911),(1202,1878135743378858044),(1203,1292591923034972189),(1204,3948044634570608992298),(1205,576512435457507354),(1206,102816082509963),(1207,247615514018881117781284241414),(1208,1099011915513651410),(1209,1292566082363932698),(1210,423369154989801494),(1211,282282369181081190045405478946),(1212,1657391190910009385),(1213,2454431560583041301546289728946210),(1214,1441222257623441433),(1215,1558304301049831453),(1216,66526292623385),(1217,134702725243050),(1218,1288081174434127894),(1219,1099011914909311159),(1220,133604756594739),(1221,9187573052623585460403),(1222,136902688047273),(1223,517963990832963609),(1224,70375052623894),(1225,109412029908202684592807978),(1226,1035925232752582790),(1227,27918336094),(1228,563016481593081916),(1229,23287521309),(1230,576529479565672542),(1231,576512433712496696),(1232,136905506611381),(1233,4722789853673566847002),(1234,1950127362490695709),(1235,4722789852024635015190),(1236,1558304301049831450),(1237,14430126215),(1238,1121531013027602608),(1239,131953609793590),(1240,8486470663288825381058),(1241,7342742365850772844723108072390698),(1242,623996742240588306150480822446),(1243,8486331036855090659496),(1244,20268277807),(1245,1035943925054292115),(1246,13208413754460270772294),(1247,117660630597727),(1248,1396163716999209010),(1249,4722929496602325123176),(1250,136905574195431),(1251,1121502422369616022),(1252,11585037213481465954351),(1253,1080992019110232231),(1254,1026919682966642856),(1255,896342341883292443312474710090),(1256,9298276039463033012434),(1257,190221619183645),(1258,8043622687134687838346),(1259,869297544769151130),(1260,136905573802167),(1261,68725785501725),(1262,116011027546259),(1263,113261912399926),(1264,133605831123122),(1265,47832514355250),(1266,5302149146),(1267,1103484724587069579),(1268,1116992773347090489),(1269,123617277192009961460531234),(1270,1504311683257589834),(1271,4722848419712927916061),(1272,1058448728716075162),(1273,873792346357121158),(1274,616566683747336337236870029377),(1275,1094477526137757862),(1276,5111736737223424314317511305388057),(1277,70375052943416),(1278,11142315362309506523183),(1279,923337983531655222),(1280,12953452601),(1281,133603213631642),(1282,14161502355),(1284,1135041808822624435),(1286,1950129011758170168),(1289,3800425643785433858070),(1291,118210990096519),(1292,2535600816102142132265419658395682),(1293,136902151168176),(1294,8929061901822569136274),(1295,12549775387),(1296,3039579),(1297,13355960682703672369226),(1298,14020102025498824941675),(1299,1089990971021230278),(1302,68725785501755),(1303,19193847863),(1304,68916704772860842610278535),(1305,76473745663672971553325268),(1306,129205166907531),(1307,576512433712488477),(1308,1288081174165667865),(1309,7121285486199667286183),(1311,1089998118048161993),(1312,1504258906229694538),(1313,1135044011537268964),(1314,1135044011537342665),(1315,41875732786451682312077987517155360936),(1316,136904768495769),(1318,1090000867967975594),(1319,12322906978081263181894),(1320,4722888963654916227154),(1322,139104597450925),(1324,136904768413865),(1325,623997044361407791260415721672),(1326,73450729886136926427553966),(1327,1085497268139204793),(1328,1089990971021189321),(1329,13208413748962376736809),(1330,14020102025498287628317),(1332,136904701452486),(1333,1094492920844198035),(1334,8965991420965225054342),(1335,2089335797133173826439968242941962),(1336,1089970077414260850),(1337,125357748928669),(1338,819754099772031030),(1339,133603213615274),(1340,133603213394067),(1341,1121529913046163637),(1343,12550750355),(1344,29058523178),(1345,19193880605),(1346,4722884455656772526159),(1347,1103514961828012178),(1348,968382784556294282),(1349,1914091971288039519),(1351,10201325592),(1352,873796744135131270),(1353,8966135548799832473746),(1354,1094498968963571890),(1356,69823878766432928203858114),(1357,599232499111764944048062873734),(1358,226507516026905),(1359,13651113095330943262802),(1360,111829918476942290041921591),(1361,15369437304),(1362,1139543209024053425),(1363,132504104665261),(1364,128107534688406),(1365,1974499),(1367,76473561182725832682512568),(1368,4132521078658400092226),(1369,170158963913317241869693041469126936248326),(1370,8412544060560386654376),(1371,584376613956038117154964471947),(1373,13651113095330943262770),(1374,1139547611231772898),(1375,113262180835386),(1376,13825851438),(1377,927843788289327131),(1378,1080966175620202523),(1379,1135039056150757441),(1380,1135026967093543067),(1381,9187577560622870315190),(1382,827016490278240978391689519178),(1383,131955221332032),(1384,8412584591307564245127),(1385,564559297937638673671957897362),(1386,131953878229050),(1387,133055538421906),(1388,16242073755),(1389,1139547061408899245),(1390,1139547061408858292),(1391,623996742166805818611863011478),(1392,9150454355355390812312),(1393,1139547061408850093),(1395,102816753819818),(1396,1080944184179867727),(1397,981870491076804751),(1398,1099011912761753775),(1399,75264598433585463513677980),(1401,131955221282874),(1402,102266326360122),(1403,8634062630277010899082),(1404,19193782298),(1405,73148645725928042867335277),(1406,102815948292235),(1407,139104597450929),(1408,1080983767806246939),(1409,139104933011692),(1410,8486321992267675230262),(1411,247615514129579598823825883142),(1412,113259899133976),(1413,76473561182699992212930731),(1414,131957099675727),(1415,131951864963100),(1416,131956026753114),(1417,15369617521),(1418,138553096478876),(1419,1139542662825058485),(1420,968389380820631698),(1421,41875732786451682312077986967466729646),(1423,58829979639837),(1424,1657391190910009447),(1425,1121528814205739184),(1426,139104932954293),(1427,139104932995241),(1428,136902151110825),(1429,576512433712455705),(1430,139104932602037),(1431,1067478468093370536),(1432,599232500292500700848365093064),(1433,8634040080387332194393),(1434,75264229494205887253414082),(1435,1121502422369714342),(1437,9150404799260976144438),(1438,74959009283906837427200087),(1439,136904768495799),(1440,134704335896755),(1441,8597218684474540802242),(1442,106115221545133),(1443,8929061902373466046630),(1444,1121514518809747640),(1445,19193880635),(1446,15705137307),(1447,9298276039463032750258),(1448,563013729458257949),(1449,76169189346970352755343389),(1450,13208386729564038815782),(1451,106115154485424),(1452,108202698242195238399959087),(1453,599232499111769452597506064552),(1454,9298194954321929101383),(1456,76171514069136283052466355),(1457,126457662546022),(1460,2028374673607142817089751238328326),(1462,9150639029324163661929),(1464,1116991675178483832),(1465,9298249001915302977622),(1466,13355924648408021327914),(1467,102815746875531),(1468,1121528811319910573),(1469,12550594707),(1470,1053945129424298158),(1471,132504104657065),(1472,968375087236792473),(1473,76171477315281164759933111),(1475,1135043461781430389),(1477,117657945169943),(1478,842274847426166951),(1479,56524108186546687029100686),(1480,463045494264190460142392926347),(1481,133057014775922),(1482,124806650757288),(1483,8412557571359201657000),(1484,8412526040113757872262),(1485,1135041812513841332),(1486,9298249016208954138736),(1487,869295894897713319),(1488,1026923531458674856),(1489,9150404784419448447030),(1490,106115221545129),(1491,136902151102633),(1492,623997044472097268399620260040),(1493,74055672537389847249354898),(1494,113643749955257346237980728),(1497,133605361377415),(1498,1094477526137757831),(1499,68915671629080378624761991),(1500,9335169523209788121261),(1502,963886882651070610),(1503,842270998262898835),(1504,102816619511955),(1505,76473708765688922161709233),(1506,120410617364555),(1507,968375087236792467),(1508,601692661014597149105469227034),(1509,1121528811319910569),(1510,309521584070648513799190732860),(1511,11437499272096421175318),(1512,119856968753176),(1513,113259898986520),(1514,1053962168162705475),(1515,1053941280395296874),(1519,927840490828922958),(1520,8486430115490425069607),(1521,6604510890821396422682),(1522,233653402034223),(1523,119857236893723),(1524,1288149350665142331),(1525,34760565385583354819829839),(1526,139104932995265),(1527,3039519),(1528,579421830598534488294473220143),(1529,1139547611231748280),(1530,8486484121854260568154),(1531,481935193209790486),(1532,139104932962536),(1533,8633913996085943459883),(1534,837755298705260571),(1535,963872585039691799),(1536,117659959230487),(1537,1878059874593136669),(1539,1035926881885814886),(1540,463922442357039129),(1541,69520097501235421798391855),(1542,50030933491741),(1543,9150620988537844391975),(1544,58829979476015),(1545,8929278036666497851439),(1546,1094502817254269129),(1547,8590581786),(1549,10551960980966120595481),(1550,1139544311555645621),(1551,1094503914618151085),(1552,157786026164253),(1553,8043708243427744768027),(1554,2040037),(1555,71335035883305434088595595),(1556,11142887389289425362991),(1557,136355549028417),(1558,576527279065669687),(1560,118211594313875),(1561,23287521339),(1562,247607957310063223079140941863),(1563,13208337187768711438383),(1564,1666447868389384290),(1565,1914089222441812010),(1566,15975704609036243050543),(1567,1121530463808970936),(1569,963872585308356635),(1570,136905372786872),(1571,19194404886),(1572,981902378725490711),(1573,117659489140822),(1574,136905506693301),(1577,21139939354),(1578,16980295775),(1579,119857237680263),(1581,1103507265045233832),(1582,9298275991627162460221),(1583,1288142753595351118),(1584,1080970025723404462),(1585,11142950439684209049647),(1586,51680200966170),(1587,6604614492306805293111),(1588,13208332681419566997542),(1589,126456924520550),(1590,8855491110951476633678),(1591,9150512902143969075257),(1592,810742502202245148),(1593,8486204883282321530908),(1594,1080962878159519856),(1595,65889777961274711371776040),(1596,9003105606937009922230),(1597,76473524262190247566491804),(1598,783696710819627063),(1600,8633945489401927565418),(1601,601707776203323071159241900200),(1602,1139544862251368629),(1604,11142887376095554420783),(1605,8855491099955487432747),(1607,157235464855581),(1608,138554572914812),(1609,981883686357368922),(1611,131955221004312),(1612,8855473044873370263623),(1613,139104932520117),(1617,1288168042363060315),(1618,9298240005716868702286),(1619,6789212565475876470904),(1620,626472924476817994559859818664),(1621,8965959893569615552647),(1622,8486484144393913065499),(1623,4722929496602325114974),(1624,1135026965348057115),(1625,10588854486707537928221),(1626,76171292807289889076207766),(1627,4178562653427602455024767401844762),(1630,9298212957725321977899),(1632,616566985831122729758635704488),(1634,1085497268139204781),(1635,42041764588987667476736490867946487958),(1637,4612167936026263920666),(1638,1139544862251368625),(1639,106115221495975),(1640,8486371569801828384942),(1641,41377130281440345853462480665695289490),(1644,76471679376112044857458838),(1645,594267439663541774738837168175),(1646,1080994214576505000),(1647,981886983817609243),(1648,1121528813870129335),(1649,134156727894211),(1650,1035937327380496551),(1652,10552519480648845975574),(1653,66196326490279354777616518),(1654,114856808282398597606752316),(1655,1139543762806513837),(1656,43433863725078),(1658,175929444278328),(1661,9150548933144977547322),(1662,9297861642867312123931),(1663,1914096369670127719),(1664,1288162548965933170),(1666,1121502422369706153),(1667,8486484108109022879815),(1668,981870489264439355),(1672,102816284025007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c04a839906fd 0x2b62068c8a30197 0xe0401480d5127e 0x32c068809506fe) (w 0x3461df877a8197 0x1c2c3be86390cf5 0x216406ac3bf1886 0x2c6a179c3a5074e)) (q (w 0xbcc0684639848e 0x11bc44e846708c2 0x291c28e492f90b6 0x290c16c89f50832) (w 0x315442c83a1074e 0x119c2308a030746 0x227c42d846b08de 0x32e0658009125e))) (q (q (w 0x30941a582ed1251 0x32c04a837f0702 0x24a645180cb8012 0x27d61dd83c10ec1) (w 0x24a404a838105e2 0xe9c63d40cb8196 0x11ac23780cb0662 0x3342178c92f10b6)) (q (w 0x134455d821b036a 0x100c545861b0c0e 0x1de43bf877d087a 0xe941df885916e6) (w 0x13ec237846b05e2 0x118406880cb116e 0xe6450142f190b6 0x19ea198c92f12c2)))) (q (q (q (w 0x10f414d844b0be6 0x1df462a8859179a 0xcc41df87790efe 0x118406880cb116e) (w 0x1784178851d10b6 0xbc65c18bb48197 0x119c42d846b0195 0x25436b40cb90b6)) (q (w 0x1d922f9c0cb0663 0xd2c51846078782 0xd2e00489ab0702 0xd2a30dc3c10ecd) (w 0x2542f986070746 0xf043b540cb8196 0xe761ce83288697 0x228a2f9c8a911ad))) (q (q (w 0xeec3c446d78196 0x24a61dd879291af 0x32c4fa83310dad 0x1b5e1dd87868197) (w 0x27d2497c46713e9 0x3ec4df4a0788c2 0x26fe065809913ee 0x53427083a5169d)) (q (w 0x26fc0a0820f022a 0x32c4678099014a 0x520a0c5e108de 0x13ec2ce884b144a) (w 0x26fe5a98670829b 0x32c44e881f05e5 0x216c0a080d108de 0xb620a0c85b08ce))))) (q (q (q (q (w 0x274442e8a0b9692 0xe941d183a1074e 0x32c1058ceb124e 0x258424e880303de) (w 0x283e1a7837f069e 0x12a2508c3c10d41 0xe941d183a11416 0xdfc1058a11001e)) (q (w 0x32c401849d141e 0x1dc2254c34f03de 0x22a441e48038782 0x2cfc10d851d137e) (w 0x11a44da483d9692 0x171424c849f107a 0x200c60a89270192 0x1f241d082d905ca))) (q (q (w 0x12bc0868311074a 0xb142f083a30196 0x5041a781ef0952 0x1fdc62389268193) (w 0x137c45a89bd0bba 0xf0c064848f0416 0x186c60a807905b6 0xe8416c82e50696)) (q (w 0x32c257810d0622 0x17841d1837f0f92 0xd3c0f784a9058a 0xeec35440c98282) (w 0xacc1218ab68283 0x3f401f804919a2 0xacc1218c2689bf 0x137c19480fd19a2)))) (q (q (q (w 0x2442aa83b309ee 0x228c049814113ea 0x137e1f280cb0192 0x2cfc59b8b151395) (w 0x106452c455581f2 0x6c40c3800d107b 0x12401f857308ae 0x20f440849bf863e)) (q (w 0x3f41d88a7308ae 0x26842aa89bf0652 0xf941bc84df136a 0x24424b849d13c2) (w 0x24c0a0800f13ea 0x178406580c91146 0x137e1dd878c88af 0x1b4c3868be71289))) (q (q (w 0x2aba408c3bb0f16 0x124407e89f508ce 0xebc42782e506f6 0x11bc22b820b0766) (w 0x3c4fa809108ce 0x1b5c06580930282 0x17ca41ec0c91146 0x17ce1dd870d17ce)) (q (w 0x1c324d0c92f0bc1 0x3e41dd881111fa 0x1e2c3eb87149023 0x112c2bf843d0f9e) (w 0x204428e82370562 0x82c24884dd1162 0x13ec237845703aa 0x2f4426f88d700f2)))))) (q (q (q (q (q (w 0x119c41e89290122 0x112e06488a313ea 0x204422bc5f30a39 0x6d41728a7308de) (w 0x112c24e896106f6 0x50400789f508ce 0x24a436b80cb0126 0x268406488a3107a)) (q (w 0x2044494444b8192 0x11bc65a8810907b 0x6d42f948119252 0x32c237881f1052) (w 0x213c53988110a3a 0x112c43f891f0dae 0x112e23380c91146 0x17ce0eb83530939))) (q (q (w 0x326064844b13e9 0x352225c3bf1069 0xe9442c83a71262 0x344451844b00be) (w 0x11bc44e80cb0192 0xefc3bc405f90b6 0x20461df877c81ab 0x32c44e81b705e5)) (q (w 0x216c23780d11146 0x119c065844b00be 0x3ec04c405f90b6 0x32c413846f1536) (w 0x216c18789230016 0xefc06488a300be 0x4c1a6837e80bf 0x24c2a642f3923e)))) (q (q (q (w 0x27d436b81410026 0xd3602f80cb074a 0x2a7c16d833506f5 0x188c2e98631137a) (w 0x12840a6844b878a 0x32c00a859d1096 0x24459b80fc829b 0xb2448f8a890216)) (q (w 0xe9c5218a5b05f6 0x28440a685c90742 0x32c2ca857d0b9a 0x1b641a6805f0192) (w 0xeec3c5414d80be 0x6d441e84568afb 0xec42378829036e 0x32c4fa86d705e6))) (q (q (w 0x5041a6805f0126 0x28420a6c14d0196 0x17c06586d908ce 0x5360a6892f029a) (w 0x1b8c057858d01d1 0xbf20dbc71d0d1a 0xb8c15a42f38836 0x454121827b05c7)) (q (w 0x13402180fd05e6 0xb941bd832915b2 0x53400780c905b2 0x1aaa021c05f0122) (w 0x2e1c3d2834d8896 0x1e743d087990f52 0x32402184578f2a 0x291c31c404380be))))) (q (q (q (q (w 0x1064194804d01fa 0x309416c893505ca 0xe9400780c90086 0xe841d1814d061e) (w 0x10e02f8091074e 0x2e1c3d2844b09d9 0x1ea421e87a109f6 0x1e543ce8799184a)) (q (w 0x10c48f82d9009b 0x17c06483a30742 0x10e1d2814d001e 0x1da2187c3c10ed9) (w 0x12841a6444b8782 0x13b43008a9e869b 0x276407e458d89f6 0xcd4048858d093e))) (q (q (w 0x10f45218b431552 0x3c1d182d9074e 0x22d430383a1029a 0x112c064830f069a) (w 0x186c1a583a51006 0x18aa021c04300be 0x165627d84ed19fe 0x3f408a824305c5)) (q (w 0x1141cf837905e6 0x186c2ca843b149a 0xe8c16c83a70696 0x24430383a1001e) (w 0x11a400588211536 0x22d425080cb0622 0xe9440180c9061e 0x17c0a6804308ce)))) (q (q (q (w 0xc461238cd285c7 0x3f22cac4fb1385 0xb8c52184190622 0x11a44108a9b0122) (w 0xe8c1d083a705b2 0x10c2338607074a 0x3c02f80c90196 0x213a021c14d0016)) (q (w 0x298436b814d001e 0x32402f804313ea 0xc461dd878e85c7 0x22c4171834d1251) (w 0xc4426f88d700be 0xb8e021857d0192 0xb8c2b1884f1751 0x298436b814d001e))) (q (q (w 0x324021805f13ea 0x10e02189f508ce 0x17e16182bf06f5 0x32600780130281) (w 0x216c0a0c4610085 0x2b0c47388c6829b 0xf04171c6790e12 0x32c36c87fd00f2)) (q (w 0x117422584631142 0x10c55584a91006 0x10660a0814d13ea 0x12040d6827501f9) (w 0x72404e841716fe 0x9ec0b5845b04f2 0xe9c16c8419019e 0x118c1d283a30742))))))) (q (q (q (q (q (q (w 0x3c303804308ba 0x5344fa86d91422 0x11ac021c0cb0282 0x33d20a0c85b0197) (w 0x332c384414d90a6 0x112c1e08ac30cf2 0x17e40da82791006 0x2b6435586230c62)) (q (w 0x1f241bd830f066a 0x10c02f82d905d6 0x112c1a586070282 0x200c1d383a10746) (w 0x28420d6c0cb074a 0x1c2213ac00f0026 0x6b445044178782 0x32c021846d08ca))) (q (q (w 0x290a0d6c0cb116a 0xb6417584110f92 0x17c1d283a30742 0x50402181ad184a) (w 0x10a065c0cb13ea 0x1bb2021c0cb08be 0x9d2065c0430782 0x4841ff41418012)) (q (w 0x3ec28e41ad8802 0x8b41138bd304eb 0x1e410143c18196 0x12a628f80e88833) (w 0xefe02183bf0ddd 0xeee02183bb0de1 0x8b4113827517a1 0x2406442758776)))) (q (q (q (w 0x10f42c6861a8193 0xd2c19a849f0822 0x29145a484dd09c2 0x200c18783c1116a) (w 0x6b4268451f8436 0x18a42b687df040a 0xe0435580790c5a 0x13ec22f82eb0696)) (q (w 0x200c250844b0196 0x118c09588a0835b 0xdec03c82db1202 0x172630d80cb06fe) (w 0x1574231880b1141 0x172419a8a9f0c16 0x1284065834d0696 0x186c1e283a51006))) (q (q (w 0xb641d281ad0896 0xe8c0a086070742 0x6fc3fa8bce835b 0x127c26e88d3082e) (w 0xe6403c83c50b1a 0x10f430d833506a2 0xd2c2088b431552 0x6b445a8a45126a)) (q (w 0x200c065830f0086 0xb64225851f07a6 0xe8c0a086070742 0x159410341ad874a) (w 0x228420b812b037e 0x186c03c846904f2 0x12fc2088aa903e2 0x138419a8399093e))))) (q (q (q (q (w 0xf0445a8b4909ba 0xb64065830f074a 0x181c1d083a30282 0x22ca1e9c21b035a) (w 0x228409582050f9a 0x184c2b685d308d2 0xd2c20184d10c3a 0x13ec232861b08ba)) (q (w 0x12841e981ad0196 0xc3e18783a51006 0x24ea20bc5410195 0x105c0aa84390876) (w 0x8142b4886110a2 0x1e423488a10256 0x2aa430d83d1072e 0x24d41a584111686))) (q (q (w 0x32c18788b5148a 0x50416c83a51006 0x6b430383a10746 0xd3437c41ad87a6) (w 0x1bec38086fd0dee 0x25c07d851d044e 0xd441cb8329003e 0xb64172891f06f6)) (q (w 0x17c235846708ae 0xe8c1d2804308c2 0xc3e26281ad0742 0x1bfc33787770df1) (w 0xf4602186fb0e02 0x1b8414d8c0f110d 0x10c27d87c70d16 0x1a1441b871487a7)))) (q (q (q (w 0x105e2ca843d0f6e 0x184420b81b70f75 0xf4c26e849f04f6 0x147417e840107a2) (w 0x7c04b80fb0fb2 0xe64235846f0652 0x1e419a8351072e 0xb9448f846706f6)) (q (w 0x1184551805f05b2 0x6b41d383a50086 0xc3c0dbc3a30742 0x2bec38e430f8436) (w 0x3a44418479015e 0x230c13f84d10c22 0x16140ef87cf0fbe 0xac408a857f0b06))) (q (q (w 0xbf426284010836 0x2943ec851d036e 0xca400f809701f6 0xd441cb839908de) (w 0xb9448f837b00f2 0x11ac233804d05b2 0x10c27d846100be 0xe9c1d083a3074a)) (q (w 0x2c62026c1ad061e 0x27440308b49014a 0xe941bf8043152a 0x7bc1d083a305b2) (w 0x50455580e9869e 0x262426841ad809a 0x174c2b686130406 0xf0420189bd0bba)))))) (q (q (q (q (q (w 0x2b020dbc0cb09f6 0x86c480812b0bea 0xd2c0db88b51692 0x1e407483c3035a) (w 0x186c16d80cb06fe 0x50416c87c905d6 0xd3c0f783a10746 0x253416c40cb809a)) (q (w 0x32c02f834f03de 0x1361d083a3009a 0x1342c840cb91aa 0x227409587fe81d3) (w 0x3a406a840308de 0xefc27d80d1087a 0x22dc42d83a510b2 0x119c02680cb1022))) (q (q (w 0x29a2065c04d10b6 0x154c49d40e985ce 0x10f4237889d0256 0xefc06884611022) (w 0x3a406a83a510b2 0xe841d182d90196 0x13442d88a5113e 0x136026885b08ce)) (q (w 0xd3446b40cb940e 0x15f406584df08d6 0x213c49483111162 0x32445189f514c2) (w 0x24ba068c04d0dae 0x213a068c0d1009a 0x13ec30a40d585ca 0x125c0da866a81d3)))) (q (q (q (w 0x13ec13a80e9093e 0x4ac458840301a2 0x13426f843d0776 0x3ec2118a8e81a3) (w 0x21842bf8cf50a3a 0x247c03c8275040a 0x4ac0688929109e 0x11bc46b85e10d6e)) (q (w 0x27d406584df08d6 0x22c406483bb0dae 0x119c026857d1146 0x158a065c04d13ea) (w 0x202c1dd40d19752 0x13b4316855d009a 0x235c35b843d093e 0x11ac23784df0ac6))) (q (q (w 0x27d427d857d08c2 0x32442789290196 0x27d4233804d0dae 0x145c58a40c9809a) (w 0xc5a074c0f7014a 0xc00f832908ce 0x29ac48f80e9012e 0x32416682e514c2)) (q (w 0x228c06589f50086 0x277c37d4043809a 0x326016850c809b 0x2462065c32f0f59) (w 0x17c54c41418536 0x146c24b41ad8f92 0x23020dbc4dd12b6 0x9d608e811704ba))))) (q (q (q (q (w 0x1c5438b81410e39 0x1d4416c42e78ce2 0x4c549430f8f3a 0x2b2a188c2c50586) (w 0x23cc37343178922 0x141427f87c08697 0xe5e67e8792869b 0xe021ddcced0f15)) (q (w 0x1e2a011c023003e 0x15fc0af87cf1696 0xefe28182af104a 0x19e433e89a90d09) (w 0x2114444826f0522 0x10c5f38ce90a66 0x1a845fb86a88783 0x5603c8095002a))) (q (q (w 0xf4627f85010f7d 0xe421e9c0431179 0x192a20bc043017a 0x3e407b87031656) (w 0x258c20b441b8086 0x10c40244238fae 0x2f5c6088c928897 0x21bc3d544578356)) (q (w 0x2be225fc0430df2 0x137e2e387f7017a 0x143605e84fb9352 0x210a28dc0430e89) (w 0xc0c02180b30522 0x56e0ad878c8a3b 0x19c4173884912fd 0x2f8c5e4451f8e2a)))) (q (q (q (w 0x89c4d245418086 0x1e41e0455389fa 0x16b4357833506fe 0x2b04463815f0aea) (w 0x19e4611876908c6 0xf0602187710ec2 0x2fc45a581b50b69 0x231c4238be88acb)) (q (w 0xe422b4c04317ce 0x117c4d883351866 0x15d60218b15017a 0x15d43c585690cf9) (w 0x1eea2b4c4631582 0x15a43c9839709f6 0x16ba1cbc45d0782 0x1d843b48723017a))) (q (q (w 0xefa1e0cac10ee2 0x143439680bd050e 0x1e2c0ae8726877f 0x3e41e083c9077e) (w 0x117413184631582 0x10c516415d872e 0xefe19a8818872f 0x26a21e0c3031085)) (q (w 0x30cc20b43c992c6 0x15a63a2841689f7 0x110a2bac33509f5 0x10c291457d83de) (w 0xa4405985408a47 0x163648388728b0b 0x265c2c488750bf9 0x89c30c459189fa)))))))) (q (q (q (q (q (q (q (w 0x150605e85408b2b 0x16be08e83df169d 0x8122dac35303b5 0x1aea115c22b024e) (w 0x16422e4c15d07a2 0xa1c35387850e7e 0x1e443c683d10086 0x306c07d86568b23)) (q (w 0x1bc407c80430cfa 0x10c27e87f700fa 0x5741e885910e4e 0x2cd426c45918b92) (w 0x17261d683b1184a 0xcd41bf80790fd9 0x22242a08287082e 0x15060218263132e))) (q (q (w 0x17363b58cb70ed1 0x1ed43438c8b0a39 0x18431d451d84c6 0x174e1bf8b49093a) (w 0x2f44d8850f0ac5 0x143e0218c25162a 0x1cba2eecc250ac5 0x1504300c5010a06)) (q (w 0x10c3f2454182ba 0x11b42b280768c0f 0x170a2b2c043017a 0x1a144d4843d0b1a) (w 0x15942e682910a3a 0x1dc0ae8465017a 0x150407c804308da 0x13641fa84948acb)))) (q (q (q (w 0x148410884968b1b 0x26a42f585c70786 0x16d2108c0bd0606 0x137424a849704a2) (w 0x3e458a45cd93b2 0x158e61285630bd7 0x1554305c07f0cdd 0xcd45a084230c82)) (q (w 0x143c4d8829101f6 0x15942b18263162a 0x3e40ae85910a82 0x10c2b4450f8a82) (w 0x3e4232851c8aab 0x1dac2a0846d00ee 0x10c0ae850f0a02 0x168419a8cb28a3b))) (q (q (w 0x98c58a86871362 0x3e4021815d0ed6 0x150428785010a3a 0x14762c6837a8a1f) (w 0x143e287815d1621 0x150640c84650f75 0x4fe270846d027d 0x5760ae850f1921)) (q (w 0x76a1a6c34d0f8d 0x56c3da450f80fa 0x158e18185bc82b7 0x1eec2f083bf13a1) (w 0x5741d98d08877f 0x2f9c4c845658086 0x21dc5f38af88ad3 0x1dba2c6c043100a))))) (q (q (q (q (w 0xf022c8c7230a0e 0x1ee447b80b3050a 0x10c13185070d16 0x1e4428387268783) (w 0x2254615872e8c23 0x2d2c1e4872c8c2b 0xbb404743c18782 0x2f423183c08793)) (q (w 0x15942c886110c2a 0xac21e0c15d0766 0x269c373456593d2 0x127230dc0430696) (w 0x18761bf8a9300c2 0x3b2314c0431a11 0x14ea315c04310ca 0xe4419a837f00f2))) (q (q (w 0x10c05e89971112 0x14ec22e86148a77 0x10c51b453b8782 0x18c622e893c8c5b) (w 0xf0429d86398ec2 0x14ee04a8a168783 0x3a424b820b036d 0x213c2088aa90bc2)) (q (w 0x12cc26c8c250a2e 0x19ae0ae83c10c77 0xa1428486331309 0x108c393867d0f1a) (w 0x213c2098aa900f2 0x86c25984d9184a 0xecc19a80430a2e 0x136433584651686)))) (q (q (q (w 0xf060ae83c10966 0x1e343b582110f69 0x203c0af82708c67 0xe442e387f70a42) (w 0x19ae0218263017a 0x2f9c5f4884704e1 0xcd4335878b02be 0x178424b8495036a)) (q (w 0x10c231807708be 0x125c1a9850e8cd7 0xf7c0f787a50a0a 0xeac427830f023a) (w 0x76a0f7c043075e 0x143e1bf84990116 0xf04335826303dd 0x57c4b441ef82ba))) (q (q (w 0x1dbc282876a8d53 0x1ee428287b48d57 0x1e44282878c8d6f 0x2bb42da84948daf) (w 0x25a2dac46d0bc2 0x126428786d980c2 0x15a2287c37f1356 0x8443c845698086)) (q (w 0x15a428286ab0d6e 0x1784175838100f2 0x143c1a981db092e 0x98c2da80770c66) (w 0x17820edc043190a 0xb3424a82118afa 0x27b4179450f859e 0x170c41c8aaf0486)))))) (q (q (q (q (q (w 0x10c16684170606 0xf0c35480768ad3 0x16d6021849715da 0x57c03b846d0ad1) (w 0x14842da81b504e2 0x1b5c05e84170b8e 0x1aac35b850f066a 0x19ac0f781db00fa)) (q (w 0xecc02183c102ba 0x54c24041db82ba 0x6a422b4153883e 0x76c25c84f702a6) (w 0xf040ae846300ee 0x1fc29541538086 0x1bc432b815f0256 0xcd427d878b0f12))) (q (q (w 0x103c07d85e10c3a 0xf04231807702a6 0x1e2a0a9c04304c6 0x2d0c19a84fb07ee) (w 0x5400681a90902 0x12bc22f8b7f198e 0xf04231807702a6 0x76c25c84f707ca)) (q (w 0x572006c04302ba 0x560ed83e5109e 0x1d820a9c2110c39 0x105a0f7c5550b1a) (w 0x7bc35586d709be 0xb341318153066a 0x1adc28686d683df 0x540f7807d0d56)))) (q (q (q (w 0x76c25b83c1001a 0x5741d9804302ba 0x1ec428287ac801b 0x4ac23b86fa802b) (w 0x14d42eb83f107d6 0x1e416d83c301e6 0x98c1bf837b0c3a 0x2f400a85750086)) (q (w 0x1dc23286290dae 0x10c006845d08d2 0x28a0edc15d0766 0x9520f7c4cb0992) (w 0x37c2e8828d0512 0xfbc1f581250796 0x1ad4343866103de 0x175c19787bf0f36))) (q (q (w 0xc04182852d0a52 0x18844f285330a6a 0x24416d80bd01e6 0x120c1bf837b00f2) (w 0xecc2ba80430d56 0x119422e86d7002a 0x11a403b81db00fa 0x5741e0800d0842)) (q (w 0x1fc315400d8086 0x76e34782b481e7 0xfd416c836506f5 0x2c0c2f083210822) (w 0x17341288b950d66 0x145c61284d912b6 0x98c1e0800d0966 0x2024397400d82ba))))) (q (q (q (q (w 0x3602f800c82bb 0x1c8a108c0430c5d 0x240c37c4305855e 0xc1440c87b90e5a) (w 0xf063058640860b 0x10c27e85890609 0x1f1c2838734860b 0x7544da43f5911a)) (q (w 0x2c7c33843f7930e 0x19ca207c7090e2a 0x10c391872d13de 0x2a0c481868a882f) (w 0x13f44ff85890fee 0x118c1fb8417060a 0x117c4d885e1066a 0x2c5400683b5081e))) (q (q (w 0x2562182c04307ea 0x158a182c3051556 0xcd446289d10786 0xa6c17385230c46) (w 0x1c7433887030e2e 0xb9e1fa87090e2a 0x107e02189e9133d 0x1cd439786250e59)) (q (w 0x107e02183f5083e 0x10c4ff882f18b9 0x1eec4b38ca288af 0x12de3b884778d1a) (w 0xfd420f8457082d 0x5d41308238883f 0x9e462b80450212 0xed420f81d51002)))) (q (q (q (w 0xc1400682e708da 0x19e440c8684883f 0x265c44483910162 0x1f441fb44c98086) (w 0x137e19a84c88997 0x107c2f084fb93a2 0x21ac3b8441f87ea 0x105c22b82108a1f)) (q (w 0x2b7c5c0445787ea 0x115e22b81d50122 0x115c26fc4df1361 0x107c1da83f5162a) (w 0xb9e182800d05ce 0x20642f4849f139d 0xc161818997195e 0x25641bd83fb1361))) (q (q (w 0xb9e58a82e706ca 0x10c38187d50ce1 0x26c220fc00d0e3a 0xfd420f445786ca) (w 0x10e4249827e883f 0xe44054818f02aa 0x265c27e88890aba 0xc8418f833507ea)) (q (w 0xed4234863d0086 0x115c20f89b1162a 0x9fe58a82e708ca 0x115c26585530de1) (w 0xfd458a845f0bc2 0x1e44006870d0f26 0x10c13f87270cfa 0x10c1fa899685cf))))))) (q (q (q (q (q (q (w 0xa6c17383bb10ea 0x9fc39387930cfa 0x9fe13f87610c62 0x274a173c0430609) (w 0x13fc34583059336 0x274419a84b70992 0x2c5422f8aab08ae 0xdec1fd8474863f)) (q (w 0xf441a6441f86ca 0xe0c02180dc869b 0x132419a89d107f6 0x13ea06ec41f069a) (w 0xd3406e85e108ae 0x31da06ecb15063e 0x12ac4bc83bb053e 0xc642fb8623095a))) (q (q (w 0xed421e87e5195e 0x19f422f841f0f1a 0x1e4c3c884ff0f16 0x202c31e43198086) (w 0x1bc418c8789162a 0x14423184fd0aba 0x1e4c3c884ff04fe 0x1d8449e804301ba)) (q (w 0x2a0c1e040dd81ba 0x13f43fb80fb117a 0xd340288043069a 0x8b407940518086) (w 0x9fc22e805081e7 0x37422e8b1101ba 0x19f43ea872680a3 0x117c02184df0f26)))) (q (q (q (w 0x293c39640dd962a 0x19ca13fc0430e46 0xcd425b8503060a 0x1e4c28187268633) (w 0x26c406e8319063f 0x71206ecb1508be 0xc6638686711842 0xe0e59f84151981)) (q (w 0x1a121e8c9d30cf1 0xe3c1e8830313a6 0xf0407843fb8086 0xfec2e387f71506) (w 0x302432b43c18086 0xe0c1e087890de2 0x118c07d863d0632 0x117c4d8833501ba))) (q (q (w 0x10c0288b15001a 0x1c2428f870281bb 0xe3c1818b0c8783 0xa6c157857f1082) (w 0x14c462f441f8086 0x18043918c6d0a1e 0x14744b2858088eb 0x107c14d8335055e)) (q (w 0x180423a8b0f124a 0x107e02880dd096e 0xc7c14d883f0281 0x19f4393878b0f1a) (w 0x50606e841f0f26 0x107e0218601132d 0x11d613c883101a5 0xd4c2ee84910782))))) (q (q (q (q (w 0x340a08b111362 0x50606e8051162a 0x13b423c81eb07b1 0x21d44618123084a) (w 0x14dc2ac81591112 0x2c403f8c650a66 0x1dac32986ed18be 0x1a7c33c876918da)) (q (w 0x2c042df41eb8086 0xcbc1e0c0430f6a 0x14040f543d9961e 0x4da0f5c3d90ed6) (w 0x12dc57981eb048e 0x18f458883e7098a 0x13b209bc0fb08da 0x7ae636876b0a02))) (q (q (w 0x132428083c10d0d 0xfec420862303d6 0x14044ce41eb9922 0x1e4c3c5878d087a) (w 0x26c424f833503d6 0x3740a081370bba 0x10c0288b15001a 0x275209bc45d01bb)) (q (w 0x123421c831902e6 0xc8409b85dd0922 0xcd41a98573076a 0x37423289b108ae) (w 0x3458a8051184a 0x7440b4809c80a3 0x4de6188b1881bb 0x1bb20a0c92b14d9)))) (q (q (q (w 0x7ae021876f105e 0x37613d80dd04f1 0xdfc1c083350b45 0x25449f43198086) (w 0x3140844321827a 0xf664008a03008a 0x109638488190e29 0xe0416d856504fd)) (q (w 0x1f942bf88bd00f2 0x10c1fa86371072 0x109402884cb01ee 0x17844ac89d1066a) (w 0x1096006845f07ea 0x22e20f5c1eb0e45 0x138418c821b00f2 0x1c243888a730826))) (q (q (w 0x1c0c18185030086 0x3438487150e3a 0x9e221cc42500a2 0x3dc5018a791756) (w 0x29cc2098ac909b2 0x12fa23cc3b1184a 0x11e421c44ad9032 0x17844ac8051084a)) (q (w 0x5fc2af442588be 0x267427881c7080a 0x2d3c24f81e309a2 0x8140da8057092e) (w 0x21d4309883b102e 0x1f9431a82270256 0x1b4c1fb86f1132e 0x2564241879108c6)))))) (q (q (q (q (q (w 0x1c343c986a70f0a 0x10c18f87890e4e 0x2564212870d08f2 0x144006845f0bc2) (w 0x1bc202bc05101f2 0x20742a241c790de 0x241c311856309da 0xa642e188411186)) (q (w 0x10f41818523071e 0xec42be44058086 0x101419a8425875a 0x1c7438187170e36) (w 0xfd41f387090e2a 0x11e602187dc8873 0x124e19a83f50926 0x1ca43ce84050f49))) (q (q (w 0x124c21244058f32 0x63c3f98564884b 0x9ec0da81550c36 0xfd407180f704f2) (w 0xe0403c846d00ee 0x10140218a7305d6 0xfd41f381eb0a82 0xeb421289d1066a)) (q (w 0x101419083d8880b 0x436062810c8643 0x1cd439682e70e5d 0xc8421c42e787ea) (w 0xc86006805100ae 0x29cc20882eb027d 0x17242be8c25091a 0x9da09fc3ad0762)))) (q (q (q (w 0x50440a80c50212 0x31c08641419256 0x31c06286a0821b 0x14409f8320880b) (w 0x142190c0571622 0x170a190c32101f2 0xc0c21e838f19fe 0x1c7438b871b0e26)) (q (w 0x109602187090e2a 0xbb423c8c670701 0x1c8c63786ed14e6 0x10e6021834d0eca) (w 0x100c11384eb0bf9 0x21d42bf85f70c26 0x1ee43d586f90f6a 0xefc5ea86b10f2e))) (q (q (w 0x206417389970fca 0xd340a082f10872 0x25644e88335084a 0x14402b83210bc2) (w 0x1d9a173c043001a 0x1dbc636876b1642 0x1f942fb84ad0ee2 0xd3417383f700ee)) (q (w 0x25644e88335084a 0x3402b83210bc2 0xb9e02880f90086 0xeec2cb822b13d5) (w 0x20ec255832b00f2 0x2674378838110ea 0xbc417689970c6a 0x1e1439f834d0282))))) (q (q (q (q (w 0x1e2c3c9843d0d4e 0x8ae02187910f1a 0x8ac36983f7038d 0x256453980f90e4e) (w 0x1e243c3834d0bc2 0xb9c3b0870d0086 0xc8402b8051001a 0x206c1058aa8838f)) (q (w 0x127c24b84dd09b2 0xe3c420862309da 0x29cc2e9833506a6 0xc0c21e85010086) (w 0x1c2438a871d0e2e 0x2aa2115c5e10e22 0x13640da821b0832 0x127c41d849709ba))) (q (q (w 0x10c376899d0c6a 0x11c40b7894085cf 0x14ec2f986a1080a 0x1dc4636860105ce) (w 0x222420f42e78bc2 0x124413c80a90722 0x26ac0478335036e 0x10c2f0814105da)) (q (w 0xab2047cc2514e6 0x12741bf8b49036a 0x206431a83351076 0x178404787bb0e02) (w 0x11c40218c2514e6 0x8ac6128a7305ce 0x15c19081c7001a 0x2b1c39a408f80a2)))) (q (q (q (w 0x5bc08441418c02 0xab629d83d8836f 0x29cc1568141011d 0x340e3822b184a) (w 0x3e402880570642 0x2b2406e408f80a2 0x29cc657849f129e 0x14043c589590762)) (q (w 0x1e1c3c980570f1a 0x23c38683210bc2 0x10c02881c7001a 0x15e02b832108e2) (w 0x23e006846315e5 0x1f94325857f12f9 0x144021871b01ee 0x1c0c38e871b09fe))) (q (q (w 0x21bc38941c7801a 0x15c03e84650dca 0x3438e871b09fe 0x23c0e3804300ee) (w 0x71e021882e811f 0x15a115c46900ad 0x20bc02642ad88ba 0x18dc4288c630086)) (q (w 0x2482173c043069a 0x2dc1c84321844e 0xf2c1bd85cf066a 0x22cc1f682db05c2) (w 0x1ccc37384030256 0x1c8c38f872f0e56 0x22242eb82e70d32 0x108424189970c6a))))))))) (q (q (q (q (q (q (q (q (w 0x33d2173c043069a 0x1da195c3210b06 0x8ac156846505ce 0x14407c804300ae) (w 0x14ec08682ca855b 0x16bc1fb8a73095e 0xeb415681d508ca 0x8ac047805700a2)) (q (w 0x43602189fa811f 0x1c0c281846918f9 0x1c4c07c80430dca 0x4fc02b800d0e3a) (w 0xc5c58c413f80a2 0x9ec53c8279086e 0x23c09f80e301ee 0x2b5209fc05100ae))) (q (q (w 0x15c115c70908ba 0x4fc29d83d9001a 0x23c0288c2514e6 0x1eb409586fa80a3) (w 0x4fe42f8656811f 0x15e028863900ad 0xe3c2e387f70389 0x54c38a83350606)) (q (w 0xecc1d583af0e1a 0x3411541538086 0x34384805702a6 0xab60218c2c82a7) (w 0xb2e021886501e1 0x1ee2173c4170e4d 0x1e4418bc68b163e 0x7ac17382ad075b)))) (q (q (q (w 0x19cc58f872c855b 0xb9c283831685cf 0xab60f582ad0c22 0x1be4373850711f1) (w 0x7ac15686f10dfe 0x4dc24e41eb8086 0x1bb45f0832a855b 0x31bc3b587670806)) (q (w 0xc5e30a87230ede 0xc82195c80b0f59 0xcbc19543218806 0x14dc428832a8763) (w 0x10c03b86871506 0xeee54186828657 0x1f3c1dd812b0641 0x89c67a857f0b06))) (q (q (w 0x1a2c6078c0c8777 0x1dc30a832b0776 0xc842c1432b8086 0x1e34113812b19ea) (w 0x185419587910f12 0x119422e846900ee 0xb2a190c04303d6 0xc8449242cb80fe)) (q (w 0x11742348077062e 0x13402181eb08ca 0xb2a0f5c1eb08ba 0xb2e3d5865f0256) (w 0x7ae02b83b303d5 0x9e40b78c570211 0xc5e1a9849104ee 0xc8602b8855109d))))) (q (q (q (q (w 0xcae22c8ccd15c1 0x25c2488c5704f1 0xe041a980fb0656 0xb3c175845f0afa) (w 0x2c407943bb859a 0x19e43768be10ca6 0xc62079c7610ede 0xbf416583790606)) (q (w 0x11ec23e82b50436 0x2c7c37c42cb89f2 0x178415682cb0cde 0x86c09f86f08597) (w 0x13e423e82b50596 0x3cc23a81b50922 0x1dc07d82ad06a6 0x10c1dd85e108c6))) (q (q (w 0xcac18b82ac827f 0x178409f847101f6 0x7ac0a983210776 0x123c27c413f80ae) (w 0xb2e21b843104ee 0xec218bc04312d5 0x10c077853710a2 0xab421980a9135e)) (q (w 0x1dc165845d01e6 0x119407d804308d2 0x15c0a981eb027e 0x145a079c0570766) (w 0x2e54654413f829e 0x15c31d80f283d7 0x10d462b827c8597 0x262c0748b03012e)))) (q (q (q (w 0x13645a18aa906a6 0x11942598153109e 0x3cc1658abd07be 0x25c55440e980ae) (w 0x9ec53f884f18ae 0x256c1288259165e 0x13e442a851709b2 0x3cc259815301d2)) (q (w 0x3a602b83b300ae 0x34079c40f0e19 0x27ca0a9c0570766 0x213c50188010a76) (w 0x9f62f9898707ca 0x213c17583f305f9 0x15c13e83df0bc2 0x20020a9c15301d2))) (q (q (w 0x54a022ca03008a 0x2002006c00d0456 0x15c13e822b886e 0x17c074800d02a6) (w 0x26c422b8b30801b 0x28fc5394057801a 0x3b602180ec81d3 0xdc2078c04301e1)) (q (w 0x10c07741538086 0x9f6021839281df 0xe3a165c0430721 0x10c1ba43218086) (w 0xdc6021837686a7 0xc9a1bac0430729 0x10c2ac43278086 0xde602189da86ef)))))) (q (q (q (q (q (w 0x26121c7c04312e9 0x10c4d343918086 0xe5602187e68727 0x18d21d8c04309f9) (w 0x10c4cb43bb8086 0xf660218636877f 0x268a1f9c0430c11 0x10c4c843f78086)) (q (w 0x1de0218076880b 0x183220bc0431599 0x10c35744198086 0x109602187ea883f) (w 0x1fc2218c04314a1 0x10c51c44338086 0x10de021899c886b 0x302a21cc04317d1))) (q (q (w 0x10c4cc44578086 0x11ee02185ca88f3 0x15c2246c0431835 0x10c436448f8086) (w 0x12ae021886e8927 0x223a256c04310bd 0x10c40744af8086 0x13260218c64897f)) (q (w 0x14aa265c043195d 0x10c67444df8086 0x13b6021895e89d7 0xdca03ec04300f9) (w 0x10c07543738086 0x10e021887a81d7 0xc9a124c2490895 0x4ac1bb44fb8606)))) (q (q (q (w 0x10e040804289fb 0xd8a287c93700ad 0x2bc6294363882a 0x105634487190a72) (w 0x1b7c3d7812b19e1 0xd8c66086fd00fe 0x11843b680fb0cc6 0x105228ec46308be)) (q (w 0x11843b6851d01f2 0x1f1423186df08ba 0x2cc4a2441597da 0x14763448719115a) (w 0x49419683db0851 0x644193829307d2 0x157441c89070552 0x26a42e385c30b12))) (q (q (w 0x60428e827b0152 0x12040a78a7102f2 0xc0c10d81f309ee 0x1e3c344889109b2) (w 0x213c1d283b30826 0x11843b686b908e6 0x117c3d7845d0f6e 0x140c3e284630dbe)) (q (w 0x1e843aa84150e62 0xf6e1628ce28527 0x10563c185030e49 0x9d61f18a5f04e9) (w 0x16ec28ec7f701e1 0x1c0428186e68a3f 0x193428186668a47 0x1ecc281872a8a57))))) (q (q (q (q (w 0x115e22b86e48a63 0x14e63d485030e51 0x15063ae85030e41 0x99222ac4551989) (w 0x320a132c81311de 0x1c8a2a2c69d096a 0x14aa2a9c7710a06 0x2240408523049a)) (q (w 0x147e28f83708aab 0x154c25b850305cd 0x29cc18f846108ba 0x1eea25bc5410a72) (w 0x9fc18185598a06 0xef429b8839064e 0x117c2a9853105ba 0x3dc295846108ba))) (q (q (w 0x105418f84b7162a 0x9fc230805084ff 0x1461498541063e 0x148c13fc24d01f9) (w 0x12441bf841513c6 0xdc225bc21b036a 0xb7428f452390ce 0x2a5419a84150aaa)) (q (w 0x14c42a984b7093a 0x12de22f84611556 0x44c0a7845b0901 0x138425b84d888b7) (w 0x14ae16e8370896f 0x127454a8335082a 0x97429a820b0b6e 0x12dc03c80a501e2)))) (q (q (q (w 0x97626c84b509c2 0x97217cc2f905f9 0x117c2a9853108b6 0x1384230845d1556) (w 0x1441d389370826 0x14614985410a72 0x12cc1ed8c250fa5 0xd3c55582ac84bb)) (q (w 0xb3c16680f915de 0xbf62098b3f1492 0x116e3af89e30dd9 0x164c087812519e1) (w 0x29041c3831b053a 0x20e416e804309ea 0x1c04379869110ea 0x14cc29b86ef0cde))) (q (q (w 0x116c07889e5071e 0x1de44f186f6896f 0x157e4f186488aab 0x155425b85658caa) (w 0x12741cf81b50152 0xa4438944b79802 0xb8c3b445698d06 0x2d7427a856905ba)) (q (w 0x14d443a85b706e2 0x9dc07380f10a66 0xc5425b83350922 0x2cbc468800302f2) (w 0x300424082f90876 0x118422e8aab08be 0xe9c23182b300ee 0x29241668363184a))))))) (q (q (q (q (q (q (w 0x136425a849f167e 0xbf420984e10436 0x17ac149825d00a2 0xb8e149825d00a2) (w 0x1a4c17cc21b13c5 0x3c0048aa71982 0x47c24e81b510ba 0x245c161805f0e7a)) (q (w 0xd8c61283a7126e 0x26b422a411f989a 0x15140d480f9076a 0x256408f800d0d3a) (w 0x1184555845f08c6 0x144612836305c6 0xef208fc29304ba 0xf1412ec3eb0fb6))) (q (q (w 0x1d343288c6b05ba 0x2402f873d0e72 0x290c52289370802 0x117c22e8461184a) (w 0x47c2418bed01f6 0x26dc0f88b5a8527 0xb8e1238ce113b2 0x1bdc38981bf0aa9)) (q (w 0x14cc44482ca85fb 0x1d8419e83d0862b 0x2d6437843b58ebe 0x1dea1e8c7890ee6) (w 0xfec19e867b12fe 0x11563fb80ee87f7 0x1c2c31388471505 0x12463c187730cf6)))) (q (q (q (w 0x47c241846305c5 0x242437882e396fe 0x1b6c1488533108a 0x2fb433e87930cae) (w 0x3e407d811f17ce 0x1f5c5fe44b58526 0x274c34144b781da 0xcf41b783b505ba)) (q (w 0x13d617f8320876b 0x16dc1b884610769 0x12dc29985351112 0x47c149833d08be) (w 0x12d438643b581f2 0x148431344b58526 0x8544e981b50b8e 0x20412386410cce))) (q (q (w 0xed403c8c0117fe 0x3e41b784b5067a 0xed65f6811f01f6 0x91c10a81b50921) (w 0xa4c5f680f901ce 0x118402b4491876a 0x17c270840d00af 0x15a206cbed148a)) (q (w 0x9445cd89c500be 0x12441bf8a45081a 0x47c241829317da 0xa4c0318ad6881b) (w 0x1036206811f0906 0xdec522845f05e9 0x47c2418bed1356 0xbd417180e685eb))))) (q (q (q (q (w 0xb8e230840d076a 0x17c149845f00ad 0x2fb408f8483148a 0x2edc5bd809880af) (w 0x23045cb8215166e 0xbd61238b791796 0x22242eb83fb07a1 0xed607885330a6a)) (q (w 0x136c22e81751305 0xd8c00882b508fe 0x2c1718aa71182 0x13744f389d48023) (w 0x2a9c14980f90022 0x1de2008c2e306c6 0x17c21e8c6ef09fa 0xad40088ca703e2))) (q (q (w 0x461b18aa7098a 0x2f8213ac3e104e9 0x120420084df076a 0x2cbc0b6845f08c2) (w 0x300408f81551236 0x9441598275041a 0x3e403b801104ae 0xb8c02b82f50526)) (q (w 0x118c07d811f0906 0x31d428086c28023 0x9d612b825100af 0xa4e15a82510419) (w 0xbfc2738c39073d 0x17a4470842f0856 0x94442a85e685c7 0xa4e15a8b290526)))) (q (q (q (w 0x1a1c3b583c10f19 0x7c468843638a02 0x3a61d380e8876b 0x3c21e0c32f0f79) (w 0x72c5e343fb80f2 0x103605780ee8397 0x5ea23fc5d901e1 0x154019801b0286)) (q (w 0x3c40778191031e 0x6e0f487f70aba 0xaba019c9bb06fd 0x6e2c482b10036) (w 0x6420bdcc350409 0x21d41df4491986a 0xfde0af83f6896b 0x293226dc08101e1))) (q (q (w 0x74c5df44e7808e 0x3340318af68a8b 0x41a031c0cd115e 0x85c10a813903a6) (w 0x184c2d983528ad3 0xca42338b4c86a7 0xc5e19e83168ae3 0x1da291c52301d9)) (q (w 0x2bc30f4573831e 0xcf41ba4575837e 0x16060aa847e8afb 0x1ee22c1c0810a3d) (w 0x11542e3458d878a 0x168e230814088ab 0x290a2acc5590e59 0x50402884830a72)))))) (q (q (q (q (q (w 0x176c18f45af87ea 0xf142d78401126e 0x117452285310ab2 0x10542d1855308be) (w 0x14424185390a82 0x143a18fc3f50282 0x3f220ac46108be 0x291420a453184a6)) (q (w 0x14e40288483063e 0x1460a083f50a82 0xe94233863b144d 0x354028805f0c2a) (w 0x1442308615184a 0x11ac16b40d580be 0x354230861500a2 0x506230861481ab))) (q (q (w 0x1c6c37281c70e05 0x1ef42848730863f 0x105612d80fc87eb 0x14e6392833d1055) (w 0x14243be833d0f19 0x150602884e50a72 0x121424f882308b1 0x1cac2a9c3c50c06)) (q (w 0x1dc0aa80510e5a 0x154c3d6455988de 0x15042ac85090f6a 0x11bc03b805102aa) (w 0x154c51983f48aa7 0x50423083ab0bc2 0x154e235805101aa 0x94e12d82531235)))) (q (q (q (w 0x83212dc4670aa5 0xbdc194455395ce 0x11ac001803b007e 0x138427b818702ee) (w 0xee1d983af09ba 0x13dc0c3803d0095 0x6c401d827b09ba 0xecc1d7825b01aa)) (q (w 0x11bc028814108c2 0x142434d403b88ce 0x2634187403f98ea 0x288420f41778a12) (w 0x263442742f79542 0xfc08b81770e42 0x5041d783ab0076 0x504363846100a2))) (q (q (w 0x10540a0403b80a2 0x5de028803b0766 0x5040bb8531007d 0x1184028803b0766) (w 0xecc13f803a807f 0xfd20bbc14100a2 0xb2c19a8539105a 0x14cc30f8889036a)) (q (w 0x5dc373863f0162 0x139439287270ce6 0x1441d9814101aa 0x5de01d821b08c2) (w 0xa140da82770e2d 0x162430282a90916 0x105628485c70b82 0x107c054827b0e2d))))) (q (q (q (q (w 0x15041e284150596 0xeac06a869d07ea 0x1ed41d986870f1a 0x1784284805108ce) (w 0x136420887ad08ce 0xec10d825b0282 0xebc0bb8509061e 0xc3e23080510756)) (q (w 0x1bec58083150c7d 0x107a18ac6870f1a 0x21e41e28717082a 0x12c3da87ad007a) (w 0x6c40c3846708d6 0xfd42a0831508de 0x1a1c18784b309ee 0x5dc284877d0f1a))) (q (q (w 0x86c01f81130236 0x1441d783b30076 0x118412d814101aa 0xfe1d280508077) (w 0x141c396403b8076 0x142433940d58f72 0x14243c641418d0e 0x14243be41778e4e)) (q (w 0x27a41a5425b8e4a 0xc5616d8326861f 0x11fa154c2250551 0x14243d6434b82be) (w 0x14243b544158e56 0x2a8220fc03b0e46 0xf0c0a245399442 0x25c424a85e3082a)))) (q (q (q (w 0xfd42c982df0966 0x150419b8b070602 0xb2c13e87b5066a 0x14d444485d712fe) (w 0x96c5808af90a66 0x1d3c35a8615098a 0x5dc49285090f36 0x1441d98141074a)) (q (w 0x138419a894a84b7 0x341d58a2705f6 0x1e7412d884f0076 0x14241d286150ea2) (w 0x96e02883b3124a 0x2c0412d899b0595 0xe941d9814102ee 0x50602889250a12))) (q (q (w 0xd5a0bbc05f0e79 0x16b4190425b9662 0xc0c1e284290bda 0xcde22e874c8603) (w 0x2a42448a210595 0x9dc13d8357836a 0x20ac22e82e687eb 0x3dc028814109ca)) (q (w 0x2c42b780d485cf 0x1a2c1d2861108ba 0x50407b82e70a0e 0xecc07e40d580a2) (w 0x120206ac0d500a2 0x2a407742e797f2 0xc9a283c7f7082b 0xc0c284c0f1112e)))))))) (q (q (q (q (q (q (w 0x50459380d48a83 0xcf4354455980a2 0xbf4413840f078a 0x93410d8319041a) (w 0x3f403b84e1014a 0x117c1d981810346 0x120c01d841305ce 0x14408c80d5023e)) (q (w 0x29618184210282 0x3c0098b1f0b61 0x46c1d9884f0012 0x1c52052c0a500a2) (w 0x934428820d1852 0x224403b853701fa 0xb9c2318a830302 0x1174209845f0d0a))) (q (q (w 0x47c24183b3109e 0x29419b811901aa 0x29602881410236 0x11745eb82ab1121) (w 0x1d3441941a3866e 0x68c1f1844d09ee 0xb9a0d1c3ab075e 0xf8c16c841308fa)) (q (w 0xeac02842fd88a2 0x1d2419e83008633 0xc6417e845f02ee 0x47c05281a30876) (w 0x1440a080d50ab2 0xecc5928c7085fb 0x68c17e856f0162 0x3542ac8051014a)))) (q (q (q (w 0x14c427140a58282 0x12f41d9884f0826 0x2943a0878701aa 0x68e0288141007e) (w 0x1bc410688d90e19 0x1dc07e821b049a 0x1e2c23181811122 0x213c22e841305ce)) (q (w 0x1e1c08f84830766 0x68c649845f0f12 0x50406a87410ab2 0xfe01f80a500a2) (w 0x29601f8463083d 0x2f7c38481810419 0x86c0a784bd11b2 0x29403b889109b2))) (q (q (w 0x213c20982e70dda 0x47c241845d0ed2 0x107c3b287390b22 0xec01f876700a2) (w 0x29413f84e0814b 0x1ce442784130766 0x107c01d85910eca 0x107c22f8051007e)) (q (w 0x12ac372403b807e 0xf4a01fcc290e26 0xcf41b840518076 0x13ac25b870c814b) (w 0x1d9439c884e81ab 0x43410d84e10826 0x506230803b0e46 0x68e24386050775))))) (q (q (q (q (w 0x1dc213fc87701dd 0xec22542e78a02 0xc06086872685fb 0xc661d8812110e1) (w 0x1eda19bc01b0761 0xdc64d4877b062e 0xec13fc27f0895 0x107e054827e881f)) (q (w 0xcf4226c599077d 0x13ae1218ba488a3 0x2d1427584d50569 0x1df4677878289ab) (w 0x842275c50509fe 0x28341d845318076 0xa9401d82b08ab3 0xc36186839e8b23))) (q (q (w 0xf622b3c56707b1 0x10242154599920e 0xcbc43144098b7a 0x12b44a480f08b47) (w 0x1bbc32a8c01045a 0x39e36880e70f02 0xa5c087821d0299 0xec3928887100e)) (q (w 0x1f842bf86a30eea 0x2b428980fb0322 0x3bc02a873b0d46 0x4ac0c8855b10ee) (w 0x1b441e880851802 0x19ea0a6c6ef07ce 0xf44600814d01ee 0x1de20a6c6d107ce)))) (q (q (q (w 0x77a0a6c14d0b46 0x434392429780d2 0x536445814c87a3 0xf9e08c84bd08b1) (w 0x2b72289c98309f1 0x181c30942ab8556 0x16be0a68c4a8b47 0x1b4422f84ab0ef1)) (q (w 0x16bc0a6877d0dde 0x13fc00887808b63 0x3ec07345b38076 0x16cc3c18bed0b5e) (w 0x16c401d814d0efa 0x53607d88c881cf 0x2ef22b3c3030acd 0x16be13c849d12aa))) (q (q (w 0xd941cc806706b1 0x16c643883b086cb 0x4642d9c45d1239 0x3e401d41d183a2) (w 0x16ee05784c88b6b 0x19ba25ac4b509e5 0x9fa279c0f9191e 0xc6c18445bf815e)) (q (w 0xa9414285308613 0x12d614384b48a63 0x10a21bc4a1086d 0xd341c483a51602) (w 0x2c0413e45c98f7e 0xcca2e5c3a50f1a 0xe942d5878d12de 0x1ad43a7838b0a7a)))))) (q (q (q (q (w 0x19843df834d0f36 0x173618d803b01f6 0x2c022e9c3a50f19 0xc0c2e945db874a) (w 0x178e3b587b50ba7 0x132436e846f08d2 0x36a2f3c0f90bb6 0x179c1a645eb80da)) (q (w 0x119c35b45e78076 0x132436e45ed8ed6 0x14cc44485ca8be3 0x3e41a685f381de) (w 0xd342ed85e70076 0x17ca2f3c03b01f2 0x25da2fec0f90bb6 0x9b40ab84830512))) (q (q (w 0x1e6c35a871703c2 0xee43c641e1836a 0x78452e87bd074a 0x1b746308125025a) (w 0x85c35b806108d2 0xfbc1f58121084e 0x1a1c01d879b0d6a 0x1b720f0c7ad069a)) (q (w 0x66609081990322 0x11a456981f11999 0x180601d879d0ea2 0x1b746458a5d1785) (w 0x1dac19281e08c07 0x1804630860308ce 0x85c03c806103de 0x1e6c35a874f0426)))) (w 0x176c3df86610d0e 0xec15a831b069a 0x3c3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,133605294268622),(8,136905372475521),(10,1117024664419311718),(13,130870942790162728790384674),(17,14429577351),(25,8486470648443270512787),(28,1878041729362509835),(29,1572993),(31,91282533493061179851931695),(33,396364600662245401),(34,133603213631627),(35,111612980969628),(38,131955221250102),(40,1572886),(43,9298239976027773534337),(44,127242468005662085500534803),(46,7933054815983461695641),(47,1761475),(49,542280003786613252324896956554),(59,1425454),(62,136352395354240),(71,8855473083357954695207),(77,117659959230615),(78,1026919683100868776),(79,1414199006430904349),(81,381132868086438622484051445136945460723722),(82,12618090910408099020822),(90,14351864159359312551942),(91,14942272563556993163270),(92,2028404386283927211470834052063238),(95,122407096840672632358789126),(96,2434136759790973803798492227059736),(97,1825580289944514897476308764278790),(100,14351864145614813151242),(101,131956831207503),(104,76171514204273412019093704),(106,1288149352678916118),(110,8966144543353965183130),(115,14362787926),(116,8929264588548101128349),(117,36574249204354882524618774),(118,19193348118),(119,2342938),(120,2342934),(121,8634058124477018112058),(129,2028404386284037923462673126735878),(131,873790146729820294),(132,873792345753075846),(133,873796743799586950),(134,8590467128),(135,14905419600110310195234),(136,873793445264703622),(143,136905371951218),(152,10846928735012546469894),(155,968389380820852888),(159,1139547611231297705),(160,1139547611097202766),(162,891425031574052344718624047174),(166,1116998822876594349),(169,1540279456911474758),(173,104580938887782971285823547),(174,8855301932278463569979),(178,8486470643495065673878),(179,10994736881380184383498),(186,1053937981860438154),(187,1597526),(189,51509613241051774149857492653679403030),(204,1360219040740860016),(209,576524531696156722),(214,73450766964291902170104012),(216,131954281685166),(217,3837386685927263756335),(219,7158178969948368552070),(226,1288149352678916154),(227,8120705079),(229,968375087236817043),(230,10552618576337483726927),(232,1094507213153018030),(236,134156727574675),(237,1080970025790513326),(238,1089973376620331187),(239,1089971177462849682),(240,147290034822875433963459984787616285567540531943230922318699388938),(245,76473745663674068514472104),(247,3122279933602321780928363545304890647091789834),(262,1089973926376145066),(264,8590467132),(272,123617129618052973334986786),(277,1094503917302538423),(284,968376736571383955),(285,11437823592292419944470),(287,68915671624570731414888598),(292,8590680093),(295,7121285487298574753916),(297,9187505471138766872729),(298,15089887040847405711394),(301,73148498570860252624437448),(302,31435871780660140250284057),(304,1116998273120706712),(306,481918149437308975),(309,7464236253309627766300575099322402),(314,76171514195240371220742273),(318,190221619118106),(319,1048602),(325,133605361377303),(329,626472924439766858985140256943),(331,1089987120515678387),(339,623997044361407791257462661287),(340,1441187618913443865),(341,1139547061408858297),(342,8966135551550222155928),(355,1805998431794724930),(357,190221619183642),(361,76473708765688922161709228),(363,1139547611030405333),(369,8458307069008357441493832414543914),(371,1135020364452995150),(372,932356187030143111),(375,127008023109782),(376,76171477315281164759916679),(377,9150666050927834218664),(378,75264524565530629809561752),(379,287236849089221424032025862173),(380,101710664491058),(382,3506368),(384,981890280473706552),(386,6107578397),(388,1486237360290619402),(389,12175328519691929477130),(390,1058466323049865370),(391,1116998272919207993),(392,133603750527158),(393,73148720008353628869181578),(394,183631797149770),(395,576523980329639962),(396,11208228911),(399,1116998273187889210),(400,190221619183690),(403,183623744045126),(405,626472622282310626644432699544),(408,118211393020039),(411,4722816879120628441122),(415,247615514129579597171806781446),(416,2332724718724998253253191903821830),(418,8966135553199758000274),(419,891425031574052344718489354278),(420,282280555423349349677619757074),(421,58827831894038),(422,138555110064257),(425,1697905443869343766),(427,6604632500109654581330),(428,981902380739747986),(429,599233709255209296722970951818),(430,1089990970819895442),(433,72544183235002225486995581),(434,14363025563),(440,856727655831609902486442860570),(441,846824135369716858559388114966),(442,1558295504352788506),(443,3154427926),(444,8389140509),(449,75264524637588223847489710),(455,30790016974870),(456,157234122432534),(457,576491542320398358),(458,576527280542253112),(459,8389140539),(461,101167351849095),(462,8080624277618901082254),(470,9150639022729979691087),(472,3539072),(474,1103484725191123119),(475,968374537145409671),(476,856689267492555756559959015430),(477,3440768),(478,157236001890329),(479,3408000),(480,133057014022223),(483,194620672491619),(484,118210990121095),(485,194621209395299),(486,1139547611231772903),(487,1117027414004367540),(488,963875881964191800),(489,1048598),(492,3473536),(493,16376553667),(499,1139547611030438069),(505,4280162592939940921418),(506,6899847959283417964626),(507,4722848400468722704410),(509,2343063),(514,8590147606),(516,4036605040895039463498222948209950719916474408),(517,1414180314800414770),(518,19193618461),(519,1572890),(522,2343067),(523,100954161410918088182521930),(524,576510785049026589),(525,837755850944102455),(526,1080992019110232232),(527,1269888),(529,50033282474006),(530,4722884455657577693222),(536,576524531696156754),(537,544999334170386520),(538,157233853972505),(539,576529479901274220),(540,157244793782331),(545,69823878766432928606552258),(548,2515288693821595256373964144181282),(549,3506304),(550,576524531696025650),(552,4722888963654446407730),(554,2842650),(555,8486340043502843805743),(556,1139544862251368620),(557,7896134305131719491634),(570,981887535050621074),(571,9298212941232647921743),(572,68727597850684),(573,576493741612089370),(575,3154460694),(582,1288061932712206361),(583,4722884455657577725994),(584,747746009309096012116107059243),(585,70371898638374),(596,25841073602582),(597,70375656841263),(598,30790016974873),(599,7583834172),(600,921139219441970303187357696050),(602,576529479028449339),(603,1288131758479073302),(605,38689869442725882091987023),(607,1288158150919667818),(608,10134487119),(609,1135043461982617780),(612,3154460698),(613,576529479565713515),(618,8412584595156324769967),(621,19193847833),(623,25841342136342),(627,8929287110392649433244),(629,73147908162438457254158422),(630,1974318),(633,10552406904950806241334),(634,190229135450194),(637,1504261105521385542),(638,56628540203030),(643,3547291),(644,43435675926550),(645,15053124196676699816000),(646,58829979639867),(647,8486529212832760266946),(648,14315123789751604543522),(649,1139540460647653546),(650,15089733908563463725062),(651,139104933011640),(652,4125806661722910743014263376384913609589063714),(653,2842752),(654,3547158),(655,47834259308566),(656,3547451),(657,391858252255805462),(658,14499591230488700059682),(659,14794739135668052885538),(660,3449113),(661,12618036865013211848726),(662,3416349),(663,1139496478034772106),(664,4362559517),(668,104878595014158172287361079),(669,118210990366855),(670,1769969634775760962),(671,14757976291497346990144),(672,481935193209880598),(673,111829881547431942942285874),(674,842273747041968275),(675,869297544769192109),(677,3219787),(678,9335079440223466700950),(679,163425616307353245215308726278),(680,3350827),(681,1089973926577488042),(682,8486466144289054720050),(684,70373106745400),(686,3547439),(687,6715299437806151417880),(688,9335151513212546351272),(689,109412398870107956041179215),(690,7896026202246511738904),(691,4722852930459380867114),(692,58639802162356030840946826),(693,10588949044705714552854),(694,3547447),(695,58829979639834),(696,113812742299790),(697,20268302378),(698,4243142982560129671197),(699,1711436585998639164),(701,3350845),(702,12765664862997775466522),(704,11476000790),(705,47834259308569),(706,8965694149300729634845),(707,4722758331775112658969),(708,3547457),(709,7505115550093248009750285254524978),(710,9150638968851158327395),(711,1787984033285242946),(712,21475369016),(713,1824012830304206914),(714,11806479223652350386231),(715,1837523629186318402),(716,2973824),(717,139104596926637),(718,1080944184179867760),(720,10552618580187787690063),(721,3088512),(722,3514703),(726,3514715),(727,8966135551000600600754),(728,8590319654),(729,1085470326480289964),(730,1286273),(731,3449175),(732,3514711),(733,32438747480093),(734,13356005721448725102666),(735,8590417949),(738,1058466323049701515),(740,614090800790690671028249083929),(741,12766286441664599687242),(742,614090799794489917209078546438),(745,9335133426787434487883),(747,3449191),(748,19260629034),(749,1139542657589968923),(750,1121530463741853896),(752,15705358563),(753,9335133493864287830091),(755,1117024657641177130),(756,3416427),(757,1279038238836858899),(758,9150665995396523573326),(760,1080959575597072410),(761,9335133450977025802266),(762,1859759),(764,13651153631026661179442),(765,11142887389289694150703),(766,1139542660072996938),(767,70374046384198),(770,3449203),(771,3383424),(779,13208386729564038815814),(780,1441220604597854264),(783,391843957598208026),(789,252231818252861462),(790,70373106737181),(802,810742502202212376),(839,131953543487662),(843,837768498281513018),(845,864790096045736000),(850,963869287847886934),(853,1117024662808698958),(857,139104597401773),(859,1117024664687747178),(861,8590680123),(863,11806492703664504242205),(865,1135006073687965820),(870,74055672631994578025996458),(874,116009685147786),(875,1117024663614005338),(876,819753548673900678),(877,1288077326143430681),(996,133605361377478),(997,196819561537603),(999,3383583),(1004,95668988403846),(1007,3449209),(1009,13872496542763753201752),(1012,3481959),(1015,139104530301109),(1019,3547423),(1020,166038806413359),(1021,12549709851),(1024,133603213631658),(1027,1441222253865263145),(1029,166033168457775),(1030,101167351095319),(1033,166033436925999),(1034,8965991420966902775942),(1036,576519582283087951),(1039,73450729886136376067539078),(1041,139104596893867),(1043,117660630597718),(1045,105561438502976),(1048,102816283844747),(1052,3481935),(1053,3449143),(1058,3416379),(1059,2580767),(1062,72539681625894415052931112),(1063,139103523373250),(1064,3481903),(1066,2072805),(1067,8634112159971199967296),(1076,48384350666777),(1082,3416445),(1083,3514655),(1086,7158178974345274146950),(1087,14430003350),(1088,132504104665263),(1090,1139547611231699122),(1092,3416411),(1096,1139547611097219256),(1097,139104933011688),(1100,549957784193497929607120731413282958934050),(1101,1135039057694302232),(1107,8929260079443331440723),(1108,1134992872366907451),(1109,8486340029205837258813),(1117,599232500292500697545736077446),(1119,9298212923639857995875),(1120,16711983288),(1121,3481969),(1124,1116994424628682904),(1125,8486484158686758821927),(1126,12550750259),(1127,8966153571994233585811),(1129,8929066406522781909138),(1133,1135044011537268948),(1134,29922832695026112912244742),(1135,2170465435547780508135207559380998),(1136,3416435),(1137,1670866251771428886),(1138,35063091988392191935791142),(1140,9150639008432972570679),(1141,1139547611231699154),(1142,562985691509047338),(1144,9150404801458388541468),(1146,132504104665257),(1147,9150639005139001606187),(1149,8634040046849878351919),(1151,86447051503473951885164656),(1154,544965794837250073),(1155,3481963),(1156,11585073225236054728730),(1157,13651113095329869389874),(1158,16980476021),(1159,13577943119332551565416),(1160,11142887382686181580847),(1161,13355960682153647882282),(1162,117660697673751),(1165,1026919682631098536),(1166,1053945129088696492),(1167,118211393167510),(1171,1094495120404332698),(1174,7084252354570109820987),(1177,118211594117267),(1179,125359024046274),(1180,7158178974346683564166),(1182,131956025802831),(1183,1094477526070509718),(1185,950361788171845811),(1187,1080992015553249452),(1188,157792468361263),(1190,1094495120404373705),(1191,136905573867689),(1192,133605361377430),(1193,131953072922670),(1194,133605830647955),(1195,136904768422005),(1197,16712106153),(1198,120410617782426),(1200,1094498968359362743),(1204,3948044634570608992298),(1206,102816082509963),(1209,1292566082363932698),(1213,2454431560583041301546289728946210),(1215,1558304301049831453),(1216,66526292623385),(1217,134702725243050),(1219,1099011914909311159),(1222,136902688047273),(1223,517963990832963609),(1225,109412029908202684592807978),(1226,1035925232752582790),(1236,1558304301049831450),(1237,14430126215),(1239,131953609793590),(1240,8486470663288825381058),(1241,7342742365850772844723108072390698),(1243,8486331036855090659496),(1244,20268277807),(1246,13208413754460270772294),(1248,1396163716999209010),(1251,1121502422369616022),(1252,11585037213481465954351),(1254,1026919682966642856),(1256,9298276039463033012434),(1259,869297544769151130),(1262,116011027546259),(1263,113261912399926),(1264,133605831123122),(1266,5302149146),(1272,1058448728716075162),(1275,1094477526137757862),(1276,5111736737223424314317511305388057),(1278,11142315362309506523183),(1280,12953452601),(1281,133603213631642),(1282,14161502355),(1284,1135041808822624435),(1289,3800425643785433858070),(1292,2535600816102142132265419658395682),(1293,136902151168176),(1294,8929061901822569136274),(1295,12549775387),(1297,13355960682703672369226),(1299,1089990971021230278),(1303,19193847863),(1305,76473745663672971553325268),(1306,129205166907531),(1309,7121285486199667286183),(1311,1089998118048161993),(1312,1504258906229694538),(1313,1135044011537268964),(1314,1135044011537342665),(1318,1090000867967975594),(1322,139104597450925),(1326,73450729886136926427553966),(1328,1089990971021189321),(1329,13208413748962376736809),(1330,14020102025498287628317),(1333,1094492920844198035),(1335,2089335797133173826439968242941962),(1337,125357748928669),(1338,819754099772031030),(1339,133603213615274),(1341,1121529913046163637),(1343,12550750355),(1344,29058523178),(1345,19193880605),(1346,4722884455656772526159),(1347,1103514961828012178),(1352,873796744135131270),(1354,1094498968963571890),(1358,226507516026905),(1360,111829918476942290041921591),(1361,15369437304),(1362,1139543209024053425),(1363,132504104665261),(1364,128107534688406),(1365,1974499),(1368,4132521078658400092226),(1369,170158963913317241869693041469126936248326),(1370,8412544060560386654376),(1373,13651113095330943262770),(1374,1139547611231772898),(1375,113262180835386),(1377,927843788289327131),(1378,1080966175620202523),(1383,131955221332032),(1384,8412584591307564245127),(1385,564559297937638673671957897362),(1388,16242073755),(1389,1139547061408899245),(1390,1139547061408858292),(1392,9150454355355390812312),(1393,1139547061408850093),(1396,1080944184179867727),(1397,981870491076804751),(1401,131955221282874),(1402,102266326360122),(1403,8634062630277010899082),(1404,19193782298),(1406,102815948292235),(1407,139104597450929),(1408,1080983767806246939),(1409,139104933011692),(1410,8486321992267675230262),(1412,113259899133976),(1413,76473561182699992212930731),(1416,131956026753114),(1417,15369617521),(1418,138553096478876),(1419,1139542662825058485),(1420,968389380820631698),(1423,58829979639837),(1424,1657391190910009447),(1425,1121528814205739184),(1428,136902151110825),(1430,139104932602037),(1431,1067478468093370536),(1433,8634040080387332194393),(1435,1121502422369714342),(1437,9150404799260976144438),(1438,74959009283906837427200087),(1439,136904768495799),(1441,8597218684474540802242),(1442,106115221545133),(1443,8929061902373466046630),(1444,1121514518809747640),(1447,9298276039463032750258),(1448,563013729458257949),(1450,13208386729564038815782),(1451,106115154485424),(1453,599232499111769452597506064552),(1456,76171514069136283052466355),(1457,126457662546022),(1460,2028374673607142817089751238328326),(1462,9150639029324163661929),(1464,1116991675178483832),(1466,13355924648408021327914),(1467,102815746875531),(1468,1121528811319910573),(1469,12550594707),(1470,1053945129424298158),(1471,132504104657065),(1477,117657945169943),(1478,842274847426166951),(1479,56524108186546687029100686),(1480,463045494264190460142392926347),(1481,133057014775922),(1483,8412557571359201657000),(1484,8412526040113757872262),(1486,9298249016208954138736),(1487,869295894897713319),(1488,1026923531458674856),(1489,9150404784419448447030),(1490,106115221545129),(1491,136902151102633),(1494,113643749955257346237980728),(1497,133605361377415),(1499,68915671629080378624761991),(1500,9335169523209788121261),(1504,102816619511955),(1505,76473708765688922161709233),(1506,120410617364555),(1507,968375087236792467),(1509,1121528811319910569),(1511,11437499272096421175318),(1515,1053941280395296874),(1519,927840490828922958),(1522,233653402034223),(1523,119857236893723),(1525,34760565385583354819829839),(1526,139104932995265),(1527,3039519),(1529,1139547611231748280),(1530,8486484121854260568154),(1533,8633913996085943459883),(1535,963872585039691799),(1536,117659959230487),(1537,1878059874593136669),(1539,1035926881885814886),(1543,9150620988537844391975),(1544,58829979476015),(1545,8929278036666497851439),(1546,1094502817254269129),(1547,8590581786),(1550,1139544311555645621),(1551,1094503914618151085),(1554,2040037),(1560,118211594313875),(1562,247607957310063223079140941863),(1563,13208337187768711438383),(1565,1914089222441812010),(1566,15975704609036243050543),(1567,1121530463808970936),(1570,136905372786872),(1572,981902378725490711),(1574,136905506693301),(1579,119857237680263),(1581,1103507265045233832),(1584,1080970025723404462),(1588,13208332681419566997542),(1592,810742502202245148),(1593,8486204883282321530908),(1594,1080962878159519856),(1596,9003105606937009922230),(1600,8633945489401927565418),(1604,11142887376095554420783),(1605,8855491099955487432747),(1607,157235464855581),(1608,138554572914812),(1609,981883686357368922),(1611,131955221004312),(1612,8855473044873370263623),(1613,139104932520117),(1618,9298240005716868702286),(1619,6789212565475876470904),(1621,8965959893569615552647),(1622,8486484144393913065499),(1624,1135026965348057115),(1630,9298212957725321977899),(1638,1139544862251368625),(1639,106115221495975),(1640,8486371569801828384942),(1644,76471679376112044857458838),(1645,594267439663541774738837168175),(1646,1080994214576505000),(1647,981886983817609243),(1650,1035937327380496551),(1655,1139543762806513837),(1661,9150548933144977547322),(1664,1288162548965933170),(1666,1121502422369706153),(1667,8486484108109022879815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173413b81bd0e2d 0x18ac05181b5025e 0x1d3c116807f120a 0x14a4343879b0d6a) (w 0x5542ed80ef0a6a 0x1efc2f385fd0636 0xd3407c80fb0cc2 0x3457141bd8076)) (q (w 0xbcc19982e502b6 0x14f442783a50b56 0x31d41c4838b0efa 0x86c11e82430146) (w 0x1e6c35a874f03c2 0xc6c444879d0ea2 0x14d429485d70bfa 0x176c0778533108a))) (q (q (w 0x1a1c07d86610f7e 0x1eb40de86fb01f2 0x179c0aa82770e2e 0x17b20adc03b069a) (w 0xfbc1f68325084e 0x1d3c0f7815b0242 0x14a4343879b0d6a 0x176c07785350bae)) (q (w 0x1efc2f385fd0636 0xd3407c80fb0cc2 0x5920adc7ad0076 0xc943b5416588d2) (w 0x109c36e83f108de 0x4840b287b51916 0x85410c877d0486 0x9dc0ad80790102)))) (q (q (q (w 0x175c2f385fd02aa 0xd342ed80ef0a6a 0xec07c80fb0cc2 0x56e3d681bd0df6) (w 0x59610481990569 0x66623785d30ed5 0x1ed40cc854d08e1 0x1aca0ccc79d0ea2)) (q (w 0x2b8c0f7c44f0d9a 0x2041c480a285e7 0x86c10581990efa 0x8f41218c7505e6) (w 0x1bec0ad816503c2 0x1ad43a787ad037a 0x14dc42888890f36 0x17f418d82ff02aa))) (q (q (w 0x14d429485d70bce 0x176c0778533108a 0x3ec33087bf069a 0x28e01d80f90d0e) (w 0x28c232846b0bc5 0x28e01d834d0bfa 0x179c05180370b95 0x176c07785331112)) (q (w 0x28e01d80f9069a 0x17ca0adc07101b5 0xec07c8687015a 0x1c4017884c82cb) (w 0x37c06d829d053e 0x1b740b087b48333 0xcb43b5846f08ce 0x19840b287c10332))))) (q (q (q (q (w 0x14cc01c852d01f6 0x3e434380ad01de 0x172c3e041658076 0x3bc299888901f2) (w 0x66434341bd8076 0x14b407d866101f2 0xec0de80ef0a66 0x1ed451187ac8333)) (q (w 0x2534233846b0f7a 0x200410386fa83c3 0xf1413b87bd036a 0x10b42148a6f02aa) (w 0x119c23787b50dba 0x11ac3d6879b0e9e 0x1c5c0f0877d0102 0x1b4148829f126e))) (q (q (w 0x37c3b5878d00de 0xc74196827d01b6 0x17a441d81bd0332 0x14cc29a852d1112) (w 0x1a1c3ce875101de 0xec07d866101f2 0x247c3be406f82ca 0x1fdc07880790102)) (q (w 0x9ec0aa842d0bde 0x3ec33084670f6a 0xc74196876b126e 0x16a206dc79d0ea2) (w 0x2acc07040c98192 0x1b74038802f08fe 0x11b428585970f6a 0xb7c20b851508ca)))) (q (q (q (w 0x3241998323064e 0x14cc29b852d1072 0x1ad43a7808101e2 0x3ec33082a50f36) (w 0x1a1c0558165098a 0x2c0405180a901b6 0xec07c806f158a 0x2aa44a888da805f)) (q (w 0x137c23486dc80e3 0x12141e283e90f6a 0xb8428a8597094e 0x1ef446d84110f5a) (w 0xb6c1bd87c9066a 0x1e6c35a874f064e 0x3c429b88390f82 0x1ef2064c07100f2))) (q (q (w 0x25343da87ad1226 0x1daa06fc46708d6 0x17a406f88e10192 0x1c403c80f10a66) (w 0x24dc1d0827b02aa 0x36c017877d074a 0x1bc0548b01158a 0x3e4343879d0ea2)) (q (w 0x2017c0a30076 0x11a42cf86dd025a 0xfbc1e287b50616 0x1be35a874f07d6) (w 0xc24199854b0b55 0xb400040718636 0x633086b50e9e 0x1bc1e282e30ba9)))))) (q (q (q (q (q (w 0x236c20084110f5a 0x1df2037c7c10f7a 0xc2c037834f0b06 0x1c419280010b3e) (w 0xe8419a827b02aa 0x2b142ed839f126e 0x2c458080ab015a 0x1a1c3ce87510152)) (q (w 0xec07d866101f2 0xbc18d82ff0146 0x1be04085228003 0xe7c49383350efa) (w 0x148c1c3834880e3 0xab2056c0810086 0x6b460a85e1167e 0x1c41cc80ad0efa))) (q (q (w 0xc2418583250842 0x1e743cd874f071a 0xc6c17f86610076 0x1c624182cf059a) (w 0x253c20885610bc1 0x12cc4498335092a 0x3e43c68b150596 0x17ac03840ad989a)) (q (w 0x198407c8687015a 0x14cc444852d01f6 0x1eb2038c03b01de 0xc9420084110c2e) (w 0xe94184830b11b6 0x1ef4167831b071a 0xcec163853e815b 0x1e3458a82cb09ca)))) (q (q (q (w 0x1d3c03887bd015a 0x131407c82a50f36 0x14cc444802f0636 0x407785350bae) (w 0xd8a038c0a30076 0x5141e58421126e 0x164c29f85df0b9e 0x10c1c382c70a7a)) (q (w 0x1e743a8879b0e9e 0x1df2056c03b054a 0x1d4424180ad0a1e 0x2b63d684c50f3a) (w 0xc2c2ef83c50289 0x148c1c3833d0a7a 0x143c3be80810086 0xc8c19280ad0f7a))) (q (q (w 0x1e743a8879b0e9e 0x131407d866101f2 0x175c017831b0146 0xec00080ef0a6a) (w 0x2ac2056c7ad00e2 0x1d3c05680c982b6 0x198407c86870f36 0x14b4017831b01f6)) (q (w 0xec00080ef0a66 0x2b4235876a815b 0x1ad4016833e815b 0x1e3206dc77d0f36) (w 0x20429180db126e 0x36e3ce87510efa 0x343de802d0771 0xc9406d89370f1a))))) (q (q (q (q (w 0x1ad403880ad0646 0x19843ce87510f36 0x2224017831b01f6 0xec00080ef0a66) (w 0x1d3c0ad858e805b 0x198407c86870f36 0x14b4017831b01f6 0x167c00080ef0a66)) (q (w 0x1d3c06440718076 0xc6c07d86610f36 0x407785330a5a 0xbc01d80f90d0e) (w 0x1ed423485f0815b 0xdc00080ad060e 0x6038802d005e 0xcd419e837f0ef9))) (q (q (w 0xeec1e286050916 0x11a43c6803b0f6a 0x2e5c3de80cf168a 0x20042ce81b50412) (w 0x4cc3ce8a7f04ee 0x1d4449c813b0f5a 0x5a411f402d8272 0xbe099879d005a)) (q (w 0x8dc3be83890729 0xec39787bf0472 0xf9c2ce849f03e6 0x5bc330845916ae) (w 0x5c40b481951236 0x4cc3ce802d005e 0x1d4449c402d8272 0x31c2ce402f8272)))) (q (q (q (w 0x5a45c64037818a 0x13541bc872e80e3 0xdc03886870f3a 0xb43e08139005e) (w 0x1efc5ce8b5080e3 0x7cc120872f03b2 0x1a1c3e0821b047a 0x31d4418859d0ad2)) (q (w 0x1e743a88071172e 0xbc01b802d0266 0x2e7c5e0402d8272 0xde0168216805f) (w 0xc0c3be85ad0af9 0x33c3c688bb0896 0x24e43b587b50152 0x1d44237846d08d2))) (q (q (w 0x2c001893f0f7a 0x2e4413d4071805a 0x724038803b15a6 0xb43ce87510432) (w 0x1c601b816f0016 0x9ec056c3a518ad 0x2b7463a80f90306 0x1f41a682b50486)) (q (w 0x2b4c038859d127e 0x1e7401681c903a6 0x1c601689c70ea2 0x2f0c1dd86050b15) (w 0x32601d810c818f 0xdc10d80710e5e 0x1c658b82d2806f 0xb601680370431))))))) (q (q (q (q (q (q (w 0xb401bc07900a1 0x37e63a824301b7 0x1e406f823d00a1 0x5a413b4051805a) (w 0x146016820b00a2 0x2b4c06fc03b0809 0x1e743a88041033e 0x38613d80a904ee)) (q (w 0x67c568803b018d 0x11a40708a91003e 0x6d40e4820f08da 0x1d442a282771002) (w 0x31e01680790f3a 0x4ec36a85e112c1 0x5160b7817113ee 0xd343be8a850f19))) (q (q (w 0x9cc169809506b6 0x1dac0e981c91522 0x1ef4237819b0426 0x5a40b787b5028a) (w 0xb43a880c702e2 0x1e41e940c780a2 0x16740178212828b 0x14401687511522)) (q (w 0x84c5d38b96805f 0x1e745a2802f004a 0x36c0638051005a 0xbe01d83be804b) (w 0x1e40b7800b01c1 0x84c0e48025005a 0x260c63a402d80a2 0x4cc06d8b4509ba)))) (q (q (q (w 0x31c012816f005a 0x1664217402580a2 0x1c6c1138702805b 0x31e5f283d880a3) (w 0x123406dc847013d 0x140422540e1837e 0xa0c05c80ee82b7 0x1fdc042821d0446)) (q (w 0xec41e9810d0422 0x2bda042c2a50076 0x2e600580cd140a 0x2baa066c07f01e1) (w 0x894256416580ca 0x90c11e8c92832b 0x6b60a882b48333 0x604027cb77009d))) (q (q (w 0x72404e82b5168a 0x27610588c1003e 0x2e9400f87d9009d 0x7e01b820b013a) (w 0x138420e82cf16c1 0x2761e281a2809f 0xec26083290e71 0x42c00f82c1057e)) (q (w 0x17c04c401f83a6 0x74c085801f01f6 0x1d9c2a1875e803f 0x68e3b0876d0ed2) (w 0x24da0dec20b0569 0x2cfc682804f0822 0x24046809505ea 0x6f410588c1003e))))) (q (q (q (q (w 0x275c003408d874a 0x3e404680d31a0a 0x7c0e481d3037a 0x29200fc20b1182) (w 0x7c01b408d85ba 0x31141c18036803f 0x1e2a052c20b08c6 0x122419e878f1576)) (q (w 0xc0678938837b 0xd720ecc01f001e 0x11b45a141e186ce 0x76426e84e103c2) (w 0x264007820b03aa 0x7660e9801f0006 0x76436780a512a5 0x139a0ecc03701f6))) (q (q (w 0x5ac0c3417382e6 0x82c50484dc83c3 0x10440b984708413 0x213c26e84e109ee) (w 0x3c0ea82090766 0x82c46080a5003e 0x2982052c1d90312 0x2640ecc84f074a)) (q (w 0x74c0ea820901f6 0x29400f800f0006 0xe01b820b1182 0x1a3200fc03b1879) (w 0x2ad204cc71d081a 0x29626282471546 0x4fe0a4813f168d 0xdda104c37700ed)))) (q (q (q (w 0x934270421d80f2 0x2d140998b968447 0x15c211fc217042a 0x9ec4ca8ce50736) (w 0x91c15a811308d6 0x7c45a28ca6853b 0x85c10a84dd0266 0x51403e8247098a)) (q (w 0x4842d88076853f 0xafe2598ccc855b 0x1a1206dc0db0721 0x11fa163c0db0696) (w 0x136c33d42cd997a 0xab410b42df8c82 0xa7c03e8247028a 0x31d42828b70828b))) (q (q (w 0x90c6678216853f 0x4840998208855b 0x2fca104c2ad00f2 0x4541048b47035a) (w 0xb1c38b41ad8486 0x1dc2156c2cd0a02 0x119c384867901b6 0x3e45d38077055a)) (q (w 0x85c59b81b500f2 0x90c0d681450412 0x826173876a835b 0x11bc03b88f70991) (w 0x3e434580af08ce 0x1322156c5050e36 0x1dc0af80f9158a 0x1c5c233846f0d6e)))))) (q (q (q (q (q (w 0x6b4156c6ab055a 0xa2420541ad828a 0xb1e47088450962 0x512166c33d0845) (w 0x3e466d42ad855a 0x2d6a171c7170f82 0xb8c63082e78a2e 0x119c23580770f6a)) (q (w 0x91c0d6876b08de 0x11ac17342e3855a 0x2d6a173c24718c2 0x57c581876908ca) (w 0x2b0c50d84c919ba 0x3184173870901f2 0xab412381ad00ee 0x2d141f38bde85cf))) (q (q (w 0xb9c234846f048e 0x32f20d6c2ad035a 0x1a3405784c908ce 0x1c74237807701f2) (w 0xb8c28081ad0412 0x13fc3614145828a 0x103416f41ad96e2 0xb7e2308144855b)) (q (w 0xab607882ad17fd 0xb2a171c7f70871 0xcf417180bd0b8e 0x33ec4c742e791f6) (w 0x1dc173864b0e16 0x14dc4288c8885cf 0x117407c8679081a 0xb7c3848077028a)))) (q (q (q (w 0x1f427f876e85bf 0x1014406847a85e7 0x51423182de85eb 0x3344682804e828b) (w 0x2e62027c2471436 0x84c09981391476 0x23045a2823f0006 0x11bc3554139848e)) (q (w 0x8fe0a2813900fa 0xaac50188cf0a5d 0x1982155c16b0306 0xb7e28284eb0b92) (w 0x1f0c3c0833d00dd 0x15c416d82df0cca 0x1b5c0b280a901f2 0x2b641bf83a501f2))) (q (q (w 0x9dc400827b0416 0x178412280f90556 0x90c14f846b1772 0x1be03e834d18c2) (w 0xad452e84671785 0xd34630846b00de 0x8fc0a2807d0d56 0x596001821680df)) (q (w 0x2cfa122c247166e 0xa7e12382a707f2 0x20456c837f0ebd 0x275c14e83770ca6) (w 0xa7c66c82b50302 0x91c11f80770006 0x1bc122812101f6 0x87410a429d828a))))) (q (q (q (q (w 0x8fc03b829d043b 0x1bc1228121048e 0x75410e429d828a 0x91c1228121053a) (w 0x51411f807700de 0x11744408b7c80df 0x2de45db8bcb1732 0x51412388c1048a)) (q (w 0x1174037421d80de 0x87423082f2847f 0x11843b8429d80de 0x247214ec06f053a) (w 0xa745bf8855172e 0x1bc0a28aa7047e 0x2f7a11fc06f1102 0x8f40378cef08c2))) (q (q (w 0x1dc211fc23f0486 0x1bc11f846105e6 0xaac48e423f843a 0x2d3c07c827719a2) (w 0x117c2318aab16fa 0x87411f81d508ba 0xaaa037c14500de 0x135c1308b4f01ee)) (q (w 0x20040c189cd0902 0x75408989b7092e 0x74422e806f123a 0x754555846308be) (w 0x24fa0a2c4610eca 0x32aa013c029004e 0xff440f40218042 0x86450189550bea)))) (q (q (q (w 0xa60ea800516f6 0x8641fe822b0bc1 0xe741a241d183aa 0x8401381d512c2) (w 0x1c60f84710662 0x52c5018029027a 0x125c0f983e50432 0x41a003c1d5042a)) (q (w 0xa40a28007008a 0x7444b082c30432 0x66c400400783aa 0x1e0ea8219000e) (w 0x2a403c806f01bd 0x1012003c0071406 0x86054803b00f2 0x8410c81210925))) (q (q (w 0xec13c827702aa 0x1c9a010c07700de 0x1cac39287310a86 0x27439840278e5a) (w 0x27601d872d0e56 0x84a06fc1190419 0x4d4125810782ca 0x4f61f18b2e826b)) (q (w 0xea0a0cbed0281 0x9d401d40118022 0x66e02f89b082cb 0x2d0a0e8cc251485) (w 0x2c03141f380be 0x84e28084ca80c7 0xd02075c08101d5 0x27842d742198576)))))))) (q (q (q (q (q (q (q (w 0x34661280d0843b 0x5ca115c05f0a1d 0xec1574173946a 0x1f3c2bf823f854a) (w 0x5941a6424381e2 0x98627f843682cb 0xca13ac5030969 0x13f403b40338126)) (q (w 0xa76044852a8127 0x25ca153c8c90a8d 0x1e0a155c40d015e 0x32f42dd42df93f2) (w 0xe9c34680770e3a 0xbce03e83a509fe 0x10ac13d85070bdd 0x12a184c43b0306))) (q (q (w 0xc2e13d8187019e 0xb7e27f82df0ccd 0x14ec08880cf15f9 0x2dfc0d680fb05be) (w 0xb641a6806f0646 0x1d741d183a10f52 0x2e41d2807d09fe 0xc8c22f82f316fa)) (q (w 0x1f41d2834d00de 0x1e0416e825c8223 0x10040b581090a76 0xe9c03784810616) (w 0x1e941d183a105b2 0x3ec33281a90eb2 0x4261d2807d069a 0x204291832d0431)))) (q (q (q (w 0xdfc00b878105ba 0x2b64067820b0216 0x9ec13b81610152 0x199408481830612) (w 0x2dfc0d680fb154e 0x130c4c387c3078a 0x1bc1918b7d0172 0x1ee43d186bd00ee)) (q (w 0xe8422f85e10f62 0xe941a681110eb2 0xa44155401780fa 0x1a2c00b871b11ee) (w 0xe941d381110f8e 0x1f41d2834d08c6 0x1f41d2834d08ba 0x2e619780a2802f))) (q (q (w 0x13fc3c9410980de 0x13fc23b410b8f22 0x3e4037845d075a 0x5c03e810b069a) (w 0x14dc42885fa8217 0x197c59980428223 0x10e52082dd0606 0x10c38589c90ef5)) (q (w 0x258403b81b50222 0x2aac231845f093a 0x14cc42280b100de 0x10e54185371072) (w 0xe24040845f06e5 0xcd4021877f0cc6 0x14d42db806f0646 0x260432f40439506))))) (q (q (q (q (w 0x10c1ba83030ef6 0x2c454185331112 0x117c639404380de 0x19ec320838910d2) (w 0x117c683411180de 0x1dcc32b838910d2 0x5c03781110086 0x141405180f901f6)) (q (w 0x1bc22e80b88087 0x1e3a021c0430223 0x5c0378323001a 0xc8c00b800c82c3) (w 0x1a220b5c04300de 0x1bc0b587b7163e 0x444021816101f2 0x31c407586448087))) (q (q (w 0xad2075c6a51926 0x5865ad89b7154a 0x6645eb850d0d2d 0x5c0378161047a) (w 0x42c22f846319de 0x5845cb847482c3 0x5c231803310aa 0x117c0858cef01f2)) (q (w 0x3cc17389108067 0x1dc156853710a2 0x3ac11e888116fa 0xc8c6778b7f0066) (w 0x3e407d801700de 0x44402184830216 0x1ee2019c5050146 0x1e440848b1f08ba)))) (q (q (q (w 0x5c03780330d16 0xcbc037401781f2 0x5e00b807c8067 0x1a1a021c8551741) (w 0x1c6a03ec68b0a0a 0x4fa051c7170a0a 0x3ae08a8017048e 0x5a084c13300ed)) (q (w 0xcc00040a5814a 0x854501829e8217 0x3bc08380790152 0x5c12385a101e2) (w 0x1404343411180de 0x337458141338d1a 0x44c5a28b47056a 0x5c12282470232))) (q (q (w 0x58664d8016827f 0x1f04562829105e9 0x91c01986870e2e 0xce07c810b002e) (w 0x156c43b832f0221 0x4ec03b81210322 0x5c1238033020e 0x4e4027411180de)) (q (w 0xce0888033002e 0x2d6a027ca1b002d 0x3ac64d80a5168a 0x44600b82470a2e) (w 0x2d1413d80ad1329 0x52425e80a5139a 0x13c088810709ba 0x3e412384c51546)))))) (q (q (q (q (q (w 0x1382027c0170066 0x5c123810707f2 0x42c2d8404f809e 0x6ba056c12100ee) (w 0x13c07580ad027e 0x58405240ad8066 0x13c07580ad168a 0x286c0198017048e)) (q (w 0x2bc2544033802e 0x44260806e809f 0x85a037c033002e 0x69c03b806f0632) (w 0xcc00b8011048e 0x229a00bc0171436 0xce22688e1037a 0x1bc2037c4550595))) (q (q (w 0x1c6a052c65700fe 0x712056c64b046e 0x2c433740eb8872 0x14602886e48223) (w 0xec39386bb0e05 0x1ae045806a8273 0x22a4338829b0e39 0x4ee64c876a8117)) (q (w 0x39a09fc0890ded 0x9ea0a4c827002e 0x93426e4161833a 0x66615280c882d7) (w 0xfd42e382e30e0d 0x11ac39c83030642 0xe943a083b3093e 0x5dc19e859b0e9a)))) (q (q (q (w 0x1d541d287410302 0x61408d82d91606 0x6b620883ab075e 0x1d2420e8beb0281) (w 0x1d043aa874d02ee 0x10c20a0c4010592 0x115a0dec33d121a 0x1dc60080df0846)) (q (w 0xec08580fb0342 0xdbc0c08185037a 0xd2c22b41bd867a 0x42c1fa80fb027e) (w 0x1c4a09fc33d0076 0xc5c0548cad04f6 0x13e403b849f027e 0x6f41e2876708de))) (q (q (w 0xe941d98181030a 0x4fc5f580ca827f 0x50442784130802 0x46c08983a5035a) (w 0x1c52065c1851606 0x4fe05480b304f6 0x171c3fb80df097d 0xc5c165803b0216)) (q (w 0xcf40658685027e 0x213c20983b30302 0x61458181ad0282 0x32e08d8113074a) (w 0x6843788c490125 0x1c9a049c03b0216 0x1b6c32b80fb0c5a 0x135c083410b8cfa))))) (q (q (q (q (w 0x42c38684f9041a 0x1fdc3f483ed0242 0x46404983b107b2 0x2c0c1b784010302) (w 0x213c20983b3030a 0x44c0c28b030282 0x6b43c483c50236 0x24e1d280cb0f16)) (q (w 0x3ec06f8c1108ad 0x11bc03b81b1002e 0x1e3c0c083c10eda 0x61458187b7074a) (w 0x50442784130126 0xe940c28b03035a 0x1dfa049c11b0226 0x48447240cb944e))) (q (q (w 0x135c13b8107036a 0x39c27c83c5093e 0x10040a487790ef6 0xbec04980cb144e) (w 0x44c0d68141109e 0x2c0c1d581810236 0xbda049c3a5030a 0x1c2433c86ed067a)) (q (w 0x1fdc27940cb8ec2 0x1064165803b0b8e 0x1bc4372833d0166 0x14e4190410b8cde) (w 0x6cc3c488a70e26 0x1bf2065c0cb0216 0x32c3d7876d0366 0x5cc5ad814900ee)))) (q (q (q (w 0x11a41898467144e 0x135c427841105f6 0x13e417f82c1093e 0x4642008093149a) (w 0xecc0c0811b0226 0x61458183af0756 0x1fdc6804093874a 0x1a24059827d0b8e)) (q (w 0x18b439840cb8f1e 0x304a085c1a10076 0x1b7c06582ff149a 0xe943c781810216) (w 0x61458183b30d12 0xec08687308197 0x37a085c4e10436 0x32c38c810b002e))) (q (q (w 0x24c0c28b030302 0x6fc4718aa08197 0x190433e866f0106 0xb342ba86f08217) (w 0xacc270410b8216 0x434339413f8126 0x138410d803b0766 0x2cc18b41418126)) (q (w 0x138410d81410602 0x32c049813f0076 0xec2c340b3874a 0x195c13d80a90e4e) (w 0x88c1d281810e1a 0x24c270821b002e 0x242c4668702827f 0x17042c486050562))))))) (q (q (q (q (q (q (w 0xcf405882cb0b8e 0x13e424f8181027e 0x86c00b803b030a 0xd5a09fc09309c2) (w 0x19f413d8277067a 0xecc0c0813f0ce2 0x61427c849f074a 0x50606f8670827f)) (q (w 0x2c0c0a0833d0609 0x4fc0c083b3030a 0x50406f870c8283 0x60406580b3027e) (w 0x2ce1d281851606 0x39c00b80c90e49 0x24c05984e10436 0x19cc60187228167))) (q (q (w 0x32601d810d077e 0x32e01d810d0e59 0xc4c00580371175 0xc0201bc3a5075e) (w 0x324065410d8076 0xe9408683b3006e 0xbac17282ed0566 0x289c270884f0436)) (q (w 0x24c059836f02ee 0x6040c2811b1606 0x26a201bc3a50756 0x19dc42740938a36) (w 0x337a059c3b30d02 0x104442740c997ce 0x436259895a8197 0x4fe33c82850e45)))) (q (q (q (w 0x26f20a0c15f0ed1 0x6b63c4879105ba 0x22443b8af90dd9 0x2f3a0d8c4050896) (w 0x6ce29a883b1402 0x7aa0dec56b0721 0xec00d41c5821a 0x1cbc35a879b0e9e)) (q (w 0x6b45fa878a83d7 0x1db20d6c7730f1e 0x85e3af876108a2 0x86639183bd0c99) (w 0x224624811101dd 0x1a0a088c0e701e2 0x88e343868b0866 0xc0c1ec89070851))) (q (q (w 0x8f601d87270e5a 0x9ec0548017081d 0x5c00f42458306 0x2742378077003f) (w 0xc8c01083b1036a 0x11bc00b803b093e 0x91e235824509f2 0x11bc12380030041)) (q (w 0xc8c08c824515ba 0x5cc189400388ce 0xe941d7844f02da 0xf401b81e08043) (w 0x12c01b8186807b 0x11c40b4827b007a 0xecc1d7811915ba 0x34a01ec0030042))))) (q (q (q (q (w 0x6b2025c27b14fe 0xeec44485d706e2 0x83c1bf84dd005e 0x11c4012819f171e) (w 0x10405482770076 0x29fc1ae804b04f6 0x13dc0c281830756 0xe940108003007a)) (q (w 0xdfa020c0170766 0xc5c202875f00f2 0x2a402087610eda 0x60c53f827b06ba) (w 0xeac00b803b007a 0x85a01ec003074a 0x9e441181b5093e 0x1d7c18b80a904f6))) (q (q (w 0x1db439c884f147e 0x1061d2811b0ec2 0xcf418b8a1f0899 0x127c00b803b0097) (w 0x1044270821b07a2 0xf41d58119079e 0x46c42780170076 0xec049877a82db)) (q (w 0x9ec0548317002e 0xf4020816d1046 0x5c01d80030042 0x63c3fd89a88127) (w 0xbf41ec85ad10a2 0x11b404986df0f6e 0xc010803d0082 0xe9449e80170076)))) (q (q (q (w 0xec001803d0082 0x2a1439e4093802e 0x24c3a0874d0eaa 0x8401e8041074a) (w 0x8600b803b0006 0x5c01d84c110fd 0x5b651f884e8127 0xf402080210126)) (q (w 0x5c01d811b0006 0x2c8c4274003874a 0x1d54025873c8043 0xdc010874100be) (w 0x2b6c2298a55093e 0xec08d83a50006 0xecc2974003802e 0xc0228a030052))) (q (q (w 0x8600881328007 0x10a201ec9270019 0xfb2020c31b063a 0x1372022c1470286) (w 0xf14389404b98f2 0x2c1437c405f8e2a 0x1cac01d84aa8127 0x61603f837682e7)) (q (w 0x20544f841878256 0x78605e8374835b 0x1cb401d80c70e05 0x85e21e87b2841f) (w 0x1da122c7530035 0xec1d8855d0ff2 0xbf443b8415002e 0xefa123c01708de)))))) (q (q (q (q (q (w 0x19c50140338066 0x9760ea8961068a 0xdfc1b480e500b9 0x9aa02ec091014e) (w 0x29e1188235099a 0x19cc00b82210cdd 0x19fc338808b051e 0x2262072c4e50cd2)) (q (w 0x2eb42038a1903ca 0x111c250850509a2 0x39413182a083cb 0x15ec0f280a703d2) (w 0x111c22285970b26 0x11e413085f70c0a 0x19a433f86070776 0x128410985050cea))) (q (q (w 0x19ec1d18442814f 0xcd419d83390cfa 0xd7c2e883c70862 0x7a42238a1904aa) (w 0x19dc340847904c2 0x141433a86690cfe 0x133c0a384a10426 0x1284219850509a6)) (q (w 0x141423982230b46 0x19b2072c68b0942 0x3ec339801b08d2 0x184c053838b0c82) (w 0x1a1407286070762 0x19d4334867f0426 0x6e34584a10a0a 0x9d2053c9dd08e9)))) (q (q (q (w 0x39638d87b9087a 0x5540a3c07f08fd 0x3ec13d866303cb 0x19436f80170dfa) (w 0x1ebc61f81ae80cb 0x14d441d82070256 0x84e00b86fd0dbe 0x88600b84ad0df9)) (q (w 0x454543821301e1 0x1f0c15a807f0232 0x1bf40da8221045a 0x5c03281df03da) (w 0x19407d866280cb 0x4ac23287ae80cb 0x10d429a883b040e 0x84e00b86fd00fe))) (q (q (w 0x5c37e81e504ed 0x1b7c07d866300ca 0x1bf403f804e80cb 0x84c3db404f802e) (w 0x13c0c78813186a 0x5c37e879f0ea6 0x103429b8851015e 0x16ea027c0f90d12)) (q (w 0x103429b88510922 0x3ec027866283cb 0x13e03287190dbe 0x1e7c35c82450761) (w 0x1b7c02787310076 0x19618e8448809f 0x1fc20282670405 0x1032109c3b10ada))))) (q (q (q (q (w 0x37a110c09f108e 0xe4a001c1690006 0xec202855904ce 0x118c0274223854a) (w 0x2e4c237804e848b 0x11b4364404f848a 0x11840064245802e 0x5c255864884c3)) (q (w 0x197433384ff0c8e 0x9ae10d88810cca 0x8040da82a71239 0x9ac23186470256) (w 0x5c32483b10ada 0x199c32e866509fe 0x193c32183368403 0x118c32686470cb2))) (q (q (w 0x199433384ff0402 0xc3c30c420188ba 0x3e4320426b8c9a 0x188c13584f10522) (w 0x13fc1d886070b12 0x80432586650cce 0x2ecc36c849884d7 0x13c130834f12a2)) (q (w 0x199c135849f0942 0x13fc108426b8cca 0x5c32682870cca 0x804325866704d6) (w 0x2aac4aa803c8403 0xc9c00b82ff012e 0x194c28e80fd0b4e 0x1e43e482db1766)))) (q (q (q (w 0x291400683a712a2 0x1184100865b0456 0xe94130420188be 0x1502130c2010457) (w 0x194c16d865700f2 0x298422e865f144e 0x196c1d28261109e 0x25ea135c2010ca2)) (q (w 0x1040be81e70946 0xfac214848b0cca 0x1fa4483860509b2 0x25a42e185c1093e) (w 0xdfc19a832107e6 0x197c1e2830304d6 0xb6c17d865308ba 0x193c3218a2714c2))) (q (q (w 0x195c427865d009e 0x804328865b074a 0x10610083ab04c2 0x5b20f3c3a50401) (w 0x10410086510cb6 0x1972020c26103ce 0x32c449416d8956 0xa141d986408197)) (q (w 0x15fc32682af0c9a 0x199a0f3c03b0c0e 0x192c32681e7072e 0x806145865683cf) (w 0x193402084af0cc1 0x16b427a82e884d7 0x25c19a815b0046 0x29ac48f800706f6))))))))) (q (q (q (q (q (q (q (q (w 0x195c006832305ca 0x194432d83a714e6 0x199c0f380410cc2 0x1934135829b0c82) (w 0xf142b140078cce 0x43c05b83b88047 0x191c0c88125025a 0x17a4011865f08d2)) (q (w 0xec401785ad0aba 0x298432e865302b6 0x195c003804f01d2 0xa5432083a714e6) (w 0x199c135829b0532 0x196c32c864f0c86 0xec02086610ca2 0xec12440078c9a))) (q (q (w 0xecc32083a50cae 0x11ac0b64007800e 0x1924282832f0ca6 0x19940208661002e) (w 0x11bc5844023800e 0x104330802300ee 0xbe5308b088047 0x315c626813d04f5)) (q (w 0x434535891f012e 0xe9400b800d1606 0x213c1d2802f012f 0x1984328865b01f2) (w 0xbe01180070082 0x34460b846b0ca5 0x8c32b8b150162 0x10433086670a02)))) (q (q (q (w 0xbc00380f90c82 0x24dc1fd8aa8816f 0x7441d887f7016e 0x140401186510cb6) (w 0x104330802f0cce 0x25445bd8b188047 0x8c0038017069e 0x11ac0b68646816f)) (q (w 0x8c05b800d08de 0x140400380170c92 0x104330802f0cce 0xbe0208c968047) (w 0x2de280829108f5 0x6fc05b81d90ccd 0x19240208661009e 0x1904057802f002e))) (q (q (w 0x1c32d865101f2 0x1782017c0230c96 0x12cc0e2804b0d66 0x12e62680170196) (w 0x2bc2c282010809 0xbc02586670a02 0x194432d80f90c82 0x192c00380410cc2)) (q (w 0x14142df402f8046 0x3e4320802f0cca 0x1984011864b000e 0x2af4027402f8082) (w 0x2de54a804e8083 0x116c2568b3b1425 0x6d4600855f0aaa 0x6740b082770152))))) (q (q (q (q (w 0x436236846f01ce 0x21a2092c2730439 0x39c2af84ad1676 0x205401582db002e) (w 0x26c0928279036a 0x139412780170436 0x10c0a584590966 0x67c0b782b5183a)) (q (w 0x10c259814b021a 0x86c272824f08b2 0x30742318469056a 0x23aa015c0170bea) (w 0x5a413d814d06ca 0xad400b85f50056 0x2a40da861e8057 0x44c0b480dd04ee))) (q (q (w 0x26e00b86eb0436 0x127c16e83530fc5 0xf6c3a487390ea2 0x11b423784630106) (w 0x26c1278651167a 0x4c37588eb0eb2 0xb1400482c3001e 0x5c07382b50056)) (q (w 0x2c2a015c85509ca 0x6840218a770972 0xae01581a7034a 0xed40d3846908b1) (w 0x1c2041c1a50086 0xa4c2a9817108c6 0xac00b8083056a 0x1c40b480de80e3)))) (q (q (q (w 0x11fa015c0170056 0xad412c80771802 0x5540c1818115ba 0x464015801701be) (w 0x6042598ae080e3 0x303a041c0171046 0x644235808f0a0a 0x222442889a90d56)) (q (w 0x101429985370d6e 0x23e60084b301da 0xcac47580cb0bc1 0x5c03b8855011e) (w 0xeac1ac802b0152 0x29fc07c80d3001e 0x23e038808304f6 0x187c3c8821b0a2d))) (q (q (w 0x23c32b86f1120a 0x9ec054801701ce 0x1c40418277036a 0x23c02381ee811f) (w 0x9ec13b83a501c6 0x2a9a023c0710106 0x3ec0238bed1192 0x25241c74047802e)) (q (w 0x53c270407181e2 0x11c0218b2902a2 0xad2047c4bd0107 0x20c08a81ed19ba) (w 0x2fb404784f90056 0xdb402d80748107 0x1d612881f480b7 0x2ca40a7815109c5)))))) (q (q (q (q (q (w 0x38c02d80750086 0x11c047808304f2 0x4ac116865c80b7 0x5c1bb8071181e) (w 0x230c48784ce80e3 0x141429a85370fbe 0x1bec37b80f10806 0x30040388b3b0dfe)) (q (w 0x16c01580e700ee 0x11843764071802e 0x192437b886905ba 0x1c402d80e71676) (w 0x20ec11d4075802e 0x3c426f853502aa 0x6d42d940838256 0x1ec432e822d095a))) (q (q (w 0x16c02380750106 0x3004015807700e2 0x1c622f8047802e 0x5c03b8c010b01) (w 0x15bc35b402b8056 0x2a40d886d70d56 0x11ac1d2802b04f6 0x1c4023805b01ce)) (q (w 0xae0238465002e 0x10c48e82730a25 0x11e0d5845d08fa 0x2412015c0fb0055) (w 0x16e057822d02f6 0x1464038c517009d 0x238409584c5197a 0x144405a80ed0a66)))) (q (q (q (w 0x4a408081570246 0x57c3a58797186a 0x5c03b826317f6 0x121c08f40758076) (w 0x1d428084e91916 0x14cc42288e104da 0x174405a83c701da 0x55c08082550a22)) (q (w 0x30d409581290246 0x2fec0af874b0f2e 0xec00b807704c6 0x23e00887b480eb) (w 0x1fc29a883b00b5 0x1be407c8685091a 0x1d2c3cb803b002e 0x16c07d865e80b7))) (q (q (w 0xec38a808f11ee 0x241432f405b8312 0x32040da80a901f6 0x1be4272827704f6) (w 0x1ee2047c03b002e 0x23c3dd84ff0022 0x16e0aa87b500b6 0xf9c1068097109d)) (q (w 0x5c01580f901f6 0x86c10f8074811f 0x1fc0f28377095a 0x3ec07c865f0d0a) (w 0x1e5c00b86f90312 0x1eec04787150e96 0x16c23986b70a02 0xec0aa874d0f32))))) (q (q (q (q (w 0x1d6197820880b7 0x6e446f409788d6 0x80c09181290382 0x140437d409b840a) (w 0x2d601d80170e02 0x21541b78177011d 0x76a069c03b0056 0x36206ec03b04a2)) (q (w 0x15e403680ab0546 0x2ae10f852711be 0x3663cd85010f4d 0x37e600807f0045) (w 0x140404b84fd0f65 0x34c05a80df0002 0xec0aa80fb002e 0x11ac19786aa8003))) (q (q (w 0x241404187bf002a 0x1bec28286fe8107 0x20a04bc03b002e 0x6d4054809701be) (w 0xac13b827b0046 0x5c07d8001069a 0x12b2000c1550076 0x40401d82a50156)) (q (w 0x48c280815902be 0x14cc29683770252 0x13a041c07f01e2 0x20c0fc809b0096) (w 0x3c41bb85351076 0x192c3388cbd00fe 0x28c07d80f90a02 0x1c1c38887051916)))) (q (q (q (w 0x5c0008bfb0e1e 0x602d815f0076 0x814095845f0e25 0x8b407885351076) (w 0x3ec008864b11ee 0x16c0af81890076 0x233425640838002 0x2ae04181550137)) (q (w 0x55453b88f516e1 0xec0008083154e 0x1ec41e2834681a7 0x117c01d8017181e) (w 0x175c23980d3009e 0x86c11680f10a6a 0x87c12a85e50002 0x2ac114805b02b2))) (q (q (w 0x2ae00080110202 0x1e8a04dc22d0135 0x554055809b0022 0x204dc0830002) (w 0x13fc33240ab8022 0x34e01d80fb0cce 0xac011c0fb0045 0x20c04d80ab01a6)) (q (w 0x11c15a40838076 0xe940064047954e 0x9ec23080470aa6 0x1bfc27f87010056) (w 0x1b9401d80170022 0x8a023c03b002e 0x20c04480e700fe 0x16c0af8001008e))))))) (q (q (q (q (q (q (w 0xec00b818902aa 0x8c07d864a8047 0x11c01d808300fe 0x55402d815f0002) (w 0x8ac2a940018312 0x8e01d802b002e 0x6a457f83e518b5 0x1bfa023c03b0356)) (q (w 0x1fc02dc70109fe 0x5c00880d308fe 0x402380838076 0x26e51780e6808f) (w 0x39c055c07f005d 0x155c41d89c10406 0x38e01d8017031e 0x16ec03f80df0c95))) (q (q (w 0x3ec07c813308fe 0x401d8017016a 0x1a3c0ee40ed808e 0x43601d8017057e) (w 0xec07c85bb00f9 0x40c4810d0146 0x11fa03ec0ed008e 0x5c04b80fb01be)) (q (w 0xa5c09b40a38076 0x28c15f80fb021b 0x1f40158ccd03e2 0x11c000803b002e) (w 0x2dec1bf404781da 0x7740ef82970056 0x1f60f6803b002e 0xf6c09e808f0095)))) (q (q (q (w 0x23e12b84b31606 0x404780e3012d 0x215401d80fb0436 0x3b613085648147) (w 0x19bc54183a50de1 0x45601d801701f2 0x9cc0ba80490079 0x47c464802b0046)) (q (w 0x5c07d807d0906 0x2bc13840238076 0x14cc42280230dca 0x3b4256866f022a) (w 0x3e403e80a308c2 0xad410d81ed01f6 0x40c4803b002e 0x16a011c047036a))) (q (q (w 0xec00b80d3095a 0x4407180b4807b 0xf601d80fb007a 0x401d82b50436) (w 0x8e0118047036a 0x11e3d985010f59 0x192a024c0010105 0x1274027405b80fe)) (q (w 0x5c0a386ec80fb 0x118401d80fb0ca6 0x33bc48e407f8002 0xad407d825e8107) (w 0x2fb4051c03b002e 0x1a5a069c7ef0076 0x34c0d48c710b76 0xe941d9800d0056))))) (q (q (q (q (w 0xc8c23e803b0fde 0x34e024800100fe 0x137c07984231195 0xcd422f80fb1802) (w 0xecc006802b0932 0x400b84b9074a 0x1fc191803b0046 0x2fb406980a30092)) (q (w 0x3aa051c0490076 0xe940c7855b10ee 0x20c069c00101f2 0xec0c480230092) (w 0xbc15640838146 0x25fc37840a3819a 0x19bc2998889074a 0xec00b80f9022a))) (q (q (w 0x12403f80170df2 0xc1c01c40498076 0x24742ec80a28073 0x3ec0c480230226) (w 0x20c024803b01f2 0x29c49940498002 0x1fe015827908ea 0x34c01d80f9074a)) (q (w 0x16a041c0230076 0x16e00b86e501f6 0x1382051c0b90d55 0x6240b281af02a2) (w 0x1c5a053c049069a 0x4cc04c840d0a02 0x1ed204cc03b01f2 0x26205cc7bb0a02)))) (q (q (q (w 0x21dc053818104ee 0x8c000818f0ab6 0x262011c0490106 0x137c2ad80df10ee) (w 0x401d80170326 0x11fa04cc049016a 0x86c01e809903fe 0x2d407d8023056a)) (q (w 0x124000803b0106 0x5c188804a8003 0x1c5c280871c8047 0xb0c164819a807b) (w 0x13c0f485188093 0x55c1e6820304da 0x238441d80af03ca 0x14d4325865d108a))) (q (q (w 0xac091812b0a66 0x11fc1bb8a2f0a02 0x198444d80e71802 0x196401786430c82) (w 0x108400b86490c9e 0xec07c84c50002 0x2fbc246402f8022 0x6fc1ee83d7090e)) (q (w 0x20e23280008097 0x43204cc187008d 0x119c1d2807f001a 0x62400b802b01ba) (w 0x4008803b01f2 0xec00b84568057 0x29e10d84ac80ff 0x4233819b1692)))))) (q (q (q (q (q (w 0x264015807f037e 0x13c0088083005e 0xbec05384e081a7 0x1fc0df825b144e) (w 0x34c16b8467009e 0x401588550046 0x4401780830132 0x20c04c83a50076)) (q (w 0x1372053c011005e 0x251a069c4f705f2 0x86c15a84e1006e 0x34c27c849f0216) (w 0x29c0738c01074a 0x2154011804f037e 0x1fc07c8189002e 0x20c01780990056))) (q (q (w 0x277a011c03b0022 0xec00b800108ce 0x1b41a180588057 0xbe057807b0386) (w 0xde14481bb04d9 0x5c011802b0df5 0x2008c0110076 0x61404b402388ba)) (q (w 0x1982015c00108ba 0xac332845d0a0a 0x52015c0110002 0xac04b812b08ca) (w 0x600880230002 0x600080fb0075 0x1dc23784630145 0x427640118002)))) (q (q (q (w 0xb1c00c88dc802b 0x12c01782550c1e 0x24241468037098a 0x211413881630202) (w 0x2f3c0a180b10a66 0x35429a883b040e 0x6fc06b838d04c6 0x6432c80c08033)) (q (w 0x81c14681010286 0x24241388037179e 0x14cc29a88451076 0x131401d82a501aa) (w 0x98c06b80b1071a 0x2ac5c54019837e 0xae5f683e68047 0x6401580430d2d))) (q (q (w 0x13c0d08ba709ca 0x3ec0118bed057e 0xec00080770022 0xac1d98c708033) (w 0x403b8011174e 0x1dc0d080190076 0x29d200cc03b0002 0x6845d3801707ce)) (q (w 0x403b801117da 0xf9c5eb402b8076 0x6845d3802b0032 0xec5f6800100ee) (w 0x215404740198022 0xec008825117da 0xbe23780768057 0x1c5c19787090002))))) (q (q (q (q (w 0x2fb401184b70366 0xac149804f04b2 0x3e40088017056a 0xec00080770032) (w 0x26bc23786ec8033 0x403b80170032 0x6601d801117da 0x1c3432b81b30919)) (q (w 0x5c378867d014a 0xa4c02783a50076 0x6400b81a10056 0x1dc07c801101f6) (w 0x324a015c03b0002 0x2e9c0158037874a 0x445f683e70032 0xae01d800100ee))) (q (q (w 0xf9c0158b45006d 0x4400c8bed174e 0x11a401d800100ee 0x1da00cc00100ee) (w 0x2bd438b402b88d2 0x8c078403780ee 0x40c0b180388097 0x4bc01e80af13ca)) (q (w 0x6d41028277024e 0x14cc29a838f1076 0x11bc05c820901e2 0x86c0b2817908d2) (w 0x8c06c800100ee 0x3e401080b501f6 0x54023803b0022 0x11b401d82b50032)))) (q (q (q (w 0x2d201cc00100ee 0x16600c8015037a 0x4036c46d00ed 0x15c626801080f7) (w 0x69400a80190342 0x403b803b0072 0xf1423487ba80ff 0xa3412a860f0962)) (q (w 0x49c42288e11212 0x164070853301fe 0x13140df8391015e 0x15c0f180d90022) (w 0x13c02385b50266 0x68403d81a500fe 0xec00080770072 0x5405a80231136))) (q (q (w 0x260c26e40478032 0x4407d8047007a 0x640d0805702ca 0x1dc01d8039034a) (w 0xad201cc0150002 0x403b8039032e 0x1d43e040478076 0x14cc422826f0522)) (q (w 0x55405a80230722 0x840b4803d015e 0xe4023816501f2 0x1dc008801901f6) (w 0x1dc237803b0002 0x107c000c0150002 0x5600082108023 0x9fa00cc00107a5)))))))) (q (q (q (q (q (w 0x22400c40218002 0x1cbc0ae82108073 0x92201dc0010e2e 0x2db43da403d8002) (w 0xcf42508430808f 0x26f438940578002 0xd3c02740598e2e 0x1ee24c804e80eb)) (q (w 0x13a03fc49b009d 0x120c1ae4083902a 0x25e00084d0811f 0x13ba04cc355009d) (w 0x427840a38002 0x29e0ea804e814b 0x13a055c1d7009d 0x120c51340b193a2))) (q (q (w 0x2e600085fe816b 0xec2060c0010c0d 0x41dd40d38002 0x35e00083be81ab) (w 0xf6206cc0010895 0x440c40dd8002 0x386000840481bf 0x13a071c0010975)) (q (w 0x120c53040ed94d6 0x40e2418a1c81e7 0x742085ca7b009d 0x4212410d8906) (w 0x45624188d28227 0x13a08fc0010861 0x2ecc0274123910a 0x49e4c3804e824b)))) (q (q (q (w 0x11ea096c48305a5 0x2544027412f8002 0x4de0008c168267 0x12aa09ec001091d) (w 0x440341438002 0x52e2418312828f 0x13a0a6c00114c9 0x34027414f85e2)) (q (w 0x546188804e801b 0x106a068c48301a1 0x418b41578002 0x56e241835a82b3) (w 0x13a01fc001007d 0x23ac02741619466 0x596449804e82c7 0x1afa0b6c483150d))) (q (q (w 0x454241758002 0xb6000802c82f3 0x159a0bdca03009d 0x42df41818002) (w 0x5160a2804e8307 0x68a013c483004d 0x120c04e41858906 0xa6014804e813b)) (q (w 0x6c20c3c0010899 0x42ac41938002 0x67600083f68337 0xcda0cfc0010d75) (w 0x401941a18002 0x6b402740338906 0x69612e804e8347 0xa0d3c0010425))))) (q (q (q (q (w 0x120c07440038906 0x13e065804e81d3 0x1c5a000c001018d 0x26cc39340c782ba) (w 0x8940cd40cb8e56 0x6a603a8af682bb 0x30ea04bc4a1012d 0x1da40d5c0dd078a)) (q (w 0x2fd421541ad8ece 0x60606e89070302 0x8a0d7c90701b9 0x100c5aa41b181f6) (w 0x1b9c0df809c8367 0x6760df819c813b 0x102205dc0bb01dd 0x11a437c8093087a))) (q (q (w 0x8bc362823f0532 0x6841cb85910466 0x3e407b86e70c92 0x30406e857f120e) (w 0x1ba434886f30e02 0x1b120dcc3b30df6 0x1a4437981a108c6 0x6ee07c86e70dd2)) (q (w 0x3a460041b98372 0x1bac37a80f101ee 0x3a606c88770372 0x6820dcc3a70019) (w 0x1b9c37486910de6 0x277c23786c501f2 0x1caa0ddc1bb0df6 0x1fa406e41bd986e)))) (q (q (q (w 0x70e54080d28383 0x18620e2c07901c1 0x103433741d18436 0x75e197879c83ab) (w 0x766045892d0e69 0x6aa0edc87501ad 0x37c3b241ab887a 0x37e234879908de)) (q (w 0x47408b80150d35 0x2cc3d441dd8236 0x2ce1688287050a 0x37a0efc21b0335) (w 0xf7c1f28127067a 0x38c123876481bf 0x1a941ef83e5024e 0x47408b811b180e))) (q (q (w 0xc44dc814a81c7 0x59a018c3e305aa 0x1544018818f02fa 0x1e74590831d0b2e) (w 0x1d0c1ea879908ba 0xf7c1f2812704c6 0x15c27c87a88063 0x38c1c28031078a)) (q (w 0x230c42880df00ee 0xf941ef812701ba 0x30943d2878707c6 0x47408d86a5180e) (w 0x31822e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7181131823),(1,1139513521807401075),(3,118210386133016),(6,119861197521010),(8,155),(10,532540),(11,1581239),(12,22),(13,9150287690829002579996),(15,1950159254032228399),(16,26),(17,10200997911),(18,1080966727188471920),(19,7505070978810781986962331767668786),(20,102816619323506),(21,1925166),(22,58830449360938),(23,1695790),(24,8486533718082191843511),(25,70730646931578211273465906),(27,131953878057006),(28,712759),(29,1080969476168712304),(30,745501),(31,11142887389289694806063),(32,1139547610694828146),(33,1139513522142937256),(34,1612345298024603689),(35,9150666053128802877545),(36,126458267287747),(37,19194380343),(38,131955221250102),(39,9335174024613143789682),(40,9150449853955188408377),(44,886437612163849164542370693178),(45,106115354804247),(46,118209849516185),(47,8634112156672665083962),(49,66196289524733063027941523),(50,307042076882518938999410982946),(53,64987511238522682488291475),(54,1892398),(55,6107578394),(56,139104932528242),(58,120410953375858),(59,1425454),(61,134154512908402),(62,124258908258418),(63,1099002567986659442),(65,7158178972145177116786),(66,3689646088055404552226),(69,1135009371148263485),(70,103367400792108542871592982),(71,981901281160478835),(73,8634112154473641828406),(75,13872514559911175979064),(76,120410684416114),(77,157244525559863),(78,579425458704555253046377447483),(79,1414199006430904349),(81,1711436585663037500),(82,208915598835772),(83,102816619585650),(85,100617327632498),(86,9150422813657874776121),(88,9298276030116244635762),(89,125898443956283),(90,981902930495455347),(91,1017933926738837618),(92,5302206534),(93,19193880587),(95,122407096840672632358789126),(96,413),(97,1825580289944514897476308764278790),(99,8855301948774091194429),(100,119859250954267),(101,7342801794834034060705374474338346),(102,19193585689),(104,9298280541413661278323),(105,432),(106,420),(107,416),(108,428),(109,562982392370012182),(110,424),(112,213014),(114,74962034730071763123576897),(115,14362787926),(116,100066095161398),(117,157244794028188),(118,968387732828217458),(119,2342938),(120,2342934),(121,981902930159935603),(129,6863013045421294633075),(131,1121499123901980838),(132,100616656707630),(133,1121520564580032626),(134,138555177107571),(135,14905419600110310195234),(136,1288149354558177436),(137,517972787932479526),(138,6899915549564329934963),(143,63779392733266),(145,1139547610090455154),(146,120410952753266),(150,76473708756678420748140659),(151,32989308665882),(152,10846928735012546469894),(153,120410952876146),(154,1121499123834757255),(155,647194),(156,119859653853248),(157,8855473096552094556231),(158,517972787932512298),(159,7600923335263932358715),(160,8634004010904221769771),(161,6912663599),(162,1085470326815342670),(163,175926222970921),(164,14362820694),(166,1711436585125765149),(167,76171477238698530349047922),(168,107214867447922),(169,1540279456911474758),(171,102265117950007),(172,63228026216474),(173,579422134970316159343226077299),(174,35738154885145),(176,76473745587107379573063794),(177,1139547610090717298),(178,139104932921458),(181,136905573720217),(182,1103481976277581939),(185,1035933471706898479),(186,1441187618846343197),(187,1597526),(188,517972787127312463),(189,102816619380850),(192,69521277926230652866912298),(193,483357),(194,7505070978810781986970028349177906),(195,63779392602162),(201,113261912186906),(202,35737819299865),(204,532536),(205,4362567736),(206,4243233054552609906714),(207,745531),(208,450396250983227426),(209,581890458266250536891381235826),(210,8338910223695779127410),(211,274752016621166617),(212,70730241089747271422132338),(213,4612203994514123972650),(214,70730646877534465519370282),(215,363),(216,12952461335),(217,108203325485551235583762470),(219,7158178969948368552070),(220,118211325698162),(221,12215099446),(222,886434588446978270551398080559),(224,359),(225,385066),(226,1237018),(227,8120705079),(229,968375087236817043),(230,10552618576337483726927),(232,1441253593973268539),(234,1288129559455555638),(235,16108003407),(236,9298023806543120015419),(237,381),(238,15369502780),(239,12415672380),(240,1558295504352788539),(245,1950190592932577327),(249,1049465171444646094),(263,1053947878403735599),(267,9298194903193631940710),(268,10552465457248419373120),(272,68723436568605),(273,292766415130648598),(284,968376736571383955),(286,70730204092622452745166912),(287,21475369020),(289,4362567702),(290,127005874454574),(297,9187505471138766872729),(298,15089887040847405711394),(306,481918149437308975),(334,12618036865013211848759),(340,1441187618913443865),(363,1139547611030405333),(375,127008023109782),(382,3506368),(390,1058466323049865370),(394,183631797149770),(399,1116998273187889210),(403,183623744045126),(442,1558295504352788506),(459,8389140539),(475,968374537145409671),(478,157236001890329),(484,118210990121095),(499,1139547611030438069),(509,2343063),(518,19193618461),(540,157244793782331),(556,1139544862251368620),(599,7583834172),(600,921139219441970303187357696050),(630,1974318),(637,1504261105521385542),(644,43435675926550),(647,8486529212832760266946),(652,4125806661722910743014263376384913609589063714),(655,47834259308566),(656,3547451),(658,14499591230488700059682),(664,4362559517),(679,163425616307353245215308726278),(686,3547439),(692,58639802162356030840946826),(694,3547447),(697,20268302378),(699,1711436585998639164),(708,3547457),(710,9150638968851158327395),(712,21475369016),(714,11806479223652350386231),(715,1837523629186318402),(722,3514703),(726,3514715),(732,3514711),(734,13356005721448725102666),(738,1058466323049701515),(747,3449191),(750,1121530463741853896),(752,15705358563),(762,1859759),(764,13651153631026661179442),(770,3449203),(845,864790096045736000),(850,963869287847886934),(865,1135006073687965820),(997,196819561537603),(1012,3481959),(1019,3547423),(1029,166033168457775),(1045,105561438502976),(1052,3481935),(1064,3481903),(1067,8634112159971199967296),(1083,3514655),(1086,7158178974345274146950),(1092,3416411),(1096,1139547611097219256),(1109,8486340029205837258813),(1119,9298212923639857995875),(1125,8486484158686758821927),(1140,9150639008432972570679),(1142,562985691509047338),(1144,9150404801458388541468),(1151,86447051503473951885164656),(1155,3481963),(1162,117660697673751),(1165,1026919682631098536),(1179,125359024046274),(1180,7158178974346683564166),(1185,950361788171845811),(1195,136904768422005),(1198,120410617782426),(1206,102816082509963),(1215,1558304301049831453),(1222,136902688047273),(1225,109412029908202684592807978),(1237,14430126215),(1246,13208413754460270772294),(1248,1396163716999209010),(1278,11142315362309506523183),(1282,14161502355),(1303,19193847863),(1329,13208413748962376736809),(1352,873796744135131270),(1358,226507516026905),(1375,113262180835386),(1378,1080966175620202523),(1383,131955221332032),(1396,1080944184179867727),(1401,131955221282874),(1403,8634062630277010899082),(1404,19193782298),(1416,131956026753114),(1417,15369617521),(1424,1657391190910009447),(1430,139104932602037),(1457,126457662546022),(1460,2028374673607142817089751238328326),(1466,13355924648408021327914),(1483,8412557571359201657000),(1489,9150404784419448447030),(1491,136902151102633),(1499,68915671629080378624761991),(1506,120410617364555),(1507,968375087236792467),(1511,11437499272096421175318),(1539,1035926881885814886),(1554,2040037),(1560,118211594313875),(1588,13208332681419566997542),(1605,8855491099955487432747),(1607,157235464855581),(1608,138554572914812),(1613,139104932520117),(1618,9298240005716868702286),(1624,1135026965348057115),(1630,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a9438880bd02b1 0x15e08b811d0236 0x6d403f833500dd 0x2cc05e812f00ae) (w 0xf941ef80310e22 0x45c08d87870d36 0x17432d4031823a 0x16242c8821b046e)) (q (w 0x30943d2803101a6 0x46c08e81170d36 0xb6c27d87988063 0x64409083ff08ca) (w 0x1d9202bc3e107be 0x214441c805708d6 0xc4236807701ba 0x71c34d40318f0e))) (q (q (w 0x1bd408d811d022e 0xc60188c250f4a 0x77414d83a70d01 0x45c34d83a50d86) (w 0xc6018811b023a 0x301a02bc1430de9 0x45c08e846b0286 0xc400b86f50236)) (q (w 0x15c03b405d805e 0x1e7402e8b1280af 0xc400b805680df 0x1e5422f81d68063) (w 0x118c02e87650062 0x1e400c403180de 0x17611b819880af 0x1be0ec808b0e05)))) (q (q (q (w 0xb6203fccbd031d 0xc45cb408b8062 0x37e0188bb68167 0x24da071c0311235) (w 0xc412941178062 0x476018850e8237 0x41a018c031009d 0x13e08c824101be)) (q (w 0xae403b815f0059 0xbba06fc705057a 0xadc05c405780ae 0x49e39b81198572) (w 0x52e15d82b903c1 0xfc20acc1990e3d 0x4ac15b82bd0382 0x1d1c23186cb0257))) (q (q (w 0x11ac093416788be 0x4ae365812b0e8e 0x4aa0c8c32f0e6d 0x16b40a5412b88de) (w 0x4ac0c8414b81b2 0x642095c1670e9e 0x59e231874f08de 0xae42de83a50eb5)) (q (w 0x1cda0c8c74b057a 0xadc15c84670172 0x37c08c81448383 0x1d2c0b3812b0dd2) (w 0x6bc0c840df8382 0x37e0e080df0e9e 0x5ea08cc14b0e09 0x35c44483750152))))) (q (q (q (q (w 0x4ac37482bb0572 0x1cfc08c80df0e7e 0xadc28f40d781be 0x7c38f40df8576) (w 0x1e409586e9002e 0xadc19385a70a12 0x5c0ac401f8572 0x193a08cc12b0dd2)) (q (w 0x131c050875702d6 0x16e424f81530232 0xadc06f80d9023e 0x1ba406b82bb057a) (w 0x15c39d40a18256 0x1b2c00f87370142 0x26f426c87568143 0x1f2c20084610e9e))) (q (q (w 0x47c06a849f0bae 0x35c15d82bd056e 0x1b2a050c0a10e8e 0x11bc0508737003e) (w 0x4d4071401f824e 0x165438b404f809e 0x1f0439786fb0f7e 0x41463486ac8143)) (q (w 0x20400c40d781fe 0x1dac16d850881bf 0xdac04580ed06f6 0x4cc03c806100f6) (w 0xe7c17f895d0026 0x1df2030c0990022 0x18637d80610072 0x22e24f81db0149)))) (q (q (q (w 0x22a052cac501c1 0x2ac397807b050e 0x1c5c3e08099002e 0x9e2030c061074a) (w 0x18400980050106 0x1982030c00b0022 0x4ba03dc77d01be 0x5c38b80c7158a)) (q (w 0x1f02045c1b501ee 0x1a1c1108099874a 0xa1c12140ab8e2e 0x3d43e0872f0112) (w 0x1bec38b80ab0752 0x36e06d86868157 0x1df404581b50155 0x21dc1d388fe8117))) (q (q (w 0xdf2045c08b01b2 0x1dac1cf82ff062a 0x22c06c85a50022 0x1400580131522) (w 0x1a4618408b80d2 0x4f4645802e8157 0x18418687b50f5a 0x44034839f05fe)) (q (w 0x15ca034c08b08d6 0x1bea045c0dd10a2 0x1a43be81d30072 0x43da40698156) (w 0x11bc23380770157 0x22a06fca050e2e 0x37c18680771916 0x9e2045c46f0022)))))) (q (q (q (q (q (w 0x4404580df80d2 0x37e00880de8117 0xea076c3c50f69 0x1ec00b80df01ee) (w 0x3dc06d809880f7 0x1cba04cc0df0e2e 0x1bec0df80f9032a 0x22404c8661014a)) (q (w 0x1c5c03d86fb037e 0x1863be806101be 0xea45e381d10f81 0x1a400b872f0076) (w 0x1c5c060857f00c2 0x334330403b81be 0x1ee37d80d910ee 0x1ec03580730399))) (q (q (w 0x4406c88770076 0x1a406f808b0ed6 0x66201dc06106a2 0x31443e40618436) (w 0x2e0058013000a 0x1a600f81a100ed 0x1c5c01d819f0f19 0x8c00c400b8016)) (q (w 0x3dc005807a80d7 0x1a1c01e878c8017 0x165a005c03b0016 0x7c2a7403b803e) (w 0x1ee00f80c280e7 0x212045c01f017d 0x7c0d04085803e 0x26600b8914803f)))) (q (q (q (w 0x19ca024c0490239 0x7a052c7030306 0x63a05fc70f0d2a 0x1574077823f04d2) (w 0xbf406988770b12 0x31603780148187 0x1cb438a85950f71 0x1ca066c7bb0df2)) (q (w 0xc0c5ba842902fa 0x1c241de864a80e7 0x37e0aa81c281b7 0x3d609781fb01c1) (w 0xc9a05cc2dd0171 0x2f4381411985c2 0x127c051411d8e4e 0x1a3400d86868147))) (q (q (w 0x39607287c68037 0xea033c067011d 0x5a403b403b84aa 0x47e143815c811f) (w 0xca093ca2f0ded 0x7aa019c49f036a 0x4ae0698077065e 0x21dc0888a2f0375)) (q (w 0x8fa088c0e701b2 0x3fc0c5412f8536 0x39a080c10101ff 0x89c11141358326) (w 0x516037819a827b 0x6620a5c0510331 0x14c43374153815a 0x57654e864a82b3))))) (q (q (q (q (w 0x2c440cf845f15e5 0x1da0b3c46b08be 0x22409e41698186 0x20ac0378576827b) (w 0x5ae1c683a7074a 0x23c20bec13f0029 0x5d2028c051081a 0x15fc057828501ea)) (q (w 0x30c05f40f58182 0x5d62368077017f 0x1c0c39680010489 0x1420bac46502ea) (w 0x5d406c819b10ee 0x60e07b806a80a3 0x117c0288abf018d 0x62c197813e8317))) (q (q (w 0x14622f8051018e 0x5d4028818301d1 0x3a60ba814a80a3 0x4ca09fc3a502cd) (w 0x4f4111814900f2 0x3140dd80e5044e 0x3042bf80a101d2 0x59c028845f027e)) (q (w 0x19ca028c17508ca 0x1c8c3818c8f0306 0x5d406c88770dce 0x534339405180a2) (w 0x28639a843d0e06 0x6b2028c46b00a1 0x11bc03440e58302 0xa141d9868a80d3)))) (q (q (q (w 0x3ba074c0150e36 0x95430784b104ce 0x36443b82810506 0x11400a80d50c0a) (w 0x3a607487c6808b 0x1bc07b805d0ccd 0xe94075405d802a 0x54c06c887701ee)) (q (w 0x3ac231816881d7 0x19202ec0e900ba 0x8c411a8b2102fe 0x3042fb819900cb) (w 0x1c5c34a870f01d7 0x14438980e900ba 0x7c5b4413d8842 0x8c411a8b210882))) (q (q (w 0x1c3c06085f7044e 0x16400e81990d2a 0x4f438a805f0366 0x3a43898717002a) (w 0x14406a85d700ba 0x190c032865c80b3 0x17e11b86610cb2 0x19209ec0f70d05)) (q (w 0xecc06386690cfe 0x664210805f027a 0x5406085f7050a 0x164028805d01d2) (w 0x152400f813080bf 0x6cc29289bd003a 0x1a14334867f078a 0x3542eb80c71156))))))) (q (q (q (q (q (q (w 0xa141d98235044e 0x540cc82830502 0x174074805900be 0x3ac3d9405980a2) (w 0x10843e086c10f4e 0x16402880e9002a 0x1fc098405f80ba 0x89c11a85250a92)) (q (w 0x1b043d380d30aba 0x1c741418281003a 0xf144de81b30332 0x3542eb87b30f76) (w 0x16402f80150f82 0x5602e80e900a2 0x13940a980f70189 0x5600a8397002a))) (q (q (w 0x304311816b0239 0x36443b873301de 0xecc0644015802a 0xe9438e401d9962) (w 0x1761d2801c80b3 0x2bc02e83a70d19 0x76010801d00b2 0x1c6c06080f702b9)) (q (w 0x36443b80ef0192 0x51202cc01d072e 0x4cc04880ad074e 0x21c097807a80bb) (w 0x2e400c803500aa 0xd6060857f071a 0x52401a80690e11 0x16400e84e500ba)))) (q (q (q (w 0x1c4c34a870f002a 0x36443b80ef00a2 0xe5c0a5801d072e 0x7609c8015803a) (w 0x2bc01ac3a70ce5 0x5400e87030042 0x7612081ca802b 0x6d413381df0429)) (q (w 0x1e41bf83350916 0x36443b801901de 0x1362010c0d50c0a 0x23b43d9405183e6) (w 0x1660a1871280ab 0x1b9402ec1b10031 0x1740ea405f802e 0x17c00b80d910ee))) (q (q (w 0x10e402d405f874e 0x32406c80e110ee 0x19da02dc05f01f2 0x2f40578741074e) (w 0x48c4a1816280bf 0xcd45e2802c80cb 0xb606a86050916 0x1da03dc0f70035)) (q (w 0x5bc03b407f82e2 0x2460cb8076810f 0x1da056c5f500ed 0xedc03b40af92da) (w 0x31e5d38076817b 0x1da064c93900ed 0x18c03b40e18ad2 0x96012807680c7))))) (q (q (q (q (w 0x1da074c1a300ed 0x6dc03b40038006 0x3ae0c4812a80ef 0x146208ec05b0029) (w 0x6fc141880b0d5a 0x51c0cc81e900b2 0x1574060857f095e 0x48e06a860501a6)) (q (w 0x4ae1ee83d7090d 0x1a54387801f0e05 0x1084091412f80b6 0x181409584e5098a) (w 0x7a098c11d01aa 0x4ac0b981310d6a 0x181402d812f037e 0x6f2097c02b01aa))) (q (q (w 0x59410d84010332 0x4bc02083c300e2 0x16c01580d50bae 0x10044ab4041823a) (w 0xb6c19a83ef030e 0x81c03c838106fe 0x3542eb80d30ada 0xe0417285dc80e3)) (q (w 0xdfc19a8187093e 0x1e40fb89c101ce 0x474069856d179e 0x7f4038412f837e) (w 0x7dc51780e70032 0x47406987f7037e 0x1c610d805b0e56 0x4ac26283970245)))) (q (q (q (w 0x4c60df80d50c0a 0x16c3818071025d 0x342038c05b159e 0x55c06240d181e6) (w 0x3ce038804100b6 0x4ac1cb86c10109 0x3cc0df80d50c0a 0x39a079c0710082)) (q (w 0x7dc03c80890266 0x1bc11f40898032 0x8c07b8139025f 0x15fc02d808901e2) (w 0x10406987f70182 0xaa2020c45d01e6 0x15fc3338225034e 0x119402040898182))) (q (q (w 0x16c0fb831e8083 0x4f602d8ace81e7 0x21209fc3970111 0x35430281bf0256) (w 0x3b43d64105820a 0x1cd404f803481db 0x6fc069852100b6 0x26a01ac3a5006e)) (q (w 0x7dc044811f000e 0x4ba003c0d30fee 0x3042bf805b01ee 0xd4003c05b000e) (w 0xea01ac037074a 0x1443998a63094a 0x110421f833506c2 0x8f4013848b093e)))))) (q (q (q (q (q (w 0x1c8c3968857013a 0x7dc34c872b0e5e 0x18140df812b0bae 0x35c042402781aa) (w 0x175c0fb80e7030a 0x35430281bf0256 0xcd424f811d00a2 0x6fc082848b090e)) (q (w 0xbc01380d50c0a 0x16c0208035006e 0x1cb201ac059004f 0x1ed201bc72b13fa) (w 0x18140df812b0246 0x3540138035006e 0x16c02080d30aba 0xdc0e387b9098a))) (q (q (w 0x34c2ae8027006a 0x232a01dc05b0082 0x43c094808b0752 0x27f44558147031a) (w 0x99407f82810506 0xdc01d815f033a 0x16c01a81bf0256 0x1574060857f03ee)) (q (w 0x10406a860501a6 0x33201bc4e5004e 0x7dc02d87b50262 0x9c02080c10afe) (w 0xee01a803700e2 0x6fc0af89fd00a9 0x1c401b80350076 0x9e069855d004e)))) (q (q (q (w 0x15c55f403580da 0x137403780a2806f 0x86c112864b01ee 0x66438e805b0e06) (w 0x1c5c01b809a8077 0x34c3fb802703ee 0x6000872c804f 0xd401bc05b041d)) (q (w 0x4ac00f40518082 0x9c06a8605037e 0x34c2ae80510202 0xf9c032401f806a) (w 0x9e00f804103ee 0x9c018c0310bc1 0x104383801f01e6 0x16c01d8702806b))) (q (q (w 0x1c7438a8717087a 0x3cc02080c10c46 0x1b42f04035806a 0xee08e8041004e) (w 0x188c39680a10e5d 0x3dc02d80410182 0x1a32028c06b0076 0xd407a80f7072e)) (q (w 0xec09f803b00a2 0xc201dc03500a2 0x7c0fb802702a2 0x200fc11d0082) (w 0xd402d801f000e 0x13b4000c0410076 0x1c0fb803e800f 0x1e02080d30aba))))) (q (q (q (q (w 0x6003845f0001 0x1e2338037005d 0x1a200fc05b0271 0x30a013c70f0d2a) (w 0x1c013802f00b6 0x1c0a08708800f 0x1c55f40278386 0xd6003813c8063)) (q (w 0xe5c0cc83c50089 0x1fa434f87630ed2 0xd4018832f01ba 0x474003802b098a) (w 0x1cba01bc00716c6 0x3b438b805b0042 0xdc00086fb0056 0x4841fd81028043))) (q (q (w 0x840a4813b0226 0x1eb4005802b0f6a 0x34c3fb80010df6 0x5f2010c007006e) (w 0x138201bc00700b6 0x1d405b81f30416 0xda01dc0ad0266 0xd4018832f074e)) (q (w 0x198407b8ac48063 0x643fb808115f2 0x5401d814901a6 0x16c01886fb0ed6) (w 0x5601080070002 0x5401080070019 0xd61d581608063 0xd457983971921)))) (q (q (q (w 0x540038031003e 0x8408e802b0bc2 0x540758722802b 0x16c05f800700b6) (w 0x7e0368015802a 0x1c5c00a84650155 0x119419780268043 0x7c010801f002a)) (q (w 0x31200fc4ed002b 0x292010c24d1122 0x564372402780b6 0x9c01080f70002) (w 0x16c00a811d01ee 0xecc209810c8003 0x5400380490372 0x402d80fc8043))) (q (q (w 0x862010c11d0042 0x36a013c00700b6 0xbf443b80270186 0x1c00f800100b6) (w 0x52000c0210292 0x4da000c00108be 0x439c870700be 0x1e1318001800e)) (q (w 0x1f1a00ac16d08b1 0x25a00fc7b10356 0x1ee43dd804711d2 0x8606086130df2) (w 0x10a00fc01f0f7d 0x9e0008b2d018e 0x1eca018c27b0001 0x7240004035878a)))))))) (q (q (q (q (q (q (w 0xee0e78000806f 0x201fc07f0001 0x33c00040418106 0x11613980008087) (w 0x2023c2790001 0x23c0004051814e 0x15e043800080ab 0x202cc10b0001)) (q (w 0x454000405b815e 0x196059800080bf 0x2034c5c50001 0x53c000406f8472) (w 0x1fe064800080e3 0x2040c0e10001 0x94000406380c6 0x20e0bd8000804b))) (q (q (w 0x2042c1070001 0x694000408781d2 0xe00180008113 0x203bc0770001) (w 0xa4000404f809e 0x1e00380728003 0xa605b80450351 0x11612581090109)) (q (w 0x24c3808ba30909 0x2162c687b080e7 0x21425088bf0f65 0x1bdc0d58700810b) (w 0x1e344c9876a8117 0xb5c033408f8f5a 0x32940d6406786fe 0x15402780768127)))) (q (q (q (w 0xf1408c8006809f 0x2bda003c0bb0606 0x25e01f807706a2 0x1ca04dc05b0062) (w 0xcd430283a50072 0x16c01f8af701aa 0xc4017809b01ce 0xb42fc80348073)) (q (w 0x8400f8047036a 0xad200fc0d50c0a 0x7c048802d80be 0x2bdc19a83a509da) (w 0x140188155007e 0x7e02d802f0072 0x2c42f08069010d 0xe8403a83a51356))) (q (q (w 0x21dc517804c806b 0x13b401cc0e701b2 0x7e00f802f006a 0x1cb201dc03b0259) (w 0xec023403f8196 0x154015807709da 0x13b400a80468077 0x154015803b000a)) (q (w 0x1e4c0d5878a802b 0xf400d403b8f12 0x1ec011401b81f2 0x8404580f1007a) (w 0xec06c88770036 0x5403b81550016 0x85a005c01f0056 0x13b4005401b9326))))) (q (q (q (q (w 0x8e01d878c8017 0xb604880050059 0x84072801b011d 0x5540498023005a) (w 0x13b401580dd120e 0x7c00a802f0016 0x3401c400b8062 0x13b4005801f005e)) (q (w 0x19bc4bf86ec8017 0x5637881bb0df2 0x6e37c808b0df5 0x6a005c0110015) (w 0x15401384ed00ba 0xc4015800b02aa 0xa404c8018803f 0x16b403580148033))) (q (q (w 0xbc02b801901b2 0x3ec01880ad0056 0x25a00ac011003e 0xa7409340198792) (w 0x6c049801901ce 0x16e443b83a5022e 0x16c57b833501b2 0x12c015803102aa)) (q (w 0x5541d2801b10ee 0xbc01580d90062 0x3f200cc01109da 0xbec1d984e10236) (w 0xc16b80b50092 0x11c01984588037 0xac005801b01ce 0xc0178019002a)))) (q (q (q (w 0xbec05a40038062 0x6e02482cf021a 0x24c04681790f55 0x6c088401f8046) (w 0x64005802f0006 0x2a40e280668007 0x64005802f026a 0x442010c0030152)) (q (w 0x6c09a402781a2 0xc0548021004e 0xe27680190016 0x15408d898d01c5) (w 0xe9c08b80fd0062 0xc0568059002a 0x49409a400b8016 0x2a41cc807d0082))) (q (q (w 0x2c02180ad005e 0x34088400b8006 0xe001800b005e 0x6d42458085030d) (w 0xe9457b80bd066a 0x3543028057012e 0x2e0188003006a 0x1c2006c07f0005)) (q (w 0xe94006800502b6 0x2c2f0800300ae 0x16018802b005e 0x11c01b812d00a1) (w 0x2e02a802b0006 0xc04a80610101 0x1dc030806e801b 0x374483803f001a)))))) (q (q (q (q (w 0x14015802f002e 0x20c001805702aa 0xcbc049400d8006 0x554005800d0112) (w 0x94015802f0bc2 0x1601880050006 0x8c3bd80070ef1 0x16942dc8907003e)) (q (w 0x37403c806310ee 0x7410a809301b2 0x14c00082411936 0x15402780e300ca) (w 0xc022802b02aa 0x13b401780050062 0xc2000c06d0022 0x44000800381be))) (q (q (w 0x3bc05480028003 0x2001c0d910ee 0xb0c00040058012 0x260078000800f) (w 0x2005c0130001 0x2ba439c400d8582 0x2400080050016 0x26008839e800b)) (q (w 0x22005c1770001 0x12003c00d000e 0xc0c05c874908be 0x1d3400580070e82) (w 0x439c800508ba 0x3005e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h94 h95 h108 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1363 u31 31) u59 59),Z2647,Z3833⟩,⟨(R u15 Z519 15),Z1501,(R (R Z2911 u104 104) u128 128),Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R u63 Z3266 63),Z4049⟩,⟨(R u82 Z1103 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3615,Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1398,Z2700,Z3868⟩,⟨Z575,Z1521,Z2966,Z3994⟩,⟨Z917,(R u110 (R u98 Z1948 98) 110),Z3339,Z4066⟩,⟨Z1210,(R u112 (R u110 Z2356 110) 112),Z3670,Z4148⟩⟩,⟨⟨(R u65 Z231 65),Z1424,Z2757,Z3918⟩,⟨Z638,(R u98 (R u65 Z1692 65) 98),Z3016,Z4015⟩,⟨Z966,Z2080,Z3491,Z4084⟩,⟨Z1251,(R u63 (R u15 Z2402 15) 63),Z3737,Z4164⟩⟩,⟨⟨(R u65 Z446 65),Z1446,(R u127 (R u119 Z2840 119) 127),Z3936⟩,⟨(R (R (R Z697 u6 6) u16 16) u46 46),Z1765,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4032⟩,⟨Z1039,(R u34 Z2125 34),Z3560,Z4104⟩,⟨Z1286,(R u98 (R u82 Z2583 82) 98),Z3795,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1369,(R Z2671 u36 36),Z3840⟩,⟨(R u15 Z531 15),Z1506,(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,(R u63 Z3273 63),Z4053⟩,⟨Z1129,Z2233,Z3619,Z4127⟩⟩,⟨⟨(R u65 Z130 65),Z1402,(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨Z618,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2972,Z3998⟩,⟨Z934,(R (R Z2006 u104 104) u111 111),Z3434,Z4072⟩,⟨Z1223,(R u110 Z2365 110),Z3689,Z4152⟩⟩,⟨⟨(R u65 Z239 65),Z1428,Z2778,Z3923⟩,⟨Z653,(R u98 Z1730 98),Z3088,Z4019⟩,⟨(R u82 Z997 82),Z2089,Z3500,Z4092⟩,⟨Z1262,Z2512,Z3756,Z1262⟩⟩,⟨⟨(R u65 Z452 65),Z1455,(R u127 (R u119 Z2847 119) 127),Z3941⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z1779,Z3190,Z4036⟩,⟨Z1051,(R u98 Z2152 98),Z3577,Z4109⟩,⟨(R u18 Z1299 18),Z2610,Z3803,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1388 u95 95),Z2681,Z3854⟩,⟨Z548,Z1510,Z2948,Z3983⟩,⟨(R u82 Z902 82),Z1898,Z3321,Z4058⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2299 u46 46) u61 61),Z3635,Z4131⟩⟩,⟨⟨Z194,Z1407,(R u119 Z2727 119),Z3881⟩,⟨(R u15 Z622 15),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2991,Z4007⟩,⟨Z938,(R u40 (R u8 Z2027 8) 40),Z3460,Z4076⟩,⟨(R Z1232 u72 72),(R u112 (R u110 Z2370 110) 112),Z3704,Z4156⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1433,Z2793,Z3927⟩,⟨(R Z665 u79 79),(R u98 Z1737 98),(R Z3093 u59 59),Z4023⟩,⟨(R u82 Z1009 82),Z2103,Z3525,Z4096⟩,⟨Z1268,Z2538,Z3774,Z1268⟩⟩,⟨⟨Z472,(R (R Z1473 u31 31) u61 61),(R u119 Z2855 119),Z3945⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),Z1790,(R (R Z3200 u46 46) u61 61),Z4040⟩,⟨Z1064,(R Z2191 u59 59),Z3589,Z4113⟩,⟨(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3813,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z1393 u95 95) u123 123),Z2693,Z3861⟩,⟨(R Z560 u79 79),Z1515,(R (R Z2961 u123 123) u125 125),Z3987⟩,⟨(R u82 Z910 82),Z1905,Z3331,Z4062⟩,⟨(R u119 Z1162 119),(R u110 Z2309 110),Z3644,Z4144⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z1414,(R Z2751 u125 125),Z3885⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1666 1) 34),Z2998,Z4011⟩,⟨Z960,Z2067,Z3465,Z4080⟩,⟨Z1239,(R u63 Z2396 63),Z3722,Z4160⟩⟩,⟨⟨Z429,Z1439,Z2802,Z3932⟩,⟨(R (R Z692 u6 6) u16 16),(R u98 (R Z1745 u66 66) 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4028⟩,⟨Z1027,Z2112,Z3540,Z4100⟩,⟨Z1280,(R u34 (R u18 Z2557 18) 34),Z3789,Z1280⟩⟩,⟨⟨Z512,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2881 u24 24) u55 55),Z3949⟩,⟨(R u112 (R u80 Z819 80) 112),Z1798,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4045⟩,⟨Z1076,Z2211,Z3602,Z4118⟩,⟨Z1343,(R u119 Z2627 119),Z3827,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1364 u31 31) u59 59),Z2652,Z3835⟩,⟨Z522,Z1502,Z2912,Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,(R u63 Z3268 63),Z4050⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3616,Z4123⟩⟩,⟨⟨(R u65 Z127 65),Z1399,Z2707,Z3873⟩,⟨(R Z588 u16 16),Z1522,Z2968,Z3995⟩,⟨Z922,Z1958,Z3341,Z4067⟩,⟨Z1212,(R u112 (R u110 Z2357 110) 112),Z3684,Z4149⟩⟩,⟨⟨(R u65 Z232 65),Z1425,Z2761,Z3920⟩,⟨Z643,(R u98 (R u65 Z1694 65) 98),Z3017,Z4016⟩,⟨(R u18 Z972 18),Z2083,Z3493,Z4088⟩,⟨Z1254,Z2488,Z3738,Z4165⟩⟩,⟨⟨(R u65 Z447 65),Z1447,(R u127 (R u119 Z2841 119) 127),Z3937⟩,⟨(R u110 (R u80 Z701 80) 110),(R Z1768 u36 36),(R (R Z3123 u108 108) u128 128),Z4033⟩,⟨Z1043,(R u34 Z2131 34),Z3572,Z4106⟩,⟨Z1288,(R u98 (R u82 Z2586 82) 98),Z3799,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,(R Z2673 u36 36),Z3841⟩,⟨Z542,Z1507,(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R Z3290 u48 48),Z4054⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2239,Z3620,Z4128⟩⟩,⟨⟨(R Z139 u68 68),Z1403,(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R u15 Z619 15),(R (R Z1628 u24 24) u31 31),Z2977,Z4004⟩,⟨Z935,(R u40 Z2014 40),Z3445,Z4073⟩,⟨Z1226,(R u112 (R u110 Z2367 110) 112),Z3690,Z4153⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1429,Z2779,Z3924⟩,⟨Z654,(R u98 Z1732 98),Z3089,Z4020⟩,⟨(R u82 Z998 82),Z2091,Z3517,Z4093⟩,⟨Z1264,Z2513,Z3763,Z1264⟩⟩,⟨⟨Z455,(R (R Z1469 u31 31) u61 61),(R u127 (R u119 Z2849 119) 127),Z3942⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),Z1780,Z3195,Z4037⟩,⟨Z1057,(R u110 (R u98 Z2160 98) 110),Z3578,Z4110⟩,⟨(R u18 Z1306 18),(R (R Z2615 u55 55) u59 59),Z3806,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1389 u95 95) u123 123),Z2690,Z3858⟩,⟨Z554,Z1512,Z2958,Z3984⟩,⟨(R u82 Z906 82),Z1900,Z3325,Z4059⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2300 u46 46) u61 61),Z3637,Z4132⟩⟩,⟨⟨(R u1 Z211 1),Z1411,(R u119 Z2730 119),Z3882⟩,⟨Z628,(R u80 Z1649 80),Z2992,Z4008⟩,⟨Z948,(R (R u40 (R Z2032 u36 36) 40) u48 48),Z3462,Z4077⟩,⟨(R Z1233 u72 72),(R u112 (R u110 Z2371 110) 112),Z3716,Z4157⟩⟩,⟨⟨Z406,Z1436,Z2794,Z3928⟩,⟨(R Z666 u79 79),(R u98 Z1739 98),(R Z3094 u59 59),Z4024⟩,⟨(R u82 Z1011 82),Z2106,Z3536,Z4097⟩,⟨Z1273,Z2539,Z3784,Z1273⟩⟩,⟨⟨Z486,Z1490,Z2859,Z3946⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1792,(R (R Z3201 u46 46) u61 61),Z4042⟩,⟨Z1069,(R Z2193 u59 59),Z3591,Z4114⟩,⟨(R u82 Z1329 82),(R u119 Z2621 119),Z3817,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1394,Z2695,Z3862⟩,⟨(R Z561 u79 79),Z1516,(R Z2963 u125 125),Z3988⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1906 34) 40),Z3333,Z4063⟩,⟨(R u119 Z1168 119),(R u110 Z2311 110),Z3661,Z4145⟩⟩,⟨⟨(R u65 Z221 65),Z1420,Z2753,Z3886⟩,⟨(R u15 Z633 15),(R u34 (R u1 Z1668 1) 34),Z3003,Z4012⟩,⟨Z961,Z2070,Z3467,Z4081⟩,⟨Z1242,(R u63 (R u15 Z2398 15) 63),Z3724,Z4161⟩⟩,⟨⟨(R u65 Z437 65),Z1440,Z2804,Z3933⟩,⟨(R (R (R Z693 u6 6) u16 16) u46 46),Z1746,(R (R Z3119 u123 123) u128 128),Z4029⟩,⟨Z1032,Z2114,Z3542,Z4101⟩,⟨Z1282,(R u34 (R u18 Z2560 18) 34),Z3791,Z1282⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u119 Z2886 119),Z3950⟩,⟨(R u112 (R u80 Z822 80) 112),(R u98 Z1828 98),(R u63 Z3235 63),Z4046⟩,⟨(R u18 Z1081 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3604,Z4119⟩,⟨Z1344,(R u119 Z2632 119),Z3828,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1366 u31 31) u59 59),Z2656,Z3837⟩,⟨(R u15 Z529 15),Z1503,(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z1867,(R u63 Z3269 63),Z4051⟩,⟨(R u82 Z1115 82),Z2226,Z3617,Z4125⟩⟩,⟨⟨(R u65 Z128 65),Z1400,Z2710,Z3874⟩,⟨(R u80 Z597 80),Z1606,Z2969,Z3996⟩,⟨Z924,(R u40 Z1959 40),Z3363,Z4068⟩,⟨Z1213,(R u112 (R u110 Z2358 110) 112),Z3686,Z4150⟩⟩,⟨⟨(R u65 Z237 65),Z1426,Z2767,Z3921⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),Z3071,Z4017⟩,⟨(R u18 Z974 18),Z2086,Z3495,Z4090⟩,⟨Z1256,Z2499,Z3739,Z4166⟩⟩,⟨⟨(R u65 Z449 65),Z1452,(R u127 (R u119 Z2843 119) 127),Z3938⟩,⟨(R u110 (R u80 Z710 80) 110),Z1777,Z3177,Z4034⟩,⟨Z1044,(R u110 (R u98 Z2148 98) 110),Z3574,Z4107⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2587 82) 98),Z3800,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1375,Z2678,Z3848⟩,⟨Z546,Z1508,Z2946,Z3960⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,Z3317,Z4055⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2276,Z3632,Z4129⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1404,(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u15 Z620 15),(R (R Z1629 u16 16) u31 31),Z2978,Z4005⟩,⟨Z936,(R u40 (R u8 Z2015 8) 40),Z3452,Z4074⟩,⟨(R Z1229 u72 72),(R u112 (R u110 Z2368 110) 112),Z3697,Z4154⟩⟩,⟨⟨Z342,Z1430,Z2781,Z3925⟩,⟨Z663,(R u98 Z1735 98),Z3091,Z4021⟩,⟨(R u82 Z1000 82),Z2094,Z3521,Z4094⟩,⟨Z1265,Z2525,Z3765,Z1265⟩⟩,⟨⟨Z460,(R (R Z1470 u31 31) u61 61),(R u127 (R u119 Z2850 119) 127),Z3943⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1781,(R (R Z3198 u46 46) u61 61),Z4038⟩,⟨Z1058,(R u110 (R u98 Z2161 98) 110),Z3579,Z4111⟩,⟨(R u82 Z1316 82),(R (R Z2616 u55 55) u59 59),Z3808,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1390 u95 95) u123 123),Z2691,Z3859⟩,⟨Z558,Z1513,(R (R Z2959 u123 123) u125 125),Z3985⟩,⟨(R u82 Z907 82),Z1901,Z3327,Z4060⟩,⟨Z1156,(R Z2302 u61 61),Z3639,Z4142⟩⟩,⟨⟨(R u1 Z212 1),Z1412,Z2733,Z3883⟩,⟨(R u15 Z630 15),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2995,Z4009⟩,⟨Z951,Z2064,Z3463,Z4078⟩,⟨Z1235,(R u110 Z2380 110),Z3718,Z4158⟩⟩,⟨⟨(R u1 Z417 1),Z1437,Z2795,Z3929⟩,⟨(R Z670 u79 79),(R u98 Z1740 98),(R Z3096 u59 59),Z4026⟩,⟨Z1023,Z2109,Z3538,Z4098⟩,⟨Z1274,Z2541,Z3786,Z1274⟩⟩,⟨⟨(R Z507 u66 66),(R (R Z1494 u94 94) u95 95),(R u40 Z2871 40),Z3947⟩,⟨(R u80 Z815 80),Z1795,(R (R Z3202 u46 46) u61 61),Z4043⟩,⟨Z1072,(R Z2195 u59 59),Z3595,Z4116⟩,⟨(R Z1337 u94 94),Z2623,Z3823,(R Z1337 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1395,Z2696,Z3864⟩,⟨(R Z563 u79 79),Z1519,(R (R Z2964 u123 123) u125 125),Z3992⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1917 34) 40),Z3335,Z4064⟩,⟨(R u119 Z1171 119),Z2320,Z3663,Z4146⟩⟩,⟨⟨(R u65 Z225 65),Z1421,Z2755,Z3890⟩,⟨(R u15 Z634 15),(R u34 (R u1 Z1669 1) 34),Z3004,Z4013⟩,⟨Z963,Z2076,Z3488,Z4082⟩,⟨Z1247,(R u63 Z2399 63),Z3733,Z4162⟩⟩,⟨⟨(R u65 Z440 65),Z1441,(R u127 (R u119 Z2834 119) 127),Z3934⟩,⟨(R (R Z694 u16 16) u46 46),Z1763,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4030⟩,⟨Z1037,Z2115,Z3543,Z4102⟩,⟨Z1283,(R u34 (R u18 Z2561 18) 34),Z3792,Z1283⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z1498 u94 94) u125 125),(R u119 Z2889 119),Z3951⟩,⟨(R u80 (R (R Z824 u72 72) u79 79) 80),(R (R (R Z1850 u68 68) u104 104) u108 108),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4047⟩,⟨(R u18 Z1083 18),(R (R Z2218 u108 108) u111 111),Z3613,Z4120⟩,⟨Z1349,(R u119 Z2633 119),Z3829,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1367 u31 31) u59 59),Z2665,Z3839⟩,⟨(R u15 Z530 15),Z1504,(R (R Z2934 u59 59) u61 61),Z3957⟩,⟨(R u82 (R u65 Z859 65) 82),Z1868,(R u63 Z3271 63),Z4052⟩,⟨(R Z1126 u94 94),Z2227,Z3618,Z4126⟩⟩,⟨⟨(R u65 Z129 65),Z1401,Z2719,Z3875⟩,⟨(R (R Z615 u68 68) u108 108),Z1619,Z2971,Z3997⟩,⟨Z926,(R (R Z1984 u7 7) u55 55),Z3405,Z4069⟩,⟨Z1217,(R u112 (R u110 Z2359 110) 112),Z3688,Z4151⟩⟩,⟨⟨(R u65 Z238 65),Z1427,Z2768,Z3922⟩,⟨Z652,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3087,Z4018⟩,⟨(R u18 Z985 18),Z2088,Z3496,Z4091⟩,⟨Z1260,Z2511,Z3741,Z4167⟩⟩,⟨⟨(R u65 Z450 65),Z1453,(R u127 (R u119 Z2846 119) 127),Z3939⟩,⟨(R u15 Z737 15),Z1778,Z3188,Z4035⟩,⟨Z1048,(R u98 Z2151 98),Z3575,Z4108⟩,⟨(R u18 Z1297 18),Z2594,Z3801,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,Z2679,Z3849⟩,⟨Z547,Z1509,Z2947,Z3982⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,Z3318,Z4057⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2297 u46 46) u61 61),Z3633,Z4130⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1406,(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨(R u15 Z621 15),(R (R (R Z1630 u16 16) u24 24) u31 31),Z2989,Z4006⟩,⟨Z937,(R u40 (R u8 Z2021 8) 40),Z3458,Z4075⟩,⟨(R Z1231 u72 72),(R u112 (R u110 Z2369 110) 112),Z3703,Z4155⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1432,Z2788,Z3926⟩,⟨Z664,(R u98 Z1736 98),(R Z3092 u59 59),Z4022⟩,⟨(R u82 Z1007 82),Z2102,Z3524,Z4095⟩,⟨Z1267,Z2537,Z3773,Z1267⟩⟩,⟨⟨Z471,(R (R Z1471 u31 31) u61 61),(R u127 (R u119 Z2852 119) 127),Z3944⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),Z1789,(R Z3199 u61 61),Z4039⟩,⟨Z1063,Z2170,Z3582,Z4112⟩,⟨(R u82 Z1322 82),(R (R Z2619 u55 55) u59 59),Z3809,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1392 u95 95) u123 123),Z2692,Z3860⟩,⟨(R Z559 u79 79),Z1514,(R (R Z2960 u123 123) u125 125),Z3986⟩,⟨(R u82 Z909 82),Z1903,Z3328,Z4061⟩,⟨(R u119 Z1159 119),(R u110 Z2307 110),Z3641,Z4143⟩⟩,⟨⟨(R u1 Z213 1),Z1413,(R u119 Z2739 119),Z3884⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1663 1) 34),Z2997,Z4010⟩,⟨Z952,Z2065,Z3464,Z4079⟩,⟨Z1236,(R u63 Z2394 63),Z3719,Z4159⟩⟩,⟨⟨(R u1 Z420 1),Z1438,Z2800,Z3930⟩,⟨Z671,(R u98 Z1742 98),Z3112,Z4027⟩,⟨Z1025,Z2111,Z3539,Z4099⟩,⟨Z1277,(R u34 (R u18 Z2551 18) 34),Z3787,Z1277⟩⟩,⟨⟨(R Z510 u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u40 Z2876 40),Z3948⟩,⟨(R u112 (R u80 Z816 80) 112),Z1796,(R u110 Z3220 110),Z4044⟩,⟨Z1075,(R Z2196 u59 59),Z3596,Z4117⟩,⟨Z1341,(R u119 Z2626 119),Z3826,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1397,Z2697,Z3866⟩,⟨Z569,Z1520,Z2965,Z3993⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u98 Z1936 98) 110),Z3337,Z4065⟩,⟨(R Z1176 u95 95),(R (R Z2328 u111 111) u125 125),Z3665,Z4147⟩⟩,⟨⟨(R u65 Z227 65),Z1423,Z2756,Z3892⟩,⟨Z637,(R u98 (R u65 Z1689 65) 98),Z3015,Z4014⟩,⟨Z964,Z2077,Z3489,Z4083⟩,⟨Z1248,(R u63 (R u15 Z2401 15) 63),Z3735,Z4163⟩⟩,⟨⟨(R u65 Z443 65),Z1444,(R u127 (R u119 Z2837 119) 127),Z3935⟩,⟨(R (R (R Z695 u6 6) u16 16) u46 46),Z1764,(R (R Z3121 u108 108) u123 123),Z4031⟩,⟨Z1038,Z2117,Z3553,Z4103⟩,⟨Z1285,(R u98 (R u82 Z2577 82) 98),Z3794,Z1285⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),(R u119 Z2892 119),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R u63 Z3265 63),Z4048⟩,⟨(R u18 Z1094 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3614,Z4121⟩,⟨Z1355,(R Z2644 u123 123),Z3830,Z1355⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
