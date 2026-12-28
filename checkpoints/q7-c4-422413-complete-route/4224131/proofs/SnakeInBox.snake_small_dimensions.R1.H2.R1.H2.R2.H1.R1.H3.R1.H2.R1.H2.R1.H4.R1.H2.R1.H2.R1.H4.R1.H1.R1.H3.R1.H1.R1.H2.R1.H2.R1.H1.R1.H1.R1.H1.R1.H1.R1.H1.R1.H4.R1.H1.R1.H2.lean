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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138553901154406) (lf 155655) (lf 155655)) (lf 1396146674501828630) (lf 778319) (lf 3293523)) (node (lf 1677910023) (lf 33539064438813) (lf 68726792478765) (lf 3473791)) (node (lf 157236471218198) (lf 113813212455051) (lf 9150688575524852891828) (lf 16107044899)) (node (lf 8633859947400709554314) (lf 1540282755446358086) (lf 3408159) (lf 136352327729216))) (node (node (lf 10134610055) (lf 35737953558553) (lf 1876195) (lf 3162467)) (node (lf 963870386017198214) (lf 106115288670369) (lf 1974503) (lf 119856968712216)) (node (lf 1417379) (lf 15906611405) (lf 70926889558125) (lf 11677769774)) (node (lf 11879702695) (lf 2040021) (lf 3408175) (lf 16241942642))) (node (node (lf 11476770955) (lf 136902151184567) (lf 1908841) (lf 3285391)) (node (lf 6107127819) (lf 1745097) (lf 64329148555315) (lf 13087506460)) (node (lf 56628540137479) (lf 63227757764691) (lf 1056863) (lf 15369420854)) (node (lf 63225610002451) (lf 990912328639266970) (lf 3391803) (lf 14362124374))) (node (node (lf 12013707411) (lf 1414163272303001642) (lf 59930564976683) (lf 3375481)) (node (lf 1279072873654468628) (lf 118211393151111) (lf 66528306159669) (lf 12482723875)) (node (lf 15637881001) (lf 8929188018558074372242) (lf 3350935) (lf 128655343566906)) (node (lf 8929061900174174208146) (lf 14832853149) (lf 3260741) (lf 15435874405)))) (node (node (node (node (lf 1335431) (lf 138554169589866) (lf 1335431) (lf 1335431)) (lf 101717107957911) (lf 63229100089443) (lf 3473751)) (node (lf 5838659603) (lf 68723839311917) (lf 110016824881924623227781164) (lf 3342721)) (node (lf 12953329817) (lf 120410416439435) (lf 70926621122665) (lf 16643981347)) (node (lf 7315365933) (lf 14430134471) (lf 3522847) (lf 14362001475))) (node (node (lf 13355901063) (lf 66524279136281) (lf 1892455) (lf 3424615)) (node (lf 10805780629) (lf 106115221553312) (lf 1925327) (lf 128653061865496)) (node (lf 1876137) (lf 5302214727) (lf 68726792364093) (lf 131953073193006)) (node (lf 106114751783085) (lf 2039961) (lf 3522863) (lf 16913031292))) (node (node (lf 13624369291) (lf 136902151184565) (lf 66528037642281) (lf 3457393)) (node (lf 120407060603027) (lf 1876181) (lf 1666395090623021106) (lf 10469810204)) (node (lf 127005875314855) (lf 63227757748243) (lf 8658067521) (lf 133053121708086)) (node (lf 102816619602099) (lf 1810525) (lf 3522875) (lf 131955757547606))) (node (node (lf 14161207443) (lf 102816351084699) (lf 1630362445917274154) (lf 3539321)) (node (lf 121506840682651) (lf 8486466154191170060422) (lf 68727597867061) (lf 1597603)) (node (lf 58827831877675) (lf 7852499029) (lf 3514795) (lf 138550948364346)) (node (lf 7852171315) (lf 16980353237) (lf 3244363) (lf 16107044965)))) (node (node (node (node (lf 1597579) (lf 136355683172466) (lf 1597579) (lf 1597579)) (lf 101167352135830) (lf 133606435250403) (lf 3391835)) (node (lf 118207768879251) (lf 95509714830349899919687724) (lf 130307900154029) (lf 95667712540696)) (node (lf 417827) (lf 1679437) (lf 1693423836756607032) (lf 100067235512366)) (node (lf 15906250925) (lf 1761493) (lf 3260709) (lf 1876163))) (node (node (lf 335897) (lf 66524816023577) (lf 1612345848116297798) (lf 3359083)) (node (lf 1946378259) (lf 811075) (lf 1695919) (lf 138548666662936)) (node (lf 1026919682631073954) (lf 13893197967) (lf 14020102025498287898684) (lf 102266795671606)) (node (lf 132504104607913) (lf 12765570287955625001034) (lf 3359031) (lf 15369617486))) (node (node (lf 95667109314694) (lf 7084382990303170461848) (lf 136904835915945) (lf 3391859)) (node (lf 120409073868947) (lf 47834057990151) (lf 134156727894194) (lf 131951865233436)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 14167680481138641338432) (lf 12482797626)) (node (lf 133603213615283) (lf 51133398229021) (lf 3408193) (lf 14630559834))) (node (node (lf 7748434236364146507923) (lf 12550750362) (lf 15906726059) (lf 3391869)) (node (lf 990878240020267148) (lf 50033081294923) (lf 136905641320629) (lf 14362632278)) (node (lf 58827831861259) (lf 1810645) (lf 3391763) (lf 117660629778496)) (node (lf 16443154611) (lf 16980353181) (lf 3457359) (lf 16643981413)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 827491) (lf 3539291)) (node (lf 118209782145159) (lf 1441222253865304120) (lf 139104127393965) (lf 10201096216)) (node (lf 1466531) (lf 893005) (lf 16712114361) (lf 13087653934)) (node (lf 20267261990) (lf 2040023) (lf 3162411) (lf 15705071722))) (node (node (lf 5033517067) (lf 101717107974297) (lf 15638257831) (lf 3539307)) (node (lf 50031738724379) (lf 1859779) (lf 16175177905) (lf 100066027552796)) (node (lf 56628540153895) (lf 925773) (lf 16980541676) (lf 113261912113206)) (node (lf 63225610018867) (lf 121510733439131) (lf 3506487) (lf 133054732320846))) (node (node (lf 3422740499) (lf 33539064487979) (lf 9150634525732254580904) (lf 3539315)) (node (lf 1286173) (lf 12027736550504384708614) (lf 133605831098546) (lf 11677319203)) (node (lf 12416524455) (lf 120410953375891) (lf 3260675) (lf 119859250413626)) (node (lf 133603213598867) (lf 12839352759550854397980) (lf 3547567) (lf 131956025983066))) (node (node (lf 954862087250813074) (lf 35738222026781) (lf 1062978719843958954) (lf 3359103)) (node (lf 157236471218198) (lf 58829174300683) (lf 139104933028021) (lf 15435874339)) (node (lf 129205167038635) (lf 14832803989) (lf 3244315) (lf 126456722931776)) (node (lf 31339772796967) (lf 6376087631) (lf 3211601) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131957099724906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1396146674501730326) (lf 1810593) (lf 3359063)) (node (lf 3691192343) (lf 68723570860077) (lf 68727060930637) (lf 3506559)) (node (lf 106113677893785) (lf 129207314784459) (lf 9298262528114529304756) (lf 16107462768)) (node (lf 1417261) (lf 1540282755446358038) (lf 3440927) (lf 138551351017536))) (node (node (lf 11208351879) (lf 66524816023607) (lf 1908965) (lf 3309923)) (node (lf 3825410071) (lf 12953518256) (lf 1974479) (lf 10201374744)) (node (lf 1482915) (lf 15906480269) (lf 70926889558077) (lf 15369355310)) (node (lf 11745452199) (lf 1745049) (lf 3440943) (lf 16643981379))) (node (node (lf 10403045515) (lf 101717107875993) (lf 66528037642343) (lf 3375473)) (node (lf 6107389979) (lf 1876169) (lf 1666395641519816786) (lf 113260167282716)) (node (lf 88858040197222780681601030) (lf 63228026200147) (lf 25636634718) (lf 126456051843126)) (node (lf 92484965266054652776169490) (lf 120960977617050) (lf 3440955) (lf 15369683030))) (node (node (lf 14161191059) (lf 1414163272303001626) (lf 58830516477995) (lf 3424633)) (node (lf 1279072875734867994) (lf 127008023044231) (lf 68727329415253) (lf 12483584058)) (node (lf 1400875) (lf 8929206032956583854226) (lf 3416479) (lf 131953878499386)) (node (lf 1482805) (lf 139103053766869) (lf 3293509) (lf 15436914790)))) (node (node (node (node (lf 1597575) (lf 133057014022256) (lf 1597575) (lf 1597575)) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 3691175943) (lf 68723839311901) (lf 139104396091627) (lf 85772107743256)) (node (lf 105563922071704) (lf 129207314768011) (lf 70926621024313) (lf 16644333688)) (node (lf 11879686315) (lf 14430134423) (lf 3178789) (lf 14362894422))) (node (node (lf 13356032135) (lf 66524816023605) (lf 57731273482311) (lf 3457383)) (node (lf 12416458905) (lf 581699) (lf 1925295) (lf 131951596797976)) (node (lf 1482925) (lf 52232104534087) (lf 14020102025498824900700) (lf 133052584837166)) (node (lf 106114751783081) (lf 1117010369560772760) (lf 3162419) (lf 117661569302606))) (node (node (lf 13624500363) (lf 106115288604825) (lf 13282196226605860028456) (lf 3482023)) (node (lf 102814874558603) (lf 1026937276964864194) (lf 134706483716275) (lf 15369207836)) (node (lf 100617059360903) (lf 63228026183699) (lf 8658034801) (lf 136351656640566)) (node (lf 100617462112403) (lf 68725718605909) (lf 3277117) (lf 133055269191766))) (node (node (lf 12013756563) (lf 102816283967642) (lf 1630361895557480490) (lf 3187075)) (node (lf 720662262378037388) (lf 1646791) (lf 112434528969722038816768052) (lf 13825064995)) (node (lf 32438747488267) (lf 1745107) (lf 3547567) (lf 12885450816)) (node (lf 4094107701) (lf 14832803997) (lf 3293515) (lf 16108003440)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 101167352037526) (lf 8634112179769926238370) (lf 3440987)) (node (lf 100615582834823) (lf 95509714830349899516968988) (lf 139104396091597) (lf 100065759117336)) (node (lf 811043) (lf 630859) (lf 1693419988130267192) (lf 102266258800686)) (node (lf 1433647) (lf 16711868629) (lf 3309861) (lf 15435874371))) (node (node (lf 1138699) (lf 66524279021593) (lf 1612345848116297766) (lf 3391851)) (node (lf 1946378251) (lf 1630403) (lf 1080992568866095278) (lf 10469269532)) (node (lf 1368103) (lf 113813011087502) (lf 14020088509751603462204) (lf 105565330604086)) (node (lf 1080961229026328744) (lf 12765570287955625000986) (lf 3408183) (lf 126457662455886))) (node (node (lf 1204243) (lf 9150418326558640242840) (lf 136905372803273) (lf 3424627)) (node (lf 120409073868939) (lf 56630151012359) (lf 134156727763122) (lf 133051376877596)) (node (lf 3825541159) (lf 118211795902611) (lf 3162371) (lf 13087752250)) (node (lf 102816619585683) (lf 68725718605853) (lf 3440961) (lf 15369715802))) (node (node (lf 15944596496403) (lf 102816283967642) (lf 130307900334251) (lf 3416479)) (node (lf 990879889489035404) (lf 58829979623499) (lf 139104664576213) (lf 14630469667)) (node (lf 90067113590792198824411146) (lf 2007253) (lf 3375385) (lf 119859653066816)) (node (lf 12416622741) (lf 139103053652125) (lf 3490127) (lf 16644874360)))) (node (node (node (lf 2617434119) (lf 31339772813337) (lf 860261) (lf 3244381)) (node (lf 819738705199775878) (lf 1441222253865304120) (lf 8855504637150434525356) (lf 13087473688)) (node (lf 1859747) (lf 7315628109) (lf 16712016057) (lf 113261375242286)) (node (lf 166029410254886) (lf 1761433) (lf 3244331) (lf 16107044931))) (node (node (lf 1197998185629564939) (lf 136901614297269) (lf 15504007367) (lf 3244397)) (node (lf 3959644179) (lf 1459221260487196738) (lf 16175145137) (lf 102265050841116)) (node (lf 30239724199943) (lf 184725470298188) (lf 16980541660) (lf 117659958689846)) (node (lf 63225878454323) (lf 121510733373595) (lf 3522871) (lf 136353267253326))) (node (node (lf 5570224147) (lf 33539064487963) (lf 9150666052578913616040) (lf 3309941)) (node (lf 51131384569883) (lf 118211393167559) (lf 2007157) (lf 11678277678)) (node (lf 15637749927) (lf 133605092909203) (lf 3285391) (lf 12483076154)) (node (lf 6863008549520194945170) (lf 14832853205) (lf 3178821) (lf 133055537627226))) (node (node (lf 1237015) (lf 68723839311931) (lf 1941613) (lf 3383707)) (node (lf 157236471218198) (lf 58829979607051) (lf 139104664330421) (lf 15436374118)) (node (lf 102816082649227) (lf 16443416725) (lf 3391773) (lf 128655746220096)) (node (lf 31339772796951) (lf 778331) (lf 3293521) (lf 131956831289446))))) (node (node (node (node (node (lf 1138823) (lf 133056611369066) (lf 1138823) (lf 1138823)) (lf 1396146124410372118) (lf 1802400) (lf 3408215)) (node (lf 5838675991) (lf 68723570860061) (lf 68727060930605) (lf 3539327)) (node (lf 10805813401) (lf 120410282221707) (lf 9298276040562678857908) (lf 16241279011)) (node (lf 4094009387) (lf 1540282755446259734) (lf 3473695) (lf 13825065027))) (node (node (lf 13355835527) (lf 31339772715033) (lf 1941733) (lf 3342691)) (node (lf 1261038683667218452) (lf 12953518240) (lf 1974447) (lf 15369175064)) (node (lf 1417385) (lf 1062970472097464460) (lf 70926889492573) (lf 126455514972206)) (node (lf 11745452175) (lf 2040009) (lf 3457327) (lf 16644595832))) (node (node (lf 11476787339) (lf 136901614297257) (lf 62129454243881) (lf 3408241)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 1666395641519816754) (lf 117658213859356)) (node (lf 100617059377319) (lf 63228026216531) (lf 8658067577) (lf 128655075131446)) (node (lf 92487031301390908245950482) (lf 120960977551514) (lf 3473723) (lf 126458199326806))) (node (node (lf 10403111059) (lf 1414163272302936090) (lf 1630362445917470794) (lf 3449251)) (node (lf 1279072875734867988) (lf 8486466157489772093634) (lf 68727329415221) (lf 12885426211)) (node (lf 32438747504683) (lf 6241820755) (lf 3449251) (lf 133053390143546)) (node (lf 3825639475) (lf 139103053766861) (lf 3342661) (lf 15704342629)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3539287)) (node (lf 5838659591) (lf 68723570810909) (lf 139104127639757) (lf 10200834072)) (node (lf 319523) (lf 8634004080183119200394) (lf 1693423836756607080) (lf 16912449571)) (node (lf 15906218155) (lf 14430036119) (lf 3195173) (lf 14630469699))) (node (node (lf 891803995751956615) (lf 66524279119897) (lf 57731273482279) (lf 3506535)) (node (lf 828750302635278484) (lf 614467) (lf 1892559) (lf 133051108442136)) (node (lf 1876141) (lf 1504253957890457670) (lf 14020102025498824900668) (lf 136351119769646)) (node (lf 132504104607919) (lf 1794139) (lf 3277107) (lf 119860592590926))) (node (node (lf 112711552835723) (lf 136902151184553) (lf 136905372803303) (lf 3539313)) (node (lf 120407060603019) (lf 1630279) (lf 134706483585203) (lf 126454307012636)) (node (lf 127005875364007) (lf 102158438002440724053245970) (lf 8658034753) (lf 138550679928886)) (node (lf 133602945179827) (lf 51133398294557) (lf 3350935) (lf 136353804124246))) (node (node (lf 14161240211) (lf 12550815914) (lf 15906726115) (lf 3219847)) (node (lf 990879889489084564) (lf 1908937) (lf 112434676557187076642734132) (lf 13825761358)) (node (lf 58827831894059) (lf 14832804051) (lf 3383707) (lf 13087801408)) (node (lf 12416622771) (lf 16980353229) (lf 3342667) (lf 16241279077)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 100617260679318) (lf 8929260084949279064226) (lf 3473755)) (node (lf 118209782161559) (lf 1581121) (lf 139104396091565) (lf 102264782405656)) (node (lf 1368227) (lf 6241755211) (lf 1693423836756508728) (lf 105564793733166)) (node (lf 166029410254886) (lf 14430150809) (lf 3326245) (lf 15436636262))) (node (node (lf 2885902347) (lf 94298575369917379513745432) (lf 1612345848116068390) (lf 3441003)) (node (lf 3959660571) (lf 1663171) (lf 1974385) (lf 10940022812)) (node (lf 30239724216359) (lf 647245) (lf 139104664527069) (lf 12214362166)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3424567) (lf 128656685744206))) (node (node (lf 5570207763) (lf 9150449853405299277976) (lf 136905372803241) (lf 3473779)) (node (lf 837755303000948874) (lf 56630687883271) (lf 1099011914909499570) (lf 136349911810076)) (node (lf 7046897705) (lf 133605361361107) (lf 3187075) (lf 113262180548666)) (node (lf 133603213631667) (lf 68725718556701) (lf 3473729) (lf 126458467762266))) (node (node (lf 46731190542357) (lf 35738222026805) (lf 130307900137643) (lf 3441021)) (node (lf 6375563287) (lf 58829979639883) (lf 139104664576181) (lf 14631067738)) (node (lf 102816082665643) (lf 1745045) (lf 3408153) (lf 12885729344)) (node (lf 16443187381) (lf 9298154428528259072156) (lf 3539279) (lf 16912449637)))) (node (node (node (lf 4764917767) (lf 66524279136309) (lf 893029) (lf 3318163)) (node (lf 963853893275631750) (lf 175930450911292) (lf 9298226494919463764140) (lf 113259898847256)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 136905574121656) (lf 117659421818926)) (node (lf 97318524510375) (lf 16711868617) (lf 3309867) (lf 16107724912))) (node (node (lf 9597722763) (lf 106115288719529) (lf 15504007335) (lf 3309933)) (node (lf 6107127827) (lf 1745091) (lf 132506990739632) (lf 105563585773596)) (node (lf 56628540203047) (lf 1728595) (lf 16980476124) (lf 119858981978166)) (node (lf 32439284424723) (lf 120410684874907) (lf 3211577) (lf 138552290541646))) (node (node (lf 3422773267) (lf 33539064422427) (lf 1925227) (lf 3342709)) (node (lf 51131384569877) (lf 113812943986823) (lf 68727597867123) (lf 12214255651)) (node (lf 12416589993) (lf 133605361344659) (lf 3293443) (lf 15369453626)) (node (lf 8929061901273753084066) (lf 14832853197) (lf 3195205) (lf 136354072559706))) (node (node (lf 1677910035) (lf 33539064504349) (lf 68727060930667) (lf 3408255)) (node (lf 19193905178) (lf 99739700883462732043010058) (lf 9298276040563618513108) (lf 15704342563)) (node (lf 129205167055019) (lf 1761367) (lf 3522845) (lf 131954281152576)) (node (lf 30239992635415) (lf 6376054863) (lf 3162451) (lf 133056342933606))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 101717107957927) (lf 1859683) (lf 3424599)) (node (lf 47832447000599) (lf 35738221912093) (lf 110016824868412175078228012) (lf 3309953)) (node (lf 12953329821) (lf 129207314800843) (lf 2039929) (lf 16241680498)) (node (lf 7315234859) (lf 12617996332616565440534) (lf 3490079) (lf 13826023502))) (node (node (lf 11208417415) (lf 66524279136297) (lf 2007269) (lf 3359079)) (node (lf 10805780631) (lf 12953452704) (lf 1925351) (lf 126454038577176)) (node (lf 1482921) (lf 1695823) (lf 70926889361469) (lf 128654538260526)) (node (lf 792729753094504590) (lf 1646745) (lf 3506479) (lf 16912449603))) (node (node (lf 11476885643) (lf 106115288703129) (lf 66527500754985) (lf 3441009)) (node (lf 102814874558611) (lf 1876173) (lf 1666395641519685682) (lf 119857237147676)) (node (lf 100616656707719) (lf 50033618214931) (lf 8658067569) (lf 131953610063926)) (node (lf 92487031319405306755432466) (lf 120410617757850) (lf 3506491) (lf 128657222615126))) (node (node (lf 12013723795) (lf 1414162721943142426) (lf 1630362445917470762) (lf 3473785)) (node (lf 88521223397517) (lf 8486430125394151096454) (lf 68727597867093) (lf 12886237248)) (node (lf 58827026571307) (lf 7852433491) (lf 3482023) (lf 136351925076026)) (node (lf 4094074931) (lf 139103053766813) (lf 3211591) (lf 15705350250)))) (node (node (node (node (lf 1335435) (lf 138554572243056) (lf 1335435) (lf 1335435)) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3359067)) (node (lf 5838921751) (lf 68723570745373) (lf 139104127639725) (lf 10939990040)) (node (lf 352291) (lf 8634058123378647646346) (lf 13872528070710125199416) (lf 16912769148)) (node (lf 11879686285) (lf 118211594469526) (lf 3227941) (lf 14631329882))) (node (node (lf 204807) (lf 66524816023593) (lf 56631493189671) (lf 3342697)) (node (lf 1269787) (lf 680003) (lf 1892527) (lf 136349643374616)) (node (lf 1876149) (lf 13893198023) (lf 14020102025498824769596) (lf 138550143057966)) (node (lf 132504104607917) (lf 51133398278219) (lf 3309875) (lf 13825253454))) (node (node (lf 112161729912970) (lf 136902151184537) (lf 136904835915977) (lf 3359091)) (node (lf 120409073885339) (lf 56630687948871) (lf 134156727894226) (lf 128653330300956)) (node (lf 127005875298439) (lf 120410953392339) (lf 8657969217) (lf 105565599039546)) (node (lf 102816485367955) (lf 68725718605901) (lf 3375425) (lf 138552827412566))) (node (node (lf 14161436819) (lf 12550815898) (lf 15906726091) (lf 3375485)) (node (lf 990879889489084556) (lf 1663051) (lf 139104933028083) (lf 14362001443)) (node (lf 58827026554891) (lf 16443416787) (lf 3391755) (lf 113262583201856)) (node (lf 12148170901) (lf 14832738461) (lf 3440975) (lf 16242221170)))) (node (node (node (lf 873787397950750854) (lf 1515577) (lf 8929278099347788546210) (lf 3490139)) (node (lf 118209782145171) (lf 70922862567481) (lf 132507057627309) (lf 105563317338136)) (node (lf 1400995) (lf 761933) (lf 16712114409) (lf 11677491246)) (node (lf 20267261994) (lf 1761481) (lf 3211559) (lf 15704342595))) (node (node (lf 5033385995) (lf 106115288719541) (lf 1612345298024710182) (lf 3457387)) (node (lf 6107144219) (lf 1728707) (lf 1657395039200706664) (lf 95667980976156)) (node (lf 56628003282983) (lf 925775) (lf 139104597410012) (lf 13087719478)) (node (lf 32439284441139) (lf 12765570287405265141786) (lf 3473719) (lf 131955220676686))) (node (node (lf 1812127763) (lf 1531963) (lf 8855486620552901755048) (lf 3506547)) (node (lf 981870491076804746) (lf 12027664488512300269574) (lf 1099011914909499570) (lf 138548935098396)) (node (lf 11879653543) (lf 133605361377491) (lf 3227907) (lf 117660227125306)) (node (lf 133602945163411) (lf 68725718491165) (lf 3522881) (lf 128657491050586))) (node (node (lf 86321931657363) (lf 35738222026797) (lf 15772442795) (lf 3539325)) (node (lf 19193348118) (lf 50033081278475) (lf 139104933028053) (lf 1876131)) (node (lf 102815948431499) (lf 16443482325) (lf 3424537) (lf 15369502784)) (node (lf 1499191) (lf 6376087639) (lf 3178833) (lf 16913309820)))) (node (node (node (lf 4765048839) (lf 35737953558569) (lf 958565) (lf 3514795)) (node (lf 963870386017198226) (lf 175930450911288) (lf 1974507) (lf 117657945423896)) (node (lf 1384611) (lf 15906480331) (lf 2072701) (lf 119858445107246)) (node (lf 11879702699) (lf 14430052505) (lf 3359023) (lf 16241279043))) (node (node (lf 10403029131) (lf 106115288719513) (lf 1044962122311188646) (lf 3342701)) (node (lf 3959644171) (lf 1679561) (lf 1990771) (lf 10469531676)) (node (lf 56628003266567) (lf 50033618231379) (lf 139104597410012) (lf 12214640694)) (node (lf 63225878470707) (lf 120960977617098) (lf 3359035) (lf 119861129461846))) (node (node (lf 82814444134824463330082835) (lf 32439015923739) (lf 59930565173291) (lf 3252619)) (node (lf 1279055281468424212) (lf 127008023109831) (lf 66528306159701) (lf 12215148598)) (node (lf 15637815465) (lf 8043744303020015894674) (lf 3326211) (lf 126456320278586)) (node (lf 8929043885775664726162) (lf 16980353243) (lf 3227973) (lf 138553095848026))) (node (node (lf 47830433718291) (lf 68723570860085) (lf 62129722712109) (lf 3441023)) (node (lf 19193905174) (lf 120410416455883) (lf 9298276040563618513076) (lf 15704809578)) (node (lf 6862972516324592599178) (lf 47834326425623) (lf 3359007) (lf 133053792796736)) (node (lf 1396146674501828646) (lf 778327) (lf 3277139) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205e15582b10861 0x206608681130865 0x15fa40dc67b0c4d 0x20762e7857f8cf6) (w 0x173a40fc6650b45 0x30c07d48218cf6 0x209602280509047 0xa7c2ebc56b0bad)) (q (w 0x20a6057826e904f 0x174c415c6650cc5 0x198c3328646905b 0x14442b58668905f) (w 0xe7c16548318b12 0x20ce33d859e873f 0x110c28648358cc2 0x15b433c8542906f))) (q (q (w 0x20ee33d86789073 0x18aa41ec67b0b7d 0x210621b883f8ace 0x1982421c1590421) (w 0x21162a1883b9076 0x20842cf4847906e 0x212e0cd829f1093 0x1622426c307077d)) (q (w 0x197c31d484f8ad6 0x652243c4870b1e 0x58c138458f827a 0x21460cb80af0c77) (w 0x20cc321485381fa 0x215e0ea826c90ab 0x21662b6859f032d 0x1a1242dc6830a85)))) (q (q (q (w 0x16262c485430ad6 0x21762d2864b0b09 0x66242fc2790da1 0x1ec1084861827a) (w 0x219606180fc90c7 0x5a433c16d032d 0x16aa434c11903b2 0x7142c585ab8cd6)) (q (w 0x88c0ff41c5823a 0x21b613d829890d7 0x14b2437c1f50a09 0x21c62a284e904fe) (w 0x12da439c449096d 0x110c43ac515105e 0x76a43bc54508fa 0x63429c487983da))) (q (q (w 0x21f641e85ce90f7 0x1e0a43fc29b04c2 0x1012440c77307be 0x197c2ef48838212) (w 0xf661ec82bb0c36 0x4c230dc81d01fd 0x1bc400b4885848e 0x15b433748878f16)) (q (w 0x222e32585f09113 0x17ca446c1b10551 0x15942da45f38c3e 0x19c433985d0911f) (w 0x5a449c29d1123 0x183a064c0c9019a 0x15a42e348958cf6 0x226633985c0912f))))) (q (q (q (q (w 0x225c30b489b8b02 0x1b8c0648758912f 0x1bd400b489d8ea6 0x31c06586f58f1e) (w 0x19ba44ec89d019e 0x1ea400b489f912a 0x1b9c00b48a18e1e 0x1b8c00b48a38eda)) (q (w 0x15842f246e38ea6 0x150a452c5950576 0xfb4202467f8cfe 0xe9c1d182cb114f) (w 0xfb41f482ca9153 0x14f40c882a69157 0x22161258884915b 0x22be1f282ff0789))) (q (q (w 0x1efa1cac395073d 0x10121cfc3f907fa 0x159c2d248b187be 0x22d62ea81991167) (w 0x22de21284270a71 0x22e63b784b10e29 0x1eaa45dc3ff0f9d 0x5406a48bd87fe)) (q (w 0xffc3b848bf8022 0x22f620088bc9183 0xefa37bc6f7002d 0x16c2461c2b5056e) (w 0x20b428848c58cf6 0x232646285ce918f 0x16e2418c83101ed 0x109c29b48cb8ad2)))) (q (q (q (w 0x199430348cd884a 0xe14468c583119f 0x235633d860291a7 0x223c2c148d78cc2) (w 0x1cdc36f801691b3 0x169432586808dbf 0x23760cc88db8a86 0x6642d4c56b0b51)) (q (w 0xa9a470c60d11bf 0x88c3e648e38352 0xb2a472c7710e76 0x19cc33848e787ca) (w 0x23ae2b4858691d3 0x4c2301c8210c05 0x1fdc387872f0352 0x23be46980f891db))) (q (q (w 0x161c0cc85690b4d 0x71c2ad85ac8ad3 0x6ac397455b8b22 0x1bc409848ed91da) (w 0x176c15d46f18f86 0x45c08c826c91e3 0x23cc45b888491e7 0x1fdc3878130910b)) (q (w 0x91c12588850e1f 0x4742b0859491e7 0xa8c0c5826c8ac3 0x23d621384d08b2b) (w 0x9bc47bc04704d9 0x45408c821491f3 0xacc15b838e91f7 0x23fe0d682a291fb)))))) (q (q (q (q (q (w 0x16ca243c4870239 0x81413189019132 0x241627784d09207 0x1842483c8b50539) (w 0x242e30289098ce6 0x236407b490d8766 0x15242a28780921f 0x244e42780f69223)) (q (w 0x203a48ac54d0f99 0x1e0248bc72f035a 0x101248cc54b0a9e 0x222c2c2491b9156) (w 0x10d441f8608923b 0x207e40f85b4923f 0xa9a490c2030332 0x151c3554923835e))) (q (q (w 0x42415249258d62 0x1c72494c23f124f 0xacc174492b87fe 0x24b61ff87c285d3) (w 0x16942b3858501fd 0x234e46980fe8b4b 0x100438d492f8e3a 0xffc1fd87be9263)) (q (w 0x24d618483be9267 0x1b5a49bc3ff0f15 0x19e249cc27b04f2 0x19e62a1829d1042) (w 0x9e436648218516 0xa2c397493b8ebe 0xfec3ee493d8d6e 0x25062218434927f)))) (q (q (q (w 0x1f324a1c4010f75 0x1c6400b494587fe 0x23ec00b46db8db6 0x1bb400b48fb91fa) (w 0x109c26746ed8f0e 0x16940cc49478842 0x54608a81509293 0x161c341c61f0d05)) (q (w 0x252e2c480fe8b0f 0x14724a6c1c904d9 0x19224a7c423084e 0x19ec31849518ace) (w 0x9924a9c6610c63 0x94a4aac28502da 0xa7a4abc1250256 0x4f44acc541116a))) (q (q (w 0x15b42e7829e92b7 0x215642a84b692bb 0x170c4afc6650ca5 0x258e2a0829e92c3) (w 0xb233dc67b0c9d 0x224414d496585c2 0x4f43ea48918a5e 0x19cc2d949678e7a)) (q (w 0x6d413649698ca2 0x193e444864e92d7 0x9ba444c6610a29 0x173c14d496d83da) (w 0x25c643e826292df 0x25ce0cd881f03fd 0x154a40fc81f0335 0xc2c589758cd6))))) (q (q (q (q (w 0x59c0b78977823a 0x1946339865092f3 0x3da4bdc67b0cc1 0x88c3bd497d91d6) (w 0x212414e497f900e 0x150413d8981832e 0x15542a980029307 0x155626e84c68aa7)) (q (w 0x16c42b685cf12c5 0x261643e829c92c7 0x17044c3c6730b41 0x262e13d829c9313) (w 0x1aba4aec95d0b61 0x9924c6c2210446 0x6c4151487d90fa 0x1d9c0b6872c931f))) (q (q (w 0x1c4411187149323 0x8403280169327 0x265e0df8266932b 0x14ba2b5c56b0b91) (w 0xa1436345c989ba 0x266e09e84369333 0x105608d84210829 0x22224cec83d0cdd)) (q (w 0x110c28a48898886 0x26862b385d4933f 0x19224d1c4db0a6d 0x14ea324c29f1342) (w 0x122c29b49a189b6 0x1db411187a4934b 0x20d641a8514934f 0xefc1f1c3e311cd)))) (q (q (q (w 0x26a61b9850091cf 0x232614d88c90401 0x8a4041890f0401 0x26b60f8853a9357) (w 0x9c24d1c47b1345 0x3441e149af8772 0x26ce32586369363 0x11a24dac1bf04c5)) (q (w 0x19cc31949b782da 0x14e24ddc5b31373 0xd824dec47b09b6 0x8f415149bf86de) (w 0x270e204846a9383 0x18d24e2c47b0a79 0x982329c6530cca 0x261c31949c78ad6))) (q (q (w 0x15942da81fe8c67 0x4f40ff4987836a 0x272e1bb853c9393 0x273615a82b7078d) (w 0x17f62ed866b0bf9 0x65a4e7c4db0a21 0x1ef24e8c5630b42 0x15044cf49d389ba)) (q (w 0x275623e8530933f 0xb2a4ebc2290f01 0x27661c782db0722 0xc2417f801706b2) (w 0x1ddc3b683fb0ee6 0xc243b949db8dce 0x276c04b88a307f6 0x10043b749db9182))))))) (q (q (q (q (q (q (w 0x1dca4edc9db13bb 0xb2c17f89df87f6 0xac1c7836b072e 0x1db44ed80271182) (w 0x276e200876f0eee 0x278601580230666 0x27724f1c3370ef9 0xd5c1e349e193c2)) (q (w 0x18a6332862893cb 0x54242ac8550331 0xe5c16548439086 0xd3c1e283dd13cf) (w 0x10c1c48332869f 0x1db41ac88a3069e 0xb2a1a7c76f0eee 0x10c1ee833305b6))) (q (q (w 0xb2a16dc3c7126a 0x42c20249e987ba 0xe6c1ee83c10192 0xb6c00b809713b2) (w 0xfec3b9834f0722 0x276c4f084010ede 0x230437387770eda 0xb6e14286bc8193)) (q (w 0xd3e013802b071d 0xefa4edc3710595 0xac19949e187ba 0x100c1e149eb8046) (w 0x10cc22f84b693db 0x189c32389ef832a 0x198c2b685650b3e 0x8a4221899f0cc2)))) (q (q (q (w 0xe6c1cc86970f02 0x12a43bc877d0ef6 0xc9c25688b90946 0x1ccc46081330a82) (w 0x279a064c9dd0192 0x84c39946278722 0xe3a331c2170452 0x259445149e785c2)) (q (w 0x1db44ec830906b2 0x1dbc17f80c90eee 0x207c10149658802 0x27c61d282ca903f) (w 0x25964ef89651181 0x25924f9c97b0a21 0x27442e043318662 0x2746092825492cb))) (q (q (w 0x27724fac31d0785 0x25ec26343318662 0x1d3a4eec4dd0a22 0x167c067819702da) (w 0x267c330856d0216 0xf14331877d0ef6 0x1de445c84a30952 0x1014200876f095a)) (q (w 0xe643c086970192 0x277c46083310736 0x167e1b682ca8663 0x1e043c1866310ed) (w 0xe6c1cc83ed0d2e 0x12a43be877b0c4e 0x1dbc25687790946 0xcc406487770eda))))) (q (q (q (q (w 0x198e1ee86268193 0x1db406483f90ee6 0x32646083310eee 0x12dc0ca842d08cd) (w 0x159c32185a10c6e 0x17042e2856d0ac6 0xa1423e82650b7e 0x27a2198c16d0a82)) (q (w 0x237c334456387b6 0x1db43bb86628b7f 0x17160da82728b83 0x18de3bc84090ef5) (w 0xcca4f4c9010401 0x228c014862705fe 0x1ddc3b6899500ca 0x189a373c76f0dce))) (q (q (w 0x1b9c1e0899585fe 0x1ddc3b684010ede 0x189a373c5c10192 0x1ddc3b683c1060a) (w 0xefa1e0c6e70b82 0x170437383c10092 0xf041c580c88783 0xf0646286428193)) (q (w 0x190c2d1862b13dd 0x16dc2b685650ace 0x110c10185b10b6a 0x159609e85410452) (w 0x11a2064c0c913bd 0x32446045679366 0x16c621684b68193 0x267a2dac8b3032d)))) (q (q (q (w 0x8522dfc13d0b7e 0x1a3c00b45c19086 0x6fc4f4462b8d36 0x6cc153468f932e) (w 0x14c2373c1270256 0x176a2b6c56d0cde 0x176e15d800312ea 0x29403a8073005e)) (q (w 0x25d643c82a49183 0x277e25784ab0825 0x27a60db81bd12ed 0x94a08fc11f002d) (w 0x27be15382a502ba 0x1f624fbc40709a1 0x75410a49f9866e 0xafc16283aa93f7))) (q (q (w 0x1eb41fb87aa93fb 0x26244cb439f873e 0x27fe0ea8272932f 0x472500c23d0549) (w 0x259413248a5914a 0xefa501c16d12cb 0xff438e4a0586d6 0x2e43624a078e36)) (q (w 0xfdc38f4a098f7e 0x10842094a0b8e3a 0x283619b87288827 0x12a424f8a0f8e36) (w 0x284e1bb84ce9423 0x14ea4b8c9710539 0x156c08e4a1587be 0x27d64fa83c68ab7)))))) (q (q (q (q (q (w 0x285e1ff808501f5 0x160250cc1d509b1 0x226c07e4a1b8ce6 0x144250fc263143b) (w 0x137441dc5431076 0x288e484867c9443 0x992512c5430762 0x1241864a279136)) (q (w 0x3fa514c3c3077e 0xa6a515c20111b2 0x1402516c5490516 0x1272517c1f1099a) (w 0x97c264449d8642 0x15b43074a3188d6 0x11f4232456d8762 0x28ce08182a48c1f))) (q (q (w 0x176a50dca1b0c21 0xb2a51ac347067e 0xa7a51bc3a70746 0xe844f84a398462) (w 0xbd405b83b493e3 0x28f60f8826c9477 0x3f251fc0b501f5 0x195a2c3c5430b0e)) (q (w 0x290630b84c30c3e 0x182a521c1d509a1 0x291610088cb9196 0x181c33285ef0659) (w 0x181e46c82008bdf 0x234407f48d981f6 0x162407d4a478706 0x17962f282ba9493)))) (q (q (q (w 0x150a525c15702a1 0x19c43398a4d8cfa 0x182a528c52d149f 0x208a341c5430d06) (w 0x19cc33e45898b12 0x293c29546718ce2 0x295608488a894a7 0x14c2305c61f0c15)) (q (w 0x1a12338c5430ce2 0x150c1338a578ad6 0x192c2f8832c94b3 0x175c51645f18d02) (w 0x16ee2ec85ba8c97 0x296e2a182010d0a 0x19c252ec0870452 0xa141314a5f850a))) (q (q (w 0x298e0b082a894c3 0x14ea532c1b1054d 0x17c42a14a679156 0x29a62548a0e8be3) (w 0x844535c02702a1 0xcdc38d4a6d841e 0x1a06340854294df 0x83c108812714d5)) (q (w 0x29c604780fa94d7 0xe0a539c4430861 0x8f41074a75919e 0x29e6034821094ef) (w 0x8022efc5df0575 0x4243484a7b811e 0x264e38889930452 0x14da53ec2410425))))) (q (q (q (q (w 0x30c1334a7f89de 0x1cbc4558a7e9503 0x2a0e38c87230a8e 0x115a4f0c30313c1) (w 0x178c15d415b82b6 0x2a1611886908bc7 0x133c26c81f10a09 0x17f62fe82ba950f)) (q (w 0xf1a30bc61f0c2d 0x295c2a1461f81a6 0x1c94423872894af 0x295e52b82629513) (w 0xeca545c3e90a6d 0x2e4511c5431446 0x2a3e1b88404951b 0xeca548c8ab0a6d))) (q (q (w 0x19f43398611016e 0x160407e467d8a86 0x184630886731527 0xa7a54ac0b701f9) (w 0x152c3964a978442 0xae420a4a839506 0x104e08d8412882b 0x13f20f0c11903c1)) (q (w 0xadc1af44fd884e 0x1406213850086bf 0x105a281c4270a05 0xacc17244178236) (w 0x77e08c81de85cb 0x5fa1b1c2b706c5 0x45c0c0417f822e 0xd8615b83608303)))) (q (q (q (w 0x13fa173c2b305cd 0x4640ee44ff884e 0x76e08c81da83bb 0x1412437c42710dd) (w 0xad41874505884e 0x126e212849a861f 0x115a186c2b50619 0x108c22d44578846)) (q (w 0x1166211845888b7 0x26fa43cc11910f1 0x109c4d449bf856e 0x277e08d89de9353) (w 0x20da517c427145d 0xaac16c48378a96 0xbf615682fc85b3 0x13b2225c41b0895))) (q (q (w 0x107c27544ed883e 0x71e08881c689d7 0x50a0e1c1110385 0x10742444143821a) (w 0xd36157834c8913 0xb5a0b9c10f02e5 0x44c20642d78556 0x102e089840a881b)) (q (w 0x208a207c113081d 0x152c439482387f6 0x25d608c897490e7 0x27620e2c1110389) (w 0x43c4bc49d991fa 0x28d61578a3492f3 0x24ba54cc5491041 0x1574001492f9256)))))))) (q (q (q (q (q (q (q (w 0x157e2af80028abb 0xa2abc5570005 0x15bc01d40038ab2 0x17e2b8805e8077) (w 0x4722acc58b0239 0x164408e456f8b1a 0x4762c9811c8ae3 0xaea2c5c5dd0575)) (q (w 0x1a142a142bb8bc2 0x163634385508a87 0x15ea2a8c6890aa1 0x19cc01d457b8ce6) (w 0x17e339805e8077 0x15f22bbc6650aed 0x19ac310457d8bb2 0x164e33585988b23))) (q (q (w 0x162a2b7c66d0add 0x197c2ab458b8cda 0x166632f85de8aaf 0x15c2001c6410005) (w 0x190415d45718c82 0x176630e85ea8577 0x18022eec61d0bf5 0x18742ae45df8c3a)) (q (w 0x178630e85e28abb 0x5a2afc5cd0abd 0x48c00b4115822a 0x46e08d80168247) (w 0x5a08bc117002d 0x48400b41198232 0x173637d80168243 0x5a2f1c707002d)))) (q (q (q (w 0x1ad400b45eb8e06 0x180638580168bf7 0x4c200bc6ff002d 0x3c09840098012) (w 0x4e0098130801f 0x1032098c6e90261 0xac4205440d8562 0x103e158840e8817)) (q (w 0x102a206c4190819 0x1064207440b8832 0x18763c886f6881f 0x105a310c2b90825) (w 0x10844ef44178842 0x197e1b78a2e8c83 0x4c208dc2b90235 0x1e542e641318f22))) (q (q (w 0x178e3d085e28b9b 0x17ea2f5c79d0bd5 0x1e9430045fb8d82 0x5e3cc80168c03) (w 0x29c2332c54910d9 0x2e4530466b87fe 0x1c6420984ce8cdb 0xb2c1b986739422)) (q (w 0x12da342c7190e46 0xdac342468792a2 0x1a1638c87230596 0x462344c06f09a1) (w 0xd7a35ac00f0012 0x1ba626786898d12 0x1a4437bc0c3142d 0x1adc1f78405020a))))) (q (q (q (q (w 0x293447588990cda 0xfbc20246fb90b6 0x226433686b70dff 0xf242024703949a) (w 0x1c2e0418a5a8e0f 0xfec38f47918452 0x7543c8871090db 0x229c3974791836a)) (q (w 0x21b43c887130e06 0x6d438f839b0d22 0x1c0e162806f06be 0x1c2e38889930e15) (w 0x1c4a3c8c2790535 0x23ac38581d510ca 0x1a441fd81b510b6 0x1bc1af87030736))) (q (q (w 0x284438c841309a2 0x19cc38f8685058a 0x242452647038e5a 0x277e17a8a248e17) (w 0xe0c04385c10e21 0x1a4037885b0c16 0x282c1af8691000e 0xcf41cc83a90e3a)) (q (w 0x1a1416287030ce6 0x1ca42498a908ce7 0x1c642a2854b0e5e 0x20c51547038e46) (w 0x1cb41cc8688944b 0x104c33984cf0e06 0x284434282c50e32 0x19dc2be80e28ce7)))) (q (q (q (w 0x1adc14280b90a5e 0x15f639783c907de 0x19de38f83fb1511 0x19dc344c4930a79) (w 0x104c3918a8707da 0x284434282c50e32 0x1c0e339872d09b6 0x1192517c4471149)) (q (w 0x28d408e82fb0902 0x86c0a0842f0bc2 0x8141c2833f02a6 0x1c44043838314b6) (w 0x26e430585bb03aa 0x293442d85430e26 0x1c7450586910df6 0x13640da83990752))) (q (q (w 0x104c36c87170e42 0x1a1418887250e32 0x1cbc50887270e3e 0x10be339870309de) (w 0x4ac37dc0470301 0x22ac282826f04da 0x1c03485c08e07 0x29c6036826e94c3)) (q (w 0x1c0a54dc8390b9d 0x1c4a381c7190e46 0x1c6445587030afa 0x284438f82c50e46) (w 0xeca2bec4cd09b6 0x1c0e52689091052 0x144410b82111325 0xfe41c588390cc2)))))) (q (q (q (q (q (w 0x128c538871b06be 0x15f420286770e3e 0x1cb421784cd058a 0x15f6342867309b6) (w 0xfec42d88eb10c9 0x1c7c2be87130cef 0x21c53087108afb 0x1a4442d860b0706)) (q (w 0xea438e8a0b06be 0xcf4266857d0732 0x19cc34282c5085e 0x15f61f68688885f) (w 0x15142a5872f0e52 0x2a763428a0b8e5a 0x146454fc4030549 0x1a44041892e9543))) (q (q (w 0xb3c55084050212 0x128c38d83990e3a 0x104c3928a190e22 0x14ca551ca110e32) (w 0x23a413283b508c2 0x1c52299c8991212 0x2a9639785491542 0xf4c14285330b01)) (q (w 0x1a4435b80c3142e 0x101438e8109020e 0x2a8c3898aa50732 0x151c2a487290e2a) (w 0x1c9c54e84ef0e5e 0x2a8e2a084db1422 0xb14538839906bd 0x14cc3028382954b)))) (q (q (q (w 0x30c04283d3050a 0x42408386910d6e 0x2a841cc84050e3a 0x152438a8aa50e26) (w 0x133450584ef0e5e 0x10bc2a08aa3067a 0x2844393867309b6 0x2a1a217c71f0d0a)) (q (w 0x285a299c7230a7a 0x1a44339c85b11d6 0xe641d4871d140e 0x2bc17f831f0a66) (w 0x1c6420989f5077e 0xe0a299c3dd058a 0x10144c9808f148a 0xf740da81d50e22))) (q (q (w 0xd5c38e833d0d0a 0xe0a503c72d085e 0x264c047851111ae 0x2ac05382110e22) (w 0x134426d84050756 0xb1438c8413140e 0xd5c38e833d07ba 0x10bc50886850a66)) (q (w 0x14cc1ab892b0e5a 0x235e2178a110d0a 0x9e4503c0b504c5 0x41438a86b71417) (w 0x6d420283ab0212 0xb1438c841309a2 0x1c4c526889907ba 0x1a14299835711ae))))) (q (q (q (q (w 0x1c6a46bc42f1422 0xe0454482cf0946 0x216c30588d709b6 0x1c941ab871d067a) (w 0x1cb4342842f0a66 0x14cc1ab892b1422 0x235e2178a110d0a 0x1a0c550c0850705)) (q (w 0xea4348892b1547 0xcf41ab871d11ae 0x1a142178a110a66 0x2246bca9d0a67) (w 0x1c5425e81af0362 0x46454185490e52 0x145c182831f0e5e 0xefc03584f109de))) (q (q (w 0x1c644fa84cf09b2 0x21407f4a838e46 0x18344278541153b 0x1a44541833d1542) (w 0x235c1cc83a90e3a 0x1c6420985330a82 0x1a1421783dd1422 0x14ce1b68a12885f)) (q (w 0x1a16268836f09b1 0x3f246bc08f1455 0x2dc48ec32d123a 0x1a02508c1070d6e) (w 0x1c9c394860f1366 0x14c444f83b49427 0x2a0e14283d30172 0x28ea385c70b1475)))) (q (q (q (w 0x28e43484aa187a6 0x2a9608381050e2a 0x10bc25684a1141d 0x2a9e034835e885f) (w 0x29ba554c0851295 0x157c3124a6f895a 0x2ab654d829e9557 0x20b614f882d0a29)) (q (w 0x3c00980090db5 0x2abe19e84d28db7 0x23ac07e4ab1836a 0x5a60b488a49567) (w 0x1adc55ac0b7142d 0x2ade08481070d22 0x19c24fbc1b513ed 0x29d42c1467188fa))) (q (q (w 0x2ae610b82a294eb 0x1adc13d80cf0e25 0x2aee1188a2d0536 0x9ba55ec157041d) (w 0xb8c1c74abf83aa 0x2b0e54e86909583 0xeca562c5d70535 0x85c152489f913e)) (q (w 0x19f61a2867c958f 0x15b623e82f50ad9 0x10c41d886170c59 0x1b6a316c2f5059e) (w 0x2b263918249049a 0x1c52565ca9b0535 0x1c8c4ed4acd9532 0x227c2974acf8e32))))))) (q (q (q (q (q (q (w 0x131a44fc2850172 0x29343818651036a 0xe0c301829e8e07 0x1c543488231010a) (w 0x3e2301c107020a 0x2dc2c340f991a2 0x180c569c6b715a3 0x23660df88d88c07)) (q (w 0x29d256ac909076d 0xd1453acab7010a 0x218a55bc1090d22 0x2a8c3484863836a) (w 0x1c741a283a31547 0x1c6439182cb0722 0x291a56bc42f0e56 0x2b545264ad9810a))) (q (q (w 0x2b6e29d872e95ab 0x2b4a56ec2311441 0x26cc3044ad3820e 0xb3c204838108ca) (w 0x2b6a56fc34505ea 0x254c3074adb95ba 0x254e26e8409106e 0x2942570c2cf11dd)) (q (w 0x12843924a5188fa 0x1a440428ae115c7 0x2b643484ae58212 0x2bc3394ae78212) (w 0x2b9420246738786 0x231c55d4ae5815e 0x137457287150462 0x1c6c51489a50e5e)))) (q (q (q (w 0x1a42463c3c30e32 0xdac1d1871d0ce6 0xb2c56b871f0722 0x19ce56787190e46) (w 0xb2c33983911255 0x3f2339c7190e46 0xf4c44f49a5816a 0x121424188a4913f)) (q (w 0x2aee27b853a8907 0x2b3e17780af0789 0x2b5e05b83d30765 0x180a530c06f14c1) (w 0x29041d84603868a 0x2b9611f8a329483 0x137444f87030e25 0x1c0e1f786b70792))) (q (q (w 0x85c11882a50e29 0x1c741cd86911442 0x19cc2028703068a 0x1c0e396842f0e56) (w 0x1c0c39788a70ce5 0x1c8c36d47038e3e 0x17f62fe834c8db7 0x18fa1d7c3af0985)) (q (w 0x11f4295463f8ac2 0x227e27a84d08a57 0x2b02453c31f0619 0xc542324ae98132) (w 0x137429543158636 0x34c18583c495d7 0x14ec266826e95db 0x2bc604780fe95df))))) (q (q (q (q (w 0x29ae282886f14d5 0x2bce1e2806d06c1 0x231e1d388c70d21 0x1a4456e8ae70e29) (w 0x1c743968405074e 0xd841df4add867a 0x2bde083840495eb 0x12da57cc27b0cf1)) (q (w 0x2b3435b4afb88f6 0x10141d581050212 0x277a566c673058a 0xf241ee871f068a) (w 0x19cc24f8727159a 0x231a566c72b0e3a 0x1c74396832715ba 0x1a42463c2bf0e56))) (q (q (w 0x2adc1d3871515b6 0x20ea55bc72d080a 0x2b0a56dc2a5042e 0x24f438a8adb0212) (w 0x231c1e483e10a5e 0x1cb439584dd0e3a 0x1cbc56682c109fa 0x29344748543109e)) (q (w 0x277c1e48ab6918f 0x1c9c463871f068a 0x2b3416084fd093e 0x13f6395871d0e5e) (w 0xe02463c2cf0701 0x104c1678a87067a 0x1c8c38c84a10e4a 0x19fc46782c10e3a)))) (q (q (q (w 0x13f627e842f093e 0x288249ec06f14e1 0x13f45064a71950a 0x9bc0c586fa89fb) (w 0x2ade0bc8270950b 0x1c5427e839b14e1 0x29c6396872f0e56 0x1c0e20183970e05)) (q (w 0x29c4561c397085d 0xcf42634a7189fa 0x2bc0da83c3159b 0x85c4c980fd0422) (w 0x28844af88eb00f6 0x137433f885b1296 0x1014396872f0e56 0x264c569871e9327))) (q (q (w 0x1c0a4c9ca71080a 0x13f4339899307ba 0xf12381c4fd072e 0x2b0c381499385de) (w 0xe5c38e44fd89fa 0xf7c35b871f0cfa 0x10141e488ab07e2 0x1cac27e87230e32)) (q (w 0x216c0578ab28cfb 0x14f418f83c50e07 0x2a5435b4a7189fa 0x150c47585d7154a) (w 0x19cc538871f10b6 0xf12538c67d0e5a 0x340368a95861a 0x2832552ca2906c2)))))) (q (q (q (q (q (w 0x1c6429e8aa50916 0xb0415f84fd064e 0x180c38f4ab394e2 0x1cb4395871d1566) (w 0x180e53883970cfa 0xfc435b83c90e15 0x13f430183df0e3e 0x1c9c24f8a0c89fb)) (q (w 0x75410744fd89fa 0x19f64d0883a8c07 0x1a441cb8aa90e39 0x13f4538c42f074e) (w 0x2ace12082a289fb 0x85410981ed03c1 0x2b4e167832c9587 0xe4e1ce83930595))) (q (q (w 0xefa56dc24f0551 0x1ec4a54add95e6 0x13e411d851c95e7 0x2bfe247853c95fb) (w 0x77a580c4f90a75 0x2c0e136827100d6 0x17b2582c4a70829 0x164c0b94b078abe)) (q (w 0x257c26145938ab2 0xcf44fa4b098cfe 0x3ec1c180af1617 0x23ac1d48691010a) (w 0x1c8c4f8885b0c16 0xe6438e871f0e32 0x74c10a4b0d89fa 0x2c460578a48961f)))) (q (q (q (w 0x19ce16082c50ce5 0x2a8a463c345118d 0xe6438e83450752 0x2c3439584fd1547) (w 0x1a0e34188c6961b 0x3ea589c35d09b1 0xc7c1df4b158106 0x1ec1c74b178642)) (q (w 0x2c6e17a832c9633 0x29b258ec4950a71 0xa8425e4b1f83aa 0x103c2c885589643) (w 0x2c961d2842e9647 0x2b7227ec4fd161a 0x115a426c84d06d6 0xbfc56e4b0d82be))) (q (q (w 0x2ca627b82ca964f 0xb2a595c48f0a71 0x123429e4abb9576 0xf0a597c2cb165b) (w 0x162c2f3489d913a 0x111c09c84329663 0x7160f281c49667 0x13aa0f2c2410549)) (q (w 0x14ea275c5e10cb6 0x136c374465b87ce 0x2cde0d886da966b 0x167a59cc08f1045) (w 0x16b40e1459f863a 0x2cee03d8a488b5b 0x136c2778a890e59 0x2cfe162849a967b))))) (q (q (q (q (w 0xe025a0c3450705 0x13745444b43868a 0x2141a28a46968b 0x222641c8888948f) (w 0x2c9a44bc89704c9 0x1fc2ed4b4787ba 0x130c1c1801d09c6 0x1c7434883451686)) (q (w 0x1c5c39083990752 0x257c17d82f30db2 0x216c33f8a130c16 0x12b4392872b0812) (w 0x1c6c25184a90e4e 0x1c7c592872f09fa 0x2bac1d78a12803b 0x128c394840909ba))) (q (q (w 0x23a433f895f0e3e 0x1c9400e872d149a 0x1c6c2548727095a 0x2a2203fc72f09fa) (w 0x128c3398397166a 0x12a438c84ad0826 0x7439684fd0e36 0x7603f872b085e)) (q (w 0x27c41cc83dd15b9 0x1fc5a2872c80ff 0x7433987230e32 0x1cac2048a1305de) (w 0x12a439384ad0e4a 0x13f438d84a30e5e 0x22ac597401d94e2 0x1c643918a6680ff)))) (q (q (q (w 0x6d410743af803a 0x8a4264871109c7 0xe9c38e8691068a 0x4cc10b83af072e) (w 0x110c26d84330a2a 0x18a44af882b0812 0x19fc39387251512 0x2a8c39684a9095a)) (q (w 0x1cac27e871b0e52 0x22ac34443af8e3e 0x1c6c25183ae8db3 0x211428a43af89fa) (w 0x104c59e86e8908b 0x1c641cb84a9095a 0x7433984fd0e36 0x1c6c25183af085e))) (q (q (w 0x140450a43af89fa 0x27c429e849b0256 0x1c0c4574a1387be 0x741d784a91426) (w 0x1c6c38c87230ce6 0x13f438d84a309fa 0x124c594401d94e2 0x1c64229853d0a76)) (q (w 0x13e428e43af8e46 0x6bc0d88ac90db6 0x125456482a288a7 0x114e22984bd08a6) (w 0x101427ec3a51155 0x1b6e27a853a8ce7 0x2902381c4f50a71 0x2b7c20485210a4a))))))))) (q (q (q (q (q (q (q (q (w 0x10bc38e872b068a 0x151439683a50732 0x1844550452185ea 0x1c9429087268a4b) (w 0x151c39484a1093e 0x291c3954521803a 0xea4217871d0d22 0x189a308c3a50732)) (q (w 0x2844167871d0d12 0x1c543918719080a 0x1cb42a587290a9a 0x142452048af803a) (w 0xbd420483450c5a 0x12f40d78b368a13 0x1cac37484f50a6a 0xe5c176871d0a12))) (q (q (w 0x22bc1e483e91156 0x1c94393841305ea 0x1c5439484a1093e 0x1844396854d0a96) (w 0x148439787230e32 0x104e38f871b003a 0x1ca2284c56b04c9 0x18462a385218946)) (q (w 0x18b600e872f0826 0x29d438a854f0a41 0x1a443958405068a 0xea421788ab0e3a) (w 0x1c8c38c83a50732 0x18b4209871f003a 0x1cb42a585208c5b 0x104c00e862d0a43)))) (q (q (q (w 0xebe1d784528827 0x122c165836b1451 0xb3c57144538926 0x1a44316c085125e) (w 0x1cb41cc83a90e3a 0x22be2a385450e52 0x1ca21d7c3af1419 0xebc38a854f0c5a)) (q (w 0xe641d4871d0d22 0x1c6c457872f07be 0x14f21d7c01d0826 0xf7c391871908a6) (w 0x1c7419e8ae688a7 0xafc1cb849f1452 0x152c38a872908a6 0x10141d7872d0a9a))) (q (q (w 0x22bc39783df0e32 0xebe209801d0e36 0xe841ef842f164d 0x1cbc1d289f10732) (w 0x7439187190c22 0xebc29083af0826 0x64429c401d803a 0x104e1b98502875f)) (q (w 0x4ac0d944538a3a 0x139c2414503824e 0x2e41d9452189d2 0x132e26584788c23) (w 0x18b601380690229 0x1d1a38cc17b04e1 0x58c0cb471b866e 0x24be19b8738915f))))) (q (q (q (q (w 0x1992506c2310e95 0xa2c3a64a119536 0x290614285309427 0x65a538c4490905) (w 0x21f44c548499092 0xfac165487d84f6 0x3c36f4a7587de 0x1ae2544c7410026)) (q (w 0x284e1f783ed1426 0x133a544c0091511 0x24321b9c37306d6 0x2132486cb43068a) (w 0x1b41df4a9b860e 0x2144694aa3878a 0x2a9e1b58aa691a7 0x17be16785ef118d))) (q (q (w 0x2a22564c1d104d9 0x91c1524a898e82 0x2b9e0ec826e95c7 0x9b2416c4431059) (w 0x65a592c27100d6 0x2e44aa4b278b52 0x2dc1fd80fc9653 0x25f64be85c6965f)) (q (w 0xa144aa899d13a9 0xf8e1f183c2933b 0x77a59ac1330331 0x25a41014b3783e2) (w 0x20dc4bd84c292d3 0x1a1e2a0868692f7 0x18ce23386330329 0x260a59ec5a90335)))) (q (q (q (w 0x884464498382da 0x258c10048c98a82 0x19c08c49638442 0x133c0f881da9687) (w 0x12042964b4589b2 0xb9e17582e69693 0x2d361ac8b4b871e 0x13625a7c35709b1)) (q (w 0x2d461ab84cf03e2 0x13625a9c18512ed 0x2d561ab8b5103b6 0x992413c8270c71) (w 0xdac4f349899312 0x265e4cb819696af 0x49c0ac81e10421 0x25da5accac302a2))) (q (q (w 0x130a4bbc13f026e 0x6fc2634b5b8812 0x8140b185c496bb 0x253c3f945c5832a) (w 0xaac59882d696bf 0x2cc632884c685af 0xbf25b0c1f10a71 0x6bc1514b07960e)) (q (w 0x128424f862096c7 0x232613d88c896cb 0x961c7802505cd 0xb9e5ac80231585) (w 0x1ca44018983101d 0x13bc26749838ec6 0xd841b683c496cf 0x126a5b5c61f16d3)))))) (q (q (q (q (q (w 0x4cc2714b6d8322 0x16a42b5819504c2 0x2dbe118869e89c7 0x9824c2c98504c1) (w 0xcea0dbc1b704fe 0x14f213fc58b0bf2 0xa344bc4b718932 0x13bc54586e896e7)) (q (w 0x2dd623e852c9517 0x1312174c2eb05d1 0x123429c4b778812 0x11c44d7853a96f3) (w 0x1ba428e88790a72 0xadc165839305da 0x1344267806f16f2 0x14e21c9c37309de))) (q (q (w 0x13bc1c989af884a 0x2de619b87548727 0xf1246dc8db0329 0x4f446e4b7b87ba) (w 0x2df6047838291bb 0x2dea54bc54f152d 0x272400e4b7b8606 0x1d5405a86c29393)) (q (w 0x1d8c05a86d096ff 0x2e0e2a7880e9703 0x2e163db8ad30ff5 0x16724e3c9c70a85) (w 0x178a2cec1730aba 0x2e1e3f7800f0012 0x2e260d581a90011 0x2e2e0d581a90d69)))) (q (q (q (w 0x1d7400780090dc5 0xdb41b146e38026 0xddc2804b8d8772 0x2e4629e8b8f8a72) (w 0x2400780131145 0x1a144374b938eee 0xb3c3b84b9589a2 0x1b42694b978ef2)) (q (w 0x123c5c78afe9733 0x2e3e41589ce95ff 0x14025cdc36d06bd 0x21ec0c689cb9396) (w 0xc84252849a973b 0x21ec29d85390302 0x2e8619b880c973f 0x7b41364ba38f76))) (q (q (w 0x13fe4e584fe974b 0x8524e5c3370bd5 0x19042684ba7822a 0x2eae17684589753) (w 0x2d2a5d6cb790ec5 0x18942064baf895e 0xe5c48d4bb18ac2 0xf1c4fa830c9237)) (q (w 0x2ed60a582149767 0x2ede124824d0011 0x9ba1a9c3530595 0x1ee25dcc96d03be) (w 0x137440249d393a6 0x2ef625c85389777 0x14e25dfc4a10c41 0xb3c39c4bc189de))))) (q (q (q (q (w 0x2f1620487429787 0xbc617b82f11469 0x126a5e3c3370d39 0x14e40be8bc98642) (w 0xcdc3554bcb8a76 0x2f3e5d282a4979b 0x1eb2557c4db155d 0x1ec25e8c7d9066e)) (q (w 0xb041fa4bd3866e 0x9341544bd5857e 0x2e665cc8ae697af 0x2f2629c8bc90a75) (w 0xee45cd4bd983ea 0x1474176815a9737 0x12da5edc41302b7 0xe3c45e4bdd8886))) (q (q (w 0x2f8602480d497bf 0x2f8e25e84a108b1 0x38a5f2c24d0545 0xbd41da4be78af6) (w 0x2fae06783c297d3 0x146c0b082ed08b5 0x2126424829888b7 0x119a42cc16d10b1)) (q (w 0x16ac2ac4bed82da 0x2fbe59e86688b57 0x115a5f8c241041d 0x1a025f9c4a3095a) (w 0xaa2420c4091082 0x7825fac1ab047a 0x7c42668bf780de 0x2fee47d888697f3)))) (q (q (q (w 0xa8a327c64f0a59 0x19c0f04bfd8352 0x249a5ffc213041e 0x4c00b4c01849e) (w 0x9243f38bb7001e 0x93c1524c03849a 0x301e0be8a3c980b 0x30260d881af1511)) (q (w 0x13a605c3e10809 0xfe07680f3007e 0x1902027c2b9082d 0xadc31644178572) (w 0x19061c58aa68c5b 0x1272553c06d1719 0x40c571449d884a 0x167e15b859e95c7))) (q (q (w 0x1ad24c5c5491315 0x15142e446b58026 0x27562a389d48b93 0x2d025bec3ff16f9) (w 0x2645da4b4187ee 0x28ee1fc8a3a971b 0x3f256bc3fb15ad 0xfe45504bb58802)) (q (w 0x21961fd88649543 0x2bc2463c3f9118d 0x4ac57f4af187fe 0x30362a58bdc95ff) (w 0x28a2607c00b0729 0x251c5434a299186 0x17f615785fc950f 0x1a0a275c41f09d5))))))) (q (q (q (q (q (q (w 0x151c4ce468387f2 0x1676087859c933b 0x211a0adc94f02b5 0x151451048478a96) (w 0x2b661ff8ad89443 0x120a448c5491121 0x106c5384483883a 0x148620e852094e3)) (q (w 0x25da523c3fb148d 0x106c517410d821a 0x234e1ff88d28837 0x2a924bbc3fd15c1) (w 0x10042f84a2f9186 0x28e62a68a388be3 0x27e04f80070141 0x2eba050c1310d69))) (q (q (w 0x7645cc46b58962 0x2b862a58aea954b 0x277a43ec54910f9 0xfdc48649df87f2) (w 0x17be1fe85ee921b 0x2b7a575c54915f1 0x153c4164adf87fa 0x2be613c8678905b)) (q (w 0xa8a5ccc18d0935 0xeec1874baf92ae 0x1d74371430f8092 0x1a1428284d08777) (w 0x30460a58ac28dc7 0x304e002800701a9 0x10ca448c28b1121 0x8dc1514c158812)))) (q (q (q (w 0x2a0e17a8a82982f 0x5422f7c2f50bdd 0x200260cc1e1000e 0x84a60dc7bd059e) (w 0x5340ad4c1d8042 0x1eca610c213183f 0xcdc3dd4c23866e 0x15bc2de8234984b)) (q (w 0x20042218814846b 0x309e2cb81428b7b 0x14721bdc37b00f1 0x7c41084c298976) (w 0x110c4084c2b8a3a 0x110c4034c2d8ffa 0x4c2e64c2f8ff2 0x6ac0d48b89001e))) (q (q (w 0x1f8c3bc82371863 0x3c00986009867 0x90461ac7f30012 0x30de0ae81a9046e) (w 0x30e63e584dd0f9d 0x9c261dc2f508d5 0x6bc5594c3d8086 0x3106032826e987f)) (q (w 0x2534621c6fb04dd 0xf7c29e4c458256 0x31260d889c0988f 0x1882625c1d51729) (w 0x180c626c6e30292 0x13fc58e4c4f83aa 0xfbc31344ff892a 0x314e147811c98a3))))) (q (q (q (q (w 0x315658f81570c05 0x1fcc3f784dd0fed 0x228426e8b8698af 0x2400780130c02) (w 0x81c1364c5998ae 0x10c62ec1a718b7 0x318619b87b898bf 0xcdc3de4c639016)) (q (w 0x3c009811a98cb 0x282633c4210012 0x4c08a4c698392 0x202a635c131001e) (w 0x1f72636c80f09ba 0xa8a637c6d507a6 0x31ce4a68c71833a 0x27c20c2c1850b25))) (q (q (w 0x13743a5459385fe 0xa8a63bc74918eb 0x31ee1268c798356 0x143a63ec0851681) (w 0x12ac3a24c7f8886 0x1b426c4c8188fa 0x32161ab84ce9907 0x157e05980b10abd)) (q (w 0x9aa582cb0508f1 0x9c1084c87818e 0x842644c1d50c06 0x322e013814718d2) (w 0x14ea5ecc12b17b1 0x276a646c65f154e 0xbae1c788fd05d6 0x276e0bc885715fd)))) (q (q (q (w 0x1402647c3b906bd 0x2cfe5e48b91167e 0xcca60ec0231839 0xea404e42dd85ba) (w 0x1941394c918732 0x32560e9826c9927 0x325e59f81911721 0xf1a613c56f184d)) (q (w 0x25c1084c9985de 0x84c0a48c689937 0x293c2e44c9d8422 0x2abc2974a4f8a8a) (w 0x185c3378aaf8766 0x114a64fc85b1072 0x4241544ca188aa 0x6fc1004ca38496))) (q (q (w 0x193e32784c4994b 0x189c653c3ff0d3d 0x32a634d86a507ba 0x32a4655c3fb0d41) (w 0x32b6200869c9953 0x18aa657c8b50531 0x24352800f0026 0x2400b462b8d4a)) (q (w 0x32c63f38013001e 0x45a659c1751649 0x1b8a65ac0130012 0x32de120823d18ce) (w 0x4c00780090dd9 0x4f439c4cb98f62 0x16a44334cbb8f66 0x32fe4598866997b)))))) (q (q (q (q (q (w 0x2194660c0b50d8d 0x194c2624cc381fa 0x194e0df840917da 0xa8c25c8a9f0a79) (w 0x5b405a86ce998b 0x160444c826104c6 0x13bc28e4cc79986 0x1d642f787569993)) (q (w 0x332e3b087650ebe 0x3302666c4090fa9 0x146429c4cc18186 0x124c4f84ccf998a) (w 0x1254098842519a3 0x3314124824d199e 0x2fb44dd81fe998b 0x26ee0df8409027a))) (q (q (w 0x333e04780830d3d 0x2406100890104cd 0x334e398816d0e89 0x1d5a66ac0b70d75) (w 0x1cea66bc695010a 0x33666678693010a 0x336e0cb885d10c9 0x3c00980090b99)) (q (w 0x4c5c34cdd8fc6 0x20c09e8948970f 0x11a266fc6950ebe 0x6d45364ce185de) (w 0x339665e854299c7 0x339e3a5813d0ffd 0x201466dc16d19b5 0x27d417583c299d3)))) (q (q (q (w 0x100448e4ceb86ae 0x33b62008586923b 0x2c52677c5470d01 0x4f44b94cf1816a) (w 0x19263248c0c92e7 0x21ac21984db13ed 0x20ac44786290a1e 0x33ce0e8889e93ef)) (q (w 0xa6a67ac17910ad 0x322c1094cf78442 0x16d62da858499f3 0x1b125aec34516b9) (w 0x196e3e787bf0cb6 0x219c3a2813d0ff1 0x15344064cfb8332 0x11f45f64cfd8a9e))) (q (q (w 0x34061118aac99ff 0xae415b82bd150d 0x340e0bb8856857b 0xed24e8c12b13a1) (w 0x15fc2b94897912e 0x1cec66c88d89a0b 0x341e43287be91b3 0x119a684c1450de1)) (q (w 0x12843e24d0b9366 0x11aa687c13d1a1b 0x20f43188265159e 0x2fe05f8552959f) (w 0x2922226c44d0a39 0x15244c24d1199b2 0x12ac3e3498584f6 0x345605a86c49a27))))) (q (q (q (q (w 0x33ba68bcaeb0ee1 0x150a68cc47d1a16 0x41420245098a12 0x1f2445e8a509a37) (w 0x22f2528c4a50962 0x3d41314d1d8962 0xc1c49940f5994a 0x34745654d1f917a)) (q (w 0x348e25287c89a43 0x188426884db14a1 0x11743b8827b0a92 0x8841d4869e94a3) (w 0x12bc5284d2591ca 0x20f407a4a519a26 0x2b2c4b781bf118a 0x1f2c3b8827b0a92))) (q (q (w 0x1cec5288d250e76 0x219207ac7570ee2 0x30c13185c711d6 0x24cc0618a5692df) (w 0x1a141af4a518f7e 0x11841da4d1389b2 0xbd456a44618a62 0x13643e38547067a)) (q (w 0x129420b84ab0f92 0x2b5606184b10f56 0x2abe4748909155d 0x2b563df893315a9) (w 0x2bda693c103054d 0x2d43628d2987c2 0x150c42780fd1a57 0x34b42a38d229a5b)))) (q (q (q (w 0x2b563ab80f515aa 0xa944fe81f3007d 0xf840838ae3007f 0x2b5668e8ad483e7) (w 0x2b6a696c107054d 0x208c66c8adb8212 0x1f343e488eb035a 0x98c2a285470b8e)) (q (w 0x29463df80c314a2 0x2b8c0d581a90de1 0x23fc3e44ae39a4e 0x236452482170a8e) (w 0xa143628ae319b2 0x1efc49980c314a2 0x2d1a528c73b037e 0x336407b4b47858a))) (q (q (w 0x34ac68e8a569a4f 0x6fc0d687c90a8e 0x1d5c3e5873b14a2 0x336456d87cc9a5f) (w 0x23ac52b80fb0a8a 0x34ac68e82630b8e 0x1cec52881bf1a5e 0x7ca56dc7570f96)) (q (w 0x1bc408382a50492 0xa1436281ab0352 0x2b6c14286c51a5a 0x7ce3ab87cb14a2) (w 0x7ca528c1070549 0x40207ac0f515aa 0x1efa0f9c2651136 0x1eaa56ac0c31a56)))))))) (q (q (q (q (q (q (q (w 0x25446774adb866e 0x34be05a89709a57 0x232430d4d318d8a 0x1cec34f8cd919ee) (w 0x34c230dc27b0a92 0x3d40da861b020a 0x1d5c3b8827b0a92 0x1efc60586c48c37)) (q (w 0x20f413180c3016a 0x3d40da829d0b9e 0x186c3ab827b0a92 0x7b4378461b8ee2) (w 0xa9c15281ab0352 0x34c660589329193 0x186c07a81071191 0xa1405a8a1e8c37))) (q (q (w 0x6d43ab861b0d8a 0x1dc207acd1d01ea 0x63c075461b853a 0x1e2c3e188a89193) (w 0x34ce07a87cf143f 0x34ca69ac4af0f89 0x15346804d33820a 0x34de25687aa9a03)) (q (w 0x17442bd80b501c5 0x34ee50d8a3a9a73 0x15fc5da84b10f55 0x1f242a7829d0b9e) (w 0x1b1413c80b5094a 0x34ce3ab87711a66 0x12da4dec9bd096d 0x268e221850f1346)))) (q (q (q (w 0x1cec34f82211a41 0x34f62a78d229a43 0x3474524825b14b5 0x13bc3e6854d1a42) (w 0x8843e783f10a76 0x34cc34f8cd90e76 0x34863ab80f50ee2 0x15fc2e78d3d19ed)) (q (w 0x1b1413c80b501ee 0x34cc34f8cd91a42 0x33de3b8873b0eae 0x3da68dc3f11a35) (w 0x2f9c2c04d21815e 0xd9e1b384ec97cf 0x34ba276c4091a69 0x9e439d87cb037e))) (q (q (w 0x33dc3e54d2f8ee2 0x34d639d8757037e 0x208c3df8d210785 0x14ec26d84c7067a) (w 0x16e42d988eb0ca2 0x88467b87cb194a 0x1d5c699869f19b2 0x1dc407a87cf0e76)) (q (w 0x25bc3df44c79a6a 0xf7c49945b387ce 0x34e469e861a92df 0xf243b885b30d8a) (w 0x186e1f886c48b67 0x131c3b885b304f2 0x3d43e787571a6a 0x16ce2e78a38898f))))) (q (q (q (q (w 0x14ea079c37501e5 0xe7c41c4a3989de 0x2b8c083803e873f 0xa9408488d8807f) (w 0x14ec27a81f50f96 0xa94084869e95c7 0x126a67bc2170452 0x13ec5a38add1a3e)) (q (w 0x24cc50a853d09ea 0x1b1405a8ae3117a 0x1bc467b81ad007e 0x1cec3e681a90356) (w 0x2b8e1238926807f 0xfc41ef8a091a22 0x1f242a5803f12de 0x6ac37887cd035a))) (q (q (w 0x3d43e787570352 0x7d429d403f898e 0x152c63f4d118546 0x1f143e484db1a43) (w 0x12bc252882b0a76 0x3d43e78b150b06 0x1a7c39d87cd19ee 0x41c36280b50212)) (q (w 0x1d5c263803f054e 0x2f9c58a4d339a3a 0x1a7c1e4873b12de 0x177c03a834c97cf) (w 0x6f409c811d01c2 0x184410082030f8a 0x15ec484888f095e 0x9f414085810b06)))) (q (q (q (w 0x1a7c58a8cd911b2 0x33dc084896f17ce 0x1b143df8a09054e 0x34cc1e483f107be) (w 0x1d5c37787c1007e 0x131c07a87cf0e76 0x213c5da403f8f9a 0x6a458086f0837b)) (q (w 0x347446c45df8356 0x28e460082170f96 0x34b436280b50546 0x3d43e7803f0bbe) (w 0x13f2263c4c70eae 0x3d43e787c30f16 0x1f2201fc4c7007e 0x1f3a07ac7c50942))) (q (q (w 0x1f12263c7571a2e 0x20cc0cc813d095a 0x131c45e898b0b9e 0xfc38e873b0eae) (w 0x10ca263c7710f9e 0x3364515444b8896 0x177e43387c689fb 0x23660cd81fd0201)) (q (w 0x156405dc0bb017d 0xfc4b2871c817f 0x25963ab84c715aa 0x296447585a911b1) (w 0x1c7439d885b0a86 0x1f342a28ad5007e 0x34c426387570f9e 0x259414286c5020e)))))) (q (q (q (q (q (w 0x236626387cf0eae 0x259656a85450b0d 0x2594504c4a91179 0x1f3446c816d0f8e) (w 0xfc26387cf0e3a 0x6bc37848d98eae 0x29661d48cd892cb 0x2f9e2d388eb0202)) (q (w 0x262268bcad5032e 0x34a43628197050a 0x262656a8d171266 0x5ac09d813513d1) (w 0x1e240cc8d1782ca 0x347639d86ef0f82 0x295c2a3849f0f91 0x2f9c68e4d3195aa))) (q (q (w 0x5b43e38ad51a62 0x151c09e80f497cf 0x23ac447885b040a 0x96452c81010b06) (w 0x262456a873b17ce 0x1d5c3e784c711b2 0x1f1c504803f0e3a 0x1c7446c898902da)) (q (w 0x1d5c01f84c70f9e 0x40612482a481eb 0x5b44e344c78de2 0x26261ee89f091b3) (w 0xfbc4f849c7880a 0xd9c2644be7880a 0x19742058367898a 0x34762ac85610b22)))) (q (q (q (w 0x177a208c4110725 0xf044354d31894e 0x13121e0c13d181a 0x188c08e840b09c2) (w 0xb142998aba8c47 0x34c43e24abb8582 0x1f1a698c5430b52 0x15346574d33894e)) (q (w 0x212a69cc13d1a6b 0x34e409e854d04b2 0x122c1e087c89a7b 0x163a1e0c53d08f6) (w 0x22cc1e087c702da 0xfc469e886b0b6e 0x4f469c82790d8a 0x1dc44728d348783))) (q (q (w 0x16de01f871d0f9a 0x1e242db8d171091 0x23942a686ef0f82 0xfc38e87cd0ee2) (w 0x1f122dbc7570e76 0x21fa424c3c11a66 0x15342db884902da 0x3d43e6877111ca)) (q (w 0x1d5c39d803f0e3a 0x212625387c48b6f 0x1c743e688e50782 0x1d5c39d8771007e) (w 0x1534425487f81ea 0x10344138bec9097 0x212c09a85590b22 0x14f423d887f0f8e))))) (q (q (q (q (w 0x1bbc3e081bf04b2 0x1f3447283c10a9a 0x9dc39d803f0e3a 0x9e436283f104ea) (w 0x3d43b887570b6e 0x10140828cd88783 0xfc42a6895d0402 0x1b141e0873b0f9a)) (q (w 0x1dc447285b704f2 0x9921e0c0f50eae 0x66c2d0889915aa 0x1cec46e88488b6f) (w 0x190c33089a2904f 0x21fe41988609097 0x1f2443f896f1095 0x209c42487c7093e))) (q (q (w 0x16da413c73b0f8e 0x25f413245b782da 0x16dc0fe8ad51093 0x209e39d882702da) (w 0x16dc0fe8ad503e5 0x1f2424f87c702da 0x1cec41385410a96 0x209e52a8cd88b6f)) (q (w 0x212e49989cf1429 0x2cf4334887f8a86 0x212c489866892fb 0x25f409e8d3103fa) (w 0x1cec2db825904b6 0x1cec66c881e83fb 0xa9c1258964903f 0x212e08482a515c6)))) (q (q (q (w 0x152c3e48d0f103e 0x1f342db825903fa 0x42450f41fd8e76 0x7f4114869f04b3) (w 0xfc38e873b0eae 0x7f61e087cd01ea 0x8043c587c3104d 0x16ec330887e8b6f)) (q (w 0x16dc39d481f918a 0x336448045b7903e 0x1f1c0b6873b15aa 0x152c3e4849f1096) (w 0x1cec3ab8cf70b6e 0x1f3407a803f0e3a 0x1f1a0fec1fd0782 0x2264133816d093e))) (q (q (w 0x16de2ae86228783 0x147c05a80c30cb5 0x186c51c462389de 0x22f4526461b84f2) (w 0x1f1413284ad1132 0x1e24657813d1a2e 0x188c39d86ef0f82 0x16e4101465b8c36)) (q (w 0x3ec0f988eb1a2e 0x196c2a083a919b2 0x1cec37787c10f12 0x1cea0f9c61b0c46) (w 0x80232dc7711a4a 0x98c2e1888f14b2 0x188c30d865b03e6 0x296a0f9c7710e76))))))) (q (q (q (q (q (q (w 0xea434f8cd912c6 0x1b122e1c73b037e 0x13f2311c0b51a36 0x2a4a27ec73b037e) (w 0x1f2427e86230782 0x6fc2e185410a9e 0x34bc36243c18e76 0x1e2c3e188a9020a)) (q (w 0xa5c50e89b489fb 0x1a7c31184fd0a82 0x7cc3e583c10442 0xfc38e873b0eae) (w 0x7ce3b881fd01ea 0xa5e4f883ed1471 0x7f407a878b0f86 0x33644878ca48783))) (q (q (w 0x13f656a873b1802 0x171c52a88eb1a4d 0x1cec3c587c3136a 0x4f468e45c395aa) (w 0x223c0b68165040a 0x16042c189970ca2 0x336411281bf01ee 0x170c0f58c010d3e)) (q (w 0x147c37787c109fa 0x13f656a873b0a0e 0x170e253804f087d 0x7cc1e084fd0f95) (w 0xfc38e875703fa 0x914378403f81ea 0x21642e740f58476 0x5b413041f3853a)))) (q (q (q (w 0x98402e81c483fb 0x1ec41141c584ca 0xf062048d1884c3 0x13f60ad81f117b5) (w 0x13222e3c1f50a71 0x34245ff46238812 0x33241768b0c8cb7 0x212e1768456903f)) (q (w 0x73444f485995fa 0x18fe31f848890ff 0x102452689b908d5 0x243e43387569203) (w 0x7ca489c6811166 0x1a7a0f9c27b0a92 0x9e411886c51a36 0x258e2a6829d053e))) (q (q (w 0x2c4a487c5a9121d 0x9e4362496583ae 0x11ec6708adc92fb 0xf7c50a853d09ee) (w 0x1e2c3e18cd0932f 0x26d65df8a8a9347 0x26da4e7c54d17b9 0x127c4da49b785ea)) (q (w 0x1f0c55d86e8936b 0x2ffa50ec4ef0f16 0x3d432d4a1f828a 0x26a450a40f5807e) (w 0x22a4082897c8cb7 0x8c42eb869f053a 0x1f0c60686490c9a 0x2d1c4f8464d8f16))))) (q (q (q (q (w 0x1e2c3e18a7f1153 0x7cc3e3497d87be 0x1dc4252849f0e3a 0x12c456d41f38f9e) (w 0x2a4e2548ada9517 0x2a2c38e88670f8e 0x1f244c585cf1066 0x1dc43ab87cf03e6)) (q (w 0x2aee48987c683e7 0x1534252849f0e3a 0xfc429e4ad58f9a 0x2c363628afd88f6) (w 0x110c3218af9096e 0x12bc25887c5073e 0x173a589c7cd0a9a 0x15342548963073e))) (q (q (w 0x2be4586439f8f9a 0x153425687c50c9a 0x243c31c49638f9a 0xfc429e847b136e) (w 0x1eac33c82790d8a 0x1c741cf87c712c6 0x153456a87c91626 0x1efc0f987710f9a)) (q (w 0x2bf4232439f8eae 0x293457c89b90d8a 0x153c3e582f509da 0x1f2450e87ab0f8e) (w 0x129420b84b10956 0x32f431c44ed8f7e 0x5b43e5840908d6 0x1f143e389b505ea)))) (q (q (q (w 0x128424f89a30f56 0x1d5c3df81f30946 0x258e66d87c6921f 0x1c7448787c91526) (w 0x1dc43ab839f09da 0x2f721cfc7bf03e6 0x1f1441c8643138a 0x153425284af0f92)) (q (w 0x127c55d44ed8f9a 0x244a487c7cd0a9a 0x1f2454987c70a9a 0xf7c276871d121e) (w 0x1dc43e681f3073e 0xf7c4d1853c89db 0x244e2a78678921f 0x13e4517849901e9))) (q (q (w 0x186c50a853d09ee 0x1d5c25884ab1226 0x243c3e483df0ee2 0x3d60f9839f09da) (w 0x14f427b846f15b9 0xf7c30d84f7942a 0x1f243b887571226 0x7cc1cf84ed121e)) (q (w 0x186c4dc89969347 0x5b443389810b42 0x3d438e89a30f8e 0x1d5c48787c90a9e) (w 0x13b41cf81f30ee2 0xe7e25188bc81eb 0x12b43e289c50c99 0x1f2449983df0a82)))))) (q (q (q (q (q (w 0x1dc40f980f5073e 0x13b607a88bd0eae 0x2b3c4a885b10329 0xa742e785d51066) (w 0x186c45445b182da 0x1f143e3847b0b62 0x12b4254897d0e3a 0xf7c3c587c30962)) (q (w 0x24cc27687cd15b6 0x1dc43ab839f0f92 0x3d607a854103e6 0x7ce36984dd0dad) (w 0x65a276c2230d71 0x2bcc10945b18c76 0x240078ba68c37 0x18ee63481310026))) (q (q (w 0x3162ab85790189 0x15e607f885d0335 0xa7a326caaf0b01 0x181c335485d843e) (w 0x16bc0e34607811e 0xb3c4cd490f8bc2 0x26064278b2e92fb 0x265e151818b04e1)) (q (w 0x1a0410988b31669 0x16024cdc94b00f6 0x268e59783451662 0x26d64c68a0d0d25) (w 0x26364c689d70d2d 0x275e098800f1969 0x201a506c4ef0dd1 0x18ea50ec80d0916)))) (q (q (q (w 0x8e610882430472 0x9b2121c8eb165d 0x604592463b915e 0x9b2457c1df001a) (w 0x1fbc5c34a939886 0x12c23a88a6955f 0x229e08a820e88eb 0x1dba55dc009001e)) (q (w 0x10c06b4acf93c6 0x1b4405b87d895ab 0x2be669d8b2e95b7 0x1aea11ccc690471) (w 0x72568c75915a2 0x6d452b4afd9336 0x1eb405c86c2961b 0x5260a48bfe9627))) (q (q (w 0x2cd63df808f0e79 0x29b205ec0bd0bb5 0x1c06b4b3d98d2 0x7c40504b87800a) (w 0x1b541458814974f 0x2aee0508aba977f 0x201a453c119114d 0xab448e49919322)) (q (w 0x22cc31d4bdb8556 0x3f231dc585036a 0x7441374bdd8b6a 0x4400a85cc9887) (w 0x1ed423e87b6995f 0x13b627686d4996b 0x334639c82230f75 0x3c00480130bf5))))) (q (q (q (q (w 0x33de16786cc99c3 0x3c00480130bd5 0x1bcc3c688a49a13 0x1e6c452478d8fa2) (w 0x3322687c7010fd2 0x6d41024d1988aa 0x349e278851c9a4b 0x176a692cd2504d9)) (q (w 0x28d41c145db8682 0x13244b082669a5f 0x2a060b68a8092c3 0x34c606082fb076d) (w 0x1d62699c18b13ad 0x6c40504d359986 0x7269cc8b7167e 0x150c2d48d3d90ce))) (q (q (w 0x16a442788529a7f 0x260430c48538a86 0x200c66288069303 0x31fc4034d419012) (w 0x1d9a6a1c7f91006 0x31fe3af876318fe 0x34d24aac0b512a9 0x219c3da4d35965e)) (q (w 0x5b44014d458eaa 0x26045504d478ec6 0x4c40098aba9543 0x352605a8bb49577) (w 0x34d66618d350d75 0x352e3de8337101d 0x258268acd150ead 0x2bc59d49618812)))) (q (q (q (w 0x3c00486f49677 0x2d45244d4d8026 0x34263f58d089a9f 0x1fea6a8cd1501f9) (w 0x21943ec4d53859e 0x1f4c6a64d558ec6 0x355e4eb826c9a9b 0x1ac26acc8b718d2)) (q (w 0x21451f4d5b953a 0x356e6ad87ce9abb 0x1b5a6afc0b70d85 0x8f44464d61965e) (w 0x32d665a87bc911b 0x1e26b1ca21155d 0x3ae07580ef06f2 0x24121bccb5f0141))) (q (q (w 0xbb45f949058142 0xb3c4694bf39992 0x13fe09584fe9acb 0x128458f8b651895) (w 0x35a601089fa9acf 0x2d2a6b5c1b3182d 0x35b6109838f0056 0x21bc16283771451)) (q (w 0x1b8c0958d6a90df 0x35ae250820f087a 0x32da464c2a11191 0x1f7a6b7c2370142) (w 0x29da6b8c7690186 0x32da626c127189a 0x10f43104cb7846e 0x27ec1208c4b1ae7)))))))))) (q (q (q (q (q (q (w 0x46a6bac1d50422 0x30d208dc0970132 0x114a6b1c70f1ac6 0x202a615c2411856) (w 0x1b326bbc80f1442 0x20220f9c1f3106e 0x20326bcc76902da 0x1ffc40389910782)) (q (w 0x5221e0c8151022 0x7246224149824e 0x35de6bb880c988b 0x724425c84b08a5) (w 0x1f8a6bdc24114da 0x30d46348c59108e 0x32826bec1c91a12 0x12f26bfc23d024e))) (q (q (w 0x360e24a8d81835e 0x361605080090b81 0x2eac5b2887f1b06 0x2e1a6c3c4a1198a) (w 0x2f22074c0e90772 0x190426743af875e 0x11b429e4d8989de 0x362e0ab82a288db)) (q (w 0x28a26c6c20f14da 0x14f4280849906de 0x26a429d436f8a76 0x8f464481169b1f) (w 0x28644eb82b714c2 0x12cc67a847710fe 0x7541378047116e 0x3a408b4d9190ae)))) (q (q (q (w 0x14ea074c53d054e 0x31a26c9c9a905d6 0xa8c108821302ae 0x8f46c24d95916e) (w 0x63403680e89b2f 0x215c50c826f0316 0x280a074c1d51a06 0x2e043688d99850a)) (q (w 0x36760c881b29b37 0x367e35d80b70eb1 0x2ffa0a8c02b02a1 0x2dda60cca6d1832) (w 0x3686405880318da 0x2dd25ddc47d1775 0x20043fe87f909ba 0x2e0407e4b758ff6))) (q (q (w 0x23ac6618ad09b47 0x11f45294ad190b6 0x7546268d6a9b4b 0x1b2c6704d6b894e) (w 0x22dc5b18b3c99c3 0x369e0178978967b 0x229e15a8309114d 0x36a61dd8ce51961)) (q (w 0x1b0a6d5c9d50fb1 0x36b636386cf136e 0x36be10a843d1729 0x90415e81211add) (w 0x17aa090c61d047a 0x18762e686011112 0x30c2187c31d061d 0xfec698431d8fc6))))) (q (q (q (q (w 0x34c666284fe9863 0x2b4a620c0671881 0x10044a44ad387fa 0x36ce2a7829e9b63) (w 0x14ea6bfccc51afd 0x43c0c24db587d2 0x235e1ff88d6830b 0x2a7268bc1111a2d)) (q (w 0x107431f43fd87fa 0x19262a786488c7f 0x252a088c11113d1 0x90422949e98802) (w 0x313e0938c4e9b6f 0x34ba27ec94f09f9 0xfe45f443f787ee 0x2fa62798db487f3))) (q (q (w 0x1fea639c23718e5 0x2a52697c80d1b42 0x2ecc1b0836d058a 0x20346368510952b) (w 0x36d60c689d69b43 0x305a6dcc0a11aad 0x62c0c04dbb8a06 0x36fe11b82a49b7b)) (q (w 0x365e45b8d971b29 0x365c0928d8709fd 0x127c45b8c450942 0x8445fb8d6c9b0f) (w 0x8f44d78d8497ef 0x2d824d7c9a917ee 0x305c1088b618972 0x128c69889af046e)))) (q (q (q (w 0x8cc24149af9b0e 0x145425b84e909ce 0x2aa435842338a1a 0x2a74355448389ba) (w 0x2fde554868a953b 0x11f457080db0a59 0x361e55486a881b7 0x2fdc6c380db1ab5)) (q (w 0x213c2418a9d01fa 0x36e41c85430cde 0x211c2538aa90d4d 0x150c241884f153a) (w 0x1ac460d88d2953b 0x36e54e80da9ab7 0x36e06d8aa90d59 0x1f2c4a580a31441))) (q (q (w 0x36e06d869f0f9e 0x2a763578aa90f99 0xf7c37440db81b6 0x63469c89c09553) (w 0x22dc138826f1b6a 0x311432d49c19722 0x2d466b894a9a73 0x23ac6a880fd17ee)) (q (w 0x41c084885310b6 0x3a46b9821497ef 0xf7c06b801500ca 0x11c0c0818d0a7a) (w 0x35460ea885704de 0xf0c1df81d717c1 0x5b42714d7389b2 0x2d1c5b6853c9b0f)))))) (q (q (q (w 0xadc2674b6d87be 0x370605c86d69b2f 0x370e62c883b1869 0x16f2643c1d3190d) (w 0x1ac26e2c8451442 0x1ab26e3ca21142e 0x20ec61c8dc7142e 0xfd464380eb015e)) (q (w 0x85c4fe8405151e 0x216c47582a5046e 0x3ce1f580f293fb 0x63c0c589fd1539) (w 0xa9c11e81930366 0xa921f5cbf7054a 0x35843ef49fd847e 0x2fdc4fe83ea9b8f))) (q (q (w 0x1da437b87de87d7 0x1d5a6e4ca210d62 0x1bdc3ed4d079a0e 0x341c6e486ad0eca) (w 0x2fdc1528217153a 0xfae42d88eb07d6 0xfae1f58bf713f9 0x62c13880cf01b5)) (w 0xa94153823d0366 0x27f41f58bf70326 0xdb97ee 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,11677712430),(18,8486470663288824971407),(29,1878041729362509835),(31,117660227911766),(39,16242262243),(47,126033542186047456325828627),(63,9335110972568019468482),(79,117659959230615),(80,1026919683100868776),(93,14351864159359312551942),(94,2028466290842563395867442206031878),(95,2028404386283927211470834052063238),(98,1825580289944514897476308764278790),(100,12885680192),(109,343045836833112703550355482306134395306031),(116,626471110460746133581170401453),(117,54407565547911714012545164),(121,117108727062668),(122,117660630597718),(124,188572552609814),(128,136902151151776),(134,2089335797133173826439968242941962),(136,2028404386284037923462673126735878),(138,873790146729820294),(139,873792345753075846),(140,873796743799586950),(141,1022435325195247754),(142,14905419600110310195234),(143,873791246241448070),(144,623995229164649726269585440902),(145,873797843311214726),(152,107214464712872),(161,10846928735012546469894),(164,8929264565456276480169),(168,1035937327380496551),(173,9187577558973266985127),(180,17780452892580513592883336991614500898),(185,10994520702001000833034),(191,837765199746654346),(192,1053937981860438154),(194,247606446115881703097323814922),(219,11585118260682304167978),(222,29058785306),(225,11289668611578937106450),(226,52174511276858908223245567086349860904),(227,11289920815357093109778),(237,837769598330101906),(238,1089973376620331187),(239,1089971177462849682),(240,1089973376486105234),(242,136902151168160),(249,931007080798501733721894166556),(254,11585037196439035723823),(281,62481180045575623294736281732173283353),(282,2028399433919380983149711151349784),(284,68915671624570731414888598),(289,28790448157),(300,1139528366422171734),(304,157240296955963),(319,4132521078658400092226),(331,1139547611231715522),(349,1805998431794724930),(350,138555110088899),(363,30226318708691662163992582),(364,1468229559387742214),(365,7084252354570109820987),(366,932356187030143111),(370,1035945575865450695),(371,599232499111764944048062873743),(372,126458200121478),(373,8412710711340798935190),(376,247615514129579598823825883142),(382,12175256455500821782538),(390,1053955576194228362),(391,128657693171867),(394,1630361895557636173),(398,8486371567602402451558),(408,2535581007247903430780451551420442),(422,12470512451469814947858),(423,118211594215559),(425,68916704768357243050016915),(431,981902380739747986),(432,1089988771796639890),(433,1089990970819895442),(435,921139219441970303187357696050),(439,5132063721132004319698894051508397),(441,16309305557),(444,6789212565475876470904),(445,1103480874954039442),(457,9335174031210683580598),(458,1026938926232256665),(463,16174989407),(471,1139544862251368625),(477,837768498281513018),(480,41875712504042078808148148795432960094),(492,30226576990133590396780572),(497,76472970792326687394119834),(501,343045836833112704760056092193457135403055),(507,6936831699963000833038843805515782),(508,12765628834750780792858),(510,157236001890329),(517,194620672491619),(518,194621209362531),(519,194621209395299),(520,9335174031210683621558),(521,138554908754100),(522,16242229475),(523,1859759),(525,2454431560583041301546289728946210),(535,133604085973038),(549,891425031574052344718489354278),(550,1121530463808970936),(553,9298280542513306992820),(555,1080992019110232232),(556,1117020816129196200),(557,16108036281),(560,517286689427102108695301729244003095109658),(566,139103993356508),(570,130305953980587),(577,623967723703888497211503001687),(579,2515288693821595256373964144181282),(580,13429788193594314162220),(589,1080994218401956012),(590,1135037413930541228),(611,75263528346763511171645526),(613,74055672631994578025996458),(625,130873009199294454394380330),(629,36272091640008665385680948),(630,9150404801458388541468),(635,76473745659174319862538454),(638,623997044361407791257462661287),(639,1139547061408899245),(640,1117027414004367540),(641,131953543487662),(642,1135043461982617780),(644,4722789854223926640666),(656,309521584144435491191057088546),(658,37782879889577333607342106),(661,114852675792886373922201692),(665,133605831188693),(673,28992077918),(680,15053124196676699816000),(681,14351864145614343323654),(682,13651153631026661179442),(683,14647012050793696149510),(684,14315123789751604543522),(685,2312442300355490579888528234397714),(686,14942159955973048975366),(687,15089733908563463725062),(688,15089887040847405711394),(689,1026942225773822146),(690,2454451368833296749082463522988054),(691,1914089222441615402),(692,19260629030),(693,3547451),(694,21270183513565901537836806884918157372),(695,14499591230488700059682),(696,14794739135668052885538),(699,3449113),(700,423364206314962966),(701,3416349),(702,16980517069),(703,3383583),(707,8590704666),(708,576512435457318934),(709,1769969634775760962),(710,14905550244087023403072),(711,1360143716006092842),(712,3187043),(713,9187505489832813617346),(714,869297544769192109),(716,1787984033285242946),(718,163425616307353245215308726278),(719,1026942225236975816),(722,20334755862),(724,3547439),(725,11326751249810657181730),(726,14757656497436332810258),(728,166038806413359),(729,226507516026905),(730,19260629034),(731,276877924064535709366595629264373272119742924759056390),(733,3547447),(734,9298276032309361516649),(735,36574175471426183073554479),(736,8486326530506415587462),(737,1089998668676251814),(738,767614105156092543089858887702),(739,139104060121269),(740,14020088512500852293692),(742,1035908187906162790),(747,3547457),(748,3318091),(749,19109680895795185690650148076645335046),(750,3318097),(751,11142887380486889889839),(752,1824012830304206914),(753,1089951383434608754),(754,1837523629186318402),(757,1080944184179867760),(759,4243233078744281964623),(760,70374046384198),(761,3514703),(765,702641815480746012),(766,34458075595187426402336786),(768,1116972981198831736),(769,1094477526137757862),(771,391843957598208026),(773,3514711),(775,13356005721448725102666),(776,104575551798932480008347677),(779,3514715),(781,828762947891232862),(782,5030631862443092946351995080130616),(783,986403780672577675),(784,15705358563),(785,13651108587333000773682),(787,125358755643586),(788,3449191),(789,810742502202212376),(790,116009685147786),(792,3383659),(793,3984978658960616013862),(795,8634112159971199967296),(797,157792468361263),(799,307042983687456028022492430370),(800,14631461015),(804,4464621031976145002552),(805,1950127362490695709),(806,47690983415062888520269550843301691418),(807,316950433269082905973854011442),(808,3416435),(809,287236849716500806075570118703),(813,1139547061408719028),(815,136355885244595),(817,1026942225773945026),(818,1441220604597854264),(821,157236001693722),(822,11585118278274758623261),(824,38690238422652149052440636),(825,1139547610224804000),(827,8590680123),(828,70375052943420),(829,3383667),(830,9335043363591919747128),(831,28186771550),(832,28455207006),(833,4722884453457749270607),(834,133605831123122),(835,1914091971288039519),(836,139104395952333),(839,34758794281953105021190166),(858,968389380350853254),(876,9335137994165313929410),(877,139104530170037),(879,819735405792378934),(881,9298276039463032750258),(883,1080970025589129376),(884,9003105606939157643476),(886,927821796849270862),(888,963869287847886934),(890,981864992377716826),(893,1053937981860438171),(895,13758627997),(897,139104530301109),(899,1310813),(901,38689574254288856049901597),(903,1135006073687965820),(908,102816082509963),(909,131953609793590),(966,65889777961274711371776040),(968,11806492703664504242205),(1035,196819561537603),(1036,196819561537571),(1037,3383655),(1038,2629919),(1039,76473745663680668939780273),(1040,576529478088925213),(1041,157236270161942),(1042,95668988403846),(1043,76472970769799892694384663),(1044,12550815771),(1045,3449209),(1046,544997684231544888),(1047,3088753),(1048,4722911482199989764118),(1049,3383599),(1050,1364661063958462520),(1051,1693419988130340967),(1052,27717009502),(1053,576527280542302264),(1054,3383611),(1055,3481959),(1056,38689869460746878073749542),(1057,69519986937908557633470598),(1058,576527279736995896),(1059,544999334170386526),(1060,270248416054034454),(1061,623997044361407791257462669480),(1062,73148683047312037466726602),(1063,3547423),(1064,166038805536795),(1065,102812927901743),(1066,4722875449008145686566),(1067,133603213631658),(1068,76473745650164369345388712),(1069,28723642462),(1070,1441222253865263145),(1071,8855139778499468304443),(1072,166033168457775),(1073,101167351095319),(1074,19193880635),(1075,166033436925999),(1076,8965991420966902775942),(1077,11437526296992653131814),(1078,119858445148206),(1079,623996742240606324399093170361),(1080,14020088512500382261301),(1081,1657391190910009385),(1082,4722911480554212622392),(1083,4612231016111888195640),(1084,837771247731761298),(1085,139104596893867),(1086,562985691508981786),(1087,1139544311555612853),(1088,995401079087382592),(1089,14765531289),(1090,9334921798841869369497),(1091,963850593868234838),(1092,4722911480553876996152),(1093,3481935),(1094,1085473625350676640),(1095,3449143),(1096,4612208486566060294173),(1097,209465555558460),(1098,3383643),(1099,232760536037143348928926007322),(1100,3416379),(1101,2580767),(1102,66499000698551131796357178),(1103,1139544311555596466),(1104,1134987379708313724),(1105,864771402066083904),(1106,247613398103490327562007412770),(1107,66196326490279354777616518),(1108,75264561522083467475148994),(1109,1139536064882999490),(1110,1139531664957218976),(1111,599233708074473546525510582444),(1112,16980336800),(1113,3481903),(1114,21542330406),(1115,2072805),(1116,105558351282222),(1117,138552827412575),(1118,14362984543),(1119,107214867234971),(1120,46525008281619256032265559588387078154),(1121,14765744323),(1122,3383607),(1123,12618090917005437362255),(1124,58337496888945382551404692),(1125,2810167),(1126,16980418780),(1127,3449175),(1128,2810143),(1129,5839044633),(1130,3383639),(1131,47832514355250),(1132,38689574254271261716135983),(1133,576512432504389670),(1134,576517383460937775),(1135,29058523174),(1136,23018725414),(1137,106114617548960),(1138,9150548936445525671993),(1139,76472970792326687528386754),(1140,3416445),(1141,3514655),(1142,9298028306845622304814),(1143,423386198426468374),(1144,1747451636638908482),(1145,7121285487298574753916),(1146,133606032556210),(1147,102816283844747),(1148,12550815883),(1149,7932924192900087103622),(1150,14430003350),(1151,132504104665263),(1152,38689869460746878073782314),(1153,18136064257745605194104854),(1154,626472924476817994559859818664),(1155,576496490458243110),(1156,3416411),(1157,2842967),(1158,4243165518152533065754),(1159,2312442308214393918660847725862930),(1160,136352327803005),(1161,62128715735100),(1162,1117010363989803073),(1163,9298028305192797995054),(1164,136352327802993),(1165,1139536064480297120),(1166,43435675926554),(1167,1544791853705510950),(1168,252231818856939542),(1169,132504104575136),(1170,1135039057694302232),(1171,12953518233),(1172,12953510041),(1173,117659421892654),(1174,15369683039),(1175,113261912399926),(1176,113261375381550),(1177,14631485535),(1178,990912328639307915),(1179,14362894431),(1180,1134992872366907451),(1181,8486340029205837258813),(1182,14161502355),(1183,136354072559711),(1184,13208413754460270542886),(1185,136353267253343),(1186,136353804124255),(1187,16309330130),(1188,51680200933398),(1189,8590704662),(1190,102816619602090),(1191,16711983288),(1192,3481969),(1193,37783396492999086157127754),(1194,11585118287070851620893),(1195,1116994424628682904),(1196,427877702486581286),(1197,3800457156886654279727),(1198,170982648586296),(1199,3449203),(1200,284758551601710761349782781978),(1201,8634040046849878351919),(1202,1094498968963309715),(1203,8486484158686758821927),(1204,1670866251771330582),(1205,12550750259),(1206,102816753819802),(1207,139103053725791),(1208,4722659249834732961818),(1209,3800281511003225972778),(1210,7121280982050149761170),(1211,463918595676782614),(1212,2170465435547780508135207559380998),(1213,36574286205943719618429010),(1214,108202661326189092844003375),(1215,9150639008432972570679),(1216,23287521309),(1217,623994323982922527991430635585),(1218,562985691509047338),(1219,1896113853172211750),(1220,1121521666373673154),(1221,175930249584699),(1222,1116998270905163831),(1223,132504104665257),(1224,9150639005139001606187),(1225,120960977158219),(1226,8412701704141342859458),(1227,869297544769151130),(1228,8043483046404751335483),(1229,828762945340817455),(1230,309519165923766777377276010522),(1231,13872496541113814605880),(1232,16980344949),(1233,4280162589091381526557),(1234,157236471488541),(1235,1116999922856960055),(1236,136355885498548),(1237,544965794837250073),(1238,139102986346675),(1239,42041866003515495376074525600069828758),(1240,990912328639144083),(1241,3481963),(1242,1116992773347090489),(1243,109411771653779054783848495),(1244,3416427),(1245,284758853980834193189330411567),(1246,13577943119332551565416),(1247,1103514963975757970),(1248,5132063721132004198084110382956698),(1249,13355960682153647882282),(1250,16980344941),(1251,1121521666239250592),(1252,93698170950993854387904562),(1253,1080944184179867727),(1254,14698438810),(1255,13577348635934797389889),(1256,1116998273120706712),(1257,9298248997517256466510),(1258,14020088508102268911676),(1259,1026919682631098536),(1260,8412683686994054316182),(1261,9335169523209788121261),(1262,38690238458685343312314418),(1263,4722848418613416312911),(1264,129207314825421),(1265,131954280882240),(1266,1094495120404332698),(1267,968389382498336903),(1268,8590581782),(1269,113813010833543),(1270,120410617421978),(1271,9150454355355659141272),(1272,136904500150466),(1273,1670905838619754552),(1274,120410617782426),(1275,69955552220664109067963232467118645286),(1276,131956025802831),(1277,1094477526070509718),(1278,106115154313369),(1279,1094477526070542490),(1280,106115154387104),(1281,481918149437284378),(1282,120960977641674),(1283,1414163272303001629),(1284,15772336223),(1285,1414166021082071069),(1286,76473745663672971553325268),(1287,131955221184558),(1288,4722929484504475590712),(1289,8154384218563153469494),(1290,16980541659),(1291,157236001456153),(1292,1094498968359362743),(1293,2842911),(1294,9335169524304802873450),(1295,73146875104243433854066857),(1296,563016481593081912),(1297,4722789871818260496410),(1298,423369154989801497),(1299,1292566082363932698),(1300,8634067138824709456076),(1301,423369154989801494),(1302,1441220604597829661),(1303,599233709292125307270466224332),(1304,7505387856700126030729720984199195),(1305,106115221397657),(1306,247615514129579597171806781446),(1307,125358017364121),(1308,139104933011676),(1309,12765628834750780792861),(1310,134702725243050),(1311,1288081174434127894),(1312,114852675792881974466011165),(1313,1099011914909311159),(1314,1544765462205054998),(1315,63228026216473),(1316,70375052623894),(1317,1035925232752582790),(1318,27918336094),(1319,4612231017210527318076),(1320,12953518237),(1321,4722929496601989464156),(1322,1139536063071002777),(1323,4722789854223926706202),(1324,136903560445975),(1325,4722789852024635015190),(1326,38690090763120168722120729),(1327,38690238400127003955519517),(1328,1035943925054292115),(1329,1049444827861950624),(1330,132504104542368),(1331,1139544861445783746),(1332,131957167341614),(1333,623996742240588306150480822446),(1334,8486331036855090659496),(1335,127005270876206),(1336,2535600816102142132265419658395682),(1337,13208413754460270772294),(1338,1026942224498704541),(1339,869295345343209638),(1340,950360688727310483),(1341,1396163716999209010),(1342,1121502422369616022),(1343,1139547611231781084),(1344,11585037213481465954351),(1345,2596457946922180315549132560752669),(1346,8633918497494803005611),(1347,9298276039463033012434),(1348,819754099772031030),(1349,117659489149014),(1350,38689094629935189986861085),(1351,1745056),(1352,9335151509363786055874),(1353,1053945129088696492),(1354,599233709255209296722970951818),(1355,1441214007528054809),(1356,68725785501725),(1357,8929282598548832698575),(1358,9150548914451669516382),(1359,14832640184),(1360,563008783400951837),(1361,120960977551507),(1362,134156727574675),(1363,133055739748507),(1364,76473561196232234659135700),(1365,13097485548602093813766),(1366,70375052943416),(1367,1089970077414260850),(1368,134156726722611),(1369,136902151168176),(1370,1288079527045734425),(1371,129205167038618),(1372,12953452601),(1373,8412544060560386654376),(1374,828762948696940713),(1375,133603213631642),(1376,1040449725516660871),(1377,8929061901822569136274),(1378,1950129011758170168),(1379,12953321529),(1380,133603213615274),(1381,576512433712496696),(1382,1666447868389384242),(1383,131955221332032),(1384,981886983818182750),(1385,1504258906229694538),(1386,981870491076804751),(1387,1558314196654506013),(1388,5839142937),(1389,1080983767806246939),(1390,8929215044004330766538),(1391,34760602292582301121044559),(1392,114852565094406983399596124),(1393,12953493657),(1394,106115154288793),(1395,133603213394067),(1396,1040449725516931207),(1397,68725785501755),(1398,1058466873409495179),(1399,9335146996966924705946),(1400,19193847863),(1401,10134487134),(1402,73148129640483477639479442),(1403,14765531293),(1404,481935743771074589),(1405,1657454963591094376),(1406,828762948428103774),(1407,1139547061408850093),(1408,139104932823221),(1409,1089973926376145066),(1410,1090000867967975594),(1411,1825610005947136739023415943446534),(1412,4722888963654916227154),(1413,120410281820243),(1414,6604510890821396422682),(1415,842273746773524627),(1416,85220741857302),(1417,8043708243427744768027),(1418,1288081174165667865),(1419,130306826453197),(1420,118211594469399),(1421,12322906978081263181894),(1422,139104597450925),(1423,73450729886136926427529384),(1424,8892393620596365664417),(1425,282282369181081190045405478946),(1426,12550750355),(1427,29058523178),(1428,94905289007702009469853725),(1429,139104597401773),(1430,139103993299149),(1431,19193880605),(1432,1878064824006098994),(1433,13208413748962376736809),(1434,981902378725490711),(1435,1103514961828012178),(1436,1288079527045980215),(1437,85222285639774),(1438,5132046386343164083879083056152744),(1439,76473708765688922161709228),(1440,1540294300586926102),(1441,873796744135131270),(1442,8966135548799832473746),(1443,1089991520709894349),(1444,114852675792886373519163437),(1445,8486470663288824971398),(1446,69521315270132641979064454),(1447,1094498968963571890),(1448,1094498968963571893),(1449,16616688737389691836617105506075492358),(1450,73450582456316567458594962),(1451,968391031765778567),(1452,599232499111764944048062873734),(1453,13651113095330943262802),(1454,111829918476942290041921591),(1455,15369437304),(1456,1139543209024053425),(1457,132504104665261),(1458,1974499),(1459,1139547611231699154),(1460,73148092724475682144600210),(1461,599229175598864247485581377675),(1462,626470808745980222268302287025),(1463,7895891077217273782329),(1464,139102986543277),(1465,170158963913317241869693041469126936248326),(1466,63143441566239147381290725659529494588),(1467,13651113095330943262770),(1468,113262180835386),(1469,129207314784410),(1470,188022327492663),(1471,927843788289327131),(1472,1080966175620202523),(1473,1135039056150757441),(1474,827016490278240978391689519178),(1475,119857237680263),(1476,8412584591307564245127),(1477,564559297937638673671957897362),(1478,968374537145409671),(1479,1896150141888307256),(1480,1139547061408858292),(1481,864790096045736000),(1482,9298276039463032791218),(1483,8486466149785069477952),(1484,1080994218401956011),(1485,995413179554291858),(1486,9335169527057608974507),(1487,1139544861848199306),(1488,136355548954703),(1489,136355549659256),(1490,102816753819818),(1491,1103507265045233832),(1492,1099011912761753775),(1493,136355080093864),(1494,131955221282874),(1495,9150454355355390812312),(1496,282281160255261575416230772770),(1497,8634062630277010899082),(1498,19193782298),(1499,9187505475537685807239),(1500,8929066406522781909138),(1501,73148645725928042867335277),(1502,139104597450929),(1503,9298275991627162460221),(1504,139104933011692),(1505,7600878270131204579382),(1506,8486321992267675230262),(1507,113259899133976),(1508,1139544862251368620),(1509,76473561182699992212930731),(1510,131951596527640),(1511,869297544567799968),(1512,131956026753114),(1513,15369617521),(1514,1135028616763613340),(1515,1121502421899878560),(1516,1139542662825058485),(1517,5302149146),(1518,51680200966170),(1519,945869184734249055),(1520,914332989407846546),(1521,9150670557825929183400),(1522,136902151110825),(1523,1121521664561250461),(1524,16980533461),(1525,990912328639144093),(1526,13355929156955920621615),(1527,207261096296486),(1528,1121502422369714342),(1529,9335174031208804188328),(1530,869295345141883040),(1531,7896075746795047338031),(1532,134704335896755),(1533,6752183951195412414550),(1534,106115221545133),(1535,8929061902373466046630),(1536,16711688345),(1537,9187532497135450030186),(1538,136902150979737),(1539,1103511113872875695),(1540,8892199938323725557814),(1541,14698152093),(1542,1657391190910009447),(1543,1026938926231920775),(1544,73146875099735434166681735),(1545,102265051635847),(1546,13208386729564038815782),(1547,106115154485424),(1548,599232499111769452597506064552),(1549,9298194954321929101383),(1550,101167351849095),(1551,75264635363083714307678375),(1552,75264635363083714307678358),(1553,126457662546022),(1554,136353267253361),(1555,2028374673607142817089751238328326),(1556,1121530463808585905),(1557,76171514204269011489185942),(1558,9150675058121249792105),(1559,9150639029324163661929),(1560,1558304301049856011),(1561,69520060747404500412448832),(1562,1116991675178483832),(1563,7121276479000144109688),(1564,9298249001915302977622),(1565,13355924648408021327914),(1566,102815746875531),(1567,1121528811319910573),(1568,12550594707),(1569,133603213615258),(1570,1053945129424298158),(1571,16980476123),(1572,132504104657065),(1573,76171477315281164759933111),(1574,623996742166819333808791634089),(1575,623996742166819330510323900585),(1576,1026942225505337501),(1577,1000293334364073782189368819741),(1578,73450729886136926427553966),(1579,1135043461781430389),(1580,76171477310752275358351477),(1581,842274847426166951),(1582,56524108186546687029100686),(1583,463045494264190460142392926347),(1584,133054732320881),(1585,133057014775922),(1586,138552290541681),(1587,124806650757288),(1588,8412557571359201657000),(1589,8412526040113757872262),(1590,9298249016208954138736),(1591,9150566931049000927325),(1592,869295894897713319),(1593,7121285486199667286183),(1594,9150404784419448447030),(1595,9150675031733708955702),(1596,106115221545129),(1597,136902151102633),(1598,1540294300586926105),(1599,7626800101776549144912080545464376),(1600,6715403041492127555638),(1601,1094498966211616915),(1602,1099011914909573335),(1603,842273747042017427),(1604,1094477526137757831),(1605,68915671629080378624761991),(1606,9335169527059689398427),(1607,8154424767462272884882),(1608,136899332292742),(1609,842270998262898835),(1610,102816619511955),(1611,76473708765688922161709233),(1612,120410617364555),(1613,968375087236792467),(1614,69823878640316744065187990),(1615,4929066279031579845472555744329754),(1616,76171514204273958687506601),(1617,106114684625049),(1618,11437499272096421175318),(1619,117657945497624),(1620,121506236194840),(1621,119856968753176),(1622,113259898986520),(1623,126456924520550),(1624,1053941280395296874),(1625,102816082665619),(1626,9298240005716868702286),(1627,76171292622637906039029932),(1628,927840490828922958),(1629,8486430115490425069607),(1630,238051448545327),(1631,233653402034223),(1632,119857236893723),(1633,1288149350665142331),(1634,139104932995265),(1635,579421830598534488294473220143),(1636,1139547611231748280),(1637,599233709661055685143284015162),(1638,8486484121854260568154),(1639,117657945169943),(1640,9150512902143969075257),(1641,8633913996085943459883),(1642,837755298705260571),(1643,963872585039691799),(1644,117659959230487),(1645,58829979476015),(1646,1035926881885814886),(1647,69520097501235421798391855),(1648,810742502202245148),(1649,8486331036854822174771),(1650,576519582484226095),(1651,9150620988537844391975),(1652,8929278036666497851439),(1653,8966144560948835467414),(1654,8590581786),(1655,233104854622302),(1656,10551960980966120595481),(1657,1139544311555645621),(1658,1094503914618151085),(1659,8486204883282321530908),(1660,68915671629080378624622727),(1661,11142887389289425362991),(1662,136355549028417),(1663,109412398870107956040917039),(1664,66526762246199),(1665,1094477526070567051),(1666,2351385),(1668,1080962878159519856),(1669,1914089222441812010),(1670,132505513279574),(1671,72539681625894415052931112),(1672,1139531664957284528),(1673,8966135553199758000274),(1674,963872585308356635),(1675,247607957310063223079140941863),(1676,9335174031211085889705),(1677,16979828889),(1678,4125806661722910743014263376384913609589063714),(1679,129206979223647),(1680,13872496542763753201720),(1681,117659489140822),(1682,11437823592292419944470),(1683,1121529913448792245),(1684,14698422429),(1685,202868284858462),(1686,12953452701),(1687,7505115550093248009750285254524978),(1688,1139543762806513837),(1689,1026919682966642856),(1690,1288149352678916190),(1691,127007955009614),(1692,626472622208496620505090416814),(1693,10588913034053053702173),(1694,1360182752158924859),(1695,783696711088062523),(1696,8633945489401927565418),(1697,7626800101776696917023053826572344),(1698,11142887376095554420783),(1699,8855491099955487432747),(1700,157235464855581),(1701,138554572914812),(1702,981883686357368922),(1703,576512433309589526),(1704,626471110755889531862092464284),(1705,8855473044873370263623),(1706,1288161449454551152),(1707,8412557569709867106472),(1708,9334894775044746346664),(1709,9298194954323808452695),(1710,10551960996359551819801),(1711,927827291252834331),(1712,1288168042363060315),(1713,623996742129682639735615111224),(1714,56630687948825),(1715,623996742166850855707648311464),(1716,8965959893569615552647),(1717,5111781311830473302099378235170990),(1718,69521167673662056447795350),(1719,623995230455957841328267952296),(1720,1135026965348057115),(1721,601707171519056836361146785948),(1722,76171292807289889076207766),(1723,76171477310785256680046648),(1724,9298212957725321977899),(1725,41875732786451682312077987517155360936),(1726,343045836833112708385837381819172000170078),(1727,9187568552321285021865),(1728,1085497268139204781),(1729,1139543212446720173),(1730,569521333595312034896233693334),(1731,130873009199320292984840239),(1732,9335174031210079535255),(1733,106115221495975),(1734,8486371569801828384942),(1735,1139547061408727220),(1736,5132051341127000919071551087108270),(1737,5132063721131782936247063463493782),(1738,76471679376112044857458838),(1739,134156727894211),(1740,4612167936026263920666),(1741,594267439663541774738837168175),(1742,1080994214576505000),(1743,981886983817609243),(1744,931007081019916751981895352376),(1745,10552618576337483726942),(1746,38690238436166247341867100),(1747,2170465435547780508135207559438354),(1748,579412160077772626948327718959),(1749,940906973449409311594649436220),(1750,7342811698354348181614135569932316),(1751,623996742166805818611863011478),(1752,43433863725078),(1753,175929444278328),(1754,1067478468093370536),(1755,76171514204269011489185972),(1756,1026923531458674856),(1757,1080970025723404462),(1758,1053939631262097546),(1759,106115154485408),(1760,9297861642867312123931),(1761,5111781311526360184714161273159736),(1762,5111781307897664034773888895008824),(1763,1288168046524072060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28843e784830a21 0x20e433082a5042e 0x1b4a241cbf7153a 0x1d940428a3f1816) (w 0x2fdc24186ad0f96 0x36c42d88eb07d6 0x358a06dcbf713fa 0xa9c0d78217046e)) (q (w 0x2fdc1f5c88d054a 0x57c6db40db81b6 0x79406d4483824e 0xb3c3ea40db97ee) (w 0x27f61c28b410def 0x341e42d88eb1985 0x9b26b1cbf70549 0x325c2478db518d2))) (q (q (w 0xeba6e4c8b71722 0x6cc57f83e90a02 0x8f415384050326 0x36c5fb8dbf1ac6) (w 0x356454683ba8a03 0xfc46a68ce1068a 0x2abc20283c907be 0x1bc46df888d1246)) (q (w 0x36fc2808923111a 0x2fdc0f28bf701b6 0x14065fb8a0081b7 0x75442b818b196d) (w 0x129c3f18d6e951b 0x22cc22188671962 0x34241dd8cef108a 0x85c06d870f186a)))) (q (q (q (w 0xce44524d63846e 0x35be27484e70892 0x1b843b185110466 0x1d9c3b4875b0ea2) (w 0x20e433086430d2a 0x373623e8c0c9b97 0x21cc43884191761 0x2112438c47d19fe)) (q (w 0x1e5c3f285111ade 0x339440388090dfa 0x200a5d8c8390cc2 0x150c6e58bb1197a) (w 0x21142218c229763 0xcd46874cbd984a 0x20ec22384e909ce 0x203c3fd87b7108a))) (q (q (w 0x129c2548cbd101a 0x2a346b181831762 0xa9c1528217047e 0x2a3606d850117ee) (w 0xa9c11b81af1b51 0x127c6b38bb1854a 0x2fdc0c98501151a 0x35ac62a4a8d81b6)) (q (w 0x4741eb85e0997b 0x62c6ac4d639482 0x359e6df8857054e 0x136c10b883b0ecd) (w 0x14046b382a7075e 0x2fdc54682a501b6 0x3c009861c9adf 0x20ec403461d8012))))) (q (q (q (q (w 0xa9410b8d6f19ca 0x2fdc15383af09b6 0x20dc3d94d6f951a 0x2e826d4c7b70f76) (w 0x20e43308da90a22 0x64c0d98b2b09b6 0x2fdc15282a7042e 0x2a346b784a70952)) (q (w 0x2aa446645018a02 0x344a554c4270592 0x2aa405080131162 0x1404491888d16ca) (w 0x36c5fb8a8d1b7e 0xa8c0d5801c81b7 0x72280c23d01b6 0x20bc41b4a8d895e))) (q (q (w 0x2dc07c482f981a 0x25ee204897a81f3 0x13745d0c47d105d 0x1c9c397872517ef) (w 0x35be39587290e5a 0x5ec06b80650419 0x36a6136826f033a 0x9b2001c0030b59)) (q (w 0x6a46be85ad833e 0x21146e28c2c9afb 0xa8c10b8da1185b 0x140441c86611afa) (w 0x42454e80db1ade 0x1d8c5fb875e8a03 0x2a763b087690eca 0x1ac45fbc0b5142d)))) (q (q (q (w 0x3034423847d1872 0x20041428b749adf 0x35bc5dd88089afb 0x7cc6be8c0d108e) (w 0x1aac5c08a1683e7 0x23ac0f98bbb8f92 0x216c32186610cde 0x353a0f9ca9d1072)) (q (w 0x1abc3b386d5010a 0x41c28081f30f9a 0x12ac00e41f38212 0x1ca20f9c0db03e6) (w 0x36c0f984af14de 0x1aac6ae86d083e7 0x29be252801c8a03 0x7ce0f98a9d81b6))) (q (q (w 0x370a6a7cd5b0f9d 0x6a40d58217046e 0x7cc06d801d054a 0x30b66168d769ab7) (w 0x7ce0f98d5b054d 0x356e3718c730c05 0x75400e84171896 0x1a9c6ae86cc9adf)) (q (w 0x1d8a6bec7c50ebe 0x1b52280c7c90a02 0x1f3435787671aba 0x370e11986949b43) (w 0x20e433086430465 0x8cc4d2868a8467 0x20e433086431b86 0x206440b885b11d6)))))) (q (q (q (q (q (w 0x8ce33f86290886 0x1b5c3588d5d0ed1 0x8cc6d048178f9e 0x41c6be8501102e) (w 0x36c6b7885b11d6 0x74257810903e6 0x30cc15341f381b6 0x14061b5835e8467)) (q (w 0x85c44482950465 0x8ce06d801d054a 0x8cc1528c37054d 0x8ce0f980db003a) (w 0x8dc11e88e30c39 0x8cc3f582a5042e 0x12bc0f980db003a 0x29b20f9c0db003a))) (q (q (w 0x75462584a5189a 0x7ca119c49f0c42 0xa8457e41f3953a 0x205e10b8c2c8c3b) (w 0x2cbc20286630fb9 0x1e9436a885b11d6 0x18744cd88170fe6 0x7ac0c2481983e6)) (q (w 0x14b428781530072 0x20ac219846508ce 0x191c40d863111d2 0x137425b86430c8a) (w 0x1c9c221847d0812 0x1cb439787250e56 0xb2a0c2c7290e42 0x30b43f987a50dfe)))) (q (q (q (w 0xa9410b8391072e 0x7cc30e81851032 0x17b417e461d84ae 0xce40b7813f0abe) (w 0x66407e8b2f0c1e 0x26e445988eb032e 0x2934340885b066e 0x201c08384090daa)) (q (w 0x1e8c40a880d0ffe 0x266c40b88110e12 0xce600e861d054e 0x361428784430fc5) (w 0x2adc6848c3518b2 0x3f407f80af00f6 0x20e442d866111d6 0x266c10b8237047a))) (q (q (w 0xce42548a0f0672 0x188462286e28673 0x32f415145ed83aa 0x7542f68cf5196e) (w 0x102432743398672 0x12c4612461d89ba 0x32c46e68d088c8b 0x9aa323c1ab063a)) (q (w 0x83c03d819d1622 0x190c32381c90422 0x193e1518bfd1072 0x102421981330c35) (w 0x203c40488010b7a 0x16f633f86291026 0x31a41088b3b04d5 0x58c15187f30356))))) (q (q (q (q (w 0x201c204847d08ce 0x193c408880d0ffe 0x26e419c8bfd0b7a 0x6a4323426b949a) (w 0x186e40b826a8b7b 0x3fc02b80810aad 0xe40b9859b01fa 0x11f40c1860f08ce)) (q (w 0x1abc4038c350812 0x1e8c40a880d0ffe 0x8f430d88110e12 0x213c4dc826b046e) (w 0x64c12b8543149a 0x7546ad41738672 0x12ac31081731896 0x5ce0f9839b0672))) (q (q (w 0x9ae5ff81571831 0x23b46848d2b0b79 0xce60d481ab0326 0x2b0a26fc4df05ad) (w 0xce40e58af30342 0x2bcc108455782e6 0x20222abcafd0aae 0x1914406459b8812)) (q (w 0x155e1518afd0aae 0x30dc1e045bd902e 0x186e2ab81730b7a 0xc541b484e51149) (w 0xc561428a410a5a 0x111418a8d2d0da9 0x11f43f887a30e12 0x20e433781830812)))) (q (q (q (w 0x1eea18accef1366 0xc5421883290962 0x102441f89b308ca 0xf0461a8cef08fa) (w 0x20343ff8767100e 0x186c2de8811102a 0x5cc2ab8237047a 0x84413087de862b)) (q (w 0x188419c81cd16a2 0x150c42782a30ed2 0x84413087d68783 0x188419c81cd16a2) (w 0x41c36744458ec2 0x373422282a28aaf 0x190c4cd801d0782 0x7cc2a18839109e))) (q (q (w 0x138a1e0c31502e6 0x11160b688710506 0x2d4410882610fa9 0x111400e831d039a) (w 0xa8c42786f9097e 0x20e44a889b30cde 0x1d7c3fc8cef0a86 0x18840f983c11002)) (q (w 0x321218ec31502e6 0x14b43ea83c189b6 0x11161428a4107a6 0x2d4410882610fb1) (w 0x1d8c3108339039a 0xa9408386d084c3 0x98400e8d87050a 0x150c4278803101e))))))) (q (q (q (q (q (q (w 0x7cc18e82a30ec6 0x1fe2130c31502e6 0x74444875f19ca 0x8dc10b81730672) (w 0x85c444431d84c2 0x34b4366433984c2 0x11f441c866f088a 0xce4400875f0ff2)) (q (w 0xc540b9862103e6 0x12c4437431d863a 0x1f6219ccc8506ae 0x236459481b5169e) (w 0x11842844445850a 0xce43ec83d30172 0x203c14284450e52 0x19bc2a1856b1006))) (q (q (w 0xce652689091072 0x41c15381a91a79 0x150c2d483390da2 0xc7440187631a12) (w 0x7cc1308237047a 0x98618a81730c42 0x290429683c118dd 0x236a18ec6d5050a)) (q (w 0x744c88cff085a 0x41c15381a9096e 0x294411b823d186a 0x25444d9866f063a) (w 0x1d9c0f98cef1072 0x2054406880708fa 0x188418a82610ffe 0x140c135426182e6)))) (q (q (q (w 0xc565c08bb484d7 0xc7613084ab15f9 0xce610b88890ebd 0x139c27485211ac5) (w 0x19bc422883b0892 0x1b3466e81831072 0x222437c87930fc2 0x98c55886108783)) (q (w 0x189a222c83d112a 0x138e1ab846193c2 0x8dc10b83c10671 0xc760b9831d047a) (w 0x1edc2a1884f0629 0x5cc13084a9063a 0xc7613084a91a96 0x294219cc127143d))) (q (q (w 0x189a1e0c31d102e 0x22243f185218dfe 0x41c0f98217057a 0x1ec0578cea8b7b) (w 0x213c4f48d55176a 0x16f43f587b70a86 0x7cc254831d15fa 0x5cc13083c10956)) (q (w 0x9842548ba282e7 0x214c00e417382e6 0x2dfa130c173095e 0x150c42780fd066e) (w 0xf0605a8cec863b 0x9840b984ad0639 0x52611e8148863b 0x98418e8b810b0d))))) (q (q (q (q (w 0x319c681812084c3 0x35ac04c80970dc6 0x12bc6ba8c4d188a 0xefa090c4a703aa) (w 0xa14503431d86ae 0x2ba44e586ec8b0f 0x33c06580f306c6 0x63c0c58c8701d6)) (q (w 0x8f411b8ae50366 0x12b408382a5054e 0x9840b981f30242 0x97c22485b681d7) (w 0x3f4287816b02ca 0x20403e8867032e 0x213c3308651042e 0x29344cd894b0b52))) (q (q (w 0x3ce26e85431072 0x1aa2090c10704c1 0x1e5c3f2880501e6 0x745bc8ce50dfa) (w 0x2024672876881e7 0x10a42568d7701e6 0xa9411f8217003a 0x129c0b980eb0242)) (q (w 0xaf429040eb82e6 0xa9c11e81b3025a 0x48407581f3054a 0x3ae0b984af04c2) (w 0x3ac0b984ad1745 0x9c46da84bc81d7 0x2bc5d58a210fde 0x8dc11e82a101fa)))) (q (q (q (w 0x216c4758afd042e 0x13840e140f381d6 0x16bc19e84c91612 0x2bc059855d13da) (w 0x252c07e80570102 0x204c3588dc70812 0x1e9c40488010dae 0x23ac32880f30e1a)) (q (w 0x7dc084885b149a 0x41c075849f04ae 0x48603d89e881e7 0x3ce07580f307d5) (w 0x1b4c3b289551009 0x2bf410b8a2102e7 0x41c00e85430ad6 0x1da44d286d684bf))) (q (q (w 0x216c475810704be 0xfac07980eb093e 0x13940e140f381d6 0xcf420484c91612) (w 0x127c2d789ed100e 0x2d405987dd0aba 0x2cbc03e8081015e 0x23ac328894b01fa)) (q (w 0x1b54357885b149a 0x3ac0fb81070212 0x20640a87a30e12 0x22344918dbf1869) (w 0x3cc3ff88110102 0x20607584a101d6 0x3ce3ac8b2f0d75 0xd5c6b98533150d)))))) (q (q (q (q (q (w 0x127c3108ad10387 0x204075823303e6 0x22345d841f3820e 0x8cc00e81f304bf) (w 0x12840758081093e 0x20607584a501d6 0x21d2075c23d0671 0x325c151847b042e)) (q (w 0x1ca42218c451722 0x20406d8a690e5a 0x364a0f9c0db0e4a 0x36d41368209191a) (w 0x325c09282a30932 0x31144e08b3f1722 0x2bcc6ca4233916e 0x7cc1198aff0542))) (q (q (w 0x8f46ac42618102 0x2bfc13082a3182e 0x7ce04081f30466 0x36fc152823d1b91) (w 0x7ce04081f3054e 0x2864074c2b701d1 0x11c25486210302 0x75442b8d9104de)) (q (w 0x2cf20f9c08103e6 0x312427f8d59046e 0x11c074818084c3 0x215c310826f09b2) (w 0x7cc130849f03aa 0x67c4a640e98102 0x2c5c29e41f3992e 0x2db41ef8a2f04c3)))) (q (q (q (w 0x1944df81071b52 0x9bc63984fb041a 0x6ac64b83af18d2 0x3a445b82a10352) (w 0xf7c1b743398102 0x10c258810701ae 0x27046da8cb318ba 0x305c11e8b911ab2)) (q (w 0x20445b83390546 0x3234012433981d2 0x36d41368c5d0412 0x305c11e8b911382) (w 0x22dc25881f30546 0x36fc64b41f38956 0x12ac0f98339054e 0x35620f9c08101d2))) (q (q (w 0x227c0d1817514ee 0x12ac0ea88570c42 0x20407484a503e6 0x7ce150826a81d3) (w 0x10141ef83f11a69 0x2040f9885b11d6 0x100c29d41f381d2 0x7cc0408c171352)) (q (w 0xefa0f9c1f3054e 0xf7c6b9426b8716 0xfae55e8a6c8673 0x4b4224c3971155) (w 0x133c5e4853b056e 0x2bc1f18cc089c3 0x133413388fd072e 0xf8e21381b50412))))) (q (q (q (q (w 0x5b41f18b4f1985 0x15ac4158c7f1a86 0x216c2a1867f11d6 0xf8e26d82170c42) (w 0xc9219cc3570671 0x23ec1978499009a 0x279c1c789d91156 0x133405088fd072e)) (q (w 0x136213820903ae 0x2bf408383e309c1 0x3a400e80db0c42 0xce2197c08103e6) (w 0x2eb21f1c3df08da 0x41c1f1c3e31a0e 0x7406d832f0952 0xcbe04081f301d2))) (q (q (w 0x13426c82b71235 0xa9411e84e1084e 0x7406d86210966 0x2041978dbf03e6) (w 0x741f180da88db 0x14861f8840487c7 0xcbc23684a907c6 0x7ce04080e903e6)) (q (w 0x14f4197c47b105d 0x3e45a043e389b6 0x136c5fe8bc881f3 0x30944448847042e) (w 0x7cc25584b11846 0x41c6d1446d8102 0x36fc4718d088b5f 0xc52075c0eb0b5e)))) (q (q (q (w 0x2fd468445af820e 0x12c43db85af11c6 0x216c47580eb10fe 0x7cc255862108da) (w 0x26ba075c0e90102 0x7ce00e80db15e6 0x1fe2236c10715a1 0xce423645b790ce)) (q (w 0x127c310810703e6 0x74075808101b6 0x7424f825f01d2 0x3ac25280eb01d2) (w 0x325c11e8d6681d3 0x3ae6df82a7054a 0x1a4438f808501f1 0x1c7469c872b0d6e))) (q (q (w 0x129c6a8823301b6 0x424083808101d2 0x1ed41e086ce81b7 0x12b45d681f39a7e) (w 0x36c08380e9094e 0x97e1ef83be81b7 0x10ec024811b071d 0xf7c19c83c3077e)) (q (w 0x14840f9411b86ae 0x36c07584ad175a 0x12bc04080e9094e 0x36e07484a101d2) (w 0x9b2074c1d31935 0x275a0f9c20f033a 0x31a40f943c182ea 0x326a236c1ab03e7)))))))) (q (q (q (q (q (q (q (w 0x21435545bd83ae 0x1916118882c8c37 0x1b8c30181a31479 0x75420b8ba91896) (w 0x210c4fd4647857a 0x1bc561464f83aa 0x210c58746f9842a 0x9bc0e981168dfb)) (q (w 0x74c139472184e2 0xf9c1e1427382fa 0x1c9e16787b88e4b 0x29223f0c36b06c5) (w 0x1bf240bc9e91abe 0xd1431146fd83a6 0xe1439387fc8c47 0x1f845a547279682))) (q (q (w 0x16de2db875e8fc3 0x20660eb8a6109b1 0x2daa421c8670fad 0x1c82429c04b001a) (w 0x214c138486f8e32 0x2022429c9cd0e42 0x20044098d791386 0x22560378a7890e3)) (q (w 0x1dba452ca6116b1 0x1ac64148d9972e 0x23b62048c3a91b7 0xd242ed48fb8ede) (w 0xfe40de86188bb7 0x255625688bc837b 0xef44f5499b8732 0x12a431084d9042a)))) (q (q (q (w 0x15044b849a59336 0x26be1ff80f492e3 0x23024e0cc131a52 0xa419949c38622) (w 0x28644d283bd0042 0x22f4254862103aa 0x22f4454899b1382 0x24cc1cc800b125a)) (q (w 0xffc3e3499b8732 0x27062c983c4934b 0x1d5c3e4899d0d89 0x22ec4cec3ff1a2a) (w 0x27b61e483df07c2 0x22f4496800b1382 0x266c25484a3134a 0x281e45e84b11256))) (q (q (w 0x24b445e8abf1151 0xe644cd800b140e 0x10043d648a99266 0xe64454499b87f6) (w 0xf8e1f1853a9153 0x190c4b789c51819 0x177c19888330f9e 0x1b1405a87c9134a)) (q (w 0x34a41ff87c50eae 0x22a44a284a3095a 0x22f44d784a91256 0x14822efc8bd0962) (w 0x34a46a84521820e 0x12b425888a90bda 0x36324b7c5df117a 0x143c5bb8217036a))))) (q (q (q (q (w 0x110c34386670caa 0x1f143e587c908fa 0x34e41ff88bb1872 0x150425884ad12de) (w 0x128c4d288a9128a 0xeaa4b7c8bd0bbe 0xef420282dd0156 0x286455f86850772)) (q (w 0x22f44548c8903aa 0x2dbc41640ab8bbe 0x3245a382dd946e 0x24b445e88a9128a) (w 0xb743e449af8016 0x2ac5a383ff0f8a 0x22a44a2892d0016 0x25bc06488bd0946))) (q (q (w 0x312c64440ab8c42 0x22f425680aa85bb 0x1f144d787c88157 0x27ec4b784a307fe) (w 0x2ac2ef80230042 0x12a445e84ad117a 0x98428240ab917a 0xe441cb86270ac6)) (q (w 0xd5c5a88c85128e 0x177e05588a90016 0xb9e17f82e70665 0xb845ab84b10596) (w 0x2640058007072e 0x25be1ef88cd0156 0x1eda4d7c00b0c4d 0x250c20087b3105e)))) (q (q (q (w 0x14f423d8a1509b6 0x177c45483df12de 0x1a1c333482f8c42 0x110c41b847d0d0f) (w 0x1f9c3f587f718ae 0x25be31387f30fc6 0x22a4005800705ce 0x26417086210bbe)) (q (w 0x1ec2173c4b10156 0x2e843de49c58802 0x10043da87b713a6 0x281e20087b293a7) (w 0x281c45489d31285 0x177c41782e713a7 0x8cc08542e78c42 0x32345c6482f8962))) (q (q (w 0xf14067882f0966 0x2c5c18f839b080a 0xf7c46689af0a7a 0x18842ef80ab1152) (w 0x117c264482f85ce 0x21dc43a81971026 0x19a42d484430a82 0x283e4cf86610cf6)) (q (w 0x283c40285551011 0x283e4cf86610cf6 0x150463689f31a5d 0x6162a0818493e7) (w 0x283c3fe89dd1001 0x2c1a4eec54113e6 0x3dc307816f00fa 0x16a442789b3032e)))))) (q (q (q (q (q (w 0x102426486590caa 0x203440388110d5e 0x1c243d187ff102a 0x85c0da818513ba) (w 0x27ac0578c1d042a 0xf7417f83c50666 0x64005896f0622 0x18842ef83ad1152)) (q (w 0xc9c41782e704ae 0xb844f3833d0736 0xb8625880ab0132 0x274a173c4010f6d) (w 0x18842ef882f05c2 0xef61de833285c3 0x1944438855502e5 0x16840da88991372))) (q (q (w 0x12f415081990422 0x304c1e282ef063e 0x1a242028943020e 0x128c4e289af07ba) (w 0x51c5d5813305c2 0x2b0c1a7833d1152 0x1c04c86210bbe 0x8c44ac41738156)) (q (w 0x32b44a181730192 0x4cc17084a30736 0x1c31085df1586 0x24c405588a90132) (w 0x36120b9c2e10946 0xa8411e8be3092e 0x2d8c67c434f857e 0xd3e04c8c45069e)))) (q (q (q (w 0x1ef4361828b0c39 0x33c20087b50f72 0x12f423d831f078a 0x72412a816102ba) (w 0x150410a8213036a 0x250c06483dd0d12 0x63c06780f08c3b 0x125c03c84bd0216)) (q (w 0x1c1088c8b0392 0x2e920c7c2c50132 0x63c4e882550302 0xd3c30e81471756) (w 0x177c454800502e6 0x10141cd8a070c42 0x2ac04c89af07ba 0x129417084a3138a))) (q (q (w 0x116c109417385c2 0xd5c027843f0942 0x5cc0a78ae905c6 0x26ba0b9c0ab0132) (w 0x63e1ab89e1128e 0x27140bf830708f1 0x1bfa0bfc12d084a 0x20d40cc42e1820e)) (q (w 0x32b417080c90462 0x24c4099839b0886 0x2b0c50382e71286 0x26bc5bd8c130952) (w 0x1c002854102fe 0x5cc0c784151152 0x27120bfc0ab0132 0x2c121a7c9af0952))))) (q (q (q (q (w 0x322c13484158922 0x116e16380990422 0x21d20bcc1790829 0x9a410b8b0508f6) (w 0x10562a082150426 0x2e940b18bef0a29 0x51c22d8d85042e 0x110c0bc84150266)) (q (w 0x281c17389431262 0xb1c5bd83030952 0x22a42a0817f069e 0x2ac04c8173031e) (w 0x25c2055c1730956 0x127c05541799272 0x2ae0b984a702e6 0x330419841739266))) (q (q (w 0x1f5c3ac86c70fbe 0x1f520bfc3fb0fb2 0x13840bf418f87f6 0x188410a865f05c2) (w 0x279c055818f1152 0x2644d782bf085e 0xfec3ef42c782e6 0x167c29e817e8663)) (q (w 0xb1c4f582e1063e 0x10bc4f380ab031e 0x5cc04c89af057e 0x1f6432286a0858f) (w 0x24fc16380c907f6 0xe6c055818f1152 0x952163c4b102e6 0x51c2028b87020e)))) (q (q (q (w 0x27ec44f826f1156 0xb1c64481d505ba 0xe6c1cb86211152 0x2c00389e706c6) (w 0x264055899b16ae 0xfec3e9417382e6 0x5ce0558173058f 0x1f643eb88770fbd)) (q (w 0xd3e254899a85c3 0x266a0b9c1730156 0x5cc05584158946 0x116e256899a82e7) (w 0x1012055c1730156 0x24dc1d38563014e 0x2064055809d125a 0x5a053c6210962))) (q (q (w 0x15042f588a10a56 0x10c174833282e7 0x27b4174c309078a 0x193c40c85c10232) (w 0x12c449b80ab1256 0x22f40538621134a 0xb2a053c8bd0952 0x2a1c45f839d873a)) (q (w 0xf7c1ee83db07c2 0x82445389e5077e 0x13644b289470156 0x24d2248c3571432) (w 0x23f44ec811907ba 0x25944a380ab0922 0x1bb2248c35709b2 0x27d431344e18802))))))) (q (q (q (q (q (q (w 0x70a2cfc357128e 0xce41ee83db073a 0x167c02480cd077e 0x286424884e10022) (w 0xd5c4a380ab12ca 0xce620087bc8387 0x70c15c84610c41 0x29e0538357128e)) (q (w 0x1f621cec3fb0de9 0xcbc19243db87f6 0x133c19984db007a 0xe3431386410602) (w 0x251a01ec011119a 0x280a197c6270c82 0x1f5c38f87591982 0xfb4197449187f6))) (q (q (w 0x18846c4893f007a 0x444cd818f0952 0xf6c0558097073a 0x2a1a01ec0a71266) (w 0xcbe1cc83910c82 0xfec3ac8cc102f1 0x167e1a7862082f3 0xfec24889990eb1)) (q (w 0x5e40644491820e 0x24cc01e832e82f3 0xf6053859f014e 0x299a197c6450191) (w 0xfbc0bf45df858e 0xcc44368491080a 0x13342ef832f02ff 0x32ac258864f0b82)))) (q (q (q (w 0xb2c1cc839b127e 0xb1c1cb88fd06a2 0x24cc01e818f07b6 0x322197c0ab014e) (w 0x85c026882d047a 0xe440e685050426 0x198440d89410266 0xe3c16684db106e)) (q (w 0x13642678399127e 0x63c1ed84a9065e 0x167c0538933007a 0xfec170403d814e) (w 0x29c01e899a809b 0x29e4a987ca807b 0x22ec1ff87c50f92 0xf1c1e182ef07be))) (q (q (w 0x2744a2806500d2 0x24b449b8a3713e2 0x73649988bd168e 0x2672170c3ff110d) (w 0x22ec1f083c910a6 0x19403483c307be 0xf44d2893305c2 0x22f4258892b0156)) (q (w 0xcbe1ff87c480cb 0x1f22282c47d0c91 0x8c4282459f87fe 0x27b41e145058192) (w 0x170453086fd00d6 0x269449980ab1256 0xb8403288bd0962 0x19645e84a90156))))) (q (q (q (q (w 0xb8600680d316d5 0x2ac25881cd16b1 0x22f418482e1001a 0x19601e893300ca) (w 0xf1a0e6c4b116b1 0x1944d2461d96d2 0x363a032c8bd0952 0x2ac1ef88c30246)) (q (w 0x19560328399007a 0x2a8c5a582ff13b1 0x233432a809706b2 0x195603280ab07be) (w 0xf42588dbb1b1d 0x1944cd83971156 0x192232cc2c7002a 0x14f4655847b0462))) (q (q (w 0xe5c455818f0736 0x192649f82c7002a 0xe5c00a835313b1 0x196432480c886a7) (w 0xe741cc806507b6 0x192603280ab0caa 0x150433a882b0a19 0xbbc4a946558886)) (q (w 0x5cc1e48bfb04d6 0x22841be84dd0caa 0x5e05580170bd6 0x173400b83990c01) (w 0x19401e80ab0bc6 0x254c3f940178c92 0x1fac3f787e70fee 0xbbc17f83530fc6)))) (q (q (q (w 0x2a8c1ee896e82e7 0xd645a5839902e6 0x2ac00b8015012e 0x5e3248065007a) (w 0x2ac37e84910a09 0xe6c65584b1031e 0xcc44cd8097080a 0x1f5a0b9c3db00ca)) (q (w 0x5fc0bc450587f6 0x12c42e086fd036a 0x14140b983ef031e 0x2ac4cd82c706a6) (w 0xe743248065012e 0x24fa0b9c0170156 0x19400b81730732 0x5ce25484e0802f))) (q (q (w 0x25c1ac84a91695 0x5c03280ab02e6 0x73200bc017069e 0x5ce13583c501a6) (w 0xf7c00680ab0612 0xe2c130862682f3 0xdba0bfc3df119a 0xf7c29e849b0256)) (q (w 0x5c008817e839b 0x305c085426b80ca 0x1be40a281a1001e 0xf7c20280ab114a) (w 0xf141cd80d3019a 0x73429e83050932 0x9ac5a583df119a 0xf400b81790156)))))) (q (q (q (q (q (w 0x5e6032839900ca 0x19401e80ab02e5 0x5ce00b8309001a 0x19400b80110c4d) (w 0x9ae32a8ae0839b 0x1f9c3fb8c570fe6 0xd4e3f187eb0fde 0xe641e4803d039a)) (q (w 0x1940b983dd02f2 0x189c18283be82e7 0x1ee20e6c0110716 0x10043da436f8802) (w 0x5c0e680648717 0x25ea2e6c173138a 0x178e1cc894309ba 0x2ac2e68b4b067a))) (q (q (w 0x5e419c82e700ca 0x281c1c5803d06de 0x1374135417982e6 0x5c008866284d7) (w 0x5cc0328179138a 0x12ac0e688a482e7 0xc2c0558aed077e 0x5cc254803d138a)) (q (w 0x27143318065002e 0x4403281730952 0x26a42ef4173802e 0x324083810b1b76) (w 0xe5c65584050c8a 0x5c008803d0736 0x266c25883db031e 0x22ac0b9893f00ca)))) (q (q (q (w 0xe5c16380170022 0x9c20bcc06502e6 0xa8a022c043008a 0x13410b82131496) (w 0x12440228333071a 0x12c420286450192 0xe6c3138cab0602 0x5c00880650156)) (q (w 0xb1c1ed899b031e 0x5cc0bc8331127e 0x1161fd87da802f 0x5c19883c904d5) (w 0xf6c0c7893f02f2 0x5cc282803d008a 0x266c25480650732 0x541ce401782e6))) (q (q (w 0x4ac32d403d8022 0x13454d849a809b 0x1965a383df0a7a 0x5ce162831f15b9) (w 0x22f40bcc4a3002d 0xc2e04b8b4c8603 0xe3618280d30789 0x27140e6862716b2)) (q (w 0x2ac18584e10022 0x5c5b281c3094a 0x198c18081791336 0xc2c2708011138a) (w 0x2ac0bc83011336 0x22f40bcc4ad002f 0x73645a8db28387 0x36ba180c2b50b25))))) (q (q (q (q (w 0x34403585bd0236 0xefc02484e1012e 0x5c05583570786 0x138208dc1790386) (w 0xc7c0a48aa3001e 0x14f40268dbb0466 0x5c25384af0156 0x27140e188c30c4e)) (q (w 0x1014083811b02f2 0x1b0c6cc87548467 0xce41c5840116fe 0x13841ac89b0873b) (w 0x8cc1ce4491871a 0x12bc49884a7020e 0x189c2488405002e 0x70c0bc89c51186))) (q (q (w 0x227408d42338156 0x13741b7886706ae 0x144426d8a150672 0x173c2e988331056) (w 0x8cc0648231053e 0x2ac2a0839b195a 0x24c44a183ad0386 0x5c253838b095e)) (q (w 0x54270411b82f2 0x10043aa42338022 0x2ac11986628b27 0x46c0bc89c50386) (w 0x5e44cd81c30732 0x2ac25080168157 0x5c2008738802f 0x46e00582328157)))) (q (q (q (w 0xb8c2208133087d 0xe7424884b70332 0x24c454b80c9020e 0x175c2d48951095e) (w 0x11f428886690cce 0x189c2a0833909ba 0x32b411489c50236 0x2ac4a188bd0736)) (q (w 0x1a3a0bcc2e70716 0x70e055816d0106 0x604119cc8d04d9 0x24c40e18593071a) (w 0x2c5c1e280af095e 0x5e4026853d063e 0xdbc1c5804f0942 0x271408d8627080a))) (q (q (w 0x250c1cd8cad0452 0x129c05588bd0732 0x10744bc893082f3 0x64232846b094a) (w 0x164c1df849105de 0x6fc0e0833d055e 0x2ccc5bb8b5b0372 0x198440d86310cf6)) (q (w 0x1a2419c84dd0a22 0x271408d86270a82 0x250c1cd8cad0452 0x102405588bd0732) (w 0x6e6503836f0716 0xca41b287af05ad 0xdf413585e312a6 0x271408d86270622))))))))) (q (q (q (q (q (q (q (q (w 0x206c2198a73003e 0x32b4114899f0cc2 0x110c05588bd0736 0x70e1b7838b0812) (w 0x2d6c195841f09bd 0x2f7c23d833d08ca 0x70c19c817f0a7a 0x29cc21982cd003e)) (q (w 0x198440d86310cf6 0x6e41738443133e 0xdf41b7838b0812 0x271408d86270622) (w 0x250c1cd8cad0452 0x281c05588bd0732 0x20c101417f82f2 0x16ec2558931027a))) (q (q (w 0x127c173899f0cd2 0x8a40bc8a0702fe 0x250c055839b195a 0x3220bcc8bd0732) (w 0xad44ca417f8212 0x70e4d586a68373 0x20c2135c0830d51 0xbfc4b742d78106)) (q (w 0x30345ba432b895a 0x17544c888e912a2 0x9ec4c5887d0ba2 0x26344ad436f84ae) (w 0xdbc3a688010e5e 0x324192898308f6 0x95c06a810701ce 0x101405780170a82)))) (q (q (q (w 0xc96041856481cf 0x1d843b386950ec6 0xdbe00b87310ebe 0x130c114808312d1) (w 0x31b43558409027a 0x1fec401880b0e8e 0x2e843a1439d802e 0xb5a200c74518ee)) (q (w 0x1ff435384dd0452 0x9ac07b42d78a82 0x1984427867b16b6 0xb5c26e88370cd2) (w 0x1ab4192880484d7 0xe7420082d704d6 0x3da135c4ad002e 0x339c04180f78ad2))) (q (q (w 0xb5e00b874b0d5e 0x1d3440083250d61 0xb5c1ce826b1012 0x10c4b780e7030a) (w 0xe2405783330962 0x2a8c1df83c5067a 0xe6c46180170656 0x5e42518399095a)) (q (w 0x1ca4329874681cf 0x6163fd88031016 0x1d0c3fe81bf0385 0x1cb20e1c01707c6) (w 0x70c0c2426b85ae 0x2bc00b8a1509b6 0x8cc1b78712830b 0x10c0c0826b030a))))) (q (q (q (q (w 0xe2405783330962 0x6e423d83bf078a 0x39c466804d0a7a 0x128c1cd8399095a) (w 0x39e0bc84a902f2 0x61600b83ff0e75 0x12b419783ff014d 0x2514053c4a30b3e)) (q (w 0x24b45a388c313e2 0x5e407389a51176 0x29a0e1c3bf05de 0x70c1b58add05de) (w 0x2d1c46189f1128a 0x269445d892d02f2 0x347c42640a781ce 0x128c03241c382f2))) (q (q (w 0x230c4f881c3014e 0x5e4073892d168e 0x29e18482e080cb 0x39e00b83fb0e79) (w 0x20da0bcc0650829 0x110c23e84dd0d0e 0x12b4022818f07b6 0x141449f899b02f2)) (q (w 0x194198834f00ca 0x88c0bf8caa82f3 0x5e20bfc0e70452 0x5e603289330732) (w 0x10cc09e84b110d9 0x267c22186611036 0x63c20484a307b6 0x114202817f095a)))) (q (q (q (w 0x24fc28280e71336 0x2c01e404580ca 0x24cc1cc8044807b 0xe5c03f404580ca) (w 0x5e401e80450722 0x1160328933058e 0x804270807b1581 0x136c26981b500d6)) (q (w 0x18d42dd882b0a22 0x32b411485410c72 0xb9a032c0ab0736 0xbbc032860f0942) (w 0xd5c1e183bf0092 0x2a1c2038621008a 0x250c19c8a29058a 0x6e402283570716))) (q (q (w 0x1141ab83bf128e 0x3240848ca68093 0x1960c282290446 0x167a055c04912a9) (w 0x2ac19784a310ee 0x269445e840500ca 0x12602488bb128a 0xd5c02482611451)) (q (w 0xd5c1df81b9008a 0x1260248045119a 0x16fc49540ab873e 0x22f425684b1065e) (w 0x2ac2cf8065030a 0x1260248945080a 0xe6445e800505d1 0x60413640658092)))))) (q (q (q (q (q (w 0x110428e84cd0b2a 0x6642d18629086a 0x24ac09e810701aa 0x9b2055c217030a) (w 0x147423384cd02c6 0x190c25b84410856 0x6642d088331372 0x32408380d50156)) (q (w 0x4f42a082170442 0x11f465381851256 0x4f449089a50b3e 0x5c0c28cd91256) (w 0x2ac51c88ba8157 0x12b4258832f00ca 0xea455183bf0946 0x22f420289c10602))) (q (q (w 0x1141cc892d1186 0x251c23040498092 0x12402288c306ae 0x116c022c0491412) (w 0x303422f81948093 0x12c4436813d0866 0x199c2d4881b12a2 0x267c22186690cc2)) (q (w 0x128c1ed8049031e 0x32ac11485051336 0x24cc1cc893f0736 0x266c254804501ce) (w 0x27143134045808a 0x12602283dd0236 0x2c00a809b11f9 0xf2400b83530c4e)))) (q (q (q (w 0xe6402283dd07be 0x128c25684a90736 0x251c31340178092 0xe6415e404986ae) (w 0xf7c00b804900cb 0xe7c00bc04507ba 0x2ae00b89548093 0x12c4495813d10a9)) (q (w 0x11f4055832f0886 0x22ec0c28541134a 0x251445e804507be 0x12a400b80490b3e) (w 0xf744f88017117a 0x5c49b8045125a 0x21d2024c415002f 0x11f41cd8ca90452))) (q (q (w 0x39c49980450a82 0x5c49f83db0886 0x2ac22483308157 0x11402484ad031e) (w 0x24cc01e82c71336 0x266c25480170a0a 0x5c4998399002e 0xf64978746802f)) (q (w 0x1161c888cd00fd 0x12616283551451 0x2752055c02f0aa5 0x9444a740c98516) (w 0x1da2073c12f0252 0x1aec3b087630192 0xdb41bb84d48193 0x1fac3ce82ca8237))))) (q (q (q (q (w 0xadc00a8b4482f3 0x2634399417f8572 0x152c2a2880e830b 0x1ef41fc87de831f) (w 0x37043ef41b99012 0x8ce6d587d68387 0x1e0c23e85471505 0x1af43b9877b0ede)) (q (w 0x2032128c0170efa 0x252a135c5450a8e 0x30c1d942c7802e 0xb5e4118a1b002e) (w 0x1422170c01710b5 0x2c4c0b68545050a 0x1ed43de87bb0d86 0xa1444b42e7802e))) (q (q (w 0x2112174c0170172 0x1b5434586b90452 0xbd41744325802e 0x1b1c23e8a5e85d3) (w 0xcae00b826b0fb2 0x11a41fc825d13a9 0x20e44d986170cde 0x11f42a38cef10b6)) (q (w 0x9ec119432f802e 0x2c3464f43318ee6 0x88c3254339802e 0x6d4326434f8a86) (w 0x9ec0618cc710ca 0x2baa1a9c0170a92 0xcf44ef436f802e 0xe2617a889686ef)))) (q (q (q (w 0xcba1c5c1b117ad 0xcbe36886cf05ea 0xce21cec0170ad9 0x19921cfc2850172) (w 0x30c19c43db8446 0x1084371433984f6 0x4e410143e3825e 0xd4c5464227844e)) (q (w 0x151c2a4877c86a7 0xffe00b883887f7 0x942200c18f1029 0x129c1e484a106a6) (w 0x12841984251802e 0x8c451685d111d2 0x1f7435087730d8e 0xe641e484a704a2))) (q (q (w 0x12843f542518736 0xcf413d87e7073a 0x1ec44a38777094e 0xf241288c510fa6) (w 0x1af2128c3991222 0x244419c8911073e 0x8c450843318732 0xcc43ee86a10ee6)) (q (w 0xe64488839b0792 0x127c3f54331802e 0x8c44ef88890fce 0x1ddc3f186a5067a) (w 0x1f4c3d889470fe6 0x2444128833118a2 0x5c1cd83990792 0x9ac1cf832e84a3))))))) (q (q (q (q (q (q (w 0x1284195432f8942 0x129c173832f0fae 0x12bc00e83990792 0x36c0ed42e7802e) (w 0x1fcc1f1835b0a8a 0x76e00b812f128e 0x1eec3618545073d 0x12046d6432b8f5a)) (q (w 0x127c20d801d0d9e 0x1b4427484e7094a 0x198411484430a22 0x1a2c35c83251372) (w 0x1b5436686b30d7e 0x36c1cf8a4d1072 0xba44034325802e 0x129424f89910daa))) (q (q (w 0x95c192826b0a8a 0x12043eb42e98656 0x111c3ec878d093e 0x145444484e909ce) (w 0x19841148a410a5e 0x293441c873d11d2 0x1f542a2828501b6 0xba43ee86a10d8e)) (q (w 0x314431382e70622 0xe641cd825103b6 0x76e00b82570792 0x1112128c2f50c1d) (w 0xa6c2e785d3171e 0xf2449c854d0462 0x5c0e186d70fbe 0x6d45ca82a485cf)))) (q (q (q (w 0x35e42358267080e 0x70c12b84a5003a 0x2932174c0171012 0x15ac4d982e9031e) (w 0xbd430c86151212 0x1f7c3de88090372 0x6e600b81c3102a 0x36c44482290e99)) (q (w 0x127c400818f101e 0xb9c3c181b9094e 0x100c62888150d62 0x1fdc1e483990736) (w 0x2a1a0c7c01703b6 0x76e31081b986ee 0x15343dd42e79012 0x9e41c442e98ede))) (q (q (w 0x1b5440389910172 0xc9600b82570a9a 0xcae3ee854d0ee5 0xcbe48c8cfd0ef9) (w 0x1eda198c49f13f1 0x200a19cc7bb0a96 0x1f621a9c8070a96 0x1fea1c4c7dd0a96)) (q (w 0x16221cfc7ff0a96 0x142c4604415802e 0x251c1bb87e6883b 0x22dc22443778f62) (w 0x116e42f877c888b 0x98a0c7c445031d 0x16043b6889904f2 0x1ec1048a3f054a))))) (q (q (q (q (w 0x442fd88fd0806 0x30c0da80150016 0x192222c0170f1e 0x5fc26c844507e2) (w 0x95c0c782b9056e 0x111600b8678831f 0x244440a854d0f05 0x290c0ea8a6a88bf)) (q (w 0x4f44ef87f888c3 0x26d450981ff1976 0x277c3bd44818792 0x9bc0da84810ede) (w 0x24242dd83b3015e 0x5c1e48a4d0a86 0x1d8457c86ba8903 0x1c2c35e44918eaa))) (q (q (w 0x12de00b876f0ef6 0x1d543b084a103b5 0xa6a0edc45f0792 0x175c25b829b936a) (w 0x10bc23084810a86 0x188454384a5067a 0xe6c1fa81db0942 0x2f540c783c906e2)) (q (w 0x9420edc01708be 0xcf43188a87080e 0xa2c064839d0cde 0x1da435d874f0ec6) (w 0x32622f87550ec2 0x94600b89b51595 0x1e0c3be86710ef5 0x94600b845f04a2)))) (q (q (q (w 0x5c5098d01177d 0x202469d8d60873b 0x12da240c7bd0dae 0x117c1e48251073a) (w 0x6044e880e884a3 0x9bc5c38047022e 0xfd412881d510ae 0xf240c780c9095e)) (q (w 0x277c36740c983b6 0xecc05b81db8d86 0x94600b8a4d1212 0x94225bc64708c1) (w 0x3243108a87067a 0xe441cd83c908be 0x1d3c41086ba8193 0x117c0c78769002e))) (q (q (w 0xa6e1ce829a84a3 0x1df43bc81851111 0x150c2eb829b0f02 0x170214dc01708be) (w 0x134c4ff8641170e 0x7542308a6b08ee 0x12ac24f839b0536 0x129c1c883f504a2)) (q (w 0xd3c39e40c98192 0x12843108391096e 0x63c3ac87df08be 0x3243b986c70fba) (w 0x117c5264251802e 0x94411988e9002e 0x1f7c363828b0792 0x1eb419880c90ee6)))))) (q (q (q (q (q (w 0x2b5c0ed40c98192 0x76e00b8a4d1212 0x151436a898115ad 0x12f2128c48103b6) (w 0x94214dcbe314c6 0x2d941c88a87067a 0x9ac20042518792 0xd3e00b88168663)) (q (w 0x1ef436b8a3b1011 0x10ec58c834e873b 0xe740ed833d150e 0x5c1988a4d1212) (w 0x1ef21a7c3c90722 0x2a1c19e81db05ce 0xcc41a786210722 0x1e320edc3c904a2))) (q (q (w 0x139c4398233051e 0xc44321866f09d2 0xfd423e88391b4a 0xf2425083910fb2) (w 0x1f742a287d70d8e 0x10ba119c0170fbe 0x8cc3ea8bd510c2 0x12942a185a90e7a)) (q (w 0x1f742a280c90102 0x27e400b81db0fbe 0x243a0edc1db0f5a 0x80c0f4805909ce) (w 0x8a409e89c91076 0x1e6c35587fb0e8e 0x150c2dd880d0fd2 0x8a44444233802e)))) (q (q (q (w 0x1eec34e87b30e72 0x12fc1198337002e 0x2dc58a42338956 0x8cc36b86b10e9a) (w 0x63c2a1884f0736 0x12ac5ea842f0622 0x5c198808107ea 0x129c064849f0722)) (q (w 0x76c24f8bd103b6 0x1dbc58d877a8103 0x15243b940c9802e 0x2b5c36141db8fbe) (w 0x9bc47b80d68467 0x200c56d852484a3 0x2dc5ee42e7802e 0x2021a7c0170d7a))) (q (q (w 0x5d405040818732 0xe76138826f03a2 0x2041bbc37718a1 0x10061cc83c908be) (w 0x71c22381890b55 0x78c2878a530a5e 0x16426886e309b6 0x223c4358203036a)) (q (w 0x88c09e88e90cc2 0x1cf452688390cfe 0x1f74252871f08c2 0x1f4429984bf0792) (w 0x1dcc3ac87df0de6 0xe6400b81db0faa 0x63c25086210802 0x188429981b880b3))))) (q (q (q (q (w 0x1da43b385450942 0x63c1e487550ec2 0x7b41cd82528373 0xa9c15281b1172a) (w 0x128431085ed020e 0x20402c84a50372 0x237439e40598732 0x1f54252871f0bda)) (q (w 0x1f7c3ee85450942 0x5c0c780590eb2 0x224c4ea40598732 0xcc41e483768373) (w 0x314202cc0590102 0xe6404080590fa6 0x71e0828be680b3 0x78e1fd8b830f05))) (q (q (w 0x2021bbc17b022d 0x63c3ae83fb98a2 0x10ee00b8d008803 0x162223c4ab00b1) (w 0x88c4fb4461893e 0x1ddc10b8a508903 0x19fc447848103fe 0xf8c221813d036a)) (q (w 0x1f8c3a087230fe6 0x16425383fb0fd6 0x11841988081088e 0xf8c6284059802e) (w 0x1004040805903aa 0x20600b8aac80b3 0x1d1a02cc39900b1 0x201a1f1c7fb027a)))) (q (q (q (w 0x22dc45543fb95f2 0xebc5d7440180b2 0x1b9c4f744479792 0x12065c3826e88c3) (w 0x22dc20082bf0c4d 0x5c511440180b2 0x13560ae881e896f 0x215a26fcc671209)) (q (w 0x215a270cabf008e 0x5c41d447788ee 0x1db44d3854d09cf 0x4400a8a190dbe) (w 0xadc26784db0016 0x27ba274c7a50572 0x13bc274839b0806 0x1946798a19099e))) (q (q (w 0x100415c82b70ea6 0x25c08b4065831e 0x3ea08bc215171a 0x5c07f40fb802e) (w 0x63e00b838081ff 0xed207ec01701f9 0x5c1d94381802e 0xec600b83b08767)) (q (w 0xe1a1c2c0170709 0x5c1c14387802e 0xed600b83b68707 0x1692196c0170659) (w 0x5c4a443b7802e 0x13a600b8a988803 0x2882282c0171455 0x5c51f4509802e)))))))) (q (q (q (q (q (q (w 0x145600b8a5a8a17 0x150a292c01714b9 0x5c33f4533802e 0x150e00b8a4c8a83) (w 0x29222b2c0170d01 0x5c00e4569802e 0x15b600b8b84803b 0x21022c4c0170c21)) (q (w 0x5c5844593802e 0x167e00b88468b2b 0x294a2d2c0171629 0x5c66145ab802e) (w 0x16fe00b8cde8b7b 0x295a2e6c017149d 0x5c67845d1802e 0x175600b8cee8ba7))) (q (q (w 0x23722efc0171201 0x5c51245e3802e 0x17ee00b89128bdb 0x3692307c01717b9) (w 0x5c2bc4611802e 0x18c600b89fc8af3 0x36a31ac01714dd 0x5c39340db802e)) (q (w 0x3e600b80f88c73 0x19f2320c01711dd 0x90c1704017802e 0x191617a832c8487) (w 0x4f42004647859e 0x190604286408c93 0x49c22a824d08a5 0x35943564453998a)))) (q (q (q (w 0x1ee41cc83a90f96 0x115625087fd0946 0xb2c325c2b91b2d 0x233453f84ef0926) (w 0x236446986968c9b 0x133a329cd4f0a92 0x15243b8465596ca 0x2c8407346598f9e)) (q (w 0x125c25e4667884a 0x3fa334c2a1176e 0xe0c338c60d109e 0x19a432c867599b2) (w 0x199c4f8838d0232 0xea428d8879080a 0x1524399438d8732 0x29141c146698e9a))) (q (q (w 0x1a5c2a486b08cf3 0x20042a487788cf7 0x19fe48f818e8cfb 0x19fc60d854911b1) (w 0x1964334867d027a 0x147422084bb0546 0xe362518399071a 0x1106306884f07f9)) (q (w 0x306c3de867f831e 0x1dba340c5490d62 0x1a0446c86970cfe 0x12ec559467f8cb2) (w 0xe3433f82410a3a 0x128425184a5085e 0x2d9426886e900de 0xe643258655067a))))) (q (q (q (q (w 0xe361d2864d0752 0x1dda217c5bf0e61 0x1db22dfc7f70a92 0xe1232ac7a90a92) (w 0x19fe043813d11c2 0x1a6c6578d650f0d 0x1a06251800b0f16 0x337224bc4971b01)) (q (w 0x6c43158cb91aca 0x125c25184f10546 0x1a1c4c786f08d0f 0x1962278c4f1092e) (w 0x2c2c0c746538ca6 0x280c46780af0386 0x1da40cb89390b46 0x194a0e1c8091af2))) (q (q (w 0x128c34089f109e2 0x19341d483990942 0x146428b8427074a 0x15243b7438d871a) (w 0x19c41c344f18f7a 0x11541d0838c8c9b 0x1d3c14281fc871b 0x7f63c1877b0d7a)) (q (w 0x19fc0e18c550cd1 0xb3c2a4801d0cfa 0x7f20e1c67d09e2 0x15ac1f58c55036a) (w 0x32433f85f50cd2 0x145c28c84bd0386 0x13c4374801d059e 0x128c24f8b65094a)))) (q (q (q (w 0x128433e865903b6 0xe9453a83a90cf6 0x27c419084550742 0x3261c685bf0caa) (w 0x195406484a300b1 0xe1a02cc455071a 0x127425e40c991a2 0x1620e1c12502ba)) (q (w 0xe3432a85bf1312 0xf7c5b286e880b3 0x76e1cc84ef07d2 0xfa63d588d70e71) (w 0xfae3e288d70e85 0x1a7c24ec8d70d25 0x1246248875889e3 0x1ba42dfc5190549))) (q (q (w 0x11540ed805916ca 0xe3420183990742 0x158c2df864a8beb 0x19e22dfc403074a) (w 0xcf40da8c09010e 0x134425e82170482 0x253c4a387c30d4a 0x4bc2138423084a)) (q (w 0xea42fa8b650b7e 0xe340ed80590732 0x19fc3a0405988aa 0x1a943d88db7059e) (w 0x4bc21187e30f86 0x40409841db998a 0x100c0ed85631246 0x12842518399074a)))))) (q (q (w 0x16425f8c0108a6 0x33ea0edc4a5003a 0x363466c842f076e 0x147420981f1147a) (w 0x125c25e81810542 0xe121c6c01d198a 0x12ec15143b78ce2 0xc14202838d0a36)) (w 0xe6456e8a2f063e 0x129460081db0742 0x12fc251849f0942 0x1db80b2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1139531660594716728),(14,1425454),(18,8486470663288824971407),(29,1878041729362509835),(30,131955221250102),(31,117660227911766),(34,9335110968170174283970),(36,8966171583096624423118),(38,1139547061408719021),(39,16242262243),(44,136905371951218),(47,126033542186047456325828627),(50,1094496220117393614),(63,9335110972568019468482),(64,8590467128),(79,117659959230615),(80,1026919683100868776),(83,8929210537655454359691),(85,14351864145614813151242),(93,14351864159359312551942),(94,2028466290842563395867442206031878),(95,2028404386283927211470834052063238),(98,1825580289944514897476308764278790),(100,1292580927314640918),(109,136352395354240),(115,1121522214183026840),(116,968376736571383955),(117,626472622134709629916601049248),(121,1288149352678916154),(122,117660630597718),(123,25841073602582),(124,517963990765379606),(125,19193348118),(126,2342938),(127,2342934),(128,136902151151776),(134,2089335797133173826439968242941962),(136,2028404386284037923462673126735878),(138,873790146729820294),(139,532372856547274895651708911754),(140,873796743799586950),(141,1094498969097773234),(142,14905419600110310195234),(143,873791246241448070),(144,10134487119),(145,873797843311214726),(152,107214464712872),(161,10846928735012546469894),(164,8929264569304701395113),(168,1035937327380496551),(173,9187577558973266985127),(180,17780452892580513592883336991614500898),(185,8929291605748087439565),(188,1080980472493310064),(191,133603750527158),(192,1053937981860438154),(194,9150449851754151936057),(199,188022327492678),(219,11585118260682304167978),(220,38690238422652148918001724),(222,481935743771074586),(225,76171219020335036996460713),(226,52174511276858908223245567086349860904),(227,1121521664561225881),(230,508942495779250214),(237,1121528813064822913),(238,1089973376620331187),(239,1089971177462849682),(240,1089973376486105234),(241,138554572800129),(242,136902151168160),(249,564557181985426464443366473896),(254,6369300608055669179713394143805487),(275,11437526317883373985814),(281,104579684157854059401461838),(282,2028399433919380983149711151349784),(284,68915671624570731414888598),(289,8590680093),(296,981887535050621074),(300,1139528366422171734),(303,139102919475402),(304,1139531666702352589),(309,136355549028477),(313,8670811988390866796691),(319,4132521078658400092226),(331,1139547611231715522),(333,74962293209710013011329184),(349,1805998431794724930),(350,138555110088899),(355,1048598),(363,414381199000559638),(364,1468229559387742214),(365,7084252354570109820987),(366,76171477315281164759916679),(368,3506304),(370,1035945575865450695),(371,4868357726706999575875812680392733),(372,1117005970171502670),(373,8412710711340798935190),(376,247615514129579598823825883142),(382,12175256455500821782538),(384,1121521666239357131),(389,69521315270132644193656966),(390,1053955576194228362),(391,128657693171867),(394,10552618576337483726927),(398,1094495670428688586),(402,41210814384029933088848880944063979579),(405,1117012567241269338),(406,183623744045126),(407,136355549544577),(408,138555110064257),(412,1117024662808698958),(422,12470512451469814947858),(423,7084252335878412034090),(425,1117024664687747178),(431,981902380739747986),(432,1089988771796639890),(433,1089990970819895442),(435,921139219441970303187357696050),(439,8389140539),(441,16309305557),(443,7158178969948368552070),(444,6789212565475876470904),(445,1103480874954039442),(448,1558296054712582170),(449,188022327492630),(450,188022327394326),(451,1540278906820018198),(452,1117024663614005338),(453,1121528811319795872),(457,9335174031210683580598),(458,1026938926232256665),(462,8966144543353965183130),(463,1117024664419311718),(471,1139544862251368625),(472,1558296054712647754),(473,1558296054712647706),(474,1558295504352788506),(475,5839044630),(477,837768498281513018),(478,8080624277618901082254),(480,8412557569709665771688),(492,30226576990133590396780572),(493,11806479223652350386231),(497,8855473083357954695207),(500,7896134305131719491634),(501,8486466144289054720050),(507,6936831699963000833038843805515782),(508,12765628834750780792858),(509,74962034432816043828830237),(510,157236001890329),(511,3383424),(512,3154427926),(517,194620672491619),(518,194621209362531),(519,194621209395299),(520,9335174031210683621558),(521,138554908754100),(522,70374851567638),(523,1859759),(525,2454431560583041301546289728946210),(526,3122279933602321780928363545304890647091789834),(535,8486340043502843805743),(541,8120705079),(544,188572083281945),(546,8590467132),(547,626472622282310626644432699544),(548,1139536064883122370),(549,891425031574052344718489354278),(550,1121530463808970936),(553,1121529364297031849),(554,136905439977586),(555,1080992019110232232),(556,1117020816129196200),(557,8855301932278463569979),(559,138555109671041),(560,74962256122557184735445144),(566,564558995484840857727682338988),(570,130305953980587),(571,1094503917302538423),(576,981887535050621063),(577,76171514204247570341306537),(579,2515288693821595256373964144181282),(580,13429788193594314162220),(584,70730204155715732374257722),(587,1085495067304009901),(589,1080994218401956012),(590,6715299437806151417880),(603,576511335945879578),(611,75263528346763511171645526),(613,74055672631994578025996458),(618,76473745663680668939722921),(623,76473745663674068514472104),(624,133603213631627),(625,8966176091094298321090),(627,70376865300536),(628,8389140509),(629,36272091640008665385680948),(630,9150404801458388541468),(632,7896026202246511738904),(635,76473745659174319862538454),(638,623997044361407791257462661287),(639,1139547061408899245),(640,119861130453138),(641,131953543487662),(642,30790016974870),(644,68727597850680),(645,157234122432534),(650,576491542320398358),(656,16980123805),(658,4722911466257004249113),(661,114852675792886373922201692),(665,3539072),(672,3440768),(673,3408000),(680,15053124196676699816000),(681,14351864145614343323654),(682,13651153631026661179442),(683,1053948426482171932),(684,14315123789751604543522),(685,2312442300355490579888528234397714),(686,14942159955973048975366),(687,15089733908563463725062),(688,15089887040847405711394),(689,1026942225773822146),(690,3473536),(691,1914089222441615402),(692,8590147606),(693,3547451),(694,100954161410918088182521930),(695,14499591230488700059682),(696,14794739135668052885538),(699,3449113),(700,25841342136342),(701,3416349),(702,16980517069),(703,3383583),(707,1414199006430904349),(708,12765561280206010277917),(709,1769969634775760962),(710,14905550244087023403072),(711,1360143716006092842),(712,3187043),(713,4722884455657577693222),(714,576524531696156754),(716,1787984033285242946),(717,9298212923639857995875),(718,163425616307353245215308726278),(719,66528239034471),(722,157233853972505),(724,3547439),(725,576529479565672540),(726,102816284025007),(727,86447051408898360045600847),(728,166038806413359),(729,226507516026905),(730,19260629034),(731,11142887389289694150703),(733,3547447),(734,157244793782331),(736,8486326530506415587462),(737,1089998668676251814),(738,767614105156092543089858887702),(739,139104060121269),(740,14020088512500852293692),(742,563016481593065532),(744,576493741612089370),(745,1288061932712206361),(746,28455182449),(747,3547457),(748,3318091),(749,2332724718724998253253191903821830),(750,3318097),(751,4722884455657577725994),(752,1824012830304206914),(753,70375656841263),(754,1837523629186318402),(757,1080944184179867760),(758,30790016974873),(759,4243233078744281964623),(760,70374046384198),(761,3514703),(765,7583834172),(766,34458075595187426402336786),(768,1116972981198831736),(769,1094477526137757862),(771,391843957598208026),(773,3514711),(775,3154460698),(776,4722929496602325114972),(779,3514715),(781,1080947480969535511),(782,8929210537655118545042),(783,986403780672577675),(784,15705358563),(785,111829881547431942942285874),(787,125358755643586),(788,3449191),(789,810742502202212376),(790,116009685147786),(792,103371644061172647355605014),(793,3984978658960616013862),(794,1974318),(795,8634112159971199967296),(796,103372086837123639960854550),(797,157792468361263),(799,307042983687456028022492430370),(800,47833453641753),(802,1504261105521385542),(803,12322906983029065572431),(804,56628540203030),(805,16376553667),(806,47834259308566),(807,73450729886136376067539078),(808,3416435),(812,1135024766727495766),(813,1139547061408719028),(815,136355885244595),(817,1026942225773945026),(818,1441220604597854264),(819,616566985905071834540480405656),(821,157236001693722),(822,11585118278274758623261),(825,1139547610224804000),(826,963870386016673874),(827,8590680123),(829,1135012669415235608),(831,3800421130838347210777),(832,1085493968396378264),(833,4722884453457749270607),(834,133605831123122),(836,139104395952333),(858,968389380350853254),(876,9335137994165313929410),(877,139104530170037),(881,9298276039463032750258),(888,963869287847886934),(891,8486484108109022879815),(893,1053937981860438171),(897,139104530301109),(899,1310813),(903,1135006073687965820),(908,102816082509963),(909,131953609793590),(912,7158178974345274146950),(914,1139531116342124698),(968,11806492703664504242205),(1008,599232500292500697545736077446),(1036,8966153571994233585811),(1038,2629919),(1039,76473745663680668939780273),(1041,157236270161942),(1042,95668988403846),(1043,76472970769799892694384663),(1044,12550815771),(1045,3449209),(1049,3383599),(1051,1693419988130340967),(1054,3383611),(1055,3481959),(1057,11142887382686181580847),(1060,270248416054034454),(1061,623997044361407791257462669480),(1063,3547423),(1064,166038805536795),(1067,133603213631658),(1068,76473745650164369345388712),(1070,1441222253865263145),(1072,166033168457775),(1073,101167351095319),(1074,19193880635),(1075,166033436925999),(1076,8965991420966902775942),(1079,7158178974346683564166),(1085,139104596893867),(1087,1139544311555612853),(1088,995401079087382592),(1089,14765531289),(1090,9334921798841869369497),(1093,3481935),(1094,1085473625350676640),(1095,3449143),(1096,4612208486566060294173),(1098,116010826260627),(1100,3416379),(1101,2580767),(1104,1134987379708313724),(1105,864771402066083904),(1109,1139536064882999490),(1110,1139531664957218976),(1111,599233708074473546525510582444),(1112,16980336800),(1113,3481903),(1115,2072805),(1116,105558351282222),(1119,107214867234971),(1120,46525008281619256032265559588387078154),(1121,14765744323),(1122,3383607),(1123,12618090917005437362255),(1124,58337496888945382551404692),(1125,2810167),(1126,16980418780),(1127,3449175),(1128,2810143),(1129,5839044633),(1130,3383639),(1132,8486466157489234174016),(1133,133605830647955),(1135,29058523174),(1137,106114617548960),(1138,9150548936445525671993),(1139,76472970792326687528386754),(1140,3416445),(1141,3514655),(1142,109412029908202684592807978),(1144,1747451636638908482),(1145,7121285487298574753916),(1146,133606032556210),(1147,102816283844747),(1148,12550815883),(1149,7342742365850772844723108072390698),(1151,132504104665263),(1153,18136064257745605194104854),(1155,576496490458243110),(1156,3416411),(1157,2842967),(1158,4243165518152533065754),(1162,1117010363989803073),(1163,9298028305192797995054),(1165,1139536064480297120),(1166,43435675926554),(1169,132504104575136),(1170,1135039057694302232),(1171,12953518233),(1172,12953510041),(1175,113261912399926),(1180,1134992872366907451),(1181,8486340029205837258813),(1182,14161502355),(1187,16309330130),(1190,102816619602090),(1191,16711983288),(1192,3481969),(1195,1116994424628682904),(1198,170982648586296),(1199,3449203),(1200,284758551601710761349782781978),(1201,8634040046849878351919),(1202,1094498968963309715),(1203,8486484158686758821927),(1205,12550750259),(1206,102816753819802),(1209,3800281511003225972778),(1210,7121280982050149761170),(1211,463918595676782614),(1212,2170465435547780508135207559380998),(1214,108202661326189092844003375),(1215,9150639008432972570679),(1218,562985691509047338),(1219,1896113853172211750),(1221,175930249584699),(1223,132504104665257),(1224,9150639005139001606187),(1225,120960977158219),(1227,869297544769151130),(1232,16980344949),(1233,4280162589091381526557),(1236,136355885498548),(1237,544965794837250073),(1238,139102986346675),(1241,3481963),(1242,1116992773347090489),(1243,109411771653779054783848495),(1244,3416427),(1245,284758853980834193189330411567),(1246,13577943119332551565416),(1247,1103514963975757970),(1249,46527137994048761343358327244930072586),(1251,1121521666239250592),(1253,1080944184179867727),(1254,14698438810),(1255,13577348635934797389889),(1256,1116998273120706712),(1258,14020088508102268911676),(1259,1026919682631098536),(1260,8412683686994054316182),(1261,9335169523209788121261),(1263,4722848418613416312911),(1264,129207314825421),(1265,131954280882240),(1266,1094495120404332698),(1267,968389382498336903),(1268,8590581782),(1269,113813010833543),(1271,9150454355355659141272),(1272,136904500150466),(1274,120410617782426),(1277,1094477526070509718),(1280,106115154387104),(1282,120960977641674),(1285,1414166021082071069),(1286,76473745663672971553325268),(1290,16980541659),(1291,157236001456153),(1292,1094498968359362743),(1294,9335169524304802873450),(1299,1292566082363932698),(1300,8634067138824709456076),(1303,599233709292125307270466224332),(1304,7505387856700126030729720984199195),(1305,106115221397657),(1306,247615514129579597171806781446),(1307,125358017364121),(1308,139104933011676),(1309,12765628834750780792861),(1310,134702725243050),(1313,1099011914909311159),(1315,63228026216473),(1317,1035925232752582790),(1320,12953518237),(1322,1139536063071002777),(1324,136903560445975),(1328,1035943925054292115),(1330,132504104542368),(1334,8486331036855090659496),(1336,2535600816102142132265419658395682),(1337,13208413754460270772294),(1338,1026942224498704541),(1341,1396163716999209010),(1342,1121502422369616022),(1343,1139547611231781084),(1344,11585037213481465954351),(1346,8633918497494803005611),(1347,9298276039463033012434),(1348,819754099772031030),(1349,117659489149014),(1351,1745056),(1352,9335151509363786055874),(1353,1053945129088696492),(1354,599233709255209296722970951818),(1359,14832640184),(1360,563008783400951837),(1361,120960977551507),(1362,134156727574675),(1363,133055739748507),(1364,1139544311757291734),(1365,13097485548602093813766),(1367,1089970077414260850),(1369,136902151168176),(1370,1288079527045734425),(1372,12953452601),(1373,8412544060560386654376),(1375,133603213631642),(1377,8929061901822569136274),(1378,1950129011758170168),(1379,12953321529),(1380,133603213615274),(1382,1666447868389384242),(1383,131955221332032),(1385,1504258906229694538),(1386,981870491076804751),(1387,1558314196654506013),(1388,5839142937),(1389,1080983767806246939),(1390,8929215044004330766538),(1391,34760602292582301121044559),(1393,12953493657),(1395,133603213394067),(1399,9335146996966924705946),(1400,19193847863),(1402,73148129640483477639479442),(1403,14765531293),(1405,1657454963591094376),(1407,1139547061408850093),(1408,139104932823221),(1409,1089973926376145066),(1419,130306826453197),(1420,118211594469399),(1422,139104597450925),(1423,73450729886136926427529384),(1425,282282369181081190045405478946),(1426,12550750355),(1427,29058523178),(1429,139104597401773),(1430,139103993299149),(1431,19193880605),(1432,1878064824006098994),(1434,981902378725490711),(1435,1103514961828012178),(1436,1288079527045980215),(1439,76473708765688922161709228),(1440,1540294300586926102),(1441,873796744135131270),(1444,114852675792886373519163437),(1445,8486470663288824971398),(1447,1094498968963571890),(1448,1094498968963571893),(1449,16616688737389691836617105506075492358),(1450,73450582456316567458594962),(1452,599232499111764944048062873734),(1453,13651113095330943262802),(1454,111829918476942290041921591),(1455,15369437304),(1456,1139543209024053425),(1457,132504104665261),(1458,1974499),(1459,1139547611231699154),(1464,139102986543277),(1465,170158963913317241869693041469126936248326),(1468,113262180835386),(1470,188022327492663),(1471,927843788289327131),(1472,1080966175620202523),(1475,119857237680263),(1476,8412584591307564245127),(1477,564559297937638673671957897362),(1478,968374537145409671),(1480,1139547061408858292),(1481,864790096045736000),(1484,1080994218401956011),(1485,995413179554291858),(1486,9335169527057608974507),(1487,1139544861848199306),(1490,102816753819818),(1491,1103507265045233832),(1494,131955221282874),(1495,9150454355355390812312),(1497,8634062630277010899082),(1498,19193782298),(1500,8929066406522781909138),(1501,86447051503473951885164656),(1502,139104597450929),(1504,139104933011692),(1505,7600878270131204579382),(1506,8486321992267675230262),(1507,113259899133976),(1508,1139544862251368620),(1509,76473561182699992212930731),(1510,131951596527640),(1511,869297544567799968),(1512,131956026753114),(1513,15369617521),(1516,1139542662825058485),(1517,5302149146),(1520,914332989407846546),(1521,9150670557825929183400),(1522,136902151110825),(1523,1121521664561250461),(1524,16980533461),(1525,990912328639144093),(1526,13355929156955920621615),(1528,1121502422369714342),(1529,9335174031208804188328),(1531,1288077326143430681),(1532,134704335896755),(1534,106115221545133),(1535,8929061902373466046630),(1536,16711688345),(1537,9187532497135450030186),(1538,136902150979737),(1539,1103511113872875695),(1540,8892199938323725557814),(1541,14698152093),(1542,1657391190910009447),(1543,1026938926231920775),(1544,73146875099735434166681735),(1546,13208386729564038815782),(1547,106115154485424),(1548,599232499111769452597506064552),(1549,9298194954321929101383),(1550,101167351849095),(1551,75264635363083714307678375),(1552,75264635363083714307678358),(1553,126457662546022),(1555,2028374673607142817089751238328326),(1556,1121530463808585905),(1557,76171514204269011489185942),(1559,9150639029324163661929),(1560,1558304301049856011),(1562,1116991675178483832),(1565,13355924648408021327914),(1566,102815746875531),(1567,1121528811319910573),(1568,12550594707),(1569,133603213615258),(1570,1053945129424298158),(1571,16980476123),(1572,132504104657065),(1575,623996742166819330510323900585),(1576,1026942225505337501),(1577,1000293334364073782189368819741),(1578,73450729886136926427553966),(1580,76171477310752275358351477),(1581,842274847426166951),(1583,463045494264190460142392926347),(1584,133054732320881),(1585,133057014775922),(1586,138552290541681),(1587,124806650757288),(1588,8412557571359201657000),(1589,8412526040113757872262),(1590,9298249016208954138736),(1591,9150566931049000927325),(1592,869295894897713319),(1593,7121285486199667286183),(1594,9150404784419448447030),(1596,106115221545129),(1597,136902151102633),(1598,1540294300586926105),(1600,6715403041492127555638),(1602,1099011914909573335),(1604,1094477526137757831),(1605,68915671629080378624761991),(1606,9335169527059689398427),(1607,8154424767462272884882),(1608,136899332292742),(1609,842270998262898835),(1610,102816619511955),(1611,76473708765688922161709233),(1612,120410617364555),(1613,968375087236792467),(1614,69823878640316744065187990),(1616,76171514204273958687506601),(1617,106114684625049),(1618,11437499272096421175318),(1623,126456924520550),(1624,1053941280395296874),(1626,9298240005716868702286),(1628,927840490828922958),(1631,233653402034223),(1632,119857236893723),(1634,139104932995265),(1636,1139547611231748280),(1637,599233709661055685143284015162),(1638,8486484121854260568154),(1639,117657945169943),(1640,9150512902143969075257),(1641,8633913996085943459883),(1642,837755298705260571),(1643,963872585039691799),(1644,117659959230487),(1645,58829979476015),(1646,1035926881885814886),(1648,810742502202245148),(1649,8486331036854822174771),(1651,9150620988537844391975),(1652,8929278036666497851439),(1653,8966144560948835467414),(1657,1139544311555645621),(1658,1094503914618151085),(1659,8486204883282321530908),(1661,11142887389289425362991),(1666,2351385),(1668,1080962878159519856),(1669,1914089222441812010),(1670,132505513279574),(1671,72539681625894415052931112),(1672,1139531664957284528),(1673,8966135553199758000274),(1675,247607957310063223079140941863),(1676,9335174031211085889705),(1677,16979828889),(1678,4125806661722910743014263376384913609589063714),(1680,13872496542763753201720),(1681,117659489140822),(1682,11437823592292419944470),(1683,1121529913448792245),(1684,14698422429),(1687,7505115550093248009750285254524978),(1688,1139543762806513837),(1689,1026919682966642856),(1691,127007955009614),(1696,8633945489401927565418),(1697,7626800101776696917023053826572344),(1698,11142887376095554420783),(1699,8855491099955487432747),(1700,157235464855581),(1701,138554572914812),(1702,981883686357368922),(1703,9298194958725479071868),(1705,8855473044873370263623),(1707,8412557569709867106472),(1714,56630687948825),(1716,8965959893569615552647),(1718,69521167673662056447795350),(1720,1135026965348057115),(1724,9298212957725321977899),(1725,41875732786451682312077987517155360936),(1727,9187568552321285021865),(1729,1139543212446720173),(1733,106115221495975),(1734,8486371569801828384942),(1735,1139547061408727220),(1738,76471679376112044857458838),(1741,594267439663541774738837168175),(1742,1080994214576505000),(1743,981886983817609243),(1747,2170465435547780508135207559438354),(1752,43433863725078),(1754,1067478468093370536),(1755,76171514204269011489185972),(1756,1026923531458674856),(1757,1080970025723404462),(1758,1053939631262097546),(1759,106115154485408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeda182c8bf1399 0xd14119438d859e 0x8ce3d587bd0f5a 0x2cba2dfc84f01f9) (w 0x1b143ab866d1136 0x1eb22fac7cf0f7e 0x233c25086310946 0x1a845fb80850b06)) (q (w 0x41c08480590d8e 0x208c66a465383b6 0x2b5c366465581f6 0xdf41198c1b059e) (w 0x233c1c384a3068a 0x19542c085831212 0x76c66283450942 0x1d62119c10700b2))) (q (q (w 0x19b2329c1db0ca6 0x2b5c0da86190ad6 0x90434586b10422 0x1ec66c8cd7010a) (w 0xdf432983450466 0x331402c8109020e 0x31242508ce28467 0xe6401f85f50482)) (q (w 0x76c66281070326 0x272119c6350466 0x8445f88c8b1882 0x30fc6bf894f18d2) (w 0x60451e45f58482 0xa8c25d851d093e 0x16425f84530026 0x341198b63129e)))) (q (q (q (w 0x104c47c81228ca7 0x12ec02c84bf0a3a 0x194c1518cc50d02 0x42411983990942) (w 0x8cc0ed81070902 0x1cec32487c48247 0xde40f88c288827 0x2d8c28382a30246)) (q (w 0x48e02c84bf08a6 0x12f2229c4230ccd 0x114c5818db50a36 0x48c12682490542) (w 0x12fc11983990bea 0x48e252810900b2 0x8ce68485470e1d 0x2c0a229c24d0492))) (q (q (w 0xf02240c2a30492 0xa8c5f284810492 0x22dc1e044bb8f62 0xa8c5f284810492) (w 0x12c419b84ba8783 0x1fec6b287b68903 0x120425dc6ab0f92 0x42409184b1095e)) (q (w 0x2a9450a85008903 0x319420b84ef099e 0x48c25784bb0a8e 0x120624084b10212) (w 0x355a173c2e70fb1 0x12ee0d581a906f2 0x14741d284af08ad 0x48c24082a10356))))) (q (q (q (q (w 0x146e0f885ac8a03 0x141c4a784bb0a02 0x3fa240c4810542 0x207407e44bb80f6) (w 0x72e0e58c9a8a03 0x3fa28ec0b501f9 0x54c5a945ad8b6a 0x65c02b80350036)) (q (w 0x16a407f80fd0332 0x2d2a00dc1eb109e 0xa7201ac00714c2 0x6e2eb829f0036) (w 0x91e1258247155d 0x662329cd170405 0x23a42a146679a2e 0x7bc05480788cd3))) (q (q (w 0x10407880ef06ea 0x32c006827104de 0x1e604280fe8083 0x324a00bc54d002d) (w 0x1a45d940a983a6 0x1a6068827301a2 0x8440a581d30229 0x23541c241ef8426)) (q (w 0x222c32342738cc2 0x12a418743758c12 0xd1425b430f8666 0x32606480fa896f) (w 0x28d2323c1970039 0xe12179c2f305f6 0xd141da466d9196 0x19e60b185ac8ce3)))) (q (q (q (w 0x201a326c0850c99 0x16fc30c467d8812 0xe642508d4e8b7f 0x78c22f84a30752) (w 0x128446c88d28d03 0x128c34085490d0f 0xe6432c83a90cf6 0xcba0f1c1e308be)) (q (w 0x1d3a22fc3990946 0x204232cc7670a9a 0xeca33dc77f0a9a 0x1dfa340c909015e) (w 0x2c0a347c80b0a9e 0xe9419746df974a 0x1dea374c4a30dcf 0x2e4a376c8070a9a))) (q (q (w 0x27c237acc350a9a 0x128c19783df119a 0x1be60f182b505fe 0xf7c1d08a3915b9) (w 0x1be40f1845f065e 0x153445146f98946 0x1db416546018c02 0x1bf60bc854f0eee)) (q (w 0x1bfe0f183ed0a75 0x130c32b860b18f9 0xd1420486ff09b6 0x1dec3108a0d0d1e) (w 0x1bf40f184a90ef2 0x117c3b886e90742 0x153c34b86f90ee6 0x12b4251832f0752)))))) (q (q (q (q (q (w 0x2834523868e8caf 0x1aac25684a90c42 0xea432b87c90fb2 0x78c251832f0742) (w 0x1f6222fc6f908be 0x1a5a32bc7730a9e 0x1f22374c6ab0a9e 0x1dc237cc7710a9e)) (q (w 0x27c437646ff922a 0x27c4174470b8f32 0x19ea389c45f0f0e 0x1e544f8445588aa) (w 0x19ee3bc854d0ffe 0x2c00880150c01 0x1c7e5b283728c03 0x1c8e34b80870e65))) (q (q (w 0x153435780870e95 0x128433d47238e46 0x14f423d8adf0e4f 0x1c7c22a870b0e26) (w 0x28a419583910dfe 0xb141b582c9093e 0xe840f1845f06e2 0x6164da81848723)) (q (w 0xec238fc3df145d 0x11ec484853d0792 0x231c56f83450c0a 0x1bfc38f832b05ea) (w 0xba40f186270cf6 0x19ee376860108be 0x4bc094812d0de9 0x127c250867a8ddb)))) (q (q (q (w 0xe440f186ed0afa 0x17bc657467b88aa 0x2c3c584a10f1e 0x115438989f10e16) (w 0x231a2f7c67b0732 0xd143f183b11216 0x1f4c25083c905ea 0x1ec446687c30fce)) (q (w 0x117c0f1871f0bde 0x19ec1cc84550722 0xe4624f81e30afa 0xec63ff854d0ef1) (w 0x78a22ac16d0b59 0xb3c39345ef8a7a 0x1bfc22f82e911a6 0x1bb451b86af0c4e))) (q (q (w 0xe4425f80590c02 0x19ee0f185ef0926 0x189c37f845f0d0d 0x28dc33d854d0d2e) (w 0x1bb40f185ef0926 0xe4425f80590c02 0x117c1ba82e88a9b 0x5b4192834e86eb)) (q (w 0xcf43918a190cb2 0x741ba818f070a 0x18841d882cf094a 0xcac38586ff0942) (w 0xfc422483a7093e 0xf2445583df07da 0xba430086ed0a9a 0x78c1c884bf00b2))))) (q (q (q (q (w 0x28e434742e988be 0x1ba41cc86f9148e 0xe8437e83ed0752 0x78c17486e7065e) (w 0x1de42a787fa864b 0xe0c46880fa8657 0x2c5c1e2833d015e 0x11041c1434f863e)) (q (w 0xea43748085067a 0xba419783990df2 0x4cc6d8801c86eb 0xb3c195843f095e) (w 0x27d40578641059a 0x14dc027851706ea 0x1be4042834f14fe 0xfb41d486e90732))) (q (q (w 0x1b9c19783a10dfa 0xba4192865708ba 0x5bc0ca404f83c6 0xc962578133003a) (w 0x117c3b7854f0f6d 0x153c59688028657 0xcbc1d086fd07da 0xcac02781e30dce)) (q (w 0x278c195404f85d2 0x28a2027c04f05d2 0x1e620f1c4930916 0x2bc07e42e9893e) (w 0x1d7c2f187308657 0x13c163432f99f6 0xdd61a28386869f 0xe46262895f0a81)))) (q (q (q (w 0x1dba1d0c9510ac9 0x2141c143b199a2 0x117e47580fc8883 0x115a2a6c5470f79) (w 0x16ec2994457874a 0x1806334852c8bdf 0x237a32bc04f05c1 0x14ca32cc5330266)) (q (w 0x794075467b8036 0x1b444d1880a81d7 0x117e22f82e08d0f 0x2cc42a1468f815e) (w 0xed461880bc8dcf 0xb4448483cf0796 0xbd42f8854313be 0xf2e11e8c78817b))) (q (q (w 0x2ff41e581f30545 0x107c20c859483e7 0x43c089846a8797 0xf2c15580bc8227) (w 0x26e408983450be2 0x169205ec2f50a86 0x34c43e74113816e 0xf2e2a585450f92)) (q (w 0x14ca1e7c04f0889 0x13c14f4419958a 0xc1c1e3429f852a 0x107e2b38564860f) (w 0x159e1d38a750809 0x1592124c2491a4d 0x151c30046e99366 0xcdc69b460188fa))))))) (q (q (q (q (q (q (w 0x17b431d80fe8ddb 0x1cec34f8cd90452 0x1a7e38e803f0f9a 0x17162d485bb0b89) (w 0xa1c08e82190399 0x13c3b8890710ba 0x20cc2e786ef0f82 0x2cc2ae89270332)) (q (w 0x3f402b87890dde 0x4f40cc85a711d6 0x1c74209808b19b2 0x2392143c73b0852) (w 0x28cc3b881cd038e 0x104c66c82870d8a 0x4f421487c30f16 0x1f120e3c71d0e76))) (q (q (w 0x71e0e381cd8dda 0x71c10b854f0101 0x1c743768412850f 0x1bb65ce86de8827) (w 0x1dc412c8cd90825 0x2c9c2994259850e 0x6445e086de850f 0x17bc0ff44138316)) (q (w 0x261c13645ef827a 0x1cec38e81990b46 0x71e0e3803f042e 0x1f3c2a382870e39) (w 0x4f40e6425984b2 0x58c0e3871d0e76 0x79c2ad41c784b2 0x71e54581c6839b)))) (q (q (q (w 0x79e09584f91791 0x14e212cc47b139d 0x171c5c8455b947a 0x159e08285668ddf) (w 0x348a37ac3ff0cc1 0x178c3e246f9838e 0x1f2439d871d0942 0x131a37ec6f9038e)) (q (w 0x1f3409189230716 0x1bea263c04f0a8a 0x171c5d2896d0916 0x1be4571869e8b8f) (w 0x1f2426387cf198a 0x1bee37e804f038e 0xa8c00680471771 0x2c0c24581b10302))) (q (q (w 0x34c437d8b910de2 0x13c26387cf198a 0x1f2401f86f90dfa 0x331434f4047838e) (w 0x1f240d882a30496 0x1f2437884a5038e 0x4244ab424b838e 0x33144918b630917)) (q (w 0x2e6a34fc1c70f92 0x9bc29d84d3154a 0x92c0e884f50df7 0x92e01f80470d3e) (w 0x239220fc2f5083d 0x71c3e482171a32 0x7fa34fc24b008e 0x2a4c0ffc1b512ba))))) (q (q (q (q (w 0x1dc4027803f0e76 0x33cc09e86f10d3e 0x128424f8b650f8a 0x1f2439d86f90e3a) (w 0x92c01f8047038e 0x136446d8c8e8d3f 0x4f40ff86f984de 0x23942508b650f8a)) (q (w 0x2f0429e84f30e3a 0x1a7c24a8b1d094a 0x11c0e387c90e76 0x92c3b8804f007e) (w 0xee4036835e807f 0x237c299404786da 0x1f3c263853283ff 0xfe0e387c9007e))) (q (q (w 0xfc2d488610e75 0x92e24f8a92807f 0x34321b6c1d10256 0xfe0e387c9007e) (w 0x1f2401f84a50e39 0x1484198403f838e 0x2d430741c7809e 0x14c63348530898f)) (q (w 0x19a60838d490d71 0xbf234fc0b508bd 0x112429e42fd8626 0x3ec68280a48dfb) (w 0x16e1a6805b00aa 0xa9c152815d1a65 0x14c613d8530869b 0x19022d5c4dd0b55)))) (q (q (q (w 0x1bfe19883df15b6 0x1ca4207813f086d 0x129c25585910ff6 0xcfc178835311e2) (w 0xcb41d983f90626 0x1814445883f1212 0x1e6c1c2890d0c12 0x30ea09fc7e90e02)) (q (w 0x16442a9840d02de 0x10340b78aaa85e3 0x23c418c846508d2 0x2d0419f834705e2) (w 0x1ca44d988cf0706 0x12bc30a86131006 0xca43fd8381094e 0xe2409f82d1059e))) (q (q (w 0xe943e4833107be 0x1fa4380879b072e 0xbc4478413f8792 0xe0c5a0833f068e) (w 0x200c39489b3119e 0x129c25786150c26 0xb3c19487fb0702 0x1fa4380879b05a2)) (q (w 0xfc45f3833085e3 0xcfe20287eb0f3a 0x4fe1d3861b027d 0xcc41d486410d55) (w 0x1fac3ce813f1156 0x158c1d28330870b 0x10363f5879d07be 0xc441d4861b05e1)))))) (q (q (q (q (q (w 0xe1445582cb0662 0xf243f5879d027e 0xbc62068adb0fb2 0x1e741cc84490661) (w 0xb5417943858fd6 0x1fec40183810766 0x160425684a91212 0x4fc55a87b711a6)) (q (w 0x1f641e487e90e02 0x1aac1c287c9081a 0x22ac19f86d1074e 0x2dc3f5879d080a) (w 0x10343ec833f0da2 0xb542a9413f880a 0x200c2fb82fb068e 0xcec1c083b30ff6))) (q (q (w 0x1edc48484ad0952 0x2ad417888d30b02 0xc441d486ab15b6 0x1f2409f83f50662) (w 0x1b4420687d9070a 0x101454783c9067e 0xe0209fc7010f36 0xf241ef87d915b6)) (q (w 0xbce152804e85e3 0xf7c3e483970089 0xca43ec83530c82 0xcc43ce82f705f2) (w 0x197c10a8746808b 0x27ac29d807b0106 0x2a8c1df85eb0b5a 0x200c17d87d907be)))) (q (q (q (w 0x1edc25884a90e52 0x160401d82ef008a 0x1b4401980b301fa 0x41c08486ab0662) (w 0xf12022c13f009e 0xbde0578adb07be 0x202c26d833d16b5 0xf7c18e8a15077e)) (q (w 0x1fec40182f50fb2 0x12c425784ab0f6e 0xbbc4af860f0e52 0x42435580850f92) (w 0xbbc17b80fd0b06 0xa0442442fb820e 0xa8c2368728867f 0x60c19f87630b5a))) (q (q (w 0x8a41168747023a 0xbec4608031042e 0x1fa4380879b0aba 0x1aac40686d10fd6) (w 0x15fc2b983130212 0x41c17782f701fa 0x34244d6820e85f7 0x2ff415181ab0342)) (q (w 0x3843a387290792 0x29410b82290c1e 0x16042bd807300fa 0x1f607e857f0ae6) (w 0x1b4403e802f05f5 0xbdc08486ab101a 0x13c198810705de 0xd4a052c045027e))))) (q (q (q (q (w 0x11a417bc7b70952 0x37a17dc319066a 0x23c4244818900ea 0x1e6c255880308d2) (w 0x183c394433f8fd2 0x18f417d833f0703 0x1f4017855d0aa6 0x3f42c0857b1372)) (q (w 0xcc436887010f36 0x424355880d04d6 0x9ba017c04f020e 0xf7c29d83c30cbe) (w 0x2bc56d8b8100fb 0x114052802e85f7 0x4fc083833105f6 0x215c3a3402f809e))) (q (q (w 0x28f40da89a91356 0xf0a022c80d04da 0x1f22052c3bf17c2 0x12a4246856d0c4e) (w 0xcfe3f5879d094e 0x126410b8c791a11 0x202c313851309ea 0x247420487c90856)) (q (w 0x12bc3db87fb0ada 0x351c23287290962 0x11ec022833f1006 0x1e7429d853d09b6) (w 0x16044dc880d0fd6 0x161444585831056 0x116178816301fa 0xbec07e85811212)))) (q (q (q (w 0xbc608381090d56 0x59425f827d1645 0x1c043b181e104c6 0x2720f0c1b50fd2) (w 0x315432d8b870c4e 0x123409b81e104e2 0x12ac23c87291b76 0x118c109835300ce)) (q (w 0x10d42188133080e 0x1b4402787eb0f3a 0x1fec17781630662 0x6840cc8728826f) (w 0x7c41d741a18266 0x1fac3ce84ab1716 0x315464b41e1809e 0x4da19fc7291a8e))) (q (q (w 0xcfc25487b70652 0x19c20e81e11b76 0x1e6c107821300f6 0x1aac36887e90e02) (w 0xc4c19882fb101a 0x230209bc04f0546 0x1c043cd82290106 0x160c2bb86d10fd2)) (q (w 0xbc418982fb01fa 0x424355880d005e 0x13c09f8331020e 0x4dc10b88c083c3) (w 0xc4c3f487010f36 0x160c2bb862905e2 0xbec07e85811132 0x41c36881090d56)))))))) (q (q (q (q (q (q (q (w 0xbc0f08747027e 0xbda19fc04f0662 0x10d4219832908c6 0x1e6c20e833f0266) (w 0x15dc36887e90e02 0xbec07e85830c52 0x203401782f10626 0xcc408381090d56)) (q (w 0xbde3fd804f027e 0x123c19fc4030a79 0x12c419487b6870b 0x351c2318729086e) (w 0x4cc68483851006 0x84410a8237047a 0x58c13682f700f6 0x160c314802f05e2))) (q (q (w 0x41c19882fb01fa 0x7843a3813f009e 0x68415142f78ff6 0x28543ec41a1840e) (w 0x1edc01282f50cbe 0x363a012c4b1034e 0x351c1cb88571156 0x1e7440180250e52)) (q (w 0x2caa012c1630fd6 0xe1657f848f0996 0x943e480851181 0x34241c282170412) (w 0x4dc1508237047a 0x7843a382f70342 0x22cc3f487010f36 0xc4c17781630b0a)))) (q (q (q (w 0x15dc314802f05e2 0x3f42c088990b06 0x424355833105f6 0x4fc02781070da2) (w 0xefc32f8a14804b 0xbd413687d907be 0x200c39487b71a8e 0x9425384af095a)) (q (w 0x4fc19882f105de 0x960178163009e 0xbc01280390089 0xbec07e85811212) (w 0x42435581070662 0x382012c04f027e 0x1784017c07506ca 0x27c404283830622))) (q (q (w 0x147c2c683990f92 0x1fac3ce87e90f36 0x141c08486ab052a 0x233c2c0857b004a) (w 0x1b4405980fd0b06 0x116027813f020e 0xa3c03a80311a1d 0x38e07180e1051a)) (q (w 0x15b40b784af0e51 0xefc4f083011006 0xcf407183d30fb2 0x27c404283830622) (w 0x1fac3ce83990f92 0x233c2c0803b0af6 0x3f42c2888b0b06 0x5bc40141378166))))) (q (q (q (q (w 0x1edc25884a90e52 0x4dc1e480e3066a 0x4243558045101e 0x160401d857b004a) (w 0x41c36880b301fa 0x27c2022c04f027e 0x2ce3f5879d0622 0x1784017c02f0705)) (q (w 0xe643e480850166 0xa543f4879b0b1a 0x42435581070da2 0x16042bd80250a0e) (w 0x4fc07e8583119e 0x1d407040e3809e 0x41c368813787aa 0x16042bd81090d56))) (q (q (w 0x1f220d0c04f01fa 0xbc601281e18732 0x1cc070852701bd 0x247417882d10aa6) (w 0x162c47885f90676 0x1b443f487010f36 0x11408486ab020e 0x13c07e85810af6)) (q (w 0x2cc09f80e30342 0x2ac2fb40e1804a 0x16b45b980e48157 0x1ca41ea80750062) (w 0x12bc2a885e51006 0xb442b6855f094e 0x2ac19d8327065a 0x16042c2857b1116)))) (q (q (q (w 0x1c043cd808501fe 0x42435582950fd2 0x1b4405880450a0e 0x41c07080250166) (w 0x940f0804f027e 0x2b6c20183c4808b 0x13c09f8107015e 0x32203ac04505de)) (q (w 0x19040f040b3810a 0x9408486ab0652 0x13c09f8075008a 0x16341a38ad68193) (w 0xa5419d85dd0156 0x32417e81e1009e 0x41c36887010f36 0x9428381090d56))) (q (q (w 0x160448480450626 0x13c09f807501fa 0x1e6c09b85988157 0x1aac08386d10fd2) (w 0x15ec02283130212 0x4fc03a80fd0b02 0x141c2ec858d0bd2 0x3260278295004a)) (q (w 0x9fa070c3990049 0x3843e48085005e 0x42435587e90f36 0x16042bd80450626) (w 0x1d407e8583119e 0x13c09f81070da2 0x200c2558380805f 0xe403a802f05f2)))))) (q (q (q (q (q (w 0xbe06480ab008a 0xcf41a286b50f91 0x1504204895f0992 0x12ac3ec804f1006) (w 0x31a440580d317fa 0x215c2f581b5040e 0x5143f58b2504da 0x1e74437814d0ff6)) (q (w 0x5d411c40398296 0x1160a287eb0072 0x1df4406823109cd 0x305c0f384db009e) (w 0x6744eb86ab1792 0xe4022817d02ea 0x21ba01cc1450fd6 0x17aa022c14b0f3a))) (q (q (w 0x316a03ac0c70196 0x13a43be40ab82ea 0x2ac36887eb03e6 0x203c0a5804500ea) (w 0x31b444840ab8072 0x8ec3be8aa5101a 0x203c10b823703ea 0x1f641e981ef0da2)) (q (w 0x342447b85eb01a2 0x1fac3ce80ab18d2 0x1b4401c880f028a 0xe60a5804500ea) (w 0x84a022cc711929 0x185c33840ab8072 0x1f8417082f50f92 0x200c05780d30fb2)))) (q (q (q (w 0x12bc255886f0f6e 0x27ec405879d0962 0x32601c800d000a 0x13c5c58c5f04e1) (w 0x1e7410a81c90192 0x5ec00680390fd6 0x323412f40c98156 0x634138830d170e)) (q (w 0x12c468481070932 0x8f41538b910956 0x27ec06d83310546 0x74c5c580c90bd6) (w 0x1e743f580390392 0x34ba064c03914fa 0x32e64b854112be 0x1df4070c04f0101))) (q (q (w 0x2ae05582170192 0x852064cbd9167d 0xd3a01cc0390156 0x38e01c80ab80f6) (w 0xd3a072cd09047a 0xe403d80e5046e 0x3940ba826c81cb 0x15a2072c0390412)) (q (w 0x69c5c58137809e 0x9b43f5879d0086 0x32a021c271015e 0x840d38b89009e) (w 0x12bc25580431686 0x215c0da81c90416 0x1fac3ce80a904da 0x2862054c03900f6))))) (q (q (q (q (w 0x180c0a6862d0c42 0x1f62065c17b02fa 0x203c19887c9017a 0x9a459f8099152a) (w 0x1edc0e981c91686 0x202c25881a3041e 0x5d40bd88030196 0xe43ce80a902fa)) (q (w 0x1ec16340a981ca 0x17ac022820e8197 0x39401c879d1686 0x83c63d8c68808b) (w 0x1fac5fe8045004e 0x38c05480e50072 0x1160278542804f 0x1ec0bd800d0085))) (q (q (w 0x83c0e480270072 0x28f4684403981ca 0x5140718bfd183e 0x2a4013817b0072) (w 0x1ba4235402781ca 0x1d9c111874e8073 0x2a665f85648087 0x174c071c89b0b0d)) (q (w 0x2fc07e40e5837e 0x22c10c821f04ee 0xb1c0408445109e 0x20614a804f0a66) (w 0x151440580591021 0x140414e408b8a8e 0x36f455981de817f 0x2aba0cec27104de)))) (q (q (q (w 0x10520d0c1af0362 0x20c07f41e18106 0x81e25687fc83e7 0xd32105c06b15a9) (w 0x17b211cc2a503da 0xe9c03f42218442 0x57c151407f8746 0x14661e805082bf)) (q (w 0x2841518bfd0316 0x8244a780210392 0x84412805084bf 0x2ac104825f18f2) (w 0x7240ea884a8043 0x97e204839080a3 0x13c09083330f0d 0x46401082b50566))) (q (q (w 0xe6404e402183a6 0x74c0108929013b 0x203c17386d08043 0xb9e1b5836084ff) (w 0xcfa178cb8b0545 0x676138819d08e2 0xc7c0c8846f0935 0xa8a17bc53d077e)) (q (w 0x151c29942fb8412 0xe0c0b785da85fb 0x1fa43e4879b1006 0x160c467810f1016) (w 0x213c6a582fd01f6 0x28a418880fb0b5a 0x129c22780af0ac6 0x240288997095a))))))) (q (q (q (q (q (q (w 0x1ec6db82e70906 0x24c04c85f50032 0x72400582f1003a 0x253c0ea802103a6) (w 0xbda173c2fb0412 0xb9c50a83df137e 0x2640ea85f503a6 0x24e17d80210126)) (q (w 0x67424189970011 0x794083809301ae 0x74c0ea82f105f6 0x253c010800b0392) (w 0xb3c1ba40218412 0x8601080aa8127 0x2720cec3ed16e1 0x24a40e98021000a))) (q (q (w 0x91465040218156 0x84c64e84fc813b 0x7540508245013a 0x303204ec0210392) (w 0x2d7c55d40ab8742 0x2ffa173c5070482 0x72178c15709aa 0x1ec20042f78802)) (q (w 0x9fe13f87b685f7 0x31a217ec73717cd 0x84c1088bfd028a 0x14f460e830e861b) (w 0x9c46bd8a4b02a2 0x9041518125095a 0x7c45fe837882a3 0x84c1088c21028a)))) (q (q (q (w 0x32c06d82410a0e 0x4cc0ff801c8627 0xcce27783ae8653 0x1b3a071c0e30a15) (w 0x16b219ac0e308aa 0x1e4362433b9af2 0x41c0f2434f8d16 0x32c194821286eb)) (q (w 0x32e18980db0482 0xc4e684854b1869 0xca611e8d8b0425 0x1ec099814505ed) (w 0x57c66442f78652 0x8f409382f717fe 0x151c19a876282bf 0x38c3de43298676))) (q (q (w 0xca425487550d86 0x1ec0838c7b003a 0xbdc1098bf1036a 0x57e11e815f0196) (w 0xa9217bc54d0f6d 0x65a0afc23d02be 0x183a194c01d1322 0x12a4258801d1322)) (q (w 0x280408386d5016a 0x183a19ac54b0ece 0xa9419dc1071702 0x12c41a9801d02da) (w 0xce419a87630952 0x57e065823d02be 0xcd62548d470675 0xcd466d88b10711))))) (q (q (q (q (w 0x7425483530ec6 0x71c36a43358662 0xca42d388eb0a3a 0x12a419a854b0ece) (w 0x71e06583390962 0x1d8c40781071b35 0x306440f8ab28653 0xa9440183291b76)) (q (w 0x12c425484ad003a 0x71c120815f0f6e 0x12b45f98c188653 0x306219ac2411b76) (w 0x5b45e087b5094e 0x2dfc559860f1b3a 0x36ec19a875506ea 0x71c120815f003a))) (q (q (w 0x2ff40f38cb8866b 0xcd425584b10482 0x35e20afc1c702be 0x1b5c05a860f0952) (w 0x12c400e82a5020e 0x151c0af82f70ed2 0x32c0e382410652 0x30d42a2870e8197)) (q (w 0x71e28e834e82bf 0x204a194c4a30195 0x71c66b43358116 0x213c2de41c781fe) (w 0x30c30c83b28677 0xcee4b183450676 0xcec34a8a470ead 0x22cc6a2433b803a)))) (q (q (q (w 0x41c361851d0b0a 0x1d5400e80cb093e 0x36fc65c434f8652 0x32c1a7888d1246) (w 0x15143dd43298652 0x17421bcc0db069f 0xca21c0c56910c6 0x142065c0cb094a)) (q (w 0x2acc6c68c550906 0x31cc63540518482 0x8410781450296 0x9044a78bfd061a) (w 0x36c25883388297 0x35a186c0cb0296 0x14f455f881907be 0x5de0bb818d0dde))) (q (q (w 0x152c1e586ff0d55 0x1f341a280b28653 0xb3419486af1022 0x2ce0578107061e) (w 0x1b5440889a30f99 0x152c34383ca861f 0x2cc29d84db061e 0x41c19883890416)) (q (w 0x32344ec804d036a 0x9b442b82710412 0x8fc45b810702ee 0x12b44ed8621033a) (w 0xcc46dd823d0626 0xc4c4ed80eb01b6 0x36c1988dbb047a 0x31542548c96809b)))))) (q (q (q (q (q (w 0x36ec256804d0546 0x32c06d83390662 0x84109404d861a 0x3ae1208bf10167) (w 0x90427e84391855 0x2a9c17587aa8413 0x544200869d010a 0x6440c589970a7a)) (q (w 0x8246ca82a3033a 0x253c186801d0042 0x3ac09989290482 0x842010c0cb009a) (w 0x74010815185f6 0x3ac0998241061a 0x542010c0cb009a 0x3ac099802103aa))) (q (q (w 0xc3400e804d0482 0x206464840218196 0x322c2528b650942 0x253c662809d0422) (w 0x32c0108c3f01d6 0x23fc622404d8482 0x1346bf8c6b093e 0x253c0758c3f1916)) (q (w 0x13601080cb0482 0xde204ec49f0041 0x546010804d0946 0x840a884a30f79) (w 0x22dc6348a9282a3 0x2d8c04e81511892 0x8447f80210196 0x34c42518cb8813b)))) (q (q (q (w 0x27411e82370042 0x128c1bc87bc813b 0x2760268021013a 0x9b46c681771525) (w 0x2d9462286e30a42 0x75424f84a1094a 0x32c010804d013a 0x1b8c0ce8a368043)) (q (w 0x494536851913a2 0x1e1c3d884d11526 0x12842518b6506da 0x754010849f094a) (w 0x1be41dc8064809b 0x286424a853d157e 0x27ea04ec1d50d0a 0x35a2014c02b0052))) (q (q (w 0x319c47a40238046 0x105c21e864e8057 0x310410a8abf11b6 0x1882065c1d5000e) (w 0x75410a843d08ee 0x28641de8d1282a3 0x8e011802903aa 0x303c29e83f3170d)) (q (w 0xd5c28c82550dc6 0x33d46da84b30046 0x32c0a7800910ae 0x286410a8159157e) (w 0x84426881f5084e 0x138408a400983aa 0x32c02680210012 0x54450c82b7042a))))) (q (q (q (q (w 0x68c42b400983aa 0x260ea82150012 0x2bc03d8021026d 0x1dca004c009157e) (w 0x1de43b8877f0c46 0x97c3bf40238ef6 0xa6027877b0ef2 0x1a22026c12b1605)) (q (w 0x2cc107411587ca 0x4de0a382450167 0x275a0a3c4251b69 0x48c027402b8056) (w 0x53e003830a8247 0x13a0a8c54f0539 0x76c027417788a6 0x76e2108aa88347))) (q (q (w 0x6e20b9c32102e5 0x5840e141b98a8e 0x82e240804e8387 0x171a034c00d00d1) (w 0x151c308420f8256 0x3e604280f8842b 0x1be211fc2af0bb5 0x1d0417e411b8236)) (q (w 0xa54027829c84ab 0x3fc2bf85cf04bf 0x5de0bb8330853b 0x14c217dc5450b55) (w 0xd4c6a142fd8a92 0xd604b80348617 0x302a186c12b0dd9 0xf7c5c3430f820a)))) (q (q (q (w 0xa0e1418b488653 0xf7c514836b0e3d 0x189c0108327022a 0x4541ef88c3119a) (w 0x276c310809c86d7 0x276010832709fe 0xa9c11b81af02bd 0x353a1b6c331054a)) (q (w 0x100c1b643798a8a 0xf7c06d83311892 0xde60848378870b 0x6d405a833d12c1) (w 0x1d9c4c880a5066a 0x8dc6228b5114da 0x53c08386d5186a 0x201c25283270f9a))) (q (q (w 0x1ffc6b2849f0c42 0x841c281090d5e 0x125c06d83310942 0x189c1cb8c4908b2) (w 0x35943e687a50fe6 0x128408486af0ffe 0x101401080db0662 0xe14202414f870a)) (q (w 0xe4643389168713 0xe8606d84a10661 0xc745f684090669 0xe5c5f1831f08f6) (w 0xc9c1bc8c490c4e 0x20043d487f70042 0x1da41c283310742 0x101406d814f0a8a))))))))) (q (q (q (q (q (q (q (q (w 0xe1445989b30722 0x15143b48331096a 0x161431a80db029e 0x41c36b80b501fa) (w 0xe1419884050ed2 0xc7606d814f0a8a 0x151418e849f1011 0xc7606d8331029e)) (q (w 0x1164622849702bd 0xe5c252849f1892 0xc7420283790c4e 0x15143fb87a90742) (w 0x841938331029e 0xaa0a7c38501b6 0x189c4df826d09ea 0x312424981e318d2))) (q (q (w 0x8419384a1013a 0x14f429d88c3119a 0x53c03e80d1070a 0x9b432f8a288057) (w 0xc4c0a389db033a 0x14ec06d8021064e 0xac0a783850a7a 0x11d408b8af4813b)) (q (w 0x31cc27d894d09ea 0x841938dbb0392 0x45e29e853b1186 0x8f408f8c890cb5) (w 0x3440158117013a 0x53c461807d01a6 0xcdc012402b870a 0x36c08bc021013b)))) (q (q (q (w 0x78e3448a28828f 0x53c0a3849f06d5 0x63c16786a6847b 0x3124378431d8882) (w 0x71c2c188cf063a 0xd5c1d582ed1b06 0xcf411e887f0092 0x128424f862103c6)) (q (w 0x424083802b028e 0xe140a78021064e 0x12841bc402b8712 0x1f7463783fa8093) (w 0x1f7a0a3c8150daa 0x17820a7c7dd0a8a 0x20020f1c3d1079a 0xcc2a982d30942))) (q (q (w 0xe3c04c80971142 0xed4478833d0696 0xf441e68909059a 0xbd40de8581123a) (w 0x1b5c40480b7165e 0x15143d3870d0fea 0x41c010849f028e 0xac06d814f0662)) (q (w 0x286414087688067 0x10a408e862101be 0x16c16c8031045a 0x179c2ff800100aa) (w 0xaec0f1833d0bfa 0x15ec48483b50b16 0x160448e83d1079a 0x2dc59782f5037a))))) (q (q (q (q (w 0x1fd435886d71012 0x51c2a287a70e1a 0x840198335093e 0x53c19881070212) (w 0x61be802b01b6 0x41c2a2849f028d 0x8406d802b0662 0xc402488148063)) (q (w 0xc9c06d83310002 0x22cc2db40018042 0x190435440318b0a 0xce56982cf05ea) (w 0xcc3ab8a810f8d 0x286400e81b50062 0x2d9425284a109b2 0x160444c80b70042))) (q (q (w 0xc659785851116 0x1ab404284a10c71 0xc9c19e80310f96 0x2cbc2c188cf0042) (w 0x1f1c56c86a88063 0x242401883b505ea 0x8405b8b2f0b02 0x234c2508cf68063)) (q (w 0xce01086c50d16 0x1a8446984a10ded 0x8401980310f7e 0x9408381090056) (w 0x127c04e40318a96 0xc601880338042 0x401580650a79 0x1260188021064e)))) (q (q (q (w 0x402487a10df9 0x312409840498062 0x125425c8c170c4e 0xc400080490926) (w 0x1fbc03285368093 0xc40248427084a 0x84193802b0002 0x18aa018c54b004a)) (q (w 0x1bc46a68ce101f2 0x29b45b082a28093 0x4c431340559832 0x15f46988055046e) (w 0x425084a5116e 0x154634825080ab 0xc9c2528035116e 0x34c4083802b0042))) (q (q (w 0x210a01ac4a10002 0x161445984910676 0x1efa02ac01d038e 0x1ec665863112c6) (w 0x1541e489ad041a 0x233c45981990266 0x31140e385830b0a 0x12411b88ff003a)) (q (w 0x34c42508c49006a 0x4240158021064e 0xc425f8001020e 0x962a580250066) (w 0xc605b81e30379 0x1634018849f100d 0x1b543ee8117096a 0xa5401287a30fe2)))))) (q (q (q (q (q (w 0x147c083802b0042 0xcdc01040018002 0x600080da804b 0xc63b385450ed1) (w 0xdb2019c0011245 0xd606d8001111a 0xeec24f8cdb1961 0x15645b8db88093)) (q (w 0xd46df8d4d0092 0xcc31a888d0056 0x152c36840018002 0x152c3b3402b8daa) (w 0x27406d40338ec6 0xbc2000c0210002 0xd609380010482 0x522024c1450039))) (q (q (w 0x412084511992 0x25e173800080b7 0xba01ac05b0069 0x2afc104405b804a) (w 0x2cc03d80af0422 0x9042d780ff01fa 0x1b4206dc0210002 0x2f0207cc6d70a8e)) (q (w 0x2ff45ff82a31b3a 0x3ac120812b024a 0x12bc42c40eb8002 0x4fa08bc001024e) (w 0x7940004131866e 0x2e041428380828b 0x943688763101e 0x41c02d80010482)))) (q (q (q (w 0xcdc06d4025828a 0x4cc0cc85a711d6 0x94059814d003a 0x840a280010482) (w 0x40a5805081b7 0x2012c0db004a 0x2ff460c40519566 0x207c01a8859012e)) (q (w 0x14f206dc0010482 0x6441388a4b0652 0x13e404b8d3317fa 0x36c059815b02ae) (w 0x9042838b5f00a2 0x146000802506ea 0x55c0a68d9d067d 0x412080b303ca))) (q (q (w 0x7fa028c051004a 0x16e099801d00b6 0xd402d80eb0365 0x25a02dc02500a2) (w 0xd402d8bfd022e 0x94000824100a2 0x3da012c0011566 0x4840104035816a)) (q (w 0x940a280010246 0x8432c82128043 0x48c12081ad003a 0x2acc01281450002) (w 0x16fc1d940018002 0x1a84041873c8043 0x1a541188766804b 0x1eb4061875480a3))))) (q (q (q (q (w 0x330451385bc80b7 0x36e2de80f2812f 0x3ae1ad81d909b1 0x1cc205bc0b70d71) (w 0x88c40640438086 0x1a4a079c7470efa 0x1d3a07bc6a70bde 0x45e02787730cee)) (q (w 0x1da2038c09100e1 0x24649c86bb0516 0x314a0a2c2cf031d 0x232c1c3414783d6) (w 0x354c3db4149840a 0x53604787428297 0x3d607a8001007d 0x63c5be8bc30299))) (q (q (w 0x30343a5414d8706 0x9c20abc7470e86 0xc6c1ec415b834a 0x38614a80e08323) (w 0xfc436586c11155 0x76e0ed87ee83c7 0x1dba0f2ccc11b3d 0x1ed20ffc6c304f2)) (q (w 0x136c2cf420982da 0x223c55c8ca4841b 0x26845ae42138b06 0x1e407a422d8ca2) (w 0x1e6c027801a80f3 0x8de3be87010fd2 0x8f63b783fd0d2d 0x23c59a80b701f9)))) (q (q (q (w 0x3e205bc03f01fe 0x435e42418246 0x94611482310d72 0x1a2a15dc9e500c9) (w 0x7441a6425184a2 0x10ca16cc26f04e2 0x1d7a0a9c15502a6 0x1d12173c7610812)) (q (w 0x20c20042ed978a 0x2f9218dc13d05e3 0x1bec56480a109aa 0x2a43a740a189de) (w 0x418ec77b009e 0x12a400083271172 0x4342728880863f 0x1dd4163837f0b26))) (q (q (w 0x41a4804f0ed6 0x59c0b783c3075a 0x132401485df067a 0x9bc30e81b505de) (w 0x194432b88eb0656 0x1de4204804f0a86 0x74004877f095a 0x1dec1938771063e)) (q (w 0x3ea086c0010952 0x30c4001805d0112 0x1dcc1a2859503d2 0x1de4204810d0046) (w 0x23ac30b8651095a 0x243bf86570a86 0x1dac02781f7064e 0x95c45180190dca))))))) (q (q (q (q (q (q (w 0x12a43bd8771063e 0x2002001c4b10002 0x1e7c00d401988fa 0x16a42d8801c8047) (w 0xcac000804f0a66 0x4258865711d6 0x4360038c108113 0x2afa0f4c09913cd)) (q (w 0x75450c8d1300da 0xca62708090863f 0xe52055c47d0155 0xd0436386c513c2) (w 0x102c2ca833d0686 0x121453885610c4a 0x1b2c2e682fb03d6 0x1afc35986c90d82))) (q (q (w 0x137410a86cf0a96 0x1444286815504a2 0x1bd426e859f0a96 0x1b3210ac6d50a96) (w 0x111429489cf095e 0x42435e801b0d6e 0x14cc35f86b30d92 0x1c1c2a583ff0c86)) (q (w 0x142200dc6d5042a 0x6e36a801b04a2 0x13aa10ac2190cc9 0x6dc23389850982) (w 0x14cc2b585d51366 0xc5c13d860106d2 0xc5c0b4847d05fa 0x14cc2eb8665043e)))) (q (q (q (w 0xbf413d860106d2 0x1fc43d1870908fa 0x1d9c40384b504d6 0x9ac29985d7042a) (w 0x81a0b4c767096a 0x20c2d641b78bc6 0x1ab410ac163040f 0x151c4098a5504e2)) (q (w 0x1d243d087ef036e 0x1cac63081b78002 0x164170421980d6 0x8a407f881111d6) (w 0x42435680830bda 0x202c0da80010e92 0x17b435642198432 0x248c1548217048e))) (q (q (w 0x1d240db880b0342 0x2b1c2f641a18002 0x318a0dbc0010e92 0x1ab405682471246) (w 0x1cac10c81a1036e 0x73c033806b036a 0x11340d941a180c2 0x223c102813d0ffa)) (q (w 0x43a4872b0b06 0x42f687488367 0x2cdc0d980fe836f 0xa8c041812b024e) (w 0x6d40db82291022 0x6840ef81ed0e92 0x2b8c35641b38002 0x40d081df0366))))) (q (q (q (q (w 0x4f425387fc8343 0x16942c1888f040a 0x6ce00087490106 0x213c408854b0a65) (w 0x77e4428926836f 0x151429942199a62 0x6dc40582191026 0x20a407e884f1022)) (q (w 0x6de0848c050342 0x9b210cc1010699 0x6840008749042a 0x68639581b70d5a) (w 0x26dc0cd81350c7d 0x22cc1e8827d0502 0x16140de80971372 0x2e40b688650b02))) (q (q (w 0x43a487050da6 0x1ee404587db096a 0x1d9419a85210946 0x22c24f88048117) (w 0x1d22045c1a10e56 0x3004356800105e2 0x1cac25387fd027a 0xd204bc0010e92)) (q (w 0xd600087490106 0x152c408809719d1 0x1d94395808b1016 0x1f6a045c7db0342) (w 0x68404587650cee 0xe9c2b184048117 0x220c1ee8a36812f 0xa1a0dbc7ef0f42)))) (q (q (q (w 0x1f2c04385250ca6 0x1fb43cf83dd0c4e 0x22c419a85330b76 0x8a43f787a10eca) (w 0x1ab400087491022 0x68404581b7080a 0x1e843f789c70e56 0x6cc40241bd8116)) (q (w 0xd40cb88671a2e 0x43a487ed0f3e 0x14742c288b3016a 0x131a01ac1070da6) (w 0x14742c288b30cce 0x1ab401a81bc8367 0x6843b2872b036e 0x8c29940358116))) (q (q (w 0x1dfc02787ed0e0a 0x662011c72b006a 0xc642434035826a 0x161c44d851c8117) (w 0x106412d85148343 0x6de14a804f0ad2 0x8a0dec4a50045 0x8c400b40238962)) (q (w 0x6f40118c62842b 0x425787148047 0x87e1778a30837b 0x111a123c4a90d39) (w 0x2bec548426b8002 0x167c1ff84db0c86 0x1aac221854b072e 0x1a6c352869d0946)))))) (q (q (q (q (q (w 0x9f635383990d5e 0x1abc35485450155 0x128c35540ab8732 0x1ac4353869d0156) (w 0x91c34e84ad04fa 0x1aaa123c3370157 0x2f3213ec247093e 0x1a2a140c0ab0942)) (q (w 0x1aaa143c1071542 0x13743004247848e 0x9ec1b2852e85f7 0x6fc0dd82350836) (w 0x14341418153098a 0x1984337862912be 0x13741ff85410b2a 0x1b6435885450a12))) (q (q (w 0x1a6434680230812 0xc4434d86a50d46 0x18d20ddc6af0d4e 0x88c13d81c502da) (w 0x1a2a0e2c5450506 0xf241ea8405020e 0xa14528868a85fb 0xc5e35785450a5e)) (q (w 0x1a4c17e821d0835 0x71434b8001062e 0x1434141821702aa 0x1a8c34c868d09ce) (w 0x91c0dd84bf0622 0xe5c352869b0c4e 0x19bc33085330ad6 0x1aa434a854507fe)))) (q (q (q (w 0x1abc14086a704fa 0x262c34b41c58732 0x1a840328405050e 0x175c0e284db190a) (w 0xc9c35885450a66 0x1a540dd86af0c42 0x1aa40558281048e 0x1a9434d862704fa)) (q (w 0xe5c36c8399072e 0x1a9434d82470c4e 0x189c1cb86d88377 0x716352869b048e) (w 0x35b210ecc4f163d 0x10242ca833d0242 0x139c10b821d0046 0x151435486a7064e))) (q (q (w 0x48625286af0d62 0x1514090818509cd 0x1a42090c6af0d62 0x434981ad0bc6) (w 0x48427382170546 0x91c14086a70156 0x1ac42a2827d0376 0x4861cc86af038a)) (q (w 0x101407b82870309 0x1a8403281b50d22 0x290c64284d1094a 0x48426d84dd0046) (w 0x6ec0e286b10a8a 0x1aa41408621048e 0x1abc055832704fa 0x12c45e340ab8732))))) (q (q (q (q (w 0x14e423d89b681ef 0x4861fc86151366 0xeaa0ddcb4f0045 0xfa20e2c49b057e) (w 0x6d466c83eb12ee 0x6940ad826d015e 0x56e25784b1007e 0xb424d82bf05c9)) (q (w 0x236c08d811f0a7a 0x46e679805504d2 0x401f88d30939 0x6d4434802d059a) (w 0x85c04f811b04de 0x56428f88f30002 0x5ec1518cf300aa 0x1540ac815b034e))) (q (q (w 0xa8c10b851f11e6 0x33cc25284b10956 0xb600084af082e 0x122c51c804716cd) (w 0x105c016817504e2 0xb615382a30002 0x9b405781b50c0d 0x85c0928175073a)) (q (w 0x20da04fc0010e6e 0x1e7426d82cf04e6 0x21c32587950f0e 0x1a6c25784b1094a) (w 0x2d9c3d2809f11e6 0xb415c82b70e6e 0x147c000803f0546 0x13d45e5402d916e)))) (q (q (q (w 0x6ac0d480551592 0x2f22016c02d035a 0x15428d81ad0956 0x1294064409f8356) (w 0xa8c1e086df02fa 0x27e0168001013e 0xb404f81750099 0x33642d6402d8002)) (q (w 0x2e44151824f003a 0x1340b1818d0316 0x136095802d0002 0xa94153841313dd) (w 0x2eba04fc12b0002 0x429e8a391b3a 0x13404f8403024a 0x4451b40c9805a))) (q (q (w 0xfc41ef8b2501ae 0x42416c88ad069a 0x674026812b116e 0x33144ab8b62809b) (w 0x136000804d0192 0x32607f863b0a09 0x10441c984730141 0x42778bc11792)) (q (w 0x286662804d116e 0x458184030699 0x13e408dc8b70142 0x7b46ce82a2823f) (w 0x14e4016811b024e 0x86208dccc5023e 0x22dc08d826d0806 0x2c0433c8b028237)))))))) (q (q (q (q (q (w 0xb466c8001003a 0x28608d80a10002 0x1a9a08dc00108c1 0x324673813d0452) (w 0x1432064c0010802 0x16144158951137a 0x3fc221854b0b06 0x3243a587470e86)) (q (w 0x284016801d19b2 0x128c39c40c98002 0x1a4c3a188d3059e 0x47e00080c9007e) (w 0x160c0b1888f1a49 0x56609e80ff0af2 0x8a42f681b50495 0x47c0ac87ff0d4e))) (q (q (w 0x7406480a1009a 0x3260008cd9005a 0x47e35580870e8d 0x2a4c59f81f11791) (w 0x46e107811a82b7 0xcfa0c5c4a10191 0x2f240ad84f3038a 0xb40c580a1009a)) (q (w 0x46a064c0c9094e 0x28400089ef005a 0x156a016c0c9054a 0x12e402a8a9304d2) (w 0xb2050c1b1093e 0xd4a016c04d03be 0x8b40118a390942 0x2df2026c001007e)))) (q (q (q (w 0xa4c06c80a5067a 0x15c42ae85cb00a6 0x233c28f81eb023a 0x3263f2810f0b06) (w 0x98c05a85570809 0xa5402687d70192 0x4442c08899007e 0x334c0b687e502ca)) (q (w 0xb400e816b0002 0x16144598034809b 0x1e5c1ef804c806b 0x13600e816d0ff2) (w 0x17c14980dd0b11 0x15c42ae85cb068e 0x30c13181eb023a 0x29ec09e804d0fae))) (q (q (w 0x147c14a8111040a 0x1f940b58165021e 0xdf400e816d0f2e 0x223c2c089091132) (w 0xd600e80350b06 0x2d411486531355 0xfc2248a38809b 0x35e468e80350046)) (q (w 0x4f428387e70f32 0x2ec07d85810ca2 0x43c0b281350ab2 0x1e5c3f28d170276) (w 0x7412b8cd302da 0x16201ac04f0002 0x151c2918d47098a 0x22643288263006a))))) (q (q (q (q (w 0x2ec20580fb0b02 0x43c2b085590c4a 0x4f409d813502ca 0x5b43cb87e51a2e) (w 0x400e825719a6 0x30140274035809e 0x21c01f405f8246 0x2e414283991206)) (q (w 0x1fe409e8be70d9e 0x17c3eb84a10d52 0x48c6a081bf138e 0x43a2850700b2) (w 0x200c3f38799009e 0x1d1406189aa80bf 0x1d140df804f0002 0x13205dc04f0002))) (q (q (w 0x174c0418583111e 0x43a281070d9e 0x1363cb87e5009e 0x4f4167866d0405) (w 0xfc04384a10ff2 0x134251891b0f6a 0x13c00087450452 0x1aa2026c7e70f32)) (q (w 0x15146bc804d14aa 0x13c3b0805f1322 0x200c3f387990326 0x4244d586a8809b) (w 0x350448d81b5015e 0x147c016826d04e2 0x1f9c3cc80010e8a 0x300c152405f809e)))) (q (q (q (w 0x201c09189230193 0x13402f88090a8a 0x1360b1804f1006 0xd202fc3990059) (w 0x6cc20085ed0436 0x41c35486cf0106 0x43a281930212 0x17c3b087970fca)) (q (w 0x12d41a985471012 0x2024339804f009a 0x13425a854706a6 0x124201ac7990fce) (w 0x10141e483df07e2 0xd40b680330946 0x5b43a9875d0ce6 0xe6c04f404d806a))) (q (q (w 0x1b7c0e8815d00aa 0xb413682a5054e 0x58c0278001009a 0x27e0328404809b) (w 0x3663d485450f49 0x376097812902bd 0xa6c0d88bcf02bd 0x37431384050642)) (w 0xe5c198892301b2 0x1340b1804f0732 0x1f7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,7896138809285666750528),(4,133603213631566),(7,1026919682631073931),(9,1026919682631073939),(11,1139531660124495928),(12,9298194903193631940710),(13,9150287690829002579996),(14,1425454),(16,50583642456090),(17,1982578),(18,981884784526180375),(19,1080966727188471920),(20,73148646198845036336513074),(21,1117024659453255708),(22,139102583791803),(23,16107184240),(24,1135043458022514746),(25,1117024661466521658),(26,1053913238418612267),(28,576519582752784426),(29,1878041729362509835),(30,131955221250102),(31,14362787926),(32,120958829699211),(33,9150449853955188408377),(34,3408064),(35,121510397894811),(36,100616656707630),(38,9335106431579425464363),(39,1572993),(40,9150422813657874776121),(42,1139513522142937256),(44,136905371951218),(45,981897980947316763),(47,139104932602043),(50,1094496220117393614),(52,66196289524733063027941523),(56,64987511238522682488291475),(58,8855279414832968810608),(60,157244525592601),(62,1139547059864952986),(63,1139539913643409561),(64,3689646088055404552226),(68,13893066935),(69,307042076882518938999410982946),(72,1135009371148263485),(73,103367400792108542871592982),(75,1026941124584145049),(78,136355549028431),(79,1094494570648551584),(80,626470504780319683407395520667),(82,8117553796211801292946),(83,8929210537655454359691),(84,70375925309487),(85,14429650968),(89,1121499123901980838),(91,1288149354558177436),(93,579394930707870578518757171225),(94,38690238431659348105814095),(95,70373106745370),(98,1825580289944514897476308764278790),(100,9187532497134577516650),(101,133603213631635),(108,138555109695617),(109,157244794028188),(110,1135043460908548225),(112,532536),(113,562982392370012182),(114,4612203964823819755545),(115,1121522214183026840),(116,968376736571383955),(117,1094498968694907027),(121,9150666030035837517881),(122,14362820694),(123,96217468903448),(124,1135039057962737692),(125,70730093389668601733439531),(126,2342938),(127,2342934),(128,136902151151776),(134,8929061901823173116039),(136,2028404386284037923462673126735878),(137,1288079524898250777),(138,139104395944141),(139,119859653853248),(140,873796743799586950),(143,8855256894083166822423),(144,5132053776805204168304699088691226),(145,136905372213377),(152,131952133808207),(155,1121499123834757255),(159,131952133808240),(161,10846928735012546469894),(162,1540287703248683087),(163,1000293334364073784938147889181),(164,26297162157928486757777430),(165,8855473096552094556231),(166,12618608887593540706386),(167,1135043460169998426),(168,175929444278332),(169,1612345298024603689),(171,111230326070596810631381046),(172,842229758858485782),(175,9298276004824792498305),(180,614088988508747883508341940279),(185,1090001416650145997),(187,1135039059909247105),(188,1080980472493310064),(191,133603750527158),(192,1053937981860438154),(194,1116998272919207993),(199,188022327492678),(200,32946918352197635927457820),(208,68723436568605),(209,136905372688513),(217,30225580726326077036027933),(219,292766415130648598),(220,4612194984015327404092),(221,1017933926738837618),(222,127005874454574),(225,9298244509317503328425),(227,1288147153655660696),(229,968375087236817043),(230,2312442301262406305528384630046738),(237,139103590596722),(238,1089973376620331187),(240,576510784042360857),(241,139103053611036),(242,119859250954267),(243,1139547611030438069),(244,968389382498607239),(247,58639802162356030840946826),(249,19193585689),(254,6369300608055669179713394143805487),(255,7600923335263932358715),(259,30239724224537),(260,8634004010904221769771),(261,75263528319747411435331713),(262,134698295500903),(265,86747548793258855467769878),(266,1139531660124495897),(268,1121521664494231712),(271,7505387883296789250697935456788507),(272,35737819299865),(275,11437526317883373985814),(281,9298239976027773534337),(282,2028399433919380983149711151349784),(283,1950190592932577327),(284,1026926829926441120),(286,10552465457248419373120),(287,284756435391235138334423597062),(288,9298280497977985343516),(289,8590680093),(292,1121529913448865973),(296,702645112874147868),(298,1121496373512085558),(300,13577871057889954422849),(303,21475369020),(304,1139531666702352589),(309,76473708774696121416556696),(319,76171182126839191989092464),(331,1139547611231715522),(334,4362567702),(335,21475369016),(349,8966113033551817031834),(350,138555110088899),(355,1048598),(363,414381199000559638),(364,8966144546653305307290),(365,7084252354570109820987),(366,76171477315281164759916679),(368,3506304),(371,8634112156672665083962),(372,16174833770),(373,8412710711340798935190),(374,8634112154473641828406),(376,30239724191769),(377,12349341825),(379,1135039061318180942),(381,4612231017211802509372),(384,1121521666239357131),(386,120409610993820),(387,1058466323049865370),(389,931005871798913197877985361976),(390,76473708765659781815255213),(391,14698127513),(393,9150666023438097121409),(394,10552618576337483726927),(397,56628540203033),(398,1053947878403735599),(399,8966135553199758074039),(402,1360214092266954763),(404,76171292577585963893006397),(406,183623744045126),(407,91282533493061179851931695),(408,138555110064257),(409,9335174031211019190449),(412,1117024662808698958),(423,1117005965943611470),(431,981902380739747986),(432,1089988771796639890),(433,1089990970819895442),(435,921139219441970303187357696050),(439,8389140539),(441,16309305557),(443,7158178969948368552070),(445,1103480874954039442),(449,188022327492630),(453,1121528811319795872),(454,56630687948822),(458,1026938926232256665),(463,1117024664419311718),(471,1139544862251368625),(472,9150512907648506642489),(475,5839044630),(477,837768498281513018),(480,626472924439766858985140256943),(487,12885434428),(493,11806479223652350386231),(497,8855473083357954695207),(507,6936831699963000833038843805515782),(508,12765628834750780792858),(510,157236001890329),(511,3383424),(512,3154427926),(520,9335174031210683621558),(524,70373106745400),(527,4722852930459380867114),(535,8486340043502843805743),(541,8120705079),(544,188022327492633),(546,8590467132),(548,1139536064883122370),(549,891425031574052344718489354278),(555,1121528264248836264),(557,8855301932278463569979),(559,1048602),(570,130305953980587),(584,70730204155715732374257722),(603,4722884447410435317786),(605,2343063),(611,32438747480093),(623,76473745663674068514472104),(625,8966176091094298321090),(627,70376865300536),(628,8389140509),(630,9150404801458388541468),(632,7896026202246511738904),(635,76473745659174319862538454),(641,131953543487662),(642,30790016974870),(644,68727597850680),(645,157234122432534),(654,19193618461),(656,16980123805),(661,114852675792886373922201692),(665,3539072),(672,3440768),(673,3408000),(682,13651153631026661179442),(688,15089887040847405711394),(689,1026942225773822146),(690,3473536),(691,125357345972377),(692,8590147606),(695,14499591230488700059682),(696,14794739135668052885538),(699,3449113),(700,25841342136342),(701,3416349),(702,16980517069),(703,3383583),(711,1360143716006092842),(713,4722884455657577693222),(714,576524531696156754),(717,9298212923639857995875),(718,163425616307353245215308726278),(719,66528239034471),(724,3547439),(726,3154460694),(729,226507516026905),(730,19260629034),(733,3547447),(734,157244793782331),(736,8486326530506415587462),(737,1089998668676251814),(738,130873119749151757873496086),(740,14020088512500852293692),(742,563016481593065532),(744,576493741612089370),(745,1288061932712206361),(747,3547457),(752,1824012830304206914),(753,70375656841263),(757,1080944184179867760),(758,30790016974873),(760,70374046384198),(761,3514703),(765,7583834172),(773,3514711),(775,3154460698),(783,986403780672577675),(784,15705358563),(787,125358755643586),(788,3449191),(789,810742502202212376),(793,3984978658960616013862),(794,1974318),(795,8634112159971199967296),(802,1504261105521385542),(803,20268302378),(804,56628540203030),(805,16376553667),(806,47834259308569),(808,3416435),(810,1288131758479073302),(811,3506368),(817,1026942225773945026),(818,1441220604597854264),(820,86445317365402086047965238),(821,157236001693722),(825,1139547610224804000),(826,963870386016673874),(827,8590680123),(829,4722816879120628441122),(830,9150638968851158327395),(831,3800421130838347210777),(832,1878086262939410514),(833,4722884453457749270607),(839,1269888),(847,8590417949),(877,139104530170037),(879,1089973926577488042),(881,9298276039463032750258),(883,576524531696025650),(888,963869287847886934),(897,139104530301109),(903,1135006073687965820),(908,102816082509963),(909,131953609793590),(912,7158178974345274146950),(914,1139531116342124698),(968,11806492703664504242205),(1041,157236270161942),(1043,76472970769799892694384663),(1045,3449209),(1054,3383611),(1055,3481959),(1063,3547423),(1064,166038805536795),(1068,76473745650164369345388712),(1076,8965991420966902775942),(1079,7158178974346683564166),(1085,139104596893867),(1088,995401079087382592),(1093,3481935),(1095,3449143),(1098,116010826260627),(1100,3416379),(1109,1139536064882999490),(1111,599233708074473546525510582444),(1112,16980336800),(1113,3481903),(1115,2072805),(1120,46525008281619256032265559588387078154),(1121,14765744323),(1122,3383607),(1124,58337496888945382551404692),(1126,16980418780),(1127,3449175),(1130,3383639),(1132,8486466157489234174016),(1133,133605830647955),(1137,106114617548960),(1139,76472970792326687528386754),(1140,3416445),(1141,3514655),(1142,109412029908202684592807978),(1149,7342742365850772844723108072390698),(1156,3416411),(1165,1139536064480297120),(1169,132504104575136),(1170,1135039057694302232),(1175,113261912399926),(1181,8486340029205837258813),(1182,14161502355),(1187,16309330130),(1191,16711983288),(1195,1116994424628682904),(1199,3449203),(1202,1094498968963309715),(1203,8486484158686758821927),(1205,12550750259),(1209,3800281511003225972778),(1210,7121280982050149761170),(1212,2170465435547780508135207559380998),(1214,108202661326189092844003375),(1215,9150639008432972570679),(1223,132504104665257),(1224,9150639005139001606187),(1225,120960977158219),(1233,4280162589091381526557),(1236,136355885498548),(1237,544965794837250073),(1241,3481963),(1244,3416427),(1245,284758853980834193189330411567),(1249,46527137994048761343358327244930072586),(1251,1121521666239250592),(1253,1080944184179867727),(1254,14698438810),(1255,13577348635934797389889),(1258,14020088508102268911676),(1259,1026919682631098536),(1268,8590581782),(1271,9150454355355659141272),(1272,136904500150466),(1274,120410617782426),(1282,120960977641674),(1285,1414166021082071069),(1286,76473745663672971553325268),(1290,16980541659),(1291,157236001456153),(1294,9335169524304802873450),(1307,125358017364121),(1308,139104933011676),(1309,12765628834750780792861),(1310,134702725243050),(1313,1099011914909311159),(1320,12953518237),(1322,1139536063071002777),(1324,136903560445975),(1330,132504104542368),(1337,13208413754460270772294),(1341,1396163716999209010),(1346,8633918497494803005611),(1347,9298276039463033012434),(1348,819754099772031030),(1353,1053945129088696492),(1354,599233709255209296722970951818),(1359,14832640184),(1375,133603213631642),(1377,8929061901822569136274),(1380,133603213615274),(1382,1666447868389384242),(1383,131955221332032),(1387,1558314196654506013),(1390,8929215044004330766538),(1395,133603213394067),(1399,9335146996966924705946),(1400,19193847863),(1403,14765531293),(1419,130306826453197),(1420,118211594469399),(1427,29058523178),(1431,19193880605),(1435,1103514961828012178),(1436,1288079527045980215),(1439,76473708765688922161709228),(1440,1540294300586926102),(1441,873796744135131270),(1445,8486470663288824971398),(1450,73450582456316567458594962),(1452,599232499111764944048062873734),(1457,132504104665261),(1468,113262180835386),(1470,188022327492663),(1472,1080966175620202523),(1477,564559297937638673671957897362),(1478,968374537145409671),(1481,864790096045736000),(1484,1080994218401956011),(1487,1139544861848199306),(1490,102816753819818),(1491,1103507265045233832),(1494,131955221282874),(1497,8634062630277010899082),(1498,19193782298),(1500,8929066406522781909138),(1501,86447051503473951885164656),(1502,139104597450929),(1508,1139544862251368620),(1511,869297544567799968),(1512,131956026753114),(1513,15369617521),(1517,5302149146),(1523,1121521664561250461),(1524,16980533461),(1525,990912328639144093),(1532,134704335896755),(1534,106115221545133),(1536,16711688345),(1539,1103511113872875695),(1540,8892199938323725557814),(1541,14698152093),(1542,1657391190910009447),(1546,13208386729564038815782),(1548,599232499111769452597506064552),(1553,126457662546022),(1555,2028374673607142817089751238328326),(1559,9150639029324163661929),(1562,1116991675178483832),(1565,13355924648408021327914),(1569,133603213615258),(1571,16980476123),(1576,1026942225505337501),(1580,76171477310752275358351477),(1588,8412557571359201657000),(1594,9150404784419448447030),(1597,136902151102633),(1600,6715403041492127555638),(1602,1099011914909573335),(1605,68915671629080378624761991),(1612,120410617364555),(1613,968375087236792467),(1617,106114684625049),(1626,9298240005716868702286),(1628,927840490828922958),(1634,139104932995265),(1638,8486484121854260568154),(1639,117657945169943),(1641,8633913996085943459883),(1644,117659959230487),(1646,1035926881885814886),(1648,810742502202245148),(1651,9150620988537844391975),(1653,8966144560948835467414),(1669,1914089222441812010),(1672,1139531664957284528),(1677,16979828889),(1678,4125806661722910743014263376384913609589063714),(1680,13872496542763753201720),(1684,14698422429),(1688,1139543762806513837),(1699,8855491099955487432747),(1700,157235464855581),(1701,138554572914812),(1702,981883686357368922),(1703,9298194958725479071868),(1720,1135026965348057115),(1724,9298212957725321977899),(1747,2170465435547780508135207559438354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa208dcbcf009d 0x46c0af81b10386 0x46e02783311246 0x183430286810b89) (w 0x68c6a683451682 0x18ac66e8087027a 0x1641c58c090942 0x4761e4804f0002)) (q (w 0xb542d188cf07ed 0x4f4043867f0332 0x1d3401f87f51002 0xbda0adc04f0002) (w 0x5ae256815f866e 0x23041fc89090ae9 0xc4425680af05ee 0x27c413880870dae))) (q (q (w 0x1ac43ef8be70942 0x1e9c3fb87a90e9a 0xea41e480010fea 0x4fa0c5c04f042e) (w 0x43c0c585470942 0x401f803502de 0x58c02680fb0236 0x15ca09fc04f05e6)) (q (w 0x3e44608203118a 0x1d1c355811f07c6 0x13c00087e90f36 0x476491811c823f) (w 0x43c18883ef023e 0x401f803502de 0x13407d811b0752 0x13c179821702c6)))) (q (q (q (w 0x47c08e8178823f 0xdc40278001007e 0x3ec08d83a50752 0x56a08ec163009a) (w 0x1ac43ef89f10622 0x4742a387f70f52 0xd40b7810f027e 0x13407d811b0752)) (q (w 0x251c2b1411d82c6 0x1b7c138864b008e 0xe940278001023a 0x3ec08d82f30a32) (w 0x13c1538163009a 0x58c027811b0202 0x1ef2023c405009a 0x151c3a340fb869e))) (q (q (w 0x46e02780010e9a 0x4762dc860b1681 0x86c11281c11b4d 0x21c08e8203040a) (w 0x4f40b687510eb6 0x1a5412782f2823b 0x271c3ac804f023a 0xc402c87530eba)) (q (w 0xfa08ec16d0ebe 0x128408e811f8732 0x35e401885470ec6 0x4026804719a6) (w 0xc601a816d009e 0x1e72023c05f009d 0x37a026c7a90a8e 0x172c03980b10522))))) (q (q (q (q (w 0x1ce10d857112f2 0x2c63f485470fe9 0x336406fc0830155 0x5ac3248800823b) (w 0x46c08e802f0a8e 0x13c0848001008e 0xcdc19c402f8062 0x564406839f095a)) (q (w 0x152c3a5413f9356 0x56602780010e8e 0x2bc0ac811d027d 0x9b413880ab036a) (w 0x4240178331005a 0xc40b1804f0002 0xa5403985ec805f 0x59c0b6810f009e))) (q (q (w 0x100409d81350a8e 0x20c07f85810af6 0x7e44e189f080e7 0x10042c1857700e6) (w 0x1a5435d808301fe 0x351c0198109020e 0x1d6c3a9875d0ea2 0x13c000802f19a6)) (q (w 0xd40b7816d021e 0x12843af402f8062 0x160c4478203027a 0x1a544c8822901fe) (w 0x64c02781090246 0xbc018803502da 0x4ee4b585ec80e7 0x30d209fc07302c6)))) (q (q (q (w 0x2d8c0b18ac9131e 0x56e027802f00e6 0x339c3ff84090895 0x8c250804f0002) (w 0x160c31484b502b6 0xbc10b822901fe 0x59c10d85610c5e 0x43c09f8225006a)) (q (w 0x43e01780310246 0x1fc209dc2290275 0x58c087813b0246 0x43e0398031005e) (w 0x4ee01781230061 0x42435885450d5d 0x424055413f809e 0x4ec09f802d02b7))) (q (q (w 0x13c0398031021e 0x2d8c05082a280e7 0x12f424986268143 0xa845d2825302c2) (w 0xb413880a1021f 0x48c3a585450e9a 0x439b87410212 0x13c0008731009e)) (q (w 0xfc041815a8143 0xbc0508073011e 0x58c01a816d0062 0xbe02780010326) (w 0x48c0848001021d 0x2e9a018c04f005a 0x6c40d78bbd084e 0x25cc66e4035809e)))))) (q (q (q (q (q (w 0x85c0f68c090942 0x6c40da802f0002 0x1d2a039c04f035e 0x20c050c74d0a8a) (w 0x4091813f0b5a 0x1cc152810f809e 0xd6017804f006a 0x29ec10080df007d)) (q (w 0x40cb85a3111e 0x4742d64073809e 0xcc408d8c01023b 0x4ee017804f0002) (w 0x140c0ee415b806a 0x58602780010666 0x41c0b3c4c70055 0x23240b3416b809e))) (q (q (w 0x57403580610626 0x5ac152897503da 0x13c00081610066 0x56c01a802f0326) (w 0x41cd89ee80d7 0x4720aec04f005a 0x40ac815d0212 0xebc0f88399009e)) (q (w 0xbc027806b005a 0x22ba01ac15b006a 0x13c00081dd061a 0x40ee805f03da) (w 0x28e2035c1ed009e 0x1cc0ac411d8806 0x42410b802f023a 0x2ac278415b809e)))) (q (q (q (w 0x1cf4057807c82bb 0x19a45978bb50e62 0x13c00081070d72 0x26c5778b4a80fb) (w 0x60402580050576 0xb401881d904d2 0x1644ab84a1116e 0x4084806b097e)) (q (w 0x2d41334031809e 0x160444c80310e62 0x1cdc35c873900fa 0x164251815d0bda) (w 0x41c03584bf02b6 0xa9c15182170212 0xbc0c9804f0002 0x282018c035036a))) (q (q (w 0x13c000813f0bda 0x48c039811a8097 0x85c02781090096 0xbc02782a70546) (w 0xc60188035036a 0xd640085470ff5 0x12e02780010141 0x183a035c3df0785)) (q (w 0x1ffa039c1e5005e 0xa9a04dc8010a8a 0x286017804f021e 0x337209fc0830d29) (w 0x43c0d781b10202 0x13c250802f0142 0x4f40808c0882b7 0xbc050810f02b6))))) (q (q (q (q (w 0x13a0aec04f0002 0x30ec6a640c98192 0x13c0d181011972 0x26e402c84090946) (w 0x3240ad81950b42 0x43c0d781b102ba 0x166017804f0142 0x3264048545100d)) (q (w 0xb3c011809f007d 0xbd461d832d0812 0x27e0278001075a 0x1024080c4d90045) (w 0xfc0a2897d067a 0x53c20283dd0c4e 0x17cc25180fb013e 0x169c4dc88cf0c52))) (q (q (w 0x26c2c785a10b46 0x43c01880010c42 0x37402580d9005e 0x32402780a1035e) (w 0x1e1a025c4a100b2 0x81c39c40598946 0x13c51b869d0002 0xbc251805907da)) (q (w 0x128c3d840598096 0x81c34e405980b2 0x439c84050212 0x128c02c804f005e) (w 0x26e6988a9280b3 0x27e09e84090c65 0xa9c151810904a5 0x3314050c04f0002)))) (q (q (q (w 0x36638180c9809e 0x6bc67084c70775 0xfc4032802d01b2 0x13c29e870307be) (w 0x16419384b901b3 0x259a06ec04b005e 0x33642bc849105ae 0xadc19e84a1146e)) (q (w 0xfc4032802d09a6 0x13d436d8a150792 0x13c018802f0002 0x12c45b8059064e) (w 0x36424980dd0142 0xc9c0278cc5005e 0x12a06cc04b00b2 0x344402740c98192))) (q (q (w 0x2e409040dd8096 0x1b040c0826d0ea6 0x64c00887990f1e 0x2e602c804b0062) (w 0x48450e80bb0d51 0x12c66284b50186 0x26ea05dc059009e 0x1f743ea86a10452)) (q (w 0x405d873d0fae 0x11ec027804b198a 0x1cc404f875e8177 0x28dc05d8a930ec2) (w 0xfc429a80b90942 0x406e83c907be 0xc40178193009e 0x124c24a847b084a))))))) (q (q (q (q (q (q (w 0x36401180c90096 0x23ac06d409f8972 0x14841ef81970b4e 0x12c04d802f0a7a) (w 0x27c02781930062 0x7cc03e409b81b2 0x169c66c88eb0156 0x3314000819b0af2)) (q (w 0x71a04fc04f0212 0x144a05cc1f30156 0x12842338743085a 0x14f429d847b09b6) (w 0x1d2c0d882a3042e 0x2ee0278001198a 0xf241ef8a3b0e79 0x24244dc882b0176))) (q (q (w 0x1f435c85810b06 0x33140008107013e 0x43a282a7009e 0x6c40258059005e) (w 0x230a025c04f0136 0x2994027405987be 0xee17c803a80fb 0x49454985b50171)) (q (w 0x41c08481930062 0x26c025807d009e 0x14840b3404b805e 0x4941268a930066) (w 0x12c018802f0326 0x255a03ec04f0546 0x9b4549887b0a32 0x28204dc04f0002)))) (q (q (q (w 0xa8c50a81f50a32 0x1484039409f809e 0xa9c084809b013e 0x1f4018804f0546) (w 0x2a1413640738326 0x30040f9868a80fb 0x13c000802b0d72 0x1cc4600813e8057)) (q (w 0xce02780010066 0x3fc019802f098d 0x169c475804b0056 0x1cc03e802f032e) (w 0x13c29081930062 0xbe04e83388057 0x200a018c04b0275 0xc2019c8090a8e))) (q (q (w 0x5fc14b402b8056 0x4b418940318002 0xbda025c12f0252 0x4b411940738262) (w 0x1da203ec12f0252 0x52204dc7630a8e 0x47c04382cf068a 0x1640df813d0f1e)) (q (w 0x13401187950f0e 0x127c26c84a70952 0xae4015875312ea 0x439b8015056e) (w 0x17c0264059809e 0xac0278059093e 0x12a4039404d8d36 0x13433940598056))))) (q (q (q (q (w 0x127c02c88b700b2 0x7ac68e404d8056 0x104410082630046 0x223c05a81b302ca) (w 0x1a5435388990ca2 0x4d409e85810b06 0x10045788547005a 0x249401f8cd90b5a)) (q (w 0x2ac346868b0d56 0x434986990d46 0x41c283802b08ba 0x1660268123009e) (w 0xd202fc4a70055 0x421740738636 0xf7c27b4087809e 0x1b044d1878e813b))) (q (q (w 0x14f426d848d13e2 0x100c01588b70a76 0x6fc1cc803f013a 0x445b80310046) (w 0x1cc0238087020e 0xac091805f00b2 0x24ba018c04f009a 0x13c000802b0952)) (q (w 0x13c00080310e8e 0xaa018c04d0246 0xbc40ac4047893e 0x1aaa026c02b093e) (w 0x134357849f0a96 0x1e72026c0310056 0x11743d2854b05d2 0x4f4253839e80b3)))) (q (q (q (w 0x11c015804d02b2 0x295402740318062 0x164018804b0662 0xc460080470056) (w 0x1294017402b809e 0xbe015801d0962 0x333a018c02b0c69 0x2d0401f404781be)) (q (w 0x208c1dd404b8732 0xb4306884f03ce 0x402383990096 0xccc01181a918f6) (w 0x740178c01198a 0x2a22025c04f0056 0x6a463d800103ce 0xac00e802f198a))) (q (q (w 0xba025c04b009e 0x12c400e404d823a 0xcdc3aa802b00b3 0x11c32a82130ec6) (w 0xf04011824f198a 0xbc00082a3009a 0x7402582a7020e 0x1ce2025c04f0056)) (q (w 0x4025871b0962 0xbc662802b003a 0x84c2e9404b809e 0x1b1c01287590d42) (w 0x9602780010e7a 0x8c01285191429 0x238c0d4804d0782 0xbc600804b0002)))))) (q (q (q (q (q (w 0x13c015801d0a42 0x9428c8bc8804b 0x96027802f198a 0x1ac0df86511599) (w 0x136c06a80230b02 0x4c26f8d4d0ba6 0x33841dd8bc9001e 0x2ff402a862b1512)) (q (w 0x22dc0f38521004a 0x12c6628c7b0002 0xac00e802f1802 0xac00e84ab009e) (w 0x4e255801c801f 0x13a012c6e30045 0x5c401d404b854e 0x26c05a8bdb0222))) (q (q (w 0x80c13681390282 0x160c282888f036a 0xcc17b80ff0b02 0x5dc0c184ab0962) (w 0x2c4015801d042e 0x90408d8109008e 0x13c025802f020e 0xa8c0078031006a)) (q (w 0xac00e84af009e 0x6a40bb8a508067 0x13c0198031001e 0x7201ac02b003a) (w 0x12e015803b895e 0x8cc01784570491 0x6ac018800f0352 0xac00e804f0066)))) (q (q (q (w 0x12c46a7404d8096 0xa94105809b01ca 0x41cc83a9124a 0x6a40bb811b005e) (w 0x13c019803501f2 0x3c018802b003a 0xce02680230096 0x74019819f0545)) (q (w 0x203a01ac04f0056 0x2264132828502be 0x46c023850b0b02 0x5d404d80b502c6) (w 0xd40bb81070482 0x3004019807d0432 0xac00e802f001e 0xac00e84b1009e))) (q (q (w 0xae347800f8062 0xb1a017c00f0889 0x3c22f4031801e 0xd604780308067) (w 0x1d8c3be845b0889 0x3c121404b801e 0x13e0078298809b 0x165202acc2f1005)) (q (w 0x17e007834509ba 0x1ce3b18a730ebd 0x8a03ec3570045 0x134c0114087899e) (w 0x27626b80228137 0xd8a04fc8690045 0x3c28640a1897e 0x2c6007850e8157))))) (q (q (q (q (w 0x8a05cc3510045 0x12fc1b040bb86aa 0x3561ae80228193 0x14b206cc4cd0045) (w 0x3c29740dd801e 0x3960ea802281bf 0x8a07cc4bf03b9 0x12fc4d440fb83ae)) (q (w 0x4465438022821f 0x17c208dcbe90045 0x3c1ff411d801e 0x48600784e6823f) (w 0x1502091c00f0a65 0x3c2a14125801e 0x4d600782e08263 0x15a209cc00f0ac9))) (q (q (w 0x12fc56e413b801e 0x5060078682827f 0x8a0a2c3730045 0x12fc5ac414996aa) (w 0x56625f8ac2829f 0x8a0adc00f0b25 0x12fc5dc415d95ce 0x586007859482bf)) (q (w 0x31620b2cc850045 0x290c0114167897e 0x5b615e802282d7 0x17420b7c4bf167d) (w 0x33ac0114171801e 0x5e651c802282ef 0x27a20bfc00f0bc5 0x12fc60c4181801e)))) (q (q (q (w 0x62e27180228307 0x5ca0c6c9650045 0xb740114173897e 0x29e25f80a6832b) (w 0x8a0cdc8db0045 0x3c25b406580ca 0x68e25f85c2833b 0xcba0d2c4bf1529)) (q (w 0x283401141a7801e 0x6b625f8b368353 0x7820d7c00f0f21 0x3c05e41b1801e) (w 0xe60078038817b 0x107a0d9cabf0045 0x3c34f41c1801e 0x2600480228387))) (q (q (w 0x8a014c4bf0051 0x3c37340cb8196 0x2fe00780be838b 0x10620e3c2d90045) (w 0x3c29541d1801e 0x75e007867683ab 0x8a075c0eb0045 0x3c33d41d98652)) (q (w 0x77e621802283bb 0x8a086c4bf0219 0x3c0544023863e 0x2a622d8762801f) (w 0x7863bc88fb0ee5 0x9c20f3c5cf053d 0x2c20f5c15d06ee 0x70439c40b189ba)))))))) (q (q (q (q (q (q (q (w 0x4e42048d0a83e3 0x7e63d987b503eb 0x26cc0e08ccd08cd 0x7c43a242018272) (w 0x80e084804683e3 0x2162103c4431829 0x1d042244127824e 0x2a7c399420b8e6e)) (q (w 0x14242e682170516 0xe643a5820b0e9a 0x1d0a105c6b90792 0x58c3a281f5095e) (w 0x43c23d8a3d180e 0x51a087c53b0a7a 0xbec1eb83d50bc2 0x1d1a0a3c15503aa))) (q (q (w 0x1cfc3a28147094a 0x12ac3a687350dba 0x47c330866f0156 0x43c3a68c750a12) (w 0xe643a5820b0d72 0xcc2d48850821f 0x43e087801d0246 0x1ae20a3c185002d)) (q (w 0x43e08787310386 0x4fa0e1ca05027d 0x4fe162830307ca 0x55c19b84ad0e71) (w 0x15f429e874708f6 0xea41d38a371156 0x47c32187370e82 0x1a4c05180e082af)))) (q (q (q (w 0x4d43058b4102ae 0x28e087803f0e7a 0x2d0405188270e65 0x1d0439e81350c16) (w 0x28e087803f0e6e 0x8540b98a370d25 0x1cdc3a0874b0a7a 0x55e05183df021e)) (q (w 0x14f40b98a3719b1 0x28c1ef87370e82 0x142c39841d5821e 0x55c4758733005a) (w 0x75408786b9026a 0x68c192823e82af 0x16a416682d10706 0x48c1db87430c16))) (q (q (w 0x1d141c68517026a 0x5cc09f87390a6e 0x55c4f883010622 0x28c1ef81c303aa) (w 0x1cdc3a086dd0e7e 0x4ea051c10f007e 0xe0c19e83c3015e 0x1d0439b89f107ba)) (q (w 0x4d43058b410e7a 0x43c52c810f007e 0xf4c04b873c827f 0x25e39b87410b92) (w 0x25c146828f0469 0x21427487330212 0x1ae436e873f19b2 0x198405581550cde))))) (q (q (q (q (w 0x43c01f8c75023e 0x1d3409f874b0a12 0x159a04bc0310146 0x28e04b87370e82) (w 0x13742e4819101b9 0x28c52881848157 0x25c2838509042e 0x37666c80308147)) (q (w 0x28c3a583990752 0x43e1cc80dc8147 0x101408381470e65 0x1d34087874b07e2) (w 0x1d3468d80970146 0x49204bc0970146 0x30407e40a3919e 0x1ccc0c280e08183))) (q (q (w 0x4fe6288af6821f 0x1cdc3a080dd021e 0x774252871081bb 0x1ccc39a86dd0e7e) (w 0xf844c9410f820e 0x1d042b380dc828f 0x43c06ec2550e6e 0x1b7439f81dc821f)) (q (w 0x37408387330e6a 0x1d1c49784b10e22 0x78c29f40dd821e 0x55641f8138821f) (w 0x5da0abcb270245 0x5240dd819b00ce 0x4441ee826080cf 0x51403e83990c4e)))) (q (q (q (w 0x52603d813a828b 0x1ae20b9c2170cc9 0x3845c941858a3a 0x66e19b87ea8323) (w 0x68e04882db0f05 0x27540e1c8e90261 0x78e1ef88cc83ab 0x2e4a0fac47d03e9)) (q (w 0x4b40978129005e 0x9e408787f68417 0x109421382c304f6 0x742107c3cf021f) (w 0x83c3ae4213842e 0x4b409781291726 0x2d040b5875c841f 0x10842bf88d51046))) (q (q (w 0x1bc404281e7084e 0x253c1cc86a5042e 0x4a43e98b930752 0x1ec20f3c12f025a) (w 0x109c0b581410112 0x4b466e86f10842 0x2263e9812f0252 0x64c02782170305)) (q (w 0x1d74087811f0b9e 0x4b409781291726 0x17c46687f6809f 0x7425587e70812) (w 0x33740ce83c9009e 0x4b4378875d0186 0x3b2027c129025e 0x1b436583c9020a)))))) (q (q (q (q (q (w 0xd7c0318ad70042 0x27438786a5067a 0x23ac0da81db142e 0x4d40b8804f1212) (w 0x1d7408780c30262 0x109c21086f10112 0x1fcc3e98b930592 0x4bc094812d03ce)) (q (w 0x8c41cd86a48043 0x8409185d7053e 0x4a45c981e70fe6 0x1f9a010c12d025e) (w 0x10fc25382cd0c8a 0x108c21081990266 0x13c25687b0809f 0x7409c88b31116))) (q (q (w 0x863e98021095e 0x2e4a027c3a901cd 0x4b409781290876 0x8402787f30e82) (w 0xcf40da81c48043 0xf840678beb04de 0x59c105828b0d96 0x2e4c10781e30e1e)) (q (w 0xe64096812f0252 0x1084010842702ca 0x13c21d87f280bf 0x4bc0968b9303ee) (w 0x4bc0c8404f8252 0x322031c12d0252 0x2faa036c2c9112a 0x13a45c9408987c2)))) (q (q (q (w 0x4b409481e30e1e 0x1b404486cb025e 0x109c0b58063042e 0x17c02787410842) (w 0x432010c20f0042 0x5fc3a0404f8132 0x12b40bf8cdc80bf 0x1d040968129025e)) (q (w 0x18e02c80210002 0x2f4a02fc05f0039 0x17a036c7eb00c6 0x66a010c0210002) (w 0x1ec401087e30942 0x8603684a500c6 0x38202fc07b0061 0x2443a740638462))) (q (q (w 0x840e3406d8346 0x2466bc81968113 0x19204ec5a9034d 0x8416540a18142) (w 0x33e01083948193 0x27c2073c0210c4d 0x8451b410d8042 0x4a601088e6821f)) (q (w 0x31a2096c0211715 0x84645412f8042 0x59601082ea8283 0x275a0b3c02102ed) (w 0x840c5416b8042 0x5fe010856282ef 0x1fa0c1c0210acd 0x8411c407f8042))))) (q (q (q (q (w 0x646010891a8317 0x19a09fc021027d 0x840a240678042 0x860108662828b) (w 0x2ca0ccc035007d 0x4ae095823b0282 0x1e1415682ab0239 0xac40aa84368283)) (q (w 0x1c5c09ec13d0556 0x5562508793094a 0x4f43c984ad0281 0xcdc3c2413d8e2e) (w 0x504258813c8283 0x63a09ec1550f36 0x28e15782ab0146 0xe6c3d180630d31))) (q (q (w 0x1dac05187890732 0x28e09e87350002 0x4ae095813702d5 0x3bc078810506f5) (w 0x20341ed876281df 0x3c6407877d0e8e 0xc209bc4750a79 0x2f4400413d810a)) (q (w 0x34406985ea817b 0xf0c00a802081a3 0x55606a81418056 0x1d1c0aa80350f91) (w 0x136c0e180de82ab 0x66e5c0813a831f 0x1df404d827b031d 0x203c06a800101f6)))) (q (q (q (w 0xf0c1e483df0ec6 0x26e06a81550056 0x54003809f04dd 0x26e006802b0136) (w 0x27e3e4813d0d55 0x1d8c0548b8102e1 0x41405640d58002 0x2d0c03081d1042e)) (q (w 0x1df4003800d002a 0x1c94407827b0002 0x1bc0da802b01aa 0x356000877d0ec6) (w 0x1b440d0806b101d 0x9ec14e40fb8ec6 0x40c407877d011e 0xac05680fb0e4a))) (q (q (w 0x1b42056c7470ec6 0x6d405640e381c6 0x3400a8b4300c2 0x3e40f6806f000e) (w 0x1863e480d50136 0x23ac1e183e11775 0x184037802b026a 0x2b64fa80e680c3)) (q (w 0x186037814100c1 0x2d0c4fa81650785 0xac003800d002a 0x22cc323406f80de) (w 0xd43a340d58272 0x1bc03087c903a6 0x1be007880280c3 0x1d8c25884a9003a))))))) (q (q (q (q (q (q (w 0x351c06a40f9927a 0xac07c8307003a 0x18413740d58962 0x35601580d501f3) (w 0x200a07cc02b01f1 0xc3c02540fb8812 0x27e04f800101f2 0x101450581090ef9)) (q (w 0x203c2c083df1132 0xc3c36880e30a16 0x1df2071c0f90ec6 0x6fc60581070442) (w 0x38c355819b0e8e 0x27c3a381bf011e 0x1f2404d80f90ec6 0x326c0b9880e8137))) (q (q (w 0x43be804b0e4a 0x26c1ac80610056 0x3e43b1811f0b9e 0x23ac0f986aa8097) (w 0xc5204fc747026a 0x12c04f807100ee 0x1edc015813511d6 0xd6403080f901aa)) (q (w 0x85c070404b8136 0x1c6063815c80c3 0x1f6403881b10ec5 0xe6c3e440718096) (w 0x1c603886ab006a 0x1f6406581d70ec5 0x1c603887470096 0x26e3ec8b390ec5)))) (q (q (q (w 0x5400380c70e41 0x77400e40d5801a 0x75c3ec40e38146 0x35606a87630096) (w 0x213c04d80c701d9 0xfbc1a28b7d0c1a 0x541cd810f0f92 0x3543a3804b0fb2)) (q (w 0x1c6082807700e2 0x27a03bc0470061 0x1f62038c07101aa 0x12c03886d1009a) (w 0x1c6051859c8097 0x20204dc0a30189 0x28c0ee40818146 0x28e05180aa813f))) (q (q (w 0x59c03d81810f6d 0x2ae16f82e301a2 0x17cc05586450fb1 0x200c3db82cd026a) (w 0x59a055c4a705be 0xf8c10240c581a2 0x9bc0f581b5003a 0x1e741cd86ab0106)) (q (w 0x409185bb0e8e 0x44c1cd86aa818f 0x23ac06380750da2 0x3143ec8747026a) (w 0x17aa03ac00100be 0x2e405040c78096 0x2ac1c784ad0082 0x3140638075001a))))) (q (q (q (q (w 0x14ec13f404180be 0x10425384ad00ca 0x1d4055838f01b2 0x106137805f018a) (w 0x1d1c35580830275 0x104057839b0002 0x5dc31081448083 0x1f43ce838f05c6)) (q (w 0x1406b81490082 0x1060578041000e 0x106020879d027d 0x44c36881070111) (w 0xe6c355813511d6 0x10400087470fb2 0x20e03e80ac80eb 0x1063ce804100ea))) (q (q (w 0xe6c35580631019 0x1061cc80410efa 0x43be80a9017d 0x1b42fd4075815e) (w 0x6d45fc853b03fa 0x226425684a90b82 0x2400280750262 0x3341dc805f064e)) (q (w 0x128c258801d0002 0x1b24359809e80eb 0x1d6c370809e8113 0x97c12e81968143) (w 0x175c2d480ab81fa 0x2b632b812311d6 0x1b40ea84a90ef5 0xeb41f083df1102)))) (q (q (q (w 0x2418483c50792 0x128c000877d064e 0xf840ec802e8173 0xc241e283df0172) (w 0xf7c08681108173 0x3406680a50022 0xb0415f83270012 0x1d425484ad0c42)) (q (w 0x6e43b040bf8172 0x3163a787630ed2 0x37c3c18151101d 0x98c41e85cf0cde) (w 0x40426d81b5018a 0x12a431084a3010e 0x3405283c9015e 0xc2405f812900da))) (q (q (w 0x24000801100ea 0x12b405c80cd064e 0x1402f814e8013 0x12c42568009001a) (w 0xc2401083c4800b 0x2400280a701a6 0x1b401740058022 0x3618483c48013)) (q (w 0xcf401f83a70ce9 0x44006817f000a 0xc1c04e812280bf 0x74184805f0c3e) (w 0x8425680050962 0x160158011001a 0x1c2006c07d0785 0xbd461d8465030e)))))) (q (q (q (q (q (w 0x1d541fe86948043 0x1c60b1815680bf 0x1d60b881fb0275 0x21e46183e70609) (w 0xcb204ec2cf0239 0x30c3a740a585a6 0x6c36840a78ee6 0x2c5c067401b8dae)) (q (w 0x5a440a40b980fa 0x3160ba801c817f 0x48c00e8337046d 0x2dc57880dc818f) (w 0x2de01f813511d6 0x6da066c28b04bd 0xd407a40cf8446 0x34603681d0806b))) (q (q (w 0x38a069c04301c1 0x356370875b094a 0x27a06bc05101c1 0x36631a87d10de6) (w 0x2eb206fc5b30d29 0x12845e881d70942 0x2b400e40ed895a 0x33e04780ce81f3)) (q (w 0x13b2080c1ff005d 0x6ba021c0430a3a 0x173c05a827900ea 0x21c0b64075823e) (w 0x28605680a0810f 0x6f2081c4af003a 0x40c3a7877b001e 0x23ac021400f894e)))) (q (q (q (w 0x10e007813503a2 0x2a2081c18300ed 0x41e250804316f2 0x2a4083833703fd) (w 0x1da021c4a10086 0x22c40218097020a 0x2fa021c00f01da 0x10c07880970876)) (q (w 0x129c250811f0b9e 0x3c0694043801e 0x1d427680e080ef 0x1d609a88eb030a) (w 0x88c3f887090101 0x14f405c80f48103 0x2040db808f008e 0xf7c03b807501ba))) (q (q (w 0x3b40218087001e 0x1d61cd80468087 0x33c0db808181ea 0x2406e80bf0446) (w 0x47c2e780f100ee 0x3c25384a10086 0x352408186bc8087 0x1ccc3b7874f0eda)) (q (w 0x10c007813511d6 0x8040fc400f895a 0x1de055801c8087 0x87a043c4b101c5) (w 0x1e43574097867a 0x14f42468d1b01ce 0x1e9413c86d507e2 0x4d4475802f0ece))))) (q (q (q (q (w 0xd9c12d80fc80f3 0x9d413b85610cba 0x4944af813511d6 0x1fc4055c153005e) (w 0x102409286290e12 0x205403c880701c2 0x1e600787ff0ece 0x1b40c180630d61)) (q (w 0x43a031c02f0f52 0x23ac0c180db022a 0x1b606b8753026a 0x18c03684a501f1) (w 0x624045406380f2 0x1b6115822f181a 0x22e08f864301c2 0x18c3b186e10eb6))) (q (q (w 0x1174007875f00f2 0x11fc04f8c268173 0x88c115822f181a 0x1b843ad811f0c86) (w 0x81c039801f01c2 0xbc05c876105ce 0x18c03c875f0ec6 0x1ce00781250c52)) (q (w 0x1a8c346806d0d4d 0x1fa05cc2310d56 0x1b2403640bf8f2a 0x1e72036c0a90d66) (w 0x14f403f847b139e 0x2e405f806d07e2 0x190c13c80e108ba 0x18c03c802f023e)))) (q (q (q (w 0x14fa036c073001e 0x30341f8847b041a 0x1fe35586a704a2 0x7c2cb809f0285) (w 0x1024103856f14e6 0x24ec36786b30d92 0x88c09286290152 0x8c403f8d1b045e)) (q (w 0x9d413c811f0c86 0x1b401780e104ee 0x3c031807900e6 0x1fd4045880080db) (w 0xbc22e880f0e1a 0x18c036800f00f2 0x165c048814280e7 0x16a4111822f0ade))) (q (q (w 0x7c38687f50246 0x3843b4827704ea 0x20242048a73040e 0x203c09286291002) (w 0x3c0368073005e 0x2200fc06300f2 0x147c3a980d70306 0x2600f836f003e)) (q (w 0xf7c05783c5014d 0x25c035401f814e 0x1d3c05780a7003e 0x1144dc812512be) (w 0x127c31b877b01fa 0x1e0c007813511d6 0x30343be401f8012 0x47c32187790f02))))))))) (q (q (q (q (q (q (q (w 0x7e004800f003e 0x11ec07e8c47014d 0x4d44758783003e 0x167c3be401f8012) (w 0x7c26e8779093e 0x11600780090f02 0x96c2e683650145 0x58407e80c3016a)) (q (w 0x137402280290c6e 0x1e0400f811f0cde 0x4d447587750e9e 0x5a004c00f0012) (w 0x1d9c3a9818300a2 0x96429e401787e2 0x35c400b81e4803f 0x16a42528076802f))) (q (q (w 0x23ac08f85cf0246 0x12c402d4029826a 0x3643ec80e3066e 0x5c06186f30fa2) (w 0x1d8c1ef801e802f 0x1d7c08f864301aa 0x7e00787670ed2 0x7fa014c0170052)) (q (w 0x7401783370962 0xbe05a86d10112 0x1a8c34680f701c5 0xbc60581050d56) (w 0x2403e80f50882 0x182c057806b067a 0xa400b801f026a 0xbfc1d380c88053)))) (q (q (q (w 0x1ac404e87bd005f 0x2ec17780f50882 0xf0c1e2800d067a 0xa440086d707c2) (w 0x7c05a81350c16 0x240078017139a 0x6ea00bc033015e 0x1403e81e90232)) (q (w 0x60c06f401f831a 0x7943b3811f0ea6 0xdbc09a88eb01fa 0xf840684029802e) (w 0x340b3809500a2 0x234066809a801b 0x274018803700ae 0xde08f85cf075a))) (q (q (w 0x3d401b80870ea9 0x5c28f80af001a 0x1b843ad80090052 0x23ac07e800f0ebe) (w 0x3600b836f026a 0xa2402e82270399 0x4940e88505111e 0xdbc00680d28053)) (q (w 0x5e08b800d802e 0xcf407a88d90c99 0x60c1e181770d2e 0x2bc05a86bd07c2) (w 0x1dbc5da874f0eda 0x3c254813511d6 0xde00b8009001a 0xa00fc01f00cd))))) (q (q (q (q (w 0x1af2001c733031a 0x2bc05a83c307c2 0x1d3c03e8033008b 0x2740a386bc8067) (w 0x3d407e80af016a 0x1de43a7876f0066 0x1a5a019c13511d6 0xf8422083c5005e)) (q (w 0x11435e833d0176 0xbe3b680af016a 0x3d4017866b0005 0x182c0198005003e) (w 0xdc310813511d6 0x343b6874f002e 0x72a001c00f0012 0x84c10840058476))) (q (q (w 0xcf426481b504b6 0xc407e807b1696 0x4944af813511d6 0x3604780808013) (w 0xc2007c0010e62 0x7e01a801780ea 0x612017c0010e62 0x409a88eb003e)) (q (w 0x3a017cd29005e 0x4d409d88eb0b7a 0x3406e400f83ca 0x4d447580ff0002) (w 0xe2006c02f001e 0x257c264833d1932 0x60c00d400f824a 0xce0be801c805f)))) (q (q (q (w 0x7201ac17b0039 0x67c00e40378356 0x11638c801c8073 0x72028c12d0039) (w 0x320400e4057971a 0x176437801c80b7 0x72031c1ef0039 0x9c00e406780d2)) (q (w 0x1a61bb801c804f 0x31a035c1eb0039 0x13c00e406d8326 0x13e0068002803b) (w 0x1fea039c00d159d 0xe64001407581f6 0x3418e4077801a 0x45a03cc4a900b2))) (q (q (w 0x1b84043407d801a 0x34056407f8eb6 0x1e603c807f00b2 0x55c03c82090ea9) (w 0x20603c8b7880ff 0x2aa039c07900e5 0x1ed41b780e10812 0x4e441f86eb0f5e)) (q (w 0x141c0398081066e 0x308c02780790026 0x74004408780f2 0x1e43b1800d0efa) (w 0x7c3a3801300ea 0x12ec0ac4009810e 0x3d40a5815b0266 0x12c00988030012)))))) (q (q (q (q (q (w 0x213c00f87470ff6 0x2603c80870246 0x7603c800d0201 0xdbc1f081790f79) (w 0x20419b8079003a 0x76004804f00e6 0xc404283a90d55 0x74001839901ea)) (q (w 0x46c0d44003801a 0x2eb41b78d4a803b 0x1e41cc807d003a 0x13c00986210006) (w 0x1b43b740038012 0x28403c800d0006 0xec001c003001a 0xc253806e8013))) (q (q (w 0xcdc03f401d8ec6 0x740048003094e 0x13a001c6350012 0x3411e40098752) (w 0x2b402f401d80f2 0x3432b88eb003a 0x3d403c80030012 0x2612b800380ee)) (q (w 0x2052006c1ad1791 0x2c200ec7ff03ea 0x201c404805512fe 0x7e08f86610e8a) (w 0xa00ec01d1019 0x1024400404f84e2 0x17e0e4800280ab 0xa036c1cf0005)))) (q (q (q (w 0x9bc00140338066 0x1ce072800280df 0xa03ac0c50005 0x1140014035806a) (w 0x1de0af8002808b 0xa03cc12f0005 0x654001407d81d2 0x17602e800280ff)) (q (w 0xa031c0630005 0x9c001406780ce 0x2060d98002804f 0xa042c0b30005) (w 0x77c001408781d6 0x8e01180028113 0xa016c02d0005 0x1ac001406980d2))) (q (q (w 0x22e095800280d7 0xa046c0cb0005 0x2401040038082 0x23c00480288043) (w 0x203440780f30cd6 0x1c043f4877d0ff6 0x26091884f0e8e 0x85c1d880510545)) (q (w 0xa63d987bb1a42 0x10612280490109 0xbb43a68c750985 0x14633e87fe8093) (w 0x14426e859b1001 0x1d0c0fa874c80a3 0x1f6447687b6810b 0x32d40fc408f8ff6))))) (q (q (q (q (w 0x1d404580688123 0x102405280208117 0x2eca010c0c105ea 0x256019806906b2) (w 0x53204bc045009e 0x2ecc09a833d0c16 0x25c01f80450066 0xf1204bc04f00b2)) (q (w 0x15204dc3df026e 0x1bc0da800f0aaa 0x4944af801f003a 0x7603b82a2801f) (w 0x26c31a800f0072 0x58c0198bb3067a 0x16404b8007009e 0x2bc401e400f808a))) (q (q (w 0xf601f813511d6 0x3c02c80830c6a 0x156036816e801f 0x1ba036c1e10ef5) (w 0x4c034863500aa 0x34037405580ea 0x4c02a80070c6a 0x7d43eb400d80ea)) (q (w 0x6a02ac7d50fbe 0x12200dc13f009a 0x23ac01f834515e2 0x126092895f026a) (w 0x3fc026802f008d 0x23ac00d801f010a 0x58c0258055026a 0x1a402580550092)))) (q (q (q (w 0x3c009800d02c6 0x6647680188037 0x1f6200dc6350035 0x1c00e402f80aa) (w 0x64047401d8072 0xbc00e801f0086 0x4e44d981630122 0x16400d86350026)) (q (w 0x36027800f001a 0x11ec0e081210fb9 0x136c29e830b0052 0x1940438003042e) (w 0x1bc151826b00b2 0x19843108163005a 0xdc6518033023e 0x6603a808902d6))) (q (q (w 0x7c200dc2030a09 0x1d343a3801d80b6 0xa8c10b801b0e7a 0x16401281b50316) (w 0x2240b580370032 0x1d40b1800d001e 0x42a00cc0330c42 0xc8c1cd819101de)) (q (w 0x1945cf853d1732 0x16401a803d000e 0x3c019801900d6 0x1d3200dc00d0112) (w 0x5c00ec73d003a 0x6c02c81630006 0xe007800d0066 0xfc00481990039))))))) (q (q (q (q (w 0x640b1800d0006 0xcc00780590036 0xe015804f0c6a 0xcf41cc814d007d) (w 0x11409a860b1766 0xac00180590026 0x24c05e87f88013 0x2da006c02f0122)) (q (w 0xe00480030732 0x6d426480510389 0x26c5d98057067a 0x4944af8035012a) (w 0x2602780030106 0x1fa007c05d0005 0x26c0078007034a 0x243108003006a))) (q (q (w 0x1e027801300b2 0x1bc02f816f00e5 0x2603a80130006 0xc04c806100c5) (w 0x1a4030807c801f 0x4e44d9806d001e 0x1c00980590002 0x204001803502c6)) (q (w 0xcdc04840018006 0x58c00480010046 0x9c00980590c42 0x602780070006) (w 0xbc3e380210f89 0x17cc30589b3001a 0x4e403d806711d6 0x141088091026a)))) (q (q (q (w 0x14c046823b024e 0x1d4045816b00f2 0xc020801302c6 0x18d402c8001009e) (w 0x13a000c03b0056 0xac000800380e2 0x3f405780028003 0x2001c13511d6)) (q (w 0xadc00040058016 0x261598000800f 0x2005c0110001 0xad4000400d802a) (w 0x344e58786801f 0x160058001000a 0xc2005c02b078d 0x24003878b1632))) (q (w 0x1c00540098002 0x12840024007801e 0x1e3c17a809d0f2a 0x127c3cc8009000e) (w 0x1640008787000a 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3704⟩,⟨(R u15 Z517 15),Z1508,Z2762,Z3884⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1882,Z3015,Z4009⟩,⟨Z1072,(R (R Z2191 u44 44) u59 59),Z3462,Z4077⟩⟩,⟨⟨(R u65 Z125 65),Z1400,(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨(R Z563 u79 79),Z1649,(R u127 (R u119 Z2837 119) 127),Z3930⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3188,Z4026⟩,⟨(R u119 Z1162 119),(R u112 (R u108 Z2261 108) 112),Z3538,Z4098⟩⟩,⟨⟨(R u65 Z226 65),Z1427,Z2647,Z3823⟩,⟨(R u15 Z633 15),(R u98 Z1736 98),Z2921,Z3948⟩,⟨Z937,Z2067,(R u63 Z3235 63),Z4043⟩,⟨Z1251,(R Z2324 u111 111),Z3591,Z4116⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z2710,Z3858⟩,⟨(R (R Z693 u6 6) u16 16),Z1790,Z2969,Z3985⟩,⟨(R u82 Z1011 82),Z2114,Z3328,Z4060⟩,⟨Z1286,(R u112 Z2359 112),Z3637,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1370,Z2499,Z3721⟩,⟨(R u15 Z525 15),Z1515,Z2779,Z3892⟩,⟨(R u112 Z822 112),Z1893,Z3082,Z4013⟩,⟨(R u18 Z1094 18),(R u108 Z2198 108),Z3467,Z4081⟩⟩,⟨⟨(R u65 Z129 65),Z1404,Z2594,Z3787⟩,⟨(R u108 Z604 108),(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2846 119) 127),Z3935⟩,⟨(R u82 Z909 82),(R u40 Z1959 40),Z3197,Z4030⟩,⟨Z1210,(R u112 (R u108 Z2268 108) 112),Z3543,Z4102⟩⟩,⟨⟨(R u65 Z238 65),Z1433,Z2665,Z3829⟩,⟨Z651,(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨Z952,Z2080,(R u63 Z3268 63),Z4047⟩,⟨Z1262,Z2329,Z3596,Z4120⟩⟩,⟨⟨(R u65 Z447 65),Z1490,(R (R Z2724 u55 55) u61 61),Z3864⟩,⟨Z701,Z1796,Z2978,Z3992⟩,⟨Z1032,(R u34 Z2134 34),Z3337,Z4064⟩,⟨(R u18 Z1297 18),(R u112 Z2367 112),Z3665,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4165,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1390 u95 95) u123 123),Z2525,Z3735⟩,⟨Z542,Z1522,Z2789,Z3922⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,(R (R Z3094 u44 44) u59 59),Z4017⟩,⟨(R u82 Z1115 82),(R u112 (R u108 Z2250 108) 112),Z3493,Z4090⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1413,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2852 119) 127),Z3939⟩,⟨(R u82 (R Z916 u66 66) 82),(R u119 Z2000 119),(R Z3201 u61 61),Z4034⟩,⟨Z1226,(R Z2297 u61 61),Z3572,Z4107⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1441,Z2682,Z3835⟩,⟨Z663,Z1764,(R (R Z2960 u123 123) u125 125),Z3957⟩,⟨Z966,Z2093,(R Z3290 u48 48),Z4051⟩,⟨Z1268,Z2338,Z3615,Z4125⟩⟩,⟨⟨Z455,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u119 Z2730 119),Z3874⟩,⟨(R Z722 u94 94),Z1854,Z2995,Z3996⟩,⟨Z1043,(R u108 (R u98 Z2154 98) 108),Z3403,Z4068⟩,⟨(R u82 Z1323 82),(R u112 Z2371 112),Z3684,Z4149⟩⟩⟩,⟨⟨⟨Z88,Z1395,(R u34 (R u18 Z2551 18) 34),Z3741⟩,⟨Z558,(R (R Z1628 u24 24) u31 31),Z2799,Z3926⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1917 34) 40),(R u108 Z3113 108),Z4021⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u112 (R u108 Z2255 108) 112),Z3517,Z4094⟩⟩,⟨⟨(R u1 Z213 1),Z1423,(R u119 Z2627 119),Z3809⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R u119 Z2889 119),Z3944⟩,⟨Z926,(R u40 (R u8 Z2027 8) 40),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4038⟩,⟨Z1239,Z2309,Z3578,Z4111⟩⟩,⟨⟨(R u1 Z420 1),Z1452,Z2697,Z3841⟩,⟨Z671,(R Z1770 u36 36),(R (R Z2964 u123 123) u125 125),Z3981⟩,⟨(R u82 Z998 82),Z2103,Z3323,Z4055⟩,⟨Z1280,(R Z2351 u48 48),Z3620,Z4129⟩⟩,⟨⟨(R Z509 u66 66),Z1503,(R Z2751 u125 125),Z3880⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),Z1868,Z3004,Z4005⟩,⟨Z1058,(R u98 Z2161 98),Z3445,Z4073⟩,⟨Z1343,(R u63 Z2396 63),Z3690,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4158,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1366 u31 31) u59 59),(R u112 (R u108 Z2474 108) 112),Z3716⟩,⟨(R u15 Z518 15),Z1509,Z2767,Z3885⟩,⟨Z815,Z1886,Z3016,Z4010⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3463,Z4078⟩⟩,⟨⟨(R u65 Z126 65),Z1401,(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨(R u4 Z573 4),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 (R u119 Z2840 119) 127),Z3932⟩,⟨(R u82 Z903 82),(R u98 Z1950 98),Z3190,Z4027⟩,⟨(R u119 Z1168 119),(R u112 (R u108 Z2262 108) 112),Z3539,Z4099⟩⟩,⟨⟨(R u65 Z231 65),Z1428,Z2652,Z3826⟩,⟨(R u15 Z634 15),(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z3949⟩,⟨Z938,Z2070,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4044⟩,⟨Z1256,(R (R Z2325 u111 111) u125 125),Z3593,Z4117⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1470 u31 31) u61 61),Z2719,Z3860⟩,⟨(R (R Z695 u6 6) u16 16),Z1792,Z2971,Z3986⟩,⟨Z1023,Z2115,Z3331,Z4061⟩,⟨Z1288,Z2361,Z3639,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1381,Z2511,Z3722⟩,⟨(R u15 Z529 15),Z1516,Z2781,Z3918⟩,⟨(R (R Z824 u72 72) u79 79),Z1898,Z3089,Z4014⟩,⟨(R u82 Z1103 82),(R u108 Z2200 108),Z3488,Z4082⟩⟩,⟨⟨(R u65 Z130 65),Z1407,Z2597,Z3789⟩,⟨(R u108 Z610 108),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2847 119) 127),Z3936⟩,⟨(R u82 Z910 82),Z1969,(R Z3198 u61 61),Z4031⟩,⟨Z1213,(R u108 Z2273 108),Z3553,Z4103⟩⟩,⟨⟨(R u65 Z239 65),Z1437,(R Z2673 u36 36),Z3830⟩,⟨Z652,(R u98 (R Z1745 u66 66) 98),Z2947,Z3954⟩,⟨Z960,Z2083,(R u63 Z3269 63),Z4048⟩,⟨Z1264,Z2335,Z3602,Z4121⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1494 u94 94) u95 95),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R Z718 u94 94),(R u108 (R u98 Z1827 98) 108),Z2989,Z3993⟩,⟨Z1037,(R u108 (R u98 Z2145 98) 108),Z3339,Z4065⟩,⟨(R u18 Z1299 18),(R u112 Z2368 112),Z3668,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1392 u95 95) u123 123),Z2537,Z3737⟩,⟨Z546,Z1526,Z2793,Z3923⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1906 34) 40),(R (R Z3095 u44 44) u59 59),Z4018⟩,⟨Z1129,(R u108 Z2252 108),Z3495,Z4091⟩⟩,⟨⟨Z194,Z1414,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u15 Z620 15),(R u98 (R u65 Z1689 65) 98),(R u119 Z2855 119),Z3941⟩,⟨Z917,(R (R Z2006 u104 104) u111 111),(R Z3202 u61 61),Z4035⟩,⟨(R Z1231 u72 72),(R Z2299 u61 61),Z3574,Z4108⟩⟩,⟨⟨Z406,Z1444,Z2690,Z3837⟩,⟨Z664,Z1765,(R (R Z2961 u123 123) u125 125),Z3958⟩,⟨(R u18 Z972 18),Z2094,Z3317,Z4052⟩,⟨Z1273,Z2339,Z3616,Z4126⟩⟩,⟨⟨Z460,(R (R Z1499 u95 95) u125 125),Z2733,Z3875⟩,⟨(R Z723 u94 94),Z1860,Z2997,Z3997⟩,⟨Z1044,(R u108 (R u98 Z2157 98) 108),Z3432,Z4069⟩,⟨(R u82 Z1328 82),Z2375,Z3686,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1397,(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨(R Z559 u79 79),(R (R Z1629 u16 16) u31 31),Z2802,Z3927⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R u108 Z3117 108),Z4022⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u112 (R u108 Z2256 108) 112),Z3521,Z4095⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z1424,(R u119 Z2632 119),Z3813⟩,⟨(R u15 Z630 15),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u119 Z2892 119),Z3945⟩,⟨Z934,(R (R u40 (R Z2032 u36 36) 40) u48 48),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4039⟩,⟨Z1242,Z2311,Z3579,Z4112⟩⟩,⟨⟨(R u1 Z421 1),Z1453,Z2699,Z3848⟩,⟨Z681,Z1777,Z2965,Z3982⟩,⟨(R u82 Z1000 82),Z2106,Z3324,Z4057⟩,⟨Z1282,(R u112 Z2356 112),Z3632,Z4130⟩⟩,⟨⟨Z512,Z1504,Z2753,Z3881⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1872,Z3010,Z4006⟩,⟨Z1063,(R u98 Z2163 98),Z3452,Z4074⟩,⟨Z1344,(R u63 (R u15 Z2398 15) 63),Z3694,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4159,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1367 u31 31) u59 59),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3718⟩,⟨(R u15 Z519 15),Z1510,Z2768,Z3886⟩,⟨(R u112 Z816 112),Z1887,Z3017,Z4011⟩,⟨(R u18 Z1081 18),(R (R Z2195 u44 44) u59 59),Z3464,Z4079⟩⟩,⟨⟨(R u65 Z127 65),Z1402,(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨(R (R Z588 u16 16) u44 44),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 (R u119 Z2841 119) 127),Z3933⟩,⟨(R u82 Z906 82),(R Z1955 u104 104),Z3191,Z4028⟩,⟨(R u119 Z1171 119),(R u112 (R u108 Z2266 108) 112),Z3540,Z4100⟩⟩,⟨⟨(R u65 Z232 65),Z1429,Z2654,Z3827⟩,⟨Z643,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z3950⟩,⟨Z948,Z2076,(R u63 Z3265 63),Z4045⟩,⟨Z1259,(R (R Z2326 u111 111) u125 125),Z3594,Z4118⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1471 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨(R (R Z697 u6 6) u16 16),Z1793,Z2972,Z3987⟩,⟨Z1025,(R u34 Z2122 34),Z3333,Z4062⟩,⟨(R u18 Z1290 18),Z2363,Z3641,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1388 u95 95),Z2512,Z3724⟩,⟨(R u15 Z530 15),Z1519,Z2787,Z3920⟩,⟨(R u18 (R u1 Z833 1) 18),Z1901,(R (R Z3092 u44 44) u59 59),Z4015⟩,⟨(R u82 Z1109 82),(R u108 Z2205 108),Z3489,Z4083⟩⟩,⟨⟨(R Z139 u68 68),Z1410,Z2598,Z3791⟩,⟨(R Z612 u68 68),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2849 119) 127),Z3937⟩,⟨(R u82 Z912 82),(R (R Z1984 u7 7) u55 55),(R Z3199 u61 61),Z4032⟩,⟨Z1217,Z2276,Z3559,Z4104⟩⟩,⟨⟨Z283,Z1438,Z2678,Z3832⟩,⟨Z653,Z1746,Z2948,Z3955⟩,⟨Z961,Z2088,(R u63 Z3271 63),Z4049⟩,⟨Z1265,Z2336,Z3613,Z4122⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u119 Z2727 119),Z3868⟩,⟨(R Z720 u94 94),(R u108 (R u98 Z1839 98) 108),Z2991,Z3994⟩,⟨Z1038,(R u98 Z2148 98),Z3341,Z4066⟩,⟨(R u82 Z1316 82),(R u112 Z2369 112),Z3670,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1393 u95 95) u123 123),Z2538,Z3738⟩,⟨Z548,Z1606,Z2794,Z3924⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R (R Z3096 u44 44) u59 59),Z4019⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u108 Z2253 108),Z3496,Z4092⟩⟩,⟨⟨(R u1 Z211 1),Z1415,(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u15 Z621 15),(R u98 (R u65 Z1692 65) 98),Z2859,Z3942⟩,⟨Z922,(R u40 (R u8 Z2015 8) 40),Z3220,Z4036⟩,⟨Z1235,(R Z2300 u61 61),Z3575,Z4109⟩⟩,⟨⟨(R u1 Z415 1),Z1446,Z2691,Z3839⟩,⟨(R Z665 u79 79),Z1766,(R Z2962 u123 123),Z3959⟩,⟨(R u18 Z985 18),Z2096,Z3318,Z4053⟩,⟨Z1274,Z2348,Z3617,Z4127⟩⟩,⟨⟨Z472,Z1501,Z2736,Z3876⟩,⟨(R u15 Z737 15),Z1866,Z2998,Z3998⟩,⟨Z1051,(R u108 (R u98 Z2158 98) 108),Z3433,Z4071⟩,⟨(R u82 Z1329 82),Z2380,Z3688,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1398,(R u34 (R u18 Z2560 18) 34),Z3756⟩,⟨(R Z560 u79 79),(R (R (R Z1630 u16 16) u24 24) u31 31),Z2804,Z3928⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z4023⟩,⟨Z1156,(R u108 Z2257 108),Z3524,Z4096⟩⟩,⟨⟨(R u65 Z221 65),Z1425,(R u119 Z2633 119),Z3816⟩,⟨(R u15 Z631 15),(R u98 Z1732 98),(R (R Z2911 u104 104) u128 128),Z3946⟩,⟨Z935,Z2064,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4040⟩,⟨Z1247,Z2320,Z3582,Z4113⟩⟩,⟨⟨(R u1 Z423 1),Z1455,Z2700,Z3849⟩,⟨Z690,Z1779,Z2966,Z3983⟩,⟨(R u82 Z1007 82),Z2109,Z3325,Z4058⟩,⟨Z1283,(R u112 Z2357 112),Z3633,Z4131⟩⟩,⟨⟨(R u15 Z513 15),Z1506,Z2755,Z3882⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),Z1874,Z3012,Z4007⟩,⟨Z1064,Z2170,Z3458,Z4075⟩,⟨Z1355,(R u63 Z2399 63),Z3697,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1369,Z2488,Z3719⟩,⟨Z522,Z1514,Z2778,Z3891⟩,⟨(R u112 Z819 112),Z1892,Z3071,Z4012⟩,⟨(R u18 Z1083 18),(R Z2196 u59 59),Z3465,Z4080⟩⟩,⟨⟨(R u65 Z128 65),Z1403,(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨(R u108 Z598 108),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 (R u119 Z2843 119) 127),Z3934⟩,⟨(R u82 Z907 82),Z1958,Z3193,Z4029⟩,⟨(R Z1176 u95 95),(R u112 (R u108 Z2267 108) 112),Z3542,Z4101⟩⟩,⟨⟨(R u65 Z237 65),Z1432,Z2656,Z3828⟩,⟨Z650,(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),Z3951⟩,⟨Z951,Z2077,(R u63 Z3266 63),Z4046⟩,⟨Z1260,(R (R Z2328 u111 111) u125 125),Z3595,Z4119⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3862⟩,⟨Z699,Z1795,Z2977,Z3988⟩,⟨Z1027,(R u34 Z2125 34),Z3335,Z4063⟩,⟨(R u18 Z1293 18),Z2365,Z3644,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1389 u95 95) u123 123),Z2513,Z3733⟩,⟨(R u15 Z531 15),Z1520,Z2788,Z3921⟩,⟨(R u18 (R u1 Z836 1) 18),Z1903,(R Z3093 u59 59),Z4016⟩,⟨(R u82 Z1114 82),(R (R Z2222 u111 111) u123 123),Z3491,Z4084⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1412,Z2610,Z3800⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2850 119) 127),Z3938⟩,⟨(R u82 Z914 82),(R u119 Z1996 119),(R Z3200 u61 61),Z4033⟩,⟨Z1223,Z2281,Z3560,Z4106⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1439,Z2681,Z3833⟩,⟨Z654,Z1763,(R (R Z2959 u123 123) u125 125),Z3956⟩,⟨Z963,Z2091,(R u63 Z3273 63),Z4050⟩,⟨Z1267,Z2337,Z3614,Z4123⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u119 Z2729 119),Z3873⟩,⟨(R Z721 u94 94),Z1852,Z2992,Z3995⟩,⟨Z1039,(R u98 Z2151 98),Z3363,Z4067⟩,⟨(R u82 Z1322 82),(R u112 Z2370 112),Z3683,Z4148⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1394,Z2539,Z3739⟩,⟨Z554,Z1619,Z2795,Z3925⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1916 34) 40),(R u108 Z3111 108),Z4020⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u112 (R u108 Z2254 108) 112),Z3500,Z4093⟩⟩,⟨⟨(R u1 Z212 1),Z1421,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨(R u15 Z622 15),(R u98 (R u65 Z1694 65) 98),(R (R Z2881 u24 24) u55 55),Z3943⟩,⟨Z924,(R u40 (R u8 Z2021 8) 40),(R (R Z3224 u125 125) u128 128),Z4037⟩,⟨Z1236,(R Z2302 u61 61),Z3577,Z4110⟩⟩,⟨⟨(R u1 Z417 1),Z1447,Z2696,Z3840⟩,⟨(R Z666 u79 79),(R Z1768 u36 36),(R Z2963 u125 125),Z3960⟩,⟨(R u82 Z997 82),Z2102,Z3321,Z4054⟩,⟨Z1277,Z2349,Z3619,Z4128⟩⟩,⟨⟨Z486,Z1502,(R u119 Z2739 119),Z3879⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z1867,Z3003,Z4004⟩,⟨Z1057,(R u98 Z2160 98),Z3434,Z4072⟩,⟨Z1341,(R u63 Z2394 63),Z3689,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1399,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R Z561 u79 79),(R (R (R Z1631 u16 16) u24 24) u31 31),(R u127 (R u119 Z2834 119) 127),Z3929⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3177,Z4024⟩,⟨(R u119 Z1159 119),(R u108 Z2258 108),Z3536,Z4097⟩⟩,⟨⟨(R u65 Z225 65),Z1426,(R Z2644 u123 123),Z3817⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),Z2912,Z3947⟩,⟨Z936,Z2065,(R (R Z3229 u94 94) u128 128),Z4042⟩,⟨Z1248,(R (R Z2323 u111 111) u125 125),Z3589,Z4114⟩⟩,⟨⟨Z429,Z1464,Z2707,Z3854⟩,⟨(R (R Z692 u6 6) u16 16),Z1789,Z2968,Z3984⟩,⟨(R u82 Z1009 82),Z2112,Z3327,Z4059⟩,⟨Z1285,(R u112 Z2358 112),Z3635,Z4132⟩⟩,⟨⟨Z516,Z1507,Z2757,Z3883⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),Z1880,Z3013,Z4008⟩,⟨Z1070,Z2185,Z3460,Z4076⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3703,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
