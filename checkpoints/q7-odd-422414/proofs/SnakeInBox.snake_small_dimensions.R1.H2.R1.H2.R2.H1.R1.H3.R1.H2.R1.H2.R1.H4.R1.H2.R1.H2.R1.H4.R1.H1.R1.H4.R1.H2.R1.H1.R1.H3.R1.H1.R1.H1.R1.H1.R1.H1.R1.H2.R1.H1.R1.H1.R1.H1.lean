import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436464230) (lf 90119) (lf 90119)) (lf 32439284441139) (lf 7852499029) (lf 3293443)) (node (node (lf 7674566190327676371080) (lf 15704342629) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825639449) (lf 120410617757850) (lf 3293511)) (node (lf 50031738724379) (lf 125358554317000) (lf 893029) (lf 3342709)) (node (lf 1368227) (lf 15906611405) (lf 1666395641519816786) (lf 11678220316))) (node (node (node (lf 110511187435657) (lf 12214829110) (lf 110511187435657) (lf 110511187435657)) (lf 102816619585683) (lf 14497235142) (lf 3359007)) (node (node (lf 10403111059) (lf 16241361010) (lf 10403111059) (lf 10403111059)) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3178841)) (node (lf 981886983818403986) (lf 7047094345) (lf 127558852821190) (lf 3506557)) (node (lf 56628540137479) (lf 936862535504150670) (lf 66528306159669) (lf 1425438))) (node (node (node (lf 10403045515) (lf 1876035) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 16711885013) (lf 3162411)) (node (lf 1237015) (lf 102816283967642) (lf 6376087631) (lf 3162467)) (node (lf 8117414157133615939724) (lf 58829979607051) (lf 58830516477995) (lf 1179715)) (node (lf 15637749897) (lf 114912858284177) (lf 66528306077753) (lf 12214255651))) (node (node (node (lf 43432789794827) (lf 14630559834) (lf 43432789794827) (lf 43432789794827)) (lf 1396146124410372118) (lf 51133398278171) (lf 3522875)) (node (lf 119307280507029) (lf 499769) (lf 15101272273) (lf 3506539)) (node (lf 6509830175) (lf 1053962173263995018) (lf 7315742797) (lf 100065759117336)) (node (lf 6862972516324592599178) (lf 14295916691) (lf 68727329366077) (lf 15704342563)))) (node (node (node (node (lf 9518817198302440800262) (lf 1425532) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878470707) (lf 16443416787) (lf 3449251)) (node (node (lf 1204243) (lf 16643981413) (lf 1204243) (lf 1204243)) (lf 101717107974297) (lf 68725987057755) (lf 3244363)) (node (lf 50029859659787) (lf 56630151012359) (lf 1941733) (lf 3424633)) (node (lf 160535408967714) (lf 1695823) (lf 134706483716307) (lf 113260167282716))) (node (node (node (lf 1138699) (lf 123157785346106) (lf 1138699) (lf 1138699)) (lf 6863008549520194945170) (lf 14094483606) (lf 3490079)) (node (lf 14161240211) (lf 1414163272303001626) (lf 121510733455517) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 127008761233574) (lf 3408255)) (node (lf 127005338443943) (lf 113813011087502) (lf 68727597867061) (lf 13825064990))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 12416622741) (lf 15101272217) (lf 3326251)) (node (lf 30238650327059) (lf 8389107771) (lf 53332690018385) (lf 3408231)) (node (lf 18144022421519) (lf 120410416455883) (lf 1630361895557480490) (lf 1179749)) (node (lf 1342104577679573002) (lf 1008921229322191048) (lf 1693419988130267192) (lf 1335363))) (node (node (node (lf 113809185431691) (lf 133055537627226) (lf 113809185431691) (lf 113809185431691)) (lf 100617327796375) (lf 12765570287955625000986) (lf 3408193)) (node (lf 119307280490633) (lf 175925887434784) (lf 1859683) (lf 3375473)) (node (lf 6509830169) (lf 6241755211) (lf 130307900154029) (lf 119856968712216)) (node (lf 15906218155) (lf 16309248211) (lf 1711436585663037500) (lf 16643981347)))) (node (node (node (node (lf 10872832138) (lf 119858981978166) (lf 10872832138) (lf 10872832138)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3383707)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 136901614297241) (lf 68725987057749) (lf 3408207)) (node (lf 120407060603027) (lf 15503794375) (lf 1612345848116297798) (lf 3539321)) (node (lf 1417385) (lf 12322848423588720623686) (lf 134156727894226) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 128655343566906) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 66526426865689) (lf 3227941)) (node (lf 99516071190675) (lf 103916399648923) (lf 1008927827197329612) (lf 3342685)) (node (lf 121508719730843) (lf 14027399305) (lf 66527500755017) (lf 3539327)) (node (lf 1035923583082487970) (lf 53331750412361) (lf 136905641320661) (lf 1875998))) (node (node (node (lf 95117487743115) (lf 13825253454) (lf 95117487743115) (lf 95117487743115)) (lf 9002857885867424759956) (lf 123709622493337) (lf 3408183)) (node (lf 10268893331) (lf 8389107741) (lf 12986944728738600517712) (lf 3539303)) (node (lf 10551960966121102950414) (lf 120410282221707) (lf 129207851638955) (lf 16241524850)) (node (lf 129204361732267) (lf 1008921229187940496) (lf 16712114393) (lf 14631067738))) (node (node (node (lf 113259362508938) (lf 15369764960) (lf 113259362508938) (lf 113259362508938)) (lf 828762948696850582) (lf 121510733439131) (lf 3547567)) (node (lf 7969822190145161576596) (lf 811075) (lf 106994141370980030466244642) (lf 3506545)) (node (lf 123705863905425) (lf 7315628109) (lf 893033) (lf 126454038577176)) (node (lf 96218744414351) (lf 1089990970819895442) (lf 2040033) (lf 12215238710)))) (node (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 133602945179827) (lf 14564352199) (lf 3277079)) (node (node (lf 10134659219) (lf 133056611369066) (lf 10134659219) (lf 10134659219)) (lf 1116994424628740264) (lf 68725987057693) (lf 3539279)) (node (lf 120409073868947) (lf 5436416071) (lf 128108608643271) (lf 3391869)) (node (lf 1876141) (lf 114912858300615) (lf 133605831098546) (lf 136349911810076))) (node (node (node (lf 9597722763) (lf 13825065027) (lf 9597722763) (lf 9597722763)) (lf 3825639445) (lf 66526426767385) (lf 3162407)) (node (lf 99516339658901) (lf 103366643826858) (lf 1008927826794610844) (lf 3440993)) (node (lf 121508719730829) (lf 58829174317131) (lf 136904835915945) (lf 1335440)) (node (lf 11342766217) (lf 6510223433) (lf 1103514964915290292) (lf 16643981342))) (node (node (node (lf 112710479126669) (lf 133054732320846) (lf 112710479126669) (lf 112710479126669)) (lf 31339772698647) (lf 9150593986187708924056) (lf 3211577)) (node (lf 1253401) (lf 103916332548268) (lf 123709890961617) (lf 3359083)) (node (lf 2214846493) (lf 129206509461643) (lf 1062978719843958954) (lf 10200793112)) (node (lf 102816082649227) (lf 12470404363979179180050) (lf 16711884985) (lf 1335397))) (node (node (node (lf 88520417992841) (lf 136354475212896) (lf 88520417992841) (lf 88520417992841)) (lf 3825655861) (lf 990912328639266970) (lf 3293509)) (node (lf 1269787) (lf 1745097) (lf 1089999767986790562) (lf 3424627)) (node (lf 319523) (lf 13758980237) (lf 1990771) (lf 10201563160)) (node (lf 11745443982) (lf 7852433491) (lf 3195139) (lf 14631157850))))) (node (node (node (node (node (lf 155655) (lf 15704899690) (lf 155655) (lf 155655)) (lf 63225610018867) (lf 7852433429) (lf 3326211)) (node (node (lf 936836693155233932) (lf 15705350250) (lf 936836693155233932) (lf 936836693155233932)) (lf 8120639541) (lf 1810525) (lf 3342663)) (node (lf 32437673615379) (lf 1630279) (lf 958565) (lf 3252619)) (node (lf 1400995) (lf 14832738445) (lf 1666395641519816754) (lf 100066027552796))) (node (node (node (lf 110512261243017) (lf 12482797626) (lf 110512261243017) (lf 110512261243017)) (lf 133603213631667) (lf 14497235094) (lf 3408159)) (node (node (lf 12013723795) (lf 16644014200) (lf 12013723795) (lf 12013723795)) (lf 33539064422427) (lf 123709890978005) (lf 3211609)) (node (lf 981886983818403978) (lf 7047159881) (lf 127558852821158) (lf 3539325)) (node (lf 1324087979878400006) (lf 936862535504150670) (lf 68727329415253) (lf 12214255646))) (node (node (node (lf 11476787339) (lf 15435874371) (lf 11476787339) (lf 11476787339)) (lf 12148170901) (lf 14564368537) (lf 3195179)) (node (lf 17044108140563) (lf 1548349) (lf 6376087583) (lf 3309923)) (node (lf 8117414155484147122316) (lf 99739700883462732043010058) (lf 1630362445917470794) (lf 13825605710)) (node (lf 1044936279962468488) (lf 123709085573265) (lf 66528305946681) (lf 12215148598))) (node (node (node (lf 43432789794823) (lf 15369715802) (lf 43432789794823) (lf 43432789794823)) (lf 101717107957927) (lf 51133398212635) (lf 3277117)) (node (lf 101715631349911) (lf 4094107681) (lf 15101272225) (lf 3539307)) (node (lf 2214830105) (lf 1053962173398212746) (lf 68726792478797) (lf 102264782405656)) (node (lf 8633859947400709554314) (lf 133605361361107) (lf 68727329235005) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 63225610002451) (lf 14295916693) (lf 3482023)) (node (node (lf 1543675923) (lf 16644874360) (lf 1543675923) (lf 1543675923)) (lf 136901614297269) (lf 53332555816989) (lf 3293515)) (node (lf 50031738740763) (lf 12027736542807803314182) (lf 2007269) (lf 3449251)) (node (lf 1384611) (lf 44535523139655) (lf 134706483716275) (lf 119857237147676))) (node (node (node (lf 1006739467) (lf 12483076154) (lf 1006739467) (lf 1006739467)) (lf 8929043885775664726162) (lf 1777753) (lf 3522847)) (node (lf 14161436819) (lf 1414163272302936090) (lf 121510733389981) (lf 3473755)) (node (lf 85837127663781805736280076) (lf 13490512009) (lf 1908841) (lf 3441023)) (node (lf 127005875314855) (lf 1712209) (lf 112434528969722038816768052) (lf 14630469662))) (node (node (node (lf 13624500363) (lf 1015875) (lf 13624500363) (lf 13624500363)) (lf 16443187381) (lf 16711885001) (lf 3162419)) (node (lf 30238650327047) (lf 68723570860085) (lf 53332555800657) (lf 3424615)) (node (lf 17044242358287) (lf 129206509478091) (lf 130307900334283) (lf 1876112)) (node (lf 1342130965958639626) (lf 941365585509941392) (lf 1693419988130136120) (lf 13825064995))) (node (node (node (lf 113811198713999) (lf 136354072559706) (lf 113811198713999) (lf 113811198713999)) (lf 828762948696850582) (lf 12765570287955624935450) (lf 3440961)) (node (lf 119309428007049) (lf 581699) (lf 63229100089443) (lf 3441009)) (node (lf 88521223381137) (lf 6241787981) (lf 130307833233580) (lf 123155503644696)) (node (lf 12684992653) (lf 14698569875) (lf 1711436585662906428) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 123157516910646) (lf 1543626759) (lf 1543626759)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3211535)) (node (node (lf 3422773267) (lf 133056342933606) (lf 3422773267) (lf 3422773267)) (lf 136901614280857) (lf 53332555767837) (lf 3440975)) (node (lf 102814874558603) (lf 15503843527) (lf 1612345848116297766) (lf 3187075)) (node (lf 1482921) (lf 12322848423588720623630) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 4094074931) (lf 66526963769417) (lf 3260709)) (node (lf 117108257235091) (lf 103916399583387) (lf 1008927827197329564) (lf 3318163)) (node (lf 121508719763613) (lf 15638143177) (lf 8121032777) (lf 10201727000)) (node (lf 1035927981128999074) (lf 5436465225) (lf 136905641320629) (lf 15435874334))) (node (node (node (lf 112709673787531) (lf 15369617486) (lf 112709673787531) (lf 112709673787531)) (lf 1499191) (lf 136903762026649) (lf 3424567)) (node (lf 12282175639) (lf 11658900734477227950108) (lf 12986944728738600517664) (lf 3211625)) (node (lf 10551960965571011592206) (lf 129206375243915) (lf 129758144512202) (lf 16644178040)) (node (lf 102815948431499) (lf 1728595) (lf 16712114361) (lf 15033172003))) (node (node (node (lf 113261375774858) (lf 126458870415456) (lf 113261375774858) (lf 113261375774858)) (lf 101167352037526) (lf 121510733373595) (lf 3178821)) (node (lf 7969822186296669536392) (lf 630857) (lf 133606435250403) (lf 3539313)) (node (lf 123156108116120) (lf 14027432139) (lf 893009) (lf 128653061865496)) (node (lf 96218677297294) (lf 1744981) (lf 2031840) (lf 12483674170)))) (node (node (node (node (lf 4764917767) (lf 128655075131446) (lf 4764917767) (lf 4764917767)) (lf 102816485367955) (lf 14564352151) (lf 3244315)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 1116994424494424216) (lf 68725718556701) (lf 3162451)) (node (lf 120409073868939) (lf 5973286983) (lf 128108608643239) (lf 3416479)) (node (lf 1876149) (lf 114912858267791) (lf 2007157) (lf 10469998620))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 7852204085) (lf 12691792317210304249880) (lf 3211559)) (node (lf 117108525703317) (lf 103366643826842) (lf 6510338139) (lf 3490145)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 1049465172316979368) (lf 1425552)) (node (lf 15637749927) (lf 123709085573325) (lf 1117027413064843444) (lf 1015838))) (node (node (node (lf 112711552868493) (lf 136353267253326) (lf 112711552868493) (lf 112711552868493)) (lf 1396146674501828646) (lf 1794139) (lf 3359035)) (node (lf 48932092911641) (lf 103916332548252) (lf 15101305049) (lf 3391851)) (node (lf 53328528793629) (lf 129207314768011) (lf 129207784521898) (lf 10200834072)) (node (lf 129205167055019) (lf 12470512450370236071954) (lf 136904835801273) (lf 1876131))) (node (node (node (lf 114908697059465) (lf 15033401440) (lf 114908697059465) (lf 114908697059465)) (lf 3825655833) (lf 120960977617050) (lf 3342661)) (node (lf 32437673631771) (lf 1745101) (lf 1876069) (lf 3473779)) (node (lf 352291) (lf 14832771277) (lf 64329148555315) (lf 10469228572)) (node (lf 11745411214) (lf 6241853525) (lf 3227907) (lf 15033811040))))) (node (node (node (node (node (lf 155659) (lf 16241770610) (lf 155659) (lf 155659)) (lf 63225878454323) (lf 14564368595) (lf 3350935)) (node (node (lf 936836693155233928) (lf 16241279077) (lf 936836693155233928) (lf 936836693155233928)) (lf 8120639513) (lf 53332555817045) (lf 3162443)) (node (lf 50029859659795) (lf 56630151028807) (lf 1876195) (lf 3375481)) (node (lf 1466531) (lf 15906480269) (lf 1666395641519685682) (lf 102265050841116))) (node (node (node (lf 109962438246537) (lf 113262180548666) (lf 109962438246537) (lf 109962438246537)) (lf 133602945163411) (lf 118761350283414) (lf 3440927)) (node (lf 14161207443) (lf 32439015923739) (lf 123709890977997) (lf 3342681)) (node (lf 981886983751221386) (lf 14027399367) (lf 1044962122311188646) (lf 3359103)) (node (lf 1324114368157466630) (lf 114363102478478) (lf 68727329415221) (lf 12482723870))) (node (node (node (lf 13624270987) (lf 15704342595) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 15101272265) (lf 3244331)) (node (lf 17044108140551) (lf 4094124085) (lf 6375989279) (lf 3342691)) (node (lf 8117414157133615890572) (lf 99740291179273090748661770) (lf 1630362445917470762) (lf 14630912090)) (node (lf 1400875) (lf 123709085556881) (lf 66527500640313) (lf 12482723875))) (node (node (node (lf 1216014781350232070) (lf 126458467762266) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 101717107957911) (lf 50033349713947) (lf 3350935)) (node (lf 101715094462601) (lf 499745) (lf 15101206689) (lf 3244397)) (node (lf 53328528777241) (lf 1679437) (lf 8389501005) (lf 10201096216)) (node (lf 8633913990596238000266) (lf 120410819158163) (lf 68726792364093) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 63225878437907) (lf 14832836821) (lf 3514795)) (node (node (lf 1812127763) (lf 1015909) (lf 1812127763) (lf 1812127763)) (lf 101717107875993) (lf 68725718605909) (lf 3342667)) (node (lf 85232590957988797898440714) (lf 13893181639) (lf 1892455) (lf 3473785)) (node (lf 1417379) (lf 44535523139599) (lf 134706483585203) (lf 123155772080156))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 123709890928797) (lf 3490139)) (node (lf 103914386186389) (lf 14564335817) (lf 8121032807) (lf 3473791)) (node (lf 127005875364007) (lf 53331750412365) (lf 112434676543674628493180980) (lf 15033171998))) (node (node (node (lf 7453250302387237781643) (lf 119860592590926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685058197) (lf 14564270233) (lf 3277107)) (node (lf 10256632912558071889926) (lf 68723570860061) (lf 53332555800609) (lf 3457383)) (node (lf 10551960966121102983190) (lf 113813212455051) (lf 130307900334251) (lf 15436218470)) (node (lf 102816082665643) (lf 1008921229322190992) (lf 1693419987324829752) (lf 13825761358))) (node (node (node (lf 113811198697611) (lf 14630748250) (lf 113811198697611) (lf 113811198697611)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3506497)) (node (lf 6789122479188201341064) (lf 614467) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 123705863938201) (lf 7315529805) (lf 130307430383788) (lf 10201374744)) (node (lf 15906349229) (lf 16309182611) (lf 1711436585126035516) (lf 1015843)))) (node (node (node (node (lf 2617368583) (lf 12214640694) (lf 2617368583) (lf 2617368583)) (lf 102816619602099) (lf 16443416725) (lf 3244303)) (node (node (lf 5570256915) (lf 136354877866086) (lf 5570256915) (lf 5570256915)) (lf 136901614182553) (lf 68725987057741) (lf 3457359)) (node (lf 120407060603019) (lf 126457663258823) (lf 1612345848116068390) (lf 3219847)) (node (lf 1876137) (lf 12322848423588720590862) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 7852171315) (lf 53332287234073) (lf 3309861)) (node (lf 99516339626131) (lf 102816351084699) (lf 1008927827197264028) (lf 3375457)) (node (lf 121506572181645) (lf 1663051) (lf 13282196222757368004680) (lf 10470162460)) (node (lf 1035927981531652258) (lf 6510223439) (lf 134706483601589) (lf 15704342558))) (node (node (node (lf 112710479093899) (lf 126457662455886) (lf 112710479093899) (lf 112710479093899)) (lf 31339772796967) (lf 123709622395033) (lf 3473719)) (node (lf 12282159251) (lf 103916399665309) (lf 12986944728738600452128) (lf 3309929)) (node (lf 1318945) (lf 129207314800843) (lf 129758144512170) (lf 1179772)) (node (lf 129205167038635) (lf 63228026200147) (lf 16712016089) (lf 15033720928))) (node (node (node (lf 79724190736521) (lf 128657893703776) (lf 79724190736521) (lf 79724190736521)) (lf 100617260679318) (lf 120410684874907) (lf 3195205)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 1053968771944571042) (lf 3359091)) (node (lf 123156108083344) (lf 14832738507) (lf 860241) (lf 133051108442136)) (node (lf 11745444006) (lf 5973385299) (lf 3162371) (lf 1425475)))) (node (node (node (node (lf 4765048839) (lf 133053121708086) (lf 4765048839) (lf 4765048839)) (lf 133603213615283) (lf 14564253847) (lf 3375389)) (node (node (lf 12013707411) (lf 15704490090) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 68725718491165) (lf 3293523)) (node (lf 837755303000948874) (lf 7047028807) (lf 128108608413863) (lf 3441021)) (node (lf 1026919682631073954) (lf 113813078204559) (lf 68727597867123) (lf 286750))) (node (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (lf 7852236853) (lf 12691900403601361141784) (lf 3309863)) (node (lf 954862087250813074) (lf 103366643761306) (lf 6510338127) (lf 3514795)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 1117020815994978472) (lf 12214992950)) (node (lf 12416524425) (lf 114912858316945) (lf 2039929) (lf 1425443))) (node (node (node (lf 918828892453707914) (lf 13825441870) (lf 918828892453707914) (lf 918828892453707914)) (lf 1396146674501828630) (lf 52233044189259) (lf 3391803)) (node (lf 84122774184073) (lf 103916332482716) (lf 15101305041) (lf 3441003)) (node (lf 2214846489) (lf 981897982156300426) (lf 1941613) (lf 10939990040)) (node (lf 129204361715851) (lf 14698586323) (lf 1121530463204868280) (lf 15435874339))) (node (node (node (lf 114908697043081) (lf 15435874405) (lf 114908697043081) (lf 114908697043081)) (lf 8120639543) (lf 120960977551514) (lf 3162439)) (node (lf 50029859676187) (lf 1876173) (lf 827491) (lf 3178869)) (node (lf 417827) (lf 15906513101) (lf 64329148424243) (lf 10469269532)) (node (lf 96218677297294) (lf 7852466261) (lf 3260675) (lf 1425509))))) (node (node (node (node (node (lf 548875) (lf 16644423800) (lf 548875) (lf 548875)) (lf 32439284424723) (lf 14832804051) (lf 3416479)) (node (node (lf 936836693155217544) (lf 16242221170) (lf 936836693155217544) (lf 936836693155217544)) (lf 11511308765289750364184) (lf 53332555817037) (lf 3195211)) (node (lf 32437673615371) (lf 56629748359175) (lf 1908965) (lf 3408249)) (node (lf 1859747) (lf 8707854109071898132620) (lf 1666395090623021106) (lf 10469531676))) (node (node (node (lf 109962438312073) (lf 119859250413626) (lf 109962438312073) (lf 109962438312073)) (lf 133603213598867) (lf 14497136790) (lf 3473695)) (node (lf 12013756563) (lf 1414163272303001642) (lf 123709890977949) (lf 3359067)) (node (lf 1286173) (lf 14564270279) (lf 127558852591782) (lf 3383707)) (node (lf 100617059377319) (lf 114363102445710) (lf 68727597867093) (lf 548894))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 12685090997) (lf 16711950553) (lf 3309867)) (node (lf 30238650343447) (lf 4094124061) (lf 1843297) (lf 3359079)) (node (lf 18144022454295) (lf 99740291233316286277107722) (lf 1630362445917274154) (lf 15033565280)) (node (lf 58827831861259) (lf 123709085524113) (lf 1693419988130267224) (lf 12483584058))) (node (node (node (lf 96216999387275) (lf 128657491050586) (lf 96216999387275) (lf 96216999387275)) (lf 101717107859607) (lf 12765570287955625001034) (lf 3375425)) (node (lf 119307280507017) (lf 466977) (lf 1013430876934635680) (lf 3285391)) (node (lf 6509830173) (lf 5436448843) (lf 13429788191944845590604) (lf 113259898847256)) (node (lf 12684992683) (lf 133604958691475) (lf 1711436585663037532) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 113261912113206) (lf 1335443) (lf 1335443)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3547567)) (node (node (lf 3422740499) (lf 1876092) (lf 3422740499) (lf 3422740499)) (lf 136901614297257) (lf 68725718605853) (lf 3359055)) (node (lf 102814874558611) (lf 127007486189767) (lf 57731273482311) (lf 3506553)) (node (lf 1482915) (lf 43435743043599) (lf 133605898215603) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 8929061901273685835922) (lf 53332287332377) (lf 3195173)) (node (lf 86321931657363) (lf 103916399648939) (lf 123709890863261) (lf 3244381)) (node (lf 103914386186381) (lf 15638077641) (lf 7047274569) (lf 3506559)) (node (lf 819750800968704162) (lf 5436465229) (lf 112434676557187076642734132) (lf 827422))) (node (node (node (lf 86321394720907) (lf 123159127523406) (lf 86321394720907) (lf 86321394720907)) (lf 16443220149) (lf 16711884953) (lf 3359031)) (node (lf 100615582834835) (lf 8389107765) (lf 53332287299617) (lf 3506535)) (node (lf 10551960966121102983182) (lf 129207314784459) (lf 130307900137643) (lf 15704653930)) (node (lf 96218878664843) (lf 1008921229322158224) (lf 13872496542763149099064) (lf 14630469667))) (node (node (node (lf 95667176464522) (lf 15033213024) (lf 95667176464522) (lf 95667176464522)) (lf 101167352135830) (lf 121510733439179) (lf 3522881)) (node (lf 7969714099905612644488) (lf 680003) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 123705863938193) (lf 5436448781) (lf 7315726417) (lf 15369175064)) (node (lf 15906218125) (lf 133605361344659) (lf 3129438) (lf 1335420)))) (node (node (node (node (lf 4764852231) (lf 15369420854) (lf 4764852231) (lf 4764852231)) (lf 100617462112403) (lf 9003002018649834406036) (lf 3211543)) (node (node (lf 5570453523) (lf 15436054630) (lf 5570453523) (lf 5570453523)) (lf 833265998702641304) (lf 53332555702301) (lf 3490127)) (node (lf 120409073885339) (lf 1646665) (lf 1612345298024710182) (lf 3375485)) (node (lf 1482925) (lf 12322848423038629232654) (lf 1099011914909499570) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 12483264570) (lf 5033517067) (lf 5033517067)) (lf 4094107701) (lf 66526963769369) (lf 3326245)) (node (lf 117108525670547) (lf 846779546229620890) (lf 995415378645057692) (lf 3408225)) (node (lf 121508719730837) (lf 50033081294923) (lf 136904835915977) (lf 1179678)) (node (lf 12416524455) (lf 6510223437) (lf 136905641074869) (lf 16241279006))) (node (node (node (lf 95118293082253) (lf 128656685744206) (lf 95118293082253) (lf 95118293082253)) (lf 31339772796951) (lf 136903761928345) (lf 3522871)) (node (lf 100065759912082) (lf 103916399599773) (lf 12986944728738332016672) (lf 3342697)) (node (lf 18144022470681) (lf 120410416439435) (lf 129758144315562) (lf 85772107743256)) (node (lf 129204227498123) (lf 63228026183699) (lf 16712016057) (lf 1876003))) (node (node (node (lf 114908697059469) (lf 133055940280416) (lf 114908697059469) (lf 114908697059469)) (lf 1515577) (lf 120960977617098) (lf 3227973)) (node (lf 7969822190145161560200) (lf 1679561) (lf 1089997568963535010) (lf 3391859)) (node (lf 1335331) (lf 15906480331) (lf 202317388120144) (lf 136349643374616)) (node (lf 96218677297294) (lf 6241820755) (lf 3187075) (lf 13825851470)))) (node (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 133602810945683) (lf 14161600663) (lf 3490077)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 33539064487979) (lf 105180088500219139439820828) (lf 3342675)) (node (lf 981870491076804746) (lf 5973352521) (lf 127008828350631) (lf 3473789)) (node (lf 1368103) (lf 114363102478534) (lf 66528306159701) (lf 1335326))) (node (node (node (lf 13624254603) (lf 827459) (lf 13624254603) (lf 13624254603)) (lf 12416622771) (lf 15101272277) (lf 3326247)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 6510338079) (lf 3539297)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 1925227) (lf 12483428410)) (node (lf 15637881001) (lf 123709085573321) (lf 66528306077785) (lf 1425571))) (node (node (node (lf 1171471) (lf 123159932829786) (lf 1171471) (lf 1171471)) (lf 1396146674501730326) (lf 51133398278219) (lf 3506491)) (node (lf 101715094462613) (lf 103915929829532) (lf 15101304993) (lf 3457387)) (node (lf 53328528793625) (lf 1053955576194228362) (lf 8389501035) (lf 11678187544)) (node (lf 129205167022219) (lf 16309199059) (lf 68727329366109) (lf 15436374118))) (node (node (node (lf 720655664502898824) (lf 15436914790) (lf 720655664502898824) (lf 720655664502898824)) (lf 66524279136281) (lf 990912328639266970) (lf 3211591)) (node (lf 50029725442067) (lf 1876181) (lf 860261) (lf 3309941)) (node (lf 811043) (lf 14027432077) (lf 63228563054643) (lf 10940022812)) (node (lf 1466419) (lf 5973385237) (lf 3285391) (lf 1876142))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a452c3e90841 0x12f41c848a78a02 0xbc428848a9876a 0x163421148ab85d6) (w 0x5fc289458d84de 0xcb418048ad82f2 0x22c639386c6915f 0x199c310c7270c41)) (q (w 0x1cea45ac14d1167 0x14b443c48b7877a 0x42c0a648b990e6 0x22f6021806e9177) (w 0x1ac45fc3bd0749 0x1724305870c9183 0x183c337470d8d9a 0x230e07c82ba8cdf))) (q (q (w 0x19ac462c70b0e11 0x1baa464c5c9118f 0x42465c7090e16 0x42c41448cd86b2) (w 0x23462798520919f 0x1ae2469c44d0601 0x135a35cc7090e16 0x171a384c161097e)) (q (w 0x42c41748d58a5a 0x28c00848d790ca 0x236e31086b491b3 0x183446ec72f0bdd) (w 0x23860a888df8c52 0x238e30887250bdd 0x1c9c38248e58e0a 0x23a639386b491cf)))) (q (q (q (w 0x1ad4475c7270e49 0x135c477c5ef11db 0x23ce458870491e3 0x23d629688d50a22) (w 0x172a47bc7270cb5 0x182c36648f991ca 0x1c1247ec51711f7 0x239446a48eb91d6)) (q (w 0x239e473864e91ff 0x1722480c35508ed 0x9dc137490391ca 0x241e0dd853c920b) (w 0x22ba484c3e908ed 0x24361d3890b86e6 0x1c94487c7270dd1 0xef41e083009223))) (q (q (w 0x33c112826e9227 0x166428f8274922b 0x5843da4917844a 0x18ae307862a9233) (w 0x159c33b87030dc9 0x88c137456785ea 0x247611182b89237 0x1cc248fc1610f65)) (q (w 0x1e2a490c5ef0c1e 0x1e92491c2e9058e 0x9ba492c7a103b6 0x3041374927819e) (w 0x145c0cf82749253 0x24b6085814e9257 0x1eaa486c90d0751 0x1eb2497c4bb097e))))) (q (q (q (q (w 0x24be497885f0986 0x42498c1610e8d 0xe9a499c185044e 0x1c4c32549358786) (w 0x624108862d0c97 0x24de13e825a8423 0x16ea49cc34d073d 0xb2c2f4493b8496)) (q (w 0xcb4213493d8b52 0x243c363493f864a 0x1142ab490f8aee 0xb0c461494183f2) (w 0x57c06381509187 0x251611f82289287 0x19da4a3c8f70ccd 0x127c17a86af0e06))) (q (q (w 0x252e0d685229293 0x253638c871b0d6d 0x1aea4a7c6110e2d 0x1bbc34a49518d7a) (w 0x1a5e35e869692a7 0x13524aac6090ca5 0x1c6c334495791b6 0x45400849598e32)) (q (w 0x1c9c353495b8222 0x19724afc6b512bb 0x258e31189618e36 0x25963e3895b104d) (w 0x44c3e8c7d10021 0x25964b28117021e 0x424b3c95d0e2d 0x1f5400849698fde)))) (q (q (q (w 0x25b63e3801092d7 0xbd44b7c6050cf5 0xefc18049718c6e 0x25d6189839e92e7) (w 0x17ba4b9c4a512e5 0x248432b49778e56 0x234e22188d29243 0x4824bcc1ad03e9)) (q (w 0xc02090c1230016 0x1f6c00841238776 0x193e393864e8fb7 0x172a4bdc8e704bd) (w 0x193c33348c7918e 0x25f60ff82a88c9f 0x42312c9550c49 0x73c0fc47c38f86))) (q (q (w 0x26060d6827492ff 0x18a24c1c71b0e31 0x9f443c460d8c1a 0x1c5431749859026) (w 0x19324c3c1890cb2 0x17fe31982130bfe 0x6724c4c67305e9 0x18da3f7c88f0fde)) (q (w 0x19ec302c1890c0a 0x7f211cc2f50472 0x142c2c9463780da 0xae24c6c5051317) (w 0x108a4c7c2bb008e 0x61413a499187d6 0x76c0fa49938302 0x265e0ed8556932b)))))) (q (q (q (q (q (w 0x15524ccc9610ca1 0x6b40fd499b89e6 0x267e393868e933b 0x1c6c35449a18d6a) (w 0x269627985989347 0x145a4d3c30d074d 0x254c31349a98afe 0x104c09b80be8c4f)) (q (w 0x13143d04413849a 0xd5c23b49ab8fee 0x26be0d68526935b 0x1e6a4d8c1ad03f9) (w 0x20224d9c2c9058e 0x22724dac78105a2 0x21aa4dbc79505a2 0x14524dcc7b90986))) (q (q (w 0x131442d49bb8a5a 0x261c14349bd8f72 0x1efc00849879112 0x264e4c98010937f) (w 0x1eca3e6c7cd0021 0x1ed24e0c873097e 0x27163db89c389d6 0x21dc4e3c4eb10e9)) (q (w 0x2fa4e4c9c5097e 0x12fc43849cb8486 0x12fc3cf49cd8f62 0x3f442f47d58faa) (w 0x142c2c849cf8f1a 0x7640fc49d18a0a 0x108a4eac06d13a7 0x276622189d787c2)))) (q (q (q (w 0x9ba4edc1810361 0x1bb24eec0cf0442 0x155c27c460b8c16 0x123c42f46ed8092) (w 0x155a4efc78d10f6 0x15b24f0c1e703da 0xf424f1c50906fa 0x1b624f2c2f905f6)) (q (w 0x27a638289e78e4e 0x27ae2bb88cb0b99 0x1fa37cc70b0df1 0x1bd24f6c03d0086) (w 0x65c14c49ef8e4e 0x1ac39b49f18322 0x27d62af85ec93e7 0xba2303c6070e32))) (q (q (w 0x279c38b49f792b2 0x1ba24fdc54313f3 0x1c6c32849fd93de 0x253c37a46518dee) (w 0x8fc12382ba8deb 0x27fe4c18706929f 0x7e2500c5c90bce 0x251c1544a03839a)) (q (w 0x1c4c2fa4a0585d2 0x624004862d140f 0x282e2cf85ca9413 0xaea506c59d0f71) (w 0x1c6c37b4a0f8586 0x284e4f787049423 0x19462c1865104b9 0x1b2250ac19f0a2d))))) (q (q (q (q (w 0x226a37bc6f70e36 0x28343dd4a1784fa 0x17dc2fa8008941b 0x184436c85448beb) (w 0x1b662ce85848bef 0x2666153899904c1 0x286612f88e70b99 0x1dda50dc71713e9)) (q (w 0x1fc250ec27b04fa 0x157c2f34a1f84fa 0x288e2af85429443 0x42512c27f0eb1) (w 0x183c3304a278142 0x28a62ce85ea8c1f 0x154a515c27d10b5 0x141427b4a2d86aa))) (q (q (w 0x23dc38b44f7830e 0x17a2518c2a9145f 0x1242ad4a338592 0xd541d44a35808e) (w 0x10c022855a946f 0x28ee29685cc9473 0x28f625e84bf0f51 0x28f442784c50f59)) (q (w 0x28fe4978355147b 0x2812520c1c503f9 0x76c0fc4a43858e 0x290e1048a42948b) (w 0x291e3ac84bf0ed5 0x292640984bf0f45 0x1202525c2090b0d 0x42526c11907d6)))) (q (q (q (w 0x193c12e47d58faa 0x1c4c3164a4f85d2 0x1fea528c1890d36 0x1b4529c7a1097e) (w 0x295e08c847a94ab 0x296643a84bf0f69 0x7e236fc6ef0dbd 0x8241544a5b83ce)) (q (w 0x1b6e38d86da94bb 0x96a52fc60f054d 0x18260ff86090ca6 0x19cc329c7130d35) (w 0x19cc38986848d37 0x25ca1a1c2f50686 0xb043e346858946 0xc023e3c0110306))) (q (q (w 0x108c1868973887e 0xc342134a618852 0xa6a532c44514c7 0xfa42404a678496) (w 0x29ae38586ca94d3 0xc02536c3130751 0x10341804a6f894a 0xdec49f842314e3)) (q (w 0x29d6050847a94e7 0x29de21f84450601 0xc0253cc1910535 0x128c5374a7b880e) (w 0x29fe1cc842094fb 0x151a4fdc9fb0bd9 0x6bc2914a818dbe 0x48e1df81229507))))))) (q (q (q (q (q (q (w 0x9bc542c1b713b5 0x42544c275150f 0x1c5c2f6475d8eba 0x281c33946118c22) (w 0x2822339c2f50012 0x16ea503c201040e 0x62c0084a8b849e 0x2a3611182748317)) (q (w 0x622547c2230581 0x2a462d3897192e2 0x1fea27ac50509e9 0x12d2549c7f7097a) (w 0x1bc2259c4b305f6 0xfa421144b58d7a 0x2a5620885908de3 0xe7a54bc3e308f6))) (q (q (w 0xc9c2114a9986aa 0x17fc0c44a9b8852 0x2a7606a80108bff 0x134a54fc1f90e75) (w 0x3e4241814d11b6 0x2a861f48a6908ee 0x2a8e240837508f5 0x13da552c2230b31)) (q (w 0x85c1374aa78a3e 0x2aae38d86229553 0x134a556c59d11f1 0x268c3944aaf91de) (w 0x2ace2f784671563 0x19ca55ac4bb0912 0x164219ec337067a 0x1241af4ab789e6)))) (q (q (q (w 0xba255cc47b08ee 0x231c1744abb85a2 0x184630886a6918f 0x2aac35446a788ce) (w 0x115422883008d53 0xcec07e846a9557 0x91412782b8957b 0x236e46d84d6957f)) (q (w 0xd72560c0fb0299 0x21a561c30107ba 0xc4c2144ac5804e 0x2b26244846a958f) (w 0x2b2e02480410749 0x2b36234895f09a5 0xd1430186650d19 0xa142e64acf8012))) (q (q (w 0x23942e64ad18ebe 0x1aea569c28511cb 0x18d40c444b5896a 0xff411e897095ab) (w 0x2b5e38b85e70bda 0xba256cc2230b25 0x2b761678adb8476 0x2b7e26a82e50bd9)) (q (w 0x2b761678add0bd1 0x2b8629783b90aed 0x14f2571c1610f41 0x7fc2ca4ae58b62) (w 0x2486490825c95cf 0x2ba626b89a10721 0x2b9a575c48b0f01 0x237c0a64aed8b36))))) (q (q (q (q (w 0x2bc616182bc95df 0x1442579c7051475 0x2bde3678af58a5a 0x15da46dc8db0299) (w 0x13c0264af9876a 0x2bf60ef8a8e95f7 0x135a57fc3b109ad 0x1c9439386b5076a)) (q (w 0x1b2c57a4b018bde 0x2c0e2f7872b0e16 0x1e02582c15f0ebd 0x237c45d4b078286) (w 0x2c2635b84d291bf 0x2aba585c7290bdd 0x237c3f94b0d8932 0x1c6c5854b0f8f42))) (q (q (w 0x179c589c7191623 0x2c5e2448aae962b 0x1c6638c871b0e51 0xbd238dc3b509a9) (w 0x13a457a467b8cf6 0x15b40c8853a8e53 0x165421182650bba 0x2c6617d85b10882)) (q (w 0x1e84261815f161d 0x156c2c5826c961f 0x6440eb81b10536 0x108c0698a9d0ada) (w 0x1ffc3df85b5081e 0x1af457b4a9d85f6 0x121c567846d0d5a 0x199434f83db159a)))) (q (q (q (w 0x31406180090c06 0x110c3af8b0f02be 0x1fd421484230606 0x20041f9853f0f7a) (w 0x1fcc3d0810b0976 0x34c587875e959b 0xa41c48acd0182 0x1e842618b02959b)) (q (w 0x29dc21083031637 0x1d7a58ec8010ffe 0x10dc2118b1f81a6 0x2c743fd8acd0856) (w 0x13a411282230022 0x201c54e85910b2a 0x15e43ff87bf1632 0x58458b4a9d85f6))) (q (q (w 0x1772566c4bb1012 0x8a44a281930a76 0x38c072807e9633 0x10414b85f107a2) (w 0x14ec15e85dd1596 0x15b40c881ed03de 0x28c0088b19043a 0x16442ca84230a9a)) (q (w 0x38e17d85b10882 0x1c1414bca1f0b91 0x13a428886c70e4e 0x15b429681e90ab6) (w 0x166c20784210606 0xf4640082fb0ffe 0x14b428888f30b99 0x10a4181854d9002)))))) (q (q (q (q (q (w 0x28c06b48f384fe 0x10ac221875f11e6 0x164427485950fe2 0x287c2a648f387a2) (w 0x54258ec4210606 0xeac26783a500be 0x18a439386e90aee 0x2bdc28886bd0d8e)) (q (w 0x12ec400855d0a5a 0xc0c0608b1d0f42 0x13a447984210846 0x38c40383d10b22) (w 0x1fe454e87bf0ffe 0x195450f825c8c53 0x14b428886cd0dde 0x195606088010fe2))) (q (q (w 0x1952479c90f0a21 0x29dc53084210606 0x13a40ff86290ff6 0x201c1e885910b2a) (w 0x1ffc3df8a9d01c6 0x1cea071c7f905f6 0x18a600883d180d2 0x27aa32ac3c30e75)) (q (w 0x1fc413f852d076a 0x2c3a487c75f0aba 0x1d7c403890f0446 0x110c22087fb0b2a) (w 0x3042158a77081e 0xbec3ff84290842 0x1c5c56f490f9002 0x23a426849eb8d6a)))) (q (q (q (w 0x23a62f784890e4a 0x2a762f787190bd9 0x1e0256fc1df1265 0xc544874af7891e) (w 0x38e3fc80e30fee 0x243e114800b03c1 0x17bc156860f0e61 0x2c7651785ec961f)) (q (w 0x1fcc590c2cd0552 0x7fc05380110236 0x1efc4ad878101f2 0x120c20888090b2a) (w 0x1574071848108ee 0xc5405188cc81c7 0x103c466c4210846 0x152c3df85910b32))) (q (q (w 0x232c2bb40e381c6 0x19bc55d454b91aa 0x19c432b48cb8d7e 0x240e50f89028caf) (w 0x1c662f787190bd1 0x1aec35e87210bd9 0x2c8e16682a892b7 0x1fca592c72d0bdd)) (q (w 0x9a40d74b278572 0x2b962798ae50a46 0x108c57281910ad9 0x103c3df87ff05f6) (w 0x38c27985910b32 0x2b9618a842081c7 0x29c04e815b160d 0x1cec03480110f42))))) (q (q (q (q (w 0x1c9c38b85ed0586 0x1efc2f78aaf0e4a 0x2ca65708ad6960f 0x2c1c39287270dd2) (w 0x1ff43de87f50bde 0x1342583c3a51002 0x1c9c35a86e91652 0x1ef43fa85ef0e4a)) (q (w 0x1082594c8010ffa 0xed45944b2b8856 0x2c1e5838b298fee 0x2cb63df86290749) (w 0x2c1e24484bb160d 0x2c1c2ca859b1629 0xe041bb83650aba 0x122425d838506fa))) (q (q (w 0x1ffc07183011012 0x10c56f81e0960f 0x2cc626187a0965f 0x13a42f88b1b100d) (w 0x20043df8b2f0ab6 0x1c1413682969637 0x14440d886c70e4e 0x24ec2dd852d0326)) (q (w 0x166c27485f1100e 0xc0c58d85950b32 0x1ffc3df839f074a 0x10ac21141b19002) (w 0x1c9c38285cd052f 0x17bc49087250182 0x1b1e29687f1143e 0x1984154810b0f41)))) (q (q (q (w 0xb242f787310ce2 0x201c36382230fe6 0x202440081ff0be2 0x1fec0d887f70982) (w 0xddc1be8569160e 0x198607187ff0602 0x19c6296859b1205 0x64c33889db04d9)) (q (w 0x17c4403893b0b76 0x1fdc26086610b2a 0x15a41be83770362 0x1ffc07183011002) (w 0x1fe20d8cb070ff6 0xe041bb81b108ee 0x6c63ff80e30602 0x148c0d58adf121d))) (q (q (w 0x9140ce85bb0a72 0x13cc2c885990ab6 0xc041bb85690362 0x38e3ff87bf01c6) (w 0x1efc1d283ed0c51 0x6c6071855d1652 0x18a61648b1d054d 0x11a4330c95f09a9)) (q (w 0x1352338c10b02c2 0xb2459346c795c6 0x12240d849038586 0x12ec1b2837d1012) (w 0x163c4818a9c8363 0x15b424481e90ab6 0x15743ff81b11012 0x6c63fd84bb01c6)))))))) (q (q (q (q (q (q (q (w 0xddc487c3df0601 0x6c60d880e30ffe 0x38c0d883e90ff1 0x17ba583c5f10363) (w 0x2b4c3af49119222 0x1d7a569c42b0892 0x1cec1428b1b82e2 0x2bda58ec7050b9a)) (q (w 0xc7c39d8ad702de 0x1c9c3748b1d0aee 0x2b4c27385ef0e4a 0x1fe459687f70982) (w 0x1ef43fa83ed07d2 0xd94400852d0ffa 0xddc1c0837d1012 0x201c0d880e30aba))) (q (q (w 0x38c3ff890f160e 0x2b4e052826e8363 0x14e457bc1ab0a45 0x16cc10c8592960f) (w 0x2c9e2f887fa963b 0x27aa33bc67705e9 0x25d43fb83b511c6 0x1574180837706fa)) (q (w 0x202424484bb0362 0x2c9c07183df0ffe 0x11f4023801093d7 0xc041bb83810ab6) (w 0x2ca63fc83e307de 0x38c3ff87bf13d6 0x14a24f5c1b109e6 0x1972483c521120e)))) (q (q (q (w 0x2c46155865d9622 0x1fcc3d082c90216 0x156c40481c503be 0x1fdc00883770982) (w 0xf7c1f683130602 0x13cc07187ff0f7e 0x2cce12782ba965f 0x13cc4f58b2f120d)) (q (w 0x1efc59487ff0362 0x6c427980e30ffe 0x6c62e8842281c7 0x27ae11280d50b2a) (w 0x1352566cacd0f41 0x23843d04b298d6a 0xeac26783a500be 0x34458287a0899f))) (q (q (w 0x2cb2582c7bf0022 0x1354582800b116e 0x1c9439386b5099e 0xd2c25d84890bde) (w 0x10ac21188090182 0x23bc26844cf959a 0xed425d88e8916f 0x2024572842b0fee)) (q (w 0x133e3ff8301099e 0x1fc455080c70ebd 0x27ac0ad842b089e 0x443d08a530846) (w 0x131c3df8acb144e 0x131c54985ee91d3 0x134435d86bd0e5e 0x2a4c57283b50856))))) (q (q (q (q (w 0xdec3c088e90fee 0xd3c23b84830956 0x131c26787f91546 0x133e59387ff0602) (w 0x1c9c35a816109a9 0x11da397c5ef0e4a 0x27ae1a788e9894a 0x6ec29d4a278ff2)) (q (w 0x2b360b7873a9543 0x1652593c3c50e75 0x1442596c5b30432 0x42c2354b2f89d2) (w 0xe7c1de88bc966b 0x14441818421121a 0x17bc395870b0d96 0x154c27485570ffe))) (q (q (w 0x38c3ff83010696 0x1fec403852d0976 0x16540cb85ba917b 0x4408c80a703c2) (w 0x22f43fc8aa3008e 0x38c3df834b0aae 0xbd245ec7ff0602 0x1acc18286798cf2)) (q (w 0x62427486350a22 0x166c2d385a90b22 0x1af438786cf11aa 0xed429684d10d76) (w 0x1fe41a784768c6b 0x10ac31a84830912 0x22f43fb8a9315ca 0x1ff43de87f50ff6)))) (q (q (q (w 0x1ffc18083651002 0x17ba31ac4cf100e 0x23a43fc46bb8986 0x1bbc39687a10d76) (w 0x13a418185110d9a 0xd2c1dd8553073e 0x1732366c8010a5a 0x1b3e13f86bb11d6)) (q (w 0x16ea387c4e90b21 0x22f62c88599048a 0x13a440382850a99 0x18fa2a6c7ff117a) (w 0x169c0d182f512de 0x1c1436588d50a26 0x1c9439587270e16 0x1fd43d086cf0d76))) (q (q (w 0x201c29687fd0f7a 0xc243ff88bd09d2 0x289c400854d060a 0x2b9421584490ebe) (w 0x38c31a86cd0fee 0x201c3ff830106ca 0x1ad438444cf899e 0xba22a6c7a111c6)) (q (w 0x202231ac28502c6 0x1ae42e344cf899e 0x108c068875e8c7f 0xbd2365c42b086e) (w 0x1c9c594469b8d36 0x202432d848902be 0x42c2f882ad0ff6 0xeac3d0875f0986)))))) (q (q (q (q (q (w 0x1fcc58c83a501a6 0x155c0ef8043038a 0x2b9405188cd0022 0x1ffc3df84410846) (w 0x1af4356465b83fe 0x1c9c35a86c68d5b 0x196a366c5ef0e4a 0x133c2d8859501c6)) (q (w 0x1b3e20684768cb7 0x1202385c11b0901 0x23340088557008e 0x1fe422084230146) (w 0x165407187bf0cb6 0x154a32dc4cf0b62 0x2c0c4004725919a 0x233647f88008e57))) (q (q (w 0x2b92474c0bb082d 0x232c26948eb887e 0x154c025835c9197 0x13a4395496f8aaa) (w 0x197632e82a8944f 0x1c92581ca270b21 0x289c2cc47258b16 0x10841818b030e4a)) (q (w 0x133c07187bf087e 0x17ca392c65b100e 0x2c7a32dc7250cb6 0x2b92392ca1f050a) (w 0x2c0e21f84a31202 0x2c0c58ccb310ff1 0x1c3638685109607 0x294a58fc59b09d2)))) (q (q (q (w 0x133e267865b1606 0x196e18180c10849 0x122435d88ed09a9 0x23b607c84688d77) (w 0x2ac62f78ab108d1 0x8940c8853d1505 0x16c4499801103c2 0x2a0e02585990b22)) (q (w 0x2c0e15781e703c1 0x2a0e3ff87bf1505 0x1ffc54185f11179 0x133c4cd84f30aa6) (w 0x23642114a8381c6 0x2ca602587bf11b3 0x2ca259bc3130841 0x16442cc899b081e))) (q (q (w 0x133c07184f30aa6 0x13440a18aea9653 0x4436580a7013a 0x22a434787270d6a) (w 0x1efc40389070606 0x1a3e3fb83b50ffe 0x164434785d111b1 0x2a4c3df85991606)) (q (w 0xdd41a583790ff2 0x1fec5948301069e 0x12c19a87ff1506 0x133c4cd84f30aa6) (w 0xc0c1ca44cf81c6 0x30437784270d2a 0x1a3e2f788e10e5a 0x272a34ac1b9004d))))) (q (q (q (q (w 0x61c27a46cb813a 0x8b60c2822c89eb 0x6d20d7c181035d 0x142c2dc41b58302) (w 0x13e60c384f88b73 0x782115c1850455 0x60c0f241e18306 0x78e0c181e283cb)) (q (w 0x8ba0d9c1810365 0x614114422f830a 0x1bbe285893a8453 0x14ea2ddc50b0b75) (w 0x141c29e453b8a0e 0x15b6284856c8a7b 0x25122b5c5090ad5 0x10445454727830a))) (q (q (w 0x1efe0c28b028e5b 0x16b20e5c17b0395 0xbac18545ad8a06 0xd1e17683468617) (w 0x14d21a2c2ed0689 0x140c2d7453589fe 0x16ae28185aa8b5f 0x83a109c17d0425)) (q (w 0x5e40d1420f82fa 0xf6617783d88347 0x7221edc2ef07b5 0x5e40d241c982f6) (w 0x13be0bf84ee834b 0x13c2276c17f09d9 0x12fc4a144f182fe 0x24ee06889d891b3)))) (q (q (q (w 0x2b2245dc4c31175 0x5f410849438976 0x25163f489868423 0x1bb24c3c2ed159d) (w 0xbb419e46ed830e 0x272e25e8ae8867b 0x236a4ecc4bb162d 0x12fc35d48db897e)) (q (w 0x180630080088d77 0x22301c6030011 0x17ec00445f98bf2 0x262fe80088bf7) (w 0x6222fec62d0311 0x18c40c4462d8c5e 0x62631981888c5f 0x17ba17ac67505e9))) (q (q (w 0x1af430f45ef8e62 0x18c638986c08c3f 0x18e2319c7130cf9 0x1c4c32046398e26) (w 0x190e38a86428c83 0x17e233ac7150d0d 0x1c5431645f98e2a 0xbd638a82f48c5b)) (q (w 0x18ba2fdc7030bf5 0x1c0c33b462f8e06 0x2637380088cef 0x1a020c4c6e70311) (w 0x1acc345467d8d66 0x1a1e359869c8d03 0x19e2300c6b30c01 0x199432446798d66))))))) (q (q (q (q (q (q (w 0x180e33286028c93 0x420c0c1810021 0x61c008418f831e 0x5de0bb8010830f) (w 0x420c1c1830021 0x6340084185830a 0x19963e48010831b 0x42345c7d90021)) (q (w 0x1f7c008469d8f3e 0x1af63f380108d67 0x42360c77f0021 0x1f8c00846e78fd6) (w 0x4639c80108e07 0x672006c00d0339 0xbc4277400f801e 0x13b617884ec833b))) (q (q (w 0x672277c2f109e1 0x13f4276419d89fa 0x13be27e84ee89db 0x1cb2278c50509f1) (w 0x11c37644f98a16 0x1ffc48784ce8ddb 0x1c564d18b0a8e27 0x5b40a182430179)) (q (w 0x139c24780f90f02 0xdd4233846d0f7e 0x155419a837906a6 0xbec1e9858f0aa6) (w 0x3fc19e472d9662 0x12bc23384690f02 0x3fe3de87fd0906 0xba42f085e315ad)))) (q (q (q (w 0xff407f84e702aa 0x109c39285cd0b92 0x1cac18183050612 0x1ff4396859309d2) (w 0xd941e987bd0fea 0x2c2c4d188e30a5a 0x25dc46285ef0cde 0x20041f68b31164e)) (q (w 0x10ac2248ad081ff 0x1cc6181839e867b 0x1fdc274834b0e56 0xcf439680ff0b26) (w 0x2c9c2968977118a 0x2cc44008b0b1346 0x163450f40ff87da 0x166c37785c90e4a))) (q (q (w 0x25dc462833d01fe 0x17c440488070a5a 0x2cc407182fb1002 0xfa43fc8713099e) (w 0xf9c0c140ff899e 0x61219ec04b0602 0x2a40c043e78156 0x14f40f082bb0a46)) (q (w 0x16ec0c98197049e 0xbec2f883e70b26 0x12c26787ff067a 0x38c27985531336) (w 0x40459140ff81fe 0x16361328726867b 0x1c142f482e10b91 0x1c4e58588e31306))))) (q (q (q (q (w 0x166c296855f1662 0x17c42c88809100e 0x200c3fc880109ea 0x1ffc18083df01fe) (w 0x2ae41ab81848e4f 0x128c2cc80a708ee 0xc0439383e3152e 0x1c9e07f84f50ffe)) (q (w 0x1e02395c00d0309 0x238c579472d959a 0x1dfe16382e88e73 0x25c23cfc2851575) (w 0x14c44b847bf863e 0x1f660528a888f93 0x78a3efc1e705bd 0x78e16082bb03ce))) (q (q (w 0x9ca3f1c8e30ccd 0x9dc50f8725033e 0xc7c18c85cd0a2a 0x169c2bb86050cf6) (w 0x1ba438288fb0b52 0x1ff44718b250e26 0x2cc429687bd0fea 0x17c440488070abe)) (q (w 0x3fc40188010ff2 0x22f23f3c72706ca 0xbec3f385f107d2 0x3fc27a87ff0e4e) (w 0x1f9e32b825c8e4f 0x16623f5c4071529 0x53a487c5930812 0x288a313c3970c4e)))) (q (q (q (w 0xd82541cb250dbe 0xe9c1cf8a8b808a 0x2a0e54188029527 0x1fe254ac1050f41) (w 0x1fdc26083df1572 0x13a419d89fa9593 0x12b43f587f9136a 0x20242af84830946)) (q (w 0x2b465418808959f 0x1fc429582690a45 0x7fc06089210e26 0x13a448785910b36) (w 0xcec211872515a2 0x17c44038ab90ff2 0x1fdc56788090abe 0x200c39387ff0602))) (q (q (w 0xc041ef843f01fe 0x18143624ad18ffe 0x1ef43fe819d15ba 0x238c38b86670af2) (w 0x2bae21f8b3695d3 0xc043938ad107be 0x2b3c5644ad18ffe 0xf7c57588030fee)) (q (w 0xc0439380ff15a2 0x257450d4ac98ffe 0x17b44b3846a9437 0x259e166848f0202) (w 0x13a41c88303120d 0x1ffc46e8a830d2e 0x2b462998970959f 0x2af2488c9110aed)))))) (q (q (q (q (q (w 0xf4c3874aeb891e 0x279c27485428e1f 0x17b41e98717117a 0x120c25789b50d4e) (w 0x2af2579c2fb0ffe 0x1e044da848f0c22 0x2bcc2738acd0f42 0xcec2f8855f164e)) (q (w 0x184607f88031592 0x120c25789b51539 0x26d42478a9c95e7 0x2bcc2738acd0f02) (w 0x18443fb83bb0abe 0x184607f88031592 0x1fda55ec7151579 0x2bce19a833b12ea))) (q (q (w 0x157c2868ae91505 0x200c579815d1006 0x1384224875f0f42 0x184607f86110e4e) (w 0x1652393c6030d3d 0x18444044ae987a6 0x2a762af8a9c8c23 0x28bc1554af39006)) (q (w 0x2c0e0ff8904945f 0x1e0416481170fe5 0x1e8258bcabb05d2 0x2c8e1428b1702ba) (w 0x22f419a84e91505 0x1ffc40483e908ee 0x1fe425282fb01fe 0x11da07fcac90c22)))) (q (q (q (w 0x17c407f461186e6 0x2ca61f6842881ff 0xfa423b83491355 0x2b2407f8b19094a) (w 0x2b264c185ea81ff 0x17aa59cc3030721 0x2cf64da8b3b9626 0x20142ce84ad0906)) (q (w 0x1ffc180880901fe 0xc0425187f91662 0x19bc1744b318ffe 0x25664ac8aba967f) (w 0x1a9a598cb31100d 0x1e825a0c55f0676 0x17c45984b4395de 0x2d163f182e89663))) (q (q (w 0x17ac19e857d08d1 0x2d262be85ea968f 0x10825a5c14d0f41 0x2ce61e9845f1672) (w 0x15b40f489030bd1 0x7fc274896f0aba 0x202422d85850b02 0x159456885c89207)) (q (w 0x17ac2f38725059e 0x240c1e98b390846 0x1c1438b8a110d2e 0x1fdc4718b0b11ba) (w 0xfcc3de87f50ffa 0x20242ce87ff0602 0x139c1d580ff100a 0x7a42b649039662))))) (q (q (q (q (w 0x154c5a6c55b15a3 0x2cdc1cc84f7169f 0x19544814b518842 0x240e4038b3109ce) (w 0x5c4337879f0ebd 0xb442f5873b0e46 0x1cb40aa859d091e 0x201c40489030e5b)) (q (w 0x2b3a3cfc0ff100a 0x195440087f70676 0x139c1d587130a5a 0x3fc402859d1662) (w 0x200c404855f100e 0x201c404872d0f3e 0x24a232ac0ff100a 0xa14556472d83fe))) (q (q (w 0x19543ff89728f3f 0x1b5633c86d48cab 0x288a481c045137d 0x167427588d513d2) (w 0x27a63f18b2292e7 0x2b3e21180a1137d 0x2c8e23b847b0092 0x1ffc1808b5387ba)) (q (w 0x2b2c4df4b559662 0x200c2af871896af 0x19545aa87f88e33 0x11ec4f4880896ab) (w 0x2d5420284510ebe 0x1ffc18086550ff2 0x2c6232ac8071662 0xc0432a843f16a6)))) (q (q (q (w 0x25c232acb310ffe 0xb244634b318aca 0x157c2bb4b55850a 0x2d6e2f8865496b3) (w 0x2d3a19ec60f0679 0xf4c2114b4f86aa 0x123c0808b4696bb 0x1f6605587d8968f)) (q (w 0x1d7a593cb2716b5 0xf6a3cfc4490f3e 0xcec559469b8d36 0x2d7e00b830a9567) (w 0x2d861da83931152 0x22da5b1c5a115a9 0xed436348b7876a 0x2d9646e89510d8f))) (q (q (w 0x15da5b3c3d308cd 0x150c5b088a90a1e 0x238c36d86970dd2 0x200c19d8b0b11ba) (w 0x143e219855d01c6 0xe4c1c8867f16bd 0x2d8621984cb05ea 0x1e825b4c16905d1)) (q (w 0x8cc1744b6b8e12 0x2b542d082830b0a 0x10cc2668b390cf2 0x121c2428b6b0856) (w 0x254434b83b50d8e 0x1be42f7866f11ba 0x1fd43de880712ee 0xf4c2104b398ffa))))))))) (q (q (q (q (q (q (q (q (w 0x2dae45484670606 0x109c21080a507e1 0x2dbe274858296db 0x1b0a5b8c3110a41) (w 0x1a1e0ce83db0d0e 0x2d7e1c98b5f0721 0x200a5b9c4f31179 0x2d84188833b11a2)) (q (w 0x15dc295852d1002 0x237459286970c16 0xbd433f84cb0a1e 0x121c3fa87fd0866) (w 0x2d0a287c55d090a 0x154a5a1c4610122 0xcec4018b7589e6 0x1ff44008b61066a))) (q (q (w 0x2dde24284870fea 0x1fd43fe8b430d35 0xb454a86029687 0xe4c1848b4308da) (w 0x15dc453833b1152 0x1a5c3058b770a5a 0x2c2c46e8b251346 0x132c26684890f7a)) (q (w 0x10cc33b86e50cf6 0x121424387f50ffa 0x201c59c88050a1e 0xed42a6450f96ca) (w 0x109a287c50f0a9b 0xda41c846e581a6 0x4c30148a786d6 0x2a561ca83910062)))) (q (q (q (w 0x26fa59cc1ff16dd 0x1abc2504b438222 0x25c1ec46af8cee 0x2b3a5b7c5830b02) (w 0x11ec1ad834f11a6 0x26fa567c7ff08ee 0x11dc23e83eb022a 0xe44018834696ef)) (q (w 0x1245a14b79872a 0x120c1f4847708f6 0x26fa5bdc4990f02 0xcd45bb4b7d86b6) (w 0x10b43fa87fd16c2 0xfac4df4b7f8906 0x1e0424a8b7e9703 0xf4c5674b7f8932))) (q (q (w 0x200c56a82310b0a 0x2dfc29684eb0b92 0x1be4462869716de 0x2624329897711ba) (w 0x1ff424a859d0cf2 0x120c3fc87bd0fea 0x10dc3af842d0866 0x2de4000830a96ff)) (q (w 0x2d8433f8689068e 0x10b421982f50cee 0x2ddc3c040018996 0xfac5be8001092e) (w 0x1fd43fe853f159e 0x120c3fc84370ebe 0x19de0608b4a8003 0x8342c38541161d))))) (q (q (q (q (w 0x1e843f98aef152a 0x109c18189bf0236 0xf4c1f580f90cee 0x2d8419a847708fa) (w 0x1ef43fa87fd0cf6 0x10b4219842b0906 0x17bc31584cb099a 0x237434b89770df2)) (q (w 0x2b5410281c88cef 0x19f401785850c86 0x151c1e985bf0cfe 0x2ae42bb839316be) (w 0x19dc1b2837106d2 0x1ef43fe80011006 0x1be426584330712 0x1a5c58586db12ee))) (q (q (w 0x1534592860b11ba 0x143c3fc8483100e 0x15dc1b885668003 0x1fd43fe853f0a5a) (w 0xc0c2134567900e 0xdc41b485428c87 0x194c5b18b6e8cef 0x13ac33b86791312)) (q (w 0x182c00085671006 0x2c2c59286f90db6 0x1fd43fe8b7f12ee 0x10b4219850f0f7a) (w 0x6403854d0996 0x20122b3c3e91645 0x153421585670002 0x628787f90906)))) (q (q (q (w 0x12e2287c6050dad 0x10822a6ca69022a 0x2534269467f8622 0xbe426746898bd6) (w 0x153236bc7ff16e6 0x133c1ad82f705f2 0x25c393454d87d2 0x25e2c0858316de)) (q (w 0x2882000c00116c9 0x45453447278b3a 0x46c1ad847c929b 0x2c8e36580f2959f) (w 0x38c0f482f70ad9 0x2d2e2798b750ab6 0x2d8629483290a45 0x16ea4e5c3b51395))) (q (q (w 0xdd44b74b7d849e 0x8aa5bfc4f316ea 0x2e0e16082bd0482 0xba24abc9570299) (w 0x44c15e48c99192 0x1cea5c3c1df170b 0x29c1374b89878e 0xc0c2904b8b8142)) (q (w 0x165407c897c971b 0x15c42e44b8f88f6 0x16a42d38b309723 0x2e562f685eb1727) (w 0x22f25cbcb0b1306 0xcd45b34b9987a6 0x1b5e5a586d716cf 0x17aa5a5c4e91731)))))) (q (q (q (q (q (w 0x2e242734b998b86 0x1e044da86349737 0x2c6e39d8b1b0c6b 0x288a5c4cb8901fd) (w 0x1b6c19d8ab31696 0x7542b64b4b9616 0x2b365668b1a973b 0x2c6e2ad8b9d0aa5)) (q (w 0x2e761d785650aed 0x11242a9837d09cd 0x27a42c0875f09d2 0xd3c4f5847d07a6) (w 0x27a64bb86f90b3a 0x27a432a8a771735 0x1ffc2f7866f159a 0x202440280010ff6))) (q (q (w 0x10ac3cf49e9900e 0x11f419a8b5e8f3f 0x1fcc56a81170cfa 0xb3c29685330756) (w 0x1c4c27382c9136a 0x1e7c2af8acd0bd2 0x237433789830d2e 0x27a440185ef1616)) (q (w 0x43fd87bd0ffa 0x201c40488050b3a 0x120c2538b3c8cfb 0x167400087fb0cfa) (w 0x19f64038809100a 0x2c9c17c832516d9 0x1e7c3378acd09ce 0x201400087fb0bde)))) (q (q (q (w 0x27a633e88071012 0x2c9e17c831116d9 0x195459384f712dd 0x200c4da855d095e) (w 0x260c39385eb0bce 0x27a42418b0b0f3e 0xe24402859d0cfa 0x43fd8809100e)) (q (w 0x139c3f18acc8cab 0x11144038b890cfb 0x43fd865501fe 0xc0c1888a268f3f) (w 0x1ffc1f488a5117a 0x3fc22282f9100e 0x108c1f689be93d3 0x17242f08ad6944f))) (q (q (w 0x2e7451387250b9a 0x20043f9852d170e 0x2e5436b82c30592 0x268c4c1860b1006) (w 0x2c944718b4b118a 0x1ff43ff89771616 0x120c18b87bd0fea 0x1fe417b82f9096e)) (q (w 0x3fc222880713d2 0x43fd86550f3e 0x3045ae40019012 0x195627685808bc3) (w 0x9b236bc67916c5 0x181438047258446 0x3140308a088f3f 0x12a418049e98186))))) (q (q (q (q (w 0xe045684a098956 0x72a513c5530ab6 0x1352317c62f0c8a 0x1b5429a464591de) (w 0x135c1918491092a 0x182c4a8857709aa 0x135236acb2511ba 0x256e24c82cd12b6)) (q (w 0x8b2566c1af0a45 0x2b4613a8273047e 0xc02485c4051215 0x108259ec44b0882) (w 0xd6c45483031702 0x57c26b4b4b866a 0x2d8e227842b0ebe 0xc0c5c0c5370a41))) (q (q (w 0xcd41a788a90602 0x13a404b4b878aa6 0x135424885df170e 0x25442ae806100c6) (w 0x1b5434786f912a6 0x16f44bb8b2511ba 0x2dc204bc3b50a1a 0x2d4c04b468f8a6e)) (q (w 0x1ef43fa87fd0ffe 0x43fc87a1100a 0xa044f440978ff6 0x3e458b814d029e) (w 0x1afc23e866f0c56 0x113c384834f0ebe 0x58404b842b167a 0x1fd43fe87ff076a)))) (q (q (q (w 0x1fe43d087fb0f7a 0xc0204bc0011012 0x25c222bc45708a6 0x1fd43fe8ae115ba) (w 0x2d2c2a949e98f7a 0x124424a89e90aba 0x260c404816109aa 0x2c9430589531616)) (q (w 0x17bc33788dd12a2 0x41da8b63076a 0x13dc3fc87a10ff6 0x25c40088dd12a2) (w 0x10341bd88ae812f 0xed4241872e915f 0x25e3d080970ff6 0x1fd43fe81610da9))) (q (q (w 0xba236ac50d0b7a 0x44423d49e98592 0xd444df83eb15bb 0x157c36a4b1796ee) (w 0x200c0008809076a 0x169410285828dab 0x1ff432486050392 0x168c2f345a58f7a)) (q (w 0x15142d2867b0922 0x157c19f833915c2 0x13ac3fa87fd1506 0x1be447187170dd2) (w 0x200c58586db12ee 0x201440486d51002 0x25e04b87a10ff6 0x8aa138c1ff04e1))))))) (q (q (q (q (q (q (w 0x169615c82bd014e 0x25e00085f1012d 0x1b562fe86410391 0x16025a5c5f10001) (w 0x14825b1c9770df2 0x12245b24b718a56 0x1fec04b880916cb 0x2e1e1108274812f)) (q (w 0x3d25c4c3d30849 0xbec5ad4b9b803e 0x2d2c04b4b9f85f2 0x146e28d8272812f) (w 0x146a5a5c221137d 0x122445b451b8bb6 0x88c0ea82b88bb7 0x2e8e1f785989743))) (q (q (w 0x2daa5d2c41b04dd 0x5325b5c99f12ba 0xddc23b4ba7818e 0x3042144ba98702) (w 0x2eb61bd83009757 0x1fea5d7c2230575 0x22da2edc42b0bb6 0x1fe421587fb16f6)) (q (w 0x2d622edc0970bb6 0x8742ca4b7b876a 0x176c4044bb18b66 0x13a447d85108bb7) (w 0x20245b287fa9767 0x1ad436387fa96cb 0x120c2b346c791c6 0x25c5b287f90d8e)))) (q (q (q (w 0xb3c30240978bb6 0x176e279868e8acf 0x600085f1012d 0x2d1a04bc3350e61) (w 0xc4c29046c7859a 0x2d1e5718aae8e63 0xdc1a14b658856 0x2d965b287fa8687)) (q (w 0xc025dac4051201 0x7a40f04bb78696 0x2eee03483a89773 0x16ba5dec069137d) (w 0x2efe2c08587046a 0x2f0620884091201 0xc4c4ba8903074d 0x2f0e05182ba9207))) (q (q (w 0xee41db857315ad 0x276447186b509aa 0x1ef43fa87fd15c6 0x2f163fc88090ff6) (w 0x166c5e3c2770bb9 0x1b361d586cc9793 0x2f2e59b83eb1205 0x15742af8a2d1005)) (q (w 0x13541dc83b715ae 0x13dc4718aaf0d6a 0x1fdc3de87f50ffa 0xeac3224a2d8002) (w 0x1fdc5718a2d1796 0x1fec5e288090002 0x282423e4a2d96ca 0x240c052842696cb))))) (q (q (q (q (w 0x2db2481cb370626 0xe925e2c2f9061a 0xd642ad8bcb8086 0x2ed62068bb4979b) (w 0x2d5a5e7c30f073d 0xd54480847d0152 0x2f46199890696af 0x6bc1ee80d5158d)) (q (w 0xd241ab8301137e 0x1ffc48189750666 0x2cc0564bd38376 0x2f561cc84768167) (w 0x10a235cc6b909a5 0x1142338b0507a6 0x2c161cf83a7066a 0x25c236bc59f0dad))) (q (q (w 0x9542e44bd7876e 0x2f6e2ba85cc97b3 0xe925eec2310421 0x2ad45de8bdf866a) (w 0xc3426783d307da 0xc342674b05960a 0x2d1e5a387fa97c3 0x1bfe33c86ff0b55)) (q (w 0x12e25f1c37514e1 0xbdc17c854d1686 0xd5426789010902 0xee44b844cf87d2) (w 0x29c23d454d876e 0x1e7c2d54be58b2a 0x179c11e83fd17cf 0x8f41fe86fe97d3)))) (q (q (q (w 0x2fb608d8afc97d7 0x26fc5f7c3590749 0x35421149bf977a 0x26fc39d4bf187da) (w 0x16c42c849bf8756 0x179a5fac3df17e7 0x10825f5c5ed17d6 0x244c5824be197c2)) (q (w 0x26fc26a873b0ffe 0x1ab45f083ed07be 0x1fdc26787f911ba 0x10ac51687fb0002) (w 0x1202267c809168e 0x133a4dfc3ef0232 0x1c5c5f444cf91de 0x200c2af88e315e6))) (q (q (w 0x1ef43fe8809099e 0x23be5a38a2d0af2 0x1fdc21586cd1205 0xedc56b46cd8002) (w 0x157c47186e90aee 0x1ff440484cf1006 0x14b421987bd0fea 0x1fec5a386cd1002)) (q (w 0xd2c45f44cf91de 0x22fe1a5839e8d9b 0xe9a477c3ed0845 0x28b618989751516) (w 0xbdc545c30d1525 0x2bce11382c095af 0x83a53dc37514f5 0x12d426b420f8c9a)))))) (q (q (q (q (q (w 0x14ac5e983ab0aee 0x12d618987310a52 0x182c2a28ae10685 0x2c2c5928a830db6) (w 0x43fa87fd09d6 0x11e21a1c8030abe 0x2dda326c429073a 0x1e042418a8386aa)) (q (w 0x133c24487f90932 0x2c1600087f70ff6 0xd0c2af84b51001 0x1fdc582880309e2) (w 0x1fe424a84910002 0x20143fd84cf0912 0xcbc58b8300896b 0x20043988b531206))) (q (q (w 0x10ac54184f10686 0x124424187ff096a 0x1fe424c8781092a 0x1fec26788090912) (w 0xd0e40280010fee 0x11ea25ac209149d 0x120c1f489ad1686 0x43fb84990f02)) (q (w 0x202424487f90686 0x2b721a1c7fb099e 0x29459b44cf87de 0x2b1a400c313084e) (w 0x1482401c0a90142 0x18fc26b490397a2 0x293e1878b808c7f 0x25444628bdb09ad)))) (q (q (q (w 0xe9a541c8dd12ee 0x2b8c1a14b058626 0x27409f43438ff6 0xb243f9810f0576) (w 0x2c1446647fb8586 0xc9c07f88050b3a 0x1fdc5cf8123126a 0x17c440387ff0002)) (q (w 0x4f2466c42b0686 0x2bc1378059014e 0x287c3af80cf1556 0x5bc3ff8277050a) (w 0x2b8e2ce88c6943f 0x2b8c402844501fd 0x23345de87fb143e 0x10ac2f888071012))) (q (q (w 0x1ffc5cf812309ce 0xd0c00087f702de 0x3fc55688048ff7 0x1e840ae875f08aa) (w 0x201c4668bbd143e 0x48c273842b0be2 0x1fdc0b787ff173e 0x20243fd83430002)) (q (w 0x24d419580848ff7 0x43fb8b9f0246 0x2f12466c3430ffe 0x24d600087f70af2) (w 0x287e18683ed0841 0x43c582c9330575 0x2e5c16182c90fe6 0x2ef40348935100a))))) (q (q (q (q (w 0x1ef43fa87fd119a 0x201c0b780010fee 0xc5c26d84830be2 0x1fec25384af16b6) (w 0x3ba3dec8090686 0x1ef439d47f381a2 0x1fe42478b3a8f7b 0x16743de89b50f02)) (q (w 0x20241a185f1100e 0x2d6c18784f68ff7 0xd54252839f144e 0x16743fd871916ae) (w 0x15e42f88807136a 0x1fdc1a18b9f0246 0x1ef440487ff0002 0x1d7c3f186348e33))) (q (q (w 0x201407f87bd08aa 0xd0c2f888070e32 0x48c25b867c88ab 0x1ffc00087f7173e) (w 0x1c6440280ff05ee 0x1ef41a185f1100e 0xc34452463588aa 0x3fc22a86350cfb)) (q (w 0x1fdc38c88050686 0xc3421040018002 0x67c27485128687 0x18d60e2854488ab) (w 0x15b238cc4f3120d 0x6023dec5bb032e 0x12c0fc47e3814a 0x1fee0ee85568fef)))) (q (q (q (w 0x17aa3fec1d90579 0xed440747ff8906 0xdbc1ff8238900f 0x1e8a11cc12b0252) (w 0x112421343ff82c2 0x232e24c88ca9013 0xfac214839d0901 0x24d6142881e919b)) (q (w 0x156a4dac1db0581 0xb342f64b1789e6 0x15cc24c85ec9687 0x2d4e2998b30968f) (w 0x2d5e16b82d50019 0x2d6e08181070c05 0x2dde14182cf05d1 0xb3c174823b0bd5))) (q (q (w 0x41408486009703 0x12bc2568300972f 0xb1414082e8973f 0x2f4e1a588c097a3) (w 0x2f6e15e82410581 0x205c007800d0f85 0x1fc4035873c97c3 0x103c2028be497d3)) (q (w 0x2b1a5f2ca93081a 0x116622c80d107da 0x11645f2c2fb17c9 0x2dc62748b7088b3) (w 0x2fde20784050b21 0x2fda5fcc3c30e79 0x1b41d44bfb89e6 0x2ffe2bc8aa697fb)))))))) (q (q (q (q (q (q (q (w 0x11da537c40d14dd 0x148a600c47d0152 0xdcc1b04c038352 0x15541bb835c980b) (w 0x89c15d4c078ab6 0x302e087813e9813 0x302a606c06b03f5 0x26c0a240b5816a)) (q (w 0x13cc5a64c0b8282 0x24cc5d14b4d96ea 0x16cc2c94c0f8f86 0x16fc2f3421d843a) (w 0x1c3e3878a229823 0xae2609c1a903e9 0x1f0a60ac2bd014e 0x53a60bc0a11596))) (q (q (w 0xc0260cc0fd0986 0x1043ea430f861e 0x107c24080a11837 0x307651e839d125e) (w 0x155a52aca550fa9 0x28fc18081c50702 0x13d420782ab1202 0x199c2cc859511ee)) (q (w 0x273452182e910ee 0x108c40180a701f2 0xfac0508429061a 0xb1c3d68159147a) (w 0x46441481110f1a 0x113c3b54a43925e 0x290c60fc27b130a 0x24bc1f580a10846)))) (q (q (q (w 0x7145174a439492 0xea2517c5570bd6 0x28f440183131836 0x10a45398bd49837) (w 0x17b40ff8a3097ab 0x155c5a8855d0b2a 0x2d460cf81f69463 0x2724458851714a6)) (q (w 0x13d44fa87eb0e2e 0x1e941668a3114b2 0xc0c1cd811b008e 0x1eec3bd89c10faa) (w 0x3e460d80a10842 0x120c20684111412 0xf745ea84770902 0x273451e892f0602))) (q (q (w 0x306e05087d49463 0xe6421088af08f6 0x28f45ea8a3106ae 0x24bc4e6830107ba) (w 0x28c651e83bd0782 0x1f525eacc1b08f1 0x24bc24080a11596 0x23ca610c423147a)) (q (w 0x13ac50688f50992 0x3082264c7b90a5a 0x24bc18086cf1462 0x230452946cf939a) (w 0x1202367ca3d0d9e 0x10a41d080691836 0x24bc51e86cf061a 0x1a41d243a19462))))) (q (q (q (q (w 0x30865188a3d0d9f 0xe8649783eb0741 0xe861d08c210fa9 0x6bc2ca81930b75) (w 0x3086290852709e2 0x28ea611c0d50fa9 0x14444588705120a 0x13243db49058a5a)) (q (w 0x29c2118599167a 0xfac3dd855f0142 0x27ec168877a8993 0x272423d84831412) (w 0xc041f584c9152e 0xc344e084f50faa 0x1eb44e683030626 0x24bc1ab8349066a))) (q (q (w 0x29643dd855f147a 0x1eda264c3a1147e 0x28c3dc89730b32 0x1084214842b167a) (w 0x143427a87d507d6 0xd5c1a48335139a 0x28fc52c8a3d125e 0x309626487bb0742)) (q (w 0x2f9422c83331841 0x308c051890309e2 0xfac4008429167a 0x27341d387d500d6) (w 0x270222cc92f147a 0xd5c2648459184a 0x28c41d08a3f0692 0x24ba1d0c92f147a)))) (q (q (q (w 0x10423c445997aa 0xd5c1cf83a9115e 0x116645784588993 0x16024fec9fd0aed) (w 0x166c2ee46f78dee 0x2a6445784209463 0xe8439b4bd59202 0x10843f184268743)) (q (w 0x14ac0cf8a1897cb 0x61250cc5210a52 0x13c42ca8c218146 0x291c43c827f1432) (w 0x2f54221840f0882 0x308c524842b0182 0x12fc1898b370992 0x2b1c4e6892f0742))) (q (q (w 0x67c4bd4a19947a 0x21e4293827f0b96 0x166c1808b3d0666 0x30453485950692) (w 0x200c6118a490856 0x1f540688a470146 0xc4c59b84c91432 0x273449783a1097e)) (q (w 0x25d24bdca3d158e 0xccc180834908b2 0x28644bd84f10a42 0x2b1c59b8bd50992) (w 0x24bc51e89cd0626 0x10a422c839e92f7 0x28f449784210992 0x25cc43d4459939a)))))) (q (q (q (q (q (w 0x29644bd89c110ee 0x21e419a842b17aa 0x28f422c8349167a 0x12fc4e68421125e) (w 0x30842cc44598742 0x10a427a84c908b2 0x28f44e68bd50842 0x28ba22cc97b125e)) (q (w 0x165416684f50b36 0x46405388290b32 0x2824565878d0faa 0x3e443d848306f6) (w 0xd245518ba908ee 0x25ec1d084bf139a 0x24bc51e8459061a 0x20a42ae8b208993))) (q (q (w 0x1f54023811b0aae 0x3e43c680a103fe 0x120c25484230b2a 0x2ed45e08a6910f6) (w 0xc044978a3f1202 0x28f422c830d0992 0x28661d084bf139a 0x108c05189ad0fa9)) (q (w 0x13d45fb890f0fd6 0x273426483011432 0x1164186897b125e 0x103423d44c9947a) (w 0x28c05384231433 0x27ee2af89fa945f 0x272452c8829059a 0xe8425f887b1382)))) (q (q (q (w 0x7ec5294a478582 0x1b745358517033e 0xe7452381c50a92 0x1e340508481066a) (w 0x120c20684a90846 0x29641d084bf0606 0x25ec4e084c91392 0x28f422c87d5145e)) (q (w 0x241443c4a47925e 0x290c211842b167a 0x28bc523847b0142 0x12fc181892f139a) (w 0x13244e482fb0742 0x11643ea897b1382 0x177420889ac920b 0x17ac166878c945f))) (q (q (w 0x2d62521c4830952 0x1ba460e83a50756 0x28bc29585111162 0x13244e48a590606) (w 0xd5c43d897b1382 0x24bc51e8459120a 0x110421183a1097e 0x11e4254878c945f)) (q (w 0x2562523c0f901f6 0x26cc3c689f502b2 0x28f44d684830952 0xe8425f887b125e) (w 0x29644828a2f04ee 0x2dbc1028a5092b3 0xb3430789ef0552 0x290c3c687230e2e))))) (q (q (q (q (w 0x21bc497845b0952 0xfcc1d084bf0fa6 0x256443c89ad0b3a 0x21ec3858829148e) (w 0x24bc4e4890506ae 0x21dc51e897b1382 0x24161d084bf0992 0x120421180471835)) (q (w 0x241451f8bb50ab6 0x132427b8a3d125e 0x23043a344c992f6 0xc3426483010692) (w 0x28f449789cd08b2 0x116652983a1097e 0xc0451e83bd0e8d 0x2734497845907ba))) (q (q (w 0xe921d0c3a1097e 0xfac51e83a114aa 0xea21d0c92f08b2 0x28f41d0830d14aa) (w 0xe86497845907d6 0x1f52264ca2310f5 0xfac51e83a106ae 0xc021d0c92f08b2)) (q (w 0x90416f44599432 0x24160cf81fa8fab 0x120423e84071759 0x914114492f864a) (w 0xe9a4acc5990b22 0x242c213497b980a 0xc9c18a490b874e 0xfac4e0c4290846)))) (q (q (q (w 0x273646285c89393 0x166250cc3e90b31 0x28be1f48591048a 0xfa451782290b31) (w 0x28fe0ec8b82947b 0x7e222ccaa308b1 0x6b41394a4383ba 0x292620f8480948f)) (q (w 0x29460c1818103f9 0x294e20785d10b75 0x6ba52ac7f70749 0x6be29085290376) (w 0x204a52cc0af01e1 0x2ee42a94b21983e 0xc4c2944bad8ab6 0x2f0618185169773))) (q (q (w 0x24be1d4892f0749 0x6ba5eac3110601 0x8b41374c058626 0x2b444ed8193036e) (w 0x306e275858093b7 0x96a60eca110b09 0x1cc443f4c1f8412 0x2b1a611c5050a0e)) (q (w 0x242e1898a6d1216 0x309620284191219 0x1772613c3130a4d 0x7b42b6453b8a76) (w 0x30ae21586429853 0x1162616c59d0b91 0x116621484230622 0x2a2a617c311084d))))))) (q (q (q (q (q (q (w 0x17a2545c2f7127e 0x2942ca49ff93fe 0x80416582a69863 0x30d627585829867) (w 0x156a61bc1910ad9 0x21bbc55506ee 0xed43a14c399356 0x30f6168878c9877)) (q (w 0x30fe1a784a508f9 0xe4a620c3e90b21 0x30a415e4c43876a 0x17ba614c3770aaa) (w 0x191a52fc2c914be 0x1af2622c1c90c02 0x7d2623c887001a 0x312600681830302))) (q (q (w 0x7e40fa80410301 0x3122626cc151897 0x313415e4c49801e 0x3124627c1cd189b) (w 0x101c1f84c518f62 0x3434e4c5388e2 0x31563d8800f0f62 0x27324ffc9ff0b91)) (q (w 0x1bba4e6c71d0a5a 0x172a62bc593121e 0x2ac24046b98d72 0x316e279852898b3) (w 0xae262ec4f30a45 0x2a42ca4c5f848e 0x318e0db81f498c3 0xaf2632c3030a51)))) (q (q (q (w 0x317a633c1cd14b6 0x6dc0f9423f847e 0x1224245879a98bf 0x21ac21b876898d3) (w 0x1814362819c98d7 0x31b619d8390833b 0xd7a637c3ed1381 0xc02638c4811546)) (q (w 0x27bc2c24c7387c2 0x1e2c24c886c8b0b 0x16743a84c6998d2 0x16744344c758eaa) (w 0x31e6275881898ef 0x1fc042837f00b9 0x31f60228a6898f7 0x301a63fc1b703f5))) (q (q (w 0x166c5744c0783b6 0xbdc17c84b695d3 0x277e63489de9903 0x1ed2630cc611811) (w 0x35c2114c838abe 0x321e0ec8182990b 0x7e40fa80670301 0x19c34e4c89990e)) (q (w 0xf141e383009917 0x6440cb8c50991b 0xdac3df4c5183da 0x17a42f38577046e) (w 0x323e08a847c8f7f 0x1eac3bd8c9186b6 0x324e24184890932 0x32562aa804b0aa5))))) (q (q (q (q (w 0xf361e682f7079d 0x7921e7c0690d39 0x318c0f2c1fb0086 0x3ba64bc1b70322) (w 0x1a5c1c94c998042 0x326e260833b11ba 0x161a64ec0490239 0xcec3d54c9f8df2)) (q (w 0x328e19d846a9943 0x1442652c11708f5 0xc545b646f78dee 0x24462af8910994f) (w 0x2342654c4890f55 0x22f2655c333064e 0x32b62798bfb0f62 0x6a4114800b1759))) (q (q (w 0x16cc56f8c550356 0x2eb627985910b32 0x1e82657c5390a45 0x32ce2ad8cb183ba) (w 0x7bc0f681430ef5 0x1eec2ae856d12ce 0x32d629e8acc92cf 0x172265bc19103a2)) (q (w 0x32b438280f3144a 0xc4c3d484c111c6 0x1ee427985910b36 0x3cc22c87aa81e7) (w 0x148c29581bf0382 0x1ec462a81e10352 0x32da079c04b09e6 0x6440e88acd0652)))) (q (q (q (w 0x27405187a301e6 0x2ac10f8225014e 0x7443d040f389e6 0x3cc34e41c198aa) (w 0xa7449240f38096 0xfb434e40f381e6 0x12c0798599144b 0x28c22c40f389e6)) (q (w 0xd6c1f1869d014e 0xddc1888301121e 0x32b627987b101e6 0x1e9462882231599) (w 0x155462a853d12ce 0xddc180890f0fd6 0x105461b84f30f62 0x1241ef85910b6a))) (q (q (w 0x32b43d5835d0982 0x15541bb83110602 0x13cc3d8833501e6 0x2d32079c3130f52) (w 0x3cc659441585f6 0x105445e496789e6 0x3cc27987b1144a 0x2eb429140f392ce)) (q (w 0x2dd40f48c550a72 0x78220ac0f309e6 0x14e429181a915be 0x259e07984f318aa) (w 0x22a43bd833d0d31 0x29c04e87ad0286 0x1ea4181869d0be2 0x9cc114414383fe)))))) (q (q (q (q (w 0x7540a187a4867b 0xde43d5896703ce 0x105419a834f06ea 0xc4c3d8830106ee) (w 0x166407985b30b62 0x1eec512831109e6 0x105651285908287 0x1e820a1c4f30286)) (q (w 0x50c0eb8a3903f2 0x18a43d2496789e6 0xddc64981c515be 0x32542b687ad0aba) (w 0x13cc0ff89670be2 0x3ce07981430f76 0x243c3d8837717a9 0x50c65884f301e6))) (q (q (w 0x14f417b8b4c81e7 0x315410c85930b66 0x12c0ee81d7035e 0x234427985290376) (w 0x16cc20a414381e6 0x16d451288bc83af 0x13cc3d881d7082a 0x14a40dd81c10286)) (q (w 0x50e07988d109e6 0x65c0d68c510451 0x16ec2c981c18f42 0x14a40dd853d05f2) (w 0x15b40cb80f311a2 0x13cc0a1855506ee 0xc040e0890e83af 0x1ec42b681d70a6e)))) (q (q (q (w 0x1554079852911a2 0x706279814306ee 0x75e17c85b10e31 0x75c45e85370601) (w 0x23443d880ab0b22 0x13cc0a1837701e6 0x14dc3de41c18382 0x7042c9890f0602)) (q (w 0x23440a1855506ee 0x3ce3d884f301e6 0xe920a1c0490249 0x1ac1d241c186aa) (w 0x65c16e41d78786 0x23f459242db85b6 0xcbc29e42dd89d6 0x105621b8758865f))) (q (w 0xf2e17c82fb0795 0x108a314c33b1139 0x1bd42f447a18152 0xca457246f58b02) (w 0x13d42cc48fd8842 0x289602181f492cf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(4,14794586003383372562438),(6,1026919682631073931),(7,1026919682631073939),(8,9799073930),(75,114363101438023),(89,64383048328715367900954771),(90,66497856896848966259548307),(113,1094505017351143598),(121,133606435250206),(127,133605763907758),(144,119859250954395),(145,1026944424327389391),(161,981896331680506002),(187,9799024675),(192,11208376458),(193,11476811914),(194,12013682826),(195,15234908298),(196,220458792681506),(197,11342594186),(198,11611029642),(199,12147900554),(206,4206317070949995151394),(209,161631833481222),(210,161635054706694),(215,1040455772025569454),(216,136905641050262),(217,126456052383911),(218,126456052433063),(224,1058466322915647630),(228,163831125205002),(229,163834346430474),(235,1013423729169260689),(240,837765199746654346),(241,8633918497494601515146),(242,8633913992245572624550),(263,14757656497436332810258),(264,4206308038458818846738),(265,11289920815357093109778),(270,1121529913046163637),(276,837769598330101906),(277,1089971177462849682),(278,1089973376486105234),(279,1089973376620322962),(284,25942769225122153660684405521167855158816384720922),(287,102816753819818),(312,828762947891413043),(331,14094090329),(365,12685099164),(366,4243233078744483151910),(378,14499591248083033849922),(389,1468229558448218118),(391,8523422699330979070151),(407,136355079921832),(414,56221839824645732097507474),(417,118761350357193),(418,12175328513094859710474),(419,12175328519691929477130),(443,129207784546474),(464,1835103),(485,117112015798416),(486,123159329751184),(487,932325396946477086),(488,113811131588747),(492,1522266157712302098),(493,1522279351851835410),(499,14161436810),(511,100062068129825),(521,121508719665298),(522,684613670324084766),(554,1612413472376422503),(555,1121521666105114777),(556,8523422703179470684310),(601,123160135155868),(602,34758831188952601950683158),(612,13356451574512695902282),(615,1094495670428213395),(630,194620672491619),(631,194621209395299),(632,16242262243),(634,15705358563),(635,16242229475),(636,136355885326525),(647,198468560125986),(653,75264229494205337832972438),(666,1621361843598311496),(669,75264635318065311360942248),(670,136355079848104),(677,36574286174413574424428624),(678,30226724537062932370325538),(691,1842040973782655010),(693,15906717868),(694,15906472108),(706,1860050425496617010),(710,837771247530205330),(722,8929070911221921120426),(725,13724918087124272185396),(726,13724936101522781667380),(727,13724936103172250435636),(732,134706416484532),(733,136355885252788),(749,1121529913650503881),(752,14496194583),(759,3539038),(762,14351864145614343323654),(763,1860046026913366058),(764,14499438098204019736582),(765,14647012050793696149510),(766,213311967100962),(767,34458075469069042502090770),(768,14942159955973048975366),(769,15089733908562725388294),(770,224856839192610),(771,1878069771271635004),(772,1896113853172211750),(773,3481969),(774,3514655),(775,3547451),(776,990912328639324365),(783,3514653),(784,3383583),(786,2547999),(787,232756606401022273084432007182),(788,1053910488633172043),(789,3547423),(790,216060746170402),(791,3911160132179350274058),(792,3187043),(793,3187015),(794,1630397080600928354),(795,932341341542989963),(796,3186983),(799,299616552193190518950048956448),(800,3186987),(801,14496743495),(802,436900847076114464),(804,3350827),(805,3186995),(806,66499000698578620929720463),(807,2629943),(808,35063091961344752762634262),(809,3187027),(810,111838699131638170830815314),(811,3547447),(813,118761349242903),(814,423371354281492506),(816,12802477288001504935968),(818,9799024707),(823,3547457),(824,240188780772735499330029838367),(825,2028448957264014187361744988487686),(826,3219787),(827,1630361895557636173),(828,14942313105852063088706),(829,15052993570294320398402),(830,1094495120471482569),(831,127008090243273),(832,3318091),(834,8412728729038447321295),(835,4206317070399232958482),(836,309520072249205632218914324512),(837,9799024741),(839,136904701657289),(842,109962371203209),(843,3514703),(845,282280555201983913344918634514),(846,9799024670),(851,309517654286876930768894509116),(852,2842911),(854,3514715),(855,2515266406971510306941989988876316),(857,126453636218982),(860,299616551934922590019721297952),(861,4612122917624390877215),(862,133050705985650),(864,85771705991196),(867,7708172398800109287982643586490397),(869,116560246309013),(870,1058459725644046478),(871,936862535503716491),(874,3689610052110486093834),(875,299616854830487293131156373538),(876,13651153631026661179442),(877,3416427),(879,3481963),(882,118760544854169),(883,136349240868984),(886,8929287106547042967691),(887,136355885252793),(888,133605361385622),(890,37783212025555599678390332),(891,35063091988392191936053318),(892,3449203),(895,2434178864865468816033824912195636),(897,128652659474538),(900,1585320401054597151),(901,986403780672577675),(902,36574286156398625823440952),(903,109416789780675346681192522),(905,4612231017761222754398),(906,2842718),(908,74962366992199753001402566),(909,12986944728738600443936),(914,1094477526137757862),(915,14020088512500852416604),(916,1612413469289406534),(917,8412526043962317013138),(918,101167351095319),(919,436900847076114463),(920,127558852821199),(924,544992186069614648),(942,83572682735640),(959,1441184320109936669),(975,205065629892642),(976,118757658902675),(990,1117027413668823244),(991,4237642504136466479389822913818292476390613026),(993,100065357152310),(995,801725405866311738),(996,2454431560583631633390943951290402),(998,113259496685646),(1000,119856566452314),(1002,103915862720668),(1004,1035943925054292115),(1005,15369126026),(1007,103915929821340),(1009,116009685147786),(1011,1950089428668399638),(1013,133605831188693),(1015,98967590600828),(1017,7969714099905478418568),(1019,111612175433867),(1021,1062978718233125003),(1022,846779546028163211),(1023,1711489362825216060),(1024,127008090218643),(1025,127007485812883),(1027,927841585306673206),(1028,123708346933398),(1106,133605361385670),(1107,12322848430735546228806),(1108,1504255607157899334),(1109,196819561537603),(1110,196819561537571),(1111,125359158403281),(1112,3383655),(1113,2629919),(1114,11843233051280771596310),(1115,436900847076180047),(1116,1117019166458323040),(1117,10551947470165694996502),(1118,9150679560628882538706),(1119,1058460275534569670),(1120,932357836364963985),(1121,102816283074587),(1122,3449209),(1123,4464634531777025081376),(1124,4464634540573118103584),(1125,37782510954694208605388829),(1126,8080606234080112173199),(1127,8264979067335235330075),(1128,1094503917638443206),(1129,125358889861273),(1130,1693419988130259032),(1131,8486484160886587252763),(1132,10551974489564368805902),(1133,29319698112917294823981078),(1134,3506270),(1135,3468397745861227175958),(1136,423355959239426062),(1137,3383390),(1138,544992735825428536),(1139,3088695),(1140,73752592536779443454320793),(1141,8486515700934635012296),(1142,12765845008632473411666),(1143,133605159518355),(1144,436900846807679008),(1145,3984965150913935835206),(1146,4464634540025912688710),(1147,3383611),(1148,544999332895195192),(1149,3481959),(1150,1049465171511754958),(1151,544999333499224152),(1152,1058466873409683663),(1153,9150625517433354133702),(1154,11745214503),(1155,9150625517433353994438),(1156,133605428519114),(1157,1040456872140914830),(1158,8412692695292820635790),(1159,133605831123122),(1160,563008784273490000),(1161,1026937277300465809),(1162,1094475876802961555),(1163,73450766883216111613165715),(1164,128649974784033),(1165,1094477526137757846),(1166,1094478076094898346),(1167,126450683093025),(1168,423369154989801494),(1169,96722109052197495193927712),(1170,129204092354590),(1171,828762948696744083),(1172,101167352135703),(1173,108205613165563492789141574),(1174,86441664500191847218667534),(1175,8412701699742960402574),(1176,123154966257695),(1177,133603213598858),(1178,1116992766971658265),(1179,1396182408629731366),(1180,936862535705477259),(1181,14295441555),(1182,14020088512500382261301),(1183,14027399318),(1184,1062978716421144715),(1185,12765709902292852490266),(1186,9150125523854927757336),(1187,2629947),(1188,2028478672963555933725056765018140),(1189,1044962122311065775),(1190,1094495119531548811),(1191,102816753819802),(1192,3514721),(1193,3481935),(1194,3449143),(1195,240188780772685932243049463830),(1196,8966135548799832473746),(1197,309517654397566396361548759069),(1198,3383643),(1199,2892123),(1200,3416379),(1201,2580767),(1202,86322065391674),(1203,1094503367748239538),(1204,9799024764),(1205,123155101335648),(1206,102264380407866),(1207,8707921672962785788108),(1208,30226244885683271100694562),(1209,37783396492995787353686090),(1210,127007553347786),(1211,3440734),(1212,127005875364010),(1213,70730204160228680669446282),(1214,1414228693312036890),(1215,96218878427275),(1216,1040432131183337622),(1217,3416445),(1218,1117015865104793657),(1219,262466865186225991416331452422),(1220,14315123807345938333762),(1221,133606032556210),(1222,16309330098),(1223,103366643826827),(1224,120411019985043),(1225,100615381467274),(1226,129205167055014),(1227,1062978718233223343),(1228,18136064257745605462638614),(1229,1094504467595583658),(1230,127005875363982),(1231,3383631),(1232,2892111),(1233,3416411),(1234,1094503917571162290),(1235,114363102470286),(1236,108203104070562660382826534),(1237,13825851487),(1238,990912328639307915),(1239,1044962120432017583),(1240,1040432130981970062),(1241,10469482555),(1242,1058448728716075162),(1243,128653330300989),(1244,136354072559711),(1245,1612355193964904486),(1246,136353267253343),(1247,1094495119531794579),(1248,126457931743382),(1249,1053905541636317214),(1250,1089999759597133854),(1251,8634085096041432768608),(1252,1035948324644110483),(1253,3579064710502537543712),(1254,1715937986267111480),(1255,8265123215508995563547),(1256,16309330130),(1257,102816082411659),(1258,113812004266123),(1259,118761551216787),(1260,563003285842886688),(1261,73148498426729119146492050),(1262,842274297670213779),(1263,123159933321309),(1264,129206173802669),(1265,15906513068),(1266,123159598211216),(1267,3383659),(1268,1441220604195176480),(1269,1058469622188753101),(1270,770203506942501000),(1271,3383667),(1272,136351858475181),(1273,113811198697502),(1274,1711436585058926652),(1275,209460992081952),(1276,3121515),(1277,4612167957469760929852),(1278,203966655561808),(1279,37783396497499936803749944),(1280,37783396497499936804012088),(1281,102816082665614),(1282,2213875032012842336282),(1283,247607957310063223078268256262),(1284,1026942225773822109),(1285,13872496542212319518776),(1286,136347294523422),(1287,102816283836477),(1288,3416435),(1289,3088755),(1290,1612380482732572742),(1291,1117021357562339383),(1292,133605831172274),(1293,1562817797355700284),(1294,136349642858551),(1295,1094493470600011923),(1296,1711436585663029340),(1297,1630371791766306890),(1298,96218408673419),(1299,129207784677578),(1300,14020088512500852293692),(1301,1117005962520502327),(1302,8634116677870720508108),(1303,133605831172277),(1304,1121523865061097589),(1305,1711436585663037499),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,1693419987257720888),(1310,8966135553747634798738),(1311,73146911988719982226849931),(1312,96218408665131),(1313,129204361478283),(1314,129205167054990),(1315,1040432681274695830),(1316,986399382424469655),(1317,13651108582383788974135),(1318,120410080764051),(1319,1121523315976560841),(1320,96217066487946),(1321,16443449524),(1322,936862533691752587),(1323,990912328639144083),(1324,65288783381671362860073107),(1325,103915594293390),(1326,11585073225236054728730),(1327,563001634427650090),(1328,8412728722990328021142),(1329,118761148981398),(1330,123708951306390),(1331,1117027410178801816),(1332,133605361270938),(1333,3449191),(1334,127007486197902),(1335,8412728729038447386824),(1336,1026942225639637192),(1337,1026942225169916054),(1338,990912328638849171),(1339,125359426838732),(1340,1116994424494465176),(1341,1026942225236975816),(1342,1026944424931451080),(1343,972892982260392139),(1344,1914089222441615402),(1345,4464548966684518973472),(1346,126456253759655),(1347,8486326530506415726742),(1348,1035928531555958934),(1349,1053962173465305238),(1350,1094477526070509718),(1351,1094477526070542490),(1352,2535600817310735779875735797661730),(1353,8634058125577939419334),(1354,67963555842068352477073370509482319890),(1355,1094498968963555482),(1356,1058466322915647686),(1357,14094508182),(1358,563008783602384956),(1359,11409686670),(1360,1049465172316979367),(1361,120410617782426),(1362,1094498968359362743),(1363,133056142303399),(1364,828762948898046099),(1365,1026944424662892697),(1366,4612231017210527285304),(1367,436900847076180000),(1368,423388948615282714),(1369,3948026620722459328591),(1370,563003285842837578),(1371,1099011915513651410),(1372,8634067138824709456076),(1373,1441220603993653277),(1374,32342234076958386618097693),(1375,134702725243050),(1376,86441664356061815668711446),(1377,68916557171886655438127242),(1378,62871522074282909435568268),(1379,127007687565462),(1380,1878069771875614780),(1381,114363102093451),(1382,8560329705972183711912),(1383,1058466873409495179),(1384,8929061901822569136274),(1385,950360688727310483),(1386,222108060123170),(1387,1053962173532463305),(1388,1099011914909311159),(1389,1441216206215749664),(1390,990912328638898323),(1391,1094503914618118315),(1392,1657384043413250121),(1393,37783396492985339107278880),(1394,1035946675645563080),(1395,134156727762995),(1396,133602609111123),(1397,856692290065372727563801321501),(1398,133604756594739),(1399,423355959239458838),(1400,102815746965565),(1401,1094477525197996179),(1402,1612355193965133894),(1403,1044962122311065769),(1404,1657384043480358991),(1405,61057026490673648194666635),(1406,8966176068551893532811),(1407,106389051217824415813804064),(1408,436900846807670816),(1409,100615380738099),(1410,1094478076094660746),(1411,1121523315976364201),(1412,15348127970173423124512),(1413,3407966),(1414,4612122919274195189789),(1415,423370803921633306),(1416,423371354281426970),(1417,3121246),(1418,563013732344250460),(1419,1094503917571096746),(1420,14631157855),(1421,1058470170937868475),(1422,1121529913046130869),(1423,74055081818198237516447800),(1424,1008925625757204537),(1425,534854176828931903333271257224),(1426,3473502),(1427,1089998118048170185),(1428,133603951558803),(1429,14094483545),(1430,1121529911972389045),(1431,1612413468148555846),(1432,309517956739656724067249455138),(1433,1103484725191131290),(1434,104575551798932479471476767),(1435,127008090243279),(1436,1666456668710273139),(1437,563013731404709948),(1438,136904500256972),(1439,238048294404128),(1440,309517352055422027111600873532),(1441,14020088505352482938909),(1442,51681073496096),(1443,14020088499304430796829),(1444,114852565067372739238002739),(1445,842273747646136458),(1446,1094503917571113162),(1447,1058470171944542412),(1448,96218677100583),(1449,2535600814893068716180202670424098),(1450,37783396497488938667343897),(1451,8412566580756741333131),(1452,1657393389530579024),(1453,123615100291544634567647238),(1454,14496743507),(1455,827042477460491789297842208840),(1456,127008761258150),(1457,522480785271013458),(1458,8412701696994047139994),(1459,12766097270135124099163),(1460,1441205211099496473),(1461,1022603758023075036290379014218),(1462,1089990971088339142),(1463,111838108835827811588194388),(1464,127006881423459),(1465,74962366992199753001500882),(1466,1094504467595583690),(1467,1441220608355901472),(1468,6775141880085588885621298107613254),(1469,13577366647034503503951),(1470,136355885252797),(1471,73450951463264434129682638),(1472,14020966716625668972576),(1473,8929066404872709161106),(1474,846779545692643467),(1475,842273746773524627),(1476,118760544583763),(1477,101167351947411),(1478,127558852821063),(1479,777500098112323837167787278395),(1480,1693419988130308152),(1481,309521584144417471845148147746),(1482,7707625170971151912696707281289250),(1483,122407096840658888262115334),(1484,114852565094394337404878905),(1485,65288783422205408773849233),(1486,1657393389329047629),(1487,1026944424931295389),(1488,8966176069101918019757),(1489,1094498968963268755),(1490,977397129965658290),(1491,86441664338047417159204889),(1492,130306826453197),(1493,14094483479),(1495,1094478076094898330),(1496,1121529911972421813),(1497,1914154643182379078),(1498,1058466323519676623),(1499,8670996651920655474888),(1500,127008761307302),(1501,932356186828841099),(1502,932340790176391311),(1503,921139219441970303187357958226),(1504,1612398074918617126),(1505,846779544618852499),(1506,1089990971088298185),(1507,1121530463204868153),(1508,1121523865060548665),(1509,936862535503929483),(1510,1058470171206344843),(1511,1040445877025063113),(1512,1441184319908610073),(1513,1058459725644292241),(1514,1040456872476901575),(1515,247617327407619545277181362210),(1516,113643491678315715204898855),(1517,102816485294234),(1518,4206308040108220506130),(1519,114363101986891),(1520,819754099772031030),(1521,1026942225639629000),(1522,118760544723082),(1523,36272091640017462015459362),(1524,113811668459574),(1525,517249969341432039186687935647780430217282),(1526,8966176086144348250251),(1527,1058460275534053515),(1528,133605159788691),(1529,1121529913046376658),(1530,136905506963669),(1531,133605831155925),(1532,1013424829016490038),(1533,1094503917571219669),(1534,932356186829086859),(1535,124807925784691),(1536,120960977551507),(1537,1044962122311000233),(1538,1040455772629549230),(1539,71032730812578761746538634),(1540,1094478076094660755),(1541,8117414157133615882380),(1542,113811198886033),(1543,73450582456301174027010102),(1544,114852565094403134571905113),(1545,127005338452137),(1546,103366643761299),(1547,7674777879852000403510),(1548,10551947455322220896270),(1549,13651113095330943262802),(1550,1878064824006098994),(1551,11437499272096421175334),(1552,12013723786),(1553,15369625702),(1554,1026940026213752974),(1555,127558852665510),(1556,1058470169796755610),(1557,10067058759),(1558,13872514559911175979064),(1559,127008090169494),(1560,1099011911687790739),(1561,11585118260682304167978),(1562,13651113095330943262770),(1564,1687726),(1565,113259362132049),(1566,1008892086827352125),(1567,1058469622188712090),(1568,134156727894235),(1569,12322861942084184129550),(1570,19949416039627408573284358),(1571,8929034874177625145458),(1572,1026919682832433320),(1573,96218677207186),(1574,103366643802282),(1575,103366643802285),(1577,1089992620019769490),(1578,98967590600734),(1579,1117026313418776754),(1580,986399381082292371),(1581,1094503917571063974),(1582,1094503917638443174),(1583,833262149740863630),(1584,9003105586046356045971),(1585,101716571013289),(1586,127008760971335),(1587,842269349196808334),(1588,119857237205085),(1589,9150566928848098377817),(1590,100949253964441708053258310),(1591,1094501167113879699),(1592,8634062630277010899082),(1593,1026936727209050259),(1594,133050571628661),(1595,8929205985121787617370),(1596,8486321992267675230262),(1597,51989713904173907562283144),(1598,1094495116310208651),(1599,101716571005070),(1600,121510666248348),(1601,128651249950750),(1602,972892980448002194),(1603,102816082649234),(1604,102816082444433),(1605,788210208870621214),(1606,1026944424327389329),(1607,990912328102027403),(1608,1058466873409249419),(1610,129758144512139),(1611,1053944579802652841),(1612,65289410570967669760229521),(1613,481935193277063182),(1614,914332989407846546),(1615,1896078671618916402),(1616,981843547941068830),(1617,104576031423286146071388186),(1618,990912328639144093),(1619,73148498570862451714801864),(1620,981853444753825822),(1621,1094503917571219657),(1623,1121523315976249510),(1626,74961924229792541808378024),(1627,614089292400864661346956189867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc13680a30459 0x30de1988024975b 0x2502628c06d14a9 0x28940fd494183ba) (w 0x324e07987b6944b 0x2e9a656c1bb03f5 0x86c15d4ba782ae 0x13d40d48c489963)) (q (w 0x7646104cb38a0a 0x277a65cc2bb057a 0x9265dc48308f6 0x24c439b4cbd8656) (w 0x17601f805c9263 0x314a537c44514dd 0x141c5504c538152 0x2ef60358bbc9543))) (q (q (w 0x2d259ac4c31669 0x3c39540b585aa 0x1bb628286ec8e57 0x24b2575c4c115d5) (w 0x12fc46e492d8986 0x22f64e888bc997f 0x1bfa34dc2ef0d35 0x5ec62246ff8a06)) (q (w 0x2cc62808b30988b 0x2e4a5a9c4ff16a5 0x13fc3e44b938a02 0x310e25e8c428f93) (w 0x318238dc4bd0e35 0x2c51f4c61844e 0x22de25e88b6947f 0x192559c4c11565)))) (q (q (q (w 0x164a660c5fb0c2a 0x3122661c90f0b76 0x13ac2894cad995a 0x331e1aa892e998b) (w 0xbf4664c50912dd 0xc542134ccb8a0a 0x181e30386b6999b 0x333e2918b610a79)) (q (w 0x334644b852d1145 0x68a669c58f09ed 0x143c29a41a38c76 0x15541bb856c8a1f) (w 0x224c296889e8c77 0x2244296889a99ab 0x33660078a5099af 0x222c006800f0dcd))) (q (q (w 0x337619d854899b7 0x47a66fc59b0b2d 0x34c1374ce18142 0x3396069875899c7) (w 0x13d2673c22318ad 0x88c3928cc30356 0x33ae2578a7699d3 0x222c443859d111d)) (q (w 0x25a42ce8c4699db 0x33b4006800f0dce 0x34007818699df 0x8543954cf18a0a) (w 0x34007818099e7 0x16e620485b899eb 0x33de3cc848f10d5 0x207a0c4c1890cc5))))) (q (q (q (q (w 0x2ac15d46638b3a 0x172267cc11914ae 0x316415d4cfb8a5a 0x76c6264c598232) (w 0x181e303871a99fb 0x11f267fc0c50c05 0xb444fa4d01822e 0x34162ca87b69a07)) (q (w 0x33ca683c35b0e15 0x342616082bd05ae 0x342e16a8215056d 0x1a72686c0d90535) (w 0x2e1a687c0a10082 0xc9c5384b8781aa 0xae2538c4230852 0x10452d4d118586))) (q (q (w 0x44c6854d138582 0x344e68982b89a17 0xb0268ac1ad1449 0x28442c14d178142) (w 0x68e31681a29a33 0x9ba316c3350901 0x6b41364d1b81aa 0x347e5898a289a3b)) (q (w 0x2ba62348ae90bd5 0x237447186ad0e2e 0x348e08c8c4a9a43 0x1edc692c0f30f69) (w 0x34a6104825c9a4f 0x8fe11f8c6319e1 0x29a2599cb3315b1 0xe7a695c0470096)))) (q (q (q (w 0x1d62696c42108de 0x1d62697c7690986 0x1c0a698c767098a 0x34ce441800f001a) (w 0x60a69ac1cd1829 0x343e64d37801e 0x9b269cc853001e 0x3ec3c54d3b842e)) (q (w 0x213c19d885e9a7b 0x34f60858d3c9a7f 0x3506006800f12d5 0x350e006800f0021) (w 0x3516080810b0ef5 0x351e26084c30f51 0x151a6a4c0fd0f09 0x21c46a04d4b8db6))) (q (q (w 0x3400786b29a83 0x3c6234d4d90fe 0x353e19a8546988f 0xfa45518a7108f5) (w 0xca419988a49aa3 0xc9419688a48667 0x6141ab88fc9aa7 0x22942ca85190146)) (q (w 0xc045f184110fd6 0x2a8c6a88a690666 0x189a199c3e908f6 0x3ec5d34627898a) (w 0x2e9e610842291fb 0x77c2ad8cd30581 0x2b62669c70b0236 0xba26aacce70ba6)))))) (q (q (q (q (q (w 0x72a6abc27b02ba 0x356615382a90066 0x356e1128c3104dd 0x15b2618cc211861) (w 0x3440c14d5d870a 0xcc403d80249abf 0x358e00582289ac3 0x108a6b2c2230b29)) (q (w 0x35a60558d678146 0x20a53cc19714f1 0x195c49b4d6b83de 0x35be24886789adb) (w 0x7e41d281c51a9d 0x2e8a6b9c06b1ae3 0x11c55f4d75844e 0x1254248867a9aef))) (q (q (w 0x2f9e11d8be69af3 0x156a6bdc1c50c75 0x10cc57f4d7d86b6 0x35be24a8d6e95ff) (w 0x6726bfc5791759 0x19ea6c0c59d0b52 0x43c6584d838a66 0x6600c81a49963)) (q (w 0x344a608cc1109a1 0x30841364d1383b2 0x6fc6c2ca25148e 0x361e4a581ad199e) (w 0x15da6c4c3ef14ad 0x2e442f44d8b86d6 0x363651c8a429723 0x25fa4e9c06713a5)))) (q (q (q (w 0x1b7c2a2497f80ce 0x364603681f89b1f 0xd546004d9383ba 0x10b42198b309b2b) (w 0x334e1ad8cd29b2f 0x17d26ccc3570fc5 0x6a46574d9b820e 0x157c6c78b24995f)) (q (w 0x367e0ce85449b3b 0x368625f81611689 0x17a26d1c31b0a21 0x1c042d54da58ae2) (w 0x36a64a8871a9b4f 0x2ba24fdc33b13f5 0x7ea574c9831346 0x67c0fa4dab80be))) (q (q (w 0x7140cf89989b5b 0x24da4ccc1f903f6 0x32c2fa4daf833e 0x41c03185f49b63) (w 0xc7c3394db38206 0xac201808b0026 0x134c26a85eb06de 0x4ac094814f029a)) (q (w 0x187c30689510e2e 0x1264154865f11ee 0xae25f82cd01f6 0x12fc085848912ad) (w 0x4ae1fc85ae8117 0x7e21b7c6390bf9 0x36b460f45af80be 0x366e0818d9a9b5b))))) (q (q (q (q (w 0x144a6d8c0c91b61 0x10cc2684db589de 0x160c09585869b6f 0x13b42d085828257) (w 0x2ba22d0c6c315aa 0x9ba6dcc4890216 0x25f46dc4c5798ae 0x1a8c21e4db98216)) (q (w 0x24c5ee4dbb85ea 0xe426dec2ab054e 0x19ec1a383050762 0x8146ac43478d1a) (w 0x36126dfc6490c0a 0x6fc57b4d85835a 0x17341fe85ac95ef 0x91c13645ad8b92))) (q (q (w 0xc142884dc18482 0x144418d85c69b87 0x2e8e1128ba29b8b 0x1e6a6e3c1a71759) (w 0xba26e4c7970b3a 0x9f43c14dcb84fa 0x228c244886a9b9b 0xb5416b8be09b9f)) (q (w 0x2e160ec8b849ba3 0x1f7e15d87df0581 0x4362fd861b0219 0x186e0f681e90579) (w 0x17c0cf81fb0001 0x37560fc80009ba7 0xb4a6ebc4890e89 0x12242f541898312)))) (q (q (q (w 0x15a62b4855685a7 0x17f26ecc2d10f11 0x18c0864ddb84f2 0x1f54160410d80c2) (w 0x149a6eec1db057a 0x122459d4ddf8a72 0x287449a87609677 0x28760d381fa926b)) (q (w 0x154a69bc00d1a6d 0x27444434bb7976e 0x311e4438c469bc3 0x378e3a9827d0e79) (w 0x250a6f2c18104d9 0x375c3aa4de78676 0x32a665487ba9baf 0x37a63958d370581))) (q (q (w 0x19ea6f5c8610d5d 0x211224bc4970926 0x37b6177883b1566 0x19726f7c27719c5) (w 0x6ac5d64df183fe 0x1e8c13e8b44975b 0x183460c4df38f72 0x34460e28d109beb)) (q (w 0x19144d1836708d5 0x15526fbc4871616 0x35e230dc61b03aa 0x27644104df98ace) (w 0x37f6085880a9bf7 0x4f26ffc0590279 0x3792700c4a90176 0x6e41394de5830a))))))) (q (q (q (q (q (q (w 0x2e6e1468b9a8373 0x25aa30bc6170199 0x202701c113021e 0x15b42ab4e05809e) (w 0x3826104865c9c0f 0x18026dbc3b11b6d 0xb5462a4e0b805e 0x157c42b4e0d85ae)) (q (w 0x37366e687989c1f 0x336a515ca2b101d 0x3da5f0cbe104fa 0x3c3604e118176) (w 0x20ec4b84e13801a 0x20a70ac8610f9e 0x12244334e1780be 0x7ac09e4e19913a))) (q (q (w 0x6e407a41eb85b2 0x11fa70dc28d0373 0x387619a847f8906 0x387e084834108d9) (w 0x38864488cfb1135 0x388e4178cfb1069 0x389641b892d0f75 0x2c8e0698b2319c5)) (q (w 0x62a713c15b1581 0x27644084e2986b6 0x5840b487589c57 0x3c00687d09c5b) (w 0x57c0ad87569c5f 0x1d640b2877a9c63 0x10dc42d4e319c62 0x218c7174e338ece)))) (q (q (q (w 0x350e3a58d429c5f 0x38d63c4849910b9 0x134c26a83b51c65 0x38de707885c9c67) (w 0x38e642e8e0f0bd9 0x13271dc0a10901 0x38944364e3d86ea 0x38fe28f84289c4b)) (q (w 0x390641b810b10d9 0x61a721c903084d 0x308c7214e4581aa 0xd645dd4e438626) (w 0x2c9c6cc89749777 0x240c483832f166e 0x14341898c230e62 0x1434721432f999e))) (q (q (w 0x2eb60c98bac9b33 0x109a721c5070a41 0x3f44134e478626 0x33c5544e498f0a) (w 0x3c420586ca9553 0x1b2e0698ce30846 0x392e56088bb0f15 0x156a726c55f1629)) (q (w 0x1e447094e4f8306 0x39461ab8de49c27 0x6e607a81b90049 0x1fc0418331004d) (w 0x7be0f78d5c8663 0x32c2199c5070665 0x13046364cb185aa 0x357625f8e2698db))))) (q (q (q (q (w 0x2cca70fc4c31c3d 0x12f457f4215842a 0x143e27f850e95ff 0x360236ac17b0da9) (w 0x20ec6f54b3382fe 0x12fe25f89569b03 0x281a015c15b0055 0x64c674495782fa)) (q (w 0x33a625d8db8940f 0x328a6dbc4bd1b6d 0x140c59944c18982 0x12ee25d8b3a9667) (w 0xd1a465c1671195 0x1c9c3a74347897a 0x7a60f48d36897b 0x327259dc55f10e9))) (q (q (w 0x166423d8477044a 0x36e6080879a9947 0x37ae4728aad19a1 0x389e39981570e69) (w 0x2652729c1ed0c75 0x8840c24995834e 0x395e0d68cce9cab 0x3352107c009041d)) (q (w 0x1de26f5c8e51bd6 0x1efc2e44e598b3a 0x17a42478dc89cb7 0x31de2f48c770bda) (w 0x7ca0abc1570f19 0x118c2a34e5d80ce 0x39860e881f89cbf 0xfa44f58a7715c9)))) (q (q (q (w 0x371e0c98dc69cc7 0xcba3dfcb310f7d 0x1cc45dc8d990376 0x366607d82a8865f) (w 0x19fc1804e65859a 0x399e3f588bc8cff 0x1cda651c3e91946 0x7940fa4e279c4e)) (q (w 0x39a60cf89ba83cb 0x39ae6a28d3d0f55 0xe9a736c2211a35 0x89468d4e6f977a) (w 0x7e46258c7c9ce3 0x19c5214c7d9a56 0x39d60c1863a9ce7 0xb7a73bc0d51321))) (q (q (w 0x330a73cc18d031e 0x88c57e84f5042a 0x88c5438a8c9cf7 0x39f626385f2950f) (w 0x13ac18183d30ded 0x2cc273fc52d0b3a 0x264a740c7e1108a 0x159c33d4e8381a6)) (q (w 0x61c6738de49d0b 0xd545138c009d0f 0x9d40558ad09d13 0xaec11081829d17) (w 0x44c3bd4e8d857a 0x2fbe0348bee9d1f 0x3a46057816b01d9 0x125a749c0d30eb9)))))) (q (q (q (q (q (w 0x16b224bc3b90c0a 0x7746be45ad8f3e 0x35f61ef85948f3f 0x3432741ce830eb9) (w 0x3a0c6f2818b031e 0x59c0b0877a9a1b 0x3a560b0869c9d07 0x3a5274bc1610f51)) (q (w 0x20274cce83021e 0x4c7054e9b8042 0x1040fc4e0b95aa 0x5843dc4e9d808e) (w 0xbe42028ccc9d3f 0x5fc2c34ccd87e2 0x12c5e54ea182fa 0x333666689c09797))) (q (q (w 0x2b4a3fec7fd1d19 0x1f644ed4ad38156 0x276e73d8e868fb3 0x11da73dc2771b41) (w 0x2a42cc4e8d8906 0x13043d44ea3814e 0x44c74c4ea58f6a 0x1fac2584e999d06)) (q (w 0x3aa60b087b09d4f 0x3aae4b082c919d1 0xaa2756c0d51aa1 0x19b432f82e91606) (w 0x2c0e2f883a08cbf 0x351c3d584c51099 0x1ec426288529a8f 0x1ecc26288549d5f)))) (q (q (q (w 0x3ace0ae87669d63 0x2b8a75ac4e1074d 0x1edc3dd877b05a2 0x219426187b29d6f) (w 0x21b426187ba9d73 0x1ec426188629d77 0x3afe4a382a69d7b 0x3b064b48a210e05)) (q (w 0x22f2761c1d90581 0x394423b84a30be2 0x16645d183a104ca 0x12944d6426587d2) (w 0xe841328a61030a 0xfa42cc8ba313a2 0x1a7426287cc84cb 0x328c08a8a969ca3))) (q (q (w 0x2a941d085f1117a 0x2e8c1328e5107d2 0x1eec262885c84cb 0x16ec0cb8e069947) (w 0x128c69585951606 0x2fc40c3835b08ee 0x99427a89eb14ee 0x381e1f489d10742)) (q (w 0x381c13481f71871 0xc3453480411a56 0xd6c23b84a30602 0x108c4528bf1030e) (w 0x99427a89eb14ee 0x9961f489d10742 0x381e34e84c30fa1 0xe9a762c123073d))))) (q (q (q (q (w 0x24e45494ec7808a 0xf7c20f8123179a 0x18dc58c49398742 0x1cea31bcd471796) (w 0x9a431b83c3144a 0x351c1d089390b32 0x99475e80d51c0e 0x1cee20f8ec48c6f)) (q (w 0x2c6249cc3a107be 0x18dc27a8d471b26 0x18de13280d51c0e 0x48c20f8ec71271) (w 0x26e249cc3a107be 0x166c274830311ea 0x1664214842b088e 0x8941f68bf10b2a))) (q (q (w 0x1b458c4ec58742 0xc041a68ec7874a 0x3ae47628e0707be 0x18dc1d08a651d7a) (w 0x10fc2dd4ec984ca 0x16442118219088e 0x18dc1d08ec90b32 0x48c1ef8a609d93)) (q (w 0x1b40714ecb8776 0xd645e583a50aae 0x3b147038ec909ea 0x3af47658eb914ca) (w 0x38e1d082650c6e 0xf4231bc43f0ddd 0x38c6a343d180da 0x25cc3db40e384ca)))) (q (q (q (w 0x1c5c72d42658f66 0x1b744f388c50dd2 0x14b44b98a230862 0x298272dc4eb0abe) (w 0x1cea639ca6518e6 0x1cee1d0847707ba 0x171c18183d31655 0x27bc4628af51836)) (q (w 0x13ac38b871d1162 0xcd472d4b2b8a5a 0x1f6c069873b0eba 0x1674332868b02ee) (w 0x2cac76084831326 0x1cee38189690b3a 0x1b9a3edca7f08ed 0x1acc728873b0be2))) (q (q (w 0x1cee07183a10d7a 0x220c44789731115 0xd24639887f110e 0x136c6004a7f866a) (w 0x2704215844714fe 0x1cec06a83eb1cee 0x21a239dc0e30742 0x3ae44b982650986)) (q (w 0x35cc275875084cb 0x22c44f38b1915ea 0xe7c51d83030e0a 0x9946978335050a) (w 0x351c75c842b0892 0x31d253fc3a10abe 0x1b6c38285c91ae6 0x9dc28a86c91162)))))))) (q (q (q (q (q (q (q (w 0x2a241378303033e 0x29fc6b48b6d04ea 0xbec75d80e30abe 0x3af406a8c730776) (w 0x3ae429683a11a8e 0x219c26187b48d93 0x1cec70386c91513 0x1b242f889b88d93)) (q (w 0x393a364c3a10e76 0x270239dce5106aa 0x3541f589eb169e 0x38c27b83a10e76) (w 0x130c3a24ec18d92 0x138c09e8e271d6e 0x29c04e842b0892 0x3a2c13a82770846))) (q (q (w 0x2f4c0ed81f104e6 0xe042f889b91632 0xddc1d28553070a 0x35463983bb0696) (w 0x3b046a38ebd1c0e 0x38c27b83a10d92 0x1b2620f83a8870b 0x1d2e1e1874b0245)) (q (w 0x11c3648c4b0fb1 0x26b423e811b0082 0xe141ab800b01c6 0x1f6659587268d93) (w 0x220c4478ced1116 0xe7a760c87f110e 0xe8426e8acb1492 0x2926364838506ae)))) (q (q (q (w 0x33b44458b2b0bcd 0x17c4447855f110e 0x2994180887f1106 0x120c25284a31492) (w 0x1b2607183a10d92 0x2162524c35108ed 0x131442b4ec5898a 0x3b143db4ec98f6a)) (q (w 0x30e40cf8a249d8b 0x172438288b10a26 0x26f4296859d050a 0xe840698d310be2) (w 0x3b142758ca3070a 0x1b247588ec901c6 0x306c50988d49d9b 0x10ac22389bd0b3a))) (q (q (w 0x167437b4a138742 0xc0c2f889bd0a5a 0x27041e98a13084e 0x13ac65183a11d9a) (w 0x3ac476480e31d8a 0x16743ec46c98d92 0x11f4023855a8def 0x1b24071835b09ee)) (q (w 0x1b241ad8a27070a 0x1b261c280e309ee 0x29fa3ecc4451789 0x38c1d0843f0246) (w 0x26e45448ebd1a8e 0x3ba509c6c91d76 0xa3453080250816 0x9669780d30372))))) (q (q (q (q (w 0x14b41428c750b91 0x15dc37588c5004a 0xf0c1dd812309ca 0x284c58c8c510756) (w 0x351c3ec8ebd070a 0x26e429683a101c6 0x2a2475d855f1d72 0x130c3db40258d92)) (q (w 0x17c401241b990d2 0x77458c40258742 0x941ac855b09cb 0x13dc1c286c91a8e) (w 0x25c47a402581c6 0x33b42758973012f 0x152a071c8871106 0x220c4478ced0abe))) (q (q (w 0x2ff458c43858a5a 0x157c4fe8c1a8a97 0x108449c8e068d93 0x24e606a89c891eb) (w 0x25ce1a8811b08f9 0x3adc16484c51049 0x3b14651828515c6 0xd5c565847c9393)) (q (w 0x240e721890293fb 0x20045f281871771 0x391459448018626 0x22fc48384f1030e) (w 0x2004223844514ee 0x25d418983a7008a 0x9428683a11846 0x295e1f58a569427)))) (q (q (q (w 0x29fe4b98a619ca2 0x241e20c84f1120d 0x13143d24ae387d2 0x292455c4b29904a) (w 0x13c46c389aa9493 0x394452483e918eb 0xe8401284e31cee 0x2b147134e439426)) (q (w 0x9d448b81ab1392 0x35405381110852 0x11dc52483791ca2 0x34c45718a7f08f6) (w 0x10ac224844514ee 0x3abc0128e4309ce 0x245e1d08a13137a 0x10402389b11355))) (q (q (w 0x39dc728835b08fa 0xe84509802509c6 0x27240408e269357 0x454020803b0d2a) (w 0x106c1f48e511d16 0xd3c61f89eb1802 0x111453b8d3114fe 0x26ac273842b0892)) (q (w 0x26f475783a1122e 0x31d401246959426 0x1df43c38b52922f 0x17ac21882d1059e) (w 0x1c5c2e585c90bce 0x13a42c089ef0e0a 0x16741428917144e 0x3b141e9846f1a62)))))) (q (q (q (q (q (w 0x109c452842101a6 0x328c53b83010622 0x120c25284a3094e 0xe8475789bd0d2a) (w 0xe842f88a13004a 0x1cda34aca131a8e 0x11da4d5c743098a 0x245a4e4cab906b6)) (q (w 0x1bd248bc3a10be2 0xb242ab84e90aba 0x2ca41e98047146a 0xd6c567847708fa) (w 0x39dc2ce8e51122e 0x328c2f884e1137a 0x3b146a386950742 0x245e64689aa8deb))) (q (q (w 0x29dc73b49ab887e 0x11dc02483731ca2 0xe8437a83e908f6 0x1bd66a38eaf0d2a) (w 0x351c37a84a3122d 0x1bd634a83a11d5e 0x2cda509c3dd0245 0xeec0918a7707ba)) (q (w 0x143461183a10d2a 0xd642a54c75804a 0xc4c2f8832f09e2 0x14346118a771002) (w 0x1bd41d086950776 0x152e37a8c75004a 0x48c53b83df166d 0xeec012850d1846)))) (q (q (q (w 0x152c1d086950dea 0x152e57b8bac804b 0x943d184c5101d 0xb34063877a898b) (w 0x394459481111a52 0x2b8c5518a4914fe 0x195c7578a77088a 0x1c1c4c185e90e22)) (q (w 0x1124698827f0b96 0x157c21584c50742 0x1a564de859d1d92 0x1496295819f0a49) (w 0x1bd62c084e91205 0x2ae24fbc9f70bd1 0x32e40d74ae394fe 0x2d842138be50236))) (q (q (w 0xf7453f83010622 0xb0c1648b2915c6 0x1a54273815513ee 0x9f42ce8eaf004a) (w 0x13141d085f1137a 0x2b8a34acec90abe 0x27bc5948c1b07a6 0x17244ff87050592)) (q (w 0x157c34a8eb10a5a 0x328c2ce8ec909e2 0x17c44de827d1d8a 0x161234ac4c50742) (w 0x172c4f5870507a6 0x16161d0842b14ee 0x108c4f783d30db1 0x12d417480c10cce))))) (q (q (q (q (w 0xb242c284e702aa 0x9f42ce83a10412 0x2ca45678a60896b 0x26f46518695096a) (w 0x3b1475783a10be2 0x184455c44b5898a 0x18461ee89168b0b 0x12d475783a10b0a)) (q (w 0x3abc4d583a08d2b 0x2847284917896a 0x108c4f5847b1392 0x245c30889ab8742) (w 0x1a5425a8eaf0742 0x18461a48a76896b 0x222a1c2c38510fd 0x184443f888f01c6))) (q (q (w 0x13c419783a10856 0x11dc20c839e81c7 0x12d41d085f101c6 0x2a6420c890081c7) (w 0x1c0a071c4b501c6 0x1b9c35986bd1cfe 0x300423b839f12d2 0x284642469593fa)) (q (w 0x245e012847b0846 0x1c0c3ae859d1cb5 0x1af40bb86650d16 0x245c1f589690d66) (w 0x472345c4b51002 0x27de23d84230142 0x5b44fb83eb0021 0xa741d0868b02e2)))) (q (q (q (w 0xfac53a8c7293ff 0x29861d0888b0dce 0x2846af8e790571 0x11ec21189f71842) (w 0x11d40c287c693ef 0x27fc0b689f707d6 0xcd41a48a610d16 0x200427385f10d2a)) (q (w 0xe8407184b513fa 0x1a2c744873a8d17 0x38c4fe880109ee 0xcbc1c240e3896a) (w 0x29dc282888b169e 0xe161d0842b088e 0x220c43f852d0d91 0x223c443888b19da))) (q (q (w 0x1a2e1e983dd0246 0x2d3c1ee85050245 0x1f6a34ac3bb1202 0x13c42f8832f0d16) (w 0xeec1d583850d2a 0x38e1d084b501c6 0x943d184c31021 0x351c04b8264804b)) (q (w 0x6e475c84eb0b3a 0xc6c22e8e14812f 0x279c2888a230cee 0xb3c2e487051162) (w 0x2cac1fd85e904fa 0x14b427580970dee 0x351c197855f1d72 0x6e44dc859d004a))))))) (q (q (q (q (q (q (w 0x25e27880e31512 0x23142898bd91869 0x1ba437588b113de 0x3ae429684eb0aee) (w 0x25c1d5832f0abe 0x946a38a8909e2 0x38c0dc89b90b3a 0x9961a58a76812f)) (q (w 0xe844ba83591002 0xb945aa873e870b 0x156c2ae81db0bd2 0x29dc58c8bd30aa6) (w 0x235469787071306 0xe84215844904ca 0x1e9222ecd471d7a 0x33f425ac8270986))) (q (q (w 0xba458c82c30592 0x9f42e487110cde 0x14b422e84e702aa 0xe841c28eb909ee) (w 0x16740128ebd1a8e 0x3aec04b81b91372 0x9f4012409781c6 0x1d14261873688bb)) (q (w 0xe8404b84c38786 0x25e58180e31a8e 0x3942071c4f1065d 0x172c2cd8595014e) (w 0x9fc21586dd118a 0x13141d084491a62 0x11dc02483351446 0x172e04b83e908f6)))) (q (q (q (w 0x245c21180d11ca1 0xbec45e84e90b96 0x3b244de8ca31572 0xfa423d84770092) (w 0x5b44fb45cb812e 0x172c30884e7122e 0x11dc02489d10742 0x172e04b83e908f6)) (q (w 0x172c2c286110fb5 0xe841f489d108ee 0x26aa2c2cb03012e 0x274448089eb14ee) (w 0x161404b83a107d2 0xfb40608ac68b0b 0x149c0cf818104be 0x195c46285cd0a56))) (q (q (w 0x288c18986e30dba 0x240c19a834d09d2 0x29dc21589750626 0x11400845cb8742) (w 0x10646128bbd073e 0x172c27a88bd07da 0x10fc697827f1d76 0x9475e8d470892)) (q (w 0x17c44dc8a89012e 0x20022e5c5850742 0x1a2e4ba8a2d069a 0x381c1f68d690b31) (w 0x1a2c27a8b1918a2 0x161404b8d470b96 0x17240ff8cde8b97 0x195c462827d04ba))))) (q (q (q (q (w 0x14b42bb86f30dd6 0x13d42f8855f1372 0x30459b8ebb1d72 0x48c7658a7707be) (w 0x2a242e583ab0776 0x9475e8d470742 0x22f22e5c0970b0a 0x1c144588af509d2)) (q (w 0x3ae418184191476 0x34bc4ba839f04fe 0x10ac224843f04ca 0x172c4dc8097004a) (w 0xe846a38ebd0be2 0xd64400427f8b0a 0x2c7c2cc469592ea 0x1b47038c211862))) (q (q (w 0x14b422e84231632 0x25c13f86951d72 0xe941d085f11372 0x351c2e5839f0606) (w 0x314458c46c98b0a 0x25c36483ed1c0e 0x2c62364c5851a8e 0x16641ce855103f2)) (q (w 0x381c1f68d690842 0x25c13f86c906b2 0x130c2c28d470b96 0x25e2c28d470742) (w 0xe842f8827d1379 0x14942e4427f898a 0x1c7432b88c504be 0x109c39380c10e46)))) (q (q (q (w 0x131404b84830622 0x130e651859d1d92 0x130c75889cd0e4d 0x9fc2f889bd0b3a) (w 0x3b1424184f11d92 0x12941808a771946 0x3abc1d080970946 0x2ca45078a288987)) (q (w 0x27bc0ff82090e2e 0x289c27485810ca2 0xf4c23784710182 0x13142418421084e) (w 0x16742528eaf14ee 0x11c604b83a11946 0x34a459489b51871 0x29c461086570182))) (q (q (w 0x11bc239835b0e22 0x13dc2968a270b92 0x167423883111d62 0x130c13f85f1137a) (w 0x3b142628ca30602 0x25c25184a51d5e 0x1a54278427f8742 0x222c180446f865e)) (q (w 0x3b02238c447088a 0xc3427b8301169e 0x17c426d8d2d08de 0xe8425184a50906) (w 0x172213fc09704fe 0x195c382825d15da 0x13a428886d11162 0x26f445e827d0a5a)))))) (q (q (q (q (q (w 0xc0c1888eb10be2 0x131453b8301114a 0x129453880c10946 0xfa44e880970742) (w 0x19f4180446f84fe 0x11bc1f489d114ee 0x25c25184a504fe 0x13741d0427f8742)) (q (w 0x3ae213fc27f012e 0x2a24278832f0dee 0x3aec0dc89b90906 0x11be13f80971a8e) (w 0x3af417d8381176d 0x130e13f8d47012e 0x195c4da8d290969 0x2842e487111632))) (q (q (w 0x2f347038c2104fa 0xc042038a710182 0x3ae427b852d0986 0x3aec2ce8025070a) (w 0x11bc4dc80971d7a 0x6e41d08d470fb2 0x9fc22e438584fe 0x17244738d288987)) (q (w 0x2c6c29684b50986 0x3041cc8eb909ee 0x101c5398421166e 0xe141dd84d90246) (w 0xe8475d859d08de 0x9475e8d47012e 0x6e613f81b91372 0xe161d084db012d)))) (q (q (q (w 0xfb453d8ec70309 0x28042cd85910b26 0x3aec2af848308ba 0x13d454480971d7a) (w 0xe143458eb90a5a 0x9fc4dc8d470372 0x117613f8d4715ae 0x7fc37984c30fcd)) (q (w 0x13d429685970aee 0x3aec59b855f1d72 0x3b2c1ef84110182 0x11741d584d90246) (w 0x351c04b83a11512 0x6e44dc80251d7a 0x29ec513445d84fe 0x1c32237c7eb117a))) (q (q (w 0x10842ca83030b36 0x314470383ed1ad2 0x14b41c2827d1632 0x11bc27484f31d72) (w 0x26e40128ebd012e 0x9fc6a3845d0372 0x287c47a8a64804b 0xe840128445061a)) (q (w 0x9fc6a381b91d7a 0x15742728556804b 0xe64610852d11e6 0x10842ca8eb90606) (w 0xf7c20884e909e6 0xefc0918ecb08de 0x117401283ab09b2 0x25c1d089b90372))))) (q (q (q (q (w 0x17c413f8ebd1a8e 0x157c74040258742 0x61c0c68e74812f 0x9fe5ea88a48373) (w 0x20da1c2c55f0a8d 0xe663c288311a06 0x2f21b0c3610751 0x92405f43a1813e)) (q (w 0x375205fc0ef01ea 0x13044364249804a 0x21b222ec89d10ba 0x27d443344b59b72) (w 0x268c22e84690987 0x37ca262c0251306 0x56439a44d9804a 0x205c063876e89cb))) (q (q (w 0x1ea455987b48a4b 0x42c23445858f56 0x5bc39f4597804a 0x22ec35485968b97) (w 0x1a2e74b884e8ca3 0x1daa34ac16110e9 0x2d7426246c982ba 0x5843d546d18182)) (q (w 0x1bae34a87b48dbb 0x1e2a379ca1b0981 0x1d5a37bc7ab02b2 0xa8c4fa470782ba) (w 0x1ab438b85470982 0x2c9446e88e30dbe 0x130a386c0250abe 0x37c469047118592)))) (q (q (q (w 0x1fac25b471d804a 0x1c9e5bf84f30702 0x946ab80c71169 0x1f1e2828cc88e77) (w 0x12c23ecc97d15d1 0x2aca3edc2f705f2 0x217457287e787a6 0x36844c18b98916b)) (q (w 0x23560128b0b155e 0x3a9a473c6dd10bd 0x23ce5bf84f30702 0x199c33488f70fb1) (w 0xec45c086fe8fb3 0x19bc4c183fd075a 0x2c2c25d89d90c8a 0x399a47ac0250bde))) (q (q (w 0xb2471c491789d2 0x26ae164871c92fb 0x1ed4386c33b0e19 0x120c585898312fa) (w 0x274433f497d804a 0x26e60128b408cff 0x25f44d5c10b1355 0xc5c5ca497d8906)) (q (w 0xa144f449bd973e 0x25f45898710939b 0x1c6a4fbc0250906 0x40438e49fd8d6e) (w 0x16fc4884101859a 0x941da88b71c9a 0x260c4de878893ff 0x21442418b0b0202))))))))) (q (q (q (q (q (q (q (q (w 0xb2442987cb1072 0x1c724dec85b004a 0x280624182c91a8a 0x1f745cf83171661) (w 0x2bd2507c87f1086 0x181418286c509de 0x14b445688ab172a 0x2dfc2808483141e)) (q (w 0x17ac2ae85a90b4e 0x14fc2bc84830bda 0x25dc5358b0b1306 0x2d9c5a648ab804a) (w 0x22aa456c02516e6 0x28044fb89bd0592 0x1ca618187289157 0xb2438e810b0f71))) (q (q (w 0x1f62455c4831156 0x36dc5c947d9804a 0x1ea43d687a70f3a 0x1c742f685eb0216) (w 0x23744a88b0b1306 0x1ee238ec2c9004a 0x21e40128b0b1d56 0x1c7624188ab0e3a)) (q (w 0x2194340830516f1 0x15742d48b7f15aa 0x17b42f582f30766 0x23744c18697172a) (w 0x20ec29f84831616 0xb2442687cf10c2 0x27dc38e886b004a 0x23cc2848b9e8d03)))) (q (q (q (w 0x25f45bf85db0e4e 0x26ac3d445db8d02 0x1bfc1918dc28e3b 0x13a40e282a7046a) (w 0x12ec1fe85530aae 0xcdc1c082c9116e 0x1ecc3d387ad066a 0x101c2cb84670962)) (q (w 0x942de848307a6 0x17c43ed871d15ca 0x183c4d18a6b12fa 0x176c2f78b0b12ee) (w 0x9434085790906 0x2dec1818b70866f 0x279c3058c6d0a86 0xed438b871f133e))) (q (q (w 0x176e19d89f50abe 0x338a2c6c0a30b19 0x2584674471d8522 0x22ae2f886808e3f) (w 0x1b744bec0250c89 0x22ac42f83b50906 0x117219bc337109a 0x120c39384b50e2a)) (q (w 0x227225ac025066e 0x2c2c55989a3115a 0x17c436ec025111e 0x12b4257867f07a6) (w 0x21b442e8483096a 0x198459a44b5866e 0x2daa330c02502c2 0x19843dd4715804a))))) (q (q (q (q (w 0x23cc1da889d0676 0x217424184b510f6 0x108225ac33710da 0xf4c19a8a270e52) (w 0x42c2cb8b3508ba 0x25dc4d18a6b0f76 0x21b424188a31616 0x12d42f88025112e)) (q (w 0x19c43dd4661866e 0x21ec57283b507a6 0x21b424186610fb6 0x9425a833710ba) (w 0x1c1a25ac4db066f 0x3aac584466182b2 0x213c42687a90d16 0x39c40dc4671804a))) (q (q (w 0x27a413b80011282 0x57439d87d91026 0x1eb43b582c90216 0x12c41c0848310be) (w 0x1c1e012844f081a 0x120c394c3b512f9 0x27dc33887071c5a 0x10ac2418681089e)) (q (w 0x21a338c337096a 0xed44264681803e 0x1f6619d8a228e0f 0x227427a87e71179) (w 0x21ec45b885c9157 0x19c419b842b0906 0x1c5435a4337896a 0x5643d644b58e36)))) (q (q (q (w 0x1fca338ce830f1a 0xed43d44715815e 0x191601286450fe7 0x214c4e887e71105) (w 0x22f427487d88fcf 0x1c5c1e989ab93ce 0x1e1416883991372 0xe664128831106e)) (q (w 0x26f601289351689 0x19843ac81630ef5 0x1e2455987948cc3 0x2c2c4d1846901fa) (w 0x21724e8c0250b0a 0x2af43dd49f79bb2 0x280601282d1113a 0xcec2af8d4b1615))) (q (q (w 0x27dc500879b0f2a 0xb0c0008c4d038a 0x283e0128483137a 0x6b46898dc105bd) (w 0x88c74380ff131e 0xe646408a0f17e2 0x12cc26d8483066e 0x330c6bb8e869437)) (q (w 0x283c11189db15b2 0x286c27a8ae507da 0x120c19b83991902 0x276e33084b309b6) (w 0x38e2507c4df0965 0x2bba50dc0251626 0x1b460128b0b0da2 0x3f43cd8a9d0f29)))))) (q (q (q (q (q (w 0x1b4601284d90da2 0x393436d8b331445 0x1e643ca833b1616 0x1b444fb8a010f36) (w 0x315a516c0250906 0x34c13a84270a3e 0x11242868a2d0446 0xf4c4e84a2d8966)) (q (w 0x11246408a2d15ca 0x12cc19b839913b6 0x2c4c68143998906 0x940ac87bb0f6a) (w 0x1b6c2cd870e93a3 0xcec5858e4d1566 0x1e6c3c487950e1f 0xc524e8c02513a2))) (q (q (w 0x27441cc49db8a3e 0x27e468143998906 0x20c441b87850fb2 0x24843c149f9904a) (w 0x1b444fb8a011b9a 0x27e46b289d1004a 0x165427480c103fe 0x10443f5843f14e2)) (q (w 0xe6417f82fb080e 0xe6625983370906 0x18ac39f8e17029d 0x1e143d280fd0bde) (w 0x5643d246d1804a 0xdec1c186d113a3 0xe0e19b8785096e 0xe0a368c40711d5)))) (q (q (q (w 0xe6439386d1141e 0x3fa1c1cc810966 0xdd41c180ff932e 0x1c9c36884b70702) (w 0xe0e64084b30732 0x130a1ccc1590f35 0x1e2c16884831626 0x23ae012838310da)) (q (w 0x12dc1c0837501fd 0x209c47587270da2 0x12cc64083370706 0xe0e012870e81ff) (w 0x3fa25bc8b51139 0x2c2a07fc4b30be2 0x359c64244b3804a 0x1c3e5c28b048da3))) (q (q (w 0x3a1c53c81d9047d 0x1c9406a80d319ce 0x1c9e11181ad04ea 0x312a45ac8d511e9) (w 0x2356089810f0306 0x60a475c0250001 0x24745d78047021e 0x27de559887491eb)) (q (w 0x27e641481610f49 0x1c5c3ec8b330bcd 0x119c355895d0dbe 0x179e012855f0676) (w 0x12b42578ceb0cfd 0x1c5c6088b7a9403 0x1b844f389510dd2 0x283e01283b50abe))))) (q (q (q (q (w 0x20a450789170fb1 0x20d42f383d31402 0x20b44128831106e 0x23b248bc50d0906) (w 0xb0c58582bb1346 0x1f62476c0251436 0xcec23386ab0dbe 0x230c5ca4a0f804a)) (q (w 0x2c2c4d1898308d2 0x21143f088811136 0xc5c47686dd141e 0x13a4282858f173e) (w 0xf4c25784ad0906 0x25546d74a0f804a 0x2e7c4bb81ff16c2 0x214c42d880f11da))) (q (q (w 0x2e12476c0250906 0x2d845f281a916ae 0x28b626d8b9f0622 0x28b444185e71115) (w 0xf4c50788ed0dba 0x120c39384db0cfe 0x425784ad0a1a 0x43c0c345e7804a)) (q (w 0x1b765c2870f0cff 0x3fc48b85e70be5 0xb9438d45e7866e 0x288a370c6e112a2) (w 0x176c16786e1033a 0x20ac41b88290676 0x14343e288251062 0x9e408486d48dc3)))) (q (q (q (w 0x279c174814d0a8a 0x1c8c38b866f0c56 0x30436e82c31c72 0x215c42884e90846) (w 0x1c8e012885d1c1e 0xb0438b81c50bed 0x1b7416181311c72 0x1a2c3d487230b1e)) (q (w 0x217442b8e0f101e 0x15e42f886e109d2 0x27ec43a45f78906 0x36ac0a8472390f6) (w 0x1ed438d86bf0c56 0x12d601284b50676 0x38b414a801f01ed 0x33c439184b51262))) (q (q (w 0xb0c09b82d70266 0x108406086dd0a3e 0x17c42418bb10846 0x7640c344b589d2) (w 0x163c36e81310582 0x12d42fb472387da 0x15e42f886e10e46 0x304c00644b58906)) (q (w 0x1b740c382d7055e 0x12d42e88595044e 0x1b843918bb10a0a 0x12d624185790be2) (w 0x35940d685d30e49 0x17c43708723096a 0x377a25ac4830af2 0x60c15c45f78352))))))) (q (q (q (q (q (q (w 0x2e143878933021e 0xb5c6578de88dbb 0x12c417e86dd0262 0x1b8425a87eb043a) (w 0x17c419b85790906 0x19fa25ac0ff0bce 0x2cec43d45e78226 0x44c08787cc8cff)) (q (w 0x12d625a88ea8dc3 0x260c2a28d110985 0x13a42c78b0b0db6 0x219c2af8483145a) (w 0x944318a0110da 0x27fc435470f8ff2 0x21b4241870f10be 0x18d2387c867104e))) (q (q (w 0x32bc4f381f509d2 0x130c71787170352 0x1b7416182d505ae 0x1c3c3fc88670abe) (w 0x12d4426886d104e 0x12d607f83370906 0x120c4128ab31061 0x22f41e986dd0c6b)) (q (w 0x3fc25a84f50fd6 0x2e4c44d470f866e 0xc5c2f685eb0fc2 0x37b45cf89831566) (w 0x1f9c5858a1b1156 0x22f41e984830586 0x1c8e01284f50fd6 0x12d4391870f0001)))) (q (q (q (w 0x22d2387c02501fe 0x22ac6f689f702c2 0x1b7416185851436 0xf4c31a85790906) (w 0x1c3c19b80ff117a 0x425a84f50fd6 0x3a142614635804a 0x24444c185a7075e)) (q (w 0x218441d8b0b162a 0x219c436855f0f9e 0x9418b886b0a5a 0x21944318483173e) (w 0x1c3c4ff885e8e1f 0x2134436886710d6 0x12d407f84830c6a 0x1c3e4d184b28c6b))) (q (q (w 0x2aba391c5f10c69 0x1ba45708beb0d16 0x215458588e31306 0x214441c885d1c1e) (w 0x21d2393c025109e 0x22dc43d47e7916e 0xe0e21587e70706 0x2acc34a83b50d75)) (q (w 0x12dc1e989f70b0a 0x1c9c3ed838315ca 0x13d43f584b106ca 0x12d431a85bd0e46) (w 0xb021c1c4830af2 0x88c47a8131190e 0x260c2978bea896f 0x20ec58588b71222))))) (q (q (q (q (w 0x941da855f10c2 0x1c8c258885f06ca 0x16f43f585790906 0x2194433886d109a) (w 0x12d427a86350706 0x18145ce867a8707 0x20bc11e85a70a5a 0x1c144568b951c46)) (q (w 0x238c4d189830dd2 0x20b4405827d1616 0x20d4411882b0f8a 0x2d4225ac025106e) (w 0x29ac39f851300ce 0x13cc417852d12ee 0x6e40ee8d8d09d2 0x2e7c18b84b517e2))) (q (q (w 0x120c25684af19d6 0xe0c41a882d01fe 0x12d60128337104a 0x20a41da872f0f49) (w 0x209424184b50b0b 0x940008025066e 0xba41618c4c896b 0x3da34ac27d0c6b)) (q (w 0x12dc2c786d10046 0x2bcc1608cf1047e 0xb5409b82d71852 0xc0426f86dd0262) (w 0x12b425787c714ee 0x8e1c181db01fe 0x3fe1c08375132d 0x261457a865b04b9)))) (q (q (q (w 0x1a5209bc8731026 0x24c225bc80f0d16 0x4dc25b871b1912 0x238c33388dd12a2) (w 0x944bb8a6b12aa 0x1ee40b0871a826f 0x254409b885b10f2 0x7fc113802511ba)) (q (w 0x10346b2859509d2 0x12c420384110fd6 0x76c01188f301fe 0x4de25a83830906) (w 0x1036203840d15c9 0x4de2f8813711d5 0xcdc24185851049 0x225ac025026e))) (q (q (w 0x103425884b501fe 0x4dc3ed838311e6 0x8c3fc4001804a 0x8e0008337104e) (w 0x3fe41380ff0ff1 0x23cc07f840d0961 0xcdc1c180230fb6 0x3a7c43c40018002)) (q (w 0x3fe1ff88128047 0x4de71686c90f59 0x1ed219bc0251561 0x11c48e43839942) (w 0x139439b43ff975e 0x42068ca6896b 0x2e7c6758b26896f 0x139601286b889bf)))))) (q (q (q (q (q (w 0x161613a80d50305 0x9d413b81ff1409 0x53232dc1ad148e 0x940a8414d804a) (w 0x135e01284d682a3 0x53a269c02509a5 0x940a9414f804a 0x11ae012846a82a7)) (q (w 0x119a234c02508d1 0x9426a4467804a 0x134601284d089ab 0xe4a236c02508d9) (w 0x941ca4393804a 0xe460128390872b 0x23821cbc025072d 0x943534695804a))) (q (q (w 0x1ae60128aae8d4f 0x2b02364c0251559 0x944904723804a 0x1cbe01288e28e4f) (w 0x1c4a3e3c02511f1 0x942f74713804a 0x1f9e01289768bdf 0x2c923fcc02511b9)) (q (w 0x945bc48ab804a 0x22d60128b5e915b 0x2c3a46ec0251529 0x9457748e1804a) (w 0x1b1e01286c691c7 0x256a453c025114d 0x9447848ed804a 0x23ce0128a5e91e3)))) (q (q (q (w 0xb7247cc0251221 0x945b142dd804a 0x18fe012863e9223 0x2c5247fc02511fd) (w 0x9468f4917804a 0x1976012865c9243 0x23f24adc0251a41 0x946ce48fd804a)) (q (w 0x27de0128ae892ef 0x374a465c0251195 0x946fb49fb804a 0x28060128b1093ff) (w 0x3822502c0251c65 0x946f54a0f804a 0x1ce601287389437 0x392a516c0251c99))) (q (q (w 0x944724a3b804a 0x297e0128b0c91cb 0x2c02344c0250d11 0x945414a61804a) (w 0x9601288de94eb 0x12da46fcdf50ff1 0x7ec4754a7994fa 0x188c4d1846894ff)) (q (w 0x53445d8d489507 0x2a561a489749513 0x4f254ec1f711d5 0x129c26f4aad809e) (w 0x10bc21a867a89bf 0x2abe4f48832885f 0x23aa558c3030729 0x2b0613b8abd9b0a))))) (q (q (q (q (w 0xba2563cd851039 0x85c68d4ac19582 0x275e06a89d6959f 0x2b5e1d6848709a9) (w 0x9bc21182450b71 0x16e624189f4848b 0x53a571c2d10f2d 0x30c3014ae981f6)) (q (w 0x2bbe08b8d0895db 0x2bde1fb80950ce5 0x17724d0c9a109a9 0x5843db4245848a) (w 0x2c0e45780f69603 0x2c1607788af010d 0x17ba09cc139010d 0x2c2e0a98b098c56))) (q (q (w 0x3812586cd6101dd 0xb945ca4b0f80d2 0xc5c44f872f0e2e 0x5643cb8b9f0be2) (w 0x211c44288870f6e 0x120c58088770fca 0x260c2594b119142 0x3bc05086bc9627)) (q (w 0xb245004b1580f6 0x7bc0f681449633 0x23544194b1b8ada 0x2c540fc81c51402) (w 0x1edc0ac87970176 0xb940aa84e1191a 0x21dc4758e9d01f2 0x139a58ac8871602)))) (q (q (q (w 0x55458a8b1f8892 0x2c5658088771622 0x2c9609e80e9010d 0x2ca62738aab00b2) (w 0x91c623807718fd 0x4fc03e805701ee 0x138464680bb027a 0x1edc0ac87971652)) (q (w 0x55444388eb162a 0x1d445888b0110ee 0x1dd40ae87b680ef 0x1ac424f407780ee) (w 0xcb41938a989603 0x2c461da84d6865b 0xea258ac2211a2d 0x294638497b92f6))) (q (q (w 0x7d2595c1191653 0x16e259ac1d904d2 0x8840c045b98586 0x16525a0c27304de) (w 0x6b42944b458ba6 0x1aa6354846c969f 0x53a5a8c37506b9 0x33625aac6990c56)) (q (w 0x1b40264b57801a 0x2d761ab8acb1796 0xe4a5afc94b11d5 0x258c1554b5596aa) (w 0x20a43bf878c96c3 0x28ec544882696c7 0x1dac4e7873a9477 0xdcc4b74a899026)))))))) (q (q (q (q (q (q (q (w 0x1be43f34b678aa6 0x2dc624184d496d7 0x40239dc15d0e75 0x2dac2c34101891e) (w 0x2dfe104872696f3 0x17a24fbc48f13ed 0x30742594b939626 0x2cfe59f85ee9733)) (q (w 0x22aa5d6c3550901 0x2ede0e28a819502 0x21a5e6c4af1bfd 0x9dc59f4bd5991a) (w 0x304624484d297b3 0x4f260dc8b30299 0x10ac35c4c1d815e 0x63a623c4831873))) (q (q (w 0x22aa5d8cbb10152 0x157c5c94c758dbe 0x3286310814e9727 0x22aa651c1b303e9) (w 0x33262898ca791f6 0xe941d38349061d 0x2ac115430f9226 0x337e04785fe99b3)) (q (w 0xba412d825f059e 0x33a62f7866f0cae 0x96c12f823319bd 0x17bc337865705d2) (w 0x17fe11985fe99bf 0x1fe2688c1db0c69 0xcec5404d178d2e 0xb5c16a8c489a3f)))) (q (q (q (w 0x34b619d846c9a43 0x1e8a697cb130bd9 0x382c1554d3182a2 0x1fe430688e3029e) (w 0x19ea6a2c4b312c2 0x26d21d7c3b3075e 0x12644be4d479842 0x34be1648d2e9a93)) (q (w 0x2f8a6a5c59d122d 0x35861d283a7064e 0x327623b8c9d08f5 0xb026b3c1590efd) (w 0x317e0ec8c5f0082 0x2a9260dcc1b05d1 0x1c940d687e309ea 0x15226bbc1d903b6))) (q (q (w 0x9f441a4d9d98ea 0x209c37b89229b5f 0x36de0ac87989247 0x9826dcc9b511d5) (w 0x36e4414820913f6 0x37062f786570d2a 0x37040ae80d10ed5 0x21dc05080a30182)) (q (w 0x13ac65788729b83 0x30c405a8877001e 0x166c2418cbb09d2 0x7145c989f50a8a) (w 0xb040f182c303ce 0x28c00588710576 0x22ac36f80a50142 0x2cec43a84b31306))))) (q (q (q (q (w 0x42c3d640b590f6 0x30c442f8877141e 0x2e4c241859b08f6 0x28400582c91a5e) (w 0x21ec59d8875014a 0x1d1c0b5876a9b87 0x27d41748cbb04f6 0xaec05a82c302aa)) (q (w 0x28c43a8dc31052 0x19bc43d80a50142 0x370e25989830bde 0x374e05080a31b71) (w 0x54c155802f0c5d 0x120c23d885f0216 0x37042ca859b0bd6 0x21bc3e982790f5a))) (q (q (w 0x29405080a30182 0x18ac43d82c90a7e 0x12cc4c185ef0c1e 0x4fa6e0cdd31052) (w 0x19c40e8848305b2 0x166c2d981f50bd6 0x67c43b859511d6 0xba412f8d2902aa)) (q (w 0x28405180c11b82 0x21ec16480a50132 0x260c2f786570cde 0x37066e988290966) (w 0x37066e080d51025 0x22ec241847b10bd 0x32c469b4dd39a5e 0x2d40f38173143a)))) (q (q (q (w 0x20a415d82c103c6 0x1a54315805f1ba6 0x1dac3d6815d0bde 0x2cec6e18813019e) (w 0x304438887b1b82 0x29405080a30016 0x82447040b58be6 0x23f44b18e6483c7)) (q (w 0x193c4f448fd8412 0xf4c236464f9a52 0x17a420085aa92c7 0x1cbc38b82c91a5e) (w 0x370616285fc9677 0x370e0a58db10552 0x238c3938d9b1bb5 0x17bc30789571b86))) (q (q (w 0xd640ee855a9b87 0x2ac655884269ba7 0x925e1c0a11785 0x5ac64c4dd5818e) (w 0x376662588ea9933 0x20926edc1f511d5 0x17c5224ddf876a 0x37ae087813a9bd3)) (q (w 0x37b643d8c4310b9 0x3a4a6f8c2691449 0x30434e869502ba 0x2d2a6f9c22100be) (w 0x2d2e6f9826903f6 0x1eea4e3c9c710e5 0x37ce3da87a916f6 0x342202ec37900b9)))))) (q (q (q (q (q (w 0x30d44334d098226 0x23ac6f88b4a986b 0x37c602f86949697 0x21c26facca90f59) (w 0x30ec3a34df79d52 0x55403f89309877 0x46c08989de9c0f 0x271468c84b29c13)) (q (w 0xcc268cc7b70f66 0x76c2aa433180a2 0x385635a84d29c17 0x34da70bcb091259) (w 0x23aa713c1b7129e 0x26044754e339aee 0x1a546d988e29c87 0xc6418e85769b67))) (q (q (w 0x31240d381e49c97 0xea41b983a69c9b 0x394607c813c86e7 0x15f62cb857d05a5) (w 0x165e471872d0cb9 0x2a82396c06b074d 0x2d2c1394e5b8a3a 0xfb406a84289ccf)) (q (w 0x389c13a4e758626 0x79c1118c311ab6 0x35940548baf151e 0x35542748cc89ab7) (w 0x39fe42a885b0a5a 0x33d46898d5b0319 0x2a1473f828b0ba6 0x6dc0cf88530446)))) (q (q (q (w 0x39fe11182671c86 0x88c58a8dd90581 0x3a0e75987a89d03 0x39fc1378e331d01) (w 0x2f0c3e64e338446 0x3543e6498f931e 0x39fc62f88ea9cff 0x91c74081e71a72)) (q (w 0x38cc5468725131e 0x29b427a498f8446 0x10c02587251aaa 0x10454e4c5f83be) (w 0x317e1118c5f0582 0x2a92719ce9d11d5 0x39fe1d484f5083e 0x164c10a850b19e9))) (q (q (w 0xea473f81ab0a3e 0x2bf40f380430096 0x88c62f8e33151e 0x33c44c5421587fe) (w 0x88c54781e71c4e 0x2a124c5c247036e 0x355428f8cf11a26 0x262c02480410752)) (q (w 0x9d413781b7048e 0x85611183ff042a 0x2a1c4d2851f06c1 0x92c678858914b6) (w 0x9d44c58119036e 0x356c2e986ef05f6 0x88c1378505030e 0x1dec4fb87ba86c3))))) (q (q (q (q (w 0x19a4310814f0f56 0x139a2c4c2e90cce 0x17c2c48155161a 0x17cc377840f06c2) (w 0xb5c07c81190136 0x9dc161898b09f2 0x92c67885d30536 0x141410a81871ab6)) (q (w 0x88c13a826f036e 0x26c69a88ea8137 0x61c6ad824b19e2 0x9bc0db82150a0a) (w 0x9bc6aa822304ea 0x2f0c0c1409b8446 0x1f8c392424b923a 0x26c7228aa51aaa))) (q (q (w 0x2eba04dc98f042a 0x88c13782751316 0xd860ec88ea842b 0x1af2377c2b31a45) (w 0x9b2392c1190236 0xf7455c498b9cce 0x23aa4c7cc8d0786 0xffc12549a5989e)) (q (w 0x7a628481e88497 0x28641f48e3f09e9 0x2a161d5839487ff 0x11c2543c00b1861) (w 0xa245544471887e 0x2bf60b78bcc9553 0x2722524c9ad1491 0x2c59549ad935a)))) (q (q (q (w 0xcc60c883309393 0x18ba206c2f90819 0xbbc57b462f82f6 0x2c362de8e7c95ef) (w 0x286a595c00b18f9 0x12242ed4a1b8b7a 0x2ebe08d8ec28bb7 0xb025e6c27d0f45)) (q (w 0x24843db4c3186c2 0xca61948e5a989f 0x1e12476c55f11d9 0x120c24c847d12ca) (w 0x271c6644c5f88b6 0x165263ec87310ee 0x55c3b5458d8b1a 0x1cbc35a41579c62))) (q (q (w 0x11a61e984689993 0x1982678c56d12dd 0x281267ac155027e 0x390422e4a059992) (w 0xec0a2445d8f76 0x4fa090c1250242 0xa1441a41eb83d6 0x42c4124cc98ec6)) (q (w 0x34b2689c7a9109a 0x6b44754d2d8216 0x25e64bc88ea9aab 0x328a0dfc1bf199d) (w 0x358c0f04d5b83a2 0xfb4113859883c3 0x38c60d388ea9ac7 0xd8a72dc0410249))))))) (q (q (q (q (q (w 0x2c0384e67808a 0x39fe6fa897c80e3 0x238a314c62910d9 0x19fc68f4e81818e) (w 0x3a1642f884f10ea 0x37b642e86291bd9 0x197a749cdd712f9 0x5043384e978c1a)) (q (w 0x2f343dc4e9f82aa 0x36be6d7880a9d4f 0x3aa63d98cfb0f71 0x27a2755c40f0b75) (w 0x3ac64358eaf84fa 0x2b5251dcb091475 0x37d43224eb3972e 0x3ade4ce88ea8c8b))) (q (q (w 0x3447484eb980be 0x3aee46987149d23 0x217273fce7f0f59 0x17c46c4ebd8912) (w 0x3b0e06880ac9d83 0x26cc3c282d1106d 0x486090813e9367 0x156a75ecebd1099)) (q (w 0x154a0f4c55303d2 0x3b162738c9516a2 0x9224a6c35b1299 0x17c1cb4ec780be) (w 0x2840c385989d93 0xd6c211847b1842 0x35e2766c90907d2 0x3b3e26984d70762)))) (q (q (q (w 0xaa415380330c5d 0x844002862e9da3 0x1d6414287b8800b 0x3b5613b8ce31da7) (w 0x3b211cc31f0471 0x28c04e82af18c6 0x18146c188e4855f 0x260c4fa8495099a)) (q (w 0x2e4c25985a90b4e 0x1ebc3ce87a70f6a 0x133449281f4899b 0x9dc14a81b70f72) (w 0x7c74887bb053a 0x3224266c6710f5a 0xb942664d838586 0x4fa266c0670d3a))) (q (q (w 0x43c05781b71606 0x2143d88c8903f6 0x360c2668b03803e 0x340a266c1550ce2) (w 0x2c0c63d4d839626 0x3224005801f0322 0x166c5068d049607 0x2aac07780a51726)) (q (w 0x2bc4da8afd0f6a 0xb0c16f82af021e 0x7c3dd81910f62 0x353c62c42af9912) (w 0x347c25987ab0db6 0x320c03581c50f52 0x33f45818c4d0f6a 0x133464485f1055e))))) (q (q (q (q (w 0x33d2157c7bb02aa 0x1edc04e8d4b0906 0x1ee408786dd0576 0x13362f88c830cc2) (w 0x9ec4da86090fcd 0x7d43d188d5033e 0x182614e8925132a 0x358c4e28c830a89)) (q (w 0x322446a82c1038a 0xb5c65987b50f76 0x6a43d984b30db6 0x96c0ff82d51c1a) (w 0x1e8c13d87e712aa 0x3834304819f034e 0x2ccc2a248d58eb2 0x17c43dc8c831726))) (q (q (w 0x7143da87bb0a1a 0x265625986db03ea 0x10e421883711291 0x1b24514854519ba) (w 0x1ebc3d387b7138a 0x1d641428d630f6a 0x17c43dc4371838a 0x26543d984f506e2)) (q (w 0x1ea425986db1306 0x32240fa81fb00d6 0x58c706860911aa 0x1eec09b84c70cc2) (w 0x1a721b8c7590586 0x1eec1b88b85099a 0x19841b88cfd026e 0x1f7c05489c086e3)))) (q (q (q (w 0x27c41318267035a 0x123c4fb8c4e84c7 0x1f7c07c81190f56 0x1f9c4aa825b03fe) (w 0x27743d18ea70966 0x1ee4035819f04c6 0x17c46448a0303ea 0x98e3dd81cd0ef6)) (q (w 0x3152218cb1313e9 0xb0c1b8867104c6 0x24841e98d0484c7 0x2a0221cc48f1372) (w 0x10c4241847d066a 0x1eac37782c1038a 0xb0c3da8c830872 0x1ea42f887b90f76))) (q (q (w 0x123c2ca8c4e8873 0x1bbc62587ab0152 0xa7421c8925136a 0x17c43dc87bb0586) (w 0x133602e80828873 0x10e41e181d700d6 0x98c0cb8241049e 0x93e0aa86710ef6)) (q (w 0x75c0358a030999 0x1441af41d78786 0x1a72028c05d00b6 0x19c7338a7d19f2) (w 0x1ec404380830042 0x5b99fa 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619790),(2,34458297019150210945146923),(4,14794586003383372562438),(6,1026919682631073931),(7,1026919682631073939),(8,9799073930),(12,161635054706711),(17,136354475212833),(18,409860003831472150),(21,2535548817783202240660741470543901),(40,8634004079630208868493),(45,2509116983995712010357473360166470131886686238),(56,113259563843727),(59,16241279009),(69,309514329630138465305336471574),(75,8633639236378512916532),(77,133603213631566),(89,64383048328715367900954771),(90,123155436953696),(95,534854175943384603354314457224),(113,1117025764200210639),(121,133606435250206),(127,123157516566561),(128,1094443435035156509),(134,14955417426364607916704153666395979791),(144,544759510679549847462585991314),(145,1026944424327389391),(149,921139219441970303187357696050),(155,15033630753),(156,66800826230511226116513928),(161,981896331680506002),(166,1288047087694594070),(167,1288047087694594062),(168,1288047087694561294),(169,1288046537603203086),(171,1008892088638775327),(187,9799024675),(192,11208376458),(193,11476811914),(194,12013682826),(195,15234908298),(196,37480390031619712922959900),(197,11342594186),(198,11611029642),(199,12147900554),(206,4206317070949995151394),(209,3689592037711708176390),(210,161635054706694),(215,1040455772025569454),(216,136905641050262),(217,126456052383911),(218,126456052433063),(220,15771779210),(223,9150634526281876054182),(224,1058466322915647630),(228,163831125205002),(229,163834346430474),(235,68009715147638755156000913),(240,56221766037669437796352171),(241,517946396431958042),(242,1053944579131539622),(244,1058470170803470504),(245,66497783078335928956305556),(247,1941645),(263,1338782651207984607975840436797446),(264,4206308038458818846738),(265,11289920815357093109778),(266,1094477526070411414),(270,1121529913046163637),(276,837769598330101906),(277,1089971177462849682),(278,1089973376486105234),(279,1089973376620322962),(284,3166841946426044148030950735741811172514701338),(287,8375664084311025746090),(290,75264561540096214703726742),(292,1392782),(293,1094478076094898327),(295,467997858589057844133165801502),(306,8670996659068152176843),(312,828762947891413043),(319,73450766964291902237212876),(331,14094090329),(343,463043982811736499382873497630),(361,14020088509750865256508),(365,12685099164),(366,517972787932479526),(378,14499591248083033849922),(389,1468229558448218118),(391,69823878784447326914224270),(404,15637995687),(406,1058466323519627465),(407,1117025763998843087),(408,6383294109016499798155),(409,133606300934298),(411,50583642456090),(414,56221839824645732097507474),(417,118761350357193),(418,12175328513094859710474),(419,4549806655356813774617112663118893514687528970),(432,12550758539),(439,162184676409378),(440,6899870497074776907806),(441,113813212414094),(443,129207784546474),(449,1053962164874338334),(450,1630371791766110250),(456,1504246261309063238),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(460,85770228736031),(464,954879131560116373),(471,15052993570294656000066),(485,117112015798416),(486,123159329751184),(487,932325396946477086),(488,13892706443),(492,1522266157712302098),(493,1522279351851835410),(499,14161436810),(511,8966171582544116768918),(518,126458669998286),(521,121508719665298),(522,684613670324084766),(535,123314123386405014953541657),(536,68726658138172),(554,1612413472376422503),(555,1121521666105114777),(556,8523422703179470684310),(558,104580717454789900629934172),(563,1558296054712647754),(564,1558361475721682970),(565,1558296054712582170),(566,1558295504352788506),(567,74962366992198103599915208),(568,123709622419576),(575,986403780672307293),(587,247617327739660935304478736413),(601,416),(602,10470162465),(603,8486497689285307252936),(605,563013731606028348),(606,114856586588203341606445148),(607,29319845686869884500394006),(608,12765628834750780792858),(609,114856586921469712085499964),(610,1032512722968162813316231036954),(612,13356451574512695902282),(615,1094495670428213395),(616,1585320401323098192),(617,1585320401323098144),(618,1585320401323032608),(619,1585320401054597152),(620,1116992767172804638),(623,8929264588548772438173),(626,36574286124867380446691360),(630,194620672491619),(631,194621209395299),(632,16242262243),(634,15705358563),(635,16242229475),(636,136355885326525),(647,4427691511731091570722),(653,75264229494205337832972438),(658,1031424380426772503),(666,1621361843598311496),(669,75264635318065311360942248),(670,136355079848104),(677,8929264587446643253417),(678,30226724537062932370325538),(691,1842040973782655010),(692,1058458625931321514),(693,15906717868),(694,15906472108),(702,517286689366230118061172669833153459150879),(706,824256599820648586),(708,4929165329347438966067799850696718),(710,9003105598140916899991),(715,55617339480852335115362330),(720,8195009592078595304595242908794914),(722,8929070911221921120426),(725,13724918087124272185396),(726,7626493056676983223133020365422626),(727,11745443855),(732,1711489367120257131),(733,136355885252788),(741,1013412181545558074),(749,69820078250701754777329724),(752,14496194583),(755,124807120396443),(759,432),(762,14351864145614343323654),(763,1121523314097250473),(764,14499438098204019736582),(765,14647012050793696149510),(766,213311967100962),(767,34458075482583139919085586),(768,14942159955973048975366),(769,15089733908562725388294),(770,224856839192610),(771,37782879903088682245521440),(773,3481969),(774,3514655),(775,3547451),(776,8412728727938801459403),(779,14462490561363849658374),(781,1058470169796780186),(783,3514653),(784,3383583),(786,2547999),(787,23879015370781403396653070),(788,1053962167894270027),(789,3547423),(790,120410617364555),(791,477436539572674570),(792,3187043),(793,3187015),(794,11806758476523107713056),(795,1117027412863557817),(796,3186983),(797,129207784276138),(799,36574286156395326617550880),(800,3186987),(801,14496743495),(802,8265123242996853375006),(804,3350827),(805,3186995),(806,66499000698578620929720463),(807,37783174879837282938126358),(808,27808651527885493341773846),(809,3187027),(810,111838699131638170830815314),(811,3547447),(813,571983612963129055019895357466),(814,32989308665882),(815,129361814882669232803545114),(816,10470228001),(817,9150404784419448447030),(818,9799024707),(823,3547457),(824,15033663521),(825,2028448957264014187361744988487686),(826,3219787),(827,1630361895557636173),(828,14942313105852063088706),(829,15052993570294320398402),(830,1094495120471482569),(831,128657893728352),(832,7674606730971398152332),(834,8412728729038447321295),(835,4206317070399232958482),(836,37783211944482009621430304),(837,123159127375905),(839,136904701657289),(842,17594266599438),(843,3514703),(845,34458075586179676921987090),(846,9799024670),(851,37782916774058281973399612),(852,1292583126337929242),(854,3514715),(855,2515266406971510306941989988876316),(857,126453636218982),(860,53332488683552),(861,4612122917624390877215),(862,133050705985650),(864,85771705991196),(867,940939013525403965817992208413),(868,563016481593032760),(869,7969822202790015107225),(870,1058459725644046478),(871,936862535503716491),(872,972892980448223384),(874,450391852064268298),(875,299616854830487293131156373538),(876,13651153631026661179442),(877,3416427),(878,1094478076094832797),(879,3481963),(880,927844338112880718),(882,118760544854169),(883,136349240868984),(885,128657893703713),(886,1090000867430719627),(887,986392234793754779),(888,133605361385622),(889,37782879880570134352855066),(890,916150590995370662466572673106),(891,119857237147681),(892,3449203),(895,297140974714950986839901093940),(897,128652659474538),(899,981897974974726225),(900,1585320401054597151),(901,986403780672577675),(902,4612167954171158978619),(903,347),(904,114856586921469712085499963),(905,563016481660305512),(906,7969714102104837218440),(908,74962366992199753001402566),(909,1585320401323024416),(910,136901480038553),(911,1032515439619671655611281924127),(913,10551803340134145040406),(914,1089991518897528946),(915,30790016974870),(916,53332488609824),(917,1026919683100868776),(918,936862535235526801),(919,413),(920,127558852821199),(924,66527366414392),(925,270246216292581401),(933,123709286916303),(942,83572682735640),(959,1441184320109936669),(975,1058470171944280203),(976,118757658902675),(990,1117027413668823244),(991,34714767393885933318021884050347961804440849514530),(993,100065357152310),(995,66528238829624),(996,299613227610234533880162320418),(998,113259496685646),(1000,119856566452314),(1002,103915862720668),(1004,13356005718149586182223),(1005,123160135155913),(1007,842272098311438490),(1009,116009685147786),(1011,420),(1013,133605831188693),(1015,98967590600828),(1017,113256207884318),(1019,111612175433867),(1020,428),(1021,1062978718233125003),(1022,846779546565206170),(1023,1711489362825216060),(1024,127008090218634),(1025,127007485812883),(1027,927841585306673206),(1028,123708346933398),(1106,133605361385670),(1107,1504253408134668358),(1108,1504255607157899334),(1109,424),(1110,827043686533867342118183862342),(1111,125359158403281),(1112,3383655),(1113,2629919),(1114,100957333674368742474727496),(1115,53332488683599),(1116,1117019166458323040),(1117,10551947470165694996502),(1118,1117026313418997970),(1119,1058460275534569670),(1120,932357836364963985),(1121,102816283074587),(1122,3449209),(1123,4464634531777025081376),(1124,4464634540573118103584),(1125,563003285641297949),(1126,8080606234080112173199),(1127,8264979067335235330075),(1128,1094503917638443206),(1129,125358889861273),(1131,8486484160886587252763),(1132,10551974489564368805902),(1133,29319698112917294823981078),(1134,8296332496021207130562548075782162),(1135,409845160357371918),(1136,32438948806682),(1137,17594266632214),(1138,66527433523256),(1139,123159932780577),(1140,73752592536779443454320793),(1141,174),(1142,37782879903082083833348125),(1143,133605159518355),(1144,53332220182560),(1145,68723436568618),(1146,1094478076094898333),(1147,3383611),(1148,68726658236496),(1149,3481959),(1150,37783174879836731571675161),(1151,66528238952536),(1152,1058466873409683663),(1153,1117019716349272262),(1154,11745214503),(1155,614091408131751984783917998280),(1156,133605428519114),(1157,1040456872140914830),(1158,8412692695292820635790),(1159,133605831123122),(1160,63779392733266),(1161,1026937277300465809),(1162,1094475876802961555),(1163,68727262249052),(1164,128649974784033),(1165,1094477526137757846),(1166,1094478076094898346),(1167,126450683093025),(1168,563016481593065532),(1169,11806898094157930905656),(1171,828762948696744083),(1172,101167352135703),(1173,108205613165563492789141574),(1174,10551947470165694996494),(1175,8412701699742960402574),(1176,15033565217),(1177,133603213598858),(1178,136351656902713),(1179,1396182408629731366),(1180,1035948324644380819),(1181,14295441555),(1182,14020088512500382261301),(1183,14027399318),(1184,129758144094347),(1185,12765709902292852490266),(1186,9150125523854927757336),(1187,2629947),(1189,1044962122311065775),(1190,1094503916765421707),(1191,102816753819802),(1192,3514721),(1193,3481935),(1194,3449143),(1195,30225580726326077035724806),(1196,8966135548799832473746),(1197,73448811145479500027363354),(1198,3383643),(1199,2892123),(1200,3416379),(1201,1558361475654434842),(1202,86322065391674),(1203,1094503367748239538),(1204,9799024764),(1205,123155101335648),(1206,102264380407866),(1207,8707921672962785788108),(1208,30226244885683271100694562),(1209,990912328303599755),(1210,127007553347786),(1211,68726658187306),(1212,15503646890),(1213,8634058125027579117706),(1214,53332488618016),(1215,96218878451851),(1216,1040432131183337622),(1217,3416445),(1218,1117015865104793657),(1219,262466865186225991416331452422),(1220,14315123807345938333762),(1221,102816686727334),(1222,16309330098),(1223,579424855459301748013618790545),(1224,120411019985043),(1225,100615381467274),(1227,1062978718233223343),(1228,52895743753705376832700438),(1229,1094504467595583658),(1230,127005875363982),(1231,3383631),(1232,1508759207657734176),(1233,3416411),(1234,12617998509),(1235,114363102470286),(1236,108203104070562660382826534),(1237,8377249258017691340607188365959247),(1238,990912328639283339),(1239,1044962120432017583),(1240,1040432130981970062),(1241,12483526717),(1242,1058448728716075162),(1243,128653330300989),(1244,37782879880570134554337340),(1245,1612355193964904486),(1246,1116992773347049504),(1247,1094495119531794579),(1248,126457931743382),(1249,1053905541636317214),(1251,8634112177563386011744),(1252,8634062628076712550547),(1253,3579064710502537543712),(1254,11806479223651947511833),(1255,8265123215508995563547),(1256,102258473967645),(1257,102816082436235),(1258,113812004266123),(1259,118761551487123),(1260,563003285842886688),(1261,1022430378534166695),(1262,842274297670213779),(1263,123159933321309),(1264,129206173802669),(1265,15906513068),(1266,123159598211216),(1267,3383659),(1268,1441220604195176480),(1269,1058469622188753101),(1270,770203506942501000),(1271,3383667),(1272,136351858475181),(1273,113811198697502),(1274,1711436585058926652),(1275,1032515441575152628214060523546),(1276,123157785034785),(1277,319503),(1278,1873550777474736160),(1279,436899196801646618),(1280,32989308600346),(1281,102816082665614),(1282,9150512885652569948192),(1283,74962366987671961165291689),(1284,1026942225773822109),(1285,13872496542212319518776),(1286,136347294523422),(1287,517946946456313882),(1288,3416435),(1289,8412728727938398822607),(1290,1612380482732572742),(1291,1117021357562339383),(1292,133605831172274),(1293,1089997561781747768),(1294,100617059377294),(1295,1094493470600011923),(1296,1711436585663029340),(1297,1630371791766306890),(1298,11745411211),(1299,129207784677578),(1301,1117005969499996217),(1302,68727262240860),(1303,133605831172277),(1304,1121523865061097589),(1305,1711436585663037499),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1309,8043618171432110120982),(1310,8966135553747634798738),(1311,8929066404873044705419),(1312,96218408665131),(1313,129204361478283),(1314,129205167054990),(1315,1040432681274695830),(1316,1053963273782313099),(1317,13651108582383788974135),(1318,120410080764051),(1319,1121523315976560841),(1320,96217066487946),(1321,16443449524),(1322,936862533691752587),(1323,120960977428627),(1324,65288783381671362860073107),(1325,103915594293390),(1326,11585073225236054728730),(1327,563003285641101341),(1328,53332220174368),(1329,118761148981398),(1330,123708951306390),(1331,1117027410178801816),(1332,133605361270938),(1333,3449191),(1334,127007486197902),(1335,1026944424931451097),(1336,1026942225169875094),(1337,1026942225169916054),(1338,544988887131815968),(1339,125359426838732),(1340,69521647356570215791575240),(1341,1026942225236975816),(1342,1026944424931451080),(1343,1360014),(1345,1292583676697788442),(1346,1504317179809021966),(1347,134156727279763),(1348,4543799548086983461980589080707103),(1349,1053962173465305238),(1350,1094477526070509718),(1351,1094477526070542490),(1352,2535600817310735779875735797661730),(1353,8634058125577939419334),(1354,1040451924406165709),(1355,1094498968963555482),(1356,1058466322915647686),(1357,14094508182),(1358,11409866894),(1359,11409686670),(1360,128108541313191),(1361,120410617782426),(1362,1094498968359362743),(1363,133056142303399),(1364,100617461899411),(1365,1026944424662892697),(1366,66496823744058005491163275),(1367,96722994631040267217993760),(1368,12323397901226233946126),(1369,481935743771099215),(1370,563003285842837578),(1371,1099011915513651410),(1372,8634067138824709456076),(1373,1441220603993653277),(1374,15503655095),(1375,134702725243050),(1376,1441278886632980512),(1377,68916557171886655438127242),(1378,62871522074282909435568268),(1379,8929264564356160307254),(1380,1878069771875614780),(1381,114363102093451),(1382,8560329705972183711912),(1383,101167352160403),(1384,8929061901822569136274),(1385,116010826260627),(1386,222108060123170),(1387,12986944727088460570656),(1388,1099011914909311159),(1389,1441216206215749664),(1390,990912328638898323),(1391,1094503914618118315),(1392,1657384043413250121),(1393,1089956880120168509),(1394,1035946675645563080),(1395,134156727762995),(1396,10551803340134145040398),(1397,104576695564619044209549341),(1398,1012654900665982928595003195398),(1399,68916852234211894783967389),(1400,102815746965565),(1401,1094477525197996179),(1402,1612355193965133894),(1403,2028471242300489109506482273075206),(1404,1657384043480358991),(1405,61057026490673648194666635),(1406,8301958157414907936913),(1407,12987052816778052313120),(1408,123313975794438577060413468),(1410,4624936607492623158634518515122312),(1411,1121523315976364201),(1412,287),(1413,17044175241230),(1414,991329),(1415,62871780292669494613074056),(1416,1585320401054588960),(1418,842273747041968275),(1419,1094503917571096746),(1420,68723436503066),(1421,8744747595017273712788),(1422,1121529913046130869),(1423,1013430876397371545),(1424,1008925625757204537),(1425,65289816507440175504367752),(1426,4462667441650463633521819805425804),(1427,1089998118048170185),(1428,70730241049186287272222858),(1429,133605361049739),(1430,1121529911972389045),(1431,1612413468148555846),(1432,37782953631507185939152930),(1434,6899906540717217079435),(1435,127008090243279),(1436,1666456668710273139),(1437,112434713450673575331061812),(1438,136904500256972),(1439,4026990624),(1440,842274297670189194),(1441,14020088505352482938909),(1442,1121529911972405426),(1443,14020088499304430796829),(1444,114852565067372739238002739),(1445,102816619585687),(1446,1094503917571113162),(1447,1040455772025577647),(1448,995415378242396298),(1449,309521583849251543470790049826),(1450,24181431311140196295327758),(1451,8412526041763293757582),(1452,1657393389530579024),(1453,123615100291544634567647238),(1454,8080610766818475344011),(1455,127558852821175),(1456,1292566082363932698),(1457,96722330548270654896406560),(1458,8412701696994047139994),(1459,8707921672962785812686),(1460,1441205211099496473),(1461,371),(1462,1089990971088339142),(1463,111838108835827811588194388),(1464,1585388571379499040),(1465,74962366992199753001500882),(1466,1094504467595583690),(1467,1441220608355901472),(1468,63228495937586),(1469,13577366647034503503951),(1470,136355885252797),(1471,517946396499173398),(1472,14020966716625668972576),(1473,8929066404872709161106),(1474,846779546028187787),(1475,102816619479187),(1476,118760544583763),(1477,101167351947411),(1478,127558852821063),(1479,777500098112323837167787278395),(1480,114861825377949682839814200),(1481,68727262240828),(1482,7707625170971151912696707281289250),(1483,122407096840658888262115334),(1484,63779392602162),(1485,65288746528717261354746001),(1486,1657393389329047629),(1487,1026944424931295389),(1488,8966176069101918019757),(1489,1094498968963309715),(1490,977397129965658290),(1491,118761350127754),(1492,130306826453197),(1493,14094483479),(1494,1058466323049865370),(1495,986391134678147211),(1496,9187573026233292906634),(1497,1914154643182379078),(1498,1058466323519676623),(1499,94015492808778),(1500,127008761307302),(1501,1058459725174284427),(1502,113809252556943),(1503,921139219441970303187357958226),(1504,1612398074918617126),(1505,103366643605651),(1506,1089990971088298185),(1507,1121530463204868153),(1508,1121523865060548665),(1509,114363102224523),(1510,100063678767134),(1511,1040445877025063113),(1512,1441184319908610073),(1513,1058459725644292241),(1514,68917073707718123921178760),(1515,247617327407619545277181362210),(1516,12415631392),(1517,102816485294234),(1518,4206308040108220506130),(1519,114363101986891),(1520,9150404814659709632569),(1521,1026942225639629000),(1522,118760544723082),(1523,36272091640017462015500322),(1524,113811668459574),(1525,517249969341432039186687935647780430217282),(1526,8966176086144348250251),(1527,1058460275534078091),(1528,133605159788691),(1529,1121529913046376658),(1530,136905506963669),(1531,133605831155925),(1532,1013424829016490038),(1533,1094503917571219669),(1534,932356186829086859),(1535,124807925784691),(1536,120960977551507),(1537,1044962122311000233),(1538,1040455772629549230),(1539,71032730812578761746538634),(1540,1094478076094660755),(1541,8117414157133615882380),(1542,113811198886033),(1543,73450582456301174027010102),(1544,12987070831177367224352),(1545,127005338452137),(1546,103366643761299),(1547,7674777879852000403510),(1548,10551947455322220896270),(1549,2213861508018545573910),(1550,66496823744058005826723980),(1551,11437499272096421175334),(1552,12013723786),(1553,15369625702),(1554,1026940026213752974),(1555,127558852665510),(1556,1058470169796755610),(1557,10067058759),(1558,13872514559911175979064),(1559,127008090169494),(1560,102816283836555),(1561,11585118260682304167978),(1562,916146359274931756155043266610),(1563,114910240571529),(1564,119303521927200),(1565,123159127916625),(1566,1008892086827352125),(1567,1058469622188712090),(1568,134156727894235),(1569,1504255607157899278),(1570,2435231450148756340742),(1571,121510598287392),(1572,1026919682832433320),(1574,103366643802282),(1576,114363102257291),(1577,133055739748507),(1578,98967590600734),(1579,9150679559526484951190),(1580,986399381686542483),(1581,1094503917571063974),(1582,1094503917638443174),(1583,66196141946244982651985978),(1584,1099011912359174291),(1585,101716571013289),(1586,127008760971335),(1587,842269349196808334),(1588,119857237205085),(1589,9150566928848098377817),(1590,12322906976431257542726),(1591,1094501167113879699),(1592,8634062630277010899082),(1593,8412728721340858810515),(1594,363),(1595,940907577912458740395236229180),(1596,8486321992267675230262),(1598,73148646198862627717513254),(1599,101716571005070),(1600,121510666248348),(1601,128651249950750),(1602,972892980448002194),(1603,102816082649234),(1604,102816082444433),(1605,788210208870621214),(1606,1026944424327389329),(1607,990912328102027403),(1608,1058466873409249419),(1609,129208119345182),(1610,129758144512139),(1611,1053944579802652841),(1612,65289410557456870878118033),(1613,481935193277063182),(1614,8117553796211801292946),(1615,1896078671618916402),(1616,1860004240370647054),(1617,1035927981598785704),(1618,990912328639144093),(1619,359),(1620,119853277749278),(1621,1094503917571219657),(1622,8597209658031483486350),(1623,1121523315976298665),(1624,102816485187731),(1626,74961924229792541808378024),(1627,614089292400864661346956189867),(1628,846779546028163223),(1629,1008921775722152029),(1630,109412682432649),(1631,28723388447),(1632,23576488605835282509545478),(1633,1117026313418735794),(1634,13208386729564038815782),(1635,8670996655768945770638),(1636,1116994972370288697),(1637,129207985979598),(1638,8929260079450311278738),(1639,1117019716348870822),(1640,136354877898857),(1641,1058472370967634059),(1642,1117025763930816617),(1643,1117021365884239977),(1644,1089987120515678387),(1645,1116991675178483832),(1646,13355924648408021327914),(1647,282280554242631612774928891936),(1648,981870491076845706),(1649,101167352135833),(1650,100615447625752),(1651,9150679559526753444023),(1652,2535583481010701434606181339643936),(1653,1026944424931434653),(1654,136355684065397),(1655,9150675030637351862389),(1656,8670987648019868516524),(1657,8412557571359201657000),(1659,9150566931049000927325),(1661,1693419988130259000),(1662,129205234262191),(1663,1012654900665982928595003260938),(1664,990912328102273181),(1665,1711436585058926621),(1667,1058466323049701515),(1668,68915671624569631903293579),(1669,6899906541816393212043),(1670,136351723962506),(1671,85222285762590),(1672,11806974655902626807840),(1673,981897980947316763),(1674,127005875363979),(1675,335),(1676,8929278100439849910302),(1677,101167352135827),(1678,1040432681274720431),(1679,486447589735653418),(1680,8412566580757211185309),(1681,986391134476779675),(1682,133606165790750),(1683,127001244287006),(1684,11437499272096421175318),(1685,133605361016971),(1686,104576031409769848825667615),(1687,68726725247035),(1688,10552357294983006568462),(1689,1053941280395296874),(1690,846779546028318867),(1691,1026919682631098536),(1692,927840490828922958),(1693,828762948898177171),(1694,981870484633411611),(1695,8265123242997524987979),(1696,1008905284121591904),(1697,98967590600848),(1698,16616688734915927710245041187701604370),(1699,8670811983991410974858),(1700,563003285104230429),(1701,563016481593196636),(1702,1035926881885814886),(1704,1094500068474699926),(1705,133605361328329),(1706,15503646887),(1707,1441184869798633497),(1708,11585897409256698110002),(1709,8671005642625088069800),(1710,10551974491763392094230),(1711,94018513068170),(1712,8412710712440176369806),(1713,133605830910099),(1714,1099011913835569335),(1715,1441184320109928477),(1716,14496981139),(1717,8744693534779314937998),(1718,1950125162796302374),(1719,122408351372412926619615298),(1720,109415461452999943147847787),(1721,109415461452999943349174379),(1722,1094498968963342483),(1723,73449143452635238231269527),(1724,123315045737123898500644930),(1725,129207784276011),(1726,134156727787698),(1727,6863017558368784269427),(1728,539779337260333621221463228444),(1729,68726658138141),(1730,127005942538415),(1731,1117019716348993711),(1732,1094495670428459155),(1733,1657384043480326221),(1734,129207784300683),(1735,1914089222441812010),(1736,113811198918795),(1737,129206509232267),(1738,1058466873409659027),(1739,309521583849215517422550155298),(1740,11584825526706189361181),(1741,117570471193471488694116358),(1742,58830449360938),(1743,7342514559495806952420484590157858),(1744,53330340937759),(1745,13208337187768711716937),(1746,1711436585663012924),(1747,15053083660431359901748),(1748,1932097572630552608),(1749,11745411087),(1750,93698208146234721914257463),(1751,1116994974383554617),(1752,117570471175457090184601610),(1753,963141229284199191599240175638),(1754,108211921663782136115421222),(1755,1116978477548183583),(1756,129205167079578),(1757,297135835857880420980431011864),(1758,777460802746696892727100358698),(1759,1012729857055509386751004598306),(1760,1747451635095265314),(1761,16616688732438838041762871605100363782),(1762,931039112868096016611281748041),(1763,8929061902373466005673),(1764,1089956879851757596),(1765,1441218405239021600),(1766,1116992773615460380),(1767,1117012562409168989),(1768,6973711533059362496566),(1769,1058470171138973835),(1770,3357573164031870754841),(1771,119856431898717),(1772,11409776786),(1773,1392806),(1774,8670811983992618975386),(1775,927843784329928762),(1776,15369650290),(1777,136351656837177),(1778,101167351873674),(1779,104576695564622343550132250),(1780,129205167054863),(1781,56826413324833400558870668),(1782,100953940022974209281982478),(1783,100617260572729),(1784,78617229123606),(1785,13577857593819712462878),(1786,123159932805150),(1787,15369764897),(1788,309515236545922659105995464738),(1789,6715051742027816812576),(1790,6863008500583537827867),(1791,66498483964537087903039633),(1792,66196547657538609962229900),(1793,1008909131405549664),(1794,62870046285209169762017416),(1795,1008884391252918305),(1796,1008909131271200861),(1797,1062978719843836079),(1798,851283145185796126),(1799,1053955570891857998),(1800,65289853400915678606860424),(1801,810742502202245148),(1802,1855536378965327904),(1803,409860003831472142),(1804,1053962166686457949),(1805,7969817691493806317718),(1806,986403777450582091),(1807,12765628834200420605963),(1808,113648177682804466787369016),(1809,113648177664765879021682744),(1810,10552519497143533436942),(1811,68915671633577930871070874),(1812,1058466322579792018),(1813,65893172346843405939556384),(1814,10201341985),(1815,981883686357368922),(1816,12282306727),(1817,1269899),(1818,927827291655610446),(1819,128656685768782),(1820,14020579451587936239676),(1821,986403780672282771),(1822,66800715464475091397607563),(1823,1040456322586566806),(1824,981886981669904411),(1825,127005875388566),(1826,124806851911818),(1827,127008090218646),(1828,8043618171433854951451),(1829,202317387866183),(1830,70730573000523566361731244),(1831,1058470170803191946),(1832,8117288054694178029595),(1833,1067482319471222954),(1834,102816619585674),(1835,9150625516330956480680),(1836,684613671666475032),(1837,981886983751221391),(1838,788223404419457163),(1839,109411771653780155100643355),(1840,129204361732238),(1841,601709891971126391396179230920),(1842,11585118260681968443421),(1844,1612380483940573254),(1845,119857236893723),(1846,102816686727315),(1847,936862535235289233),(1848,133603012305043),(1849,129204361502859),(1850,1094501716937072787),(1851,120411020255379),(1852,103914319003786),(1853,101711335620639),(1854,2031713),(1855,1008926168667389982),(1856,247715573772009497),(1857,113259898847265),(1858,8634085152673193787434),(1859,9150679538086007947402),(1860,1058470171944542355),(1861,8929174493463661822102),(1862,120410617757789),(1863,842258351797813276),(1865,981863890114183200),(1866,80273610645537),(1867,86747179741253554395152410),(1868,102814739865633),(1869,62871558931738411075223692),(1870,11745321099),(1871,8265132240304329556001),(1872,203417369329699),(1873,133605830647955),(1874,104580717400684026562592794),(1875,136351656124446),(1876,13873068562588792979486),(1877,136355885293748),(1878,8966144560946687983763),(1879,11806479223651947700256),(1880,792356586586802898517040226336),(1881,247615513354676711397611757574),(1882,1013429227063132302),(1883,15503646862),(1884,15503646735),(1885,68916298710278198766231688),(1886,981897974974750798),(1887,1445688469694595114),(1888,10552181678238582693913),(1889,7748434236364347834515),(1890,4787230566592869173743951543910560),(1891,1392655),(1892,1504280895925338182),(1893,8966144564246968131734),(1894,1094503916833038552),(1895,8276094665860160089353458796740640),(1896,94904587999884968685109298),(1897,136349642858526),(1898,1116993324847669278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c1e289d306bd 0x14667e81d700a2 0x1ed4168848f0861 0x16e3dd8cfd0f56) (w 0x14402d8c591911 0xdc4338877b049e 0x64c157405182aa 0x146028805b86e2)) (q (w 0x1a7202ec21b0d39 0x2e1402e82bb021e 0x176028805b1c1a 0x17462a8d350d39) (w 0x14402d8e0d170a 0x1760578dea80b7 0x259a0ebc0a3045d 0x8be11283ed1cea))) (q (q (w 0x360a127c9f311d5 0x2e7c3bd87bb0906 0x2482131cd250f62 0x1eec3bd82af85a2) (w 0x98c3db43718f72 0x2e7c24185f106e2 0x360c3da42638f62 0x1eec5cf877b0906)) (q (w 0x14447543718f62 0x10e670588ea80a3 0x340c2f687b50aba 0x1b1c3d284f705a2) (w 0x1c5c3db87f90d5a 0x120c2f7860f0e5e 0x1dec3dd8a7d0f56 0x133613187b1173e)))) (q (q (q (w 0x2bd4181824f074d 0x17c43dc846f09d2 0x98c3d98a7d0002 0x13343d888ab11f6) (w 0x23aa131c4dd06e2 0x5643c843719a22 0x1c3c260446f8f62 0x1b1e19d83928c13)) (q (w 0x392246ac04516a1 0x2a0c0a649259a7a 0x165e13b85969293 0x4f24b3c045070d) (w 0x265611680a7013a 0x23aa4e2cdfd1021 0x23fc3c949f383b6 0x348c4754a298f32))) (q (q (w 0xe9c02288009503 0x29a40004a8392ea 0x2c4e14287569607 0xd9e1b3836d0a85) (w 0xdb611280a11301 0x108a599c4f31d45 0x2e9a5a8c3df0886 0x2e9e1ef890f17ee)) (q (w 0x2fde41884eb105d 0xc02625cc791035 0x26d2196cbb5065a 0xc243394c4f9266) (w 0xf5c1ea8cdd0066 0x13041cb83670632 0xcec3638ab309d6 0x1ab445586df12a6))))) (q (q (q (q (w 0xd645fe43d78ff2 0x14842ea89028ce7 0x2fec65583008bab 0xf945048adc8d8f) (w 0x3166126814097f7 0x31e6005804f017a 0x132263dc10b08d9 0x3aa2264c875138e)) (q (w 0x5743dc4c89941a 0x22cc45d4cab8eee 0x26c447548b393d2 0x33d65fe88ea9967) (w 0x23aa67ccdd311d5 0xd643fd4d059b26 0x2940508bac8ff7 0x344bf88ea9a4b))) (q (q (w 0xf14180893b1326 0xa2425a8b9b078e 0x11240aa80d30d96 0x34f623786610ce2) (w 0x2ac3ef8925066d 0x101c2418c5307e2 0x108c365828907a6 0x139c0698a7d0dee)) (q (w 0x19842248d3d08de 0x264a365c67102aa 0x2fc400083a500d2 0x12d453e8a7b0d96) (w 0x34c21184e708de 0x55433084491a7a 0x24e405f46cb8ce2 0xc341958c810622)))) (q (q (q (w 0x139c21184070d96 0x34f406988090892 0x2fe330867102aa 0x1b02365c06b11d5) (w 0x2f2c0264a7b82b2 0x1a4565834d00a6 0x39c42ec8bf0809b 0xb0c4d289b280a7)) (q (w 0x25fc39a49a585d2 0x23ac0d38b4119e6 0x69e4c587911696 0x2b2c3c44c539862) (w 0x12fc6a7c3ab076a 0x3e474c8e8f1c12 0x3042f8878d18a6 0x1b020d3c1a704de))) (q (q (w 0x34ba0d3c1a71cda 0x1e34629c97d0ae6 0x360e3c2879b0be2 0x17c465d8671034e) (w 0x23aa5c5cb8b15a6 0x37ae39a8dd380ce 0x13ac4bb4dfd8492 0x13d458e87971c1b)) (q (w 0x3afa724c7950f26 0x392468e8ac103fe 0x28744bf81dd001a 0x37ac4d9879b0f22) (w 0x69c3c285f10ce2 0x1cd46fe88eb038a 0x12ca0d3cb8b0d82 0x249450787970e3e)))))) (q (q (q (q (q (w 0x1e0c2f8878d0f16 0x1e6c164829d034e 0x34422786f08e3f 0x69c3c1873b0eae) (w 0x1cee38f879b0592 0x1cec07c8cbb18a5 0x1e6c2f8878d07de 0x1ac4cc473b8e3e)) (q (w 0x9e42fe8db30f12 0x1e1c3be878f0c9e 0x1e5c104879b0592 0x26424bfc1a70f06) (w 0x3040638757089e 0x69c3c1873b12fe 0x1b0438f873511d6 0x69e2f886710ef6))) (q (q (w 0x31a238fc3230a1d 0x1e3439dc48314ae 0x19c43c6897d0be2 0x25fe0d387850be2) (w 0x26463cd82c30861 0x157c4c88bb71829 0xe9419a8ddd0f2a 0x1cd43cd806b18ce)) (q (w 0x1e241d588eb0e76 0x25fc2f8878d076a 0x11aa39dc1a70f0a 0xe9419a87f90d5a) (w 0xed439a878900d6 0x1e3447586bb0756 0x1e2c4ef879b0be2 0x19c439d80f90232)))) (q (q (q (w 0x69c3c285f10ef6 0x2bc44fa41a78d82 0x1cbc69787170f0a 0x1aee4ef879b0abe) (w 0x1a43ca83a506ae 0x1cd45f78acb1796 0x1cee0d385f10756 0xd641ab86bb0f29)) (q (w 0x69c2f880490096 0x25fe2f886708d77 0x25f4241847d18d1 0x1e3435d8e3312fe) (w 0x1aee39d81a70be2 0x92239dc67112f9 0x69c4c8c04b008a 0x31a4719847c9333))) (q (q (w 0x26642f8878d0906 0x1e241da873b034e 0x69e2f8878d0d76 0x1aee2f88d4f0f19) (w 0x23ac3c289d30e69 0x69c13b879b13d2 0xeac36787348e77 0x254438d84d50f12)) (q (w 0x1e344bf873b0cda 0x3a043ab46cf8be2 0xa2c14980f90f06 0x1e52149c1a7129e) (w 0xb0c4f0898313ea 0x1e6c4d28d350cd2 0x17c433881a704ee 0x37c2367c6cf0d82))))) (q (q (q (q (w 0x1e0c3ab81fb018e 0x384c1478295036e 0x1dec33882930d9e 0x360c47581a70be2) (w 0x1b020dbc5f10ce2 0x17c43c68c691802 0x1e5a149c1b70906 0x10bc0668a5d1212)) (q (w 0x23c00486030c32 0x53415487090026 0x188447b8951029e 0x1e1439d86670cda) (w 0x46c35d877b1366 0x1e1c3be878f0052 0x11f407c879b092a 0x120c2f8878d18d2))) (q (q (w 0x26149897f036e 0x4643c5870f1285 0xcd43cd85f10f1a 0x2402486c10012) (w 0x384c02f8c7e819b 0x18ac4d2814f11d6 0x6de0d382770cde 0x319c333805f1941)) (q (w 0x7141c24293934a 0xb7c6ee82bd0f2a 0xcd413b879b0526 0x253c0db86e30012) (w 0x23ac3bd81a7019a 0xb7c63388ea819b 0x240258045057a 0x25fc06680f9129e)))) (q (q (q (w 0x35a43604009834e 0x3e44a787df0bb2 0x240d3897f019a 0x33654388ee8013) (w 0x244d98bd9034d 0x255a004c5f10ce2 0x67c49b825f0196 0x274c51287850ef6)) (q (w 0x17bc32b88eb0e6a 0x1e1c3c787831b9a 0x69e01480090f32 0x157c2bb838b0a8d) (w 0x1e5429689bb038a 0x19c73987930492 0x289439a819f035a 0x1cbc37480090f32))) (q (q (w 0x22ac47d84b30db6 0x69e47581a70f36 0x29fa0dbc9d511d5 0x1e4c45588fb1cd2) (w 0xea418180090f32 0x1e2453681a70f12 0x69e4c88deb034e 0x2cfc35c85c30975)) (q (w 0x1f1c2158d688527 0xfb42c885990b36 0x89400487991b9a 0x69c36083ed0b32) (w 0x6fe0df85228717 0x31122e1c06b0f11 0x97c3bd80cb12ae 0x1e0c6e68089126e))))))) (q (q (q (q (q (q (w 0x67c3c081ad0d82 0x1e643c3878f1bb6 0x17660e281a70012 0x2c4c6e689150d81) (w 0x25542ec461984ee 0x151451180370fce 0x13d42af88ab0dbe 0x17661c584e90a7e)) (q (w 0x1e0439a83af0b85 0x1e3c2bb8a7f0c0a 0x1e6429687870efa 0xc6c2d48b310012) (w 0x1df439c8cfb07fa 0x1ba400487990f0e 0x67c30c872f0e0a 0x1f9c5358af50a26))) (q (q (w 0x1e5427987930a5a 0x69c00487990bb2 0xe2e3cd838b09d2 0x1b022e1c9b3167d) (w 0xaec4d945d981a2 0x2a459f86198586 0x346c06a82770846 0x2f0c3d0466d9ad2)) (q (w 0x170c59f82c30c32 0x1b046b4866d1b9a 0x18662158009034e 0x2d4c3c18def0b91) (w 0x7fc104820507f6 0x26cc36c89210bd2 0x108c1e9879b1b92 0x69c3c3877d0bb2)))) (q (q (q (w 0x1cbc38b87050856 0x243cc87e70df2 0x19841c587970f0a 0x198430c466d8c32) (w 0x3c40f38e268d77 0x2a404f82c10576 0x1e4c29585230d82 0x2fc6e68cfb0b92)) (q (w 0x24440ff84e90ef6 0x176421183d30db2 0x55421581a70f22 0x1cbc3828dc90c32) (w 0x1e5c3cd87e70df2 0x1aec00487990716 0x253c07840bf8cda 0x1766054809f0fbe))) (q (q (w 0x176405680b10fbd 0xa0c2e287be8163 0x1e5c364879a8b8b 0x2fc00487990716) (w 0x291c6e48a288c33 0x2c4c6e686c1019e 0x243cc861904ee 0x1e0405f838b034e)) (q (w 0x2fe11885a08013 0x1eea0d3ce530aa9 0x13e415e438b91f2 0xfa423d89591882) (w 0x16862e88ab689f3 0x2b9230cc3730601 0x19b617c844107be 0x1aee35a899f0721))))) (q (q (q (q (w 0x1862360c0c71175 0x119a30cc3131846 0x16342ee46cf92be 0x1b8e1f48c9c8b1b) (w 0x5ec0bf8cdd0fc1 0x1cee3808b3a8e6b 0x151447986050af6 0x22ac36f855f1866)) (q (w 0xb245c985ef0c1e 0x1cee302873a8af7 0x27a432e814704b9 0x195c33782790402) (w 0x127a0a3c2c90bde 0x29741dc8e650216 0x1cec358867b0412 0xb242f7860f0c0a))) (q (q (w 0x8060a38d2f06d6 0x15041c8832f10b5 0xf6224fc5790d2e 0x161c511845f012a) (w 0xc742978895093e 0x1fe444488490cf6 0x12cc50888ab0dbe 0x34bc1648b930802)) (q (w 0x25634f88350abe 0xbcc33b84eb0a1d 0x22ac36f8575012a 0x157c39d86051a5e) (w 0x25644487e9106a 0x25447c82010f71 0x15e41048a5d09e2 0x21243f4857b0e76)))) (q (q (q (w 0x10042f7860f1112 0x157c69782c91726 0x1ee204ac8351136 0x25641a8095028e) (w 0x15120a3ce7d10f1 0x18fa100c17b02fe 0xbce2b885731b2e 0x67c13e89e919d1)) (q (w 0x20144a58523103a 0x1f9447c852b19aa 0x227c29f84f1110a 0x216218ec5ef0cde) (w 0x1c4c6b985a7075e 0x15d430288050ea2 0x157c44288470fca 0x22ac36f845f8756))) (q (q (w 0x1dc2f8889f16ee 0x127e45085ef0cde 0x15060ed81a719f9 0x564522805f11bd) (w 0x179c3cb88690f6e 0xec433d457b8e4a 0x10bc35c88f1090a 0x18fe3fc895115ae)) (q (w 0x414471809108d9 0x2c92392c7f90d5a 0x26841c9478182d6 0x120423d83350906) (w 0x1ad45b884768f17 0x53c5aa8621066a 0x8e23c5c78b01f2 0x297c6a48b3f0c3e)))))) (q (q (q (q (q (w 0x16b23c6c4990ff2 0xb1444287e505c2 0x16b467e88328b5b 0x16b616188050a5a) (w 0x31c47182a104b9 0x2e0a3c7c5ef0cae 0x76400589b5166a 0x2844da47bf900a)) (q (w 0x237e40286bd1842 0x15ec51a47bf8f7e 0x15ee40288df0f7e 0x1dc07c88e30f6d) (w 0x39743a847bf8182 0x76451f82c104d2 0x2cfa0ecc7bf100a 0x308416047bf84f6))) (q (q (w 0x237e0ec86bd0142 0x22842af8e5f13e9 0x1b7c39787170586 0x27d445048ef9156) (w 0x23bc434847b0906 0x183438b87b7029a 0x30403b87f90e5e 0x714052857b1132)) (q (w 0x28465c82c311be 0x76640281d90d7a 0xe342bdc6950f6d 0x237e03b81c50a8e) (w 0x23be35e80a11651 0x1d4403388df03f1 0x22ac36f80c1100a 0x237e42c88a10abe)))) (q (q (q (w 0x20744a7c27d04bd 0x3354512894b033e 0x227c4028b590a56 0x226427888ab0c16) (w 0x17bc32b80c111be 0x1eda46fc8a11132 0x237c4778869004a 0x76441980c100ee)) (q (w 0x22ac36f8d708f6f 0x237e40288a10abe 0x367a2bdc05f0af5 0x2d6429681f9038a) (w 0x1edc2bd88df0756 0x1f9444c855f127a 0x30403b8805110a 0x22ac36f860b113e))) (q (q (w 0x20cc39787171142 0x3044a747b783b2 0x33c4e6877491bf 0x67c35e88df103a) (w 0x1dc0fc81fb03ba 0x195c39786671142 0x20140ec88330bde 0x30403b87b70af6)) (q (w 0x9f4563457b913e 0x201459f82770eeb 0x1ede41988a10592 0x3b4246fc3b51a91) (w 0x37a40a748ef8422 0x53a4a7c5ef0c56 0x1fe4306895f9d8e 0x266624186b89323))))) (q (q (q (q (w 0x26861d4804b12f5 0x1dc4be84891141 0x2736576842e934b 0x159c5c9823b167d) (w 0xc8c6bc8a298c0a 0x226445088f9156f 0x23c444288470fca 0x20ca563c07712fa)) (q (w 0xb0c67e8ad50596 0x22143f285710bd2 0x2b6c37f42cb900a 0x199c16585bf0bc6) (w 0x23c41fd872f0e2e 0x211c6b78495158e 0x2284442807712fa 0x76c6918c288597))) (q (q (w 0x35646c2883309ee 0x9dc13c8231103a 0x12cc4b08077167e 0x16fe30288050a7e) (w 0x191c16585770bca 0x211c3f28d6f1af2 0x25f439786e9110a 0x2b1c4d2886900ee)) (q (w 0x200444942cb9142 0x13bc456851110b2 0x16fa2f1c6c50d1a 0x15dc2f285e30c92) (w 0x3244165831b0646 0x22846a484950f2e 0x1f9c53588850fca 0x22ac4a9872f0dd2)))) (q (q (q (w 0x25f424188f10856 0x21a4563853f00ee 0x344455742cb934a 0x9f42dfc077100a) (w 0x216439687508bc7 0x17961d58805076a 0x9e441987b70e75 0x6b42df8541103a)) (q (w 0x14542a388931132 0xcd40cf8aa7038a 0x1ac1d281fb03f2 0x179442c87510606) (w 0x22841da85730aea 0x1dc40288850fca 0x1cbc33387e714d6 0xb2c1d588ab0dbe))) (q (q (w 0x9dc3ba88048597 0x179668b8c6c8b7f 0x15040ed8aa703e9 0x15ec3db8649884e) (w 0x17c426d872d913e 0x2014165887700ee 0x27d426f8ae28eeb 0x1dd444c84b31306)) (q (w 0xb2c43b88870906 0x17c443b47759142 0x1dc39688598596 0x8ec6d3472d900a) (w 0x2e4c2df8a290936 0x260c1688b3f1a06 0x1e5c39688990966 0x228403b88850fca)))))))) (q (q (q (q (q (q (q (w 0x1d440b784e68e5b 0x1dc42c831d0756 0x1dd445082cb10ee 0x764324472d8e5a) (w 0x17c444f41d9900a 0x1cb444c81d90f6e 0x766165887700ee 0x1dc22387b7113d)) (q (w 0x19260ec82cb10ee 0x192452b89730d79 0x16a42e68b5318ee 0x231c4c188c50b4e) (w 0x2aec16886690cd6 0x1dc42387e50f2e 0x29dc21587751142 0x111c44f85bf110e))) (q (q (w 0x16fe165887703b2 0x45c6528c3f120d 0xc72324c447088a 0x228403b8899093e) (w 0xb2c43b81d9088e 0x1af66098d20893f 0x201424f81db19fa 0x227c3db85bf110e)) (q (w 0x21dc03b81d9088e 0xa8439341d98596 0xc7224fc8e3167e 0xb2c43b80770be2) (w 0x33ec2d4845e8b7f 0x1c1436f831d04fa 0x1cbc45588a1113e 0xb2c43b80770be2)))) (q (q (q (w 0xc7644c81d91126 0x9f42f185ad167d 0x1dc39786670e0a 0x227c0ec831d1126) (w 0xc7616588770be2 0x356422fc45f0b7d 0x17f4137864103fe 0x1f9416489e904ee)) (q (w 0x1b7c2f7860f110a 0x227c5bb857b1156 0x228416588770be2 0x2074397866700ee) (w 0x117c44c431d863a 0x2ddc18e88330a82 0x1dc40285f1113e 0x228427b82cb10ee))) (q (q (w 0x22ac36f872f0cce 0x174c533407783b2 0x16e415e41d98b2a 0x151419a81c508fa) (w 0x23fa165c55f1446 0x117e3bb831d9cb2 0x1dc45e8bb31155 0x10643b8852d08be)) (q (w 0xd2c45f89750606 0x10fc3b78a770856 0x117e3b384470eee 0x1ce449a822f0eb9) (w 0xd3422387770856 0x1dc43b78a770ece 0x10fc20c88bc8af7 0x48c2bd839f088e))))) (q (q (q (q (w 0x13d421f876f0ece 0xc7618e8076873f 0x1ddc2158771073e 0x15e4071439f888e) (w 0x13a4511877881c7 0x111c45586df1206 0x25d419a83130ee6 0x1d9c21f8123073e)) (q (w 0x1d9c091845f0ede 0x1dda091c43f0ede 0x106c6b2431d863a 0x2e942ca439f9236) (w 0x42c16482a903fe 0x24d43ac839f0ec6 0x1ce4307859b04ee 0x1da43bc85ef11fe))) (q (q (w 0x1114215831d1cc6 0x1dc409183890ede 0x195218ec4470eee 0x2d4c2fe83d50c62) (w 0x12344b8439f8b3a 0x1d6c11b839f1a96 0x1f9c37c876d0eca 0x19e405f42378a66)) (q (w 0x17ac2f4848d16a6 0x1db43b2875b046e 0x1be439787170b3a 0x1bd205fc5330fce) (w 0x1da44f583d30832 0x1c1437c85c7017e 0x1674364872f0fce 0x29dc1b2842b00ee)))) (q (q (q (w 0xc74286853f0ede 0x2dca05fc4470eee 0x1dbc05f87190832 0xc7421f8445088e) (w 0xfa45c740bf8ef2 0xc0c7648082846f 0x1b7c3ec84e90baa 0x164455833b12a6)) (q (w 0x26ac03b431d8ef2 0x26e46a5871707a6 0x157c24782d11a06 0x1d5c18e8732873f) (w 0x10fc3b78a77073e 0x138409184470eee 0x2fc3b9877909c6 0x32941f48648863b))) (q (q (w 0x133c1a8875c873f 0x16745c944459212 0xb24222807708bf 0x1dbc53b839f0ec6) (w 0x1de426d84470eee 0xc743b480bf0ee6 0x13a463a8542873f 0x24241f48335117a)) (q (w 0x24168845f00ee 0x157c18e8769073e 0x1ddc21f84db0ef2 0xc7605f8773088e) (w 0x23fc1d9823b1521 0x1d943ad88f911ca 0x29dc1b2842b0eda 0x2fc09187730ede)))))) (q (q (q (q (q (w 0x1dc422387770a5a 0x2a0a05fc779063a 0x7fc68e41238626 0x7fc68d875c863b) (w 0x3b4413b89351282 0x1db45bb8b3f11d6 0xe7e3bb87730592 0x3694222c2e70b91)) (q (w 0x25842f4855d073e 0x12cc33387050e2e 0xb2422f859d0e5e 0x1dc2f887790eee) (w 0x3343ae439f8ec6 0x138e2b885c90b36 0x139c0ff8d7d1919 0x24f4241859b1da2))) (q (q (w 0x39cc2718d2f0bd2 0x1db43b982e711d6 0x260c4b082c9073e 0x1d8c39787050966) (w 0x1dbc0aa85f10eee 0x138e05f87330ef2 0x42c1ef8ae70cb9 0x8dc2738769191a)) (q (w 0x2e4c4fa859b0906 0x12cc4b0898309c6 0xb243b78155073e 0x2fc3ac87330ef2) (w 0x28943ae42378ec6 0xb244de8bf1035a 0x1d8c1cf82370ef2 0x138e3af85f1017e)))) (q (q (q (w 0xf0c0358a550eb9 0xb244de873317e2 0xe7c11b87630ef2 0x15ee2f888eb017e) (w 0x2ddc1d98a911725 0x1de45ac8b9d0592 0x1d6c2f887770a5a 0x8dc3b1876d0eca)) (q (w 0x1ba433384e30ee2 0xece397857b0ece 0x2584030862f0555 0x12cc70b82c916ee) (w 0x8dc3b687770ef2 0x1cbc2bd87670cce 0x1dcc76687690216 0x1d6405f839f0766))) (q (q (w 0x2f9a155c5f10ec6 0x3ec0948b950806 0x1d5c4d989e90bd6 0x418b84a70ef2) (w 0x15ec155848314f2 0x1cbc333861d0e2e 0xe7c2bc823709c6 0x1db43b2875b0ec6)) (q (w 0x4a63ac80bf0ede 0x76c6838d23189d 0x260c4fa877311d6 0x304330814d0c46) (w 0x2fc1f486f1094e 0x8de24181290eb2 0xcdc4ad83d30da1 0x1da400083890136))))) (q (q (q (q (w 0x120c09480bf046e 0x17c43bb42378ef2 0x1de403b84831242 0x35a11bc2370557) (w 0xe2450f8a650136 0x1dbc2538b9f0002 0x1d721cfc129017e 0xece5f88223175e)) (q (w 0x321436889b51391 0x29f418688eb0766 0x1da445283e90de2 0x1d643b7875701fa) (w 0xe7c05f80f90252 0x1d5a11bc2370556 0x1de411b82d1073e 0xe7e27587d88557))) (q (q (w 0xe7c3b985410ebd 0x13dc3b384b30db6 0x1dc26f8bc50ee2 0x129c5cf87690556) (w 0x1de411b82d10eae 0x8de09480bf0ede 0xc0c3b88be50a4d 0x23e42f2852b0a5a)) (q (w 0x263c3b488eb13a6 0x1dbc1e183c50ece 0x1ddc05f82370252 0xaae3bc853f0be2) (w 0x23ac5f889d30eb9 0x26f41d9c45f00ee 0x5540b7875705a2 0x1de409482ab09ce)))) (q (q (q (w 0x17c43bb80bf046e 0x109c5f88aa68557 0x39cc72281f5030e 0x100e475854103b6) (w 0x5bc3ab82d1137a 0x2fc3bc812902aa 0x138e15587730be2 0x39cc0fa89db17c9)) (q (w 0xf1c475854103b6 0x1dcc27184e70786 0x8dc09480bf0556 0x100c1d987728557) (w 0x5bc3ab82d1137a 0xaac1d584e702aa 0x2fc11b87790252 0x2fe39985f10eee))) (q (q (w 0x248450784611731 0x1da094c59d0412 0x24c2c3423798b6 0x121424389888557) (w 0x100e716876a8767 0x2fa271ca1900ed 0x166403b4527818e 0x16664ab82a68af7)) (q (w 0x7e42d6c06b0ea5 0xa6e069829a8b73 0x21aa2dfc9d30ea5 0x2cfa2e9c89b1936) (w 0x16fc49945e382ba 0x16e44e045bf8582 0x22ac36f839e8c3b 0x2ac610861c8c63))))))) (q (q (q (q (q (q (w 0x150444d461d8dce 0x16e442d88a30c62 0x225403b84f710d6 0x387451146318b7e) (w 0x161c1e988a313ea 0x22ac37c87170dbe 0x226c27587e70e5e 0xaf416186310f3e)) (q (w 0x1dc44a81ff0c3a 0x24422dfc5bf09ee 0x1b7c2a18ab30bbe 0xb022efc33b1156) (w 0x33dc2f545bf8b7e 0xaf466d82c305ae 0x19e230ec8a317b6 0xe5c1c983650632))) (q (q (w 0x1dc19a835d0b46 0x7b44cd89e11282 0xc6400d830a8c63 0x226c2e9833b072e) (w 0x17f456a86330c62 0x98412d861d0476 0x1cbc34b86570e2e 0x222442487f90bde)) (q (w 0x14342dc885b0fd2 0x17c16081ff10d6 0x6b440f819f18ce 0x253a11dc2bd03ea) (w 0x18763dc8db701f2 0x6b46108cd908b1 0x8ec02281f51336 0x336c45189e103da)))) (q (q (q (w 0x2f6c15e85bf1116 0x304c52281db0582 0x187211dc1db0b7e 0x8ec02086e7021e) (w 0x187619d83968477 0x464318c3eb18e1 0x1b9a319c23b0016 0x18cc3a9864980ce)) (q (w 0x195657980768c67 0x7142df86bd1899 0x43c451855f1a3e 0x226c3dc888b1b6e) (w 0x8ec319886b10b6 0x1da33cc7530c92 0x14341eb86bd98de 0x1fa444488490616))) (q (q (w 0x254c1cb801b0182 0xc2e42d833b1156 0xdac4c4848d1145 0x17d430186830616) (w 0x53c18c801b0212 0x1a544a9860d072e 0x21242e988ab0ff2 0x21ac19d87e91112)) (q (w 0x19e4044885b1136 0x17c31987530c92 0x302211dc7b90476 0x3a8c2c9890f16fa) (w 0x16b411d430b844e 0xcdc38b8b488477 0x239218cc72f0cba 0x1443d243d785ce))))) (q (q (q (q (w 0xf5a028c6f70202 0x56400441018a66 0x1984224867087af 0xeac29985768b5b) (w 0x120c24e84e712e2 0x16a4374871713ea 0x320c5c9872f0b4e 0x1e743d387af0f6a)) (q (w 0x3b322e9c7bb05a2 0x1112319c31714fa 0x127424d89710b52 0x231438b8633172a) (w 0x1e9c3d787e70e5e 0x1ecc29682d10f3a 0x5542d685d301e6 0x1eec4bf87b908de))) (q (q (w 0x144004867107ae 0x12d400483d70f76 0x3ce2cb8b3e80a3 0x24c2201c1690805) (w 0x744475449b80b6 0x209447e878883a3 0x1ea442e8767101e 0x16b652d88ea893b)) (q (w 0x174e39b815d0e65 0x2442319c1ff1731 0xb2415446498b3a 0x2bd441746798216) (w 0x82413c8ed08da3 0x1cb60338afa8deb 0x1da3a8c15b11d9 0x126445b47579336)))) (q (q (q (w 0x203c3c188211026 0x105620a87b88eb3 0x8b21f4c3e900ed 0x86403b422d8af2) (w 0x87e10f80768433 0x1da2d9c5b300ed 0x164c03b45b58b6a 0x16462c880768b27)) (q (w 0x1da2cac59500ed 0x24cc03b44f389e6 0x13c62bc84f08eb7 0x1da2c5c58b00ed) (w 0x15e4115458f8b1e 0xfc62bc83f08457 0x1da1efc3df00ed 0xfbc03b43e387c6))) (q (q (w 0xfb61f6807687df 0x1da111c22300ed 0x89c03b45b18b62 0x8961128076844f) (w 0x1da376c5790dd9 0x15e427b475f94d2 0x1db6552807689ef 0x1da3baca9700ed)) (q (w 0x2b7c03b4789917a 0x1ede54680768f2f 0x1da3f2cb2d00ed 0x15e45b6480596e6) (w 0x20ce4688076903b 0x1da3f5c7eb00ed 0x2fd403b4847921e 0x21a65ba807690b3)))))) (q (q (q (q (q (w 0x1da43bc579164d 0x2e3c03b4885914a 0x224e5f88076910f 0x1da44cc9bf00ed) (w 0x19f403b47198e32 0x133e26780768cfb 0x1da44fca3d00ed 0x15e456848a1945e)) (q (w 0x22f65a68076914b 0x28fa10ec21d00ed 0x303c03b48bf8af2 0x23466048076918f) (w 0x1da476cc6100ed 0x330c03b48fd99ce 0x243e6208076920f 0x33ba48dc57919d9))) (q (q (w 0x2b6403b49338af2 0x247648e8076927b 0x1da4a7ca0700ed 0x34ac03b495992b2) (w 0x25fe5d0807692b7 0x1da378c6f100ed 0x354c03b43338666 0x26966a880769337)) (q (w 0x1da4d5cd7500ed 0x2c7403b49bd950e 0x276e58b8076937f 0x1da4f0cc5700ed) (w 0x245403b4a079b12 0x16962bc85a4922b 0xcba50cc5791435 0x15e46e3432f8af2)))) (q (q (q (w 0x287e5d180769437 0x3a2a517ce7100ed 0x3b2c03b4a3d8af2 0x29562bc8ccc947f) (w 0x1da533ce8700ed 0x3ab403b4a699656 0x152e2bc854a9507 0x1da543cea300ed)) (q (w 0x1b7403b40018002 0x242648480768dbb 0x1da47ac8f500ed 0x2a3c03b427f84fe) (w 0x9162bc8244951b 0x1da547cb4500ed 0x35dc03b4a919762 0x2a9662e8076952f))) (q (q (w 0x1da04dc09b00ed 0x85403b49f793ee 0x92e1258076842b 0x31f2553c5791705) (w 0xffc03b4aaf8af2 0x2b1e2bc8d1887ff 0x1da2c4c58900ed 0x39d403b498d931a)) (q (w 0x2b665f9807695a3 0x1da0ebc57903ad 0x2c0c03b4adb9d9a 0x13362bc84cc95bf) (w 0x26524a6c94d00ed 0x8bc03b49958af2 0x2b8e6b18076845f 0x1da371c6e300ed))))) (q (q (q (q (w 0x1b1c03b4ae79666 0x16362c680768d8f 0x1da066c0cd00ed 0x2e9c03b4aed989e) (w 0x2bce5f6807695e3 0x1da57dcb5100ed 0x15e466c436d86da 0x14e02980769607)) (q (w 0x1da336c66d00ed 0x168403b44f989f2 0x137e2bc84de8b43 0x1da0ecc1d900ed) (w 0x14403b430b8616 0x2c59e880080a3 0x15e62758cdc80ef 0x20064688c870579))) (q (q (w 0x2cfa304c48f0c11 0x1b546ce416382c6 0x2c4e1f48c7091a3 0x2c5e45584eb1b1d) (w 0x50258ec85510ae 0x3312092cc0b024a 0x325c4754b258a5a 0x20a45308824964f)) (q (w 0x54e03181529653 0x1ae2595c9350d91 0x111c3b0881302ca 0x1e0c2158483089e) (w 0x207c157882082cb 0x5963c1848302ca 0x297c49a84491025 0x207c3c1842b0d92)))) (q (q (q (w 0x314452b87c2855f 0x122c40783ab1022 0x10ac35c8a6111e2 0x564157882094bf) (w 0x1e0a157c7a30f06 0x113c0ab816514be 0xabc22388130f46 0xa0c24b416591d6)) (q (w 0x207c59f86b911e2 0x10ac40687c1102a 0x1e0c0b3880b058e 0x23c4140854c855f) (w 0x20343e08815167e 0x124c0b382c70856 0x113c3b087831016 0x59c35c8165055e))) (q (q (w 0x58a0b3c7830856 0x111c22480bf126a 0x1e0c16381671026 0x15320b1c1651016) (w 0x2cac40f41658506 0x1b24224893482cf 0x207a157c42b0b7a 0xabe41082af088e)) (q (w 0x27c05e82430575 0x10140b18117027e 0x59e2158166817b 0x4f40b383791679) (w 0x2f416a88210742 0x205c6808ca5080a 0x57c4cc8163022e 0xabc409842b0ec2))))))))) (q (q (q (q (q (q (q (q (w 0x90e22f8820817b 0xde440d81410586 0x12ac5b2881f069e 0x205c469844d089e) (w 0x2f605e8163022e 0x37ec15781611025 0x1e8c15788130856 0x2f63d180bd1022)) (q (w 0x120c1578c391025 0x1e8c157881302c2 0xa0c2cf854c86f3 0x1f0440a85cd0b8e) (w 0x1c24382881f101a 0x1e8c39786b50856 0x1c242ba82af1026 0x204c215872f0d6a))) (q (q (w 0x1e8a202c7a3055e 0x1e8a249c76102ba 0x21224bc78302b2 0x3844646459f82aa) (w 0x205c1bf80ff1556 0x38422e3c49702aa 0x1fa384cc8d09c2 0x167e0aa859f0b8e)) (q (w 0x55424b870901fd 0x2bf455545c7902e 0x205c3e180a101fe 0x55407680f7092e) (w 0x4f41bc8ade81db 0x13c03480450082 0x125c0aa80f701da 0x13c04340ed8b3e)))) (q (q (q (w 0x55424b85c706f3 0x125c07680af0f86 0x2a4053859481db 0x55440b8bd48b3f) (w 0x3fa2e3c0ff05f6 0x205c2e387099556 0x171c02c87088b8f 0x139a2e3c497102e)) (q (w 0x2ec09a8709991a 0x13c06887c2826b 0x205c24b813501de 0x26662e380ff02aa) (w 0x91c16c81130f85 0x27c409e81450142 0x125c0aa85f1095a 0x3b406f899901fe))) (q (q (w 0x205c5ea80fe81bf 0x266406f815501db 0x2ec4cc80ec81bf 0x171c0aa80df01de) (w 0x167c3e140df892e 0x11440a2804116fa 0x139c07484050f02 0x1d407f85f1173e)) (q (w 0x125c0aa881700f6 0xa6203ac0df0042 0x3a743f8407b848e 0x138407880a10f86) (w 0x4b403d81550106 0x37c2f88075003e 0x3a43844075892e 0x1ee0108b9f0176))))) (q (q (q (q (w 0x16403e8aab09cd 0x4f203ec021173e 0x1ec03e814500ea 0x125c0aa8817173e) (w 0x1cf407f80df0042 0x2aac09a80ee80eb 0x7fc2ca40df80b2 0x3b603a849281d3)) (q (w 0x208407fc2c9167d 0x3d2096c80b01da 0x15546af80f100f6 0x15742af881b192a) (w 0x9dc39e89350e26 0x207c331852d19f6 0x13dc15788170be2 0x4d640c872f0e0a))) (q (q (w 0x4d414cc16f0e79 0x83c36c41359042 0x234084801b08ca 0x385c0a783950726) (w 0x3b440687c10d2a 0x1fe434b860d1022 0x202a00dc7e70df2 0x155c4cb81c51632)) (q (w 0xcec40d8e610ada 0xe42228c821066a 0x3040a584510c86 0x3acc471445180be) (w 0x6c03187f108a2 0xf14410881f16ee 0x20541d5873d0be2 0x1e8c076880d0f82)))) (q (q (q (w 0x199c408880f055e 0x6e3fc86970e5e 0x205c0b784df09cd 0x1cf400d8135055e) (w 0xabc14c84e68037 0x1f0a14cc01b094e 0xf145fd83dd135a 0x205c39e8c8d078e)) (q (w 0x6e14c801b094e 0xabc00d812317f2 0x714124401b826a 0x4d61648a010247) (w 0x3b4085892d00be 0x1f0a14cc80b0f46 0xfa423d8451822a 0x204400d84a7099e))) (q (q (w 0xa664108b090532 0x1502232c5411599 0x6a453f449389e6 0x15da24bc2991ba2) (w 0x169c2e0880f075e 0x2cfc5c9806b1452 0x157c36e82c3092e 0x1f0440a84931036)) (q (w 0x207c41080ed101a 0x1ba440c873d0be2 0x1fc400d82990e5e 0x13d41858c86875f) (w 0x13d224bc249148a 0x1d6c07c830b136a 0x17c033814f0f86 0x1fe430687f1092e)))))) (q (q (q (q (q (w 0x1e8c07683af0a1a 0x1cf400d82990be2 0xc2e244897c8533 0x23220e7c1cf1b21) (w 0x6412d43af84fa 0x564131401984ba 0x2a1c05189a484b7 0x139224bc89f09c6)) (q (w 0x29dc40f8813126a 0x3b421588d3167a 0x13d440b890f0b36 0xfa423d84831546) (w 0xed435d84d489c3 0x17c43c444e581da 0xc0c40784e51026 0xcd427088850cfa))) (q (q (w 0x1d7c55183010906 0x13d41f4877508f6 0x46c46344e1902e 0x205c24b847b0b83) (w 0x341c27045c787d2 0x2a8c59e827f0f86 0x125c271822707d2 0x170424b44e1902e)) (q (w 0x256c27c45c1902e 0x138c11384e10f86 0x17043f58817092e 0x17c43ac42278b8e) (w 0x150c2b785ce89c3 0x267c4f388c50722 0x24d43bf86670cd6 0x207c4e588130892)))) (q (q (q (w 0xd3c407881b09c2 0x166c20783010692 0x165418183270856 0x202c21486f10f06) (w 0x281c05084cf014e 0x11ec19a80490f86 0xfa440b80ed1212 0x3a2193c22709d2)) (q (w 0xb3434482a90b36 0x3a641080ed1016 0x3a444c811b030d 0x2f8c3c18adf01f2) (w 0x120c11383e91412 0x204c58886bf0c1e 0x203c40b832714de 0x2812074c0ed0856))) (q (q (w 0x29bc409848301da 0xc9c074844d0896 0x30469840e9902e 0x1afc3158473134a) (w 0x205c537881309a6 0xc9c241842b01da 0x53c3d1440f80be 0x17c207875f01f2)) (q (w 0x1afc31588af1ac2 0x205c537881309a6 0xc9c241842b01da 0x12fc3d140e981d2) (w 0x2eb407c8c170756 0x2cdc53e84f51026 0xfa440b80ed0cfa 0x3041938483044e))))) (q (q (q (q (w 0x2082207c0e90de2 0x157431189831686 0x1e8c3c185570e46 0x341c4a6895b1016) (w 0x3b423980a10f86 0x1bc406083270906 0x1392225c3e901d2 0x203c18183270906)) (q (w 0x1d7c19a840f110a 0x188a239c0e90896 0x202c39182cd1592 0x1e0c41087f115da) (w 0x166c23988130532 0xd6c61085950f46 0xfa4076844b0ebe 0x1bc406083270906))) (q (q (w 0x36a4390444b81d2 0x203c24180ed0bd6 0xb3453e8813081e 0xc444108a090f06) (w 0x3a4442822709ea 0x1e8a166c327102e 0x166c2ca81ff0056 0x1f0440a880b059a)) (q (w 0x28243c183e9101a 0xc444108a7d1026 0x3a4442822709ea 0xae2258327102e) (w 0x256c02281fd0fe1 0xac4e487c30e16 0xfa422584f50a3e 0x3a43788885044e)))) (q (q (q (w 0x205c59e402b881e 0x1f0440a816481d3 0x207c24288f1101a 0xabc40986b901d2) (w 0x59640880ed0856 0x23943e383210dad 0x20343e0881502ca 0x3a440f848711e2)) (q (w 0x10ac15788130d72 0x1aba0b2c81101da 0x24d450588e50642 0x49c406881502ce) (w 0xdac3f388c502c6 0xabc40986b911e2 0x59e40f80ed0856 0x234a113c16b0e79))) (q (q (w 0x116c0748167102e 0x3b453040e982ca 0xd247154165901e 0x5d441081651182) (w 0xabc40980ed0856 0x58c11387f101d2 0x44422840bd817a 0x15fc6ce881a82c7)) (q (w 0x203c156846d0d9a 0x18401780310e7a 0x12cc4d189610216 0x5960768e1700be) (w 0x594301863f1981 0x385c01280c50186 0x3b440687c1102a 0x1e8c07482af1026))))))) (q (q (q (q (q (q (w 0x113c3b080bd1016 0x203c1a488c0817b 0x204439e80ed14c2 0xabc409842b017a) (w 0x2f620287f101d2 0x3b44078a611025 0x3a66e78878818b 0xe420b2c33b10d5)) (q (w 0xb244474167866a 0x19740ff859282eb 0x89e085850b0a0a 0xab628485050aa9) (w 0x67c6bf829b04e9 0x29ac1568883164a 0x89c32e81ff0fce 0x353450081c51116))) (q (q (w 0x6640cd819502ea 0x220a113c82d0216 0x89c431429b88be 0x6540cc85f118aa) (w 0x142421c42278336 0x1dba156c505044e 0x10ac22485cd050a 0x13ac57a8303103a)) (q (w 0xbfc29682ad1106 0x29ac46285f11116 0x142c113893d0fce 0x6540cc8d4d0a0a) (w 0x141c2828b5f0336 0x14142838730844f 0x130424184e6855b 0x14940a581710892)))) (q (q (q (w 0xeac4aa89a304be 0x220c63687e70966 0x66c0cc8d4310c6 0x332c68b8817032a) (w 0xab442985f117c2 0x67c0cc819b032a 0x141428382270a46 0xab62838505171a)) (q (w 0x97c06088090a49 0x66c0ca85f117c2 0x2f82166c8170332 0x6640ca819b0be2) (w 0xc8632b85ee85ff 0x308c156861d10a5 0x220a156c86310fe 0x26ec61182ad1996))) (q (q (w 0x1f9c4558a6b12a6 0x222c19082cd0606 0x10ea156c2270be2 0x2d646d8831f0d42) (w 0x382c06388831c3e 0x7fc1e982290e4e 0xff44c68de1019a 0x33ec21588eb1236)) (q (w 0x1fbc6a687390a5a 0x654282819b0a46 0x142428381990a16 0x67c26388410fae) (w 0x12cc4d187e7118a 0x205c44588ab0c16 0x89c17f85f1055a 0x2cfa066c7b110c6))))) (q (q (q (q (w 0x222c13e882d02ea 0xfac11642278be2 0x120c3b7847b19c6 0x2cfc4908277050a) (w 0x142c48785f11116 0x1fbc41681750a0a 0x66c0cc8195019a 0x2cfc07c8596855b)) (q (w 0x20b40ba8c55055a 0x5d60cc819b032a 0x14244758e0b0535 0x5d43f785f11116) (w 0x1414066850b121e 0xa6e0cc81950336 0x329415d83d30c65 0xb443c884a7022e))) (q (q (w 0x1fbc499829b0586 0x6640cd819502ea 0x334285890f0be2 0xd7c68041758a0a) (w 0x382c5c28c23094e 0x23144758cfb0f22 0x2cfc3f382c305a2 0xbfc445850905fa)) (q (w 0x89c2f889330fde 0x142c4878175102e 0x6540cd8505019a 0x129c65241758332) (w 0x139c0a48a84844f 0x67c18184a704be 0x148c2908c5508de 0x141c43f8c2310a6)))) (q (q (q (w 0x10ac40b817502aa 0x142c48782ff0d92 0x1fbc2f8888b0a0a 0x66c0cc8195019a) (w 0x255446282ff19f6 0x24cc45589530fce 0x66c282850b121e 0x222c0ca80cd0332)) (q (w 0x14b422241498be2 0x222c0a4894b1a9a 0x231448785f11266 0x141c28585050fce) (w 0x5d40cc819b032a 0x37dc066c8eb019a 0x5d62a6897c8293 0x21c42448df718a5))) (q (q (w 0x66441687ef019a 0x205a12fc19b032a 0x8b4137876f04f6 0x17741f5841b089e) (w 0x27a4241827708f6 0x141c285814918a6 0x6640ca87ef10e2 0x20b439786670336)) (q (w 0x9ba116c0cd0be6 0x4d413b8d451a1e 0x1c743b7816916d2 0x205c0ff8205041a) (w 0x8b407c8a0f0cba 0x21043eb84fb0be6 0x1fbc16480cd10e2 0x199c0cc819b032a)))))) (q (q (q (q (q (w 0x97c431882d0e5e 0x28a45708d78826b 0x21043eb84fb0abe 0x23ca0b4c0cd10e2) (w 0x243c431422d9af6 0x142c28284310912 0x1fbc16480cd10e2 0x20b40cc819b032a)) (q (w 0x7fc116425f826a 0x4d412f8883131a 0x66c0ca87ef0a0a 0x2dea09ac82d0332) (w 0x13ec530871b156e 0x33443888410fae 0x5a2116c72f0dd2 0x2f5a0b4c72f0dd2))) (q (q (w 0x1ae426a8b8107fa 0x308c5708169145a 0x13ec2af822d10a6 0x25440a488410fae) (w 0x66c0ca8c55197e 0x199c06688710332 0x220c39787170dd2 0x4d428485051c16)) (q (w 0x25aa066c8eb111e 0x24c403481359d2a 0x5a636784d48293 0xe8a0cac7f717f9) (w 0x7d20ccc0691226 0x29403687e30306 0x4f425a419b91d6 0x66c1d4422d82aa)))) (q (q (q (w 0x22ec08586a88337 0x2943fb8a5084bf 0x1ba14dc19b11d6 0x1143f1818303ea) (w 0x1be0cd80a50536 0x2940faca5111d5 0xa6e03780a5177a 0x1bc03482671539)) (q (w 0x66c14d804b0536 0x21cc2968aae8537 0x2a842ee8e7d10f2 0x106c54e8cb3033e) (w 0x244c1e083df0812 0x1a414d83a70786 0x66c025835900de 0x29414d8de5019a))) (q (q (w 0x10401c822c80df 0xfc024813c8337 0x217c12f8828845b 0x666066819884bf) (w 0x139a14dc16b1559 0x1ba0b8c3c302e2 0x244c737406f883e 0x3341ef841f014a)) (q (w 0x2940368010855b 0x42166c2ad11d6 0x29416683a906b2 0xe9a156c2ad083e) (w 0x20744f282cd9be2 0xbfe33988ea85fb 0x30449882fd0d3a 0x106c20f82ad014a))))) (q (q (q (q (w 0xcd416186a6855b 0x15542ad82bf0aba 0x252432880f912da 0x25ac3e889690912) (w 0x357c34e81871842 0x35c05283d30182 0x29409a80a500de 0xab620f82ad1776)) (q (w 0xbfc0c181870ab5 0x107c05282ad06aa 0x25ac74a8150855b 0x294060805f0d3a) (w 0x1fe430683a905fb 0xbfe20f8cf5083e 0x7da190ca410a91 0x183417e88eb0306))) (q (q (w 0xd5c3f180a50ff2 0x29434e42fd85fe 0x1ee45e68ea885ff 0x119c19a83a8864f) (w 0x1eb420f83d31952 0xbf43fc86ad0f56 0x6d217fc2ff07a2 0x28ea0dac9d5180a)) (q (w 0x12414d81b50ce2 0x2a4c4f280690752 0x1bc0608be501ae 0xab427880a505fe) (w 0x2074203840b05f6 0x12617e841b083e 0x23ac03689a103ed 0xab402482fd083e)))) (q (q (q (w 0x1f9c1048c9e836b 0x1c0c359896d09d6 0x2941e981b50f86 0xab427880491772) (w 0x3e4553404980de 0x294060818311c6 0x4d4024806f05fe 0x12602481b7014a)) (q (w 0x97a0dac0c10599 0x23ac5fe83351d26 0xf7c1d5891307a6 0x3040db81b5019a) (w 0x107c02482ff05fa 0xfc74d8300836b 0x244c0348199069a 0x554498803f819a))) (q (q (w 0x1bc05280d7036a 0x12602483df083e 0x1a602480a50021 0x1a4475806b12f5) (w 0x107c15682fd0092 0x29403580108093 0x25ec50983a680d3 0x334024841f00d2)) (q (w 0x2940dc404991d6 0x1b40ca40498092 0x12620f804911d6 0x2432034c27704d9) (w 0x1be066841d0886 0x2044405808b1041 0x6563d180ed1026 0x20cccb7d0b29)))))))) (q (q (q (q (q (q (w 0x38f40a041b587e2 0x334180405580aa 0x97e06688d283ef 0x29da156c0cd14e5) (w 0x33456142cd819a 0xbfe066880485fb 0x32007c0cd001d 0x33459e400d819a)) (q (w 0xd3606688ae8603 0x115a1afc0cd1411 0x33438c436b819a 0xf06066890a8747) (w 0x1caa202c0cd125d 0x33422c4409819a 0x10e60668c24881f 0x1a12225c0cd1919))) (q (q (w 0x3346244451819a 0x11660668cf288af 0x2692237c0cd14e1 0x33469b4473819a) (w 0x13960668b6489c3 0x31ca27cc0cd147d 0x33454144fb819a 0x141e06686108a0b)) (q (w 0x9fa132c0cd04c9 0x33453e427f819a 0x142e0668cea8a13 0x2c12291c0cd173d) (w 0x3345ab4525819a 0x156e0668a788a93 0x34822b7c0cd15dd 0x334489457f819a)))) (q (q (q (w 0x17060668d088b2f 0x39322e3c0cd131d 0x33471345cf819a 0xc3e066830e8bd7) (w 0x1b1a308c0cd198d 0x3345fd461d819a 0xcb6066832c8c67 0x1da26fc0cd09bd)) (q (w 0x33403d4077819a 0x1f6066807c80f7 0x3aea06fc0cd01bd 0x33424b463f819a) (w 0x190e0668a6e892f 0x2f9a066c0cd1959 0x2e4c2188b3f0802 0x19463828b908803))) (q (q (w 0x19ae59b80491c8d 0x1a5c0e285af072d 0xbb417587f91b3a 0xc0433545af85e2) (w 0xbbc1788a4a8d0b 0xbbc1768c7a8d43 0xab406084be8d4f 0x1abe35387a68d53)) (q (w 0x192617782f10c91 0x19aa350cb6b0d41 0xeac6a446bb888e 0x1e1c41e8acb02b6) (w 0xd7c284811d1096 0x19f456d8bad1a4a 0x1a9a08ec3e90de2 0x19f641d815b8e1e))))) (q (q (q (q (w 0x1e8208ec823023a 0x275457686650142 0x199208ec7f5023a 0x1fd4353c9d515c6) (w 0x125c33e46c789ea 0x13d4363867d9046 0x19f208ec253023a 0x1fd412984f50d4e)) (q (w 0x165455f8a528cfb 0x2bb4332875b0152 0x1a9e3fa89d503b6 0xc340fb8bd30e81) (w 0x19f43fa80a10852 0x2ed41f68bad07da 0x1a9c411815b1076 0x1992363c11d0cfa))) (q (q (w 0x1b1c1f48ba90ff6 0x208c0ad883b065a 0x1fd408e867d0d4e 0x1ab4357411d8f4e) (w 0x1ac3a0415b8ff2 0x150446888448cfb 0x1f9c37c85870406 0x20fc17882ed053a)) (q (w 0x1e3fa82ef000e 0x1c353c6a11045 0x20f2003c11d09ee 0x2bd445488490be2) (w 0x1f9c4558a6b12a6 0x20e417882ed05d6 0x1992003c843000e 0x46c41d411d9b22)))) (q (q (q (w 0x26d407c866508da 0x472363c2ef05da 0x1b1c4228d9d038a 0x1fe435682f105da) (w 0x7fc5bc411d8fea 0x1a9c17782f1023a 0x1e9c0af86c0823b 0x1d9441d883d1046)) (q (w 0x1bc51b82651a8e 0x18343fa8a6d0782 0xc4c335800b0ff2 0x1fd433e80071006) (w 0x17c46c87a680df 0x113c1b9883d0eca 0x13c44818077088e 0x474335831300de))) (q (q (w 0x1be3fc860d000e 0x20e43fa85af1089 0x17c4118a4500de 0x1bc41c83970d42) (w 0x1a5c3fa82ed05d6 0x125c41d406f8ff2 0x13cc3fc86ad0d5e 0x1c03784931046)) (q (w 0x212a003c2530fea 0x22ac36f806f9446 0xbc41768007108a 0xc442848a48800f) (w 0xfa437888851c8a 0x20342f88d8709e6 0xdb43324077800e 0xb3426d8aa31492)))))) (q (q (q (q (w 0x17c46c384f300ee 0x1fd4003880d07d2 0x21246538af480ef 0x210c17882eb0be2) (w 0xd6c0f4407780ee 0x13cc50f8b070cca 0x1c40683e90fca 0x208c6ae8786823b)) (q (w 0x304579894d0f4e 0x1dc41e89c10cca 0x1c406893907d2 0x1be037884482bf) (w 0x18ac1c482f102be 0x22a434886db0d32 0xbac1768077107a 0x57c08e806e82bf))) (q (q (w 0x22a434886db05e2 0xbac1768077107a 0x1a4436d806e823b 0xbb403b883d1152) (w 0x276a037c2f105d6 0x287c332895b06b6 0x2bd4421806f09e6 0x1a4c535811d1092)) (q (w 0xbc417682eb1152 0x1dc41e8007101a 0x120c1d586a880df 0x18842158e14823b) (w 0x17c332814f1126 0x58408e81c11596 0x2eb424180f90f4e 0x20f4003880d1202)))) (w 0x1bc41c83e900ee 0x2bf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(2,34458297019150210945146923),(3,548919),(4,1277980),(6,98967590600843),(7,98967590600851),(8,9799073930),(12,11438305440069220491314),(13,1013409982253522998),(17,136354475212833),(18,409860003831472150),(21,120408737988662),(31,64080706283422559432220811),(36,14161666199),(38,936862535705043083),(40,10469916705),(41,136901479784562),(42,507612241893141447603477659787),(45,842269347316768798),(46,56826413324833400894414988),(52,100617260679225),(55,120404174299203),(56,113259563843727),(58,100065826226209),(59,123709755899971),(61,68007981018575742270840969),(62,68007981018575742002372745),(69,309514329630138465305336471574),(74,9150639005135713271863),(75,8633639236378512916532),(77,102816619053134),(88,4381463517766556177396218415202451),(89,64383048328715367900954771),(90,123155436953696),(94,119309226369078),(95,15100739608),(98,1008919578443186230),(102,1049437680969285774),(111,557121380504172481232485064840),(113,1117021365952176243),(116,1117015867520909405),(118,12214255649),(121,6751778579393078878234),(127,68723436617760),(128,66526359658529),(134,14955417426364607916704153666395979791),(142,66800900107524870496313370),(144,544759510679549847462585991314),(145,1163307),(146,544759510679549847462585925770),(148,37783396492986988374745143),(149,921139219441970303187357696050),(150,102266795655222),(154,123155101335585),(155,15033630753),(156,66800826230511226116513928),(161,981896331680506002),(163,16644833400),(164,1008920125783531553),(166,1288047087694594070),(167,1288047087694594062),(168,1288047087694561294),(169,10551893411576601034759),(171,1008892088638775327),(173,6107455547),(175,129207314038851),(177,986388384489627702),(178,9150566911256583331915),(179,1504313881341321286),(180,29319845736436971480891424),(184,8302025743848468324497),(186,247617327702780957955941744672),(187,9799024675),(192,11208376458),(193,11476811914),(194,12013682826),(195,15234908298),(196,37480390031619712922959900),(197,11342594186),(198,11611029642),(199,12147900554),(202,67707889516604962766241814),(204,9150539939142346096754),(205,8117234004351488450593),(206,4206317070949995151394),(209,3689592037711708176390),(210,161635054706694),(211,129207784415402),(215,1040455772025569454),(216,136905641050262),(217,126456052383911),(218,8154442781860782784658),(219,13893066891),(220,15771779210),(223,1117019716349010086),(224,1058466322915647630),(228,163831125205002),(229,163834346430474),(231,113811198943371),(232,15772000427),(235,837769598262763635),(236,7748465774756885626994),(240,56221766037669437796352171),(241,517946396431958042),(242,1053944579131539622),(244,1058470170803470504),(245,66497783078335928956305556),(247,1941645),(250,9799057546),(251,14228750536),(256,199018853261347),(263,1338782651207984607975840436797446),(264,4206308038458818846738),(265,11289920815357093109778),(266,842273745968218226),(268,100617462112370),(270,1121520564580032626),(271,99517816004722),(273,102816619585650),(274,100617327632498),(275,1013430326775996573),(276,837769598330101906),(277,819754100241612915),(278,8117481711128026448011),(279,1053956124540297330),(283,1058472919313989746),(284,3166841946426044148030950735741811172514701338),(285,1116995523670302840),(287,8375664084311025746090),(289,6715159841614288355382),(290,75264192533139554221342835),(292,1392782),(293,846779546565009522),(295,13892706334),(301,1013431425615274013),(303,14564294809),(305,123709890822174),(312,828762947891413043),(319,8523382169133691535474),(329,37783396411922746918273056),(331,14094090329),(332,123707273224246),(333,66496713050082214595928203),(341,13651108582383788711955),(342,121510129442966),(343,1013429225384730678),(357,940943845724080294949532033122),(358,15101272268),(361,14020088509750865256508),(365,12685099164),(366,517972787932479526),(377,2535600817008836460937697976139808),(378,14499591248083033849922),(382,7785453852792479875210),(383,9150643533480191475826),(384,16711885004),(389,563003285842821152),(391,8523382166934332252302),(396,37783175028475312430604314),(398,1040432681274695731),(400,109414243783225349304500298),(403,13873068562593222656030),(404,15637995687),(406,1058466323519627468),(407,1117019716349190259),(408,6383294109016499798155),(409,128107802738802),(411,50583642456090),(414,56221839824645732097507474),(417,118761350357193),(418,12175328513094859710474),(419,4549806655356813774617112663118893514687528970),(422,14832836817),(431,121510733349021),(432,12550758539),(435,1630361895557537869),(437,136903761952921),(439,162184676409378),(440,1441281085924638752),(441,113813212414094),(443,129207784546474),(444,7674566196924947456136),(449,1053962164874338334),(450,1630371791766110250),(453,58830852063262),(456,1504246261309063238),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(460,85770228736031),(463,109412398879115155631464527),(464,954879131560116373),(465,9150643533479386071154),(471,4464634540573118095392),(473,117269494288334069109948482),(480,127007485771918),(485,117112015798416),(486,123159329751184),(487,932325396946477086),(488,13892706443),(491,10469253151),(492,1522266157712302098),(493,1522279351851835410),(495,14295916658),(497,120410819158130),(499,14161436810),(500,14698569842),(502,14161174642),(503,120410684416114),(504,981901281160478835),(511,8634062612682207576178),(512,309521281802273096545536852000),(513,123155503652897),(514,986402131404865678),(516,98968060395688),(518,126458669998286),(519,1040451924539949206),(521,121508719665298),(522,1116976276981882910),(535,123314123386405014953541657),(536,68726658138172),(540,119311173279886),(546,1693419988130267169),(549,123709286916241),(552,1013431426891784399),(554,1612413472376422503),(555,98967791960232),(556,842273747646120104),(558,104580717454789900629934172),(559,563016481593188412),(562,71032952232065436533309608),(563,1558296054712647754),(564,1558361475721682970),(565,1558296054712582170),(566,1558295504352788506),(567,121510129402006),(568,123709622419576),(569,120406859235442),(575,986403780672307293),(585,1058472918575865970),(587,1017933924792713330),(589,1008909132612509726),(590,62266542718689726740455502),(591,2176968032515577339926),(601,416),(602,10470162465),(603,8486497689285307252936),(605,563013731606028348),(606,114856586588203341606445148),(607,29319845686869884500394006),(608,12765628834750780792858),(609,114856586921469712085499964),(610,1032512722968162813316231036954),(612,109416420787301503696896074),(614,1013431425615945758),(615,990912325082046578),(616,1585320401323098192),(617,1585320401323098144),(618,1585320401323032608),(619,1585320401054597152),(620,1116992767172804638),(623,1040455223813054579),(624,98967590625448),(625,124259512238194),(626,986399382491603098),(630,194620672491619),(631,194621209395299),(632,15705333875),(633,129208120270962),(634,15705358563),(635,15436898419),(636,1013424829016227954),(637,1013423729303273619),(642,986388934044049522),(643,1013430327245922507),(644,123709890977992),(645,123709890961565),(647,4427691511731091570722),(653,75264229494205337832972438),(657,123709890822301),(658,547217860042301974545221910664),(659,1013393482733314071),(666,1621361843598311496),(669,75264635318065311360942248),(670,136355079848104),(672,129207784399023),(676,810744151738220686),(677,8523413677836462268531),(678,30226724537062932370325538),(685,8486515705333084176584),(691,1842040973782655010),(692,1058458625931321514),(693,15906717868),(694,15906472108),(695,8080516178031825715357),(700,109412029908202684592807978),(701,124258908258418),(702,517286689366230118061172669833153459150879),(703,851283145655648413),(706,824256599820648586),(708,4422006047402362840664474575388686),(709,134705409581170),(710,616567892599378012461369319538),(711,124808731189362),(712,134155586912370),(713,134155586650226),(714,134154512908402),(715,116562259992721),(716,6368924223503971487847260660776966),(719,134150821666930),(720,9187537021627946123378),(722,6936818044912748806259),(725,13724918087124272185396),(726,12684992654),(728,136905641074802),(729,136905640812658),(730,134704470073458),(732,1117006518786801784),(733,136355885252788),(735,74961887160650264221007992),(736,6899906535768945041547),(737,102265050824736),(738,4237642504136567911243672469065987765041569826),(739,70730462473201304590712977),(741,1013412181545558074),(743,8633913996644156039340),(745,10201727009),(746,127008761389254),(748,4381522941609189070584480781222035),(749,69820078250701754777329724),(751,37783175096033157212422223),(752,14496194583),(753,32989107183641),(754,481935193277063238),(755,124807120396443),(757,6899915544067912818842),(759,432),(762,14351864145614343323654),(763,1121523314097250473),(764,14499438098204019736582),(765,14647012050793696149510),(766,213311967100962),(767,34458075482583139919085586),(768,14942159955973048975366),(769,15089733908562725388294),(770,224856839192610),(771,37782879903088682245521440),(772,4612167953620597448730),(773,3481969),(774,3514655),(775,3547451),(776,1058466322848104590),(779,14462490561363849658374),(780,8523350638987691802726),(781,1058470169796780186),(782,1058472920589369458),(783,3514653),(784,3383583),(786,2547999),(787,23879015370781403396653070),(788,1053962167894270027),(789,3547423),(790,120410617364555),(791,477436539572674570),(792,8634062628074497925258),(793,986405429805555859),(794,11806758476523107713056),(795,1117027412863557817),(796,3186983),(797,129207784276138),(799,7526992244335807979656),(800,3186987),(801,123709890978009),(802,8265123242996853375006),(804,68727597850691),(805,3186995),(806,66499000698578620929720463),(807,37783174879837282938126358),(808,124533379508819305913876536),(809,3187027),(810,842266599142613106),(811,3547447),(813,571983612963129055019895357466),(814,32989308665882),(815,129361814882669232803545114),(816,10470228001),(817,9150404784419448447030),(818,9799024707),(821,15503917263),(822,1121522765348323442),(823,3547457),(824,15033663521),(825,1058459725174530187),(826,3219787),(827,1630361895557636173),(828,11585118278274758623263),(829,15052993570294320398402),(831,128657893728352),(832,7674606730971398152332),(834,136904701501644),(835,4206317070399232958482),(836,37783211944482009621430304),(837,123159127375905),(839,136904701657289),(842,17594266599438),(843,3514703),(845,34458075586179676921987090),(846,9799024670),(854,3514715),(857,126453636218982),(860,53332488683552),(861,136904701649103),(862,1035941174060408946),(868,563016481593032760),(869,13892722831),(870,1058459725644046478),(872,108207347195519275251580986),(874,450391852064268298),(876,13651153631026661179442),(877,3416427),(878,846779546028187762),(879,3481963),(880,927844338112880718),(881,8117553783015648411762),(882,118760544854169),(883,136349240868984),(885,128657893703713),(886,1062974317032202355),(887,986392234793754779),(888,120411019985010),(889,37782879880570134352855066),(890,777461105199692869803893530679),(891,119857237147681),(892,3449203),(895,297140974714950986839901093940),(897,128652659474538),(899,981897974974726225),(902,4612167954171158978619),(904,114856586921469712085499963),(905,563016481660305512),(906,7969714102104837218440),(909,1585320401323024416),(910,136901480038553),(911,4427691511732232421410),(913,10551803340134145040406),(914,409868250168680467),(915,30790016974870),(916,53332488609824),(918,61057211016662830317445259),(919,413),(922,1630431714076123171),(924,66527366414392),(925,309521281802277600145097261090),(933,123709286916303),(936,37782879903082083833339933),(939,1062978720179241074),(941,102816350814322),(942,83572682735640),(943,120410080493682),(950,1017928977057505394),(964,1117016966630621298),(965,542281209391555010140188172302),(966,2535548817783202245155544870658074),(967,18438295717155610491609113),(971,1058448728783151218),(975,1058470171944280203),(976,118757658902675),(987,842273746773524594),(990,1117027413668823244),(991,32989040082969),(993,100065357152310),(995,66528238829624),(996,299613227610234533880162320418),(998,113259496685646),(1000,119856566452314),(1002,103915862720668),(1004,13356005718149586182223),(1005,123160135155913),(1007,842272098311438490),(1010,1121511768218574962),(1011,420),(1013,124259646742642),(1015,98967590600828),(1017,113256207884318),(1020,428),(1022,846779546565206170),(1023,1711489362825216060),(1024,846779546028163186),(1025,127007485812883),(1027,927841585306673206),(1028,123708346933398),(1038,981903480251269235),(1049,1058473471284658290),(1059,124259109585010),(1068,136904366006386),(1076,1062978720179503218),(1083,1040451375187173491),(1090,120411020378226),(1091,777500097263769101223275757627),(1097,118759537926258),(1104,124259512262770),(1106,6863013045421294633075),(1107,1504253408134668358),(1108,1504255607157899334),(1109,424),(1110,827043686533867342118183862342),(1112,3383655),(1113,37782289436121743336136726),(1114,100957333674368742474727496),(1115,53332488683599),(1116,1117019166458323040),(1117,10551947470165694996502),(1118,1058472919716937842),(1119,6899902034917157068915),(1120,932357836364963985),(1121,102816283074587),(1125,563003285641297949),(1126,8080606234080112173199),(1127,8264979067335235330075),(1130,995415378242396303),(1131,8486484160886587252763),(1132,10551974489564368805902),(1133,29319698112917294823981078),(1134,8296332496021207130562548075782162),(1135,563003285037121565),(1136,32438948806682),(1137,17594266632214),(1138,66527433523256),(1139,123159932780577),(1140,73752592536779443454320793),(1141,174),(1142,1098981675721973874),(1143,6368958897915805418672945803722770),(1144,53332220182560),(1145,68723436568618),(1146,846779546565058674),(1147,3383611),(1148,68726658236496),(1149,3481959),(1150,9150602976892477169778),(1151,66528238952536),(1152,1058466873409683663),(1153,1117019716349272262),(1154,11745214503),(1155,1117016964482875506),(1156,120960977551474),(1159,134155586986098),(1160,63779392733266),(1162,828762947018973298),(1163,68727262249052),(1164,128649974784033),(1166,846779546565165170),(1167,126450683093025),(1168,563016481593065532),(1169,11806898094157930905656),(1170,981886983817388059),(1171,828762948696744083),(1172,101167352135703),(1173,108205613165563492789141574),(1174,10551947470165694996494),(1176,15033565217),(1178,136351656902713),(1179,1396182408629731366),(1180,1035948324644380819),(1181,14295441555),(1183,14027399318),(1184,129758144094347),(1185,12765709902292852490266),(1186,9150125523854927757336),(1187,2629947),(1190,1058466319492538482),(1191,74962034734607802572284018),(1192,3514721),(1193,3481935),(1194,3449143),(1195,30225580726326077035724806),(1196,8338874179505261527154),(1197,120407999996018),(1198,3383643),(1199,1288122954064060442),(1200,3416379),(1201,1558361475654434842),(1202,86322065391674),(1203,71334740861516985543000203),(1204,9799024764),(1205,123155101335648),(1206,102264380407866),(1207,8707921672962785788108),(1208,30226244885683271100694562),(1209,990912328303599755),(1210,127007553347786),(1211,68726658187306),(1212,15503646890),(1213,8634058125027579117706),(1214,53332488618016),(1215,8670816494190054449266),(1216,1040432131183337622),(1217,3416445),(1218,1117015865104793657),(1219,262466865186225991416331452422),(1220,14315123807345938333762),(1221,102816686727334),(1224,93460636098586),(1225,100615381467274),(1226,544749838977813500052443857011),(1229,120410550640754),(1230,127005875363982),(1232,8634058125027579355278),(1233,3416411),(1235,114363102470286),(1236,108203104070562660382826534),(1237,1017933924859535474),(1239,1044962120432017583),(1240,1040432130981970062),(1241,12483526717),(1242,1058448728716075162),(1243,128653330300989),(1244,37782879880570134554337340),(1245,1612355193964904486),(1246,134150553231474),(1247,1121520564311597170),(1248,126457931743382),(1249,1053905541636317214),(1250,8043618185727237677083),(1251,8634112177563386011744),(1254,136129065463146919049809389030130734678022),(1255,8265123215508995563547),(1256,102258473967645),(1257,102816082436235),(1259,118761551487123),(1260,563003285842886688),(1261,1058472919582457970),(1262,842274297670213779),(1263,123159933321309),(1264,9150602974692983881842),(1265,15906513068),(1268,1441220604195176480),(1269,1058469622188753101),(1270,770203506942501000),(1271,3383667),(1273,15772115115),(1274,1711436585058926652),(1275,1032495794575179479080858001434),(1276,123157785034785),(1277,319503),(1278,1873550777474736160),(1279,436899196801646618),(1280,32989308600346),(1281,102816082665614),(1286,136347294523422),(1287,517946946456313882),(1288,3416435),(1290,1612380482732572742),(1291,1117021357562339383),(1292,1035894442466934840),(1293,6863017558368448749683),(1294,100617059377294),(1295,1017933924591100018),(1296,1711436585663029340),(1297,1630371791766306890),(1298,11745411211),(1299,129207784677578),(1300,15089999661078417784864),(1301,1117005969499996217),(1302,68727262240860),(1303,101167351881842),(1304,1121523865061097589),(1305,1711436585663037499),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1310,7785363769252576936051),(1313,129204361478283),(1314,129205167054990),(1315,1040432681274695830),(1316,1053963273782313099),(1318,120410080764051),(1319,1121523315976560841),(1322,8486484171884925698163),(1323,120960977428627),(1324,65288783381671362860073107),(1325,103915594293390),(1326,11585073225236054728730),(1328,53332220174368),(1329,118761148981398),(1330,123708951306390),(1331,9150427334305368850546),(1332,120408268431474),(1333,3449191),(1338,544988887131815968),(1341,702641815479918623),(1343,1360014),(1344,120409073991835),(1347,124255217016946),(1348,4543799548086983461980589080707103),(1349,1053962173465305238),(1350,842273747041992818),(1351,1121511768352768114),(1352,9187320821353880305778),(1354,1040451924406165709),(1355,56524071293057989585592434),(1356,1058466322915647686),(1357,14094508182),(1358,11409866894),(1359,11409686670),(1361,120410617782426),(1362,1058473471284396146),(1363,6899902032168378056819),(1364,100617461899411),(1367,70730646958599258543751206),(1368,12323397901226233946126),(1369,481935743771099215),(1370,563003285842837578),(1372,8634067138824709456076),(1373,1441220603993653277),(1374,15503655095),(1376,1441278886632980512),(1378,62871522074282909435568268),(1379,8634112118189757710366),(1381,114363102093451),(1382,8560329705972183711912),(1383,101167352160403),(1384,1040445325658185842),(1385,116010826260627),(1386,222108060123170),(1387,12986944727088460570656),(1388,1121520566325100658),(1389,1058466873409732722),(1390,990912328638898323),(1391,995408780903792754),(1392,1657384043413250121),(1393,124257364500594),(1394,1035946675645563080),(1395,1058472916428152946),(1396,10551803340134145040398),(1397,104576695564619044209549341),(1398,8670811983991410868338),(1400,124259109257330),(1402,1612355193965133894),(1403,2028471242300489109506482273075206),(1404,1657384043480358991),(1405,117108257243250),(1406,8301958157414907936913),(1407,12987052816778052313120),(1408,123313975794438577060413468),(1409,950359589014364275),(1411,1121523315976364201),(1412,287),(1413,17044175241230),(1414,991329),(1415,62871780292669494613074056),(1416,1585320401054588960),(1417,8634062628074497851506),(1418,842273747041968275),(1419,517973337956999210),(1421,8744747595017273712788),(1422,70730646877534465519370282),(1423,1013430876397371545),(1424,1008925625757204537),(1425,65289816507440175504367752),(1426,13208413755560050876454),(1427,128655344214185),(1428,8265069188805604884512),(1431,1612413468148555846),(1432,37782953631507185939152930),(1436,1666456668710273139),(1439,4026990624),(1440,842274297670189194),(1443,14020088499304430796829),(1445,102816619585687),(1447,1040455772025577647),(1452,1657393389530579024),(1453,123615100291544634567647238),(1454,8080610766818475344011),(1456,1292566082363932698),(1457,96722330548270654896406560),(1459,8707921672962785812686),(1463,111838108835827811588194388),(1467,1441220608355901472),(1468,63228495937586),(1470,136355885252797),(1471,517946396499173398),(1472,14020966716625668972576),(1475,102816619479187),(1476,118760544583763),(1480,114861825377949682839814200),(1481,68727262240828),(1483,122407096840658888262115334),(1484,63779392602162),(1485,65288746528717261354746001),(1492,130306826453197),(1493,14094483479),(1494,1058466323049865370),(1495,986391134678147211),(1500,127008761307302),(1503,921139219441970303187357958226),(1504,1612398074918617126),(1505,103366643605651),(1507,1121530463204868153),(1508,1121523865060548665),(1510,100063678767134),(1511,1040445877025063113),(1512,1441184319908610073),(1513,1058459725644292241),(1516,12415631392),(1517,102816485294234),(1518,4206308040108220506130),(1519,114363101986891),(1522,118760544723082),(1524,113811668459574),(1525,517249969341432039186687935647780430217282),(1531,8634112156672665083962),(1535,124807925784691),(1536,120960977551507),(1537,1044962122311000233),(1539,71032730812578761746538634),(1541,8117414157133615882380),(1542,113811198886033),(1544,12987070831177367224352),(1545,127005338452137),(1548,10551947455322220896270),(1549,2213861508018545573910),(1550,66496823744058005826723980),(1551,11437499272096421175334),(1552,12013723786),(1555,127558852665510),(1557,10067058759),(1558,13872514559911175979064),(1559,127008090169494),(1560,102816283836555),(1562,916146359274931756155043266610),(1563,114910240571529),(1565,123159127916625),(1566,1008892086827352125),(1569,1504255607157899278),(1570,2435231450148756340742),(1571,121510598287392),(1573,8634112154473641828406),(1574,103366643802282),(1577,563003285909757984),(1580,66497598520821549844570252),(1583,66196141946244982651985978),(1585,101716571013289),(1586,127008760971335),(1589,9150566928848098377817),(1590,12322906976431257542726),(1592,8634062630277010899082),(1596,4462655047742850250367179798225035),(1600,121510666248348),(1601,128651249950750),(1602,972892980448002194),(1603,102816082649234),(1604,13873068562588725870622),(1605,788210208870621214),(1607,990912328102027403),(1608,1058466873409249419),(1609,129208119345182),(1610,129758144512139),(1612,65289410557456870878118033),(1617,1035927981598785704),(1619,359),(1620,119853277749278),(1621,136349643374625),(1623,1121523315976298665),(1624,102816485187731),(1625,127005875323022),(1626,74961924229792541808378024),(1627,614089292400864661346956189867),(1629,1008921775722152029),(1630,109412682432649),(1631,28723388447),(1632,23576488605835282509545478),(1634,13208386729564038815782),(1636,1116994972370288697),(1639,1117019716348870822),(1640,136354877898857),(1641,1058472370967634059),(1643,1117021365884239977),(1645,1116991675178483832),(1646,13355924648408021327914),(1647,282280554242631612774928891936),(1648,981870491076845706),(1649,101167352135833),(1650,100615447625752),(1656,8670987648019868516524),(1660,129207784562827),(1661,1693419988130259000),(1662,129205234262191),(1663,1012654900665982928595003260938),(1664,990912328102273181),(1665,1711436585058926621),(1666,15772278923),(1667,1058466323049701515),(1669,6899906541816393212043),(1670,136351723962506),(1673,981897980947316763),(1674,127005875363979),(1675,335),(1677,101167352135827),(1678,1040432681274720431),(1679,486447589735653418),(1682,1058466322848080019),(1683,127001244287006),(1684,11437499272096421175318),(1686,104576031409769848825667615),(1687,68726725247035),(1689,1053941280395296874),(1692,927840490828922958),(1693,828762948898177171),(1694,114911247302689),(1695,8265123242997524987979),(1696,1008905284121591904),(1698,16616688734915927710245041187701604370),(1700,563003285104230429),(1701,563016481593196636),(1702,1035926881885814886),(1706,15503646887),(1707,1441184869798633497),(1709,8671005642625088069800),(1711,94018513068170),(1715,1441184320109928477),(1716,14496981139),(1717,8744693534779314937998),(1718,1950125162796302374),(1719,122408351372412926619615298),(1721,109415461452999943349174379),(1724,123315045737123898500644930),(1727,6863017558368784269427),(1728,539779337260333621221463228444),(1731,1117019716348993711),(1733,1657384043480326221),(1734,129207784300683),(1737,129206509232267),(1738,1058466873409659027),(1740,11584825526706189361181),(1741,117570471193471488694116358),(1742,58830449360938),(1744,53330340937759),(1745,13208337187768711716937),(1749,11745411087),(1750,93698208146234721914257463),(1751,1116994974383554617),(1752,117570471175457090184601610),(1754,108211921663782136115421222),(1756,129205167079578),(1757,297135835857880420980431011864),(1758,777460802746696892727100358698),(1759,1012729857055509386751004598306),(1760,1747451635095265314),(1761,16616688732438838041762871605100363782),(1762,931039112868096016611281748041),(1765,1441218405239021600),(1766,1116992773615460380),(1769,9731956875),(1770,3357573164031870754841),(1771,119856431898717),(1772,11409776786),(1773,1392806),(1775,927843784329928762),(1777,136351656837177),(1778,101167351873674),(1779,104576695564622343550132250),(1782,100953940022974209281982478),(1784,78617229123606),(1785,13577857593819712462878),(1786,123159932805150),(1788,309515236545922659105995464738),(1791,66498483964537087903039633),(1792,66196547657538609962229900),(1793,1008909131405549664),(1794,62870046285209169762017416),(1795,1008884391252918305),(1796,1008909131271200861),(1798,563013182521401386),(1799,1053955570891857998),(1803,409860003831472142),(1804,1053962166686457949),(1805,7969817691493806317718),(1807,12765628834200420605963),(1808,113648177682804466787369016),(1809,113648177664765879021682744),(1810,10552519497143533436942),(1812,1058466322579792018),(1815,981883686357368922),(1816,12282306727),(1817,1269899),(1818,927827291655610446),(1819,128656685768782),(1820,14020579451587936239676),(1821,986403780672282771),(1823,1040456322586566806),(1824,981886981669904411),(1825,127005875388566),(1826,124806851911818),(1829,202317387866183),(1831,1058470170803191946),(1832,8117288054694178029595),(1834,102816619585674),(1835,9150625516330956480680),(1837,981886983751221391),(1840,129204361732238),(1845,119857236893723),(1846,102816686727315),(1849,129204361502859),(1851,120411020255379),(1852,103914319003786),(1853,101711335620639),(1854,2031713),(1855,1008926168667389982),(1857,113259898847265),(1858,8634085152673193787434),(1860,1058470171944542355),(1862,120410617757789),(1867,86747179741253554395152410),(1868,102814739865633),(1870,11745321099),(1871,8265132240304329556001),(1872,203417369329699),(1874,104580717400684026562592794),(1875,136351656124446),(1877,136355885293748),(1879,11806479223651947700256),(1880,792356586586802898517040226336),(1882,1013429227063132302),(1883,15503646862),(1884,15503646735),(1886,981897974974750798),(1888,10552181678238582693913),(1889,7748434236364347834515),(1890,4787230566592869173743951543910560),(1891,1392655),(1895,8276094665860160089353458796740640),(1896,94904587999884968685109298),(1897,136349642858526),(1898,1116993324847669278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c408e8b5d0fe9 0x3e401d81150f4e 0x19941ab8a490ebe 0x1bc41c815f045e) (w 0x20f4003880d07d2 0xbb40b4403b80ee 0x8fc47e406f85de 0x100c244806e80ef)) (q (w 0x17c441e884b076a 0xec41d871d0136 0x1be003880d0446 0x288c42184f31089) (w 0x1aac47d86df15ea 0x8544f080f908da 0xbbc17882ed05d6 0x2124003880d0446))) (q (q (w 0xec41d884b00de 0xb0c14285e2823b 0x34c12587650f4e 0x2124003880d023a) (w 0x56c411406f80de 0xee01d883b00de 0xec17782f116f1 0x4761638d9880df)) (q (w 0x145c0cf81fb0fe9 0x1f9c34a8a6b00be 0x1e9c0b082f105d6 0x56e0608843107a) (w 0x1f9c0ff8a6b1255 0xbac421815b00de 0x56e003880d05e2 0x57e1a782fd08f5)))) (q (q (q (w 0x5a6335834d12e9 0x26044d880c11be1 0x1bc6ce81ff038a 0x1e9c0b082f105da) (w 0x56c41e8007101a 0x9dc523406f8fea 0x19cc2958e450b9a 0xc4c3358c270856)) (q (w 0x22a210ac1ad1772 0x8fe41e82ed05d6 0x19cc4248e450a35 0xc4c3358c27042a) (w 0x1c1411f88391772 0x161c37d89ef12a6 0xec17782f103fe 0x20340ad87f5035a))) (q (q (w 0x1be0378845000e 0x8563158dab02a1 0x260406a8a250cc9 0x1c40681ad00de) (w 0x36aa003c15b0fea 0x3ad4335406f835a 0x152c72b415b8626 0x2124324884a847f)) (q (w 0x1e003803b0be2 0x8dc2ea8d8d17c9 0xe8a01dc4f3035e 0x164a0d7c2f90be2) (w 0x109c29b82690f7a 0xddc30e81af03ee 0x20cc11b84f30eae 0xbdc45e41af8076))))) (q (q (q (q (w 0x7a44df853d0497 0x6ec27981af0096 0xee01d82371066 0x8dc279890317c9) (w 0x7da01dc5f10076 0x13cc1bb81af8622 0x8de1ef81bb8076 0x14f4134846512b1)) (q (w 0x15b40c88423199e 0xbe41bb861d0eae 0x17c427981bb108e 0x64465a4237846e) (w 0xd741ce856d03f2 0x1d5c11b800b044a 0xbe401d837713b6 0x17c427981bb108e))) (q (q (w 0x241c1f6818e8377 0x13cc2f882ff07ce 0x7e60dd88690096 0x78427080cd1805) (w 0x17c4112821f196e 0x25bc1ce87970372 0x7e417c82fb108e 0xec27988690096)) (q (w 0xbec45e40cd8376 0x7860dd80cd0a9e 0x13cc0c982191599 0x7a40d5822883f3) (w 0x6ae2798aa503f2 0x14f40df81930679 0x6ae27981ab0652 0x241c4f081931969)))) (q (q (q (w 0x60c6c681df0356 0x17c417f841f07da 0x3342a7803b09e6 0x92a01dc1e10376) (w 0x3360dd80cd0a9e 0xea0d5c1f111d5 0x12e455c403b819a 0x184084814e819b)) (q (w 0x1c0618cfe8377 0x1a40608c1a8187 0x1d740c0899302ba 0x3e434e8a670e3a) (w 0xb0c1118113021e 0xc0c5c44069923a 0x139a0f0c5110b0e 0x77c0c141f1894e))) (q (q (w 0xf74206847a83bf 0xf7422584e683f3 0x8a61ee81f68433 0x21211bc05f03e9) (w 0xfb40c1417382e6 0x9961aa875e8497 0x11ba059c3e10165 0x356a175c4b1080e)) (q (w 0x2d840a642ed8322 0xbc663c8afc85df 0xb0c43d86dd1879 0xbf62fb88ea85f3) (w 0x5d600382e502e9 0x5d219ec1610f75 0x1eea0bac1890916 0x27ac166418982ba)))))) (q (q (q (q (q (w 0x30ba1aec3e915b6 0x108a1b6c1f70c3a 0x122c383424b8496 0xbfa1d1c6b911e2) (w 0x13cc00583ed15e2 0xdb41ef842285ff 0x774475436d8c3a 0xddc17f818307cf)) (q (w 0xdda17fc4f306da 0xf9e279836d07ce 0x60c12583ed0b41 0xdb41bb82ff07ce) (w 0x3041e0424b89e6 0xdb62988dc485ff 0xec40dd8db10765 0x1fe447886b90c1a))) (q (q (w 0xc6c2f243e7800e 0x100e00384cb0766 0x532223cd3b1afd 0x119a232c25d0c4a) (w 0x113c19743f587ea 0x6f4078448b8cd6 0x2bc224816d0e2a 0x24041bd81c0837b)) (q (w 0x1bc435e84f5065a 0x2a405380a109c6 0x183c6de82e88383 0x574327432d8cde) (w 0x11ba258c27b018e 0x1f406f446f81a2 0x4e626e813881bf 0x108a265c5d90845)))) (q (q (q (w 0xfb4761451b81a2 0x14de00385fa8a63 0x180a29ec0070c01 0x1c4c4454b800e) (w 0x1686003867a8a9f 0x17d217ac00705e9 0x1c2fc45af800e 0x175600388dc8b9b)) (q (w 0x1bfa2ecc00717d5 0x1c59845e3800e 0x17de0038b968beb 0x31122fcc00716b5) (w 0x1c3e445fb800e 0x180e0038d6e8c03 0xd1a30ec0071af1 0x1c6d84347800e))) (q (q (w 0x192600389568c4b 0x432327c0071b35 0x1c217410d800e 0x19960038d44885f) (w 0x36ea339c0071b85 0x1c660467b800e 0x1536003854c8cfb 0x3b3a11cc0070471)) (q (w 0x1c2e24693800e 0xbce00382f28b8b 0x1e32107c007041d 0x1c6fc46a1800e) (w 0x166600385988d4f 0x25c21d9c0070765 0x1c4e646a9800e 0x1a60348a8c800f))))) (q (q (q (q (w 0x2a22355c8c3167d 0xd5c202415782ae 0x117c3dc435787a2 0x19c43dd87b50be2) (w 0x1abe07d8a00880b 0xba21abce3306ad 0x1b062f7866f1bc6 0x1e0c41087511025)) (q (w 0x226a363c81b1016 0x227440d88311d5e 0x1dec6a487ba8d9f 0x365472746d78f5a) (w 0x30041ab818706ae 0x1fb444686728df7 0xcf619e887a8dff 0x125a384c3e908f5))) (q (q (w 0x345c6f6470b95c6 0xe5661583948e1f 0x1c6639c8c2b1375 0x331238ec5fb19b9) (w 0x17c44a74721994e 0x77c16b82d50fde 0x77e03489dd11ea 0xa343f781e711e9)) (q (w 0x21ec03481df0512 0x5740b080510ef2 0xa2652288ea83bf 0x17ba146c14f00be) (w 0x6b44c080c1042a 0x1eec47584f50446 0x1622395c83711fa 0x1bbc07c8a5b00be)))) (q (q (q (w 0x26d403480770586 0x88c47581db0572 0x1de3958277106e 0x199c310828d0f75) (w 0x2a3416180f905d2 0x15ea0eac1d512fe 0x291427a862912c6 0x104311886d1346)) (q (w 0x3e44b4814d175e 0x30454b8a8d162a 0x23ac111826f1a3a 0x21b4314896283b7) (w 0x1edc4c083ff1382 0x306c33380c112ba 0x2a3416180f905d2 0x1fbc0e681d50572))) (q (q (w 0x9dc03b828b051e 0x88c14e838903b6 0x1de3dd809b11d6 0x1de03b81df0f75) (w 0x7f20eac4e91255 0x7746c684e9142a 0x8940ea89e083b7 0xaa20eac1db0372)) (q (w 0x238a0edc2a70066 0x18ba0efc65d04ae 0x16bc2fe428d805e 0x16261aa86fa87ff) (w 0x3b2377c4f312b1 0xdac07b472b941e 0xa4407840f7852a 0xed43c5429581a6))))))) (q (q (q (q (q (q (w 0x1a8616886a086d7 0x53a398c19f05b9 0x18840a6474181f2 0x29744a38dca8ea3) (w 0x2bfc31283b28eb3 0x223430689510376 0x372a3aec4890fda 0x187c11c47618586)) (q (w 0x32fc35c897d1b42 0x964355814e8473 0x187e3fc860d13f6 0xeb41c9836912f9) (w 0x83a1b4c7f90d2e 0x6ec34a802500c6 0x2be2107c7f90c1a 0xe5a27fc4ff0a02))) (q (q (w 0xeca1cbc0630612 0xe4c00b831b0b5e 0x6ec08284630722 0xe4e2e686168723) (w 0x6ec49688bb00c6 0xf9c216854e8767 0x1fe430681bb0c4a 0xfac0888bac8b9b)) (q (w 0x87c2d985948c2f 0x16ce05f876a843f 0x1aae490848f0011 0x16403f8dd30315) (w 0x105a3b2c01f04be 0x1dbe24189df07ba 0x2b523bac35109c9 0x61448346038c06)))) (q (q (q (w 0xe6c1c3477f830e 0xe3c236439b873a 0x1e061648754873b 0x2bf23c3c4f50f11) (w 0x21ca3c6c05918b2 0xb9c39c4791923e 0x1e9e161845e8f2f 0x11e61f5811108f1)) (q (w 0x19c423c8c8f0269 0x1ec61738b7e88f3 0x55447589ed0e59 0x4dc0108671026a) (w 0x45423c835f1262 0x32623dbc671026a 0x344057835f04be 0x4dc23c84ab0f6e))) (q (q (w 0x1fa23cc9310ce2 0xd4470081f70042 0x4dc0aa804f008a 0x18fa1a8c9310ce2) (w 0x1ede255835f0042 0x1edc09f824103d5 0x4d405783eb1d86 0x19c409b815506a2)) (q (w 0x44409a413f9262 0x19c423c813f022a 0xf140dc85c68223 0x4405f844909ce) (w 0x129c0aa869d02ba 0x1142258a9e827f 0x292423e83dd0096 0x55408a844909ce))))) (q (q (q (q (w 0x44409f84a71922 0x31e42058a488097 0x12c2e9804f027a 0x129c09f81151922) (w 0x11da025c11102aa 0x24841ad84830432 0x5643dd87b9080a 0x1440aa85f10012)) (q (w 0x4fe3308449096a 0x26cc09f8a7b0d39 0x146a025c1110096 0x8661f586610892) (w 0xfac10c84a715b9 0x19aa025c1110096 0x5743d241118856 0x4f416180f9141e))) (q (q (w 0x32141ef840b0242 0x2c025815501da 0x117c3da42198cc2 0x1bb42ac815d1956) (w 0x102c0908b1b0586 0x624330815507be 0x11c005804b0286 0x50c6598ae48287)) (q (w 0xcc416c4143808e 0x50c0a0813d049a 0x374c330804f02aa 0x12b42f8804f0432) (w 0x112c1e38661017e 0xa6a0a1c3c5059a 0x112c25680bb1d3a 0x1eea0a1c14311d6)))) (q (q (q (w 0x39ac50742198732 0x9044e887848483 0x1444d98d3d01da 0x50e02581430483) (w 0x2fa120c04b0481 0x1e940ae844b1276 0xb9c6d6433192da 0x254451435191d6)) (q (w 0xa9c0e28350812b 0x17bc32b860f05ca 0x3432153c3310412 0x112c16685f113ae) (w 0x16d40f54331878a 0x61c2ca80b70142 0xf7c2118af11842 0x554000844b059a))) (q (q (w 0x50c12083c50096 0xcc415380ec816f 0x30da05bc143016e 0x5540688715037a) (w 0xec3a741438892 0xc0c18a83f10bca 0x11241d588090846 0x2dfa0f5c93f0796)) (q (w 0x2a7a120ca0f05c6 0x2c2c500805f038a 0x7ac06087550592 0x12c3a2873f0216) (w 0x1d0c2e984b50286 0x2de05b8737016e 0x268c6968df508cd 0xa9e636833b0d22)))))) (q (q (q (q (q (w 0xdec1bf8c1d07e1 0xa6c09a42e385f6 0x7dc17589d70176 0x24c4338815505c6) (w 0xf22198c13701a6 0xcc405483f105f6 0xeac15386eb0496 0x1a2c02588e713f2)) (q (w 0x34c19283150606 0x10641e980b7026e 0x239c1d585e48663 0x2dc181868b0096) (w 0x229410b899486a3 0x92c5b3851f04ea 0xdfc1be83510dd6 0xcc421182ad04be))) (q (q (w 0x19c409b815501a6 0xc9418a80b70096 0x1bac094824a842f 0x113c20e80230bca) (w 0xc0c34581370756 0x9d619e8325062a 0x34420f87b10ddd 0x27e410b80ed0182)) (q (w 0x2dc09b8325062a 0xb8c05483f0855b 0x92c1e482fb05c7 0x4dc0aa82ad0846) (w 0x9d419283150ce2 0x85c076833d0592 0x2dc4fc804b11ce 0x1eb40a98648855b)))) (q (q (q (w 0xb244a182a910de 0x11844fa41538676 0x34409a802902a6 0x268c4c184230182) (w 0x1a441e9862b0c1e 0x1bac63682a70d32 0xcf41648275055a 0x239c4fc81370756)) (q (w 0xc0c05b868b0096 0x1aa20a9c21701da 0x15c436f86eb0402 0x92c28185a90b4e) (w 0x1f1c47288ab0202 0x8c215827d0252 0x4061648137089e 0xfb409a8d1511d5))) (q (q (w 0x1e5c3c8810101da 0x8c21588e7067a 0x1e42094c137089e 0x806011842b0f2e) (w 0x55421482e30251 0x97c1b284430ce2 0x396c7034129826e 0x39c06880e1027a)) (q (w 0x19c402581550252 0xdfc1a6815313f2 0x38605b813704be 0x902094c3df0841) (w 0x108406084071ca2 0x85e0948155084e 0xcec0d987570dd5 0x3e4023846d03e6))))) (q (q (q (q (w 0x3741e4813d06fa 0x19c03f801f0042 0x13c345813702aa 0x1ab447589310ce2) (w 0x4dc37288e70ff2 0x20741e98427026a 0x2dc0708421036a 0x85a0d9c04b02a6)) (q (w 0x4d402781b30176 0x3b44fc89310ce2 0x4dc0a980e10dca 0x34421341b3816e) (w 0x4dc0a980e10366 0x2cbc64a40b7816e 0x134433d852f0636 0x29ac2ae8c830aca))) (q (q (w 0x1fe43f38d2f12a2 0x32a409a85bd0f5e 0x58473e893b067a 0x19ac3c883f301b2) (w 0x16c42ca40e1826e 0xa5403a415387be 0x19e40ff8153141e 0x2ec0aa833d0592)) (q (w 0x12cc4b0810b0ce2 0xc6c4dd4075826e 0x7cc352819f0876 0x239411a81c50c0a) (w 0xb94173865d1402 0x22e4475844500d6 0x1c1453580750046 0x1eb4085872f0fce)))) (q (q (q (w 0x1e4407087d310de 0x165c12f83f30cd6 0x27e447380d9077a 0xeac02581371262) (w 0x155c3a74075816e 0x14b450088f9038a 0x1d343aa87530216 0x19ac3a283ab0e7e)) (q (w 0x8b41dd8b1b0892 0x148c09082c30be2 0x1d2c05d8155077e 0x174c25a81430022) (w 0x12c03a80b70786 0x1d405b83c30e6e 0x2de024842080eb 0x148c070ca65061a))) (q (q (w 0x12d4224814389ce 0x54e0aa85d31262 0x384131852307ad 0x6ce03a815509ce) (w 0x7ce13b8ce31309 0x67c03a8c0d02a5 0x1ac1d383031376 0x1d40a987e714d6)) (q (w 0x23ac0d987910046 0x23ac03580828367 0x110c0fb805902aa 0x19c403a8153089a) (w 0xb620d9c1b30892 0x49456281930322 0xbdc2578059009a 0x85c1668142842f)))))))) (q (q (q (q (q (q (q (w 0x54c0d981370cc2 0x50e03a804b02aa 0x1c420a9c2850d91 0x388c71084830e1a) (w 0x54c21580db09ce 0x12cc39789830e0a 0xe8206dc1550b3a 0x20c72d813d0f1a)) (q (w 0xb343c4805907da 0x36c00084e7087e 0x624741804b09ea 0x19840aa8075017e) (w 0x32ac0a181370ba6 0x6ce63c813c81b7 0x26f211ac1b91cb6 0x8d435e8c0b16fa))) (q (q (w 0x10fc16680590106 0x50c025800109ce 0x174c330815500ea 0x352a11ac0db026e) (w 0x139c76284830aba 0x8d427b81530856 0x2fc0c48cab01b6 0x1d40258155026e)) (q (w 0x23546b540db8286 0x139c7628a2719e2 0x1cc0c081e482a7 0x214043804f00ae) (w 0x12f43a9407382a6 0x3634475415388ba 0x18fc039801102a6 0x12cc19586ad1306)))) (q (q (q (w 0xbdc640881d0ff2 0x139c241855b081a 0x1d402581550892 0x1ce27b80db0286) (w 0x29620a9c59d0e25 0x15541a981351abe 0x54c2ae855312de 0x5542968cfb04ee)) (q (w 0x1c1433884f701b6 0x50c3c8804b0e5e 0x54e03980230b3a 0xcf20f2c59d1465) (w 0x17220a9c07302a6 0xa7c30084bb03e6 0x160c1ea81ff040a 0x13ac2b185790bbe))) (q (q (w 0x284436d86eb0e6a 0x7ce011859d0966 0x16740a9842b11fd 0x8c38b81e503e6) (w 0x1e443978705067a 0x12c47381430d16 0x1ce06d807313f2 0x21a0a9c0d10d79)) (q (w 0x80421383150656 0x4d4027807502aa 0x1440a180db02a6 0x21a0f2c93100e6) (w 0x7ce02780dd81ba 0x157445c838d0aed 0x37d41c384891616 0xf7c236833703ee))))) (q (q (q (q (w 0x1fe435688e707a6 0x80619e872f0dd2 0x8410080e715c9 0x8b407c8e5b0102) (w 0x79406081f3027a 0x24c43458135009e 0x4028807502aa 0x36c03981530096)) (q (w 0x1cc0008b1f0286 0x12c0aa814301b6 0x2a46ff407380ea 0x2bc49d842303ee) (w 0x396c04140db81a2 0x109c0aa81f281cf 0x52472d8315027a 0xde4010804f089e))) (q (q (w 0x4dc0258671026a 0x1d403985f11262 0x4d4027808302aa 0x1cc2f889310ce2) (w 0x14ea0a1c15500ea 0xbac00f841101ca 0x12dc0268b0f03ee 0x12c09a81430fb6)) (q (w 0x4dc22789310ce2 0x1cc0aa80750be2 0x50e46088ea81cb 0x7dc18a80db06ea) (w 0x2bc49d84271932 0x24c422780e501a2 0x1cc2f881370ce2 0x155c375407382aa)))) (q (q (q (w 0x91c00781e71566 0x7c1e980a90276 0x55438a842301e2 0x12c47380af01a2) (w 0x3ac04340e58d16 0x404076408782aa 0x21c475833d148e 0xe041ba816901ca)) (q (w 0x27e4473836500b2 0x1d4025852303ee 0x120c039893b01a2 0x3962268c98810f) (w 0x11b42a183f70d0d 0x12cc35686db08d6 0xcec1c3855d0ff2 0x143457386eb06c6))) (q (q (w 0x239c07c80890016 0x260439540eb8d16 0xb0c4fc80eb11d6 0x112407c80a71006) (w 0x16406d813d028a 0x55407281f7010e 0x24ec06880750096 0x1c52043c0af00e6)) (q (w 0x29e0de8809197a 0x55404389310892 0x96c273408781a2 0x14422488770012) (w 0x12c0aa80870ce2 0x98a043c07300ea 0x443b84df07ae 0x1d4025815509ce)))))) (q (q (q (q (q (w 0x2292072c0730cd6 0x1b9414882450652 0x40607680eb81a6 0x21c4fc85f3141e) (w 0x1cc025866b0002 0xb24473810b01ca 0x394025833d13f2 0xcd418d88a88293)) (q (w 0x1a5c2d185570cf6 0x22dc0e2855d0aca 0x23cc69787f90976 0x40416489210412) (w 0x248401185db0dd6 0xb240a487af0f5a 0x1a2c47389f901b2 0x419e8483010e))) (q (q (w 0x394039804b0cd6 0x554073813c8047 0x4d4027804b00ea 0x3944988671010e) (w 0x55406e41018046 0x21c09a804f00ea 0x39433881011262 0x7b44b3808281bb)) (q (w 0xc440fb8681001a 0x1d40aa80dd084e 0x21c09a804f00e6 0x2ec05c80231262) (w 0x37607286710202 0x8c06e80e71d3d 0x19c44988135009e 0x1d4025815501ca)))) (q (q (q (w 0x374c09a4023810e 0x8c2248931010e 0x24c409a804f0106 0x21c01184490ce2) (w 0x6ca011c07502aa 0x7b42b540878082 0x1b2401d8363070e 0x85c0438125050a)) (q (w 0x10fc28580590106 0xb340c48cab0856 0x174c05f85f101ca 0x1cc01181370cc2) (w 0x8e0aa804b00ea 0x844cd80451c09 0x2a8c237835f026a 0x45c1f487090ebe))) (q (q (w 0x24c4338813702aa 0x2bc298404b8046 0x8c09a875b021e 0x23aa039c671026e) (w 0x24c403981130e5a 0x4ea03ac6710046 0x1ca043c0b905aa 0x1fa05cc02306c2)) (q (w 0xc340fb407f803e 0x405d803f01bb 0xb5c0a0813b00aa 0x1d4022807f001a) (w 0x44c02780870172 0x8c0aa804b00e6 0xfe4988671026e 0x1704025c22b057d))))) (q (q (q (q (w 0x17409a811303a6 0x65c0c8805705ae 0x19c409b802302aa 0x1d9202ac03f1262) (w 0x4dc338893102aa 0x15e02a800d0016 0x44c0058aa7007d 0x2e6a01fc0230ce2)) (q (w 0x154006803f01a6 0x15c0aa81371262 0x4dc3388113010e 0x7c4f681550046) (w 0x5540898087001a 0x24c433881370046 0x7c292403f80aa 0x2bc043813d001e))) (q (q (w 0xfc09a810f01a2 0x19c409b802302aa 0x2ca01fc0551262 0x7c0fb800f0436) (w 0x43c06880af1932 0x16409a825f0c7e 0x24c402a803f009e 0x8c0aa81370ce2)) (q (w 0x1f431f818e803f 0xfe00f815500b2 0xb5401f805d031d 0x132a01fc02302aa) (w 0xfc0c780d10436 0x7c224802302aa 0x2c40108522807f 0x2ac04f84e701de)))) (q (q (q (w 0x24ec211844b0152 0x1124011815501a2 0xae43d38d3280ab 0x17c40dc8cdb120e) (w 0x61c0c1818512d2 0x7c0118055031a 0x1540c5403f807e 0x29a01fc01f007e)) (q (w 0xfc25a801101a2 0xfe00f81550892 0x112c27384831241 0x15621183ed07c2) (w 0x139c291832b0271 0xb0c02a80a50842 0x8c0878d690576 0x17c465580bf0312))) (q (q (w 0x19842e9801f02aa 0x260c3284057807e 0x105c2cd84b30e5e 0x24d402b84dd0896) (w 0x15404c80d5014a 0x43c6b482bb0586 0x5542f88cab0046 0x2fc33085d30312)) (q (w 0x1a7202ac01f007e 0xa143e3405782ba 0x27c2ca859d0856 0x2bf404e8cb11d56) (w 0x8c0878055059a 0x32ac05f818900ae 0x174c00f86610be2 0x102c225403f807e))))))) (q (q (q (q (q (q (w 0x6d202ac4e7027a 0x148c25384ad01c2 0x2ec225405580aa 0x2a9a02bc29b09ce) (w 0x38404080010086 0x15c26e85230042 0x154113842301a6 0x8c0aa8113009e)) (q (w 0x7c224803f0016 0x4f401e8a9e8087 0x1d2c2e980bb0336 0x55429184e70786) (w 0x5c40ac84cc807b 0x14433084b50012 0x7c01f80e1007a 0x198417885d2807b))) (q (q (w 0x112421f84db059a 0xfc00f8155007a 0x2b2c1e184b4807b 0x7c011803d0226) (w 0x10c3aa403d807e 0x7c10c8189017e 0x15645f88ea809f 0x15e39381ff1861)) (q (w 0x30402ec0ed1bc6 0x8c192893f0dca 0x174c22485f1007e 0x3040f54073803e) (w 0x2c0768de300ae 0x1d143a185d30be2 0xf2c03981f712e6 0x8c00f84dd007a)))) (q (q (q (w 0x34c70d4057807e 0x50416b800d00ae 0x1cc0fb837f010e 0xf40aa84dd0796) (w 0x112401f80230226 0x172006c01f0ba6 0x137c52a80c101a6 0x340f884e70002)) (q (w 0x2c0aa85d30892 0x44c00f85f1007a 0x23aa005c03f0046 0x2fc0ae800d80b6) (w 0x7c011800b0086 0x4fc35586f68017 0x240ac82d10f72 0x13c2f8800b00a2))) (q (q (w 0x1dfa005c01f007e 0xff42f1401f831e 0xc641498b810762 0x122418589d905a6) (w 0x12cc4c189ff0592 0x10a2011c72f0cce 0xcda01ec4270872 0x238a01fc8e30bc2)) (q (w 0x1a5c24383910b9a 0x1fe4219897d0c1a 0x1f8442b8a61076a 0x17e2021c9191102) (w 0x2414130404f80c6 0x17bc34a865700be 0x5400b82dc80af 0xcc01a8d9c802b))))) (q (q (q (q (w 0x16e060865e8067 0x3ca02ec1cd11d5 0xb243df40738592 0x1f631a88ea80eb) (w 0x23aa03fc49311d5 0x199c56040819a3a 0x2761f18ad8810f 0x23aa04fc1a911d5)) (q (w 0x1a9c3df40a585da 0x2c6329854e814f 0x217a059c53d0c79 0xb8437a40b9919e) (w 0x386035899c8177 0x3963dc8ea714e9 0x39e6fa8c530f75 0x19f2077ca6110a9))) (q (q (w 0x2ec4f441019c3e 0x12cc4b0872f0cce 0x4d606088e2824b 0x4de33380c10ea1) (w 0x100209cc07310f5 0x4fe43a813b8592 0x5063e9886f10f6 0x314a0a4c13b10cd)) (q (w 0xeac47841539bea 0x5763f986d682ab 0x1f04405813b1035 0x39cc0c34171902a) (w 0x65e1b780188313 0x11aa0cdc65b11d5 0x53a0d4c97d071a 0x1be3fc860d00de)))) (q (q (q (w 0x20d44058aff0b99 0x1fe44a88ad71056 0xf9c31284028367 0x6ec444881f1136) (w 0x20820dac7f90c1a 0x6a407484890eba 0x1fe4306814f11c6 0x20a46f3883081d3)) (q (w 0x6ce0d988288353 0x153c19d87250b5d 0x18340dd88151036 0x205431741bd8ff2) (w 0x74e060865a839b 0xc720f2ca3d052d 0x2584459867904ee 0x1d620f3c8bb0c46))) (q (q (w 0x74c0f341eb8592 0x92a0e9c10b0592 0x17c17f41e78182 0x74e0e988ea83e3) (w 0x216c4078eaf10b9 0x1b2441b41f3904a 0x385a100c8351b5e 0x26c20f8c02503e2)) (q (w 0x612036c06d1342 0x3044c08a25044a 0x61a10bc1ad042a 0xc4c5688b4f00da) (w 0x23ac1c8806e80db 0x1fe44be860d0d2e 0x86641483b514c2 0x209c41587c5104a)))))) (q (q (q (q (q (w 0x23ac085806e8457 0x8d603788ea845b 0x23ac06981ad03c9 0x213442f8a6118d6) (w 0x9060e9887a83cb 0x796115822d03c9 0x1c9c185820302e9 0x10b41da81b3167e)) (q (w 0x20d44058daf1052 0x20ac3e28b29104a 0x8ae31285fc8407 0x385c01282c5005e) (w 0x207c104865d11c2 0x91608588890fd2 0x36c1f8840b0241 0x4860b5842310ee))) (q (q (w 0x42c3fc86ad01d1 0x203c0f5885c81d3 0x42c07481eb90b6 0x19ca074c1e50406) (w 0x32c70b824780c2 0x21bc104846504b7 0x213c40989850fa6 0x794101810b01d2)) (q (w 0x304161812081d3 0x2cfc49187450906 0x25f42158c6b0e4e 0x2984104827d0cde) (w 0x217c40885ef076a 0x3a4426882710d6 0x13a411f40e983ca 0x94c10788eb0b06)))) (q (q (q (w 0x2602090c235020a 0x304475823f1672 0x20dc2ce8b770242 0x17bc259866f1422) (w 0x8b43e28825106a 0x352c23188e28243 0x15d42b88625116a 0x17242fe86830a66)) (q (w 0x20dc2ce82cf0ace 0x183434b87050376 0x36bc3fc872f167e 0x1f1441288351016) (w 0x1bfc41041e59056 0x1aac41042038592 0x18c1018a0f0036 0x42c1228e1700c2))) (q (q (w 0x1434074812103ca 0x4840f2810b03d6 0xb2443640e98a1a 0x17bc33788271582) (w 0x2044757886c8243 0x17bc337812103cb 0x3a6074882710d6 0x1cfc070c0e111d5)) (q (w 0x1d120f5c22d01d2 0x3860f580e901c2 0x20d46d78a751051 0x19ac21581f103d7) (w 0x7aa101c0e101d2 0x44453a41eb8222 0x21ac42f881104fa 0x44607080e90406))))) (q (q (q (q (w 0x56a101c52708c9 0x23ac39f815b80d6 0x9160748111041f 0xabc22482090405) (w 0x80e0858de30cd6 0x914101815b11d5 0x38608880e101d2 0x384475815b0e89)) (q (w 0x38600580e90222 0x862074c22d1069 0x446116882b0f8a 0x4440adcd130469) (w 0x224c68a87d08223 0x2134530842b11d6 0x5d2088c11110be 0x2cfc393842d0466))) (q (q (w 0x1f144158a610366 0xed4185880b106a 0x6d20bacdaf1052 0x10a0d9c7e903ce) (w 0x1cd41e981bd1a5a 0x6cc57f824b0846 0x27fc38d842b07f6 0x385c031810b14c2)) (q (w 0x1cbc35a80250182 0x3702021c7f90d5a 0x26144098b3f0c4a 0x1b6c02187d310de) (w 0x385c01284b300c2 0x10e070811102ea 0x1a6c356810110ad 0x1fe400981e70192)))) (q (q (q (w 0x214470b802513fe 0x10cc21688250f96 0x213c4078a2b14ea 0x4440218d1310b6) (w 0xc0c453404381c2 0xb2416384271b02 0x10ac219842d0182 0x25f424f8b3f0d2e)) (q (w 0x9f441387f914c2 0x21ac42f88110e0e 0x3840888043109a 0x288c5bb819c8087) (w 0x20ac418833b106e 0x143411a87350216 0x56c01d85ef0cde 0x10c25980e90db6))) (q (q (w 0x2ca074c12101c2 0x17fc39380190196 0x20c46e5833b0e4a 0x20ac41a880b1b5e) (w 0x18ac0dd86570cde 0x12cc36d87350bde 0x152c34f83da8167 0x44639283f70203)) (q (w 0x1b3c19d8d2d0982 0x2cc0858e1700c6 0x18ac33781bb0e6a 0x1b6c3fc86ad0bde) (w 0x79443540b38966 0x3a42f7866f104e 0x48405981f28243 0xec07485ef0cde))))))))) (q (q (q (q (q (q (q (q (w 0xee070850d0086 0x17ba021c06d11d5 0x1b607088eb042e 0x1b401d820f03d5) (w 0x2cc0f8803a8167 0x1d1403583c08167 0x9f424f88eb0182 0x2cc413886b1022)) (q (w 0xee005803b00da 0x1b61d6849509a9 0xa04302842f0d25 0x3864a280b380da) (w 0x3a60e5853d0c8d 0x486648815f09c9 0x228a0adc4471bc9 0x57e444881f024a))) (q (q (w 0x23aa0bac2c5032d 0xb2443d419d847e 0x6ce39786671582 0x19ca0bac1751b95) (w 0x1a540dac06100c6 0x2a9451a8332837b 0x92c27182691842 0x5a437d41cb89e6)) (q (w 0x11c473b86e682d3 0x2b020f2c34f06b6 0x26cc21380fb026e 0x142425383110f32) (w 0x32ca09bc8350076 0x4dc23e80470082 0x17cc0f28e770dce 0xb240cd40478076)))) (q (q (q (w 0x11dc45180f90836 0x794023864308fa 0x11e01d85f3106a 0x129c4d98921106d) (w 0x3e411a41378906 0x79609b819b88fa 0x2fc06082851835 0x26cc372842701f6)) (q (w 0x129c32183110012 0x7940cd803b0a12 0x11e01d85f3008e 0x38a40c38181199d) (w 0xd3c1ad82cd1cee 0x11e01d85f3008e 0x112a0afc15f1069 0x139c2768b6f07e6))) (q (q (w 0x1cfc2e586c50d3e 0x1be416789b30c0a 0x1f9c59f859d0856 0x36bc09b88370402) (w 0x17cc22d882b0f8a 0x14fc023815f0076 0x3ec09a41378a1a 0x190c1888009084e)) (q (w 0x4d601d8509094e 0x1834317806115d1 0x4b43fc8a010506 0x26cc07d8759102a) (w 0xfac0dc419b8012 0x30429384490846 0x6c648827d16fe 0xec2f9853f0336))))) (q (q (q (q (w 0x203c092885c8337 0x4dc09a819b10a2 0x14fc023815f0be6 0x4d6105810c808f) (w 0x125c02381cb0075 0x11e01d804709e6 0x16242848451179d 0xec2f9804706aa)) (q (w 0x1dd411440478016 0x28f208ac11508f6 0x82408e4137883e 0x57e41a881f0f32) (w 0x66e02384f10339 0x56a0cec3f30a99 0x77c6b3415b835a 0x1cbc33380fb058e))) (q (q (w 0x79606581508397 0x13e34a804f11c5 0x128c252864304fd 0x129c4d98ac083d7) (w 0x1a520f8c72f0cce 0x163c02f89810182 0x361c07c847b03f6 0x7c447581ad00de)) (q (w 0x2c01d819b0be6 0x21e397808680df 0x238c3e281351049 0x49c5bf87270d2a) (w 0x66e6e58242826b 0x420afc9b302be 0xf741f581150896 0x109c27384230622)))) (q (q (q (w 0x304293816d0892 0x6c04a827d026a 0x183c367815f094e 0x116c39785ef0cce) (w 0x1bc2f980470076 0x69400182128037 0x17f431c864b0032 0x36bc41b8cdf16ee)) (q (w 0x20ac3e288351016 0x1f9c4aa801b0a1a 0xe037872f0cce 0x1f04118808f0cc9) (w 0x72c08e8723102a 0x26cc59f8dcd01f6 0x17bc30787f90c1a 0x149c22486f0826b))) (q (q (w 0x25413e849f0182 0x6c00181350532 0x1bc2f980470076 0x6e035830e8007) (w 0x252035c5071211 0x38c001406f84fa 0x7ac0354095808e 0x17cc01d80950cd6)) (q (w 0x1aba001c00b0006 0x9dc38c403b858e 0x295451e8ad3033e 0xbc07440959382) (w 0x184c33a8344826b 0x57e33e80650e4a 0x42c32788610bf9 0xc0c4fd89ba834b)))))) (q (q (q (q (q (w 0x17c3f38a6b007a 0x7c649c896a83d7 0xa419a87250cf9 0x17c1c4897b0752) (w 0x80627581e083f7 0x2064104827d02e9 0x1cbc333887d0fba 0x23aa0bac7e712aa)) (q (w 0x17c427838f0642 0x260c2be86788407 0x199c33488f712ba 0x185c4b6420b8592) (w 0x17142e4420f86ae 0x1c1438b842d0866 0x167439788ff0dd2 0x20d441b882f0a5a))) (q (q (w 0x6e2109c82b0f8a 0x228a10bce8906ae 0x7fc6714219961a 0xa14768876b0453) (w 0x204c30782770506 0xb241d785ef167e 0x21cc43d859d0a5a 0x39f4414886f10f2)) (q (w 0x1872116c0030a7e 0x28a42af823395c2 0x225444d89f5047f 0x1c5c37488890fd2) (w 0x1f8417942458e5e 0x16745bb85e908be 0x1c5c10c82c9048a 0xc109872f0cce)))) (q (q (q (w 0xfdc3544213845a 0x24845bb836d0cee 0x199c3828a6b0db6 0x1f9c25982c91222) (w 0x21cc43d859d0e5e 0x20a43e9886f10f2 0x8b410989c710ea 0xc429e42138006)) (q (w 0x238c0a78d9d0026 0x4ac10682a1053e 0xb143028ad50e02 0x1f9c37c87f90c1a) (w 0x4ae2938d288063 0x183401d828d15d1 0x83407442198ff2 0x4740bd802f0026))) (q (q (w 0x183401d872315d2 0xee2f7860f0ff2 0x252074c42b0e71 0x39dc06a8e2503d6) (w 0x183409588210372 0x1f9c53589550ff2 0x36342158897106e 0x51208ec4f711d6)) (q (w 0x2bc06f8c990a46 0x4ae0b781b9019e 0x6844fd864f029d 0x4740958821183e) (w 0x23ac3aa85fd1b1a 0xb141708a190856 0x183427b82c31366 0x20dc3f389550ff2))))) (q (q (q (q (w 0x4763f6888d112e 0x7fc73989270371 0x23ac76887790eaa 0x9dc14182851042) (w 0x14fc08e8b3f1b96 0x1cbc33388a30426 0x20dc00185ef0c1e 0x15842bb411d911a)) (q (w 0xc6c2d0412b86ce 0x286467d860507fa 0x1cbc38282c505c2 0x2bd43f6888d106e) (w 0x29ac44b889d09d6 0xa0c0d141458fce 0x4ac0a28b3f1b96 0x13ac5928af5003a))) (q (q (w 0x1fb4668811d113a 0x29ac36d8897111a 0x1f9c25986670dd2 0x47645180030e5e) (w 0xa0476881ff1a35 0x17bc30788351112 0x1b9c29f8b3f04ee 0x3942095c8eb1ce6)) (q (w 0x2e0406f865d0906 0x251406780af040a 0x39cc373812b0eee 0x494004881f02de) (w 0x23ac444853f0076 0x1cbc38b86670ea6 0x2be41a82c9167e 0x16842978e4b0a21)))) (q (q (q (w 0x2e4c51486770b46 0x226c2af84eb0862 0x182c47d86df015e 0x225441a82c91156) (w 0x9c2057c8890fd2 0xf4c4dd86d9033e 0x34c37284230606 0x172413b8daf1992)) (q (w 0x10ac3828a6b0df2 0x23fc39787e70a5a 0x3b42067c59d105e 0xa6428082c90452) (w 0x17bc307803b0012 0x2cfc141827d04ee 0xb2439787170bd2 0x2fc2af80af0b3a))) (q (q (w 0x2cfc38b82850bd2 0x33c164859d0e5e 0x4740018213015e 0x23c10286648077) (w 0x1c6a057c8e30cba 0x1c22067c3b50722 0x1e6c73e887b094e 0xec720883701f6)) (q (w 0x269c0fb40df81f2 0x290c11b411d8b2e 0x7541e9839c8257 0x1fe4356805f1382) (w 0x34b20a2c7e714d6 0x227422e86290222 0x21744758061028a 0x21b470b80130fda))))))) (q (q (q (q (q (q (w 0x238c06087f90d5a 0x21b470b81eb112e 0x228c44b88e30182 0xc01d80df106e) (w 0x2234123885c8223 0x5be4368e170fda 0x21402c802103ed 0x5ac0b785970106)) (q (w 0x1e6c3bc875515f6 0x44441081cb018e 0x238c02f80130182 0x37c01d886d1c2e) (w 0xfa44e04021906e 0xd5c0e0896c8107 0xd5c0c284e2810b 0x3040414111943e))) (q (q (w 0x15ec52481848107 0x11cc0e0896882df 0x53c02f808306ae 0x1fe4471860d0182) (w 0x8406f803b0006 0x10ac2418ada8043 0x12041cb110e36 0x188c4b086790462)) (q (w 0xb2445988bb05de 0x4ac47540058216 0x1af474b814f00be 0xc12980050182) (w 0x8416488890a7e 0xe2441a886b0216 0x77c59f40df8076 0x23c5ee412b903e)))) (q (q (q (w 0x2584333867913d2 0x6e20d1c6230c42 0xe941ac834b09f6 0x53c02f814709f2) (w 0x216c00280c10346 0x222401d853f01be 0x21ac085812b04a6 0x1601088350592)) (q (w 0x1b0c27789fb0a25 0x1f9c53580630bee 0x19c22a81fc81bf 0x1af44c981dd1b1a) (w 0x1cfc06f81510182 0x1834535852d11d6 0x20bc41387f90fce 0x19e1c4853f0f8a))) (q (q (w 0x5b4273844b0e89 0x2e40698afb0892 0x2cfc1428b0d0ed2 0x403382c90216) (w 0x1cfa000c9250712 0x3544b688eb1ce6 0x18dc2ca406783d6 0x8941f68893145e)) (q (w 0x2e44758d930372 0x60008d13161a 0x3044758145029d 0x209c3fc88e30c1a) (w 0x40398389105e 0xc01d8021000a 0x1834033814e81bf 0x441788250ff2))))) (q (q (q (q (w 0xc00080df00e6 0x601d80050042 0x337c56a81a10bed 0x20ac3e2882f104e) (w 0x2ddc4e28eaf04fa 0x202a033c72f0cce 0x2ddc41587c50456 0x1ce010872f0cce)) (q (w 0xb2475781cd1401 0x2ddc29f806100e6 0x53c471872f0cce 0x183401d800500ce) (w 0x8400180010ff2 0x13e4185882880e7 0x7dc1a583a50756 0x202c063876315f6))) (q (q (w 0x30401e830d104e 0x23c017839281bf 0x197450082850f82 0x37c16489e91d5e) (w 0x17c009807303e6 0x183403388e3029e 0x439787f90cce 0x1401d80210006)) (q (w 0x162fb8ad48003 0x20ac2af86d51a3d 0x1cbc3338b771062 0x19e4138109106a) (w 0x23ac1d58d730e7d 0x344c2af852d0aee 0x20c4417883500ce 0x402033c72f0dd2)))) (q (q (q (w 0x1304392846d091a 0x4c35680610676 0x238c3fc860d029e 0x1cc0f5882480e7) (w 0x19c471814f0182 0x1fe4259860d0db6 0x20d441788271062 0x401080030f8a)) (q (w 0x1ec3a240018076 0x11240b680f101ea 0x2c3405c4067924a 0xa143b480d300ce) (w 0x42c4358b3f04ee 0x416480f30592 0x10ac01f40678042 0x3ac2039c48913b2))) (q (q (w 0x204203dc9c50216 0xbc009867d0766 0x53c0ef817d011e 0x1ec471865d1402) (w 0xb244f4893501b2 0x199c3fc860d0002 0x603380210e5e 0x20a466484a70b85)) (q (w 0x1c242398b0d01a6 0xec00080f9106a 0x10a40428314805f 0x17c1f484731536) (w 0xbc471814f0182 0x401d87f90c1a 0xd6c3c3402f8006 0x19e3cc86e70952)))))) (q (q (q (q (q (w 0x2c342d98285167d 0x1d7c38480d300ce 0x3e41f4850508e6 0x140c28085e880cf) (w 0xc07d806680f7 0xbc16480010076 0x8c407040678042 0x18844b086b50552)) (q (w 0xb240a68c1b0c46 0x2702042c7e91112 0x94c1c480850182 0x166c344408587d2) (w 0x1bc42cf84830856 0x391437382651202 0x216c1ab811109ea 0x2161f482c9010a))) (q (q (w 0x13d42cd87ff06b9 0xaa40ff84e30b2a 0x3661f489611306 0x216a06fc3891381) (w 0x1bc432180df00d6 0x364311814d0182 0xfa4164808510f2 0x23c03d821080d7)) (q (w 0x238c32e87170506 0x94c035872f167e 0xc01780670592 0xbe00080210076) (w 0x1c9c34a80930219 0x202c3e284b9024e 0x1b42033c8250182 0x372c18186671162)))) (q (q (q (w 0x129c32189b3110a 0x13d413281f900ce 0x11cc3848aa309d2 0x116c00183e9092e) (w 0x202c41a803b0002 0x238c07c802f1b5e 0x2424255878480cf 0x97c414834f1196)) (q (w 0x1bc43b1842b0892 0x13d403380c1018e 0x8401d8003092e 0xbc6d7880b0002) (w 0x11cc06886e680cf 0x13d46e680f9129a 0x125c0e58eaf03be 0x199c1648b3f0056))) (q (q (w 0xb2459f89350e5e 0x84000802f00ce 0x372000c0030076 0x17c060803d15f6) (w 0x867208e25029a 0xbe12f8a6303ed 0xee07c805f0c21 0x362a000c00b0001)) (q (w 0x16a45c8403d8ac2 0xf42d040678506 0x204c12d81bc807b 0x1f4c437884f10be) (w 0xda4250406b9052 0x1cbc37440858d62 0x82c560408f89fe 0x209442e8ebd0592))))) (q (q (q (q (w 0x217a049c707076a 0x209a06cc8290482 0x3904560830b0592 0x37639782350cce) (w 0x19e2049c0d90126 0x183c412885d0412 0x201c38385ef076a 0x386185883681bf)) (q (w 0x96c47140f1904e 0x21b43f688211c82 0x108c4ae846881eb 0x135406080bd0d6a) (w 0x42c244808b141e 0x32c13c81a48203 0x204450781bd167e 0x3d416481010f9e))) (q (q (w 0x40207ac0f1011e 0x3d4426885d0592 0x24c03580df01e2 0xed40e9885c8127) (w 0x22b206fc7071bbe 0xbd418d832316b2 0xb2404340f58cea 0x36406f80dc810f)) (q (w 0x217475e8c5281b3 0x1206ecddf076a 0x18c0f240059702 0x6a40f384be81bf) (w 0x25744c180df000a 0x1ad435b866f0c56 0x202c24484d50d7e 0x20ac3e28837104a)))) (q (q (q (w 0x1bcc125881a800b 0x203c06082c90912 0x40608581951042 0x109c1e98303054d) (w 0x22743bc844f0846 0x9406081e7018e 0x404185885d0616 0x6f2002c0dd000a)) (q (w 0x37641388610f9e 0x16f406e81e70291 0x204443087cf0002 0x14426886d104e) (w 0x1606c80010126 0x21ec01281e7027d 0x20a43e9886f10be 0x42de8093000a))) (q (q (w 0x24e1458ace800b 0x38206ac0d50d79 0xc5c18a40d99bbe 0x4c00384270cf6) (w 0x6ec21584850182 0x25f40128e1713fe 0x1fe41da860d11e2 0x42c2de888d0fda)) (q (w 0x22c4a8805a81bb 0xb2424483b50e36 0x16e06c810b01ba 0x16c045c07310b9) (w 0x400280d90216 0xc6c2ea804e80b7 0x40c059843d068e 0x3d407986a3020e)))))))) (q (q (q (q (q (w 0x21b416489e900da 0xfec43087cf0b7a 0x1fe434b88f112fa 0x1ba435a86670a7e) (w 0x14ac5e440d98e5e 0xb2447c8b9313d2 0x364433886d01bb 0x1cbc47886670856)) (q (w 0x209c4328707109a 0x16000800500b6 0x16e7308a1d0a91 0x4e441440d980be) (w 0x3c2002c0050172 0x1fb412340b99bbe 0x8c0098821111a 0x22c08580251c2e))) (q (q (w 0x2ac2011c0b90216 0x10ac34b80c1048e 0x23c43fc81bd0196 0x2184383884d1022) (w 0x1405c80230f9e 0x25b2002c00500d6 0x23ac1f581ad144a 0x144128eb906d6)) (q (w 0x961f4836a8047 0x56a035ca2708f9 0x23ac0d685d7144a 0x17c3c5408b8002) (w 0x6b44d7899d026e 0x1404583b511d6 0x22c043885c8117 0x3ae41b540878046)))) (q (q (q (w 0xd6c0dc408b87d2 0x2c1c50f89bf03d2 0x21c04540e189e6 0x4ec42e408b800a) (w 0x40642b88510f96 0x8c04380e10116 0x8e00280010b7a 0x18c57b82ab0a95)) (q (w 0x10bc061815111c6 0x10d44188bf70cee 0x25b43b180290f3e 0x20ac27b893901d6) (w 0x23c4215897d0f8a 0x1be43fc860d1bbe 0x12cc47586db0fce 0xa3c50d40878002))) (q (q (w 0x1814287803c8117 0x1e7c5e884351122 0x23ac07586b30ee2 0x3bc38d842b07f6) (w 0x13dc2de887d0fba 0x1ba435a86671272 0xe54530403d8e5e 0x1a5c34a80c1076a)) (q (w 0x10d430140c38ff2 0x1f843b9889d17a2 0x1c027842e81df 0x37433b87ed0ef2) (w 0x10ac07580ef09d6 0x199c1da8a6109fe 0x1e394872f0dd2 0x184003879f0371))))) (q (q (q (q (w 0x24e427b80c300c6 0x21c01e84b30db6 0x23ac00080050046 0xa845ec826e800f) (w 0x27041e9858703fe 0x183434a814f0182 0xf63f386f90ff2 0xb2407981030cf9)) (q (w 0x13ac01e801510ba 0x1f34014879f10ae 0x1f2c412885509ee 0x1c00288eb1272) (w 0x120c0b740078046 0x12014c3e9097e 0x8da012c007004a 0x9a40fe404f929a))) (q (q (w 0x13d458984e312b6 0x11cc55184b9009e 0xfa433680d508f6 0xed4014404f80be) (w 0x3e41f489c10182 0x9402780d909ea 0x41f480d50fca 0x23ac0028023000e)) (q (w 0x32442678de48047 0x215c2418e3504ee 0x217409d8c5313d2 0x20943e5872f0cce) (w 0x16f4003802310a2 0x20a2003c001000a 0x3832011c0070366 0xa643d80258246)))) (q (q (w 0x21d44e3803d00be 0x1447581f10f3e 0x8c439882909ee 0xc40794023800e) (w 0x6b4512896a8063 0x166c44383ef11d6 0x260c4fa85e90906 0x2b04333866911ee)) (w 0x21d443d867f0592 0x1ec82901c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,136354945515551),(2,8265123243002826063903),(3,67707446794747744633487391),(4,1277980),(5,33),(6,102814068252702),(7,98967590600851),(8,9799073930),(10,517972787932028935),(12,11438305440069220491314),(13,8523382166934332498065),(15,136349240868978),(16,47524322927173176864289217142262595615),(17,67707446794747745841446943),(18,639579874281742439),(20,8264780919398065823840),(21,120408737988662),(23,954876934147481750),(24,2040686985660297481755949259797785149645774874),(25,58830448975883),(29,1058466322847064079),(30,5050891987315342191343531188813856),(31,7969407821038171185178),(33,8634116677870653202546),(35,1117021915707818015),(36,14161666199),(37,465521978768795551508016021619),(38,936862535705043083),(40,10469916705),(41,136901479784562),(42,842273196212314227),(43,6456608151267786874902),(45,1058446529827037326),(46,12550774955),(51,14021218918206747934773),(52,842273747042017394),(53,1058470171944501402),(54,12987070831176561827872),(55,1117021362931048503),(56,113259563843727),(57,4612122917621169643546),(58,562982392705581081),(59,102816619135090),(61,208915598712892),(62,1441254696504721440),(63,129208119943282),(64,127005942538418),(65,106394143082153007930531872),(66,67793143044010040792688822061474480142),(69,9187316318855106994291),(71,6778789967),(73,136901480063123),(74,59487618305387948867791863697111933031),(75,8633639236378512916532),(77,102816619053134),(78,1121520566727778418),(79,15503532199),(82,129208052793517),(83,2535548817784198423390265721225241),(87,284756434395002848873172688922),(88,1526775254897754184),(89,7139717695721933848829895180025881),(90,123155436953696),(91,118761148956823),(92,8043708259921694244896),(93,94904920068321883453857847),(94,119309226369078),(95,15100739608),(98,1008919578443186230),(102,579423646312085170754906849436),(103,3925385819705525377156455075451391926396510235),(106,1035941176275001458),(109,544758906659244802677180358801),(110,792356888744470835226753851424),(111,10551893424771143294983),(113,1117021365952176243),(114,9150404769024338821150),(115,8265123183070919524382),(116,119305132630072),(118,12214255649),(120,8043618138999738548256),(122,534985032062155693550524029840168015487052),(123,75263159303789047847223432),(127,68723436617760),(128,70729761046508807737794592),(138,990912327967809675),(142,954876934147416206),(144,71032509456153477731557530),(146,37783175091530654948974624),(148,118761551609970),(150,102266795655222),(154,3910903417103307628550),(157,309521281802273096545469743136),(160,70730425129295462489612320),(161,113813212446865),(166,1288047087694594070),(167,1288047087694594062),(168,1288047087694561294),(169,67707889241838654842994718),(170,114905475383328),(171,554663030772336848386302378015),(173,69822329100303203287777395),(174,8265069172313534234654),(175,17614116836565684591598752830926700550),(177,986388384489627702),(178,9150566911256583331915),(179,1504313881341321286),(180,1058472920723611850),(184,579412160151347907671460593696),(185,67707520446599011442475144),(186,69519949787682791498407968),(187,9799024675),(192,11208376458),(193,11476811914),(194,12013682826),(195,15234908298),(196,1058470718747066513),(197,11342594186),(198,11611029642),(199,12147900554),(203,767553655654936990042514931746),(204,9150539939142346096754),(205,96720780729011948264849440),(206,7858763388694756229154),(211,129207784415402),(213,11476983951),(215,127007821758663),(216,136905641050262),(218,247611886318976961277103169551),(219,13893066891),(220,15771779210),(221,10551947481160811274251),(222,247611886318976961277103169558),(223,1117019716349010086),(228,163831125205002),(229,265742616732360733),(231,113811198943371),(232,15772000427),(235,837769598262763635),(236,7748465774756885626994),(237,1414163272303001611),(239,18136064266755552825303066),(240,7505377983706775189520537713655858),(241,517946396431958042),(243,129208119345175),(247,1941645),(250,9799057546),(251,14228750536),(252,1035948325114331290),(253,38884340954569406796267696363101347846),(256,7505377983706775189522187048247346),(257,7342786935925309054956976483131407),(263,8670956116773820407866),(266,15975668589028874379286),(267,129207784661199),(268,32040223834343382504955933),(270,1121520564580032626),(271,1121511768084078706),(273,102816619585650),(274,100617327632498),(275,1013430326775996573),(277,30225174866419711819833354),(279,1053956124540297330),(281,1010270297844447314020462764125),(283,9799024655),(284,2028481148540296019733353320390682),(285,1116995523670302840),(287,7464236251496202215465123137732640),(289,6715159841614288355382),(291,2028436572725059266782029164961798),(292,1392782),(293,129208119640178),(295,13892706334),(303,14564294809),(306,1058466322848104562),(319,8523382169133691535474),(324,15772115086),(331,14094090329),(332,123707273224246),(357,940943845724080294949532033122),(365,12685099164),(366,517972787932479526),(380,8264983614367116034109),(382,136904701427881),(384,16711885004),(389,563003285842821152),(403,13873068562593222656030),(406,1072090532096617398152890499104),(407,1117019716349190259),(414,15033401377),(417,118761350357193),(427,14698537099),(431,121510733349021),(432,12550758539),(437,66196436693304502038814734),(440,1441281085924638752),(441,113813212414094),(443,129207784546474),(449,1053962164874338334),(450,1630371791766110250),(453,58830852063262),(456,30512035821975053840924863109280808301809214152731),(457,16321753051493542756696070),(459,12322888955435275247623),(461,71334740857013389673750668),(463,109412398879115155631464527),(465,8043708210992822616093),(486,123159329751184),(487,932325396946477086),(488,13892706443),(491,10469253151),(492,1522266157712302098),(497,120410819158130),(500,14698569842),(502,14161174642),(503,120410684416114),(506,12765561280206480253002),(511,3689583020615439302662),(512,309521281802273096545536852000),(513,960673812940915499691307376719),(516,98968060395688),(519,1040451924539949206),(521,121508719665298),(522,1116976276981882910),(536,68726658138172),(552,1013431426891784399),(555,98967791960232),(556,842273747646120104),(566,1558295504352788506),(569,120406859235442),(575,986403780672307293),(581,1040455772629311603),(587,1017933924792713330),(589,1008909132612509726),(590,62266542718689726740455502),(591,2176968032515577339926),(600,4612203964823819771929),(601,416),(602,10470162465),(607,29319845686869884500394006),(609,114856586921469712085499964),(610,1032512722968162813316231036954),(612,109416420787301503696896074),(617,1585320401323098144),(618,1585320401323032608),(619,1585320401054597152),(620,1116992767172804638),(624,98967590625448),(625,124259512238194),(632,15705333875),(633,129208120270962),(634,15705358563),(635,15436898419),(639,202316918300751),(643,1013430327245922507),(644,123709890977992),(653,118761349914771),(659,1013393482733314071),(666,1621361843598311496),(667,1787947744971800582),(672,129207784399023),(676,810744151738220686),(677,1841990940500246534),(678,3689785710090689871906),(679,1747451636638908488),(691,1842040973782655010),(692,1058458625931321514),(693,15906717868),(694,15906472108),(695,8080516178031825715357),(701,124258908258418),(703,851283145655648413),(706,824256599820648586),(709,134705409581170),(710,616567892599378012461369319538),(711,124808731189362),(712,134155586912370),(713,134155586650226),(714,134154512908402),(715,116562259992721),(716,777456570030584209828567138310),(720,1837523629186318408),(722,6936818044912748806259),(725,13724918087124272185396),(726,12684992654),(727,1751918947952836614),(728,136905641074802),(729,10201333784),(732,1117006518786801784),(733,136355885252788),(735,74961887160650264221007992),(743,8633913996644156039340),(748,63140865398124028221031242144504447048),(754,481935193277063238),(755,124807120396443),(757,6899915544067912818842),(759,432),(762,4612176956971091918882),(763,14942272545964605792262),(764,15089702383366206349318),(765,261232419095527430),(766,213311967100962),(770,224856839192610),(771,37782879903088682245521440),(772,4612167953620597448730),(774,3514655),(775,3547451),(776,1058466322848104590),(779,1058466322848129171),(780,8523350638987691802726),(781,1058470169796780186),(782,15053106169082507141192),(783,56523849355593576647745559),(786,14351814606019314769930),(787,23879015370781403396653070),(788,1053962167894270027),(789,3547423),(790,120410617364555),(791,477436539572674570),(792,8634062628074497925258),(793,986405429805555859),(797,129207784276138),(800,3186987),(802,8265123242996853375006),(806,66499000698578620929720463),(807,14351832620417824284678),(810,842266599142613106),(811,3547447),(814,32989308665882),(817,9150404784419448447030),(821,15503917263),(823,3547457),(824,15033663521),(828,11585118278274758623263),(829,36271464338120168576712728),(830,2877845207782632013830),(831,128657893728352),(834,136904701501644),(839,136904701657289),(842,17594266599438),(843,3514703),(846,9799024670),(848,37782621648639761320222746),(851,37782621648672199597858850),(854,3514715),(857,126453636218982),(860,53332488683552),(861,136904701649103),(862,1035941174060408946),(864,1116992772810178592),(867,579423645094464924205984432159),(869,13892722831),(870,1058459725644046478),(874,450391852064268298),(877,3416427),(878,846779546028187762),(879,3481963),(880,927844338112880718),(881,8117553783015648411762),(882,118760544854169),(885,128657893703713),(888,120411019985010),(892,3449203),(897,128652659474538),(899,981897974974726225),(900,120960977158258),(901,1017933924523991154),(903,8634085152673194016782),(909,1585320401323024416),(910,7342497225312352008643820904333318),(911,4427691511732232421410),(912,517972787999858726),(914,409868250168680467),(915,30790016974870),(919,413),(920,752164366870962246),(922,1630431714076123171),(925,309521281802277600145097261090),(928,1288114707726852110),(941,102816350814322),(944,1441255792728006688),(950,1017928977057505394),(951,73752740110732029506781277),(959,1116991673433407602),(960,9664176187),(964,1117016966630621298),(967,18438295717155610491609113),(968,126458870415393),(975,1058470171944280203),(976,118757658902675),(993,100065357152310),(1002,103915862720668),(1004,13356005718149586182223),(1007,842272098311438490),(1011,420),(1013,124259646742642),(1015,98967590600828),(1020,428),(1022,846779546565206170),(1024,846779546028163186),(1025,127007485812883),(1027,927841585306673206),(1028,123708346933398),(1059,124259109585010),(1068,136904366006386),(1090,120411020378226),(1104,124259512262770),(1106,6863013045421294633075),(1109,424),(1110,827043686533867342118183862342),(1116,1117019166458323040),(1126,8080606234080112173199),(1131,8486484160886587252763),(1132,10551974489564368805902),(1133,29319698112917294823981078),(1135,563003285037121565),(1137,17594266632214),(1140,73752592536779443454320793),(1141,174),(1142,1098981675721973874),(1143,6368958897915805418672945803722770),(1144,53332220182560),(1145,68723436568618),(1148,68726658236496),(1149,3481959),(1159,134155586986098),(1162,828762947018973298),(1163,68727262249052),(1166,846779546565165170),(1168,563016481593065532),(1172,101167352135703),(1176,15033565217),(1179,1396182408629731366),(1180,1035948324644380819),(1184,129758144094347),(1192,3514721),(1193,3481935),(1199,1288122954064060442),(1200,3416379),(1202,86322065391674),(1204,9799024764),(1205,123155101335648),(1206,102264380407866),(1211,68726658187306),(1212,15503646890),(1213,8634058125027579117706),(1214,53332488618016),(1219,262466865186225991416331452422),(1221,102816686727334),(1224,93460636098586),(1225,100615381467274),(1232,8634058125027579355278),(1236,108203104070562660382826534),(1237,1017933924859535474),(1241,12483526717),(1243,128653330300989),(1244,37782879880570134554337340),(1247,1121520564311597170),(1249,1053905541636317214),(1251,8634112177563386011744),(1255,8265123215508995563547),(1257,102816082436235),(1260,563003285842886688),(1263,123159933321309),(1265,15906513068),(1268,1441220604195176480),(1273,15772115115),(1274,1711436585058926652),(1275,1032495794575179479080858001434),(1276,123157785034785),(1277,319503),(1278,1873550777474736160),(1281,102816082665614),(1286,136347294523422),(1287,517946946456313882),(1291,1117021357562339383),(1292,1035894442466934840),(1295,1017933924591100018),(1296,1711436585663029340),(1297,1630371791766306890),(1299,129207784677578),(1300,15089999661078417784864),(1301,1117005969499996217),(1302,68727262240860),(1304,1121523865061097589),(1306,129207784136843),(1307,1058466322848465038),(1308,129207784038539),(1316,1053963273782313099),(1318,120410080764051),(1319,1121523315976560841),(1322,8486484171884925698163),(1323,120960977428627),(1328,53332220174368),(1331,9150427334305368850546),(1332,120408268431474),(1333,3449191),(1343,1360014),(1344,120409073991835),(1347,124255217016946),(1349,1053962173465305238),(1350,842273747041992818),(1351,1121511768352768114),(1352,9187320821353880305778),(1354,1040451924406165709),(1356,1058466322915647686),(1358,11409866894),(1361,120410617782426),(1363,6899902032168378056819),(1364,100617461899411),(1367,70730646958599258543751206),(1370,563003285842837578),(1373,1441220603993653277),(1374,15503655095),(1379,8634112118189757710366),(1383,101167352160403),(1387,12986944727088460570656),(1391,995408780903792754),(1392,1657384043413250121),(1393,124257364500594),(1394,1035946675645563080),(1397,104576695564619044209549341),(1398,8670811983991410868338),(1402,1612355193965133894),(1405,117108257243250),(1408,123313975794438577060413468),(1409,950359589014364275),(1412,287),(1414,991329),(1416,1585320401054588960),(1417,8634062628074497851506),(1419,517973337956999210),(1422,70730646877534465519370282),(1424,1008925625757204537),(1425,65289816507440175504367752),(1426,13208413755560050876454),(1427,128655344214185),(1428,8265069188805604884512),(1439,4026990624),(1440,842274297670189194),(1443,14020088499304430796829),(1445,102816619585687),(1457,96722330548270654896406560),(1470,136355885252797),(1472,14020966716625668972576),(1475,102816619479187),(1484,63779392602162),(1492,130306826453197),(1493,14094483479),(1495,986391134678147211),(1503,921139219441970303187357958226),(1504,1612398074918617126),(1505,103366643605651),(1507,1121530463204868153),(1510,100063678767134),(1513,1058459725644292241),(1517,102816485294234),(1519,114363101986891),(1524,113811668459574),(1531,8634112156672665083962),(1535,124807925784691),(1536,120960977551507),(1539,71032730812578761746538634),(1544,12987070831177367224352),(1545,127005338452137),(1548,10551947455322220896270),(1551,11437499272096421175334),(1552,12013723786),(1558,13872514559911175979064),(1562,916146359274931756155043266610),(1565,123159127916625),(1566,1008892086827352125),(1569,1504255607157899278),(1571,121510598287392),(1573,8634112154473641828406),(1574,103366643802282),(1577,563003285909757984),(1583,66196141946244982651985978),(1585,101716571013289),(1586,127008760971335),(1590,12322906976431257542726),(1592,8634062630277010899082),(1601,128651249950750),(1603,102816082649234),(1604,13873068562588725870622),(1605,788210208870621214),(1608,1058466873409249419),(1609,129208119345182),(1610,129758144512139),(1617,1035927981598785704),(1620,119853277749278),(1623,1121523315976298665),(1624,102816485187731),(1629,1008921775722152029),(1641,1058472370967634059),(1643,1117021365884239977),(1648,981870491076845706),(1649,101167352135833),(1650,100615447625752),(1660,129207784562827),(1662,129205234262191),(1664,990912328102273181),(1665,1711436585058926621),(1666,15772278923),(1667,1058466323049701515),(1669,6899906541816393212043),(1677,101167352135827),(1679,486447589735653418),(1682,1058466322848080019),(1683,127001244287006),(1684,11437499272096421175318),(1687,68726725247035),(1689,1053941280395296874),(1692,927840490828922958),(1695,8265123242997524987979),(1696,1008905284121591904),(1700,563003285104230429),(1702,1035926881885814886),(1706,15503646887),(1707,1441184869798633497),(1711,94018513068170),(1716,14496981139),(1718,1950125162796302374),(1721,109415461452999943349174379),(1738,1058466873409659027),(1742,58830449360938),(1744,53330340937759),(1745,13208337187768711716937),(1754,108211921663782136115421222),(1756,129205167079578),(1759,1012729857055509386751004598306),(1765,1441218405239021600),(1769,9731956875),(1770,3357573164031870754841),(1771,119856431898717),(1772,11409776786),(1773,1392806),(1775,927843784329928762),(1778,101167351873674),(1785,13577857593819712462878),(1793,1008909131405549664),(1796,1008909131271200861),(1798,563013182521401386),(1799,1053955570891857998),(1803,409860003831472142),(1804,1053962166686457949),(1810,10552519497143533436942),(1815,981883686357368922),(1816,12282306727),(1817,1269899),(1819,128656685768782),(1820,14020579451587936239676),(1821,986403780672282771),(1823,1040456322586566806),(1824,981886981669904411),(1825,127005875388566),(1834,102816619585674),(1846,102816686727315),(1851,120411020255379),(1852,103914319003786),(1853,101711335620639),(1854,2031713),(1855,1008926168667389982),(1858,8634085152673193787434),(1862,120410617757789),(1868,102814739865633),(1871,8265132240304329556001),(1872,203417369329699),(1874,104580717400684026562592794),(1875,136351656124446),(1883,15503646862),(1888,10552181678238582693913),(1891,1392655),(1896,94904587999884968685109298),(1897,136349642858526),(1898,1116993324847669278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac06a8a6912d5 0x40038023007a 0x49444e4007800a 0x17e40a740239102) (w 0x1fe430680df048e 0xf41fd8084807b 0x23c530871b048e 0x37c0e5872f0d6a)) (q (w 0x60a027c7f90c1a 0x7f40ee85511c76 0x108c210805f17fe 0x622031c4f106d6) (w 0x2f439e806307d6 0x5ca042c4f1101e 0x2a8c013835f0792 0x17c05080d108f6))) (q (q (w 0x6e41f5836b0846 0xfac3e140278f3e 0xd7c0b1811508f6 0x1a3c65780270d8e) (w 0x201c39e88eb010a 0x1c002880f017a 0xfac0c340858002 0x1e142418c9100c6)) (q (w 0x237c215871b11d6 0x1cbc35a88371652 0x2f1c24f406389e2 0x108c21080c10a32) (w 0x134c1a78e8c810f 0xf4c043842b0602 0x8242c185870b36 0x1f9c37c872f0d6a)))) (q (q (q (w 0x2092043c4f109d2 0x14d2031c08700c6 0x9c41888f90646 0x32bc07a868f0da6) (w 0x10ac38d88eb0922 0x2ca46ef873f00da 0x116c2de882b106e 0x1cbc37486b50a1a)) (q (w 0x1403187f90d2e 0x13a013c0850002 0x23c09280638fda 0x8a043c45b0a7e) (w 0x1cbc333804f01ba 0x25dc3f6404f876a 0x30e0bd817f0fc2 0x2984061842b009d))) (q (q (w 0x21422d8027010e 0x372013c001000a 0x1d9c13c844f0a9a 0x49462989e90922) (w 0x20943e5885d0962 0x1cbc333802710a2 0x482013c001010a 0x81418b865d01f2)) (q (w 0x2cc40d8287087a 0x1e0c24186590d46 0x1b424880f501ba 0x201c16488df18a6) (w 0x2f441080c5025a 0x203c40a880b0f82 0x1ad4333845b0b7a 0x1fe434b872f0dd2))))) (q (q (q (q (w 0x31c570867a809f 0x3e42a988e30aba 0x1ba4572812108ea 0x19ea042c42b0e5e) (w 0x20c2043c3fb014e 0xc5c29788f9010a 0x1e1424183fb010e 0x377c46f806d0e36)) (q (w 0x1f1441788371652 0x1cbc35a85bd1056 0x492042c4f7009e 0x18c397866701ba) (w 0xed40478a610856 0x18e027845b010a 0x314a042ca290465 0x2174092808f847e))) (q (q (w 0x215442888250f96 0x1cbc374804f00c6 0x140008027009f 0x120c3714027800e) (w 0x3e44b280a1097e 0x16342d8827f1546 0x1bc444280c10a32 0x18e24b83e908b6)) (q (w 0x2a8c06380f911b5 0x10ac22783010ec6 0xac1f48ddf00c6 0x30c27f824680c7) (w 0x1ba430680df06d6 0x13cc1f4872f0ff2 0x125c27980630202 0x1c00285bd0056)))) (q (q (q (w 0x1c1a031c001004e 0x6ba053c4d71822 0x2ce211842707ba 0x143433584410c31) (w 0x124610857a818b 0x366224852681a3 0x161c4fa83d308fd 0x288c15282a3066a)) (q (w 0x3e440c8c4b1c1a 0x24411e83fe81bb 0x1be415485870b06 0x2462f7860f0fce) (w 0x2c2070c3b70bb1 0xfe44fa83d9092a 0x383461a85870546 0x1be438b820909d6))) (q (q (w 0x42c43081030fce 0x1cbc374855f15c2 0x219403988968163 0x160c281809081d7) (w 0x8240f184eb038e 0x238c06587e70df2 0x187438d80648123 0x19629b854b0c2a)) (q (w 0x78c064817b0269 0xd462140138026 0xba01ac061029e 0x7dc186825f016e) (w 0x3654241897c805f 0x28dc54c83cf0756 0x2de1f5851a80c3 0x161c1e9862d1b39)))))) (q (q (q (q (q (w 0x782064c7e70df2 0x270c1048d290182 0x1be453585ef0cae 0x2f4c47540ef8fce) (w 0x3d660988ea81e7 0x23aa080cc4d11d5 0x301c475410398c6 0x43622b88ea8217)) (q (w 0x23aa088c94111d5 0x274c47541159ae6 0x48e50188ea8243 0x23aa093c7fd11d5) (w 0x1b74475412b8f3e 0x4d665788ea825b 0x23aa09bc54911d5 0x33f447541398afe))) (q (q (w 0x51665188ea827f 0x23aa0a3cbaf11d5 0x322c47541498b9e 0x5b657688ea82c7) (w 0x23aa0b7c54111d5 0x8ec47541738b7e 0x5fe2dc88ea82f7 0x23aa0c4cc8711d5)) (q (w 0x20044754195839e 0x69624d88ea8347 0x23aa0d4c21511d5 0x15c47541ad85f2) (w 0x16e02d88ea80af 0x23aa045c08b11d5 0x6c475415b82b6 0xb240058b3e8037)))) (q (q (q (w 0x94c75387a50f76 0x2bec01741af8002 0x3fe07f87ba805f 0x160a0d9c013029d) (w 0x4720e0c50309fa 0x3cc36580f1033a 0x1e14167873f041e 0x20ac3e28abb1b42)) (q (w 0x6763978667106e 0x3c441383b702bd 0x17c07c802d0c22 0x9640d0869511c6) (w 0xe2441787c50a7e 0x2e642958a3082bf 0x108c18183d30a2a 0x195c13080c1084e))) (q (q (w 0x71e3f38a6b0bde 0x4744ec83f30cf5 0x209c1dc83b701e6 0x3e430880f10e7e) (w 0x95c34a88e300be 0x1d8c227815f038e 0x9c0ce827704f6 0x20a441585bd0f4a)) (q (w 0x47641781af106e 0x32c2fe864f0365 0x18ac6d0849f058a 0x1f9c37c81c10bde) (w 0x1fb443d80bb0412 0x1be40e081250f76 0x14fc2f787e70c1e 0x3a7a08ec11d0412))))) (q (q (q (q (w 0x15740f78d2f0906 0x71407c8555034e 0xcf416488f3141e 0x47427b89f90412) (w 0x390400988e2823b 0x70409287bb1c4a 0x17bc3f3862b0df2 0x17c408e40138412)) (q (w 0x317c11c411d835e 0x9944d9878501f2 0x20dc41587c5041e 0xfd20afc11d06aa) (w 0xe942ec85f5066a 0xeac1dc83b71702 0x1b2c18589d90912 0x16f40af873f104e))) (q (q (w 0x1ab441587c5023a 0x199c38b88370ff2 0x2e20afc1af0e5e 0x25440af88250106) (w 0x47441487a50ff2 0xd5c30b896882bf 0x6763dd81cb0f36 0xee0ef803b0d29)) (q (w 0x1eb439b8bc100c1 0x95412b803b0f66 0x27a403d82791da2 0x85c274819d0592) (w 0x1cbc38b86670a7e 0x1f9c53585ef0c1e 0x1de4366802e8077 0x238c6ea80c10eaa)))) (q (q (q (w 0x3894720886d00be 0x17bc315811d0f76 0x5e00b8514805f 0x235c39d867d0ae2) (w 0x29ac34a81df005a 0x1c5c164807b0fce 0x1cbc33389e904f2 0xb40a987ac805b)) (q (w 0x5f412a8257040e 0x27a403d82791da2 0xe2401d802f0592 0x57c08e85bd0a7e) (w 0x183c39787170cce 0x2172016c1af0bde 0x1cbc35a887b0106 0x15c400b8854805f))) (q (q (w 0x29ac39d81bd0cfa 0x9e438b807b0fce 0x27a40ef81070d2a 0x5f4164872f0cce) (w 0x3b44103825704aa 0x27a42f7860f04f2 0x1cbc38b807b0cce 0x20c3d440178592)) (q (w 0x14fc01780170f5a 0x1eb200bc72f0d6a 0xee002802f8c8a 0x6bc2de802d002e) (w 0x6ba00bc15f023a 0x5e00580170be2 0x355a016c0c70351 0x1eec3bc827b0f1e))))))) (q (q (q (q (q (q (w 0x1eb2030c72f0cce 0x4943dd40e581ca 0x11c29f87a50f5e 0x5e40cb411d802e) (w 0x195c59f8c1f058a 0x1f9c37c81c10bde 0x70405d81258412 0x17bc3f3860f0df2)) (q (w 0x2c08e40bb8412 0x5c0238c92823b 0x1c6c5b14047823a 0x1cbc13b86670d6a) (w 0x12743b782db04a2 0x75c6af80990c66 0x7dc05981b90b6e 0x85c005868f0602))) (q (q (w 0x15b464a813509c2 0x94c00b80470c76 0x300451a8182823b 0xd3c1bb806b144e) (w 0xf4c240406b823a 0x8240f1858701f2 0x1e9208ec7e70df2 0x10820a9c829004e)) (q (w 0x166c1e985dd0a32 0x34a42c1858704ee 0x17bc32b84e90412 0x1ac0a987e70df2) (w 0x2cc06086850016 0x2ce00b80470602 0x13a40e285510239 0x57e4fc8152823b)))) (q (q (q (w 0x5c059834f02d1 0x2c08e815282d3 0xd3c035855702d2 0x8240a9411d8166) (w 0xf4c3f386f90b0e 0x278c5d4800b152a 0x1ac2748017023a 0x14fc009406b8166)) (q (w 0x11c34280168027 0x4c05c88288167 0x2c059806b0173 0x3cc009873e8167) (w 0x3cc498806b0166 0x2c05c40b38166 0x1a12035c06b0166 0x11c00b83550ad2))) (q (q (w 0x1a12035c06b03a2 0x11c00b873f01e6 0x2cc03580128167 0x168418d88ac8027) (w 0x14fc05d406b8d1a 0x5c009850d02a6 0x1b2c12440138016 0x11c2f880128167)) (q (w 0x33e4068824a8027 0x5c00980b989e6 0x3ce03188288177 0x1f4c43781b5109d) (w 0x3cc0f380630d2a 0x4c29f8d270176 0x2c02385f1002e 0x10ac29680ee8027))))) (q (q (q (q (w 0x1ecc3d28ea701ca 0x4c12980010f72 0x714059873e802f 0x20bc41888371c1a) (w 0x1c0a05dc013008f 0x25ac3598177011e 0x39639786e912d2 0x1daa05bc44f016d)) (q (w 0x1d46978771010a 0x1ba401180610abe 0x1be410481c10e5e 0x39405b80c30fce) (w 0x1be405d82090382 0xd5c00b80130fce 0x2de13c86d4810b 0x161c19c83f71601))) (q (q (w 0x271c2648d2f007a 0x1f4c33f887b109e 0x1b6c129804f0396 0x8240e0845b0966) (w 0xf600987e70df2 0x2984036852f010d 0x1ea43dd8df318a6 0xf43d987ad0f3a)) (q (w 0x16f439786e90d6a 0x1be410481c1002e 0x8c009815f0fce 0x5e009808502be) (w 0x288c36583ab17bd 0x20dc39f80f1007b 0x1b6c5fb88311052 0x13e00b80130966)))) (q (q (q (w 0x30c04880b11c81 0x235c07540858026 0x217a042c0850123 0x8c042887b0cf2) (w 0x5c00985ef0c1e 0x1eb2042c04f0412 0x13c04280b181ce 0x2c00b803b002e)) (q (w 0xee0ba8894802f 0x2cfa027c2cf0da9 0x288c01b804f016e 0x2fdc41888371c1a) (w 0x12cc36d882b105e 0x17c401d40378026 0x4506403b84a6 0x1be427585830be2))) (q (q (w 0x5c01d82090fce 0x2c01b80130046 0x3147608762802f 0x13c43d281530916) (w 0x4c2f7862b002e 0xc75340239052 0xe286812504a6 0x122c06286cb0e65)) (q (w 0x293c01140378d1e 0x400984f102be 0x2011c0170f4a 0x1e94011803b8be2) (w 0x216191861c8047 0xb240de81db0455 0x18c3e9887b109e 0x7042f7860f002e)))))) (q (q (q (q (q (w 0x2de3f386f90412 0x1ea46f9871f1621 0x143405b87ad0f3a 0x1cbc37486b5002e) (w 0xdc13c827d0026 0x49413d801309e2 0x5c01180030a1a 0x5c01180030be2)) (q (w 0x27e401d87a48007 0xe0058002802f 0x16aa011c0010f49 0xde51686b907fa) (w 0xee4478832311f1 0x159c38080370d4e 0x8c2de8401059e 0x17c441587c51052))) (q (q (w 0x4c41880030046 0x19aa00bc017106e 0x27a43dd4023889e 0xde397866700de) (w 0x12a422983e311d1 0x39200dc01b0b62 0x165c0b5804d01b6 0xbdc17d8dd70906)) (q (w 0x39044368021007e 0x17cc1298497089e 0x17bc31584f50006 0x1840e5879b111a) (w 0x12010c013002e 0xc1298021092e 0x1452010c01309ea 0x15c444881a1060e)))) (q (q (q (w 0x12443178599012e 0x30c629873b0276 0x1f9c53585ef0c1e 0x9e438b82c900f6) (w 0x136397866713d2 0xb244f481df020e 0x16f400b80030042 0x4c39786670be6)) (q (w 0x9546da40218f76 0x76c2b886c51122 0x13439d86050276 0x29ac2f7860f0186) (w 0x1c5c164807b0fce 0x1cbc33389e904f2 0x4c00b80030042 0x182010c5f30b7a))) (q (q (w 0x17cc00b80630046 0x383a026c7bb0042 0x1d3c478801b00d6 0x15cc70c87950ee6) (w 0x12642488489092a 0x314c39d86050276 0x1fe434b85bd0186 0xb24397871700f6)) (q (w 0xc03a8b3f04f2 0xb2401085f30026 0xc0a08017009a 0x17cc2de8013002e) (w 0x401b40038016 0xa009c013002e 0x4ea001c0130be2 0x1eec3da879d0f5e))))) (q (q (q (q (w 0xe00580028027 0x1eb200bc44f0845 0x1e9200dc0011cfa 0x122462940218162) (w 0x202c40988211022 0x93c53f40378006 0x13dc10b8036809b 0x1b2c049805a80c3)) (q (w 0x922031c73f12da 0x7d4049800f03a2 0x1b2c70b874480df 0x3414037407580be) (w 0x22c010806300ea 0x6c68284f7042e 0x374057402180c2 0x1e8c41080370592))) (q (q (w 0x1c5c40d88150f82 0x1be4001880b0e5e 0x8425986db0fce 0xe940aa874680c3) (w 0x10ac18083490286 0x6c1ab81f51cee 0x3864629406380c2 0x22e275806f913a)) (q (w 0x30c4468e410061 0x244037808b004a 0x21cc0148874804b 0x11c2de8063004a) (w 0x9600d802100c2 0xfac73b8c470c99 0x30407c899300ea 0xf4434a814f0e8e)))) (q (q (q (w 0x18ac012805f0d96 0x8403080470bde 0x1ed404787ba804b 0x1ecc3ce87af0f5a) (w 0x1cbc3748047004a 0xac01b40218042 0x2452012c0030042 0x14c0dc40298522)) (q (w 0x9400d80211a0a 0x276457080e08063 0x209c2af84890616 0x20c441788371052) (w 0x1cbc38b86e91056 0x7d40ca8148806f 0xc427a89bf045e 0x11e012801b0042))) (q (q (w 0x34941f78a8f04dd 0x42029c1b9044a 0x4602984f5143e 0x1cdc0188075006d) (w 0x11c36583d10022 0x6c01085bd004a 0xc05e866a8023 0x1e0459f40218022)) (q (w 0xf4439f815b04ee 0x440108eb70d96 0x1a1417b80c48043 0xc00d801117d2) (w 0xc60b88820804b 0x76201bc1c50659 0xfbc0148081164e 0x3447214029844a)))))))) (q (q (q (q (q (q (q (w 0xd5c0148187030a 0x6c01080b90086 0x460058011004a 0x197459f82310431) (w 0x202c29f80fb058e 0x4414c8783102a 0x6e00187a30006 0x7d402d8aa91da5)) (q (w 0x1cbc3828d051912 0x4127801b0002 0x842f880108043 0x1c5c03388ee8043) (w 0x1cbc164860f0e0a 0x1ebc3dd80890bde 0x43dc801f0f4a 0xc01085f11a0a))) (q (q (w 0x7e00580110a7e 0x1b6c39b83ab0229 0x12cc2968c8311f2 0x1ee43da87b30f76) (w 0x442f8801f0002 0x1f04057880a803f 0x16f40188003102a 0xb1c3d1800101f6)) (q (w 0x202c00882990f06 0x13200dc0030036 0x6c010cd550002 0x6e00885f1003e) (w 0x3b400885f10041 0x4600f80030036 0x204a00dc3ed043d 0x4400187a3004e)))) (q (q (q (w 0x12546df806a803f 0xc2c4a9896107f6 0x22ac25988f112fa 0x1eb43dd82c9076a) (w 0x1c3ce87af0f52 0x7c29f801102a6 0x1e8c01580048043 0x20a002c0110006)) (q (w 0x443d4872f0d6a 0x4400387ad0c8a 0x212010c021000a 0x1e74530838b1452) (w 0x181c3dd83b50f5e 0x1ed40a987bb0592 0x8400387ad0f52 0x1a00fc01f0022))) (q (q (w 0x1e00f80050022 0x1bc41818c6d0f55 0x10dc20a8ce50dca 0x1fe453086970856) (w 0x7c00287b9076a 0x443d480210f6a 0x4a002c0070f5a 0x1c3d280050b7a)) (q (w 0x1e8a002c01f0042 0x1a72003c0010006 0x427b812b1272 0x2292009c011000e) (w 0x1ed4390819f1272 0x1ecc3dc852d0026 0x25400880070002 0x1ee400388ab11f6))))) (q (q (q (q (w 0x4e00080110f66 0x4c67282851911 0x43dc872f0e0a 0x1e00285f1000e) (w 0x14001803b0f45 0xb2401b82488027 0xc06a81630f76 0x17bc3d787a50022)) (q (w 0x4c00380010e6e 0x162f88004800f 0x9dc07f4007800e 0x1e8c3d28007157a) (w 0x2c00280010006 0xe586896a8003 0x1a72002c29d0001 0x1e0008aa70e82))) (q (q (w 0x4600084f702dd 0x5b2009c16d0001 0x27cc540800119a6 0x228a00fc0010022) (w 0x30b2010c8951c1a 0x226c44e8cd7142e 0x9639787051036 0x9e439867f162d)) (q (w 0x383442a88df0f25 0x2efc31286fc8053 0x11dc07c83d311c6 0xfec6ce833508fa) (w 0x1c6c01a84eb0906 0x1fb442e889714c2 0x18ac39786b51042 0x1be445589530bde)))) (q (q (q (w 0xa6014802b8fce 0xb0402a8b0318e1 0xd0a018c00117b6 0xfac1a4835f0602) (w 0x40c48a4d14ae 0x1e545a38d48806f 0x1c5c44e8037136e 0x38343dd403b8e5e)) (q (w 0x225a023c7b30087 0x120c6ce8d0309d6 0x6245268a57066a 0x71439787170012) (w 0x7c01d80370002 0x9c43a40378be6 0x1e44706833c804f 0x9c01b803b8dd6))) (q (q (w 0x201bc1c5003e 0xb54000404d8436 0x16e4f9800080a7 0x2030c75b0001) (w 0x46400040638236 0x1ae08b800080cf 0x2037c2b50001 0x44c00040758562)) (q (w 0x20e08780008103 0x2042c2b90001 0xaec000408b857a 0x2461608000811f) (w 0x72204ac2b70001 0x88c0004097800a 0x17602e8000815f 0x2058c3610001)))))) (q (q (q (q (q (w 0xb5c00040b78442 0x2ee15980008173 0x2061c00512c9 0x1db400040c5836e) (w 0x36e32a800081a3 0x206ec21d0001 0x142fd405580aa 0x396080800081c3)) (q (w 0x2073c10b0001 0x116400040ed91da 0x3c6683800081df 0x2079c0050da9) (w 0x32c400040fb923a 0x406685800081ff 0x2083c9ab0001 0x484000410b9502))) (q (q (w 0x44e0918000821f 0x208ace030001 0x299c00041179cda 0x46e09380008233) (w 0x208ece990001 0x4b400041218dc2 0x4962f380008247 0x203ec07d0001)) (q (w 0x340400041278fbe 0x4b65c380008257 0x209dca8d0001 0x169400041419682) (w 0x5266dc80008287 0x20a9c61b0001 0x2a4400041558ade 0x4e609c800082b7)))) (q (q (q (w 0x209fc13f0001 0x2f0c000415f8512 0x5a61b8800082c7 0x20b5ca570001) (w 0x51c000409b8136 0x5b64c58000828f 0x20b8cb4b0001 0x2a9c00041758bd6)) (q (w 0x5f6704800082ef 0x2006c00d0001 0x5bc000419595c6 0x65e165800082df) (w 0x20b9c1730001 0x5ec000419d97b6 0x6260c4800082f7 0x20d1c1a30001))) (q (q (w 0x69400041a7844e 0x1fe03f8000834b 0x20d4ce550001 0x2934000406980d2) (w 0x6b60d68000835f 0x1c7203bc0770001 0x12c00041b3800a 0x630f80008097)) (q (w 0x59a002c005009d 0x1e54043812b060a 0x120c44e8d4900da 0x2204530871b076a) (w 0x21d43f088571122 0x254c39786b51036 0x17cc2de801f1156 0x120c095404f806e))))) (q (q (q (q (w 0x2c742a3871b066a 0x1ad4014802b0abe 0x11c45586df0e5e 0x16f400f804f004e) (w 0xec01b81c50be6 0x2332014c01f038a 0x1c34a80f90182 0x18ac124805f029e)) (q (w 0x1e01483570bde 0xa400380b30e6d 0xae07c8990800f 0x5743d640378062) (w 0x1c018806b006e 0x65a003c01f0052 0x1e4419e806b09d6 0x1b7c00386eb0ce2))) (q (q (w 0x7c39788ab0e2e 0x226c1c288a2800f 0x13d408381828053 0xde0588007003e) (w 0xee271806f1625 0x13d41ab806109c5 0x1dfa023c007003e 0x2922027c70b1142)) (q (w 0xfa402785bb0fd6 0x3da027c8a1121e 0x4cc44284090656 0x33418081f70172) (w 0x1c2455180d70826 0x2ce1f4808b08e6 0x274059806300c1 0x1c2c27188a1009e)))) (q (q (q (w 0xdc003801f09ea 0x1241354007808e 0xcd459f848104ee 0x23c6ce819f0586) (w 0x21d445c89c7155e 0x62473e81a900ce 0x2c40e283890136 0x7fc03780c8806f)) (q (w 0x271c557819f0b0a 0xec43a80b1038a 0x13d401b8e7d1172 0xde0588007003e) (w 0x6a400180670121 0x1cda001c35702fe 0xa14074403b829e 0xcc0608393084e))) (q (q (w 0x80c0a78695011a 0x2bd40cf801d0606 0x1f4c43a89c7164a 0x39f43d6887910e6) (w 0x22ac31588fb0dbe 0x138a00ec2530bde 0xdc001801d015e 0xe00f800709ea)) (q (w 0x761478e3102d9 0x1740c4809309c1 0xce0038003003a 0x21404880671cf1) (w 0x740aa83570352 0x1a7473d8de4806f 0x2440a380670586 0x11e0038033010a))))))) (q (q (q (q (q (q (w 0x243aa88df0e85 0x2cfc13b8141021e 0xdc0aa808b0586 0x6a201bc01d02e2) (w 0xcc01b804f80c6 0xde0038003008e 0x2440a3806712d5 0x13c0cb887a808f)) (q (w 0x22ac38b86df008e 0xdc43a89c70e5e 0xde0038033003e 0x51c023c18d05bd) (w 0x2bc50f80fb137e 0x740198155006e 0x1c00f84f50006 0x198c2c040038016))) (q (q (w 0x45a003cc4b1042 0x2062019c12d02ea 0x208201bcb25126e 0x22a027c8191c1a) (w 0x2760cd808d8586 0x2ce06d81850121 0x2142064c6cb0749 0xc2c41040cd89fe)) (q (w 0x226a06bc8071022 0x3a6014885b02ca 0x3de0e2805b1d09 0x6000830305b9) (w 0x13d4083c1950311 0x4ae02f815e822f 0x184042412d829e 0x4b607c812c8267)))) (q (q (q (w 0x29520a0ca3501cd 0x4fa0a3c8e30182 0x154073415d8ec2 0x1cd41c840e78282) (w 0x18ac1da8a610e36 0x1a5c39786b50bde 0x59645586df0ff2 0x59e39786e9019a)) (q (w 0x71412486cb0e89 0x2194433886d1c1a 0x20b8c4f702de 0x25a422784271ad2) (w 0x6060889d0ef2 0x3a844c380e11c19 0x10ac21183d3156a 0x418589d9076e))) (q (q (w 0x1a5446c80c10196 0x1be42f7862b0712 0x41427b816f0fce 0x5433e40e18212) (w 0x9820bac7ed113a 0xcd40d08ab51352 0x1f8444083a500ca 0xc2c70683ab0772)) (q (w 0xc0c12481c502ea 0x38402f814b12f6 0x17bc32b80c50712 0x22ac47d872f0d6a) (w 0x42408284f702de 0x35a4047406582e2 0x17b421582c30d66 0x225c2af89d90912))))) (q (q (q (q (w 0x38639787171122 0xcd41d580c90e79 0x312c4108a230616 0x31407080651036) (w 0x13dc0b788ab0dbe 0x31c000406582e2 0x53407580731042 0x17bc31580c500ca)) (q (w 0x60b884f702de 0xeac2a186cb17bd 0x1ed464187371386 0x1b7c3d987bb1cfe) (w 0x19627b816f1156 0x7d43bc80a9002d 0x30402f8821018e 0x3e40a6814f00e6))) (q (q (w 0x18ac03281710002 0x3142f980030bde 0x5e02d89908003 0x1dea032c12519c1) (w 0x1ebc3dd86a1024a 0x5bc07c80170f3a 0x4062805b0166 0x2a2c1cd81f6802f)) (q (w 0x1242b58249084e 0x4c409780b90ba2 0x47c2c9857b108e 0x2cc0998a8700ea) (w 0x5c27a81170093 0x17cc00180c50002 0x5e39281b28003 0x18a4275803501be)))) (q (q (q (w 0x21b444b889d10ba 0x17bc31584f702de 0x22ac36f87f90d2e 0x153c320809680eb) (w 0x38342af849115c2 0x219c036871b006a 0x18ac426886110ca 0x1cbc37486b50bde)) (q (w 0x2c7201ac7f90d2e 0x31e1da80979c6e 0x38e448b823d01e5 0x5bc06681671c6e) (w 0x1cbc38b86e909ee 0x32603981090912 0x1d401a830b018e 0x13dc322816f01ae))) (q (q (w 0x96418d851680eb 0x33c24288e30cf6 0x2174530871b15ae 0x18ac3f6886d112e) (w 0x1fe434b86b50bde 0x1ba406688ab11f6 0xc8c6d140c78e5e 0x2194036871b010e)) (q (w 0x23ec35a884d0f9e 0x1cbc37480cd1156 0x57c6e98012819f 0xc2c0398c3b01f2) (w 0x9ec06380a7019e 0x1cbc33786b502d2 0x16f40b784e90bde 0xc000807501ae)))))) (q (q (q (q (q (w 0x4ac0a840738be6 0x157c5708086814f 0x21b4530871b00da 0x21343e7886510ce) (w 0x1ba406686b50b7a 0x16bc201406d8e5e 0x6ec06f871b0e4a 0x227442e862914c2)) (q (w 0x1ad42f7862b0fda 0x21e39786e9019a 0xed41db8e370bb1 0x30441858489063e) (w 0x16f4066806d010e 0x1cbc38b86e90d6a 0x1d4322807301ae 0x62f980030002))) (q (q (w 0x600081610349 0x2c8412c8bc1084d 0x23ec05381690182 0x17bc455866f0c56) (w 0x1eb4409816f09d2 0x53a036c00110e6 0x1402f89f508c6 0x13240e283410492)) (q (w 0x21ec43a886f004e 0x9c0838048804f 0x217c3d685f3018a 0x1cbc38b862b09ea) (w 0x1b42f788ab0dbe 0x1002013c0010006 0x271c43d8e85000a 0x6ec06f87250366)))) (q (q (q (w 0x1b7c013884f1a7e 0x21d42f788ab0c56 0x204c2f985bd00da 0x217c3e9886f0f5a) (w 0x600580030002 0x53a013c4f701cd 0x18f406589fb0bee 0x9f400c825d126e)) (q (w 0x5a00cc6570c56 0x225c44e862909d6 0x18ac0dd88ab0dbe 0xc0c39840178bde) (w 0x215c70c871a8093 0x204041818e80db 0xea40248a9c80e7 0x38343658335038a))) (q (q (w 0x21b427587451446 0x1532024c86510ce 0xe9419a8ab507aa 0x25f45c086cb0756) (w 0x220470c889d0e9e 0x1c5c2f7866f0fc2 0x1cbc45586df0092 0x7ea03ac4f702de)) (q (w 0xc0c00a80fd0efa 0x40416e869511c6 0x37940c4819f0182 0xa2c049816d04de) (w 0x1b2c089813701de 0xd040024015803a 0x12245118e0d0862 0x13ac45586df0eaa))))) (q (q (q (q (w 0x1b7c02480150e92 0x1d427b816f1156 0x2e042d1854c800b 0x225c244830b1442) (w 0x1d400287dd10fa 0x19bc38b86df0092 0x5bc2f7872f1156 0x1b2c089400589ee)) (q (w 0x1eec01e84d48093 0x1ecc4e187371952 0x1d400286b50dbe 0x13dc0b7872f1156) (w 0x1384145816c800b 0xf600e805d0356 0x42f9800b0009 0x5bc00a40058006))) (q (q (w 0x217c43a874709ee 0x2c00287ad10e6 0x17cc27b816f0006 0xd443640058002) (w 0x21740648096802b 0x17941848016806b 0x13ac01a83b50fb2 0x1b400a88ab0dbe)) (q (w 0x3aa00bc72f0d6a 0x5400b885502ce 0x5bc00280030c8a 0xe5c0d9401589ee) (w 0x1b7c0dd833b09d6 0x1c94455860d0d2e 0x21d469f884f0ff2 0x543d6887310be)))) (q (q (q (w 0x13dc0b780050016 0x257c3d540058006 0x1afc35b862b13ee 0x3e416189df0e36) (w 0x3ec03480770012 0x2bc04d805b0292 0x277c26289fc802b 0x3ec03480f90586)) (q (w 0x3541e981890276 0xc00a84f501a2 0x4002809b0712 0x188c7638c18802b) (w 0x2407c82c313ee 0x52407d806900ee 0x26e200bc0af00b6 0x6340d6813b02fa))) (q (q (w 0x1dc06a83d300ba 0x21d406e80d11a82 0x1eb442f801709ea 0xe2400e8003002a) (w 0x42f980050136 0x2e427040018016 0x1eea001c15500a6 0x58c16189210d2a)) (q (w 0x109402f817b0182 0x1144284830d074e 0x6bc0b585070906 0x3222002c00107d6) (w 0x140c44015979a 0xb0c36586c0800b 0x140ce81430492 0x16c3188188800b))))))))) (q (q (q (q (q (q (q (w 0x946e58020802f 0x1be404782c3000e 0x1f9c1e980ab0cce 0x16c0c48c710e5e) (w 0x1e0028055038a 0x54c16f8b03034d 0xc40ce81430122 0x1427b8001000e)) (q (w 0x128c1f1847a800b 0x13d40788012800f 0x400383e90f12 0x765be8592800f) (w 0x1ed2002c005000d 0x82003c7b30086 0x23c16180250336 0x443978667038a))) (q (q (w 0x21b470688668063 0x14b4100403590ca 0x5e450c80190856 0x84027803704fa) (w 0xc40ff8c21004a 0x2c40e28007006a 0x22ac47d85ef0cae 0x1400887e70df2)) (q (w 0x199c04e80248033 0x640b980110e5e 0x16c27a81070033 0x1eac6418d1e804b) (w 0xc63da87bb0f52 0xc5426c8bab00ad 0x314088856d05ee 0x2943ea82990026)))) (q (q (q (w 0x163c04582c303fe 0x4012809102de 0x31405940138032 0x2084575880e806b) (w 0x204414c881b0f06 0x4021cdcb006f 0x1ab43978667006a 0x136404582c30ff2)) (q (w 0xb0c0b980050026 0x1600c80250116 0x622009c04f1035 0x96002801980ce) (w 0xd602f86cb0075 0x149c22487a10311 0x3e400088e30182 0x1c0e2805b0026))) (q (q (w 0x1e02d81c5000a 0x206a009c33f07fd 0x42a01dc81f0486 0x1ee2027c005000e) (w 0xd41244015802a 0xd607c87f90c1a 0x1e0038057800a 0x30421180a9028d)) (q (w 0x149c22480f911c6 0x3e4000803711c6 0x9c3fc86ad000a 0x1c1400a804f000e) (w 0x4b400240078e5e 0x19bc0ae40159612 0x5fc00a87a30bde 0x1c08b401580b6))))) (q (q (q (q (w 0x5602b8015004f 0x38cc6ec80650d79 0xb7a027c14100b6 0x37640a280830326) (w 0x1402d80a5027e 0x1962cd832680af 0x9600280250215 0x212013c057004d)) (q (w 0xac002401d803a 0x1942c84027804e 0x1eac1c1846d07a6 0x13d400380270f52) (w 0x1cbc38287f90d5a 0x15c00280f9004a 0x3439b4005802a 0x560418dd8800f))) (q (q (w 0x2425a81590019 0x12013c06b004b 0x1600085f10016 0x1fba02bc5f10001) (w 0x35346998d39073e 0x4404d40659c5e 0x28e2008c0050712 0x52409d81a909ee)) (q (w 0x1a602d800502be 0x7c0a084f7009d 0x622008c0690022 0x6a4136401f8066) (w 0x9dc08680c51c62 0xb0c02980b9167e 0x622019c0050236 0x6a40488127159e)))) (q (q (q (w 0xb0c59f8277018a 0xce01980050236 0x9dc1428ce30b65 0x13e04a82c3167e) (w 0x5a019c00b0065 0xc59140178162 0x9cc18a8e310656 0x16cc06984491012)) (q (w 0xb0c59f8277050a 0x7e400b81730116 0x1400084c70016 0x17400f40038066) (w 0x34c52a401f800a 0x2cfa034c2850b66 0x13c05b8069011a 0x7c09d81730016))) (q (q (w 0xcc00084c70006 0x3792000c057000a 0x8444d40039a36 0x2a414b8a18803f) (w 0xc0c4827704ce 0x1bc05880050b0a 0x440e2801f0002 0xc54381188007)) (q (w 0x2c400884f5000a 0x9dc6f240038002 0xc04282c305d2 0x19c00285ef0cde) (w 0x4013800100c6 0xc01a8000803f 0x24a447140218016 0x19bc17482771daa)))))) (q (q (q (q (q (w 0xb0c04240278bde 0xc00080f9004e 0x62c0324027800a 0x20c00880530172) (w 0x2404280010102 0x84013800702b2 0x22ac36f8003003e 0x7e5068ac6800f)) (q (w 0x3040d4806314a9 0x405b80f911c6 0x1c0ff801f0042 0x600580050022) (w 0x405788470039 0xc00884f5000a 0x13c4197800180ae 0x10fc0cc40038292))) (q (q (w 0x17cc047866b07da 0xe00080030312 0x1fa401480df0025 0x28ac50b82791112) (w 0x136401d8b3f1b96 0x1fe430681c50586 0x22ac36f85ef0cde 0x62404481490006)) (q (w 0x31c2002c00b011e 0x10c074400787de 0x19bc36f8189000e 0x1fe42f788ab0d5a) (w 0xb0c0a480b1038a 0xb0c26c85f3011e 0x2c0018005011e 0x16c07140038122)))) (q (q (q (w 0x11246b440058002 0xdc13e87270a4e 0x2ac63880e90062 0x1ab436f85f30312) (w 0x7fc00287f91156 0x16c00180b1038a 0x4600180b100c2 0x6745818e3f1bb5)) (q (w 0x440b781770146 0xea009c0010006 0x924161817b1b96 0x17bc33780110116) (w 0x2e425a40138026 0x9240bb800f0d96 0x44009808b033a 0x2e41eb800c803b))) (q (q (w 0x9240bb800f00e2 0x4400e808b033a 0x4400080f50026 0x17bc6b6873c801b) (w 0x67c0bd800303fe 0x376c0c08249021e 0xe006801101b6 0x16c53f851d1341)) (q (w 0x1e0c07e8608801b 0x206c410880f1022 0x6400140118f46 0x3dc06c88e28027) (w 0x10ac05e83a30062 0x20c05480090846 0x71407c81890142 0x4c02d80050006))))) (q (q (q (q (w 0x200c0c440058016 0x42009c0010006 0x2fc01885ef005a 0x10a428f85f30892) (w 0x2a1c05080a90846 0x71400c81890246 0x402d80030176 0x1600580050026)) (q (w 0x4605080a90851 0xc0158ea700f9 0x4e2f7866f000a 0x9200ec11d0229) (w 0x4c0028003002a 0x35540df8abc8007 0x13c402d8dda800b 0x400180051aaa))) (q (q (w 0x35540578584800b 0xc00289790162 0x25f405a40038002 0x7dc1f280ad1976) (w 0x341d383730756 0x17c429085290356 0x134047824d01fe 0x293c02e813509c2)) (q (w 0x16c27880010006 0x1600081890626 0x3f401f400d802e 0x25f41d187070856) (w 0x16c0e2803101ee 0x1400689df0027 0x6242f880ff0012 0x16c278813509c2)))) (q (q (q (w 0x2c02e80010006 0x4a006c019000b 0x1cc00489df1006 0x4d4270800d0312) (w 0x17c402e805b09e2 0x260018001000a 0x17c400480730ce1 0x13c409a84e1000a)) (q (w 0xc000805b00ba 0x28c581840e800b 0x40ce81770122 0x140bb4009800a) (w 0x3c05c808a801b 0xc18982fd0027 0x5600680050002 0x1ae443d8c3d02ad))) (q (q (w 0x8c4ef842b0e6e 0x400186bb0cd6 0x1407a800f0092 0x3400480150002) (w 0x12a006c005033a 0x407a80130272 0x2ffc2144013800a 0x1545818c211bb6)) (q (w 0x56002816f0292 0x374c61d897d0e8d 0x277c16f818d0b5a 0x1ec0b289ce802f) (w 0x17c387814f0986 0x38e400b800f0b5a 0x1c5c3fc860d0586 0x3e01789df0e5e))))))) (q (q (q (q (q (w 0x407a80130116 0x240068015000a 0x242f880028013 0x3762004c005033a) (w 0x14006c0011006 0x11c0a140138012 0x56035806700c6 0x540338063031d)) (q (w 0x37645ff8010802b 0x14004816f1bb6 0xcec63286268023 0x60434e8703046e) (w 0x20c04080c30242 0x3a9200bc0f90002 0x1eec3d5877b091e 0x5c3fc86ad1322))) (q (q (w 0x4c07c801109e2 0x2c0028009002a 0xc18982fc800b 0x1e409e40098002) (w 0x2e02c81c314fe 0x264005807114fd 0x17442d8842303ee 0xfb41888595151e)) (q (w 0x14e404f82fd15be 0x1c1b180010006 0x68c03082df0012 0x2c4002807f0312) (w 0x1e000805d09c2 0x17741808adf070d 0x4d429c81030b16 0x22c05c81390ad6)))) (q (q (q (w 0x374c1e68039008a 0x24403083d10be2 0x1a3a004c0010492 0x4a421081f70b1e) (w 0x7da005c3010002 0x2c28f831110b2 0x376c0008adf070e 0xf3400482df03da)) (q (w 0xf446e980450072 0x1fc00185f100c2 0x1c124808b0122 0x3b2003c0050002) (w 0x62405080a90362 0x1c00280030176 0x4605c81228017 0x36005800d000d))) (q (q (w 0x2a72009c125002d 0x1842048041013e 0x5600082df010a 0x644085800f01c9) (w 0xc2f88013002a 0x2c003800100fe 0x4d2003c005001a 0x714270854509d2)) (q (w 0x7400080090022 0xcf42af88ab0dbe 0x17c400380510dd6 0x4002807f0006) (w 0x2c400d8186800f 0xc00380dd033a 0x38cc0ad4009800a 0x1400180070012))))) (q (w 0x29fc01e8dda800b 0x400180051aaa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h31 h32 h55 h56 h59 h61 h67 h79 h95 h97 h107 h111 h119 h123 h125 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4028 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1236,(R u34 Z2134 34),Z3325⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R u32 Z1406 32),(R (R Z2328 u111 111) u125 125),Z3649⟩,⟨Z628,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z185,(R Z4049 u126 126),Z185,Z185⟩,Z1273,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3460⟩,⟨⟨(R u65 Z443 65),(R Z4166 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1453,Z2354,Z3725⟩,⟨(R Z667 u79 79),(R u34 Z1811 34),(R (R Z2641 u119 119) u123 123),Z3878⟩,⟨Z937,(R Z2006 u111 111),Z2969,(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4088,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),(R u107 Z2252 107),Z3517⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),(R u63 Z2396 63),Z3765⟩,⟨Z721,Z1872,Z2719,(R Z3904 u8 8)⟩,⟨(R u82 Z1012 82),Z2044,Z3086,Z3983⟩⟩,⟨⟨⟨Z315,Z4125,Z315,Z315⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3596⟩,⟨Z595,(R u32 (R u24 Z1617 24) 32),(R u128 Z2478 128),Z3808⟩,⟨(R u32 Z787 32),(R Z1903 u97 97),(R u56 Z2756 56),Z3923⟩,⟨Z1070,(R u107 Z2094 107),Z3195,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4033 u23 23) u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1248,(R u98 Z2151 98),Z3333⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1423,Z2332,Z3665⟩,⟨Z633,Z1765,(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1958,Z2946,Z3949⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,Z1282,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3465⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2362,Z3735⟩,⟨Z694,(R u98 Z1828 98),(R (R Z2646 u119 119) u123 123),Z3882⟩,⟨Z950,(R (R Z2010 u111 111) u119 119),Z2978,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1328 82),(R u107 Z2256 107),Z3525⟩,⟨Z524,(R u32 Z1504 32),Z2440,Z3786⟩,⟨Z729,Z1880,(R (R Z2726 u55 55) u61 61),(R Z3910 u8 8)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z2058 u120 120),(R (R Z3093 u59 59) u64 64),Z3991⟩⟩,⟨⟨⟨Z330,Z4130,Z330,Z330⟩,Z1381,(R Z2299 u61 61),Z3615⟩,⟨Z606,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2488,Z3826⟩,⟨(R u32 Z796 32),(R u34 Z1910 34),Z2789,Z3930⟩,⟨(R u82 Z1109 82),(R u107 Z2102 107),(R (R Z3199 u61 61) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4040,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,Z1259,(R u98 Z2160 98),Z3341⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1430,Z2341,Z3682⟩,⟨Z651,(R u107 Z1780 107),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),(R (R Z2959 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4060,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),Z2239,Z3491⟩,⟨Z488,Z1479,(R Z2376 u126 126),Z3749⟩,⟨Z707,(R u98 Z1838 98),Z2655,Z3886⟩,⟨(R Z966 u67 67),Z2016,Z2994,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z276,Z4106,Z276,Z276⟩,Z1337,Z2262,Z3574⟩,⟨(R u107 Z542 107),(R u32 Z1516 32),(R Z2456 u64 64),Z3792⟩,⟨(R Z749 u31 31),Z1887,Z2745,(R Z3915 u8 8)⟩,⟨Z1053,(R Z2063 u120 120),(R u128 Z3109 128),Z3998⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u79 79),Z4134,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,(R Z1391 u123 123),Z2309,Z3620⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2513,Z3831⟩,⟨Z821,(R u34 Z1922 34),(R u56 (R u24 Z2872 24) 56),Z3934⟩,⟨Z1167,(R Z2115 u97 97),(R u128 (R u127 Z3296 127) 128),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1265,(R u107 Z2198 107),Z3427⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1442 u96 96),Z2345,Z3688⟩,⟨Z663,(R u34 Z1800 34),Z2623,Z3874⟩,⟨(R u82 Z912 82),Z1985,(R (R Z2964 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1302 18),Z2243,Z3498⟩,⟨Z497,(R (R Z1495 u95 95) u125 125),(R Z2381 u126 126),Z3760⟩,⟨Z717,Z1855,Z2682,(R Z3899 u8 8)⟩,⟨(R u82 Z999 82),(R u56 Z2028 56),(R Z3016 u126 126),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z288,Z4111,Z288,Z288⟩,Z1349,Z2275,Z3582⟩,⟨Z565,(R (R Z1548 u96 96) u126 126),Z2472,Z3801⟩,⟨(R u32 Z780 32),Z1894,(R Z2751 u125 125),(R Z3919 u79 79)⟩,⟨Z1063,(R Z2086 u43 43),(R u128 Z3116 128),Z4003⟩⟩,⟨⟨⟨Z384,Z4139,Z384,Z384⟩,(R u32 Z1395 32),(R Z2324 u111 111),Z3639⟩,⟨Z618,(R u98 Z1736 98),(R Z2539 u97 97),Z3837⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),Z2912,(R Z3939 u126 126)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u34 Z2125 34),Z3319,(R Z4024 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4029 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1239,(R u34 Z2137 34),Z3327⟩,⟨⟨(R Z403 u88 88),Z4144,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u32 Z1407 32),Z2329,Z3651⟩,⟨Z630,Z1746,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,Z1274,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3462⟩,⟨⟨(R u65 Z446 65),(R Z4167 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1455,Z2356,Z3726⟩,⟨(R Z668 u79 79),(R u34 Z1813 34),(R (R Z2642 u119 119) u123 123),Z3879⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2007 u119 119),Z2971,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4091,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1322 82),(R u107 Z2253 107),Z3519⟩,⟨Z513,Z1500,(R u63 Z2398 63),Z3773⟩,⟨Z722,Z1874,(R (R Z2721 u55 55) u61 61),(R Z3906 u8 8)⟩,⟨(R Z1021 u88 88),Z2046,Z3087,Z3984⟩⟩,⟨⟨⟨Z318,Z4126,Z318,Z318⟩,Z1369,Z2285,Z3602⟩,⟨Z597,(R u32 Z1618 32),(R u128 Z2480 128),Z3809⟩,⟨(R u32 Z789 32),(R Z1904 u97 97),Z2761,Z3924⟩,⟨Z1072,Z2096,Z3196,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1251,(R u98 Z2152 98),Z3335⟩,⟨⟨(R u1 Z408 1),Z4150,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1424,Z2333,Z3668⟩,⟨Z634,(R Z1770 u43 43),(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 Z901 82),Z1959,Z2947,Z3951⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4057,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1285,Z2223,Z3467⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),Z2364,Z3738⟩,⟨Z695,(R u98 Z1829 98),Z2647,Z3883⟩,⟨Z952,Z2011,Z2989,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4101 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1329 82),(R u107 Z2257 107),Z3553⟩,⟨Z529,Z1507,Z2446,Z3787⟩,⟨Z735,Z1881,Z2732,(R Z3911 u8 8)⟩,⟨(R (R Z1046 u22 22) u23 23),(R Z2060 u120 120),(R (R Z3094 u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z336,Z4131,Z336,Z336⟩,(R Z1388 u95 95),(R Z2300 u61 61),Z3616⟩,⟨Z611,(R u34 (R u1 Z1663 1) 34),Z2499,Z3828⟩,⟨Z814,(R u34 Z1916 34),(R (R Z2801 u120 120) u126 126),Z3931⟩,⟨(R u82 Z1119 82),(R u107 Z2103 107),(R (R Z3200 u61 61) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1260,(R u98 Z2161 98),Z3384⟩,⟨⟨(R u1 Z423 1),Z4155,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1436,Z2342,Z3683⟩,⟨Z652,(R u107 Z1789 107),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1293 18),Z2240,Z3493⟩,⟨Z489,Z1481,(R Z2378 u126 126),Z3756⟩,⟨Z713,(R u98 Z1839 98),(R u56 Z2664 56),(R Z3895 u8 8)⟩,⟨(R Z967 u67 67),(R u56 Z2017 56),Z2995,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z277,Z4107,Z277,Z277⟩,Z1341,Z2265,Z3575⟩,⟨(R u107 Z548 107),(R Z1525 u22 22),(R Z2458 u64 64),Z3794⟩,⟨(R Z750 u31 31),Z1888,(R (R Z2747 u119 119) u125 125),(R Z3916 u8 8)⟩,⟨Z1057,Z2064,(R u128 Z3110 128),Z3999⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u79 79),Z4135,(R (R Z352 u67 67) u79 79),(R (R Z352 u67 67) u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2311,Z3632⟩,⟨Z615,(R u34 Z1719 34),Z2525,Z3832⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1932 98),(R u56 (R u24 Z2875 24) 56),Z3935⟩,⟨(R (R Z1176 u88 88) u95 95),Z2117,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1267,(R u107 Z2200 107),Z3445⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1446 u96 96),Z2348,Z3697⟩,⟨Z664,(R u34 Z1801 34),Z2624,Z3875⟩,⟨(R u82 Z914 82),Z1991,Z2965,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1303 18),(R Z2245 u43 43),Z3500⟩,⟨Z498,(R (R Z1496 u95 95) u125 125),(R u63 Z2385 63),Z3762⟩,⟨Z718,Z1866,(R Z2696 u120 120),(R (R Z3900 u8 8) u23 23)⟩,⟨(R u82 Z1000 82),Z2039,(R Z3017 u126 126),(R (R Z3980 u79 79) u126 126)⟩⟩,⟨⟨⟨Z289,Z4112,Z289,Z289⟩,(R (R Z1363 u31 31) u59 59),Z2276,Z3589⟩,⟨Z584,(R (R Z1549 u96 96) u126 126),(R u128 Z2473 128),Z3803⟩,⟨Z781,Z1898,(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨Z1064,(R Z2088 u43 43),Z3117,Z4004⟩⟩,⟨⟨⟨Z386,(R Z4140 u126 126),Z386,Z386⟩,(R u32 Z1400 32),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z621,(R u98 Z1739 98),Z2541,Z3839⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z2921,(R Z3940 u79 79)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u34 Z2128 34),Z3321,(R Z4025 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4031 u23 23),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1242,(R u98 Z2145 98),Z3328⟩,⟨⟨(R Z404 u88 88),Z4147,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u32 Z1413 32),Z2330,Z3661⟩,⟨Z631,Z1752,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4053,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1277,(R (R u107 Z2220 107) u123 123),Z3463⟩,⟨(R u65 Z447 65),Z1464,Z2357,Z3732⟩,⟨(R Z670 u79 79),(R u98 Z1826 98),(R Z2644 u123 123),Z3880⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z2008 u111 111) u119 119),Z2972,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4093,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),(R u107 Z2254 107),Z3521⟩,⟨Z517,(R u32 Z1501 32),(R u63 Z2402 63),Z3774⟩,⟨Z723,Z1875,(R (R Z2722 u55 55) u61 61),(R Z3908 u8 8)⟩,⟨Z1023,Z2052,Z3091,Z3985⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z4127,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1370,Z2294,Z3613⟩,⟨Z599,(R u32 (R u24 Z1620 24) 32),(R u128 Z2481 128),Z3813⟩,⟨Z790,Z1905,(R u56 Z2767 56),Z3926⟩,⟨Z1074,Z2097,Z3197,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1254,(R u98 Z2154 98),Z3337⟩,⟨⟨(R u1 Z417 1),(R Z4151 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1428,Z2335,Z3670⟩,⟨Z643,(R u107 Z1777 107),Z2594,Z3862⟩,⟨(R u82 Z902 82),Z1962,Z2948,Z3952⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1286,Z2235,Z3488⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),Z2368,Z3739⟩,⟨Z703,(R u98 Z1836 98),(R u56 Z2652 56),Z3884⟩,⟨Z961,Z2013,Z2990,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z244,Z4104,Z244,Z244⟩,(R u82 Z1331 82),(R u107 Z2258 107),Z3559⟩,⟨(R Z536 u43 43),Z1510,Z2448,Z3789⟩,⟨(R Z747 u31 31),Z1882,Z2733,(R Z3912 u8 8)⟩,⟨Z1051,(R Z2061 u120 120),(R (R Z3096 u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨Z342,(R Z4132 u126 126),Z342,Z342⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3618⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),Z2511,Z3829⟩,⟨Z816,(R u34 Z1917 34),(R (R Z2805 u120 120) u126 126),Z3932⟩,⟨(R u82 Z1120 82),(R u107 Z2106 107),(R (R Z3201 u61 61) u64 64),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1262,(R u98 Z2163 98),Z3385⟩,⟨⟨(R u1 Z424 1),Z4156,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1440,Z2343,Z3684⟩,⟨Z653,(R (R Z1795 u67 67) u97 97),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u82 Z909 82),(R Z1983 u55 55),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1297 18),Z2241,Z3495⟩,⟨Z491,Z1490,(R Z2379 u126 126),Z3758⟩,⟨Z715,Z1852,(R Z2671 u20 20),(R Z3896 u8 8)⟩,⟨(R Z969 u67 67),(R u56 Z2019 56),Z3001,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z282,Z4108,Z282,Z282⟩,Z1343,Z2267,Z3577⟩,⟨(R u107 Z554 107),Z1532,(R Z2459 u64 64),Z3799⟩,⟨Z777,Z1892,(R (R Z2748 u119 119) u125 125),(R (R Z3917 u8 8) u126 126)⟩,⟨Z1058,Z2070,(R u128 Z3114 128),Z4000⟩⟩,⟨⟨⟨Z380,Z4136,Z380,Z380⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3633⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),(R Z2537 u97 97),Z3833⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1936 98),(R u56 (R u24 Z2878 24) 56),Z3937⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u34 Z2119 34),Z3317,(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4047,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1268,(R u107 Z2205 107),Z3451⟩,⟨⟨(R u65 Z440 65),(R Z4161 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1447,Z2349,Z3704⟩,⟨(R Z665 u79 79),(R u34 Z1802 34),Z2630,Z3876⟩,⟨(R u82 (R Z916 u66 66) 82),Z1997,Z2966,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4085,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1306 18),(R Z2247 u43 43),Z3505⟩,⟨(R Z509 u66 66),(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3763⟩,⟨Z719,Z1867,(R Z2699 u120 120),(R Z3901 u8 8)⟩,⟨(R u82 Z1010 82),Z2041,Z3071,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4113 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2278,Z3591⟩,⟨Z593,(R (R Z1550 u96 96) u126 126),(R u128 Z2475 128),Z3805⟩,⟨(R u32 Z783 32),(R Z1900 u97 97),Z2753,Z3921⟩,⟨Z1065,(R u107 Z2091 107),(R Z3121 u123 123),Z4005⟩⟩,⟨⟨⟨Z392,Z4141,Z392,Z392⟩,(R u32 Z1401 32),(R (R Z2326 u111 111) u125 125),Z3642⟩,⟨Z622,(R u98 Z1740 98),(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z2922,Z3941⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3323,(R Z4026 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1247,(R u98 Z2148 98),Z3331⟩,⟨⟨(R Z405 u88 88),Z4148,(R Z405 u88 88),(R Z405 u88 88)⟩,(R Z1418 u20 20),Z2331,Z3663⟩,⟨Z632,Z1756,(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),Z1955,(R (R Z2938 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4055,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1280,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3464⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),Z2359,Z3733⟩,⟨Z671,(R u98 Z1827 98),(R (R Z2645 u119 119) u123 123),Z3881⟩,⟨Z948,(R (R Z2009 u111 111) u119 119),Z2977,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1325 82),(R u107 Z2255 107),Z3524⟩,⟨Z518,(R u32 Z1503 32),Z2435,Z3784⟩,⟨Z725,Z1877,(R (R Z2724 u55 55) u61 61),(R Z3909 u8 8)⟩,⟨Z1043,Z2055,(R (R Z3092 u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨Z329,Z4128,Z329,Z329⟩,Z1375,(R Z2297 u61 61),Z3614⟩,⟨Z600,(R u32 (R u24 Z1623 24) 32),(R Z2483 u111 111),Z3823⟩,⟨(R u32 Z793 32),(R u34 Z1906 34),(R Z2778 u22 22),Z3928⟩,⟨(R u82 Z1107 82),Z2100,(R (R Z3198 u61 61) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1256,(R u98 Z2157 98),Z3339⟩,⟨⟨(R u1 Z420 1),(R Z4152 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1429,Z2339,Z3680⟩,⟨Z650,Z1778,Z2597,Z3863⟩,⟨(R u82 Z903 82),Z1971,Z2958,Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1287,Z2236,Z3489⟩,⟨Z486,Z1478,Z2370,Z3745⟩,⟨Z705,(R u98 Z1837 98),(R u56 Z2653 56),Z3885⟩,⟨(R Z964 u67 67),(R u56 Z2014 56),Z2991,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z275,Z4105,Z275,Z275⟩,(R u82 Z1332 82),(R u107 Z2259 107),Z3572⟩,⟨Z541,(R u32 Z1513 32),Z2453,Z3791⟩,⟨(R Z748 u31 31),Z1886,Z2736,(R Z3913 u8 8)⟩,⟨Z1052,(R Z2062 u120 120),(R Z3097 u64 64),Z3997⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4133,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,(R (R Z1390 u95 95) u123 123),Z2307,Z3619⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2512,Z3830⟩,⟨Z818,(R u34 Z1918 34),(R u56 Z2871 56),Z3933⟩,⟨(R u82 Z1121 82),Z2109,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1264,Z2166,Z3424⟩,⟨⟨(R u1 Z426 1),(R Z4157 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1441 u96 96),Z2344,Z3686⟩,⟨Z654,Z1799,(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),(R Z2962 u123 123),Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4064 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1299 18),Z2242,Z3496⟩,⟨Z492,(R Z1494 u95 95),(R Z2380 u126 126),Z3759⟩,⟨Z716,Z1854,Z2681,(R (R Z3897 u8 8) u79 79)⟩,⟨(R u82 Z998 82),(R u56 Z2025 56),Z3007,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,Z1344,Z2269,Z3579⟩,⟨(R (R Z559 u67 67) u79 79),Z1534,(R Z2460 u64 64),Z3800⟩,⟨Z778,Z1893,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨Z1059,Z2083,(R u128 Z3115 128),Z4002⟩⟩,⟨⟨⟨Z383,Z4138,Z383,Z383⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨Z617,(R u98 Z1735 98),(R Z2538 u97 97),Z3835⟩,⟨Z830,(R u98 Z1937 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3938⟩,⟨(R (R Z1178 u88 88) u119 119),(R u34 Z2122 34),Z3318,(R Z4022 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1271,(R u107 Z2211 107),Z3456⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1452,Z2351,Z3706⟩,⟨(R Z666 u79 79),(R u34 Z1810 34),Z2636,Z3877⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z2968,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4087,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1316 82),(R u107 Z2250 107),Z3506⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),(R u63 Z2392 63),Z3764⟩,⟨Z720,Z1868,Z2700,(R Z3902 u8 8)⟩,⟨(R u82 Z1011 82),Z2042,Z3085,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z300,Z4124,Z300,Z300⟩,(R (R Z1366 u31 31) u59 59),Z2281,Z3595⟩,⟨Z594,(R (R Z1552 u96 96) u126 126),(R u128 Z2477 128),Z3806⟩,⟨Z784,(R Z1901 u97 97),(R u56 Z2755 56),(R Z3922 u23 23)⟩,⟨Z1069,(R u107 Z2093 107),Z3194,Z4006⟩⟩,⟨⟨⟨(R Z400 u88 88),Z4142,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1404,(R Z2327 u125 125),Z3644⟩,⟨Z625,(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),Z2932,Z3942⟩,⟨Z1235,(R u34 Z2132 34),Z3324,(R Z4027 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
