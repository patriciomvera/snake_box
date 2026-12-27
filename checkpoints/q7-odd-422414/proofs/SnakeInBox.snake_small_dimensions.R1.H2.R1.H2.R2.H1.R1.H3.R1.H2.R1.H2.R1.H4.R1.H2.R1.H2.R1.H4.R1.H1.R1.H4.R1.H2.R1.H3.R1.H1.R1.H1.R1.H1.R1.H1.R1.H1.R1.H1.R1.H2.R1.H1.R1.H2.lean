import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128656685744206) (lf 141838208024582) (lf 141838208024582)) (lf 15906218125) (lf 132505178595533) (lf 134706483585203)) (node (lf 13892722831) (lf 101717107859607) (lf 8120967257) (lf 8658034801)) (node (lf 119309428007061) (lf 12953559227) (lf 794719) (lf 3162443)) (node (lf 123708011454617) (lf 50033081294923) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 32439284441139) (lf 8855378520966094717072) (lf 136905641320661)) (node (lf 936836693155233928) (lf 35737953542169) (lf 1117015867454554312) (lf 3547567)) (node (lf 120407060603019) (lf 35738222010401) (lf 123710025212121) (lf 3490139)) (node (lf 11342766215) (lf 1053962173398221003) (lf 130307900334251) (lf 100065759117336))) (node (node (lf 2885804043) (lf 837769598330101906) (lf 5973385299) (lf 1117028513516142774)) (node (lf 1220629) (lf 136902151184565) (lf 122610245066907) (lf 3162407)) (node (lf 103914654638235) (lf 1679561) (lf 63229100089443) (lf 3391851)) (node (lf 12416524455) (lf 15906513101) (lf 15906726093) (lf 1523770))) (node (node (lf 86321394720907) (lf 12416622741) (lf 6376071251) (lf 1121531563521802424)) (node (lf 3691175943) (lf 103916399648939) (lf 15101305051) (lf 3506491)) (node (lf 53328528777241) (lf 1646665) (lf 135805190037703) (lf 3539315)) (node (lf 12550758539) (lf 113813078204559) (lf 132506990739664) (lf 131953610063926)))) (node (node (node (node (lf 9799024774) (lf 123159932829786) (lf 9799024774) (lf 9799024774)) (lf 1392806) (lf 114912858284177) (lf 1108019665061036242)) (node (lf 26940249612303) (lf 828762948696850582) (lf 8120901657) (lf 8657969217)) (node (lf 7969822186296669536392) (lf 12685107373) (lf 778319) (lf 3457359)) (node (lf 1008911880453062800) (lf 50033081278475) (lf 132506789159081) (lf 85771570872336))) (node (node (node (lf 22541129293831) (lf 133056611369066) (lf 22541129293831) (lf 22541129293831)) (lf 63225878470707) (lf 7718264915) (lf 134706483601589)) (node (lf 5570256915) (lf 66524816023577) (lf 1117015867454455960) (lf 3277077)) (node (lf 837755303000948874) (lf 11806492703664571351072) (lf 123710025179297) (lf 3375457)) (node (lf 127004935774343) (lf 1053962173398212746) (lf 129758144512170) (lf 126454038577176))) (node (node (lf 10403029131) (lf 1482805) (lf 7852466261) (lf 13872528070710125199448)) (node (lf 99516071190675) (lf 136902151184537) (lf 999920078253801626) (lf 3244331)) (node (lf 121506840682637) (lf 1630279) (lf 16242229475) (lf 3342701)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 16175177901) (lf 1835104))) (node (node (lf 112710479126669) (lf 16443154581) (lf 5973270551) (lf 16443613373)) (node (lf 83573018345606) (lf 103366643826858) (lf 121510733389981) (lf 3440961)) (node (lf 35736342700049) (lf 14027399367) (lf 1044962122311188646) (lf 3375481)) (node (lf 1417261) (lf 936862535504150670) (lf 1990771) (lf 131953878499386)))) (node (node (node (node (lf 2617368583) (lf 133055537627226) (lf 2617368583) (lf 2617368583)) (lf 11409866894) (lf 132506252353741) (lf 1099011914909499570)) (node (lf 82209907356971112272592904) (lf 1107986125593821334) (lf 66526963769369) (lf 3195139)) (node (lf 32437539397651) (lf 106115557073053) (lf 123160269373646) (lf 3424599)) (node (lf 1482921) (lf 120410416455883) (lf 1117020816129196200) (lf 113259361976336))) (node (node (lf 110511187370119) (lf 133602945179827) (lf 133604958691475) (lf 16443416757)) (node (lf 14161191059) (lf 136901614297269) (lf 12765570287955624935450) (lf 3490077)) (node (lf 981886983751221386) (lf 106115490054304) (lf 123709890896033) (lf 3539297)) (node (lf 127005875298439) (lf 6241787981) (lf 1941613) (lf 1277980))) (node (node (lf 11476787339) (lf 3825639445) (lf 14832804051) (lf 136905775554777)) (node (lf 954862087250813074) (lf 9150418326558640242840) (lf 53332555817045) (lf 3408183)) (node (lf 6936696433977169445004) (lf 5302181895) (lf 57731273252903) (lf 3457393)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 1974385) (lf 1982578))) (node (node (lf 918828892453707914) (lf 30239992635415) (lf 1540282755513466902) (lf 16376496316)) (node (lf 48930482233367) (lf 1548349) (lf 15101305037) (lf 3547567)) (node (lf 88521223381137) (lf 14564335817) (lf 66528037642343) (lf 3473785)) (node (lf 3288702989) (lf 1712209) (lf 1666395641519816754) (lf 126456722931776)))) (node (node (node (node (lf 11208302727) (lf 131956428636256) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 123709085524113) (lf 66528306159669)) (node (lf 720655664502898824) (lf 35737953558569) (lf 136904298930377) (lf 3416479)) (node (lf 50031738707979) (lf 12684992669) (lf 106390194929471084095537232) (lf 3359067)) (node (lf 56628540137479) (lf 129207314800843) (lf 1630362445917470762) (lf 128652524994576))) (node (node (lf 756688309946753158) (lf 102816619585683) (lf 133055135768722) (lf 16712130743)) (node (lf 12013756563) (lf 101717107875993) (lf 122610379350171) (lf 3227941)) (node (lf 51131384569869) (lf 12953518240) (lf 1013431976714698912) (lf 3424615)) (node (lf 3825541159) (lf 14832738507) (lf 1639371844329504812) (lf 126454307012636))) (node (node (lf 13624500363) (lf 12685058227) (lf 16443482325) (lf 136905641238745)) (node (lf 1677910035) (lf 1414163272303001642) (lf 53332555702301) (lf 3359035)) (node (lf 8117414155484147122316) (lf 127007083520135) (lf 1612345298024710182) (lf 3391859)) (node (lf 11611234443) (lf 114912858300559) (lf 13577380161132188991536) (lf 119858981978166))) (node (node (lf 9731956875) (lf 1396146124410372118) (lf 6510288981) (lf 1056863)) (node (lf 48932092911641) (lf 33539064504349) (lf 14832738461) (lf 3293509)) (node (lf 123705863938193) (lf 14564270217) (lf 13282196226605859799080) (lf 3416479)) (node (lf 11611234445) (lf 62128917192781) (lf 135806129692883) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 1062952877763674252) (lf 114912858316945) (lf 135805995344083)) (node (lf 13892706443) (lf 135802102669479) (lf 6510288921) (lf 8658034785)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 6510338127) (lf 3359055)) (node (lf 123708011454609) (lf 58829174317131) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 63225610018867) (lf 8855446076609772716176) (lf 136905641320629)) (node (lf 936836693155217544) (lf 66524816023605) (lf 1008925627771322520) (lf 3383707)) (node (lf 120409073885339) (lf 35738221944865) (lf 123710025212113) (lf 3539291)) (node (lf 15503532199) (lf 981897982156300426) (lf 130307900137643) (lf 105563317338136))) (node (node (lf 5033287691) (lf 1089973376620331187) (lf 6241820755) (lf 2039929)) (node (lf 46731190542357) (lf 136901614280857) (lf 122610245001371) (lf 3211559)) (node (lf 121506840682651) (lf 1745097) (lf 194620672491619) (lf 3441003)) (node (lf 11342766217) (lf 14027432077) (lf 15906726061) (lf 1572928))) (node (node (lf 95117487743115) (lf 16443187381) (lf 5973368903) (lf 1121531562716496056)) (node (lf 10256632912558071889926) (lf 103916399648923) (lf 123709890977949) (lf 3522875)) (node (lf 35736342732817) (lf 5436416071) (lf 135805189808295) (lf 3277173)) (node (lf 15772115115) (lf 122609439694991) (lf 16175169768) (lf 136351656640566)))) (node (node (node (node (lf 1543577607) (lf 126458467762266) (lf 1543577607) (lf 1543577607)) (lf 11409866894) (lf 132506252353743) (lf 1108019665061036210)) (node (lf 44532435656719) (lf 1107986675685277862) (lf 66526963769429) (lf 8657838145)) (node (lf 7969822190145161576584) (lf 12685107357) (lf 15101321435) (lf 3490127)) (node (lf 368681) (lf 58829174300683) (lf 136904835670185) (lf 1179664))) (node (node (node (lf 22541666230281) (lf 136355146301546) (lf 22541666230281) (lf 22541666230281)) (lf 63225878437907) (lf 7718199315) (lf 16712114389)) (node (lf 10134659219) (lf 66524279021593) (lf 1794139) (lf 3162391)) (node (lf 981870491076804746) (lf 11806492703664571285536) (lf 123710025113761) (lf 3440993)) (node (lf 12282290311) (lf 1679437) (lf 129758144315562) (lf 131951596797976))) (node (node (lf 11476770955) (lf 3825639475) (lf 5973385237) (lf 13872528070710125199416)) (node (lf 117108257235091) (lf 136901614182553) (lf 990912328639266970) (lf 3309867)) (node (lf 121508719763613) (lf 5302198343) (lf 16242262243) (lf 3285391)) (node (lf 1044936279962468488) (lf 1695823) (lf 132507057627309) (lf 1884262))) (node (node (lf 112711552868493) (lf 9002857885867424759956) (lf 6376022039) (lf 16443482301)) (node (lf 100065759912082) (lf 103366643826842) (lf 14832853149) (lf 3473729)) (node (lf 53328528744465) (lf 14564270279) (lf 1108013067185733798) (lf 3408249)) (node (lf 3288703019) (lf 999913480378728590) (lf 64329148555347) (lf 113262583201856)))) (node (node (node (node (lf 4764852231) (lf 136354072559706) (lf 4764852231) (lf 4764852231)) (lf 35737416605713) (lf 123709085556881) (lf 1108019114164240562)) (node (lf 82209907429036952849072140) (lf 1515577) (lf 136904298930389) (lf 3293443)) (node (lf 32437539397643) (lf 12953559213) (lf 1843297) (lf 3473751)) (node (lf 1482925) (lf 129206509478091) (lf 1117024664621220008) (lf 119856431841296))) (node (node (lf 92919001391241) (lf 102816485367955) (lf 133605361344659) (lf 1117027414004367540)) (node (lf 10403111059) (lf 106115288719529) (lf 12765570287405265141786) (lf 3522845)) (node (lf 1286173) (lf 12953551032) (lf 123709622460577) (lf 3309923)) (node (lf 1035927981128999046) (lf 7315529805) (lf 62129722712141) (lf 100066027552796))) (node (node (lf 13624270987) (lf 7852204085) (lf 16443416787) (lf 136905775554745)) (node (lf 954862087519248530) (lf 9150449853405299277976) (lf 53332555817037) (lf 3424567)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 1612345848116297798) (lf 3482023)) (node (lf 1342104577746755594) (lf 12322848423038629232654) (lf 70926084186217) (lf 2031736))) (node (node (lf 1171471) (lf 1396146674501828646) (lf 1540282755513368598) (lf 16376365244)) (node (lf 48932092846103) (lf 35738222026805) (lf 123709890863261) (lf 3178821)) (node (lf 106113677893785) (lf 15638077641) (lf 62129454243913) (lf 3539321)) (node (lf 7315267629) (lf 62128917192783) (lf 1666395641519685682) (lf 128655746220096)))) (node (node (node (node (lf 13355786375) (lf 133055940280416) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 132505178546321) (lf 1675403390463148084)) (node (lf 7674566190327676371080) (lf 35737953558553) (lf 123709622395033) (lf 3449251)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 1324087979945549830) (lf 120410416439435) (lf 1630362445917274154) (lf 131951059927056))) (node (node (lf 900812294115631238) (lf 133603213631667) (lf 1089990970819895442) (lf 16577880295)) (node (lf 14161240211) (lf 136901614297257) (lf 121510733439131) (lf 3260709)) (node (lf 85835946946058649289785356) (lf 696393) (lf 1013431976446263456) (lf 3457383)) (node (lf 7046766631) (lf 15906480331) (lf 16175177963) (lf 131951865233436))) (node (node (lf 7453250302387237781643) (lf 12148170901) (lf 14832803989) (lf 136905641238713)) (node (lf 1677910023) (lf 1414163272303001626) (lf 12839366271999003951132) (lf 3391803)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 128108608643239) (lf 3424627)) (node (lf 15772000427) (lf 122609573945543) (lf 13577380161132188794928) (lf 123157516910646))) (node (node (lf 113809185431691) (lf 101717107957927) (lf 8120901717) (lf 25636634718)) (node (lf 84628054252200188107210772) (lf 106115557187765) (lf 8265136760400524181660) (lf 3342661)) (node (lf 123708011454621) (lf 15638012041) (lf 136905372803303) (lf 3359103)) (node (lf 15906218155) (lf 62128917192777) (lf 135806129692851) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 11476983951) (lf 123709085573321) (lf 135805995344051)) (node (lf 13892706439) (lf 100617327796375) (lf 8120901705) (lf 8658034753)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 778331) (lf 3408207)) (node (lf 864779649611399312) (lf 58829979623499) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 63225878454323) (lf 1728595) (lf 16443662549)) (node (lf 1204243) (lf 35737953443865) (lf 1117015867454554264) (lf 3457297)) (node (lf 120409073868947) (lf 35737953509409) (lf 123710025212065) (lf 3178845)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 129207851638955) (lf 119856968712216))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 7852433491) (lf 66528306077753)) (node (lf 10182981059645284720658) (lf 106115288604825) (lf 999920078253867210) (lf 3309863)) (node (lf 103914386186389) (lf 1745101) (lf 133606435250403) (lf 3457387)) (node (lf 15637749927) (lf 15906611405) (lf 130307900154029) (lf 1687630))) (node (node (lf 112709673787531) (lf 12685058197) (lf 5973368855) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 103916399583387) (lf 14832853205) (lf 3350935)) (node (lf 53328528777233) (lf 5973286983) (lf 1108013067185963206) (lf 3309941)) (node (lf 15771984011) (lf 122609439662223) (lf 16175169744) (lf 105565599039546)))) (node (node (node (node (lf 2617319431) (lf 128657491050586) (lf 2617319431) (lf 2617319431)) (lf 1392782) (lf 123709085573265) (lf 1108019665060905138)) (node (lf 44533509398543) (lf 1107986675685277846) (lf 66526963769417) (lf 3162371)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 15101321423) (lf 3359063)) (node (lf 160532187676712) (lf 58829979607051) (lf 1117024664621465768) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 133057014022256) (lf 84122371432583) (lf 84122371432583)) (lf 102816619602099) (lf 133605361361107) (lf 16712114357)) (node (lf 10403094675) (lf 106115288719541) (lf 12765570287955625001034) (lf 3522841)) (node (lf 981886983818403986) (lf 11806492703664302850080) (lf 123709890961617) (lf 3490145)) (node (lf 15503646887) (lf 5436448843) (lf 1062978719843958954) (lf 133051108442136))) (node (node (lf 13624254603) (lf 7852171315) (lf 7852499029) (lf 13872528070710125068344)) (node (lf 99516339658901) (lf 7084382990303170461848) (lf 999919527894007962) (lf 3326251)) (node (lf 121508719730837) (lf 6912811079) (lf 1892455) (lf 3375473)) (node (lf 1400875) (lf 12322848423588720623686) (lf 15906480301) (lf 1917034))) (node (node (lf 918820095555379338) (lf 1499191) (lf 5570617367) (lf 15906611389)) (node (lf 100065759912070) (lf 103366643761306) (lf 15101305045) (lf 3506497)) (node (lf 53330676293657) (lf 15638012103) (lf 1108012517094375590) (lf 3424633)) (node (lf 4094009387) (lf 999913480378695822) (lf 64329148424243) (lf 119859653066816)))) (node (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 132505178579089) (lf 2007157)) (node (lf 88520417992845) (lf 35737953558581) (lf 123709622493337) (lf 3326211)) (node (lf 50031738724379) (lf 12953559197) (lf 53332555800657) (lf 3490135)) (node (lf 12081004712) (lf 129207314784459) (lf 1925227) (lf 123154966773776))) (node (node (lf 110511187435657) (lf 133603213615283) (lf 133055538430163) (lf 16712130803)) (node (lf 12013723795) (lf 106115288719513) (lf 122610379350227) (lf 3178789)) (node (lf 51129237069837) (lf 106115490054304) (lf 1013431976714764496) (lf 3342691)) (node (lf 1384489) (lf 7315628109) (lf 62129722712109) (lf 105563585773596))) (node (node (lf 11476885643) (lf 7852236853) (lf 14832836821) (lf 136905775456473)) (node (lf 954862087519273109) (lf 1531963) (lf 53332555816989) (lf 3506487)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 1612345848116297766) (lf 3506545)) (node (lf 1342130966025822218) (lf 114912858300615) (lf 62129454063665) (lf 105565330604086))) (node (node (lf 43431850270731) (lf 1396146674501828630) (lf 1540282755110715414) (lf 15839494332)) (node (lf 31337759285257) (lf 35738222026797) (lf 15101304989) (lf 3227973)) (node (lf 123705863938201) (lf 14027399305) (lf 66528037642281) (lf 3187075)) (node (lf 7315365933) (lf 53331750412305) (lf 1666395090623021106) (lf 131954281152576)))) (node (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 62126769446929) (lf 132506252353681) (lf 1675405039931916340)) (node (lf 936828446616682632) (lf 66524816023607) (lf 136904298930329) (lf 3482023)) (node (lf 120407060603027) (lf 1581121) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 1324114368224616454) (lf 129206509461643) (lf 1630361895557480490) (lf 133050571571216))) (node (node (lf 900812294652502150) (lf 133602945163411) (lf 133055538421906) (lf 16577880247)) (node (lf 14161436819) (lf 136901614297241) (lf 121510733373595) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 696397) (lf 1013430876934635680) (lf 3309929)) (node (lf 3825606697) (lf 13758980237) (lf 132507057873101) (lf 136349911810076))) (node (node (lf 15944059559947) (lf 16443154611) (lf 16443416725) (lf 1121531563521933528)) (node (lf 3691192343) (lf 1414163272302936090) (lf 123709890978005) (lf 3440955)) (node (lf 1318945) (lf 113263121064070) (lf 135805324288167) (lf 3473779)) (node (lf 102815948431499) (lf 114912858267791) (lf 13577380161131920359472) (lf 126456051843126))) (node (node (lf 9731956871) (lf 101717107957911) (lf 5973385241) (lf 2023647)) (node (lf 84628054252200188107210760) (lf 106115557187757) (lf 1826911) (lf 3162439)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 132506789404873) (lf 3383707)) (node (lf 12684992653) (lf 62128917192721) (lf 134706483716307) (lf 123159127523406))))) (node (node (node (node (node (lf 1204363) (lf 136353267253326) (lf 1204363) (lf 1204363)) (lf 11409866894) (lf 132505178595529) (lf 135805995212979)) (node (lf 927820697673220230) (lf 135801968418983) (lf 5973286937) (lf 8657969249)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 6376087631) (lf 3440975)) (node (lf 1008894837687255184) (lf 58829979639883) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 32439284424723) (lf 7718215763) (lf 16443662517)) (node (lf 5570207763) (lf 66524816023593) (lf 1117012018828214424) (lf 3522833)) (node (lf 120409073868939) (lf 11806492703664571351088) (lf 123710025179345) (lf 3318163)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 129758144512202) (lf 123155503644696))) (node (node (lf 9597722763) (lf 1089973376486105234) (lf 6241853525) (lf 66527500640313)) (node (lf 86321931657363) (lf 136902151184553) (lf 999920078253867162) (lf 3162411)) (node (lf 121506572230805) (lf 14228750536) (lf 15705358563) (lf 3244397)) (node (lf 15637881001) (lf 15906480269) (lf 16175177933) (lf 1785946))) (node (node (lf 95118293082253) (lf 16443220149) (lf 6376071191) (lf 16443613405)) (node (lf 100615582834823) (lf 102816351084699) (lf 14832853197) (lf 3375425)) (node (lf 53330676293661) (lf 7047159881) (lf 1108013067185963174) (lf 3252619)) (node (lf 1053944578930204810) (lf 999913480378728646) (lf 16175136976) (lf 123157785346106)))) (node (node (node (node (lf 1543626759) (lf 131956025983066) (lf 1543626759) (lf 1543626759)) (lf 1360014) (lf 132505178595473) (lf 9076897096180008894642)) (node (lf 44533509398537) (lf 1107986675685179542) (lf 53332287234073) (lf 3187075)) (node (lf 1269787) (lf 12953559221) (lf 14967070927) (lf 3408215)) (node (lf 1417385) (lf 12175328519691929477130) (lf 1080992019110232232) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 136355548954736) (lf 92918464454791) (lf 92918464454791)) (lf 100617462112403) (lf 120410819158163) (lf 136905641074869)) (node (lf 12013707411) (lf 101717107974297) (lf 12765570287955625000986) (lf 3375389)) (node (lf 981886983818403978) (lf 106115557171361) (lf 123709890961569) (lf 3514795)) (node (lf 15503515783) (lf 6241755211) (lf 129207784521898) (lf 136349643374616))) (node (node (lf 10403045515) (lf 4094107701) (lf 14564368595) (lf 13872528070709319761976)) (node (lf 117108525703317) (lf 9150449853405433594024) (lf 1810525) (lf 3359031)) (node (lf 121508719730829) (lf 6912860231) (lf 57731273482311) (lf 3441009)) (node (lf 58827831877675) (lf 12322848423588720623630) (lf 1080994218401956012) (lf 1966192))) (node (node (lf 918828891648401546) (lf 31339772796951) (lf 1540282755513466950) (lf 16376496348)) (node (lf 100065692762246) (lf 102816283967642) (lf 123709890928797) (lf 3522881)) (node (lf 53330676293649) (lf 13490512009) (lf 1908841) (lf 3449251)) (node (lf 4094042157) (lf 999912930287337614) (lf 1666395641519816786) (lf 123158187999296)))) (node (node (node (node (lf 4764917767) (lf 128657893703776) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 132506252353737) (lf 66528306159701)) (node (lf 114909770817679) (lf 31339772813337) (lf 136903762026649) (lf 3350935)) (node (lf 50031738707987) (lf 12685058205) (lf 53332555800609) (lf 3539287)) (node (lf 1368103) (lf 129206375243915) (lf 1630362445917470794) (lf 126453501706256))) (node (node (lf 110512261243017) (lf 133602810945683) (lf 119860996235410) (lf 16712130791)) (node (lf 14161207443) (lf 136902151184567) (lf 122610379350219) (lf 3195173)) (node (lf 51131384569883) (lf 12953551008) (lf 1013431976714764448) (lf 3408231)) (node (lf 3288670247) (lf 14027432139) (lf 1639370194860736556) (lf 123155772080156))) (node (node (lf 13624369291) (lf 12416622771) (lf 16443449557) (lf 136905775456441)) (node (lf 1237015) (lf 32439015923739) (lf 51133398229021) (lf 3522871)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 1612345848116068390) (lf 3359091)) (node (lf 12550774955) (lf 122609573945547) (lf 13577380161132188991568) (lf 113261912113206))) (node (node (lf 43431850270727) (lf 1396146674501730326) (lf 1777753) (lf 134156258083004)) (node (lf 48932092846101) (lf 35738222026781) (lf 14832803997) (lf 3260741)) (node (lf 106113677893777) (lf 15638143177) (lf 13282196222757367775272) (lf 3219847)) (node (lf 12684992683) (lf 62127843434513) (lf 135806129692899) (lf 133053792796736)))) (node (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 8265082710607389065360) (lf 16712114419)) (node (lf 936836693155233932) (lf 66524279136281) (lf 136903761928345) (lf 3514795)) (node (lf 102814874558603) (lf 35738222010417) (lf 106390194929471083827036192) (lf 3473755)) (node (lf 12282306727) (lf 129207314768011) (lf 130307900334283) (lf 1245208))) (node (node (lf 1138699) (lf 133603213598867) (lf 1744981) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 106115288703129) (lf 122610245066955) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 178126521466952) (lf 1859683) (lf 3342697)) (node (lf 7046897705) (lf 14832771277) (lf 132507057873069) (lf 1490998))) (node (node (lf 24740957921293) (lf 12685090997) (lf 9003002018649834406036) (lf 1121531563521933496)) (node (lf 3691175955) (lf 1414162721943142426) (lf 123709890977997) (lf 3473723)) (node (lf 35736342732825) (lf 126457260597382) (lf 128108608413863) (lf 3506547)) (node (lf 129205167038635) (lf 122609573945487) (lf 132507057856721) (lf 128655075131446))) (node (node (lf 113809185431687) (lf 135802102669491) (lf 6510288969) (lf 2015454)) (node (lf 119307280490633) (lf 106115557187741) (lf 6510338139) (lf 3211591)) (node (lf 123705863905425) (lf 1663051) (lf 132506789404841) (lf 3408255)) (node (lf 15906349229) (lf 123709085573325) (lf 134706483716275) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20c61f985030799 0xfaa419c371068d 0x207241ac3ef06d2 0x1b9a41bc8150ae2) (w 0x100c1f548398efa 0x1bbe35086ee9077 0x1ba441ec76f0ed9 0x1db43b7874e907f)) (q (w 0x210610e832c8e9f 0x1caa421c5450ac9 0x147c395c76d0ede 0x1922422c64d0edb) (w 0x1dec33d48478ae2 0x1df43b448498d46 0x21363be877a9097 0x147c427c67b0e52))) (q (q (w 0x1b663be86d890a3 0x214e3e783fd0f15 0x63437c87270d79 0x1a7439d4855867e) (w 0xa3242bc5590e77 0x1da242cc2910382 0x216e33d884d909a 0x212c367485d908e)) (q (w 0x21861cc84c490bf 0x20ca431c1c50b25 0x219e1f68865876e 0xd1a434c341074d) (w 0x1d1a201c4030812 0x16dc35c84098ece 0x102437a4747831a 0xa3a204c33f0b6e)))) (q (q (q (w 0x169a37ac0e70356 0x8ec17445fd8bfa 0x203c26a87ba90d7 0x1e163c2867a90db) (w 0x21be33d86a10f0d 0x1f02438c2f70f75 0x219c1f7487383c6 0x147c32385dc90cf)) (q (w 0x1b9c394874d065a 0x21de11f800890eb 0x164243cc29d04e5 0x176243dc36d0abe) (w 0x16aa3a7c64f0e9e 0x90243ec20d00a6 0x7ec338487f84ae 0x1b64373488183ee))) (q (q (w 0x1fb427087ee9107 0x221e2dd85e0910b 0x2192444c57b0bc5 0x131c29b8539089e) (w 0x159a445c50b0992 0x1fc431c857b035a 0x22363fc87f50faa 0x169a447c61f0c19)) (q (w 0xafc0ca48918b76 0x22562c2865c9127 0x43244bc30b05d5 0xc543e148998526) (w 0x2276397872c9137 0x1d4c384489f8dda 0x228620b853a8e13 0x228e3e4868b0f85))))) (q (q (q (q (w 0x1b4a385c72f0e15 0x14143e3469b8d36 0x47409080088da7 0x1c663be8718914b) (w 0x1a7c37048a78e52 0x22ae3bc86da9153 0x1f9a454c8a90e41 0x1fb23f2c7e50d16)) (q (w 0x22456c8090d16 0x1aea457c11b023e 0x3140c686a90e96 0x1aa62028346818b) (w 0x14dc29d84f109da 0x1aa626f86a89163 0x14e23c0c7810cf5 0x12541a384f107fe))) (q (q (w 0x22ce28688b10936 0xd1a437c86f0dad 0xcda45ac4f109da 0xb1444948b78626) (w 0x22ee0d682089173 0x4b609780070259 0x1f12097c3ff068d 0x1df436748bd8a12)) (q (w 0x1b5245fc6e70d9f 0x1dbc388469f8d3e 0x1c363be870c8e23 0x11cc383c7110e0d) (w 0x76410648c187a2 0x23160d682909187 0x1f4a463c4e7068d 0x232e3e488c98902)))) (q (q (q (w 0x652466c70d0e51 0xa7440e48cf838a 0xcfa468c7db0fde 0xb140ca48d38de6) (w 0x63434b86be91ab 0x1afe31e867e8d2f 0x9ec004804f0421 0x75c17682e90172)) (q (w 0x236630f866091af 0x233a46dc5010f91 0x233e33086630c46 0xba246ec30105d5) (w 0x2246fc2eb00aa 0x78c10448e183c2 0x23960f185aa91c7 0xb6c473c8ab0da1))) (q (q (w 0x187c30548e984f2 0x23b62a285a891d7 0x1c0a477c50d0cfd 0x105c45a48f18efa) (w 0x23d63bc871a91e7 0x23cc3e748f78e1e 0x23e634287d291e7 0x187c32e48fb8f86)) (q (w 0x1a243fc48fd8c6a 0x1a0c3e948ff8d02 0x1a1c40e49018f92 0x171c2f249038d02) (w 0x1f4421487c6920b 0x1fbc34187f8920f 0x1a2c342881c9213 0x15fc2b549099212)))))) (q (q (q (q (q (w 0x22dc0ca490b8346 0x243e04183ec921b 0x34a488c1810671 0x2ac132845b029a) (w 0x230646087c4829b 0x15aa489c39b0989 0x6b41084915835a 0x208c214880a922f)) (q (w 0xcac41c877a9233 0x7ec104477b8cf6 0x246e2b885569073 0x2b422d814701a5) (w 0x24762a087cc828f 0x150440b491f8fa2 0x248e12d80d29243 0x832274c4e902a5))) (q (q (w 0x249e041892583c2 0x17942f183730b21 0x24ae0cf820e9253 0x240c40c8683105d) (w 0xbec11682e89207 0x39411c828c925b 0xdc41bb85e6925f 0x24ce34e87509263)) (q (w 0x15f41be49358bba 0x7fc2d54937880e 0xd14211493983ee 0xd6c1f644238686) (w 0x63c0c982d09277 0x1d6e3b7875a927b 0xedc1d3493f8dba 0x1d5a4a0c3ed07de)))) (q (q (q (w 0x64c167477d8efa 0xee41d24943831e 0x1b424a2c4c7099a 0x97c17549478ef2) (w 0x220c16d494984ae 0x1dd4346494b8652 0x63400086b5129b 0x25463bc8758929f)) (q (w 0x1b44326846704e9 0x1d6435186990ed2 0x1932233c6790eae 0x11ac230827510be) (w 0x118633c84670be6 0x119e3ac87790e6d 0x2235c3790075 0xd7a346c68f0d1a))) (q (q (w 0x239c13c468f86d2 0xfaa34cc22905b2 0x1eba347c3ef0d1e 0xd1a351c29b053a) (w 0x1a843714757880e 0x15402b85ae8d43 0x17941b9841e8dc7 0x14c2d747598bc6)) (q (w 0x15c4327485f80a2 0x254e2dd85a891cf 0x1baa4aac6150be1 0x1854337469d8d3a) (w 0x2566013820e92af 0x1d424adc1e30419 0xbc4339469d8d3a 0x16ec33747518c2a))))) (q (q (q (q (w 0x257e14e87c292bb 0x258631b86350a91 0x258e31e863f0a91 0x1314463c4e5118d) (w 0x259e22b863292cb 0x255e2f785b112ad 0x133c4b4c6150ce5 0x25b609284c692d7)) (q (w 0x19ba4b7c7530e89 0x8324b8c67504ce 0x7dc106497383f6 0x25de4b9867512eb) (w 0xb6a4bcc0550421 0x1de43a0497b8452 0x25f622984388e83 0xfb24bfc2b30665))) (q (q (w 0x116433a4981880e 0x1c063ba87009307 0x14dc29d84dd0d51 0x102c29a46a98cfa) (w 0x210633c8840930b 0x72a4c3c3010ce5 0x239a1b7c36f06da 0x122432749898912)) (q (w 0x239e33c88e69317 0x1fe2386c70d0e99 0x1dbc39c498d853e 0x1dbe26f83468e73) (w 0x1c0a4c7c455068d 0x13f433f47039096 0x264620585e49097 0x1c6a4c9c499068d)))) (q (q (q (w 0x63c169471b928e 0x1dbe26e876e928f 0x1fca4cac4890c99 0x1c124cbc7f10a82) (w 0x165a36dc6db0ef2 0x15bc331470592ae 0x19840e3858e8ef3 0x25bc2cd49578cba)) (q (w 0x2666202812e8b37 0x266e19c825f066d 0xcfc000894d0de5 0x884113894e8de7) (w 0x253620b8346844f 0x129c29d83bf0a6d 0xbba4cec341068a 0xdc429b499f8476))) (q (q (w 0x115c33749a18a72 0xdbe1b7835e9347 0x1d524d2c3fd0a3d 0x116430447558e5e) (w 0x236631a88d8934f 0x19ca4d4c39907cd 0x71c33049ab89c2 0x22fc19649ad8cba)) (q (w 0xb8c09448bf84ea 0x8ec30949af8172 0x26ce117828c9363 0x26d60c184130a71) (w 0x213633d884d0c99 0x1dfa4dbc84f0a35 0x19ec25689b991ea 0xac15580fc9377))))))) (q (q (q (q (q (q (w 0x12bc38d82748057 0x15aa155c4290452 0xe9238dc37306d2 0x26f626384c500ae) (w 0x26fe12e86010c65 0xb5e2ce82d70be9 0x27062b786150c91 0xcd24e1c57b0bcd)) (q (w 0x1e0c33d49c582e6 0x271e31b865e8f07 0x272624d8495068d 0x193c4e5c56f0bcd) (w 0x124c4c949cd8552 0x2536208894c9327 0x12b43a287530e3d 0x172c1a3471f8b3a))) (q (q (w 0xba23a2c9310bc6 0x193a4e7c25d04ce 0x1db62b884910eda 0x274602b804f07d5) (w 0x274e25788a70a35 0x27561c985c10b4d 0x9d2396c7550e59 0x1a7c38a475590de)) (q (w 0x69c2bf85668d3f 0x1dfe3bf867a90df 0x6944ebc2b9051d 0x1bee37d833e834b) (w 0x22ca4ecc3151389 0x18d433f49db8302 0x277e2ef865c93bb 0x14ea38ac72f0e29)))) (q (q (q (w 0x1a843c349e182fe 0x279633d82df13c7 0x1d5236bc6f10dad 0x26da4f3c0dd053e) (w 0x841f349e982da 0xaf433049eb87d6 0x27be20589ea93db 0x19ca4f8c1810669)) (q (w 0x27ac1af49f3916a 0xf0429a49f587ce 0x15c42a949f7878a 0x27ee05b828c93f3) (w 0x198a4fec37f0b5d 0x27fe2c185670382 0x160c500c1a70acd 0x188c118860a9407))) (q (q (w 0xe8c001835c940b 0x159c013835c940f 0xd6c2b64a098aca 0x1594431856c9417) (w 0x28362bd865c90c7 0x27d2507c61f0cdd 0xd1c4cc8a118726 0x28560e2858e9427)) (q (w 0x285e31182310c19 0x102237cc6f9067d 0x1cac324440983e6 0x15640dd85789433) (w 0x1cbc39045798aa6 0x286e09384cc8e43 0x19ba4f1c9e30cf5 0x1641d14a1d89ca))))) (q (q (q (q (w 0xb6a50fc5a90b4e 0x13b433749e393c6 0x1472511c6251443 0x26e4257484f909e) (w 0x115429d49b98cf6 0x22d43374a258a72 0x28a61a783cc944f 0x2612515c34f1061)) (q (w 0x18ec33f49858a1a 0x28be2bd85e0945b 0x28c614680230515 0x2452491c0af1245) (w 0x18f44d849158c7e 0x283631b8a0c9363 0x24da423c681108d 0x143c489493786aa))) (q (q (w 0x27be28689ee9227 0x280a0d2c0e70349 0x143c4304a038c72 0x22c628688b090c3) (w 0x2692467c635119d 0x18dc4ff49a58d0e 0x274e27f89d293ff 0x21d23b6c6830ed9)) (q (w 0x22f446048758d0a 0x1a4e34980009183 0x234ac6950001 0x1ad40c640018d22) (w 0x1ad635b818c8d23 0x63235bc6b90319 0x1af40c646b98d76 0xcfe37b833e831b)))) (q (q (q (w 0x1a9233dc7870cf5 0x1cbc35846a58ea6 0x1a9e37886a68d63 0x1aca356c6f10d59) (w 0x1dd437e46b38de2 0x1aae3ba86aa8d77 0x1b1a35ec7750d81 0x1ddc00046c18eea)) (q (w 0x1ad63bb86b48003 0x1ae235bc7670d6d 0x1d2c19f46b98e96 0x1a4e3938692867f) (w 0x1b32363c7270df1 0x1b9434a46cd8dca 0x1b960e2887a8d2b 0xaaa378c453137d))) (q (q (w 0x11ec36342ab8a0a 0xe1c514447b890a 0x1bde17b8328890b 0x179237cc3871375) (w 0x171c51346fd878a 0x10dc05e860a8e4f 0x1d2e42486e68e5f 0x269a3a9c39113e9)) (q (w 0x114c309476788a2 0x14c1d347758c16 0x173a3bbc3ed07ce 0x21ee339878783fe) (w 0xd2443149a79442 0xc46188833690c7 0x164a4ddc0b7086d 0x14e24dfc28f038e)))))) (q (q (q (q (q (w 0x28a6279841302f2 0x1832519c6e70655 0x28de10f8a35884a 0x28b251cc3010ce9) (w 0xbc419b4a3b8a16 0x28fe31b867e947b 0x17923a5c74b0651 0xd7c1f64a418b62)) (q (w 0xe9c521c0530006 0x19ca523c9f5148b 0xc2c3394a4988a6 0x293606e84709497) (w 0x17ba527c01f0011 0x1a5439f4a518c2a 0x29562dd8a1e94a7 0x1c4a52bc63f0cfd))) (q (q (w 0x1504237859712de 0x29662148387069e 0x19ba52dc50b0a6d 0x2976315887b90f6) (w 0x177252fc62b0cdd 0x19d234ec32d0d3a 0x99c3194a6184ce 0x29963ad871c94c7)) (q (w 0x19d2533c56f0bc1 0xd1a531c66f14c6 0x1d22534c4f709f2 0x69c4eb4a6b8d2e) (w 0x268e22a89a293af 0x268c2504a6d94c6 0x29c618a833694df 0x29ce1b683690bc1)))) (q (q (q (w 0x29d62f283730bc5 0xd44239800f07a5 0x29e62a285a694ef 0x192432782530c35) (w 0x29ee313860a8c93 0x29f61d883af0799 0xf34021800f0d29 0xeec1d2400f87a2)) (q (w 0x16f41ca85a694ff 0xf34021838e9503 0xed4204404387a2 0xe3e2b885d70bba) (w 0x10261da83af0b2d 0x132239fc6970e7d 0x72a541c127073e 0xdb42b341cb8066))) (q (q (w 0xc041764a858ada 0x19cc30082ea950f 0x2a262fb85a88c03 0xbaa533ca670aa5) (w 0x17f44ae4a8b8246 0xee450f45fd8b76 0x912546c54514f2 0xbbc1768a8f84b2)) (q (w 0xdc41bb88869523 0x2a5608f82ec9527 0x10e254bc6e70659 0x14e254cc4c90176) (w 0x10e42624a9b929a 0xe8c0038436953b 0x2a861a7846e953f 0x432421c63b1085))))) (q (q (q (q (w 0x53619a810b029a 0x179a551c1df05d9 0x2a4c4504aa58afa 0x2a6654c84c4954f) (w 0x171c5314aa98776 0x2ab61d284c89557 0x26f421c80070176 0x287c2be8548955f)) (q (w 0x34a558c5bb110e 0x2ace085810d0156 0x2ad642687510651 0x1ade35b86c903a9) (w 0x10e021870111a5 0x19ba364c2b70665 0xdfc38247018b8e 0x1c1626384c9084a))) (q (q (w 0xa441478257048d 0x2ae623b8660956f 0x10942624abb8526 0x2afe2de85a6957b) (w 0x1592560c585068d 0xdac5044ac38b02 0x125c1a34ac58aca 0xb2419c4ac7893e)) (q (w 0x11541df88329593 0x170c49c86749067 0x2b362e083469597 0x2b3e31b857b1589) (w 0x2b4631682b10cbd 0x2b4e2e183090ce9 0x2b5631683050ce5 0xba417680b90489)))) (q (q (q (w 0x1e043ad85ee95af 0x2b6e158866095b3 0x170c56ec3190ce9 0x2b8629f89fe95bf) (w 0x16ec571c5870bc5 0xb2c019810a95cb 0x2ba64a6888695cf 0x2a82575c3f10bcd)) (q (w 0x1e1438a8aa18852 0x2bbe3ad878095db 0x2b6a578c3f10bc9 0xba256dc6350c46) (w 0x184a579c23b03be 0x231c5074af58866 0x2be60ff867295ef 0x2bee1e283bb0989))) (q (q (w 0xbaa57ec3bf068d 0x8d43064aff8476 0x19c04c4b018c46 0x2c162e486709607) (w 0x2c1e1a385c7141d 0x1822584c42d118e 0x113c54c472f8e5e 0x185432f4b0b90c2)) (q (w 0xf9c1b589f4961b 0x2c461c88a98961f 0x255a589c1b710a9 0xd1a58ac3430c56) (w 0x93430e4b1788a6 0xd1a126c5ef0bea 0x170c3384b198c56 0x116422988609637)))))))) (q (q (q (q (q (q (q (w 0x29362418a4c963b 0x2c4252eca5d068d 0x297c1a34b1f868a 0xd4a590c8c714bf) (w 0xd4e238846f002e 0x2c8e1a385c114c5 0x29ba592c05107d5 0x2afa537c5bb1526)) (q (w 0x1cac28d4abf8726 0x2c9e1a184fa8e57 0x85610a82190d2d 0x257210cc30105d1) (w 0x2712594c8c7163a 0xee44c749c58592 0x10cc09284cc9657 0x9cc070819c965b))) (q (q (w 0xe4c41d4b2f84ea 0x1d5e20087569077 0x2842598c5850bcd 0x268c1a34a118682) (w 0x178a599c5bb1526 0x8fc1774b358afe 0x216e42d864e966f 0x19cc30882e3098d)) (q (w 0x1d92171c625085a 0x1cb428f4b398d8e 0x7442ce472d8bae 0x2cf6227843a9677) (w 0x1d7a50cca190a3d 0x18542f94b3f8e2a 0x2aae1a28aaa9683 0x18dc2c182cb0cc5)))) (q (q (q (w 0x2d161aa8ac29687 0x1e1a5a3c50f0cfd 0x1e1e339866f0782 0xcb25a4c3450b9d) (w 0x1b9c28f864f0baa 0x1e04424889d107a 0x10a42384b4b8f0a 0x2d3e214846e969b)) (q (w 0xb725a8c87705d5 0x137c54c48a99152 0x22d45914b539326 0x2d561b587769647) (w 0xd041b58a930eed 0x2d5e31d88ee9527 0x19ca5acc62d0cc1 0x19a41994b5b8c5a))) (q (q (w 0x14e424c88b496bb 0x17043374b5f8a76 0x2d8e313867296c3 0x19ba5b2c6270ce1) (w 0x1a8416e4b678bbe 0x2dae06e82aa96d3 0x171c2f086590cdd 0xd1c22789bc96db)) (q (w 0x2dc605e843896df 0x1d925b9c3ff1325 0x13844c24b758d26 0x2de632a867e96ef) (w 0x15525bdc6390cfd 0x1ba5bec1970a7e 0x4542574b7f877a 0x2e0e31c86629703))))) (q (q (q (q (w 0x3125c2c1e105d9 0x3dc2258251014e 0x4f425781bd03e2 0x1c64194832b027e) (w 0x1cc439486ef0d66 0xaa43f140a785ee 0x3de0f182ee818b 0x83209fc5711269)) (q (w 0x13bc1a341f1839a 0x1054482425189e6 0xbb412c82ee8897 0x212417b8a328d67) (w 0x24d609182ec8fc7 0x1822519c63b0ad5 0x26a25c3c457089e 0x1f41074b898a1e))) (q (q (w 0x16e0f2805a9717 0x16425c6c1e305d9 0x15145c34b8f838a 0x2e4e2ae820e9723) (w 0xfba4b9c9730bc5 0x113c21b4b958106 0x2e4631d8b90972f 0x13125ccc3991615)) (q (w 0x8225cdc4c90176 0xc5c3394b9d83ce 0x115422784c6973f 0x113c4dd4ba18cfa) (w 0x151c30886409377 0x16a41dd83a29747 0xd0c2544ba58b5e 0x2ce432444a5894a)))) (q (q (q (w 0xc2c30084c68953 0x1806275867d0246 0xce2324c40d0a71 0xafc19a4b39858a) (w 0xbaa5d4c30d174f 0x46c0aa4bab847e 0x2041074bad8616 0x55c056815a975f)) (q (w 0x2ece0e281b29763 0x2ed611a86230c15 0xba25dbc1a30411 0x18ca5dcc2ed0172) (w 0x8425ddc5f908a6 0x5943d84bbd832e 0x299e39d8a6682cb 0x1c125dfc8c7098d))) (q (q (w 0x2f0627e874112a2 0x17ba5e1c40707cd 0x974122446788ce 0x2f1e0c78928978b) (w 0x22fa5e4c3b7083d 0x2d400448bf8536 0x13242288afc9797 0x9741204bcd899a)) (q (w 0x2a425e7c6130c12 0x19e445f4bd183c2 0x2f4e0d5820e917f 0xcaa5eac1ad051d) (w 0x15aa5ebc2f702c6 0xda45e64bd986ee 0x17ca5e6c3ef07d6 0x25442f94bdb8452)))))) (q (q (q (q (q (w 0x2f7e114827297bb 0xb325f0c25d0ce1 0x19844d6825f065e 0x7c010856c97c7) (w 0x2f9e4a885f497cb 0x26025f4c4510871 0x29245df498186ae 0x272a524c34309ca)) (q (w 0x13bc4cc49cb87e2 0x173433a4beb8a76 0x2fbe5b98b5e97db 0x14e25f8c3551169) (w 0x236c27e853716e6 0x262e33c898a97e7 0x91a5fac36d06bd 0xdac1af4bf784b2))) (q (q (w 0x17402f894e97f3 0x17e2a085f080bb 0x9025fdc5850bc1 0xee412c85ad05c2) (w 0x16b62e0866f0ce2 0x19ca5fec4bf0cfd 0x16bc170867f096a 0x1cbc32f887f17fa)) (q (w 0x2f42d6834706ee 0x2e1c30f860b0c12 0xc2433845ad8c6a 0x21fc12b81950b86) (w 0x2f42d68661135a 0x18d430f860b0c12 0x16a41dd85ae8b5b 0x2ffe1fb85dc97fb)))) (q (q (q (w 0x1cb634383f30e59 0x2f94600c1af041d 0x301649883469807 0x22603c5bf0b51) (w 0x82400f804f1772 0x75c604c2ed041a 0x8240278a4e9817 0x302c0ca4a4f841a)) (q (w 0x19c422c8632981b 0x652608c675181f 0x39c1484c1383ae 0x1cac3264c158356) (w 0x305e05e84cc8e57 0xd7260cc63f0ad9 0xd3c3f84c1b950a 0x307e2a28566983b))) (q (q (w 0xba2610c9631749 0x7041044c2384be 0x170c6078ad2984b 0xd242b64ad38612) (w 0x309e1848ad6981f 0x18ca614c451086d 0x22040fd89839306 0x2be657c866e9857)) (q (w 0x16a2616c5c9178d 0x30c60ed8c2f8b86 0x200a611c2571845 0x179a619c3f507fa) (w 0xff43b64c35929a 0x30de12b82908edb 0x178a3b6c16b0ed9 0xe1c1e64c398b76))))) (q (q (q (q (w 0x30f60e0820e9877 0x30fe16082c70329 0x31064a4824505d5 0x1c2621c61f0ce1) (w 0xf0e04c80a10786 0x2e92622c3c50b9d 0x78c2d74c4783c6 0x312e31d8ba29893)) (q (w 0x15a251ac6151469 0x652626c63b0a96 0x78c6124c4f984a 0x314e163833898a3) (w 0x18340f1863b0a8d 0x2eac05d8bb90c22 0x19c4622867298ab 0x30a262bc263188b))) (q (q (w 0x31663088c298976 0x2e2a62dc50b086d 0x240ca8c5d8342 0x31860eb8c5f83c2) (w 0x318e03e80790011 0x81a630cc61041a 0x319e0d08c6580fa 0x31a62098419068d)) (q (w 0x31ae00e8023041d 0x2f2a636c1fb0329 0xa3c1458c6f98d6 0x116457e4c718cfa) (w 0x31ce0ed8c0695fb 0x197c33083771429 0x273c02a82ea942b 0x147263ac25d04ce)))) (q (q (q (w 0x1440f34c7787e6 0x63c6128c79841e 0x15c42ec4c7b8382 0x31fe01a810498fb) (w 0x1c1e23787070799 0xcca49ac30b1269 0x25345524c818602 0x16ec530895c9907)) (q (w 0x19c457e867494c3 0x32162e48a7495fb 0x7dc603855b0411 0x18ac5e38afd0bc6) (w 0x321445a866f129a 0x1c2c1e74c078b92 0x321e28383870f0a 0x832644c50b1379))) (q (q (w 0x1f1c6438c8b80e6 0x23ec60387cd1912 0x104433784530c56 0x7dc1f888b5129a) (w 0x321457e87c50626 0x2acc3cf4c078b92 0x82400f84830076 0x11dc194829312ea)) (q (w 0xd1433d88510dde 0x1f2420f81890d16 0x63c0c98c0711b6 0x58c0fb82f107e2) (w 0x1f0c18c87b10f16 0x17246428afd0626 0x28662408a18980f 0x2c8433787d30c2a))))))) (q (q (q (q (q (q (w 0x1d5c20083f109ca 0x15bc20587c911b6 0x29c4db4c878bc6 0x29e26a81150a3a) (w 0x1f243458c870f8e 0x58c603840b11b6 0xc643d883f10f16 0xc4c18487c10f86)) (q (w 0x301e2e48c8515fa 0x29e3458167014d 0x2862643c0570251 0x18543e985e30ade) (w 0x1f1c59084e50cde 0xd1c0b3868b014e 0x107420a88db0f92 0x1f043d887c3180e))) (q (q (w 0x2bf418483190626 0x29e2e483f1190a 0x286631683050ce1 0x165c0f783ad1625) (w 0xcb4194851d0aaa 0x1bbc394873b12de 0x19ec4248783091e 0x1e7c0b3868b136e)) (q (w 0xa4c16082c30f86 0x9245da8661123e 0x7be3e6851311b6 0x1a2c3c0875b0be9) (w 0x9ac21487c3043e 0x195c3e8891f0666 0x179c2b781ef0c6a 0x116c50687cb0a8e)))) (q (q (q (w 0x12ac27d843f08aa 0x4cc28988db099e 0x7bc45a87c883df 0x231c53487c70f62) (w 0xc1431685e70b0a 0x16ec2d88ad5078a 0x120c42841ef9432 0x1e7c345816d091f)) (q (w 0x1f2416082c30f86 0x20cc479866511b6 0x13ee2e883f10bbe 0x144c46d868b13d1) (w 0x286427d81ee8caf 0x179a0f7c62d15aa 0x174447989e98b0e 0x301e41985e69627))) (q (q (w 0x120c32b4c858b0e 0xb1c16587c30f3e 0x32142f186670cca 0x161c2678b130f92) (w 0xd1c22e86728caf 0xc2c01982cb021a 0x1e2c3d8879f0836 0x5740b7816702da)) (q (w 0x9342318578990b 0xcfc36387630e7a 0x21441d7844708fe 0x1ca42cb8c850a3a) (w 0x212439d896f12a2 0x1f0c34587830efe 0x16c41f886430ba2 0x247c2f385e30782))))) (q (q (q (q (w 0x30e43e686350fa2 0x140431b87cb0b0e 0x32161638c808e7b 0x19cc165830b0309) (w 0x107429b862b0cca 0x321439e87c9129a 0x1cf633e85870bce 0x1cf2646c94d0a69)) (q (w 0x1a2c3a5473d8cae 0x236c3e481670536 0x264c3d887c30f3e 0xbc41858301158e) (w 0x194433786730b8e 0x195c31c87bf0e7a 0x2274575851e8e7b 0x1a2c0b683290dda))) (q (q (w 0xb2c17887c30f3e 0x197c3398293058e 0x144c46d84770b0e 0x324652c87c6991f) (w 0x3012577caef0be1 0x18ac2f18c058b8e 0x161c32b873d191e 0x264c2088b6c991f)) (q (w 0x195e32b8c8f0f92 0x5b42f383f1091d 0x30d446d87c90d16 0xb1c16587c30f3e) (w 0x195c4d686630c56 0x7bc0ca85870e7a 0x123e48f8aee83df 0x159c3df87cb0452)))) (q (q (q (w 0x198c2a581c10576 0x1f4430a858715ca 0x123c3e846578c3e 0x1efc3e582291872) (w 0x161c32b86390c6e 0x1f0430f87d10c2a 0xaec5c1448f83de 0x178c1638b5c8caf)) (q (w 0x161c247868b0f86 0x1d52247c51311b6 0x1e7c114868b01ba 0xb1c16587d10f86) (w 0x26b433286350526 0x195c3df87c1091e 0x144c46d81ef0b0e 0x18ac4ae8c7a891f))) (q (q (w 0x1cf65898587186a 0x199433e862b1919 0x1f24589873d0cc6 0x123e0f78587091e) (w 0x19c433984fb0bcd 0x13ee316866504be 0x1bb444e84830a35 0x29a43d882f70652)) (q (w 0x1a2c0b68673099e 0x1e7c4f988db0f92 0x97c16082c30f86 0x1bb62c2862d0526) (w 0x247c39ec5bb0ce1 0x1d6c16d85f505e2 0x2e04391871d0d42 0x1f1c3d88429022a)))))) (q (q (q (q (q (w 0x1f4426788c714d2 0x1dfc2128be693e7 0x1f0c1a3868b08be 0x247c132830f0b8e) (w 0x27cc4ae86730cde 0x14d24f9c7d10a02 0x27cc3e488b516ce 0x18d43df87d10452)) (q (w 0x1bb4330867d0c72 0x28343e584fb0b0a 0x1f0424781950c5a 0x1c9c4c9448f83de) (w 0xa941a6885489f7 0x16641948553039e 0xec43a086e70e76 0x1dfc4248783136e))) (q (q (w 0x1f0c0af868b10a2 0xc5c187891f0f62 0x10fc3398b8705e2 0x171c56383470f3e) (w 0x15bc23b866f0b62 0x1f2446d82490caa 0x1f342a3858509f6 0x15ec3e5865912ba)) (q (w 0x13ee4828346854b 0x654152883308aa 0x7bc3e085870b0a 0x301c24742a5891e) (w 0x18e43df4655854a 0xca4149829b0cbe 0x5b428f87310dde 0x26f464846ed8d16)))) (q (q (q (w 0x1f440c3840f0f8a 0x19f431a87cb18a6 0x226c163865f138e 0x19cc17886ed0f86) (w 0x236c3e4862b089e 0x2b1c4c983470f3e 0x30e42d885c70f9a 0xdc41f884770bc6)) (q (w 0xa9424781950bce 0x18b433746ed8caa 0x8a414d87548e4f 0x1a2c3df87d101ba) (w 0x197c3e186390c6a 0x236c339825f061e 0x2b1c4c9879f0f92 0x1bb431687270b8e))) (q (q (w 0x1f0424782a50caa 0xe1c25841ef83de 0x123e20d8346854b 0x131a32acac7030d) (w 0x119c2a946ed8246 0xddc1b5884288cf 0x226e0d181948e4f 0x27ce1c985c114f1)) (q (w 0xe74577c1e50b5d 0x151421880091627 0x2d762bf85e68863 0x18225b3c1a3041d) (w 0xd1c2188be78c4a 0x18ec1ad835513e6 0x68c60d44318a8a 0x10c42a2863b032a))))) (q (q (q (q (w 0x27ce002823703b6 0x26fa603c1c7051d 0x1cbc31382410bca 0x168c1d18345076e) (w 0xd645048025004e 0x10c402c89f30012 0x6524dfc5450c76 0x9046038c8f83b6)) (q (w 0xd1c21686090c52 0x9450489bf072a 0x27cc0048359004e 0x16421885450c76) (w 0x26fc16a8872937f 0xd74002843690e7 0x221cac347072a 0xd041ac8a1f0866))) (q (q (w 0x21cc3098775072a 0x151431d85a300b2 0xe7c00443958862 0x26fe54f88738866) (w 0x184c12e85c31135 0xd6454289bf0c12 0x16a4218863b0686 0x26fe2a2839517fa)) (q (w 0x26fc1a3842d17cd 0x18ec2a2839517fa 0xe545fe89bf140e 0x2bbc1cac4310a8a) (w 0x2f9410749bf8a8a 0xd742af863b0a8a 0x10c42a2863b1412 0x2e433384ca8863)))) (q (q (q (w 0x27ce21986090c26 0x29e40fd86271135 0x27cc39785450b5e 0xd6454289bf0012) (w 0xe5453c84310686 0x23b21cac5450c76 0x280c0ca85c31102 0x187c2d6860b0462)) (q (w 0xe54218c5450c76 0x2f40d78008872b 0x189c31d86090c16 0x26fe0c087c291db) (w 0x151431d88ed0ad9 0x1792476c1e5072a 0x23b464740a7814e 0x151431d856d038a))) (q (q (w 0x1e2a476c3951086 0x1d342eb83f7013a 0x1f1c3e285071092 0x21cc42f839d009a) (w 0x189c30481af0012 0x654340837306f6 0x170c3e987cf0b26 0x7142b784310b76)) (q (w 0xe54421863b0ada 0x23b42d485b10b5e 0x16041a344318a8a 0x27ce2e1819490e7) (w 0x18ec2b681c5046e 0x23b42d483951086 0x27ca218c4310a8a 0x16a4218860b0c4e))))))))) (q (q (q (q (q (q (q (q (w 0x210c2b681c511da 0xe5631d8545072a 0x22218c39907d5 0x21426e88439736) (w 0x26a41f789990106 0xfaa476c3990a1a 0x143420689a98102 0x280e33187d293e7)) (q (w 0x1e0a503c4770902 0x164a42bc54110ae 0x12243d34a7986e6 0x120c40e4a9f8902) (w 0xce23d7ca9f0f5e 0xd142104a9f8566 0xedc5574aef8686 0x301e12e828a97cf))) (q (q (w 0x822647c3130665 0x2d41234c9180a2 0x21f2649c28f0516 0x3244107487d83ca) (w 0x32561e3806e9923 0x5540ad86750092 0xd044e488a0992f 0x326e16081949933)) (q (w 0x83a64ec3950fa1 0xe9c41a4c9f838a 0xb244f84ca18682 0x226e44d85469947) (w 0x5be3c5816f0f91 0x19d2652c1e3139d 0x1340384ca78b82 0x222e271888a9953)))) (q (q (q (w 0xd1a655c0cd0219 0xb0c6554cad8c62 0xd142514caf958e 0x1345bf4cb18682) (w 0x2b4631c8ad096ff 0x1f0a5a2c6371689 0x5cc5d44cb382de 0x32d60be8b389753)) (q (w 0x285a475c63511d5 0x189450e4a178c72 0x32de2038bfa943b 0x12125a6c5051699) (w 0x141c55044858a0e 0x2a4e1b88a929543 0x31da396c5030e59 0x64c5694c778d0e))) (q (q (w 0x2bb62838aec95a7 0x284a42ec68110b9 0x142453b4a138a1a 0x1d4e1a0875294ef) (w 0x2f32171c4e505c5 0x14243834bcd8a1e 0x2d4e2498b528e0f 0x3b24e6c6851399)) (q (w 0x2ed2075c0eb000a 0x140452640ed8c6a 0x29362828b4e8a03 0x3152281c50318ed) (w 0x1c5e84b4f847e 0x1d4e2878752976b 0x2ac237cc5070df1 0x142452c4ab18682))))) (q (q (q (q (w 0x2d4e2858b5294b3 0x173a1c7c681071d 0x12f41d34bd183f6 0x6ac55b4c5580ae) (w 0xc002812898ef 0x32ee2a085549973 0x16ce2da85b310a9 0x2eca42ac93d0665)) (q (w 0xcca013c0270abe 0x32f6156855f861e 0x7ec0f34cbf832a 0x330e2d180591983) (w 0x33061048c911981 0x654662c2ad0665 0xacc1568194998f 0x332e4b1867e9993))) (q (q (w 0x24a2666ccc10bc5 0x2fda667c1ad033e 0x7414782890c7a 0x6b450a4bf7800a) (w 0x1643474cd18c72 0x18e4668828e99a7 0x159c542859299a3 0x1f240c1878a950b)) (q (w 0x335e1f983f719ab 0x1cba66cc4d50f25 0xc3c0ca4cdb8ece 0x1144210853499bb) (w 0x1f1a66fc343068a 0x1cfc2bb4ce18a1e 0x1e541fb87fc8aef 0xe6c5e980088e7f)))) (q (q (q (w 0x20c004479587d6 0xa32672c08519c7 0x339e31c865f04ba 0x20d25eac63f17a9) (w 0x306c2b64ce98732 0xc1ce868e9837 0x33b61c3859c99d7 0x29a677c1e31811)) (q (w 0x2cc09540a78b92 0x33ce28584c899e3 0x33d6207840b030d 0x27267bc3c700e1) (w 0x46c1754cf98102 0xbf417d819499f7 0x17941ec85a699fb 0x340605982ea99ff))) (q (q (w 0x340e2e489831609 0x19d2682c1fb05d1 0x78c2d44d0789c2 0x18fc0d68a849a13) (w 0x342e1168194950b 0x2566042895907dd 0x4944b680bd05d5 0x343e16383329a1b)) (q (w 0x14ce2868533161d 0x192a688c67d12b1 0x305c1754d138ae2 0x143c2664c17824a) (w 0x345e09184c89a2b 0x286a68cc15d0671 0xc1c6854d1b873e 0x1bea68ec2ef05da)))))) (q (q (q (q (q (w 0x64c62b4d1f842a 0x77c4358ad298af 0x12245a64d2185fa 0x349618481949a47) (w 0x12ec21b4d2784be 0x30445a486329a53 0x11543304b49988a 0xdc43314d2b8c56)) (q (w 0x941ae4d2d86e6 0x34be1bf84cc804b 0xa2a698c50b0f8d 0x306a699c63f035a) (w 0x15c42aa4d35834e 0x102c2f34d37923e 0x34ee0928a4e9a73 0x1f3269ec34f0f89))) (q (q (w 0xb144884d3f872a 0x19ac29786649a83 0x351616389c69a87 0x21a6a3c22904e9) (w 0x351464d4d49812e 0xc141754c9b938e 0x352e31b88ee9a8b 0xa3a601c67d1805)) (q (w 0x353633e82b9033e 0xa2a6a7c1d71771 0x15bc586422f845e 0xc3c1898194961b) (w 0x18d430f865e9aa3 0x35562a0880a9aa7 0x355e199831303dd 0xb046acc5c90329)))) (q (q (q (w 0x19c26adcd57058e 0x30fc6ab4d5d8602 0x178c32d8b049abf 0x356c6af83131aae) (w 0x2c16341884e8cb7 0x8326abc68310a1 0x356e001801f03ce 0x6ca6afc1150f61)) (q (w 0xc3c19a4d619ab6 0x359620785e69ac7 0x30ba6b3c23514f5 0x1140ea4c2f83be) (w 0x6326b4c2d905b6 0x24220dcc1b904a6 0x10a45ed42538c5a 0x2ae630a8ab897b7))) (q (q (w 0xf3c1a78387103d 0x1a144174d6b87a2 0x60c19b4d6d8d12 0x35c616581949adf) (w 0xd3c1e84d738586 0x251e0c989469aeb 0x12c26bbc5bb0bc9 0x143c21848a99152)) (q (w 0x35e60d688388863 0x83a6bdc1af0ad1 0xe7c2d74d7d8342 0x36062f48c929aff) (w 0xbaa505c1af1415 0x1840a84d838466 0x361e219896c9b0b 0x16a6c4c1e50419))))) (q (q (q (q (w 0x4841cf807900c2 0x362e04088bc80b7 0x1662492c0791249 0x20c1064d8d92de) (w 0x36461cc8b9a9b1f 0x83a6c9cbe51835 0x2145e94d95810a 0x365e1cc89ea97a7)) (q (w 0x366603d839b07d5 0x17926cdc57b138d 0x2da433d4d9d883a 0x367e1c985aa96d3) (w 0x368645e83990da5 0x368e286840d0a75 0x10da6d2c21d17fd 0x2eda6d3c6130eea))) (q (q (w 0xffc3a94c7998f2 0x6044e486a89b53 0xd1426f8b108d53 0xb0433044df8a16) (w 0xffc4e44b118c46 0x36b62bf8c389b57 0x172433a8a7514d1 0xdec1ba85e69b5f)) (q (w 0x43406380ee9b63 0xfe468f4db38216 0x36de4a685e49b6b 0x2eca6dcca75118d) (w 0xf044e44bb3803e 0x36f64cc85349b77 0x18726dfc4d51701 0x1af43484dc1888a)))) (q (q (q (w 0x371656386629b87 0x371e12c825d0ce5 0x1b4a6e4c50b098d 0x30d26e5c8db09c2) (w 0x31a429e4dcd8b0a 0x25726e7c49d0c56 0x12546344dd18c2a 0x19ca6e9c5370a72)) (q (w 0x199c32e4dd58c3e 0xafe15f89f09baf 0x31ea4f8c2630ce5 0x344a6ecc1c71872) (w 0x13544274ddb8d02 0x24c41e283469bbb 0xb0419a4ddf8bca 0x26644c9853a9bc3))) (q (q (w 0x264a277c4ef09e6 0x13ce29c853b09e6 0x17d26f1c62b0ead 0x16b26e0c5f11b82) (w 0x2f41204de58a8a 0x379e31286728483 0x31626efc4551bbd 0x255262cc6110176)) (q (w 0x36ec53649558a7e 0x36ee27085390a6e 0x306a6f4c8b50a6d 0x18e45024deb8a8a) (w 0x179c2e58ac0940b 0x105424745cb8bca 0x27a2e5c5cb091f 0x32446374ac180ce))))))) (q (q (q (q (q (q (w 0x31be0d68bd50516 0x19c26f6c3df041d 0x31c26f7c26304be 0x37c60cf8c719922) (w 0x2e726f9c5410be9 0x37d60cf8b9d9922 0x19826fbc1971981 0x2b44316858f06ee)) (q (w 0x9646224df98c72 0x28026fdc1930c5a 0x29ea500c63f038e 0x65c2ab4a7b8462) (w 0x29ee31e8a7a9bfb 0x179a2dcca6b0b71 0x21ba20dc57d0836 0x1d042ce486f8c7e))) (q (q (w 0xa2a535c5410efe 0x1afa6ffc25904be 0x16241a34e0189fa 0x38160cf8c929c07) (w 0x14da703ca931489 0x106445a4e099326 0x374e0bf8dd29c17 0x562706c2af1955)) (q (w 0x6ac6384c95992a 0x2a560f08a949c1f 0x83a708c67d0de9 0x38560398e13832e) (w 0xfa2600c0851801 0x17142d54e178692 0x38660f18c648b8b 0x84270dc1ff1111)))) (q (q (q (w 0xdec01d4e1d810a 0x1e441f9879a9c3f 0x31d40ca47919866 0x30ce0e2828e8f37) (w 0x128a63ac5830ad5 0x198432f845506ee 0x388e20789e89c43 0x1e82712c1d70419)) (q (w 0x1e8a062c6a3018a 0x1e7a351c6a3131a 0x19f451847a181ba 0x18b41618660931b) (w 0x187c3974a318cfa 0x367e2e08d9e9c4f 0x187c714c9ad0329 0xc2418281949c57))) (q (q (w 0x133c4b485f29c5b 0x38be157819492d3 0xc246824e318572 0x19f4718828c9a0b) (w 0x2a8e1848aa29c63 0x29fa719c5890bcd 0x16aa53fc0590b46 0x13c095439f873e)) (q (w 0x38c66858e309c6b 0x324a71bc0a703dd 0xa743a54e39834e 0x198a3a5c7d30f7e) (w 0xb0c0ca4e3b8af6 0x23d41d684b09c7b 0xeb6269877f109e 0x4aa71fc06702ad))))) (q (q (q (q (w 0x3512720c003000a 0x223a721c1951a16 0x14098488f8cfa 0x103c5604e458006) (w 0x391e17882029583 0x38fa724c62b0cc1 0x161c3314e3f8632 0x393606681029c97)) (q (w 0x393e18c84f917d9 0x2e0c46c81c51925 0xc646214e518cfa 0x3340834e538b86) (w 0x33ee11c8cfa9cab 0x395e46f898d0011 0x2272cc5891ac9 0xde45344e5b8236))) (q (q (w 0x34d272ec1070206 0x278a69ac67d0a8a 0x33843e24e5f8452 0x364e33e8d929cc3) (w 0x19c433985a119b5 0x2f846084cdb8cfa 0x398e072800897c3 0x392e33e82cb1c95)) (q (w 0x399616186230cc1 0x1a2c14e84810c9d 0x39a611a82ea9ccf 0x652735ce4b0329) (w 0x201a736c3070606 0x652737c7d7053a 0x33c0834e71862e 0x8a421485f49ce7)))) (q (q (q (w 0x1a2c0b387e29ceb 0x182c05e887e9cef 0x39ee33e8e798c12 0x19f430482410c15) (w 0x6960d28d349cfb 0x19c269ac1190d25 0x7342d882e90bfe 0x14fc2a5859d0b2e)) (q (w 0x34d608b8d349cff 0x197a740c58b068d 0x10942654e838c46 0x303e0cb8c0e9d0b) (w 0x28ba213c4270de5 0x19f44eb4e878b8e 0x2004550881e93af 0x3a2e1898d029d13))) (q (q (w 0x3542746c8b91901 0xc3c6224e8f8b06 0x8c0824e918326 0x964133860a8047) (w 0xc3c5d3460b8cfa 0x5960b2878a974f 0x19f4146898d1cc5 0x64c3138c44931b)) (q (w 0xbac46f812a9d27 0x5b60b6879e91bf 0x69c2c18d531925 0x5843d84e958cfa) (w 0xd3c41041618f3e 0x3a661588b589d2f 0x1eba068c0af01a1 0x5dc6294e9b8a26)))))) (q (q (q (q (q (w 0x1e2c0b5879e9d3b 0x37fe6ff8c9282d7 0x128a74fcb870e5d 0x354c46c8b870b16) (w 0x3a8e22684a89d43 0x33aa745c1931d15 0x29245b84ea590be 0x48c27586ed05d6)) (q (w 0x29261f988508ddb 0x38e25b8c1770621 0x2c6a71cc1910c7e 0x187c50a4b1b8626) (w 0x3a9e2b8885a942b 0x2c6a754c25d048d 0x260e18985c31306 0x1da41fc83fb1d45))) (q (q (w 0x21246ab89b710ba 0x1c545a64ea38ae2 0x26ce07289b29d57 0x22382c5410e09) (w 0x3abe1f88ead93d6 0x3ac63c483fd0f75 0x33da62ac3b918a9 0x142c3e44cf78402)) (q (w 0x14262848d749d67 0x30ea62bc25f18ad 0x1a246d24c3b8a0e 0x13fe27f8dbe9aeb) (w 0x260a6d2c65b1d15 0xac467349838326 0x2fde00f8bf699cf 0x31f2680c0b51a01)))) (q (q (q (w 0x13b44d34c7d8d02 0x340e0c98d02934f 0x373266fc44f19bd 0xaec7284dbf8686) (w 0x394615d8e949b9b 0x211250ac6351429 0x14146b548458d06 0x13be28684ee8a0b)) (q (w 0x36ea376c30b0dd9 0x165473f4d6b8a16 0x1e5667287949b77 0x39fe2a2863b0c11) (w 0x31ba580c6351601 0x141c1524c6f8c7e 0x141e31289a6854b 0x39424d3c1911b99))) (q (q (w 0xc646d74dcd8322 0x1e5628787949b5f 0x10e422883451559 0x13543c44aad928a) (w 0xff466c47898f26 0x26dc428886d1d62 0x39462e485e499b3 0x231c3398aab1959)) (q (w 0x3a560cb82889d17 0x1f2a6b1c2ad1ac5 0x21843e24d3d9a7a 0x1f1c1a7842509c2) (w 0x3ac65a6847308e2 0x18cc29a8b1d15dd 0x3ad627089ab12ce 0x129a13fc27f05d1))))) (q (q (q (q (w 0x1084512c53b144a 0x3aac3c24eb7933a 0x14e44328a989d57 0x3aee4e4853a9d73) (w 0x3af629b84951535 0x19ca75fc34f1015 0x2892760c53712ce 0x14225aac53b16aa)) (q (w 0x26745aa4ec387ee 0x2d562708538933b 0x22762c19f11c5 0x12243cf4ec78472) (w 0x9fe13f867e9d93 0x1f2201dcdb10075 0x20c6754db182ca 0x3b364cd81949d97))) (q (q (w 0x23c2eb4ecf953e 0x3b460e28b9c811f 0x34de3e78d370f95 0x21a702c1911c09) (w 0x31b413f4be597ca 0x320466282b31822 0x30b4663427f8602 0x1afc13f4cc592fe)) (q (w 0xbc40e682d884ff 0x3b4e18a8332998f 0x323c6fa855f0329 0x3a9c3e5455f84fe) (w 0x3b2476ac7cf0fa6 0x157c14982b50fa6 0x1f1466b85088abf 0x1c2c5d780730f96)))) (q (q (q (w 0x6543c2819f1256 0xccc18787cf030e 0x3324769855f1306 0x3aba769c55f1306) (w 0x133c1cc8ea51736 0x21444db8cd90f22 0x157c0b987c90a92 0x232c0ae8ed302fa)) (q (w 0x35c75887d099b3 0x1f0416c821f0512 0x33740cf8209039a 0x1f2c149833305e2) (w 0x19ec38a86a11daa 0x157c13f89830f0a 0x3b243e9455f99b2 0x33640c0855f1d5f))) (q (q (w 0x37d40ca455f8d7e 0x22dc54f819499b3 0x157e2af8a9f9ac6 0xa92758c4d51025) (w 0x45426a8503114e 0x3b260cb8cba914f 0x3522769cd5f0f8d 0x2fdc2dd8d7719fe)) (q (w 0x67c4958df51922 0x3b3c66285490566 0x30b465e86bf032a 0x9fe52b827f0abe) (w 0x157e27a83151d81 0x36226a4c19f1921 0xfcc2844d8980f2 0x5b60b687c29beb)))))))) (q (q (q (q (q (q (q (w 0x11ca760c3f11c2d 0xc247214ecf81ae 0x33ec0044ed585da 0x390a67dc30b152a) (w 0x1f1a721ced503ba 0xbaa755c7d11d56 0x5c40814ed59d8e 0x39c40aa4ed7818e)) (q (w 0x31f276cca691c7e 0x85434b877b03ea 0xa9c151844d0df6 0x21243a68ea710ba) (w 0x3b7601981949db7 0x3b6a6bfc1e51afd 0x355c4db83f907f6 0x17ac2374edb8902))) (q (q (w 0x2041f6834913f2 0x26941f887eb0f1e 0x21747518d571492 0x1e1438a88490e52) (w 0x3b6c24087810e72 0x5460b881508bd7 0x17ae13f85eb0f95 0x3b6e0f1823905dd)) (q (w 0x1ec276fc19f0329 0x33ec770c7c302ce 0x5746c28ee099f7 0x3616123825904b6) (w 0x1f12755c4811d55 0x155c1a78d371d4a 0x3b8e2a48289032e 0x1094772c4eb098d)))) (q (q (q (w 0x3b8c06b84711d56 0x3b842898cb31b0a 0x10241c74d858902 0x18241fc853f0a32) (w 0xd3421284450952 0x15c406b8ecf08e2 0x18f42f486150902 0x1cbc5cb8e72888b)) (q (w 0x38fc0ca44a98c12 0x14fc2548a7b09d6 0xa3c0cb819f0aaa 0x5b46c2863d088a) (w 0x1ca40ae8ee11966 0x1c5442487690e9a 0x1ce43bf87410f0a 0xa4c2b885130f02))) (q (q (w 0x120442e86151d4e 0x29ee00487cb19f6 0x3b5c01980351db1 0x31c2408ea70526) (w 0x39477085131966 0x1f2c13f815d02da 0x29ee2f5827f14f6 0x3aaa67dc11f1dc1)) (q (w 0x1d3439480d7088a 0x1e1438a88490ed2 0x120442e877f0e82 0x96c72e815a888b) (w 0x574771824704b2 0x96e770816d000e 0x18f41478b7d0951 0xa4c30a844504b6))))) (q (q (q (q (w 0x5742408ea710ba 0x15c4770816d000e 0x4843e587810e72 0x96e0248cfb1dc2) (w 0x1116083846b0205 0x19cc69b85c31ce1 0x65c2508a691346 0x41c01980350c7a)) (q (w 0x185476b828d0512 0x1ce4753885d0526 0x32cc0b6815d0f02 0x12043e58ee10a26) (w 0x2405c80b3015a 0x17ac13f8a7b04b6 0x347a12dc7d30f9e 0x278c1fd84410496))) (q (q (w 0x13fc19489b7075a 0x135473b81151bba 0x1c8442486e705ee 0x8f457a424b8f0a) (w 0xe1c38343ad8c7a 0x11ae02c8b248883 0x37ca250c0790419 0x3b6c00444a98852)) (q (w 0x17ae55087c489ff 0x215c2f58349121d 0x842383c7cd0fa2 0x17ac0cb808308d6) (w 0x1e1438a87d10e0e 0x12046ab87cb07e2 0x1c1c0f289528e0f 0x1f32383c25b0a92)))) (q (q (q (w 0x1c1a487c7c50df2 0x270444347078d7e 0x20f426783f112ba 0x27063c089b71aae) (w 0x1ddc1a48a4d0fa1 0x2bd61dd85e494f7 0x38a592c77707ce 0x2c942f587f1139a)) (q (w 0x5c1b188d30d56 0x9b45a68a4d0692 0x243e880a507e2 0x1da438a84d109a6) (w 0x21243c289b710a2 0x9fc383848104b6 0x67c67f820e81c7 0x2aac0ca83a30d57))) (q (q (w 0x1c1e2dd85a714c2 0x96c24089c101c5 0xd1420084fa81c7 0x38e35f80e296fb) (w 0x8220dcc6c70371 0x38c3e34cfb833e 0x21243738ab481c7 0x2e165c28ed4956b)) (q (w 0x36e2169c1c105a5 0x2f44fd4d1f8cda 0x361618b815893f7 0x1f2c3e887050f99) (w 0x26dc3ad8741099e 0x12043c0877f1382 0x1faa071c0e304b6 0x1afc0714705983a)))))) (q (q (q (q (q (w 0x27063ab83e681c7 0x307609281270011 0x1ec26dcc1250011 0x37ce4db87c709aa) (w 0x47e0718009023e 0x38c08f811b1be5 0x47e0718c1d0902 0x17ac25983870ffd)) (q (w 0x17ae3e884291d12 0x2c941af834114f5 0x1e1439087150bd6 0x43c3e3885107e2) (w 0x17ae12d80e30902 0xee450f86ab1251 0x1b8c2d38bc70e0e 0x152407185eb0b76))) (q (q (w 0x2e3c66045eb84b6 0x2abc1a185e50bce 0x133c1f88aab0f2a 0x17ac12d89b710a2) (w 0x7cc2dc46ab823e 0x1f343d885971cee 0xa9c3e087cb123e 0x65412487c3156a)) (q (w 0xdfc61681e719f6 0x133c3a083b11736 0x4744db877f10a2 0x38c2e886ab000e) (w 0x47c13f85eb04b6 0x15c027868e83e7 0x7ce24081f28493 0x298433a811d0635)))) (q (q (q (w 0x169c5e384bd0012 0x17ac0f985bb0dc6 0x96c13f8549023e 0x184a071c6bf01c6) (w 0xe8a08fc0b90176 0xa943e241f387b2 0x2bb43e245b98f9a 0x17ae3e387cb0fa2)) (q (w 0xd1a355c54119d9 0xd41af4707889e 0x20420783ed0142 0x32cc0b6815d0bd6) (w 0x9fc24086bf0a26 0xfb22f5c25b01c6 0x3b823cac081081e 0x9fc07185eb1dca))) (q (q (w 0xd3c3ca87c494f7 0x29ec212846f0692 0x32cc3e587810e22 0x9fc071825b0a26) (w 0x17ac77088a50902 0x3a52071c27f01c6 0x10ac21345eb8526 0x10ae2078d98884f)) (q (w 0x264a3cac42d1331 0x2f4c45e48a58722 0x2eec1a18bbe94f7 0x19bc53182e5060a) (w 0x2e3e27e8dcb0cea 0xe642d782e51355 0xd042e08a26983b 0x37ce0f082ee9b33))))) (q (q (q (q (w 0x65271fc58b0cad 0x13842634e5d9186 0x236c27e80b3016e 0x39c653d80090da6) (w 0x2f44c585eb1a6d 0x2f04263876b0e6e 0x17ae70087d109fa 0x173c64782831981)) (q (w 0x18c41898cd88507 0xa0c337867514c6 0x1e7c2f581250c72 0x236c45e84df0d52) (w 0x1f4c2b887cd0da6 0x372c3e7884b0c72 0xa0e70087cb123e 0x1ec4377815f0ded))) (q (q (w 0x17ac4c5811d0ee6 0x3b7a2f5c6790552 0x117c10789770c62 0x26641ec842f0196) (w 0x17ac3cf89c90a6a 0x236c45e84df0f82 0x18e43e985710f9a 0x372c5cd87cf1096)) (q (w 0x1f2c48f84fd0da6 0x39c414187c31c02 0x2e3a141ca7b0012 0x49411c82ef17a2) (w 0x1b4c46d88bd09be 0x212c70082830c72 0x2e6a141ca7b0012 0x2414183991b96)))) (q (q (q (w 0x22f43698a7b09fa 0x244c4be887a8507 0x236c45e84df1b96 0x10e22f5c0070da6) (w 0x13f426684c909ba 0xe6c12486a991b6 0xa0c70086d3000e 0x92645e84fd14f6)) (q (w 0x64c0ff89671355 0x173a141c4e114da 0x13f453682831732 0x1cde46d84df09c2) (w 0x1aa23b5c3451551 0x241cd89d10d7e 0x236c2058a7b09fa 0x3362354c6d30492))) (q (q (w 0x33141808913861e 0x2c46c2819492ef 0x4740f38ee519f6 0x1bc4bb81850dda) (w 0xa0c5fc83ed1b16 0x27245998547075a 0x13844c285391326 0x102c3a98a7b09fa)) (q (w 0x1c369824911b6 0x1322124c8bd0d52 0x212a354c39b13a2 0x38e2124c2490c7e) (w 0x24fc4bd49779402 0x22fe10e88be930b 0xa7c14e89bf0f3d 0x26fe12487be9317))))))) (q (q (q (q (q (q (w 0x22f427e8da11615 0xc5c1828cb893a3 0x15f42bf81951d16 0x24ec1ad801f0ad2) (w 0x2806320884a9277 0xa0c2a582491276 0x137c4c989d10e6e 0x13f426388bd11b6)) (q (w 0x22ac178897a8507 0x9d430a86d10ce6 0x1e7c114829f08c2 0x25b43e087a10fa2) (w 0x131c08782830012 0x1aa43e989c9137e 0x22f446d84df1326 0x24c4253428389fa))) (q (q (w 0x1cdc141844f0da3 0x22f426f89c91326 0x236c27e853511b6 0x28e442a85ce8507) (w 0x35ea26fc1850602 0x22fc3cf493b8ade 0x5ec0ba87c30f42 0x1f0a45fc15d11b6)) (q (w 0xa7c14e879f13b6 0x2b422f861508c2 0x1f4411488bf0252 0x26643e789bf0f82) (w 0x22c43e9840d0f16 0x236c141840b0e6e 0x118627e84c7117a 0xa7410e893b0d39)))) (q (q (q (w 0x137c00489db0f86 0xf5423086ed12da 0xfc41248679098a 0x1e2c3e789bf07fe) (w 0x22c40ae87d3081a 0x17ac2a584fd0e6e 0x22f446d82830816 0x92443d84531402)) (q (w 0xa0c205899907fe 0x17d21eac8bd11b6 0x14fc114897b127e 0x1f0409486e30fa2) (w 0x22230c10f137e 0x5042308a8312b2 0x1324212867305e2 0x36844308b1d1736))) (q (q (w 0x102c39b88b107aa 0x22f414184fd1332 0x258433f43d591b6 0xbc40a08461183a) (w 0x19cc5cd84c9084a 0x29743158da110c2 0xffc4cc83d517e6 0x22f4141840b080a)) (q (w 0xa0e36988db09fa 0xf564df898b11b5 0x22f43548b9b1d59 0x24c427d446189fa) (w 0x137e46d84fd0a6a 0x19cc5d18141135d 0x18ec21686251742 0x19e4047874e8bd7))))) (q (q (q (q (w 0x3ec11080c30b66 0x1e7c015827501fa 0x361c3e087a10f62 0x1f0c0bd80850012) (w 0x236c27e878b1082 0x5744df88bd0506 0x1dcc36b86ad0dde 0xf5447387711266)) (q (w 0x219c04087cf0ae2 0xd1c26f836106d6 0x1f2c6d489c90bd6 0x11dc425863b0d52) (w 0x13f412485350a72 0x1f3445e88db0506 0x141c4cc402b8fa6 0x22f4015840b07fe))) (q (q (w 0x1182015c28311b6 0x13f445e8535114a 0x255a047c8db0056 0x26645b9862116ae) (w 0x22f4047840b080a 0xa0c46d802b0c6a 0x21843ca84608057 0x236c01588bd1b42)) (q (w 0x236c27086d30506 0x10b44de402b8da6 0x35d43f0408f868a 0x3752061c7d70f1a) (w 0xe9207dc61f17c6 0x312c30640fd876e 0x3ee31a80fa8493 0x414085826101a5)))) (q (q (q (w 0xf5635187d48507 0x1d2a230ccc10bc9 0x243c3e344df8056 0x5ae0b587c889fb) (w 0x26da186c30d1bc1 0xefc37e45b38056 0xc361868194877f 0x13ca2f5c02b1091)) (q (w 0xac427467982f6 0x1ab659c81948d3b 0x1b4e0b98ba90622 0x1fd237ec41913c1) (w 0x1f2239bc8ff1ada 0x16ec53a474b9dc2 0x1dc61a08b268e9f 0x1dce3e283f30f9d))) (q (q (w 0x1fd2348c2a30d21 0x201a3c6c6870d16 0x1f3a3cac7fd0d06 0x1832403c7d30d02) (w 0x57419b48418cce 0x212e6af82da9093 0x1ec2427c8710fe9 0x57e3e1879f02be)) (q (w 0x2d42433c2351825 0x219c1754871952a 0x6bc5c5486785da 0x22fe0d18c74917b) (w 0x21c654a8e5b10e1 0x302246dc1c10ad5 0x33b2473c32905e2 0x58c3c548ff839a)))))) (q (q (q (q (q (w 0xac4dc490f8f62 0x24fe1848af29277 0x1caa4abc9bb0519 0x87c4a5472b8056) (w 0x6b45ea82910526 0x11be015846e9297 0x146a28fc02b0a3d 0xac258451b8056)) (q (w 0x12be01584ae8963 0x1472256c02b0959 0xac28c451d8056 0x11ce01584728a33) (w 0x11c223ac02b08e9 0xac25944718056 0x21d601588748967 0xf421e7c02b079d))) (q (q (w 0xac1e643d18056 0xf4e01583d2879b 0x1d524acc02b1349 0xac4f347558056) (w 0x2136015884c9317 0x1e0233dc02b0cf5 0xac3bf47818056 0x1e1601587848eff)) (q (w 0x3a3c1c02b0f05 0xac4f2400f8056 0x26be0158a7c934b 0x1c7a021c02b0085) (w 0xac1a9471f8056 0x2146015885086a7 0x215a4dbc02b1701 0xac56c48578056)))) (q (q (q (w 0x211601588449373 0x1f8a3b6c02b0ed9 0xac42e47e38056 0x26ee01589e290bb) (w 0x355a454c02b1151 0xac58249bf8056 0x1dee015877a93a3 0x29aa4f0c02b1bb9)) (q (w 0xac5b449e38056 0x279e0158e5e93cb 0x3a9a500c02b1d45 0xac42d4a6b8056) (w 0x9fe015827e90b7 0x96a071c02b01c5 0xac524425b8056 0x29ee0158b4a9493))) (q (q (w 0x2ad2125c02b0495 0x308c146402b8056 0xa3a53ec1951a16 0x29f653e819f184a) (w 0x17944fa83bb1489 0x2db44c94a838816 0x2ad612f81949553 0x11ca56cc073041d)) (q (w 0x1e843df4af38e2a 0x102c4528b0e960b 0x255c30748a58a16 0x187c44a8b068c1f) (w 0x16fc2f248958c6a 0x2c1e4ee87d092af 0x22d2454c1151151 0x161445a4b0b9b7e))))) (q (q (q (q (w 0x18d45884b1d8cba 0x83400f81b29623 0x1dbc29a4b278412 0xfc403985089697) (w 0x19f4294866096a3 0x8245d9820c96af 0x2e0605b843c96d3 0x320418082c115ad)) (q (w 0x75c61f8c80971f 0x18b40ca4b8f971e 0x30d25d0cc451733 0x10447434ba38c56) (w 0xca41498c6e9767 0xac460386609783 0x306c0ed854a97c7 0x14ea5f9c8bd0412))) (q (q (w 0xed42ed4bf99bbe 0xfe4394874d0a3a 0x19842c28b16876b 0x2c40ac43f98cc6) (w 0x2c5e0918d1c82b3 0x301e001800701d1 0x2a622180a90de5 0x69c2bf82b90395)) (q (w 0x110e3158a0c8397 0x15da2dfc5bf1111 0x1bbc33d41bf837e 0x1bce1bc803c8aef) (w 0x304e0bf89c90a79 0x271a0f9c3b703e5 0x2d140e0834708ae 0x30762c186370ace)))) (q (q (q (w 0x92e34381670495 0x312e2908e3f1169 0x338a63acb4d0fd9 0xaec1464cc59c3a) (w 0x6b460c4ce38c72 0x10d406a80be9a3b 0x10d6214893a81ab 0x34de33e82af0519)) (q (w 0x11d26abc1250a21 0x1a6c3888279181e 0x12e42884c0f8cfa 0x35ee5638e4a9adb) (w 0x2e8e2c38ba30cb9 0x2e8c29085271551 0x104427d4ba38cfa 0x361e1a083451b0b))) (q (q (w 0x1522574ce0315d1 0x162461a4d8b9b5a 0x36fe21484b29b43 0x19846e5c25f0ce5) (w 0x19826eec67d0c5a 0x378633e862d1bde 0x11c2700c1fd0145 0x1f3a701c71d0e22)) (q (w 0xd1a71cc7c30d12 0x2cfc23a4da19b42 0x15ac29f83490bde 0x19f433181c113fe) (w 0x26164c28bda967f 0x377271fc1ef0fa5 0x38fa72dc1951326 0x397e3e1868503fe)))))))))) (q (q (q (q (q (q (w 0x652738c9710329 0x378673885211bc2 0x148c208841714bd 0x23e45718de11ca2) (w 0x297e72f88a30f86 0x19d42918bfb1169 0x396c3338b1c95c7 0x172433e8ba31326)) (q (w 0x23e452f8ae30b8e 0x1a243e787c31146 0xee41d148f98f86 0x2b8e31c89ec94bf) (w 0xfac04e804d19ed 0x19741298194809b 0x27665b85850b92 0x1e3440c86890fdd))) (q (q (w 0x28646928670963b 0xd1c2768a5c9747 0xffe58e840507fe 0x334a6f0c62b1101) (w 0x334e0f380030106 0x396e2f185871745 0xbac47a810f095d 0x190c6f08e3e9cbf)) (q (w 0xffe47d83ff0eae 0x378640a868b0fe1 0x171c2c283a713e9 0x270c2f285e708d6) (w 0x20b434487f69ce3 0x65416581849ce7 0x23ec3328c571102 0x2c7429a84f50a76)))) (q (q (q (w 0x10a44424e7791f2 0x1a24214880e910b 0x294a3c6c78d110a 0x15642bc8475002a) (w 0x1d7c1c6873b0e2a 0x15042f7871f0eba 0xe3640788271042 0x119c3ae85d31b19)) (q (w 0x1fcc3f885410bde 0x18543c6838d0d12 0x29447e8e731cee 0x27d45fa800906c2) (w 0x1ddc1d3834913d6 0x133c0e6864308d6 0x39c458e853509e2 0xd8647c88fb07fe))) (q (q (w 0x1dda1c6cab50cc1 0x13c41b0846797e2 0xffc7388b1d0a6a 0xe321b0c8fb11f2) (w 0x22a43f2438d935a 0x35cc33285871746 0x1c7438885010f46 0x1fdc1bf8429095a)) (q (w 0x258431a87d50b4e 0xe343da87ef0c72 0x133c53488b505e2 0x734440895d0ce2) (w 0x28bc50843ff8b76 0x18ac235c757068e 0x32dc47c87ed07fe 0x32dc23543ff8b76))))) (q (q (q (q (w 0x22a468487e488d7 0x22b44b085a706fe 0x22d4178838d0f6e 0x257433884cf14d2) (w 0x23e4235862b1102 0xffc3458cb7039a 0xd8471c85bb11f6 0x205c34587f286c3)) (q (w 0x19fc31c8b68871b 0x110c1b085e311f2 0x23ec2038401068e 0x199412f8c4e87ff) (w 0xd841ff85c90bbe 0x101c20083470c56 0x308c56b43ff91f6 0x19942ef8afc88d7))) (q (q (w 0x18e46128b268a03 0x4b405f80088ab3 0x7c140827b0106 0x116c104820d16d2) (w 0x396c33b8a6908a2 0x14042ac89df0cba 0x110c315836107fe 0x23ec2038401068e)) (q (w 0x171c2c28a46817f 0x35dc2f289c30bce 0xd867288ab484f7 0x25c41ffce510329) (w 0x23e405f827a8887 0x183205fce3911f6 0x2ad2280c61f0c6a 0x19cc4d6866115f2)))) (q (q (q (w 0x375a2acc62b09ca 0x15e64638cb70b0a 0xe441a389e90139 0x1d5c2bc88951532) (w 0x2762ac88f916ee 0x27458e84e11b79 0x2204ec8f90ab2 0x3a941cc8b9b1a22)) (q (w 0x14d46d4840514ba 0x18dc47c8b1d09c2 0x23ec05f809d12c2 0x10161728d3a813b) (w 0x156640d868b0fed 0x2fc04e8b771145 0x1cdc24c8b1c813b 0x4740ac84c6817f))) (q (q (w 0x27449880be82b3 0x24244f48360817f 0xd1c24988a286c3 0x15e604e80bf0722) (w 0x27242e9c1410309 0x15e4484840b0a72 0x2efc46384570ce6 0x2741c88347089e)) (q (w 0x2c722bcc8f9017e 0xe442bc87371326 0x174c6ea4579813a 0x33cc4cc8a990a72) (w 0x2c7424e84e10926 0x15e404e88f90e6e 0x113c58484388ba7 0x23e446389651736)))))) (q (q (q (q (w 0x174c2bc80bf013a 0x27bc35488428bbf 0x177c484840b09c2 0x15e647c85790ba6) (w 0x124c4fa8bb3068d 0x9640ca45d38816 0x7046ea860d1c36 0x15ec2b2856b0a96)) (q (w 0x28b22efcd9b0c6e 0x1a2c44646a991f2 0xac43f28bdf0fb6 0x153432185d115aa) (w 0x386c33b471f8526 0x1b5c38f81950b92 0x159c52681970e2e 0x1aa42a58559183a))) (q (q (w 0x18dc6cd85df0692 0x15e445684770af6 0x115c2008b331066 0x177e04e8757089e) (w 0x228a00bc01716e9 0x27405f88fb0ba6 0x18d430445d391f2 0x174e2e98e388cef)) (q (w 0xd1c39b84931639 0x2fc04e83931666 0x2db41d3471f8ba6 0x2df4522475d9486) (w 0x242439b840b0e3e 0x174c2bc80bf11f2 0x23e42bc827a8f1b 0x1f0c34487cf0f1a)))) (q (q (q (w 0x2fc04e8493025e 0x36400b412f8f1a 0x1d6c5a68a4d049a 0x268a00bc4290e22) (w 0x5c3a185970b62 0xfc33b85590a82 0x113c24b83a70f4e 0x2194200843f08ae)) (q (w 0x1e34342837f08ee 0x37842bc88ad163a 0x205c2a3809d0ba6 0x4bc3e1868b0e3e) (w 0x2c74595871f0eba 0x27447c878d025e 0x5e2e98579017e 0x115c6cd83610ce5))) (w 0x28bc59585c7068e 0x2744848b1d0bbe 0xfe00b85d3017e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(7,123624987840968476690931730),(11,1035941726634770561),(17,65288156192370657376403591),(18,113263121064087),(19,128106460790951),(21,66495642990271412040040480),(29,1085459878837821574),(31,1008920128870547585),(33,6774587278111916776881606179225670),(38,586850681679036727779059155080),(45,1058466319492587659),(46,15717511525130361974661126),(47,13651113095330943262770),(71,73450877617735296687448270),(78,972891331851583617),(83,1974445),(84,28110587807869520008265734),(95,932355636670365825),(97,911196412064095052748571549750),(98,1116992773347090489),(104,954862089062776981),(106,40213568962728286106120015399418511507),(113,614087780911355058662230925409),(117,12215058583),(118,1121529913046163637),(123,129205167079578),(125,75264598379541166459986072),(126,1053957225595887754),(143,1108019114163789971),(150,119859250954395),(159,128453091245534903689412656),(163,121508115734677),(166,66801121396443998319747208),(168,56825306493165181198278796),(172,67103500542396034423349388),(175,105563586494497),(176,85772108308513),(178,85771571437601),(181,123155504037921),(182,105563317608481),(183,123154966519841),(198,222104838832168),(210,4990074472390318921642121501155481),(220,35364179619045444489150503),(223,36271648864101102483046444),(229,8892371075658583056529),(247,16712081580),(248,1163307),(249,981899631356141706),(266,1842034374364004401),(268,106115422896298),(275,17833685210871661313736710),(279,9076626847213997572243),(288,950361788171845811),(292,74962403921718345498804402),(293,4169401059854355226653),(294,112443752355270242096283730),(296,123709890822301),(297,1103505066894467201),(301,614090803521227667738425557089),(317,9187564038277975113935),(319,1117014766332076160),(321,534854175943384603354314457224),(338,12765628834750780792858),(341,284754017687061764280986845206),(351,1013416031648391321),(361,9150449853405299269784),(363,7505387856700126030729720984199195),(369,8966135555399117086907),(390,9187347838004714799261),(392,106114483224733),(415,220457719136328),(425,103375185313602399072010312),(432,72846045709980717949591681),(439,8486398591398652985478),(454,1053965470992965738),(455,7464226349789387355817909219360840),(458,16309379303),(463,1062978719373934731),(470,1094498968963309715),(474,124524082295749764014538784),(479,16175046861),(481,51989713904173907562283144),(486,1504246261309063238),(487,1504246261309063182),(488,1504246261309030414),(489,1504245711217672206),(490,9150449851754151936057),(508,75264709154581202838585528),(511,132505111265448),(513,116562259992721),(514,120409208348827),(516,1630361895557636173),(525,132506654941329),(529,1080987070167130256),(531,4243124977508542398470),(533,8892330563055696093323),(536,1058466322915647630),(538,576523980396781594),(544,32342123378474598116483142),(545,1085497267334021288),(546,455612715245090992391564951686),(549,16174915729),(560,1085496167016906918),(563,4746655843562909427997656691105996),(565,8929070911222122463402),(567,188022394601542),(568,188022394601494),(569,188022394503190),(570,188021991850006),(573,222659225526348),(578,12322906983029065515087),(583,132505379938449),(592,11409694859),(594,136354476007576),(596,13651108587333000847410),(598,1558296054712647754),(599,1558296054712647706),(600,1558296054712582170),(601,1558295504352788506),(623,9150404786065225777184),(628,66196252509633430609363084),(631,9187491980133442781341),(633,9187491980683265704093),(637,132505379930312),(638,8634058124473125273682),(639,8670811988389457379462),(640,136905506832562),(641,12987016787981905813536),(642,100953940049925979601756174),(643,8966198612391372693708),(644,1504258905759932430),(652,12987084341976316444752),(653,12987084341976316444704),(654,12987084341976316379168),(655,12987084341976047943712),(665,8486515703133456908449),(684,1089994268011929714),(687,614091407799670039816562802845),(699,2629760),(717,1914089222441615402),(726,1121529913650462902),(729,576514084792107040),(732,12766200854575686836250),(735,1121528814138876077),(738,1058458625931321514),(741,1121528812594897041),(745,932356186426179713),(757,3383424),(766,8966203116540420317386),(768,1112522713321660573),(773,1094498969231794357),(775,4990076950688064641679241797623986),(804,8302034753246746378385),(810,75263897389748968135819408),(811,1121523865061089449),(813,16712081601),(827,1121530463943147730),(828,9187491980683265974429),(829,3539072),(838,213856219643910),(839,8486502186836680622214),(840,14315218372491477352488),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,34758831188952051322503190),(845,3449143),(846,576514084792041504),(847,2810167),(848,3547451),(849,1116998270905163831),(850,3481873),(851,3547409),(852,133606166495361),(853,109412029908202684592807978),(854,869293695673041049),(856,3514653),(857,102816485294234),(858,216057524879400),(859,3910943954999190028298),(860,220455571390504),(861,3187015),(862,3186983),(863,16309272759),(864,3186987),(867,222656742391880),(868,136902151209143),(870,3350827),(871,3383607),(872,1117025213303390360),(873,12953297049),(875,3547447),(876,3383611),(877,2744635),(881,129207784136843),(882,136355079839911),(886,1089993170312716445),(887,3547457),(888,136355885244595),(889,977373488317800582),(890,1107986675685073031),(891,96718788228419618752167965),(892,4722848418613416312911),(893,224306009833544),(894,8302034751047320412305),(896,134156593627341),(897,3088719),(898,1035941176878358592),(899,119311173255368),(900,3481935),(901,3514703),(902,3023191),(904,3449175),(906,3514711),(908,3383643),(909,1108012515953549478),(912,3514715),(915,1094503917571219657),(917,316949224343182217754622492704),(918,34156139369260888915304480),(919,9076897096180008960212),(923,136355549544577),(924,3449191),(925,3481959),(926,134156593750204),(927,8265069165717538734161),(928,3416427),(930,1085495068109471917),(931,4021867631414115401768),(933,123158188490785),(935,16175161545),(936,14764908605),(937,1035948324778795213),(938,576491542320398358),(939,132505379938511),(940,8892393616199191724176),(941,3449203),(947,1108019114164330709),(949,8929291606847666217165),(950,36574175471427282584936465),(951,123709890977992),(952,1008927827197239452),(953,131955220553809),(954,1108019114164265138),(955,70730351783723615630491846),(956,1121531561642492009),(957,576496490458251296),(958,3383667),(959,3408000),(960,3440768),(961,3473536),(962,3506304),(963,1099010266179010769),(964,8043483056850581823504),(968,1080977169931051089),(970,1117015866715676750),(973,1103484724587069579),(976,10200997911),(983,136354475475033),(1009,4722659249284238802973),(1027,16644964481),(1048,12322934001327489499206),(1049,14832836817),(1050,999912930287362190),(1051,9150621011627119288416),(1052,15906218150),(1053,8670969627573977489550),(1054,3449209),(1055,3088705),(1056,9076892589281511096498),(1058,36574286124865180886564896),(1059,13872496542763753201752),(1060,12953550881),(1061,11585257889863274291250),(1062,576527280542253112),(1063,8855301932278463569979),(1064,576514084523606048),(1065,131951059804241),(1066,9150454358654328348824),(1067,4722884455657577693222),(1068,1107986125593845910),(1069,576527279736946744),(1070,544999334170386520),(1071,129207784038539),(1072,1058466873409683663),(1073,74962477695182193261346887),(1075,1094478076094775450),(1076,1053962173196869770),(1077,1094478076094898346),(1078,8855419025868775497821),(1079,1085494518957400233),(1080,1094478076094685318),(1081,1121524415823773900),(1082,1020099166546597742856454406176),(1083,1094477525801844870),(1084,11437526296992653131814),(1085,1099010266179010764),(1086,15839617163),(1087,837771247731761298),(1088,16375980203),(1089,2629947),(1091,132506923630800),(1092,136905372827879),(1093,1013430323420307610),(1095,1121529912845025458),(1096,132506923581642),(1097,869296444452176025),(1099,102816283861146),(1100,7969714099905478328377),(1101,1053967119455453351),(1102,3514721),(1103,2892097),(1104,8892344075504450085024),(1105,15033958529),(1106,75264524637605818181296335),(1107,279806791223248854758038175773),(1108,27808651491857247890653213),(1109,3416379),(1110,1008926176184377434),(1111,102814874558598),(1112,123709555335328),(1113,123708950970521),(1114,15101305032),(1115,12953428128),(1116,106115288629401),(1117,15503646890),(1118,15503335559),(1119,1121531562649239721),(1120,7600454919120706781198),(1121,11610996875),(1122,1108012514208530582),(1123,14832853192),(1124,16643792985),(1125,16644833369),(1126,2892119),(1127,9187573042176412975271),(1128,9150593972441799458873),(1129,213310893555784),(1130,869296444989079705),(1131,6936818046562217599110),(1132,136905506881720),(1133,9076843046385531429033),(1134,106115422896282),(1135,8043627195683594010770),(1136,102815814008966),(1137,15772115110),(1138,129758144315579),(1139,96720965417136211108495392),(1140,18136064257745605194104854),(1141,136905506963634),(1142,1058469622188728518),(1143,16510623951),(1144,3383631),(1145,123709890895984),(1146,3416411),(1147,2842967),(1148,14966849665),(1149,16644571265),(1150,136905507012824),(1151,13356212883732445225039),(1152,16644833409),(1153,136355549806721),(1154,16174940365),(1155,16242131027),(1156,136354475802753),(1157,1108018014988058793),(1158,106114953052320),(1159,85771571175457),(1160,123708011643033),(1161,8633945525140485234860),(1162,127558852591799),(1163,127005875323022),(1164,1089997568291422291),(1165,13208413754460270542886),(1166,128650578813027),(1167,133056611278947),(1168,8634085096041432768608),(1169,116560246309013),(1170,12550545547),(1171,13893066891),(1172,1117025214578606248),(1173,12282306702),(1174,869297544702107818),(1175,9076640358562769608851),(1176,16175014089),(1177,3481969),(1178,120409073991837),(1179,8892371093803075444872),(1180,129206173802669),(1181,576511335945879578),(1182,1116994424628682904),(1183,1094503914618151085),(1184,70730351783723065270190218),(1185,1116998273120780461),(1186,70730351788228314701971594),(1187,1116998273120706712),(1188,102816753819802),(1189,40878446560136000447003977960531427354),(1190,132506252378321),(1191,1918659564040838266886),(1192,3416435),(1193,132506923581610),(1194,1666466567536140338),(1195,132506923434157),(1196,12987016787981636993041),(1197,15772115086),(1198,134156593750236),(1199,105561236906039),(1200,16712130787),(1201,16577749175),(1203,1117027414004408500),(1204,13651437354503174242354),(1205,12617424989),(1206,8191345281055680061587),(1207,3481963),(1209,132506721820814),(1210,12684992654),(1211,8929264587446643253417),(1212,91269868142731),(1213,11585073225236054728730),(1214,134706416476306),(1215,106115490046121),(1216,8892330556458223648903),(1217,1117025764267008173),(1218,35063091929821754662772762),(1219,134155184119995),(1220,113643749955255696299065369),(1221,576527276448301081),(1222,8228076619823156764810),(1223,121510599164104),(1224,132506990682319),(1225,136904298930380),(1226,13872528070710124806169),(1227,8634112159971199967296),(1228,123709286916303),(1229,12953493664),(1230,5030617005654268512698271096111256),(1231,1094477526070542490),(1232,1013431976714641568),(1233,15839469781),(1234,576493191252230170),(1235,9187482970183999873193),(1236,999913480378728593),(1237,134155519877308),(1238,1121531563521802409),(1239,1504253408134668358),(1240,1094498968359362743),(1241,9076626847213997465747),(1242,8302034753246612430993),(1243,12765561280206010277917),(1244,576524531696156754),(1245,576493741612089370),(1246,70730351792736862400528588),(1247,544988887132012576),(1248,8892330559207405863110),(1249,136905372786896),(1250,1121502422705086617),(1251,1121530463204991160),(1252,123709622419609),(1253,16174096465),(1254,113647919311233919278915609),(1255,134702725243050),(1256,544988887400448032),(1257,316941969902793790644325449754),(1258,129207784562893),(1259,8523400165387373060246),(1260,106115221397657),(1261,123708951240857),(1262,16712098014),(1264,4722803382066648186909),(1265,4722884455657577725994),(1266,576493741612023834),(1267,4722884429816101527578),(1268,136905372598441),(1270,9187586568370605449369),(1272,120958897037493),(1273,123708951314577),(1274,8486502187386772472008),(1275,1067476821644869837),(1276,13208413754460270772294),(1277,1108001519159402643),(1278,129207784259659),(1279,1121523315976634537),(1280,316949224269467305101740408864),(1281,1108013066178986104),(1282,1121529913046130869),(1283,1108013064030789721),(1284,9076843046387410649288),(1285,1108012517094449287),(1286,1121530463808970968),(1287,136905507045596),(1289,8671005666267071373512),(1290,9187573055373639614631),(1291,1121529911972389045),(1292,136905036882101),(1293,8191340772507713495179),(1294,133606502260949),(1295,8707921672962785788108),(1296,134156258123989),(1297,133606502310101),(1298,74961702850853658038632600),(1299,134156258123976),(1300,1013431975707648145),(1301,12322934004627232383050),(1302,16309346526),(1304,1121518917258748057),(1305,1094502268303622310),(1306,1108019110942253139),(1307,1108019665059864627),(1308,129757137608891),(1309,133606166765787),(1310,12953321533),(1311,16711999710),(1312,16174940269),(1313,69521425919072440157798539),(1316,4722875442959758254112),(1317,134155184070813),(1318,1540294300586934342),(1319,11409776786),(1320,1666466560019808338),(1322,8892389113699881304268),(1323,15503966391),(1324,34760602292582301121052751),(1325,1013430877136027808),(1326,9187559541275551695048),(1327,995415378242396298),(1328,132506923532469),(1329,1117025764334338260),(1330,3039579),(1331,128457260727661745998151750),(1332,14832697501),(1333,4722911480553876947000),(1334,1117025764334338265),(1335,1117025214511448281),(1336,12953321629),(1337,132506990485703),(1338,16175169737),(1339,12619077197076688879623),(1340,1117024664621293736),(1341,316949224232501751111798423584),(1342,9076640358012275736726),(1343,130305953980587),(1344,1085496717980950733),(1345,596757829582516454191072403656),(1346,9150666051479267631272),(1347,106115422830746),(1348,9113795087927726661802),(1349,986391685037965469),(1350,73450951463264434129682638),(1351,1089975025887764626),(1352,8929066404872709161106),(1353,8892330562506611876041),(1354,103366643654795),(1355,15200693613226860347424),(1356,8929224051753676865738),(1357,8892344075504718610592),(1358,73148203431966120884125842),(1359,12953510048),(1360,12618090917005437370447),(1361,129205167038618),(1362,132506654998729),(1363,8892389113150393884832),(1364,9187564039927376847056),(1365,1117025764669882573),(1366,599233709365912279163365113994),(1367,599233709365916789913710870732),(1368,73148904475794366233428169),(1369,534854176828936409132123234440),(1370,103916265373864),(1371,74357866968201516813566098),(1372,1121531559494459481),(1373,1121531563520761913),(1374,999920078253801555),(1375,1085496717980852429),(1376,72845418363038630533013646),(1377,9187586561224451104966),(1378,9076843046387410739406),(1379,136903761952921),(1380,136902150979737),(1381,129207381868717),(1382,130307900211400),(1383,9187564043226314383566),(1384,136904768413877),(1385,1117025764266959021),(1386,136903963140277),(1387,8929070911221921120426),(1388,1359887),(1389,1121529912375042229),(1390,129757137445021),(1391,129207381631133),(1392,1121523315305160803),(1393,1121530462130856089),(1394,136905372819625),(1395,75263602025646816876478609),(1396,8892389113149722820777),(1397,16175136849),(1398,4722884453457749278799),(1399,1080981022584717456),(1400,16175169617),(1401,235851150311446),(1402,132505111470283),(1403,1121529913717514440),(1404,16376365229),(1405,1067475172176052429),(1406,129756399468732),(1407,1094478076094898330),(1408,1121529911972421813),(1409,6383294111765278867592),(1410,12215058455),(1411,16711925874),(1413,136905372737757),(1414,1121531559494459497),(1415,8486502192334641946826),(1416,1121529912375124149),(1417,129207784562827),(1418,9187586566172521988309),(1419,8080516178031825715357),(1420,136905641001160),(1421,134156190752941),(1422,131956429291649),(1423,8929224051753676824781),(1424,1121526064285843656),(1425,9150675060877478756552),(1426,72846414707926881850220742),(1427,126456052400296),(1428,8892389109851255070920),(1429,121510599155912),(1430,8966117539350199099539),(1431,93702598165047054264844328),(1432,136905372598473),(1433,132506923507916),(1434,132506990731433),(1435,1094477525197996179),(1436,106114214789273),(1437,13355924648406880313355),(1438,1089990971155439762),(1439,41376927459829257465713165052353855510),(1440,1666466560019677234),(1441,1121523315305160857),(1442,1121523315976560841),(1443,16510574799),(1444,74962330121231250302075052),(1445,8302034752697594937544),(1446,1540294300586934294),(1447,1099011912359174291),(1448,1504317184104259663),(1449,9187568543526937108682),(1450,1013431976647590048),(1451,9187577550726460014753),(1452,1121531561642492085),(1453,136903963148469),(1454,132506654998697),(1455,1121520017173250208),(1456,134156190974157),(1457,133605428265141),(1458,133606502006965),(1459,15503532174),(1460,128108541165738),(1461,284754017687061764280986845209),(1462,9187564037178396377293),(1463,579423041886100380633420890312),(1464,106114483200145),(1465,1121520016837714127),(1467,1085491219953025231),(1468,136904835842265),(1469,16711925943),(1471,111611974123661),(1472,133055538421911),(1473,1121523865061097655),(1474,846779546565034118),(1475,1108019114164297941),(1476,1058466322915647686),(1477,11141259399),(1478,129205234262170),(1479,1121529361075757238),(1480,1094503917571219669),(1481,135805324288142),(1482,999912930287337611),(1483,119861331779730),(1484,136905640738984),(1485,999920078253801619),(1486,128655344107686),(1487,134155184021661),(1488,9187559541273403949224),(1490,8670987648019868237962),(1491,106115020095641),(1492,106115020071065),(1493,1094478076094660755),(1494,8117409653533988520083),(1495,13892894865),(1496,8117414157133615882380),(1497,1121528813870391501),(1498,1089973926375932043),(1499,15503540393),(1500,103366643761299),(1501,1117028513717313716),(1502,11409670183),(1503,999919527893991578),(1504,96722588789161492704886816),(1505,8892330556458291241158),(1506,1103514961828012178),(1507,1117025214578606253),(1508,8265082710607321956496),(1509,98416425255046),(1510,986402131404865678),(1511,74357904041848494076903570),(1512,1080994218401956011),(1513,13893034119),(1514,127005942538390),(1515,96718788228419618215272465),(1516,9076838535089524097190),(1517,13651113095329869160503),(1518,1878064824006098994),(1519,11437499272096421175334),(1520,1117025764334076083),(1521,9187586552975228051622),(1522,74357461319988523205517450),(1523,4908922547125590342973119654379723),(1524,133055739748498),(1525,68010268703105896915665053),(1526,120960037912749),(1527,9187491980683870068896),(1529,74357867170876144898850961),(1530,128108541304966),(1531,6973707030560253272199),(1532,8892344075504785686688),(1533,1121528814205796553),(1534,129207784546474),(1535,111225898279992691517685777),(1536,15503843463),(1537,127008761438343),(1538,132507057725652),(1539,10201784459),(1540,12617998506),(1541,12617998509),(1542,103366643843240),(1543,1042415336883305605417190965270),(1544,1117025764334076084),(1545,8302025739450220486801),(1546,1107986125593714823),(1547,8191340768108727459987),(1548,1040455772025577638),(1549,9076838540037661704326),(1551,9076892588182737838246),(1552,74659840312815975774109834),(1554,12416532649),(1555,8929066404873380405418),(1556,121510196109458),(1557,9150675035035935285419),(1558,136355616964781),(1559,129207784399021),(1560,15772434605),(1561,9076847524145628782742),(1562,132506722246868),(1563,9076631350813624942742),(1564,16175161576),(1565,12322906976431257542726),(1566,12416524430),(1567,136902151184556),(1568,73146948904731627220058258),(1569,136905507045564),(1570,1099010266178748588),(1571,8670987648019868377226),(1572,129207784521915),(1573,9187491981233894121641),(1574,9113745542284175786150),(1576,129205167136937),(1577,136902151053472),(1578,128657693171867),(1579,131957100322997),(1580,9003105606939358675099),(1581,1013432525933666450),(1582,11342585991),(1583,6899893026069775794321),(1584,102816417988753),(1585,9799082127),(1586,93469629620359),(1587,93469830946951),(1588,123709286916241),(1589,1237127),(1590,130304208887976),(1591,15503655095),(1592,122607896027302),(1593,132506923581613),(1594,103371201222221288081719318),(1595,74357866968201515739791495),(1596,8634116660276118233254),(1597,128655344214185),(1598,13577348635934797389872),(1599,65289410570967669760229521),(1600,12953542840),(1601,1085494518890528969),(1602,136902151200937),(1603,914332989407846546),(1604,70730462473201304657838284),(1605,1392655),(1606,8892344075504718643412),(1607,12953518253),(1608,1360011),(1609,74357866968202067710476454),(1610,4807475826508591366795195292188810),(1611,66497856829283426775498896),(1612,8892344075503443116185),(1613,9187577554575287656620),(1614,15772475506),(1615,15637749902),(1616,70730351783723065471516810),(1617,1121520015226929305),(1618,134705946517685),(1619,129207381893308),(1620,918845935957803149),(1621,65288783476248604570755208),(1622,134703866249397),(1623,75263159357832243644145800),(1624,123159866613912),(1625,123158188392481),(1626,106114214731921),(1627,1121528814205788361),(1628,102265051635847),(1629,13208386729564038815782),(1630,12953510069),(1631,106115154411688),(1632,130307832889510),(1633,130305752514731),(1634,932338592495321231),(1635,1414234198319259698),(1636,106115288719532),(1637,15235530935),(1638,1085496168627519654),(1639,1117025214578221223),(1640,9187577558970179969174),(1641,70730646949642642327437483),(1642,106113677393936),(1643,869283246352506959),(1644,1053944579668476076),(1645,73753441172580725108998315),(1646,106115557064872),(1647,72543851211627149206864016),(1648,14966972506),(1649,1121496924475957398),(1650,13892731023),(1651,1121523862846480534),(1652,8670969634171181932686),(1653,8671005664617467854987),(1654,13355924648408021327914),(1655,15772123323),(1656,981870491076845706),(1657,1013430877135913114),(1658,8892272009660383592600),(1659,130302598029450),(1660,936862531678470280),(1661,12282314921),(1662,106115557187752),(1663,8892393622247847878799),(1664,103366643605651),(1665,1117025764669620397),(1666,130304678707373),(1667,129757473366204),(1668,129758144512187),(1669,842273747646120104),(1670,8191345281054203666579),(1671,136902151209129),(1673,113643749955257346237980728),(1674,986403781008244890),(1675,8191345281055143190685),(1676,12953518113),(1677,8670969634171383144587),(1678,127008761233591),(1679,132505984000189),(1680,9150643512587792605357),(1681,12618117945200270843926),(1682,103916399657128),(1683,103916399698088),(1684,995412080042664082),(1685,1121531561978273976),(1686,1121531561172869304),(1687,999919527893614667),(1688,15101321306),(1689,127005942538418),(1690,1824007880823758854),(1691,8228072115124017766550),(1692,132506722246863),(1693,120409073991835),(1694,15436726343),(1695,16309346410),(1696,123708011520153),(1697,75264192573692292235722913),(1698,102816485359770),(1699,11437499272096421175318),(1700,12282306699),(1701,136904701649103),(1702,1004403333560213654),(1703,103366643785875),(1704,12953559208),(1705,136905507012792),(1706,8486484121854260568154),(1707,8265145761001031032979),(1708,132507057422504),(1709,1053944578930172039),(1710,134156257861819),(1711,85768014356507),(1712,70730646787499310907195559),(1713,106115154485408),(1714,132506722099345),(1715,1108019114164052149),(1716,94911671576630870917136428),(1717,9150675055379517538457),(1718,1008928926910234779),(1719,123708011675793),(1720,1121498024121827481),(1721,136901614207129),(1722,13577312602188029632529),(1723,16175161552),(1724,130307631538349),(1725,9187564038826791084185),(1726,11342561415),(1727,129207784661131),(1728,74355800923858063028699251),(1729,846779546430816403),(1730,1085491219483173064),(1731,16175079629),(1732,15771771019),(1733,1090003616747249833),(1734,1914089222441812010),(1735,13892927627),(1736,8670969634721743102099),(1737,8523413698178970861711),(1738,13892894855),(1739,8670969634171249090695),(1740,134156191015117),(1741,1121530463808970936),(1742,132506990682257),(1743,129206509478058),(1744,1085491219483164841),(1745,1013428677307007121),(1746,133057081778349),(1747,9076892583233995554962),(1748,1035951624051876045),(1749,1013429227197423769),(1750,132506923622569),(1751,16174653597),(1752,123155772473377),(1753,534845714274322056791045767302),(1754,279803768429039432424491483185),(1755,132506990682324),(1756,986391133134340230),(1757,13356465129847771717706),(1758,8302034753247350784207),(1759,1558308699096301594),(1760,112443752355270242096021554),(1761,162181455118376),(1762,9187586561772730384537),(1763,14765433011),(1764,1013430877135978650),(1765,134155184054453),(1766,9187519002829309534377),(1767,75264672189037656981840017),(1768,132506923532405),(1769,1013431976714248337),(1770,136905506914492),(1772,132503634911401),(1773,13872496542763753201720),(1774,1121518917527470261),(1775,132505983983824),(1776,1035951072483483750),(1777,1121531013564604623),(1778,1121529913650503862),(1779,133605428469948),(1780,1013431976446197920),(1781,74357904082392436937375878),(1782,122609573945510),(1783,15839207605),(1784,122607896027305),(1785,102816283836555),(1786,12322934004627232382990),(1787,130307832889383),(1788,75264487744095128357609640),(1789,1121528264315543731),(1790,1612380482799722566),(1791,74357866981713966171349158),(1792,7674696810111240904840),(1793,190771173670934),(1794,9076888057641853968553),(1795,40047740026387366660127741340146041035),(1796,9187491980684071370912),(1797,123709890896017),(1798,65288746582760457151651976),(1799,122607896027271),(1800,1004403884255551623),(1801,1163303),(1802,319503),(1803,936862535503691847),(1804,1058448727910523015),(1806,113810863341703),(1807,1049431081818857606),(1808,75264709168096400438132888),(1809,1121528812259319953),(1810,12550774926),(1811,9187586567821521010900),(1812,9187586568370605424812),(1813,9187586567820849610924),(1814,12685107368),(1815,833266547921584281),(1816,67404514350052444946505878),(1817,132505111437481),(1818,981870491076804751),(1819,2040049),(1820,16107700353),(1821,9187586566722344911032),(1822,1121498023584923801),(1823,16174645368),(1824,119857237680263),(1825,842273746907775115),(1826,119859250946183),(1827,1062944631224893501),(1828,1121531561642729656),(1829,9187564038827596390553),(1830,55617266144289887205113992),(1831,13758734493),(1832,16174940333),(1833,1121529913650028701),(1834,65288783476248604570755222),(1835,67404551261561588951695506),(1836,1085481323140030609),(1838,98967321952395),(1839,126037453512867799282442322),(1840,14966014030),(1841,824242854582894726),(1842,9187586567820849619097),(1843,13872496536165609381943),(1844,1094478076094881946),(1845,75264524606075670369763481),(1846,103916399558813),(1847,9150512902143969075257),(1850,13651108582384392953911),(1852,74357941011906631254352054),(1853,73753441132048326315155638),(1854,73753441132048326315131060),(1855,1099011915513651410),(1856,1121524414548639913),(1857,9187586567821923385525),(1858,990912328102002771),(1861,74962330125726604397609141),(1862,106115422847129),(1863,1121524415823618237),(1864,1099010266178789557),(1865,1094506666551378101),(1867,1080990361922953287),(1868,1121531561642483893),(1869,136349643186265),(1870,1121502421430018193),(1871,9076897096180008960217),(1872,616568497468161233090287837336),(1876,1103514962096447634),(1879,16644243545),(1880,9150566911255912357917),(1881,14967070816),(1882,41210976806738727315180258214811173008),(1883,5030631860934739883213973156462736),(1884,599230989282822656998403375264),(1885,8302034746649475285145),(1886,8892344075504718184601),(1887,1035947767103086663),(1888,932356183070220359),(1889,12322934004626023915534),(1890,129205167120553),(1891,842273747645841542),(1892,13208620921142909927527),(1893,1058472371169124491),(1894,106114416181408),(1896,1053970418392989865),(1897,119857236893723),(1898,6936818045460759527558),(1899,55616380669045303061651592),(1902,810742501195522185),(1903,100617394946215),(1904,105563586043937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274097c49311f5 0x2bd44e4443f807e 0x27439b84a70816 0x10fc01f85d3017e) (w 0x5e00b803f1a96 0x14d44c98bb31c71 0x33dc67c403f91f2 0xfc47d409d8856)) (q (w 0x2740c886f2807f 0x5fc0bc831b1972 0x19cc4d185c9002e 0x290c1d38bbf08ae) (w 0x2ccc01f85390a66 0x14d42278343068a 0x13205fc8f90e6e 0x240ca807f005e))) (q (q (w 0xe9c05f896d060a 0x290c59986730b92 0xd1422b844f1346 0x14cc00b81790686) (w 0x23e429c85350e6e 0x14d439b86d1007e 0x5c47c853902fe 0xbc5548e38805f)) (q (w 0x82a017c8f90a6a 0x27437980190102 0x2b1c5878cd31c0e 0xc5c56a85c711f2) (w 0x19cc1b08d9b0b76 0x110c2e4819504a6 0x242400b8b1d1c46 0x6c1f6403f805e)))) (q (q (q (w 0x10bc004807f009a 0x27d413d845f1486 0xfc3328585068e 0xd8418b82651b36) (w 0x171c0ca82530ce6 0x2c7471184430b92 0x5c47c802f1212 0x103c2068b1c8037)) (q (w 0x2cc44634017802e 0x9ec58e8909002e 0x242458e88f9002e 0x30d2017c0170036) (w 0x16ec3bb836d09da 0x22d427085e509e2 0x23e400b801b005e 0x1a2c3fe40179c72))) (q (q (w 0x1c4a00dc0170fd6 0x296455085b114ce 0x2c7423b8541069e 0x18d474f402f8036) (w 0x22b401785590c3e 0x2db45b7402f9212 0x151c0178931118e 0x242400b88f9071a)) (q (w 0x221a017cde1163a 0x242447c802f16f2 0x28b42a5402f963a 0x18dc2bd8887158a) (w 0x242400b88f9005e 0x2b3c6f0402f963a 0x6c23b85b114b2 0x2ccc4de88ad071a))))) (q (q (q (q (w 0x23e400b8833082a 0x113c22b86770ab2 0x242458e802f091e 0x2c74017848f1346) (w 0x152c35485468037 0xbc20a801b1666 0x1964380401b963a 0x6c20f83c10bc6)) (q (w 0x2c74017883306e2 0x264a00bc0171212 0x6e47d80170822 0x184430689630491) (w 0x5e0978016805f 0xf5201fc3491a39 0x13c4555404d818a 0x6c00b84fa80ff))) (q (q (w 0x301400d85e106ee 0x389a00bce39002e 0x5e429b401b8c6a 0x22846f4409d89ea) (w 0x171c2dd89bc817f 0x4be3158a20818b 0x38fc45a85c917f5 0x23ec3218e390a62)) (q (w 0xd1c2e4812e8417 0x105c20886431c7e 0x5c47c820b0a6a 0x14da097ce3911f6) (w 0x23e4097853b11e6 0x228c71c85d1002e 0x4be2e48adc802f 0x23f44ff8ae50a95)))) (q (q (q (w 0x1724444420b8b0e 0x2834316820b032a 0x9262f58a968417 0x19742e489e91731) (w 0x161c6ac42538bc2 0x7ba129c5e504a6 0x9ea129c2530326 0x7ba129c2530cfa)) (q (w 0x10a423a427b8b92 0x9ec65b8b2086c3 0x82e10582530ea6 0x1a72129c5770651) (w 0x102c2078cb307e2 0x82c20587c9002e 0x378c57c81ee84f7 0x82e105827b099e))) (q (q (w 0x287a13dc5bb15f9 0x3a621c6c5a7076e 0xc2460543d58c72 0x82e10587c4882f) (w 0x239a215c2bb1be1 0xda42b2443f83c6 0x17ac3a644439412 0x1cba299c5dd09f7)) (q (w 0x19f454684ed0cce 0x14ee2a2850b0a1a 0x1faa02bc05714bd 0x8742ed45599cde) (w 0x15de28687c48acb 0x8322bccd93041d 0x14fc2b345d183b6 0xc245f64567832e)))))) (q (q (q (q (q (w 0x14845b089928ba7 0xba22efc67d0cc2 0x8ec2f0c30903ae 0x1aa61848d4e8cb3) (w 0x22da368c1d705d9 0x25a427e46f382f6 0x1f443bf842912a2 0x4ac3684701802e)) (q (w 0xa9421a88288da3 0x23d43688e43021e 0x15dc26784f50efe 0x8e42858309002e) (w 0x63c69886590bc2 0x17865ee877e854b 0x96430646598852 0x21a12cc67d04ce))) (q (q (w 0x99e495819f1922 0x1792368c0170ef5 0x5c21f4713881e 0xe6468a471f863a) (w 0x1f401680a08e6f 0x166e2cd87828e87 0x1d7664c82511d79 0x105603484150145)) (q (w 0x1f32069c45b01a5 0x1f243e787c7114e 0x1dde3d887c50f82 0xbf60eb82fd1811) (w 0xd723c6c2c11d05 0x25bc3c147a38042 0x2ec26084368f6b 0x182c17586130eea)))) (q (q (q (w 0x2c143aa44c1846a 0x155439d87828fcb 0x219656388d89087 0x1472442c0bd0489) (w 0x126c37e43fd87fa 0x374c443c8b50dfb 0x2236615846a9113 0x2c7a44ac3f30a3d)) (q (w 0x15bc6ba48a18a1e 0x229e26a84b09147 0x328a456c1af1c39 0x18b462248f385e2) (w 0xf742b448f98326 0x254a47dc20f0bce 0x37bc608490983c6 0x25a65dd867e92cb))) (q (q (w 0xfba4b8c263130d 0xf6c2f349df8ac6 0x13b464146e58dca 0xda43d149eb916a) (w 0x68c5ae820f0ad2 0x5d43ae47a38afe 0x27be38587848ebb 0xbfe17f817b066d)) (q (w 0x8d44338c29005d 0x166a4ffcb4f0322 0x47c694459b870e 0x10da508c2eb0c26) (w 0x12ee22884bb0176 0x287e17481e30a8d 0x12ca061c0c30fa9 0x1f343e88429070e))))) (q (q (q (q (w 0x14da3eac7c50f8e 0x27e43f84a218ede 0x17942cf89f4945f 0x11c2521c67d0a8e) (w 0x11fc37d4907920e 0x27bc2424a4588f2 0x27363b489cc890b 0x2d32523cb4d0fb1)) (q (w 0x2336241851f119a 0x229a529cc9f14f1 0x14bc1be48a7822a 0x1b42297c531116a) (w 0x58e18e816305ee 0xd3c368caf30f09 0x299e2dd88e494b3 0xca410982170d21))) (q (q (w 0xdac59546918656 0xbaa546c3eb07da 0xc044c384c70de2 0x321c2634a9789c2) (w 0x220462244c5898a 0x231631f88c49543 0xaa4554c4891099 0xa1e14382ee958b)) (q (w 0x652567c7211b7d 0x315c5a44ae58572 0x11dc3bc855295e7 0x15043c08a590e72) (w 0x5c3bf4779869e 0x2045468da295eb 0x103429c850d081a 0x1ed42ce4a8d8a1a)))) (q (q (q (w 0x1ed652687c68b3b 0x2c2600b82490f85 0x1bb2587c6371c75 0x131a300c67d0c02) (w 0x17ec2fc82eb0cd6 0x75c59346ed8cfa 0x269611489a4963b 0x307a1acc3590ad1)) (q (w 0x1a7c6a34b1f8c76 0x1a7e24480dd08e6 0x151c6ae85a10431 0x2d8631d85f70c0a) (w 0x1d5a105cb330415 0x1c2594c4071652 0x2840518b6f808e 0x2de60b88c7e96eb))) (q (q (w 0x311a5bec9610b51 0x20403c8bb70a92 0x38d25ccc95b03c6 0xde44c74ba38172) (w 0x7ca4c7c103020e 0x126c59141f380a6 0x168c1f44bb3892a 0x2f760be80a28b47)) (q (w 0x1f225f6c8331bbd 0xa14648472d8e5a 0x9f47078ec6850b 0x1f3c34387c897e3) (w 0x1f2c3bc87cc97f7 0x1e2a3bcc0170fa2 0x1f225ffc7cf17fe 0x248440a4c0582da))))))) (q (q (q (q (q (q (w 0x1de63bc87c49243 0x38225f8cbf116f5 0x30461288a2902f2 0x32a260ec34f06c1) (w 0x2fbc4584c1f877a 0x308e63a87f697df 0x3a22e9c4f10ba5 0x17c40640e9958e)) (q (w 0x2464238405f9022 0x1c346ba4c2994b2 0x202c3ff8797169a 0x17a386c7f11046) (w 0x2d0202fc5f30852 0x11dc3a686610efa 0x1e5c48c870d1aea 0x1fc441088230ffe))) (q (q (w 0x10ee229843a8be7 0x1f3a142c28517e1 0x10ec330470d8e5a 0xe5c2d5443b967a) (w 0x1cb62498e48872f 0x1cfe3c8873f1031 0x23ba3bec50d17dd 0x12042d947f18c72)) (q (w 0x133c3418d6302ba 0x323c0ca48198cea 0x1854341872a9047 0x1ebc42488230526) (w 0x133c40c8823056a 0x1cae4bf86710cea 0x1d9c30484b50e5d 0xacc63848198cfa)))) (q (q (q (w 0xc3c411c195033e 0x1cae3958b3d8626 0x2cf45a0c97f197d 0x2fc674d89be97df) (w 0x5742e480830f22 0x30ae45b81fb041a 0x19cc627c6151099 0x12943d7837d14d2)) (q (w 0x30ac04383df07ca 0xa4c3418039030e 0x8342e4858d191e 0x2fc201cc8b703f6) (w 0x83401c80810ee6 0x7ec15a815d0356 0x22dc41c85c91af2 0x2cf44bf8bef191e))) (q (q (w 0x34da01cc7d30e56 0xadc64742b58462 0x32f441187c90072 0xdf632d87948073) (w 0x12960e089490329 0x8c4311860f15b5 0x60c19c458d8562 0x15a42d08c4c8c1f)) (q (w 0x68c2bf890b176e 0x374239472b966a 0x290a4bfc4830f2b 0xe4c20089c10ac2) (w 0x10061a08345157e 0x19fc33e863904fd 0x15845bd88068ac3 0x14e454988b49383))))) (q (q (q (q (w 0x290e20588b116aa 0xdf64e0837d0ac1 0x6544958bf704cd 0xccc3078c8f197a) (w 0x152c5f2456186fa 0x260c31f820f1922 0x1afc6168ccf0306 0xacc0ca85c9116e)) (q (w 0xdf42b082ad056e 0xf7460c437d9382 0x39440d6854b041e 0x65435f8c2d1306) (w 0xab615682b70566 0xfb21eecc8f197d 0xab41ee45618102 0x15242dd8cfe87bb))) (q (q (w 0x63c4958cd90d7e 0xab463783dd0322 0x6442dd8cd8855b 0x2704156837c87bb) (w 0xab42bb8038855b 0xbf46648c80855b 0xa1414742ad855a 0x1724508867486fb)) (q (w 0x8ec31e87750612 0x267c0fb84a49307 0x18f4146829115fe 0x139c45049c18476) (w 0x26f42298aae9143 0x64c6134a119556 0xd1c4988c8c95ff 0x2cf624088469263)))) (q (q (q (w 0x2f965e88aff0b9d 0xa2a28dc4810a35 0x67c1bec63906fa 0x2fc6285888897df) (w 0x115e29b84571d71 0x2a2a60cc03904fd 0x243c3e14a8b8616 0x309e0738e62921f)) (q (w 0x19da45fc637117d 0xd1428346778c3e 0x26ce15789b28a0f 0x5a615c4e71555) (w 0x142c5aa4c4d987e 0xff634383fc96ab 0x5a2c6c6350b19 0x1a1c44a4c57953e))) (q (q (w 0x38e34180e2912b 0x2f8a3b5c3c50ed5 0x1a1c1da4be38c72 0x130633e84c0876b) (w 0x2a5a63ac17f1519 0x14345214a978a16 0x29f633e8a7c9487 0x82a34fc29f0d3d)) (q (w 0x12745d9420b8cb6 0xf760c783dc9767 0x3a82344c6891781 0x1a2c53d4bc18c6a) (w 0x157e0bd855e8d17 0x3ad2446c3091119 0x160c59f4a7b8a16 0xae342802a967f)))))) (q (q (q (q (q (w 0xcae18e80170655 0x38a342c6350f19 0x1a0453540e38c86 0x100633e84008d03) (w 0x29223c6c2b11bf1 0x5fc6e74a498d0e 0x22360c9888c94d7 0x2a0a4a5c63f1295)) (q (w 0xdfc4184a838a1a 0x11f424386fa9063 0x31fe1a48474890f 0x1bb630986ed0c21) (w 0x151a641c0851af9 0x2d843064c878b06 0xbac4c38c590976 0x49c6f944bb8602))) (q (q (w 0x19cc1e28c4296c3 0x160c2c08e2d068e 0x257c3df4c598c3e 0xca444f851a92bf) (w 0x19ca646c7c30f92 0x236c6a94ca99c5a 0x2844489867291b7 0xf2c32184e11b4a)) (q (w 0x13845088987055a 0x244e32182ad0796 0x25a64ae8a6112d1 0x1d3c2d380971791) (w 0x32040f383dd1aee 0xacc4958d4919f6 0x30b44b18cbd032a 0x295c15683cb0cfe)))) (q (q (q (w 0xf7601c827f18ae 0x260a508c6db05b1 0xc046818d210a8e 0xf744818c189307) (w 0x30660fd892887bb 0x26f262bc4e107b9 0x34842e982190de2 0xab41e5819518da)) (q (w 0x28e44c383dd0a16 0x29fc54e421998ae 0xf2c318892d0c4e 0x174e51c8987055a) (w 0x174c10c82b31901 0xf742858a97024a 0x14133421998ae 0x16ec4b484c51252))) (q (q (w 0x86462b82ad0796 0x8661ee850b14ae 0x10442278b331911 0x99e5aa850b1536) (w 0x201c10c86bf1225 0x2a7c0bd81830fa6 0x8661ee850b04fe 0xb546168cbd19b1)) (q (w 0x2d02159ca570b2a 0xacc3e083011306 0x258c1c642b394ae 0x1f342dd867f0bca) (w 0x86415683cb0566 0x32f405388228433 0xa4c62742198432 0x208c18983330ce6))))) (q (q (q (q (w 0x9fc2448525197a 0x1e7c3e98219100e 0xf4210cc3dd0302 0x2d8a13fc5051d7e) (w 0x25d419b42ad861e 0x1f2c69e891a8567 0x3b321e8c7d30f9e 0x7344fe43dd8566)) (q (w 0x86610c8a9e8ba7 0x862378c78d0329 0x2d5c35f478d96f6 0x18e415b8c930c3e) (w 0x6540cf8219197a 0xce465e8c810626 0x86610c82b70d92 0xe610c80390f19))) (q (q (w 0xe8210cc9ef04fd 0x248442142b7876e 0xfe21d0c8151036 0x2462074c00701d2) (w 0xfe62f0895100be 0x256a364c0390f7d 0x371c0ca478d90be 0x1e363c68c469037)) (q (w 0x16f62de838d0bc9 0x208e5d286e305d9 0x4c4096804902b5 0x244e0b983109087) (w 0x21c248cc29f1099 0x341433a491b8616 0x76c593492d8612 0x25a6371813092c7)))) (q (q (q (w 0xea2098c04f0261 0x1c04343a980a6 0x1dec3e14983800a 0x2a5e4af87d293fb) (w 0x1f843fa829d105d 0x1f2c68987d2905f 0x16f62de8a549537 0x1f3c3c5829f0ed9)) (q (w 0x1f2c3df87d30f3e 0xda420f476d8f92 0x178c2f385c7091e 0x16ac1de83a286d3) (w 0xc42024c2010092 0x7fc507431182ba 0xe1c2cb43bd9baa 0x2a761498252883f))) (q (q (w 0x8763e7821d0f15 0x16845b44a9f8f86 0x179a5a0c5e50bce 0x226c63c4b57838e) (w 0x2e7a44dc18f0a8e 0x210c0aa4b638c4e 0x2e7e1a7846e9087 0x13325d2ccc50421)) (q (w 0x36c25f4c4c917d2 0x2e92627c16b1752 0x6b40728bcb03ca 0x16ba5d2cbd51a66) (w 0x231262bc5a718da 0x15242fa8c79843e 0x22644c5e90a7e 0x19f415789b31c22)))))))) (q (q (q (q (q (q (q (w 0x32de74b88029927 0x1faa65ec0371565 0x30923f5c7f507e6 0x2ce46594cbf8b42) (w 0x28142d64cc582ba 0x33fe2b78dfc9993 0xebe1e683af0085 0x1832681c6351cc9)) (q (w 0x6543138dc70e0e 0x11be69e846e8e0f 0xb6402281eb0d6d 0xaa43e94d0585b6) (w 0xbdc4254d118f3e 0x171c33a484b8f62 0x5aa689ca69068e 0xc2c0af4cc5998a))) (q (q (w 0x48c4454d158602 0xbac22e80d09117 0x46c63040d182aa 0x57c27a8a4b01a2) (w 0x57468a8337180a 0xb9467b86749a43 0x14842938c250146 0x2cc05681050206)) (q (w 0x34a600380330236 0xbac5d5821f0e01 0x40a380c7c719de 0x2d405782e1184a) (w 0xf4c60d8d3c9a93 0x1e142ce870b0a7e 0x7343e28073040a 0x352c18583c29a97)))) (q (q (q (w 0x3dc17787cd070e 0x1c69487011a92 0x1f1433e8c5d18c2 0x22cc44480170f8e) (w 0xcc0c78d4117e2 0x10a404084fc8787 0x13ac41987c70142 0x2eb408287d1099e)) (q (w 0x140638d011236 0x3184419c30b19de 0xf0c01980170e96 0x3484746815d1a42) (w 0xa6c3f243c3831e 0xbac76a821f0f7e 0x1f0c00b80070f3e 0x57419b815f0236))) (q (q (w 0x122452c47e5800a 0x106460848b3960a 0x23fc3e244f389e6 0x1d04279850d1812) (w 0x3184076891f0efe 0xcdc44580170f8e 0x3b62a387cb0f9a 0x9dc3e780f10d01)) (q (w 0x2843df841d053e 0x5740cb80190356 0x1e0434d820f00fa 0x24076807d0fa6) (w 0xcdc00b8c050fca 0x34543cf815d152a 0x1f9400440198f96 0x345400c88bd124a))))) (q (q (q (q (w 0x57a00ccd1519de 0x57468a8019066e 0x2ce467e83368033 0x389460f809e81db) (w 0x3c620689f30102 0x307c03580630749 0x242858d0c80c7 0xd403c83a90ede)) (q (w 0x33bc3a180a3013e 0x1dbc24a8a5a80d7 0x1ac20c8c69056e 0x18e67780f100c6) (w 0x33bc57e8c0b0b9d 0x1ae20e84130832 0xade20c850b1441 0x14fc39084c10fa9))) (q (q (w 0x1c042ce810f0f0a 0x30346048009039a 0x1f1c1c38889124a 0x1f343e280ed002e) (w 0xea6035874319de 0x142c60b89250011 0x18c03587430752 0x3b43a580f11c5a)) (q (w 0xf0a031c15d0032 0x1dbc29c406b8322 0xada078c50b0dfa 0x3c60788c69092a) (w 0x2132031c06b00c5 0x185423b80e7152e 0x5c135810d0206 0x3514457802d0fa6)))) (q (q (q (w 0x23e4066825d04c6 0x64c62280ed19de 0x20cc077410399de 0xd45bc8e0d0e86) (w 0x13dc5348bed091e 0x3b606680ed002e 0x18c4004848f0e85 0x40c0768a4b175a)) (q (w 0x3b67368a95019a 0x40e03e802d1605 0x3b40ca8d4f0012 0x1ac0318e6d152a) (w 0x1e7a00cc15d0032 0x22945a540639166 0x9ae10e877a81db 0xcda155cd5f0555))) (q (q (w 0x11dc23742b78302 0x1264696853c8753 0x293407984748787 0x151c00d40f38852) (w 0x264c52685c10fa2 0x10363e384770926 0x357c373843f0f81 0x1f1c3e884350bd6)) (q (w 0x24ea20cc31d002e 0x13ce3e387c11abe 0x1bf640380630fa5 0x22d215fc30f057d) (w 0x64416289c9197a 0xb1627884ed09ea 0x63c1b98b1914f1 0x13c4276887286e7)))))) (q (q (q (q (q (w 0x1dbe62187d08e03 0x27e23f2c387079d 0x22da419c34f0a82 0x336c17448738302) (w 0x222e18282351d26 0x43449180c911bd 0x98408248a59566 0x21042d542618216)) (q (w 0x87c1bf87d1039a 0x109421485b905ba 0x45417b884b0962 0x1ec43e087c3136e) (w 0x12c638c86d9099e 0x10d40878aa316e9 0x5c3e8842909fa 0x2acc43589428e33))) (q (q (w 0x64c70081f91886 0x28c023807119ee 0x340446f48418142 0x14344208718915f) (w 0x13b427a84cf0a16 0x1484292852309e2 0x16ac2dc47199a62 0x33dc3c281f90e42)) (q (w 0x28c0238a5f00e2 0x1c643e081150142 0x133c285850d0f62 0x149429184f109ea) (w 0xba2023cd31002e 0x297a0fcc2ed1746 0x1b9c5eb471980a6 0x1ec400b87c10962)))) (q (q (q (w 0x99445248418f86 0xbaa132c10d1566 0x4141308923028e 0x98663580ee828f) (w 0x51c68088af04fa 0x30f4693414784ca 0x22620a3c265028e 0x1abc09e83290182)) (q (w 0x12c408a82f70dce 0x1ec43e181470f82 0x133c285850d0cfa 0x5c290852509da) (w 0x13d4023890f1a62 0x99413e82ee8183 0x1f4421484f2827b 0x2acc13489230c1a))) (q (q (w 0x5c267867d021a 0x14409e84371a62 0x740778087009e 0x143406089830506) (w 0x13b42928521008e 0x82209ec50b09ea 0x21c028813d0502 0x260c141801d01de)) (q (w 0x13d428680470182 0x11e290852509da 0x1f0425886e70ded 0x30600b87b10f86) (w 0x1e2c420803b0439 0x19f401b80350062 0x11c69884f50a1a 0x22d209ec7c3116a))))) (q (q (q (q (w 0x51e27a890f006a 0xc400486a90329 0x11c09e88b5006e 0xec21f8aa084cb) (w 0xa4c13185eb0dce 0x3246808bb9020e 0x14940048265060a 0x51c09e80170a42)) (q (w 0x22d40188035006e 0x3bc4c7403b808e 0x237c4918d0b04ae 0xa920a3c193060a) (w 0x198c077886b15a6 0xdec290867d131e 0x6540ee830901a6 0x14940188007028e))) (q (q (w 0xdc28584ed09e2 0x11c09e88b509ea 0xc2401888d681a7 0x4f445a8037032a) (w 0x23f41674265808e 0x774069826515fe 0xec0038147032a 0x13c427684f50a16)) (q (w 0xdc09e85210a4a 0x11c45a803106f6 0xb1448640318f86 0xc62928031057e) (w 0x26ec49d8a370fa1 0x1f044038d5f0556 0x19ac33683010bca 0x1f4c19b829f05e2)))) (q (q (q (w 0x133c33e819518a6 0xe43df879f0f8e 0x1f0470189b68077 0x11e30684bb084a) (w 0x2d343e08e5f0e1d 0x11c3e884290556 0x95c13187d30912 0xc3c19a82930582)) (q (w 0x1ec43cf87bf0076 0x2c14267867d0f8e 0x2dbc050403b8072 0x142c45b803a808f) (w 0xc4292852309ea 0x45455187c08077 0x10a427e8435021e 0x14343d881950fa2))) (q (q (w 0x5c27a84cf0a16 0x34e28587c70076 0xa6c3e98c4b0f7d 0x10a427e84190552) (w 0x34c43cf87c30fa2 0x133c285850d01a6 0xc401d815f002e 0x3b1406040d389ea)) (q (w 0x1f0c62587d30552 0x1f1c018815f0f3e 0x143428584f50076 0x28d4426413d8cfa) (w 0x30411d813d09fa 0x312c3e984890552 0x57c00b84cf0cfa 0x1e7c28587c709ea))))))) (q (q (q (q (q (q (w 0x143401d87c30062 0x18343358dba827b 0x10943a0821f0c26 0x13f41c3877f0eaa) (w 0x1f1c267867d0f9a 0x162c47e41478f8a 0x99603187ca83bb 0x1efc06081470a76)) (q (w 0x1f4c09e895f160a 0x5c290867d03ba 0x13d4018803b02be 0x14343e2850b0f8e) (w 0x124101413d916a 0x14342e18aa303be 0x1cba024c3090a16 0x21343a086151b76))) (q (q (w 0x1243e683870efe 0x122415480c10612 0x57c00b84ed0cfa 0x1f1428587c709ea) (w 0xec3e180310f3e 0x24fc06040498a1a 0x160414982cd0a8e 0x1f4c47e88d90036)) (q (w 0x22d409e81950092 0x13b4285850d0f8e 0xc401d815f0a42 0x12633e80d309ea) (w 0x222a069c61f1359 0x2ac445a413d8c4e 0x142c286873d0c4e 0x10620a3c0490a46)))) (q (q (q (w 0x1e7c3e187bf0536 0xc401d815f099e 0xc140a3813d09ea 0xba209ec50b0092) (w 0x4f4116814783c6 0x1f5209ec049060a 0x1e1408781dd8e42 0x23e45f081df9a8a)) (q (w 0x142c2868e930b9e 0x64c01d801709e2 0x9a609e8049060a 0x1f7a0eec1dd0f09) (w 0x16c43ec87d70b36 0x5c0268be104ea 0x25245ac427d843e 0xbb40e6827d0503))) (q (q (w 0x1b5c0ee810f1a8a 0xc1400b867d0cf6 0x8b40ef427d960a 0x1484285850d04fa) (w 0x124018803b002e 0x2c2c4ff41df827a 0x4f413481df0c4e 0x1f1a09ec049060a)) (q (w 0x2d6414980c18182 0x1484285850d0cfa 0x13d4018803b02be 0x302024c13d0092) (w 0x1e7c3e187d30552 0xec09e804902be 0x143433e84f50062 0x14fc4dc40318a16))))) (q (q (q (q (w 0x204c1a789f88077 0x31a460940499016 0x4f620e8c128183 0x8240f781ad09bd) (w 0x279410e81cd014e 0x5c3e082f70fc6 0x142c3e38d5f121e 0x77e3d887c30f82)) (q (w 0xf4c1c483870d6d 0xca46458e3f0546 0x1c2c37781cd014e 0x279410e8213042e) (w 0x34f40b187850cf6 0x5c487878b03be 0x1f1c6af850d0f8a 0x1ec43e082f70a16))) (q (q (w 0x12244e641df8f86 0x4f43cf85eb045b 0xc4053844b1c7e 0x77c20e87c3002e) (w 0xf4c236827684d3 0x6b403987bf152e 0x223c104820d032e 0x34fc1c384b3084a)) (q (w 0x1b5c3c287210e16 0x82213ec0170cf6 0xc6a141c3d1032e 0xef4507840d1bba) (w 0x9f469e82831baa 0x1c54134850d0f8a 0x87c3c087390f0a 0x357c4f281cd1376)))) (q (q (q (w 0x1ec43e082f70f8e 0x142c01880170f86 0x57c03c8c2684fb 0x15246448689122e) (w 0x12cc3df837f0b5e 0x1f443ea842913ce 0x1bbc3ad81cd04fa 0x19ec3c089e50e42)) (q (w 0x143413487cf0f0a 0xbdc3e38d5f002e 0x77c3e187b10f82 0x2cd40ca41df8a16) (w 0xada134c5bb14c2 0x1a8458282db05e2 0x152c391871d181e 0x14346d282690faa))) (q (q (w 0x142c3e384290062 0x1efc3e087d10452 0x23cc403427d8072 0x1a843bf8b0505b6) (w 0x1c8c38e88f5181e 0x10a428687d50a96 0x1f44114850b0f8e 0xa0e01c87bf0f82)) (q (w 0xa9615f88730d59 0x174c25942ab8302 0x303c36e871d05be 0x10a401c82ab160a) (w 0x2cfc0ca42b78452 0x170430a862d1326 0x19d43398acb160a 0x201c178837f1946)))))) (q (q (q (q (q (w 0x1c843bf82db0966 0x1d843af89510d42 0xa0c15b853f1cea 0x1f1c214803104fa) (w 0x1f043e882290a16 0x177a13ec0390f7e 0x9d45ed82930c2a 0x1c5c38786d712a2)) (q (w 0x2c1434f84750fa6 0x142c3e384290f3e 0xaac3df87c10452 0x9f469e87d10072) (w 0x142c3e387c11abe 0x12a2141c50d03be 0x1f1c3e687d514ca 0x9f43e582830fa2))) (q (q (w 0x1efc28687d10452 0x1f046af81df0072 0x35da13ec50b0f8e 0xa0e2dd8a23129a) (w 0x1f4c4038b3900c5 0x14ac45b819518a6 0xaae28680390f8a 0x1f4c6cc861510b9)) (q (w 0x14f423b849d1392 0xe543e580310302 0x65215bc2830f9e 0x296445b880718a6) (w 0x14343e284770a52 0xa0c15582b7160a 0xb3601c83950f96 0xb3429e80fb0df9)))) (q (q (q (w 0xe401882ab056e 0xe543e5850d0f8a 0x226c0ca40fb8506 0xab401c8af91cfa) (w 0x135c23d8a768507 0x73c2dc818d044e 0x1c54390822103a2 0x1e144dd89e50e16)) (q (w 0x6540da8db7100e 0x1f0417883130cd2 0x1f341c380390f7e 0x14343e2850b0f8e) (w 0x31ec199418d8fa6 0x89e2e38da083a3 0xaae0ca887310a9 0x187c312818d03a2))) (q (q (w 0x9f415680fb0506 0x1f1c3d887c11abe 0x77c01c80310a16 0x6360d1857881f7) (w 0x264c06941d18a8a 0x1d445ed41df8cfa 0x9f64a888ab12f6 0x11f457685431371)) (q (w 0x1c9439984db089a 0xe041c4868d0d26 0x36421484b3095e 0x37340ca428381b6) (w 0x19cc3e9828d04be 0x1bec30a8617043e 0x150c1a585ef0bea 0x19f45768a4d0f96))))) (q (q (q (q (w 0x121c01c80170852 0xa4412f82d2856f 0x87c3218673051a 0x17bc2fa824d0c2a) (w 0x12b44d7834f0a86 0x1d9415b833d0702 0x46469a86950e66 0x144c3e68adf0506)) (q (w 0x3ec09980310cfa 0x1f1c214850d0f8a 0x36406b80170a16 0x1c54385879f01b6) (w 0xe457a89510e42 0xfe01f89ae8507 0x136c2268c790bc1 0x1a343e58725007e))) (q (q (w 0x152c16b81190a82 0x16541c386f90faa 0x2bd43a089510506 0x1f1407d81330a26) (w 0x142c3e384290a1a 0x35c01c80170fa2 0x1c2c3cf80db01b2 0x152c561403f8e42)) (q (w 0x393c56f862b068e 0x37341ea819515f2 0x1f4c23b83491a7a 0x1c546918b4d08ea) (w 0xe400b8785007e 0x1efc3cf87d10852 0x142c286867d0f8e 0x1f4a01fc0fb0062)))) (q (q (q (w 0xef430a80d9958a 0x187c06c40db95f2 0x34f423a40d98c2a 0x1f4c15489888267) (w 0x36643e587cf03be 0x3364018839512ba 0x20f406d819501b2 0xe400b87c30f02)) (q (w 0xfc5b187bf0f3e 0x216201fc03101f6 0x5ec53840d98cfa 0x9dc0cb883881b7) (w 0x1a8c33a867b0dae 0x1e8401883bd0632 0x3ec06d8017007e 0x1e7c4ca87d28507))) (q (q (w 0x5c3518781107a 0x21ec1d5833e8523 0x15ac30d857f0ec6 0x11c41a483650892) (w 0x18342a3842508ea 0x65c14886151cfa 0x1d5413b821f0442 0x17a4136867d0d46)) (q (w 0x1e1438a867b0dae 0x236a110c7a1002e 0x151c23985830692 0x187c4d68e7d08ee) (w 0x19f43c287150442 0x88600b87a104da 0xc450785c103bd 0x16ec5118ae883bf))))))))) (q (q (q (q (q (q (q (q (w 0x15dc00b82648523 0x9b411081df0fa6 0xc45b18283032a 0x74401f80fb01b6) (w 0x36c14181950442 0x3ec018850d16c6 0x8a43e841d1807e 0x1a8c110c0170eaa)) (q (w 0x36c0e8803f0f42 0xa4c110426581f6 0xa6c3d642838f42 0x1e9414d87ec856f) (w 0xb345ed87d0859b 0x1e8457a822112a2 0x36c0e8803f0a16 0x652167c61501f6))) (q (q (w 0x2d3415b42d395be 0x88438a82cd1846 0xa0c33084770f0a 0x99406d8017059e) (w 0x19f401f87a103a2 0xfe3e080fb0a16 0x276437982bf11a9 0x4120e8c0fb007e)) (q (w 0x2cc100806f1dba 0x210c0aa815b000e 0x18cc4b38345019e 0x325c03480c08443) (w 0xfc0ba803102b6 0x32fc2e7426581f6 0x316c29e86130782 0x994063810110fe)))) (q (q (q (w 0x63c15c81c7186a 0x3ec01f81750cfa 0xc433986250cea 0x55c5d88a4e8203) (w 0x65463682010507 0x5d433a82210202 0x19cc28580fb007e 0x7ec14141018062)) (q (w 0x3ec01f81750402 0x3302141c0310cea 0xade01886750346 0x19f42a281a5179d) (w 0x31c62d850d056e 0x3ec01f8175192e 0x69601886730c4a 0x316c2a38cd9179d))) (q (q (w 0x6943128c97018e 0x88433e8283032a 0xfc0ba86750ce6 0x696285803101f6) (w 0x2dfc037804b0b5d 0xa2a15bc96902ae 0xb3633e82bf833e 0xc722806f02ad)) (q (w 0xdc166810b01de 0xadc2ff89c9068e 0x31c31281a50b82 0x4041418195192e) (w 0x5d433a86730442 0x142c01880fb007e 0x55c5d88130806f 0x3041e083c70136))))) (q (q (q (q (w 0xa0c0ca80370066 0x19d433982210c4a 0xfc0ba80310a16 0x104c051403781f6) (w 0xcc07d817500d2 0xae4130409b807e 0x41422f810d016e 0x3044e48625019e)) (q (w 0x5d401880330136 0x4fa04dc0fb007e 0x1f2c10e878307ee 0x1f0c3e987cf0f16) (w 0x15bc48a40c1802e 0xc9c5ff834912be 0x1c2c3778933079a 0x19ec3c183f7070e))) (q (q (w 0x1e2c69f821d0f0a 0x1f1c3e187d30f9e 0x5c28585770182 0x224193410183a2) (w 0x37646f88a9709be 0x2722044c7c3002e 0x14f4098c5e50b8e 0x3ec01f81750062)) (q (w 0x1bbc04483ce827f 0x1e1433d83870e16 0x1f1c3e2878b0f9a 0x10441488089802e) (w 0x26c080813f07e2 0x744285850d032a 0x3ec01b831905e2 0x16f430a803a8137)))) (q (q (q (w 0x1f44044842912ba 0x5c018850d0f8e 0x142c01b82f103a2 0x2aac01f813d0136) (w 0x4fa01dc09b0062 0xc640ca803b07e2 0x15aa01dc0fb006e 0x4140e381c1004a)) (q (w 0x961a180cf021a 0x7040d381a91b65 0x19f40128b230e36 0xc45d9853d0a1a) (w 0x9607d803f02ea 0xdd40198aef1645 0x2e0422f40898a1a 0x302080c0cf020a))) (q (q (w 0xe34334810118d2 0x14f404480250a92 0x5d4018850d1766 0x15dc01b80fb007e) (w 0x26c0e8850b0076 0x2e40578152804b 0x218c3684089848e 0x3063c287151852)) (q (w 0x2f6c0708619129d 0x45c08c859b039e 0x1f4c3ea87cd0f7e 0x3643e387c10fa2) (w 0x11dc04480c101ae 0xd041e083c70a7a 0x18cc531887b0b62 0x5d4018850d0cfa)))))) (q (q (q (q (q (w 0x15dc00b80fb007e 0x2bd44a888f50076 0x152c0da81d10a16 0x432044c09b004a) (w 0x14f4210803318f6 0xd0c1a28495019e 0xc428680250112 0xec07d803f02ea)) (q (w 0x3ec01b8319032a 0x19cc3188264804b 0xc40c98317019a 0xf0a01bc0fb007e) (w 0xf0433e83471ae2 0x5d424e853d0cea 0x19cc31580fb007e 0xee01b80250062))) (q (q (w 0xdcc64584430a09 0x15dc2a587850e16 0xec0978adf03f6 0x19d43398dd50782) (w 0x74400b850d0cfa 0x14f41f8850b0f8e 0xc401b8025093a 0xee07d803f02ea)) (q (w 0x22633e86691c51 0x6541c68b430a91 0x9fc0398c9e8137 0xfc41658b430cc6) (w 0x1c2c0ca849d0a7a 0x15dc044809b0f0a 0x5c285850d0cfa 0x9424e853d03a2)))) (q (q (q (w 0xfc0ba8031006e 0x38ac07d803b0632 0x9424e803b0632 0x19f407d803f006e) (w 0x32dc6ba8796804b 0x1e7201bc34f0e0a 0xee3fb882d1aea 0x11d413885570f95)) (q (w 0xdc01d84290bc2 0x1ce44998a6b0186 0x1e043c1837d0e2a 0x5c2b781c50f0a) (w 0x320433185770c2a 0xb2c5a18e4b135a 0x1f1c012850d0cfa 0x2e0a01bc50b0062))) (q (q (w 0x2b5c14282bb1866 0x17a01dc67d05d2 0x25442f987d119de 0x7141be8af5160a) (w 0x198c2b785830b0e 0xfe10f89ad0c2a 0x91400380af1929 0x3440bc803f0576)) (q (w 0x77201fc9ad05ce 0x94285850d03c6 0xfc175810f002e 0x143406d86750076) (w 0x65471580370616 0x142c018802515aa 0x2b340ee403b8cfa 0xd1c6538778807f))))) (q (q (q (q (w 0xca202fc62b0cd2 0x1f443e18d3d01e6 0x19d417887c70f3e 0x2c1438a86ef00be) (w 0x7141be87850cf6 0x19f40e385830b16 0x142c01280310a1a 0xd8202fc15f002e)) (q (w 0x2263e387d11a7a 0x2242148ae10bdd 0x254438a87c70fa2 0x26b430a8af50f0a) (w 0x142c28680170cfa 0x26b402f8657160a 0x2b547158195006e 0xec33e8031004a))) (q (q (w 0x1e1438a8906806f 0xd74010820e8077 0x6c0ef85470ad6 0x71c0e08b050076) (w 0x142c286867d0576 0x11dc0128c85002e 0xee24c8493093a 0x354c2ef8c590a8d)) (q (w 0x94285861f0036 0x2c1438a8c2880bf 0x160c0e2837d0f0a 0x30a45f78b048137) (w 0x17c057c7850e2a 0x5c23b849d0926 0xec2858025190a 0x264c2e0854a8183)))) (q (q (q (w 0x143433e80c11412 0x124c02f809b0932 0x5c23b849d0076 0x3062858025190a) (w 0x22fc1cb8021010d 0x78c0d182111732 0x126450489930a96 0x2bc23b849d0136)) (q (w 0x5c286867d0182 0x127423b8025190a 0x142c249803b00be 0x65464280370aee) (w 0xde012803115aa 0x78c3c68bb70a91 0x14342858025032a 0x371c18281468077))) (q (q (w 0xee01280310076 0x17e407859b104d 0x26e00b859b0f99 0x1260248d551019) (w 0x282402f809b1022 0x6441a081cd0b26 0x2d242d885cf139e 0x152c33e86750ce6)) (q (w 0x26e00b87810e72 0x2034419818d1015 0x2be2a588111026 0x137c48f86890f95) (w 0x3062f586e70f9e 0x4343f281c115b1 0x243c29e803307e2 0x1f0a061c15d02be))))))) (q (q (q (q (q (q (w 0x15dc06180c18182 0xbc400b87850e16 0x15dc3e68ced0f9a 0x203a061caf50e82) (w 0x5c0ee40af815e 0xbbc087850d0a16 0x1ce405780c3039a 0x142c2bb80170f02)) (q (w 0x30467640c38a1a 0x77408782ef039a 0xbc457a8741002e 0x104c22e887a8183) (w 0xc4061853d18d2 0x1f34060890f02ba 0x5c3c08739015e 0xc2c286850b0aee))) (q (q (w 0xf1c05140c3804a 0x30c2938a6d1392 0x5740af890f0066 0x65405787cd0182) (w 0x9404d830b060a 0x5c3c087390062 0x142c01b85770076 0xcc05140af8a1a)) (q (w 0x30e13587c28183 0xf1c25380c1121e 0x29b42e78341068a 0xc140ca85270a52) (w 0x9404d82f10616 0x15dc01d80170062 0x306286850b006e 0x243c061c0170185)))) (q (q (q (w 0x137c344808881a3 0x17ac37387c30f9e 0x36600b87850e2a 0x36e06b8a7d1609) (w 0x14340ae817f01b2 0xcc08240f38a16 0x2a3a06dc0d701b6 0x41408680b50572)) (q (w 0x345406c40b58066 0x21ec22e80db016a 0x3cc29e8c690826 0x2bc17080c101a2) (w 0xbc4182830b032a 0x142c012850d0136 0xc401b803b0aee 0x43c403803e8137))) (q (q (w 0xd041a28dc71a8a 0x28e41808be51692 0x143401d809b0072 0xdc01280310a16) (w 0x98c61e82d08077 0x237c6b783331306 0xfe01c850b0a1a 0xcdc199852b16ad)) (q (w 0xfa04dc0311036 0x26c19988b905fe 0x19cc01b803b004a 0x43c3ea403f8062) (w 0x23d4012850d05d6 0x26e285803f15ea 0x1f1c2cd86591051 0x196440240af802e))))) (q (q (q (q (w 0x33ec56b40b58ff6 0x371c05a80af039a 0x143404d821f1036 0x185433a85b1004a) (w 0xfc00b80310ce6 0x4f4487403f8a16 0x385442b409b82be 0x21bc69e87cb07a6)) (q (w 0x1f3404d838709be 0xbc42a587d10f86 0x5c3c287c50e16 0xc2c0ca87c70a1a) (w 0x9401f83050602 0xc401d8aab0a16 0x362c0ca403f806e 0x2aac01f8a5514c2))) (q (q (w 0xc4285850d0076 0x2a7415f403b806e 0x5c26f867d0476 0xbc418281950602) (w 0xfe01280370076 0xc2c01f806b121d 0x941808305032a 0xfe01283010f86)) (q (w 0x1e0c4b7841f1a7d 0x30d4403891880d7 0xccc3cf81c70912 0x185401b87d31a82) (w 0x19cc31381950c4a 0x1efc018803b007e 0x78c01240378072 0xba42ff88228137)))) (q (q (q (w 0x94285850d0136 0xec018803f0ce6 0x9401f8c088137 0x1e642cd8792815f) (w 0x3061fb8564816b 0x65431282270ce9 0xc401f86730c4e 0x30405a40d18076)) (q (w 0x16c4068857700be 0x2bc0e687c30cea 0xfc04d87831266 0xdc00b80310a16) (w 0x1664035880c81b3 0x47c2bb853f0a8e 0x1d0406c8c5d0012 0x19d42d8805515ea))) (q (q (w 0x19cc3138195002e 0xdc04d8031007e 0x73433e850b0076 0x189c62f406b815e) (w 0x2eac05780310ce6 0x9401f806b0076 0x2d427d80c08077 0xec068857700be)) (q (w 0x19d42d880af039a 0xc401f87c3002e 0xc628580370136 0x9601884170049) (w 0x26da018c2631b95 0xde2148b4d11ee 0x284a01dcd4d1c61 0xfe24984990c6e)))))) (q (q (q (q (q (w 0x375446c80d31569 0x1ae27b8de680bf 0x26e31a8e790cc1 0xf4a057c48110a1) (w 0x21dc07b40b58e16 0x3461de805e8183 0x388206cc2fb1cd1 0x18d443288d91326)) (q (w 0x72470f40db8c3e 0x2e44393834681e7 0x8e016802281f7 0x1f32080c3f90efd) (w 0x4163e587c70952 0x1f2409ec4830f3d 0x51e38a8470827f 0xca20a9c00518ed))) (q (q (w 0xabc726418d9c8e 0x69e31e8246834b 0x1fd20d4c7571649 0x73e3f7878f12b2) (w 0x69e14781a70511 0x27020e8c50f1b2d 0x26c46d380bb016e 0x243a0efc23b0c7a)) (q (w 0x8860af874b18ea 0x9444442278072 0x54e0738152848f 0x99629c8dab0a6d) (w 0x2be42a38e8f1935 0x13c400d8d990ce6 0x9ae4c984930c3e 0x83213fc2311b4d)))) (q (q (q (w 0x30645b4428383f2 0x14dc4da8992856f 0xb362758d16857f 0x11ca167cbf90a71) (w 0x1d1a16bc34f0902 0x2f2c07b42fb8766 0x15fc0d188fa85ff 0xcf614f8276864f)) (q (w 0xcfe33e82c31b89 0x25721aec4890f29 0x1d3c13d43619a3e 0xdce57e85e484f7) (w 0x63c768437b94ea 0xaf431c828c8703 0xe56267802a8713 0xe5e10683e30b5d))) (q (q (w 0xece4e1857b0885 0x278212bc2571189 0x1644a0416782ce 0x16465043c387de) (w 0x2c9a1e3c35f0d1e 0xf3e2e78bd1031e 0xf560d581ad01c5 0x9e107802707d9)) (q (w 0x35da1fcc9df041d 0x9c2f3427b84f6 0x32440d680ee881b 0x2f0a208cc01000e) (w 0x60475d435586aa 0xaa4244802a8827 0x2407289468833 0x179a20fc03903ce))))) (q (q (q (q (w 0x102c1c6443f8702 0x110e4f78c3a871b 0x1126068870111f9 0x151a225c4f50a6d) (w 0x187c715809b1636 0x26e58880390892 0x112626884d311a5 0xc3674e8b710619)) (q (w 0xb445a483270f45 0x33e2226c54b111a 0x34f4460403d807a 0x1d5c3d783690e56) (w 0x71c2f38c3507e2 0x12ec131862505a2 0xbf461f8039160a 0x302417380730666))) (q (q (w 0x201c55442d18602 0xccc61f82930fa6 0x33bc1688c450c2a 0xb463cf830105fa) (w 0x1c542398a331a79 0x1efc24482750daa 0x3654010879f0fa6 0x219c10f8877038e)) (q (w 0xa4c10282d111ba 0xbf461f8c0903c2 0xe458283010666 0x65431384ba8043) (w 0xb4625281c105ce 0x30241688021041d 0x22e4180833305fa 0x86180833305fa)))) (q (q (q (w 0xb463e989bf0f91 0x71c0e08ded0bcd 0x390467a803c85fb 0x50c3b88cf7030e) (w 0xbf40ca89490062 0xccc45c83370a1e 0x2040c3403d8602 0x261c62a814307f2)) (q (w 0x1904226894904c6 0x259419b803d0cfe 0x78c57981e11172 0xccc01c8b8f08d6) (w 0x25c201ec3010042 0x71c320819513d6 0x2bcc01e8d3911de 0xe45c7846b03c6))) (q (q (w 0xf618080210666 0x77217ec9eb130d 0x61c20d8e8b1202 0x43c4c3814305fa) (w 0xcdc226894904c6 0x11ac0f18af31172 0x841998039171e 0xc20a1c03d0602)) (q (w 0x77601289491ada 0x61c4c181231881 0x179c10780970a22 0x7740ca81c70382) (w 0x50c320867f004a 0x22e40f18af3007a 0xccc19b8b8f08d6 0xf601083010072)))))))) (q (q (q (q (q (q (w 0x8401e81d715fd 0x1a1c3ed40218072 0x1a1c404403d8fc2 0x1a0c28f4143901e) (w 0x77638687c4830f 0x98e270802508cd 0x2e605c85fb1789 0x945218267017d)) (q (w 0x28b43e840bf89c2 0xd042e3837284cf 0xda62708dc885fb 0x6a21b9c40b07d5) (w 0x6a62c8834306da 0xaaa1b6c021002d 0x1f9a155c0170072 0x1eda1f5c7e90d0e))) (q (q (w 0x23e21fcc7bb0d0e 0x1a1c410444d861e 0x1a1c401445d902a 0x944ee445f8ffa) (w 0x2d7c70582be88cf 0x3a420c1c0250306 0x89416d42bf8c4e 0x133c13e42f985f2)) (q (w 0x11ae28087d084fb 0x5c01c8d611981 0xaac6ec880688db 0xdb448080170666) (w 0xaae00b833313e2 0xdb4230855d08d9 0x179c2f281c70cfe 0x60449e802504f6)))) (q (q (q (w 0xcdc29883330072 0x201c48082ab002e 0x31142e683ce8557 0xe431b86530ce2) (w 0x19fc00b82ab0cb6 0x196c5fd436d804a 0x11b600b82ab079f 0x5c236836d191d)) (q (w 0x196c6878ba086db 0xdb61b680170556 0xaae00b8c3f0555 0xaae1558333002d) (w 0x52404a83b900d9 0x80c43e85ab0cea 0x22dc0ed85c3041a 0x1b600b836d0556))) (q (q (w 0x25627883bf17f5 0x258432f8d2b1d01 0x13b457488068293 0xc4c0ca81491202) (w 0xcbc04a85a7061e 0x1b4335866d002e 0x347c27089028407 0x35dc40342ab80da)) (q (w 0x240a0f9c1f306db 0x7cc27083990eb2 0x14220f9c06d0cda 0x117c22e82291422) (w 0x28fc01e83eb0e7e 0xe425b84e10732 0x196c036830105e2 0x3ac06a43b9802e))))) (q (q (q (q (w 0x245fd818109da 0xee438c8085025a 0x196c2d687d10486 0x1cc10185a503e6) (w 0xc0418783150072 0x1b4336801710fa 0x350a06ac1cd012a 0xe40128531004e)) (q (w 0x9e0368017065e 0x50c1f588a907f1 0xbc41bf83a3004e 0x21f42678301062a) (w 0x73404a806d0cda 0x652013c0170cb6 0xc3c18985a70292 0x5c197866d0cd6))) (q (q (w 0xf32075c09500da 0x8a41a782d90db6 0xfac39f845f08ba 0xe643e88a3f007a) (w 0x9c2d684b709c2 0x196c075837f0b4a 0x1b418082f10072 0x9e06a81cd002e)) (q (w 0x6544818c9f1871 0x5c036830f0626 0xf4298836c807b 0x14ba013c0d5004e) (w 0x178c38c890307c2 0x5240e281c30556 0x8342d585a9032a 0x19ac18783130412)))) (q (q (q (w 0x1b400b832f0cda 0x183c480403d812a 0x5c197803d004e 0x9c30783cf00da) (w 0x1b400b832f007a 0x1b41898c4c804f 0xf600b80270672 0x27ac4944095900e)) (q (w 0x19b400b83011bb2 0x9c19c809500da 0x240a04ac03d002e 0xf404a81951bb2) (w 0xc3c18980270672 0x9e00b806d0602 0x131201ec5f70fa1 0x327c2a48a551306))) (q (q (w 0x26441488d9d1776 0x25742dd8c391b5a 0x65418083151b0e 0x1b41878313004e) (w 0x5c48080250cfe 0x356544866e812b 0x4ea04ac095100d 0xfc4769809101ea)) (q (w 0x29429a88ed00ba 0x3654672803f06de 0x9e43e282970332 0x2c143cf8ec31a8e) (w 0x350466a87cb0f9e 0x196c0da83150a26 0x1a9431b867d187e 0x1a6c35886df0e12)))))) (q (q (q (q (w 0x73416c86e10dba 0x1f4411482f10412 0x654629815d0c6a 0x1b41878313004e) (w 0x5c01c809500e6 0x25400b865b17f6 0x19944c98654804f 0x7145be8bfd0cd2)) (q (w 0x314c18a8027040a 0xc4c61f830f032a 0x25400b896100da 0x5c03683010f82) (w 0x1ec400b80390f7e 0x9e00b806d062a 0xfe00b860f17f5 0xe45fd8d411609))) (q (q (w 0x1a643e0405d802e 0x65c10681cd00ba 0xc041788027041e 0x30fc31a87d1007e) (w 0x1b41878313032a 0x1efc00b80950cb6 0x2fea013c0170072 0x19fc00b865b004a)) (q (w 0x1b2013c095004e 0x23a201fc0171aa2 0x33043b581971da6 0xc54178887b0cde) (w 0x9c00b806d0602 0x1f1a04ac7d10452 0xc541788ed3130a 0x2f9a052c01700da)))) (q (q (q (w 0x14d40528a991b7a 0x25430a862b0ca2 0x1f446a1867f00ba 0x1b418084670702) (w 0xb1c012865b004e 0x17600b803f18a6 0x201a04ac9830419 0x79c04a83811a72)) (q (w 0x1b41808313000e 0x5c307805d004e 0x363c6ad8008812b 0xc041898cd30412) (w 0x296013801700da 0x1f1469e84890881 0x1f343e9879f0f8e 0x30d41f88531011e))) (w 0x24440138b690bce 0x109419c8039100e 0x17400b8025145a 0x1d7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(7,123624987840968476690931730),(11,1572993),(12,12550545441),(13,1121529913046417620),(16,1581243),(17,65288156192370657376477319),(18,1843423),(19,1925249),(21,8117112376369988698144),(23,9150684072475383972018),(24,14765465781),(27,34760011924706099892297750),(28,1581239),(29,8228090130621636223126),(30,135806129561714),(31,1376385),(33,6774587278111916776881606179225670),(35,515044717905919163514049634440),(36,7261716727097430491967127309467727),(38,1116998272919207993),(43,995415378242396315),(45,1058466319492587659),(46,1121520010930905143),(47,9187586567821118341292),(49,6715299460350502297679),(53,133604958503069),(54,1540225),(63,1117025764669923533),(68,12618662943985625579542),(71,73450877617735296687448270),(74,68008866516331175979999287),(77,75264709163593350231105722),(78,1013431976445845649),(82,1035949973978628225),(83,1974445),(84,28110587807869520008265734),(87,576527279267119136),(90,1932087675817869326),(92,1112523810350194843),(95,132506252435616),(96,8966176068549947244678),(97,1080969473349353504),(98,72846525388392424357380302),(104,1121531563454726360),(105,1121531563454693545),(106,9113786076880113991850),(108,1094480824873951386),(109,1121529912710758584),(113,8486502173637977514081),(116,5050929130654160419274118334079110),(117,4929182670483472206128742551478327),(118,5050916747929738151449241551757512),(120,1013430323420274833),(121,128102769434758),(123,129205167079578),(125,1094503917571219660),(126,1053957225595887754),(128,599233709661055637859586695218),(129,6383294111765815763079),(130,13651644583316340760626),(143,1108019114163789971),(151,132505916514461),(152,1085491219818741913),(153,1540357530223001622),(158,10201342041),(159,15033630809),(163,235851150409750),(166,66801121396443998319747208),(168,56825306493165181198278796),(169,9076888057641786613895),(172,67103500542396034423349388),(175,105563586494497),(176,85772108308513),(177,292766414593564689),(178,85771571437601),(179,4722803382066648457245),(181,123155504037921),(182,105563317608481),(183,123154966519841),(193,136904298733713),(195,12987052816778656350240),(198,6490955433159391457044966790332448),(210,55315034689386229911437448),(211,56221839838157080735432850),(212,5030634339535307484575549785497768),(220,35364179619045444489150503),(223,36271648864101102483046444),(229,8892371075658583056529),(231,871582331471090706600543387680),(232,1058466322915647623),(238,72543814246023676207759392),(239,1094498968896233655),(247,16712081580),(248,1163307),(252,8043627195683057139855),(261,1121528814138654798),(266,1842034374364004401),(268,70730646931584805994356750),(270,131951059542065),(272,113812339654689),(275,113811735674913),(278,15201202598604196814873),(279,9076626847213997572243),(288,950361788171845811),(291,15100747921),(292,576496490189815840),(293,4169401059854355226653),(294,112443752355270242096283730),(296,123709890822301),(297,576496490458316832),(299,1040433231030558870),(300,1094497319091937461),(301,614090803521227667738425557089),(304,12215050386),(305,70730683856649286686728396),(306,8302034753246746378393),(307,15503966322),(308,1085496718316503212),(309,9187573047126497370305),(317,16175161532),(318,126034759864846841744384026),(319,74357904041852891922079890),(320,9187586552975496487066),(321,981888085410529436),(322,1121499123834839191),(323,9113533846159560597658),(328,8966203116540755804329),(338,123708011446425),(342,133605428306101),(345,106114483224718),(346,8966122023157207605398),(347,74962293196215706065412264),(351,1094506666551419061),(354,8302030234801161896089),(358,999919527357014173),(359,1085491220154286240),(360,1117015858796429344),(361,1058466870792093853),(363,12618117938603604172822),(369,8966135555399117086907),(380,11585073224685896048666),(381,4021867634162894471208),(382,16174915772),(383,8670811972446337450118),(390,1121502420826038417),(392,106114483200033),(403,1085494518957596841),(405,1441187618913386528),(414,11437526291493953937430),(415,9187523506430144848025),(425,103375185313602399072010312),(426,8892371097101610336457),(428,8560329705973458714759),(430,1540297597712261145),(432,1099010816001925309),(436,123709756686490),(441,8892344075503846113422),(445,16175169724),(446,1121499123901980838),(448,128658498338985),(452,1121496924475826326),(454,72846488553454371031695569),(455,7464226349789387355817909219360840),(458,4464530948985931104288),(459,1058470172212977834),(463,1062978719373934731),(464,599233709661082659456545456166),(468,1540357530962214994),(470,1094498968963309715),(471,6774587279018832520536411041497158),(473,9187586566722344992974),(474,15200626076826045120544),(478,136905506914477),(479,16175046861),(481,70730351783723065270427790),(483,4746653366775988855512702708203654),(486,1504246261309063238),(487,136904231624833),(488,13208985781440458899494),(489,1504245711217672206),(490,999899733798363233),(494,106114147680398),(510,12987016787981905428497),(511,132505111265448),(512,1112521614883938509),(513,116562259992721),(514,120409208348827),(516,1630361895557636173),(518,8892330557008382443662),(520,127007485780107),(521,8302034746649475555481),(522,8892253969423082332296),(523,1532077),(524,990858442837327897),(525,132506654941329),(527,5030616993865876554747850454548614),(529,1080987070167130256),(531,4243124977508542398470),(533,136904164434089),(536,1058466322915647630),(538,576523980396781594),(541,75264709159085901977419922),(543,1085496167016906921),(545,4722848418062922276934),(546,455612715245090992391564951686),(548,1747449987975569480),(549,1013431976445870237),(550,1121528264315642037),(555,74055635688959689088524448),(560,1085496167016906918),(563,16712098017),(565,136903291977842),(567,1540357530223050834),(568,188022394601494),(569,188022394503190),(570,188021991850006),(578,4722848424660730249295),(583,132505379938449),(592,11409694859),(596,13651108587333000847410),(598,1558296054712647754),(599,1558296054712647706),(608,1094498969231777973),(623,9150404786065225777184),(628,66196252509633430609363084),(631,9187491980133442781341),(638,8634058124473125273682),(639,8670811988389457379462),(641,12987016787981905813536),(643,1094506666551681237),(644,1504258905759932430),(652,12987084341976316444752),(653,12987084355170791555104),(654,12987084341976316379168),(655,12987084341976047943712),(665,576522881690370096),(684,9150512907648506642489),(687,74962330053670659157295261),(688,999913480378695825),(691,1108013067184922663),(700,1040455773703487654),(710,9187573047676252905653),(717,4722852930459380867114),(718,576519582752784426),(721,71637525718743957326094478),(729,576514084792107040),(732,12766200854575686836250),(734,1085496717980942542),(735,1121528814138876077),(738,1058458625931321514),(741,1121528812594897041),(744,15772000398),(752,576524531696025650),(757,3383424),(766,8966203116540420317386),(768,135804384403613),(773,1094498969231794357),(804,8302034753246746378385),(813,16712081601),(827,136905506963666),(828,9187491980683265974429),(829,3539072),(832,544997684231733304),(834,1121529913448865973),(837,36574175444400737622622240),(839,8486502186836680622214),(840,960738189273935717818408632337),(841,222652312666118),(842,224851335921670),(843,224853617901608),(845,3449143),(846,576514084792041504),(848,3547451),(851,3547409),(853,109412029908202684592807978),(854,869293695673041049),(857,102816485294234),(858,216057524879400),(860,220455571390504),(861,3187015),(862,3186983),(863,16309272759),(864,3186987),(867,222656742391880),(868,1581110),(870,3350827),(871,3383607),(872,70374650331158),(873,12953297049),(875,3547447),(876,3383611),(881,129207784136843),(882,9150670550679573553319),(886,73450582456313818746601626),(887,3547457),(888,9187559539074045149352),(890,1107986675685073031),(891,96718788228419618752167965),(897,3088719),(899,609139949689493469687683842216),(900,3481935),(901,3514703),(904,3449175),(905,132506990534801),(906,3514711),(911,11806974655895244832800),(912,3514715),(918,1121531562246709432),(919,9076897096180008960212),(923,1058466323049865370),(924,3449191),(925,3481959),(927,1080987069696835665),(928,3416427),(929,936836693692129415),(930,1085495068109471917),(933,123158188490785),(935,16175161545),(937,1035948324778795213),(938,576491542320398358),(939,132505379938511),(941,3449203),(942,1085491220153868441),(947,1108019114164330709),(949,1090001416851513549),(950,74962256289213461229142160),(951,136905036890226),(953,131955220553809),(954,1108019114164265138),(955,594281949282553230761127018528),(956,5050929130957240541510853958500374),(957,576496490458251296),(958,136904298848416),(959,3408000),(960,3440768),(961,3473536),(962,3506304),(963,1099010266179010769),(964,8043483056850581823504),(966,1058470171877425339),(968,1080977169931051089),(973,1103484724587069579),(976,10200997911),(977,1085494518957588649),(986,1540350927046377542),(1002,12766236898774325248026),(1009,4722659249284238802973),(1010,12322906976431257542670),(1013,8855365002463449587776),(1016,136904298848439),(1027,16644964481),(1036,1099011914909606109),(1037,120958292951208),(1047,9150666030035837517881),(1048,12323339334091253866566),(1049,108203325485551235583762511),(1050,999912930287362190),(1051,9150621011627119288416),(1053,8670969627573977489550),(1054,3449209),(1055,3088705),(1058,36574286124865180886564896),(1059,13872496542763753201752),(1060,12953550881),(1061,11585257889863609835570),(1062,576527280542253112),(1063,8855301932278463569979),(1064,576514084523606048),(1065,131951059804241),(1067,4722884455657577693222),(1069,576527279736946744),(1070,544999334170386520),(1071,129207784038539),(1072,1058466873409683663),(1075,1094478076094775450),(1076,1053962173196869770),(1077,1094478076094898346),(1078,8855419025868775497821),(1080,1094478076094685318),(1082,1020099166546597742856454406176),(1083,1094477525801844870),(1084,11437526296992653131814),(1085,1099010266179010764),(1088,16375980203),(1089,2629947),(1090,1089987120515678387),(1091,1013431976781357201),(1096,132506923581642),(1097,869296444452176025),(1098,12987016787981637378080),(1099,102816283861146),(1101,1053967119858172073),(1102,3514721),(1103,2892097),(1104,133055605498061),(1105,13577853039091116417041),(1107,12765583798203610259485),(1108,27808651491857247890653213),(1109,3416379),(1110,127007485935751),(1112,123709555335328),(1114,15101305032),(1115,12953428128),(1116,106115288629401),(1117,15503646890),(1118,15503335559),(1121,11610996875),(1122,127005875388566),(1123,14832853192),(1124,16643792985),(1125,16644833369),(1126,316947410253449492811305132054),(1127,9187573042176412975271),(1128,9150593972441799458873),(1132,136905506881720),(1136,102815814008966),(1137,15772115110),(1138,129758144315579),(1139,96720965417136211108495392),(1140,18136064257745605194104854),(1141,136905506963634),(1143,16510623951),(1144,3383631),(1146,3416411),(1150,136905507012824),(1152,16644833409),(1154,16174940365),(1156,132506923581627),(1157,1108018014988058793),(1159,105563586428961),(1160,123708011643033),(1161,106114483200153),(1162,127558852591799),(1163,127005875323022),(1164,4722911482202137485337),(1165,133603213418630),(1166,128650578813027),(1168,8634112177563386011744),(1171,13893066891),(1172,1117025214578606248),(1173,12282306702),(1174,120958829871277),(1175,9076640358562769608851),(1176,8892344075504718610636),(1177,3481969),(1178,120409073991837),(1179,8892371093803075444872),(1180,129206173802669),(1181,576511335945879578),(1184,70730351783723065270190218),(1186,70730351788228314701971594),(1187,1116998273120706712),(1189,4685689749837355211910856910831642),(1192,3416435),(1193,132506923581610),(1194,1666466567536140338),(1195,132506923434157),(1196,12987016787981636993041),(1197,15772115086),(1198,134156593750236),(1199,105565331071033),(1200,16712130787),(1201,1058472368484491432),(1205,12617424989),(1206,8191345281055680061587),(1207,3481963),(1209,132506721820814),(1210,12684992654),(1211,8929264587446643253417),(1212,91269868142731),(1213,11585073225236054728730),(1214,134706416476306),(1215,1540284403572727833),(1216,8892330556458223648903),(1221,576527276448301081),(1222,8228076619823156764810),(1223,66800678634040638034854036),(1225,136904298930380),(1227,8634112159971199967296),(1228,123709286916303),(1229,12953493664),(1230,5030617005654268512698271096111256),(1231,1094477526070542490),(1232,1013431976714641568),(1233,15839469781),(1234,4722884429266077171738),(1235,9187482970183999873193),(1236,999913480378728593),(1237,134155519877308),(1238,1121531563521802409),(1239,1504253408134668358),(1241,1107986125795041427),(1244,576524531696156754),(1246,70730351792736862400528588),(1248,1094477526070411414),(1249,136905372786896),(1250,1121502422705086617),(1251,1121530463204991160),(1252,123709622419609),(1253,16174096465),(1256,544988887400448032),(1257,316941969902793790644325449754),(1258,129207784562893),(1259,8523400165387373060246),(1261,123708951240857),(1264,4722803382066648186909),(1265,4722884455657577725994),(1266,576493741612023834),(1267,4722884429816101527578),(1268,136905372598441),(1270,9187586568370605449369),(1273,123708951314577),(1274,8486502187386772472008),(1275,1067476821644869837),(1277,1108001519159402643),(1278,864761501226237984),(1279,614092012926716692373922341045),(1280,316949224269467305101740408864),(1281,1108013066178986104),(1282,1121529913046130869),(1283,1108013064030789721),(1285,1108012517094449287),(1286,1121530463808970968),(1287,136905507045596),(1290,9187573055373639614631),(1291,1121529911972389045),(1292,136905036882101),(1293,8191340772507713495179),(1294,133606502260949),(1295,1035952721482965170),(1298,74961702850853658038632600),(1299,134156258123976),(1300,1013431975707648145),(1301,12322934004627232383050),(1302,16309346526),(1303,886434588447054839993682411584),(1304,1121518917258748057),(1309,133606166765787),(1310,12953321533),(1311,16711999710),(1312,16174940269),(1313,132506252337312),(1314,224306882355276),(1315,103371201177185291807932438),(1316,508960090113040416),(1317,134155184070813),(1318,1540294300586934342),(1319,11409776786),(1320,1666466560019808338),(1321,1117024664621293710),(1323,15503966391),(1324,576517383058481174),(1326,9187559541275551695048),(1328,132506923532469),(1329,1117025764334338260),(1331,132506923385019),(1332,14832697501),(1334,1117025764334338265),(1335,1117025214511448281),(1336,12953321629),(1337,132506990485703),(1340,1117024664621293736),(1341,5030636817228848549214688766230672),(1343,130305953980587),(1344,1085496717980950733),(1345,72846414743959527830970568),(1346,9150666051479267631272),(1347,106115422830746),(1349,120409074057373),(1350,123708950970513),(1352,8929066404872709161106),(1353,8892330562506611876041),(1354,103366643654795),(1355,136352328237113),(1356,8929224051753676865738),(1357,113648177664733993184927800),(1359,131954281414705),(1362,132506654998729),(1363,8892389113150393884832),(1366,599233709365912279163365113994),(1367,599233709365916789913710870732),(1371,74357866968201516813566098),(1372,1121531559494459481),(1373,1121531563520761913),(1374,999920078253801555),(1375,1085496717980852429),(1376,72845418363038630533013646),(1379,136903761952921),(1380,136902150979737),(1381,129207381868717),(1383,1932107468168052762),(1384,136904768413877),(1386,136903963140277),(1387,8929070911221921120426),(1389,1121529912375042229),(1390,129757137445021),(1391,129207381631133),(1393,1121530462130856089),(1394,833266548458487961),(1395,75263602025646816876478609),(1397,16175136849),(1398,4722884453457749278799),(1400,16175169617),(1401,74962330121231250302116012),(1402,3408064),(1403,1121529913717514440),(1404,16376365229),(1405,1067475172176052429),(1407,1089973926376087722),(1408,1121529911972421813),(1410,12215058455),(1411,16711925874),(1412,105556874756128),(1414,1121531559494459497),(1415,1121528813870317752),(1416,1121529912375124149),(1417,129207784562827),(1418,9187586566172521988309),(1419,8080516178031825715357),(1420,136905641001160),(1422,1035930730847641768),(1423,1094503917638443174),(1424,1121526064285843656),(1426,72846414707926881850220742),(1427,126456052400296),(1428,1085496717511106767),(1429,121510599155912),(1430,8966117539350199099539),(1431,93702598165047054264844328),(1432,136905372598473),(1433,132506923507916),(1435,1094477525197996179),(1436,106114214789273),(1437,13355924648406880313355),(1438,13872496542763753201761),(1440,8892389115899508555958),(1441,1121523315305160857),(1442,1121523315976560841),(1443,16510574799),(1444,74962330121231250302075052),(1446,1540294300586934294),(1447,1099011912359174291),(1448,1504317184104259663),(1449,9187568543526937108682),(1450,123709756670112),(1453,136903963148469),(1454,132506654998697),(1456,120409074057355),(1457,133605428207773),(1458,133606502006965),(1459,15503532174),(1460,128108541165738),(1461,284754017687061764280986845209),(1462,9187564037178396377293),(1465,1121520016837714127),(1467,1085491219953025231),(1469,16711925943),(1473,1121523865061097655),(1474,846779546565034118),(1475,1108019114164297941),(1476,1058466322915647686),(1477,11141259399),(1478,129205234262170),(1481,135805324288142),(1482,999912930287337611),(1483,119861331779730),(1485,999920078253801619),(1486,128655344107686),(1487,1540287703315791951),(1490,71032915230467808044458118),(1491,106115020095641),(1492,106115020071065),(1493,1094478076094660755),(1495,13892894865),(1497,1090000317541195929),(1498,1089973926375932043),(1499,15503540393),(1500,103366643761299),(1501,1117028513717313716),(1502,11409670183),(1503,999919527893991578),(1504,75264598406567162405003416),(1505,8892330556458291241158),(1506,1103514961828012178),(1507,1117025214578606253),(1508,8265082710607321956496),(1509,98416425255046),(1510,986402131404865678),(1512,1080994218401956011),(1513,13893034119),(1514,127005942538390),(1515,96718788228419618215272465),(1516,9076838535089524097190),(1517,13651113095329869160503),(1518,7674714813513627435144),(1519,11437499272096421175334),(1521,1121515066753458342),(1522,73148867591322213893497014),(1524,8929224051202779725970),(1525,68010268703105896915665053),(1529,74357867170876144898850961),(1530,128108541304966),(1531,6973707030560253272199),(1534,129207784546474),(1535,111230030490289986723242032),(1536,15503843463),(1537,127008761438343),(1538,123158188458017),(1539,10201784459),(1540,12617998506),(1541,12617998509),(1542,103366643843240),(1546,1107986125593714823),(1547,8191340768108727459987),(1549,9076838540037661704326),(1550,12618090917005437296662),(1552,74659840312815975774109834),(1554,12416532649),(1555,100615582834826),(1557,1117025764669874381),(1558,136355616964781),(1559,129207784399021),(1560,15772434605),(1562,132506722246868),(1563,9076631350813624942742),(1564,16175161576),(1567,136902151184556),(1570,1099010266178748588),(1571,8670987648019868377226),(1572,129207784521915),(1575,1008912431550955553),(1576,129205167136937),(1577,136902151053472),(1579,1058470170803470504),(1582,11342585991),(1585,9799082127),(1586,93469629620359),(1587,93469830946951),(1588,123709286916241),(1589,1237127),(1590,130304208887976),(1591,15503655095),(1592,122607896027302),(1593,132506923581613),(1597,128655344214185),(1598,13577348635934797389872),(1599,188029843685398),(1601,13892919431),(1603,1121524965713928361),(1606,554655170762103334361312460832),(1608,1360011),(1609,1004403334365520010),(1612,8892344075503443116185),(1614,15772475506),(1615,15637749902),(1616,70730351783723065471516810),(1618,134705946517685),(1620,134155184070824),(1621,65288783476248604570755208),(1622,134703866249397),(1623,75263159357832243644145800),(1624,123159866613912),(1625,123158188392481),(1626,106114214731921),(1628,102265051635847),(1629,13208386729564038815782),(1631,1067482319538299049),(1632,130307832889510),(1633,130305752514731),(1634,123156644888609),(1635,1414234198319259698),(1636,1121529913650462901),(1637,15235530935),(1638,1085496168627519654),(1639,1117025214578221223),(1640,9187577558970179969174),(1641,70730646949642642327437483),(1643,869283246352506959),(1644,1053944579668476076),(1646,106115557064872),(1647,72543851211627149206864016),(1648,14966972506),(1649,1121496924475957398),(1650,13892731023),(1651,1121523862846480534),(1652,8670969634171181932686),(1653,8671005664617467854987),(1655,15772123323),(1656,981870491076845706),(1657,1013430877135913114),(1661,12282314921),(1663,1612416770911297606),(1665,1121529912375025817),(1666,777458383419313630123598946344),(1667,129757473366204),(1668,129758144512187),(1669,842273747646120104),(1671,136902151209129),(1672,136349642924089),(1673,1085484071852146845),(1676,12953518113),(1677,8670969634171383144587),(1678,127008761233591),(1679,132505984000189),(1681,12618117945200270843926),(1682,103916399657128),(1687,999919527893614667),(1689,127005942538418),(1690,1824007880823758854),(1691,8228072115124017766550),(1692,132506722246863),(1693,120409073991835),(1694,15436726343),(1696,123708011520153),(1698,102816485359770),(1699,11437499272096421175318),(1703,103366643785875),(1704,12953559208),(1705,136905507012792),(1706,8486484121854260568154),(1707,8265145761001031032979),(1709,1053944578930172039),(1711,85768014356507),(1714,132506722099345),(1715,1108019114164052149),(1716,94911671576630870917136428),(1717,9150675055379517538457),(1721,136901614207129),(1722,13577312602188029632529),(1723,16175161552),(1724,130307631538349),(1725,9187564038826791084185),(1727,129207784661131),(1728,74355800923858063028699251),(1729,846779546430816403),(1730,1085491219483173064),(1731,16175079629),(1732,15771771019),(1734,1914089222441812010),(1735,13892927627),(1736,8670969634721743102099),(1737,8523413698178970861711),(1740,134156191015117),(1741,1121530463808970936),(1743,129206509478058),(1744,1085491219483164841),(1746,133057081778349),(1748,1035951624051876045),(1751,16174653597),(1752,123155772473377),(1754,279803768429039432424491483185),(1756,986391133134340230),(1758,8302034753247350784207),(1759,1558308699096301594),(1760,112443752355270242096021554),(1761,162181455118376),(1763,14765433011),(1764,1013430877135978650),(1768,132506923532405),(1769,1013431976714248337),(1770,136905506914492),(1772,132503634911401),(1773,13872496542763753201720),(1778,1121529913650503862),(1781,74357904082392436937375878),(1783,15839207605),(1784,122607896027305),(1786,12322934004627232382990),(1787,130307832889383),(1789,1121528264315543731),(1791,74357866981713966171349158),(1794,9076888057641853968553),(1798,65288746582760457151651976),(1800,1004403884255551623),(1801,1163303),(1802,319503),(1803,936862535503691847),(1804,1058448727910523015),(1808,75264709168096400438132888),(1810,12550774926),(1812,9187586568370605424812),(1813,9187586567820849610924),(1814,12685107368),(1815,833266547921584281),(1816,67404514350052444946505878),(1817,132505111437481),(1819,2040049),(1822,1121498023584923801),(1823,16174645368),(1824,119857237680263),(1829,9187564038827596390553),(1831,13758734493),(1833,1121529913650028701),(1834,65288783476248604570755222),(1835,67404551261561588951695506),(1836,1085481323140030609),(1838,98967321952395),(1840,14966014030),(1843,13872496536165609381943),(1845,75264524606075670369763481),(1846,103916399558813),(1850,13651108582384392953911),(1853,73753441132048326315155638),(1854,73753441132048326315131060),(1855,1099011915513651410),(1858,990912328102002771),(1861,74962330125726604397609141),(1865,1094506666551378101),(1869,136349643186265),(1876,1103514962096447634),(1879,16644243545),(1880,9150566911255912357917),(1881,14967070816),(1883,5030631860934739883213973156462736),(1888,932356183070220359),(1890,129205167120553),(1891,842273747645841542),(1892,13208620921142909927527),(1893,1058472371169124491),(1897,119857236893723),(1899,55616380669045303061651592),(1902,810742501195522185),(1903,100617394946215),(1904,105563586043937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7437087150265 0x30d4298808f1da6 0x3ac1c081cd0bce 0xe458280a5100e) (w 0x1b4180831505e2 0x94516805d004e 0x5c19c8911084a 0x1b41808c7b012a)) (q (w 0x25600b803f004e 0x5c036830118f5 0x17440340a5804e 0x3b4c10f88e881d7) (w 0x33040628611032e 0x178c58285310cd2 0x3ac1c08d390bce 0x151c04a80a50672))) (q (q (w 0xc541788039145a 0x94013806d0602 0x25600b803f1a82 0x19fc66081a30c81) (w 0xc0401c83810bc6 0xfc012802700da 0x201c00b809500ba 0xfe480802780ba)) (q (w 0x5c01f8027079d 0x1f0400b80390f7e 0x5e00b806d0602 0x1f42013c7750fa1) (w 0x874584403f966e 0x1b654b805d8f86 0x3c204ac4f104c5 0x1d2c0af890f02ba)))) (q (q (q (w 0x243c123815e814b 0x71c08640eb8e96 0x326445a8dd281e3 0x4b67128e3081eb) (w 0x4ce0ca8e2d1815 0x5aa09dc0191965 0xc440ca4143861a 0x5260b28c4f198a)) (q (w 0x6ca0b5c0810a21 0x300c00440238046 0x7ce00b8784838b 0x1e7a101c0170a65) (w 0x6520b4c78b02d2 0x28bc3fa421d8382 0x8a414a8d048487 0xae46f841bd837a))) (q (q (w 0xa5e2a28cc884c7 0x124448c896b0b65 0x18f43e842ab802e 0xc3631a87d085bb) (w 0x1f42118c2310fa1 0x8dc3e84235846a 0xc4631187d0846f 0x1f42197c6290fa1)) (q (w 0x18243e8436d8c4e 0xee630687d086df 0x1f421e7c6110fa1 0x21dc3e843e18a8a) (w 0xfe62f4854a87d7 0x1f42220c6030fa1 0x5c196445d8c0a 0x9162f48244865b))))) (q (q (q (q (w 0x1f4222fc0170a3d 0x18943e8446d8c3e 0x11f600b864c88f7 0x192a243c0170c9d) (w 0x10b43e84489802e 0x10e62f48438885b 0x1f4221ec5e90879 0x181c3e844338866)) (q (w 0x124e00b85da8923 0x176224ac0170bad 0x5c28e4499802e 0x12c600b8518894b) (w 0x1902259c63b0fa1 0x17e43e844bb8bd2 0x8ee11d87d0898b 0x1f4226bc6210fa1))) (q (q (w 0x8f43e8423f847e 0xca600b8328847b 0x1f4226dc0170bb9 0x17a44be44ed919e) (w 0x13ee2f4854889e7 0x1f42280c0170b65 0x5c3aa45058d7e 0x147650787d08a33)) (q (w 0x1f4228fc0171315 0x5c4e94521942e 0x141e28387d08a47 0x17aa292c5e914c5) (w 0x5c4264527802e 0x14ae00b867a8a53 0x1dfa297c0170f01 0x5c3c14531802e)))) (q (q (q (w 0x14ee3b387d08a67 0x2aba29eca1d0fa1 0x17a454c45458bd2 0x152e2fe87d08a93) (w 0x1f422aec72f0fa1 0x2cb43e8456595b6 0x15fe00b8aec8aef 0x1f422c5c5e914d9)) (q (w 0x17a45a945a5970e 0xb8e17187d08b5b 0x21422d9c5e9156d 0x17a45da45cd802e) (w 0x175e00b8bd68ba7 0x1f422ecc01710ad 0x5c4dc45db9756 0x177e5a787d08bbb))) (q (q (w 0x1f8a2f5c8eb0fa1 0x5c34e45f3802e 0x17e643587d08bef 0x1f422fdc5e91691) (w 0x2c043e845fd9aa6 0x180e57b87d08bff 0x35aa302cd670fa1 0x5c3bd46078bd2)) (q (w 0x18366ea87d08c13 0x1f42307c8d90fa1 0x37943e84611940a 0x185e00b89e08c27) (w 0x137a30dc01713c5 0x5c4f244df802e 0x18862f48ad68c3f 0x1f42311ce7b0fa1)))))) (q (q (q (q (q (w 0x182c3e846259cfa 0x189e00b89e68c17 0x2802314ce930fa1 0x17a453d462b802e) (w 0x18ce73f87d08c63 0x3a2a31ac5e91bfd 0x17a46d2463b8bd2 0x19065e087d08c7b)) (q (w 0x216a325ca150fa1 0x17a4702464d802e 0x96e00b825a8c9f 0x1daa1d6c3ad0fa1) (w 0x17a461546518bd2 0x157e2f4855e8ca7 0x1f4232ac5e912ed 0x5c4a5411f823e))) (q (q (w 0x196643887d08caf 0x239a047c08f0fa1 0x219c3e84665802e 0x19ee72987d08cd7) (w 0x13f2341c0171275 0x17a403f44fd802e 0x10d600b843480ff 0x2ab2343c99f0fa1)) (q (w 0x5c12446898bd2 0x6e00d87d08493 0x1f4233bc6770fa1 0x23f43e8402f805e) (w 0x1a6658887d08d1b 0x2f1234ec5e917e5 0x13043e8469f8bd2 0x1a8e00b89a48983)))) (q (q (q (w 0x1f42352c0170ded 0x5c46646a9963e 0x1a4600b86908d5f 0x1f42358c01714b1) (w 0x5c2ce46858d0a 0x1ade4ff87d08b3b 0x1f422cdc0170b35 0x17a43ea425984b2)) (q (w 0x121600b84848d7f 0x2f9228dc0170a35 0x17a43bc46d58bd2 0x1b4600b86d08db7) (w 0x1f4236eca3b0fa1 0x5c64646df9032 0x10ee2f4843a8dc3 0x2ffa379c9c10fa1))) (q (q (w 0x17a445046f7802e 0x1bee2f48a908df3 0xe8222bc5e908ad 0x2eca1d0c0170bd2) (w 0x5c2f046fd8bd2 0x1bb637687d08bc3 0x2bfa2c6c58d0fa1 0x17a45f447018bd2)) (q (w 0xef61de87d08e0b 0x86202fc05f0fa1 0x246c3e84219802e 0x1c3e71587d08e1b) (w 0x1f42148c2910fa1 0x2d8c3e842ad855a 0x94e00b82528e2f 0x2a6a031c01700c5))))) (q (q (q (q (w 0x5c48c4719802e 0x1c7600b89fc8e37 0x222069c0d30fa1 0x1c1c3e840898bd2) (w 0x1ae03587d08e0f 0x1f4206dc0db0fa1 0x9fc3e840d981b2 0x3ee07d87d084ff)) (q (w 0x4062f480170201 0x1f420a9c5e902a5 0x3043e840d181a2 0x63600b818c8183) (w 0x2212391c5e91d51 0x77c3e847258bd2 0x9ae13587d083bf 0x2ba0b3c01702cd))) (q (q (w 0x37ac3e840af802e 0x5e00b84428e4f 0x2bca04dc09b0fa1 0x2d943e844438bd2) (w 0x119e23387d08bd3 0x1f4215fc2bf0fa1 0x340c3e840d581aa 0xad615a87d08e57)) (q (w 0x14da14bc2970fa1 0x213c3f4472f804a 0x13a60b884e88e7b 0x14c23a3ceb11039) (w 0xa6c129475191ea 0x1b9c3678d468eab 0x19cc2e38cac8eb3 0x15046c6475f8cea)))) (q (q (q (w 0x1ffc40087618a66 0x166c6aa85988ecf 0x124a2ccc53312de 0x166e3e787c910a6) (w 0x36d23b5c5711975 0x45421a477187f6 0x1de616083328eeb 0x1ca23bdcb050d61)) (q (w 0x1c44297477f8a4e 0x1b9a3c1cb4d0f03 0x87c1dc47858a4e 0x1e4e1f086de8f1f) (w 0x1cba3cac42506dd 0x19e45b9879797d6 0x1f0a33cc50d02f6 0x189a3ccc2f109be))) (q (q (w 0x3cc084479d821e 0x1e965ef87c081e7 0x17dc05787470f79 0x7660ec8d8e8e8f) (w 0xca23d6c18f1639 0x122614e8489107e 0x1e0a3d7cc4f1965 0x32ac76b847701ae)) (q (w 0xd40ae8def0bd2 0x8dc01747b7862e 0x199c27e84250852 0x1f1c26787b70b76) (w 0x29a401a8caf09d6 0x13e4602815d1966 0xdac0b583e8846f 0x5ac10744fd9526))))))) (q (q (q (q (q (q (w 0x1edc0d485e68f6f 0x13f449b8e0d0046 0x17241d38195195e 0x123c27580070b76) (w 0x13e401a80c709ee 0x5743898a691cb2 0x8e11b8c051966 0x65211bc0670145)) (q (w 0xd401182371c66 0x32cc6028a69091e 0x263a011c4f702ba 0x29c401142379172) (w 0xd45ee402382ba 0x30e227ec48f068e 0xbc64e8cb50b22 0x843e08481006e))) (q (q (w 0x8dc3e380d71796 0x32c228845909ca 0x1ec40b084fd0686 0xefc0388e3f0f92) (w 0x1d2c6d8865b014e 0x57400280070046 0xc3c76e4023899e 0x116c45c8331021a)) (q (w 0xd4023402f88aa 0xbc247834709fa 0x36c41df87c902c2 0xbe3a580a702ba) (w 0xbc023c3151091 0xd463180a080e3 0x5746598c05091e 0x13dc27c83470046)))) (q (q (q (w 0x1a32011c071005e 0x1204340402f8b02 0x1c61b58bd8806b 0x11e27a80471809) (w 0x3e401b40cb82be 0x1f0408a80dd16d6 0x1e7c3e387b10042 0x1efc02384cf09c2)) (q (w 0x1f2201bc0cb0072 0x11c01b80cb82c2 0x243c0ae88b6806f 0xdd4449814c808f) (w 0x243c01b815d058a 0x104c6d8852d008e 0x94278890f116a 0x221a023c0371b62))) (q (q (w 0x11e0238037004a 0xcdc45b8b3919b9 0x574023874b01f3 0x18543c74047806e) (w 0x5361338546822b 0xd4a0b0c3f10b99 0x112435d82c58852 0x27c030800886a7)) (q (w 0x327c0ca40618e86 0x7345de827286eb 0x1a6c4bd86a30642 0x8a429888ab0a5e) (w 0xefe0ed83f884e7 0x104e10782091b26 0xae4228c1ad032a 0x116e26a852288b3))))) (q (q (q (q (w 0x1782278c29d0651 0xdfc1e644fd8852 0x12561f884948a47 0x1a2a2c8cbd301c5) (w 0x1d0e14e86bb8902 0x223c7c6391629 0x33923ddccb300f6 0x2f4c00447bd816e)) (q (w 0x102c21e85068fa3 0x2e541f6839b1332 0x14bc38884750692 0x2dc06b842519d6) (w 0x135c21b443d984e 0xfa41cd86610876 0x1e3c201407b80f6 0x11dc1a4807b081e))) (q (q (w 0x14bc388847108ea 0x108a03dc639084a 0x183a074c34501d2 0xfb405b80e90872) (w 0x11c423a84770692 0x1ec3de852f0e22 0x38c3e98639057a 0x39c21280d70f92)) (q (w 0x10f203dc0b7184e 0x11c203dc07b0f7a 0x301c3e840e98f02 0x1ee05b807b0847) (w 0x3a2211c0b70845 0x27b43e487d30902 0x2e5c21b84530846 0x35c33e850d0a1e)))) (q (q (q (w 0x31fa074c0b7084a 0x16429783ef0e22 0x108c6138ce5122e 0x109405b80e900f6) (w 0x15bc26d407b81ae 0x1ec05b826081d3 0x2de659806c80f7 0x9863f780af0ff1)) (q (w 0x23ba068c30d01a1 0x244c0ca43ef85ba 0xcf606e833c8847 0x266c19c8c7b0329) (w 0x83415981e6886f 0x10ee30a836e8567 0x11aa21ec301066d 0x1c5410f8471084a))) (q (q (w 0x11ae06e81f30a32 0xdac23589150fb5 0x115456383470f4e 0x17f432e829308ee) (w 0x1dbc1e2846d061a 0x156c660436b8c1a 0xdac2c083470a76 0x18343b783c5061a)) (q (w 0x1f2c259856a86d7 0x65c1a485510ade 0xcf41ae8d230c9a 0x9b43cf8b05053e) (w 0x7cc38a852b0dae 0xfc46bb8852867b 0xcaa1aec48108be 0x1aba1e2c7c3153e)))))) (q (q (q (q (q (w 0x342235c79f160a 0x1f4c29dc477099e 0x214c05785cd0bee 0x276c3e445518f92) (w 0x1efc4ac833d0c1b 0x1834757465d8072 0x1836321865d0902 0x154442989c508d5)) (q (w 0x18343e986790f92 0x1ca43e3878b062a 0x18363e780390a4e 0xcf63218eaf0679) (w 0xc0468787791819 0x640b743018f82 0x19767368c0c82df 0x38b43168e3f1889))) (q (q (w 0x78c0c981910c86 0x12e456a46af8d66 0x10942ff44b98d5e 0x1afa357c4350d06) (w 0x133c56a47518ea2 0x9ea357c10f0d5e 0x12223b7c4f105e2 0x15bc1788a691ba2)) (q (w 0x16ec2f1827b0e9e 0x1de639c852e8913 0x18146178bb70329 0x18161f084b303c6) (w 0x29723c7c02504cd 0x25429a44e589ca 0x16942ae47a78a1a 0x35fc6dc84fe8abb)))) (q (q (q (w 0x330c63247bd8356 0x13cc21c866f19be 0x142c27083690992 0x8f40044439800a) (w 0x199c29a4027804e 0x47c09547d1804a 0x1540258150823f 0x5461818d828097)) (q (w 0x14643c186151575 0x265c2ce47d58bc2 0x123c2f247d78b2a 0x18be31783468fb3) (w 0x4a62648b9b0251 0x1402122cdc70489 0xde2678e9b006e 0x1aa23edc18f12c5))) (q (q (w 0x57462945838b06 0x1f7e0b487c28d53 0x1aa43f0c0251809 0x5ac3dd80868d53) (w 0x94648820f18d6 0x724086810b0156 0x19f462984ed0cc6 0x1aa4165815d031e)) (q (w 0x20420180a08157 0x5742888cc50066 0x1aa40558497093a 0xb2c64f85fc8143) (w 0x5ac05085508157 0x144405583df13d2 0x2a7c37b40ab804a 0x1c4469e84728217))))) (q (q (q (q (w 0x1684104410d8a5e 0x184c3258e210cde 0xe433e846d0c82 0x2ac012865b058e) (w 0x32c4710887a8393 0x196c0e480d308da 0x94055867d058e 0x190464385fc8393)) (q (w 0x27a41ed8510858f 0x1c4251845514ba 0x19f40698cb10ad6 0x9416381c1038e) (w 0x169400d40718156 0x1c42a3401b8cfa 0x1c633e80d30036 0x6c0388cbf1345))) (q (q (w 0x8220e0c67d01a6 0x268c2d081c10c96 0x1c459980fb0036 0x34c05580251962) (w 0xca40e740fb8cfa 0x28c29386e70e52 0xbc418d814f0296 0x31442d086710cde)) (q (w 0xde42fe8293184a 0x3ec251837106ee 0x32c400d80711666 0x19f4069846d08ee) (w 0x2ac050818f0322 0x157200dc1c9004a 0x2cac2e240718cfa 0x220406d854706ee)))) (q (q (q (w 0xef436f85fd0c1e 0xdb431940a188da 0x22c046832c8147 0x1c241c3801707a6) (w 0x22e29586ef0a66 0x19da046c1d70cc9 0x1f6c2a380d1096a 0x1c3a055c4770f8e)) (q (w 0x11dc055872b0cfa 0x34e3bc85548157 0x193a06dc481030d 0x644287867d08b2) (w 0x52e05787d281f7 0x3acc2858db1015d 0xfd43c5414f8fa6 0x12ac7308eb3029e))) (q (q (w 0x61e2558e60829f 0x7067258a3107fd 0x1a5c01c82130f85 0x71e11482250f7e) (w 0x269c22885950db5 0x7ac0ea8039057a 0x71c13c82d90f7e 0x2440058029001a)) (q (w 0x4d409b86950126 0x143c33e81110226 0x1f0426780d11462 0x7b416f400b8d9a) (w 0x360e3869705b6 0x6543e7863d0f85 0x340da821b042e 0x1f0c4bd86c8801b)))))))) (q (q (q (q (q (q (q (w 0x3404985d70272 0x344518800b05f2 0x1782005c7c1099e 0x44411582f90c3a) (w 0x1d403b8695084e 0x291436387650016 0x1ec426c87c10f16 0x11fc23c84cf01a2)) (q (w 0x36c422f84a508ee 0x53c3218eb30a16 0x1b5c35386ef030e 0x2db2005c52b0d42) (w 0x70424f8ac7118e 0x143c00583f10f22 0x2e3bf814f1d66 0x1e7c1fa84830b99))) (q (q (w 0x36c428787c50f92 0x117a006c50b0016 0x343c540298906 0x143c71b8772801b) (w 0x1de0be8ac880eb 0x14542248365002d 0x13ac18b81588123 0x4d61178d808127)) (q (w 0x18dc03b800b0cfd 0x17641388474826f 0x53e17882d88273 0x5661048cc70661) (w 0x9420c3c7590d49 0x5d43cb82650936 0x7062868648836b 0x45629481150a31)))) (q (q (q (w 0x268204ec0250139 0x143c67441c7804a 0x73e0128aa68393 0x113202fc30d00bd) (w 0xc3438741d58cb6 0x85e0c8889a8427 0x1c9a10dc50d1b79 0x356c5ce42258966)) (q (w 0x8be012855e8457 0x9fa128cb410a8d 0xc3404d426585ba 0x9e16e80268137) (w 0x16ca076c50f01d9 0x2f320d8c63f0362 0x1a3c5ca856312f2 0x143c1cd80030106))) (q (q (w 0x1b843e94271968e 0x3644004427f952e 0x3b22163c2710a1e 0x18e433181350ade) (w 0xb2e15e8c6e826b 0x148415889fb172d 0x26bc52242b18aca 0xb7e06f8469001e)) (q (w 0x14640f985ed028d 0x51e14f80dd0e36 0xa7423e85ed04e9 0xbe65e189f484eb) (w 0x17218dc1ad175d 0x3abc34043318fbe 0xc6658c4686cb 0x1e3a1b8c085004a))))) (q (q (q (q (w 0x1f1a1bcc0050362 0x13d43e187c11096 0x14ac350821f1036 0xa4c1578330870f) (w 0x65401c83870512 0xc61081db00fa 0x740d585b3010a 0xcc21c3c371000a)) (q (w 0x6440d382930572 0x6ac03e8039070e 0x16f41b88005003a 0xdc41bc808509f6) (w 0x69e0128505003a 0x3ada198c0250a09 0x6540a082b9038e 0x138465c80310c62))) (q (q (w 0x21403e84391862 0x6ac2d984fb0c72 0x740d881a7004a 0x26aa018c331000a) (w 0xc45fb82890e46 0xcc400e81ab034e 0x10643e94031800a 0x138c3ae87df0f3e)) (q (w 0x1f1469e83d286e3 0x32e4382837f06f3 0x140f9870b06e2 0x18e401881a70f86) (w 0x740d881ab0b66 0x1f40428331000a 0x238c01c802500e6 0xc60d5820f0356)))) (q (q (q (w 0x1c720d3c4e114c1 0x18543ca41b185e2 0x2cea198c847173e 0x11416d43718716) (w 0x744163404585b2 0x19c18c815a858f 0x5b406784f705b7 0x30e21c3c15d1dc2)) (q (w 0x10540678b3301e2 0x144c65980331dc2 0xd1a067c15d02da 0x1054067848f1c66) (w 0x32cc0b68ee10066 0xb62019c51302ba 0x1a6c3508d470642 0x33e114852f0a56))) (q (q (w 0x1762078c4cf0869 0x2d40f9416d832e 0x7941cf40b5869e 0xe6e267867483cb) (w 0xe7e1f889c30ee5 0xa4c23b856f1405 0x924524820310ea 0xd9c0df42038a4e)) (q (w 0xcac1968895049e 0x1e7a0dfc6e70e52 0x95c5ea424f8556 0x25ec44184f084af) (w 0xc5c534875e8557 0x19f461b828e86cf 0xa8412a8328851f 0xa7c32642558c3a)))))) (q (q (q (q (q (w 0x15bc6b287ce8543 0x6521e9c64d0d02 0x189a16dc0c705b6 0x170428e43db9da6) (w 0x1056240850087ff 0x173421cc9cb0c99 0xe0415b8cd28893 0xbc427842b796d2)) (q (w 0x1cc430a86ef0ce6 0x17621c0c45f108a 0x231a008c0110026 0x4e068868d0b02) (w 0x4fa068cb051a8d 0x19f4140413f804a 0x1f2401b84188503 0xde01c87d30f86))) (q (q (w 0x1f4c5828147148d 0x4fc01b81f30e2a 0x51c5a68812806f 0x301401c87bf01ba) (w 0x7cc38a813f006e 0x3761ca8500806f 0x1f0c1f8822d0ee5 0x149c3e482d10fa6)) (q (w 0xdc09f80390a1e 0x1f4c0a387be806f 0xde09f8037028f 0xdc6028039028d) (w 0xbd41954037827e 0x8b626a8500828f 0x1f0c09f82a901b9 0x30143e480390fa6)))) (q (q (q (w 0xa7c3df432b8072 0x109408a87be872b 0x4fc33e8b0508e2 0xdc1ca81f30e2a) (w 0x65201bc7d30656 0x9401b4115855a 0xcae19e87c6806f 0x9d423843958f7e)) (q (w 0x9d641e869b0e22 0xac201bc0370f3d 0x106601b82b18cfa 0x1c1a226c4d70ead) (w 0x2b4465884b506ee 0x19f40ca85650a42 0xdf21bbc50b006e 0xf8c4ad44519dbe))) (q (q (w 0xe7c2e644559892 0x1f2422cc037027e 0x9428844738a16 0xd4a239c47308eb) (w 0x173438a8a4d06c6 0x1f241a9c1f30a02 0x15341e58ce10a1a 0x1f1a1b1c473027e)) (q (w 0x11f63e587c50afe 0x339a241c13f06c6 0x1d42e6449b99fe 0x1f2401b813f00eb) (w 0x1bc2241c4830a16 0x2b7c10f81ef19c6 0x93412a891d09fa 0x1ec41a686c70eca))))) (q (q (q (q (w 0x134426984d5149a 0x1c543738951099e 0x14c428080d7160a 0x4fc3c181f30a4e) (w 0x10a43e580370c86 0x143467087c90f86 0x1402126c3630906 0xdc09f83bd099e)) (q (w 0xdc215837684ab 0x11d428587c904aa 0x1dec3e2434d849a 0x1eca1b1c13f0f96) (w 0x2d6c38b82f10eaa 0x4fc28084cf09aa 0x11cc1b14377806e 0x10641bb434d869a))) (q (q (w 0x338412a81950f92 0x143c00d850d0f92 0xd343e18037049a 0x1e0c670424d8fc2) (w 0x113c12c833284ab 0x1a1416085810946 0x144412a80370d32 0x96609f8039160a)) (q (w 0xc4c267850106d5 0xe40108613077a 0x95400d8259032a 0x93401c8b050a22) (w 0x116212cc13f006e 0x9663e482590a1e 0x432160c2550a21 0x2c1409f82c10a1e)))) (q (q (q (w 0xef408a43138072 0x4fc3e48501099e 0x96401b83130036 0x29243e74115849a) (w 0x4fc32d8e610f92 0x45412684ab006e 0x10b41dc4115804a 0xdc0a180ca827f)) (q (w 0xde08a815d049a 0xda065c0390fb5 0x2a5a01bc79f004a 0x1dcc224829318de) (w 0x232c3e987c905a2 0x34741df88ba822b 0x95c107819507ca 0x50e01b81ad13ae))) (q (q (w 0x143c3e483530f8d 0x232c2a681150796 0x93633e83b2822b 0x2d0c58785bf1c79) (w 0xe142564257806e 0xb2e165803684b3 0x351c0dec31f0379 0x12e46928cee8627)) (q (w 0x1dcc10183130f82 0x19f42ca82570f9e 0x1b5c29888ab0f92 0x2d0c3e285110a56) (w 0x24b40ca4257806e 0x8a433087c10c5a 0x9dc13c8293043e 0x2a7c45e8c1b032e))))))) (q (q (q (q (q (q (w 0x1dcc2818203099e 0x95c1fc824d0f9e 0x1f243e1867d1686 0x14ac36b85270e52) (w 0x45416587bf0f8a 0x17dc23b82df006e 0xb2c3df839f08be 0x1ca43e481150f8a)) (q (w 0x80e0f9870b0a4e 0x34cc1be80e50e45 0xaf40d6814315c6 0x2047094143806e) (w 0x1984149805d0f4a 0x1f045ed8615141a 0x1b5c29889510cfa 0xa02126cce10a56))) (q (q (w 0x75c38042578d5e 0x1efc1268257032a 0xd4c23b8b430286 0x1f2410183cb19c2) (w 0x45608a854d006e 0x654649805b07f1 0x3ec0a9869d1836 0x16e01b867d035a)) (q (w 0x19cc00082f10089 0x185459784eb0d86 0x14a40dd80df01c2 0x399c13a822917be) (w 0x1f0402d87bf152e 0x1f0c3e4816f0902 0x32cc3a5854d0fa6 0x22ac29387690a5e)))) (q (q (q (w 0x45429586d70a62 0x25546c9405b8a22 0x7340cb86610422 0x351c06782790526) (w 0x1b5c29889510cfa 0x150a07dc2290a56 0xf3439a8a450706 0x11a406f800f0bea)) (q (w 0x153423b80fb08ca 0x14c44a881f30e16 0xeac054400f8452 0xd441a58627008a) (w 0x1b442388321158e 0x1c5401b8d4701f6 0x1b5c29888ab03e6 0x3952054c2290a56))) (q (q (w 0x3a433140fb8586 0x1f3c3d28293064a 0xe1c20985cb032e 0x19f45a180fb032a) (w 0x149c3a6815d006e 0xe7c3e1852b0dae 0x13a4178879c81d3 0x2620a1c06902b6)) (q (w 0x50c06380ff18c6 0x35c0748ac700d2 0x3c25884cf0152 0xb2c1cf87c10f7e) (w 0x16c3e187c902de 0x57401b87c50a22 0x149c3948cb30e96 0x15bc2b3400f822a))))) (q (q (q (q (w 0x2a5c7338e7517be 0x19f43e9831b0f7e 0x1f2428787c71966 0x16e3e1816f0f82) (w 0x18d461380cd0095 0x6b448b8bd51b02 0x12e01b867d057a 0x1a628b82591489)) (q (w 0x65c3d282950c39 0xb141a4833b0ada 0x1bfc2a18069149a 0x434a87330eca) (w 0x14fc3ea80e11a6a 0x2f6c11481170232 0x12c3df82731cea 0x5bc3e0805b0c86))) (q (q (w 0x1f1c21487c30f92 0x3c1e5850f0102 0x1c5439089510dae 0x7cc298852b0ed2) (w 0x1d2c2a6867d0a4e 0x3602007c1151966 0x12e01b867d15ca 0x25d202dc6551509)) (q (w 0x652034c93907c6 0x46c0a8409994c2 0x83437285a28153 0x143c20787b70e26) (w 0x67c02540e98102 0x98c0ca404b832a 0x3fe6bf80371926 0xec2618e1905fd)))) (q (q (q (w 0xdc6178c490f7a 0x31cc07f41159afe 0x19842c2862e81ff 0x2b1c0ca82c3067e) (w 0x45e01b867d1af6 0x3c27d80ff0a21 0x2a5c24084488233 0x46608c87c90fa6)) (q (w 0x4642888a81022d 0x46600784fb18e6 0x11e423f870b075d 0x1dcc52481f30bee) (w 0x39843e487cf1a7a 0x4642ca85110956 0xf5c2f24119801e 0x13ec08c85bb1122))) (q (q (w 0xae43274143801e 0xe5a0a8c0370cfa 0x1154025415b83b6 0x12e58980371926) (w 0x1f4c54b868b0f9d 0x12c46481bb8f86 0x13ec08c814302b6 0x26b471e4143801e)) (q (w 0x8a42f086150cc2 0x10a4025867d0f7e 0x3c27d811902b6 0x27545634203806e) (w 0x13ec08c87c10406 0x1f1c0a18037001e 0x11543e481190a1e 0x46600784fb0232)))))) (q (q (q (q (q (w 0x1f340ca816d051d 0xd3c3e982d701ae 0x39840f9871502a2 0x46428884ab0f96) (w 0x33fc5f14143801e 0xdc15e867d0cc6 0x35c24d828e82db 0x1ce40b68477021a)) (q (w 0x294457142038a5e 0x93601b847708c6 0x6543e58d3d0405 0x50e00781510286) (w 0xd3c28489cb0aad 0x9660078c2c8407 0x3c3e542738286 0x1cc2b7897284eb))) (q (q (w 0x80e1a782030aae 0x9342b78aeb0b99 0x20042a085d91976 0x36040cb82750406) (w 0x50c0c98273057a 0x7cc38580370cfa 0x14bc39c853112a2 0x34da0a1c7c90232)) (q (w 0x133c16080d71036 0x54446482738a02 0xa060a1850f006e 0x11dc0b6891d0499) (w 0x14bc39c853112a2 0x654140827302db 0x5440a1850f0f96 0x9360078119006e)))) (q (q (q (w 0x150465d8b0d0bdd 0x14c44a884290f9a 0x36040cb852f0e72 0x19f40c98037057a) (w 0x15bc24b87448503 0x20340048cbb026a 0xaf46c081970502 0x464297873904b2)) (q (w 0x64c287867d02a6 0xdc0a1824d03b2 0x2209ac7c904ea 0x12043e9828516c2) (w 0x394073810d0a22 0x105c01b803b01ae 0x7fc1ef85e4821b 0x50e0eb8c0b041a))) (q (q (w 0x392c571879b0011 0x39423b84810fa6 0x35c16080370076 0x4345e9850f0076) (w 0x1f240868143006e 0x83a086c00f026a 0x12043e98e4b0366 0x434007803708ee)) (q (w 0x3a12028c0510006 0x144280846f099e 0x7cc38a805500b2 0x198a028c511001e) (w 0x65416180cd01e6 0x11dc24087d31c96 0x43400380ef0cfa 0x144250800d0006))))) (q (q (q (q (w 0x83202ac511006e 0x109426580cd80a6 0x154280846f099e 0x144250800d0242) (w 0x144400781f30e2a 0x1f4c7258b2680a3 0x3c01b84770902 0x46402881e7021a)) (q (w 0xfc421f8b2680ab 0x79c02a80ef8b9a 0x464007810d00a2 0x392c0d98b9c80a3) (w 0x3c08c84771192 0x1560868003006e 0x1542e68ec10f69 0x1c54041820d00b2))) (q (q (w 0x156028850f03e6 0x33843e08bdb0f7d 0x65416186610c2a 0x14c44a880370cfa) (w 0xdc23b88c91c96 0x4340778051021a 0x46402a81e7001e 0xfc41cd85f680a3)) (q (w 0x2c9c0fd81f70bca 0x4340078051031e 0x12e40ca40518f92 0x12043e98e4b00ab) (w 0x166288803708ee 0x4343e98a970891 0x3bc4f4805481df 0x14402c85cd07e2)))) (q (q (q (w 0x14408687ad0a22 0x95c7354055801e 0x11dc2408ce10fa6 0xac71f4059806e) (w 0x1f0c3df810504de 0x1641608501099e 0x4343d680550a1e 0x3c298895100a2)) (q (w 0x1762015c7c90232 0x1f3469e85091c2a 0x1c2c3e287cb0ee6 0x3c08c802b03e6) (w 0x1f2c0b688c880a3 0x4640a8800f032a 0xdc0a8819504e6 0x34a02ac0510a1e))) (q (q (w 0x36042b78197123a 0x11dc46482bd1706 0x4643e580370cfa 0x16602a8193001e) (w 0x10a42a086150bb9 0x133c409882b15f2 0x21740dc876a81a7 0x1f3426883fb006a)) (q (w 0x14bc39c8ce10f9e 0x3be28085cd0762 0xe2430a821f0201 0x34c079c2bd19a2) (w 0xb0428080d701de 0x1f2c02a81e900b2 0xac028850f006e 0x338202ac00f0232))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c15e845104ae 0x35c12a84770902 0x395a01dc0370076 0x18541848101043e) (w 0x1f4c15e8ae3125e 0xdc33e84770902 0xd4c40540598a1e 0x3bc07987d281a7)) (q (w 0x16416080d701a6 0x143c02a803b03d2 0xac01b80510796 0x360201dc119001e) (w 0xaf4145865f04ba 0xee01d87c880ab 0x1efc48e8e750f81 0x254402887cb19c2))) (q (q (w 0xec08c800f0a62 0x2340ca40598f92 0x185433089ad0526 0x1f4c21482570bba) (w 0x120467087c3123a 0x149c373867d08ee 0x14408c87cb00b2 0x1dc41964059801e)) (q (w 0x414268822304de 0x33843e187bf0f9e 0x16416085010b9a 0x149c37380510a1e) (w 0x3c015853112a2 0xae3e4803b0232 0x1f3c0a8883118ad 0x3fc08a8c93069e)))) (q (q (q (w 0x144465987c51afe 0x3c27d80370f96 0x56c025403b8056 0xee00784fb0076) (w 0x1f3c41980550fa5 0x65c01b867d199a 0x3c3e5834f0bb2 0x154c2b780190f9a)) (q (w 0x32cc3e28541069e 0xac3e6800f0f96 0x1c0f3404b8076 0x8342078ac100c2) (w 0x2b8c3e94007806e 0x14601b84770902 0xd409680070f9d 0xe2414687d30526))) (q (q (w 0x1854028878301ae 0x5ac2ee821f1256 0x32cc21484a90a82 0x143c3e387cb0e96) (w 0x1ce401d87cd0096 0x14c4297870b12a2 0x3c01b867d03e6 0xee3e4802b02ba)) (q (w 0x2a0408b85bb1251 0x144427d8c730066 0x1f0a025c02b001e 0x14611482d90646) (w 0x124c0288c490f81 0x169c2d785b1039a 0x1f3c51583f306fe 0x1efc27d87c50096))))) (q (q (q (q (w 0x1c2c293874d0076 0x1f2c29888ab03e6 0x3a2025c02b001e 0x2042e88abf022e) (w 0x1f4c54b803480ab 0x19f407d8e2880b3 0xe4c70b4061806e 0x125c56387b50806)) (q (w 0x35c030408d88ee 0x8a45ed87d50c2a 0x1f02030c4290cfa 0x164046806108aa) (w 0x1f1c2e880550f9e 0x32cc025850f0102 0x13ec01b87cb0e96 0xac01d87bf02ba))) (q (q (w 0x14c44a881f30e2a 0x2d442f3404b801e 0x4e42fa4055841e 0x15cc1c1838b084e) (w 0x15bc02a87cf1456 0x17642a981970332 0x1c2c01d87bf069e 0x14c44a881f30e2a)) (q (w 0x1f2c2a0852f0e72 0x15602587cd001e 0x1f1c73a80190f81 0x150402a87c50a1e) (w 0xec3df87cb1966 0x2544015804b0f9a 0x943e4800f0a62 0xae3698036801f)))) (q (q (q (w 0x2ce43d784231b61 0x1a0a01dc03702ba 0x1ec42148ed309aa 0x144467087c90f82) (w 0x12e01b800f0da6 0x156005817d01f1 0xdc007804b0da6 0x3e012800f0042)) (q (w 0x6b415782310515 0x12e00780370cfa 0xdc16183111b35 0xf7c4b94061801e) (w 0xda046c9c30af6 0x30b40ca40d384c6 0x35e456e40ef81a6 0x8f407288c481e7))) (q (q (w 0x2f4c10780830012 0x3fe01b81ad001e 0x18a2080c4810c55 0x1c5c18b836d0f26) (w 0xf94485410d801e 0x65208ac67d16ce 0x65208bc1151b5e 0x3c00d8061011a)) (q (w 0x271c2ad8b9c811b 0xc44161829700e2 0xdc00781930e56 0x29a4563802e8233) (w 0x3c01b83bd1c9e 0x17942268624805f 0x2c9c3ed8c6d0a8e 0x151c3114121801e)))))) (q (q (q (q (q (w 0x3c050846d0cf6 0x324c6c48546825b 0xdc33e89b304ca 0x9c2014135801e) (w 0x17440ec809f0a8e 0x3fc09a819500ce 0x5742888bd31256 0x32cc0b5800f01d6)) (q (w 0x1e0748006804f 0x1f0c17b84d504fd 0x101c2f340678f92 0x19c3d883670afa) (w 0x1f4c240804b0376 0x1044613409f8f92 0x3b4c17b80670cae 0x1f0c28880370f62))) (q (q (w 0xae463740678f8e 0x3fe07f851081d3 0x19c07f81170375 0x1f043e38511013e) (w 0x19e3e487d30902 0x8c403d836d0771 0x3c01b867d056a 0x3fe31587ce813f)) (q (w 0x1f2c07f809f01dd 0x27e00787d30902 0x19c04f8a9701b9 0x1f4c24087c30a22) (w 0x22040ca40678f92 0x434312820d042e 0x14a43e58615193a 0x2a5c00387cf006a)))) (q (q (q (w 0x3ac659802702d6 0x1f4c240806702ba 0x1e3e4800f0a22 0xbc3d840278232) (w 0x1f3c01381950496 0x1f243e18511011a 0x1c00d87c10f8e 0x1d5c1284027801e)) (q (w 0x125c038865f0b1e 0x1cac18882c3093e 0x6c01b867d0562 0xaf40504067801e) (w 0xdc2888067032a 0x1ec2038c00f0036 0x4843e7824b025a 0x9c033819500e2))) (q (q (w 0x1f1c3e487c30a22 0x3c003801b0f82 0x2ce40b583dc800f 0x9e01b815d0076) (w 0x1f4c3d884810459 0xdc3e487c70da6 0x108a01dc007004e 0x17da033c0371752)) (q (w 0x135432d807190a6 0x19c3d887c90f8e 0x9c01d80770036 0x1e01b800f000e) (w 0x19ca013c2170f45 0x3c305836d0dbe 0x19e39f85cc8077 0xdb41f086b71951))))) (q (q (q (q (w 0x1de00784c1060a 0x6540eb83090505 0x27e08a8077011b 0x1442050c8c90a01) (w 0x1da04fc007013e 0x111203bc0070322 0x23400340ef8312 0x14544ac8788811b)) (q (w 0x1d1c050872910da 0x1edc075809f0a4e 0x1de03b808d0346 0x1c1818c010cb1) (w 0x1974007851100ee 0x1dc0038511022a 0x164c43483e8811b 0x2140d7856b14f2))) (q (q (w 0xc0c54a865906b6 0x3c302867d0322 0x2864568658813f 0x3c0ca81d7060e) (w 0x320c386409f813e 0x144403b808d013e 0x3ba03bc007001e 0x3242ad820f0102)) (q (w 0x1ec5cb865f000a 0x130439583110586 0x6c003867d0bfe 0xdc03b800f0a22) (w 0x3c00d8132811b 0x2360038077011a 0x17fc0548b970e55 0x144204fc00f006e)))) (q (q (q (w 0x65418381d70142 0x6c003808d013e 0x4aa03bc00f00ee 0x3dc1dc80bb124e) (w 0x130411a8547194a 0x151a046c00f0cfa 0x3c0ef85f900d2 0x6540eb8b2703ae)) (q (w 0x151a046c08d00d3 0x27e00781df1d8a 0x239405d86690771 0x7e400480c107d6) (w 0x78c4ad808507c6 0x249c007867d0a8e 0x2ee64180088143 0xbc426f40c98a22))) (q (q (w 0x28408f80c90bb6 0x1f0c046809f124e 0x3c33e851101d6 0x144204fc077000e) (w 0x27c00d8007011a 0x287a00dc077001e 0x3c26082350606 0x1c03b801b00d2)) (q (w 0x249c05d40698a22 0x1a6003851100d2 0x3c03480050e19 0x843e480070036) (w 0x10cc0e24007800e 0x3c1f080a31afe 0x206c09f401b800e 0x179c463836d091e))))))) (q (q (q (q (q (q (w 0x1a60c9800f0cfa 0x1de3e180eb09bd 0x2e74034855b0075 0x2c00d81930836) (w 0x1da034c007006e 0x6c034862905e2 0x77200dc04b001e 0x5841e4404b8ade)) (q (w 0x12fc219800900ca 0x8ac2ad836f0dbe 0x271c02585b1173a 0x1841618477158e) (w 0x6c14b872b0622 0x2c287867d0326 0x1c00780eb006e 0xf8461881948037))) (q (q (w 0x8f4462404b801e 0x22ec45e8009083e 0x3c0d68c9118e2 0x19629e87d880c3) (w 0x654003800f0b92 0x1cf43a187d280d3 0x1f0c07587bf00ee 0x12c030806900ef)) (q (w 0x6c00380370016 0xef42738ac68097 0x12c00780370026 0x6e003801b032a) (w 0x68c62e82251739 0x1c287800f031e 0x12c00d87c88097 0x6e00380370016)))) (q (q (q (w 0x3c030c4eb0e2d 0x3ca046c0070036 0x2340ca800709d6 0x293c0ab409f8036) (w 0x31b401b817105b6 0x19d410080b70cea 0x1c2758319025e 0x6c0468195013e)) (q (w 0x654017801a813f 0x19ba00dc09f011a 0x3a401b402f89d6 0x3c1f08578811b) (w 0x27e0d180070a1e 0x12c659808d00d9 0x27c003850f004e 0x19c3e4408d8036))) (q (q (w 0x160c5a1802708ee 0x68c0258cb3011a 0x143c01b800f0036 0x3624004401b800e) (w 0x19f415789b31c22 0x23c41bc4027806e 0x7f4149818d0dce 0x12dc11e8675131a)) (q (w 0x1cc03e800906fe 0x170c2e88d890b56 0x1f0c013819503b6 0xdc007800b01d6) (w 0x2e00d80070a1e 0x2c275871705a5 0x2e0698007001e 0x41a013c73f0295))))) (q (q (q (q (w 0x132c00e8141028a 0x2f241ba854b010e 0x1d3c61c827b03ca 0x29bc6ec85bb1aee) (w 0x2b7c0ca850f006e 0x3c00684eb0e2e 0x12041c0401d800e 0x1f0c3e987bf152e)) (q (w 0x342758cb30016 0x1c287801d0e7e 0x16ec032400d8f92 0x1dc00ec007001e) (w 0x12e3e4800b001a 0x1c007819500c2 0x18600d800b0fb6 0x3c334859f0c49))) (q (q (w 0x2cf43818a2a80cb 0x143c3e987c50f96 0xdfc00e801b0f9e 0x132c032802f0c2a) (w 0x31c0b881550866 0x3c6c48009023a 0x13ac01b800d18ba 0x12c00580610322)) (q (w 0x180a006c7c9000e 0x183c24f8ac70b82 0x1f6c6b9800f006e 0x340058007006e) (w 0x37dc101400b8036 0x1f3c15a8cd91252 0xb5c495833101ae 0xdc33e8c630902)))) (q (q (q (w 0x32cc0078547075a 0x1c2c3e587c50fa6 0x149c3b481f30e2a 0x143c005852f0e72) (w 0x1a2006c01b000e 0x35c069878b056a 0xb44358877307ea 0x1f2c7308481001a)) (q (w 0xdc00787c90fa6 0x6c003850f0956 0x109421d8528801b 0x3c33e846f152e) (w 0x760f987150a1e 0x1f4c00e84811d65 0x1c0058547001a 0x24ac72e400d8036))) (q (q (w 0x230c1ba401d80f2 0x17342848a0700e6 0x74385878b07ea 0x1f2c730800903e6) (w 0xeb430884ab0cfa 0x3c00d800b0a8e 0x3415e8e11000e 0x19da017c7c9006e)) (q (w 0xdc055846f084a 0x1c542a384ab001e 0x143c005802f03e6 0xbe006801b000e) (w 0xeb4708801d0011 0xdc00782bd0c22 0xec312401d800e 0x32cc00e800f08da)))))) (q (q (q (q (q (w 0x2c2a3800d005e 0x355c379400b8036 0x2d8460a800901ca 0xdc007867d0476) (w 0x372006c0070a1e 0x763e9801b8902 0x72017cdc3165d 0xee3e1801d952e)) (q (w 0x12e3e4800b001a 0xe7c2e684770025 0x12c00780070a1e 0x2ac03a40138f92) (w 0x1c255800f006e 0x12c005800d0026 0x4ec005400d8f92 0x15401b400b801a))) (q (q (w 0xac010800b000e 0x1414003c0250016 0x360038a568017 0x38ba007c00704cd) (w 0x6b40e58c6f0d3a 0x1c33f40138c7e 0xae1bf89a8804b 0xde1f981bf09b5)) (q (w 0xd1c1b08453177d 0x1c329827b0e9e 0x51c3a680368097 0x1c1aa40378dce) (w 0x2ca446382c680ab 0x19618d8cb280c3 0x2fc22b878716a9 0x2722033c00709c2)))) (q (q (q (w 0x9c409481850722 0x7043ef4069800e 0x1d6003815d036a 0x1dba03bc5990ecd) (w 0xbdc45440798f0a 0x1c2c8408d89aa 0x122c246838e813f 0x1c2b040a18e9a)) (q (w 0x35dc025838c8147 0x7342dd861f021e 0x272408440ab92a6 0x191c00a86b0816f) (w 0xd3c2ec85530336 0xd0c3af40bb8a82 0x1c2e384f51262 0x136c0fa82fa818f))) (q (q (w 0xa8c153831f18fa 0x1eac3d480c98ae2 0x5d422540d38552 0x1c3dc80dd8dfa) (w 0x374064873c81cb 0x1c2ca80d301ca 0x14d42d884948193 0x121c30a84770cde)) (q (w 0x1bac41e89331bb6 0x1c2b883290dd2 0x376003875c81a7 0xa42072c3f104c1) (w 0x71c51240e99b0e 0x13d4123817918d2 0x20fc24340ef800e 0xfc416340f38652))))) (q (q (q (q (w 0x3fe28d80db099e 0xbe2083c47b12b9 0x16ec0308b2914e6 0x2742084c0070732) (w 0x2862938a490142 0xfc4340832509b5 0x13d4225853908ee 0x436003857102ba)) (q (w 0x2dea08ac007147d 0x24ac0ca4117800e 0x2bec33741198ba2 0x17d430a842510f6) (w 0x1c583411d8be2 0x4862758046823f 0x1082096c0070369 0x4be00385391342))) (q (q (w 0x562099c2931a31 0x146413c8293032e 0x14ac350852f0d36 0x103c040840c826b) (w 0xc5413d413b800e 0xedc55e846e827f 0x14dc29c812f08ee 0x2041594141800e)) (q (w 0xce44cd821c8287 0x516040820f0ba2 0xcdc63d825f1cb9 0x50e19c80810286) (w 0x8dc3d04145828a 0x19fc1148401026a 0x255c00484330162 0x17dc1f8885303a2)))) (q (q (q (w 0x1cdc264807b099e 0x1c1cc87c104e2 0x17dc2dd88528163 0x17d42128861099e) (w 0x7342d785ab0a7e 0x14bc3ad82290d46 0x1f4a09ac3990f82 0x3fc23b8acb00be)) (q (w 0x214c03885cd099e 0xe640f9889d0212 0x3fc3e9405f993a 0x4d40038b0701ff) (w 0x7cc44e80b1021e 0xfc42f288528163 0x133c2cb85f70b62 0x109426684c706fe))) (q (q (w 0x1d04297875b0bea 0x1e7a084c0070a62 0x1f4c0ca851f174e 0x24743e58a3f176e) (w 0x9c445b81e70212 0x43c00387c10452 0x179a084c7cd0f92 0xfc44298147856e)) (q (w 0x99c58387d3015e 0x4240a8c0070072 0x4260a287c90162 0x51a0a9ca3d0c4d) (w 0x2bc3e7814787e2 0x2c1c3e587d30202 0x556003803904ce 0x2c4084815302a1)))))))) (q (q (q (q (q (q (q (w 0x2c60a287c10f92 0x185c178827b10a5 0x4263e387b107b6 0x1f04084813f0c19) (w 0x4260a280b10f92 0x1f24583835d0fa5 0x7cc44e8109000e 0x29c47694109828a)) (q (w 0x2ba09fc7c102a6 0x2c1c2a887d3028e 0x1c3e4803904ce 0x2c40a28109027e) (w 0x16ec5398b888163 0x652030cb2900c2 0x42619c899b1bb2 0x2c601c80b10f7d))) (q (q (w 0x1f4c09fcc3f0671 0x1f3c3b988b70142 0x16543e487c50f96 0x140c1a783ae8143) (w 0x51623f847907e6 0x422050c0b10141 0x32c09f4109814e 0x28608480a0827f)) (q (w 0x1f4c0a3c773015d 0x28fc0a9c0b102a3 0x4243e480070142 0x11fc00884268143) (w 0xdc420485f51bea 0x8a45248503123a 0x1f043e287cb0f9e 0x1d6c0f9889d0e16)))) (q (q (q (w 0x4629887410a5e 0x1f2405080b10f9a 0x42408a81528213 0x29c21b41098f92) (w 0x28608480a102a7 0x17da065c0cb0d59 0x1f4c084ca490a76 0x1f243e78773028e)) (q (w 0x51e05080b10f8a 0x18c59c8ba70329 0xe43e287d30f96 0x99c05381578cb6) (w 0x2840588147000e 0x2c618a837a8143 0x28601c80a10f7d 0x4a408781770269))) (q (q (w 0x1c1cc82710992 0x724040878a826b 0x4d426788c707fa 0x1f2405081f3113a) (w 0x214c23541358f9e 0x51e01c817302ee 0x51c3d884d50ee9 0x1f1c3e480a10f82)) (q (w 0x214c06d4135826a 0x51e0f9889d02fa 0x51c0acc51f0f3d 0x51e3e082290fa6) (w 0x2d142f8891d0f95 0xe4443d8a5d0c2a 0x1e2c1fe84cf0252 0x1f3c1fc817d02e6))))) (q (q (q (q (w 0x14bc3ad81f3113a 0x214a0adc00704e2 0xa41a483f10146 0x8a40ad879f12fe) (w 0x7cc44e87150f82 0x28409a87c9028e 0x229c1f8802a8053 0x1f040bb87b10c2e)) (q (w 0x1c3e381f30e42 0x1ec40b9846a8057 0x1f1c01588530c2e 0x2843e480390052) (w 0x118c2a185f48053 0x11fc36380430e66 0x1ec430b84d9028a 0x7cc44e870b02e6))) (q (q (w 0x17dc223852f0eb6 0x1f143e78a490ee6 0x1f04114813d0b2a 0x2843e287cf1492) (w 0x542015c0290f92 0x2840b98777026e 0x1f2401587cd0022 0x28fc74d40438052)) (q (w 0x1f3c52480110086 0x1f3401487c90f8a 0x472008c0070056 0x185c3e34029800e) (w 0x5cc429805f0f62 0xa7c1e9402b82fa 0x3a6c3cf87cb0eda 0xac01c8c9d0fa6)))) (q (q (q (w 0x4408f80110142 0x1c0088b0702a2 0x3a6c3b982d08057 0xae01587c88087) (w 0x1f4c3e780110201 0x44133405f8f96 0x19da02fc00700be 0x534051c5eb0482)) (q (w 0x17c0158039057e 0x463e480070022 0x5f41f88e9b0b99 0x9ea015c65b1aee) (w 0x13ec2d481cd029e 0xd7202fc5bb0452 0x38fc0f9802b113a 0xae00880a1014e))) (q (q (w 0x65c65d864517bd 0x247411485f1173a 0x14ac36b87cb0f82 0x38fc297875b0e72) (w 0xc541274101814e 0x4040aa411d82e6 0xae008802b0f9a 0x17d42128d2f0b39)) (q (w 0x406003852f0eb6 0x5f43c583f50295 0x196c01587c50142 0x10e4168402b8022) (w 0xac3cf8e9b053e 0x44053865b1c7e 0x4d600385348057 0xfb209bc00707cd)))))) (q (q (q (q (q (w 0x1c29c413d800e 0x52e00384c8828f 0x26f20a6c0070999 0x1c514414f800e) (w 0x56e003854482ab 0x15da0b0c0070a91 0x1c4fb416b800e 0x5ce00382e282db)) (q (w 0x2e6a0bbc00712d9 0x1c4c0417d800e 0x63600388348313 0x25120c7c0071435) (w 0x1c68d4191800e 0x6660038c168327 0x1a3a0cdc0071941 0x1c41d41a3800e))) (q (q (w 0x6d60038dd28367 0x26720dcc0071449 0x1c07141bf800e 0x706003825a81c7) (w 0x19420e2c0071649 0x1c76541c9800e 0x23e003808e8397 0x3120e8c0070d11)) (q (w 0x1c4a040c5800e 0x776003870483b7 0x6a20f2c0071261 0x1c1e341a9800e) (w 0x7d600383c283d3 0xb3a07ac00701e9 0x1c1b941f7800e 0x7ee00383d483f3)))) (q (q (q (w 0xb32094c0070251 0x1c04941fd800e 0x80600387968127 0x38fa003c0070895) (w 0x4405080a7023a 0xab4552863a8143 0xfc45ae8195061e 0x13543e3848105a2)) (q (w 0x38fc32d8415099e 0x1ec400880a70056 0xa82008c7c90142 0x276c458879f08ee) (w 0x286114851e8057 0xac3e282a500c5 0xae01c87cb0ae2 0x6043cf829f06c9))) (q (q (w 0x1f3c3e587d30056 0x50208ec0110057 0x50627081830efa 0x80e1cc82710251) (w 0x35fc69e85230251 0x1f1466b802512c2 0x13840a0817b0406 0x1f3c0f987150e16)) (q (w 0x2c1418780ca8253 0x119c61f8089066a 0x22601c877d116e 0x26a065c27d0869) (w 0x26e76980cb04d6 0x4a43e3808902f6 0x1f040f985310e2a 0x247411480288113))))) (q (q (q (q (w 0xe427081d50146 0x19e404d41298f82 0x4a43e387c10a62 0x151c297875b0f96) (w 0xfdc242409b8112 0x4a43e3809b0f8a 0x1f2c3e681830f16 0x14bc3ad85470f9e)) (q (w 0x4408e80898112 0x4762058d768137 0xbc4074879d06d1 0x19d40ca80251776) (w 0x29c27081a712ba 0x35442f441298b76 0x16f427d80e9032a 0x29c3e0811d0252))) (q (q (w 0x65c23040e98b76 0x1e7c582829f04ee 0x1b5c3e989db0816 0x4a601c80e90a56) (w 0x1f140ab818100c5 0x29c3e587d30252 0x4a6008809b0072 0x3b62058b3101d9)) (q (w 0x26e04d865b0251 0x8a43e9860702b1 0x1c76941298f82 0x14c419e80cb0dfa) (w 0x1f4c3e081290f8e 0x28464e40cb993a 0x32c0c0879f0f82 0x26c00880a18fa6)))) (q (q (q (w 0x19e03386dc8197 0x8ba094c9db0679 0x147c769879f1752 0x1c843e982290d7e) (w 0x1f1c094800f03e6 0x19e3e087d300ce 0x1b5c3e080d10db9 0x1e7c14f80390a56)) (q (w 0xcac3e980670302 0x1f4c06580670302 0xd2065c09b0022 0x1f4c3e587cf0266) (w 0x592068c0110f92 0x19bc058847b0fb2 0x1f042dd802300be 0x1f24068852b0d42))) (q (q (w 0xb2468c405f8022 0x2c669e897f0f3e 0x440ae813f00bd 0x5740a1814880bf) (w 0x4a6008805f0f92 0x10dc42481ff178d 0x344008805f02ba 0x1f2409480b080bf)) (q (w 0x17c008852f0e22 0x146407c87a080bf 0x3464149822902ba 0x17c00780110f82) (w 0x160458c86608023 0xe400887be80bf 0x44074802a8023 0x2c405080108163))))))) (q (q (q (w 0x196c08a80888143 0x28605080898022 0x2840a9802b0021 0x19a015c09b02ba) (w 0xac00880cb02ba 0xbf40f240118142 0x19e0cb8b9c8057 0xe43df80890021)) (q (w 0x2a5c01a87ce8023 0x1f243e987cb04da 0x12243d840358022 0x1c4c3e38cb3011a) (w 0x16ec3e187c900c2 0x1a8c087804a80c3 0xdfc0e680610b7a 0x1f0427d88910b52))) (w 0xd42dd80110fa6 0x97 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216055242899462),(3,123709554950301),(5,1499250),(6,1892535),(7,1892466),(8,1581242),(9,72846303955385600410001523),(11,481935193277063238),(12,12550545441),(13,544988885588312096),(14,9150449851750460956704),(16,1581243),(17,132506185343009),(18,246),(19,74962256262181965309681696),(20,916148173254425419994167525426),(21,1085491220020101308),(23,767553654031619006307045310504),(24,129207717257351),(25,8892389095004894404641),(26,9150666050929377624119),(27,68457675951880885720917222854052151328),(28,1581239),(29,1116998272918757408),(30,135806129561714),(31,842266599142613106),(33,74962256262181965846552608),(34,1414163272303001611),(35,121506504794145),(36,7261716727097430491967127309467727),(37,74962071821772724401758263),(38,1116998272919207993),(40,777484377353577194408106082337),(42,1085494517682487497),(43,995415378242396315),(44,9150449851751535009889),(45,74962256293718160636829811),(46,1080969473349320736),(47,75264709118560652492374200),(49,819738703186157647),(50,8523404682182683713569),(51,128655344107559),(52,37389000053846891363440335913808527504),(53,117110606110834),(54,9150666030035837780000),(56,1080943081916432416),(58,8302025738899659399201),(59,579425459663894030720105799722),(60,8892389055965251952672),(61,14161666199),(63,1117025213840203891),(69,32342123337935603393560593),(71,8634067138824910782578),(72,117269752542751101043810383),(73,986387834733748364),(74,8634116681719883628751),(76,1085496717577912488),(78,123709554925713),(79,1035941726030602337),(81,9187496464489939107954),(82,120409409421345),(83,1974445),(84,102816485187731),(85,614091105937168049619792789563),(87,66526963695648),(90,56630151036942),(91,68009604453651418717520008),(92,1112523810350194843),(93,59488916139414708975993099523782524968),(95,132506252435616),(96,8670811972445465002098),(97,1080969473349353504),(98,8892398117600668303566),(99,8892398120347366760605),(100,33617214067938235568040293441812016203794852814876),(102,13624492171),(103,34759015656392788417978390),(105,4564086891013086884118777821593632),(106,9113754551131959541874),(108,869297544567668850),(109,1585333595798110240),(110,132506251927705),(113,1035928528602734689),(114,9150593981788319121440),(117,12886179873),(118,9187564042676491477199),(119,1117016416874373265),(120,121503753134106),(121,36573843362462369485094944),(122,1085491215993086097),(123,129205167079578),(125,75263602079690012673384598),(126,1053957225595887754),(127,106394622769614250159382560),(128,66194370739048437453832234),(129,6383294111765815763079),(130,13651644583316340760626),(131,1085496717578248306),(132,75259838637619561479397408),(133,13577884607723579703375),(134,911191876784215842045863403553),(138,2040039),(139,2039991),(140,129204898660494),(142,132506923573455),(143,2039922),(144,121510732652577),(150,123708950945945),(151,72543851202616101191286928),(152,1085491219818741913),(154,123709823844560),(155,114363102478534),(156,846785747436581176239911788595),(157,132505044172945),(158,114363102445710),(162,58492806419150407278871016666615636000),(163,123709823778976),(165,120960977551514),(166,120410617757850),(167,8634067138824709456076),(168,1117024662808436768),(170,123708816728209),(173,70730278001253119375802483),(175,105563586494497),(176,990912328773484659),(177,292766414593564689),(179,436899197003243549),(180,83572547919905),(181,986399381619105906),(182,130307229155533),(183,123157852200993),(185,1017933926604693618),(187,990912328639144083),(190,120960977551507),(195,284745856257174233466464870422),(196,1085481323139809415),(198,113813011112078),(199,986403780672577675),(200,8634062630277010899082),(201,1058466323049701515),(204,986399381686542483),(205,8634058125027780444298),(209,1035941727305842822),(210,55315034689386229911437448),(212,614091105900306089425457766568),(216,105565800235040),(217,1058459725644046478),(218,123709823328401),(220,9150598484838728335512),(221,74962256118053579940102176),(222,777461105199535243267045515313),(223,614088989948012804407853056152),(224,9150666050926625734753),(226,8892384605701536342214),(227,123709823721632),(228,130306826412147),(229,129208052998283),(231,1085496717913694368),(232,70730241049186286936604787),(236,13892952203),(237,8634058125027579117706),(238,986399379404505203),(239,1017933375104016498),(242,1085491220020101324),(244,579425459663898580503449682054),(247,16712081580),(248,1163307),(249,428),(250,8634058125027579355278),(251,132506252345504),(252,1085491219147604110),(253,100616522113121),(254,120410080764061),(256,1013428677307007133),(261,1121528814138654798),(265,1121515066552057970),(266,1842034374364004401),(268,8634112174262502154254),(269,1013430876934668495),(272,113812339654689),(275,113811735674913),(277,128655344107655),(282,102816485367922),(285,102816619585650),(287,102816350888050),(289,886437612163876186140134916160),(290,990891985593319539),(291,15100747921),(292,35737886392352),(297,35738154893344),(308,1085496718316503212),(312,14698537099),(317,16175161532),(323,9113533846159560597658),(341,299616248522722925113529073690),(366,16577388658),(367,826973266125254940452681342999),(382,16174915772),(384,16711688250),(390,16712130674),(403,1085494518957596841),(407,134704470073458),(414,83571004629047),(425,34760380886610823061553184),(428,8560329705973458714759),(434,9150269674231335542840),(436,123709756686490),(445,16175169724),(446,1121499123901980838),(458,119858982486137),(464,70730646958599258543751206),(468,1540357530962214994),(470,1017933924591100018),(474,15200626076826045120544),(482,11806997176647462387744),(487,1099002567986659442),(488,13208985781440458899494),(501,842271545871089778),(503,123708951158898),(508,15705333875),(511,1121525514597146738),(514,120409208348827),(522,66526963793952),(523,1532077),(525,132506654941329),(534,120410819158130),(536,1058466322915647630),(537,120410684416114),(538,63228093358106),(542,12953542816),(544,135804921471090),(545,74962256307208068730814579),(557,29319808829438021958082586),(558,135804921208946),(559,1585320401054597152),(567,1540357530223050834),(574,1035947774888009816),(578,481941791085035599),(579,1693419987324829752),(583,132505379938449),(584,135803847467122),(585,1657386792527724592),(588,1657386792527921200),(596,13651108587333000847410),(599,1558296054712647706),(601,16577781874),(605,1117028512710443123),(610,135806129430642),(623,1116992767508578336),(626,75264487762128770334032072),(631,9187491980133442781341),(633,134704335569011),(637,15436898419),(639,8670811988389457379462),(640,53332488683552),(641,12987016787981905813536),(643,1080992568530608242),(652,30790016974870),(658,1117022464725647475),(659,413),(660,66528238829624),(661,432),(663,420),(664,416),(665,424),(684,9150512907648506642489),(709,1117022464725688435),(710,9187496482082192269426),(717,13577884625315765780528),(718,58830449360938),(726,9187491979034602586227),(732,12766200854575686836250),(734,1085496717980942542),(742,53332220182560),(745,842273196212314227),(750,63779392733266),(751,1098981675721973874),(757,136904365719666),(761,292766414593589277),(763,53332488618016),(765,74962256307208068395270259),(768,135804384403613),(772,35738154827808),(781,517972787932512298),(784,6936818044912748806259),(797,74962293133148819010527347),(806,66527433523256),(809,1117025213437550707),(821,846779545558401138),(829,1121525511442636914),(832,544997684231733304),(835,842273747041992818),(840,117277610963797497126060049),(841,222652312666118),(843,224853617901608),(847,1103481976277581939),(848,3547451),(850,11806208973589243494429),(853,109412029908202684592807978),(857,102816485294234),(858,216057524879400),(860,220455571390504),(861,4464621025926280839200),(862,3186983),(863,12766200861180407210010),(864,3186987),(871,3383607),(874,72544293987523164351414387),(875,3547447),(876,3383611),(881,129207784136843),(886,68312389427989571186147442),(887,3547457),(890,1107986675685073031),(892,120410416455795),(893,6899902032168378056819),(896,842273197487636595),(900,3481935),(901,3514703),(902,102814874386546),(906,3514711),(907,120958427046002),(908,13873068562588793446456),(911,11806974655895244832800),(912,3514715),(914,950359589014364275),(917,1121515066619011186),(918,1121531562246709432),(919,123709823844512),(924,3449191),(925,3481959),(928,3416427),(933,123158188490785),(935,16175161545),(936,1053962173397491738),(937,1035948324778795213),(939,132505379938511),(941,3449203),(943,1085488469898657973),(944,517973337956999210),(951,96722957958226299228446752),(953,131955220553809),(960,343),(966,1058470171877425339),(967,15503990898),(972,1116998273389215776),(976,10200997911),(977,1085494518957588649),(978,11437819058456290058278),(979,8634116681719548084431),(982,126456388042925),(986,1540350927046377542),(990,8670987648568349089959),(1000,1103512215934927056),(1003,69520318695538267999698986),(1004,132506990575761),(1007,105563317993505),(1010,12322906976431257542670),(1013,8855365002463449587776),(1016,136904298848439),(1037,120958292951208),(1047,9150666030035837517881),(1049,108203325485551235583762511),(1051,9150621011627119288416),(1065,131951059804241),(1070,544999334170386520),(1071,129207784038539),(1084,11437526296992653131814),(1098,12987016787981637378080),(1099,102816283861146),(1103,2892097),(1105,13577853039091116417041),(1109,3416379),(1114,15101305032),(1118,15503335559),(1123,14832853192),(1124,16643792985),(1128,9150593972441799458873),(1136,102815814008966),(1138,129758144315579),(1143,16510623951),(1146,3416411),(1154,16174940365),(1156,132506923581627),(1157,1108018014988058793),(1159,105563586428961),(1166,128650578813027),(1168,8634112177563386011744),(1171,13893066891),(1173,12282306702),(1175,9076640358562769608851),(1178,120409073991837),(1187,1116998273120706712),(1192,3416435),(1193,132506923581610),(1197,15772115086),(1199,105565331071033),(1200,16712130787),(1205,12617424989),(1207,3481963),(1225,136904298930380),(1227,8634112159971199967296),(1228,123709286916303),(1233,15839469781),(1237,134155519877308),(1241,1107986125795041427),(1252,123709622419609),(1258,129207784562893),(1273,123708951314577),(1285,1108012517094449287),(1292,136905036882101),(1299,134156258123976),(1301,12322934004627232383050),(1312,16174940269),(1313,132506252337312),(1314,224306882355276),(1316,508960090113040416),(1317,134155184070813),(1319,11409776786),(1321,1117024664621293710),(1326,9187559541275551695048),(1331,132506923385019),(1337,132506990485703),(1343,130305953980587),(1344,1085496717980950733),(1345,72846414743959527830970568),(1347,106115422830746),(1349,120409074057373),(1350,123708950970513),(1355,136352328237113),(1359,131954281414705),(1372,1121531559494459481),(1379,136903761952921),(1383,1932107468168052762),(1386,136903963140277),(1395,75263602025646816876478609),(1400,16175169617),(1402,3408064),(1417,129207784562827),(1419,8080516178031825715357),(1424,1121526064285843656),(1431,93702598165047054264844328),(1433,132506923507916),(1460,128108541165738),(1467,1085491219953025231),(1474,846779546565034118),(1477,11141259399),(1478,129205234262170),(1481,135805324288142),(1486,128655344107686),(1490,71032915230467808044458118),(1495,13892894865),(1499,15503540393),(1500,103366643761299),(1502,11409670183),(1512,1080994218401956011),(1513,13893034119),(1514,127005942538390),(1517,13651113095329869160503),(1519,11437499272096421175334),(1530,128108541304966),(1534,129207784546474),(1538,123158188458017),(1540,12617998506),(1546,1107986125593714823),(1550,12618090917005437296662),(1554,12416532649),(1558,136355616964781),(1560,15772434605),(1570,1099010266178748588),(1571,8670987648019868377226),(1572,129207784521915),(1585,9799082127),(1587,93469830946951),(1589,1237127),(1591,15503655095),(1601,13892919431),(1625,123158188392481),(1629,13208386729564038815782),(1639,1117025214578221223),(1644,1053944579668476076),(1650,13892731023),(1656,981870491076845706),(1657,1013430877135913114),(1661,12282314921),(1667,129757473366204),(1668,129758144512187),(1669,842273747646120104),(1672,136349642924089),(1673,1085484071852146845),(1679,132505984000189),(1692,132506722246863),(1693,120409073991835),(1694,15436726343),(1696,123708011520153),(1698,102816485359770),(1699,11437499272096421175318),(1703,103366643785875),(1711,85768014356507),(1716,94911671576630870917136428),(1722,13577312602188029632529),(1723,16175161552),(1727,129207784661131),(1730,1085491219483173064),(1735,13892927627),(1740,134156191015117),(1743,129206509478058),(1744,1085491219483164841),(1748,1035951624051876045),(1759,1558308699096301594),(1760,112443752355270242096021554),(1764,1013430877135978650),(1789,1121528264315543731),(1802,319503),(1819,2040049),(1823,16174645368),(1824,119857237680263),(1850,13651108582384392953911),(1879,16644243545),(1891,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x41c2dd87d91965 0x149c373876f0046 0x1f0c3e980350096 0x2bc406d404b8022) (w 0x11dc04e87b080c3 0x94c340805d05ee 0x1f2c03c87c30f9e 0x12c1368a970f86)) (q (w 0x3aa03cc0110f82 0x3612003c15d000e 0x16ec0e78b331346 0x1c23b86810f9e) (w 0x9b454b815d0f96 0x12e008804b00f2 0x1f4a03cc1cd1779 0x443e1404b8096))) (q (q (w 0x19ec39582128113 0x65c5d78a9e811b 0x1b5c00882490f4a 0x10c43da409b8a56) (w 0x12641f880810a9e 0x37042db845f0b36 0x1a5c3b18749148a 0xed430482f50d72)) (q (w 0x1f243e587cf037a 0xa6414a87c10452 0x22432185950136 0x4457a89511156) (w 0x1c54293874d0e52 0x12c08f804b03e6 0x51416f8c1c8137 0x1f143b98a490a06)))) (q (q (q (w 0x16543e487cb0f9e 0x1c5438585270e52 0x42204ec09b03e6 0x1f243e787c50ee6) (w 0x26e025809b013a 0x27607d8ae70329 0x35c067807904f1 0x2040d98ac7013a)) (q (w 0x8a429586d702ba 0x14424940799862 0x16bc2d381cd0b62 0x1f143b98a2b06fe) (w 0x22427d87c900f2 0x1d2c3e08c051966 0x149c3a68af51156 0x1f2c3e781f30e16))) (q (q (w 0x14602580110136 0x23456384f907fd 0x26c602874b00a2 0x1e82028c04b0022) (w 0x1b5c6a3805d048e 0x127439740798a56 0x1ec43cf84f502ea 0xa6c0de860905ee)) (q (w 0x1f0429586a100f2 0x12c2ca80110112 0x5540af408d80a2 0x1c24e89930fbe) (w 0x12c008808d0137 0x146025811f00a2 0x2360ae84ef00e9 0x13ec1e589d50415))))) (q (q (q (q (w 0x12a04ec04b00a2 0x2c8204ec09d023e 0x13ec54085bb0e9e 0x1442de80510096) (w 0x12c08f84fb013a 0x1f2424081ba8097 0x4413680518fa6 0x257c03c87c0813b)) (q (w 0x9b404e80110fa6 0xbcc0db802e80f3 0x94c1248bdf05ea 0xbe114852b0dae) (w 0x435a82f50089 0x18643d2819d0d86 0x1b5c07080df0aea 0x146432685291156))) (q (q (w 0x8a40088af50a56 0x1f24022c4810003 0x9b43e9895f0a9a 0x12c3e187c10f9e) (w 0x11dc003409d8022 0x1f0c136895f0002 0x274000c7c10022 0x12c2a687d30f9e)) (q (w 0x227c030407980f2 0x1f0c3e985bb0ede 0x8c04c40618f92 0x1f240308033014e) (w 0x29c27a82688067 0x2cbc0c58d6880c3 0x5434986c50d96 0x44436786d910f2)))) (q (q (q (w 0x61c15586e70226 0x1843d882f70d4a 0x8a43e9854d0b2a 0x107420d81b8802b) (w 0x243a030c15d02d2 0x57403080dd01ea 0x1f043e18033002a 0x12c13687d312be)) (q (w 0x12a00ac0790022 0x198a00ac015001e 0xce31b8ac700be 0x5600a81150095) (w 0x882025c2151489 0xd0c272405f811a 0x17cc2ea855280c3 0x17dc28087b108c6))) (q (q (w 0x1ce401484cf09d6 0x1d6c48e85f50f9e 0x8a43e587c90a5e 0x41400a80890f82) (w 0x14bc3ad87c10452 0x4840144079802a 0x15041148e750f8e 0x1e43e687cb0f82)) (q (w 0x1e600a852f0eb6 0x1f2a046c0150f99 0x1384014808d0a82 0x1e400a852f0eb6) (w 0x1f1a014c7c10452 0x1d6c3e5808d0952 0x1f0411480290a5e 0x1be44638a5c8053)))))) (q (q (q (q (q (w 0x9b40088a9680f3 0xd4a046c54d005e 0x1be43e38bdb1572 0x266297875b0796) (w 0x1f1444a804b006d 0x1e7c01983ab0132 0x149c39487c90f9e 0xa6c14a829d0526)) (q (w 0x23431b854d005e 0xce01480890f82 0x26643d3849d0f3d 0x198c451878a806f) (w 0x1e7c3e2849d048e 0x149c3a680370f9e 0xcc396829b002a 0xbc149808d0c6e))) (q (q (w 0xa42a680890f82 0x1f2402287ce805f 0x9b400887d3152e 0x1f0404480290a9a) (w 0x1f3c00087d28067 0xa408a80328003 0xcc04d80008067 0xbc014854d0022)) (q (w 0x17ac6fd80a28003 0xa6000801504da 0x1f3c3e480590f95 0x40078034805f) (w 0xa408a85468067 0xce0198035802a 0x137c07782f70f61 0x2243e0801100da)))) (q (q (q (w 0x9b400a80010a0e 0x1e3c2a340378066 0x400a80370052 0xf0451340298066) (w 0x71c0a3812f0c2a 0x13d4077852900ea 0x3ac54b87d308ee 0x141c014815d000e)) (q (w 0xcc13680150002 0x21e2000c011006a 0x5429586d700ce 0x22405382290fa6) (w 0x1f22003c7c10002 0x224008826d003a 0xd24259890a803b 0x1f1c24280170f96))) (q (q (w 0x179c1f8848f011e 0x1f140ca864d0ade 0x8c240813b0e2e 0x2a5c3e9874b1966) (w 0x9b400e87cd0f92 0x400880a7002a 0x1ac0f24015800e 0xbdc17e87b109ea)) (q (w 0x2243e084df05e2 0x41368015000e 0x1f1c06e833c800f 0x57405f87d301d6) (w 0x40088015000e 0x1c71b8000800f 0x1e20e81f68003 0x70200ac0dd121d))))) (q (q (q (q (w 0x43df87c917a6 0x1f4c04f87c8802f 0x8e00087bf003b 0xa6000800b0f7d) (w 0x34445ea80e71749 0x1f0c3e486bb0526 0x43df87cf0fa6 0x1efa019c0230022)) (q (w 0x401983f900b6 0xce011800f0046 0xca01ac0010f7d 0x22019c035022e) (w 0x18201bc271075a 0x26cc08c4045868a 0x32cc60280090102 0x72c00b863917a6))) (q (q (w 0x401987bf0022 0xdfc0f8861a8097 0x32cc3e580810346 0x7a40ed405997a6) (w 0x6540ec805b841a 0x24ac02c80370b1a 0x5c2a38cb30102 0x2f4c008804b0f9a)) (q (w 0x5e00080330f7e 0x4400080650f7d 0x121a00bc033002e 0x357c0968d111d5e) (w 0xdfc1cc87c71b7e 0x1f0c00b80310346 0x1f3c3e985710f82 0x1da40f987210f96)))) (q (q (q (w 0xce01a80110a4e 0xf1402e81630191 0xcc0408a9f0f16 0x14ac29386ef0e9a) (w 0x443e987c30f82 0xfbc01a8117002e 0x357a019c017006a 0xe643e38dbf021a)) (q (w 0x1d343e187d306fe 0x1c8400887cb0a4e 0x4b40b4403783e6 0x1f3c01b89f3121e) (w 0x443e0805f0f86 0x1efc00580170066 0x4b43d840338002 0x30c02e82f71a22))) (q (q (w 0x32ec0cb820f0102 0x1f3c29785710e72 0x1f0c3e087cd0f96 0xcc00b80110fa6) (w 0x2c01a80170fe2 0x4344874033806a 0x2a3401bc7cf0f86 0x1f4c3e585270e9a)) (q (w 0x44019815d00be 0x23bc00b4033802e 0x5e01980350c7e 0xce3e9809f0069) (w 0x5c019811d0f91 0x12e08b80348067 0x29042cb40338066 0x16620581f906fe))))))) (q (q (q (q (q (q (w 0x2ddc270809300d1 0x34e202eca430022 0x33ec0ca805d0352 0x30b4482806f03ce) (w 0x339404180810816 0x1504298874100b2 0xcc01187cd0f96 0xd408b8017006a)) (q (w 0xd400680350016 0x5c0a887c8802f 0x8c08b87be8047 0x13840be40238002) (w 0xf4470a80b506fe 0x8c0188d7f0012 0x1cec3e587c509f6 0xce00b80350a66))) (q (q (w 0x1f1401988330f99 0x1cec3e787cb0fa6 0x3aba019c0170a66 0x8c019847d048e) (w 0x1f4c2b88d750f16 0x1f2c293874d0f8a 0x443e187cf002e 0xd92011c0290096)) (q (w 0xa612387d31a22 0xce000800d0f7d 0x79c10340238046 0x318c0fd81030232) (w 0xb40d280050006 0x57400087bf01ce 0x30143a58cb30382 0x8c00087bf0f92)))) (q (q (q (w 0x1f0a011c0110fa6 0x8c00887cb0052 0x8c3a6810a8047 0x15c400b87c50a4e) (w 0xcc00887d30f96 0x43df81170f9e 0x38c0fd8b8a8047 0xb600380228053)) (q (w 0x1f4c01680290f91 0xb601980010f7e 0x43df80290fa5 0xd601681790f92) (w 0x251c04b8d771739 0x1efc63781ad041e 0xd401180110002 0x1f22016c02d02e2))) (q (q (w 0x1f241fa87d3015e 0x1f1401180dd006b 0xb6016878b002e 0x38c66780c70f91) (w 0x9ec1158b9d19b2 0x344412982f1185a 0x1efc3e98023005a 0xcc00887c30002)) (q (w 0x1f240bf80f4805b 0xd43e240298052 0x1efc014878b002e 0xce01187d30002) (w 0x1f0405580bb0f99 0x14cc39d87cb0f8a 0x1e2c34886bd054e 0x8c00087bf0052))))) (q (q (q (q (w 0xcc29386e70fa6 0x1f0c00b82531a22 0x1f0417b84fb0022 0x1efc00580110f86) (w 0xb43d8800d0002 0x32ca016c0010f7e 0x8c0148033802a 0x400887bf0fa6)) (q (w 0x1c3ef4029805a 0x5740118011180a 0x5c009800a806b 0xd401480330046) (w 0x400887bf0046 0xb54000c04b005a 0x4e25e82448023 0x1f0c00bc0210001))) (q (q (w 0x15640a28a488043 0x1c7c41788d101fe 0x165425589350e96 0x1ca4373831d03c6) (w 0x429987090a4e 0xba420282ee8047 0x209414e871e8053 0x24d4011874b0fba)) (q (w 0x1b9c010831d03c6 0x22010c0010a4e 0xe64106816b010a 0x8e00081e3124e) (w 0x78c27d87bd0411 0x8400580010042 0x312427d80228043 0x1bea011c0010732)))) (q (q (q (w 0x5da009c0010026 0x4c5dc80bd0cda 0x16bc01480138002 0x40f184fb1a12) (w 0x8408b8021023e 0xa634f8c448043 0xdfc1a480e5026d 0x1fe44cb87d70486)) (q (w 0xb6299873b0fe6 0x642019c4bb0049 0x1acc17785d30e4a 0xc0401940358002) (w 0x133c038404b8022 0xdfc0c681610102 0x7343e687cb0c36 0x18043a58079008a))) (q (q (w 0xcc010804b004a 0x202cc7c90002 0x8d4000405d8466 0x196182800080c3) (w 0x2033c1e30001 0x49c000406987d6 0x1c6092800080df 0x203cc1230001)) (q (w 0x46c000408385ce 0x23617480008113 0x2047c2ed0001 0xc2c000409385d6) (w 0x2661778000812f 0x204ec01103a5 0x75c000409f8476 0x28e0f080008143)))))) (q (q (q (q (q (w 0x2053c23f0001 0xb8400040ab8472 0x2c61848000815f 0x205ac2e50001) (w 0x249c00040bb925e 0x31e56a8000817f 0x2064c8e50001 0xfc00040cb82e6)) (q (w 0x33e5dc8000807f 0x2068c18f0001 0x2a1c00040d78ba6 0x376604800081b7) (w 0x206fcc470001 0x286400040e18bbe 0x39649a800081c7 0x2074cd0b0001))) (q (q (w 0x66400040eb8326 0x3d66a2800081df 0x207ccd4f0001 0x2e1400040fb9a76) (w 0x40e27f800081ff 0x2083c66b0001 0x1884000410b8d0e 0x4465c68000821b)) (q (w 0x207bc0f70001 0x34240004113962e 0x46e48480008233 0x208eca670001) (w 0xa1c000412192b6 0x49636a80008247 0x2093ca8b0001 0xdf40004129880a)))) (q (q (q (w 0x4ce37d8000825f 0x209bc6ed0001 0x64000413f8e02 0x50620b80008033) (w 0x20a1c78d0001 0x36400041459496 0x306060800081b3 0x20a3c1df0001)) (q (w 0x1c3400041498d66 0x54e470800082a3 0x20aac7ad0001 0x441804157887a) (w 0x5660b780008023 0x20b0c7bd0001 0x2a400041639d8e 0x5960fe80008153))) (q (q (w 0x1f32000c8970001 0x2d40a541698042 0x16742d8837f0cea 0x140c2a08761099e) (w 0x149c39487c50f96 0x1f240b48059039a 0xdfc0b240598f9e 0x1f343a587cb0c36)) (q (w 0x12c01081cd00b2 0x59604080c280b3 0x38c08682f1041a 0x1faa071c6f9024a) (w 0x7ac0f684930c12 0x5a6293874d0b6a 0x6541788c670185 0x140c26780c7021a))))) (q (q (q (q (w 0x1f3c3e287c90012 0x38c01a806f00e2 0x1ca4072813f0e96 0xcc02580590a4e) (w 0x10cc09b40358042 0x142025c15300d2 0xd601a811f002e 0xcda02ccce50419)) (q (w 0x6465940c7816a 0xd601a80e3802e 0x534149807b0511 0x65c178837f04a6) (w 0x24841d080930b3a 0x58c0388817106e 0xb45e981530382 0x7343e780390016))) (q (q (w 0x28c0e8402d8146 0xa22002c1c1000a 0x39c021407b8886 0x1404180b500f6) (w 0x2c0e081ab0142 0xd4010802d0f92 0x240388098800b 0xb61388bd302c6)) (q (w 0x6ac108807d004d 0x20cc40b40278382 0x9c40e88150ffa 0x2c3e785330e76) (w 0x8401a8005005a 0xaec0cf812e800b 0xd408b8004804f 0xe4093874a800b)))) (q (q (q (w 0x1f140e6802c8087 0x27c2a088330202 0x1f3c3e98043043e 0x1cec3a580790f9a) (w 0xe400287cb0a66 0x54a010c021006a 0xaf408980bb0dea 0x1d2c0108639004e)) (q (w 0xd401c8005180a 0x86464846e800b 0x194c1d28d1f0295 0x82013c0a300ce) (w 0xd1a016c1f30e2a 0x2143ab81890ea6 0x1f24004802d006b 0x4dc2128433085a))) (q (q (w 0x151c01980a3000a 0xcbc1e7402d80ce 0x320c01a8195085a 0xdec33380c4806b) (w 0x2d40108425079e 0x2401a81f30e2a 0xcc051802d00e2 0x19c00281550a8e)) (q (w 0x843e4402d8f92 0x320c0c884250f02 0x2bc0198069020e 0x19c051802d0106) (w 0xb622080248043 0x10e04681290131 0x344034c4910049 0x8340d0800900a6)))))))) (q (q (q (q (q (q (q (w 0x18405381950412 0x55401080330086 0x10e0aa81ee8043 0x178c0be83bb02b5) (w 0x3d40ca85871a3e 0x10bc0498025061a 0x35c0e88191017a 0x14e0aa8025061a)) (q (w 0x8601080430009 0x42c10484fb02c1 0x10e03380fb00ce 0x1f601081170039) (w 0x9c1d280ef03a1 0x822013c6530146 0x45c01280270246 0x1403e800b0086))) (q (q (w 0x6c3e140058042 0xa243e982930f92 0x20c0a981ab18d6 0xe403c874b149e) (w 0x8408b800500e2 0x6e02e85fa800b 0xfc00480850419 0x9e00b802e8043)) (q (w 0x232017c6e301bd 0x203a021c0cf0052 0x59a024c7fb0092 0x1f0c3e387b110a6) (w 0x23c09080970102 0x2b3c0f9407d80ce 0xdfc03e810f0f8e 0x5c27d80670b5e)))) (q (q (q (w 0xbc40b281f480fb 0x4e404c80930692 0x1f1c0828429043e 0x1f2c00b87bf0f9a) (w 0x14bc3ad81f30e2a 0x5143d8408f80fa 0x177426784d50c2a 0x1f1c48e8429086a)) (q (w 0x1f43e5808f021e 0x35c06f407d823e 0x47c4b0808f805e 0x5a404e409f804a) (w 0x1aac36087e50082 0x424048870b12de 0x17342fb81f30a66 0x1f2c3b987cd0f8e))) (q (q (w 0x27c00b87cf0f8a 0x106002802700fa 0x1040ac80110f85 0x3da008c7c9004e) (w 0x13ec22e80d500ae 0x944a985bb023a 0x13ec047402780ce 0x2140c48d128083)) (q (w 0x15e04b815100d6 0x7bc3e480170075 0x24a008c01102aa 0x38c008403b843e) (w 0x11f200ec01d0023 0x7400287d30902 0x45c008800b0f92 0x2c407c40058022))))) (q (q (q (q (w 0xd5c09e4011832a 0x372200ec999068e 0x72035c4dd085a 0x151c0258da9010a) (w 0x1ac13880230042 0xb46bf401d800a 0x7c104402d81d6 0x19c090802d0182)) (q (w 0xb6051804a803f 0x151c01680690131 0x532025c033003e 0xfc004804b019a) (w 0xcc00f8547005a 0x11dc38a846e807f 0xe941db813503e6 0x64421284e119e6))) (q (q (w 0x33cc07e81348097 0xfc001804a80d3 0x14019801d003e 0x765b48d388007) (w 0x1f343e286ab0f8d 0xe543e9401f8f96 0x3640ca8d41007f 0x2840198003000a)) (q (w 0xfc123806c8097 0xfe002804b0006 0x18a025c06101e9 0x1f4c03687c5048e) (w 0x162454140618f96 0x91c3c5406b9a72 0x1f1c69e80630116 0x1f344af87c30f8a)))) (q (q (q (w 0x65403587cb0fa6 0x19c00180170096 0xcc002803f0142 0x8605f8020807f) (w 0x8400280db00c1 0x1f12025c033007e 0x50c2f383f10432 0x83422e8b6900e6)) (q (w 0x264010804b004a 0xe0018033007e 0x512010c1c30411 0x23409580b909ea) (w 0x3abc079403f819e 0x257c3e180b70ae2 0x309401080ad0f96 0x2c40ca805919e2))) (q (q (w 0xfc1788065012e 0x5c6cf88ef0f9e 0x8c05f8003000a 0x19c00e80670fa6) (w 0x257c38c4021800a 0x12e30a87cf0fa6 0x2d40508017188a 0x8400185270ed2)) (q (w 0x1c401a815280b3 0x29ca01ac0830142 0x27241af80e10fa2 0x24140c28e410256) (w 0x102c00b8a4300ae 0x102c01a81c5000a 0x1405a80590276 0x151c05f80330006)))))) (q (q (q (q (q (w 0x3ec00140218042 0x20400b806c806b 0x8400e8021041a 0x19c01a401d800a) (w 0x1f2c06987c28043 0x91c064804d0cda 0x1f4c02780870746 0xbc404b8e410242)) (q (w 0x117401e808d1b32 0x1400b80250f9e 0x8401780670066 0x3ea01ac01d0006) (w 0x84013403d80ce 0x26aa010c01d006a 0x5c29387690096 0x3ec0018005016a))) (q (q (w 0x32c01540278006 0x842a380b509c2 0x1401380030066 0x182013c00301f6) (w 0x18c00b81350262 0x1c842dc84cf0fa6 0x1f2c24283f103e6 0x9c3e687c70f8a)) (q (w 0x14001810f003a 0x14b40df40038042 0x57403a8201025a 0x860ae80c6803b) (w 0x57400380150fbd 0x1f4c00c8036800f 0x1c293874d0f96 0xe0018005002e)))) (q (q (q (w 0x3dc2d780130231 0x138410d401380ce 0x566d48993008a 0x1400184fb0026) (w 0xea427080688033 0x1c5400c8191084a 0x13ec002801303e6 0x3b4001401381ae)) (q (w 0x13ec08d4019800a 0xc009801900a6 0xc01180148027 0x16b40b64015800a) (w 0x2d4683812514fe 0xc0098015007a 0x319c0044015800a 0xbc403281950186))) (q (q (w 0x1bc03881410086 0x5400b8013007a 0x4c0aa8e3e8027 0x4d2009c0030c86) (w 0x44400ac3d90cda 0x5401f40198242 0xe744c980190242 0x2ff408c8041004a)) (q (w 0x1400180670b5e 0xd1410d401589f6 0x22d43da8a5d08ee 0x660ed819b0692) (w 0x30c08282f10075 0x1400180190102 0x7cc38a8af512a2 0x2fc0098017002a))))) (q (q (q (q (w 0x26410f8104804b 0x1d040e6801e804f 0x4c00b801515ea 0x2bd44a88027004a) (w 0x960098017002a 0x12bc0d8896b0bb9 0x1f1c54f891d0852 0x2fc00c80810f96)) (q (w 0x2bd447a80050006 0x5c00a81f30e2a 0x1afc012810f0026 0x5c00a8af511ea) (w 0x4e012810f0026 0x4c0aa81ef0005 0x26a009c003023e 0x140018013002e))) (q (q (w 0x67c61282888007 0x25c0328cf1032a 0x2340ff8067011a 0x46458981630206) (w 0xc4011800b09f6 0x4e0338003000a 0x42c0b184fb10bd 0x14018812101ee)) (q (w 0x2200ac0670006 0x14018807100de 0x2a004c0150006 0xc004802f09f6) (w 0x1492004c0150026 0x2f442708369085e 0x2640a980051b52 0x2c5e9827102c6)))) (q (q (q (w 0x143f880090006 0x59402d40138006 0xbc45e980390146 0x2646c78162802b) (w 0x3fc0098009002a 0x89a00ac00317a6 0x4c00a805f003a 0xc0048039000a)) (q (w 0x442178da08027 0x36a40a9836900ca 0x9c407f81630132 0x56002800317a6) (w 0xc5e98bf50bcd 0x66002840b038a 0x4e0048013002a 0x13140168c15094d))) (q (q (w 0x19bc2c58341015e 0x29fc1d2844f0cea 0x142708cf300d2 0x28c0c885470006) (w 0x74200ac0090026 0x26405581dd019a 0x2400980150216 0x25bc00f40158006)) (q (w 0x151c0a3801d8a66 0x5400480130006 0x33ec0744013839a 0xc00981410132) (w 0x3052009c003022e 0x5b40e484a705ba 0x54c2e78341068a 0x2400180711a0e))))))) (q (q (q (q (q (w 0x4c05a80830142 0x81403d4015800a 0x2f4c0a980b300b6 0x28c05080090006) (w 0x5400980b50106 0x207c23b885c803f 0x173c03b816d1056 0x3c433a40238b62)) (q (w 0x1cec00f80490046 0x1f3c0e6810f0a66 0x2840048c450c2a 0x540028013016a) (w 0x53a00ac0030016 0x26ac0a984f317a6 0xc002807109c2 0x7e00980b50012))) (q (q (w 0x1fc00f80190039 0x5400581cd0012 0x652002c003000a 0x504046800980ca) (w 0x2e001800519f6 0x1400580ab149d 0xc08b80130006 0x4f452985688007)) (q (w 0x160d7835b010a 0x2e04980170f31 0x243a009c0010e95 0x4023815f036a) (w 0x3c00b800b0026 0x28401440018006 0x28400d8067015e 0x3c0008067015e)))) (q (q (q (w 0x2edc00840018006 0x4609981490006 0x6001800f0002 0x2145058b930ad1) (w 0x652009c1af06b6 0xfe4001832701ea 0x174050800100ce 0xc9c0ca801302a6)) (q (w 0xfe405080010006 0x15f41ac401580ce 0x1f4c20a87c88033 0x54c0d78019116a) (w 0x65440d805d099e 0x28400080030f46 0x2c00a806707f2 0x54c05481948017))) (q (q (w 0x32cc09d88bd0f46 0x5740ab80070e96 0x19c05083f90016 0x3c00880010006) (w 0x91c19e40018006 0x1efc028806d0f8e 0xfe4002815300e2 0xc00b800100ce)) (q (w 0x22f4036400b8fa6 0xc0388153002e 0x7cc39086bf0002 0x19c000810f0016) (w 0x22400b82208017 0xfe4001800502a6 0x84052400580ce 0x7cc39086bf00f2))))) (q (q (q (w 0x4087800b000a 0x18ec0ca400580ce 0x6bc00980190f46 0x284001807102a6) (w 0x19c1fc8001016a 0x1543af400b800a 0x1fc20583a7012a 0x10a4240845a8023)) (q (w 0x1f4c3e387b10f92 0x2d4051810f0022 0x2c0508327032a 0xfe400981530112) (w 0x4001800500ce 0x408787508023 0x2e008800b00ce 0x32cc04488bd02a5))) (q (q (w 0x5740ab80070e96 0x400180050016 0x372000c003001e 0x45db813f0012) (w 0x34001800f0006 0x181150006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h23 h31 h43 h55 h59 h61 h79 h88 h95 h97 h107 h119 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4109,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1121 82),Z2040,Z2948⟩,⟨(R u87 Z336 87),Z1375,(R u43 Z2229 43),(R u63 Z3269 63)⟩,⟨Z607,(R u126 Z1530 126),(R u63 (R u43 Z2388 43) 63),Z3661⟩,⟨Z822,Z1854,Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1236,Z2060,Z2994⟩,⟨(R Z404 u88 88),Z1406,(R Z2270 u107 107),Z3339⟩,⟨Z653,Z1618,Z2462,Z3739⟩,⟨(R u87 Z949 87),(R Z1899 u97 97),Z2733,Z3923⟩⟩,⟨⟨(R u1 Z206 1),(R Z1282 u81 81),(R u34 Z2119 34),(R Z3068 u107 107)⟩,⟨Z459,Z1433,Z2315,Z3498⟩,⟨Z700,(R u98 Z1735 98),Z2499,Z3803⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R u126 Z2787 126),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z275,(R u82 Z1328 82),(R u43 Z2171 43),(R Z3120 u128 128)⟩,⟨(R u43 Z532 43),Z1478,(R u126 Z2358 126),Z3595⟩,⟨Z790,Z1799,Z2634,Z3841⟩,⟨(R u87 Z1063 87),Z1997,(R (R Z2906 u119 119) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4124,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2044,(R Z2959 u125 125)⟩,⟨Z361,(R Z1388 u95 95),(R u43 Z2233 43),(R u63 Z3273 63)⟩,⟨Z615,(R u126 Z1535 126),(R u63 (R u43 Z2399 43) 63),Z3684⟩,⟨(R Z827 u79 79),Z1867,Z2692,Z3896⟩⟩,⟨⟨⟨Z147,Z4159,Z147,Z147⟩,Z1248,(R u43 Z2076 43),Z3001⟩,⟨(R u1 Z424 1),Z1413,(R Z2274 u107 107),Z3417⟩,⟨(R Z665 u79 79),(R Z1629 u31 31),Z2468,Z3758⟩,⟨Z953,(R Z1904 u97 97),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨(R u65 Z225 65),Z1288,(R u34 Z2131 34),(R Z3092 u59 59)⟩,⟨Z488,Z1439,(R Z2326 u125 125),Z3521⟩,⟨Z712,Z1746,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u82 Z1012 82),Z1955,(R u126 Z2794 126),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z288,(R u82 Z1334 82),(R u43 Z2179 43),(R u126 Z3221 126)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1495 u95 95) u125 125),Z2364,Z3616⟩,⟨Z794,(R u98 Z1826 98),(R Z2643 u119 119),Z3858⟩,⟨Z1076,(R Z2007 u119 119),Z2912,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2051,(R Z2963 u125 125)⟩,⟨Z375,(R Z1393 u95 95),Z2242,Z3319⟩,⟨Z624,Z1540,(R (R Z2430 u79 79) u107 107),Z3719⟩,⟨(R u82 Z907 82),Z1880,(R Z2697 u114 114),Z3906⟩⟩,⟨⟨Z176,Z1265,Z2100,(R u126 Z3010 126)⟩,⟨(R u65 Z441 65),Z1424,(R Z2300 u61 61),Z3456⟩,⟨(R Z670 u79 79),(R (R Z1653 u88 88) u95 95),Z2476,Z3764⟩,⟨Z963,(R u34 Z1916 34),Z2753,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1302 18),(R u98 Z2148 98),Z3100⟩,⟨(R Z509 u66 66),Z1444,Z2330,Z3574⟩,⟨Z718,(R u43 Z1764 43),Z2604,Z3829⟩,⟨Z1043,(R Z1983 u55 55),Z2859,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R Z298 u66 66),Z1355,(R (R u43 Z2193 43) u59 59),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z572,Z1500,(R u126 Z2369 126),Z3620⟩,⟨Z814,(R u98 Z1836 98),Z2652,Z3862⟩,⟨(R u18 Z1088 18),Z2011,(R (R Z2934 u59 59) u61 61),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4137,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,Z2055,Z2969⟩,⟨(R Z400 u88 88),Z1399,Z2266,Z3331⟩,⟨Z638,(R u126 Z1546 126),Z2456,Z3733⟩,⟨Z937,Z1892,(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨(R Z188 u66 66),Z1273,(R (R Z2114 u97 97) u107 107),(R u127 Z3051 127)⟩,⟨(R u65 Z449 65),Z1428,Z2306,Z3491⟩,⟨Z691,(R (R (R Z1657 u88 88) u95 95) u128 128),(R Z2485 u128 128),Z3787⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R (R Z2779 u50 50) u62 62),Z3955⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R u98 Z2160 98),Z3111⟩,⟨(R u43 Z516 43),(R (R Z1469 u31 31) u61 61),Z2344,Z3589⟩,⟨Z722,Z1782,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u87 Z1052 87),Z1988,(R Z2881 u55 55),Z4040⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1367 u31 31) u59 59),(R u43 Z2224 43),(R u63 Z3235 63)⟩,⟨Z584,Z1506,(R u126 Z2375 126),Z3639⟩,⟨Z818,(R u98 Z1840 98),(R Z2673 u50 50),Z3875⟩,⟨(R u82 Z1108 82),Z2025,Z2941,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1126 u88 88),Z2041,Z2952⟩,⟨(R u87 Z342 87),Z1376,(R u43 Z2230 43),(R u63 Z3270 63)⟩,⟨Z612,Z1532,(R u63 Z2390 63),Z3680⟩,⟨Z823,Z1855,Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1239,Z2063,Z2995⟩,⟨(R Z405 u88 88),Z1407,(R Z2271 u107 107),Z3341⟩,⟨Z654,Z1620,Z2463,Z3741⟩,⟨(R u87 Z950 87),(R Z1900 u97 97),Z2736,Z3925⟩⟩,⟨⟨(R u1 Z207 1),(R Z1283 u81 81),(R u34 Z2122 34),Z3071⟩,⟨Z472,Z1436,Z2317,Z3500⟩,⟨Z701,(R u98 Z1736 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3805⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R u126 Z2788 126),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z276,(R u82 Z1329 82),(R u43 Z2172 43),(R Z3122 u128 128)⟩,⟨(R Z533 u15 15),Z1479,Z2359,Z3596⟩,⟨Z791,(R u34 Z1800 34),Z2640,Z3847⟩,⟨(R u87 Z1064 87),Z1999,(R (R (R Z2907 u88 88) u119 119) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),Z2045,(R Z2960 u125 125)⟩,⟨Z362,(R Z1389 u95 95),Z2235,(R u63 Z3274 63)⟩,⟨Z616,(R u126 Z1536 126),(R u127 Z2411 127),Z3686⟩,⟨(R u18 Z890 18),Z1868,Z2693,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,Z1254,(R u43 Z2080 43),(R u126 Z3003 126)⟩,⟨(R u65 Z434 65),Z1414,Z2276,Z3422⟩,⟨(R Z666 u79 79),(R Z1630 u31 31),Z2470,Z3760⟩,⟨(R u87 Z960 87),Z1905,(R (R Z2750 u119 119) u125 125),Z3936⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1290 18),(R u34 Z2132 34),(R Z3093 u59 59)⟩,⟨Z489,Z1440,(R Z2327 u125 125),Z3524⟩,⟨Z713,(R u43 Z1751 43),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3823⟩,⟨(R Z1021 u88 88),Z1958,Z2795,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z289,Z1337,(R u43 Z2183 43),(R u126 Z3222 126)⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1496 u95 95) u125 125),(R u126 Z2365 126),Z3617⟩,⟨Z795,(R u98 Z1827 98),(R Z2645 u119 119),Z3859⟩,⟨(R u18 Z1077 18),(R Z2008 u119 119),Z2920,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4131,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1196,Z2052,(R Z2964 u125 125)⟩,⟨Z377,Z1394,Z2261,Z3325⟩,⟨Z626,(R u126 Z1541 126),Z2435,Z3721⟩,⟨(R u82 Z910 82),Z1881,(R Z2699 u114 114),Z3908⟩⟩,⟨⟨Z184,Z1267,Z2109,(R Z3015 u114 114)⟩,⟨(R u65 Z443 65),Z1425,(R Z2302 u61 61),Z3458⟩,⟨Z671,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2479,Z3773⟩,⟨(R Z967 u81 81),(R u34 Z1917 34),Z2756,Z3944⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R u98 Z2151 98),Z3101⟩,⟨(R Z510 u66 66),Z1446,Z2331,Z3575⟩,⟨Z719,(R Z1769 u33 33),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z1984 u55 55),Z2870,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z300,(R (R Z1363 u31 31) u59 59),(R (R u43 Z2195 43) u59 59),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z575,Z1501,Z2370,Z3632⟩,⟨Z815,(R u98 Z1837 98),Z2653,Z3864⟩,⟨(R u18 Z1089 18),Z2019,(R (R Z2935 u59 59) u61 61),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,Z2056,(R (R Z2990 u50 50) u62 62)⟩,⟨Z401,Z1400,Z2267,Z3333⟩,⟨Z650,Z1547,Z2458,Z3735⟩,⟨(R (R Z938 u17 17) u23 23),Z1893,(R (R Z2724 u55 55) u61 61),Z3914⟩⟩,⟨⟨(R Z190 u66 66),Z1274,(R Z2115 u97 97),(R u127 Z3055 127)⟩,⟨(R u65 Z450 65),Z1429,Z2309,Z3493⟩,⟨Z692,(R u34 Z1720 34),(R Z2486 u128 128),Z3789⟩,⟨(R u18 Z974 18),(R u98 Z1937 98),(R u126 Z2781 126),Z3957⟩⟩,⟨⟨Z244,(R u82 Z1322 82),(R u98 Z2161 98),Z3112⟩,⟨(R u43 Z521 43),(R (R Z1470 u31 31) u61 61),(R Z2355 u62 62),Z3591⟩,⟨Z723,Z1791,Z2624,Z3837⟩,⟨(R u87 Z1053 87),Z1989,(R Z2883 u55 55),Z4041⟩⟩,⟨⟨Z330,Z1369,(R u43 Z2226 43),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z588,Z1527,Z2377,Z3641⟩,⟨Z819,(R u98 Z1841 98),Z2678,Z3880⟩,⟨(R u82 Z1109 82),Z2028,Z2942,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1167 87),Z2042,Z2953⟩,⟨(R u87 Z345 87),Z1381,(R u43 Z2231 43),(R u63 Z3271 63)⟩,⟨Z613,(R u126 Z1533 126),(R u63 (R u43 Z2394 43) 63),Z3682⟩,⟨(R Z824 u79 79),Z1860,Z2690,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1242,Z2064,(R u126 Z2997 126)⟩,⟨Z406,Z1411,(R Z2272 u107 107),Z3395⟩,⟨Z663,Z1623,Z2465,Z3742⟩,⟨Z951,(R Z1901 u97 97),Z2745,Z3930⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),(R u34 Z2125 34),Z3086⟩,⟨(R Z483 u2 2),Z1437,(R Z2323 u125 125),Z3505⟩,⟨Z703,(R u98 Z1739 98),Z2525,Z3806⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2789,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z277,(R u82 Z1331 82),(R u43 Z2174 43),(R Z3123 u128 128)⟩,⟨Z541,Z1481,(R u126 Z2361 126),Z3613⟩,⟨Z792,(R u34 Z1801 34),(R Z2641 u119 119),Z3848⟩,⟨(R u87 Z1065 87),Z2002,(R (R (R Z2909 u88 88) u119 119) u128 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2046,(R Z2961 u125 125)⟩,⟨Z363,(R Z1390 u95 95),Z2240,Z3317⟩,⟨Z617,Z1538,(R u127 Z2416 127),Z3716⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1872,(R Z2695 u114 114),Z3901⟩⟩,⟨⟨⟨Z172,Z4162,Z172,Z172⟩,Z1262,Z2096,(R u126 Z3004 126)⟩,⟨(R u65 Z437 65),Z1421,(R Z2297 u61 61),Z3439⟩,⟨(R Z667 u79 79),(R Z1631 u31 31),Z2472,Z3762⟩,⟨(R u87 Z961 87),(R u34 Z1906 34),(R Z2751 u125 125),Z3937⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R u34 Z2134 34),(R Z3094 u59 59)⟩,⟨Z497,Z1441,(R Z2328 u125 125),Z3525⟩,⟨Z716,(R u43 Z1754 43),Z2594,Z3826⟩,⟨Z1023,(R Z1979 u55 55),(R u126 Z2799 126),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R Z295 u66 66),Z1341,(R u43 Z2185 43),(R u126 Z3223 126)⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1497 u95 95) u125 125),(R u126 Z2367 126),Z3618⟩,⟨Z796,(R u98 Z1828 98),(R Z2646 u119 119),Z3860⟩,⟨(R u18 Z1081 18),(R Z2009 u119 119),Z2922,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,Z2053,Z2965⟩,⟨Z381,Z1395,Z2262,Z3327⟩,⟨Z628,(R u126 Z1542 126),Z2446,Z3722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,Z2700,Z3909⟩⟩,⟨⟨Z185,Z1268,(R (R Z2111 u97 97) u107 107),(R u127 Z3045 127)⟩,⟨(R u65 Z446 65),Z1426,Z2303,Z3488⟩,⟨Z680,(R (R Z1655 u95 95) u128 128),(R Z2482 u128 128),Z3774⟩,⟨Z970,(R u34 Z1922 34),Z2757,Z3946⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),(R u98 Z2154 98),Z3105⟩,⟨(R Z511 u66 66),Z1447,Z2333,Z3578⟩,⟨Z720,Z1778,(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨(R (R Z1046 u17 17) u23 23),Z1985,Z2878,Z4035⟩⟩,⟨⟨Z304,(R (R Z1364 u31 31) u59 59),(R (R u43 Z2196 43) u59 59),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z579,Z1502,(R u126 Z2371 126),Z3635⟩,⟨Z816,(R u98 Z1838 98),Z2665,Z3866⟩,⟨(R u18 Z1094 18),Z2020,(R (R Z2938 u59 59) u61 61),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1202,Z2057,(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z402 u88 88),Z1401,Z2268,Z3335⟩,⟨Z651,Z1606,Z2459,Z3737⟩,⟨(R (R Z940 u17 17) u23 23),Z1894,(R (R Z2726 u55 55) u61 61),Z3915⟩⟩,⟨⟨(R Z191 u66 66),Z1277,(R (R Z2116 u97 97) u107 107),(R u127 Z3057 127)⟩,⟨(R u65 Z452 65),Z1430,Z2311,Z3495⟩,⟨Z694,(R u34 Z1723 34),(R Z2487 u128 128),Z3799⟩,⟨(R u18 Z981 18),(R u98 Z1938 98),Z2782,Z3959⟩⟩,⟨⟨Z249,(R u82 Z1323 82),(R u98 Z2163 98),(R Z3118 u128 128)⟩,⟨(R u43 Z522 43),(R (R Z1471 u31 31) u61 61),Z2356,Z3593⟩,⟨Z777,(R (R Z1794 u97 97) u107 107),Z2629,Z3839⟩,⟨Z1057,Z1991,(R Z2884 u55 55),Z4044⟩⟩,⟨⟨(R u87 Z332 87),Z1370,(R u43 Z2227 43),(R u127 Z3258 127)⟩,⟨Z590,Z1528,Z2382,Z3642⟩,⟨Z820,Z1850,Z2679,Z3881⟩,⟨(R u82 Z1119 82),Z2031,Z2946,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R u87 Z1176 87) u88 88) u95 95),Z2043,Z2954⟩,⟨(R Z348 u79 79),Z1382,(R u43 Z2232 43),(R u63 Z3272 63)⟩,⟨Z614,Z1534,(R u63 Z2396 63),Z3683⟩,⟨(R Z825 u79 79),Z1866,Z2691,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R u43 Z2067 43),(R u126 Z2998 126)⟩,⟨(R u1 Z415 1),Z1412,(R Z2273 u107 107),Z3399⟩,⟨Z664,(R Z1628 u31 31),Z2466,Z3756⟩,⟨Z952,(R Z1903 u97 97),(R (R Z2747 u119 119) u125 125),Z3931⟩⟩,⟨⟨(R u65 Z221 65),(R Z1286 u81 81),(R u34 Z2128 34),Z3091⟩,⟨Z486,Z1438,(R Z2325 u125 125),Z3517⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R u126 Z2793 126),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R u43 Z2177 43),(R u126 Z3220 126)⟩,⟨Z546,Z1490,(R u126 Z2363 126),Z3614⟩,⟨Z793,(R u34 Z1813 34),(R Z2642 u119 119),Z3854⟩,⟨(R Z1074 u81 81),(R Z2005 u119 119),(R (R (R Z2910 u88 88) u119 119) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4129,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2047,Z2962⟩,⟨Z372,(R Z1392 u95 95),Z2241,Z3318⟩,⟨Z618,(R u126 Z1539 126),(R u127 Z2422 127),Z3718⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),(R Z2696 u114 114),Z3903⟩⟩,⟨⟨⟨Z173,Z4163,Z173,Z173⟩,Z1264,Z2097,Z3007⟩,⟨(R u65 Z440 65),Z1423,(R Z2299 u61 61),Z3451⟩,⟨(R Z668 u79 79),Z1644,Z2474,Z3763⟩,⟨(R u87 Z962 87),(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),Z3938⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R u98 Z2145 98),(R Z3096 u59 59)⟩,⟨Z498,Z1442,Z2329,Z3572⟩,⟨Z717,(R u43 Z1763 43),Z2597,Z3828⟩,⟨Z1032,(R Z1982 u55 55),(R Z2802 u114 114),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R Z296 u66 66),Z1344,(R (R u43 Z2191 43) u59 59),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1499 u95 95) u125 125),Z2368,Z3619⟩,⟨Z797,(R u98 Z1829 98),Z2647,Z3861⟩,⟨(R u18 Z1087 18),(R Z2010 u119 119),(R (R Z2933 u59 59) u61 61),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,Z2054,Z2968⟩,⟨Z388,Z1397,Z2265,Z3328⟩,⟨Z637,(R u126 Z1545 126),Z2448,Z3724⟩,⟨Z917,Z1888,(R (R Z2721 u55 55) u61 61),Z3912⟩⟩,⟨⟨Z187,Z1271,(R (R Z2112 u97 97) u107 107),(R u127 Z3049 127)⟩,⟨(R u65 Z447 65),Z1427,Z2304,Z3489⟩,⟨Z681,(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z2484 u128 128),Z3786⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R (R Z2778 u50 50) u62 62),Z3952⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R u98 Z2157 98),Z3106⟩,⟨Z512,Z1464,Z2338,Z3579⟩,⟨Z721,Z1779,(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u87 Z1051 87),Z1986,(R Z2880 u55 55),Z4038⟩⟩,⟨⟨Z307,(R (R Z1366 u31 31) u59 59),Z2223,(R (R u126 Z3229 126) u128 128)⟩,⟨Z581,Z1503,(R u126 Z2374 126),Z3637⟩,⟨Z817,(R u98 Z1839 98),(R Z2671 u50 50),Z3868⟩,⟨(R u82 Z1107 82),Z2021,Z2940,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2059,(R u126 Z2992 126)⟩,⟨(R Z403 u88 88),Z1404,Z2269,Z3337⟩,⟨Z652,Z1617,Z2460,Z3738⟩,⟨(R u87 Z948 87),Z1898,Z2732,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z194,Z1280,Z2117,(R u127 Z3062 127)⟩,⟨Z455,Z1432,Z2313,Z3496⟩,⟨Z695,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2488,Z3800⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),Z2783,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z261,(R u82 Z1325 82),Z2166,(R Z3119 u128 128)⟩,⟨(R u43 Z528 43),(R (R Z1473 u31 31) u61 61),Z2357,Z3594⟩,⟨Z789,(R (R Z1796 u97 97) u107 107),Z2630,Z3840⟩,⟨Z1058,Z1993,Z2897,Z4045⟩⟩,⟨⟨Z333,Z1371,(R u43 Z2228 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z606,Z1529,(R u63 Z2385 63),Z3644⟩,⟨Z821,Z1852,Z2680,Z3882⟩,⟨(R u82 Z1120 82),Z2039,Z2947,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
