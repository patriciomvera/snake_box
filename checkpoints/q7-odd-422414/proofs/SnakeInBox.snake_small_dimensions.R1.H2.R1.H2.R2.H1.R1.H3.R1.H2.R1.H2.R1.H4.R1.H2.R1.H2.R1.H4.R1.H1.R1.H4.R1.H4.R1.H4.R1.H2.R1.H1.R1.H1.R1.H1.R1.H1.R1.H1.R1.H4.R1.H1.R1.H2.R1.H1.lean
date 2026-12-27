import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2569185 : Store4 := (node (node (node (node (node (lf 155655) (lf 132504104607889) (lf 12617996333166656798742) (lf 8658034753)) (node (lf 113811198713999) (lf 136902151184537) (lf 139103053766813) (lf 3293509)) (node (lf 828746454143238280) (lf 113812943986823) (lf 1630362445917470794) (lf 3228021)) (node (lf 127005875364007) (lf 5302214671) (lf 133605898215603) (lf 119859653066816))) (node (node (lf 11208351879) (lf 16308920467) (lf 1777753) (lf 3244303)) (node (lf 3422740499) (lf 35738222026797) (lf 14967038159) (lf 3293523)) (node (lf 102814874558611) (lf 7047159881) (lf 68727060930667) (lf 3408255)) (node (lf 32438747488267) (lf 1513271052548505616) (lf 16712114419) (lf 1753174))) (node (node (lf 9597722763) (lf 1499191) (lf 1794139) (lf 3162411)) (node (lf 1237015) (lf 139101174472861) (lf 128108608643271) (lf 3342685)) (node (lf 121508719730843) (lf 12175328513094859710474) (lf 138554573168844) (lf 102264782405656)) (node (lf 4094042157) (lf 133604958691475) (lf 13872528070709319761976) (lf 131957099724906))) (node (node (lf 1171471) (lf 66524816023607) (lf 8191345281055680184474) (lf 3506487)) (node (lf 118209782161559) (lf 1679561) (lf 66528037642313) (lf 3457387)) (node (lf 532509) (lf 1679437) (lf 132507057856689) (lf 102266795671606)) (node (lf 1071953480082866318) (lf 7852499029) (lf 139104664527069) (lf 1071953480082866318)))) (node (node (node (lf 1204363) (lf 1466419) (lf 119311441748119) (lf 3195139)) (node (lf 927837190347636870) (lf 33539064422427) (lf 995415378645057692) (lf 3293511)) (node (lf 972878684850651272) (lf 118211393151111) (lf 131407546245291) (lf 3252619)) (node (lf 126455515504774) (lf 113813078204559) (lf 1099011914909499570) (lf 131954281152576))) (node (node (lf 13356032135) (lf 133603213598867) (lf 12691760790363645214744) (lf 3473695)) (node (lf 10403111059) (lf 68723570860061) (lf 194620672491619) (lf 3490135)) (node (lf 120409073885339) (lf 15638143177) (lf 68726792478765) (lf 3539327)) (node (lf 10994736881380184383498) (lf 63228026200147) (lf 139104933028053) (lf 131956025983066))) (node (node (lf 10403045515) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3440943)) (node (lf 3691175955) (lf 4362575929) (lf 127008828350631) (lf 3260771)) (node (lf 990878240020267148) (lf 113813212455051) (lf 16175194287) (lf 1245208)) (node (lf 26941189349415) (lf 133605361344659) (lf 136905574121688) (lf 136355548954736))) (node (node (lf 3154239499) (lf 66524816023577) (lf 999919527894007962) (lf 3391803)) (node (lf 963853893275631750) (lf 1630279) (lf 13282196226605859799080) (lf 3309933)) (node (lf 1297071878934036496) (lf 761933) (lf 132506990739632) (lf 131953610063926)) (node (lf 35737416622125) (lf 14295916693) (lf 139104597278908) (lf 35737416622125)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 122609976631447) (lf 3293443)) (node (lf 97316511015053) (lf 1414163272302936090) (lf 6376087639) (lf 3342667)) (node (lf 50031738724379) (lf 1035941177416278150) (lf 131407411962027) (lf 3187075)) (node (lf 7046766631) (lf 1071970524325265550) (lf 68727597867123) (lf 117661569302606))) (node (node (lf 109961364447366) (lf 2007219) (lf 136903762043081) (lf 3178789)) (node (lf 14161240211) (lf 12953559227) (lf 15705358563) (lf 3359067)) (node (lf 981886983818403986) (lf 1663051) (lf 13429788193594314162220) (lf 1179664)) (node (lf 129205167022219) (lf 63228026183699) (lf 1135043461982863572) (lf 1917034))) (node (node (lf 13624369291) (lf 101167352135846) (lf 122610379350171) (lf 3244337)) (node (lf 5838659591) (lf 106115557171377) (lf 1071984270166769830) (lf 3424615)) (node (lf 990895282651824268) (lf 129207314800843) (lf 16040911055) (lf 105563585773596)) (node (lf 1360113478899417102) (lf 1089990970819895442) (lf 136904768684216) (lf 1360113478899417102))) (node (node (lf 5301723143) (lf 12416639129) (lf 68725718605853) (lf 3277117)) (node (lf 1253401) (lf 56630687948871) (lf 136905372803273) (lf 3457393)) (node (lf 56628003282983) (lf 15906480331) (lf 63228563054643) (lf 119859250413626)) (node (lf 62126769446959) (lf 16443482325) (lf 1056863) (lf 62126769446959)))) (node (node (node (lf 10134560903) (lf 12282388627) (lf 999917878962176150) (lf 3482023)) (node (lf 96766755192972) (lf 103366643761306) (lf 778327) (lf 3211601)) (node (lf 6107127819) (lf 5973286983) (lf 1071986469458493610) (lf 3416479)) (node (lf 1400875) (lf 7583948877) (lf 1675407238955417684) (lf 128656685744206))) (node (node (lf 5033287691) (lf 1548437) (lf 136903761928345) (lf 3309861)) (node (lf 117108257235091) (lf 16980091067) (lf 1612345848116297798) (lf 3490139)) (node (lf 4093878299) (lf 50033081278475) (lf 139104396091597) (lf 133050571571216)) (node (lf 128655344099466) (lf 133605092925651) (lf 66527500640313) (lf 2064508))) (node (node (lf 112709673787531) (lf 100617260679318) (lf 122610245066955) (lf 3359031)) (node (lf 100615582834835) (lf 12953551024) (lf 62129454243913) (lf 3342697)) (node (lf 1812127759) (lf 981897982156300426) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 97318524510351) (lf 6241820755) (lf 14020102025498824900700) (lf 97318524510351))) (node (node (lf 96216999387275) (lf 136901614297241) (lf 139103053766869) (lf 3547567)) (node (lf 119307280507029) (lf 12027736546106405347334) (lf 1925227) (lf 3391859)) (node (lf 56628540137479) (lf 15906480269) (lf 1666395090623021106) (lf 131953878499386)) (node (lf 91882494649641645356941328) (lf 48934106587159) (lf 8658067577) (lf 91882494649641645356941328))))) (node (node (node (node (lf 141838208024582) (lf 131954281685166) (lf 12617996332616565440534) (lf 8657969217)) (node (lf 113811198697611) (lf 1531963) (lf 139103053717661) (lf 3342661)) (node (lf 972861642219094152) (lf 127008023060679) (lf 1630362445917470762) (lf 3277173)) (node (lf 127005338427527) (lf 43435743043599) (lf 134156727894226) (lf 1572928))) (node (node (lf 13355835527) (lf 102816619585683) (lf 66526426882133) (lf 3211543)) (node (lf 3422773267) (lf 35738222026781) (lf 122610177982670) (lf 3342675)) (node (lf 120407060603027) (lf 14564270279) (lf 62129722712141) (lf 3441023)) (node (lf 58827831894059) (lf 1728595) (lf 139104664576213) (lf 1785946))) (node (node (lf 10403029131) (lf 31339772796967) (lf 51133398278219) (lf 3309867)) (node (lf 3691192343) (lf 16980091037) (lf 128108608643239) (lf 3318163)) (node (lf 121506572181645) (lf 12175328519691929477130) (lf 16175194347) (lf 105563317338136)) (node (lf 7315267629) (lf 133605361377491) (lf 136905641238745) (lf 136355146301546))) (node (node (lf 3154255887) (lf 66524279136297) (lf 999920078253867162) (lf 3522871)) (node (lf 118209782145171) (lf 1745097) (lf 66528037642281) (lf 3506539)) (node (lf 204817) (lf 630859) (lf 132507124990184) (lf 105565330604086)) (node (lf 1071953480082833550) (lf 14564368595) (lf 139104127525053) (lf 1071953480082833550)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 122610110881991) (lf 3227907)) (node (lf 1187857) (lf 32439015923739) (lf 1135028616763703452) (lf 3342663)) (node (lf 1269787) (lf 127007486173319) (lf 130307900334283) (lf 3375481)) (node (lf 126456052375686) (lf 131405532717199) (lf 1099011914909499570) (lf 133053792796736))) (node (node (lf 7305658333200028598407) (lf 1515699) (lf 12691900403601361141784) (lf 3490079)) (node (lf 12013723795) (lf 68723839311917) (lf 194621209362531) (lf 3539287)) (node (lf 120409073868947) (lf 14564270217) (lf 68727060930637) (lf 100065222246416)) (node (lf 102816082649227) (lf 63228026216531) (lf 16980582645) (lf 136354072559706))) (node (node (lf 11476787339) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3457327)) (node (lf 5838659603) (lf 4362575921) (lf 1071984270166999238) (lf 3309923)) (node (lf 990895282651873428) (lf 129207314784459) (lf 16040943847) (lf 126454038577176)) (node (lf 26941189316623) (lf 1089990970954121427) (lf 136905574121656) (lf 138554572243056))) (node (node (lf 5301723147) (lf 11511056563710617518104) (lf 1810525) (lf 3473723)) (node (lf 963870386017198226) (lf 47834058006599) (lf 136905372803303) (lf 3342701)) (node (lf 19596148776) (lf 893005) (lf 1990771) (lf 136351656640566)) (node (lf 62125695688749) (lf 14832836821) (lf 139104060407996) (lf 62125695688749)))) (node (node (node (lf 4764852231) (lf 1378164161762451474) (lf 118211661586583) (lf 3326211)) (node (lf 97316511015049) (lf 1414162721943142426) (lf 6376087631) (lf 3440975)) (node (lf 3959644179) (lf 1035945575462789254) (lf 129207851638955) (lf 3219847)) (node (lf 3825606697) (lf 1071978770998050958) (lf 66528306159701) (lf 119860592590926))) (node (node (lf 1138699) (lf 1548473) (lf 119311441666201) (lf 3195173)) (node (lf 14161436819) (lf 106115557187741) (lf 16242229475) (lf 3391835)) (node (lf 981886983818403978) (lf 50033081294923) (lf 139104396091627) (lf 126453501706256)) (node (lf 102266259726474) (lf 12470512451469814947858) (lf 2039929) (lf 1966192))) (node (node (lf 13624500363) (lf 101167352135830) (lf 121510733439179) (lf 3162419)) (node (lf 5838921751) (lf 106115490054320) (lf 1071983720075411622) (lf 3457383)) (node (lf 221207) (lf 120410416439435) (lf 16040911023) (lf 113260167282716)) (node (lf 1360113478899384334) (lf 1089990970954113170) (lf 1121530463204868280) (lf 1360113478899384334))) (node (node (lf 43433863536647) (lf 16711622839) (lf 68725718556701) (lf 3350935)) (node (lf 5973155865) (lf 47834057990151) (lf 131957033582792) (lf 3482023)) (node (lf 56628540153895) (lf 13758980237) (lf 1666395641519816786) (lf 1523770)) (node (lf 62125695688721) (lf 9003002018649834406036) (lf 25636634718) (lf 62125695688721)))) (node (node (node (lf 11208302727) (lf 16308953267) (lf 972895731106496662) (lf 3514795)) (node (lf 96766755192968) (lf 846779546229620890) (lf 778319) (lf 3244369)) (node (lf 6107389979) (lf 7047028807) (lf 1062978719843958954) (lf 3473789)) (node (lf 32438747504683) (lf 7583948873) (lf 1675407239156768852) (lf 131955220676686))) (node (node (lf 2885902347) (lf 2007229) (lf 1117012018962530504) (lf 3326245)) (node (lf 10537312403) (lf 139100906021021) (lf 1612345848116297766) (lf 3539291)) (node (lf 6241361947) (lf 58829174300683) (lf 138554573168874) (lf 136349106503696)) (node (lf 3288703019) (lf 118211795902611) (lf 13872528070710125199448) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 1515577) (lf 122610245066907) (lf 3408183)) (node (lf 118207768879251) (lf 12953518256) (lf 62129454243881) (lf 3359083)) (node (lf 1288081172219478030) (lf 1053955576194228362) (lf 132507192107241) (lf 138548935098396)) (node (lf 131403519221927) (lf 7852433491) (lf 14020102025498824900668) (lf 131403519221927))) (node (node (lf 113809185431691) (lf 12953526425) (lf 121510733455517) (lf 3178821)) (node (lf 101715094462601) (lf 12027736550504451858438) (lf 59930565173323) (lf 3424627)) (node (lf 10847144907794660253702) (lf 1062970472097464460) (lf 134706483716307) (lf 138550948364346)) (node (lf 106114751783057) (lf 47834326425623) (lf 8658067569) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 131953275027600) (lf 122610110882003) (lf 3162371)) (node (lf 113811198697607) (lf 33539064487979) (lf 139103053652125) (lf 3162439)) (node (lf 972878684850667668) (lf 118210990497927) (lf 1630362445917274154) (lf 3309941)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 134156727894194) (lf 126456722931776))) (node (node (lf 11208417415) (lf 133603213631667) (lf 66526426882121) (lf 3244315)) (node (lf 5570453523) (lf 68723839311931) (lf 1859683) (lf 3424599)) (node (lf 102814874558603) (lf 15638012103) (lf 62129722712109) (lf 3473791)) (node (lf 58827026554891) (lf 50033618231379) (lf 16980549875) (lf 126458467762266))) (node (node (lf 11476770955) (lf 31339772698647) (lf 50033349713947) (lf 3359023)) (node (lf 5838675991) (lf 1581121) (lf 128108608413863) (lf 3514795)) (node (lf 121508719730829) (lf 120410416455883) (lf 16175194343) (lf 113259898847256)) (node (lf 7315365933) (lf 120410953375891) (lf 136905641107641) (lf 138554169589866))) (node (node (lf 5301739535) (lf 66524279136281) (lf 999920078253801626) (lf 3211577)) (node (lf 118209782145159) (lf 1745101) (lf 13282160193960348811304) (lf 3539307)) (node (lf 532505) (lf 6241755211) (lf 132507124990128) (lf 1490998)) (node (lf 1071952929991475342) (lf 14832804051) (lf 139104597410012) (lf 1071952929991475342)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 122610110881943) (lf 3260675)) (node (lf 139279) (lf 1414163272303001642) (lf 1135028616763637916) (lf 3162443)) (node (lf 3959660571) (lf 127008023044231) (lf 130307900334251) (lf 3424633)) (node (lf 3288670247) (lf 1071978770998051014) (lf 133605831098546) (lf 136352327729216))) (node (node (lf 84122371432583) (lf 1548467) (lf 136903762043093) (lf 3522847)) (node (lf 14161207443) (lf 68723839311901) (lf 194621209395299) (lf 3178841)) (node (lf 120409073868939) (lf 15638012041) (lf 68727060930605) (lf 102264245534736)) (node (lf 129205167055019) (lf 50033618214931) (lf 16712114389) (lf 138553095848026))) (node (node (lf 13624270987) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3506479)) (node (lf 47832446984211) (lf 4362543153) (lf 1071984270166999206) (lf 3342691)) (node (lf 990895282651873420) (lf 120410282221707) (lf 16040943823) (lf 136349643374616)) (node (lf 25841409253391) (lf 981902380739747986) (lf 136905573990584) (lf 138555109113976))) (node (node (lf 43433863536651) (lf 11511308769138242289688) (lf 68725718605909) (lf 3506491)) (node (lf 963870386017198214) (lf 56630151028807) (lf 132506789404873) (lf 3285391)) (node (lf 1368103) (lf 7315628109) (lf 64329148555315) (lf 105565599039546)) (node (lf 35737416622121) (lf 16443449557) (lf 1139544861982818492) (lf 35737416622121)))) (node (node (node (lf 4764917767) (lf 1378164162030886930) (lf 999917878962176198) (lf 3350935)) (node (lf 792713258540826760) (lf 103366643826858) (lf 778331) (lf 3457359)) (node (lf 6107127827) (lf 1646665) (lf 1071986469458690250) (lf 3375485)) (node (lf 7046832169) (lf 1071978770998018190) (lf 68727597867093) (lf 1687630))) (node (node (lf 1812062219) (lf 1515669) (lf 136903762043033) (lf 3227941)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 16242262243) (lf 3440987)) (node (lf 981886983751221386) (lf 58829979623499) (lf 132507057873101) (lf 128652524994576)) (node (lf 128655344124075) (lf 12470512453668838203410) (lf 66528306077753) (lf 1982578))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 121510733439131) (lf 3277107)) (node (lf 47832446984199) (lf 106115490054320) (lf 1908841) (lf 3539303)) (node (lf 221199) (lf 129206509461643) (lf 16040714415) (lf 119857237147676)) (node (lf 1360112928808026126) (lf 1744981) (lf 2072701) (lf 1360112928808026126))) (node (node (lf 5301985295) (lf 106115288719513) (lf 12839352759550854397980) (lf 3375425)) (node (lf 84122774184073) (lf 56630687883271) (lf 136355080093896) (lf 3539313)) (node (lf 30239724199943) (lf 15906611405) (lf 1666395641519816754) (lf 126456320278586)) (node (lf 62126769446957) (lf 1761367) (lf 1958111) (lf 62126769446957)))) (node (node (node (lf 13355786375) (lf 12550824083) (lf 999917878962077846) (lf 3547567)) (node (lf 96766755176584) (lf 102816283967642) (lf 14967070935) (lf 3342673)) (node (lf 50031738707979) (lf 729161) (lf 1071985919098699946) (lf 3359103)) (node (lf 58827026571307) (lf 7583948817) (lf 139104933028083) (lf 136353267253326))) (node (node (lf 5033385995) (lf 2007189) (lf 977398781112287384) (lf 3162407)) (node (lf 10537345173) (lf 12953559197) (lf 1612345848116068390) (lf 3178845)) (node (lf 51131384569883) (lf 58829979607051) (lf 131957302051020) (lf 138548129792016)) (node (lf 4094009387) (lf 133605361361107) (lf 13872528070710125199416) (lf 131956831289446))) (node (node (lf 112159850864778) (lf 35737953558569) (lf 120410684874907) (lf 3424567)) (node (lf 100615582834823) (lf 630857) (lf 66527500755017) (lf 3391851)) (node (lf 237593) (lf 1053962173263995018) (lf 132507192107185) (lf 105564793733166)) (node (lf 131403384971431) (lf 6241853525) (lf 14020102025498824769596) (lf 131403384971431))) (node (node (lf 96216999387271) (lf 16711688377) (lf 139103053766861) (lf 3195205)) (node (lf 119307280507017) (lf 118211393167559) (lf 59930564976683) (lf 3473779)) (node (lf 10847144912192706764806) (lf 1695823) (lf 134706483716275) (lf 113262583201856)) (node (lf 132504104607919) (lf 12617996333166656897094) (lf 8658067521) (lf 132504104607919))))) (node (node (node (node (lf 1204359) (lf 131954281685136) (lf 119311441748167) (lf 3187075)) (node (lf 783705509597364358) (lf 33539064487963) (lf 1135028616763703500) (lf 3211591)) (node (lf 972878684850667656) (lf 127008023109831) (lf 1630361895557480490) (lf 3342709)) (node (lf 100067236438150) (lf 131405532717255) (lf 134156727763122) (lf 128655746220096))) (node (node (lf 13355901063) (lf 133602945163411) (lf 66526426882073) (lf 3408159)) (node (lf 10403094675) (lf 68723570860077) (lf 63229100089443) (lf 3473751)) (node (lf 120407060603019) (lf 13490512009) (lf 68726792478797) (lf 3506559)) (node (lf 58827831861259) (lf 63227757764691) (lf 16443662549) (lf 128657491050586))) (node (node (lf 13624254603) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3408175)) (node (lf 47832447000599) (lf 35738222010417) (lf 131407143526567) (lf 3162467)) (node (lf 846763051944411276) (lf 129206509478091) (lf 16175194319) (lf 117657945423896)) (node (lf 1433647) (lf 133605092909203) (lf 136904835801273) (lf 133057014022256))) (node (node (lf 43433863553039) (lf 66524816023593) (lf 990912328639266970) (lf 3359035)) (node (lf 819738705199775878) (lf 14228750536) (lf 13282196222757367775272) (lf 3244397)) (node (lf 532497) (lf 7315497035) (lf 132507124957360) (lf 128655075131446)) (node (lf 1450033) (lf 16443416787) (lf 139104597409980) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 119311441649815) (lf 3285391)) (node (lf 79724190736521) (lf 1414163272303001626) (lf 1826911) (lf 3244363)) (node (lf 6107144219) (lf 963883583378350214) (lf 130307900137643) (lf 3449251)) (node (lf 3825541159) (lf 999912930287337614) (lf 2007157) (lf 138551351017536))) (node (node (lf 110511187435657) (lf 1466517) (lf 119311441764505) (lf 3277089)) (node (lf 12013756563) (lf 11658900734477227884572) (lf 133606435250403) (lf 3211609)) (node (lf 981870491076804746) (lf 1044953874296258696) (lf 13429734148749316948012) (lf 105562780467216)) (node (lf 129204361715851) (lf 63227757748243) (lf 16980549845) (lf 1884262))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 122610379350227) (lf 3522863)) (node (lf 3691175943) (lf 11806492703664571351088) (lf 1044962122311188646) (lf 3408231)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 16040943791) (lf 102265050841116)) (node (lf 1360113478899417126) (lf 1089988771796639890) (lf 1121530463204868280) (lf 1360113478899417126))) (node (node (lf 3154239495) (lf 12953526455) (lf 68725718605901) (lf 3522875)) (node (lf 963870385950048390) (lf 56630687899719) (lf 136904835915977) (lf 3375473)) (node (lf 30239724216359) (lf 14832738507) (lf 64329148424243) (lf 113262180548666)) (node (lf 62125695688745) (lf 14564368533) (lf 1139544861982818492) (lf 62125695688745)))) (node (node (node (lf 9597689991) (lf 12550856883) (lf 8191327264458147414166) (lf 3449251)) (node (lf 79724123619464) (lf 103366643826842) (lf 6376054863) (lf 3490127)) (node (lf 3959644171) (lf 598087) (lf 1071986469458690218) (lf 3391869)) (node (lf 7046897705) (lf 8781650092016033906830) (lf 1675405039932162132) (lf 126457662455886))) (node (node (lf 2885804043) (lf 2007225) (lf 136903762026649) (lf 3260709)) (node (lf 86321931657363) (lf 12685107357) (lf 1892455) (lf 3473755)) (node (lf 1286173) (lf 58829979639883) (lf 139104127639757) (lf 131951059927056)) (node (lf 128654538793098) (lf 120410953392339) (lf 66528305946681) (lf 2031736))) (node (node (lf 86321394720907) (lf 101167352037526) (lf 121510733373595) (lf 3309875)) (node (lf 84023517546404981246148614) (lf 12953551032) (lf 66528037642343) (lf 3309929)) (node (lf 188431) (lf 129207314768011) (lf 1974385) (lf 1277980)) (node (lf 97318524510375) (lf 5973385299) (lf 68727329366109) (lf 97318524510375))) (node (node (lf 81605370723237347941498886) (lf 136902151184567) (lf 12839492372788570325020) (lf 3522881)) (node (lf 101715094462613) (lf 12027664488512367419398) (lf 136355549880520) (lf 3359091)) (node (lf 56628540203047) (lf 14832738445) (lf 1666395641519685682) (lf 128655343566906)) (node (lf 62126769446953) (lf 48934106587207) (lf 1949918) (lf 62126769446953)))) (node (node (node (lf 10134610055) (lf 16308986035) (lf 999917328870719638) (lf 3383707)) (node (lf 1204243) (lf 1548349) (lf 14967070927) (lf 3277139)) (node (lf 85232590957988797898440714) (lf 860233) (lf 1941613) (lf 3383707)) (node (lf 58827831877675) (lf 1513252360850833424) (lf 136905641320661) (lf 138552290541646))) (node (node (lf 5033517067) (lf 1098981675520901268) (lf 1117012018828214424) (lf 3211559)) (node (lf 117108525703317) (lf 16980123837) (lf 1612345298024710182) (lf 3244381)) (node (lf 103914386186381) (lf 12175256455500821782538) (lf 138554371817676) (lf 100065759117336)) (node (lf 7315234859) (lf 120410819158163) (lf 13872528070710125068344) (lf 136354877866086))) (node (node (lf 112160656171146) (lf 35737953558553) (lf 999920078253867210) (lf 3473719)) (node (lf 118207768879239) (lf 178126521466952) (lf 66527500754985) (lf 3441003)) (node (lf 237585) (lf 1053962173398212746) (lf 132507192074417) (lf 1425454)) (node (lf 1071953480082866342) (lf 7852466261) (lf 14020102025498287898684) (lf 1071953480082866342))) (node (node (lf 113809185431687) (lf 16711622809) (lf 121510733389981) (lf 3227973)) (node (lf 119307280490633) (lf 127007486189767) (lf 58830516477995) (lf 3178869)) (node (lf 100617059360903) (lf 5302214727) (lf 134706483585203) (lf 117660629778496)) (node (lf 132503030849681) (lf 12617996333166656897046) (lf 8658034801) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3e39881f30ebd 0x19223e8c06303a1 0x12c1c947d38e1e 0x1ebc26b87b68fab) (w 0x1f6604083928faf 0xa5a33bc61d0ced 0x1c3c38647db8216 0x1f7600f83948e1b)) (q (w 0x132a3efc11b0ee5 0x10cc17347e1895e 0x191638f86448fc7 0x17ca3f2c4d70b75) (w 0x1c2a30fc61f0e3a 0x1c7c38e47e78e3e 0x199e38f86668e3b 0x5ac34086c30c71))) (q (q (w 0x186436947e985be 0x1c2a3f6c4bf0fd7 0x1fbe2f9871d8e3a 0x1f9c32c47f18fca) (w 0x1f9e1a8845e8cb3 0xe323f9c1ad0529 0x1341ca47f5860e 0x1fe61a482e68fef)) (q (w 0xe4a3fdc0490725 0x187431647fd868e 0x1ffe0d681e48c5b 0x95a400c177039d) (w 0x1bba401c0dd02fe 0x841ca46458c8a 0x201e1128294900b 0x18a2404c7270be5)))) (q (q (q (w 0x94a405c64b0de6 0x124232480d8182 0x204624a87a2901f 0x1cc2409c1a303a1) (w 0x8a4005481582ce 0x18c438886528453 0x91a109c16b0426 0x131427a465384c2)) (q (w 0xa941674817864a 0x7bc27185589033 0x1f6e14f87da9037 0x158a40ec64903a5) (w 0x1c2433f481f8a66 0x208e16f86bf1043 0x10d42e8447588ea 0x209e2ce8586904b))) (q (q (w 0xa5a414c5330a29 0x1bcc34a482b8576 0x20b6145824c8d2b 0x197234bc6c50d2d) (w 0x49c00546178c2e 0x1c7c358482f8246 0x19b630d866c8d63 0x189c418c7190cd1)) (q (w 0x19b633686b89067 0x20d63b982bb0f71 0x1c5241bc5fd0f71 0x1c8c2f946b18d62) (w 0x11f41a284648e47 0x1f8e21787e29073 0x192a41dc18103bd 0x96c125483d8c32))))) (q (q (q (q (w 0x4cc0048130907f 0x1df42aa875c8263 0x1d7632c824a8267 0x3ba352c70f0d49) (w 0x1bcc39248418152 0x74c325c5f30c96 0x193e30e864e9087 0x962349c6a50d25)) (q (w 0x11f417348458302 0x212638c8716908f 0x1732425c61b0c55 0x9843db484d886a) (w 0x18ca427c7650f06 0x21460b586650e26 0x1932429c27904a5 0x186e31581d30c36))) (q (q (w 0x18dc10a860f0ca9 0x18ae33d82de8c1f 0x18560b586150c75 0xa5a31dc59d0b99) (w 0x13c14a464d856a 0x6b40ef4655852e 0x215e0d6851890ab 0xb5242cc5550bed)) (q (w 0x20c432d485b83fa 0x217e2ce858490bb 0x1aca430c4af0a2d 0x17e43c648638e32) (w 0xc1c1ca48658bfa 0x21a62ce85c890cf 0x1eda435c5f90f6d 0x14e42b2486d8bfe)))) (q (q (q (w 0x1e0c30087b690df 0x19763e9865c90e3 0x76c3e9c22d04a1 0x1f4e0c087d283b7) (w 0x792439c35308bd 0x135c25e48758302 0x21e624c87a090ef 0x1ed443dc4a70f61)) (q (w 0x21fe23f814890fb 0x22063ab810f0f45 0x220e04181ab03c1 0x221621783bb0831) (w 0x1eca393c6c50e4d 0x85c14a486d90da 0x88c12948878562 0xca42b3488981b2))) (q (q (w 0x1bc630c86f09117 0x1d5c3dc84710f45 0x223e276832e911b 0x1c2c36dc71f0db5) (w 0x224e18583949123 0xa4244ac4d50acd 0x1dca44bc2a90346 0x19142ac4899852e)) (q (w 0x226e38786fa8c8b 0x116022804b0129 0xe5204ac71f0ded 0x82414a46f78612) (w 0x1c2c2e0471f8332 0x227e0138394913b 0x22861158233052d 0x1812451c65d03a9)))))) (q (q (q (q (q (w 0xc31888a58e22 0x6740d288a782d6 0x22ae38c86f89153 0x752456c5650f65) (w 0x9843c348af8346 0x181400148b18f86 0x19642e046058c0e 0x1c6432346078496)) (q (w 0x1d32334c6690cb3 0x19ba3a6c25f04c2 0x16442ee461d8c3a 0x22ce0bb84be8cdf) (w 0x1c5245ac2a50ef9 0x186432f46678cce 0x13c028851c8c33 0x22e61a88396916f))) (q (q (w 0x147245dc49b0f29 0x227245ec04b009a 0x135c2e0489d89ae 0x23062998516917f) (w 0x230e40883511175 0x1dca462c58f0bc9 0xa7c2f448c7841a 0x14cc2f248c98b1e)) (q (w 0x211e23c88469197 0x19140e848cd88be 0x19162f8875f0f9e 0x1be2467c2fd0719) (w 0x147c46246f98cb2 0x163c2f448c58ae6 0x1bcc37048d188d6 0x179246ac66b11a7)))) (q (q (q (w 0x1b4a46bc5eb0476 0x83414746198c32 0x23660d185048da7 0x236e28288d50521) (w 0x196c46ec7190db9 0x147c2c785e691bf 0xa4446a850291c3 0x1bec38786de91ab)) (q (w 0x238e30e828c8df7 0x1b72472c4ed0ac5 0x5dc12346598cb2 0x239e26a84b88dbb) (w 0x17a2346c7110d19 0x17c445f48e9856a 0x23ae29085de917f 0x132a476c2650f19))) (q (q (w 0xf0c23448ef85fe 0x1b4638786d091e3 0xe5a387c5550725 0x1fd2479c551060e) (w 0xfac17347f58aa2 0x84014838e91eb 0x1e241ce872e91ef 0x23e627a85628e5f)) (q (w 0x107a47dc5470bed 0x82412c48fd8612 0x172411b85d091ff 0x240e104829c9203) (w 0x24163c284a70f0d 0x92a462c8c50a01 0x172230cc4bd0c32 0x234c282490789e6))))) (q (q (q (q (w 0x242e00f838e9213 0x742486c5470719 0x62412c490f907a 0x244e0f382da9223) (w 0x245616d823305b1 0x229433d4917840a 0xb5a33dc2df0006 0x153c25848a5845a)) (q (w 0x82c45349198aa6 0x235248ec1751237 0x12942c2491f8346 0x248e11282589243) (w 0x1792492c2250539 0xc8c187492787da 0x122c172848c9253 0x12361f885828917))) (q (q (w 0x1534495c3510719 0x183e307816a925b 0x118a430c54b10c1 0x1632497c46906de) (w 0x8641294931844a 0x189e38c86269267 0x1c762f9871d0b7d 0x218c39049358b22)) (q (w 0x24e62f98447126f 0x24ee19983390cf5 0xd6a49ec4af0b05 0x24fe231845f00a2) (w 0xfca4a0c3750a7d 0x14024a1c413081e 0x13ac2b349458a42 0x189e31386b2928f)))) (q (q (q (w 0xe7c16f88210d35 0xeb41d2867a873f 0xcdc087844a8d37 0x20864a085628d67) (w 0x1b8637086f30d6d 0x1bce19b8507088e 0x2506118823b0529 0x27404c80170061)) (q (w 0x1284183841e802f 0x1fee02887fa8063 0xd0430986730d21 0x14dc28a49498006) (w 0x16124a6c3471297 0x8ac2c3494f844a 0x17324a9c23712a3 0x1841c849558456))) (q (q (w 0x256602b805492af 0xb5a4adc057012d 0x17d41c8495d8582 0x1c8639085f28723) (w 0x1aa238bc7170e32 0x100438cc5f30e4e 0x257e38b85d88e4f 0xb7a4b0c2b305ad)) (q (w 0xb408046838d06 0x1c9e069872692c7 0x17da4b2c4a50a39 0x1ec1c949678a9a) (w 0x1aa636286a892d3 0xa4c4b5c61d0e51 0x9ec16d496d8be6 0x198e33c866292df))))))) (q (q (q (q (q (q (w 0x19e62f982490e52 0x25c620a80270831 0x25ce1c980230719 0x9324bac2a9051d) (w 0xc4420a49778cc6 0x25cc189497992e2 0x940c4497b871a 0x17ca4bec25104a6)) (q (w 0x8c42c647258e4a 0x2606257897f8b06 0x12e23f7c7ef0b81 0x2616252898389ae) (w 0x17da4c3c0ad04a5 0x86c2c249898a96 0x19fc16f498b8b42 0x263606982488cff))) (q (q (w 0x132c2668029061d 0x264618584d2931f 0xa5a4c9c4f70995 0x16742f249958476) (w 0x26663ea8518932f 0x95a4cdc11b0525 0xd1c4bd499d84f2 0x86c2c3499f8a9a)) (q (w 0x129425c49a18b42 0x269608d844a9347 0x105420f80e1087d 0x1a0634082de934f) (w 0x13a24d4c4a50b05 0x64625c84bf0322 0x17324d5c5430bed 0x1b1435c49ad886e)))) (q (q (q (w 0x1b1609684688d73 0x23e24b5c96b0be5 0x2fc1f949af8a86 0x1454029835887e7) (w 0x25ac14749b18a2e 0x26661aa899892d7 0x11224d9c29f05a9 0x44449bc5f3126e)) (q (w 0x26de1598296936b 0x158a4dcc3070829 0x9412849bb89d6 0x127c41c49bd84a6) (w 0x23c624e88f09073 0x1f923fac4a10fe9 0x36c44247e58bfe 0x223e17f888e910b))) (q (q (w 0x21ca441c5551105 0x128447e4873893e 0x1f662aa87d891fb 0x206a3f3c49f0fcd) (w 0xb443e9481b8bfe 0x184630880028fa7 0xa309c6130005 0x182c00146098c12)) (q (w 0xe30680028c17 0x5aa306c63102d5 0x18d40b546318c66 0x18d631b816a8c67) (w 0xb7a0b5c63902d5 0x1ca42f942df8cfa 0x18de38886c68be7 0x18f231cc7110d09))))) (q (q (q (q (w 0x1c44320463d8e22 0x182638986088c83 0xb7a318c7130c61 0x1c2438042df8e26) (w 0x182e384860a8cfb 0x19fa319c7090c65 0x1bb4364467f8e12 0xe37680028d0b)) (q (w 0x1a2231ac6ed0c69 0x1b0c35046898d86 0x184636186108d43 0x184a340c6c30d01) (w 0x17f440c46138ce6 0x76e16881da8ce7 0x1a02361c4990e4d 0xe12363c4250846))) (q (q (w 0x1a54226840302b2 0x1c8c39288630d4a 0x4444ba46c98e42 0x176c16385bc8ddb) (w 0x1bc4424870b0ab2 0x1c0639287210c3e 0x1c82384c01b0311 0xcdc49c471190c6)) (q (w 0x1c9e1ba85648e27 0x1ca61e680b30b09 0x1fa240cc31d0fd1 0x6da49cc4dd09be) (w 0x6dc14e4975809e 0x270630f8674937f 0x218c2ee87db0891 0x1f6e30f87210e2a)))) (q (q (q (w 0x25ea32bc6110cad 0x1a4c1c249c3868a 0x271629c88f88d27 0x1632246c3e50919) (w 0x17da4e3c58507ce 0x1341ae49c98a8a 0x17da4e5c395071a 0x14fc2b149cd8aa2)) (q (w 0x27461558614939f 0x274e17982eb0cf5 0x26a2359c4710d65 0xe8c2c349a98746) (w 0x275e0cf87e893ab 0x2082490c2091241 0xad42f5482189d6 0x26ce12d89b293b3))) (q (q (w 0x118a043c049010d 0x24924edc10b0746 0x1c5c2ee49dd836e 0x278612d82d693bf) (w 0x111c2b984fb0bb1 0x15bc22444fb9092 0x14524f1c5dd0dda 0x96c16a49e58a82)) (q (w 0x27a6010800a93cf 0x15ca406c2091019 0x1a0436b49eb8b1e 0x27b630986d88daf) (w 0x1ba629786810dd1 0xff428088d30d4d 0xeac19b82f1094e 0x1f94448894493df)))))) (q (q (q (q (q (w 0x1fa2448c591094e 0xb6a4f8c52d0a56 0xa7c16b4205840a 0x27d629e85e493e7) (w 0xd444f249f78b52 0x11c408889e293cb 0x43c238844893c7 0x27ee11d85ea93f3)) (q (w 0x107a4fec1e705b1 0x121417349ff8046 0x280e2f58a018906 0x249a502c6150dd5) (w 0x14842ec492787d6 0x105405683d0940f 0x1b9c2974a09883a 0x151427684ca8dcf))) (q (q (w 0x8c414b4a0b8606 0x283e1d18448941b 0xb04508c20105b1 0x285619285629427) (w 0x12ac1d986a10d95 0x1a862a587e08767 0x14523f0c2010acd 0xee42c14a17895e)) (q (w 0x16642dd4a198b46 0x2876070841c9437 0xd6a50fc5a50b09 0xafc16b4a2186e2) (w 0x14d41a585149447 0x289e10082da944b 0x207a1b9c373012d 0xba420e481f8a86)))) (q (q (q (w 0xdb41b285009453 0x28b630a86d89457 0x17da517c3030829 0x16445034a31893a) (w 0x134c19284cc9467 0x28de15a8298946b 0xa5a51cc23712f9 0xdbc4d84a3b8252)) (q (w 0x107251ec4af142e 0x8b414c4a3f861a 0x285420a4a41853a 0x207e194881e942b) (w 0x2852521c2090491 0x28562a18533103e 0xa62522c57b0bcd 0x29260d88a47824a))) (q (q (w 0x26c2525c0b70169 0x2c41e74a45948a 0x147c2b44a4d88ca 0x2946068893a949f) (w 0xa5a529c2f107f9 0x7dc1674a5592ea 0x17742ca89f104ce 0xc0c5044a578bbe)) (q (w 0x13545274a5985c6 0x151427689ce949f 0x14e446b4a5b85c2 0x2c41ad846494bb) (w 0x297e49f83cf0012 0x1c1a530c22504a1 0x11ec1734a638c2a 0xdd42a04a6588fe))))) (q (q (q (q (w 0x61a534c51514cf 0x14e42f24a6b8052 0xe8c19888c494db 0x132a462c46308ca) (w 0x95a535c4cd14d6 0x2082537c2590456 0x10842e648218a8a 0x14d42b14a7184b6)) (q (w 0xebc065840294e7 0x29de29a851494eb 0x10b6218842d05cd 0x263a53cc4ef0995) (w 0xb9a4c7c4cb0646 0xb5a53dc439086e 0xa0416d4a7d857a 0x2a06275890094ff))) (q (q (w 0x117a541c4f11201 0x131412b4a4d949a 0x48c2314a85883a 0x16ac13985ca950f) (w 0x252e1a5894a9513 0x12ca545c63f02f5 0x226c2b94a8d8a96 0x9cc2e645738e46)) (q (w 0x294e1d58a52951f 0x168454747198e32 0x2a461e4858c951f 0x2a4e1ba837108bd) (w 0xa5a54ac46b0bbd 0x87c2c34a97844a 0x122254dc5a11533 0x16744cb85e70576)))) (q (q (q (w 0x1ca63948582953b 0xe3254fc22512f9 0xaa44f14aa1868e 0x29a41728a4c93c7) (w 0x54c22449e593ca 0x1f9e1f187e69547 0xbe2552c3451499 0x16b42e642dd85ba)) (q (w 0xc243ee841c954f 0xb8c2d489068fbb 0x18ac34683409553 0x1a3627581888683) (w 0x2aae2e8827914d5 0x2a924fbc9f705cd 0x8cc2f34aa585ca 0x27961a889e4955b))) (q (q (w 0x11924cac2311329 0x46c0ad4aaf94ca 0xb8c17e8a089563 0xd543ea851c9567) (w 0xfac3f34ab58a9a 0x2ade17f838c8fcf 0x29da2f6c2310bd9 0x2d253bc54d068e)) (q (w 0xb8c2444ab98172 0x7d40fb86149577 0x137c0b984ba957b 0x2afe15a829489bf) (w 0x165a560c27705ad 0x23d2561c6810e0a 0x9ec16b4ac586de 0x2b2612e816a958f)))))))) (q (q (q (q (q (q (q (w 0x160a565c3550725 0x4ac2344acd8b3e 0x13c44e74acf8792 0x267a4e7c54705ce) (w 0x249c173499f85c2 0x10ea568c533103e 0x2a2a21dc2e105ca 0x13b44774a8b831a)) (q (w 0x2b4e313815a91df 0x2aae2fa84eb1555 0x141a340c6810e09 0xf2454341a7834e) (w 0x2a1e1f183d08e0b 0x128420e80ad1371 0x2a40184ad5860e 0xca44c940318162))) (q (q (w 0xbfc53c44cb8996 0x127c4e64a798aa2 0x2b66180839495af 0xa5a56dc3ab07fd) (w 0x187c44e4add8452 0x2b7e3368290913b 0x272a570c20904a1 0x2b8e1708323103e)) (q (w 0xa42572c5a50bcd 0x198c1254ae78c3a 0xb9c1ba856295d3 0x2b8e2a38ae295d7) (w 0xb52576c23705ad 0x8ec2e54aef83ce 0x2bce19484f695e3 0x264a57ac1110891)))) (q (q (q (w 0x213c2de4af7895e 0x94056800a95f3 0x2bf60d7851895f7 0x1daa57fc19903a1) (w 0x12bc28e4b0184d2 0x27064e086729607 0x27c2582c2a90bbd 0x184a583c4e109c6)) (q (w 0x1832584c113022e 0x1842585c1e903da 0x14c2586c1150232 0x7b40b54b0f86d6) (w 0xd1c3ec4b1183d2 0x2c5609482989627 0x160a4abc33112ad 0x78a58bc3ed07c6))) (q (q (w 0x6bc02a4b1980fa 0x2c762578b169637 0xe4a58fc083072d 0xf8c1e64b21893e) (w 0x2c960c581e49647 0x17da593c22d0bd1 0x6e40f24b298942 0x1194058845e9657)) (q (w 0x16261108588965b 0x1a4e178869314a5 0xd62529c21f0529 0xd6628e851706e2) (w 0x2b1a340c6811435 0x4840a54b2f857a 0x29c0a840bb8176 0xcb400b40a7829a))))) (q (q (q (q (w 0x150450b4017813a 0x2cc619482e6942f 0x2cce10f85a10b09 0xa524d4c9a91289) (w 0x52259ac299015e 0xbfc1734b3780ba 0x2cee024800a9673 0x97c42784350e91)) (q (w 0x2cfe0fe8564967b 0xe525a0c16d03c9 0x23fc3b24b438aaa 0x2540e9857902ee) (w 0x25637a86ef0c9e 0x23f237ac2a9123d 0x23aa485c3091216 0x199e15488970cce))) (q (q (w 0x1b7c2f4889b13d5 0x1fc1c74897853e 0x123c47d491f8612 0x123c2fb49eb9176) (w 0x5dc3ae88be968b 0x15442aa87af0ebe 0x39400548bf9176 0x2d2643c8b4781c6)) (q (w 0x123c46e88ab1189 0x1b7c36884ba918b 0xe3c48580869697 0x2402043c55508d2) (w 0x163c2e74b4d89e6 0xc2455a800a969f 0x24ac45d8879091e 0x123c1e283c30966)))) (q (q (q (w 0x204445d854d10f2 0x240e48185789257 0x2d4620a8afb0839 0x4b45a9c12b0015) (w 0x29943ab86670ee6 0x117c3dc810b08d6 0xbf41c388cd08d2 0x17c4247841f11fa)) (q (w 0x151c3d9881110f2 0x15343d885550ebe 0x2a466c8bb168a 0x115c054812d1216) (w 0x204445d8879091e 0x99445f48fd919a 0x1f8c45fc7b70e92 0x10543b28421085a))) (q (q (w 0x11a41a983871692 0x204443c848f125e 0x22ec5a285470f66 0x2a1c3c8cd0182) (w 0xe3c4858b5580f6 0x21e4247840f010e 0x23340548b451176 0x21e1c3881108ae)) (q (w 0x211c3ab86670f71 0x21c20a82fd14ca 0x123c23588fd0ee6 0x1ecc40888790be2) (w 0x1ec42aa875f0a8e 0x42c45d8b450a9a 0x10b445f4087870e 0x1d944b880df0842)))))) (q (q (q (q (q (w 0x117c5a4800b068a 0xe1c054808710e6 0x151c3d988cd0182 0x22ec43c848f168a) (w 0x235c3dc40879022 0x15621c3c51f0a42 0x247c03087cf012a 0x1f5c1c3838f11ee)) (q (w 0x1ed41d185f1091e 0x1d7c22e8409080e 0x153443e87b10aaa 0x21e440880870786) (w 0x25645d85510f5e 0x247c207c1630e61 0x2044043845d091e 0x25421a87491176))) (q (q (w 0x5743ab409590f2 0x12ec0e485028f9f 0x1bc43f588d30ab2 0x1241c748738be2) (w 0x22ec24780950016 0x117443c8407078a 0x11741c68811010e 0x101c40888bb091e)) (q (w 0x119204ac08710f2 0x22fe408848f1186 0x132c21683450719 0x204445d848f0aa2) (w 0x155c0438879080e 0x2d141c58464919b 0x25440888bb091e 0x14040b68b4a8717)))) (q (q (q (w 0xcac3eb83870056 0xd4c173842d0016 0xe2c2328331068a 0x12d446687af10fa) (w 0x123c04a88bf0f62 0xedc1e183c51176 0x21e420484071022 0x27ac3d94095810e)) (q (w 0x203c0054095812a 0x22ec24787dd0726 0x21e44088087078a 0x7c59d4387812a) (w 0xbf420e838b871e 0x21c1e288bb091e 0xe2a407c8791022 0xf1445d848f0826))) (q (q (w 0xe2e43c8811010e 0x140c46a88970f71 0x1d5c28f81a30dea 0x4b4093837b0ee6) (w 0x1074184800b0086 0x1ed41e283a30716 0x203c173810b0ebe 0x15343d883c310fa)) (q (w 0x123c23285510f5e 0x2541c388bb0aaa 0x204443c8087076e 0x23144a287b88613) (w 0x5dc25d86cf11ba 0x1ecc3d7875f10fa 0x151c2a8855509aa 0x643b287dd065e))))) (q (q (q (q (w 0x2c17e841d1692 0xd4c22e87b105ce 0xc2419888c3068a 0xf1445d848f012a) (w 0x21c1e187b5076e 0x2d5204ac8791022 0x21c1e288bb00fe 0x1cc2184c8791022)) (q (w 0x1d5c1c7830902be 0x123c423848105fa 0x21c04a84531176 0x1dca1c3c8791022) (w 0x6640d186fd1206 0x1ed41d1864510e6 0x21f43d8809508aa 0x204404383c31256))) (q (q (w 0x1843af87af10f2 0x58c3a4438b8612 0x13543eb8901086a 0x148418487310716) (w 0x24ac3d883870f72 0x25422988bb0fea 0x58e04388791022 0x17dc0b185470f65)) (q (w 0x1c6a0b1c8bb091e 0x1f5c2908a3310e6 0x151c5a687b30f6e 0xe3c1c982fd080e) (w 0x17c4247875f02c6 0x21f43d8846b0f6a 0x1fd43d783c31256 0x21c04a84531176)))) (q (q (q (w 0xe1c3dc88791022 0x21e45d848f10b2 0xc4204ac0ab0015 0x58e20f84190646) (w 0x1632184c39d0e61 0xf0c4bf43878786 0xe760de88a68717 0x95a2f8c1ab1481)) (q (w 0x61c26946458302 0x19a633482908d9f 0x1d9237ac0b70209 0x154444946fd967a) (w 0x203e15882988e37 0x1412408c1b30a39 0xc1c26948738cb2 0x21f617484be90f3))) (q (q (w 0x29ba449c3070d9d 0xdd424448978312 0x15da45dc5e90bce 0x147c28c48bf841a) (w 0x153456548c38662 0x1906320860c918b 0x73a466c8ab0aed 0x83412348d58c9e)) (q (w 0x219e2a8886691ef 0x23f619483250839 0x28a2481c5431021 0x8c269490b8842) (w 0x15441c940238042 0xf3c1f28464923f 0x5b457046c58d8a 0x18740e7828d1257))))))) (q (q (q (q (q (q (w 0xf941e749718c9e 0x28a60bb87ae93d7 0x23fa565c54715b1 0x239c2e448ff82da) (w 0x2b66191831291cf 0x151c570c4f10ac5 0x8ac59885ca9677 0x14dc11685e69663)) (q (w 0x2d1611585ca967b 0x16742c28b3d1661 0x16742c28955162e 0x145c1b8851c967b) (w 0x2d2e18487949693 0x13ca5abc64b03a9 0x5dc4214b598652 0x28a651487649087))) (q (q (w 0x2725adc0d307fd 0x1b743af4b5d80b6 0x16145ac8b4496bf 0x1449486ce968b) (w 0x4343ab49298366 0x9c00e810096c3 0x6bc005818309a6 0x10f410f822f1252)) (q (w 0x14744c782e10b8e 0x1ca422c849f142e 0x2cf44c4854b080a 0x2c5c2c285830166) (w 0x289459845c7968a 0x26ac2a184050e52 0x16142c18b170b8e 0x24a640a87828b8f)))) (q (q (q (w 0x171c4aa4a17813a 0x150428b45c78b0a 0x238c2f945419692 0x1df24aac2a511c7) (w 0x1244f44b3180ea 0xa6459a81e103be 0x2cd611b858493d3 0x11a25a2c54903bd)) (q (w 0xc2c0154b638166 0x2d9e51a830e96cb 0x13325b4c4af09a5 0x8cc14a4b6b895e) (w 0x2dbe17484d296db 0x14f25b8c3e50799 0x179c0db83750a92 0x8ac5b64b738bd2))) (q (q (w 0x2dd648c858496db 0x12aa5bbc5470acd 0xf1c0b14b798d9a 0x11a4497835a96f7) (w 0x24be0bf825886b7 0x13421acc54f06b1 0x164439c4b7d8a96 0x151425847398e7a)) (q (w 0x16742f34b7f8a86 0x2e0e15882d69703 0x1a6a3f9c21f0fe5 0x14f25c2c3390666) (w 0x179c0d68b8786ea 0x2e2611b8b6d0bd2 0x1ffa1acc1ad06b1 0x163c4ea47ff8a9e))))) (q (q (q (q (w 0x1e5418487b293ab 0x179c5c385e88613 0xb625c5c237170f 0x2e2416b4b8d856a) (w 0x60c0f14b898562 0x78a011c023171f 0x17325c8c01f004a 0x2e562e58b9396b2)) (q (w 0x7040c983691031 0x17ec2ac85db0bb2 0x2e5e09384649033 0x13c14b4b9986ae) (w 0x2e6e118823b1282 0x2e760f1804b0371 0x7c45cfc4d70ab1 0x2e8e2be84b29743))) (q (q (w 0x2c525d2c02f0205 0xad416a4ba78576 0x14cc4fd88ca9753 0x23962a288e49197) (w 0x15942b4854509e9 0x16ac15c85e693f7 0x2eb629985e69757 0x118a5d7c3370895)) (q (w 0x1c1884bb18252 0x17a25d9c3d11412 0x68c2814bb58586 0xca419186a0976f) (w 0x2eee32786ba9773 0xe3a5dec0510269 0x21ac3dc438f8722 0x20de41b87828723)))) (q (q (q (w 0x1c925dfc27704a1 0x1d223f6c4a70fda 0x2f063d087b7084e 0x21d25e1c23104a1) (w 0xc944bc48758aa6 0x12c42c64bc5882a 0x2f2602581de978f 0x16f25e5c54f0bed)) (q (w 0x2f240f148e191c2 0x10c1bc805c9793 0xde60a581510bd6 0x2f36170835d0725) (w 0xb9a5e7c5530bed 0x2f40844bd18b5a 0x2f562d782e697a7 0x2f5e53d827f17a5))) (q (q (w 0x13d4194832d0211 0x28962a18a2497b3 0x26ea42bc54f10ad 0x128447949bb8a8a) (w 0x26e625089b891e7 0x2a824d2c4951349 0x12844674aa18a9a 0x2ee15b80ba919f)) (q (w 0x19ba5edc49f12cd 0x17ec475466f8bf2 0x2d6e24c8b5a91d7 0x21e256dc49115b5) (w 0x39449748798aa2 0x27e624a89f8925f 0x1f72359c4930d65 0x128455947dd8942)))))) (q (q (q (q (q (w 0x126624c8a749567 0x2e8237ec2c50df9 0x124c38c4a758bfe 0x2c962aa8b248e33) (w 0x224a333c5fb0ccd 0x17fc3f848938aa2 0x24d62fc89348fe3 0x270a379c4930de5)) (q (w 0x150c53949c385c2 0x27962a689e494e7 0x1b225d0c5490bed 0x17e4380449b8936) (w 0x3ac00380ec8d93 0x3b624f892c81d7 0x2aca380c547119d 0x17fc51948cf8862))) (q (q (w 0x270e24f89c2925b 0x28f2389c4930e25 0x152c57b4a338a96 0x1a4e24b8692947b) (w 0x1bda4f2c49f13c9 0x17f44aa46f78942 0x27be24b89ee92ab 0x1de305862100ed)) (q (w 0xd72310c23705a9 0x27fa559c05108ae 0x5fc53749ff803e 0x2f760ff856695ef) (w 0x2c825efc4a70975 0x13140c54be186a2 0x2e740ef44c58052 0x2f8e36684ac973b)))) (q (q (q (w 0x10725f2c22d04a5 0x15242b24be78622 0x2fae0c08b9497d3 0x13345f6ca3509ed) (w 0x18c4332826a97df 0x1996250885884d7 0x145c28a80530365 0x139e51684e697e3)) (q (w 0x12d2516c4c70b09 0x135c3e14bf38436 0x2d9c2694bf58f76 0x2fde1a98b2096cf) (w 0x2fe63d18adb0f41 0xcdc2834bfb8f6a 0x2ffe1a8897297fb 0x30064fc86b10bb9))) (q (q (w 0x221a601c0a9052d 0x94a443c2b114aa 0x150c2b24c0581c2 0x30261128b34980f) (w 0x1f1a370c6e10a0d 0x19c23e3c7cb0b22 0x129c4c146718c6a 0x30360ec83929817)) (q (w 0xa5a607c4d70b79 0x27a25b1c12b16c6 0xe3a608c1ad0a9e 0x2c42c64c138992) (w 0x305e24f8468982b 0x221a60cc12908c9 0x7fc0f04887842e 0x85c14e4c1b8a92))))) (q (q (q (q (w 0x1464546851a983b 0x307e054829c951b 0x894530802504a5 0x9410b82529843) (w 0x107c19188f49847 0xe643414c258832 0x246418684d0984f 0xc041c74c298962)) (q (w 0x30ae2a7851c8603 0x942616c33108d1 0x1c5c3374c2f8302 0x27542ee47178bf2) (w 0x1ae438a89d58892 0x16ea618c8090c3e 0x17e44f88b07084a 0x109c06386069867))) (q (q (w 0x834124442784ca 0x202434b83848c0f 0x8e2fa8022986b 0x1d5210cc21904a1) (w 0x21cc4094c37821a 0x1bec2ba48738346 0x83437dc4a7176e 0x30ee2758a6a9873)) (q (w 0x1be62ba86f9039d 0x236a61ec59d0b95 0xcdc3d148db8346 0x46c61b4c3f8f2a) (w 0x2edc46f8246986f 0x237e10684a702ee 0x1b5a535c54514d5 0x654274836707b6)))) (q (q (q (w 0x141c2bc85750636 0x237c0e784bb097e 0x1fac41e84a70346 0x196c455865f11a6) (w 0x196e0bb820d048e 0x179a36bc5431181 0x9f451148c1856a 0x34c061874691bf)) (q (w 0x18660bb86188e8f 0x31060bb80c30e95 0x17ca621c3310a09 0x5dc3df48d591aa) (w 0x1514266476b8ed6 0x31161b4867a8f7f 0xe12623c5fb0e49 0x92a624c2f100ea))) (q (q (w 0xdc1ce4c4b81a6 0x24821cec1d3039e 0x16f432984bb0b1e 0x194e38686170da2) (w 0x2592490c21f143d 0xbc462484bf0662 0x308e611825692cb 0x5aa626c20b0499)) (q (w 0x37c0054c4f831e 0x21c2629c0db18a3 0x1ed262ac8370b56 0x31663dc8c578b4a) (w 0x315462dc0871011 0x2e6c601800a98bb 0x94412980250476 0x1ed262fc231046e))))))))) (q (q (q (q (q (q (q (q (w 0x1d43ca4c618b42 0x11341b2834098c7 0xeac21284230892 0x1e8404387b517f6) (w 0xb5c62e4c658f46 0x163262ec2370476 0xf341d587b51826 0x11ac1f880510892)) (q (w 0x2c02b8151028e 0x5843a4875701b2 0xb5c398878302ca 0x46c0ad806100c6) (w 0x128424f87a10f46 0x30411e823b010e 0x8dc1288253004a 0x147c4304c138462))) (q (q (w 0x68c14487b10bb6 0x1d40ea815b0332 0x17cc30f864f0e2a 0x21c2d287b90722) (w 0x304128816d0b1e 0x218611b823104a6 0x52c240847b0b61 0x56c085810d0eae)) (q (w 0x1e5404384a300ea 0x30411e823b10c2 0x1e5411b823104a6 0x1e8c03a8ab090c3) (w 0x277a558c087093a 0x1e0c62a846b054a 0x4343ab82d70296 0x21c03a815b0216)))) (q (q (q (w 0x8dc11e823b0b1e 0x21842d587b913bf 0x1ae460987951562 0x317c3b98c5d1096) (w 0x8c4129897d0182 0x19e2430c75f046e 0x1d940438c55109e 0x1ed410682d71563)) (q (w 0x8dc11d85a50b56 0x20da609c8610eca 0x277c425880905ae 0x8ec0438c130f72) (w 0x277e3af80c1046e 0x1e0c28681f11159 0x79c3d782d509a6 0x20f40ea81d102ee))) (q (q (w 0x9403a815b0c52 0x664005810b004e 0x250414b8c03036e 0x21c4ef87731736) (w 0x8dc11d82310bea 0x30443087650ebe 0x3194034815a85ab 0xa5c0db810b09f2)) (q (w 0x8343b98b9b1282 0x1aa435c889b0aee 0x21c40487231096 0x1d7c11d82310b1e) (w 0x1edc06088610eca 0x16943da83ab0b56 0x127c3d184a10f42 0x21c2314c2d50f2a))))) (q (q (q (q (w 0x8ec2d5862905ae 0xab46004629846e 0x1ee43d18757111a 0x4241f685b0855b) (w 0x210402d801917ae 0x8ec494814b02a2 0x11ac0758237047a 0xab404387110892)) (q (w 0x1ed41d5878318aa 0xab62c787a30f42 0x1e8c085811b1131 0x16c24343ed893e) (w 0x1d5a2d8c14b028e 0x24a42d8889982c2 0x198c62545b18f06 0x26043d781770be6))) (q (q (w 0x1409a8941036e 0x16c40548841079a 0xab42d085a7109e 0x1d7c11e808718aa) (w 0x12843d088610eca 0x1e541f68629093e 0xb5c118823b05aa 0x2bb2156c2370476)) (q (w 0x83463042d58476 0x16f419084e487db 0x251c3db884f0b7e 0x18543d987af0db2) (w 0x6340f481f102ee 0x17d40e881d503ce 0x193c3c1875f0b1e 0x3154391870d0be6)))) (q (q (q (w 0x21c430876505aa 0x9341f6884e89cb 0x31821f6c7650496 0x82c2548ab10aea) (w 0x5ac30a86110d9a 0x163c0d081a30336 0x5d40b787231136 0x17cc33183ed02ee)) (q (w 0x169e3b28c55010e 0x1ee43da820d12a9 0x16c604385ab0b42 0x213c303867318b1) (w 0x169c27281cb0b62 0x17cc33b866307da 0x21843b2875f010e 0xfb616a8c550f06))) (q (q (w 0x4142d3c1650e91 0x1edc427871d0842 0x8dc11e858f010e 0x31543c182ad10c2) (w 0x1a430845b185aa 0xb3c155816b0c53 0x83c0b781750396 0x198c33b86790496)) (q (w 0x1562420c0870be6 0x1ecc26a86150a5a 0x12a461d84cd0d9a 0x90c3d78575094a) (w 0x17d40e7816d02ee 0x17cc32787650ebe 0x1c8c44d87250de2 0xdb429748ad810e)))))) (q (q (q (q (q (w 0x18542ee85db0dd6 0x22b40f481f1058e 0x139438a884104ba 0x16843dc87b50c3e) (w 0x6dc27c85b10b56 0x1dcc5cd89410332 0x1d7c2c7808707da 0x31543c188610eca)) (q (w 0x1aa45fd42c785aa 0x127406987a087db 0x30c08287488a5f 0x1edc427871d0842) (w 0x8f42c780870b42 0xb5462a82ad046e 0xab64308765058e 0xb2c453816f03a5))) (q (q (w 0x46c0d0819b12d6 0x66414a8773041a 0x1d42f984e50c9e 0x33c3d084a10f2a) (w 0x8c404380c901a6 0x31543c1875f0476 0xb1c29787a305aa 0xab43da88610eca)) (q (w 0xb1e1d588be855b 0x204c3b381770f75 0x17f44e042d583a6 0x16c62908bb689cb) (w 0xb623ddc2030131 0x8942c3484183f6 0x246428881b690c3 0x22fe56f844a915b)))) (q (q (q (w 0x2fba4e0c54d17c1 0x6b45d349df82da 0x2b7e1ab851c9563 0x614576c0dd04ad) (w 0x2f860c189909737 0x176a600c21d052d 0x25a22dac5590b6a 0x1fc38d496986a6)) (q (w 0x30ee0d781e09827 0xd5c03c80571635 0x234c2814b1b824e 0x31761a88b2c98b3) (w 0x2bea632c0851655 0x45c3024c6786a6 0x31ae27585ca98d3 0x1b9a636c5350ac9))) (q (q (w 0x13543df46e78c66 0x148462c8c468f7f 0x2b9e57385f298df 0x1462638c08712a9) (w 0x62a639c535068e 0x2d140f08c758042 0x16344e383cc98ef 0x31ee0fe82d898f3)) (q (w 0x2756424886313a9 0x17ca63ec16d03bd 0x20cc0ad4c7f8bf6 0x320613e85cc9067) (w 0x13b42b34c838b42 0x321e0678604990b 0x216e116822b10b5 0x1c72507ca0f0b0d))))) (q (q (q (q (w 0xa1c33c4c899782 0x32361ed859a9917 0x12a2647c0bd047d 0x13c42b34c918d9a) (w 0x66463e88f69927 0x21c6444c7d8cc6 0x32562ce85e89913 0x303a64bc20d12d5)) (q (w 0x22f45904c0f8bfe 0x13a245ec3511022 0xc6e25d84bf0636 0x193c2728243039d) (w 0x13a64aa85fd0be6 0x1594445837505cd 0x7540ac824c92ab 0x31a60898c6882b3))) (q (q (w 0x1832419c8330525 0x5d40b78c9998d2 0x25b41468159054e 0x17cc30e86630c9e) (w 0x321e0648c8682b3 0x6840ba816f1235 0x9f416b4c9b8336 0x238e0d188e2993b)) (q (w 0x301a64fc16f114d 0x32342bc4ca18a66 0x1c1c2548c8d8aea 0x12a630686150c6e) (w 0x22f2651c4af1679 0x79c0e948bd8a9a 0x18a60378628994b 0x1b2a653c19b039d)))) (q (q (q (w 0x17a2654c4ab0c52 0x96c4f945a38b46 0x25561f589549957 0x2df65be84b5099d) (w 0x1592656c4af16cd 0x68c1464caf83fe 0x2f245c880949963 0x2e460c0864504a2)) (q (w 0x2ab2659c2311729 0x129c2bc4aad846e 0xa145878502996b 0x18ec5ac8c3c961f) (w 0x32541948a0096b3 0x2e4a65bc63b187a 0x2e1a544ca890b56 0x9525c9c5ab045a))) (q (q (w 0x86c50f425582da 0x17041ef85989973 0x281429845998b7a 0x2816198838e8a63) (w 0x1742501c8e51405 0x32ee13c84ef0872 0x129c39088dd0a0d 0x8b41198250997b)) (q (w 0x330617684b8997f 0x204a46cc33711b1 0x2f4a334c1a30cd2 0x7f44be4cc384e2) (w 0x852662c27709d6 0x6ac52342158cae 0x182c312811e8caf 0x1896028838e823f))))))) (q (q (q (q (q (q (w 0x1ed2523c08503c5 0x78c3af4cc793aa 0x79c030816d0396 0x332e05182149993) (w 0xe3a5c7c085171d 0x19c41574ccd85d2 0x19c617888b2855f 0x1eca459c08503c9)) (q (w 0xca421e4ccf8bf6 0x33462e685cb07d6 0x1cfe3a68b010e7d 0x1d0e3a688ed0e85) (w 0x1d362d5827f0b99 0x17aa476c59d0e51 0x2c0650082e70a72 0x179a669c68705f1))) (q (q (w 0x94a15cc2b918be 0xbc43f64c5f84e2 0x295414a4cd582ee 0x335e53d874c94ab) (w 0x2886029850f1441 0x33662fa83570a31 0x308e13c80dd1845 0x283266dc1f11661)) (q (w 0xc4420d4a0d856e 0x337e10b8c5e99bb 0x25aa670c1a11235 0xa240e84ce38412) (w 0x328c25487b48513 0x5dc0b78c9b0f5e 0x1ee40cd87b10eca 0x3844ce4ce58b66)))) (q (q (q (w 0x17424cec16d19ca 0x45433d4ce589d6 0x2bfe57f829899cf 0x29ea674c21f14a9) (w 0x52c0a385cd06ee 0x2f413f82b7141a 0x33ae29c87ba941b 0x37403f818516c9)) (q (w 0x1ec04b4b65805a 0x2f442e64ced80ae 0x2f465eb8a7b005e 0xb0c5e884850bd1) (w 0x5225e8c27f0b56 0x13c42e84cef80b6 0x33ce53d8cf185ce 0x2ef267ac0bd0291))) (q (q (w 0xb9a5dec37b014e 0xbc04e4cf7817e 0x11ec05f814899f3 0x33f605e810099f7) (w 0xde605e82c306f1 0x2f467fc2c30295 0x12045e883789a03 0xbee18b82fa86f3)) (q (w 0xc5e123871f03a9 0x173206bc62301ad 0x10d413c8c050462 0x9c410d8c048c47) (w 0x73c47f82928e3f 0x340e2fa886e91ff 0x2b0a5fdc42117f5 0x87c6474d05863e))))) (q (q (q (q (w 0x1732647c2b7055a 0x34c1568c8f17f6 0x1e843db88090d52 0x28325fdc7b704fe) (w 0x1d5c3db8bfb0252 0x2f4441b4bfb82c2 0x20543db876517f6 0x28325fdc1610eae)) (q (w 0x2224611800b024a 0x5843ab8bfb04f2 0x26f40054a0d8f6e 0x144c52a4bfb8caa) (w 0x18418584d3071e 0x42c090815b0016 0xa7c32a8297052a 0x8240b087570bea))) (q (q (w 0x56c5868b108cab 0x1ebc32a82cf0396 0x312c0b6817502ee 0x19e442586770cc6) (w 0x128c3d188090be6 0x1d9406986010ebe 0xadc14b41cb8f42 0x4a433c82090cab)) (q (w 0x1d9442780d30396 0x1e8450686010b66 0x2a0e5c1610eae 0x323e0928a0d8242) (w 0xadc444821717f5 0x72c0b0875704e2 0xa7c1658afe8397 0x2bfe29987b09113)))) (q (q (q (w 0x932683c025020d 0x2b2412548a39146 0x82c64d815b0c52 0x25ac42586630336) (w 0x17f440485f315ce 0x46c3af8ac9854a 0x34263b2849f0f46 0x2b9c685c2a11235)) (q (w 0x1bc0348c9b02de 0x212c331815b1896 0x213c40485f30cf2 0x34243dc8bd110e2) (w 0x1d7c3b280d3102a 0x127c3d1811b0f42 0x17a2684c1cb0ee6 0x335c2428d0d855a))) (q (q (w 0x94c06c8c789a1f 0xbc26483129a23 0xd5404b851d071e 0x56c005806100ae) (w 0x94412980c101b2 0x9c4264c5f5137a 0x68c104884b0f62 0x2b9c4b588090332)) (q (w 0x46c3af85fd054a 0xa4a28ec49f0f46 0x17cc30e88d51256 0x1f5c4708a749a27) (w 0x2a470c7b70f5e 0x34561138b0306aa 0xeac2bb88d10891 0x12bc68a8d1091a3)))))) (q (q (q (q (q (w 0x23845b288d10f6a 0x1e842fa82c9050a 0x1ec40cc849f0f46 0x256c00548d18346) (w 0x18406e80d901f6 0x68c40988ff1a26 0x23862f9861d0c9e 0x6644688ce30991)) (q (w 0x202435c884b1a26 0x1ec4391889b0e16 0x7c430f86ef11c2 0x127c3d1811b102a) (w 0xb2c57348d184e2 0x179a470c1a311c2 0x23843d88533055a 0x343c43888d10f66))) (q (q (w 0x342440a851d0f72 0x127c3d1811b0ebe 0x147644c81cb0ee6 0x2262468c2c30f71) (w 0x13243d848e19a12 0x212c0cc81a30412 0x20dc4048ae712d6 0xa7c24f87a30236)) (q (w 0x20543af82c304e2 0x72c3b9851d11c2 0x5d464c44c99132 0x74c12e819b0a3b) (w 0x19e2274c4e509d2 0x7a40f68c4b123a 0x198c08b84e9059a 0x1ee42f98ac90c9e)))) (q (q (q (w 0x246a274c0d3106e 0x5d40b782cf03d2 0x56c62581171916 0x19e442586770cc6) (w 0x21c442788090be6 0x13a45e8876501a6 0x1d940b088150eae 0x147c54a44e980ea)) (q (w 0x20bc02b8cd9029a 0x94412b80dd012a 0x74c0cc87b102da 0x238632789711026) (w 0x212c4b5880d02b5 0x17d44b2480d9012 0x23840b68cbe91ff 0xa9427281d304b6))) (q (q (w 0x17cc32787730f72 0x238641b861f0e2a 0x238c48ec92b03a9 0x24ae2f9864f0346) (w 0x33da48ec91d0519 0x29940a6814b00b6 0x72447f87af190a 0x24ac3d8891d0332)) (q (w 0x1d42fa880d0216 0x187432788090d2e 0x79c39287eb0be6 0x364005495b84e2) (w 0x8b402b825312cb 0x2e6c6428a6519ea 0x6640e488ff0f5e 0x24ac48e810b0f62))))) (q (q (q (q (w 0x1a5c03a85f5101a 0x17cc30e864f1012 0x256c0f387250fd6 0x1ecc1388773106e) (w 0x1ee415288e103e2 0x128c3ca84e900ea 0x1e840e587730992 0x5843ab88150ebe)) (q (w 0x23fe14f8d0c91c3 0x25402b82c30299 0x94412b810b01ba 0x74c12d816d101a) (w 0x19dc2408773059e 0x256a48ec5f30c9e 0x24740f887b30586 0xde4240887111fe))) (q (q (w 0x1e54274807511c2 0x72c3b984c90946 0x1d5c40a875f0f42 0xbec1c241cb82c2) (w 0xbee0ad8c870672 0x2744306810b0d16 0xaae03a82ab1112 0x2c342ed852d02d5)) (q (w 0x13ac0ad858f0f66 0x1bf412288250b9a 0xaac167825b109e 0x1c540e9817502de) (w 0x212c34b86770c9e 0xfd440485f30c3e 0x1ebc3dc849d0f46 0x1d9441b80751086)))) (q (q (q (w 0x1d7c0e584a10f2a 0x1d415b83168557 0x5843ab84a10f2a 0xde62528b6e862f) (w 0x17d461f8507070a 0x2c3417d44c98f2a 0x1d45888b0b0d12 0xb3418b817502ee)) (q (w 0x212c34b864f0cc6 0x20dc15588090be6 0x1e5424e87a307ea 0x1d943af81cb0942) (w 0xb3c0de82ae8557 0xa64085815b048a 0x7440e9819902de 0x17cc42586770c9e))) (q (q (w 0x12843ca80751012 0x1d5c41a87650ee6 0x9145e88870848b 0x17540b088150eae) (w 0x280c2648afe848b 0x5dc0e488350f5e 0x58418b875702da 0x1a5c327866311a6)) (q (w 0x213c40485f30e4a 0x340c3f1874d10e2 0x9140f381f10f66 0x12743b282ab0baa) (w 0x72c250879500ea 0x1a32122c7730ebe 0x1ecc08382570036 0x180c21a8279104a)))))))) (q (q (q (q (q (q (q (w 0x337a00dc0e110e2 0x1dcc12281cb01c2 0xaae5de814c848b 0xbee25782ad0b8d) (w 0x1ed218bc84f09c9 0x1ebc18b8c9705f6 0x1ec441b87651086 0x1d43dc82a50cd2)) (q (w 0x91408d84a10f2a 0x1d7c0e5849d0f46 0x139412d880c85f7 0x1e5403a87b9054a) (w 0x12743d1811b0942 0x20dc0e582fb0ebe 0x33c67042fb848a 0x2b2418bcae712d6))) (q (q (w 0x13960f681e9054a 0x1c540d186e70bb5 0x1c5c30f8ae708de 0x1c7c3da44e98b22) (w 0x1d9431187b709d2 0x7c40f481ed09ca 0x20dc3dc82a505f6 0x1e8c122811b0ebe)) (q (w 0x21ca17dc1cb093a 0x2e043d8851f187e 0x68464f44e59946 0x74c06480cf0542) (w 0x193c0ad82cf03a2 0x20242f9884b0cee 0x74a067c765109e 0x193c44d81a3133a)))) (q (q (q (w 0x8342f9872312da 0x1ebc06784e50f6a 0x12843ca80751086 0x175424e87a30236) (w 0x10d43a644e58eca 0x139627284e990e2 0x1ebc296cca30f69 0x1d9442180cf192e)) (q (w 0xa7c27486690f62 0x12843ca807509ca 0x33e24e87a30236 0x193c0e9816d14dd) (w 0x12843ca80750be6 0x1d7c067801b01c2 0x6e17d81cb048a 0x212c0ad82cb062d))) (q (q (w 0x7a408d80751012 0x9c440640cf83da 0x21c406787650596 0x12843ca80750e9a) (w 0x1f8c24e87a30236 0x79c0f887b31a06 0x72c12282fb0036 0x263c555401b8ebe)) (q (w 0xbc444a84bc819f 0x16842e641cb82ee 0x17d4636424584fe 0xc5e10f829685f7) (w 0x1e6a0e5c1e70395 0x41225ec7990a42 0x15e2272c437017e 0x262274c20d0756))))) (q (q (q (q (w 0x2e52311c1e700c2 0x8ac2c246899746 0x1b9e2d08c6a8d1b 0x33e27585f5019d) (w 0x119a136c85104d9 0x172a233c33108d6 0x10d455546fd8b42 0xe9c33d40cf819e)) (q (w 0x20365538cf28e9b 0x75240ac1a31335 0x1b844d248518516 0x2a8c56d46e18346) (w 0xcf422648898756 0x1ac42ec48958232 0x6e00d878291c3 0x2f7a47fc20d1029))) (q (q (w 0x288c00d491d82ee 0x1b9430e88149257 0x228a4adc3370a0e 0x228e3d1852f00ea) (w 0x263e00d827b1255 0x238a4cdc0750f31 0x29524cec20d13e6 0x27ce2e5823b0462)) (q (w 0x1e8c3598b2f0ead 0x1e84390849d10c6 0x1ed43d787b919aa 0x6c3ca87b10eca) (w 0x256a359c98f0ebe 0x228c10681a3094e 0x228e0bb81a3041a 0x193c03a8ca505b5)))) (q (q (q (w 0x27cc26a84bb0daa 0x5dc25388a30ee6 0x1ec43b287b50f5e 0x1acc1c882810f2a) (w 0x1ace3af801b131e 0x228e4ce825b0c0d 0x2b1a4adc2b5158d 0x27ce00d899d8562)) (q (w 0x228a47fc8ff0f69 0x1dcc47f87a30a5e 0x20c439186170036 0x1d943af87b10e42) (w 0x228e00d899d0f6a 0x1322419c10d1065 0x1a5446981d502da 0x1d440a866b107a))) (q (q (w 0x13260d187950882 0x1d459788330ead 0x1e5426487a30a5e 0x13263da820d0346) (w 0xe442fd80cf0f65 0x13243b940cf8f72 0x1d7c00d87b10eca 0x256c06744c98d66)) (q (w 0x12d435988a30992 0x9ec51140cf8036 0x19ae15f8b868993 0x1612359c0250205) (w 0x6a419c22d0476 0x43457348a3965e 0x2cbc1c8829f0eae 0x23fe3b98a7f05b2)))))) (q (q (q (q (q (w 0x1d5c14f810d0cd1 0x9ec597806705ae 0x23fc0f382010e62 0x23fe3b981a30992) (w 0xb5c41984a518dd 0x13243dc801b04f6 0x1dcc0d188ff0f66 0x1e54067875f0036)) (q (w 0x742067c9f30f62 0x9d416d48ff80ea 0x19a45978b6092b7 0xb5c16d829f03ce) (w 0x9d4513873100ce 0x19a444387728cd3 0x19a63d8801b0ebe 0xa7c3dc897118fd))) (q (q (w 0x68c13a82d70992 0x1ec43b9895b03ce 0x1e5433487b30036 0x6c4ce875f019e) (w 0x325c61887b4819f 0x57e0af87568cd3 0x289c4adc731165e 0x19e2537c01b1407)) (q (w 0x66c0ba8611189e 0x74c08b81130516 0x212c327815b03a2 0x128c29788090be6) (w 0x1ecc2fd879500ea 0xa2e3dc87730eca 0x325c3da84af1065 0xa2c24e87a30236)))) (q (q (q (w 0x17ec03a88430f5e 0x1d943b987b90f66 0x79c537892b0f2a 0x33c16b82db053e) (w 0x6c13d801b0ebe 0xa2e15982d8819f 0x9ec00d8b83019d 0x9d450140cf8036)) (q (w 0x74c405815a9257 0x1dcc3ab8075021a 0x5b412980c10f2a 0x9d45978cbf045a) (w 0x79c3af801b019e 0x94c4de89649017 0x9d440582da92cb 0x9d416b801b019e))) (q (q (w 0x9d45c1801b019e 0x2452067c01b019e 0x6c4ad880b8402 0x17ec6718668937b) (w 0x1ecc3d187b91102 0x22344de87650ee6 0x33c24f898f1146 0x19a600d8ac7053e)) (q (w 0x290a451c5a5170d 0x267433449bd81a6 0x57c39846698036 0x278c1048cc6933b) (w 0x20c443188490dda 0x1dca376c7210552 0x220444686ed13e6 0x1e8c3dc8b2f0eae))))) (q (q (q (q (w 0x6c067898f093e 0x17ec49587b2819f 0x19a44c787b9019e 0x9bc16b401b8036) (w 0x19a658b8728819f 0x1bb62a1853317e1 0x1eb24c7c01f1245 0x10724f1c77b0236)) (q (w 0x15c04c49f38996 0x29be4c4897c9407 0x27ca54ac3530fe9 0x319c3fa49f3860e) (w 0x132c4c989b914b2 0x1072265cbef060e 0x15441ca4993860e 0x2a9e0f5816a9547))) (q (q (w 0x1dc63a7810f0ee1 0x24ca135c19704d5 0xa40c4493381b2 0x2296452897c9557) (w 0x2e0a564c52112bd 0xdbc5594aff84ea 0x6e247801a9567 0x22e2247c54b1605)) (q (w 0x8cc5c548b9893e 0x2c462a28c849607 0x31ca3fec54d0ff9 0x15544594b618a9a) (w 0x125624a88949167 0x312244ac0ab1805 0x154c5c84497892e 0x2e462ff8b9e9717)))) (q (q (q (w 0x15925cfc23317c9 0x12844f94ba38a8e 0x2ef62498c3493e7 0x132a248c4911111) (w 0x180c52b44cb8942 0x22e62a688b89113 0x288a249c493175d 0x14843d84a5784de)) (q (w 0x16ec58385da975f 0x1c5c386884908e6 0x164415487230e42 0x1e8c61f869297a3) (w 0x22ac27d46938f2a 0x4a44db44fb90c6 0x300e4c487ae97cb 0x1d2406283ed1011))) (q (q (w 0x1c5a062c7a11782 0x1edc3da87b9111a 0xb5c14f8b2f07db 0x1d5a062c0c504ea) (w 0x322412d815d12c2 0x164457f87b70e92 0x25863db87b50f72 0x29f257fc2b31629)) (q (w 0x24d43ab8b1584b6 0x1ecc3b98bc117a2 0x1ed44b087b70f72 0x30d663181d297a3) (w 0x16f4546818f06a2 0x2b9c6198b070332 0xaf43ab810d08e6 0x176c28f85210f62))))))) (q (q (q (q (q (q (w 0x1ecc3b985910cde 0x1c5438587a10f72 0xa7c392883d0c3e 0x31416b82db03ce) (w 0x1edc5e8827512c2 0xaf43ab40c58f6a 0x24d412d82d702ba 0x1ed43dc8bc10e92)) (q (w 0x316062892b0f6e 0x68c3d8822d14dd 0xac43b985f312e2 0xb6c0f3829f038e) (w 0x3160628ac104ee 0x8b411d8cc50b95 0x295c062427584ee 0x25f451685f6818b))) (q (q (w 0xb4410d823b197e 0x3160e380c5019e 0x2452168c15d0e81 0x88c00540c5818a) (w 0x1d062a98bee88e7 0x6b42a049618302 0xac40674a6f8a9e 0x24540fd899c819f)) (q (w 0x2c1e1378a7c951b 0x316062875f151a 0x1d7c5e8c1fd1229 0x319e0fd89149893) (w 0x76e16b81db0bed 0x9423e7c7cf0e91 0x1a2c17b4c6d842e 0xb6c0ed88a485ef)))) (q (q (q (w 0x68c4b841db84de 0x153c60685188d17 0x20664f88818914b 0x132e2a884cb13e5) (w 0x26242fb8553110d 0xcc41e1845e910f 0x199c46d846b111a 0x1ec4154810d0a42)) (q (w 0x1d3a333c7570ee6 0x266c0e942d185a2 0xb442f9864f0d16 0x26243af84b50996) (w 0x32fc0b6822d180a 0xb6c14f81e71706 0x9bc0ed80c505ae 0x1ee433387b285a3))) (q (q (w 0xb444c488870ebe 0x76c5e781db018a 0x28bc17340c5960e 0x574583875683b7) (w 0x132e49582d18e92 0x40be40c5818a 0x5f631882130c7e 0x312109c2091029)) (q (w 0x66414640c594ae 0x1e461d4631853e 0x73c66d81d48c7f 0x29840ee89408ccf) (w 0x89448c8b751812 0x1a2e0c4892283bb 0x23123a7c3f10b0d 0x49c557488780f6))))) (q (q (q (q (w 0x24ae03c8a02918b 0x250617e883905cd 0x33fa4b8c473052d 0x4024cdc02f1402) (w 0x2dc4cd49f3816e 0x280e0d78ade9337 0x88c14e4a2f8a9e 0x12042314a61835a)) (q (w 0x302615d897095bf 0x2a42606c02f012d 0x153c31f4a91844e 0xb8c1f18be68c7f) (w 0x14c3ea4be787a2 0x30ee03c8c1a8fab 0x2a637c3ab1969 0x1fb43c34a6194c2))) (q (q (w 0x58a3c5c7850f16 0xdc447c4be797ce 0x31ce4e5838d05c2 0x2c9a4c3c0b3130d) (w 0x2bc60a4b278462 0x31fe258897e982b 0x121a642c4a717f9 0x20460d4c89891a)) (q (w 0x24ae0ff892a9917 0x1d3264cc0810729 0x151c4b4474d875e 0x6142a8899092d3) (w 0x1d160b287449323 0x1072651c45d071d 0x151c6394ca58052 0x2409686c498e7)))) (q (q (q (w 0x32d619283108d8b 0x2a662c1f103a5 0x7c42ac4ad595aa 0x335632781d4998f) (w 0x156266cc3530d89 0x114c1c74aef95de 0x336e1f1893e88a7 0x2c92679c68d0b99)) (q (w 0x14cc4d84cf58356 0x181c42e86d299ef 0x33fe043861e90bb 0x1f2a3a1c7430ec5) (w 0x124a681c5ff0bf2 0x17ec3e44d098e22 0x46c2244d0d8bf2 0x103c3a44d0f810e))) (q (q (w 0x344e03a88429a23 0x23aa68ac5a70f05 0x30fc15289a50d62 0x1e0c3d987a30f62) (w 0x346615e8c9c9a2f 0x30c60438ce31861 0x338e17082e3090d 0x11ac68dc11b1861)) (q (w 0x2d5a68ec2a5106e 0x32225abc08702ee 0x322651984af06ea 0x1e8c68ecd1d0f05) (w 0x1e5468487b09a3f 0x46c2358d09810e 0x348e3888d0e9a43 0x1944094d258746)))))) (q (q (q (q (q (w 0x8040fe87310ebe 0x2454693c79503ce 0x30fc4d286bb0c9e 0x34a668f846b0f62) (w 0x56a695c375135d 0xba41c1841b0182 0x269419989390972 0x218c36882a7094a)) (q (w 0xf541f2848d0c5a 0x17cc39087231862 0x1edc3d78d2b090e 0x46c671846b0f2a) (w 0xf566948c89010e 0x284416b82811a21 0x347c2358c31053e 0x21aa1eac3d50236))) (q (q (w 0x347c24583d51a32 0x1c0558cdc87ab 0x216e42d858699bb 0x8042b48a7f002d) (w 0x1e8a00bc37706ea 0x1e1a1eac7b907aa 0x218c6188493054a 0x30c445a80870e42)) (q (w 0x29fe23588b58236 0xaa615481111861 0x346c68fc2a50f05 0x34a61ea846b1a1a) (w 0x5ce13181730495 0xb5a131c3a31a1d 0x112414f83a312a6 0x1c84431846b1862)))) (q (q (q (w 0x34a408d80871a1a 0xe6c444495387aa 0x1c8433b88491863 0xa943c9846b0be6) (w 0x1eac3d48d0d010e 0x254e4a987a29a53 0x177253fcc8914fd 0x338c483858f1a3e)) (q (w 0x11ac53f87211092 0x29fe043895307aa 0x238629088e10925 0x1ac647586b10925) (w 0x29fc2fd85fd0f11 0x84c2c243d587aa 0x1b8435d84a50c3a 0x1b8608d83370926))) (q (q (w 0x1e8c4a98c8307a9 0x340c3e643d58f72 0x11ac4e48d1692a7 0x2ebc3d94a7f9912) (w 0x1e8c41b88b4975f 0x347c41b8d1a916b 0x1e044d78d289a07 0x338c23588b51a3a)) (q (w 0xf541f5848706ea 0x10d468a48b594fe 0x22d61ea88b5135f 0x10d400bc0171a21) (w 0x34842fd886b0f66 0x21ae1f584870f46 0xf5246cc52111b1 0x5a2435c8b510d6))))) (q (q (q (q (w 0x18bc643815b00ca 0x129426f86350c1a 0xa9c19c83a312fe 0x346c08d89a51a1e) (w 0x1c8c431884b0da2 0x1edc3b287211012 0xb143d187950f5e 0x21c1c880c501e2)) (q (w 0x1d7a0b4c137087e 0x1d404c82a783f6 0x212c207815b00c2 0x46c3b280c31012) (w 0xddc583862f810e 0x5c3d94a7f8e92 0x1e8c3ca8a7f0bf6 0x21ac6448169086a))) (q (q (w 0xfac2458ce3090e 0x5a645a846b07aa 0x2554435c1ff1251 0x6c2fa846b1a2e) (w 0xfac0b48ce3087e 0x34a43c048b587aa 0x22d46448d2b1a06 0x122c235843f165e)) (q (w 0xf541f5848719c6 0x12c42e18582916b 0xb5a53fc8210ac6 0xa7c2c38d038456) (w 0x46c47086b10b1e 0x1e543d187b10f66 0x121c1ba8a7f1a2e 0x11ac2fa840507d6)))) (q (q (q (w 0x333c1ea8169116a 0xdd420285f514fe 0xf541f58169090e 0x26bc45a46b1916a) (w 0x1a2412948e187aa 0x17ec317468984ee 0x1e8c3ca87490f66 0x145447080170d12)) (q (w 0x22d421a86b11912 0x121c562837506ee 0x5a42fa840d19c6 0x5e3dc83d507d6) (w 0x68c08882a3117d 0x21c3d88757187e 0xf5644c878282d3 0x10363d88c3f1349))) (q (q (w 0x1032317c1ff03c5 0x21c4344c0870e22 0x1c462fa8cae8d63 0x226605b80db0205) (w 0x1ac63d1846b0d61 0x12bc1ba8a190911 0x349449e48b59466 0x5c2358a330bc2)) (q (w 0xb8455d48e1810e 0x21c4da8756927b 0x11ac4bc83a3136b 0x1ac400b88b5127a) (w 0x98e1318a149467 0x105417489a312fd 0x1ecc3eb8d0f0746 0x1c8c35c86d104c6)))))))))) (q (q (q (q (q (w 0x28044c487af1012 0x1ac400b846b1466 0x98e43887a3010e 0x1c424d1c1f1059d) (w 0x5b401547118a66 0x12ec629830500fa 0x146425281af0016 0x2612182c02f1362)) (q (w 0xc142f0858306fe 0xcc438887b30fae 0x1b4468789a50746 0x6c01788990d72) (w 0x1ebc3a488090e46 0x1edc3c188e102ca 0x1e54438846b0f46 0x17d435882e71252))) (q (q (w 0x98c1ea84850906 0x1a32131c087002e 0xf5450084ef0962 0x98c2ce85c90c76) (w 0x8cc45d4305802e 0xdfe1f2863b0b3a 0x1e0c3d986031a45 0x13c4358c0870f46)) (q (w 0x2f141d1837f1402 0x172423583051312 0xdfe00b82630b3a 0x1c46208822b104d) (w 0x1ec43d186e10f29 0x241c2998aac8dc3 0x167431d893d116a 0x106c1d186b091c3)))) (q (q (q (w 0x238450084f1064a 0x17241bf8711060a 0x11ac131859d0c76 0xafc45d4263802e) (w 0x98c4e484b11432 0x5c131866b002e 0x2e84370875e860b 0xb045c3437f88d6)) (q (w 0x5c131837f060a 0xdfe100899c860b 0x1ac63af81a30f61 0x1e8c043886d1a45) (w 0x343c08d8ad28e23 0x169418248e1810e 0x943674305802e 0x12bc1818a35083a))) (q (q (w 0x21b44da49858a96 0x22d44bc83a30f46 0xc1423589ab127a 0x285417349a5802e) (w 0x28562998543148a 0x1e743cd89830f2d 0x1b4408d815b00ea 0x21c40487231096)) (q (w 0x30417484a50f46 0x1d7c20c841512fe 0xb9c4c28a1510da 0x269424284830582) (w 0xc1400b82631796 0x1e5c1d187108f2f 0x121424182c1142a 0x98c182846b134a))))) (q (q (w 0x26ac4364711802e 0x98c1828711018a 0x5743a44305810e 0x5c26487ce8e23) (w 0xb0463d479784c6 0x13440128186934b 0x17d427683030836 0x33520c3ca0118fe)) (q (w 0x280450586bb1882 0xe8c2bd8d0f11c2 0x61c35886e100ea 0x1e544d2875f0036) (w 0x98c00b846b0eca 0x61e3d18797060a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(11,76171292748756839694975035),(13,14966702233),(17,8523413698176957669511),(24,1040449725315375251),(34,792727552393306248),(59,23575750664013640577925126),(67,95),(74,98416425255046),(83,990895282651816076),(93,120958829699219),(98,9150584965792367902814),(103,12953542839),(107,118477903405421912725274630),(117,117659959230615),(118,129207314800838),(143,27202970889757340920266758),(152,119859250954395),(153,1076465869292830766),(172,316950432457173936011221524522),(175,1277969),(177,69521425950599287017750662),(180,4746623651377054813689110556270639),(181,27112341544),(185,11437526317883373985814),(190,34458149238030388605288487),(195,337600488174583059794940480871840536248379),(200,891425031574052344718489616454),(211,13355924648406880313355),(229,7261699397141120253271839382839343),(237,69823657410009293121011916),(238,1094506113641406639),(258,1080970025790455952),(265,11585361481452877209647),(266,4206118885622919806982),(268,101167352037523),(276,1094477525801844870),(290,136905506881689),(298,828762948696719399),(305,601705660287981833731079405627),(309,3874104517194863181848),(310,4427506839405478608920),(314,9187564022333110149297),(324,91276150149420264703877134),(325,106115422879901),(339,106114751537198),(340,73446966471072129072193565),(341,584374197506482051784547475596),(342,16443498670),(343,4575067281746028724252),(348,139104060137655),(355,111829918476942290041921591),(360,12953510040),(362,747786514375139103323181146126),(366,12027736546106740891654),(367,216059672625224),(379,15052930516600733884422),(381,1085496717779509424),(384,932356187030143111),(386,5030639287668244391348498563973179),(388,16107815056),(395,133603280773274),(397,891425031574052344718489354278),(416,32039633624114613744893962),(428,71032730812578761746538634),(429,70730351788228314701971594),(441,923349533773119624),(444,1071983716048068679),(447,132504104607900),(451,1094498968963571890),(453,133605831172311),(455,113813011087502),(456,16913465473),(462,747734221618217931385371508742),(463,378345254753468432),(473,34458149440711615975153682),(490,1573020),(502,76171477310773165004931132),(505,73752592536779443454320793),(518,104580717454789894321430587),(519,1179673),(531,38690090808156164995727385),(534,136903762043084),(541,136354006221005),(553,8154447284910385840270),(563,986403777450582091),(569,842273747645841542),(570,3431499767861029175324),(581,138553297944732),(582,133605831188693),(583,1094503917571096746),(584,104584701487576381735501911),(585,12765628834750780792858),(586,1558304301049856011),(587,12322888959833657655343),(588,1540294300318351379),(589,38688983926947801589170246),(596,7504798598752878648182125346783272),(606,8855491110951476633678),(610,128106460790951),(612,16980123801),(613,16174817463),(623,13208413748962376736809),(626,9187437916593593720982),(627,4427691511731091505192),(628,111829881506892948957519927),(637,69288605738238080202272175032671887442),(654,17833685192857262804492315),(662,1139547610694869106),(663,122610243788823),(664,4575296993366718644264),(672,9298240007917839073450),(697,4722888963654916227154),(708,1099011914909499539),(716,931043344366755122988932988984),(721,1139544311153205436),(723,1245249),(728,109412398870107956040917039),(730,63145794043468081231188187460934246448),(739,9187577560622870315190),(758,1139540462862303411),(760,102816082509963),(761,28992077918),(770,213856219643910),(771,11437499272096421175318),(772,216055242899462),(773,218254266155014),(774,26038599720),(775,4206118885624664883218),(776,222652312666118),(777,224851335921670),(778,27447885864),(779,3449143),(780,31435871654542306642878486),(781,1292559484488826894),(782,3547451),(783,27717009502),(784,134703127953584),(785,79723988656143),(786,932353984919879819),(787,2842911),(788,222654258888719),(789,213310893555784),(790,3547423),(791,8892402596457726746766),(792,1414234198319259698),(793,26642579496),(794,26911014952),(795,3187043),(796,3187015),(797,1139547611231617208),(798,3186983),(799,1058442681200550027),(800,20065910824),(802,1040432681274695830),(805,20335034462),(806,1139516821147631770),(807,3547439),(809,69955552220664109067963232467118645286),(810,102816283861146),(811,846779546028187787),(812,2973999),(813,2434173912501107104681488659439663),(814,2548015),(817,3547447),(818,14430101679),(819,91281500304216125042147366),(820,9003105606939157668054),(821,1139544862251368641),(822,2842939),(823,14020088512500852293692),(824,108202661326189092844003375),(825,11806479192865622130736),(827,3547457),(828,4722789852024635015190),(829,3099395317538511470598),(830,3252597),(831,218258695880776),(832,62476312257366017395436919340032163912),(833,224306009833544),(834,3285347),(836,70730204155683842242076731),(837,73450729886136376067539078),(838,134156727894201),(841,539804121051369032002596167694),(842,3481935),(843,3514703),(845,27506272503542194532073478),(848,1094503917638443206),(850,3449175),(852,3514711),(856,128654537875499),(857,7969745625102869921927),(860,3514715),(865,576509136654090295),(866,73148203427459771806474379),(867,1824024375511933004),(868,309521584107542002496432750657),(871,71939609680754869359984774),(872,3449191),(873,11585073225236054728730),(875,1139543212648317098),(877,3383659),(878,11437445227251558137903),(883,1121529914053157048),(884,33853944816845430664527916),(886,9335137998015013798062),(888,3481969),(889,32342381650910976496230442),(890,7969822188495894134931),(891,1071974922706862215),(892,287236849347309189185243791398),(893,287236849716500806075570077743),(894,136905507012792),(896,1085485721589465289),(898,8966117539901095518355),(900,126455515504777),(902,3449209),(903,999912930287149198),(904,1245213),(905,4722848418613416312911),(907,4612231017210527318076),(908,38689869442725882091987023),(909,1040453573605965959),(910,4722911482202540408888),(911,133605092679833),(912,27918336094),(913,28186771550),(914,28455207006),(915,1085498366912733360),(916,9003105606939157643476),(919,1080969473349509184),(924,9298248963432396005392),(927,1116992773347090489),(928,9150666051479267565734),(929,9150449851754151936057),(930,113259898847297),(931,117657945169943),(934,34759827421229969580310534),(935,1094496219781808306),(942,1697887849535553558),(949,9150620988537844391975),(952,981886983817609243),(965,4908922549542408554641803662852134),(971,601705660287981833731079110715),(989,8855301942176283476108),(991,1085494518957260905),(995,9298249016208954138736),(999,1278104),(1000,1360113478899417105),(1001,8523265060698026549423),(1002,1071978770997797003),(1003,136354877808745),(1004,999912930287149201),(1005,3793251341227086400811801053454418),(1006,1071975473000079495),(1007,12482994203),(1008,1085498367650832529),(1009,119311441690777),(1010,13872496542763753201752),(1011,1058466323519676623),(1012,378344154973175848),(1013,3481959),(1014,38689869460746878073749542),(1015,4722911475605470642232),(1016,4464634545523806421080),(1017,1094503914685292719),(1018,127008023109834),(1019,8781650092016101015691),(1020,954876934080757899),(1021,1071978770997665931),(1022,1058467972115964046),(1023,1058448728514674830),(1024,11142297321521979711530),(1025,828762948495417479),(1026,8781650092015765217415),(1027,1094478076094898346),(1028,28723642462),(1029,16174817425),(1030,9187564034978500509849),(1031,106115422830746),(1032,71939757254709658328088714),(1033,11142315338119512449038),(1034,11585037213481465954351),(1035,136355079839911),(1036,517290344743221007296047717385400513667112),(1037,13577348635934796931113),(1038,1891538234929102862),(1039,1139543212648243401),(1040,9298280541963685781725),(1041,191870416814152),(1042,1121523864993988761),(1043,1139547611231568050),(1044,9335137999664885547210),(1045,1139513522008596634),(1046,93693927983656080322551830),(1047,120407060603014),(1048,3416379),(1049,16309305533),(1050,103914385932346),(1051,16913006721),(1052,1139531116141191322),(1053,8781690611216795689130),(1054,3481903),(1055,1396217593001721878),(1056,106115489980561),(1057,38689426680315922522431502),(1058,1040432131183337622),(1059,139103053766856),(1060,3416445),(1061,3514655),(1062,1121530462063755417),(1063,136352328237113),(1064,91276076326414622486913038),(1065,1121496924475826326),(1066,8781708627814328426662),(1067,1062978718233223343),(1068,14899863727),(1069,9003105615184957808815),(1070,34758831188952601950634006),(1071,1139547611231699122),(1072,1099011913835569335),(1073,3416411),(1074,136352327803005),(1075,1040453574143369358),(1076,1139547611231748312),(1077,132504037499055),(1078,16644964481),(1079,1139543212849471664),(1080,16644571265),(1081,32644945066125572801159182),(1082,1040432130981970062),(1083,13208413754460270542886),(1084,1040455773166624934),(1085,128650578813027),(1086,1612398074918617126),(1087,8080597228530393317516),(1088,14631010331),(1089,932347939015483531),(1090,999917329071677587),(1091,1058467972115472523),(1092,7708107968796173888456230609363004),(1093,1085498366644265136),(1094,138553096110173),(1095,8892371093803075444872),(1096,309521584070648513799190675530),(1097,69823804979453883109982342),(1098,103366643605651),(1099,1035928531287326854),(1100,7969961800084342595720),(1101,3449203),(1102,38690090848697360352739384),(1103,8781650092012610896007),(1104,12550873242),(1105,1139544312495554748),(1106,71335294326890695084089519),(1107,198180375044898822),(1108,3947814924598514958342),(1109,3416435),(1110,131406874632330),(1111,11142315338119445266446),(1112,9150639008432972570679),(1113,932341341542989959),(1114,5132051339615880605609152222970012),(1115,1071985919098314891),(1116,1058466322848465038),(1117,9335151499467107565724),(1118,8670987648569691291822),(1119,232760536037143348928926007322),(1120,1139544861982597307),(1121,1071985915339841611),(1122,8191340768109532520587),(1123,102262299353139),(1124,139102985822269),(1125,139104396075228),(1126,1878064824006098994),(1127,9187568539678377894089),(1128,12684861564),(1129,3481963),(1130,4722789847626051567654),(1131,16980476124),(1132,896306371543924372040243961903),(1133,32644945066126123295170586),(1134,3416427),(1135,16980582593),(1137,38689574254271261716135983),(1138,132506990731465),(1139,108208048433055081740124230),(1140,1139544860908855483),(1141,14020088508102268911676),(1142,76473745663672971553325268),(1143,8892402627248079364297),(1144,1094495120404332698),(1145,1040449725315760270),(1146,121510599164104),(1147,11437499272096421175334),(1148,9150670558927857172680),(1149,16175055055),(1150,1049460773398061206),(1151,1360130521396797482),(1152,16712007896),(1153,72846451619420630209118346),(1154,8634112159971199967296),(1155,9187577558973267247304),(1156,1914089222441615402),(1157,999917324843294791),(1158,1085489569880162502),(1159,1914056233065988110),(1160,8486326530506415587462),(1161,12953518129),(1162,1581232),(1163,131954348769424),(1164,16040878255),(1165,17833685210871661313736710),(1166,108203104088588605979025455),(1167,1040453573606457486),(1168,139104530219195),(1169,1094477526070509718),(1170,1094477526070542490),(1171,139104060383445),(1172,1573008),(1173,1085463728000999563),(1174,114852565094406983399596124),(1175,968374537145409671),(1176,1094498968359362743),(1177,101167351931027),(1178,4612231017210527285304),(1179,4722789871818260496410),(1180,4464585000429071990828),(1181,27506161805062804009533446),(1182,121510666248348),(1183,70730351792736862400528588),(1184,76472638732920062094139546),(1185,73752592532275843088703636),(1186,13356005721448725102666),(1187,1121528814340202672),(1188,32039412254177976394006534),(1189,9335124487216131956941),(1190,9335124487216131858637),(1191,1099011914909311159),(1192,134156727763129),(1193,1135043461646393468),(1194,1085498366912831664),(1195,1071970524055822351),(1196,61057026490673648194666635),(1197,12953264272),(1198,139101174431901),(1199,4722929496601989464156),(1200,9150666051479267631279),(1201,6789090952341408063623),(1202,828762948696744074),(1203,15772401871),(1204,8892330563055696093323),(1205,4722789854223926706202),(1206,4722789853673566847002),(1207,12953452697),(1208,6936818045460759527558),(1209,1071978770998050951),(1210,128654538793115),(1211,1950088878576943126),(1212,69521425955105635693084872),(1213,71939572769261121202372808),(1214,1035929081647349934),(1215,16309305554),(1216,133606435250386),(1217,13208413754460270772294),(1218,4929207435329477451757677033472174),(1219,116010826260627),(1220,15772475614),(1221,136905506963639),(1222,1396163716999209010),(1223,8965959893569615552647),(1224,1040455772629557383),(1225,8523395679932774998166),(1226,16443203738),(1227,1139547611231781084),(1228,8781713157805322133643),(1229,76470351061902905220145289),(1230,1278096),(1231,8671005664617938149581),(1232,136905506832567),(1233,96718788444595699669467183),(1235,614085362801592058547415859383),(1236,896342341883292443312474710090),(1237,16175161566),(1238,1121530461929537689),(1239,136903762043072),(1240,71939794188743398680805580),(1241,106114683740217),(1242,5755960662333325983803),(1243,869297544366366874),(1244,1040450275608510671),(1245,136905372827879),(1246,1396214296614469687),(1247,8633918497494601515146),(1248,129207314800782),(1249,8781686127410928017613),(1250,76473708761184222754480328),(1251,133605831123122),(1252,16175128798),(1253,71939720343215909902057670),(1254,15503966415),(1255,76171514199766512648708300),(1256,1842040971433844776),(1257,26297235985448724523532298),(1258,69290938346567771454956415572857290778),(1259,32341865070008871686594600),(1260,1139540462862344379),(1261,999920078252826651),(1262,73450877460088965743984778),(1263,9150666055327894224935),(1264,12953550905),(1265,1135026965348057115),(1266,623994928667413969166757707983),(1267,106115489988665),(1268,8781496958631842013354),(1269,1089992620221554834),(1270,198463056855046),(1271,284758853980834210783664201807),(1272,4612194985114302218280),(1273,6789108968389319221384),(1274,9335151511563212128460),(1275,76473745650166570851860680),(1276,1558314196654506013),(1277,1117025214578360496),(1278,12953550897),(1279,999917328870269063),(1280,139103053611165),(1281,8781708649257690849419),(1282,113812742193227),(1283,114852675792886373922201692),(1284,73148203422957272563351750),(1285,1085494518957662409),(1286,842259452384067718),(1287,856728260626398954849586339866),(1288,132504104698001),(1289,1139543209829179537),(1290,344406135513004305246517994179434097770684),(1291,105564928573576),(1293,7627107077052457967525339046019156),(1294,8191327264457341984921),(1295,139104530219186),(1296,130305953980587),(1297,16980123832),(1298,1085496717980950733),(1299,132504104665233),(1300,126456051392551),(1301,1630361895557636173),(1302,9003105614086855344295),(1303,1058470171944280203),(1304,15973703895),(1306,1071983720075436198),(1307,1139516821147566234),(1308,1103508364825346222),(1309,986391685037965469),(1310,74962367014719950362837190),(1311,8523395679932774531207),(1312,12550750362),(1313,1396214294534086678),(1315,8781582520977380917383),(1316,1058449279075721355),(1317,63475173277808086433841299),(1318,73148203431966121018425546),(1319,132502963200105),(1320,225331384385924658206475477010),(1321,133603280773290),(1322,1053945679448522926),(1323,16980123831),(1324,73148535482366097423524041),(1325,1135039612953878729),(1326,139104395952333),(1327,4908922547125590342974219367334092),(1328,71031291808897980798419078),(1329,25031966760),(1330,121510733349021),(1331,138554573168861),(1332,76171182144862937690120394),(1333,8892375605650314936494),(1334,1139544862318362829),(1335,9298240006267967332527),(1336,136905572950073),(1337,132506923630797),(1338,111225640025577860217970735),(1339,1085496717980852429),(1340,1121523315976560841),(1341,136903761952921),(1342,12953518237),(1344,136905372786904),(1345,136905372664009),(1346,576949881964397217394233630870),(1347,1089990971155439762),(1348,9335174029561080250551),(1349,14462706747891402465286),(1350,12953444508),(1351,136905506881719),(1352,1094498968963309715),(1353,1067475172176052429),(1354,1040451924875927691),(1355,1094478076094898330),(1356,134156727763131),(1357,136905506832571),(1358,626472924476854018960980017339),(1359,8966153550553824026798),(1360,1058467972115964102),(1361,1040453573606424718),(1362,73148203431966121018384589),(1363,1819516375153369128),(1364,9335174029561080512725),(1365,126457193283751),(1366,16980476089),(1367,8191340768109532520602),(1368,9335110967618539217053),(1369,128657693171867),(1370,1058470172145868939),(1371,8781690632659353026761),(1372,64383048328715367900954771),(1374,224857711714353),(1375,1139516821147631786),(1376,136902151209143),(1377,4427745561524495286344),(1378,121510599155912),(1379,12953551001),(1380,38690238436166247341867100),(1381,8892330556458223648903),(1382,1121529913046376658),(1383,8966117539350199099539),(1384,1139543212648243404),(1386,8523368657784717525126),(1387,15503941839),(1388,1035947225669755014),(1389,12618090910408166268950),(1390,8965964399367460831366),(1391,9335052420824926757018),(1392,1121528814340243657),(1393,76473450421187801912041673),(1394,139104530301116),(1395,4722789854223926640666),(1396,1950089428668301334),(1397,8892402627797499674824),(1398,828762947891437703),(1399,911182206521640792605990944872),(1400,136904768463032),(1401,136355549880537),(1402,104575551798932480008347677),(1403,100617059221639),(1404,931005870027791523546487750760),(1405,116009685147786),(1406,8781713157803979694219),(1407,986394433816969373),(1408,9335137985368885264541),(1409,139104328958137),(1410,114852675792881974466011165),(1411,12953510045),(1412,224854087524358),(1413,213309618266159),(1414,222657211752454),(1415,60487216347533177735584826015986638892),(1416,132506654941360),(1417,8670969627573977735313),(1418,12953296953),(1419,133605831155925),(1420,8781442908838572466311),(1421,8670956099179688108171),(1422,1094503917571219669),(1423,71939277553795349765021835),(1424,1071977121730609294),(1425,981904030141407378),(1426,69520872399639044158505094),(1427,16980345011),(1428,15973671119),(1429,71939720181062681064751242),(1430,999920078253801619),(1431,12953297049),(1432,927847080649941007),(1433,136905506963643),(1434,133605830893746),(1435,66498447057536491931697290),(1436,1040448076048335047),(1437,1121528814205788361),(1438,1139547611231772898),(1439,1085498367919268015),(1440,1071952929991278631),(1441,999912930018713742),(1442,1085464278964977830),(1443,118209782145162),(1444,1071985919098724522),(1445,13825605745),(1446,1121528264047395016),(1447,1121523865061097589),(1448,8191327264457341853834),(1449,986391133134340230),(1450,932325396946477190),(1451,4722830383870988599310),(1452,9335174031211019157688),(1453,1540279456911474743),(1454,923334691171475592),(1455,11437765008663691845682),(1456,1085496716705767594),(1457,8191340768108727459987),(1458,8523328107792261324935),(1459,71939609680763667063554182),(1460,8966189605742276296870),(1461,8966189605742343676070),(1462,12550873258),(1463,1071983720075149383),(1464,995415378779332754),(1465,76473561178222231981219978),(1466,1099011915781652655),(1467,132506722099376),(1468,224308023312483),(1469,601708380518645410685210747014),(1470,1089998668676251814),(1471,16175194339),(1472,1139547611231781052),(1473,12953542840),(1474,27506272503543844001349638),(1475,1139544862251368636),(1476,1139542660073611439),(1477,1040432681274704047),(1478,139101174456496),(1479,8781690624410935222407),(1480,13577348635934797389872),(1481,1139547611030438067),(1482,1121530463741853880),(1483,8191345281055142944907),(1484,8670969634721742692491),(1485,1040432681274515591),(1486,8781704123664945242278),(1487,12685074582),(1488,16175055023),(1489,132506990534832),(1490,7969898747490334834833),(1491,1139531114798727325),(1492,1139516821147680944),(1493,139104932954299),(1494,1139544862318485692),(1495,131957099831405),(1496,8191345281055680061597),(1497,40213812376413816909377341111314006216),(1498,139104597278877),(1499,13355929156955920621615),(1500,1094503917571219657),(1501,2842927),(1502,4722776353871411855374),(1503,1121502422369714342),(1504,136353804386393),(1505,134702523932838),(1506,70428415494743934782554318),(1507,1094503367748239538),(1508,1071953480082833547),(1509,15772401839),(1510,589330189051624733917454647434),(1511,15503966383),(1512,16174817455),(1513,972878685119127688),(1514,139104664256712),(1515,1121508467938631816),(1516,9150634525729301405844),(1517,15772377295),(1518,1085498367650685073),(1519,13208386729564038815782),(1520,8781690634858376061063),(1521,224308023345251),(1522,986394433817034909),(1523,4908912643605202254936924618899590),(1524,132506990280879),(1525,75264635363083714307678375),(1526,74962256325247209339371686),(1527,9150666055327894225062),(1528,8781713157805590397102),(1529,128658095661235),(1530,9150639029324163661929),(1531,1071977121730117771),(1532,12618554848791562485782),(1533,6936818046012461826194),(1534,13355924648408021327914),(1535,8781708647058667856007),(1536,103366643630227),(1537,15772401766),(1538,968375087236792473),(1539,132506990764208),(1540,76471457997153916479946886),(1541,108203325485551235583762502),(1542,905307647472943244),(1543,13872496542763753201720),(1544,1058449279075877039),(1545,1040453573605990535),(1546,133605830647955),(1547,986403781008244890),(1548,8191345281055143190685),(1549,1085463728873414798),(1550,102816619511962),(1551,842270998262898835),(1552,1094477526137757831),(1553,1121499123834626183),(1554,8191349782456284315798),(1555,1837530776011923528),(1556,70730720759141332610760839),(1557,1058470170803429546),(1558,999919527893614667),(1559,1040432681274720431),(1560,7708107968796173888456231079125052),(1561,7626495532557135621407211531173928),(1562,1360200340385161254),(1563,119857236893723),(1564,287236849716500806075570118703),(1565,1085463728873414795),(1566,1139547611231748280),(1567,119860592730187),(1568,8486186851289478258711),(1569,1630414672786972714),(1570,3431472739662302363654),(1571,233104854622302),(1572,16174817326),(1573,1396163716999208998),(1574,11437247068317056942099),(1575,222105174376487),(1576,968358042658816138),(1577,118207768879242),(1578,16443244673),(1579,16980549746),(1580,1914089222441812010),(1581,3506304),(1582,8670969634721743102099),(1583,100617260572822),(1584,16712114290),(1585,13824811023),(1586,589330188498078278923557355655),(1587,12953444497),(1588,213858971246598),(1589,1121530463808970936),(1590,102816686727334),(1591,111829881547431942942285874),(1592,562985691509047338),(1593,614091105900292574228529144006),(1594,126456052375695),(1595,72846562317888475188551850),(1596,8966135553199758000274),(1598,8782872671039066075995890319286315),(1600,136905573990593),(1601,136905506881729),(1602,109412029908202684592807978),(1603,213858702778378),(1604,76171292811814381706494158),(1605,1085481321395208337),(1606,112443752373287390525800498),(1607,102814874558598),(1608,224307486441571),(1609,1121528814339956912),(1610,1139547611231649980),(1611,38689869402176441069002778),(1612,8781650092015765282961),(1613,2176963526717933445159),(1614,16711688380),(1615,16624464211823905139146758),(1616,139104396075184),(1617,8080624277618901082254),(1618,8191327264455261339783),(1619,11142099159290017587238),(1620,4206317070396749398031),(1621,12952510521),(1622,601710798849972047855851192454),(1623,1085498367919120529),(1624,11585037196439035723823),(1625,1121528264047132851),(1626,1049465170840576134),(1627,9335174031207529119901),(1628,139104530219191),(1629,1121523314298642585),(1630,38689869460746878073782314),(1631,12685074598),(1632,13208337187768711635017),(1633,972878135363313800),(1634,11142342363015744372750),(1635,111225898279994892218802223),(1636,130845172359183),(1637,4206118885623523786758),(1638,113813010628679),(1639,16107184253),(1640,9187577548526832779416),(1641,14462706763836066160646),(1643,139104932692121),(1644,73148203427459772142018699),(1645,579423041886100380633890668748),(1646,569517707998579937309007175827),(1647,102816619372694),(1648,146093549247474162482251366406),(1649,138553297944777),(1650,1121528813870317752),(1651,27506161791550352840015878),(1652,1094503364929478830),(1653,626469296297244442894173061260),(1654,932331444260397192),(1655,8117490716677812420753),(1656,9187564034979037544632),(1657,1121530463943147736),(1658,569514986882342018429739950214),(1659,626470506440742849764356899020),(1660,905320292393558156),(1661,8080633257327412322444),(1662,828748653367836808),(1663,3383424),(1664,1139531662541144217),(1665,12953551027),(1666,4427745561525904638028),(1667,7969822193993452159111),(1668,8634004038394227417114),(1669,160950643402812085549263831046),(1670,136355549028477),(1671,1558296054712647739),(1672,1245328),(1673,38689426680329117131735087),(1674,1573016),(1676,16711688349),(1679,105561505374267),(1683,91282791639395668683743291),(1685,74962293205222907937661128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569185,get4 s2569185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228a20dc8411a21 0x98c3cb81870582 0x14cc5724187802e 0xb04597841a8af7) (w 0x30c0ad46e1802e 0x1d943a4811b00ea 0x212c3ca88e1810e 0x6c043886d1012)) (q (w 0xb042bd86e10ebe 0x1e5c0c387a3002e 0x1e5a0c3c30504c6 0x61e1318187160e) (w 0x61c182c59d1901 0x1e0a0c3c01704c6 0x22d4695416982d2 0x11ac3444263927a))) (q (q (w 0x1ecc44e87ae8af7 0x9a4344881f1772 0x10843db87830e92 0x12143f1808710e2) (w 0x5c0c383d51402 0x22ea134c7a308d6 0x44445f829f0b4a 0x1ec43ab86b1187e)) (q (w 0x61c1f5846b1742 0x6a344c087002e 0x122421f872703fa 0xfac34485f5127a) (w 0x2382344c269030e 0x1d7c3ca840d0c4e 0x12c465c46279742 0x189e23589c90c4e)))) (q (q (q (w 0x222c2068bbb1a4d 0x1f8c17386270bea 0x11ac34484850f62 0x5c134818707d6) (w 0x1034436857a881b 0x2b442428262881b 0x1a042528cc084c7 0xf6c38586d10b06)) (q (w 0x1fc430f87230b1e 0x1ebc3eb83610746 0x11ac45a8489136a 0xfac21085d50ad6) (w 0x98c3d9886d0f6e 0x5c0c3840d0f2a 0x147c57743db810e 0x163c12d86ef0bce))) (q (q (w 0x1f5c3f8889d0c3e 0xb045008bb90f5e 0x98c43687b307b6 0x61c210840d0f6e) (w 0x98e043801704d2 0x9a61608a111a21 0x1f3a131c2630f45 0x28040c38263086a)) (q (w 0x5c0c382630862 0x1f34300878e802f 0x89451c418790ca 0x163c4d44263929e) (w 0x1c84564871311ba 0x329434543db866e 0x21c1ed440d9246 0x15ee686895287b7))))) (q (q (q (q (w 0x2b72313c9f90ea5 0xf943a746818cae 0x21c325468985ce 0x1ac600b87728c97) (w 0x1a02370c1831631 0x7fc3708c8f056e 0x122c2a286b11252 0x1d4e11489be8e9f)) (q (w 0x248a3cbc057036d 0x2832404c18501ca 0x21964038a97009e 0x19e412581751995) (w 0x185c24981530232 0x213c390872310c6 0x11ac3ca87b10eca 0x21c3af88370ad6))) (q (q (w 0x21923a7c74f002e 0x1dcc3a78809056e 0x20843d180170916 0x202638987b08e9f) (w 0x20863b787130eed 0x25fc1d188090f29 0x1d3c258846b030e 0x1ebc68987649013)) (q (w 0x2ccc358488b810e 0x1d3c2588809116b 0xfc442d474f8f46 0x1524393848707ca) (w 0xacc674480983fa 0x1d3c40486b110b7 0x1eec494474f8916 0x1ec41ed87b29013)))) (q (q (q (w 0x61c23587950f72 0x12f428141878e9e 0x1ec225ec79f0f32 0x1adc46984bd0de6) (w 0xa5408581990892 0xadc04384a5052e 0x11ac54d83a30b02 0x60c26944bd8ee6)) (q (w 0x1a0235bc553061a 0x2cca340c657141a 0x1d3c00b8773097a 0x1ee225ec48b030e) (w 0x12f43d146f3975e 0x1dec1ed8778897b 0xf6e2bd876f0eee 0xc340c184f709a1))) (q (q (w 0x154c3b982b30d02 0x1dbc42d83da8edf 0x122c00b846b19c6 0xf6e3d184bd0e9e) (w 0x1dcc3b7c2b31939 0x122c00b84bd07b6 0x15ec235882087b7 0x11240858316897b)) (q (w 0xacc2bd872110c6 0x11ac25e8187010e 0xe8c3a7848b002e 0x1e8c1ed84b112fe) (w 0x12f60d5800a830f 0x15ee4bc857f120d 0x61c1ed84b11169 0xf6e2528810830f)))))) (q (q (q (q (q (w 0x15fe1ba836f10ad 0x121c1f283f11531 0x1ac40c3857f0e9f 0x1e6603a8cc48ef7) (w 0x25e2329c2610ca5 0x91a410c3e507d6 0x1c8c30b86791882 0x215e39f8765010e)) (q (w 0x1e143b187430db9 0x21c391861710ae 0x1ac4695874e8dbb 0x1d0e0c38c8919c6) (w 0xa541d1851112fd 0x195408581410892 0x17dc10f808708d6 0x21c1c8872110c6))) (q (q (w 0x1d3e0c386b10916 0x3405283390429 0x42c64784490896 0x8242b5829f052e) (w 0x7c43d94215810e 0x1e0c39f8215059e 0x1e5436e88630cea 0x21c1c887210c3e)) (q (w 0x11ac3af874f0036 0x1dec358848b002e 0x8563a181871912 0xb5c0858237141d) (w 0x21c159846b052e 0x21c3908863043e 0xe44358848b042a 0x103438f843e842b)))) (q (q (q (w 0x103628c81b1168e 0x19542888141100d 0x98c1ba836f081a 0x338c2458821090e) (w 0x98e11281871912 0x10361f283f110c1 0x1a2c49180211011 0x338c1318d2b0822)) (q (w 0x28e4430848706ee 0x8940c38c89081a 0xacc1378bfa84c7 0x28e443083c704c6) (w 0x1dec6448215044a 0x8560c3848b0d62 0xe8c2c787db0f71 0x20dc4bc89070af6))) (q (q (w 0x5dc3b44263810e 0x26bc13143778f7a 0x1ac410a89ab08d6 0x98e0c38ce31912) (w 0xacc3ca89fd1115 0x10fe66787b88823 0x1ac44d5875f0822 0x322424582631796)) (q (w 0xf9454d4263830e 0x15ee2bf84870823 0x79c2f9864f11fd 0xdbc28c81990e4e) (w 0x1044243808706ea 0x15ec3af88370f2a 0x85413185f50ee6 0x241a208c017030e))))) (q (q (q (q (w 0x338c243842d07e2 0x15fc00d8d148a33 0x5c3b984110a32 0x98c0c38c89042a) (w 0x5c3b786b0802f 0x2a7a00bc2150916 0x1034243857f04e6 0x61c10a8c89002e)) (q (w 0x261200bc7a30d62 0x21c39141879772 0x198c0608a42842b 0xe8c2f98c250b1a) (w 0x98e043846b0e26 0x1ec2208c4d70ca5 0x3452131c7a304c6 0x1c4c1d181db0866))) (q (q (w 0x1e5423587a30f62 0x28044388483090a 0x98a0edc01707aa 0x21c424281db0962) (w 0x1edc3b282610f2a 0x20720edc01707aa 0x5dc0f880750822 0x1d7c0c387af0f66)) (q (w 0x1d940ed8a151796 0x121450087950f6e 0x21c435882bb0906 0x61e3c1801707aa) (w 0x1adc61484ed1145 0x76e15d86810306 0x76e0ed84b11241 0x76c131c01b0b4d)))) (q (q (q (w 0xf5435881871402 0xaec3f941db802e 0x1ac40c381db04c6 0x61e3c1801707aa) (w 0x24da0edc2b5170d 0x7f46744263810e 0xad445182b505b2 0x104600b86b1030e)) (q (w 0x121e490850d1559 0x87c15a8abf05ae 0x5c35881870822 0xdd42168304830f) (w 0x167435883d51182 0x2e1a182c017030e 0xaec21685c909e2 0x14345b644118b3a))) (q (q (w 0x121465b8411167a 0x120c54e82bb1402 0x1ac40c38305090a 0x13c4034187802e) (w 0x24bc0db4305952e 0xaec4328807060a 0x5c358822507aa 0xdd415c4411830e)) (q (w 0x5c0c3840d0912 0x201c2438c208573 0x1ac415c82bb10ca 0x295c0c380170822) (w 0x257200bc187002e 0x20845d9418784b6 0xff215cc01712f2 0x21c0ad43fd810e))))))) (q (q (q (q (q (q (w 0x1036043844a82b7 0x111a208c0870891 0x21c2004447810e 0x100e04384028803) (w 0x11321ffc08707fd 0x21c1c24449810e 0x112e0438934870b 0x1c72226c0870cf1)) (q (w 0x21c3644487810e 0x122e04385f28913 0x1c9228cc0870e41 0x21c4b6457b810e) (w 0x17260438af48aff 0x15ca2f9c0870fd9 0x21c3f84573810e 0x1956043895e8c3f))) (q (q (w 0x25aa33cc0870e2d 0x21c45f46b1810e 0x1b260438c468d6f 0x275236ec08711c5) (w 0x21c0ac4717810e 0x1c760438cbc82b3 0x210a390c08711a9 0x21c5734723810e)) (q (w 0x1c9e0438c968e4b 0xfb239fc0871139 0x21c3f743ed810e 0x13ee04384fa8e87) (w 0x1e2a062c0870189 0x7843af4087810e 0x1da635484008e9f 0x1ada3b7c33710e5)))) (q (q (q (w 0x19b42e446b78222 0xeac31345c98522 0x189e3c8879f0f26 0x522336cbcf09e5) (w 0x2f0c2e6477b80ae 0x128420c478b84e6 0x11ac475479199ba 0x1ef6289838e8f27)) (q (w 0x3a23edc1291839 0x73a074c0050012 0x15144a347ed831e 0x1fc625089928fdf) (w 0x5d40cd81a1114d 0x193c0e981d102de 0x20766068a009013 0x122a421c10b02b5))) (q (q (w 0x1c5242bc15b0c5a 0x21862ef885b99fe 0x33fc33b87151111 0x21962fe82a50916) (w 0x272439c6e1191d 0x27602d814901fe 0x3b2444c1a30afd 0x7cc3e8488b8646)) (q (w 0x227656d87808fa3 0x1122111c223183d 0xa7c3c948b590c6 0x22ee1d582628f27) (w 0x20dc2f28a0107a9 0x180c3d985f515c2 0x21c42d588710f06 0x335c2d348bf906e))))) (q (q (q (q (w 0x1e0c30187b30a72 0x169e4388837117e 0x17da45fc3ab0891 0x23562a388c18b4e) (w 0x180e3d986030f05 0x196c3b248d591aa 0x196e3d787b10f6a 0x1722470cbab106d)) (q (w 0x1d5c1d582a30222 0x26ec4cf41118f6a 0x1d42151cb3b05ce 0x1ed2088c1110d6e) (w 0x68c3d78503094e 0x174a2e4c7730f62 0xa4a35bcc5504fe 0x9cc32d48e38412))) (q (q (w 0x10b424281688cb7 0x1e8c43888d5106e 0x23543ca416988d6 0x441d789ec91ff) (w 0x73c1fe819100da 0x193c35286d11026 0x68c2e486e50dbe 0x180c2ab88710b66)) (q (w 0x1ec43da84a70506 0x64647f87af05e2 0x27bc3da859d0cd1 0x21c421088370f46) (w 0x1b122e4c7a111fe 0x19a60db805380a6 0x1b7e2ce85e114bd 0x21c441b822b10bd)))) (q (q (q (w 0x16cc2e5825b0cb6 0x150c2a2855710e2 0x180c2a4875f16fe 0x14c5b9465b8ee6) (w 0x1b7c52f85e316da 0x235443886030a86 0x1d92029c5a7106e 0xff4355866316be)) (q (w 0x160c4a782090746 0x196c12d805310be 0x20dc2d386df0b96 0x150c438842111aa) (w 0x1e84178854916fe 0x23fc30185450f5e 0x1b7e470887080a7 0x167432d48e180a6))) (q (q (w 0x79c47087730322 0x1e842e480530ad2 0xb8c18a83290862 0x21c4210883705c2) (w 0x1ec42a287af16fe 0x23042a4875f0a86 0x156c32d40538c06 0x180c41b88470bca)) (q (w 0x10b40b48a6c8323 0x21c441b81910b92 0x1ec42a287af16fe 0x180c2a4875f0a86) (w 0x25f43b241918ee6 0x1ed461c86fb0412 0x6442c7859d0b8a 0x1ebc43888370ee6)))))) (q (q (q (q (q (w 0x1d7c2a187b10a8a 0x14c30188c10a92 0x180c2ae86de8323 0x17241f58cda8ab7) (w 0x1b7c29c842d05ce 0x20dc2d380530322 0x1ebc5bf887111aa 0x23042a187b10a8a)) (q (w 0x23b408840538c06 0x68c0b483370f42 0x121423e87730f46 0x1b7c173829f08d6) (w 0x170c19485e70bca 0x2dfc47f88710ad2 0x15243af85430f62 0x14c28f89270c06))) (q (q (w 0x196a029c8371182 0x446301855f0ab6 0x5a60bb820d0df1 0x23040298c550221) (w 0x7140df829080a7 0x64617483848223 0x24fa2adc20d0499 0xf2a2aec5390a66)) (q (w 0xd430243cb9766 0x6d633481b48abf 0x2ed20b2c1650f05 0x13c435b45a798aa) (w 0x180c02988371402 0x169c68a83d510e2 0x1d82029c83707aa 0xb5616a87750e46)))) (q (q (q (w 0x100a2d3c3ab0821 0xd4c60b45c58756 0x180e17784b88b93 0xaa232dc2e11361) (w 0x11c438b42a988e2 0x19a6354840288e3 0x316a35bc85b0bb5 0xfec1c246df80a6)) (q (w 0x14621fdc69702b6 0x125467346f9919a 0x218c237846d0892 0x146438982f305d6) (w 0x161a175c3370936 0xbaa37dc23b045a 0x1d40ad42eb8756 0x56c1c18402906f))) (q (q (w 0xd4460b43838892 0x1f4016809a90b7 0x2306484857a90e3 0xb9a466c027065d) (w 0x8cc57848d5981a 0x1bf613e86fc91c3 0x15ea21ec01b0879 0x17ec35b48ff91a6)) (q (w 0x241e2c786b78a42 0x271c058845b0799 0x87c41982970b1a 0x78463a81de9213) (w 0x24d653d863a924f 0xe4c1ca83451671 0x24f617f80ec926f 0x11224a3c49f1549))))) (q (q (q (q (w 0x254e19b8bfd0ae2 0x2dda4aec1831165 0x90c18d4817902e 0x257e13284868637) (w 0x2db4450853312e9 0xcdc460496b955a 0x115405883cc9183 0x6b4258445587ca)) (q (w 0xcdc224496d852a 0x181c2db82c692eb 0x1aec33180d316b6 0xeac35a889b0d4a) (w 0x1aee1cd8c268d6b 0x1da6178876918b5 0x1952430c2a510c1 0xc8c562497d8b22))) (q (q (w 0x24024c2c393072a 0xf743f448fd91fa 0x16f42df81950642 0x79403c8206832b) (w 0xbac3d443219792 0x269602985189327 0x1de2283c8ff0a0d 0x122a47fc7a90236)) (q (w 0x8342bf49a992ee 0x73e0f881ce935f 0x316a4dac50916e5 0xf5c1da45fb8bf6) (w 0x165a1ebc4010806 0xa9443085db07c2 0x30aa2cbccff0e2a 0x310a4eac355035e)))) (q (q (q (w 0xcac47a49ed8a42 0x51a195c101020a 0x1d41c248f58242 0x143e287838e93df) (w 0x171243dc87b0f5d 0x22743bf45c585e2 0x1ecc3798cc68eff 0xf4244ec0530f06)) (q (w 0x2a1c2e689f987ce 0x24a4092877a93fb 0x2ca400b4a0d87aa 0x1ca2507c5f51462) (w 0x12362468583089e 0x2bea50ac21b18bd 0x1bec258845915fa 0x10fa22cc5f51066))) (q (q (w 0x1ebc3d885f31892 0x280c4b287109433 0x11643da84b31432 0x12743ca87a105e2) (w 0xafc0e385f5093e 0x32fc0b682bd0eae 0x8b41298c2f0f5e 0x2cfc5ca445984de)) (q (w 0xaa41f647118bea 0x11643d187110722 0x8ec3dc8757185e 0xa7c15f82bd045a) (w 0xb5c067826f0ee6 0x66447143ed84de 0x2e4437886c888b3 0x1f4c5ca87af0f6e)))))))) (q (q (q (q (q (q (q (w 0x1ee43d981e70476 0x295c62482db05ae 0x9bc1f6851f038e 0xfb64058d1084df) (w 0x1b9a388c26f0036 0xdc429e46e784e6 0xa5c1c98ab313b2 0x15540d68b870462)) (q (w 0x8ec56047d3856a 0x202e062827717d6 0x8c42e583290cd9 0x3145df82770f16) (w 0x15440c4466d9016 0x2b023c5c5f7004a 0x1e2c062880b997e 0x94c1168ac08f17))) (q (q (w 0x1e543c580c504ee 0x295c21f466d8cda 0x16ac335466d8cda 0x1e2e170835c8b57) (w 0x2012471c8fb0cd9 0x312402c1891556 0x17e43ce49658722 0x9d416d479d818a)) (q (w 0x1e7c3ce82771582 0x9d6471866d14ae 0x9be137801b05a1 0x241c5ca427584ea) (w 0xf1c071841e85a3 0x9c491466d860e 0x844c7479d8052 0x225644a800a91c7)))) (q (q (q (w 0x88c05688ad1261 0x8cc54b42238012 0x1a2a483c22504a6 0x241c60a8919098e) (w 0x894003822304b2 0x12c42888b6c8447 0x96412985f7098e 0x328c63c4259844a)) (q (w 0x96459a44c79262 0x62212cc22504a6 0x8ec65f8b75145a 0x2772288c5f7044a) (w 0x15342a884b1098e 0x1411182250f2a 0x4ca111c8e30f3a 0x88c0e385550e8a))) (q (q (w 0x9d428880dd01ca 0x2cd2072c2590bee 0x201c44a8c21115a 0x17dc12c80e5060a) (w 0x11f44a340e5844a 0x88e03f8aca8267 0x28ea12ccadf07a9 0x127c4b444c78576)) (q (w 0x1a2e2ce85828a23 0x12323a2c54b16d5 0x9c4499448d941e 0x22b62aa8b1e912b) (w 0x1b82471c47d14b9 0x15445c746e18aa6 0x25a652b8052928f 0x20824c7c49f19b1))))) (q (q (q (q (w 0x152463b482185c6 0x2ce059879093b3 0x23f2300c6010ca5 0x153c0f044318862) (w 0x17fc39f4653835a 0x21e02980868bff 0x2ca39fc54319ed 0x17e44be40ab8156)) (q (w 0x17e62fe88608167 0x10c22fec2731511 0xba420144318bea 0x23a422a85868f23) (w 0x40a22ac2b5052e 0x752430c05b0fc6 0x31247ec5050cb2 0x1c46388896512d2))) (q (q (w 0x7e6319865103f1 0x1c44436826f0189 0x9be30d815a818b 0x2e5230dc80b0189) (w 0x31413b8ac10476 0x1d4086826e8c67 0x1d5c5608b9f0182 0x1d7c3b9827714fa)) (q (w 0x186c0b686330302 0x9dc48980c504ea 0x31626580cf018a 0x30c22640cf87aa) (w 0x1d943a487b704ca 0x4c4021815084df 0x46c4ba4043826a 0x9d602481348263)))) (q (q (q (w 0x230213bc0790015 0x1e8c3ca87b10de6 0x5341ea44cb887e 0x1edc3eb8af88c37) (w 0x3452319c86d0f66 0x36c4f94651818a 0x301c28689d88e23 0x244e3f188989017)) (q (w 0x52a4b2c0750f35 0x1d7c11a8c631086 0x345415e884105ae 0x30c0ae840f0eae) (w 0x57662d884b0e92 0x6643b981ad0995 0x78c0f2867303fe 0x5b43dc80611992))) (q (q (w 0x52c15b87729083 0x21040ad810b0236 0x24a41ea80bd0f46 0x2182420c7830496) (w 0xadc3408151005a 0x210e05e801b141e 0xf1c2c3858f0329 0x1c5c370827708de)) (q (w 0x6ec104892703c2 0xa440f3828f0332 0x1dcc33982a50236 0x122c30e870b1086) (w 0x210406087830a32 0x85430b815d0036 0x283c3b28c5b1096 0x19d41ea85f50942)))))) (q (q (q (q (q (w 0x1ee424e87a319fe 0xe443db884f1252 0x1dcc37d87f2832b 0x104415487b10746) (w 0x22343ab88810926 0x57400d8195165e 0x283c3b28c5b0d72 0x1ee41c884a10f2a)) (q (w 0x19420aec49d0f46 0xf520aec15d0e3e 0x17a40cac2c3057e 0x283c0ae85a504ef) (w 0x173413f8d1482bb 0x16842c384051906 0xb5c0b2429182ba 0x8ac116884d0e92))) (q (q (w 0x5760ae85a10522 0xa4600d8b2f1519 0x2132154c0db0169 0x16945da440584fe) (w 0x1c5e021814a8823 0xbc41fe471f8466 0x11944f584688fe7 0x210e4ad8d109083)) (q (w 0x2112430c3531189 0x129425985790412 0x200c005495b8ad6 0x2baa4b4c271112a) (w 0x262c2e343eb87d6 0x7c1c745a18b42 0xc860d7832092eb 0x151c17e87f70e01)))) (q (q (q (w 0x1fde1b684748e03 0x2f1a47ac0b711e9 0x57411383c70cda 0x25f62a68b288cdb) (w 0x2a024ecc8491349 0xfae275854507d6 0x277607082791509 0x27ae17880d30c31)) (q (w 0x40a501c2f11815 0x1dc2507c107046a 0x212c1fd4771986e 0x18403a874e87f7) (w 0x68c392474f8bea 0x1ac038869a9433 0x1b4c46482c6945b 0xf5a464c8ab1062))) (q (q (w 0xfec45a42f385e6 0x1d419b89a50dbe 0xe540268ad4916b 0x2e6a3eec7dd0fea) (w 0x23c400b4a3184f2 0x1c0ae8b7a9467 0x28ee13e8b829473 0x9745858ca70c19)) (q (w 0x6840368b569487 0x295e0668c4c948b 0x29b61b1836b0a01 0x65e0cb818f0975) (w 0x28d253fc4af1829 0x5741818bb916a2 0x168a181c54b095e 0x5742fb45a38906))))) (q (q (q (q (w 0x2a160d188009503 0x1f9e3f3888b05cd 0x2da2445c6970709 0x5745e54a878a96) (w 0x294e1588a529513 0x24d62ce893519a1 0x343a546c27915d9 0xb9a54bc3ab0d6a)) (q (w 0x1aca54ccb1d1772 0x3143c146b3805a 0x2a7e5468650953b 0x2ffa552c0c51251) (w 0x2702555c54d093e 0xf8c0814ab380fe 0x1c740cc87da9577 0x210419887b10f5e))) (q (q (w 0x264406280530252 0x3943da8ab3096a 0x3141ea837d093e 0x272a4c8c007154a) (w 0x7c44f4ab38aaa 0x2db42898300913f 0x1eea560c4b109ea 0x201c2b1812f027e)) (q (w 0xe3c289850b124a 0x1fc0038005018a 0xdf407285f50f3a 0x89463c84b11582) (w 0x1fc4c880071842 0x54c201412f954a 0x1ae43da83ab117e 0xba419886df0d52)))) (q (q (q (w 0x25cc0628547072a 0x1e8c552854700fe 0x4bc00d87a11322 0x80c04d412f8ca2) (w 0x4bc062807f005a 0x1942097c651154a 0x4be552812f16ca 0x37410b8271049d)) (q (w 0x4be097817f0ca2 0x4ba09fc01b1009 0x2a7a097c6511846 0x2a340c2813f02fe) (w 0x151c6598252827f 0x9e45468185027e 0x1aa41ff413f81ba 0x4fe09f8650842f))) (q (q (w 0xf54127c27119f9 0x3740628aa5005a 0x144e1f48aba84a7 0x241a129c2530ca1) (w 0x24c463c80b1015a 0xd5457e4225844a 0x15344cc479d8a9a 0x140418cf4920f)) (q (w 0x1643ea8054924b 0x15603d87fb0692 0x176202cc18317dd 0x1a0c2ca848707ba) (w 0x1c5433a82cf13a2 0x1bbc2ac84e119fe 0x16e440c44e199fe 0x37457b45b984ce))))))) (q (q (q (q (q (q (w 0x204c4008ca88bb3 0x2d5c25547fb8346 0x18340b586370c52 0x16c43fd81eb03de) (w 0x22940d946378346 0x2d841a385350aca 0xf1c2c441b38a8e 0x1fee4a885ce8b13)) (q (w 0x12ca40cc21b18f1 0x194c0fe854114a6 0x1eda452c1ad0a9e 0x109e3b28749084e) (w 0x15b42cbc7070b2d 0x14842818c71157a 0xa9435b86c911a6 0x165e55e85969263))) (q (q (w 0x24c42b68d050ab1 0x234c378850318e2 0xa9435b83e10d92 0x15b629085f906d2) (w 0xda42b6831f13ad 0x1bc4339855904ba 0xf8424586770d92 0x14842fc82a50d6e)) (q (w 0x11b41d287128adb 0x1b2600d88fa8bf3 0x3062498c2b31421 0x152431749518902) (w 0xeb4065838292e7 0x264611588448707 0xf5a4ccc5551931 0xb844e249d78d46)))) (q (q (q (w 0x7760ee85f6938b 0x56a4c8c9910c89 0x152c6564a118236 0x11943c98298951b) (w 0x251428183310332 0x4e433747938a42 0x164435b4a9f8276 0x15262a4875e8d6f)) (q (w 0xc1e2a883070fb9 0x1c823eeca870f69 0x1ed2543c7250596 0x68c0ac4aa5967a) (w 0x834105863682b3 0x15ec0ac864f11a6 0x276c37c41598916 0x2e2231bc20d135e))) (q (q (w 0x8fa4edcb8d03fa 0xad464e423f84fa 0x1ea42ff87aa9577 0x22ec2fb84510f4a) (w 0x1154085846b0f6a 0x21b44748b870a12 0x2ab45b6822b1142 0xb5c12d896b046e)) (q (w 0x2f044ed82b50f42 0x135c21344519576 0x1edc51487af0f66 0x1c843af442790da) (w 0x21b44ef82d903ce 0x14344b5819908a2 0x13c4da89db036e 0x8dc5568b6d1142))))) (q (q (q (q (w 0x2b1c15a82d71576 0x68c3b94451856a 0x28ec02944558f62 0xad45b682d68f4b) (w 0x115402987a50722 0xac402944558332 0x14c06287648f4b 0x25ae06987648f53)) (q (w 0x14a4dac053018a 0xb6402949df9a06 0x277e11689de9577 0x2aec100884300a5) (w 0x34643e74abb80a6 0x2b261c880531583 0x80439882bd02bd 0x2b2414082db00a6))) (q (q (w 0x2b2602983911576 0x17a22c6c58d0f69 0x14e417382bf0b5e 0x2b2e46b85af80a6) (w 0xc9627a832518e5 0xfb2568c2bf00a5 0x1e540e380530d92 0x75432c85028d93)) (q (w 0x100a32cc177094e 0x16942c583a3136a 0x1e8c1c387a105e2 0x1ed432483370d4a) (w 0x5dc32c81d511fa 0x277c22a84b10f5e 0x3143b287b10d92 0x29aa1c3cac900a6)))) (q (q (q (w 0x191c46e8503094a 0x13b42b381e703a2 0x3143d88455038e 0x13b61c3854500a6) (w 0x5b434b8b6f0709 0xcdc28288fd0dc6 0x211c56545678a8a 0x15ac25a85670f46)) (q (w 0x2b243d886c908aa 0x16ba2b3c38709da 0x79c4fd886f0d12 0x140c372864f03a2) (w 0x159c3da8a1f094a 0x11541c3854509da 0x14c46f87b113be 0xab42fb43879592))) (q (q (w 0xab656885450bce 0x163c52a81690ee5 0xab43d784a70bce 0x1d943d889df038e) (w 0x1ed422a81e7018a 0x1d41c3851f15ca 0x2b240298ad10d92 0x2b4431085e682d3)) (q (w 0xe1c28f816900a6 0x5a63648ac900ea 0xe8c25285710b19 0xe1e0b4886c855b) (w 0x14c1c385ab087d 0x1694335416982d2 0x115648a8052870f 0x193c3f581cb03a5)))))) (q (q (q (q (q (w 0x72e0bb86ab0d4e 0x2322276c3a3042d 0x8e4082456788d6 0xbc40e584008473) (w 0x15c641387b48803 0x14a200c0750801 0x14c16b858b84fa 0x1f8420745a58476)) (q (w 0x174c5398a7b0e92 0x16942c581690a86 0xfbc21e440f80a6 0x1dcc3d289ab047e) (w 0x198c1268209041a 0x5a40e38adb0d56 0x162c63587af02ee 0x14c27887a90b4a))) (q (q (w 0x8fe1fa840f0842 0x161c36a820912ed 0x10f425283e30976 0x71c06289ab0b8e) (w 0x31ac3d7817702d2 0x14c3d485a50b16 0xfbe20784f109aa 0x1e8c5ed84010f29)) (q (w 0xfd41f787b5047e 0x1ebc3d481690a86 0x10842d2858b18d6 0xfb61f68052847f) (w 0xfb21f7c0751421 0x1e842d2858b109a 0x57421e423f847e 0x19c0e543ed9356)))) (q (q (q (w 0x289c3ca87f30e62 0x1e8421e82a30756 0x10843d787a90a86 0x28943d187b50a6a) (w 0x13c417283ed0966 0x162c63581c7081e 0x19e02981690b4a 0x19c42680c30e91)) (q (w 0x8fc2d2858b0f52 0x10b453d874680cf 0x17343d4823f00ce 0x288a033c5a50b16) (w 0x14c033843f0b16 0x2c041bf8ca080cf 0x2b442f58bad07e2 0xe44436853300a6))) (q (q (w 0x14cc472816900ce 0x19c43681690722 0x115c20687a28397 0x191c32688630216) (w 0x79c400823117e2 0x17ac6508bad08d6 0x14c0628765038e 0x6640e587af0a66)) (q (w 0x150c41483310dae 0x5a4033839110da 0x8fc15a86ec847f 0x21b40b481c700a6) (w 0xe4211fc0670722 0x2b940298067057e 0x14cc0e5823f0966 0x5a4033886d0722))))) (q (q (q (q (w 0x162c55d886c80cf 0x14c15f805305ae 0x72e2c287b482d3 0x10fa11fccf30f69) (w 0x19c3af81fd02d2 0x2512029c45500a6 0x15ca033c8eb08ce 0x234c28087130bae)) (q (w 0x5a602983370af6 0x1e220feca390f69 0xa8e3c787870d6e 0xb3c13389f10b69) (w 0x99e3418abd00a6 0xbea000c00105e5 0x20b40ad42f383fe 0x7840ef806102da))) (q (q (w 0x128a17dc5f50332 0x62a1bfc01b0102 0x17d441d43918d66 0x100602989a287db) (w 0x14c3e089930f95 0x10b65fa87c0881f 0x14c1d585910ae5 0x46c152828e887b)) (q (w 0x11bc2958654887f 0xce4224445580a6 0x4541c144578232 0x119e03c89588707) (w 0x26bc10681cd1351 0x12bc2d041cd80a6 0xf0e1e187b489e3 0x1ed210dc21b0f69)))) (q (q (q (w 0x8843da421f843e 0x14ae2c187b48443 0x1ed22c1c5870f69 0x8a43da44af895e) (w 0x12d62b584b48453 0x1ed22bec57d0f69 0x14c16745818b02 0xf462b583d0859f)) (q (w 0x16fa2c2c59d0f69 0x14c2e0458780a6 0x167602985ba8b17 0x1ed22d0c0530b79) (w 0xef43da43b98772 0xf061e087b4877b 0xf4a1e7c56b079d 0xf243da43d38ad6))) (q (q (w 0xf1e1e387b48793 0x15622d2c0530bbd 0x14c2ed455980a6 0x16be02985dc8b57) (w 0x1ed22cfc59f0f69 0x23c43da4227844e 0x12ce2b584b28b6b 0x11322ddc97f0f69)) (q (w 0x265c3da444d80a6 0x16fe49187b48b7b 0x1b0a2e0c9a10f69 0x15ac50445db80a6) (w 0x177e35087b48bbb 0x33fa24dc0530935 0x14c24345e780a6 0x122e029848a890f))))))))) (q (q (q (q (q (q (q (q (w 0x146210ac0530429 0x14c62d451980a6 0x15ee029857a8c43 0x286a32ac0530e25) (w 0x14c2bf465980a6 0x19ae4e387b48aff 0x297a344c56b14b1 0x15ac52646a18ad6)) (q (w 0x1aae39487b48d4f 0x1ed2361ca8f0f69 0x14c38c46c9959e 0x1b5e51e87b48dab) (w 0x233a371cb170f69 0x15ac4f246ed8ad6 0x1c1638287b48e27 0x1ed21c5c38b0f69))) (q (q (w 0x2ccc3da45c78b8e 0x17ce02985f28e33 0x1ed22b9c0530ae5 0x2dd43da472990be) (w 0x1ce62b587388e8f 0x1ed23d2c56b0f8d 0x201c3da47a9929e 0x1f865c087b48f8f)) (q (w 0x1ed2403cc3d0f69 0x14c35848279536 0x20a649087b48d63 0x1b7241dc0531779) (w 0x32543da46dd80a6 0x18ee31d87b490bf 0x1ed2436ccb70f69 0x262c3da486f96b2)))) (q (q (q (w 0x233e63c87b49193 0x1ed22ccc0530b31 0x14c38e448f891e 0x1c8602987208e3b) (w 0x1c92391c0530e45 0x1a343da472580a6 0x20ce41987b48d1b 0x1ed2393c0530e4d)) (q (w 0x14c3a148a39146 0x23c60298b048e87 0x21a27dc05309f5 0x2a443da40878ad6) (w 0x24862b58be691fb 0x263a362c56b0d89 0x5c3da49238ad6 0x1a0634087b4802f))) (q (q (w 0x1ed24a2c05316ad 0xc5c3da4305860a 0x180630087b4862f 0x1ed2131c05304c5) (w 0x14c45d47538ea6 0x253e2b58b7c9177 0xb520dac56b0369 0x15ac1e542d580a6)) (q (w 0x23b647687b48797 0x1ed2345c68b0f69 0x320c3da486990d2 0x242648487b492b3) (w 0x26ba325c0530c95 0x1d143da497f80a6 0x1da602987688e8b 0x1ed2175c05305d5))))) (q (q (q (q (w 0x14c28346fd8dfa 0x230602988c08a0f 0x215a37dc6fb0f69 0x3943da485780a6) (w 0x1b9e37387b481cb 0x27f2246c48d0f69 0x14c238498b8ad6 0x15ac09944718f6a)) (q (w 0x1be602986f88267 0x1ed24c7c56b13f1 0x15ac4204993959a 0x210651987b48ad7) (w 0x2222208c4110f69 0x14c503488980a6 0x257e029895e932f 0x1ed2137c05304dd))) (q (q (w 0x19b43da415d82ba 0x26860298a448cdb 0x1ed24d1ca810f69 0xc0c3da45a38b46) (w 0x24d649a87b48607 0x1ed24d4ca530f69 0x20643da45898b12 0x26be0298a189033)) (q (w 0x1ed24daca7f0f69 0x14c68449c79532 0x15b6029856c93bf 0x1ed24f2ca890f69) (w 0x14c27047fb8ff6 0x165e029859689c3 0x17e2112c2250f69 0x7743da45f980a6)))) (q (q (q (w 0x27c654687b483bb 0x5624fcc053150d 0x14c31b415980a6 0x18de57287b480a7) (w 0x1ed21c3c3870f69 0x28543da4245848a 0x26064c087b493fb 0x1e1a278c4f10f69)) (q (w 0x1ed63c0876d102a 0x168240ac6170429 0x10842e74a078b22 0x2846106844c9413) (w 0x17ac2f4853917a9 0x15ec2538c58942b 0x286e2f386749433 0x29e05381350299))) (q (q (w 0x1d8209ac4d717bd 0x1d863bb8775123a 0x1e143c3891d0ec5 0x287e10688888ec7) (w 0x16aa513c07102b5 0x1fde2c8866f0fee 0x2b6c519c6a50429 0x28f607f80969473)) (q (w 0x160a522c2c1158d 0x12bc2464a4d8412 0x29661d1852a94a7 0x29ba52fc1ff1925) (w 0x1bbc2ac4a6b895e 0x14fc1b8838e94e7 0x78c5bb8ba3098a 0x15ea1b8c5550102)))))) (q (q (q (q (q (w 0x43439344c58fd6 0x2a06303877294ff 0x1c8a543c3ab0df1 0x131425d406380c6) (w 0x1b6418d8c8c8977 0x97431a86150e06 0x1b6642189288637 0x1e8421080c11471)) (q (w 0x18dc3888bd313e6 0x1c46161802f155a 0x19563ca86550f61 0xe8c1d582210b05) (w 0x1c4429985e10caa 0x1e8424087a308d6 0x24a4500802f1226 0xe3a32ac4851a2a))) (q (q (w 0xc8e571832306fe 0x18be00d837f0c5d 0xe4c192809116ed 0xe4405481470c5e) (w 0xc8c507888f1986 0x14cc2f1835d17ae 0x244c05b84810012 0x28042a38485005e)) (q (w 0x2cec5568bd88647 0x151c19188e50ac6 0x345405b89291402 0x9ec19543238caa) (w 0x2dc0a380a9064b 0xb045098d1100ba 0x2a600484850646 0xc8e1008cf905cd)))) (q (q (q (w 0x27ea195ca970b05 0x80446f82e10a72 0x114419587728723 0xc9404a80db0f42) (w 0xfc423c87a30f6e 0x1f3c19180b907ca 0xe4402f800708d6 0x1d9446f8009133a)) (q (w 0x25605483d5018a 0x2a613d802d0211 0x2674100896f0f9d 0x51a191c3d50173) (w 0x29141914325817a 0xcac13483228657 0x15c628810284d3 0x323c13a432b8286))) (q (q (w 0x2f4507814701be 0x1204195881d0586 0xb9c4948d15005e 0xc8c2418485012a) (w 0x1584466432b84d2 0x283c5e98aad01de 0xc8c01780951986 0xfc600f800a8723)) (q (w 0x26c0a180570206 0xbc1958391142e 0x25417389291a2a 0x9a41918483090a) (w 0x178434986aa8207 0x2ddc25887af00c2 0x1084588809b0ad2 0x160a0a1c81f0652))))) (q (q (q (q (w 0x46c62b8773043e 0x1aa435c89df0922 0x7fc00d86df15c6 0x2c8c3d887a10286) (w 0x40c210881f0866 0x34543d182e7005e 0x25423582691252 0xc8c24284810906)) (q (w 0x14342848bee812b 0x50e11a82d68207 0x1d7c11ac1cd10ad 0x1dcc160811b0836) (w 0x9a62408d150f46 0x5b4514810303b5 0x92c64e8aad046e 0x122c12d8b6d0cc6))) (q (q (w 0x254061826905ae 0xb0420d875f0eca 0x1d243e78d15018a 0x76e08d82628207) (w 0x74a134c10b028d 0x321c306816f03de 0x13241ea432382ae 0x163c52641038206)) (q (w 0xe9c1f085728653 0xe4618f86028657 0x21c404c80570015 0x2d0412343a783fe) (w 0x1b4c4bf82c90332 0x146441882150c2e 0x8bc0a5441b841a 0x31c303422f852e)))) (q (q (q (w 0x12d223cc7650ee6 0x154c5f04491835a 0x142633486208993 0x12464ae84910991) (w 0x1e3229cca1b059d 0x212428c42a38546 0x148450c456191d6 0x17860df81a88ac7)) (q (w 0x18a2f1c8590ebd 0x2d54494406383e6 0x180e51983fe83e7 0x128438087f91219) (w 0x19a603d838e8cab 0x227a349c0e10ca1 0x37400546d3893e 0x3140568d150e03))) (q (q (w 0xd4c0f9838e8e23 0x5223fcc005018a 0x7cc49480570c4a 0x189606283d5000a) (w 0x14602380510291 0x2dc41e683e90c49 0x1a4c38886258ff2 0xe8c2844693815a)) (q (w 0x3043d082e90e23 0x3ba349c6930826 0x1b4e34980ad0da6 0x1cac399891d0e69) (w 0x1cce0db8a408e57 0x127c2328345166d 0x3dc102445388a6 0x3dc651845281ef))))))) (q (q (q (q (q (q (w 0x140758929133a 0x7c01385470aaa 0x1a4c36980ad01de 0x2a6054820281ef) (w 0x30405484210c05 0x3bc07587a10746 0xd1402f80bd015a 0x3dc1c780970136)) (q (w 0x9c00c800501d6 0x151c05680ef003e 0x17e34986d30aaa 0x227a054c4b11211) (w 0x3de01285470c5e 0x1a4c056889f01dd 0x1d94514824c840b 0x19ac24582090cc6))) (q (q (w 0x15442a6875f0962 0x2a463244538aaa 0x1a3408440a9800a 0x13dc26880a90f7a) (w 0x81400d88b3048a 0xf9c36c80f708a6 0xf341e982e307d2 0x6400f805f1646)) (q (w 0x3bc0758025004e 0x7e34980ad0182 0x2b41f8405f92fa 0x7c209838f0153) (w 0x15cc5a7873a81d7 0x1cac253813509aa 0x85436880630e6a 0x198c0bb883f02ee)))) (q (q (q (w 0x1ecc3d787650916 0x19a4456875f1126 0x30448680eb000a 0x102425086930746) (w 0x7c1e184b50826 0x9943b540eb80be 0x5dc2c7874b0b9a 0x181c126857704b6)) (q (w 0xcbc26a8761041a 0x1d7c005801901be 0x2a41ca85550e66 0x1d9433186d11136) (w 0xe8c060848b042a 0x104c20484a1015a 0xedc1a282e708ba 0x3ac1a98afb10f2))) (q (q (w 0xf0c349805f096a 0x1441ea40a9803e 0x144020838e81d7 0x7343b940418292) (w 0x1043b8815b00a3 0x1443b240f78eca 0x212c07b810b02b6 0x304559875f0c42)) (q (w 0x17741f283e905ca 0x2a425084090826 0x146349805f003e 0x3de1ae89750015) (w 0x177417280ad00a2 0x2a425084090826 0x3da028c05f003e 0x104c2ee82e5015a))))) (q (q (q (q (w 0x7c05484a10812 0x49402040f780be 0x1ec50284468083 0x1044ce87a3111a) (w 0x188435c8a0d11d2 0xfa41f2805101ee 0x2b41d185dd131e 0x2a420984090942)) (q (w 0x56439e4041803e 0x2d0a028c72d0e6a 0x61c02840f78106 0x1ecc0bb80630496) (w 0x267407b875f0f5e 0x18e24586631252 0x19a41a4804711a9 0xc1c031804780f6))) (q (q (w 0x17c20484a10182 0x104c02083b90caa 0x2b400280e7003e 0xc5a031c6930eca) (w 0x24a44ce82b3024a 0x14073804700c6 0xee42098693015a 0x3442020c01f0082)) (q (w 0x104056800b01be 0x640054063803e 0x2b41c7835d06e6 0x17c02080a90826) (w 0x2b41f8801f00c6 0x333428440198082 0x1061e88016803f 0x17e2d085910f71)))) (q (q (q (w 0x106172847f0081 0x1dca031c5e70ddd 0x135415886fd14fe 0x79c14f87570ab2) (w 0x9f416d82d714fa 0x3143b286f300c6 0x231a031c8df0f66 0x3143b2838713b6)) (q (w 0x2b63a087ae8153 0x39e25a8591181e 0x3de0ef81fb1a21 0x1ecc0f38b910159) (w 0x140c25289150f6e 0x39c3a380f70332 0x5b405487b90de6 0x185c37788dd0496))) (q (q (w 0x179c28c826f0e1a 0x8ac3a480c3042a 0x1ecc3b2827b046e 0x18c3db80c50f62) (w 0x163c295406384b6 0xb6c0fd86d88153 0x2e42031c063015b 0x2f4403140e783ce)) (q (w 0xb244de829680c7 0x213c4c640f7853e 0x61e23e89348213 0x8241ff83a30ae1) (w 0x31c310844d0d52 0x816069844c839b 0x2b6211bc93d14c9 0x643f8427d880e)))))) (q (q (q (q (q (w 0x34c28442e59372 0x40e2408102860f 0xd26257882914d5 0x25c21aec6e30d55) (w 0x2d4c53043b79492 0x1e0a1e9c17f145e 0x30021f3c7b908a2 0x163c53843f1856e)) (q (w 0x102637c844d1472 0x128a209c2b7062d 0xadc3e3445382ba 0x62e0c587fe88bb) (w 0xb9a1ddc3bb1571 0x17d442a43c18782 0xd760ae835c88fb 0x70c0f881ed0a61))) (q (q (w 0x15de4e486d68387 0x6142bb85c30b8d 0xc3418185df0fba 0x12bc0ae8005147e) (w 0xc0e2a589a2830b 0x1b6039806d0c09 0x1ce14c83f10979 0x137425c83190b39)) (q (w 0x112401a8c44897b 0x108c49d883b088e 0x1ab226ec3ab084a 0x10ac1c284490abe) (w 0xf242dd442b9276 0x12bc02c8a2f0016 0xc343ee455f8bea 0x1842012c185004a)))) (q (q (q (w 0x26341268c4f02f2 0x192c409418581a6 0x170e03088ae8aef 0xb4a2e3c29f0519) (w 0x30220efc1df0c62 0x180e00480070242 0x214a318c96510ad 0x122a325c0d9044e)) (q (w 0xca4226465595d2 0x5744844329890e 0x1a362aa8a468cd7 0x162349c80b0961) (w 0x153c19040598aa6 0x18be2fa862e8643 0x1aae062812707a9 0x218402b8327012d))) (q (q (w 0x24a41ea862503e6 0x16d40628009000a 0x1aac1a9849f08d2 0x1aae2a38bf68c4b) (w 0xd4c004849f0ad5 0x11a400c88968d5b 0x1b4e1a98005093e 0xd4c24f80830e1d)) (q (w 0x1b4e09386d28daf 0x33c09386ad0c49 0x33c36b86d30fea 0x14439b462586a6) (w 0xbf44a0886102be 0xf9436b875f071e 0x27043b280090ad6 0x151c24f846508d2))))) (q (q (q (q (w 0x14631283531642 0x1f220afc7d10f49 0x1cea0afc15f0fa2 0xe3a0afc15f0e72) (w 0x57c2188b4d080e 0x642a386d70ebe 0x122c32780090ad6 0x127c2348b210aa2)) (q (w 0x15e4104864d06a6 0x29040cc887b0ae6 0x270410a889b00a2 0x2c842a883a31252) (w 0x1461a9849f08d2 0x1e843b280d3003d 0x18941d180510786 0x7e1a9849f08d2))) (q (q (w 0x1ee43ab88f10ee5 0x11ac53288470de6 0x7c28885e70e2a 0xd4c24f84651382) (w 0x9ec11c82d680a3 0xe3c13e83d50f9e 0x144491886111e6 0x1424f85c90032)) (q (w 0xbf42b5405186a6 0x2424f80510cd2 0x1422028c01f06a6 0xba43d083a312d6) (w 0x14433485b508d2 0x18941a9849f003e 0x344413d8106803f 0x2b6431280ef03e6)))) (q (q (q (w 0x141898009064e 0x2182028c01f00f6 0x243448b415f893e 0x24002849f03e6) (w 0x7c03d86d706a6 0x2adc0af405180a2 0x127c0288551133a 0x14600f807b06a6)) (q (w 0x193c16a81e712dd 0x2a5425988bd0916 0x140f98d11101e 0x18436b875f0012) (w 0x16d400f804b00f6 0x7e312835300a2 0x14600f80491381 0x57e00f80490d55))) (q (q (w 0x184c26c82f70be5 0x1de43ba876102ee 0x19a44ce4239943e 0x16ec1d1850905d2) (w 0xd4c1c587a101a6 0x1443b284b1024e 0x1dca17bc625003e 0x1d943d080d3046a)) (q (w 0x189436b875f0216 0xbf600f812d05ee 0x8e41f2c20f0499 0x1dd43bb806f02ee) (w 0x122c331823510ae 0xc8a11cc2150da2 0x8e40ab82d503d6 0x122c32782fd07ea)))))))) (q (q (q (q (q (q (q (w 0x57c3b287b305ee 0x1894019837d00a2 0x4b408586d70ebe 0x7c024891f003e) (w 0x2a00fc49f06a6 0x12600f849f18ba 0x21da028c2090169 0x2c8a05ac5ff1216)) (q (w 0x1b0c2e08273130e 0x20c43a84b2825b 0x2f7a041c1af13aa 0x241c0d9415f898a) (w 0x85a0aec15d0a6a 0x257c22686210ade 0x9220d9c265018e 0x85e13085870ade))) (q (q (w 0x8e60c0808112e5 0x2962139c4b509a5 0xb563f287f30b1e 0xa3a0d3c33b034d) (w 0x81a17bc28d0076 0x12217ec1af08ce 0xb2414643239556 0x122c30b861d0c0e)) (q (w 0xe821a9c20d042a 0x1882203c2df0d32 0x1d7a218c2f11116 0xdc03b44c58c8a) (w 0xb0c5008a148a23 0x35e30480d68adf 0x235c42787ef0995 0x277c4a9846b048e)))) (q (q (q (w 0x6643d888c10a3e 0x22022c3c7650f46 0x2c2c3810b07e2 0xcdc283887b0dc2) (w 0x6ac0b680630f62 0x78c32987310332 0x17d403080650e9e 0x198c31086b90f46)) (q (w 0x1962bd88d30916 0x1ce0c182b700e5 0x1ec426983370321 0x17d4039847d096a) (w 0x46c450877280e7 0xaf442b82d70216 0x6460fd875f18c6 0x1dcc12d811b10b9))) (q (q (w 0xb6414582db053e 0x3143b280c30322 0x34543e787491a22 0x122c63e897e8323) (w 0x17d408d87270592 0x64448a87830036 0x127425084530f46 0x21ec43980728517)) (q (w 0x188403285070d2e 0x30440cc87b1066e 0x6c3ca85f513d2 0xf5422987a30322) (w 0xa2c3b982b71252 0x1274120891507aa 0x5406b40658942 0x6643a7815b070a))))) (q (q (q (q (w 0x1ebc43d8c85034e 0x211200ac3370236 0x52039c3ed08b2 0x563d881310762) (w 0x1cc00a863f12d1 0x1a5c35c861d11a6 0x1884245857b1096 0x64400d80f10f2a)) (q (w 0x1d94062892908a6 0x1dca00ac7a30236 0x1d94070801519be 0x1e8c0c883f500ca) (w 0x56250849d08a6 0x1ac450082a50f71 0x8241168717005e 0x317c05e824f0236))) (q (q (w 0x24a466f8773112a 0x31406780e10f06 0x127422987a30322 0x10cc50040658942) (w 0x1e43dc8a0f014e 0x106c15280930122 0x1b640fd878307aa 0x540c8801b0bea)) (q (w 0x1d94393829f0506 0x114c3d1811b00ca 0x181a039c49d0942 0x198c03980c10592) (w 0x1943b2848b0e4e 0x6c36c81fb0f06 0x5425084530322 0x19624e87a30236)))) (q (q (q (w 0x2db420581d70055 0x1f40168101141e 0xadc32b8c53017a 0x7ec1ea80650ee6) (w 0x64400a801b0db2 0x128424e84530f46 0x1ce1f8800a8057 0xadc32b802b191e)) (q (w 0x7ec1ea80650ee6 0x64400d80150db2 0x127425084530f46 0x37c0168a0e802b) (w 0x19633c87b68057 0x8343938cab0899 0x35e6338d1080fb 0xa3c392819b19c1))) (q (q (w 0x3042080c48b0c3a 0x279403141918566 0x69c58a8a10834f 0x7ec06181910ee6) (w 0x1d9468887cf00c6 0x122a0c8c749018a 0x19520d3ca2912ee 0x50c0a341d79452)) (q (w 0x323c03982bd00ae 0x2bcc34484f680e7 0x5b4514830d129e 0x5424586630496) (w 0x2f94104826e8287 0x99406180c50286 0x92a0a1c7490f6e 0x1ebc51488010cba)))))) (q (q (q (q (q (w 0x26a40cc81b7004a 0x99403980050286 0x79c0628a3b0f6e 0x1d243af82010186) (w 0x1d7c06281d6800b 0xe1c0ac87b8804b 0xc0c3b987b30f62 0x1dcc4f08a11004a)) (q (w 0x80406182bd000a 0x1d240628765122a 0x34443e781910ebe 0x966438856800b) (w 0x12039c0df12c5 0xe8c2c640c3965e 0x2d4060824a81bf 0x1e8a05ac01502ee))) (q (q (w 0x1c9c23885830786 0x1d5c3b9810d0a32 0x1ee414f80c50eca 0x30c15f823b045a) (w 0x2e0c002827b05ae 0x92002c00504f6 0x5bc0ba860d18d2 0x7440e981a10336)) (q (w 0x2aba012c48b0c9e 0x15dc3b940c3869a 0x11ac0ed41438f62 0x1c8c60181428323) (w 0x34520ebc0150eca 0xac49441db800a 0x542015c00503b6 0x16c05e80730466)))) (q (q (q (w 0xac49483d50fc6 0x544ff8041000a 0xb404b807f000e 0x24a41ea87e300b6) (w 0x1468a802b000a 0x10616687828057 0x541e2812308c1 0x1cc5cb800a80e7)) (q (w 0x141ea802b002a 0xb34012875e80e7 0x54c0cc8a1108ce 0x8343588c7102aa) (w 0x1dcc1ea8783054a 0xac00580051252 0x1d94070824e8403 0x3454532802f0402))) (q (q (w 0x1cc00f88411252 0xf54015800b024e 0x1f8c5d24201800a 0x9be06d80b714ca) (w 0x3454039847f0402 0x1ce002892907aa 0xf1409182590f71 0x80600283d5002a)) (q (w 0x49c3dc848108c9 0x5403982010016 0x1ce00283d50056 0x2352100c0bd0ef5) (w 0x15c026834d19f6 0x1449483d51a2a 0x9be23f826e84f7 0xaa4137822d0295))))) (q (q (q (q (w 0x9ec00580b7078a 0x24a41ea8d150056 0xf54039882f000a 0x19e2039c02b000a) (w 0xb24508422d854a 0x2c44cd426f8e4e 0x2fc3bd427b9132 0x1bbc38a82668517)) (q (w 0x179c1cd85950cea 0x1edc2108261090e 0xa940028d15086a 0x541dc841484cf) (w 0xaa600a8a1c851f 0x213a15ec0051251 0x1d7a15fc25b180a 0x2ac48842d98102))) (q (q (w 0x2ac05a87648157 0x96c27a8b770f66 0x2dc44c81050126 0xf5401581f301b6) (w 0x854368848b0cc6 0x143d787b7057a 0xf1c20c40b58ebe 0x1d9412d817711ee)) (q (w 0x36c05b80ab020a 0x2ae3af802b002a 0x1d9407082131221 0x2643d881e7150a) (w 0x2ac0058057110e 0x198c332875f016a 0x269424588310c9e 0xf5415e802b002a)))) (q (q (q (w 0x1ebc03987a30ee6 0x244c00540ab800a 0x2ac170802f19da 0xaf4015800507aa) (w 0x5b407082568157 0x14ac48e81350eca 0x17fc3f2825b0b1e 0x1ecc38586d109ae)) (q (w 0x8543d884b10ebe 0x15342aa85470bce 0x260c29840b58f5e 0x28640b882a1054a) (w 0x68c2f989af094e 0x85436887b10cda 0x5743d941718236 0x204425284b31306))) (q (q (w 0x1e0c1748171068e 0x1cc3d18773134e 0x2d402a800b06c2 0xb9c15e80150842) (w 0x1b440158433085e 0x1ebc3db875f042a 0x2d220aec0050156 0x251425f8199094a)) (q (w 0x1ff4550806105d2 0x5c60bb82150da2 0x1ec45428623115d 0x5743b2817702e2) (w 0x543af848b0c9e 0xb9c02d87af0ee6 0xf5415e8433085e 0x108400287b7016a))))))) (q (q (q (q (q (w 0x22443d9415d8156 0xb0c11d85890f72 0x12c419881ff014e 0x1f6404c89850f62) (w 0x2c0ae80811626 0xac00a80b500aa 0x1edc3d7842100e6 0x10cc21782e700b6)) (q (w 0x1405583d5057a 0x2c40c88148816b 0x9f4023800b016e 0xb9c02d80b50746) (w 0x10cc1ea87730f46 0xac00280ab085e 0x1468a82bd00e6 0x164424487828157))) (q (q (w 0x1d940708896816b 0xac2a7878304c2 0x314c37a415d800a 0x14544d8834f0016) (w 0x96c05a851f02ba 0x76c01584d7181e 0x179c38583d50966 0x164405587af00e6)) (q (w 0x23e205ac0050f6e 0x16aa0aec5430cb6 0x1eca0b8c5911a3e 0x147c25980b502ba) (w 0x179c38a87b902e2 0x1dcc03987b70156 0xafc2d040b5800a 0x15d41d482091272)))) (q (q (q (w 0x129c293852902d2 0x16444d288ab0f62 0x2fc20aec0050f6e 0x1ecc2b4854303fe) (w 0x10842ce861f09aa 0x164449484b3016a 0x1c540b8815d0a3e 0x179c38587b90f6e)) (q (w 0x1e8c05587950f5e 0x76c002877300e6 0x15d42c987e8816b 0xaa43b2820d09be) (w 0x14944c182e905da 0x85436884a70a46 0xc4413d841682bb 0xd3c170800b18a6))) (q (q (w 0xac00a85151362 0x5a6002892907aa 0x129c19b815d0a01 0x30444b81d682bb) (w 0x1e0c63183ef03e2 0x1cc3d187730056 0x143ca86211096 0x6462a7875f0156)) (q (w 0xf7c21482df0d5d 0xe641cd85ff0b42 0x147c5c88783059a 0x5743d8819102d2) (w 0x12cc07883f509ae 0x1c2c37787b70f46 0x269445588dd0bce 0x1dcc05a87950f5e))))) (q (q (w 0x1cc05581db000a 0x147c46b415d8f66 0x1ec425383370a02 0x12cc04a8a5d0e7e) (w 0x1ebc4d288dd0f46 0xb0c15541698f2a 0x129c19b85010a3e 0x16c3ca87a30f62)) (q (w 0x235a0c8c3d51252 0x1f8c50081910a6e 0x2d40b4815d0866 0xf543d789a511ba) (w 0x76c0558073000a 0x16b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,220453289410566),(2,1761473),(10,1827031),(11,995415378846400626),(12,14161666199),(13,14966702233),(15,14698537099),(17,8523413698176957669511),(18,265742617806233614),(21,1761415),(24,1040449725315375251),(32,12885368881),(33,66498963705999736903467154),(34,792727552393306248),(35,7822351841237635571851),(36,1058466873409659014),(40,7748326147773932134451),(41,549711876442984031727257051178),(42,8781650092016234799243),(44,9150666051479267565703),(47,13873086517063852032056),(49,15705055407),(50,1116961434782892092),(51,63145672574341237362310819491322019900),(54,1751943688910684175),(57,14698602682),(59,23575750664013640577925126),(62,7120961158848318750742),(65,8670902060383414083699),(67,70730646814484068185931814),(74,16980517085),(78,544759209075239204665674637457),(83,66498963705999737037619338),(84,124258907758706),(85,1117019165855178938),(86,12953518255),(89,563016481593196636),(90,1117019165855006835),(92,16174817436),(93,120958829699219),(97,67103463585864089290883211),(98,1581239),(103,1499292),(107,12953444504),(111,124256760250451),(114,999901933895303246),(115,13577600841912312234087),(116,117657945956491),(117,990903531337842827),(118,129207314800838),(123,93698650796019504145473591),(128,18136064257743956060880902),(129,139103053766771),(132,93700901469985510829514802),(136,1414190210337841178),(143,27202970889757340920266758),(150,1121516168345477234),(151,963884132261617799),(152,12765628834200420999227),(153,9335038907277064642675),(154,108203325485551235583762470),(159,136903090692231),(161,1053944570607689742),(172,4612194984013112729647),(173,157231907782670),(175,517972787999858726),(177,69521425950599287017750662),(178,1572889),(181,27112341544),(184,114855036976130557658103867),(185,11437526317883373985814),(190,34458149238030388605288487),(194,767553957406772041434416693258),(195,76473745564589931191795826),(197,71032878246906568029356166),(202,2072765),(203,1612345298024603689),(211,8486321959278500765718),(217,4464630028179209642009),(218,70730351788230511577882739),(225,4575283464425156517935),(229,134155586650226),(230,626472919716927443170583044121),(231,11142342363015744405542),(237,1761432),(238,999901933895802994),(239,6369265933342784345085024506699826),(249,932350685781024902),(252,4132358929828079271952),(254,8486470661086043594866),(256,8117274542246364061835),(258,47832514355250),(266,420),(267,7626953570371634206016490975977494),(268,101167352037523),(269,12282388594),(271,12550824050),(272,12013690994),(273,8892330556458223673479),(274,8338910223695779127410),(275,100617327632498),(276,842271545871089778),(278,4612231017210392879163),(279,990895284665163930),(282,4243016879570935824406),(283,8671010167668145250461),(284,8892371088853662294161),(287,1121530462802215026),(290,136903694426226),(295,824245053740466312),(297,1499271),(298,828762948696719399),(300,9335052420824927043738),(305,50583642456090),(307,4401815235992406378458736587399223),(308,846763051541692443),(309,3874104517194863181848),(310,4427506839405478608920),(311,4243043903368260173846),(313,8781704148405433188467),(314,981886983751221391),(315,16980541660),(324,91276150149420264703877134),(325,66498779098929819039178891),(327,972895731307823218),(328,14966857881),(337,623996742056138868812214173756),(339,106114751537198),(342,97863179329587),(343,4575067281746028724252),(348,569519521608706322432867811528),(355,111829918476942290041921591),(359,1441187618913452080),(360,616566683599627259615137062972),(362,62480652945560966867165760774480781391),(364,113809185431598),(366,12027736546106740891654),(370,127008090284239),(373,4612203991214515216463),(377,8892389112049741193361),(379,1414163272303001611),(381,6288255146238597554532786523955222),(382,4868360197752703267972972536873099),(384,932356187030143111),(385,129208120172658),(386,846779546564911218),(387,47834259308599),(388,16107815056),(395,103366643630194),(397,4126125166683064173642484422395012804478689324),(400,8855495606857878519947),(401,129207382008015),(402,846763051944452236),(404,63473070155292609173970966),(405,517967839459205205),(416,32039633624114613744893962),(420,8855495628299160641650),(425,4243043903368260304918),(428,71032730812578761746538634),(429,70730351788228314701971594),(430,9003029044096224927858),(440,623994626214472011643241226385),(441,923349533773119624),(443,8855473083357954695207),(444,1071983716048068679),(447,8228229759251239805071),(449,104584702257691367991533587),(451,1139542662825123954),(453,124259512541298),(455,113813011087502),(456,1612345298024849481),(462,747734221618217931385371508742),(463,378345254753468432),(467,72844237699356470054887566),(473,34458149440711615975153682),(475,71031328720404924974973062),(477,64987621918987124745617555),(478,120410819158130),(480,950371684984184946),(484,120410684416114),(485,4665503920111754023666188860063859),(487,963886882650996851),(488,981901281160478835),(489,71032730817071915745009831),(490,1573020),(491,846853145309220564801958363154),(493,71939757146614470372573283),(498,11437499269896189689875),(499,117660294545472),(501,1121528813870358728),(503,10551947481162623344662),(504,102814874550419),(505,73752592536779443454320793),(509,129660504260980009196535822),(510,1540279456911474758),(511,1540279456911474710),(512,11806425149670160793647),(513,1540278906820018198),(514,136905573982361),(515,504449342854725648),(516,616528899539132577154924429334),(518,1558296054712582170),(519,623994323983066610743913406543),(520,139102986150002),(521,102814874550386),(525,589312354443842417507124568090),(531,74962256289190369471160367),(533,31608697295079588116064290290408068527680766754822),(534,9150666053128802877545),(536,463918595677175822),(541,136354006221005),(542,4612231017210795745367),(543,11585118278275161350194),(547,1558296054712647754),(548,1558295504352788506),(549,563016481593032760),(550,30790016974870),(552,139102583791803),(553,122610177917042),(554,563013732679770189),(555,1558295504352829451),(558,842273747042017394),(569,842273747645841542),(570,3431499767861029175324),(572,93698614028647540931887129),(574,8670974120176542671014),(579,66528238829624),(581,432),(582,1099002568859426930),(583,1058472919582457970),(584,8523328109992760893555),(585,12765628834750780792858),(586,1558304301049856011),(587,12322888959833657655343),(588,1540294300318351379),(589,3357699279667998572614),(596,7504798598752878648182125346783272),(599,129208120270962),(601,15436898419),(602,15705333875),(605,57181517660198),(606,113652235457531251960594505),(610,1040432681274490926),(611,1139531114798792861),(612,1040455772629491847),(613,9298240005717674803242),(622,57491565274013368737156950738342133766),(624,2535600816102105108162437013962792),(626,9187437916593593720982),(627,4427691511731091505192),(628,111829881506892948957519927),(630,1932160244524965910),(632,136904970133618),(637,1032479775976032704315389599826),(643,58830449360938),(644,47834259308566),(647,8744815150663501963406),(648,23575750776604730840965126),(649,959382729375531144),(652,416),(654,17833685192857262804492315),(661,134155586912370),(662,1139547610694869106),(663,122610243788823),(668,35738154893360),(672,9298240007917839073450),(676,16175194158),(684,1657386792527921200),(685,11437499272096353927190),(686,626470506403790811523314237646),(687,614090803705735662868104601714),(688,563012083009683516),(689,4612203994514123972650),(691,8458391237142673787398800298926106),(693,67103463626397585247453299),(694,309521281765379589156597325872),(695,139104395788445),(696,1139547609016713330),(697,63779392733266),(701,424),(702,134705409581170),(703,32438948806682),(704,124808731189362),(705,134154512908402),(706,139104933027954),(709,1693419987324829752),(710,124258908258418),(715,309521281802300122541683335217),(716,113652751979878864227467320),(718,1693419988130267224),(719,136905641074802),(721,1139527816330846322),(722,1711436585126035516),(723,12765664863547799822362),(725,1711436585663037500),(727,1711436585662906428),(728,109412398870107956040917039),(732,517290344743233387603466977292448157933625),(733,15168323698),(734,1139547610761887858),(735,842273746773524594),(737,11142477494095115051046),(738,103367400792108542871592982),(739,1414234190802993194),(748,100617059246215),(749,48384350666807),(750,67103426741923787801411699),(751,1058473471284658290),(752,10994750418568285085706),(753,14899863598),(755,413),(758,1139540462862303411),(760,102816082509963),(761,517972787932479526),(764,4612167953621134778447),(765,28723617905),(766,1139547611030405303),(767,544997684231733304),(768,1042382087290659613793833115686),(769,1139513522344140947),(770,213856219643910),(771,11437499272096421175318),(772,216055242899462),(773,218254266155014),(774,26038599720),(775,4206118885624664883218),(776,222652312666118),(777,224851335921670),(778,27447885864),(779,3449143),(780,31435871654542306642878486),(781,990897483755503756),(782,3547451),(783,544999334170386520),(784,428),(787,856730677555863171585989828686),(788,222654258888719),(789,213310893555784),(790,3547423),(791,72846008861540659888332945),(792,8855364958479628582934),(793,113648177709826069652488308),(794,26911014952),(795,139104060145778),(796,3187015),(797,1139547609419415666),(798,3186983),(799,1058442681200550027),(800,20065910824),(802,1040432681274695830),(805,1121496922798055538),(807,3547439),(808,1499288),(811,846779546028187787),(812,931043344219167655751412547668),(817,3547447),(819,91281500304216125042147366),(821,124259780747378),(823,14020088512500852293692),(824,108202661326189092844003375),(825,11806479192865622130736),(827,3547457),(828,563016481593065532),(829,3099395317538511470598),(830,3252597),(831,218258695880776),(832,6936818041062914310258),(833,224306009833544),(834,3285347),(836,69823657419017042332819571),(837,1139547610090717298),(838,932341891634348167),(841,8892366596249084100783),(842,3481935),(843,3514703),(845,27506272503542194532073478),(848,4746633559130934304641483720458355),(850,3449175),(851,67103500542410331765948531),(852,3514711),(856,32989308665882),(857,7969745625102869995655),(858,104878779481598909382877239),(859,4612231017211802509372),(860,3514715),(861,224307956056143),(866,67103463626397587461988467),(867,1824024375511933004),(868,8191340768108660023410),(871,71939609680754869359984774),(872,3449191),(874,4243215057748501389391),(876,144),(877,3383659),(878,481918149437308975),(879,3506368),(881,124259378307186),(883,1121528813870047346),(884,33853944816845430664527916),(886,9187460451637516640371),(888,3481969),(889,138554573144173),(891,1071974922706862215),(893,14094409842),(896,824242854582960266),(898,8191345281052122964082),(900,126455515504777),(902,3449209),(904,116004315774998),(905,623994324019996184869802205299),(907,66498963705999737037684882),(908,136904365793394),(909,1040453573605965959),(910,517972787932512298),(911,66498963696991988027130002),(912,26391433527334),(913,463901001410535438),(914,32989308600346),(915,517946946456313882),(916,1139547610090455154),(919,1080969473349509184),(929,66527433523256),(930,1058473471284396146),(934,34759827421229969580310534),(937,70729060313450380912541810),(942,1697887849535553558),(945,7261682063566002567025611843829807),(948,463919145969901590),(951,267427390608980068933149515790),(952,119859250954267),(957,8117274542246028517515),(959,846816881224440323224990384150),(965,1053962173196869770),(968,1540340479806816278),(969,63145672581771598898732953907856498786),(971,8633859946850014077069),(972,11142342370713533800486),(974,1062978718568669323),(980,1099002566443196530),(986,777497074875311477968066723887),(989,8855301942176283476108),(991,1085494518957260905),(999,1278104),(1001,5132043908045750409746585270706318),(1002,1071978770997797003),(1003,136354877808745),(1005,986391135013650589),(1007,12482994203),(1008,1139547610761625714),(1009,119311441690777),(1010,13872496542763753201752),(1011,1058466323519627468),(1013,3481959),(1014,11142090152090762821673),(1017,12618036865563303231567),(1018,127008023109834),(1019,7707625170971705306018316785516572),(1021,9187577554574281162866),(1023,1058448728514674830),(1024,11142297321521979711530),(1025,828762948495417479),(1026,8781686129059725426855),(1027,1139547610493157490),(1028,130868396936808676827742222),(1030,9187564034978500509849),(1032,71939757254709658328088714),(1033,11142315338119512449038),(1034,311),(1035,9150670541882943471783),(1036,8338910223695510388850),(1037,13577348635934796931113),(1040,8486502194534135013582),(1041,191870416814152),(1042,1121523864993988761),(1043,136903292051570),(1044,139103389048946),(1045,1139513522008596634),(1046,93693927983656080322551830),(1047,120407060603014),(1049,15168151666),(1050,103914385932346),(1051,1288072927291588630),(1052,1139531116141191322),(1053,409871001766641678),(1054,3481903),(1058,1040432131183337622),(1059,139103053766856),(1060,3416445),(1061,3514655),(1062,1121530462063755417),(1063,136352328237113),(1064,91276076326414622486913038),(1067,1745010702),(1069,1058466323049865370),(1071,1139547609687883890),(1073,3416411),(1074,37783396483980339681173563),(1075,1040453574143369358),(1076,1139547610493419634),(1077,132504037499055),(1078,9335174000970690699378),(1079,9335174029561080250482),(1080,792729751953481863),(1082,1040432130981970062),(1083,13208413754460270542886),(1085,128658296430691),(1086,1612398074918617126),(1087,8080597228530393317516),(1089,932347939015483531),(1090,999917329071677587),(1091,1058467972115472523),(1092,481917599077490714),(1094,138553096110173),(1098,12282175635),(1099,1035928531287326854),(1101,3449203),(1102,111230473644551600002105391),(1104,12550873242),(1105,1139542662825082994),(1106,76170997641370311213834382),(1107,198180375044898822),(1108,3947814924598514958342),(1109,3416435),(1111,11142315338119445266446),(1112,9150639008432972570679),(1114,58032387354609374378450970),(1115,1071985919098314891),(1116,1058466322848465038),(1117,517964540790104090),(1118,8670987648569691291822),(1119,12765664862997775466522),(1121,1071985915339841611),(1122,8191340768109532520587),(1124,136904365760626),(1125,139104396075228),(1127,8338910223695174844530),(1128,12684861564),(1129,3481963),(1132,896306371543924372040243961903),(1133,32644945066126123295170586),(1134,3416427),(1136,16712007869),(1137,139104395944141),(1139,108208048433055081740124230),(1141,14020088508102268911676),(1142,76473745587107379573063794),(1143,8892402627248079364297),(1146,6936818031167041331340),(1147,11437499272096421175334),(1149,16175055055),(1150,1017933924591100018),(1151,1080983769819512859),(1152,16712007896),(1153,72846451619420630209118346),(1154,8634112159971199967296),(1159,1914056233065988110),(1161,7933018772341022417032),(1164,16040878255),(1165,17833685210871661313736710),(1168,4665503920111717103122904545017971),(1170,8486434621845811880075),(1171,8781686107067412504746),(1172,1573008),(1173,1085463728000999563),(1174,114852565094406983399596124),(1175,968374537145409671),(1176,1085473625619013777),(1177,101167351931027),(1179,71939609662752017736130702),(1183,70730351792736862400528588),(1185,73752592532275843088703636),(1186,463901001343385614),(1187,1040445325188653191),(1188,32039412254177976394006534),(1189,9335124487216131956941),(1190,9335124487216131858637),(1192,9335052420824390131869),(1194,1085498366912831664),(1195,1071970524055822351),(1196,136903694753906),(1197,111834013960417611940257874),(1200,9150666051479267631279),(1203,15772401871),(1204,100617059246218),(1205,12214525975),(1206,8486524694388450672815),(1212,69521425955105635693084872),(1213,71939572769261121202372808),(1216,129208120131698),(1217,13208413754460270772294),(1220,15772475614),(1221,9187460449436949430387),(1222,1396163716999209010),(1223,1103501769634365555),(1224,127005875363990),(1225,1121520566325100658),(1226,16443203738),(1227,14020088509751939129436),(1228,999912930018713745),(1231,8671005664617938149581),(1232,3800385095994014294027),(1233,15973671026),(1234,3408064),(1237,16175161566),(1238,1121530461929537689),(1239,481918149437284378),(1241,106114683740217),(1242,1058472916428152946),(1243,869297544366366874),(1245,136905372827879),(1247,8633918497494601515146),(1248,129207314800782),(1249,8781686127410928017613),(1250,9335169526511745941709),(1251,1058472920589369458),(1252,16175128798),(1253,71939720343215909902057670),(1254,15503966415),(1255,76171514199766512648708300),(1256,1842040971433844776),(1257,26297235985448724523532298),(1258,1058470171138973835),(1259,1010262439420710375717817466898),(1260,3121344),(1262,616564568016507608981965299865),(1263,1053955568677117978),(1265,1135026965348057115),(1267,106115489988665),(1269,31435871731116144759070767),(1270,13356357008817132494890),(1271,1504245711217672239),(1272,71032915262005098922950770),(1273,6789108968389319221384),(1274,9335151511563212128460),(1275,76473745650166570851860680),(1276,2398342467801598705690),(1278,100615582826610),(1280,139103053611165),(1281,886401642377635721902182555727),(1283,13872514559911175979064),(1284,1121530463204606041),(1285,1085494518957662409),(1286,990897483688345739),(1287,118757524684936),(1288,517946396499173398),(1292,517973337956999210),(1295,4243233054552609906714),(1296,130305953980587),(1297,16980123832),(1298,1085496717980950733),(1299,1288072925882269703),(1300,126456051392551),(1301,1630361895557636173),(1302,27506272503543844068458511),(1303,1058470171944280203),(1304,1121523313090437255),(1306,1071983720075436198),(1307,1139516821147566234),(1308,517963990832963606),(1309,16711688379),(1310,8006576060656281305228),(1312,12550750362),(1313,960732746783178471124440047654),(1316,1058449279075721355),(1317,63475173277808086433841299),(1319,132502963200105),(1320,225331384385924658206475477010),(1321,9003069580891253350514),(1322,1053945679448522926),(1323,11437373171306787553299),(1325,1135039612953878729),(1327,9187564047072927015057),(1329,25031966760),(1330,121510733349021),(1331,138554573168861),(1332,76171182144862937690120394),(1334,199018786078797),(1335,9298240006267967332527),(1337,1855545176132223024),(1338,111225640025577860217970735),(1339,1085496717980852429),(1340,1121523315976560841),(1341,136903761952921),(1344,11437819058456290058262),(1345,136905372664009),(1346,91277847448039477437923375),(1347,522480784801194034),(1349,14462706747891402465286),(1353,1067475172176052429),(1358,1499200),(1359,14020088512500851777563),(1361,1040453573606424718),(1362,1139547610694828146),(1363,1819516375153369128),(1364,9335174029561080512725),(1365,129207314800775),(1367,8191340768109532520602),(1368,9335110967618539217053),(1370,1058470172145868939),(1371,8781690632659353026761),(1374,224857711714353),(1375,1139516821147631786),(1376,16711688344),(1377,4427745561524495286344),(1378,121510599155912),(1379,12953551001),(1387,15503941839),(1389,12618090910408166268950),(1391,9335052420824926757018),(1407,986394433816969373),(1409,139104328958137),(1412,224854087524358),(1414,222657211752454),(1415,60487216347533177735584826015986638892),(1421,8670956099179688108171),(1425,981904030141407378),(1426,69520872399639044158505094),(1427,16980345011),(1429,71939720181062681064751242),(1430,999920078253801619),(1432,927847080649941007),(1436,1040448076048335047),(1441,999912930018713742),(1442,1085464278964977830),(1445,13825605745),(1446,1121528264047395016),(1453,1540279456911474743),(1454,923334691171475592),(1457,8191340768108727459987),(1459,71939609680763667063554182),(1462,12550873258),(1465,76473561178222231981219978),(1468,224308023312483),(1474,27506272503543844001349638),(1475,1139544862251368636),(1477,1040432681274704047),(1480,13577348635934797389872),(1481,1139547611030438067),(1482,1121530463741853880),(1484,8670969634721742692491),(1486,8781704123664945242278),(1488,16175055023),(1489,132506990534832),(1490,7969898747490334834833),(1491,1139531114798727325),(1492,1139516821147680944),(1495,131957099831405),(1496,8191345281055680061597),(1499,13355929156955920621615),(1504,136353804386393),(1506,70428415494743934782554318),(1508,1071953480082833547),(1509,15772401839),(1510,589330189051624733917454647434),(1511,15503966383),(1512,16174817455),(1515,1121508467938631816),(1518,1085498367650685073),(1521,224308023345251),(1524,132506990280879),(1526,74962256325247209339371686),(1527,9150666055327894225062),(1529,128658095661235),(1532,12618554848791562485782),(1545,1040453573605990535),(1549,1085463728873414798),(1558,999919527893614667),(1559,1040432681274720431),(1560,7708107968796173888456231079125052),(1561,7626495532557135621407211531173928),(1562,1360200340385161254),(1565,1085463728873414795),(1567,119860592730187),(1573,1396163716999208998),(1575,222105174376487),(1579,16980549746),(1582,8670969634721743102099),(1584,16712114290),(1585,13824811023),(1587,12953444497),(1589,1121530463808970936),(1590,102816686727334),(1591,111829881547431942942285874),(1592,562985691509047338),(1602,109412029908202684592807978),(1605,1085481321395208337),(1606,112443752373287390525800498),(1607,102814874558598),(1608,224307486441571),(1613,2176963526717933445159),(1615,16624464211823905139146758),(1623,1085498367919120529),(1624,11585037196439035723823),(1626,1049465170840576134),(1629,1121523314298642585),(1631,12685074598),(1636,130845172359183),(1641,14462706763836066160646),(1650,1121528813870317752),(1653,626469296297244442894173061260),(1654,932331444260397192),(1655,8117490716677812420753),(1656,9187564034979037544632),(1664,1139531662541144217),(1665,12953551027),(1667,7969822193993452159111),(1669,160950643402812085549263831046),(1672,1245328),(1674,1573016),(1679,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e420aec0db03f9 0x14d43d985ff0082 0x1bbc1a7837b0a3e 0x1ec2020c7b70bce) (w 0x10843f180410262 0x15c3d786210d72 0x283a020c0051252 0x10420e8311064e)) (q (w 0x5c00a81630746 0x1e5403987a30ee6 0x2ac0ed815d0016 0x1405a83d50056) (w 0x11241c088568083 0x188435c87a30746 0x5a407e897882d3 0x42c13a8097005e))) (q (q (w 0x10406080bd0292 0x24a43ca800b00ae 0x141ea802b002a 0x2d40ae8073002e) (w 0x912020c0ab03b6 0x2ae0028d15086a 0x36c05b827f0209 0x16b420240b5886a)) (q (w 0x2c4438055139e 0x28045a68547016a 0xf5401580150dda 0x1468a84351252) (w 0x28443b240b58156 0x174406080e104b6 0x17744898cb51242 0xae441082e1005e)))) (q (q (q (w 0xac00a80ab016a 0x345421a892907aa 0x2f1441240ab800a 0x1d94508825b1316) (w 0x5449080c101c2 0xf2a05ac4350056 0x2dc4428163174a 0xac00a80b501b6)) (q (w 0x345421a892907aa 0x2c467740b5800a 0x2dc442841905ce 0x239a07ec01501b6) (w 0x106420e898f05d2 0x8ec38b415d802a 0x57407d80f5109a 0x1ec425382150da2))) (q (q (w 0x3f4005888719da 0xac00a80b50dda 0x10d43d7892907aa 0x143b980ab1a2a) (w 0x10d412280730082 0x10602080051a2a 0x4140588233028d 0x2dc06d80150832)) (q (w 0x108412d84868157 0x99c3c140b58f6e 0x7fc4aa40f5800a 0x19143b280f50f66) (w 0x1ee43fa87950aa6 0x1674012826a81eb 0x714152870b1662 0x2cc33c85e703ce))))) (q (q (q (q (w 0x1d7c04480990896 0x1edc2c880b501ea 0x5c0558421086a 0xd8402d836f0fea) (w 0x280417387730f72 0x3c4039802b000a 0x10444280db0012 0x2e92012c46b002a)) (q (w 0xf641d940ab8866 0x237420684490a02 0x147c31089a50d72 0x1ec41af833706f6) (w 0x27c00484b7136a 0x2ce3ca87a30216 0x5c40448ceb0f71 0x26943b28849108a))) (q (q (w 0xa7c015851f0e4e 0x318c41d40b5800a 0x576393876481eb 0xcc407a875f108a) (w 0xba405980b506f6 0x1e8c3db841f0f2a 0x2bc018829f0ee6 0x54421a810b0162)) (q (w 0x9402d80fd0292 0x141fa80ab05ce 0x221406d800900e6 0x24a405b80150082) (w 0x9600283d5000a 0x5448089dd02b9 0x11ac3d1811b00ca 0x28043dc8773054a)))) (q (q (q (w 0x1cc17280170d12 0x141ea8041002a 0xc400287828063 0x2fc38f81048063) (w 0x54070841907a2 0x1401283d500e6 0xa7c39340658062 0x2f40a487170216)) (q (w 0x9400580570ee6 0x1449483d50056 0x1943b280730062 0x2ae4a1828e80cb) (w 0x236c057c1ff0ebd 0xdec058c51f0a76 0x8cc08280ab05ce 0x1ec416183370476))) (q (q (w 0x25c04c848f005e 0x42c13a804f053e 0x1dcc0a480eb0e2e 0xb943ca80730f46) (w 0x9400580570082 0x1449483d50056 0xf5405e80650062 0x9d451e4031800a)) (q (w 0x24a41ea861b02a2 0x5c68f867880cb 0x2b1450087f50f72 0x10cc020806508d6) (w 0x10d43db80730ee6 0xac012800b00ae 0x14018892907aa 0x280433787b880cb)))))) (q (q (q (q (q (w 0x212410083d508d6 0x2ae49483d5134a 0x1ec428f81e70edd 0x5c247837b013a) (w 0x9d43ca875f0156 0x7cc026804b00f2 0x1e8c3b9804100c2 0x10bc21982e700e6)) (q (w 0x2c02b84350f6e 0x24a41ea802b004a 0x19414f80050062 0xdec19b80b08097) (w 0x1dec07587b10216 0x15c3d180170606 0x143ca892907aa 0x147c4ec8170802f))) (q (q (w 0x3ac1bd404d800a 0x1e649483d500ae 0x13403c81410155 0x3fc16187b9002e) (w 0x12c43380970132 0x1edc02b8065053e 0x24a43b9800b05ce 0x10bc219843507aa)) (q (w 0x1400a80250062 0x345402080730056 0xadc0a34017800a 0x5c0928025817a) (w 0xc600283d51a2a 0xc400581210049 0xf5468a80170056 0x8741dd4031800a)))) (q (q (q (w 0x36c05b8ba505ce 0x16c00587e30242 0xf54494803100ae 0x5c01580051a2a) (w 0x5e29b85bc800b 0xae00285130799 0x290c0cd82430519 0xb24404806d0c1a)) (q (w 0xc632782cd04ba 0x106315863905f1 0x12e00880130be5 0xee01d803d0a0d) (w 0x11e201ec1930fd9 0x198c68a80c51476 0x1d240798bc10916 0x3452026c0150f42))) (q (q (w 0x2f04210804d12b2 0x26542e6404d802a 0x82415640659142 0x1b60bb8671049a) (w 0x1eda039cadb0f55 0x345406287650366 0x1e600a804d0f42 0xca204ec4810ead)) (q (w 0x994055c62109da 0x31c03c804d0f6e 0x5432887a10eca 0x2f8c1c8404d8e92) (w 0xffa03ccb850c26 0x1c3430b86a5042e 0x2ce1de89928163 0x92a05ac0150259))))) (q (q (q (q (w 0x1bcc2d540c782da 0x3454560804c81b7 0x3863ef87a2809b 0x2d9c4b48b1b0969) (w 0x60425185f50bb2 0x3ae00a804d0036 0x4a43dc80f70fed 0x1dcc2128423098e)) (q (w 0x113430380b10412 0x3ac3b2884f01a6 0xf5409b89290f06 0x198c2f38715042a) (w 0x128c22087a10916 0x21fa079c7b7002a 0x24c0488bd7017a 0x5b439381e50216))) (q (q (w 0x934164819905f6 0x17d4106860706a6 0x1884425804d0036 0x1e84069848b0cc6) (w 0x16c0124091802a 0x1dcc094806514f6 0x3ac3b287830122 0x128c49483d5009a)) (q (w 0x25a2012c0f3002a 0x8e45f784b50106 0x20e02685f50302 0x5b417487ff04e5) (w 0x312c30385090ee6 0x20c3b2884f01a6 0x20424586630bea 0xeac494804d0036)))) (q (q (q (w 0x1e84012849f0f46 0x3842bf4083802a 0x31b40cc82090ee6 0x9e40c08875185e) (w 0x323a049c04d0036 0x8343b980650922 0x34c5ad84090842 0xf5404180930eca)) (q (w 0x6c04086210d52 0x1e8c1d58929009a 0x543d08025093e 0x1a940588072804b) (w 0x1ce352877f00cb 0xfc2041c5f511dd 0x205c28740938242 0x7fc3178ba31836))) (q (q (w 0x6c040849f002a 0xf4c49340b1809a 0x7fc2fa81ad08fa 0x3ce4b4804c81d7) (w 0x34c2ad40f5945e 0x29ec13f880c81fb 0x275407940ff809a 0x94411885ca820b)) (q (w 0x1edc0b684d504f2 0xbc450185f30972 0x4b600a87a1009a 0x1edc0b6827918d9) (w 0x5061788a030be6 0x13400d80f50945 0x41400a80250966 0x94259804d0036))))))) (q (q (q (q (q (q (w 0x17d40ff8b9c81eb 0xe9c00481b8820b 0x1eca004c04d1836 0x13400d812d020a) (w 0x24ac07941058f62 0x5b408281410f66 0x6c3ca82f10be6 0x1ec400a87a1009a)) (q (w 0x2e5409a87b6820b 0x943d7825102da 0x9c43d980f50f62 0x220c079412d809a) (w 0x163c09681ff0012 0xeac63785730412 0x41424f80810f46 0x13400d83d51252))) (q (q (w 0x21ec3d887af0f42 0x1b4428c88ab01ea 0x3d600a8025042a 0x2a02082c5f517b9) (w 0x289407f80eb109e 0x24a4259804d0036 0x3d43b280d30946 0x3ae00a87a1004a)) (q (w 0x1e0c048884f0c0d 0x24a41ea848b0cc6 0x1d9400a87a101a6 0x2ac4537409181ea) (w 0x12cc026801b01d6 0x5425183d5004a 0x20d4240822e81d7 0x4143d980670f72)))) (q (q (q (w 0x1ec443d84b909aa 0x1dcc09480eb01ee 0xbc428483a30122 0x13400d87950946) (w 0x179c38a87af0f06 0x122c331851911ba 0xf5401282150da2 0x543d080d31252)) (q (w 0x106a033c0f50eca 0x1d942fa877301c2 0x20424f878301ea 0x24a4026801b00ce) (w 0x62c05e86b28123 0x3ae040804d0ffe 0x18ac19a8a2b088d 0x15cc107860507be))) (q (q (w 0x1ec443d8c6f092a 0xbbc17a809101d6 0x2fe41d584210a12 0x34c033849f0f46) (w 0x13400d83d51252 0x1ebc07a87650f42 0x237431086b90d52 0x5401285191156)) (q (w 0x19e3048cd2804b 0x6c0128c670db1 0xa440264025809a 0x3ae10d82508123) (w 0x94026818104e2 0x9fc6308c6a81eb 0x3fe012804d01ef 0x41602680f50035))))) (q (q (q (q (w 0x132404183c10015 0x12bc4c089d514ee 0x294c4514083804a 0x9420882c318ae) (w 0xdfc0238b2a825b 0x13042618b9d040e 0x13c421b835d0b96 0x17d41228c6104fe)) (q (w 0x9422980ff002a 0x299a023c04d0036 0x1bec2c1804318ae 0x6bc61d863f05fa) (w 0x64258879d06aa 0x86c40c80bd12d2 0x13400a889513fa 0x114c00d8105004a))) (q (q (w 0x134494802507aa 0x20e04180088087 0x212c33181e705f5 0x188424585390e4a) (w 0x1ee43c1884f054a 0x114c00d8083025a 0x24a41bf802507aa 0x1dcc3d1811b009a)) (q (w 0x1e84021876501a6 0x2c40044083802a 0x2c92004c04d0036 0x123428583010a1a) (w 0xb0c62b86371402 0x1802058c0250822 0x14e410a88571992 0x213c3d982a50fae)))) (q (q (q (w 0x1edc01285f50f06 0x4163d7876501a6 0x9416180b11145 0x20c00481050f72) (w 0x114c3d0801b0086 0x24a41bf802507aa 0x1e8c08d804d002a 0x10e02380098ee6)) (q (w 0x172c27981ff0d25 0x318413f843906ba 0x9402680b5048a 0x6c49480090086) (w 0x251a004c091009a 0x2415b868110d6 0x6c012845307aa 0x1e2c1c74043809a))) (q (q (w 0x2140c184d109ee 0xadc32b86810616 0x10c01283490bea 0x6c012845307aa) (w 0x104a021c009009a 0x2c8c1224047804a 0x13400a88270126 0x10c00483d5004a)) (q (w 0x87c15b896c8087 0x10c1ea80250cd6 0x244026801b0012 0x1640ff80228013) (w 0x260451783c90016 0x13400d8025095e 0x289402e40238012 0x116c227855f029e)))))) (q (q (q (q (q (w 0x26040118833145e 0x2400d8025095e 0x1ee2011c04d017a 0x79c0ff8673025a) (w 0x198c625816d173a 0x8c24589290cee 0x1e0c1ea85f5109e 0x6c07a87650ee6)) (q (w 0x8e00a87a1009a 0x13543dc859714e5 0x4b43d986f30bce 0x318407f827f0b96) (w 0x1dcc01185b309e2 0xf5402680250f06 0x10e2cb856c8047 0x1661ea84810821))) (q (q (w 0x3ca02ec009004a 0x18fa041c1ff0c7e 0x200c417835705fa 0x13400d827112d2) (w 0x48c52540938012 0x24a404180928163 0x20e026801b07aa 0x1a8c39281791611)) (q (w 0x108c1da82fb0496 0x82c425866303ce 0x122c29c80ab0a12 0x25ac178844d0c42) (w 0x1edc3b2884f054a 0x1e0c3b987af0f2a 0x94041805d0f72 0x127c220804d0036)))) (q (q (q (w 0x8c00a87a10012 0x172c17984f280bb 0x318413f843914f6 0x24a4012804d048a) (w 0x8c026801b00ba 0x12c410d858c8037 0xd8c33d405d804a 0x108c21284310676)) (q (w 0x1fcc0ab80cb01a2 0x1aa402e83a30a12 0x1ebc3d882f10c42 0x6c3d087b70f2a) (w 0x8c00a8009093e 0x142410480de80bb 0xbc4427852f089a 0x1743b287950f5e))) (q (q (w 0x12c400a87a1004a 0x8c004849f0036 0x20e01288c880bb 0x1d942ed84210489) (w 0x1e543d782f10106 0x8c00d84b100ba 0x9402680150f42 0x11a00ac009093e)) (q (w 0x2400a83d50252 0x5640a8c4a8013 0x1b32004c0910011 0x26ba00dc4ad0c26) (w 0x5643d34023854a 0x11e00489c8804b 0x92a026c0091795 0x182415285391516))))) (q (q (q (q (w 0x289c0358783109e 0x46c3b280d310ae 0x218c1c1848b0cc6 0x1884354884b134a) (w 0x2e8202ec0050f42 0x2463af80838012 0x24e0ff82711715 0x2f245a2804d0371)) (q (w 0x2ae0ff85450302 0x259a05ac0091311 0x5b42e140df8012 0x3ce00484d3072a) (w 0x1d7c3dc80230f61 0x3fe04a841081eb 0x2732082c1ff06e1 0x11c3d9412d8012))) (q (q (w 0x74c06082548283 0x30bc3af8c63106e 0xb2416686b10412 0x122c316864f04b6) (w 0x3044e98508829f 0x2584252895b0656 0x15e20aec0050f42 0x34414286131922)) (q (w 0x7c441b840103a2 0x53c0ae875f18c6 0x193c33b87a1096e 0x53e002848b0c5a) (w 0x53c3b280d304dd 0x112409884570666 0x1aa435c88ab0706 0x18844d288bb0c5a)))) (q (q (q (w 0x1e8c07083ab0916 0x1e8402387950ee6 0x18120a0c141000a 0x56c35e80130072) (w 0x30423b82110a12 0x256c21e832b0af2 0x122c3168961094a 0x188435c844906ca)) (q (w 0x53e08d88bb0756 0xc6400984230081 0x20dc2848a3902b6 0x11241b2848b0c5a) (w 0x22ec1d586210d72 0x74401f89488083 0x55c06880cb1026 0xd943af81f10082))) (q (q (w 0x1ae44558449029e 0x18844d288bb0c9e 0xeac0b084b70916 0x1dcc1be80050f42) (w 0xe5a020c7b30f6e 0xcc435480810f22 0x8d422486610ebe 0x213c06986b50c0e)) (q (w 0x3841d580410eca 0x1dcc3db87a31252 0x154400287a1008e 0x1063c180090282) (w 0x8020a0c009179d 0x1845958875009e 0x1d7c1fd85530302 0xcdc45a813108d6)))))))) (q (q (q (q (q (q (q (w 0x345449487b113be 0x46c00287a10f2a 0xc920a7c6210d72 0x13c02b80e9197e) (w 0x154c59588751322 0x2d40a7404f8302 0x3a63d183d50ee6 0x233c0b6800713e1)) (q (w 0x113433182091896 0x104257884f0916 0x143d0876501a6 0x11dc2558a2a829f) (w 0x184c1ec86cb0d82 0x4c402e806b0c22 0xe0c1f78857144e 0x1dcc07087b113be))) (q (q (w 0x34c1ea81370f2a 0x122c31687a10eca 0x237431086b90d52 0x10425b8005134a) (w 0x1763d180e9029e 0x3a62578bed0e89 0xe7a027c081009d 0x1d0c29184250846)) (q (w 0xa840be84e31036 0x22244d789f90592 0x1bbc027875f0346 0x1ecc07087b10bce) (w 0x12dc3b987b71252 0xf5400287a1008e 0x9041be81670082 0x3a2098c0b500ba)))) (q (q (q (w 0x122c3318c4b02da 0x104023884f0aa2 0x1e84098876500ba 0xcc5954041800a) (w 0xce03081c700ee 0x1004034816f1a15 0x5b400880330ebe 0x19dc331820b1896)) (q (w 0x213c42b848b089a 0x59c3b987b301c2 0x143d0876501a6 0x4c4020837d0aa2) (w 0xce3c1804700ba 0x17da020c6110c85 0x1343af405d8012 0x4c61de898081d3))) (q (q (w 0x2543dc82a50cdd 0x21943dc414f88d6 0x11ac5328481062a 0x34c508415d87aa) (w 0x2ada0b1c765109e 0xb428941698012 0x120411687b882e3 0x11ac3b987b707aa)) (q (w 0x282c35041838066 0x12d4471856f05c6 0x1efc02f418b8012 0x50c45782cd02da) (w 0x24c0c5875f00ea 0x193c2f3870b096a 0x58c3d040938916 0x50a0b1c0050ee6))))) (q (q (q (q (w 0x1d7c03a818b83e2 0x58c04987b312c2 0xf5449487b10f2a 0x60c68a87730f6e) (w 0x24e05a84b50066 0x1e0a0c1c5530ebd 0x67c14640938126 0x1b741df80508323)) (q (w 0xbfc14f805b05ce 0x53c079814b0292 0x179c24587150c9e 0x12d402780d90ebe) (w 0x1ec43b980050aa2 0x2c0918d15016e 0xf5400f89291826 0x24c01981630012))) (q (q (w 0x26ba028c0b50f6e 0x52c409829f02aa 0x1d7c05b812303e2 0x193c129804f0016) (w 0x1ecc245816302ba 0xf5449487b100a2 0x1468a87730f6e 0xcc049801f016a)) (q (w 0x14614f89ae809f 0xca027c04f0f05 0x2438d409395ae 0x6be0a0875e81e7) (w 0x7b40f4817d0db9 0x318c0a188af0596 0x90425b80ab0ebe 0x62a055c48b0c9e)))) (q (q (q (w 0x1ecc0a0875f18c6 0x1dcc49487b10156 0x1662055c04f016a 0x184c48d870709c6) (w 0xa1c42b8a2700d6 0x212c2f3870b0542 0x5f6226820b0c42 0x18f4000840102f5)) (q (w 0x7dc55e860d0d46 0x179c33a853903ea 0x5f2000c6210d52 0x11c3d98001054a) (w 0x213c10a86171896 0x1dcc3ca876501a6 0x12dc05580050f42 0x1edc02780330882))) (q (q (w 0x1e8a000c7830126 0x245a1403393be 0x24e0048998809f 0x2ae0cf85290a05) (w 0x1bac3838b0f1919 0x85444d82a10c2a 0x5f600489aa82f7 0xa1c33c83d90fed)) (q (w 0xe520c5c11b021a 0x2447d41b38012 0x75e657875e8373 0xe0c2e280d109b9) (w 0x1aa442586d505e2 0x20420edc6210d72 0x153444383930102 0x56a0f2c0091252)))))) (q (q (q (q (q (w 0x1af4302804b01a2 0x10f4195821108ee 0x1ec443d8c6f092a 0xd940ed879503ca) (w 0x1ae444d88bf0662 0x188410a88bb1096 0x43d784b302c2 0x1e841d587b70ee6)) (q (w 0x7963d180e1000a 0x7b621284230b71 0x16920fac0ff07a9 0x1a6a0fbc40d1186) (w 0x1c40358769084a 0x1e84224843102ae 0x10945284071800a 0x1c422187f30a12))) (q (q (w 0x1aa41c1846f08da 0xbc431086b91096 0x7da100c0050f42 0x66410080330a86) (w 0x7d43dc82a50e4a 0x1ae42f387150f46 0x1962019c7950c42 0x10341d283330d8e)) (q (w 0x1ae42f3870b04c6 0x1a1438186cb0c42 0x1b1c22187f283eb 0x1b2c0fa836900e2) (w 0x1e8431086b90d52 0xda403841f5800a 0x30c2038c493066e 0x12b40fa82a50402)))) (q (q (q (w 0x1ecc26b898300e2 0x1e843ca82f10066 0x1c5433a87a3000a 0x1b4431086b90bce) (w 0x4443744033842a 0x163c25285ab097a 0x1c2c1d185830b1a 0x122c30e82150da2)) (q (w 0x7dc236846f09f2 0x188435c87250332 0xd02088c5e70e2a 0xcc401f897b062a) (w 0x11bc23681110892 0x1c5400284f903ee 0xdf431086b90bce 0x44600487250332))) (q (q (w 0x6640888c8b01e9 0xa9421f87250412 0x155c2a380ff0f72 0x187449487a307aa) (w 0x1ebc3db80330916 0x19fc212865881ff 0xda423b86bf0cfa 0x446224840d07b2)) (q (w 0x2041ed41f589ae 0xe341c982e91306 0x7d419880090a9a 0x58400287a1110e) (w 0x188435c85e70e16 0x20600482150da2 0x4420fac82308ed 0x188435c85e70e16))))) (q (q (q (q (w 0x1a6c00888768223 0xfe421283f702b6 0x4405487e48023 0x108c0fa40a98746) (w 0xbbc0fa4207884a 0x81c3f283fd07c2 0xcd419e80a904c6 0x20425887b10222)) (q (w 0x1c2c49481610f42 0x1884354884b0bce 0x135c00282150da2 0x20600087af0f6e) (w 0x17fc2eb82cd1721 0x10941cf40a98fca 0x15340fb42078152 0x81a0fbc5610f62))) (q (q (w 0x6640fb846f08da 0x1ecc04082a50e4a 0x1ae4019837d01fe 0x1884377870b0e2a) (w 0x59c00287a10bce 0x43d787a303ca 0xce07087b70ee6 0x1da419c80d100f1)) (q (w 0x1b4431086b900e2 0x143d083ad042a 0x1e841cc83390022 0x854368884b000a) (w 0x188435c840d04c6 0x11d41ee80a88023 0x1bbc1cd839910ca 0x3402038c5e70e16)))) (q (q (q (w 0x42c1ea8d15013a 0x108c1b1840680f3 0x1c43b48431084a 0x62a040c0050f42) (w 0x21ec2b98575097a 0x1c2c2c8814f0646 0x226c36885e70e2a 0x1ee40408795042a)) (q (w 0x1ebc0a9815500f2 0x2a60b381610882 0x3fe42d84b10a55 0xef4005822305cd) (w 0x2400f89290792 0x16bc2c780fe829f 0x11ac15285e70e2a 0x270c054814f08c6))) (q (q (w 0x2043ca810b0a8e 0x54c0aa80790f72 0x58422087af0f6e 0x2a6004800502ce) (w 0x12cc35b87130f61 0x1a0a07fc7b9000a 0x109421188eb06d2 0x341ff87b11612)) (q (w 0x119400583a306a2 0x57407f870508c6 0x1e5400f80a90f66 0x1e43dc82a50102) (w 0x1e84085815302aa 0x1c54220816102ce 0x1431086a90bce 0x241ea87b70f5e))))))) (q (q (q (q (q (q (w 0x7fc2ae8be880f3 0x20dc201875f0746 0x20600486a91096 0x144c093802d0015) (w 0x1a9c2328b2d08be 0x3040ab84310662 0xf5468a86210102 0x2743b980791252)) (q (w 0x1e54178803302c2 0x143d080010f5e 0x2741ea84110012 0x1d32040c03302c2) (w 0x289c201806b0732 0x212c00287a102b6 0x2a61cd86210d52 0x117c07fc1710015))) (q (q (w 0x10c419886a7165a 0x2e6405480c102ae 0x24a41ea8d1510f6 0x1b444c18161013a) (w 0x1e843d782f1042a 0x12b2054c009000a 0x1b1c49f86cb09f2 0x2c016839906e6)) (q (w 0xe8c12c845f024e 0x56c3b4840300c2 0x345431086a91096 0x85436889831252) (w 0x1c1400287a105e2 0x12b20a9c00907aa 0x1aec36586130676 0xe6416a84230d8e)))) (q (q (q (w 0x55c06880cb0862 0x260c25280a902a6 0x1e5417880810f66 0x1aa42f3870b0f42) (w 0x1410a86d10c42 0x1dcc03c87b70f5e 0xcc0b0809d0002 0x2c0918d008103)) (q (w 0x7c1ea8d1504a6 0x12c40a785ba8153 0x54e2a389c50646 0x1c942cc82a114c5) (w 0x1dc3d9803709ae 0x28a40bc820b02a6 0x5cc625824902b6 0x58c3b2884f01a6))) (q (q (w 0x274040837d0152 0x5840b387a10f72 0x188442585e70e16 0x1ebc00282150c2e) (w 0xcc3b980790f6e 0x10943a640778002 0x1da4513840300d6 0x1ec2040c2f102b6)) (q (w 0x10c419884fd0a36 0xdb428f808102ae 0x12cc2c886790b56 0x179c38a80050f42) (w 0x1ebc31086a91096 0x184c4eb40818332 0x289c201806b014a 0x1ae354884b02b6))))) (q (q (q (q (w 0xd0c1d084ff0721 0xfc30986910d3a 0x344065843106c6 0x1c4040806b02ae) (w 0x59c00287a105e2 0x854368862102c2 0xa9439286b10f5e 0x3d464586f2807f)) (q (w 0x16ac235800b18ba 0x58c2c8867904a6 0x175449485e70e2a 0x7c15287250332) (w 0x1e403b803f0f2a 0x422087730f6e 0x3d2035c0090066 0x1c649489c11836))) (q (q (w 0x56c00580c10161 0x53c038806100fe 0x345400285471386 0x1c600f892907aa) (w 0x82c64d851102b5 0x1d9442780d31896 0x1c14005800d04a6 0x1ac03887b302ba)) (q (w 0x66401f8795003e 0xa9435887250412 0xf5403c80770baa 0x59c3d087730f6e) (w 0x188442580330882 0x400282150c2e 0x93a000c7830012 0x24c3af400d805a)))) (q (q (q (w 0xfe2d482e68067 0x1192035c0e303f9 0x49c061407194d2 0x2a4c2f240778012) (w 0x15e42c783a313ea 0x18c3af40798aea 0x1ee45d78bb68103 0x167c4d640938ee6)) (q (w 0x141c3098b78813b 0x10ec4e340a58346 0x1b3c0108aa28153 0x86004855109a6) (w 0x2c6056828101ad 0x79c0e485c705a5 0x66c3088c4e8187 0x1c9c17b828d0226))) (q (q (w 0x5d4245861d041a 0x35e0aa82888197 0x30e06180cb046a 0x96c07e80ad0ebe) (w 0x113430b864f0c3a 0x1e8406982150916 0x3143b2820d000a 0x193c06140ad8ee6)) (q (w 0x113412d848b0c3a 0x185c07e820d01a6 0x1d9400287a1042a 0x7ac28e40c3818a) (w 0x5540e888af031a 0x32e0d1848b0c9e 0x46c47f802513c5 0x246c12d898c804b)))))) (q (q (q (q (q (w 0x7bc0f5817505a6 0x50c45782c103ce 0x55408b88ff004a 0x122c32782150c2e) (w 0x3143b280050f42 0x12ac04940258f62 0x22bc0ba8b090d9a 0x122c32787b102aa)) (q (w 0x1e7a071c51911ba 0x38c318883702b2 0x188442587b101a6 0x1eca071c0050f42) (w 0xe1c07140cb8196 0x1d7c09680ad096e 0x1dc2071c0c50eca 0x240384025804a))) (q (q (w 0x5b4428824c80e3 0x1c41a582e7146a 0x152c069810b02aa 0x122c32782150c2e) (w 0x215a038c0050f42 0x34c03880f598c6 0x143d084af0ebe 0x1b3c1968d0680e3)) (q (w 0x2d6c1748bc10bbe 0x96c2c683a30a12 0x5b4126824b0412 0x252c05482e7146a) (w 0x1aa430b80710a5a 0x1d940698621042a 0x152c25780050f42 0x2b4071812d0262)))) (q (q (q (w 0x38407a4071818a 0x1e84062876501a6 0x1c43af812d000a 0x96c0b681de80e3) (w 0x85430b844d049a 0x1c2054c48b0c3a 0x1c63b980470282 0x246a056c17701f9)) (q (w 0x92a071c1ef03d6 0x2a140bb81e713ce 0xf5c16e833e8227 0x1a7c3478687014a) (w 0xc30586090226 0x1bc034820b053e 0x20dc42b8889135e 0x193c3b280d30196))) (q (q (w 0x122c42586a90c2e 0xe2c3d08621042a 0x1c425880c50882 0xe3af80c30f62) (w 0x185c32781130f5d 0x26bc10a848b053e 0x1e843b2802501a6 0x3143af8003000a)) (q (w 0xe03187b100e2 0x2512012c0d300f9 0x2d2a03ec177105a 0x2a451181fb0e26) (w 0x181c3af825b0a9e 0x34c259820d0186 0x185c3d987650f42 0x2960628005042a))))) (q (q (q (q (w 0x1e84069815500f9 0x21f445c407d800a 0x1bc0348c630036 0x82c03e885700c2) (w 0x1343af81a71452 0x85430b86d1014a 0x1c400184f90f5e 0x1d9400287a101a6)) (q (w 0x384012404d818a 0x1402687650f42 0x26cc1254025818a 0x78c0cc816d0e4a) (w 0x29610a861703c2 0x1cc2054c1c10739 0x153c05281fb011a 0x23603080c50eca))) (q (q (w 0x6c0cd81971235 0x38c105824b0e42 0x69c514806f00d2 0x185c368808d0ebe) (w 0x38410a802510ae 0x13e402687af0f66 0x1e8406980710006 0xe0628765000a)) (q (w 0x18a40b580a90201 0x295c125801b032e 0x1bc03487af02ee 0x215c30b86d10c9e) (w 0x1e8406982150916 0x960628765000a 0x1f4089829f0e49 0x1d7c30b864f0346)))) (q (q (q (w 0x1ec403182150916 0x1d9400287a101a6 0x1f2026c7af018a 0xc041875f102a) (w 0x1c43d780c50eca 0x69c106802480c7 0x13e40318bd10ebe 0x1e843b280d3009a)) (q (w 0xc03880c5000a 0x9610788a88007 0x178a001c0030ee5 0xc74215404d8012) (w 0x354036850880c7 0x19c44d08a570036 0x198c27c817705e2 0x6e10a86d10916))) (q (q (w 0x141a038c00900f1 0x226c2bc83a3185a 0x119203cc009042a 0x2423440838012) (w 0x2960048392811b 0x267a054c0091569 0x2436440c38012 0x3860048a928197)) (q (w 0x1c12071c0091395 0x245d841018012 0x4b6004835a8227 0x2f32098c00916c5) (w 0x2460941418012 0x54e0048aae829f 0x1f520abc00915bd 0x24443415b8012))))))))) (q (q (q (q (q (q (q (q (w 0x58e00486c482bb 0x3920b3c0090369 0x2411140e58012 0x5c600487d282d7) (w 0x15aa0bcc0091009 0x2449b418b8012 0x1560048054831b 0x7720dac0090f25)) (q (w 0x2402941c18012 0x7260048c5c80a7 0x23120e8c00912a1 0x159c45d40098012) (w 0x77e2a7875e83bb 0x1d7a0d6c1ad0ebd 0x2143af417f82fe 0x6de0e381b6810b))) (q (q (w 0x1d7a0d5c1ab0ebd 0x71c04441818302 0x7660ec875e8113 0x1d7a0f0c5550ebd) (w 0x71c48141e39232 0x7ae0e3881083cb 0x1d7a0f7c1c7112d 0xd643af41fb8be2)) (q (w 0x7fe3ff875e83fb 0x1eea103c92f0ebd 0x71c45e420b838e 0x6260e381888423) (w 0x26fa109c1c70e11 0x71c3a94217838e 0x88e0e38796843b 0x1d7a0b3c1c702cd)))) (q (q (q (w 0x21c43af404f809e 0x8be0e38a54845b 0x1d7a101c1c70405 0x5c43af4233985e) (w 0x5e60e3817882e3 0x1d7a11ac3210ebd 0x29bc3af4239924a 0x93e452875e8493)) (q (w 0x1d7a12ac68d0ebd 0x297c3af41c18382 0x2c6058875e84b3 0x82082c1050ebd) (w 0x143d04021838e 0x9961d58408838f 0xfe277803f0b99 0x1e0a000c0030001))) (q (q (w 0x109433d42678006 0xc652b803084d7 0x91453d8485002d 0x181437f859a802f) (w 0x47422383e101aa 0xeac163824d14ae 0x1e04106817703ba 0x1754001876d0f0a)) (q (w 0x1ae424586630a32 0x47610a889b0c42 0x1020eec0d50c09 0x3c0de81a90142) (w 0x23dc123824b006e 0x3e0bb87231002 0xa8447b816f0951 0x10040078775041a))))) (q (q (q (q (w 0x80c04d404183e2 0x16a449482e7005e 0x147c2ac84d50ba6 0x200403081990a2e) (w 0x253453d81f10e46 0x66c254409b8a9a 0x1dd410680a1851a 0xb2412e87490136)) (q (w 0xc020825b04be 0x1bbc33a85d509f2 0x1874331864f0bce 0x47410a889b0916) (w 0x153405481eb0662 0x3a42598211038e 0x26e3d980010b66 0x29ec12d81cd0e91))) (q (q (w 0x71c43488070842 0x1ebc0bb84ba8153 0x30c25280a909aa 0x3a4000809b154a) (w 0x3c200409b800a 0x774306400f83e2 0x83452b819b049a 0xdc007825d0ee6)) (q (w 0x13e40bb87231002 0x974050400f83e2 0x1dd410680410592 0x42d984f9001e) (w 0x23da007c1c70baa 0x1de41bb879b0062 0x19d41208267001e 0x1874331864f0bce)))) (q (q (q (w 0x3a410a889b0916 0x1e52007c09b038e 0x71c10a86d10ce2 0x455284a50f5e) (w 0x3e074809b001e 0xd445558a690091 0x31c40cc85408063 0x8343dc81df0f06)) (q (w 0x12cc00780030ee6 0x1ebc0568772806f 0xdc2458663038e 0x129443e80ec806f) (w 0x1bc48d40418422 0x1c8c0d0819b04ba 0x7c40e78401087e 0x1e8c3c182a50f66))) (q (q (w 0x5dc00d87950082 0xc3d787730f72 0x19d40e38037001e 0x122c30e864f0bce) (w 0x3e07482150da2 0x6e53d809d19e1 0x3e05a817d001d 0x62a01bc2370391)) (q (w 0x5d4126404186a2 0xfc2e8404981aa 0x7c42ac403f94f6 0x29ec13f8ce48137) (w 0x9b408b826e8143 0x3f44c6818f030a 0x71c245866301a6 0x164405580ad841a)))))) (q (q (q (q (q (w 0xebc2ba851911ba 0x85444d84a70af2 0x1c2061c1c7041a 0x1e8c06187b90206) (w 0x129c10680f109d2 0x1ec43d787731a2a 0x85444d8003038e 0x211c4fb4071801e)) (q (w 0x6bc03840c38266 0x17a42c7805280e3 0x1e3c14f87510902 0x287c36e810d0f6a) (w 0x1e1c10681590346 0x1874001876d0f12 0x14e00780710916 0x52c1f480b7079d))) (q (q (w 0x327a06ac48102ae 0xd4c0e782a1019a 0x68c50f86dd006a 0x12432787b10286) (w 0x3c2458663041a 0x35a01ac1f1038e 0x1f0450f86dd0596 0x14c3b9820d006a)) (q (w 0x3c038848b0c9e 0x3c5c98728806b 0x78c02e4049806a 0x2a2029c0010092) (w 0x217c500848509de 0x90c390405d8586 0x32c43c181c3059e 0x147c1b387e1053e)))) (q (q (q (w 0x19d430e88dd176e 0x179c24585190a0e 0x129402987b10346 0xc2ea80010092) (w 0x1263b98035001e 0xfca019c0331251 0x167c23d8437077a 0x1bcc02187b880a7)) (q (w 0x632021c7b10f66 0x10a029c55100a6 0x1dcc02480010b66 0xd6133800f006a) (w 0x10e0ce81e91001 0x129c0bd81910635 0x2374368848b0c3a 0x85444d820d0a32))) (q (q (w 0x714146404984ba 0x1c0c31a819f1432 0x1e144828c8d032e 0x1b44245861d0f0e) (w 0x71a038c2151136 0x2a63b9820d040a 0x2a403880490f5d 0x155c0018773041a)) (q (w 0x42d985d5006a 0x23b2024c00f0f62 0xf8c1158b27030e 0x16143458729047e) (w 0x400784b10092 0x12601a8047000a 0x15e42c883af0159 0x129c07880ab0aea))))) (q (q (q (q (w 0xc3dc87af1a2a 0x85444d87b1038e 0x3c024851911ba 0x273a038c773041a) (w 0x2a054c5471386 0x14fc07080770792 0x15240eb8259045a 0x24a40578d1507aa)) (q (w 0x26402d853e8157 0xcdc218856500c2 0x2bc3ca80ab0f46 0xf5449487af020a) (w 0xc2a487b1038e 0x12403880350482 0x26ba038c001001e 0x1ee43d782a500fa))) (q (q (w 0x1dcc038848b0cc6 0x3c02487b104ce 0x3c0238034801f 0xd65328100801f) (w 0x78402781410625 0x1c600787648093 0x2aa201fc279007d 0xf242b8407d8dc6)) (q (w 0x4fc00f800b044e 0x6cc02a8b388157 0x17f403840ad8aa2 0x14405340af8002) (w 0x16c3d180550236 0x29e401f80c31402 0x13400080af0aa2 0x345403880cf000a)))) (q (q (q (w 0xc3d887731252 0x24a01fc0df096a 0x269446e87b1094e 0x146001804d01be) (w 0x27cc0a4808f0149 0x2c06c80b70246 0x24a409f801f14ca 0x8a047cd1504f2)) (q (w 0x1343d182670236 0x1ee406f87b10ee6 0x27b43d94023807e 0x154453c8023011e) (w 0xfc3dc80510f5e 0x425a89a511ba 0x1ec40d18071019e 0xc3b9804d01be))) (q (q (w 0x2ac03e88ec8047 0x7c47e800a807f 0x46c68f89ae80a3 0xfc3dc80510f46) (w 0x1ec4002813f0962 0x9e4161886c807f 0x3454325800a80a3 0xc0388001027e)) (q (w 0x1ec04e80ac80fb 0x345413c892900fa 0xfc00180710002 0x13400187730046) (w 0x6e403880df0002 0x8c450487688047 0x95c12884d50182 0x17cc253816d0972))))))) (q (q (q (q (q (q (w 0x345413c80e90f62 0x15ec3f5879505e2 0x8c0e380030f5e 0xfe00787650002) (w 0x1c606e817f04ad 0x3c3b2827910dd 0x1ee415282d080f7 0x345413c877300f6)) (q (w 0x3c3b280e90f62 0x4133803f0006 0xd5c093808c80f7 0x171428487a30746) (w 0x1d940f7800b0182 0x1e5417883d5001e 0x1ebc31086a90046 0x3203ec1c70006))) (q (q (w 0x36007876501ba 0x49c3dc8cbf01a9 0x17cc3d1856302da 0x3043d885c50346) (w 0x140f7800b00fa 0x1d9468a877307aa 0x8c3ca82f1001e 0xc3d786210d52)) (q (w 0x84c4f9407d838e 0x3403e821901b2 0xc68a827907aa 0x1ec000800f0eca) (w 0x111404687a2801b 0x1ee415286b10216 0x142421083a30c76 0x94406082090ed2)))) (q (q (q (w 0xbc468a827904ae 0x30d203ec331038e 0x1f2046c1f10046 0x99c24b808d02da) (w 0x20f434a807b001a 0x1e543b987af0af6 0x3c3b281c70006 0x24a2006c0230002)) (q (w 0x8d45f9407b8006 0x1c45b380d90016 0x60c0c084c50466 0x1ecc00680050046) (w 0xc68a827900f6 0x1f6000800f0eca 0x51c1d581270f45 0x2f4104857900ae))) (q (q (w 0x94410c84a50016 0x140118b67197e 0x28c40e3827907aa 0x3c3b280031a2a) (w 0x5b43cc8266811b 0x85444d854b011a 0x15ec41e807b001a 0x8c00087b30f2a)) (q (w 0x9a4444408d80fa 0x2f4005820900ae 0x5b465f82510432 0x2343d881a30cce) (w 0xf5403d800d1462 0x1d9468a82790ee6 0x15ec41e807d001e 0x400187b30046))))) (q (q (q (q (w 0x1ecc05a800c811b 0x13bc3fd408f80f6 0x186c3da80f914ca 0x42c14f82a5028e) (w 0x1b9430e82931962 0x12942c0857d176e 0x34541ea80510f72 0x1ec40d1800f0eca)) (q (w 0x24e10480030ee6 0x236436d86ef1139 0x133c03b84d50f46 0x32ec04e830f05ce) (w 0x36400580570126 0x1dcc002825704a2 0x1f413c80230f2a 0x23c3d885211462))) (q (q (w 0xf5404680510f72 0x345403d87b3001a 0xc000800f0eca 0x173c2c7899680ef) (w 0x20c277843908d6 0x23f400581270012 0x141425287a30662 0x237442485b111b2)) (q (w 0x1dc0b686670c8e 0x23c3d881a30a42 0x8c3ca87731462 0x1443dc807d04f2) (w 0x1ecc00683d5011a 0x3c3b28d1500f6 0x12e2006c0030002 0x129c5db81e7149e)))) (q (q (q (w 0x1dcc00687b10286 0x29ec541800880a3 0x340008a2503ca 0x3441ee806280ef) (w 0xeac2e286d51176 0x14403b87a30236 0x125c17883310932 0xf543b981650f5e)) (q (w 0x1a5c25985b31a2a 0x237436f86b90d52 0x71c2bd87eb134a 0xc3ca80750002) (w 0x54201fc023007e 0x29ec47080bd00b6 0x9e465d8ce507d6 0x1d940018d1507aa))) (q (q (w 0x3401f84eb001e 0xb4044403f8002 0x1e8c5ae80990012 0x1ec40a1833703ce) (w 0x1d424b833102fa 0x1ebc2bd86950122 0xb840118795038e 0x345413c801b00b6)) (q (w 0x3c3b2800307aa 0x403d800d007e 0x1d9403d803f0dce 0x6006800f0002) (w 0x268c22840038506 0x5c418440098002 0x2c0c5d481d9054e 0x8c45c3400d8002)))))) (q (q (q (q (q (w 0x415a800d157e 0x8c429e85ee801b 0xaec26384811072 0x17b2007c0010252) (w 0x74426384811442 0xf5400780010576 0xf52007c0e9001a 0x3c00dc001174e)) (q (w 0x281a007c0e9001a 0x1f0c3e2842d1162 0x8e2f3870b0ece 0xfe3d786f31431) (w 0x202028caff0001 0x280c3d7406381d2 0x15ec3f581c70f2a 0x1343d987b70046))) (q (q (w 0x2c4074800f00c6 0x8e01f87b0801f 0x201fc21f0001 0xadc00040778562) (w 0x1f60d8800080f7 0x2046c1ad0001 0x4ac000408f8452 0x26609480008127)) (q (w 0x204ec1250001 0x48400040a58566 0x2ae14a8000814f 0x2057c2990001) (w 0xa5c00040b18536 0x30e15d8000817b 0x2066c29d0001 0x228400040cf8356)))) (q (q (q (w 0x3762df800081af 0x206fca490001 0x2ec00040cb8196 0x38638c80008177) (w 0x2076c1fb0001 0x7f400040f1946e 0x3f60ff800081f3 0x2080c1130001)) (q (w 0x4c400041038f52 0x4364138000820b 0xaba089c8290001 0xc08f41178006) (w 0x47664780008237 0x208fc1630001 0xc5c0004121860a 0x49610b80008247))) (q (q (w 0x2093c21d0001 0x1f6c000412996da 0x4c64db80008257 0x2099c22f0001) (w 0x283400040e581ca 0x5062638000827f 0x20a1cc6d0001 0xc30741499482)) (q (w 0x54649880008297 0x20abc2390001 0x93c00041598492 0x596112800082c7) (w 0x2097c12f0001 0x6d4000417188a2 0x5fe51d800082f7 0x17820c0c1c10001))))) (q (q (q (q (w 0x11cc00040038006 0x6161f380008307 0x20c3c45d0001 0xedc000418d83a2) (w 0x6463018000831f 0x20cbc82b0001 0x6343dc400191ea 0x1ebc38e85630662)) (q (w 0x6643d987b107aa 0x5ea0c6c00f01d2 0x1ebc3dc8099094e 0x6c3d987b107aa) (w 0x1c54469800f031a 0x3e07485e70af6 0xbc409680d30e21 0xf543d787950132))) (q (q (w 0x1d940e380cf00c6 0x113200dc04d01d2 0x34c104878304c2 0x1edc1ea8099019a) (w 0x1d940e3801b0102 0x12c400780e101d2 0x21437b400f81d2 0x33200dc1e1025e)) (q (w 0x6c0c1800b0126 0x1adc0c0401b803e 0x50405e87b9053e 0x1edc1ea80990f66) (w 0x66400d4063818a 0x129c50180790f2a 0x1edc03182090436 0xf5404c87b10f66)))) (q (q (q (w 0x1ebc0e3857b0fd6 0x6e074800f018a 0x24cc03880cf0015 0xf5400d82790256) (w 0x24400780c51a2a 0x954014804e801f 0x32143d1401b810a 0x6643d887950f5e)) (q (w 0x13407c857b11a6 0xa600780ed0966 0x18e05780c307a9 0x13407c800d0052) (w 0x36259800f01da 0x66425981590045 0x48a006c149001a 0x2600483d50186))) (q (q (w 0xf5400480c316e5 0x179c38586330b1e 0x3404680cf0102 0x2407880628013) (w 0x66404684ca8013 0x108c61985aa801b 0x26340b987690b6e 0xa7c10481c701a6)) (q (w 0x1c5400680af019a 0x122c2f386630e16 0x1edc3d787950f72 0x2402687650f66) (w 0x22dc07c4009801e 0x1084507400d83be 0xb402785ff004e 0x24a4427811d05b2)))))))) (q (q (q (q (q (w 0x1edc0b88d1507aa 0x213c0634023800a 0xa63b2816301fa 0x1bcc02480e70035) (w 0x198c37780610052 0x8c24585e710ae 0x55c00281c701a6 0x1ecc3b280090216)) (q (w 0x6e00787af0f6e 0x3405584b3007d 0x76c088400d811a 0x30c00687b1187e) (w 0x5c40c283d502c2 0x1e8c3d7810b0baa 0x360e380050f2a 0x1ee410081db0021))) (q (q (w 0x6c3ca81c7001a 0x1edc3d787d70f46 0x3c004810b0f66 0xac1d5810c8013) (w 0x7401380070a12 0xb64027804905d2 0x360e3800502ae 0x126c18e83991459)) (q (w 0x30fc17887690862 0x3454494800d0f2a 0x34c07487b10102 0x1ecc3d787a3038e) (w 0x24400780090eca 0x260c17480328013 0x36062857b0fd6 0x21ec00680910f65)))) (q (q (q (w 0x2407487af0f6e 0x1e540ed81c6801b 0x343d787a30f6e 0x8ec090400d801e) (w 0xdf4103806b0016 0x39410d81650206 0x3c07484b1001a 0xcdc24d40098012)) (q (w 0x1e8c3ca82f10756 0x1340e387b10f5e 0x382006c00f01d2 0x2400680e90962) (w 0x3603b8ac68013 0xc1a004c1af0011 0x1e843d187650756 0x460848764801f))) (q (q (w 0x1e1c3c082eb0ef9 0x760a383d48037 0x2c2011c54d0061 0x190400140278412) (w 0x18a45534003837e 0x20f44a28721007a 0x332014c1770af6 0x83c014802b8332)) (q (w 0x5dc625824d0412 0x34c10a86170f0a 0xb651480088053 0x9340e782090055) (w 0x71c0698029005a 0x185c2bd883d0eca 0xa63d98009042a 0x136c12682f50049))))) (q (w 0x1d8c0bb85630be6 0x963c2878f0f0e 0x83c03788a90f61 0x73c12681d304ba) (w 0x940f8802d1896 0x1d940e3800901a6 0x185c2bd87eb107a 0x25842a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846763051877294220),(1,490950636385665034),(2,215),(4,46),(6,1581209),(7,981902378725695558),(8,11438098323972840677426),(10,47832514355238),(11,9335174026807401980018),(12,14161666199),(13,579421832443650284166796992576),(14,864794492884123788),(15,14698537099),(16,8523413689382341099567),(17,9298240006267967594703),(18,76170960747881613702881393),(19,103365502779443),(20,8855473088860211331187),(26,986398280094212210),(27,8671010166567827906707),(29,58830448975883),(31,1466482),(32,71032472540147878844317811),(33,91277847448042775972798509),(34,792727552393306248),(35,1974503),(37,517972787932028935),(40,120409476645021),(41,616563963110808357464184045682),(42,1071970524526157963),(44,139102919327858),(46,9335174024608378404919),(47,13873086517063852032056),(50,8539508527287539113596986302324758),(51,30830486416546749686562822),(54,7261870192064704909931283600498710),(57,69955653855569445169670854628402978838),(59,1581245),(61,1548445),(62,15771984011),(65,120960977551514),(67,70730646814484068185931814),(68,927820147581829167),(71,98415552807026),(74,16980517085),(76,14698127515),(77,13577312604388730609711),(78,10537361547),(80,1121528813870219417),(82,12953559197),(83,10537361555),(84,5111783787106199810167836115632335),(85,12617924778),(86,8523350638984000815243),(87,12617859226),(88,103366039781530),(89,1121520566727778418),(90,1925351),(92,16174817436),(93,14765236371),(94,12617924762),(97,16980091037),(98,1581239),(101,120410080436338),(106,626463856463079546645904564339),(107,1515674),(109,114857251103395483030028348),(110,100616455241842),(111,129205234016395),(113,8781704141259211899078),(114,12281856078),(117,101167352037490),(121,127007485706375),(122,113252851990550),(123,1121528813869801586),(127,64383085109611325142737034),(128,120960977617053),(130,120410080772243),(137,16980394098),(139,558479891851706396),(141,3320540048901900681222),(142,10537361542),(143,986405979695439987),(146,1053940179675463727),(147,8633769856713981050927),(148,1515690),(149,120408805556381),(152,106114818744474),(153,128655478374447),(154,108203325485551235583762470),(159,120959165169803),(161,12349530278),(164,1392794),(165,513438398019862546),(167,127007485730951),(168,132504104444049),(169,986399382491603098),(173,130855776641163),(174,129206508986507),(175,517972787999858726),(179,8634062632473685024815),(180,1071983718800376009),(181,1085481323139833991),(184,16980295873),(188,1071983169044275247),(190,1974507),(191,2040001),(193,100617327558790),(194,14362312768),(195,100616723734642),(196,126455045472303),(197,8080637785666051260531),(199,8670816491989286207622),(200,139100503122067),(202,2072765),(203,139100167577754),(211,8486321959278500765718),(217,130855776862350),(219,128654337196079),(227,86),(229,134155586650226),(237,4464630036425815547983),(246,63145794036039231885188840001720819769),(249,932350685781024902),(250,4575211411229903487004),(251,63145348026064927664573552429346816026),(252,4132358929828079271952),(261,8855301926233163530287),(265,126455045496879),(266,420),(272,12013690994),(273,8633846428353745231919),(297,1499271),(305,50583642456090),(306,75259875432023017860251670),(309,299608391316660265001536274438),(315,16980541660),(325,66498779098929819039178891),(337,623996742056138868812214173756),(373,4612203991214515216463),(416,32039633624114613744893962),(444,1071983716048068679),(449,104584702257691367991533587),(463,378345254753468432),(490,1573020),(498,11437499269896189689875),(510,1540279456911474758),(512,11806425149670160793647),(513,1540278906820018198),(519,623994323983066610743913406543),(531,74962256289190369471160367),(536,463918595677175822),(542,4612231017210795745367),(548,1558295504352788506),(550,30790016974870),(554,563013732679770189),(555,1558295504352829451),(581,432),(586,1558304301049856011),(588,1540294300318351379),(599,129208120270962),(601,15436898419),(613,9298240005717674803242),(624,2535600816102105108162437013962792),(626,9187437916593593720982),(627,4427691511731091505192),(637,1032479775976032704315389599826),(643,58830449360938),(644,47834259308566),(652,416),(688,563012083009683516),(701,424),(709,1693419987324829752),(721,1139527816330846322),(723,12765664863547799822362),(725,1711436585663037500),(738,103367400792108542871592982),(755,413),(764,4612167953621134778447),(765,28723617905),(779,3449143),(780,31435871654542306642878486),(783,544999334170386520),(784,428),(787,856730677555863171585989828686),(788,222654258888719),(817,3547447),(827,3547457),(842,3481935),(850,3449175),(852,3514711),(859,4612231017211802509372),(860,3514715),(872,3449191),(874,4243215057748501389391),(876,144),(879,3506368),(888,3481969),(889,138554573144173),(896,824242854582960266),(912,26391433527334),(913,463901001410535438),(919,1080969473349509184),(942,1697887849535553558),(999,1278104),(1003,136354877808745),(1011,1058466323519627468),(1037,13577348635934796931113),(1051,1288072927291588630),(1054,3481903),(1060,3416445),(1061,3514655),(1063,136352328237113),(1067,1745010702),(1071,1139547609687883890),(1073,3416411),(1085,128658296430691),(1094,138553096110173),(1098,12282175635),(1101,3449203),(1102,111230473644551600002105391),(1107,198180375044898822),(1108,3947814924598514958342),(1114,58032387354609374378450970),(1117,517964540790104090),(1119,12765664862997775466522),(1125,139104396075228),(1127,8338910223695174844530),(1128,12684861564),(1134,3416427),(1141,14020088508102268911676),(1142,76473745587107379573063794),(1154,8634112159971199967296),(1159,1914056233065988110),(1172,1573008),(1174,114852565094406983399596124),(1177,101167351931027),(1186,463901001343385614),(1195,1071970524055822351),(1222,1396163716999209010),(1234,3408064),(1245,136905372827879),(1248,129207314800782),(1249,8781686127410928017613),(1256,1842040971433844776),(1257,26297235985448724523532298),(1269,31435871731116144759070767),(1271,1504245711217672239),(1278,100615582826610),(1292,517973337956999210),(1300,126456051392551),(1308,517963990832963606),(1325,1135039612953878729),(1330,121510733349021),(1334,199018786078797),(1338,111225640025577860217970735),(1341,136903761952921),(1347,522480784801194034),(1358,1499200),(1359,14020088512500851777563),(1377,4427745561524495286344),(1387,15503941839),(1414,222657211752454),(1427,16980345011),(1453,1540279456911474743),(1468,224308023312483),(1490,7969898747490334834833),(1567,119860592730187),(1573,1396163716999208998),(1585,13824811023),(1591,111829881547431942942285874),(1665,12953551027),(1672,1245328),(1674,1573016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569185 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9a015c0c301a9 0xe445340278332 0x2864283804b0a52 0x7e2016c8a9128a) (w 0x251416681930376 0xb6c494808b0e46 0x96c2ab872303ce 0xce0cc81488063)) (q (w 0x15ea01cc1770e41 0x3241f2403d921e 0x12e01980388093 0x13603b80d705ad) (w 0x1d94004804b0f5d 0xc4009802c8097 0x241404387870f1e 0x312c02482cd0326))) (q (q (w 0x185c0e387af02ee 0x5f40268009042a 0x6da009c7650096 0x9dc058823d027e) (w 0x5c404a88cb164e 0x140048013032a 0x4c02680288027 0xb603684028053)) (q (w 0x1d5c0a68223015d 0x24b414f846b027a 0x1e1c3c4872f0546 0x4c2018c10b0f1a) (w 0x60c09240499a06 0x9a025c009003e 0x20dc132803d0216 0x1e543d188d118c6)))) (q (q (q (w 0x212c06985d507aa 0xaa013c1c70c42 0x2a7c41b402b8132 0x1ee43ab87b70f2a) (w 0x13e22a89d2809b 0x1424031c39913a5 0x108c1d583830232 0x1e240398781106e)) (q (w 0x212c069877d0f1a 0x85431086b90d52 0x115c211806280d7 0xeac51c83830a12) (w 0x1eb43e587cd0f3e 0x188435c86a91096 0x126052804880c7 0x141ea802b1a29))) (q (q (w 0xf40de81168057 0x7c4200806d82de 0x213c3d98c631896 0x58416287650baa) (w 0x71c24586630cee 0xe0c08c804e80df 0x1e8c2c88423106e 0x1edc00787950f66)) (q (w 0x1ae4354884b000a 0x19403780630c42 0x71c3b280d3042a 0x18e0bf8782809f) (w 0xac41b80310f1d 0x212c3b280d30efa 0x71c2f387150c42 0x59c02840318012))))) (q (q (q (q (w 0x18c0188171009a 0x212c3b280d3000a 0x2d42f387150c42 0x612018c009038e) (w 0x6e0e380050036 0x1363d6810f0eb5 0x1463ac82eb0ea9 0x4e409d88eb0f4d)) (q (w 0x20dc0268051021e 0x212c0028627081e 0x179c38a86210d72 0x5fc00d404d838e) (w 0x4ca00dc031016a 0xb5c12d844d0412 0x1ac0b8804d014a 0x34c00280310036))) (q (q (w 0x2d400481c70eca 0x264019803c8037 0x1ecc0f883d518c6 0xc6004801b058a) (w 0x1ee43ca82eb0f45 0x1ecc3d881f1004e 0x13c1628009038e 0x2405a801b0062)) (q (w 0x1b6200dc0470eca 0x3d2013c0b902a2 0x240e3876501a6 0x6e00d80290216) (w 0x2d43d84031953a 0xf40cc812a8067 0xf543d98c6303e2 0x2400d8031018a)))) (q (q (q (w 0x13e13c8142809b 0x2a1c19983e103e9 0x42c104844904c6 0x175406180af0156) (w 0x1461d586210d72 0x1443dc82eb0065 0x7c401e81990736 0x1e543d187b318c6)) (q (w 0x5840e380c507aa 0x6c004804d0062 0x84c0834031808e 0x3042108279009e) (w 0x76c2e286d50f6e 0x1ebc3ca8d150f46 0x71c31086a9018a 0x2240a280968067))) (q (q (w 0x54c0038105005e 0xcc4041818b023e 0xf5468a80990862 0x2403a81c7000a) (w 0x1e5449480310f5e 0xc4019801b018a 0x54a003c0090036 0x6e2a8809902d2)) (q (w 0x4041df801901fd 0x24a400f8a6505ce 0x1a00ccd1507aa 0x94c025403195ae) (w 0xc425980290046 0xac00383d50132 0x1401b80408067 0x4d43d740378132)))))) (q (q (q (q (q (w 0x1ec40bf8a290f6e 0x1ecc10a86d1018a 0x5c401884b30046 0x1c00280090066) (w 0x82403d80bc8047 0x226c01084a50af2 0xeac28482e9042a 0x255c2244021838e)) (q (w 0xc631086b910ae 0xba4018810b0041 0x15443b280d30a12 0x1e8c1d583d5000e) (w 0x8601181c70012 0x15c04e80bf0039 0x1ec0f9800b015a 0x8412982791266))) (q (q (w 0x34541ea8929000e 0x10040aa806c803b 0x7c413080311896 0x198c3c182e90f66) (w 0x14245800f0cee 0x1e8c1d583d5026e 0x71c3b280d30f6e 0x164422a839e8043)) (q (w 0x28e401083190846 0xdf43b280d3001e 0x1edc3d189290116 0x8600281c70f66) (w 0x2b404e84830515 0x24a40c881f30016 0xce1298d1507aa 0x1e0c0f882c909c1)))) (q (q (q (w 0x148435b84551036 0x1ec401987b90b22 0x179c3778021016a 0x1e8c00e87b70f66) (w 0x1c2a880230012 0x1d5c08788ba803b 0x860e387a3111a 0x215c005806101e5)) (q (w 0x37c024810b014e 0x3143b280d3014a 0x2740db4047838e 0x11c16b80490252) (w 0x5c401080a5000e 0x740048023000a 0x14241748030803b 0xf741b281f48043))) (q (q (w 0x14242d388bf0632 0xa40698b5b0216 0x188435c86a90eca 0x11e0e383ab003a) (w 0x1261298189009d 0x7400485d5008e 0x4dc01187a31a2a 0x42c010404d87aa)) (q (w 0x9401480d30a9a 0x1ecc00e80070eca 0x71c01187a30756 0x740048049009a) (w 0x15c10540259a2a 0x94c0c8800b03e6 0x1c00485d5008e 0x4dc01187a31252))))) (q (q (q (q (w 0x7b43c1404787aa 0x1ee402f85910c3e 0x943db84d7008e 0x1c2c37787af0f66) (w 0x71c00e85e70e2a 0x1f5c514815e804b 0xf7423783410f5e 0x169c45f87b30632)) (q (w 0x3c3dc87a31472 0x5c431086b902fe 0x34c42b8069000a 0x42c0e380c50eca) (w 0x7401280c50052 0x1c1be80090046 0xdd405d800a803b 0x151c4dd80a100aa))) (q (q (w 0x296c00c4023829e 0xac00d8037068a 0x961ea801d000e 0x46408a817500cd) (w 0xc6413080311896 0x28e4331878305d2 0xdf4002848b001e 0x1d9406983ab0f6e)) (q (w 0x12dc2a38009038e 0x24a41ea8d150046 0x7401287a3000e 0x57444a800a801f) (w 0x34413540299a2a 0x1aa4284849907fa 0x16c000402b8c42 0x6cc071807b03e6)))) (q (q (q (w 0x11b4237802b05d2 0x146435c849509f6 0x53c68a83d50c42 0x1ee42c881c70756) (w 0x3c01487b10066 0x8c3db80250f46 0x1c4948547029e 0x3e68a83d5003a)) (q (w 0x2643d183ab0041 0x1d9400980d30216 0xf540038547038e 0x13a009c01d001e) (w 0x2e92010c54702f2 0x643f380d9016e 0x144e1804b0082 0x24a468a811d0a8e))) (q (q (w 0x94c1ea800f003a 0x63a011c0070026 0x1ee2012c11d00f6 0x31bc21e8209032e) (w 0x1e8c01287b110f6 0x843db811d0046 0x4c12982151136 0xf5468a800f0f5e)) (q (w 0x7400381c70012 0xb2003c01d004e 0x12ac536400f85e2 0x44a009c6cb13a6) (w 0x2200ec007095e 0x2d4213400f801e 0x54406281c70012 0x34543e78d1102fe))))))) (q (q (q (q (q (q (w 0x8401f81328043 0x1f3c05280070012 0x1c00b40219a2a 0x1c02c40178042) (w 0x963ae858a8047 0x9e29980950bd5 0x1bc453a836b073d 0x27ac177865f0846)) (q (w 0x1f5c30c824b004a 0x98400e87af1452 0x24a404580d30f06 0x5c3db81c70eca) (w 0xf5406180270f66 0x1b4401640178012 0x5f43d9401d8d4a 0x192430b801c804b))) (q (q (w 0x1e5463182f103a6 0x7ca00ec009038e 0xd444e080cb00fe 0x2b0a013c929000e) (w 0x26c236846f09b2 0xb2400181f70b56 0x5540cc8c4b04ba 0x2124377861700d2)) (q (w 0x85439180390d72 0x1e8c2fd89a50bce 0x1c0f8801d004e 0x34c00b87b909f2) (w 0x1e0c5148765038e 0x16cc00480b50f5e 0x213c00a4003804a 0x2405a8a290006)))) (q (q (q (w 0x1c02001c1c70eca 0x27f400ac02101b2 0x84003818700fa 0x3da001c3d50006) (w 0x217a00bc021000e 0x23b200ec0c30902 0x30c2d1805d0962 0x760028007003a)) (q (w 0x3bc056825b09c9 0x884047898d03e6 0x5bc27340258412 0x318c01e81d3033a) (w 0xcba013c57b107a 0xe2401a8a7b005e 0x14c0a7800b068a 0xc7c013801f0036))) (q (q (w 0x1ecc44e81f109aa 0x24a401084b7002e 0x742f386ef0b66 0x1ec400383d50f06) (w 0x9e00487650006 0x72c054858f01b5 0x312c10487950592 0x28a40d380b3001e)) (q (w 0x1401384b10f5e 0x1ee42f3871501a6 0x85436886a50c2e 0x1c1ea8783003a) (w 0x71c3b280030012 0x27bc0d289d2801f 0x132c2fc83830732 0x1ee43d88795187e))))) (q (q (q (q (w 0x85435289a510c6 0x1b7c425857b0d2a 0x9e3d987a3038e 0x2c4236829f0ac1) (w 0x140c5368199073e 0x27c31481d28053 0x133446786cb02da 0x2401484a50956)) (q (w 0x12dc2bd883d000e 0x15440a7811d004a 0x135418f802706fa 0x1ecc379889d03e2) (w 0x22c0028021002e 0x1ee42f386ef1252 0x185c4d288dd0f62 0xf543c1801d042a))) (q (q (w 0x1d940018009000e 0x5e00787a3038e 0x974467809f0295 0x69c0218c4b0412) (w 0x5c25887af1452 0x15ec30b883d001e 0x140698783042a 0x1d9400180090f62)) (q (w 0x29b2002c007038e 0x100427089d116f2 0x1c3d986f303e2 0x19d44d288dd0f62) (w 0x1ee400180090bce 0x1d9400287b704c2 0xec1bc89ee801f 0x20dc051811b0676)))) (q (q (q (w 0x49a00bc57b0d2a 0x6c1a2801902d6 0x151400b8795003e 0x5bc0bb8a29001e) (w 0x44625816d02ea 0x264011878304c2 0x4dc49487b10882 0x143db800707aa)) (q (w 0x212c10a861701a6 0x1d9400180090dbe 0x4cc0044017838e 0xf5406180110412) (w 0xc10a8617000a 0x2c340094019838e 0x17e41c189ef0232 0x1c3ca8c3f116a))) (q (q (w 0x237443187b1038e 0x1a5410a86a5134a 0x2436f884b0af6 0x2a009c7a30006) (w 0x2c4111815b0002 0x47403d80210012 0x3c2a28013029e 0x5d40b781771452)) (q (w 0x9840088c4b0412 0x5c00c87b90f06 0x24a41ea82150c2e 0x71c3b280030012) (w 0x52000c0050f6e 0x37407580fb008a 0x75401e816d03ce 0x66401080070012)))))) (q (w 0x61c03a857b107a 0xf54494800101ca 0x8400680070012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h48 h55 h59 h61 h79 h84 h86 h90 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2569185 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1228,(R Z2195 u59 59),(R u63 Z3271 63)⟩,⟨Z336,Z1439,Z2365,Z3639⟩,⟨(R Z612 u80 80),Z1779,(R (R Z2721 u55 55) u61 61),Z3845⟩,⟨Z961,(R u40 Z1962 40),Z2958,Z4069⟩⟩,⟨⟨(R u65 Z126 65),(R u90 Z1271 90),Z2223,Z3385⟩,⟨(R u1 Z420 1),Z1502,(R u127 Z2425 127),Z3704⟩,⟨Z650,(R u34 Z1813 34),Z2755,Z3882⟩,⟨Z1037,(R (R u40 Z2037 40) u48 48),(R u90 Z2995 90),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z221 65),Z1341,Z2276,Z3517⟩,⟨Z512,Z1542,Z2623,Z3749⟩,⟨Z707,(R Z1875 u33 33),(R (R Z2805 u86 86) u114 114),Z3924⟩,⟨(R u18 Z1087 18),Z2100,(R Z3096 u59 59),Z4158⟩⟩,⟨⟨Z300,Z1401,Z2324,Z3578⟩,⟨Z548,(R u98 Z1735 98),Z2664,Z3806⟩,⟨(R u16 (R u15 Z780 15) 16),Z1905,Z2898,Z4034⟩,⟨(R Z1179 u95 95),(R u34 Z2134 34),Z3220,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2200,Z3319⟩,⟨(R Z352 u79 79),Z1455,(R Z2377 u112 112),Z3649⟩,⟨(R Z617 u80 80),Z1790,Z2730,Z3854⟩,⟨(R (R Z966 u81 81) u84 84),Z1997,(R Z2962 u123 123),Z4075⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R Z2245 u48 48),Z3464⟩,⟨(R u65 Z443 65),Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3722⟩,⟨Z654,(R u98 Z1839 98),Z2762,Z3886⟩,⟨(R Z1048 u17 17),Z2070,Z3003,Z4129⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3539⟩,⟨(R u15 Z524 15),(R u16 Z1618 16),Z2636,Z3771⟩,⟨(R Z719 u80 80),Z1882,(R u127 Z2841 127),(R (R Z3931 u48 48) u112 112)⟩,⟨Z1130,Z2109,(R (R Z3118 u123 123) u128 128),Z4163⟩⟩,⟨⟨(R u15 Z314 15),Z1413,(R Z2328 u125 125),Z3591⟩,⟨(R Z560 u79 79),Z1746,(R Z2673 u50 50),Z3816⟩,⟨(R (R u16 Z803 16) u48 48),(R u40 (R u34 Z1916 34) 40),(R (R Z2911 u104 104) u128 128),Z4046⟩,⟨Z1184,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128),Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,Z2209,Z3325⟩,⟨Z382,(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3670⟩,⟨Z628,(R Z1795 u97 97),Z2739,Z3866⟩,⟨(R u18 Z974 18),(R Z2007 u104 104),Z2966,Z4103⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 (R u82 Z1323 82) 90),Z2257,Z3488⟩,⟨(R u65 Z450 65),(R u90 Z1527 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩,⟨(R Z667 u79 79),Z1852,(R Z2779 u50 50),(R (R Z3909 u48 48) u112 112)⟩,⟨Z1069,Z2083,(R Z3012 u114 114),(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),Z2306,Z3547⟩,⟨(R u15 Z530 15),Z1643,(R Z2645 u123 123),Z3787⟩,⟨(R Z723 u80 80),Z1892,(R u127 Z2849 127),Z3946⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z318 15),(R u90 Z1423 90),Z2339,Z3602⟩,⟨Z565,Z1763,Z2690,Z3829⟩,⟨Z924,(R u98 Z1937 98),Z2932,Z4055⟩,⟨Z1191,(R u98 Z2160 98),(R u63 Z3235 63),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u90 Z1264 90),(R Z2219 u123 123),Z3335⟩,⟨(R (R Z403 u80 80) u104 104),(R (R Z1497 u95 95) u125 125),(R u63 (R u15 Z2401 15) 63),Z3690⟩,⟨(R u15 Z633 15),(R u34 Z1801 34),(R Z2750 u125 125),Z3875⟩,⟨Z1023,(R u40 Z2014 40),(R (R Z2990 u26 26) u50 50),Z4109⟩⟩,⟨⟨(R u1 Z207 1),(R u90 (R u82 Z1331 82) 90),Z2269,Z3495⟩,⟨Z489,(R u90 Z1533 90),(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u16 Z674 16),Z1867,Z2793,Z3915⟩,⟨(R (R Z1074 u81 81) u86 86),Z2093,Z3091,(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨Z277,(R (R Z1393 u95 95) u123 123),Z2313,Z3572⟩,⟨Z541,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2653,Z3800⟩,⟨(R u15 Z735 15),(R Z1900 u97 97),(R Z2881 u55 55),Z3956⟩,⟨Z1158,(R u34 Z2122 34),(R Z3198 u61 61),Z1158⟩⟩,⟨⟨Z329,Z1430,Z2361,Z3620⟩,⟨Z595,(R Z1769 u33 33),Z2700,Z3835⟩,⟨Z937,(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z4061⟩,⟨Z1208,Z2174,(R u63 Z3265 63),Z1208⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1230 u84 84) u86 86),(R Z2196 u59 59),(R u63 Z3273 63)⟩,⟨Z342,Z1447,Z2374,Z3641⟩,⟨(R Z613 u80 80),Z1780,(R (R Z2722 u55 55) u61 61),Z3847⟩,⟨Z962,Z1971,(R (R Z2959 u123 123) u125 125),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1273,Z2226,Z3424⟩,⟨(R u1 Z423 1),Z1503,(R (R Z2430 u79 79) u112 112),Z3706⟩,⟨Z651,(R u98 Z1827 98),Z2756,Z3883⟩,⟨Z1038,Z2064,Z2997,(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1343,Z2281,Z3524⟩,⟨(R u15 Z518 15),(R u90 Z1545 90),Z2624,Z3756⟩,⟨Z715,(R Z1877 u33 33),(R u127 Z2834 127),Z3925⟩,⟨(R u18 Z1089 18),Z2102,Z3111,Z4160⟩⟩,⟨⟨(R u15 Z308 15),Z1403,(R Z2325 u125 125),Z3579⟩,⟨Z554,(R u98 Z1736 98),Z2665,Z3808⟩,⟨(R u16 (R u15 Z782 15) 16),(R u40 (R u34 Z1906 34) 40),(R (R Z2906 u104 104) u128 128),Z4035⟩,⟨(R Z1180 u95 95),(R u98 Z2145 98),Z3223,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,Z2201,Z3321⟩,⟨Z353,Z1464,(R Z2378 u112 112),Z3651⟩,⟨Z618,Z1791,Z2732,Z3858⟩,⟨(R (R Z967 u81 81) u84 84),Z2000,(R Z2963 u125 125),Z4076⟩⟩,⟨⟨Z139,(R u90 (R u82 Z1316 82) 90),(R Z2249 u48 48),Z3465⟩,⟨(R u65 Z446 65),Z1515,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3724⟩,⟨Z663,(R u98 Z1840 98),Z2767,Z3901⟩,⟨Z1063,Z2076,(R u90 Z3004 90),Z4131⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3540⟩,⟨(R u15 Z525 15),(R u16 Z1620 16),(R Z2641 u123 123),Z3773⟩,⟨(R Z720 u80 80),Z1886,(R u127 Z2843 127),Z3934⟩,⟨Z1135,(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128),Z4164⟩⟩,⟨⟨(R u15 Z315 15),(R Z1415 u26 26),Z2329,Z3594⟩,⟨(R Z561 u79 79),Z1751,Z2678,Z3817⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u40 (R u34 Z1917 34) 40),Z2912,Z4048⟩,⟨Z1186,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128),Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1259 u17 17) u26 26),Z2211,Z3327⟩,⟨Z385,(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3683⟩,⟨(R u15 Z630 15),(R Z1796 u97 97),Z2745,Z3868⟩,⟨(R u18 Z981 18),(R Z2008 u104 104),Z2968,Z4104⟩⟩,⟨⟨Z194,(R u90 (R u82 Z1325 82) 90),Z2258,Z3489⟩,⟨(R u65 Z452 65),Z1529,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩,⟨(R Z668 u79 79),Z1854,Z2781,Z3912⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2088 u33 33),Z3071,(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),Z2307,Z3553⟩,⟨(R u15 Z531 15),(R (R Z1653 u80 80) u95 95),(R Z2646 u123 123),Z3789⟩,⟨(R u16 (R u15 Z725 15) 16),Z1893,(R u127 Z2850 127),Z3949⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2116 u97 97),(R Z3123 u128 128),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z319,(R u90 Z1424 90),Z2348,Z3613⟩,⟨(R u16 Z584 16),Z1764,(R (R Z2696 u84 84) u114 114),Z3830⟩,⟨Z926,(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),(R (R Z4056 u48 48) u112 112)⟩,⟨Z1192,Z2166,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 Z1265 90),(R Z2220 u123 123),Z3337⟩,⟨(R (R Z404 u80 80) u104 104),(R Z1498 u125 125),(R u63 (R u15 Z2402 15) 63),Z3691⟩,⟨(R u15 Z634 15),(R u34 Z1802 34),(R Z2751 u125 125),Z3877⟩,⟨Z1025,(R u40 Z2017 40),(R (R Z2991 u26 26) u50 50),Z4110⟩⟩,⟨⟨(R u1 Z211 1),(R u90 (R u82 Z1332 82) 90),(R Z2270 u112 112),Z3496⟩,⟨(R u90 Z491 90),Z1536,(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R u16 Z675 16),Z1868,(R (R Z2801 u86 86) u114 114),Z3916⟩,⟨(R u18 Z1077 18),Z2094,(R Z3092 u59 59),Z4153⟩⟩,⟨⟨Z288,Z1394,Z2315,Z3574⟩,⟨Z542,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2654,Z3801⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1901 u97 97),Z2886,Z3960⟩,⟨Z1162,(R u34 Z2125 34),(R Z3199 u61 61),Z1162⟩⟩,⟨⟨Z330,(R u90 Z1432 90),Z2362,Z3632⟩,⟨Z599,(R Z1770 u33 33),Z2706,Z3837⟩,⟨(R Z940 u17 17),(R Z1955 u104 104),Z2946,Z4064⟩,⟨Z1216,Z2185,(R u63 Z3266 63),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1231 u84 84) u86 86),Z2197,Z3317⟩,⟨Z345,Z1452,Z2375,Z3642⟩,⟨(R Z614 u80 80),Z1781,(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z963,(R Z1984 u55 55),(R (R Z2960 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R u65 Z128 65),Z1274,Z2231,Z3445⟩,⟨(R u1 Z426 1),Z1504,Z2488,Z3719⟩,⟨Z652,(R u98 Z1828 98),Z2757,Z3884⟩,⟨Z1039,Z2065,(R u90 Z2998 90),Z4127⟩⟩,⟨⟨(R u65 Z226 65),Z1349,Z2294,Z3536⟩,⟨(R u15 Z519 15),Z1606,Z2630,Z3763⟩,⟨Z717,Z1880,(R u127 Z2837 127),Z3928⟩,⟨(R u18 Z1094 18),Z2103,Z3113,Z4161⟩⟩,⟨⟨(R u15 Z309 15),Z1404,(R Z2326 u125 125),Z3582⟩,⟨Z558,(R u98 Z1739 98),(R Z2670 u50 50),Z3809⟩,⟨(R u16 (R u15 Z783 15) 16),(R u34 Z1910 34),(R (R Z2909 u104 104) u128 128),(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z1181 u95 95),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1248,Z2203,Z3323⟩,⟨(R u40 (R u16 Z362 16) 40),(R (R Z1469 u31 31) u61 61),(R Z2379 u112 112),Z3661⟩,⟨(R u15 Z621 15),Z1792,Z2733,Z3860⟩,⟨(R u18 Z971 18),(R Z2005 u104 104),(R (R Z2964 u123 123) u125 125),Z4077⟩⟩,⟨⟨Z172,(R u90 (R u82 Z1319 82) 90),Z2252,Z3467⟩,⟨(R u65 Z447 65),Z1516,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3725⟩,⟨Z664,(R u98 Z1841 98),Z2768,Z3902⟩,⟨Z1064,Z2077,(R u90 Z3007 90),Z4132⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3542⟩,⟨Z528,(R u16 Z1623 16),(R Z2642 u123 123),Z3774⟩,⟨(R Z721 u80 80),Z1887,(R u127 Z2846 127),Z3938⟩,⟨Z1141,(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128),Z4167⟩⟩,⟨⟨Z316,(R Z1420 u26 26),Z2335,Z3595⟩,⟨(R Z563 u79 79),Z1752,Z2679,Z3823⟩,⟨Z917,(R u34 Z1922 34),Z2921,Z4050⟩,⟨Z1187,(R u98 Z2157 98),(R Z3228 u125 125),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1260 u17 17) u26 26),(R Z2217 u123 123),Z3328⟩,⟨(R Z400 u80 80),(R (R Z1495 u95 95) u125 125),(R u63 (R u15 Z2398 15) 63),Z3684⟩,⟨(R u15 Z631 15),Z1799,(R Z2747 u125 125),Z3873⟩,⟨(R u18 Z983 18),(R Z2009 u104 104),Z2977,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u90 (R u82 Z1328 82) 90),Z2259,Z3491⟩,⟨Z455,Z1530,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3737⟩,⟨(R Z670 u79 79),Z1860,Z2782,Z3913⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z2089 u33 33),Z3086,(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨Z244,(R Z1391 u123 123),Z2309,Z3559⟩,⟨Z532,(R (R Z1654 u95 95) u128 128),Z2647,Z3792⟩,⟨(R u16 (R u15 Z726 15) 16),Z1894,(R u127 Z2852 127),Z3951⟩,⟨(R (R Z1155 u31 31) u55 55),Z2117,Z3177,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z320 15),Z1426,(R Z2351 u48 48),Z3614⟩,⟨Z593,Z1766,(R (R Z2697 u84 84) u114 114),Z3832⟩,⟨Z934,(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z4059⟩,⟨Z1197,Z2170,(R u127 Z3260 127),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u90 Z1267 90),(R Z2221 u123 123),Z3339⟩,⟨(R (R Z405 u80 80) u104 104),(R (R Z1499 u95 95) u125 125),(R u127 Z2420 127),Z3696⟩,⟨Z638,(R u40 (R u34 Z1810 34) 40),(R Z2752 u125 125),Z3880⟩,⟨Z1027,(R u40 Z2021 40),Z2992,Z4112⟩⟩,⟨⟨(R u1 Z212 1),(R u90 (R u82 Z1334 82) 90),(R Z2271 u112 112),Z3498⟩,⟨(R u90 Z497 90),(R u90 Z1538 90),(R (R Z2619 u55 55) u59 59),Z3742⟩,⟨Z681,Z1872,(R (R Z2802 u86 86) u114 114),Z3917⟩,⟨(R u18 Z1081 18),Z2096,(R Z3093 u59 59),Z4154⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1399,Z2320,Z3575⟩,⟨Z546,(R u34 Z1719 34),Z2655,Z3803⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z1903 u97 97),Z2889,Z4019⟩,⟨Z1168,(R u34 Z2128 34),(R Z3200 u61 61),Z1168⟩⟩,⟨⟨Z332,(R u90 Z1433 90),Z2363,Z3633⟩,⟨Z600,Z1777,Z2710,Z3839⟩,⟨(R Z941 u17 17),Z1958,Z2947,Z4067⟩,⟨Z1217,(R Z2191 u59 59),(R u63 Z3268 63),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1234 u84 84) u86 86),Z2198,Z3318⟩,⟨(R Z347 u79 79),Z1453,(R Z2376 u112 112),Z3644⟩,⟨(R Z616 u80 80),Z1789,(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨(R (R Z964 u81 81) u84 84),Z1996,(R (R Z2961 u123 123) u125 125),Z4074⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2233,Z3462⟩,⟨(R u65 Z437 65),Z1509,Z2499,Z3721⟩,⟨Z653,(R u98 Z1829 98),Z2761,Z3885⟩,⟨Z1043,Z2067,(R u90 Z3001 90),Z4128⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3538⟩,⟨Z522,Z1617,Z2633,Z3765⟩,⟨(R Z718 u80 80),Z1881,(R u127 Z2840 127),Z3929⟩,⟨Z1129,Z2106,Z3117,Z4162⟩⟩,⟨⟨Z310,Z1412,(R Z2327 u125 125),Z3589⟩,⟨(R Z559 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2671 u50 50),Z3813⟩,⟨(R u16 (R u15 Z785 15) 16),(R u34 Z1911 34),(R (R Z2910 u104 104) u128 128),Z4045⟩,⟨Z1182,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,Z2205,Z3324⟩,⟨Z380,(R (R Z1470 u31 31) u61 61),Z2382,Z3665⟩,⟨(R u15 Z622 15),(R Z1794 u97 97),Z2736,Z3861⟩,⟨(R u18 Z972 18),(R Z2006 u104 104),Z2965,Z4078⟩⟩,⟨⟨Z185,(R u90 (R u82 Z1322 82) 90),Z2253,Z3472⟩,⟨(R u65 Z449 65),(R Z1525 u26 26),Z2525,Z3726⟩,⟨(R Z666 u79 79),(R Z1850 u104 104),(R Z2776 u50 50),Z3903⟩,⟨Z1065,Z2080,(R u90 Z3010 90),(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1388 u95 95),Z2303,Z3543⟩,⟨(R u15 Z529 15),(R Z1628 u31 31),(R Z2644 u123 123),Z3786⟩,⟨Z722,Z1888,(R u127 Z2847 127),Z3945⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),(R Z3121 u123 123),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z317 15),(R u90 Z1421 90),Z2337,Z3596⟩,⟨(R Z564 u79 79),Z1754,Z2681,Z3826⟩,⟨Z922,(R u98 Z1936 98),Z2922,Z4053⟩,⟨Z1189,(R u98 Z2158 98),(R Z3229 u128 128),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u90 Z1262 90),Z2218,Z3333⟩,⟨(R (R Z401 u80 80) u104 104),(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3686⟩,⟨(R u15 Z632 15),(R u40 (R u34 Z1800 34) 40),(R Z2748 u125 125),Z3874⟩,⟨(R u18 Z985 18),Z2010,(R (R Z2989 u26 26) u50 50),Z4108⟩⟩,⟨⟨(R u1 Z206 1),(R u90 (R u82 Z1329 82) 90),Z2265,Z3493⟩,⟨Z486,(R u90 Z1532 90),Z2594,Z3738⟩,⟨Z671,Z1866,Z2787,Z3914⟩,⟨(R (R Z1072 u81 81) u86 86),Z2091,Z3087,(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨Z275,(R (R Z1392 u95 95) u123 123),Z2311,Z3560⟩,⟨Z536,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2652,Z3799⟩,⟨(R u16 (R u15 Z729 15) 16),Z1898,Z2859,(R (R Z3952 u48 48) u112 112)⟩,⟨Z1156,(R u34 Z2119 34),Z3194,Z1156⟩⟩,⟨⟨Z323,Z1427,(R Z2355 u48 48),Z3619⟩,⟨Z594,(R Z1768 u33 33),(R (R Z2699 u84 84) u114 114),Z3833⟩,⟨Z935,(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z4060⟩,⟨Z1200,Z2172,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u90 Z1268 90),(R Z2222 u123 123),Z3341⟩,⟨Z406,Z1500,(R u127 Z2422 127),Z3703⟩,⟨Z643,(R u40 (R u34 Z1811 34) 40),Z2753,Z3881⟩,⟨Z1032,(R (R u40 Z2033 40) u48 48),Z2994,Z4113⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1337 90),(R Z2275 u112 112),Z3500⟩,⟨Z498,(R u90 Z1539 90),(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨Z705,(R Z1874 u33 33),(R (R Z2804 u86 86) u114 114),Z3923⟩,⟨(R u18 Z1083 18),Z2097,(R Z3094 u59 59),Z4156⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1400,(R Z2323 u125 125),Z3577⟩,⟨Z547,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2656,Z3805⟩,⟨(R u16 (R u15 Z779 15) 16),(R Z1904 u97 97),Z2892,(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z1177 u95 95),(R u34 Z2131 34),(R Z3201 u61 61),(R Z1177 u95 95)⟩⟩,⟨⟨Z333,(R u90 Z1436 90),Z2364,Z3635⟩,⟨Z606,Z1778,Z2719,Z3842⟩,⟨Z960,(R u40 Z1959 40),Z2948,Z4068⟩,⟨Z1218,(R Z2193 u59 59),(R u63 Z3269 63),Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
