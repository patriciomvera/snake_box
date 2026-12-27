import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128657222615126) (lf 141838208024582) (lf 141838208024582)) (lf 102816082665643) (lf 131955422724240) (lf 136905641074869)) (node (lf 1171471) (lf 133603213615283) (lf 66526426865689) (lf 3522841)) (node (lf 118209782161559) (lf 136901614182553) (lf 1859683) (lf 3539287)) (node (lf 35736342732817) (lf 5436416071) (lf 68727060930667) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 138554572243056) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 981902380739747986) (lf 136905641107641)) (node (lf 114908697059469) (lf 12148170901) (lf 1117012018828214424) (lf 3359023)) (node (lf 119307817394325) (lf 35738222026805) (lf 128108608643239) (lf 3162467)) (node (lf 1482921) (lf 1663051) (lf 1135037413930401964) (lf 131951596797976))) (node (node (lf 110512261177481) (lf 11745444006) (lf 14564368533) (lf 139104597410012)) (node (lf 5570453523) (lf 100617327796375) (lf 1810525) (lf 3506491)) (node (lf 50031738707979) (lf 35738222010401) (lf 13282196222757367775272) (lf 3441009)) (node (lf 127004935774343) (lf 7315529805) (lf 64329148555315) (lf 1785946))) (node (node (lf 11476885643) (lf 62125695639569) (lf 119311441649815) (lf 3187075)) (node (lf 99516339658901) (lf 66524816023577) (lf 139103053717661) (lf 3342663)) (node (lf 51131384569883) (lf 14228750536) (lf 1117024664621220008) (lf 3375485)) (node (lf 12416524455) (lf 183623408467982) (lf 2007157) (lf 136351656640566)))) (node (node (node (node (lf 9799024774) (lf 126458467762266) (lf 9799024774) (lf 9799024774)) (lf 129205167038635) (lf 63228026216531) (lf 1135041812513849524)) (node (lf 3154239499) (lf 133602945163411) (lf 103972048106303450790821912) (lf 3490077)) (node (lf 963853893275631750) (lf 9150449853405299277976) (lf 194621209395299) (lf 3440987)) (node (lf 4362346521) (lf 5973286921) (lf 13429734148749316948012) (lf 131951059927056))) (node (node (lf 11208417415) (lf 11611234445) (lf 5973385299) (lf 136905573990584)) (node (lf 114909770817673) (lf 16443154581) (lf 1558296054712647706) (lf 3211569)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 127558852821158) (lf 3457383)) (node (lf 30239724216359) (lf 6107521035) (lf 13577380161132188991568) (lf 102265050841116))) (node (node (lf 900812294652559497) (lf 96218677297294) (lf 9003002018649834406036) (lf 3129472)) (node (lf 10403111059) (lf 100617260679318) (lf 6241869853) (lf 3375425)) (node (lf 120407060603027) (lf 11806492703664571351072) (lf 132506789404841) (lf 3539313)) (node (lf 127005875298439) (lf 15906480331) (lf 1666395641519685682) (lf 1982578))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 14430036119) (lf 3326211)) (node (lf 954862087250813074) (lf 106115288719529) (lf 1135028616763703452) (lf 3408207)) (node (lf 88521223397525) (lf 6912925767) (lf 1630362445917470762) (lf 3359103)) (node (lf 15637881001) (lf 663625) (lf 68727597867061) (lf 128655343566906)))) (node (node (node (node (lf 4764803079) (lf 138553095848026) (lf 4764803079) (lf 4764803079)) (lf 129204361715851) (lf 12470512453668838203410) (lf 66528305946681)) (node (lf 79174434898054) (lf 1089973376486105234) (lf 119311441666201) (lf 3260709)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 16242262243) (lf 3318163)) (node (lf 106113677893777) (lf 13490512009) (lf 139104127639757) (lf 1245208))) (node (node (lf 22541129293831) (lf 1433647) (lf 5973385237) (lf 68727329366077)) (node (lf 936836693155233932) (lf 31339772796951) (lf 14832853195) (lf 3309875)) (node (lf 7969822190145161576584) (lf 35738221977629) (lf 127008761233574) (lf 3391851)) (node (lf 56628003266567) (lf 129207314768011) (lf 132507057856721) (lf 131951865233436))) (node (node (lf 5033287691) (lf 62125695688745) (lf 1540279456911474758) (lf 8658067521)) (node (lf 14161240211) (lf 35737953558569) (lf 8389369933) (lf 3506497)) (node (lf 120409073868947) (lf 1581240) (lf 136905372803273) (lf 3342709)) (node (lf 1035927981128999046) (lf 15906611405) (lf 134706483585203) (lf 131953073193006))) (node (node (lf 112710479093899) (lf 63225878470707) (lf 66526426882133) (lf 3514795)) (node (lf 47832447000599) (lf 136901614297257) (lf 6241853521) (lf 3539279)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 130307900137643) (lf 3473791)) (node (lf 32438747504683) (lf 7583965201) (lf 139104933028083) (lf 117660629778496)))) (node (node (node (node (lf 4764917767) (lf 131957099724906) (lf 4764917767) (lf 4764917767)) (lf 1053944578930204810) (lf 133604958691475) (lf 13872528070710125068344)) (node (lf 82209907356971112272592904) (lf 3825639445) (lf 1117012018962530504) (lf 3162411)) (node (lf 119307280507029) (lf 12550815914) (lf 1612345848116297766) (lf 3473761)) (node (lf 105563922071696) (lf 15638143177) (lf 139104396091565) (lf 117657945423896))) (node (node (lf 92919001325703) (lf 1360113478899417102) (lf 16443416787) (lf 14020102025498824900668)) (node (lf 3422740499) (lf 1396146674501730326) (lf 14698569931) (lf 3506487)) (node (lf 50029725442067) (lf 68723839311901) (lf 66527500755017) (lf 3309933)) (node (lf 96218610196615) (lf 1679437) (lf 16175136976) (lf 1490998))) (node (node (lf 13624254603) (lf 35737416605713) (lf 14564384979) (lf 1056881)) (node (lf 29139004497941) (lf 66524279136281) (lf 121510733455517) (lf 3195205)) (node (lf 981886983818403978) (lf 178126521466952) (lf 1117024664621465800) (lf 3449251)) (node (lf 7046766631) (lf 5436432399) (lf 134156727763122) (lf 119858981978166))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 66526426882121) (lf 3293449)) (node (lf 100615582834835) (lf 136901614280857) (lf 1585337443753328720) (lf 3408215)) (node (lf 990879889489035404) (lf 117661167575174) (lf 129758144315562) (lf 85771570872336)) (node (lf 58827026554891) (lf 132505178546321) (lf 139104664576181) (lf 131954281152576))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 96218878664843) (lf 1728595) (lf 139104664330421)) (node (lf 1140973579) (lf 133602810945683) (lf 8120901705) (lf 3162395)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 63229100089443) (lf 3211609)) (node (lf 2214830097) (lf 5973286983) (lf 68726792478797) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 1089988771796639890) (lf 136904835801273)) (node (lf 88520417992841) (lf 16443154611) (lf 1794139) (lf 3457327)) (node (lf 119307280490633) (lf 35738222026797) (lf 128108608413863) (lf 3342691)) (node (lf 1482925) (lf 6107537483) (lf 1135039063399170220) (lf 136349643374616))) (node (node (lf 756688309946753158) (lf 96218677297294) (lf 16443482325) (lf 16980541676)) (node (lf 10403094675) (lf 101167352135846) (lf 6241869909) (lf 3522875)) (node (lf 10404224881745549475850) (lf 35738221944865) (lf 13282196226605859799080) (lf 3457393)) (node (lf 100617059360903) (lf 5436448781) (lf 64329148424243) (lf 1884262))) (node (node (lf 13624369291) (lf 62126769446929) (lf 14430134471) (lf 3227907)) (node (lf 117108525703317) (lf 106115288719541) (lf 139103053652125) (lf 3162443)) (node (lf 51131384569869) (lf 1630279) (lf 1925227) (lf 3391869)) (node (lf 11342766217) (lf 1712209) (lf 68727597867123) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 63227757748243) (lf 1135043461982617780)) (node (lf 3154239495) (lf 133603213598867) (lf 136903762043093) (lf 3178789)) (node (lf 963870385950048390) (lf 1531963) (lf 133606435250403) (lf 3473755)) (node (lf 4362346513) (lf 14027399367) (lf 139104396091627) (lf 136349106503696))) (node (node (lf 13355901063) (lf 15906218155) (lf 6241820755) (lf 136904768684216)) (node (lf 720655664502898824) (lf 1098979476296319124) (lf 1558296054712582170) (lf 3244337)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 1044962122311188646) (lf 3309929)) (node (lf 56628003282983) (lf 7181262859) (lf 13577380161132188991536) (lf 105563585773596))) (node (node (lf 1138699) (lf 35737416622125) (lf 1761367) (lf 8658067577)) (node (lf 12013723795) (lf 1515577) (lf 68725718605853) (lf 3408193)) (node (lf 102814874558603) (lf 11806492703664571285536) (lf 136904835915977) (lf 3391859)) (node (lf 819750800968704134) (lf 13758980237) (lf 1666395090623021106) (lf 2031736))) (node (node (lf 95117487743115) (lf 63225610018867) (lf 972895731106496662) (lf 3350935)) (node (lf 954862087519248530) (lf 106115288719513) (lf 1135028616763637916) (lf 3440975)) (node (lf 121506840682651) (lf 5839052807) (lf 1630362445917274154) (lf 3383707)) (node (lf 15637749897) (lf 7583965257) (lf 13724918087124272185396) (lf 131953878499386)))) (node (node (node (node (lf 1543626759) (lf 131956831289446) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 133605092925651) (lf 66527500640313)) (node (lf 95667176464522) (lf 1482805) (lf 136903762043033) (lf 3309861)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 1892455) (lf 3375457)) (node (lf 106113677861009) (lf 14564335817) (lf 139104127639725) (lf 100065759117336))) (node (node (lf 9740205152083657170950) (lf 26941189349415) (lf 7852499029) (lf 68727329235005)) (node (lf 936836693155233928) (lf 30239992635415) (lf 14832853147) (lf 3359031)) (node (lf 7969822190145161560200) (lf 68723839311925) (lf 1908841) (lf 3457387)) (node (lf 56628540137479) (lf 119860459298954) (lf 132506990739664) (lf 136349911810076))) (node (node (lf 2885902347) (lf 35737416622097) (lf 1540279456911474710) (lf 8658034801)) (node (lf 14161436819) (lf 35737953558553) (lf 6241755165) (lf 3522881)) (node (lf 120409073868939) (lf 12953518240) (lf 136905372803241) (lf 3252619)) (node (lf 1384489) (lf 14832738445) (lf 133605898215603) (lf 102266795671606))) (node (node (lf 95118293082253) (lf 63225878437907) (lf 5973401673) (lf 3547567)) (node (lf 47832446984211) (lf 136901614297241) (lf 6241853473) (lf 3162451)) (node (lf 990879889489084564) (lf 118210990497927) (lf 129207851638955) (lf 3506559)) (node (lf 58827026571307) (lf 7583965257) (lf 136905641320661) (lf 119859653066816)))) (node (node (node (node (lf 9597689991) (lf 136355146301546) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 133605361377491) (lf 13872528070709319761976)) (node (lf 82209907429036952849072140) (lf 7852204085) (lf 977398781112287384) (lf 3244331)) (node (lf 101715631349911) (lf 12550815898) (lf 1612345848116068390) (lf 3490145)) (node (lf 105563922038928) (lf 14564270217) (lf 132507057627309) (lf 119856968712216))) (node (node (lf 110512261111943) (lf 1360113478899384334) (lf 14295916693) (lf 14020102025498824769596)) (node (lf 5570224147) (lf 1396146124410372118) (lf 14698569883) (lf 3522871)) (node (lf 32437539397643) (lf 95509714816837451367415836) (lf 66528037642313) (lf 3285391)) (node (lf 127005338443943) (lf 5436448843) (lf 132506990739664) (lf 1523770))) (node (node (lf 10403045515) (lf 62126769446957) (lf 119311441748119) (lf 8657969217)) (node (lf 46731190542357) (lf 66524816023605) (lf 139103053766861) (lf 3227973)) (node (lf 981886983751221386) (lf 1679561) (lf 1117024664621465768) (lf 3539321)) (node (lf 3825606697) (lf 183623811153990) (lf 1099011914909499570) (lf 126456051843126))) (node (node (lf 918820095555379338) (lf 100617462112403) (lf 66526426882073) (lf 3490065)) (node (lf 118207768879251) (lf 106115288604825) (lf 1585337443753328672) (lf 3424599)) (node (lf 1318945) (lf 126457260597382) (lf 1062978719843958954) (lf 1179664)) (node (lf 10994520702001000833034) (lf 131955422757064) (lf 134706483601589) (lf 136352327729216))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 63227757764691) (lf 1135043461982863540)) (node (lf 1140973575) (lf 102816619585683) (lf 5973286937) (lf 3244315)) (node (lf 118209782145159) (lf 9150449853405433594024) (lf 194620672491619) (lf 3359067)) (node (lf 4362346525) (lf 5973352521) (lf 68727060930637) (lf 119856431841296))) (node (node (lf 11208351879) (lf 3288702989) (lf 1089990970819895442) (lf 136905574121688)) (node (lf 114909770817679) (lf 12416622741) (lf 51133398278171) (lf 3506479)) (node (lf 101715631349897) (lf 35738222026781) (lf 127008828350631) (lf 3359079)) (node (lf 12081004712) (lf 7181279307) (lf 1974385) (lf 138548666662936))) (node (node (lf 900812294115631238) (lf 11745443982) (lf 14832803989) (lf 16980541660)) (node (lf 12013707411) (lf 101167352135830) (lf 6241869901) (lf 3277117)) (node (lf 10404368996933625331722) (lf 35737953509409) (lf 136905372803303) (lf 3482023)) (node (lf 127005875364007) (lf 14027432139) (lf 1666395641519816786) (lf 1917034))) (node (node (lf 13624500363) (lf 91882494582086001678942224) (lf 14430134423) (lf 3285391)) (node (lf 810733705035423890) (lf 101717107974297) (lf 1135028616763703500) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 5839069255) (lf 58830516477995) (lf 3416479)) (node (lf 15637749927) (lf 663629) (lf 68727329415221) (lf 105565599039546)))) (node (node (node (node (lf 1543577607) (lf 131956025983066) (lf 1543577607) (lf 1543577607)) (lf 102816082649227) (lf 63228026183699) (lf 2039929)) (node (lf 96216999387275) (lf 837769598330101906) (lf 119311441764505) (lf 3195173)) (node (lf 1253401) (lf 33539064422427) (lf 15705358563) (lf 3490139)) (node (lf 88521223381137) (lf 14564270279) (lf 132507057873101) (lf 138548129792016))) (node (node (lf 13356032135) (lf 15906218125) (lf 6241853525) (lf 2072701)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1558295504352788506) (lf 3162419)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 1044962122311188646) (lf 3342697)) (node (lf 30239724199943) (lf 12175328519691929477130) (lf 13577380161132188794928) (lf 117658213859356))) (node (node (lf 1812062219) (lf 62125695688749) (lf 48934106587159) (lf 8658067569)) (node (lf 14161207443) (lf 35737953558581) (lf 8389369941) (lf 3440961)) (node (lf 120407060603019) (lf 11806492703664302850080) (lf 136904835915945) (lf 3424627)) (node (lf 1035927981531660455) (lf 14832771277) (lf 134706483716307) (lf 2064508))) (node (node (lf 112709673787531) (lf 63225878454323) (lf 1777753) (lf 3449251)) (node (lf 1237015) (lf 136902151184567) (lf 1794263) (lf 3457359)) (node (lf 121506572181645) (lf 6912794631) (lf 1630361895557480490) (lf 3408255)) (node (lf 1044936279962468488) (lf 925777) (lf 13724936101522781667380) (lf 136351925076026)))) (node (node (node (node (lf 4764852231) (lf 136354877866086) (lf 4764852231) (lf 4764852231)) (lf 837765199746654346) (lf 118211795902611) (lf 13872528070710125199448)) (node (lf 95667176464518) (lf 4094074931) (lf 136903762026649) (lf 3326245)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 57731273482279) (lf 3408225)) (node (lf 88521156264080) (lf 15638077641) (lf 130307900154029) (lf 102264782405656))) (node (node (lf 84122371432583) (lf 26941189316623) (lf 14564368595) (lf 68726792364093)) (node (lf 936836693155217544) (lf 1396146674501828646) (lf 121510733439131) (lf 3424567)) (node (lf 1269787) (lf 35738221912093) (lf 66528037642343) (lf 3506539)) (node (lf 10847144907794660253702) (lf 128656552321162) (lf 16175169768) (lf 138548935098396))) (node (node (lf 10403029131) (lf 62126769446959) (lf 1540279456911376406) (lf 1056889)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 8389369885) (lf 3547567)) (node (lf 981870491076804746) (lf 1581216) (lf 132506789159081) (lf 3375481)) (node (lf 3288670247) (lf 15906480269) (lf 134156727894226) (lf 105565330604086))) (node (node (lf 112710479126669) (lf 11289920813158069854226) (lf 8120901719) (lf 3383707)) (node (lf 47832446984199) (lf 106115288703129) (lf 6241787937) (lf 3342675)) (node (lf 990879889489084556) (lf 127007083520135) (lf 129758144512202) (lf 3539327)) (node (lf 32438747488267) (lf 7583965201) (lf 136905641320629) (lf 126456722931776)))) (node (node (node (node (lf 10134560903) (lf 138554169589866) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 133605092909203) (lf 136905641238745)) (node (lf 82209907429036952849072136) (lf 7852236853) (lf 1117012018962530456) (lf 3309867)) (node (lf 119307817394327) (lf 12550750362) (lf 1612345298024710182) (lf 3514795)) (node (lf 160532187676712) (lf 15638012041) (lf 139104127393965) (lf 126454038577176))) (node (node (lf 92919001391241) (lf 1360112928808026126) (lf 14832836821) (lf 14020102025498287898684)) (node (lf 3422773267) (lf 101717107957927) (lf 14698504347) (lf 3359035)) (node (lf 50031738724379) (lf 1581121) (lf 66528037642281) (lf 3375473)) (node (lf 100616656707719) (lf 6241755211) (lf 1990771) (lf 1572928))) (node (node (lf 11476787339) (lf 35737416572945) (lf 14564384967) (lf 1056833)) (node (lf 86321931657363) (lf 35737953443865) (lf 121510733389981) (lf 3293509)) (node (lf 1286173) (lf 1745097) (lf 1080992019110232232) (lf 3187075)) (node (lf 7046832169) (lf 183623811153934) (lf 1099011914909499570) (lf 128655075131446))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 8120901717) (lf 3522833)) (node (lf 100615582834823) (lf 136902151184553) (lf 1585337443753263136) (lf 3473751)) (node (lf 35736342732825) (lf 126458200121478) (lf 129207784521898) (lf 95667175669776)) (node (lf 10994736874783114616842) (lf 114912656949392) (lf 139104933028053) (lf 138551351017536))))) (node (node (node (node (node (lf 1204363) (lf 138552827412566) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 63228026200147) (lf 1117027414004367540)) (node (lf 3154255887) (lf 133603213631667) (lf 8120901657) (lf 3391773)) (node (lf 819738705199775878) (lf 9150418326558640242840) (lf 194621209362531) (lf 3391835)) (node (lf 2214797329) (lf 7047159881) (lf 68727060930605) (lf 126453501706256))) (node (node (lf 13355835527) (lf 7315267629) (lf 1744981) (lf 136905574121656)) (node (lf 114909770817677) (lf 16443187381) (lf 1558296054712647754) (lf 3522863)) (node (lf 119309428072601) (lf 68723839311931) (lf 127558852821190) (lf 3424615)) (node (lf 1368103) (lf 7181393995) (lf 62129454063665) (lf 1277980))) (node (node (lf 900812294652502150) (lf 11745411214) (lf 16443416725) (lf 16980476124)) (node (lf 14161191059) (lf 101167352037526) (lf 8389369947) (lf 3350935)) (node (lf 102814874558611) (lf 11806492703664571351088) (lf 132506789404873) (lf 3506545)) (node (lf 127005338427527) (lf 14832738507) (lf 1666395641519816754) (lf 1966192))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 118211661586583) (lf 3293443)) (node (lf 954848893111279762) (lf 136901614297269) (lf 995415378645057692) (lf 3359055)) (node (lf 85837127663781805736280076) (lf 6912811079) (lf 1630362445917470794) (lf 3473789)) (node (lf 12416524425) (lf 7583965261) (lf 68727597867093) (lf 119859250413626)))) (node (node (node (node (lf 2617319431) (lf 136354072559706) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 12470512451469814947858) (lf 66528306077785)) (node (lf 96216999387271) (lf 1089971177462849682) (lf 136903762043081) (lf 3227941)) (node (lf 31338296188951) (lf 1414163272303001642) (lf 16242229475) (lf 3539291)) (node (lf 106113677893785) (lf 15638012103) (lf 132507057873069) (lf 85772107743256))) (node (node (lf 7305658333200028598407) (lf 129753983303820) (lf 7852466261) (lf 68727329366109)) (node (lf 936828446616682632) (lf 31339772796967) (lf 14832853203) (lf 3277107)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 127558852591782) (lf 3359083)) (node (lf 56628540203047) (lf 129207314784459) (lf 13577380161131920359472) (lf 119857237147676))) (node (node (lf 2885804043) (lf 35737416622121) (lf 48934106488855) (lf 1056893)) (node (lf 12013756563) (lf 66524279136309) (lf 6241820701) (lf 3473729)) (node (lf 120409073885339) (lf 12953518240) (lf 128108608430249) (lf 3309941)) (node (lf 1035923583082487942) (lf 15906513101) (lf 134706483716275) (lf 105564793733166))) (node (node (lf 95118293049483) (lf 32439284424723) (lf 5973401685) (lf 3482023)) (node (lf 30238247673875) (lf 101717107875993) (lf 1786070) (lf 3490127)) (node (lf 720662262378037388) (lf 12027736550504451858438) (lf 130307900334251) (lf 3441023)) (node (lf 1400875) (lf 663569) (lf 13724936103172250435636) (lf 138550948364346)))) (node (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 1053937981860438154) (lf 133605361361107) (lf 13872528070710125199416)) (node (lf 95667109314694) (lf 4094107701) (lf 136903761928345) (lf 3162407)) (node (lf 84122774184073) (lf 102816351084699) (lf 1612345848116297798) (lf 3440993)) (node (lf 105563922071704) (lf 14027399305) (lf 139104396091597) (lf 105563317338136))) (node (node (lf 92918464454791) (lf 1360113478899417126) (lf 14832804051) (lf 14020102025498824900700)) (node (lf 1812127763) (lf 1396146674501828630) (lf 121510733373595) (lf 3473719)) (node (lf 32437539397651) (lf 68723839311917) (lf 62129454243913) (lf 3244397)) (node (lf 100617059377319) (lf 128657491845258) (lf 16175169744) (lf 1425454))) (node (node (lf 11476770955) (lf 62125695688721) (lf 1540278906820018198) (lf 8658034753)) (node (lf 15944596496403) (lf 66524279136297) (lf 139103053766869) (lf 3178821)) (node (lf 981886983818403986) (lf 12953518240) (lf 136904835670185) (lf 3424633)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 134156727894194) (lf 117659958689846))) (node (node (lf 112711552868493) (lf 11289920815357093109778) (lf 5973401625) (lf 3211529)) (node (lf 10256777027746147745798) (lf 136902151184565) (lf 5973352481) (lf 3359063)) (node (lf 990878240020267148) (lf 127008023044231) (lf 129758144512170) (lf 83572547584016)) (node (lf 58827831894059) (lf 132505178579089) (lf 139104664576213) (lf 128655746220096)))) (node (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 133605361344659) (lf 136905641238713)) (node (lf 88520417992845) (lf 12416622771) (lf 1117012018962432152) (lf 3326251)) (node (lf 101715631349909) (lf 102816283967642) (lf 128108608643271) (lf 3539297)) (node (lf 1417385) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 128653061865496))) (node (node (lf 110511187435657) (lf 96218744414351) (lf 16443449557) (lf 139104664527069)) (node (lf 5570256915) (lf 101717107957911) (lf 990912328639266970) (lf 3391803)) (node (lf 50031738707987) (lf 35738222010417) (lf 13282160193960348811304) (lf 3408241)) (node (lf 127005875314855) (lf 6241787981) (lf 64329148555347) (lf 1753174))) (node (node (lf 13624270987) (lf 62126769446953) (lf 14564384919) (lf 3162371)) (node (lf 117108257235091) (lf 66524816023593) (lf 139103053766813) (lf 3342661)) (node (lf 51129237069837) (lf 1745101) (lf 1117020816129196200) (lf 3219847)) (node (lf 7046766601) (lf 183623811121166) (lf 133605831098546) (lf 131953610063926))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 5973385241) (lf 3162391)) (node (lf 118207768879239) (lf 136902151184537) (lf 1585337443484827680) (lf 3490135)) (node (lf 2214830105) (lf 1646665) (lf 1941613) (lf 100065222246416)) (node (lf 10994736881380184383498) (lf 131955422757008) (lf 139104933028021) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3e12b82630f9d 0x1f3c3be82550f01 0x1f3e1f683da8efb 0x1e72412c39306c1) (w 0x20a629a8827890e 0x1e82415c76b0d91 0x1b4a416c81f090e 0x209c40a46d38ce6)) (q (w 0x20be3ac8756904f 0x1d643a048318d9a 0x142c29347418eae 0x20d624883609067) (w 0x1c5a350c76b0d41 0x13fc3abc7570eb2 0x185241cc619106f 0x1da4324483b8a6a))) (q (q (w 0x1dac3aa483d8cea 0x21063b58768907f 0x13fc421c6490e26 0x1af63b586bc908b) (w 0x211e3e383f50ef5 0x1474394c66f0e51 0x212e0f082c49093 0x1924420c8410ea9)) (q (w 0x20fe41f86b2909b 0x1cf2427c1e50ac1 0x16bc3b488518ed6 0xf5c1b048538c92) (w 0x19ee38e867a90ab 0x215e09a81ef0639 0x216607e81c3058d 0x1cf242dc5cd0ae9)))) (q (q (q (w 0xa1c18c485d8d42 0x218612a834c90bf 0x218e40684c90f61 0x1dd2432c7730c91) (w 0x1ec2433c6490ce6 0x83c3dd4869864a 0x7dc11c486b8f6e 0x16ba436c7b70f76)) (q (w 0xd3427f86138c26 0x21be36487130e7a 0x1ab2438c28b0011 0x67413a868b0eba) (w 0x1ab616a82b484eb 0x182a439c327068d 0xcac31c4875854e 0x16aa43bc64b0bd2))) (q (q (w 0x73a43cc2510a7a 0x1c9243dc02d06e2 0x16d4406472590a2 0x15e243ec57f0b02) (w 0x163c43fc24500be 0xa7c1464881840a 0x221611586429107 0x18aa443c58b0b65)) (q (w 0x17c42ec48898926 0x223617a81a49117 0x223e3b187650e29 0x1b44448c71d0e35) (w 0x1bb244ac4fd1127 0x19743de48978e8a 0x1bbe38e86ee9133 0x1b2a336c66d0d69))))) (q (q (q (q (w 0x2235ac7630eca 0x2244dc149029a 0x1c1244ec1470296 0x2286389889f8ed6) (w 0x1afa360c6710d81 0x1b0438648a38eca 0x229644f87608d83 0x1a541ac866b0dbd)) (q (w 0x1dbe3b78648914f 0x2232433c8670d75 0x123441a48a985f6 0x22ae0e28240906b) (w 0x55e0ac800702ad 0x18620acc76b0d65 0x19c435c46b39062 0x1bee3ac86fa8ce3))) (q (q (w 0x1d5437bc76b0ded 0x22be064810a915b 0x192435187450ee1 0x1a9a458c23b0d47) (w 0x1bec37546a78ce6 0x912375c3df08aa 0x71416448b38406 0x22de26d8360916b)) (q (w 0x1f8245cc4750f95 0x1c4a45dc7d708ea 0x1d943b148bd8dee 0x23062498628917f) (w 0x1aba461c1e50349 0x199634882770cca 0x1a52357c6d706b1 0x1b7c335c19d0cd6)))) (q (q (q (w 0x92214cc3590532 0x17c4314469580b6 0x231e0a9831c918b 0x18a431585f51185) (w 0xc6c03083189187 0x232e35087129193 0x15e2466c8930695 0x17c42eb48cf841e)) (q (w 0x234e285857691a3 0x1c4c46ac76b0dcd 0x1c1a46bc4fd07be 0x1be637c87078eca) (w 0x2366328864b0ff5 0x236e3de86570f95 0x1f1a46ec5f10c49 0x237e3e186590a8a))) (q (q (w 0x238640185450ffd 0x16da471c6550f95 0x10243e048e58b2e 0x6ec2a4852e91cf) (w 0x23ae32a87e091d3 0x14ba375c6eb0f7d 0xc943da48ed838a 0x20ac3b448ef864e)) (q (w 0xce43b4c6490696 0x83434a831c9057 0x23c628187c48d2b 0xa8407548f38f92) (w 0x23de0f285b891eb 0x16dc2da83950abd 0x1dce38e877291f3 0x23ee32c8655103d)))))) (q (q (q (q (q (w 0x23f607c82850589 0x23fe1c983990b71 0x168a480c66f0e85 0x1dac3974903879e) (w 0xcbc0fb83128e5f 0x67c0d183068ed7 0x241e129834c920b 0x1d3242ec85d0b55)) (q (w 0x174055474d8eb2 0xf3c2d0490980ae 0x24362dc85b51217 0x243e0cf81a30609) (w 0xc62488c1e10399 0xc6a489c1ef04ce 0x1b241a44915853e 0x24663ae865e922f))) (q (q (w 0x246e0ce80010d16 0x18620f9c1f303f2 0x178c3e5491d890e 0x1d2e3b2874a923f) (w 0x1f32490c44101d5 0x197c000491f923e 0x22fc39f465f8cc2 0x1cfe2f086388cc3)) (q (w 0x20fe15c883f0c35 0x248e16982d50f45 0x1b0a492c2d90f21 0x15fc31e46738ce6) (w 0x247616c891c8d87 0x15f2493c6bd0ec1 0x15f2494c06100c6 0xd32495c05d00be)))) (q (q (q (w 0x17842e3492d85aa 0x1b9e42886e6925f 0x922337c66f0d9d 0x19bc3a1485183de) (w 0x24c62f086448cdf 0x1902499c3f50b5d 0xb543de49358b16 0x22de26b88b6926f)) (q (w 0x191249cc85d0471 0x1304498493b8546 0x1cce3a28732927b 0x15aa49fc2710621) (w 0x1d94398494183ee 0x250e21c84228e63 0x191a4a2c2e906a1 0x19cc18749478afe))) (q (q (w 0x252e0d782b49293 0x1bca4a6c4430c8d 0x145a379c6d70eba 0x1d74371494f8a66) (w 0x16e4299861a8dc7 0x1f44129878892a3 0x18f23c4c23104aa 0x1bdc39e47d18b02)) (q (w 0x255616c87fa92a7 0x1c9a4abc5810b59 0x217411d47278eb2 0x217619787aa8eb3) (w 0xc224acc43d06c1 0x10dc1b0495b833e 0x18ac153860892bb 0x14cc315495f8c4a))))) (q (q (q (q (w 0x258e14f830292c3 0x189431481e90ab9 0x259e399856a92cb 0x25a616281e1039d) (w 0x19d633a87610c79 0xd6400089190dad 0x246628085d68daf 0x6724b5c2870591)) (q (w 0x10fc32048a7914e 0x106020836092db 0x25be327865d0ff9 0x13ea4b8c38d06f1) (w 0xd7c27548cd919a 0xfd427f44e989d2 0x25ce38e874689d7 0x18924bac4430ba9))) (q (q (w 0x18a24bbc557091e 0x6724bcc62503d2 0xf4c05746658cca 0x414004497b879a) (w 0xa1c2ef497d8206 0x260613d82c492ff 0x210632488410c31 0x210c27d49838bc6)) (q (w 0x261e383876c930b 0x131c4c4c649094e 0xea436b498b8c9e 0xe2c29743a38746) (w 0x142c2ea498d872a 0x194419c8348931f 0xa8c2e886069323 0x195c35983489327)))) (q (q (q (w 0x26561e885a08d67 0x19d625386750e09 0x16e2382c5810acd 0x22f427f49978a8a) (w 0x63c1a948bd88aa 0x1dc63b886489333 0x14cc2dc47458e8a 0x267617089509337)) (q (w 0x267e00482030349 0x23fc2da859b06c1 0x268e15183189343 0x14d424388370c35) (w 0x2c400d8046906f 0x131c25549a5816a 0x1c6e4b9871a934f 0x175a4b9c25f0b55))) (q (q (w 0xd0c31e49a9850e 0x14dc1f985a89357 0x26b61f685ac87e7 0x13f24b9c53d12e5) (w 0x164c30549af87da 0x219c15b49b1834a 0x19c633886fe9367 0x692376c7450dd9)) (q (w 0xbf40d249b58b1e 0x26e61f685a8936f 0x6fc4ddc5490a51 0x26fe1f484fe937b) (w 0x13ba4e0c48709f5 0x1db432449c38946 0x1d8c4e3c765138b 0x19243b986fe9393))))))) (q (q (q (q (q (q (w 0x272e26a89848ee7 0x11aa4e6c22b0429 0xbbc16349cf86f6 0x131c4c249d1837a) (w 0x1d8c3b2876c93a7 0x1db64e486368ec7 0x18e236fc6df06b1 0xd7c1d949d58ec2)) (q (w 0x168c0e089ba93af 0x1ad431e41c1834a 0x26ee19381890692 0x18da4ecc5b10c49) (w 0x62445e49db911e 0x1c9428b48bd81e2 0x1c9629a83ed0b52 0x18f237fc71d0dfd))) (q (q (w 0x21c23b1c6490ec6 0x1c10a49dd8426 0xf8c1ed49df851a 0xc54339877493c3) (w 0x1b4c4c849e38c92 0x1b5435d49918e3e 0x27960c489848d77 0xc424ecc5f313b1)) (q (w 0x11b431549e7865e 0xac16349e98a66 0xbc431549eb805a 0x1d0e3a2874293db) (w 0x213441d47458b52 0x27c601481ce93df 0x27c24f9c2c3058a 0x27c616182c50342)))) (q (q (q (w 0xda42d4895308a1 0x11424a9c65907da 0x213430d49f586d2 0x27de29a8516909b) (w 0x153429481e10c55 0x15340df852893f3 0x17d413e85d693f7 0x1b6e36d835893fb)) (q (w 0x18da4ffc2f90349 0xde2500c5a90cc2 0x280e2938529005a 0x213e293884f0a61) (w 0xc4c35fc9c70d7d 0x28162a28624938f 0x1902503c84309f1 0xd8c2354a098be2))) (q (q (w 0x28360f2855c9417 0x1762507c5e10c75 0xd62508c5f504fa 0x14042ea46dd8dba) (w 0x177c151860a9427 0xfdc2db4a158baa 0x14740ec8542942f 0x210c27e45438a2e)) (q (w 0x1bce37983589433 0x1122386c71d0e19 0x264427d4a1b81c6 0x15d403283b29323) (w 0x1afc1884a1d8aee 0x19244c384a88d7f 0x287e0f48350930f 0x1f3a510c4c109f1))))) (q (q (q (q (w 0x32c0044a2386d2 0x289e2a285b2944b 0xd32514c36307bd 0xa41614a2b85a6) (w 0xbb43144a2d858a 0x23d606288f4945f 0x238a41dc6531075 0x195448e48df91be)) (q (w 0x274607e89d0923b 0x13aa43cc65310f1 0x197446644eb8cb2 0x1c9632c8724919b) (w 0x20da415c6511055 0x11dc45e48378caa 0x21be32b886e917b 0x2333c6670001))) (q (q (w 0x198c00046698cd2 0x198e345819c8003 0x672345c68d0339 0x1a440ce468d8d1e) (w 0x676349819c8d1f 0x19221acc6d906b1 0x1d9434346498eea 0x1a2638e86888d0f)) (q (w 0x1a0233ec6d50cf9 0x1d7439046818daa 0x19fe3ae867e8d23 0x1a5a341c75d0d05) (w 0x1d7434c46938eba 0x1a2e3af868a8d2f 0x21acc75f06b1 0x1d4c34640018ea6)))) (q (q (q (w 0x1a663a986da8d1b 0x19e2347c73b0d1d 0x1c4433346798e22 0x1b5638886dc8ccf) (w 0x19a234fc6c70d3d 0x10e44c946698d8e 0x1b6632888728d8f 0xa3236dc64f13a5)) (q (w 0xddc21046dd8392 0x1ba2388c0d30012 0x157c2dc46e98e0e 0x16862db85a1033e) (w 0x220a38ec13d13cd 0x1c1c4e24721857e 0x1d4e1d389888e77 0x175a3aec3d10b6d))) (q (q (w 0x85a3afc42101a6 0x34418d476580c2 0x21ce41e86c88eeb 0x1ac23a1c7430b59) (w 0x22b422946b18cce 0x10dc4ba48ad8c32 0x175c21c85de92eb 0x264e19b866a9313)) (q (w 0x274e09e873b0955 0x4f431e88a50955 0x2812452c32f0996 0x100c50949e78be6) (w 0x28c606684209427 0xb1a519c60b0bb1 0x1bb41ee4a358392 0x28de439834c8ddb)))))) (q (q (q (q (q (w 0x20c61a688310c35 0x99c51cc4030bb1 0xb140df83089477 0x99c48c4a3d92d6) (w 0x28fe2c087429233 0x18ea520c2870635 0xdb41ef4a43917e 0x10341d14a45810a)) (q (w 0x291e4e4863a8747 0x19d2456c0f11159 0x26da33ac581074e 0x21cc1a449b785ee) (w 0x292e20489869493 0x29362be822b0b45 0x22527c7070959 0xb644564a51804a))) (q (q (w 0x294e36a872a915b 0x1ce2527ca4f1389 0x2239cc5890daa 0x16144534a5581fe) (w 0x16042d445858b0e 0x1c76339871c8b0f 0x18a252bc58f0b69 0x19bc2d74a598bc2)) (q (w 0x1bcc2074a5b869a 0xdbe00a836e94bb 0xd8252fc3ed140d 0x25b2530c4e109c6) (w 0x76c30b496d887a 0x1622531c53d0b5e 0x151c29345898e6e 0xa8c18d473786e2)))) (q (q (q (w 0x299e1b8852694cb 0x16ca534c35b1439 0x16d2535c38f0716 0xf6a536c5b7072a) (w 0x28521b7c3dd06de 0x142c2ba4a6f8a16 0x186c14d85ec94e3 0x17dc20985d494e7)) (q (w 0x29ce539861494eb 0xf6a53bc5f90bad 0x19a21dfc3bf077a 0xf7c1ed80510026) (w 0x115405d841094f3 0x29e437a4a7b88a2 0x114422a80bb0822 0x29f61e483b48823))) (q (q (w 0x29fe2c683af0ae9 0xf7c1ed80510759 0xeb6335872c80a3 0x13ea540c88f09f5) (w 0x2852541c3491126 0xec425f4a8592ea 0x23d40974a8782a6 0x14c41c785289513)) (q (w 0x19142e8831a9517 0x182c43a89f0951b 0x162c42d893493e3 0x29c41e38a1c90b7) (w 0x173c3214a8f8a16 0xe4c1cc88869523 0x2a4e0a5831c910f 0x3ec0044a958426))))) (q (q (q (q (w 0x37406a4a9781fe 0x97c16f86d881ab 0x2a6e19387689533 0x2a761d980070841) (w 0x1dd254fc6110c75 0x97c1a3477581a6 0x17a42f3858505be 0x168a550c63d0c76)) (q (w 0x2a8e2be85750412 0x16e2552c2090639 0xf3c3234aa78a8e 0x2aae2cb86469553) (w 0x2102556c2870585 0x13641b04aaf9262 0x17843134ab189ba 0x22fc1a4863b0596))) (q (q (w 0x13f438f87150da6 0x7f2559c99707c6 0x2aca34dc68d0d36 0xfb450c4ab38a8a) (w 0x14437186ae956b 0x2ae617f8352956f 0x16b2529ca530a81 0xbb41a846e78dce)) (q (w 0x2af61a282b49577 0x14a4293802d0395 0xb1c14f8290957f 0x11b43144ac18592) (w 0xd244c282cb1587 0x2b1e2a88360958b 0x2b26247848b06c1 0x13e2533c54b14cd)))) (q (q (q (w 0x280a565c4cd08de 0xd82566c527071a 0x2612567c497092a 0xf344124ad188da) (w 0x164c3234825887a 0x2b5618081a495a7 0x18aa56bc59106c1 0xc9c1a44ad985fe)) (q (w 0x2b76193834a95b7 0x191a56fc5ff0c89 0x33c1474ae18b22 0x2b9618c8ae3863a) (w 0xb22573c5330a4d 0x148c2354ae9850a 0x18ac31482c70872 0x18a2575c2f30202))) (q (q (w 0x9e418d4aed85ce 0x2bc64fc81a495df 0x27b2579c2f10349 0x154c2da4af58a9a) (w 0x4c257cc58b15ef 0x6843044afb807a 0x14042bb4afd8aba 0x2c062808a1c95ff)) (q (w 0xe8a581c5570349 0x117429343a3880e 0x1dcc20489f4960b 0x2c1e3a6876e8ee7) (w 0xc62576c5f515d9 0x2c2e1438b098412 0x177a586c9f9157d 0x22dc5044b0f883e)))))))) (q (q (q (q (q (q (q (w 0x2c4e1938ab29623 0x28d258ac89309fd 0x224439a4a3581fa 0x161e1f68586962f) (w 0x2c662fa82810bb1 0x190a58dc0730155 0x16643214b1d8be2 0xd842cb8a08963f)) (q (w 0x1d7e3af85d49643 0x246a591c58d06c1 0x7544534b25866e 0x99434586a8964f) (w 0x2ca621c83608d53 0x2cae2a98545039d 0x190a596c5fd06c1 0x163c2db4b2f8b26))) (q (q (w 0x18ac1798b0c9663 0x2cd638d85ac9667 0x13ea59bc5e30c75 0xd7427347578eae) (w 0x96c12f866a9673 0x2cf62e182b69677 0x17aa59fc19106a5 0x13e25a0c6d50e9e)) (q (w 0x17cc2ea4b4387c6 0xd825a3c413168b 0x25b62c5888712da 0x17625a4c5490b69) (w 0xf1c4ae4b4b8506 0x2cce2a28b3292bb 0x13fa5a6c6d50e9d 0x13fa5a7c5a90e36)))) (q (q (q (w 0xe644274b5188ea 0x16640d24b538a4e 0x1534180862a96ab 0x2d6616d866a96af) (w 0xd325adc35f0b3d 0x1b2427f861b0b4e 0x1dbc41e8891105e 0x1c6c2d745a790ca)) (q (w 0x2d7e1fa84eb16bb 0xc6a5b0c40908a5 0x1b041894b6390e2 0x2d9613382c28d83) (w 0x18925b3c5ff0c51 0x17e43224b69904a 0x2db62fc864296d7 0x18aa5b7c029020d))) (q (q (w 0x18742d94b7185fa 0x18225b9c5970c82 0x2cd42754b75887e 0xfb42d744eb87ea) (w 0x17a42f38584966b 0x2de64b085ae96ef 0x213a5bdc13d0951 0x3340044b7d8a16)) (q (w 0x71c28640cd8052 0xa625bfc20f048e 0x76c11283c30862 0x8e2112c16702ca) (w 0x13544c8429983de 0xce426a88cc8863 0x264617087e0919b 0xc7a5c0c36311ad))))) (q (q (q (q (w 0x121c36d4b83841e 0x131c44a8adc970b 0x2e26285857c970f 0x9125c5c8730db1) (w 0xe9c2554b8d83de 0x2e4624387e0971f 0x16125c9c3ef09f9 0x255a29ec53b0a7a)) (q (w 0x2f413a4b958cde 0x121c1708a82817b 0xb6c199834884eb 0xd2414d863a9507) (w 0x93c3314b978666 0xfdc4724b998496 0x92c127819c9737 0x2e7e0a7831c973b))) (q (q (w 0x1752573c50115cd 0x91a5d0c43f086a 0x8440334ba3811e 0x2e9e107831c974b) (w 0x10825d4c50b1741 0x6ec2944bab886a 0x2ebe26084fa975b 0x15b221ac4351461)) (q (w 0xf241d94a31874e 0x127a5d8c57d0aee 0x29ca24ec49d06ba 0xbec1ab449f969a) (w 0x2d3617a835294e7 0x5ca5d9c28b0635 0x14d44184bb5828e 0x30c0bc483184aa)))) (q (q (q (w 0xe744d24bb782ea 0x7424d2c0b503d6 0x142c5264bb983ca 0xe641b04a4d94e2) (w 0x2eee2858ba9159a 0x2ef614085f50bad 0x1c125dfc60f0c6d 0x6ec1204bc19426)) (q (w 0xc7406783189787 0x2f1e0c187a6978b 0x1f425e4c32f0f4d 0x1dae197876b124e) (w 0x249e4af8afd12c9 0xff24afc19f11f1 0xa8c1464afd878a 0x2b725e5c5df0baa))) (q (q (w 0xb1a56ec263172a 0x8ac2da4b95838a 0x14c40f281ca979b 0x6041a54bcf8a4e) (w 0xdc45e74181864a 0x15f44e6857497a3 0x6c40d5891a939b 0x6c61e884e68357)) (q (w 0x198a5e9c6450c86 0x1a9c11b46978d2e 0x2f5e13882b497ab 0xc3a515c2551455) (w 0x9c2984bd98466 0x69c5b24bdb804a 0x1a9c3398237061e 0x2f761f1899a96cb)))))) (q (q (q (q (q (w 0x2f7e134832b061d 0x2c8a5f0c59d0c8d 0x148c0e74b2391fe 0x4e406b816497c7) (w 0x4e62f889a881af 0x19125f2c5910c85 0x2b243af8be7895e 0x2e842f885d517ca)) (q (w 0x2fa659781a497cb 0x2f943148979053e 0x15f25f2c5f10bae 0x1d7a5f5c5770792) (w 0x17541d78bed88b2 0x95449c4bef9742 0x254c3fa49398cb6 0x1f1c49cc9390fe2))) (q (q (w 0x1dea4a9c0af0102 0x1f1c49c8bf1810e 0x15fc1ea87b712a6 0x11b4201857508b2) (w 0x17545d083610a66 0x24e61cc855d03d6 0x1ef24a9c73d1669 0xda41ef4bf384aa)) (q (w 0x2fde351823c97eb 0x83c1a88bef1271 0x2e841b0862303de 0xe642ae81a1051a) (w 0x24e62eb85d501a6 0x2d3e32c83ed169d 0x28aa458c1af1161 0x2d3c3e34a2b8cb6)))) (q (q (q (w 0xd8449c8bea97df 0x15ea49ccba10732 0xc040d285950412 0xa7c1ad83af0936) (w 0x15ec25c8aa28af7 0x220c5d08be50836 0x175406989390c4e 0x131c3e6457b8bae)) (q (w 0x2fb2551c7c11273 0x15ee5d085d50af6 0x8540018971179d 0x2fbe2998bee97db) (w 0xac010812902f6 0x84400481c70a62 0x69414082a117da 0xd6c311854d0936))) (q (q (w 0x15f4566857f0b2a 0x1d7c25c8a71149a 0x17540698be508b2 0x188e5d0846d0bae) (w 0x12e42ba83cf07f5 0x2e842ea84590ebe 0x15ee311857b0726 0x29fc311c8ff06c1)) (q (w 0x2e842bd84590ebe 0x163c2bb457b8baa 0xc7403183b297db 0xd8420b857d17f3) (w 0xa7c0d2820917d6 0x34c314888312f2 0x2fee2ea857b0bae 0xecc0018379179d))))) (q (q (q (q (w 0x175425c875e97fb 0x300632d882097ff 0xd745ff841b17f1 0x8245f5857d17f6) (w 0x18a414f81a51106 0x1754069857b12f2 0xfb41ee441b8bae 0x2fe60c287a68af7)) (q (w 0x19644dc4bfb8f7a 0x25264a486489373 0x1b9c3e74bff864e 0x15f42bb83a10afe) (w 0x1a72373c3ed0cb2 0x191a333c1fb0cce 0x294234ec57f0982 0x2946122824100b6))) (q (q (w 0x804601c31d178a 0x1f0a603c1a5180b 0x110c3034c0986d2 0x692605c6470c86) (w 0x3f41644c0d8402 0x262443a4c0f8386 0x1d5c30c4c118bae 0xa7c15e83048eaf)) (q (w 0x2a2c1bc4c1383c2 0x305e2858528982b 0x90260cc0d10bb1 0xd8c2984c1b83c2) (w 0x307e21b8420983b 0x257a4a6c94d0c0d 0x164c2bb4c218b32 0xc62612c2051847)))) (q (q (q (w 0x25343024c27853e 0x131c26487b48c0b 0x25361af83fc8f6b 0x1e3e3d984870f1d) (w 0x30a640784870f35 0xb22615c3f1106d 0x61c6154c2d853e 0x30be20088549857)) (q (w 0x141a618c58b0b69 0xf6a619c66b0e46 0x70c1644c35874e 0x30e61f784fe986f) (w 0x30ee48a828f0635 0x1ed43d784d51021 0x1b0e45f86c2987b 0x248609889210251))) (q (q (w 0x2ec261fc3d10b3d 0x83c2be4c41841e 0x28e62f08a389887 0xd5a622c20f1835) (w 0x30645d94c4785fa 0x31262c087c49833 0x30fe3218c3f0c89 0x312e120820f1219)) (q (w 0x91a626c4d50f4d 0x2e8a627cbdb038e 0x240d28c518372 0x22629c201041a) (w 0x315e0478c55811a 0xfea629cc53048a 0x31661e783950b62 0x316e0118029048d))))))) (q (q (q (q (q (q (w 0x317626386470f99 0x289262fc22b0349 0xb1c1618c6198b6 0xf3445b84e698c7) (w 0x2214632c44314c2 0x2fb2633c22b0c8e 0xe645064c69840a 0xca635c6270c52)) (q (w 0x672636c389001e 0x2741108c6d0cf2 0xd744a642218136 0xffc1ad84008cf3) (w 0x18dc2bf8a6c87ff 0x131c27e8715117e 0x17c421244018cba 0x100427787cd08d6))) (q (q (w 0x31b61ae85e10946 0x13b43df83691179 0x140118c6d0f82 0x91c3e1805d0122) (w 0x78447487910f72 0x19741808c1b05e2 0x18843bd82530f6e 0x301c56d87ba98db)) (q (w 0x31b40d285990f9a 0x16d41e783fd0716 0x19741ff83e30c3e 0xa9c3bd82530f6e) (w 0xe9c09a8a4e98db 0x11ac3e08403151a 0x20e423a87bf09da 0x17410c80910046)))) (q (q (q (w 0x69460d81e1048e 0x1edc31f85990f8a 0x1dec1298a6d1862 0x181c30585e10cba) (w 0x2a3630682a706ba 0x20e2637c65d146d 0x31ce3df8c7188ea 0x1f3443a84011299)) (q (w 0x13b43e0860d07fe 0xf8c32e85e118e6 0x71463382408803 0x7a4182855f034a) (w 0xffc1fe85970b6a 0xe4c1ca8a8c8abf 0x31bc12987b70abe 0x1dec19e83ff07c6))) (q (q (w 0x157e200860d054e 0xff42cb83cd0c8d 0xffc200855f0716 0x31bc4398c6c8803) (w 0x100632e84010f96 0xa8c4d180610635 0x253611582408abf 0x2a36123805d0431)) (q (w 0x31b60f0819f1836 0x4aa639c5cf0a1d 0x440194c75807e 0x27427f83df0712) (w 0x162c323401187de 0x190c63286468067 0xe262a285b4813b 0x1bb2632c59914d9))))) (q (q (q (q (w 0x319404e46ed874e 0x17fc3214c778b32 0x88c1dd8b2698f3 0xd2427e85190ace) (w 0x1c4c3948733069a 0x20f43b884850da6 0x61432e89850c92 0xbdc17c87bd0f22)) (q (w 0x2ef431488f30596 0x189429987c50526 0x10f450287c30a1a 0x130425184e7084e) (w 0x29843e087a702ba 0x17fc2dc8551116e 0x162c2bf8adf07a2 0x16c45b44b2798f2))) (q (q (w 0x279632e89e48b63 0x2b7c63c85b1164d 0xf8c50c45b18bfe 0x16ec32e8189164f) (w 0xbf418087bd0f22 0x154c4bc862b0c7e 0x154c2dc4b698982 0x2da65b4882518f7)) (q (w 0x1e4263ec2fd06a1 0x94c3bd48bd917a 0x23cc58385c698ff 0x191c2cb86229903) (w 0x188e5b486450bfa 0x165c1b083f90801 0x1e440c485b50b72 0xb2c17e83010f7a)))) (q (q (q (w 0x188c4bc862b0bfa 0x16c4200c1a50aa6 0x1f0c1388c808b63 0x78417885290f72) (w 0x154c57c862b0a22 0x1eec2f887c90bc2 0x31f43de46238b62 0x188e4bc86230cba)) (q (w 0x2972640c5ff0c49 0xf0c06d838508ee 0x59427e84fb04e2 0xc445bd80d702ce) (w 0x1af444f86871122 0xd2436486cb0da2 0x1f043d38325027a 0x191426088b714c2))) (q (q (w 0x1e443dc865d0312 0xbdc17c82e70f7a 0x18a42a885ff0596 0x188c0d285ff1902) (w 0x191206bc5b10f76 0x165c32140db8c3a 0x187406d843d06c2 0x279206dc0d70aa2)) (q (w 0xbdc3de84c108da 0x17fc31382f90f22 0x5945b481a482cb 0x100206bc0db01ae) (w 0x2e3a06bc0d715be 0x1f0206dc9c50e0e 0x17743e44165874e 0xf0e47987c282cf)))))) (q (q (q (q (q (w 0x1d12200c3f906c1 0x2eaa2d8c64d0b02 0xe3441945dd9592 0x225c3e746238732) (w 0x164453883a10ee2 0x2ea43e58a150ca6 0x1c4e646878a16 0x1af60df81bb051a)) (q (w 0x177c2fa89dd034a 0x1e9a365c50b0baa 0x1af4294474582ee 0x8ac4ee81a50a92) (w 0x142c538857d149a 0x229411687448d7b 0x2da63e6857f0b46 0x1d5409789250c2d))) (q (q (w 0x128c1d9883d0d0e 0x142c2ea85e106c6 0x1f02343c7cb0ca6 0x1f1c343892589da) (w 0x15240f481eb06f2 0x6ec2948a8b0a66 0x19428581a5042a 0x191c1af8a148d0f)) (q (w 0xde42768a8f0766 0x67c1028abf071e 0x31406587b90d0e 0x1406982830512) (w 0x1a1e03285710a16 0x28525d5c1e9058d 0xecc1af87110c8e 0x1942b88711951e)))) (q (q (q (w 0x5dc5e44c818a16 0x228c09a830f1793 0x69411489c513c6 0xa343e6864b1756) (w 0x17542fd84470bee 0xebc1b08975082e 0xb40158a031902 0x1a1c004837706ea)) (q (w 0x7bc3e5850b0f76 0x22f2343c26700ca 0xd4409787bd07da 0x2eec20b85d5088e) (w 0xd8c28583af06c2 0x1f1c32987110f7e 0x694501854903d2 0xddc1ba80210056))) (q (q (w 0xa1c43882090f72 0x1f2c28586870502 0x1082343c0650ae2 0x22388c379000a) (w 0x1c4245ec377083a 0x225ddc361075e 0xd6c1ba8a1d083e 0x177c4c488bd1776)) (q (w 0x142c2b880650d0e 0x107c1d880088d0f 0x1b9a54eca9d1903 0x1edc1a887bd04aa) (w 0x1f1c0d281e10376 0x2854151858b0b26 0x2a2c54e85d50bbe 0xd8c1ae837106ea))))) (q (q (q (q (w 0x142c3438beb0aee 0x1427683788dcf 0x67c5f685609907 0x241bb81c11406) (w 0x17542fd85f71906 0xd842bb83b1082e 0x142c3438beb0dce 0x18dc26587449907)) (q (w 0x111c325883d0ec2 0x29d42ea87cd0bc2 0x16403183790826 0x320c3e083b30006) (w 0x15fc373836112ea 0x142c343857717d6 0x17ec35e46878f96 0x26242098a750baa))) (q (q (w 0xb1235ec50b06be 0x158455f827d1822 0x2eac29446e78342 0x6942eb828d037e) (w 0x285423386e70c16 0x1af41b0858d0b22 0x1c108821306f2 0x15f4538822b0006)) (q (w 0x2852233c50b0d0e 0xddc45e86bd15ae 0x1af63438a710a16 0xd8438885911429) (w 0x91c10a46e78a16 0x29c411581c10502 0x26241af8bdb0afa 0xf9c24f47118a16)))) (q (q (q (w 0x24043aa85a907d6 0x11ec22886fd0dee 0x100c21d812f0f22 0x15842ea865303d2) (w 0x18b42c585f70f8e 0x1b9c2138ba90e22 0x14cc29180210056 0x1af43df8a0306f2)) (q (w 0xd8c28585bd08ce 0x1a1c538857f0f96 0x17ec2fb81c087cf 0x7061af84170baa) (w 0x1b9423884790d31 0x235437b805108a2 0x1dec1f885a90e7a 0x28543298403015e))) (q (q (w 0xf541e785910f8e 0x7041b083b914fe 0xde42998bdb0042 0xd8c2b187bf1406) (w 0x29c4115857f0f96 0x128c28586870afa 0x7061f384ed07ce 0xf9e11e80af17e1)) (q (w 0xf7c1f885b90f8d 0x1bbc057877b17e2 0x1edc1f5c3e70d4a 0xd8c495821100ae) (w 0xe2c343857d03de 0x2a2c0d38391071e 0x12fa233c50b0382 0x177c50a80cf0c7e))))))))) (q (q (q (q (q (q (q (q (w 0x22b2238c41f0baa 0x31c097879108f6 0xa2c2ef8403019a 0x6fc0dd87b9139a) (w 0x1f1c0d2865303c2 0x29c4115858b0bf2 0x127e2f0850b0afa 0x11ec45682c50f71)) (q (w 0x334063812f0f22 0x21d4325840301a6 0x178424f87cd142a 0x119c00484710ebe) (w 0xdd41c88a8b0f7e 0x7041ae838d06e2 0x142c3e5868714e2 0x15f41158af08383))) (q (q (w 0xe341ba8a9d14e2 0x17d42f9850b06b6 0x153462f44678382 0x2eec5018beb14e2) (w 0x142c45e846706c2 0x119e0e085f50be6 0x1534294802d0d95 0x142c538822b034a)) (q (w 0x277410a44718382 0x1534294802d0376 0x127e0e0850b034a 0xb4343c2890011) (w 0x1bc235ec529157e 0x5dc3e787a70e3a 0xd8c00480cf018a 0xb1c14646cb84ce)))) (q (q (q (w 0x187c36580050056 0x8143dd86bd0a46 0x1f1c24f819f0412 0xf241e587c1144e) (w 0xe841d783c5078e 0x17cc1b08beb08e2 0x142c2ef81c10bea 0x18e42608bc88793)) (q (w 0x15fc11687610c6e 0x1f1c2bb864d107a 0x67c35e8c69040a 0x3143dd8af10a16) (w 0xdd40048871019e 0x177c1e4838d0a96 0x142c2f085f508ce 0x106a1e4c7cd0382))) (q (q (w 0x275a233c5d704fa 0x91c4e68bbb0972 0x106a238c50b0baa 0x2f6c0168471050e) (w 0x22f4069800906ea 0x142c1e485d50bae 0x142c5f243758382 0x118c2a583788793)) (q (w 0xc2ea85dd0c4a 0x15f41d88beb000e 0x7041e483750416 0xaf431544718a16) (w 0xe3424fc54b1516 0x2fac23885f306c2 0x9f44fd81a50416 0x142c0e083c906ea))))) (q (q (q (q (w 0x27e46038b0c88e3 0x2fac1b0838d0a96 0x17cc2fa828d13ba 0xdd400380030a16) (w 0x106c23881c10792 0x11c60e0850b08e2 0x240c3db81e307d5 0x8ac1088057034a)) (q (w 0x2a721f5c1a703de 0x15f45f5836106e2 0x7041e483750006 0x142c23889890bbe) (w 0x24ac1b183ea8bbb 0x1534294806514e2 0xdd42ee820b034a 0x11c42eb85f50792))) (q (q (w 0x27e21f5c50b0382 0xfac2c6836111fe 0x1941058a71034a 0x175c4c485f50bba) (w 0x7041e4837508e2 0x151c1b041c18a16 0xd6c52643758b1a 0xfae2fc83750ac2)) (q (w 0x9f42eb89890bea 0x82c5388bcf034a 0x79400180650422 0x704419850b0a62) (w 0x34c0e3800888e3 0x2ef42ea85d7042a 0x71c10a45dd8bea 0x175c06982810012)))) (q (q (q (w 0x17ec1f546bd8baa 0x15c40d285dd0d7a 0x142c29881e50456 0xfae23881c11066) (w 0x93412880ef0cc9 0x1aec11b82b9056a 0xc2c30b875b0d4e 0x1ee43db821505b2)) (q (w 0x7bc0d381c9038e 0x1a8c1f340ef8f96 0x151c1b083c50796 0x3bc097879084a3) (w 0x7c12887c716a6 0x16f43db8bcf17b6 0x7bc0d388330a66 0x178414983eb14e2))) (q (q (w 0x1f2c3e6864b0552 0x17ec50a80cd058a 0x1af415182a70bf2 0x14c423881a30bba) (w 0x129a077c50b0382 0x11d430a4251898e 0x1efc1288709105e 0x24640841d0f82)) (q (w 0x100c32580ef038e 0x17ec2fc8a150f9a 0x177435e87cb0bc2 0x14cc28585310346) (w 0xe8423881c11066 0x2f3a077c3eb14e2 0x182c002861f058a 0x81421c85d10842)))))) (q (q (q (q (q (w 0x20cc0f280ef034a 0x142c0e08531019a 0x1b7400440cd88e2 0x1c3a2eec0d304a3) (w 0x7c25383e70d4e 0x10740048c5d17b6 0xf141d787c1019a 0x182c2a5836112ba)) (q (w 0x100c2ee85d71312 0xe8423881ef034e 0x1edc11483eb14e2 0x6943168209040a) (w 0x142c29881e501de 0x2f3a066c1c11066 0x14c412880050512 0xfac534856084a3))) (q (q (w 0x175c06687cd0be2 0x81412885df083e 0x3bc0d2820908e2 0x20cc285853103ca) (w 0x31dc2db43e78382 0x1a8439e89328bbb 0x2bc3bd8257046e 0xe541ce800917b6)) (q (w 0x1f1c2b083e70ca6 0x1f342f887cb0bba 0x9442eb85df019a 0x8a410282090f6e) (w 0x11c41f580ef034a 0x7940d3853303de 0x704419850b0a62 0x12043a885ec819b)))) (q (q (q (w 0x186c30b824d0cd6 0x24043aa85ab10f2 0xb6415a86b702b2 0x2f3c014812f0f22) (w 0x194c29881a70462 0x2bc3bd40ef8f72 0x20f439e85a907e2 0x71c004892b00b2)) (q (w 0xa7c15080ef0f6e 0x17e42eb826704fa 0x194c1ca839d0526 0x1f1c2b08b53034a) (w 0xf242c585930f96 0x79429985bd0c5a 0x15f40e088330a62 0x142c06685770afe))) (q (q (w 0x714602828c81df 0x95c3ac424d8346 0x24ac057877b17e2 0x69c419853304a2) (w 0x15dc2bf81c10a62 0xf9e3db850b019a 0x7fc16782d70d2d 0x8dc11d82b5009e)) (q (w 0x16ac3a486a70d76 0x2f6c057877b04ae 0xc2c14387b9179e 0x99c12687b707ce) (w 0xe541ce860b0bae 0x158c3e5856106ba 0x14c40f281a70a66 0x19342bf81c11066))))) (q (q (q (q (w 0x86c0d187cd0f8e 0x3bc5f585a3045a 0x13e28580cd0aee 0x152c1b085f30835) (w 0x3345f581c11066 0x18c5b441ff8a16 0x7fc14387bb04a2 0x93420b843b0f82)) (q (w 0x17cc4ba89890baa 0x68c027854b06c2 0x20cc3e385a30c9a 0x2fac2bb81c10a62) (w 0x142c066857d0742 0x5da027c0ef0f9a 0x71c004805900c6 0x1f0445287a717fa))) (q (q (w 0x17543dd8413082e 0x192c13e82810542 0x6944ba89890bf6 0x151c5f683750f96) (w 0x3bc3e6804f0a8a 0x704419853103ca 0x15fc2be83a117d6 0x13e28580cd0aee)) (q (w 0xdd40d282831311 0x20cc29881e517da 0x142c06685770382 0x17cc5be40ef809e) (w 0x152c1b041ff86ba 0x6942c981ff142a 0x79406982830baa 0x15dc0e088330a62)))) (q (q (q (w 0x13c28580cd17d6 0x17e42d1404f81de 0xd842a589b10346 0x3bc02785d71312) (w 0x794066857717d6 0x142c0e088330a62 0x33631587ca809f 0x208a077c46d08ea)) (q (w 0x28da0e0c64f0caa 0x7fe0c4865d05a6 0x93628188490ee1 0x94623a84770f45) (w 0x1e421f3c4870f31 0x34c14843eb890e 0x146a1f8c2a30ba2 0x100c2ef447186d2))) (q (q (w 0x9441f388048903 0xf9e1d3881c84a3 0x2ba2d5c2a30585 0x1cf42d44697873a) (w 0x1af608180088d6f 0xa42365c05d0481 0x1b7616382c30196 0x4c2372c4750f7d)) (q (w 0x21fa373c03901fe 0x1b2c12346fd8422 0x1541ea807c8d97 0x1c260b981790c8e) (w 0x1c3e3e1804f0f91 0x2434313843f1645 0x79412347118c56 0x1d162a9890c8e3b))))))) (q (q (q (q (q (q (w 0x1d0e32d82630e85 0x1d6628681bb0349 0x1dea3ccc36514a5 0xd04521418b8316) (w 0x131c36d89c51082 0x13044a385ac8f47 0xfb441e8a5f0e7a 0x180630083609093)) (q (w 0xbe443cc0e10265 0x116c21a487f959e 0x116e0c587bc886b 0x29ca456c18f1699) (w 0x63c55c48bd8326 0x255e326895692bb 0x1f424d8c64b166d 0x81412247d18c9a))) (q (q (w 0x275e0828c36939b 0x26ba4fdc64b1505 0x193c4dd49af8cb2 0x161e32c85869377) (w 0x2b723b5c64d0ed5 0x6144664a438cb6 0x29360f28baa919b 0x1e623a2c19f0e89)) (q (w 0x194c4f7479986d2 0x260e325898293df 0x297a500c64d1401 0x194c5314a538cb2) (w 0x298e2458aea94bf 0x13aa13ac65504e9 0x19445cb44eb8cb2 0x267632b899c94d3)))) (q (q (q (w 0x24e04980030129 0x2b2a04ac65907e5 0xa2c60c43f38c9e 0x2a7632e8b869507) (w 0x2a6a13ac18904e9 0x19445ff4a9b8ca2 0x20c632d88309597 0x2aca56ec65d1625)) (q (w 0x19644244ab38cba 0x2bae19287689093 0xd42578c22b0b3d 0x182c2eb4b0d920a) (w 0x70c5604b139312 0x2c8e28185189583 0x1e3259bc2e306a1 0xfbc3bc4b6987de))) (q (q (w 0x1b2c11582188ef3 0xfbc3bd4b7d8482 0xba417181a4970f 0x2eae1e283b2972f) (w 0x23e25ddcb7d0b69 0x91a5e4c1c5036e 0xb1a5fec6cb0122 0x7146354bff8046)) (q (w 0x30de06885de9833 0x267e13e8289133d 0x294260ccc19058d 0x2a2c2b04c5d80c2) (w 0xe842bd4c6b8a52 0x2c2640c57f0aea 0xe9c3e24c838452 0xeb61d68540990b))))) (q (q (q (q (w 0x222a0c5450c4d 0xa8c1624c878386 0x2fac2d14c898c4e 0x30542984c8b8aee) (w 0x32361078c02982b 0x5522eec5990bb9 0x8141204c8f8192 0x324e1ce80469923)) (q (w 0xc6a64ac0c90635 0x4041624c978eca 0x326e2b785b49933 0x191a608c2871821) (w 0x181458f4c9d8b32 0x8ac18c4c9f8b32 0x328e13c81a49943 0xed2347c68f0d89))) (q (q (w 0x247c3e443b586be 0xc7403181548d8b 0x14d430b4ca5978a 0x32a642c8008994f) (w 0x19863e8866112ad 0xb12655c08f0491 0x32b61438aad0052 0xa40de8ca30589)) (q (w 0x32c662d8008995f 0x1af2659c14f0f4d 0x2d6c30346bd93ae 0x14ba5adcc3f1816) (w 0x2d6a65ac50d06ee 0x12dc6524cb7854e 0xf0e1e185c6896f 0x2ffa65cc0fd025d)))) (q (q (q (w 0xe4c3154bff804a 0x9e43044393872a 0x4043c84cbb850e 0x95e12b877a997b) (w 0x26c265fc1030589 0x18ea4e4c64b1392 0x1d8451cc4a91472 0x3306432883d0e1a)) (q (w 0x1042661c15114a1 0x15fc3b1441186d2 0x13c3e24cc58b6e 0x18aa664c7c9198f) (w 0x1852665c62716ea 0x192c2c2853d08f2 0x11ec078883e88f3 0x9c415b453d85b2))) (q (q (w 0x2bce1738af2907f 0xb1a666c3030c51 0x2f12667c2ef036e 0xba40d24cd18402) (w 0x334e2a28abe85d3 0xd8266ac5f10c4d 0xbdc5aa4cd787ee 0xd425aac35105fa)) (q (w 0x7bc1204cd9936e 0x31dc2dd4cdb834e 0x33641a886430c3e 0xf341fe4b5596aa) (w 0x337e32a8a1899bb 0x5e40b9805500f9 0x338e32a884499c3 0xc01282190489)))))) (q (q (q (q (q (w 0x339e09e87a699cb 0x1922674c26713e5 0x33ae0d78bd597aa 0x33b63f081af1029) (w 0x2462677c64d0ee1 0x185c35685190bc2 0x2466417866d0e4e 0x308a53bc28114ed)) (q (w 0x9bc15d4c238412 0xf542d14cf1816e 0x157c64a800899e7 0xa9c16182c50052) (w 0x17845614cf58546 0x22443b0863b09f6 0x2b0e432883d09aa 0x1df63c4877d0ff1))) (q (q (w 0x28da3c4c6511715 0xa1c2ec4b8b85aa 0x256e0d1895a99ef 0x2532360c6c10955) (w 0x6e41234cf9838a 0x33f626686d499f7 0x1d424c9c3331325 0xfb44ab4cff9676)) (q (w 0x1b7a680c83d0e7a 0x17aa681c4d1099a 0x15f267fc29b19fe 0x120c4df4d058762) (w 0x33f62688cfc937f 0x30ca683c5bd0db9 0x1b7a619c5e30bd2 0xe2c5014d098a76)))) (q (q (q (w 0x5c0da4a038a4e 0x14a438e8c6a836b 0x2efe5df84f89a17 0xb3e16b82cf0cd5) (w 0xc6216bc8510ad1 0x51c0044851841a 0x343e05f8a5c9a1b 0xd82688c1470635)) (q (w 0x105c1b04d139516 0x345e0d785189a2b 0x912463c213118d 0x2f6c1bc4d198422) (w 0x2e9268dca8b0a62 0x5341d8808d00d2 0x1f3e1d087ce974b 0x1b7a640cc811371))) (q (q (w 0x2a7c4c242cf859e 0x340c54fc83d0ec2 0x27ec1a489bf0cd6 0x245a4fdc83d0e26) (w 0x27ea48bc83d153e 0x21124fdc83d0d92 0x1a342c44a9f87da 0x1a36115890c8b13)) (q (w 0xebc2bc4d1d8712 0xfc1b04d1f8b1a 0x14cc2368b4e9a43 0x98c4994b4f8c52) (w 0x177c4c484209267 0x34961f78a189a47 0x28e2693c7ad09aa 0xd5251cc8bf0e0e))))) (q (q (q (q (w 0x2a345e14d29831e 0x34b667e819c9a57 0x18a2697c4d51431 0x16e2698c5f505ee) (w 0x279c1b04d338716 0x265c1fb83f9159e 0x34de14f83509a6b 0x298269cc5491861)) (q (w 0x166469dc64714da 0x16b434e84fc9a7b 0x1b3c36889011122 0xe741cb85b89a7f) (w 0x2ee60128bb89a83 0x18aa5a7cb4f19a9 0x165c2a98d43959e 0x17c43224d458602))) (q (q (w 0x352613886be9a8f 0x19126a5c65d1569 0x30c46364d4d854e 0xfb441b4d4f83d2) (w 0x354e2648a189aa3 0x1c44315843f1341 0x200c47083890a82 0x15fc39f48e18ffe)) (q (w 0x142239fc8d30836 0x6411e851d03ee 0x1a4433f80f70026 0x2f5c134826f1732) (w 0x4e0d782b50572 0x6632486d31589 0x1aec1378cf10d7d 0xabc11b40f78c92)))) (q (q (q (w 0x194432486a70f12 0xf441b042379596 0x1cfa134c5b711fe 0x120c27c426f8a16) (w 0x19fe263863a855f 0xa3239fc1f71291 0x162c2db494981a6 0x142c2fb8d12958b)) (q (w 0x9a621e826899e3 0x3052497c501125d 0x8142bc4d138a16 0xd6438184889aab) (w 0x16e42cd8ac686b3 0xfdc20044898b6e 0x62381c4890803 0x318200cc65d141e))) (q (q (w 0x7145ca82c30d96 0x2b1e674873e941f 0x6641e87610031 0xa9c3214b958cba) (w 0x318e3658c6298c3 0x16dc674ca6d0139 0x35660d38b7c9aaf 0x29826adc0f90011)) (q (w 0x231466a8d470732 0x357e0d3851a9abb 0x17b2678c59119e1 0x358630b861b085e) (w 0x358e2a383f90b71 0xbcc2a584970c55 0x2714398856c9acb 0x1cf42368b789acf)))))))) (q (q (q (q (q (q (q (w 0x2de61f6883d1092 0x25026b4c1e90b69 0x17c1d94941874e 0x35b60db86dc9ad7) (w 0x16d26b7c2e510f1 0x21c11c47118e22 0x9da6b8c7fd04a6 0x131c40742778d62)) (q (w 0xfbc42246b19046 0x35d600f812e9ae7 0x25bc45c817b1ae5 0x35e622584ee9aef) (w 0xc7464682011219 0x186c13185330f8e 0x35ca6bdc2d5069a 0x9640ce4d7d92de))) (q (q (w 0xd241a582cd05a2 0x24b6129892c9aff 0x360636888911871 0x36066c0892d0f79) (w 0x1dea549c20d1525 0x11d46b94d779aee 0xc7411481769ae7 0x1b541e0863c9b07)) (q (w 0x225cec2cd173a 0x272c3d34d858d96 0xc726c3c47512de 0x361c3e64d898456) (w 0x361e0bd818d0f96 0x91c3db4d779aee 0x2040d382351b17 0xb4412e834c9b1b)))) (q (q (q (w 0x33f44c98d7e9b1f 0x211450c84731a06 0x20f43648d8f07de 0x1dec4b7817b1aff) (w 0x364e3dc818d1b23 0x1f3219dc68f0675 0x360c651468f9b26 0x47409082c703ca)) (q (w 0x47617986290c4e 0x360e4e88d830349 0x364e18e805702ed 0x32b42638a4b0f91) (w 0x52c0a780090f82 0x226cac8fd026a 0x32ec0718d831b26 0xbcc47e8279023a))) (q (q (w 0xbcc4b78d950636 0x4763e68d770d1e 0x18a409785f311e9 0x360e2ca85788d1f) (w 0x1c426c9c3390031 0x83c6554d978aa6 0xce426a80189957 0x366e6c987a69b33)) (q (w 0x35dc6cec96f02f6 0x47608e8c4d023a 0x2b3a6bbcc3d1431 0x4743e64d9f875e) (w 0x5ec6268d9a823b 0xd465c4da192de 0x18a465d84470012 0x6265cc2f311fa))))) (q (q (q (q (w 0x8246c14da3989a 0x2b4656886289b4b 0x349208ec11d0f79 0x1f34626877b0c9e) (w 0x36a626a8cde9b4f 0x2e4c27d84750f15 0x1ecc3bc8b509727 0x208c5b48b508ef3)) (q (w 0x1de65c9877909aa 0x369a3d9c39d0089 0x2d460c9818f02f6 0x692284c5091a2d) (w 0x2d4408e4b938abe 0x345e2a6852e823b 0x1f326bfcd7f0ef5 0x36726c8c7bd1b22))) (q (q (w 0x4742608d91031a 0x36463dc87bd0f9a 0x1dec6c08d7b0f6d 0x1b4c417818d02d6) (w 0x10c438f87170f4e 0x1f2c23a82d509f6 0x1f343de87b91b22 0x25bc08e84c102f6)) (q (w 0x36060b5831a9af7 0x2b426c8c4431975 0x25bc260817b05e6 0x367608e8d7b1b22) (w 0x6340bd8d7d0ef5 0x22fc4d883390f4e 0x1f2c23a84fb0e2a 0x5ec14387c91b3a)))) (q (q (q (w 0x1f346bd896f0982 0x361a4d8c11d0f7a 0x26c46c081991b42 0x2d4408e87cd0f7a) (w 0x10f41cc849a823b 0x291a4d8c6290c4e 0x8041224a47898e 0xe4e1c9869696a3)) (q (w 0x1e4a34bc08d0489 0x1e5a4c8c9231322 0x1e42491c92312aa 0x10fc65d495581e2) (w 0x35ee2a285410c56 0xa3a6bec1b7048d 0x51c0b58adf1a8e 0x367617c86289b0f))) (q (q (w 0x164403e4da18bfe 0x1c06e821702ee 0x351c323828f0456 0x23d4065812e9b4f) (w 0x25e446285fd051e 0x6946d0803d0602 0x6c458e4dab9b42 0xc0409741b19a8e)) (q (w 0x25e40d24dad807a 0x17226d8c5f11b5f 0x1f242048b07960e 0x36ce31485e10f82) (w 0x2984555caab06c1 0x18a431585fd0aa2 0x186449e84fa9b6b 0x1b34368882f1122)))))) (q (q (q (q (q (w 0xbbc17281a48d9b 0x33d667a86429b6f 0x1d5a6dbcdb70589 0x190c32385e10982) (w 0x369e6d3831a9b73 0x2e7c26f814f15be 0x15fc5a74dbb8332 0x12cc18e4b4f8be2)) (q (w 0x2b8a6dec22b0c8a 0x2f12571c1a30456 0x17fc1478007042e 0x9326dfcae3187e) (w 0x2ba6e0c1af06d2 0x22dc114803f164e 0x370e323831d0982 0xc6a64bcc970631))) (q (q (w 0x1f1a6e2c6470966 0x36ac06b8127169e 0x6340bd85f11b7a 0x2b3c2c88dbe969f) (w 0x2d3c5718dab01ae 0x2a7c3e34b4f831a 0x35c6e3c46d1b7f 0x54404b8dc31b56)) (q (w 0x2c741478005000e 0x6340bd8b4f18f2 0x11bc26988a6969f 0xb34168833508e6) (w 0x21841a584ff135e 0x1d243a386d31122 0x1f1c12a83ed0b5a 0x370e2bf8ca101ae)))) (q (q (q (w 0x37126e4c53301dd 0x1ee43d38b4f1b86 0x13bc6dd818d0f7a 0x1edc08e844b02f6) (w 0x372e2c88ace969f 0x28626e6c8471089 0x33a42444dcf908e 0x33a66c48b1f0bfa)) (q (w 0x32726e8cd4515ed 0x22da674cce90966 0x2b7c6d08dd3892e 0x374467481a51bab) (w 0x375e32e86590ff2 0x2d3e08e8b4f1af2 0x11d41f78b151259 0x2c561298b8a925b))) (q (q (w 0x12fc0328571042d 0xc6c32386c71b12 0x2e7c26f814f0c8a 0x376e16a8a489bb3) (w 0x9541f68d3f10c1 0x1ee416a87c71bbb 0x24f44c24ddf8f96 0x16e26f1c8411bc3)) (q (w 0xf8c1b08de58aaa 0x178414788390bee 0xc5c32289a3034a 0x268e23a84b302a2) (w 0x1b1e32286c7097d 0xfc6f3c3f9015d 0x15c02e86c7116e 0x268c18e821700ca))))) (q (q (q (q (w 0x1f2c3dc8c9705aa 0x377c2cc858b0b2e 0xb546dc49a38f6e 0x268c3e587b908ea) (w 0x37640cc87bd02f6 0x4745a788db1af2 0x1942b88a7c9347 0x191c4a184bf0ae3)) (q (w 0x137c0a786451a8e 0x9545bc4a7d973e 0x2de61798b4f8f8e 0x6924d6c2551359) (w 0x166464b82791ba2 0x2de63db8b790b16 0x328c07e82071449 0x18ac01f8557025e))) (q (q (w 0x3ac1798acf06c2 0x12cc26d8443063a 0x29f432386431b8a 0x31e422582f311fa) (w 0x16bc4f484fe89b7 0x1b3c36889011122 0x1b3e12a83ed0696 0x6643de8b7909b5)) (q (w 0x268c17988fd14fa 0x375c08e844b09de 0x136e08e844b09de 0x6941438d891815) (w 0xbbc17289e98636 0xd45ff80ae96f3 0x181c1ae83fb0012 0x3274116859d10be)))) (q (q (q (w 0x191447e81a30456 0x32bc00446078c8e 0x3f40044b9f858e 0x12cc0a98607173e) (w 0x84c004460791fa 0x22da5adcb5b173f 0x1b1c02b805d1bce 0x2d6c2c5821700ca)) (q (w 0x27a46c4803d13a2 0xc6c14382791816 0x181e47e8607063a 0x472363ca2d0011) (w 0x136c6ec81990c0e 0x181e4d18d79023a 0x2d6e40f84751bc5 0xfb46ee8c710ff5))) (q (q (w 0x191464e85e116b6 0x236c4f481a50966 0x181c17782e50596 0x1edc4d184db1af2) (w 0x1d4a26dc11d02f6 0x1f043e28607898e 0x174418c82090f9a 0x11ac20184390c12)) (q (w 0x4bc1ce80450042 0x22240cf81a312de 0x295427784930c52 0x52c0a3816909de) (w 0x1572010c199029e 0x1a3c2f9803f0e06 0x68c18c8bc5051e 0x10e6314818d033e))))))) (q (q (q (q (q (q (w 0x25c235839306f5 0x8a40aa80050eea 0x124c0c6843900c2 0x1c6c4d744399112) (w 0x2fcc2d7468f935a 0xfb44d787191202 0x10e42a2871b8f8e 0x1edc444853302f6)) (q (w 0xfb45ae89ae8873 0x1c0c1c9855c8eeb 0xa3c2e785f3179e 0xe4e314819f0346) (w 0x554035805b1192 0x10e407f80fb08d2 0x10e64448493031a 0x329414785cf0af9))) (q (q (w 0x10e24d1c319178a 0x6344b784ef187a 0x13b43df40218042 0x8626d80210873) (w 0x16bc41084c71019 0x1a84448873d09fa 0x211c3be82390d4a 0x131c3c249e98f6e)) (q (w 0x131c3f9478d8f1a 0x13f43c682531ae2 0x235435387130472 0x28a423546f18de2) (w 0x18242e886f1152e 0x16dc1f183fd06be 0x2fc44b789e90aa2 0x13bc24987b703de)))) (q (q (q (w 0x124c44486290a66 0x16044d6460989de 0x22c435088e10e7a 0x1e0c40082530472) (w 0x13b43f887d7100e 0x81c11582090c12 0x2fc418e831b03de 0x25bc3db84db02f6)) (q (w 0x1dd2304c0210346 0x111c47a46f184aa 0x3ec23483928faf 0x29c052812f01fe) (w 0x5ec38d85b70152 0x1f5c44485330f6e 0x30f40c684930c52 0x10e40c6896f09de))) (q (q (w 0x84304831b1b12 0x2254483402189b6 0x1edc3de877b07de 0x29b466e85b6814f) (w 0x29e4b780a68727 0x13040bb46099546 0x53c18e80a70452 0x47c165817b0c12)) (q (w 0x552010c1990042 0x47e05780a780b6 0x1ef4304cd9b0f99 0x26bc44988609003) (w 0x30f40bd88009127 0x6344b787bf09da 0x1dea010c4db0042 0x5ec55188019a4a))))) (q (q (q (q (w 0x238617c8ad4912b 0x136c21c896f1129 0x3ec06889ce8873 0x69244ac155000a) (w 0x15145c9889514ca 0x14cc38d85530aa2 0x238424988890c52 0x1c6e4b784ef187a)) (q (w 0x238440383391585 0x1c6c27687f10f5a 0x8421c818d12de 0x863db84db02f6) (w 0x1ee43e58b150ef5 0x25bc21cc17b0f7a 0x1e9c19c89168e37 0x1ef43d6c7cd0f96))) (q (q (w 0x25bc3df84ed187a 0x5ec010871b031a 0x13ba010c7b709b6 0xcea38dc0211b76) (w 0x8ec14b821f03ae 0x1a9c483834b0472 0x94c27e871f0da6 0xcea0ebc77f07de)) (q (w 0x8e4166833b843e 0x1a9c4838d8f0696 0x94c27e871f0da6 0xc2c0eb877b07de) (w 0x1ef43db8bf10c5a 0x22566d3831c83af 0x222448bc55706c1 0x325c0d285910602)))) (q (q (q (w 0x17f444a8d871942 0x75c26086450c8e 0x124c6d0819902ba 0x75e010817b0e36) (w 0xcea38dc3ef19bd 0xd2c11c82df05b6 0xcee36986a7120e 0x22640eb84390f6d)) (q (w 0x10e65718ca083af 0x164c10489a30c85 0x3ec0618dac912b 0x232418d8155034a) (w 0x124c6d084ed1b56 0x130421c86469347 0x222446285330de2 0x1bc62498ddd0596))) (q (q (w 0x27a62db83f709cd 0x327458f85990bfa 0x1f1c37887bc9453 0x1efc27689a31452) (w 0x692378c18d02f6 0x124c6e88da11452 0x19646eb87f10ff2 0x1bc60c686f10cba)) (q (w 0x133e26984cf0dbd 0x166464e844313d1 0xcc433549a3963e 0x120c1f283490dbe) (w 0x92c12786d308fa 0x2e2c3248de319be 0x1f043d382d50992 0x1edc27687b90f96)))))) (q (q (q (q (q (w 0x1f2a4f4c8db0f7a 0x1efa514c7b91bb6 0x75c0c686f113d2 0x136c0bd87b70042) (w 0x38c6ba81ce8043 0xb1c0f2849314c6 0x75e17988890202 0x124c0cc86291976)) (q (w 0xbcc26d87bf1932 0x29f427746f18042 0x27a617988fd0332 0x21ec2918db50ab9) (w 0x7940eb842508d6 0x22240cc8287058e 0x13b464c84930202 0xbcc47e86f113d2))) (q (q (w 0x136c3df46f18042 0x148c212846a89b7 0x4bc01a81cf14c6 0x18a416381e50fae) (w 0x124c0808889050e 0x63426d84ed1932 0x8417988fd0de2 0x27a60d3823c8de3)) (q (w 0x1f2c3bd8aa30e35 0x94c19d4a5589da 0x2fc4185877b0c92 0x1f2c3db862d02ba) (w 0x1bc446d817b14aa 0x36da19dc4db0332 0xcec3de4a559942 0x236c61e87ac8677)))) (q (q (q (w 0x268c3e347ad89da 0x32646db82cb1bba 0x298e2768101050e 0x23de17788f7058d) (w 0x327a561cca31b6d 0x23dc5618ad58346 0x337c1f183ed0f8e 0x1f043d384c914c6)) (q (w 0x1edc0bd87ad0f96 0x40427686f111b6 0xcec0c6802109b6 0x88411d40218f7a) (w 0x1a9c1908d8f0472 0x1da4422867b0da6 0x88612988650c92 0x2fc43dc877b07de))) (q (q (w 0x1edc3dd817b021a 0x1ea219dc65d0042 0x1f3226dc7ef1b32 0x136c378c8ef1b46) (w 0x1eb62ee80d689b7 0x2c5612a8a638f8e 0x1eec3d383250ed2 0x6343db817b09b6)) (q (w 0xcee010833b0cba 0x5ec3e5892d0ef5 0x236c3df87b70f72 0x19ac26744db8676) (w 0x1eec1928dda925b 0x6343d387cb0f72 0x5ec19d88db09b6 0x1eea19dc7bd0042))))) (q (q (q (q (w 0x99c35f44db8042 0x2d760fb89e296b7 0xfd43a1869d1431 0x5ec54d87cc87eb) (w 0x634378469d98fe 0x35a34ec17b0d3a 0x137c1fa87c7193a 0x5ec27781990ef6)) (q (w 0xfd63db84db0d3a 0x1e9c19286cf14c5 0x136c34e83f5031a 0xcec17987b702f6) (w 0x1f2c6b9877a8677 0xfd63df833b02f6 0xfd40c68aeb0f4d 0xfd601087bb02f6))) (q (q (w 0x1b242678b590691 0x211441e898507d2 0x1e9c3e5832508ea 0x94c127877b031a) (w 0x5ec3dd83f50496 0xcec01087bf0f6e 0x29b457e433b8cba 0xfd62c58579158a)) (q (w 0xb1a19dc33b0f79 0x8ec1a681a70596 0x136e291837a899f 0xfbc32e810d0441) (w 0x1443d84da8443 0x7941f8829108d6 0x22243148c99118a 0x1ee408082f3058e)))) (q (q (q (w 0x1f342498da10442 0x13b43e083ef153a 0x8863dd87b704a6 0x1bbc44886770021) (w 0xc8c352868b0cf6 0xd2c267829705be 0x21cc129865d120e 0x1f2c5c587b90202)) (q (w 0x1dec5f882530442 0x1edc32e817b021a 0x4619d80210f76 0x19743048d4b14c5) (w 0x13b43e087a70992 0xb2c5ad8c988443 0xc941108a291492 0x440c687a719ce))) (q (q (w 0x5ec3dd87c10cba 0x1ef419d84ed0042 0x862a2862a8023 0x692110cca10349) (w 0x2b9214bc22115c6 0x36841e481a50412 0xf4c567433b96ae 0x29940b9816f0c52)) (q (w 0x2aa267c0e105f2 0x2ecc1038009006a 0x6c226dc073063a 0x12aa0d8c8c5092a) (w 0x271450c87070776 0xf3c0584609898a 0x125c5678b1107aa 0x81c18e4677918a)))))))))) (q (q (q (w 0x1a2e03981748cf7 0x1a76001800502a9 0x23d2367c2090aed 0x1bc609881290882) (w 0x6923a1cca30635 0xd44e88bff1636 0x8a40b7487395de 0x263405a487b863a)) (q (w 0xd8401a80250a1a 0x137443884db142a 0x3741478209095e 0xc6c18e817501c6) (w 0x53c039887b0cf6 0x23d64c98d0289bb 0x1bc2483c2a30349 0x3f451682c7003e))) (q (q (w 0x69401e89088de3 0x140ad498d840e 0x18043144a638006 0x21fe43f8acf007e) (w 0x17fc43f84e30c89 0x15443154a6585f2 0x18aa571cacf06c2 0x110c0b94aef8aa6)) (w 0x18a4581836101c6 0xbcc43f8acf0c56 0x16b3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,105564794527897),(9,3992255390852409648044672458111832718074830872),(12,75260355200494071089430560),(16,1121528813870317752),(25,139104396075228),(32,954875282531164297),(39,16309379303),(40,100957481266341228285886534),(73,11678122127),(74,1657386792527913033),(78,139104060317896),(83,981870491076804751),(94,34456378341592113233592347),(102,127557845844088),(106,63475173277808086433841299),(107,139104932995244),(109,576519582350270490),(119,127555697582167),(123,4722636731286571761683),(142,1135009921240342615),(143,539804727027128049786806173832),(156,9335174031210079281335),(171,119859250954395),(172,3383607),(178,14630608971),(179,1099002567986659442),(192,96718788228419618215272465),(197,9664208929),(206,222104838832168),(213,31131758528153741401669642),(216,76473745663668571224637593),(218,10847144907794660253719),(224,16913465473),(235,75263565330329698854740121),(249,32340684347767820887670790),(255,35737819283481),(272,1067455928105058472),(274,386576056749472643801173466243810168381466),(283,37781330205429361757511722),(294,4722884455657577693222),(296,136353804386393),(299,79172420902959),(308,132505983983824),(311,63143380721484705236679081946948542524),(314,544986136809275417),(315,34456525915544701164929030),(331,8929291587603662274728),(332,1360181098931675150),(343,12987084355170455912521),(359,36573105438660073663946796),(363,109414243783225349371682914),(372,869296445190471852),(413,626472924181683594682300809369),(428,36271058496239748084465688),(439,100957333674372041076719688),(442,8892398125847945208020),(452,136905372827879),(457,132506990649488),(465,4243161010154053894150),(470,36271648864101102147436584),(474,128657156300938),(479,183624683593798),(481,111834567592453638510764082),(484,1139547611231772903),(499,1135035757280059467),(501,10201538649),(504,134704335896755),(505,1585335794150318160),(506,1139543212647858320),(511,16107839632),(512,132505379938449),(520,6937411062853300212682059015684176),(525,9187577560622870315190),(536,38690238310039066073366557),(538,119861331779735),(540,1090001414502400173),(557,12886081569),(563,9187577560622870315189),(568,1612345848116207654),(572,62476251402708055010567876863376916520),(576,133605830836307),(580,1121528812595183789),(590,136354006220952),(591,75264155684704996470218931),(603,8154375214119725007003),(615,75262532168533737519399065),(621,4929088575553994008828107358871694),(622,343045836366486051350316576920221242302609),(628,138553297944732),(629,4169450597799847788561),(644,886472062269703259057530789935),(670,38690090808156164995727385),(672,1121530463808970936),(673,891425031574052344718489616454),(687,134702725243019),(696,15906463915),(701,183626025746446),(706,37783101318056363772248104),(707,1657393389933256808),(708,33853944816841031007174696),(720,623996742093032377856596476104),(723,38690090848689112069111840),(725,1103483076057931942),(728,563012083009781840),(750,16980517037),(768,1121531011081502901),(770,1117027414004564148),(771,576529478961553490),(772,576510785250131994),(777,911162559004888571988586995760),(785,1094503917571219657),(804,3539072),(815,213856219643910),(816,37783101309053563100954672),(817,213308745809960),(818,34456525915544702910005266),(819,17531121683048928624328710),(820,224851335921670),(821,224853617901608),(822,3449143),(823,3023169),(824,2810167),(825,3547451),(826,316950433158366403938015133756),(827,5132066197313760780878864121471118),(828,14295900304),(829,102815948292235),(830,3547409),(831,14020102025498824761404),(832,3547417),(833,3186971),(835,1094475326778589318),(836,3514653),(837,8117346603139205382289),(838,9298244510967643570347),(839,38689795678268133602615328),(840,3187043),(841,3186983),(842,102816082608267),(843,96218677125259),(844,218258695880776),(845,32038452888361113923944458),(846,119857237680263),(847,3350827),(848,3383599),(849,2482304),(851,3547439),(852,33851841631294956146851856),(854,11437526296992653131814),(855,213310893555784),(856,1135043460169924701),(857,36574286084320138514333728),(858,3121473),(859,15200693639618629533776),(861,3547447),(862,7932924208295196156042),(863,576493741612089370),(864,27808651491857247890653210),(865,15385651980962586394684),(866,138555110080629),(867,828762948696686730),(869,11745411211),(870,97025631653102566966231072),(871,1062978719843836077),(873,3547457),(874,222656742391880),(875,3099395317538511470598),(876,11806479192865622130736),(877,68725584363552),(878,8929061902373466046630),(879,224306009833544),(881,3187019),(882,14362288217),(883,65289927187896921448718471),(884,2842959),(885,7895602824300059607054),(886,576519582283071502),(887,3514703),(888,6789226065828324253831),(889,186372858675272),(891,3383639),(892,2842967),(893,3449175),(894,129758144094347),(895,3514711),(897,1121528812594897041),(898,13356005721448725102666),(899,3416411),(900,76472675432724834878128272),(902,3514715),(903,15771517030),(904,9298280541963551178924),(909,66526627758097),(910,128104850071694),(912,837771247530205330),(914,4464621031976145272902),(915,3449191),(916,3481959),(919,3383659),(920,3416427),(921,3481963),(923,1085494518957662409),(924,33853944816845430664527916),(925,2842752),(927,4722848401019082522671),(928,3088753),(929,842273747176325274),(930,1135044011470176425),(933,3416435),(934,3449203),(937,576519582350270546),(939,38690090862202111517982752),(940,8634098642579275219111),(942,132505983910093),(943,9003105606939157643476),(945,576529479028670524),(946,1053937981860438171),(948,576496490458251296),(949,309519165923766777377276010522),(950,576529479565672540),(951,3440768),(952,3473536),(953,4722884453457749278807),(954,4722875446808317132832),(956,871585959133831136442225188896),(958,8855301942176215605295),(964,562985691509096496),(966,1135026962529230864),(967,1116978479696125980),(972,36271648796553706417479720),(977,38690238458685893672370241),(982,16980582641),(985,1049431081818857606),(986,138548934844507),(999,183632065863750),(1000,14020088508102268911676),(1003,134702188167317),(1024,79173427888160),(1042,14832836817),(1043,1117019161626460249),(1044,8486186887577791701081),(1045,562985690770702365),(1046,1117024659184681049),(1047,3449209),(1048,299615645461891771489036132384),(1049,1094503917638443206),(1050,119311441690777),(1051,36574175471417936736157721),(1052,38690090862199911957856288),(1053,13872496542763753201752),(1054,3383424),(1055,11437499272096421175318),(1056,576527280542253112),(1057,2891904),(1058,70374650413088),(1059,16107307089),(1060,139095804936240),(1061,824256599686439062),(1062,576527279736946744),(1063,9150666051479267770566),(1064,102816284008587),(1065,576522881690370096),(1066,71334740879533037279838348),(1067,12549709851),(1068,828762948495417479),(1069,76473524293741835720483018),(1070,7084252354570109820987),(1071,133603213631658),(1072,96718788444595699400957984),(1073,1080983767806247005),(1074,3506304),(1075,2547840),(1076,8855139778499468304443),(1077,129204092354606),(1078,11142671185715952746510),(1079,124523824041323385426673696),(1080,1094477525801844870),(1081,3793266213131579301841984828874887),(1082,1135043461982617785),(1083,14020088512500382261301),(1084,65288783476248604570755208),(1085,6899861494274374975636),(1086,8560271103646791196762),(1087,616555801570136781616810500241),(1088,1085496714558021771),(1089,837771247731761298),(1090,139104596893867),(1091,1139543212648243401),(1092,1121523864993988761),(1093,1139547611231568050),(1094,869296444452176025),(1095,3121505),(1096,3514721),(1097,38689795606195695553732640),(1098,626468692313927467898292773020),(1099,3481935),(1100,1572993),(1101,120407060603014),(1102,102814874558598),(1103,3383643),(1104,2892123),(1105,3416379),(1106,38690238400125353480118301),(1107,3099395317540793450536),(1108,106115288629401),(1109,127005875364010),(1110,106115020071065),(1111,963870386218524806),(1112,4722830383871055749134),(1113,96218878427275),(1114,1040432131183337622),(1115,139103053766856),(1116,16643727447),(1117,1117010367546597430),(1118,106114214731921),(1119,3416445),(1120,1121530462063755417),(1121,9187573042176412975271),(1122,1139547611231617208),(1123,129207314636939),(1124,12550815883),(1125,2892079),(1126,562998336295403549),(1127,1062978718233223343),(1128,1139547611231699122),(1129,1094504467595583658),(1130,3383631),(1131,4722780858020526293006),(1132,136352327803005),(1133,16644571265),(1134,1139547611231748312),(1135,15637422182),(1136,136901614207129),(1137,2031745),(1138,139104395854029),(1139,119854485659731),(1140,1085494517078286505),(1141,136351656714294),(1142,1044962120432017583),(1143,1134992872366907451),(1144,128650578813027),(1145,133056611278947),(1146,4612104892779514535976),(1147,8892267492867153535126),(1148,1117025214578606248),(1149,16644964481),(1150,842274297670213779),(1151,16175014089),(1152,3481969),(1153,1135039063399211180),(1154,1116994424628682904),(1155,134702188298408),(1156,770203506942501000),(1157,1135037413930442924),(1158,1135039612953886892),(1159,1116998273120780461),(1160,1035929631336022183),(1161,12549775403),(1162,102816753819802),(1163,1121524414548639913),(1164,69955552220664109067963232467118645286),(1165,1918659564040838266886),(1166,1693419988129865753),(1167,138555109056627),(1168,455616342022563348727372857480),(1169,1116998270905163831),(1170,1761370),(1171,623997044361407791259610415304),(1172,129207784136843),(1173,129207784038539),(1174,3431418685473402716189),(1175,1666466567536140338),(1176,16980344949),(1177,13577380161131920236561),(1178,1139544862318485724),(1179,105561236906039),(1180,16912195675),(1181,139102986346675),(1182,16979501149),(1183,11585073225236054728730),(1184,13355929156955450859567),(1185,1103514963975757970),(1186,12953510057),(1187,16980344941),(1188,950361788171845811),(1189,11437445227251558137903),(1190,130303873360038),(1191,1612416766616289350),(1192,113647919311237769784393784),(1193,1855553422804975664),(1194,83568722632727),(1195,13577366650333239574576),(1196,121510599164104),(1197,1116998273120706712),(1198,136902150955161),(1199,1117025214578606253),(1200,136903694680169),(1201,7084382990303103352984),(1202,9187577558973267247304),(1203,1914089222441615402),(1204,69519986937908557633470598),(1205,1094477526070509718),(1206,1139543212648243404),(1207,16913006721),(1208,119311374540934),(1209,111225898316026438285271081),(1210,133605831188693),(1211,1121530462063894697),(1212,136905573990569),(1213,995408227322675336),(1214,118209782145162),(1215,1094498968359362743),(1216,828762948898046099),(1217,563016481593032760),(1218,70374918914080),(1219,576511335945879578),(1220,133605831123122),(1221,68725584314442),(1222,56523923665053956835516555),(1223,1099011915513651410),(1224,1116992773347090489),(1225,1842040971433844776),(1226,1135037413930541228),(1227,136905372786896),(1228,106115221397657),(1229,16174940265),(1230,113647919311233919278915609),(1231,73448995856160252103032966),(1232,1085495068109471917),(1233,9335137988665607946385),(1234,8597119575042276073612),(1235,1558314196654440474),(1236,1099011914909311159),(1237,940873120095289134825966280737),(1238,13577380161132188672047),(1239,193521630543904),(1240,9187577548526832779416),(1241,576491542320398358),(1242,1085497818096238760),(1243,136902151184556),(1244,202317723697256),(1245,37782916774043986778587161),(1246,1085494518957400233),(1247,1585337445699362848),(1248,12987084355170455519257),(1249,1753179),(1250,3408000),(1251,576493741612023834),(1252,563016481593065532),(1253,576529477686001693),(1254,129204361732238),(1255,69521204589670402100478086),(1256,100616656593031),(1257,4722780864068108902429),(1258,15200693646216236204092),(1259,968374537145409671),(1260,75264598474128305788985553),(1261,13023977845518509113436),(1262,8966176068551625236614),(1263,56221766037669437796352171),(1264,183632468197446),(1265,576493191252230170),(1266,50583440990233),(1267,9187573055923462799573),(1268,1360178899841269774),(1269,109413756493959),(1270,1121523865061089449),(1271,544999334170386520),(1272,623996742240588306150480822446),(1273,8486331036855090659496),(1274,1540287703315832914),(1275,13208413754460270772294),(1276,1121523315976634537),(1277,316950433453325140337677893664),(1278,1121529913046130869),(1279,1121498023584923801),(1280,37783212016548400826384464),(1281,1044962122311319761),(1282,1121530463808970968),(1283,70374918914128),(1284,1139547611231781084),(1285,972895731106103367),(1286,1080992019110232231),(1287,127005942538415),(1288,1121529911972389045),(1289,134156726853715),(1290,9298276039463033012434),(1291,132506990518417),(1292,70374918848544),(1293,73752592536779443454320793),(1294,1062978719844090060),(1295,15637946537),(1296,1585388573459939408),(1297,1504264404861640778),(1298,98416425255046),(1299,1121528814205984976),(1300,9150404786065225777184),(1301,96718234826095207838384153),(1302,101167352135815),(1303,1121530462130938039),(1304,1630361895557619754),(1305,76171477315273469722001586),(1306,1040432681274515591),(1307,576496490189815840),(1308,8458366497383761163934009743867930),(1309,134156726722611),(1310,41210997066852412905024768521708699798),(1311,4722929494952654798896),(1312,133603213631642),(1313,309519165923712737481087778833),(1314,1504258905759424519),(1315,576529479565533244),(1316,576496490458316832),(1317,4722884447410435317786),(1318,128105386942614),(1319,576510785586020378),(1320,96218677207186),(1321,7584055384),(1322,8744598964685906321558),(1323,132506923630765),(1324,136903694680181),(1325,316946806048744554688024018976),(1326,34457559077345613054541842),(1327,113652604392412726822567977),(1328,139103053611165),(1329,119859250946183),(1330,76473745384413506678497425),(1331,1121523315976626377),(1332,114859759342597481028821024),(1333,132506990485703),(1334,16175169737),(1335,76171477315286115515269330),(1336,1094504467595583690),(1337,106114214789273),(1338,1139544311555875029),(1339,1139544311555645621),(1340,15090940898555117887506),(1341,846853145309220565352855535686),(1342,76473745555579981345824914),(1343,1085496717980950733),(1344,1715941832947073056),(1345,134156727574675),(1346,9298276039463033086162),(1347,8670960626972128403595),(1348,534854176828931903333271257224),(1349,127008761258150),(1350,8633913992245572624550),(1351,8966180598543021744346),(1352,1139544312227061939),(1353,102816082534539),(1354,129205166907531),(1355,118207768879242),(1356,96718677800186443045756969),(1357,562985691509030944),(1358,37782289530702285125320736),(1359,70376328200224),(1360,63144820487807105951007829197584867388),(1361,16913219677),(1362,129205167038618),(1363,132506654998729),(1364,139102986576077),(1365,1139543211641569480),(1366,1094477526137757862),(1367,9335043363591919697976),(1368,121510733349021),(1369,616566985867709920896671514656),(1370,70376328232992),(1371,826975986097646090927729082438),(1372,136902150979737),(1373,16711688375),(1374,93694149344588813866156065),(1375,8560329705972183711912),(1376,73146875099735434166681735),(1377,6899906536868456636566),(1378,139104396075216),(1379,38219037295322052103627404606087585839),(1380,136903762043084),(1381,562985691509047338),(1382,1044962122311344342),(1383,136903761952921),(1384,9187577528180095549472),(1385,139103993299117),(1386,1139547061408899245),(1387,1139541013624946888),(1388,1121523865061171353),(1389,96718788498638895130804256),(1390,616566985867709920896671506464),(1391,139104932823221),(1392,139103993299149),(1393,9187564032779477254297),(1394,1089973926376145066),(1395,127006881423459),(1396,842273746773524627),(1397,4722659249284238802973),(1398,1121529912375042229),(1399,1121528812863422633),(1400,1080994218401956011),(1401,136901614297260),(1402,1121523315305275561),(1403,136905372827817),(1404,1139547611097555113),(1405,65288783422205408773849233),(1406,114912589840528),(1407,129758144053347),(1408,1062978719307104355),(1409,1121524413810245804),(1410,1044962122311344343),(1411,576524531696025650),(1412,129205167079597),(1413,1094503914618151085),(1414,1116998822675194008),(1415,1094498968963268755),(1416,9335174031210750632136),(1417,9298276039463032750258),(1418,1139547599284871215),(1419,2974049),(1420,1121529911972421813),(1421,6383294111765278867592),(1422,139104933011692),(1423,139104597450925),(1424,76473745663681218024734920),(1425,13208386729564038815782),(1426,309504657116650792613499191302),(1427,114907555790880),(1428,134704336044232),(1429,9187564044322335940742),(1430,1139547611365736648),(1431,139104597401773),(1432,132506923434157),(1433,75264524642109967362801817),(1434,1657395039200673840),(1435,12953510069),(1436,995415378108162204),(1437,1842034374364004401),(1438,93696068076206599713513494),(1439,106115221397649),(1440,36272091640008665385730100),(1441,1585381976390205528),(1442,1121529913046376658),(1443,1121529913046393045),(1444,132506990731433),(1445,1099011913835520147),(1446,106115020095641),(1447,76473745650139076886011951),(1448,102816082665614),(1449,9150666051479267909830),(1450,139104932995265),(1451,1121523315305160857),(1452,5050825126159997018707927619543185),(1453,806214706070511642),(1454,4722848400468722704410),(1455,38689795660251534928904209),(1456,12618090910408166268950),(1457,1094477524124123270),(1458,1072111691360620170398830813226),(1459,1139547609419415733),(1460,138548129792081),(1461,139104530170037),(1462,139104530301109),(1463,819746951604134034),(1464,1121523865061171369),(1465,76473745654662473696542925),(1466,1135041812513890484),(1467,37783396502006285545832488),(1468,76473708517960702663803033),(1469,12765561280206010277917),(1470,1067481767030939814),(1471,8375664078813198925959),(1472,7342380652671608815630),(1473,1058448728716075162),(1474,563016479981961241),(1475,1179729),(1476,1094503917571096746),(1477,4722911454162376327200),(1478,11745214507),(1479,1558304301117038618),(1480,1116992769119141913),(1482,9187041549242675462176),(1483,106115288719532),(1484,1747432393037717551),(1485,139104395829393),(1486,34712091304458121553562306083374515965369677914159),(1487,1058448728246075526),(1488,133605831155925),(1489,96218408689799),(1490,8670956099179688108171),(1491,129205167055002),(1492,1094503917571219669),(1493,119860794843274),(1494,1044962122311000233),(1495,1585388573459939360),(1496,1058470171877130378),(1497,133603213394067),(1498,8117409653533988520083),(1499,990879889489027212),(1500,1049465169229701263),(1501,8892384613396641079462),(1502,1121529913046163637),(1503,7708187197865530127494981037555792),(1504,896342341883292443312474710090),(1505,127005338452137),(1506,12550750355),(1507,10469253137),(1508,9150670557824788324519),(1509,8966135548799832473746),(1510,132506721820843),(1511,8523413684433464967302),(1512,69823804979450584575099014),(1513,1139544860774793372),(1514,576487143736950822),(1515,11437499272096421175334),(1516,94902890714777104454901799),(1517,127008760782983),(1518,16174096465),(1519,11585118260682304167978),(1520,139102986543277),(1521,8597079050343285055622),(1522,1139547611231772898),(1523,139104597270739),(1524,1139544861915381928),(1525,129207784546474),(1526,1085496717980573866),(1527,1080992010922033184),(1528,9664061455),(1530,1504258906229702670),(1531,576486593645559822),(1532,10469515297),(1533,12886179873),(1534,96218408681606),(1536,1135039056150757441),(1537,12550791338),(1538,12550791341),(1539,102816418226344),(1540,15435751495),(1541,1139547061408858292),(1542,842272098110234792),(1543,824256600088977543),(1544,76171477315281164759933111),(1545,1116998273120755879),(1546,1040455773099180166),(1547,1094503917638443174),(1548,75264635363083714307678358),(1549,101716571013289),(1550,127008760971335),(1551,995415378779332754),(1552,1139547061341700269),(1553,1139539913509134509),(1554,1139539913509036205),(1555,102816753819818),(1556,1117012564556595289),(1557,4464621029224211488785),(1558,833266548525547670),(1559,594282553597862061690189906060),(1560,139104396075240),(1561,37783396502000237560561704),(1562,1504261105521393734),(1563,1094498966211616915),(1564,1585337443484434449),(1565,8929066406522781909138),(1566,138553096110173),(1567,1139544862251368620),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,1058448729185837225),(1571,136902151053472),(1572,128651249983597),(1573,76171219011303095642980518),(1574,10470006877),(1575,127008761045127),(1576,96218610016391),(1577,842272098110029969),(1578,788210208870621318),(1579,96217066512527),(1580,15906709713),(1581,11745288327),(1582,96217670500491),(1583,130304208887976),(1584,139104060121269),(1585,101167352111270),(1586,139104395796653),(1587,1139525618113028267),(1588,1085496717980590253),(1589,9150666051479267508390),(1590,1053944579802652841),(1591,35737886392352),(1593,134705611301043),(1594,65289410570967669760229521),(1595,139104395862189),(1596,139104932954293),(1597,136905372598441),(1598,16711688361),(1600,111233498888057286883606542),(1601,7674624751417691349134),(1602,15704219723),(1603,824254950284607626),(1604,9187523484988258820246),(1605,9298240006267967209642),(1606,15772115119),(1607,981870491076845706),(1608,129204361732262),(1609,1049431082355728518),(1610,102816283811987),(1611,1053945129088696492),(1612,968375087236792473),(1613,1085496718383669419),(1614,139104395952301),(1615,9335169527061702672557),(1616,130304678707373),(1617,842273747646120104),(1618,981896331747737756),(1619,113643749955257346237980728),(1620,6789226074074460078218),(1621,8670811983992216232071),(1622,1094477526137757831),(1624,96217402065034),(1625,120409073868828),(1626,8634121186418619629703),(1627,626472622319213125292392915116),(1628,5111783779548679231942298262708362),(1629,9298262511619103187123),(1630,118209782145048),(1631,968375087236792467),(1632,601692661014597148005957599258),(1633,986391134476779675),(1634,8892267462627630481468),(1635,16309346410),(1636,15503081578),(1637,9298280542513306992820),(1638,616567892008974100318041473176),(1639,824254950418882710),(1640,102816082665619),(1641,75264524642109965081100456),(1642,1139547611231748280),(1643,1085484072456224913),(1644,16711688364),(1645,11744403495),(1647,66526628151328),(1648,66498447125093785481150608),(1649,66526359715872),(1650,8633913992245572591751),(1651,85768014356507),(1652,9335174030110097891501),(1653,4722830383871055749162),(1654,9150620988537844391975),(1655,28455182449),(1656,76473598089726430331855014),(1657,1135039063398908045),(1658,1139540460647669941),(1659,1099011913835569335),(1660,1067480117562171565),(1661,96218609991815),(1662,222659493994568),(1663,297140974715081595626671513649),(1664,576529479364337712),(1665,224308761436232),(1666,1058470171944239243),(1667,6863017558368784269427),(1668,15053088161831360036940),(1669,74962256293718159898493070),(1670,842259452384067718),(1671,34457559077345613054541851),(1672,102816283861139),(1673,8966176092743229816966),(1674,1094495120135913672),(1675,1121523314097201318),(1676,129204361478283),(1677,1040455773099180175),(1678,76171514199766513991082155),(1679,1085496717511073962),(1680,954875281457422473),(1681,8966135553199758000274),(1682,70374918455313),(1683,64683287310063135778668561),(1684,12953297049),(1685,70730683680983610035609766),(1686,4612104892778641981480),(1687,576529477149130781),(1688,1121529912375124149),(1689,132506722050247),(1690,9187573055923462283409),(1691,12953493683),(1692,1139543212648358057),(1693,139104396083357),(1694,139104395567261),(1695,97025631653098168382783520),(1696,16174882953),(1697,1121523864255791257),(1698,9335174030111305703577),(1699,139104933011676),(1700,4722884429816101527578),(1702,139102986379445),(1703,9335137971074227364009),(1704,4464621029224211546137),(1705,576510785451458589),(1706,1062978718233125037),(1707,16980517100),(1708,1067481767030939687),(1709,824242854582894726),(1710,1139547611231355037),(1711,1612380482799722566),(1712,7627107077052457967525339045756980),(1713,132506654941329),(1714,1121523314298642585),(1715,576519582752784426),(1716,132506990354601),(1717,119860459298959),(1718,73146875104243433854066857),(1719,65288746582760457151651976),(1723,9298140883638878339104),(1725,623997044324473747073897259187),(1726,100617059377294),(1727,43526052435607306474283040),(1728,995398333932773533),(1729,1058458625931321514),(1730,96218408697990),(1732,130304678666394),(1733,11141234734),(1734,3288653839),(1736,9298262516566905512115),(1737,75260355200494071089201181),(1738,3793266213131468612369791883124823),(1739,9298280541960329855145),(1742,1121530462130839705),(1743,9187537015030876299417),(1744,1139547609419391129),(1746,1058458625931436205),(1748,563016479243763741),(1751,1121530462130831532),(1752,9335174031209408135340),(1753,616567287619959356785370521650),(1755,824256599887650966),(1758,9335151509912937783469),(1759,131949985988640),(1760,38689869460746877603864623),(1761,2821383228233749708583236301592861107084853277),(1762,1139540462795186354),(1763,131955959005216),(1764,101162116915287),(1765,9335174027912148623513),(1766,1080943083996774432),(1767,1080943083996807200),(1769,9335174019114981859481),(1770,1139547609620717721),(1772,9335169514413695025309),(1774,76469280966050660724629536),(1776,1139481082321371168),(1777,9334629028575696060448),(1778,132505111437481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136626c80e302e1 0x4c25c9c0e10251 0x35941ce89f30582 0x18ac31485fd06c2) (w 0x2f825f9c2f3159e 0x2c0c5964bff89c6 0x2b3c6d0862b0c52 0x79436e4b0385e6)) (q (w 0x1c22596c62b118a 0x2cb40d2470981c2 0xa440f28cd498e3 0x5c408c82c5058e) (w 0x6944e8800900e2 0x1c627182f318e2 0x69416381e30251 0x1c603880dd01f2))) (q (q (w 0x2ffc5f98d5d0db9 0x46617981a3033e 0xb1c0d2801f1725 0x1c25c9c0fd13a2) (w 0x2994384407185e6 0x2c0c5c9889b00e2 0x1c626f82f30232 0x18a459585f30db9)) (q (w 0x68c38184950c56 0x1b341a6411985e6 0x244c11e46cd8cba 0x362465146dd856a) (w 0x34f44d147098b6e 0x268e1778afa9137 0x11aa532c2871b6d 0xfc40f2801f17c6)))) (q (q (q (w 0x326431482c70262 0x2c7257dc2f31112 0x124c57d4b038b26 0x9f464c4afb8202) (w 0x3840964b9385ca 0x31c61428d1097c7 0xc72363c8c90d8d 0x348a14cc3430532)) (q (w 0x12a263fc2c501f2 0x24f620485c9127a 0x28d42a281190e21 0x1d45ac4a3585e6) (w 0xfdc41a4b5980e6 0x30762808c1c995f 0x326266eccbb0c51 0xbcc0eb86291976))) (q (q (w 0x1bc459541d78926 0xbcc44481d7058e 0x32bc47b4b2b8202 0x15e247bc1011346) (w 0x2ffc10485930766 0x7842944caf89da 0x3cc0f94d1183d2 0x2cca0f9c2d1059a)) (q (w 0x20aa691c545159a 0x27842dc4d4b830a 0x2f5428e85330aca 0x1f0c0d783690a36) (w 0x1dc439488650dde 0x34043e38d350f8a 0x12f42be45658f8a 0x14740f78501063a))))) (q (q (q (q (w 0x1f0c0d7836917aa 0x1dc43948565009e 0x1f1c69187c28acb 0x1f142888d011b82) (w 0x4a24f0c7c90f7e 0x32c0d28301007a 0xc74147820901ba 0x133e0a784cf0636)) (q (w 0x27842678d4b0f4d 0x1efc3dc865d0aca 0x278618087108acb 0x1eec3e6856517e1) (w 0x2c941a34d6589de 0x26cc36985e901e6 0x74c16a86491082 0x136c1338281034a))) (q (q (w 0x1f243d3814f0636 0xb5423a8983119a 0x1ee43e68bf10f96 0x359427787bf0f76) (w 0x197404080890116 0x159422d8d7e89b7 0x1efc3dd87b90f9a 0x443db865d09de)) (q (w 0x2e2c0a78bf88acb 0x1eec3dc87cb063a 0x1a9c11c81ef09de 0x136c2b2865d0c92) (w 0x7ca26dc0110f6e 0x99c15d82b501ea 0x1aec5ea81ef0632 0x1a140a141f38c92)))) (q (q (q (w 0x50e05f80018002 0x352c3a9870d134e 0xe9c263865d10ca 0x370a342c1f90acb) (w 0x351c3238185051e 0x53c25981510f4e 0x35140d24b258cba 0x17c458e8dbd187e)) (q (w 0x1460a4d459baa 0xc6c6a28511051e 0x1f043df8dd5164a 0x35160d787c3034e) (w 0x1f2c6ec8bf91715 0x1efc32e81f31a8a 0x1b320f9c7c50f82 0x11d416a87a7030a))) (q (q (w 0x4a2366c7cb1bb2 0x19dc14780c50196 0x2a940d28301007a 0x3754592831b03e6) (w 0x1efc3e08bf10d9a 0xa3e00880810f6e 0x15fc0778a210c8d 0x1cf42d789ad0a66)) (q (w 0x1a9435083ed1122 0x69411c87c70602 0xc7455281ef01ae 0x7cc3668dd5164a) (w 0x1ee432e87bf0f82 0x31e46e58da083e7 0x1ee414781f28cef 0x1d4a0f9c9c30f6e)))))) (q (q (q (q (q (w 0x15fc26085671426 0xe9c2f88b1d1a8e 0x2b3c6d08dae851f 0x17c458e85930b22) (w 0x1a961b489f68d43 0x7ce26d81f30f75 0x3f4004898d17e1 0x2f5411c81a7058e)) (q (w 0x1a9c6ca831d03de 0x9e46a586490f4e 0x19743df87cd0d8e 0x1f0a26dc2f311fa) (w 0xb2c43988f3182a 0x260c0d38bf10b8e 0x14445ea82390bc6 0x99c14381ef0f92))) (q (q (w 0x13bc0a7831b063a 0x19243b786a70e9a 0x11d446687a70cba 0x1f343df84db0f96) (w 0x244e88ca28d9b 0xc6c18e82850412 0x1b3454a84ef029e 0x1f2c23a88cd0f4e)) (q (w 0x136e26d87bf0f9a 0x178432183d10c89 0x36cc2048acf0b92 0xa1c3e482670f82) (w 0x172617988fd0d8e 0x17245a78ce901ad 0x1974179876f0e9a 0x371427746cd8f7e)))) (q (q (q (w 0x21ce1438c971942 0x99c2608a550c8d 0x2336204893d0952 0xb1c49ec1a717a9) (w 0x4d418e8b7903de 0x1bfc5b080ed119a 0x1dbc3a688650e1a 0xb7c19a892c919b)) (q (w 0x1da44c289bf05b6 0x37643d381851bc6 0x20f438988cd0f82 0x1f2c23a88730f92) (w 0x1b363df865d0d9a 0x17263b7874d0b91 0x29f437888c70011 0x1efc17988fd0b92))) (q (q (w 0x1bc607e8d5a8b93 0x2c2c14382131b6e 0x33d4605487390be 0x22440c284fe918f) (w 0x26b46ec87470f4e 0x1f1c46687c107da 0x1f24463857f0b16 0x17243e5847510e6)) (q (w 0x136c32e87bf0d9a 0x17261658de289b7 0x1eda366cb0b14c9 0x8ea26dc01109b6) (w 0x2f5435386850116 0x8e23a3c65d0c92 0x136c3dd48cd809a 0x23344d341f383e6))))) (q (q (q (q (w 0x1c3435386850aca 0x1d1c4328649035a 0x280226dc3a70cba 0x15963e3858107da) (w 0x13b43e084db0f99 0x319c64144db8f72 0x1f0c5ab8a67034a 0x8e40d7808117e2)) (q (w 0x144457281ef17aa 0x1ee4249828f1b42 0x1dc439986490d4e 0xa3e27687c10f8a) (w 0x1a1626084f3155d 0xa64044808b0001 0x1d4c2558135017e 0x2e2c1a381850d0a))) (q (q (w 0x1a9c14787cb05aa 0x2194324870d0da6 0xe9c3dc87bb0cba 0x136c27687c10f8a) (w 0x7bc57f428f8f8a 0x1ca40d78bd50a32 0x2cd43e344db8ee2 0x15fc26d87c30a8a)) (q (w 0x18a429985e10eda 0x20f439e8aa31112 0x136e24984ed0f9a 0x233615a81af0f85) (w 0xc645728267009e 0xbe418081a50412 0x1aec3dc84db0596 0x244c5ea44db8c92)))) (q (q (q (w 0x244e32486bb0d5a 0x120c27b83a306dd 0x14142f189830b8a 0x13c39186e10f92) (w 0x6bc0d487c31326 0x2e2c1a38913035a 0x1d3426d87cb05aa 0x19243b786ef0da6)) (q (w 0x1ee4225865d10ca 0x13b43e087cd0ac6 0x1f0c0f78cea8353 0x1a8433b833b15ca) (w 0xaba19dc7b90926 0xe8c25442af87d2 0x2dc000436f8956 0xa6413380891366))) (q (q (w 0xabc1b781350636 0xd1c3e1804f0f92 0x61434281ad035e 0x1c3444886d30d4e) (w 0x21943248b8b1226 0x1f2c16a87bb0cba 0x1ee414781a90676 0x13b43e087bb0cba)) (q (w 0x22c0ec891a816f 0x185c19983370112 0x178c4e4834d0532 0x1f241658135017e) (w 0x25ac16384ab0f96 0x1b4c35387551656 0x20f43e381a70e1a 0x1d1c3a988650c92))))))) (q (q (q (q (q (q (w 0x4043dd865d1a02 0x13b455187c1074e 0x1f5c64c41a98f9a 0xbcc0eb8629025a) (w 0x6920d6c1010926 0x1f5c0f18bf317fe 0x4b464c8131058e 0x124c1798da10c52)) (q (w 0x7bc49e41d78202 0x6920ecc85f12d6 0x23cc64f87c3137a 0x26b42b382790f8e) (w 0x1444463857f14aa 0x1dc439e873303b2 0x75c3e2865d107a 0x1eec3e283a70352))) (q (q (w 0x6a608084ed0f82 0x171c0d285010d9d 0xb1c133827905de 0x4d41b741d98592) (w 0x8ec0f7808b063a 0x15fc0ec81a717aa 0x1c34353874d0906 0x19243b787a30eda)) (q (w 0x6b448f87cb10ca 0x40432e8aa30f9a 0x13b43e088730f92 0x78e39e89ac83b3) (w 0x15fc2c5883d0f8e 0x21cc0ec81d7118e 0x7cc3dd80b70352 0x2de00887b70cba)))) (q (q (q (w 0x16e42da849513b1 0x146c0d285330e06 0x14340d78369177a 0x1f0a0d4cd350f86) (w 0x1f242888dc119a6 0x9543e387450352 0x1dc439482530ef6 0x6a63dc865d0f8a)) (q (w 0x68c26e8c4d09f1 0x16e448684ef07c6 0xb5423a861b0a66 0x22443aa81a90f96) (w 0x19743e68865107a 0x94c3bd82550f8e 0x13e20d4c7b90f7e 0x1d54342861b17ba))) (q (q (w 0x219441e8de31122 0x1f2c16a847503af 0x1f1c32e81a9162a 0x6a63dc87bf04aa) (w 0x2ef452b89e10349 0x147428d85010a66 0x13c3e181af06d2 0x31340c28d9283b3)) (q (w 0x1ca40ec84cf0f4e 0x1f343dc865d0ee2 0x7ce1808aee83b3 0xa3e17c85f50c51) (w 0x13ba14cc58d142d 0x1efc00887b703b2 0x16e46818b4283b3 0x19ac3e185330a72))))) (q (q (q (q (w 0x1d542f4804f0c36 0x20f442087c91122 0x92c32e898310ca 0x1f3412a87c7049e) (w 0xb5419dc7cb08ea 0x1ee43df81d90f96 0x1f1c129877b0352 0x76600887b704aa)) (q (w 0x2b142c583f90139 0x1dec0d481d906df 0x94c12a87bb0f8e 0x6a600887b7016e) (w 0xf8c2bf89ab1431 0x20f43b085b90b6a 0x6bc23841d98cba 0x16d421c890c8747))) (q (q (w 0x11c626388168873 0x197416a84750c35 0x76626381d8899f 0x2b142c583950139) (w 0x253c31544db9862 0x1254479836909bb 0x328c6bd87030f86 0x1dc43638729050e)) (q (w 0x1efc179874511fa 0xd1419f89fa8a3b 0x1a342da45398cba 0x186c3e4853310be) (w 0x20f43aa85391306 0x197428e87cb08ea 0x1f1c3df824f0496 0x1f34129877b04aa)))) (q (q (q (w 0x250c5438cb88a3b 0x23f431486c71b22 0xcea2e2c2f3159e 0x13bc2e287cb0a72) (w 0x1f3428e88730532 0x1efc3dd87c70ef6 0x93c129824b04aa 0x18a4223812c8a3b)) (q (w 0x17161798acf15c6 0x6a43db851d016d 0x172c0a988e68a3b 0x24243a688f3063a) (w 0x26f4004876f0f86 0x1f2428889d1007a 0x99c14382851946 0x162c4634677992e))) (q (q (w 0x2c542ee867710e6 0x1efc3dd87c70ef6 0x6a428e825304aa 0x2dc00887b70cba) (w 0x28646c68abc8353 0x15fc2db83e307ba 0xc7413381ef0ad6 0x1ccc4d381350636)) (q (w 0x1dc4377870d0d76 0xe9c32e88650c92 0x1f343dc87c10f8a 0x367228ec4ed1546) (w 0x163c3b681a50bc2 0x14642808a1d0afe 0x15142a987c3035e 0x19de3b887290a66)))))) (q (q (q (q (q (w 0x13c34885090f85 0x247c2f487c91732 0x19dc3e582d50c2e 0x1dc429987550e52) (w 0xa6441a81d9107a 0x1f34551851d0ac6 0x1dec12a87c70cba 0x1ee427687c104a6)) (q (w 0xf8460e87c28a13 0x8cc11a81af0ada 0x1aec39982b5034e 0x219432487710dde) (w 0x1f1464b83a704ce 0x226c3e582d509b6 0x19743dc8509162a 0x94c3bd82550f8e))) (q (q (w 0x1f22119c4ed0f82 0x185c2f0891f19ee 0x1d4c29987550806 0x19740ec883d0a72) (w 0x1b12284c7cb0f9a 0x1d543e2861710e6 0x20f429c85090a66 0x2a8c0d687cb03b2)) (q (w 0x23dc56185dd0f9a 0x1dec3e082330202 0x6a427687bb0f8e 0x9541258253049e) (w 0x443db865d016e 0x31340c28018816f 0x6a63e6865d0f4e 0x133a0d6c82502e1)))) (q (q (q (w 0x22443aa84f917ba 0x11d432e8865107a 0x146c6e484548467 0x198c32f80f5002a) (w 0x1e240fa82d1059a 0x219437f88b117aa 0x6bc07b87710e52 0x51207ac65d064e)) (q (w 0x35242e580bf0812 0x1a0c3e4850504e2 0x1f14331826f0d22 0x7dc16882cd0f86) (w 0x1e2407a81ef03ea 0x1d8419387b9046e 0x19743b7874d107a 0x5e455884ee81eb))) (q (q (w 0x1cc381835d01c6 0xd2412a818b0f8e 0x192436983270f12 0x38c0bc40f78cba) (w 0x6438180730982 0x94c1a287c70ef6 0x3dc16580f504aa 0xc9c3df865d0436)) (q (w 0x3d200cc15d0f9a 0x3d63dc823703e2 0x14cc2a283a30f85 0x3d412a87c70e22) (w 0x1dc4394815d0f72 0x6447087cd0cba 0x8b40ba40198f7e 0x16d448684c1026a))))) (q (q (q (q (w 0x14cc11981f70626 0xcec26787c70f8a 0x1e24339875504aa 0x1f2c16a8649107a) (w 0x1ee43df865d0032 0x28a200cc7cd064e 0x31343d38185172a 0x19743e683270032)) (q (w 0x20f44a987c68033 0x18ac2fe853315c6 0x2d7207acacf0c52 0x1f243e2813504e2) (w 0x137c6a38ad30d16 0x19746ee84ef0316 0x187c2d940f78f72 0x1f1c63b8b1f0b32))) (q (q (w 0x2ffc07a82cb01ee 0x78a07bcb150cba 0x138c323883d0afe 0x238458a865d01ea) (w 0x3d607b80d70f8e 0x1e9c07bc18515d5 0x3d632e8b1501ea 0x15fc30c87411359)) (q (w 0x137c32286470bc2 0x11d416a865d09de 0xb5432e81d6828b 0x5143e384750f72) (w 0x5163e587bf0f72 0x17844488baf0c89 0xc941a486b30da2 0x11d40a287a7030a)))) (q (q (q (w 0x6407a87cb05aa 0x443db865d0f72 0x28c200cc0b70f7e 0x197407b40f583ee) (w 0x15e46cf862a81ef 0x26b42d7857f0a66 0x516179865d07da 0x15fc3148d9f0af1)) (q (w 0x78e31d863d0bc2 0x163431c8acf14b1 0x2d640ba41f58afe 0x13040fa8579097a) (w 0x1f140a287c703c6 0x2d940c581ef03ee 0xc9c0d482f31536 0x20f43b0873d0c92))) (q (q (w 0x443db80b70f9a 0x1d1456341458cba 0x4640d241e38f8a 0x2bdc2e2887f01fa) (w 0x28d40f181f50532 0x95412987c70ef6 0x6a441e8761028a 0x19743e684ef064e)) (q (w 0x2dc185801905e6 0x11e208cc0110f6e 0x294c4d683f30c5e 0x51623a865d07da) (w 0x13e431e83e50b11 0x13d41b280508353 0x5140d484d119fa 0x67437184ef0946)))))))) (q (q (q (q (q (q (q (w 0x2d940fb81f10cc6 0x2a6c16582db05be 0x1bbc32484750f12 0x1d5439e88651122) (w 0x1f34193883d0ec2 0x2f44e340518cba 0x1f142f481f70e7e 0x14e419d88411306)) (q (w 0x11d4028824b049e 0x19743e687cb064e 0xf8c4a84051855a 0x22444c284f9068a) (w 0x197441e875510ca 0x1edc08c8050817b 0x14600c80b70f7e 0x1e9a038c07109dd))) (q (q (w 0xc2c58a807101ee 0x15ac1ec8ce280e3 0x1f141a081f710da 0x17842bf858b1082) (w 0x137c3e386450c8e 0x11d418584ef1092 0x192435380710f96 0x1e9c32e87710e66)) (q (w 0xcc3e3411981ee 0x1f14277884909be 0xd1c1658b6503ee 0x11d407b87a70232) (w 0x192436980710f96 0x266c30a41198cba 0x191467185e107c6 0x2f40eb84c1068a)))) (q (q (q (w 0x1d5408c82550f8e 0x1f2c23a865d107a 0x1efc00887b700e2 0x660288019016e) (w 0x14640e84c71015 0x2f5a038c0690011 0x220a05ec27117b2 0x4662ea85d701a6)) (q (w 0x5162ea89490bad 0xb5400980bd0e1d 0x110c53084e68027 0x2f6321864714da) (w 0x15fc2c589410f89 0x1f1c3bd8b9b017a 0x2f63e0825504a6 0x103c3e5847d0c29))) (q (q (w 0x140c28a86f5163a 0x2fc3e1866911e6 0x29843a984ab1516 0x191c28085e10982) (w 0x15fc2b681a70c86 0xe9c5ea80890116 0x1f140fb886d1282 0x1a9c432870d0616)) (q (w 0x1ccc41e87550c92 0x34f406b419d8ee2 0x138c58085c683af 0x15fc32186470bc2) (w 0x9c40eb87c7135a 0x2bec3dc86a10f92 0x75e276830b0cba 0x21e20f1c58b1a75))))) (q (q (q (q (w 0x13c01f8605054e 0x190c32387c314c2 0x15fc236818b0a6a 0x26b4424886f0b5e) (w 0x1f2c0f187c707da 0x3dc3d3819d03ae 0x20f439e844b017a 0x1dbc3a687710e66)) (q (w 0x2f632e84ed0f82 0x16fc133850102cd 0x1d4c39f856d0806 0x1dc439981f7074e) (w 0x19dc3dc40f78bc2 0x59e41a84ed15f6 0x1ee402788f711f1 0x1f2c48f80130f92))) (q (q (w 0x7642db83f702ce 0x95412987c70ef6 0x1a9c225830b021a 0x1ca432486730d76) (w 0x1d8431e857f0ee2 0x291c07b87c5107a 0x1f0455187cd064e 0x2d92009c65d09da)) (q (w 0x2a840d487b903e2 0xabc30882d505be 0xb2c14d88c10f96 0x178407b80130f12) (w 0x1f345518327148e 0x22443698761017a 0x1f044328649107a 0x1edc32e801909da)))) (q (q (q (w 0xc62008c0b70022 0x100c25f40139522 0x2de4ee8bea8033 0x2f669184931665) (w 0x1b5a008c0110f79 0x12c432340f7880a 0x6765c787c482cf 0x2c8a0d4c3510021)) (q (w 0x24943df41d7835e 0x78e32c87c683b3 0x440fac8e316aa 0x8de5eb87ba8467) (w 0x1f243e187b9035e 0x302a137c76f0cda 0x327c0d24297852e 0xbd414b826f11f6))) (q (q (w 0x6a416582ff05f6 0x15b214bc7b70022 0x1c1c1d384ab10ae 0x1ed428189c50e62) (w 0xa6c6e081d88537 0xb2c13787c51a52 0x443db82970352 0x14d421c87de83b3)) (q (w 0x1f8c2f186170a66 0x9bc14b81d90fc2 0x440d482cb05fe 0x1f0c3db883d0eaa) (w 0x193c3e641d98f92 0x76614b81d904df 0x1e9c3dd84c913a5 0xe9c5c383dc852f)))))) (q (q (q (q (q (w 0x2fc43b888970f8a 0xb6e17f83508537 0x13b41f786e519c5 0xb7e3e0877b0f96) (w 0x5ec0c9829b05b6 0xa6e3db801106aa 0x201a189c3550021 0xa6a19dc7831a4e)) (q (w 0x2f441042338466 0x8cc32786590382 0x2f614d81d90a22 0x21020ecc8a906a1) (w 0xe9c14b423388ea 0x64c14bc2df0f8a 0x2d541aa817b031e 0x11b4422429b8022))) (q (q (w 0x211c14b82ff118a 0xd540bd818f0326 0x7d400880bd0536 0xe4c64e41f58022) (w 0xa6e1a888a90b32 0x2c740d88dbd187d 0x95c2d641b18be2 0x130443186470afe)) (q (w 0x211c41e8a190e7a 0x178411987fe8727 0x1b743228ced035e 0x19b435384c11176) (w 0x1dbc3248a19108a 0xe8e1108dc48467 0x8ca12bc2570f8d 0x211c5f8839309da)))) (q (q (q (w 0xd8c2e6846a8467 0x23542b083df157e 0x13f4273871306b6 0x191c32184c10bee) (w 0x11ac2608b808727 0x31ac2e785d30c8a 0x8846c4869d0396 0x190a110c4ef0726)) (q (w 0x232c11e43939b7a 0x8bc26081ef09fa 0x95c11d423d8c8e 0x185c40f423b8d4e) (w 0x8ec3a4875b0b52 0xc03d823d0afe 0x15840d381cb06b6 0x173c55f8c6b0a66))) (q (q (w 0x8841d183930bc2 0x49c08d88a90466 0xb2c17f82fb05ea 0x2fc414d88470352) (w 0xd540bd818f0326 0x440fa80bd0f6e 0x8860c9835480f7 0x25740d842338536)) (q (w 0x1ec11988fb05fe 0x1ee05e801103ea 0x4205ec4030ea5 0x63c0c9829705b6) (w 0x9bc008831302f6 0x193c41041b180f6 0x30f440041f58cb2 0xb6c0e0833b09da))))) (q (q (q (q (w 0x4740c9818f02f6 0x6c403d80110626 0x6c6236846a80f7 0x8ce0808a891931) (w 0x4411ec2eb06a1 0x64c1ab407b80f6 0xa6e5e3877a852f 0x1f3214bc2eb052d)) (q (w 0xfb43e34313989a 0xe4e36185b68677 0x28643e084c90f4d 0x2b145368c668747) (w 0xd540c981a507ea 0xf6617a82fb0b16 0x1f2c3e484d51391 0x1e9c19787cd0f4e))) (q (q (w 0x36a43f643f58f9a 0x29c41fa87a90fde 0x29b447c83e315fa 0xbec454858f0b6e) (w 0x8841aa818f02f6 0x1ec0d483d905fe 0x88400843d98022 0xb7c25183a287eb)) (q (w 0x5ec0c788fb108e 0xbfc1ec83f506aa 0x23e216fc0110352 0x2b9465283a39712) (w 0xf660d282090b1e 0x163c25e83a315c9 0xf640d28aa50412 0xd4417f82fb05ea)))) (q (q (q (w 0x1c6c3bd43a39a52 0x441d1807a87b3 0x34a400843a385be 0xd8c42388d687eb) (w 0x64c08d8bf108d6 0x20d41aa85d302f6 0x329461e8da50afa 0xbfc47d84ef112a)) (q (w 0x82418c82f515ca 0x1ffc1b18724880b 0x24c0178803100a 0x64c08d8125023a) (w 0x244428080090afe 0x2e242be857906aa 0x12cc25e815315a6 0x2b945e2840509da))) (q (q (w 0xfd44468aa50412 0x1ec0d482ff05ea 0xe8c16f80110f6e 0x47617d835080f7) (w 0x356a03dc01100f6 0x13f2092c2c5145a 0x8f403d41a991c6 0x17e461f40118022)) (q (w 0x23240aa407b8346 0x6243c842df8636 0xe8e58289f885eb 0x1e9a1fac19106a9) (w 0x1722202c79102fe 0x1e4417687cb090e 0x103e118801106a2 0x1dda21cc4870fd9))))))) (q (q (q (q (q (q (w 0x13f41f7878b090e 0x5ec1aa447989f6 0x103e3de840f099f 0x1dea284c84709fd) (w 0xfd43c6451d87ea 0x128c27f84fb07de 0x208a2b6c8430a73 0x11e22d9c7a5090e)) (q (w 0x131c1fa85bf9086 0x8c4008856d0b66 0x30f44c2456d85da 0x10e43ca45c58946) (w 0x7c439c863c8873 0xe141f683a7085e 0x182452389c70ec2 0xcbc41e8a1913a6))) (q (q (w 0x1e3c2d9843919ce 0x128c61e82310022 0x7c6176856d0b8a 0x13fc21cc3ef0a39) (w 0x13b4614456d9086 0xc4c27d45c584a2 0x7c42e2856d1086 0x7c617682310022)) (q (w 0x5fc0c3851d0f4d 0x8c400881f10f22 0x13ec2638b6882ff 0x13b43c141f189fe) (w 0xd4228ec3ef0f0a 0x131c2d9417f82fe 0x1c2418d456d88f2 0x112c3bc84ef029e)))) (q (q (q (w 0xf8c17685090a3a 0xfd4189450989fe 0x171427d85090a3b 0xbb40bf82310022) (w 0x15b40f8450986a2 0x13ec29c87b483e3 0x2f14649811e8a73 0x3624115822d0d3a)) (q (w 0xf8c2dc85b7034a 0x1ed44d784fd105a 0x128c0f8853907ea 0x5fc11880110a12) (w 0x210c1a882ed05c6 0x5fe5c287ca823f 0x47e2678945023d 0x20b2176c191188d))) (q (q (w 0x142627d84fd07da 0x1dec0c3c1870f21 0x103c08f87bc8a73 0x5d422280e8823f) (w 0x294c3e3440f82de 0x1726011896a8adb 0x7c43c68c291871 0xf3427241f188f2)) (q (w 0x198e03781768c13 0x1ada33bc6db0f81 0x27bc529883d0c5e 0x1f1a317c3ed0a6a) (w 0x13ac3bd4683956a 0x2432275c7c704ae 0xc42342c19f0a92 0x11844b8468b99ce))))) (q (q (q (q (w 0x3e44c044618056 0x1a465f882388d1b 0x1db2350c9c90f95 0xcf408f46b38b02) (w 0x2c41cb80468d6f 0x7ac64943978156 0x1b161168cf28d87 0x19ea367c2310ef9)) (q (w 0x196c499467b8296 0xe8e2a683a28dbb 0x3222370cb5515a9 0x32c64a46e385ce) (w 0x1bd632d88608dcb 0x32ba157c655055d 0xbc459647098cf6 0x1c460cf8d968e1f))) (q (q (w 0x2d7a38dc6551071 0x193c52347258cb2 0x1cfe32e88928e73 0xc72218c64f0861) (w 0x19545df44b7896e 0x1d1e32c8d3e8e83 0x19fa3a4c655137d 0x19643ba467f8c9e)) (q (w 0x1c3e0d0870e8eb7 0x28fa3bac6571715 0x196c347477d8c9a 0x10c60c284308d1f) (w 0xf723c4c6511739 0x14d4392478f87de 0xb8e17183528e4b 0x1daa174c2e906a1)))) (q (q (q (w 0xa14004476b827a 0x1ed60e28c6a8f47 0x35b23ffcd410089 0x132c3b548018342) (w 0x1eec3e287a70f82 0x1a923b5c7cd0f8e 0x2a3412046a58a06 0x1f2c392877a9007)) (q (w 0x26bc4508b8e8e4b 0x32fa40ec13d0992 0x6dc3654839850a 0x215e0468d189093) (w 0x1e52430c2f50f79 0x25aa0c4c7e50312 0x19fa436c28712d2 0x30d2439c4c71502))) (q (q (w 0x21fe43286ef07da 0x1d0e18e82070e85 0x20c641882e10f21 0x4a2441c1510011) (w 0x3412446c0dd031a 0x104c2ec48938422 0x226e0c6816e912b 0x22ee1078285063d)) (q (w 0x2c3a463cd0d17f5 0x111c0bb48cb8512 0x22ee45d800891af 0xd82473c7530f89) (w 0x6dc12048e591ca 0x23f62c7895e91ef 0x4ba488c6330f99 0xe7a1c6c38d0722)))))) (q (q (q (q (q (w 0x3382020c5550082 0x18442f43918336 0x11c623888089227 0x672496c0cf186d) (w 0x231a499c7c11546 0x1392463cbfb0296 0xfc66b493d92ea 0x23448484d90162)) (q (w 0x3da26cc69700d2 0x99c24040f78816 0x20c641887c68903 0x225218fc20d063d) (w 0x22cc0d248958bee 0x252620e85de9287 0x256c163494f8512 0x8ce179823292a3))) (q (q (w 0xc6a4a9c38f06f5 0x1efa4b4c3391966 0x258c2eb495592aa 0x1f7a4b1c62912f2) (w 0x2f5a36ec77f0dba 0x162c50e477f834e 0x260649187d492e3 0x194e329864b1041)) (q (w 0x1ff4325813d01b5 0x1f943f987ab0fee 0x2df42db40db8ff6 0x192c326881e8f57) (w 0x269e47387c0931b 0xc9c13a49ab8806 0x26f633c8608935b 0x1ef43e589ad0f21)))) (q (q (q (w 0x1ef41938a28935b 0x2e3c18687d0937f 0x1ccc38687610ad6 0x19346778865107a) (w 0x2186c3a70b02 0xfbc3c78a450106 0x271e5ad8cc09387 0x27461ad835d09c9)) (q (w 0x13944e9c3cd0eb9 0x2786286897513b3 0x2fda4f7c0270011 0x130466249f7835e) (w 0xabc2c18a5c93f7 0x1cc4448813f0ace 0x271443289c7134e 0x25d44f385010f96))) (q (q (w 0x27ec1e684e5084e 0x1f141d385bd0982 0x1a1e047868693f7 0xc9c4b7844b13f5) (w 0x27ee3e087bd13c2 0x2a3c28583d11279 0x13f41c98714927b 0x26f4193877b07de)) (q (w 0x2e4c0d243938982 0x63408089a311fa 0x1c564b789ad137e 0xf941f48a691681) (w 0x286436988bf085e 0x19244e287390db6 0x69404789cc885f 0x17644bc82890012))))) (q (q (q (q (w 0x215c27284370886 0x26d24d1caed0532 0x26b62dc85b70aa6 0x130438a860d085d) (w 0xe4c19384e90b7a 0xe4e4fd893d12de 0xdb411381d51235 0x140428b83470a32)) (q (w 0x13e450e860f0c22 0x15fc2db83e3079a 0x50409f85e90c7a 0x1b4c45f88910e4e) (w 0x21943b789c70e72 0x13043e58649138a 0x90a217c7c3064e 0x8140d385791ad6))) (q (q (w 0x16dc0d28519079a 0x15fc17c85330a02 0x18a431289790836 0x22fc39385e10c7a) (w 0x268c4e2876f0e72 0x4449e87c30982 0x24f44b78861085e 0xe4c22d832713f6)) (q (w 0x2972121c7c10f7a 0x120c1f28933027e 0x1b6c50c87070852 0x16f426089c5134e) (w 0x140454243938f96 0xe4e26783928853 0x10be4cb89e70c11 0x90c225839313c2)))) (q (q (q (w 0x34a43c843938c9e 0x133c3e586db090e 0x19e2304c24309d2 0x18a417b89ad07ea) (w 0x18244e984e50886 0x90e1c9824309d2 0xe4e00280cb139d 0x6442dd8ab91349)) (q (w 0x18261e983d1079a 0x27b2121c2430f81 0x90c3e647158aa6 0x1f1c18687c48487) (w 0x271a186c2430982 0x16c209ec32f027a 0xfb452986b30c1e 0x2034407880b065f))) (q (q (w 0x2634260830d0c1f 0x90c3e347398486 0x246e19387bc9017 0x1ef24d1c2af16ed) (w 0x18ec3e389a31532 0x22fc32486d30c7a 0x268e4328891138a 0x11f42c2863114bd)) (q (w 0xfb452982af1372 0xcac3fc87f50a6a 0x1cf43aa89a3064e 0x2634432883d1122) (w 0x90c260893d0f96 0x107414646318e72 0x5ec0c883d88e73 0x18c427484c106aa))))))))) (q (q (q (q (q (q (q (q (w 0x24f418643d98f96 0x178448d863a861b 0x271445f89d112ca 0xf6412184c1061a) (w 0x161c1b18ae6861b 0x1cbc4808c350ace 0xfb43b0876711aa 0xf661d387d10b02)) (q (w 0x3262318c0cb0e41 0x19443fc463b85e6 0x90c18687218c9a 0x189428f85d4861b) (w 0x268e64284a68ecf 0x1ce24d2cc490f8d 0x18a42ea85d705ee 0x1adc3dc4739945e))) (q (q (w 0x22c63e182571162 0xd54260817b1431 0xc3412187c707da 0x90c326880a8487) (w 0x208a121c7cd0f82 0x21844c2430d8ca6 0x202e1d387048ca7 0x15b4134c82504d1)) (q (w 0x90e121846d0982 0x67205ec0bd1429 0x26fe3e089b599ce 0x26d24e3c9c50e0e) (w 0x239a4dac9c50e0e 0x1c1c0ce48e78806 0x236c26089b493f7 0x173c67c8642936b)))) (q (q (q (w 0x7143da81a50592 0x445c98101199e 0x1f1c5538a608f6b 0x90c50c83e307da) (w 0x284e26088db136a 0x1754530863f14d9 0xfb44d387c70806 0x1304509850d1432)) (q (w 0x26d64da88db0486 0x24034808d0155 0x11ac07d8a1381fe 0x5ec1b889a70806) (w 0x218401f801117f6 0x4aa50bc45b11b6 0x3612510c0dd01f6 0x4c42358c1306e6))) (q (q (w 0x177c5108bcb0202 0x285c28689a70806 0x21845308011007e 0x236c18582430982) (w 0x26d45fd845b02f6 0x162c53649b58f82 0xf4453a84e6942f 0x2ce2516ca8f0a16)) (q (w 0x2742db4a2f86b6 0x28d6517809d8b16 0x28fe12184c10d06 0x285c3414a4591b6) (w 0x13841b084c111b6 0x90c4da8a4509c6 0x23c0d3802e948b 0x2428c8a9706e6))))) (q (q (q (q (w 0x28742bc85010422 0x21e40a24a47807e 0x142c3da863f0232 0x215c1d94a55951e) (w 0x1c9c4dc857f148e 0x20f43b785350e7a 0x29543e187cb0f8e 0x4401f8a21142e)) (q (w 0x138c270836110c2 0x5ec46d845b17f6 0x90c18589b5148a 0x143453a8bd2936b) (w 0x196432e87f8948b 0x1194318888a948f 0x222e21b8bd28c63 0x222c3b3c76708d5))) (q (q (w 0xc2c46286310be2 0x26e2445c5f1148a 0x2184337c6f50cde 0x1edc523811f0f8e) (w 0x221432182410afe 0xaf414f81a505e6 0x152c28685d70232 0xc2c4458a610aa2)) (q (w 0x14cc46282cb12f2 0x90c4da85f10c4a 0x25942c58b1c8233 0x1bd62f88a2f145a) (w 0x36844308a470d05 0x29842a88b031b62 0x17c431281190dea 0x46612184c1136a)))) (q (q (q (w 0x1bd626088e3138d 0x1bd2445c3930bbd 0x1bd65178243013a 0x28fa4dac8fb138d) (w 0x13044da88fb099e 0x268a37ac1190dea 0x17643898403113e 0x63c2fc8d3708f2)) (q (w 0x353c0d2817b0322 0x13041a88d3d06aa 0xc2c12181190dea 0x2d2431f85d888f3) (w 0xa408381cb0196 0x151c1b8846b0a5e 0x29ac23549a38022 0x2f2c2ef863f0196))) (q (q (w 0x29844d1850d0baa 0x90c260847911ce 0x1f04471830b0dea 0x23ec267850888f3) (w 0x20f43898d2911cf 0x1bd4260847911f6 0x210c47344798232 0x23ec4d1c4c111cf)) (q (w 0x298450b89b59a52 0x23ec47349c78486 0x1bd44e3847891cf 0x34f40d244798232) (w 0x1bd423c8945166e 0x298223cc2430232 0x26d437a49c7942e 0x11aa23cc4790232)))))) (q (q (q (q (q (w 0x147c1b084370c62 0x2c7428683d10a96 0x1ce417b81a5165e 0x17c4462862512f2) (w 0x90c185811908f2 0x11b45fd89848233 0x11e6260811911b6 0x11b426088350ca5)) (q (w 0x46412188db09c6 0x6143d8447988f2 0x18c64c28a530ff2 0x2612329c8690ff1) (w 0x238c23684c1099e 0x12a223cc4790232 0x19cc673868b1476 0x1a2e389889f0e3e))) (q (q (w 0x90c2f8843d17a5 0x90c530811908f2 0x46608c8479091e 0x236441186570ff9) (w 0x1e440be87a68487 0x17845e0417d8f7a 0x271435987530e62 0x4643dd4479874e)) (q (w 0xc364c6830c8d67 0x1f343e284790f8d 0x1bd6489815488f3 0x274421e89970941) (w 0x1ec61408c0c8e73 0x21a60b58d81063a 0x26f42dc85490f76 0x26365498b6291b3)))) (q (q (q (w 0x2e3c02680850285 0x235444f83dd094e 0xe9c1f784fd0e26 0xc6a4dac7c50ef6) (w 0x26d23d8c31d0f62 0x13a44b7815d0982 0x11f46874a3b8232 0x24ce3e589a71266)) (q (w 0x263251fc1c71745 0x291651f898d913a 0x28ee27486b31476 0x1acc51d8a4508b5) (w 0x291e3e08a3b89d2 0x24ca52ac96f1369 0xfa44c289c50e0e 0x282a499ca1907ca))) (q (q (w 0xe9c3a983e10806 0x16f422589329417 0x25aa52bc4c112de 0x343252cc1c9020a) (w 0x297e42f8a4100c2 0x124c27283cd0e71 0x295c217c42f087a 0x295e00888608e73)) (q (w 0x1ce64f08a470e72 0xd52523c3cd0b6d 0x25d428683f511b2 0x236608c89d309ca) (w 0x297428085830acd 0x274c272842712ea 0x1c4c5c782af017e 0x271441e87070e62))))) (q (q (q (q (w 0x16f4260844b1316 0x1fbc32587e9074e 0xabe08c87ed0232 0x160e64b82810349) (w 0xd440b58a411209 0x1a14008858306aa 0x236415789e10b07 0x26d2157c4e90e72)) (q (w 0x130413788d98a72 0x1394304895d02ba 0x464217850d12ea 0xabe39c84e9055e) (w 0x1a142c1886906a9 0x46415787e713c2 0x34922c1c4e90e72 0x193c3048785030e))) (q (q (w 0x10bc286897509ca 0xabc408858312ba 0x61e27484c10e72 0x202c31b89731865) (w 0x227c48087330ec2 0x19d425383370e16 0x161a157c581074e 0x224439e87610e82)) (q (w 0xfb42c087350e5e 0xcdc214880a866f 0x1fac3f682af0806 0x13043f487ef0fca) (w 0x2952157c2430a26 0x5741578a4508b6 0x218449942af8982 0x112c00882430b7a)))) (q (q (q (w 0x10a6232896a8487 0x61c15784c10485 0x255a121c11909d2 0x224439e89af0686) (w 0xabe1f687350e5e 0x345a217c45b1369 0x71c29844a78376 0xabc330458386ee)) (q (w 0x1edc405825507da 0x1fa43f787e50fd6 0x2064515879e855f 0x182651887f70fba) (w 0x1c7c38986d30e5e 0x103c0f7817b09f6 0x25bc004814b063a 0x1a3a330c46d0a02))) (q (q (w 0x2b42174675934a 0x574260816b085f 0x18a40d183028e17 0x1c2c18d473592f2) (w 0x15c33087668e17 0x41c14085d30b9e 0x2ecc18d831d0012 0x10ba330ca5f113a)) (q (w 0x13946c083cd07a6 0xc0c31484430b9e 0x8c014852f0a9a 0x57458c846b003a) (w 0xabc52c837712de 0x130400881190a02 0x173439a8c96885f 0x2964008842f0ba6))))))) (q (q (q (q (q (q (w 0x130408c8501055e 0xc740f78608885f 0x227c397819d026a 0x13ec38f87130da6) (w 0x2964217846d10c2 0x25bc00887b70cc2 0x90c51d8501055e 0x130408c818709d2)) (q (w 0x1a3c0088188855f 0x1f943f587b70b02 0x1d6a0c4c7e90fde 0x19ec0d2442f84aa) (w 0x198644e8b628c13 0x7c23585d10e15 0x2f6c29889630052 0x6244b7837714b2))) (q (q (w 0xe8c30486610982 0x2ef41e983cd0022 0x15b20c4c4c10312 0x13940c484c108da) (w 0x90c51d82af12ea 0x1f040c384e90232 0x2402581fa8313 0x160c391841d0d3e)) (q (w 0x141c10f8975142a 0xcdc382856b0a02 0x1fb41d3858107b2 0x13043f487ef0fd6) (w 0x7ee11885130b7a 0x71c2978a1f0ac1 0x7ee0fd898d06ee 0xd54121c19111b1)))) (q (q (q (w 0x7ec186815d0022 0x130408c818713a2 0x20420fdc4e90312 0x130418681fb0c1e) (w 0x130412141fb830e 0x25740fa835502ba 0x6240fd87c10487 0x6260c384e90232)) (q (w 0x100c18684c1134d 0x6242868975142a 0x30043fe4189830e 0x13040c384790e42) (w 0xabe0b5835483f7 0x13a408c824303f5 0x61e3e08189030e 0x6261e883c7119d))) (q (q (w 0x7ee3598c8d030d 0x2332121c2d51231 0x2792186c76f0cda 0x264418687931722) (w 0x1f544c0894a861b 0x1dbc336830d0fea 0x110c2ec8267061b 0x444e984e5086e)) (q (w 0x7040fd84c10f6e 0x16da19bc187127a 0x64418e89bd0ade 0x13944ba835502d6) (w 0x1acc274833713a6 0xea413b4337830e 0x12a4255800b0182 0xccc18d8135113a))))) (q (q (q (q (w 0xd22005c2670b7a 0x1ef44c8800b10c2 0xc3438386c90f9a 0x440e089c5107a) (w 0x13a408c84c10f6e 0x61c49e81fb0d66 0x3066c083548017 0xcdc00580111345)) (q (w 0x33da005c1c103f6 0x142213bc4370886 0x116c5f8823b0e3e 0x25ac0d380250162) (w 0x1edc4e9846510da 0x13a426080111b02 0x13941e983cd0382 0x24f413b89f119ee))) (q (q (w 0x1b1a11dc287030e 0x107411d8b0b172e 0xa1c13b89f119ee 0x1acc0fd893d0016) (w 0xbd4341400b830e 0x294443d41fb8f7a 0x25e41458869034a 0x11142218b190bb2)) (q (w 0x6242728ac9086e 0x25e4666423b841e 0xcde21b84431632 0x20943ae43a993b2) (w 0x8ec00883a91592 0x61c00587bb09d2 0x110c4b2423b8232 0xea64e884e51592)))) (q (q (q (w 0xea40c4801103f5 0x13044b787bb0476 0x61c49e800b0232 0x8ee1578aa483f7) (w 0x10dc2218b191b5d 0x8ec13489d309ca 0x6946c08c468477 0x11b44b285f518e6)) (q (w 0xf1c2ba8da50ada 0x1acc11d83a907a2 0x2c27484c103f6 0x7ee0c3893d13a2) (w 0x2bcc6568839173d 0xf441e385791b4a 0x2c359827709ca 0x2e3e081fb030e))) (q (q (w 0x8d400b804d0ccd 0x282c5188b8f066a 0x3b405d83490d5a 0x1aec44b87330e0e) (w 0x27143ba89b30da6 0xb543a986490ee2 0x10f428082670f8a 0x274c2738975112a)) (q (w 0x1ef43e587a70982 0x2c5fd88db0232 0x1363658870802f 0x30a4235801106ee) (w 0xadc27d81a701da 0x1b440ac88910d5a 0x99c40782d50d92 0x20bc29f8d608177)))))) (q (q (q (q (q (w 0x13f438d87170906 0x1cb43a883e30bda 0x74c2a4866b0b72 0xcd41988b1f034a) (w 0x10f414080bb0692 0x109c21b8443112a 0x1fcc16a89d309ce 0x2fec00b87af101e)) (q (w 0x18b42de84c10b4a 0x144c46d86b30016 0x236c5fd8682802f 0x1ee426080170177) (w 0xf3451788e4802f 0x5c2868a7509ce 0x5e26080bb0016 0x1cfa05dca2d0015))) (q (q (w 0x28d4005418785aa 0x8d639f87c683f7 0x32343db80111246 0x1acc0fd87b90982) (w 0x5e3de8bfb002e 0x1f1a0fdc8430a11 0x25340094187830e 0x153c03d81a50402)) (q (w 0x71c2c18cb50a8e 0x23643c24013931a 0x264451b82531ac6 0x1edc0088991046a) (w 0x8d646d815d0026 0x6942aa8b270b71 0x143453b84c11842 0x3fc4d5846a8477)))) (q (q (q (w 0x8ec1b981fb0922 0x46411a898d11b6 0x1acc00b800b14c2 0x1204186423b8982) (w 0x1f143e088db0ea6 0x8ec3db80110a1a 0x298408c84c1046a 0x46600580170d66)) (q (w 0x2d4453b8cfb0349 0x2634009808f0a1a 0x4c00882f48027 0x1acc530811908b6) (w 0x1f2a009c00b002e 0x1cfc3ef4119830e 0xbd44c88a170232 0x4c64687b70022))) (q (q (w 0x5c3598a610982 0x7ea009c7bd0016 0x174416f401791f6 0x5943e24119883a) (w 0x6a20c3c3db02cb 0xd8c0c388d50e26 0x7842dc852f07c6 0x225414081a50a92)) (q (w 0x13040bd89d309ce 0x239c1aa8351120a 0x2c35980130982 0x5ec4728016830f) (w 0x29d42738355079a 0x4c26081870a1a 0x22a200bca2f0016 0x5c0088351180a))))) (q (q (q (q (w 0x286200bc6b30026 0x15542dc83e311c6 0x36041408351060e 0x2984260835502f6) (w 0x2c3598013002e 0x5ec0c885be830f 0x13040c388fb06aa 0x5c6948013002e)) (q (w 0x1b944e740178026 0xb7c250869d083a 0x2ba0c3c8950636 0x16c1e881a987f6) (w 0x32940aa80550af2 0x190a11aca2f063a 0x15d211dc5cf0ade 0x29d427383c707a2))) (q (q (w 0xd440f3823485eb 0x173c11d819517d2 0x61c140828b06aa 0x323400882f5145e) (w 0x4c51780bb013a 0x27600b800b0d66 0x2ee53b856f18c1 0x11941cf81e5005d)) (q (w 0x287431f85d508b2 0xc741ff80930476 0xdcc01d816b0322 0xa0443881a506aa) (w 0x271c53084e30182 0x2743848c8d152a 0x2c3598013002e 0x2f4c21e83368027)))) (q (q (q (w 0x25e460340178be2 0x5c2498da10022 0x2c00985f10d66 0x1d9c34e8106802f) (w 0x28bc5e98965086e 0xbfc62f831d178a 0x2b24462897905ee 0x5c5aa864307a2)) (q (w 0x2c00985f10d66 0x258c6018010802f 0x152c2a88af10a1a 0x2762f88ac90c4a) (w 0x164c2b78c270349 0x35744bb809d17ca 0x27653085f109c6 0xbdc62f82af0639))) (q (q (w 0x29846ae8977013a 0x4c2f88017163a 0x2902009c00b0d66 0x290200bc94f0dea) (w 0x2964004809d9226 0x8d61438a3c830f 0x2d8c11a810302a9 0x29643da8cf5013a)) (q (w 0x8d613b84e707a2 0x274c11a850d002d 0x1acc13b800b09ce 0x444ad40178026) (w 0x2744eb8cad042e 0xa1c00b8a5f10be 0x21b200bc0130d66 0x6944be896b037a)))))))) (q (q (q (q (q (q (w 0x6242bc8cf50426 0x28b427383d1078e 0x2c0098b0b04ee 0x6f405d8308813b) (w 0x414656896b0d9a 0x1acc04e8a5f10be 0x5e009800b002e 0x143429284a108d5)) (q (w 0x40c4a78ae905d6 0x28bc16f81191072 0x30413b828717a6 0x1acc143800b002e) (w 0xb8c17440bb8026 0x2ec585809d1b02 0x4c00b86b3050e 0x33dc20e8186802f))) (q (q (w 0x10d4162409d8be2 0x14345858af3118a 0x4e41438cf7013a 0x4c00b86b30be2) (w 0x3b40d8400b8016 0xb22009c9b31082 0x9143db40178d7a 0x2dc2043c081010e)) (q (w 0x1bfc22a409d8aa6 0x3064aa87b88177 0x392081c5f50349 0x39622485db018a) (w 0x74208cc5f312f1 0x7445fe4139804a 0x6260408bf4830f 0x2ee412241b187c6)))) (q (q (q (w 0xbdc57242358482 0x80466c423b86a2 0x121436f423b8476 0xa9c181427788fe) (w 0xb9c2d58628855f 0x3054102851085c7 0x32fa17aca3f0482 0x1544594427b84f6)) (q (w 0x13f2186c62b0c52 0x5da198c3e5098a 0x1d1c1a64335845a 0x10ac05f86d6866f) (w 0xea62c78388869b 0xf1e32a8475140d 0x2d21e9c8250265 0x3172215c12b104a))) (q (q (w 0x83c1224435800e 0xa8409080e88893 0x15c0bb81750882 0x52c003831d0636) (w 0x120632b8aae88f3 0x12aa242c3cb0765 0x12dc2bc44a99142 0x139e37483dc896f)) (q (w 0xb12274c2f10589 0x544277450785ca 0xadc338845482a3 0x14fe297826706c6) (w 0x1f2a2a7cacf03e5 0x2f34122456181ae 0x15b619286c08ad7 0x26022d5cc2715c9))))) (q (q (q (q (w 0x2be428845bf9322 0x176e2a988dd13f2 0x17b62ba83c51439 0x318a307ca370f79) (w 0x199e1788661836e 0x1dc451b89010c25 0x4f6265813c8c27 0x31ac68d871d0a51)) (q (w 0x19c637f84568997 0x19ee04780350165 0x13ea347c9670ee1 0xbec4cc46b3898e) (w 0x1b06011812a8d7b 0x16e20d6c0a10359 0xfdc05a46c78a92 0x3740b843f780ea))) (q (q (w 0x1b4644c89848d9b 0x1f1c3e0881d0f89 0xde2374c7a70f76 0x4424d4379804e) (w 0x1bd656689f88937 0xabe31282af0c55 0x1604326883d13a9 0x1c161f6877c8c9b)) (q (w 0x4e612281390481 0x1c260d788670569 0xccc05cc0b90cc9 0x1aec1a482b50572) (w 0x192412f825b0da6 0xa5405c4665946e 0x1aec1a482b50572 0x192412f825b0da6)))) (q (q (q (w 0x14d42d840b9946e 0x68c2ff8c3e84b7 0x1c2e6308c0a852b 0x91c295838b06f1) (w 0xde62a481bb0d8e 0x82390c2d91081 0x1d92396c54116ea 0x318461389150b16)) (q (w 0x1a3e1d3868e8e6b 0x108239cc4010b71 0x108621b84b501a2 0x1b7a25ac4c71431) (w 0x26723a0c46f08e6 0x193c69747478eaa 0x1d9605d88648ebb 0xc9c3b1476786d2))) (q (q (w 0x1ebe2f1876c8ec7 0x21023dac50b1761 0x11b426e47d588f6 0x140c3b787670e4e) (w 0x22644e244dd86d2 0x183e44c860e8fbb 0x8e23efc27113c5 0x17aa11cc6a704ae)) (q (w 0xc9c3b186390866 0x31d22f5c83d0ec2 0xdc05a47e9831a 0x29e06780a6806f) (w 0x4a4096839b12b1 0x4bc051812c8fef 0x202e0a3816e8147 0x337240cc1930169)))))) (q (q (q (q (w 0x332c2ae835d0732 0x126a40ec279050e 0xe9c6b3449b88be 0x18c644c8630904b) (w 0x13ba41cc39903d9 0x8e432448678966 0x1d2c1e1423997e2 0x21a63e483c38fba)) (q (w 0x2286611889f86a2 0x143c2f08839034a 0xe6429786271996 0x74160828704ce) (w 0x9e43d182bf0056 0x69428788a09073 0x178465d85570a96 0x99c41c86290c56))) (q (q (w 0x9e41ae82bf050e 0x1f0c26e87c49073 0x137644c87c90f7e 0x17b2348c6cf0d21) (w 0xd5c43048a19206 0x2aec44c435782f6 0x3b43c884770ece 0x4143e187bf01fa)) (q (w 0x29840aa48cd8f46 0x233e5698aa5116e 0xd2e1a586b50cfd 0x171c2f08dc70c51) (w 0x7d43b7874d0f92 0x14440d28545119e 0x14c4297854d0a02 0x99c41c8357119a)))) (q (q (w 0xafc13c8285050e 0x1e8c01580fd0582 0x1f1c2c387cc8057 0x117c3df467f8f8a) (w 0x17940d586290816 0x171c2e585190bc2 0x86c3e48bed11e6 0x1f743b8874b0e52)) (q (w 0xd4412088990f6e 0x143c3e181a5040e 0x1cb43e685330aa6 0xb0413c82671996) (w 0xa1c15f802b0096 0x97 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,133605495619799),(8,1425561),(9,4361238059448159983270460796624946),(11,7932924208295196278922),(12,990912328102002771),(16,1121528813870317752),(21,9187320822455002652810),(25,139104396075228),(27,7674606730970861240455),(32,4888595568657767060404891605606545),(37,76171514199740672179069079),(38,8965959891371196465286),(39,16309379303),(40,1135035763588415581),(56,707145415577936006),(61,1139544312495554741),(67,11408646159),(73,11678122127),(74,1657386792527913033),(78,1121528812863496361),(81,65288783350142316842197135),(83,981883135527706767),(91,73450914529229594131062918),(92,2596430713750923623050349996458016),(93,1932092624492609558),(94,5111781311830288920194593298546779),(96,117659959230487),(102,127557845844088),(106,63475173277808086433841299),(107,139104932995244),(109,5111781309109910588116394880761920),(114,40546383056589018126502645403584004248),(119,127555697582167),(122,13355924648408021164079),(123,34759827421229969580310534),(129,1121531013698519208),(140,1121529912375287977),(142,12953395353),(143,100613904400431),(146,828762948696744074),(156,1035927981598785704),(158,8965694149300729634845),(161,3062420740409147867142),(162,9003105606937009897652),(168,117660294799507),(171,119859250954395),(172,3383607),(178,15705260107),(179,139104060399819),(190,105563586494497),(191,1116961433171787801),(192,96718788228419618215272465),(195,8486322025257118072966),(196,1504280897536057424),(197,9664208929),(206,1558374120105402394),(212,72543076349259473577148552),(214,537329149327595157081480634511),(216,1504317184104259671),(218,10847144907794660253719),(224,16913465473),(235,108203104088588605979025455),(236,12953419929),(241,1966209),(248,871585959134110364018242748448),(249,1121528812863299737),(250,16913399937),(253,9150666008041980919840),(255,35737819283481),(272,12953264273),(274,386576056749472643801173466243810168381466),(281,616559429491433382307091914888),(282,1049465169229766826),(283,11437819058456290058278),(284,1080943083996438570),(285,9187568525932603293871),(286,12953510041),(289,8539496120686536751460355525763110),(294,4722884455657577693222),(296,136353804386393),(299,131951059410991),(301,4612231016111888195664),(308,16175046873),(311,2064513),(314,544986136809275417),(315,224306345377817),(317,968375087236817043),(327,1121529912375025817),(330,1139547611030438069),(331,106115154256017),(332,132506923409553),(333,10470162465),(343,75264192533143952200892568),(359,36573105438660073663946796),(363,109414243783225349371682914),(365,16711688345),(367,981887535050621074),(369,1121515066753458342),(372,106115154477228),(374,1121502421430018193),(378,73148535446313658018480273),(390,9187564034978970435768),(393,16912711773),(399,842270998598467723),(407,4722929499351104184412),(408,1585337443686129696),(410,8744747577974642131092),(411,626436349673954571598982152224),(413,1966161),(421,316950433268974795940746887200),(422,28110587807869520008265734),(427,12349276193),(428,36271058496239748084465688),(439,139104396075153),(442,8892398125847945208020),(444,8892371099301103132841),(452,136905372827879),(454,7416487435122425118868),(456,544755279586692096805764759696),(457,69521204589670402100715667),(459,50780788066544879878111366),(465,1121523315976626345),(468,1121528814138876077),(470,36271648864101102147436584),(474,128657156300938),(479,183624683593798),(481,73148646198845036336930866),(483,66526628208720),(484,1139547611231772903),(489,66800863101481375130353800),(492,69820078277728850166898748),(499,1135035757280059467),(501,10201538649),(504,134704335896755),(505,1585335794150318160),(506,12953297041),(507,8892253969423082332296),(511,16107839632),(512,132505379938449),(514,10470228001),(519,54407565547911714012545164),(520,6937411062853300212682059015684176),(525,9187577560622870315190),(528,121510397894811),(532,8966086009753754329254),(533,547217860042301974545221910664),(535,4169432585601502535712),(536,562998336295469085),(538,11745321099),(540,12953296977),(548,129205167054990),(557,12886081569),(560,14564253847),(563,9187577560622870315189),(568,1135033564565127261),(572,990911227583766667),(576,9335043359741414219832),(578,119860391682186),(580,1121528812595183789),(589,977397680795140247),(590,136354006220952),(591,75264155684704996470218931),(595,1121523314097250473),(596,1589821252104175642),(602,576529477887721504),(603,8707921670211926048924),(613,74962256293718162515812518),(615,1581089),(620,4888602985113667842125120987603083),(621,16980517099),(622,616567288210318234035829538838),(627,190770636734478),(628,1121496924475957398),(629,8855085733106459992096),(643,824258249557745814),(644,106394622792095409355063328),(654,138551418298461),(668,10201727009),(670,38690090808156164995727385),(671,4706091010450892527194492555943958),(672,1121530463808970936),(673,891425031574052344718489616454),(679,1121528812057993369),(687,134702725243019),(688,139104395559032),(690,8855000169112861999196),(693,1085495065290580110),(694,227808473021317092718367973402),(696,15906463915),(701,183626025746446),(705,1040455773166362759),(706,37783101318056363772248104),(707,1657393389933256808),(708,33853944816841031007174696),(720,623996742093032377856596476104),(723,38690090848689112069111840),(725,1089973926577488042),(728,563012083009781840),(729,1135043455740772441),(735,1116998272919207993),(738,136349643128921),(740,8965959893569615552647),(749,9335174030110903435433),(750,16980517037),(757,7545373322991838050063339166851124),(758,1062978719844090065),(768,1121531011081502901),(770,1117027414004564148),(771,576529478961553490),(772,842272097640358027),(775,105556874756128),(777,316949224232465717916732882976),(785,1094503917571219657),(791,4722929499351104151640),(792,1080969474154922072),(797,1121514516997619865),(804,3539072),(806,563013732679901244),(809,8855301932278463569979),(815,213856219643910),(816,101167352111273),(817,8117346601489736564875),(818,21270183516043593935072691472728113184),(819,136901480013993),(820,224851335921670),(821,224853617901608),(822,3449143),(823,34156139369243294581514272),(824,1932092074401251350),(825,3547451),(826,594281945629624963525478047776),(827,119855156756512),(828,14295900304),(829,7674633752569162375303),(830,3547409),(831,1657463217445486696),(832,3547417),(833,131949986021408),(834,1135039612953878697),(835,73448995856160250357997706),(836,3514653),(837,874059421176295198406792937531),(838,828762948898070675),(839,576520133112717354),(840,11142914389993918423082),(841,3186983),(842,102816082608267),(843,96218677125259),(844,218258695880776),(845,32038452888361113923944458),(846,119857237680263),(847,3350827),(848,1116961434782892092),(849,2482304),(850,108203325485551235583762519),(851,3547439),(852,33851841631294956146851856),(854,11437526296992653131814),(855,213310893555784),(856,1135043460169924701),(857,12987084357369412124704),(859,106115154051119),(861,3547447),(862,106114214764697),(863,576493741612089370),(864,65287897906425678936473735),(865,128103306305670),(866,138554573168781),(867,132506654998697),(869,11745411211),(870,66496823744058005826723980),(871,1080969473349263407),(872,105559291002912),(873,3547457),(874,222656742391880),(875,3099395317538511470598),(876,11806479192865622130736),(877,68725584363552),(878,111230030661435568656228406),(879,224306009833544),(880,1139543762806513837),(881,1121523862846480534),(882,12550594707),(883,65289927187896921448718471),(884,8855491117552640426016),(885,7895602824300059607054),(886,576519582283071502),(887,3514703),(888,100615582834826),(889,186372858675272),(890,9187523510829668024489),(891,3383639),(892,2842967),(893,3449175),(894,129758144094347),(895,3514711),(897,1121528812594897041),(898,68727060914224),(899,3416411),(900,4722830384421281349679),(901,1139547061408858297),(902,3514715),(903,9335174016363987919017),(904,1135044011469766825),(906,1121528812863414441),(909,4464634531778367258656),(910,128104850071694),(912,4722911482202137485337),(914,74958713987363625830318112),(915,3449191),(916,3481959),(919,3383659),(920,3416427),(921,3481963),(922,76473450263543670596026540),(923,1085494518957662409),(924,132506722140305),(925,2842752),(927,4169378527561963135008),(928,224306345467980),(929,842273746907775115),(930,1135044011470176425),(931,124528251687765581851271193),(932,193522167259168),(933,3416435),(934,3449203),(937,576519582350270546),(939,38690090862202111517982752),(940,8634098642579275219111),(941,508963938671919136),(942,68724845707293),(943,9003105606939157643476),(945,4722929492202868973627),(946,576509136654090262),(947,576517383058546710),(948,576496490458251296),(949,76171182126839190646915119),(950,576529479565672540),(951,3440768),(952,3473536),(953,4722884453457749278807),(954,544971292731113504),(956,871585959133831136442225188896),(958,563012083009585200),(959,11437733490063571353655),(964,4237311744192104740624806865147942091033550895),(966,1135026962529230864),(967,183623408033806),(972,36271648796553706417479720),(981,8892384600202501546150),(982,16980582641),(983,4722929499351238410332),(984,1094477525533655194),(985,1049431081818857606),(986,8966176092743498285194),(999,183632065863750),(1000,14020088508102268911676),(1002,4722911482202070384665),(1003,134702188167317),(1006,3408064),(1007,4722884429266077171738),(1012,65289410557456870878118033),(1019,66800678634040638034854036),(1023,1085459878837821574),(1024,8929061902373466005673),(1025,1053944579131539622),(1029,6899802945829347680396),(1036,7674714813513627435144),(1038,5111783786803820587637561634480296),(1042,576519582752923690),(1043,1117019161626460249),(1044,8486186887577791701081),(1045,562985690770702365),(1046,1117024659184681049),(1047,3449209),(1048,594257162502703872842423197728),(1049,1094503917638443206),(1050,119311441690777),(1051,36574175471417936736157721),(1053,13872496542763753201752),(1054,3383424),(1055,11437499272096421175318),(1056,576527280542253112),(1057,2891904),(1058,70374650413088),(1059,16107307089),(1060,100617059377291),(1061,824256599686439062),(1062,576527279736946744),(1063,9150666051479267770566),(1064,102816284008587),(1065,576522881690370096),(1066,71334740879533037279838348),(1067,129204361502859),(1068,828762948495417479),(1069,76473524293741835720483018),(1070,7084252354570109820987),(1071,133603213631658),(1072,12886147105),(1073,1080983767806247005),(1074,3506304),(1075,14832812187),(1076,8929278100444950724658),(1077,129204092354606),(1078,73450729886136376067539078),(1079,124523824041323385426673696),(1080,1094477525801844870),(1081,38690238436154151438614560),(1082,1135043461982617785),(1083,14020088512500382261301),(1084,65288783476248604570755208),(1085,6899861494274374975636),(1086,8560271103646791196762),(1087,576522881891786822),(1088,1085496714558021771),(1089,986391133134340230),(1090,139104596893867),(1091,1139543212648243401),(1092,1121523864993988761),(1093,601708380666223871826343821459),(1094,55616380669045303061651592),(1095,3121505),(1096,3514721),(1097,1058470171944280203),(1098,1139544310817661106),(1099,3481935),(1100,1572993),(1101,5792971277609987088524),(1102,102814874558598),(1103,8929278100444413853746),(1104,76171182131347190468714668),(1105,3416379),(1106,38690238400125353480118301),(1107,3099395317540793450536),(1108,106115288629401),(1109,127005875364010),(1110,106115020071065),(1111,963870386218524806),(1112,72544035548425558386139150),(1113,96218878427275),(1114,1040432131183337622),(1115,139103053766856),(1116,16643727447),(1117,71031291808897980798419078),(1118,106114214731921),(1119,3416445),(1120,1121530462063755417),(1121,9187573042176412975271),(1122,1139547611231617208),(1123,864793943195303969),(1124,12550815883),(1125,1094498968963309715),(1128,1139547611231699122),(1129,1094504467595583658),(1130,3383631),(1131,9039895505144227512460),(1134,1139547611231748312),(1135,15637422182),(1136,136901614207129),(1137,2031745),(1140,1085494517078286505),(1141,136351656714294),(1142,1044962120432017583),(1143,1134992872366907451),(1144,128650578813027),(1146,4612104892779514535976),(1147,100617059385513),(1148,1117025214578606248),(1149,16644964481),(1150,1117025214511497389),(1151,16175014089),(1152,3481969),(1155,134702188298408),(1156,770203506942501000),(1157,1135037413930442924),(1158,1135039612953886892),(1159,1116998273120780461),(1160,138546317598781),(1162,102816753819802),(1163,1121524414548639913),(1165,105561505374267),(1166,1693419988129865753),(1167,138555109056627),(1168,455616342022563348727372857480),(1170,1761370),(1171,623997044361407791259610415304),(1172,129207784136843),(1173,129207784038539),(1174,133605830647955),(1175,1666466567536140338),(1176,16980344949),(1178,1139544862318485724),(1179,105561236906039),(1180,16912195675),(1181,139102986346675),(1183,11585073225236054728730),(1184,13355929156955450859567),(1185,810744151469572235),(1186,12953510057),(1187,16980344941),(1188,1094498968694833299),(1190,130303873360038),(1191,1094498968694874259),(1192,74960485190085164005523606),(1193,128108541304966),(1197,1116998273120706712),(1199,1117025214578606253),(1200,136903694680169),(1202,9187577558973267247304),(1204,8080516175280025903165),(1205,1094477526070509718),(1206,1139543212648243404),(1208,9335137998015014060236),(1210,133605831188693),(1211,1121530462063894697),(1212,136905573990569),(1213,995408227322675336),(1214,118209782145162),(1215,1094498968359362743),(1217,563016481593032760),(1218,70374918914080),(1219,576511335945879578),(1220,133605831123122),(1222,1094477525533565062),(1223,1099011915513651410),(1225,1842040971433844776),(1226,1135037413930541228),(1227,136905372786896),(1228,106115221397657),(1229,16174940265),(1231,73448995856160252103032966),(1232,1085495068109471917),(1234,131957099831405),(1235,1053962168162811986),(1236,1099011914909311159),(1238,1121528814138687668),(1239,193521630543904),(1240,9187577548526832779416),(1241,576491542320398358),(1243,136902151184556),(1244,202317723697256),(1245,37782916774043986778587161),(1247,12766200861177051578427),(1248,12987084355170455519257),(1249,826975078812868447416239669265),(1250,3408000),(1252,563016481593065532),(1253,576529477686001693),(1254,129204361732238),(1255,69521204589670402100478086),(1257,16175046861),(1259,968374537145409671),(1261,13023977845518509113436),(1262,8966176068551625236614),(1263,56221766037669437796352171),(1267,9187573055923462799573),(1268,1360178899841269774),(1269,109413756493959),(1270,1121523865061089449),(1271,109411206029450),(1272,623996742240588306150480822446),(1273,8486331036855090659496),(1274,1540287703315832914),(1275,4722830383870988599310),(1276,1121523315976634537),(1277,1878129693648707610),(1278,1121529913046130869),(1279,1121498023584923801),(1280,37783212016548400826384464),(1281,1044962122311319761),(1282,1121530463808970968),(1284,1139547611231781084),(1286,1080992019110232231),(1287,127005942538415),(1288,1121529911972389045),(1289,4361151392161684775602951422091400),(1290,9298276039463033012434),(1292,70374918848544),(1293,73752592536779443454320793),(1294,1062978719844090060),(1296,65289927079803932852248712),(1297,1504264404861640778),(1298,98416425255046),(1299,1121528814205984976),(1300,9150404786065225777184),(1303,121510666248348),(1304,1630361895557619754),(1305,76171477315273469722001586),(1307,576496490189815840),(1308,8458366497383761163934009743867930),(1311,127005338247303),(1312,133603213631642),(1313,309519165923712737481087778833),(1315,132506990649549),(1316,576496490458316832),(1317,4722884447410435317786),(1318,128105386942614),(1319,576510785586020378),(1320,96218677207186),(1321,7584055384),(1323,12886327329),(1324,8966158069546815512711),(1325,316946806048744554688024018976),(1328,139103053611165),(1329,119859250946183),(1331,1121523315976626377),(1334,16175169737),(1335,76171477315286115515269330),(1337,106114214789273),(1338,1139544311555875029),(1340,15090940898555117887506),(1341,846853145309220565352855535686),(1343,1085496717980950733),(1345,134156727574675),(1349,127008761258150),(1353,102816082534539),(1354,129205166907531),(1355,118207768879242),(1357,562985691509030944),(1358,37782289530702285125320736),(1359,70376328200224),(1361,16913219677),(1363,132506654998729),(1364,139102986576077),(1365,1139543211641569480),(1366,1094477526137757862),(1368,121510733349021),(1369,616566985867709920896671514656),(1371,826975986097646090927729082438),(1372,136902150979737),(1373,16711688375),(1376,73146875099735434166681735),(1377,6899906536868456636566),(1378,139104396075216),(1380,136903762043084),(1381,562985691509047338),(1383,136903761952921),(1384,9187577528180095549472),(1385,139103993299117),(1386,1139547061408899245),(1387,1139541013624946888),(1388,1121523865061171353),(1389,96718788498638895130804256),(1390,616566985867709920896671506464),(1391,139104932823221),(1392,139103993299149),(1394,1089973926376145066),(1398,1121529912375042229),(1402,1121523315305275561),(1411,576524531696025650),(1412,129205167079597),(1414,1116998822675194008),(1416,9335174031210750632136),(1417,9298276039463032750258),(1419,2974049),(1420,1121529911972421813),(1421,6383294111765278867592),(1422,139104933011692),(1423,139104597450925),(1424,76473745663681218024734920),(1425,13208386729564038815782),(1431,139104597401773),(1432,132506923434157),(1435,12953510069),(1437,1842034374364004401),(1438,93696068076206599713513494),(1439,106115221397649),(1442,1121529913046376658),(1443,1121529913046393045),(1444,132506990731433),(1445,1099011913835520147),(1446,106115020095641),(1448,102816082665614),(1449,9150666051479267909830),(1450,139104932995265),(1451,1121523315305160857),(1456,12618090910408166268950),(1459,1139547609419415733),(1461,139104530170037),(1462,139104530301109),(1463,819746951604134034),(1465,76473745654662473696542925),(1469,12765561280206010277917),(1470,1067481767030939814),(1471,8375664078813198925959),(1473,1058448728716075162),(1475,1179729),(1478,11745214507),(1479,1558304301117038618),(1481,1094492919233421465),(1488,133605831155925),(1490,8670956099179688108171),(1491,129205167055002),(1492,1094503917571219669),(1493,119860794843274),(1494,1044962122311000233),(1496,1058470171877130378),(1498,8117409653533988520083),(1499,990879889489027212),(1501,8892384613396641079462),(1502,1121529913046163637),(1505,127005338452137),(1508,9150670557824788324519),(1509,8966135548799832473746),(1511,8523413684433464967302),(1512,69823804979450584575099014),(1515,11437499272096421175334),(1517,127008760782983),(1518,16174096465),(1519,11585118260682304167978),(1520,139102986543277),(1521,65288783476248604570755222),(1523,139104597270739),(1527,1080992010922033184),(1528,9664061455),(1530,1504258906229702670),(1533,12886179873),(1535,139101979648157),(1537,12550791338),(1538,12550791341),(1539,102816418226344),(1540,15435751495),(1543,824256600088977543),(1544,76171477315281164759933111),(1545,1116998273120755879),(1546,1040455773099180166),(1547,1094503917638443174),(1548,75264635363083714307678358),(1549,101716571013289),(1551,995415378779332754),(1552,1139547061341700269),(1554,1139539913509036205),(1557,4464621029224211488785),(1558,833266548525547670),(1559,594282553597862061690189906060),(1560,139104396075240),(1562,1504261105521393734),(1565,8929066406522781909138),(1566,138553096110173),(1567,1139544862251368620),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,1058448729185837225),(1571,136902151053472),(1573,76171219011303095642980518),(1575,127008761045127),(1576,96218610016391),(1577,842272098110029969),(1578,788210208870621318),(1579,96217066512527),(1580,15906709713),(1581,11745288327),(1583,130304208887976),(1584,139104060121269),(1585,101167352111270),(1586,139104395796653),(1588,1085496717980590253),(1589,9150666051479267508390),(1590,1053944579802652841),(1591,35737886392352),(1592,102816619405459),(1595,139104395862189),(1597,136905372598441),(1598,16711688361),(1599,601707171445247327774319198361),(1600,111233498888057286883606542),(1603,824254950284607626),(1605,9298240006267967209642),(1606,15772115119),(1607,981870491076845706),(1608,129204361732262),(1611,1053945129088696492),(1612,968375087236792473),(1613,1085496718383669419),(1614,139104395952301),(1616,130304678707373),(1618,981896331747737756),(1619,113643749955257346237980728),(1620,6789226074074460078218),(1621,8670811983992216232071),(1624,96217402065034),(1627,626472622319213125292392915116),(1629,9298262511619103187123),(1630,118209782145048),(1633,986391134476779675),(1635,16309346410),(1636,15503081578),(1637,9298280542513306992820),(1639,824254950418882710),(1640,102816082665619),(1642,1139547611231748280),(1644,16711688364),(1645,11744403495),(1647,66526628151328),(1648,66498447125093785481150608),(1649,66526359715872),(1650,8633913992245572591751),(1651,85768014356507),(1655,28455182449),(1656,76473598089726430331855014),(1659,1099011913835569335),(1660,1067480117562171565),(1661,96218609991815),(1662,222659493994568),(1663,297140974715081595626671513649),(1667,6863017558368784269427),(1668,15053088161831360036940),(1669,74962256293718159898493070),(1672,127008761127081),(1673,8966176092743229816966),(1674,1094495120135913672),(1677,1040455773099180175),(1678,76171514199766513991082155),(1679,1085496717511073962),(1680,954875281457422473),(1684,12953297049),(1685,70730683680983610035609766),(1686,4612104892778641981480),(1688,1121529912375124149),(1689,132506722050247),(1692,1139543212648358057),(1697,1121523864255791257),(1699,139104933011676),(1700,4722884429816101527578),(1702,139102986379445),(1704,4464621029224211546137),(1705,576510785451458589),(1706,1062978718233125037),(1707,16980517100),(1708,1067481767030939687),(1711,1612380482799722566),(1713,132506654941329),(1715,576519582752784426),(1716,132506990354601),(1719,65288746582760457151651976),(1723,9298140883638878339104),(1726,100617059377294),(1729,1058458625931321514),(1730,96218408697990),(1733,11141234734),(1734,3288653839),(1736,9298262516566905512115),(1744,1139547609419391129),(1746,1058458625931436205),(1752,9335174031209408135340),(1759,131949985988640),(1764,101162116915287),(1766,1080943083996774432),(1767,1080943083996807200),(1769,9335174019114981859481),(1776,1139481082321371168),(1778,132505111437481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c2f085790785 0x81c3a18a270c86 0x35c0cf859918ee 0x99c3e4804b16aa) (w 0x422025c02b050e 0x32ea0d5cac9159e 0x1a52103cd9111ae 0xf0e3db802b0582)) (q (w 0x8c415f801106ad 0x4407443578786 0x18ac2ab8a6102ee 0x6ac27184788817) (w 0x15c61f85fd0816 0x52c3a1831d033e 0x126a205c003152a 0xc0d5835b06be))) (q (q (w 0x11e657a889e8357 0xa1c133859d034a 0xafc31485e104f2 0x152c55d88688937) (w 0x1784133849b06c2 0x6ac31586290bfa 0xa1401583c30462 0x69224dc2bf050e)) (q (w 0x126c5698591122e 0x18a42fe862b0c8e 0xf0c11882790356 0x126e15f82850056) (w 0x11e225bc213096d 0x1f1a23cc6290bc2 0x8bc0d245198eb6 0x99c18e805508f2)))) (q (q (q (w 0x6ac314863f096e 0xf0c118840b0936 0xa1413c82bf0096 0x8e2205c2870056) (w 0xd441b0897b1132 0xc5c3a1855703d6 0x126c20581ef00ba 0x6ac314862b0bfa)) (q (w 0x8c415f802b050a 0x2b420d5c04b0786 0xd5c2608d9103ea 0x8e60d5804b057e) (w 0x18a4090844101d1 0xa14103817702ea 0x15c18e412184f2 0xac11c814b0242))) (q (q (w 0x1a42090c2bf0356 0x52e0f789090d46 0x16c28c80b30d9d 0xd7c1fd814b063a) (w 0x13b422f8c3d124e 0x4840088109032e 0x15342ab81eb06a2 0x8c40158003050a)) (q (w 0x12c0fa83570786 0x9e415f8ccb0a66 0x14c2084c2870356 0x144460a812188d2) (w 0xa1c084881d0006 0xafc025802b0582 0xcec50041098356 0x18a42f087cd0f8e))))) (q (q (q (q (w 0x30f429984ef08be 0x18c0a985790afe 0x4241098a95063a 0x9e414381ab1996) (w 0xae02582bf0056 0x2a8c3e3842f0f79 0x1f0412a834a8097 0xce43e387bd0f9a)) (q (w 0x4263de87a70f9a 0x1ef43e68aa30ce9 0x2ac22d414b8f8e 0x24a418e41ab82f6) (w 0xe5a11cc213040f 0x47a035c00300d6 0x13b400542799132 0xd2e32a8756850b))) (q (q (w 0x133c1a882cb0bc2 0xd44175828504a2 0x191c2608b370c0a 0x12bc3af43578c86) (w 0x6921cbc9750baa 0x338a1e1c945166e 0x5ec19d83fb87d6 0xd441aa859905d6)) (q (w 0xd5e3e583570786 0x26121e1c27d0a0d 0x8f43c8440b88ea 0x1f2c0e08985090e) (w 0x133c1ab893906ae 0x1f2c267840a885f 0x1e0a205c3570382 0x26141f785c5052e)))) (q (q (q (w 0x13b4267840b19be 0xd5c0e087cb0f82 0x21d41da84be852f 0xa2416485d90192) (w 0x16dc42340c9883e 0x20bc38b84ff07c6 0x9c47685330c36 0x71463182cb011e)) (q (w 0x13b406482f4876b 0x2404883f5187a 0x1b2c67c84c1076a 0x91c120820518c6) (w 0xbac2e284cf038a 0x12fa064c1c518c6 0x17c1cf85951a2a 0xffc02184350dfa))) (q (q (w 0xcec38d40438122 0x17642f083510596 0x2340048289083e 0x133c2e2849d0086) (w 0x23f42ad850f0982 0x9040e1837d128a 0x324276850d040a 0xd5c0e087cb052e)) (q (w 0x23e46e64043847a 0x198c21d842286fb 0xd5415e81951626 0x10d402f84bf06a2) (w 0x13040d180070d96 0xed61ab823d09da 0x2440e1894d06f9 0x17142678945076a)))))) (q (q (q (q (q (w 0xa5c0648043047a 0x10e1ab81c10f96 0x3261ab81c110c9 0x8f61f185b70675) (w 0x70461e83f503e1 0x9141158bc886fb 0x13fc0218847048e 0xd44175837d0b8a)) (q (w 0xa5c06488910382 0x2aec1ab84cf085e 0x10bc1ab82970a3a 0x10e59b82e91576) (w 0x1ada064c1f51161 0x10c3db8abb11c6 0x22d44288c8e8087 0x150424a8302852f))) (q (q (w 0x68c38185f313ce 0x24540d242e9833e 0x2f6c12342eb83c2 0x200a1abc1c5182a) (w 0xb1a1bec1a5036e 0x942e443b58056 0x108e0d18ae48817 0xb0a217c1c71515)) (q (w 0x6f417883b5876a 0x110602188988877 0xe5a23cc5f10ba9 0xb943464397850a) (w 0x126e3288ada892b 0x47a24ec64f0d65 0x193c439411f8882 0x1ae0cf806a896f)))) (q (q (q (w 0xe4a119c4930465 0x68c39a40d381a6 0x141e32789ca8727 0x10228cc65b14b5) (w 0x1964317404186ba 0x155e32e85a68a3b 0xcba26cc18d09b1 0x7d4084432f8caa)) (q (w 0x90e32b82428213 0x1e2219bc65d066d 0x192c3d74595867e 0x172632887628b4f) (w 0x1022fec659153d 0x53426c404187f2 0x4265fd810887f3 0x242a1ecc4c707b1))) (q (q (w 0x13661c4899705d2 0x14f22acc35b0ab1 0x176229ec1af0a6a 0x181618d86450842) (w 0xc7a30dc4750695 0xf4458e415382a6 0x17c42a583610c8a 0x18be49b87b8863f)) (q (w 0xfb4325c9310e35 0x195e0c680aa8ca3 0x196603a88350255 0x1e9a255c4e70955) (w 0x1aa09ec7bb027a 0x3024228406b80b6 0x139e0cd817288a3 0x7dc1d384c90ad9))))) (q (q (q (q (w 0x1f143d387bb19ce 0x10c3db82790f82 0x2fec374427989da 0x196e27680430adb) (w 0x22941f1857f0b6d 0x339c1d3864f0956 0x1f143e687a70f76 0x1f2a255cc3d0f82)) (q (w 0x35a32ec8e31382 0x19743e38a090b32 0x238c41e4663935e 0x1a3602187b88ceb) (w 0x198c3898d470ce9 0x198e3e087a70992 0x1a2c22c8cf70f75 0x12dc16585e10c52))) (q (q (w 0x1f04264849d0862 0x10c3de833909da 0x17cc07244318f4e 0x1c0c072c50d0826) (w 0x1c543bd81a51662 0x1f1c1f183ef1566 0x2bb442189af09fa 0x1ef419c843108da)) (q (w 0x5fc32784c90086 0x101414286630f9a 0x1e4427687c10f4e 0xce41698a488863) (w 0x122224ec7b90c9e 0x265c0d289ad01ca 0x13f43e383e3013a 0x1ef4698864f135e)))) (q (q (q (w 0x5fc2648431093a 0x101414286630f9a 0x1e4427687c10f4e 0x1f34327846d1086) (w 0x13b420282850cc6 0x198c3e686db0f22 0x13b43c887c1080a 0x24ac224409d850a)) (q (w 0x10c649d81a481cb 0x844224c92b0489 0x142c20e85830012 0x394620449d931e) (w 0x234c1ba8c8a81cb 0x118c00488330422 0x17ec2fc8a6f083a 0xdd628585830346))) (q (q (w 0x22042db8bab0af1 0xd8225bc58f040a 0x1b2c2cb8871112a 0x1a141b8837716fa) (w 0x152447481bb0b6a 0x19d62d18a1c8cc7 0x16362c685ed0b6d 0x5dc345c0110139)) (q (w 0x2ec44958929048a 0xa142d186c50456 0x104c2ea844714ea 0x168e1af84ed143a) (w 0x1f2c3dd82e11375 0x443c887cd1546 0x1a562768231023e 0x2415f802708d5))))))) (q (q (q (q (q (q (w 0x6dc424824718c6 0x29d414386950f6e 0x34c2bf8413168e 0x2e841ae8989009e) (w 0x28742d1858f034a 0x5f22d1c4ed06be 0x1f320bec17b02e6 0x5fe3c887c102fe)) (q (w 0x2ec234ac31702fa 0x5ec0bf4207840e 0x81c34a86a386aa 0x168c5e580e50022) (w 0xa14276804f01a6 0x262453a8ba106ba 0x104c2ea8447168e 0x9c01682468b47))) (q (q (w 0x1ace07f846b0d2b 0x2435ac20d1805 0x1ade06980110d66 0x13f428483e30b41) (w 0x5ec1aa88608b43 0x1adc55185a10d9f 0xd7c5e5883d0e26 0x168c2098b470382)) (q (w 0x26240698a7509da 0x210235bcba106ba 0x17143f986db85c2 0x1b6c3fe45c58f36) (w 0x171426387a50b66 0x20f438985a10d62 0xdea2d0c1c110c2 0x44080846b0d2a)))) (q (q (q (w 0xd7435b80430b42 0x17845a38ba106be 0x13b42d184130baa 0x7146c245a194ea) (w 0x16840088583129e 0x28c0f483048b67 0xc1629482470122 0x63405485b90dd1)) (q (w 0x4bc096804502f6 0xc140dd85231826 0x2f2c00380cb08d6 0xd7400885830b66) (w 0x111c5a389891742 0x13b42d184130baa 0x1540bc40a98b42 0x5fa0abc15b02ae))) (q (q (w 0x218453a84ed168e 0x2cfc29c40a98152 0x1a1468881fb080a 0xc1c1a843058382) (w 0x168c5a38aa3060a 0x10c53a85a109da 0x16d46e743058152 0x91c122852318be)) (q (w 0x704110829b0122 0x34a461e819f0022 0x69410c8bc28b67 0x11ac18280110b66) (w 0x2f2c00280070196 0x2e8427680a90086 0x104c4c48b4714ea 0x672054c5a10b46))))) (q (q (q (q (w 0x834263831d026a 0x219438687cd10e2 0x2d1c2c187c10382 0x2a42d084ed0b46) (w 0x11aa182ca751312 0x16ce1bb85310052 0x2722e2c6850395 0x14a42a486958c12)) (q (w 0x16cc43881fb0b8a 0xc140088aa30d9e 0x168c2d080a9050e 0x29d44c48b470382) (w 0x2a627684131742 0x14c45e781bb0d29 0x2a450a887108c6 0x6ec0264305850e))) (q (q (w 0x165c5a481a48b43 0x3945e845a3993a 0x2a427680b706c2 0x2d4c23540b7850e) (w 0x19141b085d106e2 0x1c843dc45b3850a 0x1e822e2c7cb090e 0x17143cd879f10fe)) (q (w 0x118c2ea85e10b8b 0x16cc1ad884f06c6 0xa1c08384ed11f6 0x168c1b046b18516) (w 0xa1405b86b10e6e 0x11aa05bc3050152 0x21c2182c5d50c3a 0x2de05b83a30d2a)))) (q (q (q (w 0x2dc0d28c050021 0x2de05b80110b42 0x2a8a2d0c07302ed 0x43c3e584fb1a8e) (w 0xad415d82d90222 0x219432488910d76 0x1e443dc88df021f 0x442938531034e)) (q (w 0xa1c05b858306ee 0x144c14284ed04ce 0x237c1d38a4e816f 0x44628987c1198e) (w 0x4422c1cca10c8d 0x13b4201831b026a 0x2dc2ef84630a4e 0x1f3454e87bc816f))) (q (q (w 0x1592088c7c10f76 0x178466387cd1546 0x15142eb88d10a66 0x13b42ef84630a4e) (w 0xb1400883088acb 0xb3a2d1c043116a 0x269c30b84c50986 0x20bc3e087b90f96)) (q (w 0xdfc2a388fb0ede 0x2f841b042cf8a66 0x7940d2821b059e 0x100c23185310a4e) (w 0x14c40f285a309da 0x2b4c23284630a4e 0x7940d285651626 0x118c2f085270a62)))))) (q (q (q (q (q (w 0x2a414285df0bae 0x16c057819a859f 0x316404e817702f2 0x10c0088285045a) (w 0x5dc030822e8a8f 0x1a2c03782850a8e 0x14e403581728a8f 0x1b0c2a3406b82f6)) (q (w 0x72400480a901d2 0x71400881bf034a 0x149c20e828d0a62 0x72605b82cf08c6) (w 0x167463582c10b65 0x17c4323819f0b32 0x11a4163428d850a 0x151e29485310c3e))) (q (q (w 0x159622e85230c55 0x1594182c3050a4d 0x17542a382c1057a 0x6fc09082c68a8f) (w 0x182c14681a51a22 0x175416780a90a8e 0x23ec2e241218392 0xa346788646851b)) (q (w 0x6942a481eb025e 0xd8c29485f10bc2 0x2a2c1b08be10a62 0x7a45f081a48a8f) (w 0x14c41b0845d0a8e 0xa142768a8b0a52 0x2f2c06580c50152 0x175416780b70242)))) (q (q (q (w 0x1cdc55545318392 0xd8c3da828c8a8f 0x6ec2938011042a 0x16ca146c19f03ca) (w 0x151c14681a517c2 0xa1427685f10a62 0x1c2ea85e10152 0x7240908bcb0196)) (q (w 0x8ba146c2cf016e 0x27e048823f013e 0x8a4293c1770139 0x27e142809f048a) (w 0xd5404f822d0a4d 0x27e0e582850606 0x2b642b6807902ed 0x27e14284ed013e))) (q (q (w 0x16d2298c2050f69 0x1594298809f0b36 0x117427681cb0a46 0x2940b8809c813f) (w 0x24403b80a307ae 0xedc142894d048e 0x13b43b5407789da 0x148e0bd814a8397)) (q (w 0x72c03c817106a2 0xa1427680770f6e 0x14a42a2861f009e 0xd84182845d013e) (w 0x28541d18a67034a 0x24b406280cb051a 0x4845e58005000e 0x2dc16781c90baa))))) (q (q (q (q (w 0x5dc084404f8152 0x2ec4003892901d2 0x287462f822d06a2 0x440cf855d06b6) (w 0x311c43040778f6e 0x2404640407982f6 0x26bc389871911aa 0x2de03c809f8f8e)) (q (w 0x42603a86c51439 0x4860408bf1015e 0x1a2c0908aa3016d 0x1dc45081a503d6) (w 0xa1427680110f6e 0x187c299804f0152 0x2a8c04f40778836 0x4e205bc4ed013f))) (q (q (w 0x7260d28121840a 0x2de05b81cb80f2 0xa363eb894901d5 0x2a5c098817b013d) (w 0x204276804f016e 0x7940f5871d0d96 0x187430f80770392 0x1de20d804f0a66)) (q (w 0x27e1ea83cb0ae9 0x36fa05bc46d1b99 0x18ac444846d0396 0x107444542cf83ea) (w 0x56c0bb8d76860b 0xd6c04f830501d2 0xc040e5833b0cea 0x322c10882cf0c42)))) (q (q (q (w 0x13b407281c9033e 0x7d402780a9050a 0x2a8c39f41cb8836 0x1e427687bd0f8e) (w 0x1a42167c2cb05fa 0x13ec38f86a7006e 0x30f403c8351032e 0x277418b80e902ee)) (q (w 0x11642ef89df0516 0x27c167862b08da 0x322c450867503de 0x2a414284ed033e) (w 0x72c3db801103ea 0xb3e0748526806f 0xa14276800514c6 0x2da17ec0110152))) (q (q (w 0x2405783050a72 0xd6c17e8097008e 0x8a411585ed143a 0x7d402782090416) (w 0x2de27681a50022 0x1c4948059059d 0xdc05b8bb10afa 0xa1403b81cb0022)) (q (w 0x7ea01bc4ed0152 0x1b3c04f8177187a 0x82418b80e90cea 0x8e40728bb10022) (w 0x182c50a8145083a 0xa1427680371626 0x69201bc1f50152 0x244f882090876)))))))) (q (q (q (q (q (q (q (w 0x8e414389a91762 0x27c494852680ef 0x3a41428675042a 0xdc4a780770022) (w 0x72e27680a9009e 0x82c114815b0a4d 0x4407482850396 0x13c01b894f00ee)) (q (w 0x149a03bc4ed0152 0x2ec42be892900b2 0x13b400880e900ee 0xdc4a780a9050a) (w 0x72e494815a80ef 0x5cc0cd810902ed 0x3a4105c09d0213 0x253c0e580a9050a))) (q (q (w 0x10c03b84ed01ca 0x11245d842cf806e 0xbf666781a5040a 0xdc03b82cf0202) (w 0xbf40a2403789da 0x82a03bc01101ca 0x5140e5820b8086 0x1dc074828501ca)) (q (w 0x107405484ed08ca 0x72e01b85e10baa 0x5dc61e840503f5 0xa142768215062e) (w 0x1a9c34841fb83ea 0x65c28480b10e3e 0x10c084817d187a 0x8e4494892b028a)))) (q (q (q (w 0x7bc4bc809f03f6 0x322c45081a50cea 0x3a422c85d703ea 0x2a4276846500ee) (w 0x72c3db85d5083a 0x27e14280370bc2 0x8e4494820b0289 0x13b4232807701d2)) (q (w 0x17842ea841d0152 0x2ec201bc285006e 0x27c0cf8037016e 0x27201bc4ed0396) (w 0x10403bc19b19c2 0x31f41b08ac906e6 0x44142800501d2 0x28742c781a50152))) (q (q (w 0x27e27680370b1a 0x2de20e828b0bbd 0x1c7c01786a713d1 0x1b3c0f8809317e2) (w 0xdcc22c84650082 0xd8450a81c10076 0x7bc05b8009013e 0x6940548bb1042a)) (q (w 0x13b42c68a1d0b1e 0xee01b87b70022 0x24a414280570a4d 0xec008800701d2) (w 0xa1429340578152 0x4400380e91252 0x15c2be80590152 0x13b40bf403b8076))))) (q (q (q (q (w 0x298c207809c80af 0x24403e819b000a 0x7842008211048e 0x31f43158c7b1836) (w 0x182c2aa88ff0a9e 0x394054814506c2 0x28742c781a50076 0x16627680370b1a)) (q (w 0xbbc04780e900ed 0x2a41428c630012 0x91c0218849129e 0x69401d8059036e) (w 0x13b42c68a1d0b1e 0x29344864037806e 0x67c3a28a1508ca 0x285403c814a8077))) (q (q (w 0xdf408084650f6e 0x10c2768aad058e 0x2a401b803b033e 0x1edc430814a80b3) (w 0xbbc1788c1106fa 0x5f203bc19f0086 0x52c03ec17b02ae 0x1edc008828509da)) (q (w 0x1194436409f8086 0x44074809f12fe 0x253c02781bd036e 0x27e05480370076) (w 0x162084c42912fd 0x27c23285df057e 0x16403b82c680b3 0x2a4276803b013e)))) (q (q (q (w 0x1ac0a5403b806e 0x5ca035c00900b3 0xa140358a630a46 0x3a402184ed006e) (w 0x91a035c94f0152 0x1ac3db86cb13de 0x1884179856d08d6 0x13b42ea8a15034a)) (q (w 0x10c4a780370152 0x1ae16381090076 0x56c04784e70cb5 0x13b436582470012) (w 0x2d203bc043050a 0x24c13c80730a46 0x10c3db84ed005e 0x196c0218058813f))) (q (q (w 0x1dc3db809f0012 0xe741ca80e9034a 0x13b4312896505e6 0xdc02780a9050a) (w 0x1164163803b129e 0x42403583f108c6 0xe7c42a40598592 0x8a400d83ff00ef)) (q (w 0xedc004808f0432 0x1b2c123824116fa 0x164184855b0022 0x13b4035845908c6) (w 0xdc02780a9050a 0x42401d894f0086 0x2df40084059858e 0x12aa035c30911f2)))))) (q (q (q (q (q (w 0x56c040822902ee 0x27e36582470482 0x9e40dec15702e5 0x3a404f87030336) (w 0x1640d2806b05e6 0x13c054828509da 0xec021894f006e 0x1eda02cc2c70212)) (q (w 0x27e276806b8296 0x1aa02dc05b02b5 0x16c0cd82490e06 0x5dc0bc815b00c2) (w 0x5ca035c04300fa 0x1cc037819b02b6 0xdc142806b00df 0x3a4084804309da))) (q (q (w 0x285401d81a5129e 0x16408080a908ca 0x16602c8101013a 0x1ae16084650bbd) (w 0x22241ce85d1139d 0xbcc119863b0926 0x1ac02780a90c16 0x1f602c80110386)) (q (w 0x4b40cc899f0d2d 0x175400482bd08b2 0x440e1807d0bae 0x10c05480eb013a) (w 0x164035803b129e 0x202412d880c80fb 0x18e20e5c4c70213 0x21141a481f18c22)))) (q (q (q (w 0xfbc19388bf0da6 0x1fcc43e89c50c92 0x181c40787e70f0a 0xd242bf81f083f7) (w 0x257c45f86d3108a 0x271432483ef064e 0x6943c287f30ab6 0x181c0fd880f0fce)) (q (w 0x23422d87cd0f8a 0x100c460899f048a 0x175c2ea8009057a 0x11042768037009e) (w 0x70c01d8043129e 0x11aa0f8c0590022 0x124c44485d112a6 0x7c430582f30c76))) (q (q (w 0x13c05480110386 0x56a0f8c05900d6 0x7ee12281770406 0x5e40cd8c5500de) (w 0x82e021806f0386 0x82c0e78a6302ed 0x3a40d2804300de 0x2a4142807d03e2)) (q (w 0xec4a784ed009e 0x16d40a5406f80b2 0x8ac11487b70356 0x217c0e1840b003e) (w 0x69402186090012 0x1a7442881ce80fb 0xb1430f807d02aa 0x26a41438a410c16))))) (q (q (q (q (w 0xec02c806b00de 0x13c05484ed129e 0x195c374403b806e 0x8a40d5807707fe) (w 0xabc0cf81390456 0xfd46bb4059833e 0xffc055817b00b2 0x8ac114807707c6)) (q (w 0xa142b581f50272 0x286202cc19f09da 0x1de423806f9546 0x4e411481ab015e) (w 0xe540fa861f06a2 0x2f2c22c8059141a 0x30140a2860b000a 0xb42768003076e))) (q (q (w 0x7340e8801f004a 0x13c01b803b033e 0x7ec6bb407d8152 0x116c44c828501d2) (w 0x16430f83510e06 0x8a40028bcb08b2 0x1f424483e3048a 0xedc60281450c16)) (q (w 0x7c012802d0006 0xdc0cf81cd03a2 0x2a401d804f09da 0x146c1c1835883e3) (w 0x2114393842d08e2 0x4342998a190ede 0x116c1dc83e303e2 0x2264381830d0912)))) (q (q (q (w 0x16430f835100fa 0x2f2c30584590c1a 0xb41db8c05028a 0xc002801f004a) (w 0x112c0d381cd03a2 0x13b401b804f0152 0x1ba012c19f0076 0x2fc46c5402d89da)) (q (w 0x24b402d40598102 0x1c0c02c84aa80fb 0x9401b84ed0ada 0x2a401d81450c16) (w 0x16416d809c80b3 0x2a401d81450c16 0x4360fa868280b3 0x276c3e641f18a72))) (q (q (w 0xfd429c85e109fa 0x51430582db00b2 0x15fc13780a90076 0xf8c1a8861f0b6a) (w 0x1641fa81f10912 0xec0a2860b05b6 0x7c62768aa30152 0x7ee00280070121)) (q (w 0x10740bb80c50bbd 0xa14039808f18aa 0x211a105c4ed00fa 0x116c01683e30f56) (w 0x9401b82470416 0x960f8889900b2 0x3a607480c51291 0x66c0b9892d02ad))))))) (q (q (q (q (q (q (w 0x7c402c828509da 0x2a4012801101d2 0x1f1c1f6802c82af 0xe54056802d82f6) (w 0x116415786c30aba 0x298c496807d1796 0x22640cf84ed009e 0x1c0c012801103e2)) (q (w 0xec05481450c16 0x1f602c815700e6 0x1c0c03e802d02e5 0x9400880e902ae) (w 0x182c02c81f11132 0xec0548285028a 0x66c2d08196804b 0x654381810c805b))) (q (q (w 0x8a41838177187a 0x5ec016831d06a2 0x67c01d84ed050a 0xb605480e9004a) (w 0x94016887b0139 0x2042016c0a901d2 0x1cec0ce405987ce 0x9bc03ec7c11546)) (q (w 0x13b401b802d026a 0x2b61008138805b 0x67c012802d0022 0xc6a012c03b009e) (w 0x4bc2e8828d02d2 0x238423589790dce 0x3fc0548493034a 0x208402c857a805b)))) (q (q (q (w 0xe9c084880e80b3 0x211c02c87c507ba 0x9c01688650dde 0x1b2c04080910036) (w 0xdc02781f5048e 0xb6008802509da 0x1d4c05f81831385 0x1bc03e877b074e)) (q (w 0x1bbc3e087c31546 0x16632787c510ca 0x1e343c28c7b0179 0x1641f183ef034a) (w 0x2f63e287cd0c9e 0xdc02780a9005a 0xb6185802509da 0x2dc0168c530021))) (q (q (w 0xf841b68000805b 0x7e44d3815d017e 0x2a8c04e807d074e 0x1bbc4fb87c10f8a) (w 0x6276864f10ca 0x2244d3815d0285 0x2a8c04e807d0116 0x6327800109da)) (q (w 0x22644c8c7d0381 0x1ee43e680010f85 0x2dc1858c530f6e 0x13c01b803b005a) (w 0x2f40fa80768003 0x13c05480010a72 0xc2c01284ed006e 0x7841a84001805a))))) (q (q (q (q (w 0x1de1698358805b 0x161c29b86650396 0x1f643f985fd07da 0x131c26684d11012) (w 0x1da045c83d0e7a 0x130c05c836705aa 0x17f41f68331186a 0x205c40887e30ffa)) (q (w 0x224437780510116 0x219444889af10ca 0x24340fa802d0f8e 0x69c18585bd03ca) (w 0x794486402d834a 0xd4c52b4077834a 0xcec0f0805918a6 0x5ec18581a50f9a))) (q (q (w 0x2dc000802d00ee 0xdc02784ed0896 0x1e2000c0250076 0x6940f281e11112) (w 0x28843738c54805b 0xf41808493048e 0x1e422d8bfb0022 0xb6016817b188e)) (q (w 0xcac45380951011 0x160432687e7065a 0x14426384cd09a2 0x20f4448873d135e) (w 0x1f1c0e987cd10ca 0x7d427681a5005a 0xb43a281a4805b 0x40a285e10c16)))) (q (q (q (w 0x2a401b803b004a 0x5432f4001809e 0x13c43578c3507ba 0x18bc30b8841070e) (w 0x1e440088c6d1332 0x5042b087b9123a 0x21943778ce7027e 0x1314261876f105e)) (q (w 0x1c1c25687bb074e 0x238c1d389c50ea6 0x8d439c81fa802b 0x251c4a04025848a) (w 0x1f4c48e87ec805b 0x443db802d0f2a 0x1dbc398882f004a 0x1c10c88e3138a))) (q (q (w 0x1f1400a84031796 0x69427682850f82 0x40a285f10152 0x41428c9d009e) (w 0x166450488f8802b 0x40278285033e 0x14e41fd87ca804b 0x16dc1f180110802)) (q (w 0xd842008de4805b 0xa141c88278806f 0x210201dc0110086 0xdc01d4051890e) (w 0x3a40168597034a 0x4054837d0022 0x69200ac015004a 0x542f88b2112ee)))))) (q (q (q (q (q (w 0x40548285004a 0x5600082851262 0x960088101199d 0x1f043e289410f75) (w 0xb602187dd0e62 0x15fc016837d0f6d 0x13b400082850c8e 0xcec376403b833e)) (q (w 0x2fea02cc7c10f8a 0x9e203bc17b02ea 0x73c0748a6302ee 0x13c05482450022) (w 0x694323822d18be 0x13b4000803b050a 0x22e131861280f3 0x54220808100b1))) (q (q (w 0x444a8409589da 0x10c04a824500f2 0x351c0d2864718be 0xee000803b050a) (w 0x1ac5be802d0f6d 0xa14323857f0076 0x185a016c4ed0002 0x1dbc41788411052)) (q (w 0xee47d87c70f96 0x1dbc4178ca70f8d 0x1ae3e187cb0c5e 0x1f2a03cc62f0f95) (w 0x1f1c04ac7c3194e 0x1dbc41785e100f2 0x5142f888fb009e 0x2e600a8001005a)))) (q (q (q (w 0x1f1c3b7882f0129 0xb2c1a8409591f6 0x2e42f085f1012a 0x540168145009e) (w 0x30940d240158002 0xb2c01d801105f6 0x540a285e106a2 0x13c035804f0002)) (q (w 0xb647d81450bc2 0x17f201dc58d12e1 0x20da035c813104e 0x1ef43c8809585c2) (w 0x218403587c70676 0x69401287cb0086 0x13b401d8a1d0b26 0x13c142802d15c2))) (q (q (w 0x13b400080150076 0x5600082851a8e 0x4016c2851a8d 0x2e6142864480d7) (w 0x1a3c3e240bd8002 0x15fc0f787c1017f 0xa1444c86470632 0x5400880e50002)) (q (w 0x42605e85d109da 0x13b408486bd05bd 0x2f42e88015016e 0x1e5c6a887f88213) (w 0xe42086c7f50ff6 0x67c2cb83610082 0x1f1c24386508083 0x1b3c2df87cb0f22))))) (q (q (q (q (w 0x30aa09fc6470082 0x1e443e3877b05b2 0x5063e187b90f96 0x30c43e088e3017d) (w 0x6441a881e90282 0x15fc0f7813f06aa 0x3a404e86470632 0x13c05482850212)) (q (w 0x1ac00a84ed0002 0x2fe05e85d108c6 0x174405f884b12d5 0x2f600a8465017a) (w 0x165c200838b07f9 0xd8205fc5b50b72 0x132084c38b1552 0x177c00a80110d66))) (q (q (w 0x167c1098206809b 0x4fe001837b06b6 0x42402680af0281 0x1ac02780a9050a) (w 0xf5400a800112fe 0x21c41b9802706c2 0x13c05480bf027e 0x400a85df09da)) (q (w 0x238c00987ca809b 0x17842ef82670f72 0xb2c035801512fe 0x79c323804d0baa) (w 0x414281e103d2 0x52009c0bd033e 0x1ad4026c5df10e2 0x5405e801101fe)))) (q (q (q (w 0x1042ac859e8213 0x67c10b831d191e 0x43433787c68083 0xec103831702fa) (w 0x14cc323857f0082 0x91c0f685bf0f6e 0x13b4000828506a2 0x4c027806b0bbe)) (q (w 0xc05480e908d2 0x41c00e80230052 0x2dc05e897f0212 0x9c67d401d802a) (w 0x191c0cf813f10e2 0xd842aa80be8053 0xa1432380290b2e 0x177c27680010053))) (q (q (w 0x74235804f002a 0x1e4a01dc0a9017a 0x1f82020c79d0e12 0x6bc087405180a2) (w 0x16fc02080510f86 0x1edc1a880419132 0x99c14284ed0076 0x25fc2ea85e10bbe)) (q (w 0x4c027806b002a 0x13c0144013817a 0x7423580130022 0x400a80bd0bbe) (w 0x552009c0a909da 0x1164026401d8d6a 0x21042fe881e8053 0x165c0cc81290596))))))))) (q (q (q (q (q (q (q (q (w 0x6e40178835011e 0x22645fd80290072 0x178422e845f08da 0xa14000864700d6) (w 0x83405485d5051a 0x4c22c801d063a 0x7600a84ed016e 0x165c040889900b1)) (q (w 0xe40dc802f106a 0x47400e8a930052 0x191c009845d08be 0x5407282850002) (w 0x23fc2cf401d89da 0x39400e84a106b6 0x1ac00a80a909da 0x43238013033e))) (q (q (w 0x20c43e5401d850a 0x16fc0be810d0f86 0x272014c7b70022 0x78401780930322) (w 0xc5c014835506a2 0x23fc2cf820713ba 0x117c236819f09da 0x13c00a897f08ba)) (q (w 0x177c14280010c8e 0xe6c1ad80e908b2 0x2a400e80110942 0x692009c01300d6) (w 0x1784020401d8b06 0xc1c3db83510c8a 0x4400e8267050e 0x80414381388053)))) (q (q (q (w 0x4c01481a50b06 0x13c000801500d6 0x5fa000c28509da 0x301400880138d9e) (w 0x173c32281a509da 0x13f200ac2850002 0xa61d38aa30952 0x360c1e28b310ab9)) (q (w 0x18a43138ac9091e 0x1545d5403b8606 0x163c11785b70af2 0x15424285788083) (w 0x1174017404d845a 0x2594049804908be 0x3294004835b07ea 0xc7427680630766))) (q (q (w 0x2fc4064402f8022 0x11ac0838023015e 0x25941ce8c59071e 0x36942bc8ac90c4a) (w 0xec020804d005e 0x694276850b039a 0x1914143828b0ba6 0x1edc0088015063a)) (q (w 0xa1400085cf180e 0x1f040148cc68047 0xa629c884703ea 0xa40a583f50139) (w 0x2682014c6cf09da 0xa450285450916 0x443db80230a1a 0xc7409a8015180e))))) (q (q (q (q (w 0x42e78645034a 0xe240094015850a 0x28c458b89ae8027 0x1f046638aa30f8e) (w 0x4400986cf09da 0x824100822b0a1a 0x1404276801503de 0x42e78645034a)) (q (w 0x22646e74013850a 0x6940098b08802b 0xa610083188047 0x19e400889a1055d) (w 0x15144cb82e9180a 0xc64100809e805f 0x6940098583005e 0x4011850d050a))) (q (q (w 0x188422c85d8805f 0x152c1fa8c2e8077 0x176431281550826 0x143418d82851506) (w 0x8ac27688c9076e 0xd4401d83190452 0x14bc3728b6e8083 0x227404e404988d6)) (q (w 0x173430f804906ee 0x8ac1c4803b0082 0x30141a880110632 0x694009831b005e) (w 0xbe00080230a1a 0x116c008808f16a1 0x5ec1aa88c710c2 0x10fc305403b8636)))) (q (q (q (w 0xa4008817e8083 0x160c276803b005e 0xa614281a50026 0x296444e82970d15) (w 0x4c276831b0052 0x4e00080230a1a 0x8e22c848d1465 0x7043e0813d0f99)) (q (w 0x4c276809d05b6 0x28c40f780868053 0x1c4c46a872f0f1e 0x1dec1d383ef09fa) (w 0x1f046638aa304de 0x143401483f5005f 0xa6000850109da 0xa401dc50b0391))) (q (q (w 0x1ba014c0430002 0x13b4137809d0872 0xa626780290022 0x49c1b8811b08d5) (w 0x14341a88361060e 0x164c2ce85cd0bee 0xd5432386451a8e 0x69414280430052)) (q (w 0x5dc37440298002 0x1dc1ff839f022e 0x3ec0048a51011a 0x148429281c708d6) (w 0x17dc41a8361048a 0x317c116894d0b9a 0x191c32285990b3a 0x4c27680110052)))))) (q (q (q (q (q (w 0xa1400081a50a1a 0x5d421a80088093 0x1360c68073176e 0x1ef417483391451) (w 0x13437487a70f9a 0x2264280802f147e 0x28fc026404f8a1a 0xa14027845b17f6)) (q (w 0xa400880490a1a 0x13b400081a50026 0x13619d806e8093 0x4008803b0091) (w 0x1e4416989ba8077 0x1f3455187bb0f7a 0x1f344d280498f72 0x15fc11e806e809f))) (q (q (w 0x226400984ed0092 0x126014803b10c2 0x1e443e584870901 0x351c028c5bf0f7a) (w 0xa4142803b0092 0x1eec07a8cc68077 0x1f743db87310f82 0x14042c9850d141e)) (q (w 0x351c4ad84ed0c8e 0x15fc11e4049850a 0x1662e48a1900ab 0x1f3455187bb0f7a) (w 0x124430889900c7 0x2b743e5404989da 0xc9c1ec82750f8e 0x1eec3de8791198e)))) (q (q (q (w 0x21843e087cd1546 0x23c03b802e80d7 0x1b2c12080090452 0x173c144805b0c82) (w 0x33e40e288b5048e 0x44280828509da 0xd744e7405b8202 0x176431d860b0046)) (q (w 0x16c080841d0512 0x4c014803b0092 0x1dea011c001034a 0x1ef4043c7c704c6) (w 0x116c42381110127 0x4402d850d096e 0x4c014803b0092 0x27e2768001034a))) (q (q (w 0x27c42b8c870481 0x16c28682050512 0x69401480490022 0x2a600980010076) (w 0x8c0048857013d 0x143400880a913ae 0xa401d804900b6 0x2b4c00081a50026)) (q (w 0xec024805b0a1a 0xa140d280130052 0x1a1c16440138002 0x4c0db8d7d12fa) (w 0x9042b786468047 0x2232014c001050a 0x14d4121403b81f6 0x1f0c3e587c70ede))))) (q (q (q (q (w 0x69c44c87b90f7a 0x7940f08cd51862 0x8c000850b0052 0x8d2014c01310ae) (w 0x1262db85b90ade 0xf402dc8351441 0x2a60bd8861013f 0x2fea057c48b0231)) (q (w 0x1241f1806f0152 0x314400488990532 0x2882054c4ed10ae 0x2fec430846d007a) (w 0xcec03784f902f6 0x2a8c41e87130152 0x8c62880090052 0x226400984ed10ae))) (q (q (w 0x1462011c0010a16 0x1ef403c87cb0a6a 0x2bc4bb8ad68053 0xa4054c5f11412) (w 0xcec3e3826300de 0x13b43de87c30ef6 0x142c44c8013050a 0x2a205ec45b0002)) (q (w 0x2f2054c013050a 0x2543bb40bd8046 0x1c92064c78b0f0e 0x98c3e187cb0116) (w 0x428588990192 0x20b4671408b88b6 0x211c22d808b103e 0x2f401286670f7a)))) (q (q (q (w 0x35a2045c0230026 0x6dc47b8c630ade 0x11ac42d8aa2817b 0x13b44228a1908da) (w 0x9c22d8899050a 0x91c2b9809118b6 0x1ba064c2410d96 0x13b406481e51862)) (q (w 0x4c045845b1132 0x1241f180230002 0x142c009808b017a 0x226403740238002) (w 0x13b4019808b90c2 0xce0118011050a 0x2184276855302fd 0xf8c56280230022))) (q (q (w 0x5fa05ec0130066 0x2f42dc40c990c2 0x22a019c03307c6 0xa2045c4ed0676) (w 0x1f0c19d87c704aa 0x22c05485bf021a 0x21843db80010a16 0xa601980230022)) (q (w 0x1f1c3c880950f95 0x142c05487c30676 0xcc00888610002 0x8c3db8029023e) (w 0xa1c22f84e88117 0x9543e5811113da 0xcec3e385330a6a 0x47c27687c30096))))))) (q (q (q (q (q (q (w 0x218401980290116 0x142c01180110f6e 0x52a011c0130002 0x191434240298c8a) (w 0x173c1be87b70052 0xa1427682c912d6 0x8c28681bf033e 0x4c01288610002)) (q (w 0x1edc2e780288067 0x15240f486cb0586 0xcc234897d0a5e 0x13b401281bf10c2) (w 0x8c2868013050a 0x7dc6b340298002 0x1f0466387bb074e 0x143444c85010067))) (q (q (w 0x12e27680230002 0x1534253845d0c55 0x22c028804e8117 0x13b402587b718da) (w 0x8c2868013050a 0x229a025c0290002 0xc8426284c30906 0x28a450c85fd0646)) (q (w 0xcec3e387bb0f96 0x1ef444c81d30f82 0x1b2c01d8008809f 0x2fec04aca3f007a) (w 0x6ec045804f08b6 0x13b4025801118da 0x4011850d0026 0x254430404b8052)))) (q (q (q (w 0x13e0dd845b17f6 0x11b431885fd10c5 0x107401d851f08d6 0x28fc01e800903da) (w 0x1b2c54b804f09da 0x8c28680130376 0x664490408b8002 0x211c44c8844812b)) (q (w 0x5a42e9831a8153 0x11b4373846b025e 0xddc01c80950152 0x2a5c045809103f6) (w 0x6ec02586cb048e 0x4c011850d009e 0x191401740398002 0xddc62d846b0b9a))) (q (q (w 0x13b436582470122 0x13c0dd8501050a 0x400980230a1a 0x28fc4c6809c805f) (w 0x4011850d0096 0x11b405440398072 0x4c0278039005e 0xbe00080230a1a)) (q (w 0xe63e08825198d 0xbc60d804b83de 0x4c44c850109da 0xbe00080230a1a) (w 0x1e440a582d3066d 0x1ef41f682550f72 0x8c3e384ed10c2 0xa401780110f6e))))) (q (q (q (q (w 0x19142e78c96805f 0x67c1428685009f 0x4286802f0cc6 0x2c82045c0130046) (w 0x14405785db11fe 0xbc3318011050a 0x428680290026 0x13b4045806b0046)) (q (w 0x143401786630022 0x8e00980230002 0x1edc02788e30065 0x13b428686850cc6) (w 0x31f40cf8501050a 0xa601180010026 0xa427684db0d45 0xbe011801318fa))) (q (q (w 0x11b4019c8e31089 0x2a5c048802708d6 0x30c437e85cd0e3a 0x31f4142858b126a) (w 0xf8c69488bd0536 0x142c02180110092 0x4c01780010052 0x224037404f8046)) (q (w 0x12414d83e3009e 0xbc00888bd1a52 0x427680290a16 0x601180430026) (w 0x67c28687591a55 0x8c08e80128053 0x1f2c24385fc805f 0xd540bd87c70f22)))) (q (q (q (w 0x401182851a8e 0x121c3e54049805e 0x2a8c29c82ed14a6 0x1f1c04e879100de) (w 0xbc00084ed0676 0x4c02480890046 0x5e401a86588003 0x3840088285131a)) (q (w 0x208a009c18d0002 0x17e441140238c8a 0xb4137402f8bea 0x193c32a802f0046) (w 0x1f32011c001050a 0x1f32016c2850c8a 0xb6000802d0bf2 0xbe00082a706a1))) (q (q (w 0x19da024c62d0d45 0x34c41a9817b08da 0x13b4016804905ee 0x2a0c16f40498002) (w 0x2492028c281009f 0x44568051027a 0x124016802309da 0x107416f4023805e)) (q (w 0x1164232812e805b 0x4a422f8132805f 0x116423281308093 0x12415482a10bb2) (w 0x124402240498002 0xb7c54b8005025a 0xa8c0d084ed0abe 0xa9c02740458552)))))) (q (q (q (q (q (w 0xa04016404f8502 0x1762016c4ed0002 0x13c024802d008a 0xb600084ed0502) (w 0x316c00ac7ff0029 0xaa4368846d025a 0x445fd80010342 0x66402484ed187a)) (q (w 0x68400a40458046 0x91a00ac0230002 0x1ba200dc01f0036 0x6c0c387ff093a) (w 0x6842768049008a 0xb40088bfb0002 0x5200fc0230332 0x1164232812b0036))) (q (q (w 0xa9c14f82a50bb2 0x42768c3d003e 0x8c0cc801117f6 0x542fc80b8802b) (w 0x12c12240158002 0x143451f8009011a 0x23e4026401b9132 0x68424e81390ade)) (q (w 0x8c5fd88990002 0x7e27680b90022 0xb6000841d1695 0x8c276801f0035) (w 0x6e01680150022 0xd40f7803903a1 0x28c0178245048e 0xa8414f845908ca)))) (q (q (q (w 0x68400d85d70baa 0x4401188990002 0x269a00dc4ed002a 0xbc01a800910ae) (w 0x1754150829f0806 0x400d85010bae 0x5400880231132 0xb427680b9187a)) (q (w 0x6c17c88c08037 0x1643dd401b8002 0x226406d801f8f9a 0x28c2928246805b) (w 0x2dc07d850d08d6 0x5401682df083a 0x11b415482a70546 0x442fa8c3d0da2))) (q (q (w 0x400d85f909da 0x91a016c02317f6 0x28c01a802f83a2 0xdd442b8a97025e) (w 0x30f4368846d005a 0x17d415382a90bf2 0x13b400880150036 0x8c5fd80010342)) (q (w 0x1ea419c87ee802b 0x5404e401b91de 0x7e551801e802b 0xa0c0de817b00c5) (w 0x226427682810542 0x400a8b6b0046 0x100c4c3402d850a 0x83c4fd40399632))))) (q (q (q (q (w 0xe40bf80110fba 0x7c18d8319026a 0x22643e087bd1546 0x8c1428b6b005a) (w 0x12200fc4ed0002 0x17ec15380751a42 0x5ec01685d902f2 0x7c43080e108b6)) (q (w 0xa1400080150046 0x107400981bc805b 0x2184070802d08ca 0x5400f817b08b6) (w 0x414284ed0046 0x2e4c43080568027 0x191422c8aed0086 0x9f423282c5054e))) (q (q (w 0x5614280010026 0x176450885f90191 0x10c13e8b93002a 0x627680010026) (w 0x4e29c88ad0535 0x562ba8c5f0af9 0x7e35c83630175 0x8e17284951951)) (q (w 0xb628589f90029 0x357a01cc5f508cd 0xef455b40458a66 0x87434d404987b6) (w 0x12e188830f00a6 0x1363c882e10f95 0x892027c2cb1932 0x10244d34051870a)))) (q (q (q (w 0x138c41a87c10f7e 0x4ac3e484c109be 0x374372898d176a 0x314c02bcc8d000a) (w 0x1b3c01e889917f6 0x67c36781d902f6 0x2cec684884c80b3 0x1f441a384d109e6)) (q (w 0x17a42f388bf0d92 0x1f1432687dd107a 0x18e3e387bd1132 0x312c031886b0481) (w 0xc040f081e90f96 0xc2c0cf82310596 0x1e4031406b8f9a 0x1f0c25386c70f96))) (q (q (w 0x1efc23681ad0ece 0x4cc07686f108c2 0x1f34035888d0076 0x51c0038899007a) (w 0x5ec5398bfb01ba 0x1f1c19d877c80c7 0x1f3403183430b6e 0x1f140bd8a730f7a)) (q (w 0x284047808d0012 0x3740b9816f132a 0x23c04688c70012 0x5ec5398bfb033e) (w 0xf4c0b94063991a 0x91c0a380dd03c2 0x18c01e80b318a6 0x5ec539805917f6)))))))) (q (q (q (q (w 0x2fea02cc1a10d9e 0x1ae0bd806386aa 0x226409a814f00f9 0x32c43fb406f86aa) (w 0x24540b9807504fe 0x384037816f0636 0x2a4c64686cf02f6 0x1be02c8c0700d6)) (q (w 0x11b407e80791081 0xaac09981290bc2 0x227401a87cb1132 0x38415182a70636) (w 0x30fc1aa8c8d052a 0x42a03ecc8d0346 0x35bc33d8057152e 0x9a4200803f0fd2))) (q (q (w 0xd5444c84e114c2 0x100433d405781c2 0x19145da86030012 0x2a4c070807d00ae) (w 0x23c01a8b1a80af 0x694668800900fb 0x1ac0378a9300ae 0x15e0bd86cf00b2)) (q (w 0x4aa02cc3a707b9 0x1d1a035c131054a 0x1be45bd406f88f6 0x2b0a044c40916c2) (w 0x2cf4229408b999e 0x159a04ac6f702b2 0x265a04ec3bb0782 0x1db2050c389079e)))) (q (q (q (w 0x11d442240a98c9e 0x2de09c8010815f 0x28c4029836d0dad 0x2741c0840d080e) (w 0x1d4c2818b8f07c2 0x1ccc44b83a700b2 0x166432870d0ee2 0x1eca04ecc7d0349)) (q (w 0x188c1b040b983d6 0x131c1e340bb9752 0x32637f8452817b 0x342a06dc0051581) (w 0x36a072cbdb038e 0x16c43e340db81fa 0x2041ef40e98f9a 0x41e32784b481eb))) (q (w 0x2cec2e087510bd5 0x16045ef85691596 0x19243398cef0e66 0xa42084c3270c9a) (w 0x73c06982a3076a 0x34e01089f30c52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1990871),(5,133605495619799),(8,1425561),(9,106115019964449),(10,1058470170803470504),(11,7932924208295196278922),(12,990912328102002771),(13,1135009371148263485),(14,9335043396031472877736),(15,1400728891425480726),(16,1121528813870317752),(17,824258249356419210),(18,118209782292633),(20,8634098645878145671337),(21,1121499123834839191),(22,75264598447103409489789108),(23,8486322025257118056582),(25,136345348079648),(27,1085484072120426641),(28,1121529913650462901),(29,64986551913254707258335368),(32,1135043461982658740),(33,1581239),(34,1612416770911297606),(36,826975986208353579167042306118),(37,6368939076971017257972522568499240),(38,136349642924089),(39,9150553435097082110009),(40,47189460052425859396275059923991371802),(42,893009),(43,102816082436129),(44,38689869460746877939703822),(45,64987289796530653948436616),(49,10738696225),(53,7969808679346279465096),(55,124528251687765581784162329),(56,707145415577936006),(59,990897481473687585),(60,136352328237113),(61,1139544312495554741),(62,52896887902251792209158279),(67,131951059542065),(68,284754017687192385712879280150),(69,6899906538517992513686),(73,131954281414705),(74,1022573837773095336522956595222),(78,136902151143596),(79,532375878345234023470672797841),(80,136905372786893),(81,65288783350142316842197135),(83,981883135527706767),(84,68727262249052),(86,8486344547104015622312),(87,576527278596030496),(91,1035927981263224985),(92,128102769434758),(93,1094503917571219660),(94,563016479982411856),(95,1139543212446875847),(96,117659959230487),(100,1932092624492707862),(102,127557845844088),(105,338961451488722772878842636294408990163078),(106,63475173277808086433841299),(107,139104932995244),(109,8929061901823173140615),(114,9150666051479267565703),(116,1135039054674198608),(119,127555697582167),(122,183628039061574),(123,34759827421229969580310534),(129,1121531013698519208),(131,68725584298016),(132,21270183530898875956055283809779064874),(144,8671005642625088069800),(146,828762948696744074),(156,1035927981598785704),(162,9003105606937009897652),(168,117660294799507),(169,986391134678147211),(178,15705260107),(179,139104060399819),(191,1135043460170186784),(192,96718788228419618215272465),(196,1504280897536057424),(197,9664208929),(212,72543076349259473577148552),(213,864769203177062433),(216,1504317184104259671),(218,10847144907794660253719),(222,66498963696978244131782802),(235,108203104088588605979025455),(241,1966209),(249,1121528812863299737),(253,9866182799),(255,35737819283481),(272,12953264273),(282,1049465169229766826),(283,11437819058456290058278),(285,9187568525932603293871),(286,1933393),(294,4722884455657577693222),(296,136353804386393),(299,131951059410991),(308,16175046873),(311,2064513),(315,224306345377817),(317,968375087236817043),(327,1121529912375025817),(332,132506923409553),(333,10470162465),(363,109414243783225349371682914),(369,1121515066753458342),(373,842274846687944858),(378,73148535446313658018480273),(390,9187564034978970435768),(393,16912711773),(399,9335174031210549403860),(407,563016481458970716),(408,1585337443686129696),(410,8744747577974642131092),(413,1966161),(421,4464634533977927385120),(422,28110587807869520008265734),(427,1040455773099319471),(439,139104396075153),(444,8892371099301103132841),(446,8633913996644156039340),(454,7416487435122425118868),(457,9335137971623983227054),(459,134156727894237),(468,1121528814138876077),(470,36271648864101102147436584),(474,1121499123901980838),(479,183624683593798),(481,1094475326912929942),(484,1139547611231772903),(501,10201538649),(505,1585335794150318160),(506,12953297041),(507,8892253969423082332296),(508,72845861093901949281116299),(512,132505379938449),(514,10470228001),(520,6937411062853300212682059015684176),(525,9187577560622870315190),(528,121510397894811),(529,1089973926376087722),(533,547217860042301974545221910664),(535,1040455772226838663),(536,1139531664017686696),(538,11745321099),(552,1540357522304196690),(557,12886081569),(572,1139547611231699154),(576,9335043359741414219832),(589,11806479192865622130720),(591,75264155684704996470218931),(603,1085496717443719341),(613,74962256293718162515812518),(615,1581089),(620,5111783787710920992413176739315857),(621,16980517099),(622,616567288210318234035829538838),(629,8855085733106459992096),(643,68725382578205),(654,563016481458937944),(670,316949224232528772159135670297),(671,4706091010450892527194492555943958),(672,1121530463808970936),(673,891425031574052344718489616454),(679,1121528812057993369),(683,4464621020978478514208),(688,139104395559032),(693,1085495065290580110),(696,15906463915),(706,37783101318056363772248104),(707,1657393389933256808),(708,33853944816841031007174696),(714,517249968773450285720801619279105248075823),(723,563016481593196636),(725,1089973926577488042),(740,563009333223759931),(750,16980517037),(766,7584022560),(768,1121531011081502901),(770,9335151513211137122482),(775,105556874756128),(781,4464634533977860276256),(791,105565331071033),(804,3539072),(805,76472675203001666295496736),(806,563013732679901244),(809,8855301932278463569979),(814,1585403414450536473),(816,101167352111273),(820,224851335921670),(821,224853617901608),(822,3449143),(824,1932092074401251350),(825,3547451),(828,14295900304),(829,7674633752569162375303),(830,3547409),(831,1657463217445486696),(832,3547417),(833,131949986021408),(836,3514653),(838,1581110),(839,576520133112717354),(841,3186983),(843,96218677125259),(844,218258695880776),(846,119857237680263),(847,3350827),(848,1116961434782892092),(850,108203325485551235583762519),(852,33851841631294956146851856),(854,11437526296992653131814),(855,213310893555784),(861,3547447),(863,576493741612089370),(864,65287897906425678936473735),(869,11745411211),(870,66496823744058005826723980),(871,1245217),(873,3547457),(874,222656742391880),(876,11806479192865622130736),(878,111230030661435568656228406),(879,224306009833544),(880,1139543762806513837),(881,1121523862846480534),(885,7895602824300059607054),(887,3514703),(888,100615582834826),(889,186372858675272),(890,9187523510829668024489),(893,3449175),(895,3514711),(897,1121528812594897041),(898,68727060914224),(901,1139547061408858297),(902,3514715),(903,9335174016363987919017),(904,1135044011469766825),(906,1121528812863414441),(909,4464634531778367258656),(910,128104850071694),(912,4722911482202137485337),(915,3449191),(916,3481959),(920,3416427),(921,3481963),(928,224306345467980),(930,1135044011470176425),(932,193522167259168),(933,3416435),(934,3449203),(942,68724845707293),(943,9003105606939157643476),(946,576509136654090262),(947,576517383058546710),(948,576496490458251296),(951,3440768),(952,3473536),(953,4722884453457749278807),(954,544971292731113504),(956,871585959133831136442225188896),(958,563012083009585200),(959,11437733490063571353655),(967,183623408033806),(972,36271648796553706417479720),(982,16980582641),(984,1094477525533655194),(999,183632065863750),(1000,14020088508102268911676),(1002,4722911482202070384665),(1003,134702188167317),(1007,4722884429266077171738),(1012,65289410557456870878118033),(1019,66800678634040638034854036),(1024,8929061902373466005673),(1025,1053944579131539622),(1029,6899802945829347680396),(1036,7674714813513627435144),(1045,562985690770702365),(1050,119311441690777),(1053,13872496542763753201752),(1054,3383424),(1055,11437499272096421175318),(1056,576527280542253112),(1058,70374650413088),(1059,16107307089),(1062,576527279736946744),(1065,576522881690370096),(1067,129204361502859),(1068,828762948495417479),(1070,7084252354570109820987),(1072,12886147105),(1074,3506304),(1075,14832812187),(1076,8929278100444950724658),(1079,124523824041323385426673696),(1080,1094477525801844870),(1083,14020088512500382261301),(1084,65288783476248604570755208),(1088,1085496714558021771),(1089,986391133134340230),(1090,139104596893867),(1091,1139543212648243401),(1092,1121523864993988761),(1094,55616380669045303061651592),(1095,3121505),(1096,3514721),(1097,1058470171944280203),(1099,3481935),(1100,1572993),(1101,5792971277609987088524),(1105,3416379),(1108,106115288629401),(1109,127005875364010),(1111,963870386218524806),(1113,96218878427275),(1114,1040432131183337622),(1115,139103053766856),(1116,16643727447),(1117,71031291808897980798419078),(1119,3416445),(1121,9187573042176412975271),(1122,1139547611231617208),(1123,864793943195303969),(1125,1094498968963309715),(1134,1139547611231748312),(1136,136901614207129),(1137,2031745),(1140,1085494517078286505),(1141,136351656714294),(1144,128650578813027),(1146,4612104892779514535976),(1147,100617059385513),(1148,1117025214578606248),(1149,16644964481),(1151,16175014089),(1152,3481969),(1155,134702188298408),(1158,1135039612953886892),(1159,1116998273120780461),(1160,138546317598781),(1162,102816753819802),(1165,105561505374267),(1167,138555109056627),(1175,1666466567536140338),(1183,11585073225236054728730),(1185,810744151469572235),(1187,16980344941),(1190,130303873360038),(1193,128108541304966),(1197,1116998273120706712),(1199,1117025214578606253),(1200,136903694680169),(1204,8080516175280025903165),(1206,1139543212648243404),(1212,136905573990569),(1217,563016481593032760),(1218,70374918914080),(1220,133605831123122),(1223,1099011915513651410),(1225,1842040971433844776),(1227,136905372786896),(1229,16174940265),(1234,131957099831405),(1235,1053962168162811986),(1238,1121528814138687668),(1239,193521630543904),(1240,9187577548526832779416),(1241,576491542320398358),(1243,136902151184556),(1244,202317723697256),(1247,12766200861177051578427),(1250,3408000),(1252,563016481593065532),(1254,129204361732238),(1257,16175046861),(1269,109413756493959),(1274,1540287703315832914),(1278,1121529913046130869),(1279,1121498023584923801),(1281,1044962122311319761),(1282,1121530463808970968),(1287,127005942538415),(1289,4361151392161684775602951422091400),(1292,70374918848544),(1293,73752592536779443454320793),(1297,1504264404861640778),(1298,98416425255046),(1300,9150404786065225777184),(1303,121510666248348),(1307,576496490189815840),(1308,8458366497383761163934009743867930),(1311,127005338247303),(1312,133603213631642),(1313,309519165923712737481087778833),(1315,132506990649549),(1316,576496490458316832),(1317,4722884447410435317786),(1320,96218677207186),(1321,7584055384),(1323,12886327329),(1328,139103053611165),(1334,16175169737),(1335,76171477315286115515269330),(1340,15090940898555117887506),(1341,846853145309220565352855535686),(1343,1085496717980950733),(1353,102816082534539),(1357,562985691509030944),(1361,16913219677),(1363,132506654998729),(1368,121510733349021),(1372,136902150979737),(1380,136903762043084),(1381,562985691509047338),(1383,136903761952921),(1386,1139547061408899245),(1391,139104932823221),(1394,1089973926376145066),(1398,1121529912375042229),(1411,576524531696025650),(1414,1116998822675194008),(1416,9335174031210750632136),(1420,1121529911972421813),(1422,139104933011692),(1423,139104597450925),(1425,13208386729564038815782),(1431,139104597401773),(1432,132506923434157),(1437,1842034374364004401),(1442,1121529913046376658),(1446,106115020095641),(1450,139104932995265),(1451,1121523315305160857),(1456,12618090910408166268950),(1459,1139547609419415733),(1461,139104530170037),(1462,139104530301109),(1465,76473745654662473696542925),(1471,8375664078813198925959),(1473,1058448728716075162),(1475,1179729),(1478,11745214507),(1490,8670956099179688108171),(1491,129205167055002),(1494,1044962122311000233),(1499,990879889489027212),(1501,8892384613396641079462),(1502,1121529913046163637),(1505,127005338452137),(1515,11437499272096421175334),(1518,16174096465),(1521,65288783476248604570755222),(1523,139104597270739),(1527,1080992010922033184),(1530,1504258906229702670),(1533,12886179873),(1535,139101979648157),(1537,12550791338),(1538,12550791341),(1539,102816418226344),(1540,15435751495),(1543,824256600088977543),(1546,1040455773099180166),(1547,1094503917638443174),(1548,75264635363083714307678358),(1551,995415378779332754),(1552,1139547061341700269),(1554,1139539913509036205),(1558,833266548525547670),(1560,139104396075240),(1565,8929066406522781909138),(1567,1139544862251368620),(1568,8670987648018593210506),(1569,1058470170803527855),(1570,1058448729185837225),(1575,127008761045127),(1576,96218610016391),(1577,842272098110029969),(1579,96217066512527),(1583,130304208887976),(1584,139104060121269),(1585,101167352111270),(1586,139104395796653),(1588,1085496717980590253),(1591,35737886392352),(1592,102816619405459),(1597,136905372598441),(1599,601707171445247327774319198361),(1606,15772115119),(1608,129204361732262),(1611,1053945129088696492),(1613,1085496718383669419),(1614,139104395952301),(1621,8670811983992216232071),(1627,626472622319213125292392915116),(1630,118209782145048),(1633,986391134476779675),(1636,15503081578),(1639,824254950418882710),(1640,102816082665619),(1644,16711688364),(1645,11744403495),(1647,66526628151328),(1649,66526359715872),(1650,8633913992245572591751),(1660,1067480117562171565),(1662,222659493994568),(1663,297140974715081595626671513649),(1667,6863017558368784269427),(1673,8966176092743229816966),(1677,1040455773099180175),(1678,76171514199766513991082155),(1679,1085496717511073962),(1684,12953297049),(1686,4612104892778641981480),(1689,132506722050247),(1692,1139543212648358057),(1697,1121523864255791257),(1699,139104933011676),(1700,4722884429816101527578),(1702,139102986379445),(1705,576510785451458589),(1706,1062978718233125037),(1707,16980517100),(1708,1067481767030939687),(1713,132506654941329),(1726,100617059377294),(1734,3288653839),(1744,1139547609419391129),(1752,9335174031209408135340),(1764,101162116915287),(1769,9335174019114981859481),(1776,1139481082321371168),(1778,132505111437481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211426183e90dbd 0x22441988277130a 0xb7451b410d90ca 0x11d422a410f849e) (w 0x1a24028411186d2 0x2194283875d1492 0x28945c1405189aa 0x46617c8d42822f)) (q (w 0x46e0cf81e51005 0x120208ec2f30589 0x1514501411f8982 0x6146a94127932e) (w 0x4c62a28d1c8253 0x1ef209ec4470669 0x3e44ad413f8086 0x50602182190012))) (q (q (w 0x30208dc11b0b71 0x131435741438086 0x32dc61f41478986 0x23a460486ea8297) (w 0x16e41f18251017e 0xa9c2fb830703d2 0x43df80c10c0a 0xd4460289b70086)) (q (w 0x2fe60183170102 0x1efc3e588fb0fa9 0x17841a889b70596 0x301464680bf187e) (w 0x302205fc0010f22 0x1ae437f84550a5e 0x1f2c3dc847b056e 0x21c40f480270f22)))) (q (q (q (w 0x2fc18d87b104ce 0x300c10682cb047e 0xd4460289b70f7e 0x9e00080430182) (w 0xc5c0d285f90c09 0x91a05fc2eb03c2 0x300c00080bf004e 0x1912013c351180a)) (q (w 0x9a05fc4210ba2 0x9e1a88c051152 0x55648a88671a99 0x6540fd814f1875) (w 0x16e412380a509de 0x5540d281e903c2 0x16ac454820f0296 0x10c1a883550476))) (q (q (w 0x80421140a5804e 0x9e0218027014a 0x1b84052c1e30d05 0x191c260835502f6) (w 0x55602184230456 0x10c44285f11619 0x56630d87ca82af 0x130438d8c9d108d)) (q (w 0x5ec3df815908ea 0xbfc16583550326 0x15fc23a84ea82b3 0x5642f08643163e) (w 0x5ec01387b70f7e 0xbfc3e583550326 0x11c0d4415986a2 0x8b4517869d014e))))) (q (q (q (q (w 0x5ac0ca8b1d0b3a 0x68c1838b551a8e 0xd541a8831d033e 0x5540ac81570632) (w 0x77c1d640478086 0x4544dc87a701b2 0x1a0448087c70226 0x13ec3c8871f0e32)) (q (w 0xc7c1bf862508da 0x86c02384d7116e 0x2c742bf84c10c1a 0x78c0b580c10a26) (w 0x11e42f88b2f0a1a 0xc1c5aa8d47017e 0xb2c18e819f0346 0xc641aa817b06a2))) (q (q (w 0x10c0aa815902ae 0x17fc053c09d008f 0x29c14f89b0817f 0x30c07340a7817e) (w 0xbdc15540c3888a 0xd540b580c3013a 0x11c05f80a70636 0x29c56f809c814f)) (q (w 0x14f43e1409d808e 0x1ee43e387cb11f6 0x9c3df87b70f22 0x1812053c043013a) (w 0x158205fc5f90502 0x1c0435d82b905b2 0x1f0c0d7836908aa 0x94405387b7008e)))) (q (q (q (w 0x50c01387bf013a 0x9443b340a78f22 0x27447581430f7e 0x29e02180a70fb6) (w 0x30e69c853f192d 0x173c15b801f0a59 0x325c61f814b04ce 0xd8c3b2401f8596)) (q (w 0x16ac385856f0a56 0x30c47d801f182e 0xd4416581e103d2 0x254389401f8086) (w 0xb6419d871b09fe 0x1f2447d87910f96 0x30400f81a5017e 0x29c346817b04a2))) (q (q (w 0x10c3df8027013a 0xe4c1a84095808e 0x30400f81a5012a 0x11c01387bf04a2) (w 0x1a340538043013a 0x7e013801106aa 0x78c44c8b5511c5 0x11e2ef87c8804f)) (q (w 0x256194826d0621 0x2d9a04ec4030191 0x9c13740a79592 0x1f2205fc767004f) (w 0x21c30740c38002 0x4ca043c0790f7a 0x15c22d40d983d2 0x1b3c0bd8ab901cf)))))) (q (q (q (q (q (w 0x4562678a568227 0x315c5c641138226 0x1ef413382891596 0x12e403341438086) (w 0x31fc101808d086a 0x1cc0a185df024a 0x283c28689fd06fa 0x44c5fd87cd0f76)) (q (w 0xbcc0008043022a 0x19e021845b0d9e 0x9120a1c4cf08b5 0x4243cc81ef01ea) (w 0x1334074877d03ba 0x172437784f509a2 0x18343e389a510ca 0x1ee43e280010f7e))) (q (q (w 0x44c3dd87cd00ce 0x4543678ab90f7a 0x40a000c02702f6 0x99c4c485d70e06) (w 0x143409c81ef1596 0x1eec00084d90e8a 0x44c03387bd0f9a 0x45436781431572)) (q (w 0x1b643dd400182f6 0x214a033c7bd0f9a 0x9c43240e9804e 0x40e113858881eb) (w 0x42653785fb131d 0x76c13882cd0095 0x44e17786608097 0x1c8201cc50b0071)))) (q (q (q (w 0x45601384871bc2 0x1f220a1c3eb0f95 0xa043e4414b84fa 0x55e14187c882ab) (w 0x1f220acc5f50f91 0x17543e4415d8bf2 0x5ae2ec87c882d3 0x1f220bbc50b0f91)) (q (w 0x16f4288417d90e2 0x6162e787c88307 0xd1a0c3c5cd0f91 0x16f42124195804e) (w 0x66601384fe832f 0x18620cdc5f10f91 0x9c30a419d804e 0x6b601386168353))) (q (q (w 0x1f220d7c4170f91 0x107c3e441b78832 0x6fe01385ac8373 0x18da0e0c0270b51) (w 0x9c31e41c9804e 0x73601386388397 0x13e20e7c02709f9 0xa1c3e441d1804e)) (q (w 0x76e2f987c883b3 0xd220efc2890f91 0x9c2d741e3804e 0x7ae46187c883cf) (w 0x26120f8c5bd0a1d 0x9c4d941f5804e 0x7e6013883c83ef 0x1922101c0271081))))) (q (q (q (q (w 0x9c3b74207804e 0x82e01389c48413 0x1f22106c0270ee1 0x2bb43e442138ebe) (w 0x85e0138772842b 0x2112112c41b0f91 0x2ef43e44227804e 0x60601381808453)) (q (w 0x2862119c0270499 0x16f456a4239804e 0x90e58c87c88477 0x1afa126cb110f91) (w 0x9c3b44251804e 0x98e6a387c884b7 0x1f22137c8c50f91 0x28e43e4427593fa))) (q (q (w 0xf243e44277804e 0x9f60138a2884f3 0x1f22140c0270ef1 0x9c6a44145828a) (w 0x1ee03d87c88507 0x1b82142c98f0f91 0x9c42642878b7a 0xa2e2de88008513)) (q (w 0x1f22146c8cb0f91 0x1ec43e4400b8016 0xa5601389a68523 0x292a14bc0270661) (w 0x16f457242a1804e 0xaae23c87c8854b 0xbd2157c8dd0f91 0x9c3ef42bd8b7a)))) (q (q (q (w 0xb0660b87c8857f 0x1a3a162ca410f91 0x16f426e42c9804e 0xb4e0138764859f) (w 0x1f2216dc4d90f91 0x16f443442dd872e 0xba60138b0685bf 0x1f22175cb450f91)) (q (w 0xb43e442ed9b62 0xbd65b587c8805b 0x1c8217dc0271491 0x9c08742fd804e) (w 0x2ee05d87c8821f 0x43202cc02700b1 0x16f406d410d804e 0x34e2de80d281b7))) (q (q (w 0x4a2028c02700a1 0x9c0574129804e 0x2be68987c8804f 0x1f2217fcb6d0f91) (w 0xf0c3e4428f851e 0x600087c88607 0x1f22084c1090f91 0x194c3f540398072)) (q (w 0xc1e0fc8760860b 0x11ac1bd89531a65 0xc660fc86c88613 0xc7e3e38847037d) (w 0x56e5db815b02e9 0x7d2191c6ff01e9 0x7e438943298982 0xc8e1918b608657))))))) (q (q (q (q (q (q (w 0xd3a0cac3190329 0x99c0b543199152 0xcc60bb82dc865b 0x79a19bc40302d1) (w 0x140416b433992c2 0xb5e04780e5038e 0x22da1a3c7290419 0xd262cc864718ca)) (q (w 0x17843df84750405 0xd3e2cc86430f96 0x166411d800b0c8d 0xd5403c8349069e) (w 0x4ba11dc2ad02f6 0x67c05640b98172 0xadc0da82b4815b 0x4e009845a825f))) (q (q (w 0x1efc23680ed0645 0xbfc01d8879111a 0xee01f817b18c2 0x100c204815702d5) (w 0xec2c5863f052a 0x1efc26f87c10982 0x116c530803f00b6 0xee271886102f6)) (q (w 0x6920abc0730169 0xfc01d81571bca 0x116c4308a610802 0x1fda01dc4e102f6) (w 0xd5401d41579152 0xfc40c403b82f6 0x291a0dac40106c2 0x2240b542958b2e)))) (q (q (q (w 0x1efc00f87bb08ea 0x1f040768a2501f6 0x10dc22184d702ae 0x1e9c20281b501be) (w 0x8ec14a807f0ac2 0xa6c0218b550f72 0x14003803b17f6 0x101201dc4c102f6)) (q (w 0x2d5411d817b0632 0x1fe5fd80430f72 0x1f0c31f82170425 0x1efc6b185bb0a1a) (w 0x11b444384910732 0xd8443084df0f82 0x116c270840109c6 0x1b0404b408980fe))) (q (q (w 0x2cc0b6806918ae 0x100401f8089016a 0xec0bd845b10c2 0x1fc27084e306c2) (w 0x152c157403b899e 0x3ac063804680ff 0x22622382a90fae 0x89a04bc5e10659)) (q (w 0x1c405840b587c6 0x1c740d240718cf6 0x346c1028182818f 0xc3a06fc2470482) (w 0x3ae1388bd719b6 0x55e0e280df0349 0x2841b0416d85de 0x23fc4cb86790932))))) (q (q (q (q (w 0x6c42e87fc836b 0x85e18387d08427 0x8ee16a84750aad 0x3d214ac53303cd) (w 0x9c3fd42a98ce2 0x84c00d87e4855b 0x2e0cb800a8037 0x5a20cbc0bf0f85)) (q (w 0x10cc67f42138bc2 0x193410b82fb04b6 0x1b7c4c981e2842f 0x93c3b086c90b2a) (w 0x93e0a4817283c7 0x1f3215bcc0519b1 0xadc3dd42d58eba 0x62e02b818a85ff))) (q (q (w 0x1c5417d82cd0f71 0x19ac1498c071326 0x96427687bf0e82 0x11b419e825d0126) (w 0xa42183c77b09a2 0xc7c01082df0e8a 0x18cc1658ba704ce 0x96c63789690c6a)) (q (w 0x62c19e862d060e 0x13543d3814f08da 0x66411c81f90e7a 0x3d4448801307de) (w 0x1f345bf8c570ef6 0xbfc56f831d0f7a 0x6e400484af0976 0x554114824302a6)))) (q (q (q (w 0x158461f41558616 0x8a60d1860d0bfe 0x1f1c33f8dc90bf9 0x14cc47885168487) (w 0x4c448687c31812 0x1cf439382290486 0xc7410781f90412 0x20aa114c1a3122a)) (q (w 0x2b7c3e6896900a2 0x53c25983170f4e 0x62c11481351986 0x13b417f87bf0f7a) (w 0x2eb2028c1550616 0x53e2a48bc31936 0x35520aacab1049d 0x23dc0d242298b1e))) (q (q (w 0x220c45d42918452 0xbea16fc1c31126 0xc1e00d87bd17f6 0x13ba18bc1bb048d) (w 0x9a418443198186 0xc7632e87908613 0x13040a186cf03e9 0xc8e24381f4863f)) (q (w 0xb02090c19f0241 0x5dc37a42c18a9a 0x3b416380c0865b 0x72644781c88693) (w 0x311410781eb0481 0x43c335420f833e 0x574142410d821a 0x23d441041098212)))))) (q (q (q (q (q (w 0x14cc36e81e705a2 0x31bc12d82cb0c56 0x83448088470472 0x126c1588aca821f) (w 0x2b409c87bb03de 0xd820f3c19f0f9a 0x19ac2a887410772 0xb44166862b0486)) (q (w 0xbac13381f70596 0x30241548403008e 0x834480850d08da 0x443df81e70002) (w 0x30c10386d30436 0x4843de87b90002 0x12bc15541e78022 0x48428681e704c6))) (q (q (w 0x90a0f3c0110632 0x24040d281f30602 0x30c3df8001041a 0x692142c28f05da) (w 0xb342c2420f841e 0x126c2f087c7039a 0x74c4bc81f3064e 0x1ef40d287cd0f76)) (q (w 0x82c45f828f05da 0x7aa0e6c2070da6 0x2040d282470602 0x73427b87c317ea) (w 0x83c10688970f72 0x11cc23781e7050a 0x11b4008828f0f7e 0xcd418340c38186)))) (q (q (q (w 0x81416580c50aee 0x241c315817d0012 0xd84023854b085e 0x12c425c84bd03b6) (w 0xb41128893075e 0x5aa016c27902ee 0x7c40ef836103b6 0x70c00488f914da)) (q (w 0x12dc1d784b9038a 0x22041148c691922 0xa2a062c58f033e 0x68400884ed02da) (w 0x5f601387ca82db 0x1efc3e5829b004d 0x16da0e1cb8709da 0x7cc6d081a50b32))) (q (q (w 0x2e1c18981ce839b 0x9643de41db8536 0x9b43dc866b0086 0x158c16741e784e2) (w 0x10c179870f02ae 0xc3c3dc821d03fa 0xc400781e70576 0x19a404d8099001a)) (q (w 0x4dc09d815f02c2 0x98c6d080110462 0x1a7c3dd84ed0982 0xc4410f8314801b) (w 0x1ef2007c1e70cd6 0x9740d287c7050e 0x3e00781d304c2 0x58c3de893f0d19))))) (q (q (q (q (w 0x254007809b0302 0x13041318da1001a 0x17bc174400d8f76 0x3dc09b8273012a) (w 0x3404180850cd2 0x1dec3a086d50e9e 0x98c3d384d30f76 0x11b4239846f0982)) (q (w 0x13b43df8199039e 0x1b4c0e1860d0536 0x81c33986bb0cfa 0x2dca006c1db0c5a) (w 0x73424b8acf116e 0x76c00683e3108e 0x89a006c32b0386 0x1efc3c883ef08ee))) (q (q (w 0x1dec006829b09da 0xcec3d687cc801f 0x20e0c98ab88063 0x3062042c1e50769) (w 0xbea04ac01105e6 0xacc22b40998596 0x25c0fb409b8466 0x2c60f40978406)) (q (w 0xa60d080288017 0x1e9a09bcce51005 0xbcc507413b85aa 0x2c8a0afc01102af) (w 0xefc3a04161868e 0x58e079844f14f2 0x7dc07a85c30191 0x32616c80f105fa)))) (q (q (q (w 0x20ec4fa85e1066d 0xc3c029831081e3 0x606039817880a7 0x5ec5fd886101c6) (w 0xc0456781328387 0x1bc4179812c839b 0x1f2c3dc87bf0926 0x5ec4e482830542)) (q (w 0x82c133827683b7 0x218407181db04a2 0x1c3e684c717f6 0x1f343dd891b0f76) (w 0x52455884be83b7 0x5ec03841e586ba 0x116c62b8bfb10c2 0xf942f4810280e3))) (q (q (w 0x80c19381950b92 0x1f043de84c7017a 0x6dc64681e50f76 0x7b43e682cb1306) (w 0x74c2b185a51862 0x38c0e687cb08ea 0x21845fd803d07ee 0x1efc22d8c5702f6)) (q (w 0x3e445781728207 0x38c099888d087a 0x7840f481028267 0xf40478c570266) (w 0x5ec22d8bfb10c2 0x1e44c184108207 0x2f407a86ef0dfe 0x36461840bd88ea)))))))) (q (q (q (q (q (q (q (w 0xf8c05e40d992da 0x1f2c21380b31afa 0x38c06c87cd039a 0x116c01e8bfb07ee) (w 0x552059c17b10c2 0xecc08140bd86ba 0x38c0468c57017a 0x116c5fd803d07ee)) (q (w 0x1f0a05ec17b10c2 0x1efc05e83170166 0x16c509812a8167 0xfdc07180b3091a) (w 0x116c5fd8861007a 0xf41fb803702f6 0x5ec22d886117f6 0x20fc1a0830e806f))) (q (q (w 0x824103866d0ce6 0x69c11940b384e2 0x36600b87b8817b 0x40e26086471545) (w 0x4ae1f189970675 0x42099c1ff0f71 0xc743178cbd0116 0x1c4c2b080d70cba)) (q (w 0x4a40fc8c6f0676 0x132412d83250f76 0x13b419e87c10f4e 0xe34005846a82ab) (w 0x10c453084e10922 0x134027810101c2 0xb2c13d81a109da 0x2b7c27180a68017)))) (q (q (q (w 0x13c0058078809f 0x554637833d0596 0x13e23682268017 0x13c31580850e1d) (w 0x13e06b82f10676 0x1340a1831f0901 0x136012804f0f96 0x22243e3833b0529)) (q (w 0x1f2c2b0873d0596 0x1dd40fc8c6f0f22 0x69402687b90266 0x14cc066400b8016) (w 0x3a443782cb08da 0x13e0fc8c6f0bfa 0x2c2ee87c70676 0x1cf44a381be8017))) (q (q (w 0xcec11c81f90982 0x34a43d340858f8e 0x8e411384c90286 0x64c08a8790814f) (w 0x29c1f7877b06aa 0x158402187b90f82 0x214053c5dd01ae 0x2e276800b0f7a)) (q (w 0x26dc17f877f1299 0xb2c12b81430f6e 0xd541a88191031e 0x132435d87a70c8e) (w 0x17f411c82070982 0x1ee405387c70676 0x1f0418c87bd0086 0x4bc28a85c6810b))))) (q (q (q (q (w 0x29e13582cd056a 0xba2066cc7118a5 0xc841368311094a 0x29c3dc80cd0f76) (w 0x1b7c3498b3b0526 0x17840e08387028e 0x19cc3a686450afe 0x1314081873d0d76)) (q (w 0x8243d384c10986 0x4a411c81f9040e 0x1edc12f87c10bfa 0x1f1c19d809304aa) (w 0x2c042833d0632 0x11f434c40a789da 0x99414e86ab0406 0x88c14b87490d52))) (q (q (w 0x18bc07a827d1122 0x17042b340cd867a 0x1ab43e281650afe 0x75426d81ad1aae) (w 0x1aec3aa873303ba 0x81c0fc820d019a 0xc6406b85a50f82 0x21419e862f0f72)) (q (w 0x1e3a066c5dd0ac2 0x8c412280cd0102 0x1e44164801103de 0x4543e281650afe) (w 0x3d437784db1aae 0x17742b087c10f72 0x140c45587c2819b 0x1ccc164856703de)))) (q (q (q (w 0x1f140b280d7841a 0x1f046ab857f0b16 0x92c086879081d3 0xa4c07487b70022) (w 0x2143e0804d034a 0x29c06683190bba 0x5a005c4ed0016 0x283c1088017853e)) (q (w 0x1eea026c8ab038a 0x15fc42b85c91882 0x41c1f7823d0ef6 0x1f0418c804d03e2) (w 0x2c3e684ed1546 0x162026c0430f7a 0x5a02cc1611b1a 0x1f0c0e28a0f0d96))) (q (q (w 0x1f14486853300b2 0x2a8c3e08319009a 0xd2a00bc4ed0016 0xb2c3e5891f0286) (w 0xc6433082f1004a 0x96276800b1546 0x594083805501ad 0x1363e080c50f8a)) (q (w 0x9402680170349 0x2c3e684ed0632 0x961788710802f 0x1ef40d282930219) (w 0x414235404d8086 0xc64069830d13d6 0xccc086408589da 0x122c04282cb05f6)))))) (q (q (q (q (q (w 0x134381835d06be 0x1dec19187cb004a 0x44129824b0f22 0x2a8c3e080170f6e) (w 0x1ef400587cd09da 0x13b455180a50086 0x310c3dd40178016 0x15c45eb87c5004b)) (q (w 0x8d416581d500b2 0x18a435487c303e2 0x17842f28223132e 0x169c05481cb0f96) (w 0x1aec2dc857f0a66 0xcec11e846d0ec2 0x81c1f183ed07de 0x1ee408381f503f2))) (q (q (w 0x2b24502404d8f6e 0x13418c40598142 0x1f342768aa30f82 0x26da026c0170016) (w 0x17843e286291662 0x1f0c05487bd03ae 0x265c2bf81e30a66 0x11b4393847f0b72)) (q (w 0xfa41f2833b047a 0x8243c8817f07c6 0x4408381f503f2 0x5c3dc804d0462) (w 0x13b455187c10632 0x1eea00bc00b0f9a 0x8ac59889bf054a 0x26dc17b877b07ea)))) (q (q (q (w 0xfbc11e870d0086 0x41c07a87bd07c6 0xc6416587c118de 0x2c3e684ed1546) (w 0x15466f4017802e 0x5c052404d8b4e 0x2a8c3e6804d0f96 0x5e27683190016)) (q (w 0x15fc31485e10151 0x41c0fa823d08da 0xc6402687cb002e 0x1f342768aa30f82) (w 0x30b4163400b8016 0x9fc463831a802f 0x16002817b169a 0x374405807500b5))) (q (q (w 0x6945fd845b007a 0x5ec668800506aa 0x692002c0110016 0x116c0048c5100fa) (w 0x156008817b17f6 0x6aa02dc17b06aa 0xd4035883500ea 0x315c5fd800901fe)) (q (w 0x5ec02d8013169a 0x1600280110016 0x5ec0028a9300c5 0x1aa002c0110016) (w 0xd82009c0ff006a 0x4b43f482a71436 0x1a8201ac0d1106a 0x110c07d830900b2))))) (q (q (q (q (w 0x13941938009082a 0x9a44e987cd0026 0x116c0bd83190076 0x133c3de80050f76) (w 0xee27684c10016 0x2984075834300cd 0x3ec09687e90596 0x1aec33980130012)) (q (w 0x7e4103846d0d92 0x130401d87c714a6 0x143dd845b02f6 0x133c3de8bfb01c2) (w 0x44011800b0f72 0xd2009c4ed0632 0x6f40b9807501f6 0x13b4070801302b6))) (q (q (w 0x116c5fd800502f6 0x692009c00b099e 0x5ec0398075013e 0x4c02a845b17f6) (w 0x139201ac00b099e 0x226c09a87c103b6 0x3ec215803f14c2 0xd40ad845b01ba)) (q (w 0x154276817b000a 0x2c2678bfb0026 0x8fc15f80d88077 0xf3411780b103de) (w 0xf40d2803b07a2 0x56c2158135019e 0x3ec06e80351136 0x13b418c801300aa)))) (q (q (q (w 0x1eec22d8bfb02f6 0x2c0028011099e 0xfc0718360800b 0x6ac0b78077079a) (w 0x1a4046843500e2 0x2fec22d8005000e 0x44005817b099e 0xf407081a4800b)) (q (w 0x5ec21a81ab02e2 0x2fec22d8069011a 0x2c00286ce8027 0x3740c081a4800b) (w 0xd603a81788017 0xee1138bdd0511 0x1efa01ec00509dd 0x11dc3df403f800a))) (q (q (w 0x22da02ac791000a 0x16613182af0a96 0x201c02dc11f03e9 0x20143f882e11306) (w 0xcea031c043000a 0x1f2c3de83e300de 0x18c02181f90066 0x3243dc406380aa)) (q (w 0x18c3df80678f96 0x19a031c00500aa 0x18c3df88610086 0xbea031c00500aa) (w 0xb840fa82030c66 0x19c02d87cc80cf 0x1f2c3de805505c2 0x10e02188610086))))))) (q (q (q (q (q (q (w 0x19e07a809d012d 0x19a034c0430f71 0x1efc02a87cb05b2 0x10c03180050182) (w 0x266c0d4404380d2 0x7e4671875507c6 0x10e021879080c7 0xcb2033c49f06c1)) (q (w 0xb2034c0050a9a 0x2ec175804700ce 0x5dc00a83af0972 0x4ac113402d80d2) (w 0x1b8a033c04300aa 0x3b41a48069808a 0x1410480bf0e4e 0x30402182e700aa))) (q (q (w 0x1efc3e18c09017e 0x1ae002806700aa 0x26b439588f10a85 0xcec1f4803119fa) (w 0x89c2fe872707c6 0x183402a820903ea 0x1efc3e18c090086 0x1ae002806700d6)) (q (w 0x10c02a832904c5 0xfa43798a7a8087 0x1bec44b83bf099a 0x82410681f5044e) (w 0x302402187cd00df 0x1401e84a30f7e 0x10e033806b00aa 0x10a02acc0900dd)))) (q (q (q (w 0x22e401f40438d9e 0xb2c507807880cf 0x1f2c019833b0076 0x19e03380430022) (w 0x27fa035c005024d 0x10c5ab80210752 0x1c60af80428043 0x12e41f833f0095)) (q (w 0x13c0258c8d0f75 0x158c01087c70676 0x82c45180110462 0x8602182070d76) (w 0x90c3dd85ff0039 0xb2c13382710c52 0x30540d382b90576 0x13c2608093147e))) (q (q (w 0x1ac3e3833b135e 0x1ef45ab80210306 0x7e439e87130f7e 0x1c43dc82070d76) (w 0x10c0088067000a 0x66411c846d02c6 0x19c03887b90256 0x1bbc0fc87130f7e)) (q (w 0x60a00ec00501ea 0x30540d28023174a 0x7140b680db057a 0x1912010c043000a) (w 0x80c2f0891f09be 0x62c23a802100f2 0x10c00887cb0f7a 0x743df845b17f6))))) (q (q (q (q (w 0x346a010c00509de 0x69c3148249125e 0x2cc15d82cb03de 0x1aec105874b107e) (w 0x12e1388005040e 0x1c8c3a083a50a09 0x3cc53c85cb07b6 0x11b4025844d089e)) (q (w 0x1d2c07a86ef0a26 0x9c400287bf0416 0x14c1dc834c80cf 0x2b3c1b583650506) (w 0x12c16984530682 0x3d437f8043107e 0x81c35d820b1146 0x12e13880050f7e))) (q (q (w 0xce2029c2f917c5 0x1f1c11b82cb068a 0x70c06f8703034e 0x10c5ab8053034a) (w 0x1aec0fc873d02f6 0x4ac3de8005040e 0x48c62b80aa80a7 0x2b3c03a803501ba)) (q (w 0x130402580ed00a6 0x1eec3dc806703a2 0x1ef40c580710256 0x5ec02180110042) (w 0x7e4389845b17f6 0x44c0d2401d803a 0x8644980430046 0x22c25e8cab022d)))) (q (q (q (w 0x10c6028c4305be 0x31a4010404b9126 0x18a42a886008043 0x2b3c0d288e10232) (w 0xa02029c0430a9e 0x8401e40678656 0x740f880430022 0x1e423a803a80d7)) (q (w 0x143df806b0f96 0xf453f805280d7 0x740f88c6900d6 0x122035c0430022) (w 0x8e423784730dde 0x302419d85fd01ea 0x1efc01e84a30f8e 0x740358563000a))) (q (q (w 0x10c177828a8093 0x69405e801680d7 0x1f2c08880ed0f8a 0x1bfc03587bf06d2) (w 0x443e1800501ea 0x1d600e80490086 0xbcc315804505c5 0x1a400b40458086)) (q (w 0x114236819701da 0x1f0c1b482090e4e 0x1ac3df8075034a 0x7400280430022) (w 0x11d42f18062802f 0x1f3400287bf102a 0x11600e80171842 0xda45fa8bdd0a35)))))) (q (q (q (q (q (w 0x914040804500c7 0x257c4a6822b034e 0x1c9c07a86ef0f7e 0x5c00e80050412) (w 0x1f0a022c0430022 0x14cc2b54069803a 0xda4031851b0102 0x341c0d3806900eb)) (q (w 0x5c0d1804505e6 0x1bbc3df80430022 0x14104872701ea 0xac0a98008802f) (w 0x65c27784750f96 0x22c07680f901fa 0xae00280430022 0x3d437780630f85))) (q (q (w 0x91404082090e4e 0xac1008241034e 0x5c0218011007e 0x7cc0174017803a) (w 0x4423684750f96 0x5c3df801d0086 0xae02e80050006 0x7d422884c10031)) (q (w 0x1efc03080650056 0x1400e80f50dfe 0x2e43154019807a 0x7cc0d282f901c2) (w 0x1efc23684750f96 0xc00b80070216 0x6434b800f000a 0xe01e80430022)))) (q (q (q (w 0x100c25f805f0489 0xc0fa84510982 0x6434b800f029a 0x1bfc3df80430022) (w 0xf4002801d01ea 0x1f2c0f981388007 0x10c008846d08ea 0x1400b87bf003a)) (q (w 0x1e02480030432 0x89c1f1811b0271 0x440018219000e 0x12400e80170086) (w 0x3d437780748007 0x91a003c2090e4e 0x1f0c00381a70312 0xf8c07a86ef0f7e))) (q (q (w 0x67c05b822b0b6e 0x7402180110006 0x692001c017000a 0x1f2c0f9800780a2) (w 0x10c008846d08ea 0x6600284ef0f7e 0x5c3e580790075 0xac63d80068057)) (q (w 0x4400c822707c6 0x1427780030086 0x5c0218011015a 0x8ca001c01d0006) (w 0x30245fa804f1b1a 0x1f0c19d87c70f8a 0xfc07a86ef0f7a 0xe00e80490006))))) (q (q (q (q (w 0xb0c31382a31a0d 0x1f3c00a400785e6 0x8c1b487c700d6 0x116c44980210096) (w 0x10c00887c309de 0xc3df801d03e2 0x1c3e54017800a 0x445dd87c70d4a)) (q (w 0xda411981a70086 0x743e180050f7e 0x145c29980570f8a 0x1f0c22d850306d2) (w 0x1efc00e80430022 0x5c00187c5000a 0x3d410486ef0e4e 0x1f3403c8982800f))) (q (q (w 0x1f2c47c84750b16 0x31a401b8a7f00a6 0x1c0f880430022 0x7400287bf09de) (w 0xd0c3de40178006 0x6fc0128271061e 0x15d42be857f03de 0x1f1c51183ed0742)) (q (w 0x7c40218011002e 0x1cf400387b90f7e 0x228c07a86ef03f2 0x743e180050416) (w 0x6c42dc40038006 0x26c2e54017848e 0x14dc1d283ab01ee 0x14cc00b87c71446)))) (q (q (q (w 0x8cc28b81a70366 0x1efc021801106d2 0x1bfc37780070f72 0x1c9c105874b01ea) (w 0x1f0c28180050412 0xe00187c5003a 0x32003cd290085 0xf469480178442)) (q (w 0x1f2a00cc0430006 0xbfc26a84cf009a 0x7c3e68d290f4e 0x1400880190616) (w 0xb0a001c0030086 0x10c0e282e50296 0x5642a040198006 0x76001804305f2))) (q (q (w 0x191a010c1130085 0xcc403d402599f2 0xae00182f502ba 0x2ffc5308acf00fd) (w 0xbe001804304c6 0xde201dc327042d 0x1912014c0050052 0xfe001815d05ba)) (q (w 0x22022c847044d 0x42444981b9189e 0x10c008800302ee 0x6bc0b54049807a) (w 0x22dc0ae84010862 0x68c001890d0b72 0x1ef45fd827c8097 0xfc027c01b009b))))))))) (q (q (q (q (q (q (w 0x358c401804b0a42 0x12400880190346 0x12e01e8043001a 0x124025807b009d) (w 0x10c00880190006 0x1b405a83d68097 0xb7425c81b90012 0x200c09b852102d2)) (q (w 0x2b3c3138bef0afe 0x56400e82f908da 0x68c0258039051e 0x2fec021800d0022) (w 0x28a025c03d0006 0x10400480470196 0x27344878c250112 0x51444980e50972))) (q (q (w 0x540d2835718d2 0x44001800502ee 0x10601e8043001a 0x240a081df1169) (w 0x1b2c63188ab147e 0x692023c003038a 0x8ec3e540518bba 0x2fec3dc804d060a)) (q (w 0x13600287bf0f7a 0x104023804f00a2 0xf4021800d0022 0x177416d40418096) (w 0x10c00881570006 0x1646e98262809f 0x4ea02bc0030086 0xb402780570676)))) (q (q (q (w 0x4402581a50082 0xc5fd8043001a 0x2bc4014041807a 0x140cf81bb18a2) (w 0x12e02180110006 0xf4021800d0082 0x15e26f82f48083 0xc9c13e40598006)) (q (w 0x116c3dd87bd00bb 0x1f3402180110032 0x16601e804100b2 0x4dc030c24f0011) (w 0x6341fc8d631562 0x3840d1803d00b2 0x16602180110082 0x126a031c45b010d))) (q (q (w 0x1f343dd87bd00f2 0x182032c2070da6 0x160426082d70026 0x1f2c3e287c7065e) (w 0x1cc4031818d00ca 0x16401587cd0416 0x640d1803d0092 0x10402180e10022)) (q (w 0x1140c680348027 0x2b3c0158ab10002 0xa3c00e846d092e 0x38401e80130072) (w 0x4e00180430082 0x12f4258813d0c15 0xd5c0a28c250aee 0x140bb8015040a))))) (q (q (q (q (w 0x69402180110006 0xf8c0be4015807a 0x33e400287bf0b6e 0x9200cc0430022) (w 0xf4021801109be 0x206c521878a803b 0x1f3401387ed103e 0x116c00c8847003a)) (q (w 0x10c008813f008e 0x540d280050f7e 0x5d200cc0410026 0x10c0c6800b14a2) (w 0x8b4031864718be 0x4426f8c9d0c8e 0x2a9a005c03d0086 0x130455881cf07c6))) (q (q (w 0x9602e87ba803b 0x943c083ef0559 0x52436640258f7e 0x28fc00e8009004f) (w 0x22440c6807307f2 0x1402080f5004a 0x10c008803d0f9a 0x245588026804b)) (q (w 0x1f403983f91ac6 0x44012817b08b6 0x96020803d0086 0x77429d88771a59) (w 0xcbc2c387050b02 0x1eec3e587c50f8e 0x940fc873d0ec2 0x86c00c800b0f9a)))) (q (q (q (w 0x1040098015034a 0x13040e4801c8017 0x61c048805f097e 0x281452881c70bc2) (w 0x4c40fd857f129a 0x15142b585b5036a 0x10c0088005024e 0xc000803d0f9a)) (q (w 0x24c0874015805e 0x11cc3de80030002 0x1efc00a804508da 0x440168001000a) (w 0xc038802f0086 0xf400981a50082 0xec3de40158016 0x13c3e387bb1992))) (q (q (w 0xb43068001002a 0xbc3e680430022 0x4c0d280410006 0x42005c03d0016) (w 0x132a009c0430042 0xc0028177029e 0x5602180110376 0x12c22d8013010d)) (q (w 0x10c00880150052 0x11b402240138016 0x4c1608b570052 0x2c0dd804b08b6) (w 0x2e02180110006 0x52c0ae8be702d5 0x15e2009c03d0006 0x694102859302ce)))))) (q (q (q (q (q (w 0xf402180110026 0x4e02180110042 0x10c00888570045 0x77c04c8124802b) (w 0x273442b808f0012 0x1ef400d8015034a 0x10c008800d17f6 0x360018013007a)) (q (w 0xc3e5847500a9 0x1efc01e80198946 0x1f3422d800b000a 0x52406a40138026) (w 0x240dc81df01f2 0x540d2885700fa 0x440068013031a 0x84001803d0086))) (q (q (w 0x192a006c0430022 0x1efc3e5807908ea 0x137c22d800d000a 0xf426d8847001e) (w 0x10c09080108027 0x4c1b7804c802b 0x69402b801b801a 0x3400a803d0006)) (q (w 0x6340b9401d8016 0x215c004814901ba 0x10c008801318a2 0xf400d801d09be) (w 0x1400c87be8027 0xf400987cd0016 0x23e42b781688033 0xdc20185e1016e)))) (q (q (q (w 0x1f1c03c8451033a 0x7e428e86ff0eaa 0x1f2c3e1847501ea 0x10c00880030032) (w 0x3400580050f7e 0x932006c0130f9a 0x9bc24b8acf0b22 0x1572009c0030086)) (q (w 0x2b3c10886271a3e 0x8540118159092e 0xf400880030342 0x49200cc04305e6) (w 0xc42b800903be 0xbcc008804310b2 0x614449401b8086 0x77c0628009012a))) (q (q (w 0xc667811d034a 0x441798859007a 0x24c54d401d8086 0x84414887bb0f7a) (w 0x7407c80090762 0x1f3400c801b08b6 0x4417988590026 0xf4006800b0086)) (q (w 0x5447080128033 0x14a009c03d0086 0x10c00881210532 0xcec1f98410802b) (w 0x2244037845b002a 0x3d406186ef0dfe 0xc02187c31812 0x1f3400287bf0946))))) (q (q (q (q (w 0x2c00680190026 0x356403a400d807a 0x143df837d11f2 0x3c407687c70606) (w 0x315c23a81111afa 0xa343df80430022 0x1f2c22d80030a1a 0x3d437f86ef0f86)) (q (w 0x82439381f90eaa 0x2c002803d001a 0x8418180508027 0x1bc19d80ed0f9a) (w 0x11d40098033017e 0xc3e587c31812 0x1efc25180430022 0x4e0058005007a))) (q (q (w 0x1e420182130405 0x3d437f800308a2 0x1efc00987cb08ea 0x2c006850d000a) (w 0x2346be89428027 0x20445980c6802b 0xfbc1138bf501de 0x3d400a86ef0ef6)) (q (w 0x143df87c30012 0x34286828d04ea 0x216401e80030016 0x10c008801305e6) (w 0xaac02a87cc8033 0x10c06184510806 0x14343df84a30006 0x1400c80f50dfe)))) (q (q (q (w 0x4c005803d001a 0x216400a80088033 0xc1798275051a 0x5601e80430022) (w 0xc0cd803f0289 0x6422d80150002 0x2c006850d0026 0x54416240018006)) (q (w 0x7640a98c0f0012 0x10c0088003000a 0x24440fa4009807a 0x11d413e805b0406) (w 0x1e400287bf0f96 0x2e00080090f7a 0x11b41478b57180d 0x10c008812b044e))) (q (q (w 0x36000800b0006 0x30c113806f0061 0x128c00180431812 0x1400687bf007a) (w 0xe00580010012 0x10c00880e70001 0x5c02140018006 0x10a001c001007a)) (q (w 0x7c03380010442 0x143df80070006 0xadc00740038002 0x4400380030106) (w 0x133c000803d0086 0x2 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h88 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4119,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1051,(R (R Z2062 u103 103) u112 112),Z3007⟩,⟨Z300,Z1268,Z2239,Z3439⟩,⟨Z548,Z1440,Z2488,Z3724⟩,⟨Z791,(R u34 Z1800 34),Z2755,Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),(R Z2112 u97 97),Z3113⟩,⟨Z383,(R u82 Z1322 82),(R Z2275 u112 112),Z3536⟩,⟨Z604,Z1501,Z2624,Z3765⟩,⟨(R u82 Z907 82),Z1852,(R Z2804 u114 114),Z3936⟩⟩,⟨⟨Z186,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2158 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1381,Z2329,Z3595⟩,⟨Z638,Z1618,(R Z2671 u50 50),Z3828⟩,⟨Z953,(R u34 Z1917 34),Z2921,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),Z1201,Z2205,Z3318⟩,⟨Z497,Z1413,Z2374,Z3651⟩,⟨Z681,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3873⟩,⟨(R u82 Z998 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2965,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4127,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1058,Z2076,(R Z3016 u114 114)⟩,⟨(R u39 Z316 39),Z1277,Z2247,Z3456⟩,⟨(R Z560 u79 79),Z1446,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3737⟩,⟨(R u48 Z796 48),(R u34 Z1814 34),(R Z2776 u50 50),Z3914⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z397,(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3546⟩,⟨Z612,Z1506,(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨Z922,(R u39 Z1867 39),(R Z2880 u55 55),Z3945⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1181 u95 95) u119 119),Z2166,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),(R u48 Z2333 48),Z3614⟩,⟨Z651,(R Z1629 u31 31),Z2680,Z3832⟩,⟨Z963,(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z275,Z1236,(R u111 Z2214 111),Z3327⟩,⟨(R Z509 u66 66),Z1425,(R Z2378 u112 112),Z3682⟩,⟨Z698,(R u39 Z1763 39),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R u82 Z1011 82),(R u48 (R u39 Z2016 39) 48),Z2978,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1065,(R Z2089 u33 33),Z3087⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1286 u81 81),Z2258,Z3493⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨Z817,(R u98 Z1829 98),Z2787,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z147,Z1129,(R u34 Z2132 34),Z3195⟩,⟨(R Z403 u88 88),Z1344,(R u111 Z2304 111),Z3560⟩,⟨Z616,Z1512,(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z936,Z1898,Z2897,Z3957⟩⟩,⟨⟨(R u1 Z207 1),Z1189,(R (R Z2191 u47 47) u59 59),(R u63 Z3268 63)⟩,⟨(R u65 Z450 65),Z1399,(R u48 Z2343 48),Z3618⟩,⟨Z663,(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z2690,Z3849⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),Z2948,Z4030⟩⟩,⟨⟨Z282,Z1248,Z2226,Z3337⟩,⟨Z522,Z1429,(R u48 Z2446 48),Z3688⟩,⟨Z719,Z1780,Z2736,Z3884⟩,⟨Z1025,(R u39 Z2021 39),Z2992,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4158,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1074 u81 81),Z2100,(R Z3094 u59 59)⟩,⟨Z375,(R u18 Z1302 18),(R Z2270 u112 112),Z3517⟩,⟨Z595,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3761⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1839 98),Z2794,Z3929⟩⟩,⟨⟨Z175,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),(R Z3199 u61 61)⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R u111 Z2313 111),Z3578⟩,⟨Z625,Z1516,Z2655,Z3816⟩,⟨Z949,Z1905,(R (R (R Z2910 u88 88) u119 119) u128 128),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z227 65),Z1196,(R u111 Z2197 111),(R u63 (R u48 Z3272 48) 63)⟩,⟨Z471,Z1404,Z2362,Z3633⟩,⟨(R Z668 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2694 u114 114),Z3861⟩,⟨(R u18 Z974 18),(R u39 Z1962 39),(R (R Z2961 u123 123) u125 125),Z4040⟩⟩,⟨⟨Z293,Z1262,Z2231,Z3357⟩,⟨Z541,Z1436,(R u48 (R Z2456 u47 47) 48),Z3718⟩,⟨(R Z723 u94 94),(R (R Z1794 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨Z1039,Z2056,Z2998,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1052,Z2064,Z3010⟩,⟨(R u39 Z304 39),Z1271,(R u48 Z2240 48),Z3441⟩,⟨Z554,Z1441,Z2499,Z3726⟩,⟨(R u48 Z792 48),(R u34 Z1801 34),Z2761,Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),(R Z2114 u97 97),Z3117⟩,⟨Z384,(R u82 Z1323 82),Z2276,Z3540⟩,⟨Z606,Z1502,Z2630,Z3774⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),(R Z2805 u114 114),Z3938⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1178 u88 88) u119 119),(R u98 Z2160 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),(R u48 Z2330 48),Z3596⟩,⟨(R Z639 u15 15),Z1620,(R Z2673 u50 50),Z3829⟩,⟨Z960,(R u34 Z1918 34),Z2922,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),Z1202,(R u111 Z2207 111),Z3321⟩,⟨Z498,Z1421,Z2375,Z3661⟩,⟨Z691,Z1746,Z2700,Z3874⟩,⟨(R u82 Z999 82),Z2011,Z2966,Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,Z1059,Z2080,(R Z3017 u114 114)⟩,⟨(R u39 Z319 39),Z1280,Z2252,Z3488⟩,⟨(R Z564 u79 79),Z1447,Z2525,Z3738⟩,⟨(R u48 Z797 48),(R u98 Z1826 98),Z2781,Z3916⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u34 Z2122 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z400 u88 88),(R Z1337 u94 94),(R (R Z2300 u47 47) u61 61),Z3547⟩,⟨Z613,Z1507,(R Z2643 u119 119),Z3799⟩,⟨Z924,(R u39 Z1868 39),(R Z2881 u55 55),Z3946⟩⟩,⟨⟨Z194,Z1184,Z2170,(R u63 Z3265 63)⟩,⟨(R u65 Z446 65),Z1394,Z2339,Z3615⟩,⟨Z652,(R Z1630 u31 31),Z2681,Z3835⟩,⟨(R Z964 u81 81),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z276,Z1239,(R Z2220 u123 123),Z3328⟩,⟨(R Z510 u66 66),Z1426,(R Z2379 u112 112),Z3683⟩,⟨Z701,(R u39 Z1764 39),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R u82 Z1012 82),(R u39 Z2017 39),(R Z2989 u50 50),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4154,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,Z2093,Z3091⟩,⟨(R (R Z350 u79 79) u103 103),Z1288,Z2259,Z3495⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),Z2594,Z3758⟩,⟨Z820,(R u98 Z1836 98),Z2788,Z3923⟩⟩,⟨⟨(R Z165 u2 2),Z1130,(R u34 Z2134 34),Z3196⟩,⟨(R Z404 u88 88),Z1355,(R u111 Z2306 111),Z3572⟩,⟨Z617,Z1513,Z2647,Z3806⟩,⟨Z937,(R (R Z1900 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R u1 Z211 1),Z1190,(R (R Z2193 u47 47) u59 59),(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),Z1400,(R u48 Z2344 48),Z3619⟩,⟨Z664,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2691,Z3854⟩,⟨Z970,(R u98 Z1949 98),Z2958,Z4034⟩⟩,⟨⟨Z287,Z1254,(R u48 Z2228 48),Z3339⟩,⟨Z528,Z1430,(R u48 Z2448 48),Z3697⟩,⟨(R Z720 u94 94),Z1781,Z2745,Z3885⟩,⟨Z1027,(R u48 Z2028 48),Z2994,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2102,(R Z3096 u59 59)⟩,⟨Z377,(R u18 Z1303 18),(R Z2271 u112 112),Z3521⟩,⟨Z597,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1840 98),Z2795,Z3930⟩⟩,⟨⟨Z177,(R (R Z1154 u31 31) u55 55),(R u98 Z2152 98),(R Z3200 u61 61)⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R u111 Z2315 111),Z3579⟩,⟨Z626,Z1525,Z2664,Z3823⟩,⟨Z950,(R u34 Z1906 34),(R (R Z2911 u88 88) u128 128),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1197,Z2200,(R u63 Z3273 63)⟩,⟨Z472,Z1407,Z2363,Z3635⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),(R Z2695 u114 114),Z3864⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2962 u123 123),Z4044⟩⟩,⟨⟨(R Z295 u66 66),Z1264,Z2233,Z3397⟩,⟨Z542,Z1437,(R u48 (R Z2458 u47 47) 48),Z3719⟩,⟨Z777,(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1044 u17 17),(R (R Z2058 u103 103) u112 112),Z3001,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2067,(R Z3013 u114 114)⟩,⟨(R u39 Z307 39),Z1273,(R u48 Z2241 48),Z3445⟩,⟨Z558,Z1442,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u48 Z793 48),(R u34 Z1810 34),Z2767,Z3908⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1088 18),(R Z2115 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z388,(R u82 Z1328 82),Z2283,Z3542⟩,⟨Z608,Z1503,Z2636,Z3784⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1855 39),Z2859,Z3939⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2161 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z440 65),(R (R Z1390 u95 95) u123 123),(R u48 Z2331 48),Z3602⟩,⟨(R Z640 u15 15),Z1623,Z2678,Z3830⟩,⟨Z961,(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),Z1205,(R u111 Z2209 111),Z3324⟩,⟨(R Z506 u66 66),Z1423,(R Z2376 u112 112),Z3665⟩,⟨Z694,(R u39 Z1751 39),Z2719,Z3875⟩,⟨(R u82 Z1000 82),(R u48 (R u39 Z2013 39) 48),Z2972,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4129,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1063,Z2083,Z3071⟩,⟨Z329,(R Z1282 u81 81),Z2253,Z3489⟩,⟨Z565,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨Z814,(R u98 Z1827 98),Z2782,Z3917⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),(R u34 Z2128 34),Z3177⟩,⟨Z401,Z1341,(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z614,Z1509,(R Z2644 u123 123),Z3800⟩,⟨Z934,(R Z1877 u33 33),(R Z2883 u55 55),Z3950⟩⟩,⟨⟨(R u1 Z205 1),Z1186,Z2174,(R u63 Z3266 63)⟩,⟨(R u65 Z447 65),Z1395,(R u48 Z2341 48),Z3616⟩,⟨Z653,(R Z1631 u31 31),Z2682,Z3837⟩,⟨(R Z965 u81 81),(R u98 Z1942 98),Z2946,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z277,Z1242,Z2223,Z3333⟩,⟨Z512,Z1427,(R u127 (R u111 Z2420 111) 127),Z3684⟩,⟨Z715,(R u39 Z1765 39),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R Z1021 u88 88),(R u48 (R u39 Z2019 39) 48),(R Z2990 u50 50),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4156,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1070 u81 81),Z2094,(R Z3092 u59 59)⟩,⟨(R (R Z351 u79 79) u103 103),(R u18 Z1293 18),Z2265,Z3496⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),Z2598,Z3759⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1837 98),Z2789,Z3924⟩⟩,⟨⟨Z172,Z1135,(R u98 Z2145 98),Z3197⟩,⟨(R Z405 u88 88),(R (R Z1363 u31 31) u59 59),Z2309,Z3575⟩,⟨Z618,Z1514,Z2652,Z3808⟩,⟨(R Z940 u17 17),(R (R Z1901 u97 97) u103 103),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3960⟩⟩,⟨⟨(R u65 Z225 65),Z1191,(R (R Z2195 u47 47) u59 59),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z455,Z1401,(R u48 Z2345 48),Z3620⟩,⟨(R Z666 u79 79),(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),Z2692,Z3858⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z4035⟩⟩,⟨⟨Z288,(R Z1259 u17 17),(R u48 Z2229 48),Z3341⟩,⟨Z532,Z1432,(R u48 Z2450 48),Z3706⟩,⟨(R Z721 u94 94),Z1782,(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨Z1037,(R u48 Z2031 48),Z2995,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),Z2106,Z3111⟩,⟨Z378,(R u18 Z1306 18),(R Z2272 u112 112),Z3524⟩,⟨Z598,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),Z2799,Z3934⟩⟩,⟨⟨Z184,(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),(R Z3201 u61 61)⟩,⟨(R u1 Z423 1),Z1369,(R u111 Z2317 111),Z3589⟩,⟨Z628,Z1606,Z2665,Z3826⟩,⟨Z951,(R u34 Z1910 34),Z2912,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),Z1199,(R u111 Z2201 111),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z486,Z1411,Z2364,Z3639⟩,⟨Z671,(R u98 Z1736 98),(R Z2696 u114 114),Z3866⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2963 u125 125),Z4045⟩⟩,⟨⟨(R Z296 u66 66),Z1265,(R u48 Z2235 48),Z3399⟩,⟨Z546,Z1438,(R u48 (R Z2459 u47 47) 48),Z3721⟩,⟨Z789,(R (R Z1798 u97 97) u103 103),(R (R Z2752 u119 119) u125 125),Z3900⟩,⟨(R Z1046 u17 17),(R (R Z2059 u103 103) u112 112),Z3003,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z2070,(R Z3015 u114 114)⟩,⟨(R u39 Z310 39),Z1274,(R u48 Z2242 48),Z3452⟩,⟨(R Z559 u79 79),Z1444,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u48 Z795 48),(R u34 Z1813 34),Z2768,Z3912⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1089 18),Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨Z394,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3543⟩,⟨Z610,Z1504,(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨Z917,(R u39 Z1866 39),Z2878,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2163 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R (R Z1392 u95 95) u123 123),(R u48 Z2332 48),Z3613⟩,⟨Z650,(R Z1628 u31 31),Z2679,Z3831⟩,⟨Z962,(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z244,Z1235,Z2211,Z3325⟩,⟨(R Z507 u66 66),Z1424,(R Z2377 u112 112),Z3680⟩,⟨Z695,(R u39 Z1752 39),(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨(R u82 Z1010 82),(R u39 Z2014 39),Z2977,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,(R Z2088 u33 33),Z3085⟩,⟨Z332,(R Z1285 u81 81),Z2257,Z3491⟩,⟨Z571,(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3741⟩,⟨Z815,(R u98 Z1828 98),Z2783,Z3918⟩⟩,⟨⟨Z139,(R (R Z1126 u88 88) u94 94),(R u34 Z2131 34),Z3194⟩,⟨(R Z402 u88 88),Z1343,(R u111 Z2303 111),Z3559⟩,⟨Z615,Z1510,(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z935,Z1886,(R Z2884 u55 55),Z3951⟩⟩,⟨⟨(R u1 Z206 1),Z1187,Z2179,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u65 Z449 65),Z1398,(R u48 Z2342 48),Z3617⟩,⟨Z654,(R (R (R Z1653 u88 88) u94 94) u95 95),Z2683,Z3848⟩,⟨(R Z966 u81 81),(R u98 Z1943 98),Z2947,Z4019⟩⟩,⟨⟨Z281,Z1247,(R u48 Z2224 48),Z3335⟩,⟨Z515,Z1428,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3686⟩,⟨(R Z718 u94 94),(R Z1770 u33 33),Z2733,Z3883⟩,⟨Z1023,(R u48 (R u39 Z2020 39) 48),(R Z2991 u50 50),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4157,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1072 u81 81),Z2096,(R Z3093 u59 59)⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1299 18),Z2269,Z3498⟩,⟨Z593,Z1490,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1838 98),Z2793,Z3925⟩⟩,⟨⟨Z173,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),(R Z3198 u61 61)⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2311,Z3577⟩,⟨Z624,Z1515,Z2653,Z3813⟩,⟨Z948,(R (R Z1904 u97 97) u103 103),(R (R (R Z2909 u88 88) u119 119) u128 128),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),Z1192,(R (R Z2196 u47 47) u59 59),(R u63 Z3271 63)⟩,⟨Z460,Z1403,Z2361,Z3632⟩,⟨(R Z667 u79 79),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2693,Z3860⟩,⟨(R u18 Z972 18),Z1955,(R (R Z2960 u123 123) u125 125),Z4039⟩⟩,⟨⟨Z289,(R Z1260 u17 17),(R u48 Z2230 48),Z3352⟩,⟨(R Z534 u15 15),Z1433,(R u48 Z2453 48),Z3716⟩,⟨(R Z722 u94 94),Z1792,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨Z1038,Z2053,Z2997,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),Z2109,Z3112⟩,⟨Z381,(R u82 Z1316 82),(R Z2274 u112 112),Z3525⟩,⟨Z603,(R (R Z1499 u95 95) u125 125),Z2623,Z3764⟩,⟨(R u82 Z906 82),Z1850,(R Z2802 u114 114),Z3935⟩⟩,⟨⟨Z185,Z1167,(R u98 Z2157 98),Z3220⟩,⟨(R u1 Z424 1),Z1370,(R Z2327 u125 125),Z3591⟩,⟨Z637,Z1617,(R Z2670 u50 50),Z3827⟩,⟨Z952,(R u34 Z1916 34),Z2920,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),Z1200,(R u111 Z2203 111),Z3317⟩,⟨Z489,Z1412,Z2365,Z3641⟩,⟨Z680,(R u98 Z1739 98),(R Z2697 u114 114),Z3868⟩,⟨(R u18 Z986 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4046⟩⟩,⟨⟨(R Z298 u66 66),Z1267,(R u48 Z2236 48),Z3422⟩,⟨Z547,Z1439,(R u48 (R Z2460 u47 47) 48),Z3722⟩,⟨(R u48 Z790 48),Z1799,Z2753,Z3901⟩,⟨(R Z1048 u17 17),(R (R Z2061 u103 103) u112 112),Z3004,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
