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
private def s2082677 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11745452175) (lf 14564384979) (lf 3522833)) (node (lf 96216999387275) (lf 101717107957911) (lf 1135028616763703452) (lf 3490145)) (node (lf 1269787) (lf 11806492703664571351072) (lf 130307900334251) (lf 126454038577176)) (node (lf 127005338443943) (lf 15906480269) (lf 134706483601589) (lf 133056342933606))) (node (node (lf 13355835527) (lf 16174620817) (lf 8120901717) (lf 3522863)) (node (lf 5570224147) (lf 66524816023577) (lf 194621209362531) (lf 3408241)) (node (lf 981886983818403978) (lf 6912794631) (lf 139104127639757) (lf 1523770)) (node (lf 7046897705) (lf 7583965257) (lf 13872528070710125068344) (lf 7046897705))) (node (node (lf 1812062219) (lf 100617462112403) (lf 1558296054712647754) (lf 3522881)) (node (lf 117108525703317) (lf 136901614182553) (lf 127008828350631) (lf 3391869)) (node (lf 1318945) (lf 13490512009) (lf 16175177937) (lf 102266795671606)) (node (lf 58827026554891) (lf 12470512451469814947858) (lf 14020102025498287898684) (lf 58827026554891))) (node (node (lf 86321394720907) (lf 12416622771) (lf 6241869853) (lf 3342675)) (node (lf 963853893275631750) (lf 35738222026805) (lf 136904835915945) (lf 117657408552976)) (node (lf 105563922038928) (lf 119860459298954) (lf 134156727763122) (lf 119859653066816)) (node (lf 4094009387) (lf 16443416787) (lf 1056833) (lf 4094009387)))) (node (node (node (lf 9799024774) (lf 16174669997) (lf 14430134471) (lf 3178789)) (node (lf 95667176464518) (lf 101167352037526) (lf 6241853521) (lf 3342691)) (node (lf 50031738707979) (lf 630857) (lf 129758144315562) (lf 138548666662936)) (node (lf 100617059360903) (lf 183623811153934) (lf 139104664330421) (lf 136355146301546))) (node (node (lf 7305658333200028598407) (lf 1080959579624636560) (lf 136903762043093) (lf 3522871)) (node (lf 10403094675) (lf 106115288719529) (lf 16242229475) (lf 3506545)) (node (lf 51131384569869) (lf 127007083520135) (lf 139104396091565) (lf 1884262)) (node (lf 15637749927) (lf 114912656949392) (lf 136904835801273) (lf 15637749927))) (node (node (lf 9597722763) (lf 133602810945683) (lf 14832853203) (lf 3293509)) (node (lf 1237015) (lf 9150449853405299277976) (lf 127008761233574) (lf 3383707)) (node (lf 2214830097) (lf 14564270217) (lf 64329148555315) (lf 128655075131446)) (node (lf 129204361732267) (lf 133605361377491) (lf 16980541660) (lf 129204361732267))) (node (node (lf 112710479126669) (lf 16443187381) (lf 8389369933) (lf 3490135)) (node (lf 48932092846103) (lf 33539064504349) (lf 132506789159081) (lf 131951059927056)) (node (lf 1482925) (lf 5436448843) (lf 68727597867123) (lf 136352327729216)) (node (lf 11611234445) (lf 14564368533) (lf 3293443) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 12953444497) (lf 972895731106496662) (lf 3309861)) (node (lf 114909770817679) (lf 66524279136309) (lf 1585337443753328720) (lf 3359083)) (node (lf 120407060603027) (lf 1745097) (lf 68727060930667) (lf 117658213859356)) (node (lf 819750800968704134) (lf 663629) (lf 1135043461982617780) (lf 138554572243056))) (node (node (lf 110512261111943) (lf 1466419) (lf 136903762043033) (lf 3522875)) (node (lf 12013723795) (lf 136901614297257) (lf 57731273252903) (lf 3309941)) (node (lf 121506572230805) (lf 1646665) (lf 1135037413930401964) (lf 2031736)) (node (lf 15637881001) (lf 50033618231379) (lf 136904768684216) (lf 15637881001))) (node (node (lf 10403045515) (lf 133603213598867) (lf 14698569931) (lf 3293515)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 66527500754985) (lf 3506559)) (node (lf 4362346513) (lf 6107537483) (lf 1666395641519685682) (lf 105565599039546)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 8658067569) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 31339772796967) (lf 121510733455517) (lf 3440987)) (node (lf 119307817394325) (lf 68723839311925) (lf 1117020816129196200) (lf 85772107743256)) (node (lf 56628003282983) (lf 14027432139) (lf 13724918087124272185396) (lf 138552827412566)) (node (lf 15906218125) (lf 1761367) (lf 3482023) (lf 15906218125)))) (node (node (node (lf 11208302727) (lf 16174817453) (lf 8120901719) (lf 3408175)) (node (lf 114909770817673) (lf 66524279136297) (lf 1585337443484827680) (lf 3244397)) (node (lf 120409073868947) (lf 5839069255) (lf 13429734148749316948012) (lf 136349911810076)) (node (lf 1384489) (lf 925777) (lf 66528305946681) (lf 1384489))) (node (node (lf 900812294115631238) (lf 63225878470707) (lf 1117012018828214424) (lf 3408193)) (node (lf 14161436819) (lf 136901614280857) (lf 1612345298024710182) (lf 3449251)) (node (lf 990879889489084564) (lf 5973286921) (lf 1657395039200706664) (lf 126455514972206)) (node (lf 58827026571307) (lf 63228026216531) (lf 68726792364093) (lf 58827026571307))) (node (node (lf 13624369291) (lf 1482805) (lf 1810525) (lf 3457359)) (node (lf 118209782161559) (lf 12550815914) (lf 136905372803303) (lf 1179664)) (node (lf 106113677861009) (lf 7181262859) (lf 134706483585203) (lf 131953878499386)) (node (lf 837765199746654346) (lf 7852466261) (lf 1056889) (lf 837765199746654346))) (node (node (lf 1140973575) (lf 1396146674501828630) (lf 139103053717661) (lf 3375457)) (node (lf 7969822190145161576596) (lf 95509714816837451367415836) (lf 1630362445917470794) (lf 102264782405656)) (node (lf 56628003266567) (lf 14832771277) (lf 136905641320661) (lf 136354072559706)) (node (lf 166029410254862) (lf 1540279456911474758) (lf 3211529) (lf 166029410254862))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 119311441748119) (lf 3162395)) (node (lf 96216999387271) (lf 100617327796375) (lf 1135028616763637916) (lf 3514795)) (node (lf 32437539397651) (lf 1441222253865304096) (lf 130307900137643) (lf 128653061865496)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 139104933028053) (lf 136354877866086))) (node (node (lf 11208417415) (lf 16174817425) (lf 5973385241) (lf 3309875)) (node (lf 3422773267) (lf 106115288719541) (lf 194621209395299) (lf 3441009)) (node (lf 981886983751221386) (lf 12027736550504451858438) (lf 139104127639725) (lf 1572928)) (node (lf 1384615) (lf 7583965201) (lf 13872528070709319761976) (lf 1384615))) (node (node (lf 5033287691) (lf 133602945179827) (lf 1558296054712647706) (lf 3547567)) (node (lf 954848893111279762) (lf 7084382990303170461848) (lf 127558852821190) (lf 3416479)) (node (lf 35736342732825) (lf 14564335817) (lf 132506990739664) (lf 105565330604086)) (node (lf 10994520702001000833034) (lf 12470512453668838203410) (lf 139104664527069) (lf 10994520702001000833034))) (node (node (lf 95118293049483) (lf 12148170901) (lf 68725718605853) (lf 3359063)) (node (lf 963870385950048390) (lf 35738222026797) (lf 128108608430249) (lf 119856431841296)) (node (lf 160532187676712) (lf 128656552321162) (lf 1099011914909499570) (lf 126456722931776)) (node (lf 3020251149) (lf 14295916693) (lf 3162371) (lf 3020251149)))) (node (node (node (lf 1105927) (lf 12953444521) (lf 14430134423) (lf 3195173)) (node (lf 10035389081661512728588) (lf 100617260679318) (lf 6241853473) (lf 3424615)) (node (lf 10404224881745549475850) (lf 696397) (lf 1062978719843958954) (lf 1277980)) (node (lf 127005875364007) (lf 183623811121166) (lf 1135043461982863540) (lf 138554169589866))) (node (node (lf 9740205152083657170950) (lf 1080969475363537040) (lf 119311441764505) (lf 3359035)) (node (lf 12013707411) (lf 106115288719513) (lf 16242262243) (lf 3539313)) (node (lf 85837127663781805736280084) (lf 127008023044231) (lf 139104127393965) (lf 1917034)) (node (lf 1515689) (lf 131955422757008) (lf 136905574121688) (lf 1515689))) (node (node (lf 10403029131) (lf 102816619585683) (lf 14832853195) (lf 3342661)) (node (lf 47832447000599) (lf 1531963) (lf 1908841) (lf 3408255)) (node (lf 4362346525) (lf 15638012041) (lf 64329148424243) (lf 131953610063926)) (node (lf 102815948431499) (lf 133605092909203) (lf 16980476124) (lf 102815948431499))) (node (node (lf 112711552868493) (lf 16443154581) (lf 6241755165) (lf 3539287)) (node (lf 119307280507029) (lf 68723570860085) (lf 136904835670185) (lf 133050571571216)) (node (lf 12081004712) (lf 6241755211) (lf 68727329415221) (lf 138551351017536)) (node (lf 15906218155) (lf 16443482325) (lf 3326211) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 16174817455) (lf 1777753) (lf 3326245)) (node (lf 9731940489) (lf 35737953558569) (lf 1585317652275527712) (lf 3391851)) (node (lf 102814874558603) (lf 1745101) (lf 62129722712109) (lf 119857237147676)) (node (lf 1035927981531660455) (lf 7583965261) (lf 2039929) (lf 136355683172466))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 136903762026649) (lf 3277117)) (node (lf 14161207443) (lf 136901614297241) (lf 1612345848116297798) (lf 3252619)) (node (lf 88521223348365) (lf 7047028807) (lf 1135039063399170220) (lf 2064508)) (node (lf 15637749897) (lf 63227757764691) (lf 2072701) (lf 15637749897))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 14698569883) (lf 3342667)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 66528037642313) (lf 3539327)) (node (lf 88521223381137) (lf 7181279307) (lf 1666395090623021106) (lf 119859250413626)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 1056893) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 31339772698647) (lf 139103053766861) (lf 3473755)) (node (lf 119309428072601) (lf 35738221912093) (lf 1117024664621220008) (lf 1245208)) (node (lf 56628540153895) (lf 14832738507) (lf 13724936101522781667380) (lf 126458467762266)) (node (lf 1433647) (lf 48934106587159) (lf 3514795) (lf 1433647)))) (node (node (node (lf 13355786375) (lf 16174653585) (lf 5973401625) (lf 3440943)) (node (lf 14027071633) (lf 66524279136281) (lf 1859683) (lf 3309933)) (node (lf 120409073868939) (lf 6912811079) (lf 139104396091627) (lf 138548935098396)) (node (lf 3825541159) (lf 663569) (lf 66527500640313) (lf 3825541159))) (node (node (lf 900812294652502150) (lf 63225878437907) (lf 1794139) (lf 3440961)) (node (lf 1220629) (lf 106115288604825) (lf 128108608643271) (lf 3187075)) (node (lf 990879889489084556) (lf 14027399367) (lf 1657395039200706640) (lf 131953073193006)) (node (lf 58827831877675) (lf 50033618214931) (lf 14020102025498824900700) (lf 58827831877675))) (node (node (lf 13624500363) (lf 4094107701) (lf 6241869909) (lf 3490127)) (node (lf 118209782145171) (lf 12550815898) (lf 132506789404873) (lf 100065222246416)) (node (lf 88521156264080) (lf 12175328519691929477130) (lf 133605898215603) (lf 136351925076026)) (node (lf 1053937981860438154) (lf 7852499029) (lf 8658034753) (lf 1053937981860438154))) (node (node (lf 3154255887) (lf 1396146674501730326) (lf 139103053652125) (lf 3408225)) (node (lf 7969822186296669536392) (lf 1581121) (lf 1630362445917470762) (lf 105563317338136)) (node (lf 56628540137479) (lf 15906513101) (lf 136905641320629) (lf 138553095848026)) (node (lf 166029410222094) (lf 1540279456911474710) (lf 3293449) (lf 166029410222094))))) (node (node (node (node (lf 1204359) (lf 12953444525) (lf 14564384967) (lf 3244315)) (node (lf 79174434898054) (lf 101167352135846) (lf 1794263) (lf 3539297)) (node (lf 50031738724379) (lf 1441222253865271328) (lf 129758144512202) (lf 131951596797976)) (node (lf 127005875314855) (lf 5436432399) (lf 139104933028021) (lf 138553901154406))) (node (node (lf 13355901063) (lf 864786797510852752) (lf 8120901705) (lf 3359031)) (node (lf 5570256915) (lf 101717107974297) (lf 133606435250403) (lf 3457393)) (node (lf 1286173) (lf 127008023060679) (lf 130307900154029) (lf 1753174)) (node (lf 12416524455) (lf 132505178579089) (lf 136905641238745) (lf 12416524455))) (node (node (lf 2885902347) (lf 102816485367955) (lf 1558296054712582170) (lf 3178821)) (node (lf 954862087250813074) (lf 9150449853405433594024) (lf 127558852821158) (lf 3473789)) (node (lf 2214830105) (lf 15638077641) (lf 1990771) (lf 119858981978166)) (node (lf 102816082665643) (lf 133605092925651) (lf 139104597410012) (lf 102816082665643))) (node (node (lf 112710479093899) (lf 16443154611) (lf 8389369941) (lf 3424599)) (node (lf 1253401) (lf 35738222026781) (lf 136905372803273) (lf 126453501706256)) (node (lf 1417385) (lf 128657491845258) (lf 133605831098546) (lf 128655746220096)) (node (lf 7315365933) (lf 14832836821) (lf 3187075) (lf 7315365933)))) (node (node (node (lf 2617319431) (lf 11745435793) (lf 118211661586583) (lf 3227941)) (node (lf 10035389081661512728584) (lf 1515577) (lf 6241787937) (lf 3457383)) (node (lf 10404368996933625331722) (lf 178126521466952) (lf 129207784521898) (lf 102265050841116)) (node (lf 127005338427527) (lf 183623408467982) (lf 1117027414004367540) (lf 133057014022256))) (node (node (lf 84122371432583) (lf 1080969475363504272) (lf 136903762043081) (lf 3391803)) (node (lf 14161191059) (lf 136902151184567) (lf 1892455) (lf 3391859)) (node (lf 88521223397525) (lf 117661167575174) (lf 1135039063399415980) (lf 1966192)) (node (lf 1384585) (lf 131955422724240) (lf 136905574121656) (lf 1384585))) (node (node (lf 11476770955) (lf 133603213631667) (lf 14832853147) (lf 3342663)) (node (lf 47832446984211) (lf 33539064422427) (lf 66528037642343) (lf 3441023)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 129205167038635) (lf 133605361344659) (lf 3129472) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 1098979476296319124) (lf 8389369885) (lf 3359067)) (node (lf 119307817394327) (lf 68723570860077) (lf 1117024664621465768) (lf 136349106503696)) (node (lf 1368103) (lf 5167996941) (lf 68727597867093) (lf 131955757547606)) (node (lf 1417357) (lf 14832803989) (lf 3350935) (lf 1417357)))) (node (node (node (lf 9597689991) (lf 16174669969) (lf 5973401685) (lf 3326251)) (node (lf 10805715085) (lf 35737953558553) (lf 1585337443753328672) (lf 3457387)) (node (lf 120407060603019) (lf 14228750536) (lf 68727060930637) (lf 126454307012636)) (node (lf 1035923583082487942) (lf 663625) (lf 66528306077785) (lf 138555109113976))) (node (node (lf 110511187435657) (lf 63225878454323) (lf 136903761928345) (lf 3350935)) (node (lf 12013756563) (lf 106115288703129) (lf 1612345848116297766) (lf 3375481)) (node (lf 720662262378037388) (lf 5973352521) (lf 1974385) (lf 117659421818926)) (node (lf 1400875) (lf 47834460741651) (lf 68727329366109) (lf 1400875))) (node (node (lf 13624270987) (lf 1089971177462849682) (lf 14698504347) (lf 3359055)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 66528037642281) (lf 83572547584016)) (node (lf 106113677893785) (lf 7181393995) (lf 134706483716307) (lf 126456320278586)) (node (lf 129204361715851) (lf 1744981) (lf 8658067521) (lf 129204361715851))) (node (node (lf 1171471) (lf 30239992635415) (lf 121510733389981) (lf 3490139)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 1925227) (lf 95667712540696)) (node (lf 30239724199943) (lf 15906480331) (lf 13724936103172250435636) (lf 128657491050586)) (node (lf 1360112928808026126) (lf 48934106488855) (lf 3547567) (lf 1360112928808026126)))) (node (node (node (lf 10134610055) (lf 12953395345) (lf 66526426882121) (lf 3457327)) (node (lf 7674566190327676371080) (lf 66524816023605) (lf 63229100089443) (lf 3285391)) (node (lf 981870491076804746) (lf 6912925767) (lf 132507057873101) (lf 1425454)) (node (lf 2751782921) (lf 7583965201) (lf 13872528070710125199448) (lf 2751782921))) (node (node (lf 900812294652559497) (lf 11289920815357093109778) (lf 51133398278219) (lf 3473729)) (node (lf 86321931657363) (lf 136902151184553) (lf 128108608643239) (lf 3219847)) (node (lf 990878240020267148) (lf 14564270279) (lf 1657395039200673872) (lf 133052584837166)) (node (lf 32438747488267) (lf 63227757748243) (lf 14020102025498824900668) (lf 32438747488267))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 6241869901) (lf 3539279)) (node (lf 118209782145159) (lf 12550750362) (lf 132506789404841) (lf 102264245534736)) (node (lf 105563922071704) (lf 129207314784459) (lf 134156727894226) (lf 138550948364346)) (node (lf 1053944578930204810) (lf 14564368595) (lf 1056881) (lf 1053944578930204810))) (node (node (lf 3154239499) (lf 1396146124410372118) (lf 1135028616763703500) (lf 3440993)) (node (lf 7969822190145161576584) (lf 35738222010401) (lf 1630362445917274154) (lf 117657945423896)) (node (lf 100617059377319) (lf 15906611405) (lf 139104664576213) (lf 128658296356966)) (node (lf 1360112928808026126) (lf 1540279456911376406) (lf 3293453) (lf 1360112928808026126))))) (node (node (node (node (lf 1204363) (lf 11745468561) (lf 14564384919) (lf 3391773)) (node (lf 95667176464522) (lf 101167352135830) (lf 1786070) (lf 3162467)) (node (lf 50031738707987) (lf 12953518240) (lf 129758144512170) (lf 136349643374616)) (node (lf 127004935774343) (lf 183623811153990) (lf 136905641074869) (lf 131957099724906))) (node (node (lf 13356032135) (lf 1080969475363537064) (lf 8120901657) (lf 3424567)) (node (lf 5570453523) (lf 136901614297269) (lf 15705358563) (lf 3482023)) (node (lf 51129237069837) (lf 118210990497927) (lf 139104396091597) (lf 1785946)) (node (lf 11342766217) (lf 132505178546321) (lf 136905641238713) (lf 11342766217))) (node (node (lf 5033517067) (lf 133603213615283) (lf 1558295504352788506) (lf 3195205)) (node (lf 954862087519248530) (lf 9150418326558640242840) (lf 127558852591782) (lf 3359103)) (node (lf 35736342732817) (lf 15638143177) (lf 64329148555347) (lf 126456051843126)) (node (lf 96218878664843) (lf 133605361361107) (lf 16980541676) (lf 96218878664843))) (node (node (lf 95118293082253) (lf 12416622741) (lf 6241820701) (lf 3473751)) (node (lf 31338296188951) (lf 68723839311931) (lf 136905372803241) (lf 128652524994576)) (node (lf 1482921) (lf 1679437) (lf 2007157) (lf 131954281152576)) (node (lf 1417387) (lf 16443449557) (lf 3227907) (lf 1417387)))) (node (node (node (lf 4764803079) (lf 16174669993) (lf 14430036119) (lf 3260709)) (node (lf 88520417992841) (lf 35737953558581) (lf 5973352481) (lf 3211625)) (node (lf 102814874558611) (lf 1679561) (lf 1941613) (lf 105563585773596)) (node (lf 127005875298439) (lf 1712209) (lf 1135041812513849524) (lf 136355548954736))) (node (node (lf 92919001325703) (lf 1080969475229286544) (lf 119311441666201) (lf 3506491)) (node (lf 10403111059) (lf 101717107875993) (lf 57731273482279) (lf 3424627)) (node (lf 121506840682651) (lf 126457260597382) (lf 1080994218401956012) (lf 1982578)) (node (lf 1908905) (lf 1728595) (lf 136905573990584) (lf 1908905))) (node (node (lf 13624254603) (lf 133602945163411) (lf 121510733439131) (lf 3162443)) (node (lf 47832446984199) (lf 1414163272303001642) (lf 62129454243913) (lf 3473791)) (node (lf 4362346521) (lf 1663051) (lf 1666395641519816754) (lf 138550679928886)) (node (lf 129204227498123) (lf 981902380739747986) (lf 8658067577) (lf 129204227498123))) (node (node (lf 774704907479523466) (lf 1499191) (lf 139103053766869) (lf 3391835)) (node (lf 101715631349909) (lf 68723570860061) (lf 1080992019110232232) (lf 138548129792016)) (node (lf 30239724216359) (lf 6241787981) (lf 68727597867061) (lf 136353804124246)) (node (lf 1941677) (lf 16443416725) (lf 3449251) (lf 1941677)))) (node (node (node (lf 10134560903) (lf 12953428113) (lf 5973401673) (lf 3359023)) (node (lf 14026940557) (lf 66524816023607) (lf 1585337443753263136) (lf 3506539)) (node (lf 120409073885339) (lf 1630279) (lf 68727060930605) (lf 131951865233436)) (node (lf 1035927981128999046) (lf 7583965257) (lf 66528306077753) (lf 1035927981128999046))) (node (node (lf 110512261177481) (lf 32439284424723) (lf 977398781112287384) (lf 3375425)) (node (lf 14161240211) (lf 136902151184565) (lf 1612345848116068390) (lf 3424633)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 13577380161132188991568) (lf 119858445107246)) (node (lf 32438747504683) (lf 63228026200147) (lf 68727329235005) (lf 32438747504683))) (node (node (lf 11476885643) (lf 1089973376486105234) (lf 990912328639266970) (lf 3408207)) (node (lf 118207768879239) (lf 102816351084699) (lf 13282160193960348811304) (lf 85771570872336)) (node (lf 106113677893777) (lf 6107521035) (lf 134706483716275) (lf 128655343566906)) (node (lf 129205167022219) (lf 6241820755) (lf 8658034801) (lf 129205167022219))) (node (node (lf 1140973579) (lf 1396146674501828646) (lf 139103053766813) (lf 3318163)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 59930564976683) (lf 100065759117336)) (node (lf 56628540203047) (lf 13758980237) (lf 139104933028083) (lf 131956025983066)) (node (lf 166029410254886) (lf 47834326425623) (lf 3383707) (lf 166029410254886)))) (node (node (node (lf 11208351879) (lf 16174817449) (lf 66526426882073) (lf 3506479)) (node (lf 1812127763) (lf 66524816023593) (lf 194620672491619) (lf 3375473)) (node (lf 981886983818403986) (lf 5839052807) (lf 132507057873069) (lf 1490998)) (node (lf 7046766631) (lf 7583965261) (lf 13872528070710125199416) (lf 7046766631))) (node (node (lf 1138699) (lf 102816619602099) (lf 50033349713947) (lf 3506497)) (node (lf 99516339658901) (lf 136902151184537) (lf 128108608413863) (lf 3375485)) (node (lf 990879889489035404) (lf 15638012103) (lf 16175177961) (lf 136351119769646)) (node (lf 58827831894059) (lf 63228026183699) (lf 14020102025498824769596) (lf 58827831894059))) (node (node (lf 9887797121271134789642) (lf 7852236853) (lf 8389369947) (lf 3162451)) (node (lf 819738705199775878) (lf 102816283967642) (lf 136904835915977) (lf 105562780467216)) (node (lf 105563922071696) (lf 129207314768011) (lf 134156727894194) (lf 117660629778496)) (node (lf 1417261) (lf 14832804051) (lf 8657969217) (lf 1417261))) (node (node (lf 3154239495) (lf 101717107957927) (lf 995415378645057692) (lf 3473761)) (node (lf 7969822190145161560200) (lf 1441222253865304120) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 96218610196615) (lf 14832738445) (lf 139104664576181) (lf 131956831289446)) (node (lf 11745452199) (lf 1540278906820018198) (lf 3490065) (lf 11745452199))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc523cbc399070d 0x1ae430d47998686 0x1e6e21387008c37 0x1b2431b479d899a) (w 0x1e3c21387048f3f 0x19062fa86408f43 0x1e6c3c147a3860a 0x1e9635c86b68f37)) (q (w 0x1ae435147a78c76 0x129426146a38d6e 0x1eae21783148f53 0x19f230bc6c90c2d) (w 0x1ade35b867d8d72 0x1ebe2d087ad8932 0x17323d8c4cd0b39 0x1ad23d9c5f70d8e))) (q (q (w 0x1b2436347b58d92 0x1ee62e686790f6f 0x1b2431547bb8932 0x1dfc1d186e48c57) (w 0x1ef61d186d88dcb 0x17c434647bf8e5a 0xa1a3e0c4b90d1b 0x1edc35a47c3834a)) (q (w 0x18923e2c5cd0f6f 0x6a427947b58f6a 0x1b1c364869e8f8f 0xc523e4c5cd0a7a) (w 0x1adc2d047cb8706 0x17fe34185fe8f9b 0xb723e7c1d30405 0x1f4e08087d1836a)))) (q (q (q (w 0x1f5606a81890511 0x17323ebc24d05b1 0x17d436946d18da2 0x74c39047d98b9a) (w 0x6fc0fc47db8e3a 0x1f7e38e87210fbb 0x12642cdc59b0a79 0x18dc33c869f060a)) (q (w 0x1f8e12880088fc3 0xbfa3f2c29704ed 0x9a42c847e785ce 0x9c19281948fd3) (w 0x1fb613082528fd7 0x16c23f7c51b0a85 0x15dc2b047f18862 0x1fd615a816a8fe7))) (q (q (w 0x1fde36086c30cf5 0x18fc3fcc6830d01 0x19623fec4970ff7 0x178439147ff8d4e) (w 0x196e341865a9003 0x18e22f7c5ef0c4d 0x2231cc6c10d86 0x22088c111022a)) (q (w 0x19b2401c10f0226 0x201e33c88058d92 0x18b22f9c5f30c5d 0x17cc33a462f8d86) (w 0x202640286be8be7 0x184c18685ed0c95 0x1b3636685cc9017 0x172a3ecc7d90c51))))) (q (q (q (q (w 0xaec3fa480d83de 0x10ae21587aa8feb 0x47a3d5c5f10c39 0x189208fc121000e) (w 0x1e9c2d041218d92 0x203e35c86648c4b 0x1ad4331c6c90cc5 0x187435386ce9023)) (q (w 0x204e0fd861d8b9a 0xa2a310c5f50c41 0x11cc18a48158316 0x206620c8730902f) (w 0x1b0240dc6630cf1 0x10c42d7481d8d86 0x20860d785ac903f 0x5aa411c20b02d5))) (q (q (w 0x19141864825840a 0x20a615d816a904f 0x17b60b185ed0c25 0x16ba309c0510405) (w 0x46c16e482b8aee 0x20be1058824905b 0xb62418c1e705b1 0x19e2419c2db00ae)) (q (w 0x1fec18148358c2e 0x20e60e98508906f 0x141a41dc5770abd 0x1b2432a483d894a) (w 0x19be361866e8cab 0x20fe2ea85cf0ed1 0x210639185db0e61 0x1cb2421c5770b55)))) (q (q (q (w 0x211639485dd09b2 0x1d32423c5d90e61 0x186c31348498bb2 0x189e0d7816a8c37) (w 0x80a425c18b098d 0xb9438d484d8316 0x1e7c363484f85ce 0xbdc363c5cd0606)) (q (w 0x74430982dc8f3f 0xfb409880c68c27 0x127439541318152 0x98c06348518e5e) (w 0x17742ec878e90a7 0x344125828690ab 0x21662f886a490af 0x216e39a84190e7d))) (q (q (w 0xb4a348c6c90d21 0xb1a364c2ef037e 0x1aba42ec16502d2 0x6940c946af8d72) (w 0x6d411882d890bf 0x218e13082da90c3 0xc02432c1e702d5 0x186c0fe48678c6e)) (q (w 0x21a635d85e28c37 0x21ae0b180010c12 0x167a0dcc1b90382 0x109c2d0486d8996) (w 0x21c62b4873090df 0x1cca356c6c30d59 0x178c000487190e2 0x207435045e38bca)))))) (q (q (q (q (q (w 0x1a862b385bc8bcb 0x1ed613d87b50b45 0x1c1a439c1e703b9 0x1bca43ac295052e) (w 0x17d431848778536 0x18c614d886e8beb 0x1afa437c1770971 0x164286462b8c56)) (q (w 0x154286487980ae 0xa5c182405380a6 0x21f62b3854e90f7 0x11fa2f8c5f10c79) (w 0x17c4352487f87d6 0x22062b385c88be3 0x1c8a441c3a30a79 0x1d40fc4885852e))) (q (q (w 0x11be2378816910f 0x220240bc2650b91 0x1a9c34a488988b2 0x223611c82d09117) (w 0x1a4a447c1bf09f9 0xf841e846938d86 0x15062a0852e9123 0xb3a449c50f0b95)) (q (w 0x136c2a148958bea 0x22660bb8276912f 0x197a44dc3eb0b95 0x12ca32fc6450d76) (w 0x1aec327489d8996 0x227e28885c08c9f 0x14ea450c29b0ed1 0x1ae434548a38a22)))) (q (q (q (w 0x1ae6177870e8d17 0x8ba452c3e50629 0x6bc27848a782d2 0x59416444f18a86) (w 0x22ae1ef83149153 0x16ac2d882690b1d 0x8b40b2822a915b 0x8b626585b08457)) (q (w 0x13ba457c2610585 0x22c62d585af0362 0x80a459c1af0b61 0x222c27e48b583aa) (w 0xa1c0d28194916f 0x17dc35f85c09173 0x443486448bef 0x6ac1634645861a))) (q (q (w 0x93414542c7860e 0x202e405816290d3 0xc5245dc3e70b89 0x17843b54037806e) (w 0xcf419648bd8ba6 0x20de41b8494917f 0x120624083130905 0x1aa2241c3a30931)) (q (w 0xfac2ae48c18d06 0x13ac21685aa9187 0x16ac0d885ae918b 0x36c06e8008918f) (w 0x232e12685649193 0x1682466c241050d 0x15a43dbc5cd0f6e 0x23463dc8494919f))))) (q (q (q (q (w 0x1104469c66f0d95 0x174c22f88d58b9a 0xd441ab864491af 0xd1419d84c686a3) (w 0x236e252855c91b3 0x23762ea82f70601 0x237e13285590b19 0x18962ed86250601)) (q (w 0x19b2470c37d0a61 0x13e22fbc4410bee 0x206c24c466d8a22 0x55418348e387fa) (w 0x1b3e36785cc91cb 0xa8418248e78d4e 0x150c0f788e091d3 0x1a54353867291c3))) (q (q (w 0x1a561aa84ff0882 0x168a353c26505b1 0x1eb626684270f5a 0x80a475c45f0889) (w 0x230434048ed8346 0x2306126855e8d03 0xe8626783a10a6d 0x14e2477c3990a75)) (q (w 0xe6424b48f189aa 0x5ac291859091e7 0x23de3ec827891eb 0x158232cc8e70cb1) (w 0x5aa47cc26904c2 0x19f424a48fb857a 0xe6429b46658cca 0x23f6030805c8cfb)))) (q (q (q (w 0x61447fc4dd0989 0x240e1ca84989203 0x121a482c4270929 0x116446849078876) (w 0x242e36585cc9213 0x243e360890d8d86 0x762488c46d11a1 0xcbc208491383d6)) (q (w 0x245e1578288922b 0x117c46849198306 0x1b0436186ca9237 0x247648785ba8d97) (w 0x16f2325c64b0619 0xc4c1b0491f8d7e 0x14cc0c388fe9243 0x18e42e0418782d6))) (q (q (w 0xb9c0a783010c73 0x19a6341866891ff 0x1b2e2e686cb0b81 0x762491c1d70fc5) (w 0x1b4a492c253000e 0x249e2e682d50bea 0x2376342864111b9 0x2342314c6430c51)) (q (w 0xbbc1684929829e 0x132c20985b09257 0x24be15885b0925b 0x14dc352c8e70d49) (w 0x1f163e287b091cf 0xa1c498c0230329 0x59c4984933850a 0xfe2498c285050e))))))) (q (q (q (q (q (q (w 0x13342594935863a 0x24e60d58288926f 0x138426281a50b61 0x13840c284c49277) (w 0x15ec121855e927b 0x19ec1cc8490927f 0x16ea360c6c10d86 0xcb22f2c5370bca)) (q (w 0x250626184c5004e 0x1f1e26187c70991 0xb4c316c90d0c59 0x250e26c85aa921b) (w 0x17124a2c7b90921 0xd3c28449478aee 0x6a42774949836a 0x16fa4a6c5b11297))) (q (q (w 0x90c2b0494f8ace 0x206c24849518af6 0x1924186481b87fa 0x254e24d855c8c93) (w 0x15742b282650b21 0x255e35b859c92ab 0xd424acc7b9092d 0xc321ddc3bb0762)) (q (w 0x1a0c33a465f8cbe 0x1a0e46e84948ceb 0x141c282805b06c1 0x18b631682d091bb) (w 0x234e2e688d30885 0x1e5a4adc4590921 0x2c4004495d863a 0x258626c854292bf)))) (q (q (q (w 0xa124b1c2950609 0x16ba4b2c2870046 0x2ac4294967855a 0x1ec62eb87b090a7) (w 0x18c2422c845108d 0x35448c46318bb2 0x120e2ee84829233 0x1e7a41bc5e1106d)) (q (w 0x17643d6479f8baa 0x1f862ed87e08f5b 0x22f4c5e90001 0x179c00045eb8bd6) (w 0x179e30481628003 0x58a304c60b02c5 0x183c0b1460b8c1a 0x58e30881628c1b))) (q (q (w 0x1732186c6470619 0x1b0c30345cd8da6 0x180632186008c0f 0x180a307c6bb0d0d) (w 0x1af430446038d76 0xc3635e830c8c13 0x182a000c6b30001 0x1a74306460b8d66)) (q (w 0x17ee33b85fa8c1b 0x19422fec6770bf9 0x19dc2f446118cee 0x190e33b86488bd3) (w 0x17aa30ac6350c29 0xf8446f45eb8c6a 0x15061bd85408c6b 0x246a323c5d50fcd))))) (q (q (q (q (w 0xcac1e746498ba6 0x195a328c0b90012 0x7bc29846578cde 0x24aa33bc4f10a63) (w 0xa043f64687820a 0x1ace337890a8d3b 0x157a35dc35511a9 0x76a35ec3cf0172)) (q (w 0x1ecc31b46c380ae 0x1f9e352853a8da7 0x188a46ac21f02d5 0x20441fd45e98bd2) (w 0x86446a46238b42 0x237e29384f09023 0x1592461c3df1185 0x150a48dc55f07c2))) (q (q (w 0xbd42f645318a62 0x41435984449257 0x1704404844492d3 0x20261778463020a) (w 0x254a4b5c5791285 0x18e41814953875e 0x25b605983ce8c73 0xe224b7c18f0511)) (q (w 0x1b4c18246598cb2 0x25ce10c816a92e3 0x15824bac2bb056a 0x25e61188977875e) (w 0x21a414381850591 0x6ee0dd880a92f7 0x18e2470c4d911c1 0x18e626c85430a1e)))) (q (q (q (w 0xb6a4bec5110fcd 0x20742df497f849a 0xefe1df83509303 0x188a4c1c90f0b7d) (w 0xa3418346238196 0x14441aa85f6930b 0x23ee15b88fa8bef 0x234a4c3c6d30601)) (q (w 0x143c29d49898772 0x26360f585329317 0x19bc223498f8a1a 0x188e14d8622888f) (w 0x1a6a223c4471215 0x79434dc5190c86 0x264606b800883cb 0x264e28b85151015))) (q (q (w 0x1a1a4cac5110a6d 0x13644a049978bea 0x266e2b385ae9333 0x17c618285f10a79) (w 0xc1a4cec2ab11c9 0x197c1e0499f8556 0xc8e00983229343 0x135a4d1c3991289)) (q (w 0x11ec18a44d78342 0x61448b49a588f2 0x22ee1f288ba922f 0x8844d3c21b02d5) (w 0x26ae26a853c9353 0x14624d6c4090f8d 0x136c26145198d32 0x99416d4699864a)))))) (q (q (q (q (q (w 0x26c61d78442935f 0x150a4d9c3250985 0xe1a19dc33f0676 0x2552191c3890646) (w 0x129428249b5894a 0x168c12e8572936f 0x15f41e2855c9373 0x26e64dc859c9377)) (q (w 0xe1a4dec57f0abd 0x17aa4dfc36f06d6 0xe2c1c380430022 0xff405083c29383) (w 0x270433049c387f2 0xfe41fe80a10786 0xd8e1ba83628143 0xf0e2ce84d70b41))) (q (q (w 0x141226bc21d02d5 0xd6a4e2c51d06ba 0x271e1c583870086 0x12523fbc7f70929) (w 0x272618087fb8ff6 0xe224e5c8c312a9 0xcfc26249cd869e 0x1fa449849cf8992)) (q (w 0xdcc46e49318b22 0x171a4e8c4a5136e 0xd1c3f749d38aae 0x15542e349d58686) (w 0x276608982dc93af 0x34c00449db83ae 0x275c46e49dd81ae 0x277e14f864693af)))) (q (q (q (w 0x25524f0c2e70d8d 0x1c1e749e3875e 0x16642df49e586c2 0x264c14f82fe93cf) (w 0x17042df856f0ada 0x14140e6853293d3 0x73416e49eb8a1a 0x145628a853693db)) (q (w 0x12a24f7c5270b95 0x146c3f788dd09b6 0x27ce126828493e3 0xc524fac8810f6d) (w 0x2632238c47508e2 0x11d6282850d06fa 0x16fc14685670b59 0x19ec320881d0602))) (q (q (w 0x18e41c784970d0a 0xe644ac463989b2 0x271c3278826931b 0x27e615f830693ef) (w 0x131426180270321 0xa24130825693f7 0x104c2d749fd8516 0xc04468828d13ff)) (q (w 0x10b421483149403 0x26ce26f89b29407 0x281623284150921 0x281e261833d1281) (w 0x282621a84330629 0x1e62505c41311a1 0x22b23ccc3e506f2 0x16ba456c31109ca))))) (q (q (q (q (w 0x148c2e54a0d8b1e 0x2846160816a941f 0x16c2509c5210629 0xb9c1814a15857e) (w 0x28662c285c8942f 0x95250dc5210b95 0xb6450ec2dd016a 0x194e2f58652943f)) (q (w 0xa2a510c4cb0985 0x12fc2084a238496 0x16c42d7828907c2 0x16ba512c2b301b2) (w 0x8fc16d4a27854e 0x28ae49d816a9453 0x16c2516c2b102d5 0x5aa517c4e70356))) (q (q (w 0x126c2834a318b0a 0x28d624d88dc9467 0xefa51bc4eb02d5 0x9445f43b7876e) (w 0x28e620284c2877f 0x289a51dc6af0d99 0x73416c4a278af6 0x24ec4fd4a3d849a)) (q (w 0x29061e68564947f 0x18e2521c46f128d 0x3544b7463985ce 0x26561cc899492df) (w 0x29162bd82470ac1 0xc2c1da865306b5 0x2841fc80430022 0x195433187970716)))) (q (q (q (w 0xe64248881b0cf2 0x10e2bb85c68023 0x1572185c5290b8d 0x6bc277435b8d7a) (w 0x194e17a886a876b 0x1af627384d90329 0x171a40dc5830629 0xacc51f4a478a46)) (q (w 0x1a0429d4a3f8b62 0x292e2b485be9493 0x11fa35bc6b70929 0x5cc25a4a4d8622) (w 0x152c13c417389a2 0x293e0ab830689a3 0x15c632186b10ae1 0x1fd2528c3731149))) (q (q (w 0x15c2529c307042e 0x157212fc25f07b2 0x295e1e28a558af2 0x97e2e0825f0b75) (w 0x146c4ea88bb0629 0x1e8e3d186849177 0x28fa455c3731155 0x190c3584a3f89b2)) (q (w 0x14dc340849894b3 0x130c1a387c694b7 0x255e4ab849894bb 0x297e27082c10b61) (w 0x14f2530c3130a5d 0xe8c2418a638d02 0x299e1dc83fa94cb 0xb4a534c7e305b5)))))))) (q (q (q (q (q (q (q (w 0x8c414242d38be6 0x29ae2c285ae8be7 0x171a536c57f0b91 0xaf42d84a6f8afe) (w 0x17142d2854294e3 0x7bc2e34a738a4e 0x29de1f3858e94eb 0x29242414a798b5a)) (q (w 0xe6429e44838746 0x144436085c09493 0x29ee0d784f28d83 0x29f62b7856d1325) (w 0x14f2116c22d0a79 0x1f1a53fc8590996 0x2cc0044a81894a 0x6d40fc40b38046))) (q (q (w 0x1a0e23686829507 0x20de17b846d106d 0xb7a542c2a10e99 0x109c3244a8783a6) (w 0x117c3fe8a169513 0x2a3636986469517 0x1d32547c3550889 0x13544c94a91884e)) (q (w 0xa844e444d389a6 0x9742df44d5884e 0xb724e4c2f10602 0x126c5104a93822e) (w 0xf9c1ee855c9443 0x2a5e0ea805c952b 0x2a5254cc1d305b9 0xf741e74a9b894a)))) (q (q (q (w 0x21ce4398202953b 0x125254fc1810989 0xf744b64aa188b2 0x25b61aa84fe87bb) (w 0xd82551c24705b1 0x2a96286850706ea 0xc1a4dcca591371 0x94416d4a59856a)) (q (w 0x4ec054813e954f 0x26dc252898e9553 0x2aae1a38314931f 0x2ab6123857b0abd) (w 0x19b2557c5950b75 0x2d416c4ab192a6 0x28c0dc4ab385ba 0x2ad60b682028147))) (q (q (w 0x1c2a55bc1490e15 0x18ac44f4ab985de 0x952315c2ef0d92 0x18840fc46c984ca) (w 0x94a55ec1b51577 0x2afe2b2855d04ca 0x642560c18b0511 0x2b0e26184c90352)) (q (w 0x51e17281470605 0x1412562c3251585 0x21aa489c50d1226 0x11fa0b8c17902e2) (w 0x17242e38ac786fa 0x2b2e11c82769593 0x1322566c2650b8d 0x1a12567c01f0042))))) (q (q (q (q (w 0x5b42f94abd957a 0x18842fa81f7059e 0x8cc17582ce8be7 0x2b4629585ca8467) (w 0x153a569c4bf0329 0x15dc4604ad5893a 0x1fb455585ac95af 0x2b6e29085c695b3)) (q (w 0xd6c56ec4490b91 0x15dc2ae8adb1406 0x291c0b54adb952a 0x2b6c2d788c704c2) (w 0x143256dc5770abe 0xd6a56fc50706ea 0x1ec36c4ae18802 0x2b9634f8a4895c7))) (q (q (w 0x7f2573c31d0715 0xd1c1da4ae98c3a 0x17741cc8a5a876b 0x204e0bb881294b7) (w 0x1cb24b1c5df12c5 0x7342854aeb94b6 0x10dc160816b0a4a 0x142e130830f06ba)) (q (w 0xf24285845113d5 0x16b43f68a9515b6 0x157c2ae80b9076a 0x1c9c22f87328a17) (w 0x15742858ae093d7 0x22fc561450b952a 0x2baa45fc1d90006 0x3d40a08ae18996)))) (q (q (q (w 0x63426480250036 0x98c45f81d50012 0x138421b816b048e 0x143c292830f0b52) (w 0x26dc4c7850d140e 0x2b6c200835b08a2 0x104c2af855d0172 0x16b2285c50b152a)) (q (w 0x5ac18a84eb0356 0x2b642868aad039a 0x10041ad89c508a2 0x157405c8a950a16) (w 0x147c283450b8abe 0xb7402c8360917f 0xc541e3850d15b3 0x9840b581cd15be))) (q (q (w 0x2e42d787ed118e 0x2bae2ae850b0abe 0xd84001832d1585 0x1574228835a95db) (w 0x2bc62ef879095df 0xc4457783c915b1 0x73456f850d15d6 0x16bc130816b0fda)) (q (w 0x157405c850b118e 0x52c38543c98abe 0x19f256cc7230a17 0x22542e6467d8bba) (w 0x172a575c2e7112b 0x1ca2577c50f08b2 0xfac2c64af3863a 0x2bde2e58af58b8e)))))) (q (q (q (q (q (w 0xa2a57cc1c502d5 0x1fa257dc18901aa 0x168257ec55f1236 0x9fc16246b78d6e) (w 0xcb257fc1a504c2 0xc743af4b01939e 0x2dc2b04b038ec6 0x148c57a8a0e960b)) (q (w 0x226e44d858c95eb 0x2c1e10181c910e5 0x724584c5230a0d 0x2c3613082d89617) (w 0x1c6a2c5c89b0b15 0xea238dc45f08c2 0x109c378489b8626 0x109c37f46f18e32))) (q (q (w 0xe743d647198ef2 0x2c3e130828a873b 0xe221cec14d0739 0x1a242504b118caa) (w 0xd541c34b138bda 0x2c5e0c4828a962b 0x1dea58cc39b0931 0x1c4e38d871308da)) (q (w 0x1baa58dc39b0dd9 0x299a375c6ef0ad2 0xdf429746658cca 0x17242e381d3163b) (w 0x2c861348b0d163f 0x1432591c1d31549 0x159c4bb4b2583a6 0x2c165828aa692ef)))) (q (q (q (w 0x1722593c5110e55 0xc1a58ec5c7163a 0x11b43854b219642 0x2cae04080089653) (w 0x14243954b2d8106 0x7e41c481b506aa 0x5aa597c71d00f6 0x8240b54b3183d6)) (q (w 0x11fa59ac20f1667 0xfac4d2837908de 0x2ce60e488be966f 0x16b42d783471295) (w 0xf9c188894c9297 0xaa4a6c94b0b1e 0x58a006c339001a 0x2340f1800d0bf6))) (q (q (w 0xc4444d400d8116 0xeac18783ac8bf7 0xeb62f089708757 0xb6a44dc4190f5d) (w 0x2cee13286a700ae 0xaa59ec4cd0a71 0x12641c58339001e 0x172a007c39b011a)) (q (w 0x2cdc2e5402b8a36 0x273459743398b8e 0x1a1433c86210caa 0x2b8c0a885e1092e) (w 0x82410c871d0e46 0x11641d386d9071e 0x25624e6c5290b96 0x52410c87230bc2))))) (q (q (q (q (w 0x273439384770e16 0xe3c29485cb08b2 0x19624e6c3a70db2 0x273419c4b2f86aa) (w 0x16142e349cd8a52 0x24a62f08928966f 0x53c59fc7a30929 0xadc37987230bc2)) (q (w 0x16b42098a09051a 0x14fc22c85850b56 0x2d0650c8b3706fa 0x5441cd85e10f75) (w 0x26a410f86d90e46 0x2d040b58a2f0826 0x158e2b1872e945f 0xc525a0c8510e51))) (q (q (w 0x14444734b43874e 0x280c54e48e78ba2 0x6c41a384f2953b 0x6fc27d45a98b52) (w 0xd1c19e87a8968b 0x1b3c3ff8796968f 0x175c29089b7069e 0x129454d873112aa)) (q (w 0x94c00389129693 0x5ac5a5c1850302 0x15742b2857b1246 0x4f43854b4d894a) (w 0x13745a584c4969f 0x263c0f5892302d6 0x2d2e25289b70a1a 0x1ad407d88770b3d)))) (q (q (q (w 0x10ec1b087b31692 0x12942ae8567062e 0x1c9a43bc7310bae 0x1cb443b8b49890a) (w 0x13740d881b3065a 0x60426289cf0996 0x16c252816b03b2 0x172c189895490ef)) (q (w 0xcb424289d106c2 0x5940e489fb067e 0x2ac058871f10ee 0x1405c8249049e) (w 0x21de02d8503094a 0x25525a8c1b10511 0xd8418986510b96 0x129402d850313a2))) (q (q (w 0x2ae609e8ab88ca3 0x249c3178101059e 0x2d440b581e91216 0x15f412987330b9e) (w 0xf1c2ae858107de 0x19441ae83151186 0xca401380251282 0x1c8443b80090656)) (q (w 0x16c0da8731094a 0x6bc4a046518462 0x734195832902d6 0x129432882470fc6) (w 0x141e7465180b6 0xf2c0044877865a 0xd7443b4b538656 0xf340044b55862a))))))) (q (q (q (q (q (q (w 0x2d54187832911ba 0x19442b2891b16a6 0x1946252850300b6 0x2d5e1e6835f0011) (w 0x68c0b549e593ca 0x15944aa82650a46 0xca44e789e50aba 0x2b7c2838311064a)) (q (w 0xcb25acc4a50ca2 0x13ca5adc005090a 0x61c4a08165117e 0x15f45ad80090656) (w 0xd7c1e3855d0b02 0x2b7c5ac83150a0e 0x2d3a5adc4a50ca2 0x1ecc35f85bb08c6))) (q (q (w 0x1ccc2b383ef0b9e 0xcb41e289bb0aba 0xd84001804f00b2 0xc544618b5b0e4e) (w 0x141c56f850f16b2 0x194639884a50ca2 0x26ec2ae85811695 0x1294189891b078a)) (q (w 0x90c57e82869697 0x2bf60b384f313f6 0x94c0c28b510989 0x2bf42c8816b0abe) (w 0x14742908955081a 0x75c1968b4b062a 0x7ac001800703aa 0x1294328850d136e)))) (q (q (q (w 0x2d2c5098954881b 0x26dc252832b16a6 0x14844aa4afd8ca2 0x21de252831510ee) (w 0xc4c4db853f131d 0xe5c1c989b89697 0x198c42c86b50a6e 0x1bcc20f83f90cce)) (q (w 0x6c41d783e301f6 0x1cb4279855d0bae 0x2d2c2d9851b0afa 0x9443b83d51536) (w 0x250419684cb0036 0x15142068afd0e4a 0x143c3988317094a 0x61a1c9c651136e))) (q (q (w 0xf1c2ae85810afa 0x271453d41878626 0x25041968187062a 0x194428689b703d6) (w 0xe4c2428393094a 0x1ccc2e786ce830f 0x27ec121855f0afe 0x7dc3d581a302d6)) (q (w 0x7ac39881d50e3a 0x194428681b5136e 0x61c4e7816d067e 0x170c22b433f894a) (w 0x15742b28955016a 0x107c3114393879a 0x2b407d86f307ab 0x9442b283af0166))))) (q (q (q (q (w 0x6140c0871f1226 0x1cb40b585d7034a 0x26dc0f5851b0afe 0xf8e2b384a50a1a) (w 0x107c31182870e3d 0x2cc05680fb0de6 0x1fa42e783af0172 0x159c1f1873312aa)) (q (w 0xcfc004839306b6 0xca41a089cf0e4a 0x61c188833d064a 0x12943988651136e) (w 0x14340f58a2a815b 0xcf419489e5136e 0x15ec2bc84a5061e 0x138459840b3815a))) (q (q (w 0x2d544a08adf136e 0x12945a980b3062a 0x2ce056857b0af2 0x138426280271699) (w 0x12944db81eb02d6 0x248c0ec4187815a 0x138426280270302 0xcfe05684a502d6)) (q (w 0x27ec013824f0011 0x265c32e4341898a 0x2ac09e87970e16 0x8c418b8009016a) (w 0x9414482528727 0x12fc2d38393000a 0x7340e487210682 0x2584396833f02ca)))) (q (q (q (w 0xdcc1ba83770e4e 0x61c1a7835d06e2 0x15ec2bc831515be 0x61e2528565015a) (w 0x16ec2de84591571 0x1ecc28781f10d7e 0x72439685070ba2 0x12940b283411672)) (q (w 0x2d405587211456 0x137c19480090fc6 0x2cc2b28187067a 0x2b425285670af6) (w 0x90c1e440b38e66 0xcfe25281878abe 0x244c5aa84511241 0xd06252855d160e))) (q (q (w 0x5ac1a0824d0791 0x9c4a084e1067e 0x2e40048329159e 0x2cc2ae855f16a6) (w 0x2b6a059c0ad094a 0x137c1964329894a 0x157454e85ab0812 0xd7c56f80070006)) (q (w 0xca405981cf0a1a 0x16c219fc4a5015a 0xd0626f89cf04fe 0xcfc2bc8315067a) (w 0x24f40b581cf15be 0x2b419480b30486 0x7bc0b5433f894a 0x2b7c18a833d1276)))))) (q (q (q (q (q (w 0x15ec12989230a0e 0x1c00184a50af2 0xcfc05683290166 0x2b4252833f0792) (w 0xc5419289e4867f 0x2cc001850d15be 0x246c2b280ad0652 0x13121bac4a5067e)) (q (w 0x5ac27083938346 0x157c2bd8375039e 0x2b419480b3067e 0x136c18a40ad894a) (w 0xc3c4c740b38a3a 0xcfe2bf80b309e6 0x90c2af891b0af6 0x73c4db8ac302d6))) (q (q (w 0x6a4001805b03aa 0x2b43d484a50992 0x2e40c6800886eb 0x2ab42ae855f03b2) (w 0x6340ec43e38af6 0x157c05c82470012 0x160419f440d8aba 0x140c0b583e3081a)) (q (w 0x129426481a903d6 0xcfe1ba80ad0f52 0x1c7430ec61d03ed 0x173c0da816d0c47) (w 0x10342bf87310e66 0x13241ba816907c6 0x1102328c4a5015a 0x10642ce465d88be)))) (q (q (q (w 0x1c9432e86710f4a 0x245ab83cb0e4e 0xebc2e78651031a 0x16042bf89550e66) (w 0xf8c20687310ace 0x132c25284c902d2 0xd3c1ba80ad0f52 0x6a4432833f136e)) (q (w 0x2b43d484a50992 0x1ecc34f8538867f 0x146c398872d0bae 0x2b43d484cb0652) (w 0x129419f85070a1e 0xf8e0f7853286eb 0xcfc283837515be 0x16409e440d894a))) (q (q (w 0x2bb40c68009009e 0xf1c39388090e16 0x98c2ae8721078a 0x16042e78243048e) (w 0x1cc40b588c31236 0x136426d88bf0166 0x6a41ba8733081a 0x2b7c05687a90992)) (q (w 0x141c287850d069e 0x246a1bac4a5067e 0x22fc059816b0492 0x2b43d484c90352) (w 0xdd4252833f0a0e 0xc442bc8a808167 0x255426f8314881b 0x15740b58523081a))))) (q (q (q (q (w 0x13240d480b90492 0x2b7c28380ad0f52 0x2cc1ba84a5067e 0x5a42bf853286eb) (w 0x246c18a84df11ea 0x2b7c05983750abe 0x13240d4833f0a0e 0x2b625280ad0f52)) (q (w 0x1064059c5b10e61 0x17643ca433f8826 0xab414243758ba6 0x178414a8970881b) (w 0x1f043674651829e 0xab42d8465d893a 0x106420d87068ccf 0x1bf621386fc8ce3))) (q (q (w 0x95a383c4270de5 0x1ea613285590172 0x1dba3e0c3af0ac9 0xa12338c6710dfa) (w 0x1a7c29b46fd84ca 0xa1405882568a6f 0x1064392476f8512 0x202606c87248fd3)) (q (w 0x21de01780d701f9 0x172c025838100e1 0x1caa47ac139027e 0x1f7c0fc83891292) (w 0x1c7436c8ae30736 0x24862ef87e69227 0x24f620985b10ce1 0x26024a0c1510db1)))) (q (q (q (w 0x192448587b705fa 0x224c29d494988be 0x1a7c4c7c4591303 0x265e1cc87b31346) (w 0x135a2c3c5870629 0x2fc07f49b7842e 0x8c42b3826c9373 0x4ac16885bf0176)) (q (w 0xbbc303862f103a 0x4ae2c483148177 0x181e50482b91371 0xc3c4f2c313086d) (w 0x15060f785409457 0x1c8a1eec40307b9 0x55452c44039282 0x27e60aa89f89503))) (q (q (w 0x228a50bc5d5142d 0x173c52548a38ba2 0x227e2e8889e9497 0x23ca54ec0dd162d) (w 0x5a457a48f38bba 0x23fe2e988fe9573 0x18aa4cac5dd1329 0x5a4590462b8ba2)) (q (w 0x20de0a5883695db 0x233a3e2c5d70f89 0x17442f248cf8b9e 0x268e2ee89a28bcb) (w 0x28924d5c5d71355 0x176426a4a258852 0x120e2ee848289ab 0x255a4e4c5d51391))))))))) (q (q (q (q (q (q (q (q (w 0x176c47449578bb2 0x21c001808891d3 0x2262ee83a0810f 0x2c121d0c5d31409) (w 0xc3c4f84a0584a2 0x2a2e2f08a8a93e3 0x278226ac14f09a9 0x175457549e18baa)) (q (w 0x18e62f0863895d7 0x1b1a4cbc5dd132d 0x7ac2974af585ca 0x246c2c8855e95fb) (w 0x27f60c489fc960b 0x12d258bc2b7060d 0xe6c3774b21893a 0x2d361cd86d69697))) (q (q (w 0x5aa5a7c39b0db1 0x2d4e1548b518546 0xa221d4c9e50751 0x62c4a549e5803a) (w 0x2d5e05b856496ab 0x13ca5aacb550511 0x16b25acc4c5139e 0x9941434b5b89b2)) (q (w 0x2b7c2994b5d8b5a 0x2c042644b5f8a0e 0x2d86057811c9603 0x56a01dc34b0075) (w 0x2bc16d4b63825e 0x2d9e36182da96cb 0x2c425b4c0d9050d 0x14a42e54b1186aa)))) (q (q (q (w 0x14a42c5830a96d7 0x2dbe0f582d896db 0x1e325b8c23f02d5 0x18ca5b9c7910ad2) (w 0x16408e460d8c1a 0x167a319cab305ba 0x6342544b75899a 0x2de63ea800896ef)) (q (w 0x2dc25bdc0830405 0xa1a5bec217043a 0x2dfe12689f30046 0x8c0c18b71050d) (w 0x2e0e08b870a9703 0x2c7457b8a610b19 0x129c19584c68b1b 0x160c1f285ae94c3))) (q (q (w 0x2d065a0854e970b 0x16c24f2c01f13c9 0x163a1a1c3450686 0x80a5c3c24d047e) (w 0x3643794b898312 0x16340f78af69717 0x2d7c0f78506971b 0x2e4606d8286971f)) (q (w 0x2dc25c9c18b0509 0x2e561438289030a 0x3825cbc1851601 0x199c14480ed080e) (w 0xc1c5b881af0346 0x243c5254b9985b6 0x25dc2df490f8b9e 0x1ecc33a86bf0886))))) (q (q (q (q (w 0x29e433349778da2 0x2825cec4e71737 0x2b439540a1863a 0x16c25d0c72f173f) (w 0x16725d1c5ad14ee 0x173c4c984d3083a 0x107c06587b4883b 0x8e413c441f8536)) (q (w 0x1ed61538a2c89a7 0xa225d2c2c30b5d 0x2aca5d3c2af02fa 0xaa40b54ba9838a) (w 0x171c29f85ac9757 0x9061208284975b 0x2ebe14480d502b5 0x86410f8a311759))) (q (q (w 0x2eb62bb85ac9463 0x28c610c88fb1461 0x1c25d8c5d912b1 0x2ece09f81390096) (w 0x1c2a5dac5d90f75 0x17642484bb7820a 0x20d40fc4bb9884e 0x2eee57187dc906b)) (q (w 0x1e0a5dec1770c39 0x1b3a5dfc74d02ee 0x91c4de4bc18ba2 0x2c260e68b08937b) (w 0x9f25e1c1b503ed 0x14ca5e2c09f046e 0x13845384bc78702 0x2cec5b2800894e3)))) (q (q (q (w 0x9a414282870046 0x159c4ff4bc984ca 0x1fe435f85bf092a 0x27fe36887b308da) (w 0x1f743a481770ef9 0x17545464bcb83f6 0x2740d68226951b 0x2f3614b8970844f)) (q (w 0x22a25e7c24d0ac1 0xb4c22248a982d2 0x2f46232864285a7 0x1452495c2f11255) (w 0x8340b5439f873e 0x228a5e9c2070a2b 0x2f563d9869f0732 0x2f5e23484650c95))) (q (q (w 0x240a5ecc35f0a19 0x11a45e84903884a 0x2f6e2a2876e97a3 0x2c4e2b4856f1625) (w 0x2f7626281af16b1 0x17b2557caaf0921 0xb6214cc2990522 0x43c0044bdf83a2)) (q (w 0x2f8e05289a097c3 0x20b25f2c9cf0629 0x2b3c196482d83ae 0x2a5a196c9cf0992) (w 0x4541af808100c2 0x2f9e1a78796952f 0x1c4214cc2990c95 0x279c4684be988da)))))) (q (q (q (q (q (w 0x1ecc43387b30d7e 0x279e1cc87ba90cf 0x142228cc60b0a31 0xc52305c51d06ba) (w 0x104c52d4beb806a 0x25625f6c5af0996 0x1c442368bef8736 0x2fce0d1819697e3)) (q (w 0x25625faca81105d 0x2fe61d18bf788da 0x2fee2bd82b70b5d 0x125a5fcc5d117f1) (w 0x21643fc853b15de 0x15825fec63d0c7e 0x2fb45d649b19362 0x2ffe50485b097db))) (q (q (w 0x3006160852709ce 0x18b2601c5770b91 0x17844c64c058472 0x30261cc87ac980f) (w 0x20f41e4850f0d41 0x17343208a008d43 0x8dc5e2862c9403 0x7da11bc5cd0c52)) (q (w 0x17343108a8d04e2 0x1a820fbcaeb0baa 0x10942484271894a 0x2f1658b816a8d43) (w 0x2252605c45f0b7d 0x2e41294895837e 0x12942be8be4981b 0x21f624d887c97cb)))) (q (q (q (w 0x1422607c35505a5 0x2d0a608c1e703de 0x253c50043a5874a 0x253e3d986bf0bc2) (w 0x9944a64a018bc2 0x9a42e3494b9296 0x304e06880089687 0xed641583b51759)) (q (w 0x2eb460183471349 0x5b425b4c159056 0x2f962908be4982f 0xacc26f84350b61) (w 0x242c34984fe9833 0x1a7c209822c9837 0x30761cc87b3132e 0x1dba447c355111d))) (q (q (w 0xa944dc4c1f82fa 0x136410989329843 0x17a411e4c23855a 0x1e5422f8778847b) (w 0x30961cd87ba8bd3 0x3092613c01901f5 0x30a645e88190282 0x3092615c3f1090d)) (q (w 0x7444ec4c2d917a 0x30a661486d893b3 0x4f2612c4191849 0x1c2a617c2dd03d2) (w 0x30c620c88bd1222 0x1cca619c1eb05b9 0x5040a987311862 0xc7432e87889863))))) (q (q (q (q (w 0x30a66188c28986b 0xc121e8c3d108ad 0x24ac1814c378526 0x1eec4ac841717ae) (w 0x1ecc31b8c370736 0x1b6445e81411873 0x30f638f81531877 0x1cca17cc60d05f1)) (q (w 0x30bc5b8460d987a 0x3b407882890352 0x3c615985af0b5a 0x30be48c8c2f02d5) (w 0x30f616e804d0279 0x2dfc22f89890e5d 0x44c08b80090e4e 0x224c4c8570202))) (q (q (w 0x2e1c0608c2f187a 0xacc42b823f01e2 0xacc45e898905b6 0x3c63998c290c1a) (w 0x253a292c5250a11 0xc74437460d85ee 0x2dee0e98b7a90df 0x504306c60d0e15)) (q (w 0x3c46148c2f917a 0x238a078c0f11652 0x238e18c8417072a 0x1cca614c35d1411) (w 0x2ca430640f181e2 0x149261ec8bd0282 0x282c2d74c3f839a 0x3c607887229417)))) (q (q (q (w 0x2ca436c85d317dd 0xd2c01c4c418e66 0x31060a08c409887 0xb72622c15902aa) (w 0x2cec0b54c4783ce 0x3c662280f09893 0x1b62625c4e1098d 0x30ec3994c399872)) (q (w 0x54c6174c3b8e46 0x1ccc07884591876 0x2cfa617c71f0e46 0x30bc3988419052e) (w 0x11640a087230e3e 0xb6a617c8bd01e2 0xfac5c34c3b825e 0x5041598a0a989b))) (q (q (w 0x30bc62688bd08b2 0x30b436c4a0b81e2 0xbdc38581530282 0x125433d881d1496) (w 0x1cbc50587310832 0x22f422c8141049a 0x3c43918733185e 0x57c61e8c309417)) (q (w 0x1ccc3918a0b1876 0x10da078cc4501e2 0x16b41f28a0b868e 0x117c4c14a4b8b5e) (w 0x21d454286f69307 0x21d445086fa950b 0x228606586f290eb 0x4bc50c8c0304a9))))))) (q (q (q (q (q (q (w 0xae42d74c2d821e 0x14840384c2f8b0a 0x1c05e81db027a 0x300c2e5825503d6) (w 0x214c05880fa9863 0x231c415858304aa 0x5ac61780330582 0x2b1c0214c3d985e)) (q (w 0xb0407d4c459806 0x231c0b54c4d8066 0x1542628c577189f 0x1cbc1dc8a3b9476) (w 0x314e2d785670e4e 0x26944f7c9ef0629 0x16bc2d8858309ca 0x1684444849498ab))) (q (q (w 0x18ec31f87a50ff2 0xabc152816a8c77 0x2f265e485c698af 0x1ada62bcc57050d) (w 0x171c2e5856708b2 0x30c661882da8d6f 0x2a4c23b81171432 0x143c5f64c5982be)) (q (w 0x113416e4bed8aee 0x287262dc1eb0b92 0x2aca50ec16903d6 0x161412a800703b6) (w 0x197262eca1d163a 0xb6262fc177063a 0x113416d4b6796ce 0x2fb43964c618b96)))) (q (q (q (w 0x316c61e8a2f01e6 0x3ce0a981410aee 0x28bc504852118b9 0x54c0798a1d187a) (w 0x104c4f3872c81e7 0x311c61e8a2f17db 0x2cdc02182550232 0x3ce0a9814101e6)) (q (w 0x105c20a846b1015 0x23cc147829305e6 0x1fe418283030932 0x14ec35586a90c82) (w 0x2dbc517872d0732 0x132c19f46ab8a1e 0x3cc3558c6098bb 0x54c391871f0e16))) (q (q (w 0xfc40a0848718b2 0x148450440f381e2 0x31963df87ba98c7 0x2daa633c7bf12b1) (w 0x11ba634cc47089a 0x31ae50c8c2f086a 0x1d9c1108c6902d6 0x3164636c5e10bba)) (q (w 0x3ce07880f31856 0x115c02d850303b5 0xb6c2e586351866 0x2a4c23b81170b92) (w 0x31c614b898698df 0xe645fecbfd0609 0x1c7c14b872d18e7 0x22244684c758e62))))) (q (q (q (q (w 0x1a9c4d44c778f6e 0x31e622682d70b92 0x18d62e4863508ad 0x16c31a8459167d) (w 0xa5c63c82dd03b6 0x1cc438f8b670832 0x18d663a85290a36 0x1c7c20c82970d6d)) (q (w 0x1c8c0a086350e62 0x21046158c6f02be 0xd8a079c0f101e6 0x224422b805b0a06) (w 0x45c2e48c030b96 0x1cb21b1ca9308ee 0x18d61598503983a 0x8fc35bc22102d5))) (q (q (w 0x18d428d852916ce 0x3540e5895e8c6b 0xd427580fb16e2 0xacc50483150b62) (w 0x11cc1f582dd018e 0x172c2e38c61089a 0xfc4159885706c6 0xd7c2844473966e)) (q (w 0x14f449684989123 0x18f431f88590ff2 0x11ca31ec3990606 0x215c1b1815f0c6a) (w 0xfc424380f30566 0xd8c0af8c6d01e2 0x215c07883f1090e 0x2bda239c0f30566)))) (q (q (q (w 0xb6c0b5824d1866 0x24b615782a50c6b 0x2a4e1448b810011 0x203454980d50011) (w 0x2a4e42b844d0236 0x163459fc1d70011 0x18d461989190442 0xb6c126823f15ee)) (q (w 0x2a4e42b8a9305ba 0x1e0a60ec9650011 0x3c23c1c793186a 0x11cc637815f1526) (w 0x1e4e0798c2b01e2 0x2a4e3c7841918ed 0xe64639889b0ed1 0x17245b585671526))) (q (q (w 0x210431a816b089a 0x1e4c15782a5051a 0x50407984731856 0x75c2c640f381e2) (w 0x117c35d447385ba 0x73439987270e56 0xf842c7855905b2 0xe400d8411075e)) (q (w 0x5a445e80fb0696 0x10c42d787f102ca 0x4b42438991090e 0x57c08b8113021e) (w 0x23bc34088f287c3 0xe6453188f28b1f 0x132c340c72d0c6b 0x1c4c3f881410436)))))) (q (q (q (q (q (w 0xf840a988bd090e 0x1e4e242872487c3 0x1b8a1f0c0f307c2 0x311a44dc6ef08be) (w 0xfbc42943e187c2 0xe6c3fe83049323 0x1ff645e87230db2 0x116409e4a6393d6)) (q (w 0x45c16e87fd03d2 0x3bc146814114c6 0x1e42077c15f07c2 0x1cca1f0c71705ee) (w 0x1ff6391860d8c1a 0x1ff23d1c7a311e5 0x1c9424287130282 0x3cc0778153117a))) (q (q (w 0x1ff65f786d881df 0x2842531c14113d6 0x22f45314a118572 0x2452531c0f30f26) (w 0x47400280d3016e 0x2a4c4d7816a9527 0x139c27284d91892 0x1fc42d784cb0d02)) (q (w 0x121c3898a110862 0xbdc4ff4681917a 0x1d7c3888a110ee2 0x54c45e8681090a) (w 0x3cc0a080ef14c6 0x1c7c5e6873081df 0x27fe0a086818e46 0xbdc4334a63917a)))) (q (q (q (w 0x219e39987310e16 0x121a077c0ef14c5 0xbe2531c0ef18b2 0x7ec12d81e10336) (w 0x1884182830303f2 0xe6c24b86850c82 0x78417c419b8db6 0xc0c0fc828f1867)) (q (w 0x19043108305186e 0x1b641cd84970d0a 0x2b8c2d982cb0336 0xb720cdc7230e3a) (w 0x13ac18a4c319862 0x148416087f1186b 0x30b45b78b6702d6 0x17242e585831862))) (q (q (w 0x57c092819b08b2 0x5045318431185e 0xe6c5d8419b81de 0xa7c14e8c3294c7) (w 0x1884182830303f2 0x66c4ff4c2d8c82 0x28745b7419b9002 0x34c0548c4c93ff)) (q (w 0x20cc16d811d02d6 0x10c46178485187a 0x11644ff85ca9863 0x1fc441584cb0c6a) (w 0x1c8c2188c73051a 0x1c94618821b0e5a 0x269a4ffc1530282 0x1d9c2188221185e))))) (q (q (q (q (w 0x27fc2f085dd0ebe 0x11ac233864a8ebf 0x1a06420868088cf 0x27fe38f8c710e61) (w 0x3bc0cd875f0d01 0x652077c0f30282 0x10c451280c1184e 0x1fc406c82890352)) (q (w 0x116424b419b8566 0x16bc0cd8b868ebf 0x1c945b4843102be 0x309e07782b301e6) (w 0x215c0af8363090d 0x31542774c318566 0xf4c20887eb097e 0x93414481a90336))) (q (q (w 0x10c406c87f102be 0x309c618848516d2 0x309e07782b310ae 0x1042079c0f30e49) (w 0x65451284bf07a6 0x6a44c880fb005a 0x1fc412685af0512 0x12145b4843101b2)) (q (w 0x215c613815301e6 0x7f21e9c0ef0566 0x27ac53141fd82da 0x289624287310db2) (w 0x2b8c1658c2d0b99 0x1cc438e85b3024a 0xf4c4208141144a 0x315a512c0f302be)))) (q (q (q (w 0x28943914c2796de 0x21043898866944b 0x86c3964867890a 0x2da462b828d18e6) (w 0x178a616c0d9049a 0xe142228441014a 0x315a618c07f00fa 0x5a45b64c3396e2)) (q (w 0x1cb41108c33187b 0x11846168bb10732 0x219c39887270e16 0x12141e988410282) (w 0x54c07780f301b2 0x7ea077c723144a 0xb8461b81f9001a 0x1eec2ff86410c42))) (q (q (w 0x3636885cd0d8e 0x2b8c38f86d90736 0x1c74390814101ca 0x1c2a079c5e101de) (w 0x50439083d395ea 0x3bc07985e102a6 0x119e2f6846681e7 0x1c82079c0f30e45)) (q (w 0x8c4316486781de 0x28960df89268c5b 0xe8c4908aef12b1 0x5044f087329243) (w 0x1cb45b58a2e95df 0x57c36c84771242 0x219c5778141090e 0x30b610d8a2e9243)))))))) (q (q (q (q (q (q (q (w 0x1c2c172863d0e5a 0x219c577892102a6 0x3ce07982b30282 0x1b62112c1af0449) (w 0x504398863d984a 0xf4a079c72501e6 0x1c840a080f302a6 0x3ce39185e101de)) (q (w 0xc140b6828d0511 0x12fc19743d383f6 0x1784072800c90cf 0x1fac433400d8736) (w 0x1ea412b8411000a 0x16bc5b4882b0352 0x36415982890fe2 0x10c4617800d0e3e))) (q (q (w 0x1c9c1cd8a8b0e66 0x36390871d090a 0x196c3fc85f9001d 0xb8c30f86090bfe) (w 0xc0c1e9825b053e 0x36436985e1060a 0x343988bcd0e3e 0x50407286d915c6)) (q (w 0x3bc390871d0bc2 0x26a4396400d81e6 0x18346038c2f001f 0x1c9c38584610bc2) (w 0x2da2072c4850862 0x27fc4c3828d0c5a 0x1c2c5db82e501ca 0x1c9c2f0800d02a6)))) (q (q (q (w 0x121407781410e42 0x16c2006c72301e6 0x2dbc0b540e589b2 0x3bc50e816a81df) (w 0x5ac0e68a1e81df 0x122411640f38652 0x30bc079422d8826 0x91c5b340f394be)) (q (w 0x16bc1bf8a0884b7 0xae44d78139026a 0x10cc62243d3817e 0xda422244339056) (w 0x117448589590cde 0x149c1bd822686d3 0x2824521852b0702 0xb721bdc82b086a))) (q (q (w 0x19c09d44898396 0xc002811c8bf3 0x18260e685068bff 0x3f407a83e910a5) (w 0x18365b882da87d3 0x28a448c8c4702d5 0x1fae4958bd68da7 0xfa2433c26502d5)) (q (w 0x3544b282890032 0x6bc53c892e87d3 0x248615981cb02d6 0x26be00180050245) (w 0x282401a85870b5d 0x11ec2e446078c0e 0x287615c85850c0e 0x282418a84e50b61))))) (q (q (q (q (w 0x29e627385b09453 0x4e2112c2250a85 0x28dc18a80c107d6 0x181c50485b10b5e) (w 0x2fc07a40c18566 0x24cc14180fc8c0f 0x160c18a8c190696 0xacc50485b10b5e)) (q (w 0x301e23d8ad095df 0x16c42d78a371035 0x206e1598a09185e 0x16c441581a90edd) (w 0x306605f88f4946f 0x2eb251bca3702d5 0xa1c14482570352 0x24032813701d6))) (q (q (w 0xacc51b816b1232 0x69c07a406588f6 0x2f4068816b0512 0x30543b7406580ca) (w 0x5a40b28c0715de 0x6430340eb8566 0x35448c828902d6 0x19615980648c0f)) (q (w 0x4440328a1d1831 0xacc075881b0c0e 0x18ec182406588ee 0x93462b40eb8bc2) (w 0x6456984108c0f 0xa2407e87a90352 0xacc3f88b690b5e 0x206e29180428c77)))) (q (q (q (w 0x18ee06c84310c75 0x2876152824316d1 0x15c251bc0bf01f1 0x20cc60e4ad3866e) (w 0x2a0e54182dc9833 0x110a30dc61b04f9 0x30761dc85511112 0x30603380690181)) (q (w 0x16ba5cbc4a5172d 0x2e1c5b44c25970e 0x10c4159819b0b5e 0xa241f486bc8337) (w 0x36415987f10336 0x148c1b085088d7b 0x30de2428c07039a 0x6960d881a50989))) (q (q (w 0xa4c14780cd0371 0x13645038a3e8373 0x1e7e0a5879e988b 0x1cb44d4821b04b5) (w 0x1432624c72b17aa 0x6d424d82dd08aa 0x5dc18e861d0972 0x1a3462480ad0e52)) (q (w 0x31143944c498d9e 0x12ac5ea8c5f0e5a 0x313639787250e56 0x5ac160803301e9) (w 0x9540e680bd0162 0x45c1e982db05ba 0xf4c3cf870a87a7 0x1c7c2f08c49189a)))))) (q (q (q (q (q (w 0x1ccc57183d38e4a 0xbfa624c4870e42 0x19042b780cd0ca6 0xa5c2e687b711ee) (w 0x8c4123816b0332 0x1c2c08b82db188e 0x106446788370e5e 0x1c7c3998731052e)) (q (w 0x312424387250e42 0x194e2f0807d00fe 0x1ccc1e984031871 0x121c39287210e3e) (w 0xf4e006871d0bc2 0xb745e681170a15 0x121c390871f0e62 0x173431081f9036a))) (q (q (w 0x1c7432983d30bc2 0x33c0dc43d3801a 0xb64118827d04ee 0x1734314861d036a) (w 0x4302810a8373 0x23ac085c0a50003 0x1b443cf86bb0cea 0x18161aa845f0bc2)) (q (w 0x95435546538382 0x1c2c60185cb0296 0x178408b844d0232 0x2c74600816a8d57) (w 0x31ac2bb804318b6 0x9540028b009803 0x1aac16d8c010956 0x5b4393872518d6)))) (q (q (q (w 0x2f32600c1770e52 0x30043988c6f0a16 0x1c9c39285e10372 0x52c07541b98e56) (w 0x31bc20c82970e16 0x2c407a450b8e62 0xcc1bd82550156 0x6e44f6816b0582)) (q (w 0x142c63586ab05b6 0x1c74392872715c6 0x172a12ac00d00ea 0x132c287833f12b6) (w 0x1fe434f853d11de 0xb0430f86170732 0x28bc0b581f90e5a 0x1aac16e89ed036a))) (q (q (w 0x1c9c0dc850b18d6 0x6e638f85e10e4a 0xdee59b8c63185d 0x1c7438f82550371) (w 0x52c0a886d68373 0x9565668af682a3 0x1aea0dcc9070371 0x143c22c84f912a6)) (q (w 0xd542bb80431806 0x28246178c4e8a17 0x15dc02185230a42 0x1b5e18e89368d57) (w 0x6e61e981b90e41 0xa2406a89210011 0xb740da861d02da 0x8fc3cf870b1312))))) (q (q (q (q (w 0x1c943998c19049a 0xf4e15988570bc2 0x1b4c4288b010e51 0x18742b4816d0a9e) (w 0x9340da872f0956 0x45c16d82dd0462 0x178436686af090e 0x1cc420c88370e16)) (q (w 0x1b4e399872507a6 0x734004891916e1 0x45c16d82dd0496 0x1c2c36989db090e) (w 0x1ccc3988419106e 0x17221e9c3d30e4a 0x15442b385c706fa 0x1c9c62983b91412))) (q (q (w 0x3064126872f0462 0x28ba2a8c2b310ae 0x1abc2a8850318d2 0x1c942f082b30d9a) (w 0x2dbc63084868a07 0x172a369c24d16ce 0x110c1188459184e 0x18723cfc3b9183a)) (q (w 0x6d4144883782da 0x1e7c08082dd125a 0x19d43348a670192 0x1e7e36686af0da2) (w 0xa7414f82f308cd 0x31dc36388d11206 0x1c9c637870b0296 0x1cbc3d986790f3e)))) (q (q (q (w 0x140c39884190da6 0x1542179c7250bc2 0x22233c6cd0d5e 0x119c1b183e9105a) (w 0xd8e39282b310ae 0x75c62b80d51825 0xfa63eb8a3d049a 0x1262233cbc915ed)) (q (w 0x1aa438587f90296 0x1c9c1cc88ef18de 0x143c28d872d0f3e 0x10641f4872f08ce) (w 0x1c9417983630e62 0x22179c3d30bc2 0xa3463b4363831e 0x140e51e860687a7))) (q (q (w 0xbce00682f30e39 0x1884329807f03f5 0x15462f085cd0c3a 0x1c82303c04103f1) (w 0x23aa0dcc1b905e6 0x188432986050c0e 0x1b442e681750cea 0xbce1aa85e10aa2)) (q (w 0x1cb428883990bc9 0x1c9c17987328c0b 0x2192179c71f090a 0x18740bb872914be) (w 0x142c6178a1f036a 0x1b3c445871f0862 0x142e24287270e56 0x122e22c848b13e9))))))) (q (q (q (q (q (q (w 0x2a0c03e807f0001 0x1aec2228101014a 0xa5c5e6814b0916 0x19d4310850b0e62) (w 0x1c842f086d10b9a 0x1c9c39583550e3e 0xbce39582f3090a 0x187425a81b51465)) (q (w 0x142e367868d02ee 0x1ca426c8a490e59 0x159c48e850f0a16 0x27ac3f885af0996) (w 0x121439987b30d3e 0x5dc394450b8862 0x2b4329c2770c0f 0x73416c8a1f0462))) (q (q (w 0xa3415c82c102d6 0x1734314871f0a16 0x1f94430861c8a17 0xc8a354c5cd0c52) (w 0x1534212848f076e 0x1cbc24f8569119e 0x24ac05686890c9a 0x5d40bb816f0e52)) (q (w 0xa5c5e682ff0d52 0x1904357850b0e62 0x1b442e686cd0cb6 0x13d438f83f10bc2) (w 0x5be24287270e66 0x287c39481b51779 0x10c4355837b01e6 0xe5435040f38e3e)))) (q (q (q (w 0x11141db84428647 0x23dc04f800086f7 0xb6c541823100fa 0x1cbc191837b0202) (w 0x5d40bb8729015a 0x1fe4310814b0916 0x17345e686a90cea 0xa5c39085e10da2)) (q (w 0xbcc0b780f30e62 0x1c9c39085e10e3e 0x67c435409f890a 0xbc417a807d00fe) (w 0x15a44878a830b3e 0x1cbc1468101014a 0x21a414484450e62 0x19d431086b50d7a))) (q (q (w 0x17343d9872d02da 0x2f542a886bb0da2 0xd5406c87210bc2 0x1ccc24289eb0e4e) (w 0x3e44c88b6881e7 0x10c4159819b0b5e 0x301c0b5416f81b2 0xa244c881a715de)) (q (w 0x16bc07c8b6901fa 0x36421882b3185e 0x21a40da883682eb 0x24040b5419b8fae) (w 0x1cb44288b6d0e52 0x309c47784f9047e 0x66c25584670a1e 0x1ecc367869f1116))))) (q (q (q (q (w 0x3cc0ba872b0bc2 0x1c9c390872b06aa 0x1822079c0d9090a 0xabc2a7816b0936) (w 0xa2c1448231047e 0xb74080837a8337 0x18740fd81b500fe 0x1094287819b02da)) (q (w 0x247433a86210d5e 0x1b442e686cd1292 0x1ccc0b788710e62 0x1cbc06c85e113d6) (w 0x5be242872707d2 0x1cb40cdc69f11dd 0x119c287851b0f66 0x3cc1f4816f02ea))) (q (q (w 0x17840dc8721013e 0x29e204fc00d0e3a 0x15ec2d740f38582 0x2820bac2b902df) (w 0x168a0cfc6550cc6 0x69e2f082970832 0x253a0dcc89d0b61 0x17843858b290296)) (q (w 0x31741fe42af8e66 0x178c0678013096e 0x6f4149828f0bce 0x19a4409861d151a) (w 0x8dc367868d0da2 0x4e2f082e702ee 0x154c05283b90219 0x1cbc24f8239180a)))) (q (q (q (w 0x179c138860f0c06 0xa4c14787290e56 0x4c0da81bd037e 0xb9c38f81f7151a) (w 0x1b3435787b30d7e 0x2a3414680138bc2 0x494399872503be 0x7dc0db8012819f)) (q (w 0x284439981250e3e 0x2a32009c725019e 0x1c7c0098731052e 0x28044ff40138e66) (w 0x4c594870b0296 0x4e2f0873305ce 0x28a43d98ae50e59 0x16bc2d885830996))) (q (q (w 0x8e451240cf9412 0x17e4397872b0202 0x250423b8c03141e 0x1c7c2f08c73090e) (w 0x14a42d38542821b 0x43439689cd0616 0x178460380cf051a 0x1ecc287819a821b)) (q (w 0x33c23d819b8b96 0x28bc3968a110bc2 0x52c57a40cf821a 0x1784067870b021b) (w 0x168435188ee819f 0x17242e585670a1e 0xa5c2f0848708ee 0x27ec39441bd8832)))))) (q (q (q (q (q (w 0x2d1430e849b095e 0x143c28d872b037e 0x8840d385c70996 0x1edc35a888b0ace) (w 0xa5c2f087b30d9e 0x6f439684190e3e 0x1c7c14b80eb1282 0x69e39887250832)) (q (w 0x159c3fc8aa10b91 0xb9418086250c7e 0x10640d3870b0296 0x4c0678731052e) (w 0x3438e85e10e3e 0x432009c09f0e4a 0x30a42d840cf8bc2 0x14f428784cb0a12))) (q (q (w 0xacc2f0839911de 0x16bc6148508821b 0x16fc2e085670a1e 0x16f4504899a834f) (w 0x4ea0dec50f0a3a 0x6f428484550182 0x43439681a708b2 0x25040da81bf0e56)) (q (w 0xabc15989e10be6 0x1afc34f85cd05ce 0x1c7404f87330f66 0x4c24385e1001a) (w 0xe842da841c8183 0x17841cc89a311de 0xe4428c410d8832 0x271a0d3c4910b82)))) (q (q (q (w 0x11a45e8848d0632 0x121c21d810d034e 0x6dc2f381630c9e 0xa7414f85f3037e) (w 0x106454689e1051a 0x1b443fc865b0b9a 0x1ecc35f86b50d3e 0x1cc42f0873305ce)) (q (w 0x27c392871d0182 0x19424340c18026 0x194067870a80cb 0xe145da40658596) (w 0xbf40df87df09fa 0x143c28d87b70e56 0x1cb42e485cb0ace 0xb2c243899708ee))) (q (q (w 0x188403287310832 0x1784367888b0b9a 0x1cb2086c0cf0e16 0x121c4cb84770056) (w 0xa342f981bf0e56 0x33c385810d05fe 0x190403287310832 0xfe2032c5e10b9a)) (q (w 0x1a7c331819f07ae 0xe6426680110a7a 0x1c72008c31d0832 0x27c392800d00ca) (w 0x1dd2009c0c10026 0x1fb2032c78b08be 0x3062ae855f0172 0x4362ae8c0d0abd))))) (q (q (q (q (w 0xf0439884210b39 0x127425786610086 0x29439485eb10a2 0x269435d8445139e) (w 0x172c24d856708b2 0x143c27f816d0b8e 0xd5430e807d00fe 0x1cac0df87df111e)) (q (w 0x188436886750596 0x222c3d986b50b9a 0x86c489419f8d9e 0x153a0deca2f0a36) (w 0x172c2b3847b146a 0x1cb4477850f0b8e 0x1aac3978239037a 0xb2c2f0863b0e3e))) (q (q (w 0x15fc4f841bd890a 0x244c4d283a71352 0x7de28d85c70b96 0xd42c582691371) (w 0x172c39489a5015a 0x104c4a084cd0b8e 0x265c3f0853d0a1e 0x7dc396839911de)) (q (w 0x1c2c0cf81bd0e62 0x196c1f882cb019e 0x1a7c2e686210da2 0x1c9c36686af0f66) (w 0x158a0cfc5e1090a 0xebc2a382310936 0xd5435d889509fe 0x159c367888b037e)))) (q (q (q (w 0x1c7c0db85f2837b 0xa5c14f89e9034e 0x207c39883230b32 0x6f4546828d04ba) (w 0x27ac17389830ace 0x190435f819f0e66 0x1b442e687b30ff2 0x178400984850e4e)) (q (w 0x3604f800d0e3a 0x237428283730b95 0x27e4e982d88027 0x115a0cfc57b0b59) (w 0x248c56f41a7875e 0x31142188a3e837b 0x36006872283ef 0x16b211bc3b30c89))) (w 0x112c2e5425d8aae 0x14ec50504e3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,12886327449),(7,12080783472),(8,316949224269467306751410520151),(9,1139540463869247706),(21,139104396075228),(27,954875282531164297),(29,1049431082355728518),(33,139104933011692),(41,129207784038539),(50,1135035763588415581),(67,11678122127),(68,1657386792527913033),(79,9335147005764091469994),(80,6937411062853300212682059015684176),(81,264934886324505957350729015302),(86,16309379303),(89,127557845844088),(93,69289741691828796242104658989269884954),(96,9003105606937009922230),(103,4362559517),(114,1121528813870317752),(117,9334597485234819104800),(119,8929291587603662274728),(120,1135009921240342615),(121,1121528812863299737),(133,3062420740409147867142),(134,9003105606937009897652),(136,120407060603014),(143,119859250954395),(144,3383607),(149,1139545409590984885),(152,121508115734677),(163,11806492703664504021009),(168,85771571175457),(177,222104838832168),(183,1121529912375050421),(184,31131758528153741401669642),(185,13208413748962376736809),(186,1121529912375025817),(195,9187577560622870315189),(205,139102985912433),(207,1121529913448792245),(210,127008761127081),(211,990912328102002771),(220,108208048306936699987705926),(221,264944558653512676857186967592),(222,73450914529229594131062918),(242,33853944816845430664527933),(251,9187564043226314031257),(254,1360178899841269774),(274,72846488431838485972091024),(275,4868293345967603203088656224075916),(277,131954281660560),(278,111230362711827299194085465),(281,11585118260682304167978),(283,284752506234715910802440798214),(286,34456525915544701164929030),(288,828762948898177171),(298,1139547061408858291),(301,8966171564952132108460),(302,9187573050975391776947),(303,63140926257734053179022696360545189960),(312,139104060399819),(332,36573105438660073663946796),(334,1139540463869247707),(355,9150454355355659141272),(361,27808651491857247890653210),(380,37478951172067865624117276),(390,216059672625224),(401,1585337445699518537),(404,1139547611231772903),(406,1040455773099180175),(412,139104060317896),(413,132506990485703),(415,127555697582167),(416,75264155684704996470218931),(417,136903225057464),(424,3357685765020355543046),(429,9003105606939157643476),(433,1040432130444902538),(436,576510785250131994),(442,16913465473),(445,104576326562183575138156550),(457,127558852821161),(462,4464621029224211488785),(463,13577380167729594302541),(464,1585335794150318160),(466,132505379938449),(468,8006850813222590808208),(469,16107839632),(470,4362534944),(474,9335174031211019157688),(477,3357699280217485934598),(479,119311374540951),(481,7627077366491404415415201427030088),(484,9187577560622870315190),(488,599229478014840648822615654546),(489,9334885737604961730592),(490,38690090862199362336251929),(494,119861331779735),(496,9298239962829606625341),(497,138554573168844),(513,12886081569),(518,1121502422369714342),(527,38690090808156164995727385),(533,119311441690777),(537,76473745663668571224637593),(547,576510785586020378),(567,139103053766856),(568,121510733349021),(569,5132063721132225531987548104245387),(570,9298240006267967611082),(576,138553297944732),(577,508966137426608145),(580,102815948292235),(616,93696068076206599713513494),(617,11437499272096421175318),(618,544986136809275417),(619,106114953085073),(632,9150670557827942711496),(641,8966176068551893524630),(650,98967791960209),(658,1058458625931321514),(664,9298244509318241714380),(667,15200693639618629533776),(672,15906717905),(696,36272091640008665385730100),(707,1121531011081502901),(710,76473708765688922161709228),(711,576522881958903840),(717,111225898316026437010325561),(724,131957033476281),(742,3539072),(754,37783212016548400826384464),(756,1135043460169924701),(757,224851335921670),(758,224853617901608),(759,3449143),(760,38689795660247138023440416),(762,3547451),(763,316950433158366403938015133756),(765,14295900304),(766,3318029),(767,119857237680263),(768,3547409),(770,8855000169112861999196),(771,126447528566823),(773,1085496717511073962),(774,842273747176325274),(775,3187043),(776,3318091),(777,102816082608267),(778,3350827),(779,3383599),(781,16624574905800796888285198),(784,3547439),(785,95666101895206),(787,15637840044),(788,3547447),(789,309519165923766777377276010522),(790,806214706070511642),(791,3416379),(792,1693419988129865753),(793,981896331747737756),(794,576522881690468384),(796,616566985867709920896671506464),(798,648588723206414368),(800,3547457),(801,222656742391880),(802,3099395317538511470598),(803,1441220604597854264),(804,68725584363552),(805,224306009833544),(808,4362526745),(809,11438017184404234190895),(810,3383631),(811,2842959),(812,70374113493006),(813,3514703),(814,4722884455657577693222),(815,186372858675272),(817,3383639),(818,316947410068982056475947171862),(819,1121523865061171383),(820,3514711),(822,13356005721448725102666),(823,3416411),(824,136353804386393),(826,3514715),(827,623996742093032377856596476104),(830,202317723697256),(832,136352328237088),(833,38690238310039066073366557),(835,11585118278274758623261),(837,3449191),(838,3481959),(840,3383659),(841,3416427),(842,3948044635120968810538),(844,1085494518957662409),(845,33853944816845430664527916),(846,837771247530205330),(849,3088753),(850,3022976),(851,134702725243050),(854,3416435),(855,3449203),(857,2842752),(859,132503232151697),(860,7084252354570109820987),(861,576519582350270546),(864,38690238422652148918190140),(865,1053937981860438171),(867,70373106745376),(868,1103514961828012178),(869,576529479028670524),(870,3440768),(871,3473536),(872,3506304),(875,13208413754460270772311),(882,1080990364070625361),(885,9298248963432396005392),(888,1116978479696125980),(894,1103483076057931942),(899,10201538649),(905,138553096110173),(908,1117012564556595289),(909,138548934844507),(943,1585388573459873824),(951,8929061902373466046630),(961,614091408131747426202198663206),(969,1794134),(971,183626025746502),(972,14832836817),(973,1117019161626460249),(974,8486186887577791701081),(976,1117024659184681049),(977,4722875440209435492384),(978,3449209),(979,3088705),(980,134704335896755),(981,3481903),(982,36574175471417936736157721),(983,38690090862199911957856288),(984,13872496542763753201752),(985,3383424),(986,136901614297260),(987,576527280542253112),(988,2891904),(989,70374650413088),(990,9664602193),(991,16107307089),(992,133605830836307),(993,824256599686439062),(994,544999334170386520),(995,9150666051479267770566),(996,70376328331344),(997,71334740879533037279838348),(998,13023977843319485694008),(999,1058448728514674830),(1000,12550619179),(1001,12549709851),(1002,828762948495417479),(1003,133603213631658),(1004,2547840),(1005,129204092354606),(1006,1360145915297783822),(1007,1360189353725091854),(1008,15200662114419358572576),(1009,1094477525801844870),(1011,70376328364112),(1012,14362288217),(1013,4612104892779514535976),(1014,837771247731761298),(1015,1139543212648366288),(1016,1121523864993988761),(1017,1139547611231568050),(1018,106115288629401),(1019,1715941832947073056),(1020,3514721),(1021,1445725855304843296),(1022,79173427888160),(1023,3481935),(1024,1572993),(1025,102814874558598),(1026,3383643),(1027,2892123),(1028,100615582834774),(1029,3099395317540793450536),(1030,16980345005),(1031,3449175),(1032,16174817460),(1033,576517380843626510),(1034,1040432131183337622),(1035,139102986346675),(1036,16643727447),(1037,1139547611231772845),(1038,3416445),(1039,1121530462063755417),(1040,136905573728425),(1041,106114953109676),(1042,106114953109672),(1043,213310893555784),(1044,869296444989079705),(1045,1139547611231617208),(1047,12953485487),(1048,12550815917),(1049,12550815883),(1050,194066956763150),(1052,1062978718233223343),(1053,1139547611231699122),(1054,1094504467595583658),(1055,136352327803005),(1056,16644571265),(1057,1139547611231748312),(1058,15637422182),(1059,2031745),(1060,136351656714294),(1061,1044962120432017583),(1062,1040432130981970062),(1063,1134992872366907451),(1064,133056611278947),(1065,116560246309013),(1066,16644964481),(1067,842274297670213779),(1068,3481969),(1069,1117010367009726510),(1070,1116994424628682904),(1071,1035929631336022183),(1073,102816753819802),(1074,12080996520),(1075,134702188298408),(1076,1094477526070509718),(1078,13873000952519625441336),(1079,13208332681419566800943),(1080,138555109056627),(1081,8633913992245169733770),(1082,1116998270905163831),(1083,65289927187896921448718471),(1084,129207784136843),(1085,11806492734451232464928),(1086,1666466567536140338),(1087,1103503419372044444),(1088,16980344949),(1089,1657395039200673809),(1090,105561236906039),(1091,166035852746794),(1092,16979501149),(1093,3481963),(1094,11585073225236054728730),(1095,13355929156955450859567),(1096,1062978719373934731),(1097,16980344941),(1098,4722848401019082522671),(1099,1085497268072218825),(1100,11437445227251558137903),(1101,1135026962529230864),(1103,14020088508102268911676),(1104,83568722632727),(1105,1657393389933256784),(1106,121510599164104),(1107,1080969475833266320),(1108,1116998273120706712),(1109,121510196502728),(1110,9298280542513911234761),(1111,7084382990303103352984),(1112,9187577558973267247304),(1113,136903694680233),(1114,1058442130840731787),(1115,1914089222441615402),(1116,69519986937908557633470598),(1117,1139543212648243404),(1118,16913006721),(1119,1085496717980573866),(1120,1099011914909311159),(1121,133605831188693),(1122,1121530462063894697),(1123,136905573990569),(1124,118209782145162),(1125,1094498968359362743),(1126,828762948898046099),(1128,70374918914080),(1129,576511335945879578),(1130,132504104632492),(1131,68725584314442),(1132,127007620407462),(1133,1099011915513651410),(1134,1062978719844090060),(1135,76473708761179823231574216),(1136,76171514199766513923891408),(1137,576508585958440982),(1138,106115221397657),(1139,563012083009781840),(1140,1441218405574377497),(1142,96218677321870),(1144,13577380165530571079721),(1145,193521630543904),(1146,76472675432724834878128272),(1147,576491542320398358),(1148,133604757151925),(1149,136902151184556),(1150,61057026490673648194666635),(1151,37782916774043986778587161),(1154,12987084355170455519257),(1156,121504625524768),(1157,3408000),(1158,576493741612023834),(1160,576529477686001693),(1161,12323785258080302121104),(1162,69521204589670402100478086),(1163,1040432130579177622),(1164,100616656593031),(1165,133605831123122),(1166,576529479565672540),(1167,15200693646216236204092),(1169,8966176068551625236614),(1170,56221766037669437796352171),(1171,576493191252230170),(1172,50583440990233),(1175,1121523865061089449),(1176,623996742240588306150480822446),(1177,8486331036855090659496),(1178,1540287703315832914),(1179,13208413754460270772294),(1180,100616656699542),(1181,1121523315976634537),(1182,1044952773643403353),(1183,1121529913046130869),(1184,9664208929),(1185,1121530463808970968),(1186,70374918914128),(1187,1139547611231781084),(1189,623997044361407791257462661287),(1190,623997044361407791257462669479),(1192,1121529911972389045),(1194,9298276039463033012434),(1195,4464634540574997348384),(1196,70374918848544),(1198,1504264404861640778),(1199,98416425255046),(1200,1121528814205984976),(1201,11806425149669825052697),(1202,101167352135815),(1203,1121530462130938039),(1204,4722780864068108902429),(1205,9187573055923462799573),(1206,1630361895557619754),(1207,1040432681274515591),(1208,70373106712608),(1209,132504104632488),(1210,132504104673433),(1211,601692661014597148005957599258),(1212,134156726722611),(1213,41210997066852412905024768521708699798),(1214,576529479364337744),(1215,133603213631642),(1216,13577943169910824640592),(1217,576529479565533244),(1218,12953321529),(1219,576496490458316832),(1221,1657454963591094352),(1222,70376328232992),(1223,13577943119332282966096),(1224,134702188167317),(1225,37783101318056363772248104),(1226,1657393389933256808),(1228,9187564043226314358984),(1230,106115154288793),(1231,106115154313369),(1232,34457559077345613054541842),(1233,7584055384),(1234,139103053611165),(1235,132503232118929),(1236,16174710929),(1237,1657391190909780009),(1238,74962256293718162583216328),(1239,119859250946183),(1240,104581086502245966033936410),(1241,1121523315976626377),(1242,76171477315286115515269330),(1243,12953485457),(1244,65288783476248604570755208),(1245,1139544311555875029),(1246,1139544311555645621),(1247,183624683593798),(1248,15090940898555117887506),(1249,846853145309220565352855535686),(1250,1085496717980950733),(1251,100957481266341228285886534),(1252,114859759342597481028821024),(1253,9298276039463033086162),(1254,139104395862189),(1255,127008761258150),(1256,8966180598543021744346),(1258,1139543212648243401),(1259,76473524271223837449412812),(1260,102816082534539),(1261,129205166907531),(1262,118207768879242),(1263,11806479223652350386217),(1264,68723839295520),(1265,9298276039463033012307),(1266,101167351849095),(1267,70376328200224),(1268,63144820487807105951007829197584867388),(1269,16913219677),(1270,129205167038618),(1271,1139543211641569480),(1273,1094477526137757862),(1274,9335043363591919697976),(1275,826975986097646090927729082438),(1276,136902150955161),(1277,8560329705972183711912),(1278,73146875099735434166681735),(1279,9150404786065225777184),(1281,136903762043084),(1282,134156727574675),(1283,1044962122311344342),(1284,136903761952921),(1285,1049458024551973016),(1286,76171514204260216671240372),(1287,139103993299117),(1288,136901614207129),(1289,1139541013624946888),(1290,1121523865061171353),(1291,1441220604597854240),(1292,139104932823221),(1293,139103993299149),(1294,1094492919233421465),(1295,1089973926376145066),(1296,127006881423459),(1297,842273746773524627),(1299,1121529912375042229),(1301,119311374590104),(1302,1121498024323219628),(1303,139104932995244),(1304,139104932995265),(1307,65288783476248604570755222),(1308,1044962122311344343),(1309,576524531696025650),(1310,1094503914618151085),(1312,1094498968963268755),(1313,9335174031210750632136),(1314,1121529911972421813),(1315,139104597401773),(1317,9187577548526832779416),(1318,995415378108162204),(1319,106115221397649),(1320,121510599155912),(1321,106113610752145),(1322,1121529913046376658),(1323,1121529913046393045),(1324,106115020095641),(1325,508966138500808736),(1326,9150666051479267909830),(1327,1121523315305160857),(1328,8634121186418619629703),(1329,66526627758097),(1330,4722875446808048566289),(1331,12618090910408166268950),(1332,1094477524124123270),(1333,1139547609419415733),(1334,139104530170037),(1335,139104530301109),(1336,1121523315305357481),(1337,76473745654662473696542925),(1338,16980541613),(1339,1135041812513890484),(1341,136355549880520),(1342,37783396502006285545832488),(1343,1914157943327957072),(1344,106115020071065),(1346,1116992773347090489),(1347,1058448728716075162),(1348,563016479981961241),(1349,4612095889978306289696),(1351,1558304301117038618),(1352,1116992769119141913),(1353,4665494015986939883255092139466890),(1354,133605831155925),(1355,8670956099179688108171),(1356,129205167055002),(1357,1094503917571219669),(1358,968374537145409671),(1359,1044962122311000233),(1361,133603213615274),(1362,1058470171877130378),(1363,133603213394067),(1364,990879889489027212),(1365,128107668996300),(1366,1121529913046163637),(1367,7708187197865530127494981037555792),(1368,896342341883292443312474710090),(1369,12550750355),(1370,96218677100583),(1371,10469253137),(1372,1139547061408850093),(1373,238047421874190),(1374,194075278303246),(1375,8966135548799832473746),(1376,1040432681274695830),(1377,8523413684433464967302),(1378,69823804979450584575099014),(1379,1067474622353146012),(1380,1139544860774793372),(1381,11437499272096421175334),(1383,127008760782983),(1384,139102986543277),(1385,297140974715045566830726447156),(1386,13651113095330943262770),(1387,9335174031210079281335),(1388,12886179873),(1389,1139547611231772898),(1390,139104597270739),(1391,129207784546474),(1392,1080992010922033184),(1393,9664061455),(1395,1504258906229702670),(1396,576486593645559822),(1397,562985691509047338),(1398,76473413397078220452782240),(1400,1135039056150757441),(1401,15435751495),(1403,1139547061408858292),(1404,842272098110234792),(1405,824256600088977543),(1406,1080994218401956011),(1407,1116998273120755879),(1408,1040455773099180166),(1409,1035945574924869696),(1410,9298276039463032750258),(1411,6862977020473640075402),(1412,1139539913509134509),(1413,1139539913509036205),(1414,102816753819818),(1415,833266548525547670),(1416,1860045476083662862),(1417,37783396502000237560561704),(1418,1504261105521393734),(1419,136902151151776),(1420,1585337443484434449),(1421,136349106503761),(1422,1139544862251368620),(1423,76473561182699992212930731),(1424,13208386729564038815782),(1425,8670987648018593210506),(1426,1058470170803527855),(1427,128651249983597),(1428,10470006877),(1429,788210208870621318),(1430,96217066512527),(1431,576519582283071502),(1432,130304208887976),(1433,132503232176296),(1434,16174710959),(1435,139104932954293),(1436,1085496717980590253),(1437,134702725243019),(1438,13577380165530571079783),(1439,1058448728246075526),(1440,111834567592453638510764082),(1441,139104060121269),(1443,1094503917571219657),(1444,1761370),(1445,138548129792081),(1446,85771571306524),(1447,1179729),(1448,869296445190406312),(1449,106115288719532),(1450,75264635363083714307678358),(1451,1094498966211616915),(1452,9150666051479267508390),(1453,1121530463808970936),(1454,9187523484988258820246),(1455,9298240006267967209642),(1456,981870491076845706),(1457,995384038738034832),(1458,102816283811987),(1459,1053945129088696492),(1460,968375087236792473),(1461,139104395952301),(1462,9335169527061702672557),(1464,842273747646120104),(1465,9298249016208954138736),(1466,113643749955257346237980728),(1467,1089995916138832007),(1468,6789226074074460078218),(1469,8670811983992216232071),(1470,869297544702091409),(1471,1094477526137757831),(1472,6899911046515666509959),(1473,120409073868828),(1474,1139547609755197624),(1475,9298262511619103187123),(1476,824254950485901447),(1477,118209782145048),(1478,9335169527061636006068),(1479,1135039063265132714),(1480,968375087236792467),(1481,1040432681274720431),(1482,8523238036351483216022),(1483,73450914551752539801723014),(1484,5050797892688501385405315809427590),(1485,623997044361371742119478616244),(1486,5111783787408689352836095596200105),(1487,16309346410),(1488,15503081578),(1489,9298280542513306992820),(1490,616567892008974100318041473176),(1491,824254950418882710),(1492,102816082665619),(1493,869296445190471852),(1494,1139547611231748280),(1495,55617339958289979032076423),(1496,66526628151328),(1497,66498447125093785481150608),(1498,66526359715872),(1499,85768014356507),(1500,1585333595462565913),(1501,1360166259484221487),(1503,9150620988537844391975),(1504,28455182449),(1505,166037731794982),(1506,1121502421631434912),(1507,1135039063398908045),(1508,1139540460647669941),(1509,91282533493058972573622286),(1510,576527277119430688),(1511,1099011913835569335),(1513,12081029265),(1514,70377133711467),(1515,224308761436232),(1516,1058470171944239243),(1517,6863017558368784269427),(1518,1117024664487215270),(1519,102816284008587),(1520,842259452384067718),(1521,34457559077345613054541851),(1522,76473598089726430331855014),(1523,183632065863750),(1524,963856090553622614),(1525,954875281457422473),(1526,131955959005216),(1527,70374918455313),(1528,64683287310063135778668561),(1529,126456052375686),(1530,106114617417881),(1531,576529477149130781),(1532,563012077976002577),(1533,1121529912375124149),(1534,76469280966058907665891360),(1535,1121523864255791257),(1537,139104933011676),(1538,4722884429816101527578),(1539,139101979648157),(1540,4464621029224211546137),(1541,14020102025498824761404),(1543,32342160285461448380203034),(1544,15772237997),(1545,824242854582894726),(1546,1139547611231355037),(1547,1612380482799722566),(1548,842274297670418578),(1549,576519582752784426),(1551,73146875104243433854066857),(1552,65288746582760457151651976),(1553,75264524651099022461124776),(1554,623997043402050974995499638963),(1557,1785943),(1558,139104932995217),(1559,1139547609419391129),(1560,117580801518802893183246351),(1561,6899906536868456636566),(1562,1121524414548639913),(1563,76473229028716674622398602),(1565,995398333932773533),(1566,1139547061408899245),(1567,1058458625931436205),(1568,138549270904976),(1569,1049431081818857606),(1571,12550774938),(1573,1121523314097201318),(1575,1121530462130831532),(1576,9335174031209408135340),(1581,9335151509912937783469),(1582,101162116915287),(1583,38689869460746877603864623),(1584,1139540462795186354),(1586,1080943083996774432),(1587,1080943083996807200),(1591,9335169514413695025309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082677,get4 s2082677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a14fc4610e1d 0x6bc4324013853a 0xabe5df8782853b 0x5645718bcb0e41) (w 0xbce2e68621060e 0x1164185ca8f0e55 0x287c35381010b92 0x2b8c0fc81b505ba)) (q (w 0x19bc179830702b2 0x342e686211216 0x2b9c39442f38e3a 0x1ffc0ac8ae30f7e) (w 0x1c9418383858d9e 0xece38e800d1462 0x6d422c8a19143d 0x2b8c3df81f912b2))) (q (q (w 0x28c4183814102b2 0x2c821dbc5cd0c42 0x1d143b984cb02ee 0x1cbc24287f10eea) (w 0x1c74366868b0766 0x18f415743b385e6 0xf065a48724855f 0xc1c0a08159055e)) (q (w 0x125455e82dc855f 0xaba1f4c459089a 0xbcc38e800d0766 0xbce2ee872c855f) (w 0x341d9c8471462 0x1c82157c2af083b 0x1ca438f81771596 0x119e36685ef0e5e)))) (q (q (q (w 0x5aa077c0ef15ed 0x119c42a848b96da 0xafc15d82b501de 0x1c7400682af051a) (w 0x1fc4437872481df 0x1cac24e84b50996 0x1c7c366868b02ee 0x239438a42af8e5e)) (q (w 0x1e1411c889505de 0x1d543a3877d0f02 0x13fc21f8552895f 0x1abc0df8239124e) (w 0x10fe48586930d9a 0xdec27f80a30a9d 0xd54148859708be 0x10fc3ad875d0642))) (q (q (w 0x242c349866f0d5e 0x12d40d0865d0666 0x5dc366868b093a 0x8e4438854e8147) (w 0x1e4a0d0c6cd0d5e 0x28c0d0875318be 0x1cbc38f872b093a 0x28e25782af08ce)) (q (w 0x29dc0b4826516cd 0x1caa0d0ca150b5a 0x1b3434581771642 0x132c39787290e3e) (w 0x13fa0d0c71d0342 0x19bc1aa84450fa6 0x1c6c24e890b0d26 0x317c1e0429191ca))))) (q (q (q (q (w 0x20c45b342918522 0x1d3c2b4854f0462 0x68424e82910e9a 0x28c39586cd0d5e) (w 0x1ca438e800d01de 0x79c50f40a38e5e 0x119c0d0c2b50fea 0x1c7400680a3051a)) (q (w 0xa462e987328147 0x25a2051c0ef0146 0x3be385872108c2 0xabe18381591775) (w 0x2b2c0b6848b16b1 0xa3415f82bb056a 0x28c2558721055e 0x1b342f7800d0e56))) (q (q (w 0x1c7c38e85cd0c42 0x21c443689fa8667 0xa3415f82bb0e62 0x34390871d055e) (w 0x173431087b30d6a 0xccc05184ab0e56 0x1fd45b68b8c855f 0xcce18382bf056a)) (q (w 0x1cac1aa8b4f0711 0xdee57186cf0ffe 0x2ed21dbc2bf076d 0x1cc4242839b0fd2) (w 0xedc21fc7270db2 0xccc0a0815906f6 0xcce157871d001a 0x340d0c1a1060d)))) (q (q (q (w 0xedc0ac837a876f 0xdee006871d055e 0x1dc20d0c1550341 0x1b8a233c6e117e2) (w 0x119c242871317de 0xedc0a0815901e2 0xccc1bd800d0342 0x10740d0c72f055e)) (q (w 0xdd40fb8790855f 0x12ac15785d30bba 0xc1a051c1a10146 0xd5407741a192ea) (w 0x2dd43c440ef8e56 0x10fa0fbc77d0f0e 0x5540ac80ef81de 0x3451881a10282))) (q (q (w 0x20ac20987ba8343 0x5643df80ef057e 0x244a077c14102aa 0xad40b5821703de) (w 0x18843ff83070576 0x68407785cd0d9e 0x341d9800d0146 0x5dc547877281df)) (q (w 0x2a3c3a241a184ee 0x17bc33781f70342 0x1ecc366890b0d6a 0xd2c01180f68343) (w 0x2d642d484f30322 0x159c2ab81a113f6 0x40422681310462 0xb7422c82d90b8e)))))) (q (q (q (q (q (w 0x86440681e703de 0xafc15d82b50fea 0x4c638e8307051a 0x68610c825b1021) (w 0x172c287853b0e59 0x1ecc4ac869f08b2 0x5640d087bf0282 0x3405180ef0262)) (q (w 0x10cc62d8b1c8263 0x7ea0fbc5770086 0x27e40fb42af8c42 0x4c40d08855057e) (w 0x3be051800d01de 0x4c6205840101f1 0x173431087df0e55 0xcce38e81f795c6))) (q (q (w 0xd2e148800d0446 0x174c3c8437b81de 0xc1c00643b38bba 0x345298332876f) (w 0xcce077837b0766 0x10763ac81bf0f0d 0x132c25884c70ef9 0x107429d853d09ee)) (q (w 0x5b41c4838b062e 0x18843ff81fb03f2 0x1ecc2e686cf0d3e 0x107657187bf0766) (w 0x341bd833302b2 0x32199c0ef0e3a 0x1c4c3fe437b8342 0x10ce1ba8467090a)))) (q (q (q (w 0x28e199837b0145 0x1cac3998bd50e59 0x3bc05183338766 0x3be10b816a8147) (w 0x211c36787ab0fbd 0x5645718a310e56 0x3438e80a3133e 0x59c0b4822886f7)) (q (w 0x267c0ac81f688cf 0x7de38e80a3001a 0x7da245c75f0b95 0x1b620fbc37b05e6) (w 0x7dc1a5437b956e 0xaac0ac83068697 0x12c600680a3095f 0x107225bc8830eb1))) (q (q (w 0x1c740fb834b0962 0x204411f8b6683ef 0x7dc00680a30432 0x46c2448b988697) (w 0x215c60c80d512be 0x9345c6441d8556 0xaac42b8c19083a 0x1cb220ec0d9090e)) (q (w 0x1fe42e5845911e6 0x7ec5b8861f03de 0xa1c144816d0346 0x5642338ae3083a) (w 0xaac38e83070282 0xd2c0fb800d0146 0x12c65948732883b 0x7ec30f87f9092e))))) (q (q (q (q (w 0x3c4404828902da 0x1efc571837b060e 0xd2c20e83b3095e 0xaac38e81f711ca) (w 0x2fba051c00d0146 0xdec39986d91652 0xd2e1cc872c83ef 0x14ec3a588130efd)) (q (w 0x6d426385090a1e 0xe2c0fc834f062e 0x196c31088590712 0x2b8c36885cd0d9e) (w 0x64446c438b8f7e 0x12a40ec88970006 0x112c237857f0a12 0x8642e585c702d6))) (q (q (w 0x107628d8013043e 0x1fe44238b4f092d 0x14240da81f90c3e 0x11642c4847f06e6) (w 0x8642e585c702d6 0x28c428d841d043e 0x107638e8ae30282 0x10740ac815503ed)) (q (w 0x28c1db815502b2 0x28c20e8291001a 0x341db815902aa 0x1c9c230870a83ef) (w 0x8a220ec48512b2 0x104c2e58a710a46 0x10fc4ac87bb08b2 0x121c392843b070a)))) (q (q (q (w 0x1efc0a0871d0146 0x50420e800d02b2 0x340ac87bf02aa 0xe161db81f705e6) (w 0x1eec42c822d0e59 0x10ec21f86cf12b2 0x1efc20e87bf090e 0x5040fb83850766)) (q (w 0x341db815902aa 0x7de006897502ab 0x8b62e3837310fd 0x1c7457187bf0cb1) (w 0x8a4608834f10aa 0x7dc15f82b5136e 0x28c00681550576 0x139454982da82ab))) (q (q (w 0x10c41328b3b09b2 0x121c0b5881f0fe2 0x3c439241f791ca 0x28c40fb8485060e) (w 0x2c6a0fbc21f0432 0x1a1424a84930bb2 0xe407d84131576 0x11fc08e830f16ca)) (q (w 0x6d416d8c610bfe 0x162413582650282 0x5ac22c86a71676 0x146c2e585c7060e) (w 0x88c10f821915c6 0x1c740aa81f711ca 0x1b621c2c00d0146 0x3c421943b794c6))))))) (q (q (q (q (q (q (w 0x7dc1c283070282 0x340aa822311ca 0x7de00682190fea 0x73460884550c65) (w 0xc1c0ac822913da 0x55400680a311ca 0x13b41c5438583ee 0x85c50f883d10be)) (q (w 0x21543fa81cd03de 0x7dc1c282bf056a 0x34051871d02aa 0x7343198c10856b) (w 0x107622a8c10870b 0x121c3f888550715 0x6d441a84988717 0x2eb450a8a1f0826))) (q (q (w 0x224a219c3070282 0x1c9420c848307d2 0x121439687310db2 0x1efc18381410866) (w 0xfa6179871d15c6 0x1c443b88bf90dc1 0x59c1f480f10eda 0x1214183814111ca)) (q (w 0x8740d781a30716 0x5540fb82b50576 0x55600680a30e3a 0x7de14389651825) (w 0xad61448baf12bd 0xe2e28d88670b8d 0x125c5a686870e41 0x1fe439387330ba6)))) (q (q (q (w 0x7ec30c861f0c5e 0xe2a1f4c71315c6 0x8b42e5438b8432 0xe2c11481ef1822) (w 0xa24118816d07d2 0x1c7424380d916d2 0x5640a088e50146 0x340aa82ab060e)) (q (w 0x1fe44238496845b 0x5b40fa838f0c3e 0x12a414281b5112e 0x11bc2bf82650a12) (w 0x171c0b584590896 0x28c428d80130b96 0x86418381410e3a 0x4c0ac8c408027))) (q (q (w 0xc1c0ac8ae311ca 0x3405181550556 0xe22009c22d0e3a 0x196c0ac8ae30f7e) (w 0xad40b681fb0c3e 0x3044448834f03ee 0x4c11481e703de 0x23940ac8ae3045a)) (q (w 0xaac051871d060e 0x5aa009c00d02aa 0x121c5b4823f070a 0x2dc420e89ec83eb) (w 0x215c47281f51832 0x55415580a30026 0x443984013801a 0x13d439687250e52))))) (q (q (q (q (w 0x121c50a843b10aa 0x3640768545172e 0x6bc0d182890ede 0xaac0518307043e) (w 0x554009891902ce 0x68c1444011801a 0x11ca051c2ab01b2 0x7d624380090236)) (q (w 0x28540fa80f11011 0x68c4f9828901da 0x28c183821f035e 0x59448c801110ae) (w 0x554155801302ce 0x15fc58e400d801a 0x20cc08e401182d2 0x292c2e4401385b6))) (q (q (w 0x1bca078c5850147 0x28e449d4155829e 0x85c10e8b5083eb 0x8b60ab830703ef) (w 0xb6c4198b61050d 0xad6183815b16fa 0x51637981450e15 0xc1c1c2c22302b5)) (q (w 0xa1c5b28c188717 0x2b1a20ecb7d07d3 0x259c2e485c70852 0x85c10e816b0b0a) (w 0xab4242830702b6 0x1cc421383d28867 0x172a1e9c6f3055a 0x216429d850f1212)))) (q (q (q (w 0x1bcc21384990cfe 0x10cc078443f801a 0x8740b5843f0e62 0x1cb40ad8399042e) (w 0xf4c006838b060e 0x340a281f3001a 0x109c3ad40f183e6 0x10fe09785ca8867)) (q (w 0xc1c0b581ef188e 0x7bc3df848a88e7 0x109c36a448b8432 0x125424b839b0dda) (w 0x7cc00683d28927 0x188432a891287a7 0x7bc24586850cf2 0xc1c0ab816b08e6))) (q (q (w 0x109c2668a6488e7 0x16c426387310e52 0x122e1448407081e 0x24f423b88930905) (w 0x68c0d7848b090e 0x1bcc408872d08e6 0xc1c0ab86d9001a 0x17c2fe816288e7)) (q (w 0x11c0f1819d06da 0x7e4046808b0712 0x1884300865503f6 0x109c24c86850cf2) (w 0x9642338a310e62 0x2b8c36c839b08e6 0x4941e9830702ae 0x7cc00686f301e2)))))) (q (q (q (q (q (w 0xc1c0fb86d8808f 0x1bcc0238141029a 0x11e39181f3001a 0x126202fc2a714d5) (w 0x85c36c408d8f7e 0x3bc44d40f182d6 0x10ec24c84950736 0x109c3ca419d8f72)) (q (w 0x1ee424941e38e12 0x78c22f822d03ef 0xa8c0f9800d033a 0x1c4c468419d855a) (w 0x10cc37c41fb8876 0x6dc34d85c0845b 0xcd41cc835507b2 0xda44c1890d0d7e))) (q (q (w 0xbbc3d9895912d2 0x1bc40f1822d176e 0x10ec38981f3001a 0x676156819d03f6) (w 0x1ee424c839b01e1 0x121438c41b78546 0x2fa43b841fb8ce2 0x6da116c713090a)) (q (w 0x7cc006819d03f6 0x534078419d855a 0xa8c0ce80f18de6 0x2d2a0cec1f3001a) (w 0x6de24c849508be 0x117c24943698f72 0x341b481e30f72 0x280c4b3436983e6)))) (q (q (q (w 0x16ec114851d0ace 0x1f7428781ef0e56 0x1ccc22f87211226 0x10ec0f9848715c6) (w 0x1954342862106d2 0xdb633d881d0cf2 0x199c10c88671845 0x27ac24b43d392ce)) (q (w 0x6dc20983d30f7e 0xda41b684338876 0x1b8c24286e086db 0x106c58c44738736) (w 0x341e086f30db2 0x55c1b687b903e6 0xdb60ce83070282 0x1ccc3968b2911e5))) (q (q (w 0x2ca420d89a2895f 0x3439986f30e5a 0x5aa27bc3c103e6 0x2edc399870b0176) (w 0x12bc33d871b0e42 0xe2c0ad821709ee 0x674183814106da 0x7ea05dc1f3001a)) (q (w 0x34209866706d2 0x143c241419d83e6 0x7cc36c872d1226 0x1a1433c86550c42) (w 0x87c0d7819d011a 0xaa41838141043a 0x45c30640bb8176 0x67623983f1090e))))) (q (q (q (q (w 0x126420983d303f5 0xf020cec219033a 0x311c1b4c1171856 0x340ad819d0452) (w 0xc1c05d841d03e6 0x124c22f81e2833b 0x340db843306db 0x55c15a43c183e6)) (q (w 0x340ce843b0782 0x67618380bb03e6 0xad6384841b0ee1 0x3bc15189730119) (w 0xa8c0f9800d03f6 0x6da046c19d055a 0x23407781b786da 0xab415181f3001a))) (q (q (w 0x1cc2046c7b9033a 0xda43e840ef9512 0x1264342862103f2 0x6760f9800d03f6) (w 0x1bcc36c848b0e59 0x1efc0ce843b090e 0x2e6c0f9800d15c6 0x68c0d7815b13e6)) (q (w 0xaa4183821d043e 0x7cc006808d02ce 0xaa4078408d8176 0x2340a083070546) (w 0x1e82046c1f3001a 0x2ee24a84970732 0x3c636c814d0de5 0x11e023808d0e45)))) (q (q (q (w 0x4d409d83ed0189 0x4ee4d1872c811b 0x4f20cec21d02b5 0x1c6458c436983da) (w 0x6de24981b71136 0x28321b6c37908f9 0x2e6c2778311068e 0xf061568933047e)) (q (w 0xf4e15481671739 0x24ca20eca751639 0x95a219c2850346 0x68c5b8425784ca) (w 0x1c9a239c2870512 0x16d429b44838c92 0x13343e289a30f66 0x2634396448b8732))) (q (q (w 0x12be5db82d08927 0x2332114c1ef0451 0x2b8c0fc44f781a2 0x1ba42888b3c89ff) (w 0x2b52285c6ef0dce 0x14663c6878716e6 0x303a29bc3a31145 0x144448e4547976e)) (q (w 0x154637288a28a9b 0x1db22b1c2fb008d 0xea2b4c7050836 0x7c45e3403b8366) (w 0x122608984888b13 0x7d22c5c5df1105 0x28c461e41f589c2 0x16761538b5c8b33)))))))) (q (q (q (q (q (q (q (w 0xc122d1c0b116c9 0x17441cf45a98bbe 0x16d62eb8b3c873f 0x30da191c5d90645) (w 0x28c41e945bd8912 0x178e2ec87ae87a7 0x260a2f3c5dd14c9 0x17843d145f38ba6)) (q (w 0x17f62e986828bf3 0x27a2301c5d9155d 0x174c60546098bbe 0x18762ee86348c33) (w 0x25f2312c5db1799 0x177c2c746358ba2 0x17f60a585fc8b1f 0x1dfa31dc39b0711))) (q (q (w 0x179a28cc78f0a32 0x1ec31d463d899a 0x79c0ed463b8dba 0x193e15183068c9b) (w 0x18aa32ccbab08e5 0x21943eb462b820a 0x1ec233dc64f0cc3 0x222dac5b50d46)) (q (w 0x62c5ac46838496 0x1a6e2b1871c8d0f 0x18aa350c167183d 0x1cac385872708c6) (w 0x18ae399872d0e42 0x1b5a351c4cd14b5 0x18f436c46a7893a 0x10643b6463d8e62)))) (q (q (q (w 0x201c54746a98f1e 0x1aae082846111e6 0xc1c5c682a90cf5 0x92c5c846bd8c9e) (w 0xa140ff82d88da7 0x220c28546d596e2 0x15443be450b899a 0x2e42285c50b0f0a)) (q (w 0x5543914551849e 0x1d440a786f88daf 0x93445c88688dc3 0x117c3fb86188dc7) (w 0x196c1cc8b148c33 0x72c30646e58da2 0x464004460d85ba 0x2f40a980f48dcf))) (q (q (w 0x1bbe0ea8bd88ddb 0x4d2378c3c50ac1 0x92c16f471182a6 0xa7c3b0471583a6) (w 0x1c665f08ad8853f 0x3da38dc24f1481 0x1c54004474582be 0x1d3e35d872a8e2b)) (q (w 0xd323afc8df0629 0x2eca01bc4e9006e 0x15c3eb44e982c2 0x2d605a8b568edb) (w 0x1dbe39389eb0615 0x1c6656c81130e31 0x1b7a3b8c8c308f9 0x5260a8870f0292))))) (q (q (q (q (w 0x1f020a8c3bd046d 0x7443942378462 0x1df60d5822e8e1f 0x1e0610181ab15f1) (w 0xb7a3c1c1170279 0x15f437842df83a2 0x1e161e585648afb 0x2e0c16d424f849e)) (q (w 0x2284392478d85ee 0x255445584748f27 0x7b403944759186 0x231c457855e80e7) (w 0x162c3a5479f8b5e 0x1364503458b8db6 0x1e8e47d83068db7 0x1d0a3d5c51b11b9))) (q (q (w 0x173c3c847af90ea 0x17443c745d78bae 0x1d3c39347c18b9e 0xdb23e8c3af0f8b) (w 0x1efc5d845fb8bf6 0x2a3a3eec7890fa7 0x285c39147df900a 0x2a3c166889e8fcb)) (q (w 0x222c33a86bf09fa 0x17445e086d10f66 0x1c0a166c3550a22 0x1cb23f4c765029e) (w 0x1cac39182e70d82 0x1fde2e984948d83 0x151a316c62d12ed 0xc4423e4547837e)))) (q (q (q (w 0x278439147fd861e 0x2ba240fc4031013 0x854006482d82ee 0x202440f86d7106b) (w 0x12941be8770906f 0x27242b8477193a2 0x20741ec8391072a 0x17cc32489590c82)) (q (w 0x191a1ecc5cd1216 0xd4419084b30b2e 0x1a2c083856d0646 0x17cc46b86410ff2) (w 0x173436886cd0c5a 0xd4617387310e52 0x3c22b8c49b1395 0x864111816b1502))) (q (q (w 0x230c4f14597843e 0xdb241ec4a70f8a 0x5ba1b6c8e112d6 0x1b620b7c81111f6) (w 0x25641cd88578446 0xde41be84f090bf 0xc1c4ba80f090c3 0x116442f81410446)) (q (w 0x245241bc5d3106e 0x24ba42fc0050162 0x217c3f6486b89ce 0xfac2b089670b5e) (w 0x20dc39947ed87be 0x1cb4166872a906f 0x21b641b8459059b 0x41617781050c59)))))) (q (q (q (q (q (w 0x268c2a6859511cd 0x1ddc3bc87750732 0x1f0422c886d0b2b 0xb9c3914775906e) (w 0x21d61918a7c90df 0x1cb443a89df0e45 0x173432085c10b7e 0x1b443fc890b103a)) (q (w 0x10844d5899290eb 0xe644d183230cfa 0xbac3b38763099a 0x1fe434f887505ce) (w 0x1cc43e086d10f66 0x1dd441b84590ee2 0x21d61e582528cfb 0xede0a08157076d))) (q (q (w 0x30440d588f902d5 0xebc1a783b7060e 0x120422c8443088a 0xede3e0890b0cde) (w 0x192c49b83210bd5 0x11d4210839f0936 0x1ca42458323099a 0x1fe422c8109020e)) (q (w 0x1a2c3d9869f0da2 0x1cb41db87c10d9a 0x1dd43b887fd0cfa 0x271a084c731106e) (w 0x58c3b986110636 0x143c28b856f13a2 0x17042df8309072e 0x207432d89df0c12)))) (q (q (q (w 0x173448586d10c82 0x1f0417384f508b2 0x1c9a0b1c7790eee 0x1dc443641098212) (w 0x159c43785be8613 0x242c40e87fd1162 0x42441b84590612 0x265418b8a208637)) (q (w 0x1a4442c8b1509f2 0xe6435f86c50caa 0xe5e1aa889f0a22 0x1d9a1cfc0b10d39) (w 0xc6c1dbc5d10baa 0x12ec2ae431b906e 0x2c9c39644758b56 0x157c15b887489f3))) (q (q (w 0x145e4b385af0aba 0x1ca440985630e3d 0xaf4459456f95c6 0x11640a08958857b) (w 0xaf4608816a8b7f 0xc542bd8373059a 0xc243fe88b10fda 0xc6c41b82cb08b2)) (q (w 0x42639987270212 0xd42166c5d70f29 0x15b419187231342 0x18b42f987f9020e) (w 0x21bc45e85450da2 0x1cc4282849b07e2 0xc2636b88d0820f 0x11643608215103d))))) (q (q (q (q (w 0x10e400683750826 0xc6e08483e50ffa 0x218408381630ec1 0x345fa831b0ee2) (w 0x294424084590872 0x11f41be83670ffa 0x1572083c10907ca 0x23842a184a70b4a)) (q (w 0xc6e1aa866c82c7 0x11f41be81630275 0x104c200879907ca 0x58e084810708b2) (w 0x125434286410fc9 0x22f420984590dae 0xc8e08481070862 0x7e430f87f90fed))) (q (q (w 0x3c4109871d15c6 0x4ec20984590446 0x58c28481b50646 0x29441be81070862) (w 0x104c22c87fd08fa 0x41e399810907ca 0x1c9c084cbb70615 0x4220b1c90b0cde)) (q (w 0x1d3a084c90b0cde 0x19bc1854323875e 0x210422c810886a3 0xa2c2ab8a748adb) (w 0x2e9c0c5868702d6 0xa2e0068a1d01b2 0x1cc431282430e3d 0x6b40b585610e46)))) (q (q (q (w 0x225c1a685290b86 0xebc4d2832509b6 0xe3c1cc87c50e5a 0x21042b6810712b2) (w 0x86c36c456d88b2 0x6bc2ebc16b0b83 0x15742e1857f0a86 0xe6c3e2872d075e)) (q (w 0x129c4ac838f0732 0x210408384590ada 0x834008816a8adb 0x1b5c0068215040e) (w 0x34c07b45f38806 0x81c0b54609817a 0x15b42f981068c23 0x26ec23f456d8e4e))) (q (q (w 0x17ce4e884a506fa 0x13c230fc30f1499 0x187c19cc51b0672 0x41c2f984590926) (w 0x104233ec8410c5b 0x109c38f8b8b13ae 0x1c8c39888d10c4a 0x124c28d833b1082)) (q (w 0x15fc0b5469d9082 0xc5422c869c8d83 0x15b433e847b08f2 0x26e4086467d820e) (w 0x129414585c30182 0x1a7c29e40c193a2 0x1cb41a587b3099a 0x85406087290e62))))))) (q (q (q (q (q (q (w 0xc5436b800d006a 0x100c56c847b08f2 0x15b433e81411082 0x2b22060c1070596) (w 0x1d9a2b6c4a71376 0x1fca33ec5dd0bc2 0x2b221cfc40b073e 0x11d4208469d87be)) (q (w 0xe7c2bb869d08eb 0x15dc2b682cb1056 0x1a76272841c8adb 0x15dc2d5856d134a) (w 0x10a2b6c1070182 0x187c2f988b10a36 0x19f424946c58aee 0x206c6288c2f0dae))) (q (q (w 0x15b436289a509ca 0x116406085770b56 0x211c0b140c1820e 0x17cc19c456d88b2) (w 0xce630f81070ada 0xdec52c820509ad 0x215408444d78282 0x58e42a81628213)) (q (w 0x18b22b6c1450c59 0x21542b6885509ae 0x15b226bc45902c6 0x21540b184d7001a) (w 0x58e06084590672 0x64226bc2130181 0x10442638023043e 0x10422b6c4db064a)))) (q (q (q (w 0x15942e180b10676 0x15b4253855d157e 0x116426b8323134a 0xb2c0b180c1020e) (w 0x3c2191c727108e 0x215405d833b8422 0x2394102882889af 0x21543d9867909ae)) (q (w 0x2b8c58886788adb 0x55c05d87dd0f7e 0x1c7400682c70282 0x1c9c00888550ada) (w 0x3040b184590646 0x8643604323820e 0x15b628d85c7043e 0x215422c87b909ad))) (q (q (w 0x135e083856d17ea 0xc1c163898b1685 0x4ec0a0848f0f42 0x1ecc33c869f0176) (w 0x116426b800d10aa 0x58c19181070ada 0x11c38e43238182 0xc8c109869a891f)) (q (w 0x319a26bc8470182 0x267422c833b0422 0x58c17d848f10aa 0x135c42a80c10646) (w 0xf7c1cf841082c7 0xdf426f84bb062a 0x5ac5238043094e 0x16ac4638517056e))))) (q (q (q (q (w 0x3040b185771056 0x2342060c1070596 0x304420841315b2 0x17cc430416388b2) (w 0x10ac18443238c3e 0x210423d841308b2 0x58e0b180c1020e 0x268c3b3814b0e2d)) (q (w 0x2a14182414b91a2 0x116419c81088613 0xce611180f08213 0x211c209845911a2) (w 0x11ec21581630182 0x4ec0608109020e 0x426060841308b2 0x1b443fc834b0921))) (q (q (w 0x116423f832310aa 0x3041f28413020e 0x22ec09d41638212 0x1164084816308f6) (w 0x1c9c0608413020e 0x12bc4bc84428213 0x201434285f5176e 0xf9456441638cf2)) (q (w 0x30408481070aee 0x4242168107134a 0x176c3b540c18182 0x1c2a083c83f0f2a) (w 0x42639186f30286 0x1aec34985671561 0x50e1aa890b0a9a 0xb32191c0c10e41)))) (q (q (q (w 0x50c39642cd8f82 0x47219dc7330e56 0x1744396439f8eda 0xf944708438891f) (w 0x91c57c44af8ffa 0x135e4ec8a688977 0x2a3c02080790215 0x195440283890882)) (q (w 0xd541cd84970cf2 0x145e39580418db2 0x12ee16e84bb05b5 0x22f409284590a2d) (w 0x2f8a2a6c0c10902 0x1cc43e2876f0842 0x18b640184d68843 0x100a2a6c2150a99))) (q (q (w 0x1c9c2a6c54d042a 0x242c33784208cab 0x25641c8839511a2 0x22f42a283f10843) (w 0x374434467d88b2 0x15c5f046c1831e 0x12ba362c7d712fe 0xf94218847d06f2)) (q (w 0x1b5a1b6c67d06da 0x19541b684af801a 0xdb4083883c86db 0x108c0f2465588b2) (w 0x1e2c381825f07b2 0x256435d881d066a 0x2320f2c90b11a2 0x40442f89a902c2)))))) (q (q (q (q (q (w 0x104c1d78a8f0aca 0x242c46881e50cde 0x22f425385350a8a 0x116400687230e56) (w 0xd9c3fe8aad0b26 0x1954191847d06fe 0xdb425388c30902 0x26a420141e58a9a)) (q (w 0x19541918aad03ca 0x796393836d094e 0x1b3c3ff82230c75 0xd540f282130e3a) (w 0x3043ae85cf0eae 0x5aa12fc0c10eb6 0x97a19acb67048e 0x97e0f282130342))) (q (q (w 0xa441b6c0f10a2d 0x88c4fc812508b2 0x794240825f0182 0x1d4c10981a084bf) (w 0x6860f280c104be 0xc6c2dd88f11625 0x201442c888b0d7e 0x17dc22082f50ce6)) (q (w 0x26520f2c51106aa 0x1fe434f86bf0c06 0xe6428886970d22 0x97c2b8831a84bf) (w 0x1d643ad81e5075e 0x11643ab875d0ea2 0x29820f2c107095a 0x794316818d14f6)))) (q (q (q (w 0x230c4d6895483cb 0x1b5c21041e583ca 0xfc400681070a8a 0x6843fe81e508b2) (w 0x228a0f2c0c10902 0xf661cc86910d3e 0x228c02287df0d3d 0x128434486150386)) (q (w 0xbd41ec866d09fa 0xd541cb85110732 0x1d5c3ae87510eb2 0x80a17ac1f3095a) (w 0x131c00e84e115f2 0x18b4195818d0822 0x1fa447943f1948a 0xae433c86950f0e))) (q (q (w 0x714221816b100a 0xb6c16c8101036a 0x155446385af0936 0x11641f883af0ab6) (w 0x1086201851687e3 0x2984270816b040e 0x108e092862d031a 0x108a220c1811895)) (q (w 0x22f41f88401148a 0xfc622c854505ea 0x108e195818d0991 0x116417a83f10c5a) (w 0x7940d080c10a8a 0xf6418d42f58902 0xc6e3ab875d0eb2 0x1d243c389630e05))))) (q (q (q (q (w 0x1a441ecc96d0eca 0x125434286790c82 0xb7404681b50282 0x126c45e80090226) (w 0x13e42c741138826 0x108604e842087e3 0x145e0928459025e 0x231c2d781690585)) (q (w 0x145e28b82da8a9b 0x155c026811308e9 0x2406f82470ab6 0x200c55382db05ba) (w 0xdfc21041138d8a 0x155c23e8c3b06f2 0x138416185af07d6 0x5c00e8023098e))) (q (q (w 0x22f40928a450822 0x126c18d86c10656 0x108622c800d0182 0x156c2aa854d16cd) (w 0xc6c360800d0842 0xf62210c0c10936 0xc2c08082dd036a 0x19e432088050d22)) (q (w 0x104c36b84950d0a 0x3408986c10842 0xbd424d831b117a 0x3040d0848103ca) (w 0x34370411388b2 0x1d443ac85110b1e 0x5aa18dc7570eba 0x200c53443d98912)))) (q (q (q (w 0x10442ac85168843 0x13243cf80230032 0x22f419586c1159e 0xf6421084590636) (w 0xdfc1bc800d03ea 0xc6e22c831b155a 0xc6c22c84130275 0xbd408988c308fa)) (q (w 0x68424080c103ca 0x50c3ac41138e4e 0x50e16687570eba 0xb7443181cb02d5) (w 0xc1c0d5880314d2 0x2401f81c283cb 0x108c34483cb0c2a 0x12840f088c312aa))) (q (q (w 0x97c33684fd0936 0x1d6c1aa8511072e 0x11643ab875d0eb2 0x70e0f984ad0a8a) (w 0x634263820b09e5 0x70e0e1862d0656 0x7940f0c15706d9 0x50c1668125001a)) (q (w 0x3040d087fd0386 0x796240811308b2 0xc1c0d5885d0669 0xb7462381da84bf) (w 0x1b04006825f025e 0x70c0a181e50006 0x120406084590ffa 0x1dea0a1c1130342))))))))) (q (q (q (q (q (q (q (q (w 0x116416681430b2a 0x11640f041438342 0x26dc1b641c3824a 0x70c18382b70766) (w 0x27e409284590766 0x44c0a187270387 0x44e0d084810182 0xebc16684590f89)) (q (w 0x44c25388c312aa 0x2bc43b541138342 0x11640d0833b076e 0x68424080c10386) (w 0x20e2089c7270226 0x5aa0a1c37d06e6 0x133429e41a1841e 0x1ecc34f83990e52))) (q (q (w 0x20bc3968731020e 0xfac2b08247166a 0x1dc40a1847d07be 0x194a083c3230226) (w 0x24a20e1c6cd0bde 0x2a140e186f71522 0x1d0c3d788988387 0x1b342f781c30ec6)) (q (w 0xfac2b082310387 0x34430847d07be 0x1ff408384590e3a 0x786089877106ea) (w 0xb742fd850109e1 0x91c163812f02ae 0xf7c1f588c30ac2 0x784430800d08fa)))) (q (q (q (w 0x1ff408383230902 0x8f20f0c1130ee2 0x111400580a706ae 0xb6c08088030886) (w 0x2e118854505e2 0x2a1400586d70601 0x19bc31b87330e46 0xdd448587b30386)) (q (w 0x30422c871d001a 0x1dc408383230902 0x50405d400b8226 0x9a44d840a7858e) (w 0xb6c16383070202 0x29a0f2c4591876 0x19bc3fc81e5048e 0x3422c890b0da2))) (q (q (w 0xc8c24081e10016 0x2f3a005c375020e 0x2ea053c3df07d6 0x100c57182af0d0a) (w 0x21a40b6801f044e 0x218461f840b0dc6 0x11640068c3b0e3a 0xde41ba87fd0902)) (q (w 0x2f3c23e837306fe 0x44c3b880a71262 0x2d4c60c401f849a 0x2f3c1e5801f147a) (w 0x2c12680a71262 0x44c19181070ee2 0xdf45e185088017 0x5dc3a5401f86e6))))) (q (q (q (q (w 0xa542fc41078efe 0x554249414f829e 0x231c59941e18e46 0x280c1ef83eb148a) (w 0x1c020f2c14308fa 0x7e00f81770ca2 0xfac52288c71749 0x7c38f423d87be)) (q (w 0x11f439185cd0c42 0x89200fc8bd047a 0x30fc1be8a450d6e 0x294450187990802) (w 0x794006871d003e 0x2c3b887210ffa 0x22c200fc0c10226 0x1ff423e8a0307d6))) (q (q (w 0x50c00681e083cb 0x22f4390801f03ca 0x1dc400580c108b2 0x30fc0b7401f8226) (w 0x291462740c186e6 0x30423e83df07d6 0x100452288d48183 0x5aa060c2190182)) (q (w 0x104c458857b057a 0x7941b98c3f0276 0x116400f83230182 0x44c3b887fd0016) (w 0x30620989a2803f 0x1ed45bf86d3167d 0xdf41b98509187e 0x2c19180a708fa)))) (q (q (q (w 0x2e393801f0226 0x2b6439186250e61 0x17cc005401f8e3e 0x5be14b85f88227) (w 0x1cb20f0c7b90175 0x7bc04f416f82de 0x138c008816b038a 0x6342118a6109b6)) (q (w 0x2a144b8409f8c5a 0x796420809f001a 0x89625389bd1669 0x10bc06b87d10821) (w 0x2104112832703c2 0x2c4d281e50c5a 0x89622c8323003e 0x210435d82370385))) (q (q (w 0x34253872b0e4e 0x11640f282250e3a 0x2c00f8323134a 0x81c4de85148387) (w 0x55204fc09f094e 0x70c201809f001a 0x2c00f8323134a 0x10bc3fd8308813f)) (q (w 0xeac201834d0826 0x5ac10681af035a 0xb64193851b048e 0x21040e9862d1072) (w 0x88430b84fe8387 0x6d4184816b0c6e 0x146c2e385090afe 0x5be0b7873083cb)))))) (q (q (q (q (q (w 0x7940b785f90e95 0x1c740068155150a 0x276c2de83610386 0x210423d8459013e) (w 0x2c00f8323134a 0x21540f0409f8e46 0x15fc163814102ab 0x294c1bd416f883a)) (q (w 0xf2c2ac80128387 0xb1c109825a83cb 0x5bc1c5885d070a 0x2c191809f08b2) (w 0x84c008882e82df 0x2c04f816f001a 0x896109809e82df 0x8de163821904b5))) (q (q (w 0x8dc61d82471021 0xc8c04f816f044a 0x5040ab81f6844b 0x8940088855058e) (w 0x2c04f816f08b2 0x3410287f483ef 0x27c0b781f711ca 0xb64123882e82df)) (q (w 0x168c48a41f783a6 0x4c21c85ff0796 0x171a112c57d05b6 0x56a11bc5570a02) (w 0x89412382c7136e 0x44c0fb800d0c3e 0x5bc0058323013e 0xb6412388228227)))) (q (q (q (w 0x14045a141f783a6 0xc1c1638225937a 0xa212dc2d91876 0x1004205834d0352) (w 0x8dc46e85c30aba 0x55c16e83ab010e 0xb1c1938031025e 0x96c12387e302d6)) (q (w 0x276c2b689a508f6 0x5bc08985bd03ee 0x340058323013e 0x5bc08985bd03ee) (w 0x27e04f83230016 0x8f2089c1ab0769 0x5be2bb8ac907ca 0x231c0b581ef0085))) (q (q (w 0xc8c0b78431185e 0x5be005809f0aee 0xf7c23a85ff01bd 0x2acc30f8ac91162) (w 0xadc15f8b3105ba 0xdf4501882b118e 0xc8c0b78a310b8e 0x5be005809f0aee)) (q (w 0x15dc501869d0b55 0x1404586816a83ef 0x23140fb8adb0a46 0x26942bb847b182a) (w 0xc8c04f816f0086 0xe7c4bf409f8016 0x1db44bf416f849e 0x8de360800903ef))))) (q (q (q (q (w 0x8245c98b4302d5 0xb242a88008847b 0x8f40068bc91066 0x1d7c2a186c109ba) (w 0xdf41bc80a7049a 0x96e126897a847b 0x29a412d80db0239 0x1b041458bc903ee)) (q (w 0x96e053847f06fa 0x8f412d84a702dd 0x29c005861f08fe 0x22a20b7c09f0646) (w 0x2a745bf81db001a 0x5bc36287d703ee 0x5be04f8323049a 0x232443481830dc5))) (q (q (w 0x14245e481d702d6 0x11fc1be83730286 0x27c51e80a70be6 0x89416441438016) (w 0x2dfc43485030306 0x50c36287d701ba 0x27c005816f0646 0x130421c841082df)) (q (w 0x93c51182ab094e 0x4c0f286d301b6 0x29c1268ac90c3e 0x1af410f867a814f) (w 0x2c0b780a71876 0x29e04f8323049a 0x1b1432780dd0cb1 0x29c51e81431876)))) (q (q (q (w 0x27c0b78323049a 0x2f3c1e58236814f 0xf7414341438aee 0x129c51e87b51056) (w 0x2b5c1268bcf0286 0x27c05383230aee 0x745c4400b8016 0x29e33483fc813f)) (q (w 0x186a0a1c7930e3d 0x15e4463416f82ee 0x1cac2a3872083cb 0x168c07041f78e4e) (w 0x2dc4143840d1702 0x896156821907a6 0x16ba11bc2690585 0x4fa11ec2a70dfa))) (q (q (w 0x7c409e425b934a 0x97e0d586a083e3 0xa2e001800701c1 0x191214bc3990931) (w 0x2582155c3d7014a 0x10644a242bd83de 0x25c09f42f18bb2 0xbd60e988ec812f)) (q (w 0x1112180c5db13e9 0x9c4608431b900e 0x27c07043238a46 0x184c13f8bde866b) (w 0xd5e32b83888677 0x1d9a1b6c2b1050d 0xa9414343738f2e 0x46608c848686f3))))))) (q (q (q (q (q (q (w 0x1cc21bfca0901e5 0xb941694385945e 0xb965868a1e85a7 0x1d021c4ca850f5d) (w 0xe2e5e587551026 0x23721cfc3b907fd 0x1c8a1b8c50506e2 0x6bc27643b592e2)) (q (w 0x25c442c859a876f 0x118c08243d38d9e 0xf5e33483fe820b 0xf76102820b0da9) (w 0xf965bd824716ed 0xefe14483bf0b61 0x1252206c8b70d9d 0x2004368441d88be))) (q (q (w 0x110e15d88e48843 0x1cb439386ab0e55 0x67a231c70b0e42 0x3421b419f856e) (w 0x11f6503893a88eb 0x8de2d582370b61 0x14442e887b3123d 0x12861cc86348903)) (q (w 0xb92260c3a3092d 0x138e0f381ef0086 0x13b60bb87d904ed 0xe8e1d1898f0981) (w 0x13060b485851639 0x1eda278cb4315ed 0x29dc07244fd8536 0x146c36144ff96b6)))) (q (q (q (w 0x140e5a18b0d10c6 0xf3a206c3550819 0x2de1ef844f016e 0xf3e27381ab1759) (w 0xf7e20a84170c95 0x2192227c63711d1 0x145e18385158356 0x1b422a3c5d317ed)) (q (w 0x153618e80a7814e 0x24e01a809304b5 0x12e212dc2e70d95 0x2a920bcc4a302f2) (w 0xab416644a3894a 0x104c0dc42cd9002 0x1274366854d0d16 0x200448541b9863a))) (q (q (w 0x154640083b48973 0x20041ba859910a9 0x156e11c89268aab 0x1cb439985370e55) (w 0xecc36788590db2 0x15b60d787ee8a6f 0x3d407c83491149 0x3ec04780f88ae3)) (q (w 0x15f60878134811f 0x309204bc09b012d 0x2e8c2778311068e 0x2cd204dc23f049a) (w 0x101c23a458f847e 0x16561aa8c1a88eb 0x172c22c88010295 0x1c457e8161011a))))) (q (q (q (q (w 0x104c1f38437061e 0x83c2d885ad1746 0xb5c0e2820d035e 0x1f3c417809f10ca) (w 0xa0c11f824b049a 0x1a0c06e80d513ca 0x45c09c408d8502 0x1ce04e807308ee)) (q (w 0x57404a84770f05 0x8aa039c21d00e6 0x158a04ac593070a 0x28c404fc71d05e6) (w 0x1cc2434095812a 0xc3c4f28165012a 0x4bc0ae40738686 0x7b416e85cb013a))) (q (q (w 0x8fc5be886503de 0x8a421f815a812b 0x52e5188c47060e 0x57625c86ad1681) (w 0x2540a583e78e5e 0x1cc0b580959612 0x16b45d184a90ace 0x9341188347098e)) (q (w 0x5c06e89e50506 0xa041a1808d004a 0x1a0c06a8311018a 0x252039c23f0496) (w 0x13ac26f816b0952 0x16bc2d88567170e 0x2794126823100e6 0xa041a1808d002e)))) (q (q (q (w 0x8fc34180d50622 0x2361d9856280e7 0x2560788b7d0dad 0x20042ee82250e59) (w 0x324379841b0a9a 0x1c9412680dd01aa 0x89634180dd0e52 0x27b423789a50239)) (q (w 0x2fb42d74347941e 0x1abc397854f0ace 0x13641a383b30d9a 0x138424d84ab02d6) (w 0x25411284c9098e 0x92c126823100e6 0x3541418281047e 0x1cca039c683004a))) (q (q (w 0x896395872d132a 0x14e21a3c7bf0a79 0x10fe396873309f2 0x16bc1de84070e49) (w 0x12d42b3856b02e2 0x22fc428854f0aa6 0x1ab434681df0e5e 0x200438e84b90d9e)) (q (w 0x5ac0e582190b1e 0x132c27384a90e52 0x8c45d184ff0e66 0xa04039803f047e) (w 0x14240ae403f849a 0x25842e380590ace 0x14a44e681cb0c1a 0xfc5188a2f02ca)))))) (q (q (q (q (q (w 0x1cc12682310e5e 0x280c50480e0807f 0x1cc141861282bb 0x3404a41718e3a) (w 0x11d20e5c17103e6 0xc0ae830f0626 0x8fc295862682bb 0x14ba1dec2810b62)) (q (w 0x7cc0ae83bd03de 0x92c039803f02e2 0x148461a816a877b 0x16c42e583bd141e) (w 0x8fc0ae85af0b06 0x92c039817103e6 0x187439643bd8502 0x16c426581cb08eb))) (q (q (w 0x7cc1de815d08b2 0x92c140803f02e2 0x6bc5d1415d80e6 0x9340ae823f0502) (w 0x72e20784c882e3 0x26c00184ab1602 0x1cc141824d02e2 0x26e0ae8281007e)) (q (w 0x1ccc396834b0bc9 0x121c20385af0ace 0x142428787130996 0x276c16e80590236) (w 0x5745d1809b03ae 0xa04039823f049a 0xf84181403f807e 0x27ac23a40738ece)))) (q (q (q (w 0x1ccc4f583f08137 0xb720aec72d0e46 0xc0e0eb817190f2 0xef614484ff0329) (w 0xf8615884e71745 0xab41ec81090aa1 0xf841de82b3051a 0x8fc126803f0006)) (q (w 0x62c4a643bd8b1e 0x8fc12686130676 0x8fc51682888677 0x2e544a543f1807e) (w 0x9341f8827f08eb 0x200402343f1807e 0x1a7c400843e896b 0x2e8c40084cb0f66))) (q (q (w 0x173221fc23f049a 0x2b8c1578733091e 0xc0c21f8b7d0e3a 0x9fc0ca8ba3097a) (w 0xc11f824d02da 0xef419d83f102ca 0xb3414683b4832b 0xacc15684890212)) (q (w 0xef41f881950512 0x11d41444195807e 0x9340b582b107c2 0xa22157c03f047e) (w 0x8641e0819506c6 0x92c12682ad007e 0x1a6a0cac20502ca 0x6560ca8375040a))))) (q (q (q (q (w 0x1cec39c84270d45 0x158c006873f0dea 0x1af4255814116b2 0x13c455c85550a1e) (w 0x8140b2827f055a 0x2bda125c24d0b32 0x92c0f78b7d0296 0x340b2823f049a)) (q (w 0x1ce20a5c195040a 0x158c39f873b0b6a 0x374012893d098e 0x2154006856712be) (w 0x1cd442d8664832b 0x158c39e88c90e6e 0x276c0ca85c908b2 0x163442a8c6f0a1e))) (q (q (w 0x32401f815b04aa 0x11cc0d181af16fa 0x87c0068095060e 0x9340b5820b0552) (w 0x158a04ac14b047e 0x1c720cac09506ea 0x141a0cac19507ba 0x2eac0ca424b83a6)) (q (w 0x254157814b047e 0x52e1f480958296 0x52c04a883116a5 0x84c10887d2812b) (w 0x116432781410297 0x121400541958b96 0x82c0ca882484ab 0x1574224835a832b)))) (q (q (q (w 0x1efc3f342a99186 0x143c10982110bb2 0x1cc4109872d032a 0xab61218378832b) (w 0x22d412184ab0d0d 0xa8c0c58b93047a 0x1abc2858518855f 0x2d7c36786cd10b2)) (q (w 0x1cc442a821103fe 0x90c5aa84a9032a 0x2b04118821304ca 0xa8c1028289050e) (w 0x1cb42668346859b 0x215439486cf10b2 0xcee10882130e62 0x67c1e380ed1415))) (q (q (w 0x67e2428951144e 0x15a449e8a7f1781 0x1e1a15ac3b3056a 0x8b40dc88590a7a) (w 0x1efc4ac872f0d9e 0x199c5af8a810996 0x104c11e81ff056a 0x1efc0cf84a90f76)) (q (w 0x8441518205090a 0x32419d82130766 0xad20cfc141059a 0x25643dd87131502) (w 0xa8c39687bd0766 0x6e60a082110426 0x12a40ff8b5f0a6d 0x102c2038951047a)))))))) (q (q (q (q (q (q (w 0x84c102819f0372 0x67e166833b0422 0x161420380ed0145 0x67c394405f80be) (w 0xb34151833b00be 0xc4c1be83d080bf 0x12ac24385090a66 0x654343820100aa)) (q (w 0x2411e82af00a2 0x8143ea80d901da 0x84c12082cd02ce 0x17c5c982430316) (w 0x179c5b940a38546 0x19c43df89570dd6 0x1b72076c4cb0e62 0x17d442c82d5096e))) (q (q (w 0x40424c86850cfe 0xc4c038813d0f7e 0x292c26f8413086e 0x171c1d980ed12ce) (w 0x212c26484cb0a02 0x27940128873036a 0x254070828b066a 0x8c41098241040a)) (q (w 0x2e4c121826304ca 0x50416680a302b6 0xa8c02f818b0422 0x1ff4024813c812b) (w 0x65427982af00a2 0x374425823d0012 0x254242840f080e 0x84413180a302b6)))) (q (q (q (w 0x62c5c982410426 0xa8c0b382cd00be 0x12641782a3060e 0x5ac38e821f0119) (w 0x12404f405f8092 0x86402f8a31011b 0x211c2b1405f811a 0x12438e805f012b)) (q (w 0x1c74518809480bf 0x1c741488562812b 0x25602480950092 0x292c5c2848508fd) (w 0x171c2e48a4f0a42 0xecc2c284c108ce 0xa8c024800d10aa 0x2c1a024c09500be))) (q (q (w 0x62c5808003159e 0x27e01f828880bf 0x273a051c169143d 0x27c14240e1831a) (w 0x3b60c182b1013f 0x20020c1cb930019 0x15dc2ae40498092 0x67e12a82a8832b)) (q (w 0x10720dcc2a509ed 0x12402342018ba6 0x1262ee8296808f 0x92a116c5d30c31) (w 0x2e442f424183de 0x92e0b485028173 0x17c2145c5d31221 0xc4401b42978bbe))))) (q (q (q (q (w 0x1ce4008072806f 0x2ff2151c5dd0915 0x175412d42a98bc2 0xabe2ee89e684b7) (w 0xe5a01bc3a7006d 0x1fe402442b588be 0x107a024c5a90c7e 0x1582166c177099a)) (q (w 0x2de16d85c9016e 0x3fa16ac11b05bd 0x21c01442df82be 0xcee442871e866b) (w 0xe641a3c8810bc5 0x1a421580f686b7 0xd5e1ab844486c7 0x41639081050e15))) (q (q (w 0x23203dc07b0dd1 0x2bcc1fc408d812a 0xd5423082d2812b 0x1c2c3908bb7037e) (w 0x1c7425a87270e56 0x118a169c485011a 0x85436c437995b2 0x7dc1cd871d06fb)) (q (w 0x2edc1aa82ef06ae 0x1cac399870b0e42 0x1cc20fbc7130e4e 0x28ba177c847120a) (w 0xbbc39689470a52 0x211c3d9435791e6 0xe9e046871e872f 0xd5c33c8c03072d)))) (q (q (q (w 0xd5e393870b08c2 0x58c2008bcf0e41 0x8b414685670b5e 0x1c9c23082010bfa) (w 0x23439182f7090a 0x21ac2eb41638e16 0x23cc24b872d0736 0x58c2098a270f72)) (q (w 0x1ccc07785d308c2 0x1c2c0a2825506ae 0x58e37984850e4e 0x174c17b8295130d) (w 0x204439642018e3e 0x8043918bfb11e6 0x1ccc077846102c6 0x1c2c0a2825506ae))) (q (q (w 0x1ee437984850e4e 0xd5c39985d30826 0x1bcc242814504aa 0x5141ab87330c92) (w 0x95424286f30e4e 0x2c8c02982f482c7 0x8061818b2280a7 0x150a116c53311b9)) (q (w 0x2b7c28e8371053a 0xbd60068162853b 0x121446e89bb07c5 0xa8447f43578626) (w 0x1ccc4f587310e42 0x7cc023800d0de6 0x83c38e4371890a 0x295c4dd824d06e2)))))) (q (q (q (q (w 0x147c0b5891b0a1e 0x121418988dd06ae 0x50409c810886e3 0x1c9c07787328213) (w 0xb5c08480ef8de6 0x5c60b88aa4872f 0x340b8821f072d 0x237428f816b00a6)) (q (w 0x2e41ab8371157e 0xc4412a8485015a 0x246c4dd8a950626 0xf142ae83ef14ae) (w 0x9c3c080fa86af 0x35c208801b0042 0xdc65f986128037 0x2e4006801b0012))) (q (q (w 0x2ec1c786768037 0xb1c36b40bb892e 0x27ac05d83978282 0x2afc3d986790036) (w 0xfbc52b83750626 0x12141ab83c50aba 0xc4448d80b91376 0xa843db401b952a)) (q (w 0x1bfc0fd87610173 0x78c05c876a83f7 0x17a40fd845f0e12 0x1b5c3d986790176) (w 0xc43940b986ea 0x10441978021004e 0x93405c800d01b2 0xc4c188801b011a)))) (q (q (q (w 0x159c48d8a57152a 0x12141ab83c50aba 0x2ccc5ac401b9376 0x295c06c818b122e) (w 0xb12010c01b001a 0x21cc042808f0362 0x14c423140b9898a 0xe40a081530132)) (q (w 0x12fc57f80fb01f2 0x2c420880b90302 0x108c0108abf000e 0x2a541898311001a) (w 0x15741f78a571236 0x26ec2428357078a 0x12c09f40218036 0x3ba025c123023e))) (q (q (w 0x1b5c4dd848514ae 0x87407840218042 0xdd410f81e10133 0x5ac1b481628173) (w 0x295c12a89eb0172 0x26ec242855d07de 0x840468abf016a 0x20bc00640b9878a)) (q (w 0xc2a010c0210172 0x74422f82dd0202 0x1b4433a87330fc6 0x295c211872706ea) (w 0x8400d848506ae 0x104205cc9bb1236 0x2ee19584c90046 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,133605495619799),(6,1425561),(7,12080783472),(8,1139544312495554741),(9,981887535050621074),(13,8966153571996381388980),(15,136352328237212),(16,8966135551550423515316),(21,139104396075228),(27,72845750544066088493457553),(29,128103306305670),(31,1121499123834839191),(32,356565420888434800275772145692),(33,139104933011692),(35,12281446447),(36,508955140767023136),(37,66498963696978243997565074),(41,8670987648018593210537),(47,69823804974938738677637293),(50,1135035763588415581),(57,96723363809152957745594400),(61,1080943082922696719),(67,11678122127),(68,1657386792527913033),(70,1581239),(71,65288783350142316842197135),(73,76470461755878146426675337),(74,1540357522304196690),(75,990906827523915921),(76,106114214723617),(77,1135039062123282464),(79,1121499123901980838),(80,6937411062853300212682059015684176),(81,1089973926376087722),(83,576509136654090262),(86,16309379303),(89,127557845844088),(90,133605830647955),(91,9335151513211137122482),(92,8966135551550423466159),(93,8523413694331284504711),(96,14563549276),(103,4362559517),(112,1040455772226838663),(114,1121528813870317752),(117,9334597485234819104800),(118,1121499123834757255),(119,1135043460170186784),(120,10201727009),(121,1121528812863299737),(130,8965955375124030922843),(131,8855473083357954695207),(132,8117432168233254944801),(133,3062420740409147867142),(134,9003105606937009897652),(136,120407060603014),(137,9335174031211019157673),(140,117660294799507),(144,3383607),(149,1139545409590984885),(152,7933050312382290796692),(157,16106881112),(161,117659959230487),(162,10470228001),(163,11806492703664504021009),(164,105563586428961),(165,869290943470862368),(167,508957339790270489),(168,34759827421229969580310534),(170,1117024659184517152),(174,9298240005717674688544),(177,133605092458648),(183,31131869222130632009891854),(184,1058470171877269674),(185,13208413748962376736809),(186,1121529912375025817),(188,886472062269703258505560317959),(193,1040432681274720409),(195,9187577560622870315189),(202,1139547611231699154),(205,139102985912433),(206,869287647620858008),(207,134156727894237),(208,132503232176300),(210,127008761127081),(211,990912328102002771),(219,871585959134110364018242748448),(220,100617461899411),(221,264944558653512676857186967592),(222,73450914529229594131062918),(225,869282699482964001),(229,1040455773166289047),(240,9150666008041980919840),(242,1121529912375287977),(248,8744747577974642131092),(250,1121523315976626345),(251,76171219020327338066018318),(254,1360178899841269774),(256,1058470171877269679),(274,1657463217445486696),(275,4868293345967603203088656224075916),(276,1080994214375129232),(277,131954281660560),(278,76171182131347190468673708),(281,11585118260682304167978),(283,75264192533143952200892568),(286,1121515066753458342),(288,1058470169796796589),(293,9335137971623983227054),(295,1094498968694874259),(298,16309264599),(299,1103514962096447634),(301,563009333223759931),(302,9187573050975391776947),(303,1089973376687399081),(312,139104060399819),(325,68725382578205),(328,2064513),(331,4169432579004432842784),(332,36573105438660073663946796),(334,8892389113699881296052),(335,981890282352779328),(337,563016481458937944),(340,9334561452039753629728),(341,28110587807869520008265734),(342,1094475326912929942),(343,7584022560),(346,8522958774136822521916),(350,1121528813870252205),(355,9150454355355659141272),(358,316949224232528772159135670297),(361,8634044602682818543772),(362,986391134678147211),(367,534848132199730245746365169800),(370,1089973926577488042),(375,1585403414450536473),(376,66526628208720),(377,1966209),(378,133605092606108),(380,37478951172067865624117276),(384,9335043359741414219832),(385,129207784398987),(388,96723215973969597569703968),(389,1558374120105402394),(390,216059672625224),(397,1589821252104175642),(401,139103993290925),(404,1139547611231772903),(406,1040455773099180175),(409,16913400042),(410,59848248285541806252294279),(412,132504104402977),(413,105565331071033),(415,127555697582167),(416,75264155684704996470218931),(417,136903225057464),(419,76472675203001666295496736),(421,1966161),(424,1878129693648707610),(429,76472675203015410727714848),(433,4361114253053664262018694674227336),(436,990887036314665108),(438,1121496924475957398),(440,8486344547104015343750),(441,12323506010706632294464),(442,16913465473),(444,8855491117553043325084),(445,10470162465),(446,16174669840),(447,1121528812057993369),(450,139104395559032),(452,1116998272919207993),(453,747786514375157185347024445454),(457,127558852821161),(459,1116992775226851361),(462,4464621029224211488785),(463,12618090910408099020822),(464,1585335794150318160),(465,111234163051854857649782801),(466,132505379938449),(467,1581110),(468,8006850813222590808208),(469,16107839632),(470,4362534944),(473,16913399937),(475,136355549880550),(477,3357699280217485934598),(479,75264192524140601371189414),(481,7627077366491404415415201427030088),(484,9187577560622870315190),(487,1139547611231821993),(489,38690090848689662831632416),(490,38690090862199362336251929),(491,1932092074401251350),(492,842272097640358027),(495,224306345467980),(498,581900431904289392926215250055),(499,8929278100444950724658),(513,12886081569),(518,576520133112717354),(528,3506368),(529,1040455773166362759),(533,119311441690777),(537,1035929081647349934),(544,1121523314097250473),(545,106114214764697),(547,576510785586020378),(551,1855549571292463129),(567,139103053766856),(568,121510733349021),(574,9187523510829668024489),(576,563013732679901244),(577,119855156756512),(585,131949986021408),(592,8389533803),(593,8966176092743498285194),(599,12886327329),(600,16912711773),(604,3408064),(605,1094477525533655194),(608,1139547611030438069),(616,93696068076206599713513494),(617,11437499272096421175318),(618,544986136809275417),(619,8965959889170965151878),(625,9335174000421002199213),(628,544755279586692096805764759696),(630,4722830384421281349679),(636,131957099831405),(638,4722911482202137485337),(650,12416614571),(651,106114953076896),(658,1058458625931321514),(672,15906717905),(675,68724845707293),(678,576517383058546710),(685,4722884429266077171738),(694,1139543212648169641),(695,1035934026832019503),(696,66800678634040638034854036),(702,6899802945829347680396),(707,1121531011081502901),(708,138554573168781),(709,111230030661435568656228406),(714,576519582752923690),(715,132504104443937),(716,1139543762806513837),(718,1121523862846480534),(735,121506840445008),(736,16174653456),(742,3539072),(753,4464634531778367258656),(757,224851335921670),(758,224853617901608),(759,3449143),(762,3547451),(767,119857237680263),(768,3547409),(770,8855000169112861999196),(771,126447528566823),(772,65289927079803932852248712),(773,1085496717511073962),(775,3187043),(776,98967791927441),(777,102816082608267),(779,3383599),(781,16624574905800796888285198),(782,62129387044896),(784,3547439),(785,95666101895206),(786,66524816007200),(787,15637840044),(788,3547447),(789,76171182126839190646915119),(790,1094477525533565062),(791,3416379),(792,1693419988129865753),(793,981896331747737756),(794,68727060914256),(796,616566985867709920896671506464),(798,9150233641035598856224),(800,3547457),(801,222656742391880),(803,1441220604597854264),(806,128654538793098),(808,4362526745),(813,3514703),(814,4722884455657577693222),(815,186372858675272),(816,1094477526070624424),(817,3383639),(818,316947410068982056475947171862),(820,3514711),(824,136353804386393),(826,3514715),(832,136352328237088),(837,3449191),(838,3481959),(841,3416427),(844,1085494518957662409),(850,3022976),(851,108203325485551235583762519),(852,1117024663345430617),(854,3416435),(855,3449203),(857,2842752),(860,7084252354570109820987),(867,70373106745376),(868,1103514961828012178),(870,3440768),(871,3473536),(872,3506304),(875,12886147105),(877,9187564043226314383574),(882,576522881891786822),(883,986391133134340230),(886,55616380669045303061651592),(887,1058470171944280203),(888,1099011914171326642),(899,10201538649),(903,70729023424472431063023751),(904,5792971277609987088524),(905,138553096110173),(906,71031291808897980798419078),(908,864793943195303969),(909,1094498968963309715),(930,534848131166699065170480726152),(943,76473708761179823500034248),(958,1080969476101734544),(962,1094498968694833299),(966,8080516175280025903165),(973,1117019161626460249),(974,8486186887577791701081),(976,1117024659184681049),(977,136902151078048),(978,3449209),(979,3088705),(980,134704335896755),(981,9335137998015014060236),(982,36574175471417936736157721),(984,13872496542763753201752),(985,3383424),(986,136901614297260),(987,576527280542253112),(989,70374650413088),(991,16107307089),(993,824256599686439062),(994,1053962168162811986),(995,9150666051479267770566),(996,70376328331344),(997,71334740879533037279838348),(998,13023977843319485694008),(1002,828762948495417479),(1005,129204092354606),(1008,15200662114419358572576),(1009,1094477525801844870),(1013,4612104892779514535976),(1016,1121523864993988761),(1018,106115288629401),(1020,3514721),(1023,3481935),(1024,1572993),(1028,105561505357856),(1029,3099395317540793450536),(1030,16980345005),(1031,3449175),(1032,16174817460),(1033,576517380843626510),(1034,1040432131183337622),(1035,139102986346675),(1036,16643727447),(1038,3416445),(1040,136905573728425),(1041,106114953109676),(1043,213310893555784),(1045,1139547611231617208),(1046,4722830383870988599310),(1047,12953485487),(1049,12550815883),(1050,16174489745),(1053,1139547611231699122),(1057,1139547611231748312),(1058,15637422182),(1059,2031745),(1060,136351656714294),(1062,1040432130981970062),(1063,1134992872366907451),(1064,133056611278947),(1065,116560246309013),(1066,16644964481),(1067,16174817296),(1068,3481969),(1073,102816753819802),(1074,12080996520),(1075,134702188298408),(1076,1094477526070509718),(1080,138555109056627),(1081,8633913992245169733770),(1083,65289927187896921448718471),(1084,129207784136843),(1085,11806492734451232464928),(1086,1666466567536140338),(1088,16980344949),(1091,166035852746794),(1092,16979501149),(1093,3481963),(1094,11585073225236054728730),(1095,13355929156955450859567),(1097,16980344941),(1103,14020088508102268911676),(1105,1657393389933256784),(1107,1080969475833266320),(1110,9298280542513911234761),(1112,9187577558973267247304),(1113,136903694680233),(1120,1099011914909311159),(1122,1121530462063894697),(1125,1094498968359362743),(1128,70374918914080),(1129,576511335945879578),(1130,132504104632492),(1133,1099011915513651410),(1134,1062978719844090060),(1137,576508585958440982),(1138,106115221397657),(1145,193521630543904),(1146,76472675432724834878128272),(1147,576491542320398358),(1149,136902151184556),(1150,61057026490673648194666635),(1151,37782916774043986778587161),(1157,3408000),(1165,133605831123122),(1169,8966176068551625236614),(1170,56221766037669437796352171),(1172,50583440990233),(1175,1121523865061089449),(1176,623996742240588306150480822446),(1178,1540287703315832914),(1180,100616656699542),(1181,1121523315976634537),(1183,1121529913046130869),(1184,9664208929),(1185,1121530463808970968),(1187,1139547611231781084),(1192,1121529911972389045),(1194,9298276039463033012434),(1196,70374918848544),(1198,1504264404861640778),(1199,98416425255046),(1200,1121528814205984976),(1207,1040432681274515591),(1208,70373106712608),(1215,133603213631642),(1216,13577943169910824640592),(1218,12953321529),(1219,576496490458316832),(1224,134702188167317),(1228,9187564043226314358984),(1233,7584055384),(1234,139103053611165),(1235,132503232118929),(1236,16174710929),(1239,119859250946183),(1241,1121523315976626377),(1242,76171477315286115515269330),(1244,65288783476248604570755208),(1245,1139544311555875029),(1246,1139544311555645621),(1247,183624683593798),(1248,15090940898555117887506),(1249,846853145309220565352855535686),(1250,1085496717980950733),(1255,127008761258150),(1258,1139543212648243401),(1260,102816082534539),(1261,129205166907531),(1262,118207768879242),(1264,68723839295520),(1269,16913219677),(1271,1139543211641569480),(1275,826975986097646090927729082438),(1276,136902150955161),(1278,73146875099735434166681735),(1279,9150404786065225777184),(1281,136903762043084),(1282,134156727574675),(1284,136903761952921),(1287,139103993299117),(1288,136901614207129),(1289,1139541013624946888),(1290,1121523865061171353),(1292,139104932823221),(1293,139103993299149),(1295,1089973926376145066),(1299,1121529912375042229),(1301,119311374590104),(1303,139104932995244),(1304,139104932995265),(1307,65288783476248604570755222),(1309,576524531696025650),(1313,9335174031210750632136),(1314,1121529911972421813),(1317,9187577548526832779416),(1319,106115221397649),(1322,1121529913046376658),(1323,1121529913046393045),(1324,106115020095641),(1326,9150666051479267909830),(1327,1121523315305160857),(1328,8634121186418619629703),(1331,12618090910408166268950),(1333,1139547609419415733),(1334,139104530170037),(1335,139104530301109),(1337,76473745654662473696542925),(1344,106115020071065),(1347,1058448728716075162),(1349,4612095889978306289696),(1354,133605831155925),(1355,8670956099179688108171),(1356,129205167055002),(1357,1094503917571219669),(1359,1044962122311000233),(1361,133603213615274),(1362,1058470171877130378),(1364,990879889489027212),(1365,128107668996300),(1369,12550750355),(1370,96218677100583),(1373,238047421874190),(1375,8966135548799832473746),(1376,1040432681274695830),(1377,8523413684433464967302),(1378,69823804979450584575099014),(1384,139102986543277),(1385,297140974715045566830726447156),(1388,12886179873),(1389,1139547611231772898),(1390,139104597270739),(1392,1080992010922033184),(1393,9664061455),(1395,1504258906229702670),(1397,562985691509047338),(1398,76473413397078220452782240),(1401,15435751495),(1405,824256600088977543),(1407,1116998273120755879),(1408,1040455773099180166),(1409,1035945574924869696),(1410,9298276039463032750258),(1412,1139539913509134509),(1413,1139539913509036205),(1414,102816753819818),(1415,833266548525547670),(1419,136902151151776),(1422,1139544862251368620),(1423,76473561182699992212930731),(1426,1058470170803527855),(1429,788210208870621318),(1430,96217066512527),(1431,576519582283071502),(1432,130304208887976),(1433,132503232176296),(1434,16174710959),(1435,139104932954293),(1436,1085496717980590253),(1437,134702725243019),(1441,139104060121269),(1443,1094503917571219657),(1444,1761370),(1446,85771571306524),(1447,1179729),(1452,9150666051479267508390),(1453,1121530463808970936),(1455,9298240006267967209642),(1457,995384038738034832),(1459,1053945129088696492),(1460,968375087236792473),(1461,139104395952301),(1466,113643749955257346237980728),(1468,6789226074074460078218),(1469,8670811983992216232071),(1479,1135039063265132714),(1481,1040432681274720431),(1487,16309346410),(1488,15503081578),(1491,824254950418882710),(1492,102816082665619),(1497,66498447125093785481150608),(1498,66526359715872),(1500,1585333595462565913),(1504,28455182449),(1506,1121502421631434912),(1513,12081029265),(1515,224308761436232),(1517,6863017558368784269427),(1518,1117024664487215270),(1522,76473598089726430331855014),(1523,183632065863750),(1525,954875281457422473),(1530,106114617417881),(1533,1121529912375124149),(1535,1121523864255791257),(1537,139104933011676),(1538,4722884429816101527578),(1539,139101979648157),(1540,4464621029224211546137),(1544,15772237997),(1547,1612380482799722566),(1549,576519582752784426),(1552,65288746582760457151651976),(1558,139104932995217),(1559,1139547609419391129),(1560,117580801518802893183246351),(1561,6899906536868456636566),(1566,1139547061408899245),(1569,1049431081818857606),(1571,12550774938),(1582,101162116915287),(1586,1080943083996774432),(1587,1080943083996807200),(1591,9335169514413695025309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58a08fc1a30321 0x131426e81e387b2 0x2ec3f181e1023e 0x2e400689eb072e) (w 0xdd400d8021049a 0x2a544dd891b14ae 0x78a00dc485078a 0x10242648ac30302)) (q (w 0x93400d89550fc6 0x2e60d78a9e8043 0x2dac0b584dd0725 0xc540298ac48177) (w 0x121458481bd02d6 0x104208fc24d0036 0xc542ac832514ba 0x1c7a0dec2550b92))) (q (q (w 0x7ee398842709fa 0x1bfc38186e50e09 0x15742b381fb83f6 0xc3c3e383170812) (w 0x37c2428855037a 0x47c05d8251049a 0x86010801b04aa 0x2ee2ae85a50821)) (q (w 0x840fa81e30fc5 0x47e01c87448043 0x103c1ec8991040e 0x342618a150fc6) (w 0x7d40b584311366 0x264401c82de83c7 0x3410283d9040e 0x78c2d3800902d6)))) (q (q (q (w 0x10c44d982510aba 0x47a0f1c02103ea 0x8141ec820710a6 0x5ac0f1840b0fc6) (w 0x6c0fa89b30862 0x255208fc021001a 0x57c57f8131101a 0x184c103820510a6)) (q (w 0x3400d825507b2 0x47c01087e302d6 0x86010800d0172 0x1cc424a8c0313d5) (w 0x9f414d80e901ce 0x17343fc862904ee 0x1c7c42280b98da2 0x130c264816d0de6))) (q (q (w 0x84211832b001a 0x9542428231049a 0xd542234021895a 0x12b43938b9f108a) (w 0x12141d782db0202 0x842b284090986 0x1ccc54587228043 0x512073c7270e42)) (q (w 0x1812074c141026e 0x159c5cf873313d6 0x13642af883b0996 0x12142b284090986) (w 0xa1c00682c8823f 0xa62098c08d102a 0x1f142cf845d08b6 0x1e94393871f0e62))))) (q (q (q (q (w 0xcc426d88550d9a 0x2b4418a41458996 0x6a40b581df028a 0xebc20484c90986) (w 0x13240d48131090a 0x283c20584090986 0x6a40b5811f160a 0x10242b384c30992)) (q (w 0x6c12a85650abe 0x58410d809a823f 0x954242813f0282 0x18c046800d0996) (w 0x2400d80c505ea 0x340c2816b031e 0xf2c12984c90316 0x8408f84090986))) (q (q (w 0x8412a87a90b92 0xa0c0de4063823e 0x594294852b16b2 0x4c612a85770b96) (w 0x13242d3840f0511 0x12fc2d84145898a 0x2ec261418f880a 0xa0c13f818f0177)) (q (w 0xa220a2c55d028a 0x5ac0d281850396 0x6c0a285910262 0x4c6031855d023e) (w 0x172a0a2c85503f5 0x6cc07d814517ca 0x15dc2b3816b09ba 0x2b442648317098a)))) (q (q (q (w 0x5aa0d2c9cf062a 0x10140d281b115a2 0x273c26284c9062a 0x2ac00d8255090a) (w 0x840988abf0162 0x696031855d023e 0x5120d8c69913dd 0x340ec83170946)) (q (w 0x5940d481810986 0x5ac56881bc828b 0x15dc0d281b1028a 0x159c00d8255090a) (w 0x2afc05880070aba 0x47c01080630262 0x69609e8162828b 0x6a60c882050585))) (q (q (w 0x28541bc806d0279 0x1b612a84850352 0x1b20d4c1c90945 0x12fc0c781a90412) (w 0x1b620284850322 0xe0c048813702c5 0x21cc042806b011e 0x12141b2825503de)) (q (w 0xda4242862a80d7 0x2b412a806b0e3a 0x1b426284d90b4e 0x5ac18a80bb080a) (w 0x5144aa81f51366 0x1c05a80ab0162 0x15740988abf000a 0x6c010811f00c6)))))) (q (q (q (q (q (w 0xc3c0f788dc8043 0x2372031c16509de 0x189a035c0690b12 0x18e010848500c6) (w 0x1b64c88785018d 0x23e1c083770a09 0x3192048c515171d 0x24420185b10826)) (q (w 0x2e3c432882f041a 0x188444340ad8766 0x68c0d686850052 0x4f438980e9092a) (w 0x94449182d7018a 0x101c2028565124a 0x2442d884130802 0x2d7c11681b5011e))) (q (q (w 0x6c12a848502ca 0x2b438e800d0766 0x13c06281a48123 0x2a94286800710f2) (w 0x2b4006809110ca 0x121400d825500c6 0x4f438981e080c7 0x3141168397011e)) (q (w 0x2a9400681cd05ae 0x4341e583030402 0x18c582859112aa 0xecc00d8255090a) (w 0x734076816a80c7 0x230455280091262 0x692048c303049a 0x8b40ec808f10f2)))) (q (q (q (w 0x24400680c504aa 0x6c0108063049e 0x48c0d2408f890a 0x95404781cf03d2) (w 0x93c048800d018a 0x121400d802100c6 0x21e402781a4811f 0x3140478aa50a1a)) (q (w 0x6c12a8485001a 0x48a047c063049e 0x1ac09e409190f2 0x3140b1813902c2) (w 0x93c048801b04aa 0x23404784850402 0x7245c7406b80c6 0x1ac06c8ba702d6))) (q (q (w 0x1642031c063011e 0x93c460800901da 0x5845d9816280d7 0xc545018327006e) (w 0x95400280c5043e 0x147c0b5801b001a 0x1214031829d11ba 0xf2c1288564811f)) (q (w 0xa431081fc8123 0x6dc0438ae30d0a 0x10042058037072e 0x25541ba8031064e) (w 0x244004808f062a 0x2a940ec81b500d6 0x237428f816b0036 0x1c740068485053a))))) (q (q (q (q (w 0x1340d2403180c6 0x1c062887904aa 0x13600d8031001a 0x31443c82550349) (w 0x13c00d800d000e 0x83c018804d0a1a 0xa7446e851f02d6 0x24e2018c063090a)) (q (w 0x12c084404d8346 0xa04459404f8282 0x101c205856512aa 0x1f2a031c04d0036) (w 0x12c09c406b869a 0x58409f82d2811f 0x95410481ed0436 0x82400680c5011a))) (q (q (w 0x234242815c815b 0x95424280c5009e 0x48a027c0ad011a 0x1efc073405180a2) (w 0x81c05dc4030163 0x5ac056804f001a 0x23424280310036 0x80a027c063049e)) (q (w 0x2ea063c873038e 0x3a610380bb8412 0x198402740ed82d6 0x117c30e404f80c6) (w 0x25c43b387610ed6 0x156426585af051a 0x12145018411069a 0x18e1d584031002)))) (q (q (q (w 0x25541db84010699 0xeac1c1831500c6 0x8240f681ef05b2 0x95410281c5040e) (w 0x47e4f5895880c7 0x121405841238f7e 0x18c10282070806 0x64013800306ca)) (q (w 0x6c24280310046 0x840278193032e 0x840c9820902ca 0x47a013c165009e) (w 0x31c38e4063890a 0x142058c07515c6 0x2c40fb4051816a 0xc424283790436))) (q (q (w 0x81400640b1804e 0x2c605881630263 0x86407883b30925 0x12144f58131042e) (w 0x4f405585648263 0x19c0418b2b0796 0x4de242805104aa 0x200410487bf00c5)) (q (w 0x9c06381370806 0x9e05881310062 0x31e06280ab0f09 0x58409c80b50095) (w 0x4c40588255090a 0x6c013800d018e 0x1cb41cc80628097 0xd1404e80638282))))))) (q (q (q (q (q (q (w 0x100411b803b09de 0x26bc05a8051157e 0x20040b284850042 0x86c013800d0262) (w 0x13c00d810d0b22 0xee058804b00ce 0x86c01d80630271 0x9c00680c70096)) (q (w 0x95405881311002 0xc2a013cc470036 0xee39389eb0d66 0xc401381010522) (w 0x4cc0374027890a 0x6ac035887701f6 0x6b400183650006 0x14609684d68097))) (q (q (w 0x3ec02580fd10a6 0x10240b581ab035a 0x25541db84010816 0x8400d8255160a) (w 0xc4296800d090a 0x1df2025c3ab004e 0x189c21887f1142a 0x9c0d080270096)) (q (w 0x834006404b801a 0x9c025816b00c7 0xe3419080008097 0x7043e28125014a) (w 0x27ac0b1803b06aa 0x196c41687270e56 0x624285d30da2 0x1f43e281250215)))) (q (q (q (w 0x27ac0b1803b00fe 0x62e98001090a 0xee400821f0765 0x639980010e51) (w 0xb2c106871d0e3e 0x13c013804b02d6 0x48a033c0210062 0x438e81a10766)) (q (w 0x8403380f10e3e 0x9c02784850062 0x1b5a000c04b0596 0x6ac3f880f1043a) (w 0x2243b9404b835e 0x1d4c17682eb1016 0x119423485110902 0x1a7c479806508be))) (q (q (w 0x1ccc36887b30ff2 0x5ac025872d0332 0x3c2025c3b3090a 0x2b8c1c54065801a) (w 0x83c11086210e3a 0x12c0b5803b0b9a 0x408685670b22 0x6c018804f004e)) (q (w 0x224c44740018042 0x1d04318875a804f 0x3438e80270df2 0x1b3434987a5041e) (w 0x1c9c39588471216 0x15dc0b5848504aa 0x9545b58001021a 0x6c05640278002))))) (q (q (q (q (w 0x109c3db4031849e 0x31c47a82d28097 0x83c11080d902c2 0x400d8255009a) (w 0xc40b58031011a 0x412a8881004e 0x3406c8ba6804f 0x1cac44787208063)) (q (w 0x23425c86930e4e 0x58447a8162809f 0x143c027871d041a 0x121400082550b96) (w 0xc40638165011a 0xd2c597404f8036 0x5aa033c7270e56 0x954027806b901a))) (q (q (w 0x1e742cf404f8002 0x1cc436687a50f6e 0x1cb2037c8550e5a 0xcec36687a516ea) (w 0x1cc203ec7290e62 0x21540cd407f8676 0x4342bb872d04aa 0x9e0008027009e)) (q (w 0x58c0068b0b1045 0x2602027c001004e 0x1efc39680898d4a 0x9540278855149e) (w 0x2c2c0b5404f8002 0xa34037800d0576 0x9c0868567009e 0x8403e80210002)))) (q (q (q (w 0x13e42a810d0ace 0xaba037c29d0f55 0x1eb203ec77f0f36 0x1c8c379809d8542) (w 0x1b5c03e872d0696 0x5ac0188731011a 0x121403788dd0a46 0x8412a804f1436)) (q (w 0x1214000802700de 0x9e00082551806 0x4027c2551805 0x29612a85c880fb) (w 0x103439540ad8002 0x6d405ac7270163 0x20042e582d90a1e 0x34029800104aa))) (q (q (w 0x2b42ac8485004e 0x42c22180128217 0x15640138091090a 0x30243b3410b815a) (w 0x4b63b187690df6 0x149c18a803709d1 0x109c1ad403782ca 0xe2439886f30e5a)) (q (w 0xde2e58037072e 0x1cb436c829b0739 0x1ca438f87310de6 0x68c0d683348263) (w 0xdc16381570416 0x31c0b188330012 0x400d82550216 0x102c03e80270122)))))) (q (q (q (q (q (w 0xde05685590812 0x156401b87c310d1 0xde013840b015a 0xc3c29781d702e1) (w 0x9a056c003065e 0xdc4085c5650fc6 0x232c010800d01ae 0x58a099c027006e)) (q (w 0x8ac18a834d012e 0x31c242806f0a42 0x95400085cb0036 0x25e4b8812c80df) (w 0xe0411582270282 0x15041a683150ebe 0x6c400838900de 0x42e5802100fa))) (q (q (w 0x21542b7406f84aa 0x594037821f043a 0x74207802100fa 0x232c09980df002e) (w 0x1c740d780270122 0x3c404b4017806e 0x83c10688010712 0x4cc00b801d905e)) (q (w 0x1f401380371196 0x232c00e40178042 0xdc010807d004e 0x1c0427686f6803b) (w 0x12e025874c80df 0x12c39481770171 0x12e400838900de 0x12c10f821d0261)))) (q (q (q (w 0x954242801d0e3a 0x15742b385650462 0x8403e80271196 0x18943c7401d806e) (w 0x1efc29d874b0ece 0x50410687b30d3e 0x83c05687e310ee 0x59412a85cb0a1e)) (q (w 0x20bc40080211196 0x5c208801d001a 0x1f401b85650356 0x5e2428001004e) (w 0x7608e85ff06e1 0x1e3a01bc4010215 0x3d414687b7055e 0x10ac041852702be))) (q (q (w 0xdc017817f0052 0x101c209880115b2 0x172c03e8567080a 0x157403682550002) (w 0x7416e81d10036 0x24400b84011196 0x7601384850042 0x149c03a880100cd)) (q (w 0xbc0bf80290856 0x82c00e89d9006e 0x172c00b8405080e 0x9c02982550002) (w 0x83c297401d890a 0x14c00e8439061e 0x1f4013801b090a 0x42e5801702ca))))) (q (q (q (q (w 0xc24096401d84aa 0x185c1c481090c6e 0x1d404381f9043a 0x6d449182d70052) (w 0x59442a852f02e2 0xbe0d1871d001a 0xd24017821f0095 0x1c740638439061e)) (q (w 0x159c2e5801d001a 0x15942ae88cb0462 0x5c2008407080a 0x4010801b04aa) (w 0x1ac03e8027090a 0x4fa000c2550002 0x3ba00bc0c502c2 0x6e126800d072e))) (q (q (w 0x81c20183750245 0x121400d82050412 0x42ab85c902d6 0xc6c24b401b84aa) (w 0x47a00ec35513d6 0x81c3df88010806 0x1214102820902d6 0x42ab85c902d6)) (q (w 0x86c00b402184aa 0x149427783770c66 0x16b45018429085a 0x9e24282c30b5e) (w 0xf420384050051 0xc3c10b88b1010e 0x121402c83610012 0x864608800d05ba)))) (q (q (q (w 0x5ac2528193004e 0x3400d824d04a2 0x95400085570042 0x1c9c00e8b9e804f) (w 0x7607887bf0766 0x121400e821702b9 0xbc10b86d6805f 0xb0a00ec485003a)) (q (w 0x129c00e8b5b0432 0x6c010800d004e 0x9340b582dd0202 0x95400085570b92) (w 0x219416c401b90ca 0x85c5a7401b8036 0x5ac2428291023e 0x85c1028064803b))) (q (q (w 0x20340b5801d0043 0x203200ec16b04aa 0xbe0b5802784aa 0x3a201bc34b01cd) (w 0x6c00e800d005e 0x1ca2017c48502d6 0x1bc201ec71f1026 0x4fc129801707de)) (q (w 0x7b411581f71552 0x1c74571803d094a 0x5ac12a848501da 0x584400801b0002) (w 0x23fa00bc01d005e 0x1c8439186f3052a 0x13e438f873313d6 0x53c007403d8e66)))))))) (q (q (q (q (q (q (q (w 0x1c7c4f587230de6 0x740178485002e 0x1cc42138300801f 0x5e1c487230de6) (w 0x954017800f1806 0x2024390400f803a 0x1b5c025c733005f 0x18e43984027804e)) (q (w 0xb9c15a84d50e5a 0x1c8439186f3173e 0x1b5c393873313d6 0x155c2e280e880a7) (w 0x95424281ef102a 0x3202cc0d9001a 0x6c00e80270176 0x34103848502d6))) (q (q (w 0x6c0b5801d004e 0x9c02c84a7141e 0x5ac00d801d001e 0x1bb2007c00104aa) (w 0x10ac304401b81a6 0x9e21481e4803b 0xa5a02cc20d001d 0x1c8c03f8731099a)) (q (w 0x9c4628a1280cb 0x194013c577128e 0x1ca41a5872d023e 0x20040078255090a) (w 0x19e2018001094a 0x9e0078255004d 0x972033c05900cd 0x5943da8285035e)))) (q (q (q (w 0xf4c31e406b82fa 0x129440087290e62 0x2ed2036c4030002 0x100c036878f0f42) (w 0xc403587230f7e 0x164000800f00ce 0x47a018c00f041e 0xac02cc6d71002)) (q (w 0xc40068255090a 0x19e0d785428057 0x1b5c24284e701dd 0xe3c2b68031001a) (w 0x3ba035c00f0056 0x280c2d8406d8dae 0x147403581ab00da 0xac1c7856d00ce))) (q (q (w 0xc4006800f090a 0x12141a580588057 0xd2c032872c80b3 0x129402c80270e52) (w 0xc400686d70002 0x27439840598056 0x1ca41a5872d0de6 0x1b5c00084a5004e)) (q (w 0x164023802b001a 0xdb2013c0310e3a 0x39c497824d080e 0x1cb426584cd0e62) (w 0x1214394809b0696 0x1b5c0158059004e 0x42528031001a 0x1340074027801e))))) (q (q (q (q (w 0x103c0d784c68057 0x129c00781850056 0x306a015c001004e 0x2e7c3908355037e) (w 0x129c400849b0e4e 0xc624280270002 0x138422084050b61 0x11c00b803c808f)) (q (w 0x1214018871d0356 0x9c253800f04aa 0x202a018c02b0002 0xb8422e845b084a) (w 0x27fc4ac82af05c6 0xd2c39687210e62 0x1c8c40081990e4e 0x1661068402807b))) (q (q (w 0x340d58047007a 0x129c00784850062 0xc60158001004e 0x3f407d805102bd) (w 0x131c530840f080a 0xc40d781ad041a 0x9c253800f0302 0x25c414f403d8002)) (q (w 0x18b41c4880102aa 0xac24281af14c2 0x129c02c81810062 0xf4000800f004e) (w 0x1c9c2ca8b9e807b 0x3c0d5803c80a3 0x11c1608162807b 0xf40078027094e)))) (q (q (q (w 0x2984018862d0002 0x3c0c0803d09c2 0xc60008027094e 0x1bcc0ae82950551) (w 0x1b5c39183990e3e 0x34013872d090a 0x2d9a018c02b0062 0x10201ec5c90aae)) (q (w 0x49401e89eb0442 0x12143938b9f02c6 0x1b5c400816504aa 0x129c018820f001a) (w 0xb2c00780270002 0x9541e78016807b 0x3c018820f001a 0x121401e80530056))) (q (q (w 0x129c018820f001a 0x600780270002 0x3a00bc8470f75 0x32013c001043e) (w 0xae000800f0416 0x1bcc3988427055d 0x300c16381410e5a 0x9c0008255011a)) (q (w 0x26408f40318056 0xac01384850696 0x3c018803b0002 0x4fc01683628003) (w 0x2fc00682550c5a 0x1e52007c1530002 0x15fc3ca40278b92 0x13c148402b8af6)))))) (q (q (q (q (q (w 0x174c2ec802b004e 0x1cca013c00104aa 0x1cca015c2550b92 0xae000802b0afe) (w 0x27ac077814b0019 0x15ec01585b3090a 0x413483070282 0xc6000857b0e62)) (q (w 0x1bcc19c84270275 0x16cc39889eb01de 0x50420984828077 0xec15b8bfb060e) (w 0xee00084850056 0xf61238a050025 0x2a0401e81051691 0xac01384850002))) (q (q (w 0x4a013c0310076 0x91c2b0802b8796 0xee00084850063 0x95424285c9006d) (w 0xde01d802715b2 0x256431b839900e5 0xdc2bf87130f66 0x20040008485042a)) (q (w 0xde006802715b2 0xee07a840701fd 0x1584200840b01f9 0x401d826b04c6) (w 0x1b7c06786dc8077 0x20044ac839b169a 0x1c4c0138ad9007b 0x2940188041890a)))) (q (q (q (w 0xc601b8001090a 0x1407c842f0071 0x121459d801313ba 0xf4135826502ce) (w 0xec018857f0e26 0x57c56c8001090a 0x102009c027006e 0x98405285610056)) (q (w 0x121401b801304d2 0x278439040138002 0xbdc3ae402b8e66 0x58a018c84f0e1a) (w 0x50402540138026 0x91c1318249011e 0x4c5368027090a 0x234a01bc2550002))) (q (q (w 0xd4201cca45075e 0x3bc00684b903a6 0xb6c16c81010072 0x1c9c39189eb0056) (w 0x95453680371002 0xae2428001004e 0x9a40348beb0075 0xdc2b0813f0b02)) (q (w 0x1b5c05f84030282 0x400980270056 0x3c047403784aa 0x2fc01b840b0796) (w 0xac0a084030dae 0x95424280270026 0x2a041bd40018002 0x2cc4286400f81e2))))) (q (q (q (q (w 0x6e45bc40138a0a 0x24ec0094027854a 0x82c201402b894a 0xe62bd8186806f) (w 0x27da01dc4cb182d 0x1cc201ec38706d6 0x1b5a020c6f30542 0x59c5e940478422)) (q (w 0x14e1088ad8809f 0xb6400483e5171d 0x276c559821517a6 0x16616581f30fb6) (w 0xbf431a848d113d 0x17bc07a80c904f2 0x242c366802d103a 0x914130871f0012))) (q (q (w 0x20040a08231047e 0x2d2032c0bf0e46 0xb6416d81b5022e 0x200439684f900ca) (w 0x16439587330422 0x854023805313b2 0x1fc3db405997a6 0x3d42b3841301aa)) (q (w 0x1cc4400826d01fe 0xbe4428817280cb 0x2c45ac85130e52 0x1cc4395872d0956) (w 0x126c02884a680cf 0x18dc17f8067137a 0x1c7c36787b30d1a 0x7fc032828d054a)))) (q (q (q (w 0x200416582d9036a 0x130412c85b30e46 0x32447b40518e4e 0x19638f807f01ea) (w 0x144118823f04c2 0x200408b810f0012 0x130405f89d9024a 0x8c411f806480a3)) (q (w 0x130402882db10c6 0x2dea028c0bf1002 0x2c3400480f50046 0xb2c0f987db1566) (w 0x84410a809300a2 0x1645e980bf13b2 0x504023804f00a6 0x1461dc83d4809f))) (q (q (w 0x1d943a4887b0f11 0x166021872e80a7 0x19607e826701ed 0x1c9c3978af3073d) (w 0x1ae2ff82dc80cf 0x30ca036c2b312dd 0x1514456406f974e 0x48426883fa80e7)) (q (w 0x10643dd407d8cc6 0x2a8c089816a8107 0x2460d98c42810f 0x24e54d8b470629) (w 0x25e1cd814d0f75 0x27f204cc66907f5 0x59c453409b800a 0x2960c68bdc813b))))))) (q (q (q (q (q (q (w 0x14e204dc0d50135 0x13ec575854915a6 0x2f0444588590466 0x12041ed85cd0bea) (w 0x144412d836f05ce 0x2b419b81ba815b 0x18d429c829306de 0x19045e088590c8e)) (q (w 0xb9c24083db0b9a 0x2e3a056c51104b6 0x2c5c28b40b183a6 0xc7420c83fc816b) (w 0x2ee4af8a868173 0xe1a062c2b917fd 0xfbc0f840c7887a 0x6bc0d184c6819f))) (q (q (w 0x39e046814281bf 0xeea063c0c70921 0x30c41c6835502f2 0xe4424688270c1e) (w 0x1fe434680c7072a 0xee421086cf0cea 0x2f12063c31d0762 0xe8a074c21d042e)) (q (w 0x2c7a076c69f0cf2 0x8140b58aa30afe 0x121a077c2130416 0x1aa07bca990236) (w 0x2acc07b8009089a 0x2c7454c81d3025e 0x82c0b58aed0b92 0x224354406b8426)))) (q (q (q (w 0x1efc42a85bf002e 0x161457681410422 0x82c0b5806b0426 0x1ac0e280a280d7) (w 0x186a035c08d01de 0x177403d874b020e 0xbcc249407b8e3a 0x116428b81410b32)) (q (w 0x28c0b481eb0b96 0x138c1634089811a 0x28e0b4808d060e 0x3be0b282290b95) (w 0x1efc20c87cd0921 0x21542e385670e62 0xa3415f81ef08b2 0xc1c10c8217101a))) (q (q (w 0x215463340f78e4a 0x7bc2e5804308b2 0x3dc0a081590432 0x2d8c07740898112) (w 0x28c0358219042e 0x22604481e705ba 0xca456d8501010d 0x2242bb8043163a)) (q (w 0x1ec46840439462 0x4bc06f82db0462 0x104c21b815b067a 0x50c22c8a310b62) (w 0x6bc0d583eb00d6 0x2240b5821d036a 0x23450f85170282 0x208203dc5850086))))) (q (q (q (q (w 0x22403d816b0356 0x21c1308a4a810f 0x2a4061408780f6 0xadc13640a387da) (w 0x2a40ce816a8153 0xb6405a812f0146 0x22403d808705b6 0x2aec335806680f7)) (q (w 0x286450f81b515c6 0x56a033c08d0e3a 0x50c2628067022e 0x1c9416d8b670a02) (w 0x287c28b85cb00d6 0x68c0d78043011a 0x1ec50c816b043a 0x5bc38f40678112))) (q (q (w 0x1c740a1872915c6 0x1c0ed8501098a 0x87403382310d92 0x287c0d781a3036a) (w 0x17242e58a1902d6 0x1ac046804300f6 0xb3439440438112 0x1c7c396873110aa)) (q (w 0x1ac392871d0de6 0x2da033c08d0086 0xe1203dc57f048e 0x19ac314827b0536) (w 0x1ca40bb831d07fa 0x19c4033871d0112 0x39c03587250086 0x19c42a640678de6)))) (q (q (q (w 0x10c42480e70e4a 0x19e04680670e8e 0x178c24c807d0cf1 0x1bcc398829b0696) (w 0x5ac03d872f10aa 0x5043388143043a 0x2343928043074e 0x199203ec2230112)) (q (w 0xe1439380511112 0x56c63786f3108e 0xe9c044806b0e4a 0x10c338807d0282) (w 0x22446a807b0e5e 0x2ed2028c08d0286 0x1f40a087310f7e 0x14602880430ce2))) (q (q (w 0x2154311816d16b1 0x92c0da81ab00ce 0x15c035864d0a02 0xb1c5a18b0d10c6) (w 0x1441838043011a 0x211a021c06b001a 0x14617988011462 0xb42033c5650e5d)) (q (w 0x262035c2e9046a 0x280c535407b875e 0x146028829080fb 0x439740878a9a) (w 0x50c4c288f68113 0x93411880010e3e 0x1b5c028800d0282 0x11c0784001801a)))))) (q (q (q (q (q (w 0x28e0278402808f 0x61238001105e 0x28c4fc821106f5 0x845b340a9808e) (w 0x600080a9095e 0x504054c0e901e1 0x3436b800d016b 0x30e05a86d6816f)) (q (w 0x37e5c9824317a5 0x37c253893f17a5 0x100c06182b3016e 0x840b540c3811a) (w 0x100c01bc00f006e 0x2b439640df816e 0x1cac39987210e3e 0x8545e982590e46))) (q (q (w 0x84406180010b26 0x602880b701be 0x1c8c39986470e41 0x2de02887c8815b) (w 0x236a061c0510da1 0x23f206fc9b50b02 0x129401c40e78102 0x10c290807c8073)) (q (w 0x10e15b84c1166e 0x1cba03ec7070e61 0x92439740e98486 0x3de2bd872e81df) (w 0x1cba07ec57f0e5d 0x158439740ff8aba 0x41e252872e820b 0x12aa084c7e30e5d)))) (q (q (q (w 0x144182410b8a8a 0x44e0288498821f 0x1cba08dc0510929 0x1442d0411d8aee) (w 0x48e1e3872e8243 0x14ea092c3cd0e5d 0x14424b412d80a2 0x4c60288490825f)) (q (w 0x1cba099c24d0e5d 0x14429e41378af2 0x4ee2a284a88273 0x23da0a2c05111a1) (w 0x2544397414b80a2 0x53e02887b2829b 0xf0a0aac0510f6d 0x1442e6415780a2))) (q (q (w 0x57602886cc82b3 0x1b3a0afc0511215 0x289c397416180a2 0x5961e4872e82c7) (w 0x51a0b7c0510f75 0x14432e414780a2 0x5ce028895882e3 0x1cba0bbc5451879)) (q (w 0x14436341799486 0x5fe601872e82fb 0x1cba0c0c82b0e5d 0xca43974187927e) (w 0x63e02889fe831b 0x1cba0c8c05111c5 0x144602410d821a 0x46008872e8327))))) (q (q (q (q (w 0x16620cdc8db0e5d 0x1c6c397419d8a8a 0x2e005872e834b 0x1f120d4c4bb0e5d) (w 0x151412f41ad80a2 0x6ce2a282e48363 0x1cba0dbc545143d 0x210c3974195832a)) (q (w 0x6ee028855a8373 0x29a0dec97f0e5d 0x67c39740a780a2 0x6fe2a283e6833f) (w 0x1cba0e0c0511475 0xac39741c594aa 0x72e536872e8057 0x13f20e6c051130d))) (q (q (w 0x14408f41cf80a2 0x14e0288052823f 0x1cba0e8caa30e5d 0x151404d40938126) (w 0x74e2a282568137 0x20a04bc051012d 0x144063408380a2 0x14602880ec818f)) (q (w 0x1cba076ca6f0e5d 0xab4397417582ea 0x6000872e83af 0x1cba06fc0df0e5d) (w 0xa540e640398072 0x7540858b0083b3 0x1724293812a83b7 0x1efc096412b8b96)))) (q (q (q (w 0x19a406141e18e5a 0x79622c814483c7 0x299a0f3c14f0cf1 0x8c408241e383c6) (w 0x7ae083819e83d3 0xeb20fac3af01fd 0x10640a241f7851a 0x86c10c81490e62)) (q (w 0x224392847708b2 0x14a402c85290b96 0x1b7c146810e80b3 0x5cc1cd821b0b62) (w 0x11bc0ac864109ca 0x7e602c819d08b2 0x11640fc84130235 0x86c0a4814f0cf2))) (q (q (w 0x172c02c819d08ee 0x16602c81770a52 0x159c392841902a9 0x52629485c70e62) (w 0x14a40bb800b0b95 0x86403f80590292 0x24407d400b84de 0x3e007840280b3)) (q (w 0x1c9420980c903c5 0x3b400d89b90dda 0x6e01a81411686 0xebc1dc80ef0209) (w 0x6c28d85c3035a 0x1c9423b872708b2 0x100c4d28035003a 0x26a423d86d70282))))))))) (q (q (q (q (q (q (q (q (w 0x1fd42b8401b8806 0x1c405e8135015e 0x1c7c005822301e2 0x11ec00d808d1462) (w 0xdea005c0070282 0x2c00dcad90446 0x9ec19286068017 0x564012862901c6)) (q (w 0x2d0c064853f069a 0x1ac42b98156804b 0x31c18686430d1e 0x1ad41c883b90762) (w 0x53c178865b035a 0x26a438e82590842 0x1c9c29a85b3042a 0x275420984030662))) (q (q (w 0x116436b842f0e4a 0xc5410d838508ee 0x6c201847908f6 0x1c7c03f80248123) (w 0x1c7461080651372 0x28bc04882151352 0x1b5c1d280350436 0xc5400581410806)) (q (w 0x165c00d847908f6 0x137c0dc400b8036 0x9610880368037 0x2ee439840358e3a) (w 0xc1c47d834b0de6 0x11640a08021001a 0xd40a7867903e6 0x7a2005c6d70016)))) (q (q (q (w 0x2ad413b40218ace 0x22340dd82fd036a 0x57c317815d0bde 0x1abc0ae40358472) (w 0x2465ad809c806f 0x5aa04ec1db0011 0x3944a180af84d2 0x1ca063c20f0412)) (q (w 0x1daa039c9990db6 0x30a076c0310d72 0x20c3b440ef87ae 0x3b4018875081e3) (w 0x3b604387288063 0x1e8a09ac56701fd 0x2a620a4c15b040a 0x18d408f872b022e))) (q (q (w 0x10c39687bf0e66 0x8140a4816b0426 0x11e108820b008e 0x1efc02185470e65) (w 0x84c0b582110282 0x814385820b060e 0x10e02382bf17ea 0xdc2a740478e42)) (q (w 0xb6424d88710462 0x1cac3ed80b103a2 0x1cb40f987330c6a 0x53c02840378e42) (w 0x5ac36c8037001e 0x844102872d0f7e 0xde02382130416 0x6a2023c04f1281))))) (q (q (q (q (w 0x78407281bf041e 0x16dc1468a990462 0x5f41d6878d0b72 0x45c209804705f6) (w 0x53c34f846d0e16 0x3c1cd811302e6 0x1ccc36c80c30ff2 0x84c3918209145e)) (q (w 0xaba028cb35042a 0x2c6396822518ba 0x1c5208fc2730759 0x5260c486ef0dce) (w 0xc43918ad90399 0x56e044848682af 0x1c7a0bbc2ef0de5 0x2c04688710c62))) (q (q (w 0x53c0a287230d6a 0x1cc4379807d1252 0x41c23e400b88b2 0x32414481428313) (w 0x6141df84c6833b 0x22ca0c2c4e10562 0x3f40cd41a98356 0x1fac3c840df81be)) (q (w 0x132c2c581390526 0xeb40be828d0b62 0x58442c87bf02e6 0x4e458183728273) (w 0x100c1a781610ffe 0xc8c1038c110412 0x23cc4e08bd68273 0x1ccc59a872d0696)))) (q (q (q (w 0x66e20b83f5019a 0x13941ef83670629 0xa3c2d880b10bda 0x8c40a5828d0526) (w 0x3bc1d78067038a 0x2164253841315e6 0x1c940cd800102c2 0x77c2098175001a)) (q (w 0x53c33c81610ffe 0x1c8c38f80010112 0x105c006815b0272 0x2c604484130e4a) (w 0x2c40bf84490329 0x340ad8139094e 0x104c0448725082e 0x2c60d4816a8113))) (q (q (w 0x2c2077cbd30805 0x22620981750112 0x2ac28381f102ad 0x42400481c9051a) (w 0x137c07088670b62 0x115409b831500ce 0x1bbc1ae844b08a2 0x634083802b02ca)) (q (w 0x7245858b8e8057 0x49407f806710ce 0x41c05286ef0012 0x2c60d8800c8157) (w 0x20a070c0830e61 0x1214392873106f6 0x30bc5994083969e 0x12c409740ff81e6)))))) (q (q (q (q (q (w 0x22a084c37b169e 0x22341d34127824e 0x22c0a381290e46 0x1c8422c817f024e) (w 0x1ac2ba81c08117 0x17ac0a881030476 0x1ac4045807700f2 0x1c8436c83df0c86)) (q (w 0x11640bf870b08d6 0x44c0978417082a 0x164c1bd84850e4a 0x17d430086410106) (w 0x1ae08485b302b2 0x10d4504846f14e5 0x1ac1c787bf01fe 0x79c041800d0212))) (q (q (w 0xe6c20d816e80d7 0xdec24287250de6 0x106c089407780d6 0x20e379839b00f3) (w 0x1cca03bc0770db1 0xffa045c34b185a 0x52a07fc17104ea 0x172010c1550042)) (q (w 0x3a202ec1c703da 0x60c0688865013a 0x62c0c2806d1582 0x3424282b3109a) (w 0x30c2a5809880db 0xa6c06581cf0296 0x24d42b381f48133 0x114168409d8f62)))) (q (q (q (w 0x39c1174045859e 0xb3a065c1d51822 0x17bc2fa84d305fa 0x39e11c815d02b2) (w 0x27aa081c16d02e1 0xd2a084c4590b96 0x1c8a093c38f057a 0xd2a094c08d03ee)) (q (w 0x1c7a09bc39b0b82 0x219c21941398ca2 0x4e409480e50b5e 0x3439186f302ee) (w 0x1b6410a82230442 0x4bc209839b0696 0x5ca08dc1e70236 0x42208dc11b026e))) (q (q (w 0x276c0df412983de 0x2f6c00484c70462 0x36c06e840f050a 0x5ac02681a3035e) (w 0x136046848502b6 0x1cc408787a70241 0x28645b4804100fa 0x234391804d102e)) (q (w 0x1c2c09485c90ace 0x27ac22c872708c2 0x2ba020c4850236 0x1724020804d8356) (w 0x46c09489eb08b2 0x20440f04041890a 0x1fc437940af949e 0x1c8c087813900fe))))) (q (q (q (q (w 0x1c2c0b581af015e 0x134287872708c2 0x18dc09484590b92 0x27ac084814f0d3e) (w 0x2be24280410236 0x189437988e50e45 0x2bc50c87310c62 0x159c026814f0d6a)) (q (w 0x1c2c4f584590b92 0x46c094872708c2 0x10624280410e3e 0xa3420984cb0165) (w 0xeb415780b70fc2 0x2694095404d829e 0x2ce5878288815f 0x2964122871905b5))) (q (q (w 0x72002c0050282 0xcc05e857d00d2 0x145c0b58ad90806 0x5045598ba9000a) (w 0x32002c00d0082 0x145c0db401d81de 0x760a0801d011a 0x6cc20281ff0051)) (q (w 0xb401380f500ca 0x2b6400480bf01ae 0x740078a59165a 0x1040a0848502b6) (w 0x2b62002c005001a 0x50400289d90386 0xdea002c00d0082 0x192007c21117ea)))) (q (q (q (w 0x2b200ec0d7005a 0x34c07c828d1686 0x268c209801d0012 0x1a7c096850f0212) (w 0x504242814f0c6e 0x2b645e980bf000a 0x100c10a872d0732 0x76020800d001e)) (q (w 0x36415280c101f1 0x116408080350e3e 0x184040808f0e22 0x56c391801d000e) (w 0x143908141090a 0x1cb456c8bd3017e 0x340078403042a 0x172443840058082))) (q (q (w 0x1f40e7800b0ace 0x23438f87310de6 0x10400286d7016a 0x4fa002c48502b6) (w 0x14243400b80d2 0x760028724801f 0x1bcc002841b0e49 0x1cc422787228053)) (q (w 0x1c7a016c08d029e 0x1c94019c7310132 0xb60028029005a 0x1c9436b808d0065) (w 0xb60028029005a 0x5140aa85b70399 0x3ac39940338542 0x1c8c01482a10066))))))) (q (q (q (q (q (q (w 0x23436b808d0e62 0x30c03d80208067 0xd6019871e8043 0xa4398829b0041) (w 0xb400281430e4a 0x8637980350066 0x161422688631495 0xb601080051432)) (q (w 0x28ac2d681231555 0x58c07b814d054e 0xce010800502d6 0xea201ac3410629) (w 0xaf410d80e50686 0x622020c021000a 0xaa030c00509c2 0x24c0e28067006a))) (q (q (w 0x41c009835d08a2 0x2784045402b80c2 0x1c840b780970db2 0x42a01ac0210052) (w 0x1cc4b082dd0a02 0x1c2c1c7834b022e 0xb4399828b02de 0x84014800f006a)) (q (w 0x49c0b7402d800a 0x76201ac0210052 0x1cb2030c1450fd6 0x1843998a2f0092) (w 0x1c7c0a182950322 0xd40b58199030a 0x1439280210052 0x1672016c723005a)))) (q (q (q (w 0x3240ce80358076 0x140ae80870d16 0x50c01082a70052 0x1c943948af3010e) (w 0xb6002802d0052 0x5bc36c89a90695 0xb60168029012e 0x8401481e502fd)) (q (w 0x1a14320810e8093 0x1041c7828d00f2 0x840028725057a 0x19fc42c88a28083) (w 0x1041a5872d00f2 0x61401980490e66 0x8400287251742 0xb400787230272))) (q (q (w 0xe5432f89c28067 0x203c3ff89bf08ca 0x5740b0814502de 0x2bcc02487330083) (w 0x14007843b0e4a 0x1b5c019802d0052 0xd2c0418856805b 0xa4061816f0ff2)) (q (w 0xa601680050e4a 0x82019caf30081 0xa40a0802d0152 0x206400e40218de6) (w 0xe6c1be834a8053 0x840068017005b 0x2cb404840298052 0x27c06881d317b6))))) (q (q (q (q (w 0x62c0368ac11726 0x132024c0210566 0x31c026c72d0696 0x8400680290e46) (w 0x3401681130826 0x1860a786790042 0x5ac0138a970215 0x2c404d82071602)) (q (w 0x19601080050316 0x159c43884770b91 0x1064032807f02aa 0x343988723008e) (w 0x1c942018ad90042 0x196002848700c2 0x16bc101887d0659 0x9f414681b502da))) (q (q (w 0x57c35684d301ce 0x8e400281590c52 0xf7c1a9849e80cf 0x27042a983870d12) (w 0x19c1f983f5019a 0x30c32d84ad0826 0x14392815f0d5a 0xd9c15540698472)) (q (w 0xc7c18c8193008a 0x29c1fd82fd1412 0x19a401084d300ce 0x18a40af862f0186) (w 0x8e4002872502b2 0x2f4c15c8a36808b 0x2f4a033c1410042 0x19c504800b017e)))) (q (q (q (w 0x4c422c80450192 0xb4390871f00d2 0x19439180470092 0x504010800d090e) (w 0x53c33c840315b2 0x682016c00500c2 0x1163778021004e 0x1bc22a8b7b0175)) (q (w 0x841208b250292 0x2ce402240478dde 0x16bc2728586808b 0x28240b58a11018a) (w 0x3a024c02106fe 0x4ec010800d008a 0x122032c681005a 0x2ce4032800f138a))) (q (q (w 0x84006802d0276 0x105c32d803c8093 0xabc0618173082a 0x10ec3968af30696) (w 0x13d40028725001e 0x2ca01ec02d0092 0x324395816b0206 0x1c9418e87310172)) (q (w 0x1406186690362 0xf4010800d0e52 0xec11e4049805a 0xee01082b30b62) (w 0x3b406480350165 0x574345803b0826 0x1240b58729063a 0x8400681b10e4a)))))) (q (q (q (q (q (w 0x34104802d000a 0xb5400440358042 0x121c20c8731007e 0x32406880d501da) (w 0x14010800d00de 0x84006801d0412 0x16200ec02d006a 0x16bc2d8821504d6)) (q (w 0x1cc40798a1102d6 0x8400684130832 0x7400380e30e4a 0x69a01ac0050006) (w 0xd40a2809508b2 0x19a4392805700b6 0x3c002802d0186 0x2fc02c85b0806b))) (q (q (w 0x1cc4079816b0572 0x38c39284130832 0x14001801d000e 0x84006821500ee) (w 0x83c0cb4007801e 0xebc22b80550406 0x1c0a2809508b2 0xd410a8077022a)) (q (w 0x1c94010800d0006 0xb40618669003a 0x21ca001c00f000a 0x1c3a003c197010a) (w 0x6410140238046 0x8c00ac0fb002a 0x1c0b582b9017e 0x1cc4079821500ee)))) (q (q (q (w 0x8400684130832 0x1400e8725005a 0xf400181dd001e 0x1e10a80068033) (w 0x5c4391811f0e3d 0x8e0a7863700a6 0x8421a80af0095 0x2fc01182b9002a)) (q (w 0x1c10a816b00ee 0x25406483f7041e 0xc0ee801901da 0x84006800f0e52) (w 0x30c334801d0e4a 0x82401e8005005a 0x1a02001c021001a 0x840068051003a))) (q (q (w 0xe00284870006 0xe001804d0e45 0xa142d6826517b5 0x2f9c00940078566) (w 0x9c18e872d0362 0x100c3778045008e 0x840068729090e 0xc392802d0276)) (q (w 0x1c3984015800a 0x3410a872d0d4e 0x5c40b684030042 0x1ca40028725063a) (w 0x13c001872b005a 0x127418e84b30996 0x8400687290806 0x1cac0028725005a))))) (q (q (q (q (w 0x196c34580150006 0x82003c0c302ba 0xc2018015906a 0x1414287812c8033) (w 0x1cb44ae8399069e 0x1a7c392813b0032 0x14061865b029e 0x154a00cc02d0e52)) (q (w 0xd4c1ac815101fe 0x854396895d099e 0xc740b884b302f6 0x1c7c3928021001a) (w 0x30c334865b000e 0x574345815f0d5a 0x1ca424e8403000a 0xc00c872b005a))) (q (q (w 0x1e5fa80208007 0x3c5fa821100d5 0x66010800d0006 0x3400c82cb006d) (w 0xa12001c0030042 0x840c582a501d2 0x3dc5ad40198006 0x7600180210572)) (q (w 0x72c07e81eb0021 0x282400d40238006 0x840bf8c07134a 0x67c2e4401b8006) (w 0x5ba016c00301fa 0x85405240358f7e 0x37c37781250012 0x840068003020e)))) (q (q (q (w 0x2b640c74037801e 0x1aa01dc0310e46 0xf60078021106a 0xdc01e80110075) (w 0x64007806b0006 0x5f2008c021001a 0x143c0bc80318062 0x104c21a85ad15c2)) (q (w 0x5d407b801d0572 0x1c8c56c80210022 0x32008c00f0006 0x3c010806b0c22) (w 0x18c01040118022 0x8403580110077 0x27140384011801e 0x114c22480ab027a))) (q (q (w 0x41c06f80370dde 0x5a4007800d0006 0x72a01bc021017e 0xfe001803d88ee) (w 0x1c8c022c2e7031d 0x3400c84030e42 0x4401f87330042 0x840068215001e)) (q (w 0x1cac250872c8033 0x640118332807f 0x2a00cc011006e 0x11c4000803502a6) (w 0x104c21a8a090046 0x6401c8175003a 0x8400880bf001e 0x33c2c8400b8006)))))))) (q (q (q (q (q (w 0x2c2c28384550896 0x4c0e4805f021a 0x340018005020e 0x4e007816b0042) (w 0x6601082090019 0x7600784771019 0x3c2011c0450e41 0x1c9401186df0736)) (q (w 0x1ccc00c803e8047 0x2c009816b003a 0x401740138022 0x1ccc010800d0056) (w 0x5ac00880030036 0x2e00780130016 0x1c9410787bf01c1 0xec010800d000a))) (q (q (w 0x46005803b0806 0x297c10784130069 0x2c01d84030022 0x412005c021001a) (w 0xc07480fd15ba 0x9c42844011801e 0x440b581c90a46 0x460078021001a)) (q (w 0x1ca439684190c79 0x83c01d84030e62 0x8400680110027 0x4600580050e4a) (w 0x4456c80310e45 0x1cc420c80328033 0x1c94007843b0006 0x1ccc201800b000a)))) (q (q (q (w 0xd7c06540118022 0xa9401387d50222 0x18440078021001a 0x3400c8011042a) (w 0x8400680130042 0x4600580050e4a 0x5ac010820f0019 0x1dc23b81cb141e)) (q (w 0xd1a009c00f0006 0x1c94398807f0832 0x11dc2018011000a 0x3c00987bf00ee) (w 0x66191800e8027 0x5ac01e8011003d 0x6e00c800f0006 0x84006820d0025))) (q (q (w 0x1401140138036 0x4c00884030e66 0x6e10a872c8023 0x1cc439484190546) (w 0x1c94010800d0022 0x4c399800b000a 0x282429081788023 0xc0108181086a)) (q (w 0x16b430584ee8027 0x3dc21a8a0903aa 0xc0b38163004e 0x84159800f001a) (w 0x76010800d17a6 0x1ccc00e8403005d 0x2c01082b30026 0x4a00ec00f0022))))) (q (q (q (q (w 0x3c01080191422 0xd2c1d080a08027 0x1fe40208403002a 0x30c044865b0cd2) (w 0xc010872915e6 0x1ccc00287250876 0x2c008801d0026 0x27400d4011801e)) (q (w 0x1c94010800d0832 0x1cc42018003094e 0x1ad406186690e52 0x2c0028011029e) (w 0x1b640eb89a68027 0xd2c1cd80c9041e 0x10640098017010e 0x3400187310e52))) (q (q (w 0x2c00287250042 0xebc09a81548027 0x19a4001809500fe 0x4c39884190186) (w 0x4425380050e4a 0x17431340138016 0xe1c19f8075069e 0x4441cd816f15ce)) (q (w 0x2f4c32d80770db2 0x1ca457980090186 0x6940c380050e4a 0xc0058011094e) (w 0x4c15987d5001e 0x1cca00ac021001a 0x2541d781950066 0x10ec00180210112)))) (q (q (w 0x30c33484a70e4a 0x3c0088005002a 0x2f4a00ac0130016 0x840068003030e) (w 0x474016810c802f 0x100c00b80010006 0x442538013002a 0x6f2000c0030016)) (w 0xb5457d80090232 0x3400180050266 0x1a04004c00f0042 0xb8002))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1573050),(1,115),(2,215),(3,12953444509),(4,1532087),(5,16644571168),(6,1425561),(7,218),(16,152),(18,12953444385),(20,2031648),(32,37783138125978318301347872),(33,136902151200943),(48,15503720480),(59,120409006768272),(68,75264118638075766801055833),(69,136898929459281),(81,105565667057697),(183,5906235424),(1401,15435751495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x1041cd808b0db1 0x84579808902de 0x1c94007843b0006 0x4004800500c2) (w 0x28c00040038016 0x60018021001a 0xa4108804300ed 0x3c010800d000e)) (w 0x3400080250002 0x42 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h88 h94 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u24 := (R u88 Z1182 88)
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
  have good : Claims4 f s2082677 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u88 Z1158 88),(R u111 Z2197 111),Z3399⟩,⟨Z329,Z1370,(R Z2378 u112 112),Z3762⟩,⟨Z618,(R Z1629 u31 31),Z2733,Z3934⟩,⟨Z950,(R u98 Z1950 98),Z3001,Z4155⟩⟩,⟨⟨(R u65 Z127 65),(R u88 Z1227 88),(R u48 Z2235 48),Z3543⟩,⟨(R u1 Z421 1),Z1413,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3827⟩,⟨(R Z668 u79 79),(R u39 Z1765 39),Z2787,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R u48 Z2028 48),(R Z3094 u59 59),(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z498,Z1440,Z2636,Z3874⟩,⟨Z777,(R u98 Z1829 98),(R u88 Z2901 88),Z4034⟩,⟨Z1039,(R Z2088 u33 33),(R Z3201 u61 61),Z1039⟩⟩,⟨⟨Z275,(R u82 Z1316 82),(R u48 Z2333 48),Z3706⟩,⟨(R Z560 u79 79),Z1501,Z2682,Z3907⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1900 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),Z4069⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),(R u63 (R u48 Z3274 48) 63),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u88 Z1212 88),(R u111 Z2207 111),Z3488⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1392 u95 95) u123 123),(R u48 Z2446 48),Z3774⟩,⟨Z638,(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨Z960,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3010,Z4160⟩⟩,⟨⟨Z139,(R u88 Z1231 88),Z2252,Z3579⟩,⟨(R u65 Z437 65),Z1425,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z691,Z1782,Z2794,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),(R (R Z2059 u103 103) u112 112),Z3117,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1271,(R u111 Z2303 111),Z3639⟩,⟨Z512,Z1446,(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨(R u48 Z792 48),(R u98 Z1840 98),Z2921,Z4045⟩,⟨Z1053,Z2102,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1053⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R u48 Z2343 48),Z3722⟩,⟨Z575,Z1506,Z2692,Z3914⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2966,Z4077⟩,⟨(R u82 Z1108 82),(R u98 Z2158 98),Z3325,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 Z1216 88),(R Z2220 u123 123),Z3495⟩,⟨Z388,Z1398,(R u48 (R Z2456 u47 47) 48),Z3801⟩,⟨Z651,(R u98 Z1736 98),Z2755,Z3950⟩,⟨(R Z964 u81 81),(R u48 (R u39 Z2013 39) 48),(R Z3017 u114 114),Z4164⟩⟩,⟨⟨Z177,Z1235,Z2259,Z3596⟩,⟨(R u65 Z446 65),Z1429,Z2604,Z3848⟩,⟨Z704,Z1799,(R Z2804 u114 114),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1011 82),Z2065,(R (R Z3122 u123 123) u128 128),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1280,(R u111 Z2313 111),Z3668⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),Z2656,Z3885⟩,⟨(R u48 Z797 48),(R u39 Z1854 39),(R (R Z2935 u59 59) u61 61),Z4050⟩,⟨Z1063,(R Z2114 u97 97),(R u63 Z3266 63),Z1063⟩⟩,⟨⟨(R Z296 u66 66),Z1343,Z2362,Z3737⟩,⟨Z604,Z1513,(R Z2697 u114 114),Z3918⟩,⟨Z924,(R u98 Z1932 98),(R Z2989 u50 50),Z4123⟩,⟨(R u82 Z1121 82),Z2170,Z3335,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 Z1223 88),(R u48 Z2229 48),Z3538⟩,⟨Z397,Z1403,(R u48 (R Z2460 u47 47) 48),Z3813⟩,⟨Z663,(R u39 Z1751 39),(R Z2776 u50 50),Z3959⟩,⟨Z970,(R u48 (R u39 Z2019 39) 48),Z3087,Z970⟩⟩,⟨⟨(R Z190 u66 66),Z1248,(R Z2275 u112 112),Z3615⟩,⟨(R u65 Z452 65),Z1436,(R (R Z2620 u55 55) u59 59),Z3861⟩,⟨(R Z720 u94 94),(R u34 Z1814 34),(R (R Z2881 u24 24) u55 55),Z4028⟩,⟨Z1027,Z2076,Z3197,Z1027⟩⟩,⟨⟨(R u65 Z238 65),Z1288,Z2329,Z3684⟩,⟨Z548,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2678,(R (R Z3897 u15 15) u79 79)⟩,⟨Z820,(R u39 Z1868 39),Z2948,Z4061⟩,⟨(R Z1070 u81 81),(R u34 Z2131 34),(R u63 (R u48 Z3270 48) 63),(R Z1070 u81 81)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1364 u31 31) u59 59),Z2374,Z3758⟩,⟨Z614,Z1525,(R (R Z2721 u55 55) u61 61),Z3924⟩,⟨Z936,(R u98 Z1942 98),Z2994,Z4131⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3352,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),Z2200,Z3441⟩,⟨Z332,Z1381,(R Z2379 u112 112),Z3763⟩,⟨Z624,(R (R Z1630 u24 24) u31 31),Z2736,Z3935⟩,⟨Z951,Z1955,Z3003,Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1228 88),(R u48 Z2236 48),Z3560⟩,⟨(R u1 Z423 1),Z1421,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3828⟩,⟨(R Z670 u79 79),(R Z1770 u33 33),Z2788,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u48 Z2031 48),(R Z3096 u59 59),(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u1 Z207 1),Z1265,(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨(R Z507 u66 66),Z1441,(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z789,(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R Z1044 u17 17),(R Z2089 u33 33),Z3220,(R Z1044 u17 17)⟩⟩,⟨⟨Z281,(R u82 Z1322 82),Z2339,Z3716⟩,⟨(R Z564 u79 79),Z1502,Z2683,Z3908⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1901 u97 97) u103 103),(R Z2963 u125 125),Z4073⟩,⟨(R u18 Z1082 18),(R u98 Z2152 98),Z3317,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨Z88,(R u88 Z1213 88),(R u111 Z2209 111),Z3489⟩,⟨(R Z377 u24 24),(R (R Z1393 u95 95) u123 123),(R u48 Z2448 48),Z3787⟩,⟨(R Z639 u15 15),(R u34 Z1723 34),(R Z2751 u125 125),(R (R Z3940 u15 15) u79 79)⟩,⟨Z961,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3013 u114 114),Z4161⟩⟩,⟨⟨(R Z165 u2 2),(R u88 Z1232 88),Z2253,Z3589⟩,⟨(R u65 Z440 65),Z1426,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3832⟩,⟨Z694,Z1792,Z2799,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1007 82) 88),(R (R Z2061 u103 103) u112 112),(R (R Z3118 u123 123) u128 128),(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R u111 Z2304 111),Z3641⟩,⟨Z522,Z1447,Z2647,Z3882⟩,⟨(R u48 Z793 48),(R u98 Z1841 98),Z2922,Z4046⟩,⟨Z1057,Z2106,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1057⟩⟩,⟨⟨Z289,(R u82 Z1334 82),(R u48 Z2344 48),Z3724⟩,⟨Z595,Z1507,Z2693,Z3915⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1910 34),Z2972,Z4078⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3327,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u88 Z1217 88),Z2223,Z3496⟩,⟨(R u88 Z391 88),Z1399,(R u48 (R Z2457 u47 47) 48),Z3803⟩,⟨Z652,(R u98 Z1739 98),Z2757,Z3951⟩,⟨(R Z965 u81 81),(R u39 Z2014 39),Z3071,Z4165⟩⟩,⟨⟨Z184,Z1236,Z2265,Z3602⟩,⟨(R u65 Z447 65),Z1430,(R (R Z2615 u55 55) u59 59),Z3854⟩,⟨Z708,(R u34 Z1802 34),(R Z2805 u114 114),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1012 82),Z2067,Z3177,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),(R u111 Z2315 111),Z3670⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),Z2664,Z3886⟩,⟨Z814,(R u39 Z1855 39),(R (R Z2938 u59 59) u61 61),Z4055⟩,⟨Z1064,(R Z2115 u97 97),(R u63 (R u48 Z3267 48) 63),Z1064⟩⟩,⟨⟨(R Z298 u66 66),Z1349,Z2363,Z3738⟩,⟨Z610,Z1514,(R Z2699 u114 114),(R (R Z3919 u15 15) u79 79)⟩,⟨Z926,(R u98 Z1936 98),(R Z2990 u50 50),Z4127⟩,⟨Z1129,Z2174,Z3337,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u88 Z1224 88),(R u48 Z2230 48),Z3539⟩,⟨(R u88 Z399 88),Z1404,Z2488,Z3816⟩,⟨Z664,(R u39 Z1752 39),Z2781,Z3960⟩,⟨(R u18 Z972 18),(R u48 (R u39 Z2020 39) 48),Z3091,(R u18 Z972 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1254,Z2276,Z3616⟩,⟨Z459,Z1437,Z2623,Z3866⟩,⟨(R Z721 u94 94),(R u98 Z1826 98),(R (R Z2883 u24 24) u55 55),Z4030⟩,⟨Z1032,Z2077,(R Z3198 u61 61),Z1032⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R u48 Z2330 48),Z3686⟩,⟨Z554,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2679,Z3901⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1877 u33 33),Z2958,Z4063⟩,⟨(R Z1072 u81 81),(R u34 Z2134 34),(R u63 Z3271 63),(R Z1072 u81 81)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1366 u31 31) u59 59),Z2375,Z3759⟩,⟨Z615,Z1606,(R (R Z2722 u55 55) u61 61),Z3925⟩,⟨Z937,(R u98 Z1943 98),Z2995,Z4132⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3357,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 Z1210 88),(R u111 Z2201 111),Z3445⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1389 u95 95) u123 123),(R u127 (R u111 Z2420 111) 127),Z3764⟩,⟨Z628,(R (R Z1631 u24 24) u31 31),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨Z952,(R u39 Z1962 39),Z3004,Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1229 88),(R u48 Z2240 48),Z3572⟩,⟨(R u1 Z424 1),Z1423,Z2525,Z3829⟩,⟨Z671,Z1780,Z2789,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u82 Z998 82),Z2053,Z3111,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1267,(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨(R Z509 u66 66),Z1442,(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨(R u48 Z790 48),(R u98 Z1837 98),Z2912,Z4040⟩,⟨Z1051,Z2093,(R (R Z3224 u125 125) u128 128),Z1051⟩⟩,⟨⟨Z282,(R u82 Z1323 82),(R u48 Z2341 48),Z3719⟩,⟨Z565,Z1503,Z2690,Z3912⟩,⟨(R u82 Z906 82),(R (R Z1904 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z4074⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3318,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u88 Z1214 88),Z2211,Z3491⟩,⟨(R Z378 u24 24),Z1394,(R u48 Z2450 48),Z3789⟩,⟨(R Z640 u15 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2752 u119 119) u125 125),Z3945⟩,⟨Z962,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3015 u114 114),Z4162⟩⟩,⟨⟨Z172,(R u88 Z1233 88),Z2257,Z3591⟩,⟨(R u65 Z441 65),Z1427,Z2594,Z3835⟩,⟨Z698,(R (R Z1794 u97 97) u103 103),(R Z2801 u114 114),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1008 82) 88),(R (R Z2062 u103 103) u112 112),(R (R Z3119 u123 123) u128 128),(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R u65 Z226 65),Z1274,(R u111 Z2306 111),Z3651⟩,⟨Z528,Z1455,Z2652,Z3883⟩,⟨(R u48 Z795 48),Z1850,(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨Z1058,Z2109,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1058⟩⟩,⟨⟨Z293,(R Z1337 u94 94),(R u48 Z2345 48),Z3733⟩,⟨Z598,Z1509,(R Z2695 u114 114),Z3916⟩,⟨Z917,(R u34 Z1912 34),Z2977,Z4120⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u98 Z2161 98),Z3328,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 Z1218 88),(R u48 Z2224 48),Z3525⟩,⟨(R u88 Z393 88),Z1400,(R u48 (R Z2458 u47 47) 48),Z3806⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2767,Z3955⟩,⟨(R Z966 u81 81),(R u48 (R u39 Z2016 39) 48),Z3085,Z4167⟩⟩,⟨⟨Z185,Z1242,Z2269,Z3613⟩,⟨(R u65 Z449 65),Z1432,(R (R Z2616 u55 55) u59 59),Z3858⟩,⟨(R Z718 u94 94),(R u34 Z1810 34),Z2859,Z4023⟩,⟨Z1023,Z2068,Z3194,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R Z1285 u81 81),(R u111 Z2317 111),Z3680⟩,⟨Z546,(R (R Z1473 u31 31) u61 61),Z2665,Z3895⟩,⟨Z815,(R u39 Z1866 39),Z2946,Z4059⟩,⟨Z1065,Z2117,(R u63 Z3268 63),Z1065⟩⟩,⟨⟨Z300,Z1355,Z2364,Z3739⟩,⟨Z612,Z1515,Z2700,Z3922⟩,⟨Z934,(R u98 Z1937 98),(R Z2991 u50 50),Z4128⟩,⟨(R (R Z1150 u24 24) u31 31),Z2179,Z3339,(R (R Z1150 u24 24) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u88 Z1225 88),Z2231,Z3540⟩,⟨Z401,Z1407,Z2499,Z3823⟩,⟨(R Z666 u79 79),(R u39 Z1763 39),Z2782,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u18 Z973 18),(R u39 Z2021 39),(R Z3092 u59 59),(R u18 Z973 18)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1260 u17 17),Z2281,Z3617⟩,⟨Z486,Z1438,Z2624,Z3868⟩,⟨(R Z722 u94 94),(R u98 Z1827 98),(R (R Z2884 u24 24) u55 55),Z4031⟩,⟨Z1037,Z2080,(R Z3199 u61 61),Z1037⟩⟩,⟨⟨Z244,(R u18 Z1303 18),(R u48 Z2331 48),Z3688⟩,⟨Z558,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2680,Z3902⟩,⟨(R (R Z826 u79 79) u112 112),Z1886,(R (R Z2959 u123 123) u125 125),Z4064⟩,⟨(R Z1074 u81 81),(R u98 Z2145 98),(R u63 (R u48 Z3272 48) 63),(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1367 u31 31) u59 59),(R Z2376 u112 112),Z3760⟩,⟨Z616,Z1618,(R (R Z2724 u55 55) u61 61),Z3929⟩,⟨Z948,(R u98 Z1948 98),Z2997,Z4153⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3378,(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u88 Z1211 88),(R u111 Z2203 111),Z3452⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1390 u95 95) u123 123),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3765⟩,⟨Z637,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨Z953,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3007,Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1230 88),(R u48 Z2242 48),Z3575⟩,⟨(R u1 Z426 1),Z1424,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z680,Z1781,Z2793,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u82 Z999 82),Z2056,Z3112,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1268,(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨(R Z510 u66 66),Z1444,(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨Z791,(R u98 Z1839 98),Z2920,Z4044⟩,⟨Z1052,Z2096,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1052⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R u48 Z2342 48),Z3721⟩,⟨Z571,Z1504,Z2691,Z3913⟩,⟨(R u82 Z907 82),Z1905,Z2965,Z4075⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u98 Z2157 98),Z3321,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u88 Z1215 88),(R u111 Z2214 111),Z3493⟩,⟨Z384,Z1395,(R u48 Z2453 48),Z3794⟩,⟨Z650,(R u98 Z1735 98),Z2753,Z3946⟩,⟨Z963,Z2011,(R Z3016 u114 114),Z4163⟩⟩,⟨⟨Z175,(R u88 Z1234 88),Z2258,Z3595⟩,⟨(R u65 Z443 65),Z1428,Z2598,Z3837⟩,⟨Z701,(R (R Z1795 u97 97) u103 103),(R Z2802 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2064,(R (R Z3120 u123 123) u128 128),(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2309,Z3661⟩,⟨Z532,(R (R Z1469 u31 31) u61 61),Z2653,Z3884⟩,⟨(R u48 Z796 48),Z1852,(R (R Z2934 u59 59) u61 61),Z4049⟩,⟨Z1059,(R Z2112 u97 97),(R u63 Z3265 63),Z1059⟩⟩,⟨⟨(R Z294 u66 66),Z1341,Z2361,Z3735⟩,⟨Z603,Z1510,(R Z2696 u114 114),Z3917⟩,⟨Z922,(R u34 Z1916 34),Z2978,Z4122⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u98 Z2163 98),Z3333,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 Z1222 88),(R u48 Z2228 48),Z3536⟩,⟨(R u88 Z395 88),Z1401,(R u48 (R Z2459 u47 47) 48),Z3808⟩,⟨Z654,Z1746,Z2768,Z3957⟩,⟨(R Z967 u81 81),(R u39 Z2017 39),Z3086,(R Z967 u81 81)⟩⟩,⟨⟨Z186,Z1247,(R Z2271 u112 112),Z3614⟩,⟨(R u65 Z450 65),Z1433,(R (R Z2619 u55 55) u59 59),Z3860⟩,⟨Z719,(R u34 Z1811 34),(R Z2880 u55 55),Z4024⟩,⟨Z1025,Z2070,Z3196,Z1025⟩⟩,⟨⟨(R u65 Z237 65),(R Z1286 u81 81),(R Z2327 u125 125),Z3682⟩,⟨Z547,Z1490,(R Z2670 u50 50),Z3896⟩,⟨Z817,(R u39 Z1867 39),Z2947,Z4060⟩,⟨Z1069,(R u34 Z2122 34),(R u63 Z3269 63),Z1069⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1363 u31 31) u59 59),Z2365,Z3756⟩,⟨Z613,Z1516,Z2710,Z3923⟩,⟨Z935,(R u98 Z1938 98),Z2992,Z4129⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2185,Z3341,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u88 Z1226 88),Z2233,Z3542⟩,⟨(R u1 Z417 1),Z1412,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826⟩,⟨(R Z667 u79 79),(R u39 Z1764 39),Z2783,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u18 Z974 18),(R u48 Z2025 48),(R Z3093 u59 59),(R u18 Z974 18)⟩⟩,⟨⟨Z194,Z1262,Z2294,Z3618⟩,⟨Z497,Z1439,Z2630,Z3873⟩,⟨(R Z723 u94 94),(R u98 Z1828 98),(R u88 Z2898 88),Z4032⟩,⟨Z1038,Z2083,(R Z3200 u61 61),Z1038⟩⟩,⟨⟨(R Z272 u2 2),(R u18 Z1306 18),(R u48 Z2332 48),Z3697⟩,⟨(R Z559 u79 79),(R (R Z1499 u95 95) u125 125),Z2681,Z3903⟩,⟨(R (R Z827 u79 79) u112 112),Z1898,(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨Z1076,(R u98 Z2148 98),(R u63 Z3273 63),Z1076⟩⟩,⟨⟨(R u39 Z319 39),Z1369,(R Z2377 u112 112),Z3761⟩,⟨Z617,(R (R Z1628 u24 24) u31 31),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨Z949,(R u98 Z1949 98),Z2998,Z4154⟩,⟨(R u88 Z1156 88),(R (R Z2196 u47 47) u59 59),Z3397,(R u88 Z1156 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
