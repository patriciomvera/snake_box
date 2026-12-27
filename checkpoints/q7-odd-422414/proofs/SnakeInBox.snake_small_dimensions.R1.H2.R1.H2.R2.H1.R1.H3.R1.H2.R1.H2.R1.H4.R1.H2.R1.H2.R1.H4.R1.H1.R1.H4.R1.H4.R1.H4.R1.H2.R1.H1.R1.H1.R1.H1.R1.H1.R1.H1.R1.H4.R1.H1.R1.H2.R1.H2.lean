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
private def s2577228 : Store4 := (node (node (node (node (node (lf 155655) (lf 1515669) (lf 139103053766861) (lf 12483493946)) (node (lf 113811198697607) (lf 106115490054320) (lf 59380809154602) (lf 138550679928886)) (node (lf 120407060603027) (lf 99740291179273090748661770) (lf 133605831098546) (lf 138555109113976)) (node (lf 102816082649227) (lf 8929188018558074372242) (lf 3178801) (lf 102816082649227))) (node (node (lf 10134560903) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 12215091254)) (node (lf 10403111059) (lf 1679555) (lf 68726792478797) (lf 1572965)) (node (lf 990895282651873428) (lf 7315497035) (lf 16712114389) (lf 990895282651873428)) (node (lf 26941189349415) (lf 5839044630) (lf 3260741) (lf 26941189349415))) (node (node (lf 5033287691) (lf 1531963) (lf 56631426072614) (lf 12482723875)) (node (lf 3691175943) (lf 118211393167559) (lf 16175194319) (lf 16913031292)) (node (lf 56628003282983) (lf 999912930287337614) (lf 8389558332) (lf 56628003282983)) (node (lf 62125695688749) (lf 999917328870719638) (lf 3342697) (lf 62125695688749))) (node (node (lf 112710479126669) (lf 102816283967642) (lf 66528037642281) (lf 119858445107246)) (node (lf 101715094462601) (lf 14564270279) (lf 132507124990128) (lf 15435874405)) (node (lf 3288670247) (lf 63227757748243) (lf 3227907) (lf 3288670247)) (node (lf 11289920815357025861650) (lf 122610379350227) (lf 1573008) (lf 11289920815357025861650)))) (node (node (node (lf 1597575) (lf 1499191) (lf 139103053652125) (lf 13825671246)) (node (lf 97316511015049) (lf 106115490054320) (lf 130307900334251) (lf 119859250413626)) (node (lf 120409073868947) (lf 129207314784459) (lf 68727329415253) (lf 120409073868947)) (node (lf 102266259726474) (lf 14564368595) (lf 3162419) (lf 102266259726474))) (node (node (lf 11208351879) (lf 66524279136297) (lf 128658297348290) (lf 1597596)) (node (lf 14161240211) (lf 1745101) (lf 110016382146554406048989228) (lf 16241918066)) (node (lf 221207) (lf 13758980237) (lf 8121122872) (lf 221207)) (node (lf 26391433494542) (lf 119311441748119) (lf 3342663) (lf 26391433494542))) (node (node (lf 10403029131) (lf 32439015923739) (lf 131407143526567) (lf 14630469667)) (node (lf 100615582834835) (lf 118210990497927) (lf 16040943791) (lf 128656685744206)) (node (lf 56628003266567) (lf 8781650092016033906830) (lf 139104127525053) (lf 56628003266567)) (node (lf 106114751783057) (lf 119311441666201) (lf 3277173) (lf 106114751783057))) (node (node (lf 3154239499) (lf 173731159187500) (lf 132506789404873) (lf 131953073193006)) (node (lf 972861642219094152) (lf 14564270217) (lf 64329148424243) (lf 16643981413)) (node (lf 7046832169) (lf 120410953392339) (lf 3350935) (lf 7046832169)) (node (lf 12550824083) (lf 121510733373595) (lf 14630912090) (lf 12550824083)))) (node (node (node (lf 106662426919046) (lf 30790016974870) (lf 1135028616763637916) (lf 15436284006)) (node (lf 96766755192968) (lf 811075) (lf 1071986469458690218) (lf 131953878499386)) (node (lf 981886983751221386) (lf 120410416439435) (lf 139104933028083) (lf 981886983751221386)) (node (lf 1053944579064422538) (lf 14832836821) (lf 3277113) (lf 1053944579064422538))) (node (node (lf 13356032135) (lf 12416639129) (lf 860261) (lf 1278053)) (node (lf 117108257235091) (lf 56630687899719) (lf 139104127639757) (lf 13826023502)) (node (lf 1745010702) (lf 1062970472097464460) (lf 136905574121688) (lf 1745010702)) (node (lf 97318524477583) (lf 122609976631495) (lf 3162451) (lf 97318524477583))) (node (node (lf 11476787339) (lf 32438948806682) (lf 8781695141208057757862) (lf 16912449571)) (node (lf 118209782161559) (lf 127008023044231) (lf 1974385) (lf 119861129461846)) (node (lf 100617059360903) (lf 925773) (lf 139104060407996) (lf 100617059360903)) (node (lf 131954281685166) (lf 977398781112287384) (lf 3187075) (lf 131954281685166))) (node (node (lf 5301723143) (lf 12685107357) (lf 136355080093896) (lf 102266795671606)) (node (lf 1269787) (lf 50033081294923) (lf 63779392602162) (lf 138553901154406)) (node (lf 58827026571307) (lf 120410819158163) (lf 3227941) (lf 58827026571307)) (node (lf 133603213631667) (lf 999920078253867210) (lf 16107307120) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 14967038159) (lf 16644243576)) (node (lf 5570256915) (lf 1859779) (lf 1941613) (lf 1597632)) (node (lf 121506572181645) (lf 8634004080183119200394) (lf 16980549875) (lf 121506572181645)) (node (lf 4094042157) (lf 1761367) (lf 3309885) (lf 4094042157))) (node (node (lf 110511187435657) (lf 12953526425) (lf 56631493189671) (lf 16241623154)) (node (lf 1237015) (lf 56630687883271) (lf 138554371817676) (lf 15705071722)) (node (lf 811043) (lf 43435743043599) (lf 136904768684216) (lf 811043)) (node (lf 1071953480082866318) (lf 999917878962176198) (lf 3162467) (lf 1071953480082866318))) (node (node (lf 13624500363) (lf 103366643826858) (lf 66528037642343) (lf 11677491246)) (node (lf 963853893275631750) (lf 1646665) (lf 62129655578672) (lf 128657491050586)) (node (lf 100067236438150) (lf 63227757764691) (lf 1949918) (lf 100067236438150)) (node (lf 32439284424723) (lf 6107578442) (lf 1179683) (lf 32439284424723))) (node (node (lf 96216999387271) (lf 16980123837) (lf 59930565173291) (lf 119858981978166)) (node (lf 6107127819) (lf 50033081278475) (lf 134156727894226) (lf 133057014022256)) (node (lf 58827026554891) (lf 133605092909203) (lf 3211559) (lf 58827026554891)) (node (lf 1548467) (lf 990912328639266970) (lf 1278104) (lf 1548467))))) (node (node (node (node (lf 9518817198302440800262) (lf 2007225) (lf 121510733389981) (lf 1573016)) (node (lf 927837190347636870) (lf 12953551032) (lf 58830449360938) (lf 12886425658)) (node (lf 102814874558603) (lf 120410416455883) (lf 2007157) (lf 102814874558603)) (node (lf 129205167055019) (lf 8929206032956583854226) (lf 3244337) (lf 129205167055019))) (node (node (lf 11208302727) (lf 101167352037526) (lf 106994141352965631956762658) (lf 12483526714)) (node (lf 12013723795) (lf 1745091) (lf 68726792478765) (lf 15436611686)) (node (lf 990895282651873420) (lf 893005) (lf 2039929) (lf 990895282651873420)) (node (lf 25841409253391) (lf 47834259308566) (lf 3293509) (lf 25841409253391))) (node (node (lf 2885902347) (lf 33539064487979) (lf 128108608643271) (lf 1572899)) (node (lf 5838659591) (lf 127007486189767) (lf 16175194287) (lf 119860592590926)) (node (lf 56628540153895) (lf 1071970524325265550) (lf 8389492796) (lf 56628540153895)) (node (lf 62125695688745) (lf 136903762043093) (lf 3309933) (lf 62125695688745))) (node (node (lf 112159850864778) (lf 1548349) (lf 108807456308923179341512744) (lf 11677769774)) (node (lf 119307280507017) (lf 15638012103) (lf 132507124957360) (lf 15704342629)) (node (lf 3825541159) (lf 63228026183699) (lf 3285391) (lf 3825541159)) (node (lf 12550856883) (lf 122610379350171) (lf 1179715) (lf 12550856883)))) (node (node (node (lf 1204363) (lf 31339772796967) (lf 1135028616763703500) (lf 14362542166)) (node (lf 792713258540826760) (lf 581699) (lf 130307900137643) (lf 12483076154)) (node (lf 120409073868939) (lf 120410282221707) (lf 68727597867093) (lf 120409073868939)) (node (lf 128655344124075) (lf 14832804051) (lf 3277107) (lf 128655344124075))) (node (node (lf 13355835527) (lf 171527639580712) (lf 133056343859394) (lf 13825704014)) (node (lf 14161436819) (lf 116561924391106) (lf 110016824881924623227781164) (lf 16644571256)) (node (lf 221199) (lf 15906611405) (lf 8121024568) (lf 221199)) (node (lf 25841342136334) (lf 122610110881991) (lf 3162443) (lf 25841342136334))) (node (node (lf 11476770955) (lf 32989308665898) (lf 127008828350631) (lf 15435874339)) (node (lf 118207768879251) (lf 127008023109831) (lf 16040911055) (lf 131955220676686)) (node (lf 56628540137479) (lf 647245) (lf 139104597410012) (lf 56628540137479)) (node (lf 132504104607919) (lf 136903762043033) (lf 3309941) (lf 132504104607919))) (node (node (lf 5301723147) (lf 12953559227) (lf 136904835915977) (lf 133052584837166)) (node (lf 972878684850667668) (lf 15638012041) (lf 63228563054643) (lf 128658296356966)) (node (lf 7046897705) (lf 133605092925651) (lf 3244315) (lf 7046897705)) (node (lf 16308986035) (lf 122610245066955) (lf 1179749) (lf 16308986035)))) (node (node (node (lf 1105927) (lf 30790016876566) (lf 1135028616360984732) (lf 15704719466)) (node (lf 96766755176584) (lf 1630403) (lf 1071986469458493610) (lf 136351925076026)) (node (lf 121506572230805) (lf 129206509461643) (lf 136905641320661) (lf 121506572230805)) (node (lf 3288703019) (lf 16443449557) (lf 3309881) (lf 3288703019))) (node (node (lf 7305658333200028598407) (lf 16711622839) (lf 893029) (lf 15436316774)) (node (lf 10537312403) (lf 56630687948871) (lf 139104396091597) (lf 14362894422)) (node (lf 319523) (lf 1695823) (lf 136905574121656) (lf 319523)) (node (lf 96218744414351) (lf 122609976631447) (lf 3277139) (lf 96218744414351))) (node (node (lf 13624270987) (lf 103916399648939) (lf 1071984270166769830) (lf 100067235512366)) (node (lf 118209782145171) (lf 7896134315035445444742) (lf 7584194665) (lf 14362124374)) (node (lf 127005875364007) (lf 925769) (lf 1139544861982818492) (lf 127005875364007)) (node (lf 131953275027600) (lf 1117012018828214424) (lf 3219847) (lf 131953275027600))) (node (node (lf 5301985295) (lf 16980091067) (lf 136355549880520) (lf 12886392886)) (node (lf 3959644179) (lf 58829174317131) (lf 63228495937586) (lf 131957099724906)) (node (lf 58827831877675) (lf 133604958691475) (lf 3260709) (lf 58827831877675)) (node (lf 133602945163411) (lf 8191345281055680184474) (lf 16241524850) (lf 133602945163411)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 122610177982670) (lf 16912679036)) (node (lf 5570453523) (lf 630857) (lf 68727060930667) (lf 13825998926)) (node (lf 121508719730829) (lf 8634058123378647646346) (lf 16443662549) (lf 121508719730829)) (node (lf 7315267629) (lf 47834326425623) (lf 3350935) (lf 7315267629))) (node (node (lf 109961364447366) (lf 16711688377) (lf 57181517660230) (lf 16644276344)) (node (lf 3691175955) (lf 98530627489893313900199942) (lf 138554573168844) (lf 16107044931)) (node (lf 1315106069726691362) (lf 43435675926542) (lf 2072701) (lf 1315106069726691362)) (node (lf 1071953480082833550) (lf 999917878962176150) (lf 3309923) (lf 1071953480082833550))) (node (node (lf 7453250302387237781643) (lf 103366643826842) (lf 62129454243913) (lf 13087653934)) (node (lf 963870385950048390) (lf 598087) (lf 132507057856689) (lf 131956025983066)) (node (lf 126455515504774) (lf 63228026200147) (lf 3162371) (lf 126455515504774)) (node (lf 63225878470707) (lf 6107578394) (lf 11678122030) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 139101174472861) (lf 58830516477995) (lf 126456051843126)) (node (lf 6107389979) (lf 58829174300683) (lf 134156727894194) (lf 136355548954736)) (node (lf 58827831861259) (lf 133605361344659) (lf 3260711) (lf 58827831861259)) (node (lf 1466517) (lf 999919527894007962) (lf 1245219) (lf 1466517))))) (node (node (node (node (lf 1138823) (lf 2007229) (lf 139103053766813) (lf 1245251)) (node (lf 79724190736521) (lf 12953551024) (lf 131407546245291) (lf 13087752250)) (node (lf 120407060603019) (lf 129206509478091) (lf 68727597867123) (lf 120407060603019)) (node (lf 129204361715851) (lf 1744981) (lf 3309873) (lf 129204361715851))) (node (node (lf 13355786375) (lf 100617260679318) (lf 106994141370980030466244642) (lf 1573020)) (node (lf 14161207443) (lf 1679561) (lf 68727060930637) (lf 15705047146)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 66528306077753) (lf 8117414155484147122316)) (node (lf 26391433527334) (lf 122610110882003) (lf 3342661) (lf 26391433527334))) (node (node (lf 5033517067) (lf 33539064487963) (lf 128108608643239) (lf 1597475)) (node (lf 5838921751) (lf 113812943986823) (lf 16040943847) (lf 13825253454)) (node (lf 30239724199943) (lf 1071978770998050958) (lf 139104664527069) (lf 30239724199943)) (node (lf 1369121227842879528) (lf 119311441764505) (lf 3342701) (lf 1369121227842879528))) (node (node (lf 112160656171146) (lf 68723570860077) (lf 108807751488355205353373736) (lf 126455514972206)) (node (lf 119307280490633) (lf 13490512009) (lf 132506990739632) (lf 16107044965)) (node (lf 7046766631) (lf 102158438002440724053245970) (lf 3293443) (lf 7046766631)) (node (lf 12282388627) (lf 121510733439179) (lf 1597584) (lf 12282388627)))) (node (node (node (lf 1597579) (lf 30239992635415) (lf 995415378645057692) (lf 14630977626)) (node (lf 79724123619464) (lf 614467) (lf 131407411962027) (lf 126456320278586)) (node (lf 981886983818403986) (lf 129206375243915) (lf 13724936101522781798484) (lf 981886983818403986)) (node (lf 128654538793098) (lf 16443416787) (lf 3309875) (lf 128654538793098))) (node (node (lf 11208417415) (lf 171531867463720) (lf 133056612294850) (lf 14362574934)) (node (lf 7748434236364146507923) (lf 1630279) (lf 139104396091627) (lf 16913006716)) (node (lf 188431) (lf 14832738445) (lf 136905641238713) (lf 188431)) (node (lf 97318524510375) (lf 122610110881943) (lf 3244363) (lf 97318524510375))) (node (node (lf 13624254603) (lf 32989308665882) (lf 1071984270166999238) (lf 15704342563)) (node (lf 100615582834823) (lf 118211393151111) (lf 16040911023) (lf 136353267253326)) (node (lf 88859811084653856798556166) (lf 647241) (lf 139104597409980) (lf 88859811084653856798556166)) (node (lf 132503030849681) (lf 136903762026649) (lf 3342709) (lf 132503030849681))) (node (node (lf 43433863536651) (lf 106115557187741) (lf 136905372803273) (lf 136351119769646)) (node (lf 972878684850667656) (lf 1044953874296258696) (lf 63779392733266) (lf 131956831289446)) (node (lf 1400875) (lf 118211795902611) (lf 3178789) (lf 1400875)) (node (lf 16308920467) (lf 122610245066907) (lf 15436218470) (lf 16308920467)))) (node (node (node (lf 1543626759) (lf 30239925518358) (lf 14967070935) (lf 16107372656)) (node (lf 5570224147) (lf 1663171) (lf 1062978719843958954) (lf 138550948364346)) (node (lf 121506572230797) (lf 129207314768011) (lf 16712114419) (lf 121506572230797)) (node (lf 4094009387) (lf 16443482325) (lf 3244349) (lf 4094009387))) (node (node (lf 84122371432583) (lf 106115288719513) (lf 958565) (lf 15704752234)) (node (lf 10537345173) (lf 47834057990151) (lf 138554573168874) (lf 14631329882)) (node (lf 352291) (lf 5302214727) (lf 136905573990584) (lf 352291)) (node (lf 131403384971431) (lf 118211661586583) (lf 3342675) (lf 131403384971431))) (node (node (lf 11476885643) (lf 103916399583387) (lf 1071983720075411622) (lf 102266258800686)) (node (lf 118209782145159) (lf 8486430125394151096454) (lf 62129722695729) (lf 14630559834)) (node (lf 127005338427527) (lf 1728595) (lf 1139544861982818492) (lf 127005338427527)) (node (lf 131954281685136) (lf 1794139) (lf 1245328) (lf 131954281685136))) (node (node (lf 96216999387275) (lf 139100906021021) (lf 1925227) (lf 13087719478)) (node (lf 6107127827) (lf 58829979623499) (lf 134706483716307) (lf 136355146301546)) (node (lf 32438747488267) (lf 133605361377491) (lf 3309861) (lf 32438747488267)) (node (lf 133603213598867) (lf 999920078253867162) (lf 16644178040) (lf 133603213598867)))) (node (node (node (lf 4764917767) (lf 101167352135846) (lf 1859683) (lf 1277987)) (node (lf 10403094675) (lf 11953940565911115726914) (lf 62129722712141) (lf 14362869846)) (node (lf 846763051944411276) (lf 1679437) (lf 139104933028053) (lf 846763051944411276)) (node (lf 7315365933) (lf 5839142982) (lf 3178821) (lf 7315365933))) (node (node (lf 1138699) (lf 16711622809) (lf 57181517660198) (lf 16912711804)) (node (lf 5838659603) (lf 98531217785703672605851654) (lf 16175194347) (lf 16107724912)) (node (lf 1368103) (lf 113813078204559) (lf 8389558380) (lf 1368103)) (node (lf 1071952929991475342) (lf 972895731106496662) (lf 3342691) (lf 1071952929991475342))) (node (node (lf 86321394720907) (lf 103366643761306) (lf 66527500755017) (lf 113261375242286)) (node (lf 84122774184073) (lf 7047028807) (lf 132507124990184) (lf 136354072559706)) (node (lf 126456052375686) (lf 63228026216531) (lf 3187075) (lf 126456052375686)) (node (lf 63225610002451) (lf 6107512858) (lf 12214992950) (lf 63225610002451))) (node (node (lf 113811198713999) (lf 16980091037) (lf 59380809351242) (lf 128655075131446)) (node (lf 10404369013426299748362) (lf 58829979607051) (lf 134156727763122) (lf 138554572243056)) (node (lf 90068884478223274941366282) (lf 8929206034056162730178) (lf 3309867) (lf 90068884478223274941366282)) (node (lf 2007219) (lf 139103053766869) (lf 11678187566) (lf 2007219))))) (node (node (node (node (lf 1204359) (lf 2007189) (lf 139103053717661) (lf 1597592)) (node (lf 97316511015053) (lf 12953518256) (lf 130307900334283) (lf 113262180548666)) (node (lf 120409073885339) (lf 113813212455051) (lf 66528306159701) (lf 120409073885339)) (node (lf 129205167022219) (lf 7852433491) (lf 3326257) (lf 129205167022219))) (node (node (lf 10134610055) (lf 1515577) (lf 133606435250403) (lf 1278019)) (node (lf 12013756563) (lf 1745097) (lf 68727060930605) (lf 16107700336)) (node (lf 990895282651824268) (lf 15906480331) (lf 8121122920) (lf 990895282651824268)) (node (lf 26391433527310) (lf 119311441748167) (lf 3211591) (lf 26391433527310))) (node (node (lf 9597722763) (lf 33539064422427) (lf 128108608413863) (lf 13825064995)) (node (lf 47832446984199) (lf 127008023060679) (lf 16040943823) (lf 126457662455886)) (node (lf 56628540203047) (lf 1071978770998018190) (lf 139104664395965) (lf 56628540203047)) (node (lf 1369155862660481064) (lf 136903762043081) (lf 3285391) (lf 1369155862660481064))) (node (node (lf 1171471) (lf 173726931304492) (lf 136905372803303) (lf 128654538260526)) (node (lf 828746454143238280) (lf 15638143177) (lf 1990771) (lf 16241279077)) (node (lf 3825606697) (lf 102158438020455122562727954) (lf 3326211) (lf 3825606697)) (node (lf 16308953267) (lf 121510733439131) (lf 13825605710) (lf 16308953267)))) (node (node (node (lf 1597587) (lf 30790016974886) (lf 1135028616763703452) (lf 1245285)) (node (lf 96766755192972) (lf 680003) (lf 1071986469458690250) (lf 128655343566906)) (node (lf 981886983818403978) (lf 129207314800843) (lf 13724936103172250566740) (lf 981886983818403978)) (node (lf 128655344099466) (lf 14295916693) (lf 3211577) (lf 128655344099466))) (node (node (lf 13355901063) (lf 12953526455) (lf 827491) (lf 14631010394)) (node (lf 86321931657363) (lf 47834058006599) (lf 132507057873101) (lf 13825065027)) (node (lf 1812127759) (lf 15906480269) (lf 136904835801273) (lf 1812127759)) (node (lf 97318524510351) (lf 119311441649815) (lf 3342667) (lf 97318524510351))) (node (node (lf 10403045515) (lf 32989308600346) (lf 1071984270166999206) (lf 16107044899)) (node (lf 118207768879239) (lf 127007486173319) (lf 16040714415) (lf 138552290541646)) (node (lf 88859811120682653817520134) (lf 925775) (lf 139104597278908) (lf 88859811120682653817520134)) (node (lf 132504104607889) (lf 136903761928345) (lf 3252619) (lf 132504104607889))) (node (node (lf 3154239495) (lf 139101174472891) (lf 131957033582792) (lf 138550143057966)) (node (lf 972878684850651272) (lf 1663051) (lf 63779392733234) (lf 136354877866086)) (node (lf 32438747504683) (lf 133605361361107) (lf 3195173) (lf 32438747504683)) (node (lf 102816619585683) (lf 120410684874907) (lf 15704653930) (lf 102816619585683)))) (node (node (node (lf 2617368583) (lf 101717107957927) (lf 14967070927) (lf 16241590386)) (node (lf 3422773267) (lf 1728707) (lf 1071985919098699946) (lf 1572931)) (node (lf 121508719730843) (lf 8043708269824413548682) (lf 139104664576213) (lf 121508719730843)) (node (lf 7315234859) (lf 9003002018649834406036) (lf 3277117) (lf 7315234859))) (node (node (lf 110510650499207) (lf 136901614297241) (lf 1892455) (lf 16107405424)) (node (lf 117108525703317) (lf 56630151012359) (lf 131957302051020) (lf 15436636262)) (node (lf 417827) (lf 5302214671) (lf 1121530463204868280) (lf 417827)) (node (lf 1071953480082866342) (lf 122609976533143) (lf 3318163) (lf 1071953480082866342))) (node (node (lf 13624369291) (lf 102816351084699) (lf 1908841) (lf 12886327342)) (node (lf 819738705199775878) (lf 8486466154191170060422) (lf 7584194609) (lf 126458467762266)) (node (lf 127005875298439) (lf 50033618231379) (lf 1958111) (lf 127005875298439)) (node (lf 1466419) (lf 50033349713947) (lf 1278096) (lf 1466419))) (node (node (lf 113809185431691) (lf 12953559197) (lf 59930565173323) (lf 113261912113206)) (node (lf 3959644171) (lf 58829979639883) (lf 134706483716275) (lf 138554169589866)) (node (lf 58827831894059) (lf 120410953375891) (lf 3326245) (lf 58827831894059)) (node (lf 1515699) (lf 999920078253801626) (lf 16912613500) (lf 1515699)))) (node (node (node (lf 9597689991) (lf 101167352135830) (lf 63229100089443) (lf 11678220334)) (node (lf 14161191059) (lf 1646787) (lf 62129722712109) (lf 14631305306)) (node (lf 990878240020267148) (lf 630859) (lf 16980582645) (lf 990878240020267148)) (node (lf 1433647) (lf 5839142934) (lf 3195205) (lf 1433647))) (node (node (lf 2885804043) (lf 136902151184537) (lf 57181517430822) (lf 11677319203)) (node (lf 47832446984211) (lf 98531217821732469624815622) (lf 16175194343) (lf 16644595832)) (node (lf 30239724216359) (lf 1071978770998051014) (lf 68727262249020) (lf 30239724216359)) (node (lf 1450033) (lf 999917878962077846) (lf 3178857) (lf 1450033))) (node (node (lf 112709673787531) (lf 846779546229620890) (lf 66527500754985) (lf 117659421818926)) (node (lf 119307280507029) (lf 860233) (lf 1085498367919587504) (lf 138553095848026)) (node (lf 1035927981531652230) (lf 50033618214931) (lf 3195139) (lf 1035927981531652230)) (node (lf 11289920813158002606098) (lf 50033282596890) (lf 12483428410) (lf 11289920813158002606098))) (node (node (lf 113811198697611) (lf 106115490054320) (lf 59380809351210) (lf 131953610063926)) (node (lf 102814874558611) (lf 99739700883462732043010058) (lf 1099011914909499570) (lf 138554706460786)) (node (lf 90068884532266470469812234) (lf 8043744303020015894674) (lf 3326251) (lf 90068884532266470469812234)) (node (lf 1548473) (lf 121510733455517) (lf 12215058486) (lf 1548473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ea381c34f0d99 0x10f2382c28b0522 0xd12383c1330272 0x1f41a2470980a2) (w 0x1c36078825a8e17 0xaaa387c027068d 0x116429347118792 0x1b5c07d868c8e27)) (q (w 0x168c2db85748e2b 0xfc238bc29d0276 0xb2c19f4719861e 0x1c7602983468e37) (w 0xd1238fc3070555 0xc141a24721809e 0x1c9603d83468e47 0x972393c1470349))) (q (q (w 0x544111472982da 0xa41a3472b819a 0x1cbe0f882588e5b 0xefa398c0b9043d) (w 0x5dc0d34733819e 0x7d60fa80108e6b 0x15b42c4c5d10b11 0x11c239bc13b03be)) (q (w 0x136239cc2e3088e 0x1c32230c1c308c2 0x12b426e470d84c6 0x119c0a9844e8e77) (w 0x195c33986a3097e 0x14e239ec6ab0d4e 0x144427e473f8796 0x1d0e256848e8e83)))) (q (q (q (w 0x1d16356826d0d29 0x1d1413d82750d05 0x1d1e35980108e8b 0x423a4c2490429) (w 0x1b04008474b8d6a 0x1d3e34c80108e9b 0xfda342c6850021 0x1c423a8c4010606)) (q (w 0x89c1094711878a 0x43c005810c8ea7 0x1a6c2678656821b 0xa5414b83f0821f) (w 0x1d5e0eb824c8eab 0x8923acc6750021 0x1004155475b82a6 0x1d7e1e585348ebb))) (q (q (w 0x4ec2c785d30add 0x1d8e11b821e8ec3 0x15cc0f085630b15 0x162e2ce829c8ac7) (w 0x15a609d85690aed 0x96a2bbc5110a69 0x15412c476584de 0xf023b4c25b0ecf)) (q (w 0x124a3b5c293052e 0x133c2ac476d8306 0x1dc60e582808edf 0xd1a3b9c51109f5) (w 0x144429847758596 0x1de614982d68eef 0x1dee0a984cd08a5 0x1aa23bec1530379))))) (q (q (q (q (w 0x10fa3bfc69f06ba 0x196c008478188b2 0x1e1635880108f07 0xeea3c3c403023d) (w 0x87a3c4c3c506da 0x138a3c5c0c903de 0x11a4176478d85ce 0x1e4616783468f1f)) (q (w 0x12e02580510115 0xd1a3c9c49909bd 0x51c36b4795859a 0x7fc12d47978cf2) (w 0x17442ad479983ee 0x4ec001856d0f37 0x1e7e0b881790f3b 0x11f23d0c1770355))) (q (q (w 0x156c00147a385de 0x98c394455b8aba 0x1ca60a381aa8abb 0x11023d2c5050a81) (w 0x15c24b47a7828e 0x14c24b47a980aa 0x116429547ab80a2 0x1ebe25684908f5b)) (q (w 0x152a3d8c5030a95 0xff43ae47b3895a 0x1ed6160833e8ebb 0x1ec627684990f61) (w 0x152a3dbc2c10eb9 0x153a3dcc551040a 0x5dc24047bb84f2 0x1efe23484dc8f7b)))) (q (q (q (w 0x1f0614a829707f5 0x16c62ce85d10b61 0x16aa3e1c4570875 0xa7417f859d0ba2) (w 0x1f16137854e8b57 0x11323e3c49b0a85 0x132c0af47c98586 0xdd41fd415f899e)) (q (w 0x1f3626783448f97 0x1f3e26582cb0691 0xaaa38dc4cb0e35 0xc41a047d18722) (w 0x11c426e47d38052 0x1f5e26085588fab 0x14e23ecc2cd0781 0x1a923edc5310406))) (q (q (w 0x11f23eec6a3083e 0x11bc29847b18f62 0x1f86260833e8fbf 0x423f1c15b0449) (w 0x7fc14247e58c0e 0x1fa60e987e7850e 0xa74001879b0b39 0x1e6e0fc82828b3b)) (q (w 0x132421447eb83ee 0x7643ce47ed899a 0x1fc60f882248fdf 0x152a3f9c1f104c1) (w 0xb8416947f58726 0x103c15484108fef 0x10463888732881f 0xfd4399c39509f1)))))) (q (q (q (q (q (w 0xc3c19f47f986de 0x158c09d47fb898e 0xfec19283f48ac7 0x1ffe0f885008ffb) (w 0x14a2400c1e5043d 0xbe42ce48038a0a 0x7fc29a480585e2 0x202619584b8900f)) (q (w 0x202e241824909e5 0xebe1da83af072d 0x1672406c49b08f9 0x1372407c35f06ae) (w 0x81412c48099012 0x7c01d481183fa 0x1c5a00fc093011e 0xb2c1e0403b86b2))) (q (q (w 0x15c39048138832 0x205611385288e43 0xc042b3859b0b5d 0x12c424743018006) (w 0x20660f884fa902f 0x12ea40dc11f0c3d 0xa0c14381cf04f2 0x80c0fb84fc903b)) (q (w 0x20860fb8534903f 0x17f2411c0670685 0xb5c1a14825879a 0x17402d48278832) (w 0x20ae0c387f29053 0xd0a416c27b0505 0x8e440e482f8aae 0xaa42fe85db0cae)))) (q (q (q (w 0x20c61368282903b 0x39a2d2c5a50539 0x3141d04833806a 0x20de20e8496906b) (w 0x10ea41cc4c70ab1 0x20f6334883b88b2 0x7d241fc0770689 0x8e41434841830e)) (q (w 0x89c14386569087 0x211626c852b037e 0xeea423c34f0cb9 0xcfa424c3b9005e) (w 0xd22425c3450056 0x1f663ec82cd004e 0x211a426c2590ca9 0x21462ac884f898e))) (q (q (w 0x212642482d50771 0xb5e19f884b05ad 0x1dc2ed4853908e 0x214433448558022) (w 0x207415584af10a3 0x140c29e48578cb6 0x216e33784f910b3 0x844113846f0a65)) (q (w 0x1164422485d818a 0x106432f885d0cda 0x211c33286530cd2 0x75c334885b09ee) (w 0x211c2ab882689ef 0x209e0c4800500a2 0x12bc24c81e709ed 0x196c40e82ab0962))))) (q (q (q (q (w 0x216427e44f790ae 0x12c4337849909ee 0x13de32d881d0556 0x207602888410311) (w 0x87410f802d02b5 0x211607d82509083 0x140242bc417108d 0x109c42dc4f903fa)) (q (w 0x215227bc4f710bb 0xd1442582d706f2 0x19a242ac65b098e 0x215427b484f909e) (w 0x17f242ac669108e 0xe7242fc535047a 0xb5c32e88618566 0x12bc155836b0cbe))) (q (q (w 0xd5432d8855097a 0x1c4a42ac66509ee 0x168c2db85cb0a1a 0x218e1a98351053a) (w 0x13dc177835507b1 0x213c429485590aa 0xc9c257866906ea 0x2154330836f0556)) (q (w 0x211a427c65b09ee 0x19a442788538832 0x2a404f881a90ab 0x13dc32d841706fe) (w 0xcac1548855109e 0x27e3348847065e 0x19b4431853b0975 0xe141c4838d0fbe)))) (q (q (q (w 0x198c32c809f0556 0x199427b84e70cb6 0x73c421409f8cd2 0x195c2ed85fd065f) (w 0x211a04fc09f1037 0x29410f484f8e36 0x218e262855890ab 0x79c27d4865813e)) (q (w 0x201c2a748678a2a 0x144415583890716 0xaa425d48078962 0x13ec055885306fe) (w 0x19a404f84270a2a 0x13dc40383d510ca 0x31410848078cb6 0x215e42b866090d3))) (q (q (w 0x201e3348865100e 0xdfa42cc8590cdd 0x216427d80ab109e 0x12c421383d50cb6) (w 0x126432d82ab064e 0x213e334809f09ee 0x113c0f382cf02b1 0xb4a42cc473089a)) (q (w 0x2196226844f0062 0x211a435c2cf08a9 0x13ec33484c510b2 0x201c27b884f071a) (w 0x1132427c09f084e 0xe7432f485988e6 0xd5442783b110db 0x201c42c82ad09ee))))))) (q (q (q (q (q (q (w 0xec604f8427098a 0xec4330837510d9 0x216415684f706aa 0x27c21384c5100e) (w 0xec6102825a813f 0x27a27bc4670a61 0x14442a5409f9036 0x4406585fc900f)) (q (w 0x211c334484f8cb6 0x19a4429885090db 0x131c18282d690a7 0xaac423865b10df) (w 0x211e42986690cb6 0x21c628a81e709f9 0x4c407c880f073d 0xab415c834300ce))) (q (q (w 0x19640628353106a 0x199433486630c7e 0x14cc11b83d090e7 0x134c29e85030fbe) (w 0x3242fe487588ae 0x1dc00881f3044a 0xab409e834300f6 0x176c43a843b087a)) (q (w 0x21cc32986650cd2 0x196c155831d0cbe 0xaac182848f083a 0x21ce2ab809f0cb6) (w 0x10ea43ac0fb07b9 0x21cc436487789a6 0x19a442b884710a6 0x94c4134853908e)))) (q (q (q (w 0x153427e83250926 0x214c3378511100e 0xaac04f88470aae 0xa72413c6690cb6) (w 0x107427c45a38b46 0x10ec429c503108f 0x13f242bc4590e26 0xd0c281807b103a)) (q (w 0x215c15685db0e26 0xd3c32e83050cb6 0xd3c32e83050926 0x19a42ab866d0cca) (w 0x196c155882710a2 0x12f42ac4343813e 0xd0e40d8342903b 0x21b22d8c5b10539))) (q (q (w 0x176a413c4c7097a 0x14d2428c657039e 0x209c2ac4857879a 0x21b608583fa904f) (w 0x209628988250fbd 0x20942ab885109c1 0xd0e4138343013e 0x1f52412c7130cd1)) (q (w 0xd3c3348851897a 0xd0c04f88390cba 0x20f641e866490e7 0xe5a412c8250cc9) (w 0x16418b4397816e 0x1e6a43cc491091e 0x116432b852b044e 0x13f43ea86650cd2))))) (q (q (q (q (w 0xd0c33688730aae 0x1f54412487b813e 0x21cc2ab887b0a06 0x27e04f83430cda) (w 0xee21a1c26d04b5 0x217404f48738596 0x21ee23384dc813f 0x87243ec5031049)) (q (w 0x10aa43fc21f005a 0xa5c1bf442b8532 0xb4e14982d286ff 0xc5a1c1c2970705) (w 0xa5c1be4317852a 0xe0614b838086fb 0xc6a16ac29305a9 0xa5418c431b852a))) (q (q (w 0x1d4620b87508633 0x1c6a3e5c4150f95 0xa4c3fb471b8832 0x5f609a817c8fef) (w 0x1432231c43108c5 0xa2c15f450d886a 0xbfe14682fe857f 0x11920bfc13502fd)) (q (w 0x10d428744658862 0x78609b81e08a1f 0x12aa0efc13703bd 0x10cc25444ab8866) (w 0xd9e14783668953 0x53a1b2c28f06c9 0x4cc0a6414f8266 0xaf614582bc829b)))) (q (q (q (w 0x108a15dc28b0575 0x4e421044238272 0x109609c84248843 0x1e3a3c4c0cb0f11) (w 0x133c385478f8586 0x1c6620b87188e17 0xc0239bc1370e6d 0x4d43cf4301851a)) (q (w 0xa3614688048f3f 0xea402c28f101d 0x1594001403b851e 0x159e2b380028acb) (w 0xa2afc55f0005 0x15b409d40038ac2 0x15b62b7813a8ac3 0x4ea2b7c5710275))) (q (q (w 0x15d409d45718ae6 0x15ce2cf829c8277 0x16e214ec5a10539 0x174c2af45758ba2) (w 0x15b62e9856c8abf 0xa2b9c5d30ae5 0x173c2b740038b9e 0x15ee2e3857a8adf)) (q (w 0xa722b8c5c70ae1 0x16dc2b2429d8b8e 0x167e2db85a28acb 0x161a2bfc59b0afd) (w 0x166c2b345878b36 0x108e14884228acf 0x1092210c2910841 0x10bc21142918522)))))) (q (q (q (q (q (w 0x108621784208847 0x10a2148c42f0521 0xa6400844258532 0x168632280108b37) (w 0x422d1c6b70021 0x18a400845b78d7a 0x171e35f80108b73 0x422e7c6b90021)) (q (w 0x4dc01d45d18bca 0xe8c097833a8077 0xbdc1ec45d387be 0x191619584e08c53) (w 0x1ae61bf80ab09f5 0x203e22e845f0e2d 0x1f8a440c0550319 0x982441c007014a))) (q (q (w 0x2c0548885831a 0x150438683da910f 0x1cce1c587328e1b 0x222627d838d0a01) (w 0xc6a445c4bf0ab1 0xd1c19f888d80a6 0x22462658558911f 0x12e426e48938cba)) (q (w 0x199c4068668912b 0x22661778344912f 0x16f2423c355108d 0x1440c6489b8ace) (w 0x227e1aa84fc913b 0x228633387c70cd1 0x19a2404c4671011 0x9bc2a848a38936)))) (q (q (q (w 0x3c41aa83f4914b 0x1fce0c687f2914f 0xe8a146c3630519 0x14f21b1c2ad0172) (w 0x11de1ec84ed08ee 0x1c3638681d709e1 0xa02454c4bb091d 0x75c39848ab844e)) (q (w 0x22b62b385c08e63 0x1c5a457c5050e25 0xa0a458c4a7094a 0x16a415e48b384c6) (w 0x12dc2a548b58ace 0x22a245cc51d116f 0x2ac44148a9861e 0x22ee10285509107))) (q (q (w 0xd9245ec02b0781 0x5ac23143658b62 0x101c20482aa88c7 0x171245fc5510b63) (w 0xe443fa45c58ad2 0x230624d853c8feb 0x230e15683550771 0xefc1dc80a50705)) (q (w 0x15040ce84a8918b 0x11a422644a98a7a 0x96a463c2c7097e 0xd541ed48c983fa) (w 0x23360e782849197 0x9ec32b48cf84f6 0x234e17184dc91a3 0x23561a7881b0cd1))))) (q (q (q (q (w 0xad41d080150675 0x235e213848e802b 0x236628b836b09f1 0x13ea286c50d0a4d) (w 0x2541b348db8a32 0xc6204ac39d0742 0xb6414e48dd864e 0x2541aa85b3013e)) (q (w 0x19ac32c8663073a 0x149c2318528812b 0x16ce13c828288c7 0x123a46fc1010f05) (w 0xa1a470c4af0612 0xca404648e3839e 0x1cee25e873a91cb 0x213e42780cf0bf9))) (q (q (w 0xa22473c3770f05 0x4142094289839e 0x101430f48e98f96 0x23b616383b891d7) (w 0x12a2477c4150ab1 0x23a2254c59f0b86 0x27c18a82a5054e 0x141446045c386ea)) (q (w 0x1154171844e91d3 0x23ce083825a91e3 0x109c46b832510f1 0x9840fc825c91eb) (w 0x234e46983b891ef 0x234c47cc2e70e75 0x1532469c4bd095a 0x40c12e48fb89ea)))) (q (q (q (w 0x2b247fc18711fb 0x23ec43c4901815e 0xfdc054838090f3 0xf6c122854091f7) (w 0x1264272424589e2 0x221e05588869207 0x1c32482c88104b5 0x2312386c50506ba)) (q (w 0x240a483c2a7058e 0x11a444a490388ae 0x1ee2484c2a5097e 0x7c410e490b8966) (w 0x1e4e0df8792921b 0x243e20183ff0555 0x123c488c32b0975 0x245601881589227))) (q (q (w 0xfdc1aa82ef0f61 0x245422647b187ea 0x7dc1114915889e 0x12fc4044917844a) (w 0xd8405e83a29013 0x246e257848e9233 0xf0e1e383c30555 0x219248ec46b0899)) (q (w 0xaaa48fc44d05c2 0xa0a490c3cf079a 0x249611f892384ee 0x1f6a493c23f050d) (w 0x11b43ed492988ce 0x23ee47d83f09257 0x14e2496c23f0505 0x239c1dc492f847e)))))))) (q (q (q (q (q (q (q (w 0x24c61e585fc91cf 0x14ca499c27b0aa1 0x205a49ac51f0466 0x9cc2a748178612) (w 0x7bc11249378a3e 0x24ee22b843e9273 0x96a49ec2330a69 0xa3249fc27103c6)) (q (w 0xd74430428d86b6 0x24f628a893c9283 0xfc24a1c37b0a01 0x96a4a2c32b064e) (w 0x7ac27e494783e2 0x13e24a5c5151293 0x7c442046b98d72 0x253e182833e929b))) (q (q (w 0x23ea4a8c2ef067d 0x22a645489130552 0x254e1cf812907b5 0x228413182830cad) (w 0x235432e85590982 0x2556337852f104e 0xa0a4abc5030a65 0x195c11f8533040a)) (q (w 0x1142d549598bfa 0x16ae29e847f0a12 0x254a4aac95512b1 0x24c432f895986ba) (w 0xc0c47d495b8cd6 0xf343ae82ab12bb 0x198449885fd079e 0x235432e865b12b6)))) (q (q (q (w 0xa6c15e493192aa 0x199420f843a8537 0x255619f871b055a 0x65428481610e2d) (w 0x14f426c8353063e 0x126c44b843d08fe 0x199433488a1083e 0x131c26584c10cce)) (q (w 0x18fc32c86630ab2 0x115c33588d50cba 0x1c5e29085348a13 0x1c3e166870f077d) (w 0x199a284c5090cdd 0x156426384c11146 0x19bc46a865d0a7a 0x142628485310a06))) (q (q (w 0x228e153851d0fbd 0x115c2fe892f0cad 0x228c46282ad0876 0x13043338665083e) (w 0x19742ac84c70996 0x142433583d511aa 0x1ec03b87828a13 0x142649885088f07)) (q (w 0x142432f89590cd5 0x24be188833e8a13 0x245629c82371229 0x257245cc8b90555) (w 0x2354449495b8552 0xc4415688e69127 0x1c3c20f89550876 0x239c22b87da91cf))))) (q (q (q (q (w 0x16aa473c66b0cce 0x196433188970936 0x16ae334866711aa 0x1e0c1a08311109d) (w 0xab41dc83bf06ee 0x197c46a865d0876 0xee43db83f092ab 0x140c17784ed06aa)) (q (w 0x115c269853108fa 0x176c2d5866f12aa 0x1304334835106a6 0x20e4333841f11ce) (w 0x235432e865b0cbe 0x1f6a3dbc66b0cc2 0xc3c16b833f05c6 0x153216bc65b098e))) (q (q (w 0x126429a88e783fe 0xd4c18f85aa92ab 0x199c332841f112e 0x23ac47d45ab8cd2) (w 0x50c01d48978732 0x13bc0eb821d0ca6 0x2554281852d09da 0xbbc23e849d093e)) (q (w 0x10f4158813d112e 0x107c33184570876 0x7fc426403b8cd6 0x196415c855b02f6) (w 0x162c43b816d0c7e 0x120c155849d05b2 0x225c177830308fa 0x13bc1ac836103ae)))) (q (q (q (w 0x14c429c850309da 0x16ac33788a30076 0x196c2ac84c10cd2 0x199c20f86590cc6) (w 0x19943db839905ae 0x19ac46a865d0cc2 0xee49885091126 0xfda0a1c30f1151)) (q (w 0xc8c254417b921e 0xb0446242d78a7a 0x1c2424b449d854e 0xcfa254c4c70626) (w 0x7f42a945098586 0x131c182891a8a5b 0x16ae05880ac8aa7 0xf6442783550781))) (q (q (w 0xcfc1a382ef00a6 0x13640c9847e8ca7 0x167c0b1813b093e 0xd44283852b087a) (w 0x19a4412845906a6 0x107c31f86590cc6 0x235432e87d70cca 0x1ede33586670cda)) (q (w 0x1eda2b9c5730b4d 0xee01d88271126 0x14ac32b82270b65 0x2136153840c8f6f) (w 0x187a427c26f04b1 0x1e0c44c487791a2 0x27c1aa837907b2 0x194e26386530582)))))) (q (q (q (q (q (w 0x2284131892d0cad 0x19b433788270bfa 0x17f41e5885e912f 0xec33688970a22) (w 0x22a6033834690bf 0x201a468c3250fa1 0x23ae18183e5096e 0x23ac1a082ad0739)) (q (w 0x2ac3c189530cc2 0x10a427c84fb06aa 0x217c32f85db1126 0x19b444b8511104e) (w 0xec46a865d0cb6 0x6640b381c48f07 0x199c450849b09b2 0x176c2d286530b0e))) (q (q (w 0x142c295835106a6 0x197432c8663104a 0x19a4332845911aa 0x170c46f8412838b) (w 0x1f641fd82a5054e 0x131c187809f0e32 0x21f427c409f86ea 0x19841ba809f0852)) (q (w 0x235432e865b038a 0x224c01d87830cde 0x150c0cc84d8813f 0x58c45881c58276) (w 0xd441a9843d0b3e 0x140c27c852b083a 0x254c412835506ae 0x116431f86590cc6)))) (q (q (q (w 0x252209c6690cca 0x142c1a8833f055a 0xc3c2638669104a 0x139c46a865d0cc2) (w 0x6640b38568812b 0xd4c2d284d90a56 0x2094450850b06a2 0x104c04a86670936)) (q (w 0x199422c809f0cbe 0x1964331866f1126 0x1e0c334803b0c7e 0x199422c87b68077) (w 0x8e414140958cd2 0x2094429883c813f 0xec44980948827 0xc4c1a2403b8f06))) (q (q (w 0x10a619384dc812b 0x1304155846d1129 0x170e152886e8b0f 0xec46a87d70cb9) (w 0x23e43fa82aa8077 0x22341a345db895a 0x2252329c2cb0e36 0x11a43e444298852)) (q (w 0x1c3412286548cb7 0x197c1ae866d0a0a 0x195c492861e848b 0x198420c82450bfa) (w 0x235432e803b082e 0x2452122c66b0cde 0x4c232ac55708ce 0x159c07c83dd0082))))) (q (q (q (q (w 0x1694332839b0572 0xd7c1ab885d0826 0x18fc32c866306aa 0xd441a989530cda) (w 0x27c2fe44138cd2 0x104c450463f8cae 0x249431f82631036 0x9142fe86570c3e)) (q (w 0x198420c865f0cde 0x235432e803b082e 0x9162cf85ca8077 0xee01d88770c7d) (w 0x21ca209c3890705 0xb2c20c83bf014a 0x2a405088128b97 0x113417388588c3f))) (q (q (w 0x132c161891c8c7f 0x197620b88908cb3 0xe7232fc35d073d 0x7d412d466386ba) (w 0x199e0eb821c8ccb 0xa9417088f9111d 0x19ae11d82808cd3 0x1372336c5190a99)) (q (w 0x19a2337c2ab0656 0x80c14146698982 0x1c6610285328e1b 0x423c1c50b1161) (w 0x124a3dbc02d014a 0x60412e47c9830a 0x1fd621384968fb3 0x206e07980f70acd)))) (q (q (q (w 0x209607a80f90ac9 0x972385c3050e15 0x6c40ac4827820e 0xbbc41141b18052) (w 0xe4c1c484f89047 0x20f603c81ba8727 0xe4a429c18500b5 0x1fc1a4485f884e)) (q (w 0x21de20b834490df 0x6f243ec38906fd 0x7e42a7488d82ba 0x225620c85589127) (w 0xfc244bc18f0379 0x13fa450c3f70152 0x7ac12c44ff83da 0x124419383169163))) (q (q (w 0x91428648d5892e 0x237e13b809e848b 0x2ce05980ff0241 0x276091809d024d) (w 0x7e04982eb003d 0xaaa46bc4bb11ad 0x217c48f88eb85ce 0x13ea42fc427098a)) (q (w 0x203248ac1eb0a2a 0xb0c1554847908e 0xd1a48ec7511237 0xb343924925899e) (w 0x1c9623787da859b 0xefa29bc5030a6d 0x42496c3b90f6e 0xb8416a49318146))))))) (q (q (q (q (q (q (w 0x216a4a9c3c10776 0x6543ce495586ea 0x257e0c088f692bb 0x11524b0c1530445) (w 0x132c3c8496382b2 0x2596135825c8f23 0x114a4b3c189092d 0xb2c22a496985ce)) (q (w 0x25b6156844092d7 0x258a4b7c2c70555 0x56c48b49718596 0x5240a0879c92e7) (w 0x1534195840c92eb 0x131c04a49778a9e 0xa2c2b982ba812b 0x25e60ed820e8ae7))) (q (q (w 0x1dd24bdc1fd0a99 0xbbc241497d8996 0xb9c17183be92ff 0x260e25e89669303) (w 0x11524c2c2db087d 0xd124c3c0290056 0xe2c1fb49898996 0x199a436c86d0702)) (q (w 0xe2c1c04667827a 0x14c63e185309317 0x13ba3e1c2e10ef1 0x11b426e498d883e) (w 0x23ac299498f8982 0x7e42a648eb83ee 0x7dc29949918962 0x264414b88ea9327)))) (q (q (q (w 0xe4c28884fb09f2 0x264628884fb1042 0x26562488327092d 0x179a4cbc34f0d35) (w 0xb9c237499980e6 0x26760a381a89337 0xe7a4cfc34f0d4d 0x18404949a1818a)) (q (w 0x26964cb86a69347 0x264e27d899b1325 0x258a4d3c34f0dd9 0x1fde0c480050fee) (w 0x1154017802501cd 0x1fdc0c2801102aa 0x14bc1e881eb03f6 0x235c24b891f054a))) (q (q (w 0xe9435c83eb082e 0xa5c4c88863098a 0xe4c27d84f90156 0x2384475452f9326) (w 0x207425e83a50d72 0x13e414b83930a5e 0x24c2f0452f89f6 0x13ec29788208fef)) (q (w 0x265425d84908a5f 0x23ae039869a8977 0x6da4c9c20309f5 0x2ac1fd49a98986) (w 0x26b647882d29357 0x1a724d7c42708a9 0x9624d8c6a30566 0x140435449b383fe))))) (q (q (q (q (w 0xe2c1bf49b586aa 0xcac26184b6936f 0x26e62a7854d031a 0x13ea4d9c1f71365) (w 0xd3c31549bb8fda 0xd3c36d49bd8c6e 0x138a4e0c6c3137f 0x12b426f49c38982)) (q (w 0x27162de842289bf 0x17c24e3c37912a5 0x1ff418c49c9869e 0x544112431987f6) (w 0x235626488d49397 0x18224e6c4c508a5 0x14142f949cf869e 0x14442a645f38bee))) (q (q (w 0x274e159867693a3 0x20124eac26b0505 0x12da4ebc2f905e2 0x15340c189d98656) (w 0x276e10189b30a9e 0x125a46ac18311a9 0x140c44f49dd8306 0x27264e485e6913f)) (q (w 0x27662a689d90a9d 0x9bc14249df8406 0x9ac4ed828293c3 0x278e0aa81ba93b7) (w 0x266c29a49e5930e 0xfda4f3c5331337 0x15412d49e9820a 0x27ae0fe82051022)))) (q (q (q (w 0x6ec4f6c051031d 0x136622c84d893df 0x209a4f8c03901d1 0x9bc14049f384ea) (w 0x12b445d87b28503 0x1efe25f87be8f67 0x138427284bf08e1 0x147c139854c9177)) (q (w 0x27de17b83dc93eb 0xb524fcc10707e9 0x27ee1c188c5000e 0x11fa4fec27d0a9d) (w 0x11a415549ff82ee 0x16242b04a01895e 0xd0641783408b13 0x1df2417c41f0881))) (q (q (w 0xb8c424477d899a 0xd3c30a4a038772 0x281e2128500940b 0xd12504c4c90ab1) (w 0x1562505c2a50636 0x8fc4184a0d899a 0x284605c80ec941f 0x8f4509c0b501dd)) (q (w 0xbac0774a159242 0x10b2175c47105ce 0xa643f6442d8532 0x1ede14b87b68fdb) (w 0x1db2470c4bd11c1 0x12fc43d476d8992 0x1f3e20c87ce90f7 0x21ca468c29511a1)))))) (q (q (q (q (q (w 0x131c4a748738832 0x1ed620c87b4929f 0xb32059c2710165 0x12f426f42cd8832) (w 0x25ae265896a89bf 0x1c3a4e5c0d51395 0x106424e470f8832 0x10460048410893b)) (q (w 0x194a147c28f06c9 0x133c44643658832 0x1dd620c87748ca7 0x2472446c4cb12e1) (w 0x131c0a1491d8526 0x1e0e21987828287 0x203a4b8c13312e9 0x130c2ac480f8862))) (q (q (w 0x124402c831692eb 0x105c3fd4a17891e 0x1ed626087b48ff7 0xd9224ec3c70939) (w 0x132c3ba43658996 0x235e26288d68eeb 0x50a47ac4c511e9 0x10643ca4143882e)) (q (w 0x21e614b88788f2b 0xfa602b83e90635 0x245a45ec0271179 0x107c21e4a1982a2) (w 0x287618788769437 0x111e018844702b9 0xa424f7c9ef036d 0x7e410f4a1f8b7a)))) (q (q (q (w 0x1b3c15986f09443 0x289616a83be9447 0x1ab4513c49b08fd 0x113c47884729453) (w 0x25464a883de9457 0x28b62b6858f0455 0x622517c4190edd 0x28c6248848f00b2)) (q (w 0x2012519c44909f5 0x7f410f4a358562 0x26b422a4a378a66 0x28e61888876935b) (w 0x120a51dc2f707bd 0xc3c4254a3d85ee 0x2906050825a947f 0x1c050815b0435))) (q (q (w 0x290e068821e8437 0x264a522c4bd09c1 0xd742764a4783e2 0x292e26384909493) (w 0x293637e85050df1 0x16562b7859504cd 0x96a527c41f1075 0x1402084c1091356)) (q (w 0x105c1fd49ab8152 0x294e08383f694a3 0x295626181cd0371 0x1e0a52bc1e304c1) (w 0x2841304a5986a6 0x2434016821e94b7 0x78c10f4a5d83e2 0x1dac17087d094bf))))) (q (q (q (q (w 0x114a530c3bb0782 0x298e21287ed05a2 0x125a532c2c50681 0xbbc1fd4a678992) (w 0x29ae0a9821c94d3 0x227e1ed889f0a81 0x96a536c1db0421 0xec440c4a6f84e6)) (q (w 0x27962ab89e48763 0x29c636381470ced 0x18ba539c5110a65 0x8ec2d94a7581f6) (w 0x29e6062860a94ef 0x6e253dc0b90775 0x29f60028029031e 0x120253cca790bfd))) (q (q (w 0x2a0624c8a7f85de 0xdd43fe8a6107e9 0x1cc19d47fd882a 0x3141094a618566) (w 0x69401f895c9507 0x7ac46d403f8352 0x2a160b681a492bb 0x4ea543c1d90429)) (q (w 0x42544c43502c6 0xb410289eb1482 0x7f4101821d043e 0x474030840a93d7) (w 0x8143864a8b8242 0x2a3e0348564951b 0x1cd433e81470dd5 0x126c4ff467d8352)))) (q (q (q (w 0x7460e8808e8dd7 0x216a548c1c90509 0x13f2549c299052e 0x12340c64a9583e2) (w 0x131c50e4a978fda 0x2a6609e8a2a943b 0x125a443c8870a01 0x3341114a9b862a)) (q (w 0x21aa54fc157153b 0x7a412d4aa182aa 0x15a611485689547 0x20fa552c05d0239) (w 0x1ec3c84aa78622 0x2aae0c281b89553 0xc5403a805d10a5 0xc3c4504853820a))) (q (q (w 0x2ab64c389ac9143 0x156a557c3110f6d 0x119c2994ab181ee 0x2ad625784e09567) (w 0x26a40dc802902b9 0x26a601c82aa8373 0x2ade280888906fd 0xa1255cc13d0429)) (q (w 0x237c3054abb8396 0x14d255ec69d0c5a 0x206c2d24abf8476 0x2b0e23484e29583) (w 0x1dc2562c0c10ab5 0x13f2563c1f903ee 0xe1c2874ac99196 0x2b2e288854e8a1f))))))))) (q (q (q (q (q (q (q (q (w 0x21da566c1db0499 0x2b3e18789670f56 0x13843c6832b0555 0x304114879c8f1b) (w 0x73c4e1479d8176 0x8a409f820e95a3 0x6ac0978214841f 0x6ac106813095a7)) (q (w 0x2ac60798ab0841b 0x9940a2813f0ac2 0x2b56128824b15a6 0xa0a562c0bb1589) (w 0x5dc1254ad78476 0x2b6e2568a4495b3 0x143e277850f09e5 0x10fc148801d1135))) (q (q (w 0x131c567489b887a 0x2b760df81a8959f 0xa9c15487331171 0x2a3e0378a8e95bf) (w 0x2b860cc816f0349 0x2b8e2118a8f0b75 0x22ca28bc5170a9d 0x2b142b048b3844e)) (q (w 0x1e361c8878c95cb 0x1d5e3ab80fb113d 0xbdc43a4ae781f6 0x2bae0e684e095d3) (w 0x239a4f3c1fd13cd 0x107c27948e78406 0x24d428f899a95db 0x147c0fc89d8926b)))) (q (q (q (w 0x236e0f388da8a3f 0xd02255c5c50955 0x1efc45f45c585de 0x11ac1e78538917f) (w 0x107c241499b846e 0x7e40ff821c95df 0x2b7e56f86b895e3 0x18f2509c2311425)) (q (w 0x23f2579c6390a0a 0x2e432f48fd8302 0xc2b580fc95eb 0x15ae02b834081fb) (w 0xd024f1c08113c5 0xacc3d34af7855a 0x2be604081bc8f4f 0x13ba57dc1d71571))) (q (q (w 0x5b441b447988f2 0x29840d5844105de 0xf4241bc1470566 0x14d4299839105ce) (w 0x1bf41a786ce85cf 0x2bf6502860887a3 0x198a57fc5110d71 0x8c410f4b01855a)) (q (w 0x241648282589607 0x2c162a883e304b5 0x9d408388c90a9d 0x122c46e4b07880a) (w 0x12b44cf48dd80b2 0x2c2e19b83dc9613 0xef2464c2711191 0xd2c2ce4b0d85aa))))) (q (q (q (q (w 0x2c460f18b02961f 0x149a589c177049d 0x69a58ac4350862 0x119c29c4b17848e) (w 0x2adc3b4859a9633 0x19e23b4c1f114ba 0x113258dc6d1018a 0x241258ec2990526)) (q (w 0xcb44904b1f83d6 0x2324090811d0a6a 0x232605a823d04e2 0x742590c31f07b9) (w 0x9c43b44b238966 0x1dc04647698f16 0x7ec0734b2580ba 0x33443f82230046))) (q (q (w 0x2c9e030811e90ff 0x14e2594c1bf0125 0x2484595c2ab08da 0x2cbe01c8092965b) (w 0x2cc61ff80b7023d 0x482599c0b501cd 0xa4c4b14b3584fa 0xafa59bc2990012)) (q (w 0x15f42d4817f0e52 0x3d407c88250ace 0x7f429a428b8516 0xafe1e582371486) (w 0x2ce611881e71485 0x96a59dc1071191 0x8c44204b3d84e2 0x16c25a0c1e3167f)))) (q (q (q (w 0x2d0e07580e705d2 0x2d1610f80c9156d 0x2d1e12687310261 0x5dc56c86670355) (w 0x2d2648f86548ccf 0x2b7a556c5571559 0x11fc490841d09ee 0x274456584990656)) (q (w 0xd3c34844f78a22 0x2b7e09e81a493a3 0x2d2e1ee828d07b5 0x2d3611e85150a69) (w 0x110255ac5571569 0x7ac12d4b4f8566 0x2d4e4e8868696a3 0x2d561e680b701d5))) (q (q (w 0x2d5e0ed835d09e5 0x23a51bc467146d 0x13ea5acc1bf00ce 0xa544c14b5b83ee) (w 0x2aca5aec299001a 0x111435c4b5f8a2a 0x2d8629a8533079a 0x2d225b1c34f0f09)) (q (w 0x2d264cf84670aae 0x107423e849913e9 0x93c57087ee93eb 0x2a0c07d821502ce) (w 0x105c34e869f018a 0x1bc47580690832 0x1a840bb81a50356 0x2d960a386970c86)))))) (q (q (q (q (q (w 0x29843d3847b0355 0x11ee0a3869b11d6 0x1a7c4d0865f1369 0x8540eb847b082e) (w 0x1aa24dac147018a 0x126423e841f12ba 0xd3c0df86a709c2 0x23ac34f82f7133a)) (q (w 0x1a7420c84150d36 0x2d943418557136a 0x1aa44438ab6936b 0x105c0eb869f0cbe) (w 0xe64062847b042a 0x1a945b28683028e 0xe1c2a0447b8cae 0x156c12e858b04c6))) (q (q (w 0x5e404c80f10696 0xf7416d82b702da 0xbdc19d81ab07b2 0x105434d88eb0d3e) (w 0x1ab423d869d0832 0x1a845b28683136a 0x195c0a386970c86 0x11ee35184250d4a)) (q (w 0x155c34d88eb106d 0x221e32f869e906f 0xd541cf49b5882e 0x1aa45b3c50116cb) (w 0x1a9a4dac1d7136a 0x29cc35584590e76 0x1074215843d08ae 0x89c0628215136a)))) (q (q (q (w 0x1cee33986a31506 0x14f42a0819d0ae1 0x14cc11685030b22 0xb5a4dac2270a46) (w 0x116429289a106ae 0x5ac16e89b50d56 0x107421e844108ae 0x1ab432f86a916ce)) (q (w 0x20dc20b869f0e76 0x314541821503ae 0x51c34b86430d42 0x1cee351867308ea) (w 0x1ebe2ab87af133d 0x21d41a682b70515 0x1102145c3dd0676 0xbbc24b841d066a))) (q (q (w 0x6ac0b681930516 0x1a6c475869f133a 0x1cec34e8419082a 0x1a8c0a386430aae) (w 0x195c23d84750ce6 0x1d84116428b8ce6 0x11ee32a899e856f 0x8c09e8add0121)) (q (w 0x155c4b18455130e 0x20d432ac5e1055a 0xfe40bb897e8e77 0xd5458384050d06) (w 0x4c41cf862501e2 0x105434e865711d6 0x106c1e5847a8ec3 0x2d2223dc69b07aa))))) (q (q (q (q (w 0x1a6423d869f082a 0x20de34d828b08f7 0x195632b86550675 0x105434e83351069) (w 0x19cc32a82f70d3e 0x195c475869b0516 0x5b40f5826092ff 0x21d424180f10d06)) (q (w 0x107434d82f707ba 0x23264648682936b 0x120c0bb817901f9 0xe7c15a8099066a) (w 0x1a740628131106a 0x10b44da869f082a 0x1a6c475897f083a 0x1a9433986970c86))) (q (q (w 0x75c10a41798cae 0x115457d850092ff 0x197c15683550d52 0xa2c2ab8835073e) (w 0x1a7c339869d018a 0x26d60bc8419082e 0x3ec27b8263049d 0xb642d844f782ee)) (q (w 0x18941ed8805126e 0x1a0c4fa82f50256 0x1a6432186a109ee 0x106420b869f0d3a) (w 0x1a4037842d0d4a 0x8f428a853285eb 0x25fc12c44f788ce 0x11fc131816d0346)))) (q (q (q (w 0x1bac24d87c70d06 0xbd435684f70d4e 0x1064339869d018a 0xbd6216841d0d4a) (w 0x10b4288827513b1 0x1f1c2ae847e926f 0x24dc356855d8936 0x189427b86830d4e)) (q (w 0xbd409880f101f6 0x1a7c339869d018a 0x10743528419082e 0xb6c15e42f5885a) (w 0x1bc034855f0b4e 0x75c2b48210857b 0xb6c13085a509ef 0x120c191819702da))) (q (q (w 0x3ec1eb868308fa 0xd7c15e813101e2 0x1aac41a839f06ae 0x3144da841d05ea) (w 0x106420b869d0d3e 0x1a8435281790666 0x19cc32b86970c86 0x1cfa0bcc28b086e)) (q (w 0x119c4cf42f5847a 0x1a6c1ea841b05ea 0x89c4ab42f58516 0x23240ed8a6d09de) (w 0x18944cf869908ce 0x1a74062813101e2 0x1a6c17a869f082a 0x1aa420e865711d6))))))) (q (q (q (q (q (q (w 0x5e41458837084e 0x6642a142f58ce6 0x1ab41c2859f0276 0xd2c1a684ad1402) (w 0x4fc22789970d4e 0x12640d381ab027a 0xbbc24b848f02da 0x190c35085570caa)) (q (w 0x19cc34c86570d2e 0x98c2a643d78d36 0x3ec2778acd0a06 0x834277465583b6) (w 0x96428180f102da 0x9cc4bd854d14de 0x12b435486550d06 0xd2c5608744841b))) (q (q (w 0xabc1ac8625117e 0x4c441a839f056a 0x1a7c20a869d018a 0x190c35084ad041a) (w 0x14ec35486990d2e 0x195c475869b133e 0x4c40608b4a841b 0xd34131825b01e2)) (q (w 0xb5a2a6c5050a82 0xd6441a82af069e 0x153434f84150d3a 0x13b40eb81db0d06) (w 0x834356850509de 0xf5c20e84270d52 0x19cc34b86430d42 0x195c475869b08ea)))) (q (q (q (w 0x5e414582f50d56 0xe7c1af82bc841b 0x1a5c32180c5106a 0x105c34f8333086e) (w 0x195c33984190d3a 0x1a7c1ae89a085eb 0x106434e83d7882e 0x19ca2a6c20d0ce6)) (q (w 0x109c39d43d787ae 0x1a7417a854d0d52 0x195c0bc820d0832 0x11920bcc28b0ce6) (w 0xd340a48165115a 0x2464417843b05f6 0x59620f82b314c2 0x594106c2bf0d39))) (q (q (w 0x148c34b864309a2 0x267c32b81790d36 0x23ac32b41658d36 0x2e455881308517) (w 0x5040e382230b02 0x6ac0cc813d0292 0xbd60bb86670e6a 0xd3c17a894d0d05)) (q (w 0x1a8c35286970c86 0x594354828b0cae 0x1a943518179046e 0xd642ce41658d36) (w 0xbec179834d0292 0x298448c882f073a 0x2c4434141498566 0x1a7c17b848302ee))))) (q (q (q (q (w 0x52434e841501a2 0x1a5c32186a1083e 0xbd20a4c69b0cae 0x13e43418503102a) (w 0xe741a783550ffe 0xa2c15986970c86 0x5e421281490d52 0x1a9434d81650d56)) (q (w 0x1a720b2c6a30cae 0x52435481651672 0x5260bc86a30d4a 0x16920b2c2371081) (w 0x1bc09785671642 0x117c3cf412f80d2 0x4bc15c852b0356 0x87c1128227027a))) (q (q (w 0x197c15880b9017a 0x59435585070cc6 0xd7427684f303ae 0x1a5c32186a1083e) (w 0x2112097c6a30cae 0x7c4341816582ee 0x2ada15cc1d70517 0x1aa415c85011106)) (q (w 0x105c34e869f025e 0x1a9421281490832 0x2cb2097c65702f2 0x1a9c25789210e2e) (w 0x2984177834f091e 0x1a6c11b86990aae 0x5e410681790cae 0x526215812f0d46)))) (q (q (q (w 0x159c588803d1305 0x30c1ac86a70b4a 0xd3c1a5834d0172 0x24641d0839d05de) (w 0x1a5c32186a114c2 0x1a6c35182b30cae 0x14f2106c42b0d52 0xbd624c82f38a0a)) (q (w 0x155c3d784910d5a 0x4f4118822285f7 0x23ac17d816d0356 0x1aac106869d01a2) (w 0x5e4354842b0292 0x52634d812f0cae 0x1eba106c1e7167d 0x522232c1ab02da))) (q (q (w 0xf6a0a4c179041a 0x124607d820d86ba 0x1244283cb410d05 0x1a7420b869f0d52) (w 0x8dc4a6454d8832 0x195618f88748b3b 0x4b41cf8a350741 0x2c82333c06f00d2)) (q (w 0x1a84333c6670256 0x1a7434f86570c86 0x195418047178d46 0xf740eb825102ea) (w 0x2e406180bd043e 0x11d432180fb0262 0x1a0a32ac2370cae 0x1a7434f86550b3a)))))) (q (q (q (q (q (w 0x116422f81c68b3b 0x5d42b2889b0b0a 0x4f412881a915c2 0x2d1c10f822303ae) (w 0x2f411881310172 0x190c07d81310186 0x1aac28384750d2e 0x1a7434f86570b3a)) (q (w 0x153438b84e70d46 0x5241998419082e 0x2d7c097c179025e 0x28da0a4c179046e) (w 0x11ec34d445f846e 0x141e12481aa88f7 0x4f427786830262 0x114c28189eb0172))) (q (q (w 0x155c2338ab308be 0x266c16986990cae 0x10744cf8237153e 0x23ac34d86a908f6) (w 0x5244cf42d38cae 0x4bc15f869b05a6 0x2c04226414982f2 0x11541b1822285a7)) (q (w 0x3ec46443638aae 0xd741ed862501e2 0x117e34e86990d52 0x1a0c23dc1d702c9) (w 0x2d822a6c90d043a 0x8dc22f854d0a2a 0x195c0bc812f057e 0x52420b869f0d4a)))) (q (q (q (w 0x15364ac86a888bf 0x109c43345858d3a 0x105c34f845f0b0a 0x4bc0bc82bf0292) (w 0x42c139825c8293 0x5dc341878b0e9e 0x106c47581ab02da 0x155c21689ad027a)) (q (w 0x4bc54f86570d4a 0x79c10f427382f2 0xafc05c8760857f 0x9cc20d88db083a) (w 0x113a139c6a502f2 0x14ac27d8457042e 0x89c2ab85290a06 0x5e41188272842f))) (q (q (w 0x59452f868284e7 0x290c0eb869f0cae 0x8c420a817901a2 0x9ce352817904e6) (w 0xab41728a110741 0x115c48f8865089a 0x1aa421685050a4e 0xafe34e86990aae)) (q (w 0xad401e817701f9 0x4c400881ab0132 0x32409e839f0742 0x79c10f821d0172) (w 0x1a6c34c86970c86 0xf5415f865711d6 0x4bc0bc8a9f0836 0x1ab40a486ab0d3a))))) (q (q (q (q (w 0x1a9a07ec6a504e6 0x1bac39a89ff0f26 0x8c407e42bf8aae 0x11e40d540fd82f2) (w 0x1aac35485050a7a 0x88c0eb813d0516 0x105434f80d11486 0x5e407e88eb0462)) (q (w 0x9cc35686570292 0x146427e40fd8d4a 0x87c05c839f06aa 0x9ce352854d0572) (w 0xaf43b482bf0d05 0x11141cf83a106be 0x2d1410e80b9083a 0x256435482b9043e))) (q (q (w 0x190c13986ad0c4a 0x1a7419984370d2e 0x1a9420b869f0832 0x1aa421682d284e7) (w 0xbf41ef428b8aae 0xb7445a42bd81f2 0xe7406180bd057a 0xae427e8355073e)) (q (w 0x14ac28184570516 0x1a7c13982270a52 0xccc20c84170d3a 0x1a5c32186a501fa) (w 0x4bc21b81790cae 0xfe207ec1490d56 0x3c418a8625080a 0xe7c098874f06aa)))) (q (q (q (w 0x195c47580b90192 0x6fc26f899e84e7 0x4f423281a9088a 0x1a6c07e82730446) (w 0x195c20d88eb0d3a 0x9ce0bc812f153e 0xad41578043161d 0x4c40d5836106b2)) (q (w 0x2e409e839f0742 0x3b2145c21f043a 0x219448f821905ca 0x13bc20e89ad089a) (w 0x149c22b828b03ae 0x155c13986ad0a0a 0x1a6434b86430d42 0x1aac34e86a90d36))) (q (q (w 0x2a7c32b88eb0292 0x5e41188179025e 0x1ee446884928433 0x1ab438883c90962) (w 0x13bc1aa8505077a 0xbec20e844b09e6 0x75c09e81ab02da 0x1a642ab8a430446)) (q (w 0x8c435486ab01a2 0x5e432b821911d6 0x1a6c07e8149025e 0x14040f980108433) (w 0x5b43fa83eb062a 0x195c20d88eb0356 0x2a7c4d6813d0d32 0x864213855702f2)))))))) (q (q (q (q (q (q (q (w 0x5e410b812f01fa 0x86421381490d56 0x86459c80fd025e 0x1140d5421982f2) (w 0x20942b28a8f07be 0x75c27984210b76 0x7405c80bd043e 0xd8c331865f027a)) (q (w 0x1a5c321835d086e 0x106434e84750cae 0x13ca00ec4170d3e 0x10741ae865f0e62) (w 0x1aa420c869d003a 0x7611884170d3e 0x862022c1030e9d 0x5e409780fd003a))) (q (q (w 0x1fd40b68250803b 0x1a0c3a780fb0626 0x2d140eb81f103e6 0x1a7c20c8557153e) (w 0x109c10b8427082e 0x1aac07e8219003a 0x760bc812f0292 0x286a07ec1470f41)) (q (w 0x16cc00e412f828e 0x27a0a4c01d0472 0x8e42d9417984d6 0x86613c89d8842f) (w 0x13ea139c02d01d1 0x3aa145c1f9040a 0x175a15ec3b3074a 0xa1c0e782bf91be)))) (q (q (q (w 0xb4e00e8239003a 0x26f416ec8df0039 0x1cc0d342fb85a6 0x1a0456686fe86b3) (w 0xbbc24984990a86 0x3ec12783dd02da 0x1f1c31a43638aae 0x98c46f86370c7a)) (q (w 0xb4e00e82d304f2 0x7411c82830039 0x73c3f342d385a6 0xd8c44f863c8897) (w 0x18bc0fc862301f6 0x105c0a482dd05a6 0x7404f826305f6 0xb7628c89d885a7))) (q (q (w 0xb4e00e817905a5 0x2d8405c865f0c71 0x2bc41028a2102b6 0xa0c43f862f0c5a) (w 0xb4c11a841911be 0xd8e17d8417003a 0x98c2a08ae715e5 0xa0c311862f0c76)) (q (w 0xb4c46f82350c7a 0xbec20b8149003a 0x7600e817906c6 0x17e20a4c22f0505) (w 0x67c00e82d384ee 0x67c00e86030292 0x14f426985268293 0xd8e4d386c685f7))))) (q (q (q (q (w 0x113625e84ad1461 0x1b7a227c0270fe1 0xefa22fc69501f6 0xaa41e944658c7e) (w 0x137e02e808e88f3 0x153606980d50b35 0x11922c2c3110e35 0x2abc38d44658596)) (q (w 0x18fc42c8873120e 0x1bea2ceca2b0596 0xb2c1df45b38e06 0x195626583468c7f) (w 0xa0a331c1c10275 0x5dc56f42d385a6 0x237c31a862315e2 0xa0c14381bf05a6))) (q (q (w 0x28b2169c14910c6 0x324400468182d6 0x1c5e018815a8dff 0x8ac2c883530539) (w 0xd44389852b0a16 0x1e6c420429d88b2 0x2632169c2d3033e 0x1be637c86f3149a)) (q (w 0x1ec2169c22f05a5 0x20c41694731883e 0x23ea39dc5f9045e 0x1d1615483091226) (w 0xb4c39d823513a9 0xb4e19283e8846b 0x1fd21f4c1331511 0x7fc4ef473b898a)))) (q (q (q (w 0x1da625f8ac28ec3 0x2be2391c4c70e45 0xa842e1478b899e 0x1e4e0518a408b87) (w 0x86a1d8c1e30761 0x10cc255421b814e 0x5ee3e0817a8957 0x13823cdc1370fdd)) (q (w 0x106423247af8982 0x167620c859c88cb 0x1d12122cb150489 0x1be4376474591c2) (w 0x41c1a146f98df6 0x1fbe14b84f88f63 0x1b5a3fac26d104d 0x20061d0865f0566))) (q (q (w 0x12ea40ac1ef0021 0x175a413c4c90306 0x248a418c7e70392 0xec418822f845e) (w 0x72c3f34837846a 0x21160e487e69083 0xaea432c1e30439 0x167423242bb8b52)) (q (w 0x23b415544658996 0x15e4000814e8b3b 0x609b856d0e6e 0x4217843313fd) (w 0x93c0d5819902c2 0x60bb873502ca 0x92a0a7cb630b6d 0x2aaa2b6c26302da)))))) (q (q (q (q (q (w 0x56c11145a980ea 0x24340da88108e6f 0x7c43f689bb148e 0x10941d841b59526) (w 0x56c3f843b19056 0x20ae41b86029023 0x21fe064815b1271 0x1d3c1d881030c49)) (q (w 0x220e1d0869c8763 0x292a44dc0b901a2 0x10f4352816d083a 0x70c24c849b034a) (w 0xa7434d84610282 0x1a8c3568459069e 0x13620a0c6970d42 0x1c14383871314b2))) (q (q (w 0x20dc0a0446188b2 0x2520a0c03b0412 0x59c26c409580ee 0x1a9414e87ad0936) (w 0x1a5c35086a30d5a 0x20dc10481411412 0xa76082817a8283 0x1a9a26fc07509bd)) (q (w 0x1120a0c8370282 0xaaa022c62501fe 0x96a383c2c10ea2 0x1dc0e8489f902a) (w 0x1784312899700ba 0x16c459a48ad906e 0x39a45ac6990072 0x189405788b50462)))) (q (q (q (w 0x1d3c30185e10192 0x22b64568141106e 0x178245fc0af01cd 0x2326024804f03a2) (w 0x1d3c29582270435 0x22b435184591192 0x86e41b86a7106e 0x22b626481851535)) (q (w 0x1892464c4cf0691 0x23b60fc81fb154a 0xfd23bfc77f073d 0x1dfc1aa83f5880a) (w 0x23b410f80b9073e 0x23ee34e86250bc2 0xac41c383510489 0x116405c889b073e))) (q (q (w 0x107446d489b89ce 0x226c111813d087a 0x1c14301853b11f6 0x1c4c3d6822708b2) (w 0x89c3d648db8d3a 0x34447688fb843e 0x1a8c2f0860311b6 0x9d444f48db8e9e)) (q (w 0x8c437f8602921b 0x20dc46d88370c06 0x226c3bf48db8282 0x1c14301853b0172) (w 0x1c1634e871308b2 0x7e40fd8b43024d 0x1894301800d043e 0x1c163d682270e0a))))) (q (q (q (q (w 0x1a9434f8a3b0d35 0xf044648a6706aa 0x10fc21e82ad083a 0x3441138223027a) (w 0x116438287ad0c06 0x15431281050d46 0x3c402b8049009e 0x28447d86a28e0b)) (q (w 0x236c382874f014e 0x50610d8141106e 0x1a9a10dc0390119 0x250a0a0c8370282) (w 0x13242d4470583e6 0x226e05387e28b53 0x50641b81410d55 0xe0c15383891449))) (q (q (w 0x1c2602c870891b7 0x2bb247dc07514a9 0x20bc352491f86ba 0x254a49bc6a30d52) (w 0xae435248db91b6 0x250e033808c9273 0xcfc15283270fa9 0x20743524957911e)) (q (w 0x1f663ec889e92f7 0x2152398c7310d49 0x7f444948558156 0x1a8c39886a89127) (w 0x227e4d8869a8e63 0x1f8a4c6c7550021 0x130c4b949a78986 0x26ae05389aa936b)))) (q (q (q (w 0x1a7a3bfc77f0d39 0x277e34e86a912b2 0x23b411049eb906e 0x17843a7815b0462) (w 0x1ab2110c60301a2 0x98c35489f58f4a 0x280631285e11516 0x34445a8231117d)) (q (w 0x2bc3c48a01015e 0x178431289eb0442 0x1c82110c8370c06 0x3443a788db136a) (w 0x277c068889b0c06 0x50441b82210c06 0x180c43f83b08443 0x109449c8ab68763))) (q (q (w 0x11744eb489b8d3e 0x1a6c21d839d14c2 0x11d404a8291113e 0x30c2b285bb1136) (w 0x199c07d8131017a 0x1a5c32186830d3e 0x1a7458a803d09ce 0x2f641b86a30bc2)) (q (w 0xd544a984c1107d 0x199e1ee83db05de 0x109449c88cb0a01 0x232c4a9483f81f6) (w 0x1a7c07d883f012a 0x1d3c05e80d10d06 0x20fe41b85e10c06 0x1a7c44f80fb12a1))))))) (q (q (q (q (q (q (w 0x1a741ce82ad0d06 0x269c056835506f2 0x20fc0f980c9015e 0xec30186250762) (w 0xec61108141106e 0x50441b86670d3d 0x3c43a780bd01a2 0x20dc02285e10c06)) (q (w 0x29c05087e2817b 0x8841d8803b017a 0x227c260892e817b 0x5ac1154221855a) (w 0x8ae28288030a4e 0x163c11583f50d59 0xe8448c80c30abe 0xf434e83810442))) (q (q (w 0x8ae35486430d2e 0x82411580d10fc5 0x180c02e8b310282 0x17843a788ed0c4a) (w 0x180a115c837017a 0x113439843b190fe 0x1cda226c42b080a 0x11343568803044e)) (q (w 0x189430180c90d52 0x50405e822b0762 0x109442d422b906e 0x11361fd83150763) (w 0xdd434e82210739 0x2402110c44d06aa 0x1d3c1bd81f30192 0x180c0a0822b0442)))) (q (q (q (w 0x88641b80bd0c4a 0x414115c1010e9d 0x2f43128221089b 0x107c51e40bd906e) (w 0x163e399840a8443 0x2f60a089750179 0x142c1ee831f101d 0x137a0a0c5290a56)) (q (w 0x1f41a344df839a 0x2f441b86aa8ccf 0x1cde2608aa68e63 0x203e0ab84cb10d5) (w 0x255a41fc3ef0681 0x42c436486b8982 0xa4c1dc486d8016 0xb8c16a487f852e))) (q (q (w 0x24b42cd896a9137 0x14d245ac2cb0b96 0x12b450b48cb96b6 0x1b3c4fb86de91db) (w 0x3ec1ed49018dee 0x24b613b8ad69233 0x12044fb82470f8d 0x1b6a497c2f70936)) (q (w 0xa9c205493995d2 0xd543144951854a 0x1a6c57486a492af 0xcac2c749a78d3e) (w 0x9422c7c8f5084e 0x169404d857f02fa 0x2ad42058385051e 0x212400e819f039a))))) (q (q (q (q (w 0xd3417c82f106aa 0x1d5c13288751232 0x11d44a884e70732 0x178430180fb0b1e) (w 0x269c350869b0d2e 0x98c466409b8d3e 0x17ba0bec5e70eae 0x1d5c13189f7119a)) (q (w 0x5f607d817d01f6 0x2142178c3551231 0xafc2ea457f8656 0x1d5c13188cd136b) (w 0x2c324efc0fb0136 0x13f24f5c0070146 0x23342f44a01958e 0x288620782771423))) (q (q (w 0x289633c807301f9 0x73c2728927003d 0x288200fc32d0656 0x1ab404dc09b13be) (w 0x17dc0fb88e2865b 0x102c1c5839509fa 0x2544480858f0afe 0xcb404d86df01f6)) (q (w 0x102c00f85f689cb 0xe5441084fc91c7 0x139447188218716 0x1a9204dc09b065a) (w 0x24bc49c432d93ee 0x238e04d89a489cb 0x98c1aa881f0505 0x238c07d875707b6)))) (q (q (q (w 0x207c04d89c0903f 0x267a04dc09b07a2 0x11021e8c69b1116 0x290c19a86730416) (w 0x94411381d710ea 0x1a5c35180fb0282 0x5b457382650c86 0x12f42478493083a)) (q (w 0xcac34d899f0d56 0x1a7c1c883d3064a 0xe442058951134e 0x180a105c3d10136) (w 0x26c10583d18796 0x123e00f85d48417 0x169427e8ac509ed 0xbf41aa83530b16))) (q (q (w 0x21d448c85030a16 0x1d5c365826505f6 0x1b2433b80fb02fa 0x1b1435786470d9a) (w 0xe4441b840b063a 0x82a17dc09b0416 0x1394379417d82fa 0xbec0be831d869e)) (q (w 0x17a40e788ba82fb 0x5f4361834f0db6 0xe44205832b12a2 0xc720bec20b0136) (w 0xe442058609091e 0x5f41e5860d0796 0x1b2a0bec20b0136 0x9fc0df81cf08c2)))))) (q (q (q (q (q (w 0x179c0a082270452 0x1abc3ab826304ca 0x1b1c33b80fb0c8e 0x1e7409842fb8d9a) (w 0x99417c83370282 0x19fc07d8ae710ea 0x1b9432786bb0dda 0x270417d834f0df6)) (q (w 0x28120a0c83710a2 0xf2c17dc609103a 0x102c195858f0282 0x5f404d839112a2) (w 0x7342f041418416 0x1a6c4cf878d02fb 0x25441e9801d0aae 0x237c04d83910282))) (q (q (w 0xe444a8840f07a6 0x7dc14141418136 0x26c1e881408417 0xc742478afc863b) (w 0xe4420581410796 0x255c42d41418136 0xd3c42886fc863b 0x2ba437b43d18b1e)) (q (w 0x1b3c1e886cf0dbe 0x102c195814112a2 0x186a1e8c09b0722 0x26c0a083d10796) (w 0x50616484108137 0x109448c835510b5 0xf4634f888b0593 0x101c20482f10b39)))) (q (q (q (w 0x2704312809b0592 0x7340dd42c987a2 0x10460e6876887a3 0x1894208827d05b9) (w 0x11862f08603003a 0x3a2247c55715d5 0x13e2272c0af0196 0x109448c83550a32)) (q (w 0x189404d85b108c2 0x1032164c69f0592 0x23d4213832b11b2 0x13de152884c88c3) (w 0x21242bf838b0819 0x26f425688f509ee 0x21e22c5c09b0592 0x12f415588d304fa))) (q (q (w 0x179e2038409095a 0x2692327c0750e9d 0x26c164858b0bce 0x267c256848e8b17) (w 0x1a6c2f08603003a 0xb2604d82c90b16 0xb242bb823d0c05 0x9e44bb42c98136)) (q (w 0xb24445842511b2 0x26c16482190136 0x13e42ce8424891f 0x10922c5c2a7054a) (w 0x289436b459d9116 0x231c48c86c30db2 0x25d401d82350b3a 0xb242d8858b06aa))))) (q (q (q (q (w 0x27622c5c48f0136 0xb242c5848f04f6 0x2464361448f8136 0x162c48c89be8b17) (w 0x26c28c848e8b17 0xefc0168962891f 0x131421382c711e2 0x123c40e89bc8b3b)) (q (w 0x21e446982aa8cef 0x1b1a357c4ad097a 0x1cc36686cb1076 0x10744e080fb0262) (w 0xee442d80b9055a 0x1674357803b0776 0x1024203827b0556 0x26c1648a090cee))) (q (q (w 0xd542c5459d891e 0x101c13d86af0b3a 0xb2424786770812 0x123e16488370136) (w 0xb2404d82170bf1 0x162c13d8aba8b17 0x5622cec09b0592 0xb1c1de8453005a)) (q (w 0x16c41d8855708d2 0x123c04d859d05e2 0x162c13d8a110b16 0x17521d8c09b0592) (w 0x9ec16e43bd9522 0x26c164858b0762 0x1676256866c8763 0x26c13d88df0779)))) (q (q (q (w 0x1abe00e8afc8cef 0x26c13d859d0cee 0x123c164858b0762 0xec4117858a8763) (w 0x144455f422f8592 0x8be04d82c9045e 0xb2627b84610afd 0x189420487110c05)) (q (w 0x13e21d8c09b045e 0x175c1aa88cd0a8e 0xec444584251232 0x72c3c644618136) (w 0xec42308557003a 0x8bc1c884f707a6 0x23342ea43d3937a 0x26c1e9846184f6))) (q (q (w 0x26c20487110762 0x1c4457e822f07a6 0x26c11783d30812 0x103416489bc8763) (w 0xec411783910136 0x176c3888afc8593 0x26c1d882c90812 0xec631782c9845e)) (q (w 0xec420487110c19 0xb26164809b045e 0x8bc16483cb0bf1 0x8bc16483c70b62) (w 0x9b8136 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135730190),(1,14647012050793696149510),(10,47834058014727),(14,14966702233),(15,9187564037727346761873),(29,1425454),(31,16616688737388483058371445666674262022),(34,105565666893958),(37,792727552393306248),(74,1058467972115472523),(77,73450397984372232077983803),(78,990895282651816076),(79,12953551001),(89,120958829699219),(94,9150621010532305518713),(126,3948067134974747598862),(132,8191340768108727459987),(134,119859250954395),(135,131404525060142),(151,4243233079294842822703),(157,1819509227992186914),(160,8191322754810601742471),(161,623994928667413969166757707983),(164,14966775855),(166,10847144907794660253702),(167,1080977170065604742),(175,1076474122610204806),(178,481935191867539503),(188,12953542809),(189,8191340768109532520602),(190,132504037499055),(191,10994736881380184383498),(216,100067437764751),(218,1094506113641406639),(220,72846562317888475188551850),(226,1000293334843900825879632478242),(232,8855301942176283476108),(239,1378164161762451474),(240,1378164162030886930),(250,8965991420966902775942),(261,12953551027),(262,63228026216474),(263,544965794837422121),(267,16980123801),(268,1139544862251368641),(269,905307647472943244),(272,4243233078744281899050),(277,8080538681735304528006),(282,12953509935),(290,307045703955143720059131199554),(313,7969745625102869921927),(320,1139516821147680944),(324,1085473625686343825),(325,16309305533),(326,2332724719933924086383570313297926),(327,282280555275775397087943393298),(328,194621209395299),(333,12027736546106740891654),(334,8191340768109532520587),(347,4427668968992063946786),(348,73449327915570172112101423),(349,15052930516600733884422),(350,8228216246805170692244),(351,12953264272),(358,1071974922706886791),(361,128657693171867),(362,1035941177416278150),(363,309520072802662002023507492930),(366,1139544312495554748),(371,9187577548526832779416),(373,9150634525729301405844),(376,14160715835),(377,68727597850732),(378,130300517490803),(381,129207516119192),(383,12175256455500821782538),(384,262466865186225991416331452422),(395,981897982156300426),(396,70730351788228314701971594),(397,1053962173263995018),(398,1094498961446363215),(406,1053947872028516378),(407,132504104411281),(416,113813011087502),(417,869297544366366874),(428,43433930907690),(433,131956832059494),(434,8634116677871190270156),(435,12470512453668838203410),(446,1089990970954121427),(447,981902380739747986),(448,1089988771796639890),(449,1089990970819895442),(457,133605831155925),(459,73752592536779443454320793),(471,73752592532275843088703636),(478,106115489980568),(481,1121515618656944322),(488,8892402596457726746766),(491,8228180207562656735319),(500,1819518574713471015),(506,9335052420824926757018),(519,138553297944732),(520,1085494517279613073),(521,1089990971155439762),(528,194620672491619),(529,194621209362531),(530,15705358563),(532,9298244511517399384267),(533,16242229475),(534,16242262243),(547,128106460790951),(549,16174817425),(550,986393882047766662),(551,8965959893569615552647),(559,1135026965348057115),(560,1139543209829179544),(561,13282200732404980432968),(562,74962330121229603585056975),(571,4612208499213262872658),(572,1117012018358452376),(573,806203163278794799),(584,63228026216507),(590,9187568539678377894089),(596,1058470172145868939),(597,37480832969660159133810722),(605,9298240007917839073450),(620,544997684567400496),(623,1085463728000999563),(626,7969961800084342595720),(639,1099011914909499539),(643,2176945510119796596750),(644,8781690632659353026761),(646,13724936103721805086804),(647,13724936103172116332594),(651,1139544311153205436),(655,1139547611030438067),(662,1139540462862303411),(663,9187577560622870315190),(664,9187577545770603921478),(667,1121523865061097589),(678,1022435325195247754),(681,1085496717980852429),(685,14351864145614343323654),(686,6899775906637048275042),(687,14499438098204019736582),(688,1747451633954258978),(689,282280554242609088729612304402),(690,14942159955973048975366),(691,15089733908562725388294),(692,123617129618052973334986786),(693,932353984919879819),(694,103915324923954),(695,1787984030600593442),(696,1805998429110075426),(697,247614002861602096447494873094),(698,3187043),(699,1139547611231617208),(701,3285287),(703,74962293205222907937661128),(706,1040451924875927691),(707,623997044324487271618218393794),(708,1382660064137248802),(711,623995230714383414939600142530),(714,3689623566207970246690),(717,124804368777350),(719,14942313105852063088706),(720,80273610948643),(721,1035908187906162790),(722,15052993570294320398402),(724,1058442681200550027),(725,64383048328715367900954771),(728,1139532215182966941),(729,136355549659256),(731,1080944184179867760),(732,85771705991302),(737,8671005664617938149581),(738,113812742193227),(739,1116972981198831736),(741,1040450275608486035),(743,1053922586415644778),(744,80274013634694),(745,3357699279667998572614),(755,344406135513004305246628688156324504551581),(761,1135040156668993653),(783,1040449725315375251),(788,58829979664463),(799,8523395679932774998166),(802,1085498366912733360),(807,7084337934513338441862),(809,69520872399639044158505094),(810,1040453573606424718),(812,1121523315976560841),(813,8892402627248079364297),(814,15503941839),(815,63228026216470),(817,122105677195625108930363426),(818,73449401725068866288173190),(819,8781650092015765282961),(820,76473450421187801912041673),(821,136902151209136),(822,139104530301116),(823,72846562326917117336158402),(830,70730646769417284110114830),(832,3874266646781448519714),(834,837749804301860922),(855,131956362297518),(860,9003105606939157643476),(885,4612194984015730008111),(892,623996742129952889802278699058),(895,101167351931027),(897,136353267253361),(898,1094498968963309715),(899,626463856500081148675191488666),(900,1071978770997797003),(901,8670969627573977735313),(902,16443252924),(903,1071975473000079495),(904,977399330331181209),(905,66528239034471),(906,1035947773545725979),(907,126457193283751),(908,136904768463032),(909,127008023109834),(910,8781650092016101015691),(911,7822351843989569159307),(912,1071978770997665931),(913,1058467972115964046),(914,1121528264047395016),(915,463901001410535466),(916,463901001343385614),(917,828762948495417479),(918,8781650092015765217415),(919,1094478076094898346),(920,1117019166324744326),(921,133605831188693),(922,481917598943272974),(923,8892330563055696093323),(924,136355079839911),(925,1094503917571096746),(926,68311392898444387619881006),(927,1121523864993988761),(928,1139547611231568050),(929,9335137999664885547210),(930,5111766455038992325608414159487181),(931,963850593868234838),(932,2176963522319282823190),(933,981864992377716826),(934,1134987379708313724),(935,105562915291270),(936,1139531116141191322),(937,101708516868118),(938,122060556427459),(940,819735405792378934),(941,1040432131183337622),(942,1139532216458084546),(943,1121530462063755417),(944,139104328958137),(945,1121496924475826326),(946,1139516821147631770),(947,846779546229497995),(948,132506654941360),(949,122060220686486),(950,1062978718233223343),(951,14899863727),(952,1085473625686343855),(953,1139547611231699122),(954,127008023109774),(955,1139547611231748312),(956,1035945575462789254),(957,1044962120432017583),(958,1040432130981970062),(959,1089990970953957398),(960,544997684231585830),(961,2535600817311215543840439949131810),(962,927821796849270862),(963,8080597228530393317516),(964,999917329071677587),(965,932341341542989959),(966,8892402621749917139120),(967,8892371093803075444872),(968,1040453573605965959),(969,103366643605651),(970,1071974922706862215),(971,8486484158686758821927),(972,12550873242),(973,2028404386284037923462673126735878),(975,264949393987743655112111964166),(976,481917598876090382),(977,111607678853218),(978,68727597850684),(979,3800470679781707800623),(980,1071985919098314891),(981,1071985919098216587),(982,66528037625912),(983,132506990534832),(984,986394433817034909),(985,139104396075228),(986,1085485721589465289),(987,116009685147786),(988,16980476124),(989,139104597278913),(990,486447588594638895),(991,132506990731465),(992,122060489121946),(993,1035947225669755014),(994,1139544860908855483),(995,68727060914236),(996,8781713157803979694219),(997,1094495120404332698),(998,999912930287149198),(999,1040449725315760270),(1000,995414828352340162),(1001,999912930287083655),(1002,9150670558927857172680),(1003,16175055055),(1004,58639839069354977142194310),(1005,16712007896),(1006,1053968769527734371),(1007,9187577558973267247304),(1008,1085489569880162502),(1009,8486326530506415587462),(1010,83572682735750),(1011,1581232),(1012,131954348769424),(1013,1581235),(1014,16040878255),(1015,134156727894211),(1016,1094477526070509718),(1017,73450877460088965743984778),(1018,986394433816969373),(1019,105564928573576),(1020,8966135555399117086874),(1021,129207314800838),(1022,1094495120403939478),(1023,1094498968359362743),(1024,8486484121852918226966),(1025,68727597850680),(1026,2028466291749516060052333485178886),(1027,1139547611231781084),(1028,9298280541963685781725),(1029,34760565358550211042435099),(1030,563012083009732682),(1031,1040455772629557383),(1032,73450729886136376067539078),(1033,1040449725517127830),(1034,7158178974346951868550),(1035,9335124487216131956941),(1036,1099011914909311159),(1037,15089733922307694616582),(1038,16175161566),(1040,1121529912710856917),(1041,1071970524055822351),(1042,14942272563556993163270),(1043,9298240006267967332527),(1044,61057026490673648194666635),(1045,1499288),(1046,139101174431901),(1047,517972787932479526),(1048,12953444508),(1049,6789090952341408063623),(1050,5839044663),(1051,1581239),(1052,15772401871),(1054,8781442908838572466311),(1055,8080624277618901082254),(1056,16174817455),(1057,12953452697),(1058,12953444497),(1059,73753440677124285508771914),(1060,569519521424225367597751271618),(1061,1071978770998050951),(1063,1139516821147631786),(1064,9150670557828278436040),(1065,8670956099179688108171),(1066,116010826260627),(1067,1121530461929537689),(1068,74962256325246109491986630),(1069,16309305554),(1070,133606435250386),(1071,601709892007970333899510874306),(1072,56630687973455),(1073,15772475614),(1074,102816686727334),(1075,136905506963639),(1076,47832514355250),(1077,614091105900292574228529144006),(1078,73148203427459771806474379),(1079,71939277553795349765021835),(1080,136905506832567),(1081,1040450275608510671),(1082,6107512891),(1083,1071977121730609294),(1085,136905372827879),(1086,981904030141407378),(1087,122060287959235),(1088,128654538793115),(1089,117660629647382),(1090,8633918497494601515146),(1091,981890279601266710),(1092,133605831123122),(1093,16175128798),(1094,69823804979453883109982342),(1095,71939720343215909902057670),(1096,15503966415),(1097,16980345011),(1098,15973671119),(1099,71939720181062681064751242),(1100,1071978770997559371),(1101,1049465170840576134),(1102,128654538793103),(1103,1035945575865385031),(1104,8670969634721743102099),(1105,9335174029561080512725),(1106,1139540462862344379),(1107,999920078252826651),(1108,1071978770998018063),(1109,106115489988665),(1110,1058470171944280203),(1111,563016481593237607),(1112,133603280773290),(1113,12952510521),(1114,571995401502796126497476264070),(1115,9335151511563212128460),(1116,626472924366164548418442690754),(1117,1117025214578360496),(1118,999917328870269063),(1119,6789108968389319221384),(1120,68727262290027),(1121,999917878961135687),(1122,73148203422957272563351750),(1124,8191286724913870004366),(1125,1121530463943147736),(1126,132504104698001),(1127,1139543209829179537),(1128,121510599155912),(1130,71032730812578761746538634),(1131,76171292834334579537576138),(1133,4908912643605202254936924618899590),(1134,130305953980587),(1135,12953297049),(1136,1085496717980950733),(1138,923349533773119624),(1139,16980476089),(1140,563016481593237611),(1141,113262582947855),(1142,626470506440742849764356899020),(1143,15973703895),(1144,1071983720075436198),(1145,986391685037965469),(1147,12550750362),(1148,1139543212648243401),(1149,1085463728873414795),(1150,846779546028187787),(1151,1058449279075721355),(1153,132502963200105),(1154,1053945679448522926),(1155,73148535482366097423524041),(1156,1135039612953878729),(1157,139104395952333),(1158,626456299680560257235109888134),(1159,995415927595483293),(1160,138554573168861),(1161,76171182144862937690120394),(1162,136905506963643),(1163,12282282134),(1164,6107578427),(1165,8523350638987960705218),(1166,76473081472792229632860314),(1167,4243233078744281964594),(1168,1121515617918664857),(1169,12953518237),(1170,999912930018713742),(1172,136905372786904),(1173,136905372664009),(1174,16711688349),(1176,873796744135131270),(1177,1139540462862344349),(1178,9335174029561080250551),(1179,8929278100444950347814),(1181,128100017422374),(1182,136905506881719),(1183,102816619405466),(1184,517970588104056911),(1185,79723989368847),(1186,1067475172176052429),(1187,1094478076094898330),(1188,134156727763131),(1189,136905506832571),(1190,8966153550553824026798),(1191,1058467972115964102),(1192,138553297944777),(1193,69521425950599287017750662),(1194,133605831172311),(1196,7718264919),(1197,73148203431966121018384589),(1198,139104530219195),(1199,102816082509963),(1200,1040432681274695830),(1201,71939609680754869359984774),(1202,106115422830746),(1203,71939757254709658328088714),(1204,8781690629910171271334),(1205,1040455773166624934),(1206,109408319979558),(1207,8523364152535621886146),(1208,255045873673460613462607675402),(1209,1035928531287326854),(1210,16175055023),(1212,517946396499173414),(1213,132506050887786),(1214,1040453574143369358),(1215,98409981984790),(1216,1049460773398061206),(1217,72846451619420630209118346),(1218,57181517455398),(1219,1071983720074961031),(1220,1040453573606457486),(1221,1089992620221554834),(1222,8191345281051384692870),(1223,1121528814205788361),(1224,1139547611231772898),(1225,133605830893746),(1226,1071985919098724522),(1227,13825998961),(1228,113259361722383),(1229,1121523314298642585),(1230,463901001410535438),(1231,16107700303),(1232,5839142967),(1233,923334691171475592),(1234,16107815104),(1236,7822338328239730204809),(1237,133605830647955),(1238,71939609680763667063554182),(1239,8966189605742276296870),(1240,1035945574924935239),(1241,12550873258),(1242,1581200),(1243,995415378779332754),(1244,76473561178222231981219978),(1245,9003105614084372316335),(1247,131956025802831),(1248,131956026753114),(1249,132506722099376),(1250,224308023312483),(1251,601708380518645410685210747014),(1252,16107815056),(1253,968374537145409671),(1254,1058473471284658342),(1255,13825671281),(1256,131953878229050),(1257,7600878270131204579382),(1258,12953542840),(1259,2028466291749516073564784185065478),(1260,1139544862251368636),(1261,1139542660073611439),(1262,8781708649256550097071),(1264,139101174456496),(1265,8781690624410935222407),(1266,8523413698176957669511),(1267,1121528264047132851),(1268,8191345281055142944907),(1269,569517707998579937309007175827),(1270,128655344099471),(1271,8781704123664945242278),(1272,7969898747490334834833),(1273,1139531114798727325),(1274,1135012667334746172),(1275,58829979639834),(1276,8191345281055680061597),(1277,40213812376413816909377341111314006216),(1278,139104597278877),(1279,486447590205251631),(1280,9003105615184957808815),(1281,576949579732942313738684973250),(1282,16107372623),(1283,1094503367748239538),(1284,15772401839),(1285,589330189051624733917454647434),(1286,15503966383),(1287,1121502422637977753),(1289,972878135363313800),(1290,9187397389694505525384),(1291,71939794188743398680805580),(1292,100617059221639),(1293,517972787999858726),(1294,129207314800782),(1295,224308023345251),(1297,9298194954321929101383),(1299,563012083009732650),(1300,9298023766407657570346),(1301,9150666055327894225062),(1303,14430101679),(1305,9003105614086855344295),(1308,1071977121730117771),(1309,481935193411280922),(1311,8781708647058667856007),(1314,132506990764208),(1316,522480785270988887),(1319,4464630041924447559750),(1320,986403781008244890),(1321,8191345281055143190685),(1322,1085463728873414798),(1323,102816619511962),(1325,842270998262898835),(1326,1094477526137757831),(1328,463918595677175855),(1329,70730720759141332610760839),(1330,932356187030143111),(1331,1058470170803429546),(1332,999919527893614667),(1333,1040432681274720431),(1334,517946396499173398),(1336,8486430115490425069607),(1338,119857236893723),(1339,16980582593),(1340,117659959230487),(1341,999917878962176023),(1342,71939720181063231424749703),(1343,111607678853162),(1344,130305751867434),(1345,47832514355238),(1346,94011465785382),(1347,265742617134940179),(1349,623987674079266906143974391953),(1350,2007233),(1351,14942159963120948363279),(1352,106115489980561),(1353,1990851),(1354,1099011913835569335),(1355,131406874632330),(1356,9150666055327894224935),(1358,828762947891437703),(1360,8781690634858376061063),(1361,103366643630227),(1362,6936682921528617214091),(1364,1040453573605990535),(1366,69823805015486530030190735),(1368,14351864159359312551942),(1369,1121530463808970936),(1371,8966135553199758000274),(1372,91812912316438),(1373,132504104698031),(1374,1753174),(1378,14351864157160289263626),(1380,1099011911687299098),(1381,1139547611231649980),(1382,517946946456313882),(1383,8670987648569691291822),(1384,1085495067438227601),(1385,2029367053930761338907),(1386,2535548808413768866215935795871778),(1387,16711688380),(1388,481918149437308975),(1389,139104396075184),(1393,282281160218219465731658104847),(1394,247607957162439724845376921610),(1395,1094443435035164731),(1399,517972787932512298),(1400,12685074598),(1402,83020846162007),(1403,113813010628679),(1407,76473745663672971553325268),(1408,109409125228631),(1409,100617260572822),(1410,76473265958251212253388978),(1412,1139541013624782927),(1413,50033080877071),(1416,102816619372694),(1417,481918149437284378),(1418,991333),(1419,2250768515762013560846),(1420,1121528813870317752),(1421,981902378725490711),(1422,130857454854339),(1423,1094503364929478830),(1425,626469296297244442894173061260),(1426,932331444260397192),(1427,8117490716677812420753),(1428,79723989368881),(1429,75264524574548275565707448),(1431,905320292393558156),(1432,8080633257327412322444),(1433,828748653367836808),(1435,1071983717994905774),(1437,9187464943690929381529),(1438,102816283861146),(1445,284756435538791074326567403526),(1446,136905506881689),(1447,463924643528040486),(1448,133603280773274),(1449,131955221282874),(1450,9187437916593593720982),(1451,4243192539750297198647),(1452,79723988656143),(1454,1085496715900305582),(1455,1121529914053157048),(1458,14160683030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577228,get4 s2577228 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577228 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8be15082a30815 0xb2600680090e9d 0x2a4c04d43b1801e 0x18a428188468137) (w 0x2a421e9c2f71182 0x1cc394448f84c6 0x1a8c394867289ef 0x23f4332454791d6)) (q (w 0x167604d86828b17 0x422edc1551079 0x19de081866581fe 0x176c33b82710b15) (w 0x12fc2ce85e1039a 0x98c54545db881e 0x142c06f86778a82 0xa3c1dc83c1070a))) (q (q (w 0x3c404c834b055a 0xd544fb834d0676 0x1a9447582f70c52 0x7435686a10d56) (w 0xe6401d85e10c06 0x103c2ed869b09ce 0x1a9206fc8090d3e 0x18a434743c18c52)) (q (w 0xf0434d45db8d0e 0x109442d83550783 0x280206fc69f01be 0x1914205838b072a) (w 0x1b260e584c30d77 0xa3c20e84a108f9 0x191420583850e66 0xd342ef8099039e)))) (q (q (q (w 0xe6425f83d913ee 0xbdc06f868b09ce 0x26c34a86870d1e 0x264212831c8133) (w 0x26604d86870d1e 0x264147c26d163d 0x26620780df0d92 0xa3a00fc01f0bbd)) (q (w 0x264344826d1576 0x26620780df0136 0x1ab435283d30d4d 0xf6a06fc0990d36) (w 0x55422a431d81e2 0x162a1c2c4cd05a2 0x2702250c8fd0cca 0x1a422c5c09901be))) (q (q (w 0x1a1c347869507a6 0x554239845287a7 0x2d4c13684a105a2 0xa3c1e942d1899a) (w 0x103c04d895105a2 0x2644e0858b0132 0xb461368ad6851f 0x26c2c5828f16a6)) (q (w 0x2d42147c099081e 0x37c13683db01e2 0xd54207809b0bb6 0x2704147842510b6) (w 0x230c19d40998132 0x1aea06fc2f70c52 0x264264859d0396 0xa3e04d868713a2))))) (q (q (q (q (w 0xe44424801d0c01 0x21444e843d38716 0x163c1e9840b0656 0x26c343828f12a2) (w 0xc943b6428f8132 0xe544a443d38656 0xf4c2c5c40b0716 0x2622edc28f0132)) (q (w 0xe444244665903a 0x15fc2c5468b8716 0xd54246885a8aff 0x3c408b83db04b2) (w 0x103c2ac81eb167a 0x180a2c5c099051e 0x176c2c58695803a 0x3c41018ac88b17))) (q (q (w 0x7ac136825b0506 0xa3e147840f0b16 0x162e1c583951529 0x191424981bf1509) (w 0x176e192832b097a 0x282401d814713a2 0x26c338868d0d0e 0x2642c7868b0816)) (q (w 0x5b42a346bb92a2 0x21243ef84f5092a 0xf2c502869a892b 0xa3c40e803b092a) (w 0x1aec1e983250656 0x25442c7868b0816 0x13dc33f44958132 0xbea27ac34f0dda)))) (q (q (q (w 0x103c24a86bb141e 0x252a17dc099051e 0x13de20584958716 0x6fc1ac467f87a6) (w 0xc94249816d0c8a 0x1a6c24a840b0656 0x155c341867f0076 0x26c04c828f05f6)) (q (w 0xf0c1ca87de86b3 0x1a6a24ac9510816 0x124c01d816d09ea 0x1254195832507a6) (w 0xa3c04d868306b2 0xbec2ab80990b1e 0x102c1e1882085f7 0x7c4e84359851e))) (q (q (w 0xa3c04d868706b2 0x103c17d82d105f6 0xe94438401f851e 0x7c1478665127a) (w 0x2532168c09b16a6 0x162c20583d30466 0x264147858f003e 0xa3e34f801f85a2)) (q (w 0x26fc2c789510afd 0x26c34486c30132 0x176c36d42d1803e 0xf4c3308147069e) (w 0x163c36b84f70d12 0x26c34486c30132 0xb46168801f0cf2 0xf4c3308235051d)))))) (q (q (q (q (q (w 0x1a24168858b0816 0x7e04d8099003e 0x274204cc09b0c45 0x26413d85df119a) (w 0x7c2ce809b0d0e 0x1a942f3899e8133 0x128401d88eb01be 0x16c430183c90282)) (q (w 0x9d4204869f0d36 0x26e00f86250132 0xe14531846905b9 0x37e13a84a102aa) (w 0x1a5406f842512b9 0x1a54584876c81bf 0x1a6c06f88ff062e 0x9d4204809b0b62))) (q (q (w 0x26e00f80990c4a 0x9bc14281cb163d 0x26404d826f05ba 0x122447340df803e) (w 0x9bc427828312ba 0x26404d80df03d6 0x154397401f803e 0x22c2f04099928e)) (q (w 0x26e113882c8117 0x1afc34c840d0a52 0x8bc27c85030a22 0xa6414b82a30542) (w 0x1a2c4fd401f803e 0x1fba06fc01f1092 0x17408f41418532 0x27ac20c83ba845f)))) (q (q (q (w 0xa3e0838a56846b 0x366002800b01b1 0x204a168c1630349 0x106431f42fb86ee) (w 0x1aa446f863886b3 0x39404943858c2e 0x9421e1c061023e 0x1fc00843d382ee)) (q (w 0x7bc52d440b8f16 0x103605e86aa83df 0x88c10f81511029 0x12560a98454881f) (w 0xc5a27ac35d07bd 0x6f401d4317864a 0x63402c886c89ef 0x119c25f8b1c80b3))) (q (q (w 0x6740cb824e8aff 0x163e050874e8b17 0x1aca2cec1db0429 0x27ec1be45db90fe) (w 0x16602c818a86fb 0x19f4346899d0ce1 0x179e1888a508317 0x285a30bc2b10875)) (q (w 0xe6c19d4639854a 0x7e427e439b8262 0x4e4241463f840a 0xd743144645826a) (w 0x199603981308cc3 0x294233cc26d1521 0xd4048467d861e 0x86c155467f80f2))))) (q (q (q (q (w 0x976136825c8437 0x14fa343c1ff0e31 0xfb41bf453f8936 0x96c28088890152) (w 0x15da34ac1eb0516 0xc0c48d45779242 0x1fea359c345068e 0x105c4ad46bb8586)) (q (w 0x1b9639c89c28d93 0x1bce22881b1068d 0x26cc3cc84ad1101 0xbdc24046f791ce) (w 0xf9c054837e8dfb 0x60c21243e78716 0xacc1d0471984b2 0xd1c17088d08e73))) (q (q (w 0x26043ed4757868a 0x1a9c33c801c8edb 0x19e62f886370c2a 0x1e2e0f181ff043d) (w 0x1e2c0a886bd0fb1 0x3fc08185b68f3b 0x1f6e11886148fb3 0x1af40f18767081e)) (q (w 0x1df2207c79d0f16 0x8923b3c4cd130e 0x872207c40f03c6 0x1f6431b478b8fb6) (w 0x78c130878b02a2 0x1e763ed88648f17 0x5442db80c90c29 0x1e2c20781810f3a)))) (q (q (q (w 0x1b6c07d8690881f 0x9460ed82508f17 0x299a3cec4851371 0x29fa3ecc313030a) (w 0xe407747db8936 0x3ac17487d08fbf 0x122c1a042e981ce 0x1f4626489dc8917)) (q (w 0x1a723f7c01d0fc9 0x20043614809910e 0xe361c683829003 0x8ba209c4130a6a) (w 0x207e31285e10206 0x155c4778895003d 0x13e41f086b89043 0x79c58147338e66))) (q (q (w 0x20f61198b5e9077 0x12da335c26b0cd5 0xd1416988a5064e 0x60c4ec81fd04b6) (w 0xd22169c26f099e 0xc6a423c293052a 0x1c5c396484d854a 0xbc3f8471782b6)) (q (w 0xa4227472d8062 0x166c14b87fe889f 0x1e4e3c988518022 0x7bc0528a970ffd) (w 0x7fc4a341ef8016 0x204243cc1f1043e 0x21e44d587ed0892 0x7c400381ef044a))))))) (q (q (q (q (q (q (w 0x109424689b283df 0x89410f85590892 0x20fc55b444983e2 0x11244c9448d8ffe) (w 0x56a224c1f1043e 0x2bc40a089bb1466 0x1fb62ac81f1040a 0x1fca408c8370d35)) (q (w 0x131c2658425091a 0x140f781f11022 0x43a0f7c44f0e5a 0x1fb406a81ef033e) (w 0x3562248559106e 0x1e4c52e8a971325 0x112406a80990e5e 0x1b2206ac1f10ab2))) (q (q (w 0xfd431241ef8802 0x113e13a88f28893 0x13e2246c4170e6d 0x208439946c98a22) (w 0x1cce11886fe8e5b 0x242a39bc4cf10dd 0x132c4f147938802 0x1fce43f88488fdb)) (q (w 0x1d12408c87f1405 0x106445a4745902e 0x1c1e1498706907f 0x6e2153c2a70d15) (w 0x2ac11a41b98986 0x37e43f80de8157 0x1db211ac4cb0de5 0x148c05e43c7878e)))) (q (q (q (w 0xa8e15182a6817b 0x2aa153c4bd11d9 0x8cc49a40a38146 0xf1e2ab83c68157) (w 0x13f2000c0fb0001 0x9bc12d87c507ce 0x18438880e887cf 0x22344c387748d17)) (q (w 0x15bc2c181c68de7 0x160e41b86248adf 0x4440868049024d 0x43607d8a3a8093) (w 0x18923b6c04f0221 0x32c45f47758246 0x291424481b89093 0x21be38884e48373))) (q (q (w 0x180243fc0730d95 0xd4345488195ce 0x208413884a1024e 0x1892345c0b5003a) (w 0x153c443c27d04f2 0x7442285f6914b 0x2a3441087bb0c36 0x22d64668a048f77)) (q (w 0x22d4131826b1101 0x106430485d50c1a 0x20c23ddc7bb082a 0x1eec418c01d11be) (w 0x39c1d680ee8f77 0xe941d980ec875b 0xeb410381fb09fa 0x2b606580ac874b))))) (q (q (q (q (w 0x18921d6c23d0ebd 0x14644fe48818f76 0x231e02481209187 0x7ac0fd81f903da) (w 0x234e20a88211102 0x80c03089a90749 0x18fc27e81270a36 0x2a4c05a85e111a6)) (q (w 0x208444087bb0c06 0x146e0ff88c6874b 0xecc1bc82bd0d16 0x180c05a8a93074a) (w 0x10543dd88810bc2 0x102c0de42bd9042 0xfdc4c583fa837b 0xece188829c874b))) (q (q (w 0x8c4399872b0021 0x19ee062867a8817 0x14ba1c8c3910cdd 0xd02297c51510ce) (w 0x274c33d466f804e 0x19ee1cf839d1342 0x1a2e35187390d35 0x1304160871d0f69)) (q (w 0x1cae26088988e3b 0x24a23dac4c71129 0xe4623384bf0722 0x3a23ddc2b3149d) (w 0x188a410c0ed0402 0x1eb4351486794ea 0xe6c1ef48818d4e 0x1b5a1cdc07305ee)))) (q (q (q (w 0x1b7436c86d10f76 0xd1c029883e8da3 0x271a387c70f0e36 0x275241fc007057a) (w 0x1b4394423b8476 0x2fc543406d82ea 0xc7c191847c817f 0x5ac0b1843c863f)) (q (w 0xc8e21389aa82d7 0x156228bc4070a2d 0x5dc3934895857a 0x32c067874e9133) (w 0x23664d8833a91a7 0x892471c4c5135d 0x23b6014802703ce 0x5fa477c0790bc1))) (q (q (w 0x3e441280fb0afa 0x1ca44ce81310326 0x314477803b02ff 0x11d403388ed0ce6) (w 0x1a7c00986430d2e 0xac47186a30d3a 0x1fc4341457d8052 0x5fc098867301f6)) (q (w 0x28220bfc6430d2e 0x5fa412c57d057a 0x11d4033869f0252 0x209401d80270026) (w 0xa401588e30d46 0x22f41aa869f07b6 0x22f20bfc57d057a 0x21822bec41506ea)))))) (q (q (q (q (q (w 0x236417783f106aa 0x7434d86a30d3a 0x180c2f0807b00f2 0xac471817f0afa) (w 0xba21f8c0670052 0xbbc1fd81130462 0x100c34d869911b2 0x44c41a86728227)) (q (w 0x741f8886106aa 0x1ec03c869b113e 0x1a742f086250c06 0x238c351817f0afa) (w 0x19c01380290056 0x44e027822a8057 0x19f434d806711b1 0xac08983fb05de))) (q (q (w 0x8ae430869a82ff 0x1d3c11580770bc1 0xac0bf835506f6 0x5fe31284370732) (w 0x73405c878d13e1 0xfe448789a50d16 0xe6434c88d905de 0xdec05784370d36)) (q (w 0x180c00e80750e9e 0x105c31281130bc2 0xac033817f0aae 0x75c0628ab882ff) (w 0x19f42808673135a 0x1d3c1bd83230e0a 0x1a8c26284270f56 0x5fe015839902fe)))) (q (q (q (w 0x1f2c02988d30c05 0x5fe0bf869d0ffa 0xac0bf81130c49 0x1a9417b88d88057) (w 0x65457241138d3e 0x2b34128820f042a 0x2d420bfc1db01f6 0x9ac458419584d6)) (q (w 0x14442bb82e6841f 0xb9e11b8a9c8457 0x180a139c03504e5 0x1a640a4803b0816) (w 0x15de2ac83f1906e 0x286c26987a30681 0x1aa420f8031027a 0x1ec41b86a50d4e))) (q (q (w 0x22dc20285f88afb 0x2e4066877f03de 0x140c28282230d5a 0x1a8c3d68713044e) (w 0x131c26086a70996 0x20aa345c8370d52 0x1a2c355869d85ce 0x132c26086a30afa)) (q (w 0x20dc3a78577098e 0xbbc26b84808aef 0x1a9c09e87d3034a 0x1a0c35281770982) (w 0x135e19984c7021e 0x152c35585030e25 0x1014312457d900e 0x1ab42be83250636))))) (q (q (q (q (w 0xbbc24084990936 0x1892240c8370d4a 0xf4c34f80f102f6 0xbc11281d70572) (w 0x1a8c240834114ca 0x5dc26086a70996 0x131c08786830d4a 0x135c41b833301aa)) (q (w 0xccc1f880d500f6 0x25ec440410f906e 0x11d430182370d56 0xc411182270f22) (w 0x43c1f88347005e 0x15dc41b874f00f6 0xec07883d28903 0x109418d88970ff2))) (q (q (w 0x1a0c15484810d4a 0x212c3c8833301aa 0xbc018822503ae 0x15dc08783f1068e) (w 0x120641b874f00f6 0x225c34f82b90075 0xaac18283030d4a 0xc401782250902)) (q (w 0x43c4258347058a 0xccc1f8857701aa 0x20dc3a7807b0d32 0x43e41b85e08063) (w 0x105c51f40318062 0xe240744225898e 0x1c00280308573 0xc16267888e858b)))) (q (q (q (w 0x1b543738a490da5 0x1c5a1f8c435085e 0x54434e4481803a 0x120617381570902) (w 0x120426089e7043d 0x33411b82e702ae 0x8c459941579056 0x43c01a862505cf)) (q (w 0xae2087c0cd106e 0x43c41542b9871e 0x2a40528878821f 0x7c60f887ff156e) (w 0x120626383130f91 0xc1c02f870900b5 0x28aa02dc0770e42 0x33450c405f82aa))) (q (q (w 0x149c26982f289af 0x2b8a269c63b0a0a 0x15de0bb87350e4e 0x15d454787290845) (w 0x7040e185610276 0x15d60bb86eb0aee 0x125227fc37909fd 0x79c55b4495899a)) (q (w 0x4d409c847e8aef 0x1a2e13688cc8afb 0x294a1b3c38706cd 0x130c1e8469d880a) (w 0x1b4e0fb875a8d53 0x2f2333c4cf0ccd 0x1562373c15102a6 0x13c2c741b5836a)))))))) (q (q (q (q (q (q (q (w 0x25d41db80d88b1f 0x75426d82310ef6 0x6dc3ad88370926 0x1d42668a6b02a6) (w 0x20dc3a7877d00a6 0xede064860281b3 0x3663ad883701b2 0x3640c283b70e9d)) (q (w 0x180a06cc8370eb6 0x20dc3ad80d9019a 0x20dc32b81e501b3 0x124e08e862483cb) (w 0x6143be858f008e 0x245c00881f903f6 0x3640a9869903ca 0x20dc32b860309ae))) (q (q (w 0x265a0f2c9ed01b3 0x25ac441458f906e 0x824291873d0b1e 0x10b424a82ad086e) (w 0x20dc32b815301b2 0x5f4515458f8172 0x7940dd89170b1e 0x36421684cd02a6)) (q (w 0x78e0f188370cae 0x79653582310c05 0x78e41b865703c6 0x1782118c837076d) (w 0x1d9c118874f00ea 0x78c3be80d9085a 0x258206cc8370cae 0x20dc32b80d90da6)))) (q (q (q (w 0x195c0f381e481b3 0x12aa0f1c0d9106e 0x6940cd816909aa 0x107c24183211436) (w 0x66e282853e82d3 0x1c3a0f2c4c30075 0xe12118c4cb0596 0x5dc56a43b79322)) (q (w 0x76c0ec85748957 0x229c27844d58956 0x273a278c1db04a2 0x14fe277841d159e) (w 0x9ec41682030a9d 0x1c343014575880a 0x13f22c7c60304ee 0x14fa32bc3750fd6))) (q (q (w 0x165c133824103b6 0x14f4309819d0ae2 0x183c2fd88c10f4a 0x141430188370bfe) (w 0x89c114827f0392 0x233430a861b1006 0x15d41c288370bfe 0x163c30c86570c06)) (q (w 0x9dc3018ad70c06 0x99e2fc85d50c06 0x70c0c9817515c9 0x204c308899d0e52) (w 0x18142fd81310172 0x131c503453f8c1e 0x75c0ed8345070a 0x1f3c3088147042a))))) (q (q (q (q (w 0xbbc29f8067025a 0x17fc1ed835507ba 0x183407d8603106e 0x14fe1a7860904ce) (w 0x180c29f844b0c29 0x163e57383848897 0x98c13d8acd0c36 0x99c30680fb077a)) (q (w 0x180c41b85ff0bf2 0x250a225c44b0bfa 0x4540d387e5006e 0x23fc0b680ff0b62) (w 0x26cc0df87990f8a 0xa1438685fd13b2 0x17541de88cd0506 0x1f4201bc6070bf2))) (q (q (w 0x276a08ac299052a 0x2b5a2cbc9e10396 0x1eb436e45fd84de 0x15641f186d70db6) (w 0xf9c0788385041a 0x1e643e289d9090a 0x80c47389b303ee 0x2af414182270dee)) (q (w 0xf8e2fe859704de 0xa140df81a50075 0x1bdc0b683e31532 0x1e742cb818d0912) (w 0x239c4d9879900aa 0x9bc14185fd0406 0xf9e49685f887c7 0xe12242c9930709)))) (q (q (q (w 0xb8c43545018a02 0x13ac280459788e2 0x1ada2fec355083a 0x146410c4607963a) (w 0x195e3a083848433 0x8b2144c2890ba9 0x13ec1c245918b22 0x1ade465838489f7)) (q (w 0x1b4e47b80ff0c75 0x1862375c2710c75 0x171c016802301ce 0x7dc0fd863b11fa) (w 0x133c3758259037a 0x1aaa011c6d30d7e 0x1bea0dec1cd0fce 0x17d436681bd069e))) (q (q (w 0x7ee41f8384837b 0x6f60de807d0be9 0x96600e807d0835 0x8520aec27302b9) (w 0x14f2139c1370266 0x1d441444a5894a 0x76c0d182148d7f 0x109c29741a384a2)) (q (w 0x1b4e03986b08a5f 0xe121bac3750709 0x7ac1c241e783ce 0x7b60f6838483d7) (w 0xe1228ac5150709 0x13e41c245198a32 0x13f627e838489f3 0xe12213c4270709)))))) (q (q (q (q (q (w 0x139c21641f583ea 0xe0e2738382885b 0xe12288c5110709 0xdbc1c2436b86d6) (w 0xdce1b9838486df 0xe121c0c4e70701 0xde41c2437b86f6 0x144e289838486f3)) (q (w 0xe120f9c1f30709 0x139c21546eb8f96 0x1bde42d83848857 0xe12384c8070709) (w 0x21c41c2470d8fe2 0x1cf627388c48e43 0x241a3a0c8890709 0x1ae41c2476789ce))) (q (q (w 0x1dee49e83848d73 0x12721c9c3930709 0x139c0a1449d89ce 0x1df64aa83848287) (w 0xe123bfc8d70709 0x217c1c2479d922a 0x1dce3b983848f47 0xe122f9c4e70be5)) (q (w 0x1cbc1c247ab9032 0x1f1654983848e5f 0xe123e4c94b0709 0x2b2c1c247cb92ba) (w 0x1f4655b83848f9f 0xe1239dc73b0709 0xb741c2428b8516 0x1196273846485bb)))) (q (q (q (w 0x1d1237cc4e70df1 0x139c49b474589ce 0x1c1638283848fa7 0x21b23f2c4e711b5) (w 0x7c1c247eb89ce 0x12862508384803f 0xe1204cc0990709 0x139c02c47f196a2)) (q (w 0xdf6273837c80b3 0xe123fccaff0709 0x5041c246c98d92 0x1dde3bb83848283) (w 0xe1234ac6950709 0x3541c2463f8c7e 0x1ff641e838481ab 0x104a396c72d0709))) (q (q (w 0x21441c2441389ce 0x7be27381ee8fff 0xe921c6c4e70719 0x230c1c243a589ce) (w 0xaf615e8384900f 0xe1240cc8950709 0x8ac1c245178a2e 0x6560ca83848457)) (q (w 0xe12107c20f0709 0x15dc1c244ff89fe 0xc8e19183848aef 0xfc2015c02b0709) (w 0x7c41c243f189ce 0x6d60da838483e3 0xe1206cc4e701b1 0x8641c244e78cda))))) (q (q (q (q (w 0x19b65a683848433 0xe12412c83b0709 0x14bc1c2482990ba 0x1a0c0b286a4870b) (w 0xd345a5452f8d3e 0x20f620f847e9077 0x27604e81110245 0x19c2088c4591435)) (q (w 0x48e347868d025e 0x11e2338c1db07a5 0x89c4014479854a 0x212e072808c907f) (w 0x19cc428c27b013d 0x19ca42dc5ff0c42 0x13f2310c62111be 0x109c396485d83ae))) (q (q (w 0x21ae31085fe90bf 0xd02413c427104d 0x1ebc22384b9064e 0x133c03e81bb1386) (w 0x76c2948692864f 0x26d42f044478422 0x22fc57a8abc8d27 0xe447384e71092)) (q (w 0x3c437484984fa 0xd740f684fc90db 0x12b42a283c106aa 0x2af4202869f1092) (w 0x3c2d8803910da 0x151620486030bc2 0x19a417082590681 0x7412c83d09093)))) (q (q (q (w 0x165c04389c287a3 0x28408e83d1068a 0x20843c78a1302ba 0x152418d8a151092) (w 0x2bc202800b095a 0x1304204803910da 0xbaa043c00f0b62 0x1efc26e898f11ce)) (q (w 0x17842d884c1010e 0x151430180af001e 0x3c11c82e8810f 0x2bc08e80a102bb) (w 0x9ec46785d500c6 0x21e0058409010e 0x2860e78b2f0555 0xf8c311849109f9))) (q (q (w 0x24c406580a50c5a 0xba6005800f000e 0x18bc17480b102b9 0x194050839507fa) (w 0x22ea032c00b001e 0x73c53b82a50966 0x28403285f88143 0x19604386250bae)) (q (w 0x175c0e788430bf1 0x472050c625010f 0x282058c063016a 0x1184050415d90a2) (w 0xf24089415d82ba 0x1ec013869b13e2 0x46402e80670e9e 0x1da456d87f70122))))))) (q (q (q (q (q (q (w 0xe4050840500ca 0x159a089c5e10c06 0x3e41ab85a5002a 0xe6c1e0834b01ea) (w 0x1a9455e869b05ee 0x180c47c83c90cd2 0x1a5c350864305b2 0xb1c0a386a2802b)) (q (w 0xbb401780db0426 0x89c47380b909b6 0x284c07780e910b6 0xec00e80b5002a) (w 0x101434f8113039a 0x1784301803900ca 0x57416482ab0142 0x284204840700ca))) (q (q (w 0x744e78678802b 0x541f188630832 0x25bc4b1402f833e 0x1192032c005001a) (w 0xa5418b82ab093a 0x196262806512ce 0x21a434484e907b1 0xa0c1138a6d088e)) (q (w 0xa5418b82ab0cb2 0x314262896705de 0x3a610082828143 0x74a077c83702b1) (w 0xa143d480e9154a 0x20dc0328abd0142 0x1c6c3044065898a 0x121c0a2828d157a)))) (q (q (q (w 0x5fc48c88750922 0x18142fd860f11ce 0xf9c30686190c02 0x67c1418863003a) (w 0x9ec41b885b007a 0x3a617089688143 0x3d63068b570c01 0xa6415582d90141)) (q (w 0x9ec0cf802f00ca 0x5441b885b080a 0x1f7a017c4070812 0x2d5c53685e9044e) (w 0x2844ac86888143 0x2af406280f5015e 0x1d9c2e586ae8143 0x166c07780e90142))) (q (q (w 0xa3430440a1883a 0x28443a8013059a 0x3ec01d802f07b6 0x16c430683bd05b2) (w 0x17542fc826704f6 0x183c30080150c06 0x10b426282990bf6 0xbe0d181308027)) (q (w 0x1024203801300c9 0x18340ed81650c26 0x101442d80370c02 0x20dc1de803b002a) (w 0x4e2fc860304f6 0x10ac24b85570a7d 0xbbc309816d0026 0x3ec43a816504a2))))) (q (q (q (q (w 0x185401b860103b6 0x216c20280150c1a 0x20dc13d83bd0076 0x1802009c5f90c06) (w 0x2af41f1860d0922 0x17e420286030026 0x3400785b88027 0x70c0d440658012)) (q (w 0x4b45628561027e 0x9a40cc81a68143 0xfa427740e9848e 0x2b640b780ef8842) (w 0x16ec2cc80e90496 0x3cc0a381450aca 0x84410a80f70256 0x282074c1db005e))) (q (q (w 0x4a4128816f02ea 0x85c31240e981d2 0x140c42e40138026 0x44e16f861681eb) (w 0x19fc047805d0021 0x11cc3034119839a 0x78a0acc557053e 0x10b455641498292)) (q (w 0x155c0db81bb0306 0x5fe2668aa082bb 0xea0ddc49b1079 0x3ec56641d38ede) (w 0x178403b874e8403 0x1c7438f87e0842f 0x1dc1a042478832 0xa7e068882a851b)))) (q (q (q (w 0xb3614f80a50061 0x20dc18882170681 0x15ac08f42df800a 0x1410b85e100ba) (w 0x47a170c8370c4a 0xb8202bc04d00ae 0xb7c4db837f071e 0x29414f82cd05bf)) (q (w 0xb361aa83a2853f 0xed405c8abd055a 0x4bc2f7429f853e 0x23da170c5dd0bda) (w 0x2e41cf42e9831a 0x1ed4175cabd06aa 0xa5c0138010862f 0xed41a0837f814a))) (q (q (w 0x14dc2fa439585d6 0x107c088845709da 0x1d4c0a385ef05c2 0x17c42f6886b028e) (w 0xa3439b803b111a 0x2e43f08395000a 0xea420c829f06aa 0xbac1ba842d076a)) (q (w 0x202c33842e1862e 0x173c2d18685083e 0x8540a38610872b 0xbb422b812303b6) (w 0xec1ca8021019e 0xdfc1a384cf05d2 0x2941aa80b910d6 0xbbc1da83a90832)))))) (q (q (q (q (q (w 0xda418182ab07de 0xc443db896b052e 0xa7c18b842d05c2 0x1c3a170c2eb06ea) (w 0xa5c26583b50752 0x57c44742e98832 0xaa418b829f005a 0x10641d483b50e7a)) (q (w 0x1892016c2e105d6 0x11c1a0415f80ae 0x18ba023c11f00ae 0x15e023886707b6) (w 0x21ac0d183db0d11 0xec02b80f10262 0xaa41aa80b9060a 0xed439e838b071e))) (q (q (w 0xbac17084190752 0x13ca02bc29f062e 0x168c342841f03b6 0xc6c33787590b9e) (w 0xaa4052835500ae 0x10641d483b50e7a 0xbac016896b05c2 0xb614f8317085a)) (q (w 0xa5c18d866f0021 0xed439e82a9014a 0xbac17084190752 0x40c0234057862e) (w 0x1dc2e283d8808f 0x15c02385d70c5e 0x1cf41c7838b005a 0xed41d4841906aa)))) (q (q (q (w 0x17da016c2eb05c2 0x17ac2ec85ef09aa 0x2492023c5df0bc6 0x26c023405780fe) (w 0x17b42f881470426 0x17842eb80570076 0xc1c026821a80af 0x15c026c077051a)) (q (w 0xea420c80b90462 0xb41b58247062e 0x35c14b82eb076a 0xa7c43580a5000a) (w 0x9b408187f080af 0x13402b85e10bae 0x29414b800501ae 0xb41b583b5053e))) (q (q (w 0x33c2ea405785d6 0xbac02b80a50ba2 0x13ec10281268137 0x35c49885b901ba) (w 0xca419288e50042 0xa7c05283410636 0xba421282e1076a 0xa5c04d831700ae)) (q (w 0x1a12010c2eb005a 0x4c40bb80f104ba 0x173c2d185b90e52 0x19c013889d042e) (w 0x29405c803b0042 0xbac02b82e9062e 0x26c333829f10d6 0x8617583b50832))))) (q (q (q (q (w 0x20ba013caf70745 0x1d642d185cf028e 0x100c1c1801e805b 0x72434940578552) (w 0x1004115409b850e 0xdec31f8120814b 0x31c1d040d78202 0xf6c1ee89d7066a)) (q (w 0x1aec48741a3869a 0x8c61d387c28457 0x91e439802106b1 0x97634b88df0c09) (w 0xa7e48781010241 0x4a12ec25d0c4d 0x109c3794013880a 0x1f2c41342a9898e))) (q (q (w 0xe4c35c42e1884e 0xbae262896285d3 0x1fc2176c2711545 0xaf420d430584e2) (w 0xc5e138872e860f 0xaaa18dc36d0b55 0xaf4174432986e6 0xb2c41a8abc85d3)) (q (w 0x34c17d42cb855a 0xcd6262881885f7 0x192a1acc5c507b9 0xda60998139169e) (w 0x22b4008837b0ded 0x10dc213805f02b2 0x724353436d8aae 0x18dc46f861486ff)))) (q (q (q (w 0xf9443b43958d4e 0xea603387a08737 0x9fa1dac2630495 0x24320dbc1b70ada) (w 0x2c007800701fe 0xf0643f8130877b 0xf9606481f30ec5 0xa1f4c25d0f3d)) (q (w 0x9742b2400384ba 0xff612e856687df 0x1692200c25d0b3d 0x9742ad442184ba) (w 0x118612e855e888f 0x206a259c25d0f05 0x97412244db84ba 0x137612e8970848b))) (q (q (w 0x2a3a01fc25d007d 0x97456244e984ba 0x14fe12e879a8a6f 0xb5a2a2c25d1561) (w 0x97426a42d784ba 0x12ae12e84aa89ab 0x3a2050c25d0141 0x3d410840e984ba)) (q (w 0xaf434a40f58a52 0xaf653e89ee84bb 0x17a0dcc1b90849 0x155c1e8405f899a) (w 0x20dc082862487a3 0x174172808c8a53 0x189416f82170766 0x20dc00580050bc2))))))))) (q (q (q (q (q (q (q (q (w 0xc4420b83fb0dd6 0x130451c42df8a52 0x2c20b83a48a53 0x844b945498622) (w 0xc44002841707f6 0x105c03f87cc8ab7 0x4142ad407f8622 0x4142a482de8ab7)) (q (w 0x1fc2ad871b0b06 0x17c216fc3110b06 0xec1a08707008e 0x2c1d2838b00fe) (w 0xfdc1fd8a1d0bba 0xc4443b84c1082e 0x107c2f7404785be 0x17cc2fa438b8bda))) (q (q (w 0x1c941d383408a93 0x842608549078e 0x21dc265800b074a 0x1d94188841707f6) (w 0xe2c27684f303ae 0xd542f08a1d008e 0x105c1fd88770996 0x31401340478622)) (q (w 0x11c1ba8abd0bba 0x105c1fd82df06aa 0x23a431d40278622 0x18dc31a82310e4a) (w 0x1d74265828d0c7a 0xc44002839b121e 0x2874013848d0bce 0xc4420b83f7001a)))) (q (q (q (w 0xa3416083a4808f 0xc440058417008e 0xd541ce4047804e 0x1bac1fd82ad157a) (w 0x105c0138047051a 0x8e407640278622 0xb7c06d82170baa 0x1de400582e50f86)) (q (w 0x11e0138077000a 0x1fa2118c4170765 0x1420b82170fc2 0x1dc03f83110016) (w 0x8c2023c047004e 0x11c26585d70a12 0x9c03b8311082e 0x62c0df8842808f))) (q (q (w 0x25942c2842b159e 0x2c00282170baa 0x1dc033807f0076 0x11c375802700a2) (w 0x2872013c2df0622 0x14a2023c027009e 0x20ba118c027009e 0x51c1fe845b0576)) (q (w 0x1a4434686410246 0xa342eb41238ce2 0x1bdc1aa83a3055a 0xc443be8abd018a) (w 0x11c4358425020a 0x188a146c2df004e 0x21ac55e80c5005e 0xb7c03f803b01e2))))) (q (q (q (q (w 0x9c085828d020a 0xb060ee82148577 0x1a3c03781470246 0xe2e01781310d1a) (w 0x193437181c10141 0x30409681230316 0xaec1cc838b0176 0x8c44358637051a)) (q (w 0xb7c01e8333008e 0x414078807f0076 0x13c4c480270216 0x9e20b8311004e) (w 0x9c20b88a11319 0x11e0628738807b 0x18f430d88df0d59 0x1fe22e8984809f))) (q (q (w 0x1c84119885510f9 0x1e435440c18ef6 0x92c021824c8217 0x61435f81d48087) (w 0x9942c585428247 0x8c622385608317 0x8ce30181c90ba9 0xdfa146c7e70c05)) (q (w 0x1e432742bb839a 0x19fc02e874e80f3 0x1e43128603011e 0x60c17542df8bc2) (w 0xc4624d86fc85d7 0x1d2a1bfc7c50021 0x2af43b5841501f6 0x94410a80b9018a)))) (q (q (q (w 0x4f434281db02da 0x1334008829308aa 0x13144b3438b8b36 0x166c1c581918322) (w 0x6421c5c011052a 0x166c1c58675092a 0xdfc00882950526 0xe2e41b874e8323)) (q (w 0x89c34c826b0ee1 0x4f41a78a830d7a 0x258c22a87470f0a 0x166c2ac8415082e) (w 0x1d640c880110526 0x19ac0ac439b8716 0xe7621b82c91082 0x8521d3c1eb0a01))) (q (q (w 0x1d1c275876b0172 0xe9c33086290906 0xe74423878505ee 0x173c09e81b3035a) (w 0x5b4175896308aa 0x4414982970b36 0x1d2c1c587590322 0x13340c641b38736)) (q (w 0x1d1a0d9c1b3098a 0x85405c876b018a 0x16da175c557028e 0x130c2e787850622) (w 0xbac01d8115099e 0xc462ab87c10e96 0x154400f83e30d31 0x4544ba84cf096e)))))) (q (q (q (q (q (w 0x155c3e082530542 0x75c12b83110d82 0x168c3ff87590a02 0x166c14b816d0366) (w 0xbac01d43118022 0x14043ac81d70622 0x4414b859b0ffe 0x1b4a175c1b30b46)) (q (w 0xe6e2ab83119072 0xe6c2e781691079 0x51c39485a10a76 0x1ac20b4c5a30076) (w 0x120c35e83390982 0x173c016841f0376 0x5a43a683110b46 0x155c0b682090e52))) (q (q (w 0xbac01d81b30b46 0xe2c33a402d8022 0x53a016c011005a 0xb40a7c4cf0986) (w 0xb40a78188805b 0x1ca4369803a805b 0x1fbc1a4414f8076 0x1d640a7872900ce)) (q (w 0x6cc2d1829302da 0x4414a802d0076 0x53c41b82c8829f 0x1f42f2414f8022) (w 0xd04008814f0d62 0x4435882950526 0x140424c883c82d3 0xfe412a8257160a)))) (q (q (q (w 0xa5414b816d0eaa 0x1af43a1818e8313 0xb414a859b069e 0x1a6212bc01102d2) (w 0x138424c8543091e 0xd3c35e85e5039a 0x53c0b482570e9a 0x179212bc011005a)) (q (w 0xd3c35e84e1039a 0xa4e08a82a10972 0xa4c0c4840500c9 0x95c08a85cf0b36) (w 0x5a4008802d029e 0xcea016c1b30b46 0x23343a740658566 0x14042f286bd04a6))) (q (q (w 0x166c241841f069e 0x168c17b816d052e 0x4542e781690366 0xb43a5814f0022) (w 0x94441b8674822b 0x1a141bf80fb0e9e 0xb43a5816d022a 0x3ec34141158022)) (q (w 0x12bc155414f8d3e 0x7a4022825a82d3 0x22a0c4c00702f2 0x1c440198061035a) (w 0x39c41089b30756 0xb2405a80cf006a 0x5e403c86250e9e 0xce0c4801d0d26))))) (q (q (q (q (w 0xcc47e81790c49 0x72415f4033803a 0xd44104079850a 0x7344cf408b819e) (w 0x1e42f084190d36 0xe5c15540e7803a 0x1c4407589f10406 0x231c09080610152)) (q (w 0x17840198415013a 0x234c34c8625016a 0x13a019c01d00f2 0x8f42d886ab1006) (w 0x178407589f1044e 0x1a644698625016a 0x1e420a8419060e 0x267a0bcc033003a))) (q (q (w 0x1a6401981790f1a 0x7403c869b0aae 0xb7a019c0e70832 0x1e407380330016) (w 0x73416f4033803a 0x13c3d286aa80f3 0x81413e81ff0ebe 0xcc418862504c6)) (q (w 0xce20a8419060e 0x98c13682010c01 0x18342fc88b501cf 0xc1c41b886b0baa) (w 0x10643048603082a 0x22cc10840338066 0x2820bcc1db159a 0x21ac017825102ea)))) (q (q (q (w 0x99456640a1906e 0x20dc43580e90142 0x3a642285d48143 0xf6a0c4c0fb0141) (w 0x15cc0958713070e 0x1fc1a783510032 0x51c22c843f133a 0x91c23c836480ff)) (q (w 0x18444e788370552 0x1834307839900fe 0x9fc0e4803b037e 0x186413b82890c2a) (w 0xf9c133883710d6 0x112a03fc5f90baa 0x13f20d6c6010066 0x17520d9c20303ee))) (q (q (w 0xd5418e41ad835a 0x1fc0d681b30f32 0x165203fc2670c1a 0x1e941798229094e) (w 0x183c416861b1006 0x39c14486150bf6 0x62441b886b0bf2 0xa240e486150076)) (q (w 0x17542fd860f04fe 0x20dc43585f901ce 0xec0e4828c8313 0x17542fd860f0142) (w 0x99c30680fb00fe 0x28446686148143 0x21ac2fc80e70baa 0x99c306807f106e))))))) (q (q (q (q (q (q (w 0x200c01b861a8143 0x62411380a10c02 0xf9c30c807f01ce 0x183441b886b0bf2) (w 0x5d429f403784ce 0x1fe126824f02de 0x28631e84d30c6d 0x20ca073c5370261)) (q (w 0x237c01b40cf819e 0x6b619780368313 0x13f41ba858f0c5d 0x98c31e86230142) (w 0x9e410281f90ebe 0x6240d680370472 0x275401b82390506 0x39a0c4c0370472))) (q (q (w 0x4fc0a285610a8a 0x69c0d4817502de 0xdc0c482be81cf 0x5d6185817a806f) (w 0x17820c4c0370c05 0x22e01b81890116 0x2d406781ff024d 0x1894004871100c2)) (q (w 0x15c01b808b0bc2 0x1ec0038033117a 0x1c440308035011a 0xdc2f086250012) (w 0x15e01b86030116 0xcc1bb810107e5 0x22c4f4874e8117 0xdc31280570066)))) (q (q (q (w 0x11a416389cc8117 0x267439a86a30d4a 0xec03381bf0362 0x17403c808d0126) (w 0xe431280570e9e 0x82401b85e10c06 0xdc34d8683133e 0x21ac06882e680f3)) (q (w 0xb24487803900f2 0x22c01385e10c06 0xdc31280570e9e 0x243c38889f080f3) (w 0x3c049c0cb015e 0x180c045840300f2 0x1e601b85e10c4a 0x8ba027c449009d))) (q (q (w 0x2cc410d408b816a 0x180c02e80530616 0xa5401b85e10c4a 0x24e2018092819f) (w 0x2b404981f90241 0x33c3a780af06ee 0x1784312860300ae 0x1e42268295006e)) (q (w 0x1e602b80370c4a 0x8ba049cb290351 0xdac1dc40ad816e 0xdc2f040cf8066) (w 0x6b603e803a8353 0x1a9a051c0a30fc5 0x89c23889c30f5a 0x2bc27280eb0112))))) (q (q (q (q (w 0x189402b82170196 0xdc35186ab0352 0x25e41bc83ba8113 0x3ac4358227028e) (w 0xcc06580af0146 0x1f8a051c03b00ae 0x226431080d108f6 0x25404786a5037e)) (q (w 0x224051874f00ba 0x15c0198a2f0076 0x1a7c34186250352 0x22601b86a300f2) (w 0xe4592886d0e9d 0xdc3128089054a 0x88a044c1a900ae 0x444310813d01a2))) (q (q (w 0x89c28184f9025e 0x1a9c22c87ad0e26 0x130435284250076 0xdc35184c7099e) (w 0x15c01980bc8147 0x2652088c0370d56 0x1ca4220816d083a 0x1c8c4a78067055a)) (q (w 0x2d643d0412f828e 0x51c09786a51132 0xcc01d811110d6 0xaac03086a30d06) (w 0x6a41d883c9078a 0xdc35580a30c4a 0x22bc35341118112 0x9f410284ff0d5a)))) (q (q (q (w 0x1d5c21281cd013a 0x44403e870b011e 0xcc051805b0e9e 0x1aac351807900ae) (w 0xf241e282ab00c2 0x22431281a90762 0x1a0c34f82f1006e 0xdc3018079006e)) (q (w 0x141438986a28113 0x1f52051c0370d56 0x28c35384bd0c72 0x1ab417984990856) (w 0xdc03c86ab0112 0x13bc12185408147 0x1414352841f0442 0x1ab405180370d56))) (q (q (w 0x1a7c044869b0d46 0x28e01b868300f2 0x1a9c01b8089132d 0x12643dc4111806e) (w 0x1a9420f82f708fa 0x10ac00a890b054e 0x44434d86a30d3e 0x22403c80370146)) (q (w 0x44606581fa8147 0xc3419884af133d 0x4bc08686a4825f 0x178402e83b10e22) (w 0xb94410410d806e 0xd5408683bf05aa 0x1a0c00f803312a6 0x1d3c34d80790d3e)))))) (q (q (q (q (q (w 0x15c04481890222 0x43601b80a30c4a 0xd541ef83370261 0x1fca097c0370d3e) (w 0x23401c812f01c6 0x2d408f80f10eda 0x1d3c02e810d0172 0x15c01985e10d36)) (q (w 0x1e400f80370c4a 0x2240c480a30222 0x180c1e5866c8113 0x8f407540a3806e) (w 0x38e1e580cb015e 0x16c2c385210759 0x1304071874f012a 0xcc24e85b10e4a))) (q (q (w 0xec42f0862500ae 0x28c01b86030796 0x89c536886a81c7 0x1f9429c80b901a2) (w 0xe439e886d1136 0x38c06f82a3054a 0x189402b80330146 0xdc30183cb0bc2)) (q (w 0x104c408873e8147 0x3444358a6d044e 0x15c01987e50172 0x27c41be40df8796) (w 0x32c057878912a6 0x189402b803301be 0xdc30183cb0bc2 0xaac0548b2681bf)))) (q (q (q (w 0x32c05787890776 0xab429840e38066 0xcc1dd83bf071a 0x1d7c10288c6821b) (w 0x107c08680e101ba 0x1d3c04a8b250d4a 0xcc06f849d01c6 0xec42f0862500ae)) (q (w 0x28c30183cb0d46 0x1e404480370d06 0xdc30183cb0cda 0x7fc08e40898112) (w 0xcc1dd80eb0152 0x1e32051c0af0196 0x13341a786a7039a 0x37601b871b0d36))) (q (q (w 0x23ac29380e70d01 0x6fc219819d0c86 0x23c40182f30f4a 0x141406e803b0106) (w 0x7c05183cb0d56 0x1ab403083250e36 0xdc2d882ab0d06 0x2c007807900ae)) (q (w 0x28e01980890f12 0xcb206ec3c913e1 0x1a6c34f80f10646 0x20c59186ac81bf) (w 0x2b34435875b05e6 0xdc13180570932 0xcc417783dc81cf 0x1a7c35580df01ce))))) (q (q (q (q (w 0x3c4053861f0d06 0x38c08f81270796 0x37415580a300c2 0x2c0078079006e) (w 0xcc04487890196 0x189401b85e1015e 0x29ec09840a3806e 0x20ec1ed807106aa)) (q (w 0xdc35086430066 0x1e434f801f029e 0x22412380370d36 0x2dc28d80ea80e3) (w 0xcc06883bb0706 0xdc051862500f2 0x98c56640a780e2 0x2d408f88c701e2))) (q (q (w 0x28c3a7805d0d06 0xdc2f0862500ae 0x29c435807900e2 0x33e1d780ce814f) (w 0x12d43de81cd0075 0xaac19880d18932 0x8140ff80eb019e 0xe4352827d05ee)) (q (w 0x154046808f0e76 0x47c0af88c70eda 0x1a0c01983990bb6 0x91c34d80790d3e) (w 0x28c3a7805d0112 0xdc2f0862500ae 0x189405a80a700e2 0x1db44254055806e)))) (q (q (q (w 0x17843128775024e 0xd3c1a682d680e3 0xf6c17b843306b6 0x47407883dd05e6) (w 0x234438d869b01ca 0xf242d886ad0a0a 0xf2c35586250762 0x6c04940a7806e)) (q (w 0x190c0a786651076 0x1d401d82f30866 0x7c053808d00ce 0x16c438d86ad0d36) (w 0xf24044807111a2 0x1aac1d880790d3e 0x28c3a7805d0796 0x1542f0862500ae))) (q (q (w 0x16c44fa401b806e 0x189404583b10c4a 0x6fc39a40718bc2 0x7c39d83c30d4a) (w 0x1d43b6803b00e2 0x19c10b805300a2 0xaac03c86830112 0x1aac1d883c50792)) (q (w 0x15c051874f0796 0xdc02a85e10c4a 0x342028c01b04c6 0x57c352833105ee) (w 0x17434f801f066a 0xdc34d85e10c4a 0x1740af8330803f 0x1c2029c5e10c4a)))))))) (q (q (q (q (q (q (w 0x7c17a8053022e 0x23c072827d0d5a 0x98c028897d011a 0xaac355805d0036) (w 0x178434183b10e9e 0xf141e483cb0c4a 0xdc01980a300aa 0x180c044807900ae)) (q (w 0x9c408e401b806e 0x6c081801f816a 0x14601b86250c06 0x1443a780ff003d) (w 0x1894301801b00ae 0x7a418d401f806e 0x32c05789f10556 0x1843a7871101fe))) (q (q (w 0x17841d8801f00ba 0x15c01b86030c4a 0x12c4384401b8036 0x12cc20081c4803f) (w 0x149c1a9850b06a2 0x1a9201bc52b0452 0xa0c352405184ee 0x184c35280510472)) (q (w 0x6441740518c6a 0x59c1684017802e 0x53c106869e80a7 0x8540eb85fc80ab) (w 0x3d202bc1470f4e 0x287c089407196ca 0x17e203ac9d707fa 0x20fc49140798aea)))) (q (q (q (w 0x183403c85f90c36 0xcc3058a790cbe 0x1e630188370c32 0x268414183550c7d) (w 0x182c30c8071044e 0x20dc53c80790bfe 0x30203cc0330c06 0x197c40040898066)) (q (w 0x180c1f380788117 0x1ac07b813080f3 0x8a40a6857908c2 0x1ae0ed8a6d042a) (w 0x24e0aa82ed0021 0x24c0ae834f0575 0x1ac341810712be 0x20d44d082b506c2))) (q (q (w 0x190c0a48673018a 0x10dc03c801d033e 0x2af41d885e10c4a 0x24e019841b0d36) (w 0x26b420588530859 0x54c20d855709ae 0x28e0198079003a 0x1aaa053c107127d)) (q (w 0x15ec2c840938126 0x58c41a82b5029a 0x67c0ed8a6d042a 0x2af40628523086e) (w 0x2cec34140c18066 0x1a6c03c801d0182 0x21ac04980330836 0x18942f083b10146))))) (q (q (q (q (w 0x26840a486728127 0x1a7c1ae8033157a 0xcc55e8093082e 0x28e2ab865a8127) (w 0x122a060c0ff05d9 0xf443d78a550dca 0x1f420b8033039a 0x125a065c079003a)) (q (w 0x33e0078295005a 0x33c068c40b00f1 0x22b403c855709ae 0x376062859c819f) (w 0x3c14a8115092d 0x3442ab800901bf 0x7f429940d18fb2 0x106a071c237043a))) (q (q (w 0x10ac03c801d019e 0x7406880330126 0x33e049842b00f2 0x3462ab81cd13dd) (w 0x1a9c3dd80e30d55 0x178403c801d01a2 0x2af4159882f027a 0x1a9404986a30066)) (q (w 0xacc21d8457014e 0x106c312869b083e 0xcc55e80930d46 0x63a053c0cf0d4a) (w 0x1e452a81190016 0x1eb458886a70017 0x1d8c10f86ab044e 0x9640eb865f0172)))) (q (q (q (w 0x18942f083b1123e 0x29c20b869f0d46 0x1e400e80cf0d4a 0x29e0198abd0126) (w 0xacc053883510d5 0x1a8c0198abd0d36 0x268443540938126 0x34634f80cf86ba)) (q (w 0x29c55e83d70125 0x211434940938066 0x24e03c801d0126 0x872053c83100f1) (w 0x145455940e383ce 0x24c03c80e5847a 0x28c194801081cf 0x20a43ec855302fe))) (q (q (w 0xb72051c093084e 0x201c13e851910be 0x13444b40eb8126 0x11144f781d504b2) (w 0xf3417485330886 0x19b428a823d070a 0xc1c07380330aae 0x13603c801d0126)) (q (w 0x13f402485191221 0x23ec2d481230c7e 0x10942408313030a 0x15dc05a840b0042) (w 0xcc399882503ce 0x740a4809300f2 0xec40498625060e 0x2a024c0790bc2)))))) (q (q (q (q (q (w 0xdcc54540a38146 0x12ec3ec81910646 0x109c414817f0516 0x2d400e80930aae) (w 0x1c2086c0eb00f2 0x1a8446080370a4a 0x31404986a70c86 0x3ac356810d0d4a)) (q (w 0x1894183801d0146 0x178412c83b10126 0x12443586ab00f2 0x2a038c033157a) (w 0x2e03c801d0196 0x121c53284890ca5 0x146427385b10e5a 0x28e049880704fa))) (q (q (w 0x1a84065c459006d 0x1aac075c6a70c86 0xb72086c6a310d6 0x1ab4049827d0146) (w 0x124038800b021a 0x24c3128307003a 0xcc2f082590762 0xec4026400b80f2)) (q (w 0x7340dc40498016 0xf3c174853308de 0x2243368515047a 0x2c024809300f2) (w 0x29c03c801d0bc2 0x12840be87ec8017 0x2c12e82710532 0x7404983070c4a)))) (q (q (q (w 0x21341a0404980f2 0x2040aa845308e6 0x56447e84a1059e 0xb8421b855704e2) (w 0xc1c31280490126 0x2c03c801d0126 0x13604983048093 0x1f24060887d0cd9)) (q (w 0x189404980790066 0x1c62024c0490016 0x24c12e81eb04e2 0x7400580490c4a) (w 0x2792005c0a700f2 0x1cec0c8805f039a 0x20a445683eb06f6 0x1e400e8093084e))) (q (q (w 0x238403140498016 0xfb41f0836d024a 0x20a4024828b115a 0x2c00e8093084e) (w 0x42024c079016a 0x73448782bd01ae 0x155c2f084df0822 0x1f1431280b50016)) (q (w 0x26940498079003a 0x189400584170092 0x49c1f6863e803b 0x243c4e480610f0e) (w 0x19b407383cf1242 0x2d40058417003a 0x24c03c87c50c4a 0x18942028806803b))))) (q (q (q (q (w 0x1a6c02386a28093 0x2e4412404790d6 0x24c55e80790e72 0x2c20b86a30d36) (w 0x2af4023801d0066 0x7400584170066 0x1894083804c803b 0x2e053800b003a)) (q (w 0x7614883fd0b79 0x2012019cb150dd1 0x135436c404781f2 0x17e005888a809b) (w 0x25d2031c00b1411 0x218a038c03b0016 0x2c0419f40798016 0x24e274858c8113))) (q (q (w 0x2c41c40a383be 0xd1c09e83a8814f 0x201a060c00b08aa 0x73419340d7802a) (w 0xb2c454813081cf 0x436005889081f3 0x132c00d80891579 0x53c27a82ef0016)) (q (w 0x265c34f801b157a 0x2832044c05f0d4e 0x17c4d241118016 0x2c26580f88227) (w 0xe7c1af80a2822b 0x78c00083d3025a 0x6c55e84370412 0x21ac06280f88003)))) (q (q (w 0x132c34f86430002 0x2c00d8abd0d4a 0x53c341811300f2 0x18c01d40018112) (w 0x28e1b788288113 0xae207cc00b0a11 0x941734117806a 0x4f422a89ad019a)) (q (w 0x10b406c88eb0f42 0x9625f86a50d06 0x19c425580f1009d 0xd541b082b500d6) (w 0x76c06289a1106a 0x13e005801b157a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127008224313530),(1,1787947744971800582),(5,223),(9,139103053766771),(10,16980517085),(11,517972787932028935),(13,215),(14,34458297014635613919461382),(15,9335174026811630264434),(16,14161666199),(17,9150517408498885935224),(18,328071086316427906615089666258063135547507),(19,14698537099),(21,1058466321841381490),(22,986382336437338246),(23,4243016879570935824406),(24,963884131992879242),(25,2031717),(27,37783396483986938629906466),(29,1425454),(30,1058466873409659014),(31,2028392003558803868271619713679366),(33,32989308665867),(34,105565666893958),(35,2028466291749516060052333485318150),(36,139102919327858),(37,792727552393306248),(38,38884340751521551012092130160604995618),(39,298119257349097252568282867126284463824930),(40,1917034),(41,31339235852329),(42,981890284366225495),(43,31133049962387730183086102),(44,70730351788230511577882739),(45,8781650092016234799243),(47,1974503),(49,1925295),(50,463918595677175822),(54,3800385095994014294027),(56,1974318),(58,10414381245691157782516414808756947831249101209606),(60,1925351),(63,247606143921333798935885725702),(67,16174817436),(68,1925166),(69,8486484171882576404502),(73,1382630926407843855),(74,1058467972115472523),(76,846779546564911218),(77,12953518255),(78,66498963705999737037619338),(79,12953551001),(80,1135043461646614643),(81,1058472920723660914),(82,626472923665120716323863068786),(83,1925327),(85,1139547611030405303),(86,66498779098929819039178891),(88,61662153483267616862765194),(89,120958829699219),(94,1035949972367917177),(95,391845606865551379),(96,589329282504784430985237717039),(101,37783396483986388874092578),(103,100063276392535),(104,981890284097790039),(106,999901933895303246),(107,139104395436146),(108,127005874872366),(110,517961789863288870),(111,8781708649256079933574),(113,101167352037490),(114,1121528813869801586),(115,76171219020321290483785873),(116,12953444504),(117,8855301915236637663287),(119,8194969976183617383572034726232103),(122,7748177509188844838934),(124,1071983718800376009),(126,3948067134974747598862),(132,8191340768108727459987),(133,1085463728604979335),(134,1892559),(135,1499271),(136,1892527),(137,15503835328),(138,1040445317067259926),(139,7859263319044351205511),(157,1819509227992186914),(160,16376160370),(161,623994324019996184869802205299),(167,119859653853211),(171,136903090692231),(178,481935191867539503),(180,8892398125846535667906),(181,56631425966121),(186,67103463585864089290883211),(188,7120961158848318750742),(189,8191340768109532520602),(197,68723436527642),(202,106115422699634),(205,4612231017211802509372),(209,30226503189643746487844890),(214,113809185431598),(218,999901933895802994),(219,589317796159831965587602890802),(221,4612203994514123972650),(222,136351187067000),(232,8855301942176283476108),(233,14899863598),(240,1378164162030886930),(241,15503646766),(242,16175194158),(243,12282388594),(245,12550824050),(246,12013690994),(247,9335038907277064642675),(248,8338910223695779127410),(249,100617327632498),(250,7158178972145177116786),(253,8486470661086043594866),(261,12953551027),(263,106115422830706),(267,932350685781024902),(268,1139542662825123954),(272,4243233078744281899050),(274,129207314800775),(277,71032915293537445892079773),(280,30224768984006893808730118),(281,11879702680),(282,574474002033427426634769023153),(285,16711688379),(290,37481165033586879890030664),(313,3691274262),(320,1139516821147680944),(327,986391135013650589),(328,194621209395299),(333,12027736546106740891654),(334,8191340768109532520587),(335,66196068195332123476000915),(347,4427668968992063946786),(352,517944196267687955),(354,117661637206151),(356,13087801490),(357,127007486173239),(358,116004315774998),(361,5132043908045750409746585270706318),(371,824245053740466312),(381,8523382168583600005267),(383,12175256455500821782538),(384,262466865186225991416331452422),(395,842273747042017394),(396,70730351788228314701971594),(399,7181451341),(417,869297544366366874),(428,932353984047046682),(433,131956832059494),(435,12470525977662262501394),(436,126449676312611),(439,120410819158130),(442,120410953375858),(445,120410684416114),(448,963886882650996851),(456,9187564043225978699970),(457,124259378307186),(458,1966192),(459,73752592536779443454320793),(466,67103463626397585247453299),(472,1597632),(474,103907808657450),(475,1139547610694828146),(478,1139513522344140947),(480,8855364958479628582934),(489,481917599077490714),(497,139102583791803),(498,1121496922798055538),(500,32342455235198897004625926),(503,1823976541990764550),(504,119861129666661),(506,9335052420824926757018),(510,1841990940500246534),(518,9150621010532909899910),(519,1080966727188471920),(528,1837523629186318408),(529,194621209362531),(530,15705358563),(531,129208120270962),(532,9298244511517399384267),(533,15436898419),(534,15705333875),(548,9335052420824927043738),(551,1139531114798792861),(559,1135026965348057115),(560,1769933346462318598),(561,13282200732404980432968),(562,74962256293718162583183475),(571,4612208499213262872658),(578,124257230536818),(584,63228026216507),(585,864794492884123788),(594,68727262289997),(596,1058470172145868939),(597,309517352276634317415055220770),(618,309519165923802806174831992866),(620,544997684567400496),(621,1842004685469474822),(622,31133529415584817518624778),(628,1823983689890152463),(632,549711876442984031727257051178),(635,1071950180943773742),(637,134155586650226),(638,134154512908402),(640,124258908258418),(643,2176945510119796596750),(646,13724936103721805086804),(647,13724936103172116332594),(648,139104933027954),(649,136905641074802),(651,1139527816330846322),(655,1139547611030438067),(662,1139540462862303411),(663,8634058116780435849263),(671,247605841542286926641138581510),(674,1751932692922064902),(675,8486430120994962530346),(678,1022435325195247754),(686,6899775906637048275042),(688,1747451633954258978),(689,282280554242609088729612304402),(692,123617129618052973334986786),(695,4132521059414664609826),(696,1805998429110075426),(702,7248633891),(703,136905372786883),(705,1499292),(708,1382660064137248802),(711,563012631691493435),(717,124804368777350),(728,1139532215182966941),(729,136355549659256),(732,85771705991302),(737,8671005664617938149581),(739,1116972981198831736),(745,3357699279667998572614),(802,7181254691),(810,1040453573606424718),(811,1139547609016713330),(812,1121523315976560841),(814,15503941839),(815,63228026216470),(816,517972787127312463),(817,122105677195625108930363426),(818,43433863626774),(819,999912930018713745),(822,136903694426226),(824,4243233054552609906714),(827,5111707026056210783484770608193652),(829,1035941176207401042),(830,1058466323049865370),(835,16712007869),(837,1085473625619013777),(841,144),(846,9335052420824390131869),(857,589329282357264529294383136910),(859,1121530462802215026),(868,1139547610090717298),(872,5030617007165278195198435779100751),(883,999899734335611001),(891,15168323698),(892,623996742056138889702935494706),(895,101167351931027),(897,136353267253361),(898,1017933924591100018),(902,842273746773524594),(905,66528239034471),(906,1035947773545725979),(907,8781686129059725426855),(915,463901001410535466),(916,463901001343385614),(917,1085489569879670859),(920,1117019166324744326),(921,12282175635),(922,481917598943272974),(924,56630687948822),(928,124259109585010),(930,589330491430671611160876916851),(932,2176963522319282823190),(935,105562915291270),(936,1139531116141191322),(942,1139532216458084546),(944,139104328958137),(953,1139547610090455154),(955,1139547610493419634),(956,1035945575462789254),(958,124259512541298),(959,76171182131349938308202610),(960,544997684231585830),(965,1080983769819512859),(968,1040453573605965959),(969,139104395944141),(970,1071974922706862215),(971,8486484158686758821927),(972,12550873242),(974,136904365793394),(976,481917598876090382),(977,581901641937062285611019812978),(979,3800470679781707800623),(980,1071985919098314891),(981,1099002566443196530),(984,986394433817034909),(985,139104396075228),(987,116009685147786),(989,36574249303445074409611343),(994,1597554),(995,68727060914236),(997,139103389048946),(999,1139547609687883890),(1000,8338910223695174844530),(1001,8634112159971199729702),(1003,16175055055),(1005,914299451417124906),(1006,1053968769527734371),(1013,67103463626397587461988467),(1018,986394433816969373),(1020,76473745587107379573063794),(1021,129207314800838),(1022,1121528813870047346),(1023,6899906522572792053874),(1028,981902379396784150),(1030,563012083009732682),(1031,1040455772629557383),(1033,1040449725517127830),(1034,7158178974346951868550),(1035,9335124487216131956941),(1038,16175161566),(1039,990897483688345739),(1041,1071970524055822351),(1042,100615582826610),(1044,129208120131698),(1047,517972787932479526),(1050,5839044663),(1051,1581239),(1054,517973337956999210),(1056,16174817455),(1063,1139516821147631786),(1067,1121530461929537689),(1068,74962256325246109491986630),(1072,56630687973455),(1074,102816686727334),(1075,119859250954267),(1076,47832514355250),(1077,1490998),(1085,136905372827879),(1090,8633918497494601515146),(1091,2072765),(1097,16980345011),(1100,3948067134974747607087),(1103,1035945575865385031),(1104,8670969634721743102099),(1105,9335174029561080512725),(1106,16980541660),(1109,106115489988665),(1110,1058470171944280203),(1111,563016481593237607),(1115,9335151511563212128460),(1116,626472924366164548418442690754),(1119,6789108968389319221384),(1120,68727262290027),(1124,8191286724913870004366),(1130,71032730812578761746538634),(1134,130305953980587),(1135,12953297049),(1136,1085496717980950733),(1140,563016481593237611),(1141,113262582947855),(1144,1071983720075436198),(1147,12550750362),(1151,1058449279075721355),(1153,132502963200105),(1154,1053945679448522926),(1156,1135039612953878729),(1159,995415927595483293),(1161,76171182144862937690120394),(1165,8523350638987960705218),(1166,76473081472792229632860314),(1168,1121515617918664857),(1170,999912930018713742),(1173,136905372664009),(1177,1139540462862344349),(1181,128100017422374),(1184,517970588104056911),(1186,1067475172176052429),(1201,71939609680754869359984774),(1203,71939757254709658328088714),(1206,109408319979558),(1215,98409981984790),(1217,72846451619420630209118346),(1219,1071983720074961031),(1227,13825998961),(1228,113259361722383),(1229,1121523314298642585),(1230,463901001410535438),(1231,16107700303),(1232,5839142967),(1233,923334691171475592),(1234,16107815104),(1241,12550873258),(1248,131956026753114),(1249,132506722099376),(1250,224308023312483),(1252,16107815056),(1253,968374537145409671),(1260,1139544862251368636),(1273,1139531114798727325),(1275,58829979639834),(1276,8191345281055680061597),(1279,486447590205251631),(1285,589330189051624733917454647434),(1294,129207314800782),(1297,9298194954321929101383),(1299,563012083009732650),(1300,9298023766407657570346),(1320,986403781008244890),(1328,463918595677175855),(1332,999919527893614667),(1336,8486430115490425069607),(1344,130305751867434),(1345,47832514355238),(1352,106115489980561),(1364,1040453573605990535),(1374,1753174),(1382,517946946456313882),(1383,8670987648569691291822),(1384,1085495067438227601),(1385,2029367053930761338907),(1388,481918149437308975),(1399,517972787932512298),(1413,50033080877071),(1417,481918149437284378),(1419,2250768515762013560846),(1420,1121528813870317752),(1421,981902378725490711),(1429,75264524574548275565707448),(1435,1071983717994905774),(1450,9187437916593593720982),(1451,4243192539750297198647),(1454,1085496715900305582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577228 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13c43580251349 0x1a6c00d86030c4a 0x1a8434186ab0d4a 0x1e400084370c86) (w 0x9c17d8010804b 0x8d44e1404f901e 0xdc4155891d08d2 0x1e4c005810107ea)) (q (w 0x4661318b1280d7 0xb0c1d0829f0252 0x10b406c80c1055a 0x30600d8abd0996) (w 0x1ab407384ab0075 0x304435806b03b6 0x1784554874f015e 0x9c21686030c4a))) (q (q (w 0x190c34c8001004a 0x1e435286830d42 0x2bc060406b8016 0x9c01886030c4a) (w 0x1a9421684650d32 0x7bc20288b68183 0xdc29386ad0a06 0x189409e845108ae)) (q (w 0x30433982cb01ba 0x1ac3538465157a 0x190c35086830d56 0x421680250996) (w 0x1534409402580f2 0x13e0138375009e 0xea035c00b0f21 0x40431240c18222)))) (q (q (q (w 0x107424182ef14a2 0x13c018837b0e0a 0x78c0bb8113004e 0x1a0c00080250f8a) (w 0x120a018c0790d4a 0xbbc4b18177083a 0x39c19f8aa90076 0x2c26586a501ae)) (q (w 0x11240788114809f 0x26841aa80c50002 0x44c339801b157a 0x14f2000c00b0062) (w 0x36624d80370a4a 0x13c35380010d5a 0xb2c4d0835501ea 0x1a0c3508643004a))) (q (q (w 0x189408980790d4a 0x2af406286ab0bc2 0x601886730036 0x2c265807d0d65) (w 0xc60058924804b 0x11fa027c00b0ccd 0x207203ec1730946 0x2c1a340e78016)) (q (w 0x45600587d68227 0x1ce2015c02b1439 0x6c55e8065025a 0xbe40618074823b) (w 0xd7c1b489f70e72 0x1d3a03ac01b157a 0x1d408e40c3822e 0x6c55e894110c2))))) (q (q (q (q (w 0x2c087840c80eb 0x4761568358822f 0x314098883500ce 0x1d434d81170ce6) (w 0x1a8c350869f029e 0x48e00d8abd0002 0x21ac206803505cd 0x1a8c39c88350172)) (q (w 0x1a6c55e85e10c06 0x1894005801b113e 0xea094c001024b 0x3740a3812d809e) (w 0x2af42f086a30d06 0x408b86730036 0x19c07e412f855a 0x13c1a386a50076))) (q (q (w 0x3f600584c10ff6 0x1c4c1c383510489 0x3f435380eb08b2 0xab415889a1025e) (w 0x17843518683106a 0x48c00d8abd0d56 0x409481170ce6 0x3ae28e82aa8003)) (q (w 0xfda069c0d303f5 0x4140ba40fd9226 0x25142a541058016 0x13cc2818355116e) (w 0x289c328411789de 0x48e09a81390c9a 0x2712094c51310ad 0x5dc322848307fa)))) (q (q (q (w 0x4161528104825f 0x195209ac73500a1 0x132c22a89630052 0x89c04d40298016) (w 0x26c11f80e88293 0x6841da827e81d3 0x16f4077414d837e 0x3cc26d816f07de)) (q (w 0x2b3456c80430496 0x10e0a2813303b6 0x10c017812b162d 0x26c01d802f829a) (w 0x314108822701ba 0x21ac0ed801b157a 0x1802021c437106e 0x10c077c62311be))) (q (q (w 0x844113802e8087 0x2af406e81db018a 0xbe41b886b0036 0x7040a285450ac1) (w 0x69c3d0863102c2 0x2af4062812b04e6 0x1320a6c1770036 0x1e2c22f82730daa)) (q (w 0x6c55e80c501f6 0x14fc1138868809b 0x70c0e0814504fe 0x1e8436a827b037e) (w 0x3dc3c5804d026a 0x6c55e812b01f6 0x54e028883710d6 0x26820aac0fb0bd1)))))) (q (q (q (q (q (w 0xbbc1fd815986aa 0x3cc3d08145025e 0x144078812b01ee 0x576005801b157a) (w 0x48c36284d50d9d 0x574091c3c10cca 0x6c55e8051018a 0x10140a6863682bb)) (q (w 0x51409782ef07ee 0x4ac07b80f30f42 0x5720a6c00b01e2 0x43402184370432) (w 0x57641b886b0076 0x2af4062804d0245 0x54c433404d8036 0x57410c804c8247))) (q (q (w 0x10c41b886b00a2 0x3f2026c03b021a 0x141c10a40fd8016 0xc2415588f1027a) (w 0x314078812b01fa 0x3f600d8abd098a 0x89c28087b701d9 0x4f410a821303ae)) (q (w 0x1e8c15588f10072 0x109c26283150612 0x1dfc082896681db 0x2664315860901da) (w 0x31407e81310cca 0x2af421384c50076 0x56428040ed8036 0x4f407ec21503ae)))) (q (q (q (w 0x3b440b82ab11e2 0x6c55e886b018a 0x28c2628b37084e 0x20dc021804d021a) (w 0x3b607d89c08147 0x1b0c1ed83551051 0x21ac06280ed0cca 0x43400d8abd106e)) (q (w 0x28c021804d0076 0x89c09e81b68087 0x10a026c211042a 0x10e077805f0222) (w 0x372051c4051265 0x2af4435802f028e 0x1bc2017c8370036 0xfda076c6e109aa))) (q (q (w 0x2c20280a31502 0x3b607686ec8147 0x4160bb872904e6 0x51c0df88ab0425) (w 0x98c07681119132 0x4ac1e98b13026e 0x3b641b886b020a 0x5dc09587290299)) (q (w 0xe8414d82fe820b 0x4442d685a7025e 0x764131800308c2 0x2c4c0378069026e) (w 0x414332813107a6 0x2af443580c501da 0x109441b83d50efa 0xec01780510086))))) (q (q (q (q (w 0x27fc24f82688007 0x16ec2cc86ed0846 0x98c29d84e90222 0x3b4098813703b2) (w 0x48c06283d31626 0xc00d8abd10d6 0x10c41b803b005e 0x2a442f6400380a2)) (q (w 0x3b6021863304f6 0x10c30888df0c65 0x92421c8a26820b 0x2af40a488691506) (w 0xe8441b801b10d6 0x6c4358abd018a 0x237c30d4123906e 0xab402741498c7a))) (q (q (w 0x17c439c88350d96 0xc02881490246 0x6c4358abd018a 0xbfa027c105106e) (w 0x10e423f84830642 0x136c2d783a10566 0x4dc12480ed0296 0x26c11388691506)) (q (w 0x14407d80f7009e 0x21ac55e80c50006 0x5e2027c8370036 0x75c24240ed818a) (w 0x2af404d822710d2 0x109441b886b0036 0x20dc435804f01da 0x10c001801b157a)))) (q (q (q (w 0x72027c0630007 0x9dc058401d8272 0x1340e482330bae 0x26e264883710d6) (w 0x1d1404d80f101d9 0x2af406284c9115a 0x21ac0ed842b0036 0xea04dc00b106e)) (q (w 0x26e04d80b1805e 0x1ca207bc04306c5 0x166a082c1470e92 0x287433e807b06f6) (w 0x17b407b8acf004e 0x314078812b020a 0xc04d886b157a 0x20dc00d804f0076))) (q (q (w 0x116411640f78086 0x742c9843d02d6 0x29c410980bf09d2 0x20dc1e086c70c8e) (w 0x4c4034806f0cca 0x19c50e8123818a 0x13c01d80f70262 0x10c00184750136)) (q (w 0x21ac00d8abd018a 0x4ac082404f906e 0x26e00d8abd018a 0x3b402681c902a9) (w 0x76c017803b0992 0x21ac55e80c50006 0xbe41b801b009e 0x3ec43388df0c19))))))) (q (q (q (q (q (q (w 0x47441a40ed809e 0x31409880670dae 0x20dc435801b157a 0xfe0cc803e81ef) (w 0x5ac218807f0a7e 0x2fc09b801d087a 0x3dc0a382150426 0xec091806f00d2)) (q (w 0xbc076813100c6 0x314021800308ea 0x20dc435801b157a 0x28c3784003809e) (w 0x51c37086330956 0x3ec56981330f2e 0x20dc33881db01e2 0xbe01d804302ee))) (q (q (w 0x130c026c1cb0099 0x6c55e80c50006 0x144017883710d6 0xbe41b886b03b6) (w 0x6c55e80c50099 0x76c058883710d6 0xbc25e883710d6 0x108c03e402f8006)) (q (w 0x1bc42c085bd038e 0x514051854509b6 0x1e843198715027e 0x4ac04d8273034e) (w 0x21ac55e80c501e2 0x10c41b801b02ee 0x4bc39586c6809b 0x19c03780690222)))) (q (q (q (w 0x4c433281d904c6 0xec02683d31626 0xc26880511082 0x6c55e80c50086) (w 0x2c017883710d6 0x13842368168809b 0x12f411f812909c6 0xd9c231404f839e)) (q (w 0x151426d85bf0b6a 0x3cc07d82b5055e 0x18c33e86c680c7 0x1bbc41a839f06aa) (w 0x184438a85ed009e 0x31426882730136 0x20dc435801b157a 0x10c4208b5d0076))) (q (q (w 0x3c4001802f009a 0x9fc131807e809f 0x84c00e822702d6 0x1b1453881cf017e) (w 0x18e41b89990d8e 0x24417180350ef1 0x17b40e78ad1068e 0x246005801b0c22)) (q (w 0x10c409d803f00fd 0x4dc0b5843d09d2 0x2fc10a8213003a 0x1a40318091028e) (w 0x4c4033807300de 0x21ac00d8abd018a 0x210401d804f106e 0xbc0268475097a))))) (q (q (q (q (w 0xe07780030086 0x7840c981c30b11 0x4ac04b8729133a 0x2400680de805f) (w 0x10e00581d2807f 0x7406380570745 0xacc3d3806d017e 0x45a00ec475028e)) (q (w 0x29a4241404d8016 0x13e00584f306aa 0xfda02bc00b067d 0x2c1fd40638016) (w 0x1fe005834480db 0x170a048c00b0951 0x2c4fc40978016 0x2c600583188147))) (q (q (w 0x282a05fc00b0211 0x2c55440c78016 0x3b6005817a81bf 0x232205ec00b0179) (w 0x2c39840ef8016 0x3de00583f481e7 0x1faa04ac00b0129 0x2c02c41058016)) (q (w 0x35600580d480b3 0x1c5a084c00b05a5 0x2c1d241118016 0x47600586b2822f) (w 0x6d202dc00b00b5 0x2c27841238016 0x4be00586e68257 0x1a7209cc00b1141)))) (q (q (q (w 0x2c14e413f8016 0x5263c086148017 0xea0a5c4590c29 0x132401d414d8392) (w 0x5560c1803a82a7 0xea0a8c1510075 0x67c0c640818102 0x5760c0803a82b3)) (q (w 0xea041c19f0105 0x133c01d415f835e 0x5a60cf898282c3 0x258a0b7c19f12cd) (w 0x235401d4175833e 0x5ee4e5803a82f3 0x2b3a0bec19f03a1 0x3bc01d417f833e))) (q (q (w 0x56e0cf815a81df 0x22120c0ca910075 0x67c02c4183833e 0xc6018803a80b3) (w 0xea0c2c19f1209 0x42401d4189881e 0x4460cf81108213 0xea0c6c1bd0075)) (q (w 0x8c01d41238246 0x4be097803a8047 0xea085c10b0075 0x9401d40e981d2) (w 0xa60cf8028804b 0xfa01dc01b1579 0x32c367403f8532 0x1b1436586cd0c8e)))))) (q (q (q (q (q (w 0xacc0a48618831f 0x14d20a4c03b031e 0x2075c46b01d6 0xc4d240018006) (w 0x2484204801e831f 0xd741ec401f8cda 0x13ba0c8c0030d3e 0x6420ccc435085e)) (q (w 0x131c048816f05de 0x224215817f0076 0x1ddc49086028123 0x1a8c0a3843c82df) (w 0x25c20e816f08ae 0x131c01f8091076e 0x6c04480010006 0x244c01e403f831e))) (q (q (w 0x1a7a01ec30f044a 0x2692048c03b0922 0x1a0c00d80910286 0x246215803f0006) (w 0x5fc20e896d0ff5 0xadc1218052812f 0x163c541818b042a 0x190c350809b018a)) (q (w 0x25c34f81470076 0x1ab40a3801d0d36 0x148c00186a30d06 0x401d8091007e) (w 0x4a4595401d8112 0x39c00e403f9242 0x2460018682803b 0x4e200ec0790039)))) (q (q (q (w 0xc3c08b40978456 0x248407585388137 0x156001805481d7 0x15fc490823d1631) (w 0x4cc0b182b68273 0x66401d80dd10d2 0x13bc282807d03b6 0x13203ec1db083e)) (q (w 0x1a7c03e86ad0026 0x24420f81db16ae 0xc01d86a50d46 0x1d7445c4013803a) (w 0x304009404d83de 0x153c281812a8027 0x1ab41318625080a 0x13540bb8ad90a5e))) (q (q (w 0x1a8435386a503b6 0x4c00186830c86 0x2bc1c04013803a 0x101407b8121071e) (w 0x7428f877280fb 0x11ac0b740dd8026 0x9f43e785b10812 0x374086842481ef)) (q (w 0xc4d2801d0002 0xc09685e081bb 0xec41a82ad113e 0xe5a090c0030036) (w 0x144c1ff83cd06de 0x3ba012c0250257 0x53c1ee82ef0596 0x4c0d680250d3e))))) (q (q (q (q (w 0x48431286990002 0x269400185e10c06 0x190c26a40138006 0x1a9435380910d42) (w 0xc06e86ad003a 0x4ac08e40138026 0x67412540258996 0x17242b88173107a)) (q (w 0x1a8c3ee850f02d6 0x3760cc86430d4a 0x2440ed88690075 0xc04881db01ba) (w 0x7400085230a76 0x224c05287f88123 0x1f1435b838903ee 0x24428886c90ee6))) (q (q (w 0x6c000801d084a 0x10a2048c01300be 0x44c03f82ad1276 0x51c10485470982) (w 0x5dc351872900ce 0x4c00186830242 0x7600e80510122 0x4e00e805f0025)) (q (w 0x21aa00ec3fd0b99 0x8dc07540918026 0x3761c988a2814b 0x69427481c30275) (w 0x195a075c4dd0f42 0x9c00881f306f6 0x3be288814102ae 0x132c089805b1235)))) (q (q (q (w 0x2ac0484113801a 0x46404e40ab8002 0x18434f805b01f6 0x1964052804d0b62) (w 0x10c00080ab0996 0x180c04885830036 0x1a9434185e10762 0x136053842d0006)) (q (w 0x1a940bb81bb0d4d 0x1ab402180a70d06 0x21403f409d8006 0x2bc08088bf023e) (w 0x9c487874f0192 0x8dc2f083b102ae 0x15401d407f8c06 0x1fc3ed839480ab))) (q (q (w 0x1a8c265865900aa 0x10b402686ad013a 0x5dc04885830002 0x1a0c02180a70d4a) (w 0x3743fc404d8006 0x1c143a7407f81de 0xd7c0754085804e 0x1a9c1ee82fd07b6)) (q (w 0x2c4c09b82650d42 0x21434f80fb02ca 0x1094351807f0d5a 0x5dc01d801b02ae) (w 0xf943a7407f8d4a 0x24400081570c06 0x4a408940858006 0x8dc2f0808500ee)))))))) (q (q (q (q (q (q (q (w 0xc04880010c06 0xc341804d00fe 0x24405380010086 0x1de0c7804d822a) (w 0x4f411180b90e71 0x8dc04486a5105e 0x1a8c34d82b30c06 0x4026803b0006)) (q (w 0x88a03fc01310d6 0x1782042c0cd02a2 0xc1d840918006 0x2f4097810a813b) (w 0x6fc481843a814b 0x1a9409a841f13fe 0x29e001868300ee 0x5a4490892b0015))) (q (q (w 0x15403b800111c2 0x298415982ef014e 0x10ac30186250d46 0xc34d80730076) (w 0x49a02ac04d00fe 0x248434380b500c2 0x8dc4cd8b190722 0x21ac00186030c4a)) (q (w 0x1dc02a84670026 0xd404140558002 0x1a7c4d1808f0016 0x1a9409a82f7037e) (w 0x1cc53082ef01ce 0x1a6c01d86a300e2 0x1841528683009a 0x18943018237007e)))) (q (q (q (w 0x154009886b0006 0x1ff4000809100ee 0x4435809100aa 0x604e80770026) (w 0x4244e440038482 0x1d84140815f029a 0x7f44ec400b8002 0x4137800b109e)) (q (w 0x7f425b85548017 0x9d422784050ea2 0x14b2009c001020e 0x4fc227840511ba) (w 0x1894009800104ea 0x1892009c0890016 0x4c01ac00113e6 0x1bc2005c0890016))) (q (q (w 0x13c20f86ef11d2 0x41c3d881d70df2 0x6ec38040138002 0x28201fc6fb0dde) (w 0x4e0b680510026 0x1a6c35187bb0d4d 0x4c352803f0076 0x2009c16d0086)) (q (w 0x4c050803f8fea 0x1a8a005c0890016 0x1a9401d869b0f76 0x10c35380138e06) (w 0x2e07480890016 0x2026c1eb0001 0x9c4000405584d6 0x1de0c3800080c3))))) (q (q (q (q (w 0x203fc1550001 0x41c000408f83ea 0x27608180008123 0x2053c26d0001) (w 0x97c00040ab81fe 0x2e612d8000816b 0x206ec2750001 0xc0f040eb84c2)) (q (w 0x3ee0ae800081df 0x207fc2550001 0x1c3400041018f32 0x41e47f80008207) (w 0x2059c0b30001 0x5e400041098f3a 0x28e05180008217 0x208ac7ab0001))) (q (q (w 0x1f2c00040bf817e 0x11602280008233 0x2082c1050001 0x60c00040998132) (w 0x47e4d98000823b 0x2090c28f0001 0x61400041278686 0x4ae0c480008253)) (q (w 0x206ac0d50001 0x113c000412d903e 0x4ce4328000825f 0x209ac7ff0001) (w 0xc2b1413b91ee 0x50e34580008283 0x20a6c1950001 0x7c4000414f841e)))) (q (q (q (w 0x55e1f1800082ab 0x20aec55d0001 0x48c000415f8476 0x8e01180008247) (w 0x20b1c8150001 0x4fc0004165862e 0x61de8000827f 0x1ab2001c003005d)) (q (w 0x2bbc0dd82ef027e 0x1a9c02886250d46 0xbe005808902da 0x1ab4048841f02b9) (w 0x1a9c02886250d46 0x224005802f006a 0x2440c085d68017 0xbe005814d01fe))) (q (q (w 0xacc05880c50599 0x1894351869b0122 0x21ac01d80fb005e 0x32a017c0430112) (w 0x18ec319861d0c62 0x55c01f86370c7a 0x10c01781250036 0x1094005810910d6)) (q (w 0x2043ca400b8112 0x2f4017c161058a 0x66c09140238046 0x4bc05c86ad04c6) (w 0x1aac31280910256 0x5b40114035906e 0x107c3dd804f0d36 0x1aac01a81d703ce)))))) (q (q (q (q (q (w 0x189404880510256 0x2c41b86a30076 0x3ec01640238112 0x8dc09086ff010a) (w 0x20dc30186250046 0x2af2005c0710016 0x2f42e340238cf6 0xd7458d808a805b)) (q (w 0x10c00d803b0046 0x5344d240358016 0x42a01ac043006a 0x1b6a027c1530f52) (w 0xd7402786c30da2 0x1fc0a7404f8856 0xec011804f134a 0x2c2c36340238036))) (q (q (w 0x126c2be80cb0dae 0x31441a81311446 0x1d4365404f8076 0xcc02786ed0db6) (w 0x3c401180510b66 0x6c43589a502ae 0x8e01a800b0086 0x6b401882ad1069)) (q (w 0x3a42f0899f0d36 0x1c4011803b10d6 0x8c01780f28047 0x20dc009812a805f) (w 0x27405580108027 0x18ec27b813b02a2 0x1b3437a822102da 0x7940c686ef0dba)))) (q (q (q (w 0xc405285e08063 0x8c41b800b0026 0x262009c02f0112 0x5ec069802d040a) (w 0x79c0aa81150666 0x224212801301aa 0x174a009c0230016 0x1a6c159835d05ee)) (q (w 0xec02886a30d3e 0x20dc00580890086 0x1094084400b8046 0x2e009800b0112) (w 0x2a009c055013d 0x28a4352400b8182 0xb6263803c8047 0x69402984e90cc5))) (q (q (w 0x3aa017c1470e52 0x75c0ee802f02da 0x1a840a38a83042a 0xec06286a30c86) (w 0xbe353800b10d6 0x8c2018c0dd00f9 0x120c00b84a30082 0x5e1f48729107a)) (q (w 0x59c0c986a10add 0x6fc143899d0e52 0xce11384d1133a 0xb0201ac16d0275) (w 0xd4393403d8176 0x1540808282806b 0x10401a86a28083 0x5a01ac86b0016))))) (q (q (q (q (w 0x1a9435680330032 0x4dc35087dd0fa6 0x2a0c01e821502ce 0xec06286a3028e) (w 0xd407380410016 0x4b40ac401790d6 0x224c45280b5040e 0x221c0ab80150f66)) (q (w 0x5e00d800b002e 0x6600b8041005d 0x1aac35288e90d4d 0xd61058126805f) (w 0x47201ec65f0dbd 0x106005802702c6 0x2022018c0910061 0x29c01a4043818a))) (q (q (w 0x18940188602806b 0x57c4d240318036 0xc401786ac809f 0x28402c803e805f) (w 0x6c027802f02ae 0x18ba017c00b00f2 0xec31586350cc2 0x13e0eb8128807f)) (q (w 0x29c14182270422 0x6c0178043007e 0x2c01d886b018a 0x1a4a017c05f00f2) (w 0x4c201fc0870286 0x282021c0c511d6 0x24400d815702be 0x22c01780518032)))) (q (q (q (w 0xbc01d886b018a 0xec021886a80a7 0xbc00c80f10016 0xbc01f8052805f) (w 0xbc41b89a4805f 0x14e11b81328087 0x1a7a021c05f0085 0x20dc351869b1282)) (q (w 0x46c04640558076 0x1c05f80390106 0x18c08b810501da 0x180c048806505de) (w 0x1cc01d801b0c4a 0x178402186a30016 0x15401788370d36 0x3b2003c02f0086))) (q (q (w 0xbe265809101f2 0x28c1b880210185 0x1784013890f0556 0x1a010c6030c4a) (w 0x43c02040278cba 0x9c2158019005a 0xc400386250122 0x6c04b809a8033)) (q (w 0x9c028402d8122 0x2e200cc019106e 0x107427981d700c2 0xd741d182ad0052) (w 0x208c1ef40278076 0x3c401340298262 0x3141d182ad0052 0x189400384cb10d6))))))) (q (q (q (q (q (q (w 0xec005869f06ba 0x2dc24940278032 0x1d3c089805d013a 0x8dc37f8061042e) (w 0x17840038027021e 0xea013c6030c4a 0x101c056403981a2 0x85c3a78113013a)) (q (w 0x180c31285e10002 0x23a43564041821e 0xe403c86a50082 0x6401386ab0d4e) (w 0x19c0354027800e 0x3c405581310022 0x3140538107006a 0x10e01d883710d6))) (q (q (w 0x21640028987018d 0x562002c4cb02ea 0xa0c01a811f013a 0x28405380070086) (w 0x2c00d815702be 0xab40144027804e 0x33c01d40298746 0x43c0ad8052806b)) (q (w 0x180c013800b006a 0x5f2021c0190d3e 0x43a7821700ba 0x1c0058035021e) (w 0x189400c869f0bc2 0x445786ac8003 0x1a8c35380430d56 0x32c36e4001804e)))) (q (q (q (w 0x197c32486d70db6 0x55c1f8815f007a 0x20dc43580c50036 0x6401380010076) (w 0xcac05980108003 0x130443d813900b6 0x2424010401181be 0xc4017802d0606)) (q (w 0x663128001000e 0x1ccc3a740218072 0x11da013c603012a 0x1ab4282803b06ba) (w 0x8401386a50082 0x4435580190d3e 0x400385e101be 0xa2008c6030c4a))) (q (q (w 0x3c4048869f06ba 0xec4358017018a 0x4431280070982 0x44402940178002) (w 0x2f435540198982 0x4400b810f0032 0x4003800b0c06 0x462000c001007e)) (q (w 0xaa003c001084e 0x51c0a440118002 0x21ac00580790c22 0x6c0a18157106e) (w 0x180c2fc85d502be 0x5c0268128802f 0x17e405380010016 0x52c01b40178c06))))) (q (q (q (q (w 0x183c2fd861b0c2a 0x6c0ab810d0c22 0x17540a1883710d6 0x180c0af86190bf2) (w 0x400f4017802e 0x40244019802e 0x16f4148843c803f 0x51c29580010ad2)) (q (w 0x65c39340218016 0x116401081c109b2 0x542a840218016 0x843514015895a) (w 0x11d432186a1000e 0x5435380190d56 0x1e435862501ba 0xd2c1a682b5008d))) (q (q (w 0x1a6c0d18835073e 0xec3508643018a 0x13f428184a4802b 0x1a41aa835f0602) (w 0x4c41ed83dd00de 0x1a7c10a81d70006 0x11d44cb83330022 0xec06280070d5a)) (q (w 0x1a8c0a386a10c86 0x4005886b00f2 0xc07386a68007 0x32406681348007) (w 0x2094003c0170002 0x5c000816500ee 0x392001c6250006 0x1f3a008c0170002)))) (q (q (q (w 0x1fe200cc0dd080a 0x37428b80f7084a 0x6600d80010032 0x1ec406841d02e9) (w 0xbc01282ef067a 0x4435389a50996 0x1ab42f086a5002e 0x2c00086250032)) (q (w 0x51c07e40218006 0x31401084250d46 0x21ac001800b0002 0x5b401140218076) (w 0x8e27d80b5083a 0x36c089822716a9 0x7b40478869042e 0x140c022802303ae))) (q (q (w 0x1f1c46080df04c6 0x5c00886a7134a 0xec2f086a50036 0x189443580190d5a) (w 0x19da008c0030002 0x1f4428180a9015e 0x75c27d85010e82 0x10943518147042a)) (q (w 0x6435680210022 0x1784312801b002e 0x31400080030016 0x118a008c86b0076) (w 0x15a42e084210a16 0x120c406831f02e2 0x10dc07a86f7083a 0x25fa00cc0010016)))))) (q (q (q (q (w 0x10943518501028e 0x243c17782d90032 0x26841aa80a300da 0x1aac35286430d42) (w 0xc00580c50022 0x1894048803b10d6 0x6e00f86ad0002 0x120c28682fd0039)) (q (w 0x51422983e908ae 0x76000800b027a 0x5040e081710349 0x1420e801d042a) (w 0x1a9435389a50996 0x20d415686a10c86 0x6c34f835706be 0x26841aa80f50452))) (q (q (w 0x314001800b0002 0x44355886b0076 0x4312853b01ae 0x51c0278214800b) (w 0x2c06280050d46 0x37401d886b0006 0xbbc00c40058c4a 0x1a9c00a84bf00ae)) (q (w 0x1a9400080f501b2 0xb6c3508643018a 0x14356801b0d3e 0x26841aa8835055a) (w 0xec00180110d56 0x24c019400390d6 0x2a0c10a86a701de 0xc35181470196)))) (q (q (q (w 0x190c35089a106be 0x31400886ab0002 0x1a7c01d886b0016 0xe00286ad0036) (w 0x38c070804b000d 0x69c09e81bf0206 0x5c000800b0356 0x3540b2807302da)) (q (w 0x2c31285e10006 0x600b80130002 0x2400040038532 0x1e14b8000800b) (w 0x2004c00d0001 0xa54000400b801e 0x1b404885b8801b 0x34004800b000a))) (q (w 0x197c37b4005800e 0xb2441b8675018a 0xc01d80050d6a 0x58001000e) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h48 h55 h59 h61 h79 h84 h86 h90 h95 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u8 := (R u48 (R u16 (R u15 Z786 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u48 (R u40 (R u16 Z2444 16) 40) 48)
  have u46 := (R u48 (R u40 (R u16 Z2450 16) 40) 48)
  have u44 := (R u48 (R u40 (R u16 Z2453 16) 40) 48)
  have u64 := (R u48 (R u40 (R u16 Z2455 16) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577228 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u90 (R u82 Z1328 82) 90),Z2363,(R Z3924 u12 12)⟩,⟨Z345,(R (R Z1654 u95 95) u128 128),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4049⟩,⟨Z651,Z1875,(R (R Z2964 u123 123) u125 125),Z4167⟩,⟨Z1063,Z2114,Z3545,Z1063⟩⟩,⟨⟨(R u65 Z116 65),(R Z1391 u123 123),Z2511,(R Z3944 u14 14)⟩,⟨(R u65 Z443 65),(R u98 Z1731 98),Z2761,(R Z4071 u32 32)⟩,⟨(R Z720 u80 80),(R u34 Z1911 34),(R u90 Z3007 90),(R Z720 u80 80)⟩,⟨Z1130,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3637,Z1130⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3985⟩,⟨(R u15 Z529 15),Z1777,(R u127 Z2840 127),Z4102⟩,⟨Z924,(R Z2006 u104 104),(R (R (R (R Z3200 u46 46) u61 61) u64 64) u190 190),Z924⟩,⟨Z1186,(R Z2222 u123 123),Z3800,Z1186⟩⟩,⟨⟨Z288,(R (R Z1499 u95 95) u125 125),Z2665,Z4024⟩,⟨Z599,(R u98 Z1827 98),(R (R Z2909 u104 104) u128 128),Z4141⟩,⟨(R u18 Z971 18),Z2080,Z3321,(R u18 Z971 18)⟩,⟨(R Z1260 u26 26),Z2303,(R (R Z3903 u8 8) u32 32),(R Z1260 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1341,Z2375,(R Z3928 u12 12)⟩,⟨Z385,(R (R Z1658 u80 80) u128 128),Z2733,Z4055⟩,⟨Z663,Z1886,Z2971,Z663⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2145 98),Z3553,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z126 65),Z1403,(R (R Z2537 u81 81) u114 114),(R Z3948 u14 14)⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),Z2776,(R Z4076 u32 32)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1938 98),(R (R (R (R Z3094 u44 44) u59 59) u64 64) u188 188),(R u16 (R u15 Z725 15) 16)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2200,Z3651,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1464,Z2633,Z3997⟩,⟨Z541,Z1781,(R u127 Z2847 127),Z4109⟩,⟨Z936,Z2010,Z3223,Z936⟩,⟨Z1216,Z2258,Z3847,Z1216⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1526 u14 14) u26 26) u32 32),Z2679,Z4030⟩,⟨(R Z613 u80 80),(R u98 Z1840 98),Z2922,Z4149⟩,⟨(R u18 Z983 18),Z2091,Z3328,(R u18 Z983 18)⟩,⟨(R u90 Z1267 90),Z2311,(R Z3908 u8 8),(R u90 Z1267 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2379 u112 112),(R Z3934 u12 12)⟩,⟨(R (R Z404 u80 80) u104 104),(R u34 (R u1 Z1669 1) 34),(R Z2748 u125 125),Z4061⟩,⟨(R Z670 u79 79),Z1893,Z2992,(R Z670 u79 79)⟩,⟨(R Z1075 u81 81),(R u98 Z2154 98),Z3585,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1423 90),(R u34 (R u18 Z2557 18) 34),(R Z3953 u14 14)⟩,⟨Z489,Z1754,Z2787,Z4080⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z1955 u104 104),(R (R Z3118 u123 123) u128 128),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1161,Z2207,Z3697,Z1161⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2643,Z4015⟩,⟨Z548,Z1792,Z2859,Z4114⟩,⟨Z960,(R u48 (R u40 Z2025 40) 48),(R (R Z3227 u125 125) u128 128),Z960⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z2271 u112 112),Z3866,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u15 Z318 15),(R u90 Z1532 90),(R (R Z2697 u84 84) u114 114),Z4034⟩,⟨Z618,Z1854,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4157⟩,⟨Z1027,Z2097,Z3491,Z1027⟩,⟨Z1274,(R Z2323 u125 125),(R Z3914 u8 8),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,(R u127 Z2425 127),(R Z3938 u12 12)⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1695 65) 98),Z2753,(R Z4066 u32 32)⟩,⟨Z715,Z1901,(R u90 Z2998 90),Z715⟩,⟨(R u18 Z1087 18),Z2170,Z3603,(R u18 Z1087 18)⟩⟩,⟨⟨Z185,(R u90 Z1432 90),Z2610,(R Z3958 u14 14)⟩,⟨Z512,Z1766,(R (R Z2804 u86 86) u114 114),Z4094⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1179 u95 95),(R Z2217 u123 123),Z3765,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1495 u95 95) u125 125),Z2652,Z4020⟩,⟨(R Z560 u79 79),Z1799,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4128⟩,⟨(R (R Z964 u81 81) u84 84),Z2067,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z964 u81 81) u84 84)⟩,⟨Z1247,(R (R (R (R Z2297 u46 46) u47 47) u61 61) u173 173),(R Z3898 u8 8),Z1247⟩⟩,⟨⟨Z332,(R u90 Z1539 90),Z2707,Z4040⟩,⟨(R u15 Z633 15),Z1867,(R (R Z2959 u123 123) u125 125),Z4162⟩,⟨Z1039,Z2106,Z3500,Z1039⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z2327 u125 125),(R (R Z3918 u12 12) u14 14),(R u90 (R u82 Z1319 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 (R u82 Z1329 82) 90),Z2364,(R (R Z3925 u12 12) u32 32)⟩,⟨(R Z352 u79 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4050 u32 32)⟩,⟨Z652,Z1880,Z2965,Z652⟩,⟨Z1064,Z2115,Z3547,Z1064⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1392 u95 95) u123 123),Z2512,(R Z3945 u14 14)⟩,⟨(R u65 Z446 65),(R u98 Z1732 98),Z2762,(R Z4073 u32 32)⟩,⟨(R Z721 u80 80),(R u40 (R u34 Z1917 34) 40),Z3071,(R Z721 u80 80)⟩,⟨Z1141,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3639,Z1141⟩⟩,⟨⟨(R u1 Z211 1),Z1452,Z2623,(R Z3987 u32 32)⟩,⟨(R u15 Z530 15),Z1778,(R u127 Z2841 127),Z4104⟩,⟨Z926,(R Z2007 u104 104),(R (R (R (R Z3201 u46 46) u61 61) u64 64) u190 190),Z926⟩,⟨Z1189,Z2252,Z3816,Z1189⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1500,Z2670,Z4026⟩,⟨Z600,(R u98 Z1828 98),(R (R Z2910 u104 104) u128 128),Z4143⟩,⟨(R u18 Z972 18),Z2083,Z3324,(R u18 Z972 18)⟩,⟨(R u90 Z1262 90),Z2306,(R Z3904 u8 8),(R u90 Z1262 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1343,(R Z2376 u112 112),(R Z3929 u12 12)⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1663 1) 34),Z2736,Z4057⟩,⟨Z664,Z1887,Z2977,Z664⟩,⟨(R (R Z1071 u81 81) u86 86),(R u98 Z2148 98),Z3559,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1415 u12 12) u26 26) u32 32),(R (R Z2538 u81 81) u114 114),(R Z3949 u14 14)⟩,⟨(R u65 Z452 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2779,(R Z4077 u32 32)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1948 98),(R (R (R (R Z3096 u44 44) u59 59) u64 64) u188 188),(R u16 (R u15 Z726 15) 16)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2201,Z3661,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2636,Z4005⟩,⟨Z542,Z1789,(R u127 Z2849 127),Z4110⟩,⟨Z937,(R u48 (R u40 Z2013 40) 48),(R (R Z3224 u125 125) u128 128),Z937⟩,⟨Z1217,Z2259,Z3848,Z1217⟩⟩,⟨⟨(R u15 Z315 15),(R u90 Z1527 90),Z2681,Z4031⟩,⟨(R Z614 u80 80),(R u98 Z1841 98),Z2932,Z4153⟩,⟨(R u18 Z985 18),Z2093,Z3445,(R u18 Z985 18)⟩,⟨(R u90 Z1268 90),Z2313,(R Z3910 u8 8),(R u90 Z1268 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2381 u112 112),(R Z3935 u12 12)⟩,⟨(R (R Z405 u80 80) u104 104),(R u98 (R u65 Z1689 65) 98),(R Z2750 u125 125),Z4063⟩,⟨Z704,Z1894,Z2994,Z704⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3586,(R u18 Z1077 18)⟩⟩,⟨⟨Z139,(R u90 Z1424 90),(R u34 (R u18 Z2560 18) 34),(R Z3955 u14 14)⟩,⟨(R u90 Z491 90),Z1763,Z2793,Z4082⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,Z2209,Z3703,Z1167⟩⟩,⟨⟨(R u65 Z233 65),Z1478,(R Z2645 u123 123),Z4017⟩,⟨Z554,Z1794,(R u40 Z2871 40),Z4116⟩,⟨Z961,(R u48 (R u40 Z2028 40) 48),(R Z3228 u125 125),Z961⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2275 u112 112),Z3868,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u15 Z320 15),(R u90 Z1533 90),(R (R Z2699 u84 84) u114 114),(R Z4035 u32 32)⟩,⟨(R u15 Z630 15),Z1855,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4158⟩,⟨Z1032,Z2100,Z3493,Z1032⟩,⟨Z1277,Z2324,(R Z3915 u8 8),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1388 u95 95),(R (R Z2430 u79 79) u112 112),(R Z3939 u12 12)⟩,⟨(R u1 Z426 1),(R u34 Z1719 34),Z2755,(R Z4067 u32 32)⟩,⟨Z717,Z1903,(R u90 Z3001 90),Z717⟩,⟨(R u18 Z1089 18),Z2185,Z3613,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 Z1433 90),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3959 u14 14)⟩,⟨(R u15 Z524 15),Z1768,(R (R Z2805 u86 86) u114 114),Z4095⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3177,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R Z1180 u95 95),(R Z2219 u123 123),Z3773,(R Z1180 u95 95)⟩⟩,⟨⟨Z244,(R (R Z1496 u95 95) u125 125),Z2653,Z4021⟩,⟨(R Z564 u79 79),(R u40 (R u34 Z1800 34) 40),Z2898,Z4129⟩,⟨(R (R Z966 u81 81) u84 84),Z2070,Z3317,(R (R Z966 u81 81) u84 84)⟩,⟨Z1248,(R (R (R (R Z2299 u46 46) u47 47) u61 61) u173 173),(R Z3900 u8 8),Z1248⟩⟩,⟨⟨Z333,Z1542,Z2719,Z4044⟩,⟨(R u15 Z634 15),Z1868,(R (R Z2960 u123 123) u125 125),Z4163⟩,⟨Z1043,Z2109,Z3503,Z1043⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2328 u125 125),(R Z3920 u12 12),(R u90 (R u82 Z1322 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1332 82) 90),Z2365,(R Z3926 u12 12)⟩,⟨Z380,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2730,Z4052⟩,⟨Z653,Z1881,Z2966,Z653⟩,⟨Z1065,Z2117,Z3550,Z1065⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1393 u95 95) u123 123),Z2513,(R (R Z3946 u14 14) u32 32)⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z2767,(R Z4074 u32 32)⟩,⟨Z722,(R u98 Z1936 98),Z3086,Z722⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2197,Z3641,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z213 1),Z1453,Z2624,Z3990⟩,⟨(R u15 Z531 15),Z1779,(R u127 Z2843 127),Z4106⟩,⟨Z934,(R Z2008 u104 104),Z3220,Z934⟩,⟨(R (R Z1203 u8 8) u32 32),Z2253,Z3817,(R (R Z1203 u8 8) u32 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1509,Z2673,Z4028⟩,⟨Z606,(R u98 Z1829 98),(R (R Z2911 u104 104) u128 128),Z4145⟩,⟨(R u18 Z974 18),Z2088,Z3325,(R u18 Z974 18)⟩,⟨(R u90 Z1264 90),Z2307,(R Z3905 u8 8),(R u90 Z1264 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1355,(R Z2377 u112 112),(R Z3930 u12 12)⟩,⟨(R (R Z401 u80 80) u104 104),(R u34 (R u1 Z1666 1) 34),Z2739,Z4059⟩,⟨(R Z667 u79 79),Z1888,(R Z2990 u26 26),(R Z667 u79 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2151 98),Z3560,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1420 u12 12) u26 26) u32 32),(R (R Z2539 u81 81) u114 114),(R Z3950 u14 14)⟩,⟨Z455,Z1746,Z2781,(R Z4078 u32 32)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1949 98),Z3112,(R u16 (R u15 Z729 15) 16)⟩,⟨Z1156,Z2203,Z3665,Z1156⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2641 u123 123),Z4007⟩,⟨Z546,Z1790,(R u127 Z2850 127),Z4112⟩,⟨Z940,(R u48 (R u40 Z2016 40) 48),(R (R Z3225 u125 125) u128 128),Z940⟩,⟨Z1218,Z2265,Z3849,Z1218⟩⟩,⟨⟨Z316,Z1529,Z2690,Z4032⟩,⟨(R Z616 u80 80),(R Z1850 u104 104),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4154⟩,⟨Z1023,Z2094,Z3488,Z1023⟩,⟨(R u90 Z1271 90),Z2315,(R Z3912 u8 8),(R u90 Z1271 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u127 Z2420 127),(R Z3936 u12 12)⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1692 65) 98),(R Z2751 u125 125),Z4064⟩,⟨Z706,Z1898,(R u90 Z2995 90),Z706⟩,⟨(R u18 Z1081 18),(R u98 Z2160 98),Z3601,(R u18 Z1081 18)⟩⟩,⟨⟨Z172,Z1426,(R u34 (R u18 Z2561 18) 34),(R Z3956 u14 14)⟩,⟨(R u90 Z497 90),Z1764,(R (R Z2801 u86 86) u114 114),Z4084⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z1959 40),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1168,Z2211,Z3706,Z1168⟩⟩,⟨⟨(R u65 Z237 65),Z1481,(R Z2646 u123 123),Z4018⟩,⟨Z558,Z1795,Z2872,Z4125⟩,⟨Z962,Z2064,(R Z3229 u128 128),Z962⟩,⟨(R (R Z1234 u84 84) u86 86),Z2276,(R (R Z3895 u8 8) u12 12),(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z329,Z1536,Z2700,Z4037⟩,⟨(R u15 Z631 15),Z1860,Z2946,Z4160⟩,⟨Z1037,Z2102,Z3495,Z1037⟩,⟨Z1280,(R Z2325 u125 125),(R Z3916 u8 8),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),Z2488,(R Z3941 u14 14)⟩,⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),Z2756,(R Z4068 u32 32)⟩,⟨(R Z718 u80 80),Z1905,Z3003,(R Z718 u80 80)⟩,⟨(R u18 Z1094 18),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3632,(R u18 Z1094 18)⟩⟩,⟨⟨Z194,(R u90 Z1436 90),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3960 u14 14)⟩,⟨(R u15 Z525 15),Z1769,(R u127 Z2834 127),Z4096⟩,⟨Z917,Z1997,(R (R (R (R Z3198 u46 46) u61 61) u64 64) u190 190),Z917⟩,⟨(R Z1181 u95 95),(R Z2220 u123 123),Z3774,(R Z1181 u95 95)⟩⟩,⟨⟨Z275,(R (R Z1497 u95 95) u125 125),Z2655,Z4022⟩,⟨Z593,(R u34 Z1802 34),(R (R Z2906 u104 104) u128 128),Z4131⟩,⟨(R (R Z967 u81 81) u84 84),Z2076,Z3318,(R (R Z967 u81 81) u84 84)⟩,⟨Z1251,(R (R (R (R Z2300 u46 46) u47 47) u61 61) u173 173),(R Z3901 u8 8),Z1251⟩⟩,⟨⟨Z336,(R u90 Z1545 90),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4045⟩,⟨(R Z643 u14 14),Z1872,(R (R Z2961 u123 123) u125 125),Z4164⟩,⟨Z1046,Z2111,Z3524,Z1046⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2361,(R Z3922 u12 12),(R u90 (R u82 Z1323 82) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1334 82) 90),Z2374,(R Z3927 u12 12)⟩,⟨Z382,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2732,Z4053⟩,⟨Z654,Z1882,Z2968,Z654⟩,⟨Z1069,(R u34 Z2125 34),Z3551,Z1069⟩⟩,⟨⟨(R u65 Z125 65),Z1394,Z2525,(R Z3947 u14 14)⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2768,(R Z4075 u32 32)⟩,⟨(R Z723 u80 80),(R u98 Z1937 98),(R (R (R (R Z3092 u44 44) u59 59) u64 64) u188 188),(R Z723 u80 80)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2198,Z3644,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1455,Z2630,Z3993⟩,⟨Z532,Z1780,(R u127 Z2846 127),Z4108⟩,⟨Z935,(R Z2009 u104 104),Z3222,Z935⟩,⟨(R (R Z1208 u8 8) u32 32),Z2257,Z3823,(R (R Z1208 u8 8) u32 32)⟩⟩,⟨⟨Z300,(R (R (R Z1521 u14 14) u26 26) u32 32),Z2678,Z4029⟩,⟨(R Z612 u80 80),(R u98 Z1839 98),Z2912,Z4147⟩,⟨(R u18 Z981 18),Z2089,Z3327,(R u18 Z981 18)⟩,⟨(R u90 Z1265 90),Z2309,(R Z3906 u8 8),(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2378 u112 112),(R Z3932 u12 12)⟩,⟨(R (R Z403 u80 80) u104 104),(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),Z4060⟩,⟨(R Z668 u79 79),Z1892,(R Z2991 u26 26),(R Z668 u79 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2152 98),Z3582,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 Z1421 90),(R u34 (R u18 Z2551 18) 34),(R Z3951 u14 14)⟩,⟨Z486,Z1751,Z2782,Z4079⟩,⟨(R u15 Z735 15),(R u98 Z1950 98),Z3117,(R u15 Z735 15)⟩,⟨Z1158,Z2205,Z3670,Z1158⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2642 u123 123),Z4009⟩,⟨Z547,Z1791,(R u127 Z2852 127),Z4113⟩,⟨Z941,(R u48 (R u40 Z2019 40) 48),(R (R Z3226 u125 125) u128 128),Z941⟩,⟨Z1228,Z2269,Z3854,Z1228⟩⟩,⟨⟨(R u15 Z317 15),Z1530,(R (R Z2696 u84 84) u114 114),Z4033⟩,⟨(R Z617 u80 80),Z1852,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4156⟩,⟨Z1025,Z2096,Z3489,Z1025⟩,⟨Z1273,Z2320,(R Z3913 u8 8),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1369,(R u127 Z2422 127),(R Z3937 u12 12)⟩,⟨(R u1 Z423 1),(R u98 (R u65 Z1694 65) 98),(R Z2752 u125 125),(R Z4065 u32 32)⟩,⟨Z707,Z1900,Z2997,Z707⟩,⟨(R u18 Z1083 18),Z2166,Z3602,(R u18 Z1083 18)⟩⟩,⟨⟨Z174,Z1430,Z2594,(R Z3957 u14 14)⟩,⟨Z498,Z1765,(R (R Z2802 u86 86) u114 114),Z4092⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z1962 40),(R Z3121 u123 123),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1177 u95 95),Z2214,Z3756,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1490,Z2647,(R Z4019 u32 32)⟩,⟨(R Z559 u79 79),Z1796,(R u40 Z2875 40),Z4127⟩,⟨Z963,Z2065,(R u127 Z3260 127),Z963⟩,⟨Z1235,Z2294,(R (R Z3896 u8 8) u14 14),Z1235⟩⟩,⟨⟨Z330,(R u90 Z1538 90),Z2706,Z4038⟩,⟨(R u15 Z632 15),Z1866,Z2947,Z4161⟩,⟨Z1038,Z2103,Z3496,Z1038⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2326 u125 125),(R Z3917 u8 8),(R u90 (R u82 Z1316 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1390 u95 95) u123 123),Z2499,(R Z3943 u14 14)⟩,⟨(R u65 Z441 65),(R u98 Z1730 98),Z2757,(R Z4069 u32 32)⟩,⟨(R Z719 u80 80),(R u40 (R u34 Z1906 34) 40),(R u90 Z3004 90),(R Z719 u80 80)⟩,⟨Z1129,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3633,Z1129⟩⟩,⟨⟨(R u1 Z206 1),Z1439,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3981⟩,⟨Z528,Z1770,(R u127 Z2837 127),Z4100⟩,⟨Z922,(R Z2005 u104 104),(R (R (R Z3199 u61 61) u64 64) u190 190),Z922⟩,⟨Z1182,(R Z2221 u123 123),Z3793,Z1182⟩⟩,⟨⟨Z277,(R Z1498 u125 125),Z2656,Z4023⟩,⟨Z595,(R u40 (R u34 Z1811 34) 40),(R Z2907 u128 128),Z4132⟩,⟨(R Z969 u81 81),Z2077,Z3319,(R Z969 u81 81)⟩,⟨(R Z1259 u26 26),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3902 u8 8),(R Z1259 u26 26)⟩⟩,⟨⟨Z342,(R (R Z1653 u80 80) u95 95),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4046⟩,⟨Z650,Z1874,(R Z2962 u123 123),Z4166⟩,⟨Z1048,Z2112,Z3525,Z1048⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2362,(R Z3923 u12 12),(R u90 (R u82 Z1325 82) 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
