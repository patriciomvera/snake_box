import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568941 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131955757547606) (lf 141838208024582) (lf 141838208024582)) (lf 35737416622121) (lf 48934106587159) (lf 139104127525053)) (node (lf 3422773267) (lf 66524279136309) (lf 121510733455517) (lf 3277107)) (node (lf 3959644171) (lf 35738222010417) (lf 131957033582792) (lf 3342691)) (node (lf 56628540153895) (lf 7315496973) (lf 1085498367919587504) (lf 1245208))) (node (node (node (lf 13356032135) (lf 133056611369066) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 972895731106496662) (lf 8658034753)) (node (lf 1237015) (lf 136902151184537) (lf 193522637078560) (lf 3178813)) (node (lf 981886983751221386) (lf 178126521466952) (lf 130307900334251) (lf 3375473)) (node (lf 3825541159) (lf 7583965201) (lf 134156727894226) (lf 128653330300956))) (node (node (lf 10403029131) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 100615582834823) (lf 103916399583387) (lf 1612345848116068390) (lf 3342661)) (node (lf 221207) (lf 7047028807) (lf 1639378441600868428) (lf 3375485)) (node (lf 12550758539) (lf 63228026183699) (lf 136905641320661) (lf 136351656640566))) (node (node (lf 385041) (lf 31339772698647) (lf 1558295504352788506) (lf 3178789)) (node (lf 101715631349897) (lf 68723839311901) (lf 1071983720075411622) (lf 3424599)) (node (lf 2214797329) (lf 58829979607051) (lf 16040911023) (lf 100065222246416)) (node (lf 1941645) (lf 7852433491) (lf 136905641238713) (lf 128655746220096)))) (node (node (node (node (lf 9799024774) (lf 126458467762266) (lf 9799024774) (lf 9799024774)) (lf 62125695688721) (lf 1540279456911376406) (lf 139104060407996)) (node (lf 14161191059) (lf 66524279136297) (lf 139103053717661) (lf 3408183)) (node (lf 85232590957988797898440714) (lf 11806492703664571351072) (lf 59930565173323) (lf 3178857)) (node (lf 56628540137479) (lf 13758980237) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 32439284441139) (lf 5973401685) (lf 3162371)) (node (lf 5838675991) (lf 136352328261784) (lf 194620672491619) (lf 3350935)) (node (lf 121506840682651) (lf 14228750536) (lf 131407411765419) (lf 3391859)) (node (lf 7046897705) (lf 131955422757064) (lf 2007157) (lf 138548935098396))) (node (node (lf 13624369291) (lf 133053122240658) (lf 119311441666201) (lf 3162391)) (node (lf 118209782145159) (lf 103366643761306) (lf 128108608643239) (lf 3342663)) (node (lf 2214830097) (lf 14564270279) (lf 139104127639757) (lf 3506557)) (node (lf 129205167055019) (lf 120410953392339) (lf 136355885498580) (lf 117660227125306))) (node (node (lf 1187857) (lf 1396146674501730326) (lf 121510733439131) (lf 3309861)) (node (lf 7969822190145161576596) (lf 12953559227) (lf 62129454243881) (lf 3391835)) (node (lf 106113677893785) (lf 120410282221707) (lf 62129722695729) (lf 117657408552976)) (node (lf 3288719403) (lf 14564368595) (lf 136905574121656) (lf 138551351017536)))) (node (node (node (node (lf 581639) (lf 136354072559706) (lf 581639) (lf 581639)) (lf 12953460911) (lf 122610110881991) (lf 1958111)) (node (lf 12013756563) (lf 35737953443865) (lf 1135028616763703452) (lf 3522871)) (node (lf 120407060603019) (lf 106115288670369) (lf 1630362445917470794) (lf 3359083)) (node (lf 127005875364007) (lf 14832738445) (lf 1666395641519816786) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 66526426882073) (lf 3260675)) (node (lf 47832446984211) (lf 33539064422427) (lf 15705358563) (lf 3473729)) (node (lf 8117288054694580748428) (lf 1468220762355195910) (lf 1062978719843958954) (lf 3309941)) (node (lf 58827026554891) (lf 1728595) (lf 68727329415253) (lf 102266795671606))) (node (node (lf 86321394720907) (lf 7852171315) (lf 1117012018962530504) (lf 3490077)) (node (lf 963870386017198214) (lf 35738222026805) (lf 131407143526599) (lf 3293515)) (node (lf 270361) (lf 15638077641) (lf 16980517101) (lf 3408255)) (node (lf 1548459) (lf 133605361377491) (lf 66528306077785) (lf 131953878499386))) (node (node (lf 936845489248239752) (lf 101717107859607) (lf 122610245001371) (lf 3309863)) (node (lf 1269787) (lf 16980091067) (lf 66528037642281) (lf 3375457)) (node (lf 105563922071704) (lf 119860459298954) (lf 13577380161132188991536) (lf 131951059927056)) (node (lf 131403384971431) (lf 14832836821) (lf 2072701) (lf 1917034)))) (node (node (node (node (lf 11208302727) (lf 133056342933606) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 122609976631447) (lf 1056893)) (node (lf 86321931657363) (lf 94300641436780481642561560) (lf 14967062742) (lf 3359035)) (node (lf 837755303000948874) (lf 106115489988768) (lf 131407546245347) (lf 3244397)) (node (lf 126456052433063) (lf 5436448785) (lf 134706483716307) (lf 1277980))) (node (node (lf 352267) (lf 11289668611578937106450) (lf 8120901705) (lf 3350935)) (node (lf 47832446984199) (lf 1414163272302936090) (lf 57731273482279) (lf 3178821)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 68726792478797) (lf 3424633)) (node (lf 1342130966965346314) (lf 63227623530515) (lf 13724918087124272185396) (lf 119858981978166))) (node (node (lf 10537279629) (lf 7852236853) (lf 50033349713947) (lf 3440927)) (node (lf 119307280507029) (lf 68723570860085) (lf 1071984270166999238) (lf 3277139)) (node (lf 35736342732825) (lf 15638012041) (lf 16175194343) (lf 3539327)) (node (lf 1450125) (lf 981902380739747986) (lf 13872528070710125199416) (lf 1572928))) (node (node (lf 1204243) (lf 101167352037526) (lf 999920078253801626) (lf 3359023)) (node (lf 6107144219) (lf 139101174472861) (lf 132506789404873) (lf 3514795)) (node (lf 19596214312) (lf 5436448843) (lf 132507192074417) (lf 85772107743256)) (node (lf 130853696299178) (lf 14832803989) (lf 1711438235534458940) (lf 2064508))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 48934106488855) (lf 139104597410012)) (node (lf 5570256915) (lf 35737953558569) (lf 139103053766861) (lf 3309875)) (node (lf 6107127819) (lf 35738222010401) (lf 136355080093896) (lf 3424615)) (node (lf 30239724199943) (lf 14027432139) (lf 1085498367919390896) (lf 117657945423896))) (node (node (node (lf 891803995751907463) (lf 136355146301546) (lf 891803995751907463) (lf 891803995751907463)) (lf 132504104607889) (lf 999917878962077846) (lf 1056881)) (node (lf 1677910035) (lf 105565532897432) (lf 1585337443484827680) (lf 3277117)) (node (lf 1286173) (lf 1679561) (lf 130307900137643) (lf 3457393)) (node (lf 7046766631) (lf 12396716465226405969936) (lf 134156727894194) (lf 131951865233436))) (node (node (lf 11476770955) (lf 133602945163411) (lf 136903762043093) (lf 3383707)) (node (lf 118207768879239) (lf 102816351084699) (lf 1612345298024710182) (lf 3162439)) (node (lf 157232310468630) (lf 5973352521) (lf 139104396091627) (lf 3391869)) (node (lf 15772115115) (lf 12470404365078758055954) (lf 139104664576213) (lf 138550679928886))) (node (node (lf 385035) (lf 30239992635415) (lf 122610379350227) (lf 3195173)) (node (lf 119309428072601) (lf 11658630518499585720348) (lf 1908841) (lf 3490135)) (node (lf 4362346521) (lf 1486237360156401674) (lf 1080995317913796782) (lf 102264245534736)) (node (lf 1062952877965000844) (lf 7852466261) (lf 136905641107641) (lf 131954281152576)))) (node (node (node (node (lf 1105927) (lf 128657491050586) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 1540278906820018198) (lf 1139544861982818492)) (node (lf 10403111059) (lf 66524279136281) (lf 139103053652125) (lf 3424567)) (node (lf 102814874558611) (lf 11806492703664571285536) (lf 59930565173291) (lf 3211625)) (node (lf 10847144907794660253702) (lf 14832771277) (lf 64329148555347) (lf 131951596797976))) (node (node (node (lf 109960827576454) (lf 138554572243056) (lf 109960827576454) (lf 109960827576454)) (lf 63225610018867) (lf 5973401673) (lf 3187075)) (node (lf 47832447000599) (lf 1531963) (lf 194621209362531) (lf 3375425)) (node (lf 121508719730843) (lf 1630279) (lf 1071986469458690250) (lf 3424627)) (node (lf 1400875) (lf 114912656949392) (lf 68727597867123) (lf 105564793733166))) (node (node (lf 13624500363) (lf 133053390676114) (lf 136903762043033) (lf 3211543)) (node (lf 819738705199775878) (lf 846779546229620890) (lf 131407277777095) (lf 3162443)) (node (lf 4362346525) (lf 15638012103) (lf 16980484331) (lf 3539325)) (node (lf 129204361715851) (lf 133605092925651) (lf 138554908754132) (lf 119859250413626))) (node (node (lf 97317584773257) (lf 1396146124410372118) (lf 121510733373595) (lf 3326245)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 66527500755017) (lf 3490139)) (node (lf 106113677893777) (lf 129206375243915) (lf 62129722499121) (lf 119856431841296)) (node (lf 3288719399) (lf 14832804051) (lf 136905573990584) (lf 1753174)))) (node (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 122610110881943) (lf 1949918)) (node (lf 14161240211) (lf 66524816023593) (lf 1135028616763637916) (lf 3178809)) (node (lf 120409073885339) (lf 869298094524989600) (lf 1630362445917470762) (lf 3391851)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 1666395641519816754) (lf 100066027552796))) (node (node (lf 106507) (lf 63225878470707) (lf 8120901717) (lf 3285391)) (node (lf 3691175943) (lf 32439015923739) (lf 16242229475) (lf 3506497)) (node (lf 8117414157133615939732) (lf 1468229558448218118) (lf 1071985919098699946) (lf 3342709)) (node (lf 58827831861259) (lf 50033618231379) (lf 68727329415221) (lf 105565330604086))) (node (node (lf 9731940491) (lf 4094107701) (lf 977398781112287384) (lf 3522845)) (node (lf 1253401) (lf 35738222026781) (lf 131407143526567) (lf 3342667)) (node (lf 4362346513) (lf 14027399305) (lf 16175177933) (lf 3441023)) (node (lf 1400973) (lf 120410953375891) (lf 66528305946681) (lf 133053390143546))) (node (node (lf 936845490254913676) (lf 100617327796375) (lf 120410684874907) (lf 3162411)) (node (lf 1946378259) (lf 139100906021021) (lf 13282196222757367775272) (lf 3408225)) (node (lf 105563922071696) (lf 128656552321162) (lf 13577380161132188794928) (lf 133050571571216)) (node (lf 96768768688294) (lf 16443449557) (lf 1711438235534524524) (lf 1966192)))) (node (node (node (node (lf 13355786375) (lf 136354877866086) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 122609976533143) (lf 8658067521)) (node (lf 117108525703317) (lf 106115288719513) (lf 5973352481) (lf 3391803)) (node (lf 981870491076804746) (lf 106115221553312) (lf 131407546245323) (lf 3309933)) (node (lf 126455515504774) (lf 62127843418129) (lf 134706483716275) (lf 117658213859356))) (node (node (lf 614411) (lf 11289920813158069854226) (lf 5973286937) (lf 3449251)) (node (lf 84023517546404981246148614) (lf 1414162721943142426) (lf 56631493189671) (lf 3195205)) (node (lf 2214813719) (lf 117661167575174) (lf 68727060930637) (lf 3449251)) (node (lf 12550791339) (lf 63228026216531) (lf 13724936101522781667380) (lf 126456051843126))) (node (node (lf 112710479126669) (lf 1499191) (lf 190221619183690) (lf 3473695)) (node (lf 101715631349911) (lf 68723570860061) (lf 1071984270166999206) (lf 3293523)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 16175194287) (lf 83572547584016)) (node (lf 1941681) (lf 1089988771796639890) (lf 13872528070710125068344) (lf 117660629778496))) (node (node (lf 1543675923) (lf 100617260679318) (lf 990912328639266970) (lf 3457327)) (node (lf 50031738724379) (lf 16980091037) (lf 136904835915977) (lf 3539297)) (node (lf 1368103) (lf 7315497035) (lf 132507057856721) (lf 100065759117336)) (node (lf 130853696299174) (lf 16443416725) (lf 139104664527069) (lf 119861129461846))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 47834326425623) (lf 139104597409980)) (node (lf 5570453523) (lf 35737953558553) (lf 121510733389981) (lf 3326259)) (node (lf 6107389979) (lf 35738221944865) (lf 136355549880520) (lf 3457383)) (node (lf 56628540203047) (lf 14832738507) (lf 1085498367650955440) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 1080969475564880016) (lf 999917328870719638) (lf 8657969217)) (node (lf 1677910023) (lf 136352328261814) (lf 1859683) (lf 3309885)) (node (lf 10478020867438799962132) (lf 1745097) (lf 131407411962059) (lf 3482023)) (node (lf 3825606697) (lf 132505178579089) (lf 134156727763122) (lf 133051376877596))) (node (node (lf 13624254603) (lf 133603213598867) (lf 119311441764505) (lf 3244301)) (node (lf 118209782161559) (lf 103366643826858) (lf 131407277777123) (lf 3211591)) (node (lf 1318945) (lf 7047094345) (lf 132507057873101) (lf 3416479)) (node (lf 15771984011) (lf 12470512451469814947858) (lf 139104933028053) (lf 105565599039546))) (node (node (lf 385031) (lf 1396146674501828646) (lf 122610379350219) (lf 3227941)) (node (lf 6789122479188201341064) (lf 11658900734477227950108) (lf 66528037642343) (lf 3342681)) (node (lf 4362346513) (lf 1486246156249423882) (lf 1974385) (lf 105562780467216)) (node (lf 1433647) (lf 5973385237) (lf 136904835801273) (lf 133053792796736)))) (node (node (node (node (lf 188423) (lf 131956025983066) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 122610110882003) (lf 1139544861982818492)) (node (lf 12013723795) (lf 35737953542169) (lf 1135028616763703500) (lf 3473719)) (node (lf 120407060603027) (lf 11806492703664302850080) (lf 59930564976683) (lf 3309929)) (node (lf 10847144912192706764806) (lf 15906513101) (lf 64329148424243) (lf 133051108442136))) (node (node (node (lf 109961364447366) (lf 136355683172466) (lf 109961364447366) (lf 109961364447366)) (lf 63225878454323) (lf 8120901719) (lf 3195139)) (node (lf 3691175955) (lf 33539064487979) (lf 194621209395299) (lf 3408193)) (node (lf 121508719763613) (lf 56630687899719) (lf 1071986469458690218) (lf 3178869)) (node (lf 32438747488267) (lf 131955422757008) (lf 66528306159701) (lf 1425454))) (node (node (lf 909820593553113227) (lf 3825639475) (lf 136903762026649) (lf 3244315)) (node (lf 963853893275631750) (lf 102816283967642) (lf 131407277777063) (lf 3195211)) (node (lf 270365) (lf 13490512009) (lf 15906726093) (lf 3359103)) (node (lf 129205167022219) (lf 118211795902611) (lf 138555110105300) (lf 126456320278586))) (node (node (lf 792721505079361672) (lf 101717107957927) (lf 122610245066955) (lf 3162407)) (node (lf 7969822190145161576584) (lf 139101174472891) (lf 66527500754985) (lf 3539291)) (node (lf 106113677861009) (lf 129207314768011) (lf 62129454063665) (lf 126453501706256)) (node (lf 3154468903) (lf 16443416787) (lf 136904768684216) (lf 1785946)))) (node (node (node (node (lf 4765048839) (lf 128658296356966) (lf 4765048839) (lf 4765048839)) (lf 16174686383) (lf 119311441649815) (lf 8658067577)) (node (lf 14161436819) (lf 66524816023577) (lf 1135028616360984732) (lf 3211577)) (node (lf 120409073868947) (lf 106115490054320) (lf 1630362445917274154) (lf 3457387)) (node (lf 127005875298439) (lf 1712209) (lf 1666395641519685682) (lf 102265050841116))) (node (node (lf 2885787659) (lf 63225610002451) (lf 5973385241) (lf 3293443)) (node (lf 5838659591) (lf 1414163272303001642) (lf 16242262243) (lf 3522881)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 1941613) (lf 3252619)) (node (lf 1342104577880973322) (lf 63227757764691) (lf 68727597867093) (lf 1490998))) (node (node (lf 10537246859) (lf 3825639445) (lf 1117012018828214424) (lf 3359007)) (node (lf 48932092846103) (lf 68723839311931) (lf 127008828350631) (lf 3342673)) (node (lf 270353) (lf 15638143177) (lf 16980484301) (lf 3473791)) (node (lf 1941675) (lf 133605092909203) (lf 66527500640313) (lf 136351925076026))) (node (node (lf 936845490254913672) (lf 101167352135846) (lf 999920078253867210) (lf 3244331)) (node (lf 1946378251) (lf 12953559197) (lf 13282196226605859799080) (lf 3440993)) (node (lf 105563922038928) (lf 128657491845258) (lf 13577380161131920359472) (lf 136349106503696)) (node (lf 1071953480082866342) (lf 14564368533) (lf 14020102025498824900668) (lf 1982578)))) (node (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 12953460881) (lf 999917878962176198) (lf 8658034801)) (node (lf 116558434312338) (lf 136902151184567) (lf 193522637144144) (lf 3506491)) (node (lf 981886983818403986) (lf 630857) (lf 131407546245291) (lf 3342701)) (node (lf 126456052375686) (lf 7583965257) (lf 134706483585203) (lf 119857237147676))) (node (node (lf 2885902347) (lf 11289920815357093109778) (lf 8120901657) (lf 3482023)) (node (lf 100615582834835) (lf 103916399648939) (lf 1612345848116297798) (lf 3227973)) (node (lf 270363) (lf 126457260597382) (lf 1639371844329750604) (lf 3187075)) (node (lf 11745452171) (lf 50033618214931) (lf 13724936103172250435636) (lf 128655075131446))) (node (node (lf 13758603405) (lf 31339772796967) (lf 190221619183642) (lf 3490079)) (node (lf 101715094462601) (lf 35738221977629) (lf 1044962122311188646) (lf 3342675)) (node (lf 4362346525) (lf 1663051) (lf 16040943847) (lf 85771570872336)) (node (lf 1548429) (lf 1089990970819895442) (lf 13872528070709319761976) (lf 119859653066816))) (node (node (lf 3422740499) (lf 1515577) (lf 999919527894007962) (lf 3522863)) (node (lf 3959644179) (lf 1135012671898730652) (lf 136905372803273) (lf 3162467)) (node (lf 30239724216359) (lf 7315529805) (lf 132506789224625) (lf 102264782405656)) (node (lf 130853629149350) (lf 9003002018649834406036) (lf 139104664527037) (lf 126458199326806))))) (node (node (node (node (node (lf 1204363) (lf 138552827412566) (lf 1204363) (lf 1204363)) (lf 62126769446959) (lf 1540279456911474710) (lf 139104597278908)) (node (lf 12013707411) (lf 66524816023607) (lf 139103053766813) (lf 3359031)) (node (lf 50031738707987) (lf 11806492703664571351088) (lf 1925227) (lf 3506535)) (node (lf 56628003266567) (lf 15906480331) (lf 1085497268139327664) (lf 126454038577176))) (node (node (node (lf 110510650499207) (lf 133057014022256) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 1777753) (lf 1056833)) (node (lf 3691192343) (lf 136351858475160) (lf 63229100089443) (lf 3326269)) (node (lf 10478020867438799962124) (lf 1745101) (lf 131407411962027) (lf 3506545)) (node (lf 7046832169) (lf 132505178546321) (lf 133605831098546) (lf 136349911810076))) (node (node (lf 11476885643) (lf 102266796662930) (lf 136903762043081) (lf 3244303)) (node (lf 118209782145171) (lf 103366643826842) (lf 128108608643271) (lf 3293511)) (node (lf 2214830105) (lf 14027399367) (lf 16175177963) (lf 3441021)) (node (lf 102816082649227) (lf 12470512453668838203410) (lf 138555110105330) (lf 1523770))) (node (node (lf 1215997189231296518) (lf 1396146674501828630) (lf 122610379350171) (lf 3260709)) (node (lf 7969714099905612644488) (lf 11658900736126696718364) (lf 62129454243913) (lf 3359067)) (node (lf 88521223381137) (lf 129207314784459) (lf 62129722695761) (lf 1179664)) (node (lf 26941189349415) (lf 7852433429) (lf 136905574121688) (lf 136352327729216)))) (node (node (node (node (lf 319495) (lf 133055537627226) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 119311441748119) (lf 3129472)) (node (lf 14161207443) (lf 66524816023605) (lf 995415378645057692) (lf 3506487)) (node (lf 102814874558603) (lf 106115557171377) (lf 58830516477995) (lf 3342697)) (node (lf 100617059360903) (lf 15906611405) (lf 63228563054643) (lf 136349643374616))) (node (node (node (lf 109961364504713) (lf 138554706460786) (lf 109961364504713) (lf 109961364504713)) (lf 63225475784723) (lf 5973401625) (lf 3227907)) (node (lf 5838659603) (lf 33539064487963) (lf 133606435250403) (lf 3440961)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 1071986469458493610) (lf 3277173)) (node (lf 58827831894059) (lf 131955422724240) (lf 66528306159669) (lf 136351119769646))) (node (node (lf 1207006482650996746) (lf 4094074931) (lf 136903761928345) (lf 3326235)) (node (lf 963870386017198226) (lf 1548349) (lf 128108608413863) (lf 3244363)) (node (lf 4362346521) (lf 14564335817) (lf 139104396091597) (lf 3383707)) (node (lf 1450155) (lf 133605361361107) (lf 2039929) (lf 128655343566906))) (node (node (lf 936836693155217544) (lf 101717107957911) (lf 122610245066907) (lf 3211559)) (node (lf 7969822190145161560200) (lf 12685107357) (lf 66528037642313) (lf 3318163)) (node (lf 88521156264080) (lf 128657491853515) (lf 13577380161132188991568) (lf 128652524994576)) (node (lf 1360113478899417126) (lf 14295916693) (lf 1121530463204868280) (lf 1884262)))) (node (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 122609976631495) (lf 8658067569)) (node (lf 7748434236364146507923) (lf 94300641405253634983526424) (lf 14967070935) (lf 3309881)) (node (lf 120409073868939) (lf 106115490054304) (lf 1630361895557480490) (lf 3178861)) (node (lf 100067236438150) (lf 7583965261) (lf 1666395090623021106) (lf 105563585773596))) (node (node (lf 221195) (lf 63225878437907) (lf 66526426865689) (lf 3326211)) (node (lf 5838921751) (lf 1414163272303001626) (lf 1892455) (lf 3547567)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 68727060930667) (lf 3375481)) (node (lf 1342130966160039946) (lf 63228026200147) (lf 68727597867061) (lf 117659958689846))) (node (node (lf 13758472331) (lf 7852204085) (lf 1794139) (lf 3408159)) (node (lf 101715094462613) (lf 33539064504349) (lf 131407143297191) (lf 3162451)) (node (lf 532513) (lf 14564270217) (lf 16175194347) (lf 3506559)) (node (lf 1548465) (lf 133605361344659) (lf 13872528070710125199448) (lf 138550948364346))) (node (node (lf 7674638256168252833928) (lf 101167352135830) (lf 999920078253867162) (lf 3309867)) (node (lf 3959660571) (lf 16980123837) (lf 136905372803303) (lf 3490145)) (node (lf 434217) (lf 1679437) (lf 132507192074449) (lf 138548129792016)) (node (lf 1071953480082866342) (lf 16443482325) (lf 1711438235534524476) (lf 2031736)))) (node (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 16174817457) (lf 999917878962176150) (lf 1056889)) (node (lf 116558702747794) (lf 136901614297241) (lf 193522637144096) (lf 3522875)) (node (lf 981886983818403978) (lf 696397) (lf 130307900334283) (lf 3285391)) (node (lf 3288670247) (lf 5436416017) (lf 133605898215603) (lf 126454307012636))) (node (node (lf 5033385995) (lf 102816619585683) (lf 66526426767385) (lf 3514795)) (node (lf 118207768879251) (lf 103916399648923) (lf 1612345848116297766) (lf 3293509)) (node (lf 270359) (lf 1646665) (lf 1639378441399517260) (lf 3219847)) (node (lf 15772016811) (lf 63227757748243) (lf 139104933028083) (lf 131953610063926))) (node (node (lf 139271) (lf 31339772796951) (lf 190221619118106) (lf 3522847)) (node (lf 119307817394325) (lf 68723839311925) (lf 1071984270166769830) (lf 3359063)) (node (lf 35736342700049) (lf 58829979623499) (lf 16040943791) (lf 95667175669776)) (node (lf 1941693) (lf 5973385299) (lf 136905641238745) (lf 126456722931776))) (node (node (lf 5570224147) (lf 35737953558581) (lf 139103053766869) (lf 3162419)) (node (lf 6107127827) (lf 1581121) (lf 136355549880550) (lf 3309923)) (node (lf 56628003282983) (lf 5436448781) (lf 1085498367919587536) (lf 105563317338136)) (node (lf 1450033) (lf 1761367) (lf 139104664395965) (lf 128657222615126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xca2419c3d10839 0x1843b64835869e 0x19563a78654906f 0x139441cc43d0f0d) (w 0x20f63a786aa9077 0x20fe414843d0f15 0x1ad2420c1050285 0x20e440d46b58c82)) (q (w 0x210e39d87389073 0xd3c22a48458d5e 0x212625784d8908f 0x19e2425c4490651) (w 0x1cec37a46798e9e 0x13942eb46f58e72 0x202408287cc8e73 0x213e32a86f0909b))) (q (q (w 0x190e321874d0c1d 0x1d32428c74f0e6d 0x215637888538e9e 0x216625188578c1e) (w 0x1db234cc74f0d31 0x19a242dc8170742 0x21760bc86bf0dde 0x18f4382485f8642)) (q (w 0x1cda430c4c30e0b 0x218e307885390a6 0x214434348658e72 0x219e13e827690a3) (w 0x1c82434c3831069 0x183c2ba874d0e9e 0x21b61c9832890d7 0x197a437c6f50bb5)))) (q (q (q (w 0x1cd438c48718c82 0x14fe0bc853f0cca 0x7ba439c1c903f9 0x6ac1644875830a) (w 0x63c13c487781e2 0x81c18648798182 0x21f63ab860e90f7 0x21fe30786410eb1)) (q (w 0xb4c3d1465f8cbe 0x220e05082769103 0x22161d081610945 0x15d2443c0c30845) (w 0x1c8418684a30baa 0x222eac6ab0de2 0x1cf433f4889848a 0x19fe0bc823b0cc2))) (q (q (w 0x17d2445c28704c9 0x223630a85b705b2 0x223e10184f10ae1 0x108a448c0190059) (w 0x1602449c347069e 0x8540fc4895842a 0x108a44cc1bf112f 0x181244dc61309ae)) (q (w 0x1aaa44ec1d103aa 0x150c2bf489f8d32 0x228e0c884da9143 0x1692452c44b0bd9) (w 0x150c29548a78b7e 0x1d0c3a286f29153 0x22b627e85e69157 0x1bda457c2f3058d))))) (q (q (q (q (w 0x22ce35988b18df2 0x18ec34548b58942 0x1a2e42784a08c77 0x22de3a187450d59) (w 0x22e608681110011 0x1bc4373c74f0dcd 0x22f631f869c9177 0x195c34dc7450d35)) (q (w 0x22f645e86ea917f 0x22460c8b90f95 0x231608588c3821e 0x1b9c3a048c19182) (w 0xc5c0eb831a918f 0x1d4e3a9860e9193 0xc6243fc87f0d21 0x232e17b860903b6))) (q (q (w 0x7d2425c4451095 0x18f433d48cd8322 0x233e13e82688cf7 0x47608f80070239) (w 0x9a208fc74f0d0d 0x47c35548d190a2 0x235611382b691a7 0x1b8246bc63f0d1d)) (q (w 0x1d3c36f46e18e76 0x236631d86588dbf 0x7e233ec6410cf9 0x84418c48db837a) (w 0x64413d48dd85ee 0x2386241832891bf 0x238e3db842d0f81 0x1d0a36fc6df0de1)))) (q (q (q (w 0x18fc32e48e58e8a 0x197622585ea8c7f 0x5e434a873f0cc5 0x239e14f82768d2b) (w 0x199c11e86330d01 0x1a0635c83208c67 0x18e60bc86390cd5 0x956190825510b9)) (q (w 0x7f2335c1c703f9 0x21760dd82c504da 0xb12474c5bf0bd5 0x23ae1748315039e) (w 0xb12476c2ed058d 0xc2a477c2c7008e 0xf4c20f48f19166 0x23d60e4852e91e7))) (q (q (w 0x14b247bc5bf0b45 0x6440fd48f9895e 0x1ba247ec21911f7 0x18543f348ff8e8a) (w 0x16fc2f349018c36 0x189c30f87e69207 0x241e30f87c0920b 0xbdc484c21f0631)) (q (w 0x24360c881fc9217 0x243e16a82d30f51 0x183c185883d0e99 0x1302488c2e1107b) (w 0x1a5414b491389ca 0x19ae308866a922b 0x107a48bc61f1035 0x140a1e6c445079a)))))) (q (q (q (q (q (w 0x24662c1858106a2 0x246e3e680f70f3d 0x20a23abc6f90ead 0x9da48ec6230c3e) (w 0x161248fc0bd047e 0x1c8a490c34f06aa 0x14bc25a49238c7a 0x77c29749258092)) (q (w 0x1d3c388492783a2 0xb6c0d782b88e23 0x24ae102830c9253 0x1caa496c1ff03f5) (w 0x44c0b7472b8e76 0x10e021806c925f 0x24c62fb88b70611 0x24ce3dc81851011))) (q (q (w 0xc2249ac1bb03f1 0x227c15b49378d56 0x18a249dc3091273 0x4330893d8e7a) (w 0x6c60d8893f82f2 0x1ca24a0c43d0bb5 0x1aac18547298e8a 0x208c14387e09287)) (q (w 0x18ac3148000928b 0x18ae2d585948c53 0x251e14282870f1d 0x1ebe3ea81af0f5d) (w 0x17da320c6410d3d 0xa2c4a0469f8b56 0x25260c284c29283 0x1d024a5c2d50fb1)))) (q (q (q (w 0x124299494d8d32 0x8242ba494f808e 0x150c29649518742 0x18f631e86b092a7) (w 0x7f2358c5a90c05 0xfdc24749558356 0x18f631e872292af 0xb3c3034959861a)) (q (w 0x150c301495b8b52 0x238623f88e092bb 0xfcc2e4495f88ea 0x258e469826692c3) (w 0x1ac62c885350d61 0x7e238ac7250e29 0x75c0fc496583b6 0x18244b4c1d112cf))) (q (q (w 0x25b62e4860292d7 0x1c4a4b7c233056d 0x25c634487138e8a 0x145a4b9c3ed07b5) (w 0x190415a4975894e 0x25e60c2826492ef 0x18224bdc1ff0b09 0x1cf436b497d87ee)) (q (w 0x1b2a4bfc6b90daf 0x16ac3fc46cb8e7a 0x260e17686069303 0x17e24c2c1ff0ae5) (w 0xa2c3f349878a6e 0x262e1e8847c9313 0x1c0a4c6c5370ae5 0xb6c3cb47038e76))))) (q (q (q (q (w 0x234646885d88e77 0x263e00e80210849 0x7e24c8c3f10651 0x842114993808e) (w 0x265e281857e932b 0x26661f983570651 0xca24cdc22704f5 0x10c42ed499d87d6)) (q (w 0x1f7c25387e08863 0x268628085e6933f 0x1ae24d1c19b04f5 0x1ae61908001127a) (w 0x24f62b0855f0961 0x26961148231127d 0xc5a4d3c5ff0b99 0x12942d149a9854e))) (q (q (w 0x26b6120827a9357 0x12fc13e84e30bd1 0x90416649af84d2 0x26ce17482c89363) (w 0x1fa24dac3f30c05 0x127a4dbc6190c4e 0xc9c24948f191e2 0xe8425144918922)) (q (w 0x1c9e37c87268927 0x11e24dcc3d1083d 0x221a4ddc48306ce 0xfdc2d049bd9096) (w 0x27061e78477137f 0x107a49cc9390615 0x5e24e1c4250692 0xe4403846338c66)))) (q (q (q (w 0x157447c49c58716 0x31c064800891f3 0x2726427849e938f 0x273607889cb8286) (w 0x273e23e838508ed 0x169a4e8c0a90285 0x1d1432b49d38482 0x183c42985da93ab)) (q (w 0x127a4ebc5ab10a7 0x23fc3a849d990ae 0x1864307845b13b7 0x22fe45f82b893bb) (w 0x11dc23a804906e5 0x27860ef860293bf 0x278e30d82e10611 0x165a4f2c59d0b91))) (q (q (w 0x14424f3c5170566 0xd3401649e98a6e 0x13dc2c2434d8036 0x27b60b4831693d7) (w 0x2104374c9d50dd1 0x1ae24eac10508be 0x183a1d9c3bd0766 0x1c9639283bd8eaa)) (q (w 0x1d562c281db0afd 0xca24f7c1bd0011 0x27c649085810aa6 0x127a4f9c0f70285) (w 0x1b4a45dc45d1176 0x41b286370d52 0x27de2a4852a93eb 0x168a37bc7270ded))))))) (q (q (q (q (q (q (w 0xe742b747278482 0x21fc13344e789ce 0x99c46b86e293f3 0x1d3c378849e91af) (w 0x27ee13386878d0e 0x99a4fec65f0285 0x7344d849ff91b2 0x280e21389d89403)) (q (w 0x1d14502c7510c1d 0x1d042f94a078e86 0x1d36307874d0e9e 0x102430787570dc5) (w 0x197e32f88408e9f 0x27623abc6f3093d 0x7542994a09829a 0x283617589ec9417))) (q (q (w 0x1d0e3a187450ea1 0x27b2360c6c10641 0x2dc3a7474585f2 0x37606e806c8e9f) (w 0x1b8a3a8c8b70bf1 0x1d0c2fc46e38df2 0x73444447438c1e 0x28463208758941f)) (q (w 0x278a509c60f0576 0x1a4250ac6fb0d6a 0x7c20f46918d6e 0x58c4ec4a17883a) (w 0x286e14f85ea9433 0x9aa50ec2db056d 0xcf420e4a1f8d22 0x7c13c4a21942e)))) (q (q (q (w 0x1c943914a238042 0x66a392c56f0e47 0x289613a8277003a 0x50a513c5570c25) (w 0x218c2ee4a29816e 0x28ae27284bc90c7 0x181a516c55d0c25 0x1af419049e193c2)) (q (w 0x136c010833a8d7b 0x141426c4a2f89b2 0x28ce27b85e69463 0x9da51ac5bf0c05) (w 0x41415d4a378bc6 0x28ee012806e9473 0x17da51ec5010bd9 0x41422f4a3f8b52))) (q (q (w 0x290e35f83209483 0x9e2522c5cd0b41 0xd9c4af4a47931e 0x130c0d184f49493) (w 0x25fc19041a3897a 0x292e22685ea92ff 0x11d2375c6f90dd5 0x45c23e4a4d87e2)) (q (w 0x2846508860e949f 0x99a528c15113b1 0x155c4cb4a53816e 0xff604d83fc94ab) (w 0x127a23fc47f0c05 0x12c1b84a15942a 0x14f252bc52d0a56 0xc8435f86ef0e36))))) (q (q (q (q (w 0x1afe50882b68a7b 0x1c6e30788550941 0x117242ac2cf0629 0xb1a4edc60f13b6) (w 0x138c2c04a1185d6 0x296e046800894b3 0x12fa52ec4f70afd 0xa141864a5f82f6)) (q (w 0x9dc00e827494c3 0x299614e85ea94c7 0x262a533c087013d 0xfdc4d3498b892e) (w 0x1ce630e8738934f 0x25021e6c0bf0799 0x156c44c49418c3e 0x221631188849133))) (q (q (w 0x124a447c61d111d 0x189c47844938c46 0x244630d891091e3 0x22eac6210ba9) (w 0x18dc00046358c6a 0x18b631680008c6f 0x2317c62f0001 0x19840bc40018c62)) (q (w 0x198633181788c63 0x5e2331c66502f1 0x19a40bc46658cce 0xc8635d832082f3) (w 0x1942307c7590c1d 0x1adc32946518df2 0x199e39e86fc8ca7 0x1922334c73d0d85)))) (q (q (q (w 0x1cf433646498e7a 0x19ce39e86728cdb 0x18b235bc73f0d99 0x1cfc330462d8e7e) (w 0xc8639f83208cc3 0x198a317c7350c5d 0x1cd435e46638e6a 0x638f80008d77)) (q (w 0x1b1a332c71f0cc9 0x1bbc36846bd8dde 0x1b1e37786da8d87 0x290a31ac6ef0c69) (w 0x1aa432746cd8dde 0x1a1635486848c9f 0x18da353c6a90d4d 0xfb44f246378d52))) (q (q (w 0x1b4602389248d53 0x1c6a36dc61913b1 0x3ec50e46ef8c32 0x1bf613782468df3) (w 0x15c42fa83010bb1 0x190c49188e50e6e 0x66a38fc3bd140a 0xb4c18447358032)) (q (w 0x1cfe47f8a048e7b 0x168a3acc38f0b05 0x217a492c3d9012a 0x268a275c4eb09da) (w 0x46a4f2c005011e 0x290e1638a1d808e 0xb34534c1d1058d 0x1aaa536c09314d7)))))) (q (q (q (q (q (w 0x1c8c2b94a6f8c86 0x29ce31a868294e3 0x26fa53ac54f132d 0xfb42d349bf87d6) (w 0x15643094a778b46 0x1074268861294f3 0x29f60ef860694f7 0xc6253fc5c11465)) (q (w 0x1d441854a8185ea 0x2a1604783d89507 0x9e2543c5cd0b49 0x29bc1864a89832a) (w 0xc3442285dc9517 0x2a3e1d885a4951b 0x15543044a91844e 0x2a5615482769527))) (q (q (w 0x1d0a4d5c2271355 0x13dc3aa4a978a6e 0x219e11388669533 0x161429a81ff1505) (w 0x1822541c4f70afe 0x9f442a4a9b85da 0x29c629b8a7090ab 0x2a7607883b108ed)) (q (w 0x29a61208a691361 0x109254fc3d50849 0x281c2fb4aa18672 0x2a9613e83169547) (w 0xc224f1ca6f13c5 0x1ba422e4aa794de 0x164428485f29553 0x1172555c8e508b6)))) (q (q (q (w 0x1be62fb86f90b1a 0x17da556c5470b05 0x14d44c2458d8b1a 0x2abe05089fc930b) (w 0x220a558c0ab080d 0xb3c5534ab3844e 0x2ade366870c956b 0xc6255cc53b10bd)) (q (w 0x2af610f8abb85d2 0x2afe31b86c90665 0x180a560c5c513c1 0xec420f4ac38b8a) (w 0x9f42d485ea958b 0xb5441e4ac78bee 0x1be607d86f89593 0x1172565c29d0bd9))) (q (q (w 0x2544f24acd81f2 0x3c411382c693cb 0x2b4614d89ec959f 0x1822569c32b0849) (w 0x5744784ad585f6 0x2b660eb858295af 0xca24bfc97f0789 0xff256dc4890916)) (q (w 0x1c721fec5c30796 0x8842c14add8c72 0x26d61f889b495bf 0x28c2570c1630611) (w 0x14dc2f94ae3882e 0x107404783dc95cb 0x13e426c4ae78846 0x164a574c3350ab2))))) (q (q (q (q (w 0xec422e4aeb894a 0x2bbe111831895db 0x15fa578c33509b1 0x1602579c34b068e) (w 0x221a57ac58306a2 0x157442448878672 0x2bde11085869093 0x20f257cc4af0a55)) (q (w 0xf2c2d04afb83fe 0x3142114afd8b86 0x2c061c3837295ff 0xf0a581c16b0631) (w 0x2c162c98591010a 0xc6a583c4970c25 0x155c4504b098446 0x2a860648aa09143))) (q (q (w 0x1c3a585cae90651 0xbdc3024b0d8c72 0x2c4619a841c961f 0x22ae2fb88ab093d) (w 0xc24589c8b3093d 0x2c5e4df8a44962b 0x2b9258cc1d10c11 0x4444c54ae58b56)) (q (w 0x2c7653380ea9637 0x2c7e2578a0b15f1 0xd2c26d4b218aba 0xbb41644b2389c2) (w 0x2b5e1698ad6964b 0x12bc57c838514ad 0x2c9e19c842295f3 0x1072594c2490599)))) (q (q (q (w 0x1a2c0a14b2b95e6 0xd3c1aa88a08d17 0x155c2a18b2b165b 0x2cbe2cc86049657) (w 0x734598c10f0591 0x25e04c80969667 0xf6a597cb2f14ad 0x17da59ac4790126)) (q (w 0x2545364b378ba6 0x2ce60e1853294db 0x2cee17481c30591 0x2b9a2b7c53b0add) (w 0x2b12573c325066a 0xec42ca4b3d8142 0x11e25a0c227167f 0x1c0498b4386e6))) (q (q (w 0x214a5a2c9df07b6 0x90413a4b478b52 0x214c4ad83089693 0x1214240832892b7) (w 0x282e505852a9697 0x17dc13e85a90bd1 0x1bcc35a88e50612 0x2a0c1ca84a10df6)) (q (w 0xcdc2114a8389ee 0x2d3e11b8594969b 0x1ca5a8c29d0629 0x840cb4b5383ba) (w 0x9ea5aac4db09b2 0x156454c4b578496 0xcd422384229533 0x2d6e21385ea96b3)))))))) (q (q (q (q (q (q (q (w 0x2d7618489d904fa 0x102a5afc27d0619 0xca25b0c3bf015e 0x110c1944b6389fa) (w 0x13ec5784b65888e 0x2d9e0648b2695e3 0x28be26c8349145d 0x2da6227844d0651)) (q (w 0x282a5b5c2a10635 0xe2c41a4b6d86ba 0x2cd423a483587e2 0x2dbe15085ec966b) (w 0x9e25b8c2d50611 0x3142f68423099e 0x2dd6086847696e7 0x65a5bbc2d50615))) (q (q (w 0x108c26e801d04e2 0x2de617c860884e3 0x9c619a82710bd9 0x18224fbc36713ed) (w 0x2df62a58b7b85e2 0x152430482c10a61 0x9224ddc3671376 0xb145bfc2c90122)) (q (w 0x27dc30889ba9703 0x2e0e2ae84b29377 0x2e1631886730369 0x2e1e3a9872b0b21) (w 0x8fc13d4b89894e 0x10825c6c0c71717 0x17ac13c83ed099e 0x2e3e14f80c50bda)))) (q (q (q (w 0x27f25c8c3b10841 0x152c56a4b9381e2 0x2e560e7858295ab 0x168a306c2fb0c19) (w 0x70c1624a37946e 0x169a5ccc241172f 0x238451a4b9b87ae 0x2e7e2a98af6973b)) (q (w 0x50a5d0c5630c25 0xe1c23a4ba3814e 0x120c51a4ba5871e 0x2a260608a88974f) (w 0xf4424b8ba516c9 0x2eae12082c69753 0x2e9e5b28ba9174d 0x18e253eca7d1469))) (q (q (w 0x1640364ba985be 0x1814179848e975b 0x18125d7c5bf146a 0x24942d04bb18aa2) (w 0x2ece1748314924b 0x11725dac2411449 0xc0654bb78282 0x1be616d86f89773)) (q (w 0x268218ec31d0665 0xd925ddc3250b8a 0x66a5dec6810d96 0x9442de4bbf89ee) (w 0xca2128c5910b2e 0x152c3024bc18b8a 0x2b7e2a38ade9787 0x2d52558c42f1561))))) (q (q (q (q (w 0xca25e2c5ed053e 0x2b0c1944ac19582 0x10bc4ec4ac391c2 0x1bd637a849e978f) (w 0x123a190c3210d89 0x83431c4bc9864a 0x13b40c084be9797 0x2f3e17b8606979b)) (q (w 0x12f25e8c24d0cfd 0x5ac18b4bd38656 0x2f5e14e831697ab 0x2f6636687310b71) (w 0xc625edc3851321 0xf8c5ec4bdd843a 0x45c5004bdf84b2 0xf54063841e97c3))) (q (q (w 0x2f962e085a097c7 0x2f7c2f94be78796 0x26d41944bdf8bf2 0x11425f4c543165a) (w 0xc62228c323064e 0x2fae10f858303be 0x2f124cec3851339 0x165a5e2c61109ee)) (q (w 0xf5c5ba4bed844e 0x2fbe1f483dc96eb 0x2fc626c83551461 0x25b25f9c7370bad) (w 0xc325fac3270a9e 0x1aac25185dd0ada 0x1d4c32188b11086 0xeec203456d90fa)))) (q (q (q (w 0x2fe644482c697ef 0x1b0245ec8bd0571 0x179a11cc2390d0a 0xbdc30446858bf6) (w 0x180c41a85e697f7 0x2ffe32082b897fb 0x32a600c69104d1 0x15442c34c03803a)) (q (w 0x76c3024c05843e 0x30261f985ca980f 0xd542824c0b8bd2 0x16dc2da8ab8981b) (w 0x304607d845c981f 0x304e00e808f0011 0x305631886730371 0x95260bc1c70591))) (q (q (w 0x4940d2837f07ca 0xa543e04255824e 0x30660e482cc87cb 0x17e260dc8b516ed) (w 0x6ac0fc4c1d85b6 0x308621e87c0983f 0x13be27784f11571 0x2c523a8c75116ed)) (q (w 0x18da58ac43d052a 0xc22611c0fd0202 0x17da612c28f05be 0x309e16f830904ae) (w 0x18d2614c2010c61 0xc22615c0ff0206 0x5e2616c2d1051a 0xb4c4a14c2f8402)))))) (q (q (q (q (q (w 0x44c16449438c86 0xfcc1f485a09863 0x30d610d81f89867 0x5960b282051835) (w 0xf6260dc4af1865 0x73c0fe4c3787d2 0x51418c4c3983f6 0x2a161f48a849877)) (q (w 0x14cc296838706e1 0x30fe10e8a80987b 0x21f2620c245058d 0x13945464c438c4e) (w 0x76c3044a8d840e 0xd541944c4583ae 0x12bc2ae8c1b145e 0xb2404882c4988f))) (q (q (w 0x312e1c789969893 0x313609881dd0265 0x261a627c0fb1251 0x253616d8929129a) (w 0x144a628c8e108ed 0x304c2114c538a6a 0x7540fc4c55883a 0x316610a891898af)) (q (w 0x169a62dc3830755 0xd2419e4c5d848e 0xf4c62fc425083e 0x318e1e885a698c3) (w 0x2ca2632c3d118b9 0x64413c4b29838e 0x31a60cb84e098cf 0x2d5a635c3350651)))) (q (q (q (w 0x5fc49f4c6d8336 0xe3c2474c6f830e 0x1642638c6070c0a 0x19cc3184591894e) (w 0xc8619083308ce7 0x7ba639c7290b29 0x8cc1324c758cfa 0x29861038a6098ef)) (q (w 0x108a63cc21f1765 0xad263dc3550696 0x191402741e783ce 0x155c505404f8c5e) (w 0x31f62ff85ca8c8b 0xb1a63fc5ab0bb1 0xfac23c4c8185e2 0xc52641ca4f07b6))) (q (q (w 0xf3c6284c85980e 0xb6415a4c878652 0x9fc49f4c898452 0x266e0bd899a9917) (w 0x202a646c4cf0335 0x14dc2fa4c8f894e 0x324e253880e9923 0x1c9a64ac4a70b25)) (q (w 0x13f42bf4c978b7e 0x146c23686129933 0x152c17886049937 0x168c2d08095048e) (w 0xe1c2994c9d8b7e 0x1843b34c9f8a5a 0x1402651c0711943 0x2dc2034ca586aa))))) (q (q (q (q (w 0x32a60aa8764994f 0x1534655c1c30a61 0x254123832906ce 0x2ac46b8ab0995b) (w 0x235e3da87eb0f02 0x235a558c9790f59 0x89c1e88cad089e 0x17a413e8c330762)) (q (w 0x235e2d185a1194a 0x18ec3f986230ea5 0x157c3da87ef1562 0x235c492840d0c26) (w 0x89c65285e904fa 0x235e61985a30b42 0x32b63e380f70f31 0x32be3e880f70f45))) (q (q (w 0x1034492846d163d 0x30cc2d08a2d0aba 0x2ce412348d791ae 0x155c206892508da) (w 0x25461988d7144e 0x14b246bc5a30b42 0xdc259cc5570a8e 0x14cc658c2c90092)) (q (w 0xca41e7852d03be 0x25412381c3193e 0x32a2659c5a10b46 0x51403b8ca982ae) (w 0x32de65187ac996b 0x326e2d08c9b1249 0x32c265cc6251055 0x32cc1928c9b07a2)))) (q (q (q (w 0x327c299852d03be 0x168404a82470386 0x32843d64c9b8b46 0xd642af8cb69967) (w 0x2ce42ae89a106a2 0x168404a82470386 0x326c46b85e70b46 0x75c65885309977)) (q (w 0xdc2658c1c303b6 0x32ec0f08531008a 0x268419183d11962 0x70c59c8c9b0aba) (w 0x168c2d08095048e 0x11cc1644cb191ae 0x70c0f081dd0a62 0xb240eb8cb69977))) (q (q (w 0x25412381c308e6 0x32fe10387d8997b 0x76c65b4cc18ae2 0x249465d8cbd0a62) (w 0xc941ac83511962 0x326c2af855d1342 0x179c12381c31672 0x168c2d0809511ae)) (q (w 0x14b40ef82c891af 0x32c64bb860e9937 0x18d433b4cbb85aa 0x18444b441b5836a) (w 0x11a41f583dc997b 0x18141fb85c89987 0x156c44b4cc58c12 0x63c060827a912f))))))) (q (q (q (q (q (q (w 0x168c53b85cc998f 0x332e2ad81f49993 0xb22666c6f50bb5 0x9b41524ccf92d2) (w 0x334e591833a99a3 0x2e0266ac4af09c1 0xfac1ec4cd785e2 0x25f64be85c899b3)) (q (w 0xfdc66dc1d50c11 0x156c62c4cdd913a 0x14b266fc55118b3 0x33862af81bf0a96) (w 0x171a667c1bb199d 0xe843f945c792fa 0x338e49e85a292fb 0x33963d3843d0ef1))) (q (q (w 0x339e408843d0f09 0x21b2674cc7b0a05 0x1c042554ceb875e 0x317a677c63919db) (w 0x273c1b94cf187aa 0x63c13d437388fa 0x33d62ae84de99e7 0x1fd267bc249058d)) (q (w 0x16ac4104cf99302 0x1ddc2d5877299f7 0x155c2ac84b099fb 0x34062df860499ff) (w 0x21ca681c4a70f75 0x16a454748738abe 0x107c50b80ca951f 0x341e0c981fa9a0b)))) (q (q (q (w 0xe341a8857b0751 0x3426470848e8af7 0x342e1fb8adb0716 0x76c686c55f1269) (w 0x259e4b382c49a1f 0x17aa688c1bf1671 0x28f2652c5e9194a 0x32942e583f3064a)) (q (w 0x344e30b85f2947b 0xeb61d68323075d 0xeaa1d7c6271515 0x76c0fa43ab864e) (w 0x15c268ac61103aa 0x34661038d1789ca 0xc5268dc2f31861 0xe2c2474d1d85da))) (q (q (w 0x181468586089a3f 0x13dc2ac85809a17 0x348e26481f69a43 0x140a692c0490231) (w 0x349e2c185870ab2 0x1c6a50cc6271431 0x1c4c2894d29872a 0xca2695c1af140a)) (q (w 0x14dc3924d2d874e 0x2d9461b47258c2e 0x30362f28c0c986f 0x2122697c1af0a25) (w 0x17b2424c3550692 0x34c627d8b2304da 0x15c2699c4fb0651 0xa745d947238e46))))) (q (q (q (q (w 0x186430f88309a6b 0x183656d860c9a6f 0x2a2a69cc29d04e9 0x34ee0b18627050a) (w 0x218625388610779 0x1e3a69ec21103f1 0x1e0a69fc42d085e 0x2541254d41887a)) (q (w 0x315c2c04d438b3a 0x35044024d45842a 0x10bc3f54d3f9a7e 0x24326a3c7811a83) (w 0x1584309490d8ac2 0x10741a58a209a93 0x353617b83149a97 0x25a418a4d4f8422))) (q (q (w 0x354e046824a9aa3 0x7ca6aac27904ea 0x157c3094d578356 0x356e0df81f89ab3) (w 0x7e26aec3a10941 0x18640b24d5f8396 0x2e8e0a38ba282cb 0x358620e834b0bd9)) (q (w 0x358e21385ed1a7d 0x359615082eb062d 0x359e36080630c6d 0x31f2542c40f1509) (w 0x24c6614c7d87ee 0x20ce24b88329987 0x297247ac55f11e9 0x5a46b24a5d8ab2)))) (q (q (q (w 0x11fe2e1847e9acb 0x2e7a5bbc61b16ed 0x185c4c64b9f874a 0x1a7e30a869e931b) (w 0x33ca4c3c617130d 0x11141fe4cf38192 0x309630a8c2487fb 0x357a68cc61d1a31)) (q (w 0x189c5704d5f8abe 0x35862238d6095c3 0x21924a6c6171299 0x18544eb48658c3a) (w 0x2e3e2218b8e93af 0x2c52498c61b1261 0x186c6134b158c3e 0x33063118cc0984f))) (q (q (w 0x2a0a38fc6150e3d 0x140684a838ab2 0x188c27340cf819e 0xff624483fc81a3) (w 0x26ea273c61d15c9 0x1c59449bb8906 0x29863128a6095cb 0x2c5257cc55d15f1)) (q (w 0x186c5644b1582c6 0x2ca630d8cba9593 0x2a0a546c6251519 0x191c0334a838c4e) (w 0xa9c5d94cbb8c5e 0x35ae0a687a89ad3 0x4626b6c18f16ad 0x24c26b7c003000a)))))) (q (q (q (q (q (w 0x129c25f4d7185c2 0x35d615383149ae7 0x7ea6bbc55b0c25 0xe0c1b84d7982f6) (w 0x35f619e84229af7 0x35fe2ad81911231 0x169a652c1911949 0x90c4f74d818126)) (q (w 0x361665282789b07 0x14126c3c15b0f2d 0xc626c4c4db1646 0x13944184d8b92d2) (w 0x2c342794d8d903a 0x2c3627b85e889e7 0x22196c32d0765 0xbd418b43b3831e))) (q (q (w 0x2064272882c9b1f 0x364e10887de9b23 0x201a669ccd309c1 0x225a6cac8030b56) (w 0x1bd42ee4d978376 0x36661f6841e8deb 0x17da6cdc08b0235 0xb26cecacd118e)) (q (w 0x87c69a4d9f86b2 0x368e04582c69b43 0x347a6d2c0c504ed 0x332268fc5830b86) (w 0x15443044da78482 0x15442e38bb09b53 0x36b60ea82c49b57 0x6ec0f9826d0589)))) (q (q (q (w 0x2eca6d7c21105d2 0xfb42e54db18422 0x20ac2d588269b67 0x1a8e33286a29b6b) (w 0x312416480490235 0x36e627285d89b6f 0x285a6ddc3d10b41 0x3cc31b4dbd87a2)) (q (w 0x44c23c40f581ea 0x37061b68a4e9b7f 0xb2261ac55b1869 0x2e0c2984dc385de) (w 0x9041624b838a5e 0x371e04582cc9b8b 0x9045a4801d04ed 0x372e5e586c09b93))) (q (q (w 0x181a6e6c1bb03f9 0x2642354c6a91986 0x330e20f84250692 0x137a6e7c46907b1) (w 0x3746258893d0672 0x374e2e283f10bd5 0x14ca6eac2410b95 0x76c6624dd78abe)) (q (w 0x376e0ed852c9bb3 0xc526eec0c704ed 0x281c34f4ddf857a 0x2a3c2fb469f8c2a) (w 0x1bac3a08a8f88ba 0x2b2a6f0c87d0c86 0x10b44ec4de39816 0x17a460485ec9bcb))))) (q (q (q (q (w 0x37a611982669bcf 0x30242e583ed142d 0x37ae24b833a8b97 0x37b6023804b1315) (w 0x16926f7c2a30bd5 0x6ec6244df194da 0x37d624b87ec9be7 0x37de3f781850f69)) (q (w 0xc526fcc0f70f39 0x17a26fdc2f7043e 0xe941944dfd8b7e 0x37e60828df89bff) (w 0x614697897104c9 0x2d524b8c233094e 0xbb41624e018ab2 0xdec1f08ab69c07))) (q (q (w 0x164c1a081a709ea 0x12fc26185170b2e 0x129c0d7897103de 0x1a3438a87050cf6) (w 0x8cc13286890e52 0x155c4a94689830a 0x254e17686048d1b 0x2ec24b8c4f71c01)) (q (w 0x87c6fd85810bc2 0x1eb255bc55105ee 0x328255bcab70ab6 0x29c3c14e0182d6) (w 0xe9c6844783816e 0xe2c18c8ca102d6 0x18142f085c50b0e 0x154417b821f1bf6)))) (q (q (q (w 0x154417b8609156e 0x342630f871a956f 0x1eda702c0f90f29 0x2a63c1877b0152) (w 0x1e0e0c280a70f0d 0x1dba3dbc18518ed 0xd7428a4e0780c2 0x31d43074e098a6a)) (q (w 0x1f040c2881a98eb 0x383603087749c17 0xf444e78cc308ed 0xd544194e0f892e) (w 0xd3c4194e118696 0x185c1de434f868e 0x385605b82689c27 0x385e0f78039127d))) (q (q (w 0x346270cc27d0625 0x26aa4acc20712b2 0x176444584bf0b52 0x26ae421863b0e06) (w 0xc2a68cc1d703e9 0x8c41354e1b840e 0xadc01e81b69c3b 0x95c0bc4e1f856a)) (q (w 0x16a45ad4e218342 0x1afa5adc5f7093e 0x14dc6974e2381ee 0x389e1438a8a9c4b) (w 0x7d2714c2170631 0x3712715c2c504da 0x38be1748e2d8382 0x3676170861b1b39))))))))) (q (q (q (q (q (q (q (q (w 0x107a718c2410b49 0x64468a4e33811a 0x2b8614a8ae09c6b 0x1b322b7c3970add) (w 0x6e271bc4330872 0x2f2c3994e398072 0x176421982590b76 0x7ba71dc3090bba)) (q (w 0xb544c34e399c72 0x14ca71fc7411c7b 0x16246aa4e4186da 0x391637f84aa9c87) (w 0x632723c9c10651 0x62a0c6c1ef001e 0xa0431c40138026 0x71c4b34e498512))) (q (q (w 0x42e08580089c97 0x636318866d0319 0x144a726c2931571 0xb3c4c34e4f8e2a) (w 0x1d0459b89d89ca3 0x24de32189370c86 0x384a729c1010c51 0x183a72ac5371c9e)) (q (w 0x281c2fa4e5797fe 0x396e0ab8aa69cb3 0x387a72ec1ff03f1 0xf62331c6630cea) (w 0x9aa70fc5a714ee 0x143422f4e5f82f6 0x23fc547450d8bf2 0x5a45404a8f91ca)))) (q (q (q (w 0xe8438d4e618422 0x1da63b486171cc7 0x3572732c17b03e5 0x2cc3144e678c2e) (w 0x341a186b89cd3 0xdfc01983e700f6 0x50c24f84a10bee 0x22c43a08127024a)) (q (w 0x1a7434c86510c7e 0x186416d80f7056e 0x1ee10b8b028067 0x49630c81050d15) (w 0x2b6a1bfc97f08b9 0xf9e2a8860915ea 0x2382581c3971b95 0x34fc4294e6b95ea))) (q (q (w 0x6ac0bd8cca9cdb 0x39c6313883c9cdf 0x18c22dec3e10b79 0x184462b466d8cda) (w 0x29f62df8a7c9ce7 0x2cfa73ac1e1026d 0x2640994b3f8b52 0x39e62df86069cef)) (q (w 0x2a2a73dc2330d7d 0x18746dc4e7d83fe 0x3a061038ac89cff 0x2d7630786b516b9) (w 0x12fc261834109e9 0x24841c7832889eb 0xe4403949218b06 0xa240be82649d07))))) (q (q (q (q (w 0x3a1e0a0826a9d0b 0x18c4729c0fd1ca5 0x3a1c0c1817d1d13 0x19043488a131912) (w 0x2b47344e8b8c1e 0x32c60d78cb09cd3 0x165a467c0a1119d 0x12a42dec5930b7a)) (q (w 0x18e43338e8d8e66 0x12bc64e46678c62 0x12a42d78592993b 0x181a37fc6ff02f2) (w 0x18c31a4e8f91c2 0x2541234e9180ca 0x3a363808e8c9d27 0x3a562a185570b05))) (q (q (w 0x5e2490c3f11241 0x12d426e4e979d22 0x4145474cf599ea 0x3a6e10981fa9d33) (w 0x38fa74ec6271cb5 0x235474c4e3f8c86 0x18446ad48d5820a 0x73c0ed852e9d33)) (q (w 0x16142a98b629d3f 0xe946964b638b06 0xad2750cb631a5b 0x2045e84ea3835e) (w 0x2bea5e8c2b9056a 0x28fc5ae4ea58c4e 0x28fe32187410c4e 0x38fa5aec2d50c4e)))) (q (q (q (w 0x129c72a4e3f8c4e 0x2ace55982b69d4f 0x12c2754c4a70b2d 0x342a755c1fb0322) (w 0x3abe2c18ead95ea 0xc32758c2cf1079 0x2f40044e3b9c76 0x39e41aa8ada9d67)) (q (w 0x39f275ac8e91bfa 0x29bc43d4e7d8c4e 0x3ac63138eb094df 0x342a75bc1d11b55) (w 0x3ae674a8af503a2 0x16ea75dc17b0981 0x16ee2ec85dd07c6 0x150256ecadd0a81))) (q (q (w 0xe9c2c24ebd86f6 0x59c09a458589f2 0x3b062a88d209d7f 0x39c2758c2071d61) (w 0x113c2f64ec3840e 0x145a762c29f09f6 0x13d2763ca050e26 0x30ba764c6390e1e)) (q (w 0x6fc4864ecb9d22 0x171428d8b349d9b 0x3b464b481389d9f 0x2941c08035009d) (w 0x49c15c85f90146 0x194c32088e513e6 0xb6c37d86f310e2 0xa1c3c9403581ee)))))) (q (q (q (q (q (w 0x296539823c809f 0xb22093c6db1061 0x2c4c186423d8376 0x194e21687f68703) (w 0x22539c3ff0931 0x7ec0fc818f038e 0x3b4e48f8ca10f5a 0x71c76ac10f1b85)) (q (w 0x3b6603087ac9daf 0x24598c1c71661 0x3b640eb8879123e 0x3b5c0044ed39da6) (w 0x1d7a76bc91f10f2 0x1d7e0b98ed71942 0xe0276bc2ef058d 0x51449a827d03fe))) (q (q (w 0x1eb410283809db7 0x9f44db81451db6 0xbbc42e4381885a 0x370c0e981369db7) (w 0x3b6e76d8ed89dbb 0x127a76ec2ef1db9 0x10b436d4edf8ca6 0x3b8e10989349dc3)) (q (w 0x1f9a772c9b71bc9 0x19340844ee79bca 0x3b843fc464d8c5e 0x7e2774c1450fee) (w 0x240e38eeb8426 0x30ba776c879123e 0x7541644eef8c6a 0x2452779c1df1de3)))) (q (q (q (w 0x1aac3a08201184e 0x34c32189111cb6 0x3bb43d6825b136e 0x3b9441887a705c2) (w 0x2456773814502ce 0x1f9c41889e30f4d 0x1b724f1c27d1dca 0x20c1e381090c9e)) (q (w 0x195c4728b5a8213 0x1eb2327c6550de2 0x5ec0f58b5b83f6 0x2040524eed83fe) (w 0x27f47768e86814b 0x1d843078691016e 0x6ec3d6883d040a 0x3b5c11382ef0592))) (q (q (w 0x3bd64db814502ce 0x59c77bc1bb1965 0x3bd677a82cf0592 0x1b04250837d0be5) (w 0xc3277cc42b0852 0x2e4a77dc2830416 0x3bd43da80b7028a 0x2ea477c4ef5936e)) (q (w 0x2dc4ff8a289df3 0xb9635182e493ff 0x247c00488791965 0x1a8e0b3810f053e) (w 0xa7c2f580df1db9 0x375404d8edc81bf 0x3ba43518ed701be 0x12bc64f40df9dea))))) (q (q (q (q (w 0x3b5e2a6852e8d47 0x1e6276ec27f185d 0xb8451f4ef585c2 0x3bfe13f86309dfb) (w 0x514780cefd0f31 0x37e77480df136e 0x3c0e0ef81d71a41 0x3a8206fc0df0ff1)) (q (w 0x70c76b4f058442 0x280e50185ea9e0f 0x1dc206fc0df0fb1 0x36c46594f0980c2) (w 0x1fe2785c2a102da 0x215c76f4f0d8c32 0x3ba67858ee89dbf 0xaa785c2e9058d))) (q (q (w 0x25f43b34f0f86b2 0x2ecc0e789b29e23 0x3c5610887ac9e27 0x272a06fcee901bd) (w 0x19461549cb81f2 0x4a477b82c89e2f 0x3bde06f8173025a 0x2dc216828713f5)) (q (w 0x27ee3f487c31062 0x59c0a28f010fb1 0x3bde3fc8ef7136e 0x3bdc4fd8ee10fed) (w 0x27ee0a289b7044e 0x3bde0968129058d 0x3bdc248846714d5 0x27ee06f89fb1e03)))) (q (q (q (w 0x280a78cc3f71ba9 0x3c644db8145053e 0x1d7a501c0df13f6 0x1d7e0b389fb1da6) (w 0x21ba769cedb0ee9 0x10b41c0849f19fa 0x59c4db81451da6 0x280c120875f04fa)) (q (w 0x26dc0a28ee713f6 0x51448a43819406 0xe040b989fb136e 0x26dc0a289e31406) (w 0x37c7808a030702 0x1aac49540df9dd2 0xd5422943818c86 0x1d7e2f585e907e2))) (q (q (w 0xf964a383e50ef5 0x21be4a389890efd 0x193248ac1c31671 0x100422e49898106) (w 0xbc447749e38dd6 0x18c734868093f7 0x117422f83df06f2 0x1c6c4ec88ff0686)) (q (w 0x280e07c89fd140a 0xf7c1bc80651acd 0xd0c22e845f0782 0x281438d89d911fe) (w 0x3bb47134cfd81f2 0x3bb41864d678c22 0x36b2769c6110d6a 0x278c4fe4dad85e2))))))) (q (q (q (q (q (q (w 0x24da4f1c9d910fa 0xbcc66d4edb85c2 0x5cc66dcd1b090e 0x278423382c89dcf) (w 0x3ba62df82f103aa 0xbc45bfc1d516fd 0x126430880df1dd2 0xbc46804ee987fe)) (q (w 0x3c6e69480709e03 0x23840e781d30052 0x45417886090592 0x5147748f010492) (w 0x37c1ff84991dce 0x36b406f4ee78c22 0xb1a774cee70c22 0xbc4780c60908ce))) (q (q (w 0xffc24c8ee71dd2 0x3bc2773c61101be 0x3c4442c4ee985e2 0x3c76788871a9de3) (w 0x73c2e28ead16c5 0xbc477482c91762 0xbc46d44ead8c22 0x3ab675684671e3f)) (q (w 0x3c8631386230fc6 0x184406f8ee714e6 0x1a1c6b382689dcf 0x1fdc05b8287085a) (w 0x1f640a286878f6a 0x2c026b3cee7120a 0x11ec291c04b0a46 0x181c73c860912e6)))) (q (q (q (w 0x346c24382f30226 0x17b427187229603 0x15545b447238a6a 0x1c8e14f82070e46) (w 0x1eb43918ead0fe5 0x3040e08a5a8e47 0x2da4194802901d6 0xfdc164809f053e)) (q (w 0x181478084670906 0xa7c48f8b010c12 0x1f6439182f107fe 0xa7c48f8b0102e6) (w 0x37c1ff84991ace 0xffc24c8f210c22 0x3312391c61101be 0x346e16382411dd2))) (q (q (w 0x940384ead85e2 0x172419283a90012 0x7842aa81db1b8a 0x181c48f81d51e3e) (w 0x346c23381170c12 0x5cc30880df05e2 0x184406f872319b6 0x1fba66dcd6714e6)) (q (w 0x1f643fb87f312b2 0x371413684b51b12 0x2df429a81d51b5a 0x346c23386091e3e) (w 0xbc413e89050c22 0x1c8c5398cdb12b3 0x37c0a287ad1ace 0x280c3cc47238c22))))) (q (q (q (q (w 0x514539cdf50f6a 0x346e3d68cdb82ce 0x12626b3c3950d15 0x1eb465089b71a36) (w 0x3b9e24b87ea9a37 0x299a68dc7231a36 0xcf42104ee987f6 0x2dfe5bf8dac9e47)) (q (w 0x3c962c183a5091d 0x2ec42a882210b8a 0x1faa793c6111e3e 0xbc47934f2999b6) (w 0x189c3118f210fc6 0x1822790c1671e52 0x336a793c6111cd6 0xfdc7924cdb920a))) (q (q (w 0x18445d885511e3e 0xb7431c4f258442 0x3c8466d87ea85bb 0x1c8c3d68d1b1966) (w 0x1c8e39187ea99b7 0x2e3c26783dd0841 0x3ba407580250336 0x229412085eb04f2)) (q (w 0x125c6d2844b018a 0x247c65981670e46 0x1fe25c7ccdb053e 0x346e3fb87991db6) (w 0x346a76dc2931751 0x27144ab4d1b920a 0x37143048605039e 0x36946d680e105e2)))) (q (q (q (w 0x1e6467e87f50482 0x59c3d681451bea 0x24140a28d1b092e 0x59c66d8723171e) (w 0x278a070c7d91966 0x32b44fe4723820a 0x27ca4f1c0b712af 0x220e32782271106)) (q (w 0x195434c8ab313e5 0x1a66169830b0d56 0x1a625c7c2270d7d 0x1a6614f8799195a) (w 0x1e6465682d31cad 0x1a6634c8cdb83d2 0x395a68dc2fb1b51 0x7a472b4da9835e))) (q (q (w 0x3c8608282d51592 0x336c41e82d30f31 0x5143e38cb302ce 0x1f6431380e10f5a) (w 0x3a5457a8c5a81c3 0x316e30885430a5e 0x1a7418581e90571 0x2e3c6d24cdb8d66)) (q (w 0x13dc2f64f2984fa 0x1fec05b87b89e57 0x17cc1be853c9e5b 0x31d416788768a7b) (w 0x55c313883d13fa 0x234e4698e1490ef 0x3a1a4c4c989194d 0x27f4348864d0102)))))) (q (q (q (q (q (w 0xaac0ab86270c1e 0x2622326c06300ca 0x26263a989fd0dc2 0x2dc43b8edd1c29) (w 0x329e313860f0d22 0x329c769817d1dfd 0x27f40798e910c52 0x1940ab86270c1e)) (q (w 0xc32653c0b700c6 0x234e0ab862711a6 0xccc2dc8b610c69 0x2ea4364873302f2) (w 0x30a4734826896c3 0xb7c34881eb1e5f 0x189c49b860f1c4e 0x117a798c06302ae))) (q (q (w 0x281438d88ff06f2 0xc2c5b08ef89e67 0x10ac2148eed030a 0x1ad437088e50de2) (w 0x281432189890c9a 0x189c308860f0ea6 0x19405b82ab02ae 0x115c141827f00c6)) (q (w 0x26263fc81230b9e 0x189c3078ed30c99 0x115c4c480b702ae 0x2c02326c7eb0246) (w 0x193417984871cee 0x3bf43fc464d8226 0x26263cc81570c4e 0x1ed43268ca70f31)))) (q (q (q (w 0x12643f580e10f5a 0x55c31387eb0d0e 0x1a1e0e08dc28c9b 0xbc4580c1c10591) (w 0x329e02c813496c3 0x39de00180050235 0x3b407283f514cd 0x3b4e01280c114c6)) (q (w 0x370c02c81cf00d9 0xe5403b4eed804a 0x3bb434380089df3 0x3b7a776c91f0226) (w 0x1fac3138eed053e 0x1fdc4ac8ee49dbf 0x224acced3053e 0x2622769c117022a))) (q (q (w 0x247c0048ed316c2 0x12643f58edf12b2 0x1eb40ab8cb30c9a 0x2d84772498981c2) (w 0x247c00489890fee 0x1fac76f89591da6 0x1eb40ab8cb30c9a 0x1fe24c4c49901c2)) (q (w 0x1fdc2168ead142a 0x3b4c4c4827d053e 0x1fac76f879912b2 0x384659864d0932) (w 0x19360ab86270f5a 0xbbc16481d3025d 0x262621689d692b3 0x285600180050241))))) (q (q (q (q (w 0x1ec2756c04d0011 0x3f46454edf820a 0x396c100806500c6 0x2dc56482d513fa) (w 0x1eb43e387b50ff2 0x19343f581570c4e 0x16e02d81309917 0x2dc5c982fb194d)) (q (w 0x12643da84871942 0x189c3d680e11916 0x17b2645c7eb02ae 0x329e5b4832909fa) (w 0x3b41ca842710b1 0x2406080251476 0x16414f8111021a 0x3bb674087f29dcb))) (q (q (w 0x3bf63e381570f5a 0x3cd6240809b0261 0x329e14f8ca71df9 0x4d40eb8ea11df9) (w 0x3b9479a8ca7090a 0x55c313861100b2 0x38424c87f91966 0x3b2653cc8b0c9a)) (q (w 0x3b141ac8a2504e6 0x17b42f585c50652 0x2a4a750c29f16d2 0x3552762c2fb0916) (w 0xbec7628ea11d6a 0x19340708ca7053e 0x278c3da4c8b9916 0x19343f581570c4e)))) (q (q (q (w 0x1a643e349e39916 0x189c3d68c8b13c6 0x208a326c64d02ae 0x189c4ec46998f5e) (w 0x19343fb842d02ae 0xfc1b2464d8fd6 0xe8c4ee845d0a6e 0x1d34220837d07be)) (q (w 0x1b4c36a86e500d2 0x17ac5d48ca10b52 0xd0c186827d0506 0x1b6c37786eb0d6a) (w 0x189c0698c430c1e 0x1ed422583ff02ae 0x1ebe3d68df50ff2 0xc34141827f05c9))) (q (q (w 0x189c3078a030d6a 0x1ebc2f88df502ae 0x19343da82ab0f5a 0x1ebe0ab8627107a) (w 0xd0c220831f0745 0x1b9436a86db0dde 0x55c3138a3f1752 0x1fe417983e6863f)) (q (w 0x1fcc5018799063e 0x7fc10382050402 0x34c30887b50f5e 0xffc0ab86270f5a) (w 0x1a1a18fc64d1bea 0x1a1e0048441821e 0x247c2f580191dd2 0x9e413b80ed01d2)))))))) (q (q (q (q (q (q (q (w 0x38418f80c5053e 0xcf218fc64d0896 0x1b961b884210006 0x222a18fc31f0fed) (w 0x7ac3d7c2e5049e 0x280c1438e5b1e62 0x1a440ab8e270402 0x278e15586270c1e)) (q (w 0x50451fc07f08b9 0x9e40bd88771c2e 0xc3413e828f0526 0x183c37586b50cfa) (w 0x37d40ab86271886 0x2e6243bc065018a 0x3ccc1d14c8b85e2 0x30bc36a84391856))) (q (q (w 0xb7c5d486db0dde 0x81410381570c4e 0xf9c79243a38402 0x7fc1d187f90c22) (w 0x8143b382070fe6 0x28fc4fe43a3859e 0xa3c6178c2b0c6a 0x189c6218e5b0dd6)) (q (w 0xe8a36acdf502ae 0x18c36a43a380ca 0x1ed443b83a300ca 0xe8e24b8df513c6) (w 0xc7a325c64b0175 0xc7e32687ad0746 0x350c00c8c8d0841 0x36942f5827901da)))) (q (q (q (w 0xc321d1c29f114a 0x39a461486310506 0x189c30789fd0d6a 0x1b56168806302ae) (w 0x21de08287b50f5a 0x3a441858edd0611 0x210432180ad0d56 0x55c3138cdb0c7e)) (q (w 0x1f1c3da8877020a 0x193418f8df50f5a 0x152c17d8d0090ef 0x31422583a293c7) (w 0x193407088770fee 0x41436a40e1863e 0xe8e6fa87c70f6a 0x189c3da82871cb5))) (q (q (w 0x11821d1c7ad0746 0xaec03f81af06ca 0x5e411386c31d22 0xc3413e82931b4a) (w 0x1bac35a864100c6 0x310c30789fd1e66 0xb4408281570c4e 0x3ccc71b89d88dab)) (q (w 0x55c31386d5185e 0xb443d68df5020a 0xc7c07083a30f8e 0x3ca472d46d58c9a) (w 0x1b543e381050c4e 0xc7c07083a31bea 0x81c71340e18c9a 0x184456f431f8c42))))) (q (q (q (q (w 0x193630d8f208747 0x1b5613b80bd1c3d 0x1640e1854703c5 0x2b7e6ea85ea90ef) (w 0x30f2517ca2f1789 0x36b43044c3d8c22 0x329e21685dc991b 0x18d271bc54714ad)) (q (w 0x14dc3f94e5b8072 0x13c3d34ea18fe2 0x3b7614387f6809f 0x5744a14ee58f6a) (w 0x3bf60ae87989287 0x3c8611983bb0b2d 0x31da4a1c6271285 0x168a0f3c23303ce))) (q (q (w 0x28ba749c5a11d26 0x1812517c4f70c22 0x14b2792c2c50b36 0x3843ec4f2983be) (w 0x1a5634a829881c3 0x27e2798c22704d5 0x11ea79bc2271c92 0x283c64f447b8762)) (q (w 0x28bc2258bc4941f 0xed61da86b8945f 0x18225e2c59b0bd1 0xcb42044f3988ca) (w 0x5343cb432d880e 0x28e60d78a38880f 0x3cee081836108c1 0x182279ec16d1941)))) (q (q (q (w 0x3cf418b4f3f891e 0x3d0e1198a389e83 0xc5a7a2c14d0f29 0x1eb40708f3d05ee) (w 0x3d260c28d729e8f 0x32827a5c6230fe5 0x1edc40a4f4d8446 0x1f1a3dbc7cf0f7a)) (q (w 0x1d4c31d818518ee 0x3d0c3dd4f4f8f6a 0x1fd43db8f4f0f9a 0x281434d87530c76) (w 0x3d3e05b8ee68f6f 0x61463b82690f96 0x2dc3f54f518f6a 0x20247a78de89ea7))) (q (q (w 0x1fd47a887cd0f76 0x1ede3a9863b0f6e 0x2dfe1768b7f1989 0x208c41686890fa9) (w 0x3d3e17b8daa8d13 0x188c48b861f0d11 0xa845bf87b7120e 0x1eb40708f4704fa)) (q (w 0x241e25387f08d13 0x22942718917897e 0x1d4c38184570932 0x3d4c1354b7f830a) (w 0x1f3c4058233092e 0x164c11987c69e8f 0x12fc27185e90b52 0x6145bf8f47094e)))))) (q (q (q (q (q (w 0x1d4c39587030c76 0x1e7a5bfc7f50f6a 0x32c416782db13da 0x205440c881d0466) (w 0x27b27a8c7cd0f76 0x1be455187a1059e 0x23fc34d86430e82 0x20942d58f47140a)) (q (w 0x1d4c31d87cf1046 0x8cc7438a128df3 0x1f1c3a9863b035e 0x1fd43da81850df2) (w 0x2dba37ccf5116fe 0x61448b4b7f9816 0x1fbc3da87530e06 0x1eb45bf84e30fea))) (q (q (w 0x2dfe0a68798922f 0x115c24c8a7394e6 0x10b45044c0b941a 0x37d43f587f70f32) (w 0x1be448b8a0d1816 0x1be63d680e10d12 0x245e18c81cf1701 0x1fe2504c2eb02d2)) (q (w 0x29cc3f587f71312 0x9f415087b71412 0x3843d686890df2 0x1a263448f0d0fea) (w 0x1a6c3f88f430f8d 0x1be63da87ad140a 0xc643dbc21d1941 0x32c41678f409313)))) (q (q (q (w 0x9f46f44a098466 0x1ed43f580b71412 0x1d4c31d8df50f8e 0x1be407087ad0fe2) (w 0x28260d58b808df3 0x3cf407082e9122d 0x1fd407087ad0df2 0x245e55b87f68df3)) (q (w 0xa844524a738fe6 0x188c53980e09817 0x20aa539c6f90c3e 0x18643118d37145e) (w 0x1be434484b514e6 0x207c6dc88228d13 0x53450146f9902a 0x1fda501c7b50f32))) (q (q (w 0x3d3418d4a2f8c3e 0x3d061ea842094e7 0x3844c482f701c1 0x1eb40708f3d0f5a) (w 0x5340aa875c9313 0x36b66d68f009e87 0x32ca780c16d0631 0x3d365b58f478446)) (q (w 0x20c43d38c4f1021 0x3a2627c7d51046 0x1eb27a8c419081a 0x313a539c0e114e6) (w 0x281439b869b0bb2 0x31a46f58c4f8c86 0x3a4c12385a9000a 0x9f43d686111992))))) (q (q (q (q (w 0x3d4e05f82469bd7 0x1f1a7aac5a50842 0xec422e8f579bf2 0x12743f684271eaa) (w 0x313c37888ff0b52 0x126413e8643140a 0x1e9c07b8928989f 0x329c494c7d51062)) (q (w 0x281439b869b0fe2 0x313c24b87eb0c86 0xe542718deb098e 0x24642c1858115ea) (w 0x87c18c82f503be 0x18447a68a7304fa 0x262434487ad01c2 0x29ce3d680e11e7a))) (q (q (w 0x34dc79e821f16d5 0x26243d680e114e6 0xc5c0eb8b6a94e7 0x20aa627c0e10542) (w 0x382653c6230c32 0x119c09c4d8f9b1e 0x118c09a4deb825e 0x2641238a8708de)) (q (w 0xc3c0ec8deb0136 0x12640708a811b1e 0x6bc6568e568137 0x329c3d687f10f8e) (w 0x32cc10e8319059e 0x313c34480e10136 0x2a0204dc98914e6 0x280c3f6430f8f6e)))) (q (q (q (w 0x38404d8497061e 0x26245398ca70f5a 0x26e3d680e11e7a 0x1eb407087b71575) (w 0x1eb40708f3d0136 0x31458e8da48137 0x1bec0d78976861f 0x1a260b68b0888df)) (q (w 0xa6c4bbc16d1191 0x1eb465080e10136 0x262606287ea8137 0x27ca501c8c901c1) (w 0x3cf45014a73829a 0x2c260708a038f5a 0x5b41888eb918b5 0x2c7630885431216))) (q (q (w 0x1ed46568e7b0fe9 0x2ce448c84af0f8e 0xa84540854703a2 0x88c18c82cf0c22) (w 0x34dc3d68ca102da 0x26c58482a1163a 0x3cf418c4b0981c2 0xe0c01483a8963b)) (q (w 0x249c0ee807300da 0x26c308816d0632 0x1edc65980e11612 0xc62584c0e10f5a) (w 0xf12627c2eb02d2 0x1edc62743c58dae 0x313e07087ad1612 0x18446db8e9f1639))))))) (q (q (q (q (q (q (w 0x37c3f54b1d8386 0x11c45be8e9f0632 0x2cec58e849708ce 0x26c30882e9189e) (w 0x26e58480e10f5a 0x37e13b8a631d65 0x38404d829b1405 0x3861748bdc8137)) (q (w 0x220e01982db1105 0x280e41587a30fa2 0x1f2c3ce88831025 0x55c0a8877e9107) (w 0x54410e875a94c7 0x8740b74b0982aa 0xc54627c317163b 0x5440a6877898b7))) (q (q (w 0xc54111816e9b1f 0x34fc4ec4deb862e 0x1e0421e87f69d73 0x26c7aac9d91e9b) (w 0xa7462d4f5983ca 0x79404d8f5905ee 0x316e0f2809b1b1e 0x3d6e650816b17b9)) (q (w 0x10f43ea4f5d85f2 0x316e7ae8c5a9ebf 0xc5a7aecf4d093d 0x316c3ec4f619c02) (w 0x347e68f860898b7 0x3d8e3c8843d1061 0x3d627afcf5f0ef9 0x37d43f54f65853a)))) (q (q (q (w 0x1e0465689d09ecf 0x51458483189ed3 0x2c260f2809b1eca 0x351c24f4f619ec2) (w 0x1e6401a87f89ed7 0xc547b08b1c806b 0x79404d8b09062e 0x1e4421788069613)) (q (w 0x26c24b8f6a963b 0x3d9a441c88303ca 0x220c37d88711ed2 0x2c2417a81e50136) (w 0x19403e86369107 0xcc53986c100c6 0x1f1c3cc864f086a 0x280c1cb87f90f02))) (q (q (w 0x12841ca83430b06 0x79404d8611093e 0xd7449387f08c9f 0x41415c845f035e) (w 0x1bc432086e70f8e 0x77c441864f0df6 0xb3c30882f503ae 0x2c241748f591612)) (q (w 0xbd46c7464f9eca 0x2c240f2809b0c9e 0x220e07c87988c9f 0x280e0aa81510eb5) (w 0x1e8a584cea10ff1 0x17e20adc78b02b6 0x17da7acc7f91d42 0x3d8640388051b2a))))) (q (q (q (q (w 0x193e62d864f0fb1 0x316e10e821f1e21 0x175a7b2c16b1191 0x1d4c421874d0ace) (w 0x2f5617c8bd49ed3 0x3dae066808b14d1 0x2e627b6c42f14a1 0x2adc7a74f6f85d2)) (q (w 0xc5417a879a9e9f 0x201c3e4821f0066 0xca42ef8b9e8f37 0x2e7e6b08be71442) (w 0x17344d3832713bd 0xc5417a816f173e 0x36ec1e8821f1192 0x12c451282270f36))) (q (q (w 0x3d723cdca2714f2 0x1c4378802d1ac2 0x1a2c0a183950caa 0x8740298c5f0142) (w 0x4a40b781191ade 0x46623e847501e2 0xdb400480c9148d 0x1fac1e888c90232)) (q (w 0x4665168a250486 0x9e4212802118bd 0x50c4278f5c948f 0x134c2d3484f81e2) (w 0x2f127b9cd391ee3 0x132c41944c5898a 0x135c2124bc59596 0x105426e44d784f2)))) (q (q (q (w 0x2f142ef8273082b 0xf447b984c51b76 0x3dc67b88274978b 0x1252427c84f08f9) (w 0x3dce650816b07e2 0x20cc19a84d11c8d 0xda402489df1ee6 0x3dc452d88c9109e)) (q (w 0x2a8426b80a1178a 0x184c2b187eb07a2 0x2f1617f864f03ca 0x2912723ccad0285) (w 0xfcc5104f739866 0xfdc23a4f75864a 0x33242d285250b9a 0x30cc29284749eef))) (q (q (w 0x35bc19b84551696 0x383c212841f18be 0x184c5168f7704de 0x30cc22a4f7787a2) (w 0x109420f833509a2 0x3dd42e64f7984de 0xc9c1fb89de9eeb 0x4645e24f7b8b9a)) (q (w 0x34c0a88f6d0f36 0x4660f282ff0c9e 0x11523cdc29d1eed 0x2419a8049149a) (w 0x2a847078425083e 0x1694258824304de 0xf443cd8f7b0b42 0x193c08c829d0fd6)))))) (q (q (q (q (q (w 0x4667b680d305fe 0x29942f484470a01 0x21043f6479b853a 0x1bec4388a4d8f8e) (w 0x109c5e2c49f1543 0x291c28080a11596 0x28943cd8d431ac2 0x28b42ab81e5053a)) (q (w 0x4da3cdc2ff0c9e 0x358617a831503b2 0x284550caa11eb9 0x1b9c5db87ec9eef) (w 0x2a865508f5d0de2 0x184c3cd80d30762 0xbfc3278f6d0fd6 0x291a5dbc1510232))) (q (q (w 0x3df617f864f1eee 0x1647ae80350f8d 0x3284034821d00e2 0xd3422a83270752) (w 0x317c212841f066e 0x3df47ba85a504de 0x155c516879b176e 0x3db408c87eb01a6)) (q (w 0xbfc327861302a2 0x66c0018374806b 0x15dc24882790726 0x7740ef840f186e) (w 0xc5453285e905ea 0x29e4512821f1a86 0x1a61ea829d0c26 0x34e454284cd1595)))) (q (q (q (w 0x9e23cdc29d04ee 0x29942f4840f099a 0x1a42b1879b1a86 0x5ba034c29d0c26) (w 0x232418a82f5173e 0x29e467f85a1043e 0x1e6e14e861301a6 0x132e56584cb0839)) (q (w 0x168426585df0829 0x135c7b88273098a 0xa74034879b0ac6 0x34c55040698c26) (w 0x1fac03483b102a2 0x46401a81e51eda 0x137220ac2ff0c9e 0x5ac03944c598f6))) (q (q (w 0x34c7bb84d68997 0x3db43f5803500d2 0x10540f2811902a2 0x1e6e17f864f0c26) (w 0x13442e683f30839 0x1e6c7bc8cc90b4a 0xd4034861301a6 0x193c08c8f6d0fd6)) (q (w 0x1e6e20a81e505fe 0x29141928c331441 0x1a420a879b0962 0x4643f581e5006a) (w 0xd617f864f1eda 0x21421a843b12fd 0x1bc451c845d093e 0x19541bc869b11fe))))) (q (q (q (q (w 0x21044ea81250cae 0x204a034c10502a2 0x3832042c7d7020a 0x29cc6724119887a) (w 0x12c466444159ebe 0x27561c5848c8f37 0x108a550c16b187d 0x2e7e016834d06ae)) (q (w 0x22c00480c90fd5 0x9041748e2f058e 0x369c26984b0976f 0x90413b89ad053a) (w 0xd47b78613176e 0xd67b682ff0c9e 0x193c30984cd1bc5 0xa740f28a2505fe))) (q (q (w 0x273a5dbc0351a72 0x354c5db49cd939a 0x24a44114bb7806a 0x32847b289569253) (w 0x1dda61bc0a102a2 0x1843b9877513ae 0x9f401a8bb70232 0x2a844ab4119986e)) (q (w 0x46608c80a102a2 0x92a5dbc29d1bc5 0x7945df8c37800a 0x28f42668612977f) (w 0x9dc13c8bb7177e 0x2ede17f864f053a 0x1e9a5dfc1e11945 0x354e3ea88310066)))) (q (q (q (w 0x378e41589d7104d 0x38be3fa89d70ff1 0x54408c8bb71ea9 0x209208cc03501a6) (w 0x1b025dbc7d7035e 0x3dc61cb839d086a 0x208c34c8ea71051 0x20b6418882d1036)) (q (w 0x27945ab802118d9 0x328410e8d349eeb 0x328410e8bb29eef 0x9f471787f69ef3) (w 0xd408c8f771ef2 0x378e6f18828806b 0x4640698f771e99 0x2d1c2d14035806a))) (q (q (w 0x245c6fd827d04de 0xbfc327861319fe 0x161c4498d0a8233 0x33a4449c551043e) (w 0x245e55b82f7100a 0xbdc73685a91761 0xbdc4494b47956e 0x184c2ac8ab719d2)) (q (w 0x245c6fd827d168e 0x193c30985590232 0x3db401a8f4f05fe 0x2adc7a6411981a6) (w 0x46601a80d30232 0x32845ea89c91c8d 0xbdc64248938142 0x9dc3f584d71a86)))))))))) (q (q (q (q (q (q (w 0xbfc32786131126 0x26641a7807089af 0x8740298049190e 0x213c4e6841d0b4a) (w 0x318c1e884d1138e 0x2f1248bc0a10c26 0x1fac65089170142 0xa7417f864f04de)) (q (w 0x2bf422a491789ae 0x107c212834909a2 0x18241888bbe9333 0x32824e4c2f71196) (w 0xc8c4e4848f1542 0x226c5cf8455108e 0xf2c1e8827b032a 0x193c309829d1332))) (q (q (w 0xcd4262484785fe 0x181c302838f0652 0x9b42cf8d4305ee 0x1fac4cc83cb108e) (w 0x34c26b829d122e 0x193c3098f6d02a2 0x213a262c03505fe 0x2f141e88c630a4a)) (q (w 0x34c0f285630fd6 0xa7413780a102a2 0x4647b681511126 0xd417f864f0c26) (w 0xbdc5e144d7898a 0x291c423cd430a4b 0x3db40f285630fd6 0xbfc32786130232)))) (q (q (q (w 0x135c13b84c5006a 0x10941a48454909f 0x238456a4893883e 0x109470783491ade) (w 0x226e1e88c5f083e 0xbdc2a58aa11e7d 0x328462a84550646 0x9ec4d180030042)) (q (w 0x193c30985631136 0xf2c42381e505fe 0x7942b184d701a6 0xd417f864f0c26) (w 0x1314427829d0fd6 0x1152423cf6d0232 0x10941a4854b136a 0x158c3f58847083e))) (q (q (w 0x4647b680d303ca 0xd417f864f0c26 0x213c14e84d7098a 0x131627288628693) (w 0x3d3226bc29d1e99 0xd2426b842711d2 0x35521a4c03501a6 0x109c3098acb099a)) (q (w 0x34c26b80d31e9a 0xd2417f864f14a2 0x31c1258a2489af 0x2794125484783ca) (w 0x193c4238277148e 0x1492423c1e505fe 0x2e8417b854b0b8e 0x193c3f58847053a))))) (q (q (q (q (w 0x2892423c1e505fe 0x213e6aa819b186e 0x46401a8f6d108d 0x17221a4c4d70692) (w 0x224a26bc9611b32 0x1fac0ca800914da 0x21c40a180a1135a 0x3374680849f0df6)) (q (w 0x3c417f864f03aa 0x371412082c7008e 0x3dbc2b1484785da 0x2f8c5b380089137) (w 0x211c68084271a7e 0x34c0f2889b03aa 0xbfc327861302a2 0x371412082c7008e))) (q (q (w 0xd2408c8f6d05da 0x330c3034119806a 0x9bc35487eb09ae 0x15540ea82c5164a) (w 0x3ddc6ec8cc51a3a 0x3db417f864f05da 0xd608c80350692 0x21f44588f690939)) (q (w 0xd2608282b68233 0x66a26bc4e512a1 0x5346a946a98042 0x36d464a48478f4e) (w 0x33ea44dc827103e 0x16ac64849178a6e 0x205c40e8819102a 0x26662258b7292a3)))) (q (q (q (w 0x328201ac0350f01 0xd601a829b12ee 0x25de4f988410f39 0x1ca4e4c5370e99) (w 0x10bc40049cd843a 0x261c40649e58f16 0x2b2e2d58864948f 0xb25a3cd8f13b1)) (q (w 0xd4e036807306a6 0x36f2484c2f51211 0x15844514b73892e 0x16162ac85849147) (w 0x21ea5cfc08d1b45 0x185c2b7487b8c4a 0x23ee2b088fa8adf 0x7ea5d0c61d1a2d))) (q (q (w 0x88443b4bbf8c22 0x135e30e84d690ef 0xca5e1c2451be1 0x18645514033829a) (w 0x2f5630c85f6978b 0x389a43bc2ef10ed 0x185c5384c378c42 0x272e0a689ca94e3)) (q (w 0x23521f3c2fb07cd 0x53467e48d58c32 0xeae19283aa990b 0x226e414889b102d) (w 0xf6c1f583271685 0x1ca45554b4386e6 0x90c6924aab91fe 0x321e2d3847708ea)))))) (q (q (q (q (w 0x230e4d98c491185 0x275e43189d71b19 0x27ca618c2eb1861 0x22346774c91828e) (w 0x223629b8e25111e 0xc62447c1e50ac5 0xbb46e28cdd839e 0x1e7c07d880899d3)) (q (w 0x33ee11f800899df 0x276267ec1451d71 0xa6c67e4d17828a 0x6442b08d889adf) (w 0x1f2621687c89b33 0x275e43189d71b21 0x24624e8c0f713a1 0x1eb410c855b18ae))) (q (q (w 0x156447e87ac9b47 0x36f61088a8091fb 0x14b26f8c0350f59 0x275c6f14e278abe) (w 0x378e49e8cc893af 0x1bd2717c0351e29 0x5143e887cd09ca 0x35bc18a46f58faa)) (q (w 0x10b43b44d6f9c5e 0x201e21688068ed3 0x5b40a28d170ed2 0x1da46f288008ed3) (w 0x261c4114769828a 0x1d043b488311052 0x35bc1678cfd0c86 0x1da601a87ad1ab2)))) (q (q (q (w 0xc6a67ec21111f5 0x364c5404d6f8422 0xbfc6b7827d098a 0x2a843ba4d939a7e) (w 0x363c6c9878f110a 0x190c37880350f5a 0x221675c87691a7e 0x5840ad8aa10ee1)) (q (w 0x56e75c88850f16 0x33f40ad829b1add 0x56e01a87ad0ed2 0x29e40ad80351b45) (w 0x297c13a415b82b6 0x1da6272883682c3 0x1da42b889170bb1 0x1da632187370e42))) (q (q (w 0x5625f80150641 0x10dc2ba839b1456 0x36343bb84a7087e 0x20bc412881d0f22) (w 0x1c0c32187210ed2 0x36c46f843218ea6 0xe6c6d78df08737 0x10de6ac8df08737)) (q (w 0x130221fc8391a2d 0x5ec139809515a6 0x1e823b4cd550496 0x261c3e789f305ea) (w 0x13943b482770142 0x190c3a0860f10e2 0x20de16787530e06 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(10,7261360160768925175141195842125895),(25,68723436568605),(26,106115154051119),(33,6494024117452704669832),(39,9150404801458388541468),(45,66498483964537087903039633),(52,21270183516041781505700063800159576086),(61,869298093920854161),(66,1135026965348057115),(75,63475173277808086433841299),(77,14966702233),(82,34456525915544701768908806),(84,117659959230487),(103,117659959230615),(104,1657386792527913033),(110,55919313131750608245760140),(111,828762948696744074),(112,106115422748817),(122,224852074258438),(132,282277532887434866873424109578),(133,842259452384067718),(140,4722929499351305560152),(142,119859250954395),(143,3383607),(146,4612095889977903415318),(147,1135043453592993824),(173,76171477220698975918022784),(176,108205650081585031575036002),(178,4612046342135665254417),(188,27112407080),(198,747746613329252432615714406440),(209,891425031574052344718489616454),(216,32340684347767820887670790),(218,2140029501773875068934),(243,6369444173129812637842476311650351),(284,207996898847108949220239237138),(286,103366643802266),(296,921139219441970303187357958226),(298,47189399185387287729603570768208437274),(312,5050894465311299362994449282572462),(366,1842007985816403997),(370,4575067281746565595164),(391,534855084556336815274632355976),(398,1468229558783762438),(399,4464621008333423632416),(400,1544941102932539462857326175358355351674891338434757394479),(406,6936839127603273488371326264623110),(420,1414180314800414770),(422,13355909257),(423,1094495120404390089),(425,6493974573458757091462),(441,8634076146023963771018),(447,7017996000698670647946072685756434),(448,4722659247634904252433),(461,106115422937216),(465,1085496717779533969),(469,14295900304),(470,16107839632),(471,35737886392352),(473,824254950284607626),(474,284752506234715910802440798214),(478,3473536),(482,14352080346988189212690),(486,999917329071677587),(498,1116992773347090489),(499,1139543212849234077),(510,9335146994218279608473),(515,105563585773601),(522,86447346525261848728248342),(536,113643749955257344492765209),(539,1058467971176259712),(543,9150620976995120447590),(544,12550643851),(552,136354006221005),(567,13023883234188380749871),(573,990912328102002771),(575,1139544312226996437),(584,138553297944732),(585,1585329197147226129),(610,4722911480553876947000),(613,7674714826158816501900),(619,13577348635934461386769),(627,14020088512500852465771),(629,4464585000429071990836),(631,37783396483989687744757812),(633,4427691511731091570728),(634,891425031574052344718489354278),(646,7708172342585058639871938595741722),(657,15906463915),(658,139104597401793),(670,7707632599820903830494030009606216),(671,4575283480918569156648),(694,38690090848689112069111840),(695,1657393389933232205),(701,15906709713),(706,1085494517279621265),(710,114852675792885822152736819),(712,13651113095330943262802),(733,7627107077052457967525339045756980),(734,921139219441970303187357696050),(739,1117027414004564156),(741,9298262528114126676103),(746,124523824041323385426673696),(774,1139544861982654621),(775,3539072),(788,213856219643910),(789,13651153631026661179442),(790,216055242899462),(791,218254266155014),(792,26038665256),(793,4206118886174890459154),(794,222652312666118),(795,224851335921670),(796,27447951400),(797,3449143),(798,3023169),(799,3514655),(800,3547451),(801,3383424),(802,132506923581642),(804,3186967),(805,118477903405421912725274630),(806,4612095881731566329888),(807,1004403330808021039),(808,3514653),(809,16643727447),(810,3383583),(814,1121530462063755417),(815,576510784042172438),(816,26374209576),(817,777458383419313630123598921768),(818,26911080488),(819,7504798598752878648182125481050152),(820,3187015),(821,1004405532986228875),(822,19797540904),(825,20065976360),(828,3383599),(829,3481903),(830,3547439),(831,4206100871776380977170),(832,213310893555784),(834,9335174027911947329752),(835,102814874484870),(836,1085473625417654417),(837,576504734916231190),(838,1139543212648317098),(840,3547447),(842,4427506839406015479832),(844,9150639005139001606187),(845,3416379),(847,68727597850684),(849,8966189605742276354218),(851,3350845),(852,126457193283751),(856,111834973357709642949214290),(858,3547457),(859,3219787),(860,3099395317538511470598),(861,218258695880776),(862,3318087),(863,576493741612089370),(864,224306009833544),(865,3318091),(867,3318099),(869,3187019),(870,222656742391880),(872,8929296118144344219787),(874,601707171445247327774319198361),(875,3187027),(877,8389328928),(879,2892119),(880,3449175),(881,3514711),(882,4665494015986939928317479913848982),(883,3383643),(884,2842911),(885,3514715),(887,8389263392),(890,5030631862444568789457382054248504),(891,3023201),(892,7626800101776696917023053826572344),(894,837771247530205330),(895,1000367381845531653392973578280),(897,3449191),(898,3481959),(904,3383659),(905,3416427),(906,3481963),(909,8590589984),(911,37783396497502685851615297),(913,576510785921441824),(914,563012083009781840),(915,1099011914909311159),(916,3416435),(917,3449203),(922,126455515504777),(924,13872496542763753201752),(925,7084252354570109820987),(926,96718788228419618752167965),(927,2842752),(929,70377133670460),(930,1139516820946133145),(934,70377133736044),(935,576509136654090295),(936,316950432973709794422236250144),(937,3440768),(938,132507124957392),(939,228707009232928),(940,8892402621749313249456),(943,9187577548526832779416),(948,59487861704209433085218647924424900711),(961,8486186851289478258711),(973,9298276039463570030770),(983,51510100155057479684549873304907071516),(987,12953460783),(996,963872582959571002),(1027,1135024762164027481),(1046,5111781311528574073260272069755000),(1049,1094495120471548102),(1050,14832836817),(1051,1483630803427078566512218148766495463801140047939438960672),(1052,1117019161626460249),(1053,8486186887577791701081),(1054,576496490458251296),(1055,1117024659184681049),(1056,1288079525166710806),(1057,3449209),(1058,3088705),(1059,9298276008122253246514),(1060,1094503917571219657),(1061,119311441690777),(1062,1035947773545725979),(1063,8929260061856649109678),(1064,3088695),(1065,576527280542253112),(1066,106114683740217),(1067,2891904),(1068,70374650413088),(1069,1080990364070625361),(1070,8781496958632446058671),(1071,378344154973241384),(1072,4722884455657577693222),(1073,576527279736946744),(1074,544999334170386520),(1075,100615380738099),(1076,119311240405195),(1077,576522881690370096),(1078,71334740879533037279838348),(1079,1116998270905163831),(1080,3547423),(1081,129205167055014),(1082,11142297321521979711530),(1083,1085496715363197073),(1084,828762948495417479),(1085,11806425149669892284448),(1086,3506304),(1087,2547840),(1088,8855139778499468304443),(1089,10469728283),(1091,8523395679932774555783),(1092,1094477525801844870),(1093,11437526296992653131814),(1094,517290349550174368700421426915617247027247),(1095,1080995317913796655),(1096,109962371203209),(1097,74961592138866218084008086),(1098,1085498367919587503),(1099,16174669994),(1100,16175161519),(1101,7505115550093248009750285254524978),(1102,16980541611),(1103,2629947),(1104,1139543212648366288),(1105,1044962122311065775),(1106,1121523864993988761),(1107,1139547611231568050),(1108,9335137999664885547210),(1109,4722929496600647008288),(1110,1121530463808848073),(1111,1139513522008596634),(1112,3514721),(1113,2892097),(1114,176480206848032),(1115,3121473),(1116,120407060603014),(1117,4722776358819750739994),(1118,1562782060006162458),(1119,1292566082363932698),(1120,707150362641645626),(1121,7121289991997579567238),(1122,102814874558598),(1123,3121499),(1124,12953518240),(1125,139102986444960),(1126,8781690611216795689130),(1127,1396217599444312102),(1128,316949224343213723158590046230),(1129,3210026233591258021926),(1130,126042102344546816096698427),(1131,9187577560622870315190),(1132,2547999),(1133,130853696299147),(1134,139101174358176),(1135,1040432131183337622),(1136,139103053766856),(1137,1117010367546597430),(1138,3416445),(1139,1121496924475826326),(1140,1139547611231617208),(1141,106115422945458),(1142,1139516821147631770),(1143,103366643826827),(1144,396352505363431456),(1145,8191340775807120490643),(1146,1062978718233223343),(1147,1139547611231699122),(1148,1094504467595583658),(1149,127005875372207),(1150,1085494516742807598),(1151,3416411),(1152,136352327803005),(1153,1139547611231748312),(1154,16644571265),(1155,128650578813027),(1156,132504104468637),(1157,139104395731104),(1158,127005875364010),(1159,1134992872366907451),(1160,562985690770702365),(1161,13208413754460270542886),(1162,132506923581627),(1163,73148645725928042867335277),(1164,9150670558927857172656),(1165,1035930179346415643),(1166,16644964481),(1167,842274297670213779),(1168,8892402621749917253808),(1169,3481969),(1170,9003105606939157643476),(1171,130857655943357),(1172,777502516148493539412450148399),(1173,96718788228417968880746513),(1174,130853629116465),(1175,8080516165936191045776),(1176,4612208471722317774880),(1177,8486484158686758821927),(1178,130854434504879),(1179,4722929499347882573856),(1180,316932297315501116812438011930),(1181,316932297315501120111107112986),(1182,16040878255),(1183,234209172063862790),(1184,1693419988129865753),(1185,35738087718941),(1186,9150639008432972570679),(1187,1116976274834137143),(1188,13208332681418425950255),(1189,105561505374267),(1190,37783101309035418944249882),(1191,1071985919098314891),(1192,63143441566239147381290725659529494588),(1193,1139544861982597307),(1194,130853629116459),(1195,837755301188075542),(1196,842261101785858196),(1197,6490997537324055928353631408422944),(1198,1139544862318485724),(1199,9335052420824927125704),(1200,136355885498585),(1201,1445686270402904086),(1202,130857789939882),(1203,1071959527598186666),(1204,15973458095),(1205,1139541563447935151),(1206,9335169527061367455956),(1207,11585073225236054728730),(1208,9187564043226314096814),(1209,1103514963975757970),(1210,13355960682153647882282),(1211,10552519480646496944150),(1212,11437445227251558137903),(1213,1085498367650955313),(1214,16106790929),(1215,34457559077345613054541842),(1216,138546586230899),(1217,1139544860908855483),(1218,13577871088677286715472),(1219,1711436585461702716),(1220,100615582834774),(1221,1094495120404332698),(1222,13577366650333239574576),(1223,999917328870465671),(1224,121510599164104),(1225,1071953480082743435),(1226,8191327264455261339783),(1227,74962293218737005958660296),(1228,75264155666690047064072345),(1229,100615380688935),(1230,121510196502728),(1231,8634112159971199967296),(1232,9187577558973267247304),(1233,8486326530506415587462),(1234,2176963526717463412742),(1235,136355885326525),(1236,9150454358654328242328),(1237,69955552220664109067963232467118645286),(1238,1094477526070509718),(1239,7261870236196289693586831184281622),(1240,1094477526070542490),(1241,106115422830746),(1242,139104060383445),(1243,16913006721),(1244,8966117539351138853014),(1245,9335110971468977643707),(1246,8191322754810400415879),(1247,133605831188693),(1248,8966135555399117086874),(1249,999917328870744214),(1250,995408229403074696),(1251,118209782145162),(1252,576529479565713515),(1253,576510785988304918),(1254,936854836103749772),(1255,999919527894032538),(1256,10551929455767185498137),(1257,1094498968359362743),(1258,1135028616763703505),(1259,5111781311528574055189794104475704),(1260,8590655520),(1261,70374851756058),(1262,68725584314442),(1263,8634076146574324023500),(1264,16980541660),(1265,1139547611231772829),(1266,1080981568514555993),(1267,7505387856700126030729720984199195),(1268,13356005721448725102666),(1269,9187564047074940551344),(1270,869298094524833945),(1271,96218744242310),(1272,8892402627797231239344),(1273,1288061931168702486),(1274,3911052058430999183366),(1275,9335124487216131956941),(1276,576491542320398358),(1277,139100771729547),(1278,70370891874326),(1279,3209985700644520198170),(1280,8966176068551893532811),(1281,10201727009),(1282,3408000),(1283,3121280),(1284,1089974476467519531),(1285,130857656139978),(1286,869297544769020057),(1287,601710798849949524908637053062),(1288,869297544366366874),(1289,576493191252230170),(1290,119859250946183),(1291,999917878962176135),(1292,5906112537),(1293,1121530462130856089),(1294,981878737481195666),(1295,1950088878576943126),(1296,8486502191785355919560),(1297,109413756493959),(1298,1035929081647349934),(1299,16175161566),(1300,1288077325875019802),(1301,13208413754460270772294),(1302,15772475614),(1303,2031745),(1304,74962256325246109491986630),(1305,1121530463808970968),(1306,1139547611231781084),(1307,75264598406563314047271062),(1308,11585037213481465954351),(1309,7674566194725924208775),(1310,9298280542513844240568),(1311,1558295500594274323),(1312,190221619118139),(1313,65893393987040003142942866),(1314,9298276039463033012434),(1315,114856808282398597606752316),(1316,76473229060259466683457736),(1317,1121530461929537689),(1318,1288149352677900310),(1319,8191340772507713495179),(1320,8590655513),(1321,1396163716999209010),(1322,74962293209729256948105416),(1323,8781713157805590659276),(1324,1085498367919128681),(1325,98416425255046),(1326,1121528814205984976),(1328,96718234826095207838384153),(1329,12886147105),(1330,1121530462130938039),(1331,116560246309013),(1332,133603213631642),(1333,12550815898),(1334,14161502355),(1335,4722875425365424463904),(1336,563012083009585200),(1337,157234122432534),(1338,626472622171621152804904214728),(1339,133605831123122),(1340,16175128798),(1341,8523418201229513908434),(1342,139104933011676),(1343,9187573055923462799573),(1344,106114684551325),(1345,75264524642054431891226656),(1346,119861331779735),(1347,9298276039462093471922),(1348,1040432681274515591),(1349,576496490189815840),(1350,299615645461891771489036132384),(1351,1032515441575166157706720935962),(1352,134156726722611),(1353,139102986543292),(1354,9150449852305653301398),(1355,576529479364337724),(1356,136905372786896),(1357,1139540462862344379),(1358,999920078252826651),(1359,8966117537150907105427),(1360,12953297041),(1361,70377133735996),(1362,106115489857593),(1363,576496490458316832),(1364,157786026164250),(1365,1032480683002443316612723073106),(1366,1085498367852282032),(1367,83021718093850),(1368,11437765008663691845682),(1369,94907466065759236446699543),(1370,851250702679736352),(1371,139104932995265),(1372,37783101318056363772248104),(1373,106115422879904),(1374,132504104689824),(1375,3763460089243790032902),(1376,1139547609688015048),(1377,9335174027361318961352),(1378,999917878961684563),(1379,114857140314786375599095865),(1380,562985691509030944),(1381,4612231017211802476632),(1382,190221619183645),(1383,103366642786331),(1384,869298094457725081),(1386,139103993299101),(1387,396352505296322589),(1388,1085498367919390909),(1389,139103053611165),(1390,4575296993366718709800),(1391,623997043402050974995499638963),(1392,1441218405574606873),(1393,5030631864864080928439485368787144),(1394,8929066404873044705419),(1395,73148535482366097423524041),(1396,1085494518957662409),(1397,1666456664482406450),(1398,190229672321050),(1399,1085473625686147217),(1400,9187550532427432255689),(1401,1085498367919333575),(1402,1085498367919333552),(1403,1085497268139327633),(1404,8966180598543021744346),(1405,797207507151323168),(1406,1139544311555875029),(1407,8191327264457341984921),(1408,103366643630219),(1409,34155253821948813988233265),(1410,916177787583101432530488442964),(1411,15973703895),(1412,138554573144173),(1413,8892371099301170544844),(1414,1121530463808970936),(1415,139104597409985),(1416,8523395679932775022793),(1417,176480206913568),(1418,66524816048153),(1419,9298276039463033086162),(1420,139104060407979),(1421,8966104026352293486731),(1422,1135024764043100249),(1423,1094505567107211466),(1424,133606435250378),(1425,1071983720075436198),(1426,1139516821147566234),(1427,8523395679932774531207),(1428,562985691509047338),(1429,76473450479736795956920521),(1430,1139543212648243401),(1431,5132051340522759500811255714250940),(1432,846779546028187787),(1433,1058449279075721355),(1434,73148203431966121018425546),(1435,114852675792889121090273337),(1436,132506923581610),(1437,129205569806490),(1438,999917878961135639),(1439,1666466566462398514),(1440,1666447872617250931),(1441,599233709365912283561411625098),(1442,599233709365916789913845137612),(1443,85772108562520),(1444,1094477526137757862),(1445,121510733349021),(1446,8191327264457543041159),(1447,13651113095329265180691),(1448,1121502422705299632),(1449,936852638154358929),(1450,8781695141208057626798),(1451,8929061901822569136274),(1452,9187519002281500024982),(1453,130853696225326),(1454,1121465031054549024),(1455,11806749443478283223072),(1456,139100771532939),(1457,9187564047073665482928),(1458,136903762043084),(1459,8523395679932774801543),(1460,136903761952921),(1461,1121502421899804825),(1462,130857656139851),(1463,1121523865061171353),(1464,96718788498638895130804256),(1465,1094495120471548039),(1466,8966117539901095518355),(1467,11806479192865622065184),(1468,1139540462862344349),(1469,139104060407995),(1470,139103993299131),(1471,1277985),(1472,1089974476467519658),(1473,1090000867967975594),(1474,2140056525022584700938),(1475,576524531696156754),(1476,4722888963655520280658),(1477,842273746773524627),(1478,968376736504135827),(1479,806214706070511642),(1480,972895730300797011),(1481,85220741349398),(1482,1085498367919390891),(1483,129205234262194),(1484,1094503914685292727),(1485,1094498968963268755),(1486,9335174031210750632136),(1487,103366643605651),(1488,13577348635934797389872),(1489,1288059731944095769),(1490,1067475172176052429),(1491,9335174031209609765079),(1492,1842040971433844776),(1493,1094478076094898330),(1494,792721505884709000),(1495,626472924476854018960980017339),(1496,139104597450940),(1497,106115422945456),(1498,8966153550553824026798),(1499,9298212957725321977899),(1500,819738705199775883),(1501,9335174029561080512725),(1502,3911088087781599674378),(1503,122607359090854),(1504,1139547611365736648),(1505,134156727574675),(1506,8389558332),(1507,70374582911001),(1508,995415378108162204),(1509,1842034374364004401),(1510,13208413748962376736809),(1511,139104597278913),(1512,777460801270952862130995806248),(1513,1612398074985767010),(1514,208915598835772),(1515,1121502422705299616),(1516,36272091640008665385730100),(1517,121510599155912),(1518,106115489857681),(1519,7707632599821051413454918787891272),(1520,8966176086144348250251),(1521,8966117537701804040339),(1522,1121529913046376658),(1523,1121529913046393045),(1524,1139543212648243404),(1525,1085498366040219808),(1526,1666430276136091730),(1527,1089990971155439762),(1528,74962256325246109492125894),(1529,15200693644017212915800),(1530,9335169527061703000269),(1531,12618090910408166268950),(1532,8965964399367460831366),(1533,139104060408001),(1534,9335174031760506552529),(1535,1950091627960025114),(1536,1950089428668301334),(1537,819746951604134034),(1538,1139543212446843073),(1539,139104597016753),(1540,138554908754137),(1541,1121523864994062489),(1542,131957033476281),(1543,37783396502006285545832488),(1544,1558295504352665629),(1545,116009685147786),(1546,3910970980995000762378),(1547,846779546028163211),(1548,1058448728716075162),(1549,1094503917571219669),(1550,14020102025498287628317),(1551,130853696299051),(1552,1116992769119141913),(1553,224854087524358),(1554,11806479223652350337056),(1555,14020966716623857033248),(1556,1747432393037717551),(1557,222657211752454),(1558,96718788228419618550841369),(1559,1819489987075645487),(1560,986394433816969373),(1561,133605831155925),(1562,132502896590993),(1563,544971292731113504),(1564,15973343398),(1565,106115489988641),(1566,8670987650769452613770),(1567,106113610784913),(1568,1094478076094660755),(1569,3506241),(1570,16980345009),(1571,8966176092743431536844),(1572,103366643761299),(1573,614091106047866526267778638024),(1574,990879889489084564),(1575,7121289990348781879448),(1576,9335052420824927109274),(1577,1630433364417462314),(1578,8191327264457341853834),(1579,130857789948079),(1580,1117025214578606255),(1581,12953460817),(1582,8966135548799832473746),(1583,8486502191235264069766),(1584,69521425968616430548181126),(1585,1094498968963571890),(1586,73450582456316567458594962),(1587,1040432681274695830),(1588,71939609680754869359984774),(1589,1040449725651321031),(1590,599232499111764944048062873734),(1591,3800263492205931544586),(1592,9335151499467107565724),(1593,1878064824006098994),(1594,576487143736950822),(1595,11437499272096421175334),(1596,132504104689848),(1597,1049460773398061206),(1598,134706416558269),(1599,113643749973274493660758072),(1600,139100771729562),(1601,4908892835657731691631724427624587),(1602,576523980329312285),(1603,4929185149688613447311567464358044),(1604,11585118260682304167978),(1605,1139544312159625399),(1606,1139531664621789362),(1607,8634058074443668545626),(1608,1288061930967343126),(1609,8929205975224974860378),(1610,13651113095330943262770),(1611,9335174031210079281335),(1612,9187564047075276095689),(1613,8781708649255543324826),(1614,9335174031210683621558),(1615,1071985919098724522),(1616,1179695),(1617,936845488912662575),(1618,75264635363083714307678375),(1619,16913399937),(1620,12886081569),(1621,1062978719843958971),(1622,12483526683),(1623,1080966175620202523),(1624,4722848401019082522671),(1625,1425552),(1626,7674710322558048206881),(1627,936845491194396808),(1628,1135039056150757441),(1629,207175479537516550),(1630,14966825135),(1631,105560699969583),(1632,13577668391508340703279),(1633,8191349782456284315798),(1634,1139547061408858300),(1635,824256600088977543),(1636,1135043461848514738),(1637,1085464278964977830),(1638,4722911482202137493536),(1639,130854434496666),(1640,1116998273120755879),(1641,8781690634858845749382),(1642,8966189605742276296870),(1643,1139543759182545066),(1644,995415378779332754),(1645,1059715361652860161445872271386),(1646,106115489947808),(1647,1139547061341700271),(1648,139103993348271),(1649,1099011915781652655),(1650,1116978479696125980),(1651,1117012564556595289),(1652,9335146982121907085472),(1653,594282553597862061690189906060),(1654,224308023312483),(1655,8486484144393913065499),(1656,73450730043779953600913542),(1657,968374537145409671),(1658,1089998668676251814),(1659,8929070911221920907410),(1660,138554706436213),(1661,842273747645841542),(1663,16175194339),(1664,1139547611231781052),(1665,8486321992267675230262),(1666,67103352950441142543122578),(1667,1071983716719779975),(1668,8120827936),(1669,1139540462124204220),(1670,129205167063215),(1671,130307900006575),(1672,132506923581615),(1673,1711436585663078508),(1674,130307094601894),(1675,10805575768),(1676,1071960626908446886),(1677,139104395952285),(1678,1139516821147680944),(1679,42041805158762564794876508823872733340),(1680,1121528814205984944),(1681,71939683490265104851001514),(1682,914332989407846546),(1683,9150670557826466250928),(1684,14026801184),(1685,4722852930459850465327),(1686,132505379938449),(1687,13355929156955920621615),(1688,616566079173800141666003640499),(1689,1121524415823773900),(1690,1121502422638190768),(1691,16913465473),(1692,1121502422369714342),(1693,35737819283481),(1694,130854837149866),(1695,136353804386393),(1696,14362026009),(1697,134704335896755),(1698,132507124957359),(1699,14362542169),(1700,15503966383),(1701,8597218688323234226386),(1702,139101174431920),(1703,139101174431919),(1704,1071962826535731375),(1705,76171477058537498595442720),(1706,1089973376754573478),(1707,96768768655403),(1708,15772401839),(1709,130857655730351),(1710,1585337445162156049),(1711,129204428857483),(1712,8117436688325892325524),(1713,1044952773643403353),(1714,1121502422637977753),(1715,941322693012307990),(1716,9150454358104572559512),(1717,138548935098401),(1718,73146875099735434166681735),(1719,106115221545120),(1720,4612208471722049142813),(1721,13208386729564038815782),(1722,9150454358654328373400),(1723,16175055023),(1724,130853696299047),(1725,119860794843274),(1726,69521425955105635021537414),(1727,74962293209700666021634215),(1728,1094498966211616915),(1729,8965941876972687024262),(1730,75264635363083714307678358),(1731,864776894657339417),(1732,9150666055327894225062),(1733,1071962825998852256),(1734,9298276032309361516649),(1735,10470228001),(1736,9150675058121249792105),(1738,9298249001915302977622),(1739,16174768303),(1740,9150666051479267631279),(1741,981870491076845706),(1742,4612208486017445404701),(1743,128103306305670),(1744,1121528811319943351),(1746,968375087236792473),(1747,9298276039463032807607),(1748,4722848401019082498074),(1749,1139547061408899260),(1750,9335056924423077978290),(1752,106115422945455),(1753,138554908754131),(1754,9298249016208954138736),(1755,8043694750228364476572),(1756,113643749955257346237980728),(1757,1099011914909573335),(1758,106114617442461),(1759,8191345281055143190685),(1760,8670969634171383144587),(1761,102815746990234),(1762,1094478076094898346),(1763,842270998262898835),(1764,1094477526137757831),(1765,34155253799430815851380785),(1766,130854434496678),(1767,8154424767462272884882),(1768,70730720759141332610760839),(1769,1139547609755197624),(1770,9298262511619103187123),(1771,1058470170803429546),(1772,1139547061408465073),(1773,1071985919098495146),(1774,968375087236792467),(1775,7121285486749288890539),(1776,73448811159008440851333146),(1777,9298276039463905149103),(1778,70376865062944),(1779,1135044011537268920),(1780,11437499272096421175318),(1781,8892199941622528704664),(1782,1094495120404078731),(1783,9187577545776577298584),(1784,106115154428032),(1785,103366643802259),(1786,14967038042),(1787,126456051392551),(1788,119857236893723),(1789,139104395731128),(1790,1139547611231748280),(1791,1085484072456224913),(1792,106113677893679),(1793,1139516821147631786),(1794,837755298705260571),(1795,128652524994607),(1796,1630433370859986986),(1797,9150620988537844391975),(1798,136349106503727),(1799,1094495120403939478),(1800,1094502817254269129),(1801,28455182449),(1802,1396163716999208998),(1803,747731501535123798469728419846),(1804,869298093987987513),(1805,96718788444595699669393440),(1806,11437247068317056942099),(1807,8966135553199758000274),(1808,222109201014823),(1809,576493741612089373),(1810,109412398870107956040917039),(1811,1062978719843737770),(1812,869298093920878737),(1813,589316285113278448538756702378),(1814,1094478076094898315),(1815,106115154452608),(1816,1099011913835569335),(1817,8191327264458147258515),(1818,1067480120246591663),(1819,8892402629447102709964),(1820,91284894117785883143168038),(1821,511837851565378320655200560388488923906080),(1822,14020088508102268690491),(1823,563012083009462331),(1824,8781708649257690808459),(1825,837770698042949747),(1826,222109000056931),(1827,1288131758478589974),(1828,224858248519735),(1829,1071959527598186635),(1830,2535600816102142037683230346780724),(1831,1914089222441812010),(1832,1711471770639147115),(1833,213858971246598),(1834,563012083009732650),(1835,576493741612023834),(1836,576529479565672508),(1837,222653990453254),(1838,130853629149233),(1839,1396207697397170198),(1840,106114617417881),(1841,70376327741457),(1842,96768768688167),(1843,1585335795894714385),(1844,213858702778378),(1845,76473450493255291823153328),(1847,1085464278963937319),(1848,35738154827808),(1849,130307094610095),(1850,8744747586220979339412),(1851,119857237680263),(1852,1139547611231649980),(1853,4722884429816101527578),(1854,97311141593120),(1855,13872496542763753201720),(1856,4612194960923368480800),(1857,8154397742013869195409),(1858,11437526291494759424041),(1859,1396146124410372123),(1860,265740968001757190),(1861,38690238179429178918953002),(1862,8276139231400080858977336694308914),(1863,1139544860841803964),(1864,27179474962),(1865,1099011914909302966),(1866,1139543212648169648),(1867,28590456766482),(1868,129207582982319),(1869,130853629116561),(1870,4362567736),(1871,130857655943345),(1872,131957099831405),(1873,11585037196439035723823),(1874,97311141625888),(1875,4612203994514123972650),(1876,13651108587333000773682),(1877,8781704146205403381935),(1878,7453250302387506217094),(1879,9335137999664952344752),(1880,851242456342454304),(1881,824242854582894726),(1882,9335174031207529119901),(1883,1139547061408899243),(1885,1612380482799722566),(1886,1639378441600868427),(1887,66497856761726133561598092),(1888,1139547611097522352),(1889,508942496047685664),(1890,16980222109),(1891,576519582752784426),(1892,886401340035455312855132602406),(1893,292762566370123794),(1894,129208119910575),(1895,344407132515148118647215148768832901570774),(1896,71939203622680774355091596),(1897,120409073868934),(1898,102815746990219),(1899,1071985917689413802),(1900,1425425),(1901,15089999668772650590265),(1902,136343804387383),(1903,837769592356388891),(1904,68727597621280),(1905,130854434496657),(1906,136351656190009),(1907,14967070806),(1908,134702188167317),(1909,130853629149329),(1910,8855000141072093798432),(1911,19646963250823611354791942),(1912,1080943083996774432),(1913,15906332826),(1914,85770296107069),(1915,995398333932773533),(1916,6493974569610130817105),(1917,96718788228417418722279441),(1918,10469515297),(1919,1747432393373311016),(1920,869298093987930257),(1921,136905372786877),(1922,1121528814340046993),(1923,1071985917689413819),(1924,131951059927087),(1925,106115422896282),(1926,2064513),(1927,128102769434758),(1928,16107307089),(1929,106115422945434),(1930,12953460782),(1931,222657211916315),(1932,9298262516566905512115),(1933,6493907012866672689184),(1934,131951060058144),(1935,139104395952315),(1936,111829881506892948957519927),(1937,69521204589670402100478086),(1938,76473524271219437389439146),(1939,76473450484240945608360112),(1940,1071985919098593450),(1941,1121528813870317752),(1942,981902378725490711),(1943,6287707926264115781526423093952522),(1944,1396214294466838550),(1945,576510785250131994),(1946,66196547657538609962229900),(1947,15090242867004577341462),(1948,9335115473419337556156),(1949,1558304301049856011),(1950,106113677860911),(1952,8966090515553142882451),(1953,10470162465),(1954,102265050841121),(1955,132504104607918),(1956,108203104088588605979025455),(1957,1966209),(1958,16644243545),(1959,139104463233217),(1960,67405547493827958780666004),(1961,7932937721293369974935),(1962,136349643440160),(1963,119859250954267),(1964,14020660535082456449084),(1965,106115489833007),(1966,1585403418477854752),(1967,1116994972370542650),(1968,940910601334199779887436972092),(1969,1135043455740772441),(1970,106115221397649),(1971,14966014038),(1973,73450139590326015885500550),(1974,8590647321),(1975,1094503915020837047),(1976,1837530776347484185),(1977,9298276039463033053394),(1978,599232500034174211926862971030),(1981,76171477324292764410274002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568941,get4 s2568941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254441b869f104d 0x20de16786430e82 0x1d4c381876902c1 0x209440e8d8d094e) (w 0x208a0b0c82f1056 0x58441b8829152e 0xc6c18a8145059e 0x586717815b0736)) (q (w 0x275c10e83210fe5 0x56c1ff82110f5a 0x5840ff829b04fa 0xc84108882c8643) (w 0x10f43c643218736 0x1cdc2ec89d70b56 0xa6c2728f630c86 0x20fc0b0827d13ae))) (q (q (w 0xa6c13e89d71072 0x514731416182c2 0xbd455083190eea 0x1d0429b8c1d0f4e) (w 0x20a43ea88230c86 0xe6c19081611062 0xc86728831482c3 0x1da629b8ba103fe)) (q (w 0x20b66d282271c45 0x2aca41bcf6313b1 0x1e44442cc9101ee 0x183c3208871105a) (w 0x1ea40b48836905b 0xc540a282cf105a 0x20b63eb82110636 0x183c32088711109)))) (q (q (q (w 0x36941138032906f 0x124a019c8370f12 0x5ac3c4876f087a 0xb3c01987a102d2) (w 0x84418d8315028a 0x1eb441687690f9e 0x1bc43908741006a 0xce1cd815b0c86)) (q (w 0xc842c4888d1e29 0x190c49187150e82 0x20743e688151c26 0xce0b0839b0066) (w 0x20fc38d816d1e21 0x38bc18d814513b2 0x3d7c37a40338066 0x17e2190c29b04fa))) (q (q (w 0x38bc1908319059e 0xc861cd80330a6e 0x1d1c421843d0bb9 0x9f41cd877d0642) (w 0xc8627280330536 0x5ac21e83a10eb5 0x124c60e8ce48927 0xc62249c7250a6e)) (q (w 0x13143a084931ca2 0xa6c13e83210c86 0xc862728e2f0066 0xc843c4843d0989) (w 0xc86019829b04fa 0x9f41908f630989 0x2a02190c0330536 0x1d0460e879f087e))))) (q (q (q (q (w 0x1f3440a85370c86 0xa6c1cd8321103a 0x3dea190ce2f0066 0x395a21fcdbb07a2) (w 0x10fc40680fb0a1a 0x1d0440f882b05b6 0x10fe50288ff0c86 0x124e0a2883f1de1)) (q (w 0x124c18c82111db1 0x1e8c17a8aa10ee2 0xa6c19087d1087e 0xe6c258815b0066) (w 0x30743d3403382c2 0x20c40a28e6682b7 0x31d20b0caa10eea 0x1eb434c8e250972))) (q (q (w 0xc640ff82110ae2 0x1d040ad82f502c2 0x190c49187150de2 0x208c29b87d51c26) (w 0xcc40d88311052 0x356a019c4370736 0xc520adc55f0422 0xc8617a81618422)) (q (w 0x11d21cdcab91a25 0x3dc15b443787a2 0x37c216dc2db087f 0xce01984939a92) (w 0x2b1225ccb110651 0x2c5c643450d884e 0x35dc6f845dd87a2 0x6ac15a40338066)))) (q (q (q (w 0x10b440046f5859e 0x1f243ea47259052 0x1d6e14d8d4e8e8f 0x37c40198d171a7e) (w 0x1da446e80328ed3 0x345c46e47699be2 0x244a3b8c0331be2 0x9e4400c32b02f6)) (q (w 0x20b6062829b0846 0x130a41bc75b1071 0xec419585971336 0x3d72442c41f0846) (w 0x1d4c4588703105a 0x1fdc0a2842710fa 0xcc6f88769106e 0x1d6c41f47698ee2))) (q (q (w 0x20b43b488dc905b 0x1da60198df10ee2 0x37c23b8c17b1871 0xce019876919be) (w 0xbb418c8ce91bb1 0x20b617b8bdc8ed3 0x3772019c4930065 0x129c4424493847e)) (q (w 0x22361218ddc906f 0x1cdc3c684e518fd 0x10f441c8f63107e 0x224a4a8c9d70c86) (w 0x90c06385a507e6 0x23ca4cdc3d517c6 0xa5454648f3818e 0x1c4028817094bf)))))) (q (q (q (q (q (w 0x2b2c3f24a8180ea 0x32fc0f74a8d8fd2 0x1f7c54687e2952f 0x1e1c565878c951b) (w 0x2a3414a878b0f22 0x34fc019878b93ae 0x1f140b1877c9567 0x2b2e1208de29573)) (q (w 0x2b4e1208a010f35 0x3dac588c19b1359 0x2ace55986131596 0x1fe43c082d515c1) (w 0x190c35587d90f8e 0x2ace0198ab315c3 0x2c5e11f80c71345 0x254438f82531c99))) (q (q (w 0x1e343bf85ab1d86 0x10e47b1883f1076 0x1eb43c5843d0866 0x14dc689483b8066) (w 0x10f47b1883f0f12 0x25443c587410ba6 0x298c41d478b8c86 0x1e2e019878b1ab2)) (q (w 0x2840048b9315a5 0x298c565899b1346 0xcc3c586130482 0xcc570478b9566) (w 0x66c5c5478b8f16 0x25460288ebe9077 0x276241dc0bd1075 0xcc5468ab382ae)))) (q (q (q (w 0x107c5a089a2951b 0x1f6c2d589a3818a 0x217a570c7e90fca 0x21ec12983970526) (w 0x81c5a0cec30baa 0x10cc216842715c2 0x190c35587ad0872 0x1b0260eca050e52)) (q (w 0x13c429d869f1752 0x15d42b98d911b1a 0x109c5704c7f840e 0x126c63f4ae1885a) (w 0x1eb421c8433183a 0x1ca457086430e42 0x1c9224dc033140a 0x126c6da88271346))) (q (q (w 0x109c3c58a050e52 0x139c3f0449b951a 0x2e824d1c7e90fca 0x245c2b788191b96) (w 0x10e421985d10b56 0x1c7e29b871e9033 0x245e3fe87ff09ca 0x1c7e6c8871f1041)) (q (w 0x369413e84e70df1 0xec438f8595044e 0x206448b80c5083e 0x1aac2168427184a) (w 0x190c3a087370e42 0x20da37cca050e52 0x201c412871f818a 0x268c37c881d105e))))) (q (q (q (q (w 0x1d0421380331ab2 0x1c0c50287290c86 0x55c4d146f98ea6 0x1be46ac86430e82) (w 0xec45c446f98066 0x3564062841f103e 0x205c6da88270e4a 0x2a34213849b0df2)) (q (w 0x43c3cb449b8f16 0x55c004814d15a6 0x1be46f289888df3 0x184c5658b111076) (w 0x1be63c580330936 0x10cc32186ab1681 0x1f4a40cc2070872 0x174c2d5830905aa))) (q (q (w 0x9ec04a8b569043 0x15d41ce8c0e922f 0x1c8427288651742 0x2acc3ec49898c86) (w 0x18a2546c0331347 0x11743408187020e 0x1c14375856f1226 0x384c018887d1246)) (q (w 0x1f1400487dd09ca 0x2062083c7df0fd2 0x10cc3d6810702ae 0xcac1d88be30872) (w 0x31420f83d10846 0x2a34213842d0fd6 0xcc3c586f90936 0x9e45e58b5e820f)))) (q (q (q (w 0x244c2b7817b0d82 0x20520c3cc2509ca 0x61a559c7cd1c7a 0x1d043818ab302ae) (w 0x190c3a986ab0e42 0x108c19584390866 0x10b43f580c5084e 0x41c6ac87d90ff2)) (q (w 0xcc3c586f9151a 0xdec0bf885e820f 0x17442db85f90982 0x1d4c5e287410e06) (w 0x10cc3d689dd0c86 0x1f4416a88170872 0x17e428484bc830f 0x2f143a087030ba2))) (q (q (w 0x207c4ee86430ea6 0x203416a81871ab2 0x1f8c41588170fa2 0xec41e8832b020e) (w 0x1fac062841f0846 0x126c5468427085a 0x41e019878b0df2 0x1c9c70f85ff08f1)) (q (w 0xb1c16684b10096 0xbc416441879402 0x17e60dd82cc8937 0x1be60e382f11b89) (w 0x1f620c3c241030d 0x1c0c3478b8066 0x28065318f54830f 0xbc4546ccfb058d))))))) (q (q (q (q (q (q (w 0x1f1c32f87ec9567 0x2d066f287ea9597 0x21f41d886eb08b9 0x20644ec4b5f820a) (w 0x81c32185d49033 0x30760ab87d8981f 0x55c3c588190f59 0x107c3f5478b8f16)) (q (w 0x1fca40cc427085a 0x9cc0f9478b8f16 0x321e0e3849a98ff 0x105605080c50829) (w 0x3147af884119cd 0x9f471d4c918142 0x5ec5ab82790b12 0x1172674c4e51226))) (q (q (w 0x1f344048cfd820a 0x108c1d8832b19d2 0x10b43f58c911032 0x1aac00389d9084e) (w 0x1bac31f86430e6e 0x345e3a9870310fa 0x1e243c684a713cd 0xd741b683b107a2)) (q (w 0x121c4fe847908ee 0x28406284151ebe 0x1ca4389887d0c7e 0xcac67449e7940a) (w 0x1c2f889e70846 0x1c0c32187370d56 0x1fac21e84270ea6 0x345c4ec87ef085a)))) (q (q (q (w 0x321c01987d90be2 0x157c0e58e40990f 0x1e2c64381069a2f 0x1cdc3818ce8990f) (w 0x33a632187530d56 0x21cc4d68c931015 0x244c515817b08ba 0x107c21183b10656)) (q (w 0x109c2168aaf0fd6 0x1d4c375870313b2 0x3c408b87ef10fa 0x108c1958ce89227) (w 0x109c21687eb155e 0x244c3ec87ef13b2 0x1e2c08385f10066 0x244e64380f1000e))) (q (q (w 0x17e2643c3cb0b49 0x245a2fcc009047e 0x2f8c40c84231002 0x10b43f58009018e) (w 0x1d4c38189d9084e 0x1e2c2fc88018fde 0x8fc16645f99226 0x192405d49178392)) (q (w 0x3ccc4fe8681001a 0x10e420f80bb8ff6 0x109c216843d0866 0x3c408a825b13b2) (w 0x24049808b00f2 0x244c40085f91226 0x101e0ab840680f3 0x1f7a2fcc48708ed))))) (q (q (q (q (w 0xcc60e464982ae 0x276203cc0791003 0x279c39249138e4a 0x210440689d9087a) (w 0x1f4443e863f0142 0x13ac28784bc9927 0x1afc15d82d1036e 0x108c230807d0656)) (q (w 0x1b041d886770c6e 0x10e439288190d9a 0x344ec84270866 0x197c0828f33036f) (w 0x1bac01881e5101a 0x1c0c307864110fa 0x1f8c5b087d10ea6 0x345c40f450f8066))) (q (q (w 0x12cc4138885094e 0x276421387251c1e 0x1c0c5b08c930a1e 0x205c50287530e52) (w 0x2ace55981068a1f 0x3ccc230803b1779 0xf4c253880d020a 0x209c40c88850762)) (q (w 0x20fc3928be31d66 0x276421384330872 0x1d4c37587290e06 0x1f44004887d140a) (w 0x1e2c083850f1566 0x20da287c079102e 0x1ca438180a1084e 0x1d4c4fe89d9103e)))) (q (q (q (w 0x209c4898dd7140a 0x1e2c08386f90966 0x1240788079102e 0x6da083c50f008e) (w 0x1bac32087030142 0x183c3a989fd1e66 0xcc3f181e510fa 0x3c440687d10062)) (q (w 0xa4c03e893e836f 0xb4c74e86bf051e 0x340db81110f46 0xc408387d113fa) (w 0x205c01987e30f16 0x41e28780f100f2 0x2764213841f0e49 0x41c004808b0126))) (q (q (w 0x396a083c0790a1e 0x41a0dbc179001a 0xcc03c87e302ae 0x9346e540798fee) (w 0x3ccc35f839d07be 0x1c6c608830913b2 0x1aac169894301f6 0x41e43e86eb0c86)) (q (w 0x1e9a287c07f12fd 0x90c5cd478b890e 0x2764286845c904f 0x2b4a286c87d0dd6) (w 0x2842864187830e 0xfa46be483793fa 0x2ce2489c3dd064a 0x37943ed4ab3839a)))))) (q (q (q (q (q (w 0x2ef6216849e9737 0x314a649c8b10fb6 0xdf411c4c538356 0x2aac3a685930782) (w 0x3d844038d9505be 0x1d043a9872b140a 0x1bbc11cc8030c86 0x1ffc2538b61100e)) (q (w 0x10cc21c87fd1006 0x21f464989d9085a 0x61c01982ab04b6 0x61c25980791566) (w 0x2aae6f287fa830f 0x1c7c3d04187830e 0x3e43bc879f0f4a 0x276441b8427087a))) (q (q (w 0x2acc3a987030e56 0x5cc0734ab38966 0x61c55980789927 0x22140628f4c9567) (w 0x1d4c3958703094e 0x16ac29e4ce9884e 0x159467488250e36 0x10e421986430e82)) (q (w 0xfac09b4ce996c2 0x107c1ee83ef05de 0x1e346bec051018a 0x1db26c6c0070ee6) (w 0x363467488391afa 0x2764213843d00c2 0x61c00380790f5a 0x225c03c41879566)))) (q (q (q (w 0x1dfa0c3c187038e 0x61a559c43d15c2 0x27f20c3c079144e 0x71c58880a11106) (w 0x2b4c16382cd05e6 0x61e3f681870482 0x1ff43ff84a70471 0x1c6c21684330872)) (q (w 0x10b4401423993b2 0x8fc640823913b2 0xaac12d8b9b0012 0x220e58b80088473) (w 0x8e2570c3bb1d51 0x289c0c380331106 0x8e603c8d7700f2 0x8e248bc9170011))) (q (q (w 0x220c555423994d2 0x2212555c239030e 0x10b467387fb1d66 0x1c0c39589d9084e) (w 0x245c40584a70ea6 0x61c404880f1556 0x2c543c249178472 0x35dc620883b059e)) (q (w 0x8e43ee8009122e 0x61e03c8033030e 0x1e211cc91318bd 0x3b6c186483b944e) (w 0x1b043668c2f107a 0x1aac61289dd06be 0x414286435f8c86 0x18fc5a08c910f8e))))) (q (q (q (q (w 0x61e4ec818710fa 0x1a32489ca750651 0xa5421849179d6e 0x2aae2a38c5894eb) (w 0x256a5cdcd770f59 0xc224adc6430d56 0x1d0435582d5166e 0x61c3f64b378c86)) (q (w 0x316651387e0830f 0x320a674c1d10d19 0x2a326bec04b000e 0x2e243f04c17982e) (w 0x107c1d88a270fbe 0x10f43ed877f018a 0x16ac4ec8427085a 0x1e401987e50fd2))) (q (q (w 0x2bee57d81f89713 0x2a365468d7d0591 0x17da57dc1c715f5 0x2a346ca8d7d859e) (w 0x190c3a0842d100e 0x209438f8f629b1b 0x174c551881d105e 0x220c58082cf0612)) (q (w 0x1aac381872b1b1a 0x2e240c386430ea6 0x200a38fc9d9084e 0x2bea551c8070d3e) (w 0x1cac4424afb8ab6 0x22442c4a70e06 0xb3c55188f315f6 0x61c03c871f182e)))) (q (q (q (w 0x276421684271712 0x155c5838d8c8e3f 0x61c4ec80790e3e 0x31444287528e3f) (w 0x1f943ed877f18b2 0x1ffa442c4270fbe 0x1c6c25383951d2a 0xa3c61486d7160a)) (q (w 0x1aac39583090ba6 0x20f4321875303fe 0x2a343fe8803059e 0x174e219842d08ae) (w 0x22142e98b611105 0x2764216843d0f5a 0x1e438f81870066 0x18063008e6a8ba7))) (q (q (w 0x174e03c8d770ba5 0x1d4c3958ab313b1 0x1f4c2c887ce8daf 0x20842fb82d50f9a) (w 0x108c2e88bd28b23 0x1e4425380c5170e 0x164440e882f104a 0x1aac213847d0762)) (q (w 0x1cac38186430e82 0x2cdc3e945d18ea6 0x1d0435585908bef 0x16463a9872b0c86) (w 0x20bc5db89751049 0xb547af471f903a 0xec440c80c50d3e 0xd7438f85f70b22)))))))) (q (q (q (q (q (q (q (w 0x10f450287130ba2 0x222c8c42d0fd6 0x1fac479847d06da 0x19122e8c427085a) (w 0x23cc2c8800906da 0x2764213842d0fd6 0x174c36b87ad0966 0x35dc0198079030e)) (q (w 0x279c41c459180f2 0x23cc0048c6d018a 0x121c20a45f7884e 0x10b43f584771032) (w 0x10f42fb87ea8c8b 0x16442e989d9085a 0x164603c8d77030e 0x2d022e9cad30011))) (q (q (w 0x61c2c8847707a2 0xf5c4d38e308bef 0x174e12085d3058e 0x105425884811489) (w 0x1fac1e8841f0ba2 0x21f4213842d0c7e 0x61c2c885d313b2 0x90464044158bee)) (q (w 0x1fac1e886448ba3 0x21f44ec863f085a 0x61c2c884150ba2 0x10560398ca0830f) (w 0x2abc11c459182e2 0x27f43758a3e8ba3 0x2ee3fd887d0176 0x61c078825b0ba2)))) (q (q (q (w 0x10e4219843d085a 0x107c05d45d193b2 0x96c2e8808b0126 0x10b4213818701e2) (w 0x276421c8433087a 0x17460c38ed30177 0x23cc6bb8aaf18d9 0x2764213842d0fd6)) (q (w 0x174403c818701e2 0xbc466440bb8176 0x24c00480471b8a 0x2ec0c3824113a6) (w 0x324428645d18962 0x61c078860f10e2 0x27642e887ed1682 0x174e0488d808ba3))) (q (q (w 0x3d7c67289430efd 0x3140ff89d9087a 0x330c708834f0b0e 0x177424188e10bf6) (w 0x24024811108ea 0x2d041e88dbb13a6 0x17442e980790066 0x20ec0c380bb0962)) (q (w 0x26fc24640bb9002 0x117c1bc84ea830f 0x23fc2db85b5093a 0x281442988630de2) (w 0xa46ff44eb8c86 0x1440218f3500e6 0xed2021c21b186a 0x2ec3fb43b5877e))))) (q (q (q (q (w 0x1a6c16a88d48b6f 0xc2443382b68ba3 0x1e522eec6b30d3a 0x15345c145f785c2) (w 0x71c166454d8386 0x1b5e2e18c868c8b 0x4da38fc21111b5 0xf542d347d3813a)) (q (w 0x9e2400c2430fff 0x45c64148038552 0x31c6304819800e 0x20e61b484749043) (w 0x20ee19383871669 0x11e2187c29f061d 0x2a7a1b4c369022e 0x20f625a8009138e))) (q (q (w 0x1f1a41cc83913bd 0x1eb216dc79905b6 0x61444548679a92 0x5640af875c9107) (w 0x23ce6fc82b8910b 0x20ca4a1c2e1130d 0x22404e483398d6 0x25d60e680088113)) (q (w 0x1eca4f3c54314ad 0x25343df4a3f90de 0x2a7e3e187bd0f26 0x2a8e30e86151055) (w 0x202a557c38506dd 0x1fe422e8a47948e 0x2ace35688e511fe 0x2b4e30a86171051)))) (q (q (q (w 0x1d7257dc4d503f5 0x33f23aec1530296 0x33f2374c8410dd2 0xeac4ea473f8e7e) (w 0x2c160ab87e09603 0x19fa59ac1570fb9 0x51c3bf467f80fa 0x53c3bc41478f2e)) (q (w 0x1f7416a8a46966f 0x109c65389d89683 0x55455087669713 0x37825c4c4911712) (w 0xc942464bb7971e 0x32845cd4bd38646 0x26dc0828bb6986b 0x31863ec87ed05aa))) (q (q (w 0x2be4257838f030d 0x2ab62ab8aac830f 0x281474e88e5158d 0x1d661c5875898d7) (w 0x22f608288bd19f9 0x275247ec03511f9 0x33f24eaca9914fe 0x2b41a1843312fe)) (q (w 0x1bbc36d8f3311fe 0x31b60828a050cbe 0x1fdc63688fd0f69 0x2bba47ec58907fe) (w 0x5543b38bb7059e 0x23f608288fd028a 0x12c44df8b5f1489 0x86465948fd91fa)))))) (q (q (q (q (q (w 0x87c3ac4c818446 0x320e25889bf091a 0x1844643cb5f1441 0x2f4c47e89d51906) (w 0x2952641c61918c2 0xeaa648c38b071e 0x1d642468aad1542 0x155c6308491043e)) (q (w 0x3a7c3ac4aad9906 0x2347914c83870a 0x88c2654ce5800a 0x91a265c3910716) (w 0x2ab43f64d8199ca 0x29946c04aad8ff2 0x36361f583f70b4a 0x252e082894b176d))) (q (q (w 0x2d026c8caad15a6 0x2ab45698d91140e 0x55471487669683 0x1ed46368d93828a) (w 0x8440fa4c6d87fe 0x6ac2b08c6d0322 0x12c46978e550f5a 0x33f41d885a1094a)) (q (w 0x3d643a682cf0b52 0x3a843f987f10fee 0x239438988ff0b12 0x2d045568ad3140a) (w 0xf541234b418fda 0x28841d88cfc98db 0x61c50288ff17a6 0x36565568ad31682)))) (q (q (q (w 0x22c40a281691eb9 0x3a7c18c4da390fa 0xb3c1ae8da31b5f 0x23fc2488bb708be) (w 0x3d726d1cad3140a 0x368a6dac78102a2 0x36446ca8611020a 0x2d063f68aad1682)) (q (w 0x36926c8c08d0df9 0x186c3f14d95853e 0x2ab44a58da38c2e 0x6bc5ff874a9297) (w 0x2ffe3f88f59020a 0x3a0a6d2c69b11a9 0x2ffc3d64dcb8716 0x131c2d04bff9a92))) (q (q (w 0x38043d64dd78bce 0x29c0344ddd9a92 0xa843f887810f6a 0x3282034c5890bd6) (w 0x12341c58391139a 0x37745eb806907ee 0x35243d68bff059e 0x7ea4e6c49107fe)) (q (w 0x1eb42648bff8422 0x29942f380691d26 0x1a630882ab07fe 0x1d9c45881551ccd) (w 0x3a842f98aa10e92 0x1a42f9c5a90fe6 0x2ab42488187139a 0x168a034cb411296))))) (q (q (q (q (w 0x29942d0874998da 0x17ce2f989a0939b 0x29960a2816b1e39 0x17cc53282f51b5d) (w 0xca41c28c870c22 0x1a42488bd31b1a 0x2d044a58aad0556 0x375c20e40698c32)) (q (w 0x1a603487ec8be7 0x1fe24a5caa31061 0x52c59b406980d2 0x30742e8875694cb) (w 0x27623abc7ed0fb2 0x39a479b4aa394c6 0xe7434086c10b4a 0x16a42da83610762))) (q (q (w 0x4645208cfd093a 0x21f43f988ff1162 0x1fc43da88fd140a 0xcc24683770fee) (w 0x109c630861907e2 0x2e2208cc7ed00d2 0x29c3da8b511902 0x190446a8143059e)) (q (w 0x127c37d86f310e2 0x109c3c08151020a 0x23f622588d58c32 0x112c47e8a510f09) (w 0x1a421386190232 0x26243f9411998c2 0xa2418981ff0446 0xb3c3b384eb04fa)))) (q (q (q (w 0x4144ec8bb702aa 0x1fb43fb87ef0f6a 0x115469b803302d2 0x29443c044eb884e) (w 0x109c225861911fb 0x12445e9818709d6 0x318408c806907e2 0x26c73087568233)) (q (w 0x124421384551a6e 0x1a41f8811917a6 0x13ae4db87568233 0x109c27588d50fd9) (w 0x1fe403481190896 0x161c0eb860480d3 0x13ae37487ec8233 0x276219bc3371379))) (q (q (w 0x30443cc46e999ce 0x307441b47578fda 0x36a246ac105120a 0x1f743ce880b05a6) (w 0x156c3d68df911aa 0x123c191838b1226 0x1a453c84b115fa 0x41c3f948d5920a)) (q (w 0x24143ec8799183a 0x169a083c8d50fda 0x235620f8c5d011a 0x107c25c80c50962) (w 0x22c47ae8cfd0762 0xaac502887d11fe 0x262603484890916 0x1fb40838905183a))))))) (q (q (q (q (q (q (w 0x25fc03f89f2820f 0x3ccc1a183df0f32 0x22c467e84a1093e 0x281443e88ff0c7e) (w 0x29462c489bd820a 0x1812556c3ff120a 0x166c71a889d1a32 0x3140c88d9904f6)) (q (w 0x33f259bc6110136 0x3ccc47f84330a1e 0xcfc5028acb13b2 0xffc3fb8adb020a) (w 0x241415580690b12 0x86c2c2450f955a 0x144109806c8b0b 0x108405f80c30012))) (q (q (w 0x281447f8cfd0762 0x26c2038145066a 0x32a44828a630052 0x26405f80e6955b) (w 0x3b46688e9a81cf 0x169c0738c5d018a 0x281447f8cfd0762 0x26c0148aad0962)) (q (w 0xaac0348a6315b6 0x32a40a289050c22 0x1fb4083850f080e 0x150c2ab8af481cf) (w 0x143e5628cfc820f 0x12bc1c78afd091d 0xc8c5e44aad95f2 0x2be60648b4c958b)))) (q (q (q (w 0x2d062c483ff1379 0xec006807f13e9 0x197c67e8a411e66 0x141c43e86eb020a) (w 0x39e3f680e7120a 0x2d3643e86eb0ead 0x30740734b898762 0x2ede0bd802281cf)) (q (w 0xe441518b671d59 0x108c05084ea96cf 0xa7c12388f7098e 0xfac247889d16ce) (w 0x2abc2f983b107aa 0x4742df85e711d2 0x13ae155806901ce 0x5c43d681d70829))) (q (q (w 0xe2c1c8829f1aee 0xf542478c71048e 0x28844d08afd0b46 0x16fc47484eb0962) (w 0xaac03480e7158a 0xf5437e4415880e 0x31ec2588d4b0b46 0xaac20a8adb09f6)) (q (w 0x39c2df85e711d2 0x155c493441580d2 0x31c44d0899d09d7 0xfac51685bf158a) (w 0x188c31387e28dfb 0x352c4f186fc955f 0x16fc2f38415145a 0x229a20ac06901ce))))) (q (q (q (q (w 0x26a37ec4191b22 0xa8c0eb889d03ea 0x131c21083eb18e2 0x2d9e3088e930992) (w 0x1d5a5e4cdd70841 0x3c4425086f10dce 0x123c63881d71b96 0x5c45e483b107d6)) (q (w 0x13dc5578b67053e 0x23a437e85bf0bce 0x1d625b3c4070556 0x2bf42478c7103ae) (w 0x2b145b384b11342 0x33025b3c6110b7e 0x1fcc531887b0c7a 0x14d43d68aaf0c9e))) (q (q (w 0x22743028c0703ea 0x3a4c136829f05f6 0x13f427d84b10b46 0x9f41558b6715b6) (w 0x16fc2f384e311d2 0x1054308806901ce 0xe144ce86e48c7b 0x26842a18d01124e)) (q (w 0x18442df8ac5155a 0x105437e863d13c6 0x1a415580e711d2 0x105652887ec81cf) (w 0x91c31eca2f0065 0x12c42d083d50b46 0x1b9607382ab14f2 0x190470381af0575)))) (q (q (q (w 0x1bb6082845d0dda 0x267620f8f530b49 0x26741f582f718e1 0xaac1ff84151b1e) (w 0x39c372891d0066 0x31b42d0441580d2 0x352430984b119c6 0x278e39f87ec933b)) (q (w 0x12c2528c3b1123a 0xc8c2d084b98972 0x33f43f64b67864a 0x301c61d898898c3) (w 0x1b9420a891d05f2 0x202a4c4c06901ce 0x168c25289891a56 0xcc4ce82470f5a))) (q (q (w 0x2d9c1ea86e5123a 0xbe4302853515b6 0xaac0738069082a 0x1b9651789e2882b) (w 0x342c4c4c21f1a4d 0x39c20a89a70bf6 0x255a4cecac500d2 0x24741558799029a)) (q (w 0x24745c4841f0142 0x12e446a499d933a 0x12e41d886e48973 0x267424585c30556) (w 0x39c31e841500d2 0x108c00e8c68882b 0x157425783351646 0xec448e8b4c8973)))))) (q (q (q (q (q (w 0x289c5628aad1442 0xca231ec069082a 0x150c2ab8b2f1656 0x1fcc51587ee8dcb) (w 0x12943a987030fee 0xaac20e88d50656 0xca425c86e5123a 0x18f4245848905f2)) (q (w 0x105403480e71ab2 0x122417c86e514a2 0x39c20a863d0916 0x289c48e44b980d2) (w 0x39c20a84b90066 0x23457d8420882b 0x123c4df86d7048e 0x12e630882190eb2))) (q (q (w 0x28bc3f68d8f1379 0x16241ff84b90136 0x33942d344b98556 0xaac25c84b118ba) (w 0x28bc7aa44b9958a 0x8647a1809b0c7b 0xfac24787590446 0x1a430880e70972)) (q (w 0x360436b44b9882a 0x2ab4648848f07d6 0x2b1403482ab0972 0x1b5e0a288dc8973) (w 0x2d02372cd8f1681 0x1fb4034891d0dae 0x26c37287ec8daf 0x39c25c891d0dae)))) (q (q (q (w 0x8641f344b9882a 0x12e420a86110daf 0x65a46ac06901ce 0xcd421084df003a) (w 0x10824cec61109f2 0x169c2fd808d15e6 0x267425885a118ba 0x23545af861115b6)) (q (w 0xaac25c841500d2 0x280a46ac7ed145e 0x3d744cec1451c52 0x5a446e49bd923a) (w 0xbe432186f1137a 0x38044d449e3923a 0x278c3d6809b14a3 0x12e420a88d505f2))) (q (q (w 0x41a46ac06901ce 0x215c4de49e3843e 0x2b6c4f18e61123a 0x26a242bc06905f2) (w 0x190c3788f5d028a 0x26c579c91d137b 0xbe456d89e310ae 0x39c25c88d500d2)) (q (w 0x3aac4df44b9882a 0x184410c8759091e 0x1eb4517803490af 0xbdc685485790ae) (w 0x215c556854314aa 0x1eb242bcac500d2 0x1d6c37248d58c9e 0x39c25c8857123a))))) (q (q (q (q (w 0xbfc46a841500d2 0x39c25c8857123a 0x193a372c7ed082a 0x12e436b87ad05fe) (w 0x105407386e50c22 0x3c7236bca2f00d2 0xbe4568899d00f6 0xbfc46a891d00d2)) (q (w 0x247407384b90dca 0x108220ac4150dae 0xca41f5841d0dfa 0x12c41c784fb098e) (w 0x273417b85251a02 0x10542df88e90bce 0x39e03482ab01ce 0x109c20ac40713b1))) (q (q (w 0x1e0225cc0e7120a 0x2a8a36bc7d91432 0x241424584271096 0x12e625c80e700d2) (w 0x1e8440f820715ad 0x22043f146e58fc2 0x1d6e1f2830c8dfb 0xe2c56289890971)) (q (w 0x39c1f8848f071e 0x24745bf89d890af 0x215e073842710ae 0x27640a28aef1405) (w 0x39c51782f9084e 0x212c25c806910ae 0x39c42b80690916 0x21f44588db48973)))) (q (q (q (w 0x122c42584b9123a 0x12e603480e710ae 0x1bb2374c1510dd1 0x9e4448817100ee) (w 0x17940eb8d770f5a 0x2a141ea8119048e 0x23dc2d082270762 0x112c1558a5d0962)) (q (w 0x1a42df8c71088e 0x123c1c8838f0716 0x46607384b907e2 0x6bc37d864111e5) (w 0x2abc203849e8bcb 0x17962f286e48ddb 0x4141a48a9108b9 0x1bc437386fb0c82))) (q (q (w 0x16841d887568693 0x17943d68d490962 0x46437686f10dce 0xfc463882cf084e) (w 0x1a407384b90b7e 0x12c452e86ec8233 0x46420685a10692 0x123c1c7838b084e)) (q (w 0x16fc1f88c71059e 0xbdc03480e70972 0x1a42df83f118e2 0x2b6c3f680e70972) (w 0x39c25c844700d2 0x13ac1a486ec8233 0x149416785bf084e 0x123c1c287ed0b7e))))))))) (q (q (q (q (q (q (q (q (w 0x4642df83f118e2 0x2b6c07384b900d2 0x1a407384b9088e 0x20c431087e880d3) (w 0x173439340e79202 0x51e53281468233 0x3d621a4cef50ff1 0x265458844b9940e)) (q (w 0x2b4c4a544eb935a 0x1b9656687988bcb 0x1fca376c8b71c35 0x11523abcea11a26) (w 0x215e5e983f11532 0x1f1c094812d0479 0x22067198d04825b 0x1b5a46acb3117f1))) (q (q (w 0x1a43e346d79e9a 0x10e41cc885e91e7 0x1c6c16f820b0866 0x1d9c49b8c370db6) (w 0x26dc3ec87f70f6a 0x2d2406282a89203 0x252e120819104f6 0x252c480c9010ff1)) (q (w 0x252e5808a9911e6 0x265646282ef11a9 0x252c10dc21b1a0e 0x252e24888f30ab2) (w 0x23cc4a5821b1951 0x29aa10dc4910ab2 0x3fc1e2494b9112 0xb7c41b835f1852)))) (q (q (q (w 0x30dc04d84330872 0x1ed436b89d91d3a 0xffc3fb87f11dca 0x26dc1afc7ad0b12) (w 0x86e3fc87d90436 0xf160ca80c91359 0x37145d580470215 0xf144f1c2ef139b)) (q (w 0x23cc248821b140f 0x12341c588568437 0x215e4ea83f10896 0x1f1210dc7ed0436) (w 0x307410d49d582ae 0x12341c58c4a8437 0x12c44df855b17a6 0xd7c3ec4a5d8436))) (q (q (w 0x464073c0e70ff2 0x29743e38c1d0962 0x86c25889bf00d2 0x123410a875886bf) (w 0x86c25889bf0ab6 0x3a1c00880a494bb 0xec44ee85090986 0xd0c5ef8c271442)) (q (w 0x1aac31d8703084e 0x20dc4ec871b11ca 0x18c50286430ea6 0x1fc43f787b51bee) (w 0x14264db87f90fb2 0x142241bc2211941 0x14263d685cf0b12 0x1f643da8d3b0f01))))) (q (q (q (q (w 0x26c2c181ff13bb 0x2f4c03485090c22 0x12341c7838b06ee 0x86c25889bf06be) (w 0x26c531450994ba 0x142660e850894cb 0x278a51bca85146d 0x1d5430884eb0192)) (q (w 0x1c9c51b8bb50bc2 0xe2c284824113a6 0xd7c52e88f3091a 0x86c25889bf0922) (w 0x4b46de421b8fda 0x2eac153412d80d2 0x87c4848bb30252 0xd7e1758a790136))) (q (q (w 0xe2c1c78f471a4d 0x12c44df8bd3091a 0x86c09688f306be 0x132c659435f8922) (w 0x215c25889bf091a 0x86c248835f025a 0x64c2828dd0825b 0x2cc408588d48437)) (q (w 0x240210dc21b0217 0xbbc10d435f9952 0x2b8c522421b8f8e 0x15846a4821b137e) (w 0x39e60e80e68437 0x12440968bd30436 0x12443e38a0700d2 0x10644d6421b80d2)))) (q (q (q (w 0x15840c98dcc8997 0x3a842894509932a 0x1f1a3aac7f90fe2 0x64c27045098a12) (w 0x142242bc5610672 0x2982284c49100d2 0x1ed43c081631626 0x1eb446ac7d90fe6)) (q (w 0x109c4db89cd1203 0x1bc65049958896 0x2402503c12913c7 0x112c480c995078a) (w 0x1f1c4db8a7b084e 0x4b4248821b0a12 0x2314163499580d2 0x5c50382c694bb))) (q (q (w 0x127a53dc7ad164e 0x117437386f114c6 0x112c16389b701e2 0xe4452e8a7b084e) (w 0xfac2cf848d0716 0x14243e389950762 0x265603484910436 0x2f2452ec42711a9)) (q (w 0xb1c065859f0b36 0x26dc4e688c51882 0xe2c1c889e294f7 0xfdc2cd848d1dee) (w 0x108400b82a30bd6 0x1a43e383c50672 0x37ba4f1c09b0f5a 0xf1404d89e30b32)))))) (q (q (q (q (q (w 0xf1452e80690f8e 0x265404d87ad14f6 0x86c28487c7136e 0x2656034812d0922) (w 0x1d2c35a8c1d1c35 0x1f643f987ad1eb2 0xbbc4ca49e3936e 0x265624880690f8e)) (q (w 0x2732376c6ed130d 0x16746f74a5d878a 0xb240e0888894f7 0x2a163e388c5058e) (w 0x5c5038a7b058d 0x2a1450b8b270186 0x1f1c1c8838b0f5a 0x1f1c17787c714ba))) (q (q (w 0x29ee462894a94bb 0x10842ce8a0714d5 0x13846f7801d0032 0x1eb43e38339078a) (w 0x184404d844114f6 0x1f1c1c8838b14ba 0x109c4db8900940f 0x28dc4e949018896)) (q (w 0xb3c4f14a378482 0x12343e38a071202 0x86c2848995137e 0x1fb4096849100d2) (w 0x8f40948dbc8437 0xbac7ad450985d6 0x1f1c284c5090f5a 0x86e24880690436)))) (q (q (q (w 0x1b5c1af81671475 0x12e21afc4b11b4e 0x17941af810b059e 0x1a4248812d0f8e) (w 0x26fc24683910716 0x39a1afc21b0962 0x26fc3e3835f0232 0x39e034821b0962)) (q (w 0x117411ec0f10479 0xbac2f28a0511fe 0x37dc74387b486bf 0x117407882c7044e) (w 0x28143a988ff0c76 0xbac1af81190f5a 0x124403487c701ce 0x29141d8812d0bca))) (q (q (w 0x1fb410d84b1137e 0x368c65c87e881cf 0x3445ef89a286bf 0x281432188e50e42) (w 0x1fe475087f30fde 0x16744d0435f86be 0x16241af43919442 0x12341bb80e70b9e)) (q (w 0x4b410d84b1137e 0x4b6094831881cf 0x1a43e3850901cd 0x397461b40e78922) (w 0xe3c1c288f48437 0x1ed460e821a86bf 0x38c469e87f70fb2 0xd7c24683eb07ee))))) (q (q (q (q (w 0x23cc07381c90abe 0x12e614389aa8437 0x14261f583f11441 0x2f4c2848c910919) (w 0x9922f2c0e7030e 0x1d4c31d89f90f06 0x1dec6108a188f07 0x25e23c1c3e50f06)) (q (w 0x1e0c3ef87b3147e 0x169411387530c76 0x324424683eb07ee 0x86c3d685e50136) (w 0x39c0c38d3717a6 0x2c042908a548bcb 0x26a4094816b0592 0x324404d848d137e))) (q (q (w 0x12442f282eb144e 0x61c5e9821b11e6 0x149c664452181ce 0x149c52245e5859a) (w 0x4ac22e82c50762 0x32aa3c1c5e501e2 0x15b247aca210b3e 0x2ac470588170c92)) (q (w 0x3b9421387ad04ca 0x89c3a9863b11ea 0x281447f86130f06 0x1f642848d370f6a) (w 0x1424246838f070a 0x61c5e988f30922 0x1e0e10d852101ce 0x1e0c47ac09b0dad)))) (q (q (q (w 0xec454347838436 0xbac16380f108ba 0x55428649018a12 0x18ec13281850eda) (w 0x135c3dd450d8ea6 0x14343b087c10f7e 0x9f459d821d01e2 0x5a450680c30632)) (q (w 0x24041138889137a 0x281432188ff0e42 0x1eb41758b331a6e 0x39c0c3852117a6) (w 0x86c24888f30f06 0x26c17589bc89af 0x23cc248878309ae 0x371210dcd370436))) (q (q (w 0x3c1c2f285270256 0x14242468119070a 0x39c0c38bd30922 0xfdc71841198482) (w 0x184478344d787d6 0x12341c281190a1b 0x23cc10d80e709ae 0x37dc1038c748233)) (q (w 0x86e0d587d90fe6 0x28844d085990a62 0x6143df4521936e 0x112c46a45e5902e) (w 0x1eb44db8521084e 0x28842cc89a08a43 0x46451385208f07 0x23cc1af8385071e))))))) (q (q (q (q (q (q (w 0x2f4c0c38509091a 0xe445cb452181ce 0x23f21c8c2eb144e 0x289c1c88427194e) (w 0x124429088f31aca 0x39c0c38bd30232 0x14860e488968723 0x31ac18080a71801)) (q (w 0x37dc4ee87810c1e 0x26dc3fc87d90f6a 0x23561fb8dee8f77 0x18445ed8f0716c9) (w 0x148404d87ad0f76 0x61c1c887c717a6 0x148603480e70232 0x12345b283f71341))) (q (q (w 0x86c3d647bb97a6 0xe3c1c2835f0a5e 0x26dc3e385210f76 0x39c0c3811900d2) (w 0x242210dc3910c22 0x3c1a290cb3b0252 0x23cc29087bb070a 0x12441c886110436)) (q (w 0x86e07381870232 0x14c21c8c5571905 0x1e0c5f180c912ea 0x4ac4d844eb89d6) (w 0x13ac51b85271b8a 0xe3c5e984910c26 0x12341c8835f070a 0x4640c3821b09ae)))) (q (q (q (w 0x12341c2850d01ce 0x86c07388f309ae 0x2b41bf40e78fda 0x3ccc1a1843311fe) (w 0x34244ec8a0513fa 0x1fdc3cc80f90233 0x16241ff812b8fda 0x61e3da8407120a)) (q (w 0x37dc43d84b90d5d 0x1fcc3f784e50f6a 0xc3210dc7f71dca 0x29e43f9435f9cba) (w 0x35243d687f7063e 0x1ebc184437f8f6a 0x183c10086ab0d22 0x3b946fb8c370c86))) (q (q (w 0x1a46bb87ad0fee 0x61c48281230be2 0x42a034c0e706fe 0x86c36b87ad066e) (w 0x2b6c2458069120a 0x39c0c388f305e6 0x1f640ab87b506fe 0x6ec68a8f2480d3)) (q (w 0xbcc085819310ae 0x1ed411e81188437 0x16241ff87ed0fee 0x23cc0c382f3120a) (w 0x55c03488f501ce 0x39dc00440698fb2 0x167470182c7038e 0xc6208cc2ed07aa))))) (q (q (q (q (w 0x11541088d1d01c6 0x142463881191442 0x23cc03482ed1a92 0x301c6b4411981ce) (w 0x24747aa418785da 0xe2c1c78988847b 0x184c2848563091e 0xffc09587b486ff)) (q (w 0x3d0a095c91d0b12 0x29e40958145105a 0x39c034811906fe 0xbb45218e028233) (w 0x46656281188257 0x1464701859b12a5 0x1674095437f8a4e 0xe14655448d87aa))) (q (q (w 0xdfc57e848f071e 0x1a447986130232 0x5ac61a411981ce 0x23cc08c82ed1352) (w 0x51411e80e700d2 0x39c03482ed1352 0x73c461437f91e6 0xbb40b483370632)) (q (w 0x13ae52887ac8973 0x122c56d84b906fd 0x39c47980690232 0xbb41538dea8233) (w 0x23cc03482ed15e6 0x84449a437f81ce 0x1a41bf809b0973 0xdfe08c861111e6)))) (q (q (q (w 0xdfc08c821b19bd 0xdfc27580e711e6 0x39c479806905da 0x23cc03482ed15e6) (w 0x36f404d421b81ce 0xdfc10d84eb82d2 0x31c2034c11900d2 0xfc446a411985e2)) (q (w 0x16fc479821b8232 0x4621bfc0e700d2 0x1a42df88f30a12 0x462284cac501ce) (w 0x112c28485f307d6 0x1a42df88f306fe 0x16fc10d411981ce 0x6ec4b28d008437))) (q (q (w 0x184410d809b05e2 0x39c03488f30232 0x2f2473b80ca8233 0x2b1463889a107d6) (w 0xa840ea8b251892 0x254c1c78b6511d2 0x23cc08c8ab705da 0x46607380690b7e)) (q (w 0x36c004810f025d 0x35e63d833701ae 0x86e30881f90135 0x23dc6f7824501ae) (w 0x301c0ea84b103c2 0x2d942f384fb1d6a 0x122c2a585bf05e6 0x4b459240d795b6)))))) (q (q (q (q (q (w 0x2ebc06b81d5180e 0x464245848905e6 0x39c47980690b7e 0x2eac50e8dc480d3) (w 0x35e4008727134e 0x38b208cc61319fe 0xf14004812d85e2 0x1a447980e706ff)) (q (w 0x269c71680088a13 0x12c42b1872719e6 0x46430982410a12 0x317a08cc06911e6) (w 0x2f4400883d09a2 0x14003899b07aa 0x46603486130232 0x27ec154888d0011))) (q (q (w 0x244c1e282150136 0x184426b82410eb2 0x90454a45098716 0x1434063811a8a1b) (w 0xf1459b812d1296 0x4b425880d6825b 0x464562848f0a12 0x1a447984d701ce)) (q (w 0xaa404d833681af 0x27346798dc90652 0x135c06b848b05e6 0x1a407388f30482) (w 0x4660368ca081af 0x1a406b8c8b11e5 0x115421040d781ce 0x2e2c14d84b109aa)))) (q (q (q (w 0x123424980c71002 0x9046388ac50256 0x1da2095c2ed09ae 0x39c06b812b1dee) (w 0x3dbc03488f30482 0x35e03480d711e6 0x16fc71883d506fd 0x4ac64584b08257)) (q (w 0x1a406b88f3192e 0x33e43fb406981ce 0x39e1108cb281af 0x2d42095c1f71965) (w 0x2104702412d92d2 0x5ec27a41f78286 0x10d421d86c086ff 0x7fc47d87ac88ab))) (q (q (w 0x5c2245c30b1c36 0x1282246c07100b2 0xea226bc3970de2 0x31ec28045098706) (w 0x148605186368a1b 0x7ca2f9c4971041 0x44c6e146af83ae 0x1da60d081ee8daf)) (q (w 0x2b623c1c55913d5 0x123403a47af8aa2 0x12362e28a3280eb 0x13ca3ddc5471a41) (w 0x1da40c644f38352 0x17b41a585009043 0x26c225829f0846 0x21f4458849c907b))))) (q (q (q (q (w 0x230e30f842d111b 0x5343b98c3f0f49 0x55c3f2814502aa 0x23ce0d78a1291ab) (w 0x386a310c62112b5 0x81c47848f585c2 0x3a7c0eb8f3891fb 0x371a47fc6110a96)) (q (w 0xb0c5a14901847e 0x23c1b94905847e 0x774026408f822a 0x9dc0c78cfa9213) (w 0x16ac3f4491384f2 0x254e08a84989297 0x256e11980f713fd 0xdc24bac4a71045))) (q (q (w 0x189c3ec4979870a 0x26562ad89689313 0x2ae3bf80ab0f65 0x9aa1f2c3e5147d) (w 0x1a142c3499b8466 0x268e45884a08d0b 0x8543d688b51255 0x34841ca87671952)) (q (w 0x1f642a88a991e0a 0x9f42ac848d1312 0xeec22e448d9e56 0x25dc0fb87ca916b) (w 0x24ae4c4871a83ef 0xe024bbc5431a15 0xe0c52b415f82be 0x2ad45d843818a56)))) (q (q (q (w 0x18343c0879902b2 0x17ac27e827d053e 0x1d9a0acc5510bce 0x3c143d689ab82be) (w 0x31d24d8c5571a22 0xdec56e820102fe 0x1c4c0d78d2f0a2e 0x221439e417f940a)) (q (w 0x85478283e70f32 0x8b40bf87ad0ab6 0x26c43f884a70b26 0x190c3a986ab0e56) (w 0x28920bfc5650be2 0x164c34282270bc2 0x1d9c39582211a5a 0x1fc4253815f0ea6))) (q (q (w 0x1eb42a886091362 0x5fc3e382f11b2e 0x17142df84b30fea 0x57e3f781590b52) (w 0x154434683911631 0x18e422a8a1882ff 0xca41bb828d0522 0x9f42f684fd0b8a)) (q (w 0x12343ec815902be 0x5ec6aa415f9312 0x129c3a98703097e 0x1cac3a943918fea) (w 0x289411386858b26 0x1fc425383911b2e 0x138c27e832902fe 0x57c3c0829f0bda)))))))) (q (q (q (q (q (q (w 0x12cc2e285a90fde 0x1f640ac85bf0fea 0x1faa0acc989091a 0xcac05084050842) (w 0x138c13e84bd13f2 0x1d4c38185e70bd6 0x164c2cb85a90762 0x1d4c39587ef0466)) (q (w 0x262424681590f6a 0xe544bd8a8a82bf 0x101c2f7871b04fa 0x1f644c488e109fa) (w 0x101617886068723 0x14d42fe8a090a25 0x1f1c502871316f6 0x1fd40ac898902be))) (q (q (w 0x17b446784208bdf 0x12fc43084e30656 0x1fac6cb87ad1bee 0x1d4c381863b0fde) (w 0x2e1c1d8815f0f8e 0x1ed424689890b52 0x34a22fec7f502b2 0x22162438c99080e)) (q (w 0x17f41dd87ed11c2 0x1fd44c485a9170e 0x3bba2fec5ef0bf6 0x7bc43080110076) (w 0x1eb40d58df70a2e 0x17fc2fe855b1702 0x164c11a822b0bde 0x1d4c39587ef0b52)))) (q (q (q (w 0xef433d8a050e26 0x5643ec87b51312 0x1fd40af87c7091a 0xd7c62986048bdf) (w 0x1eb4184855b059e 0x12fc56d8df7080e 0x17ac27184fd04fa 0x1f1c2f784050bce)) (q (w 0x1c0c3f787f502be 0x1aac50287130ea6 0x12340ac87d90c86 0xbc4123415f9312) (w 0x16842d180951762 0x57a2f7c1590b7e 0x12c42f787f5094e 0x57e24687ef0a0e))) (q (q (w 0x25744bc84870721 0x155c2a1852b0096 0xe460af87f10d1a 0xe144bc88850651) (w 0xe442e28b191312 0x150c346852b0096 0x12e0af87f10aae 0xc241c8c60d080d)) (q (w 0x340413e84fd059e 0x12cc47489030b7e 0x57c3f885430096 0x12343ec86430d56) (w 0x3b943ec404b9312 0x1fb439f87c682bf 0x53e0a789fc891b 0x2ffa295c1bf1dd5))))) (q (q (q (q (w 0x23e475045ef8c22 0x184435145fd8a6a 0x1cfe371840a8d47 0xc22442c98910f9) (w 0x233e16782ef1dfa 0x1da4bdc6111a61 0x31cc5024077804e 0x18440df8f289363)) (q (w 0x26f607c8ba2936f 0x18c22bec57d1a45 0x2846b349cd8506 0x278e771809a93bb) (w 0x26409849eb8c22 0x281e17582c893f7 0x114a504c4c70bcd 0xa8c2f644538136))) (q (q (w 0x14dc30b8e58943b 0x9a251dc5a9146f 0x2da43af4a3f83d6 0x1eb2521c5bf11d2) (w 0x2da44744a518376 0x297604a824894ab 0x382537c62514dd 0x34045c04a7b82da)) (q (w 0x992542c1cf03b6 0x18ca43fc18510fe 0x9a41278a9180fa 0x1ad4348830904ca) (w 0x2a56545860f041a 0x9aa319c24f0c65 0x1d4c4fe863b159e 0x156c49a4aa38c2e)))) (q (q (q (w 0x2abe6048f2a955b 0x2c32558c25d09e9 0x174c6e74aaf955e 0x161a55ac2c70b4e) (w 0x24c1ec4acd9a5a 0x1ae21ecc3eb08d2 0x290403f83df0076 0x343758f331822)) (q (w 0xd0c07b89fd10fa 0xd8a520c71b13b2 0x6dc15c4acf86f2 0x6de502869b13fa) (w 0x2b46214842b0d81 0x10bc25186df17ed 0x1d0e16a87428dbf 0x1a02569c5ab0e99))) (q (q (w 0x30f21ccc399073e 0x349423b439f895e 0x52c39e447588ea 0x2b664c48a0495af) (w 0x1f12357c1c70d5d 0x1e9a571c7d5050e 0x1f42579c7e70296 0x183a57dc80d020a)) (q (w 0x3d3c48e4a1f943e 0x2462580c9891a6e 0x8cc5094b138aa2 0x2c9e10381ee9633) (w 0x8440dd82e91c55 0x2f2a597c6111b62 0xf7c1e34b3385a2 0x18c21e3c4090816)))))) (q (q (q (q (w 0x50473482b705a2 0x27e47298efe87bf 0x19044d283df13fa 0xf7e17f89890c1e) (w 0x1c08a8a6d06e5 0x73c69a824894db 0x197a59bc2c9058e 0x3047594b3b814e)) (q (w 0x3a41ab89909683 0x20d449040e581ca 0xc941aa8ade9243 0x26461208de70a02) (w 0x1a1256fc2151995 0x104c2294685894e 0x1bc09481709693 0x76c0ec82c90c12))) (q (q (w 0x2d361788075039e 0x2d365a6821d1a39 0x76c0b781290c11 0xbc47898d1d1192) (w 0x1fbc57087ea9193 0x2b863f687f50fe2 0x2cdc5eb821d125d 0x8fc12082ed1a3a)) (q (w 0x2cde0a88786925f 0x280c531821d0635 0x26244ec4b5f828a 0x2d7c3fc8d47125e) (w 0x33ec064826f0182 0x24be67d80c90932 0x17c47868d4713b1 0x9bc0608b5f125e)))) (q (q (q (w 0x1e1a497ccfb0192 0x1b6a3fec7fd178e 0x2d9e3c287fb085e 0x2f125bdcf190ebd) (w 0x22dc5ea4b7f859e 0x109c5a348b78616 0xfa42f54b898bd6 0x27f21f4cdb307b6)) (q (w 0x3c45af80a1194e 0x90411f83e908ee 0x33ec06080c916f6 0x27f25c5c92f04de) (w 0x2e2c6d08b979312 0x2dec1f4847701e2 0x324050823f0482 0x9bc67d80c116be))) (q (q (w 0x26245c943e9925e 0x2dee5138da11686 0x11e44b9851b0c05 0x14a423e451b88ee) (w 0x1d7c2ff83db0592 0x2e0a1edc51b1ba6 0x146e3af85fb08d6 0x146c3048ecf0c0d)) (q (w 0xf6e1ed82bf0586 0xafc560883b0c11 0x137427d8b4311c2 0x2dec1ed888f096a) (w 0x9043098b5f07d2 0x9bc13980a1047e 0x24bc00f80c90182 0x3db99f6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(10,7261360160768925175141195842125895),(25,1117014766332076160),(26,106115154051119),(33,4888602985113667842125120987603083),(37,1139547611097399488),(39,9150404801458388541468),(45,66498483964537087903039633),(52,133605495619799),(58,7674710322558853587080),(59,62871559003799853403832455),(60,74962256289212361784475776),(61,869298093920854161),(66,1135026965348057115),(68,116562393759893),(71,70730351788215666627207306),(75,63475173277808086433841299),(77,14966702233),(82,34456525915544701768908806),(84,117659959230487),(85,7084369463005371957271),(93,74961887318280646809354361),(103,117659959230615),(104,1657386792527913033),(107,138555110080629),(110,55919313131750608245760140),(111,828762948696744074),(112,106115422748817),(114,66800678634040638034854036),(115,16174686382),(122,224852074258438),(131,1139543212648112304),(132,282277532887434866873424109578),(133,8965964399368870273158),(140,792721504743784495),(142,119859250954395),(143,3383607),(146,4612095889977903415318),(147,1135043453592993824),(149,1071953479747289232),(150,9187550511533825327279),(163,105563586494497),(167,576496488176361494),(172,9335174030109896605879),(173,15772164271),(175,136352328237113),(176,106115490054319),(178,4612046342135665254417),(188,27112407080),(191,1139543212648317133),(195,76473708774670279739097240),(198,747746613329252432615714406440),(209,891425031574052344718489616454),(216,32340684347767820887670790),(218,2140029501773875068934),(219,316930786121301579682527002642),(243,6369444173129812637842476311650351),(251,10552519497145680920598),(269,122607359049881),(284,599232500440088165882096926854),(286,136355549216800),(296,921139219441970303187357958226),(298,47189399185387287729603570768208437274),(312,5050894465311299362994449282572462),(365,1414232548045725746),(366,1842007985816403997),(370,4575067281746565595164),(391,616559429491433382307091914888),(398,1468229558783762438),(399,4464621008333423632416),(400,106115221545117),(406,6936839127603273488371326264623110),(411,8191322754810601742471),(420,138548934615101),(422,13355909257),(423,1094495120404390089),(425,6493974573458757091462),(431,792353562686036554479437283360),(436,8191345281055344517259),(441,8634076146023963771018),(447,891425033308082321392344514600),(448,8781713157805590659281),(456,9335151509361906941985),(460,213310893596689),(461,940872213068905544127873450024),(463,73450914551757489952866442),(465,1085496717779533969),(469,14295900304),(470,16107839632),(471,35737886392352),(473,824254950284607626),(474,34759827421229969580310534),(478,3473536),(482,8966158069546815512711),(483,846853145309220564801958363154),(486,999917329071677587),(492,121510397894811),(493,616560335152649818562685386799),(495,19647221532258393701564422),(498,1116998272919207993),(499,1139543212849234077),(510,9335146994218279608473),(514,139104597278907),(515,12886179873),(522,105563586297944),(536,113643749955257344492765209),(539,8966117539901095993546),(543,1414163272303001629),(544,12550643851),(552,136354006221005),(553,8228225255655572308142),(554,224306345377817),(567,13023883234188380749871),(570,67103500542408130997485714),(573,990912328102002771),(575,1139544312226996437),(581,792351447360810974627047637024),(582,119859250724946),(584,138553297944732),(585,968376736571383955),(589,139100771664026),(604,130854837248175),(610,4722911480553876947000),(613,73450471757835527735664806),(619,1855553422804754464),(627,14020088512500852465771),(629,122608499794073),(631,37783396483989687744757812),(633,4427691511731091611700),(634,891425031574052344718489354278),(644,131955422748872),(646,8855486620552499224726),(647,104580274723929877732089915),(656,1841985993033465862),(657,15906463915),(658,139104597401793),(661,130857655722129),(670,7707632599820903830494030009606216),(671,4575283480918569156648),(678,1090000316198895803),(694,38690090848689112069111840),(695,1657393389933232205),(701,15906709713),(702,596759038619043557608443469994),(706,1085494517279613073),(710,114852675792885822152736819),(712,62871226962404328078409775),(731,9150621010532305518720),(733,7627107077052457967525339045756980),(734,921139219441970303187357696050),(739,1117027414004564156),(741,9298262528114126676103),(744,15385679000908801253435),(745,133605830647955),(746,124523824041323385426673696),(750,8681324441756734285428465414176794),(754,8855473083357954695207),(759,122608499941542),(761,8486488680434569994374),(763,6862891425685662310458),(764,9335052420824926757018),(766,8966198610738413543533),(768,76473450493247045351481520),(774,1139544861982654621),(775,3539072),(784,76472675203001665288863776),(788,213856219643910),(789,13651153631026661179442),(790,216055242899462),(791,218254266155014),(792,26038665256),(793,4206132400272307453970),(794,222652312666118),(795,224851335921670),(796,27447951400),(797,3449143),(798,16644243488),(799,3514655),(800,3547451),(801,3383424),(802,842270998598467723),(804,126456722931745),(805,118477903405421912725274630),(806,4612095881731566329888),(807,1004403330808021039),(808,3514653),(809,16643727447),(810,3383583),(814,1121530462063755417),(815,576510784042172438),(816,26374209576),(817,777458383419313630123598921768),(818,26911080488),(819,7504798598752878648182125481050152),(820,3187015),(821,1004405532986228875),(822,19797540904),(825,20065976360),(828,3383599),(829,3481903),(830,3547439),(831,4206100871776380977175),(832,213310893555784),(834,4722888963655520280626),(835,102814874484870),(836,1085473625417654417),(837,576504734916231190),(838,1139543212648317098),(840,3547447),(842,4427506839406015479832),(844,9150639005139001606187),(845,3416379),(847,68727597850684),(849,8966176092743834116266),(851,3350845),(852,126457193283751),(855,851283145655632011),(856,111834973357709642949214290),(858,3547457),(859,3219787),(860,3099395317538511470598),(861,218258695880776),(862,3318087),(863,576493741612089370),(864,224306009833544),(865,3318091),(867,3318099),(869,3187019),(870,222656742391880),(872,8929296118144344219787),(874,601707171445247327774319198361),(875,120409073991837),(877,8389328928),(879,316947410032070549528281030678),(880,3449175),(881,3514711),(882,190225981333586),(883,3383643),(884,9150566928850178752537),(885,3514715),(886,316950433158366389092527497248),(887,8389263392),(890,1414234198319259698),(891,3023201),(892,9335146978823103701131),(894,8855301932278463569979),(895,1000367381845531653392973578280),(897,3449191),(898,3481959),(904,3383659),(905,3416427),(906,3481963),(909,8590589984),(911,130854837149835),(913,576510785921441824),(914,1117024663345430617),(915,1099011914909311159),(916,3416435),(917,3449203),(922,126455515504777),(924,13872496542763753201752),(925,7084252354570109820987),(926,96718788228419618752167965),(927,1932092074401251350),(929,576529479028449339),(930,1139516820946133145),(931,1117010367815032890),(932,73753441132043929946374326),(934,70377133736044),(935,576509136654090295),(936,316950432973709794422236250144),(937,3440768),(938,13356577748428912345130),(939,1711499815500619892),(940,1085498366912733360),(941,792356585258758943291015036960),(942,85771571175457),(948,11142090152090762821673),(952,15973343271),(961,1121528813870252208),(965,9335169515515353694236),(973,9298276039463570030770),(983,1139543212849496253),(987,12953460783),(989,1121528814138876080),(996,963872582959571002),(1001,544757697290689817830759743628),(1022,8486466127798125510688),(1023,1094498968694833299),(1024,1094498968694874259),(1025,9150449852304847995030),(1027,1135024762164027481),(1036,73148203427459771806474379),(1040,747746613439941906456316862506),(1043,1094498968963309715),(1046,139101174235281),(1049,73450766923757856256327884),(1050,14832836817),(1051,16174686255),(1052,8634076146574324023435),(1053,73148756843296081651089613),(1054,616566683599766903093516771478),(1055,1117024659184681049),(1056,1288079525166710806),(1057,3449209),(1058,3088705),(1059,9298276008122253246514),(1060,1094503917571219657),(1061,119311441690777),(1062,1035947773545725979),(1063,8929260061856649109678),(1064,3088695),(1065,576527280542253112),(1066,106114683740217),(1067,1040455773166362759),(1068,70374650413088),(1069,1080990364070625361),(1070,8781496958632446058671),(1071,378344154973241384),(1072,4722884455657577693222),(1073,576527279736946744),(1074,544999334170386520),(1075,15503966254),(1076,119311240405195),(1077,576522881690370096),(1078,71334740879533037279838348),(1079,1116998270905163831),(1080,3547423),(1081,129205167055014),(1082,11142297321521979711530),(1083,1085496715363197073),(1084,828762948495417479),(1085,11806425149669892284448),(1086,3506304),(1087,4722830384421281349679),(1088,67103352950441142543343768),(1089,93696215596106098189680687),(1090,3506368),(1091,8523395679932774555783),(1092,1094477525801844870),(1093,11437526296992653131814),(1094,8590655568),(1095,1080995317913796655),(1096,109962371203209),(1097,74961592138866218084008086),(1098,1085498367919587503),(1099,16174669994),(1100,16175161519),(1101,7505115550093248009750285254524978),(1102,16980541611),(1103,2629947),(1104,1139543212648366288),(1105,1044962122311065775),(1106,1121523864993988761),(1107,1139547611231568050),(1108,9335137999664885547210),(1109,4722929496600647008288),(1110,1121530463808848073),(1111,1139513522008596634),(1112,3514721),(1113,2892097),(1114,1558308699096408090),(1115,38690238436139855908306976),(1116,120407060603014),(1117,4722776358819750739994),(1118,409872650094469162),(1119,1292566082363932698),(1120,707150362641645626),(1121,8120885328),(1122,102814874558598),(1123,3121499),(1124,9334921798841802096784),(1125,139102986444960),(1126,8781690611216795689130),(1127,11806767490316613722168),(1128,316949224343213723158590046230),(1129,3210026233591258021926),(1130,16241279009),(1131,9187577560622870315190),(1132,2547999),(1133,130853696299147),(1134,139101174358176),(1135,1040432131183337622),(1136,139103053766856),(1137,1117010367546597430),(1138,3416445),(1139,1121496924475826326),(1140,1139547611231617208),(1141,106115422945458),(1142,1139516821147631770),(1143,103366643826827),(1144,396352505363431456),(1145,4722848400468722704410),(1146,792320315381066004991593152541),(1147,1139547611231699122),(1148,1094504467595583658),(1149,127005875372207),(1150,4169360513163722088480),(1151,1139539913308070065),(1152,842273747041968275),(1153,1139547611231748312),(1154,40213893506052533673600847528141873290),(1155,128650578813027),(1156,909831039987433611),(1157,139104395731104),(1158,127005875364010),(1159,1134992872366907451),(1160,562985690770702365),(1161,6899911046515867697290),(1162,132506923581627),(1163,9335169527061703123170),(1164,9150670558927857172656),(1165,1035930179346415643),(1166,16644964481),(1167,842274297670213779),(1168,1085498366912831664),(1169,3481969),(1170,9003105606939157643476),(1171,130857655943357),(1172,777502516148493539412450148399),(1173,12885557280),(1174,130853629116465),(1175,75263860361141288231428234),(1176,4612208471722317774880),(1177,8486484158686758821927),(1178,130854434504879),(1179,4722929499347882573856),(1180,316932297315501116812438011930),(1181,316932297315501120111107112986),(1182,16040878255),(1183,234209172063862790),(1184,1693419988129865753),(1185,14020088508102268690461),(1186,9150639008432972570679),(1187,1116976274834137143),(1188,13208332681418425950255),(1189,9298023770806375309376),(1190,37783101309035418944249882),(1191,1071985919098314891),(1192,66497856761726133561598091),(1193,1004420377198420115),(1194,130853629116459),(1195,837755301188075542),(1196,842261101785858196),(1197,34759827313132582266470429),(1198,1139544862318485724),(1199,9335052420824927125704),(1200,136355885498585),(1201,1445686270402904086),(1202,130857789939882),(1203,1071959527598186666),(1204,15973458095),(1205,1139541563447935151),(1206,9335169527061367455956),(1207,11585073225236054728730),(1208,9187564043226314096814),(1210,9150638968851158327395),(1211,9335137998013873062076),(1212,121510666264714),(1213,616563963369134864528970277043),(1214,16106790929),(1215,34457559077345613054541842),(1216,138546586230899),(1217,1139544860908855483),(1218,13577871088677286715472),(1219,1711436585461702716),(1220,1572993),(1221,1094495120404332698),(1222,13577366650333239574576),(1223,999917328870465671),(1224,623997044287575755326850785459),(1225,1071953480082743435),(1226,16174784687),(1227,74962293218737005958660296),(1228,75264155666690047064072345),(1229,11437499272096353927190),(1230,869298093920813089),(1231,8634112159971199967296),(1232,9187577558973267247304),(1233,235853834747936),(1234,2176963526717463412742),(1235,136355885326525),(1236,9150454358654328242328),(1237,5313238789718540673049),(1238,1094477526070509718),(1239,7261870236196289693586831184281622),(1240,576524531696025650),(1241,106115422830746),(1242,139104060383445),(1243,1058470172212830383),(1244,8966117539351138853014),(1245,9335110971468977643707),(1246,1288079524898250777),(1247,133605831188693),(1248,8966135555399117086874),(1249,999917328870744214),(1250,995408229403074696),(1251,118209782145162),(1252,576529479565713515),(1253,576510785988304918),(1254,1747432393373311028),(1255,999919527894032538),(1256,10551929455767185498137),(1257,1094498968359362743),(1258,105565598990369),(1259,5111781311528574055189794104475704),(1260,8590655520),(1261,70374851756058),(1262,941335343838527514),(1263,8634076146574324023500),(1264,16980541660),(1265,1071979319411286161),(1266,1080981568514555993),(1267,76473450493254742402875596),(1268,13356005721448725102666),(1269,122608097108113),(1270,869298094524833945),(1271,96218744242310),(1272,8892402627797231239344),(1273,1288061931168702486),(1274,3911052058430999183366),(1275,9335124487216131956941),(1276,576491542320398358),(1277,66496823744058005826723980),(1278,70370891874326),(1279,3209985700644520198170),(1280,136352327991424),(1281,10201727009),(1282,3408000),(1283,869297543829495962),(1284,9187577554025263595719),(1285,130857656139978),(1286,869297544769020057),(1287,601710798849949524908637053062),(1288,869297544366366874),(1289,576493191252230170),(1290,119859250946183),(1291,999917878962176135),(1292,5906112537),(1293,1121530462130856089),(1294,9187523502581048852632),(1295,576490992228941846),(1296,8486502191785355919560),(1297,109413756493959),(1298,1035929081647349934),(1299,16175161566),(1300,1288077325875019802),(1301,13208413754460270772294),(1302,15772475614),(1303,2031745),(1304,74962256325246109491986630),(1305,1121530463808970968),(1306,1139547611231781084),(1307,563013732679901244),(1308,11585037213481465954351),(1309,1103450635766685756),(1310,9298280542513844240568),(1311,11437233557518913232918),(1312,576510784042172445),(1313,76473745663670222505738424),(1314,9298276039463033012434),(1315,114856808354507320143331388),(1316,76473229060259466683457736),(1317,1121530461929537689),(1318,1288149352677900310),(1319,8191340772507713495179),(1320,12550758446),(1321,1396163716999209010),(1322,9335174031208602861721),(1323,8781713157805590659276),(1324,1085498367919128681),(1325,98416425255046),(1326,133055068422323),(1327,299615645461891771488432029721),(1328,96718234826095207838384153),(1329,12886147105),(1330,122608432824353),(1331,116560246309013),(1332,133603213631642),(1333,12550815898),(1334,1053964373293752467),(1335,508942495779250208),(1336,563012083009585200),(1337,157234122432534),(1338,113643749955257344492838937),(1339,133605831123122),(1340,16175128798),(1341,106115422691473),(1342,139104933011676),(1343,9187573055923462799573),(1344,62871226962402128585384072),(1345,75264524642054431891226656),(1346,9335174000970892230833),(1347,9298276039462093471922),(1348,1040432681274515591),(1349,576496490189815840),(1350,4908892835657731628581331590660230),(1351,1032515441575166157706720935962),(1352,4206118886174890459159),(1353,139102986543292),(1354,2596430713750923623050349996458016),(1355,11142698173774585741350),(1356,136905372786896),(1357,1139540462862344379),(1358,999920078252826651),(1359,5111761502067953694259276987883546),(1360,12953297041),(1361,465521976665564922700389154838),(1362,106115489857593),(1363,576496490458316832),(1364,157786026164250),(1365,1117025214511497391),(1366,132503701946543),(1367,9298280542513911357624),(1368,59822521210098784730594229708680224808),(1369,794833676403340975668904558618),(1370,601707171555927807610074914994),(1371,139104932995265),(1372,864793393237540897),(1373,106115422879904),(1374,132504104689824),(1375,3763460089243790032902),(1376,1139547609688015048),(1377,9335174027361318961352),(1378,121510666248348),(1379,114857140314786375599095865),(1380,562985691509030944),(1381,981886981938348054),(1382,8892393620597640659089),(1383,1486237360491945994),(1384,224306345467980),(1385,576529479901274220),(1386,139103993299101),(1387,11806492703664504242205),(1388,3408064),(1389,139103053611165),(1390,4575296993366718709800),(1391,132502896591014),(1392,111834567592453645356679218),(1393,9150449853946866901047),(1394,8929066404873044705419),(1395,73148535482366097423524041),(1396,1085494518957662409),(1397,1666456664482406450),(1398,190229672321050),(1399,1085473625686147217),(1400,9187550532427432255689),(1401,1116998271174115361),(1402,1085498367919333552),(1403,1085497268139327633),(1404,8191327264457543311495),(1405,1080983769819512859),(1406,1139544311555875029),(1407,8191327264457341984921),(1408,16644980865),(1409,34155253821948813988233265),(1410,128655746220065),(1411,15973703895),(1412,138554573144173),(1413,8892371099301170544844),(1414,1121530463808970936),(1415,139104597409985),(1416,73450729886136376067539078),(1417,9335169526511745941680),(1418,66524816048153),(1419,69521167570066619963170950),(1420,4722884429266077171738),(1421,8966104026352293486731),(1422,1135024764043100249),(1423,1094505567107211466),(1424,133606435250378),(1425,1071983720075436198),(1426,1139516821147566234),(1427,11142342363015744405542),(1428,562985691509047338),(1429,76473450479736795956920521),(1430,1139543212648243401),(1431,1004408832326557871),(1432,846779546028187787),(1433,15089945594790528114737),(1434,119859653066785),(1435,126454038577185),(1436,132506923581610),(1437,4722776342875020197913),(1438,999917878961135639),(1439,1666466566462398514),(1440,100615582834826),(1441,599233709365912283561411625098),(1442,599233709365916789913845137612),(1443,85772108562520),(1444,8228225254555255160983),(1445,121510733349021),(1446,76472232778434254063411336),(1447,13651113095329265180691),(1448,1121502422705299632),(1449,936852638154358929),(1450,8781695141208057626798),(1451,8929061901822569136274),(1452,9187519002281500024982),(1453,130853696225326),(1454,1121465031054549024),(1455,12349276193),(1456,139100771532939),(1457,9187564047073665482928),(1458,136903762043084),(1459,8043744270028894847008),(1460,136903761952921),(1461,1121502421899804825),(1462,130857656139851),(1463,1121523865061171353),(1464,96718788498638895130804256),(1465,1094495120471548039),(1466,8966117539901095518355),(1467,11806479192865622065184),(1468,1139540462862344349),(1470,139103993299131),(1471,12684599412),(1472,1089974476467519658),(1473,1090000867967975594),(1474,2140056525022584700938),(1475,576524531696156754),(1476,9187577528181975089280),(1478,968376736504135827),(1479,806214706070511642),(1480,972895730300797011),(1481,85220741349398),(1482,1085498367919390891),(1483,105555263963158),(1484,1094503914685292727),(1485,16175054894),(1486,9335174031210750632136),(1487,103366643605651),(1488,13577348635934797389872),(1489,1288059731944095769),(1490,1067475172176052429),(1491,9335174031209609765079),(1492,1842040971433844776),(1493,1094478076094898330),(1494,792721505884709000),(1496,139104597450940),(1497,106115422945456),(1498,8966153550553824026798),(1499,891795198719352871),(1500,819738705199775883),(1501,9335174029561080512725),(1502,1585337445699477536),(1503,122607359090854),(1504,1139547611365736648),(1505,134156727574675),(1506,8389558332),(1509,1842034374364004401),(1510,13208413748962376736809),(1511,139104597278913),(1512,777460801270952862130995806248),(1514,208915598835772),(1516,36272091640008665385730100),(1517,121510599155912),(1518,106115489857681),(1519,7707632599821051413454918787891272),(1520,8966176086144348250251),(1522,1121529913046376658),(1523,1121529913046393045),(1524,1139543212648243404),(1525,1085498366040219808),(1526,1666430276136091730),(1527,1089990971155439762),(1528,74962256325246109492125894),(1529,15200693644017212915800),(1530,9335169527061703000269),(1531,12618090910408166268950),(1533,139104060408001),(1534,9335174031760506552529),(1536,1950089428668301334),(1537,819746951604134034),(1538,1139543212446843073),(1539,139104597016753),(1541,1121523864994062489),(1542,131957033476281),(1543,38690090848684714022527008),(1544,1558295504352665629),(1545,116009685147786),(1546,3910970980995000762378),(1547,6936818045462168944774),(1548,1058448728716075162),(1549,1094503917571219669),(1550,1572897),(1551,130853696299051),(1553,224854087524358),(1554,11806479223652350337056),(1555,14020966716623857033248),(1556,1747432393037717551),(1557,222657211752454),(1558,96718788228419618550841369),(1559,1819489987075645487),(1560,986394433816969373),(1561,133605831155925),(1563,544971292731113504),(1564,15973343398),(1566,8670987650769452613770),(1569,3506241),(1570,16980345009),(1571,8966176092743431536844),(1572,103366643761299),(1574,990879889489084564),(1575,7121289990348781879448),(1576,9335052420824927109274),(1578,8191327264457341853834),(1579,130857789948079),(1580,1085489568872742976),(1581,12953460817),(1582,8966135548799832473746),(1583,8486502191235264069766),(1584,190230142009403),(1585,1094498968963571890),(1586,73450582456316567458594962),(1587,1040432681274695830),(1588,71939609680754869359984774),(1589,9187451396604002050108),(1591,3800263492205931544586),(1592,9335151499467107565724),(1594,576487143736950822),(1595,11437499272096421175334),(1596,132504104689848),(1598,134706416558269),(1599,6752314572079763898519),(1602,576523980329312285),(1604,11585118260682304167978),(1606,1139531664621789362),(1607,8634058074443668545626),(1609,534848131166699065170480726152),(1610,13651113095330943262770),(1613,8781708649255543324826),(1614,9335174031210683621558),(1615,1071985919098724522),(1616,1179695),(1617,936845488912662575),(1618,75264635363083714307678375),(1619,16913399937),(1620,12886081569),(1622,12483526683),(1623,1080966175620202523),(1624,4722848401019082522671),(1625,1425552),(1626,7674710322558048206881),(1627,936845491194396808),(1629,207175479537516550),(1630,14966825135),(1631,105560699969583),(1632,13577668391508340703279),(1633,8191349782456284315798),(1634,1139547061408858300),(1635,824256600088977543),(1636,1135043461848514738),(1637,1085464278964977830),(1638,4722911482202137493536),(1639,130854434496666),(1640,1116998273120755879),(1641,8781690634858845749382),(1642,8966189605742276296870),(1643,1139543759182545066),(1644,995415378779332754),(1645,1059715361652860161445872271386),(1646,106115489947808),(1647,1139547061341700271),(1648,139103993348271),(1649,1099011915781652655),(1650,69521204589670402100715667),(1651,1117012564556595289),(1652,1139543212648317117),(1653,594282553597862061690189906060),(1654,224308023312483),(1655,8486484144393913065499),(1656,73450730043779953600913542),(1657,968374537145409671),(1658,1089998668676251814),(1659,8929070911221920907410),(1661,842273747645841542),(1663,16175194339),(1664,1139547611231781052),(1665,8486321992267675230262),(1666,67103352950441142543122578),(1667,1071983716719779975),(1668,8120827936),(1669,1139540462124204220),(1670,129205167063215),(1671,130307900006575),(1674,130307094601894),(1675,1058470171944280203),(1677,139104395952285),(1678,1139516821147680944),(1679,42041805158762564794876508823872733340),(1680,1121528814205984944),(1683,9150670557826466250928),(1686,132505379938449),(1687,13355929156955920621615),(1689,1121524415823773900),(1691,16913465473),(1692,1121502422369714342),(1693,35737819283481),(1695,136353804386393),(1696,14362026009),(1697,134704335896755),(1698,132507124957359),(1699,14362542169),(1700,15503966383),(1701,8597218688323234226386),(1702,139101174431920),(1703,139101174431919),(1704,1071962826535731375),(1705,76171477058537498595442720),(1707,96768768655403),(1708,15772401839),(1709,130857655730351),(1710,1585337445162156049),(1711,129204428857483),(1712,8117436688325892325524),(1713,1044952773643403353),(1717,138548935098401),(1718,73146875099735434166681735),(1719,106115221545120),(1720,4612208471722049142813),(1721,13208386729564038815782),(1722,9150454358654328373400),(1723,16175055023),(1724,130853696299047),(1725,119860794843274),(1726,1711471770840572020),(1727,74962293209700666021634215),(1729,8965941876972687024262),(1730,75264635363083714307678358),(1731,864776894657339417),(1732,9150666055327894225062),(1733,1071962825998852256),(1735,10470228001),(1737,106115489980449),(1738,1121514516997619865),(1739,16174768303),(1740,9150666051479267631279),(1741,981870491076845706),(1742,4612208486017445404701),(1743,128103306305670),(1744,1121528811319943351),(1746,15385679000908801212475),(1747,9298276039463032807607),(1748,4722848401019082498074),(1749,1139547061408899260),(1750,9335056924423077978290),(1752,106115422945455),(1753,138554908754131),(1755,8043694750228364476572),(1756,113643749955257346237980728),(1757,1099011914909573335),(1758,106114617442461),(1759,8191345281055143190685),(1760,8670969634171383144587),(1761,102815746990234),(1762,1094478076094898346),(1764,1094477526137757831),(1766,130854434496678),(1770,9298262511619103187123),(1771,75264635376620353927921863),(1772,1139547061408465073),(1773,1071985919098495146),(1775,7121285486749288890539),(1779,1135044011537268920),(1780,11437499272096421175318),(1782,1094495120404078731),(1784,106115154428032),(1785,103366643802259),(1786,14967038042),(1787,126456051392551),(1788,119857236893723),(1789,139104395731128),(1790,1139547611231748280),(1793,1139516821147631786),(1796,1630433370859986986),(1797,9150620988537844391975),(1798,136349106503727),(1799,1094495120403939478),(1800,1094502817254269129),(1801,28455182449),(1802,1396163716999208998),(1803,747731501535123798469728419846),(1804,869298093987987513),(1805,96718788444595699669393440),(1806,11437247068317056942099),(1807,8966135553199758000274),(1808,222109201014823),(1810,109412398870107956040917039),(1811,1062978719843737770),(1814,1094478076094898315),(1819,8892402629447102709964),(1820,91284894117785883143168038),(1823,563012083009462331),(1825,837770698042949747),(1826,222109000056931),(1827,1288131758478589974),(1828,224858248519735),(1829,1071959527598186635),(1831,1914089222441812010),(1832,1711471770639147115),(1833,213858971246598),(1834,563012083009732650),(1835,576493741612023834),(1839,1396207697397170198),(1840,106114617417881),(1842,96768768688167),(1843,1585335795894714385),(1844,213858702778378),(1847,1085464278963937319),(1848,35738154827808),(1849,130307094610095),(1850,8744747586220979339412),(1851,119857237680263),(1852,1139547611231649980),(1853,4722884429816101527578),(1854,97311141593120),(1855,13872496542763753201720),(1856,4612194960923368480800),(1858,11437526291494759424041),(1859,1396146124410372123),(1860,265740968001757190),(1861,38690238179429178918953002),(1862,8276139231400080858977336694308914),(1863,1139544860841803964),(1864,27179474962),(1865,1099011914909302966),(1866,1139543212648169648),(1867,28590456766482),(1868,129207582982319),(1870,4362567736),(1871,130857655943345),(1872,131957099831405),(1873,11585037196439035723823),(1874,97311141625888),(1875,4612203994514123972650),(1879,9335137999664952344752),(1880,851242456342454304),(1882,9335174031207529119901),(1885,1612380482799722566),(1886,1639378441600868427),(1888,1139547611097522352),(1889,508942496047685664),(1890,16980222109),(1891,576519582752784426),(1892,886401340035455312855132602406),(1893,292762566370123794),(1894,129208119910575),(1896,71939203622680774355091596),(1897,120409073868934),(1898,102815746990219),(1899,1071985917689413802),(1902,136343804387383),(1903,837769592356388891),(1904,68727597621280),(1905,130854434496657),(1907,14967070806),(1908,134702188167317),(1910,8855000141072093798432),(1913,15906332826),(1915,995398333932773533),(1916,6493974569610130817105),(1917,96718788228417418722279441),(1920,869298093987930257),(1921,136905372786877),(1922,1121528814340046993),(1923,1071985917689413819),(1924,131951059927087),(1925,106115422896282),(1926,2064513),(1927,128102769434758),(1928,16107307089),(1929,106115422945434),(1930,12953460782),(1931,222657211916315),(1932,9298262516566905512115),(1933,6493907012866672689184),(1934,131951060058144),(1935,139104395952315),(1936,111829881506892948957519927),(1937,69521204589670402100478086),(1939,76473450484240945608360112),(1941,1121528813870317752),(1942,981902378725490711),(1943,6287707926264115781526423093952522),(1944,1396214294466838550),(1945,576510785250131994),(1949,1558304301049856011),(1950,106113677860911),(1952,8966090515553142882451),(1953,10470162465),(1954,102265050841121),(1956,108203104088588605979025455),(1957,1966209),(1958,16644243545),(1959,139104463233217),(1960,67405547493827958780666004),(1962,136349643440160),(1963,119859250954267),(1964,14020660535082456449084),(1966,1585403418477854752),(1969,1135043455740772441),(1970,106115221397649),(1971,14966014038),(1974,8590647321),(1976,1837530776347484185),(1977,9298276039463033053394),(1978,599232500034174211926862971030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ca1f4c2071319 0x9044398211120a 0x33ec06482730f5a 0x2d0a26ec3db125e) (w 0x8fc1208b5f1726 0x24bc06480c10142 0x13743d688731312 0x9bc67d827307b6)) (q (w 0x127c31b8ad087b7 0x127c4f2839701fe 0x22c44fe8b670dde 0x2624531806310fa) (w 0x204c58e8bf689bb 0x1d4c37084dd105e 0x1b7c3ed44dd9312 0x81c3f287dd0efe))) (q (q (w 0x358c4f284e30aea 0x2b8228dc9890946 0x2624294c7530e56 0x18c1cb832c8bff) (w 0x1fcc6a387ed0fd6 0x22c42ff8a270a36 0x1d4c43e89230dc2 0xcb64c487fd077a)) (q (w 0x3c445a684dd0fd5 0x2c0508241072a 0x9bc00b80c90182 0x1e0436f87ea802f) (w 0x29e400b87ed0fea 0x2d7c4c4800b065a 0x32449783db0182 0x904050826f19f6)))) (q (q (q (w 0x15842944017844e 0x5c3d688730c26 0x32413982271312 0x9041ed892f19f6) (w 0x8446ef81f2802f 0xf6e6538034865b 0x36843d68f4b0069 0x9bc1398017065a)) (q (w 0x262420389fc802f 0x2d84078810f156e 0x2b7a26ec0170142 0x2da4066451b838e) (w 0xbbc20a452996ca 0x10562138da11312 0x15e420a855303c5 0xc9c02b8b490c26))) (q (q (w 0x146c001823f0a52 0x379c0e084fd04e6 0x5c137824109ba 0x3c423b8ae0882b) (w 0x26c56c89fd0e52 0x15e64c480a1019a 0x1dbc3b98c950ed9 0x3c416481dd00da)) (q (w 0x2b644fe872900c2 0x31401681711312 0x13f405084070af2 0x12cc59c8da10f5a) (w 0x3b5441b85eb0b52 0x10542f58db31e32 0x704001823f044e 0x137455787ad1bce))))) (q (q (q (q (w 0x5c137851b0482 0x3254405441584e6 0x32543d044dd901e 0x137407c87a50a37) (w 0x1e7c07c880889bb 0x2b644fe872909ba 0x2c941ed44dd9312 0x9cc35780168af3)) (q (w 0x1abe1f683dc8bff 0x9bc139832d0f59 0x301c2d484dc865b 0x184c08b8c7f0ac2) (w 0x2841208227182e 0x19ac6ac81c70006 0xcb43d6801704e6 0x9bc486899089bb))) (q (q (w 0x1b7e00b81c7082a 0x5c598840709b9 0x17fc19687ad0dbe 0xeec59a432d8f5a) (w 0x17ac39485a90b2a 0x2a3409780d915b2 0x43c3f5805111aa 0x101c65480c50136)) (q (w 0x89c0a2831716be 0x9bc00b80030482 0x2e5a028c32d03ca 0x188c01a40d98142) (w 0x3c43f980d909bb 0x105419680510592 0x3641618b6081b3 0x103c52740d9802e)))) (q (q (q (w 0x334c20d84e08587 0x248c660440f8c22 0x50c75080350cb6 0x17fe65387f30ff2) (w 0x329c0508b930591 0x14420a80170382 0x1d4650405181b2 0x1fe447a87d880eb)) (q (w 0x1fca06cc7f30f32 0xb0c40c465b997e 0x2d245b08ed50922 0x14a41f88355070a) (w 0xc63e85eb0bd2 0x26c24b80cc8587 0x17ac5b08db2819b 0x3341b484770a52))) (q (q (w 0x1abc2f540cd8006 0xdbc484436997de 0xafc15e82c3019a 0x5c19681e500a2) (w 0x37541938241047e 0x26421b7c26f0bd6 0x9bc20a836f145a 0x14415f801716c2)) (q (w 0x75c0ee859086df 0xc9419383a905d2 0xdbc04d8b611baa 0x79402882bf0bd6) (w 0x9bc00b8415065a 0x1e8c4e5880c86df 0xea447e87d88753 0x109c16780a1080e)))))) (q (q (q (q (q (w 0xb0c0668ca706de 0x79402882bf057a 0x8fc00b8415065a 0xaf42bc826f0482) (w 0x10541968051057e 0x1e644e587ec8753 0x109c1d482ed1312 0xb0c06680a106de)) (q (w 0x79402882bf057a 0x8fc1378017065a 0xaf415f8dc30482 0x81c45b401780a2) (w 0x1463f987f90fb2 0x32a2066c3510a11 0x326a15ec14500da 0xb0e30881cd129e))) (q (q (w 0x14e001805306a5 0x1eb2196c9890c9d 0xdbe5978da107b6 0xdbc3d68d370069) (w 0x2c046f8436f965e 0xea61208b2f053a 0xea45d9821d1191 0xdbe1b78b2f0136)) (q (w 0x23aa0e4c1c91c4d 0x23aa1d4c36f053a 0xb44e243db86de 0x2b14247816f1cee) (w 0x331430485c31dee 0x73c0ea8dad0c0a 0xb147858cdd0536 0xea41ed836f05d2)))) (q (q (q (w 0x1eb41d480351a6e 0x2c1c034436f965e 0x187c66643a98c22 0x353c13e85a907b7) (w 0xa6c1d48d3f133a 0x181430485c71a9e 0x16842318924882b 0xbdc20a4491937e)) (q (w 0x142637b84a0882b 0x184420a821118ad 0x14a61088e72882b 0x201424c89d10f15) (w 0x247424f86fb10e2 0x23740a2836f0faa 0xea469f84150f1e 0x14a430486050b8e))) (q (q (w 0xdbe6a7829b05ee 0xf9c3ac8f27091d 0x181430483f706de 0x184410882f70a52) (w 0x8443088d5086df 0x9b40df879a882b 0x18442f781f90322 0x139c3c445298422)) (q (w 0x10f441f87410f1a 0x35fc4eb86431ec6 0x6fc13e829b0a52 0x7e418a819103aa) (w 0x34dc30889690bde 0x1eb4108836f0fee 0xdbe2c18f108537 0x184409644e7872a))))) (q (q (q (q (w 0x4b60f2829b0422 0xa6e17b85511e4d 0xf9c2a88d1f1761 0x184469b8b0105ee) (w 0x18646fd87f88a53 0xa7409687ad006a 0x2d4410e8f088af3 0x13742bc8ca705ee)) (q (w 0x137609687ad006a 0x1eb426e891d0069 0x2e3c13b4579825a 0xa6c29446af8142) (w 0xd414dcd37043e 0x4b43d684dd0af2 0x28bc55b8f0c825b 0x237c7258d9a89bb))) (q (q (w 0x113415145298ac2 0x3c142e08a7f161a 0xd14279444d8ab2 0x6442b08c38868b) (w 0x1fe4284898c8af3 0x1fe451b87f08a13 0xc541678d590fe6 0x36142d482111a9e)) (q (w 0x329236fc033053a 0x1fc463f8d391476 0x1fe416781d11ab2 0xa741088d4f062a) (w 0x37c43f986df0066 0x137401a40339e96 0x27f201ac0330f5a 0x35dc01a429d8d5e)))) (q (q (q (w 0x1402019c12d0066 0x5c13c4035899e 0x2ad423480688d5f 0xbc42a886091756) (w 0x11a61208a7713a6 0x73c2c38d2d1355 0x1eb44c48dc503aa 0x9f453b80330fb2)) (q (w 0xa7c3c085a30bc2 0x289467f84691992 0x184c53c8d770482 0x1b7c16789308dbf) (w 0x332414f878102c6 0x289413e84690ff2 0xcc3ec8d7714f2 0x184c67f85a30b52))) (q (q (w 0x7c4d641638482 0x7445cf401f8042 0x2e7c00444699202 0x1f9c218877e8dbf) (w 0x195442186ab0612 0x2c42218c9890cb2 0x29a42e9893d09a6 0x904002846904f6)) (q (w 0x1fac0718c5488d3 0x1b405180af0f02 0x18bc650814b0286 0x2c9c71c80390cea) (w 0x1aac3cc86550cf2 0xc1c17781dd03ae 0x1f646e28207059e 0x2c28385270fe6))))))) (q (q (q (q (q (q (w 0x12c439a86a90006 0x24f426987ad0336 0x58c15580331312 0x9dc13e817b0c26) (w 0x29a4078824104f6 0x11cc29885628a4f 0x369c2f184231c3e 0x11a416082f103be)) (q (w 0x65400f89d314d2 0x90413d82770b46 0x7c5cc8562803f 0x90413d8613032a) (w 0x1fe46ce8798803f 0x45c17887ed0fb2 0x7c0048e2d021e 0x184c23481630066))) (q (q (w 0x16a44e983b114d2 0x7e12085270b46 0xbc43f68d9d0ff1 0x37144628ed30f32) (w 0x7c0f8818f0fb2 0x274c2d183b10b52 0xcc13d8a690a4e 0x372200fc6130482)) (q (w 0x1fb44678ed304fa 0x195c32a8a8f0d56 0x1e643fc814b0286 0x3c416789890fb2) (w 0xbc412082ef14d6 0x43e00f80a10066 0x26243ec814f0f01 0x2eac07880a10066)))) (q (q (q (w 0x43c71686df0182 0x1a143f2401f803e 0x43e4c487e10fbe 0x2c8a0a5c42d0e71) (w 0x3a3a0a7c5610326 0x9d20b1c3250b8a 0x2b343b741f18d5e 0x9d61038205103e)) (q (w 0x11ce19283c918a1 0x149e1948b6515f1 0x1d743cb81490ec9 0x4b609689888293) (w 0x168221bc497086d 0x2adc02545318b7e 0x12461d484908097 0x127a26ec4dd1311))) (q (q (w 0x1458b46858c32 0x1b7e2418bf48d5f 0x2dc22f9c0050be5 0x189470d46fb8c36) (w 0x1d7e2b08d068ebb 0x2ea3b2c6231ab9 0x186445540bb8c3e 0x1dce1c7883a8edb)) (q (w 0x135a19bc323066d 0x1c04744d78c46 0x72668781c8811f 0x1bb2187c44b061d) (w 0x25467246ed8c2e 0x1e260eb8a84812b 0x3d622bec5590af9 0x185c4e4478b994e))))) (q (q (q (q (w 0x122e312848a8c2f 0x15b206ccca701b1 0x59c021456d8c4e 0x9d60ff82748087) (w 0x142312c627126d 0x189c6354051994e 0xbfc4c4830a8c4f 0x2ee2e780ba8617)) (q (w 0x1312239c49708e5 0x155c4f344c58c3a 0x185630a8ad28f1b 0x262230dc61b0e85) (w 0x444021429b8536 0x446062883c8087 0x2dca3a1c61f1909 0x10b41ed479b8896))) (q (q (w 0x191608b86448f4b 0x1822077c17301dd 0x8446c54387870e 0xd61a580348fb7) (w 0x25e21a5c4cd0bd9 0x1bbc58e446b88d6 0x34b465944cd90b2 0x77c0eb85830b82)) (q (w 0x114a3f2cf03109e 0x114e2d08c33081a 0x4c402484711af5 0x21a41fa8859028a) (w 0x262422984b10a5e 0xfd62138033072a 0x55c3f08cb10f89 0x114e16780331312)))) (q (q (q (w 0x1f843e2846f0d09 0x22c4251446f8fd2 0x5943b747fd8d3a 0x23c20b2cea3104a) (w 0x1ff40b28763040a 0x20d41fa861282cb 0x75c2c181dd03a2 0x3c0c42782fd03be)) (q (w 0x13f43f285eb0066 0x10843138b1c85fb 0x26241b4888d084e 0xcc196823f002e) (w 0x125c15e84cc847f 0x1eb40198989047e 0x7740eb82cf0136 0x7c43548735176a))) (q (q (w 0xe5417e86131e06 0x28940ef81d70b06 0x32c43f8423f9e06 0x1eb401989890f8e) (w 0x89c11f8557176a 0xaf61678f03144a 0x213c0f88735196d 0x75c11f8577057a)) (q (w 0x11ba11fcf0303ba 0x2624696845302ca 0xcc1ca8427059e 0x17b41f98587044e) (w 0x77c0eb85810aae 0x2ed451285e90f5a 0x596781823f1bce 0x238467f80691249)))))) (q (q (q (q (q (w 0x28d44da84fd1242 0x213c2df88e91bfa 0x3c0c0eb816505e2 0x375a0b2c99503be) (w 0x3694356423f8b82 0x2e5215ec2d516ee 0xbf664f85450702 0x51e0a28133028d)) (q (w 0xda63c280a70f71 0x20c43c889410f85 0x114e05389f887eb 0x30c21080211b99) (w 0x240ce866a88df 0x254308809b08de 0xfd469b8d7c88df 0x5144d48a6287eb))) (q (q (w 0x1d0423783f51eba 0x317432186f10e6e 0x16842d48be71a6e 0x29dc04a8afd0796) (w 0x280204acc33064a 0x8461c43f59a6e 0x26c0628421067a 0x184404a803307ea)) (q (w 0xf2c5f38c33064a 0x8546c4409595fa 0x2f9c308819103f6 0x1ea21fac0950136) (w 0x11be40987d71482 0x11bc312890f0bed 0x5140b38d530fb2 0x334407580e90056)))) (q (q (q (w 0xfd462e808d1872 0xc94308809b10ae 0x34dc53b82271866 0xf2c2d083fb17ce) (w 0xfd604a8afd092e 0x2bf45f38d371ea9 0x4e21fac3f514c6 0x476090811d0082)) (q (w 0x1eb41968d710f31 0x7446ba45458ff2 0x844019861103f2 0xb3c7a6876c8aef) (w 0x358418a8d8f08de 0xa9c0cb8d89043e 0x34dc1d486110aee 0x16841fd85a917ce))) (q (q (w 0x1457e8095092e 0xfd40198c5d0ba6 0x5b43ed446f8796 0x7542c08f1c8aef) (w 0x3d0c2f781f9099e 0x26c1088d370aee 0x11bc04d8e610c22 0xcc62e808d0842)) (q (w 0x2f9c57e8c3307ea 0xfd604a83cb14ee 0x3b8c44b8f110ddd 0x7e40858211080e) (w 0x71c3088bc5059e 0x16a442b87f91112 0xfd404a83cb0b42 0x1e12085cafd14ee))))) (q (q (q (q (w 0xbac4d441c78dd2 0x11be0a28a631b1e 0x1e443c786250efd 0xf6e21e83da8bef) (w 0xf6c41889310fcd 0x14121edc3e50bee 0x18441538b5518f2 0xd243ec45058136)) (q (w 0x7421045f78882 0xf6a313c33909c2 0x2224120846f0bee 0x42c04d85050c4e) (w 0x16a404a83f50482 0x2bf453b8be70b42 0x184419283cb1866 0x1bc437386e4812b))) (q (q (w 0xec422081c71eba 0x125c5228d371112 0x42e120846f012a 0x6ec17889650c11) (w 0xf6e3088a0e838f 0x11bc1d48f1f0479 0x1082085c10b0482 0xca42ce833517e2)) (q (w 0x8f61d4861113c2 0xfd62d085df0841 0xfd4206859d0bd5 0x136463484b90546) (w 0x91412080cb0c22 0x14160298ca08197 0x1bc3f883950a11 0x329c28281ff044a)))) (q (q (q (w 0x5c46c787ad0fe6 0xba46278bb28a13 0x133c2f0866b0a12 0x12e450e450989ee) (w 0x1684298850916aa 0x15c0658411082e 0x2224194844107b6 0x18440858af1005a)) (q (w 0x324a02bc241012a 0x3ba477180cb8056 0x2dbc444841b0882 0x1844578809b09b2) (w 0xac077410b8896 0x18442208ee31dd2 0x1784004809b1b62 0x2bc412285a10216))) (q (q (w 0xae02b844b0c22 0x11047718a670195 0xac20c88890972 0x2543088af10896) (w 0x2912015c0570136 0x5cc6688f51038e 0x19ac77184b914ce 0x2541d486110882)) (q (w 0xac02b88890136 0x16417781368057 0x32843cc80f100af 0x1a3c31f89bd0286) (w 0x125c05387ed1e62 0x1844270817b0752 0x1e0412087b502a2 0xce41228095013a)))))))) (q (q (q (q (q (q (q (w 0xac42b809b0f5a 0x117446387568057 0x3232065c7ed0ff2 0x16a406540ef85e2) (w 0xec453580f10b46 0x105c26c84f7092e 0xea407786110b4e 0x253c0e1839e8217)) (q (w 0x3bc2e6810b0c22 0x125c01585a314d6 0x1f1a015c0950752 0x32a085c7ed020a) (w 0xec408588f709ee 0x105c26c85a30b52 0x184424b802b0b4e 0xc5400c807487b7))) (q (q (w 0x744004809b0f5a 0xe0c1b581bf039e 0x17841ed8b210d46 0x25457883290b46) (w 0xf5420b84e109b2 0x12321b5c6110b4e 0x12821edc4f9123a 0xbdc4588395080e)) (q (w 0xa6c304887d0f5e 0xca45188ec50aaa 0x105c30884d907b6 0xdac66484970762) (w 0xac04a83a90b4e 0xdae2bd8ca28537 0x1c609c807102e9 0x354c1edc3490c49)))) (q (q (q (w 0x15ec65a87f900e2 0x26c1d481db03c2 0x1c601987ad065a 0x101c42383db0ff1) (w 0xf6e01987ad065a 0xaf63f682bd0f8d 0x5140f187f903fe 0x1c409b8139008e)) (q (w 0x1eb419683a9092e 0x1c61ed80550066 0xf6e3fb8b150f01 0x11760a280531405) (w 0x17ac03882cf07b5 0x2746cf832d081a 0x6541368009012a 0x64404d8d430f5a))) (q (q (w 0xf54123803309c2 0xa6c113841709b2 0x350c4f086110056 0x1c614d802b0752) (w 0x15546c482730479 0xcb227cc6110aa2 0xcc04d87ad07b6 0x7440eb88cd07b7)) (q (w 0x16fc27c8609059e 0x9e227cc3a90c22 0x136c27085e10836 0x133c2f6441b8c22) (w 0xfd426c45098822 0x9cc136850907eb 0x106e2d086110836 0x25420d84f90b99))))) (q (q (q (q (w 0x106e03885a10536 0x7440eb8d2d0255 0x15546c486090f5e 0x184459183290b7e) (w 0x1c42d080950752 0x18244b481968257 0x136657483290a9e 0x65c11e855512d5)) (q (w 0x18442df812b09b2 0x142d080950752 0x1c420d8c5d011a 0xfd2095c29b0056) (w 0x268c34e423d8c22 0xe543e38df90576 0x6ac0e98393026e 0x329c1d4861103f2))) (q (q (w 0x267462b849706ea 0x18441518211197a 0x243c49d42bb832e 0x101c3e38df90fb2) (w 0x25a409b43f5994e 0xaec5b783f500ba 0x65c1d484970c22 0x6fc1cf42bb84fa)) (q (w 0xaec2a9889489b3 0x65c267850909b2 0xaee20884970c22 0x1e62267c6111871) (w 0x37e43f887f9129a 0x13e624b87c70fe6 0x4dc167814500a1 0x1740988d610a13)))) (q (q (q (w 0xea426787ad09f2 0xc54016807480bb 0x73c0e8809b0f5a 0x2c841cf84d9019a) (w 0x136c27b85e100ba 0x2bc4194823d0576 0x21c046812b148a 0x317400280070ba6)) (q (w 0x1c42d085a90836 0x1844015829b044e 0x376a015c095092e 0x17674c8611039e) (w 0x1c662e83b10919 0x1d66538497000a 0xc8c03a802d1945 0x74c0ea838114ae))) (q (q (w 0x26c30881c3039e 0x1c2066c4970f5a 0x33461e80070586 0x1e653849700ba) (w 0x1c616181c31879 0x48409b83810b21 0x7440e281d303aa 0x1eb41d48611039e)) (q (w 0x1c404d809d0066 0x125c04a80071002 0x3361a98ca080e3 0x1140ef813702e2) (w 0x14b46ed8003129e 0x2740388c3d0a66 0x125c308809b0f5a 0xcc40080950752)))))) (q (q (q (q (q (w 0x169a003c05d000e 0x38da038c3d5048a 0x125c308800705fa 0x4ae08585fe800f) (w 0x1f1c3f6864d0ff1 0x1fe460e8eec8263 0x4740a341c58f8e 0x132c4e94147828a)) (q (w 0x2422e8130847b 0x31340a281308537 0xcb414d82bb942a 0x27401984970752) (w 0xfd45ad8801012a 0x125c3088a45053e 0x89c11e8033012a 0xb0e13c827d04f6))) (q (q (w 0x1eb419680230535 0x268414f8359177e 0x200401584970bce 0x105c20682790066) (w 0x9ec11e82c31a86 0xa6e1ad886c84f7 0xb0e15481fb0135 0x9e4019861104f6)) (q (w 0xb0e30882c284f7 0x7ec3d68f051941 0x254308827b0586 0x39a13dc2790066) (w 0x4c419640e7842a 0x7f401984970f5a 0x125c308809d028e 0x73c0eb80330752)))) (q (q (q (w 0x4c40fe809a8263 0x254308827b039e 0x1eb2098c23d1002 0x5d40fe8f050256) (w 0x4dc09c8121008e 0x11e01981470c22 0x1540ba81211899 0x2a0452d412b80b2)) (q (w 0x14040fa83511966 0x11c0b281d703a2 0xac1d486110256 0x8f40198497000e) (w 0x138c400809d0142 0x169c13785ed1b3e 0x25420c8a450826 0x11e09880c9018a))) (q (q (w 0x195c34d82db0ff1 0x89c023840703ee 0x4c405084190b4e 0x11e0198497047a) (w 0x4c613984190b4d 0x37e4186890f1565 0x7e43e381ff0fb2 0x63c00481bd112e)) (q (w 0x16a413e85450066 0x169c2d182770762 0x4c4400812d0c22 0xcc2038497008e) (w 0x17ac7aa4165800e 0x101c096840d1a86 0x24e20fec26d0066 0x7fc3ec8df9121e))))) (q (q (q (q (w 0x63c4f781f90f8e 0x3c140e2423d8066 0x8f43d6832d1942 0x59411381fd148a) (w 0x200409680950c22 0xcc2038497008e 0xd642ce8f2282cb 0xc3c6ca844b114a)) (q (w 0xac04a85cd053e 0x11c04d818f0262 0x5cc03588da83fb 0x9b420680e901d6) (w 0x7f42d185a10012 0x27c0b2809b031e 0x200401980950c22 0x3c72035c0470262))) (q (q (w 0x7e444b82131952 0x4b400481bd0c22 0x26c0c780331002 0x6f4090409f808e) (w 0x84c4b481f9026e 0x4ac76881750256 0xaec19640eb8066 0x184407587ad0336)) (q (w 0xcc01583a9092e 0x27c04e806b008e 0x32a035c801012a 0x37140ea81cf0b02) (w 0x66a04fc61105de 0x27c08d8e771c96 0x9dc1d880f10bc2 0x274c53485a90b9a)))) (q (q (q (w 0x4c403587270482 0x125c3088801008e 0x11e003802b012a 0x17ac13e8a8b0fb1) (w 0x26245b284210b3a 0x10341ad406b9952 0xca40358a4509fe 0x76c16283ad0726)) (q (w 0x3b8c6cb81ff03b2 0xea425c89350376 0xa6a035c61112d2 0x7640ed8213075a) (w 0x3ae3088d44813f 0xeb403681450e35 0x7540e9829b072a 0x3ac653809f03f2))) (q (q (w 0x1d2036c3a90c22 0xc1ba806b008e 0x1c00e80190042 0x6640ce8095092e) (w 0x24aa03ac02b008e 0x584782809f9952 0x3174206806d0bc2 0x2d8c1ca8969000a)) (q (w 0x3a4c2e68075042a 0x84001837500d6 0x6640ce801d0032 0x11c0158497000e) (w 0x1eb200cc611012a 0x86650801d899e 0x1b6308806b9e0a 0x1ac3ec81c50039))))))) (q (q (q (q (q (q (w 0x3a4c2e680190c22 0xc5200ec095008e 0xa8410881f503a2 0x1e02035c6110136) (w 0x2a7c3f680759676 0x1f1c6fc85ef0f5a 0x1b4653806b1b1e 0x640038497003a)) (q (w 0x2540238e930b9a 0x745508020803b 0x6426740218032 0x27404387fe80db) (w 0x77c273871a8243 0x31342e9811d03ae 0x125c3088ca902ea 0x844c4801d0752))) (q (q (w 0x254036809b0242 0x31741d880ca8257 0x125c00380f10ba6 0x3a4c2e68f050b52) (w 0x4ac0238611012a 0x32c2848c4c8197 0x4840958f0500b2 0x84036809b0f5a)) (q (w 0x3a4c2d485cd003a 0x11c04a83a90c22 0x5d402b8170803b 0x1e040538aa28043) (w 0x1fcc3da8df70ff2 0x1eb409b816f1e0a 0x3c4c0dd81d3054e 0x51401089b305d2)))) (q (q (q (w 0x11c01583a90c22 0x8604a8121003a 0x15e4d982e919b9 0xe4c78880770651) (w 0xdd438d83950b06 0x73c0e981c10012 0x3c42036cd8f0592 0x24ac1ca858300e6)) (q (w 0x262403681d703ba 0x844ac8d8f00ae 0x1c1d486111de6 0x48400e8071092e) (w 0x14c7884007812a 0x75c0ef811b0b06 0x2a52010c39505de 0x37dc3ec8a1d10de))) (q (q (w 0x1bc1ab8d9f0f6a 0xca441b82250fe6 0x10428281db0726 0x162408d8e770092) (w 0x11c01580950752 0x1c400383950556 0x298c0f28497003a 0x7840ec836e80af)) (q (w 0x1b61ca813900b2 0x1eb203bcc5b0631 0x46c03b866b00ae 0x125c308802100da) (w 0x7403880190752 0x8600380950242 0x38418c82111965 0x298c38d405785d2))))) (q (q (q (q (w 0x8600e802100ae 0x844c48abd194d 0x29c4fe4021803a 0x3c3402bc7b50f02) (w 0x1c0788021028a 0x373404d4007808e 0x184400c801d000e 0x6612680a4800f)) (q (w 0x246200ec09b1405 0x18442a880e7146a 0x86003802b0752 0x2932023c43d10a5) (w 0xcc036c8850c7e 0x7440fc83da80ef 0x29630882cf03ae 0x285409b81710231))) (q (q (w 0x1eb40cd87350242 0x25430881f90136 0x7840ea80330056 0x29f4052860903b6) (w 0x32e24b80070752 0x7e4065809b1005 0x76c0ea80330c22 0xea453e80a50c12)) (q (w 0x51c03b40cb800e 0x32c05080c50242 0xcc4008a7d014a 0x125c00380950752) (w 0x2560ab87e680ef 0x1fda052cae30f61 0x1fcc065c7ef1b72 0x1d4c42185a902be)))) (q (q (q (w 0x3a4c2df891d0056 0x39e010800700ee 0x1fcc3a988430195 0x261418a40cb923a) (w 0x53452041198c12 0x25043c087450f32 0x1fb43da87c70fee 0x210c07380cb04fa)) (q (w 0x16a42df891d0ea6 0x125c01080771d26 0x29f2010c0070056 0x1dea03bc0070752) (w 0x1f02065c78710fe 0xf940658453008e 0x2ecc30385a91312 0x90415382f10f5a))) (q (q (w 0x26c62280ef044e 0x1c0108077038e 0x1e1d486110056 0x8604e81750271) (w 0x90404d846f1ea9 0x34dc78e402b9a6e 0x12e46cb82131952 0x1014308802b126a)) (q (w 0xae1d480070b36 0x84c023cf11013d 0x184449a84b91b2e 0x36dc1d1802080ef) (w 0x3b5c1c185010712 0x17a45b28443088e 0x125c30882a30bd6 0x14bc0208d7a8043)))))) (q (q (q (q (q (w 0x87c2a381e30b06 0x14bc1c48370813b 0x8a020c1e10082 0x268401784130822) (w 0x36dc00483231542 0xb2424b804906e2 0xd641b5402f8136 0x14bc5b285e71342)) (q (w 0x1040178f071d3e 0x12bc0cc8021013a 0x90412284970c22 0x1eb404d802b0592) (w 0xea4003859b00ee 0x1bc45ef86848043 0xe5c32b865511ca 0x29c3458143073a))) (q (q (w 0x1fe42fe87f30f02 0x329c2e785890f6a 0x5140708a62805f 0x27c2017cca1005e) (w 0x13dc22182a3043e 0x12c40178a33161a 0x1dc04d87ad0042 0x184416480f10056)) (q (w 0x1c2cd84050482 0x114c3c840218752 0x11bc1f286ef0f86 0x34dc1538395062a) (w 0xae3088d210b06 0x2814017c7130ea9 0x3845014077994e 0x1da04ec14514c6)))) (q (q (q (w 0x73c258809b0056 0x6ac0e181bb03aa 0x90411384a50042 0xea4003859b080a) (w 0xa8c5c48f548043 0x26a015c4071312 0x1844015807792d2 0xba4177859b0482)) (q (w 0x32ca010c0070042 0x112c0b88e9900e6 0x169419e85cd0842 0x366c1ea8323064e) (w 0x1240048d7b06e2 0xbbc0eb89271cee 0x12bc162804105d2 0x3bc24b86110386))) (q (q (w 0x1c0108a6b0752 0x74c0e780cc8057 0x16a402882cf058a 0x1eb415181711712) (w 0xea407789890136 0x8453584971cee 0x1040dd89668083 0x2872020c0210c22)) (q (w 0xeac04d81cf13e2 0x2a642268d97058a 0x1263088f0309ee 0xca421089dd0725) (w 0x17ac27d85990b82 0x262425883a9143a 0x1bc4388875480a3 0xe4c1ca84a300e7))))) (q (q (q (q (w 0xa8c028842716ca 0x6ec0ea81d30136 0xdd416283390356 0x10422082ef118a) (w 0x3c425289890092 0x84077849714d6 0x1c01584b10752 0x178c20685a48083)) (q (w 0x13ec5508cea8093 0x16942f3811b0796 0x12c453583a91786 0x75424b88ef06ea) (w 0x12417482c503a6 0x2e7c601405191d6 0x27e308842109be 0xe4c1ca80730941))) (q (q (w 0x178404f83350652 0x12402885990b82 0x74c0e78d21194e 0xb141ba81ab03aa) (w 0x23ac174809b11de 0x129430880410972 0xea401080ef092e 0x106003802b0962)) (q (w 0x1461748cdd0589 0x14453189e31951 0x1732028c611028a 0x13542d2842107e6) (w 0x46c6cd81f507aa 0x392c16282ef03ae 0x1c24b86110376 0x1ce53583a901de)))) (q (q (q (w 0x34dc039809b00ad 0x29ac07880510082 0x12c41d4802101de 0x1fca020c0070056) (w 0x2c5437687f71506 0x1fc43fc87810692 0x14a404d87ad065a 0xcc1e288c5080e)) (q (w 0x3bc24b8a6b0082 0xac25883a90042 0xbc32b4021800e 0x108405081f70057) (w 0x240d580eb07aa 0x1c7c3af84c909aa 0xa9c02485ef03f2 0x12943088cbd02c2))) (q (q (w 0x12c410880210066 0x17b2017c497000e 0x112c03582a10992 0x2406d8f408083) (w 0x105430887db0e3e 0x1c25884d50326 0x10342228a868093 0x184402481fa80a3)) (q (w 0xbc02080510422 0x25f2017c0070962 0x29c34583951532 0x1ed408587810ece) (w 0x398419082a71e1a 0x12c401782f500f6 0x1c0198021092e 0x1d2017c2111d32))))))))) (q (q (q (q (q (q (q (q (w 0xcc020c7b51e1a 0x1f1a024c7ed0f8e 0x1ed4786805780ea 0x125c017809b0fda) (w 0x72017c0330042 0x760a28aa11b7a 0xc64035c61100ed 0x51400e8f43043a)) (q (w 0xbc00e8d8f005e 0x363c3ed809a805f 0x1ce3088145003a 0x329c21380e3168d) (w 0x132426a80eb0842 0x1f6c4b485ef02c2 0x18441088e990962 0x91c04680070b3e))) (q (q (w 0x1d601780330042 0x1f1c24b80410fd9 0xcc01080750136 0x5a4024404180e6) (w 0x1cc02082f50266 0xbc1238091010e 0xcc01083a9092e 0xcd406d8420805f)) (q (w 0xc5419482a701c6 0x76c2cc85c30962 0x181c73c854b0aaa 0xbc17b88cb0c12) (w 0xbe00383a90066 0x18444b48c570c11 0xea462283a90136 0x1fe415e87d88083)))) (q (q (q (w 0x1f1c2e887d88093 0x1fb43fc8ad900eb 0x27e14386fa80ef 0x84017804100ed) (w 0x15c3da4041892e 0x1044c48a630fda 0x10624b8021005e 0x284531849700d9)) (q (w 0xaa44f0859b04ee 0x50a02bc3a914fa 0x1bcc24f830901aa 0x1d416a86ad0cae) (w 0x262408287f90fb2 0x1f1c53180570f02 0xb5431240579bea 0x26c0c884ce80db))) (q (q (w 0x1441928f2280eb 0x90c2d28d950b9a 0x15c03a80c507aa 0x1c010802f0082) (w 0x1d474c84b080a3 0xbc02080570136 0x12203bc021000e 0x84017807703fe)) (q (w 0x84c6af4049892e 0xbc654804880ef 0x1dc1d981f48093 0x6fc12180490426) (w 0x184404d80750962 0x1c020802f00ae 0x1dc02440c58042 0x31467980510012))))) (q (q (q (q (w 0x15c03a84b10136 0x1c010802f0082 0x1242a5896a8093 0x15c04d80750962) (w 0x1844010802f0082 0x297a003c0070752 0x1fcc3c087f71e9a 0xb843eb40218fde)) (q (w 0x4ca017c90f0f2a 0x2c242b84041823a 0x14616a87508093 0x2c6a02bc6690e11) (w 0x138c75d40c586da 0x24c04888a68197 0x3361a182548123 0x109c2168b730fd5))) (q (q (w 0x36e0128bac81ab 0x1f62071caa90285 0x1ed2073c79905a6 0x46e4fe80ef816e) (w 0x1a6c6f4885512dd 0x47632c863b0cae 0x1e12090cedf0f71 0x1fec3ee881114ea)) (q (w 0x1bc112412b9312 0x109c342406f83b2 0x5600a84bc825b 0x16042c1857d0a59) (w 0x1c67841318c22 0x33741644133800a 0x51e13f89cc8273 0x12fa0b2c0b11c39)))) (q (q (q (w 0x1e0a0b9c1a90342 0x174a0bacd21071a 0x111420f4193895e 0x1d320ccc0070796) (w 0x28646c3419b8c32 0x1de40ae877e833b 0x129c3e6419d833a 0x340c3de41a98f9e)) (q (w 0x71621688588383 0x1fac4ff88e310b1 0x1f044718864838f 0x71c42d89ff0f7e) (w 0xb24078891d0fd6 0x71e13e8227048e 0x2fa20ecc1af10e9 0x157466a41e38dbe))) (q (q (w 0x306c424832883fb 0x8f64bb88a0844b 0x29a212ac0051ad9 0x9044e98e1f0126) (w 0xe2c1c7858684df 0x63c0dd8ade84e7 0x1c6c2b5861a84f7 0x3dcc50b429b9592)) (q (w 0xaa62d487a48547 0xaee14782930735 0x1bc424e85670c29 0x39243c942bd8c86) (w 0x17c401787970066 0x13bc12786fe8587 0x18742ec8db909e2 0xaac17142db8b56)))))) (q (q (q (q (q (w 0xb6c15d82530586 0x14ec36086cd0d4e 0x1a7c30a87410e56 0x185c30e86430ea6) (w 0x10e432187370b56 0xaee3d3861d0866 0xaec32182bd17e5 0xaee3d385ab0c3a)) (q (w 0x21d415ece911c89 0x80c74b42c3835e 0x1692161ce250586 0x288216dc247134e) (w 0x1c19284430796 0x16fc3a4853085c7 0xc3e504841c85fb 0x2d94194823f0839))) (q (q (w 0x38fc4114321800e 0x17c729433d8faa 0x30b474443518286 0xd5e1958bb686a7) (w 0x36fa1acc2cf1549 0xa44545435b890e 0x1fc230436b8402 0x21f437580ff13fa)) (q (w 0x33632880cc86df 0x21f436d86ef154e 0xdd61be853e86e3 0x25721c0c5230c11) (w 0x41c4bb43898c02 0xe362908454820f 0x2ea1c9c3fb1ce9 0x3a521cdc18f0322)))) (q (q (q (w 0xabc4fc4107820e 0xbfc4c489fd154e 0xe8e01987d8873f 0x10821d4c1911871) (w 0x1eaa1d5c4c7181a 0xb221d6c0330af2 0x14dc28981ab1ca2 0x8bc1dc85968767)) (q (w 0x1c5c38c86290d76 0x69c2b4854115ba 0x31d41a0803b0022 0x1ca41de87051ae6) (w 0x129c763837b140a 0x61e0198186845f 0x2b221dcc5ab146d 0x1bea1e2c20f02a6))) (q (q (w 0xad21e5c2d5158e 0x1a443208c771cde 0x7f43fa43db8466 0xf960d78e8a83fb) (w 0x8cc11482310585 0xef41f2867d0e2a 0x2d9441942c38c1e 0x1fd21fac4850902)) (q (w 0x2a744d8440598c6 0x1fd2206c2331632 0xf6429844119b4a 0x16744c144159cf2) (w 0x16a40e3441787b2 0xa9c53d84170b42 0x37cc4d982c5082a 0x15842ad893d0376))))) (q (q (q (q (w 0xc640a283150066 0x71e10884b905da 0xcc0e381bb19ad 0x351c7a58b46838f) (w 0xd1c6514211890e 0x158c67a834d0676 0x1410884990c26 0x1efa108c1c70f5a)) (q (w 0x3d3c108433b8c46 0x178454d81c303a6 0x75466282a1113a 0xc5467b8005032e) (w 0xcc1768cd7039e 0x27fc19d4197838e 0x2a47a589fc83a7 0xa8466e81451e9e))) (q (q (w 0x73c18a81d5198a 0x335c0cb80f105da 0x16fc6ba40a98066 0xbb4019889d039e) (w 0xc643c489a8832f 0x35d2108c2ed0066 0xcc54d8e7903b6 0x27fc3e0433b85da)) (q (w 0x5543ba43478f4a 0x176c4288a52869b 0xd340aa842d0ec2 0x181411385a9068e) (w 0x76c07882c5123a 0x38466e827d0542 0xc5c18c8abd0272 0x3cf401982ed0fd6)))) (q (q (q (w 0x5ba09cc1c70f5a 0x347410e833b0252 0x4e40cb89b30422 0xb478d41c78152) (w 0x7841888ac51cee 0x74c094816f1a02 0x3c41538ab71cf2 0x5140e3827d1366)) (q (w 0x65c16282270422 0x1fac17680a90272 0x9c011402d8066 0x238400484d109a6) (w 0xb408b84670c26 0x4a40b780cf1892 0x14c42df85250962 0x26cc1538e79082e))) (q (q (w 0x65c1628211038e 0xcc17680a90272 0x9e01987b48047 0x1fd2016c61f0945) (w 0x169c3fa40a99992 0x47608e8142819f 0xec4252858f019d 0x4e626e8f4a8253)) (q (w 0x5be16b822d056d 0x289a0cbc8a70fe9 0x3a4c3fa41c7892e 0x78609c860e83a7) (w 0x1f8a099c1330fe9 0x8463f487e10772 0x1afc4ed87410b19 0x363a16bc1390c86))))))) (q (q (q (q (q (q (w 0xc460a28a631b7a 0x32a218bc6110971 0xc6630883171dc6 0x27618c809b0139) (w 0x363a055c1570155 0x26c5328319803a 0xc6618c8a628677 0x6f44c9846d0099)) (q (w 0x1362d380df0daa 0x1343088d8303f1 0x21e4003861100b2 0x12c40198407053e) (w 0x55c10981e5075a 0xcc65483190676 0x32a400e8f42809b 0x6f610b8b6a803b))) (q (q (w 0xd1e19d82130039 0x12c474985c11e09 0x307a1a6c611089a 0x16a430b43b98c22) (w 0xee472a84a51d26 0x2c143f4834d0fc6 0x13404e834702ae 0xcec18c801d037a)) (q (w 0x1844466401d828a 0x27609c886a809b 0xada15dc2bb0f45 0x287a19dc10505aa) (w 0x4e458c823303da 0xd1e47c87f483db 0x92a1a6c3d10fe9 0x16943fa424b8b12)))) (q (q (q (w 0xf4625787f48773 0x1fd220ac5890b91 0x162425a44179112 0x106e2cc87f48833) (w 0xc1a186c1390619 0x162412443078272 0xf762c483dc8493 0x127a210c1390945)) (q (w 0x16fc3fa44438272 0x114e2e187f4888b 0x176222ec1390bad 0xf3c3fa44618272) (w 0xf5e1eb87f4879f 0x1fd21eac3d50fe9 0x4e42b944678b3a 0x121609c857088df))) (q (q (w 0x1282246c1390be9 0x9043fa449d8272 0x127e2e087f48483 0x1fd2122c2450fe9) (w 0x4e418442438486 0x128609c85748613 0x1fd2251c5890da1 0x162425944af9316)) (q (w 0x12d62c489608967 0x1fd2264c13913b1 0x29143fa44cb9382 0x134609c89f8899f) (w 0x1d3a269c1391175 0x16244b644d58272 0x136e57e87f489b3 0x214a26ec1390c85))))) (q (q (q (q (w 0xff43fa44e78272 0x13be09c875287fb 0x21f227cc1391409 0x4e41de44ff8272) (w 0x140609c8a12877b 0x1fd2282c9bf0fe9 0x11fc3fa450994ee 0x148609c89fc88ff)) (q (w 0x2f7a291c58915cd 0x16245a245258272 0x14be5d387f48a53 0x1fd2299c1391859) (w 0x31943fa453b96ea 0x15062c48b568a7f 0x21622a2c8d70fe9 0x2c843fa45478272))) (q (q (w 0x154e2c48ae48a9f 0x171a2aacc470fe9 0x4e443045638b12 0x15ce2c48a3c8ae3) (w 0x1fd22bac139170d 0x338c3fa457b91ee 0x16365b987f48afb 0x1c6a2c7cdbb0fe9)) (q (w 0x4e434545918272 0x166e2c48daa8b33 0x1fd22cec7270fe9 0x34043fa459f9b8a) (w 0x168e2c485ca8b43 0x37622d2c5891989 0x37f43fa45a78b12 0x170662e87f48b7f)))) (q (q (q (w 0x1fd22e1cded0fe9 0x4e435f45c7973a 0xd3e1a787f48b93 0x2e0a2e5ce0f0fe9) (w 0x38443fa45d18b12 0x176609c8cb08baf 0x1fd22edce790fe9 0x3ad43fa45df91d2)) (q (w 0x17d664e87f48bdf 0x3a2a2ddc1390b75 0x4e463a45f78272 0x17fe09c87228bfb) (w 0x272a300c13919b5 0x4e429e460f8272 0x186609c8f328a7b 0x3bea30ec1391cad))) (q (q (w 0x4e47ae461f8272 0x189609c8f6c8c47 0x193a321c5891701 0x4e473d464d8272) (w 0x19462c48f748c9f 0x226a32cc5891e9d 0x4e443146698b12 0x1a6e09c89568d17)) (q (w 0x1fd203cc13900f1 0x4e42ee46a3904e 0x1a9e2c489168bbb 0x1dca32fc1390cbd) (w 0x162436f46a98b12 0x8e62c482388d7f 0x16da366c6f90fe9 0x16242a645b78272)))))) (q (q (q (q (q (w 0x174e2e987f48a9b 0x1d6a034c0690fe9 0x10dc3fa46d18272 0xd7e09c835e886f) (w 0x276a36ac8330fe9 0x4e456546df8272 0x35e2c480d68dcb 0x1fd2374c5891685)) (q (w 0x240c3fa45318a62 0x1c462c48db28df3 0x1fd238bc13915ad 0x4e458c471994aa) (w 0x6de09c81b68e37 0x1cf238fc1391675 0x4e446847238272 0x1cd609c8ec68e4f))) (q (q (w 0x2ef239ec1391481 0x7c3fa47458272 0x113622687f4803f 0xa72248c4910fe9) (w 0x1624570429d8272 0x43e2c4810e8e93 0x1fd2266c1390999 0x16245f7474d94d2)) (q (w 0x1d463cd87f48e9f 0x26c2234c4690fe9 0x8fc3fa47538272 0x1d5e2c48cd6847f) (w 0x1fd23adcbe50fe9 0x2443fa475f94fa 0x46e09c811a8123 0x2a9a3b0cb1f0fe9)))) (q (q (q (w 0x4e4028476d8272 0x1dce09c88f280a3 0x1fd2003c0070fe9 0x3143fa40d581aa) (w 0x1c603887f4818b 0x462024c1390091 0xbf43fa41198272 0xdae09c836a85fb)) (q (w 0x36a23bcca430fe9 0x64c3fa477b8272 0x89611287f48327 0xa6a16dc2db0fe9) (w 0xc843fa429b8272 0x1dfe09c8c0e8643 0x1fd212ac58904a9 0x26e43fa478597c2))) (q (q (w 0x6660cc87f48f13 0x29721a9c13906a5 0xa8c3fa47938b12 0xdc609c83708547) (w 0x1fd2171c2e30fe9 0x16240f1426f84de 0xdbe09c836e83c7 0x8ba0e2c1390389)) (q (w 0x4e41e5422f8272 0xf9609c83e48797 0x1fd2161c1390585 0x4e420643f587ea) (w 0x7600e87f48273 0x1f82206c6fd0fa1 0x16263ee87c51472 0x1bf614f89990221))))) (q (q (q (q (w 0xdca3cdc4dd0e81 0x8cc26847ab869a 0xef42538e4e8fb7 0x1fd621688108fcb) (w 0x35ca3fdcc110f4d 0xd1424247fd89ca 0x3d243d8434588de 0x2c0a237c7cf0f9a)) (q (w 0x8cc08747ff873a 0x3d243d948018f66 0x1e82401c7df0fc2 0x8cc3b94805829a) (w 0x206621384c8901f 0x1bc20aec15d0ed9 0x1b84277482789ba 0xfe407246e197ee))) (q (q (w 0x87418940e5864e 0x20be1b38436864f 0x2b44185861f05b9 0x10b43d387e70eea) (w 0x52426e84c90d56 0x175c1a7857e85bb 0x187e14387d88aff 0x1fac70681490f4a)) (q (w 0x1eb430285a90afe 0x88410f821503ae 0x121c2a88cff15ea 0x10b4264457f91c2) (w 0x1e9638283bc8eeb 0x514302827d0551 0x154448582f71bf6 0x101c26442a98fd6)))) (q (q (q (w 0x1fac3fb82a9085a 0x258c36842a9890e 0x1f640048337128e 0x73c1648149022e) (w 0x89c2e081ff0442 0x2346028587134e 0xd3c2c784050142 0x1c1a68cc30bae)) (q (w 0x96c470857f0552 0xaa624184870aa2 0xd3e2e085d308ed 0x1fac216861f09cd) (w 0x33fc1a7834d0fee 0x16a417b8b130c22 0x75c12d8f1f13c2 0xd3e2a882a90c12))) (q (q (w 0x1ad43ec8edd0611 0x34b40a482cf03c2 0x11fc1a785590f5e 0xaa430482f71a36) (w 0x2ff42c342a98aa2 0x120c0eb8ac309fa 0xaa43af84450b42 0x109c22142a98aa2)) (q (w 0xd3e26e86f10096 0xd3a1d3c3a715ed 0x238427e83a70292 0xaa432c84870aa2) (w 0x15fe078864e88ff 0x35cc3b6825d0b25 0x1f343e287cf0352 0x6a6277872b0e06)))))))) (q (q (q (q (q (q (w 0x193c2ca80f108f5 0x5240d4447b8466 0x1ebc782838308f6 0x13bc39585a91a36) (w 0x13f456184e30cb2 0x3c0c0e884b30d1a 0x3c7c2a88609059e 0x11fc4f085c50552)) (q (w 0x3c41d88c508353 0x11bc119864f0b2a 0x6a4308855b0f5a 0x16a412d84e309fa) (w 0x1a34277872b0e06 0x278478181d10966 0x3c7c2a88609059e 0x9d20d4c2a908fe))) (q (q (w 0x8cc400830b0bb2 0x814738427584b6 0x1eb413a87c50ec6 0x1604696855b0292) (w 0x78435a81a90b0e 0x16a42e284b30d1a 0xb3c78181d703a2 0x182468d8f1f13c2)) (q (w 0xaa432c855108fe 0x1e54052815c8353 0x220c40a415d8f8a 0xad42ec86990fc2) (w 0x1a44320815d0466 0x337c35387ad03c2 0xb3c32c825b0966 0x6a42cd82fb05e2)))) (q (q (q (w 0x79c18342058552 0x1ad43d68699050e 0x8cc32082b50d22 0xb3c0eb83da83cf) (w 0xaa40f081a90b36 0x9d407b804e84eb 0x96c0f0864f03ce 0x166c17d82f1059e)) (q (w 0x25a20f3c2a90352 0x6a42cd82050ab2 0x3dc32742758552 0xb3c32c81e70f2e) (w 0xaa40d4859b05f6 0xb3c32c825b02ba 0x6a42cd82fb05e2 0x26c218415d8552))) (q (q (w 0xb3c05b86131c8e 0xe242d482fb05e2 0x75c0ae82050ab2 0x196413a81a90b36) (w 0x10720f3c7eb0552 0x15fc62843db892e 0x96c43780a50136 0x10c420381e68863)) (q (w 0xca41f6827507b6 0x14b40f184c70712 0x156457a858102ba 0xbec0eb81d1040a) (w 0x1afc2cd82cf05e2 0x154415486590352 0x1f543e484e682bb 0x2840d4c4d10466))))) (q (q (q (q (w 0x3a612d82a501d2 0x1b8c39b8bf70255 0x2ac6f4868f023e 0x5140748ab91a7e) (w 0x2b12055c25b0fd6 0x57405540e985f6 0x1362055c1451216 0xc942a8859b01d2)) (q (w 0x349a08fc15d01d3 0x18340a483a50442 0x242c2a884150652 0x8cc3a9412b828a) (w 0x139c0d487c90802 0x4ac1fd860d15e6 0x1fac2a880ab023e 0xe42055c1451216))) (q (q (w 0x16a40a2890b0aa2 0x2ae0ae80e90156 0x166a074c2fb0b35 0xca41aa858703ae) (w 0x154441a83f108a2 0x2ae05584b513c2 0x2ac08fc2f10b49 0x34fc0ce40ab8aa2)) (q (w 0x67617d84068257 0x16a43f5842d09cd 0x242c2a88605012a 0x75c5a941a9828a) (w 0x234072812a83c7 0x180c1f582db0772 0x5240f18d2d08a6 0xbc417d82f7054a)))) (q (q (q (w 0x154412d80ab0352 0xbdc0ce40ab828a 0x166c034860881cb 0x57405580e50aa2) (w 0x96c0a2890b02be 0x2ac55b84068157 0x4ae27e83a681cb 0x15440958adb1a35)) (q (w 0x2adc0728ca90257 0x8544b840ab8156 0xe542c840e59a42 0x676055834e8293) (w 0x1a43f540e981d2 0x182426e86f10e8a 0x2ac17d855101d2 0x3a60ce87f702ba))) (q (q (w 0x349a0cecc370fb1 0x15443048ac51a16 0x6a617b821f156e 0x79e3ea895b0f4d) (w 0x6a6074815d0351 0x193a102c7fb1021 0x2ac42de427585a6 0x199431c872f0e1e)) (q (w 0x3b22152c27f0506 0x2ab43d681850402 0x1c0c2b283af1cfa 0x164c11582a509de) (w 0x1f1c17886050b52 0x2ac2a885f10aca 0xaa6277872b0e06 0xaa20bfc17f0f19)))))) (q (q (q (q (q (w 0x12cc0bf85cf120e 0xaa60d487d902ba 0x294167876d0f89 0xe262a8859b023e) (w 0x96c1c482a90fdd 0x1f7a154c1a90156 0x9d6677879f04ea 0x6ac3468c8f0549)) (q (w 0x25bc15a828701f6 0x17c42b282d30e46 0x1ad411984b30156 0x1cac38181e10c82) (w 0x6a4154827509de 0x20021c4c15d01d2 0xb3c34686050b52 0x3ec38d864f0356))) (q (q (w 0x154412d83890fba 0xaa4259815d0352 0xe2625387a081f7 0x18142d4817f0a35) (w 0xe2415243918aa2 0x7443b6868d050e 0x3ec3cb8391059e 0x13bc381872b04ea)) (q (w 0x159425982a90466 0x6a407480ab0be2 0x2bac07240fb82ba 0x1544302859b0b52) (w 0x9d40a487ae84eb 0x1564055825b0466 0x9d6277872b01f6 0x106411e8ac50c11)))) (q (q (q (w 0x154407284f71e06 0x1acc458849c81cb 0x8f605287c50612 0xaa623088450611) (w 0x1ebc1ca82750479 0x3942cd811f059e 0x154412d80fb0ab2 0x6a407480ab02ba)) (q (w 0x3ee14382a881cb 0x160a08fccff03a5 0x1544222811f0292 0x9d6143876c847b) (w 0xaa6074815d1bf1 0x1dec62c89450ed9 0x2c4c3d686110aae 0xe260d480ab19be))) (q (q (w 0x160c1ca80ab0b21 0x154415483890ab2 0xe263bd87ac8553 0x1684155811f0f5d) (w 0xaa40a484450aa2 0x47e07280ab04b6 0x1684738819d0fcd 0x154408f81ff03ae)) (q (w 0x47e07281a90156 0x140c2478ea504e5 0x1db20cecac50a0a 0x1f640ce8f1f014a) (w 0x57412d855919fe 0x3940d480e90156 0x296407d419d823e 0x3c7c30487d503ae))))) (q (q (q (w 0x2962139c0ab0aa2 0x1f5405280fb1cfa 0x3a943ac40fb84b6 0xbc430283f7091e) (w 0x2ac0ae855101f6 0x67413981a901d2 0xb743f540fb823e 0x123c139c37700d2)) (q (w 0x3abc1fb81ff0442 0x1f1417886090c0a 0x5742a8819d01f6 0x47c07281a901d2) (w 0xbc40eb823c81f7 0x154412d80fb0b42 0x349a07dc0e50156 0x57456281d70292))) (q (q (w 0x2ec42a8860301d2 0x8f405580fb0b52 0x16a45d882f103ae 0x394055825b01f6) (w 0x8840ff82728157 0x123c1c58d270352 0x574562860507ee 0xb3c2d080e90c12)) (w 0x2ae07285510156 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(3,14967038066),(9,10847144907794660253719),(10,886396504000112936418603008072),(11,1121499123834839191),(12,34456525938062699905761286),(14,9298280538114655928353),(15,122058341539954),(16,74962256289173870957944864),(17,139102583791803),(19,1581110),(21,10589566137372479602730),(22,1585333595194130464),(23,1135009371148263485),(25,1581239),(26,131957033328807),(32,544759510679549847462585991314),(33,72845861093901949281116299),(35,16107700368),(36,111230473644551594700505136),(37,139104932995288),(38,8523400165387843002538),(39,9150404801458388541468),(40,4612172442925231636512),(41,792721505549164683),(43,2957639),(45,66498483964537087903039633),(46,129207784693935),(52,121510666362994),(53,14966825113),(54,563016478237351968),(55,72543223887200860568289416),(56,1017931725836279922),(57,14966857761),(58,127008559784089),(59,129204361502859),(60,9150666050929243381894),(61,869298093920854161),(66,1135026965348057115),(68,116562393759893),(71,8634076146022420242579),(72,1139547605325471858),(74,136352327729185),(75,63475173277808086433841299),(77,14966702233),(78,62129386946608),(79,96718677800160054364004384),(82,9150449853955188408377),(84,1135043460707270770),(85,16980516919),(93,1035949972367917177),(98,8670956121169920614514),(101,1612416770911297606),(102,8701374097776521122779507722526746),(103,124258908258418),(104,1657386792527913033),(106,986362543550120025),(107,138555109056627),(108,96723363809152957745061920),(109,6493974576208073072775),(110,55919313131750608245760140),(111,828762948696744074),(112,106115422748817),(113,409872648215150614),(115,105563585749051),(117,132506722230447),(119,12214525975),(122,224852074258438),(131,1139543212648005808),(132,282277532887434866873424109578),(133,14631256091),(135,70730646814484620961644594),(136,75264487744112170787782809),(140,911200341589567198147782778960),(141,100061396860954),(142,477898052143236709364678213654),(144,981886985562406939),(146,4612095889977903415318),(147,1135043453592993824),(148,97863179329587),(149,1139547611096916113),(150,193528610136096),(152,596758434229920724387456475306),(153,1035946121862733938),(156,549711876442984031727257051178),(163,213309618331703),(165,13872496542763753201751),(167,1040455772226838663),(172,9335174030109896605879),(173,15772164271),(174,139104395943991),(175,136352328237113),(176,106115490054319),(177,1139547609620979900),(178,11437373171306787553299),(183,11585073224685896048666),(185,1612345298024603689),(186,1121528813870227632),(188,27112407080),(191,1139543212648317146),(195,9335169528157993132184),(198,747746613329252432615714406440),(201,1058472916428152946),(203,1139547609016713330),(204,968391028141899890),(205,8389558380),(209,891425031574052344718489616454),(216,32340684347767820887670790),(218,2140029501773875068934),(219,18136064244229308351201298),(222,9187347839653445312657),(224,8634112154473641828406),(226,66526292607008),(227,132506923524311),(228,129207784399023),(233,1099002566376079474),(236,91277847448039477437923375),(240,432),(241,114361894174865),(243,5030498142552763128111198561034272),(246,4243016879570935824406),(248,1121499123901980838),(251,10552519497145680920598),(254,1058472919313989746),(258,104581233963596472277155899),(264,623994323982949520452337795132),(269,122607359049881),(274,1058472920589369458),(279,2515303550009019421672902249234470),(284,569519521498012310903213572211),(287,75264155639667351533183090),(288,102816619585650),(289,100617327632498),(290,102816350888050),(292,100067571810419),(293,102266595065971),(296,921139219441970303187357958226),(298,6863013050369096867955),(311,8338910223695779127410),(312,5050894465311299362994449282572462),(314,544971293066715168),(317,1085470326815842439),(333,563012080190840864),(334,6789226010846232313882),(337,623996741539576004203577925746),(338,503677388511116232134092336718141211484215),(349,9150666010240803037212),(350,513466439257415698),(353,4612194984013112729647),(363,4612203982416341590042),(365,614085060385566118166249226354),(369,1121522765482598514),(370,4575067281746565595164),(382,76473745587105728426328178),(387,1441187618913452080),(388,1441187618913452064),(389,1441187618913386528),(390,1441187618644951072),(391,616567892562534070508934848722),(392,11745296417),(395,122608500039855),(396,14966521889),(398,1468229558783762438),(399,4464621008333423632416),(400,75264155635162102235725938),(403,869298094524858513),(406,1004408282301333551),(411,999917328266371207),(413,11585118278275161350194),(414,74962034730071763123576897),(418,911160140858078926698029940784),(419,1062978720179241074),(420,138548934615101),(421,9187555036026388283559),(422,120410953375858),(423,139104932995104),(424,14352854951277199802385),(425,792301272364108075936348577798),(427,675614719956541479),(428,106113609998393),(429,9335052420824390131869),(431,96722847007572817363796000),(436,981884784526180375),(437,292759817054060569),(439,50032745381907),(440,37781330209929661776109594),(441,8634076146023963771018),(442,4575283480918904700968),(447,891425033308082321392344514600),(448,1139531665628430507),(451,1139531665762771132),(452,783685163061567514),(454,3283862732437419278342),(457,74055451198996003905839258),(460,213310893596689),(461,999899734335611001),(463,2398342472750273396758),(465,1499200),(468,130857387352239),(469,594281647309393281481826574486),(470,127005874454574),(471,35737886392352),(473,940943844543340039500693594210),(474,34759827421229969580310534),(476,134154512908402),(478,424),(482,563012080190840849),(483,846853145309220564801958363154),(485,940931153109909574208018931744),(486,999917329071677587),(487,120410819158130),(488,129208120270962),(490,118211661160562),(491,120410684416114),(492,121510397894811),(494,981901281160478835),(495,19647221532258393701564422),(498,4612167936026800963631),(499,1139543212849234077),(500,111225787599529898595065903),(506,75264155662188648540119154),(510,9335020892325443477618),(514,1017933926738837618),(515,12886179873),(518,8855301948774091194429),(519,8523413698176286384262),(520,15385147570105457541179),(522,136355885252723),(523,842271545871089778),(524,15705333875),(525,134705409843314),(528,193519952724000),(539,990912328974811250),(543,1414163272303001629),(544,12550643851),(545,23623041056),(546,139104933027954),(550,75264524642091273383190642),(553,139104664330354),(554,224306345377817),(558,1693419988130267224),(560,1693419988130267192),(563,134704335839346),(564,1076463127560872050),(565,121509659238538),(569,1139531116678127770),(570,67103500542408130997485714),(578,1657386792527921200),(581,96722588789153246367678496),(582,1711436585663037500),(584,1099002568859426930),(585,968376736571383955),(589,139100771664026),(590,23622975520),(591,136905641074802),(592,1657386792259289136),(593,8781713153402778771571),(599,986406529451376754),(601,15436898419),(602,136355885293683),(604,130854837248175),(610,544997684231733304),(612,720928),(613,8338928240844812271730),(614,1135024764042739744),(615,9298276030116244635762),(616,30790016974870),(617,409875950105526298),(618,48384350666807),(619,226506979254304),(621,1139534964968824946),(622,413),(629,122608499794073),(631,420),(633,4427691511731091611700),(634,891425031574052344718489354278),(636,416),(639,428),(640,32438948806682),(642,124259646742642),(644,124259109585010),(646,8855486620552499224726),(647,104580274723929877732089915),(656,2147696662),(657,69823657419017042332819571),(658,940872213216484013512457814088),(659,75263823593769874975285383),(660,579423041886100378984556101747),(661,130857655722129),(663,9335174018015335997554),(664,1139547610090717298),(665,11806208973589042167833),(669,8191345281052122964082),(670,940872213068901052623679529032),(671,68312389450507019835555954),(672,6863013045421294633075),(674,9187577556224219463794),(675,5906235424),(678,1058458625931436147),(679,129208120066162),(681,6899902034917157068915),(682,8671010165468786425970),(689,1117027413601517683),(694,4464621020978478514208),(695,1657393389933232205),(696,517972787932479526),(697,9298280541413661147251),(698,63779392733266),(699,1071962825931563153),(700,15503646895),(701,1139547610090455154),(702,1099009712664731762),(706,1085494517279613073),(708,777497074875311477968066723887),(710,986407080079450226),(711,1099002568590942322),(712,655392),(716,43982612807702),(717,1139547061341356147),(718,1099002566443196530),(719,846779546565165170),(720,1139547610761625714),(721,9298262517118539980915),(723,1139547057784496243),(731,1117019166324744326),(733,931043344219167655751412285492),(734,921139219441970303187357696050),(735,1139547610493157490),(736,8338874179505261527154),(737,986406527370879090),(739,9335174027361318928498),(740,32989308665882),(741,986406526230118514),(744,1062978718233084019),(745,124255217016946),(746,124523824041323385426673696),(748,481918149437308975),(749,1139547609687883890),(750,1059731987518848873676346228762),(751,1139547609419415666),(754,8855473083357954695207),(759,9335174000970690699378),(761,1035948325248360595),(762,9335174026812368273522),(763,4611951761045328355370),(764,9335052420824926757018),(766,26391433527334),(767,50033618018336),(768,129357461045743320324898842),(775,50033684881430),(778,68727597850732),(779,68727262290027),(780,50032946708506),(781,68726725025851),(782,32989308600346),(784,76472675203001665288863776),(785,193530690732064),(786,712729),(787,71939609680764767179522183),(788,213856219643910),(789,13651153631026661179442),(790,216055242899462),(791,218254266155014),(792,26038665256),(793,4206132400272307453970),(794,222652312666118),(795,224851335921670),(796,27447951400),(797,3449143),(798,16644243488),(799,3514655),(800,3547451),(801,846779546498056307),(802,986391134678147211),(804,126456722931745),(805,118477903405421912725274630),(806,122607827943471),(807,517946946456313882),(808,569516196250901509626647462003),(809,16643727447),(810,3383583),(812,139104395731059),(813,131954280636463),(814,1121530462063755417),(815,50031738748950),(816,26374209576),(817,777458383419313630123598921768),(819,7504798598752878648182125481050152),(820,7505115550093174195750185911320626),(821,1004405532986228875),(822,19797540904),(825,20065976360),(828,3383599),(829,3481903),(830,3547439),(831,4206100871776380977175),(832,213310893555784),(834,193522435817504),(835,102814874484870),(836,1085473625417654417),(837,66527433523256),(838,1139543212648317098),(840,3547447),(842,4427506839406015479832),(845,102265050628118),(847,68727597850684),(849,1017933924591100018),(851,9335169526511544582259),(852,8744756610466489933939),(855,8486470650642897944723),(856,111834973357709642949214290),(858,3547457),(859,3219787),(860,3099395317538511470598),(861,218258695880776),(862,3318087),(863,9335169526510470668403),(864,224306009833544),(865,3318091),(867,3318099),(869,3187019),(870,9334894775044410531954),(874,69823546729544850863652978),(875,120409073991837),(877,8389328928),(879,6107578394),(880,517963990832963606),(881,3514711),(882,119859249938454),(883,3383643),(884,579423041849184339849221587059),(885,3514715),(886,37783101309038718351695904),(887,8389263392),(890,1414234198319259698),(891,3023201),(892,1139547610493419634),(893,11806479192865622130720),(894,75264487708083373768818841),(895,1000367381845531653392973578280),(897,3449191),(898,3481959),(904,138554908500083),(905,3416427),(906,3481963),(907,1441187618846343197),(908,9335174009766783688818),(909,517946396431958042),(911,409860005374984217),(914,1117024663345430617),(915,36574286156372784414244886),(916,3416435),(917,3449203),(922,58830449360938),(924,13872496542763753201752),(925,7084252354570109820987),(926,50031738748957),(927,1932092074401251350),(929,544998782937718813),(930,193522167373856),(931,1117010367815032890),(932,111834272426527470155358258),(934,102816619380850),(935,981904029939548275),(936,9187464955233519591538),(937,63779392602162),(938,13356577748428912345130),(939,1139513522277138547),(941,1121520566325100658),(942,11806425149670160719904),(943,139104932823154),(944,1071985919434244210),(946,193521630052369),(948,11142090152090762821673),(950,35738154893344),(952,15973343271),(953,481917599077490714),(954,8120885280),(956,76473745564587181741637746),(957,481918149437284378),(959,4464621016580431929376),(961,1121528813870252208),(962,8670956105778502656114),(964,8191340775807120490610),(965,1711506412973932604),(969,116010692010099),(973,381),(978,359),(981,70730351788231059991249010),(987,12953460783),(989,1121528814138876080),(1001,544757697290689817830759743628),(1005,517946396499173398),(1010,517973337956999210),(1018,1117012560395837527),(1022,108203325485551235583762470),(1023,4169342507561641214001),(1025,7261682063566002567025611843829807),(1026,128653330300961),(1027,1135024762164027481),(1031,4243233054552609906714),(1036,1777696),(1040,747746613439941906456316862506),(1043,353),(1046,139101174235281),(1047,8670960626972464095346),(1052,8634076146574324023435),(1056,1288079525166710806),(1061,119311441690777),(1062,1035947773545725979),(1067,1040455773166362759),(1069,1080990364070625361),(1070,8781496958632446058671),(1071,378344154973241384),(1075,15503966254),(1080,3547423),(1082,11142297321521979711530),(1083,1085496715363197073),(1084,828762948495417479),(1085,11806425149669892284448),(1088,67103352950441142543343768),(1090,3506368),(1091,8523395679932774555783),(1093,11437526296992653131814),(1095,1080995317913796655),(1096,109962371203209),(1097,74961592138866218084008086),(1100,16175161519),(1102,16980541611),(1103,2629947),(1105,1044962122311065775),(1106,1121523864993988761),(1108,9335137999664885547210),(1110,1121530463808848073),(1111,1139513522008596634),(1112,3514721),(1113,2892097),(1114,1558308699096408090),(1116,120407060603014),(1118,409872650094469162),(1119,1292566082363932698),(1120,707150362641645626),(1121,8120885328),(1122,102814874558598),(1129,3210026233591258021926),(1132,2547999),(1133,130853696299147),(1134,139101174358176),(1136,139103053766856),(1137,1117010367546597430),(1138,3416445),(1139,1121496924475826326),(1142,1139516821147631770),(1144,396352505363431456),(1149,127005875372207),(1151,1139539913308070065),(1158,127005875364010),(1160,562985690770702365),(1161,6899911046515867697290),(1162,132506923581627),(1164,9150670558927857172656),(1165,1035930179346415643),(1167,842274297670213779),(1171,130857655943357),(1172,777502516148493539412450148399),(1174,130853629116465),(1177,8486484158686758821927),(1178,130854434504879),(1182,16040878255),(1183,234209172063862790),(1184,1693419988129865753),(1185,14020088508102268690461),(1186,9150639008432972570679),(1188,13208332681418425950255),(1189,9298023770806375309376),(1192,66497856761726133561598091),(1193,1004420377198420115),(1194,130853629116459),(1197,34759827313132582266470429),(1198,1139544862318485724),(1199,9335052420824927125704),(1201,1445686270402904086),(1202,130857789939882),(1204,15973458095),(1207,11585073225236054728730),(1208,9187564043226314096814),(1210,9150638968851158327395),(1212,121510666264714),(1213,616563963369134864528970277043),(1214,16106790929),(1215,34457559077345613054541842),(1216,138546586230899),(1219,1711436585461702716),(1222,13577366650333239574576),(1223,999917328870465671),(1227,74962293218737005958660296),(1229,11437499272096353927190),(1231,8634112159971199967296),(1234,2176963526717463412742),(1239,7261870236196289693586831184281622),(1241,106115422830746),(1243,1058470172212830383),(1245,9335110971468977643707),(1246,1288079524898250777),(1249,999917328870744214),(1251,118209782145162),(1255,999919527894032538),(1258,105565598990369),(1263,8634076146574324023500),(1264,16980541660),(1268,13356005721448725102666),(1269,122608097108113),(1270,869298094524833945),(1273,1288061931168702486),(1274,3911052058430999183366),(1275,9335124487216131956941),(1277,66496823744058005826723980),(1281,10201727009),(1283,869297543829495962),(1285,130857656139978),(1286,869297544769020057),(1288,869297544366366874),(1293,1121530462130856089),(1297,109413756493959),(1299,16175161566),(1300,1288077325875019802),(1301,13208413754460270772294),(1302,15772475614),(1305,1121530463808970968),(1311,11437233557518913232918),(1315,114856808354507320143331388),(1316,76473229060259466683457736),(1317,1121530461929537689),(1318,1288149352677900310),(1319,8191340772507713495179),(1320,12550758446),(1321,1396163716999209010),(1328,96718234826095207838384153),(1329,12886147105),(1333,12550815898),(1334,1053964373293752467),(1335,508942495779250208),(1336,563012083009585200),(1337,157234122432534),(1340,16175128798),(1348,1040432681274515591),(1352,4206118886174890459159),(1353,139102986543292),(1355,11142698173774585741350),(1360,12953297041),(1365,1117025214511497391),(1373,106115422879904),(1374,132504104689824),(1375,3763460089243790032902),(1376,1139547609688015048),(1377,9335174027361318961352),(1380,562985691509030944),(1383,1486237360491945994),(1384,224306345467980),(1386,139103993299101),(1388,3408064),(1389,139103053611165),(1390,4575296993366718709800),(1396,1085494518957662409),(1398,190229672321050),(1399,1085473625686147217),(1400,9187550532427432255689),(1405,1080983769819512859),(1407,8191327264457341984921),(1410,128655746220065),(1412,138554573144173),(1413,8892371099301170544844),(1415,139104597409985),(1425,1071983720075436198),(1427,11142342363015744405542),(1428,562985691509047338),(1429,76473450479736795956920521),(1430,1139543212648243401),(1433,15089945594790528114737),(1434,119859653066785),(1435,126454038577185),(1438,999917878961135639),(1439,1666466566462398514),(1440,100615582834826),(1445,121510733349021),(1447,13651113095329265180691),(1450,8781695141208057626798),(1452,9187519002281500024982),(1454,1121465031054549024),(1456,139100771532939),(1457,9187564047073665482928),(1458,136903762043084),(1460,136903761952921),(1462,130857656139851),(1463,1121523865061171353),(1467,11806479192865622065184),(1468,1139540462862344349),(1470,139103993299131),(1471,12684599412),(1474,2140056525022584700938),(1478,968376736504135827),(1480,972895730300797011),(1485,16175054894),(1488,13577348635934797389872),(1489,1288059731944095769),(1490,1067475172176052429),(1492,1842040971433844776),(1500,819738705199775883),(1501,9335174029561080512725),(1504,1139547611365736648),(1509,1842034374364004401),(1510,13208413748962376736809),(1511,139104597278913),(1512,777460801270952862130995806248),(1514,208915598835772),(1516,36272091640008665385730100),(1517,121510599155912),(1518,106115489857681),(1525,1085498366040219808),(1526,1666430276136091730),(1533,139104060408001),(1536,1950089428668301334),(1539,139104597016753),(1541,1121523864994062489),(1545,116009685147786),(1546,3910970980995000762378),(1548,1058448728716075162),(1550,1572897),(1551,130853696299051),(1553,224854087524358),(1554,11806479223652350337056),(1555,14020966716623857033248),(1556,1747432393037717551),(1557,222657211752454),(1559,1819489987075645487),(1560,986394433816969373),(1563,544971292731113504),(1569,3506241),(1576,9335052420824927109274),(1583,8486502191235264069766),(1584,190230142009403),(1587,1040432681274695830),(1591,3800263492205931544586),(1592,9335151499467107565724),(1595,11437499272096421175334),(1596,132504104689848),(1604,11585118260682304167978),(1610,13651113095330943262770),(1615,1071985919098724522),(1616,1179695),(1618,75264635363083714307678375),(1620,12886081569),(1622,12483526683),(1623,1080966175620202523),(1625,1425552),(1629,207175479537516550),(1632,13577668391508340703279),(1633,8191349782456284315798),(1635,824256600088977543),(1637,1085464278964977830),(1639,130854434496666),(1641,8781690634858845749382),(1644,995415378779332754),(1646,106115489947808),(1648,139103993348271),(1651,1117012564556595289),(1652,1139543212648317117),(1654,224308023312483),(1657,968374537145409671),(1661,842273747645841542),(1666,67103352950441142543122578),(1668,8120827936),(1669,1139540462124204220),(1670,129205167063215),(1674,130307094601894),(1675,1058470171944280203),(1677,139104395952285),(1680,1121528814205984944),(1686,132505379938449),(1687,13355929156955920621615),(1689,1121524415823773900),(1693,35737819283481),(1696,14362026009),(1697,134704335896755),(1699,14362542169),(1700,15503966383),(1701,8597218688323234226386),(1702,139101174431920),(1703,139101174431919),(1707,96768768655403),(1708,15772401839),(1709,130857655730351),(1717,138548935098401),(1719,106115221545120),(1721,13208386729564038815782),(1723,16175055023),(1724,130853696299047),(1732,9150666055327894225062),(1733,1071962825998852256),(1735,10470228001),(1737,106115489980449),(1738,1121514516997619865),(1739,16174768303),(1740,9150666051479267631279),(1760,8670969634171383144587),(1761,102815746990234),(1766,130854434496678),(1780,11437499272096421175318),(1785,103366643802259),(1787,126456051392551),(1793,1139516821147631786),(1796,1630433370859986986),(1797,9150620988537844391975),(1801,28455182449),(1802,1396163716999208998),(1803,747731501535123798469728419846),(1804,869298093987987513),(1808,222109201014823),(1823,563012083009462331),(1825,837770698042949747),(1833,213858971246598),(1834,563012083009732650),(1839,1396207697397170198),(1840,106114617417881),(1842,96768768688167),(1843,1585335795894714385),(1844,213858702778378),(1848,35738154827808),(1850,8744747586220979339412),(1855,13872496542763753201720),(1856,4612194960923368480800),(1858,11437526291494759424041),(1859,1396146124410372123),(1860,265740968001757190),(1862,8276139231400080858977336694308914),(1864,27179474962),(1867,28590456766482),(1870,4362567736),(1872,131957099831405),(1873,11585037196439035723823),(1875,4612203994514123972650),(1880,851242456342454304),(1886,1639378441600868427),(1888,1139547611097522352),(1889,508942496047685664),(1890,16980222109),(1893,292762566370123794),(1894,129208119910575),(1899,1071985917689413802),(1904,68727597621280),(1905,130854434496657),(1907,14967070806),(1913,15906332826),(1916,6493974569610130817105),(1920,869298093987930257),(1927,128102769434758),(1928,16107307089),(1930,12953460782),(1931,222657211916315),(1936,111829881506892948957519927),(1941,1121528813870317752),(1942,981902378725490711),(1943,6287707926264115781526423093952522),(1949,1558304301049856011),(1953,10470162465),(1954,102265050841121),(1956,108203104088588605979025455),(1963,119859250954267),(1969,1135043455740772441),(1970,106115221397649),(1971,14966014038),(1976,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e133801304c9 0x1e72072c4fb0df1 0x4f40f640e9829a 0x20b420340fb827e) (w 0x172a08fcf43028a 0x14fc20285d3011a 0x111459688ac827f 0x12d20a4c5430b8e)) (q (w 0x72c20c419d8bc6 0xeb20d4c00919a6 0xa1c18441cb865a 0x8f639f84fe83db) (w 0x1fa2139c2110fcd 0x261a154c02f0e76 0x22cc3a242dd8f36 0x9f414e432d83da))) (q (q (w 0xa1c216856c853b 0xe4606482548717 0x4da1d2c7ff0b21 0x9f453740898112) (w 0xe9e4038830826f 0xbe154802f0f89 0x399a154c287073d 0x1f521d6c98d0dee)) (q (w 0xe841d64205840a 0x173412383b8875b 0x4be09a812f07f2 0x1eea10fc21f1a41) (w 0xb3c08342478432 0xa1c18681ed03fe 0x47e243811e820f 0xc321dcc2d3087d)))) (q (q (q (w 0x277a1edc6b5125a 0x101c3b643f1892a 0x1d7a1fbc02f0fb2 0x122430543f980d2) (w 0x1c24c43fb87e6 0x10c610981f28803 0x54e1078153075d 0x12f42cb832b1721)) (q (w 0xf261e48328887f 0x50a21ec43d0991 0xdc00c4451917e 0x1a44514826b1c2a) (w 0x414228446f90e2 0xc1618283a488a3 0xe96103820115b9 0x1efc414809f0fa1))) (q (q (w 0x28b223dc82b0fc6 0x57c537447f800e 0x123e17f84898fe6 0xebc03281eb08dd) (w 0x50a25ac0b703c2 0x4455f44c79e2e 0x8f4215803701fe 0x13661dd86e10a42)) (q (w 0x139e0598189135d 0x12c41aa8bdb1dad 0x16fc2ef889d0ef2 0x1844222875f0922) (w 0x12460e6868c86ab 0x164227ec21516c5 0x85402345039e22 0x11e3088d5b0426))))) (q (q (q (q (w 0x1f1a1bbc3770651 0x28a40788ccf0796 0x743ec87b50ff2 0x1ad427c88e50c22) (w 0x26c02381e110e2 0x1e00384270fd6 0x1c3af84630a61 0x26c20080470962)) (q (w 0x14b473a83f6800f 0x6fc4db827d010e 0x53c2f684170012 0x127c19480cf09f6) (w 0xd9c232846d08e2 0xf443b085451a2e 0xb2023c6110bea 0x7143fb402d885a))) (q (q (w 0x53e14e876c810f 0x39c2ee88b10e89 0x2dc3da80330fb2 0x1f1c24b87eb0142) (w 0x32b47a18521195a 0xee43ec41c58fee 0x1ed44738033044e 0x19045398a290142)) (q (w 0x1e6465681e110e2 0x3d0c24b87eb0f8e 0x5b40de41c5838a 0x99c46c8142837b) (w 0xf2e0a687a2853b 0xfde3f1840d0ed9 0x1722045c08b0265 0x1f4429083f704be)))) (q (q (q (w 0x6945e843f7881a 0x1ad4320830b0612 0x103639284c88617 0x3c42231c0b709a1) (w 0x18d228dc5471dc6 0x294c1358e210312 0x3b2c2fe453f816e 0x15463b8826a8a8f)) (q (w 0xc4a2bfc0bf1985 0x17720fac1f50dea 0x4b420f45839162 0x11a4309412d9162) (w 0x16960ea896488d3 0x7822dfc0bf083d 0x1efc3d685e51802 0x174e0ab87e28b8b))) (q (q (w 0x72a2ebc4970f11 0xcc0ac41cb8066 0x14ae2af852a82b3 0x1eaa2eec55f1ab5) (w 0x53439e45e3892e 0x17d615586e48bcb 0x180e00680af0c6d 0x4fa23bc34d08ed)) (q (w 0x2a846b5407180e2 0x18360ab87e88c17 0x35ca30fc1550eed 0xa4c31846658f4a) (w 0x13743558c25075e 0x172412f85208d1f 0x1b4645884428d33 0xad22e0c3d10b81)))))) (q (q (q (q (q (w 0x18ec3208de90606 0xad611984ef03c2 0x2fb2117c22f0fc9 0xdc4738445988b2) (w 0x2d9451942e185c2 0x2d94795437182ea 0x29c14e417582ea 0x73c0eb82c88dc3)) (q (w 0x8cc14586e0839f 0x25bc44f81ec8517 0xd7e1af87d88dc3 0x1bd60dd84b902be) (w 0x164474e80cd1ce1 0x27d2066cc430992 0x117c36f803b0782 0x1ae237bc4ff0dd6))) (q (q (w 0xd0c1b083b70782 0x1bbc36d845f0dbe 0x13fc37586190ff2 0xd8410a83e686c3) (w 0x179432f8799001a 0xffc7b384010c22 0x125c6cb810b0f8e 0x1321b0c8990fe2)) (q (w 0x345444e860503ae 0x3b3420c404d8322 0xf0624b84010966 0x21743fc829b0f8d) (w 0x319c6c485e1009a 0x215c45182cf081e 0x1fcc30881910916 0x1f641b084dd0d56)))) (q (q (q (w 0x158a026c3c10066 0x75444e87811b2a 0x7ec0fc845504da 0xb4430c87f91796) (w 0x1f1c08584c90df6 0x1db40ff82cf126a 0x1004308827d075e 0x1fcc1ff8f67092e)) (q (w 0x1f641b084dd0d56 0x104c13b41f98066 0x164c27182270bda 0x33843f884a70cca) (w 0x5ec65285730b52 0x13bc39584970802 0x7c472141fb8fde 0x7ee24b840103f6))) (q (q (w 0x9e4721866b138d 0x1fc213bc4970802 0x9dc0bd87fd00ba 0x10040fc81fb0fee) (w 0x13bc38187f3092e 0x1343f783c106c2 0xa840dd835e809b 0x1f1c05387810dea)) (q (w 0x184413e8c7704d2 0x1fe20fcc17b0f6a 0x6ec3ab864316fe 0x2845c8875283f7) (w 0x7ec3e3865f0466 0x197422580350b52 0x7e43da8f67114a 0x1aac0f08691009a))))) (q (q (q (q (w 0x125c200836109ba 0x3c4535403587fe 0x1c7c05387c70a42 0xffc7b380350f02) (w 0x1f620fdc04d0f6a 0x3c414282779422 0x26f429082690f32 0x1a4427f863f014e)) (q (w 0x51c3ec435f83c2 0xb3c01c862913da 0x343cc80ad0f02 0x197c38f896f0e36) (w 0x1f1c0858c770bca 0x51e0f086410d22 0x117c1e0c03b1975 0x1fcc0f283e78eca))) (q (q (w 0x137427f86eb0de2 0x2cc1ff8f6706c2 0x103e02687b5015a 0xbcc50681ed0421) (w 0x30641638799059e 0x1482108c0f101f2 0x1e043fb8211081e 0x7e40a3835f03f6)) (q (w 0x137435581e10d22 0xd8402687b502f6 0x125c20083ff1ece 0x1e6407c83e683f7) (w 0x283401a815e8423 0x2b405387810422 0x89c13582650166 0x5ec0fc814703f6)))) (q (q (q (w 0xffc7b384970802 0x1bc435587f303ca 0x1a4427f86eb09ba 0x1343da836103c2) (w 0xd43088dcc806b 0x42c4aa871a828f 0x1ed401a81470f8e 0x125c2008611009a)) (q (w 0x14cc1b58178806b 0x28c3da86350c9a 0x1c7c355806500c6 0x1fca026c4dd0cbe) (w 0x51e0ff82070f06 0x26c3c0804d0f8d 0xd43d683ff1ece 0x13dc57683aa809b))) (q (q (w 0x9b419c84e109be 0x370c16280f1118a 0x271c1778f670c22 0x220fcc3ff0882) (w 0x5ec2708b8d0672 0x6ac0e181ef0832 0x1004308844103f2 0x1b9c33c87ad092e)) (q (w 0x50c1bc838c83f7 0x3e4221849d08be 0x22c435586e70caa 0x6ac6e1426d8d66) (w 0x5ec0ca81ef118a 0x19e43d681fb03e2 0x34840ea81f883df 0x7fc10387f302ea))))))) (q (q (q (q (q (q (w 0x1b9c136879903de 0x1e041ff8f670d56 0x194326804d0136 0x5d601a87ad00c6) (w 0xfcc77986271189 0x34841b884190e22 0x1fcc43b812b1a5a 0xc3443d81ff028e)) (q (w 0x125c200861104fa 0x1eb4650864d009a 0x1a1a0a3c175006a 0x51c0f88493032a) (w 0x342c0374147809a 0x3642518af11122 0x75c0ed8221039e 0x125c200861100a6))) (q (q (w 0x26c0b8804d0f5a 0x124c0ca8009006a 0x3284019804d03e2 0x51c0ba80350f5a) (w 0xd2476087f280a7 0xc34184887b03fe 0x5d40a3805304fa 0x14e01a87ad0c9a)) (q (w 0x132429086190719 0x3e4032806300df 0x14f43fc40d98f32 0x116c025858b094e) (w 0xe5c1bc87f30346 0x10d421d84550662 0x1b2424e84c9084e 0x3fc61586370e1a)))) (q (q (q (w 0x173c032806300de 0x1bac26e87410de2 0x1fbc277870309fe 0x3d9c24b840100a6) (w 0x1eb404d878107fe 0x10f43fb404b806a 0xd404d87810096 0x89c69d82768097)) (q (w 0x1a4413484d103d6 0x5ac66e405383c2 0xa143ec8a0705d6 0x148465080f100a6) (w 0x12c3da80a701b2 0x1eb404d8781009a 0xd61ff8f67006a 0x12e3b582f500f5))) (q (q (w 0x192a026c0a30c69 0x364c60e40538c5a 0xc6403580350136 0x2a845014035806a) (w 0xd64268406b9b1e 0x1ed2037c2330c9e 0x269206cc03301f6 0x190415b861d035a)) (q (w 0xf445aa40fb83c2 0x18b436241478aba 0x5d615d87a882e3 0x87417a8f0100d5) (w 0x76e0a28bdc839f 0x4ec3488e5f1995 0xf942e481e10f5a 0xcc3da8f450466))))) (q (q (q (q (w 0x4f4327413b900a 0xcc3da82cf1e8a 0x7be0ed81cf05d2 0x10720fcc0d90f59) (w 0x139419587a70896 0xd3425284bf0986 0x1c1420880e9027e 0x1eb470984f9030a)) (q (w 0xd41a38d590f3e 0x1e8c03580330f6a 0xb7440240e9829a 0x7440ef8d6b01d2) (w 0x1e8c7a282cf05ee 0x7bc0ed81cf029a 0x662074c1db05d2 0x1a240f18d2d01ba))) (q (q (w 0x3a411181ef028a 0x3760ed81dd00d6 0x3b4211801b1e1d 0x2d2c417401b806a) (w 0x1ac7308cb281d3 0x37660e80dd1e86 0x73e01a89c30651 0x76e32783030fb5)) (q (w 0x10920eec09307b9 0xd457f41e3806a 0x7ce0f987ac83df 0x16a0fdc0bf0265) (w 0xf3420f83290126 0x16e01a80bf0132 0x24e13e88a50f01 0x2662da856f10bd)))) (q (q (q (w 0x117404c839d1185 0x1c8439b82890502 0x26621684dd0d16 0x1dba10ecaa11609) (w 0x556402821d02aa 0xd42908b3d0dbd 0x8861448460843b 0x9b60f086910aa1)) (q (w 0x9de32a86f10d09 0xaee00780110ae1 0x1ca42cb8083036a 0x1022163c4a709f2) (w 0x1aec05a832f0856 0x11f43678f670c5e 0x1cd41bd835d06c6 0x1fb407882c70fca))) (q (q (w 0xf841d884ff0dc6 0x129c2cb80830b26 0x1cd2163c4f90e52 0x18ba01ec03d007e) (w 0xdec1b186cf0576 0xb340d587e50e6a 0xf416382270102 0xf63e380f1094e)) (q (w 0x1da201fcc2b185d 0xd424c42c7834a 0x9ee13d87ac85d7 0xbaa17ac11716c1) (w 0xd46a042f79dce 0x13ec47043038f02 0x4a21a3c75f0df2 0x1322094c23d044e)))))) (q (q (q (q (q (w 0x1b6c3c843038606 0xd7e4bd832886b3 0x32ea1b0c3cf0eb5 0xd7c02343718022) (w 0x11b4112875b019e 0x18441e88a0b06ce 0xc0e18c8302808f 0x6a218cc61117d5)) (q (w 0x24345448c67017a 0xd430883db04fa 0x26c0e581910606 0x194c17b41918606) (w 0x6460c881e08353 0x19c20d4c1a90991 0x9b20e5c18b0c6a 0x18443da87c70466))) (q (q (w 0x184429080f1199e 0x26c01a87eb01de 0x333a077c3030322 0x1d418141918c22) (w 0x3be60e80ee80eb 0x266a136c7750fed 0x17404d435f816e 0x17607784b30606)) (q (w 0x136430c860315a1 0x19943f843798992 0x138c3f78d790757 0x85410d81d50b02) (w 0x17430883030136 0x3c40c843cd81de 0x64627f863f0286 0x390c271817b0755)))) (q (q (q (w 0x1fbc329829f0bda 0x1740778303084e 0x32a1d5c2f70992 0x6440f885ed0806) (w 0x26c2138653053e 0x146c27787030606 0x184417b83ab0fde 0x3bc1e683030136)) (q (w 0x1d1c2ff87f48197 0x135c1da42f78fd6 0xd7c0c48597006e 0x1f1c25382331452) (w 0x10ac3f987f10f6a 0x18fc26e87ef0992 0x1a4427c872909fe 0x17407783cd03c2))) (q (q (w 0xeae01a80cb0fd6 0x1fc43da803d1451 0x79417584570fde 0x13fc31f83030136) (w 0x32c3f5805d01de 0xf61d582ab006a 0xf202ec0b70321 0x6fc098403d983a)) (q (w 0xc0c0b68aef03be 0x238c26940cb8432 0xf401987eb0776 0x2dc07140ef806a) (w 0xd43f583bb01de 0x4743e540e39eae 0x3d5c07187b91e5a 0x8640658d0d038a))))) (q (q (q (q (w 0xc0c01a8e61048e 0x1f1a065c03d0066 0x20b40ba87b512b6 0x5b40de831b04fa) (w 0x1fac18181c5042e 0x38e01a803d0066 0x38a077ce610605 0x32c17580ef0972)) (q (w 0x3d0a065c03d0c22 0x14ac08ec3031cc2 0x190a065c03d0196 0xf401982e90376) (w 0xb40f388e28263 0xc6441383950842 0x1a240b681bd04fa 0xcc3f58303038a))) (q (q (w 0x4c401a803d01de 0xb409880e2805b 0xb601e82eb01de 0x7446b5813b02e9) (w 0xb3c55d80ef105a 0x5346c98217037a 0xc0c0168145023a 0x1ed2016c0cb007a)) (q (w 0xb404d40cb9452 0xa840b0402d8606 0x86c0ea81d11232 0xc0c04d82190c22) (w 0x38a016c02d007a 0x26c01e82eb1cc2 0x26a016c02d0606 0x1cc01683030262)))) (q (q (q (w 0x13dc075402d807a 0x1ce16a832c807b 0x3b1456d8b6901c9 0x38e01683030ebe) (w 0x26a04cc4e50131 0x113201ec303007a 0x26c10988fb005a 0x120c5b440e58606)) (q (w 0x28a2075c3470ebe 0x1fac27f863f195a 0x84c47d87b5006a 0x101c18181c50136) (w 0x9b43f540ef85d6 0x11941c985cc823b 0x26dc670852d08e2 0x282c0df857903a6))) (q (q (w 0x26c016861107a2 0x1822098c2eb0606 0x184424382fb0b4a 0x4ee17583030136) (w 0x245a5810d13f5 0x36c02c80430b0a 0x8540d481451952 0x3bc17583030136)) (q (w 0x1f641c5833c8087 0x30740f086b508f6 0x4ec3fc80430f6a 0x4c401a87eb00ea) (w 0x74281404381de 0x26c023803d005a 0x3bc01680e30606 0x4d201ec04305d6)))))))) (q (q (q (q (q (q (q (w 0x38fc3df413192d2 0x4d63d987b10f7a 0x2d2c24e80291df1 0x3c4098413b82ce) (w 0x4d409d86111452 0x39427f863f1162 0xf40b380590426 0x11c01a87eb003a)) (q (w 0x38c3fc83030136 0x10c077802d00ea 0x3c44043403d85d6 0x26c29581c48087) (w 0x2b52023c2eb0606 0x2aac0214059890e 0x1fac181809b1952 0x25a021c03d006a))) (q (q (w 0xf5c12180bd021a 0x84c03b80db0012 0x26c023804302ce 0x10e01682eb0606) (w 0xc0c04d88ff0bb9 0x1d143fb404785d6 0x1f1c03987f680eb 0x1f643fc80350fd6)) (q (w 0x307402380430f6a 0x2da42a485c68087 0xb418185df089e 0xf1444c87f2808f) (w 0x1f1c3b383030136 0xc0c14f80470ff2 0x11e02187d905d6 0x1dc004824301bd)))) (q (q (q (w 0x26c1818879005a 0x10c0238303053e 0xc0c00384c8808f 0x11c01e8043000f) (w 0x6a2021cc1d005a 0x84c46d4047983a 0xe642c840738c22 0x18fc26483510852)) (q (w 0x95c246407789fe 0x82c14b84f50a16 0x1bec16a8e3f1652 0x1c341aa87f91592) (w 0x18d4113817b0d2e 0x2bc05a88e704f2 0x1cc3b380770142 0x1f1c3f880090062))) (q (q (w 0x1d0438187d90fde 0x78426e84ef0d6a 0x173c01a87eb01a6 0x10c25886a304b6) (w 0x21e4175802d007a 0xc0c04d8047053e 0x1dc016800680ef 0x22003c047007a)) (q (w 0xa7c351887900e6 0xbac181809b005a 0x1de22281d280e7 0x32a4039801d005a) (w 0x10c2588047000e 0x1d32003c02d007a 0x1914663800912a6 0x26c01680350482))))) (q (q (q (q (w 0x4a00ec2eb0606 0x17404d402d8cda 0x1ed401a87eb0606 0xc0a00ec007003a) (w 0x1c00e8ca913d6 0x18442bb81c4800f 0x1c17583030136 0x1c2758302803b)) (q (w 0xc5c04d401d803a 0x1e003801d0606 0x12b400ec6370e01 0xf66128c28806b) (w 0x3562021c00714f1 0x1c6bb4047800e 0x20c416a896e80bb 0x1eb2039c7e70f82))) (q (q (w 0xb54370408780ba 0x2dc23f87ea812f 0x2d60038a268137 0xf7a05ec0071459) (w 0x31dc059819f0366 0x57c32f8c370e36 0x42c3fb87f10f6a 0x78434887d90f8e)) (q (w 0x1ed404f87f881b7 0x27e3ec87c70fee 0x1f411d8e910d05 0x1dcc3bd865f049e) (w 0x38e2bc87ac81bf 0x3960d7836506dd 0x18c441080530d96 0xa3c149867d06f2)))) (q (q (q (w 0x18640318065052a 0x81c537865f03c2 0x1fcc3fb83a90f5a 0x14e082825b096e) (w 0x19f4077c28f1041 0x81c0f08a6f035e 0x1eb43f987f70fe2 0x12dc029855d0ac2)) (q (w 0xa6c3fc405384b6 0x1fb2098c7f3021b 0x14e02187c700a6 0x16c1ee83ef0081) (w 0x1c0b3841f0a46 0x1040a987668083 0x109c050852315b6 0xb3c07387eb0ff2))) (q (q (w 0x25c2b6829d0f02 0x8cc14586e10716 0x1fcc3fb87b502be 0x10c02987c7020a) (w 0x1752029c7ed000e 0x14a02dc20f0742 0x1fca029c7d902ae 0x1c6a440978086)) (q (w 0x4ee59986c0826b 0x63436180e51d21 0x18c147829302f2 0x1eb433e8a6f040e) (w 0x42c2bc81e10c32 0x96c25b87f70f8e 0x3cec65d40e58fda 0x2b44bf86eb0fe2)))))) (q (q (q (q (q (w 0x13fc0a9800d0136 0x10cc3e3865f0c32 0x57c1c5856d0872 0x42c3fb87b50912) (w 0x10c029809701ca 0x1f640ab87d90fda 0x1f5c017869e80a7 0x394c01e8ac881cb)) (q (w 0x1f5201ec0650ff2 0x11c3d64153986e 0x1fc2d68b4e82c3 0x394c31486c10a42) (w 0x18c39486310c72 0xa4c1cb839d00ca 0x29bc3bf8ad9051e 0x6460038612831b))) (q (q (w 0xb6168820d0059 0x17020d4c0b70551 0xf4426583cf0326 0x1a7c3fc4193800e) (w 0x7fc47d87ad1252 0xbc0f08e710c82 0x32b407380cc8377 0x1f0a066c7c70f32)) (q (w 0x3dc4b780730d3e 0x7843b68641009e 0x1374355809e809f 0x188c22481ee80e7) (w 0x1d43f541bf866a 0x1cc26e86f1037e 0x14c06684871696 0xfb44f0407582ae)))) (q (q (q (w 0x3345858528819b 0x106402986bf13be 0x2f40dd8007017a 0xf430e40cd80ea) (w 0x1fc43fc81af05aa 0x1fdc07184dd0d56 0x2f403a80cd1a36 0x8cc1dc403d8f8e)) (q (w 0x3363ea87c10f4e 0x1c35f83c913bd 0xbc02780e481c7 0xbe0f08641019a) (w 0x13e20c8ae901c5 0x1fac216815f0c41 0x14c066802f009e 0xf40f0864100ea))) (q (q (w 0x346c04f402f817a 0xf426e86ab005e 0x6343f9402f80ea 0x36643d687f70f8e) (w 0xf601780bd0832 0x3a7418682330059 0x1aac0af87b50912 0x1fcc277863b09ba)) (q (w 0xbc01e87c7096e 0x1c5a016c7d902ae 0x1aac07b82d30d32 0xdf45ec402f89ba) (w 0xb542c8861b17aa 0x10ac21484dd0e82 0x2dc1cf827f0992 0x39c2bc8388807b))))) (q (q (q (q (w 0x13e05e87f1195a 0x1f1c02784871a35 0x1b43fc404f80a6 0x13e3fb87c7009e) (w 0x14ec03ac8390011 0x27e003834d090e 0x6bc10380ef14dd 0x7843f887f30cfa)) (q (w 0x2f425b81350f5a 0x13c3e387f704b6 0x33609a87ac809f 0x1cc027c157009d) (w 0x38e2e587ea80e7 0xce42b6809f07ed 0x172c212842701e2 0xd341cf80a10bae))) (q (q (w 0x27e3da8007050e 0x27c3f581a90f69 0x1fdc01680530f8e 0x1cc05e8043009e) (w 0x30a2016c7d902ae 0x3a043fc404f9ca6 0x39c3bd40538fe6 0x27e1c880ba80e7)) (q (w 0x1942072c0070b6d 0x108c20f80e504aa 0x263c2a040ef800e 0x1c07280050e9e) (w 0x18fc52680a101de 0x21043fa40e589fe 0x3be27f863f0992 0xb407282f70991)))) (q (q (q (w 0x12cc35340e58f6a 0x32b403941a9805a 0x1f1c5cd80738fe2 0x1f920ddc0070352) (w 0x1fbc0d784a70d62 0xec4277872b0fe2 0x1743d6800713be 0x6a43e381bb090e)) (q (w 0x39601680e50d7e 0x36e12d80db0fd9 0x7b44a284a71035 0x16a430382cf0eda) (w 0x277c1d885970b2a 0x13bc39584dd0d56 0x121c3cc41bb800e 0x1f1c119802f0376))) (q (q (w 0x3940d480db0d7e 0x39943d640db805a 0x1faa0d4c1ff01cb 0x1c04f41bb8eea) (w 0x10cc182409f8376 0x30dc0f6856d05a2 0x1eb404f87b502be 0x36c3fb87f3031a)) (q (w 0xb43e384dd0d56 0x36e0ff8d56813f 0x1fe406b82d517a9 0x27c3e384dd0e82) (w 0x6366378546813f 0x1cd2036c06d0fed 0x16f415685131d7a 0xb4431c871d0e66))))))) (q (q (q (q (q (q (w 0x19920dfc4ef0e56 0xebc0df81a7033e 0x18d20e2c4a70eda 0x148439a800d0076) (w 0x16f411b82af055a 0xb4431c81790e66 0x12820e8c4ef0e56 0xa4c1808ba106ea)) (q (w 0x6da0e9c4e5051e 0x14842e4807d045a 0x27e04f87d8836f 0x2cc74481811115) (w 0x7b41cf82d1055e 0x18ec26e86ab050e 0xcdc1bb418189de 0x1fac5a086810332))) (q (q (w 0x10b4219843919ce 0xc0058e530992 0x20240c081210176 0x1f1c00381051022) (w 0x110a005c09f005a 0x137437880bb01aa 0x12c20ccc0070303 0x41e3da813f020e)) (q (w 0x137435581990376 0x220ccc09f005a 0x354258857f018a 0x120426484cf1ec6) (w 0x1c1a68477139e 0x3141d384c8818b 0x3dc0cc87a901e2 0x27c00587c70fee)))) (q (q (q (w 0x17e43cc40c5805a 0x9e20ccc007069a 0x6ea0eac0070736 0x1f1c3fb80f70332) (w 0x66604f800b01e2 0x59c16d8045025d 0x12bc05f80790012 0x1ddc1a684770b96)) (q (w 0x16c1d38f6301aa 0x1ea4003882b0992 0x1fdc26e80c50332 0xb400587c701ee) (w 0x2ea005c0f1013e 0x33a2022c0070192 0x150c4ae86090836 0x28405b80e2818b))) (q (q (w 0xca41c1892681ab 0x18245958453132e 0x155c2a180c512ba 0x632062c00700d2) (w 0x1dcc03182d100fa 0x1fbc3f881af0ef6 0x17fc3f640e38a42 0x38c062812f8fd6)) (q (w 0x27c0038d770f5a 0x74c3f740c5805a 0x1aac3f9875d10f6 0x141c0b084dd0e42) (w 0xebc06d850082cf 0xe6c679827d044e 0x28400380bb03aa 0x59c07187ad0a42))))) (q (q (q (q (w 0x1f1c3fb80c5005a 0x4ea06dc11d0016 0x1db41d784330872 0x1fb40af84c90c32) (w 0x1fdc06280db0fe6 0x3163fc800b0f8e 0x36e00381810fed 0x1e203ac00700e9)) (q (w 0xb406d4079800e 0x131206dc0c5013e 0x41c2eb87d1084e 0x1ec405280b70fd6) (w 0x27c01687d50f9a 0xd9c25840a58142 0xd3409f8437039e 0x1fac3c7848707fa))) (q (q (w 0xbc05b80a70f4e 0x73a071c0a10f82 0x11d41b3851f07f6 0x12c4470895f059e) (w 0x175c4e1808b03da 0xd343da813f0b96 0x29407181bb000e 0x1374355809f018a)) (q (w 0xb406d85210142 0x3a4425408b8016 0x4fc2eb89c30962 0x1ea43f58791069a) (w 0x1f0c01780b7014e 0x1484050808b0fae 0x2c04f802d01b6 0x872005c007018a)))) (q (q (q (w 0x1a3a045c6db084e 0x18c7488629185e 0x27e26e86ab184a 0x2e005806d0f8d) (w 0x175a036cf3b1cd1 0x2c3ec40a59032 0x872005c7d902ae 0x1f1a062c7ed0216)) (q (w 0x1fac3f680db8bfe 0x21041c6844281c7 0x18c03286551162 0x1f1c3c086ab0d66) (w 0xedc26940e990f6 0xa4414686390d82 0xe74085878101d2 0x109c3f687f3072e))) (q (q (w 0x112c02181350f5a 0x1644071800b018a 0x38e106830c818b 0x3a63e383f9025d) (w 0x38a083c1310f8d 0x3a408340e38506 0x3160058043018a 0x7140b981bf036d)) (q (w 0x2b6425387030e26 0x173c3f787f109de 0x1f1c08280e98016 0x12cc2b285f102fe) (w 0x1fe416a82d6825f 0x4be09787c7020a 0xfe406dc0db0fd5 0x109c28741318ff2)))))) (q (q (q (q (q (w 0x210434286eb0142 0x1eb432b86f30c02 0xb540828d590822 0x156c27e413b800e) (w 0xec4050812c82cf 0xae445e84510d3a 0x1fc40b387ad035e 0x1fac09d82d5020a)) (q (w 0x2842c1412d800e 0x4b41ca8125093a 0xb542ff87eb05c6 0x4bc3e381050262) (w 0x4963f6800b018a 0x3a5a063c0c70265 0x1e0429980a306d6 0x1aac02386fd0f5a))) (q (q (w 0x1c3e384dd0cbe 0x8340b983ae8147 0x53c253870303a2 0x1fcc3f884ef0116) (w 0x1f1c08285cf0fde 0x129c0e8412d8016 0x314051812c825f 0x1fb406d81250016)) (q (w 0x2ddc20886ac8147 0x81c3af87f905aa 0x1a402387ad0fe6 0x4b62ff87ea81b7) (w 0x49400587c701b6 0x93433f40db8146 0x190437d88410676 0x1d2c10686b510e2)))) (q (q (q (w 0xb54750898700a2 0x1d7c3f887f30ff2 0x4b43e3825b00d2 0x49400580db0f8e) (w 0x1bda028c7ed0146 0x197c082800d0c32 0x28e28387c70fda 0xfe406dc08b0ff1)) (q (w 0x1f1c0968105024b 0x28e00580a30fda 0x32c3f5808b01d1 0x159427f863f020a) (w 0x25ba074c7ed0f8e 0x1ed43f880e3025e 0x1fac04587ef0fe6 0x1aac2e781050196))) (q (q (w 0x190427f863f09ba 0x3a43e387ed03c2 0x28c02880c50016 0x12c417e80da81d3) (w 0x1f1c09687c7020a 0x2c05180e90fda 0x9c2028c051018a 0x2a4a051c007088e)) (q (w 0x1fcc4708ac11d62 0x31427d80a2818b 0x1c20c8d490f5a 0x1ab4472878a8147) (w 0x28c3fc82d50916 0x14a2051c7f3017a 0x58c30486a915aa 0xb5407387f9090e))))) (q (q (q (q (w 0x1374355848b059e 0x2c02187f30146 0x28e00387c700a2 0x1b52062c52f068d) (w 0x36e1918325088e 0x2c8c19483cf047d 0x894004819503fa 0x1a8c505836706da)) (q (w 0x23c2074c55d07a2 0x81c3af848701ce 0xd1c09a84270f5a 0x4b471f87f8825b) (w 0x3a43f880430fe6 0x14400587c70146 0x1874116804e8147 0xb5456481e91652))) (q (q (w 0xd3c005404f8ff2 0x1743d68065009e 0x154044404f8f8e 0x17e4239848705f6) (w 0x22600380f1195a 0x22e424380550fa5 0x53c16780e702c6 0x1f1c1258d950112)) (q (w 0x17cc1c880090016 0x53c07e8cba80ab 0x1543fc82d5078a 0xc468b87f10576) (w 0x12cc0f283910012 0x17cc3f987c70fde 0x5e402685208063 0x18c14882d106a6)))) (q (q (q (w 0x29bc761878100ca 0x2c01887ad0222 0x1f1c26e86ab00a2 0x942018c04f0fe6) (w 0x132439683b10852 0x3c46568e530bf2 0x17c4277872b0f8e 0x2a4c294404d800e)) (q (w 0xb3c0738163090e 0x129c15d804d029e 0x1fbc2e780470fe2 0x28c01887eb0f8e) (w 0x434003800b00a2 0x13602787f30f8e 0x13a43a98237127d 0x16a40688cc1076a))) (q (q (w 0x121c30486070a6a 0x135c16782d101ce 0x3b0c029806500c6 0xc43f5804d0f5a) (w 0x1374390804f0fe6 0x28c02887ef0f8e 0x14bc6a585e68063 0x136003834d088a)) (q (w 0x1f1c0a4812b00e5 0x14e005805d0f5a 0xb5456481e90615 0x1843b380530ff2) (w 0x1f1c12d805d0f5a 0x14e028803103c2 0xee43cc84870ebd 0x1114309857d044e))))))))) (q (q (q (q (q (q (q (q (w 0x17bc0734055800e 0x29bc761827d059e 0x1f1c00580550f5a 0x157c60f40558fe6) (w 0x1fc40ff87ad0616 0xb5471f8ac91d02 0x14c3f980550ff2 0xc43e381e10c82)) (q (w 0x2b0a018c25b00a2 0x15744fb8af10a96 0x156003830e80a7 0x1542238a4916c9) (w 0x164c2cb85a90762 0x17600384a50832 0x203c080806507bd 0x1ce26e86ab01c6))) (q (q (w 0x14c3f987f110ce 0x1cac3da823300ba 0x13c01887c709de 0x14e003800b00a2) (w 0x3a343f980730315 0x9fc31686370cde 0xe7c07e81a1001e 0xdc3e3823306be)) (q (w 0x1cac3da80b71452 0x13fc277863f0c76 0x173c25b80530fd6 0x17c402780310016) (w 0xbc02c879880a7 0x164c2d489e080b3 0x1643f884a700bb 0x8cc3f78799090e)))) (q (q (q (w 0x1cac3da87c7005e 0x14c018805109de 0x13e0278107005f 0x13242138347020d) (w 0x2c02780510086 0x1660d081ca80a7 0x12e420804b03ed 0x226213844b06b1)) (q (w 0x22420f83b118c1 0x1bac2fa80a1014e 0x1a43af87c709fe 0x2dc37240a3800e) (w 0x34ba051c0a30fd6 0x352429a87ad057a 0x1e643fc82f90c12 0x42c3f885e50116))) (q (q (w 0x26c03484b70fda 0x1b9427c8713015a 0x1f1a04dc7c7000e 0x26c3f580b701de) (w 0x26e01987b50146 0xda43c881050115 0x16542d485eb0542 0xcc044841f0762)) (q (w 0x1c05084ef0e56 0x5a4020801a8147 0x22943cc82cf15b6 0x179432782a10896) (w 0x28c3f6810b0f02 0x2dc05387eb16b2 0x26c11985f50142 0x4a020c7c7000e))))) (q (q (q (q (w 0x5dc14086ff101e 0x1fdc2f2808b05ce 0x18b431a86a10cde 0x1c6c32780391cd2) (w 0x18ec25b82ff020a 0x2b411984ef0e56 0x2dc3f587ed0166 0x1f1c020809b0dca)) (q (w 0x6b400e4013804e 0xf942fb85930952 0x1cac11987f901ae 0x3a4437f401d89de) (w 0x18ec742872b101e 0x181a020c23309de 0x11cc17c8487082a 0x7402080f1195a))) (q (q (w 0x2cc3f581350f5a 0x4c25b80b7015a 0x24fa00ec7c70fee 0x3f41448281001e) (w 0x1484268826b006e 0x8cc277863b003a 0x1faa00ec7f70f8e 0x28405b8041814a)) (q (w 0x1b5204dc013003a 0x11dc4e784270902 0x1dd43f5834d0992 0x1c29080f1195a) (w 0x4c00e809b0fee 0x197459f841e803b 0x9aa04dc2a10896 0x8cc6f480fd00b2)))) (q (q (q (w 0x1fac04d878080b3 0x8cc05080b7014e 0x328204dc0070f8e 0x9f400780591eca) (w 0x37a41358037195a 0x1f1c119809b0a42 0x12dc277863b0e56 0x112c2eb409b803a)) (q (w 0x2dc05387eb0f02 0xac0a140a38142 0x1fc4078821f035e 0x12941e889cf174a) (w 0x4fc06280db0642 0x35243d68033069a 0x3d92015c0070f8e 0x1a6c6a38ca10542))) (q (q (w 0x1eb4051802b0992 0x4c00e809b1a92 0x292a009c027000e 0x18dc676401d893e) (w 0x1ba015c1af0e6a 0x1fac05b8145027a 0xcc00987b501ba 0x28e0a28d6e8137)) (q (w 0x36e6f480a584fa 0x39e05182a10621 0x7d204dc09b0f8d 0x5ec06c87ad0432) (w 0x18ec320827d06be 0x51427781e109a2 0x8cc06e87eb016e 0x1fe206cc0330f6a)))))) (q (q (q (q (q (w 0x3a60aa87f30586 0x53431486a105cd 0x19403182290462 0x17c409e877b0ee6) (w 0x5543d682ff01d2 0x3a601980130f6a 0x9f40678c1301d9 0x5ec1358269044e)) (q (w 0x15541948b230052 0xf442ae836d06ce 0x32840a887810a9e 0x18ec3d680b7028a) (w 0x1ed406e87eb09de 0x26c07480130326 0x2db422f40298066 0x13fc37583d10aba))) (q (q (w 0x3a4009813d0fda 0x7d2009c0290136 0x1344135827d02f6 0x78432084ef0c76) (w 0x1c6a480128053 0x2de2009c7c70086 0x37dc743409b890e 0x9c119880f01d3)) (q (w 0x4c3f884ef0c76 0xb0c40e40ed8066 0x80c4d2826a81df 0x40407781d9030a) (w 0x4362178298820f 0x1dd41638c890d2e 0x17144158e910992 0x6bc01982ff020e)))) (q (q (q (w 0x19f4277863b0fe2 0x3f405b81e10c82 0x13fc31f80651452 0x382423c41078f5a) (w 0x26e00384870136 0x32bc088c2031349 0x1e7c0ec818504d6 0x40403281070136)) (q (w 0x2dc51489f301e2 0x1fac3f881af004e 0x18fc3d680ed027e 0x19f4277863b09fe) (w 0x12c427c871303c2 0x205a083c0130066 0x386413440ef81de 0x4ae0ec818503fe))) (q (q (w 0x4f43bd82cf01de 0x78433e84ef0c76 0x3be01987b5028a 0xac1e3831d06c5) (w 0x4ac36c86cf0d8a 0xb3c000862f0c5a 0x1dec03280630462 0x1ed405b813d0ee6)) (q (w 0x18ec33e8107028a 0x13fc27781e10dc6 0xcc22b813f0fd6 0x3b43f880130962) (w 0x37c3dc402b8f5a 0x3b43f880330242 0x21206fc02b0f5a 0x17f2083cafb0586))))) (q (q (q (q (w 0x2032090c1af0222 0x484096c82b0116 0x1fac059826300c6 0x41c51485210ee6) (w 0x442083c4ff0c7e 0x7640c28e8700ca 0x18ec426810115f6 0x4860f0867d09de)) (q (w 0x8142dd81a71349 0x1cc41d882e70246 0x15ec06785fd0d4a 0x98c12f80631d22) (w 0x2b405982270452 0x48429087730ef6 0x1cdc37581070be2 0xbfc06f84dd09fe))) (q (q (w 0x1fc40d780130962 0xae01587ad01da 0x3a44352814d05cd 0x3bc11482310be2) (w 0x4f405b87730ef6 0xac06e87eb0f6a 0x4c01982ff0f5a 0x13a449f402b8fe2)) (q (w 0x164c21f807f04b2 0x1cac38182b70b2e 0x2840f0864109de 0x112c00d88a4819f) (w 0x185440d82a1037a 0x246c3c3853702d2 0x37e3f58013103a 0x165c2c983e10785)))) (q (q (q (w 0x1b7406f84a701db 0x2dc05980a71846 0x414277872b0142 0x164a06fc23301fa) (w 0x18d402c84a71c42 0x37c6f4826b001e 0x13bc395863b03ca 0x3e11980fd0202)) (q (w 0xf0c36c84e70001 0x164c29f85a907c2 0x205c33484a70b2e 0x1c0c31d8233001e) (w 0x41400984ef0e56 0x1492007c0fd0202 0x1d042c88059872e 0x10ac3ba853709ba))) (q (q (w 0x1fcc3f887f90992 0xcc007813f0fd6 0x9c01587f10962 0x2b3c28a400f8026) (w 0x1b4c52385910562 0x13e438984dd0e82 0x17c02540df8a6e 0x21406f8c230166)) (q (w 0x414080800f15f6 0x13fc31f802b0fe2 0x1434605400f804e 0x882025c0071036) (w 0x18c402585ab09e2 0x1fac40e878705b2 0x1b6407684a7102e 0x1c6c0d986290002))))))) (q (q (q (q (q (q (w 0x115c09f864f0466 0x1cac26e87370066 0x207202fc7eb09de 0x49a042c8090116) (w 0x18c42138089179a 0x164c7348259019e 0x8cc38d84a70366 0x13bc39587030c9e)) (q (w 0x33e29080a70166 0x18bc323876500cd 0xec01c851480cf 0x1374378853700ce) (w 0x2dba06fc4f90e26 0x22415081bd0036 0x1b4340401b8142 0x132421c843312fe))) (q (q (w 0x1ea40b4801b1062 0x204c3c886190bca 0x7943f880cf01be 0x13fc31f8a290dd6) (w 0x148405380b3015a 0x29c02f8085025a 0x1fac05080ad0166 0x12c40078a290a42)) (q (w 0x13fc31f802b0fe2 0xa9a007c013004e 0x6e3a9857b1cc2 0x216c2d48d430232) (w 0xacc1d8807b0c0e 0x26c2fc82f9090e 0x12c401988171236 0x13e438984dd0e42)))) (q (q (q (w 0x17e00380f10026 0xdf42b3853f0029 0xcfc1ae85110b22 0xec41f08c5108fa) (w 0x8cc25385970b26 0x13bc39587030c76 0x1b600384f90e26 0x40426e86f100cd)) (q (w 0x4a4261408981fa 0x18ec0c4832f04d6 0x2dc04484ef0e06 0xcc036813f0fd6) (w 0x1b607880fd0202 0x16a46a1801b1a9d 0x121c15983b10c0e 0x32bc04d85f905f2))) (q (q (w 0x12c4019805f00da 0x4c27c871303ca 0x1daa00dc00701e2 0x3d5c17c807b0eca) (w 0x1bc4082801b15f6 0x67c242401b89ba 0x18c414484f118ee 0x12c730879f02de)) (q (w 0x129c28588170f0e 0x18a400086d901da 0x4fc119871b0366 0x1374390803308ae) (w 0x1904277872b0c76 0x1e02000c7eb03c2 0x7943f682111cc2 0x13fc37584dd0de2))))) (q (q (q (q (w 0x2cc05380010fe6 0x28a429080a1015a 0x13fc31f800f0036 0x1fc400984b1004e) (w 0x398448d40018056 0x4c000802b166e 0x1fac05b80da801f 0x6e01987b501ba)) (q (w 0x385415984bb1ca9 0x1ed43f580a514a6 0x16e2025c03301ba 0x1cc430b82dd05b2) (w 0x13543638429085a 0x1fac05b804b078e 0x41427f86e30f6a 0x13bc31d801b01fa))) (q (q (w 0x187a00dc03301ba 0x6c3f9404b8c16 0x401587f10096 0x17c404400f801e) (w 0xd8a00dc1050026 0x12ec289851706f6 0x308c36986dd078e 0x37a4159801b0312)) (q (w 0x28c13e8a531c2a 0x41408080fd001e 0x1fac05b802b0fe2 0x18ec27f86e30f6a) (w 0x37427c871309de 0x1ba007c0330002 0x39c054401b816e 0x28c13e8a53044e)))) (q (q (q (w 0xcc3da80dd0fd6 0x6c277863b0962 0x1fac01987b5001e 0xac000814501ba) (w 0x40a288dd0026 0x3e02380018056 0x3a200dcdf704d5 0x1eb4277863b0466)) (q (w 0xae0198013001e 0x31dc0b6827d064d 0x37dc3c08767059e 0x29c01580610c9e) (w 0x18ec3d680330036 0x8cc009800f09de 0xacc08888748057 0x6c3f787f3008f))) (q (q (w 0x3c408080d500ca 0x78433e84ef0c76 0x28a405080408097 0x13fc31f804b0a42) (w 0x9ac03280468083 0x213457d89330282 0x18ec01981050202 0x4c0f0867d09de)) (q (w 0x12e09287ec808f 0x12c25f84e50fed 0x1c0c3f787f31bee 0x18c3f5803509de) (w 0x148451480ad0166 0xcc0158041008e 0x18fc3d680010a0e 0x9c009800f09fe)))))) (q (q (q (q (q (w 0x11e0ad81f88057 0x12fc0b984e50531 0x8a474880350d2e 0x37dc135826902ca) (w 0xcc17f87f30fde 0x19427787030c76 0x3c3d680b700c6 0x42838151008e)) (q (w 0x1ed406e87eb0026 0x1faa000c0330056 0x2007c0dd0132 0x2072015c0071aee) (w 0x61448d83e50136 0x3c40828e871266 0x6bc019880f0466 0x13e438984ef0c76))) (q (q (w 0x1a4c08640478026 0x6943f584c90eea 0x4fc11482691ca6 0x42c00d8df703b2) (w 0x18ec01982ff0fde 0x1940f0867d09de 0x6e00980470282 0x1fb42f2808b05cd)) (q (w 0x18c734813f0d42 0x148451482290fd6 0x11c00d87730ef6 0xcc17f84ff0c7e) (w 0x9c3d680130962 0x451387f10056 0x11c3d6401b800e 0x156c10c8028804f)))) (q (q (q (w 0x1fac05b81450002 0xcc00d87b501ba 0x1ed411987f1004e 0x155c06c40278066) (w 0x9e000801b004e 0x5142ad82191b15 0xb3c09587ee8053 0x18ec33e813d0ef6)) (q (w 0xa43d684ef03c2 0x4c0a280010fe2 0x1ed406e87eb016e 0x6a014c01b0066) (w 0xb3c07d402b827a 0xd413e81730626 0x37dc111816504d2 0x18ec0198ca10fde))) (q (q (w 0x19403184ef0e06 0x3743f580b7028a 0x1eb401580330f6a 0x9c014850702b6) (w 0x1f1c00d80010026 0x2b40b883308003 0x6c2009c0b70166 0x9ac03282350456)) (q (w 0x9a200dc4ef0c76 0x614032826b0032 0x21c43488143006e 0x9e10483ac8033) (w 0xa600383d30b7d 0x3252015c007110d 0xd63f787f71302 0x108a023c13f0fd5))))) (q (q (q (q (w 0x1c20f405f800e 0x1be00389ce80db 0x257a03dc007149d 0x1c6824089800e) (w 0x26e0038c5e8133 0x3702051c00706e5 0x1c2d140a5800e 0x33e00388928153)) (q (w 0x8e205dc0070175 0x1c41c40d9800e 0x3a6003888081b7 0x1432076c0070dd1) (w 0x1c04740ef800e 0x3ee0038a6c811f 0x149a00fc007003d 0x1c15140fd800e))) (q (q (w 0x41e0038138820b 0xd6a085c00707e1 0x1c4e1410d800e 0x46600384688223) (w 0x1eb2003c00708ed 0x24f43d64121831e 0x49e2a987ac824b 0x1eb2094ccc70f59)) (q (w 0x37cc3d6412b99e6 0x4be0f28970825b 0x1eb2098c1e50d5d 0x19143d641339226) (w 0x4e60e487ac826b 0x1eb209dc6cd0f59 0x7940a3413f8862 0x39e07387ac828f)))) (q (q (q (w 0x17aa0a4c0dd0fd5 0x2a0a7c4fb1782 0x134034400b8002 0x2e470b41518ebe) (w 0x56e0c2826b02ca 0x1f3443a80391829 0x8cc0ad866682c7 0x38c537825302c6)) (q (w 0x137435582071d86 0x1cac0f086910cfa 0x1de42ed415b89de 0x3b0c53782cf04fa) (w 0x59600087d882c7 0x138c04e83750909 0x137439085f10126 0x1faa049c253040e))) (q (q (w 0x38c537809302b6 0x17c42e78a611d86 0x1fcc0b284dd0d56 0xb3c2a485a08127) (w 0x5943f98ec302c6 0x584283809302a2 0x460e40938016 0x592049c093013b)) (q (w 0x274027c001009e 0x1fbc00884c082b7 0xf1430d8cbb0ad2 0x40456484ef0e06) (w 0x137435586fb0d32 0x8c412e87f305aa 0x784320827f0cc6 0x1aac37d8ac9034a)))))))) (q (q (q (q (q (w 0x141c3fc82d509ba 0x463e381650126 0x1f1c0b2804100a1 0x56c12d80010022) (w 0x2752008c0b5013a 0x2f400840418002 0x2e40c1826a8023 0x2da40a785ec80a3)) (q (w 0x2e610384848127 0x76a014c44b0051 0x68429f86950202 0x1a4405b835f14a6) (w 0x16cc119814903c2 0x165c1df85930b56 0x8cc277872b094e 0x47c02e41018292))) (q (q (w 0x3c8459a81010c1a 0x298c253823301a6 0x52458286490082 0x13bc3958001009e) (w 0x176066804f8022 0x121c30385a9020d 0x16243f482cf0f2e 0x6bc40785d901ee)) (q (w 0x1f8c3f082330586 0x78432080010f8a 0xb2069c01100ba 0x4017402d8002) (w 0xe74279402f81a6 0x21ec1f480b904fe 0x1f3c3e887d70a6e 0x137439086ab096e)))) (q (q (q (w 0x13c01685cf01a6 0xb602e802f0022 0x13e74080731049 0x13c41583e5103d) (w 0x174017802d0466 0x24fa016c0d30022 0x2c9c16880b102fa 0x203c2ec8037056a)) (q (w 0x14433e8155035e 0x440f086910466 0x4f4407402f8292 0x34c3e3802f103e) (w 0xb6016801100ba 0xbe016825b00ed 0x2c01781250321 0x13241f185b8809f))) (q (q (w 0xb7c5d487330c2e 0x1f1400585cf05ba 0x38c3e7802d0002 0x1f1400884dd0d56) (w 0x13c3eb87d10002 0x144103815280a3 0x17600087c50fa2 0x176c00e848318e1)) (q (w 0xb3c3be85ef0e32 0x29bc7618d3b04fa 0x111400087c5040e 0x1443e8802d00ba) (w 0x9fc3908344803b 0xc7c1038a6f09ba 0x1d0429286da80bb 0x29c426e839d072e))))) (q (q (q (q (w 0x1f5c29b831f040e 0x443e7802d003a 0x1443e880010f8a 0x4029401d8082) (w 0x12c400087d90083 0x146005802f0022 0xe94183825d0bf9 0xb3c75182290fb2)) (q (w 0x34bc29a837b0b42 0x1cd435586410e26 0x6bc26e81e109f2 0x1294027805102aa) (w 0x42f8800b005e 0xbe00e802d0022 0xf4023404f8ff2 0x1bec34c829b15f6))) (q (q (w 0xb412d804f05aa 0x59400585cf003a 0x4426e86ab0962 0x174a016c1650082) (w 0xbc0aa860d1c7e 0x40b28011003a 0x129c1524011805a 0x460558010803b)) (q (w 0xb63f3894b021d 0x9a416f82011521 0x1aac18483af04ca 0xbe0f0869109ba) (w 0x1f1a008c0110ff1 0x594005801116ba 0x1d7a005c001183a 0x2c3da401199b2)))) (q (q (q (w 0x401881648017 0x1fe2000c09d0016 0xaac000400b8db6 0xf652880008063) (w 0x2020c0010eae 0x129c3aa40478eae 0x1fc43f783bd0e2a 0x2028c1ab009f)) (q (w 0x6a402440539862 0x137439084e50ffa 0x1fcc3f783bd0e0a 0x10402887f10fee) (w 0x3a9c3f7404182c2 0x1e4c05140498ff2 0x14600082cd024e 0x343da80ad00cd))) (w 0x137437880490072 0x14407885210fe6 0x1fc4073803d008e 0x33c04102c2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(3,990912328974418034),(5,16912154656),(7,4612231016111619366945),(8,76473745551076383328977010),(9,324298209524637706),(10,886396504000112936418603008072),(11,1121499123834839191),(12,1072090532207288853196399968278),(13,284758549830665695489943715862),(14,503677388511116232134092354735288500035639),(15,12550856818),(16,74962256289173870957944864),(17,139102583791803),(19,4612194984012307234833),(20,1121516718168154259),(21,1040450275608043655),(22,623996741834759925529190072370),(23,2535583470432600512978176664977440),(24,59),(25,1581239),(26,111834936590385507417808946),(30,1400878),(31,27505460707176517778759686),(32,9150666050926558470190),(33,1974503),(34,1035946124077359225),(35,139100436119667),(36,9298194904293412003882),(37,9187460451631274131482),(38,9335174024062784168050),(39,9298240005718479364138),(40,70730240941108692509417518),(41,120409476645021),(42,75264635322574959376261330),(43,2957639),(44,7707625170669437061222498782814280),(45,15200662114418351669265),(46,34156139360236095259664416),(47,118761685827734),(51,72544035665546090357088302),(52,121510666362994),(53,12953255969),(54,118761685926038),(55,120410617782426),(56,8338914727844826472562),(58,8634067138824708964486),(60,1117024664419754118),(61,986403780672577675),(66,76170813119898467512352794),(67,1974318),(68,1139531116342493384),(69,968342645468561434),(71,1053962721878532243),(72,1139547605325471858),(73,9335174024611533095065),(74,136352327729185),(75,1892464),(76,7969961829223346929810),(77,1035946125889290374),(79,37783396267782815871025158),(81,1053962723422060682),(82,1058466323049701515),(84,1135041810701279347),(85,16980516919),(90,1974507),(93,126456119214201),(94,1925351),(98,9335174024612539981938),(99,1035946124077326450),(101,1288129554824822810),(102,1892398),(103,9150553451042148909206),(104,1657386792527913033),(106,986372988440338455),(107,138555109056627),(108,69521278376613707965841523),(109,1053963273782313099),(110,1761313),(111,37783101309028271111946246),(112,106115422748817),(113,11806425149669825126432),(114,96768432128039),(115,136902150045729),(116,7969961829223347151000),(117,9335174024612539474034),(118,70730241085215083955568755),(119,1080992019110355094),(122,224852074258438),(125,128657558823059),(126,9187446939189165613191),(130,76171477238713925323776114),(132,282277532887434866873424109578),(133,76170960698353014797861020),(134,1139531115805499549),(135,70730646814484620961644594),(136,118211594494102),(140,102816619323506),(141,100061396860954),(142,16644751392),(144,100616522227758),(148,824256598612434990),(149,968374537145081902),(150,103366643572782),(151,9187564043226314096687),(152,8486470650642897723439),(153,6899911046514189877294),(154,986391134677852206),(155,833228057832972320),(156,129207784398894),(157,9334894775041994407982),(159,93469629620270),(163,8671014676762846969903),(164,704545),(165,13872496542763753201751),(168,1139547610359193714),(170,15704342561),(172,1139547611097399479),(174,139104395943991),(175,136352328237113),(176,1925166),(185,1612345298024603689),(186,9298276037809067155484),(188,27112407080),(195,9335169528157993132184),(200,238),(203,1139547609016713330),(205,8389558380),(206,134704738541683),(209,891425031574052344718489616454),(216,32340684347767820887670790),(218,2140029501773875068934),(224,8634112154473641828406),(227,132506923524311),(231,968390482211733654),(233,7464233779847732975262144062267449),(238,981901281160552563),(240,432),(241,118211594469526),(246,11806461178467179749408),(248,1121499123901980838),(249,96768433111086),(253,1035946122064060530),(270,972895723119181850),(279,307043890308155370335036063782),(286,47834259308566),(288,102816619585650),(290,102816350888050),(292,100067571810419),(311,8338910223695779127410),(313,623996742056138868812214173756),(314,544971293066715168),(315,157788307914784),(317,1085470326815514670),(334,2066283061724913549334),(338,503677388511116232134092336718141211484215),(349,63229100089351),(355,1360118426701742121),(366,68727060914236),(368,562985689696935962),(370,4575067281746565595164),(378,139102919286923),(390,1441187618644951072),(420,138548934615101),(421,9187555036026388283559),(422,120410953375858),(427,675614719956541479),(432,1121520566727778418),(440,319780863518834698),(447,891425033308082321392344514600),(448,1139531665628430507),(451,1139531665762771132),(465,1499200),(467,1135043459901522009),(471,35737886392352),(473,940943844543340039500693594210),(478,424),(480,337795262028316678),(485,131951865233441),(488,129208120270962),(490,118211661160562),(492,121510397894811),(506,75264155662188648540119154),(508,1139547609553887346),(514,1017933926738837618),(515,12886179873),(518,1117024663345430560),(523,842271545871089778),(524,15705333875),(546,139104933027954),(550,75264524642091273383190642),(553,139104664330354),(556,111832242766699426004688923),(561,47832514355250),(563,134704335839346),(565,121509659238538),(567,8782565635006407006921444038983686),(580,74962256118053577792282656),(583,9150666024530427109408),(584,9335137998015013806219),(589,139100771664026),(591,136905641074802),(601,15436898419),(602,282276625491981290012196331552),(611,14943150779229098213398),(612,720928),(614,1135024764042739744),(616,30790016974870),(621,1139534964968824946),(622,413),(631,420),(634,891425031574052344718489354278),(639,428),(641,16107307040),(642,124259646742642),(644,124259109585010),(656,2147696662),(658,940872213216484013512457814088),(664,1139547610090717298),(674,9187577556224219463794),(678,1058458625931436147),(696,517972787932479526),(697,9298280541413661147251),(698,63779392733266),(701,1139547610090455154),(710,986407080079450226),(711,1099002568590942322),(712,655392),(716,43982612807702),(717,1139547061341356147),(718,1099002566443196530),(719,846779546565165170),(720,1139547610761625714),(723,1139547057784496243),(737,986406527370879090),(741,986406526230118514),(744,1062978718233084019),(745,131954281152545),(749,1139547609687883890),(753,8634062633022300176498),(766,26391433527334),(774,138551351017505),(775,50033684881430),(779,68727262290027),(786,712729),(789,13651153631026661179442),(791,218254266155014),(793,4206132400272307453970),(797,3449143),(798,16644243488),(799,3514655),(801,846779546498056307),(804,126456722931745),(812,139104395731059),(813,131954280636463),(816,26374209576),(825,20065976360),(829,3481903),(830,3547439),(834,193522435817504),(838,1139543212648317098),(840,3547447),(849,1017933924591100018),(859,3219787),(862,3318087),(872,28790423584),(875,120409073991837),(877,8389328928),(881,3514711),(885,3514715),(886,37783101309038718351695904),(887,8389263392),(892,1139547610493419634),(897,3449191),(898,3481959),(905,3416427),(906,3481963),(915,36574286156372784414244886),(917,3449203),(922,58830449360938),(924,13872496542763753201752),(929,544998782937718813),(932,111834272426527470155358258),(935,981904029939548275),(936,9187464955233519591538),(937,63779392602162),(943,139104932823154),(950,35738154893344),(954,8120885280),(962,8670956105778502656114),(965,1711506412973932604),(969,116010692010099),(987,12953460783),(1010,517973337956999210),(1022,108203325485551235583762470),(1025,7261682063566002567025611843829807),(1036,1777696),(1046,139101174235281),(1061,119311441690777),(1080,3547423),(1082,11142297321521979711530),(1085,11806425149669892284448),(1090,3506368),(1093,11437526296992653131814),(1095,1080995317913796655),(1108,9335137999664885547210),(1111,1139513522008596634),(1114,1558308699096408090),(1120,707150362641645626),(1122,102814874558598),(1129,3210026233591258021926),(1136,139103053766856),(1137,1117010367546597430),(1138,3416445),(1139,1121496924475826326),(1142,1139516821147631770),(1160,562985690770702365),(1162,132506923581627),(1167,842274297670213779),(1183,234209172063862790),(1184,1693419988129865753),(1185,14020088508102268690461),(1188,13208332681418425950255),(1192,66497856761726133561598091),(1201,1445686270402904086),(1210,9150638968851158327395),(1212,121510666264714),(1214,16106790929),(1231,8634112159971199967296),(1241,106115422830746),(1245,9335110971468977643707),(1246,1288079524898250777),(1268,13356005721448725102666),(1293,1121530462130856089),(1297,109413756493959),(1301,13208413754460270772294),(1311,11437233557518913232918),(1329,12886147105),(1335,508942495779250208),(1348,1040432681274515591),(1355,11142698173774585741350),(1374,132504104689824),(1383,1486237360491945994),(1388,3408064),(1412,138554573144173),(1415,139104597409985),(1427,11142342363015744405542),(1458,136903762043084),(1460,136903761952921),(1470,139103993299131),(1474,2140056525022584700938),(1489,1288059731944095769),(1492,1842040971433844776),(1500,819738705199775883),(1501,9335174029561080512725),(1510,13208413748962376736809),(1511,139104597278913),(1533,139104060408001),(1539,139104597016753),(1550,1572897),(1554,11806479223652350337056),(1555,14020966716623857033248),(1557,222657211752454),(1559,1819489987075645487),(1563,544971292731113504),(1596,132504104689848),(1615,1071985919098724522),(1616,1179695),(1661,842273747645841542),(1668,8120827936),(1686,132505379938449),(1689,1121524415823773900),(1699,14362542169),(1702,139101174431920),(1717,138548935098401),(1721,13208386729564038815782),(1787,126456051392551),(1793,1139516821147631786),(1797,9150620988537844391975),(1802,1396163716999208998),(1803,747731501535123798469728419846),(1844,213858702778378),(1848,35738154827808),(1855,13872496542763753201720),(1864,27179474962),(1867,28590456766482),(1889,508942496047685664),(1893,292762566370123794),(1904,68727597621280),(1928,16107307089),(1930,12953460782),(1943,6287707926264115781526423093952522),(1956,108203104088588605979025455),(1976,1837530776347484185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568941 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2039c1c30001 0x105c0004077839a 0x2c608b8000813b 0x205cc1150001) (w 0xafc00040d38226 0x406162800081ef 0x2083c2c90001 0xbcc00041138596)) (q (w 0x45e1668000822b 0x208fc0310371 0xbb400041258482 0x4f61228000824f) (w 0x20a7c2f10001 0xb04000415385de 0x58e01888c082b7 0x20b2c91f0001))) (q (q (w 0x2af400041679366 0x5be4dd800082d3 0x20b8cb7d0001 0xc40da407b80f6) (w 0x296052800082ef 0x2e120bec59d0001 0x167c000417f8062 0x60e17480008303)) (q (w 0x2096c12d0001 0xc417241899c06 0x42601881088317 0x20c6cc790001) (w 0x4c400040e181c2 0x63e2a680008263 0x20c9c8c50001 0x4cc0004187830e)))) (q (q (q (w 0x65632180008267 0x2047c08f0001 0x3ec00041998dae 0x7e00f800081f7) (w 0x209ac1350001 0x5c000419f83e2 0x68648a8000802f 0x20d2c8ed0001)) (q (w 0x4e400041a78f0a 0x6a613780008273 0x20d6c27b0001 0xecc00040238046) (w 0x4ee09d8000835f 0x20d9ccfb0001 0xc4237410d821a 0x6de01884b4836b))) (q (q (w 0x20dcc4910001 0x46400041bb8936 0x6f645780008233 0x18ca000c2f50001) (w 0xc400c41bf8062 0xbe018802e8033 0x45408684870701 0x1fc0e085968063)) (q (w 0x5da086c0ad00fa 0x1fc402480398072 0x1484086800d008e 0x13bc395805101e2) (w 0x20ac17087a28093 0x3c406980490fc6 0x19c01e804700a2 0x129c0d7404982c2))))) (q (q (q (q (w 0x101c324860d01a6 0x11c02485d302aa 0x1d0438a8067007a 0x11e0b084dd077a) (w 0xd3403881050011 0x57c78a8d4c8093 0x1fbc3fb8e7f04fa 0x16a4028c4dd0e6e)) (q (w 0x12c43f9858f009a 0x1d7c1ec81ba809b 0x12c4026811d0a62 0x13601e804702c2) (w 0x73c47083870111 0x141406d40678222 0x163c1a680490b9a 0x1bc0a9810a80e3))) (q (q (w 0x2a037c34d020e 0x2c404e858d084e 0x1014038836100de 0xf402381610962) (w 0x3941354047809a 0x1ef206dc691016e 0x36c3df87c305ba 0x45c167822703ae)) (q (w 0x46c3f540db820e 0x7843f580db01e2 0x58401e804d008e 0x1e9c007879e808f) (w 0x14c0a683cb1ad6 0x1342026c0dd0046 0x2dc11387d9050e 0x25420380d3022e)))) (q (q (q (w 0x1ed40a4803d009a 0x664203404d808e 0x11c026803d01ce 0x1fc44a183a6808f) (w 0x53c13981750016 0x45c09582cf01a6 0x1d043f980330202 0x267a026c07909ba)) (q (w 0x9e42cb827d0eda 0x28c16780450762 0xcc3fb810701da 0x7ca029c4ef0e56) (w 0xc3401640958b4e 0x1aac0f9809503fe 0x24441d340a389ba 0x5d4005802d0192))) (q (q (w 0x7cc04a827903fe 0x34c07b80a304fa 0x484026822700a6 0xcc03c8003000a) (w 0x584023803d003e 0x4fc78884cc805b 0x4840958129029e 0x45c09a80b90012)) (q (w 0x136023803d0202 0x1f643b6827d0ae5 0xcc08381bb059e 0x48409f850280a7) (w 0xf402980b10366 0xb6023802d009a 0x240eb812103e5 0x4943518181026a)))))) (q (q (q (q (q (w 0x584258803d005a 0x11c0198c1d008e 0x25d440d402d810e 0x13601e8166808f) (w 0x1ed402682750fb1 0xf408382cf0fee 0x1340b38c1c809b 0x15ac684404d807a)) (q (w 0x1443f94053986e 0x8c0348bcf0b52 0x1452020c041005a 0x1c5402980ad0782) (w 0x3426e805b077a 0x1ed400680ad0072 0x1fcc3f887d90a42 0x3c40b080410fee))) (q (q (w 0x37c3fc4039809a 0x1fc429080b3015a 0x5843f980390f6a 0x1fba01cc04d01e2) (w 0x1fdc3f987f9001e 0x3743da8c1d0046 0x116439a400f8072 0x1fc43cc84a7037a)) (q (w 0x1fbc0d584ef0e56 0x3e43cc8115020e 0x1060b080398fda 0x1363c0844b0439) (w 0x134028c0a70f69 0x21c402081430fda 0xe4065404183c2 0x78443880410fd6)))) (q (q (q (w 0xfe4008403982c2 0xe42bd8531027a 0xb400781610962 0x1b45dd81dc8073) (w 0x10422587808083 0x32c05087eb00a2 0x78443880f10286 0x4403485da809b)) (q (w 0x15ec298809101ee 0x5842588039009a 0x68a008c00f005a 0xe673480130e12) (w 0x16c40bf84e90029 0x1e2c0cd84a704b2 0xe5c3f78b090fe2 0x13743a084b30272))) (q (q (w 0x40c37783bd0e0a 0xffc04587f3002b 0x40c1b8840a809b 0x32c1dd80b701fe) (w 0xd0c027804d0fd6 0x1a143f686ef12fa 0x21c437886e30ff2 0x78426e84ff0f6a)) (q (w 0x1492026c4b30272 0x1bbc1a183971612 0x173c3f987f90d0a 0x58426e87410de2) (w 0x3c0168011009a 0x440738c1c8023 0x78a007c087001e 0x46022805f0e9e))))) (q (q (q (q (w 0x129c515832b023a 0x143f983bd0e0a 0x1fc43fb87ef00f2 0x2ea022c033183a) (w 0xb402287f7035a 0x1732022c161001e 0x4ac06380090276 0x4940d4817d0a12)) (q (w 0xb40b084b1008a 0x3c40894045801e 0x45a026c1ab059e 0x28400b852101e2) (w 0x1040ce8c06802f 0x53c09981bb03e6 0x5c06c80030242 0x53c0964041807a))) (q (q (w 0x89c3a440418082 0x13bc395814f0202 0xf60208161007a 0x13c04580d10029) (w 0x1c841ff87f91612 0x563f787ed09ba 0x89c3c5804d1169 0x1cac3f58749009e)) (q (w 0x543f687410dd6 0xf426e84ff09de 0x1140b0802d0fe6 0x16a450d4015801e) (w 0x1b6c3c08575084e 0x1fe425386250776 0xb63f787f10fd6 0xcc60e80870029)))) (q (q (q (w 0x3e007801f001e 0x148200ac1ab020d 0x334007400d801a 0x234002809a801f) (w 0x69401182490f26 0x6ac039804e800b 0x2c9a002c167000a 0x19cc08f403d9bee)) (q (w 0xef433d803c8083 0x3b0c1678015007b 0x9fc13240158fb2 0x543f940458456) (w 0x3a5a00ac005001e 0x1361de867b058e 0x8ac02681ab022d 0x38541358227046a))) (q (q (w 0x13bc31d87df030a 0x1ed40a48157016e 0x160028015001e 0x16bc0874015816a) (w 0x43405981b10456 0x13b42b8822f0036 0x1ecc3f08803030a 0xef438287df0fce)) (q (w 0x30da00dc4ef0e56 0x3c705804d83d6 0x222c11a8e90809f 0x15c2028c823185e) (w 0x21d40288053845e 0x18ec02283bd0cf6 0x11c152405189de 0x1440f483af186e))))))) (q (q (q (q (q (q (w 0x1cac1de87050aca 0x8d4765404789de 0x11c40d888b186e 0x18ec2f8804f008a) (w 0x6c3da800f09de 0x1432c85f1002a 0x2ac3d9401b801e 0x61402987f0808f)) (q (w 0x1fc400e83ae809f 0x173c2b2804f03d2 0x13bc39583bd0e0a 0x11c3da85f10fde) (w 0x3c32c801b0342 0x30da00dc0050966 0x1f640af80451e5e 0x7603184ef0c76))) (q (q (w 0x11e115828104c9 0x129c11a8bcd1d2d 0x1c1402387f1006a 0x13bc395863b077a) (w 0x1fbc3fb800f030a 0xaec01d893e806b 0xd43da403b8e6a 0xea00dc01b002a)) (q (w 0x20412681730362 0xe4290826904d6 0x129c7a485710682 0x61403280630fe2) (w 0xef438285cf0aca 0x1fbc00784ef0c76 0x1ed4002801b002a 0x9f40c68c1c802b)))) (q (q (q (w 0x1ed405b818504d2 0x3c277863b0292 0x6c0b486488037 0x1600a8145000a) (w 0x382009c3410025 0x60c0ca401582da 0xb7c020401b80e6 0x205c761803d01c6)) (q (w 0x1aac283881d0fbe 0x38c70b403589ba 0x1f643f98045040e 0x2b40318035030a) (w 0x140788521001a 0x19ec26e86ab0036 0x2d4277863b077a 0x1822006c7b5001e))) (q (q (w 0x6e4454815b08d6 0x12cc2ab868d0a86 0x9fc1308e168037 0x5b4416403581c6) (w 0xe408f8a968073 0x1d9c3c08e910cee 0x1840318df70fe6 0x148433d80a7015a)) (q (w 0x3c4007801b077a 0x1ed40068507000a 0x3d240098570801b 0x1c143f781850fe2) (w 0x340318521077a 0x1ed4007800501e2 0x196c01a887a800b 0x148405687d90fe6))))) (q (q (q (q (w 0x19f426e86ab00ca 0xc43cc400d83c2 0x131c07987ed020e 0x9fc16781791d22) (w 0x1fcc43d8ec301c6 0x21c426e86ab0fb2 0x340a080f103c2 0x13400e400d801e)) (q (w 0x3409787d90fee 0x3620c8005001e 0x50c11380f10349 0x1e0413e80a704ce) (w 0x1a443db8039062a 0x49c0f08ca110e2 0x2f43da800f001a 0x1dc2e8400d800a))) (q (q (w 0x2f4002401386da 0x3d47b886ee8037 0x1e043cc800b1746 0x1f64070816d02d6) (w 0x1fcc3fc8b0900ba 0x1425b8ca100ca 0x3c27f863f001a 0x1600280430036)) (q (w 0x2e0bc80b31855 0x41a002c0050f69 0x2c403b801303be 0x4e1d18004801b) (w 0x2200dcc25007d 0x2d945dd80fd0002 0x3c09884b302de 0x152c4bc85d0803b)))) (q (q (q (w 0x362018c07302e2 0xc40018077002e 0x2f40078131003a 0xd9c0c74003800a) (w 0x2a407785e716ca 0x4c400680090192 0x4dc2f4400d801e 0x7606480a901de)) (q (w 0x3640048077002d 0x1f64098800d003a 0x1401980bd0006 0x1fda001c7f3001e) (w 0x3b0c39087ef03a6 0x1f64006c4dd14de 0x14283800f0066 0x1fcc2f880bd0006))) (q (q (w 0x440398198802f 0x1e451187f70692 0x4c45378ec304fa 0x1fcc00780330fb2) (w 0x1405e8003002e 0x18bc05785208007 0x47c083867501e2 0x18c03285fd0356)) (q (w 0xb3c0cf87eb02f6 0x29bc761820704fa 0xcc3ec87f30a0e 0x460018005001e) (w 0x17c43ec800d0819 0x141c00780050066 0x3600880bd0006 0x1fdc3f580d70295)))))) (q (q (q (q (q (w 0x103426e87370fde 0x2f40018011001a 0x67c40c834a8007 0x6444478a6f04fa) (w 0x3c00280030746 0x62c3a187ec801b 0x59400485f10002 0xa3c13e87811512)) (q (w 0x29bc7618293052a 0xd5c25e40018fee 0x1ff427280c1004a 0x1fdc0108ca1094e) (w 0x13bc38180790fde 0xe8c00680010fe2 0x1fcc001800f000a 0x35c30b87f08003))) (q (q (w 0x4001800d0ff2 0x223c0c840018fe6 0x3602180008007 0x4002881902b1) (w 0xd0402b83308023 0x7ac2b88d7309ea 0x1c0c10084a700ca 0x1c2c1bf401789de)) (q (w 0x9f40b98661033e 0x173c73883af05be 0x1c2a00ec4ef0e06 0x13d429c83630d6e) (w 0x7a40f587e50e6a 0x5c1ff802d00c6 0x129c381801d0402 0x1fbc3f887f909de)))) (q (q (q (w 0x2d42e785650746 0x14007800d0022 0x20431540058002 0x1484032809f0106) (w 0x1d4a008c4ef0e56 0x27a00bc07d00fe 0x4400b801d80ca 0x12cc0d080008023)) (q (w 0x7ac0294017801a 0xb3c2cd402183d2 0x1fe43f880211ce2 0x3c00080170fde) (w 0x60098005001a 0x17c43fb80d70021 0x3c00280130002 0x5140708ca08003))) (q (q (w 0x2002c00f0002 0x3a000c005183a 0x400f40038006 0x1e0414287b4800b) (w 0x3c24487d8801b 0x4e00c81e08023 0x1e043da87ef014e 0x25a00bc00f0002)) (q (w 0x298c007800d14de 0x4062400d8fb2 0x178c0478bb88043 0x298c00b40258b96) (w 0x20c2006c005001a 0x40078e0b005e 0x2c3c28c858e802f 0x62016c0230322))))) (q (q (q (q (w 0x1fbc22980cf0142 0x3c1a687b5005a 0x1574011815103c2 0x3400081910066) (w 0x1fbc39c87f6805b 0x62423380e9084e 0x2fec5e7851d0b52 0x137439b802d00d2)) (q (w 0x2d42ae87f302a2 0x40c880230066 0x84034402d801a 0x1e02010c0010bb6) (w 0x137439b87f71282 0x840c385a90f6a 0x3401181270066 0xcc05587b48043))) (q (q (w 0x3c010888f001a 0x1fba010c02d0322 0x3c00081e10032 0x29c011c0bd0033) (w 0x3401987b50f02 0x1e040538018805b 0x50c2138276805f 0x3ec1a680f10132)) (q (w 0x340198001004a 0x9601087f9005a 0x10ec2cc88e500b1 0x26f430780f90cae) (w 0x1d9c070816b0f32 0x400787ed004e 0xc63fc80a70b9e 0xc40128d470991)))) (q (q (q (w 0x843f880a7001a 0x8458487f3005a 0x1e040c88559005a 0xbc00680330f6a) (w 0x18f400680330f6a 0x4009800e8043 0x3403580208027 0xa40528008801b)) (q (w 0x40068751069a 0x966fb88d28043 0x843f580b70045 0x30400440218f6a) (w 0x49447381a70232 0x860108001001a 0xd34052858d0011 0x1b4438340238002))) (q (q (w 0x30c0f1832b1292 0x2240248009094a 0x109c425844906ce 0x7ec05287ef0046) (w 0x840068001069a 0x92011c0bd001e 0x3c3ec820702be 0x2f401187f30fd6)) (q (w 0x62010c7b50042 0x71c011c7eb016e 0x7c3da80bd0042 0x34cc0a3401f8002) (w 0x15740078073193e 0x41e88545093e 0x640a0804a8043 0x963da80198002)))))))) (q (q (q (q (q (w 0x7c01280230f69 0x2d400280110042 0x6140df888a803f 0x22c07f801c8043) (w 0x206c770881c803b 0x1b2012c0b70026 0x400683d5017e 0x7e60e801e805b)) (q (w 0xbe006800101d5 0x34c00083f5000d 0xd2437687f88063 0xce00787f30fe2) (w 0x258c186402f805e 0xbe021802e806b 0x8f419986bd02f1 0x9fc01b810900ca))) (q (q (w 0x148421584290506 0x115c00084c9036e 0x3540078123096e 0xc43f5800101a6) (w 0xe1424a402f805e 0x101404e807500f6 0x343a8834d0052 0xa014c00106c2)) (q (w 0x170c0374003805e 0x10140148163013a 0xd8422b800d0ea2 0x57401180010962) (w 0x7c3ec802f0006 0xa6000844c8007 0x118a001c0030f69 0x1540cb87eb044e)))) (q (q (q (w 0x13ec194850507d6 0x2da404986f904fa 0x1d7c0a785a1071e 0xbe000800d088a) (w 0xc63ec801f0066 0x1bb43b382cf12a1 0x64c3f88009004e 0x1fcc01580690ff2)) (q (w 0x4006844b005a 0x2b3c4f44009801e 0x12ac2c8880b101a 0x5e438086d3098e) (w 0x7ac73887f91752 0x18fc0328063036a 0x784141827f0e26 0x2dc0db8ad9110a))) (q (q (w 0x12dc00080090fd6 0xc400f802f001e 0x3282004c0030fb2 0x2600780090052) (w 0x2401180030032 0x10c00880038f6a 0x463ba87e68013 0x28406a80f700cd)) (q (w 0x1c2fd85868033 0x3c40ff84e31a5a 0xa7401a87271942 0x3c0af8df70fee) (w 0x89c2c785a909b6 0x7c2588001080a 0x101426d834d0032 0x123c00f84b10002))))) (q (q (q (w 0x2400780030fb2 0x1dd4009881a800f 0x2400387eb016e 0x206a003c7b50006) (w 0x4400981b7050e 0x460078001016e 0x1fac00887750f81 0x12c4000800700e2)) (q (w 0x1e0018009003e 0x1f6400780ab091d 0x2a008c7b50006 0x4c0458c270506) (w 0x206c4188811002e 0x943f584dd0d56 0x21400d881c8017 0x4e26e86ab1012))) (q (q (w 0x18ec0008021001d 0x28fc05680b30026 0xa1c61b81ed0402 0x1f6401287eb0016) (w 0x13743558ad911ca 0x1c00884ef0c76 0x60018009001e 0x1ee436d801d11c5)) (q (w 0x43d987c10f86 0xc00780070022 0x3400a8c1d000a 0xf1942) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h7 h31 h39 h46 h48 h55 h59 h61 h79 h86 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2568941 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4120,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1187,Z2174,Z3223⟩,⟨(R u1 Z423 1),Z1398,Z2362,Z3559⟩,⟨(R u15 Z632 15),Z1617,(R (R Z2696 u84 84) u114 114),Z3774⟩,⟨Z926,(R u34 Z1924 34),(R Z2907 u128 128),(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4159,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u86 Z1224 86),(R Z2220 u123 123),(R u63 Z3271 63)⟩,⟨Z512,Z1439,(R u48 (R (R Z2459 u46 46) u47 47) 48),Z3598⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2733,Z3826⟩,⟨(R u18 Z972 18),(R u48 Z2031 48),(R (R Z2959 u123 123) u125 125),Z3956⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2247,Z3339⟩,⟨Z546,Z1481,(R (R Z2619 u55 55) u59 59),Z3641⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1802 34),(R (R Z2779 u22 22) u50 50),Z3873⟩,⟨(R u86 Z1057 86),Z2083,Z2994,Z4048⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1349,(R (R Z2302 u47 47) u61 61),Z3488⟩,⟨Z608,Z1516,(R Z2646 u123 123),Z3719⟩,⟨(R u48 Z795 48),Z1872,(R u127 Z2850 127),Z3901⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u34 Z2125 34),Z3112,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4127,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1192,(R (R Z2195 u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1403,Z2374,Z3574⟩,⟨Z643,(R Z1629 u31 31),Z2706,Z3793⟩,⟨Z937,(R u98 Z1938 98),Z2912,Z3935⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z1236,(R u48 Z2224 48),Z3317⟩,⟨(R u15 Z519 15),(R (R Z1446 u84 84) u90 90),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3613⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2742,Z3835⟩,⟨(R u18 Z985 18),(R (R Z2058 u103 103) u112 112),Z2965,Z3960⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1285 u81 81) u90 90),Z2258,Z3422⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),Z2624,Z3651⟩,⟨(R u15 Z779 15),(R u98 Z1827 98),Z2787,Z3878⟩,⟨Z1064,Z2091,(R (R Z3015 u90 90) u114 114),Z4054⟩⟩,⟨⟨Z353,(R (R Z1366 u31 31) u59 59),Z2309,Z3495⟩,⟨Z614,(R u86 Z1528 86),Z2654,Z3735⟩,⟨Z815,Z1887,Z2872,Z3907⟩,⟨(R u7 Z1132 7),(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4131,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u86 Z1210 86),Z2201,(R u127 Z3260 127)⟩,⟨(R u65 Z449 65),Z1411,(R Z2378 u112 112),Z3579⟩,⟨Z653,Z1649,(R (R Z2721 u55 55) u61 61),Z3801⟩,⟨Z961,(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1247,Z2233,Z3323⟩,⟨Z528,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3617⟩,⟨Z719,(R (R Z1768 u33 33) u39 39),(R Z2751 u125 125),Z3848⟩,⟨Z1039,Z2064,Z2971,Z4034⟩⟩,⟨⟨Z275,(R u18 Z1297 18),(R Z2270 u112 112),Z3456⟩,⟨(R Z563 u79 79),Z1501,Z2632,Z3668⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1837 98),(R u86 Z2794 86),Z3882⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2102,Z3085,Z4061⟩⟩,⟨⟨(R Z402 u71 71),Z1375,Z2317,Z3505⟩,⟨Z618,(R u86 Z1535 86),Z2665,Z3758⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1900 u97 97) u103 103),(R Z2881 u55 55),Z3914⟩,⟨Z1168,(R u98 Z2154 98),Z3177,(R (R Z4109 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,Z2209,(R u63 (R u48 Z3267 48) 63)⟩,⟨Z486,Z1420,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3589⟩,⟨(R Z665 u79 79),(R (R Z1656 u95 95) u128 128),Z2727,Z3813⟩,⟨(R (R Z965 u81 81) u84 84),(R u48 Z2026 48),Z2946,(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1256 u17 17),(R u48 Z2240 48),Z3328⟩,⟨Z532,(R (R Z1471 u31 31) u61 61),Z2598,Z3632⟩,⟨Z723,Z1792,Z2761,Z3860⟩,⟨(R (R Z1048 u17 17) u22 22),Z2074,(R Z2989 u50 50),Z4040⟩⟩,⟨⟨(R u86 Z287 86),(R u18 Z1306 18),Z2294,Z3463⟩,⟨Z595,Z1507,(R Z2641 u123 123),Z3703⟩,⟨Z789,(R u98 Z1841 98),(R u127 Z2837 127),Z3886⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z2112 u97 97),(R Z3093 u59 59),(R (R Z4067 u39 39) u103 103)⟩⟩,⟨⟨Z406,(R (R Z1392 u95 95) u123 123),(R Z2326 u125 125),Z3536⟩,⟨(R u15 Z622 15),Z1542,Z2679,Z3763⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u34 Z1906 34),Z2892,Z3918⟩,⟨(R (R Z1179 u71 71) u95 95),(R u98 Z2161 98),(R (R Z3201 u46 46) u61 61),(R (R Z4113 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,Z2179,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z424 1),Z1399,Z2363,Z3560⟩,⟨(R u15 Z633 15),Z1618,(R (R Z2697 u84 84) u114 114),Z3787⟩,⟨Z934,(R u98 Z1932 98),(R Z2909 u128 128),Z3929⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4160,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1228,(R Z2221 u123 123),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u15 Z513 15),(R (R Z1441 u84 84) u90 90),(R u48 (R Z2460 u47 47) 48),Z3602⟩,⟨Z671,(R u98 Z1735 98),Z2736,Z3829⟩,⟨(R u18 Z974 18),(R Z2034 u39 39),(R (R Z2960 u123 123) u125 125),Z3957⟩⟩,⟨⟨(R u65 Z226 65),Z1277,Z2252,Z3341⟩,⟨Z547,Z1490,(R (R Z2620 u55 55) u59 59),Z3642⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1810 34),Z2781,Z3874⟩,⟨(R u86 Z1058 86),(R Z2086 u33 33),Z2997,Z4049⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1355,Z2303,Z3489⟩,⟨Z610,(R Z1521 u22 22),Z2647,Z3722⟩,⟨(R u48 Z796 48),(R (R Z1874 u33 33) u39 39),(R Z2855 u103 103),Z3902⟩,⟨(R u86 Z1126 86),(R u34 Z2131 34),Z3113,Z4075⟩⟩⟩,⟨⟨⟨⟨Z88,Z4128,Z88,Z88⟩,Z1199,(R (R Z2196 u47 47) u59 59),(R Z3228 u125 125)⟩,⟨(R u65 Z443 65),Z1404,Z2375,Z3575⟩,⟨Z650,(R Z1630 u31 31),Z2707,Z3794⟩,⟨(R Z940 u17 17),(R u98 Z1942 98),Z2920,Z3936⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4164,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1239,(R u48 Z2228 48),Z3318⟩,⟨Z522,Z1447,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3614⟩,⟨Z707,Z1746,(R Z2747 u125 125),Z3837⟩,⟨Z1023,(R (R Z2059 u103 103) u112 112),Z2966,Z4019⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1286 u81 81) u90 90),Z2259,Z3424⟩,⟨(R Z559 u79 79),(R Z1498 u125 125),Z2626,Z3661⟩,⟨(R u15 Z780 15),(R u98 Z1828 98),(R u86 Z2788 86),Z3879⟩,⟨Z1065,Z2093,(R (R Z3016 u90 90) u114 114),Z4055⟩⟩,⟨⟨Z396,(R (R Z1367 u31 31) u59 59),Z2311,Z3496⟩,⟨Z615,Z1529,Z2655,Z3739⟩,⟨Z817,Z1888,Z2875,Z3908⟩,⟨(R u7 Z1135 7),(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128),(R (R Z4103 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u86 Z1211 86),Z2203,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z450 65),Z1412,(R Z2379 u112 112),Z3581⟩,⟨Z654,(R Z1653 u95 95),(R (R Z2722 u55 55) u61 61),Z3803⟩,⟨Z962,Z1955,(R (R Z2934 u59 59) u61 61),Z3944⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1248,(R u48 Z2235 48),Z3324⟩,⟨(R u15 Z529 15),Z1464,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3618⟩,⟨Z720,(R (R Z1769 u33 33) u39 39),(R Z2752 u125 125),Z3849⟩,⟨Z1043,Z2065,Z2972,Z4035⟩⟩,⟨⟨(R u86 Z276 86),(R u18 Z1299 18),(R Z2271 u112 112),Z3458⟩,⟨Z565,Z1503,Z2633,Z3670⟩,⟨(R u15 Z785 15),(R u98 Z1838 98),(R u86 Z2795 86),Z3883⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2103,Z3087,Z4062⟩⟩,⟨⟨(R Z403 u71 71),Z1381,Z2320,Z3517⟩,⟨(R u15 Z619 15),Z1536,(R Z2671 u50 50),Z3759⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1901 u97 97) u103 103),(R Z2883 u55 55),Z3915⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z2157 98),(R (R Z3198 u46 46) u61 61),(R (R Z4110 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,Z2214,(R u63 Z3268 63)⟩,⟨Z498,Z1426,(R u48 Z2453 48),Z3591⟩,⟨(R Z666 u79 79),(R (R Z1657 u95 95) u128 128),Z2729,Z3816⟩,⟨(R (R Z966 u81 81) u84 84),Z2027,Z2947,Z3950⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1259 u17 17),(R u48 Z2241 48),Z3333⟩,⟨Z536,(R (R Z1473 u31 31) u61 61),Z2610,Z3633⟩,⟨(R u15 Z725 15),(R (R Z1794 u97 97) u103 103),Z2767,Z3861⟩,⟨(R u86 Z1051 86),Z2076,(R Z2990 u50 50),Z4044⟩⟩,⟨⟨Z288,Z1341,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3464⟩,⟨Z597,Z1510,(R Z2642 u123 123),Z3704⟩,⟨(R u48 Z790 48),Z1850,(R u127 Z2841 127),Z3895⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z2114 u97 97),(R Z3094 u59 59),Z4068⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1393 u95 95) u123 123),(R Z2327 u125 125),Z3540⟩,⟨Z628,(R u86 Z1546 86),Z2681,Z3764⟩,⟨Z917,(R u34 Z1911 34),Z2897,Z3923⟩,⟨(R (R Z1180 u71 71) u95 95),(R u98 Z2163 98),Z3220,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,Z2185,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1400,Z2364,Z3561⟩,⟨(R u15 Z634 15),Z1620,(R (R Z2699 u84 84) u114 114),Z3789⟩,⟨Z935,(R u98 Z1936 98),(R Z2910 u128 128),Z3930⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,(R Z1233 u84 84),(R Z2222 u123 123),(R u63 Z3273 63)⟩,⟨(R u15 Z517 15),(R (R Z1442 u84 84) u90 90),Z2488,Z3603⟩,⟨(R Z694 u46 46),(R u98 Z1736 98),Z2738,Z3830⟩,⟨(R u18 Z981 18),Z2053,(R (R Z2961 u123 123) u125 125),Z3958⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2253,Z3375⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),Z2621,Z3644⟩,⟨Z777,(R u34 Z1811 34),Z2782,Z3875⟩,⟨(R u86 Z1059 86),(R Z2088 u33 33),Z3003,Z4050⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R (R Z1363 u31 31) u59 59),Z2304,Z3491⟩,⟨Z612,(R Z1525 u22 22),Z2652,Z3732⟩,⟨(R u48 Z797 48),(R (R Z1875 u33 33) u39 39),Z2859,Z3903⟩,⟨Z1129,(R u34 Z2132 34),Z3117,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4129,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1200,Z2197,(R Z3229 u128 128)⟩,⟨(R u65 Z446 65),Z1406,(R Z2376 u112 112),Z3577⟩,⟨Z651,(R Z1631 u31 31),Z2710,Z3799⟩,⟨(R Z941 u17 17),(R u98 Z1943 98),Z2922,Z3937⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4165,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1242,(R u48 Z2229 48),Z3319⟩,⟨(R u15 Z524 15),Z1452,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3615⟩,⟨Z713,Z1754,(R Z2748 u125 125),Z3842⟩,⟨Z1037,(R (R Z2061 u103 103) u112 112),Z2968,(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨(R Z244 u71 71),(R u18 Z1290 18),Z2265,Z3445⟩,⟨(R Z560 u79 79),(R (R Z1499 u95 95) u125 125),Z2627,Z3663⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1829 98),(R u86 Z2789 86),Z3880⟩,⟨Z1069,Z2094,(R (R Z3017 u90 90) u114 114),Z4059⟩⟩,⟨⟨(R Z400 u71 71),Z1369,Z2313,Z3498⟩,⟨Z616,Z1530,Z2656,Z3741⟩,⟨Z820,Z1898,Z2878,Z3912⟩,⟨(R u7 Z1141 7),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128),(R (R Z4104 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u86 Z1212 86),Z2205,(R u63 Z3265 63)⟩,⟨(R u65 Z452 65),Z1413,(R Z2381 u112 112),Z3582⟩,⟨Z663,(R (R Z1654 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3806⟩,⟨Z963,Z2011,(R (R Z2935 u59 59) u61 61),Z3945⟩⟩,⟨⟨(R u1 Z200 1),Z1251,(R u48 Z2236 48),Z3325⟩,⟨(R u15 Z530 15),(R (R Z1469 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3619⟩,⟨Z721,Z1780,Z2753,Z3854⟩,⟨(R (R Z1044 u17 17) u22 22),Z2067,Z2977,(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨(R u86 Z281 86),(R u18 Z1302 18),(R Z2275 u112 112),Z3460⟩,⟨Z575,Z1504,Z2636,Z3696⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z1839 98),(R u86 Z2799 86),Z3884⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2106,Z3091,Z4063⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1389 u95 95) u123 123),(R Z2323 u125 125),Z3521⟩,⟨(R u15 Z620 15),(R u86 Z1540 86),(R Z2673 u50 50),Z3760⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1904 u97 97) u103 103),(R Z2884 u55 55),Z3916⟩,⟨(R Z1177 u95 95),(R u98 Z2158 98),(R Z3199 u61 61),(R (R Z4111 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u86 Z1222 86),(R Z2217 u123 123),(R u63 Z3269 63)⟩,⟨(R (R Z509 u66 66) u90 90),Z1427,(R u48 (R (R Z2456 u46 46) u47 47) 48),Z3595⟩,⟨(R Z667 u79 79),(R u34 Z1719 34),Z2730,Z3817⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2028 48),Z2948,Z3951⟩⟩,⟨⟨(R u1 Z211 1),(R Z1260 u17 17),(R u48 Z2242 48),Z3335⟩,⟨Z541,Z1478,(R (R Z2615 u55 55) u59 59),Z3635⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R Z1795 u97 97) u103 103),(R (R Z2776 u22 22) u50 50),Z3866⟩,⟨(R u86 Z1052 86),Z2077,(R Z2991 u50 50),Z4045⟩⟩,⟨⟨(R u86 Z293 86),Z1343,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3465⟩,⟨Z599,Z1512,(R Z2644 u123 123),Z3706⟩,⟨(R u48 Z793 48),Z1852,(R u127 Z2843 127),Z3896⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2115 u97 97),(R Z3096 u59 59),Z4069⟩⟩,⟨⟨(R u1 Z420 1),Z1394,(R Z2328 u125 125),Z3543⟩,⟨(R u15 Z630 15),(R Z1549 u90 90),Z2690,Z3765⟩,⟨Z922,(R u34 Z1917 34),Z2904,Z3924⟩,⟨(R (R Z1181 u71 71) u95 95),Z2166,Z3221,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1191,(R (R Z2193 u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1401,Z2365,Z3572⟩,⟨Z637,(R Z1628 u31 31),Z2700,Z3791⟩,⟨Z936,(R u98 Z1937 98),(R Z2911 u128 128),Z3934⟩⟩,⟨⟨⟨Z174,Z4162,Z174,Z174⟩,Z1235,Z2223,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u15 Z518 15),(R (R Z1444 u84 84) u90 90),Z2499,Z3604⟩,⟨(R Z695 u46 46),(R u98 Z1739 98),Z2739,Z3831⟩,⟨(R u18 Z983 18),Z2056,(R (R Z2964 u123 123) u125 125),Z3959⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1282 u81 81) u90 90),Z2257,Z3385⟩,⟨Z554,(R (R Z1496 u95 95) u125 125),Z2623,Z3649⟩,⟨(R u15 Z778 15),(R u98 Z1826 98),(R u86 Z2783 86),Z3876⟩,⟨Z1063,(R Z2089 u33 33),(R (R Z3013 u90 90) u114 114),(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R (R Z1364 u31 31) u59 59),Z2306,Z3493⟩,⟨Z613,(R Z1526 u22 22),Z2653,Z3733⟩,⟨Z814,Z1886,Z2871,(R (R Z3906 u39 39) u103 103)⟩,⟨Z1130,(R u34 Z2137 34),(R (R Z3118 u123 123) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4130,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,Z2200,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z447 65),Z1407,(R Z2377 u112 112),Z3578⟩,⟨Z652,Z1643,Z2719,Z3800⟩,⟨Z960,(R u98 Z1948 98),Z2932,Z3938⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4166,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1245,(R u48 Z2230 48),Z3321⟩,⟨(R u15 Z525 15),Z1453,Z2525,Z3616⟩,⟨Z718,Z1766,(R Z2750 u125 125),Z3847⟩,⟨Z1038,(R (R Z2062 u103 103) u112 112),Z2969,Z4032⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u18 Z1293 18),Z2269,Z3449⟩,⟨(R Z561 u79 79),Z1500,Z2630,Z3665⟩,⟨(R u15 Z783 15),(R u98 Z1836 98),Z2793,Z3881⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2096,Z3071,Z4060⟩⟩,⟨⟨(R Z401 u71 71),Z1370,Z2315,Z3500⟩,⟨Z617,(R u86 Z1534 86),Z2664,Z3756⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1899 u97 97) u103 103),(R Z2880 u55 55),Z3913⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),(R Z3123 u128 128),(R (R Z4108 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4154,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,Z2207,(R u63 Z3266 63)⟩,⟨Z455,Z1418,(R u127 Z2420 127),Z3586⟩,⟨Z664,(R (R Z1655 u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3810⟩,⟨(R (R Z964 u81 81) u84 84),(R u48 Z2025 48),(R (R Z2938 u59 59) u61 61),Z3946⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1254,Z2239,Z3327⟩,⟨(R u15 Z531 15),(R (R Z1470 u31 31) u61 61),Z2594,Z3620⟩,⟨Z722,Z1781,Z2755,Z3858⟩,⟨(R (R Z1046 u17 17) u22 22),Z2070,Z2978,Z4039⟩⟩,⟨⟨(R u86 Z283 86),(R u18 Z1303 18),Z2276,Z3462⟩,⟨Z594,Z1506,Z2639,Z3697⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1840 98),(R u127 Z2834 127),Z3885⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2109,(R Z3092 u59 59),Z4064⟩⟩,⟨⟨Z405,(R (R Z1390 u95 95) u123 123),(R Z2325 u125 125),Z3524⟩,⟨(R u15 Z621 15),(R u86 Z1541 86),Z2678,Z3762⟩,⟨(R u18 Z891 18),Z1905,Z2891,Z3917⟩,⟨(R Z1178 u71 71),(R u98 Z2160 98),(R (R Z3200 u46 46) u61 61),(R (R Z4112 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u86 Z1223 86),(R Z2219 u123 123),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R (R Z510 u66 66) u90 90),Z1430,(R u48 (R (R Z2458 u46 46) u47 47) 48),Z3596⟩,⟨(R Z668 u79 79),(R u34 Z1723 34),Z2732,Z3823⟩,⟨(R u18 Z971 18),(R u48 Z2029 48),Z2958,Z3955⟩⟩,⟨⟨(R u1 Z212 1),Z1273,Z2243,Z3337⟩,⟨Z542,Z1479,(R (R Z2616 u55 55) u59 59),Z3639⟩,⟨(R u15 (R u7 Z729 7) 15),Z1799,(R (R Z2778 u22 22) u50 50),Z3868⟩,⟨(R u86 Z1053 86),Z2080,Z2992,Z4046⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1344,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3467⟩,⟨Z604,Z1513,(R Z2645 u123 123),Z3716⟩,⟨Z794,Z1860,(R u127 Z2847 127),Z3900⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u34 Z2119 34),Z3111,Z4073⟩⟩,⟨⟨(R u1 Z421 1),Z1395,Z2361,Z3553⟩,⟨(R u15 Z631 15),Z1606,(R (R Z2695 u84 84) u114 114),Z3773⟩,⟨Z924,(R u34 Z1918 34),(R Z2906 u128 128),Z3925⟩,⟨Z1182,Z2170,Z3222,Z4119⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
