import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2076547 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 117108257235091) (lf 1414163272303001642) (lf 132507057856721) (lf 117108257235091)) (node (lf 105563922071696) (lf 13758980235) (lf 139104597410012) (lf 105563922071696)) (node (lf 15906250925) (lf 1777753) (lf 3424599) (lf 15906250925))) (node (node (lf 84122371432583) (lf 31339772796951) (lf 136905372803273) (lf 1425454)) (node (lf 84628054252200188107210772) (lf 68723839311917) (lf 134156727894226) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 14832738445) (lf 3162371) (lf 127005875364007)) (node (lf 35737416622121) (lf 6241738779) (lf 3309923) (lf 35737416622121))) (node (node (lf 86321394720907) (lf 66524279136309) (lf 129207851638955) (lf 138550679928886)) (node (lf 3959644171) (lf 106115221553312) (lf 139104664576181) (lf 3959644171)) (node (lf 15637881001) (lf 16174948497) (lf 3391773) (lf 15637881001)) (node (lf 106114751783057) (lf 139103053652125) (lf 3424627) (lf 106114751783057))) (node (node (lf 936845490254913676) (lf 136902151184567) (lf 130307900154029) (lf 138554572243056)) (node (lf 990879889489084556) (lf 5973352521) (lf 13872528070709319761976) (lf 990879889489084556)) (node (lf 129204227498123) (lf 14564368595) (lf 3522875) (lf 129204227498123)) (node (lf 32439284441139) (lf 194621209395299) (lf 3408255) (lf 32439284441139)))) (node (node (node (lf 9799024774) (lf 4094107701) (lf 1908841) (lf 126454038577176)) (node (lf 954862087250813074) (lf 102816351084699) (lf 132506990739632) (lf 954862087250813074)) (node (lf 1482921) (lf 5436448843) (lf 139104597410012) (lf 1482921)) (node (lf 3288719403) (lf 991321) (lf 3391835) (lf 3288719403))) (node (node (lf 900812294115631238) (lf 1396146674501730326) (lf 1117024664621465800) (lf 1884262)) (node (lf 119307817394327) (lf 35738222010401) (lf 2007157) (lf 119307817394327)) (node (lf 1035923583082487942) (lf 1712327) (lf 3293443) (lf 1035923583082487942)) (node (lf 62125695688721) (lf 190221015138330) (lf 3342697) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 66524279136297) (lf 129207784521898) (lf 131954281152576)) (node (lf 102265051635858) (lf 1745097) (lf 136905641074869) (lf 102265051635858)) (node (lf 32438747504683) (lf 1728595) (lf 3326245) (lf 32438747504683)) (node (lf 132504104607917) (lf 138553297830044) (lf 3342709) (lf 132504104607917))) (node (node (lf 10134659219) (lf 106115288703129) (lf 139104127393965) (lf 10134659219)) (node (lf 2214830105) (lf 14564335817) (lf 136904835801273) (lf 2214830105)) (node (lf 129205167022219) (lf 14832836821) (lf 3473729) (lf 129205167022219)) (node (lf 102816619602099) (lf 16242262243) (lf 3539327) (lf 102816619602099)))) (node (node (node (lf 4764917767) (lf 12416622771) (lf 66528037642313) (lf 138548666662936)) (node (lf 3691175955) (lf 102816283967642) (lf 1085497268139327664) (lf 3691175955)) (node (lf 30239724216359) (lf 14027432139) (lf 1056893) (lf 30239724216359)) (node (lf 96768768688294) (lf 8120901717) (lf 3375457) (lf 96768768688294))) (node (node (lf 5033385995) (lf 100617327796375) (lf 1925227) (lf 2031736)) (node (lf 7969714099905612644488) (lf 11806492703664571351072) (lf 68727597867061) (lf 7969714099905612644488)) (node (lf 3825541159) (lf 5436448785) (lf 3482023) (lf 3825541159)) (node (lf 62126769446953) (lf 1024093) (lf 3285391) (lf 62126769446953))) (node (node (lf 1187857) (lf 35737953443865) (lf 68727060930605) (lf 131956831289446)) (node (lf 85837127663781805736280084) (lf 6912811079) (lf 1135041812513849524) (lf 85837127663781805736280084)) (node (lf 58827831894059) (lf 133604958691475) (lf 3522863) (lf 58827831894059)) (node (lf 132503030800529) (lf 1585337443753328720) (lf 3449251) (lf 132503030800529))) (node (node (lf 10403111059) (lf 136902151184553) (lf 1135037413930401964) (lf 10403111059)) (node (lf 4362346521) (lf 14564270217) (lf 136904768684216) (lf 4362346521)) (node (lf 1417261) (lf 14832803989) (lf 3178821) (lf 1417261)) (node (lf 133603213615283) (lf 1612345848116297766) (lf 95667175669776) (lf 133603213615283)))) (node (node (node (lf 11208417415) (lf 16443187381) (lf 132506789404873) (lf 126454307012636)) (node (lf 83573018345606) (lf 68723839311931) (lf 1666395641519816754) (lf 83573018345606)) (node (lf 127005338443943) (lf 14832771277) (lf 8658034753) (lf 127005338443943)) (node (lf 11745444006) (lf 136903762026649) (lf 3514795) (lf 11745444006))) (node (node (lf 11476885643) (lf 101167352037526) (lf 1630362445917274154) (lf 131953073193006)) (node (lf 7969822190145161560200) (lf 106115221553312) (lf 139104933028083) (lf 7969822190145161560200)) (node (lf 11342766217) (lf 16174948557) (lf 3211535) (lf 11342766217)) (node (lf 132503030849709) (lf 8389369941) (lf 3482023) (lf 132503030849709))) (node (node (lf 114910844690577) (lf 101717107974297) (lf 132507057873101) (lf 136355146301546)) (node (lf 121506840682645) (lf 15503777927) (lf 66528305946681) (lf 121506840682645)) (node (lf 96218878664843) (lf 5973385299) (lf 3506487) (lf 96218878664843)) (node (lf 8855301943827497320592) (lf 1859683) (lf 3391869) (lf 8855301943827497320592))) (node (node (lf 14161240211) (lf 9150449853405433594024) (lf 13577380161132188991568) (lf 14161240211)) (node (lf 106113677893777) (lf 7181279307) (lf 14020102025498824900668) (lf 106113677893777)) (node (lf 11879686315) (lf 188022394601542) (lf 3211591) (lf 11879686315)) (node (lf 133602945163411) (lf 128108608413863) (lf 128652524994576) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 1044962122311188646) (lf 1245208)) (node (lf 99516339658901) (lf 1414163272303001626) (lf 132507057856689) (lf 99516339658901)) (node (lf 105563922038928) (lf 15772246155) (lf 16980541676) (lf 105563922038928)) (node (lf 15906218125) (lf 729173) (lf 3490135) (lf 15906218125))) (node (node (lf 92919001325703) (lf 30239992635415) (lf 136905372803241) (lf 1490998)) (node (lf 84628054252200188107210760) (lf 68723839311901) (lf 134156727894194) (lf 84628054252200188107210760)) (node (lf 127005338427527) (lf 15906480269) (lf 3187075) (lf 127005338427527)) (node (lf 62125695688745) (lf 190221686292554) (lf 3342691) (lf 62125695688745))) (node (node (lf 95117487743115) (lf 35737953558569) (lf 129758144512202) (lf 105565599039546)) (node (lf 102814874558611) (lf 696393) (lf 134706483601589) (lf 102814874558611)) (node (lf 15637749897) (lf 132505178579089) (lf 3178789) (lf 15637749897)) (node (lf 132504104607919) (lf 138553297895628) (lf 3506547) (lf 132504104607919))) (node (node (lf 936845490254913672) (lf 101717107875993) (lf 139104396091597) (lf 138555109113976)) (node (lf 990878240020267148) (lf 7047094345) (lf 136905641238745) (lf 990878240020267148)) (node (lf 102816082649227) (lf 14832804051) (lf 3350935) (lf 102816082649227)) (node (lf 63225610018867) (lf 133606435250403) (lf 3441023) (lf 63225610018867)))) (node (node (node (lf 1105927) (lf 7852204085) (lf 66528037642343) (lf 128653061865496)) (node (lf 954862087519248530) (lf 12550815914) (lf 1085497268139327664) (lf 954862087519248530)) (node (lf 1482925) (lf 6241787981) (lf 3129472) (lf 1482925)) (node (lf 3154468903) (lf 729113) (lf 3440987) (lf 3154468903))) (node (node (lf 900812294652502150) (lf 1396146124410372118) (lf 1080992019110232232) (lf 1917034)) (node (lf 119307817394325) (lf 35738221944865) (lf 68727597867123) (lf 119307817394325)) (node (lf 1035927981128999046) (lf 13960298694) (lf 3326211) (lf 1035927981128999046)) (node (lf 35737416605713) (lf 1810525) (lf 3391851) (lf 35737416605713))) (node (node (lf 918828891648401546) (lf 66524279136281) (lf 1941613) (lf 136352327729216)) (node (lf 102265051635850) (lf 1745101) (lf 139104664330421) (lf 102265051635850)) (node (lf 58827026571307) (lf 696403) (lf 3162411) (lf 58827026571307)) (node (lf 132503030833297) (lf 6241853521) (lf 3252619) (lf 132503030833297))) (node (node (lf 10403094675) (lf 136902151184565) (lf 1135039063399416012) (lf 10403094675)) (node (lf 2214830097) (lf 15638077641) (lf 136905574121688) (lf 2214830097)) (node (lf 837765199746654346) (lf 16443449557) (lf 3506497) (lf 837765199746654346)) (node (lf 100617462112403) (lf 1892455) (lf 83572547584016) (lf 100617462112403)))) (node (node (node (lf 10134560903) (lf 12148170901) (lf 66528037642281) (lf 1277980)) (node (lf 3691175943) (lf 35738222026805) (lf 1990771) (lf 3691175943)) (node (lf 56628540203047) (lf 14832738507) (lf 8658067521) (lf 56628540203047)) (node (lf 96768768688294) (lf 66526426865689) (lf 3408225) (lf 96768768688294))) (node (node (lf 10403029131) (lf 828762948696850582) (lf 59930565173323) (lf 2064508)) (node (lf 7969822190145161576596) (lf 11806492703664571285536) (lf 13724918087124272185396) (lf 7969822190145161576596)) (node (lf 7046897705) (lf 7583965257) (lf 3514795) (lf 7046897705)) (node (lf 62126769446929) (lf 761885) (lf 3375473) (lf 62126769446929))) (node (node (lf 5435957257) (lf 66524816023593) (lf 13429734148749316948012) (lf 136354877866086)) (node (lf 121506840682651) (lf 1468229558448218118) (lf 1135043461982617780) (lf 121506840682651)) (node (lf 58827026554891) (lf 14228807826) (lf 3359031) (lf 58827026554891)) (node (lf 132504104607889) (lf 1585337443753328672) (lf 3187075) (lf 132504104607889))) (node (node (lf 12013723795) (lf 136902151184537) (lf 1135039063399170220) (lf 12013723795)) (node (lf 4362346513) (lf 15638012041) (lf 2072701) (lf 4362346513)) (node (lf 7315234859) (lf 16443416725) (lf 3293509) (lf 7315234859)) (node (lf 133602810945683) (lf 1612345848116068390) (lf 100065222246416) (lf 133602810945683)))) (node (node (node (lf 13355901063) (lf 16443154581) (lf 132506789404841) (lf 131951865233436)) (node (lf 100065759912082) (lf 68723570860085) (lf 1666395641519685682) (lf 100065759912082)) (node (lf 100616656707719) (lf 15906513101) (lf 1056881) (lf 100616656707719)) (node (lf 1450033) (lf 136903761928345) (lf 3539297) (lf 1450033))) (node (node (lf 13624369291) (lf 100617260679318) (lf 130307900334283) (lf 133052584837166)) (node (lf 1269787) (lf 12953518256) (lf 136905641320661) (lf 1269787)) (node (lf 15637749927) (lf 14027432081) (lf 3244303) (lf 15637749927)) (node (lf 106114751783081) (lf 8389369933) (lf 3506545) (lf 106114751783081))) (node (node (lf 792721505079361672) (lf 136901614297269) (lf 132507057873069) (lf 138554169589866)) (node (lf 720662262378037388) (lf 126457260597382) (lf 13872528070710125199448) (lf 720662262378037388)) (node (lf 129204361732267) (lf 7852466261) (lf 3522871) (lf 129204361732267)) (node (lf 8855301943827497287824) (lf 63229100089443) (lf 3416479) (lf 8855301943827497287824))) (node (node (lf 14161436819) (lf 9150418326558640242840) (lf 13577380161132188991536) (lf 14161436819)) (node (lf 106113677861009) (lf 7181262859) (lf 14020102025498824769596) (lf 106113677861009)) (node (lf 11611234445) (lf 188022394601494) (lf 3162443) (lf 11611234445)) (node (lf 133603213598867) (lf 127008828350631) (lf 131951059927056) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 3825639475) (lf 127558852591782) (lf 102264782405656)) (node (lf 117108525703317) (lf 1414163272302936090) (lf 132506789224625) (lf 117108525703317)) (node (lf 160532187676712) (lf 128656552321162) (lf 16980541660) (lf 160532187676712)) (node (lf 1062946280693907596) (lf 8120901717) (lf 3539287) (lf 1062946280693907596))) (node (node (lf 92919001391241) (lf 1396146674501828646) (lf 132506789159081) (lf 1523770)) (node (lf 88520954929301) (lf 1581121) (lf 134156727763122) (lf 88520954929301)) (node (lf 127005875298439) (lf 14027415751) (lf 3195139) (lf 127005875298439)) (node (lf 35737416622097) (lf 190221686292506) (lf 3424615) (lf 35737416622097))) (node (node (lf 112710479093899) (lf 35737953558553) (lf 129758144512170) (lf 138550948364346)) (node (lf 102814874558603) (lf 178126521466952) (lf 139104933028053) (lf 102814874558603)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 3227941) (lf 8560118009301034123400)) (node (lf 132503030849681) (lf 121510263619740) (lf 3277173) (lf 132503030849681))) (node (node (lf 7674638256168252833928) (lf 136901614297257) (lf 139104396091565) (lf 7674638256168252833928)) (node (lf 990879889489035404) (lf 14564270279) (lf 136905641238713) (lf 990879889489035404)) (node (lf 129205167055019) (lf 16443416787) (lf 3375425) (lf 129205167055019)) (node (lf 32439284424723) (lf 15705358563) (lf 3473791) (lf 32439284424723)))) (node (node (node (lf 319495) (lf 4094074901) (lf 66527500755017) (lf 131951596797976)) (node (lf 1237015) (lf 12550815898) (lf 132506990543024) (lf 1237015)) (node (lf 12081004712) (lf 7315529805) (lf 8658067577) (lf 12081004712)) (node (lf 1360113478899417126) (lf 8120901705) (lf 3490139) (lf 1360113478899417126))) (node (node (lf 352267) (lf 101717107957927) (lf 1117020816129196200) (lf 1966192)) (node (lf 101715631349897) (lf 35737953509409) (lf 66528306159669) (lf 101715631349897)) (node (lf 1384489) (lf 1712209) (lf 3350935) (lf 1384489)) (node (lf 62126769446957) (lf 761941) (lf 3457387) (lf 62126769446957))) (node (node (lf 918828892453707914) (lf 35737953542169) (lf 68727060930667) (lf 138551351017536)) (node (lf 102264984453258) (lf 14228750536) (lf 1135043461982863540) (lf 102264984453258)) (node (lf 58827831877675) (lf 942163) (lf 3359023) (lf 58827831877675)) (node (lf 106114751733905) (lf 6241853473) (lf 3375481) (lf 106114751733905))) (node (node (lf 12013707411) (lf 136901614280857) (lf 1135039063399415980) (lf 12013707411)) (node (lf 4362346525) (lf 14027399305) (lf 136905574121656) (lf 4362346525)) (node (lf 1053937981860438154) (lf 14564368533) (lf 3522881) (lf 1053937981860438154)) (node (lf 133602945179827) (lf 57731273482279) (lf 85771570872336) (lf 133602945179827)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 13282196222757367775272) (lf 102265050841116)) (node (lf 100615582834835) (lf 35738222026797) (lf 64329148555315) (lf 100615582834835)) (node (lf 100617059377319) (lf 15906480331) (lf 8658034801) (lf 100617059377319)) (node (lf 11812593834) (lf 5973286937) (lf 3440993) (lf 11812593834))) (node (node (lf 11476770955) (lf 101167352135846) (lf 1630362445917470794) (lf 105564793733166)) (node (lf 7969822186296669536392) (lf 11806492703664302850080) (lf 13724936101522781667380) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 5436416017) (lf 3547567) (lf 11879653543)) (node (lf 106114751783085) (lf 8389369933) (lf 3441009) (lf 106114751783085))) (node (node (lf 97316510998665) (lf 66524816023577) (lf 13429788191944845393964) (lf 138553901154406)) (node (lf 121506572230805) (lf 15503794375) (lf 2039929) (lf 121506572230805)) (node (lf 10994736881380184383498) (lf 16242073746) (lf 3424567) (lf 10994736881380184383498)) (node (lf 7084346957107568115856) (lf 1585337443753263136) (lf 3219847) (lf 7084346957107568115856))) (node (node (lf 14161207443) (lf 136901614182553) (lf 62129722499121) (lf 14161207443)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 68727329366077) (lf 88521223381137)) (node (lf 4094042157) (lf 5973368903) (lf 3342661) (lf 4094042157)) (node (lf 102816619585683) (lf 128108608643271) (lf 105562780467216) (lf 102816619585683)))) (node (node (node (lf 13356032135) (lf 1098979476296319124) (lf 136904835915977) (lf 136349911810076)) (node (lf 100065759912070) (lf 68723570860061) (lf 1666395090623021106) (lf 100065759912070)) (node (lf 127005875314855) (lf 14027432077) (lf 8657969217) (lf 127005875314855)) (node (lf 35737416622125) (lf 136354006204616) (lf 3162467) (lf 35737416622125))) (node (node (lf 13624500363) (lf 1515577) (lf 130307900334251) (lf 136351119769646)) (node (lf 3959660571) (lf 12953518240) (lf 136905641320629) (lf 3959660571)) (node (lf 12416589993) (lf 16174948553) (lf 3375385) (lf 12416589993)) (node (lf 97318524493969) (lf 8389369885) (lf 3539313) (lf 97318524493969))) (node (node (lf 936836693155217544) (lf 106115288719529) (lf 139104127639757) (lf 133057014022256)) (node (lf 8117288054694580748428) (lf 1646665) (lf 13872528070710125199416) (lf 8117288054694580748428)) (node (lf 102815948431499) (lf 7852499029) (lf 3359035) (lf 102815948431499)) (node (lf 8855301943827363070096) (lf 194620672491619) (lf 3359103) (lf 8855301943827363070096))) (node (node (lf 1220629) (lf 9150449853405299277976) (lf 13577380161132188794928) (lf 1220629)) (node (lf 88521156264080) (lf 1486246156249423882) (lf 14020102025498287898684) (lf 88521156264080)) (node (lf 15906218155) (lf 188022394503190) (lf 3359063) (lf 15906218155)) (node (lf 837769598330101906) (lf 127558852821190) (lf 133050571571216) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 7852171315) (lf 127008761233574) (lf 105563317338136)) (node (lf 954848893111279762) (lf 1414162721943142426) (lf 132506990739664) (lf 954848893111279762)) (node (lf 1417385) (lf 1679437) (lf 16980476124) (lf 1417385)) (node (lf 1433647) (lf 729161) (lf 3359067) (lf 1433647))) (node (node (lf 110511187435657) (lf 1396146674501828630) (lf 136904835670185) (lf 1572928)) (node (lf 119307280507029) (lf 35738222010417) (lf 133605831098546) (lf 119307280507029)) (node (lf 819750800968704134) (lf 1712331) (lf 3227907) (lf 819750800968704134)) (node (lf 62126769446959) (lf 190221686226970) (lf 3457383) (lf 62126769446959))) (node (node (lf 95118293082253) (lf 66524816023607) (lf 129758144315562) (lf 126456722931776)) (node (lf 85772310036618) (lf 1679561) (lf 139104933028021) (lf 85772310036618)) (node (lf 1400875) (lf 1080978823225868432) (lf 3309861) (lf 1400875)) (node (lf 106114751766673) (lf 138553297895580) (lf 3309941) (lf 106114751766673))) (node (node (lf 1812127763) (lf 136901614297241) (lf 132507057627309) (lf 1812127763)) (node (lf 1318945) (lf 15638012103) (lf 136905641107641) (lf 1318945)) (node (lf 129204361715851) (lf 14295916693) (lf 3440961) (lf 129204361715851)) (node (lf 63225878470707) (lf 16242229475) (lf 3506559) (lf 63225878470707)))) (node (node (node (lf 581639) (lf 7852236853) (lf 66527500754985) (lf 136349643374616)) (node (lf 3691192343) (lf 12550750362) (lf 132506722107568) (lf 3691192343)) (node (lf 1368103) (lf 7315628109) (lf 8658067569) (lf 1368103)) (node (lf 97318524510375) (lf 8120901657) (lf 3318163) (lf 97318524510375))) (node (node (lf 614411) (lf 101717107957911) (lf 1117024664621220008) (lf 1982578)) (node (lf 6789122479188201341064) (lf 11806492703664571351088) (lf 68727597867093) (lf 6789122479188201341064)) (node (lf 3288670247) (lf 7583965261) (lf 3449251) (lf 3288670247)) (node (lf 35737416572945) (lf 761933) (lf 3244397) (lf 35737416572945))) (node (node (lf 148435143573510) (lf 66524816023605) (lf 68727060930637) (lf 128658296356966)) (node (lf 1286173) (lf 1630279) (lf 1117027414004367540) (lf 1286173)) (node (lf 32438747488267) (lf 679955) (lf 3440943) (lf 32438747488267)) (node (lf 132504104607913) (lf 6241787937) (lf 3424633) (lf 132504104607913))) (node (node (lf 14161191059) (lf 106115288604825) (lf 1080994218401956012) (lf 14161191059)) (node (lf 2214797329) (lf 15638143177) (lf 136905573990584) (lf 2214797329)) (node (lf 1053944578930204810) (lf 16443482325) (lf 3547567) (lf 1053944578930204810)) (node (lf 102816485367955) (lf 1612345848116297798) (lf 1179664) (lf 102816485367955)))) (node (node (node (lf 13355786375) (lf 12416622741) (lf 136905372803303) (lf 105563585773596)) (node (lf 100615582834823) (lf 35738222026781) (lf 1666395641519816786) (lf 100615582834823)) (node (lf 96218610196615) (lf 13758980237) (lf 1056889) (lf 96218610196615)) (node (lf 11812593830) (lf 8120901657) (lf 3490145) (lf 11812593830))) (node (node (lf 13624254603) (lf 101167352135830) (lf 1630362445917470762) (lf 126455514972206)) (node (lf 7969822190145161576584) (lf 106115288670369) (lf 13724936103172250435636) (lf 7969822190145161576584)) (node (lf 12416524455) (lf 7583965201) (lf 3383707) (lf 12416524455)) (node (lf 97318524526737) (lf 8389369885) (lf 3457393) (lf 97318524526737))) (node (node (lf 114910844559501) (lf 106115288719541) (lf 139104396091627) (lf 131957099724906)) (node (lf 121506572230797) (lf 13490512007) (lf 66528306077753) (lf 121506572230797)) (node (lf 102816082665643) (lf 1744981) (lf 3473719) (lf 102816082665643)) (node (lf 8855234388183685070992) (lf 1585337443484827680) (lf 3375485) (lf 8855234388183685070992))) (node (node (lf 12013756563) (lf 7084382990303170461848) (lf 62129454063665) (lf 12013756563)) (node (lf 106113677893785) (lf 1663051) (lf 14020102025498824900700) (lf 106113677893785)) (node (lf 7315365933) (lf 5973368855) (lf 3162439) (lf 7315365933)) (node (lf 133603213631667) (lf 128108608643239) (lf 126453501706256) (lf 133603213631667)))) (node (node (node (lf 891803995751907463) (lf 31339772796967) (lf 136904835915945) (lf 138548935098396)) (node (lf 100065692762246) (lf 68723839311925) (lf 134706483716275) (lf 100065692762246)) (node (lf 100617059360903) (lf 15906611405) (lf 1056833) (lf 100617059360903)) (node (lf 62125695688749) (lf 119311240331416) (lf 3260771) (lf 62125695688749))) (node (node (lf 909820593553113227) (lf 35737953558581) (lf 130307900137643) (lf 131953610063926)) (node (lf 3959644179) (lf 12953452704) (lf 139104664576213) (lf 3959644179)) (node (lf 15637815465) (lf 14027399313) (lf 3490073) (lf 15637815465)) (node (lf 132503030849705) (lf 139103053717661) (lf 3391859) (lf 132503030849705))) (node (node (lf 936845489248239752) (lf 106115288719513) (lf 139104127639725) (lf 136355548954736)) (node (lf 990879889489084564) (lf 5436416071) (lf 13872528070710125068344) (lf 990879889489084564)) (node (lf 129205167038635) (lf 6241820693) (lf 3391803) (lf 129205167038635)) (node (lf 1466419) (lf 194621209362531) (lf 3383707) (lf 1466419))) (node (node (lf 86321931657363) (lf 1531963) (lf 13577380161131920359472) (lf 86321931657363)) (node (lf 105563922071704) (lf 15772262603) (lf 139104664527069) (lf 105563922071704)) (node (lf 11879686285) (lf 188021991850006) (lf 3408215) (lf 11879686285)) (node (lf 1089971177462849682) (lf 127558852821158) (lf 136349106503696) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18d60d481b30c69 0x18d42f881a70be9 0x18d617482cc8be3 0x15b2332c5df0ac9) (w 0x199e15a856d8a6a 0x159c334c5d10b9d 0x173c2e885b48cd7 0x19b61f183fc8b6b)) (q (w 0x16522a6c5df0a99 0x173e2e7866f8ba2 0x142a338c40b09b5 0x173229bc5370bba) (w 0x177c2ee46738bbe 0x19de28585910ceb 0x177c2ae467987ae 0x194419b85f68abb))) (q (q (w 0x19f619b85ee8cf7 0x163c2a3467f8c5a 0x1a0616281050ae6 0x17322d3c5310b4d) (w 0x1a0e28586758cea 0x19cc2a946858ce2 0x1a1e09d842e8ce7 0x11fc2ee85df0b65)) (q (w 0xcfc16646898a16 0x5940cc468b8676 0x25c08f82388d1b 0x1a4605d828e8d1f) (w 0x186a349c1a70569 0x179c285461b8766 0x142c29a85e88d2b 0x18840b286248d2f)))) (q (q (q (w 0x1a6e04682368d33 0x10b234ec1fb0011 0xaba1fcc2e707f2 0x864269469f8532) (w 0x68c209847a8d43 0x1a8e0dc81948347 0x8440fe46a582b6 0x1aa60be85028d4f)) (q (w 0x121a355c55d0ac9 0x115c22146ad88ae 0x1ac6134810c8d5f 0x164e2ec85db0b25) (w 0x165a359c263015d 0x1ade2b586b58b32 0x147c31346b987aa 0x14be29785548d77))) (q (q (w 0x157a2aac5df0b0d 0x314004455f8bb6 0x15542eb45878186 0x178e2f1850a8d7b) (w 0x1ac234bc6970ab5 0x1c06446b184de 0x177c2a940c98196 0x14ce29985588197)) (q (w 0x15f22a9c5d10b01 0x177e2e6857d8bbe 0xafa2a8c5350aa1 0x48411d46bf836a) (w 0x1b0e1c486308d83 0x1762362c57d0b21 0x4ec08646c78bb6 0x1b2e13382368d93))))) (q (q (q (q (w 0xb12366c1b50219 0x14b42a445718ae2 0x58c0cc452d820a 0x1b3e25c84ee8a93) (w 0x1b4615d81790515 0x13bc27884bd0d91 0xa3401c828a8d93 0x1b5635b82b28da7)) (q (w 0xaea36bc1650325 0xf8c22246d98386 0x1b7609081968db7 0x15fc2c4c5db0b11) (w 0x13aa36fc3a50aff 0x145c31846e18972 0x147c28b864a8dc7 0x1b9e0e482be8dcb))) (q (q (w 0x187a374c1210331 0x1772375c299052e 0x177628582b30cca 0xd3431746658546) (w 0x1bbe1ed862a8ddb 0x84c04546f18c5e 0x1224175842c8de7 0x6ec0cb46f5891a)) (q (w 0x16642f346f7822a 0x146c28b865e8bcf 0x1bee0f4828a8df3 0x1bf604a81f5046d) (w 0x1bfe17482ef091d 0x18f2380c5310b6d 0x106417a47038712 0xb2c1a34705867a)))) (q (q (q (w 0x54414247078592 0x42c13d4709853a 0x69415a470b820e 0x17062e885c08e1b) (w 0x1224387c31b08e1 0x15742e64711891e 0x1c56108828c8e27 0xa0a38bc1570329)) (q (w 0x1482355c2b10d56 0x41400085430ba6 0x52e0a581530e33 0x18c20a9c39709bd) (w 0x176c2df471b8956 0xdb61b6808a8b7f 0xaca38ec2f10051 0x1c6c319471f8aca))) (q (q (w 0x148c29080008e37 0x148e25484f88a43 0x19ce114867309c1 0xaea390c17902dd) (w 0xcf41664723839e 0x14d629a85608e4b 0x175a0a9c24b02a5 0x91c15a455d8aba)) (q (w 0x1c9e22b84448ac3 0xf12298c5310ad1 0x5940ca472986de 0x14c629885b68e57) (w 0x11fa396c4a90a09 0x115c280472f866e 0x1cce12386268e63 0x1cb239ac2150a09)))))) (q (q (q (q (q (w 0x16e42d647378756 0x1ce609a81948b5b 0x16aa39dc1e70505 0x12a428145ab8bb6) (w 0x1cfe12e82ba8e7b 0xa023a0c44b0a0d 0x106424347438a6a 0x1d1e1b785068e8b)) (q (w 0x15ea3a4c4a909bd 0x1024270457b8ba6 0x1314282474b891e 0x18e40d285fa8e9b) (w 0x1d460c381a70e9f 0x13f23a7c5f10e9d 0x113423e4753889a 0x16962e885a48eab))) (q (q (w 0xb322e8c29d0c2d 0x42c0ee461786d2 0x123409f842c8eaf 0x41c13e4759890e) (w 0x13c410c84d084fb 0x41c0ec475b89d6 0x50421541d983b6 0x6620edc4eb09de)) (q (w 0x4f413d475d82ce 0x8ea3afc2bf057a 0xdac280476183ee 0x144428f864c8a03) (w 0x1b5636a83d28ec7 0xf1e1e382cb0791 0x16ea1e4c33707ad 0xdbc25047658b32)))) (q (q (q (w 0x13ac0a084ee8ecf 0xc64190805e8ed3 0x1dae0fb84a68643 0x137a3b6c1eb046d) (w 0x12ac33ac50b0cea 0x1dc633b83d28edf 0xe8c3b9c5890bc1 0x1dd628883b10a16)) (q (w 0x1dde28982a30561 0xaf23bcc417091d 0x1794285477b81ee 0x123a2dcc5b90bcb) (w 0x13840cd877d8812 0xa2a3bfc255056a 0xec41d34781842a 0x1ce639c81988f07))) (q (q (w 0x11222cbc7650b2d 0x1a5c11347658606 0x14ce29985828d2f 0x16062c0866f07a5) (w 0xfa337c3b30ee1 0x106c1ff403f8082 0xeac3b84785823a 0x17862f0850a8f0f)) (q (w 0x160a2ecc5d90bb6 0x13da2f3c50b0bce 0x98c11c47898bb2 0xec43b8478b8236) (w 0x15d62ba82c48f1b 0x160a3c7c48109d5 0x5a434e45838b32 0x1e4e29a85e88f23))))) (q (q (q (q (w 0x1dda143c50b050e 0x156a3bbc59b0ada 0x3c43b8455b8ade 0x1e5613384ee8adf) (w 0x8e23cbc29d0505 0x13c23ccc01d0036 0x16e42db479b84ca 0xcaa23cc4790b6f)) (q (w 0x6409442db85b6 0x13822dcc235046e 0x179c1bc46838d06 0xffc09b84f08bcf) (w 0x7b4251479d883e 0xb64203479f897a 0xff434384068f43 0x1e8e20b84ea8d0f))) (q (q (w 0x10aa3d2c2730ef5 0x1ea627887a78276 0xcaa3d5c4a909f5 0x12e428147ad859e) (w 0xb162b982c48f5f 0x1284253821509a5 0x1ec61a1848c8ae7 0x142a2c6c5990b19)) (q (w 0x1ddc1e947938f26 0x1e4e3c982828eef 0xf523d9c23d0579 0x1dcc1d247b58cee) (w 0xbfc16647738a16 0x1ee620b84868f6f 0x1eee11b80190469 0x1d3a036c06d0de5)))) (q (q (q (w 0x145433846f3854a 0x1c1616a87048ce3 0x1e2a0a9c51702a5 0x14540d1474f812e) (w 0xf2628d83c88347 0x199236ac51f0da9 0x14a400046658a26 0x14ae29580008a53)) (q (w 0x2292c5250001 0x150c08240018a4e 0x150e2a281048a4f 0x142a082c5470209) (w 0x176c2a0450b8bd2 0x14fe2cc853e8a83 0x15da2a2c5d30b39 0x174c2a545478ba6))) (q (q (w 0x14962ea85248a97 0x150a000c5cb0001 0x16c42cf45438b96 0x14a62c785288aef) (w 0x14aa162c58f0589 0x4ec1fc452b8ac6 0x158e289869e87f3 0x7f22c7c5110f19)) (q (w 0x2f43cb4599824a 0xd4c03d84a28b3b 0x103420786808b3f 0x16c601c816c881f) (w 0x11f22e5c5370ac9 0x177c1bd45b78b6e 0x73c08645d389be 0xd8c3b345d58392))))))) (q (q (q (q (q (q (w 0x128c1b284a68bb7 0x17a6150852c8bbf 0x2f427e86bd074d 0x1e8a34fc29d076e) (w 0x104434046bd8976 0x1e2e03a83528ecf 0xad23c6c1250471 0x19ac27047978b96)) (q (w 0x66c204866b856a 0x1a023dec48d090e 0x66c030414d829a 0x1f0622685b68f7f) (w 0x13ea3e1c1f70519 0x176427d47c58d8e 0x174e04785d28f8f 0x1f2613582710219))) (q (q (w 0x126a3e5c5cb0561 0xd343b947cd83be 0x11240be84728f9f 0x1f4e047837a8fa3) (w 0x125a2e9c24b0ba5 0x1cb426f47d58952 0x1a023ebc57d0b9a 0x13ba228c451089e)) (q (w 0x13ec11e87d98952 0x1f7614c85dc8fb7 0x14c615a853108fd 0x1dea3efc26109e1) (w 0x118c28347e184be 0x1f9607686d48fc7 0xb323f3c3ab0a0d 0x141c3f4c3bf0782)))) (q (q (q (w 0x14061b485008fd7 0x1fb61ff8135091d 0x114a3f7c0f10561 0x85414644538b5e) (w 0x1fce0e982be8fe3 0x1fd624682eb0911 0x12d23fbc3e30885 0x1fe626d84e10416)) (q (w 0xb023fdc4c10945 0x14b42d447fd83a6 0x13ec2c983d28b53 0x200635b83d28fff) (w 0xb9c1ff48038562 0xa5c3f242e7880e 0xba417786ac8fcb 0x201e062828e900b))) (q (q (w 0x57c147480982d2 0x20360fb82349017 0x13b2396c72d0ce9 0x98415d480f8952) (w 0xff400e81269023 0xe04277481387fe 0x1dc440bc23d102b 0x116422148198562)) (q (w 0x207621082cc9037 0xb3240fc41d07f9 0x13b2410c39b0732 0x9cc1604823842a) (w 0x209e1c08770904b 0x18d61b483190c69 0x20a616484210eb5 0x141a415c4d109dd))))) (q (q (q (q (w 0x9d4086482d88be 0x20c614c82b0905f 0x13b2419c2990565 0x141241ac4c704b6) (w 0x1dc0ff4837898e 0x20ee1458839851e 0x20f62f185c1092d 0x13c241fc02b00bd)) (q (w 0x115c2118489027a 0x210e01280b69083 0x1342422c4c70219 0x1f9a423c42b0212) (w 0xa6436a47e78896 0x212e2e085e29093 0x21360fb815f0515 0x1e32427c3ab0a09))) (q (q (w 0x7c4252478d812e 0x77c1124851897a 0x2156023805a90a7 0x128242bc4650a05) (w 0x7dc2dc459f8b3e 0x216e09f842a90b3 0x5aa42ec4590599 0x4bc340485f82fa)) (q (w 0x218626484ee825f 0x218e16484c503b5 0xbf62b8857b05f9 0x125c24e8207096d) (w 0x15ee26282cc840f 0x1232432c45f0a05 0x1f4a433c45b0396 0x1d3416647d38716)))) (q (q (q (w 0x21ae1c5877090d3 0x11f2018c03105f9 0x4416942fd8b2e 0x206a008c37b06f2) (w 0x173c1e942d385fe 0x206e16483c48b9f 0x14b2436c0fb0579 0xb320d6c1ad0362)) (q (w 0x98415e41b186a2 0xb142e384b290df 0x21ce189861690e3 0x21c243ac32d07a1) (w 0x12821adc20f06b6 0xd6c27b48778976 0xce4392435b89fa 0x201428082cc8673))) (q (q (w 0x199c2cd450188ae 0x1c9609e848e8ccf 0x201616382cb0739 0x171a43cc1fb0521) (w 0xb64202487b858a 0xc0c0b5487d824a 0x1a1a43fc443088a 0x170a440c3fd05de)) (q (w 0x12a424d45c38b06 0x115c2834883909e 0x221e232810c910b 0x222620f827509e1) (w 0x11ba40fc2d5103d 0x11dc15a488b8596 0x19a42b283d709c2 0x1a542f185370d6a)))))) (q (q (q (q (q (w 0x223610784dc88ef 0xcdc1e4859708fd 0x224625c8504911f 0xde2449c34d06f5) (w 0x1a741464895869a 0x22660ef8234912f 0x141244dc4c709dd 0x131c281489d89c6)) (q (w 0x228631a84ea913f 0x1f22451c4c10a09 0x60428148a588ca 0x22a61b584d0914f) (w 0xbf41e448ab89da 0x3ac3ff42fd866e 0xc5c02547ff877a 0x22be05e83a4915b))) (q (q (w 0x22c6380840908fd 0x2122343c3e30d0d 0x59c22348498762 0x1dde1de87769167) (w 0x22d615183bd0da9 0x22148c1650521 0xe5c2c748b78072 0xec435c88329173)) (q (w 0x172e2e585628d73 0x200a45dc1470329 0x13ea401c39704aa 0x22f614f82b10416) (w 0x1c7a3f2c3b30fc9 0x128238fc537052e 0x65245fc36b06c2 0x59414748c1838a)))) (q (q (q (w 0x23161f188be9187 0x662463c36106a5 0x1b7a464c7390256 0x66236fc895069a) (w 0x65a390c1970e42 0x4641ff48cb838a 0x233e0f8828a919b 0xb023fcc87b0ff1)) (q (w 0xaf243dc1cd04de 0x71c15f48d184d2 0x23560fd828c91a7 0x19aa46bc0c301bd) (w 0x392335c1a70816 0x1f4246cc0e100d6 0x128a3e8c7f707c6 0x64a46dc1f1097a))) (q (q (w 0x1dc14548dd8232 0x43c0cc48df851e 0x3ae075861291c3 0xa74384855d0ea5) (w 0x1c26253862e8abb 0x1d6e3ad884703b5 0x11f2423c44b08f9 0x43c33947418e82)) (q (w 0x238e1fe84070812 0x1bd2472c17d0329 0x22473c1070372 0x48411c48e980e6) (w 0x101c09d812691d7 0xc7c239412787fa 0x112442f844291db 0x23be177840490bf))))) (q (q (q (q (w 0x1414281831f0789 0x23ce0f3849a91e3 0x6322a5c54b0a4d 0x79c11248f58aa2) (w 0x23e610a850291ef 0x89247dc1c90575 0x226247ec5650196 0x14d40c68281021e)) (q (w 0x43c0c648998aa2 0x1df6196877c91ff 0xa6c140490189b6 0xb5447741e183c2) (w 0xa6e23485068503 0x23be0a883db086d 0x126242ec6ff10b9 0x1084243490387b6))) (q (q (w 0x241e25c859e920b 0x21940864909917e 0x242427787690422 0x1122432c4b90946) (w 0x167a484c445062a 0x4f4276490b917e 0x243e22d8444921b 0x18ca488c47b0c59)) (q (w 0xbdc1a488650eea 0x844086815f0892 0x1ec27786a70ed2 0x244e250890b0946) (w 0x1d0e14c87430a15 0x662366c1bb0d99 0xdbc2674915823e 0x43248bc5070a06)))) (q (q (q (w 0x177c350491982ae 0x173c26f46a18946 0x246e16c801e8b9f 0xffa48ec3e3080d) (w 0x1e4252491f87c6 0x4f409b81929243 0x24961b183529247 0x1c823a3c747099d)) (q (w 0x239a493c19902b6 0x117c222492988ca 0x65a496c15b1257 0x844145492f826e) (w 0x13363a384cc9263 0x187e1d883b30c3d 0x18523a3c2110475 0x115c24449338766))) (q (q (w 0x14b42d183de926b 0x168e2e0849a87bf 0x1322c0c5811125 0x24de02d8063063a) (w 0x2ba49cc179051d 0x11ba1b6c0b706da 0x140c0b2893b863e 0x864498893d8a0a)) (q (w 0x250608b8196927f 0x5942244943821a 0x251e00c868c928b 0x23524a4c2710581) (w 0x113431549219242 0x140c49d85049297 0xaf24a6c2191277 0xef4309493f927e)))))))) (q (q (q (q (q (q (q (w 0x25460918196929f 0x55c0b189430011 0x23f41574943832a 0x254e00c819691fb) (w 0x25560df81b90219 0xdbc3f483190789 0x25660c0871692af 0x1e9a4adc15b121d)) (q (w 0x1e9e27684ef05de 0x13441b582c90f51 0x63c11a47a98f4e 0x1e0401c828c92bb) (w 0x102c23d495f842a 0x4324b1c1a712c3 0xf9a4b2c1cb03a2 0x9c0584967893e))) (q (q (w 0x140c4ab850692d3 0x25ae20b848892af 0x25b6232833d12ad 0x10d40ba8309025d) (w 0xad415883d507e2 0x15b42c885a70b5a 0x142c29b85e5072a 0x180c076851f0ee2)) (q (w 0x8f4135826d0c4e 0x80c46d84ef0de2 0xf9427584090c56 0xd5c1b487a30c52) (w 0x184c06783ab078a 0x131c24784210fd2 0x115c2258837063e 0x120445040cf913e)))) (q (q (q (w 0xe5628f856e825f 0x147c078866707a5 0x8f413586030c4e 0x13ac27683811042) (w 0x66c24183ab098e 0x227c18f812f019e 0x1ed2067c4c7106e 0x147c078812f865a)) (q (w 0x4f431386030922 0x13c427f827104ea 0x10d61d584230ed2 0x18d4248c4230e49) (w 0x13b427f84868adf 0x108c21a86350ade 0x15be13882ba886b 0xd7c106830b0d01))) (q (q (w 0x2841eb83d302ea 0x14f42c882b1056a 0x23c07885370aca 0xb3430182dd048a) (w 0x147c1c084631042 0xb32050c5070c46 0x212c24c420d8dfe 0x18a40ef82458de2)) (q (w 0x83409a83ff046a 0x108c22b846307d2 0x139c25485070c5e 0x12e426280a10a3e) (w 0x28609684350a0a 0x139c05087230c4d 0x123a050c4350a0a 0x13c4262813d0672))))) (q (q (q (q (w 0x43421180a10ed2 0x912067c0cf0143 0xffc311862903ce 0x13c41f4813704ca) (w 0x18bc25484231082 0x83606786250972 0x189c122c1cf0add 0x8363b4820d0a3e)) (q (w 0xf4a16ec4c709d5 0xac42b586b50716 0xeac3f48613052e 0x180c28f80f10a0a) (w 0x8f4135826d0c4e 0xb742778421098e 0x1894106810d098e 0x118c28140cf819e))) (q (q (w 0x138c44e8369059a 0xe52106c0cf0842 0x9ac31383ab0702 0x131c276826d0c06) (w 0xb7421a810c85bb 0x282067c20d019e 0x31a050c0cf106e 0xa2c14680391242)) (q (w 0x8363788628819f 0x11e216ec3450599 0x18b4315850f089a 0x504177842e86bf) (w 0x54421b443589d2 0xbbc172866c88f3 0x7f4003885e89d3 0x43429ec11d0232)))) (q (q (q (w 0x128425384bd0f22 0xd242f3466787c6 0xf8c48483810cce 0x1174319850f08c2) (w 0x231416682ff0fee 0x242c27183ff0c5a 0xf8c46282cd05a6 0x138e16a82d9059e)) (q (w 0xf8c25e879d0219 0xf8c165859e8bcf 0x217c43287d090bf 0x1e8c03d80090606) (w 0xf8c27185e70946 0xbfc0d844e385b2 0x5f40b087f70012 0x6c616a82d909c6))) (q (q (w 0xc0c16683510011 0xf8c0d884491212 0xffa0d8c2d505b2 0x199c08684e3883e) (w 0x242417f87f708c2 0x128425d84bd059a 0xb5416c83e30362 0xe141c680308363)) (q (w 0x15541bc83a3074a 0xedc27b85d70afa 0xd2403c80e30c26 0xd4c037859f0952) (w 0xc8c22e86330ae6 0x1fdc28a844b063e 0xc1c16982ff0c5a 0x18c41f184310596)))))) (q (q (q (q (q (w 0x184c07380dc8063 0x14d42c8859d07a6 0xe241bc85850afa 0xc1e319850d0762) (w 0x2f41bcc0e30c25 0x115c3168515050e 0xe401a8625060e 0x1fdc22481470f22)) (q (w 0xd9c1a880090606 0x177c0ef85db0692 0x14f41ff430787c6 0x5f43c8810d0836) (w 0xf8c3fb84490fa2 0x167438984da86a3 0x38c40986130812 0x77c0b5810702f6))) (q (q (w 0x122a1c2c6250a1a 0x256c4aa810d0836 0x1fb21c2c43f070a 0xe14487810d0836) (w 0xde21c2c3030712 0x112c239869f0306 0x10bc40943798c66 0x65a1c6c10702b6)) (q (w 0x5ac08c83ff027e 0xde436d838d021a 0x7e403b8625070a 0xc9418180090d3a) (w 0x18cc286835105ee 0x12a42618373097e 0x176c2ef83070942 0x6c43188031059a)))) (q (q (q (w 0xb3c1f182d905aa 0x6c61c785d28063 0xb32183c3e310c9 0x1f42192c4590832) (w 0x1304192842f058e 0x128c2ef84bd06a3 0x1fdc093810d03da 0xc01e816702c2)) (q (w 0x19b41f184070276 0x48c00441618062 0x1284251816b00f6 0x5aa1c2c4bd11b6) (w 0x1ec0f880090246 0xd420b5c4a10946 0x4341c2816b0986 0x101c09d817d087e))) (q (q (w 0x584018866d07c6 0xe361d883a286a3 0x162c334838909b5 0x18cc1a4850d071a) (w 0x12a426184c10ae6 0x42c1c2816b0c62 0x19b420483e3080e 0x1fdc17b81610062)) (q (w 0x1664004416b86a2 0x1eda1c6c07b070b 0x128c2ef84d3083a 0xd443fb8161071a) (w 0x5ac08684f302be 0x19b41f184070276 0x7e4093438d8062 0xe162038385000a))))) (q (q (q (q (w 0x1cba1dbc96d0919 0x6a40c6854d0b66 0xbac179805f0bde 0xedc316842f0a2a) (w 0xe3431984b90c62 0x18841c284a3094e 0x5e40bd815b02be 0x5841a8816b021a)) (q (w 0x4ec0878409028e 0xc433683e3080e 0xe4c2e484b482c3 0x138426e819f0a5a) (w 0x1c042e6847b0346 0x92c11285570196 0x49c00c80b50c06 0x1454203810f030e))) (q (q (w 0xc0c004416b8c46 0x84c0b586210246 0x128c0ef81ed0422 0x43417982030982) (w 0x18c4316842f1102 0x13cc183845708be 0x101c09d84090926 0x112c22480310cda)) (q (w 0x5ae1f18161088a 0x42c090895903f9 0xc41818384833f 0xd461f181610892) (w 0x55412082490a95 0x156c0c68225005a 0x6a423d85bd0aa2 0x7dc311805f0bde)))) (q (q (q (w 0x67c310835104fe 0xbcc26984a303be 0x18c421782c905d6 0x4ec08784090862) (w 0x112c018866d080e 0x42c319862d0a1e 0x11cc0c1818102e2 0x584222816b1212)) (q (w 0x12ec489415587c6 0xc4336841d059a 0x6a61f181611212 0x18941c2803b06f1) (w 0x67c1b381a903ee 0x12ec2ed85df0942 0x42c0aa841d059a 0x19b431684730a1e))) (q (q (w 0x24242228031080e 0xf8c0b0844905ee 0x238a0aac16b0c66 0x180c1c4824b011e) (w 0x49c00c8015016a 0x38a093c623080e 0x48c00480370076 0x189434f8613024e)) (q (w 0x7b40f882110426 0x176c46285df0a1a 0x243c1928631021a 0x5ac3198155082e) (w 0xc433684070276 0x1114225844905ee 0x177a093c3e302c2 0x243c192810d03e6))))))) (q (q (q (q (q (q (w 0xc433684070276 0x49c1f18161088a 0xb2425d868682ab 0x15cc20e82cc82d7) (w 0x1284086845f02d6 0x101c09d807b03e6 0x242422280310cda 0x55409383e302c2)) (q (w 0x43422f84d2824f 0x42c260847282d7 0x177c166841d02d6 0x24240aa81270946) (w 0x101c09d8161088a 0xc61f180310cda 0x18c2093c03b0199 0x5561c0838909e2))) (q (q (w 0x58628885170cc5 0x6520b5c2610469 0xbac217419f836a 0xe241c5860e8353) (w 0x6ec12e82c083e7 0x6e447284888483 0xc9610a82348493 0x8021a8c1b50575)) (q (w 0xde611c823500e6 0x6521c2c15b0329 0xc8c025438d82ce 0x122e0e4810c8727) (w 0x2172261c0310c5d 0x13c438884ed06d6 0x224c2e1849c8a7b 0x4ec0cb454b869a)))) (q (q (q (w 0x108c388454d827e 0x14740d985b68ae7 0xe0427881f28afb 0x162e07985ee8b0b) (w 0x178433a82a90f89 0x1d022ccc3b10b1e 0x1324166459d8756 0x16de04180b88993)) (q (w 0x1f40ef84a90439 0x1b1c068828309f6 0x1f614e85410abe 0x16da068c4cb0599) (w 0x2e2141c82104da 0x13ee21682ef05e6 0x150616382cb073d 0x189a2dec0371159))) (q (q (w 0x3dc46845c38b16 0x179e07d887a8ba7 0x1d52333c5131065 0xcf4482466d8a1e) (w 0x1a7e28787528d0f 0x1fba389c51512c5 0x143c2ae47418a3e 0x1d4e085893e8abb)) (q (w 0x15ca3aac0ed1169 0x14543424573820e 0x1436286876e8d0b 0xbf23b7c5171005) (w 0x144c45e42fd8a36 0x1f1628887fe8f23 0x1f5a3dec5190f79 0x14643bf47d18a32))))) (q (q (q (q (w 0x26c002809c8eff 0x2760fd89208137 0x1dba0fdc51f0d71 0x144c3ee46b981e2) (w 0x1d0e28987428edf 0x11ba335c51d0cd5 0x1c2c15d47d782fa 0x1f7601d83048e17)) (q (w 0x134e2ef84d30945 0xfc20bbc1770d01 0x95c15d468187b6 0xf40be816e8fdb) (w 0x95c08647ef887e 0x11c23ffc25d0fef 0x4540864471858e 0x80400281289007))) (q (q (w 0x10b6238842c9067 0x129a238c1210f4d 0x11c411c485d80f2 0xffc173842e88e3) (w 0x217e023806085cf 0x13b220ac5a90829 0x85411b45a9882e 0x39c15e487b89da)) (q (w 0x22760f682349103 0x11ce222890908e5 0x1a8a450c1bb0219 0x11941db48ad82ae) (w 0x22d603880c6876f 0x3f245ec2f30055 0xc8c02648e38682 0x24260e48810920b)))) (q (q (q (w 0xa32485c0710519 0x42c37d89218b62 0x1cfe0e7873e927f 0x215a350c1f70d41) (w 0xa2a266c465099a 0x7a4086496382fa 0x1984255865c92df 0xa3c01d80c692e3)) (q (w 0x102c26e403b91be 0x25d609183e692e7 0x25ba347c68f0011 0xa2a4bbc1c7039a) (w 0x6411b497983ee 0x8da4bdc1f7101a 0x25f600c811b12de 0x15d22cbc5970cd9))) (q (q (w 0x254c004497f835a 0x260e08f81969303 0x24ec48b888b099d 0x13ba445c219099f) (w 0x12624c2c4c506d2 0xba4278420d841a 0xb5c195449985d6 0x7dc0f484d0930f)) (q (w 0x11cc0c0844489a3 0x262e08a81969313 0x8d2216c42d0e21 0x4744b7498d8242) (w 0x1f7a4c7c2370472 0x264621188ab9156 0x18aa4c9c3890ee1 0x13c24cac62f0062)))))) (q (q (q (q (q (w 0x19ca4cbc4ed1152 0x19ce125838f011e 0x266612d82650219 0x266e13181150471) (w 0x4324cec15711bd 0x120c276499f84ba 0x268e0f582349343 0x211415d89a10a05)) (q (w 0x1c8e15d81c90e46 0x13b2407c409101d 0x229439149a18972 0x26963e48722914b) (w 0x1c8c28184e50911 0x229645289a50392 0x184a4d2c5170cf1 0x23fc11a49a7817a))) (q (q (w 0xa1c28581df0aa2 0x23d647a850a91ff 0x17924d4c341091d 0x59439c49ab8a1e) (w 0x1fee0f887fa935b 0x24aa4d7c11f0d19 0x794115492b82be 0x26240ca406780ce)) (q (w 0x4c410581049363 0x257c48580088263 0x86411a82370032 0xd34479420b842a) (w 0x26ce254881491e7 0x17c63a885f10c91 0x11e22e5c5130b95 0x91c3cb4751889a)))) (q (q (q (w 0x26de0e082be936b 0x64e145822d0325 0x9f24dcc1f70949 0x604030427d8216) (w 0x9543a049bb8306 0x17a614f85e88e83 0x26f60db81bd0219 0xee61dd83b90ae9)) (q (w 0xde24dfc0970471 0x12c41ef49c18926 0x48c3d043df8956 0x270e20885748957) (w 0x11524e2c1ef0519 0x11fc23d832f02e6 0x1056150841482e7 0x11ea4e3c0c30011))) (q (q (w 0x138a4e4c4dd09ea 0x114a271c3e30232 0xbfc22344538a86 0x27360cd81949397) (w 0x273e25385df06a5 0x65a4e8c0f7057d 0x174c36649d38232 0x6439049d193a2)) (q (w 0x208435e82cc93ab 0x275e3bc8343068a 0x24d24ecc2110db1 0x1fd43f449db8836) (w 0x25fa3fac4650a0e 0xecc45749dd865e 0x278641084f093bf 0x1c624f1c2190a09))))) (q (q (q (q (w 0xcdc3da47198826 0x279e1d987b493cb 0x148a4f4c1a70edd 0x148e36d89130896) (w 0x1b6e285856d1031 0x156c0f280670f25 0x10244d440678a16 0x172c10f818c83cb)) (q (w 0x1d0c289850b0aa2 0x1bfc18f82cc843f 0xf8c29146ff891a 0x20660e989a88a47) (w 0xaf24f5c44d08f5 0x15543c149ed84d6 0x15dc2e284b493df 0x137427083e10722))) (q (q (w 0x7f21c8c51707e2 0xfd419541fd80f6 0x22341c843e185fe 0x155c06585a70b9a) (w 0x115c24640cb844a 0x12d61b486fe8723 0x137615f826f0915 0x111a2abc4230219)) (q (w 0x20722bbc1790302 0x119e246848f08ce 0x119c16ec34305b9 0x147c3d586da8687) (w 0x147c233c5370bae 0x1e9c10a87a88b8b 0x1bfe10c85028db7 0x129411b83630f15)))) (q (q (q (w 0x12723c5c1ed0982 0x25400447ab87b6 0x223622f87ae903b 0x1b3c4d082ef10b5) (w 0x224417787e890b7 0x13ba4f8c6cf1342 0x20d4263842b05de 0x42c263893a906b)) (q (w 0x1d161a2874493e7 0x26a24fac10f07e5 0x69c2ee49f78836 0x27ee3a287ea93f3) (w 0x99c20e839b09e1 0x27fe08a837893fb 0x1222500c2590b6d 0x163c326453d8a7a))) (q (q (w 0x28161d886329407 0x18ca503c3b10cc5 0x55c3884a098b1e 0x1024316828f0e56) (w 0x91c15a84e10366 0xe4e1c980e29417 0x8fc12181ab0209 0x15820d5c2b10566)) (q (w 0xec440082b3834a 0xd3424d45618c4e 0x28360b188069003 0x39c504c6c31411) (w 0x2846252862e941f 0x38a0c9c1570325 0x1c5a509c28f02f6 0x5f41474a15836e))))))))) (q (q (q (q (q (q (q (q (w 0x90c0d782b4942f 0xb142f481aa835f 0xe0c19881af0aea 0x163c3da8565070e) (w 0x39c0d5c3b10a6e 0x3d40d7c5ef0ec6 0x5ec08643318c46 0x18ca50cc28f01c6)) (q (w 0x284c4b743318662 0x2a405582390276 0x2ae13384ef09da 0x38a509c74f1431) (w 0x18ba50cc28f006a 0x25ec1d88a1b8f9e 0x1bf405d80c50012 0x284c50c8008943b))) (q (q (w 0x7a405584d1010a 0x287414682670dfa 0x283c19882670ec6 0x118422340ab8c66) (w 0x11860db81948663 0x1f12509c2a308cd 0x13b427884a90702 0x39c50986128f8b)) (q (w 0x2ac5078a138ec6 0x2ae31980ab129e 0x13ba50cc1cb0685 0x2ac3134a1f904e) (w 0xdec4d9849a8157 0x178c11e85830b82 0xd344d9c6970d2a 0x111c19b835e9443)))) (q (q (q (w 0x5e40c0862d0076 0x4fc10a810d0baa 0xe040aa84ef0812 0x17bc28887710576) (w 0x39c1398633129e 0x264a1afc0fb01ee 0x5843198631129e 0x3dc073835f1447)) (q (w 0x2d4179802886bf 0x14038806b027e 0x163c063838102aa 0xa3414582bb0072) (w 0x3dc07382730c66 0x39c511835f01f6 0x24e415d435f81ee 0x257e4af810c944b))) (q (q (w 0x2aa4f2c9e50c59 0xe2432f40ab86be 0x289e1ea83d3066e 0x18ca514c6d30011) (w 0x284a0d7c627035e 0x2ac1d581af01ea 0x6be31186270c66 0x15840cd8a0b0c41)) (q (w 0x3d406982b50bde 0x1654309856d0cd2 0x91c1e987770b36 0x188c0d786310712) (w 0xeac07386330c4e 0xa320d7c7630156 0x1dde1e3856181a6 0x287a505c36f09a1))))) (q (q (q (q (w 0x1d8c1d580e704ce 0x283c05581af1416 0xf1a0d7c0ab0eee 0x2ae05581af01ee) (w 0x6be29b85650e19 0x13b41b482ef073d 0xec43e343c789de 0x108c0e8848e8ec7)) (q (w 0x23c30147778682 0x212e425849a8f8f 0x168a487c15f121d 0x262a1bbc5e306ee) (w 0x22440ff45a3837a 0x282e06180d3106e 0x20062df88010bf9 0x284e263826d09dd))) (q (q (w 0x166c2b686930c59 0x60402f832d07aa 0x8f4056810d10ae 0x1ebc01987690756) (w 0x31c25c88910d9e 0x1dc50581ff0202 0x2b60558a1301ce 0x5b4071845d0095)) (q (w 0x7fc0be800700fe 0x18ba071c8910a0e 0x287e35484b91442 0x288613a842702a9) (w 0x4340bc83b713c9 0xeac2f787e91442 0x39c07a828f01c6 0x2d24f2c3811426)))) (q (q (q (w 0x13140ff806d00e6 0x9413a87690d9e 0xddc31741ff9426 0x12a425c8623143e) (w 0x77c147810d0d52 0x279650589e486ef 0x7fc1bb80ad0c4d 0x284c31089e50202)) (q (w 0x23c20ffc3810156 0x1b7c31783778972 0xcac16786130766 0xec1cc88210676) (w 0xa2450580ad0202 0x38a056c0ab0176 0x1fa441b46df8fd2 0x141a36fc39b0dbe))) (q (q (w 0x109c086817d0f0e 0x15b4386823d09e2 0xeac3f483d30b36 0xa3c3108a1301c6) (w 0x3d414785ef0dbe 0x19bc30940e381ce 0x39c05680e30dbf 0x189c0ff80ab0c42)) (q (w 0x13c421382cc815b 0x43422e882104ea 0x14140be84c502da 0xa2c36988370a0e) (w 0x9d405a40e38ac2 0x1edc22141ff804a 0x1aa425c8a1a8f0f 0x1c403581ff021a)))))) (q (q (q (q (q (w 0xa2c36980bb018e 0x184c1d98a13051a 0x38c08086df0702 0x2b607380ab015a) (w 0x38e23286870fd5 0x18bc0ffc34d1095 0x12a40fb81df0dbf 0x2b4133838109de)) (q (w 0x178419b88008f6f 0x12a436f48018cf2 0x200431648f189de 0x141c28284630952) (w 0x23c41cd88210fd2 0x39c0ef81f70f6e 0x3d405580ad04ce 0x20063dd8a288f6f))) (q (q (w 0x2b413386fd0f6e 0x72c232848c8f6f 0x5a43b249e58682 0xecc41388f08ecb) (w 0x39c0ef81f70c26 0x20043db80ad04ce 0x1aec05682670dfa 0x137c39b83d2815b)) (q (w 0x159c2b586690d6a 0xe2412382b30acf 0x189c31186310bde 0x1b9405580e701ea) (w 0x18b2159c621015a 0x1a4c270819b03ca 0x16542b68669056a 0x91c1d983d30b36)))) (q (q (q (w 0x188c31886130712 0x39c15981010c4e 0xace05686e50c42 0x178c3b885c11105) (w 0x18c43178389069a 0xb3c44a456b81ce 0x184c1c4866e8b2b 0xacc0fb856a8cdf)) (q (w 0x2ac05686e503be 0x17f417e865c8ad7 0x98c12c810c8f6f 0x8f434d8892904f) (w 0x1edc34a86750b06 0x273c22586310712 0x5b422b843d0be2 0x141c25480c302fa))) (q (q (w 0x1414146828b0da6 0x188407380f50ac2 0x82e10585028d37 0x18c23dbc827046d) (w 0xacc34d80e70cde 0x2ac05686e50ad6 0xace44183a4815b 0x15ae085817d1071)) (q (w 0x552337c9210515 0x1174410469b8812 0x107c2cf83e50dcb 0x9d43b489a10732) (w 0x209e25c81f1021a 0x17ce2ff82470be5 0x1dc23e5c2470f95 0x245a41cc6750e6e))))) (q (q (q (q (w 0xa3408681f7142e 0x20e2441c26304b2 0xdcc04549218712 0xec43304a0b80d6) (w 0x28861d88600943f 0x18c2036c37300d9 0x1eda3e5c6230f96 0x25bc3db4a2992c6)) (q (w 0x18b41db80a09457 0x1892516c19b034e 0x77c3c94a2f815a 0xa642334a318b72) (w 0x1ed2519c633140a 0x15f619b857d0fce 0x15f431680e30141 0x38e07381010bde))) (q (q (w 0x38c07a871f0c25 0x28bc0738a33145a 0xa5408240e38c42 0x1774162824f04a6) (w 0x17bc0d283350e1a 0xecc1d6861301ea 0x26943b885650616 0x18c431283890a6e)) (q (w 0x38c056862101ce 0x13c2056c6270a3e 0x258c08640e3882e 0xcd42b5810c866b) (w 0x4340af883a866b 0x224419a456b860e 0x72c42f43358a0e 0x1c363f884ee8afb)))) (q (q (q (w 0x15ae4448a130ad5 0xdda3f8c1f10cdd 0xe9a1bbc6cf0732 0x17843da85890612) (w 0x25ec0044309875e 0x25c092891a90bf 0x21341f2491b8042 0x98c12c891b021a)) (q (w 0x7dc4e7885f0012 0x31a062c0c3018a 0x36a42fc003000a 0xee2517c28f02f6) (w 0x20dc19a4a358bd2 0xc00280cc866b 0x15f61a0857c946f 0x13ba51cc58f0c81))) (q (q (w 0xa0c41080270992 0x28ee013805c8507 0xb6a51ec42309e1 0x192093ca37024e) (w 0x109c0864a3f804e 0x290e04180ae9483 0xbcc2dc8231016d 0x13bc26282cd13fa)) (q (w 0x27f6133882109e2 0xde214dc3c10535 0x41c14d89f113fa 0x15ea4fec2670216) (w 0x284c27884ef1482 0xde22bdc2671042 0x290627886cf0276 0x4ec4d04a45821a))))))) (q (q (q (q (q (q (w 0x29c11b82390402 0x1d3c004804501ba 0xf041338a45021a 0x8e409c80ae808b) (w 0x11403f8095021a 0x43400a8a42808b 0x1d3e04b874f0472 0xad2022c2670089)) (q (w 0x210a2b3c51f0ace 0x20c059484384c6 0x21c61718870948b 0x26a24fbc1d113ed) (w 0x49a212c1d1084a 0x273a093c8d9023a 0xaca46cc237012a 0x211c4ab42b3869a))) (q (q (w 0x172423c32d067e 0x14744fc4a478082 0x292626884ee93f3 0x90c11f80910295) (w 0x199607686648297 0x275c4b281cb0fe1 0x170c0d585ee8fe3 0x24c0a541ab8a3e)) (q (w 0xa2c0ef822b044a 0x142c2ad88f5028e 0x11ec14f84148297 0x1f04226869f0666) (w 0x147c29b85d70b66 0xa7c3f8862c853f 0x52c08981110c52 0xa7e26a851f0c56)))) (q (q (q (w 0x24402785250a71 0xa2c0ef822b0126 0x156c47a8147005a 0xc414f402d8a16) (w 0x404889b28457 0x13c146853b03be 0x1dd41d2802f0176 0x18a4115862f069a)) (q (w 0x144016800d0226 0x147c34a858d0356 0x188c50286330c42 0xf7c21b862a8003) (w 0x18a415084f50062 0x62c0898111055e 0xb42b685ad0c5e 0x142c2f285990a1a))) (q (q (w 0x28241c4824701e6 0x188c31980010c62 0x6310851f0c4a 0x117c21e88270515) (w 0x284a006c7af10ca 0xe8a017c89f0dca 0xeac23d849d0866 0xdfc19a862d0446)) (q (w 0xb3c204841f082e 0xfa41a6840707fe 0x13e087862b0c5e 0x13ac3d184091221) (w 0x2244225831f1042 0x18a402784b90f5e 0x16342d985c10226 0x14dc2f1814b0b06))))) (q (q (q (q (w 0x1012027c62b0d2a 0x15ac20f83810b2a 0x43408781130c52 0x20ec0a3815f11ea) (w 0xbc31786950b06 0xbd2006c04f001a 0xcfc013828105aa 0x138431487e90812)) (q (w 0x173408781130a0a 0x19d429b814b0952 0x259449a402f848e 0x32c204840b0c5a) (w 0x147c0ef81f111fa 0x18a4249824709e6 0x140a027c62b0062 0x153c21e86690e92))) (q (q (w 0x51c061818d139e 0x44c027828b051a 0xe2428f80310c52 0x18a2027c62b048e) (w 0xb40878113080a 0x225427082cf0812 0x1a5429b85830b9a 0x184c017804f0c5e)) (q (w 0x159c07680f30b16 0x343188389048e 0x23e448b400d8a3e 0x188c0068620805b) (w 0x23c2000c0010c4a 0x2401a80db014e 0x23d40878239012e 0x184c50e828f028e)))) (q (q (q (w 0x20040ef81f70cca 0x99c37e851f0c66 0x18bc06287c2801b 0x163c2cc858b0e36) (w 0x18c41c486330a3e 0x18c41c487550c26 0x1412006c633001a 0x126c2548503063e)) (q (w 0x77c478834d1042 0x1bf440081f70c5e 0xbe2f185c104ce 0x314309404f8a3e) (w 0xeac3b880ed0b16 0xa3433789630a0e 0x141a028c51f03ee 0xe940ef83ab1452))) (q (q (w 0x23d2048c34d0566 0x220c0a38239021e 0x23404880bb051e 0x1a542c685831126) (w 0x24631785e30b82 0x13c318838900a2 0x25c40e404f8a3e 0x7dc0b487b700a3)) (q (w 0x245a053c979109a 0x29c04840c58416 0x13c01786310712 0x2b4310800d0a3e) (w 0x1cb2000c0010c4a 0x128a006c3ab079a 0x12a415386f110a6 0x44c3c484fd07e2)))))) (q (q (q (q (q (w 0x102431483e50896 0x26a41d88779091a 0x69c316819b0682 0x142c2ad81a50bde) (w 0x17942d385370bae 0x188c319802f8a3e 0xe240f284e0809f 0x17340278631048e)) (q (w 0x18b40cd851f0a6e 0x188c0d285ef034e 0x13843be83d0809f 0x20e435a85cd001a) (w 0xe24048c6950a6e 0x28b431880cb848e 0x18b40cd851f009e 0x2182027c623034e))) (q (q (w 0x1164166826d1042 0x219c2468421021a 0x4461a089a90eee 0x13ba0a5c2751479) (w 0x1ec20c5c26d097a 0xee443a41e588b2 0x18a4204840d091e 0x12c401884e10a5a)) (q (w 0x19d431786b50b9a 0x147c28686950a6e 0x18b40d0819d0336 0x18c41c48633034e) (w 0x4443188247033b 0x6942f7804f0c46 0x66c31081a70c5a 0x115c1a289568343)))) (q (q (q (w 0x17bc02781a10722 0x6940d3819b0c5a 0x1382027c6210002 0x68628f82470712) (w 0x2052065c51f0195 0xaac504858f04ce 0x1e242eb84a909fa 0xd04246844b0a6e)) (q (w 0x18b40cd851f140a 0x18cc0d285ef034e 0x13c31080010417 0x8ae1a6849c8447) (w 0x178c31485c10de2 0x25bc31783e90f0a 0xa7e33781df03ee 0xa7c05384570189))) (q (q (w 0x18943168a2d076e 0x13c11181a70336 0x600086210a3e 0x432027c1110355) (w 0x1df40d040a78296 0x14dc35a85cd07a2 0x3161c4851f0d2a 0x3c1f9869b06f9)) (q (w 0x8fc29385210126 0x23d42e5814f0486 0x17942d386950b06 0x147c14c811300ce) (w 0x19e0f3822a801f 0x148c2a2862f07ba 0x8fc314862b0a4e 0x3c0a381510486))))) (q (q (q (q (w 0xa64311821f0b96 0x178c2e085370bae 0x13c017400f8a3e 0x172c0cd81a70c5a) (w 0xeac04280e4809f 0x17bc2338343008e 0x69c0d282ad0c5a 0x13c11e800f0336)) (q (w 0xa64311851f02e2 0x524007404f8c66 0xba007c623043e 0x108c086828303ca) (w 0x69431685ef0a7a 0x188c007819b034e 0x9b4417400f8c66 0x3e027800f005f))) (q (q (w 0xeac05d818301c1 0x54414284890e22 0x18b43158409018a 0x66c0d3819d0342) (w 0x14dc2e585350b9a 0x3c31882470a16 0x18cc14c86230a3e 0x3b42e287ca801f)) (q (w 0xa64007894f0c26 0x1b7a007c51f0c66 0x13bc31784a903ce 0x1faa027c82113e2) (w 0x11c02e89bb004e 0x16cc15a858b108e 0x147c28585370ada 0x139424340c5945a)))) (q (q (q (w 0x18b44b6885708ca 0xa6c027823d018a 0x23ca062c6230a3e 0x14142f184a90b82) (w 0x27c4027862f0782 0x188c062802f0a3e 0x316076871e809f 0x147c516804f0c26)) (q (w 0x1fa40c08a3e809f 0x12a442385050a06 0x11c29b86750b66 0x4444f2862c8223) (w 0x44628f85670b16 0x151c2ba834b0021 0x102c20985270a5a 0xcbc14a8293029f))) (q (q (w 0xf4415781a10666 0x160c35a856d0b9a 0x1a542858537001a 0x91c1c485670a3e) (w 0xfb44098628801b 0x54423c88f507b2 0x102422584570c56 0x12a40e881a10a06)) (q (w 0x19d404885cd0b5a 0x91c28f85370bca 0x3431683890c46 0x188c12385670b16) (w 0x32c316400d8712 0x188c006819b034e 0x1884007804f0c62 0x312006c001015a)))))))) (q (q (q (q (q (q (q (w 0x272c315400f8a3e 0x2262027c14702a2 0x12419d804f0f7e 0x13f4277844b1042) (w 0x1d8c30985d70952 0x162c28585370532 0x28cc3198a0501da 0x400682670a3e)) (q (w 0x114a027c0ad0c42 0x12bc18682c50666 0x28143b183d109fa 0x175c34a86b50c66) (w 0x5440a481050a6e 0x8f412782531132 0xa6428583890b96 0x18c4105851f0c66))) (q (q (w 0xab4196874a818b 0x1a5435a877107a2 0x66c28f85370b9a 0x188402780c48197) (w 0xde2027c00d0002 0xc6c0868045024e 0x141428384c70646 0x27c42bd82c70782)) (q (w 0x184a022c26713fa 0x9fc5168045001e 0xcbc0a784e0808b 0x1dc41e882a90666) (w 0x1a5435a85830712 0x31628f85370b9a 0x112c26d81a30ecd 0xeb428285070952)))) (q (q (q (w 0xe2406283ab075e 0x147c29b85cd0b66 0x240138a46818b 0x8740f587e90e9e) (w 0x259428282590106 0x44433a80910952 0xf442c582a9065a 0x147c34a86b50ee2)) (q (w 0x23fa082c00f0c26 0x8f40a884390742 0x112c22b86750c56 0xeac28285070952) (w 0xe24062862d020a 0xa5428f85e50b5a 0x31602286310526 0x18a400880310dd9))) (q (q (w 0xe240b9840b0822 0x259c2dc40318c56 0x140c24689fb03a2 0x18b422b87270682) (w 0x18ac0a384f30062 0x149c2a185470b5e 0x94c44c81510292 0xabc2c5823d049e)) (q (w 0x3c30980c50bba 0x1a542c180450c62 0x14dc2d9850b0ada 0x12a448040318a3e) (w 0xeac1568505134a 0x69c31680cb0122 0x14dc2e680310336 0x11431883890a3e))))) (q (q (q (q (w 0x3400080ad0c42 0xec432d4001809e 0xc60208008801b 0x1284251807b0d4d) (w 0x12840fe84a28083 0x2fc0608528808b 0xb3422e8786809f 0x2460bc810c80f7)) (q (w 0x20ea000c0010c4d 0xe2433a40ad82f2 0x3dc26e877a818b 0x42c49d40cb8ba6) (w 0x44600c80b0820b 0x49e28d85110cc1 0x526260878b0a09 0x53e084810b03ad))) (q (q (w 0x17ba0b9c0fb0ff9 0x19f43da40eb81d6 0x6ae07380fb033b 0x189430989a70ab9) (w 0x4320e8c6330c56 0xaec13481e5876e 0xecc477861883fb 0x204c31589330c5e)) (q (w 0x112c24184c107d2 0xeac08685070a0a 0x16b431883890ee2 0x1b8c07586210bca) (w 0x7f40e981c90196 0xafa0fec001114a 0x174c07b820b8916 0xafc1398a0e843f)))) (q (q (q (w 0x1f42f042238576 0x4343098633134e 0x3ac08682690c4a 0x8ae288863280fb) (w 0x88c0e981c900fa 0x7f410f807d8c3e 0x1cf406241fd8002 0xa0e08686310302)) (q (w 0x9cc07389210c61 0xa1615d82bf047a 0x60428383ab0339 0xaf407380fb03ae) (w 0xa4e00082850c5a 0x8f413982690505 0xa4e00082850526 0xa4c14fc51b0c59))) (q (q (w 0x68c1ef42a783fa 0x1d440b880c512c2 0x4343198631089a 0x1c0431586250c5a) (w 0x66c09385e50b5a 0x1dec15f823d04e6 0x18b2062c5d301ee 0xa9c062861f03a2)) (q (w 0x316000862103fa 0x13041e283e107cd 0x72443f810d0ba6 0xdbc19c83910d5a) (w 0x68e22b85070a06 0x1f20e4c21f0001 0x72400080c50346 0x1be414182be80fb)))))) (q (q (q (q (q (w 0x1dec11e82730347 0x40e4c5d301ee 0xbfc39441d180fa 0x6042bb85070a06) (w 0xaf415d80fb03ae 0xadc37c828483fb 0x9a411e82730346 0x31403e81d103fa)) (q (w 0xcdc1e840c58002 0x281431885ef0712 0x68e08681c70c5a 0x74637c86950d6a) (w 0x3dc3bd82bf04e6 0x31403e80010ba6 0x9cc13481d083fb 0x88c31681ab057a))) (q (q (w 0x3140fe861f024e 0x3aa03ec00100fa 0xe24142877103a6 0x229430986310766) (w 0x229437180010196 0x53c05640c58002 0xaf415d80fb03ae 0xa4a056c27306ee)) (q (w 0x1f40e480ad0df2 0x24ea056c0c50002 0xaf2065c10b0982 0x175415f414f8156) (w 0x1f4056835f11a2 0x49c0d141ab8002 0x1ad4134835f057e 0x1f40a782730d2a)))) (q (q (q (w 0x6ac00080ad024e 0x2b6468820a80fb 0x3ac30983b30339 0x68e1d98612829f) (w 0xa7c0a7c14f0c59 0x9bc15d81cf0ef6 0x1f6000807d0bce 0x18b20d5c3370cf1)) (q (w 0x1dec0a7419d833a 0x3ec073819c829f 0x97c28383ab057a 0xaec0eb8181053e) (w 0x97c15e80fb018a 0x53a0e4c00100fa 0x2a411c414f84be 0xaf409f81350fbe))) (q (q (w 0x179c0a741d18576 0x314000807d0392 0x28c2062c0c5053e 0x269c14e87c5082e) (w 0x2ac056414f8c26 0x18940a78a088157 0x5cc2f788810156 0x97c3bd80c50c66)) (q (w 0x2202055c00100fa 0x2b6000807d04be 0x28140ce825f10d9 0x403e80ab015a) (w 0x74450440ab818a 0x1f842f380eb04be 0x314000807d0156 0x1412000c0c50456))))) (q (q (q (q (w 0x3c4301407d878e 0x71c0e687f68157 0x2b607c82bf057a 0x18b407c81ab0bdd) (w 0xe2c1308723057a 0x6ac31640c58c06 0x61c00086030716 0x5242ea40f18bde)) (q (w 0x17540f241498576 0x3c40a4825704ba 0x1f3411b40ad815a 0xdec282808d0952) (w 0x160c1d585bf047a 0x1a543b885e11072 0x18c4056862f069a 0x4301838b018a))) (q (q (w 0x98414140ad830e 0xaf409e823d04ae 0x2b605680e7057e 0x47420f89a106f1) (w 0x180c0d1886a818b 0x3c605681870002 0x52630180e90c25 0x61c00080ad01e2)) (q (w 0x3e446940ad8c4e 0x53e12d889a81e3 0x5ce08680f10bdd 0x184a0cec2611411) (w 0x180c07480ef02e6 0x61c0008257033a 0x5ce1c5858e81d3 0x40cec6330c06)))) (q (q (q (w 0x3a415e80e7030e 0x68e1c5860281d3 0x6ae1c087df1411 0xf4c51083c9143d) (w 0x73c09f81ab0cee 0xaf415d80e7039a 0x1842074c0e904ba 0x22e431841ab8716)) (q (w 0x73407c89488393 0x17bc077860283a3 0x3841b8808881df 0x3a431341e581b6) (w 0x109c1cf40ad815a 0x3a64d086cf117e 0xc2c334835d0ff1 0x178c20586850666))) (q (q (w 0x13320fec9a50ee2 0x4d415d420b8216 0x88e0f4893e843f 0x20aa134c9770575) (w 0x22ac21582c905de 0xa0e13085b903d2 0xa1612e81091321 0x24ea149c7350401)) (q (w 0x102c341429d914e 0x8d410f85b8854f 0xace10a8200843f 0x25ba16ac0d30a0d) (w 0xaec11b8239026a 0x8dc03888b6863f 0x75a191c28d0516 0x2543b641d78302))))))) (q (q (q (q (q (q (w 0x16e44198378866b 0x17ec22689608677 0x240a19fc6010bf2 0xd0e32e865712e2) (w 0x201a1a2c44d0f11 0x19ec336415d82ba 0xa9615280ac8697 0x18121afc38b0c19)) (q (w 0xc6c4dd43778716 0xaa1d0c46d08d6 0xbb602d806105da 0x22f21d2c3130fb9) (w 0x60c48241438286 0xee610d8a0a876f 0x82a1efc1870be1 0x96c43d420b914a))) (q (q (w 0x1ce039890a87c3 0x25821f6c51d0d25 0x229414243f38a2a 0x10361328a40850b) (w 0x223a062c2650189 0x14443b144118a36 0x105613088aa8827 0x312206c1090819)) (q (w 0x14644da40c58212 0x114e28787c08867 0xd0e32f83430ca1 0x43222cc3b30bd9) (w 0x102c208445f82fa 0x14143f180d08823 0x119e0bc816c81a3 0x19c2235c2570579)))) (q (q (q (w 0x1b5a1f9c3f30b6a 0x7d4004446d822a 0x122e4ae828a88f3 0x2882216c42d0de9) (w 0x4244ff449b866e 0x18c420885ee893b 0x13360dd82c08823 0x122a207c4ad081d)) (q (w 0x1cbc19f448b92de 0xd2c327433f8816 0x2219fc33f0caa 0x954335434b8eba) (w 0x2ae0558626895b 0x160226ec32d0f59 0x93c0bb44f58766 0x3d406d417784a6))) (q (q (w 0x189c0768612849f 0x2cc38e80ae84a7 0xd64102897e8a1b 0x1dc418487930666) (w 0x2f44f389df0562 0x159414b83b3001e 0x3e34a858d0a6e 0x37a05ec34d0f55)) (q (w 0x6fc4c542058206 0x148612c823686b3 0x1e8203bc07710b9 0x1a844bd4523824a) (w 0x14a608f87208a4f 0x65c0cc813d1231 0x14e60b689308a5b 0x189229dc1a708f5))))) (q (q (q (q (w 0x2244319454591ee 0x15760b188c88a9f 0x2c405b82170115 0x15ae0e286dc8acf) (w 0x1e6a2bdc9ed0219 0x252c31645958846 0x133613784cc8b33 0x3ba2dac2c71035)) (q (w 0x3ba2e2c0e7136e 0x7c448c45cb8fe6 0x17c650688968bcf 0x179e14785e70519) (w 0x17c650689c70be1 0x220aec15d0219 0x44c31f460582c6 0x273415a46198ca2))) (q (q (w 0x195609e885a8c9f 0x1aaa32dc1950001 0x23ac11d823d03be 0x160c1be46658242) (w 0x19ae3e386228cd3 0x5ac4be80730131 0x2424142896f046e 0x9ac41d428584c2)) (q (w 0x9ac48c466d8576 0x19b615d856f0cda 0x19c60b2803b0891 0xc9612d832509dd) (w 0x19de02f804701fd 0x16cc1ea830f08f9 0x392187c32f0b22 0x4f424e467b8fd2)))) (q (q (q (w 0xc00380988d27 0x96c10d83c68d37 0x3860f280e101b6 0x1e8a33bc67700c5) (w 0x6043bc46a1898a 0x9442a146a78f72 0x1a5435a83d084a3 0x2e22a1c5170712)) (q (w 0x35c02e46ab8c6a 0x1b5e02b80e481af 0x111a27ec5d909f9 0x146439646df8636) (w 0xb96172832a8a33 0x8e411b811f08f1 0x1bb613282368dcb 0x42788499073d))) (q (q (w 0x108c24481bf027a 0x108c486848e8913 0x89c299837c8deb 0xdf620281df059e) (w 0xea2299c8210295 0x28431843a9869a 0x1c76136810c8e23 0xfa238fc9311075)) (q (w 0x108c370879d1082 0xce4353810c8e47 0x1e8c3508723098e 0x119424888448d43) (w 0x124624384f109d6 0x1a9e2488423110d 0xfba2abc5570921 0xcac16786290de2)))))) (q (q (q (q (q (w 0x141c26282cd0626 0x178c2d287af0a06 0x124421084090d76 0x12340bc83e70e4e) (w 0xfbe35385570f5e 0xfbe1f7810b0141 0xfba248c23d0f2d 0x1e3c4ab43ef8d42)) (q (w 0xfbc19e8339098a 0x155e49884ee87df 0x1182350c15b0331 0x1b340cb446182b6) (w 0x43c1ec83fe8d4f 0xdfe2c1837e87ff 0x1a522ecc5d909f1 0x69c3cb47238d76))) (q (q (w 0x1bdc24582ba8e4f 0x7c44ba448b86a2 0xd0424647298d1a 0x6960d285dc8e5b) (w 0x1aca397c02100c5 0xf4a359c023012e 0x1c54086473d8762 0x67e0ab819e8e93)) (q (w 0x17623a5c001073d 0xd4a2ecc44d0a1e 0x129c2ef874f80f2 0x1b3a253c1f1051a) (w 0xcdc1ea47519042 0x1c9e28e87268ebb 0x5e40c087af0e3d 0x1d9e0b2864e8ec7)))) (q (q (q (w 0x6623b6c10b1075 0x16743ae47758246 0x1bfc48b459d866e 0xfe4194848e8ebb) (w 0xfe6182832a8653 0x38e2d488a901c5 0x24c438a84570b61 0x27449245b18dfe)) (q (w 0x13043bdc505094a 0x12923c2c1f10efb 0x129604e81f1124a 0xf923a7c3630e9d) (w 0x1ed23c3c28b02ca 0xe1c2ba478b8762 0x17343bf45758706 0x4f4048477f8aca))) (q (q (w 0x1e4e15f82bd0f1f 0xef628883bd0f69 0x19ea3cdc1b30bb9 0x13f202ac02700aa) (w 0x1aec2f044fd8532 0x1aec3cb86268cf7 0x58410586f88f3b 0x79c14347a18d76)) (q (w 0x1e8e12b848a850f 0x64e1a881b50325 0xd1a3d5c50107dd 0xbbc21542e985d2) (w 0x13e41ae84b28f63 0x14dc2eb829909fa 0xc0c0b384488967 0x1ede07a896889f3))))) (q (q (q (q (w 0xe461c8813f0d59 0x2bc05982f10c2d 0x35e06980d68167 0xcaa178c0590dad) (w 0x3ec032443f887e 0x12d631a84b480cb 0x10ac16482ef1491 0x185e0f481f7132e)) (q (w 0x141a36bc0010131 0x1f5c08181e50b6a 0xdac1cf82c70096 0x6fc27884ed132e) (w 0xa240ab85a3027e 0x260c35389150122 0x7a40fa81f70d1a 0x8bc23c80970462))) (q (q (w 0x135438881d886d7 0x188414f82a483b3 0x7643dcc8a50d4f 0x154c449862e83b3) (w 0x7640e686bb0bc6 0xbbc1c08107028a 0x17406980fe83b3 0x6040bf828f0a0e)) (q (w 0x7a413486770122 0x75c16a80fc8f7f 0x229451282bb057a 0xe961d2898685ab) (w 0xe961d28a2f0b69 0x83633d85bf0419 0x60c50b80e5018d 0xb5408183a50a0e)))) (q (q (q (w 0x4341d2c92b0f7e 0x10144cb83e703b2 0x8c404681f705de 0x12641b5801b0026) (w 0x25c1648089045e 0x7660f481f508f2 0x107408683e70749 0x13bc27884d1084e)) (q (w 0xdac00981f703b2 0xb24044822f0932 0x7a40fa8479012e 0x2ac4bb82c083b3) (w 0x13421d2c0e701de 0xb2c1cf84ef0a0e 0xcb41958305062a 0x6c3b886790756))) (q (q (w 0x8bc04b83a503b2 0xa94106442788f2 0x109c1c084ef0952 0x8360fb822f03be) (w 0x1aec14287b9024d 0x7dc1b58479012e 0x109c106862e884f 0x26143a6420d83ee)) (q (w 0x76431983e700f6 0x1ee0fb820d045e 0x109e211890f0219 0xd7c17084510a75) (w 0x2b42c787b50f22 0x1c04285856d0762 0x114629b85d70bca 0x11441c083570eb5)))))))))) (q (q (q (w 0x185c09684f30b1e 0x265c2048427024e 0x7a4106807b09e6 0x8bc04b83a503b2) (w 0x18840fb847907ce 0x1fa4063407b86d6 0x18ba106c82d1016 0x7dc1abc1df0a96)) (q (w 0x1e0c2c4867a884f 0xf54196832b05ee 0xec434885370b22 0x23421381ab054a) (w 0x25c31083a50036 0x57c1068127045e 0xf641f4810d082e 0x1ec2038405083e))) (w 0x7d40fb836b03b2 0x11e400d823103d2 0xf7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(6,138554169442397),(7,4722875425365625667613),(8,12619041175976855355464),(22,1139547061408858291),(23,136901614207129),(24,707145415577936006),(29,111612980969628),(31,7453250304037310570635),(32,9003105606937009922230),(34,9003105606937009897652),(39,222655064268806),(40,100615582834826),(42,626451160749585619291064115337),(50,62871263855890825760309384),(51,1666395090622832695),(54,134702188167317),(57,12550594707),(59,133605830647955),(61,9187320822455002652810),(62,1139547611298463896),(72,98967926169768),(77,12215058583),(78,134156727574675),(80,139104932995244),(83,9187564034976889798809),(85,12886147105),(86,100613904400431),(89,66800678634040638034854036),(94,1666395091227172914),(98,9335174024610325127337),(100,12483526811),(101,1139544312495554741),(103,1099011912291991708),(104,1139543211641471157),(107,8154397715624180719752),(112,616549453824031999585657438348),(113,76171514204273961841655988),(116,76473745663672969271255192),(117,10470162465),(119,10201727009),(120,106114483200145),(130,1139544862251368629),(136,65288156192370657376403591),(147,16913399937),(151,114907555790880),(152,1819518574713471015),(161,128103306305670),(164,10470228001),(165,1121528812863299737),(166,264944558653512676857186967592),(167,1139547609419407541),(169,1693419988129865753),(170,15570763865),(174,842272097640358027),(176,16913465473),(181,1121502422369714342),(185,8388870169),(187,299614435835041842712264810553),(197,1121529912375025817),(201,869297544702058669),(206,16912678944),(207,106115422871725),(208,1693419987324641335),(209,1245273),(210,4722659249833927507985),(212,1117024664621293736),(213,138548666663001),(214,1842034374364004401),(215,4722659247634904252433),(216,4722911482201734832153),(228,136347830714393),(232,1121502421430018193),(235,8855504605810728960144),(237,9187577558973267247304),(240,11585118260682304167978),(242,54407565547911714012545164),(249,16644243545),(253,4612046342135665262624),(254,316950131222090942203143323680),(255,70376529748018),(258,66498004335678723170926736),(259,921139219441970303187357958226),(261,1139543762806513837),(271,8486371569801828384942),(273,1053945129424298158),(277,2064513),(288,869295345141883040),(290,136905372475561),(292,132506721837229),(295,5792971277609987088524),(296,14647007559840734478361),(297,12886179873),(308,7121285486749557350545),(318,1116998273120706712),(320,127008157278374),(321,41875732786451682312077987517155360936),(322,75264561580615967167668376),(323,4722884429266077171738),(328,1058448728716075162),(329,9335142493365619548306),(333,139101979648157),(334,1139544862251368625),(335,1966209),(338,106115154051119),(339,4722911480553876947000),(345,1103514962096447634),(354,222656742391880),(361,132506923581645),(362,42041886164590652981927771751224377488),(365,1035942277062131846),(366,132505379938449),(370,119310971912393),(371,9150666051479267508390),(372,1080983221607956624),(374,53198934889711963091337350),(376,8117508742071639507089),(382,4169450597799847788561),(387,1139547611231772903),(388,70373911822362),(391,15200693639616548700192),(399,7121285486749557293206),(400,995408229403074696),(401,842274297670418566),(402,1121515066753458342),(404,1117025212095135911),(408,1058458625931321514),(410,828762948898070675),(412,16174973137),(413,599232499111769452597506064552),(415,61149599567608199878102809868120236080),(417,7505115550093248009750285254524978),(418,4722929496602325114972),(421,1058442130840764550),(424,106115221545133),(427,1089969522691735574),(428,132503433502889),(429,63140926257734053179022696360545189960),(431,131951596798041),(438,455616342022563348727372857480),(443,102264782659642),(444,8929061902373466046630),(446,574474000299181216696466071574),(447,235850747658262),(450,129204428857517),(454,129204428857483),(456,1139543212648169641),(457,586850075887736166076705276042),(458,50583440990233),(464,9298240007368015610001),(466,6899911046516136149025),(468,190223229730842),(475,130302598029450),(476,134700644655253),(478,68724845707293),(483,1121530462466408600),(484,1585329197147226129),(495,1080969473349263407),(496,1121523862846480534),(502,11806425149669892284448),(503,1139547611097399488),(505,36574286196933771584536624),(508,1053956675705815178),(511,127558851780647),(518,9335174016363987919017),(519,299616854830509825973505589292),(520,74958713987363625830318112),(521,8389558332),(522,76171514204269011489185972),(530,132504641413265),(534,623996742093032377854448730280),(537,544971292731113504),(538,131957033476281),(543,1067482318263337131),(553,563012083009585200),(556,85771571404816),(559,130304208887976),(560,129204361732241),(563,1053939631262097546),(565,106115154485408),(566,8670811988390934077609),(568,75264635363083714307678358),(569,9298240006267967209642),(571,38690090848689112069111840),(580,9187564045974153863337),(581,869297544769233071),(584,833236304170188832),(589,1134986278518628433),(590,8929061902373466005673),(594,1099011914573766837),(595,133605830910133),(597,127008761045127),(598,299615645461891771488432029721),(601,7545373322991838050063339166851124),(602,132505983983792),(609,15772475506),(612,1121531011081502901),(614,869290946692645017),(615,76473708765688922161709228),(617,9298276039463032750258),(622,13556654151),(625,9187573052624927580329),(628,1094503917571219657),(634,4722884445207452164118),(636,129207784300683),(637,614088687900872197106937569428),(638,4722929492202868973627),(640,1139543212648243404),(645,3539072),(646,455612715245090992391564951686),(652,9335043359741414219832),(656,824258249557745814),(657,127008761110663),(658,216055242899462),(659,76171477315281164759916679),(660,8633913996643820191879),(661,224851335921670),(662,842274847224881318),(663,3449143),(664,316946806048744554688024018976),(665,1121528812057993369),(666,3547451),(667,3383424),(668,70729060363004822636822666),(670,76171514199765411257778348),(671,3514649),(672,14564303000),(673,8120926288),(674,11437819058456290058278),(675,3187015),(676,102816082608267),(678,15637799081),(679,136905506914428),(680,3547439),(681,3449175),(682,3383643),(683,9187577545776241746090),(685,3547447),(686,8486344547104015343750),(687,3416379),(688,995398333932773533),(689,11806479192865622130736),(691,534854175943384603354314457224),(693,1085494516071653521),(694,3547457),(695,136902151110825),(696,213310893555784),(697,9298280541963685331113),(698,27381145676),(699,129206173704365),(701,1121502421631434912),(702,1085462628690796689),(703,2842967),(704,4722884447410233540630),(705,3514711),(706,127555698098265),(707,102814874558598),(709,9664208929),(710,3514715),(711,8389328928),(713,3121505),(714,1121528812863414441),(715,13023964328121953026096),(716,131957099831405),(718,911230263720794993868094570513),(719,134156727894228),(721,100617059377297),(722,3449191),(723,3481959),(724,1121530463808970936),(725,3416427),(726,3481963),(728,76473450263543670596026540),(730,14832705692),(731,65288783476248604570755208),(732,8486331036855090659496),(734,111611974123661),(735,3416435),(736,3449203),(737,12886081569),(738,106114617376801),(741,1085473623807033377),(743,38690090862202111517982752),(744,7084252354570109820987),(745,106115020071065),(746,132504104632497),(748,563013732679901244),(749,133605831188693),(750,576496490458251296),(751,133605831123122),(752,3408000),(753,3440768),(754,3473536),(755,1094477525533655194),(756,1842040971433844776),(760,1094477525533565062),(761,9150404794861318774800),(770,842269349062525062),(779,5111783786803820587637561634480296),(780,8855473083357954695207),(781,131951865233501),(783,16912711773),(794,14832836817),(807,96720522695278442079256608),(810,76473745663680668939722921),(813,11812552857),(818,38385170492571267276562905856058064922),(819,11806479192865622065184),(820,235851150311446),(821,12215058455),(822,75264561364439886183399599),(823,1053945129088696492),(824,1058470169796796572),(825,4722911475602852986905),(826,576527280542253112),(827,62871226962413673927286920),(828,70374650413088),(829,3408064),(830,9664602193),(831,16107307089),(832,13208386729564038815782),(833,576527279736946744),(834,544999334170386520),(835,136905372827849),(836,576522881690370096),(837,14228791441),(838,129205167055014),(839,6789226074074460078218),(841,8929061901823307538601),(842,3506304),(843,576491542320398358),(844,129204092354606),(845,10201784459),(846,1094477525801844870),(847,14020088508102268911676),(848,129204361732262),(849,132502896615594),(850,132506923163821),(851,131954348843182),(852,139104596893867),(853,66800863101481375130353800),(854,1139543212648366288),(855,1139543212648317130),(856,106115288629401),(857,6752269527285920596103),(858,3514721),(859,2892097),(860,544986136809275417),(861,1572993),(862,9187573055923462799573),(863,106114617548960),(864,1040432131183337622),(865,2031705),(866,2892119),(867,3416445),(868,9187573042176412975271),(869,1121496924475826326),(870,106114953126063),(871,1139547611231617208),(872,869297544769192109),(873,12550815883),(874,3394597262067920928800),(875,95667646251142),(876,132504104665263),(877,623997044361407791257462661287),(878,127005875372207),(879,1058460825156141226),(880,1139547611231748312),(881,2031745),(882,6899911046515867697290),(883,132504104575136),(884,127005875364010),(885,1134992872366907451),(886,1121496924475957398),(887,128650578813027),(888,133056611278947),(889,1080959577744744497),(890,1121530463808782505),(891,106115154436265),(892,16644964481),(893,102816619602090),(894,842274297670213779),(895,139104060121269),(896,3481969),(897,136351119515694),(898,1085494518286459016),(899,131955691233424),(900,124258908258418),(901,9150454355355390812312),(902,9187451429043555442842),(903,1135037413930442924),(904,139104395559032),(905,111225640025577860217970735),(906,102816753819802),(907,102816149790893),(908,299615645535516606649866469382),(909,138555109056627),(910,1121498023584923801),(911,1089973926577488042),(912,1053944579131490442),(913,3506368),(914,1085495067505270953),(915,508942495779250208),(916,71032767566441576284938375),(917,129205167063215),(918,132506990280849),(919,7674638256168789745799),(920,1139544862318485724),(921,105561236906039),(922,139102986346675),(923,16979501149),(924,11745444009),(925,11585073225236054728730),(926,1585337445967921184),(927,132504104657065),(928,1441218405574606873),(929,562985691509047338),(930,1085497268072161425),(931,833266548525547670),(932,842274846687953050),(933,119311240331438),(935,14832787611),(936,9335174031208602861721),(937,76473413397078220452782240),(938,562998336295403549),(939,8855301946026721869968),(940,9150670557827942711496),(942,1139547061408858297),(943,9150454355355659141272),(944,1094477526070509718),(945,76473745411448850015985837),(946,129207784398987),(947,792352656434416219274722344992),(948,136905573990569),(949,1094498968359362743),(950,1089973926376087722),(951,562985691509030944),(952,70374918914080),(953,70374918864922),(954,127005338452103),(955,136905372278929),(956,1121528813870252208),(957,1139544862452310194),(958,1139544308938350770),(959,1020135437826175646525613670425),(960,134702725243050),(962,139104529899701),(963,1035952721415782575),(964,576529479565672540),(965,70377133441056),(966,1040432681274515591),(967,101716906614955),(969,106114953076896),(970,1121530462130856089),(971,576496490189815840),(972,109413756493959),(973,4722875425365692776465),(974,105556874756128),(975,1121529913046130869),(976,136355683606657),(977,869297544702107823),(978,136902150955161),(979,9187577558973266985127),(980,623997044361407791257462669479),(981,9335174030111171772608),(982,13960298567),(983,139104933011692),(984,1080992019110371496),(985,12953321529),(986,70374918848544),(987,65289410557456870878118033),(989,101167352135815),(990,596758433233301074223644999712),(993,133603213631642),(996,136902151184556),(999,70376462450714),(1000,103674724075314193145274424),(1001,188021991727129),(1002,1666466560019808338),(1004,136903694680181),(1005,940909693458729988909940834361),(1010,396352505296322589),(1011,16979435613),(1012,139103053611165),(1014,106115154485424),(1015,130305752514731),(1017,132504104468625),(1018,1139543208688459933),(1021,1139544311555645621),(1023,106115288719532),(1024,842274297670418578),(1025,824257699600760999),(1026,16644776141),(1028,129205166907531),(1030,1094477526137757862),(1031,136901546647657),(1032,136902151168176),(1034,136905573728345),(1035,136905572950073),(1036,132506721984657),(1039,136904701657289),(1040,136903761952921),(1041,1121523862913589427),(1042,1121502421899804825),(1044,9298280542513911234761),(1046,139103993299117),(1048,96718788498638895130804256),(1050,626472924366146514227314466984),(1051,139104932823221),(1053,1089973926376145066),(1054,576524531696156754),(1055,515043509127709528072547041414),(1057,65288746528717261354746001),(1060,4612082370932684226592),(1061,576524531696025650),(1062,1094503914618151085),(1063,16980541533),(1064,1121529911972421813),(1066,6494033124652764766344),(1068,73450729886136926427529384),(1071,10470252679),(1073,9335174029561080512725),(1074,1139547611231772898),(1075,1085496716772614289),(1076,1139547609688015048),(1077,70374918455321),(1079,136902151168160),(1080,297140974715045566830726447156),(1081,121510599155912),(1083,1121529913046376658),(1084,1094477525197996179),(1086,127558852468871),(1090,139104396075228),(1092,1121523315305160857),(1093,626472622319213125292392915116),(1094,1139547611231772845),(1096,139104933011676),(1097,188024206589974),(1098,188024206590022),(1099,1094477524124123270),(1102,1094475876803190950),(1104,869293696008708268),(1105,139104530170037),(1106,139104932995265),(1110,132503701938349),(1111,1558296054108479517),(1112,15680781871742624333872),(1113,1062978718233125003),(1114,85772310077578),(1117,11812593707),(1119,133605831155925),(1120,132502896590993),(1121,129205167055002),(1122,1094503917571219669),(1123,14564352146),(1124,1035927981598785670),(1125,132502896558225),(1126,1044962122311000233),(1127,133603213615274),(1130,133603213394067),(1131,8117409653533988520083),(1132,8966135534505979953305),(1133,1121529913046163637),(1134,1040428282691272873),(1135,12550750355),(1136,11745443879),(1137,1085482419967197336),(1138,130303940485293),(1139,9150670557827942441133),(1140,98416425255046),(1141,1040432681274695830),(1142,1135039063399309484),(1145,1666395641519497271),(1147,11437499272096421175334),(1149,132504104665261),(1155,1139547611231699156),(1156,1121528811319910573),(1159,1085496717980688557),(1161,9187577560622870315190),(1163,1139547061408858292),(1165,1040432129505370247),(1166,1094503917571063974),(1167,1094503917638443174),(1169,101716571013289),(1170,14832787602),(1171,837765749569536138),(1172,9335169526511208620205),(1173,1139539913509134509),(1174,1139539913509036205),(1175,101716638163113),(1176,102816753819818),(1179,53199082463666751790989448),(1180,102816216883354),(1181,1139544862251368620),(1182,76473561182699992212930731),(1184,96768768680071),(1185,842272098177376402),(1186,1058470170803527855),(1187,1058448728514551943),(1188,1121502421899878560),(1190,9335133493862879109292),(1192,127005405601927),(1193,96768768532615),(1194,132503232192687),(1196,130304678682797),(1197,1085496717980590253),(1199,1103484724587069579),(1201,130304678707373),(1202,132503232192657),(1203,134705611301043),(1205,1121528814205984944),(1207,842273747646120104),(1209,113643749955257346237980728),(1211,7121285486199533084817),(1212,133603213631658),(1213,1094477526137757831),(1214,6899911046515666509959),(1216,792729751819272330),(1219,114362766925959),(1220,9298240006267967250602),(1222,1040432681274720431),(1223,8523238036351483216022),(1225,70376865103904),(1226,15503081578),(1227,9298280542513306992820),(1228,136901614297260),(1229,824254950418882710),(1230,102816082665619),(1231,869296445190471852),(1232,1139547611231748280),(1233,828762948898177171),(1234,66526359715872),(1235,10469466139),(1236,132506721845393),(1237,28455182449),(1238,129205167055017),(1239,1058448729051619463),(1240,9298240006267967234218),(1243,106114617442449),(1244,1099011913835569335),(1246,98967926202513),(1247,828762947891437703),(1248,6863017558368784269427),(1249,15053088161831360036940),(1250,102816485163155),(1252,62481180045575623294736281731837919280),(1255,133605830836370),(1256,106114617417881),(1257,127005405601961),(1258,8633913992244163068039),(1260,1085473625216540847),(1261,9335137998015349260457),(1262,34155253821948813988233265),(1264,1121523864255791257),(1265,139102986379445),(1266,139104395567249),(1268,4612194960923368480800),(1269,111225898334040836727963696),(1270,136902151151776),(1271,227057540349978),(1273,1139547611030438069),(1274,1612380482799722566),(1275,132506654679185),(1276,508942496047685664),(1280,65288746582760457151651976),(1281,1135012665119735840),(1282,2064477),(1283,138555109081181),(1284,16913465376),(1286,102816082534539),(1288,134154512908402),(1289,1139547609419391129),(1290,102816082665617),(1292,1121528812594897041),(1293,133049497649178),(1297,138555109376032),(1299,106394622792082212799119377),(1301,6899906536868456636566),(1306,4612104892779514535976),(1307,12483518599),(1308,1135007167561515040),(1309,7674750846159474008204),(1313,55617266144289887205113992),(1314,65288783476248604570755222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076547,get4 s2076547 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076547 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ea0ecc6cd0575 0x83631686330b32 0x5b602f817b02d9 0x165a188c3110dbd) (w 0x18cc31583d5034e 0x1b5a1b5c62d0c4e 0x8bc03d81d90006 0x1b5a0ecc1f503d2)) (q (w 0x1ec11880030a92 0xc74195422f83ea 0xc9c2bb836a8463 0x3fc02e805b065a) (w 0x57402182530c3e 0x50c093841f021a 0x16e31080030002 0x182c30881a713d5))) (q (q (w 0x1cf431941438c1a 0x50e09381430716 0x1ad42d987650156 0x16c1f387230a6e) (w 0x7dc0f48621015a 0x16e2048001024e 0x16e02d826104d1 0x8e407e813b02b9)) (q (w 0x50a09dc26110de 0x1c8c29b86b50b66 0x8e43d483f70eca 0x188405680ef0812) (w 0x1244000813b024e 0x4ec31080ad07be 0x16c000812701de 0x16e11781e903ee)))) (q (q (q (w 0xbb209dc19b0f2d 0x50e00180438086 0x10c12983df0f2d 0x94c07f80ad0276) (w 0x994086815d0c42 0x16c4cb8415047a 0xc0f481f70002 0x8b430b4043824e)) (q (w 0x58c39c86e90332 0x1a8c08640438086 0x16e0f4816306b2 0x38e11c80e30251) (w 0xac431982a30bd9 0x6bc0cd85650286 0x38c11e87970a6e 0x4340ae825301fe))) (q (q (w 0xc11781e903ee 0x1aec31080ad0002 0x9942118996815b 0x414280ad01c7) (w 0x7a40fb804300b6 0x16e4c786da8087 0x2b631681a70419 0x994071805b0471)) (q (w 0x8bc0f481f7021a 0x8e4092800880b7 0x8bc48482830086 0x41c0fa81f704c2) (w 0xa9431040438326 0x10c0b0819301c7 0x9843d080e28087 0x245a07fc1f70326))))) (q (q (q (q (w 0xaec0c0897705aa 0x41c0f481f701fe 0x10e02181930002 0x18f431c83f30c6d) (w 0x6c2c28405054a 0x1be400084a911d2 0x18ec381858081ff 0x3fc28283ab054a)) (q (w 0x133c37c844b1012 0x2340ec80fd005a 0x66c09a813f12ee 0xe9415e82bb063e) (w 0x1bdc12e873f0002 0x10c0f481f7021a 0xb40b082a4805b 0x3fc245862081ff))) (q (q (w 0x4a60b2844481ff 0x10c0f4899f01fd 0xb6021802d00b6 0x22021c7a31005) (w 0x1bec111816900e6 0x87a02dc043021a 0x8dc3dd805b023a 0xb40b586d10086)) (q (w 0x1eec191404384c2 0x64c086405b805a 0xc8207fc25d04ae 0xf1407e885f0056) (w 0x141c25f85610b6a 0x5e40be8503122e 0x95c146879304be 0xb43ff828b04ba)))) (q (q (q (w 0xa940b0804300b6 0x16c07f86210086 0x11ac0738992805b 0x10e28383ab0a2e) (w 0x173a02dc3510219 0x16c11e84a90a2e 0x16c12f81f30b8a 0x140c28383ab0086)) (q (w 0x176c2cf40438dee 0x25c0f9877080b7 0x11ac11c80e70a2e 0x95c11a87350756) (w 0x85408289a30696 0x3fe12b82350db2 0x1a410e84ff0725 0xcd411b80fd00e2))) (q (q (w 0xb6a034c00903d6 0x47c163831b062a 0x1bdc08680ff0242 0xf9c27c41058086) (w 0x5a628284c10287 0x87406c80a501f9 0x29611b816909fe 0x11bc05281ed0285)) (q (w 0x1b640348121020a 0x1fb40e080ff023e 0x1bdc086846b04ae 0x6d447240698086) (w 0x10e318804300d2 0x11ac12086bf0219 0x432034c62101ce 0x7b429040a58dee)))))) (q (q (q (q (q (w 0x18c40b0899281b3 0x281431080690086 0x2042034c6210086 0x3fe0c38069036a) (w 0x1c042e0833f0685 0x63c23985e50bc6 0x18c437c819b0382 0x11c43f683e70086)) (q (w 0x77c4ec821503da 0x3fc11c823711d6 0x61c034404384ae 0x161445889aa80d3) (w 0x174c09381ab06be 0x49c3da86790c3e 0x95c0cd862d0cfa 0x41607381c10386))) (q (q (w 0x53c26380a900f9 0x10c12b8069020a 0x95c15e82570576 0x10c07f80a48087) (w 0x73c09382a48087 0x43402186211022 0x4d432a837880d3 0x1a445282bb018a)) (q (w 0x2424130802d021a 0xb402186a6805b 0x1a637182a4805b 0xb60218621005a) (w 0x1a2052c0e70b95 0xa92034c621114a 0x10c31080690456 0x49c263807c80d3)))) (q (q (q (w 0x95c02180010df2 0x18b2016c069005a 0x9da034c56d07da 0x12ec35e85a90732) (w 0x1f6083810b1432 0xea054c1370e91 0xa2c147873501a6 0x3fe25c829c818b)) (q (w 0x38a082c2c707f1 0x8e2016c043005a 0x6c3b04043845e 0xe2c3aa40e3803a) (w 0x17d42f586010bda 0x50e3458062824f 0x18aa0b0c0690a15 0x15342784169817a))) (q (q (w 0x63e1c483d282d7 0x994021c0430469 0x5640cc41938236 0x7ae12c833483b3) (w 0x1cf20fac5131061 0x146c187420d8a22 0x4a64ac8128843f 0x1eaa111c10b0b61)) (q (w 0x143c1a2422d914a 0x90628e8530845f 0x272212bc51f08ed 0x3b4007425d8a2a) (w 0x3b628a82a6801f 0x20d212fc51309f9 0x147c007426184b6 0x1de403e870e801f))))) (q (q (q (q (w 0x107c1f2407d92d6 0xa0e18a830484d3 0x19ca142c7d106f5 0x188a152c1130816) (w 0x1adc0c742a78e66 0x6aa0c7c6270562 0xb1e1eb83d50762 0x274a16ac7350219)) (q (w 0x72431942ed837e 0xcc07241c98c06 0x1afa019c0cd0192 0x4fc46e40c981ee) (w 0x65c00040f7919a 0x7660ec8720861f 0x3ba18dca050f69 0xa9c318431d8002))) (q (q (w 0x22408180e4863f 0x3c435f831c8113 0x6cc2f7431d81ce 0x6f44a041b38c5a) (w 0x123421e81948643 0x11b409e880c8647 0x4fc2434115822a 0x4041b64335891a)) (q (w 0xd0e4e983e4867f 0x1912067c1f1019d 0xa8e37586150546 0x53e308814f0c1d) (w 0xd1607785d301d5 0x15641a5c2cf0cd1 0x9640f5868e86a3 0x39c26685c286d7)))) (q (q (q (w 0x12f43cf891286db 0xe4e20489f486f3 0xe9630182550c61 0x18a1b6c36d01dd) (w 0x1cc46b80b10c6a 0x270c341407380fe 0xabc1dd83cd035a 0x12bc36385650d3e)) (q (w 0x176433d85370962 0x18b431386bb0c56 0x4dc35580de855f 0x250c0cb80c300fe) (w 0x24dc4de802500c6 0x250c0038025020e 0x2aa1ddc0e7137a 0x2aa1e2c0e7057e))) (q (q (w 0xeea1e2c3c50382 0x94a1ddc3c50212 0x26221eac0e7136e 0x26f414580090e52) (w 0x1cac40488df038a 0xf7e13f81870d32 0xaa422983cf0d3d 0x2bc0468227055a)) (q (w 0x178c01086c70a5e 0x84431180090bc2 0x39c0ef81e903de 0xab604186270d76) (w 0x10dc37884ab0c51 0x18ac1f485e10b56 0x9741a78718879f 0xabc3b982ab0542))))))) (q (q (q (q (q (q (w 0x18c42938a05054e 0x10e41ec82fb11b6 0x16ac38085cd086e 0x1aec2f085e50a6e) (w 0x18ac07389b70c4e 0x18cc2cc862d0406 0xf3c00583d507be 0x51c05d80c30012)) (q (w 0x1664156828b051a 0x39c4db86bb0c5a 0x28341ef862b0c66 0x1cba005c3c507aa) (w 0x9760e285870682 0x1240f789810165 0x36c146871501be 0x20c00581c504ba))) (q (q (w 0xf5450683c501ce 0x61445683a08017 0x26f40868157008e 0xeec1ef80e70016) (w 0xc7c33a400b87aa 0x2bc2548381012e 0x18c435d821d0172 0x27cc085894d0093)) (q (w 0x2bc0468696830b 0x8440f7c623063e 0x240c281df03d2 0x20c50686bb0186) (w 0x7a40f7418593e6 0x614146871503be 0x61604186bb13e6 0x24c40048947015d)))) (q (q (q (w 0x9fc0c3869911be 0x26dc0e28055030a 0x12202ac083141a 0x86414685870042) (w 0x1cac4f98083042a 0x1cac085893b136e 0x1cbc039809e8093 0xb7401387b71402)) (q (w 0x20c1df87e9096a 0x2416e872e80e7 0x1cc28288d70996 0x283404180550092) (w 0x15601088548093 0x26f4086899d0012 0xf540058a0d0092 0x2e07383c50776))) (q (q (w 0x192a024c34d0361 0x1e5c324864712e6 0x1ce35d85370b9a 0x2be05b82170161) (w 0x1d7a0c2c4b90ed1 0x50420241b1805a 0x194208ec11d101a 0x19740f7c657017a)) (q (w 0x5ee0bd8978842f 0xd34449857f115d 0xa864cd8a2a84bb 0x13ba153c4931051) (w 0x14443c442ab8082 0xabe1c48678855b 0x233c08686550add 0x12e43a883c685f7))))) (q (q (q (q (w 0xe8613389be869f 0xeee46284e90599 0x189a088c0210221 0xf1c14943cf805a) (w 0x2aa149c043046a 0xd8405843d5805a 0x5b6233816c86c3 0x1a541efc6b5058d)) (q (w 0xb42e143f3865a 0x17dc05e85f887f3 0x5a60b48628882b 0xa3c17b80bb0751) (w 0x10542fe43a98892 0x18842f081af0b7e 0xfa4291813b032e 0x8ec3b0823d03be))) (q (q (w 0xf3c01686bb0472 0x77c0b4413b87f2 0x8f442c87bb0c5e 0x1aec2f085bf035e) (w 0x10562f78621005a 0xf3c09d811f024a 0x123209dc19307f2 0x119c0be87f507e6)) (q (w 0x14b414688b50516 0x1ec021825b021a 0x1aec09d8019012e 0x64c1fc8003005a) (w 0x4ee0c9841480f7 0x6640cb815703b9 0x22d21f9c02d023e 0xd4c3a7836701ca)))) (q (q (q (w 0x7dc0bd8761051a 0x13941f489991372 0x49443e85230086 0xfcc00081030276) (w 0xf3c016819300f6 0x1ee1fc8003000a 0x47413e85390219 0xb6429183e912f6)) (q (w 0x3960008003005a 0x4762f783a5035d 0xb435d86210002 0x4ee03d83f9079e) (w 0x1ad41e489550c59 0xb435d86950bde 0x12440f987bb03d2 0x65c0cd802d0d76))) (q (q (w 0x25c150417b823e 0x47c0cc815702f6 0xfe41e7807b0276 0x8ec0a0896e80f7) (w 0xcb433c413b8472 0xb435d84410656 0x40f9852307f2 0x5ee03d82d9135e)) (q (w 0xc442238481068d 0x1eea11dc32705d6 0x12340ea827d06ae 0x1e5a0eac02d0836) (w 0x75437982eb874a 0x40f9802d0d76 0x8e413e813a83ab 0x10ec0ea413b805a)))))) (q (q (q (q (q (w 0x2340bd823b0656 0x41fc83cf0276 0xb6448e887d135e 0x148c1ec807b024a) (w 0x8f437987968277 0x21f409d8043082e 0xf3c01686bb024a 0x4ee03d89af07f2)) (q (w 0x8f431081af0bdd 0xb435d804302f7 0x96c426810c835f 0x5ea0eac19312f6) (w 0x1ea20bdc02d0d76 0x25f40f4892b121e 0x7541f3817b0f76 0x1aec08e417b835e))) (q (q (w 0x409d817b005a 0xfe403d89af0c42 0x11044bc407b879e 0x166a071c0e30656) (w 0xcb41a083d700d2 0xf540f983e501c6 0x7dc000823d139e 0xf3c01686bb12f6)) (q (w 0x1a6310807b000a 0xcb41ea81f30cf1 0x103a071c02d0d76 0x137c32e817506ba) (w 0x138425687410f2e 0x1734285856d04aa 0x19e43b8830b0a6e 0xb435d83cf0c62)))) (q (q (q (w 0x95c1998176823b 0x18341d689f90e26 0x1dc4185811d0c1e 0x14dc2d983cf0cf2) (w 0x7cc1ea802d0d76 0x182412a8256823b 0x7cc08e86530ca2 0x1a431083cf07aa)) (q (w 0x7cc29b877e80d3 0x180c01686bb07aa 0x38c0348631079e 0x246c07140698002) (w 0xbaa071c07b00d2 0x8d208ec6bb034e 0x219c086896f1262 0xf5408e862d13ee))) (q (q (w 0x38c19580e50882 0x49416c891b0a46 0xf3c016862100d2 0x25bc11a406980f6) (w 0xf3c1ea8797047a 0x1aec0cb819b142a 0x1a408f85a3005a 0x96411940e380f6)) (q (w 0x38c04b809112de 0x6642d18197142a 0x1a603d8069023e 0x2d407a806d09dd) (w 0xe643a540e3816e 0x1ec01080e30736 0x25c11b80030dca 0xea071c06904ce))))) (q (q (q (q (w 0x24ac0b683050536 0x1a2c50c832b0db6 0xee00a83e70006 0x39636d84c50f4d) (w 0x3941a089650ced 0x25f40f480150076 0x25ec02185b90f32 0x1a40c9807b005a)) (q (w 0x57c1d4403b81c6 0x77c1f682170cba 0x15b4391858d07ce 0x1aec2f085bf0a16) (w 0x39631081f7005a 0xc1433b80170655 0x286448789650596 0x7dc1f380e50682))) (q (q (w 0xf5400183cf005a 0x43411e807b01c6 0x1a40c9803b04b6 0x72c4b1872c802f) (w 0xb435d816081cb 0x1ec07283cf023b 0x8f412d810d002e 0xf5431081930076)) (q (w 0x58200bc06901c6 0x21f40218417047a 0x1aec1ea8017024a 0x38c03483cf005a) (w 0xf5424840178c42 0x47c0cb80430336 0x1aec03480e3002e 0x43200bc3cf005a)))) (q (q (q (w 0x47c0018017124e 0x187c15186d48077 0x1a43cd835e80d3 0x1ee35d81270546) (w 0x7942de82310095 0x26840818a3700f6 0x6fc34985a30f32 0xb401d813f027a)) (q (w 0x5c4938005079e 0x47c0cb819b0006 0x208c11a403b87aa 0x1ee08f803b04b6) (w 0x38e02c805701b5 0x110419285230f61 0xb40ee80e30656 0x1e6408481970332))) (q (q (w 0x47c12d82350426 0x232c1e3820481c7 0x854493802d01c6 0x1c8451b82350426) (w 0xc01d825b023e 0x68c03440e3802e 0x66c1e7807b01c6 0x47c00b83d5032e)) (q (w 0x8d40f682150526 0x47c002803b04b6 0x18ca01dc11f0742 0x170c312807b8ede) (w 0x38e246819b12ca 0x1882072c03b0001 0x189208ec23d023a 0x153c317411f802e)))))))) (q (q (q (q (q (q (q (w 0x1dc41d589e91126 0x1034367833a824f 0xe040d5838b029e 0x22444c4413b89aa) (w 0x43419d862b0cee 0x8544b3814702a2 0x46c00a87a7031a 0x17bc0468239021e)) (q (w 0xf24093832d0756 0x160c09d86790ee2 0x1aec28585510d6a 0x18b44f481a70f76) (w 0xf3c310802d0e46 0x47c072803b002e 0x47601d83cf023a 0x18ca093c41710f9))) (q (q (w 0x12d4284413b83ea 0x4ec1f7846509ce 0x66c316810d0c4a 0x96c132879707da) (w 0xec31083cf047a 0xb435d850b0ada 0x1aec33c413b802e 0xcb41ea8381005a)) (q (w 0xe7c16583050656 0x49448e841d0f1a 0x49c21a82d90006 0xf7c2dd414f90fa) (w 0x102435d81a708fe 0xec31083cf10fa 0x18b4072802d0156 0x546093814f0d9e)))) (q (q (q (w 0x10240a8823d0481 0x69c07283d510fa 0x54601d8621079e 0x49411a849f09dd) (w 0x2b20a7c14f0a46 0xcac18283131122 0x2474204802d0d76 0x1c0443e82d9024a)) (q (w 0x53c11e83ed0ad2 0xc1e78151065a 0x3941ea803b0c42 0x2b6093862d024e) (w 0x49631681a70d11 0x11542d782510c05 0x199c23d8295061a 0x8242b685b3023e))) (q (q (w 0x27e428585370f2e 0x148c1f48431034e 0x2ac01d8621024a 0x10241e780ad01ca) (w 0xb435d812710fa 0x38a056c1270c5a 0x205403440e38506 0x5fc16680e10976)) (q (w 0x123434381030336 0x38c17f845b10ce 0xc00283cf005a 0x5c51b80e507aa) (w 0x1eba070c7bb03da 0x7b408680e108ca 0x6243a140e18f76 0x1ee312863300f6))))) (q (q (q (q (w 0xacc10083c70e6a 0x141e7811b01c2 0xf5401d8621002e 0xcac3dd81df01ca) (w 0xa4c03d40e38f32 0x5c00283cf0566 0x3941ea803b0c42 0x1a203dc7bb03be)) (q (w 0xc540cd83c30112 0xe040a289a10976 0x108c37a83350b7a 0x38408387770b2a) (w 0x8e4009807b113a 0xb43cc832b01c6 0xf5400283cf002e 0xf5409d406981ca))) (q (q (w 0x692034c06901ca 0xe2c0d585eb0532 0x1aec1c083ef06ee 0xf5433c8341005a) (w 0xf3c01d80e50c42 0x1aec034832d002e 0xee056811d005a 0xee01d80e507a9)) (q (w 0xbc2034c2591485 0x1a2c04280b106d2 0x17642a804700ba 0x7c04282d70739) (w 0x43408d86b31086 0x84129806900ba 0xec01680e707f2 0xd9c1b0401f812e)))) (q (q (q (w 0x1a6001852880bb 0x1f0a00fc01f07a9 0x7dc3b589cf00f2 0x21618188b280f7) (w 0x97a044c0030ab9 0x25e3b787b508ea 0x11ca056c1090ead 0x1adc0fa40b18252)) (q (w 0x108c39284f081c3 0x3960f689ce81c7 0x1e2a081c17d0d45 0x1724259411b8a22) (w 0x10dc3a181ad092a 0x26ac2d6844d03c2 0xa642ec850b0a6a 0x1254438847a823b))) (q (q (w 0x78421b8743023a 0x14d44d585ad0e02 0xa642ec835d0a16 0x476226825f0616) (w 0xc2c08e82e30299 0x158c229847b0486 0x142c2b689ab0e02 0x97c14c85d906ba)) (q (w 0x594058411d889a 0x47e4f687928163 0x251441d80c50ea5 0x2782062c02d02ca) (w 0x5943c0412584da 0x4ee10886c0824f 0x1c0cb8121013d 0xe3c28c414592a2)))))) (q (q (q (q (q (w 0x7b44aa414d84aa 0x1a520a7c98d0dba 0x1f6c0fa41518696 0x484021415f8532) (w 0x5b648e862e82c3 0x5d61d683af0ae1 0x5de0e880f10af5 0x5ee2d985910b39)) (q (w 0x4320bfc88b1275 0x2a409b82890efa 0xaec0cf8195032e 0x233c260893c8153) (w 0x70c0dd81b5021a 0x16d41a340a98152 0x5940cc83fb0656 0x34c062843b07ce))) (q (q (w 0x141449d845d1186 0x1d4c0e080a90a06 0x3160e181bb021a 0x14dc2f7817b0c59) (w 0x39c06284c70df2 0x6ec0e0810d0ea6 0x20fa062c19b0386 0xedc07e885f11c6)) (q (w 0x1c544f180d30b6a 0x1ac415f892f021a 0x5fc0b1875d0576 0xb4336871f02ca) (w 0x31605480c50576 0x2a406281570ed9 0x21ac30140a9805a 0x1e4c073820b053e)))) (q (q (q (w 0x245c13985070756 0x5e415d810b02fa 0x1c2a062c02d0eda 0xb435481790972) (w 0xafc3b1875e82c7 0x5e6085802d057a 0x141c44881d70e15 0x20bdc107005a)) (q (w 0x34c07e41898152 0xaec47d81c702f6 0x58c14781790152 0x17a0bdc0c50312) (w 0x16d442f802b025e 0x1ebc0c183ab056e 0x224414f80d301fa 0x41c085827b114a))) (q (q (w 0x5e4073817b051e 0xb4062818902c6 0x219421e82fa8057 0x12e43d7893b060e) (w 0x1dc2062c8a50056 0x22942788381053e 0x15bc09f813d0756 0x1e4c073802b021a)) (q (w 0x4be062802d1076 0x8441e34163898e 0x21a097c163025e 0x872035c37100d6) (w 0x73407e408784d6 0x1ac043810d0ade 0xa34145811f01a6 0x1ae0158163025e))))) (q (q (q (q (w 0x180c316838b05f9 0x39c283844b0bde 0xb441b883b0f26 0x7340cd80c5114a) (w 0x1ac41b810d0ade 0xa94314406b8056 0x188c31686310df2 0x1ac05486210c06)) (q (w 0xeac50d4087805a 0x1be4282877b0176 0x88c10c82110e2a 0x2a401682bd0ebe) (w 0x23c31f40fd80d6 0xb4335411f8c1a 0x102440c85ee825f 0x188408985170ce6))) (q (q (w 0x4320b1c0a9010e 0x206415d81410446 0x58c2fb417983a6 0xac05481790bfe) (w 0xf5a0b1c08700d6 0x14fc35a80a300a6 0x1c4412582290ab2 0x58c31481130dc6)) (q (w 0x21c31080e70056 0x2a403581f301fa 0x188a029c603025e 0x14e0298087805a) (w 0x19ba051c51707ad 0x100a089c9db06fa 0x77c24f822706a2 0x8f4337893b02fe)))) (q (q (q (w 0x10f40a88400825f 0x4bc48f871f0eba 0x4dc0a081130df2 0xb40e682bb047a) (w 0x1be427a8612825f 0x4343c2862f01f2 0x39c0f9866b025e 0x2a40358053010e)) (q (w 0xaea07cc02b005a 0x43407c81d30446 0x2a40f9866b025e 0x14c016806b0056) (w 0x1cdc2c040f9810e 0x180c37187110092 0x7cc07380870056 0x1263c2862f00d6))) (q (q (w 0xaec11e81370225 0x12408681cf0836 0x14c043802b0152 0xb4335806b03e6) (w 0x18c433f89a48057 0x1ac0f980f901ce 0x1042015c0fd0056 0x126314862d02aa)) (q (w 0xae05480010055 0x8aa029c0ff0c5d 0x1b8c14f86bb114a 0x116022862e80d7) (w 0x142a043c2ab0c5d 0x3e62ad80a980d6 0x1e7207ec8790c5d 0x28aa07fc6270366))))))) (q (q (q (q (q (q (w 0x56c4d84113942a 0xd3c0008276825f 0x140c0c084690e2e 0x316062810d0a0a) (w 0x188c33587b30d2d 0x407381f703be 0x50600080ab00d6 0x1b3435f89490219)) (q (w 0x5561e280ee82a3 0x54607381510155 0x56e412819f1141 0x56c0b1c00b0b85) (w 0x39c0f8814102a2 0x1e940e080ea8283 0x5540738163104a 0x56e00080aa82a3))) (q (q (w 0x56c0a4831d0cdd 0x5060a081510002 0x5460a4817701dd 0x2ac000815b81ce) (w 0x56c05541638002 0x1b740f689bc82b7 0x22ec3a14177931a 0x2364016862703be)) (q (w 0x5dc1f2879f137a 0x58c0a086330c4a 0xb42e1815b04ce 0xdb418e810c82f3) (w 0x170c0bdc0eb068a 0x704412417f82c6 0x188c08e862c8307 0x189c31586330c4a)))) (q (q (q (w 0x66c0e289bd0406 0x60c0bc814109aa 0x39c0b1815b02fe 0xec412f411d80d6) (w 0x50431286330b32 0x56c0bf81830c4e 0x4320c4c0e702c6 0x177c2518a19097a)) (q (w 0x6540a3874303be 0x62403e857307ca 0x5e431386330c4a 0x56c0bf81830282) (w 0x1f608e80e702c6 0x4aa08ec10f03b1 0x113c3c441118222 0xde20a0c06b076a))) (q (q (w 0x7b4317415b87c6 0x5e60f8862e82c7 0x18ba0bfc4bd0c5d 0x128431741898982) (w 0x64e1f1862e831b 0xfa20d2c69d0c5d 0x127c31741a78926 0x6b603582b48357)) (q (w 0xf4a0d7c06b07ad 0x12e431741b380d6 0x71e03584da836b 0x11f20e7c49306a9) (w 0x1ac27b41d180d6 0x75e035847a83ab 0x18ba0f0c06b07a1 0x7e431741e58976))))) (q (q (q (q (w 0x7b603582b083d3 0xf9a0f8c6c90c5d 0x1ac3b841f58926 0x7e6035869683ef) (w 0x19d2100c06b0a6d 0x1ac2f1420380d6 0x82603585e0840b 0x1792105c06b0d29)) (q (w 0x177c317421180d6 0x85e035835a8427 0x18ba10cc59f0c5d 0x1ac33c421d917e) (w 0x89e46a862e8447 0x18ba115c06b1079 0x134c317409d813a 0x8ce03587b48463))) (q (q (w 0x18ba11dc9790c5d 0x26843174241901a 0x946428862e8487 0x177212dc7fb0c5d) (w 0x2244317425f80d6 0x9de367862e84d7 0xc2213dc4e30c5d 0x1ac513427d80d6)) (q (w 0xa26249883a8507 0x18ba020c0410c5d 0x1ac0fe40cb8196 0x3a6074862e83fb) (w 0x18ba146c4930939 0x1ac332407780ee 0xa562f8862e8527 0x18ba14fc06b0c9d)))) (q (q (q (w 0x223431742a58bce 0xac603587728557 0x18ba15ac8970c5d 0x1ac3e742b78caa) (w 0xbae035879685af 0x18ba178c9070c5d 0x129c31742fb8dc2 0xa1e035828685fb)) (q (w 0x1d9a183c4a50c5d 0x1ac163430980d6 0x16e02d862e858f 0x212a0c7c06b031d) (w 0x21dc317430d80d6 0xc4e451862e8623 0x18ba067c0cf0c5d 0x1ac18d4185830a))) (q (q (w 0x45608a862e8637 0x18ba18ec34f0c5d 0xeec31740e581ca 0x25e0358096866b) (w 0xaca0ffc06b03fd 0x1ec31742b38926 0x53e0a7862e80f7 0x57a157c06b055d)) (q (w 0x62c317406b80d6 0x36606c862e82bf 0x18ba062c0c50c5d 0x1f4317417782ee) (w 0x56e0ad862e80fb 0xa3a0c5c5f30be9 0x175a19dc2270c0a 0x102c34043478402)))))) (q (q (q (q (q (w 0x98608482608697 0x7da1a7c33313b9 0x154c10243518766 0x2ca1abc89306ab) (w 0x1ac415c435b8d62 0xd760ef8a108573 0x2c21afc19300b5 0x136410b43618326)) (q (w 0x8cc15681f70666 0x28d2156c2010bae 0xab40e882e30266 0x97c175821f03ae) (w 0x842099c2010b66 0x27942e141d78b4e 0xfc2108c0e70dce 0xecc30e41d783ae))) (q (q (w 0x65210fc233055e 0xd142e1415982b2 0xab6465800084bf 0xb943828a010222) (w 0x115c2328305021a 0x1fc1df82dd000e 0x1fa421283c1004e 0x13ec37f810c8223)) (q (w 0x1cb424386870396 0x39c21281110e8a 0xefc2e182dd0fd2 0xd6a088c0ab00fe) (w 0x12c03f80db00e2 0x44410887f301de 0x12e00380e70782 0xb74166802700c9)))) (q (q (q (w 0xc64246406583a6 0x2842038c1d308c6 0xac312838904ba 0xdbc1ad808d11d2) (w 0x524032808106c6 0x1c402687110c26 0x12c12980eb0422 0xeac0738005000e)) (q (w 0x74c15c81488097 0x94c10880e701d6 0xbd400d809e809b 0x2032c6ff0906) (w 0x26a405585c3038a 0xefc1e082cd05de 0x16da038c04d0b86 0x259450080af00ca))) (q (q (w 0xb74013807100c6 0x12c07385c30156 0x1341df83c1059a 0xae42e985d4804f) (w 0x39c01380a50422 0x12a44794027809a 0x170407382bf053a 0x9c0168623040a)) (q (w 0x13620e82fa8097 0x434078867f0a85 0x18e139826f0c62 0xafc03180530361) (w 0x189402580cb057a 0xac01383ab01ce 0x14e1c480ec8097 0x14c31882ab0f91))))) (q (q (q (q (w 0x18a407382bd047a 0x5ea031c62d0986 0x39c3108065936e 0x1f4c000860280e3) (w 0x82c2c18187069a 0x9c025806300e2 0x524055802d0c46 0x22c0378708804f)) (q (w 0x12e1b9821b00da 0x42031c4a906b9 0x5d42a38011869a 0x1cbc018806080db) (w 0x23841124031838a 0x1cec14382a9028e 0x8242af82050a5e 0x5940d3406f83ce))) (q (q (w 0x1fe36280a280e3 0x12aa040c37f0415 0x1932038c77500e2 0x1a7a045c2a30ba2) (w 0xec0f940a3868e 0xdea052c00900a2 0xa6435c40af86aa 0x18941428633140a)) (q (w 0xec00b8631074a 0x1a6c04c8603014a 0xb43138349011a 0x2ba01dc075124a) (w 0x1e5404cc6310712 0x231c1a983650076 0xee03a8349011a 0x18c2052c68b0655)))) (q (q (q (w 0x166409940af8f2a 0x36e313862d0c66 0x190a076c3890cc5 0xdea045c08b0546) (w 0x3aa03fc38900fe 0x1c1c19540df81be 0x10412f804881e3 0x10a40cd8441008a)) (q (w 0x76c4a98199128e 0x3c4182816d0002 0x6c00c80030136 0x73c463803b013e) (w 0xd4c1b282cb0592 0x21c3ac404980ea 0x5b419584410fde 0x18c2043c01b0032))) (q (q (w 0x39c06f407f80fe 0x3c61f282fc81bf 0x6fc2428091080a 0x44a981990e42) (w 0x6400183050656 0xcb40fd41118036 0x66c0e180870c4e 0x189406f89530332)) (q (w 0x18cc0008947019a 0x26c02481110e62 0xec04f80190006 0xb240e78925118e) (w 0xd4c1b283670596 0x64156404980ea 0xc0788720810f 0x18c41c486d481bf))))))))) (q (q (q (q (q (q (q (q (w 0x3d430f86270116 0x10439a80b901ce 0x94a045c15f0426 0x15c02c807f01ba) (w 0x22c220832b065a 0x26f40af81c10336 0x37c4a380cd0002 0x26f40af842f080a)) (q (w 0x44a983210332 0xd9c1b28049010e 0x24941a981cf0592 0x6400d8013118e) (w 0x23404f809b0006 0x4e01d80750692 0x6e502822f0c65 0xc0401b8a3b0599))) (q (q (w 0xd4a01bc68b014a 0x324086403b8596 0x18c41d5826a8093 0x19fc18d82af0466) (w 0x43c07c822480af 0x55c14581df0322 0x70415d823d0f92 0xc6a02cc02d0c46)) (q (w 0x1f2436c802b0cfe 0x16602c8155033e 0x19fc01583bd0c65 0xaf436c81c101ce) (w 0x9cc4e886130576 0x162a02cc62500b2 0xd2412840758016 0x281203fc2d70562)))) (q (q (q (w 0x2ec03f83ab106e 0x24ac07b810c80ff 0x64c1b0816504b6 0x22e10e8218810f) (w 0x84c04dc1e90011 0x32603b80c6814b 0xd601c8035049d 0x7e41ab84a9102d)) (q (w 0x26b40954039861a 0x54c31140cd8d1a 0x1734013802d0e36 0xe5410081f70c4e) (w 0xeac318860303e6 0x3761cb81f6804f 0x7da06fc54d0485 0x3ba078c1b5109e))) (q (q (w 0x39c13882c1039a 0x4fc18740ef8156 0x9d408381f109e2 0x940a140f781de) (w 0x4073836d037a 0x3be07780f70732 0x198206fc27501bd 0x6bc2c781f70936)) (q (w 0x36a07bc2010b22 0x6fc0dd819b01de 0x208418b805e81f3 0xe6c1cc868b05b6) (w 0xc842a684f100bf 0x44e98275004a 0x3dc1c0816a804b 0x37c07c8573004a))))) (q (q (q (q (w 0x96000827501de 0xe0402f853d01ed 0x13c41218139022e 0x3bc083854d032e) (w 0x4012827b04ea 0x13c41c080f680bf 0x6fc0de813f056e 0x4012827b00be)) (q (w 0x15a012c27501de 0x914077856f039a 0x3a4134824280af 0xe7c1b4886880bf) (w 0x4dc0c285410502 0xbc202fc02500be 0x17c1f240df843a 0x9aa02fc18501be))) (q (q (w 0x8a2074c18506d2 0x14bc30c863f023e 0x3de31382050e4e 0x1884491843d0a05) (w 0x90c11e826501ee 0xcd4074839f05de 0x150406f805f0a02 0x940778185036a)) (q (w 0xe042c7405f80ae 0x3a602f863301de 0x75207bc05f0c65 0xec410680f98b26) (w 0x17a40a08574820f 0x181c30681f70826 0x1da4254812d02e6 0x112c07c41118762)))) (q (q (q (w 0x38c1968489058e 0x79425483b10222 0x15c02f80e90ed2 0x9607b80ef004a) (w 0x198407682570c99 0x280c1068a39048e 0x9410586b50712 0xb84197821680af)) (q (w 0x197c08d858f089a 0x15c3318a070cb2 0x944d682090d8e 0x17ec079843280af) (w 0x17e32f86490c7e 0x4a4071c9ad0219 0x21cc19840e985fa 0x1aa418e83e505de))) (q (q (w 0x9ac02d824304ee 0x218c178405b836a 0x3be0ab829e81db 0xcea079c0fb0305) (w 0x3b2002c0050186 0x1f61f2807d01be 0x18e101806303f1 0xf9200ec01d0655)) (q (w 0x63c31840df8646 0x19fc11940ed863e 0x18cc035863081ef 0x13e437481f480d7) (w 0xfc0ee40f982ce 0x281201fc1670aee 0x23aa07dc3ab0a0e 0x1fa406841118276)))))) (q (q (q (q (q (w 0x45e0dc87f481a3 0x146208dc92d025d 0x95406e811f8756 0x4a63a3823881bb) (w 0x12dc126820f03d9 0xc8402a810c825b 0x94c2e18009137a 0x3aa02ac00101ce)) (q (w 0x39c15f81c113a2 0x65c3c7819881d7 0x5e00b8068825f 0x4ce09a813f0809) (w 0x155a09ac7150e19 0x224a09bc165024e 0x4e610585830346 0x189c0e480270299))) (q (q (w 0x224a013c02d0c62 0x9c10585830cd6 0x23c44940278346 0x9c055802d0c46) (w 0x9e10585830346 0x722047c11f03ed 0x68c318862701ba 0x38410640dd805a)) (q (w 0x15b40cd81ac81c3 0xb405580dc823f 0x4ee125862281bb 0xdec1a480630c45) (w 0x82c2c181a30cd6 0x18c406e80270276 0x79419c40278c06 0x376401804280c7)))) (q (q (q (w 0x55c2a481a50515 0x225416f806c8277 0x82c0fb82230b06 0x68c09fc3eb00db) (w 0x1bb4130810c8283 0x7fc41681df0142 0x171c103812d0dde 0xebc44a82d1058a)) (q (w 0x15942df83ab075a 0x23433586330b06 0x82c100820903ee 0x13540d183570b1e) (w 0x189c1a68629004e 0x68c07840a18282 0x163c319802701e3 0x28605580a10346))) (q (q (w 0x3c4016866b0271 0xb6050819d004e 0x39c0508151004d 0x4ba013c603005a) (w 0x409088eb0222 0x1b0c09f402d804e 0x2ae17c83a28143 0x263402180950565)) (q (w 0x99c090802d0f2a 0xa2a016c0270002 0x10e31281870d32 0x1b4c086899d0011) (w 0x13bc254801b1426 0x105c114862d047a 0x18ac20383fd021e 0x18940388043034e))))) (q (q (q (q (w 0xe416781df03ce 0xd34054855b0102 0x9f200dc0271112 0xf742d082c5009e) (w 0x1c610485bf00ce 0x77c11e87d903fd 0x1c431280430612 0x8042b283eb0862)) (q (w 0x151408e810c8087 0x12a4277823d04da 0x8242df862511e6 0x9c44480a90ab6) (w 0x1fe03f813480e3 0x1fc08681570511 0x6c049804300e2 0xe1c444802d0c46))) (q (q (w 0x189c03683810706 0x2841f580270002 0xb61368a448037 0x2440d380f906d5) (w 0x1ba42d1819705ce 0x10e01381210ad6 0x19c47b840907fd 0x10c311831f0342)) (q (w 0x1d431285c30c62 0x10e01380010c4e 0x270402880830069 0x99c09086e911d6) (w 0x2ac2ba4035804e 0x8fc25b4071879a 0x78408783b10a8a 0xb3c16182df080e)))) (q (q (q (w 0xf7403888950022 0x14ac2d085c70af2 0xe4049804f0a4a 0x79c05f80c107b2) (w 0x188c037806711e6 0x189402184d5006a 0x156c1a6862700ea 0x17342c1858d0b7e)) (q (w 0x82c10480a90b22 0xfac01380010402 0x4600d85c304a6 0x271200dc9bd032d) (w 0x99c0b040358186 0x2304194843e8087 0x7141a082ad0e5a 0x1322027c0270002))) (q (q (w 0x9b409284ef0842 0x9c2998821021a 0x2341a6809880df 0x16d437f8083016a) (w 0x1d64442810d05e6 0x140411683910d5a 0xb4c22b86af064e 0x400881f512b6)) (q (w 0xb4c0378a09004e 0x400881f512b6 0x98c1464071804e 0x38c0868075804e) (w 0x20627c802706d6 0x18c418f82570c59 0x20436180918c4e 0x440fa80710236))))))) (q (q (q (q (q (q (w 0x1c72049c0270002 0xc3425484ef0ed2 0xd34040862303ce 0x440fa80710236) (w 0x18ca04cc0270002 0x18b404bca05012e 0xbfc221845d0c4e 0x1c431280991042)) (q (w 0x24c013801103ea 0x19c401080d68127 0x1e040ee80cd0a0a 0x6541938109051e) (w 0x5944a280e30162 0x1c408d80810126 0x440fa80270002 0x408188e68043))) (q (q (w 0xe4c1924071804e 0x24e013826709e2 0xe041ba87d50f29 0x135c1754099804e) (w 0x340ff86810336 0x43c2168a071406 0x148409482d503be 0xd5c04682050b4a)) (q (w 0x18a436181f70756 0x44013800100ea 0x1bbc04c40a18042 0x8242df83810126) (w 0x32049c2050b4a 0x43c04cc4090d02 0x148409483e105aa 0xd5c0fb808d0756)))) (q (q (q (w 0x169408680a10126 0x403a8629040a 0x2860088021004e 0x1c2055c0110c51) (w 0x203c24b40718022 0xd3431583db0d02 0x8142d282090b7e 0x9c13389c1021e)) (q (w 0x28401080710216 0x257c00440718156 0xe24318814b0f2a 0x9c15080950702) (w 0x5c150808d06ae 0x445680270002 0x5e0108071004e 0xa9c0cb848505b5))) (q (q (w 0xbc1f7812b09e2 0xf41c086c30296 0x9c00080111192 0x2252017c0170006) (w 0xf4017822309ba 0x9c00080031192 0x441058583002e 0x9c46480008007)) (q (w 0xbe010816f0022 0x2dc05a80830201 0x4344ea801504da 0x6540e2802f0e42) (w 0x41c086c30296 0xc0b78017004e 0x5c46440158042 0x84001816f0022))))) (q (q (q (q (w 0x121a017c0270002 0xc1418a85070132 0xbc390810f003a 0x88c31483ab065a) (w 0x1694001801503ee 0x440138001040a 0x3ec11940038042 0x196c0be848d065a)) (q (w 0x9c00080030372 0x18c403f80a68007 0x5601383810712 0x281411085190e21) (w 0xeac313862302d2 0x22b400a835703ee 0xc00b80270002 0x8400882090b7e))) (q (q (w 0x5616281308007 0x43431480930d85 0x9c00080750022 0xd2c00640178042) (w 0x43c0f78471140e 0x4a40ef821505aa 0x7dc04683ab0a42 0x43412c801706ae)) (q (w 0x403a82050b4a 0x8242df8629004e 0x3600880210006 0x102408786ef03ad) (w 0x1b0c13384f11382 0x8431480270702 0x5e006810b0022 0xd341ed84a90455)))) (q (q (q (w 0xeac50386590a0a 0x1a1400a834a803b 0x18ac1d6833300a6 0xc2c10285a50c5a) (w 0x7fa00ac1f70446 0x11c436584a903be 0x5400e802f84ce 0x5c1ab81f7011a)) (q (w 0x4314800d02e2 0x440108003004e 0x99c03f80dc801b 0xd5c1c083890c62) (w 0x9c00082a1011a 0x7fc0ef8800802f 0x99c3ca86fd0952 0x9c1c083890c62))) (q (q (w 0x540178630803b 0x741ab808d00da 0x4006801702e2 0x360108003004e) (w 0x188c37780670c49 0x4410485bf0c52 0x43200ac00d0042 0x13bc3b4823d01de)) (q (w 0xd3403f822b0952 0xe2431386ef0c62 0x159401380010702 0x8431480150402) (w 0xd3c0d640158022 0x5a41d681e30442 0x88c31386230c5a 0x159400a835703ee)))))) (q (q (q (q (q (w 0xc10485bf0402 0xe00680210022 0x4040895b0235 0x3600881f5004e) (w 0x15f4018800702dd 0x1e01388c10682 0x9c1c08389015d 0x44c003862c802b)) (q (w 0x8dc318823d00a6 0x541ab808d0d96 0x8ac0ef85a30952 0x170c1a680bd07b6) (w 0x34315862904a6 0x9c00082090b7e 0x3600180e70022 0x1184169806f009d))) (q (q (w 0x14a00ac0270002 0x43200bc631063e 0x76013802d0ed2 0x225434582ff0f59) (w 0x861c083991042 0xe4254808d0039 0x761a681e711e6 0x74312813701c5)) (q (w 0x5431680170042 0x18a412985c308c2 0x39c0fa80270002 0x160c001800d0c46) (w 0x4410485bf0416 0x19c0058624802b 0x431485c307b6 0x18ac0068623004e)))) (q (q (q (w 0x8242df8003002a 0x39c03240038022 0xac2005c0270002 0x184c1a689a70766) (w 0x400189d10c4a 0x3ac001400d804e 0x2822008c0270002 0x9fc013800100b2)) (q (w 0x44001800d0056 0x9640b182348007 0x3600180270242 0x9c136817f0b51) (w 0x4bc0a740118006 0x92200ac1210006 0x26c1184017882e 0x6e41f2806902b2))) (q (q (w 0xd6408686a51252 0x1a840ec401d8006 0x4090800d021a 0x163c0fe4021804e) (w 0xbe0dc848c805b 0xc4c0c4835f0195 0x45c08640318006 0x5c086403985da)) (q (w 0x4600180250022 0x2b407a80370e41 0x13b41fa83f7032e 0x9b40ad83990116) (w 0xc008815f02fe 0x13200bc0270002 0x9ac14d87e91042 0x11201bc003004e))))) (q (q (q (q (w 0x117c1f2802f00c6 0x40dc865b070a 0x102017c003004e 0x16c0da82ab07ca) (w 0x624476403d8006 0xe3401f8a110066 0x21418181671182 0x20c1b5801307ca)) (q (w 0x7ac06c816301ca 0xce00180270216 0x1841f280a50d15 0x26f4023846102b2) (w 0x168c0108033021a 0x94c0738001003e 0x7e01385c30006 0x9c000804f000d))) (q (q (w 0xce14c80a2800f 0x1a2c21581c501bd 0xe6c1cc808b09da 0x9c0af817f04da) (w 0x3b201fc003004a 0x10631382970766 0x6cc247811f0b35 0x3441d58419067a)) (q (w 0x18cc02086130626 0x3418f809101c2 0x189c01380010006 0x142023c6310712) (w 0x104149819b028a 0x184c4d382970fca 0xe2431380270002 0x19fc15740418c62)))) (q (q (q (w 0x8400a826302ee 0xc31880270002 0x38401c8632802b 0x10400a831f0122) (w 0x189c0138001008e 0x5631883890c4a 0x12a40c481070c65 0xf940428a110896)) (q (w 0x58c072836b0026 0xc01381eb01b2 0xb6016862c8043 0x18a401680210039) (w 0x7600186310712 0xc7c070808f0c65 0x9c0008015003a 0x18c41c486250c4e))) (q (q (w 0x18cc5028032802b 0x432010c627003b 0x1140ca83430d52 0x130c0108031137a) (w 0x80c31484a9132a 0xc7c003862d00a6 0x39c12985c3003e 0x43188389002a)) (q (w 0x1e3128003004e 0x189c00b800f0c25 0x1c008862d0c4a 0x7200ac0270002) (w 0x4340078613006e 0x444ca862d002a 0x189431380270002 0x3e0018007004a)))))))) (q (q (q (q (q (q (w 0x18cc06f819b1091 0x13b421587110672 0xe041cd83990116 0x42c0af817f04da) (w 0xc01284d5004e 0x1b1c1c0806a8023 0x2a433d858f0ada 0x99c02d8633140a)) (q (w 0x189c008810d09aa 0xc01280270002 0x18b401e8096802b 0x440868015005e) (w 0x189c0138001001e 0xc00380250c4a 0x15f4230807c8023 0x170c007803f021a))) (q (q (w 0x9400880e704a6 0xc0138001000e 0x184c1c48350800f 0x9c00089d10c62) (w 0x122007c0070016 0x3da008c0270ba6 0x4430983b30db2 0x3c13980f3004a)) (q (w 0x400180070016 0x4bc1204007804e 0x360018121001a 0xc0c483070a09) (w 0x46456810c801f 0x7da00ac2ed001e 0x94c51140178d86 0x9c0008007002a)))) (q (q (q (w 0x1c0078a22802b 0xee4080850c803b 0xa9404f8a15053a 0x55c3ba88df032a) (w 0x340438279021a 0x9c0008003000e 0x9c00d8000803f 0xf2c1e484588037)) (q (w 0x87c00b85910c36 0x6c12980150402 0x7401380010232 0x7c511401b84a6) (w 0x94c00a801d0036 0x16442aa83a6802b 0x190200dc6c30366 0x71c12385cd13de))) (q (q (w 0x6c50383890f7a 0xc1401d8a110952 0x10242e1832b05ee 0x10140e28483090a) (w 0x2ec16c89510246 0x64c1528a0d052a 0x5e401a800f0c4e 0x54003800d05fa)) (q (w 0x9c000800305da 0x400382ed0022 0x414217400d804e 0xb6409184050352) (w 0x21c0848a0d052a 0x1dd414a400f8006 0xc086801182ae 0x4cc4a0400f801e))))) (q (q (q (q (w 0x34007829505b2 0x9c0008003002a 0x274463400d800e 0x1c128815f02fe) (w 0x3e013800d0006 0xc01281b50189 0x6e0d5828a802b 0x7e0ab800309d6)) (q (w 0xa7c11e801b09d9 0xe040d9859b0ada 0x94c09d83f7003e 0x4340ab87750c4e) (w 0x5430f8003004a 0x9c0008043001e 0xc4200dc007001a 0x9c04f856700ba))) (q (q (w 0x1dc07e401f8006 0x139c04540218006 0x404014801f067e 0x4340ab8021013e) (w 0x9c0008003004a 0x6c40f8a15000e 0x3c08681570eea 0x9c00380010086)) (q (w 0x3e001800d004a 0x94401a88c702bd 0x200dc003004e 0x6c08680270022) (w 0x340128007001e 0x28ac044400d8006 0x284403c8013018e 0x5e41f281270522)))) (q (q (q (w 0x9c084810b05fa 0xc11d400f8006 0x2674063401182ae 0x4404481951272) (w 0x6e007810d02ae 0xc03d811507c9 0x864d683e4803f 0x250415a40298036)) (q (w 0xc00f8089037e 0xc141748986805b 0x2e4402821d073a 0xcfc009818d0096) (w 0xc84011813d0202 0x1c07480091282 0x89c01380010006 0x22401480c9005a))) (q (q (w 0xc007801b003e 0x3400380270002 0x9c00d8000801f 0xc0078025000e) (w 0x5e43c3400f801a 0x17a009c00305fa 0x6e4d281f70936 0x141c06a80d30165)) (q (w 0x6400d80270536 0x9e41c480090332 0x15445682a50c62 0x6dc0cd815d133a) (w 0x55c00881950302 0x340078013021a 0xc0138001000e 0x57402a80fe8033)))))) (q (q (q (w 0x6643d3823d036e 0x6ac0ca88ad133a 0x4c08681570516 0x9c000800d001e) (w 0x6e00c8003000e 0x5400d80e901b5 0x65402a819b0032 0x55c008899d115a)) (q (w 0x3c009815d021a 0x9c0008007001a 0x1f9c0e840118006 0x16cc0c583370506) (w 0x80402f80730b22 0x15c0cd829d0952 0x244a08321037e 0x3a4012801300aa))) (q (q (w 0x4400f80890042 0x40018007001a 0x3c0018005004e 0x160138001000e) (w 0xc067817f0039 0x26002800b000e 0x240868025002d 0xc0138001033e)) (q (w 0x14015861f0016 0x27440134003800e 0x9c00080050006 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h55 h59 h61 h79 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have good : Claims4 f s2076547 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),(R Z2643 u119 119),Z3917⟩,⟨Z489,(R (R Z1469 u31 31) u61 61),Z2897,Z489⟩,⟨(R (R Z827 u79 79) u112 112),(R u103 Z1882 103),(R (R Z3224 u125 125) u128 128),(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),Z2223,Z3719,(R u82 Z1115 82)⟩⟩,⟨⟨Z172,Z1344,Z2690,(R (R Z3963 u15 15) u79 79)⟩,⟨Z588,Z1515,(R (R Z2959 u123 123) u125 125),Z588⟩,⟨Z961,(R u98 Z1949 98),Z3317,Z961⟩,⟨Z1187,(R u45 Z2285 45),Z3773,Z1187⟩⟩,⟨⟨Z275,Z1398,Z2745,Z4049⟩,⟨(R u45 Z638 45),(R (R Z1657 u95 95) u128 128),Z2998,(R u45 Z638 45)⟩,⟨(R u82 Z1011 82),(R u103 Z2047 103),Z3452,(R u82 Z1011 82)⟩,⟨Z1216,Z2375,Z3837,Z1216⟩⟩,⟨⟨(R Z403 u71 71),Z1427,Z2789,Z4164⟩,⟨(R Z721 u94 94),(R u34 Z1810 34),(R Z3096 u59 59),(R Z721 u94 94)⟩,⟨Z1059,(R u98 Z2145 98),Z3596,Z1059⟩,⟨Z1236,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3882,Z1236⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1299 18),Z2647,Z3934⟩,⟨(R Z509 u66 66),Z1490,(R (R Z2907 u119 119) u128 128),(R Z509 u66 66)⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R (R Z3229 u94 94) u128 128),(R u82 Z907 82)⟩,⟨(R u7 Z1132 7),(R u48 (R u43 Z2229 43) 48),Z3735,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1366 u31 31) u59 59),(R Z2694 u114 114),(R (R Z3975 u15 15) u79 79)⟩,⟨Z598,Z1618,Z2965,Z598⟩,⟨(R Z966 u81 81),(R u111 (R u103 Z1989 103) 111),Z3325,(R Z966 u81 81)⟩,⟨Z1192,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3800,Z1192⟩⟩,⟨⟨Z288,Z1403,(R (R Z2752 u119 119) u125 125),Z4075⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1736 98),Z3007,(R (R Z667 u79 79) u109 109)⟩,⟨Z1025,Z2064,Z3496,Z1025⟩,⟨Z1223,(R (R Z2379 u109 109) u112 112),Z3849,Z1223⟩⟩,⟨⟨(R u65 Z434 65),Z1432,Z2799,(R u65 Z434 65)⟩,⟨(R u48 Z790 48),(R u98 Z1836 98),Z3117,(R u48 Z790 48)⟩,⟨Z1069,(R u98 Z2154 98),Z3617,Z1069⟩,⟨Z1262,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3886,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1316 82),Z2664,Z3939⟩,⟨(R u43 Z528 43),(R (R Z1499 u95 95) u125 125),(R Z2911 u128 128),(R u43 Z528 43)⟩,⟨Z922,(R u98 Z1932 98),(R u63 (R u48 Z3267 48) 63),Z922⟩,⟨(R (R Z1176 u71 71) u95 95),(R u48 Z2235 48),Z3758,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z212 1),Z1381,Z2700,(R (R Z3979 u15 15) u79 79)⟩,⟨Z613,(R Z1629 u31 31),Z2978,Z613⟩,⟨(R u18 Z972 18),(R u48 Z2026 48),Z3335,(R u18 Z972 18)⟩,⟨Z1200,(R u48 (R u45 Z2332 45) 48),Z3823,Z1200⟩⟩,⟨⟨Z353,Z1411,Z2768,Z4154⟩,⟨Z694,(R u43 Z1754 43),(R Z3016 u114 114),Z694⟩,⟨Z1038,Z2100,Z3543,Z1038⟩,⟨Z1227,(R u48 (R Z2456 u47 47) 48),Z3861,Z1227⟩⟩,⟨⟨(R u65 Z443 65),Z1438,(R Z2804 u114 114),(R u65 Z443 65)⟩,⟨(R u48 Z796 48),(R u98 Z1840 98),(R (R Z3122 u123 123) u128 128),(R u48 Z796 48)⟩,⟨Z1076,(R u98 Z2161 98),Z3632,Z1076⟩,⟨Z1268,(R (R Z2616 u55 55) u59 59),Z3900,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1329 82),Z2679,Z3955⟩,⟨(R (R Z560 u79 79) u107 107),Z1504,(R (R Z2934 u59 59) u61 61),(R (R Z560 u79 79) u107 107)⟩,⟨Z950,(R u98 Z1942 98),(R u63 Z3271 63),Z950⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2265,Z3763,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1392 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z4030⟩,⟨Z617,(R (R Z1653 u94 94) u95 95),Z2992,Z617⟩,⟨(R u82 Z999 82),(R u103 Z2040 103),Z3384,(R u82 Z999 82)⟩,⟨Z1212,(R u48 Z2341 48),Z3830,Z1212⟩⟩,⟨⟨Z399,Z1423,Z2782,Z4160⟩,⟨Z710,(R u103 Z1791 103),Z3087,Z710⟩,⟨Z1052,(R u34 Z2119 34),Z3578,Z1052⟩,⟨Z1232,Z2488,Z3874,Z1232⟩⟩,⟨⟨(R u65 Z450 65),Z1442,(R Z2880 u55 55),(R u65 Z450 65)⟩,⟨Z817,(R u45 Z1860 45),(R Z3199 u61 61),Z817⟩,⟨(R u82 Z1103 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3644,(R u82 Z1103 82)⟩,⟨Z1277,Z2630,Z3913,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,(R Z2644 u123 123),(R (R Z3919 u15 15) u79 79)⟩,⟨Z497,(R (R Z1470 u31 31) u61 61),Z2898,Z497⟩,⟨(R (R Z828 u79 79) u112 112),(R u103 Z1894 103),(R (R (R Z3225 u94 94) u125 125) u128 128),(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),(R u48 (R u43 Z2224 43) 48),Z3722,(R u82 Z1121 82)⟩⟩,⟨⟨Z175,Z1355,Z2691,(R (R Z3964 u15 15) u79 79)⟩,⟨Z590,Z1516,(R (R Z2960 u123 123) u125 125),Z590⟩,⟨Z962,(R u98 Z1950 98),Z3318,Z962⟩,⟨Z1189,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3774,Z1189⟩⟩,⟨⟨Z276,Z1399,(R (R Z2747 u119 119) u125 125),Z4050⟩,⟨Z650,(R u34 Z1720 34),Z3001,Z650⟩,⟨(R u82 Z1012 82),Z2053,Z3488,(R u82 Z1012 82)⟩,⟨Z1217,(R (R Z2376 u109 109) u112 112),Z3840,Z1217⟩⟩,⟨⟨(R Z404 u71 71),Z1428,Z2793,Z4167⟩,⟨(R Z722 u94 94),(R u34 Z1811 34),Z3111,(R Z722 u94 94)⟩,⟨Z1063,(R u98 Z2148 98),Z3613,Z1063⟩,⟨Z1239,Z2525,Z3883,Z1239⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1303 18),Z2652,Z3935⟩,⟨(R Z510 u66 66),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2908 u119 119),(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u82 Z910 82)⟩,⟨(R u7 Z1141 7),(R u48 (R u43 Z2230 43) 48),Z3737,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1367 u31 31) u59 59),(R Z2696 u114 114),(R (R Z3976 u15 15) u79 79)⟩,⟨Z604,Z1620,Z2966,Z604⟩,⟨(R Z967 u81 81),(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3327,(R Z967 u81 81)⟩,⟨Z1196,Z2329,Z3803,Z1196⟩⟩,⟨⟨(R Z296 u66 66),Z1404,Z2753,Z4077⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1739 98),Z3010,(R (R Z668 u79 79) u109 109)⟩,⟨Z1027,(R u45 (R u43 Z2065 43) 45),Z3517,Z1027⟩,⟨Z1224,(R u48 Z2446 48),Z3854,Z1224⟩⟩,⟨⟨(R u65 Z437 65),Z1433,(R Z2800 u114 114),(R u65 Z437 65)⟩,⟨(R u48 Z792 48),(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),(R u48 Z792 48)⟩,⟨(R Z1070 u81 81),(R u98 Z2157 98),Z3618,(R Z1070 u81 81)⟩,⟨Z1264,Z2594,Z3895,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1322 82),Z2665,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u43 Z532 43),Z1501,Z2912,(R u43 Z532 43)⟩,⟨Z935,(R u98 Z1936 98),(R u63 Z3268 63),Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2239,Z3759,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1388 u95 95),Z2706,(R (R Z3980 u15 15) u79 79)⟩,⟨Z614,(R Z1630 u31 31),(R Z2989 u50 50),Z614⟩,⟨(R u18 Z985 18),(R u48 Z2028 48),Z3337,(R u18 Z985 18)⟩,⟨Z1202,(R u48 (R u45 Z2333 45) 48),Z3826,Z1202⟩⟩,⟨⟨(R u7 Z360 7),Z1412,(R Z2776 u50 50),Z4156⟩,⟨Z701,(R (R Z1769 u33 33) u39 39),(R Z3017 u114 114),Z701⟩,⟨Z1039,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3572,Z1039⟩,⟨Z1228,(R u48 (R Z2458 u47 47) 48),Z3866,Z1228⟩⟩,⟨⟨(R u65 Z446 65),Z1439,(R Z2805 u114 114),(R u65 Z446 65)⟩,⟨(R u48 Z797 48),(R u98 Z1841 98),Z3177,(R u48 Z797 48)⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3639,(R u18 Z1083 18)⟩,⟨Z1271,(R (R Z2619 u55 55) u59 59),Z3901,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1334 82),Z2680,Z3957⟩,⟨(R (R Z561 u79 79) u107 107),Z1507,(R (R Z2935 u59 59) u61 61),(R (R Z561 u79 79) u107 107)⟩,⟨Z951,(R u98 Z1943 98),(R u63 (R u48 Z3272 48) 63),Z951⟩,⟨Z1182,Z2269,Z3764,Z1182⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1393 u95 95) u123 123),Z2732,Z4031⟩,⟨Z618,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2994,Z618⟩,⟨(R u82 Z1000 82),(R u103 Z2041 103),Z3385,(R u82 Z1000 82)⟩,⟨Z1213,(R u48 Z2343 48),Z3831,Z1213⟩⟩,⟨⟨(R Z400 u71 71),Z1424,Z2783,Z4161⟩,⟨(R Z718 u94 94),(R (R Z1796 u97 97) u107 107),(R Z3092 u59 59),(R Z718 u94 94)⟩,⟨Z1053,(R u34 Z2131 34),Z3579,Z1053⟩,⟨Z1233,Z2499,Z3875,Z1233⟩⟩,⟨⟨(R u65 Z452 65),Z1444,(R Z2881 u55 55),(R u65 Z452 65)⟩,⟨Z820,(R u45 Z1872 45),(R Z3200 u61 61),Z820⟩,⟨(R u82 Z1108 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3661,(R u82 Z1108 82)⟩,⟨Z1280,Z2636,Z3914,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),Z3924⟩,⟨Z498,(R (R Z1471 u31 31) u61 61),Z2904,Z498⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1903 u97 97) u109 109),(R (R (R Z3226 u94 94) u125 125) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1126 u94 94),(R u43 Z2226 43),Z3724,(R Z1126 u94 94)⟩⟩,⟨⟨Z184,(R (R Z1363 u31 31) u59 59),Z2692,(R (R Z3965 u15 15) u79 79)⟩,⟨Z592,Z1606,(R (R Z2961 u123 123) u125 125),Z592⟩,⟨Z963,(R u103 Z1985 103),Z3319,Z963⟩,⟨Z1190,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3787,Z1190⟩⟩,⟨⟨Z282,Z1400,(R (R Z2748 u119 119) u125 125),Z4064⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3003,Z652⟩,⟨Z1021,Z2056,Z3491,Z1021⟩,⟨Z1218,(R (R Z2377 u109 109) u112 112),Z3847,Z1218⟩⟩,⟨⟨Z405,Z1429,Z2794,Z405⟩,⟨(R Z723 u94 94),(R u98 Z1827 98),Z3112,(R Z723 u94 94)⟩,⟨Z1064,(R u98 Z2151 98),Z3614,Z1064⟩,⟨Z1247,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3884,Z1247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1305 18),Z2655,Z3936⟩,⟨Z512,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2909 u119 119) u128 128),Z512⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1917 34),(R u63 Z3265 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u43 Z2231 43),Z3739,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1369,(R Z2697 u114 114),(R (R Z3977 u15 15) u79 79)⟩,⟨Z608,Z1623,Z2969,Z608⟩,⟨Z970,Z2011,Z3328,Z970⟩,⟨Z1197,(R u48 (R u45 Z2330 45) 48),Z3806,Z1197⟩⟩,⟨⟨(R Z298 u66 66),Z1406,Z2755,Z4078⟩,⟨(R (R Z670 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3013 u114 114),(R (R Z670 u79 79) u109 109)⟩,⟨Z1032,(R u45 (R u43 Z2076 43) 45),Z3536,Z1032⟩,⟨Z1225,(R u48 Z2448 48),Z3858,Z1225⟩⟩,⟨⟨(R u65 Z440 65),Z1436,(R Z2801 u114 114),(R u65 Z440 65)⟩,⟨(R u48 Z793 48),(R u98 Z1838 98),(R (R Z3119 u123 123) u128 128),(R u48 Z793 48)⟩,⟨(R Z1072 u81 81),(R u98 Z2158 98),Z3619,(R Z1072 u81 81)⟩,⟨Z1265,Z2598,Z3896,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),(R Z2671 u50 50),Z3945⟩,⟨Z541,Z1502,Z2921,Z541⟩,⟨Z948,(R u98 Z1937 98),(R u63 Z3269 63),Z948⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2241 48),Z3760,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z4019⟩,⟨Z615,(R Z1631 u31 31),(R Z2990 u50 50),Z615⟩,⟨(R u82 Z997 82),(R u48 Z2029 48),Z3339,(R u82 Z997 82)⟩,⟨Z1210,(R u45 Z2337 45),Z3828,Z1210⟩⟩,⟨⟨Z391,Z1413,(R Z2778 u50 50),Z4157⟩,⟨Z704,(R u103 Z1778 103),Z3071,Z704⟩,⟨(R Z1048 u17 17),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3575,(R Z1048 u17 17)⟩,⟨Z1229,(R u48 (R Z2459 u47 47) 48),Z3868,Z1229⟩⟩,⟨⟨(R u65 Z447 65),Z1440,Z2875,(R u65 Z447 65)⟩,⟨Z814,Z1850,Z3195,Z814⟩,⟨(R u18 Z1087 18),(R u43 Z2172 43),Z3641,(R u18 Z1087 18)⟩,⟨Z1273,Z2623,Z3903,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1337 u94 94),Z2681,Z3959⟩,⟨(R (R Z563 u79 79) u107 107),Z1510,(R (R Z2938 u59 59) u61 61),(R (R Z563 u79 79) u107 107)⟩,⟨Z952,(R u98 Z1944 98),(R u63 Z3273 63),Z952⟩,⟨Z1184,(R (R Z2270 u107 107) u112 112),Z3765,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1394,Z2733,Z4032⟩,⟨(R u45 Z628 45),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2995,(R u45 Z628 45)⟩,⟨(R u82 Z1007 82),(R u103 Z2043 103),Z3432,(R u82 Z1007 82)⟩,⟨Z1214,(R u48 Z2345 48),Z3832,Z1214⟩⟩,⟨⟨(R Z401 u71 71),Z1425,Z2787,Z4162⟩,⟨Z719,Z1799,(R Z3093 u59 59),Z719⟩,⟨Z1057,(R u34 Z2134 34),Z3589,Z1057⟩,⟨Z1234,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3880,Z1234⟩⟩,⟨⟨Z459,Z1446,(R Z2883 u55 55),Z459⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1875 u33 33) u39 39),(R Z3201 u61 61),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3716,(R u82 Z1109 82)⟩,⟨(R Z1282 u81 81),(R (R Z2641 u119 119) u123 123),Z3915,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R (R Z2646 u119 119) u123 123),Z3925⟩,⟨(R Z507 u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),(R Z507 u66 66)⟩,⟨(R u82 Z906 82),Z1905,(R (R (R Z3227 u94 94) u125 125) u128 128),(R u82 Z906 82)⟩,⟨Z1129,(R u48 (R u43 Z2228 43) 48),Z3733,Z1129⟩⟩,⟨⟨Z185,(R (R Z1364 u31 31) u59 59),Z2693,(R (R Z3966 u15 15) u79 79)⟩,⟨Z595,Z1617,(R (R Z2964 u123 123) u125 125),Z595⟩,⟨(R Z964 u81 81),(R u111 (R u103 Z1986 103) 111),Z3321,(R Z964 u81 81)⟩,⟨Z1191,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3789,Z1191⟩⟩,⟨⟨Z287,Z1401,(R (R Z2750 u119 119) u125 125),Z4073⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1735 98),Z3004,(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,(R Z2063 u112 112),Z3495,Z1023⟩,⟨Z1222,(R (R Z2378 u109 109) u112 112),Z3848,Z1222⟩⟩,⟨⟨(R u1 Z417 1),Z1430,Z2795,(R u1 Z417 1)⟩,⟨Z777,(R u98 Z1828 98),Z3113,Z777⟩,⟨Z1065,(R u98 Z2152 98),Z3616,Z1065⟩,⟨Z1248,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3885,Z1248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u18 Z1306 18),Z2656,Z3938⟩,⟨(R u43 Z522 43),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2910 u119 119) u128 128),(R u43 Z522 43)⟩,⟨Z917,(R u34 Z1922 34),(R u63 Z3266 63),Z917⟩,⟨Z1156,(R u43 Z2233 43),Z3756,Z1156⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1370,(R Z2699 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨Z612,(R Z1628 u31 31),Z2977,Z612⟩,⟨(R u18 Z971 18),(R u48 Z2025 48),Z3333,(R u18 Z971 18)⟩,⟨Z1199,(R u48 (R u45 Z2331 45) 48),Z3813,Z1199⟩⟩,⟨⟨(R (R (R u7 Z322 7) u15 15) u39 39),Z1407,Z2767,Z4153⟩,⟨Z671,Z1746,(R Z3015 u114 114),Z671⟩,⟨Z1037,(R u45 (R u43 Z2077 43) 45),Z3539,Z1037⟩,⟨Z1226,(R u48 Z2450 48),Z3860,Z1226⟩⟩,⟨⟨(R u65 Z441 65),Z1437,(R Z2802 u114 114),(R u65 Z441 65)⟩,⟨(R u48 Z795 48),(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),(R u48 Z795 48)⟩,⟨(R Z1074 u81 81),(R u98 Z2160 98),Z3620,(R Z1074 u81 81)⟩,⟨Z1267,(R (R Z2615 u55 55) u59 59),(R (R Z3897 u15 15) u79 79),Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1328 82),Z2678,Z3946⟩,⟨Z546,Z1503,(R (R Z2933 u59 59) u61 61),Z546⟩,⟨Z949,(R u98 Z1938 98),(R u63 (R u48 Z3270 48) 63),Z949⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2242 48),Z3762,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z4028⟩,⟨Z616,Z1649,(R Z2991 u50 50),Z616⟩,⟨(R u82 Z998 82),(R u48 Z2031 48),Z3341,(R u82 Z998 82)⟩,⟨Z1211,(R u45 Z2339 45),Z3829,Z1211⟩⟩,⟨⟨Z395,Z1421,Z2781,Z4158⟩,⟨Z706,(R u103 Z1779 103),Z3086,Z706⟩,⟨Z1051,Z2117,Z3577,Z1051⟩,⟨Z1231,(R u48 (R Z2460 u47 47) 48),Z3873,Z1231⟩⟩,⟨⟨(R u65 Z449 65),Z1441,Z2878,(R u65 Z449 65)⟩,⟨Z815,Z1852,(R Z3198 u61 61),Z815⟩,⟨(R u18 Z1094 18),(R u43 Z2174 43),Z3642,(R u18 Z1094 18)⟩,⟨Z1274,Z2624,Z3912,Z1274⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z1343,Z2682,Z3960⟩,⟨(R (R Z564 u79 79) u107 107),Z1513,Z2947,(R (R Z564 u79 79) u107 107)⟩,⟨Z960,(R u98 Z1948 98),(R u63 (R u48 Z3274 48) 63),Z960⟩,⟨Z1186,(R (R Z2271 u107 107) u112 112),Z3771,Z1186⟩⟩,⟨⟨(R Z244 u71 71),Z1395,Z2736,Z4046⟩,⟨(R u45 Z637 45),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2997,(R u45 Z637 45)⟩,⟨(R u82 Z1009 82),(R u103 Z2044 103),Z3437,(R u82 Z1009 82)⟩,⟨Z1215,Z2374,Z3835,Z1215⟩⟩,⟨⟨(R Z402 u71 71),Z1426,Z2788,Z4163⟩,⟨(R Z720 u94 94),(R u34 Z1800 34),(R Z3094 u59 59),(R Z720 u94 94)⟩,⟨Z1058,(R u34 Z2135 34),Z3591,Z1058⟩,⟨Z1235,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3881,Z1235⟩⟩,⟨⟨Z486,Z1447,(R Z2884 u55 55),Z486⟩,⟨(R (R Z826 u79 79) u112 112),(R u103 Z1881 103),Z3220,(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1114 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3718,(R u82 Z1114 82)⟩,⟨(R Z1285 u81 81),(R (R Z2642 u119 119) u123 123),Z3916,(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
