import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2569091 : Store4 := (node (node (node (node (node (lf 90119) (lf 63225610018867) (lf 1071984270166999238) (lf 14362001443)) (node (lf 1204243) (lf 1116992775226982552) (lf 132506990739632) (lf 16241279043)) (node (lf 12550627467) (lf 1876181) (lf 3285391) (lf 12550627467)) (node (lf 1384615) (lf 122610110882003) (lf 1876112) (lf 1384615))) (node (node (lf 11208302727) (lf 133602945163411) (lf 136905372803241) (lf 105564793733166)) (node (lf 86321931657363) (lf 103366643826842) (lf 66528306159701) (lf 1966309)) (node (lf 106113677861009) (lf 13490512009) (lf 3211569) (lf 106113677861009)) (node (lf 90068884478223274941366282) (lf 977398781112287384) (lf 15369175064) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 1548469) (lf 131407411962027) (lf 15369420854)) (node (lf 118207768879251) (lf 68723839311917) (lf 9298276040563618513076) (lf 16242311282)) (node (lf 1482921) (lf 614415) (lf 3342675) (lf 1482921)) (node (lf 26941189349415) (lf 191323345420316) (lf 15369207836) (lf 26941189349415))) (node (node (lf 1171471) (lf 12282405017) (lf 1135037413930598604) (lf 136351925076026)) (node (lf 7969714099905612644488) (lf 532540) (lf 8389566525) (lf 7969714099905612644488)) (node (lf 96218610196615) (lf 133605092909203) (lf 3309933) (lf 96218610196615)) (node (lf 35737416622125) (lf 1908965) (lf 1875998) (lf 35737416622125)))) (node (node (node (lf 1335431) (lf 63225878470707) (lf 1071984270166769830) (lf 15436374118)) (node (lf 5570224147) (lf 33539064487963) (lf 63779392733234) (lf 15369683030)) (node (lf 720662262378037388) (lf 5839052807) (lf 3244315) (lf 720662262378037388)) (node (lf 15637815465) (lf 999917878962176198) (lf 16241524850) (lf 15637815465))) (node (node (lf 13355835527) (lf 8929043885775664726162) (lf 9150666052578913616040) (lf 15369355310)) (node (lf 1237015) (lf 1548349) (lf 68727597867061) (lf 16644874360)) (node (lf 319523) (lf 1663051) (lf 3350935) (lf 319523)) (node (lf 129204361715851) (lf 14967005387) (lf 133051108442136) (lf 129204361715851))) (node (node (lf 5033517067) (lf 1499191) (lf 1071986469458690218) (lf 133053121708086)) (node (lf 118209782145171) (lf 106115557187741) (lf 2039929) (lf 138554706460786)) (node (lf 1368103) (lf 1728595) (lf 3342685) (lf 1368103)) (node (lf 26391433527334) (lf 106993846205060452603936802) (lf 133051376877596) (lf 26391433527334))) (node (node (lf 25840603750407) (lf 16711688375) (lf 16175194287) (lf 12885729344)) (node (lf 32437673631771) (lf 106115489988768) (lf 139104597409980) (lf 32437673631771)) (node (lf 100617059360903) (lf 696403) (lf 3252619) (lf 100617059360903)) (node (lf 106114751783081) (lf 57731273482311) (lf 16241279006) (lf 106114751783081)))) (node (node (node (lf 89070240874630) (lf 92487031319405306755432466) (lf 1621353597059760168) (lf 1966243)) (node (lf 12013707411) (lf 32989308665882) (lf 134706483716275) (lf 133055269191766)) (node (lf 17044242358287) (lf 118210990497927) (lf 3309861) (lf 17044242358287)) (node (lf 32438747504683) (lf 136903762043093) (lf 10939990040) (lf 32438747504683))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 59380809351210) (lf 133052584837166)) (node (lf 47830836387863) (lf 68723839311931) (lf 136905641320661) (lf 16108011622)) (node (lf 1368227) (lf 13758980235) (lf 3293509) (lf 1368227)) (node (lf 1053944578863022218) (lf 14899888330) (lf 10469269532) (lf 1053944578863022218))) (node (node (lf 13624270987) (lf 3691298838) (lf 68726792478765) (lf 12482797626)) (node (lf 963870386017198226) (lf 139100906021021) (lf 991336) (lf 963870386017198226)) (node (lf 30239724199943) (lf 12470386349580669698066) (lf 3309923) (lf 30239724199943)) (node (lf 131403384971407) (lf 1053968771944571042) (lf 1335326) (lf 131403384971407))) (node (node (lf 96216999387275) (lf 12953493657) (lf 1080995317913796782) (lf 16107700288)) (node (lf 32437673615371) (lf 811075) (lf 139104597409980) (lf 32437673615371)) (node (lf 8486285992611741450374) (lf 16443416787) (lf 1179678) (lf 8486285992611741450374)) (node (lf 132504104607919) (lf 57181517660198) (lf 11678277678) (lf 132504104607919)))) (node (node (node (lf 2617368583) (lf 133603213615283) (lf 132506789404841) (lf 16644333688)) (node (lf 14161207443) (lf 103916399648923) (lf 134156727763122) (lf 15436914790)) (node (lf 17044175241230) (lf 117661167575174) (lf 3326247) (lf 17044175241230)) (node (lf 58827831894059) (lf 136903762043033) (lf 105563317338136) (lf 58827831894059))) (node (node (lf 110512261177481) (lf 1482931) (lf 130307900334283) (lf 105565330604086)) (node (lf 30238650327047) (lf 68723570860077) (lf 134706483601589) (lf 16108044394)) (node (lf 827445) (lf 13758980237) (lf 3342667) (lf 827445)) (node (lf 4094042157) (lf 122059885199514) (lf 102265050841116) (lf 4094042157))) (node (node (lf 86321394720907) (lf 12282290327) (lf 132507057873101) (lf 126456320278586)) (node (lf 1677901832) (lf 864795044787683484) (lf 136905574121688) (lf 1677901832)) (node (lf 88858040197222780681601030) (lf 16309199059) (lf 3309929) (lf 88858040197222780681601030)) (node (lf 1071953480082866318) (lf 860261) (lf 12885426206) (lf 1071953480082866318))) (node (node (lf 792713258540826760) (lf 16711688361) (lf 132507124990184) (lf 14362001475)) (node (lf 102814874558603) (lf 1745097) (lf 3187075) (lf 102814874558603)) (node (lf 7046766631) (lf 5839142982) (lf 12483428410) (lf 7046766631)) (node (lf 132504104607889) (lf 128108608643239) (lf 12483584058) (lf 132504104607889))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878454323) (lf 1071984270166999206) (lf 14362632278)) (node (lf 1812111379) (lf 1116998272785121432) (lf 1990771) (lf 16643981379)) (node (lf 837755303000948874) (lf 125358554317000) (lf 3293443) (lf 837755303000948874)) (node (lf 11342766217) (lf 119311441649815) (lf 15436218470) (lf 11342766217))) (node (node (lf 13355786375) (lf 133603213598867) (lf 132506789159081) (lf 11677491246)) (node (lf 99516339658901) (lf 103366643761306) (lf 66528306159669) (lf 16241279077)) (node (lf 88521156264080) (lf 15638143177) (lf 3162419) (lf 88521156264080)) (node (lf 90068884532266470469812234) (lf 1117012018962530456) (lf 126454038577176) (lf 90068884532266470469812234))) (node (node (lf 5033287691) (lf 2007221) (lf 131407411765419) (lf 126456051843126)) (node (lf 100615582834823) (lf 68723839311901) (lf 9150688575524852891828) (lf 16644964472)) (node (lf 1876137) (lf 581647) (lf 3178845) (lf 1876137)) (node (lf 26941189349391) (lf 1827031) (lf 126454307012636) (lf 26941189349391))) (node (node (lf 25840603750411) (lf 16711606453) (lf 1135039063399366860) (lf 138550948364346)) (node (lf 1269787) (lf 4362567728) (lf 68727262249020) (lf 1269787)) (node (lf 127005338443943) (lf 16309182611) (lf 3342701) (lf 127005338443943)) (node (lf 35737416622121) (lf 1941733) (lf 15435874334) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 1071983720075411622) (lf 15704342563)) (node (lf 3422773267) (lf 33539064422427) (lf 63779392602162) (lf 126458199326806)) (node (lf 846764701413228692) (lf 6912794631) (lf 3178789) (lf 846764701413228692)) (node (lf 1384585) (lf 999917878962176150) (lf 16644178040) (lf 1384585))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 1925227) (lf 126455514972206)) (node (lf 17044108140563) (lf 35738222026805) (lf 112434676543674628493180980) (lf 16912449637)) (node (lf 352291) (lf 7181262859) (lf 3178821) (lf 352291)) (node (lf 129205167022219) (lf 14967005339) (lf 136349643374616) (lf 129205167022219))) (node (node (lf 11476770955) (lf 30239992635415) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 118209782145159) (lf 139101174472891) (lf 8121122920) (lf 138555109113976)) (node (lf 30239724216359) (lf 63227757764691) (lf 3318163) (lf 30239724216359)) (node (lf 26391433527310) (lf 106994141352965631956762658) (lf 136349911810076) (lf 26391433527310))) (node (node (lf 2080497671) (lf 12282306713) (lf 16040943847) (lf 15369502784)) (node (lf 32437539397651) (lf 581699) (lf 16980541628) (lf 32437539397651)) (node (lf 127005875364007) (lf 7852433491) (lf 3187075) (lf 127005875364007)) (node (lf 97318524493969) (lf 57731273482279) (lf 16643981342) (lf 97318524493969)))) (node (node (node (lf 1105927) (lf 102816619602099) (lf 1621361843598295080) (lf 16241279011)) (node (lf 14161191059) (lf 32989308600346) (lf 134706483585203) (lf 136353804124246)) (node (lf 2080587798) (lf 127007083520135) (lf 3326245) (lf 2080587798)) (node (lf 58827026571307) (lf 119311441764505) (lf 95667712540696) (lf 58827026571307))) (node (node (lf 84122371432583) (lf 7852171315) (lf 59380809154602) (lf 136351119769646)) (node (lf 47832447000599) (lf 33539064504349) (lf 136905641320629) (lf 133056342933606)) (node (lf 1400995) (lf 15772246155) (lf 3342661) (lf 1400995)) (node (lf 3288703019) (lf 14899888282) (lf 10940022812) (lf 3288703019))) (node (node (lf 11476885643) (lf 30239925518358) (lf 1639370194860933164) (lf 117660227125306)) (node (lf 963870386017198214) (lf 139101174472885) (lf 136905641238745) (lf 963870386017198214)) (node (lf 56628540203047) (lf 12470512450370236071954) (lf 3342691) (lf 56628540203047)) (node (lf 792729753094504590) (lf 1089997568963535010) (lf 11677319198) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 16711688373) (lf 132507192107241) (lf 133053792796736)) (node (lf 10404224881745549475850) (lf 827477) (lf 1958111) (lf 10404224881745549475850)) (node (lf 8486322021408760414342) (lf 16443449557) (lf 1335440) (lf 8486322021408760414342)) (node (lf 132503030849681) (lf 57181517430822) (lf 12214255651) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 133602810945683) (lf 136904835915977) (lf 16912449571)) (node (lf 12013756563) (lf 103916399583387) (lf 133605831098546) (lf 15704342629)) (node (lf 88521223381137) (lf 126457260597382) (lf 3162411) (lf 88521223381137)) (node (lf 58827026554891) (lf 136903762026649) (lf 10201096216) (lf 58827026554891))) (node (node (lf 900812294652502150) (lf 12685058227) (lf 130307900334251) (lf 12214362166)) (node (lf 47830836371463) (lf 68723570860061) (lf 139104933028053) (lf 133056611369066)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 3162451) (lf 10773348927599370633250)) (node (lf 7315267629) (lf 1024085) (lf 105563585773596) (lf 7315267629))) (node (node (lf 112710479126669) (lf 100617327796375) (lf 139104127639757) (lf 128655343566906)) (node (lf 10805780631) (lf 1135012671898681500) (lf 2072701) (lf 10805780631)) (node (lf 88859811084653856798556166) (lf 14295916691) (lf 3342697) (lf 88859811084653856798556166)) (node (lf 1071953480082833550) (lf 893029) (lf 548894) (lf 1071953480082833550))) (node (node (lf 792721505079378060) (lf 16711688345) (lf 1085498367919587504) (lf 15435874371)) (node (lf 10537361547) (lf 1876169) (lf 3195139) (lf 10537361547)) (node (lf 3288670217) (lf 5839142934) (lf 12886081600) (lf 3288670217)) (node (lf 1080969475564830864) (lf 131407143526599) (lf 12885426211) (lf 1080969475564830864))))) (node (node (node (node (lf 1138823) (lf 63225475784723) (lf 8781695141208057757862) (lf 1335397)) (node (lf 1812127763) (lf 1531963) (lf 64329148424243) (lf 16912449603)) (node (lf 1286173) (lf 1630279) (lf 3326211) (lf 1286173)) (node (lf 15637749927) (lf 118211661586583) (lf 15704653930) (lf 15637749927))) (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 8855486620552901755048) (lf 117659421818926)) (node (lf 117108525703317) (lf 846779546229620890) (lf 68727329415253) (lf 16242221170)) (node (lf 105563922071704) (lf 14564270217) (lf 3277107) (lf 105563922071704)) (node (lf 102816082649227) (lf 1117012018962432152) (lf 128653061865496) (lf 102816082649227))) (node (node (lf 2885902347) (lf 12685058197) (lf 129207851638955) (lf 128655075131446)) (node (lf 118207768879239) (lf 95509714816837451367415836) (lf 9298262528114529304756) (lf 16913399932)) (node (lf 1876149) (lf 5033746447) (lf 3244381) (lf 1876149)) (node (lf 26941189316623) (lf 1859683) (lf 128653330300956) (lf 26941189316623))) (node (node (lf 2080497675) (lf 12953510057) (lf 16175194347) (lf 12885450816)) (node (lf 17044376608787) (lf 532528) (lf 139104664527037) (lf 17044376608787)) (node (lf 127005875314855) (lf 1089988771796639890) (lf 3285391) (lf 127005875314855)) (node (lf 1369121227842879528) (lf 2007269) (lf 15704342558) (lf 1369121227842879528)))) (node (node (node (lf 1335435) (lf 63225878437907) (lf 1908841) (lf 15704809578)) (node (lf 5570256915) (lf 32439015923739) (lf 63228495937586) (lf 128657222615126)) (node (lf 846764701413228684) (lf 12027736550504384708614) (lf 3195173) (lf 846764701413228684)) (node (lf 1908905) (lf 999917878962077846) (lf 16912613500) (lf 1908905))) (node (node (lf 13355901063) (lf 8929061901273685835922) (lf 58830516477995) (lf 128654538260526)) (node (lf 17044108140551) (lf 35738222026797) (lf 112434676557187076642734132) (lf 16913309820)) (node (lf 417827) (lf 1486246156182241290) (lf 3227973) (lf 417827)) (node (lf 837765199679471754) (lf 14966939803) (lf 138548666662936) (lf 837765199679471754))) (node (node (lf 10403045515) (lf 3691397158) (lf 1071985919098699946) (lf 138550679928886)) (node (lf 819738705199775878) (lf 103916399665309) (lf 8121122920) (lf 819738705199775878)) (node (lf 56628003282983) (lf 63227623530515) (lf 3162467) (lf 56628003282983)) (node (lf 26391433494542) (lf 106994141370980030466244642) (lf 138548935098396) (lf 26391433494542))) (node (node (lf 3154239495) (lf 16711606441) (lf 16040943791) (lf 126456722931776)) (node (lf 32437539397643) (lf 614467) (lf 16980476092) (lf 32437539397643)) (node (lf 127005338427527) (lf 958549) (lf 3219847) (lf 127005338427527)) (node (lf 132503030849705) (lf 56631493189671) (lf 16912449566) (lf 132503030849705)))) (node (node (node (lf 1006706695) (lf 100617462112403) (lf 136905372803303) (lf 16241680498)) (node (lf 10403111059) (lf 32438948806682) (lf 134156727894226) (lf 138552827412566)) (node (lf 2080587790) (lf 127008023044231) (lf 3162407) (lf 2080587790)) (node (lf 58827831877675) (lf 136903762043081) (lf 100065759117336) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 4094074901) (lf 58830449360938) (lf 138550143057966)) (node (lf 30238650327059) (lf 68723570860085) (lf 139104664576213) (lf 136354877866086)) (node (lf 1466531) (lf 128656552321162) (lf 3211591) (lf 1466531)) (node (lf 4094009387) (lf 14899822746) (lf 95667980976156) (lf 4094009387))) (node (node (lf 13624369291) (lf 12282388647) (lf 1639378441399468076) (lf 12483076154)) (node (lf 1253401) (lf 139101174472861) (lf 16712114409) (lf 1253401)) (node (lf 56628003266567) (lf 14430150867) (lf 3178857) (lf 56628003266567)) (node (lf 1071953480082866342) (lf 1089999767986790562) (lf 12214255646) (lf 1071953480082866342))) (node (node (lf 79174434898054) (lf 16711590041) (lf 132507192107185) (lf 136352327729216)) (node (lf 102814874558611) (lf 178127595274306) (lf 1949918) (lf 102814874558611)) (node (lf 1384489) (lf 1098997070630109332) (lf 11678122030) (lf 1384489)) (node (lf 132504104607913) (lf 56631426072614) (lf 12215148598) (lf 132504104607913)))) (node (node (node (lf 2617434119) (lf 102816619585683) (lf 136904835915945) (lf 16912769148)) (node (lf 14161240211) (lf 102816351084699) (lf 2007157) (lf 15705350250)) (node (lf 106113677893785) (lf 14564270279) (lf 3309867) (lf 106113677893785)) (node (lf 58827831861259) (lf 136903761928345) (lf 117657945423896) (lf 58827831861259))) (node (node (lf 1138699) (lf 12148170901) (lf 130307900137643) (lf 117659958689846)) (node (lf 47832447049751) (lf 35738221977629) (lf 139104933028021) (lf 136355146301546)) (node (lf 1384611) (lf 129756131049612) (lf 3277139) (lf 1384611)) (node (lf 7315365933) (lf 696349) (lf 10469531676) (lf 7315365933))) (node (node (lf 112159850864778) (lf 100617260679318) (lf 139104396091597) (lf 16107651130)) (node (lf 119307280490633) (lf 1581121) (lf 8389566573) (lf 119307280490633)) (node (lf 88859811120682653817520134) (lf 16309215443) (lf 3178861) (lf 88859811120682653817520134)) (node (lf 1071952929991475342) (lf 958565) (lf 14362001438) (lf 1071952929991475342))) (node (node (lf 792721505079378056) (lf 16711491737) (lf 132507124990128) (lf 15704342595)) (node (lf 12550643867) (lf 1745101) (lf 3227907) (lf 12550643867)) (node (lf 7046832169) (lf 5839044630) (lf 1179715) (lf 7046832169)) (node (lf 1466419) (lf 131407143526567) (lf 12886237248) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 1044962122311188646) (lf 15435874339)) (node (lf 3422740499) (lf 33539064487979) (lf 63779392733266) (lf 14362124374)) (node (lf 103914386186389) (lf 6912925767) (lf 3350935) (lf 103914386186389)) (node (lf 1450153) (lf 122609976533143) (lf 1966224) (lf 1450153))) (node (node (lf 11208351879) (lf 8929061901273753084066) (lf 9150634525732254580904) (lf 11677769774)) (node (lf 954862087250813074) (lf 102816283967642) (lf 68727329415221) (lf 16643981413)) (node (lf 1335331) (lf 1044953874296258696) (lf 3277117) (lf 1335331)) (node (lf 129205167055019) (lf 1117012018828214424) (lf 16107372568) (lf 129205167055019))) (node (node (lf 5033385995) (lf 16443220149) (lf 1071986469458690250) (lf 16107618358)) (node (lf 118209782161559) (lf 106115557187765) (lf 9298276040562678857908) (lf 136355683172466)) (node (lf 125356406538402) (lf 4966629390) (lf 3293533) (lf 125356406538402)) (node (lf 25841409253391) (lf 63229100089443) (lf 16107405340) (lf 25841409253391))) (node (node (lf 3154239499) (lf 12953510041) (lf 16175194343) (lf 117660629778496)) (node (lf 17044376608779) (lf 12953460897) (lf 16980541676) (lf 17044376608779)) (node (lf 127004935774343) (lf 1744981) (lf 3342709) (lf 127004935774343)) (node (lf 1369129474381414440) (lf 1892455) (lf 1966110) (lf 1369129474381414440)))) (node (node (node (lf 1335443) (lf 92484965266054652776169490) (lf 66527500754985) (lf 1966115)) (node (lf 5570453523) (lf 32989308665898) (lf 134706483716307) (lf 16107880534)) (node (lf 846763051944411276) (lf 127008023060679) (lf 3260709) (lf 846763051944411276)) (node (lf 1400875) (lf 999917328870719638) (lf 10200793112) (lf 1400875))) (node (node (lf 13356032135) (lf 1482805) (lf 59380809351242) (lf 16107552814)) (node (lf 30238650343447) (lf 35738222026781) (lf 139104933028083) (lf 128658296356966)) (node (lf 811043) (lf 15772262603) (lf 3260741) (lf 811043)) (node (lf 1053937981793255562) (lf 14161633435) (lf 10469228572) (lf 1053937981793255562))) (node (node (lf 11476787339) (lf 3691397142) (lf 1941613) (lf 105565599039546)) (node (lf 963853893275631750) (lf 139100906021045) (lf 991348) (lf 963853893275631750)) (node (lf 56628540153895) (lf 63227757748243) (lf 3260771) (lf 56628540153895)) (node (lf 25841342136334) (lf 133606435250403) (lf 286750) (lf 25841342136334))) (node (node (lf 3154370575) (lf 16711606425) (lf 16040911023) (lf 128655746220096)) (node (lf 32437673615379) (lf 680003) (lf 139104597409980) (lf 32437673615379)) (node (lf 6715398561535624495238) (lf 14564368595) (lf 10470162460) (lf 6715398561535624495238)) (node (lf 106114751783057) (lf 57181517660230) (lf 11677319203) (lf 106114751783057)))) (node (node (node (lf 1543626759) (lf 133602945179827) (lf 132506789404873) (lf 16643981347)) (node (lf 12013723795) (lf 103916399648939) (lf 134156727894194) (lf 15435874405)) (node (lf 2080555022) (lf 126458200129735) (lf 3309863) (lf 2080555022)) (node (lf 32438747488267) (lf 119311441666201) (lf 102264782405656) (lf 32438747488267))) (node (node (lf 110511187435657) (lf 7852236853) (lf 131407546245323) (lf 102266795671606)) (node (lf 47830836371475) (lf 33539064438813) (lf 139104664576181) (lf 138553901154406)) (node (lf 1859747) (lf 15906480331) (lf 3244363) (lf 1859747)) (node (lf 7315234859) (lf 14094516378) (lf 100066027552796) (lf 7315234859))) (node (node (lf 13624500363) (lf 12282388631) (lf 139104396091627) (lf 15369453626)) (node (lf 1677901844) (lf 139100905971869) (lf 16712114393) (lf 1677901844)) (node (lf 56628540137479) (lf 133605092925651) (lf 3211625) (lf 56628540137479)) (node (lf 8781442908838841073806) (lf 827491) (lf 12482723870) (lf 8781442908838841073806))) (node (node (lf 720655664502898824) (lf 12953395353) (lf 132507057856689) (lf 138551351017536)) (node (lf 10537361555) (lf 1679561) (lf 3162371) (lf 10537361555)) (node (lf 3288670247) (lf 1761367) (lf 12214992950) (lf 3288670247)) (node (lf 132503030800529) (lf 128108608643271) (lf 12482723875) (lf 132503030800529)))) (node (node (node (lf 4764917767) (lf 133603213631667) (lf 136905372803273) (lf 100067235512366)) (node (lf 14161436819) (lf 103366643826858) (lf 68727597867123) (lf 1966181)) (node (lf 106113677893777) (lf 15638012103) (lf 3178801) (lf 106113677893777)) (node (lf 90067113590792198824411146) (lf 1117012018962530504) (lf 10201374744) (lf 90067113590792198824411146))) (node (node (lf 1812062219) (lf 16443154611) (lf 131407411962059) (lf 12214640694)) (node (lf 100615582834835) (lf 68723839311925) (lf 139104664330421) (lf 138554169589866)) (node (lf 1482915) (lf 614471) (lf 3293523) (lf 1482915)) (node (lf 1433647) (lf 1024029) (lf 117658213859356) (lf 1433647))) (node (node (lf 112160656171146) (lf 12953510069) (lf 1080994218402152652) (lf 133053390143546)) (node (lf 14563877013) (lf 4362567728) (lf 68727329366077) (lf 14563877013)) (node (lf 100617059377319) (lf 14430134419) (lf 3244397) (lf 100617059377319)) (node (lf 1450033) (lf 1876195) (lf 827422) (lf 1450033))) (node (node (lf 792721505079361672) (lf 1116998272919437480) (lf 132507124957360) (lf 1966147)) (node (lf 12550627475) (lf 1876173) (lf 3260675) (lf 12550627475)) (node (lf 11879653543) (lf 47834259308566) (lf 14362476630) (lf 11879653543)) (node (lf 32439284441139) (lf 127008828350631) (lf 1335363) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1002366c35d0711 0xe5c18146cf879e 0x1b460d381dc872f 0xa7a369c1530391) (w 0xabc2e346d5843e 0xfd40a4825c8daf 0x1b6e062838c8db3 0x4236ec1990395)) (q (w 0x148a36fc1350446 0xac416f45238ad6 0x1b8612184c685bf 0x1b8e25482b509c5) (w 0x45a010c0210075 0x8e411246e5815e 0x1ba622b84788dcf 0x1054375c16b0805))) (q (q (w 0x188431c866d08ce 0x12bc24c46ed8ce2 0x1bc622b84468ddf 0x42379c271028d) (w 0x3ec00846f58c06 0x187400846f781ee 0x17f62fe80108df3 0x14ca2fcc5f90021)) (q (w 0x1bee28982f50a0e 0xe5a379c2770de5 0x7f414843978726 0xf8c1f284e68dfb) (w 0x1c062fa80108dff 0x1bca381c16b04b9 0x1c1616586ad0c3a 0x17d632085f50de5)))) (q (q (q (w 0x143c10885010a49 0x1a2430181468a03 0x1c1e29582f48c07 0x1c260998135053d) (w 0x1c2e1f183e509d1 0x51a379c7090de6 0x1bcc30ec6ad0c3a 0x144a384c27104ee)) (q (w 0x125a283c13b0a0e 0x1c361ef851387ca 0xe2a387c2cb0541 0x4d412e471186be) (w 0x69c0ea47138262 0x1c5e25784968e2b 0x1c6634784150d15 0x1c6e0b5846f0811))) (q (q (w 0x173238ec16b03b9 0x197a38fc2b1055e 0x42390c5c9055e 0x1c4c00847238be2) (w 0x1c961e385e48e27 0xf9424a47278bd2 0x6940ec472987be 0x5c609881708e57)) (q (w 0x19642f180e90b85 0x1cbe191847e8e5b 0x1182398c44f08f5 0x904150446187c6) (w 0x15ac27b47338472 0x4ec001850b0e6b 0x1ce60c9819b0e6f 0x17aa39dc4a1099d))))) (q (q (q (q (w 0x6640e7473d893e 0x1cf639e85ec8e7f 0x13de27c84f70005 0xb8227cc49f0915) (w 0x66431947418552 0x54c1fa47438cc2 0x4dc1ef83d28e8b 0x14c02a844c87a7)) (q (w 0x1d2622784e28e8f 0x1d2e02780510899 0x139a3a6c4570891 0xaa4275474f893a) (w 0x115c2734751893a 0x1d561b984c28ea7 0x4ec29d856b0a15 0x121c227874e8eaf))) (q (q (w 0x1d6624e84ea8e9f 0xa423adc0ff0765 0xdc41b2475d8412 0x1d8622784ec8ebf) (w 0x11fa3b1c1530499 0x15ac29d476583be 0x13aa3b3c52b0a77 0xd741dc47698596)) (q (w 0x1db615d85ba8ed7 0x1dbe015802f071d 0x11e423e8189084d 0xdcc19283028ee3) (w 0x1dd619b83348ee7 0x13123bbc0550669 0x19ba3bcc4d90486 0x10ba3bdc66d078e)))) (q (q (q (w 0x127426c474f8e9e 0x634212477d881a 0x6040b8442589b2 0x423bfc25d02e3) (w 0x90417445918b22 0xc39a852a8f03 0x11b41e8452b85ea 0x81c39b473588de)) (q (w 0x4f4008478383fe 0xba40c38280827b 0x13641f287788f0b 0x1e2610f825c8f0f) (w 0x4ea3c5c21f054d 0x77c24046fb8df6 0x1e3e1b984e68f1b 0xc0a1e8c3df07a1))) (q (q (w 0xe2a01cc1430072 0xcbc1da479186ba 0x1b6e1cb86da8f27 0xe2a3cac18d09b1) (w 0x4ea3cbc38f063a 0x2c408945018a02 0x1e6e10f849a8f33 0x12523cec49f099d)) (q (w 0x1ddc1d8479f879e 0xb0c17047778766 0x8fc24984c28f43 0x10d4146848c8f47) (w 0x103424e84ca851b 0x1e9e0fa847a8f4b 0xee01183210075 0x13cc3d4c41508fd)))))) (q (q (q (q (q (w 0x77c206847e8f57 0xa7a3d6c2e509a2 0x44a3d7c23f048e 0x1bc08a47b181d2) (w 0x1ed622d84468f67 0x51a3dbc21f092d 0xccc22647b98972 0x1e5411c81468f77)) (q (w 0x12c41c884990f7b 0x1f0605e81128f7f 0xf0c31280e30ba6 0x1e2a3e1c3b70c3e) (w 0x106420147c58356 0x118c3e4c1650f8f 0x125425c84b5028e 0xbf431485f1079e))) (q (q (w 0xd4c1bc47cb89e6 0xc28285290a82 0x17bc31180bb016e 0x38c01e85d30226) (w 0xd9c2418625060e 0xf0c1db87cb0c56 0x16d23e1c3330f86 0x18d42f886f7077e)) (q (w 0xedc04d8499096a 0x1bde2f887c30022 0xc1c3e5c0bd06f9 0x18ac1e186250f9b) (w 0x17c400882210c3e 0x1bdc21c849b0ba6 0x6143dc47c38f86 0xf0c18c84010816)))) (q (q (q (w 0x1bdc21c84950f86 0x1bde27986290be2 0xedc2e980e30f31 0x1ef41cd85930c4a) (w 0x17c425887bf0932 0x14cc17a47b98c52 0x1ef624e84ce8a67 0x1e642c9826b028d)) (q (w 0x18a42f883b701c6 0x1ef424c82170ba6 0x174a3dfc6250c3e 0xc1c31987bf0f96) (w 0x18ac3dc83c30c4a 0x12c43de86328f73 0x1ee63dc8439092a 0x51c23181670f8d))) (q (q (w 0x125425c84b50f7f 0x1bdc3dc82fd079e 0x1bde31485f109e6 0xe223dcc1ab0dbd) (w 0xb41c547c38636 0x1bdc1d847c78712 0x1f3c21b84f48f9f 0x1f1c3e146f78dee)) (q (w 0x1f3e20683ee8f87 0x1f4618184590c5d 0x164a37bc6290dee 0xd643e847d384de) (w 0x100a37bc6f70c52 0x100a3e8c41d0302 0x1f5e20e87d582ca 0xbd23e9c7d30c3d))))) (q (q (q (q (w 0xbc18c452d8a5a 0x13623ecc4010806 0x12bc27347db882a 0x1f7e1e283ee8fbb) (w 0x131a298c53105e9 0x1f8624a849b047e 0xfbc1fa81790825 0xc1c3e784788fc7)) (q (w 0xf1427a83c30c4a 0x1f96232832f088e 0x13d23b3c76705e9 0x1fa631787e788ca) (w 0x18a418187e50c5d 0xec23f2c62b0dee 0xe443e1443f887e 0x125421f84f48fd7))) (q (q (w 0xdf23f6c7e50962 0x1fbe1cd85930162 0x13623f8c0bd049d 0x174c18387ef0f9e) (w 0xf143f683c30c4a 0x1f9431584b1092a 0x1dc623287708963 0x12c437b86290c5e)) (q (w 0x1f3e05283748963 0xa823f2c3730f85 0x10640a347ed8592 0x18a427a83c30fb2) (w 0x125431785f1047e 0x12c423583cf0936 0x17c619783028963 0x823f7c41508f1)))) (q (q (q (w 0x4dc1e840218306 0x8ae09a822a8307 0x130a0b7c13102dd 0xf9426243d187ca) (w 0xf5609b83d48987 0x6b2114c1350451 0x4cc0d841ad8266 0x6be09981ae8363)) (q (w 0x8b20b9c13102e5 0xf94260422d826a 0x89e09a82268983 0x1b82112c1350449) (w 0xf9426344c587ca 0x117e1f1845e898f 0x118a214c3e10851 0xf84213446387c6))) (q (q (w 0x1b8609a86e6884f 0x1dca373c3c30ed5 0xf943aa476b87ca 0x1cd609b87348eab) (w 0x6823b9c3e50f45 0xf6420841a18256 0x12ae1ee84aa8823 0xcb2186c2eb0619)) (q (w 0x4ac0d1432d85da 0x104e1ec84128347 0x842256c3dd0959 0x4b41074211825a) (w 0x5660948158841f 0x114a22ac3db08a9 0xbbc1a9445387b6 0xd46177835086a7))))))) (q (q (q (q (q (q (w 0x5720cfc12b033d 0x4a40ad415d8252 0xf2e09783ca82b7 0xf321e4c12f0791) (w 0x99c2fa43cd825e 0x1c2638287088beb 0x1efa39cc12b0e71 0x140c00147a38012)) (q (w 0x141628280028a07 0xa27dc4fb0005 0x13fc00144fd89fa 0x13fe285813a8007) (w 0x4ea285c50d0275 0x144409d450d8a1e 0xbd629782f48277 0x1452287c56b0a99))) (q (q (w 0x15ac28d45118ad6 0x13ee2b684fa8a2b 0x13f2285c56d0a15 0x15a429644fd8ad2) (w 0x14b62b2854e8a37 0x1432001c5650005 0x159417a450d8aca 0x14be2a5853e85eb)) (q (w 0x140a29fc54b0a8d 0x152c29845038a96 0x146629485188a63 0x42282c5290a09) (w 0x4fc00841318262 0x4de09b8010827f 0x42093c1270021 0x4d400841338266)))) (q (q (q (w 0x14a62ff8010826b 0x422a3c6050021 0x1824008454b8ba2 0x153e30a80108a9b) (w 0x422b2c6110021 0x186400845698b66 0x15b630680108ad7 0x51a008c5730021)) (q (w 0x340a340098012 0x3e0078146801b 0xf220a3c2f10795 0xbc41e643c985e2) (w 0x51e1eb81468797 0xf2a1e4c3d70791 0xf7c1ea43cb87ae 0xf561ef8734879b))) (q (q (w 0x1bca2b9c3710ee5 0xf8c3d145b38596 0x17fe12b86e08ba3 0x181600680090269) (w 0x6ba304c40f0df5 0x2643bf460d80a6 0x6bc1534611800e 0x1866005809d0c2b)) (q (w 0x1bce24b83710935 0x11e239ac46709e9 0x2dc282477388c2 0x141a3d1c1170176) (w 0x14142a942c18582 0x77c17247bf828e 0x1c8a3fac47d0fe7 0x1fde006800f0012))))) (q (q (q (q (w 0x11e23fcc2cb09d9 0xd241d947fb88ce 0x1ffe1bd80e30ffb 0xe3a400c1af0f15) (w 0x9e43fb4803862a 0xe32402c62904e6 0x2cc1bd48078152 0x202e01381309013)) (q (w 0x1582406c49d090d 0x1042229c4530a62 0x1c8a407c50b0aae 0x20461c587c7012a) (w 0xecc04a80550e45 0x204e1c587c70762 0x12ec40ac45f09cd 0x206607183b4902f))) (q (q (w 0x1f623e9c7c10fa5 0x9641c5481b882a 0x184604f861084b3 0xe3a40ec24707a1) (w 0x2074276481f8052 0x14d4186481d89ce 0x14d631487f6861b 0x1f3e25a83570f9d)) (q (w 0x20723fbc5070ac5 0x105c20048218f1e 0xba2411c30f08ce 0xc3c200482583f2) (w 0x7e41728620904f 0x11ac367482983be 0x20ae0fc847e8d9f 0xd1a416c3cf0fc1)))) (q (q (q (w 0xc26184837d002e 0x11ac417c3cf088d 0x12d41ab84949063 0x20d625b84969067) (w 0x14141958065068d 0x18b42e980bb0a66 0x17bc311862708ae 0x188c31382f4906f)) (q (w 0x14f43ce83529073 0xda441b86351072 0xc1c1bc837d0112 0x13cc2328776906f) (w 0x103440e82fd08f2 0x18cc273849d0996 0x20ec3ce86349077 0x20e429e83530906))) (q (q (w 0xd241b48089106e 0x18cc183837906fa 0x103426848378c4a 0x20a441ec47f1073) (w 0x20fe315857508ce 0xde41be808906a5 0x20dc41f863286a7 0x1bdc20b86ce906f)) (q (w 0x20fc217862c907f 0x51c1a98305067e 0x14c438385510a76 0x113c31586230c4e) (w 0xdc440e483f8c62 0xd4a41dc83b09ce 0xd6425847678ece 0xf02420c6290606)))))) (q (q (q (q (q (w 0x18ba2a2c51b0a8a 0x23c1a84837906e 0x111a421c489090e 0x1c8a422c459065e) (w 0xec41da835f01f6 0xce403b48478786 0x164c08d839700ef 0x14141c780ab0046)) (q (w 0x44c03080650152 0x189c3148533022a 0x16d41dd85ef0c46 0x20442ba8013077e) (w 0x15407b85d30e46 0xd741d883b301c6 0x20461df85b50786 0x18cc408879d0c61))) (q (q (w 0x4542e94849906e 0xca41da80e30682 0x208c31583c7085e 0xf343bb83550606) (w 0x113c22b845d0c5a 0x20dc1e186291076 0x18bc24188490c6a 0x1ba623286e89077)) (q (w 0x1ddc22e88290901 0x18d4268840d0dd2 0xf0c319862f0aea 0x212441d863106ba) (w 0x32c4014633906e 0xf0c1ae88129007 0x20de283855a9027 0x13d241dc3c30e69)))) (q (q (q (w 0x11ac27a48498786 0x40419983b69097 0x102c18f8402909b 0x214616582a2909f) (w 0x14aa429c0fd0541 0x8ec114485580ca 0xe3242bc2a70546 0xc8c37448598622)) (q (w 0xed404e836490b7 0x126407186fc90bb 0xd241bc46fd8766 0x186604f861890bf) (w 0xed2430c60d0541 0xcd41da48638652 0x1ddc1b2800b013a 0x219e20b86e890cb))) (q (q (w 0x133c3a8c75105c1 0x137626e842e90d3 0x1d3a017c02f02dd 0xecc1da83490652) (w 0x100c01784008e9f 0x97411c822a805f 0xd3c05b837e90d7 0xd1c1a5885490db)) (q (w 0xc1c184886d06f2 0xe541c883028613 0x215602981ac8723 0x1f6220dc41b104d) (w 0xc0a413c401063a 0x15d2437c39d0736 0x18bc31987ab1052 0x14e419645759096))))) (q (q (q (q (w 0xd0408a80470f46 0x17bc31186270612 0x1fa41e186250856 0x174c31885750c56) (w 0xbe420f87788aeb 0x20a642e83b08fd3 0xc0a42ec2410a69 0xf0c12c487188b6)) (q (w 0x1f64201802f06aa 0x10543f487d10ef2 0x3dc1d9425988ce 0x211c198872306be) (w 0x96431747238786 0x16d212cc6330c52 0xc5431a83bf0e46 0x119c1e684150802))) (q (q (w 0x105441383910c66 0x964319862908ce 0x210a12cc62f079a 0x1f8c183833f09ba) (w 0x1c1c2ac853b09bb 0x18ac1e383bb0a62 0x188c313863504b2 0x18b431886330992)) (q (w 0x12f429a42598aea 0x1c8e23387db0fa2 0xedc07187990fa5 0x121c1a483090652) (w 0xfbc20684d9093a 0x17bc3118627060e 0x121c3be83ee8ef3 0xe2c1c68349060a)))) (q (q (q (w 0x1d3c07181130152 0x18cc3bc86250786 0x18cc391862b078e 0x18b41e682590c5e) (w 0x1c8e31885d30aea 0x209c1c8845d08f1 0x13b23bcc467082a 0x1de4317477d85aa)) (q (w 0x145a3bcc6330c52 0x5e400e81590a06 0x21b43e5837d0656 0xc1c18483ef07ea) (w 0xf1c2f786230c4e 0x14141b4853282b3 0x2b40558065090e 0x139c0898115093a))) (q (q (w 0x5e62f786230c4e 0x38c0bc845d0c5d 0xe441cc874f0b26 0xf1c0ac86250786) (w 0x96439187790c56 0x174c31886330c52 0x5662ba862d079a 0x13aa0bcc32f0f69)) (q (w 0x112a12cc4bd059e 0x1e4c22d84ed0536 0x26c1144309865e 0xc2228bc29f0546) (w 0xf4a184c17909e6 0x15d618484f508d6 0x67e27f8515033d 0xfca2c9c21d04b9)))))))) (q (q (q (q (q (q (q (w 0xa822f7c4d9081a 0x11ea316c2cd0426 0x115c2328421030e 0x1de61b1849a8e47) (w 0xec23dac0af0225 0x49403f47d3866e 0xf0c3e98390908f 0x87c150487386ba)) (q (w 0x2046408815890eb 0x18ac43bc30706f1 0x21041a4832f1062 0x1252258c4b10dee) (w 0x18ac0c1830710be 0x134c258862f082a 0x18940ac86330646 0xeec41f44b19022))) (q (q (w 0x120c315846708f2 0x1d9a37bc6350c4a 0x18bc37b83070776 0x18d440886250962) (w 0x56424186230c4e 0x1bde43987dc8963 0xaa440282e10c41 0x56425884af09d6)) (q (w 0x1f7c42244b18c66 0x11943158841060e 0x1f7e2068415083e 0x14d2408c2bf05c1) (w 0x21060ac84970472 0x60c42084b30a69 0x189421084150fbe 0x18bc0ac84b11026)))) (q (q (q (w 0x20fc3fd47df8c66 0x14f41a983070c56 0x18943ef862f05ea 0x188c31383bb1026) (w 0x56425886350906 0xc0c22e87dc8c4f 0x2174275462b86b2 0x12c431384af0f2a)) (q (w 0x140a0acc63302b2 0x142c29044b1810a 0x205c18141e583ca 0x45407387a28a43) (w 0x18be12382a08c4f 0x18ce25382010911 0x14d2277c57309dd 0x53c1f8463585a6))) (q (q (w 0x2f408b47a3881e 0x1fee08087c48fbf 0x204e1b080c90715 0xc0a40bc3590929) (w 0x1e3e22b885b0f1e 0xe7e17b82fd073d 0xa9a3d3c4190f4d 0x1494107483f8446)) (q (w 0xbf422e881c9083 0x217617e845e90b7 0x18d242fc0af049d 0x11e231ac4eb04f2) (w 0x21ce22e84e709a6 0xa9a43cc1a50545 0xf3c226487b834e 0x21fe0c781d890fb))))) (q (q (q (q (w 0x220607780f10a09 0x220e0f081e309fd 0x4ea442c2ab05c1 0xa9a443c1e103c6) (w 0x1c02444c2a30476 0x222e320800f001a 0x222a446c0fd0545 0xdbc24a488b8012)) (q (w 0x1cc0ed488f86e6 0x224e1e7888e9123 0x11e244ac23b09d5 0x6c40ee489787ee) (w 0x226e05881169133 0xe9244ec1630805 0x222a1d1c3a305f2 0x3d408543a58c82))) (q (q (w 0x118c41740f585a2 0x1c0436f87789117 0x8642598496913f 0x228e0b181d49143) (w 0x2296151809b053d 0x4d2453c2090911 0x8fc11248a9812e 0x138a455c49b092a)) (q (w 0xc7418d48ad88a2 0xd7c457c38f0716 0x22ce1ae849a9163 0xd7424a823f0935) (w 0x22d4112849a916b 0xa8432948b786ba 0x77245cc2a90562 0x5ba45dc1330262)))) (q (q (q (w 0x1006200840b030a 0xa8c15382c70451 0x22fe0d6844c917b 0x1cda460c17110d5) (w 0x9320a6c155029a 0xf5c39b48c38412 0x119445f48c585e2 0x9c014840a917f)) (q (w 0x232620a8402918f 0x232e0ff82b5051d 0x1eda466c3c70911 0x13cc1da48cf895e) (w 0xea427a48d1889a 0xa6446848d3886e 0xa5c27548d189d6 0x1b8427388d311a2))) (q (q (w 0x12bc24b8495013e 0x112419b844c91a3 0x2356037857091a7 0xdea46bc06f022d) (w 0x9f430248d9817a 0x8e417b82ff0742 0x236c350830291b7 0x1bc2ee48db813e)) (q (w 0x237e43b868e91bb 0x1a2c32188090b45 0xd7446d839d11be 0x125c24a888f0692) (w 0x179c07485c691b7 0x23642f348e18cba 0xe0441386470e32 0xd241f3884b08d6)))))) (q (q (q (q (q (w 0x1cba1c0c8db092a 0xf8c3028303030e 0xea437084471142 0xe043f38465108a) (w 0x125c24a809f111e 0x1e5411c86048703 0x27c1c084d907c2 0x12521c0c497092a)) (q (w 0xc1c1a348d986ba 0x16ba471c6b111b7 0xac414748e58f42 0x23a603785d891cf) (w 0x23ae2c481ef0ce5 0x1a9400680090a9d 0x23be0f4860491db 0x195c00680090bf1))) (q (q (w 0x4cc09881d491e3 0x32479c00d0012 0x178400448f58bc2 0x23dc47a854a91ef) (w 0x754026880a91eb 0x3c478480b83b2 0x2296452880a91e3 0xa8a479c00f11e5)) (q (w 0x3fc40548a5914a 0x23de07e85ae9017 0x23d62f0800f11e9 0x2447cc00f0bf9) (w 0x23e247dc66b034a 0x23e63358009001a 0x23f60b480c304b9 0x23fe24b86f30989)))) (q (q (q (w 0x9fa480c46903a9 0x9560c0823904aa 0x102a481c84f0631 0xc1c3334905879e) (w 0xf3c20149078cda 0x242e120829e9213 0x24360c3818103a9 0x1302485c2391215)) (q (w 0x8e412e44c189da 0x244622b847a921f 0x141c489c553028d 0x245e1b088ae922b) (w 0x102248cc16904b9 0x119c0c1491b88d6 0xf1c321491d88ca 0x248612184ea923f))) (q (q (w 0x1132368c46d0da1 0xf843ec4923834e 0x69c486492585f6 0x24a61638920924f) (w 0x24ae1c587c70199 0x24b6463816d03b5 0x76a0b0c1611121 0xed2497c0250056)) (q (w 0x6c2498c33301f6 0x24d60ed8933809e 0x24de0c38181121a 0x38249cc1f711e9) (w 0xb444464037806e 0x40e02a81029277 0x24f625e82cf09d1 0x176249fc60d0e65))))) (q (q (q (q (w 0x9e4154894185c2 0x17724a1c4d709d6 0xc1418383490712 0x1c9c0a983f5090e) (w 0x11a423385d30bc6 0x175423f85e909e6 0x1274257826d030e 0x10844a187230f2a)) (q (w 0x904275472391ea 0x1c8e3918943897a 0x13aa4a2c0fd0765 0x664218494785ae) (w 0xc8c18e86ce9293 0x253620e84029297 0x58c112800b117d 0x23d420c840302ca))) (q (q (w 0x11ac226888b0f72 0xf0c1d947b9879e 0x213c4a7c319117f 0x11ac47a81ad02c6) (w 0x86c04d8057079e 0x23d210dc007013e 0xd6424a84b9031a 0xc4c3ec832f0606)) (q (w 0x178410d854b062a 0x86e02b83cf08d6 0xc4c47a818d0fb1 0x86c10c86df062a) (w 0x86e02b83cf08d6 0x1f6618a83610a95 0x17c418983630a95 0x15c10d849b0de6)))) (q (q (q (w 0x152a10dc3cf0bc2 0x23d22f8c3630666 0x125424d823f0302 0x11ac189884f0be2) (w 0x26c4a74951879e 0x17442a5494f800e 0x125425c84b5129e 0x1bcc224833306b2)) (q (w 0x86c46989510606 0x86e1e785e108d6 0x20cc24a84b90f71 0xf3c17e86f306ae) (w 0xd5c43887e086af 0xf3c2f083150fb2 0x17421abc21b1062 0xd6424a84b9096a))) (q (q (w 0x21142f345d185fa 0x178418c85d10606 0xf3c235821b1062 0x1b9c02983568ba3) (w 0x11ac10d844d0ba2 0x77c03c4357879e 0x174c0e781c911aa 0x63c3a581a90096)) (q (w 0x524190821b089a 0xf3c2358357109e 0x126c04d83b68ba3 0xc4c2e8854b06c6) (w 0x86e1e7821b06ae 0x11ac189c7d111e9 0xd5e10d84b3079e 0x23d2189c4b30625))))))) (q (q (q (q (q (q (w 0x11ac10d82170fae 0xd5c1c045d1879e 0xd5e10d83cf0ba2 0x86c1ab8313092d) (w 0xc0a10dc3cf08d6 0x222a189c459082e 0x12dc189842905ee 0x125c37984b306af)) (q (w 0x20c420088f5042e 0x178400280570352 0xf3c235840b030a 0x152a1c0c21b0d9e) (w 0x125c0d6809f02da 0x174625988a1092a 0x8642a5816d0359 0x1d2e24a8497013e))) (q (q (w 0x17443a584b906ad 0x6142f0843d11ea 0x1b3c1e7846b0816 0xa821abc3810436) (w 0xd5c41781ad075e 0x178425c87e1048e 0x17443a5823f096e 0x11ac10d840b0702)) (q (w 0x5b42f843af879e 0x12e425b87e1075e 0x102c2f085d10e96 0x20bc1c0821b079e) (w 0x61447a846b06ae 0x1b3c1e7846b0816 0x8e424b43578436 0x102c0c288f5096e)))) (q (q (q (w 0x11ac1e7821b0d9e 0xebe46984628703 0xf3c1ab84490702 0x12e440b438188d6) (w 0x17841c0831311ea 0x86c367840b030a 0x11ac1e783570892 0x47c025805e8437)) (q (w 0xbdc190807d00f2 0xc4e0c488f48097 0x8aa190c3c707e9 0xd5e11f8493013e) (w 0xe061c4831f0f85 0x13d2027c04f03a9 0xf0c1c6446388da 0x13e02781da8927))) (q (q (w 0x23d219dc33b00b9 0x76a2e8c27904e6 0x11fa2f8c189030a 0x58c479474b8842) (w 0x22a23dcc3df0306 0x1f4615082a3034a 0xc0a3ebc46f09e9 0xf0c36644bf897e)) (q (w 0x1f6623288448d9b 0x1e9a3f7c4670fdd 0x3c30247a788ce 0x205e23788a28c0b) (w 0x2462417c4651221 0xe4c3e748318196 0x1f3e17d87e88727 0x1f823f4c12f1189))))) (q (q (q (q (w 0x4a40a647298e52 0x18261ec8608829b 0x346068800701a5 0xb8a069c1f11009) (w 0x195c47847e1855e 0x1bcc2638496900b 0x207e012881e898f 0x1c72422c16910d5)) (q (w 0xf1c1f8471d88de 0x222e49a81d490e3 0x76a451c2f708c1 0xf2a462c0610292) (w 0xf8c23d48f18aa6 0xc1c35b491187c2 0x109e45184269233 0x10a2451c21711f1))) (q (q (w 0x1c6a214c403109e 0x6b238dc40d060a 0x6b6224844700ae 0x13aa1d7c3af0891) (w 0x3c45d493585b2 0x34007856a9177 0x102a4a7c6a90012 0x127c34a49039206)) (q (w 0x69c45249518d22 0x255621d847a92a7 0x1ab24abc21f11fd 0x256635486a5093e) (w 0x15ac37c849f11d9 0x2564004800d001e 0x34007813692b3 0x18124adc3df0012)))) (q (q (q (w 0x3c098495d8426 0x130e1b884c292bf 0x2586362849f0d81 0x149a4b1c1b5033d) (w 0x127c325450d8a1a 0x69c23688a48a4f 0x2236164888c92cb 0x14124b3c35d0f8d)) (q (w 0xed2072c0e701ca 0x404153496981fa 0x11a40f981d892d7 0x25be03981dc92db) (w 0xe3a4b8c095054d 0xc741d349738786 0x13b442e83d092eb 0x5a40ee43d189d6))) (q (q (w 0x109e213847e90bb 0x16bc16583bf0bd9 0x82412749778592 0x242c486895a92f3) (w 0x98c136895a92f7 0x25fe16782a092fb 0xc62317c62f0f6d 0x15c37349818786)) (q (w 0x3c2c846e780a6 0x168400485a1001a 0x24b6279892c9307 0x3c00680090ad9) (w 0x2409949858d3a 0x256c2634987801e 0x262e13482651313 0xba4c6c15307e1)))))) (q (q (q (q (q (w 0xf8c23c498f882a 0x263431a499187c2 0x103413483a511e6 0xf1c23984d508ee) (w 0x242a784150a9a 0x181438b800d001e 0x115c4c2895b07c6 0x2402239c27904e6)) (q (w 0x4cc098853501a6 0xf8c007800d0012 0x2522069c27904e6 0x119c0174477878e) (w 0x2406165829e8c6b 0x18d42a68477100a 0x4cc23980d3037e 0x244c287170a9e))) (q (q (w 0x256c0068605001e 0x9cc1f1844f08ae 0x230a069c27904d2 0x11943a6447382a6) (w 0x2404239880488ef 0x4cc2a6871711da 0x256c13483a5026a 0x23b24c6c27304f2)) (q (w 0x264e370871708e6 0x256c13483a5050a 0x13a24cac27304f2 0x265432b89978596) (w 0x263400483e50d32 0x2636069827904e6 0x1a644cb89931009 0x34c4c6800d07ca)))) (q (q (q (w 0x9e44ad8269074a 0x2364352498d84e6 0x256c13483a508e6 0x136418083a10d32) (w 0x201413d82fb07c2 0x263400783e5132e 0x34e139827901a6 0x34c180c4150c69)) (q (w 0x9e44ad8269037e 0x244447940d384e6 0x14d40f88469131b 0x34e13c827301a6) (w 0x14d605e80af0b39 0x264e31b81990c89 0x1401381b103b1 0x1654058863c932b))) (q (q (w 0x2bc2d145358a6a 0x242a6499782a6 0x1a6634c800d001e 0x10ca4ccc00f11d9) (w 0x1ad24cdc44f0652 0x100a4cec64b02a6 0xd741d9499f88ce 0x1bc1a349a18786)) (q (w 0x9424d2c3071347 0x86441a49a7817a 0x13341f588c29353 0x26b627586949357) (w 0x26be1f283e109b1 0x21524d8c1ef05d1 0x111c225830908da 0x215610f84988897))))) (q (q (q (q (w 0x26ce1ea8441035d 0xb024dac3bb0a61 0xeec29942c1857e 0x127c2548914936f) (w 0x245600e815a8953 0x26e620185f10851 0x13324ddc3330de9 0xd8c3ad49bd92a2)) (q (w 0x13fc288815a937f 0x27060d481d882b7 0x213c20588c70631 0x1cae038872a9387) (w 0x13da3abc75706a1 0xac417049c581e2 0x25324e4c667138f 0x2724329494d82c6))) (q (q (w 0x27360f686029397 0xfba398c40d0e61 0x11a434749cf867e 0xa4c030887e93a3) (w 0x9dc301487f822a 0x1840ed49d384e2 0x275e4e884f493ab 0x15fa4ecc46909e9)) (q (w 0x60430149db83de 0x76c2bf811f0f02 0x274c29a811700c2 0x194c07485bf13b6) (w 0x21fa4eec4f31396 0x275c27989dd13b6 0x21fe32989cb0bba 0x276c174811f0afd)))) (q (q (q (w 0xaec15485bf1396 0x93a43fc87f0ca6 0x2e427b49cb8a6a 0x277616b860293af) (w 0x20ba4efc4b709d5 0x61c4ee49e18832 0x7b44ef860293c7 0x278c347887f0d2a)) (q (w 0x11ea4f1c87f0d2a 0x125a4f2c469031a 0x139422b888b0f72 0x11a443f869513ca) (w 0x21fc34a89dd05ae 0x180a272c9e30d1e 0x13b425b8457126e 0x21fc34a846909d6))) (q (q (w 0xb82272c4e50d1e 0x194c2df87b9855e 0x93a272c4e50cce 0x5f426642898512) (w 0x12b61b584ac93bb 0x56a4f1c51109fd 0x9344bc801d02ee 0x56e15582ad0412)) (q (w 0x7624f2c2e10ccd 0x26ac0ad49e780c2 0x1804343869305ca 0x1a4410484890cce) (w 0x9f4301415b8c7a 0x6fc0ad84bd1357 0x1a5415484eb093a 0x13944f2865310fe))))))))) (q (q (q (q (q (q (q (q (w 0xcee08d833a82b7 0x8fc085810f09e2 0x89c005809b0122 0xcec0874227845a) (w 0x2c04d80910216 0x13b424883571156 0xabc2df822709d6 0x194c0ad89e50552)) (q (w 0x246333887f0d2a 0x7f410484e50d21 0x272a0adc63d0ca6 0x56c2ee863d0122) (w 0x56e25784ea8123 0x24da113c2b709fd 0x8b60c68469105e 0x180a19dc2d31241))) (q (q (w 0x1a5419d868f045a 0x2444ed809110fe 0xcee13c86028123 0x1a521abc0d30d1d) (w 0xfc2272c6531392 0x7e42bf44f18826 0x13964e984e490ff 0x1672455c14b0499)) (q (w 0x18f403786e509ca 0x94a272c0910c4a 0x17724e4c1cf0222 0x3bc4e244e589ca) (w 0x5440a584ff138b 0xa3c46589c90572 0x2d44eb48cb852a 0x5440a587829397)))) (q (q (q (w 0xa3a4ebc191032e 0x23c43d149db8332 0x23c610387830a0a 0x1f6a4f4c82f0d1d) (w 0x12b424649eb904e 0xdb425544ad8912 0x78c2838567099e 0x93446182870392)) (q (w 0x12ae15582ad02a6 0x5c0f180670f05 0x94414381cf0392 0x18043438679049a) (w 0x1e9420149ed855a 0x27be23583cf092e 0x1a344f8c4550861 0x158c0fe828713de))) (q (q (w 0x180415686870a0e 0x20e420149f38556 0x27d6349846b079e 0x10d414a80470961) (w 0x93c4fa868d0332 0x13fc287814713e6 0x5240a8814b0276 0xaac156848313da)) (q (w 0x279434984ab0d16 0x189427284db0cce 0x1804329863d0122 0xd42258c6790d0e) (w 0x122424684a10112 0x115421949ed8a5e 0xa540428503008e 0x158c4f683c90332))))) (q (q (q (q (w 0x4ec27f85070a1e 0x93c46188ab02a2 0x12ac25886910412 0x18f430086870cf2) (w 0x139426d80910c4a 0x194c4f282ab055a 0x26b2255c6930cce 0x1a42258c48b093a)) (q (w 0xaa40a9815b1186 0x11c3b08432935b 0x140c04684b093e7 0xf240cc829513e6) (w 0x141c2878567095a 0x5440a5813b09fe 0x56c34882091186 0x18043438679135a))) (q (q (w 0xaac15682a909b6 0x199c4f284ab0992 0x244312863d0ca6 0x4442ee44ab89ca) (w 0x16fc07485dc8963 0x73c2588250935b 0x27de0a989f58526 0xfcc0ef840d13d1)) (q (w 0x94400b801f039a 0x27dc0cb819111e2 0x180434386790d1a 0x6644fa43f382a6) (w 0x1d8c10483f291e3 0x26ea1f9c15311e2 0x180c427816706c6 0x63c43e88d30606)))) (q (q (q (w 0x20d424d86f313ea 0xf3c235868903fa 0xfcc34588f10d1a 0x1d844a44167849a) (w 0x27cc2818551028e 0xa4c34689ad05aa 0x7f410389d713de 0x120c30086870cf2)) (q (w 0x23c60a881490d16 0x11ac1e7874d0d1d 0xa3c346818f0e9b 0x1a2c0b388f113b6) (w 0x128c244416787e6 0x23c62a8813b0792 0x23c428180ef0bb9 0x65c0c888c302a2))) (q (q (w 0x1d744ed828f1156 0xfcc0b386910412 0x194c30086870cf2 0x139404886250c7a) (w 0x11f20b3c6930956 0x1a3c1f9c45708ca 0x4642ee49ad83be 0x19c00b87829377)) (q (w 0x1804343867904a2 0x27a6090807c93af 0x24431289ad0391 0x9cc19d49ad89ca) (w 0x1b8604f86e08677 0x59a3abc36b0ead 0x140a0b3c4ab0676 0x7224fac06900c6)))))) (q (q (q (q (q (w 0x13424fbc1b90322 0x73c0e489d702fa 0x54c4fb8693050e 0x8924ebc153049a) (w 0xcec4eb49f9813e 0x18f40b384ab0ca6 0x277219dc0910c4a 0x10c2748783093a)) (q (w 0x1e0e4a48435089e 0x1e0c1e287bd092d 0x94400b89ad0d1a 0x7f414381cf0392) (w 0xaa430086870cf2 0x230c348869313ee 0x18f4048862502ce 0x18f412684e50ca6))) (q (q (w 0x252402187be8f07 0x6e40de86dd0866 0x51c22a89488f7f 0x13fc283850f0ac6) (w 0xa1c4f7868d0f7e 0x19e40fe81ff040e 0x1a2c26d86010d0e 0x120c0a581510292)) (q (w 0xc0c25a84ea83ff 0x11ac1e7884f02f2 0x158c22a450f8d12 0x10d4023884f8a0a) (w 0x141448984db1292 0x19e412780850f7e 0x1a3415489f30c02 0x1a2c15482950a1e)))) (q (q (q (w 0x1d34346450f8906 0x7fc287818f0332 0x7fe0a881490d16 0x141c287c237099d) (w 0x23c44f683c90aa6 0x1a1c25881cb0372 0xa2410482950c02 0x1d3610482950856)) (q (w 0x13dc0dc850f09fd 0x25e425880850dba 0x27cc30086870cf2 0xaa414a874d0d1a) (w 0x141a258c6910412 0xf2424585530946 0x26ec47889ed0112 0xa2c0e388f10a06))) (q (q (w 0x12c40cc81970322 0x52c0ff86910412 0x19e4349878302a2 0x18f432986010d0e) (w 0x59c27280910c4a 0x12ac27283570676 0x59e29a85dc8123 0x64648d83cd080d)) (q (w 0x221a0cbc3cf1205 0x9b430141c7936a 0x108430141ff84c6 0xd5e0fb86028677) (w 0x1a4a116c1ed0459 0x12ae333868f0f5a 0x12ae25581ff0121 0x12c6130826b0c05))))) (q (q (q (q (w 0x1f52287c0bf0de9 0x85c41a474d831a 0x1efe3fb84548f07 0x10d23eac41708fd) (w 0x119434747f7878e 0x23c64e88624906b 0x237632988dd0db9 0x45408b801d1389)) (q (w 0x1774489c06f039e 0x1a1c33c88dd1106 0x194c0cc82ab0c02 0x20d434682e111e2) (w 0x23762ad84f0906b 0x20d433348f18a0e 0x8843bc44ab8956 0x97c13286028ef3))) (q (q (w 0x269a41ac0910956 0xa82462c7df118a 0x38c0fe891b8e82 0x15c405e87c1049e) (w 0x9724d6c57b0aee 0x3c004800d0262 0x9842c089bb92ba 0x26b606d89ad04d6)) (q (w 0x45a16dc2db0541 0x16ea4e8c1db00c2 0x16da4ebc677077e 0x142407949dd877e) (w 0x18c04580f389fa 0x44c2de85b102a2 0xefc4d3824f022e 0x16ba031c9dd017a)))) (q (q (q (w 0x18e0318509877e 0x17b42d8c0bd11ad 0x16f614280630c9a 0x16dc2da87f31189) (w 0xefc2d7828500c6 0x9ac13089ba80c7 0xefc2e080630b6b 0x1ccc16d406393ae)) (q (w 0x44c12780e303fa 0x16d432645c1817a 0x18c35685ed0b82 0x26b408d80db00c7) (w 0xe94210864681b7 0xbac177837e8b83 0x7140ed815886ff 0x1ab60ef80610292))) (q (q (w 0x25ba162c50d0589 0x7f43f8450d834e 0x25be0f58160918b 0x45a4d6c045039d) (w 0x26ee2ec815911d2 0x27b62b783bf0b19 0x36e06d8121023a 0x1f7a20ec41d0811)) (q (w 0x16c18149ef8d5a 0x27de03785d493e7 0xddc29a80b30b1d 0x73c0f1815c93f7) (w 0x11c02289a50396 0x45429980f30a32 0x1bc05d80b70776 0x2c446b451991ae))))))) (q (q (q (q (q (q (w 0x261e006898693fb 0x13b24ffc3690a89 0x54c0e64a0188ba 0x28160fb86049407) (w 0x281e36184570d79 0x27be27989ef05c9 0x28260a983070641 0x1d04505c861053d)) (q (w 0x283e3528998941b 0x1122508c5b10749 0x284e279895b130e 0x23d250ac7230bcd) (w 0x10f40d74a1784fa 0x13b42b983b700ae 0xb4407e84eb0542 0x16c42f54a199276))) (q (q (w 0x286e3a884cf0c96 0x11fa3acc759099d 0x45250ec3030846 0x189c2994a1f81c6) (w 0x288e0378a21877a 0x1dd2512c74109d9 0xa8221ec057087a 0x1b123bac70b0c0a)) (q (w 0xa9a513c5c70586 0x9d44d54a29930e 0xf0c2bf49ab8786 0x1a541df85be9457) (w 0x199a517c3c3145b 0x39c08a4a318786 0x7f412784ff1396 0x39e0ac806f1416)))) (q (q (q (w 0x39c519c2bd05c1 0x180c0ba84ed08ae 0x19e4300863d0d1e 0x56417281e10d0e) (w 0x282c11f84ea81cf 0x1a3c07384ed08ae 0x14ce1de853281cf 0x17742df874101cd)) (q (w 0x1c7c17040e78cce 0x28de0748114946b 0x288251cc0bd1375 0x1bc32a86510bee) (w 0xa4a510c1590bae 0xaa43ac4a3b8332 0x28fe1ec84ca947b 0x261c14f4a4187ba))) (q (q (w 0x282a521c70b0c0a 0x27bc4d34a458432 0x344ae897e93df 0x29262c08008948f) (w 0x460088581001d 0x292400885810019 0x9f450886028023 0x160607e81590e66)) (q (w 0x17cc31d85190c99 0x56414285b10c7e 0x29262c08a19020a 0x61c279847f0d1d) (w 0x1ccc13f8a49031a 0x26da13fc0fd0b02 0x1e7447645818582 0x87c10e861d129e))))) (q (q (q (q (w 0x3f450c862d0542 0x9fc137826b0e82 0x18b60378a1e84ff 0xa840fe87f10749) (w 0x9d413e8a1f0e82 0x23b64d5815900de 0x16f24d5c23f0c09 0x23b413f81591436)) (q (w 0x16f40738a2c8b7b 0x18b40ac40e784fe 0xb6c12b80628b7b 0x39c2de84f304c2) (w 0x1d043ba406384fe 0x16f4031826b04c2 0x18e07384b101ce 0x56413a827d1421))) (q (q (w 0x39e13780630956 0x193213fc5b10c6d 0x9fc2d882db938e 0x192a13fc4ab02b2) (w 0x12ac4f784b190d2 0xb0c28c427f84fe 0x201228cc24905c2 0xb1411785bd84d6)) (q (w 0x195432885f71446 0xb9417081e303c2 0x17dc32886550a32 0x281c3a189128a33) (w 0xac444186cb09da 0x1a9c34182a90556 0xb9417081590c2e 0x27d2328c1590a32)))) (q (q (q (w 0xdb42a246838116 0x1a143558743899e 0xaa415782b10eb2 0x9fc28c865105c2) (w 0x56403184ab01ce 0x90c26040638786 0x271444284fe81cf 0x8a413e800e84ff)) (q (w 0x130607e82750542 0x270a28cc1fd0499 0x228447a465189e6 0x178a342c7ab0306) (w 0x17a41e68a09131e 0x77c279874b0d0a 0x1a162ea85e50bce 0x1a143bac83d0bd5))) (q (q (w 0x17742f381df09e6 0xf144508a168d0b 0x178c0a9830707ea 0x1304472421b8436) (w 0x17b42ea85e10436 0x86e03185dd0ba6 0x179c0ef84f31079 0x174c342821b0bd6)) (q (w 0x179c34283f300c6 0x174c17281df0bae 0xc1c1fa421b80c6 0x13cc13787748983) (w 0x18c17285e703be 0x115c276421b8436 0x1d041e1821a8ba7 0x1a1616686028437)))))) (q (q (q (q (q (w 0x34004800f0ad1 0x1eae4e385ec8eeb 0x17aa476c275142d 0x18c3d588ed0eb2) (w 0x3c2b240638436 0x18a10dc00d0012 0x13cc0d640638e82 0x1254370849691db)) (q (w 0x12544fc84968dc3 0x39e07384e89227 0x18e42ec8a390ccd 0xeda4c7c0630786) (w 0xd2c29549c38692 0xde419581550697 0xc1c4d2886d0642 0x9ac13088f890db))) (q (q (w 0x1cfa031c063131e 0x1acc35d806f02a6 0x263e32f85e90c92 0x2424f7c15310e1) (w 0x11cc35749f98786 0x27e2503c65b0c8a 0x9442eb8a11817a 0x24250cc1531186)) (q (w 0x17cc31d83c310da 0x21b650c85d50c7e 0x178c3218a1112f1 0x263c503886d0cb2) (w 0x263e1658a4290db 0x18c13b827110da 0xf0c2724a0782b2 0x28662d885e49423)))) (q (q (q (w 0x1a4250dc3c30d1a 0x286c3224a238786 0x28265048a2e9437 0x282416488610a2d) (w 0x286c0a9824d03fa 0x564503827110da 0x21b603185f500c6 0x282635a879d0d6d)) (q (w 0x18c13d8a0710da 0x1a4405e85e890db 0x1acc0a982510786 0x21b60ac886d0c92) (w 0x19141e18a190121 0xc4e0378312940f 0xbc18986dd1009 0xb54174827703be))) (q (q (w 0x4762798271023a 0xb560ef88d50db9 0x16e41e18a210121 0x23d407487748627) (w 0x9dc138802f07c2 0xc4c0cc8209052a 0x21b41e684f3023a 0xc4e0ac8063140e)) (q (w 0x1bc08e8a370b6d 0xf3418986370baa 0x5640318a0710da 0xc4e05e8978823b) (w 0x19141e18a1909c9 0x17ac39e84cc8eeb 0x281c05e8a10940f 0x9dc4bc802f081a))))) (q (q (q (q (w 0x1392503c4f304f6 0x175c03783c30fbe 0x4740ac8063140e 0x15da272c3cd10da) (w 0x240c328802313d2 0x73c0ef81490816 0x66403783c30396 0x1dd427286370baa)) (q (w 0xf340ac806309e6 0x261a08ec11d10da 0x9c4017851707c2 0x253a017c4f304ee) (w 0x9ec13b87050f3a 0xbe031802f058e 0x139609080db1455 0x21b41e6802f0239))) (q (q (w 0x1a442d885e8805f 0xbc32481590786 0x4761388008805f 0x267432589a70bd5) (w 0x1c1624e89f9099e 0x2442bb87df0ae1 0x244a3bac8d50786 0x9ec0ac82710e0a)) (q (w 0x1c16031802f0306 0x1b8424e84cf129d 0x18c069827704e2 0x9c44ad486d805e) (w 0x18c436891384ee 0xf94004816e90db 0x9dc13886e10852 0xbc03184f304f6)))) (q (q (q (w 0x18c489886d0e0a 0x1c1616984ea82df 0x29140fa86051415 0x18c2d9816e90db) (w 0x269e123849682df 0xf9430249e98476 0x9c44ad88ff0dc2 0x18c13d86e184ee)) (q (w 0x1ae24fcc16f005e 0x1dca503c65d0332 0x21b23b9c2ff07c2 0x21b63c08145058e) (w 0x9dc4c4c6051311 0x1812508c4f31222 0x7d44ad84c70ee6 0x21b413d84f31422))) (q (q (w 0xf0c301477380c6 0x1dcc27984e490db 0x27e40b7802f00c6 0x9dc350898889cb) (w 0x5bc272827104f6 0x175a017c063005e 0x99c017416f80de 0x244c476402f80c6)) (q (w 0xf8c4c344e588ae 0x284c4ac87488ee7 0x9dc13d86e10c3a 0x244417482a904e2) (w 0x1dd409081f909e6 0x18c01784e502b2 0x6b41f1821a89cb 0x9dc01784f312b6)))))))) (q (q (q (q (q (q (q (w 0x139603184e504e2 0x181422683ad1451 0x9c4488895b130e 0x1b8627981f904ee) (w 0x13cc17480db0c05 0x16c443640db8786 0x9c406d85f512ee 0x180a06dc5b304ee)) (q (w 0x17d447a83c30fbe 0x36c0fa88d504e2 0x18c0ac802f0dc2 0x1a844c340db89ca) (w 0x13cc2d9895b075e 0x1394031802f04e2 0x99c031827701b6 0x1a8410d402f80c6))) (q (q (w 0x36e18386b080c7 0x23d210dc9fd1305 0x28c2272c26504be 0x17d62ec859913fa) (w 0x97c436821b11e9 0x171a10dc1bf005e 0x86a370c6c5077e 0x26244cc421b84ca)) (q (w 0x1dd63ce8a0e8e93 0x6fc017821b0be9 0x17d63ff81128437 0x181438b47ff8162) (w 0x1e6c220880090db 0x2c3088095107e 0x86c3ff4441819e 0x115c0d6461185ba)))) (q (q (q (w 0x223c39441ad88ca 0x1f9617c87e48e53 0x223a3ffc43f11fd 0x22bc18883a7087e) (w 0x1ffc12b838f0716 0x10fe1ae84f51096 0x1dda3f2c7e50989 0x276a262c4c505fa)) (q (w 0x1a4c34684cf09c2 0x2362329c6950ca6 0x7f4329835d0fca 0x1cd43f38183098e) (w 0x9a412f82dd0436 0x10fe134843e8ca7 0x1c4c3f2c0550761 0x88412b88031342))) (q (q (w 0x131424a84990306 0x194c347835d087e 0x35416e821b04d2 0xffc1c742578c22) (w 0x10fe17e83a687ff 0x131610f825f1315 0x184606480cb026d 0x253a12bc4c504ad)) (q (w 0x235a262c61d0eea 0x86c39a46538152 0x97c262477585ba 0x1b0212bc25704d2) (w 0x1afa134c6c50f3a 0x95a262c6630332 0x9a4361425784ca 0x1814004877e84d3))))) (q (q (q (q (w 0x34004895e8fff 0x99437f87fe9003 0x6fc3ba865304be 0x25d41c7425784ae) (w 0x99403146538716 0x95e12b877584be 0x1ffe0fa841908fd 0x233212bc25709c9)) (q (w 0x139636086b912c2 0x99c132825f1305 0xf1c3a7425784ae 0x1d3e1a4894484cf) (w 0x5960b281890805 0x1f22425c3c312cd 0x11ac43e47c988ce 0x23b612489fa90fb))) (q (q (w 0x2482375c46f0dd5 0x119c3ea49218482 0x18be109862e8fab 0x67a4acc3d512f5) (w 0x4ac4b1419f8256 0x114e1ed845292bf 0x1efa254c12f0951 0x11b428643db87b6)) (q (w 0x12a61ee84a88a1b 0x1ac2225c45b0895 0x12fa22dc6c309ca 0x13960a284eb10b6) (w 0x178a3dfc0fd0fd9 0xdfc33c47ed860e 0x3c098890292c7 0x2102007c009001a)))) (q (q (q (w 0x109c23e48418006 0x11a43c0898c884f 0x259e132815903e2 0x16e24bac3d512ad) (w 0x5624bbc663077e 0xd741d8425784ae 0x26264ec825692f7 0x1b5610f88610da9)) (q (w 0x1dd24c5c26511e5 0x2543e847759312 0x26360af804e9313 0x194a4ccc0711381) (w 0x884064849906e6 0x22c2409c3611026 0x18bc26348b18192 0x18be10f87c50306))) (q (q (w 0x11043e2c1710f11 0x110613484f512ea 0x19724e0c33308e1 0x19c44fcc6c5138e) (w 0x11063ba844113f7 0x1594508c1010c5d 0x9a622082691026 0x9a4220c77513f5)) (q (w 0x2fc0b8859284d3 0xed44e084f482e3 0x1b141df85c701f2 0x3e613481710aca) (w 0xf1c2e3874f090d 0x118c35886b9077e 0x3e436289610d82 0x164e063871281f3)))))) (q (q (q (q (q (w 0x2844409c13712ad 0x3e427a897502e2 0x27c43540f984d2 0x3e4220417184ba) (w 0x9a602b83b481f3 0x6944b54441854e 0x110610f844092d7 0xa8c150821d0265)) (q (w 0x143e063850e9383 0x9a4508c7410545 0x2702509c7750ce2 0x1dd43388a130e82) (w 0x40407f85649427 0xd1a509ca131433 0x10d403781cf07da 0xca419986b9140e))) (q (q (w 0x1f840e1829287db 0x1f862e38115055e 0x5642f383ed0769 0x179a1f6c6b11426) (w 0x19c40ac80fb0fc2 0x1dd41f680e30cba 0x269425543ed9426 0xed41d9832906be)) (q (w 0x1f862b287750bce 0x1f8407187b30bcd 0x1ac4509815907da 0x11b40d487ba87db) (w 0x16462c985908f77 0x164e0d3821d054d 0x4f409f80d50505 0x69450845918b22)))) (q (q (q (w 0x5c04384f68fc3 0xef408a82910e0e 0x171c47082af0f62 0x179c34f867f0c1e) (w 0x4143a147b18cba 0xf434f867f0f62 0x1dd433884db0fc2 0xd241af88de8e87)) (q (w 0x3e43a185650766 0x40407cc6b107da 0x1d0e3dc85c687db 0x19c41f6865d01f6) (w 0x1d0a1f6c0f90eea 0x159407f865d01ee 0x3e43ba867107da 0x11b44cc40f98d86))) (q (q (w 0x4b4097848c87db 0x1ec6038896c8e87 0x164c0d38135054d 0x4b414a85f68b27) (w 0x1e94374412d8256 0x7b44c647538ea6 0x1f864b685888f4b 0x132c27181bb0c11)) (q (w 0x127c15882df1022 0x20440e348df8776 0x21e44e041c785be 0x121c3a785ba90f3) (w 0x19bc1e3874f877e 0x23863ba86730cda 0x132c1a483e906f1 0xefc3a785bb128a))))) (q (q (q (q (w 0x2124339849f0cce 0x19b407c88e108ca 0x19dc3ba8673093e 0x1e7437c43e98eea) (w 0x9a4151474f8a9e 0x9a61f487411382 0x19cc3a982670cdd 0x9a4133c8690cda)) (q (w 0x19da134c77501f2 0x17b21f4c6730f3a 0xb8426788d709c2 0xfa400588c10152) (w 0x1d4e3ba826902b2 0x1e7426287f70d7d 0x19640e386b691c3 0x184c0e3498d8c0e))) (q (q (w 0x2634470865f0d92 0x2904255837905d6 0x23841af874e91c3 0xed41a483290ea6) (w 0x9a41f481590766 0xc1c4c647538eea 0xecc1a4837905d6 0x23860ac84ab1482)) (q (w 0xed41af83330e9d 0xfa43a988e10766 0x3e44ec877504d2 0x77c16f857884d3) (w 0x14402b896d03b2 0x8fc44a43e988d2 0x3e413382688e9f 0x18bc40942678eea)))) (q (q (q (w 0xc1c4c6890684d3 0x29041bc82eb0956 0x241a317c1590956 0xfa6255891907d2) (w 0xfa409b813511fd 0x3e413484ab06f2 0xd74134862f0eea 0xecc1da834906c6)) (q (w 0x1852134c2670eea 0xfa610f87e70882 0x12ac1bc8869120d 0xd243ba83e906ba) (w 0x3e413382690766 0xc9a133c0f913b2 0x1be201cc4230072 0x404134c569077e))) (q (q (w 0x17121f4c0fd01fe 0xa4c0cc84c5077e 0x11064bb89d70e3e 0x11040ac87b113d9) (w 0x1106071805301f6 0x14a42a6812711bd 0x17e42a786f90bfa 0x25dc51a89d6824f)) (q (w 0x1104093c12701ee 0x99c07c877507d2 0x3f407f826887d3 0x11941e982670e8e) (w 0x49a134c0f907d2 0x119413483d30e8e 0x99c07c877507d2 0x9a62c886f4824f))))))) (q (q (q (q (q (q (w 0x3fc08088690bf9 0xfa609382670eea 0xa4a262c4690efd 0x15b42fc8199147a) (w 0x15a617789fe8a9b 0x230405488691375 0xb622b6c9d90eea 0x2543bf45918482)) (q (w 0xfa4133856d0136 0x49e07c812713b2 0x9a42a580a90be9 0x99c3ba81010f8a) (w 0x14a40e34269824e 0x1be42fc85fd0a8e 0x4b60718441025a 0x2a426285731269))) (q (q (w 0x3ec1d8834906f6 0x1e0c071854d00aa 0x1dd407c8267025a 0x12ac27a8183024e) (w 0x4b63ba826902b2 0x27604d809d0935 0xd7445987e50269 0x49c0c1809d025a)) (q (w 0x49e07c89d904ce 0x49e09387e701f1 0x7cc02c807100f5 0x71e1a7834a825b) (w 0x76c0ee8187130d 0x9a61c283b884cf 0x20a21a5c3310761 0xc6a1a7c2fd066e)))) (q (q (q (w 0xd7c3ad431f863e 0xd2e1a58776870b 0xaa416188f70541 0x59e47681668773) (w 0x10a21f4c2010499 0x209a220c131027a 0x5fc3a54547882a 0xc061808415133e)) (q (w 0x16822a5c093014d 0x73a2a6c641015e 0x108447a456d82a6 0x17fa2b9c46508fe) (w 0x26bc21245a1812e 0x17d618886da884b 0x1f522fcc1f303b5 0x32c42c45ff83e6))) (q (q (w 0x1b6e08f89b08c5f 0x15da36bc6d70ce1 0x18e22c1c58302a6 0x1bd6474866d0ada) (w 0x1be615082190c09 0x10723a9c16d1121 0x102a20ec46f02c6 0x1d6e237831502da)) (q (w 0x22923bfc46f1299 0x1f5617081df0552 0x1f960a989970bc5 0x204e35881530c8d) (w 0xb92413c0af11ad 0x256c43647d58faa 0x20c4064813290b3 0x9442e489184ba))))) (q (q (q (q (w 0x21761338158804b 0x175244ac1d902b1 0x190a0b3c53502ce 0x237e34585e30fe2) (w 0x23862c787f10b29 0x23ca013c02702e5 0x145a476c27904e6 0x261a47bc2cb04e6)) (q (w 0x9e447b82730e16 0xf0c3eb48f78596 0x24d61e1838a9233 0x33a458c3c31161) (w 0x14aa067c0050016 0x1ea2295c369011a 0x20c08947a988ce 0x283a041c0ab01ae))) (q (q (w 0x1fa055c27704e2 0x37602d810901ba 0x25c24a6c1990529 0x49c33a496d843a) (w 0x25de0b5840a92e3 0x21724c6c26d11f1 0x2176279806100de 0x1af24cbc7230bd5)) (q (w 0x9643014999878e 0x2445d44ab8956 0x9d44c348bb801a 0x242c28b499f84fa) (w 0x26c6104865c8a2f 0x213a4e0c55d08a9 0xa4a427c19d032a 0x94a0dec1bd036e)))) (q (q (q (w 0xe0426c49d78412 0xec419483468703 0x4fc1ad837493db 0x1d941724245848a) (w 0x19442f8840286b7 0x12622f8c4f30852 0x180a11dc2470476 0x27fe0d389cd102e)) (q (w 0x2846039803300f9 0x42a509c0fd0121 0x2a408b4a1b8e82 0x38603085dd01c2) (w 0x4f402c818700fd 0x46c01a80e10142 0x1fc19389f29443 0x28840148187031a))) (q (q (w 0x46c34480e1014a 0xb9433340e1806a 0x11fa4f9c277064f 0x1182510c41908ce) (w 0x37c232810b05a2 0xe7c0c6847f0902 0x77c347827d0236 0x37e509809113e6)) (q (w 0x3824f9c05b00fd 0x28408440df81be 0x1a3c1ab807c81c3 0x37c01a81410236) (w 0x28a6051860281bf 0x37c342811b0215 0x37c5098a290122 0xfde1fb84d881bf)))))) (q (q (q (q (q (w 0xe82163c2c70c05 0x218448044d9805e 0x18f42ce885f03fa 0x1a162ee80910596) (w 0x27a415083ab0935 0x9c0ea48618432 0x27c114402783b2 0x28a60b388d69427)) (q (w 0x21c2804a2b8bba 0x12f625e84ea8a03 0x13a616787af09d1 0x20f23d7c1a708ed) (w 0x199c516c1f108d2 0x1a3a517c68f05ca 0x5f44074a2d945a 0x1a1c11784d1101f))) (q (q (w 0xb840dc83e70c02 0x77c3478a210c06 0x28be5168667145e 0xaa40c787610861) (w 0x1a2c1e382e10faa 0x1a445168667145e 0x1a3c3d7868d08d2 0xcec23d4a2d8122)) (q (w 0x63c218844f127a 0x24423487d508d2 0x1fcc34780d30cce 0x199c346868b078e) (w 0x12aa19dc68f01a6 0x1a4c069833b0efe 0x24434887af145a 0x11a44f5433b8d1e)))) (q (q (q (w 0x206a23dc693082a 0x1a4c23484d70f9e 0x11ee347833b08f6 0x77c255c1f1064d) (w 0x1a3c234847f0eff 0x133620684cc8fab 0x11a423f47d58faa 0x1dfe3bf868e927b)) (q (w 0x25443bf84cd08fd 0xcec347846908f6 0x11a43a5802688f7 0x45c2ee474b8d1e) (w 0xfc424486ad0496 0x11fc17283c7081a 0x1fcc3a581a70d1a 0x244348863d0cce))) (q (q (w 0x11ec345868f08d2 0x23b2125c7d50d26 0x1ab60f884690d12 0x1a3c3ea86930496) (w 0x1ab6356868e8497 0x10c40a784510df5 0x11fc1e3840d07e2 0x1d2c0c781a70d1a)) (q (w 0x19e430086870122 0x1a2c34784690c7a 0x127c34984a5094e 0x1ab433387f30d2a) (w 0x11ec125849f0d26 0x92e348833b0d2a 0x1a3c1e9890b13fd 0x24412583cd034e))))) (q (q (q (q (w 0xcee2e9868e8497 0xcea0fbc1f70afd 0xcee0488603059e 0x1a3c19d81f713c1) (w 0x133a0fbc3cd07a6 0x1a3c3f7869312a2 0x145a23dc1f707a6 0x11ec04883cd0876)) (q (w 0x1a4c4a884e288f7 0xb1c3d38279089e 0x1a3c048847b0552 0x11ee0fb869507a6) (w 0x1a4c4a884cd06b5 0x199c0fb868f123a 0x11ec19341f788f6 0xf4c0fb84150eca))) (q (q (w 0xcea0fbc68f123a 0x1a3c1f986e90312 0x9cc4de869288f7 0x11fc206818d0c06) (w 0x82c12644a590fe 0x1b40f181e10fd2 0x8bc0e483f100ce 0x1c6430181530ada)) (q (w 0x10344de86930842 0x1894348868f0c7a 0x199c1ad86670496 0x11ec347818f094a) (w 0xb9429888868d5b 0x180c181822f06ce 0x26f43498421083e 0x19e43008687081a)))) (q (q (q (w 0x92c312868f0d12 0x11ec333835b0cce 0x7dc35688d30d1e 0x7de347847b094a) (w 0x1a3a20fc87f0d1d 0x24fc140447b894a 0x11fc2d98517031a 0x11ec43f82cb01a6)) (q (w 0x92c0fb868f0122 0x180c16784e488f7 0x1a2c38c8a21082e 0x1fcc23f840d13de) (w 0x1a44347863d0122 0x92c31281f70d1a 0x1a4a252c47b0cce 0x10344de89ef0e32))) (q (q (w 0x92c31286910c7a 0x11ec33384a506b6 0x7de34781f70d1a 0x11ee34889ef0d19) (w 0x1194279834f08c1 0xc9a230c1f70d1e 0x118424081df083e 0x119c345847b081a)) (q (w 0x1a3c232863d0c4a 0xd5a20fc1f70496 0x7240c7857f09d2 0x1a2c0a981df08ea) (w 0xcfc217435788ce 0x107c1ab8481089e 0x1a3419083c70122 0x11ec206869102a6)))))))))) (w 0x18f431284670d16 0x7dc125868f08ca 0x3ef 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406538375),(6,125356406538379),(7,71939609689777463925047464),(8,12080971920),(16,109962371203209),(18,8781474434036232544391),(19,71939572589096243238879400),(23,14966702233),(27,65289410570967669760229521),(28,596752388752150814567853006993),(29,109412682498185),(37,60755865109067949013082254),(39,1071953480082833547),(49,16107602088),(59,7564079388915934544008),(65,2080579603),(72,117660227911766),(78,133605830647955),(85,133053860225138),(103,117657945956491),(104,117659959230615),(105,139104932995265),(109,131956831084615),(110,537327940992084865259563851921),(111,7896026205001801146454),(112,5903665253401217884300),(114,123615100178952994481725446),(115,1139547061408858300),(121,163425615864559321056148537350),(122,9334894762398818926739),(124,9150666050929243381894),(129,914332989407846546),(142,1026926829188096135),(147,9150621010532305518713),(150,8892118861434261217419),(152,91819019944070),(153,94018043199622),(154,98416089710726),(155,124804368777350),(157,14905419600110310195234),(158,92918531571846),(159,99515601338502),(163,194621209362531),(166,2089335797133173826439968242941962),(172,1425454),(173,139104933011644),(174,10847144912192706764806),(176,8781442908838773792903),(178,8781690634856765464745),(179,117659959230487),(183,102258474082319),(184,8929174493463661822102),(185,1035927981128999046),(188,1139541563380875469),(193,15705358563),(200,1089998668676251814),(203,73451025250240728497700998),(207,247605539200129040543652315146),(208,10994736874783114616842),(209,10994736881380184383498),(214,9335137998015013798062),(215,128654538793098),(216,128655344099466),(222,59927343505434),(227,284756435391235132836865458182),(242,30225064172451068622733346),(251,133055269748822),(255,136903560454230),(263,11289668611578937106450),(264,11289920815357093109778),(269,122607827943471),(274,837769598330101906),(275,960671695881713977011655163933),(276,1089971177462849682),(277,1089973376486105234),(278,1139543209359564969),(285,133604757184693),(290,73752444949302858809950342),(298,136352328212647),(299,12953510062),(300,139104932552885),(307,8781677098768578953358),(308,8191322753710955905175),(319,16616688747295327807977961454615879686),(324,274752016553828374),(326,34760565358550211042435099),(352,123617277192009961460531234),(354,2515266397298923014271456770277404),(355,7896075762192170156118),(362,797216306062909487),(365,1135007166018052150),(367,68723839295536),(378,220458792943682),(384,75264524673637914204618926),(388,1139539913509281979),(390,1765467134794194950),(393,517961789863288863),(399,128108541304966),(400,517972787932479526),(403,117660629778480),(406,181426532737034),(413,9335110964869424545878),(421,128657760338059),(423,1090001416851472589),(424,1522263958689046546),(425,1522279352053170246),(429,132507124957249),(447,5839020054),(448,75264635318068610969821394),(450,122060220620947),(456,1121521666105204940),(457,9335146994218279608473),(459,1026940026482163865),(463,136354006221005),(465,136354006220952),(466,100067639099446),(471,9298240007917839073450),(476,6899883993024883564574),(484,194620672491619),(485,194621209395299),(486,16242262243),(488,76473708765688922161774772),(489,16242229475),(490,16040878255),(493,4575283451229607624738),(500,63225610018854),(502,1058442681200550027),(505,139104396075184),(507,9187577554025263595719),(511,69823841904471627846181014),(512,71939609680754869359984774),(520,197919140266024),(521,197920146923560),(525,9187550532427432255689),(526,1121523314097250473),(530,9187577558973267247304),(531,623996742093050394455605379240),(532,74962256325246109491724454),(542,15906463915),(543,1117012018358452376),(544,614090803816416128954730102918),(549,9335110971468038095003),(553,490950639137341484),(554,200119438647340),(557,76171477310785264868442162),(559,131957302051020),(561,15772401839),(569,517970585956311087),(571,1139543212648317098),(585,118761685827734),(596,37783396502000237560561704),(597,8892294511166784978992),(598,112434676557185976996626482),(600,1139547057380925494),(606,139104932561077),(607,9335156008563756302517),(608,56631426211878),(609,1135041812513841332),(610,72846599211377172497481862),(611,9298276039463032750258),(614,15637356660),(620,8228225255655572308142),(622,59822115574288530384441198228458455124),(631,9335169523761154588851),(632,13282196221657587449894),(635,14351864145614343323654),(636,563016481592983602),(637,14499438098204019736582),(638,14647012050793696149510),(639,14315123789751604543522),(640,2312442300355490579888528234397719),(641,14942159955973048975366),(642,15089733908562725388294),(643,15089887040847405711394),(644,10470006814),(645,14499591230488700059682),(646,8670811983992216232071),(647,6752197464743073595478),(648,3186983),(649,133606032556210),(650,3186987),(651,1089974476467519658),(652,12012937254),(653,218259769688130),(656,76473745650166571388731592),(657,3186995),(659,9150404784419448447030),(660,80273610948675),(661,30226207947138234069368838),(662,3285347),(663,3318099),(664,222657816199234),(665,224307083493405),(666,963870386016215063),(669,3187027),(671,3318109),(674,558501335013015580),(675,75264524673637914204905686),(677,954879131560116373),(678,1031424380426772503),(679,1089951383434608754),(690,131951194357894),(692,68176432488476),(693,1116972981198831736),(694,463901001343385614),(697,9187564045422250295326),(698,9335142501614372888763),(704,37782621509045217248215074),(705,1035927979517403175),(712,105565801365660),(713,71031291808897980798419078),(720,12483715223),(728,47832447180831),(729,139101174456473),(730,1026923531659845782),(734,837770148085702714),(736,1121524412535177270),(744,16711688222),(745,139104396075196),(759,9187577545770603692070),(760,614090803558139192279955792038),(762,68916963040788673559994503),(764,8892402596457726746766),(766,864771402066083904),(767,1085494517279613073),(769,117659825143894),(770,125356406628520),(772,299613227610234528381664591906),(774,128654538793115),(776,1022435325195247754),(778,8633918497494601515146),(780,1053958323832209555),(782,138550546071676),(787,123615875086320927760424974),(789,76473745663681218561597640),(790,10402258975),(791,8191327264457543311495),(793,563013181917028405),(794,72846340961487379959759016),(808,8523413698179507732623),(809,74961592138866218084008086),(833,1002751380978961247444312219663),(834,626468389934925633248684081238),(844,126455918166118),(870,133605160050886),(871,1094503917638443206),(872,1058448728514674830),(873,463901001410535466),(874,8966171565502290649262),(875,1080969474154668091),(876,6752310054181652938822),(877,869298093920854161),(878,481917598943272974),(879,1094477525801844870),(880,16913399964),(881,563016481123033141),(882,30238650343438),(883,133605092581515),(885,1044962122311065775),(886,75263971064079190686351406),(887,1139547611231568050),(888,9335137999664885547210),(889,133605831123122),(890,8486367065094702358570),(891,9335174031210213744855),(892,8966144543904526303386),(894,9003105604739596255291),(895,2072805),(896,819735405792378934),(897,1040432131183337622),(898,139104597057717),(899,213311967363138),(900,106115422691452),(901,16980418748),(902,16309330098),(903,1139516821147631770),(904,999917878961684627),(905,824241204979908742),(906,8781708627814328426662),(907,1139547611231699122),(908,1121524414682021974),(909,1040432130981437511),(910,1040432130981970062),(911,1134992872366907451),(912,8929061886975671803965),(913,139104932995102),(914,1053905541636317214),(915,1089999759597133854),(916,9298276039463033053394),(917,8781492448984833335435),(918,1035930179346415643),(919,1085498366644265136),(920,1085498363892047977),(921,12550840474),(922,16175128798),(923,2028404384168011861222355525255174),(924,2170465435547780508135207559380998),(925,8121114709),(926,1135043453391888414),(927,481917598876090382),(928,1548353),(929,7718191139),(930,463924642386993199),(931,1071985919098314891),(932,9298276031213608435826),(934,1071983720075288745),(935,16980025523),(936,16979501121),(937,8781690607368437637255),(938,1117027414004408500),(939,2373289537630070031098943830769682),(940,16980082809),(941,1040455773166362759),(942,517946946456313882),(943,1103514963975757970),(944,16980082797),(945,56628540227631),(947,4206308056602908344386),(948,139104597057723),(949,134704738697353),(950,7084252354570109820987),(951,999917328870465671),(952,74962293209729256948269256),(953,130304208887976),(954,14899749047),(955,128657760338124),(956,133605830877331),(957,8634112159971199967296),(958,139104060186781),(959,117659623874646),(960,106115020226720),(961,1139544311555612853),(962,74960522106096258303393944),(963,9298280542513307254996),(964,1094477526070509718),(965,1094477526070542490),(966,132506990739505),(967,9335137998015148269772),(968,1094496769738989718),(969,129207516111002),(970,136905573990569),(971,999917328870744214),(972,47830836396057),(973,1094498968359362743),(974,8389599347),(975,1099011915513651410),(976,8389140509),(977,544992186337779753),(978,8892402600856377434251),(980,136905372786864),(981,138542827659294),(982,132507124047937),(983,9335137998015013806255),(984,1085463728873414795),(985,3154370586),(986,30238650351641),(987,1099011914909311159),(988,4362559517),(989,129207784300683),(990,2007161),(991,106115422896285),(992,47832447049754),(993,8486502191785355919560),(994,73450729886136376067539078),(995,999917878962176135),(996,1085494518957400233),(997,47833453879327),(998,56630687752223),(999,9298280542513911234761),(1000,6936818041062713122950),(1001,130307027779789),(1003,15503966383),(1004,132506923581645),(1005,1121530463808970968),(1006,139104933011692),(1007,47832447049742),(1008,8929309595404296372338),(1009,13282196221657722142790),(1010,8486186851289478258711),(1011,16175161566),(1012,29922832695026112912244742),(1013,75264118773201901591347400),(1014,126449676247070),(1015,136905372827879),(1016,47832447205407),(1017,1450049),(1018,132507124990017),(1019,517972787932512298),(1020,139104060186811),(1021,1094503914618151051),(1022,14899429459),(1023,1085498367583723689),(1024,125356406538407),(1025,8523395679382683443335),(1026,102266662355002),(1027,999917878962077719),(1028,47834259185689),(1029,8781492448984833540251),(1030,134697892724818),(1031,31738066351063605912633378),(1032,8389140533),(1033,1080990366620311591),(1034,1139544862251368652),(1035,1040428282691272873),(1036,14899822619),(1037,75264524673637914204881096),(1038,1139547061408858324),(1039,999917328870269063),(1040,1139547061408858329),(1041,1085494518957662409),(1042,1085473625686147217),(1043,30239724134425),(1044,1089993169977376970),(1045,1085498367650832529),(1046,623996742166823858302160109778),(1047,1139543212648366256),(1048,968374537145409671),(1049,1139544311555875029),(1050,14362820694),(1051,13318999609771288756258),(1052,1908857),(1053,16175128791),(1054,132507124498553),(1055,1094477525197996179),(1056,1338782651207984607975840436797446),(1057,12470521474612927840340),(1058,73146875099735434166681735),(1059,58034933298061260633505928),(1060,1949911),(1061,133605160050823),(1062,129206710657163),(1063,2515288694122572256114467049455622),(1064,1139516821147566234),(1065,103366643826845),(1066,1099011913835569335),(1067,8929066404872709161106),(1068,9335174031210213441704),(1069,1139547061408899277),(1070,8412719699295645982735),(1071,30239925461017),(1072,1094498969231777973),(1073,14899429451),(1074,8929278096048381395148),(1075,1139543212648358089),(1076,16979533889),(1077,8929061901822569136274),(1078,76473745663674071601545384),(1079,1121521666105114777),(1080,517972787999858726),(1081,9335174030111373205709),(1082,1094478076094898330),(1083,6912925778),(1084,6936818045462168944774),(1085,1058448728716075162),(1086,1094503917571096746),(1088,123615100291544634567647238),(1089,117269494144196338226946082),(1090,4362559541),(1091,122105197422654854925770786),(1092,102816485294234),(1093,8781704123664945242278),(1094,106115422830749),(1095,133605831155925),(1096,64986515114354248252702858),(1097,1094503917571219669),(1098,1071953479747092526),(1099,8892402629997194141895),(1100,71939720181062681064751242),(1101,47830836387854),(1102,8781695141208057569449),(1103,73450582312183234219262006),(1104,1121529913046163637),(1105,8965982411568625025088),(1106,8781496958631842013354),(1107,522480785270726711),(1108,98416425255046),(1109,30239925592105),(1110,563013732276863021),(1111,8486502191235264069766),(1112,1035946124077326470),(1113,133605831139506),(1114,133605831139509),(1115,8966135551548611543186),(1116,64684099083895969310842941),(1117,8781677098768578969742),(1118,73147133372170714242826386),(1119,14430126234),(1120,599232499111764944048062873734),(1121,63225878470694),(1122,98412129607711),(1123,1071983720074961031),(1124,9187564047074940698790),(1125,20771215838525594552040946039781605407),(1126,522480785875066930),(1127,9335174031210079281335),(1128,9335174031210683580598),(1129,1071985919098724522),(1130,9664061455),(1131,3154370582),(1132,134156727894231),(1133,56630687907854),(1134,15053083652733704405030),(1135,1035945574254034994),(1136,819738700904022040),(1137,1080990360245190670),(1138,85770296107038),(1139,562985691509047338),(1140,105557411618831),(1141,1089968428347703360),(1142,9187550530775949901999),(1143,68915892971992665942253714),(1144,2434144198313054525625848377425954),(1145,8781677098768646135976),(1146,12080971806),(1147,9335174030658108874934),(1148,105565197238336),(1149,58035339234529919429312576),(1150,824256600088977543),(1151,1135043461848514738),(1152,1139516821147631786),(1153,8781690634858845749382),(1154,8966189605742276296870),(1155,1035945574924869696),(1156,8966189605742343676070),(1157,12550840490),(1158,130853629149353),(1159,100617462005910),(1160,132507124932784),(1161,15235293337),(1162,10847144907794660253719),(1163,73450730043779953600913542),(1164,15503909039),(1165,102816283836481),(1166,16175194339),(1167,8486321992267675230262),(1168,2072757),(1169,8781708649256550097071),(1170,1071983720276967638),(1171,1071985916481233065),(1172,139101174456501),(1173,67103352950441142543122578),(1174,8523413698176957669511),(1175,1071953480082710663),(1176,129207515717771),(1177,128655344099471),(1178,118761685926038),(1179,1071985366658310313),(1180,1085466478122246174),(1181,139100771664029),(1182,132506721845423),(1184,12885393438),(1185,16980582581),(1186,122059885076637),(1187,139104596959389),(1188,486447590205251631),(1189,1094503917571219657),(1190,481917599077490714),(1191,136351522816120),(1193,8781708628364822446255),(1194,72846562340433964538658987),(1195,9298276039463032807607),(1196,124807120543914),(1197,15235186856),(1198,1026923531660058792),(1199,247606446115881703097323814922),(1200,1135040163111444597),(1201,14361845782),(1202,1058449279075877039),(1203,1085473625350602798),(1204,122059348205725),(1205,102816284008587),(1206,842273747041968275),(1207,1071952929924194439),(1208,74961887318285597900062784),(1209,118211594469526),(1210,76171477315288311585497263),(1211,8781690634857772146863),(1212,63225878470678),(1213,133605562704074),(1214,16711966903),(1215,1139513522210095258),(1216,122608969900166),(1217,98967322034200),(1218,128654941421674),(1219,125356406562984),(1220,6936818041062511763590),(1221,71939498851663392928039087),(1222,1121501872613916736),(1223,1139516821147648168),(1224,16175186149),(1225,8633913996085943459883),(1226,71939720181063231424749703),(1227,139104395132958),(1228,9150638968851158327395),(1229,130305751867434),(1230,9150620988537844391975),(1231,136904499880089),(1232,16309215386),(1233,40686628233247),(1234,463918595341410335),(1235,1094498966950027442),(1236,1139544311555645621),(1237,134705476690088),(1238,211690075019395083),(1239,16711983320),(1240,1080966172868272179),(1241,131406874632330),(1242,222659494051906),(1243,224308761493570),(1244,614090803816416128956676489358),(1245,105564793733142),(1247,133605562474643),(1248,213313578180652),(1249,13557252179),(1250,117570471193471488694116358),(1251,8389140539),(1252,16624574905800796888358939),(1253,117570471175457090184601610),(1254,8892294512816187367510),(1255,57181517660235),(1256,8781442908838571532310),(1257,117660697436246),(1258,1071953480082833423),(1259,517946396431925270),(1260,16175055023),(1261,481918149437308975),(1262,100066028134454),(1263,139104529907893),(1265,10884029392041627942946),(1266,117660629778492),(1267,1071953480082866191),(1268,133605830926517),(1270,122059884118030),(1271,4243233079294842822703),(1272,13429788190844796633130),(1273,7563957791726800871560),(1274,122406174417886809864421391),(1275,100059182391311),(1276,138554572750913),(1277,138554572800186),(1278,47831910178841),(1280,139104395829436),(1281,463901001410535438),(1282,8892357563211104788625),(1283,1080992565912002603),(1284,1135043460975190118),(1285,1053945679448522926),(1286,1053945129088696385),(1287,133052987932786),(1288,6494042131851751071879),(1289,1089987120515678387),(1290,16980582430),(1291,136901278507038),(1292,131953945960582),(1293,720662262378037313),(1294,72846562308897770487283881),(1295,10402127886),(1296,132506654736553),(1297,133055873171542),(1298,16980475969),(1299,1135039057962213437),(1300,963870386016346143),(1301,963870386016665647),(1305,4362510365),(1307,32437673631758),(1309,481918149437284378),(1311,8121122917),(1312,991333),(1314,8966171565502290632878),(1315,76472970648196653763477643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569091,get4 s2569091 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569091 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63441782770d09 0x24f2125c68f03ea 0x180c12581f5031a 0x12dc3b4424b8d1e) (w 0x2440fb824b06af 0x1a2422e8a1c8497 0x11a425b89cd096a 0x13ac25b860309da)) (q (w 0x39220fc68f03ee 0x118608a81170172 0x11d6154824b13c9 0x108c1ad441f883e) (w 0x1d04276845d0606 0x7dc3478689096a 0x13aa211c24b0cce 0x108e301842308ea))) (q (q (w 0xcec4bf860d053d 0x108c0a08219059e 0xcee20f809103ee 0x24431e85191415) (w 0x119434581530e82 0x107c312833b08ce 0x92c333868f0c7a 0xf2c29685248497)) (q (w 0x9441f880870422 0x1a52108c153049a 0xaa44f2433b8f42 0xf2c0c682c68797) (w 0x38c08943cb8122 0x274c0b382810e66 0xcea140c0910bba 0x15fa19dc6670496)))) (q (q (q (w 0x37e19d85bf01be 0x44c08b8683049d 0x59c40882e5110e 0x18f433c86010d0e) (w 0x1774333824b0d2a 0x4542ee40df81be 0x21841fc81db00c2 0x180c07184270fae)) (q (w 0x11a445286f9034e 0x1a2414080df02b2 0x244347824b03ee 0x180a125c18d0796) (w 0x10ac1428211045e 0x103412584210e32 0x18f434781f70906 0x146424b42118122))) (q (q (w 0x60c26a81f70c7a 0x105431e81530422 0x84612587190d1e 0x254c30181831141) (w 0x1054108815908d2 0x7dc347824b0842 0x2182108c3cb0122 0x1b4c3458735079e)) (q (w 0x86414f8a0b031e 0x7dc31e81bf0c06 0x77c1e580910d1e 0x562125c2110312) (w 0x8440ef824b0956 0x77c19342118d1e 0xb1c52286028497 0x1a3c3f9866703ea))))) (q (q (q (q (w 0xa063bf809103ee 0x1b4c34583cf0c69 0x180c10c829f031e 0x7dc31e81f5058e) (w 0x77c10880910d1e 0x92c140877f0c4a 0x37c4e98a2a8123 0x24744d38a0a81bf)) (q (w 0x18920fac21908ca 0x84404880df127a 0xc1c1be40918d1e 0x6e411a873681bf) (w 0x20c06b817b002a 0x5608b80d905ca 0x20e1d881030765 0x18a06bc2cf00c5))) (q (q (w 0x21e206cc15f0482 0x5a450c80d902d2 0x40e170867081b3 0x5ee120890d00c5) (w 0x13cc15487750205 0x21e20bdc1a502f6 0x5ee0bd80050202 0x23bc3ba84f31315)) (q (w 0x7de3508213043a 0x1a8413380730b0d 0x5ec10e85650426 0x1d041e8417b81b2) (w 0x7dc22d86710426 0x1e240bd846d08de 0x18a0bdc1fd01b2 0x5ee109817b04da)))) (q (q (q (w 0x9840fbc26b00c5 0x84e49083d08423 0x36606c817b04b9 0x44c01f801505c1) (w 0x183c33f85e7022e 0x2a400ac6710d3e 0x18c2d3826501b2 0x1c40fd417b8422)) (q (w 0x520fdc04f03ba 0x364054817b04be 0x176200ac2110b4e 0x1f7c2f440d985ca) (w 0x524445417b8c92 0x87610482948433 0x8d607f86190765 0x17d201bc11b006d))) (q (q (w 0x5fc368424b85ee 0xa060d3846d03b2 0x248a163c0c30a1d 0x6fc238432788da) (w 0xf2e3fe837a8677 0x102a1e8c4671191 0xe1e2798903070e 0x17a42f187270911)) (q (w 0x13cc0f8891087f3 0x6fc4b38062883f 0x23ca211c25f04ca 0x1a82173c4f305ce) (w 0x97c13282e7083e 0x261a12bc2570846 0x222a12fc1810e66 0x144a0afc8f302be)))))) (q (q (q (q (q (w 0x87c3c5825f12b6 0x1e6a132c2410302 0x2c4b680991366 0x974132887485cf) (w 0xff43e24265843e 0x974132809d07aa 0xb9e10f800705ce 0x19bc33688cd0ce5)) (q (w 0x107e19b84ec87fb 0xde2211c4bb09d5 0x1940358343038e 0xeca213c5330c4e) (w 0x108449e445b86aa 0xc0c1c8862e88e3 0x1e4019812488eb 0xffc0c1412580f6))) (q (q (w 0x194a1ffc8b306ba 0xb44429447b8786 0x12ae23487a4894b 0x125226ac3c312f5) (w 0x11ac48444e5895e 0x7d623481f489d3 0x1ffa1c2c3c30709 0x119c262450f88ce)) (q (w 0x144e00388b0898b 0x227228cc46f0ea5 0xcbc225452d88de 0x15fe1ec880e8897) (w 0x222a01cc2f90071 0x119445d42f988d2 0x91612382448beb 0x372123c2ef0a55)))) (q (q (q (w 0x7b451040dd8236 0x71e17781c68a57 0x213a096c11b0259 0x132409346018256) (w 0x92e17d824a824f 0xc0217dc3c308b5 0xe64425430188ce 0x47613b811c88b7)) (q (w 0x256a301c06f02b1 0x1f5c0ac42cf859e 0xb3e16784ea8c1b 0x22b230cc1df13a9) (w 0x95c3ba46258572 0x14b40c4881684af 0xd84111849a8c4f 0x1c00580748447))) (q (q (w 0x7ac279816086c3 0x18f603785e68c6b 0x1c7c2dc82c30cc5 0x16e625b89468587) (w 0x1132329c6090afd 0xea223c4470ee6 0xee03d80790236 0x1ee32180bd0bc5)) (q (w 0xe2a226c0bd1069 0x7b423846838732 0x25409b849a88e3 0xccc1c583b31152) (w 0xf0c26a835d0f8e 0xde4183807a8667 0x6a40fd438b86f6 0xa8e0e882a283f7))))) (q (q (q (q (w 0x37a254c4a90861 0x1a1e2ee868582ce 0x2252344c4af0f29 0x1a2e279806100de) (w 0x44c356c0bd0aed 0x1bee34488588dd3 0x245a38cc85d022d 0x1f3a38fc0070786)) (q (w 0x90442c47278906 0x1a260ad8689135e 0x1cde11080950e05 0xb623a5c50f12b5) (w 0x56e3c1815b119e 0xb6632d83c70cb1 0xba3a9c91f0c89 0x104a3b2c4f3004e))) (q (q (w 0x11ac482455b8ab6 0x1dd628e81a28ee7 0x1dfe1e1835d103d 0x1e0e449894b0605) (w 0x17a434887990b51 0x9740c6895c8f2b 0x1c422479987c2 0x1e9e0ef82de8f4b)) (q (w 0x26e2394c7290f8d 0x10a20b6c8c702da 0x1e92201c403031a 0x1e742e540c38186) (w 0x20044ad83d08f8b 0xe261fb838887a3 0x23ca1fbc46f12ed 0x1f1e234891104e2)))) (q (q (q (w 0x1f3e095812f0861 0xb823eac3c30fcd 0x1a8c30982c18582 0x69c23683ae8ffb) (w 0x2bc46b8630875f 0x2ac12b86490b52 0x209c2f447ff8bd2 0xdb4329480f8c92)) (q (w 0x133c26882370372 0x1a0430982e105ca 0x1a42329c7ff0ce6 0x18c41e185e913fa) (w 0x1ffc1728672903f 0x9b41318a0e905f 0x10c21948458c92 0x81c00b83db0fd2))) (q (q (w 0x15b412889c709e2 0x155c4228153049a 0x78c3d4850b0d66 0x184c41781df03c2) (w 0x1aec0cc86c70d46 0x1ffc3398631110a 0x1a043fe89b6840f 0x18c40f186730d46)) (q (w 0x203a359c7ff0ce6 0x1b2412c8a0f04da 0x81c32f86c70d66 0x16a433982e50c62) (w 0x207c3f387ff0ca6 0xb92103c6c10b52 0x9ac507465383c6 0x5ec10386b384c2))))))) (q (q (q (q (q (q (w 0x1a9406e83970d22 0x45407182e503be 0x19cc103863100de 0xe4507417b8ffe) (w 0x27cc03e83030052 0xce08d86a50066 0x16403f8035141d 0x29405180330a9e)) (q (w 0x1b040bd8a1b0142 0x45407182e503be 0x1ffc339863100de 0x14ca019c2070236) (w 0x268c00f803581ca 0x38c01985c910c6 0x184c03788d7022a 0xbc31886a30d02))) (q (q (w 0xce2f48589040e 0x44a01cc43d09d9 0x21ea02cc0af0512 0x11a42fc407d9152) (w 0x3dc07d854e80ff 0x5ee1588292814b 0xaec2e486db0b11 0x5ec33982930552)) (q (w 0x7cc2c4417b8066 0x2941da42078066 0x115c234888b132a 0x1cbc01b42bb8066) (w 0xc0c05080990b12 0xedc3ca83710ebe 0x1a9405283c309d6 0x117415d803308d2)))) (q (q (q (w 0xcc234888b132a 0x115c35d84330652 0xa1439084ed089e 0x1b2414982a9040e) (w 0x1642f4403782f6 0x95c32480ab0b52 0xde14980370ce6 0x19ca02cc1851115)) (q (w 0xb7447540a58fe6 0x1b02052c033014a 0x192201bc65f006e 0x2c405e85a90b6a) (w 0x44c05483c30d22 0xde352818f006e 0xcc485890d141d 0x1843f040ab89e6))) (q (q (w 0xdc3608033022a 0x5ee05e8a22806f 0x5ee0bd86b30c91 0x38c12080a30215) (w 0x283c0c089d0840f 0xcc08d817b040e 0x5ee2c4803709e6 0x192412f80bd0e31)) (q (w 0x1a9435980ab0e66 0x1a44074865f01c6 0x5ec2e480370786 0xd0c1be4037814a) (w 0x2ae05880a5822e 0xdc2d483c30d22 0x5ee11c8702806f 0x1b0201bc0370bd1))))) (q (q (q (q (w 0xce01b803313b2 0xde0b4816b024d 0x81e089828905c1 0x754335818712b9) (w 0x95c0d3816b08de 0x943a385fc84bf 0x1c0c43d8959012a 0x11bc12b81a704be)) (q (w 0x18408b85d884bf 0x1c0c05482570e3a 0x240c22283b68513 0x2640b5889108de) (w 0xa240d485fd012a 0x19d20d4c2570e06 0x102c206897d09a2 0x6a401687730322))) (q (q (w 0x11bc0b582570e06 0xb441c81908353 0x97c0b5886b0bfa 0x18444d428984ae) (w 0x854141818703b6 0x6a4237816b04ae 0x33c14442bb81aa 0x97c0b582bb10d6)) (q (w 0x132406a82570cce 0x2632067c2570bb2 0x33c33a81a9042a 0x98c115428984ae) (w 0x6a406786750512 0x23e2067c25704be 0x18840c381a9042a 0x7cc2bd422b84ae)))) (q (q (q (w 0x8ac09a81fb0513 0x6a4237816b030e 0x97c06785990186 0x261a0fdc2570c42) (w 0x7ec0ea823904d6 0x5ac33580cf0b32 0x95c31081a908de 0x95c0c688a2819f)) (q (w 0x7ee0d4816b09d2 0x5c4435809b117d 0x6a40fd80cf0b42 0x95c310816b04be) (w 0x9a20b8c933019f 0x11bc0b58903070e 0x188406783cd07ee 0x15c435800504ae))) (q (q (w 0x5c444c800b00a6 0x1884067846f02d6 0x594497417184ae 0xa744ae87990fa2) (w 0x5ac3358171052e 0x33c1e686eb08de 0x26220b2c2570c42 0x69447d813f0482)) (q (w 0xa24027417184ae 0x1d340b884030362 0x594381802d08de 0x5ac06783cd07ee) (w 0x261a016c2570c42 0xf343a6866b04c6 0x95c310846f019e 0xa24214402d805a)))))) (q (q (q (q (q (w 0x75406783cd0c4e 0x1884237816b005a 0xf9c12486ed04ae 0xb612b80cf079a) (w 0x15ea0b2c71b06f9 0x1b9c38e417184ae 0x100c381861100e2 0xb410b826302d6)) (q (w 0x7cc23781eb11f2 0x6a60b882570c42 0x6a4333816509a1 0x1c0c05482630cea) (w 0x18840f588f9042e 0x5960b8802d04ae 0x95c0d887330505 0x2fc067873712fa))) (q (q (w 0x88444889030e06 0x754027802d0bfa 0x59428c846f02d6 0x6a612b862102e2) (w 0x24dc33a87bd10a9 0x1c0c04c81a904da 0x13c28c85fd0442 0x33c016817102ca)) (q (w 0x95c310816b08de 0x13e2358196805b 0xd241da83290519 0xd3424640998766) (w 0x157c27b851b040a 0x5f422a83db0aba 0x724021801b0376 0xf1c21a8871039e)))) (q (q (q (w 0xcc1ae86fc819f 0x16602c847e82cb 0xca0b8c7730065 0x704147419791a2) (w 0x232a0d4c2091186 0x22cc01941c98332 0x8163c1833283f7 0x462115c18d08fd)) (q (w 0x95c0b380e300c2 0x46426785ea8233 0x13ac24e870b11da 0x15da08cc8490596) (w 0x7f4470824190be 0x97e12b88490122 0x58412f824f0ba9 0x1c3c37c81fd0dbe))) (q (q (w 0x1c2c45281a50232 0x212412b81670596 0x6041ab898e8233 0x58408c81da82c3) (w 0x1cc12086868233 0x7f436f88e111be 0x744151829f009a 0xc5a026c46f0122)) (q (w 0x1fe4018845f05ee 0x26a44c7809d027a 0x2443f88576827b 0x1a1c2f1416184ae) (w 0xc5c025816103a3 0x1c3c0fe86df0062 0x1c2412b80d1027a 0x263c0c5818109b6))))) (q (q (q (q (w 0x1340e981a51352 0x136c384898f0302 0x26a423482cb12ca 0xc612b846f07aa) (w 0x136c01887090231 0x7a44ef898e8063 0x263a018c2cb0062 0x1360f4804b9252)) (q (w 0x11a4490822b11e5 0x23dc28b81a70426 0xb2c3858257009a 0x9e44c740318062) (w 0x95c0b3404d84e6 0x56446b85e281a3 0xc412b809101be 0x235c2ea40d181a2))) (q (q (w 0xc412b861f02ce 0x4f60fe824e8233 0xc141be41619416 0x145c073843b080a) (w 0x6340b0846b09d2 0x12c12b82cb0302 0x134068811902ce 0x16cc12b80910062)) (q (w 0xbac17689a28063 0x1362aa84f08097 0x1d2a068c3e51355 0xca073c30104e6) (w 0xb2c50541198936 0x606424803082c3 0xca0c5c34906f5 0x112c3c9418d8dde)))) (q (q (q (w 0x7a63ef8692834b 0x8ae12b864b06be 0x8ac1d983c303d1 0x7a607f82570c96) (w 0x2c432585b50b55 0x45c35480a9017a 0x1842f583c30d26 0xecc04f891a8457)) (q (w 0x3fc0f486750456 0x15aa0f4c5eb00c2 0x7a42c5807300e2 0x7a641f803280e3) (w 0xd2115c71f0065 0x241c1a9403580d6 0x18e4282802d0a82 0xd408987c1016e))) (q (q (w 0x1764474806500d6 0x199c33486650bf6 0x99431c4035877a 0x1f7c05480e30c9e) (w 0xd408b8115146e 0x16ec33385d90906 0x12e43cf40358786 0xd740194241905a)) (q (w 0x85e10b803284bf 0xca134c4b30065 0x125c0194283896e 0xa3624a80328513) (w 0xca147c4990065 0x1b7c0194297879e 0xaee24183cc8547 0xca18bc4910065)))))))) (q (q (q (q (q (q (q (w 0x120c114434d891e 0xd5e25780328453 0xca1aec4b50065 0x120c1b2435986b2) (w 0xd8e1b1803286cb 0xca10fc21f0065 0x120c1e942218442 0xe1e241875486e3)) (q (w 0xca1e6c4830f0d 0x1e2401943cf8f36 0xf56241881c87a7 0xca1fbc8330065) (w 0xe4c01944038d9e 0x101637980328727 0x2192205c6cd0065 0x1bdc01944338906))) (q (q (w 0x117e24188288897 0xca247c4830ae9 0x120c41044918c56 0x125e241885a892b) (w 0xca24cc88f0065 0x120c460449b916e 0x12ce45a8032895f 0xca25ac48310d5)) (q (w 0x120c45e44b79142 0x13a644f80328973 0xca28bc8ff0065 0x255c019451b8e2e) (w 0x131e26380328a9f 0xca2afc84b0065 0x120c4b0457591b2 0x16863db80328b13)))) (q (q (q (w 0xca2d4c6e70065 0x268401945b38fba 0x172643e80328b77 0xca2f4c9bf0065) (w 0x277c01945fd93d2 0x184e3cf80328c23 0xca310c9750065 0x120c1a746278ef2)) (q (w 0x27604e8032869f 0x64226ac4d50065 0x1e2c01941918906 0x139627280328c57) (w 0xca261c4830985 0x21d4019463190c2 0x7d60fa80328c93 0xff211dc23b0065))) (q (q (w 0x99401943fd8906 0x197e241885684cb 0xca1ffc3ff0065 0x120c1fc445b88b6) (w 0xb9e173803287f3 0xca335c70d0065 0x1bec019467390b2 0xcce19980328d03)) (q (w 0xca2dcc5b90065 0x1b54019469190da 0x88e11180328d47 0x30a352c4830f49) (w 0x1a2401940c38906 0x1ace3fd80328d13 0x284a35dc7910065 0x1ca401946c18906))))) (q (q (q (q (w 0x56e0ad80328d8f 0xca364c77f0065 0x814019404f809e 0x84e2418212840b) (w 0xca01ac0350065 0x1b5c32e40338482 0x120e12f83b28483 0x13b4275845d097d)) (q (w 0xf1c21844bf828a 0x179439289488863 0x8dc24546cd8bc6 0x18da367c20313b6) (w 0x1b5632d865913de 0x19b433789ef0c71 0x1b6e104894c8daf 0x276236fc3bf0c99))) (q (q (w 0x282a373c6470786 0x123c12c83850452 0x1bae1e186410722 0x191a22ec45d0c8d) (w 0x139c26982e30f1a 0x18e437582a908ba 0xe14247822902c2 0x19041c882590786)) (q (w 0xe162db86df0dce 0x19343b48243070d 0x12c431c438793ba 0xe141c389dd0c9a) (w 0x16dc3dc8636870b 0xbdc21f4387870a 0x128c30489ce887f 0x10c4421842f032a)))) (q (q (q (w 0x14f42f986430ea6 0x10ac31d863f05ea 0x6544118646832b 0x6561bb842b0576) (w 0x191422ec78f0c8d 0x11720cac641032a 0x143c3a9445d8c82 0x11743228815085e)) (q (w 0xec41698329074a 0xc0c1b9835509d6 0x1254227843f032a 0xefc32683bd0786) (w 0xe1431b86410c96 0x16dc06a83870c72 0x1934069864681ab 0x16dc1c38639077e))) (q (q (w 0x125c32340d581aa 0xe5c1cc83bf0c9a 0x16dc32080d50b2a 0x18fc21385d481ab) (w 0x10ca0cac63b0be6 0x242169c77706de 0x3562db80d5032a 0x117a0cac6850c85)) (q (w 0xa821c2c2fd065e 0x42c04980a7047a 0x24e1b780d501fa 0xf2a053c79d0c95) (w 0xe4211ec0910a6a 0x152c08480a70672 0x24c16882cd0c9a 0x19044b4894506de)))))) (q (q (q (q (q (w 0x3f411e80d501fa 0x1034240409381aa 0xb8c265864703be 0xb2432686390a4e) (w 0xce408682a905a2 0xe641da864b066e 0x35407e8641072e 0x1e7432641098126)) (q (w 0xdbc1b280a101ea 0x24c32580d5128a 0xce407040a18212 0xe6c1d983b506ca) (w 0x24c08480a110de 0x175406a864101fa 0x2860fe828e8127 0xd2070c32f09a9))) (q (q (w 0x78c478403585c2 0x93c48a824c81eb 0x9c413b800c8213 0x8f613b88f4821b) (w 0x126c04ec09d0b75 0x15dc50280788593 0x1dda166c6410c8e 0x10fc27684f5086e)) (q (w 0xa6426a840b09ca 0x40427480c503f6 0xf0c1c782c90766 0x25142db86df04be) (w 0xd96164825f0786 0x126418183390599 0x1b242af83110046 0xecc1b2810109d2)))) (q (q (q (w 0x7ec25982c909aa 0xb3612f83c30c82 0x10e41c887710c8d 0xc4418a8183065e) (w 0x97c1e18641071e 0xd962af84d5059a 0xd9405481130ba9 0xf0c12f83b301c6)) (q (w 0x27dc44c861e86cb 0xffc1a383fb00c2 0xdcc181832f0636 0x1aec1478305063a) (w 0x17a404a809b071e 0xca402a83650e02 0xf0c32084d50766 0x28202ac2cd04be))) (q (q (w 0x219c32640a1893a 0x1d9c1b383bb0606 0x244320863b0c7e 0xb3614b87d900aa) (w 0x24431d863f0ecd 0xda443b431d80aa 0x190c02a8091063a 0x16ca166c647059a)) (q (w 0x344309431d88ae 0x105c1818359080a 0x100c0c286470fb2 0xc1c321829702e2) (w 0x24432082cd060a 0xc04053418580aa 0x242166c2bb0c8e 0xb9431c4195832a))))) (q (q (q (q (w 0x1ea40ef81f906b3 0x19044378391032a 0xd620cac5770c8e 0x15dc233817d1056) (w 0x10341f386470822 0xd66439849683f3 0x1ea432585270995 0xb342ac81f303f2)) (q (w 0x18fc1ac864d136a 0x191c23385770c76 0xe8c01782d283f3 0xd9c18188230bfe) (w 0x7e40ca80a70a8a 0x190431d863f0576 0x15dc32380d5020a 0x29c39d854485a7))) (q (q (w 0x354082863b0c7e 0x6560ca83598c96 0x354168834f09d9 0x7e4321434f832a) (w 0x19144c983290fee 0x13641a7838508be 0x193430f82fd05ee 0xb4c3a941f9832a)) (q (w 0xda424383c5034a 0x18ec31f854506da 0xf0c0ca80d5020a 0x29c082c64d03f2) (w 0x1f641668752834b 0x191c0828195078a 0xb3426e864283f3 0x7e40d284c90c8a)))) (q (q (q (w 0xbd429e89b50ab2 0x18ec08283bb0c7e 0xcbc22c833c820b 0x191c2bb805b020a) (w 0x1ea2082c19501aa 0x1b9c1d041a583e6 0x4140ca82fd05ee 0x7e408d857683f3)) (q (w 0x6942bb41f981aa 0xb3608281a58c8e 0x24c0ca83c3073d 0xf0c04942d383f2) (w 0x7cc23e42f583f2 0xedc19b86470aee 0x2441c580fd0692 0x13cc16982cd05ea))) (q (q (w 0x65406a81f90126 0x3ec3804093820a 0x46c06e8a1101ee 0x354323857703e6) (w 0xbf417b83a1020a 0x8403c40dd832a 0x1f640f981b103ae 0x191c02d807308d2)) (q (w 0x8617b80050aee 0x1f640f9817305f1 0x842bb864708e2 0x3741cc81a506e2) (w 0x24c082819501aa 0xf7c492402186b2 0x35610d802c8127 0x376279809311e5))))))) (q (q (q (q (q (q (w 0x76c0d382bb0ca1 0xf42082c4f303aa 0x6560f687db0486 0x9b4131897d001d) (w 0x151c393400f8126 0x1db433b40939036 0x103c26541a58586 0x7f433541d58582)) (q (w 0x7e646b815883af 0x119c0ac87630d31 0x7f4320899108d2 0xf7c0a2866b0b42) (w 0x23e210dc3e50286 0xb060a28143141a 0x7f424683490eed 0x1a7434c83c70582))) (q (q (w 0x13cc232846908ce 0x5140a1821b05fe 0x86e1f183e108f2 0xf8c1f0846908f1) (w 0x187416f88f88583 0x24440ef81450286 0x239a166c21b0cae 0x50c47c866b03fa)) (q (w 0xb4e32b8199028a 0x10d417ac0e310c5 0x66416983c71476 0x1194233869d0d32) (w 0xb040ac82cd09e6 0x187410d86570562 0x1bfc0a2814311f2 0xb0606586a48437)))) (q (q (q (w 0x9ec10dc21b0d41 0xb4e2a685e0859b 0x187217cc9910d41 0x5140a186ff0f3a) (w 0xbf40eb824c85fb 0x50c233869902a6 0x86c12b8641028a 0x1a8417c846902b2)) (q (w 0x9420ebc2cd0d52 0x119c34c815305a6 0x11a431481450286 0x95c32086a105f2) (w 0x193a0a1c1d70436 0x8920a2c1a50586 0x50c18141a58e9e 0x86e0a1839683af))) (q (q (w 0x22006c1430019 0x50c1c840098286 0xb0e0a18520844b 0x112a166c1430f1d) (w 0x50c24842d38286 0xbf60a1860485f3 0x257217fc14311e5 0x50c4c343038286)) (q (w 0xcf60a18748866f 0x99a1a7c143148d 0x50c50242678286 0xd960a185f486b3) (w 0x22ea1b7c143133d 0x50c0af43738286 0xe160a1880082bf 0x11d208ec1430239))))) (q (q (q (q (w 0x50c2da43878286 0xe5e0a186728723 0x1a421cdc1430d01 0x50c102439f8286) (w 0xce0a18032840b 0x652086c1430219 0xacc11341438286 0x3b407589db09ee)) (q (w 0x52c0a886db0412 0x1e0449b82fe81db 0x89e1e183fe832b 0x3dc1b1823b0215) (w 0x8ee138823c8217 0xb8211ec1f30ae1 0xa7412c85ed0772 0x17442ec87331016))) (q (q (w 0x12c2ed429d89e6 0x1f1c404859a8097 0x143c025862303e2 0xbbc39a83c30cf2) (w 0x63c4f383468743 0xbc417682eb086a 0xee617286648747 0xf0c33c43a18742)) (q (w 0xe8c0ef83a0877b 0x12c0ac43a188ce 0x9dc3e343a18742 0x255429643a383e2) (w 0xf462338419102e 0xdfe1de80bd06fd 0xef617082a90ba5 0x81614b87d90409)))) (q (q (q (w 0xe8433e837f0fcd 0x2f44b1437f8bb6 0x188a1d0c5db0cf2 0x19ec17582f10e8a) (w 0x21241d0437f86fe 0xdfe33f837f08d2 0xde617782eb06f1 0xd2c498884d0105)) (q (w 0x20e12f83c30016 0x14a436384390fe9 0xcbc2898225059a 0xf0c23282050666) (w 0x199433f808304be 0x13541bf863b04ae 0x15f41ac8078840b 0x7ec25980230672))) (q (q (w 0x32c0c1838f066a 0xdfc31d86c91006 0x97c26a867f0106 0x225a166c2050786) (w 0x131419a838f0fa6 0x88406486270a26 0x135410282cd0a52 0xf0c33f837f0c76)) (q (w 0x19e2041c08304be 0x153a041c08306f2 0xbc424640c992b2 0x1b62041c08305de) (w 0xee2041c08303fa 0x8161bf863b04ae 0x11b40c784350cf9 0x71431181db03a6)))))) (q (q (q (q (q (w 0xfd40a4820503be 0xbb4175811700c2 0x2a433d85db05e2 0xbc4175867b0106) (w 0x45a041c37f0c76 0x15f2102c2e50c32 0xd1c030867f0bf2 0x18ec0b582ed05d6)) (q (w 0x12c311846f06fe 0x3fc098404b8106 0x20e0b487bb0b26 0xb36215877b0869) (w 0xdca175c16f02b1 0x11b40d382811112 0xbb627989268503 0xe3a177c4f30e29))) (q (q (w 0xbc61e1831504be 0x12c036806709ed 0x1ecc02289ca80cf 0x73c2f3806d8096) (w 0x21c118888300ce 0x204c128824d05ca 0xb8434f860f0c8e 0x2e40ab82508667)) (q (w 0xf641eb83ee82af 0xcc141861286e7 0x4bc26086068067 0x9f434c412f8252) (w 0xa0e13a80bd01be 0x285c141827d0749 0xa0e13a83c30122 0xde6279845708f9)))) (q (q (q (w 0xd8c14680d10231 0x5b43dd84290262 0x15ea068c4f3052e 0x1f042bb82570f72) (w 0x15bc2bc857101d2 0x17b2146c3c3106a 0x28da1bfc5e70e46 0xa4c0ef818f0d16)) (q (w 0xabe15780e905c6 0xe8603d83c30121 0x2e41a384fb0619 0x1c42186c04b022e) (w 0x30606083990786 0xbc4015831502e1 0x19c412082e08057 0xbc61e1868282e3))) (q (q (w 0x3dc07f825702e1 0x13fc0a788c282e3 0x28dc05c804109ee 0x87415b82b30226) (w 0x183c04082090522 0x19742f380e30d3e 0x1ac407b85c701fe 0x20602581710c8e)) (q (w 0x1a3a04ac0950455 0x179c07180950f82 0x20604081710c8e 0x179c51b863d0c19) (w 0x3dc2e380ff0cba 0xb432340958102 0x44c3d982af017a 0x20404a83c30d1e))))) (q (q (q (q (w 0x3dc2f3865d0b8e 0xecc016c0e301fe 0xf2a04ac3630103 0x10d435c40f7817a) (w 0xf141db8329088a 0xb408c81e9031e 0xd8c003800b0546 0x56420e806282e3)) (q (w 0x10d417b8a070632 0x9a41db8329066a 0xf0c016800b000e 0x1ae414783c502e2) (w 0xd8c04a81190306 0x7a626786c282e3 0xd8c147849d02e2 0x1f8c4da855882e3))) (q (q (w 0x7a4264818d0d8a 0x5c414b86b101b6 0x46414783c5093a 0xf0c34783630d3e) (w 0x191a0b8c04b012a 0x179c0b88221118a 0x25604a83c30d1e 0xf0c34788c50bcd)) (q (w 0x1a3c05585a682e3 0x191c10a81f7031b 0x5c61e185e702e2 0x27e0b8809f0101) (w 0xa84154870f0205 0x1b843df810282e3 0x5c401682a10552 0x133a016c09f005a)))) (q (q (q (w 0x171a04fc6c30b12 0xf1c35c41038f42 0x6360c685e682e3 0x25401689790cb9) (w 0x7a62f3868f017a 0x6340f482110c8d 0x7de4e386c483d3 0x2060f4835f0101)) (q (w 0x9bc3618869013d 0xf0c0c682570ce2 0x191a0c6c0950102 0xf0c347818d0626) (w 0xb432e85e70102 0xb9c27a4081812a 0x6360258738812b 0xa0f4c04b09f9))) (q (q (w 0x12c28140038096 0x85602585048423 0x14c2110c04b0a89 0x12c383422b8096) (w 0xa8602584f684d3 0x532173c04b1101 0x12c304414d8096 0x39602580e48633)) (q (w 0x26d21afc04b08a5 0x12c4fa43b98096 0xf7e02589ca8797 0x14ca1f0c04b1389) (w 0x12c07943e38096 0xf96025860081e7 0x26da1f7c04b08c1 0x12c13f43fb8096))))))))) (q (q (q (q (q (q (q (q (w 0xffe025884084ff 0x1602067c04b019d 0x12c0e444038096 0x12e02580ec8393) (w 0x1592076c0fd0c55 0x28642dd44058102 0x48403b84d48817 0x157c364821b0b0e)) (q (w 0xf0c12f838f0046 0x8c3da85a68047 0x8e20582570c8e 0x38c01180a90225) (w 0x972011c5bb0bce 0x18a03bc21f0196 0x60c0ac81eb0966 0xce4197863d024a))) (q (q (w 0xc541d8858713da 0x31410d838f060a 0x38c07e87b50b4e 0x157c36480230b76) (w 0x97c3b780770c8e 0x8e20585e70786 0x1de26780a1049d 0x1aea050c2851069)) (q (w 0x95c3c240cb8786 0xce612b84b8824b 0x222a0adc25702b5 0x11bc0b6440b932a) (w 0xb8c14581ca82db 0x18e2208c1150397 0x37a20bc64f0eba 0x1eb436544198162)))) (q (q (q (w 0x109e05e80a4883b 0xf0c34a85ed0c9a 0x10ce06f86b68853 0x69c0f9827d004d) (w 0x10ca21bc4f3075e 0x1a5405884f3001e 0xf0c214826f0b5a 0x1074362400f8bda)) (q (w 0x7cc41e441d89e6 0x95c20e86768853 0x6e42bf441d801e 0x134417082e5046e) (w 0x1b2c30d8237899e 0x20f221cc3e7001e 0x13cc21c867703e2 0x16b2007c00f0d96))) (q (q (w 0x564017806f0dca 0x10e400786c48873 0x10cc20e864d0bda 0x17b420e864d017a) (w 0xb22007c3c30d2a 0x2a410242238446 0x19dc0b586210e06 0x10760c1821f04ae)) (q (w 0x17b420e87410d45 0x198c2a782570cee 0xaa43168648883b 0x198c12b867705c2) (w 0x5640d380c88867 0x17b420e86630866 0x98c136861c8193 0xdea064c2850192))))) (q (q (q (q (w 0x2cc267824f090a 0xfc00d8246883b 0x2cc1bd86e50f82 0x1ce039807e807f) (w 0x145a059c2a109fd 0x256c223437b852e 0x10e606784308867 0x191a222c1490641)) (q (w 0x1ea42f344479362 0x83c11882e08897 0x114e0f9858a8463 0xaac156817703c9) (w 0x115e17082e5049a 0x90e1218239051d 0xed2147c7c50b99 0x4d426343318662))) (q (q (w 0x1e5c0eb4459826e 0x4fc22c445d8786 0x19e03384fe88bf 0x5fe0bf81890811) (w 0x62613b82711309 0x7a60f485370659 0x1ae2204c06b05cd 0xfc3e5446193b2)) (q (w 0xf0c34685e5007f 0x191434d860b08c2 0x11860c485a504ae 0x95c32288270bc9) (w 0x11840ac81890b4a 0x6400d83208313 0x11402384348033 0x118613689828037)))) (q (q (q (w 0x1a521a7c101069d 0x1a4c333879d10d2 0x17aa23ac2570786 0x1eb42f34479814a) (w 0x121627985eb0bb2 0x1e74247c869001d 0x124406a89068923 0x1214058837d08f2)) (q (w 0x11d623a82570786 0x1074248c0a50ba9 0x11d4048816708f2 0x7cc1bc441d8786) (w 0x162c0ac86c306f3 0xf0c34985eb13fa 0x5ac229888a88eb 0x2c406f86b509e6))) (q (q (w 0x7e4229c3c30d26 0x1a4c2f580b108ea 0xdea23ac6c30786 0xa5c3e4833d042e) (w 0xdee28383fa867b 0xf0c14b833d0be1 0x114c361433d82d6 0x1ad44fe8159067a)) (q (w 0x2c420e847501be 0xcf61e186930bd6 0x90a229c9fd02b1 0x5ac13387330756) (w 0x1ad422984f300e2 0x17ac058833d01be 0x90e20e83c30d26 0x16fc07e88b905c1)))))) (q (q (q (q (q (w 0x87c434800f0f42 0x95c333841d106a 0xb8219ec2430786 0x19b2229c4cf09c2) (w 0x123a20cc5d90832 0x35420c447588a6 0x95c121833d08ea 0x1de0c580768487)) (q (w 0xf0c0b384910121 0xfc2f5418b8486 0x24403b86a70c2e 0x90c20e83c302ce) (w 0x21a42d5403f8316 0x3a03bc03f0b32 0x16642d5807708a6 0x2942c74077807e))) (q (q (w 0xf0c2ce825702ce 0x7fc01fc077007e 0x1de05583c30122 0xe5a055c943007d) (w 0x9420c5c03f04c6 0x1e9c1bf41ff8292 0xfc2eb85e70f52 0x222421d82ba8487)) (q (w 0x179c07e80930fde 0x2ac2f683bf0b5e 0xf0c01f84f30486 0x2ae20182e08127) (w 0x5d40558a15001d 0x173c2ef803f11ea 0x24e03b85d90126 0x37c0b38263007d)))) (q (q (q (w 0x24c03b85dd0bc6 0x1c943f142438786 0x24e41dc85730ab2 0x13242b885e706fe) (w 0x178c3f685df007e 0x24c03b82430bba 0x77c3d440938786 0xb940ef844a8487)) (q (w 0xcf603b803f0bb2 0xeec1a9853b04d1 0xfc136818a86a7 0x62c1a985ec8317) (w 0xf0c2ee87ed0bbe 0x74419e809300ee 0x1de19e80770786 0x179c20a882b0ae1))) (q (q (w 0x24401f84f3014a 0x1dc12b83c302ce 0x2943f6837c8127 0xf0c0b380910317) (w 0x1de03b809304ae 0xfc1e1826302cd 0x163c1e1859d014a 0x118401f409380ee)) (q (w 0x59c052403f80ee 0x163c1e1859d007e 0x236a01fc09300ee 0x71c0328115008e) (w 0x1de06f80bb10ee 0x412049c4f30409 0x20d4333816b0fe6 0x24a082c3c30122))))) (q (q (q (q (w 0x1fcc06e416b82d6 0x5ac054826b02f6 0xfc01783c301aa 0xa8401e824481ab) (w 0xd9c1d28269097e 0x17fc24b851903ae 0x29c2bb800f03e6 0x842f9863f0a56)) (q (w 0x2f405b80bb0c8e 0x35401f802f014a 0xf601f802f020a 0x17ac2f384290ae1) (w 0xfc01784f3007a 0x29e0528090807b 0x11fa06ec3c301aa 0x8432384150286))) (q (q (w 0xbc27980dd017a 0x354048803d007e 0x9bc01f40d58786 0x179c11e87a881bb) (w 0x35401e803f005e 0x20d41638390807b 0xfa06ac03f0786 0x7b41e841058b7a)) (q (w 0xf0c06a80908287 0x9403a86d081ab 0x4140d380830722 0x1eec01f84f304c2) (w 0xa041b0865e804b 0x4160d38327075a 0xdc401283710af2 0x984135836482d7)))) (q (q (q (w 0xfc0618075007e 0x18fc03b40758f76 0x45c3ef807b0187 0x444052417b825e) (w 0x1d40e3c6e902f6 0x1eec06a816b050a 0xfc017803d06e2 0x94082416b8b0e)) (q (w 0x19542fb8076804b 0x1eec06a81d18cb2 0x81601f802f06e2 0xbbc405825510f5) (w 0x9160f984f3034e 0x13cc130826b05fd 0x2f44eb4255807e 0xa0406186428503))) (q (q (w 0x18403f812f0292 0xf401f802f02f6 0x95410287bb01aa 0xdc40b581f3048a) (w 0x30e01f802f007a 0x1f20bdc1d11069 0x20c1c883ad0a1a 0x5ec3dd803f064e)) (q (w 0xf0c1b8803f005e 0xeb4016865e80fb 0xbc0e881a7064e 0x1f40488371007e) (w 0xf0c01e816b0186 0x20e34f807680fb 0x2840b5c12f0d62 0xf0c01e80c300fa))))))) (q (q (q (q (q (q (w 0x2860f9825480fb 0x1ebc13784370209 0x1d2061c371007e 0x109c2bb40758142) (w 0x9f41b787648143 0x7cc0504105807e 0x3540618075020a 0xfc01787bb00fa)) (q (w 0x15920bdc03d06e2 0x13cc040806312de 0x111c3f88646834f 0x5ec06e83c3106a) (w 0xbb417e41d180fa 0xebc1d6825910f6 0x1f40bd81d1064e 0xf41b8803f005e))) (q (q (w 0x5ee3d685ea80fb 0x74603e84f30bb2 0x1c8c08287a7001d 0x7442ec85d700ea) (w 0xbc01e837100fa 0xa140124075807e 0x940618244804b 0xdc401f802f00ea)) (q (w 0x1f42f34025807a 0x61c4a74025804a 0x1d601f826104aa 0x1a6203ec26b007d) (w 0x243a061c03f04c2 0x2a42f288f5088a 0x1d452080df00ee 0x1f441a812f060e)))) (q (q (q (w 0xbc03e80c30786 0x9bc01e8025007e 0xc0c4b54075807e 0xfc01780d50956) (w 0xe44054818a8187 0xf403a80c3007e 0x15c4e1838a80eb 0xf403a809100a6)) (q (w 0x7b40b940538786 0xedc02881d903ba 0xa3407d838b0692 0x13cc00280530f62) (w 0x1d4048803f005e 0x162028c3c3007a 0x362029c4f303da 0x77c0f98091038e))) (q (q (w 0x1440d88053004e 0x1d401f802f09e6 0x9e01283c3007a 0x71c190814900fd) (w 0x1c435e85eb060e 0x24401f802f0d6a 0x8f414e40518786 0x17cc03b405391ea)) (q (w 0x1eb42ec4059817a 0x13cc0288a4100b2 0xf0c048818b0742 0x9c03a803d004a) (w 0x2f431f8058804b 0x94238805300a3 0xfc017818b0742 0x9c03a8091007a))))) (q (q (q (q (w 0x96c04940258786 0x3541c8896b0152 0x17741e18835007e 0x1da013c3c30cce) (w 0x9bc3614053825e 0x1ac4520805280b3 0xf4012802700b2 0x942f3803f005e)) (q (w 0x14e028818a804f 0x1ac202cc2a10aa9 0x942f3818b00a2 0xf0c0138091007a) (w 0x9e44182e4804b 0xf60958129039d 0x14600483851205 0x13cc138891304ee))) (q (q (w 0x142038c03f0786 0x282028c3c309e6 0x9c413b82ff03de 0x9412b809109e6) (w 0x1d601f802f0786 0xfc03a823b0049 0x1d6130803e804b 0x24b203fc0250b71)) (q (w 0x1724099816d03e6 0xcc3dd83a906c6 0xfc0178025052e 0xd601280348127) (w 0xaa401a40c3828a 0x35430880c281ab 0x256c02840c3804a 0xd6120803480a3)))) (q (q (q (w 0x222a061c0c300a1 0x58c0f58635009e 0xbc01283c309e6 0xa34061804f807e) (w 0x43c3ec805c8187 0x17f43dd83ab01a2 0x9414b80330126 0xce01f80a3005e)) (q (w 0xf0c02ec0a11069 0x271c2ec409380ea 0x1fc00780930bae 0x42c09f40938186) (w 0x46c09681f30816 0x30c05184f30126 0x24e012803f005e 0xcc049807f13f5))) (q (q (w 0xce01f82750186 0x20d432387df0bcd 0x175a03fc0610786 0x1762bd805d138e) (w 0x17c2019c03300a1 0x941e182970286 0x24e01f802f02c6 0xedc17b834d1029)) (q (w 0x1407d80571302 0x9403f889903ba 0x14ac2f880c300fa 0x24c445817f0786) (w 0x13cc01f802f02c6 0x17400740578066 0x13c1e1807d00ae 0xfc019827d0066)))))) (q (q (q (q (q (w 0x10cc1d481188067 0x94279895b05fa 0xfc1358075009f 0xfc116802e80af) (w 0x9414685b9009e 0x1d605e818480bb 0xba02ec05d0b0d 0xd403ec03f06f2)) (q (w 0x9402785b900ba 0xfb403e81a6806b 0xfc017805d03d6 0x20d201ac0350282) (w 0x9403a83c3014a 0x13e02b83c3106a 0x13c2ef87ed06a5 0xcc1e18835004a))) (q (q (w 0xfa01ac035001e 0x984008404f8506 0x1a62008c03f04d6 0x7cc0af40578066) (w 0x1ee4110405d89e6 0x19c432e836906a6 0x17436188771482 0x15c1e18835060e)) (q (w 0xd4135802504c2 0x46008803f005e 0xabc1c583530ad1 0x18e431f8637060e) (w 0x9405280bd00f6 0x4401983c3106a 0x21a4158800e8023 0x175c2ec85eb05c2)))) (q (q (q (w 0xd606e80118022 0x13a02bc63f06a5 0x460088033006a 0x4cc1e783ab0c55) (w 0x992019c025026e 0x23f401980bf01fe 0xbc012821f12d6 0xf0c0534033807e)) (q (w 0x192a01ac0110066 0x2f431c85f3046e 0xf0c04883e7006a 0x42201ac0110066) (w 0xd4242405d93c6 0x9d413e8050806b 0x24201ac035007e 0x1461e1803301be))) (q (q (w 0xd4c356807d001d 0x18fc04880250c8e 0x190c18380510786 0x3e01983c30122) (w 0x7ac31a872b09d1 0x3c0c18631074a 0xbc01284f30aee 0xd40088033007e)) (q (w 0x440198091084e 0x13a007c4850786 0x3c0088033006a 0xe92008c071001f) (w 0x8ec13b86990f9a 0x44048803f04e2 0x3e00782570786 0x1e74331401188c6))))) (q (q (q (q (w 0x3c3f340258cc2 0xce00789d8805f 0xd60d082110a39 0x13d201fc01102b1) (w 0x146235804f801e 0x8da038c15d1359 0x1b2a03dc06f007a 0x6ec1af407d938e)) (q (w 0x3c39a407f8776 0x1f5a051c6c30127 0x1ec0ac40a5801e 0x1ee05183e7014a) (w 0x45a051c0a502b1 0x2f410340a78172 0x30e2dd8834817f 0x19c2068c3c50511))) (q (q (w 0x44a03dc07b0126 0x85206ac1170812 0x35606a80b9016a 0x220a06ec4271069) (w 0x4540e5803d07c2 0xdc423181ac820b 0x1eca084c00f00f6 0xcd44ec81591032)) (q (w 0x198431b8127000a 0x1b3c441410b801e 0x49c15086a70d7a 0xcd44d18005003e) (w 0x3bc20883b50652 0x1ecc03780e301e2 0xd24007874311ae 0xcc0ac800f0eee)))) (q (q (q (w 0x1ec24b81090216 0xd243a884868217 0x42408587530eee 0x42e007807b092e) (w 0x122a087c8690cc1 0x3c3bb83490ea2 0xef424b810f0412 0x3c40c410b8216)) (q (w 0x3c1608126821f 0x4b6085865c8237 0x41209fc16b1069 0x56431e8141910a) (w 0x1a7c09380130236 0x111c22b411b801e 0x4fc08d83330c8e 0x1b0c03d860f0d3e))) (q (q (w 0xfea085c12d0216 0x198c32c849f03aa 0x42c32a85f70cc2 0x271c35b411b80f6) (w 0xdc039858c825b 0x5020a1c00f024e 0x1aac0a1815900de 0x50600781270026)) (q (w 0xac416f807f09c5 0x1f42158141093e 0x5dc0a981e480fb 0xb8412682ab055a) (w 0x1934355861b0412 0x1f417289c70d6e 0x1f603d810b0236 0x1f603e810b13f1)))))))) (q (q (q (q (q (q (q (w 0x10442ae81e108a9 0x1fe3d9806f07c2 0x4c0a181591292 0x1afc1e3861b024e) (w 0x1d5a08dc00f0d6e 0x122415582ad016a 0x1e8c12787f1091a 0x46c326820905c2)) (q (w 0x1aac30d86bf078e 0x1f401286b70d96 0x944e3807b0216 0x42c01281f70216) (w 0x12b414389f0804b 0xab428385630ace 0x5dc438407d8556 0xb84172807d02fa))) (q (q (w 0xca4087407d878e 0x6dc0de82cd0217 0x103c268411b8c9e 0x128c04482110276) (w 0x4541fe848d002e 0xa2c0da82870226 0x17ec21784310092 0x1dec336864f0cd2)) (q (w 0x19dc15487610cde 0x49c05486a48093 0xca408784170226 0x193c4a4842f02b2) (w 0x506007866f0ef6 0x3a41e0836707a9 0xf920a1c6770c9e 0xa4408a8017041a)))) (q (q (q (w 0x14fc0a181130526 0x113c08d84550ac2 0x19d432780490282 0x19dc084866f00f6) (w 0x1260128671004a 0x3c32780e30131 0x4c4b886388133 0x3bc1fd821501aa)) (q (w 0x193c33485fb01e2 0x3c03d80250092 0xae418c84ca81ab 0x17ec27186e30776) (w 0x852084c49f0c9e 0xa541fd8065041a 0x4242278449031e 0x3540898115002e))) (q (q (w 0x193c33485fb06e2 0x9433a80490cda 0x19c206ac46500f6 0xc6206ac0d5004a) (w 0x19b42fd84cb0776 0x193c101849f0c4a 0x127c06a83fd0cde 0x1ec01286750092)) (q (w 0x1264d286b4804b 0x12406ac03302b1 0xca424188350d86 0x12600780e3021e) (w 0x42616483bd0305 0x43e1d9834910ed 0x38c08dc5bb106a 0x124434800f0d6e))))) (q (q (q (q (w 0x37a024c07b004a 0x30a0a0c8db0222 0x85c13340c3817a 0x50e23681691062) (w 0x516007803704cd 0xdc0a2821704b9 0x1ecc0ac4145801e 0x58e00789d902bf)) (q (w 0x3c08c834b0269 0x4d643486c28233 0x11a40a2416382c6 0x45403086cb0c06) (w 0x58c08980a90d8a 0x19720a2c049004a 0x18dc05e88350212 0x60a084c02500f6))) (q (q (w 0xb2426a845d065e 0x20d42d5839304be 0x1ee405e80af0b96 0x42443480a90c96) (w 0x940a280490226 0x38410d410980f6 0xb24065818301c3 0x2f405788350b5a)) (q (w 0x44c05481090c9a 0x124012807b028a 0x42619783b08093 0x8520a2c2c90899) (w 0x3c09383fb0026 0x38c087865882c7 0x3ca087c00f106a 0x11c04280bb0f42)))) (q (q (q (w 0x43a0a0c14101be 0x1ec01280e30b76 0x5640a18182821f 0xe3c18d816f0d8e) (w 0x3c030825f0f2e 0x195403281628287 0x221c17240658bee 0x1920b1c8110796)) (q (w 0x2a40a18835016e 0x136c0878113022a 0x1ec33080250092 0xd1c02381e880cb) (w 0x271c03240478176 0x942dd40658092 0x19431b80dd01c6 0x3842cb40b78226))) (q (q (w 0x2dc05480af0196 0x9403d82c90306 0x18dc06e80650c6e 0x12602489c700ca) (w 0x19b4071800f0235 0x564019867080cb 0x12401280650f66 0x1ac053402580f6)) (q (w 0x9b413188048093 0x9b4131806280cb 0x1ee049806b804a 0x169a053c91902b1) (w 0xb4c34440b784de 0x3c07d833081bb 0x10bc11983da81c3 0xd241948487091a)))))) (q (q (q (q (q (w 0x196c16c83b3076a 0x3c26d85f707e6 0x43e03b883481f7 0x77c0f181e101f5) (w 0x5643d982e501c6 0x75a07dc00f13b2 0x1f6417d82250e4e 0xc2c1ff411b86e2)) (q (w 0x121c24689a3094e 0xecc1da83490652 0x196c16c801b001e 0x235c07180850236) (w 0x92401981590f66 0x43c32c86630bee 0x19542fb865901f6 0xbcc1e0410f804a))) (q (q (w 0x7c10a854904fe 0xf41da83291346 0x3c407781e303c2 0x235c20880e301d2) (w 0x1bc26d810f0f66 0x46e00789d902b2 0x50e00783550fd5 0x9fa0b4c3950e4d)) (q (w 0x4c0a4873f0d36 0x78401e84af096a 0x235c20880a903c6 0x1f640ac806f0f66) (w 0x5a40a181d70066 0x43c01283710a26 0x1ada0b5c07b0236 0x1da0b6c69707f6)))) (q (q (q (w 0x4bc096830706e6 0x5b443188da825b 0x5ac096883482db 0x43e03d810f0236) (w 0x45c054800d0e25 0x46e13682c10a26 0x4cc09887f303a5 0x98c08d8061001a)) (q (w 0x9b4160807b0a26 0x2b413f400d804a 0x78c0f0869f0b4e 0x1ecc46b803d0822) (w 0x340ac826f00de 0x4fc087865d004a 0x60a006c07b021e 0x97c4fc84e50022))) (q (q (w 0x94006803300f6 0x45417a88e2821f 0x2c405b411b801e 0x20d401286b101be) (w 0x2c6019807b021e 0x2de0378a1f0b75 0x56c16b826d073d 0xd5c18e84eb0306)) (q (w 0x4bc173816d0236 0x1ecc46b80e30176 0x1bc03280b7106a 0x940588159001e) (w 0xe02006c00d00f6 0x3c12f835705a6 0x160c39f858480cb 0x169415489da80f7))))) (q (q (q (q (w 0x8945008209104e 0xc141c680210732 0x2a41da83291346 0x3c3d988d701c6) (w 0x3ec0198159035a 0x14c32c403386e2 0xc1c10c83208163 0xfcc18986430c8a)) (q (w 0x28623480a103e6 0x235c4a480bb00fd 0x5640d686450ea6 0x2c409780a10626) (w 0xdc426d8033106a 0xce012800d0126 0x257c0cf81b305c5 0x10bc438832b029e))) (q (q (w 0x113c206822f0862 0x11c423e847f100a 0x19540df846903e6 0x78c036804c80ff) (w 0x54c2b682e511ae 0xb6403f815902de 0x75c3ec85790cb6 0x13242fb86590c6e)) (q (w 0x1632026c14306e2 0x271c35f407f938e 0x1adc355807c8143 0x113c05089c70f9e) (w 0x1f6403f81f308fa 0x11a41b884c903ae 0xc7c014803a80ff 0xf341c6805b0842)))) (q (q (q (w 0x8600780210b6e 0x15b4014c8e70d6d 0x8410480a10332 0x77c07480a900f6) (w 0xb943d988d700de 0x1f64026807f02b2 0xdc40b4814303ae 0xc4c02986428043)) (q (w 0xcc01088350162 0x8600680250126 0x41c2c840338cba 0x108c17d835506ea) (w 0x106c01dc1d70976 0xe22026c46b02f2 0x4241124053801e 0x123424e834900a6))) (q (q (w 0x3c1e282bb0912 0x5e4112804c80a7 0x3842b2404d88d6 0x106c16180810b8e) (w 0x14c3dc846f0eb6 0x218c186405b8412 0x38c07880ef007a 0x16c0ac87b300de)) (q (w 0x134007837707ce 0xcc323820900a6 0x1360128021001a 0x191c05e82070cb9) (w 0x84006804d106a 0x10941a4880c809b 0x201a029c00f0f86 0x2042b289790622))))))) (q (q (q (w 0x4a4461405b801e 0x89402d803a80f7 0x9423687bb02f2 0x16e40988c28077) (w 0x1ac434f807d0d71 0x132402d81590076 0x1ec012837109b6 0x3401086470066)) (q (w 0x17cc041403b809a 0x20d405880bf0c86 0x84006804d0076 0xec0fb80328077) (w 0x3740fb40338042 0x9401980930cba 0x24c2138646809b 0x136006804d106a))) (q (q (w 0x139428d83630349 0x60c31b82db00f7 0x15441a80df00ea 0x6e40f340758c86) (w 0x276c39f86dd0296 0x14e428f830d065a 0x1ecc17383e101e2 0x824053806f007a)) (w 0x2f403fc3e705ba 0x20aa040c0b9016a 0x127c32e8467099a 0x107))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(4,12080971911),(6,864793395317973023),(7,223),(8,1925295),(10,131953946189999),(12,517972787932028935),(13,58830448975883),(16,8892195436918758449183),(17,131955825270898),(18,136352328269855),(19,14315123796898967052322),(20,76170812597398444479758378),(21,1058472920454586482),(22,16107659411),(23,1974507),(24,139102583791803),(25,864793390754570271),(26,262457192598933338477446643718),(27,999899734335611001),(28,139101845553323),(29,9334917294687787687967),(30,3154403342),(31,1925166),(35,2150150840711369082585697289912334),(36,3691241479),(37,2332742053813671624023010051375133),(38,1040437079521632287),(39,238),(40,1925351),(41,616566683599771424287074705506),(42,118209714733110),(43,6715177855461699928118),(44,1625818158386462726),(45,72544035498870014936014895),(46,2069053384204976165587689490677794),(49,16107602088),(50,1139547610359193714),(51,247603725626923168463912583183),(53,1080969476168933407),(54,117570065311063619559219223),(56,5963280979563838061115823297224710),(57,1085463728604979335),(58,616563659661755731305969401887),(59,4243215062696236171295),(61,9335174021861546049650),(62,2515315931222801004913539129237538),(63,38385819574233845893815007519164219398),(64,571993285033611132169854640151),(65,571986635683483978954594738234),(72,14362787926),(73,1974503),(74,999901933895573618),(76,58035302048270407935983643),(78,124259243548786),(79,138555110064243),(81,1892398),(82,1892527),(85,563004933365104674),(89,247603725516224686323537100806),(91,118205150781471),(96,136903627317395),(97,6862882412438422282263),(100,1135009922716500082),(101,118761685434482),(103,168799163856272483143475468774585410043938),(104,134152364900451),(105,139104932995265),(106,1974318),(107,1139542659805175976),(108,12885295134),(109,131956831084615),(110,139104932782194),(114,15089589791726120427526),(115,9187564043224099504302),(118,842273747042017394),(121,17530678889124769464139782),(122,163352651960979809514113675835368307736610),(123,999883785510510623),(124,9150666050929243381894),(129,131951865339969),(130,247607655078594806422867918854),(133,614427),(134,12953264267),(140,8634094155470375796850),(142,12953264263),(146,9150454358654194024600),(147,1035949972367917177),(153,94018043199622),(154,139104865878081),(155,124804368777350),(157,14905419600110310195234),(158,12012937238),(160,309516142871226380115389964315),(162,68311171816739776359555095),(163,194621209362531),(166,255045873156951779398740230154),(171,56628540071943),(172,1425454),(174,10847144912192706764806),(175,11677196314),(176,9335106449725260710062),(177,309515235365123851912655028239),(178,9003011025292688326715),(179,117659959230487),(183,102258474082319),(184,1080992561147732067),(189,1117025214711472158),(192,139104194404539),(193,15705358563),(196,15705055338),(197,15435751446),(198,264949393471234821048244518918),(200,1044962120431878259),(202,71939720212593926441656480),(203,9335174026812032729202),(209,10994736881380184383498),(212,4243021385370123509807),(214,9335137998015013798062),(215,128654538793098),(228,2535566149850188328264132368547871),(235,14228750536),(250,1085498914386649202),(251,138554571759675),(252,11677196310),(253,124259243802738),(255,11207630870),(259,292766415063343126),(263,11289668611578937106450),(264,1823976541990764550),(265,9335169525961721348211),(266,1841990940500246534),(269,119311441690777),(270,517946396431958042),(271,102816619585650),(273,1017931725500735602),(274,136903762043084),(275,8634044598283698094194),(276,819754100241612915),(277,27179909204),(280,11289700138975486173202),(282,1053964371146162323),(283,66527299117090),(285,12953264158),(289,136905372786737),(291,3689722632204491767814),(293,999917328266371207),(299,1581239),(303,14430134386),(306,842273745968218226),(308,26039058516),(327,1135043456009134108),(331,129208120270962),(336,1751918947952836614),(337,842271545871089778),(349,15705333875),(354,2515266397298923014271456770277404),(356,1017931725769457778),(359,1139544861378568360),(362,797216306062909487),(364,8634112156672665083962),(367,68723839295536),(371,15089702383366206349318),(373,102266258800655),(376,1121514518809354390),(380,9335174030109561127026),(381,14430150810),(382,12081062056),(384,9187564043226314096814),(388,1139539913509281979),(395,134705409581170),(396,36573880323514956138250274),(400,517972787932479526),(409,1080990366620459055),(411,12080996520),(412,7121285479051029528691),(413,1080995317913796655),(421,128657760338059),(423,1139513522344231051),(424,1522263958689046546),(425,563012632295694406),(427,139104933027954),(428,1085466478256726161),(429,132507124957249),(430,139104664330354),(440,15436898419),(445,4612136406980380393506),(451,75263823593769874975285383),(461,1139547609419382898),(463,9335174021861143281778),(465,132504104591513),(466,100067639099446),(476,27180114020),(478,139104396075073),(484,194620672491619),(485,14942074387581001416719),(489,842273746773524594),(495,14351814606019314769930),(496,14351832620417824284678),(497,27381235741),(500,63225610018854),(503,15089684368967696883726),(507,1139534964968824946),(508,8634112118189757710366),(509,27381440612),(510,70730646814484620961644594),(511,143617366974359995321851920390),(512,71939609680754869359984774),(514,16107257990),(521,197920146923560),(527,139101979893948),(531,5838921759),(536,517973337956999210),(540,20605366676720917908702815054700265506),(542,15906463915),(543,136354006147224),(544,614090803816416128954730102918),(556,76171477031510404481728626),(557,1121514514984001650),(558,968390482211733654),(559,9298275986130812846194),(569,517970585956311087),(571,1139543212648317098),(573,9150553451042148909206),(585,118761685827734),(587,1139547061341495411),(594,139100771729565),(596,2535600817311031067408994796912680),(601,124259243827314),(603,1121520564580032626),(606,139104932561077),(609,1135041810433212531),(626,1139547610090717298),(631,9335169523761154588851),(632,13282196221657587449894),(636,563016481592983602),(639,14315123789751604543522),(640,2312442300355490579888528234397719),(644,10470006814),(645,14499591230488700059682),(648,3186983),(650,3186987),(657,3186995),(659,9150404784419448447030),(663,3318099),(666,963870386016215063),(685,224308425990184),(690,131951194357894),(693,1116972981198831736),(694,463901001343385614),(697,9187564045422250295326),(698,134155586953330),(708,1135039055613829235),(724,118208976740466),(728,47832447180831),(733,14429667442),(736,1121524412535177270),(744,16711688222),(745,139104396075196),(756,122058341245042),(759,9187577545770603692070),(774,15503966254),(778,8633918497494601515146),(790,10402258975),(791,8191327264457543311495),(793,563013181917028405),(798,16106512399),(809,4362461225),(815,6899902032168378056819),(835,963870386016804894),(844,126455918166118),(857,1058448729051324530),(864,950359589014364275),(867,623996741539576004203577925746),(868,118207097659506),(870,70730646467703047849369630),(873,463901001410535466),(874,579425458483194323611368767535),(875,579425458704555252495883436079),(877,4243233054552609906714),(882,30238650343438),(888,9335137999664885547210),(890,8486367065094702358570),(898,139104597057717),(903,1139516821147631770),(913,139104932995102),(914,1053905541636317214),(918,1035930179346415643),(920,1085498363892047977),(921,12550840474),(922,16175128798),(925,8121114709),(926,1135043453391888414),(927,481917598876090382),(930,463924642386993199),(937,8634112154473641828406),(940,16980082809),(942,517946946456313882),(948,139104597057723),(949,134704738697353),(951,999917328870465671),(954,14905446625006609326090),(957,8634112159971199967296),(958,139104060186781),(969,129207516111002),(974,8389599347),(976,8389140509),(977,544992186337779753),(981,138542827659294),(985,3154370586),(992,47832447049754),(998,56630687752223),(1002,16175161559),(1003,15503966383),(1004,132506923581645),(1007,47832447049742),(1010,8486186851289478258711),(1011,16175161566),(1016,47832447205407),(1032,8389140533),(1042,1085473625686147217),(1043,30239724134425),(1045,1085498367650832529),(1050,14362820694),(1051,13318999609771288756258),(1053,16175128791),(1059,58034933298061260633505928),(1060,1949911),(1064,1139516821147566234),(1073,14899429451),(1076,16979533889),(1080,517972787999858726),(1089,117269494144196338226946082),(1091,122105197422654854925770786),(1092,102816485294234),(1094,106115422830749),(1101,47830836387854),(1107,522480785270726711),(1109,30239925592105),(1111,8486502191235264069766),(1121,63225878470694),(1129,1071985919098724522),(1130,9664061455),(1131,3154370582),(1133,56630687907854),(1134,15053083652733704405030),(1138,85770296107038),(1140,105557411618831),(1148,105565197238336),(1152,1139516821147631786),(1173,67103352950441142543122578),(1178,118761685926038),(1180,1085466478122246174),(1181,139100771664029),(1184,12885393438),(1185,16980582581),(1188,486447590205251631),(1204,122059348205725),(1208,74961887318285597900062784),(1209,118211594469526),(1212,63225878470678),(1227,139104395132958),(1228,9150638968851158327395),(1229,130305751867434),(1230,9150620988537844391975),(1233,40686628233247),(1234,463918595341410335),(1245,105564793733142),(1248,213313578180652),(1251,8389140539),(1252,16624574905800796888358939),(1260,16175055023),(1261,481918149437308975),(1271,4243233079294842822703),(1275,100059182391311),(1281,463901001410535438),(1284,1135043460975190118),(1298,16980475969),(1299,1135039057962213437),(1300,963870386016346143),(1305,4362510365),(1311,8121122917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569091 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3c18288631345 0x86c24b865c8143 0x20c33180a1071a 0x2940ac87b301c6) (w 0x165c33080a90af2 0x2bc05e88350102 0x7fc0ed4081801e 0x15e423781ef0107)) (q (w 0x45c46b806102b2 0x57a040c08112f2 0x2042dd80e3014a 0x7e2040c0bd106a) (w 0x1fa040c081014a 0x165a024c8350092 0x2d4057804904f6 0x1832024c081017a))) (q (q (w 0x126007804911ae 0x32c1cc80e70b4d 0x2a405e80af106a 0x12404087d704ae) (w 0x5640378117001e 0x191a024c00f0fae 0x3c12b80490e6a 0x1fe12b86468093)) (q (w 0x3c3be899b0769 0x12241b583508103 0x55c00140a5891a 0x1fc41b583510a7a) (w 0x183c1e3848d0912 0x3c402482090d62 0x3dc41a40a781de 0x60c12b80a70592)))) (q (q (q (w 0x38c024807f0312 0xf1c35840a7801e 0x674001853d014a 0xb24104821d0256) (w 0x2d405c883504ae 0x60c05387c10226 0x29e024807f0312 0x674001853d0149)) (q (w 0x82410e83c70256 0x44c05c80b50f82 0x2ee00880a68163 0x4ac02081b50069) (w 0x5c3ae821d016a 0x29423983c8802f 0xf417385530a82 0x2e421580ef0222))) (q (q (w 0x82405388d7017a 0x5643d980bb02b2 0x30c46b40358176 0xd43d9804181c6) (w 0xd603f80bb02b2 0x10c203fc00f13b2 0x20435b40a78e62 0x54c34b872d0392)) (q (w 0x82407189c90252 0x2ee02481990db6 0xb2441a40418082 0x95c05d80410f82) (w 0x1060ac80490306 0x2ee10182b513b5 0x56412b89f70e7d 0x2041fd864c817f))))) (q (q (q (q (w 0x38c07482e70b6e 0x95c0cc85f30c7e 0x56405f81550f66 0x95c02480410c86) (w 0xd43f3818900fe 0x5c08a4035801e 0x10601a865c802f 0x1a410582010319)) (q (w 0x512034c11704a6 0x95c31b80490306 0x60c0a2863680ff 0x94401a807e817f) (w 0xd431b865902a6 0x10406a804904ae 0x5f428f81e680ff 0x15b4501819300da))) (q (q (w 0x17dc16e86d502de 0x12403f865b0cb2 0x1b612b80350c6e 0x165c03683a302b1) (w 0x10412b8637015e 0x29c438406d806a 0x76c0ec8149031e 0x5bc0ac846903e2)) (q (w 0x1fc036811700c2 0x12401a865b0cb2 0x8443ba40498082 0x15b450180450366) (w 0x1b605a80b90222 0x20d402087d50091 0xd412b8637017a 0x18dc0f8808280ff)))) (q (q (q (w 0x184024804108ca 0x95c01a807f022e 0xd403f811705d6 0x17ac39e84ce806b) (w 0x12606787448083 0x178c36683c702a6 0x1860cc85cf0bbe 0x175c008847302b1)) (q (w 0x14401a85e3006a 0x1fe01a85e68023 0x1742024c0491291 0x11a40ca4083806a) (w 0x136c030815903e2 0x62401a85d70082 0x7c40ca40418106 0x209416a82e880c3))) (q (q (w 0x1840ac89db0552 0x62401a85d70412 0x1fc008804108ce 0x3ac033873e8023) (w 0x1b6c02582b3056e 0x202020c20913b6 0xdea025c0e30332 0x12c2f680bb0572)) (q (w 0x177c45580410b5e 0x8244ed86db0b9e 0x3c3f3807e8083 0x178c11d86868097) (w 0x95c164803504ae 0x1fc00787350306 0x10d2008c0110096 0xcfc1838551028e)))))) (q (q (q (q (q (w 0x1752030c3530772 0x4601a82570022 0xd400881210ae1 0xaa4020816480cf) (w 0x20ac234875902b2 0x134424e8571081a 0x265c0338687099e 0x175c0c4807f04ae)) (q (w 0x3c02580350bc6 0x15c408f85088083 0x4401a80410bda 0x10600783b48023) (w 0x1e4a025c00f0edd 0x3c1d84067801e 0x20e00783b28103 0x22ba053c00f1255))) (q (q (w 0x3c2f440bb801e 0x32e00781268187 0xd2a067c00f01f1 0x3c31740df801e) (w 0x39e007824a81c3 0x25c2075c00f12d1 0x3c11a40ef801e 0x3e6007838681ef)) (q (w 0xda07dc00f0d8d 0x3c04a4037801e 0x1fc0498010801f 0x1fe06d87448023) (w 0x178c392873d114d 0x4dc22040958bae 0x41e0df81ae81b7 0x1002084c1bf0c29)))) (q (q (q (w 0x6fc4dd410f837e 0x46e0df81ac8223 0x56208fc1bf0601 0x6fc07b4015802a) (w 0x4860df816081ef 0x56201bc03702b1 0x442ea407380e6 0x179a008c03504ae)) (q (w 0x176201ac011004a 0xd40088025077a 0x942eb85d90f56 0xf5c24441278022) (w 0x16c32e412d87ba 0x1fc358405b8492 0x65c1e280650122 0x49c01f824900b6))) (q (q (w 0x193c01985d680b7 0xf8400b40658022 0x6e415580b909fe 0x4b417082e5040e) (w 0x4433840178412 0x1fc02d81f680ff 0x842eb405b8cba 0x1762010c0110c9e)) (q (w 0x1f3435b4127884e 0xbc02d412f8bda 0x4a402e405b80a2 0x230c15682ab02ee) (w 0x82409682e105ca 0xac40d482de80bb 0x1dec04c80b08263 0x16c008866d0cde))))) (q (q (q (q (w 0x19400885e70066 0x2660b886b080cb 0x8240cc84730051 0x19605180648053) (w 0x1fc008803b0bcd 0x1b140e486b88077 0x8242f3812d0c1e 0x16c032803b0cba)) (q (w 0xec124807a8077 0x2c61b6831880cb 0x4de00880250bb1 0x179c09fc0110099) (w 0x1940c180110ce2 0x24201ac03500b6 0x19612482c9025e 0x16c0c180350076))) (q (q (w 0x4fc03f865d138e 0x271c01a85ed00fe 0x17aa01ac07f0cba 0x44012803b90d2) (w 0x7f4068412f826e 0xaa422789db1292 0xb12068c4eb09ce 0x20dc20941378402)) (q (w 0x50e06a8034827f 0x9340dc81e3026d 0x1b4a09bc2e105ca 0x3d20a2c19303c2) (w 0xb841728137057a 0x17dc26484db05b2 0x4bc0a281530caa 0x196c008864f0cb2)))) (q (q (q (w 0x9240c1807b00b6 0xb9209bc12f00b6 0x50c09b81478486 0x4bc01a80110c9e) (w 0x53c03e8016826f 0x4b4461805d0252 0x54c02440178412 0x19bc336877b0332)) (q (w 0x126104812d0bf6 0xaac0e281050e45 0x230c17082e502a2 0x50c0248209025a) (w 0x136c0978137006a 0x60c03d801100b6 0x176097805b0492 0xd5c0a380d10cdd))) (q (q (w 0x50c02e811f0576 0x16c1248011026e 0x25202ec12f006a 0x16c02e8011004a) (w 0x86010803480f7 0x2bc04882f10b31 0x9244bc87f10152 0x176424683490412)) (q (w 0x17b203ec2090ef6 0x132403e89c7002e 0x16c02e80110042 0xafc07a401780f6) (w 0x514010c2e105ca 0xb6432c866302a6 0x17dc32a865b0c9e 0x1f602d805d0022))))))) (q (q (q (q (q (q (w 0x1244ed84df1291 0x82433783fd0ef6 0xa409886be8093 0x132400b807d0092) (w 0x16c02e801100f6 0xb240a08090802f 0x60c12480bf0226 0x193c2fb801700b6)) (q (w 0x17433186590022 0x78c28040298bae 0xb941268251057e 0x49c048404985c2) (w 0x60c12480110592 0x19203dc05b002e 0x5c02d818300ba 0x24c03d8029138e))) (q (q (w 0xcc2ea4017806a 0xa600b80110c72 0x1754012804d00e9 0xd600b80110c72) (w 0x4403f800d0bcd 0x4403540298052 0xa62f38029006a 0x2201ac03700e5)) (q (w 0xa2004c26104d6 0xaac05840378126 0xb8426784d103c2 0xd42e785eb05ca) (w 0x17ac01485e30196 0x17642eb80170baa 0x5ea01ac011004a 0x1764014803508ce)))) (q (q (q (w 0xa201ac011004a 0x942b8404d81aa 0x1d2012c0350022 0x5c008800d0066) (w 0x341378638801b 0x5e01280170022 0xdb408d877b090d 0xdc41e082470cee)) (q (w 0xb9c2dd854307f6 0x38c07880e907c2 0xa408887b3015a 0x166433485fb0c9e) (w 0x13400680170022 0x226c41a4033804a 0x3447485990066 0x13400b80250022))) (q (q (w 0x943918028801b 0x442ec85d70f56 0x221a006c037001a 0xa1400640118456) (w 0x960c0800c802f 0xa600682cb0425 0x1294041843d09dd 0x3407e82d101d6)) (q (w 0xa409a86708067 0xd041f74029807e 0x1b1404c83fb086a 0x191c307869f0bce) (w 0x2642c48486806b 0xa3c07e80830692 0x3435c86c3006a 0x22340064035831e))))) (q (q (q (q (w 0xa3c1df86c4806f 0xfc0148035006e 0x197c07e8a26806f 0xdc016867105c2) (w 0x3401f8029006a 0x9ec37285a68053 0x191c04c84350682 0x174401f8189031e)) (q (w 0x1b04041402d8052 0x3444482a7006b 0x2bc13d85a6806f 0xdc07181130c8e) (w 0xb601485d1005a 0x32026c1ab0019 0x404006405b8546 0x19607f800c80bb))) (q (q (w 0x32035c0fd0019 0xa7c00640738532 0x1ee152800c80eb 0x3203ec2d10019) (w 0x5c0d1407f854e 0x2c600b820e812b 0x3205fc21f0019 0xa6c00640d18596)) (q (w 0x3c61e9800c81d3 0x3207ac3090019 0xce400640fd896e 0x406428800c81ff) (w 0x32082c1090019 0x1ccc00641099276 0x49e480800c8237 0x3ca061c0c30019)))) (q (q (q (w 0x1da400640f3802e 0x3ae075800c8253 0x3200ac0150019 0x7d400640f781ee) (w 0x4c6132800c825f 0x3209ac65f0019 0x1c3c0064137859e 0x516359800c8287)) (q (w 0x320a3c01707fd 0x48400640318062 0x3b6076800c8243 0x3206bc0d70019) (w 0x324006400f801e 0x8e011800c8193 0x320a7c0170461 0x5c0a0400d869e))) (q (q (w 0x1b600b806c8283 0x1ae200bc0170091 0xe40754049807e 0x3a4276403980fa) (w 0x10d422783290082 0x63c35880990862 0x3aa03ec049007e 0x26408184350652)) (q (w 0x12403e86710d8a 0xb60c7802d007e 0x21c04487530919 0x39c0294049816a) (w 0x2bc04885a70732 0x191c04c85650f82 0x19402e80e30226 0xa401685e7006e)))))) (q (q (q (q (q (w 0x109c2f34029807e 0xde0488647005b 0x88c25980fb08b1 0x8c01b403f84be) (w 0x107c04040298052 0x37c01f403788ba 0x54014403f84be 0x19342938486802b)) (q (w 0x35400a40298ea6 0x14e4cc86b4802b 0x422032c0cb0ad5 0x8e411440398072) (w 0x20639e83f880fb 0x10200ac0a30029 0x13c19d804f0886 0x59c0c54041802a))) (q (q (w 0x25c05d809104ee 0x1b0409a800700fe 0x1e020807f05fa 0x10612687e5049d) (w 0xccc03fc6f50029 0xccc3384097802a 0x1b603681148147 0x444474866d0c72)) (q (w 0x10ac04b812b0666 0x45a04bc0150bce 0x28c00a406d80da 0x7f403d4007800e) (w 0x174c005810680f7 0x4040a180d10452 0x28e01780068017 0x63410084a307f9)))) (q (q (q (w 0x10e403480490172 0x1b5c0a9840f0642 0x18e42fd86690cde 0x2ee2ec866d0cea) (w 0x35600a88691339 0x63206fc06f0ad9 0x2e40f1887107b2 0x45c501806d0092)) (q (w 0xb92074c12b07d2 0x37c07480eb8386 0x6341e581ce81bf 0x94410588870172) (w 0x1a6412682e502ea 0x37c30386970d5e 0x35600a80d507d2 0x3a6218844f1449))) (q (q (w 0x122207dc1c105c9 0xc2518525029e 0x45c024801f031a 0x19140cd85f30386) (w 0x3ec1f8840f07ea 0xb9432187530c7e 0x190c325864501d2 0x1ea06ac01501aa)) (q (w 0x3a412682a9031e 0x17542f2894102a6 0x28c05d80d50bc6 0x54003800b09b6) (w 0x63c1de807e80f7 0xf7c2aa407f88ee 0x5d4034819b09e2 0x54c3a288f90872))))) (q (q (q (q (w 0x17ec334866f0ef6 0x136c2ec866d0c72 0x2ee0a980de80d3 0x209c06ac27d0b45) (w 0x2ee05d80df8d32 0x10c40aa82a11381 0xc2c02c40e9839e 0x3a40e0832109e2)) (q (w 0x21400d81e303c2 0x1ecc46b806f05ca 0x17cc32187530c8a 0x265c26484db0176) (w 0x1ec264807f00d2 0x1c1b880150016 0x16601e806c8017 0x8443d183d90275))) (q (q (w 0x66c0c983c713de 0x15b402c80490172 0x54c1f48117007a 0x2372034c01500de) (w 0x2e40be819b042a 0x45c501856d0092 0x1bc036c15307e2 0x1a430b80530d7a)) (q (w 0x2ca034ca09002a 0x10d400c84510086 0x63200cc56d0862 0xfa410580190616) (w 0x54c3d187450912 0x17ac2f285ed0e4a 0x173c2ef85e30e7a 0xc8200cc01500d2)))) (q (q (q (w 0x6c1238155003e 0x27dc021c117022a 0x175401487530c8a 0x642f9863f0c86) (w 0x6600580150146 0x124c26183050bdd 0x2f40488225126a 0x94400a81530152)) (q (w 0x352014c01502a6 0x37a034c117015e 0x1f6400580150052 0xa61b880070032) (w 0x178c50181df0ae5 0x235449c857280f7 0x1c00c802900f6 0xf1c0364029802a))) (q (q (w 0x1324037803d00b2 0x1a434c4059802a 0x16600a806f00b2 0x15b40be8193027d) (w 0x113c24040699406 0x235449c8345085e 0x1d14206863300d2 0x17942f6872513de)) (q (w 0x1642e785df0bc6 0x132400580150052 0x18e2014c0070032 0xe942e0827906b6) (w 0x8542ad405988ca 0x21c40e6801f02fa 0x2044443406d8642 0xe9413c863905ca)))))))) (q (q (q (q (q (q (q (w 0x6c03681550422 0x132408b81150092 0x190c326863f0be6 0x1644fb86450ea6) (w 0x2c00c80290baa 0x1e08d8007002a 0x2e090823f0e09 0x1a00cc7b30ba9)) (q (w 0x179c014c0150c5a 0x1ecc00a4049805e 0x82c0c6405981c6 0x1a424f87a30912) (w 0xd0c4f786330ada 0xc8418585df0b9e 0x17b4392801502a6 0xa42f180490bca))) (q (q (w 0x48404d807c8053 0x1ee21c832080d3 0x84203ec15301d6 0x934128820b003e) (w 0xfa403e81cd110e 0x54c190807b0336 0x1ec03485d880f7 0x178c2e785df0bca)) (q (w 0x1c01484db00b2 0x38c00c8049002a 0x52003c015000e 0x1a7c443401980de) (w 0x66c108867107d2 0x2e405a81cf039a 0xa600a803d022e 0x1b0a024c0a10029)))) (q (q (q (w 0x124c206839909a2 0x5242d380490322 0x38c05780a90052 0x45c05e8091022a) (w 0xd40a140298d72 0x45407180290016 0x1c00c8093002a 0x24c003400b8bce)) (q (w 0x191a005c00b0033 0x14400580198032 0x144003400b800e 0xd63ce85ea8053) (w 0x268c19587a101e5 0x169c1cc8493060a 0x2d4054803d0d72 0xcda024c0b9015e))) (q (q (w 0x9e407b80ff04e6 0x45407180490ce2 0x45c3ef80910d8a 0x1bc00a800b0052) (w 0x126005809f002a 0x24202cc18d039d 0x12403787df1076 0x179c024c015000e)) (q (w 0x1a408f803480d3 0xa400a82bb000e 0x1e024800b0bda 0x62005c0930c8d) (w 0xcc0844007800e 0x1014136800c8033 0x38c07a82fb01f2 0x1c02883710f66))))) (q (q (q (q (w 0x194c055400d802a 0x1a7c30786c50053 0x95c00680338ce2 0x211a006c007002a) (w 0x17c070832501ce 0x6417d806703ae 0x77c071800504ae 0xb943d98587019e)) (q (w 0x5400382570ce2 0x95c0198051001a 0x1ac2006c007002a 0x183c34f868f00ee) (w 0x362f3800d00a2 0x9b406b84bd00c5 0xf9c11b4035800e 0x1b0c12b86710c1e))) (q (q (w 0xa8439d82688093 0x264067801b0026 0x45c3d980850092 0x18f435c80350d86) (w 0x54003869f0c1e 0x1c12b8033001a 0x10c243400d802a 0x3600685e68067)) (q (w 0x1dc05240358126 0x97400181fd0a7a 0x6c036814902aa 0x235c3d980a9010a) (w 0x19a4337866d0ef6 0x132412b88e90bf6 0x10e07283e28007 0x169405680390b8a)))) (q (q (q (w 0x10c2e140498d36 0xe62d180ad0072 0x6c07481c100d9 0x10e01e8085078e) (w 0x12402186970071 0x1ecc26d84c904de 0x1bc017803d11ae 0x11e18380468073)) (q (w 0xc17281e10071 0x1c006802f006a 0x2ac35b4039802a 0xf417281e30d2e) (w 0x2ac35f404980de 0x8400d814c80c7 0x18c02183c7057e 0xf40f181e1010a))) (q (q (w 0x2b40a3402185c2 0x1a6c096859f0036 0x8404283d70272 0x1ecc46b84c90492) (w 0x9bc037803d05ca 0x162010c02f0092 0x78c441851102ba 0xbc01080028093)) (q (w 0x1c00a80350072 0x14440384003801a 0x78c44388830422 0x10b42444021807a) (w 0x7405889a3039e 0x220c0248523003e 0xe604a81ce803f 0x8428a8001003a)))))) (q (q (q (q (q (w 0x60f080851106 0x76037803d003d 0x58c046808b09f1 0x122a00fc113022e) (w 0x199a010c0870112 0x1bc44248329134a 0x12612b801508ca 0x7f413484a107f9)) (q (w 0x1400981050542 0x19d433485fb01de 0x6c071808504ae 0x19bc3bd88d70f66) (w 0x541b886770092 0xca009c2570cda 0x127c017866f0ef6 0x19a433686750026))) (q (q (w 0x1c12b88e90bf6 0xc01a8015001a 0x128c25080108027 0x126017800c8023) (w 0x1ad417281e10085 0x1bc3d988d70d7a 0x122c00882e48087 0x20c0fe8349025a)) (q (w 0xf40658005020a 0x10c3d980e300de 0xd40038049002a 0x2002c0130006) (w 0xf434b82e51022 0x10e04280468003 0x10ac02188490d25 0xf400a806f08ca)))) (q (q (q (w 0x1bc46b87b30002 0x11e00a82490856 0x2c427c836906a1 0x221c441852f0a46) (w 0x28fc408803d05ca 0x1bc01e82490086 0x127c46b87b3010a 0x53428a80388087)) (q (w 0xf417281e11106 0x402180468073 0x92403788d70f66 0x132a000c42b002a) (w 0x73c058848907d6 0xe444180450a46 0x84408811505ca 0x20440a6401f803e))) (q (q (w 0xb9400d81e100da 0x1a9c35e86b500a6 0x1ecc042806f007a 0x74172402191ae) (w 0x1ecc04286970d5e 0xf1c019401d91ae 0x7e24f803d003e 0x21c400d8155028d)) (q (w 0xf641eb869b025a 0x127c408801d003e 0x1ecc01e80850042 0x14000806f11ae) (w 0x5400180350026 0x600680070492 0x1764041806b11c9 0x17b4243834904ae))))) (q (q (q (q (w 0xd42f187250e46 0x4003800d005e 0x10c426f82e08007 0x142c2ab84f10382) (w 0x78c0f084c9094e 0x1c8c2f6800305ca 0x3401785e50e4a 0x95c2ec85df0b9e)) (q (w 0xd42f18015000e 0x148c01340038002 0x16243808f0162 0x177c2e7824907f2) (w 0x16bc51985e30e4a 0x3612b85d90032 0x17642ef85cf0021 0x12400685eb04ae))) (q (q (w 0x1c00080350006 0x95c2ec82e5002a 0x42f68001000e 0x20440028080801b) (w 0x1c9400684db093e 0x178c00185eb0092 0x173c2ef85d9006a 0x95c12480150002)) (q (w 0xc3c0874001800e 0x400a846b052e 0x2a407181308007 0x400a88d7022a) (w 0x5a002c01500de 0x36172800783c2 0x52008c18f01d9 0x5e057801391ae)))) (q (q (q (w 0x6e2cc86390bb2 0x7600080b70029 0x4a00fc137073d 0x37200ec01d02ce) (w 0xa42f640218002 0xea013c5df0b9e 0x9c019c5e70e46 0x6e00a801b003a)) (q (w 0x6c00280330bb1 0x7405585ec803b 0x173c2ef85d90ca6 0x6e00d8015000a) (w 0x177c2e7800701b1 0x1e2ea8001002a 0xc400ec02f0045 0xce00d80278002))) (q (q (w 0x41c2038317024d 0xe0c19180cd0096 0x174053847b074e 0x95c2dd80f704be) (w 0x84094835d002a 0xcc000801b0062 0x17c36480788043 0xd6402d843f0ed6)) (q (w 0x7ec02e8123014e 0x16ec00c825f0aea 0x494018809d04ae 0x9409780d101a6) (w 0xcec0c180010036 0x6c01280150042 0x400e40198066 0xbc00985e6803b))))))) (q (q (q (q (q (w 0x6c12b801d02ce 0x119c00b85a6803b 0x119c2f34017809e 0x5c3234021809e) (w 0x13c12b84670042 0x135c05340178036 0x27412b825f0aea 0x7400b81830002)) (q (w 0x6c12b8a290036 0x7ec0b34021802a 0x4020825103fa 0x17542f181530306) (w 0x8400a801b04ae 0x14d2010c01d002e 0x60c0008013007e 0x7400c801b04ae))) (q (q (w 0x1a1a009c021002e 0x60c00985e3007e 0x6400e8021002e 0x4e00d82570002) (w 0x24200bc0010045 0x663238017005a 0x6200dc26f0025 0x25a00cc01b005e)) (q (w 0x109c048401d80a2 0x8e00e87d50043 0x54c006c00d0bd9 0x177c2ec85e3077a) (w 0x5400080230b9e 0x1932011c051003a 0x190c18383bd00ae 0x1f5404880230c72)))) (q (q (q (w 0x7600e80510002 0x514007800900c9 0x40288019003a 0x13446940098026) (w 0xfdc00180db03ae 0x414b802b013a 0x9f400f400388d6 0x4c000894306ae)) (q (w 0xe6c1ce82f8801f 0x407e801309ca 0x2f42dd80908033 0x5c2d88090803b) (w 0x7e0498017802a 0x116c12f80c10231 0x840c180010026 0x1eca00fc009003e))) (q (q (w 0x191c00c864d0282 0x24400581830c86 0x7c2f9863900aa 0x2e0048001002a) (w 0x3200cc0930bce 0x178c0a985e70e46 0x177c2ec85d50032 0x400a800b0b9e)) (q (w 0x24c00b86468017 0x740398036801b 0x4f40fd40178152 0x5c00481830002) (w 0x40fd83f704be 0x8400680090306 0x236c08587b2802f 0x34321801513ee))))) (q (q (q (q (w 0x5c00080550122 0x18e4014864c802f 0x24421385f30c7e 0x60c0008017007e) (w 0x2c0068009002a 0x17ac43485d8801b 0x133c26f84a8802f 0x52c0a981c103c2)) (q (w 0x17b400380d91282 0x17ac2ea85d9002a 0x3400b80090bca 0x1600280078016) (w 0x4c063822701e1 0x16ba005c001017e 0x3241df80610022 0x400585dd10d2))) (q (q (w 0x6c2f585e50bbe 0x2400380050bb2 0x4cc02d8074800b 0x16a408040078002) (w 0x14018800100ba 0x31418a89728013 0x3dc12f8009000e 0xc0688013002a)) (q (w 0x95c0008093001e 0x12001c0050062 0x31402d4007804e 0x97c00481fb006e) (w 0x41fb80d10026 0x1c0c180050062 0x9ec00940038006 0x43422f4007800a)))) (q (w 0x2600980050002 0x12000c0010185 0x22002c013023a 0xc00380050002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h31 h39 h44 h48 h55 h59 h61 h64 h79 h86 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u46 := (R (R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64) u176 176)
  have u40 := (R (R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64) u176 176)
  have u38 := (R u46 (R u40 (R u34 Z1916 34) 40) 46)
  have u104 := (R u40 Z2011 40)
  have u36 := (R u48 (R u40 (R u39 Z2016 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2019 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2020 39) 40) 48)
  have u110 := (R u46 Z2329 46)
  have good : Claims4 f s2569091 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1239,(R Z2641 u123 123),Z3995⟩,⟨Z406,(R u92 Z1444 92),(R (R Z2911 u104 104) u128 128),Z4097⟩,⟨(R u109 Z664 109),(R u98 Z1742 98),Z3324,(R u109 Z664 109)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2197,(R Z3911 u8 8),(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1277,Z2691,Z4019⟩,⟨Z486,(R (R Z1496 u95 95) u125 125),Z2968,(R Z4146 u56 56)⟩,⟨Z820,(R u98 Z1829 98),Z3546,Z820⟩,⟨Z1046,(R Z2271 u112 112),Z3933,Z1046⟩⟩,⟨⟨(R u1 Z206 1),(R u92 (R u82 Z1325 82) 92),Z2739,Z4043⟩,⟨Z542,Z1515,Z3013,(R Z4162 u56 56)⟩,⟨(R u82 Z907 82),(R u40 (R u39 Z1962 39) 40),Z3706,(R u82 Z907 82)⟩,⟨Z1130,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3954,Z1130⟩⟩,⟨⟨Z300,(R u92 Z1423 92),(R Z2804 u86 86),Z4063⟩,⟨Z613,(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),(R u46 Z3196 46),Z613⟩,⟨Z949,Z2106,Z3816,Z949⟩,⟨Z1184,(R u98 (R u82 Z2583 82) 98),(R Z3974 u79 79),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1248,(R Z2645 u123 123),Z4006⟩,⟨(R u1 Z421 1),Z1453,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4117⟩,⟨(R Z719 u110 110),(R u39 Z1764 39),Z3445,(R Z719 u110 110)⟩,⟨(R u82 Z1009 82),(R Z2217 u123 123),(R Z3915 u8 8),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1285,Z2699,Z4027⟩,⟨Z512,Z1500,Z2978,Z4150⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z3613,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1065,(R u109 Z2313 109),Z3937,Z1065⟩⟩,⟨⟨(R u1 Z213 1),Z1341,(R Z2748 u125 125),Z4047⟩,⟨Z554,Z1529,Z3071,Z4166⟩,⟨Z917,Z2064,Z3749,Z917⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2511,Z3958,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z317,(R u92 Z1427 92),(R u127 Z2841 127),Z4071⟩,⟨Z621,(R (R Z1656 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),Z621⟩,⟨Z960,(R u46 (R u34 Z2122 34) 46),Z3854,Z960⟩,⟨Z1213,Z2597,(R Z3978 u79 79),Z1213⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1260,(R (R Z2670 u36 36) u56 56),(R Z4010 u56 56)⟩,⟨(R u65 Z440 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2947,Z4121⟩,⟨Z735,Z1781,Z3495,Z735⟩,⟨Z1025,Z2252,Z3921,Z1025⟩⟩,⟨⟨Z139,(R u18 Z1293 18),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4031⟩,⟨Z519,Z1504,Z2994,(R Z4154 u56 56)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1887 109),Z3639,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1074 u86 86),(R (R (R u109 Z2323 109) u110 110) u125 125),Z3941,(R Z1074 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2762,Z4051⟩,⟨(R Z561 u79 79),Z1536,(R (R (R (R (R Z3096 u28 28) u44 44) u59 59) u64 64) u188 188),(R Z561 u79 79)⟩,⟨Z934,(R Z2086 u45 45),Z3773,Z934⟩,⟨Z1171,(R Z2537 u97 97),(R Z3962 u79 79),Z1171⟩⟩,⟨⟨Z329,(R u92 Z1432 92),(R Z2855 u103 103),(R Z4075 u56 56)⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),(R (R Z3229 u110 110) u128 128),Z632⟩,⟨Z966,(R u98 Z2151 98),(R (R Z3897 u8 8) u79 79),Z966⟩,⟨Z1217,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3982,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1268,Z2680,Z4014⟩,⟨(R u65 Z447 65),Z1479,(R (R Z2961 u123 123) u125 125),Z4142⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R Z1794 u97 97) u103 103),Z3506,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1038,Z2259,Z3925,Z1038⟩⟩,⟨⟨Z186,(R u92 (R u82 Z1316 82) 92),Z2732,Z4035⟩,⟨Z529,Z1509,Z3001,(R Z4158 u56 56)⟩,⟨(R u18 Z898 18),(R u98 Z1938 98),Z3670,(R u18 Z898 18)⟩,⟨(R u18 Z1087 18),(R (R u109 Z2328 109) u125 125),Z3945,(R u18 Z1087 18)⟩⟩,⟨⟨Z275,(R u92 Z1375 92),Z2782,Z4059⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1547 u86 86),(R (R Z3118 u123 123) u128 128),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z938,(R u109 Z2096 109),Z3799,Z938⟩,⟨(R Z1179 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z3966 u79 79),(R Z1179 u95 95)⟩⟩,⟨⟨(R Z402 u104 104),(R u92 Z1438 92),(R (R Z2906 u104 104) u128 128),Z4081⟩,⟨Z652,(R u98 Z1736 98),Z3318,Z652⟩,⟨(R u18 Z974 18),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R Z3902 u8 8),(R u18 Z974 18)⟩,⟨Z1228,Z2624,Z3986,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1242,(R Z2642 u123 123),Z3996⟩,⟨(R u1 Z411 1),(R u92 Z1446 92),Z2912,Z4099⟩,⟨(R Z665 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3325,(R Z665 u79 79)⟩,⟨(R u82 Z999 82),Z2205,(R Z3912 u8 8),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1280,Z2692,Z4020⟩,⟨Z497,(R (R Z1497 u95 95) u125 125),Z2969,Z4147⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1839 98),Z3553,(R (R Z825 u79 79) u112 112)⟩,⟨Z1048,(R Z2272 u112 112),Z3934,Z1048⟩⟩,⟨⟨(R u1 Z207 1),(R u92 (R u82 Z1329 82) 92),Z2742,Z4044⟩,⟨Z546,Z1516,Z3015,(R Z4163 u56 56)⟩,⟨(R u82 Z909 82),(R u40 (R u39 Z1965 39) 40),Z3742,(R u82 Z909 82)⟩,⟨Z1132,(R u127 (R u109 Z2420 109) 127),Z3955,Z1132⟩⟩,⟨⟨Z314,(R u92 Z1424 92),(R Z2805 u86 86),Z4064⟩,⟨Z618,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z3199 u61 61) u64 64) u190 190),Z618⟩,⟨Z950,(R u109 Z2109 109),Z3817,Z950⟩,⟨Z1187,(R u98 (R u82 Z2586 82) 98),(R Z3975 u79 79),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,(R Z2646 u123 123),Z4007⟩,⟨(R u1 Z423 1),Z1455,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4118⟩,⟨(R Z720 u110 110),(R u39 Z1765 39),Z3488,(R Z720 u110 110)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2219 u123 123),(R Z3916 u8 8),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1286,Z2700,Z4028⟩,⟨Z513,Z1501,Z2990,Z4151⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1868 39),Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1069,(R u109 Z2315 109),Z3938,Z1069⟩⟩,⟨⟨(R u65 Z226 65),Z1355,(R Z2751 u125 125),Z4048⟩,⟨Z558,Z1530,(R (R (R (R Z3092 u44 44) u59 59) u64 64) u188 188),Z4167⟩,⟨Z922,Z2067,Z3756,Z922⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2512,Z3959,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 Z318 39),(R u92 Z1428 92),(R u127 Z2843 127),Z4072⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),(R (R (R Z3226 u110 110) u125 125) u128 128),Z624⟩,⟨Z961,(R u34 Z2125 34),Z3866,Z961⟩,⟨Z1214,Z2598,(R Z3979 u79 79),Z1214⟩⟩⟩,⟨⟨⟨Z88,Z1262,(R (R Z2673 u36 36) u56 56),Z4011⟩,⟨(R u65 Z441 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2948,Z4122⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z1782,Z3496,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1027,Z2253,Z3922,Z1027⟩⟩,⟨⟨Z172,(R u18 Z1297 18),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4032⟩,⟨Z522,Z1506,Z2995,Z4155⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1898 109),Z3641,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1077 18),(R (R (R u109 Z2325 109) u110 110) u125 125),Z3942,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2776 u38 38) u56 56),Z4054⟩,⟨(R Z563 u79 79),Z1539,Z3111,(R Z563 u79 79)⟩,⟨Z935,(R Z2089 u45 45),Z3774,Z935⟩,⟨(R Z1176 u95 95),(R Z2538 u97 97),(R Z3963 u79 79),(R Z1176 u95 95)⟩⟩,⟨⟨Z332,(R u92 Z1433 92),Z2886,Z4076⟩,⟨(R Z643 u45 45),(R u34 Z1726 34),(R u127 Z3260 127),(R Z643 u45 45)⟩,⟨Z967,(R u98 Z2157 98),(R Z3899 u8 8),Z967⟩,⟨Z1218,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3983,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1271,Z2681,Z4015⟩,⟨(R u65 Z449 65),Z1481,(R (R Z2964 u123 123) u125 125),Z4143⟩,⟨Z814,(R (R Z1795 u97 97) u103 103),Z3517,Z814⟩,⟨Z1039,Z2265,Z3926,Z1039⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1319 82),Z2733,Z4036⟩,⟨Z530,Z1510,Z3003,Z4159⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),Z3697,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1089 18),(R u48 (R u46 Z2341 46) 48),Z3946,(R u18 Z1089 18)⟩⟩,⟨⟨Z288,Z1381,Z2787,Z4060⟩,⟨(R u92 Z597 92),(R Z1552 u86 86),Z3177,(R u92 Z597 92)⟩,⟨Z940,(R u109 Z2097 109),Z3800,Z940⟩,⟨(R Z1180 u95 95),(R u34 (R u18 Z2560 18) 34),(R Z3967 u79 79),(R Z1180 u95 95)⟩⟩,⟨⟨(R Z403 u104 104),(R u92 Z1439 92),(R Z2907 u128 128),Z4091⟩,⟨(R u109 Z653 109),(R u98 Z1737 98),Z3319,(R u109 Z653 109)⟩,⟨(R u18 Z982 18),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R Z3903 u8 8),(R u18 Z982 18)⟩,⟨(R Z1234 u86 86),Z2632,Z3987,(R Z1234 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1245,Z2643,Z4003⟩,⟨(R u1 Z417 1),Z1447,Z2922,Z4101⟩,⟨Z671,Z1746,Z3327,Z671⟩,⟨(R u82 Z1000 82),Z2211,(R Z3913 u8 8),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1282,Z2696,Z4023⟩,⟨Z498,(R Z1498 u125 125),Z2971,Z4148⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1840 98),Z3559,(R (R Z826 u79 79) u112 112)⟩,⟨Z1063,(R Z2274 u112 112),Z3935,Z1063⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1331 82),Z2745,Z4045⟩,⟨Z547,Z1525,Z3016,(R Z4164 u56 56)⟩,⟨(R u82 Z914 82),(R u39 Z1971 39),Z3745,(R u82 Z914 82)⟩,⟨Z1135,Z2488,Z3956,Z1135⟩⟩,⟨⟨(R u39 Z315 39),(R u92 Z1425 92),(R u127 Z2834 127),Z4065⟩,⟨Z619,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),Z3221,Z619⟩,⟨Z952,(R Z2114 u97 97),Z3823,Z952⟩,⟨(R (R Z1205 u8 8) u56 56),(R u98 (R u82 Z2587 82) 98),(R Z3976 u79 79),(R (R Z1205 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1254,Z2647,Z4008⟩,⟨(R u1 Z424 1),Z1464,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4119⟩,⟨(R Z721 u110 110),(R Z1770 u36 36),Z3489,(R Z721 u110 110)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2221 u123 123),(R Z3917 u8 8),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1287,Z2719,Z4029⟩,⟨Z517,Z1502,Z2991,Z4152⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1877 u38 38) u45 45),Z3635,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1070 u86 86),(R u109 Z2317 109),Z3939,(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R Z2752 u125 125),Z4049⟩,⟨(R Z559 u79 79),Z1532,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R Z559 u79 79)⟩,⟨Z924,Z2074,Z3765,Z924⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2513,Z3960,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 Z319 39),(R u92 Z1429 92),(R u127 Z2847 127),Z4073⟩,⟨Z626,(R u34 (R u1 Z1666 1) 34),(R (R (R Z3227 u110 110) u125 125) u128 128),Z626⟩,⟨Z962,(R u46 (R u34 Z2134 34) 46),Z3868,Z962⟩,⟨Z1215,Z2610,(R Z3980 u79 79),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1264,Z2678,Z4012⟩,⟨(R u65 Z443 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2959 u123 123) u125 125),Z4123⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z1792,Z3498,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1032,Z2257,Z3923,Z1032⟩⟩,⟨⟨Z184,(R u18 Z1305 18),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4033⟩,⟨Z524,Z1507,Z2997,Z4156⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1901 u97 97) u103 103),Z3644,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1081 18),(R (R (R u109 Z2326 109) u110 110) u125 125),Z3943,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1369 92),(R (R Z2779 u38 38) u56 56),Z4057⟩,⟨Z565,Z1542,(R u92 Z3112 92),Z565⟩,⟨Z936,(R u109 Z2091 109),Z3793,Z936⟩,⟨(R Z1177 u95 95),(R Z2539 u97 97),(R Z3964 u79 79),(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u92 Z1436 92),Z2889,Z4077⟩,⟨Z650,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z650⟩,⟨Z970,(R Z2166 u110 110),(R Z3900 u8 8),Z970⟩,⟨Z1226,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3984,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1273,Z2682,Z4016⟩,⟨(R u65 Z450 65),Z1490,Z2965,Z4144⟩,⟨Z815,(R u98 Z1827 98),Z3524,Z815⟩,⟨Z1043,Z2269,Z3929,Z1043⟩⟩,⟨⟨Z194,(R u82 Z1322 82),Z2736,Z4039⟩,⟨Z531,Z1512,Z3004,Z4160⟩,⟨(R u82 Z901 82),(R (R Z1955 u104 104) u110 110),Z3703,(R u82 Z901 82)⟩,⟨(R u18 Z1094 18),(R u48 (R u46 Z2342 46) 48),Z3947,(R u18 Z1094 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1393 u95 95) u123 123),Z2793,(R Z4061 u56 56)⟩,⟨Z606,Z1606,(R u46 Z3194 46),Z606⟩,⟨Z941,(R u109 Z2102 109),Z3810,Z941⟩,⟨(R Z1181 u95 95),(R u34 (R u18 Z2561 18) 34),(R Z3970 u79 79),(R Z1181 u95 95)⟩⟩,⟨⟨(R Z404 u104 104),(R u92 Z1440 92),(R (R Z2909 u104 104) u128 128),Z4093⟩,⟨(R u109 Z654 109),(R u98 Z1739 98),Z3321,(R u109 Z654 109)⟩,⟨(R u18 Z983 18),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R Z3904 u8 8),(R u18 Z983 18)⟩,⟨Z1235,Z2633,Z3988,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,(R Z2644 u123 123),Z4005⟩,⟨(R u1 Z420 1),Z1452,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4116⟩,⟨Z703,(R u39 Z1763 39),Z3328,Z703⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2214,(R (R Z3914 u8 8) u56 56),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z126 65),Z1283,Z2697,Z4026⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),Z2972,Z4149⟩,⟨Z830,(R Z1850 u104 104),Z3602,Z830⟩,⟨Z1064,(R Z2275 u112 112),(R Z3936 u56 56),Z1064⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1332 82),(R Z2747 u125 125),(R Z4046 u56 56)⟩,⟨Z548,Z1527,Z3017,Z4165⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3747,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩,⟨Z1141,Z2499,(R Z3957 u56 56),Z1141⟩⟩,⟨⟨(R u39 Z316 39),(R u92 Z1426 92),(R u127 Z2837 127),Z4068⟩,⟨Z620,(R u92 Z1649 92),(R (R (R Z3224 u110 110) u125 125) u128 128),Z620⟩,⟨Z953,Z2117,Z3849,Z953⟩,⟨(R (R Z1208 u8 8) u56 56),Z2594,(R (R Z3977 u56 56) u79 79),(R (R Z1208 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1256,Z2656,(R Z4009 u56 56)⟩,⟨(R u1 Z426 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2946,(R Z4120 u56 56)⟩,⟨(R Z722 u110 110),Z1780,Z3493,(R Z722 u110 110)⟩,⟨Z1023,(R Z2222 u123 123),(R Z3919 u79 79),Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1288,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4030 u56 56)⟩,⟨Z518,Z1503,Z2992,Z4153⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1886 109),Z3637,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1072 u86 86),(R u109 Z2320 109),(R Z3940 u79 79),(R Z1072 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2753,Z4050⟩,⟨(R Z560 u79 79),Z1533,(R (R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64) u188 188),(R Z560 u79 79)⟩,⟨Z926,Z2080,Z3771,Z926⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2525,(R Z3961 u79 79),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 Z320 39),(R u92 Z1430 92),(R u127 Z2850 127),Z4074⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R (R Z3228 u110 110) u125 125),Z630⟩,⟨Z964,(R u98 Z2145 98),(R Z3896 u8 8),Z964⟩,⟨Z1216,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3981,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1265,Z2679,Z4013⟩,⟨(R u65 Z446 65),Z1478,(R (R Z2960 u123 123) u125 125),Z4141⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R Z1793 u97 97) u103 103),Z3505,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1037,Z2258,Z3924,Z1037⟩⟩,⟨⟨Z185,(R u18 Z1306 18),Z2729,Z4034⟩,⟨Z525,Z1508,Z2998,Z4157⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),Z3665,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1083 18),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3944,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1370 92),Z2781,Z4058⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1545,(R u92 Z3113 92),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z937,Z2093,Z3794,Z937⟩,⟨Z1178,(R u34 (R u18 Z2551 18) 34),(R Z3965 u79 79),Z1178⟩⟩,⟨⟨(R Z401 u104 104),(R u92 Z1437 92),Z2898,Z4078⟩,⟨(R u109 Z651 109),(R u98 Z1735 98),Z3317,(R u109 Z651 109)⟩,⟨(R u18 Z971 18),Z2170,(R Z3901 u8 8),(R u18 Z971 18)⟩,⟨Z1227,Z2623,Z3985,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1274,Z2690,Z4017⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2966,(R Z4145 u56 56)⟩,⟨Z817,(R u98 Z1828 98),Z3545,Z817⟩,⟨Z1044,(R Z2270 u112 112),Z3932,Z1044⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),Z2738,Z4042⟩,⟨Z541,Z1513,Z3010,Z4161⟩,⟨(R u82 Z903 82),(R u40 (R u39 Z1959 39) 40),Z3704,(R u82 Z903 82)⟩,⟨Z1129,(R u48 (R u46 Z2345 46) 48),Z3950,Z1129⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u92 Z1421 92),(R Z2802 u86 86),Z4062⟩,⟨(R u92 Z607 92),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z3195,(R u92 Z607 92)⟩,⟨Z948,(R u109 Z2103 109),Z3813,Z948⟩,⟨Z1182,(R u98 (R u82 Z2577 82) 98),(R Z3973 u79 79),Z1182⟩⟩,⟨⟨(R Z405 u104 104),(R u92 Z1442 92),(R (R Z2910 u104 104) u128 128),(R Z4095 u56 56)⟩,⟨(R u109 Z663 109),(R u98 Z1740 98),Z3323,(R u109 Z663 109)⟩,⟨(R u82 Z997 82),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3907 u8 8),(R u82 Z997 82)⟩,⟨Z1236,Z2636,Z3991,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
