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
private def s2568941 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225610002451) (lf 50033349713947) (lf 3408183)) (node (lf 14161207443) (lf 32439015923739) (lf 66528037642313) (lf 3342697)) (node (lf 981886983818403978) (lf 1646665) (lf 1085498367919587536) (lf 100066027552796)) (node (lf 58827831894059) (lf 120410953375891) (lf 139104597409980) (lf 138553095848026))) (node (node (lf 13355901063) (lf 7852204085) (lf 1024085) (lf 3375425)) (node (lf 5838659603) (lf 68723839311931) (lf 1630362445917274154) (lf 3277173)) (node (lf 2214830097) (lf 1663051) (lf 134156727894194) (lf 102266795671606)) (node (lf 1548459) (lf 14564368533) (lf 8657969217) (lf 1548459))) (node (node (lf 11476885643) (lf 101167352135830) (lf 194621209395299) (lf 3162443)) (node (lf 101715631349911) (lf 139101174472861) (lf 1639371844329750604) (lf 3441023)) (node (lf 106113677893777) (lf 14027432139) (lf 136905641320661) (lf 133053390143546)) (node (lf 131403384971431) (lf 122609976631495) (lf 3162383) (lf 131403384971431))) (node (node (lf 5436219409) (lf 66524816023577) (lf 128108608413863) (lf 3342685)) (node (lf 3959644179) (lf 630857) (lf 16040943847) (lf 133050571571216)) (node (lf 10847144912192706764806) (lf 131955422724240) (lf 136905641238745) (lf 1966192)) (node (lf 11879702673) (lf 5973385241) (lf 3326245) (lf 11879702673)))) (node (node (node (lf 9799024774) (lf 11289920815357093109778) (lf 122610245001371) (lf 3522871)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 136905372803303) (lf 3539307)) (node (lf 720662262378037388) (lf 5973352521) (lf 1085498367650955440) (lf 117658213859356)) (node (lf 1342130966160039946) (lf 1089988771796639890) (lf 139104597409980) (lf 136354877866086))) (node (node (lf 110511187435657) (lf 31339772796951) (lf 1024029) (lf 3506497)) (node (lf 5838921751) (lf 68723839311925) (lf 130307900137643) (lf 3375481)) (node (lf 270361) (lf 129207314784459) (lf 2007157) (lf 119858981978166)) (node (lf 1450125) (lf 48934106587159) (lf 3195139) (lf 1450125))) (node (node (lf 86321394720907) (lf 1515577) (lf 16242262243) (lf 3342667)) (node (lf 101715094446217) (lf 35738222010401) (lf 132507057873101) (lf 83572547584016)) (node (lf 105563922071696) (lf 1062963875027697804) (lf 136355885498580) (lf 117660629778496)) (node (lf 130853696299178) (lf 999917878962176198) (lf 3244315) (lf 130853696299178))) (node (node (lf 936845490254913676) (lf 106115288719513) (lf 131407143297191) (lf 3473761)) (node (lf 6107389979) (lf 1745101) (lf 1974385) (lf 100065759117336)) (node (lf 127005875298439) (lf 63227623530515) (lf 136905574121688) (lf 119861129461846)) (node (lf 132503030849681) (lf 136903762043093) (lf 3162411) (lf 132503030849681)))) (node (node (node (lf 581639) (lf 133603213598867) (lf 122060489179290) (lf 3359035)) (node (lf 116558702747794) (lf 102816351084699) (lf 131957033582792) (lf 3285391)) (node (lf 846764701413179532) (lf 14564270279) (lf 1666395641519816786) (lf 131951865233436)) (node (lf 15772016811) (lf 7852433491) (lf 8658067577) (lf 136355146301546))) (node (node (lf 221195) (lf 1396146674501828630) (lf 729169) (lf 3195205)) (node (lf 118207768879251) (lf 12953559227) (lf 1071986469458493610) (lf 3219847)) (node (lf 35736342732825) (lf 128656552321162) (lf 68727329415253) (lf 136351656640566)) (node (lf 1941645) (lf 1540279456911474710) (lf 3293443) (lf 1941645))) (node (node (lf 10537279629) (lf 35737953558553) (lf 56631493189671) (lf 3293523)) (node (lf 7969822190145161576596) (lf 11806492703664302850080) (lf 15906726093) (lf 102264245534736)) (node (lf 30239724216359) (lf 7583965257) (lf 66528306077785) (lf 131954281152576)) (node (lf 35737416622121) (lf 999917328870719638) (lf 3440927) (lf 35737416622121))) (node (node (lf 5570224147) (lf 105565532897432) (lf 1071984270166769830) (lf 3162467)) (node (lf 102814874558603) (lf 56629748359175) (lf 13577380161132188991568) (lf 117657945423896)) (node (lf 3288670247) (lf 12470404365078758055954) (lf 136904768684216) (lf 133055269191766)) (node (lf 132504104607889) (lf 136903762043033) (lf 3359023) (lf 132504104607889)))) (node (node (node (lf 10134560903) (lf 3825639475) (lf 745549) (lf 3178813)) (node (lf 3691192343) (lf 102816283967642) (lf 59930565173323) (lf 3506545)) (node (lf 221207) (lf 15638077641) (lf 134706483716307) (lf 105564793733166)) (node (lf 129205167055019) (lf 14564368595) (lf 8658034801) (lf 138554572243056))) (node (node (lf 5033385995) (lf 101717107957911) (lf 1859683) (lf 3162439)) (node (lf 118209782145159) (lf 16980091067) (lf 68727060930667) (lf 3539325)) (node (lf 2214797329) (lf 7315497035) (lf 13724918087124272185396) (lf 119859250413626)) (node (lf 3288719403) (lf 119311441748119) (lf 3482023) (lf 3288719403))) (node (node (lf 385041) (lf 35737953542169) (lf 1612345298024710182) (lf 3490135)) (node (lf 1946378259) (lf 106115490054320) (lf 16980484301) (lf 119856431841296)) (node (lf 56628540203047) (lf 132505178579089) (lf 13872528070710125199416) (lf 1753174)) (node (lf 35737416572945) (lf 8120901719) (lf 3195173) (lf 35737416572945))) (node (node (lf 12013707411) (lf 1531963) (lf 62129454243913) (lf 3457383)) (node (lf 120409073868939) (lf 127008023060679) (lf 132507192074449) (lf 131951596797976)) (node (lf 7046832169) (lf 133605092925651) (lf 8389500989) (lf 128657491050586)) (node (lf 63225878454323) (lf 1117012018828214424) (lf 3277107) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 63225878437907) (lf 1558295504352788506) (lf 3424567)) (node (lf 12013756563) (lf 1414163272303001642) (lf 66528037642281) (lf 3359083)) (node (lf 981886983751221386) (lf 5436416071) (lf 1085498367919587504) (lf 102265050841116)) (node (lf 58827026554891) (lf 133605092909203) (lf 16980541628) (lf 128658296356966))) (node (node (lf 13356032135) (lf 7852236853) (lf 696349) (lf 3408193)) (node (lf 47832446984211) (lf 33539064504349) (lf 1630361895557480490) (lf 3309941)) (node (lf 4362346525) (lf 58829979607051) (lf 134156727763122) (lf 105565330604086)) (node (lf 1400973) (lf 16443416725) (lf 1056833) (lf 1400973))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 133606435250403) (lf 3195211)) (node (lf 101715094462601) (lf 16980091037) (lf 1639378441399517260) (lf 3473791)) (node (lf 106113677861009) (lf 15906480331) (lf 139104664576213) (lf 136351925076026)) (node (lf 96768768688294) (lf 122609976631447) (lf 3244303) (lf 96768768688294))) (node (node (lf 792721505079361672) (lf 94298575369917379513745432) (lf 131407143526599) (lf 3318163)) (node (lf 6107127827) (lf 178126521466952) (lf 16040943791) (lf 136349106503696)) (node (lf 100617059360903) (lf 1728595) (lf 136905641238713) (lf 1982578)) (node (lf 16174686383) (lf 8120901705) (lf 3162407) (lf 16174686383)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 120410684874907) (lf 3178809)) (node (lf 86321931657363) (lf 103916399648939) (lf 132506789404873) (lf 3178861)) (node (lf 846764701413228692) (lf 7047094345) (lf 1085497268139327664) (lf 119857237147676)) (node (lf 1342130966965346314) (lf 1089990970819895442) (lf 3129472) (lf 138553901154406))) (node (node (lf 109960827576454) (lf 31339772698647) (lf 12839492371139302883356) (lf 3522881)) (node (lf 47832446984199) (lf 68723839311901) (lf 131407411962027) (lf 3424633)) (node (lf 4362346513) (lf 120410282221707) (lf 68727597867123) (lf 126456051843126)) (node (lf 1941681) (lf 48934106488855) (lf 3227907) (lf 1941681))) (node (node (lf 9731940491) (lf 35737953558581) (lf 1892455) (lf 3211601)) (node (lf 119309428072601) (lf 11806492703664571351088) (lf 16175177963) (lf 85771570872336)) (node (lf 434217) (lf 1712209) (lf 138554908754132) (lf 119859653066816)) (node (lf 130853696299174) (lf 999917878962176150) (lf 3326235) (lf 130853696299174))) (node (node (lf 936845490254913672) (lf 136902151184567) (lf 1071984270166999238) (lf 3490145)) (node (lf 85232590957988797898440714) (lf 14228750536) (lf 62129722695729) (lf 102264782405656)) (node (lf 100067236438150) (lf 63228026216531) (lf 136905574121656) (lf 126458199326806)) (node (lf 12953460881) (lf 119311441764505) (lf 3244331) (lf 12953460881)))) (node (node (node (lf 2617434119) (lf 102266796662930) (lf 120410617757850) (lf 3391803)) (node (lf 1237015) (lf 103366643826858) (lf 136355080093896) (lf 3375473)) (node (lf 2214813719) (lf 15638012103) (lf 1666395641519816754) (lf 133051376877596)) (node (lf 12550758539) (lf 729173) (lf 8658067569) (lf 138554169589866))) (node (node (lf 352267) (lf 1396146674501730326) (lf 729121) (lf 3227973)) (node (lf 100615582834823) (lf 106115557187741) (lf 1062978719843958954) (lf 3375485)) (node (lf 2214830105) (lf 128657491845258) (lf 68727329415221) (lf 138550679928886)) (node (lf 1062952877965000844) (lf 1540279456911376406) (lf 3326211) (lf 1062952877965000844))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 1612345848116297798) (lf 3342675)) (node (lf 7969822190145161576584) (lf 106115557171377) (lf 139104396091597) (lf 105562780467216)) (node (lf 56628003282983) (lf 5436416017) (lf 66528305946681) (lf 133053792796736)) (node (lf 62125695688745) (lf 1777753) (lf 3490079) (lf 62125695688745))) (node (node (lf 3422773267) (lf 136352328261814) (lf 1071983720075411622) (lf 3309923)) (node (lf 120407060603019) (lf 56630687883271) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 3825541159) (lf 12470512451469814947858) (lf 2072701) (lf 136353804124246)) (node (lf 1466419) (lf 136903762026649) (lf 3457327) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 4094074931) (lf 1024091) (lf 3277117)) (node (lf 5838675991) (lf 1548349) (lf 59930565173291) (lf 3391859)) (node (lf 157232310468630) (lf 15638143177) (lf 134706483716275) (lf 1425454)) (node (lf 129204361715851) (lf 16443416787) (lf 1056889) (lf 136355683172466))) (node (node (lf 10403029131) (lf 101717107859607) (lf 63229100089443) (lf 3211591)) (node (lf 819738705199775878) (lf 139100906021021) (lf 62129722712141) (lf 3359103)) (node (lf 4362346521) (lf 663629) (lf 13724936101522781667380) (lf 126456320278586)) (node (lf 3288719399) (lf 122610110881991) (lf 3514795) (lf 3288719399))) (node (node (lf 385035) (lf 66524816023605) (lf 128108608643271) (lf 3539287)) (node (lf 3959660571) (lf 106115490054304) (lf 16175194347) (lf 126453501706256)) (node (lf 56628003266567) (lf 132505178546321) (lf 13872528070710125068344) (lf 1785946)) (node (lf 62126769446953) (lf 5973401625) (lf 3227941) (lf 62126769446953))) (node (node (lf 14161191059) (lf 33539064487979) (lf 62129454243881) (lf 3178857)) (node (lf 837755303000948874) (lf 127008023044231) (lf 132507192074417) (lf 133051108442136)) (node (lf 7046897705) (lf 118211795902611) (lf 14020102025498824900668) (lf 131956025983066)) (node (lf 63225475784723) (lf 1794139) (lf 3309875) (lf 63225475784723))))) (node (node (node (node (lf 1204359) (lf 11289668611578937106450) (lf 122610245066955) (lf 3473719)) (node (lf 14161240211) (lf 1414163272303001626) (lf 13282196222757367775272) (lf 3391851)) (node (lf 1286173) (lf 5973286983) (lf 8892402629997261095088) (lf 105563585773596)) (node (lf 58827831861259) (lf 133605361344659) (lf 16980476092) (lf 131956831289446))) (node (node (lf 891803995751907463) (lf 1499191) (lf 1024077) (lf 3440961)) (node (lf 3691175943) (lf 68723570860085) (lf 131407546245323) (lf 3342709)) (node (lf 270365) (lf 1486237360156401674) (lf 1099011914909499570) (lf 1490998)) (node (lf 1941675) (lf 1098997070630109332) (lf 3162371) (lf 1941675))) (node (node (lf 13624500363) (lf 101167352037526) (lf 15705358563) (lf 3244363)) (node (lf 101715631349909) (lf 1581121) (lf 1639378441600868428) (lf 3506559)) (node (lf 88521156264080) (lf 13758980237) (lf 139104933028053) (lf 138550948364346)) (node (lf 1071953480082866342) (lf 118211661586583) (lf 3162391) (lf 1071953480082866342))) (node (node (lf 936836693155217544) (lf 94300641405253634983526424) (lf 131407143526567) (lf 3375457)) (node (lf 3959644171) (lf 1679561) (lf 16040911023) (lf 138548129792016)) (node (lf 127005875364007) (lf 50033618231379) (lf 136905641107641) (lf 2031736)) (node (lf 106114751783057) (lf 5973286937) (lf 3211559) (lf 106114751783057)))) (node (node (node (lf 188423) (lf 133603213631667) (lf 122060489244874) (lf 3211577)) (node (lf 117108525703317) (lf 103916399648923) (lf 136904835915977) (lf 3244397)) (node (lf 846764701413228684) (lf 7047159881) (lf 1990771) (lf 126454307012636)) (node (lf 12550791339) (lf 5973385299) (lf 1958111) (lf 131957099724906))) (node (node (lf 109961364447366) (lf 30239992635415) (lf 14967070935) (lf 3547567)) (node (lf 84023517546404981246148614) (lf 11658900734477227950108) (lf 1071986469458690250) (lf 3449251)) (node (lf 270353) (lf 129207314768011) (lf 66528306159701) (lf 128655075131446)) (node (lf 1548429) (lf 47834326425623) (lf 3260675) (lf 1548429))) (node (node (lf 10537246859) (lf 66524279136309) (lf 57731273482311) (lf 3162451)) (node (lf 6789122479188201341064) (lf 11806492703664571351072) (lf 139104127639757) (lf 95667175669776)) (node (lf 19596214312) (lf 7583965261) (lf 138555110105300) (lf 126456722931776)) (node (lf 130853629149350) (lf 972895731106496662) (lf 3359007) (lf 130853629149350))) (node (node (lf 1204243) (lf 136901614297241) (lf 1071984270166999206) (lf 3514795)) (node (lf 102814874558611) (lf 1630279) (lf 62129722499121) (lf 105563317338136)) (node (lf 126455515504774) (lf 50033618214931) (lf 136905573990584) (lf 128657222615126)) (node (lf 16174817457) (lf 136903762043081) (lf 3309867) (lf 16174817457)))) (node (node (node (lf 4764917767) (lf 133053122240658) (lf 999919527894007962) (lf 3506491)) (node (lf 1677910035) (lf 103366643826842) (lf 136355549880520) (lf 3457393)) (node (lf 270363) (lf 13490512009) (lf 1666395641519685682) (lf 136349911810076)) (node (lf 15772115115) (lf 7852466261) (lf 1056893) (lf 133057014022256))) (node (node (lf 614411) (lf 1396146124410372118) (lf 663585) (lf 3293509)) (node (lf 118209782161559) (lf 139101174472891) (lf 1071985919098699946) (lf 3391869)) (node (lf 4362346525) (lf 1679437) (lf 68727597867093) (lf 105565599039546)) (node (lf 1433647) (lf 1540278906820018198) (lf 3350935) (lf 1433647))) (node (node (lf 139275) (lf 66524279136297) (lf 1612345848116297766) (lf 3359063)) (node (lf 7969822190145161560200) (lf 106115288670369) (lf 16980517101) (lf 1179664)) (node (lf 56628540153895) (lf 7583965201) (lf 66527500640313) (lf 136352327729216)) (node (lf 35737416622097) (lf 5973401685) (lf 3522847) (lf 35737416622097))) (node (node (lf 5570256915) (lf 136351858475160) (lf 1908841) (lf 3342691)) (node (lf 120409073885339) (lf 1468220762355195910) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 7046766631) (lf 12470512453668838203410) (lf 8389566573) (lf 138552827412566)) (node (lf 32439284441139) (lf 136903761928345) (lf 3522863) (lf 32439284441139)))) (node (node (node (lf 13355786375) (lf 7852171315) (lf 745501) (lf 3309885)) (node (lf 47832447000599) (lf 35738222026805) (lf 1630362445917470794) (lf 3424627)) (node (lf 1318945) (lf 14564270217) (lf 134706483585203) (lf 119858445107246)) (node (lf 129205167022219) (lf 14295916693) (lf 8658034753) (lf 138554706460786))) (node (node (lf 11476770955) (lf 100617327796375) (lf 194620672491619) (lf 3293511)) (node (lf 963853893275631750) (lf 12953559197) (lf 68726792478797) (lf 3383707)) (node (lf 88521223381137) (lf 7315529805) (lf 13724936103172250435636) (lf 128655343566906)) (node (lf 3154468903) (lf 122610110881943) (lf 3547567) (lf 3154468903))) (node (node (lf 385031) (lf 35737953443865) (lf 128108608643239) (lf 3490139)) (node (lf 6107144219) (lf 106115489988768) (lf 16175194343) (lf 128652524994576)) (node (lf 56628540137479) (lf 131955422757064) (lf 13872528070709319761976) (lf 1884262)) (node (lf 62126769446929) (lf 66526426882073) (lf 3260709) (lf 62126769446929))) (node (node (lf 10403111059) (lf 33539064487963) (lf 66527500755017) (lf 3211625)) (node (lf 981870491076804746) (lf 117661167575174) (lf 132507057856721) (lf 136349643374616)) (node (lf 1400875) (lf 133605361361107) (lf 139104664527037) (lf 133055537627226)) (node (lf 32439284424723) (lf 6107586587) (lf 3326259) (lf 32439284424723))))) (node (node (node (node (lf 1204363) (lf 11289920813158069854226) (lf 122610245066907) (lf 3506487)) (node (lf 14161436819) (lf 1414163272302936090) (lf 13282196226605859799080) (lf 3457387)) (node (lf 4093878299) (lf 7047028807) (lf 1085498367919390896) (lf 1277980)) (node (lf 1342104577880973322) (lf 981902380739747986) (lf 139104597409980) (lf 133056342933606))) (node (node (lf 84122371432583) (lf 31339772796967) (lf 630813) (lf 3473729)) (node (lf 5838659591) (lf 68723570860061) (lf 130307900334283) (lf 3252619)) (node (lf 4362346521) (lf 1486246156249423882) (lf 133605831098546) (lf 117659958689846)) (node (lf 1548465) (lf 1761367) (lf 3187075) (lf 1548465))) (node (node (lf 909820593553113227) (lf 100617260679318) (lf 16242229475) (lf 3293515)) (node (lf 119307817394325) (lf 35738222010417) (lf 139104396091627) (lf 3539327)) (node (lf 105563922071704) (lf 15906513101) (lf 138555110105330) (lf 1572928)) (node (lf 1071953480082866342) (lf 122609976533143) (lf 3211543) (lf 1071953480082866342))) (node (node (lf 936845489248239752) (lf 94300641436780481642561560) (lf 127008828350631) (lf 3440993)) (node (lf 6107127819) (lf 1745097) (lf 1080995317913796782) (lf 85772107743256)) (node (lf 127005338427527) (lf 63227757764691) (lf 136904835801273) (lf 2064508)) (node (lf 132504104607919) (lf 8120901657) (lf 3309863) (lf 132504104607919)))) (node (node (node (lf 319495) (lf 133602945163411) (lf 122060489244826) (lf 3309881)) (node (lf 116558434312338) (lf 103916399583387) (lf 136905372803273) (lf 3342701)) (node (lf 846763051944411276) (lf 14027399367) (lf 63228563054643) (lf 128653330300956)) (node (lf 11745452171) (lf 696403) (lf 1949918) (lf 133056611369066))) (node (node (lf 1138699) (lf 1396146674501828646) (lf 14967062742) (lf 3178821)) (node (lf 100615582834835) (lf 11658900736126696718364) (lf 1071986469458690218) (lf 3187075)) (node (lf 532513) (lf 119860459298954) (lf 66528306159669) (lf 131953610063926)) (node (lf 1941693) (lf 1540279456911474758) (lf 3285391) (lf 1941693))) (node (node (lf 13758472331) (lf 35737953558569) (lf 57731273482279) (lf 3277139)) (node (lf 7969714099905612644488) (lf 11806492703664571285536) (lf 16980484331) (lf 100065222246416)) (node (lf 1368103) (lf 5436448785) (lf 2039929) (lf 128655746220096)) (node (lf 1450033) (lf 999917878962077846) (lf 3408159) (lf 1450033))) (node (node (lf 3422740499) (lf 136902151184537) (lf 1044962122311188646) (lf 3539297)) (node (lf 120407060603027) (lf 56630687899719) (lf 62129454063665) (lf 1245208)) (node (lf 126456052375686) (lf 63227757748243) (lf 1121530463204868280) (lf 131955757547606)) (node (lf 16174686353) (lf 119311441666201) (lf 3326251) (lf 16174686353)))) (node (node (node (lf 4765048839) (lf 133053390676114) (lf 745557) (lf 3522875)) (node (lf 1677910023) (lf 103366643761306) (lf 1925227) (lf 3482023)) (node (lf 270359) (lf 14564335817) (lf 1666395090623021106) (lf 138548935098396)) (node (lf 102816082649227) (lf 958549) (lf 8658067521) (lf 136355548954736))) (node (node (lf 2885902347) (lf 101717107957927) (lf 1585337443484827680) (lf 3342661)) (node (lf 118209782145171) (lf 12685107357) (lf 1941613) (lf 3416479)) (node (lf 35736342700049) (lf 630859) (lf 68727597867061) (lf 1523770)) (node (lf 26941189349415) (lf 122610110882003) (lf 3449251) (lf 26941189349415))) (node (node (lf 139271) (lf 66524279136281) (lf 1612345848116068390) (lf 3424599)) (node (lf 1269787) (lf 869298094524989600) (lf 16175177933) (lf 117657408552976)) (node (lf 30239724199943) (lf 12396716465226405969936) (lf 13872528070710125199448) (lf 138551351017536)) (node (lf 62126769446959) (lf 5973401673) (lf 3178789) (lf 62126769446959))) (node (node (lf 5570453523) (lf 136352328261784) (lf 66528037642343) (lf 3424615)) (node (lf 120409073868947) (lf 1468229558448218118) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 3825606697) (lf 120410953392339) (lf 8389566525) (lf 126458467762266)) (node (lf 63225610018867) (lf 977398781112287384) (lf 3162419) (lf 63225610018867)))) (node (node (node (lf 11208417415) (lf 4094107701) (lf 8389353501) (lf 3350935)) (node (lf 3691175955) (lf 35738222026781) (lf 1630362445917470762) (lf 3178869)) (node (lf 2214830105) (lf 15638012041) (lf 134156727894226) (lf 136351119769646)) (node (lf 1450155) (lf 16443449557) (lf 1056881) (lf 138555109113976))) (node (node (lf 13624254603) (lf 101167352135846) (lf 194621209362531) (lf 3342663)) (node (lf 1253401) (lf 16980123837) (lf 68727060930637) (lf 3408255)) (node (lf 106113677893785) (lf 893005) (lf 139104933028083) (lf 131953878499386)) (node (lf 1360113478899417126) (lf 119311441649815) (lf 3383707) (lf 1360113478899417126))) (node (node (lf 1215997189231296518) (lf 66524816023593) (lf 131407277777063) (lf 3244381)) (node (lf 50031738724379) (lf 106115221553312) (lf 16175194287) (lf 131951059927056)) (node (lf 10847144907794660253702) (lf 114912656949392) (lf 113643749955257345633878072) (lf 1917034)) (node (lf 12953460911) (lf 8120901717) (lf 3309861) (lf 12953460911))) (node (node (lf 12013723795) (lf 33539064422427) (lf 66527500754985) (lf 3309929)) (node (lf 981886983818403986) (lf 126457260597382) (lf 132506789224625) (lf 138548666662936)) (node (lf 32438747488267) (lf 133605361377491) (lf 16980541676) (lf 136354072559706)) (node (lf 63225878470707) (lf 6107521051) (lf 3359031) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17323d0c37f0791 0x1e8e31085cd8d7a 0x11dc3d2c3e70de9 0x1ea635e86208f4f) (w 0x1eae3cb83e70df1 0x4bc3d6c0e90235 0x18aa3d7c77f0e86 0x1e943c4462b8b7a)) (q (w 0x1ec635686aa8f4b 0xc5c1fc47b38c4a 0x1ede221846a8f6b 0x17c21f7c3ef05d5) (w 0x1ab433345f18d7a 0x4bc21b46678d56 0x1ee623b85568d57 0x1eee3bb80e90e75))) (q (q (w 0x162a3dec5cd0cc9 0x1aea2dfc5bf0d76 0x162c33287bf8d7a 0x1af430847c1886e) (w 0x1e141aa86da8c23 0x18d433185de8f87 0x19e23e2c2e3029a 0x1f1e22c86798b72)) (q (w 0x162c3dfc7bf0d51 0x9023e5c7b90f93 0x1af434947cd8492 0x1f3e2c584f70d76) (w 0x17523e8c34905d5 0x1a9c34647d38b7a 0x53426185db0fab 0x130c3ea86328faf)))) (q (q (q (w 0x6640e647d585c6 0x1f6e0ac81be8fb3 0x1f7606b817d052d 0x1f7e05981630489) (w 0x1c423f0c1d705a1 0x162a3f1c77b083a 0x16f436347e58d8a 0x17562ea87e78b16)) (q (w 0x9023f4c29f0e21 0x4e421b47eb8126 0x155427b47ed86aa 0x1a4c16884370fdf) (w 0x223f8c6210cca 0x1abc2fb47f38422 0x17de0a682070bae 0x15ea3fac253045d))) (q (q (w 0x1fde2c88537054a 0x1fe60e9848309e5 0x1fee01182f902d9 0x7223fec30f05fd) (w 0x20060c887ff83c6 0x200e2c78469079d 0x20160d081a50b01 0x1402403c6110c41)) (q (w 0x5942364809898e 0x20361f885709017 0x19aa407c2bb0529 0x16dc30148118cda) (w 0x3bc07980088b6f 0x184e35b86128c07 0x204e07680f10011 0x205616d81a705bd))))) (q (q (q (q (w 0x1822360c6c10b15 0x6ac16e47e78fce 0x206615f88178b0a 0x7121f7c3eb07dd) (w 0x16e42f9481b82ca 0x40400380fe8be7 0x40635e85fe81ff 0x18822ffc7b30ab5)) (q (w 0x7cc142481d8202 0x20862dd8606903f 0x195232bc6ad0cad 0x16dc2e846558d7a) (w 0x17d62de85f49047 0xb72412c18f0391 0x91a413c2bf03be 0xf64398482982ca))) (q (q (w 0x195433247278e4e 0x20b635b86b49057 0x15b22ddc5bb0ba5 0x1ac42ec45d387e2) (w 0x902417c14d0c1a 0xac4390483184da 0x8242d785f89067 0x18bc17145af8bba)) (q (w 0x5342da85e0906b 0x17860cb81cc8b6b 0x63414982370399 0x20e629f856c906f) (w 0xac416c819f0525 0x20f615a82949077 0x20fe14a80410525 0x1482420c3810795)))) (q (q (q (w 0x110c25748438a7e 0x211e0b281ca908b 0x166c3aa484983ce 0x166c398484b8b46) (w 0xafc0f682dc909b 0x21460b281cc909f 0x214e3c3836b0eed 0x2156150829f0e2d)) (q (w 0x162c16787a90d75 0x1ea623b84568d77 0x1e222f0c58d0bc1 0xdec1e548578b36) (w 0xc64249437b87d6 0x1c3242cc5070a06 0x1b1242dc73b01b6 0x166c3cb46c58cda))) (q (q (w 0x82c120485d8b3e 0xc6c284485f815e 0x16e434a4861862e 0x6840d784b090c7) (w 0x1a0e35e868290cb 0x1af61538181050d 0x72a433c1d505a1 0x1ab434e4869839e)) (q (w 0x21ae07a81448d3b 0x1dda01ec03d00c5 0x722436c72902b2 0x1abc2d2486f831a) (w 0x53400085d710e3 0x156a0c1c18310e7 0xf9c2ad48758a5a 0x1a6e35b869a90ef)))))) (q (q (q (q (q (w 0x21e63c882530e9d 0x16962d385a50001 0x1bf22d3c52b0a29 0xa1a43dc25104a6) (w 0x60438f487d900e 0x16f430b471f8e86 0x185e12b88768b7b 0x21de02080430969)) (q (w 0x189a43fc4c7095d 0x14a42bf45b98b72 0x220e0be81cc9103 0xb442dcc5b90d29) (w 0x221e14d8582910b 0x131c2bf48898a52 0x22361cf85489117 0x223e28884b71101))) (q (q (w 0x1a1a448c5290b05 0x6ac0e446878d2e 0x22560d381c89127 0x22662c288978342) (w 0xa1244dc5490afd 0x1adc342489d83fe 0xe2244fc6010d0b 0x10ec25148a18736)) (q (w 0x229625b85849147 0x8ba453c5bd0505 0x1abc32648a982b2 0x1902455c62f0c9b) (w 0x14ac3b346418d5e 0x22be15a8582915b 0xa62458c1cf09e9 0x95c3aa48b382fa)))) (q (q (q (w 0x22de25c84f4916b 0x1c1233bc6ad0ced 0x8c1e846ad854e 0x1040e448b9803e) (w 0x124e24985009177 0x22f61cf831d05d5 0x15a245fc1f3048d 0xf742ad48c18a96)) (q (w 0x1d3421d874e87bb 0x2316447849c9187 0x91a463c4910ad1 0x21c431748c982da) (w 0x1112317c2e30002 0x21ca438c4e509c6 0x91a465c1f503fa 0x11d42b548cd841a))) (q (q (w 0x233e11984550492 0xa5a468c20d0531 0xa6c2c248d38562 0x235e1cf857e91ab) (w 0x23662ca85a30ead 0x10da46dc31105f9 0x19b434c48dd86aa 0x237e1bf83ca8d33)) (q (w 0xf2a470c37d081d 0x532471c3d10622 0x138442245af8b5e 0x2dc05c8008908b) (w 0x239e04d811a91cb 0x156a474c20d0a4d 0x14ac3dfc58b0f7e 0x1034021833091d7))))) (q (q (q (q (w 0x6bc2bf48ed881e 0x23c628e854891df 0x17fe2ce85ff0599 0x23ce25182810a2d) (w 0x23d623a85290aad 0xb247bc4b90939 0xb6a18ac01d062a 0xd9431748f9827e)) (q (w 0x1b0c2c5436586da 0x142234bc69706db 0xb442ae81cf08ea 0x6ac28046c384c2) (w 0x63c00448fb8a12 0x140c26b82ea91fb 0x1ef421b486190c2 0x23fe06d811a8f7b))) (q (q (w 0xc9c2d9861f0c91 0x133425649018002 0x19ae34c866a9207 0x13c234cc20d0a41) (w 0x8c2482c47906a2 0x208432c49078fce 0x175408d48218462 0x242e41182309213)) (q (w 0x23423dec7bd0235 0x1afc2c5490d833a 0x15ec35a86b70d7f 0x162c36286588d6b) (w 0x17543d646b78766 0x243e0d284b48d8b 0xb8a488c2b311f1 0xb0447c46378c6e)))) (q (q (q (w 0x245605486b69227 0x1962061c0c300c5 0x16f436346598cda 0x24662c58289122f) (w 0xf2a304c62d0c11 0x8d2316c3c90042 0xbfc1e4491b8c12 0x84122491d8c5a)) (q (w 0x1a5c34a491f8046 0x5b234bc4f10d2b 0x248611f8241003e 0x163a491c0e91231) (w 0x2a408d492589b6 0x1f263e4855c924f 0x163a494c47708a5 0x23bc2c1492b89c2))) (q (q (w 0xb8a496c53f11df 0x8c17e46338c66 0x11aa497c46b08da 0x12242b44931892a) (w 0x24d629f857e9267 0xa2249bc3290819 0x9c032493981d2 0x24f624885709277)) (q (w 0x147a31ac63505c5 0x199c2ab493f8a9a 0x11640ba84868ccf 0x22ac171417588a6) (w 0x1976336865c9157 0x8c2336c9170b15 0x2341d249178152 0x25063368284874b))))))) (q (q (q (q (q (q (w 0x224a1c2b30529 0x53c22a494580fe 0x252612882d0928f 0x252e120801f047d) (w 0x1ee24a6c0790121 0x168c35547b98b32 0x20ce13488328d57 0x185a1bdc0b106f5)) (q (w 0x137c40046178b36 0x1fb62cf87ec9003 0x23723fcc5990ff1 0x16743f848dd8b3e) (w 0x16c62d880008fe3 0x22d9c5b30001 0x16ac00045a98b52 0x62d680008b57))) (q (q (w 0x5322d6c5d70299 0x176c0a645d78bb2 0x176e2ee814c8bb3 0xb8a0a6c5df0299) (w 0x1b1c2c542e38c62 0x177635786708b17 0x17022efc6af0c71 0x1abc2e245c18d5e)) (q (w 0x178e35785e28b8b 0x190a2f4c6af0bd1 0x1ac42d446318d62 0x175e35885d68b53) (w 0x16aa171c6b105c5 0x1a9c2ec45ab8d4e 0x18ce35386328bb3 0x176a000c6910001)))) (q (q (q (w 0x198c31e45db8d22 0x18f633186468c73 0x16c2321c6630ca1 0x198c31a45b18cc6) (w 0x172e30f85ca8c6b 0x17f22f7c61f0bdd 0x187c2d945fd8c3e 0x187e1cd88f08b67)) (q (w 0x13cc2bd82c70ab1 0x16fc431882d0d52 0x5b2323c36d0d7e 0xa7c16646518036) (w 0xe1c04385208cc7 0xc2618487c48ce3 0x1a4623e847f0f89 0x1a9e00280811191))) (q (q (w 0xa64357c1a10529 0x1882363c0850d63 0x1a5427a48f18b7e 0x25462d885fa929f) (w 0x149a4a9c4d30925 0x163a4aac5210736 0x1504499495789ba 0x256615e82dc9267)) (q (w 0x9124adc54d0a45 0x23c4168495d82d2 0xb443d9855c92bf 0x258e26c858492c3) (w 0x1f3247dc48911f5 0xad42c2496583e6 0x253e25c894e92cf 0x35c4b4c363081d))))) (q (q (q (q (w 0x23424b6c3b112d7 0xf42357c20d0d5e 0x92416d48d185f6 0x25c647882cc92df) (w 0x160a458c4b71161 0x2741d849738576 0x1fae0f987ea92eb 0x14424bbc29b12e1)) (q (w 0x18d433f49798a52 0x25f625f87c492f7 0x7b44bfc2b105b9 0x16cc31f82f69303) (w 0x260e2a288ee8c7f 0x249a4c2c5450afd 0xa8435d498781ae 0xb442dc84f69313))) (q (q (w 0x263613585709317 0xf42353c0870d4d 0xb0c2c2498f85da 0x264e0d385069323) (w 0x16121b9c8ab06e5 0xde41d248ab8582 0x1d42d943a58a86 0x265e2da868e932b)) (q (w 0xe2a4ccc13b0599 0x266e1e783c90102 0x11aa260c68d0981 0x267617c84dd0916) (w 0xb724cfc4390a25 0xbe423549a183e2 0xc4c18785009347 0x141c18c85028a03)))) (q (q (q (w 0x1ede27087b6934b 0x1aea4d3c4430959 0x88429d49a9839e 0xde428f49ab8aba) (w 0x26ac2ab49ad8a86 0x26be05a83ce9357 0xebc1d9807106e9 0x26ce1a183309363)) (q (w 0x10aa4dac14105b9 0xdc232fc6330cbe 0x26de289851100ee 0x132626483290959) (w 0xb7a4dcc42d0b1d 0x136c40449bb83e2 0x234605c88d09013 0x1f524dec99d05d5))) (q (q (w 0x1f5623b84f1067e 0x131c2c281a1095d 0xcdc24e49bf89b6 0x16d43404337867e) (w 0x270610f85b4893b 0x104a4e1c1a10b09 0x269a4e2c0f9065a 0x13844d3c443121e)) (q (w 0x11cc189846c938f 0x272e15a82969393 0xf224e6c2fb079d 0xc6c40449cf8a02) (w 0x131c4e789d1862e 0x3c414b49cf89b6 0x226045808893a7 0x275620880850711)))))) (q (q (q (q (q (w 0x103c29180d7103d 0x1b1e04386c6903f 0xa5a4ebc1950969 0x13c24ecc2b1032a) (w 0xbe44cd44bf897e 0xd8c28a49db85ce 0x10424efc1f313bb 0xcc420849e18642)) (q (w 0xe2400380850663 0x83411f49e391da 0x1efc44482cc93cb 0x12b648784ac9113) (w 0x243e2ec85eb0311 0xb624f3c2030a29 0x6b403449e984d6 0x27b6011816a93d7))) (q (q (w 0x23124f7c4d30afd 0x103c20883630642 0x11b44f6846a918b 0x27c610b824693db) (w 0xb4247dc4dd11f5 0x123c17549f38492 0xfb41f482ea93eb 0x268e24689a293ef)) (q (w 0x24ba4e6c0b91399 0xbaa497c46b0622 0xb7a4fcc3f507e6 0x123c46049fb84de) (w 0x275420648c185ce 0x27f6137857093ab 0x9124ffc2a10599 0x2d42b883cf08c2)))) (q (q (q (w 0x280e077840e9403 0x18da502c2a1059d 0x8ec0b54a078842 0x8ee1e7846f003e) (w 0x240a504c2f90ae2 0xae42c249038652 0x852506c4cf1417 0xa4c507c2970106)) (q (w 0x284e27084469423 0x2856360869d0a21 0x82c1234a178876 0x286e1b183cc9433) (w 0x264250ec0d71211 0xb0c4b14991899e 0x16261618588943f 0x288610681950525))) (q (q (w 0x163a511c3850a4d 0x26408d4a2589ce 0x28a61a1840c944f 0x27da4aec0b312b9) (w 0x28ae1bf842d1452 0x24d2516c20d0529 0xaa42da4a2b9456 0x28c60288062945f)) (q (w 0x147a519c4d50b01 0xac416c46718ce2 0xb8617082f6946b 0x28de1738545118d) (w 0x144428b821d0a79 0x28e62678580843b 0x27b24bac3db12e9 0xbaa51dc57104da))))) (q (q (q (q (w 0x261417549839306 0x14a4124856e930b 0x28f633584f48adf 0xec41d7801505ed) (w 0x28fe171863a802b 0x1152520c1db0b69 0x160a0aac47f02aa 0x8642fb4a43857e)) (q (w 0x291e0a082da948b 0xb72524c26b05b5 0x3e44864a4b83d6 0xe0c05b83ca949b) (w 0x29462a0851e949f 0x131c4e888d705d5 0x274605487ac91af 0xb72282c4b70a09))) (q (q (w 0x294e0f68507035e 0x28ee2c684891475 0x1a8a52ac1f30a2d 0xe145014a578c6a) (w 0x29661cc838a9407 0x296e235831b1261 0x226a333c667086d 0xb4244dc2e909a6)) (q (w 0x188421b855d09de 0x1b042df88110f62 0x19ac27b44ef8fca 0x29761b583b08cd7) (w 0x17fa52fc36b075d 0x17f431b4a618a56 0xafc2c245fd840a 0xa1a532c4d514c7)))) (q (q (q (w 0x18241194a678b7a 0x29ae00f80ba94d3 0x152a536c1ab0b01 0x28f446e4a6f873e) (w 0x19ac21b4a3d86aa 0x7c04080088cd7 0x16b42f4818a8103 0x1c04214873294e3)) (q (w 0x1ccc15d870094e7 0xa5a53ac41b083a 0x9843984a77832e 0x29ee0be81c894f3) (w 0x120c4be4a7d850e 0x16e445b4a7f8902 0x2a0603985f68b73 0x2a0e07080e50b65))) (q (q (w 0x2a1612d82a90599 0x16c2543c1d10b59 0xb32544c0e301ce 0x532545c29d04b2) (w 0x3d414b4a8d83a2 0xe7c1cc851e951f 0x2a4e0f481c89523 0x240254ac4431521)) (q (w 0x67c0e64901806a 0x295c4d54a978396 0x2a660f5895894af 0x1f9254dc2110529) (w 0x11dc4b04a9d8b46 0x6ac2c2496183ae 0xbaa550c1a7153f 0x138454a892f0636)))))))) (q (q (q (q (q (q (q (w 0x20c1494aa38886 0x2041e74aa5852e 0x6940e44aa78792 0x2aae0f188589553) (w 0xb3a556c34106bd 0x84c293487d90fa 0xf2c18882fe955f 0x2ace1c08ab187a2)) (q (w 0x2aba55ac37f0a4d 0x16e45024ab786fe 0x59412245b983ba 0x2aee0b584729573) (w 0x27c255ec2f905d5 0x54c4394abf82da 0x17a42d6415b82b6 0x28fe51f82f48bd3))) (q (q (w 0x6fa560c69b0a29 0x7fc1174ac38bea 0x25260eb8948958b 0x128a563c1ed1469) (w 0xc4c1e74ac98642 0x6dc1414acb8636 0x2b3626d84ac836f 0xa52567c52b0ab1)) (q (w 0x22942504ad18572 0x2b5653682d895a7 0xa0a56bc8e105d5 0x21ca56cc1f5054a) (w 0x53c45f4adb8496 0x2b76230816c917f 0x15ea56fc43b0ef1 0x10ec3be4ae18972)))) (q (q (q (w 0x2b9621d851295c7 0x2b9e25284050b1d 0x84c26782b90b01 0x14fc290851f010e) (w 0x12bc1a184b495d3 0x2bb602c86d495d7 0xc6c2484aef80ce 0x2bce05483b095e3)) (q (w 0x12ca57ac12d0da5 0xbac19484d1032a 0x25d257bc0870426 0x1d64377809d1042) (w 0x22a438d409d8e4a 0x2bdc1fa809c9043 0x2a441b181f306fe 0x147c578856b0492))) (q (q (w 0x167c360409d8a42 0x208641085b70ec2 0x22a6394841b0e65 0x25d63bb841b0f15) (w 0x163c27188a91042 0x92404e8671076e 0x7cc5748af10ad6 0x27654885210a3e)) (q (w 0x208639b80db0e0d 0x2bde39f80db0e21 0xedc3388405134d 0x2a4428f892b09c2) (w 0x275c109409d813a 0x136c1db8671080a 0x21c548809d124a 0x12ba04ec5210a3e))))) (q (q (q (q (w 0xcba4ebc4db0996 0x12d457cc2970086 0xbac1be84af035e 0x21c109819515d6) (w 0x2bd257dc51f0a42 0x2bbc38d4af5825e 0x147c573867095fb 0x2b9c1bf8af895cf)) (q (w 0x12bc0d78afb05ce 0x84c0ca8aeb096a 0x2b9e290851f010e 0x1c6a575c59309e1) (w 0x138c57e4afb95da 0x13844638319063e 0x21c109819513ae 0x2742b485210a3e))) (q (q (w 0x2be42594aff95ce 0x2be60ca81ab034e 0x6c4259803f065d 0xb941bf8af915fe) (w 0x275c57384e1118e 0x147c0438213032a 0xa5a01fc09d0a42 0x6c40d684b30816)) (q (w 0x69c57e4af9832a 0x84c0ca840b052e 0x75c3a34aff810e 0x2bf2581c4f31603) (w 0x2be457f84b30356 0xc7c18c803f0ce2 0x138c27088c705ce 0x84c0ca89d715ce)))) (q (q (q (w 0x147c043809d0ad2 0x229c2c5403f8a42 0x17b2453c2a1013b 0x7320c3c1870b62) (w 0x137c3ff45ed82c6 0x58c05982468fff 0x14844aa854c918f 0x2be626f81c495cf)) (q (w 0x9ca57ec897052d 0x272417e4aff846e 0x2c16221847285fb 0x1612583c2b91421) (w 0x187c4774b09834a 0x2aae26f8aaa9617 0x133c2574b0d89aa 0x2c462718191161f))) (q (q (w 0x151a57ec18d15f9 0xd543b045478b0a 0x106c20e87169627 0x1dfc1f386f2962b) (w 0xd861b087d0962f 0x16d43e8c675087d 0x2c6e1c18ab09633 0x11c258ec163048d)) (q (w 0x10a43c04b1f89c2 0x1d8a590cb150e16 0x1a443c54b23915a 0x1e3a592c52b0a5e) (w 0x14ac3704b278a56 0x13742224b298dca 0x14fc2c04b2b89b6 0x2cbe21d872a965b)))))) (q (q (q (q (q (w 0xd723ecc4e30fb1 0xc661a3831909fa 0xa4a1a3c4e310dd 0x6444eb44fd912a) (w 0x15ac578856c912b 0xe7c173893c95e3 0xc2249ecaf10a96 0x13c40bb821f0676)) (q (w 0xc262c984f30af6 0xd7a598c5a312bd 0x6ac0e2435f85d2 0x13ca599c58d034a) (w 0x2cde0eb8b3588ee 0xb6259cc2bb151d 0x13742814b3b856a 0x11740e34b3d8912))) (q (q (w 0x2cfe02180fa88bb 0x103a1adc35b05d5 0x12e434b4b4181ea 0x60424f46978b26) (w 0xc6c18887b69687 0x272411b85708f6f 0x1a542794b45891a 0x2d1e1358a348d2b)) (q (w 0x2d262ca859b0f3d 0x257a5a5c26b047d 0x4ee09d85a304a2 0x1f1e21d87c706d9) (w 0x2d361ec83db0df9 0x85a378c3e70de1 0x2d4628e8b4f810e 0x2d4e0f18aa90a05)))) (q (q (q (w 0x2d565a686f10ee5 0x1bbc5abc3db0eb1 0x2146272885096b3 0x24725adc4e50b1d) (w 0xb625aec3c90626 0x2d860ef8b5f857e 0x85a5b1c89705b1 0x2d96122823f00fe)) (q (w 0x163a5b3c17d0385 0x6440e44b6989c6 0x2db60cd81c896d7 0x2d52513c11f144d) (w 0x2c825b7c3d30ae2 0x10b43d04b71881e 0x132626d84c88f43 0x15fa378c3d90de1))) (q (q (w 0x165c5024b738a86 0x22de2c988b6940b 0xe9258ec0b91639 0x164454243a587d6) (w 0x2cde2cc8b36950b 0x26625b6c4e316d9 0x16842dc49998b46 0x1f2e2cc87ca8b73)) (q (w 0x28f2475c59111d5 0x167c5814a3d8b3e 0x199e2cd86669607 0x191a592c52d1649) (w 0x167436145918b22 0x1b0e2cf89048c8f 0x2622482c5a11291 0x165c45349498b2e))))) (q (q (q (q (w 0x25862d08960914f 0x17a3eac5990fa9 0x28d24c4c5ab0b86 0x49438b4b7584ea) (w 0x2de60b189f096ef 0x3ee001800501f5 0xb625bdc43b08a9 0x137c2c74b7d84ea)) (q (w 0x2e060a781ca96ff 0xf3a5c1c341065d 0x59442c4b8585fe 0x5945784b8789be) (w 0x2e26042852695e3 0x91247ec20f11f9 0x272424a4b8b95e2 0x1834131449588da))) (q (q (w 0x225c16e42638bae 0x1e2c23b879e8c1b 0x121624e8484971b 0xd9224ec4890ad5) (w 0xaf416d4b8f85de 0x1e1c23b879a9723 0x1e0c23b87909727 0x2e5e0ef874c972b)) (q (w 0x1dd217ec2fd08e5 0x1ffa5ccc7710a56 0xe6c1e547ff831a 0x2e7603e80fc9737) (w 0x2d1a5cfc31f0059 0x1f414a4ba183da 0x2e9605a82409747 0x16125d3c20d15cd)))) (q (q (q (w 0x151c5194ba989aa 0x6941494bab89aa 0x70c11b8292975b 0x77c158818d175f) (w 0x2ece0ef8a349763 0x1e525dac39b0a95 0x186a5dbc7990a56 0x10c07e461b8bb6)) (q (w 0x15625dccaa5052e 0xdfc28f4bbb88ee 0x2efe1bf862c977b 0x104204bc0970b65) (w 0x14a45de4bc181ea 0x2a4e26f8a929787 0x12ca5e2c2b7052d 0xa4a509c4b11426))) (q (q (w 0x1f414c4bc7841a 0x279400f82409793 0x290431b401f841a 0x7360c681cc93cb) (w 0xa4a5e5c1630395 0x8342a54bcd8536 0x2f4627184b4979f 0x10525e9c1ab095d)) (q (w 0xa2c16c4bd58642 0x15ac537857097af 0x2f6e0ff823097b3 0x29bc2a5839b0c59) (w 0x2f7636385228a97 0x1d6a552c18d1549 0x5643924bdf885a 0x36c3854be18eba))))))) (q (q (q (q (q (q (w 0xafc0f682d897c7 0x2f9e1ac82ea97cb 0x8ba5f1c0e917c5 0x10ec0ac8b43113e) (w 0x13744f6489f83fe 0xce41c8897a97d3 0x144c1838179090e 0x115422c84a30a2e)) (q (w 0x10ec0c0889f037e 0x181434386790be6 0x7fc11786010d36 0x136c43f460182b2) (w 0x21fe2448be88c0b 0x1c0a44fc59b0f81 0x564562497b81ba 0x12dc19084a097d3))) (q (q (w 0x2b0e561858a97d7 0x2fb639881590f11 0x2fbe216837f081d 0xc3e18783170f41) (w 0x8ca18bc59306d9 0xcc4394bf18152 0xb5a5fac1bf17e7 0x221459b4bf78492)) (q (w 0x654587488583ae 0x2fe60eb82ce961f 0x6225fdc1fd0469 0x6261418285006e) (w 0x2ff60b982210299 0x2d0a5ffc0db1281 0x94c4af4c018972 0x30160c98bc69807)))) (q (q (q (w 0x2662603c4210c69 0xd343e2499984c2 0x18dc1a687d49813 0x12fa605c3df07c6) (w 0xf8c31a44bf869a 0xcc0c54c0d87be 0x304652086a4981f 0x15641ef82230a76)) (q (w 0x6fa609c2cd0aba 0x10945034c0f981e 0x14e260aca41140f 0x12d2608c2211822) (w 0x109460344b5865a 0x305e2868b64980f 0x58221fc673087d 0x57a0b0c1bf001e))) (q (q (w 0x9342da40138026 0x65c27e4c1984aa 0x16b42f1816089fb 0x306e12f897c82c3) (w 0x127a564c17d1591 0x16cc5034c1d8d0e 0xf7c1f1897c983f 0x308e60c86369843)) (q (w 0x281a612c4290e11 0x2b242084c278b6a 0x3942d24ac98532 0x13062ec84c09853) (w 0x30ae25c8c1d062d 0x25c2533ca670b15 0x1a4422a4c2d825e 0x30c61a08506985f))))) (q (q (q (q (w 0x622619c1cf0391 0xe1a2ecc5d90bd6 0x8d21c3c52712aa 0x4fc4ac4c35829e) (w 0x19b63368a7c986f 0x70a53ec1df186d 0x2942d24c37829e 0x26d60f289b49873)) (q (w 0x1efa61dc34d13c9 0x53c57c4c3d96aa 0x168c35d4c3f82fa 0x14f61c8853c9883) (w 0x43a2f1c5e30b59 0x14a44ee4c438362 0x3116045810a93bb 0x2502623c53f0b05))) (q (q (w 0x16645dd4c4983fe 0x31360eb89489897 0x115422c8307090d 0x313e25b8b42890f) (w 0x314612a8151045d 0x30a2629c1190469 0x31562d68c2981c2 0x2b64629815702a2)) (q (w 0x162c2de86091232 0x30e604f8c3898af 0x145a04ec1810139 0x10f429ec5130a7a) (w 0x16d42ee8c598d4a 0x110c57445dd8b5a 0x10f4297851295d3 0x16c262dc673029a)))) (q (q (q (w 0x84a62ec05d00b6 0x150c2c14c5f810e 0x316633a8c5898c3 0x318e26384db0a0d) (w 0x11ba632cc5d0299 0x30b258fcb1f0892 0x301c5464c678b46 0x31ae2c68b6a98d3)) (q (w 0x31b60cf81ab0961 0x141c28484d713e9 0xd661ac835a8a13 0x1cc522435b8a12) (w 0x622284c2870506 0x6262f78a4103f2 0xa122f7c43b1855 0x2e1c57c47eb8fd6))) (q (q (w 0x291621d851693eb 0xb42637c29b0d75 0x16d46054c139826 0x22605c1db053a) (w 0x23c43f04c71815e 0x31be2d18c6e91e3 0x115a639c1a11755 0xe5429d4c75829e)) (q (w 0x13121cac5590aba 0xce4262453b932e 0x1da420e8708932f 0x31be0eb8c6e98ef) (w 0x310263cc4cf0b09 0x11dc3e74c7b83ae 0x12341fa857098fb 0x1a1425143f584da)))))) (q (q (q (q (q (w 0x320621d8c7f8d7e 0x2a32336c1cf0cd9 0x19b41674c8398ba 0x2142336c5bf0c42) (w 0x12944ea4c858322 0x14ac38b4c878a8a 0x94c3804c898e26 0x25464a882089917)) (q (w 0x32363cf841b0efd 0x15de16685770ab5 0x21bc57d4c8f8d52 0x249c4ca8af29923) (w 0xd4c31b805500ae 0x156c21b8397084a 0x173432a87b11022 0xb4431086250c52))) (q (q (w 0x73c392874704a6 0x1d924cac7650ece 0x32444ca8c9387b2 0x10ba4cac8d9023a) (w 0x65c0044c91874e 0x1c6c0e581c902c6 0x2f1264ac85f15da 0x32660cb8c9781e2)) (q (w 0x274a64dc0590e35 0x1f7c42f8009032e 0x274e64a8c9b034e 0x217c3ef8c990011) (w 0x5244e98994992b 0x1ec43108576932b 0x323a2bbc5d10b9a 0x8224e9c1010c42)))) (q (q (q (w 0x17e453085ff0a6e 0x1cc14a80010536 0x35c018800f03e6 0x2a44938bf10462) (w 0x1b3c129857713a6 0x1b9446c811d04f2 0x1b62104c3d90da6 0x2bb436645f98836)) (q (w 0x1b8c1048149192a 0x17fe1398209932a 0x20da366c2b70529 0x68c0874837856e) (w 0x20dc64d4995978a 0xadc4ca48378292 0x82441b85fe932b 0x265407a85f88bff))) (q (q (w 0x3142ff86e50292 0x10a438040c58412 0x249c08382cc8413 0x181c08085bb0c42) (w 0x17fe0f0886e820f 0x20de3cf84290e29 0x29863ab84290e09 0x17262d585c901d5)) (q (w 0x1c1a64ac1e10391 0x69414b4c998852 0x327e64c8766993b 0x194a062c0c5027a) (w 0x1d41ba80eb0b96 0x172e03985c881d7 0x53c0dd81cb0e35 0x1cc4a84ca1839e))))) (q (q (q (q (w 0x24246508c5292a3 0x1b3c2c586090152 0x63438d86bb03aa 0x1b340f982b7052e) (w 0x328e46c811d027a 0xa5c09e818d15f5 0x281a651cca30536 0x47450e4ca587ae)) (q (w 0x236465187250152 0x328e5178ca491b3 0x242e054890b124d 0x2bea156c61b0559) (w 0x9b442f80090fbe 0x265230dc13d01e2 0x3296136856d018e 0x32945e7808d1329))) (q (q (w 0x2364062861b0d9a 0x186e1258a8c818b 0x16b2366c2ab0e0d 0x31464c48d98496) (w 0x6bc0d38b3c818b 0x3160628766932b 0x2c82652c1ef06b5 0x3143a34ca781f2)) (q (w 0x32a620d8756818b 0x1d9a655c0590dbd 0x4fc64f4cad8852 0x32c618f802a995f) (w 0x1c6a659cb130da9 0x32bc0624cb583be 0x32be02e8a88818b 0x219e2df862110cd)))) (q (q (q (w 0x1ba265bc41b0eb5 0x1bb253cc87b14f2 0x275a43dc87b116a 0x1d42e448b5832a) (w 0xbac26985849973 0x1ec4448855a9977 0x3284601455b8c4a 0x32841684cbd8b1a)) (q (w 0x2eb265fc58d0c56 0xff41d84bad8572 0xff63f289090cb2 0x2c2659c82bb1611) (w 0xae4507c1a5141d 0x282c2c680c5125a 0x312660c58d018a 0x282c660858d175a))) (q (q (w 0x3272660c58d018a 0x32cc3e04c9d8572 0x327664e85849987 0xae45d44cc58572) (w 0x168c2cf8751198f 0x41c65e82329993 0x1d9438380a904a6 0x22443df41078e4a)) (q (w 0x2c2408e81069123 0x33044258c910e8e 0x26ca65ec58d018a 0x104c254c0450952) (w 0x160c62385851142 0x26ce59c82bb01ea 0x12dc2b884750d29 0x1a5426c89f88d2b))))))))) (q (q (q (q (q (q (q (q (w 0x1d8234ac26d03ae 0x282c38d8695198e 0x16340628cbd0e8e 0x1a562c680c51992) (w 0xd74004802700cd 0x6ac5e3854905ce 0x69466381b109b2 0x3e42c2858310be)) (q (w 0x163406282b9193a 0x31434a8b090292 0x2ce665e8c910b1a 0x1d943b088850eb9) (w 0x8dc22484950e8e 0x12dc0d28bad178e 0x16342c28cc7141a 0x212e15c82491096))) (q (q (w 0x1c6c65e86951672 0x1a562c680c5023a 0x2f7c442c41d0e0d 0x17e62fc86e49673) (w 0x2eb2648c3a31299 0x4f459c4c9d941e 0x327664e8584997b 0x109e21384230c6d)) (q (w 0x1a5457d8cbd0eb1 0x2eb65d68a0a8d2b 0x2a465ec8211211 0x18443f588fe9983) (w 0xa7c16786210b9a 0x33260f989408c23 0x9b438388210c21 0x208414f8a668c23)))) (q (q (q (w 0x1844665c1b90e0e 0x33361618ba88c23 0x299a667c3031361 0xa7c3834cd18302) (w 0x33564a4876699a7 0x1d7a669ccd30d75 0x334a66bc76118c6 0x1cdc57d813d1996)) (q (w 0x1a5634a871b023a 0x18d412d825f0299 0x1d1c2d186949997 0x318c4d28aac8d2b) (w 0x2ab62c684c70962 0xa1a631c2490489 0x18a430a82cf0372 0x9246648ba499a7))) (q (q (w 0x336e244857099b3 0x1f7266ec4c70b09 0x1aec4848ac30536 0x2fc23eec12f0b46) (w 0x32e45794cdf903a 0x17240398c529973 0x168c2c589090c12 0x16c02e8279025e)) (q (w 0x242432b8cb899c3 0x186c5f84cb98d82 0x162c30480a90fba 0x54446c47dd8b46) (w 0x31742d287dd197e 0x168c2c5890901b2 0x2a402d805d025e 0x168c66f82d08fbb))))) (q (q (q (q (w 0x328c1674cdf825e 0x32e4670862b1942 0x4bc2d1858d0b16 0x16c02e80a904f2) (w 0x1d9c08283fb049e 0x162c65f8ce09947 0x328c054812f0b46 0x328e3ac810507f6)) (q (w 0x328c15d8c451365 0x1f7438349b381ea 0x1a5438d87251366 0x172a3eec42f0eb2) (w 0x249c118805d00b6 0x2c243b3857713a6 0x41c1ec8253020a 0xfec05487dd0eca))) (q (q (w 0x1c6c21787590e4a 0x41e13c812f0b46 0xa5a2bbc1931789 0x1f7615c85cb8326) (w 0x3f24d9c0510219 0x25324e9c003000a 0x252c06980cd0742 0x432066c0270166)) (q (w 0x3d45e281a10346 0x9b44258c9e9613 0x3dc00440cd819a 0x3314656484b81f2) (w 0x2c2438380cd1096 0x1a5457d8107085e 0x281a066c12f0e36 0x140814107945e)))) (q (q (q (w 0x3a43904b098006 0x16c0708ada988b 0x242461681d100ba 0x1d9c05489490542) (w 0x168c38d87370e4a 0x2b6e0668759025e 0x26ca029c0530211 0x2bb40548a1d0586)) (q (w 0x1c6c34a8adb0e4a 0x26ce3ac812f0b46 0x34c1a583d30f81 0x2405980271276) (w 0x14413680f301de 0x1c6c62687609277 0x42256dc737025e 0xd6c56d4ca3811a))) (q (q (w 0x24ec651810d034e 0x4bc2d1858d00a2 0x1a54217876715f6 0x34a1adc9b3019a) (w 0xfd418f8921047a 0x15c42b6854505d6 0x2d921fac26d13f2 0xb0c50f83f5188e)) (q (w 0x33434a835b04da 0x3304392435b9366 0x3343ac812f0b46 0x184439b43f586b6) (w 0x168c38d835b07ea 0xb421adc0cd025e 0x1e421fac5a30ab6 0x284484455b8e3e)))))) (q (q (q (q (q (w 0x17462e8c290c23 0x16b40a6812f0b46 0xa6c14e83f504be 0x335435d83d9025e) (w 0xfd6097871b0b46 0xa8416388910ecd 0x26c238fc5a30536 0x301c2bd83030a56)) (q (w 0x141c54684b70c86 0x1acc1a5842104b6 0x16fc3e08c2d0cb2 0x4bc2d1858d153a) (w 0x317249dc1cf07b2 0x60404e8a6700e6 0xd2c12d8cd7151a 0x4bc2d187c1185a))) (q (q (w 0x1d9c0eb81cf07b2 0xfec3b0871f1276 0x1d941fa81d707b2 0x1d641ad842f0e6e) (w 0x1d9a066c71b019a 0xfd65ef835b8836 0xb44127824b0559 0x168c2c5841d0c56)) (q (w 0xfd42b98bdf025e 0x1aec066872504f2 0x2ea238fc12f0b46 0x1c1c20d87670576) (w 0x24ee0eb8761083a 0x3345ef871b0e3e 0x15de07885768e3f 0x15b400d8c910012)))) (q (q (q (w 0x90406980d110be 0x1c7c05a826d048a 0x1d9406683f10d2a 0x107420d82ac8e3f) (w 0x18ac168825b04be 0x9e409785a30b16 0x4bc2d186bb17be 0x2b249dcbdf1276)) (q (w 0x24ec38f45c78b8e 0xf3238fc0cd0e36 0x34c5a8801b15ba 0x20345d2856d048a) (w 0x93c168401b84da 0x18ac61c8a870b5a 0x4bc2d1858b1212 0x1c6c49dc29d00b6))) (q (q (w 0xb324d8c0e90e4a 0x188462e82cf0c36 0x16ec3d685bf013e 0x3a409785a319a6) (w 0x1c6c39b87251362 0x186e066871f17be 0x1d9405a83f10035 0x1c7c06686950c36)) (q (w 0x1c94074893a8037 0x30b230dcbdf0e6e 0x186c2d1872504a6 0xc9c201461b8e36) (w 0x317414480710302 0x2e940a681f30c7a 0x16c168824904be 0x106432e862b0b7a))))) (q (q (q (q (w 0x168c54e858b1212 0xa2614e80e9025e 0x2a3420c8c0d1121 0x168c3b38289058e) (w 0xa7438d8bdf0536 0x6c30d87370542 0x30b2144c0cd0e3e 0x1cdc07485a319b2)) (q (w 0x6c30d8bdf0512 0x300a00dc0cd0e3e 0x1842066c59d03ae 0xa2602e8c5d1512) (w 0x184612080af070d 0x28ea30dcbcf0ad9 0x283c1494695925e 0x1c7e2c68503034a))) (q (q (w 0x16c2497c3d90ab9 0x12e43b0493b8066 0x322c38a49b18ebe 0x283e12987649367) (w 0x4d43834a898e4a 0x2b7620b863695b7 0x30363c9841b0ef1 0x6de0ff81b71589)) (q (w 0x30b628f8c5f0a41 0x1a56244858d0d29 0x1d1a62fc1af095d 0x20bc133401b8036) (w 0x322e0f98234905f 0x28ea209c3630825 0x18ba34ac69507e2 0x106431b4a3b86ce)))) (q (q (q (w 0x16c02e85b3195b 0x1cd40c089229973 0xeca491c1f3041a 0x26aa5c7c3b1171e) (w 0x105c351863708fa 0x28420d82890b66 0x17402d8b8f022e 0x195c2df86a907b2)) (q (w 0x1c12144c4190d82 0x60449c49ab824a 0x39c19184029273 0x32fe0a18aec8647) (w 0x7fc49c4cc185b6 0x334e0928702998b 0x6c65f82bf05b5 0x5645bd4cd58e36))) (q (q (w 0x33662cf876099af 0x1e0a670c1f115d9 0x2fa639e872d17d2 0x16dc0ac8ac50e6d) (w 0x1caa671c7250d82 0x2fa4671873b198a 0x184c36085b70ec6 0x10b43ac4be98d7e)) (q (w 0x1ce4672c0a919c7 0x1c940ac8ac50466 0x33a6054875899cf 0x1cac3bb8ce517b5) (w 0x2fa43b18ce70e76 0x32725f4c6c10b6e 0x18043a14c9d856a 0x215c2cd87910f36))))))) (q (q (q (q (q (q (w 0x32745f4884d0b3e 0x6c66a824904de 0x10ec3af46018e36 0x10b46748234909b) (w 0x215e39e877903fe 0xa6c15388f90e19 0x1e1c3c581ff013a 0x335639d872b0f06)) (q (w 0x16dc3c9841b10ad 0x314c48c48578d82 0x1b042db818103fe 0x1c940ac88570e6e) (w 0x327a42bccd50ec6 0x6c30088571222 0x10a438648578e36 0xb740cf8a1099ab))) (q (q (w 0x339e159813f19cb 0x339c58a8bdf19d1 0x1b042db81590466 0x180442b824917d2) (w 0x1cba674c01b0e36 0x67c23a84770e3e 0x20cc2958a110ab2 0x180467487310e66)) (q (w 0x9241378be904f2 0x16fc354801b10ae 0x1c4a38fc75d0e36 0x1c7c3ce8ce70852) (w 0x6c42b824917d2 0x1d9a38fc6010e36 0x180438f88338b2a 0x4fc16088168c03)))) (q (q (q (w 0x107466287028e3f 0x184c38d801b0e3e 0x1c0240bc75f0d7e 0x6c40b871f083a) (w 0x205e0f58aec8e3f 0xa6c660485785ba 0x2f6a5f4c1ff013a 0x1d640548be90492)) (q (w 0x16dc5ef87370e4a 0x6c38d875f0d82 0x7fc62b471f8e3e 0x1d7c39b87670302) (w 0x1c7e392871b0e3e 0x33925f4c17d1421 0x1c7c65f801b0562 0x1dd238fc01b0e36))) (q (q (w 0x1c7c3b14c25984a 0x330653287608e3f 0x6a662c26f1019 0x330638f859f1982) (w 0x167c5a486950f31 0x18042248cc10b2a 0xf643df46018e3e 0x1c7e67082de8d2b)) (q (w 0x6c42b82bf0035 0x1c6c00d8cbf0e36 0x49409686ca90af 0x33860a182dc9983) (w 0x33964fd81f115f5 0x3461e183b701a1 0x1c7e00d871f0e35 0x1e7c38a80db0d79))))) (q (q (q (q (w 0x184c3af892f0e86 0x1d642df86bf0d52 0x140c23a8b21085a 0x7b416e82bd035e) (w 0x1634672871f0492 0x32fc42b871b0036 0x27ea35ec71b0036 0x1af45a48cbf03da)) (q (w 0x1af642b871b0036 0x9bc16d81a713f5 0x16543cc471f8036 0x2e4400d492f8b3e) (w 0x256c203810c9723 0x444046808b0426 0x25645c882d30352 0x299a046c42f0036))) (q (q (w 0x1d7c39b81811042 0xb7414d892f0e36 0x6c0468afb03d6 0x215c35e871f0c02) (w 0x1cfc0c0878c811b 0x101e40b895885a7 0x101c300c8850eb5 0x1c6c00d808d085a)) (q (w 0x23638d801b197e 0x25fa203c3d30799 0x23438d801b102e 0x23638d801b197e) (w 0x205235ec1431375 0x234134871f8286 0x23638d8aed0036 0x23fa42bc8150035)))) (q (q (q (w 0x32fc42b495b824a 0x26ee00d88578e36 0x50c16a89c31559 0x1d8a427c4c7109e) (w 0x1cdc39288211892 0x6844eb88590886 0x163413789590996 0x50c0f882dd0536)) (q (w 0x213c5a4871b15da 0x6c04689bb04de 0x26ee65f82dc909f 0x18c1a0802906b9) (w 0xb7443281ad00d2 0x213c046858d0286 0x1c6c40b8afb0036 0x4fc16e484f8036))) (q (q (w 0x1c6c42788170566 0x31b44dd49c38036 0x26ee0ca858d1772 0x31b416e80c50eb1) (w 0x26ec2168409141a 0x163415889c313b2 0x213c00d871b011a 0x9044a58c70811b)) (q (w 0x2341348856818b 0xac4525401b8036 0x213e1aa87c0811b 0x215e09781290dd9) (w 0xff61ed809b07f9 0x4b409481eb0d91 0xb6c0f581449297 0x49437342db85b2)))))) (q (q (q (q (q (w 0x26c65e49bb8252 0x1d640da801b0dde 0x6d400d82db056a 0x924448876485b7) (w 0xafc0da801b16aa 0x1d9216dc2db04d6 0xb6a448c6ef07ce 0x6d400d89bb1672)) (q (w 0x2bb40a08a4a85b7 0x1d0a4ecc2c11387 0x276416d4aad87ce 0xf9c3cf42db8e8e) (w 0x2ab437549d98dfe 0x2e465ef8758955b 0x2ee65aa842d162d 0x239e377882111cd))) (q (q (w 0x1c424e1c9c3193d 0x2762636c7990852 0xf6c3ba4ce58836 0x23ac3be4ce78dfe) (w 0x270c15e8c9e99d3 0x4b409486c89387 0x33b64d8876699d7 0x4ce37c81330e21)) (q (w 0xb6e16d89c30e8d 0x1b04484865712d9 0x50440a496d8136 0x33c6094896c99df) (w 0x1aba523c2c1148d 0x32f2679c0bd00fa 0x33c267acaed148e 0xb1416d8cf187b6)))) (q (q (q (w 0x33de09483fd0eb6 0xcec3d8839714ad 0x1b0423b87cb06a2 0xba44764a57913e) (w 0x8c5584cf98a9a 0x149a67dc24507a2 0x11a41e84cfd88ca 0x33f411f4469848a)) (q (w 0x103419588ec99fb 0x3406410811a99ff 0x1032548ca91127d 0x1d6a681c0090086) (w 0x43a682c7370f5a 0x6a615e82d90352 0x7ac03381ad05b1 0x5160d481449a0f))) (q (q (w 0x6a61ad8cb70f01 0x1e0265bcb510ad5 0x2b9a684c74501d2 0x50454c4d0b888a) (w 0xc5418e83ce9533 0xcac206431d805a 0x343e0d88aee9a1b 0xfe4174835d1a0d)) (q (w 0xf441e583150ff6 0xc561208217010e 0x1dbc3b58b990f95 0x1e521aec77316aa) (w 0x327a3fdc79911d6 0x10a45c64d079532 0x1ec43df855d1912 0x1ee43864d118d82))))) (q (q (q (q (w 0x6043c94c899912 0x34443fd4d138e8a 0x8c55f4d11906e 0x1efa68ac6a713e2) (w 0x7ac5a34d179646 0x1fec3cb4d1995da 0x1b7c59487b89a37 0x1f22594c6e30f86)) (q (w 0x29944e14d1d88ea 0x103c02189449a3f 0x2e41bf8cfd081a 0x1d645768a470c02) (w 0x251616282db0b1e 0x11a45a882bf15a9 0x163c4a282410eb2 0x19a4a2c2c505b6))) (q (q (w 0x10c56b88bd061e 0xf2429181eb0096 0x118c472840d1a1a 0x12e2c78ab506fe) (w 0x161439b8c4f0ebd 0x2a6468085cf0d0a 0x1d6a187caed0872 0x8ea2e7c73701d2)) (q (w 0xee41e2855f08ea 0xc3c2c185270a52 0x1ec4124892b036a 0xafc0498d050ba2) (w 0x8e43ac8aed0096 0x12e4a282c505b6 0xc4423189ad07f1 0x343a187c3cb07a2)))) (q (q (q (w 0xafc40c858505aa 0x5a4401831d0f6a 0x9ac1878379048e 0xb5616282db0b1e) (w 0xc3c16a8b511485 0x9ac3b2804b0eb2 0x33dc09480bf128a 0x270c16282db0b1e)) (q (w 0xb5615f8a388097 0xfe2187c5d51a09 0xc461e583d10622 0x163c27382bf18f1) (w 0x270c0da82c505b6 0x1f22025cd1f0096 0x9ac448431d88ee 0xf4c41c889087f3))) (q (q (w 0x270c05f804b07f2 0x263422f8b648097 0x157e0498cf488c7 0xf141dc8d1d0475) (w 0x103a11dc249036a 0x8ec20680090086 0x163c3b284e10892 0x157c135830f0eb2)) (q (w 0xb6c3ac80b9016e 0x270c67b8129058a 0x32da11dc0930096 0x1d642c7846908be) (w 0x90467b82c505b6 0x20521dcc23b048a 0x85c18a8083028a 0x9041e583110742)))))))) (q (q (q (q (q (q (q (w 0x9041dc8b4f048a 0x8ec02580bf036a 0x347c16282db0eb2 0x22342c1414599ee) (w 0x2d3c1238803062b 0xc541e543b9857e 0x51413582bf0772 0x270c0258cf70eb2)) (q (w 0x51611d82c505b6 0x22441e984630b1d 0x51405f83f9017e 0x51602582c505b6) (w 0x6d405b82171241 0x33ec35382168477 0xb1416d823b0482 0x151c16a423b836a))) (q (q (w 0x9ac51282bf099e 0xb1416d87590476 0x347c4e18cf7036a 0x1522025c1450096) (w 0x259a0a2c88d1736 0x12c15a8bc7034a 0x5142c1423b9386 0x69414982390eb2)) (q (w 0x346454f85851676 0x51616282db056a 0x51216ac1ab12cd 0x8ec4e1804b19ee) (w 0x841df88da8097 0x8ee011816c828b 0x1ee43e4853704c5 0x98e2df84770d52)))) (q (q (q (w 0x1e543c68bb715c9 0xee625c8b26862b 0x1e1c3c1852b15c1 0x28021dfc7850f16) (w 0x12c37743c587e2 0x9a438f8aec8097 0x1eb4385404b8096 0x10ec46243f991fe)) (q (w 0x118e1b785c888bf 0x1f04594835518d9 0x3092234c5bf0d52 0x11a62a7846907b2) (w 0x157e37c83db0edd 0x1756372884f0f31 0x1c7e37383db0e11 0x2efa3dac52b0f95))) (q (q (w 0x13944054803885a 0x20562c68bca9017 0x1f82427c07f1745 0x164c25f47e18b42) (w 0x211e2728846897f 0x72a45ec5991669 0x252c42b48c58b1a 0x25161088bdc91b7)) (q (w 0x253a4a5c59d1805 0xb9c1af494f8b26 0x1d7459187b886bf 0xc543c2498d8ec2) (w 0xd5459443158f2e 0xe2417483309387 0x143c2514331881e 0x10341078b3e944b))))) (q (q (q (q (w 0x23fa51cc527081e 0x218c45e4a478136 0x1f244758b8c95ab 0x2b861b18b4095af) (w 0x23fa547c2b3151d 0x1fdc58c4b27823e 0x1fde25c8c010ff2 0xb723fcc1b509cd)) (q (w 0x37c3bb4b19833e 0x82c0044b298e1a 0x1bcc3f6877a966b 0x175420d86650bf2) (w 0x2c8409f8b550b7e 0x33a259fc11d03ca 0x50464685d50836 0x9241348b551642))) (q (q (w 0x1c6c08e8b3f05b2 0x25b437c45d58096 0x1f0435489c30ede 0x79408e8b550b7e) (w 0x2cfc47c8468967f 0xb640f285d5023a 0x2d32234c04b0e36 0x12e441b8a3d027e)) (q (w 0x1e7c3cb87910dc6 0x73c0f284690ee6 0x12c38d811d05b2 0x1fec35489c288d3) (w 0x92408e85bf0f82 0x50468845d596aa 0x9a45aa82490baa 0x20dc0a089c28bab)))) (q (q (q (w 0x1e5c2df87c10d52 0x11a41348b550baa 0x139424a4469823a 0x112423485d582ca) (w 0x1bc2234c04b0e36 0x32cc64f87c1027e 0x2da423446f1823a 0x2e4a234c04b0e36)) (q (w 0x15623fdc7c915ae 0x291c37f49c38612 0x1aa42dd8c890852 0x1cdc63685bf0fca) (w 0xd7608e8b5506ba 0xd7451ec1430de1 0xd740a086f086bb 0xd7415e883686bb))) (q (q (w 0x12c38d8b5b0562 0x291c388435d88d2 0x2aa442c44698df2 0x1bc638d81e709be) (w 0x1c6a56bc04b06ba 0x12c56b84dd1092 0x2d54688435d86ba 0x59427281c49093)) (q (w 0x92413481a11092 0x21260ef82dd05be 0x212456bc1df12b1 0x21261ae804b0e36) (w 0x346a59fc04b0e35 0x6844fa47fb8ff6 0x7b416e871b035e 0xd76025835d1092)))))) (q (q (q (q (q (w 0x32d2424c87115cd 0x10a438149f58096 0x1f0c0a0870c969b 0x1c325a7c7c10852) (w 0x1dac39d86f5148e 0x1dbc234873e9737 0x1d0c523871488d3 0x1d12523c7730dfa)) (q (w 0x25b43644b4d969a 0x199446e85f90dae 0x47464f81410b7e 0x33c43bd46c996aa) (w 0x1e643b786f90836 0x4745a7878a8daf 0x1b2636486d692db 0x20da5a7c3d90ee9))) (q (q (w 0x1b26364813f147a 0xb7a51ec1df108d 0x12046134ba383be 0x30f42ae85370906) (w 0x16fc3548ba30492 0x12c38d876516aa 0x295c3c54bbf8d92 0x14345df879f1797)) (q (w 0xd7636b8b5506ba 0x92418e8b9712b1 0x1b5e5aa82c51746 0x1bf43f68a990dc5) (w 0x12c38d89bb0dae 0x1b245aa85bf0cca 0x2a6436f46d786ba 0x1b5c37c81390266)))) (q (q (q (w 0x9a45d1413386ba 0x1c6c3648a3d0266 0x12c37841338096 0x4ce09989570266) (w 0x2cfa09cc947047d 0x2ec459f435d9766 0x2da459f435d86ba 0x1b5e3d2896c8d93)) (q (w 0x8f4043898f08ad 0x1bc65b28217029e 0x1cf447f82bd0e1d 0xc0c29a8a3e8fdb) (w 0x12e434b857b0676 0x53c22b87ed0022 0x1bc4120823f0126 0x162c3e983a708ee))) (q (q (w 0x1b0433b85bf0d66 0x53c61747ed8536 0x7e450a823f071e 0x15ec25e843b03e6) (w 0x2edc3c683150e7e 0x19dc1df87ed0f2a 0x1afc36086b30d36 0x4e21dfc29b0b7e)) (q (w 0x10ec36086770de2 0x1e643c9878b171a 0x11e43e241398f3a 0x2d940a7845508f6) (w 0x15ec2998531066e 0x10ec35986790d0e 0x1e442df83170972 0xefc3cd87970f12))))) (q (q (q (q (w 0xb6408e829b0272 0x27d4099835d05be 0x14ac1f386fa8273 0x16fc35485590ff6) (w 0x1fec134847713b2 0x1e943d581390492 0x4e413482490ff6 0xd542fc41398eca)) (q (w 0x11dc34b8b210282 0xa6c2bd8529177a 0x22f40e782df05b2 0x2ffa1dfc1330972) (w 0x295a23ccba503e6 0x36c3f5453193b2 0x1f4c23c86ff164e 0x14c223cc58b0b7a))) (q (q (w 0xa6c23c8717027e 0x77c16f82d9023a 0x237223cc50d0e8a 0x50437b86dd07ce) (w 0x474214870f027e 0x11e41df81df05be 0x1a4c359804b0e36 0x111409985bf0cca)) (q (w 0x32d21dfc13906ba 0x1dda23cc50d0fee 0x14a45de85318836 0x11e416c829b0af6) (w 0x16fc43186870d66 0x1cec3c183170972 0x111409983bf0f16 0x1dda1dfc13906ba)))) (q (q (q (w 0xa9c20f857b1786 0x11e62148798854f 0x1eac36f8b13113d 0x474636813f0282) (w 0xefe1df89f505be 0x92418e84310d2d 0xc722fcc477077e 0x9242fc86f707ce)) (q (w 0xc722fcc3bf04d2 0x9a412485f913b2 0x1b5c4ac45f9877e 0x16fc35982a70e1a) (w 0x1e2c39d87830972 0xd7422281330bf2 0x27d41df82690272 0x2ef41bf8cf8854f))) (q (q (w 0xd7420f877a86bb 0x1eac66145f98f32 0x77c64d46d7823a 0x2a6436f86d705ba) (w 0xa9c2fc8711057a 0x111409983bf04d2 0xd743bf42a78272 0x4ce3cf81330836)) (q (w 0x4ca1aec44f1585 0x1b242228139054e 0x138c0ef8b6a8267 0xa9e0ef82d88273) (w 0x10321dfc97d0611 0x36c142444f86fe 0x1b265ad8b3e8bf3 0x2dfc59f41338266))))))) (q (q (q (q (q (q (w 0x6945d741338266 0xad416a8b3b0b0a 0xa0a16ac133167e 0x16ca36bc29b02fa) (w 0x4ca213c42700aa 0x2e6a378cb3f16c2 0x1e6e2348a47063a 0x204418e88dd0db5)) (q (w 0x1f123f5cb550fca 0x21d429787c1069e 0x1e5436f847d08fe 0x30f43e487eb0f0a) (w 0xd3e5aa86c10f62 0x1e5c36fc8dd0dc5 0x2d543cd8141069e 0x1f9440885bb023a))) (q (q (w 0xb54378824904d2 0x1b8e0a18cc2869f 0x1bc63cb83d90edd 0x1b7c3f5824916c1) (w 0x16ec08e88e70282 0x47437187e51022 0x1dcc52b876a8dbf 0x143408e85730dbe)) (q (w 0x5040a184688dbf 0x1f043f28cb30b76 0x2d82234c11d0dbe 0x11a45aa86df84d2) (w 0x2cfc16a8133069e 0xd3c4138132869f 0x14b43e2434f967e 0x1efc2418b930a5e)))) (q (q (q (w 0xd445b082490f92 0x1dfa234c7c10676 0x11a43b246e3883a 0x11a60998b3f023a) (w 0x1efc43a852f0d21 0xcec5b082490f92 0x1e542df87c10d52 0x2cfc23487970f0a)) (q (w 0x1d72234c11d0266 0x14342b9876514ae 0x1dbe099811d08d2 0x5043f1837f1471) (w 0x11a43b787c11966 0x2da422282d5023a 0x2cfc4138b3f069e 0x53c3d442d58266))) (q (q (w 0xf3c122846985da 0x1e923b7c0b504d2 0x22fc22c47738dbe 0xf3c1b182ed0a2e) (w 0x1dbc448479b8796 0x1d941e986c10cee 0x4cc59f834f0ee6 0x1b7c3d5434f85aa)) (q (w 0x4cc59f82d5069e 0xd3e0a78a9685ab 0x4cc16a8b0d167d 0xb5615f8a4a8267) (w 0x2372099c6c90265 0x10ec3cd46c9825a 0x1bec23b8ace8dbf 0x1e944ec87ab0d52))))) (q (q (q (q (w 0x1dbe3fd85bf07ce 0x2dc291839f0621 0xc461c18a4f041e 0x25823b9c0b71081) (w 0x1ed43a947e384c2 0x5b412247eb8eae 0x1d343f587508fdb 0x1bd43da86fa8fd7)) (q (w 0x1fac13086f90dfe 0x2d5409986f98ff6 0x1fae10688488f6b 0x1fde106890d1a15) (w 0x33cc420c16d1199 0x1ed63da858f0fd6 0x1d9c37782a11331 0x16fc31087470e6e))) (q (q (w 0x1ed609987b51093 0x21d610580b71191 0x1dbc2c8821f1835 0x1bec376852b18f6) (w 0xf8c4ec87ab0f4e 0x1c6c37c83e707be 0x12e418447a78266 0xf7c4ec87ab0dee)) (q (w 0x1acc2aa855307ce 0x16fc3b786f90d26 0x2da442b87a68613 0x2c82184c1330612) (w 0x1fdc07c86f981e2 0xc24188876f8012 0x4cc42443098f6a 0x5b450c43098612)))) (q (q (q (w 0x16fc354898c8623 0xc4605783108f4f 0x301c5178a8d0d75 0x277c46447ab940e) (w 0x14ac3dac0b50796 0x21263ab87530e92 0x21240eb84310fe1 0x16fc38d83d907a6)) (q (w 0x212245fc6bf0d36 0x22fa424c3d907a6 0x1bc245fc1330866 0x22fc5db87950f6a) (w 0xf4c18486bf0d36 0x12e44e147b58f4e 0x1d4c3a784770a56 0x22f245fc74d0eae))) (q (q (w 0xee425f878713ca 0xf8c1ef85510a56 0x154625c85908773 0x16463b5876d08ee) (w 0x15465c985510f1d 0x2e941248c1505a1 0xd8c2a8851503e6 0xee42c880b50796)) (q (w 0xf8c1ec83d3150a 0x1a6c2df86930c42 0x2d436f43b98d7e 0x1e2c3ce8b4f0f26) (w 0x4cc5b488bf0772 0x1aa434983df07a6 0x1afc34d85bf0d66 0xee621986c10cee)))))) (q (q (q (q (q (w 0xf2c3c68363142d 0x1e543788b69016a 0x1ed41dc8785176e 0xee618487a707a6) (w 0x163c3f583110edd 0x1fc22a8c3090772 0x1f8412f825b1812 0x1f122c8c5bf0c42)) (q (w 0xa843a046df872e 0x1bc62a9852b059a 0x1dbe123808713e1 0x31342bc8b370e75) (w 0x16fc63d86931796 0x4bc09987470a1a 0xee438d81330e8e 0x5dc56a45798aa2))) (q (q (w 0x98c18e83170972 0x98e3a687570e9e 0xd440ed8a85184d 0x16fc44f89490c42) (w 0x98c0978bcb0e6e 0x2fc112857916d2 0xc242a883b90a1a 0x12403442638266)) (q (w 0x280c0048cb3027a 0xd2c388877b039e 0x227c214841b1292 0x1d443cc873f025e) (w 0x1544184813304c6 0x106c3a542638772 0x29044f945518eae 0x12fc0a78637048a)))) (q (q (q (w 0x4bc54284770f52 0x188434986770a62 0xf8c1ef85bf0d82 0x2d41e983cf05da) (w 0x15443b383d90eb2 0x1d6405a83cb06fe 0xee413183d307b2 0x1dea2bcc1330612)) (q (w 0x15e43cac7990836 0x1d6405a83cb06fe 0xee413183d307b2 0xae414b42638612) (w 0x65c15c8bc68613 0x1c3420e87768773 0x1e9e59a82948af3 0x24c48447b58572))) (q (q (w 0x1cec36287768fd7 0x16460eb8590917f 0x1f2a473c12f0e8d 0x16441ef8a570a5a) (w 0x16460eb8c7d06a2 0x10c427884990fa9 0xf8c1ef84770806 0xf641e587588933)) (q (w 0x16443ae47d587a6 0x98c3a3871b0ae6 0x1f400445918266 0x1d1c0978590921b) (w 0xec43ac45918266 0x16462c88760928f 0xc224acc23d0385 0x170441a4961832e))))) (q (q (q (q (w 0x237402f8351082e 0x17062df8665113e 0x1f2c12f825b0dbd 0x3445f46df863a) (w 0xd4436f87770b82 0x2c5a2e0c89f069a 0x24c05a8aad0f5a 0x14341248c1291bb)) (q (w 0x1ea40a789f1048a 0xa74142496d88ee 0x16943f8806f1482 0x106441a86370862) (w 0x1ddc45f80e9001a 0xf3c176896d0e76 0xf7c1f1875911ba 0x1c2e083d307b2))) (q (q (w 0x16fc3548621005e 0x162c2de87e50b76 0x1d722e0c6c10cee 0x227c1a683510dbe) (w 0x1bec21d88f2931b 0xcb41b1837f0dee 0x2424208840f0642 0x1a1404980b5155a)) (q (w 0x25b2479c6bf0d36 0x15cc47983cf05da 0x16fc3548621000e 0xf9c1e986c10cee) (w 0x26343ae83d90eb2 0x4cc3a385730b82 0x12d22e0c961036a 0x98a25ac4e30336)))) (q (q (q (w 0x25b22e0c5910b82 0x1b0431086a90cee 0x10743a549618b7e 0x3e4078896d8e0a) (w 0xd341a886de931b 0x2b8c3bc46df913e 0x53c24c87d9119a 0xd8c17687a91252)) (q (w 0x1fac63b83cb079e 0x19dc36f83d307b2 0x1f9436086930cba 0x3e44c685790b7e) (w 0x35c2b9813301e2 0xf3c17689608933 0xf4c1ec87590fd6 0x12643a3875d0dbe))) (q (q (w 0x164413185730266 0x12662e080d7000e 0x1f541e784690edd 0x1d6400480b7149e) (w 0x1d1c36f83d307b2 0x11a63ae86c10cee 0x126413181330f6a 0x664105829884c7)) (q (w 0x170636f896c8b23 0x20d400685c50159 0xf2c3b484191212 0xf641f383df07c6) (w 0x15e411285c107a6 0x1b406b80f701da 0x1264004808500fa 0x126423482630266)))))))))) (q (q (q (q (q (w 0x4bc4d540ad8266 0x11a6097874c84c7 0x239a24cc2bb0f4d 0x2b605685798266) (w 0x18dc2e1835300bd 0x3405085b30b56 0x2a2c34887c880bf 0x17062df862104c2)) (q (w 0x1841a98ccb05a1 0x1d82030c5bf0c42 0x3449d40ad815a 0x2b43b245c3829a) (w 0x17161078a22815b 0x2322348c6e30e29 0x43a36fc07d0106 0xe645c243a38746))) (q (q (w 0x18ba3b7c38b05ce 0x297c05380a105de 0x106c5a747a994ba 0x33e0a480ce8f6b) (w 0x24ee20d87dd0ecd 0x1bb24b0c2b7021d 0x1d6a424c3e71092 0x2b44590493b9276)) (q (w 0x224c6c0090416 0x14bc2fe498f90ea 0x1b450a85170606 0x2421d836b075e) (w 0x30343ba879d0f16 0x227c20d84170832 0x1b0434e87e50cb2 0x29123dac2250f6a)))) (q (q (q (w 0x12643da499986d6 0x24ec4c78279131a 0x2b45bf80ad124a 0x16462c880088933) (w 0x1efc20c8b250f39 0x12623dac41b0f92 0x11f43d544998d5e 0x23ac542855704be)) (q (w 0x188436087b10a56 0x2b443c0498d8b7e 0x263c3b483d9131a 0x243bb820b0e3a) (w 0x1df4099874b1276 0x11f42fe471d8932 0x2a1421085570a26 0x2c343c045fd8a56))) (q (q (w 0x9e411283370bfa 0x1a743d8843b00da 0x1a142df86210d82 0x1e6a036c7770d7e) (w 0xf6458b876918e2 0x19dc34e806d07a6 0x16443bc843b0d82 0x1ddc056877d0e3a)) (q (w 0x4cc3a5893b0012 0x984633406d8932 0x2a6c188829b0de6 0x1d2c004806d16fe) (w 0x2b4099893b0932 0x10ec29d8b4280db 0x1d5c3c5825b04be 0x1d143ce87b5181a))))) (q (q (q (q (w 0x106420d86bf0d0a 0x12662dd8d048623 0xc3a2fec6c50e69 0x1e6e55f871d8126) (w 0x1e6a3dac093117d 0xd923cdc06d000e 0xecc1d882f30606 0x2ac245fca5d0f0e)) (q (w 0x2494056476f8ede 0x106402f88be9277 0x1f9444f8659082e 0x1d641ec81b5005e) (w 0x1b1432386ea917f 0x1ec404980b50bfa 0xd2c2df86210d82 0x137c003876f113e))) (q (q (w 0x23743b745fd917e 0x1c3f285bb0bfa 0x4cc056806d117e 0x106403045fd8f36) (w 0x227c3ab86e5082e 0x441b240618836 0x1d641d983b10606 0x191e491874e86cb)) (q (w 0x1c6c3ac850d0511 0x24e43c9479b8eba 0xa6c1ff8ad2917f 0xffe0c0809d1232) (w 0x2d446481f3117d 0x105c3ab85c10dfe 0xffc3af49238832 0x1c7446481f31357)))) (w 0x16f420d87371246 0x1c6c35f86850b16 0x38ec13300da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(10,103375185313602399407587400),(13,14966702233),(15,1094477526137757831),(30,6494024117452704669832),(31,9187577560622870315190),(37,106115154051119),(41,7563885732483294199953),(47,26297235994455922100592650),(48,623979813552411981256759902240),(54,337598327793684502478847123884353027776544),(64,116009685147786),(68,63475173277808086433841299),(70,106115422748817),(75,1841985993033531402),(78,4722848401019082522671),(86,74962256289212361784475776),(97,55919313131750608245760140),(98,828762948696744074),(102,4464621008333423632416),(103,534848131166699065170480726152),(104,67405547493827958780666004),(117,282277532887434866873424109578),(125,102265051635847),(127,119859250954395),(128,3383607),(131,562989540202487848),(153,1117014766332076160),(156,15772164271),(157,35737819283481),(162,14564253847),(166,27112407080),(170,13208413748962376736809),(173,3800263492205931544586),(176,747746613329252432615714406440),(186,891425031574052344718489616454),(193,32340684347767820887670790),(195,2140029501773875068934),(196,67963150245879735727764342486233129006),(212,2064602),(219,6369444173129812637842476311650351),(230,130854434496678),(260,100066028134454),(270,921139219441970303187357958226),(285,126457193283751),(305,12886179873),(324,38690090853200959778775087),(339,106115490054319),(342,4575067281746565595164),(361,8855491099955487432747),(362,139101174235281),(365,1004403330808021039),(368,1468229558783762438),(369,216059672625224),(382,8781690634858845749382),(388,139100771664026),(391,981886981938348054),(392,23021349496673258332026098861180327026763250729007),(394,7505115550093248009750285254524978),(395,28455182449),(396,15906709713),(398,4722911480553876947000),(401,1558304301049856011),(408,599233709365912283561411625098),(411,199018786078797),(419,129205167063215),(423,15973343271),(428,132505379938449),(429,2064475),(430,38689500507848803262783530),(431,14295900304),(432,72544256994954726490636428),(434,846815667760253273409516126218),(438,3473536),(441,34457559077345613054541842),(445,999917329071677587),(451,8966135553199758000274),(458,7627107077052457967525339045756980),(465,9039863966202940571788),(466,9335146994218279608473),(476,9335146978823103701131),(479,4237642504136466491769222900821201007961079848),(482,75264155666690047064072345),(494,113643749955257344492765209),(503,119311441690777),(506,16913260759),(508,10552519480646496944150),(510,576510785921220633),(511,896345057723554362383778857007),(515,968389381894357081),(521,120410080493651),(531,324275117297377286),(543,222109000056931),(551,1094496769940316362),(558,71939683490265104851001514),(559,7505387898412310103546520790720615),(561,2332699959924212464562009437978630),(564,126456722931745),(572,138554572144669),(578,4427691511731091570728),(579,891425031574052344718489354278),(585,74962293218737005958660296),(586,9150666055327894225062),(588,1932164099391881238),(590,1121530463808970936),(596,15906463915),(598,130857656139978),(602,1058470171944280203),(607,1657393389933232205),(608,4132561623149539917864),(612,1085496717980950733),(631,38690090848689112069111840),(638,1071959527598186635),(640,1085498367919333575),(642,8892402627796626964589),(644,777460801270952862130995806248),(664,126458467950694),(669,4575296993366718709800),(670,921139219441970303187357696050),(675,1117027414004564156),(677,9298262528114126676103),(680,138553096405056),(685,9150639005139001606187),(687,1080981568514555993),(695,1121523865060548665),(699,12550643851),(700,1117014765660536865),(708,139104597409949),(709,3539072),(712,71031291808897980798419078),(722,213856219643910),(723,13651153631026661179442),(724,216055242899462),(725,218254266155014),(726,26038665256),(727,4206118886174890459154),(728,222652312666118),(729,224851335921670),(730,27447951400),(731,3449143),(732,309519165923712737481087778833),(733,3514655),(734,3547451),(735,3383424),(736,21270102359162943378797382745926664217),(737,234210822807805970),(738,1094498968963309715),(739,118477903405421912725274630),(740,27202970889757340920266758),(741,103366643630219),(742,3383583),(743,14631256091),(745,1121530462063755417),(746,9150666051479267631279),(747,26374209576),(748,777458383419313630123598921768),(749,26911080488),(750,7504798598752878648182125481050152),(751,3187015),(752,1004405532986228875),(753,19797540904),(756,20065976360),(758,1071957328373563527),(759,4612203994514123972650),(760,3383599),(761,3481903),(762,3547439),(763,4206100871776380977170),(764,1414163272303001629),(766,22655974081894685503722084730006551909113986244640),(767,130854434496657),(768,1786012),(769,120407060603014),(770,1139543212648317098),(772,3547447),(774,1071962825998852256),(776,601707171445247327774319198361),(777,3416379),(779,1693419988129865753),(781,623997043402050974995499638963),(783,136355885244595),(789,3547457),(790,999917878962176135),(791,3099395317538511470598),(792,3219787),(793,218258695880776),(794,222656742391880),(795,224306009833544),(796,3318087),(798,3318091),(799,3763460089243790032902),(800,3187019),(801,3318099),(803,4929204947660933127035721085354031),(806,3187027),(808,126455515504777),(810,3383639),(811,3449175),(812,3514711),(814,3514715),(815,4575197900431021375516),(817,96718788228419618752167965),(819,4464634540574997348384),(821,38689795660251537076518944),(822,589312353927108400713109340186),(824,9003105606939157643476),(827,3449191),(828,3481959),(833,3383659),(834,3416427),(835,3481963),(840,136354072854648),(842,576527280542244920),(843,563012083009781840),(844,1099011914909311159),(845,3416435),(846,3449203),(851,1035943925054292115),(853,193519952724033),(854,7084252354570109820987),(855,133603213631642),(856,12550815898),(858,576529479565672508),(859,576509136654090262),(861,576496490458251296),(862,1085473625417654417),(863,3408000),(864,3440768),(865,1657386792527913033),(866,576510784042172438),(867,14161502355),(868,193521630511121),(870,85770296107069),(875,1414234198319259698),(879,8486326528306117238918),(881,136354072559645),(888,53174028635073103473015026351792988192),(892,1135026965415420043),(910,12455204430960138685800623439127278569659982138321202896896032),(911,963856092365529116),(915,1117010367546597430),(951,599232500440088165882096926854),(953,8191340775807120760979),(970,138554573013104),(973,73450730007728615116972123),(976,1094495120471548102),(977,2629919),(978,1117019161626460249),(979,6936818045460759527558),(980,6936868841791104481315904727646218),(981,316950431645544216716296650784),(982,1288079525166710806),(983,86447346669393527330840598),(984,3449209),(985,3088705),(986,69521278246009867319689248),(987,1094503917571219657),(988,13872496542763753201752),(989,1035947773545725979),(990,4722762843619466625046),(991,576527280542253112),(992,70374650413088),(993,1080990364070625361),(994,378344154973241384),(995,4722884455657577693222),(996,576527279736946744),(997,544999334170386520),(998,100617260548153),(999,576522881690370096),(1000,224308023312483),(1001,3547423),(1002,999914576064487513),(1003,4575283480918569156648),(1004,129205167055014),(1005,11142297321521979711530),(1006,139100771532939),(1007,828762948495417479),(1008,11806425149669892284448),(1009,299615645461891771488432029721),(1010,3506304),(1011,2547840),(1012,8855139778499468304443),(1013,83021718093850),(1014,8486331036854822027398),(1015,911162559004888571988586995760),(1016,124523824041323385426673696),(1017,1094477525801844870),(1018,11437526296992653131814),(1019,623996742166801316111747072139),(1020,1080995317913796655),(1021,5111781311528574055189794104475704),(1022,126457864577158),(1023,16174768303),(1024,16175161519),(1025,1094495120471548039),(1026,16980541611),(1027,2629947),(1028,1139543212648366288),(1029,1044962122311065775),(1030,1121523864993988761),(1031,1139513522008596634),(1032,3514721),(1033,102814874558598),(1034,1004403334030155911),(1035,12953460783),(1036,16980123808),(1037,8781690611216795689130),(1038,2629943),(1039,777500098112332844367042019387),(1040,12483526683),(1041,2547999),(1042,130853696299147),(1043,139101174358176),(1044,1040432131183337622),(1045,2892119),(1046,3416445),(1047,4427506839406015479832),(1048,1121496924475826326),(1049,2064513),(1050,213310893555784),(1051,138555109376120),(1052,1139547611231617208),(1053,106115422945458),(1054,1139516821147631770),(1055,103366643826827),(1056,73450729886136376067539078),(1057,1139547611231699122),(1058,1094504467595583658),(1059,127005875372207),(1060,4125980906567833963561236635924284786095104064),(1061,120409073868934),(1062,128650578813027),(1063,103366643605651),(1064,127005875364010),(1065,8929260079443331440723),(1066,1134992872366907451),(1067,12886147105),(1068,9150670558927857172656),(1069,1035930179346415643),(1070,16644964481),(1071,842274297670213779),(1072,8892402627797231239344),(1073,3481969),(1074,130857655943357),(1075,4722659247634904252433),(1076,130853629116465),(1077,8080516165936191045776),(1078,8486484158686758821927),(1079,130854434504879),(1080,16040878255),(1081,234209172063862790),(1082,69521167570066619963170950),(1083,1071985919098314891),(1084,9150639008432972570679),(1085,1116998270905163831),(1086,316932297315501115712523730970),(1087,9187564043226314096814),(1088,16980476021),(1089,130853629116459),(1090,1278043),(1091,16980541501),(1092,792358094423645468038170869792),(1093,139104597450987),(1094,136355885498585),(1095,13651730088480027197522),(1096,16644243545),(1097,130857789939882),(1098,132506923581615),(1099,15973458095),(1100,139104194756783),(1101,1139547061408899277),(1102,11585073225236054728730),(1103,66526359715872),(1104,1103514963975757970),(1105,13355960682153647882282),(1106,16980082797),(1107,562985691509047338),(1108,138553096323126),(1109,139104060186781),(1110,138546586230899),(1111,139104597057723),(1112,13577871088677286715472),(1113,102816283836459),(1114,132506923581627),(1115,13577366650333239574576),(1116,999917328870465671),(1117,1071953480082743435),(1118,13577348635934797389872),(1119,777502515631489257156259495983),(1120,9298280542513911234761),(1121,8634112159971199967296),(1122,122607359090854),(1123,824256600088977543),(1124,8486326530506415587462),(1125,2176963526717463412742),(1126,1094477526070509718),(1127,7261870236196289693586831184281622),(1128,8523395679382683443335),(1129,106115422830746),(1130,16980475965),(1131,1139543212648243404),(1132,1747432393373311016),(1133,11879514145),(1134,5801383230798253396584395101118496),(1135,8966117539351138853014),(1136,1094496769940299930),(1137,999917328870744214),(1138,118209782145162),(1139,1572897),(1140,1094498968359362743),(1141,563016481593032760),(1142,1053964373293940940),(1143,2072820),(1144,4722875425365424463904),(1145,185595912679170968202739366810712823208159615366987800),(1146,13873055053439984148568),(1147,13356005721448725102666),(1148,869298094524833945),(1149,136905372786896),(1150,8965941876972687024262),(1151,1288061931168702486),(1152,477423346976440326),(1153,9335124487216131956941),(1154,96718234826095207838384153),(1155,576491542320398358),(1156,70370891874326),(1157,3209985700644520198170),(1158,85222285721734),(1159,3910943956098701656074),(1160,869297544769020057),(1161,1139516820946133145),(1162,576509136654090295),(1163,1396163716999209010),(1164,576493191252230170),(1165,1950088878576943126),(1166,8486502191785355919560),(1167,109413756493959),(1168,1035929081647349934),(1170,16175161566),(1171,1288077325875019802),(1172,13208413754460270772294),(1173,15772475614),(1174,16980582643),(1175,16913399937),(1176,74962256325246109491986630),(1177,9187573055923462799573),(1178,139104933011692),(1179,1058467972921311437),(1180,11585037213481465954351),(1181,74962071821771624688959616),(1182,9298280542513844240568),(1183,9298276039463033012434),(1184,576493741612089370),(1185,869297544366366874),(1186,134156727574675),(1187,1540348726211133462),(1188,562985691509030944),(1189,544971292731113504),(1190,116560246309013),(1191,563012083009585200),(1192,34456525915544701768908806),(1193,626472622171621152804904214728),(1194,133605831123122),(1195,16175128798),(1196,6752314572079763898519),(1197,157234122432534),(1198,1040432681274515591),(1199,576496490189815840),(1200,842259452317040780),(1201,16980222140),(1202,100615380738099),(1203,139104060186811),(1204,122060488786003),(1205,122060488204315),(1206,119859653607488),(1207,106115489857593),(1208,576496490458316832),(1209,139104597008541),(1210,138553901924454),(1211,851250702679736352),(1212,1666466560019808338),(1213,837755298705260571),(1214,37783101318056363772248104),(1215,106115422879904),(1216,132504104689824),(1217,139104932692168),(1218,1139547610761756872),(1219,1288114711418036256),(1220,207175479537516550),(1221,316946806048744554688024018976),(1222,2596457950851484417732603170644000),(1223,69521167570066619963097222),(1224,16980467869),(1225,1085498367919390909),(1226,136905372786877),(1227,1639378441600868427),(1228,111829881547431942942285874),(1229,73148203422957272563351750),(1230,1085494518957662409),(1231,1666456664482406450),(1232,1085473625686147217),(1233,9187550532427432255689),(1234,1085498367919333552),(1235,1094505567107211466),(1236,797207507151323168),(1237,896345061634358681602378580015),(1238,1139544311555875029),(1239,8191327264457341984921),(1240,131957099831405),(1241,9150404801458388541468),(1242,869298093920854161),(1243,916177787583101432530488442964),(1244,15973703895),(1245,10470228001),(1246,8892371099301170544844),(1247,139104396075234),(1248,224854221987880),(1250,1058466323049701515),(1251,133606435250378),(1252,1071983720075436198),(1253,1139516821147566234),(1254,8523395679932774801543),(1255,76473450479736795956920521),(1256,10551947485560669921312),(1257,119857237680263),(1258,8929224051203585507530),(1259,132506923581610),(1260,1135043455740772441),(1261,73148535482366097423524041),(1262,1666466566462398514),(1264,122060488785995),(1265,73148646162831089302405324),(1266,34155253799430815851380785),(1267,13651113095329265180691),(1268,1121502422705299632),(1269,936852638154358929),(1270,8781695141208057626798),(1271,139104597450957),(1272,8929061901822569136274),(1275,136903762043084),(1276,136903761952921),(1277,1121502421899804825),(1278,1121523865061171353),(1279,96718788498638895130804256),(1280,616563963221529386191005606041),(1281,1094496769939841171),(1282,11806479192865622065184),(1283,27381440584),(1284,5050894465311299362994449282572462),(1285,16980476091),(1286,16980467899),(1287,136343804387383),(1288,1089974476467519658),(1289,1090000867967975594),(1290,576524531696156754),(1291,4722888963655520280658),(1293,972895730300797011),(1294,85220741349398),(1295,16980222109),(1296,1094503914685292727),(1298,109412029908191688335450154),(1299,1288059731944095769),(1300,1067475172176052429),(1301,9335174031209609765079),(1302,1094478076094898330),(1303,1842040971433844776),(1304,792721505884709000),(1305,139104597450940),(1306,106115422945456),(1307,9335174029561080512725),(1309,284752506234715910802440798214),(1312,1842034374364004401),(1313,16980541633),(1316,1121502422705299616),(1317,106115489857681),(1318,8966176086144348250251),(1320,1121529913046376658),(1321,1085498366040219808),(1322,1666430276136091730),(1323,316950131222090942203143323680),(1324,1089990971155439762),(1325,74962256325246109492125894),(1326,12618090910408166268950),(1327,12618090910408166268998),(1328,138551351279680),(1329,16980476097),(1330,16980517057),(1331,576493741612023834),(1332,1950089428668301334),(1333,819746951604134034),(1334,139104597016753),(1335,138554908754137),(1336,3910970980995000762378),(1337,138550680191030),(1338,851283146124779574),(1339,846779546028163211),(1340,1116992773347090489),(1341,130853696299051),(1342,106114617417881),(1343,37783396483989687744757812),(1344,4206100871776380977179),(1345,224854087524358),(1346,11806479223652350337056),(1347,1747432393037717551),(1348,136351656190009),(1349,96718788228419618550841369),(1350,1819489987075645487),(1351,986394433816969373),(1352,9298276039463033053394),(1353,132502896590993),(1354,1094503917571219669),(1355,15973343398),(1356,12953297041),(1358,3506241),(1359,16980082865),(1360,2072753),(1361,8966176092743431536844),(1362,103366643802259),(1363,8191327264457341853834),(1364,130857789948079),(1365,1117025214578606255),(1367,8966135548799832473746),(1368,8486502191235264069766),(1369,69521425968616430548181126),(1370,1094498968963571890),(1371,73450582456316567458594962),(1372,1040432681274695830),(1373,71939609680754869359984774),(1374,1040449725651321031),(1375,599232499111764944048062873734),(1376,1878064824006098994),(1377,576487143736950822),(1378,11437499272096421175334),(1379,132504104689848),(1380,896335691906120106228134535266),(1381,1049460773398061206),(1382,132506923581642),(1387,106114617442461),(1388,11585118260682304167978),(1389,10469515297),(1390,224306479595592),(1391,8634058074443668545626),(1392,999919526350135379),(1394,13651113095330943262770),(1395,1135043461848514738),(1396,9335174031210683621558),(1397,13577366650333306880080),(1398,1179695),(1399,936845488912662575),(1400,75264635363083714307678375),(1401,1540279456911474743),(1402,12886081569),(1403,1080966175620202523),(1404,1085464278964977830),(1405,1425552),(1406,130854434496666),(1407,1116998273120755879),(1408,105560699969583),(1409,13577668391508340703279),(1410,8966189605742276296870),(1411,1139543759182545066),(1412,119859250946183),(1413,139104865640627),(1414,1139547061341700271),(1415,1139541563380875451),(1416,139103993348271),(1418,16912711771),(1420,106115489947808),(1421,73450730043779953600913542),(1422,968374537145409671),(1423,1089998668676251814),(1424,16913219740),(1425,138554706436213),(1428,8486484144393913065499),(1429,16175194339),(1430,1139547611231781052),(1431,8486321992267675230262),(1432,35737886392352),(1433,130307094601894),(1434,842273747645841542),(1436,14967038108),(1437,1139516821147680944),(1438,1121528814205984944),(1439,106115154428032),(1440,999919527893885085),(1441,13355929156955920621615),(1442,616566079173800141666003640499),(1443,1121502422638190768),(1444,16913465473),(1445,1121502422369714342),(1446,138550948626490),(1447,1135024762164027481),(1448,134704335896755),(1449,132507124957359),(1451,14362026009),(1452,14362542169),(1453,15503966383),(1454,8597218688323234226386),(1455,139101174431920),(1456,139101174431919),(1457,1071962826535731375),(1458,1089973376754573478),(1459,96768768655403),(1460,15772401839),(1461,130857655730351),(1462,129204428857483),(1463,1044952773643403353),(1464,1135029165982187674),(1465,139104530301141),(1466,9150454358104572559512),(1467,138548935098401),(1468,73146875099735434166681735),(1469,13208386729564038815782),(1470,9150454358654328373400),(1471,16175055023),(1472,130853696299047),(1473,119860794843274),(1475,74962293209700666021634215),(1476,1094498966211616915),(1477,75264635363083714307678358),(1478,9298276032309361516649),(1479,6936839127603273488371326264623110),(1480,14966014038),(1482,9150639029324163661929),(1484,9298249001915302977622),(1486,981870491076845706),(1487,128103306305670),(1488,1121528811319943351),(1489,106115221545120),(1490,968375087236792473),(1491,9298276039463032807607),(1492,16980517052),(1493,1139547061408899260),(1494,16980074674),(1497,106115422945455),(1498,138554908754131),(1499,9298249016208954138736),(1500,1117015313335664729),(1501,113643749955257346237980728),(1502,1099011914909573335),(1504,999919527357014173),(1506,102815746990234),(1507,1094478076094898346),(1508,842270998262898835),(1510,102816283967549),(1511,9298262511619103187123),(1512,1058470170803429546),(1513,1071985919098495146),(1514,999919527893614667),(1515,7121285486749288890539),(1516,1135044011537268920),(1517,11437499272096421175318),(1519,14967038042),(1520,126456051392551),(1521,119857236893723),(1522,139104395731128),(1523,1085484072456224913),(1524,1089974476467519531),(1525,1630433370859986986),(1526,9150620988537844391975),(1527,133605361377434),(1528,1396163716999208998),(1529,234210822807764998),(1530,747731501535123798469728419846),(1531,869298093987987513),(1532,96718788444595699669393440),(1533,11437247068317056942099),(1534,222109201014823),(1536,109412398870107956040917039),(1538,1094478076094898315),(1539,27180113992),(1541,500916249596007452945182698311704115634225),(1543,91284894117785883143168038),(1544,297140974715081595626671513649),(1547,837770698042949747),(1548,224858248519735),(1550,1914089222441812010),(1551,562989537047953414),(1552,37783396483989686670753832),(1553,4464490409992684773431),(1555,68724309000232),(1556,213858971246598),(1557,563012083009732650),(1558,1099011914909302966),(1560,8892402629995449114800),(1561,130853629149233),(1562,1396207697397170198),(1563,96768768688167),(1564,213858702778378),(1565,34155253821948813988233265),(1567,1085464278963937319),(1568,35738154827808),(1569,1067456476317171860),(1570,837769592356388891),(1571,139104933011644),(1572,4722884429816101527578),(1573,13872496542763753201720),(1574,4612194960923368480800),(1576,11437526291494759424041),(1577,1396146124410372123),(1578,265740968001757190),(1579,38690238179429178918953002),(1580,8276139231400080858977336694308914),(1581,1000367381845531653392973578280),(1582,27179474962),(1583,1071985919098593450),(1584,139104530112700),(1585,100616455241785),(1586,28590456766482),(1587,4362567736),(1588,4612010313338176544815),(1589,129207582982319),(1590,138554572505200),(1591,851242456342454304),(1593,1139547061408899243),(1594,1612380482799722566),(1595,119861130002518),(1597,508942496047685664),(1599,576519582752784426),(1600,4722884455657577725994),(1601,292762566370123794),(1602,129208119910575),(1603,42041886293353041827052630464945414358),(1605,1396214294466838550),(1606,138555109884024),(1607,8357145077019869316712701733830688),(1608,134702188167317),(1609,16643727447),(1610,130853629149329),(1611,102815746990219),(1612,1278077),(1614,1139543759585239222),(1615,2064540),(1616,15972311079),(1617,7859033637662647066764),(1618,1121528814340046993),(1619,1135009920904814731),(1620,138551350747200),(1621,131951059927087),(1622,224306479661128),(1623,222657211916315),(1624,128102769434758),(1625,16107307089),(1626,12953460782),(1628,409873750411304978),(1629,1139543211104600252),(1630,837755301188075542),(1631,106113677860911),(1632,10470162465),(1634,1121523864994062489),(1635,16980517051),(1636,806214706070511642),(1638,16980517021),(1639,6937420966373134871370592548429897),(1640,4722848401019082498074),(1641,102265050841121),(1642,126454307201126),(1643,108203104088588605979025455),(1644,1966209),(1645,1121528813870317752),(1646,139104396075196),(1647,3210026233591258021926),(1648,869298093987930257),(1649,14967070806),(1650,1135043455740502105),(1651,1135024764043100249),(1653,10201727009),(1654,138554573144173),(1655,106115221397649),(1663,1053964373293940875),(1664,1288131758478589974),(1665,8191340772504559042694),(1666,1288149352677900310),(1667,16913014929),(1668,1135026965348057115),(1669,9298276039463570030770),(1673,9298212957725321977899),(1674,599232500034174211926862971030),(1675,9298248954636302745656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568941,get4 s2568941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c2de841b117d 0x23240f987371356 0x16ec2fe879b11ba 0x1c6c35f86850fca) (w 0x7cc1ff492380da 0x1e0c3da878b1192 0x248c20d871d0e76 0x1afc34285fd0f36)) (q (w 0xbaa1ffc06d0e36 0x1bc65c45fd92a6 0x162c2de88bf0d8a 0x17f426a85008e3b) (w 0x14061e983cf0ffa 0xffe0568b7f07fd 0xd2c44588f51011 0x17f6360889f0f62))) (q (q (w 0x2ac21ffc93b07fd 0x1ea23cdc0b70d4e 0x1d8c1b5875f0646 0x1d6420c84170cba) (w 0x523dac7e50cb2 0x297c18188350bbe 0x1d643da878710a6 0x105c21b87e50cb2)) (q (w 0x1e1e2df86650832 0xffc3c3879b0011 0xf3c68a87d48f0f 0xf4c1ec875911ba) (w 0x1b43f285bb0f0e 0x83c353852680db 0x1b422287878012 0x31cc302406d87fe)))) (q (q (q (w 0x1b649d806c87ff 0x1b60368b7f0159 0x31a2265c4cb1555 0x26344a48a8507c6) (w 0x333a3cdc5bf0c42 0x74454687ab0c86 0x1f044a48421150a 0x19642df862107b2)) (q (w 0xb1c1ae46438fca 0x12dc34a85571686 0xa6c2c185850a52 0x1a142df86a907b2) (w 0x2a021aec1810d7e 0x274143825b04be 0x1de40c0835d12e2 0x16f432187810bfa))) (q (q (w 0xf6428687390b16 0xd745bf871a86bb 0x1ddc3a582250eb2 0x16fc310888886bb) (w 0x25245428c688f6b 0xf8c2df86210ffb 0x1b6036875a9013 0x1812429c9250e9d)) (q (w 0x11420848898342 0x23d653b87a6917f 0x10a450a8ae10e09 0x1d343a7843b1247) (w 0xeba4a9c1330ea6 0x2d042ab8363089a 0x248c38286a90cb2 0x1d2421485bf0fca))))) (q (q (q (q (w 0x136c4dc87530a56 0x1d3403680ad12a6 0x248e09987530a56 0x24943a68a170e9d) (w 0x1bb405a83cb06c6 0xf4c1ec83e70e92 0x1d4c3ab852b1246 0x1dd2491c0ad0266)) (q (w 0xec43b58771131a 0x155c18587aa8eeb 0x74435487c11646 0x1884166825b0d76) (w 0xa5c14d87670b7e 0x10443638009008a 0x7223d5c71b081e 0x104402289539352))) (q (q (w 0x11d428249a989be 0x22ca282c5570af6 0x1e3c00484a10416 0x73c282852b0aea) (w 0xd2c35486b30d0a 0x1f042df86bf0d76 0x137c49184110642 0x1b447a829b015a)) (q (w 0x10ec3428ac88f1f 0x1e743c986bf0416 0x26a43c780090f16 0x2b43d588f50536) (w 0xa5a3c7c92300da 0x14123d3c7a7117e 0x1aa435981cf1646 0x1f042df86bb0696)))) (q (q (q (w 0x1e9c14d876709b6 0x248c03680ad0f1e 0x1e3e0cb89528a0b 0x2a1414d8c690d75) (w 0x18841f18b4f0f4e 0x14543b147a78b7e 0xd8c022829903e6 0x1b0434e840f0822)) (q (w 0x172c14d82cd0aa6 0x16fc31087a7131e 0x1414491806d0e36 0x10ec4b48a148aa7) (w 0x1dac3b88b990eda 0x2426f878e8b97 0x23d414d85cb0ee6 0x248c03680ad0aa6))) (q (q (w 0x141628283d907a6 0x16440cc832d17a1 0x1b422385050aa6 0x1a1422f874e8333) (w 0x1b0435f85fd0d3a 0x22282c74d0ea6 0x66420786c70fba 0xe04004419980da)) (q (w 0xebc19687590aa7 0x285421d844d0e9e 0x155c207841106c6 0x19642df86a90a56) (w 0x1d4c3ab88490fca 0x16463a686c10d3a 0x19643ba8093157d 0x172e1b1871b0fca)))))) (q (q (q (q (q (w 0x1bea2fec2611a2d 0x1bac37f86f50f36 0x172c55f80b50bfa 0x1c6c0368591000e) (w 0x1e4a2e5c1330332 0x17f64c68d131902 0x1b1e39d87fd0f15 0x17f43a086430f39)) (q (w 0x1d641d783030d8e 0x1f9432c86210f82 0xc842e585530b7e 0xfec207841106c6) (w 0x4cc0cc85910e36 0x26343b1455380da 0xebc3b383030d8e 0x188432c840f06c6))) (q (q (w 0x1d642df87e50f82 0xcb400443af8e36 0xebc20784110702 0x1b40cc85910aa6) (w 0x1e6c39e43af8266 0x1d02288c5110876 0x144436345539012 0x18841f186f10aa6)) (q (w 0x1446360869d0b7e 0x1e7468988a30f25 0x25a428845538f16 0x1a1420883210aa6) (w 0xcb456645118d7e 0x1d643b985110012 0x111c1d783d307b2 0x1b40cc85910e36)))) (q (q (q (w 0x2b45bf8133015a 0x73c4a48736875f 0x11626f80450392 0x1bd437d845f0ded) (w 0x24c05a894688bf 0x154e3538abe8a23 0xd8c130845f0a22 0x1b4282840f0f6a)) (q (w 0x1b0434e87e50cb2 0x111c1ff86bf0d0a 0x4cc0cc80ad075e 0x2d447987a4875f) (w 0xf4c3b98009157e 0xebc1ec83e70eb2 0x2b45bf806d0332 0xebe3fb80088333))) (q (q (w 0x1d9c3a386430e6d 0x117e38d875907f6 0x243b380450e8d 0x117c09980ad075e) (w 0x10441c2837f075e 0x6642868133081e 0x9243f6404580da 0x24c3a383af8f6a)) (q (w 0x1f9432c87590762 0x103c1b1813306fe 0x103c1bf875907b2 0x2dfc0368199008a) (w 0x1a45764045815a 0x3b4590406d828e 0x11437c80450012 0x1f5446e87588333))))) (q (q (q (q (w 0x26343c0445f87b2 0xc443a587770efa 0x1d6446e85528623 0x16ec18883d908be) (w 0x4cc0cc871b0fca 0x2b45bf80ad09d2 0xc46214870e8333 0x215453381811a26)) (q (w 0x327a282cb4d14c2 0x2154336451181e6 0x1c6c26f8b4d14c2 0x144400480ef0a0a) (w 0x4cc0cc884b01ae 0x66649d8045015a 0x1c4c38487a90e19 0x128a2a9c417083a))) (q (q (w 0x16ac0c18645064a 0x108c05380a100be 0x1c2c3b4843b1212 0x154c3bb877d0ef2) (w 0x1afc34287e50cb2 0x1dba02fc7c10676 0x96c02f84238fd6 0x3c44b687b504be)) (q (w 0x4cc00480d7005e 0x2202fc199008a 0x2b402f84db10ee 0x1ed202fc447008a) (w 0x3b4099896d0f9a 0x11402f808300fa 0x108c63b405f8332 0x11406b800901e2)))) (q (q (q (w 0x31da0ccc05f07b2 0x1f404280ed0796 0xf641e980450332 0x17e022884b00be) (w 0x2afa076c4df1191 0x1b7c5bf80d70fd6 0x2b45bf805f008a 0x2f1c15c8ae680bf)) (q (w 0x23a404280090082 0x111402f8045041a 0x666144878a8083 0x24c144c3af0c8d) (w 0x241c3802f06ca 0x106c222850d0332 0xd743e086570832 0x1d641ec871b0d82))) (q (q (w 0x14a43e686948333 0x20c03e80850a4a 0x2dfc3ac84450332 0x17c02280ad0266) (w 0x324121407d8082 0x4f40b680650222 0x1bfc3f5829b03e6 0x1704143891900c2)) (q (w 0x1d143c58d13082e 0x32a42de834b0076 0x1064004841b0a0a 0x1c6c06b858b0f82) (w 0x1fac14488c880c3 0x1d6c030871b01ae 0x17c09980450082 0x19638e874480c3))))))) (q (q (q (q (q (q (w 0x7cc30f88871281 0x2b422f80ed0e6e 0x1f4c46e841b00ca 0x11406b807d0b16) (w 0x1c6c3ad83df07c6 0x106c03285010082 0x1f4c22f88dd06f2 0x1d6c03e80ad0b16)) (q (w 0xf7c020871b00be 0x1e1a020c06107c6 0x111402f8041000e 0x2e22003c0ad16fe) (w 0x144400440418106 0x24c58580ec80c3 0x10c20683630762 0xf6436086570012))) (q (q (w 0x2b4022800700c2 0x340a030c7590b1e 0x1c020806106fe 0x24ec022805f088a) (w 0xa45f340078af2 0x12401e8ca300d2 0x28ea01ec1e91526 0x1c3b2404586de)) (q (w 0xb344b282848093 0x284a02fc6290c2a 0xa62030c19509a2 0x23c0874065832e) (w 0x20e1c1852680fb 0x9dc12240c9841e 0x66605b8ab281db 0x90e174834313a9)))) (q (q (q (w 0xa2619580f90821 0x15ea195cb5b0e35 0x1fd21aec17d179a 0x4dc365436582b2) (w 0x2af43d043af8262 0x1ee03d808e8847 0x1c8a22fc9690b4d 0x48c36544d190f6)) (q (w 0x4bc3a745018256 0x144603785f68a0b 0x47e382811f0dd9 0x84a292c1270dcd) (w 0x9b45d245538706 0x15a422d851e8af3 0x17060ef81ca8b23 0x14922a9c5530a41))) (q (q (w 0x53c01245258246 0x17de3f487508b97 0x1d9a08fc525023d 0x69428345258d9a) (w 0x5a405c88cc8bfb 0x187e09787348c2b 0x215a321c1ef15d9 0x26c424f46478036)) (q (w 0x11ca336c7670ebe 0x1a5627282fb02ce 0x1a9e3c281590e5d 0x1a22363cc3305a1) (w 0x29b45ba46cb8fa6 0x77c43746cd856a 0x4fc56b801a8dbf 0x16340e4801a8dcf))))) (q (q (q (q (w 0x1bc60318aec8dd7 0x2bea37bcb230ec9 0x71c57d41ef83de 0x1be644b89e8838f) (w 0x1bee08d87ad12f5 0x18da384c14f090d 0x1c6a389c3e107ca 0xb3c5fc81cf108e)) (q (w 0x19c02881468e3b 0x1a4c19f84f480cf 0x2b2c248433f869a 0x1db604a85b28e83) (w 0x70a0ccc42d0331 0x3d45e24771834e 0xe3c03a862e8ee7 0x18be0b981be871f))) (q (q (w 0x1aa3bac4d51325 0x2814261406780ce 0x5ec242406b8302 0x1de631781608987) (w 0xf3c2b883130921 0x1e1e00d83f104da 0x31e1d080c7011d 0x1ed21d0c1811231)) (q (w 0x69c2c2459d8b3a 0x2f223cdc4cf0f1f 0xa4419847a18416 0x58c59a42918416) (w 0x10ba3d2c2450482 0x168c3a347a781ee 0x7fc06d890a8f53 0x1ed632c8a5e8f57)))) (q (q (q (w 0x1e423e6c36b0805 0x29e426847d58876 0x1fa60ff823489a3 0x1fae26a89950b09) (w 0xfe61fc86fb0e71 0x1bee3d482cd12d9 0x28ca09bc13710cd 0x1bbc383813112ee)) (q (w 0x15b4124826d0b12 0x4dc36a413189aa 0x2254652871b026f 0x54c56147ed89b6) (w 0x128c19c853b03a2 0x1afc34281811686 0x1c1c1d7866282a7 0x1c6c26f8ca5199a))) (q (q (w 0x10ec28981f902a6 0x188434e87ed0ebe 0x13a42b985bf0d82 0xebc6638736875f) (w 0x151429f84470ec6 0xebe3ae81310a52 0x19dc5bf87091189 0x1cdc0a986c10e36)) (q (w 0x10ec5d481a70572 0x16d434089bf0ebe 0x153c1d7825d04b2 0x1d8c3ae84e90ae6) (w 0x1d1c098853f088e 0x2d920a9c7eb0f52 0x1b0433b8455029e 0x1b021d7c7630876)))))) (q (q (q (q (q (w 0x7cc3f6c5130d3a 0x10ec1d787ff1242 0x15c423a89bf0ebe 0x1d740a986ef04da) (w 0x14fc3b184470a52 0x1ea43f587470262 0xeb41e687588263 0x114c48382ed0126)) (q (w 0x15a42b684750492 0x14a41b186c10cee 0x1d740ff85130a2e 0x4c439286c10d3a) (w 0x160a0a9c7a90fd6 0x2fa424f43af8572 0x1a1450584b70afa 0x1ea40a987370d7e))) (q (q (w 0x1cdc1d787630262 0x84a0a9c76302a6 0x14840438a330572 0x4c6098853f0a3e) (w 0x4c43b1843b02a5 0x1fac3ae8497088a 0x4c44df875e8263 0xb342c4826282a7)) (q (w 0x14fc59682490536 0x131c0a984471072 0x16fc31081310ebe 0x4c63d487eb0e8e) (w 0x114a0a9c1d71315 0x2a243a3457d85de 0x257c43187ee8fd7 0x49c48447ef86da)))) (q (q (q (w 0x1ff60c88c948fef 0x19b22e0c58d0b81 0x26c434486b906ba 0x19641da435d8ece) (w 0x1ae63d487e48d13 0xa6c15b8adb0599 0x21262c68b449013 0x317a433cac10d7d)) (q (w 0x289a43bc58d0322 0x13fc22e488781ba 0x13fe12785ac88bb 0x163444ac5ff0035) (w 0x42604581089147 0x15a2459c2b3052d 0x6c1fb48bf88b6 0x2326138857087ef))) (q (q (w 0x164e25c85930d69 0x6ec11946b58a52 0x23ce0c6871a91bb 0x23c2043c0870429) (w 0x50c04648f18b42 0x5643f3822e91eb 0x16be10d85ae8fcf 0x121a491ca6f19b5)) (q (w 0x95c3df493b844e 0x248e491849c928f 0xa1a4a9c3590a15 0x1afc30989090b86) (w 0xf541eb8636850f 0x10dc4158a5c8b87 0x77435d482b87b6 0x259609186628d77))))) (q (q (q (q (w 0x1dc24bbc7a90d7d 0x94c39a4771832e 0x3a439f497b8e86 0x246c2c5477b8ef6) (w 0x2d24532885c9237 0x135442c498b8f52 0x263e0ff8918931b 0x27fa0dfc1d7037d)) (q (w 0x290240ecbdb103a 0xe341ba4993853a 0x14e21bac3b3076a 0x1acc150857b072e) (w 0xa742d6438d8b7e 0xed608c8c39050a 0x24244838c2911b1 0x162c2de88cb076a))) (q (q (w 0x8521dac2c50f52 0xa5c14a819f168e 0x14e604c86c4852b 0x1244173831b0c35) (w 0x2be218dc20d17b2 0x10ec3f6461b83c6 0xfde1de83f68fdb 0x2cd440a819f0bd9)) (q (w 0x2a7c03345ed8b1a 0x7ac59d48158572 0x26643ac4815902a 0x1d6c3b1875f0eba) (w 0x29240f5886a91b3 0x83415a8b3b052a 0x4a437a42958416 0x215c0f582de90d7)))) (q (q (q (w 0xe3a4ccc11d19d6 0x16c28b83b305de 0x1a1434d8657066e 0x1ea44bb86c11212) (w 0x1d9c5ac843b052a 0x2e443b1875d0ebe 0x2c04981f307f6 0x2e411c80b31332)) (q (w 0x2e4217820d166a 0x2e42174295966a 0xec24d5cb351353 0x16c32b85c900ea) (w 0x24245ac84290d82 0x26ac1fd8b911066 0x24c13c82950ae6 0x8e405989990016))) (q (q (w 0xec214acb350172 0x242432b805b08c6 0x118e2ca84290d82 0x2d642318b0f0ecd) (w 0x9e41fd8b910ec6 0x26642c6800b0126 0x2e422382390166 0x10bc14a8b35041a)) (q (w 0x1bd214acb350172 0xff63bb876b07fa 0x1bcc3b483db08c5 0x17b414a871a88c7) (w 0x26a43b98c9e852b 0x11cc2248195141a 0x8f4106858d052a 0x15b214acb350042)))))))) (q (q (q (q (q (q (q (w 0xe265da83890732 0x2664049892f1211 0x82c1c4840f01ae 0x2cd405980b9041a) (w 0x24221ccc2950472 0x35c1cc8ba10f52 0x82c1068389081e 0x2cc4cc80b90126)) (q (w 0xe6614a8239166a 0x2e8419887a91439 0x12942bf45c9924a 0x129620784111142) (w 0xa342c28c870b05 0x90c2c244a5894a 0x1234198828d1306 0x12943fc844908de))) (q (q (w 0x163c4cc83990b92 0x8f4049820b041a 0x8405c80b30472 0xec21cccb35052a) (w 0x11be360865712d2 0x70a252c1d7116d 0x8343ec81df0522 0x2cd405c823d0e36)) (q (w 0xcc2148c399052a 0x82c1068999143a 0xa5405c80b30126 0xa4438d87d90f52) (w 0x8e459a823d0732 0x106c231877c8523 0x339c52e439990ae 0x195c1cc879d0f02)))) (q (q (q (w 0x1d221ccc7a90d82 0x1d4c3a586ed1056 0x157c23a84f703ae 0x118e3d4843716de) (w 0x157e360869d11b1 0xd345c745c98f52 0x2d643ad875900b6 0x172449284630ec2)) (q (w 0x1f9443186571022 0x1ea41fe836d0d82 0x20541cc875887fb 0x83413c834b1966) (w 0x2e4059800b0126 0x1d6200cc2390032 0x1d6c3b186ef1056 0x2c1fe89570032))) (q (q (w 0xa4405989990f52 0x8e459a80b9052a 0x660f9820d0126 0x1f642c784e50abd) (w 0x7cc3d480190e36 0xa5459a80b9047a 0x70a00cc20d0522 0x12a148c1df17ae)) (q (w 0xa445d0871b19b2 0x6611c823d0032 0x29943d482631211 0x24c3ee80d701e2) (w 0x65c30d42918032 0x27dc4fc80bc852b 0x1b6036871a8733 0x1b405a838916e1))))) (q (q (q (q (w 0x13c5d0828d056e 0xfdc2c784fb09f2 0xa54247839905d2 0x82c00c8003047a) (w 0x8e4106829117b2 0x1b426b81b280db 0x13c1fb858f09f6 0xc105839905d2)) (q (w 0x64c247823d052a 0x8e4106829117b2 0x103c46c404f8032 0x25dc484869b01ae) (w 0x1ea404980bd0036 0x1b8457286da80db 0xa5c0d680630dba 0x242434d805901ae))) (q (q (w 0xb40a387a912ee 0x24c131806d016a 0x275c5d0871b091e 0x190c2b68529088e) (w 0x13c2b68bb5192e 0x64c001820b03e6 0xa44491871b17b2 0x6411c8295041a)) (q (w 0x2b94387402d847a 0x1b61d18bce809f 0x6ce11e87710031 0x70c0d98a9f0635) (w 0x65c11c823d10a2 0x65e38d802d0032 0x15842668b1f09cd 0xfdc2c785830b0a)))) (q (q (q (w 0xe640a282e505d2 0xc7c57741458006 0x136417581ab0362 0x15c418c856d0a8a) (w 0xb40cb81b5028a 0x834105823d0032 0x12a016c5850472 0x31c2b641458b3e)) (q (w 0x82c036810f021a 0xbf41e3847280db 0x329c14b40c78b1a 0x13403641938326) (w 0x8e400c819301e2 0x2c043b0402d805a 0x6c21680bc80db 0x15b43ee8bb4817b))) (q (q (w 0x2f4144840f0732 0x10743ad40bd8006 0xa3405e86008327 0x640cb81b5005a) (w 0x2f14106820b0472 0x66016828b051a 0x1702016c7a905b5 0x77c55440bd82ca)) (q (w 0x2d8a0cbc58d14c6 0x342a0d9c1df0b1a 0x7240b282370322 0x82e0ef858d0b82) (w 0x82c5c38ce50ff5 0x5940d2824904d2 0x225c2e081c905b2 0x65c3b28b490b1a)))))) (q (q (q (q (q (w 0x1be211cc71b03be 0x1fea144c1df0b1a 0x72410581a5170e 0x9241348bb90b82) (w 0x8e45a480bd0366 0x163414481970eca 0x1d9a05ec1df036a 0x1c6c025859517ca)) (q (w 0x32aa0cbc26b017a 0x24bc15f89e903d6 0x1c6c0258145032e 0x33241204145817a) (w 0x262c02541978126 0x2f605e871b028a 0x9c20a2ca651065 0x1504499849d07e6))) (q (q (w 0x130a0d9c4dd194a 0x139454b420b8616 0xc1c278423982ca 0x164c3af42698606) (w 0xa6c5b487610ece 0x14a40ef8b6105b2 0xa26099826b1716 0x25645a586b515e1)) (q (w 0xa6c0d08b690ebe 0x77c5b082d90ece 0x1d84144813304d6 0x12a099ccd9167e) (w 0x12e099871b028a 0x12a0a2c1971211 0x12e05e813316fe 0x91205ec4610921)))) (q (q (q (w 0xd6409b41338032 0x2f1c0d2819f0a16 0x12c3a3871b0f52 0x14842b1824912aa) (w 0x331c573826d0dde 0x2dfc10689211656 0x327a09bc58f12ae 0x4de6638137056e)) (q (w 0x8601180211199 0x65e3d081a1109d 0x1bb2135c84f0011 0x1884166875507ba) (w 0x1ea42e885cd0f62 0x21c423288408513 0x65c12386af0082 0x2a9a0cbc20d000a))) (q (q (w 0x28437787590196 0x48c08d8063012a 0xcc2f585ab15da 0x17342f881bf181e) (w 0x6b40d386210e0e 0x75c14d82cb056e 0x12ac3b08747178e 0x8ec001800b092e)) (q (w 0x1c6c0b684450ca2 0x12c3d4887108ca 0x53c2c7813704f2 0x83412382410492) (w 0x139a031c6af01ae 0xf3c1c3840b0966 0xae40d78ba70aca 0x23a43578197051e))))) (q (q (q (q (w 0x90429081690042 0x139a010c20d048e 0x163c0b480211442 0x2c82010c20d048e) (w 0x3c407c823b8572 0x4dc0108009180a 0x18c357858f032e 0x204c425823a8043)) (q (w 0x840e08163178e 0x163c10682470d5e 0x212c124801e8043 0x107c310875b1012) (w 0x1d9c091811b0b9a 0x35c3d487470e0e 0xae410682b70d62 0x7e01080930096))) (q (q (w 0x1ea43a387f70ddd 0x28b406b80930096 0x7c602826b0166 0x1fb43a9401f8042) (w 0x863d4874f0e9a 0x2722031c3d90f71 0x160a078c4e502ce 0x4cc11f41238a8a)) (q (w 0x1e344a986dc8267 0x103a09bc1d703aa 0x484369416786ee 0x113a090c5010e0a) (w 0x14fc28f41c1885a 0x4c653281308477 0x66211fc00510e9 0x165c4ff4199800a)))) (q (q (q (w 0x9ae2d08bf8848f 0xcfa003c59b000d 0x167c335428b8b3e 0xa462cb881c851f) (w 0x1c7214ac4dd08b9 0x168c27743198b42 0xf609e803c8637 0x4da0a9c5a102a5)) (q (w 0x1ea41674137839e 0x153c00342cf858a 0x59e2168166800f 0xf218ec5990639) (w 0x2d43c3403d81e6 0xc7e1f8880281e7 0x352032c0f900c9 0x4fc58c40d58292))) (q (q (w 0xe261a18584867f 0x2f21ccc1df0c19 0x10a438f40bd8626 0x1642189c7c119ce) (w 0x17f40e443a38a82 0xfce4d683f487bb 0x47e08e810b023d 0xfde37980990e51)) (q (w 0x4421fec099120d 0x3fe08180ff0076 0x2c82081c1430731 0x44621687f30aee) (w 0x63415c88930b09 0xbe452d83cc8817 0x163447782eb0a3a 0xf9c4a38724883f))))))) (q (q (q (q (q (q (w 0x147c29486ef0eca 0x107c17289310782 0x83405d858d10ba 0x4441f98cc70422) (w 0x147c2b083cc8223 0xedc28e856c889f 0x2aec36f8271089e 0x83405d858d08d6)) (q (w 0x8ec59040bb8422 0x1fcc2bb80bb0782 0x33a05dc42d0222 0x32442ff80cf8056) (w 0x27f43f983c70aee 0x16344d1801b08d6 0xac06a411187e2 0x16342bb85ff1922))) (q (q (w 0x158c004801b1766 0x268c108851f0222 0xae05d83f10b1a 0x15dc2ff894d019d) (w 0xac1e187f30dbe 0xfcc2c689a307e2 0x24fa015c0bb0036 0x52457f80d10816)) (q (w 0x17842ff86df129a 0x6c1f9858d0aee 0xae01580bb0fe6 0x1c1c06b805112c1) (w 0x16ec443811b15da 0x2643ad8c8b0c0e 0x1634239814f085a 0x1bbc10687250252)))) (q (q (q (w 0xbec10883f3011e 0xac34a801b0e36 0xac5d683f48057 0x10b442181a88057) (w 0x90400d82768177 0x308a067c04b1052 0x1d942ac8419082e 0x1b043d8875b0e4a)) (q (w 0x11d4180848b10ba 0x34426886fa81ab 0xd6413982630292 0xa6c3ba82bf0c56) (w 0x262c04885850b16 0xbac4988a1f09b2 0xf042c6846b01aa 0x2b9c1e180cf085a))) (q (q (w 0x14841c185290176 0xfd2048c3f30a4e 0x2440158b5111de 0x125411e841e8177) (w 0x33e2c684d509b2 0x1614068c2c31671 0x912067c53f019e 0x11b42398563078e)) (q (w 0x11842b840d58b1a 0x113c23541118776 0x35411e82370222 0x153206ac51f0b1a) (w 0x2441f980d5019e 0x71a067c0bb0a3e 0x1dd40d081a706b2 0x14fc26c84950b0a))))) (q (q (q (q (w 0xfcc2c689c905d6 0x5aa06ac0bb0a3e 0xbac2698585112e 0x136444c4111933a) (w 0x354088816b083e 0x147c1f9858d0a7e 0x33c557807f000a 0xae048802b0176)) (q (w 0xfd2048c58d152d 0x67c5e9402b8056 0x149a05dcc6b0b1a 0x47a067c3830422) (w 0x7ba06ac11d01fe 0x16345a9411183c6 0x52629c86ee823f 0x20e04780790105))) (q (q (w 0x33aa047c21912a1 0x24d442c416b8036 0xac2c684d50222 0xf9c3df411187ea) (w 0x7be24c86b8838f 0x51c37842118096 0x19440418b09021e 0x72400d871b02da)) (q (w 0x12c01583f30b1a 0x16140d581b1034a 0x5b621683f501a2 0x7240b6801b01d9) (w 0x6ac0d2804b0b1a 0xfd449680d10b0a 0x20c06a821081db 0x3440768093016a)))) (q (q (q (w 0xfd41f9804b0192 0x4bc3aa4083885a 0x3264bd8720816b 0x1cbc3a882530f2d) (w 0x1d745dd876481a3 0x14a43f5876101ab 0x217401586c10f62 0xfd40418c2d0a7e)) (q (w 0x1ec406a40ed8222 0x35642e87610d82 0x5b62c288b105b1 0x185c37789131109) (w 0x9243ad87250eca 0x1b043d880ed01aa 0x30b4294853f10ba 0xac21681110106))) (q (q (w 0x24b41fa408387ea 0x1bd43f386e881ab 0xff40e3873081db 0x14a43d484d101da) (w 0xae438d8a350b06 0x2eb40f9820d04ea 0x354205801b1542 0x163401583f50106)) (q (w 0x146c1d783f48057 0xd1419740838056 0xee0d8803b0962 0x51c635806915f5) (w 0xbfc2a683cd07e2 0xe0c17282e90a46 0x245c1832f173a 0x69c43289d30086)))))) (q (q (q (q (q (w 0xa4c01d82b1056e 0x10b42c681950886 0xac04186b1175a 0x10b45d68b208077) (w 0x218446440438106 0xa4c1af801b033e 0x122447d81b30ffe 0xd72034c58d132a)) (q (w 0xf34049811b0fa6 0x10e42b685290a32 0x1a0c33640d58f52 0xd241a584370cca) (w 0x9c406a83d313ee 0x6340d281a30036 0xccc14982fb02fa 0x10c2bb82b71026))) (q (q (w 0x35c21c87a900d2 0x20c5d6842d0d62 0x10e015803b088a 0x1a62b283b70a45) (w 0xde42468a9906c1 0x2514291856901fa 0x20fc19984450d62 0xa4c0d181a5085a)) (q (w 0x35641d80690562 0xf34238884f14d5 0x204c59040ed8b1a 0x158c07682fb0223) (w 0x2cf403480d50a32 0x6c14981a5033e 0x10c36f883b0562 0x2eb421686b10b1a)))) (q (q (q (w 0xac01d84450106 0xac458c82928087 0x215c44a8af480d3 0x1a62c6811d00d2) (w 0x148c1e6839f0a99 0x2e740e2838308ce 0xa4c15b81a701fa 0x10b42c6818d09fa)) (q (w 0x3563588bad0056 0x242439280990ddd 0x10c5a480d50036 0x2eb435880d700d2) (w 0xac01d84450106 0x10c30a81108087 0x20c5d6842d0d62 0xee015803b088a))) (q (q (w 0x5aa021c1490e6d 0x1a608e8a9915ae 0x1a44dd83990035 0xf32041c58d023a) (w 0x9d406582f90182 0x150c22282d905d6 0x133c26c81ab0a32 0x20642c28583188e)) (q (w 0xac02583f5057e 0x225c55485848183 0x32e550801b0b1a 0x91a06ac24b1481) (w 0x32c0d440ed84a6 0x10c39240cb885a 0x32c3d488570eb6 0x10e216803b0182))))) (q (q (q (q (w 0x24c42b842d03dd 0x9dc477851b0482 0x106c37f40fd925a 0x2f7c07e835a8223) (w 0x6c0b2809081fb 0x5260f08b6c828f 0x11141fa84cf1131 0x10c07e801b028e)) (q (w 0xac2c6803b0182 0x1d9444887e28057 0xee3ae87610dde 0x215438182ab0e89) (w 0x30607f810a8087 0x1caa07ecced09e5 0x243420740ff8152 0xdfc316832d0796))) (q (q (w 0x31d2085c02b0382 0x2bcc392416b88ea 0xf644018758833f 0x9c51841a387a6) (w 0x71e25c8aea8363 0x1ce406e80e90e05 0xa7c3a341ef97c6 0x2a439242118e0e)) (q (w 0x1ca2138c909047b 0x75c27a4273988a 0x141c14a84ae84ef 0x2c6a14ac58d0a06) (w 0x2302155c0050056 0x92c27f42e98a1a 0xbfe0518bfa85f3 0xcbe0bd817308a9)))) (q (q (q (w 0xf2a199c4430081 0xd16015837907d6 0xd2639e843b0e75 0x1f021aecb2f0e59) (w 0x1c9c3e0435f87b2 0x1f2a1b0c7591216 0x242c39787310e4e 0x21743ac83610f86)) (q (w 0x7cc109829701ae 0x6043ed42138492 0xde644d88d686c3 0xbaa1c1c4e11609) (w 0x100a1ccca950f6e 0x2de21d7c36b01d2 0x75c14743b7800a 0xe1c04286ae851f))) (q (q (w 0x186a1c3c20d11d2 0x227a1ddc163031a 0x18b21e0c1d70fde 0x18ac64743c39522) (w 0xefa1e3c65b0caa 0xefe12d825f0aaa 0x15ea1e6c0b3076d 0x86462d43e79382)) (q (w 0x301c1f384b914fe 0x155c0bd8481140e 0x1aa4210852b0f96 0x1b0434e85bf0d66) (w 0x3064380417b8b32 0x281c1df87050096 0x1a4c359817b07c6 0x108429585990b7e))))))))) (q (q (q (q (q (q (q (q (w 0xf9e475871482f7 0x169c118807106e1 0x16d4025821b0e02 0x10f42c98a2f0e0a) (w 0x1b04304869d136e 0x15645dd84830b16 0x19cc32685bf0d52 0xf8c5038c07106a)) (q (w 0x10940bd83e707b2 0x15cc2cc8b150842 0x10fa0bdc7150a56 0x6043ed83e798ba) (w 0xfac0e98c6487d7 0x154c11d43eb9802 0x22fc1e4423b8a7e 0xbac1d183c887e7))) (q (q (w 0xe321fac02b13ee 0x199a1c6ca410d4a 0xff627584ed1842 0x172a205ca8b18a9) (w 0x3d44a1441f85da 0x113e14d896e887f 0x11760e8825d12bd 0x38c48480710805)) (q (w 0x1f5a201c7e50cba 0x12a42c2433d867a 0x11963b6871288c7 0x28bc2c9822112e1) (w 0x59400344679482 0x11b60e5846b82c6 0x24244b8827d120d 0x1d1a238c2c50f52)))) (q (q (q (w 0x59454b44738096 0x12c11c87188903 0x124606f87048917 0x145a24cc9e111ed) (w 0x169431981fb06d2 0x131429d868b0d1a 0xd4008817909d6 0x19e45bd8ac3060e)) (q (w 0xce435f869b06da 0x1b320fdc43b18fe 0xdfc40f43698096 0x164a24ec7630a52) (w 0x137c38d44a98a56 0x77409589488957 0x2b1461f82828963 0x12ce0ff86090b7a))) (q (q (w 0x20d21c1c3830ec5 0x315a262c4170832 0x7f41f544d18302 0x17d434381ff03ea) (w 0xfae2c5836d09a2 0x219a269cab50ec5 0x135e0ff898f12d6 0x139e08e88db05b9)) (q (w 0x84a277c51d115d 0x23d4277851f0a52 0x2a941498c4704ea 0x139426f8871031a) (w 0xb7408e82d90096 0x84e0ef86df056a 0x12c109818d160d 0x13be0258c9c8427))))) (q (q (q (q (w 0x259c62381ab16f9 0x206227cc2b50096 0x13e4109871b197e 0x12c392421389de) (w 0x13e62cd843689df 0x13ee4198a650f51 0x1d8a27ecae70ec5 0x232c14144ff8a4e)) (q (w 0x10e428784fe8a03 0x13ec66c450f86c6 0xa8c0fc828489f7 0x146e21689248547) (w 0x1c5228ecc470ec5 0x30b43b1451f81b6 0x148e27d858a8a43 0x1d42155c2ab0ec5))) (q (q (w 0x14ee3ab874f0952 0x47442b8ad71375 0x15562c686de8aa7 0x16342aa85ff15e9) (w 0x26ec15984e68abf 0x139e2af801b10ae 0x191c2afc0691375 0x157c42b456d8036)) (q (w 0x22ec20280468aef 0x149c0628611031e 0x163447e81c8808f 0xac2c68051008e) (w 0x12c131826d0fbe 0x7840da848b088a 0x2bd42bb856d025e 0x1a466040478096)))) (q (q (q (w 0x7944fd406995ea 0x15b40f08068831f 0x30b42a08ca48a4f 0x162e2c681b3088a) (w 0x12122c8c58d14f5 0x24540bc844d04d2 0x10d4219894f0d2e 0x1a4c2c88ad91856)) (q (w 0x12e44bb85bf0c26 0x1d5c39a858b0ea2 0x149c09785050e46 0x139c01587590a9e) (w 0x15dc034818f008e 0x11e27d811d0ada 0x1f3a034c58d1035 0x5ec388426989f6))) (q (q (w 0x10d65ca878c82f7 0x5dc0ff824b0bb1 0x7fc0de891a890b 0x1d8a0dec4fb131e) (w 0xdfc3b144e7908a 0x85e286821686ff 0x1522221c4430ec5 0x1fcc3b145278a1a)) (q (w 0x112628684488a93 0xb4228cc5190ec5 0x13ec16542d189f6 0x85628682148597) (w 0x10da1c5c50d0715 0x14fc3b1443789f6 0x150e2a187628a7f 0x155a2aec4fb0ab9)))))) (q (q (q (q (q (w 0x13ec2ac455789f6 0xdf61be87628ab3 0x13d21c2c3850ec5 0x13ec27844f589f6) (w 0x13ce27d84f289e3 0x1d8a2b6c4fb0af5 0x15043b1420d841a 0x83e10787628a83)) (q (w 0x13da166c4fb0599 0x143422344f789f6 0x15ee286888c888f 0x241a2c5c8e10ec5) (w 0x24d43b1459189f6 0x165e27d87bc8b2b 0x266a2ccc4fb1229 0x26b43b1459b8a1a))) (q (q (w 0x168627d85be8b3f 0x1d8a2d1c4fb0f7d 0x13ec36043a5874a 0x170627d86be8b7f) (w 0xdb22e4c4fb0fc9 0x13ec48c436d89f6 0x17464aa87628b97 0x24222f6cb730ec5)) (q (w 0x14344ed45f189f6 0x180628689e28bfb 0x1d8a303ca2b0ec5 0x143444d46118ce2) (w 0x186e27d8a8a8c2b 0x1d8a316ca030ec5 0x14344f84643956e 0xfe01f87628c8f)))) (q (q (q (w 0x1d8a328c4fb0f81 0x2a8c3b14655938e 0x151e28685468cb7 0x24f2333c4fb0f8d) (w 0x13ec50a466b8a1a 0x19ce42187628ce3 0x1d8a341c8030ec5 0x14345d5468b977a)) (q (w 0x1ad62868bb68d1b 0x1d8a34cc6990ec5 0x14342a546b9978e 0x1afe55787628a97) (w 0x1d8a360c4fb1281 0x143450946cd97de 0x27627d809c8da7 0x1d8a36dc8390ec5))) (q (q (w 0x13ec1ca46e195d2 0x1ba627d8c56872b 0x299a376c4fb1585 0x143450846f189f6) (w 0xb6e27d82da8de7 0x295a37cc4fb1891 0x143468a46fb89f6 0xc5628683148e33)) (q (w 0x32f238ec4fb0f91 0x13ec056471f89f6 0x17162e28762815b 0xffa02fc4fb00bd) (w 0x13ec36243ff8a1a 0x90e28682428d8b 0x1d8a39cc50d0edd 0x13ec02443b98772))))) (q (q (q (q (w 0x18628680608093 0x1d8a020c0410ec5 0x13ec36341c18382 0x108e21187628d8f) (w 0x1bda187c4fb061d 0x143419846f78a1a 0x1d2627d89648663 0xa1a3a9c4fb131d)) (q (w 0x13ec29c428789f6 0x198e27d86628a73 0x11ba3b4c4fb18fd 0x13ec35b446f89f6) (w 0x7e00f87628d6f 0x5120d9c1b30ec5 0x143446c414589f6 0x8628680208ed7))) (q (q (w 0x1d8a189c4fb0625 0x143452c46af8d5e 0xc7e18f87628edb 0x219a0cbc1970ec5) (w 0xe8c3b1476f89f6 0x1dc62868b068747 0x1d8a3beca510ec5 0x13ec1384787925a)) (q (w 0x42e085876284e3 0x1aea3cec9a70ec5 0x13ec4b846bb89f6 0xe8627d83a08f43) (w 0x1d8a015c02b0ec5 0x33c3b141a38346 0x3f627d80fc819f 0x1d8a0b6c4fb02d9)))) (q (q (q (w 0x31843b1423b8476 0x117627d845c8f53 0x1d8a3dbc4fb19a1 0xe643b143338666) (w 0xfd61fa87628733 0xeda1e0c4fb0781 0x14341e643b78a1a 0x1ef65268762879b)) (q (w 0x1d8a3dfc8df0ec5 0x13ec13b4345868a 0x102e27d840a84ef 0x1d8a043c50d010d) (w 0x13ec1c643c38786 0xf1e27d83c6871b 0xde21c3c3870ec5 0x13ec20143798a1a))) (q (q (w 0x143627d887c8807 0xd7a233c4fb08cd 0x13ec0fd435f89f6 0x134627d84d083f7) (w 0x135a1f5c4fb07d5 0x11c3b144d789f6 0x13ee2fb873e808f 0x1d2c39a89390e9d)) (q (w 0x9b41e280f28bef 0x1d8e1bf840e878b 0x16423e0c52b0ab1 0x10ec60e47c783fe) (w 0x1d743af87c986da 0x1f5e1ec877e8f9f 0x13ca3ecc47716f5 0x1c82105c4f50416))))))) (q (q (q (q (q (q (w 0x13d639e873b19ae 0x105c3f1c3511875 0x136626c85888fcb 0x1e84328829d0fc9) (w 0x7fc01047e59662 0x335c39147e78e46 0x1c3a3f6c74d0e9e 0x7fc1d047ef824a)) (q (w 0x4d609a87a08fe7 0x16fa3fbc5a10cc9 0x1f3232bca5d0cae 0x169407387fb806a) (w 0x29c44f8303098a 0x172432e86570142 0x1ffe0f582d681cf 0xdb2401c3290381))) (q (q (w 0x10420748098cf2 0x94c3a348138d7e 0x1d943ac83d90b46 0x1634595881306fe) (w 0x23bc29482bf131a 0x16140d38225198e 0x283c16645a389aa 0xa6c291862b0e8e)) (q (w 0x13743ba83590242 0xafc66685ed0b46 0x168e3c384d50b0a 0x144a409c0d70df1) (w 0xd245bd87a1044e 0x19dc39d87350e7a 0x104a40ac5bf0d3a 0x7fc37c851501ae)))) (q (q (q (w 0x206409088149033 0x33343ba8ca50682 0x29942df869d0a52 0x1814247898508ea) (w 0xa6c4ca81a1088e 0x168c66384d50b0a 0x14523bac8ef0a8a 0x13d40ff86f912d6)) (q (w 0x1dd42c684df0e36 0x19dc294822508ea 0x111c30285bf0d3a 0xa6c47789950342) (w 0x168c66384d50b0a 0xb3c04e813689eb 0x4de11281ff0fce 0x1cd436881d51881))) (q (q (w 0x137c090871b026e 0x13d4285850306b2 0x111c30285230c56 0x69c0d085290a8a) (w 0x331c477829b132a 0x299426a8585199a 0x32409a41218b46 0x1e0a09ac7350e06)) (q (w 0x2742ad874f06ca 0x16f409a81ff0506 0xffc38d85230c12 0x29941128447161a) (w 0x1a3416182b90536 0xb2a09bc5a30242 0x1c6c2ad8253036e 0x16f414186090c56))))) (q (q (q (q (w 0x69c25941b783fe 0x148c090868d0536 0x36c4d941d58b46 0x148c37c81b703aa) (w 0xb0c15c829b044a 0x6de2d181210d1a 0x1a3409b84dd112d 0x1be20eac5a30242)) (q (w 0x29940db870501b6 0x48434682c30536 0x299411281350b46 0x1a3416182b90536) (w 0xa2209ac5a30242 0x2a42c78d010036 0x14a416182b90536 0x4d409b84dd1116))) (q (q (w 0x29940ea81210d1a 0xf220dbc7590b46 0x204c2074289885a 0x89443d80c90036) (w 0xb2c13181b68597 0xbac1cd81d50512 0x12bc1bc845b1116 0x13744d28503026a)) (q (w 0xb0c0d381a1026e 0x1854346829b0572 0x13542d18a650242 0x4d616182628243) (w 0x4d209bc1a713d5 0x21fa09acba9057e 0x1c520dbcb3d03c6 0x1be20eac7430f56)))) (q (q (q (w 0x24ec29e4289853e 0x176c2da86a10d02 0x1e82165c24b049e 0x15cc27482cb11aa) (w 0x1a7433b813509aa 0x282c1a443658b7e 0x26fc2a784d506ca 0xd965328747088e)) (q (w 0x32414d87a10e69 0xde626a868d1416 0xde41b28a0b0e75 0x299409a84d5044a) (w 0x1c34144874c86cb 0x2b7c16542899652 0x94c06f817d0c0a 0xa7c331889d0506))) (q (q (w 0x111c09a857309d2 0x148c2de862b03fe 0xa242df869d0cee 0x4846668a6506ca) (w 0x160429487e686f3 0x1be40be829b0c0a 0xde43a580df0ea6 0x48453284d5044a)) (q (w 0x1c3a06fc365088e 0x26fc02743798876 0x13e26a85810a52 0x181412983790595) (w 0x13c14d81a10f42 0x1a7414480df0e0a 0xd940ff85bf0cee 0x4d42b984e9088e)))))) (q (q (q (q (q (w 0x13e0908a65199a 0x31044d981cf1679 0x267c0db40df8f42 0x13542c0868d0a52) (w 0x94c248874a8513 0x147c47785290ab2 0x69c44e850308ea 0x7fc144829b132a)) (q (w 0x137466684d5044a 0x1ec429185bd009e 0x299409085bf0d3a 0x265466e84488513) (w 0x15620dbc4d5036e 0xb3431287b11102 0x11d43a180c90e6a 0xb321b2c4dd0a06))) (q (q (w 0xd921bcc5590f66 0x282c14d81a70512 0x89402781b70d1a 0x13e532813509aa) (w 0x1e820dbc25306f1 0x4845f1428984a6 0x21e43d04365999a 0x163426d87b710a6)) (q (w 0x4d4586898d0e36 0x1b8c06f437994ca 0x484112896d036e 0x11d45328ccd026a) (w 0xd941bc84dd0a06 0x1edc38d40df89aa 0x13c3c380de836f 0x1e8206fc4d50f1e)))) (q (q (q (w 0x8944b68cc70192 0x299466681350242 0x13e027878701be 0x13c29484d50afd) (w 0x8ba027c4d511aa 0xc72009c2310026 0x49438540df87b2 0x45c08a81bc8243)) (q (w 0x190c02086cc822f 0x4d626385948083 0x6f61b383970ce1 0x52185c30b0af9) (w 0x15942bd401586d6 0xbf40cd844886cb 0xb4245419b8012 0xbf612982cc805b))) (q (q (w 0x1d5a1b3c6890b91 0x5121bcc0430d5a 0xf6418d41458492 0x2e41db445b84a6) (w 0x1ee03d810e8917 0x1e7a087c24911e1 0x10c39a4491969e 0x1ebc3aa404386f2)) (q (w 0x12ce129847086f3 0x15642ae852b0921 0x31041cb8c1089bb 0x2cf21cbc5930f42) (w 0x121450241ed83da 0x3372242c2a1048e 0x17e227ac2fd0536 0x21a4168450b853e))))) (q (q (q (q (w 0x98c3d0451f8c56 0x25a2adc0430e8e 0xd642834097812a 0xe7e1cf85868a0f) (w 0xb322b2c02b085d 0x1ae22bdc11b0f46 0x7840e142b7856e 0x7740958b308afb)) (q (w 0x145c1768a1a8257 0xddc175457f88a6 0xec61c783b08b47 0x8d45f88031011d) (w 0x176e3e98609124e 0x1cbc3cb80ed0e7d 0x24aa2fcc7990ea2 0x1fac47846058056))) (q (q (w 0x190e16286258ec2 0x2cc402e81bb0bb5 0x46a2edc0a90a46 0x4431f4663995e) (w 0xd9c1eb803101c6 0x18fe1b586570be2 0x195e052815d119d 0x11f422983050aad)) (q (w 0x16340f183dc860b 0x93c083879887bb 0x15c423a872509ee 0x32cc5988c410492) (w 0x1d1c23ec36d10c6 0x1e6c0f081e315ea 0x1a062c68b6b039e 0x5bc070800b183d)))) (q (q (q (w 0xc457e80910e6e 0x1c943b3892701ae 0x148c3e9858d008e 0x1d641eb801b0d02) (w 0x2463c3802b07a6 0x1e42578c430ab5 0x240c888770492 0x123407885710a92)) (q (w 0x10242a082eb09fe 0xfc25a8329080a 0x163437084430f3a 0x1e61ec84f8807f) (w 0x1e82078c35f0ec9 0x2842134145828a 0x1c1c2168759014e 0x208466083530be2))) (q (q (w 0x84402f416f8daa 0x2a4392804b0e8e 0x10dc2cb88110126 0x20843b283d902de) (w 0x330421687590e6e 0x7cc285874680bf 0x24c39288310096 0x1f4c2de895b124e)) (q (w 0x1cdc38388210a46 0x17c660842d0eb2 0x5be0a1818e80bf 0x63e11888230235) (w 0x12c015833f0de5 0x9b4500402b8566 0xd4e0928710867f 0x10263a884fb0f41)))))))) (q (q (q (q (q (q (q (w 0x17c420482290d81 0x1422204c4fb0e7e 0x16f416782cd02ee 0x17fc65942cd8c56) (w 0x5742d842cf8ca2 0x2a448b823517fa 0x12be64186ec884f 0xa421a7c34f0469)) (q (w 0x49e1288099024e 0xb5a148c43b0f19 0x163a0e2c1c50dae 0xa840a24197832e) (w 0x16140d288928a13 0xd5e02a83568a83 0x148a2a4c0b10795 0x1cbc38d86a714d2))) (q (q (w 0x165e09787508ab7 0xb22ffc42d0f7d 0x138c3fe402d8096 0x1a262718b6a8d03) (w 0x1c4a350c279061d 0x16ca353c6ab0832 0x1b3a356c00d0142 0x1c8c39087330b72)) (q (w 0x1022dcc72f0e5a 0x2a645bb40cf819e 0x1b4609787568d9f 0x2dea36bc12d0dc9) (w 0x97c2d646e39012 0x16843108a851662 0x1b0411485f08e07 0x169432583568e0b)))) (q (q (q (w 0x105c20c84c505c6 0xd5e22186be85c7 0x16f45ed82c90505 0x7fc2df85230b6e) (w 0x7ee0fd87c88507 0x1942200c40114a9 0x2640c7464b87a6 0xbf212bc1ff04ae)) (q (w 0x131235fc89d100e 0x1b1c3a3470b9872 0x63436f87eb0d8f 0x1c1c66681a88e1f) (w 0x10b41d38b91083a 0x16040d380688e97 0x1a60b28b33100a 0x15942238c850891))) (q (q (w 0x1a40d44581885a 0x31c55c84950ac6 0x16340b286951016 0x1a62c0874b085a) (w 0x201437785790a8d 0x7243898237034a 0x10643b38a410396 0x1cdc3f28247053a)) (q (w 0x1e840e7829b10de 0x15942c682491662 0x1d841d38b91085a 0x1d1c3a585a10c42) (w 0xef412040c78096 0x144c23a81f30ae2 0x2c443af843b0dc6 0x53c578866b0a52))))) (q (q (q (q (w 0x16fc34e842d0aca 0x4cc60b41c98eba 0x72621685650392 0x91460b85e111c9) (w 0x1d7a0e5c42d0aca 0x72c0a787d90176 0x159406381c90eca 0x16fc33b8761085a)) (q (w 0x1a43ae85810e96 0x9bc0c686c680d3 0x1cdc04c86ef0e1e 0x16341248ac50466) (w 0xd6a063c14f0e4a 0x1dba0e4c18d0ee2 0x1b140ff80931436 0x2f429481c90e6e))) (q (q (w 0x2e4440685d307e2 0x182403480c70e4a 0x1d2c2d086210a46 0x2f61d3842d0aca) (w 0x1cdc2f880d70d61 0x2f437785390132 0x1a439283a71722 0x72e4a187468393)) (q (w 0x8cc38380d704a2 0x16ec04c88870be2 0x8de29186090b92 0x169447c82f90e8d) (w 0x27c377829b0066 0x22743a9800d0e0e 0x2b1420e86c50a72 0x16f430487370b9e)))) (q (q (q (w 0xf7c4f242418a46 0x252c3fa821b07c6 0x1d1c3f582fd0636 0x148c30485a10c42) (w 0x221217cc7650e4a 0x1d8420c82f90056 0x90411b86ef0392 0x18842918609018e)) (q (w 0x53c21685650b42 0x1c941d38b910e96 0x2f43f5402b80d2 0x26437788851222) (w 0xac0f98235045e 0x15940a780c70482 0x18841d38b91085a 0x1c9429186090b42))) (q (q (w 0x16340e6402b80d2 0x220c3a940bd8056 0xac05e87370b9e 0x15942c680690e4a) (w 0x11740a6402b885a 0x1c942d882db0c36 0x188402e805b012a 0x1cdc2d086c50a72)) (q (w 0xe9c5c8801b0dde 0x1d82034c02b0e36 0xc041a885451976 0x2f626282bb12e6) (w 0x169420d86a70ece 0x31e2f88095012e 0x16cc35380bd0351 0x16c06380e30b4a)))))) (q (q (q (q (q (w 0x22142d0866500ba 0x1bbc1d38b91085a 0x1c6c16d80690036 0x9842ce40bd8056) (w 0x2f43b281a91122 0x1bbc38d842d05b6 0x72a05ec02b0036 0x16440dd81f30276)) (q (w 0x31e29186090466 0x22cc15981411631 0x35c06382510e8e 0x26444285f115da) (w 0x1bbc03480bd0e4a 0x2e44015871b0036 0xaf44da402b874e 0x2542d840698db2))) (q (q (w 0x31e2d284c4817b 0x2bd2071c5a90b8d 0x47416e81e103be 0xac06585768277) (w 0x26ec54c8cea8057 0x1be422785908197 0x45c392414183fe 0x5fc46541178096)) (q (w 0x148c2de82850de2 0x138422189ec8393 0x7362d4863a8397 0x32a0bdc17b0e2d) (w 0x7ae0f582bd19c2 0x2be211bc11d1495 0x1c6c0898609186a 0x7fc26886c10a46)))) (q (q (q (w 0x1fbc025872519a6 0x334c08a86f88227 0xac402587250536 0x1c6a120c23703d6) (w 0xfc41e442b3822e 0x116423b82ed0e2a 0x1041bf843908aa 0x56433c841b0242)) (q (w 0x2da4386871b062e 0x12c392802b09ce 0x48609287110196 0x164c2de849d1641) (w 0x2ddc09087ef0a46 0xac15f81a1035e 0x4943888cd30536 0xac4120823703d6))) (q (q (w 0x30c1a24121846e 0x47435e813706b2 0x32c09081f10482 0x32c2061c237035a) (w 0xac06983cf003a 0x32c53e8afa803b 0xfba061c0c31982 0xac2ff837f1452)) (q (w 0x30e06188e68243 0x4de01588e305d5 0x6b637c82c90f8d 0xf420f5c0850715) (w 0xac4d742378056 0x70e0e1871a8483 0x14a15ec0b10555 0xdec1e582eb010a))))) (q (q (q (q (w 0x14e01580b10116 0x1bba042c02b067d 0x1f12045c249101a 0x13c2058c535097e) (w 0x155c05883510aea 0x1a4c3548255049a 0x2c61ec85a10e3a 0x1b7215fca990a09)) (q (w 0x309a096c2bf025a 0x4b43f742bf8a6e 0xb2612a8558825b 0x170c1d98303086d) (w 0x11ba16dc425140e 0x18241a742dd81ae 0x4433342f98a46 0x1d40c38301801e))) (q (q (w 0x10ec2e0869b0a2e 0xbcc1eb83b2862f 0x2e442d58633014e 0xc8419284150c8a) (w 0xc5c3e487690672 0x172432c875b01ae 0x1d4289839106c6 0x170434d843b0a2e)) (q (w 0xdc01c8768862f 0x191418085aa806f 0x1f243b48339064a 0x7cc039829902fa) (w 0x35c21d8037062e 0x5dc31740378e6e 0xc5e015842e8073 0x1f7219fc3bb0e35)))) (q (q (q (w 0x338c18b434581f2 0x1bbc0158b56869f 0xd9c0f9850e86b3 0x2a7407387b486f7) (w 0xc419d83b081cf 0x17c432c83030022 0xe9e32885c90d6e 0xd661ac834f0136)) (q (w 0x8ca1d8c84905d5 0xfa1ddc51f029e 0xe643be84ff0762 0x110c2568329080a) (w 0x177c262403f8b1a 0x196452f8303002a 0xd6200ac5c90ca2 0xd661ac855f10ae))) (q (q (w 0x1bba1d8c58d14a5 0xc8c2d2435986b2 0x2ae4057819a877b 0x147c124885112ba) (w 0x5941ac802b0b1a 0x148c1ac801b005a 0x66e11e83a6805b 0xf260af85b10bcd)) (q (w 0x1c9439b81ff05f1 0x17c406b8afd0b1a 0xac3ac823d0b1a 0xb61ac802d0036) (w 0x1f3217cc58d15f9 0x172432e84191202 0x51e0a38358880b 0x2312016c8e70059))))))) (q (q (q (q (w 0xf641d3441583c2 0x9c613881190eca 0x6a216c0a90fd1 0xb422383590176) (w 0x106435685c28177 0xc8a217c0150c7e 0x113e2e4842f0cba 0x2e0424ac6e30ebd)) (q (w 0x69428184750eba 0xd6400d81e30dd6 0x127601680bb0b1a 0x16ec08d80d705f1) (w 0x281c3b342f98b92 0x11d40a78494897f 0x324c1368571182e 0xb41ac83d30eba))) (q (q (w 0x18d45fe44958176 0xd4406f87cb037a 0x1d7c3b0843b0fb2 0xcec3ae85bf0cee) (w 0x213428940df8ca2 0x2e2c418852903e6 0x24c06f876504da 0x1a6c24a83a70eba)) (q (w 0x2ec24e834f0b82 0x37e1ac801b005a 0x4cc2b883ab02d5 0xf4c649826d05f2) (w 0x16fc33b83590036 0xd3c06f875d059e 0x12741ac801b0b1a 0x29c1de40df805a)))) (q (q (q (w 0x1e441b584c50142 0xf5c1ec87d706f2 0xa2c022416b8eb2 0x57428b8ca10062) (w 0x10ec0ff8927085a 0x1d843af87250e6e 0x16343ae819b07ae 0x1a6c2e485bb0b42)) (q (w 0x127429186090b82 0x37c3ac80bb005a 0xd4432841bd8056 0x1c9401b8926859f) (w 0xc5c1fd875d0ebe 0x16ec1ac801b036a 0x1d6405d802d0b92 0x6f413c802b01be))) (w 0x5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1035949972367917177),(9,767611684168065468537604784168),(10,4243210554148874018848),(12,1121499123834839191),(13,14966702233),(14,576945348234175100076168495248),(15,122058341539954),(16,70730646814484620961644594),(21,1827031),(22,122608432341024),(28,1360118426701742121),(29,74962256289173870957944864),(30,72845861093901949281116299),(31,616565172479421921543903895666),(32,8338914727845095194738),(33,1135012671697158205),(34,34759827421229969580310534),(35,9298280538114655928353),(36,1117019166324744326),(37,1581239),(39,16980516919),(41,534855084113506856820693688465),(47,8228234247457905778832),(48,1058458625931436147),(49,13872496542763753201751),(50,986391134678147211),(51,7674710322558853587080),(52,8043649707083251269648),(53,60486364449180741304786930597185806368),(54,131954280636463),(60,1585333595127021600),(61,64080853812337503634653324),(62,64080005122496875145085068),(64,116009685147786),(65,14966857761),(66,9187518998982964994201),(67,116010692010099),(68,63475173277808086433841299),(69,1121523864992948248),(70,106115422748817),(71,34456525938062699905761286),(72,616563661026859866146051342425),(75,224851805790218),(78,481918149437308975),(86,9150666050929243381894),(88,4612231016111686737975),(90,136352327729185),(94,1823971594523983878),(96,65893393982526506971332754),(97,1761313),(98,828762948696744074),(99,409867149717356550),(100,9150449853955188408377),(101,12953255969),(102,4464621008333423632416),(103,8338914727844826472562),(104,9150666030035837517881),(106,15089945594790259646513),(113,25993897478173524536410118),(115,36574249204355436173074464),(117,282277532887434866873424109578),(118,96718677800160054364004384),(120,136345280970784),(121,75264487744112170787782809),(125,102265051635847),(126,111230473644551594700505136),(127,1035927976699158551),(128,3383607),(129,1071962825931563153),(131,562989540202487848),(132,5903665253401217884300),(133,1058466323452584050),(135,833228057832972320),(136,138548666392600),(137,328071085545627007966370769863833727500321),(139,869257953960910881),(143,132506722230447),(144,8744743097464490475634),(145,139104932765884),(147,4612203968122623287321),(149,62126769504273),(150,15704342561),(152,139104932995288),(153,1121499123901980838),(154,1139547611097555058),(155,968390482211733654),(156,15772164271),(157,106115489980449),(160,58336574272455841167917078),(162,6751801097942783492122),(163,15503974583),(164,129204361502859),(166,27112407080),(169,34155991687204313848209440),(170,13208413748962376736809),(173,3800263492205931544586),(176,747746613329252432615714406440),(179,120410953392282),(181,57494912200933245570571268450899877977),(182,111230510326345275630559312),(183,1121502421832638609),(186,891425031574052344718489616454),(189,9298276037809067155484),(193,32340684347767820887670790),(195,2140029501773875068934),(196,67963150245879735727764342486233129006),(199,2066283061724913549334),(201,1785885),(203,999901933895573618),(204,1035948325248360595),(205,100061464420384),(207,1540331134025130066),(209,986362543550120025),(212,2064602),(214,34759015656392787813941270),(216,6493974576208073072775),(217,75264524642091273383190642),(219,783685163061567514),(223,11142342363015744405542),(224,120410953302130),(225,96768433111086),(226,52177026525944089354936520765663043634),(227,13577366650333239771216),(228,18136064257743956060880902),(229,8671014676762847461490),(230,179771359182854),(234,5030498142552763128111198561034272),(245,981901281160552563),(246,1121528814205984961),(247,119859250954267),(253,307043890308155370335036063782),(260,100066028134454),(261,911160140858078926698029940784),(262,102816619585650),(263,100617327632498),(264,105563585749051),(265,139102583791803),(266,100067571810419),(267,102266595065971),(270,921139219441970303187357958226),(283,118211594469526),(284,15503646895),(285,76473745587105728426328178),(286,12214525975),(287,8486470650642897944723),(288,972895730301067417),(289,8744756610466489933939),(291,11806479192865622130720),(299,36574249060222102464053273),(305,12886179873),(308,62129386946608),(309,11806425149670160719904),(312,136351656370208),(313,981886985562406939),(315,13577312604387119996975),(321,34759015656392788417978390),(323,18136064244229308351201298),(324,544971293066715168),(325,226506979254320),(327,34155991723241357808361504),(328,8855491060922825105507),(330,596758434229920724387456475306),(337,11585073224685896048666),(339,106115490054319),(341,1035946121862733938),(342,4575067281746565595164),(345,869290393312124961),(347,842273747042017394),(350,1035946122064060530),(351,563016481727119400),(356,13872496542763148828713),(357,503677388511116232134092336718141211484215),(358,1072090530805345312993221885984),(359,62128313147424),(360,1441187618644951072),(361,8855491099955487432747),(362,139101174235281),(365,123323421648819865220546582),(366,8191340705429785370646),(368,1468229558783762438),(369,4132480544612083187718),(372,9298280541962477576307),(380,1004405532985131030),(382,11806461178467179749408),(383,11437373171306787553299),(384,63229100089351),(386,113652235457531251960594505),(388,139100771664026),(389,13208332681419567013961),(391,119859249938454),(392,128653330456682),(393,9298122869241979469856),(394,7505115550093174195750185911320626),(395,1827034),(396,96722588789153246367678496),(397,4464621020978478514208),(398,544997684231733304),(399,9187464955233519591538),(401,1558304301049856011),(405,15503966254),(407,1612345298024603689),(408,579423041849184339849221587059),(409,1058472916428152946),(411,199018786078797),(414,4575283480918904700968),(415,1085470326815514670),(418,139102919286923),(419,129205167063215),(420,8634112156672665083962),(425,131951865233441),(427,71032915243979706371031154),(428,1826968),(429,2064475),(430,8634112154473641828406),(431,66526292607008),(432,91277847448039477437923375),(434,134704738541683),(435,47834259308566),(436,9335169528157993132184),(438,424),(441,34457559077345613054541842),(442,846853145309220564801958363154),(445,445904196563525654),(446,120410819158130),(447,120410953375858),(449,1058472919313989746),(450,120410684416114),(451,8338910223695779127410),(452,139101979893948),(453,981901281160478835),(454,2535598340524442603861469882122289),(455,3062501829391696347142),(458,931043344219167655751412285492),(459,309521281802300121991927529504),(460,1058472920589369458),(463,1139540462661181628),(464,481917599077490714),(465,75264155639667351533183090),(466,9335020892325443477618),(467,48384350355478),(471,12765664862997775466555),(472,1085490119703011488),(474,19647221532258393701564422),(475,6863013050369096867955),(476,9334894775044410531954),(477,8783050953143073149600597297856534),(479,517290344743233387603466977292448157933625),(480,4464621016580431929376),(481,623996741539576004203577925746),(482,75264487708083373768818841),(483,103670001262956816904945696),(484,30829305680793252013359110),(486,6863013050369298194547),(494,132506118127791),(499,513466439257415698),(501,4612194984013112729647),(503,119311441690777),(505,616567892562534070508934848722),(506,75264155635162102235725938),(507,981884784526180375),(508,10552519497145680920598),(510,2535600817008984088925786398326816),(511,9335169526511544582259),(512,111832242766699426004688923),(513,50032745381907),(514,34760528433539611789246470),(515,968389381894357081),(516,594269254159215452690130927642),(517,792301272364108075936348577798),(521,120410080493651),(522,122607291908241),(527,675614719956541479),(529,69823546729544850863652978),(531,767558189237580620932491395082),(534,11437499287489785290790),(535,4243210554148806459402),(538,9150666053128802877545),(539,193519952724000),(543,986394433817034909),(545,129208120270962),(547,15436898419),(548,15705333875),(551,34760565376569558226845728),(557,4464621020428722692128),(558,292759817054060569),(559,916142732534537542699544633394),(561,139101845553323),(562,3283862732437419278342),(563,1012672735236750103585097056288),(564,126456722931745),(565,999899734335611001),(566,8781650078820149354617),(567,8191340741713736687638),(568,2398342472750273396758),(569,1499200),(572,138554572144669),(574,41875732781492666828910607954814042144),(576,130857387352239),(578,53175488817531951890326901203159859232),(579,891425031574052344718489354278),(581,7932937721842857205875),(584,1135043459901522009),(585,74962293218737005958660296),(588,896335691905971458300621709410),(594,111225787599529898595065903),(596,4612231017211802509372),(597,16175194158),(598,130857656139978),(599,2398310942604207112210),(600,563012080190840849),(601,4464404832252774842390),(602,1058470171944280203),(607,27382480968),(608,4132561623149539917864),(609,4427691511731091611700),(612,1085496717980950733),(613,1117025214511497391),(616,4612167936026800963631),(617,1017933926738837618),(619,67103463184996986633248810),(620,139104597155997),(622,931007081019790585770514645048),(631,1581110),(632,1657386792527921232),(633,1657386792527921200),(634,792358098593123057195991621664),(635,1657386792259289136),(636,1585333595194130464),(637,8855301948774091194429),(638,1135043460707270770),(639,124258908258418),(640,777444480735476553843931693062),(642,128655746220065),(643,8892402629995918655633),(644,6752071316669204791322),(645,1414166021082071069),(646,19647258443765338347929626),(648,4206100871776380977175),(652,134705409843314),(653,132506923524311),(654,139104932561010),(656,1099002566376079474),(657,432),(658,138548934615101),(659,136355885252723),(664,126458467950694),(668,409860005374984217),(669,623994323982949520452337795132),(670,921139219441970303187357696050),(671,139104933027954),(672,139104194363567),(673,139104664330354),(676,8191327264458147045523),(677,9298262517118539980915),(680,138553096405056),(681,11745296417),(682,122608500039855),(683,1693419988130267224),(684,1693419988130267192),(685,72544035498902454085812246),(686,1693419987324829752),(694,1711436585663037500),(695,1121523865060548665),(700,1121514516997619865),(701,2398346976348357214230),(702,96218677297297),(703,61484056442545548688442607980019204146),(708,139104597409949),(709,999919528094941298),(712,30790016974870),(713,563013732679901244),(714,139104932954226),(715,131954281152545),(716,48384350666807),(717,67103426741923787801411699),(718,9334597485234819104800),(719,1139534964968824946),(720,413),(721,986406530055766216),(722,213856219643910),(723,13651153631026661179442),(724,216055242899462),(725,218254266155014),(726,26038665256),(727,4206132400272307453970),(728,222652312666118),(729,224851335921670),(730,27447951400),(731,3449143),(732,41875550224943700085279670314656514080),(733,3514655),(734,3547451),(735,420),(736,416),(737,224306345467980),(738,1017933924591100018),(740,428),(741,32438948806682),(742,3383583),(743,14631256091),(744,124259109585010),(745,1121530462063755417),(746,9150666051479267631279),(747,26374209576),(748,777458383419313630123598921768),(749,282276625491981290012196331552),(750,7504798598752878648182125481050152),(753,19797540904),(756,20065976360),(758,139104060350578),(759,4612203994514123972650),(760,2147696662),(761,3481903),(762,3547439),(763,777497074875311477968066723887),(764,6490995069910590485377454237941792),(766,69823657419017042332819571),(767,986407080079573106),(768,70730351788230514128289907),(769,120407060603014),(770,129208120172658),(771,9335174018015335997554),(772,3547447),(774,1071962825998852256),(776,9003029041347177382002),(777,3416379),(778,1139547061341495411),(779,1693419988129865753),(781,11806208973589042167833),(783,105565598990369),(786,74962256118053577792282656),(789,3547457),(790,999919524336787570),(792,3219787),(795,224306009833544),(796,3318087),(798,3318091),(799,4243210554148806459414),(800,3187019),(801,9150666024530427109408),(803,6863013045421294633075),(805,14563278880),(806,3187027),(808,5906235424),(810,129208120066162),(811,886458769066929894236673728519),(812,3514711),(813,8671010165468786425970),(814,3514715),(815,4575197900431021375516),(817,14943150779229098213398),(819,517972787932479526),(821,9298280541413661147251),(822,13356577748428912345130),(824,63779392733266),(825,1139547610090455154),(827,3449191),(828,3481959),(832,15772016785),(833,986407080079450226),(834,3416427),(835,3481963),(836,15772025007),(837,1099002568590942322),(838,1139547061341356147),(840,136354072854648),(843,563012083009781840),(844,1099002566443196530),(845,3416435),(846,3449203),(848,119850727112726),(853,193519952724033),(855,102816619380850),(858,9298239943588489093232),(860,846779546565165170),(861,508942496047562769),(862,1085473625417654417),(863,299616248522722925113529073690),(864,32989308665882),(865,1657386792527913033),(866,50031738748950),(868,193521630511121),(869,2973983),(870,120410952908914),(871,1135013218701246497),(872,138551351017505),(873,1062978718233084019),(875,138548129792033),(877,1139547609419415666),(879,130854837248175),(880,9335174026812368273522),(881,517972787999858726),(883,122608499794073),(884,4611951761045328355370),(885,122607359049881),(886,26391433527334),(888,32989308600346),(889,846779546498056307),(891,138555109056627),(892,517946946456313882),(893,37481165033591828967522336),(897,14315236417676849315872),(898,2213875032562933694490),(900,891425033308082321392344514600),(901,409867152200491018),(908,569516196250901509626647462003),(911,102265050628118),(915,1117010367546597430),(924,569519521498012310903213572211),(928,8855486620552499224726),(932,1441187618846343197),(937,517946396431958042),(945,999919528229159026),(948,58830449360938),(949,111834272426527470155358258),(950,981904029939548275),(951,63779392602162),(952,1139513522277138547),(953,120409073991837),(956,747746613439941906456316862506),(957,1080983769819512859),(963,16980582514),(970,138554573013104),(973,16980467889),(976,35738154893344),(978,6899911046515867697290),(979,1004420377198420115),(980,139102516641906),(981,34759827313132582266470429),(982,1288079525166710806),(987,481918149437284378),(988,13872496542763753201752),(989,1035947773545725979),(990,8670956105778502656114),(992,13872514559911175979064),(993,1080990364070625361),(994,378344154973241384),(996,517973337956999210),(997,544999334170386520),(999,1053968764360294442),(1000,224308023312483),(1001,3547423),(1002,9150638968851158327395),(1003,1117012560395837527),(1004,108203325485551235583762470),(1005,11142297321521979711530),(1007,828762948495417479),(1008,11806425149669892284448),(1009,4169342507561641214001),(1013,136352328237113),(1014,7261682063566002567025611843829807),(1016,124523824041323385426673696),(1017,4243233054552609906714),(1018,11437526296992653131814),(1019,353),(1020,1080995317913796655),(1021,12765664862997775073291),(1023,869298094524858513),(1024,16175161519),(1025,1058466323385393266),(1029,1044962122311065775),(1030,1121523864993988761),(1031,1139513522008596634),(1032,3514721),(1035,12953460783),(1040,12483526683),(1042,130853696299147),(1043,139101174358176),(1046,3416445),(1047,4427506839406015479832),(1048,1121496924475826326),(1050,213310893555784),(1051,138555109376120),(1054,1139516821147631770),(1059,127005875372207),(1067,12886147105),(1068,9150670558927857172656),(1069,1035930179346415643),(1071,842274297670213779),(1073,3481969),(1074,130857655943357),(1077,126454038577185),(1078,8486484158686758821927),(1080,16040878255),(1081,234209172063862790),(1084,9150639008432972570679),(1087,9187564043226314096814),(1090,1278043),(1092,1139543212648317117),(1093,139104597450987),(1095,13651730088480027197522),(1099,15973458095),(1102,11585073225236054728730),(1105,122608097108113),(1106,16980082797),(1107,562985691509047338),(1108,138553096323126),(1109,139104060186781),(1110,138546586230899),(1114,132506923581627),(1116,999917328870465671),(1118,13577348635934797389872),(1121,8634112159971199967296),(1123,824256600088977543),(1125,2176963526717463412742),(1128,8523395679382683443335),(1129,106115422830746),(1134,11437233557518913232918),(1139,1572897),(1142,1053964373293940940),(1143,2072820),(1144,508942495779250208),(1145,12550758446),(1147,13356005721448725102666),(1151,1288061931168702486),(1153,9335124487216131956941),(1154,96718234826095207838384153),(1159,3910943956098701656074),(1163,1396163716999209010),(1166,8486502191785355919560),(1167,109413756493959),(1170,16175161566),(1171,1288077325875019802),(1172,13208413754460270772294),(1173,15772475614),(1179,1058467972921311437),(1188,562985691509030944),(1189,544971292731113504),(1191,563012083009585200),(1195,16175128798),(1198,1040432681274515591),(1201,16980222140),(1204,122060488786003),(1206,119859653607488),(1210,138553901924454),(1211,3408064),(1212,1666466560019808338),(1214,37783101318056363772248104),(1215,106115422879904),(1216,132504104689824),(1217,139104932692168),(1218,1139547610761756872),(1219,1288114711418036256),(1220,207175479537516550),(1224,16980467869),(1225,15089945594790528114737),(1227,1639378441600868427),(1230,1085494518957662409),(1232,1085473625686147217),(1233,9187550532427432255689),(1242,869298093920854161),(1246,8892371099301170544844),(1247,139104396075234),(1250,1058466323049701515),(1252,1071983720075436198),(1253,1139516821147566234),(1254,8523395679932774801543),(1255,76473450479736795956920521),(1256,10551947485560669921312),(1260,1135043455740772441),(1262,1666466566462398514),(1264,122060488785995),(1267,13651113095329265180691),(1271,139104597450957),(1275,136903762043084),(1276,136903761952921),(1277,1121502421899804825),(1278,1121523865061171353),(1283,27381440584),(1284,5050894465311299362994449282572462),(1286,16980467899),(1298,109412029908191688335450154),(1300,1067475172176052429),(1307,9335174029561080512725),(1313,16980541633),(1327,12618090910408166268998),(1328,138551351279680),(1330,16980517057),(1334,139104597016753),(1336,3910970980995000762378),(1337,138550680191030),(1338,851283146124779574),(1341,130853696299051),(1342,106114617417881),(1345,224854087524358),(1346,11806479223652350337056),(1347,1747432393037717551),(1350,1819489987075645487),(1351,986394433816969373),(1358,3506241),(1359,16980082865),(1362,103366643802259),(1368,8486502191235264069766),(1372,1040432681274695830),(1378,11437499272096421175334),(1379,132504104689848),(1388,11585118260682304167978),(1390,224306479595592),(1394,13651113095330943262770),(1398,1179695),(1401,1540279456911474743),(1402,12886081569),(1403,1080966175620202523),(1409,13577668391508340703279),(1422,968374537145409671),(1424,16913219740),(1432,35737886392352),(1434,842273747645841542),(1441,13355929156955920621615),(1448,134704335896755),(1452,14362542169),(1453,15503966383),(1454,8597218688323234226386),(1455,139101174431920),(1456,139101174431919),(1459,96768768655403),(1460,15772401839),(1467,138548935098401),(1471,16175055023),(1478,9298276032309361516649),(1487,128103306305670),(1489,106115221545120),(1504,999919527357014173),(1514,999919527893614667),(1517,11437499272096421175318),(1520,126456051392551),(1525,1630433370859986986),(1526,9150620988537844391975),(1528,1396163716999208998),(1529,234210822807764998),(1530,747731501535123798469728419846),(1531,869298093987987513),(1534,222109201014823),(1539,27180113992),(1541,500916249596007452945182698311704115634225),(1547,837770698042949747),(1551,562989537047953414),(1556,213858971246598),(1557,563012083009732650),(1560,8892402629995449114800),(1563,96768768688167),(1564,213858702778378),(1568,35738154827808),(1573,13872496542763753201720),(1574,4612194960923368480800),(1576,11437526291494759424041),(1577,1396146124410372123),(1578,265740968001757190),(1580,8276139231400080858977336694308914),(1581,1000367381845531653392973578280),(1582,27179474962),(1585,100616455241785),(1586,28590456766482),(1587,4362567736),(1590,138554572505200),(1591,851242456342454304),(1597,508942496047685664),(1601,292762566370123794),(1606,138555109884024),(1609,16643727447),(1612,1278077),(1615,2064540),(1622,224306479661128),(1625,16107307089),(1626,12953460782),(1632,10470162465),(1634,1121523864994062489),(1635,16980517051),(1638,16980517021),(1639,6937420966373134871370592548429897),(1642,126454307201126),(1643,108203104088588605979025455),(1647,3210026233591258021926),(1654,138554573144173),(1655,106115221397649),(1663,1053964373293940875),(1666,1288149352677900310),(1667,16913014929),(1668,1135026965348057115),(1673,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb201bc0a905f1 0x1884242402d91ce 0x2ee2e086130b42 0x1e0439989d10e89) (w 0x2ee62680ba81bf 0xa520dec4750aad 0x50c4d081af0322 0x2c820c8c1e706b2)) (q (w 0xd1c02f802d14ca 0xd6453e81e70322 0x1fec2174191805a 0xa562e4865d04e6) (w 0x1d6414a80a90c7d 0x1c943d58736852b 0xb7c12482d502f6 0x17c0f2814302de))) (q (q (w 0xb4025875906b2 0x29f41ac42df8056 0xbe436f82de85f3 0xb42c68191062e) (w 0xd6453e8cc08323 0xb40c88681068f 0xac40c686f28323 0x1c9a0c6c02d0096)) (q (w 0xd2c21b807903aa 0x5bc12483b10fee 0xd6402f86bd0286 0xb417c804b0eb2) (w 0xb7a0eac18d0056 0xc5c17c81d5031a 0x44c0bd41d5805a 0xbe416a81a116ee)))) (q (q (q (w 0x7940b7829b12fe 0x4741a381250276 0x644016835903aa 0x4ee49387248227) (w 0x44e1ac81130035 0x68442c826f054d 0x79c2c686eb034a 0x44c01683590036)) (q (w 0xc5c53e82de8227 0x44c1ac801b005a 0xd640c6801a8227 0xb601680830226) (w 0x1bea041c489023d 0x18241dd411387b2 0xc0c00b838e823f 0xecc579823309f2))) (q (q (w 0x109407281011022 0x15ec3108629078e 0x5e12982a101da 0x1e1a080c58d023d) (w 0xa841cb411f805a 0x2c623b80b0831b 0x20e1ac80830035 0x141a0c8ccb30ca1)) (q (w 0x1e820d0c58d03d2 0x6963a382630fd6 0x59420a41d58086 0x13542f681a082cb) (w 0x6861ac801b005a 0x13ec0f2c45b0ec9 0x1d1c1318725034a 0x7540d0802b0eb2))))) (q (q (q (q (w 0xd6402f801b02ca 0xb40d94165862e 0xd6400d81e1108e 0x16ec41089268343) (w 0x82401587590b92 0x594423811f0ece 0xd6402f801b03c2 0x1d620b2c31704c6)) (q (w 0xb0c2a041a584e2 0x6ce1ac801b0b1a 0x42600480ef0211 0x4220d2c02b0349) (w 0x2bd40d88051007a 0x6c0f181a5023a 0xf60b2831706b2 0x18ac2fc81e50e8d))) (q (q (w 0xf439288e70a46 0xac3ac81470366 0x92c3e2403d82ca 0x11f4054810102ee) (w 0x109429183590036 0x1d1c3b3802d008e 0x16e41e983d507ae 0x1d640418cb30322)) (q (w 0x6c01f80470056 0xb40a3811f06b2 0x432041c03d062e 0x6343974101912e) (w 0x42639187210e5a 0x163449380d70201 0x6842e485bb0212 0x11c041813d00a2)))) (q (q (q (w 0xfc2a7802b0eb2 0x47c3b383590036 0xf40b2802d028e 0x32cc078403d862e) (w 0x6c340805e807f 0xfa028c31706b2 0xd6400d8af50996 0xfe01e802b0eb2)) (q (w 0x83c05780ef0111 0x5240d88009070a 0x14401f813d03c2 0xb418b83590036) (w 0x6c3cd8688807f 0xf6400b405186b2 0xac3ac87370eca 0x8f439287470ece))) (q (q (w 0x14401f802b0eb2 0x13342ca401791ce 0xb41ac86db13f2 0x12c44008760807f) (w 0x1cdc36a83590036 0xd64136803f0ece 0x31201fc0170e8e 0xb40a48009041e)) (q (w 0x9b400d83590fbe 0xfe00b803f06b2 0x5c1ac8091074d 0x1d6401f823d007a) (w 0x5e473802d0056 0xafa01fc03d0eb9 0xc6c1a886fb04be 0xd2c1ee87610f96)))))) (q (q (q (q (q (w 0x1d1c3b280f107b2 0x6c0158759007e 0xfe473802d06b2 0x1462c681e11049) (w 0x15c54186db097d 0xe9c2f883d307ae 0x8842b64083805a 0x76413284870936)) (q (w 0x91c150818d114e 0x19fc3c387671292 0x16c40f9814f0c1e 0x2840538831048a) (w 0x14436a80830126 0x1cdc3af8009005e 0x1acc33b87470eba 0x148c2d085bf0c56))) (q (q (w 0x153c0158759017e 0x5c22285c5044a 0x1f7c18b802d007a 0xd6400d803f04da) (w 0xeb42cc87248107 0xd64048819f074e 0x172432c8759005a 0xfc01e802b0106)) (q (w 0x1f7c02880088107 0x6c016826d0b8a 0x1482028c31706b2 0x11c01680898a7e) (w 0xfc0418af500a2 0xb401e8017088a 0x243d386ae802f 0xac1068065118e)))) (q (q (q (w 0xc5c1ac801b005a 0xf62f18012805b 0x1d641ac80370035 0x5c01687250056) (w 0x2bd445183588057 0x17a00bc0170056 0xd6400d858d0206 0xd62015c017062e)) (q (w 0xae01580170dce 0xac1ac85550035 0x16cc33a4017802e 0x2a1a015c4410037) (w 0x5c4ab402d950a 0xfe00b8b68806f 0x1c6c023c01716fd 0x2a4302875880a3))) (q (q (w 0x20e00b892480bf 0xed2048c0171255 0x2b140528171030a 0x1fac362894b0ea6) (w 0x173c3b2875f0e4a 0x148c30487470e6e 0x1c940768766815f 0x3163a387370eca)) (q (w 0x1bc1038c5d0bf5 0xe843db86c50436 0x40611c871a81df 0x40e0c083270805) (w 0x16b43bc80e30c82 0x96c12f85f5085e 0x106402d805d04c2 0x75c47886c50a46))))) (q (q (q (q (w 0x1d843b284810e36 0x1de2071c2250896 0x6042fa810984b6 0x1d7c0eb852311e2) (w 0x139438d87610eca 0x89422580e309c2 0x38e01b87370eb6 0x14c1c5839d0181)) (q (w 0x5c09e83cb0bfa 0x1b5402a870a80a7 0xf4c1f1809300a6 0x1bbc14d82110eb2) (w 0x1afc22d831b031e 0x1c943f581ff04ae 0x1cdc07487610eca 0x14a02ac03701c6))) (q (q (w 0x1543ad40c18536 0x7741aa87f080ab 0x1d1c097805481c7 0x43601b876080ab) (w 0x18da08fc01716b5 0x40c62e413d9326 0x97c0a681610c7a 0x23c40eb805b04b6)) (q (w 0x148c20c871b0bea 0x112c3b287370472 0x2622081c75b044a 0xdcc32e875f0646) (w 0x4ac006805f013e 0x1cdc36284190b92 0x116c18d83e307be 0x1d9439286250fd6)))) (q (q (q (w 0xdc02a810d0206 0x1d1c09787470eb6 0x30a4016894880ab 0x1d0a016c05d0ece) (w 0xfc38d41039296 0x5261e686ee828f 0x17c4038852d13cd 0x16d461485a50c6e)) (q (w 0x17402d869b0b5a 0x96c12f834d06a2 0x58647883c112ee 0xf20b2c0170b1d) (w 0x301a01ec29d03b6 0x2a1c546864d199e 0x252412d86590842 0xa841af8c67153a))) (q (q (w 0x2a4259419f87b2 0xdf419983568343 0x23ba0d2c0170b16 0x26f430041b18736) (w 0x15430a88ed0362 0x327c00b80910892 0xa8401686f08363 0x18843af87670302)) (q (w 0x33343b281010b42 0xb639b80910362 0x1cc438a81ff0a15 0x168c47641018e86) (w 0x29ca0d8c0170c2a 0x1684310804305fa 0x10e29185bd0202 0x6c6224899d0361))))))) (q (q (q (q (q (q (w 0xf640d9c7eb0b39 0x40402181b10eb2 0xb429185bd00aa 0x333406240438122) (w 0xb42d086210086 0x10e0b08760805b 0x175438d87650e6e 0x40601680910892)) (q (w 0x319c16881ff0079 0x18843f587250c4a 0x1d842df85b70b42 0xf417e41b18896) (w 0x4040d88736807b 0xb63a3812f005a 0x35c1908a250741 0xd8c0c0840f081a))) (q (q (w 0x1c143a44101802e 0x168431080db053e 0x17c406b87628363 0x16d416d41d5802e) (w 0x199432c824f0496 0x2a42d085c908e2 0x84411c81b683b3 0x786048875f1042)) (q (w 0x180c36641e38e6e 0x1541bf88d103c6 0x7820f1c017005a 0x1d9a0f0c737199a) (w 0x11c38d81e1033e 0x1cdc016805507f6 0x7863b281e30eb2 0x18b40f1ccff0011)))) (q (q (q (w 0x23c20f2c01706fe 0x17d40c081d70212 0x1c6c291875f0ec2 0x894048844b023e) (w 0x4260f087370eca 0x4220f0c11f0e35 0x1b343ac4109825e 0xc6c0f2840883d3)) (q (w 0xf441e980d705f6 0x11c404985ff0d9a 0x1c9400b825306fe 0x1d640d0872483cb) (w 0xb402a873703ca 0x24401b81090eca 0xb742f8402d825e 0xb43a34055802e))) (q (q (w 0x4266148a86805b 0x1d840d0cc4d0ecd 0x81e10887b683cb 0x122104c48b000d) (w 0xedc38c4049802e 0x5c1e783cb0092 0x1db445c8646841f 0x83c00b8049000a)) (q (w 0x17242dd8d050126 0xe9c3d687d6841f 0x31a10dc5c90b76 0x196452f805b0606) (w 0x1c6c3ad86510b92 0x5ac02483b70443 0x24c2e4865d0b76 0x1d6410d80a1014e))))) (q (q (q (q (w 0xb422389bf005a 0x1cdc392802d041e 0xb422383fe8093 0x1d7c410820682d7) (w 0x10ec44787c8840f 0x1a743af875d0302 0x5c47683630b7e 0x5ac39b80470e36)) (q (w 0x12601680490c2a 0x2be11280af0eb5 0xbf443c843b0f11 0x14a42c1829b0f42) (w 0x23b41b185170a2a 0x16fc34e85a10c42 0x185439b81ff002e 0xb4024816b015e))) (q (q (w 0x2be5b3871a8093 0x73c0b5cc370e35 0xf64073875a841f 0x5c104421b8eb2) (w 0x1c6c10d87250413 0xb402487650086 0x173c5b387528087 0x252c3fa81cf029e)) (q (w 0x7fc321871b0eca 0x16dc0248043044a 0x522021c7370b7e 0x1d641ec83a70136) (w 0x26e00b80070412 0x252c17e8c0b0635 0x26c3ae87250fd6 0x15cc3b081610e36)))) (q (q (q (w 0x18840248765092e 0xb439b85a10d26 0x414296865e8137 0xcec1a8875d0f72) (w 0xcc41af83d901f6 0x58438d82090eb2 0x1439b87650ec2 0x1aa42b980ad0006)) (q (w 0x124016809b0b42 0x10e00b804307f6 0xf4c3af843b0afd 0x8c418d87590126) (w 0x1c940ff825308b6 0x1d943b0875d08ee 0x19dc2db80430e6e 0x12404d85bf0d3a))) (q (q (w 0x33401e4043805a 0x1cac0ff894b04a6 0x16dc2d086210f0a 0x73c5b3403d8b7e) (w 0x15b412f84c08093 0x97c21284c08137 0xa841238a850ada 0x125c3b287670dee)) (q (w 0x1684359862109d2 0x156207dc0430e6e 0x1acc1ef83e3077e 0x16843e586930d52) (w 0x1d1439d84770a56 0x1d620a4c7430e7e 0x15b410484ed01e2 0x252462686b30e36)))))) (q (q (q (q (q (w 0x14ac15087610b42 0xb40a487670eca 0xefa078c04301f6 0x108406887cb07c6) (w 0x1e8401e86930d66 0x3c429582a10b42 0xb40a487670eca 0x17ea01ec0fb0086)) (q (w 0x55408340d1980e 0x1dc068820505fa 0x1a7454283050a26 0x16fc31586a90cee) (w 0x148c29586710b42 0x1d0c3a2873b0692 0x346021876680ef 0x26a078c15b095d))) (q (q (w 0x1e84359842504b6 0x11b204dc2a10b42 0x1eda07dc01709be 0x26c07d871b18aa) (w 0x1e840e7825b04be 0x13a4003800b1292 0x1f12005c0170542 0x97c1ae872b060a)) (q (w 0x1094210825304b6 0x16fc3d086a90cee 0x2c29582a10b42 0x1dc06887650a56) (w 0x2e0168043007a 0xf4c248824113b1 0x9c05980248137 0x26c2ae82610dfe)))) (q (q (q (w 0x5c5c6879f000e 0x24c1b18406804b 0x164428b831b09ba 0x9439981ff04a6) (w 0x24a4372814f05da 0x10ec5c680e30fb2 0x1e2c3cf87930f32 0x1a7433b85a10d52)) (q (w 0x1b0c50340258b7e 0x1e443cb84670972 0x26e2d086930f12 0xc12068c3fd0f19) (w 0x12a43c287c50876 0x15b4212842101a2 0x5dc04d852b150a 0x941508949048e))) (q (q (w 0x188435486b30cee 0x1dc00585a10b7e 0x2e01e8043005a 0x9ec24f89970ed1) (w 0x16d434786a50a7a 0x962df869d053a 0x940bc81710dc5 0xf621d87a11662)) (q (w 0x1da400680350b61 0x80c13e827b0be2 0x16d40a686a50a7a 0x10e2df869d053a) (w 0xb1c45e833d09ed 0x1de23b825b04be 0xa1a005c00b0e8d 0x17c4360806f03f2))))) (q (q (q (q (w 0x2be0e780ae8137 0x14ac2b6827d08bd 0x1112068c01701ae 0x3ee392804109ea) (w 0x9120a4c11908dd 0x5220adc01708d6 0x1d94366875907b2 0x5c00585cf01ae)) (q (w 0x5c05c800682c3 0x161428c8888840b 0x1bba104c4c71116 0x924130815b0166) (w 0x7a605481e88437 0x124c175834110c9 0x222c2c289cf0a86 0x5c26d84c70412))) (q (q (w 0xa7403780f08413 0x6043db83a100b6 0x3c62f8875d0ebe 0x1d6c03c830b05c5) (w 0x19dc05380a10eba 0x16842df85f10cca 0x26fc10484390eb2 0x2dfc38d84e901e2)) (q (w 0x1e6016800b002e 0x9ac3f080770eb9 0x168434986210ec2 0x172a104c497028e) (w 0x9240f98b310092 0x1c0ad846b163a 0x1c6c2f88093002e 0x1e4016820901e2)))) (q (q (q (w 0x1260b087370eca 0xf640ad82490b39 0x24c10480f10e36 0xb402487590be2) (w 0x58439b876500f2 0xf7c1f1813c8093 0x1bec20c87a11662 0x1d843ae875b0fd6)) (q (w 0x1e4005802d0092 0x1d9c0b087370eca 0x8c631859c8093 0x17fc55883d107a6) (w 0x3192011c01706fe 0x68c2ce825b04be 0x8c3ac80a1000e 0x1c6c2f880930eca))) (q (q (w 0x78a011c01716fe 0x5c0564079802e 0x1d7437d8760815b 0x8c3b280ad0346) (w 0x584005802d0ece 0xf4c18e40238092 0x1d6407d85ff0e7e 0x1cec39080c90152)) (q (w 0x24c005802d0e86 0x4dc19484448193 0xe941bf80410382 0x26438a87590dfa) (w 0x24c39881b10152 0x249c39381b281e3 0x17242dd80fb0eb2 0x168431080c901e2)))))))) (q (q (q (q (q (q (q (w 0x12401181610be2 0x4da07dc02d0016 0xa6c19484a7073e 0x17fc17e8445081a) (w 0x5c1bf87250082 0x3fc089872e827b 0x3ec09e8759124e 0x2c02480c901e2)) (q (w 0x16ec04985a10c42 0xb401185f10b92 0x200c1f740c982c2 0x1bfc02085ff088a) (w 0x1ccc05480990eb2 0x8c2f880930192 0x1240b0800b005a 0x1cc438287a08047))) (q (q (w 0x173c28487368093 0x188406240c98046 0x8c2b980c90b42 0x16945468702818b) (w 0x1884542805b18ba 0x35c36640c98b42 0x67c10d871a81e3 0x5c15087a1000e)) (q (w 0x3c43b2875907f6 0x1cdc062800b005a 0x96c28840fb8046 0x17c4360817701ff) (w 0x8943b289490f42 0x2c39b80fb0542 0x3c438240fb8046 0x44e15087a10e4a)))) (q (q (q (w 0x1d9407687270291 0x1d642d0862101ae 0x31407d87370226 0x31600b800b0046) (w 0x1c1436080ff0be1 0x1e840bb80c50092 0x3ec39b82a11292 0x30e2005c00b0046)) (q (w 0x2c3a340238646 0x12ec19d84f08017 0x1d1c097800a8093 0x13dc0ee86d48017) (w 0x1d8423a85a10d26 0x92409586d4818b 0x32cc3b080c50ae2 0x642062c00b006e))) (q (q (w 0x31606283d3006e 0x24c38380c10ddd 0x1b140d885390df2 0x3063ad87370b9e) (w 0x158c2cd8461182d 0x19c0d585890a8a 0x1d7c0c0850d0422 0xd2c0eb87370b9e)) (q (w 0x27345cf80910e36 0x30439280850472 0x1d8400b800b018a 0x10c400a4067806e) (w 0x563ac844b0eb6 0x1364383406780ce 0x15843ad89f7083a 0x882076c0670016))))) (q (q (q (q (w 0x29c05087251572 0x1d641d380930152 0x19c1e9856701da 0x25406340678016) (w 0x16c02e85cd0f5a 0x1f8439b86ef0c42 0x1c6c3b080c786a2 0x2c042875b0472)) (q (w 0x19c2b88249006e 0x30439240678016 0x19e06280670183 0x97412c85b515b9) (w 0xd341a886ef018e 0x47c38d875b0ec2 0x2c03383f1006e 0x16d46564015802a))) (q (q (w 0xf941f0825d04b2 0x1d84377828f02a6 0x1aaa033c0850eb6 0x17344088d0508ca) (w 0x1884314805b00ba 0xcd43b086ef0fc2 0x15a4124854505d6 0x17f403384750ae2)) (q (w 0x8e438d8017010a 0x1de4347806a80cf 0x1cdc02d86ef012e 0x1f841358277043e) (w 0x27dc19a876103ae 0x17d43e988631a0a 0x1aac33786690c56 0x47c38d83f107a6)))) (q (q (q (w 0x19e112844b00ce 0x1d6c2e7844f0809 0x28405386510752 0x1d642e485bb1a0a) (w 0x304033c44b00ce 0x2c01b80c5002a 0x1d6a035c0150c96 0x54033806b052a)) (q (w 0x5601b844b0016 0x6a2033c1db05a1 0x93c0334015802a 0x1ae3c3835a80cf) (w 0x2c00a80858eb6 0xcbc012809a802b 0x10ec33b8685007a 0x1d743af85bf12ee))) (q (q (w 0x3a4012c00b0a9e 0x13a42b989bf0e6e 0x54035835b088e 0xaaa01ec75b0016) (w 0x11746324097816e 0x1c6c377861b012a 0x1b14310803f078a 0x25600b87370b42)) (q (w 0x10c0ed832f1661 0x106c0a2843b0cee 0x1d743b0875f0b7e 0x2c39b80e90a9e) (w 0x10e21d80428137 0x2c00a80950135 0xbbc52f403d807a 0x16cc31b85c30eba)))))) (q (q (q (q (q (w 0x105c01a800d0142 0x1cdc1d786c50832 0x1d642e486590cba 0x15ba01ec015007a) (w 0x1a5c2c9824708ea 0xf43ad40958542 0xf4035800a807b 0x26fc0d4403d8eb6)) (q (w 0xa745f9406b888e 0x19c44e8753013e 0x3a400687610e4a 0x16f42d086210d8a) (w 0x1cdc3ad806b0a46 0x37a035c03d002a 0x106c2e485bb0f0e 0x1ac042409b8eb2))) (q (q (w 0x106c012406b8016 0x1d6c39b84e901d2 0x19c021889c816f 0x1d743b087250ebe) (w 0x18842a780e90836 0x1d6c29185bd0b42 0x5400580b70e6e 0xd6a021c06b007a)) (q (w 0x1d6c04d84450476 0x54005806b0086 0xfb45044015807a 0x31bc4b1403d802e) (w 0xf2021c7611306 0x2d6c38d8043091a 0x1f8a01ec0170892 0x71c07e84210a66)))) (q (q (q (w 0x20b443184750ada 0x1c6c31186271016 0xa8462684b90632 0x11243af803d0ece) (w 0x180201ec7610122 0x48c2c282431322 0xa6c15082110ece 0xf42d086210632)) (q (w 0x5400580370ec2 0x108a01ec0170e6e 0x10e17282e707da 0x2724175837d0745) (w 0xe6400481690706 0x17142568329065a 0x1d9a035c4e10886 0xdc3b08787031a))) (q (q (w 0x1cdc01e806b0ebe 0xf600a800b0a9e 0x5c1bb83e91239 0x26e1f682e880d7) (w 0x27bc21d810112f1 0x4c44df89f70ebe 0x42205bc71b0e6e 0x6e445386f103f2)) (q (w 0x3063b382a11292 0x11c38d805d016e 0x1a7439b875d088e 0x2c4bb86850b7e) (w 0x9408c83a6818b 0x15cc09889bf07a6 0x13a439b84470016 0x11c38d805d0182))))) (q (q (q (q (w 0x1cdc00a80c50eb2 0xb0c026807a804b 0x35c410840f02ce 0x13403e407b802e) (w 0xa6c10881230c06 0x85c2bc807b028a 0x122c004800b0e6e 0x3844c4404d8332)) (q (w 0x1d9c15084b1028a 0x12d43af8301009a 0x6d42458009005e 0x1d8439b875d088e) (w 0x2f42f8402f8332 0x97414e840b029a 0x31ec377805d00b6 0xbc38d80f311e2))) (q (q (w 0x168431080150016 0xbe01287610e6e 0x1a7c1b183d50439 0x464614840f074e) (w 0x16fc34e873701ae 0x1802026c0170ae6 0x51414d812312c6 0x1d7c21d8301009a)) (q (w 0x1cdc3ae854f007e 0x5401e802f0eb2 0x622026c0170016 0x4644c482db0602) (w 0x12c40a280e501c2 0x1343b382a11292 0x1d742d08665036a 0x16f42e486590e6e)))) (q (q (q (w 0x1d6401287610a46 0x21ca026c03d005e 0x11423d876f0406 0x12dc29486c31606) (w 0xa6c14e85850b06 0x79402e805b0516 0x13438d81d718f6 0x943b0802f0eb2)) (q (w 0x1d7439b85a10d26 0x2d742b44025807a 0x5c1bf853f0c0e 0x4d46668206805f) (w 0x2c023871b0e6e 0x25240dc82cc807b 0x1c6c01e87670542 0x148c39b8225008e))) (q (q (w 0xa6c28e403d804a 0x1e1c005404598f6 0xb342718a7a809b 0x31343af81cf0e36) (w 0x1d9c150818d1292 0x148c01e8761009a 0x8942a780250e6e 0x2dc3ae40258016)) (q (w 0x111c2df869d008e 0x4c41e9819a807b 0x25dc342803d0eb2 0x2c00a8025006e) (w 0x92429485d2807b 0x49c12385130dde 0x1c943b3843b03fe 0xbac264875f0eba))))))) (q (q (q (q (q (q (w 0x188404d806b0e6e 0x111c2df869d0b42 0x53c5f080ae808f 0x7fc2168949114e) (w 0x1d6439b87250ece 0x16fc2db803d008e 0x9400a800b006e 0x268c2678984807b)) (q (w 0xfca023c4e11206 0x24dc4fb404d802e 0x145c2948363009a 0x5c21c84490a26) (w 0x1ae02e83b4809b 0x188403387f301ca 0x1d7c195807b8b42 0x7fc02680470ec2))) (q (q (w 0x1cdc2df869d0e4a 0x2c00a803d004a 0x1ec0af4047802e 0x16cc2f28c590ec2) (w 0x5cc007824b0b52 0x7fc216847101c2 0x2a449380310e6e 0x16ec2db869d0e4a)) (q (w 0x11c3ac85c90b7e 0x94005854f0896 0x1c1a023c573007a 0x23ba026c1b11322) (w 0x10ec03ec5130a52 0x7fc3ae804d0ebe 0x16fc34e87250e6e 0x1c92023c047004a)))) (q (q (q (w 0x1f8c04a404d804a 0x1084377824b07e2 0x49c05d8949048e 0x188439b87670ec2) (w 0x11c01e804d0b42 0x3c4c4404d8016 0x79407082a10d76 0x1cdc3b38761085a)) (q (w 0x16dc39289270062 0x1d642e485bf0b76 0x11c01e8025009a 0x1d840c6875e807b) (w 0x110c01b87370ece 0x542a780410f0e 0x136005803d004a 0x11c44a480d505b5))) (q (q (w 0x1e1c39b87670ec2 0x16842e486650cb2 0x1d6401b87250152 0x2c01e8025009a) (w 0x2560b983c8809b 0x1a63d6806907f1 0x26e1f8811107ed 0x12dc38d83e71685)) (q (w 0x1d9c160858516b6 0x1d7c20e841b0e0e 0x27c02f844b0eb6 0x5c18785c10d0a) (w 0x2be02587250e6e 0xa6c09f80530039 0x9bc1f8880d0e0e 0x173c377841d0df2))))) (q (q (q (q (w 0x2a404c87590eb6 0x1cdc05786a10126 0x316c3f9801280a7 0x106c157814b049a) (w 0x18642f28765083a 0xcc61c85a90b62 0xb1407487530df2 0x16fc34e85b70896)) (q (w 0x1d6c052809f03fe 0x1cdc02980af061e 0x5c49b401389de 0x10f40bf801a80a7) (w 0x1bdc26886e90a26 0x16fc34e81ff0ece 0x1fcc62e8c5a8037 0x16fc2db8c510d3a))) (q (q (w 0x149c2c140af83fe 0x35c41081670582 0x47c38d801b015e 0x2a404f80a50eb2) (w 0x1cdc3b280130896 0x93400788728037 0x8d401880e104aa 0x16dc00d85f10b22)) (q (w 0x1d9439b81ff0b7e 0x2d6c14d81b68037 0x180c0908c9f0b0a 0xbec39b875f0dde) (w 0xdfc36683d101ae 0x17c05480990eb2 0x5c009801b0126 0x2be1ec805480bf)))) (q (q (q (w 0x1d9405781d50eb1 0x6e009801b00be 0xfc42e989dd0795 0x25411a405f84de) (w 0x2560ff8bdb01c2 0x2643ac805f0ddd 0x1cdc0ff80930152 0x33bc576405f802e)) (q (w 0x2084124800f012a 0x17c45ed82350062 0x1a7439b81ff00be 0x6c22585bf0b6e) (w 0x1bbc1f885fe80bf 0x24c05480990eb2 0x46c365866c816f 0x1d7c06b81ed0302))) (q (q (w 0x10e4221840f1452 0x1043c3804307ea 0x2d6c38d804b06fe 0x33ba021c0170e6e) (w 0x1c7c5ac8aed04de 0x2dc021875900aa 0x6c02f8b5b0e36 0x4e27780170026)) (q (w 0x6043b485b30fa1 0x47408a81408037 0x1c9406187590152 0x2e8a021c04b0026) (w 0x2de124805f823a 0x2ee02f826f0aa5 0x712021c0430e6d 0x53c08b871b03ce)))))) (q (q (q (q (q (w 0x16dc2de8249085a 0x4742df85230b22 0x7fc06187590152 0x1d9a05ec04b0e4a) (w 0x306096876107d6 0x4942d28619055d 0x17402d81f503fa 0x15cc08a87b70742)) (q (w 0x4b438d82c50182 0x30602580130e4a 0x92427f808101a5 0x53c11a823303e6) (w 0x196c17589c90052 0x110c270832d0652 0x2bb409486ef0caa 0x16dc38d80a9023a))) (q (q (w 0x1c9406187590b7e 0x10c0608013034a 0x14a40de40298096 0x1d9430883d90396) (w 0x6a437082c10f52 0x168435481250e0e 0x4c06187590096 0xa402180c10886)) (q (w 0x9240a781c48027 0x16fc2db8591046a 0x4a014c5230b7a 0x1cdc01b801716b6) (w 0x10e5f08c528027 0x16dc27781ff0fe6 0x12c009875f0b7e 0x3061f5878a8103)))) (q (q (q (w 0x5640e988cb0469 0x31607280c106c2 0x183c063c3db04cd 0x11bc057803915b2) (w 0x3142ad879918ba 0x1d7c0c0804b058a 0x16f42fa85bf0b6e 0x38406b80a90a46)) (q (w 0x17242dd805d124e 0x1042062c0170e36 0x34e00b88ab17d6 0x2bdc06ac1d31195) (w 0x1c341b08159046a 0x39402e80c501a6 0x2a449388ff01ae 0x1d643af818109de))) (q (q (w 0x16ec38d80810082 0x17d42df85b70b92 0x11142e086850a46 0x1e12062c0130096) (w 0x2fdc11940c18182 0x37e1b08159039e 0x4543db829b0182 0x148c2fa85bf0b6e)) (q (w 0x3060258725023a 0x6c1ba82e10649 0x37c32786450c76 0xa6c00085ab0b52) (w 0x1edc02e805b03fa 0x1c9405481150742 0x16dc2fa80c5023a 0x17242df85230cb2))))) (q (q (q (q (w 0x12c1fd80410eb2 0x2043af8013088a 0x3bc394401b8e36 0x2043af804b04e6) (w 0x3422062c01b0e36 0x1bb2076c77b07d6 0x16c3ca818101aa 0x17c41d080a5045a)) (q (w 0x17406a40ed81da 0x1dec1b0815918a6 0x16fc2db87bb01ca 0x232a077c5230bea) (w 0x414348839502f2 0x1bb430e86a3055e 0x8a402d8c5d0ce6 0x2940f981f5045a))) (q (q (w 0x17c41d087b7013e 0x1aa4076857301de 0x111416280c50b42 0x2043af81810026) (w 0xaba00dc01b0e36 0x15cc62e861d024a 0x1edc06081f503fa 0x1c9408a80a90742)) (q (w 0x1c6c00d80c30eb2 0x1d7c009804b058a 0x88c23d88728037 0x145c289857f00e2) (w 0x16fc34e8677050a 0x20604985230b7a 0x5bc1f8801d1019 0x4fc068878904de)))) (q (q (q (w 0x1e2c42d86f50972 0x1a742d086b30026 0xdc2060c7590b7e 0x31628b85130722) (w 0x2a0c32980c10876 0x24c05480a50132 0x38407485bf0d3a 0x2ff428940c183fe)) (q (w 0x3c2d880950876 0x6d40608bdb046a 0x3942df869d0b6e 0x2007c1ff01c2) (w 0xe441b8864f0cae 0x145c28984270a52 0x3c3c283150876 0x1a7433b85b703fe))) (q (q (w 0x39407480130b7e 0x77c4fd400f81c2 0x216c37a8789027e 0x278425040958026) (w 0x5c25c85c10d0a 0x9fc21385928183 0x16fc2db80c10502 0x1d9c06b80e101ca)) (q (w 0xf6c04a87610ebe 0x1d6405480af08de 0x1114025800f0082 0x4c277801b0ebe) (w 0x1a2007c01701ae 0x281c54180a500ae 0x1dec68484b90d86 0x6c3af800f0f76))))))))) (q (q (q (q (q (q (q (q (w 0x17242dd85a10d26 0x3312007c01309de 0x15e00b87890e82 0x15c29584830591) (w 0x1e2c37a82a50b5a 0x31421d87850eb2 0x6142d280010c9e 0x10437c81ff0ea6)) (q (w 0x1684354804b07f6 0x1a63ac85bf0d3a 0x16b404d81551919 0x144c61c82230102) (w 0x7fc3a9843b030a 0x16fc34e86770df2 0x2062f88099014a 0x307c01a80330941))) (q (q (w 0x168434984b90d86 0x27f204ac5c10d0a 0x26c137816f003a 0x20d200ec0930096) (w 0xf8c1ef83730046 0x4fc00e879f0df6 0x1bfc20c841d0e2e 0x12c04080950f02)) (q (w 0x16ec493865d0ebe 0x264052809f0b92 0x1a44ba87950be2 0x24c04f80a50132) (w 0x3c49385f10eb2 0x16ec00d875f088a 0x3e00984ef0b92 0x1dbc3398a7d04e9)))) (q (q (q (w 0x14a45a8816d003b 0xd8c4da85830f86 0x34c20782c10502 0x1114025878510b6) (w 0x170434285a10d26 0x8e00b80d70026 0x7fc21d89690a2d 0x1a600b85bf0d3a)) (q (w 0x10ac19b844d0091 0x2a0c329866106ea 0x172432c85a10d26 0x38406d85c10d0a) (w 0xdec22c404981d2 0x16dc0ae82f3046a 0x122040c5bf0cee 0x2a4237808107aa))) (q (q (w 0x12c03480410eb2 0x12600b80d70ae6 0x14a45a8801d16c1 0xb0414083630b06) (w 0x12457b80d3081e 0x1a14222804b0046 0x5c06b80130b82 0xcdc21d8786803b)) (q (w 0x1b0c625865f0efe 0x5b429484b70492 0x1b241c985830b0a 0xb044da86d906aa) (w 0x743dd877b03de 0x1a4c33280db01d2 0x170434285a10d52 0x13ca00ec5730026))))) (q (q (q (q (w 0x9542418ac502e2 0x29f438682a30b5a 0x126c3c286f500ae 0x432780c50876) (w 0x7fc3a981850b4a 0x1a4c02583fb0082 0x16fc34e85b70b42 0x63ac85230b7a)) (q (w 0x1d6c4428a7d0ddd 0x27c05280990002 0x7449385f10126 0x13bc2e485bb001e) (w 0x6c3af8013088a 0x21ac53e885a8003 0x3e00980010036 0x2fc414084511855))) (q (q (w 0x1c943ac80b7122e 0x166200ec04b0186 0x1c943ac801d0866 0x12c06185bf0b6e) (w 0x12636786d6803b 0x1d7c024801d0ec1 0x3e00780010036 0x3a400980230eed)) (q (w 0x128c19c8324803b 0x194c1ba8451093e 0x740ae8a830c92 0x245c5f88bdb0502) (w 0x384007805f0492 0x6c3af80e901ca 0x196439287590152 0x1a142df85b70b92)))) (q (q (q (w 0x12c00080c30b82 0x760548140801f 0x245c0f980bb09f9 0x30c3ac805f0492) (w 0x16dc222804b0e4a 0x1c94007801d0b7e 0x47406187590096 0x209c009801b0002)) (q (w 0x600d8001023a 0x2f8411a400f807e 0x16dc0ff80428037 0x4c007871b0b7e) (w 0x9243ff401d8096 0x1b5414d8ac50286 0x16437c8be10dde 0x12c00d8099003a))) (q (q (w 0x3c2df85b70e36 0x1f6a00ec1ff0026 0x1d84011c28101aa 0x7a402e801b0eba) (w 0x16fc2db80d701ca 0x1bba01fc5230bea 0x17fc1bf805307de 0x249c04980990eb2)) (q (w 0x17242dd803f0be2 0x8d402e8022807f 0x1eec3bd886d0232 0x16dc02580e901ca) (w 0x4c29185f50b7e 0x115423b87648047 0x1d743b08be1010a 0x16c01585bf0cee)))))) (q (q (q (q (q (w 0x8c2f8809f014a 0x125c025801d007e 0x4c007871b0002 0x8e1f182ce803b) (w 0xaca00ec01d09dd 0x11dc13340438272 0xac3078455065e 0x8cc17f81f518ba)) (q (w 0x1d843ae8be1046a 0x19dc2db804b058a 0x2a402d805d0b7e 0x4a4021800f0e36) (w 0x1d640098001092e 0x12c00e87250186 0x30c05887588003 0x5c5bf8000801f))) (q (q (w 0x1344069878a803b 0x314c436815910b6 0x1fcc0ff80d701d2 0x16fc2db81810096) (w 0x10e00985c10d0a 0x154057860b018d 0x8cc61481770eb2 0x2f841b0804103ea)) (q (w 0xb143ae85cf0036 0x17d42df85b70096 0x10c08c805d0a46 0x106c157401b8026) (w 0x10430c875b083a 0x7d43ac805b1872 0xe843db85f1124e 0x17242dd80430036)))) (q (q (q (w 0x4c222804b058a 0x1d7c00e84ef0e36 0x6e00b8001124a 0xa200ec0430e35) (w 0x47400084df03ce 0x1c9406187590152 0x1d7c00e804b0036 0x76025872503fe)) (q (w 0x6c00e84db0179 0x79c306401d8002 0x1d72014c11d09be 0x4543db829b01be) (w 0x16fc29185b70bea 0x43af80290e36 0x1d640548013023a 0x6c02587250186))) (q (q (w 0x10e08a801a8053 0xcbc16b829b0391 0xbfc119802b0492 0x2bb43ae8be103e2) (w 0x16fc33b85b70096 0x2a408e805d00b6 0x12c39280c30eb2 0x125c09c871b0086)) (q (w 0x4009801d0052 0xbd2000c7370036 0x2a4052809f039a 0x8040fb81828027) (w 0x16fc2db823500ba 0x8d404782328037 0x46c018815900ba 0x152200ec7d30c12))))) (q (q (q (q (w 0x2b92014c0170702 0xae3ae8765115a 0x1da2021c0410eb1 0x1a7428b836317aa) (w 0xf3a024c0170b7e 0x5c2084057802e 0x17e00b840c80b3 0x103a034c0170795)) (q (w 0x5c2c54081802e 0x26e00b8ab0811f 0x1a058c0170a95 0x5c39c4007802e) (w 0x2f600b8cfe816f 0xcc2060c0171781 0x5c3a040c5802e 0x34600b846e818f))) (q (q (w 0xf0a00fc017003d 0x5c24c40d3802e 0x36e00b84d681ab 0x1c6a00bc017032d) (w 0x21c438d40df82c6 0x3a6463871a81c3 0x1c6a076cb1d0e35 0x6d443f40ef954a)) (q (w 0x3ee0da823e81e7 0x1c6a07fc7a50e35 0xee438d406580ca 0x4262be871a8203) (w 0x1d6205dc0bb0e35 0x12dc2ca41118186 0x400541139686 0xbfc0558bf48017)))) (q (q (q (w 0x29c208bc159046a 0x47e39d87db0066 0x47c0ff81170bb9 0x31ec03388f1043e) (w 0x17d42d0862103ae 0x16fc34e85230c12 0x47e0008746822f 0x11d4134833d09e5)) (q (w 0x168434985730116 0x1d62045c21f03ae 0x19c478808b022e 0x15cc2a7890518f6) (w 0x1d8408f85a10c42 0x2c0a384970f0e 0x45e00088e68117 0xf408f408b8116))) (q (q (w 0x16c035403d8002 0x48608b803c80d7 0x13ac3ae801108ad 0x19dc258838d1312) (w 0x39412589490b7e 0x168431082470e0a 0x7f411387610542 0x148c2de824b0bb2)) (q (w 0x1884123894902ee 0x125c3b382a10b42 0x484005808b0a9e 0x52008c737023e) (w 0x4439b811f007e 0x45c09082250002 0x430f40118106 0x460488010807f))))))) (q (q (q (q (q (q (w 0x22e05581570469 0xa2055c1d709e5 0x3940d6402987e2 0x245c0b98427105e) (w 0x148c30480a9085a 0x14ac29981ff0222 0x10ec28b836f0a26 0x4440ff85bf0d3a)) (q (w 0x48403e86d08243 0x215c21d81ff017e 0xf42828469007e 0x442df869d0002) (w 0x145c1908412807b 0x1d443a788c311ee 0x1a142df869d0eae 0xa443c2407d8b82))) (q (q (w 0x4860f0803c817f 0xa6c2c1852901b5 0x60404e85f70eae 0x1d443a781ff07d6) (w 0x148c2de80010e6a 0xb206dc0110242 0x4023402d8002 0xd44261404781b6)) (q (w 0x1f8425280ab0496 0x1cf439f87450972 0x168434986210896 0xf4016854f01b6) (w 0xb609080470022 0x1ee626807b0f25 0x1ec3cc84d10f19 0x484023802d03fe)))) (q (q (q (w 0x82a016c0db0022 0x54443940478972 0xa0c0df829d0146 0x6043f9809d0062) (w 0x7fc04585f5025a 0x44400885230c12 0x1e3408a87f280f7 0x48406d873700f6)) (q (w 0x222016c02d0022 0x59203dc02d044a 0x226005807b01c2 0xd44328830d0d2d) (w 0x2c2a78397020e 0x1cf401680010e6a 0x442d0862100ce 0x1d1439f80010e6a))) (q (q (w 0x75c081408b8112 0x439a873f0116 0x402287348147 0x22c39f802d0146) (w 0x92c349820a808b 0x3340eb88f10b42 0xd4412781068147 0x75c4a788f118f6)) (q (w 0x4439e80450e8a 0x22c39f80010e6a 0x4026403f807e 0x11140008747008b) (w 0x136005807b0022 0x4b42e086850225 0x1ec21c8089009a 0xfc01680110016))))) (q (q (q (q (w 0x115a03dc767009b 0x13ac3c1815d05e2 0x1084487850112fa 0x148c2de838d031a) (w 0xa844a485bf0cee 0x1884123824f0496 0x76402140898b42 0x1c1407280890ef6)) (q (w 0x89403d82a1048e 0x2c2a7803f005a 0x16843108445023e 0xb608f80450022) (w 0x47c02681a1007d 0x89c2574043805a 0x1e840fa804583fa 0x1e6416982a1114e))) (q (q (w 0x47c026803f0086 0xb608b8011005a 0xb201fc43b0595 0x1363b38043809e) (w 0x16417583431861 0xe9c1e98571091e 0x10404781e90eb2 0x11141128001002a)) (q (w 0x73c01e802d0956 0x1c1406b82491292 0x168431082470542 0x2c02687370022) (w 0x744035400b823e 0x17d4689878b0fb6 0x1cdc00880430a46 0x27200ac11f0016)))) (q (q (q (w 0x2c3af8181008a 0x54123824b0542 0x1cdc00885a10c42 0x2e00088e7023e) (w 0x2e00580370059 0x1c92008c21f008d 0x9408f400b8016 0x608b80010016)) (q (w 0x23cc000400b84f2 0x960008771002b 0x302016c7710001 0x1e2c25c84a10642) (w 0x7cc18a80490876 0xdb434380f5087e 0xf600085bf0d3a 0x1063c485ef0f3d))) (q (q (w 0x1e4c21a88790f81 0x1684354872d0f22 0x1a1c21d866c8087 0x10a43c5404586da) (w 0x1e5a022c045008f 0x1140bd40418082 0xf60be875f007a 0x1cac3a68067020d)) (q (w 0x8c3b385ef0952 0x19c2024c5a10c42 0xd8c02480bf0d6a 0x1140bd80f50102) (w 0x239c00080430082 0x201ec17d007a 0x83c07e4041951e 0x168434984770fb2)))))) (q (q (q (q (q (w 0x11e4023836d0cf2 0x1d7c020817b106e 0x1160a38025007a 0x12a429d82fd0e65) (w 0x11c14d86f2808f 0x10c01e85a10c42 0x1d843b288e70002 0x960a38025008a)) (q (w 0xf63b385ef19a9 0x414c80870101 0x1c0404f8c1e8087 0x3352022c429001a) (w 0xcc25c80450d86 0x1d842d08693007a 0x10c06b85f10ece 0x2ec00a8041005a))) (q (q (w 0x9601281470ebe 0x2022c1950001 0x3e40004047833a 0x13607b80008093) (w 0x202cc0f50001 0xa4c000406b851a 0x22614b800080f7 0x2045c2bb0001)) (q (w 0x2c0c5408f8532 0x2ae1068000813b 0x205fc2b50001 0x217c00040cd8572) (w 0x386469800081b7 0x2072c9810001 0x29d400040f5941a 0x3e64e5800081ef)))) (q (q (q (w 0x207ec00b030d 0x1a640004103938a 0x45635c80008227 0x208bc2b10001) (w 0x2c15640ef81de 0x3ae00580ea823f 0x2090cac70001 0x3ec000408d811a)) (q (w 0x186030800081f7 0x2091c3690001 0x3fc00040c18182 0x49e379800081ff) (w 0x2094c7730001 0x194000401f803e 0x4ae099800080cb 0x200cc0190001))) (q (q (w 0x20f40004131916a 0x4d63de80008267 0x209cccc70001 0xcfc000413d870e) (w 0x5061098000827f 0x2080c1010001 0xadc0004145966a 0x52e00585da8293)) (q (w 0x20a8c3090001 0x203c0004017802e 0x61a2800082a7 0x720abc00b0b5d) (w 0x118c060400b8016 0xc84060401d8116 0xf43b384b90942 0x145a01ec36d0d0e))))) (q (q (q (q (w 0x27c037807106ba 0xce01980fc8183 0xf207ec3110f25 0x16401680fd0066) (w 0x35c2f880c1001a 0x31b42df869d0086 0x54016804300b2 0x10ec06a403d828e)) (q (w 0x98c23486d100b2 0xb401e8597025a 0xdb43438025002a 0x2bc3b24025828e) (w 0xb63ac87250152 0xdfc06780d30011 0x1fac65a8b5e807b 0x1d743b28c4b0492))) (q (q (w 0x14a4021c5a10d52 0x11143b0868b005e 0xbc3c3802c805f 0x17a016c025028e) (w 0xf2017c1370712 0x327a01ec37f017a 0xb401286cd00b2 0xbf408b874680bf)) (q (w 0x18843b280890536 0x1c943e989870b42 0x8d205ec7590a46 0x33e30480a902d6) (w 0x7cc0208cb514e6 0x1cb41cb872281a7 0x69c067872f0e66 0x23c14d81f301a6)))) (q (q (q (w 0x29ca067c54f0112 0x33c06b8059124e 0x2f429187d30eb2 0x51c00a802d00be) (w 0x3c3864025804a 0x4941a98b770e2a 0xb606181410082 0x7cc3a382530b21)) (q (w 0x98c02c808f0152 0x44400a802d016a 0x98a016c0250e4a 0xb400a80bb0252) (w 0x33464f4025804a 0xb603d808f00b2 0x145c12487a11185 0xa6c1028363048a))) (q (q (w 0x1d9404480c50102 0x1062df869d0096 0x1ac64f8a9f0385 0xb40f9804100b2) (w 0x2b4001800501be 0x51c0128015003e 0x4246598312805b 0x37c07680e9019a)) (q (w 0x23c032804d0012 0x9400a812900f6 0x1e84124866a8083 0x2240a8829b00fa) (w 0x2982026c1f30096 0x73c0d582d10b0a 0x3fc06f82490386 0x134024806b028a)))))))) (q (q (q (q (q (w 0x51c02585a10c42 0x10400c80150252 0x70a016c025005a 0x19400481a701be) (w 0xb405585c5022a 0x940a38445002a 0x144012804b11ce 0xb63ea8788804b)) (q (w 0x25b417e80f70e51 0x148c315829b0116 0x3e413187650083 0x5404480250116) (w 0x17e00a80e0809b 0x22a402f82890aa1 0xa6c3b2804d004a 0x239a026c0150112))) (q (q (w 0x13600a804d01c2 0x13ac2ac85290b0d 0x94c25b85a10d52 0x10c3b0405f9296) (w 0x2622021ca430a52 0x17c04f84a1006a 0x1684071836d0d0e 0x3404f8033001a)) (q (w 0x1043a385f10e4a 0x10c3b287610ebe 0x9402680d7028e 0x27c04a87668067) (w 0x25d43af85f1014a 0x51c3b080331152 0xce02680d7004a 0x1d843b3800f0a61)))) (q (q (q (w 0x1c9447381410eca 0x3e01280330186 0x10ec0a984010ed1 0x16fc34e875f0e0e) (w 0x22c044875d02fa 0xce3ad80dd0e0e 0x54c3834041828e 0xfc4034841d010e)) (q (w 0x1f4c08d80930dde 0x26439240438a46 0x46c3ad8043009b 0x10629187d30082) (w 0x1043ac80330275 0x1e1c0a385230fa6 0x7aa019c025001e 0x1bba020c069146e))) (q (q (w 0x1d64026804107e2 0x35c08d813b0126 0xcc3c385230fa6 0x5d2019c00f004a) (w 0x10e61c80130cf6 0x6a2026cced0f9d 0x239a019c0250066 0x14400780330176)) (q (w 0x15c3b68236801f 0x324c0734033840a 0xbb401987470eb2 0x19e4025843b1252) (w 0x2b4002876106da 0x1d7c3ad87650eba 0x1a02bc04b11ce 0x9402b8765027e))))) (q (q (w 0x1532003c147001e 0x3b404b80090202 0x2ac09e81130ba2 0x940a38445000e) (w 0x35c0474007801e 0x6604980190be2 0x70c020836514d9 0x37c06680ff02a2)) (w 0x5400c80b70006 0x7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980336779),(1,344407132413706353720341503577483565711392),(3,16644882478),(5,130870426294833415283015702),(7,15436529710),(8,7464236255425580095622086169927728),(9,324298209524637706),(10,1400878),(11,12282126450),(12,1121496923938938912),(13,284758549830665695489943715862),(14,139102919155869),(15,1499250),(16,70730646814484620961644594),(17,66528037380128),(18,15436832814),(20,1121516718168154259),(21,111834936590385507417808946),(22,9150639029324633497699),(23,76472638732920062295376022),(25,569518312461435688780058009715),(27,1974503),(28,1360118426701742121),(29,74962256289173870957944864),(30,623996741834741925980799418482),(31,503677388511116232134092354735288500035639),(33,7261399777570449922920242401697802),(34,1925291),(35,15771984011),(36,14698111115),(37,1581239),(38,9298240005718479364138),(39,16980516919),(40,1974318),(41,129207314825421),(42,986336702744494102),(44,14698127515),(48,129206375235699),(49,13872496542763753201751),(51,11806425149669825126432),(53,12685041819),(54,131954280636463),(59,7464233779847732975262144062267449),(60,1053962723421995142),(61,12617924778),(65,1974507),(66,16711893106),(67,116010692010099),(68,12617859226),(70,12953321617),(71,11946770586),(72,1925351),(77,1035946125889290374),(78,163834346430474),(81,34156139360236095259664416),(85,12282388594),(86,1117024664419754118),(87,986354844686352406),(88,1135041810701279347),(91,69521278376613707965841523),(95,16980123837),(96,111834272426507672301527059),(99,1080992019110355094),(100,37783396267782815871025158),(101,12953255969),(102,2072765),(104,986372986695770134),(109,101167351931027),(112,12953403546),(114,16174817440),(117,34457706651298199509360650),(119,12617670702),(120,120410952581147),(121,9187564043226314096687),(122,2072811),(125,1035946124077326383),(129,129207314825355),(131,562989540202487848),(133,1058466323452584050),(134,1892464),(135,833228057832972320),(136,704545),(139,1581245),(143,558479892388577308),(144,16174817464),(145,1139547061542723736),(147,103366308216947),(148,14698234013),(149,136901547188390),(152,16175161570),(153,139101174382746),(154,1058466321237368946),(156,2072817),(160,16980295873),(163,1925166),(164,100616723734642),(165,34457595885250522737139744),(166,27112407080),(170,13208413748962376736809),(171,513443896047763474),(178,238),(193,32340684347767820887670790),(199,2066283061724913549334),(201,1785885),(212,2064602),(223,11142342363015744405542),(240,1892398),(244,986372988440338455),(253,307043890308155370335036063782),(261,911160140858078926698029940784),(266,100067571810419),(350,1035946122064060530),(357,503677388511116232134092336718141211484215),(362,139101174235281),(382,11806461178467179749408),(384,63229100089351),(399,9187464955233519591538),(407,1612345298024603689),(429,2064475),(435,47834259308566),(438,424),(447,120410953375858),(503,119311441690777),(527,675614719956541479),(547,15436898419),(548,15705333875),(564,126456722931745),(569,1499200),(579,891425031574052344718489354278),(617,1017933926738837618),(653,132506923524311),(654,139104932561010),(657,432),(658,138548934615101),(719,1139534964968824946),(720,413),(723,13651153631026661179442),(725,218254266155014),(731,3449143),(735,420),(747,26374209576),(756,20065976360),(760,2147696662),(761,3481903),(762,3547439),(772,3547447),(779,1693419988129865753),(786,74962256118053577792282656),(792,3219787),(796,3318087),(801,9150666024530427109408),(817,14943150779229098213398),(819,517972787932479526),(825,1139547610090455154),(827,3449191),(828,3481959),(833,986407080079450226),(838,1139547061341356147),(846,3449203),(870,120410952908914),(873,1062978718233084019),(886,26391433527334),(891,138555109056627),(900,891425033308082321392344514600),(948,58830449360938),(949,111834272426527470155358258),(951,63779392602162),(963,16980582514),(996,517973337956999210),(1001,3547423),(1004,108203325485551235583762470),(1005,11142297321521979711530),(1008,11806425149669892284448),(1013,136352328237113),(1014,7261682063566002567025611843829807),(1018,11437526296992653131814),(1020,1080995317913796655),(1035,12953460783),(1048,1121496924475826326),(1067,12886147105),(1081,234209172063862790),(1106,16980082797),(1108,138553096323126),(1134,11437233557518913232918),(1139,1572897),(1144,508942495779250208),(1167,109413756493959),(1189,544971292731113504),(1191,563012083009585200),(1198,1040432681274515591),(1210,138553901924454),(1275,136903762043084),(1330,16980517057),(1347,1747432393037717551),(1350,1819489987075645487),(1398,1179695),(1424,16913219740),(1432,35737886392352),(1452,14362542169),(1520,126456051392551),(1526,9150620988537844391975),(1528,1396163716999208998),(1530,747731501535123798469728419846),(1564,213858702778378),(1568,35738154827808),(1582,27179474962),(1586,28590456766482),(1597,508942496047685664),(1601,292762566370123794),(1606,138555109884024),(1612,1278077),(1615,2064540),(1643,108203104088588605979025455),(1647,3210026233591258021926),(1654,138554573144173),(1667,16913014929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568941 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xe00180cd01dd 0x33403d81f30ed5 0x51c00a85bf0d3a 0x1c01281a90006) (w 0x12c4738051001e 0x5245904003801e 0x51c2228673002a 0x1c00180ab004a)) (q (w 0x5f40444003801e 0x3600685f0800f 0x26a001c1e10005 0x854043807f000a) (w 0x132002c1330282 0x384002817d008a 0x3e5f081be800b 0x3a00ac5e90139))) (q (q (w 0x1c007c36d0be6 0x1e3a38c7b0536 0x960fb824b045d 0x1400180070ec1) (w 0x17cc01c8c64800f 0x5f4047403986da 0x7cc10081f70072 0x1d340ac8bf1046a)) (q (w 0x4bc05485bf0b6e 0x1c00187250222 0x1e0418005800a 0x60c0fb852f0041) (w 0x7ec00d80c1014a 0x1fb40ac847f0cce 0x1d343aa87230e9e 0x16fc34e836d0cf2)))) (q (q (q (w 0x860dd894a8037 0x317201cc00317da 0x1e4454687f50402 0x1360fd86668083) (w 0xdb42f987db0082 0x1062df85b7004a 0x2cc44a5802d0595 0x19e427480410372)) (q (w 0xb62df869d06da 0x1fd44a582011905 0xe4012802d0f12 0xc2df85b70ae6) (w 0x15cc003801b0e4a 0x6e001800514ca 0x1d7a016c04f0e45 0x2cc201cc159009a))) (q (q (w 0xe40dc875f007e 0xdb433c854f09d2 0x15cc3ae85bf0d3a 0x6c098802d0e4a) (w 0x14223800314ca 0x2a1c61c82328037 0x1d1c3f580251296 0xb602d85bf0b6e)) (q (w 0xe60fb824d045d 0x10ec100815518c9 0x19e401c875f0056 0x16fc34e85b706da) (w 0x1d743b2800302b2 0xc0401a88728057 0xac39240358ed2 0xd200dc01b000e))))) (q (q (q (q (w 0x1cc10c832f0306 0x10c2f88233046a 0x10ec66b8667060e 0x56402e805b0ebe) (w 0xdb433c854f09d2 0x1d7400185bf0b6e 0x1c94002801b000e 0x92409088e6800f)) (q (w 0x1c9405481590466 0xc2df85b70222 0x6c07284688037 0x16003811d000a) (w 0x232003c3070025 0x45c09340138286 0xaa400a401b808a 0x1e1463d800f00ce))) (q (q (w 0x188424b878b0e9a 0x19c5fa400f8b42 0x1d1c3b0802503ae 0x27c02d800f02b2) (w 0x1406b85f1001a 0x17cc2d086210036 0x20c2df85b706da 0x2fd2006c7250006)) (q (w 0x3e033824b0456 0x3200ac14305a9 0x1c333400d81ea 0x1d740ac875f19ae) (w 0x16c2f8836d0cf2 0xc00280d7001a 0x3c3f040058e4a 0x27c3a3876100da)))) (q (q (q (w 0x1684310805d0be2 0x1c1a003c5230bea 0x3643ad8089003a 0xa6c0a68c5d0cc6) (w 0x1f8463d80670496 0x168431087470ec2 0x46406b85230fa6 0xb2003c003000e)) (q (w 0x3cc3a387650042 0x11240028003000e 0x7cc06b8132800f 0x92404c82310236) (w 0x205c00a82d90dde 0x148c57687d30c12 0x1c940018007017e 0x1b4a003c0050122))) (q (q (w 0x12006c32d008e 0x341c3a3400f8122 0x2bb43b08ced0146 0xc00380050896) (w 0x1c940028037001e 0x340d78088800b 0x12003c049008e 0xca4030400d88e6)) (q (w 0x2c4063856913ee 0x3ec00380090172 0x43c2b540078006 0x3e05c80b1018e) (w 0x2dc00480470031 0x1d1c07d8007001e 0x14025809101ea 0x1d92003c7610006)))))) (q (q (q (q (q (w 0x31ec349875d00ee 0x1d1c007c5a111e2 0x1424b80030096 0x1d842b98091000e) (w 0xcc0228128802b 0x2b448f87650a4a 0x3ec4788c7b0492 0x1d84001804b0e8e)) (q (w 0x140488007002a 0x16ac05085f0800f 0x27404485eb01ae 0x16c02e86ed02fa) (w 0xa6c0958759029e 0x23c463d81d70492 0x12c3a38761092e 0x5600380050006))) (q (q (w 0x15cc3a3800f0ec1 0x125c00180050096 0x18a007c0150122 0x1d743b287590dee) (w 0x3c3b085a10d52 0x1e0488007002a 0xa6c10f88a50415 0x16844788c7b0d26)) (q (w 0x153c0b287f90896 0x14003847303ae 0x64c08f400f8006 0x36c00485730002) (w 0x96c12486ef12ba 0x23c463d825f04c2 0x107c22940018eca 0x1f6423b80b3004e)))) (q (q (q (w 0x1d9401d8aed0876 0x16fc33b80ad0eba 0x11cc00780010ebe 0x1d840038003000a) (w 0x31ec34980108003 0x1b43af85a111e2 0x12c22587670e8e 0x40038003000a)) (q (w 0xcbc083400f8a9e 0x253c21d867706a2 0x1d7c2df88f118f6 0x1d1c0eb875d0ece) (w 0xc002804b001e 0x41a003c001000e 0x23c463d802304be 0x12c3a387670eca))) (q (q (w 0x40018005000e 0x1e01b80018ec2 0x1c22007c1390001 0xcbc2eb812b0cfa) (w 0x310459882a90492 0x462df86770a9e 0x12f419286310cf9 0x6ec3e48769090e)) (q (w 0x7441ad805b0372 0x16fc21d86770022 0x11cc3ae875f0ece 0x3c041854f09d2) (w 0x40028003000e 0x1d403985a6800b 0x1a742f8805d0192 0x1c43b7400f8b7e))))) (q (q (q (q (w 0x174064401180de 0x2007c00f0022 0x4600384470262 0x560dc81bb0099) (w 0x54620829b0d19 0x443ae87670ebe 0x1400380030002 0x1bdc0074001801a)) (q (w 0x3400085730eca 0x322000c003000a 0x2bb2002c0a1014e 0xc000811d011a) (w 0x1c4738000800f 0x1c92003c01f0003 0x1d1a006c6ef04a2 0x148a007c0030c4a))) (q (q (w 0x1d7404c80118016 0xc00086ef0e4a 0x34478810c802b 0x363a388570006) (w 0x3600688570029 0x3200ac0010f0d 0x428e400d800e 0x1d9430b86ee8033)) (q (w 0x14a439285a10d52 0x2fc02580190246 0x40854019801a 0x6c02989f68037) (w 0x1d7200dc00106fe 0xc00085230016 0x326200ec0910017 0x1d9c00086cd00b2)))) (q (q (q (w 0x2d6402a401f8032 0x2640d4801f0eb2 0x12c39286ef0032 0x440014019801a) (w 0x32c00c40118002 0x2f8466f400d801a 0x1d64054801c8033 0x2200dc7250036)) (q (w 0x20c409a80170166 0x6c000800d0156 0x40c3418008802f 0xfba004c00106fe) (w 0xdfc15e800900a6 0x26048800d0002 0x1d1c0eb87eb0031 0x243b087590006))) (q (q (w 0x2639280170122 0x2e3ac80a90015 0x1c9404880090a36 0x40424009800e) (w 0x1c0078009002f 0x55c3fa40098106 0x239c004401982b2 0x16400086cc8013)) (q (w 0x5600a8c9e8037 0xd9c17b86390299 0x92c01880eb00ba 0x17c41eb83d5049e) (w 0xfec00080d10296 0xc02c81050896 0x1d64000805903d2 0x1e200ac0150036))))))) (q (q (q (w 0x3418f837f0052 0x1d1c00a800b0002 0x2e00b87250012 0x1d52007c037001e) (w 0x140574015815e 0x7a4035802e800b 0x3c40c740178126 0x426981f30fd6)) (q (w 0xdfc00b8009088a 0x111400084d30b3e 0x5e007800b0012 0x2a405780110f11) (w 0x2c00780170eb2 0x94c3c440178e4a 0x2a400a80110296 0x1cca008c0030002))) (q (q (w 0x443918731000a 0x400b803d0eb2 0x3c0048003088a 0x13c32140058016) (w 0x1c9400587470006 0x400c80028013 0x237404f89750b6e 0x94c4a582fd03a2)) (q (w 0x16843108747191a 0x1400485bf0b6e 0x22a4005800f0006 0x239c00380050012) (w 0xc576800d0026 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s2568941 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1251,Z2294,Z3574⟩,⟨(R u65 Z447 65),Z1464,Z2664,Z3800⟩,⟨(R Z668 u79 79),Z1799,(R Z2906 u128 128),Z3944⟩,⟨Z1038,Z2103,(R (R Z3225 u125 125) u128 128),Z4132⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u48 (R u46 Z2341 46) 48),Z3614⟩,⟨(R u15 Z525 15),Z1504,(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R u15 Z779 15),Z1852,(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2158 98),(R u63 Z3273 63),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3661⟩,⟨Z597,Z1542,(R (R Z2776 u22 22) u50 50),Z3883⟩,⟨Z817,(R u98 Z1932 98),Z2994,Z4062⟩,⟨Z1168,Z2207,Z3382,Z1168⟩⟩,⟨⟨(R u7 Z363 7),Z1413,Z2630,Z3749⟩,⟨(R u15 Z630 15),(R u34 Z1719 34),(R u127 Z2843 127),Z3915⟩,⟨(R Z941 u17 17),(R (R Z2062 u103 103) u112 112),Z3111,(R (R Z4110 u39 39) u103 103)⟩,⟨(R u86 Z1211 86),(R u48 Z2236 48),Z3496,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1260 u17 17),Z2317,Z3579⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),Z2678,Z3809⟩,⟨(R Z719 u110 110),(R u34 Z1810 34),(R Z2910 u128 128),Z3950⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z2114 u97 97),(R (R Z3229 u110 110) u128 128),Z4156⟩⟩,⟨⟨Z185,Z1344,(R u48 (R u46 Z2345 46) 48),Z3618⟩,⟨(R u15 Z531 15),Z1513,Z2736,Z3858⟩,⟨(R u48 (R u15 Z784 15) 48),Z1886,Z2965,Z4040⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2174,Z3319,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z275,Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3670⟩,⟨Z605,Z1618,Z2782,Z3895⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1955 u110 110),(R (R Z3015 u90 90) u114 114),Z4068⟩,⟨(R (R Z1179 u71 71) u95 95),(R Z2217 u123 123),Z3445,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R Z403 u71 71),Z1426,Z2639,Z3761⟩,⟨(R u15 Z634 15),(R u98 Z1739 98),Z2859,Z3923⟩,⟨Z963,Z2074,(R (R Z3118 u123 123) u128 128),Z4114⟩,⟨Z1218,Z2252,Z3517,Z1218⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1280,(R (R Z2326 u110 110) u125 125),Z3589⟩,⟨(R (R Z510 u66 66) u90 90),Z1490,(R (R Z2696 u84 84) u114 114),Z3823⟩,⟨(R Z723 u110 110),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3957⟩,⟨(R u86 Z1053 86),(R u34 Z2125 34),(R u63 Z3265 63),Z4160⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1364 u31 31) u59 59),(R u48 (R u46 Z2446 46) 48),Z3633⟩,⟨Z542,(R u86 Z1528 86),(R Z2750 u125 125),Z3868⟩,⟨Z789,(R (R Z1901 u97 97) u103 103),Z2971,Z4048⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2193 u47 47) u59 59),Z3325,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1400,Z2610,Z3704⟩,⟨Z614,(R Z1631 u31 31),(R u86 Z2789 86),Z3902⟩,⟨Z922,(R u48 Z2028 48),Z3085,Z4075⟩,⟨Z1187,(R Z2222 u123 123),Z3463,Z1187⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1441 u84 84) u90 90),(R Z2645 u123 123),Z3765⟩,⟨Z652,Z1756,(R Z2880 u55 55),Z3929⟩,⟨(R u18 Z971 18),(R Z2086 u33 33),(R (R Z3122 u123 123) u128 128),Z4121⟩,⟨Z1228,Z2259,Z3536,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1290 18),(R u48 (R u46 Z2331 46) 48),Z3598⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),Z2706,Z3831⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1837 98),Z2946,Z4019⟩,⟨Z1064,(R u98 Z2145 98),(R u63 Z3269 63),Z4164⟩⟩,⟨⟨(R u1 Z212 1),Z1370,Z2488,Z3642⟩,⟨Z558,(R u86 Z1535 86),Z2755,Z3879⟩,⟨(R u48 Z795 48),(R u34 Z1911 34),(R Z2989 u50 50),Z4055⟩,⟨(R u7 Z1132 7),Z2200,Z3335,(R u7 Z1132 7)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1406,(R (R Z2620 u55 55) u59 59),Z3722⟩,⟨(R u15 Z619 15),(R (R Z1654 u95 95) u128 128),(R u86 Z2799 86),Z3908⟩,⟨Z935,Z2053,(R Z3093 u59 59),(R (R Z4103 u39 39) u103 103)⟩,⟨Z1199,(R u48 Z2229 48),Z3489,Z1199⟩⟩,⟨⟨(R u65 Z440 65),Z1447,Z2653,Z3789⟩,⟨Z664,Z1780,Z2891,Z3936⟩,⟨(R u18 Z983 18),Z2093,(R u46 Z3197 46),Z4128⟩,⟨Z1242,(R Z2275 u112 112),Z3559,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1254,(R (R Z2302 u47 47) u61 61),Z3575⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),Z2665,Z3801⟩,⟨(R Z670 u79 79),(R u34 Z1800 34),(R Z2907 u128 128),Z3945⟩,⟨Z1039,Z2106,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),(R u48 (R u46 Z2342 46) 48),Z3615⟩,⟨Z528,Z1506,(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨(R u15 Z780 15),Z1872,(R (R Z2961 u123 123) u125 125),Z4035⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2163 98),(R u63 (R u48 Z3274 48) 63),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1391 u123 123),Z2525,Z3663⟩,⟨Z599,(R u86 Z1546 86),(R (R Z2778 u22 22) u50 50),Z3884⟩,⟨Z820,(R u98 Z1937 98),Z2997,Z4063⟩,⟨(R (R Z1176 u71 71) u95 95),Z2209,Z3385,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R Z400 u71 71),Z1415,Z2632,Z3756⟩,⟨(R u15 Z631 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2847 127),Z3916⟩,⟨Z960,Z2064,Z3112,(R (R Z4111 u39 39) u103 103)⟩,⟨(R u86 Z1212 86),(R u48 Z2240 48),Z3498,(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨Z88,Z1273,Z2320,Z3581⟩,⟨Z486,Z1478,Z2679,Z3810⟩,⟨(R Z720 u110 110),(R u34 Z1811 34),(R Z2911 u128 128),Z3951⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z2115 u97 97),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4157⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1349,(R u46 Z2354 46),Z3619⟩,⟨Z532,Z1516,Z2739,Z3860⟩,⟨(R u15 Z785 15),Z1887,Z2966,Z4044⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2179,Z3321,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1395,Z2594,Z3690⟩,⟨Z610,(R Z1628 u31 31),(R u86 Z2783 86),Z3896⟩,⟨(R u18 Z891 18),Z2011,(R (R Z3016 u90 90) u114 114),Z4069⟩,⟨(R (R Z1180 u71 71) u95 95),(R Z2219 u123 123),Z3449,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R Z404 u71 71),Z1427,(R Z2641 u123 123),Z3762⟩,⟨Z643,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2872,Z3924⟩,⟨(R (R Z964 u81 81) u84 84),Z2076,(R (R Z3119 u123 123) u128 128),Z4118⟩,⟨(R u86 Z1222 86),Z2253,Z3521,(R u86 Z1222 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1282 u81 81) u90 90),(R (R Z2327 u110 110) u125 125),Z3591⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z3826⟩,⟨(R u15 Z725 15),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3958⟩,⟨(R u86 Z1057 86),(R u46 (R u34 Z2128 34) 46),(R u63 Z3266 63),Z4161⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1366 u31 31) u59 59),(R u48 (R u46 Z2448 46) 48),Z3635⟩,⟨Z546,Z1529,(R Z2751 u125 125),Z3873⟩,⟨(R u48 Z790 48),(R (R Z1904 u97 97) u103 103),Z2972,Z4049⟩,⟨(R u86 Z1126 86),(R (R Z2195 u47 47) u59 59),Z3327,(R u86 Z1126 86)⟩⟩,⟨⟨Z288,Z1401,(R (R Z2615 u55 55) u59 59),Z3706⟩,⟨Z616,Z1643,Z2793,Z3903⟩,⟨Z924,(R u48 Z2029 48),Z3087,Z4076⟩,⟨Z1189,Z2223,Z3465,Z1189⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1442 u84 84) u90 90),(R Z2646 u123 123),Z3773⟩,⟨Z653,Z1766,(R Z2881 u55 55),Z3930⟩,⟨(R u18 Z972 18),(R Z2088 u33 33),Z3177,Z4122⟩,⟨Z1235,Z2265,Z3540,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1293 18),(R u48 (R u46 Z2332 46) 48),Z3602⟩,⟨(R u15 Z519 15),Z1500,Z2707,Z3835⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1839 98),Z2947,(R (R Z4022 u39 39) u103 103)⟩,⟨Z1065,(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63),Z4165⟩⟩,⟨⟨(R u65 Z225 65),Z1375,Z2499,Z3644⟩,⟨(R Z559 u79 79),Z1536,Z2756,Z3880⟩,⟨(R u48 Z796 48),(R u46 (R u34 Z1916 34) 46),(R Z2990 u50 50),Z4059⟩,⟨(R u7 Z1135 7),Z2201,Z3337,(R u7 Z1135 7)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1407,Z2623,Z3724⟩,⟨(R u15 Z621 15),(R (R Z1655 u95 95) u128 128),(R u127 Z2834 127),Z3912⟩,⟨Z936,Z2056,(R Z3094 u59 59),(R (R Z4104 u39 39) u103 103)⟩,⟨Z1200,(R u48 Z2230 48),Z3491,Z1200⟩⟩,⟨⟨(R u65 Z441 65),Z1452,Z2654,Z3793⟩,⟨(R Z665 u79 79),Z1792,Z2892,Z3937⟩,⟨(R u18 Z985 18),Z2094,(R Z3199 u61 61),Z4129⟩,⟨Z1245,Z2276,Z3560,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1256 u17 17),Z2313,Z3577⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R Z2671 u50 50),Z3803⟩,⟨Z671,(R u34 Z1801 34),Z2908,Z3946⟩,⟨Z1043,Z2109,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4154⟩⟩,⟨⟨(R Z139 u71 71),Z1341,(R u48 (R u46 Z2343 46) 48),Z3616⟩,⟨(R u15 Z529 15),Z1507,Z2729,Z3849⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R Z1874 u33 33) u39 39),(R Z2962 u123 123),(R (R Z4038 u39 39) u103 103)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2166 u110 110),Z3317,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1392 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3665⟩,⟨Z603,Z1606,(R (R Z2779 u22 22) u50 50),Z3885⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1938 98),Z3003,Z4064⟩,⟨(R Z1177 u95 95),Z2211,Z3422,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z401 u71 71),Z1418,Z2633,Z3758⟩,⟨(R u15 Z632 15),(R u98 Z1735 98),(R u127 Z2850 127),Z3917⟩,⟨Z961,Z2065,Z3113,(R (R Z4112 u39 39) u103 103)⟩,⟨Z1216,(R u48 Z2241 48),Z3500,Z1216⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1274,(R (R Z2323 u110 110) u125 125),Z3582⟩,⟨Z498,Z1479,Z2681,Z3813⟩,⟨(R Z721 u110 110),(R u34 Z1813 34),Z2912,Z3955⟩,⟨(R u86 Z1051 86),(R u34 Z2119 34),(R u127 Z3260 127),Z4158⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1355,(R u127 Z2420 127),Z3620⟩,⟨Z536,(R Z1525 u22 22),(R Z2747 u125 125),Z3861⟩,⟨(R u48 (R u15 Z786 15) 48),Z1898,Z2968,Z4045⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2185,Z3323,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1398,Z2597,Z3697⟩,⟨Z612,(R Z1629 u31 31),Z2787,Z3900⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u48 Z2025 48),(R (R Z3017 u90 90) u114 114),Z4073⟩,⟨(R (R Z1181 u71 71) u95 95),(R Z2220 u123 123),Z3460,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨Z406,Z1430,(R Z2642 u123 123),Z3763⟩,⟨Z650,Z1746,Z2875,Z3925⟩,⟨(R (R Z966 u81 81) u84 84),Z2077,(R (R Z3120 u123 123) u128 128),Z4119⟩,⟨(R u86 Z1223 86),Z2257,Z3524,(R u86 Z1223 86)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1285 u81 81) u90 90),(R Z2328 u125 125),Z3595⟩,⟨(R u15 Z513 15),(R (R Z1496 u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z3829⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z3959⟩,⟨(R u86 Z1058 86),(R u34 Z2131 34),(R u63 (R u48 Z3267 48) 63),Z4162⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1367 u31 31) u59 59),(R u48 (R u46 Z2450 46) 48),Z3639⟩,⟨Z548,Z1530,(R Z2752 u125 125),Z3874⟩,⟨(R u48 Z793 48),Z1905,Z2977,Z4050⟩,⟨Z1129,(R (R Z2196 u47 47) u59 59),Z3328,Z1129⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1403,(R (R Z2616 u55 55) u59 59),Z3716⟩,⟨Z617,Z1649,(R u86 Z2794 86),(R (R Z3906 u39 39) u103 103)⟩,⟨Z926,(R u48 Z2031 48),Z3091,Z4077⟩,⟨Z1190,(R u48 Z2224 48),Z3467,Z1190⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1444 u84 84) u90 90),Z2647,Z3774⟩,⟨Z654,(R (R Z1768 u33 33) u39 39),(R Z2883 u55 55),Z3934⟩,⟨(R u18 Z974 18),(R Z2089 u33 33),(R u46 Z3194 46),Z4123⟩,⟨Z1236,Z2269,Z3543,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1297 18),(R u48 (R u46 Z2333 46) 48),Z3603⟩,⟨Z522,Z1501,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z777,(R u98 Z1840 98),Z2948,Z4024⟩,⟨Z1069,(R u98 Z2152 98),(R u63 Z3271 63),Z4166⟩⟩,⟨⟨(R u65 Z226 65),Z1381,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3649⟩,⟨(R Z560 u79 79),(R u86 Z1540 86),Z2761,Z3881⟩,⟨Z814,(R u34 Z1917 34),(R Z2991 u50 50),Z4060⟩,⟨(R u7 Z1141 7),Z2203,Z3339,(R u7 Z1141 7)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1411,Z2624,Z3739⟩,⟨(R u15 Z622 15),(R (R Z1656 u95 95) u128 128),(R u127 Z2837 127),Z3913⟩,⟨Z937,(R (R Z2058 u103 103) u112 112),(R Z3096 u59 59),(R (R Z4108 u39 39) u103 103)⟩,⟨Z1202,Z2233,Z3493,Z1202⟩⟩,⟨⟨(R u65 Z443 65),Z1453,Z2655,Z3794⟩,⟨(R Z666 u79 79),(R (R Z1794 u97 97) u103 103),Z2897,Z3938⟩,⟨Z1023,Z2096,Z3221,Z4130⟩,⟨Z1247,(R u46 Z2283 46),Z3561,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1259 u17 17),Z2315,Z3578⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R Z2673 u50 50),Z3806⟩,⟨(R u46 Z681 46),(R u34 Z1802 34),(R Z2909 u128 128),(R (R Z3949 u39 39) u103 103)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z2112 u97 97),(R (R Z3228 u110 110) u125 125),Z4155⟩⟩,⟨⟨Z172,Z1343,(R u48 (R u46 Z2344 46) 48),Z3617⟩,⟨(R u15 Z530 15),Z1510,Z2732,Z3854⟩,⟨(R u15 Z783 15),(R (R Z1875 u33 33) u39 39),(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2170,Z3318,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1393 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3668⟩,⟨Z604,Z1617,Z2781,Z3886⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1943 98),(R (R Z3013 u90 90) u114 114),(R (R Z4067 u39 39) u103 103)⟩,⟨(R Z1178 u71 71),Z2214,Z3424,(R Z1178 u71 71)⟩⟩,⟨⟨(R Z402 u71 71),Z1420,Z2636,Z3760⟩,⟨(R u15 Z633 15),(R u98 Z1736 98),(R Z2855 u103 103),Z3918⟩,⟨Z962,Z2067,Z3117,(R (R Z4113 u39 39) u103 103)⟩,⟨Z1217,(R u48 Z2242 48),Z3505,Z1217⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1277,(R (R Z2325 u110 110) u125 125),Z3586⟩,⟨(R (R Z509 u66 66) u90 90),Z1481,Z2690,Z3817⟩,⟨(R Z722 u110 110),(R u98 Z1826 98),Z2932,Z3956⟩,⟨(R u86 Z1052 86),(R u46 (R u34 Z2122 34) 46),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4159⟩⟩,⟨⟨Z194,(R (R Z1363 u31 31) u59 59),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3632⟩,⟨Z541,(R Z1526 u22 22),(R Z2748 u125 125),Z3866⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z1900 u97 97) u103 103),Z2969,Z4046⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2191 u47 47) u59 59),Z3324,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u86 Z283 86),Z1399,Z2598,Z3703⟩,⟨Z613,(R Z1630 u31 31),(R u86 Z2788 86),Z3901⟩,⟨Z917,(R u48 Z2026 48),Z3071,Z4074⟩,⟨Z1182,(R Z2221 u123 123),Z3462,Z1182⟩⟩,⟨⟨(R u1 Z420 1),Z1439,(R Z2644 u123 123),Z3764⟩,⟨Z651,Z1754,Z2878,(R (R Z3928 u39 39) u103 103)⟩,⟨(R (R Z967 u81 81) u84 84),Z2080,(R Z3121 u123 123),Z4120⟩,⟨(R u86 Z1224 86),Z2258,Z3525,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1286 u81 81) u90 90),(R u48 (R u46 Z2330 46) 48),Z3596⟩,⟨(R u15 Z517 15),(R (R Z1497 u95 95) u125 125),Z2700,Z3830⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),Z3960⟩,⟨Z1063,(R u46 (R u34 Z2134 34) 46),(R u63 Z3268 63),Z4163⟩⟩,⟨⟨(R u1 Z211 1),Z1369,(R u48 (R Z2460 u47 47) 48),Z3641⟩,⟨Z554,(R u86 Z1534 86),Z2753,Z3875⟩,⟨Z794,(R u46 (R u34 Z1910 34) 46),Z2978,(R (R Z4053 u39 39) u103 103)⟩,⟨Z1130,Z2197,Z3333,Z1130⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1404,(R (R Z2619 u55 55) u59 59),Z3719⟩,⟨Z618,(R Z1653 u95 95),(R u86 Z2795 86),Z3907⟩,⟨Z934,(R Z2034 u39 39),(R Z3092 u59 59),Z4078⟩,⟨Z1191,(R u48 Z2228 48),Z3488,Z1191⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1446 u84 84) u90 90),Z2652,Z3787⟩,⟨Z663,(R (R Z1769 u33 33) u39 39),(R Z2884 u55 55),Z3935⟩,⟨(R u18 Z981 18),Z2091,(R u46 Z3196 46),Z4127⟩,⟨Z1239,(R Z2271 u112 112),Z3553,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R u46 Z2339 46),Z3613⟩,⟨(R u15 Z524 15),Z1503,(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R u15 Z778 15),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z4032⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2157 98),(R u63 (R u48 Z3272 48) 63),Z4167⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1389 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3651⟩,⟨Z565,(R u86 Z1541 86),Z2767,Z3882⟩,⟨Z815,(R u46 (R u34 Z1922 34) 46),Z2992,Z4061⟩,⟨(R (R Z1151 u31 31) u55 55),Z2205,Z3341,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1412,Z2627,Z3745⟩,⟨Z628,(R (R Z1657 u95 95) u128 128),(R u127 Z2841 127),Z3914⟩,⟨(R Z940 u17 17),(R (R Z2059 u103 103) u112 112),Z3097,(R (R Z4109 u39 39) u103 103)⟩,⟨(R u86 Z1210 86),(R u48 Z2235 48),Z3495,(R u86 Z1210 86)⟩⟩,⟨⟨(R u65 Z446 65),Z1455,Z2656,Z3799⟩,⟨(R Z667 u79 79),(R (R Z1795 u97 97) u103 103),Z2904,Z3939⟩,⟨Z1037,Z2102,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4131⟩,⟨Z1248,(R u46 Z2285 46),Z3572,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
