import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2452349 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906611405) (lf 1490998) (lf 141838208024582)) (node (lf 6789122479188201341064) (lf 121510733439131) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11611234445) (lf 16980484269) (lf 11611234445) (lf 11611234445)) (node (lf 103916399583387) (lf 3522841) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 2885902347) (lf 1712329) (lf 119859653066816) (lf 2885902347)) (node (lf 8117414157133615939732) (lf 123709890977949) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 133603213598867) (lf 68727597867123) (lf 133603213598867) (lf 133603213598867)) (node (lf 103916399665309) (lf 3506497) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1171591) (lf 14564368595) (lf 1171591) (lf 1171591)) (node (lf 106113677861009) (lf 1585320401323032608) (lf 106113677861009) (lf 106113677861009)) (node (lf 100617327796375) (lf 16712130743) (lf 100617327796375) (lf 100617327796375)) (node (lf 106115490054304) (lf 3440993) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 99516071190675) (lf 66526963769369) (lf 99516071190675) (lf 99516071190675)) (node (lf 1384615) (lf 135255501095078) (lf 1384615) (lf 1384615)) (node (lf 106115288703129) (lf 1711436585663037532) (lf 106115288703129) (lf 106115288703129)) (node (lf 15638077641) (lf 1179664) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 9799024774) (lf 14027382927) (lf 1835104) (lf 9799024774)) (node (lf 1269787) (lf 999920078253867162) (lf 1269787) (lf 1269787)) (node (lf 11476983951) (lf 1933520) (lf 11476983951) (lf 11476983951)) (node (lf 103366643761306) (lf 3408183) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13624270987) (lf 15101206733) (lf 136354072559706) (lf 13624270987)) (node (lf 53328528777241) (lf 139103322218709) (lf 53328528777241) (lf 53328528777241)) (node (lf 12416622771) (lf 136905641320629) (lf 12416622771) (lf 12416622771)) (node (lf 139100906021021) (lf 3293509) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 936836693155233928) (lf 14832836821) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 864779649611399312) (lf 1013431976714764448) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1107986125593821334) (lf 1693419988130267224) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1679561) (lf 3285391) (lf 1679561) (lf 1679561))) (node (node (lf 3691192343) (lf 136904298930377) (lf 3691192343) (lf 3691192343)) (node (lf 3288670247) (lf 1908937) (lf 3288670247) (lf 3288670247)) (node (lf 136902151184553) (lf 139104664527037) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638012041) (lf 119856968712216) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 13355835527) (lf 114362766901390) (lf 105565330604086) (lf 13355835527)) (node (lf 120407060603027) (lf 53332555817045) (lf 120407060603027) (lf 120407060603027)) (node (lf 11409866894) (lf 1666395641519685682) (lf 11409866894) (lf 11409866894)) (node (lf 68723839311931) (lf 3359035) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 95118293082253) (lf 1728595) (lf 138555109113976) (lf 95118293082253)) (node (lf 35736342700049) (lf 139103053717661) (lf 35736342700049) (lf 35736342700049)) (node (lf 16443187381) (lf 139104933028053) (lf 16443187381) (lf 16443187381)) (node (lf 139101174472877) (lf 3490135) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10403094675) (lf 188022394601542) (lf 10403094675) (lf 10403094675)) (node (lf 160532187676712) (lf 15638225063) (lf 160532187676712) (lf 160532187676712)) (node (lf 66524279136281) (lf 136905641238713) (lf 66524279136281) (lf 66524279136281)) (node (lf 1630279) (lf 3375481) (lf 1630279) (lf 1630279))) (node (node (lf 83573018345606) (lf 1008925627771322520) (lf 83573018345606) (lf 83573018345606)) (node (lf 15637881001) (lf 16712016041) (lf 15637881001) (lf 15637881001)) (node (lf 9150418326558640242840) (lf 139104060407996) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241787981) (lf 138548666662936) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 84122371432583) (lf 1712209) (lf 138550679928886) (lf 84122371432583)) (node (lf 981870491076804746) (lf 68725718605853) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 102816485367955) (lf 1108019665061036210) (lf 102816485367955) (lf 102816485367955)) (node (lf 106115557187765) (lf 3277117) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 9731956875) (lf 133605361344659) (lf 9731956875) (lf 9731956875)) (node (lf 106113677893785) (lf 1843423) (lf 106113677893785) (lf 106113677893785)) (node (lf 1396146674501828646) (lf 1117027414004367540) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 9298023808194401697964) (lf 3490139) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 14161207443) (lf 8120967257) (lf 14161207443) (lf 14161207443)) (node (lf 12081004712) (lf 16577519783) (lf 12081004712) (lf 12081004712)) (node (lf 136901614297269) (lf 1121531563521802424) (lf 136901614297269) (lf 136901614297269)) (node (lf 5436416009) (lf 3391869) (lf 5436416009) (lf 5436416009))) (node (node (lf 1253401) (lf 1794139) (lf 1253401) (lf 1253401)) (node (lf 12550758539) (lf 811083) (lf 12550758539) (lf 12550758539)) (node (lf 1414163272303001642) (lf 3187075) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15906480331) (lf 105563585773596) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 1138823) (lf 15906480269) (lf 1523770) (lf 1138823)) (node (lf 7969714099905612644488) (lf 121510733373595) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15906218155) (lf 138554371571884) (lf 15906218155) (lf 15906218155)) (node (lf 102816351084699) (lf 3260709) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403029131) (lf 1843409) (lf 136352327729216) (lf 10403029131)) (node (lf 8117414157133615890572) (lf 139103053766869) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1089971177462849682) (lf 13724936101522781667380) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 139100906021045) (lf 3522881) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 720655664502898824) (lf 14832804051) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 123705863905425) (lf 1585320401054597152) (lf 123705863905425) (lf 123705863905425)) (node (lf 1107986675685277862) (lf 2023667) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12953551008) (lf 3490145) (lf 12953551008) (lf 12953551008))) (node (node (lf 99516339658901) (lf 136904298930389) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282290311) (lf 135255098441894) (lf 12282290311) (lf 12282290311)) (node (lf 136902151184565) (lf 1711436585663037500) (lf 136902151184565) (lf 136902151184565)) (node (lf 14027399305) (lf 1245208) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 2617319431) (lf 14966988943) (lf 1982578) (lf 2617319431)) (node (lf 32437539397643) (lf 999920078253801626) (lf 32437539397643) (lf 32437539397643)) (node (lf 1392806) (lf 1900752) (lf 1392806) (lf 1392806)) (node (lf 102816283967642) (lf 3424567) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11476885643) (lf 15101206729) (lf 138553095848026) (lf 11476885643)) (node (lf 35736342732817) (lf 123709890928797) (lf 35736342732817) (lf 35736342732817)) (node (lf 12685058227) (lf 139104664576213) (lf 12685058227) (lf 12685058227)) (node (lf 106115557138589) (lf 3162451) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1204243) (lf 16443449557) (lf 1204243) (lf 1204243)) (node (lf 1008894837687255184) (lf 1013431976714698912) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1515577) (lf 1693419988130267192) (lf 1515577) (lf 1515577)) (node (lf 1745097) (lf 3359091) (lf 1745097) (lf 1745097))) (node (node (lf 3691175943) (lf 123709622395033) (lf 3691175943) (lf 3691175943)) (node (lf 7046766601) (lf 1908905) (lf 7046766601) (lf 7046766601)) (node (lf 136902151184537) (lf 139104597410012) (lf 136902151184537) (lf 136902151184537)) (node (lf 8560262142083443769480) (lf 123155503644696) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208417415) (lf 122059750981774) (lf 119858981978166) (lf 11208417415)) (node (lf 102814874558603) (lf 53332555817037) (lf 102814874558603) (lf 102814874558603)) (node (lf 1466419) (lf 1666395090623021106) (lf 1466419) (lf 1466419)) (node (lf 68723570860061) (lf 3391803) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 112710479126669) (lf 7718264915) (lf 112710479126669) (lf 112710479126669)) (node (lf 53328528744465) (lf 139103053652125) (lf 53328528744465) (lf 53328528744465)) (node (lf 16443220149) (lf 139104933028021) (lf 16443220149) (lf 16443220149)) (node (lf 139101174472861) (lf 3539287) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12013707411) (lf 188022394601494) (lf 12013707411) (lf 12013707411)) (node (lf 1417385) (lf 16577798343) (lf 1417385) (lf 1417385)) (node (lf 66524816023577) (lf 136905641107641) (lf 66524816023577) (lf 66524816023577)) (node (lf 1646791) (lf 3424633) (lf 1646791) (lf 1646791))) (node (node (lf 100065759912082) (lf 1117015867454554264) (lf 100065759912082) (lf 100065759912082)) (node (lf 1400875) (lf 893003) (lf 1400875) (lf 1400875)) (node (lf 9150449853405299277976) (lf 2023647) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315628109) (lf 1277980) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 756688309946753158) (lf 15101206733) (lf 105565599039546) (lf 756688309946753158)) (node (lf 121506840682651) (lf 53332555702301) (lf 121506840682651) (lf 121506840682651)) (node (lf 133603213615283) (lf 1108019665060905138) (lf 133603213615283) (lf 133603213615283)) (node (lf 106115557187757) (lf 3375425) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 9731956871) (lf 119860996235410) (lf 9731956871) (lf 9731956871)) (node (lf 123705863938201) (lf 1827035) (lf 123705863938201) (lf 123705863938201)) (node (lf 1396146674501828630) (lf 1135041812513849524) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1441187618913452064) (lf 3318163) (lf 1441187618913452064) (lf 1441187618913452064))) (node (node (lf 12013756563) (lf 6510288921) (lf 12013756563) (lf 12013756563)) (node (lf 1368103) (lf 135255501324486) (lf 1368103) (lf 1368103)) (node (lf 106115288719529) (lf 1121531562716496056) (lf 106115288719529) (lf 106115288719529)) (node (lf 14027399367) (lf 3416479) (lf 14027399367) (lf 14027399367))) (node (node (lf 84628054252200188107210772) (lf 1558296054712647754) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102266125508746) (lf 614443) (lf 102266125508746) (lf 102266125508746)) (node (lf 1414163272303001626) (lf 3449251) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 14832771277) (lf 119857237147676) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1204359) (lf 14027415751) (lf 1572928) (lf 1204359)) (node (lf 7969822190145161576596) (lf 122610245066907) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15906349229) (lf 15839592656) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826858) (lf 3162407) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10403045515) (lf 15101206673) (lf 138551351017536) (lf 10403045515)) (node (lf 1318945) (lf 139103053766861) (lf 1318945) (lf 1318945)) (node (lf 4094074931) (lf 139104933028083) (lf 4094074931) (lf 4094074931)) (node (lf 103916399599773) (lf 3547567) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 936828446616682632) (lf 16443416787) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 123708011454617) (lf 123709622460577) (lf 123708011454617) (lf 123708011454617)) (node (lf 1107986675685277846) (lf 16577880247) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12953518240) (lf 3514795) (lf 12953518240) (lf 12953518240))) (node (node (lf 954862087519248530) (lf 123709622493337) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499303) (lf 1908841) (lf 1499303) (lf 1499303)) (node (lf 136901614280857) (lf 1711436585662906428) (lf 136901614280857) (lf 136901614280857)) (node (lf 15638143177) (lf 100065759117336) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 10134610055) (lf 14966907023) (lf 2031736) (lf 10134610055)) (node (lf 50031738724379) (lf 999919527894007962) (lf 50031738724379) (lf 50031738724379)) (node (lf 1392782) (lf 1990771) (lf 1392782) (lf 1392782)) (node (lf 1548349) (lf 3506487) (lf 1548349) (lf 1548349))) (node (node (lf 13624369291) (lf 14027399313) (lf 136354475212896) (lf 13624369291)) (node (lf 53328528777233) (lf 139103322218701) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685090997) (lf 139104664576181) (lf 12685090997) (lf 12685090997)) (node (lf 139101174472885) (lf 3359063) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 5570224147) (lf 14564368533) (lf 5570224147) (lf 5570224147)) (node (lf 1008911880453062800) (lf 1013431976446263456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35737953558553) (lf 1693419988130136120) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745101) (lf 3391859) (lf 1745101) (lf 1745101))) (node (node (lf 100615582834835) (lf 136903761928345) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416524455) (lf 16712016073) (lf 12416524455) (lf 12416524455)) (node (lf 136901614182553) (lf 139104597409980) (lf 136901614182553) (lf 136901614182553)) (node (lf 14698504331) (lf 133051108442136) (lf 14698504331) (lf 14698504331)))) (node (node (node (lf 7305658333200028598407) (lf 122059750949006) (lf 123157516910646) (lf 7305658333200028598407)) (node (lf 120409073885339) (lf 68725987057755) (lf 120409073885339) (lf 120409073885339)) (node (lf 63225878470707) (lf 134706483716275) (lf 63225878470707) (lf 63225878470707)) (node (lf 68723839311901) (lf 3506491) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 918828891648401546) (lf 12470512453668838203410) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 53330676293657) (lf 8265136760400524181660) (lf 53330676293657) (lf 53330676293657)) (node (lf 9002857885867424759956) (lf 139104664330421) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139100905971869) (lf 3359067) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 10403111059) (lf 188022394503190) (lf 10403111059) (lf 10403111059)) (node (lf 1482921) (lf 16577798311) (lf 1482921) (lf 1482921)) (node (lf 106115288719541) (lf 1121531563521933528) (lf 106115288719541) (lf 106115288719541)) (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343))) (node (node (lf 100065759912070) (lf 1117012018828214424) (lf 100065759912070) (lf 100065759912070)) (node (lf 12550774955) (lf 7315677259) (lf 12550774955) (lf 12550774955)) (node (lf 1531963) (lf 2015454) (lf 1531963) (lf 1531963)) (node (lf 14027432139) (lf 100066027552796) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 900812294115631238) (lf 1712333) (lf 123157785346106) (lf 900812294115631238)) (node (lf 6936696433977169445004) (lf 68725987057693) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816619585683) (lf 1108019114164240562) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115557187741) (lf 3408193) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1187983) (lf 6241820755) (lf 1187983) (lf 1187983)) (node (lf 106113677893777) (lf 1843297) (lf 106113677893777) (lf 106113677893777)) (node (lf 1396146674501730326) (lf 16712130803) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1441187618644951072) (lf 3375457) (lf 1441187618644951072) (lf 1441187618644951072))) (node (node (lf 14161240211) (lf 8120901705) (lf 14161240211) (lf 14161240211)) (node (lf 161630893957126) (lf 135255501324454) (lf 161630893957126) (lf 161630893957126)) (node (lf 101717107875993) (lf 1121530463204868280) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564270279) (lf 3506557) (lf 14564270279) (lf 14564270279))) (node (node (lf 84628054252200188107210760) (lf 1558296054712647706) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094042157) (lf 1941613) (lf 4094042157) (lf 4094042157)) (node (lf 1414163272302936090) (lf 3514795) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15906513101) (lf 123155772080156) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 1204363) (lf 14966988999) (lf 1785946) (lf 1204363)) (node (lf 7969822190145161576584) (lf 8191345281055680184474) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15906218125) (lf 1933544) (lf 15906218125) (lf 15906218125)) (node (lf 103366643826842) (lf 3359031) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11476787339) (lf 1712273) (lf 123159932829786) (lf 11476787339)) (node (lf 35736342732825) (lf 139103053766813) (lf 35736342732825) (lf 35736342732825)) (node (lf 7852171285) (lf 136905641320661) (lf 7852171285) (lf 7852171285)) (node (lf 139100906021037) (lf 3178821) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 936836693155233932) (lf 14295916693) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 123708011454609) (lf 1013431976714764496) (lf 123708011454609) (lf 123708011454609)) (node (lf 1107986675685179542) (lf 2023607) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 178126521466952) (lf 3539297) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1237015) (lf 136903762026649) (lf 1237015) (lf 1237015)) (node (lf 1368199) (lf 2040041) (lf 1368199) (lf 1368199)) (node (lf 106115288604825) (lf 1711436585126035516) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270217) (lf 102264782405656) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 11208351879) (lf 122059750981830) (lf 2064508) (lf 11208351879)) (node (lf 102814874558611) (lf 1810525) (lf 102814874558611) (lf 102814874558611)) (node (lf 1360014) (lf 1666395641519816786) (lf 1360014) (lf 1360014)) (node (lf 35738222026781) (lf 3522871) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 86321394720907) (lf 15101206673) (lf 138553498501216) (lf 86321394720907)) (node (lf 53330676293661) (lf 123709890863261) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416622741) (lf 134706483601589) (lf 12416622741) (lf 12416622741)) (node (lf 106115557073053) (lf 3424599) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 5570256915) (lf 16443482325) (lf 5570256915) (lf 5570256915)) (node (lf 1008911880453030032) (lf 1982691) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 66524816023607) (lf 1693419987324829752) (lf 66524816023607) (lf 66524816023607)) (node (lf 14228750536) (lf 3309941) (lf 14228750536) (lf 14228750536))) (node (node (lf 100615582834823) (lf 1117015867454554312) (lf 100615582834823) (lf 100615582834823)) (node (lf 15637749927) (lf 16712016041) (lf 15637749927) (lf 15637749927)) (node (lf 7084382990303170461848) (lf 139104597278908) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119860459298954) (lf 136349643374616) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 1122313) (lf 122059348295822) (lf 136351656640566) (lf 1122313)) (node (lf 120409073868947) (lf 53332555816989) (lf 120409073868947) (lf 120409073868947)) (node (lf 133602945179827) (lf 1108019665061036242) (lf 133602945179827) (lf 133602945179827)) (node (lf 95509714816837451367415836) (lf 3522875) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 918828892453707914) (lf 120410819158163) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 53330676293649) (lf 15101321435) (lf 53330676293649) (lf 53330676293649)) (node (lf 1499191) (lf 1135043461982863572) (lf 1499191) (lf 1499191)) (node (lf 139100905906333) (lf 3391835) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 12013723795) (lf 1777753) (lf 12013723795) (lf 12013723795)) (node (lf 1482925) (lf 15637995687) (lf 1482925) (lf 1482925)) (node (lf 101717107974297) (lf 1121531563521933496) (lf 101717107974297) (lf 101717107974297)) (node (lf 7047094345) (lf 3187075) (lf 7047094345) (lf 7047094345))) (node (node (lf 100065692762246) (lf 1117015867454455960) (lf 100065692762246) (lf 100065692762246)) (node (lf 11611234443) (lf 7315480619) (lf 11611234443) (lf 11611234443)) (node (lf 33539064487963) (lf 3162371) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832738507) (lf 102265050841116) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 900812294652502150) (lf 15101206729) (lf 138550948364346) (lf 900812294652502150)) (node (lf 8117288054694580748428) (lf 139103322218715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 133603213631667) (lf 2007157) (lf 133603213631667) (lf 133603213631667)) (node (lf 139101174472891) (lf 3440961) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1171595) (lf 7852499029) (lf 1171595) (lf 1171595)) (node (lf 123705863938193) (lf 1585320401323098144) (lf 123705863938193) (lf 123705863938193)) (node (lf 101717107957911) (lf 2040055) (lf 101717107957911) (lf 101717107957911)) (node (lf 12953551032) (lf 3408225) (lf 12953551032) (lf 12953551032))) (node (node (lf 14161436819) (lf 8120901657) (lf 14161436819) (lf 14161436819)) (node (lf 12282306727) (lf 127558517047462) (lf 12282306727) (lf 12282306727)) (node (lf 136901614297241) (lf 2072701) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564335817) (lf 3383707) (lf 14564335817) (lf 14564335817))) (node (node (lf 119309428072601) (lf 1558296054712582170) (lf 119309428072601) (lf 119309428072601)) (node (lf 12684992683) (lf 16980484301) (lf 12684992683) (lf 12684992683)) (node (lf 1414162721943142426) (lf 3547567) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14027432077) (lf 138548935098396) (lf 14027432077) (lf 14027432077))))))
set_option maxRecDepth 65536 in
private def p2452349 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a219c1df039d 0xf541e943a386fe 0xf0221bc39f086b 0xf4e1e9843987aa) (w 0xf4221dc34d0586 0xf7c1c8443d87be 0x10f621e83868723 0x6120fac1f50865)) (q (w 0x484004443f823e 0x3fc081836c8883 0x11161c8839a8887 0x7d2223c2e7060d) (w 0xa2416482cb0482 0x3620fac2b70516 0xf6c1df42b782c2 0x88c166444987b2))) (q (q (w 0x11361e283c28897 0x8ac166444f8742 0xdee1bd838a8457 0xe2e1ec83db0739) (w 0xef41dac3df0769 0xe4e1ed839288a3 0xaa615682a9039d 0xada229c1b10385)) (q (w 0x39408542b782ce 0x86e10d81ce88ab 0xd321c3c3df070d 0xe1c1cd4457886e) (w 0x116e089817a88b3 0xeba1bec37d0719 0xf7c1d643d587aa 0x43222ec3d1075b)))) (q (q (q (w 0x3940a440f781ee 0x118615281ce88bf 0x118e20a8259082d 0xf62232c3ad0779) (w 0xe9c0e343d987b6 0x3e401f811088cf 0x11ae0cd81be88d3 0x612236c19f030d)) (q (w 0x22237c1870056 0xe4c1c4447181f2 0xe4e15c83748713 0xb821dbc3db076d) (w 0xb82239c0e105d6 0x63c1ff447581ca 0x11a400444778322 0x40c08544698806))) (q (q (w 0x11ee07c810c88f3 0x7960ef81e50615 0xff42178299084d 0x88417481ea87fb) (w 0x34c06b817083d7 0xf2e1ef83ca884f 0xc2c18381fd0605 0x6ea217c0f107bf)) (q (w 0x61a1c5c3650716 0x5ea23ec129025a 0xdda23fc1bb088a 0xc84206448187ae) (w 0xf361ed83cc8907 0x721edc24d00c9 0x120c207448583ce 0xde41bb80008907))))) (q (q (q (q (w 0xc46190831086ef 0xde609e843d069d 0x121e0a6814f07dd 0xe5a244c221039d) (w 0xc841b2437f86fe 0x122e1e9834e872f 0x123618f818d06dd 0x10121c4c3890271)) (q (w 0xa8c230448f829e 0x1246081810c88c3 0x442249c0ff0219 0x4540bd44958056) (w 0xeae1eb83aa892f 0xdba24cc223058d 0x64c1fc449b833e 0x127612481ce87f3))) (q (q (w 0xcea134c269039d 0xcee1aa835b0262 0x86a24fc25f0699 0x88c107421b843e) (w 0x71409681c2843f 0x424083a68943 0xd140a44001838e 0x3c41ac43a7823e)) (q (w 0x6540dd448186aa 0x115e22b81ba8947 0xc2a10fc2b9043d 0x119416144a585ce) (w 0xcfc1ab44a784aa 0x9ac13281ce8953 0xd3c172830a84d7 0x98c13444ab82a6)))) (q (q (q (w 0x9a614a827e84c7 0x12b613e8451057d 0xafa1bec37d0761 0xec21d7c3af0872) (w 0xe8c25143b1878a 0xe941c74439878e 0xf141ee8366871f 0xeec1e743c38786)) (q (w 0x71e0e383230752 0xd520a2c0590289 0x45c18d432385ce 0xf4c1a443a98652) (w 0xeee15d83748693 0xafa1dcc3c50771 0x10dc0dd43c58872 0xb2c12482cc879f))) (q (q (w 0x10de0ce818687bb 0xdd221cc2b90931 0xb9c18244998686 0x11d61a384748947) (w 0x7aa191c33f0645 0xe0c06841eb83a6 0xe061d2838081a3 0x3421c1c3d70709)) (q (w 0x63c0dd40d18792 0x8ec02f8318870b 0xd3422e8252874b 0xc64122831c8793) (w 0x83c01481ee848b 0xc9c1914029842a 0x12be0d781c287af 0xc6a258c25f0955)))))) (q (q (q (q (q (w 0x1a41e444b38462 0x12d619f83748793 0x9ec18782f506c1 0x1a412942f587b2) (w 0x12de0078008861f 0xd321e4c1510791 0xe8c1e881bb091a 0xdd2246c3b3075a)) (q (w 0x66c0e144b9868e 0x12f6198836a8977 0xdac1b881330671 0x13060fd8308897f) (w 0xace15882b3039d 0xc1a261c23104f9 0x8d20f0c30903c2 0x1361288255009a))) (q (q (w 0xafa11ac0bd0385 0x622262c1bb089e 0x86c16544c78126 0xc6c044845a8993) (w 0xba4185445b8512 0x12fe17f84be8997 0xd940a5831f0951 0xefc1d183d90376)) (q (w 0x129410c82c1078e 0xf0c16044cd85ce 0x133e17682da8787 0x9b61368267039d) (w 0xcfc191824f0675 0x7ec219433b85ce 0x6440dd44338492 0x134e048828889a3)))) (q (q (q (w 0x6140c4805b0245 0x135608e81488247 0xdc226bc15906b1 0xca426b44d9836e) (w 0x64426644d7867a 0x13760fd81ce89b7 0xc6a26fc11f030d 0xd52270c3290236)) (q (w 0xc041b644e3867a 0xe961d2831689cb 0x73a187c25b061d 0xafa25ec461097a) (w 0x72c15a43d387a6 0x13a60fb849c89cf 0x1222275c327062d 0x4840c54489843a))) (q (q (w 0x8e611c84d289db 0xb0a269c1d505c1 0x73425f43498692 0xbbc0b6835a839b) (w 0x74c26744bf867e 0x13be1198252899f 0x115a278c23304a1 0x11040c344f38642)) (q (w 0x13de196836e89eb 0xc160e782010609 0x9f227cc34106e9 0xa741e244fb811a) (w 0x13f60a98416878b 0x131613081530989 0xaae15782ab039d 0x13fe0c4812b0315))))) (q (q (q (q (w 0x12b2108c1f90421 0xb540854501852e 0x92c12083168a07 0x141601d810e862f) (w 0xc1a283c2d5021d 0xfc10b44918922 0x142e120823a8a13 0xdba258c3d10961)) (q (w 0x38416e450d836a 0xafc228827a8a1f 0x9cc0e5827684f7 0x9de0b381c484e7) (w 0x7060d581610381 0x43a228c121030d 0x6ac06c4511807a 0x38408541ab835e))) (q (q (w 0x62402d81848a27 0x2b605683f28a2b 0x83a28bc19507e5 0x36c1bc45198442) (w 0x146e16d82e305ca 0x137228ec0570011 0xa2e146828b0486 0x5ea146c0e5028d)) (q (w 0x76c14543898712 0x4e20edc2170426 0x44171428b822a 0x74c154400f801e) (w 0x137614e82be8023 0x4340858025096d 0x3d428a80f5096f 0x12da28fc0f50312)))) (q (q (q (w 0x36228ac1890a2a 0x93c19c45218a3e 0x36219cc37106da 0xf4c1a6452381ea) (w 0x62c07f8186869b 0x1496096818487a7 0x48a293c0ed0215 0x90c11d4529834e)) (q (w 0x149609485248a57 0xffe14a829707fd 0xffc1fd829d0855 0xffe192836c87f7) (w 0x2021d7c3af09dd 0x12ca1edc08707b6 0xfec1fe442b863e 0xff60b481c487f7))) (q (q (w 0x1741a1c3430635 0xa04295445188a2 0x14ae073810e8967 0x4c087400f801e) (w 0x4e28e800d801a 0x14761b981470286 0x7ec15484610569 0x3ea0fdc24f0566)) (q (w 0x149c296c10f004e 0x6fa293c0ed01a6 0x86c265452f833e 0x7ec1b841cb8396) (w 0xc040f041fb86da 0xc7c12c83488437 0xa8c25e836b081a 0x1024244821d0432))))))) (q (q (q (q (q (q (w 0xa8e18382e50446 0xed40be82fb04fd 0xb041e383bd06fe 0xa8c2038297011a) (w 0xf8405582230812 0x6dc1f9818d0432 0x6c40d38403080a 0x89c180821b03f6)) (q (w 0x86e178830a83f7 0xb72151c4890615 0xbc41ad82cf01da 0xbee191833f064a) (w 0xbec06c83330645 0xd24219830a8693 0xd04200436b85ce 0x6ec0a5814d06ae))) (q (q (w 0x2d416183c70746 0x10140b484a8897b 0xcc41b7818d097a 0x98c0e783e30812) (w 0x95c18382ff04da 0x36418581df0432 0x77e1b582e70692 0xccc1b7812d0951)) (q (w 0x77e173836b03be 0x143a1a4c295080d 0x384087436b85de 0xf2612f83c8897b) (w 0x84a0fdc1fb0611 0x14c615c8225007a 0x14ce12c825f07d5 0x14cc1f7825b0859)))) (q (q (q (w 0x10b60d881be87df 0x9e08780270215 0x8ae0e4826b0455 0x14ce0b4816301b1) (w 0xf7a29ac0ef021d 0x2dc204453785e2 0xa840fa40b787c2 0xa8619a81ce83eb)) (q (w 0x101219ac33f099d 0x2e40e044cf816e 0xea61a083a88383 0x76a29bc0d30a6d) (w 0x1403a41db8576 0x484228407380e6 0x48605a84c480eb 0xb6016828303dd))) (q (q (w 0x6fa141c427037d 0x40c07d4451835a 0x101a081c10b004e 0x4cc1ab44c58576) (w 0x14ee01f80088a73 0xd1c146453d8082 0x7ee18081fa851b 0x32a29fc0550131)) (q (w 0xda2a0c2270446 0xf402240378406 0x66c0cc80d8808b 0x15602a81868407) (w 0xe622a1c2030385 0x5a40df40d181a2 0x151605281c48733 0x10121a2c3450635))))) (q (q (q (q (w 0x42a2a2c0af0a8a 0x34004454781ea 0x152e12f84ee8a93 0x6140c580250925) (w 0x153607281428317 0x10ac1b2454f868e 0x1504185427d84fa 0xafc224839686cb)) (q (w 0x1126111830a8857 0x2a42a2816707c5 0x66406c819d07e6 0x8641e141678336) (w 0xbac183830b05fa 0x66406c818d02ce 0x103c204829d0336 0x59e0ce83f3033e))) (q (q (w 0xde217ec097096d 0xde60a8825f00d2 0x61a1e1c1150275 0x6b406c44b78346) (w 0xd5a2a2c1bf0362 0xd722a8c33d064a 0x874183836904da 0xff40d980cb0616)) (q (w 0x154e2a282f1037e 0x154c06081b306c9 0x6fc2a282f107fa 0xda4162835c86cb) (w 0xff41b283070616 0xb160df854505e2 0x5a40b1830101b1 0x14cc1624169858a)))) (q (q (q (w 0x36c079810a85e3 0xc1c1a884e486bb 0x5a417881b1058a 0x284011803482d3) (w 0x2341f940238146 0xb16113830a806b 0xcda178c3730a99 0x47c1a2424b8496)) (q (w 0xd160728478866f 0x14521a8c107008d 0x4640c34365820a 0x62e07c818a86d3) (w 0x11ea06ec38301b9 0x10408740398072 0x104071810e8707 0x11e617384a887fb))) (q (q (w 0x11ee15c82250599 0xbde1b382f704fd 0x9f61ec83b704f9 0x4ea272c2230949) (w 0x4a40df4545829a 0x784159454d8256 0xb8a0f0c30106e2 0x13ea2a9c10f041a)) (q (w 0x88418544fb852e 0xd740bc455585d2 0x14b6296810a86bb 0xc240f28201039d) (w 0x112e15c844a83cb 0x7922abc32b06dd 0x39408741e58492 0xc601880468ab3)))))) (q (q (q (q (q (w 0xa340a180270025 0x82c087401381ca 0x4c4096836c8ab7 0x1476013851c8abb) (w 0x8b6174822d0615 0x6440dd814b0025 0x53c0dd455f868e 0x158e07a83de8ac3)) (q (w 0x131a071c0e30a39 0xb441ef44c781f2 0x14ae020852a8acb 0x111a068c0d1032d) (w 0x1040884197820a 0x159e12c82be8223 0xeba2b4c2ef05c1 0x3d4086456b852a))) (q (q (w 0x121c27e83e48adb 0x121e03483e287cb 0x2621a4c349081d 0xb9c1ad4025804a) (w 0xc002809889fb 0x15be11380308007 0x2204fc033013d 0x24e0498571811e)) (q (w 0xd622b9c06d0011 0xd3a1acc1650652 0x3622bac14f04b2 0xf7a2bbc1a50342) (w 0xd5a2bcc307020a 0xbfc251457b8652 0x4ac09983188947 0x2b41f0413386e6)))) (q (q (q (w 0x61c2378098815b 0x11be05a83e28633 0x2a61f180a907e5 0xf8a2bec25b07e1) (w 0xf7a059c3e10166 0x7a2bfc0d305d6 0x10e021804703c6 0xda016c1f70059)) (q (w 0x15c02a4037820e 0x15e19e84e080ab 0xf12009c3470025 0x6dc0f04107815e) (w 0x93c26082b4836f 0xf3417a41e186da 0xf7413a41e3876e 0x994264424f859a))) (q (q (w 0x47400442658592 0x9d601e80ca823b 0x362056c0ad0811 0x3bc29642b58942) (w 0xd601a840681df 0x10e08681010085 0xeba080c46f0809 0x2bc1f942c9852e)) (q (w 0xa9c14440af880a 0x21424280808513 0x17e02f8144854f 0x8a0a2c1930855) (w 0x17418e42cd819e 0x3dc06c42f580b6 0x21c097806481ef 0x40c18440658106))))) (q (q (q (q (w 0x2ce0598408810f 0x139a057c0af0811 0x2940e141038392 0xf8c05383f28393) (w 0xdb628b840e814f 0x148a053c0a70809 0x131c27a43c58236 0x6241e28186879b)) (q (w 0xf760738504878b 0x10fc26f802b0ae1 0x13060708568890b 0xf3626385710799) (w 0x13260dd818d0a29 0x2ae1f980ab07c1 0xae26f802b087d 0x5240a5811308fd))) (q (q (w 0x10020a4c0e5051a 0x58c091443f890e 0x14ba23fc52f033e 0x11fe23f80f50a66) (w 0x128a243c13102dd 0x13c00042298452 0xcc41914001847a 0x10d41728574809f)) (q (w 0x7960f282ca847b 0x152c190845d093d 0xec61d884f08663 0xa222ec12d06dd) (w 0x149409140118022 0x128e15681cc8247 0x13621c4c1150711 0x122425244d98602)))) (q (q (q (w 0x11841b7404f809e 0x9f614c827c88c3 0xc2211ac19d0469 0x6402444e1844e) (w 0xabc04f40198076 0x8ac15582648077 0x27e14a82be8093 0x1452115c12d0a71)) (q (w 0x15ea132c0f50336 0x121c1ad42ab82c6 0x65c28f42af86aa 0x174142823a86ab) (w 0x4cc0c3831d048a 0x39c08842458236 0xc2c10482de8223 0xa1617580e1021e))) (q (q (w 0xaa2175c55d0671 0x4c424d41cb8396 0xb6410b41cb8396 0xb5c103830a842f) (w 0xc1c1b283de8553 0x12605d8048860f 0x46c1e284b30685 0x8ea05dc07501aa)) (q (w 0x176121828100ba 0x3561b382f304fd 0x6fa11dc563060d 0x7dc107424382c2) (w 0x83e1e884aa83ef 0x96c161846509dd 0x8540ee84e884ff 0xd1c22f42138426)))))))) (q (q (q (q (q (q (q (w 0xf4109847a8503 0x89416582b9044a 0x13c420342138572 0xc1e19f84fc844b) (w 0x95418ec37d0785 0x1164268433980d2 0x16c01243658786 0x2140f3849c804b)) (q (w 0xeb4187405b8102 0x9e0a080268103 0x38e09f80e30239 0x13e2080c1010811) (w 0x1022013c02701c6 0x56c28e40e38692 0xd1418440df81be 0x4fe2ac811d8416))) (q (q (w 0xbc20a0c20b0611 0x37c06c81550256 0x3640aa81bf027e 0x137206fc13f01be) (w 0x11f406c412b84b2 0x31c0e2413f81da 0x5560348254818f 0x37c25c415b84b6)) (q (w 0x9e013814681bf 0x101c1f9827d081d 0x6ec2024147873a 0x1540044147828e) (w 0x95606b852883cf 0x9e1a080270285 0x101213ec33f06d5 0x1bc2b940ab8156)))) (q (q (q (w 0xbc619f84c080df 0xea0e6c2a50399 0xac0f3403b817e 0x2fe1b982448057) (w 0x10a061c0c30425 0xcf4155404381a6 0x9161b9855283cf 0xf7a0a4c3470291)) (q (w 0x41418142a585ce 0xd0624682528557 0x61c24d805d0685 0x9641a6405d833e) (w 0x69c0d180d8868b 0xdbc10083fe868f 0xbbc1768347039e 0x123c2004201864a))) (q (q (w 0xd26227856685db 0xd3620284090376 0x3421b5c34706dd 0x34609280fd01d2) (w 0x70a074c1ad09ed 0x65c15240fd8926 0x15f414a83e8824b 0xa9616182c104b6)) (q (w 0x12ba1ffc48b013d 0x6a41e644598172 0xbb6176840c88bf 0x130a1edc0cd07b5) (w 0x1d418c447b8112 0x122e08d8199090f 0x46c098812d090d 0xfdc0ca841e890f))))) (q (q (q (q (w 0xcb4286419588ee 0xfc610783f088ef 0x123e05981c10159 0xc1612484330609) (w 0xdc21acc33d06b1 0x10ce15981cf05fe 0x12760cf81a9014d 0x12f204ac09503e9)) (q (w 0x7bc29841f5807a 0x2540c380530076 0x70c053808f000e 0x70c080403b814a) (w 0x4040ce80a880a7 0x10bc06c40958812 0x2a60cc819b018e 0x29c28880e10aed))) (q (q (w 0x25624e80950152 0xe4004803b00a5 0xe604a80a507ba 0x2ba01dc2770a85) (w 0x29401c803b0186 0x2561ee809280a7 0xcc08c854900b5 0x2740c3847d0142)) (q (w 0xe40528063012a 0x7d40298577098e 0x14c0fa85770a42 0xb9c182833a8067) (w 0x14e11983c88073 0x61202ac0550631 0x1202012c189004a 0x4c422e405b864a)))) (q (q (q (w 0x111c0fe84a480c7 0x2761588556812b 0x20e12382410105 0x29c05780c30155) (w 0x29e0f482e08143 0x92054c44f09a1 0x4341aa84270172 0x3d425d846b0336)) (q (w 0x362061c0df07be 0x432063c2030486 0x3d40cd8025804a 0x66e13c803b0172) (w 0xd7c0cd857f018d 0x23c2958008818f 0x5c42a68437098e 0x6fc07880df018e))) (q (q (w 0xd7c13c80c3033a 0x67613083fe8337 0x6741f683210689 0x66c065419d852a) (w 0x9e406182e7018e 0x3c406c40c786be 0x66e0e284a10976 0x122c204819d0819)) (q (w 0xb9429980d90262 0x31c0608235014a 0x30c078819b0296 0x109a0cec35f04f2) (w 0x30406f819d05ce 0x9e4061819b018e 0xf429a40c186be 0x31c06081bf0406)))))) (q (q (q (q (q (w 0x9e41af80c30336 0x30e0f2844a8183 0x552063c1510279 0x34c077415584be) (w 0x676094828081df 0x79608782d70429 0xc2a0f4c217021d 0x82416d41e583ca)) (q (w 0x7d619f84a505ce 0x10120fec1d30a31 0x65c0dc420981be 0x15e414183de832f) (w 0x39401341b981be 0xdfc1ae828a804f 0x119a10bc115071e 0xfaa11ac2910526))) (q (q (w 0xa140b8424788de 0x7c022425f859e 0x5c407882a2803f 0x37c02e81310656) (w 0x60c0df82650a66 0x1102022c19f0a2a 0x424022846d0706 0x1160cf851501f2)) (q (w 0x60c06c832d00b9 0x43a02ec13f01da 0x99428a805d008a 0x99415b819f037e) (w 0xc2a022c19f037e 0x17607880ed0ab6 0x32c0018541003d 0x18c04d8103006e)))) (q (q (q (w 0xaec02e80d908fa 0x67c0df82b70386 0x26c13a81e88007 0x11f4098849b005a) (w 0x70c001837504be 0x48c07c82b705d6 0x1140df80df08fe 0x72c06c4003833e)) (q (w 0x6fc001844901e2 0x3d412a4003833e 0xe06f80450006 0x4200fc33f05b9) (w 0x102a008c29f0572 0x88c061402d8932 0x66c2bc40378572 0x7e410f40458386))) (q (q (w 0x102a031c30300bb 0xab4008409b89da 0xedc1ec80d48023 0x3641a3851e8187) (w 0x28c0ff802281ab 0xf8a011c12f025a 0x102a051c3e10162 0x45c20540b1867a)) (q (w 0x42608d840a8207 0x102a08bc3290815 0xcb4205411b865e 0x4be18d840a8247) (w 0x102a09fc30d059d 0xc94205419b862a 0x47e08f840a8397 0x102a0f4c3270815))))) (q (q (q (q (w 0xea420541f9874e 0x87e1eb840a83ff 0x102a12fc45b0815 0x135c2054261874a) (w 0x9e618b840a84eb 0x102a11cc2390815 0xcdc205407580ea 0xa0e2a8840a8503)) (q (w 0x102a02bc0570815 0xc340e641338266 0xa7e17a840a839b 0x102a151c3cd0815) (w 0xf1420542ad890a 0xade18684a28563 0x102a167c3430815 0x79c20540bf817e))) (q (q (w 0x2ee05d840a83cf 0x92a16ec4df0815 0x804205424b861a 0xae015840a8403) (w 0x9520a3c1470815 0x13ac2054255861a 0xbd622f840a85d7 0x102a074c0e90815)) (q (w 0x121c205430588ee 0x16e02d840a862b 0xe204ec09d0815 0x138c2054039861a) (w 0xc5e1ac840a861b 0x4960b48125037d 0x5f218dc0d3085d 0x23414c819305ee)))) (q (q (q (w 0x5f61c383c2811b 0xbfc15041938736 0x13c2150c37106de 0xa5c12c856708ca) (w 0x2d605a824685ef 0x10620b1c163037d 0x9dc06c42478006 0x2940e0c1c1095e)) (q (w 0xe741ec8362864b 0xb5c1088302864f 0x43c11382c509c2 0x3140f04211807a) (w 0x35c1b8842d02e2 0x114c0b4830101a6 0xf3c1a541718362 0x123c26741b1829e))) (q (q (w 0x11c017800883c3 0x5dc18940198032 0xbe41d183cb0376 0x12b413d83c7077a) (w 0x5de12c82330ace 0x73a13dc13f05b5 0xaba04ac26f012a 0xfe421242af85f6)) (q (w 0xd242b042c5832a 0x1c61fe807085af 0x1be037803f0ab1 0x1da038c05900e2) (w 0x360388059001a 0x16616281950835 0x3ea038c069018d 0x112063c10d01fa))))))) (q (q (q (q (q (q (w 0xa8a022c1c3033e 0x5c0f541958a56 0x10fc1e3838100fa 0xf8c1a782e508ea) (w 0x5e0e983c1086a 0x11d40cfc1510801 0xf8c0e9801705d2 0x70605c81c0802f)) (q (w 0x59c1cc81630a41 0xcc05b41638806 0xae400882c68067 0x59e13c8260816f) (w 0x10120e9c1a106d1 0x80407742618146 0xdcc02d828304ce 0xa0a02dc53702da))) (q (q (w 0x81c10d40ef85de 0x3b4078837305c2 0xdcc0b340ed81de 0x3b6076831a81df) (w 0x7a413881dd05e1 0x3b41b982ef06ae 0x86a02dc05b0572 0xdcc24081e90912)) (q (w 0xa440e3405b80b6 0xbcc13440ed8526 0x3c61de83b50112 0x100c16e847b0501) (w 0xd840c68191063e 0xf641de83b506ce 0x52c2a74167877e 0x3c416e818d0376)))) (q (q (q (w 0x59c1e383a3023e 0xa5415e8209016a 0x3c42af840281e3 0xe8c15e8209016a) (w 0x86425240f1878e 0x3c415f82c107de 0xa5415e8209016a 0x3c614e8144816b)) (q (w 0x4ea08fc1930709 0x2c417541458226 0x8e06b80228163 0x142416c849503b5) (w 0xeec15d81ed007e 0xbb41a6840c807f 0x56402f850a82cf 0x5ea02fc27503fe))) (q (q (w 0xad2010c1790042 0x1e407380e10086 0x4040598511007a 0x10e03c82bd014a) (w 0x1e615e83250165 0x1582059c19d0519 0x4e20acc497088a 0x6fc085814b01b6)) (q (w 0x125c0bf818d01e6 0x3ce08a838d072a 0x6d409cc2b30541 0x5e6221845482db) (w 0x36c20180350711 0x52c0d780ff0216 0xec25081c501b2 0x10040528277031a))))) (q (q (q (q (w 0x4a4097403b81be 0x51416740ff8262 0xd141e3831f071e 0x37411a410b857e) (w 0xd3c0ec800b01d6 0xf4403e80710ace 0xeb41c0838f077a 0x1a40aa84a70766)) (q (w 0x6342b0400b82a2 0xf1c18f83a306de 0xf8a038c2c30876 0x37615c840904b6) (w 0x8cc1d7828f0681 0x4a60a9840701d7 0xcc41d6821907e1 0x54c06e84ef04fe))) (q (q (w 0x5160c884f28263 0x74409f80e505c5 0x5dc147848d04a2 0x8cc06f840506e6) (w 0x5142074155880e 0x100c202815302aa 0x55606e840d01be 0x103410480dd0251)) (q (w 0x4c609884068253 0x4c4210856b0849 0x103406e80df0252 0x39426a84688253) (w 0x5de1fe817506e6 0x10240aa812900ce 0xeb425840678576 0x146c0e88207044a)))) (q (q (q (w 0xdcc0758413027e 0x10fc06e83e50262 0x100c18e84ee81d7 0x14a094c401080e) (w 0xc20084070906 0x3ac0cf8129080a 0x103403380dd087e 0x1022029c2bb0812)) (q (w 0xab2029c0530086 0x2a404f40678352 0x2cc00680fe8153 0xdcc009852702e6) (w 0xaa059c05301be 0xa5c0bb8121031a 0xae1fe806707e6 0x41c0c682ad07e5))) (q (q (w 0xac071840f0242 0x8241fe8153080e 0x374029840d0166 0xafa015c4090576) (w 0x5b41828017051e 0x63c090401781ba 0x36400b83f3052e 0x7ec00581d108e6)) (q (w 0x100c0548401081e 0x374206837304e6 0x101c015805307ca 0xef411880808017) (w 0x3b200bc2bf0216 0x27c24f812703b2 0xf4403d807d057e 0xecc1d68381077a)))))) (q (q (q (q (q (w 0x19e034815b094e 0x11cc07484d901b1 0x74420280e307e6 0x10041b98067052e) (w 0x5c203828f033e 0x10fc206819f0802 0x2c015805301ba 0x5405384328017)) (q (w 0x27402080e703aa 0x561b981a905ea 0xfca033c02b0801 0xa542078297002a) (w 0x10340338407002e 0x14c06e843f00e6 0x5601583e50016 0x104406082470821))) (q (q (w 0xc060843080cf 0xc20740738846 0x54400b8295080a 0x374033806900e6) (w 0x54005802b00a6 0xac4295809280cf 0x5c2bf83fb0406 0x10840a880690006)) (q (w 0x5403384290826 0xac02980dd0016 0x102402182bb0812 0xefa005c3e30572) (w 0xdcc02f401583c6 0x7a424440178016 0x1002015c4a508f2 0x8c409781130a8a)))) (q (q (q (w 0xdcc1bd83d504a6 0x10e005811701ba 0x1292029c20704f5 0x2c072810f0416) (w 0x4ec068813c80bf 0xe3c0dd81bd0786 0xb241d982950746 0x10fc0a6830f075e)) (q (w 0x1024119805f0802 0x37420282b9098a 0x19e0e5817880bf 0x13602683ab08cd) (w 0x2c05a8067081d 0x10c1e040678812 0x5c207843f013e 0x102406e80d903be))) (q (q (w 0xaa00bc00b00b6 0x5c06b806702de 0xaec02d84c50572 0x404202800b00be) (w 0x14c25240178572 0xae005837305ce 0x5c00582e703cd 0x82c24840178056)) (q (w 0x2c021c2e7094a 0xac02d801701b2 0xf7a005c3e30016 0x7d4173804f0922) (w 0xae1338094802f 0x3940bb806d08d1 0xf02027c4030016 0x7442b382db047a))))) (q (q (q (q (w 0x14e1b982f7052e 0x2402fc08f03a5 0x15dc28f84c701b2 0x13c200805307e6) (w 0xdcc00784c50806 0xa2a027c13f050a 0x1004172834f087a 0x36c07282db05da)) (q (w 0x4fc02782450552 0x10141b9840d04b2 0x57c013404f8812 0xcd40158016804f) (w 0x5e005804f027e 0x11c1a8802f01f5 0x89c270803d021a 0x2bc26784050066))) (q (q (w 0x5e00b802b814a 0x147c08681050281 0x1c07d402f81ea 0x434113856f0032) (w 0xae400b40078016 0x2b422c80d8802f 0x2c052827703c2 0x13ec1dc80f28033)) (q (w 0x100c1f98233006a 0x102420384010382 0xaec005801701be 0x5c01d81c88067) (w 0x54095403b8016 0x38c119840d0906 0x7041f98163081e 0x5d40058409080e)))) (q (q (q (w 0xec00b80330006 0x50a00ac2b90576 0xdcc07281570206 0x11e200bc0150016) (w 0x540058165022e 0x43c08e80d88067 0x394005801302ba 0xee2aa816c8027)) (q (w 0xdcc25e820d08e5 0x11c0db80d8808f 0xcc02180d8809f 0x59a019c01500b6) (w 0x1024202818f052e 0x10c01d83f28087 0x5c17680a9081e 0x10242068259080a))) (q (q (w 0x10c0378148802f 0x2c1f98035031e 0x103a01dc407080a 0x4c17680a9009e) (w 0x101c20280170076 0x102420682590806 0x133c01e80068027 0xcc00980a50142)) (q (w 0x4cc0d68564800f 0x5400582430a5a 0x3f406c401381ae 0x6413b803d0942) (w 0x114200bc00b014a 0x5c4207401982c2 0x11c009808d01b2 0xfcc201840701be))))))))) (q (q (q (q (q (q (q (w 0xed41ec800b0382 0xf1c1de83bf06fe 0xfcc12c8297057e 0x102420381c1081a) (w 0x4e00380170016 0x1c009816b0249 0x1b429d40078016 0x3941fe81f9021e)) (q (w 0xdaa009c0150016 0x540d181230176 0x3d40d38024802f 0x5e023801701b2) (w 0x332012c18d02cd 0x132c13780850422 0x14403a811b0912 0x11c158831900aa))) (q (q (w 0x5c18a810901ae 0x940058015000e 0x5c1fd80a10026 0xbc06c4013800e) (w 0x4e00380470026 0x65200bc0cd054d 0x5400980070342 0x3640d2851e804b)) (q (w 0x4c0038047004a 0x69408882a28027 0x5a012c0d901ea 0xb440878017807a) (w 0x142c1ab800500c2 0xc5c08b8165001a 0x1c1b98057017e 0x2c009801500b6)))) (q (q (q (w 0x5402d80d4800b 0x2240c68146801b 0x52c0cd83d3030a 0x2841b9835b061a) (w 0x124a017c0f5002a 0x14fc04c8051002e 0x66c1e9818b030a 0xe8c264814b0952)) (q (w 0xbc12b82bf078e 0x1014050854705a2 0x16c06c80f50222 0x1400683fb002a) (w 0x3600380130016 0x1dc03280830161 0x26a00bc0150016 0xbe00a8373053e))) (q (q (w 0x5c1ed835301dd 0xbc03b80cd003a 0x5402d80d901ea 0x15b200bc0070016) (w 0x3419a8017007a 0x1406c80f50222 0x16c0058007004e 0xc5a002c0150026)) (q (w 0x2c02b805f0a16 0x1c0028025002a 0x102400a801300b6 0x2c0cc8242800b) (w 0x362005c005000e 0x14132800b008e 0x1615c82bb000e 0x1401640078972))))) (q (q (q (q (w 0x3600283748017 0x4e00281f70051 0x89c01e80310421 0x5e00281fc802b) (w 0x8dc24484cb039d 0x7600280910512 0x72012c03d03c9 0xc9c0dd401d839a)) (q (w 0xa60028048804f 0xb02017c0050969 0x89c0124031877e 0xf40634025800a) (w 0x149c09680f68067 0x71401e80330386 0x128428980d88067 0xee01f81fb01f6))) (q (q (w 0x85c1f983c70255 0x52c0c681ab081a 0xb40e281c3005e 0x103c20484030afe) (w 0xc2016c0050076 0x103c18480c30432 0xfcc0fd8105052e 0x6340d580d9006a)) (q (w 0x71425081c30a4e 0xb420384090806 0x852016c0df0802 0x141654031800a) (w 0xee0028286806b 0x8e201ec00504bd 0x141274047800a 0x9cc0f58138800b)))) (q (q (q (w 0x14b407080d90036 0x2e405e81b30a56 0x6e0fd8169005a 0x38406c80190195) (w 0xb400d852d004a 0x3c4005401983f6 0x3200dc40d07e6 0x6fc213852d05aa)) (q (w 0x6c05c81ab0372 0x15fc016840d04b2 0x37c2018019081e 0x2b200cc409005e) (w 0x1024052803300f2 0xde41f140198032 0x21c17280c501b6 0x64111830b006e))) (q (q (w 0x37c200802f081a 0x8fc1d6804c8033 0x158416b84570736 0x8b4002401b829e) (w 0x1605280a3045e 0x136a016c37d0279 0x59406c4033852a 0xde1368307097e)) (q (w 0x119a024c0190809 0x1c41bb834f03ae 0xa6c11f808b086a 0x115c1cf806b051e) (w 0xe1408f82d702b2 0x12c00e83f3031e 0xbb401f852b0012 0x64206804904b2)))))) (q (q (q (q (q (w 0x5b200ec1370806 0xb5406c830b0442 0x7ec296800d050a 0x101c02183f3027e) (w 0x102401284cf003a 0x762018019026e 0xf8c21f817d041d 0x95c18482ff04d6)) (q (w 0x100c0248223016e 0x103409b82ed003a 0x11e200ec00b0032 0x36c199828b0296) (w 0x4fc13e801f01b2 0x56a021c2e703f6 0x10741f38069005a 0xe341d883e8805b))) (q (q (w 0x118401680430672 0x95c0ee814b02ca 0xccc115832308f2 0x143c06d81d101b2) (w 0x7ec09f801f05b6 0x2c00e82e7067e 0x98c01b82ae803f 0x7c19f82e70452)) (q (w 0x740fd81370032 0x7e01480aa803b 0x9c0f9825d0001 0xc841cb81450622) (w 0xf6424b8021081a 0xe7403583910796 0x45426883650736 0x4dc20782ed0322)))) (q (q (q (w 0x100c0248019003a 0x133c00a80ae8003 0x740008015814a 0x7420740218032) (w 0x74429e8030804f 0x75c147801b008e 0xb0c15f821903e2 0x113420383f3069e)) (q (w 0xe840548107086a 0x10242688259073e 0x6409b82ed081a 0x100c01381910042) (w 0x6400e80150092 0x6000800a802b 0x101400280290141 0x600080150032))) (q (q (w 0x134a002c2050075 0x8dc002401581ce 0xfc00480910912 0x10242078033080e) (w 0xb6c02480150806 0xcd401c82e7067e 0x74000813f094a 0xfdc14e84cc800b)) (q (w 0x164000841f083a 0x136a004c019003a 0x103c20483f3053a 0x400e80050012) (w 0x99c10f40058092 0x5610c8489054a 0x65c0b780d30599 0x400e81370046))))) (q (q (q (q (w 0x102200dc019019e 0xe44226803d002a 0x240dd839b0742 0x11e40a5801b00b2) (w 0x924133824d0482 0x874244821f03d2 0x940248005094a 0x419f801d0032)) (q (w 0x1400c802a800b 0x1c200800109ca 0x2001c0030003 0x68c00040058232) (w 0x5604b80008013 0x200cc1830001 0x624000401b811e 0x860c38000803b))) (q (q (w 0x2011c0f50001 0x604000402781f2 0xb628a80008053 0x2018c2030001) (w 0xbf40004033896e 0xe60498000806f 0x201dc23b0001 0x13fc000403d84aa)) (q (w 0x10e2388000807f 0x2022c0450001 0x7c130400180be 0x101200fc0a50426) (w 0xfc06c404786da 0x1534010403f807a 0xc2bf80d90062 0x141c16f40038046)))) (q (q (q (w 0x39c0ea8041001e 0x101424181b0801f 0x6342bc82e5081a 0x105414e842a8083) (w 0x105c20c83f508c6 0xa1406c80010082 0x60c68023027e 0xc24169805d0555)) (q (w 0x41c982230892 0x3c02180030042 0x4fc14280d90066 0x3c02180050046) (w 0x4fc011828501b2 0x11400f802a8003 0xe2a000c001014a 0x103c24183f30532))) (q (q (w 0xe20282ed080e 0x7400685030af1 0x2c0008513007e 0x5400780428003) (w 0xa82002c13f0002 0x88c0f78011002e 0x9642804011856e 0x101c1f984090466)) (q (w 0x9c0448011081a 0x8c14280d90052 0x3c021801b000a 0x18a008c001027e) (w 0xec18480cb05a6 0x11400682430a82 0x4c169830a802b 0x32403f81348027))))))) (q (q (q (w 0x4c21c80350496 0x59a006c223001a 0x5400683fb008e 0x10c00d80510022) (w 0x94142800f01b2 0x400c80290046 0x10a002c005027e 0x2bc267801b07ba)) (q (w 0x140528045003e 0xe2002c00b0002 0x2406c400d8222 0x26289803d005a) (w 0xb40c680310005 0xe400480370a26 0xe00080050222 0x11400f800d015d))) (w 0x140008003014a 0x1780070016 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2452349 : (runProg 5 (evenMask 217) (s2452349,get4 s2452349 0) p2452349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h55 h59 h61 h79 h87 h88 h95 h97 h103 h107 h117 h119 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u56 := (R u63 (R u55 (R u53 Z2808 53) 55) 63)
  have u51 := (R u63 (R u55 (R u53 Z2817 53) 55) 63)
  have u115 := (R (R (R Z3975 u15 15) u51 51) u79 79)
  have u120 := (R (R (R Z3977 u15 15) u56 56) u79 79)
  have good : Claims4 f s2452349 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1948 98),(R (R Z3964 u15 15) u79 79),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z612,Z2309,Z612,Z612⟩,⟨(R u82 Z1108 82),(R u120 Z2794 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1481,Z3439,Z1481,Z1481⟩⟩,⟨⟨(R u1 Z211 1),(R u120 (R u103 Z2043 103) 120),Z4069,(R u1 Z211 1)⟩,⟨Z720,Z2359,Z720,Z720⟩,⟨Z1280,Z2966,Z1280,Z1280⟩,⟨Z1532,Z3618,Z1532,Z1532⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R u98 Z2145 98),(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,⟨Z820,(R (R Z2459 u47 47) u64 64),Z820,Z820⟩,⟨Z1381,(R u127 Z3051 127),Z1381,Z1381⟩,⟨(R (R Z1655 u95 95) u128 128),Z3760,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z488,Z2242,Z488,Z488⟩,⟨(R u115 (R u87 Z950 87) 115),(R (R u115 Z2645 115) u119 119),(R u115 (R u87 Z950 87) 115),(R u115 (R u87 Z950 87) 115)⟩,⟨Z1432,(R (R Z3198 u61 61) u64 64),Z1432,Z1432⟩,⟨(R u98 Z1837 98),(R (R Z3897 u15 15) u79 79),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u103 Z1991 103),(R (R Z3972 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z618,(R Z2325 u125 125),Z618,Z618⟩,⟨(R u87 Z1167 87),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3574,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z233 65),(R u120 Z2051 120),Z4131,(R u65 Z233 65)⟩,⟨Z790,Z2367,Z790,Z790⟩,⟨(R u82 Z1316 82),Z2995,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1536,Z3639,Z1536,Z1536⟩⟩,⟨⟨(R Z404 u88 88),(R u98 Z2154 98),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z824 u79 79),(R Z2484 u128 128),(R Z824 u79 79),(R Z824 u79 79)⟩,⟨(R Z1393 u95 95),(R (R Z3092 u59 59) u64 64),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u98 Z1735 98),Z3823,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u43 Z522 43),Z2266,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u18 Z971 18),(R u120 (R u115 Z2679 115) 120),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1438,Z3221,Z1438,Z1438⟩,⟨(R u98 Z1841 98),Z3930,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u103 Z2007 103) u119 119),Z4035,(R u65 Z127 65)⟩,⟨Z651,Z2330,Z651,Z651⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2935 u59 59) u61 61),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1504,Z3589,Z1504,Z1504⟩⟩,⟨⟨Z287,Z2064,Z4167,Z287⟩,⟨Z794,Z2374,Z794,Z794⟩,⟨(R u82 Z1329 82),Z3003,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1541,Z3722,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R u43 Z2191 43) u47 47) u59 59),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u115 Z2624 115),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1404,Z3112,Z1404,Z1404⟩,⟨Z1746,Z3858,Z1746,Z1746⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z2271 u107 107),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z1011 82),(R u120 Z2691 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1444,(R (R Z3227 u125 125) u128 128),Z1444,Z1444⟩,⟨(R u34 Z1916 34),Z3939,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨Z172,Z2011,Z4049,Z172⟩,⟨(R Z666 u79 79),Z2339,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1267,(R Z2960 u125 125),Z1267,Z1267⟩,⟨Z1527,Z3602,Z1527,Z1527⟩⟩,⟨⟨(R u87 Z329 87),Z2109,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z815,(R u127 (R u103 Z2416 103) 127),Z815,Z815⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3015 u114 114),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1548,Z3739,Z1548,Z1548⟩⟩,⟨⟨(R u65 Z447 65),(R u43 Z2229 43),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u115 Z2640 115),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1424,(R Z3120 u128 128),Z1424,Z1424⟩,⟨(R u34 Z1812 34),Z3874,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z565,Z2276,Z565,Z565⟩,⟨(R u87 Z1063 87),(R u55 (R u53 Z2712 53) 55),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3318,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u98 Z1937 98),Z3946,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1950 98),(R (R Z3965 u15 15) u79 79),(R u65 Z24 65)⟩,⟨Z613,Z2311,Z613,Z613⟩,⟨(R u82 Z1109 82),(R (R Z2804 u114 114) u117 117),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1490,Z3493,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z225 65),(R u120 (R u103 Z2045 103) 120),Z4077,(R u65 Z225 65)⟩,⟨Z723,Z2361,Z723,Z723⟩,⟨(R Z1285 u81 81),(R Z2990 u50 50),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1533,Z3619,Z1533,Z1533⟩⟩,⟨⟨(R Z400 u88 88),(R u98 Z2148 98),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z821,(R (R Z2460 u47 47) u64 64),Z821,Z821⟩,⟨(R Z1389 u95 95),(R u127 (R u115 Z3055 115) 127),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z1656 u88 88) u95 95) u128 128),Z3762,(R (R (R Z1656 u88 88) u95 95) u128 128),(R (R (R Z1656 u88 88) u95 95) u128 128)⟩⟩,⟨⟨Z497,Z2261,Z497,Z497⟩,⟨(R u87 Z960 87),(R (R u115 Z2646 115) u119 119),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1433,(R (R Z3199 u61 61) u64 64),Z1433,Z1433⟩,⟨(R u98 Z1838 98),(R (R Z3919 u15 15) u79 79),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u103 Z1993 103),(R (R Z3978 u15 15) u79 79),(R u1 Z91 1)⟩,⟨Z626,(R Z2326 u125 125),Z626,Z626⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3575,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z2054 120),Z4132,(R u65 Z237 65)⟩,⟨Z791,Z2368,Z791,Z791⟩,⟨(R u82 Z1319 82),Z2997,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1538,Z3697,Z1538,Z1538⟩⟩,⟨⟨Z406,(R u98 Z2157 98),Z406,Z406⟩,⟨(R Z825 u79 79),(R Z2485 u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1394,(R (R Z3093 u59 59) u64 64),Z1394,Z1394⟩,⟨(R u98 Z1736 98),Z3833,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u43 Z532 43),Z2267,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u18 Z986 18),(R u120 (R u115 Z2680 115) 120),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1439,(R (R Z3224 u125 125) u128 128),Z1439,Z1439⟩,⟨Z1850,Z3931,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u103 Z2008 103) u119 119),Z4040,(R u65 Z128 65)⟩,⟨Z652,Z2331,Z652,Z652⟩,⟨Z1235,(R (R Z2938 u59 59) u61 61),Z1235,Z1235⟩,⟨Z1510,Z3591,Z1510,Z1510⟩⟩,⟨⟨Z288,(R u43 Z2076 43),Z288,Z288⟩,⟨Z795,Z2375,Z795,Z795⟩,⟨(R u82 Z1332 82),Z3004,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1542,Z3724,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R u43 Z2193 43) u47 47) u59 59),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u82 Z906 82),(R u115 Z2628 115),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1413,Z3113,Z1413,Z1413⟩,⟨(R u115 (R u103 Z1778 103) 115),Z3860,(R u115 (R u103 Z1778 103) 115),(R u115 (R u103 Z1778 103) 115)⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z2272 u107 107),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨Z1023,(R u55 (R u53 Z2703 53) 55),Z1023,Z1023⟩,⟨Z1446,(R u127 Z3258 127),Z1446,Z1446⟩,⟨(R u34 Z1922 34),(R (R Z3940 u15 15) u79 79),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R u103 Z2039 103),Z4050,(R Z188 u66 66)⟩,⟨Z701,Z2344,Z701,Z701⟩,⟨Z1268,(R Z2961 u125 125),Z1268,Z1268⟩,⟨Z1528,Z3614,Z1528,Z1528⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z2112 u97 97) u107 107),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z816,(R u127 (R u103 Z2422 103) 127),Z816,Z816⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z3016 u114 114),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3756,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R u43 Z2230 43),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z917,(R (R u115 Z2641 115) u119 119),Z917,Z917⟩,⟨Z1425,(R Z3122 u128 128),Z1425,Z1425⟩,⟨(R u98 Z1826 98),Z3875,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z588,(R (R Z2297 u47 47) u61 61),Z588,Z588⟩,⟨(R (R Z1074 u81 81) u117 117),(R u55 (R u53 Z2716 53) 55),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3333,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u98 Z1942 98),Z3951,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u103 Z1985 103),(R (R Z3966 u15 15) u79 79),(R u65 Z25 65)⟩,⟨Z614,Z2315,Z614,Z614⟩,⟨(R u82 Z1120 82),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3498,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z231 65),(R u103 Z2046 103),Z4078,(R u65 Z231 65)⟩,⟨Z777,Z2363,Z777,Z777⟩,⟨(R u18 Z1293 18),Z2992,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1534,Z3620,Z1534,Z1534⟩⟩,⟨⟨(R Z402 u88 88),(R u98 Z2151 98),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z822,Z2479,Z822,Z822⟩,⟨(R Z1390 u95 95),(R u127 Z3057 127),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R (R Z1657 u88 88) u95 95) u128 128),Z3763,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z1657 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R Z510 u66 66),Z2262,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u115 (R u87 Z961 87) 115),Z2647,(R u115 (R u87 Z961 87) 115),(R u115 (R u87 Z961 87) 115)⟩,⟨Z1436,(R (R Z3200 u61 61) u64 64),Z1436,Z1436⟩,⟨(R u98 Z1839 98),Z3923,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u103 Z2002 103),(R (R Z3979 u15 15) u79 79),(R u65 Z125 65)⟩,⟨Z628,(R Z2328 u125 125),Z628,Z628⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2912,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,⟨Z1500,Z3578,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z238 65),(R u120 Z2056 120),Z4139,(R u65 Z238 65)⟩,⟨Z792,Z2369,Z792,Z792⟩,⟨(R u82 Z1325 82),Z2998,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1539,Z3716,Z1539,Z1539⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z2158 98),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z827 u79 79),(R Z2486 u128 128),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1400,(R (R Z3094 u59 59) u64 64),Z1400,Z1400⟩,⟨(R u98 Z1739 98),Z3835,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z541,Z2269,Z541,Z541⟩,⟨(R u82 Z998 82),(R u115 Z2681 115),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1440,(R (R Z3225 u125 125) u128 128),Z1440,Z1440⟩,⟨(R u103 Z1893 103),Z3937,(R u103 Z1893 103),(R u103 Z1893 103)⟩⟩⟩,⟨⟨⟨Z139,(R (R u103 Z2009 103) u119 119),Z4041,Z139⟩,⟨Z654,Z2332,Z654,Z654⟩,⟨Z1248,Z2947,Z1248,Z1248⟩,⟨Z1516,Z3595,Z1516,Z1516⟩⟩,⟨⟨(R Z296 u66 66),(R Z2089 u33 33),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z796,Z2377,Z796,Z796⟩,⟨Z1337,Z3010,Z1337,Z1337⟩,⟨Z1545,Z3733,Z1545,Z1545⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u43 Z2195 43) u47 47) u59 59),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R u115 Z2629 115),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1421,(R Z3118 u128 128),Z1421,Z1421⟩,⟨(R u115 (R u103 Z1791 103) 115),Z3861,(R u115 (R u103 Z1791 103) 115),(R u115 (R u103 Z1791 103) 115)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z2273 u107 107),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R u87 Z1051 87),(R u53 Z2706 53),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1447,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z1447,Z1447⟩,⟨(R u98 Z1932 98),Z3944,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u120 (R u103 Z2040 103) 120),Z4056,(R Z190 u66 66)⟩,⟨Z718,Z2345,Z718,Z718⟩,⟨Z1273,(R Z2964 u125 125),Z1273,Z1273⟩,⟨Z1529,Z3615,Z1529,Z1529⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R u34 Z2122 34),(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,⟨Z817,Z2435,Z817,Z817⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 Z3045 127),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R Z1631 u31 31) u64 64),Z3758,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),(R u43 Z2231 43),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z940 u17 17) u23 23) u51 51),(R (R u115 Z2642 115) u119 119),(R (R (R Z940 u17 17) u23 23) u51 51),(R (R (R Z940 u17 17) u23 23) u51 51)⟩,⟨Z1428,(R Z3123 u128 128),Z1428,Z1428⟩,⟨(R u98 Z1827 98),Z3878,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z590,(R (R Z2299 u47 47) u61 61),Z590,Z590⟩,⟨(R u18 Z1087 18),Z2753,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3337,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u98 Z1943 98),Z3952,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u103 Z1989 103),(R (R Z3971 u15 15) u79 79),(R u65 Z28 65)⟩,⟨Z616,Z2324,Z616,Z616⟩,⟨(R u82 Z1121 82),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3572,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),(R u120 (R u103 Z2047 103) 120),Z4124,(R u65 Z232 65)⟩,⟨Z789,Z2365,Z789,Z789⟩,⟨(R u18 Z1308 18),Z2994,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1535,Z3632,Z1535,Z1535⟩⟩,⟨⟨(R Z403 u88 88),(R u98 Z2152 98),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z823,(R Z2482 u128 128),Z823,Z823⟩,⟨(R Z1392 u95 95),(R u127 (R u115 Z3062 115) 127),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3764,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z512,Z2265,Z512,Z512⟩,⟨(R u115 (R u87 Z962 87) 115),(R u120 (R u115 Z2678 115) 120),(R u115 (R u87 Z962 87) 115),(R u115 (R u87 Z962 87) 115)⟩,⟨Z1437,(R (R Z3201 u61 61) u64 64),Z1437,Z1437⟩,⟨(R u98 Z1840 98),Z3924,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u103 Z2005 103) u119 119),(R (R Z3980 u15 15) u79 79),(R u65 Z126 65)⟩,⟨Z650,Z2329,Z650,Z650⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R Z2933 u59 59) u61 61),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,⟨Z1503,Z3579,Z1503,Z1503⟩⟩,⟨⟨Z275,(R u120 Z2057 120),Z4140,Z275⟩,⟨Z793,Z2370,Z793,Z793⟩,⟨(R u82 Z1328 82),Z3001,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z1540,Z3719,Z1540,Z1540⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z2160 98),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z828 u79 79),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1401,(R (R Z3096 u59 59) u64 64),Z1401,Z1401⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3848,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z546,(R Z2270 u107 107),Z546,Z546⟩,⟨(R u82 Z1000 82),(R u115 Z2682 115),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1441,(R (R Z3226 u125 125) u128 128),Z1441,Z1441⟩,⟨(R (R Z1903 u97 97) u117 117),Z3938,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨Z141,(R (R u103 Z2010 103) u119 119),Z4048,Z141⟩,⟨Z663,Z2333,Z663,Z663⟩,⟨Z1265,(R Z2959 u125 125),Z1265,Z1265⟩,⟨Z1525,Z3596,Z1525,Z1525⟩⟩,⟨⟨(R Z298 u66 66),Z2097,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z797,(R u127 Z2411 127),Z797,Z797⟩,⟨Z1341,(R Z3012 u114 114),Z1341,Z1341⟩,⟨Z1546,Z3735,Z1546,Z1546⟩⟩,⟨⟨(R u65 Z446 65),Z2223,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R u115 Z2630 115),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1423,(R Z3119 u128 128),Z1423,Z1423⟩,⟨(R u34 Z1811 34),Z3866,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z2274 u107 107),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u87 Z1052 87),(R u53 Z2710 53),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1453,Z3317,Z1453,Z1453⟩,⟨(R u98 Z1936 98),Z3945,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u103 Z2042 103),Z4064,(R Z191 u66 66)⟩,⟨Z719,Z2358,Z719,Z719⟩,⟨Z1274,Z2965,Z1274,Z1274⟩,⟨Z1530,Z3616,Z1530,Z1530⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R u34 Z2134 34),(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,⟨Z818,(R (R Z2458 u47 47) u64 64),Z818,Z818⟩,⟨Z1370,(R u127 (R u115 Z3049 115) 127),Z1370,Z1370⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),Z3759,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R u43 Z2233 43),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u87 Z948 87),(R (R u115 Z2643 115) u119 119),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1430,Z3177,Z1430,Z1430⟩,⟨(R u98 Z1836 98),Z3881,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z610,(R (R Z2300 u47 47) u61 61),Z610,Z610⟩,⟨(R u82 Z1107 82),(R u120 Z2793 120),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3339,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u98 Z1944 98),Z3960,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2452349 ok2452349)
