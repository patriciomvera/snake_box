import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2084366 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355683172466) (lf 90119) (lf 90119)) (lf 1417261) (lf 48934106587159) (lf 136904768684216)) (node (lf 918828891648401546) (lf 35737953443865) (lf 6510321741) (lf 3506491)) (node (lf 118207768879239) (lf 127007486173319) (lf 127008761233574) (lf 3375473)) (node (lf 106113677893785) (lf 53331750412365) (lf 16175177937) (lf 133051376877596))) (node (node (lf 11208302727) (lf 11745419407) (lf 14430134471) (lf 3227907)) (node (lf 113809185431687) (lf 33539064422427) (lf 139103053717661) (lf 3162439)) (node (lf 119309428072601) (lf 14564335817) (lf 136904835670185) (lf 3219847)) (node (lf 1482925) (lf 114912858284177) (lf 134156727894194) (lf 105565599039546))) (node (node (lf 110511187435657) (lf 16174620817) (lf 66526963769369) (lf 3391773)) (node (lf 14027071633) (lf 35738221977629) (lf 1585320401323098192) (lf 3211609)) (node (lf 483355) (lf 113263389532298) (lf 129758144512202) (lf 1179664)) (node (lf 7046897705) (lf 1728595) (lf 139104933028021) (lf 136352327729216))) (node (node (lf 10403045515) (lf 1482805) (lf 136903761928345) (lf 3211559)) (node (lf 14161436819) (lf 1679561) (lf 16242262243) (lf 3162467)) (node (lf 121506572230805) (lf 14027432077) (lf 130307900154029) (lf 113259898847256)) (node (lf 10994520702001000833034) (lf 5973385237) (lf 66528440393785) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 11611234445) (lf 47834326425623) (lf 1711436585663037500)) (node (lf 3154255887) (lf 11511308765289616048152) (lf 8389369933) (lf 3375425)) (node (lf 117657878806662) (lf 1035945575462789254) (lf 66528037642281) (lf 3482023)) (node (lf 123708011454621) (lf 44535523123217) (lf 65428794531923) (lf 136351119769646))) (node (node (lf 13355835527) (lf 16174669997) (lf 1777753) (lf 3326211)) (node (lf 927837190414786698) (lf 102816351084699) (lf 1135030266232471708) (lf 3244363)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 1117024664621220008) (lf 3473789)) (node (lf 56628003266567) (lf 132506252353741) (lf 68727597867123) (lf 126456320278586))) (node (node (lf 900812294115631238) (lf 1080959579624636560) (lf 123709622509769) (lf 3408159)) (node (lf 3422740499) (lf 68723839311901) (lf 15101272273) (lf 3440987)) (node (lf 102814874558603) (lf 5436448843) (lf 1941613) (lf 117657408552976)) (node (lf 1515689) (lf 5839151123) (lf 1117027414004367540) (lf 126457662455886))) (node (node (lf 13624369291) (lf 7852236853) (lf 9150593986187843141784) (lf 3359023)) (node (lf 117108525703317) (lf 1630279) (lf 65427989127239) (lf 3424615)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 1135039063399415980) (lf 133051108442136)) (node (lf 96218878664843) (lf 14832804051) (lf 66527500640313) (lf 138553498501216)))) (node (node (node (lf 4764803079) (lf 15906218125) (lf 12617969311018801217558) (lf 139104597410012)) (node (lf 5301723147) (lf 106115288604825) (lf 68725987057693) (lf 3522881)) (node (lf 101715631349911) (lf 7047028807) (lf 132506789404873) (lf 3424627)) (node (lf 123708011454609) (lf 62128917192781) (lf 13651122103080490647602) (lf 1753174))) (node (node (lf 7305658333200028598407) (lf 12953444497) (lf 66526963769431) (lf 3547567)) (node (lf 1225023080250851336) (lf 102816283967642) (lf 1761487) (lf 3457359)) (node (lf 1946378251) (lf 7181279307) (lf 1630362445917470794) (lf 3383707)) (node (lf 127004935774343) (lf 123709085524113) (lf 13724936101522781667380) (lf 138550948364346))) (node (node (lf 1006739467) (lf 1466419) (lf 119311441666201) (lf 3522847)) (node (lf 10403094675) (lf 1581121) (lf 1013430876934635680) (lf 3318163)) (node (lf 102264984453258) (lf 5436448781) (lf 68727060930637) (lf 131951059927056)) (node (lf 15637749897) (lf 133604958691475) (lf 8121147495) (lf 136353267253326))) (node (node (lf 9887797121271134789642) (lf 16443154611) (lf 6241738779) (lf 3522863)) (node (lf 1237015) (lf 47834057990151) (lf 13208400238713586335782) (lf 3342697)) (node (lf 990879889489035404) (lf 1504246261309063238) (lf 1974385) (lf 102265050841116)) (node (lf 102816082649227) (lf 16443449557) (lf 13872496543862660726840) (lf 136354877866086)))) (node (node (node (lf 2617434119) (lf 166029410222094) (lf 14564384979) (lf 3129462)) (node (lf 81605370723237347941498886) (lf 864792845361676440) (lf 123709890928797) (lf 3227973)) (node (lf 101715094446217) (lf 14027399367) (lf 128108608430249) (lf 3375481)) (node (lf 1008911880453030032) (lf 62128917192721) (lf 134706483716275) (lf 1966192))) (node (node (lf 92919001325703) (lf 16174817453) (lf 66526963769429) (lf 3244301)) (node (lf 114908697043081) (lf 35738222026781) (lf 1585320401323098192) (lf 3359063)) (node (lf 3959644179) (lf 12175328513094859710474) (lf 130307900334283) (lf 3506559)) (node (lf 126455112851590) (lf 8855378520966094717072) (lf 139104664576213) (lf 126456722931776))) (node (node (lf 5033385995) (lf 133602810945683) (lf 136903762026649) (lf 3260709)) (node (lf 12013723795) (lf 12953526433) (lf 194621209362531) (lf 3473761)) (node (lf 10478164998020038557708) (lf 15906480331) (lf 132507057873101) (lf 85772107743256)) (node (lf 32438747488267) (lf 1744981) (lf 7986798679) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 1098979476296319124) (lf 190221686226970) (lf 3277113)) (node (lf 5838659603) (lf 127007486189767) (lf 127008828350631) (lf 3506539)) (node (lf 19193348110) (lf 14027448523) (lf 202317723664464) (lf 123155772080156)) (node (lf 837765199746654346) (lf 16443416725) (lf 136904835801273) (lf 136355146301546))))) (node (node (node (node (node (lf 155659) (lf 138555109113976) (lf 155659) (lf 155659)) (lf 4094009387) (lf 48934106488855) (lf 1121530463204868280)) (node (lf 918828892453707914) (lf 66524816023593) (lf 8389402717) (lf 3522875)) (node (lf 83573018345606) (lf 127008023044231) (lf 1908841) (lf 3408241)) (node (lf 123705863938201) (lf 44535523155985) (lf 16175145169) (lf 136349911810076))) (node (node (lf 13355786375) (lf 96218677297294) (lf 14430134423) (lf 3260675)) (node (lf 113811198697611) (lf 1414163272303001626) (lf 139103053652125) (lf 3211591)) (node (lf 6789122479188201341064) (lf 15638077641) (lf 1117024664621465768) (lf 3375485)) (node (lf 12081004712) (lf 132506252353743) (lf 134156727763122) (lf 113262180548666))) (node (node (lf 110512261177481) (lf 16174817425) (lf 103972048106303450790821912) (lf 3490077)) (node (lf 7674566190327676371080) (lf 68723839311925) (lf 15101305049) (lf 3277145)) (node (lf 3959644179) (lf 128656552321162) (lf 129758144512170) (lf 102264245534736)) (node (lf 1384615) (lf 5839167571) (lf 136905641074869) (lf 138551351017536))) (node (node (lf 11476787339) (lf 7852171315) (lf 9150593986187843240136) (lf 3244331)) (node (lf 86321931657363) (lf 1745097) (lf 1892455) (lf 3260771)) (node (lf 121506572230797) (lf 15906611405) (lf 139104396091597) (lf 126454038577176)) (node (lf 10994736874783114616842) (lf 7852499029) (lf 66528440164409) (lf 128657893703776)))) (node (node (node (lf 1204363) (lf 15906218155) (lf 65426781003799) (lf 1711436585662906428)) (node (lf 5301739535) (lf 106115288703129) (lf 8389369885) (lf 3408193)) (node (lf 1253401) (lf 1646665) (lf 13282160193960348811304) (lf 3506545)) (node (lf 106113677861009) (lf 62128917192783) (lf 64329148424243) (lf 1523770))) (node (node (lf 11208417415) (lf 12953444521) (lf 53332287348821) (lf 3350935)) (node (lf 927837190414786694) (lf 12550815914) (lf 1135030266232406172) (lf 3342667)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 1925227) (lf 3506557)) (node (lf 1324114368224616454) (lf 123709085556881) (lf 68727329415253) (lf 128655343566906))) (node (node (lf 900812294652502150) (lf 1080969475363537040) (lf 136904298930391) (lf 3440927)) (node (lf 5570224147) (lf 68723570810909) (lf 15101272225) (lf 3473755)) (node (lf 85772310036618) (lf 6241755211) (lf 68727060930667) (lf 123154966773776)) (node (lf 1384585) (lf 7718199315) (lf 1135041812513849524) (lf 128656685744206))) (node (node (lf 13624500363) (lf 7852171285) (lf 9150593986187708924056) (lf 3408175)) (node (lf 954848893111279762) (lf 47834058006599) (lf 57731273252903) (lf 3178857)) (node (lf 990879889489084564) (lf 1695823) (lf 1080994218401956012) (lf 136349643374616)) (node (lf 129204361732267) (lf 16443416787) (lf 13872496543863466164312) (lf 128658296356966)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 12618104419557713788950) (lf 16980541676)) (node (lf 3154239495) (lf 136902151184553) (lf 68725718556701) (lf 3547567)) (node (lf 119307817394327) (lf 5973352521) (lf 132506789404841) (lf 3309941)) (node (lf 1008894837687255184) (lf 53331750395921) (lf 13651122103080490516530) (lf 1835104))) (node (node (lf 1122313) (lf 16174817455) (lf 53332287348761) (lf 3383707)) (node (lf 114908697059469) (lf 102816283967642) (lf 15034138830) (lf 3490127)) (node (lf 3959660571) (lf 7181295691) (lf 1630362445917470762) (lf 3408255)) (node (lf 127005338427527) (lf 132505178546321) (lf 139104933028083) (lf 113262583201856))) (node (node (lf 1812062219) (lf 1378133375302656018) (lf 136903762043033) (lf 3178789)) (node (lf 12013707411) (lf 175926223011896) (lf 1859683) (lf 3375457)) (node (lf 1286173) (lf 6241755149) (lf 68727060930605) (lf 133050571571216)) (node (lf 1400875) (lf 133605092909203) (lf 8121147479) (lf 138552290541646))) (node (node (lf 86321394720907) (lf 12416622741) (lf 5570650139) (lf 3277107)) (node (lf 1677910035) (lf 56630687883271) (lf 128108608643271) (lf 3359083)) (node (lf 1812127759) (lf 1504246261309063182) (lf 1657386792527921232) (lf 105563585773596)) (node (lf 129205167055019) (lf 14564368533) (lf 136905641238745) (lf 138553901154406)))) (node (node (node (lf 4764917767) (lf 1360112928808026126) (lf 119311441748167) (lf 3162371)) (node (lf 96216999387275) (lf 1116998273120764072) (lf 139103322218701) (lf 3260741)) (node (lf 119307280490633) (lf 14564270279) (lf 136905372803273) (lf 3424633)) (node (lf 160532187676712) (lf 132505178595533) (lf 134706483585203) (lf 1982578))) (node (node (lf 110511187370119) (lf 16174653585) (lf 53332287332377) (lf 3244303)) (node (lf 14026940557) (lf 68723839311931) (lf 193520556802136) (lf 3424599)) (node (lf 221203) (lf 129206509478091) (lf 130307900334251) (lf 3539327)) (node (lf 1384489) (lf 8855446076609906966672) (lf 139104664576181) (lf 128655746220096))) (node (node (lf 10403029131) (lf 133603213598867) (lf 136904298930377) (lf 3309861)) (node (lf 14161207443) (lf 12953518240) (lf 133606435250403) (lf 3490145)) (node (lf 88521223397525) (lf 13758980237) (lf 132507057873069) (lf 1245208)) (node (lf 58827831894059) (lf 5973385299) (lf 13798705064518622167126) (lf 133055269191766))) (node (node (lf 112710479126669) (lf 1515577) (lf 190221015138330) (lf 3309881)) (node (lf 5838659591) (lf 113812943986823) (lf 127558852821190) (lf 3539307)) (node (lf 19193315342) (lf 13893197967) (lf 1657386792527921232) (lf 126454307012636)) (node (lf 1053944579064430763) (lf 9003002018649834406036) (lf 136905574121688) (lf 138554169589866))))) (node (node (node (node (lf 141838208024582) (lf 7315365933) (lf 65426915254295) (lf 2072701)) (node (lf 918828892453732493) (lf 66524816023577) (lf 6510321693) (lf 3277117)) (node (lf 117657945956498) (lf 963883583378350214) (lf 66528037642343) (lf 3441009)) (node (lf 106113677893777) (lf 53331750412361) (lf 132506990739664) (lf 138548935098396))) (node (node (lf 10134610055) (lf 12953444525) (lf 14430036119) (lf 3285391)) (node (lf 113811198697607) (lf 1414163272302936090) (lf 1135030266232471756) (lf 3342663)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 1080992019110232232) (lf 3391869)) (node (lf 1368103) (lf 123709085573265) (lf 133605831098546) (lf 117660227125306))) (node (node (lf 110512261243017) (lf 864786797510852752) (lf 136903762043093) (lf 3522845)) (node (lf 1543675923) (lf 35738221912093) (lf 15101305041) (lf 3359067)) (node (lf 3959644171) (lf 128656686538890) (lf 129758144315562) (lf 105562780467216)) (node (lf 12416524455) (lf 7718215763) (lf 139104664330421) (lf 117661569302606))) (node (node (lf 13624270987) (lf 4094107701) (lf 8265118743802991411352) (lf 3309867)) (node (lf 99516071190675) (lf 1745101) (lf 57731273482311) (lf 3309923)) (node (lf 121506840682637) (lf 14832738445) (lf 139104396091565) (lf 128653061865496)) (node (lf 10994736881380184383498) (lf 7852433429) (lf 66528306077785) (lf 131956428636256)))) (node (node (node (lf 9799024774) (lf 1417357) (lf 65426780905495) (lf 1711436585126035516)) (node (lf 43433863553039) (lf 136902151184565) (lf 68725987057749) (lf 3473729)) (node (lf 31337759301653) (lf 5436416071) (lf 13282196222757367775272) (lf 3539313)) (node (lf 123705863905425) (lf 53331750412305) (lf 65428660052019) (lf 1572928))) (node (node (lf 13355901063) (lf 11745435793) (lf 66526426882133) (lf 3482023)) (node (lf 1187857) (lf 12550815898) (lf 1843415) (lf 3359055)) (node (lf 7969822190145161560200) (lf 1663051) (lf 59930565173291) (lf 3539325)) (node (lf 96218610196615) (lf 132505178579089) (lf 68727597867061) (lf 131953878499386))) (node (node (lf 900812294652559497) (lf 1080969475363504272) (lf 123709622509721) (lf 3473695)) (node (lf 3422773267) (lf 68723570745373) (lf 15101206689) (lf 3490139)) (node (lf 102265051635858) (lf 6241787981) (lf 62129722712141) (lf 126453501706256)) (node (lf 1908905) (lf 12470512451469814947858) (lf 1135043461982617780) (lf 131955220676686))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 6241804363) (lf 3457327)) (node (lf 954862087250813074) (lf 56630687899719) (lf 65427854647335) (lf 3260777)) (node (lf 990879889489084556) (lf 44535523139599) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 102815948431499) (lf 14295916693) (lf 13872496543863466164280) (lf 131956831289446)))) (node (node (node (lf 2617368583) (lf 166029410254886) (lf 12618104419557713690646) (lf 16980541660)) (node (lf 5301723143) (lf 136902151184537) (lf 68725718491165) (lf 3178821)) (node (lf 101715631349909) (lf 7047094345) (lf 136904835915977) (lf 3252619)) (node (lf 1008911880453062808) (lf 62128917192777) (lf 13651122102529593851954) (lf 1884262))) (node (node (lf 9740205152083657170950) (lf 16174669969) (lf 66526426882121) (lf 3227913)) (node (lf 88520417992841) (lf 35738222026805) (lf 1843297) (lf 3539279)) (node (lf 237595) (lf 5302214667) (lf 1630362445917274154) (lf 3441023)) (node (lf 95668787273862) (lf 132506252353681) (lf 136905641320661) (lf 117660629778496))) (node (node (lf 5033287691) (lf 102816485367955) (lf 136904298930389) (lf 3195173)) (node (lf 14161191059) (lf 21475369020) (lf 63229100089443) (lf 3408225)) (node (lf 10478164998020038606868) (lf 14027432139) (lf 13429734148749316948012) (lf 136349106503696)) (node (lf 32438747504683) (lf 117661972979858) (lf 7986896999) (lf 126458199326806))) (node (node (lf 95118293049483) (lf 16443187381) (lf 190221686292554) (lf 3326259)) (node (lf 1677910023) (lf 12027736546106405347334) (lf 128108608643239) (lf 3391851)) (node (lf 157231907782670) (lf 1504246261309030414) (lf 202317723697256) (lf 113260167282716)) (node (lf 129204361715851) (lf 16443482325) (lf 136905641238713) (lf 131957099724906)))) (node (node (node (lf 9597689991) (lf 11745452199) (lf 14564384967) (lf 3187075)) (node (lf 113809185431691) (lf 1116994424494424216) (lf 123709890863261) (lf 3293509)) (node (lf 101715631349897) (lf 15638012103) (lf 136905372803241) (lf 3449251)) (node (lf 1417385) (lf 114912858316945) (lf 133605898215603) (lf 2031736))) (node (node (lf 110512261111943) (lf 12953395345) (lf 66526963769417) (lf 3457297)) (node (lf 10805715081) (lf 68723570860085) (lf 193520556802128) (lf 3490135)) (node (lf 3959644171) (lf 129206509461643) (lf 130307900137643) (lf 83572547584016)) (node (lf 3825541159) (lf 8855446076609906933904) (lf 134706483601589) (lf 131954281152576))) (node (node (lf 11476770955) (lf 102266662445202) (lf 123709622395033) (lf 3326245)) (node (lf 12013756563) (lf 630857) (lf 15705358563) (lf 3514795)) (node (lf 121506840682651) (lf 14832771277) (lf 139104127639757) (lf 102264782405656)) (node (lf 58827026554891) (lf 6241853525) (lf 2039929) (lf 136353804124246))) (node (node (lf 112711552966797) (lf 35737953542169) (lf 1810525) (lf 3359035)) (node (lf 10256777027746147745798) (lf 127008023060679) (lf 127558852821158) (lf 3309933)) (node (lf 157231907782670) (lf 936862535504150670) (lf 132507057856721) (lf 128653330300956)) (node (lf 1053937981860438154) (lf 1761367) (lf 136905574121656) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 1417387) (lf 65426781003847) (lf 1711436585663037532)) (node (lf 1171471) (lf 11511056563710483300376) (lf 8389369941) (lf 3350935)) (node (lf 117657945956486) (lf 1035941177416278150) (lf 66528037642313) (lf 3457393)) (node (lf 123705863938193) (lf 62127843434569) (lf 1990771) (lf 1425454))) (node (node (lf 11208351879) (lf 11745468561) (lf 972895731106496662) (lf 3293443)) (node (lf 927820697673220230) (lf 1414162721943142426) (lf 1008927826794610844) (lf 3162443)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 1117020816129196200) (lf 3416479)) (node (lf 56628003282983) (lf 132505178595473) (lf 2007157) (lf 123157785346106))) (node (node (lf 756688309946753158) (lf 1080969475363537064) (lf 119311441764505) (lf 3359007)) (node (lf 1812127763) (lf 68723839311917) (lf 15101304993) (lf 3391835)) (node (lf 102814874558611) (lf 1679437) (lf 129207784521898) (lf 113259361976336)) (node (lf 15637749927) (lf 7718232147) (lf 1135043461982863540) (lf 123159127523406))) (node (node (lf 11476885643) (lf 7852204085) (lf 9150593986187843240088) (lf 3326251)) (node (lf 99516339658901) (lf 14228750536) (lf 57731273482279) (lf 3342691)) (node (lf 720662262378037388) (lf 15906480269) (lf 139104127393965) (lf 131951596797976)) (node (lf 102816082665643) (lf 14564368595) (lf 66528305946681) (lf 136354475212896)))) (node (node (node (lf 2617319431) (lf 1941677) (lf 12618104419557713788998) (lf 139104664527069)) (node (lf 3154239499) (lf 136901614280857) (lf 68725987057741) (lf 3506497)) (node (lf 101715094462613) (lf 5973286983) (lf 136905372803303) (lf 3391859)) (node (lf 123708011454617) (lf 62127843434513) (lf 13651122103080490647634) (lf 1687630))) (node (node (lf 13356032135) (lf 16174669993) (lf 53332287348809) (lf 3514795)) (node (lf 1225023080250851340) (lf 12550750362) (lf 1843407) (lf 3408207)) (node (lf 1269787) (lf 5302231115) (lf 59930564976683) (lf 3359103)) (node (lf 127005338443943) (lf 132506252353737) (lf 13724918087124272185396) (lf 136351925076026))) (node (node (lf 1138699) (lf 1080969475229286544) (lf 136903762043081) (lf 3490079)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 123709890961569) (lf 3539291)) (node (lf 102265051635850) (lf 7315529805) (lf 68726792478797) (lf 128652524994576)) (node (lf 15637881001) (lf 133605092925651) (lf 8121147507) (lf 133054732320846))) (node (node (lf 9887797121270329483274) (lf 12148170901) (lf 6241804315) (lf 3506479)) (node (lf 954862087519248530) (lf 56630687948871) (lf 13208400238713586335814) (lf 3309929)) (node (lf 990878240020267148) (lf 43435743043599) (lf 1135039063399170220) (lf 1277980)) (node (lf 129205167038635) (lf 14832836821) (lf 13872496543863466033208) (lf 133056342933606)))) (node (node (node (lf 4764852231) (lf 166029410254862) (lf 12618104419007622332438) (lf 16980476124)) (node (lf 5301985295) (lf 136901614182553) (lf 139103322218709) (lf 3195205)) (node (lf 119307817394325) (lf 5973286921) (lf 136904835915945) (lf 3309943)) (node (lf 1008911880453062800) (lf 53331750363153) (lf 134706483716307) (lf 1917034))) (node (node (lf 84122371432583) (lf 12953428113) (lf 66526426882073) (lf 3260681)) (node (lf 9731940489) (lf 35738222026797) (lf 53332555800657) (lf 3162451)) (node (lf 3959660571) (lf 7181262859) (lf 1630361895557480490) (lf 3473791)) (node (lf 126455515512999) (lf 8265082710607389065360) (lf 136905641320629) (lf 123158187999296))) (node (node (lf 2885902347) (lf 133603213615283) (lf 123709622493337) (lf 3227941)) (node (lf 10403111059) (lf 21475369016) (lf 194620672491619) (lf 3440993)) (node (lf 10478164998020038606860) (lf 14832738507) (lf 139104396091627) (lf 138548129792016)) (node (lf 58827026571307) (lf 133055269986450) (lf 7986896983) (lf 128657222615126))) (node (node (lf 112711552835723) (lf 16443154581) (lf 190221686292506) (lf 3211577)) (node (lf 5838675991) (lf 12027736550504451858438) (lf 128108608413863) (lf 3457387)) (node (lf 19193348118) (lf 1504245711217672206) (lf 202317723697232) (lf 117658213859356)) (node (lf 129205167022219) (lf 14832803989) (lf 136905641107641) (lf 133056611369066)))) (node (node (node (lf 10134560903) (lf 11745452175) (lf 14564384919) (lf 3195139)) (node (lf 96216999387271) (lf 1531963) (lf 139103322218653) (lf 3342661)) (node (lf 119307817394313) (lf 13490512009) (lf 132506789159081) (lf 3187075)) (node (lf 1482921) (lf 132505178595529) (lf 134156727894226) (lf 2064508))) (node (node (lf 92919001391241) (lf 16174817449) (lf 53332287234073) (lf 3211543)) (node (lf 14026940553) (lf 68723570860061) (lf 193520556769360) (lf 3539287)) (node (lf 221195) (lf 128656686547147) (lf 129207851638955) (lf 85771570872336)) (node (lf 2751782921) (lf 8855446076609772716176) (lf 139104933028053) (lf 133053792796736))) (node (node (lf 13624254603) (lf 133052988022930) (lf 136904298930329) (lf 3162407)) (node (lf 14161240211) (lf 178126521466952) (lf 16242229475) (lf 3539297)) (node (lf 86322065875085) (lf 15906513101) (lf 139104127639725) (lf 105563317338136)) (node (lf 58827831861259) (lf 7852466261) (lf 66528440393817) (lf 138552827412566))) (node (node (lf 774704907479523466) (lf 66524816023605) (lf 6510321749) (lf 3391803)) (node (lf 118207768879251) (lf 118210990497927) (lf 127558852591782) (lf 3285391)) (node (lf 88521223381137) (lf 1712209) (lf 16175177961) (lf 131951865233436)) (node (lf 1053944578930204810) (lf 65426915254355) (lf 136905573990584) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9a402c38b06e1 0x17643ee48078642 0x202e080800c9013 0x191a406c5d109dd) (w 0x2046344880f8e62 0x1f9a409c5050f29 0x1d8a40ac7e10a0a 0x205e28287638882)) (q (w 0xb5240cc7310d11 0x11043b3481b9022 0x5da40ec7fd0fca 0x20863d7881f8282) (w 0x1d6a348c6310d21 0x1d8c3f048238882 0x18bc34747638fe2 0x1e72412c64f05ae))) (q (q (w 0x4bc15648278a0a 0x20ae38e871a9053 0x1c1638d871d0e09 0xb9a416c4db09f5) (w 0x1cc4334482f88a2 0x20ce38e86d69063 0x17bc38dc4bf0e36 0x14142e885ea906b)) (q (w 0x20e640786d2906f 0x1cbc30c483b82f6 0x1cc4369483d8c66 0x2106398872e907f) (w 0x211630c88438da6 0x1cc433e4847897e 0x210642087188cfb 0x20de2e888370c32)))) (q (q (q (w 0x14a2424c8190cd1 0xd54403484b838e 0x213e3988700909b 0xda417348518e5e) (w 0x2156318865090a7 0x7cc111485782f2 0x216e0e982ae90b3 0x5e410b885d825e)) (q (w 0x18cc323866910bf 0x19a641887008c8f 0x1862430c4850efd 0x18c439d48638e72) (w 0x1932328c6510c32 0x1f52432c66d0e12 0x1fc2433c5d10ba6 0x5e2404c8671012))) (q (q (w 0x174c3ce48678282 0x1e52435c79110d3 0x21be3ce886d8ba2 0x15e2438c1db042d) (w 0x1c0416b84bf0bd2 0x322f4c6890da6 0x9d42e6487384b6 0x21de432817890eb)) (q (w 0x184a43cc26d04b9 0x19f4344487b8416 0x189432c819a90fb 0x6040c187b68cb3) (w 0x22062ab858490ff 0x168a441c4530c01 0x155c2a048858b66 0xb54408817a910f))))) (q (q (q (q (w 0x189434d82de9113 0x1a6e14581a28c4b 0x222e39287270da9 0x1b6a446c2910345) (w 0x2246347888f8dba 0x1c243584893897a 0x1ace36e86b28d63 0x20e425e48958cde)) (q (w 0x1a2a0bac175112f 0x3244cc7250e4e 0x1b1244dc1470292 0x227e369889d8e62) (w 0x19fa450c62f0d01 0x228e324867f8e4e 0x1c8a450c8a10d99 0x18ac34f48a5913a))) (q (q (w 0x1862453c65d05be 0x125c17347358e6a 0x83c30b48a98936 0x1a6e148869a9157) (w 0x19b2223c447105d 0x2c0a6466d8c5a 0x944151414d829e 0x20be06b8108829f)) (q (w 0x192c456c71d0d75 0x1ae639886b8915f 0x22c63ef85d31005 0x1a6a338c6310ce1) (w 0x117c43548b3844a 0x1e44218879c916b 0x1ae436948b78f26 0x22ee39387249173)))) (q (q (q (w 0x17fa45ec62f0c9d 0x1c8432a48bf88a6 0x12f2460c19b0cee 0x68a317c62f0db6) (w 0x12bc3c748c38456 0x231e11281a2918b 0x1eba464c69505bd 0x22d2465c7a50ba6)) (q (w 0x18ac32e48b5889a 0x184111462b8336 0x23362d985fe8cbb 0xaaa467c22b118d) (w 0x19540cd48d1840e 0xab403382aa8cab 0x235641886d291a7 0x151246bc89105a9))) (q (q (w 0x230414448d983e6 0x236e2d985a09183 0x1ab246ec4db0a85 0x238636988df8e62) (w 0x239625e88e386ea 0x1692473c7270d8d 0x143c3ff48e989b6 0x16cc2fd48eb8fe6)) (q (w 0x23be358864c91db 0xf1c3f748f186ea 0xaec15c878491e7 0xb5440c872e91eb) (w 0x23e616488f78c32 0x23ee3be82c90ff5 0xaba412c82502f5 0x3ba32ec1f10cba)))))) (q (q (q (q (q (w 0x23f606883f702c2 0x1de247fc26f01dd 0x21940bd4901826a 0x1f6a482c2191207) (w 0x1dea483c5d90baa 0x1ce2484c7a90266 0x193e32787398dba 0x1c1a485c65102f5)) (q (w 0x122c3f4490d8c5a 0xd7c2b7490f8ef2 0xb8c17283be9223 0x1cc639886f29227) (w 0x245615f81db0549 0x245e0ce81a10539 0x246615780dd04bd 0x19a42ba491b8556))) (q (q (w 0x1c4638e8710923b 0xa6a48fc8190de5 0x6da490c19d0342 0x22641694923838a) (w 0x249e13682ac924b 0xb4a494c2070345 0x21f4151492b8d12 0x1c7c30d492d85a6)) (q (w 0x66c0028653125f 0x75e0eb81dd1263 0x3ba0eec7270e1d 0x212416a470f87e6) (w 0x186c0024933842e 0x1bcc29a461b8c3a 0x1bce45d87028c3b 0x164a30ec6330c39)))) (q (q (q (w 0x81c0ff47038b52 0xa9249bc223126b 0x76c3c4487d90fa 0xe7c17347898f5e) (w 0x18c631886829273 0x1c8a341c2bf0c15 0x1a42a3493b8cfa 0x1942a3493d80ce)) (q (w 0x213c356493f80c6 0x18b6316868c8d5b 0x1c1a427c3f5094d 0x169c30a462d8c5a) (w 0x25062ab86108e0f 0x85a4a1c087042d 0xfc42e4491d923a 0x251e38486f6928b))) (q (q (w 0x1bd24a4c1db0a69 0x16042b546f58e4e 0x25362a486169297 0x85a4a7c5110b09) (w 0xfd430b46698cd2 0x1ade38f86b692a3 0x1c7c35349538d2a 0x25562a5860c8d4f)) (q (w 0x15da4abc2f909f5 0x1c7437449598a96 0x1c7615f87728dd3 0x93a4adc3ef05cd) (w 0x734293495d8342 0x116c17345278b0a 0x25862a287ba92bf 0x17ec30082750b95))))) (q (q (q (q (w 0x9340ce824a92c7 0x140c2d385fa8497 0x9ec2818600849b 0x259e136829892cb) (w 0x17ec2ff81cf0a49 0x25ae0e6860092d3 0x15d24b6c9470a69 0x19a42bb44e789ce)) (q (w 0x25be10789108cd3 0x18ce31987230c19 0xb7c002892f0d29 0x25c60e481a2925f) (w 0xa7616d81c90539 0xb9a4b9c3af05cd 0x229c0cd49758762 0x25de1f88610914f))) (q (q (w 0xc12021c04305cd 0x235c25d49798636 0x12a417284aa92f7 0x12ae1cc84be8953) (w 0x167a385c6dd0e15 0x113c2fd497d87ea 0x73c2ff497f8a42 0x2243a049818bf6)) (q (w 0x22bc20949838f0e 0x5dc41c84ba930b 0x262607b8176930f 0x17ba4c5c7270c91) (w 0x16a4420c6191082 0x211425d498d8b9e 0x26464738732931f 0x24ba4c9c61908ea)))) (q (q (q (w 0xb4a4cac32f066a 0xd8c2b649978592 0x11d431986c49333 0xdcc47084b88c67) (w 0x152c298499b8716 0x267e20284ba933b 0x1e7a4d0c18105b5 0x262c36349a38576)) (q (w 0x50423c881f0d8f 0xf241e1892e9317 0x117422b82e6934b 0x269e14282d688af) (w 0x25ca4afc45512bd 0x4d423c49738752 0x83c4cc49a98666 0x1c2436549998b0a))) (q (q (w 0x14dc23a86f78dee 0x7a40d149ab8666 0x26b60d981af001a 0x12fa4d7c2710555) (w 0x26ce0bc89b19072 0x5da4dac08b071a 0x1c6c2f849b78266 0x11e238dc5050882)) (q (w 0x70c11149b98906 0x11dc44f84ba9377 0x18643278178937b 0x18a434386aa8c9f) (w 0x1b6a355c0050672 0x14242ba46db8e16 0x14040e381b48e17 0x9442d149bf89f6))))))) (q (q (q (q (q (q (w 0x12fc47083709383 0x9d413685a29387 0x27062d389c0938b 0x1aee35d88330975) (w 0x15ca419c9b102ed 0x144c27e49b18716 0x27261c284be938f 0x1ce630c87390d79)) (q (w 0x7e24e5c7330c31 0x12444c749cd8416 0x2746241898e939f 0x186439287270e65) (w 0xb7a399c6070e4b 0x1c8c304469f8d3e 0x15bc0d889c693a7 0x226430649c78346))) (q (q (w 0x275e2be85fa93ab 0x151a4ecc88b0c0d 0x20fc25c49db8416 0x1b7435e472f8e5e) (w 0x20fe0fb88728d7b 0x277612e800b03f1 0x5da4efc6310e75 0x1c142b949e19072)) (q (w 0x1b7c34889968e0b 0x279615f82a293c7 0x15da4f3c18f05b5 0xc241be49e98716) (w 0x227c25e49eb8962 0x16c613385b093db 0x1a52428c8510c31 0x1a5616f86e10e3e)))) (q (q (q (w 0x104a406c5051019 0x180236bc6d7115a 0x27be28b84fd038a 0xb7a4f8c26d0345) (w 0x1bcc30346998d32 0xbc18249f38ae6 0x27de27d89f589fa 0x14024fcc3010a01)) (q (w 0x17ea425c4fb1096 0x16cc30849fb8a1e 0x27fe36984bc93fb 0x28060e9832d0a89) (w 0x1492501c141054d 0xdc0614a05839a 0x28260e38524940f 0x11e2505c5a70c15))) (q (q (w 0x1a7416f4a0d8282 0x169413885cc8d3b 0x1c4c2d74a0f8b3e 0x1cbe39786188b5f) (w 0x12f2508c51d0345 0x284e045837311c2 0x12fa4a9c95305bd 0x1b7436648e391c6)) (q (w 0x277e4ef86188d9b 0x12ea362c8190d89 0x1ac1a0481993c6 0xa8a4f1c5430a82) (w 0x8e40d149df93be 0x285e11d81a2942b 0x210c25e4a198482 0x286e24188438c32))))) (q (q (q (q (w 0x264630c899108ed 0x17aa50ec2ef06e1 0x143c2c24a1f8a06 0x288e04581789443) (w 0x23c604588f102f1 0x1247fc0d311fd 0x18a400246278c4e 0x187e30f80048c53)) (q (w 0x12310c6210009 0x194c0cd40058c46 0x194e32b819a8c47 0xb7a0cdc65b0335) (w 0x1c5c2ed42df8d2e 0x195e39d86188bb7 0x190230cc7370c31 0x1c2431e46418e4e))) (q (q (w 0x190e36e86428c7b 0x1b82322c6930c89 0x1c7c350465b8e3e 0x197e38f865e8d27) (w 0x195230fc7210c3d 0x1c8416f46558e42 0x18d638a863485bf 0x194a310c7150c41)) (q (w 0x1c5434c46538e2a 0x1a6637f86e28d2f 0x1bb231bc6ff0c6d 0x1bfc00246a18dfe) (w 0x189e3688626800b 0x199a34ec6d10d39 0x1a1c33a46678d0e 0x18a634386288ceb)))) (q (q (q (w 0x1c6a343c35f1295 0x5cc1bb46d18ba2 0x1ac423d84170dbb 0x1cd430c88e7115a) (w 0xccc50e46e19396 0x1abe47386ae8dc7 0x149c376c20f0ad9 0x1c2609b89e48dff)) (q (w 0x1a2238ac2b905a5 0x21442bb4717907a 0xa8615085348e37 0x68a38fc6c702f1) (w 0x1c9e11c8721847e 0x25f239bc5630a4d 0xfac2d2473b87d2 0x15940d1494b8b42))) (q (q (w 0x2796477817892fb 0x18a2376c6ed0b09 0x5ec50ec0fb01f2 0x18344528478944b) (w 0x289e15f848b026e 0x27ea514c2e91095 0xc040064a2b8b6a 0x28be47389ca945b)) (q (w 0x14c2518c48b1351 0x275416a4a3389a6 0x28d6269899c93ab 0x182251bc0e107a9) (w 0xf042d146f38de6 0x28ee0e989ae9473 0xe3c4f2c9e506e5 0x4d44c44a3d8116)))))) (q (q (q (q (q (w 0x29062878998947f 0x143c2c2854913a9 0x1c6e2a5871a93ab 0x28aa521c5630c2d) (w 0x144c0d14a4588aa 0x218c45e8176948f 0x292e1e589949493 0x18ce2a583330c65)) (q (w 0x293614682930345 0x11da38bc71705a5 0x162c23b4a4f8d8e 0x15022c5c60b0e12) (w 0x82c2b747098a92 0xbac4ca4a518a8e 0x29562ab89e294a7 0x8142aa869d0df9))) (q (q (w 0x154c2a888a68aab 0x295e2a585728dfb 0x296631486a505e9 0x185252dc12f02ed) (w 0x143c4fb4a5d8b7e 0x122c09b858a94bf 0xb5c31685788b17 0x4d424584768c5b)) (q (w 0x298e12882ac94c3 0x3440764a65825e 0x1502533c17102da 0x28ca534c9e306ae) (w 0x254c1e64a338a92 0x29ae1c2838112a7 0x264a536c5bb0345 0x5c17b49938666)))) (q (q (q (w 0x1cbe1c5872e94df 0xb9a285c1c10a15 0x185c538c4a10946 0x29d62e7886294e7) (w 0x25da53bc3331385 0x14242bc497787de 0x29e6210884a8a13 0x13ea53dc54b0c0d)) (q (w 0x18a253ec2fd0a22 0x9c41564a7f812a 0x2a0e1e084769503 0x29f2542c2fd09f5) (w 0xc642c24a8789b6 0xb1c0cd4a89863a 0xdcc53783709517 0x2a3626d8a0e94df))) (q (q (w 0x17c2547c4db0a81 0xf3c2cf45b18b62 0x16c42f545f18b72 0x2a462dd85a08b63) (w 0x17ba549c2830335 0x15e2285c5eb0a16 0x18ac37845ef8a0a 0x182c44584ba8de3)) (q (w 0xb4c44884ba9117 0x2a5e0e181b4952b 0xdca54cc2710345 0x9c412e4a9b865a) (w 0x140418e84fc953b 0x1b5e36b84ba953f 0x278a550c091125d 0x2a8e26d8a8f06ae))))) (q (q (q (q (w 0x5da552c2ff05cd 0xc944404aa7912e 0x95c2d04aa98642 0x2ab60a482ae9557) (w 0x3fc0064aaf83ee 0xaec47b4ab18202 0x2ad601781b49567 0x182a55bc2ef081d)) (q (w 0x7bc2b745e78bce 0xaba55cc5470a82 0x14443764abb83de 0x144426f4abd85c2) (w 0x2afe2ab888113c6 0x4ac09680cf01dd 0x2b063838840819f 0x5da561c8ef06e5))) (q (q (w 0x169c2fe4a4f949e 0x22ec169860b04f6 0x12f436f86d50d22 0x275628789d506fe) (w 0x2ad627e8ab509f5 0x9ec562c4290bfd 0x1502563c2d3131e 0x11141734ac98ab2)) (q (w 0x145427d4acb889e 0x2a1628a8a84959b 0x2b3e230845905cd 0x258a568c2710b95) (w 0xd744034ad387ea 0x146c4b1480787de 0x157c30b4ad585c6 0x2b6614b81a295af)))) (q (q (q (w 0x180256dc55d05cd 0xaec1694add852a 0x2b8615d82d495bf 0x258a571c5c10c29) (w 0x163a572c2e30646 0x13ea573c7350e22 0xcb43844ae98a06 0x181c12685728e13)) (q (w 0x1b5445d86d9121a 0x2bae0e48600849b 0x17040d14aed8a3a 0x2bc6103824495df) (w 0x2bce292819f0b95 0x220257ac5210345 0x1cc44ce4af792e6 0xf161e28a4a95f3))) (q (q (w 0x13ea525c2bb12f5 0xf1c55b4afb883a 0x1ce62eb87390baa 0x2af2492c9250c15) (w 0x1a5426c4ab78642 0x295e1c58a568d2b 0x2bf62db82570b45 0x184a57fc5b30c25)) (q (w 0x158c4fe4b018aca 0x28dc2d04b0385ce 0xafc2c54a378b3e 0x2c1619d82e68b17) (w 0x1aac35282dd05e9 0x6c02c80c70c52 0x104c207847508ee 0xb8c2df896885bb)))))))) (q (q (q (q (q (q (q (w 0x28404e800c960f 0x232435383388143 0x2c262af86128d4f 0x15da52eca5d05cd) (w 0x6c17a4b0b8db6 0x185a586c413081e 0x2c461738b0f8aba 0x2b2216ec3c705b9)) (q (w 0x16a43054ac98676 0x2c5617184a69627 0x13ba58bc12f02f1 0x61416d4b1985d2) (w 0x16be34e85ae9637 0x256a58ec5b70345 0x8dc34d4b1f86ae 0xf7c2d74b2185b6))) (q (q (w 0x16d42cf426984d2 0x181a592c3cf1647 0x24e2134c60d04d2 0x36443c439b8736) (w 0x2aa44bb82e69273 0xb9423149778aae 0x21d416d4aa985c2 0x255e288895690eb)) (q (w 0x168a593c25b0565 0x227416e4b2984b2 0x175c25d86d30d72 0x2cae339825285bb) (w 0x12fa389c69d0e25 0x143c55a4b2d8db6 0x13ec192884a965f 0x2cce13a81a29663)))) (q (q (q (w 0x2cd628b82970c01 0x972566c2f91599 0xb942b54b3787a6 0x2cee36d85789673) (w 0x104a59ec3990956 0xf1c2074b3f878e 0x2d0e43982ac9683 0xb6a450c8a10549)) (q (w 0x17042ff4b45949a 0x2d262ae8610968f 0x1be25a5c5bb0c29 0x1c7c5184b4d8d66) (w 0x2d4638f89a8969f 0x184a5a9c2930c01 0xfc42e54b55841e 0xe6458584aa96af))) (q (q (w 0x2d6611b81a29617 0x7342944b5b847a 0x2d7e09b847696bb 0x1e6a5b0c4db1095) (w 0x120c5254b638b3e 0x235e15c88d696cb 0x1e6a40cc4911031 0x152c3cb4b678b46)) (q (w 0x2dae0f9879696d3 0x23925b6c2850f39 0x7cc15948e585d2 0x120c4498ae096df) (w 0x2dc626d85469127 0x68a5b9c4410f39 0xa1454a4b7584ae 0x212410b4b778882))))) (q (q (q (q (w 0x9fc16182d29093 0xb4c133860a96f3 0x21f457042678586 0x4fc313487d8576) (w 0x12641734b7b8276 0xe343a04b7d893a 0x2e0624289bc96ff 0x167a574c4d315d1)) (q (w 0xaba1f8c3f107ce 0x136c1f84b8383e6 0x2e1e11481a2970b 0x88a5c4c3e707a9) (w 0x6e41114b8b89f2 0xfc43cd4b8d9376 0x2e2e5c58546971f 0x1e6a5c8c0550d55))) (q (q (w 0x6bc27e4b9384b2 0x2e5e1aa8340972b 0xaaa5ccc6150f3d 0xd641a04b9b84ae) (w 0xdca5cec5470a86 0xb8c2344b9f91c2 0x1c4c2d8446788ce 0x16c614582da88d3)) (q (w 0x5c2389c25b0559 0x6e25d0c16d01a2 0x136c5284ba3838e 0x16dc2d04a51951e) (w 0x17943034ba584ae 0xabc06e82aa8bcb 0x2ea624184bc974f 0xd8c2934bab8da6)))) (q (q (q (w 0x2cfe2eb8b3e975b 0x5e25d7c1371229 0x24ec4aa4bb1826a 0x17ea48ac2bf122a) (w 0x2bcc4b4493b95a6 0x19c410b4ad392c6 0x169454e859e95e7 0x24c61018930953b)) (q (w 0x26fa5d9c2b905a9 0x27342a04bb585fa 0xc9427f49cd8a8e 0x2ee6011812a976f) (w 0x13064ac86db0981 0x184c5ddc363094d 0x76c3cb4bbd8c2a 0x169c3798574977f))) (q (q (w 0x1bce30085ff0a06 0x8525e0c1dd0b25 0xa42804bc38ce2 0x159c30b4bc5804e) (w 0x2f1e28d85848acf 0x28da5e4c55d0c25 0xfc42d98bc91596 0x9b458481a29793)) (q (w 0x16845e485ff1302 0xd642a34bc98b66 0xe3c4784bcb8a86 0x2f3e20c8a36979b) (w 0x2f4604b80890e8d 0x242a5e9c38f0af1 0x2e7c25f4bd5812e 0x2f3c2cf4b9f8716)))))) (q (q (q (q (q (w 0x4cc3ba4bcf87e2 0x12ea5ecc7a317af 0x156c2a14bdb8922 0x2f7e107854297bb) (w 0x260413681a303de 0x168407085ff10f2 0xdca5e7c59f179e 0x25c3d94be18716)) (q (w 0x2f964f6847897c7 0x2f9e0f086270cc9 0x15245f4c47d0c2d 0x1abe357837297d7) (w 0x185c30983f50b91 0x2fbe0f381a297db 0xa6a5f8c0490249 0xc125f9c1c504da))) (q (q (w 0x136c2804bf5953e 0x2fe626d84fc97ef 0x17225fdc3e907a9 0x157c2a1495192a2) (w 0xaba5ffc1eb17fb 0x9b41554c0183ce 0x171e4a885c69807 0x25461c683990f99)) (q (w 0x301624184850f09 0x301e3c184410eb1 0x30263d384850ee1 0xdca605c4850edd) (w 0x1b9c26c4c0d91be 0xccc1b8462b8c56 0x30461998372981f 0x1d3c609c2270345)))) (q (q (q (w 0x305e241879e982b 0x2cfa60cc1c91251 0x1c3c09146bb8d76 0xd8c2b5470f8256) (w 0x185430981f31837 0x307e13a8c03183b 0x1e6a610c1f31739 0x7cc2a34c238b4a)) (q (w 0x28e62d38a38984b 0x243a613c4830f25 0x96c3cd490f980a 0x1c4c06f85a29853) (w 0x184c60d86149857 0x307e60f82da9837 0x32616c4ad07a9 0x30c604f8c2f8136))) (q (q (w 0x68a4bac3ab12e9 0x8bc5c34c338416 0xd7445484a6986b 0x2f7261bc3f514e2) (w 0xc945044c3983d6 0xd261dc5fd0bfe 0xef2007c317001e 0xeda1ddc3bb05c2)) (q (w 0x19c15643b785ca 0x12f21dec271135e 0x25342bb4c3d8716 0xb8c4b98abc987f) (w 0xc5c00880349883 0xe3405884bf06ea 0xd62ab86168023 0xc5e3098c370c2d))))) (q (q (q (q (w 0x184a61bc5c10c25 0xccc23c4c438aae 0x73c1928528988b 0x76c29945f98bf2) (w 0xc9418d882c988f 0x312e28b84fc9893 0x3136182800907a9 0x972627c1c31569)) (q (w 0x38412e4c518012 0x2f22629c59f0b42 0x14441734c5589b6 0x14541734c578ab2) (w 0x316e034815098b3 0x10de3ce84370eb5 0xee262ec3230a51 0x1fea62fc2e305ca))) (q (q (w 0x1c042b94c618666 0x16c1b3808098c7 0x31960b581710c2e 0xab2633c29513cd) (w 0xa5416d4c6984aa 0x31b60f989ae98d7 0x31be3cc838b0f1d 0xb9a638c1330edd)) (q (w 0x31d628d8c738b86 0x4b263bc8dd0f35 0x25c3c74c7981ce 0x1a7c047862898f7) (w 0x31fe416879a98fb 0x3206567828f18f1 0x320e17082e508c9 0x16c2343c20f0d0d)))) (q (q (q (w 0x6fc0074c858302 0x6fe0c08c6a801f 0x307a5a0c5d71681 0x1c0554c1f8342) (w 0x2408340a98152 0x96c61540ab820a 0x41e1708abe820b 0x26255fc2b911ed)) (q (w 0x168204cc6210c76 0x2492310c94b0b9a 0x155c3cc463b8592 0x20b426d89f49857) (w 0x321e0e681a293eb 0x2e8a278c4d509e1 0x12ea5d1c02f09ee 0xe343ab4c89911e))) (q (q (w 0xe343ba4c8b8fa6 0x82c0ff4c8d8e7e 0x289a647c53d00d6 0xbbc3f94a278666) (w 0x152c2994c918fa6 0x29de1c58a769927 0x325627e8a9f0a51 0xa1e32a8677050d)) (q (w 0x7e233bc73b146d 0x325e2a1854100d6 0x1f1a286c6f10a19 0x32378c74b071e) (w 0x2f2c2b74c998146 0x14143fc4c9b8a86 0x2fd42804c9d8fd6 0xcb4199896097eb))))))) (q (q (q (q (q (q (w 0x327e199847a92c3 0x1bb2650c3330a6d 0x1f0a651c58506ce 0xccc5614ca58906) (w 0x329e06b82ac9587 0x22943054ca981b2 0x22744d44cab94c2 0x32be0ae8192995b)) (q (w 0xdf2658c3330f2d 0xaba659c2e10686 0x1bdc29b4cb580c2 0x32de1998c0c8def) (w 0x163a65cc5650c2d 0x171c5804cbb878e 0x82c1554cbd8aca 0x3306166819a997f))) (q (q (w 0x1e0a2a6c54d125d 0x12c43c74cc38916 0x1a1632c8684998b 0x331e1f683eb04f1) (w 0x1e6c664c5a90f39 0x2e9c034814a9997 0x10dc3c84ccd855e 0x152c46c8796999f)) (q (w 0x14142f64cd18a92 0x33561cc874099a7 0x17fa66bc0f50c51 0x27c1114a0b9416) (w 0x1be037815899b3 0x306c5f68b390b91 0x137418184fe82b3 0xc8c19086009673)))) (q (q (q (w 0xbee17d837c99b7 0x56466ec20f17d9 0x2f7e5ef8c9a99bf 0x182a670c7251625) (w 0x1c8c51cc4771472 0x338e431883d0d9a 0x1802670c5cf19c1 0xa4c28b85fd16ae)) (q (w 0x339614c85fe96af 0x2e9a673c40d02f5 0x15fc2fe4ce983ce 0x8e411f8aef0c26) (w 0x33b62d985fc99d7 0x262a677c3330f8d 0x29346754cf18666 0x2efc3c54ceb8472))) (q (q (w 0x5ac02d8080977f 0x4d43b84cf382e2 0x1d7407b87a499eb 0x1d6c07b87908f4b) (w 0x1e5c608878e99ef 0x85c432886699f3 0x235646a821690cb 0x225610b889506e5)) (q (w 0x195a67dc08910c9 0x76c67d4bc39786 0x1d4e3fb875319f7 0x30f441dc0971075) (w 0x2a4612b8a9099fb 0x15ba5fec1ef17f9 0x145c5a94cff86ce 0x340604b890496a7))))) (q (q (q (q (w 0x2b12681c6c714c1 0x182c25d8d058b4e 0xbbc19987ea9a0f 0x1e5a684c37506e6) (w 0x2c12e4d0b90e2 0x30c0e582469a1b 0xb242458caa848f 0x343e1478ad89957)) (q (w 0x1c6a688c2ef06e9 0x228423c4d13871e 0x50404481789143 0x89c11681a29a2b) (w 0x123c246869e9a2f 0x272621e89c89a33 0x16b62d485ad0c55 0x1432315c1b313f1))) (q (q (w 0x540d5450d8382 0x325200ac215042e 0x12e24fcc4fd039a 0x10e434e45e58bca) (w 0x22ec24189549a37 0xb9a68ec2d50d16 0x197c00a4d1f953e 0x251c29940158c46)) (q (w 0x18a435282f68cbf 0x26c43848be085ef 0x348605289368e13 0x20f439185e7131d) (w 0x32222f3c83d1256 0x182c492872b0bc6 0x17842ef8a949257 0x4f430d45e19256)))) (q (q (q (w 0x24ae28785fc827b 0x312a54ac45f0bfd 0x322626d8c4b835e 0x348e2ac833b0a89) (w 0x34962d2894b07a9 0x25ca693c1c30371 0x239c51c4d29948a 0x1b4c61e4a399176)) (q (w 0x16ba696c80f1a57 0x182c1a7831307ca 0x12ec30684bd02aa 0xa342ff4d2f8922) (w 0xe645d44d318b6e 0x99e1338d2e9753 0x4c697c313125d 0xd4402883e5018a))) (q (q (w 0x5dc25d84bd0c16 0x1c8c0ab815502f2 0x19f432188bd111e 0x4cc24882a30d02) (w 0x2fac25e4051857e 0x1a3c486888f0aee 0x1b1c4d443e58d1a 0x2d7a346ca230d03)) (q (w 0x2b3c3004d33890a 0x16fc4ba84d09a6b 0x16cc30a4d3788be 0x34ee14589e69a73) (w 0x2b1a69ec6511445 0x4f2563c6570d22 0x10f425c41398272 0x10f614682da827b)))))) (q (q (q (q (q (w 0x22744dc4d3f8346 0x24c04786269a83 0x18c279837c9a87 0x16e468f406383f2) (w 0x50451c4d1f89b6 0x136c5fa4d458906 0x17862f085e697eb 0x179e0a0814f1a89)) (q (w 0x110a6a2c3331419 0x151216fc2df0d82 0x3472360c207041e 0x9d43094d1d8576) (w 0x2a4e54982d69a8f 0x1f6a6a4c4d50b29 0x11f44c747db8b9e 0x33b41928a049a97))) (q (q (w 0xc945384a05919a 0x35364668ced1a72 0x347a6a7c3b3129d 0x353c5394d1f8aba) (w 0x353e37a853694e7 0x354648384d51396 0x219a54dca9b0a89 0xccc4a44d53812e)) (q (w 0x30c08d81709293 0x174c2eb88009aab 0x21a44e8879e9003 0x356624188029aaf) (w 0x355e1fe88b71aad 0x2ab26adcb7b0335 0xa0c5454aad83e2 0x357617484fe9517)))) (q (q (q (w 0x1e6a6afc20902dd 0x82c1574d6190e6 0x359640881789ac7 0x1e626b3cd570f25) (w 0x2b1a6b4c1a30a3a 0x120c563c60b0b4e 0x341a6b5c83d0e46 0x203c36986491176)) (q (w 0x1c963928ac69a0f 0xdf2563cd6b1acd 0x1a2416b4d6b85d2 0xa246b7c83d1adb) (w 0x42c0dd86590cf2 0x10a44e846798bba 0x260c57986569ae3 0x9c40d181e70f0e))) (q (q (w 0x74c33c8d710bfe 0x2b1c16382c3055e 0x2b1e6b3817f055a 0x12ec25f83971a31) (w 0x35ce4c1864e9a33 0xaa400e80210446 0x79c6b94d75825e 0x4bc0d18d750556)) (q (w 0x19d412985929ae7 0x10ac364869f0e22 0xd1c4de8477085e 0x170c3cd82e7078e) (w 0xe46b982610b6e 0x3c407c81290076 0x35c42ff85a71492 0x51c0ad800d0906))))) (q (q (q (q (w 0xa7c563812f0292 0x68a33acd6702fe 0x2b1e157816f0412 0x35ba6afcd5f055d) (w 0x19d633a8d7384f6 0x26f425d840b13c1 0xffc2028a4e93c3 0x4bc2418d7593c2)) (q (w 0x2ea45b4824c9aef 0x68c3cc81ef0732 0x120c3008b350a1e 0xc040d884fe9af3) (w 0x1740d1800d0a2e 0x35e408b816f0412 0x1d0412b825b055e 0x35e625982ad02fe))) (q (q (w 0xa3c14b8115158d 0x1e543cd8d771af2 0xff433a85d90bae 0x1a1416746759ace) (w 0x19d633a879e859f 0x182a342c05d02dd 0x16d447f4ac78906 0x2f2a6bbc5ff0252)) (q (w 0x15842a24d7989b6 0x35f62eb879a9af7 0xb242028d0702ed 0x26f26bfc76f13c2) (w 0x1e6c1e38cab1a0a 0xb243ba4cab8ede 0x223c34882669a0b 0x218c32b86411176)))) (q (q (q (w 0x1b5a133c2c91396 0x2bf42ff83c10852 0x30043c346d78b6e 0x33626c1c0971b03) (w 0x161c1334cd983e6 0x177409a8cab1afe 0x2f3a133c76f0922 0x359a655c59b0b3a)) (q (w 0x1ba133c67504ce 0x5dc31c826b0262 0x175c20286970b5e 0x18343058717069e) (w 0x190445d888f097a 0x1a24345868f101e 0x265c100842f0856 0x68c24882c91032))) (q (q (w 0x9ec14782970ede 0x17740cb80ad04ce 0x1802037c6751ace 0x1e7a098c2e70a42) (w 0x7bc6bd406f80de 0x1be037878c84cf 0x1e4a135c0a50445 0x4d439f406f80de)) (q (w 0x4bc4c181788b5f 0x7340d18207055e 0x10a456e85ff04e2 0xa54431898f117a) (w 0xffc4738a608c83 0x4d45d889e10c92 0x19043b786759306 0x230a320c90f0f3e))))))))) (q (q (q (q (q (q (q (q (w 0x263c21485ff04e2 0x27842148b529033 0x1e5412b81350346 0x20642ec8d7d0ede) (w 0x62c3208225121e 0x2ec2320c2950302 0x1dbc4c184bb1072 0x22dc4c74819916e)) (q (w 0xff46b3c90f1073 0x190632088690302 0x260c6bfc6511761 0x19d43cf4d858ede) (w 0x19d64878d850ede 0x1e643cb83990e35 0x1d04155823303e6 0x2c726c2c18b0f3e))) (q (q (w 0x278421485ff16a6 0x35f43b78795026a 0x23444878d850bb2 0x62c3208675052a) (w 0x143c3cc46418302 0xff441c46758f2a 0x604320890f10d2 0x1d1c1c587508c83)) (q (w 0xcb45b8495192a2 0x361e10382ae9b0b 0x29826c4c3bd0345 0x4d44c34d8b878e) (w 0xe6421887fc930f 0x1ba6c6c4bd0976 0x5ea037c7930c82 0x193436c8619133e)))) (q (q (q (w 0x2246c7c2170cda 0x74c0f387871b23 0x36460e98d909b27 0x1c9416382c30cf1) (w 0x1c9628b84fe8cf3 0x1e5425981b30602 0x7c433c85d9001a 0x96c0d18d910f0e)) (q (w 0x19e66c983fd04ae 0x35c42ff83f515a1 0x19e623e86791afa 0x1d02568c2570f35) (w 0xabc3c6879f0cf2 0x355c037819702ba 0x364e0bf84a88cf3 0xab233cc06f0cf2))) (q (q (w 0x19e42548d9582ba 0x260c6c7467980de 0x74c0d181e70f0e 0x11f40cb815d055e) (w 0x19e414b828f00de 0x19046ab806f1b26 0x17643ca406f8f26 0x19e624184ba8c83)) (q (w 0x17f41f7832508c9 0x2db43ad4d578bfe 0x35760d28d5c96db 0x3dc6c9c09702f5) (w 0x2b8c69c825e9b2f 0x17fa6ccc14702ba 0x68a6cdc5c1051e 0x2bfc4c08d9d841e))))) (q (q (q (q (w 0x37412f85b31b3f 0x1d026d0c06f1b36 0x2026c8c7871b22 0x38c0fe816f0aba) (w 0x185c12f820b0016 0xe644214da39a72 0x368c23e8d909b4b 0x366c0bf82af1b23)) (q (w 0x3640944da78852 0x23342df825f11fe 0x366c01f82971302 0x1e044d285929b53) (w 0x4d409f809303ba 0x36ae524890b1396 0x77420085930f35 0x169c3c389cb1b56))) (q (q (w 0x185c25383470b66 0x68c43d85bf0416 0x369a2c9c251055e 0x36842c94da79b32) (w 0x10bc6d381971b52 0x164e214806f1b36 0x1a24157880f14b5 0x9ec0d182d710f6)) (q (w 0x10142d988cd166a 0x164c3c68d7d0c82 0x164e03784291b36 0x1dbc52dc485131d) (w 0x369e0378d991b43 0x36461578d9b1b21 0x368a6d5c5b3146d 0x29c45714dad94e2)))) (q (q (q (w 0xabc6c884611b5a 0x36a40d14d9182fe 0x2eec57f4da99b36 0x2eec61b4dad9a72) (w 0x352c30b4bbb95c6 0x36a46d8c20b1b5f 0x7f42ae8dae9b67 0x2eec12f800b159e)) (q (w 0x36cc22c8dad1b62 0x36440cb806f055e 0x2eee2c98da700de 0x363a6c8c47d1a71) (w 0x34e44c181d308fa 0x1e1c0bf8d99055e 0x121409a89e09b1f 0x35f46c789e18ede))) (q (q (w 0x1e4c03785931776 0x2eee29082e68b27 0x157456782970261 0x82c2df81fd0346) (w 0x234c57186170c2a 0x4a2098cd950556 0x11da6c7c03f052e 0x11f46d3c6cd0802)) (q (w 0x82c30b88631492 0x35c0688d8f0346 0xaac469812f0296 0x36be2148d9b055a) (w 0x16cc6d9c9810345 0x36de58285409b6b 0x16cc6da887b0555 0x10a46cd8daf1afa)))))) (q (q (q (q (q (w 0x68c6d8879290f7 0x35c1558d9b1b1e 0xab4469814b01a2 0x138c16e879a9b5f) (w 0x185c6db847d09be 0x36c40fe852b0aba 0x2b3c6d6879306d6 0xaac6d7846108b2)) (q (w 0x4c40cb887b11a6 0x1e4a16ec06f0b26 0x65c43d82dd13c2 0x4c603785930262) (w 0x1e4216ec8510af1 0x24c63e45938962 0x2ec41e583db0692 0xc4c42a847708f2))) (q (q (w 0x210c32b898f11ce 0x21ee09a84851396 0x3f607e861f0c7d 0x66a098c1310b25) (w 0x1a74141827f0406 0x11fc1cb82d7042e 0x23dc34886710902 0x1e7432b898f108e)) (q (w 0x12c43a08983116e 0x5fc3c688690f0e 0x22dc6d0463f8262 0x4c431f88690962) (w 0x1fdc43d877c8263 0x218c6d38a488c7f 0x261a4f0cd75131e 0x11bc2094987890a)))) (q (q (q (w 0x218c4c78a490d7a 0x4c6098879298fb 0x1e426d3c391125d 0x21ea098c4b10262) (w 0x368c156487b8b9e 0x68410589189b47 0xaac46981fc9233 0x36c612081a29b5f)) (q (w 0x4c46dcc3fd0965 0x235646a84bc9b77 0x185c157847d03a6 0x36fe09884b29b7b) (w 0xb5a6e0c5770f31 0x370e1c583e587ca 0xfac2e5859b11a1 0xca40248023084e))) (q (q (w 0x220c0ce81a10252 0x202c25984530bfe 0x5240a3815b0966 0x2f46bb480b832e) (w 0x6841558ba704be 0x35de229820702fe 0x1dd43e682c90de5 0x30f2379c7d30f66)) (q (w 0x26c26e2c9e90db6 0x30f26e3cc3d0db6 0x1bca59dc38b1676 0x1f4c3e587cd0a96) (w 0x1ef416488888de7 0x2cec3ff877f012e 0x1e1c11d85030de6 0x372619989b88de7))))) (q (q (q (q (w 0x5fc6bb80f10de5 0x151a379c88308a6 0x2e9c666825f0b32 0x5fc0f7825f8556) (w 0x25c5a84d778342 0x1bcc3e387790fc6 0x243c22985ff1aee 0x202c0bf812f0966)) (q (w 0x1ffa379c1310f0e 0x1c0425e85790906 0x85c3378831111e 0x1d5a405c78712a2) (w 0x1bcc6c34b518906 0x1ffc1648d068de7 0x2cec3bf80971762 0x35de1fc88fe9a0f))) (q (q (w 0x1dcc3de8d2d1761 0x1b7a683cd0717c6 0x203c0bc4d2d90ae 0xe3444b4dcb9ada) (w 0x4bc6e5874502f2 0x23526e6c78717a2 0x361a46ac78712a2 0xd2c3124dcd9b9a)) (q (w 0x1ac422183730d86 0x26d4326830f07ba 0xd2e1c6817911e2 0xd2c312c12f1abd) (w 0x1e3c6e6847d16a2 0x1e4c3c38bd10bba 0x9ec6dd81310216 0x4560cb86f3022a)))) (q (q (q (w 0xd2e3bf82c90ffd 0x372a6afc0610295 0x372e04b878d025e 0xb5a6e6c1350efd) (w 0x373e61e88919122 0x373c11d8dcd02f1 0x372c6c18d6d101e 0x1ef26c1c7870f1e)) (q (w 0x203c369823b187a 0x360c5f187731762 0x360e3c3890f0f1e 0x240404b8d65132d) (w 0x1fa43db87c70ef2 0x9ec08a817f1b06 0x4563c381310de6 0x203c3698b7f0979))) (q (q (w 0x140c59d8d688de7 0x1bcc0bc812f1502 0x35a63c3878f17a2 0x6ec00886370d85) (w 0x18f435886d30886 0x203c1ee830f0346 0x5e44da88f10c9a 0x26bc157838d025e)) (q (w 0x4bc54040118216 0x147445e81a302f2 0x74c10b880b0cde 0x17746b48b510022) (w 0x140c22985ff17a2 0x343c3c388830f1e 0x4546dd81310966 0xc1c21340118f26))))))) (q (q (q (q (q (q (w 0x2407f80df0887 0x2a040d146378296 0x146c2878d890c6e 0x17fc2818d070a3a) (w 0x1e3c68784531106 0x5fc3c984b3121e 0x1e1c09881150022 0xabc42a8b168023)) (q (w 0x235425e81d30dbe 0x74c6c2411592a2 0x237c10b837319f2 0x1b7c369879b0ce2) (w 0x286c25e886f0b9e 0x1e7c3a0879d071a 0xe3450d46c397a2 0x1e3c60b86c29017))) (q (q (w 0xb242f046c38f26 0x1e343cf876f0f3a 0x1b0c0bf8793121e 0x463c381310022) (w 0xb3a361c55715fd 0x8641328203037a 0x19c416b82d5042e 0xe3425e86df0d22)) (q (w 0x80c16748d58e82 0x181414f88d49a0f 0x35a63c38bd111ab 0x4bc6c38aed0345) (w 0x12f436f885502f2 0x35a43a28115071a 0xaba08ac78717a2 0x2eec4414d699b46)))) (q (q (q (w 0x36bc0d1855d052e 0x16fc6b48d99197e 0x45423e86150c2e 0x366c0cb81530f1e) (w 0x440988dbf08a6 0x1e340a988d4822b 0x1e1c3c78bd10f0e 0x33e44f48c2a91ab)) (q (w 0x27a62a486b50e1a 0x85c141827f1a0d 0x1a4433882d705aa 0x1e741c689e91777) (w 0x11f430b86050e82 0x54c3c788d50f1a 0x1e1c14f819717a2 0x4560088131022a))) (q (q (w 0x1e4a323c6470d11 0x246465f4115822a 0x7bc12f861291ab 0x3446c7425f8abe) (w 0xab40a581a301fe 0x114c6cd8da911a6 0x11f446a861681ff 0x220c46685031676)) (q (w 0x23562298dc304f6 0x25c0bc84850d01 0x30ae3bf8dcd0fea 0x1214340c6811761) (w 0x1dcc5f187bb1a0f 0x97c11d8c2b11aa 0x1e3c2298d9b01fe 0x3fe3c9817f0f22))))) (q (q (q (q (w 0x17a212fc64705ad 0x1dbc3ce8bb1101e 0x29b22f4c0970716 0x1e5c2ab86130482) (w 0x19243cd88e71352 0x1e742428bb110f6 0x17a43cc823b0ede 0x17a63c68787012e)) (q (w 0x5e45f084711879 0x1a3c40788df111e 0x191e04b82d50d12 0x3fc3c785e90f25) (w 0x1e1c008811502fe 0x86a008cdbb0262 0x5044f040ff834a 0x4c63c58c17022b))) (q (q (w 0x29222f4c0110f26 0x33ec3cb4a6d8282 0x35f4320874118aa 0x1e2c43388bd10c6) (w 0x30ae3c887871306 0x17a600887910bd2 0x4526b4c1150f15 0x1e443c9878b1816)) (q (w 0x17a46c2c17f1b07 0xe5c45345e98022 0xadc141848108fe 0xb5c25d84bf056a) (w 0x203c34486d305aa 0x1d043ce88b71a2a 0x17a43c3878b0f26 0x1e340088d850022)))) (q (q (q (w 0x229e0de88c08bd3 0xb5c10c82c1058a 0xb06337868f05aa 0x912162c25113bd) (w 0x288c3a54d85839a 0xe34449879e9b13 0x1ac44f48a9a9b1f 0x193442a879703a6)) (q (w 0x363c6a98cfb10ca 0x2f446628741071a 0x18e24f4c7870962 0xd4c038800f0c6a) (w 0x2c40578219097a 0x75431e866d0da6 0x26d4326880f03b2 0xe340a08d5310ca))) (q (q (w 0x12c45e88cc50e82 0x443c3810b0f16 0x1e4c2f4819702a6 0x1c634782d4801f) (w 0xf8406283511a5d 0x55c40f84bd0976 0x190c45e888f02aa 0x1dd415c848500e2)) (q (w 0x24c04b808f17ae 0x2ecc3b740718962 0x1c4433880f0d12 0xcbc68d40718f0e) (w 0x2be4e48a0d0976 0x2bc240847f0d39 0x1c43c540af9392 0x3c0bf85e90022)))))) (q (q (q (q (q (w 0x1802007c78d0f26 0x99446040118a1e 0x3160de80718406 0x86410b82d705aa) (w 0x1934407866d0d12 0x2f0a0abc0890bba 0x74c1328289037a 0x24ca0eac2af04be)) (q (w 0x2dec33d81d510b6 0x76609785d901f6 0x223c6a68d190f3d 0x7543378d7d080a) (w 0xabc0e98933042e 0x4fc314812f0bba 0x3ec5bd867b018e 0x42c0ab817b02f2))) (q (q (w 0x97a0abc7910112 0x1d04044815704f6 0x4ec49741578f0e 0x86e0e9821a83ab) (w 0x21ac1a8c8b713a1 0x1e745dd865686a7 0x2244358153053e 0x1e1c0ab874106a6)) (q (w 0xb0445e8bb082a7 0x42c04481578ede 0x1d042ee81530f0e 0x1dbc24288188583) (w 0x54e0a982c106a7 0x181c305834f0aa9 0xd3e65f81a28583 0xf861a789190345)))) (q (q (q (w 0x1556524885d1785 0xe7403d8561048d 0x2b342da82e71b6e 0x306a2f4c4db179e) (w 0x4ec6d34635841e 0x10ac21789e11086 0x190e13d82d68c73 0x1e7c3cd86911a9a)) (q (w 0x12ec4e886bb0dbe 0x18e604780930c72 0x1554573890d09cd 0x15242d383c70c32) (w 0x34e430b86150f36 0x18e423e84830f3e 0xe5442344e79216 0x11fc34f8639885e))) (q (q (w 0x5cc31489e10902 0x216e07d80f9011e 0xb5c16a81a700e1 0x19b43448219042e) (w 0x7640bc864d101e 0x177408584e710b6 0x69e54085fe80e3 0x1aec4f08429025e)) (q (w 0x1e7a273c6d70f36 0x139c23e848315c6 0x90411d81a3051e 0x2b8a273c0710f32) (w 0xc243cf837d163e 0x10a4230803713a2 0xa3c07381270246 0xc261d3823b0346))))) (q (q (q (q (w 0x21c32785dd03b1 0x3c43cc82410612 0x42c271807109ce 0x9940de828880e3) (w 0x2dec16b867b03b3 0x29242aa88f70d22 0x24c2ee810b0cae 0x1382144c90b0f0e)) (q (w 0x24ac2db89af0a76 0x288411d81a3051e 0x1e641d38241165e 0x1e1c038879510b6) (w 0x864062821680e3 0x23dc348867105ae 0x42c14480710cae 0x1042038c5dd0f0e))) (q (q (w 0xe4435c82f5134a 0x12ec26086d3072a 0x93425e40c58906 0x10bc21588c90722) (w 0x18a435280c50852 0x1e5c09d854b0c36 0x21c24185e913c2 0x15c43c3808f0126)) (q (w 0x2bfc62a8634818b 0x15c4062879f0b66 0x1c42ec86411afa 0xa2612b8dae818b) (w 0x2cbc11d81a309b6 0x34e43cf42f58482 0x1e62184c47d0906 0x19040b982f5018a)))) (q (q (q (w 0x1c46be830913c2 0x24140ec8888818b 0xd2434e867b05ae 0x10bc21583ff08ea) (w 0x1a2436984bb097a 0x5ec324880f11ce 0x8640ec82d485eb 0x19ec348867105ae)) (q (w 0x3ec4cf8b7b0dbe 0xc244f080c505ea 0x1e1c08580711afa 0x36b2038c7910bba) (w 0x2782062c8cd08b2 0x1c43b78135090a 0x1c63c8800f02a6 0x104a0a9c55714e5))) (q (q (w 0x1a7c4d2862901f2 0x18542d385eb062a 0x22b423e848108fe 0x1cd44c788471056) (w 0x23c4e8879f03b3 0xb5a17ac7870126 0x3ec313897b1516 0x5e40bd813f0276)) (q (w 0x1b7c348885516f2 0x762184c4830976 0x215407d8179027e 0xc243cf86571216) (w 0x21ac45b879d05ea 0xd2423c407180e2 0x12044e5884311ce 0x1e3c038879085eb)))))))) (q (q (q (q (q (q (q (w 0xc260f682ae80e3 0x52a1a4c43113a1 0x59a1d3c0070012 0x21ca273c2af0412) (w 0x12ca2aac2ad155e 0x1c603885e986d6 0x18d6003800902a1 0xe746aa847d13c1)) (q (w 0x19ee03c8791159e 0x316c1ce820f06d1 0x3a407188fd05ce 0x19ec09581270082) (w 0x18d4417812f00f2 0x12ec23e8ba08cf7 0x38c36981270852 0x2740bc8151101e))) (q (q (w 0x4bc03c867b010e 0x91a33dc635105e 0x2b3c0a8839d013a 0x48c09580e302be) (w 0x19ec0d18241007e 0x1e4204ec635105e 0x57e03881318262 0x2b3c0208c730bfd)) (q (w 0x5043c5467b9902 0x91e05082468d4b 0x35bc6be8d911ae9 0x1e440d0809d04f6) (w 0x27235cc12f1856 0x128c30a409d95b2 0x19ee14785c10cf6 0x30ac33d86b90139)))) (q (q (q (w 0x1ae60128108813b 0x2b3c020812b0186 0xe846b984a314e2 0x9744428d7d14e2) (w 0x5b407480e307aa 0x1aee0d0807902ce 0x17fc2df8af505cd 0x91a36bcacf0c02)) (q (w 0x5a2123c6d700f6 0x11845678a7100f6 0x38c0d1803f025a 0x16fc2ff4247848e) (w 0xe841ce82e7159e 0xe746d88246873b 0x1aec33d8ad90cf6 0x1e3c3c88c2b013a))) (q (q (w 0x276038800f02be 0x2720afc51d0c01 0x2e8462d409d8bd2 0x36142c2424786d2) (w 0x5a60748168873b 0x360a1d0c4a30acd 0x1e7a04ec071013a 0x17a6435878b1566)) (q (w 0x3ec0bc808f03b1 0x5044318a49117a 0x1e1c3c588b70f3a 0x23e2f4886b0f22) (w 0x1ec446583490f5d 0xd26241811483b3 0x23a2f4c7890ff1 0xce2038c071013a))))) (q (q (q (q (w 0x3314038405980b2 0x22f4338885e811f 0x361a04ec8630cae 0x39c0bc81a3025e) (w 0x3c43378127117a 0x6f40dd8d010432 0xb1c12f827b1182 0xce604b810b0586)) (q (w 0xf7c1c2899506ed 0x12f427681a90276 0x1e540bc82190c16 0x20c446f88bb111e) (w 0x1a2c34789d5101e 0xb544bd87990d12 0x55c24183390c8e 0x1e1c04b810b013a))) (q (q (w 0x2cd446a81a282af 0x1e6c2ea87950cea 0x97c13d8883119a 0x25c229879f1b36) (w 0xce604b809c8353 0x4fc09d801901f9 0x203c41881790432 0x191e16a88890d12)) (q (w 0x114c0ab81a90671 0x2c040d141578f0e 0x55c04741a99302 0x6a2007c00f00e2) (w 0x1e72047c79b0b66 0x215442f400f801e 0x14cc3cb41578ce2 0x54c102820309b2)))) (q (q (q (w 0x23243cf82cf0cb6 0x120c3a087990ede 0xe2c1c0848508fe 0x178c25f84bb071a) (w 0x27443685d10b9e 0x97c141827f053e 0x55c36f89c90df6 0x1c46628787012e)) (q (w 0x25c323400f801e 0x3314007810b013b 0x3e3c3807107fa 0x218c45e8d530f15) (w 0x6a64d1878a82a7 0x8166e188a70431 0x17543ca8b35142d 0x8146cd8799011e))) (q (q (w 0xad4326866d13d2 0x6a43c58d53056e 0x25c085845302a6 0x1e1c038800f198a) (w 0xff4085809d0f3a 0x23e3c38071198a 0x1a2436980af1525 0xad4324880f11ce)) (q (w 0x33143c58d53056e 0x2bc04e878e815f 0x1e1c08584b107fa 0x1e4c038800f011e) (w 0x1c61968a8e801f 0x1512047c303084d 0xe840f7855f0682 0x14ec155409d8962)))))) (q (q (q (q (q (w 0x54e20e8b30815f 0x19da0d4ccef0fc5 0x81630986150a76 0x97e5f682710c25) (w 0xa0e40087db0fb9 0xad62a5838b13e5 0x11da09ec3850279 0x19aa15bc479078a)) (q (w 0x69410a84d31a9e 0x57e14b815e842b 0xa3c167c5b70bfd 0x1f2c2a587cc8673) (w 0x178e3208790878b 0x241c3ea85d70fdd 0x19ae0ed8ca08c8f 0x21e233dc4830ff5))) (q (q (w 0x1aee2cf85a101c2 0x1b5e15585990c25 0x14dc29881d30a92 0x17f229bc4d309c2) (w 0x20fc5e547898b6e 0x1f6e1708b608fab 0x280a007c00f0f19 0x12143b947dd83b6)) (q (w 0x20062b18a208fdf 0x2832417c4851351 0x11ea37bc1db0dee 0x181a42dc13f066e) (w 0x254467c485d914a 0x129c30b486597a2 0x68c170820f1342 0x2c1c6cd81cd0a4a)))) (q (q (q (w 0x1e444418ceb08a6 0x734494486d9b72 0x23062ea8794914f 0x21ec3b848d58f36) (w 0x62c5e88d0b0f3a 0x68c43dcc8505b6 0x8fc11e8864920f 0x219466e890690cb)) (q (w 0x195c338879b10f6 0x219646a86190d62 0xb6c0c58bd110bd 0x195c42a867110ca) (w 0x3c3c9886d11aa 0x25c685485f8f0e 0x1e2c335878e90cb 0x1e544e586f509aa))) (q (q (w 0x19ae46a879b0f2e 0xa2c33583e117d9 0x3c42f82950522 0x28c43b743e18f0e) (w 0x239c3c787970f3e 0x217e0df88d51396 0x164412888d11b5d 0x13543ce879f0b52)) (q (w 0x235439a871110be 0x3c1f0866b0f2e 0x28c43bd485f8f0e 0x1e5c42f87c90fe6) (w 0x268446a89cb11ce 0xf863cd800f07c2 0xa2c34d82071235 0x3c1f0866b0f93))))) (q (q (q (q (w 0x33740d143e18f0e 0x32144d082950522 0x19ac417876e8cd7 0x1e5c4e588e70f1e) (w 0xe2c44a466b801e 0x76c1998799012e 0x1e743c5878f19d6 0x1e1c3cb866b0b9e)) (q (w 0x4cc0bc466b801e 0xccc2418a0c90bf 0x1e5c3c5878f0f3e 0x21b633589cb11ce) (w 0x169c28182b50ce9 0x22fc4418483056b 0x1e3c3cb879f052a 0x35f42e787910f3a))) (q (q (w 0xf84271800f10da 0x32f466f466b8cd6 0xb6c14a828b0d36 0xdcc4178c8c90db) (w 0x239c358863f0666 0x18fe5e889cb0c32 0xccc09a8a3d0f31 0x1e5c3b7874119d6)) (q (w 0x1e3c31f85cf0f3a 0x3c43681810316 0x1f2416d486d8f0e 0x18fa43dc00f0f93) (w 0x19ac43d81810316 0x1f2231fc00f0f0e 0x18fc3c747c98302 0x22fc15a88828c7f)))) (q (q (q (w 0x1e3c3cf8791052a 0x18fc6be85cf0f3a 0x21b43cb84e3180a 0x3c1f0866b0f92) (w 0xf8604b8d06856b 0xad63c982b50f35 0x18fe19981351479 0x1184629819f0a49)) (q (w 0x33ac46685b319da 0xa4450a466b852a 0xa441458a148f93 0x210243dc2db10db) (w 0x241e3ce88d58862 0x1f2664287c91341 0x24663d58d150e9d 0xccc1b98d071919))) (q (q (w 0x34543a3493397a2 0x246449989a38f46 0x1ac43e4887b0316 0x272632b861910aa) (w 0x1f2c3be809710bd 0x21bc483485f8f56 0x19ac43789c8920f 0x334c3fc49c989ba)) (q (w 0x1e1a4eac7eb0fea 0x334c3d749e990ca 0x1e3a501c7a90f5a 0x9ec2d38a0313d2) (w 0x1c6464289a118a6 0x21bc32b8671107a 0x1dfa4f4c4dd0cd6 0xccc04b882f17c2))))))) (q (q (q (q (q (q (w 0x1ac44e588e70f1e 0x21544f4885f0c32 0x1374335886f0cae 0x3c3c382b51392) (w 0x24cc43387a28cd7 0x186442a86b110be 0x1c9a499cbd10cae 0x23a4e4c6130b76)) (q (w 0x168c12c800d0202 0xcfc223806d079e 0x184c1b18085094e 0x68c0fd85bb0c2a) (w 0x62c0c0823f0472 0x24cc435814d10f6 0x21ec0c0818b0152 0xad43c3800f19d6))) (q (q (w 0x18bc33740858cd6 0x11f45e889510432 0x6940d188ab046e 0xa54148828b192a) (w 0x19ac3c3800f05b6 0x225c5d8408f810a 0x9663b781fb890a 0x62c4a8862f97a2)) (q (w 0x2544421487b8302 0x22ac11b847d13d3 0xb6c148828b0346 0x3c3c3808510f6) (w 0x59c09781749407 0xbf421380f1021e 0x11f41d08a71088e 0x254430985970c5e)))) (q (q (q (w 0x8dc106820f17a2 0x21ac16d869b1156 0x21ec0478c6b1406 0xad43c3800f010a) (w 0x70c27e40858cd6 0x1e3a087c1cd011f 0x1c6447389d5188a 0x5d6437883d1396)) (q (w 0x6d4194802b0249 0x2ad464a85f90a52 0x23f42d3859902ea 0x11f41558613025e) (w 0x22ac103820f055e 0xa44145869b0472 0x5d616d827b052a 0x17e611c82890e4d))) (q (q (w 0x4a43c780f117a9 0x35dc0e588470852 0x6046d78c1b0492 0x281443789510f0e) (w 0x2140ba818b0bf2 0x210a335c00f056a 0x19ac107861708fa 0x17e44a88a0510de)) (q (w 0x3c15a81750316 0x1664087466b810a 0x43e6d78c1b0492 0x16641d381b51929) (w 0x23446c3820f0c26 0x19ac062810f033a 0x5d40c585f90302 0x43e00782b5010a))))) (q (q (q (q (w 0x11f430b8b171ac5 0x2f4432b884310aa 0x109a335c86f12a2 0xdd455a82e90b2e) (w 0x1b4c17088df0a52 0x11f42dc84bd094e 0x239247ec6170c26 0x167430a842708fa)) (q (w 0xe9c0da8c950b32 0xd3e47e834f1ac6 0x12cc1a781fb0ee9 0x484088869b0cd6) (w 0x43c14a82910516 0x62c5e885f912a2 0xad43c381750302 0x1e0a042c00f010a))) (q (q (w 0x1ebc3fc8803175e 0x108c20c8126821f 0x48616d800e8223 0x227442f89a90f1d) (w 0x5d636f86d310aa 0xd3e007886d0241 0x3232335c5e3108d 0x10a43358c8b139e)) (q (w 0x22fc49585ff0bc6 0x19ac2db87208cd7 0x8e414a818b0302 0x3c1a78085056a) (w 0x177c341878a8cd7 0x22ec369810f0976 0x2ec4324880f0cfe 0x24cc6458c8d0922)))) (q (q (q (w 0x62c5e8866b0c5e 0x1e1c007834f0302 0x2dc1b4410f810a 0x31ac00740b7817e) (w 0x1e8c43887ca869f 0x18be26e8a9c8bbf 0x19ae3d681db0fe9 0x140c27584ff0fd5)) (q (w 0x19ac2bb85790a5e 0x6941b9837505d2 0x1ac410c85df042e 0x195c30c87010ce2) (w 0x37243fa44eb907a 0x1c342bc87ff0f9a 0x5b409788570d9e 0x14a417082e3094a))) (q (q (w 0x168a297c9510a06 0x38c21085cd04ba 0x6940b384ff01d2 0x19c442b8219025e) (w 0x38c43c45df90de 0xc0c02481250b46 0xbf42128421083a 0x91c2e682e70656)) (q (w 0x5c40b6811901d2 0x12fc25e842908fa 0x21bc29785df0dbe 0x25441dd8bd109d6) (w 0x68c11b820d041e 0x91e64282db0522 0x25420bac1750edd 0x243c0ba84bd1642)))))) (q (q (q (q (q (w 0x3c1a784b3048e 0x21408782b50f0e 0x1e1c007810f10f6 0xad42fc800e821f) (w 0x2f440fd4175821e 0x1dbc0d1823d12a2 0x5d42d8888d1342 0x109a123c00f0f0e)) (q (w 0x1b7c25c859d0852 0x215c297848309f6 0x193c437879f0606 0x52425988730202) (w 0x9640978bd112a2 0x25445e882af0556 0x67411b8207041a 0x1e1c0078c6b048e))) (q (q (w 0x2140ba810f056a 0x1e1c007817510f6 0x68412440858f26 0x25c3d1410f833e) (w 0x1dbc5bf81fa82eb 0x15142a48dc0848f 0xdcc10b832d03a6 0x18643598671121a)) (q (w 0x323215ac8630cae 0x223c5e884bd1762 0x74c10b866f117a 0x171425383570a8a) (w 0x185c30981a308fa 0x2f442ab823f0472 0x1bcc433434f8f0e 0x1dc41c681fa89d7)))) (q (q (q (w 0x1e3c48784eb0e86 0x62c1a7878717a2 0x3c04281210302 0x219c5d88770869f) (w 0x2f440c0825889d7 0x4840c589510f0e 0x2182090c34f001e 0x1b4c25e847d187e)) (q (w 0x966326880f121a 0x1e4a1a7cc710f15 0x3c43681218242 0x136c43789e88a5f) (w 0x22ac309847d0b8e 0x92410782070a86 0xa54148828b16b6 0x14bc00780850242))) (q (q (w 0x28340a0871e8bbf 0x19ae3cf84830f16 0x19aa2efc5df0f25 0x177c3c9878717a2) (w 0x2d6c12486c1065a 0x484148852f0516 0x2852090c085001e 0x18dc156452f8b62)) (q (w 0x9c41de850f0a36 0x68c45f888308a6 0x1e422efc9a10966 0x8e42ef463780de) (w 0x1b7c25d45df847e 0x124094842915e6 0x129c0a582e1194e 0x9c40e982ad074e))))) (q (q (q (q (w 0x26bc1de85c504ee 0x184c0d1847d0f26 0x8e45e885570c2e 0x4844d08243047e) (w 0x19ae00780850f0e 0xc2d486b70799 0xf6c35382c11192 0x1b4c4dc84770976)) (q (w 0x192440788e71176 0x2ec409a8393072e 0x1f4c3ba874703f6 0xe5e882470fa2) (w 0x1e4a123c877042d 0xb6c037890f0006 0x14ac4d085df0cd6 0x21409082430ae2))) (q (q (w 0x8e434d800f0f0e 0x33343604003801e 0xb6c0c5824903de 0x48400780851342) (w 0x21bc15a42c18006 0x2f444a8878f056b 0x1f9437882b4879b 0x23745e883cd0f8e)) (q (w 0x7bc10782371236 0xb0414a828b0d36 0x2143c381210006 0x15243344085801e) (w 0x37341578dbd03a6 0x96612c8179025e 0x243c25e81570dbd 0x55e5e8895104b2)))) (q (q (q (w 0x243427f881517a5 0x2ec4478864d05d2 0x1de43a589010de2 0x220c0ab87c70fca) (w 0x70c5e889a10966 0x214148823d039a 0x3c3c381210006 0x1dec26a8c468007)) (q (w 0x24646048753090a 0x15fc2dd84e1156a 0x68c30b86150a92 0x1e74218898f08fa) (w 0x218c30c88bd128e 0x12c443587910f0e 0x33ac12182390f92 0x2163c98003001e))) (q (q (w 0x35a2090cc851429 0x1e440908157921e 0x3c04287930962 0x4543d740858006) (w 0x184c23e85a711aa 0x21ac0d1820f1156 0x32144d0827b052a 0x335442142598f22)) (q (w 0x21a40628d7c856b 0x83c30b847d056a 0x1e6416d818b0492 0x11f415a42c1801e) (w 0x21ac0d182371156 0x1e6416082950516 0xad600780030962 0x12c43c8800f04b2)))))))))) (q (q (q (q (w 0x9663c980850006 0x2240ec88710cf5 0x68c11b87411b1a 0x218c32b888f0ce2) (w 0x32144d0829510d6 0x1e4c258879102ae 0x3c3c3808504b2 0x18c69140858006)) (q (w 0x16ec25384df0676 0x8e464b81a3190a 0x184c1fa839b1102 0x3a031c5570c2e) (w 0x35a43c841218242 0x18c090890f0962 0x1e4c0078003010a 0x171c46e890680c7))) (q (q (w 0x81c10786130b4e 0x1b3450641218346 0x22ac431832d08fa 0x4843d381a30d82) (w 0xa54258886b0f22 0x32144d0812184f6 0x55e042800f0006 0x185c309833b109d)) (q (w 0x62c124820f0d82 0x11f440c41d985b6 0x764145812084b3 0xc042806302ae) (w 0x12c40984063801e 0x18e00180630f26 0x11f4675886b131d 0x9c43ce86150862)))) (w 0x33ac11c87271b5e 0x10b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123159128162457),(2,220453289410566),(7,123158188638361),(8,1121528813870317752),(10,91277662750908561538498600),(26,139104396075228),(33,954875282531164297),(40,563003283695091741),(44,12175328513094859710491),(49,1008908582790693017),(55,9298167922281287983191),(56,1094504467595583563),(66,5132046387552864693768054459080791),(71,127558852821161),(76,23575750664013640577925126),(78,76473229028716674622398602),(80,113809252556943),(84,113261375783055),(85,14362542231),(87,1067482319538315442),(91,8707854107422428897417),(98,76473745663671869759520921),(103,534854176828936409132123234440),(126,3172948079714691530758),(127,1360178899841269774),(130,134156727574675),(131,76473487400253687496032457),(135,131953543463056),(136,7933050312382290796692),(138,53332488675387),(156,213858971246598),(158,12987052816778924777545),(166,12483526811),(167,1414228693312036890),(169,9150666051479267909847),(172,76473708765688922161709228),(175,1121528812863299737),(180,66498779112442267255906444),(186,927843781712404495),(205,222104838832168),(211,9187451429043555442842),(212,1053965471932219467),(223,136902150955161),(234,3099395317539115450374),(235,32340684347767820887670790),(238,3416435),(253,53331682893838),(258,9335151513212546629803),(266,8375573969430745833514),(269,1360181098864492558),(291,25841342038030),(293,131954281660560),(294,874060931337305936670510252112),(300,614085967485871782151610040417),(303,1139547061408858291),(307,1058458625931436205),(308,7707625170669437038695704552898632),(309,932341341542989959),(321,136355683942519),(323,2361439975203838165016),(324,8966171564952132108460),(334,1116998822540869784),(336,109411771653769707727052827),(346,5132043908648995721838000436158551),(347,104576326562176978068389894),(354,806209208512372762),(359,1121529912375050421),(366,64878770192464),(367,36271058496239748084465688),(378,64877696229402),(379,30830781564451929039388678),(381,7674777890850203615367),(388,102815948292235),(395,139104060317896),(412,1121529912375025817),(420,68725987008571),(421,9298239962829606625341),(423,12483526683),(424,9150593984532602339425),(425,74961665921318018949972065),(461,132505379938511),(462,72846488431838485972091024),(464,139101979648157),(467,10470252679),(475,8265100726655300206736),(477,1080987069898670224),(478,134702725243019),(482,8855491110951476633678),(496,481938491744575517),(498,9334561461386609172536),(504,133605831155925),(539,136349643120727),(542,136902151151776),(545,569517707998579937309006938246),(547,119311441690777),(555,123709622419609),(563,1117015867454570648),(564,62476231120299055858678230929751244872),(596,138553499295900),(597,1585329197751664657),(608,37783101309056312685559888),(627,6899861494274374975636),(629,157242646298638),(632,108203214805083494590242854),(644,1657391190909780009),(645,7627077364375673550625158113984584),(646,36271648864101102483046444),(659,9150670557827942711496),(663,1085473624343969945),(667,109417121781592357268709450),(678,279807396055062014498382626822),(682,8966176068550148702342),(691,139102986543277),(709,114860719424487788795879453),(713,1695830),(726,37783396502000237560561704),(727,85771570864144),(728,106115020095641),(749,14905509708941195264086),(752,4612231007314788229180),(753,15436791927),(754,7708187196958688130282974519984208),(755,126042102344546816499351611),(756,9150639005139001606187),(759,1657391190909968464),(760,1139544311555875029),(764,8966203115988852367534),(780,3473526),(781,213856219643910),(782,1860046026913169450),(783,216055242899462),(784,9298276039463032750258),(785,213308745809960),(786,8117409660680814100507),(787,222652312666118),(788,224851335921670),(789,1040455772629491847),(790,508963937866752056),(791,8966171588593578360978),(792,3547451),(793,37783101309053563235328060),(794,12483518599),(795,9298167937126439854233),(796,531486884946960457),(797,4612208486566060294173),(798,3481873),(799,508965587066789905),(800,15436013655),(801,21476352065),(802,3547421),(803,133056343752823),(807,7919058958),(808,2351222),(809,218256548134952),(810,216057524879400),(811,3539062),(812,220455571390504),(813,3187043),(814,102816082608267),(815,1914089222441812010),(819,3350827),(822,3481903),(824,3547439),(826,136904834941030),(827,1099011914909589718),(828,193522435891288),(829,1135035756072149085),(830,3383611),(831,3416379),(832,481935742965358606),(834,8117337594290481823883),(835,15906717905),(838,3948017606372217798673),(840,3547457),(841,3187015),(842,4206317070399232901192),(843,218258695880776),(844,3285347),(845,106115288629401),(846,222656742391880),(847,224306009833544),(848,3285353),(850,1523739),(853,32039412254177976394006534),(854,3023183),(855,1562793056464879630),(856,3481935),(857,3514703),(860,117657878806671),(861,1099011914909302969),(862,3514711),(864,15772237997),(865,1139547611231822059),(866,2842945),(867,2842911),(870,3514715),(872,36574175471427284195803161),(875,9335147005764091469994),(877,3023201),(878,12322780866295170818071),(880,4353823459648314359878),(881,12322906983028797079631),(884,3449191),(886,9298244509318241714380),(888,8265069165717538734161),(890,3416427),(891,3948044635119827771439),(894,37783101318056363772248104),(895,623996742093032377856596476104),(897,111830250545372059864285234),(898,1697919189174255696),(899,16980344949),(900,7464753749122787689680940827271182),(901,1657391190910009385),(903,455616342022563348727372857480),(904,3449203),(905,133603213394067),(906,1441187618846343197),(907,64875548606520),(909,563014832191529040),(910,7084252354570109820987),(911,23286988814),(912,132504104632492),(914,1121523314097201318),(915,16174817460),(919,4353940561485835731023),(920,3383659),(921,563014832392863836),(922,3440758),(923,76473708761179823231574216),(924,517970587902730319),(925,133605831188693),(945,9150621011629736509529),(964,1121529913448792245),(978,963872585039691799),(996,132504104444057),(1002,73450914529229594131062918),(1005,74962367014719950362878150),(1006,1414189110826254383),(1015,864776896872423488),(1024,9335174030110903369933),(1026,12322934001327489499206),(1027,14832836817),(1028,136354878636151),(1029,563014831117557777),(1030,13208413754460270772294),(1031,3383583),(1032,2629919),(1033,126451958292585),(1035,69518842983037269615321177),(1036,614085967227437211238171156572),(1037,19260776508),(1038,9150666047626010296409),(1039,19193618454),(1040,1288165845353037846),(1041,83571004678233),(1042,35737886179342),(1043,136347026006119),(1044,12550815771),(1045,3449209),(1046,1094503917638443206),(1047,1558304301452484637),(1048,3383599),(1049,436897547735482390),(1050,36574359997414816984203320),(1051,544999334170386520),(1052,9150593984532132405340),(1053,194069104287766),(1054,3383414),(1055,8966176068551625236614),(1056,545000433883217976),(1057,64877696352336),(1058,2891894),(1059,64877696319568),(1060,176474770718734),(1061,9150666051479267770566),(1062,119311240405195),(1064,3022966),(1065,71334740879533037279838348),(1066,3547423),(1067,29058351118),(1068,1058448728514674830),(1069,190222692925451),(1070,1562817797959811164),(1072,1080949679992873053),(1073,3506294),(1074,1360215735628423215),(1075,19193618446),(1076,16643973207),(1077,16644751479),(1079,16644882551),(1080,1360145915297783822),(1081,1094477525801844870),(1082,9298276040561604960416),(1084,102266997989522),(1086,562985691508981786),(1087,725165861937872960),(1088,1139543212648366288),(1089,1121523864993988761),(1090,1139547611231568050),(1091,1139543212648317130),(1092,35738154614798),(1093,4612208489316651565116),(1094,869296444989079705),(1095,3514721),(1096,23689961528),(1097,563003285104500795),(1098,2951834876849175216142),(1099,157786428899408),(1100,3121473),(1101,102814874558598),(1102,3383643),(1103,2892123),(1104,3394534208924291514394),(1105,2580767),(1106,3121499),(1107,15637840043),(1108,139103322218696),(1109,16980345005),(1110,3449175),(1111,2810143),(1112,1135043459901522039),(1113,106115288653977),(1114,123709622001783),(1115,136354475982937),(1116,2892119),(1117,3416445),(1118,3514655),(1119,1121530462063755417),(1120,15436013683),(1121,106114953109676),(1122,1843278),(1123,106114953109672),(1124,213310893555784),(1125,1117010367815278650),(1126,1139547611231617208),(1127,12953485487),(1128,12550815917),(1129,12550815883),(1131,194068164861981),(1132,1062978718233223343),(1133,1139547611231699122),(1134,1094504467595583658),(1135,3383631),(1136,2892111),(1137,3579064711052628901902),(1139,3416411),(1140,1094503917571162290),(1141,9298280537558256320614),(1142,1139547611231748312),(1143,2744607),(1144,360331405596770321),(1145,1089997560506671187),(1146,1134992872366907451),(1147,7919378492),(1148,68727396114461),(1149,9298212941231439749181),(1151,116560246309013),(1153,20334166030),(1154,25841073569806),(1156,1035930179346415643),(1157,7919026190),(1158,3481969),(1159,138553498763357),(1160,1135039063399211180),(1161,1080987070167130256),(1162,309519165923766777377276010522),(1163,136351858401432),(1165,133053457793194),(1166,4169450606595873783822),(1167,2974017),(1168,136352328261805),(1169,126456253759655),(1170,4612208486566060326968),(1171,102816753819802),(1172,12080996520),(1173,1121530463808970936),(1174,2398346977999235465242),(1175,3099395317538511470598),(1176,18438037404183536125165574),(1178,128655344099466),(1179,8633913992245169733770),(1180,102266997989527),(1181,9298280542513307295960),(1182,129207784136843),(1183,129207784038539),(1184,1139544862318485724),(1185,166035852746794),(1186,1117027414004408500),(1187,3481963),(1188,13355929156954645553199),(1189,133605831123122),(1190,16980344941),(1191,1085497268072218825),(1192,1080977169931051089),(1193,34457559077345613054541842),(1194,14020088508102268911676),(1195,1085494518957596873),(1196,1657393389933256784),(1197,121510599164104),(1198,1080969475833266320),(1199,136904298930380),(1200,8707727987383154073664),(1201,9298280542513307254996),(1202,136903694032953),(1203,864792845294567576),(1204,9187577558973267247304),(1205,136903694680233),(1206,1914089222441615402),(1207,138554573168849),(1208,12416614572),(1209,132506252378321),(1210,123709286916241),(1211,1139543212648243404),(1212,977398780709625990),(1213,436899747295928380),(1214,1139543212782157992),(1215,1121530462063894697),(1216,136905573990569),(1217,11678121999),(1218,10588962571449663111190),(1219,53332219764758),(1220,157236001456153),(1221,50582501416982),(1222,563016481593032760),(1223,64877696352344),(1224,64877360726042),(1225,531483586076491855),(1226,3099408829990284967942),(1227,1441220604597829661),(1228,9298244509318241820880),(1229,34155733486843123370377230),(1230,13356005721448725102666),(1231,12987043809579670102039),(1232,106115221397657),(1233,10552465453949347545135),(1234,3210107309380807507974),(1235,175929981149209),(1236,1558304301116940317),(1237,3948044635120364806186),(1238,8523206506205483950226),(1239,134702725243050),(1240,13577312604388730871887),(1241,436897547735482382),(1242,436897547668373521),(1243,157234122432534),(1244,1558314197057093658),(1245,96218677321870),(1246,436899747296067610),(1247,1040455772025503878),(1248,133604756594739),(1249,3579064711052628934726),(1250,133604757151925),(1251,623993417178057513059625566343),(1252,1139544312562680001),(1253,3407990),(1254,8670987639222433071242),(1255,563014831117631517),(1256,68727396376664),(1257,1855551773738893372),(1259,9187577559523492823249),(1260,1589839395724034140),(1261,1067482319471329453),(1262,6862999541770848927915),(1263,531457745338384410),(1264,53332488675354),(1265,1062978719843991756),(1266,360331405865205774),(1267,123708011643033),(1269,69520909405732027682111622),(1270,190771777732688),(1271,1121523315976634537),(1272,101716839465128),(1273,37783212016548400826384464),(1274,73450914556265487358607560),(1275,8560329705974331457736),(1276,1117024664487215270),(1277,1121530463808970968),(1278,1139547611231781084),(1279,226505905635408),(1280,129758143275051),(1282,9335174031211019157688),(1283,62870046267194771252543623),(1284,1080992019110232231),(1285,114857140314817161924935740),(1286,190221686227003),(1287,9298276039463033012434),(1288,1121528814004240556),(1289,3579082725451138416657),(1292,16174710929),(1293,68727396376656),(1294,224855966539786),(1295,13873000948671133417560),(1296,1121528814205984976),(1297,157235464585233),(1298,1842129483595890698),(1299,4612172466016318087197),(1300,9150666051479267770439),(1301,9187573055923462799573),(1302,1040445326731919498),(1303,2842742),(1304,1558314197728223261),(1305,1630433372470599754),(1306,13356465095208189386826),(1307,1099011914909532372),(1308,126039482614154373628395546),(1309,134702725242923),(1310,508950193568432145),(1311,157236001480729),(1312,76171514199766513923891408),(1313,139104395952333),(1314,9187573055923462873301),(1315,1085495618804547756),(1316,7919058966),(1317,4612122918174683832379),(1318,136902151184556),(1319,50583038017558),(1320,76171292834334579537576138),(1321,26297235985448174767718406),(1322,9335137998015013961932),(1323,111225787599529900205940815),(1324,30830486416546749686562822),(1325,64877696319517),(1326,1139547609688015048),(1327,75264524642109967228846280),(1328,190223900885021),(1329,12550619187),(1330,12549775387),(1331,66498742309027761852973196),(1332,1062978719844114638),(1333,282279648581410686116397965330),(1334,7919329302),(1335,827042477460455760500823244872),(1336,139103053611165),(1338,28723585139),(1339,4169446099150707482694),(1340,74962256293718162583216328),(1341,14020088509751939129436),(1342,1085494518957662409),(1343,1842015679511912458),(1345,190229672329242),(1346,1121523315976626377),(1347,8966203116541158547657),(1348,132506990485703),(1350,76171477315286115515269330),(1351,1094504467595583690),(1352,1139544311555645621),(1354,1121530462734844057),(1355,11678310534),(1356,134702188298408),(1358,1094498968359354514),(1359,127008761258150),(1360,25390357139784014084825094),(1361,8966180598543021744334),(1362,968390481809039495),(1363,436899746758737942),(1364,1117015867454570701),(1365,1099011914909311157),(1366,102816082534539),(1367,129205166907531),(1368,118207768879242),(1369,68727396114491),(1370,1044962122310992040),(1371,9298244509318174679241),(1372,76171182131347189529133243),(1373,129205167038618),(1374,9298244509318174605513),(1375,64875548598301),(1376,9335043359743427674168),(1377,1292591922296774670),(1378,136905573728345),(1379,1711436585662947388),(1380,1085496717980852429),(1381,136903762043084),(1382,1121523315976560841),(1383,136903761952921),(1384,102816485367922),(1385,623997044361407791259610415304),(1386,9298280542513911234761),(1387,139103993299117),(1388,1121498024121827481),(1389,1139541013624946888),(1390,1121523865061171353),(1391,1441220604597854264),(1392,175930249584699),(1393,139104932823221),(1394,9298280542512233455817),(1395,531488535422451794),(1396,127006881423459),(1397,136904768684201),(1398,136905372663977),(1399,1139547611365474472),(1400,864786797443743888),(1403,9335137998015416770772),(1404,15237573616967099367498),(1405,1044962122311344343),(1406,1121529911972421813),(1407,139104933011692),(1409,76473745663681218024734920),(1410,1058462474557808840),(1412,139104597401773),(1413,508966138031046673),(1414,6937391257021560563716393039151176),(1415,139103993299149),(1416,1139539913106686152),(1417,14020088512500852293692),(1418,1008927826257715356),(1420,13208765037980051890274),(1421,106115221397649),(1422,1121531013698519208),(1423,121510599155912),(1425,1121529913046376658),(1426,1121529913046393045),(1427,1094477525197996179),(1428,1099011913835520147),(1429,1801471740275482642),(1430,202866405605456),(1431,9187564043226314031272),(1432,9150666051479267909830),(1433,134702590951592),(1434,1121523315305160857),(1435,8966086009753687195827),(1436,8634121186418619629703),(1437,508963939007823951),(1438,508963939007791121),(1439,1540294300385599510),(1440,1540294300385599558),(1441,1094477524124123270),(1442,136902151078048),(1443,1139547609419415733),(1444,1139544861915709645),(1445,139104530170037),(1446,2974031),(1447,4612167947020172214286),(1448,1134986277444886544),(1449,1121523315305357481),(1450,16980541613),(1451,76171514204268461733347497),(1452,106114953052305),(1453,12953485457),(1454,136355549880520),(1455,1558296054108479517),(1456,74962367014719950362837190),(1457,134155586912370),(1458,563003285641371707),(1459,134154512908402),(1460,128651249983597),(1461,102816082649194),(1462,136349642924089),(1463,1058448728716075162),(1464,1094503917571096746),(1465,136345952133145),(1466,1094477525802123432),(1467,4464548965583463874585),(1469,27179311110),(1470,123709890822301),(1472,436897547869724698),(1473,129205167055002),(1474,1094503917571219669),(1475,132503232176296),(1476,119311374639250),(1477,71032915207958055708082318),(1478,1035924132972314758),(1479,124259378307186),(1480,32039412254177976394047494),(1481,99517816004722),(1482,1044962122311000233),(1483,114912791191690),(1484,16376365180),(1485,133603213615274),(1486,1058470171071824010),(1487,4169401058206027431950),(1488,990879889489027212),(1489,15637995687),(1490,1121529913046163637),(1491,12550750355),(1492,1585335795895246865),(1493,226507784724560),(1494,74962293182699961126068424),(1496,19193372686),(1497,175926223003677),(1498,8523413693780588871814),(1499,1040450824424702118),(1500,65289336892081614470955143),(1502,1139544861177446556),(1503,128655343083563),(1504,15385116046009188368434),(1506,127008760782983),(1507,1121528814205796553),(1508,1139547611231772898),(1509,129207784546474),(1510,508950193299996689),(1511,1121530463943221474),(1512,113259361722383),(1513,1657386792259280913),(1514,64876488024086),(1516,927843788289327131),(1517,1585335794821431325),(1518,1085496717980573866),(1519,1135039063265132714),(1520,12322934001327489499150),(1521,927847080649941007),(1522,436899746759131162),(1523,17531121683048928624328710),(1524,16980475997),(1525,16979435613),(1527,842272098110234792),(1528,4381495701185263034733794614706310),(1529,1116998273120755879),(1530,73450914551752541345202310),(1531,1094503917571063974),(1532,1094503917638443174),(1533,121510397894802),(1534,1139539913509134509),(1535,1139539913509036205),(1536,102816082665626),(1537,102816753819818),(1539,9150287705671201398812),(1541,10469777501),(1542,1860030631871332366),(1543,1504261104783188038),(1544,1504261104783187982),(1545,98967791927441),(1546,8633886970647539433488),(1547,16912228445),(1548,12416614571),(1549,1139544862251368620),(1550,76473561182699992212930731),(1551,76473413397078220452782240),(1552,8670987641421523443850),(1553,124258908258418),(1554,1058470170803527855),(1555,15033409629),(1556,102816350888050),(1558,123709286932626),(1559,788210208870621318),(1560,96217066512527),(1561,130304208887976),(1562,16174710959),(1563,139104932954293),(1564,1085496717980590253),(1565,9187577558973266985127),(1566,1585329197751697487),(1567,1657463765858132048),(1568,9298244509318174744777),(1569,139104597450987),(1570,1558304301116940314),(1572,1094503917571219657),(1573,1121523315976298665),(1574,7896161342680993431751),(1575,1044962122310992039),(1576,102266662445191),(1577,1099011914909302964),(1578,1139547611231772903),(1579,8892398125847945208020),(1580,1121524415823773900),(1581,111612913737874),(1582,1117024664621293736),(1583,1080981022584717456),(1584,1135035757279961163),(1585,1855545176132223056),(1586,76472675432724834878128272),(1587,136904298733721),(1588,102816485163155),(1589,136902150979737),(1590,1103511113872875695),(1591,131955220553809),(1594,9187582063122851659957),(1595,1062978720179241074),(1596,65288783476248604570755208),(1597,13824811023),(1598,531478088249958422),(1599,1058473471284658290),(1601,1008925627905581208),(1602,106115020071065),(1603,15637840044),(1604,9187573052624927580329),(1605,9298086833846011830353),(1606,7600761199081552486428),(1607,130305752514731),(1608,9298194954321929101383),(1609,13356005721448725102634),(1610,9150666051479267508390),(1612,932341339932188806),(1613,9298240006267967209642),(1614,9150639029324163661929),(1615,1558304300445851674),(1616,1630361895557521450),(1617,9298244509318241714317),(1618,1135012665723953216),(1620,12550594707),(1621,1121529913650340019),(1622,1860045476150763549),(1623,8265136729060617158800),(1624,15704121419),(1625,70729835225346106966786186),(1626,102815746875531),(1627,1860045475345457166),(1628,139104395952301),(1629,13651122103080490647639),(1631,130304678707373),(1632,14905532195049333653533),(1633,1116978477884440669),(1634,1761358),(1635,959382731456159922),(1636,136347831410803),(1637,136355683213429),(1638,111612980969628),(1639,136353804386393),(1640,7453326875124634099821),(1641,113643491687329515422146616),(1642,79172421296209),(1643,1841985993033531402),(1644,8670811983992216232071),(1645,136903225057464),(1648,563016481593065532),(1649,73448811145493793745633306),(1650,75264635255001721095913624),(1651,1288094920208867342),(1652,102816082665619),(1653,139104932995265),(1654,1139547611231748280),(1655,1008919573410086987),(1656,481935742965604374),(1657,66498447125093785481150608),(1658,102265050841115),(1659,14362542103),(1660,1504330932227276814),(1662,4169401060405050466326),(1663,1135039063398908045),(1665,157788307865629),(1666,7600761188634916823101),(1667,481938491744428046),(1668,100953940049923780578500622),(1670,102266662445195),(1671,136901614207129),(1672,12322888959833724805134),(1673,4612217505313005887505),(1674,157234122579985),(1675,12081029265),(1678,4612194984015662948411),(1679,76473598089726430331855014),(1680,70729798237268071574225031),(1682,1094498968627724434),(1683,15436406918),(1684,9187573055923462873297),(1685,1855545175393927247),(1686,23689641998),(1688,1121529912375124149),(1689,1558298802887548957),(1690,1121523864255791257),(1691,626472924550591456755938697361),(1692,139104933011676),(1693,123708011618457),(1694,64876487852049),(1695,1121502421631434912),(1696,1860055372090916890),(1697,222654258888719),(1698,1558304301116940347),(1699,139104060121269),(1700,111829992263927382047080498),(1701,121503954509912),(1702,1139547611231355037),(1704,73147907811121400690327594),(1705,157235464855599),(1707,75264635291046463315312792),(1708,1135043453593067613),(1709,234211372563652614),(1710,127558851551271),(1711,85772310036623),(1712,842271545871089778),(1714,21542158350),(1715,76171477229706172689203297),(1716,102261091696727),(1717,936862535503691847),(1718,27649384504),(1719,7919378488),(1720,119305401188449),(1723,134702188167317),(1724,1094503917571121322),(1725,1058458625931321514),(1726,16241320023),(1727,7919083534),(1728,102815948292142),(1729,123159665131676),(1731,12550774938),(1732,10552546495649674813466),(1733,1558314198265159709),(1734,106394622792065170369339409),(1737,157235464757270),(1738,995398333932773533),(1739,1288077327485755417),(1741,1139547609419391129),(1742,15906275496),(1743,9335174031760976183476),(1744,85769826607192),(1746,531486884947001361),(1749,9335174031210079502548),(1751,1053945129088696492),(1752,132503232151697),(1753,1121530462130831532),(1754,9335174031209408135340),(1760,202326246522960),(1762,508966138031079503),(1763,4169450606599229636687),(1766,131951865233435),(1767,4169401060405050613816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084366,get4 s2084366 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084366 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21412182590069 0x1f2400184b119d6 0x12c43c8800f00c6 0x1d22042c7930006) (w 0x21ac4f087d91b4a 0xabc23e812f0962 0x1a6c10382371156 0x1e42090c1bf1342)) (q (w 0xc09084b1056a 0x216042800f00c6 0x4860d085bb1835 0x1e7a042c0850f25) (w 0x55e435813186a2 0xc25886370a5d 0x7660078063010a 0x12c443580851acd))) (q (q (w 0x12c40ab42598006 0x3c0018085037e 0xe6404481fa82af 0x1bc3a487770fb2) (w 0x31ac12c42b58316 0x1e1c04281d9056a 0x12c4007806302ae 0x211a031c7930006)) (q (w 0x12c41a9408599aa 0x35f4042879882af 0x31456e84290f22 0x7340ab89a10962) (w 0x8f414889a1047e 0x1e4c001800f00c6 0x35a403782da810b 0x1be0df890f0522)))) (q (q (q (w 0x4d45d480891a59 0x1ddc3ef87d90e92 0x8fc11e81bf00de 0x243c40c406f8962) (w 0xc258806f1342 0x18c11e82910f0e 0xe3c98085001e 0x3e15688d30295)) (q (w 0x31f2031cafb13dd 0x1daa037c43301ee 0x1f42042c5d301ee 0x1eba062c7610882) (w 0x11043d741578282 0x1d54220873c83b3 0x12ec25e80c5071a 0x2dc41058a8e84b3))) (q (q (w 0x1db422088028417 0x7660ec875c856b 0xb063ba84910fa5 0x12fc25d84831915) (w 0x96424182b48677 0xe2c40e433b8676 0x12d425d84bd018a 0x1f642e987fc818b)) (q (w 0x1f4c1e2860c86a3 0x5b41fb80ec86a7 0x8e44a8416782ce 0x148423243cd846e) (w 0x148667688cd07e2 0x14be5ea8bd91491 0x207a1f1c3e308d1 0x211a234cb3f115e))))) (q (q (q (q (w 0x5043d845c78716 0x18de1ae84a48bbf 0x5dc04481410e85 0xb94235466982f6) (w 0x200c02887828cd7 0x25c5cf40518f5e 0x1b4c1c68c0c8d07 0x1a0e19986828d4f)) (q (w 0xf8a35bcb551835 0x20dc38c8391072a 0x174441e8847131e 0x32140d143e38a0a) (w 0x92610782488de7 0x33fa3a4c54b0e65 0x52418447538422 0x18e28b80628613))) (q (q (w 0x2723e4c19f16ad 0x14ac29b409d8612 0x1f6626d859e8a6f 0xeda40ac32115c9) (w 0x121439f43b785c6 0x213e09b8b809033 0x7f242fc2e90655 0x152c3f1486d840e)) (q (w 0x218c45e886690ef 0x22be1c78d1090f7 0x2caa46ac33315f1 0x10c43ef4005800a) (w 0xe645a848e58fd2 0x14602887e691fb 0x2ec2480cc4105cd 0x241e3b887430112)))) (q (q (q (w 0x21c248cc73b141d 0x1f72438c64d0cda 0x100c27747dd84a2 0x30f444f8c448807) (w 0x28f2277c137090a 0x4dc62249338282 0x25c4388d5293ab 0x27a61bf8d6a93c3)) (q (w 0x15e2501c38b181d 0x9bc0b74a15965a 0x28f60658952942f 0x3522539c1970249) (w 0x1cdc1734a81878e 0x77e0ef82a48e6f 0xcaa545c2710c29 0x33ca021c51f0086))) (q (q (w 0x37c2d24a938332 0x1cec2524a9b81ba 0x19fc15d85e695cb 0x2bd6012893695e7) (w 0x2be611181c917dd 0x169257dc2c90ee1 0xc741834b0187a6 0x18760e9861c960f)) (q (w 0x11a58bcccd0a8d 0x20a023c32b0396 0x25543cc4b21841a 0x26044b385a09657) (w 0x2f4c3cc49678bfe 0x23a596c78f0e82 0x2e32597cb2f0a1e 0x136c54e4b5783e2)))))) (q (q (q (q (q (w 0x4ac13980ee96f3 0x24543cc4b7f824a 0x24563cf87970ede 0x2e063fd8c450fa5) (w 0xcfa5cfc9150f0d 0x50448a4baf86ae 0x1f0c2a58a26922b 0x1ef43b987bb0f66)) (q (w 0x1e3c5118740944f 0x2f0e04587409777 0x50423b4bd78f1e 0xede1db863697b3) (w 0xd4c396869115c1 0x25521a9c7b30576 0x33bc15d8a0d114a 0x2fb63db87e50fc6))) (q (q (w 0x30166a982310f0d 0x2caa604c89d1889 0x2282595c89d0e46 0xccc450c137057e) (w 0x1ef41c584c0981b 0xd4c3e944c196ca 0x2256046889486a7 0x31125b2cd5d0431)) (q (w 0x1cc444e83330542 0xb161628ce28543 0x12920a7c14f1471 0x12f2615c2e105c6) (w 0x1a9e1c6808d0d4e 0x2832620c5b713f5 0x1b1c62241a98352 0x31c611a8786988f)))) (q (q (q (w 0x2a8c26d836315c9 0x1a2c33e814e95cb 0x53e0a08ae10d12 0x288a33ec2bb08fa) (w 0x1e3244bc38d112e 0x9ec505467d8cfa 0x31ce2e88a2e9417 0x18da48cc4d31231)) (q (w 0x1d0231bca411456 0x1e4c3c788970486 0x19f4256814108fa 0x28ae1ae8bac8cfb) (w 0x68a5d6c4ad0f25 0x8fc11c82d9059e 0x2406c8442859f 0x110e33e879e85b3))) (q (q (w 0x168c2ff82d910f1 0x351233ec3e907ea 0xb1243cc7971656 0x1e5a595c2bf026e) (w 0xa844ff4c7d9326 0x21e4150c38b0a96 0x21e63c987990f2e 0x1e3a4ffc8970e9d)) (q (w 0x110c23e84ad10f2 0x320615d878c90f3 0x1bf2162c1410589 0x4f44d884390a12) (w 0x1edc282838b0e5e 0xaf43d987bd0f72 0x223c38082c50576 0x4f64378863107a))))) (q (q (q (q (w 0x1f044378af31395 0x12b4572813d0fce 0x4f643c844308fa 0x6043c7833b1b11) (w 0x223c32b8855030a 0x27140d142bd90c6 0xaf416d86c10392 0x11dc23c83c1065a)) (q (w 0x272c47384a908fa 0x21e4256813d0282 0x21e42568ae510de 0xaf66228796827b) (w 0x11d425e838512a5 0x1a24347889d111e 0xccc26083df15c2 0xb16306860b0a9e))) (q (q (w 0x11d425e83db14d5 0x1c8c395889d111e 0xb1619984c1058a 0x1ef43dd82a10f6d) (w 0xa8a150c2bb0f66 0x207c16286310192 0x50457986cf0c92 0x1ef4162c5871a8a)) (q (w 0x10e60a787ba87bf 0x14c452b82e915d1 0x237c398890d181e 0x152c1c587230e52) (w 0xf7c260c33312aa 0xa845f683530872 0x11f41fe84ad15ca 0x217462242a18886)))) (q (q (q (w 0xaec0a743538a96 0x10e20a7c47d0f66 0xb161fe8bed058a 0x74c1efc1410549) (w 0xd8c1ab86310a8a 0xfd430584a50e5a 0x12b40a782c50b4e 0x4f44b4847d0886)) (q (w 0x110c2568c2b0542 0x179a0a7cc810f1a 0xb1632482a18cfe 0x10e62fd84f30b3d) (w 0x134c31887dd0b41 0xccc62286f70d9e 0x14263c787970282 0x179e0a083530f31))) (q (q (w 0x231c3c3460d8f2e 0x2d4c2ff8509051a 0x1d1c4478ba88a13 0x68c30382370e56) (w 0x19fe3e387cd078a 0x8dc2f389ff0fc5 0x16dc33f81410346 0x12b457285090b4e)) (q (w 0x53c221847d16a6 0xa3459b4509827a 0x179e2ff859f0b42 0x1d1c4a8824d1751) (w 0x9363e387cd078a 0x25aa33fc67f047a 0x183433f46f78526 0x68a306c9690b4e))))))) (q (q (q (q (q (q (w 0xd5c30686f70d82 0x25a433e82e70b6e 0x11f428484ad1856 0x4f40a78443053e) (w 0x27b4506413d8f3e 0x1f92221c333029f 0x10a4525450990ee 0x18363c9878d08fa)) (q (w 0x1fd233ecc85119d 0xccc4ce467f9a8a 0x4f4261860c8dfb 0x22f46a989a28c1b) (w 0x1e1c5e882170cde 0x1ca614f82430466 0x26d43c382310e81 0x1b7c42a81411aa6))) (q (q (w 0x1e3c3cc838b0972 0x74c30687290f26 0x2c7c1b188790a8a 0x11f42618c2b094a) (w 0x1e7c09e83ef0852 0x1dbc4ea8796827b 0x13bc3c9460d913a 0x1ca63cc876f0f2e)) (q (w 0x1dd44a980cb136d 0x1cbe34482d48e57 0x1dbc3c6860d0572 0x6a2306c47d0f1e) (w 0x3c453641a9945e 0x29c417e87dd884e 0x272c4738bd90782 0x217623e860d027a)))) (q (q (q (w 0x29c43078a890fb9 0x2f6433f83c10b3e 0x272c42188e70716 0x1e3c0d4885d09ba) (w 0x1834256813d08fa 0x29f4519894e8353 0x1b2c1bf894714e2 0x1e5c1998c45029e)) (q (w 0x12b43c9814108fa 0x1e5c1c58442829f 0x1e4c23e814f0f32 0x6a443784ad0f1e) (w 0x129a0a7c13d0c1a 0x2a8c26d83630be2 0x110e1708b148353 0xf6c395836d10cd))) (q (q (w 0x239c45e847708f2 0x272c43182f50626 0xff40a0898f1086 0x21bc33fc58708fa) (w 0x1cae25a813d0352 0x314369889d17b1 0x108c0d1826f0252 0x71c5f983290782)) (q (w 0x2a7c41687d90b42 0x2a1c17e855f0c1e 0xb9c23e8aa309b6 0x2eb439584a30942) (w 0x1aaa250c13d029e 0x15400980cb06da 0x219c5ec8a0d05ea 0x22f4366814114da))))) (q (q (q (q (w 0x21bc29588631086 0x12840a78bad08fa 0x128618c882c829f 0x1de43f08c7316bd) (w 0x1bc431646ab8fce 0x22123eec7b70fca 0x2ef242ec4231272 0x1aec279842707d2)) (q (w 0x10e42134877895a 0x16cc43b85fa8873 0x21de14f88cd10ba 0x21dc26e85f11779) (w 0x1aea43bc4ad0b66 0x29c428a887989ba 0x17ec466829f10ee 0x21de09e814f0b66))) (q (q (w 0x110c0d486c312d1 0x34aa361c4ad0b66 0x1e645ec878f113a 0xc7421383c10f26) (w 0x21dc3618a710a36 0x23342fd84ad10ba 0xa7c23e814f0b66 0xf843c7414f827a)) (q (w 0x1e1c3c987970ede 0xf860a784ad0466 0x1b0e2ab83170a4d 0x110c09e83e10352) (w 0x1ca43c743e1895a 0x21bc33f87928e53 0xf84394813d0352 0x8cc0a743e1895a)))) (q (q (q (w 0xac11f81b48cff 0x144417e842709fe 0x364544842690ef 0x167c54e85a50c1e) (w 0x21de538887709ba 0x2f64367867110c9 0x1e1c43b83c10f1e 0x53c09e847d0cfe)) (q (w 0x31233fc29f07c2 0x283444e86d30cfa 0x1e4c3cb878f0666 0x1e3c65b86d290cb) (w 0x3143cb895117a2 0xc14e81850f26 0x19fc09088650f0e 0x53c1f084ad08fa))) (q (q (w 0x155c4e4467f827a 0x21de42280c490cb 0x253e23e89398f26 0x13ec48685031361) (w 0x136c17e86d90a92 0x1e3c3cc80c51546 0x11f44a7879310de 0x29c443284ad0cfa)) (q (w 0x2c6c087494f827a 0x136c30786bb18a6 0xc49c886f1546 0x12b414f847d129e) (w 0x19fc4a7c13d10ca 0x109a1f0c14f07c2 0x13cc17383e910ba 0x2bfc26e83630a2a)))))) (q (q (q (q (q (w 0x179c14681a31612 0x16cc46685fb1302 0x4f414f814f07c2 0xf8622488a8829f) (w 0x112622181a91455 0xc6c53e821509fd 0x76c1998a71064a 0x1e1c43787970f1e)) (q (w 0x53c1f08792842b 0x27044ef4325827a 0xae41e085d1106e 0x1f9435587e1026e) (w 0x17463f387b70ef2 0x187a2f3c429131d 0x5c35181450286 0x22744028a6f188a))) (q (q (w 0x266c25c86d311be 0x1e6427183330716 0x50e43787970f1e 0x6a4224872b0ba1) (w 0x10a409e847d0c1a 0x53c26183ef094e 0x11265b682d6828b 0x1b7c34884a78f1a)) (q (w 0x111c3c984290976 0x53c26181450946 0xa0a2c47d027a 0x110c23581450466) (w 0xc9425a814f07de 0x12d619284b50e52 0x11f41198215131d 0x4f40a283250852)))) (q (q (q (w 0x263a10ac14f096a 0x29c418582150286 0x10a423e83fd096a 0x50e192813d029e) (w 0x253c0a1872b0649 0x2ef20a1c1450286 0x112c09e85b307de 0x4f4538814f0286)) (q (w 0x4f60a78143089e 0x1a320a1c1350edd 0x12b42544145826a 0x85668287d2829f) (w 0x1fea192c13d0f15 0x12d63e987851352 0x241a2e8cbb10edd 0x18363d887711a06))) (q (q (w 0x1df230fca610ee9 0x11d430f833314c2 0x1a365d887748cff 0x2d3a351cb690f31) (w 0x181a355c7f51b9a 0x12744804729878a 0xccc353472b8932 0x1eac3c387430f4e)) (q (w 0x290423547e18f46 0x2fba402cc2b07de 0x3654157883784ae 0xe34509485d82ba) (w 0x1e9c483c3331203 0x21743d187ab0e86 0x11f41db89990a26 0x2d0a1dbc72b046a))))) (q (q (q (q (w 0x4f41db485d955a 0xc0cc43b7829e 0x12ea4a7c14f0e56 0x1ebc0ec82851122) (w 0x7663d087a70eba 0x1a244188c7b042d 0xa1615881d30892 0x1e3414282571431)) (q (w 0x7640bf878702ba 0x4f423e894f02fe 0xedc0a7872b0c6e 0x223c25d879283b3) (w 0xc0c01842858cde 0x694158806d10e6 0x2664289821915e2 0x11f43f082850f0e))) (q (q (w 0x2a43c38bd10852 0x5fc08f8113076e 0xfbc252835d100a 0x5745d7813d03b2) (w 0x44e0a7872b02ca 0x1e3c3a08cb11201 0xab20b2c793023f 0x5920ecc2af106e)) (q (w 0x5960a7872b08fa 0x592142c89b10b9 0x311c3a743b7846a 0x5e231bc89702f2) (w 0x1e40fe466f988e 0xc0b3474f80e6 0xab415782570e9e 0x1e5c337812f0e26)))) (q (q (q (w 0x1e3c23e8787012e 0xc94395811302ca 0x1292089c14f076e 0x1cec2568c2b1456) (w 0x1d0a0b2c11309ba 0x12b43d382351202 0x11f43d187ab0666 0x2e9461a43b7827a)) (q (w 0x59408984dd076e 0x1a9e3538740876f 0x68c076819909cd 0x4bc156825b1432) (w 0x1e3c3cb80970cde 0x11f400189990a3a 0x12b4252835d174a 0x1cec0a78165064a))) (q (q (w 0xedc3c3811309ba 0x5965ba8dae8227 0x44c11985f90649 0x181c38585ac8227) (w 0x24344a387230dfa 0x11d416386cb113a 0xede2a583330c66 0x1c0439185e514ad)) (q (w 0x152c37c8731111e 0x246437e44e78716 0xf0425687a709ce 0x1e843d687af076e) (w 0x11f43d187ab0f62 0xac54f43b789c6 0x2d7459c45ad937e 0xede1db82850366)))))))) (q (q (q (q (q (q (q (w 0xedc39d8a79141d 0x17966e78798876f 0x1e3c3c9878d16da 0x30ac1db847d0006) (w 0x4f40a78113095a 0x1be44478c3c876f 0x15c60487008bf3 0x1b9c33381e112b2)) (q (w 0x17e44ce853509b2 0x13042a5838b058e 0x1e843d687a70666 0x138c3d187ab0f62) (w 0x2fbc11146338426 0x109c27f80250a2e 0x2bf414283030366 0x1f2c1e285328e17))) (q (q (w 0x30f43fa45338fa6 0x1b4c29989ab0fc6 0x11dc365889d128e 0xab4155812f03a6) (w 0x1c2c1e0859d09a6 0x1e4a299c4ad08fa 0x4bc11180870c6e 0x68c0ec81e7044e)) (q (w 0xa140d98b390a2e 0x1c2e0d787248c6f 0x106457e86370f1d 0x161c25686330a66) (w 0x6cc280453388fa 0x312c0d146378606 0x14cc31b82848e4b 0x4f42c3847d0c66)))) (q (q (q (w 0x53c1db84ad0226 0x17e62fc86fc8a67 0x1eac3d887ad0f4e 0x32843cb46338f46) (w 0x12ec36987310e57 0x52415781d30f26 0x1d3e21484d3001a 0x30c3678bd110ad)) (q (w 0x11f4097815d08ee 0x17fc0d082988ebb 0x14243f447e19302 0x10e43a7878e900b) (w 0xab4081859d0b32 0x91a3a7c89b0e26 0x30c09781d317a2 0xab4155835d06ca))) (q (q (w 0xfd42cc84a51b2a 0x13fc28b82990bfe 0x109c00f80250056 0x134c319830315fa) (w 0x11f40018787027a 0x165c3f08dae906f 0x18cc00188370b3a 0x165e23e813d09a6)) (q (w 0x4bc15781d30e55 0x1b4c44e8731057a 0x10a43c787930976 0x18cc001874f0b2e) (w 0xedc256853309a6 0x11f409e8113029e 0x1b4c46f8cf88b2f 0x1e9c2a58dc48c67))))) (q (q (q (q (w 0x1e8c3d587b10f5a 0xccc37888948e57 0x1d3e3f187e50e96 0x2d0a3f0c3090345) (w 0x1d7415648379136 0x8421383c10b36 0x2f1428089670056 0x1e1c23e872b0606)) (q (w 0xc03187e1106e 0x1cac5d2836506ba 0x33e21b2c47d095a 0x237c3cc838b012e) (w 0x1e3c3c984bb0da6 0x10a4256847d0f0e 0x165c39d84a506ca 0x4f41db84ad0a66))) (q (q (w 0x68a1b2c113029e 0x2d0c157892703da 0xede16d81c91136 0x199c006804f03c1) (w 0x283c31b86e707a6 0x134c26c82030e76 0x1304273899d0a6a 0x1ebc3d383330a96)) (q (w 0x1e8c3d587b10f5a 0x84c271858708fa 0x13fc115852883c3 0x78414283030366) (w 0x1a9c3c941e1895a 0x6143cb878f0666 0x7843c58787076e 0x4f408984ad1856)))) (q (q (q (w 0xede0a7836508fa 0xb6c0e4891702c9 0xabc6c381fc82cb 0xc0b2815d09b3) (w 0x7843c583b7000e 0x53c09e84ad1856 0x2d120b2c3650226 0x8ac0ec815d044a)) (q (w 0x9342148b0a83c3 0x1f4c1e287cd0e8e 0x18cc25e424d8f8e 0x1d3c1dbc95117a2) (w 0x95c0b38185049a 0x1c4c15681d300ba 0x6fc44d8837055e 0x8dc5a241678f0e))) (q (q (w 0x1d3a126c24d030a 0x5740c282af03a6 0xabc097866e89cf 0x139c16d8a4d040e) (w 0x139e23e87e3012e 0xede23e8185076d 0x21545ad8bd102f1 0xaf614682bd0d9e)) (q (w 0xb6c15e812f09b1 0x1c12684e7076e 0x7843c3847d02ce 0xd940b284ad0f16) (w 0x53e089814f027a 0x11f44378c7d0f1d 0x137439d8a0f0782 0x18741574165829e)))))) (q (q (q (q (q (w 0xd4c303812f0e46 0x169c0b3c54b0666 0x1e5c0b3879883c3 0x1e620b3c9690b4e) (w 0x10643cb859f03c2 0x1e3c615879f02ce 0x4f43c584ad09ba 0x11f4089814f02ca)) (q (w 0xd8c1ab88d88227 0x1e4c61e878e829f 0x1e644378863111e 0xfd42d18257186a) (w 0x2b940a784a507d2 0xc94089847d095a 0x1d6c5b9898e82cb 0x59e001886f0f26))) (q (q (w 0x12b4572816508fa 0x30f43c941658226 0x85a0f0c78f0f32 0x25c10b424d97a2) (w 0x13b410d82ae857b 0x237c0bc8375025e 0x1b4c3ca867110aa 0xe2c25c80970dbe)) (q (w 0x1e3c3cc8793131e 0x2bf44c08b868437 0x129456583e907ea 0x26046724365829e) (w 0xede1f483f515fa 0x68c12382571051 0xd742c2851d012e 0xd5c2a2826703a6)))) (q (q (q (w 0x1e3c1db84a506c6 0x2bf46d8839c86bb 0x201c20c826706c6 0x1e1c1ae8b1f1596) (w 0x1e2c61583650006 0x4f40898165095a 0x2b2c1fa896886bb 0x2cea1b2cc2b094a)) (q (w 0x1e643c98dcf12ca 0x91a1cec78f0f1a 0x3d40dd85531ab6 0x37146e7809704fa) (w 0x2bf43ad81a319fa 0x10643c9879f0f32 0x74c3c6839d0f1e 0x99c2a280030f0e))) (q (q (w 0xd941b18357029e 0x4f423e878b06ba 0x12b40898ae502ca 0xb3c11f8d3e827b) (w 0x36ca13ec35704ce 0x12941f483f515fa 0x2bf4390427d84fa 0x9f611c827d0832)) (q (w 0x25a42db86f70345 0x99c3c3821b0852 0x9f41b28357029e 0x59423e813d064a) (w 0x44c2568ae51856 0x4f604587428227 0x1eea0a7c0970cdd 0x20920b2c7730d02))))) (q (q (q (q (w 0x31c43a0421b8116 0x11f46838901012e 0x9f619987930ede 0x1e6461e8cad0da5) (w 0x1dbc3c9879704fa 0x9f6256847d0f1e 0x6a608984ad0351 0xb3e08984430d85)) (q (w 0x1e543cc85051675 0x1e3c167879d0f26 0x12b413e81a908fa 0x79c10786d68353) (w 0x144428c81210346 0xa140d986371672 0x1b4c3988536859f 0x11043cc84bb14fa))) (q (q (w 0x1e5c3ad8dcf0666 0x2db43c7879d0f26 0x1d6a1aec2cf0006 0x10a422084270202) (w 0x1e5c4c9898f0782 0xbfc3c7879d0f26 0x29c41ae886f050a 0x44c19281a9093e)) (q (w 0x11f41ae816708fa 0x6a41928a71093e 0x359422441678226 0x88c195808708a2) (w 0x70c0e681cb0776 0x4bc12b81a3045a 0xabc15582ff0aae 0xd760f9828511b2)))) (q (q (q (w 0x1a2412088310499 0x16ec0e984490346 0xd962ab86130a8a 0x1e3c1b285e50f25) (w 0xd743c3800316da 0x59c557809d0682 0x29c424f84a308fa 0x1e3408981a9064a)) (q (w 0x1e645e6874082cf 0xd9604b837486bb 0xa221cec23302cd 0x1c9a144c29d0472) (w 0xe741448d9504ae 0xa26192816704fa 0x12b4167886f1271 0x54c2d68426859f))) (q (q (w 0x211412c415385fa 0xb3c0a9886f0f26 0x6146ca859b0b32 0xa2409086b7053a) (w 0x9f453884ad08fa 0x54e089832502ce 0x54c4d088b30005 0x54e256816704fa)) (q (w 0x9662cc853b0c25 0x7cc15582571185 0x2a4429d8d4684fb 0xaac6ca82db053a) (w 0xcac0e380308513 0x183c2cf84190846 0xeec054825913c6 0xf40ae8185055e))))))) (q (q (q (q (q (q (w 0x21cc0d1829d05fe 0x128c256828904ae 0x9f4557886514e2 0x59c0a981a9013a) (w 0x9f40018113064a 0x12b40a981a9013a 0x54e0b383250226 0x1d2a0b3c1c91409)) (q (w 0x1de43f187e50c7e 0x2ef41f783b68353 0x367a12cc4ad0b66 0xc9412c84531b36) (w 0x96608981530b66 0xfa421c83a70205 0x12b42218bbd12d2 0xa5461982af174e))) (q (q (w 0x2b2c4668981051a 0x964675861306c6 0x44c0a985b3064a 0x17ec28d86b684b3) (w 0x68a13ec5b31596 0x2f242af853b1806 0x128c6a6897f04fa 0x96457f8a710b66)) (q (w 0x44e089832502a6 0x54e19986af08e9 0x1e1a12cc5cf0f39 0x1af420a427d95f2) (w 0xb3e24588a08513 0x68a192cb1d146d 0x16dc4b8439d9882 0x146c10785fb0c02)))) (q (q (q (w 0x239c23d43b7978e 0x50420ac64907eb 0x16d44c04439903e 0xa400e832a88a3) (w 0x22a44af83b6803b 0xede24b849b12e6 0x1e8c3d586810ee1 0xea42be89e2894b)) (q (w 0x13661e384168973 0x1f143e983c70c3d 0xccc68487d689cf 0x207c67a44ed86e6) (w 0x29843bd450582ee 0xff42738c9105de 0x12b43c844e7878e 0x14ce0e982468a33))) (q (q (w 0x5ea29bc903042d 0x7cc58b457d8116 0x16b6044817a8b2f 0x10ee21d843f0d3d) (w 0x2b7a21fc2750531 0x2eca2f2c8671022 0x12f230ec1331aca 0xb621c0c3810902)) (q (w 0x22429b42d98962 0x640de89308113 0x86410b80c700ae 0x2154338817b02f2) (w 0x16fc4fd401984ca 0x187e1078a2080af 0x1a4416b801905a9 0x18ce0b180c28033))))) (q (q (q (q (w 0x1512333c0bb02e1 0x1d4c0b8468186be 0x9bc08b80ec8d4f 0x1740b7816d07e6) (w 0x52400582af055a 0x45e1c588e280bb 0x634357c45709a1 0x1b0e44f84788d6f)) (q (w 0x26aa36bc26b1931 0x1ab41b9472189a6 0x1cae1e389908d5b 0x1cee6108aad0b2d) (w 0x226c2aa4747895e 0x21c04b827c8aab 0x1d3e567815e84fb 0x17fa3a9c3c708f5))) (q (q (w 0x68a3aec5c11a8e 0xd5c1a0480795c6 0x20a652182e69023 0x1e3241bcc031235) (w 0x13543cb485796da 0x25cc51048658f2a 0xdcc4778a229123 0x50420a8866912b)) (q (w 0x224602b8890882b 0x1a3c4478be90979 0x22441bf87c705ae 0x1ecc0d185650c3e) (w 0x9ec4fd85c115da 0x187c0d148918022 0x2bb42e088910736 0x2bba02bc9fb00ae)))) (q (q (q (w 0x18042fd85650392 0x14744be48918b0a 0x2844448489f9122 0xc67b86689143) (w 0x1e1c25886171152 0x146c48d8863117a 0x81c114823b1122 0x228457f84b10c8e)) (q (w 0x15fc3ae451b913e 0xa9228dc8910a36 0x15c28d46699146 0x146e1e38ae680af) (w 0xe6c2df89d7062d 0x278a02bc057073e 0x1e3a18bc54106aa 0xc6427d439f80ae))) (q (q (w 0x2df4268489193ee 0x125c3078a36913f 0x136c25684af1546 0x2aec03488109143) (w 0x148a408c6c115ae 0x122c5954523839a 0x1d1e26d87469147 0xb6a459c48b1471)) (q (w 0x1af420b48c38312 0x130c5a4895e91c7 0x102c0bb48ef8bfe 0x5f420483769207) (w 0x127c45549178d66 0x24c65e089ca9233 0x216c0ea4939878e 0x239c244848708f6)))))) (q (q (q (q (q (w 0x272c4c982f105d6 0x7561e383330dc2 0x11ec0be836f082d 0x31e40b1892686df) (w 0x30c03d84570d6e 0x1b864b6861882c7 0xa148c2911341 0xfdc077494f844e)) (q (w 0x1c2c0f88a2c92a7 0x1c4e0ec82af0e26 0x1e224aac1051711 0x10fc3004789851a) (w 0x20f44e9443f8bf6 0x25c42449658a96 0x37c1ea484985ae 0xab42d2894b12cf))) (q (q (w 0xe6425e496d84ae 0x83c57f883692fb 0xe2c25f4999840e 0x267624284789337) (w 0x306a4d1c1b304d5 0x218a2e0c1a10b82 0x2fec2d149c18d66 0x1b824e2c10504ae)) (q (w 0xfa44b346e18666 0xaac0f984dc87d3 0x1e5c1e38c9e92cf 0x274e3cd89c98f1e) (w 0x32c1ed8055125d 0x1b3417a8b5f141a 0x218c45e81790026 0x263c18981331492)))) (q (q (q (w 0x20343dc40cb9086 0x10ac217869e925f 0x2256045889493ab 0x269a371c9c10dc5) (w 0x306416d49a78d12 0x267609b899c93af 0xa26177828910c5 0x103a412ccf71049)) (q (w 0xe5c46449df934a 0x136c5ce43938726 0x25441998894872f 0x1d463a887f50f9a) (w 0x1eb24f6cd3b0345 0x25dc1cf49ff8282 0x281619083be873f 0x151a508c1b509fd))) (q (q (w 0x15da19ec33d03ea 0xec09446ad8d5a 0x28ae0e688809427 0x2162516c0190dbd) (w 0x26bc48d4a338386 0x3746af4a398c2a 0x49c193895a81bb 0x2d4093495b8246)) (q (w 0xe2c36840b58252 0x18ce0ae86328da3 0x1f4a060c0c10ccd 0x288a333c7e917c2) (w 0x244418b481b9036 0x1fb4689874c9483 0x2b1a525c7eb0fe6 0x136244cc2d51132))))) (q (q (q (q (w 0xd5434044d985de 0xa2447984128d03 0x5bc00180ec91e7 0x29ae33787f4949b) (w 0x29ac59d866f0fc5 0xd2c16a4a6f812e 0x261c3bf434b8f7a 0x1bc43f24a798fca)) (q (w 0xaba544c951150f 0x2abe0fb8aa3927a 0x44a572c1f30a85 0x1b6c25e4ae98962) (w 0x1f4c1c587fe95df 0x182e3058af3897a 0xb3a584c33313c9 0x150c2a081d3065a))) (q (q (w 0x2c2e2418906859f 0x1ffc3bf80970d55 0x2f8c0b246ab8f9a 0x240c53041658f66) (w 0x1a2444e880f026a 0x1e3416482d49207 0x21c40bc49039206 0x16b43c348718282)) (q (w 0x1b7c097885503b2 0x120c5d48399154e 0x260c51684bc8b5b 0x187c114837f0f0e) (w 0x67405685ad0f32 0x1aa402c40ad8906 0x1a5c23a84770a96 0xe5421583ff04d2)))) (q (q (q (w 0x12f425d8c3d0722 0x175c36786df0e5a 0x1d6a02cc4830ba6 0x9940cd8281129e) (w 0x1e1c16b82d51a86 0x5ec097813b03b2 0x164348885502ee 0x2b43a0823b0f32)) (q (w 0x1e74100819d1afa 0x1e341fe85e30ba6 0x643c340ad8f26 0x9a6097817303b2) (w 0x102c4cf89bd0dbe 0x1e4c24180ad080a 0x2b60ce8d7d0f1a 0xd72140cd290c3d))) (q (q (w 0x5ac4628079025e 0x60c24c80e902e2 0xd761ae88c48723 0xd7403c8975140d) (w 0x60c0a48147001a 0x23120a4c0870722 0x5240ec8787012e 0x178c140819d02f2)) (q (w 0x10346be85d30f3a 0x215413483fd19ee 0xdd20a4cd7d033a 0x82c3cb4269871e) (w 0x178c6be832d0666 0x1b7423d435d87fa 0x1ad436788c506ba 0x526206840b0292))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c1c8c2270e81 0x2314205c0970116 0x15d418a850c881b 0x40f2854b12b2) (w 0x194c33086630356 0x241416181bd0caa 0x243416b82d50a6e 0x5ec40786890c9a)) (q (w 0x1e5c1ae8a348003 0x88c1cb878f178a 0xa1455681b3095e 0x1bd4000878703ce) (w 0x524206817b0c92 0x178c05682810f32 0xff4100879d0ede 0x1e3448185d30bb2))) (q (q (w 0x2e9439240ad9afa 0x1acc67383768293 0x1bf437d86f910aa 0x1e3c3a387970666) (w 0xff42f18d7d095e 0x45c389878e8357 0x5e46738405025e 0x1e4c02c885502f6)) (q (w 0x174c3ce8d7d0356 0x31020d5c3fd0bc6 0x68c2db8afd12aa 0x134c0d58799045e) (w 0x174c3ce8d7d0292 0x20920a4c3fd0bc6 0x16dc495827b051e 0x117c67b84108357)))) (q (q (q (w 0x1524298860708da 0xb9c3c983a91442 0x10a455b82e90cf2 0x4427f85a70b6a) (w 0x68c0e481c31256 0x1b7c37d872d0356 0x181428780190d7e 0x1e5c26985d30f3a)) (q (w 0xff42f18d7d09b6 0x6f646287928357 0x6437d80590dfa 0x136c3cb81ab0f32) (w 0xff42f18d7d09a6 0x79645a8b348357 0x33dc00082c71111 0x6402c879303ca))) (q (q (w 0x178c2e9879d0bb2 0x2cbc3cc400187fa 0x6ac5d281a30002 0x1e746be81490f0e) (w 0x61fe85e30ba6 0x52611782411305 0x22c3c783010509 0x35f4385822d0e82)) (q (w 0x174c3ce83fd0bc6 0x2dec07c81768357 0xb1c00a819b03ae 0x19c442a82d50586) (w 0x1640de40158d22 0x35f45fc8797002a 0xff42f187990bb2 0x1e1c04b80930386))))) (q (q (q (q (w 0x6ec28b81490356 0xff42f185d30f3a 0xb5c48f8c92802b 0x331c620827b0f32) (w 0xaac1ea8b8903a6 0x134c26d8797020a 0x16dc12b8ba515fa 0x178c00080150346)) (q (w 0x174c1fe879d0ede 0x1e3448180ad1afa 0xc442b940018f16 0x2bbc4ac4015861a) (w 0x1e6a02cc7d30582 0x5746664093964e 0x2b615582af1516 0x22dc64a88131679))) (q (q (w 0x17043a084e10f3a 0x233c118822b0242 0x22cc32441498f26 0xb4c3b987c302f2) (w 0x68448d419b9aca 0x6ee1c585ee8357 0x2f720dec5b30b3d 0x2ba433b41d783de)) (q (w 0xa062e7870283cb 0x2b92160c48b1819 0x161c6a842c3841e 0xdde2eb872a86bb) (w 0xa22070c0e105b1 0x33ac1cf42898bb2 0x10e171804285b3 0x2a020a4c1490f31)))) (q (q (q (w 0xecc021439f8baa 0xe8e1d184b88087 0x1b8a1d4c18d1a6d 0x175c0ea43b38bb2) (w 0x101624184c083ab 0x4b2206c51709b9 0xd8c57f4411832e 0x16cc28a82e70c2a)) (q (w 0x11b605480308857 0x12e603d84470249 0x1d5466181450ff1 0x22ba0a2c8030f06) (w 0x225a260c5d91382 0x24243a6877b0922 0xd5419f45758fe6 0x1df43378774867f))) (q (q (w 0x239c5c082a1057e 0x243c43386490f26 0xafe48784a50282 0x1b4c44e89a90f2d) (w 0x4340aa45ad8976 0x5562d6876e821b 0x167c2ed84e309b9 0x3cc19b83c10c4e)) (q (w 0x261c23c84770026 0x1dd44c7868d026a 0xff40aa87cb0ec2 0x21542ee84b10b0e) (w 0x12ec369889d0dbe 0x55649f8a328027 0x83c5ef8a8b0345 0x6bc0fa88dd18ae)))))) (q (q (q (q (q (w 0x18dc4168501001a 0xf4c21083cf0b42 0xcde57487d909b6 0x326a0aac1551841) (w 0x20b40fa88dd18ae 0x2a341e98421001a 0x18dc0d085bd0b76 0x343431041f589b6)) (q (w 0x7ac1618bff072e 0x11da2ecc4db0346 0xa8434545db8e3e 0x219a2f7c2bb15c2) (w 0x278a162c2bb058a 0x229c2c246538ade 0x19565e58559062e 0x68c28981c317f1))) (q (q (w 0xb9425889e30ab6 0x2c557825c8cc3 0x252c3308a510682 0x198617284b10be2) (w 0x21bc3cf8c270e65 0x19de5518b9c8cc7 0x19844f185490cc5 0x17c417284ad0962)) (q (w 0xf3c2cf85a7164a 0xbc57c81288cc3 0x40421380230052 0x198e693865c8047) (w 0x3840018023001a 0x309c3cf468d895a 0x3141bf86fe8d2f 0x1a3434b8793097a)))) (q (q (q (w 0x2a74437883d0da6 0x12b459282e50962 0x19841e7859f07f2 0xb8c4a580e10be2) (w 0x73c14d468d87e2 0x13f449b80a7016a 0x178447a8afa816b 0x243c028878d0f3e)) (q (w 0x4a4093804902fe 0x36405a81af17e6 0xc31b8a9d0016 0x9441f882e30962) (w 0xfe42568b251296 0x17c433083cf0b3e 0x280c3cc40b58d1a 0x1b4c46f878f0f2e))) (q (q (w 0x18ec3b746a9818a 0x6640b5878d0f3e 0xba434b86a91432 0x215c54d80d9084e) (w 0xfc457484b1153a 0x169c2568b251296 0x19841e7859f07f2 0x2e0205ac0b50be2)) (q (w 0x16c0b8463b8bbe 0x1aa20a6c151029a 0x8e464a46bf847e 0x233c35f81a3036a) (w 0x12b459284b10d2e 0x242f8868d0cc2 0x2a7406c842705d2 0xfc41e7894b016a))))) (q (q (q (q (w 0x1b7446780028dbb 0x12b43c984ad016a 0x28c43f0876e816b 0x1c8c3cc889d045e) (w 0x12c43c78ac7080a 0xb243c644058f2e 0xa14467876f0dbb 0x18dc439879f080a)) (q (w 0x19841e7859f0b4e 0x17c44a580b50d1a 0x17843af4405975a 0x1e32371c76d0ed6) (w 0x24943e046f996ee 0x215c37186f91006 0x8fc51486be8dc7 0x2ad411c85288d7f))) (q (q (w 0x1afe00186bf0346 0x4bc04b866f11f5 0x7b40b282af042a 0xac21341658fc2) (w 0x1b8a37cc3030a02 0x144c0d1869702ca 0xba43548a9709fa 0x1afc37c8873137e)) (q (w 0x101400187870d2e 0x198434680b5175a 0x252c592859f0b4e 0xb8c1e783f10be2) (w 0x12d205ac4ad0962 0x314369889d0cfe 0x68c3f0890f0452 0x14044df81af066e)))) (q (q (q (w 0x173443983c10842 0x2d425684b1141e 0xfc645581a282cb 0xfc4202c1cd1729) (w 0x68c289808e8be3 0x1f54354808f9972 0x26fc17482fd05ce 0x2d457484b10be2)) (q (w 0x5545da45f182ca 0x2ff43ea81a305ce 0x109a330c0b50962 0xb9c2cd82fd1662) (w 0x1e6233fcae90c2a 0x11043c787970d06 0x29dc3cc46838f3a 0x1a36220878f0f2e))) (q (q (w 0x1a3424282850f05 0xba43ad86830f0e 0x12c433f82e11096 0x1984047825b0206) (w 0x17c40b280b515d2 0x167c2f98426811f 0x10642cd85fe82cb 0x26fc112829902ca)) (q (w 0x40c03181a309f6 0xdfc02c45f184b6 0x92c53780c30f96 0x7b4157812f01ba) (w 0x6543c386ab121e 0xb6c5ad819280b3 0x13dc2fa865d00b2 0x10fa02cc5030a1e))))))) (q (q (q (q (q (q (w 0x6f402c8ab5044a 0x17c420e84210b3e 0xb9c3f087d500ee 0x2a140d1804b10e6) (w 0x12b4258808f00c6 0x124539404b816a 0x1f846bb822700b3 0x13ec56e8873084a)) (q (w 0x114c54284ad0006 0x1042047c0630346 0x1f841138d770092 0x340d18003044a) (w 0x96c2cf808f0bea 0x12c0318453150a 0x23fc02c408f895a 0x21cc11287e1044e))) (q (q (w 0x114c0d1808f0846 0xc05a8063150a 0x283a02cc4ad0096 0x65c5f981111156) (w 0x1974113822511fe 0xc05a8ae90fc2 0x12c43981a3095a 0x12c001840500b2)) (q (w 0x12e2568793095a 0x166326866d0431 0x2ec40bc86250edd 0x12c43c7840b00b2) (w 0x3b428081a515d2 0x6c40d1825b016a 0xc3c383030a02 0x12e256804b0c6e)))) (q (q (q (w 0x1ca202cc2270f0d 0x1f4c2418477114a 0x65665f8616811f 0x14040e388d10345) (w 0x12c2d2842109f6 0x83c1dd83688097 0x5444df805b044e 0x1d5a02dc63518b6)) (q (w 0x6c63a187451126 0x1ab20dec895011d 0x27fc045867b0a96 0x1eca205c9010bbe) (w 0x177c20587a31126 0x89c4a881b1037a 0x1e8a0dec32d119e 0x120c4f9440b8282))) (q (q (w 0x10464a885df13fe 0x193448689b10ea1 0x1524208808f02f2 0x21c04d83bb06d2) (w 0x1dc4df81bd00da 0x71c0d18503000e 0x23aa036c50109f6 0x120c35883330cce)) (q (w 0x5e42ed864d0cf6 0x143c271808f012e 0x54c3d5407791b6 0x25c1c581410906) (w 0x143c03b85df13fe 0x1b4006409b91b6 0x169c1e08637135a 0xb9c2d0805b11b6))))) (q (q (q (q (w 0x68c28780b5150a 0x108428084fb038e 0x2ba402585a507a6 0x102a036c4b1095a) (w 0x1b43c380770136 0x13ec2d085a70782 0x12b402585a50842 0x81c6bc406d8962)) (q (w 0x2d454282e700da 0x140427d81c70346 0x1de2036c5a50842 0xb3c1ad81eb149a) (w 0x1de1058d790ac2 0x15cc37e83870d29 0x121c365890d128e 0x1f8c677835308f6))) (q (q (w 0x1f940a080770a12 0x1b43e387a70fd2 0x143c173834700b6 0x12c42c38a8511b6) (w 0x138c05a8ae9095a 0x169c1e983c10096 0x71c0d185030b42 0x1694210850109f6)) (q (w 0x1b60a08c9e80b7 0x25404b813b17cd 0x216c036847b0a6a 0x237c44e873117c2) (w 0x185c2a489b10e02 0x1e3c1998cb90f32 0xf0425887930f2e 0x71c0d182010a06)))) (q (q (q (w 0x12b421084fb0a02 0x68c02d862115ae 0x108427d8501038e 0x1e8a02dcae90b4a) (w 0x2cda036c7c70bde 0x180203bc05b0096 0x13ea04dc41d09ee 0x1a0c3ad415382ca)) (q (w 0x6f620287870f26 0x8060a0866910cd 0x4a40de8d1f0c2d 0x16cc0d1851303a2) (w 0x2a7c173856709fa 0x73c2b381a283a3 0x1404173841d03a2 0x12b42588a9f09fa))) (q (q (w 0x36406980b515d2 0x167c02d804b153a 0x29f441441cf80ee 0x7e41cb81bc83a3) (w 0x6f60ce81af0006 0x6f40d185670cfd 0x12c42d981cf03a2 0x167c05a8ae9095a)) (q (w 0x1dc54e80d90016 0xd4a0dec05b0096 0x1eac3d68771026a 0xa620e7c7a30f62) (w 0x24b20e8c1b5044a 0x73c0a08a2711ea 0x1f40b742cf921e 0x74456e82cf06a7)))))) (q (q (q (q (q (w 0x9ec57484ad0962 0xe1e0f5839683a3 0x26c1c3822903a1 0x107425881b509ee) (w 0x24dc11380a68137 0x24540e741b58962 0xd4c25684b1121e 0x6d657481b50f0e)) (q (w 0x143c0da8207072d 0xb9c0a9809b09fa 0x283c0318a850346 0x2a6c06980d9037a) (w 0x169c54e80090016 0x16c12880770b3e 0x12e05a84b10096 0x1494170820f13c5))) (q (q (w 0x2434384405b833a 0x30f436986d911be 0x2154238817880c7 0x15042a489b10e1a) (w 0x16c6434077865a 0x177a02dc04b0962 0xe2c03b89e50906 0x1e6203bc7990f26)) (q (w 0x331403b879300c6 0x2c040774063895a 0x50440d40779aee 0x1e9c3a5809b8576) (w 0x5fc3e387e910fe 0x1eb416287bc82a7 0xd6c2a041b58ffe 0x8b45eb41bd86ce)))) (q (q (q (w 0x2b2c5e581eb0346 0x2f7a0e8c4b10c02 0x7460e883879832 0x15d43cc84e9022d) (w 0x6f454e8ba1108e 0x1064031819912a2 0x33143c984291596 0x8b41c386011106)) (q (w 0x2ba45ef8929119e 0x12c439d81d1095a 0x3842d240638096 0x21243c6411787a6) (w 0x74c13d8293198a 0x250a0e8c19d1936 0x72c36f80310ce2 0x5bc48784bb0386))) (q (q (w 0x96c41f82a901da 0x107c20e85a513ba 0x74430084290832 0x194c0e981bd0f26) (w 0x2ba4258819d1936 0x1e1c2568003016a 0x238461e41d180c6 0x31ec1c3ccc517c2)) (q (w 0x5bc48787990f26 0x24f4196805f01da 0x24a45ce85470016 0x18c001878703a2) (w 0x12c405a8ae900b6 0x243c43b405b895a 0x1e4c32981bd02de 0xc0f782a901da))))) (q (q (q (q (w 0xf4c557873b173a 0x1734507886f18a6 0x2ba4258805b0c42 0x16e256804b016a) (w 0x1b4c3038af30fd1 0x18e324880f1176 0x33cc487883b0979 0xdfc0188cc501e2)) (q (w 0xcac49180a90332 0xbfc30087930086 0x8fc1738acb007a 0x12c574800901da) (w 0x2d43c384ad0006 0x278c2ad81a30a3a 0x6f6258805b0caa 0x7461e9825b0b49))) (q (q (w 0x1b7c018867101fd 0x10c19d80a917a2 0xbfc20c84230f26 0x6f41738a0f007a) (w 0x7e40e981d1001a 0x156c0d180b5173a 0xc258865513c6 0xf602d8787095a)) (q (w 0x2f4430688f50401 0x8fc0218a930f1a 0x2a741e084190842 0x278c2ad81a315d2) (w 0x16c32a82e70f0e 0x2d400580ed0962 0x7dc0e984ad0006 0xabc12e40ff807a)))) (q (q (q (w 0x5044f241bd8c42 0xacc662816b0c1a 0x6f411f8cab0332 0x10c5e8804706fe) (w 0x2ba41e084190842 0x2c076893d0f0e 0xb9c28f84ad0006 0x278c2ad81a3016a)) (q (w 0xcb402d84b10caa 0xf400380ff0a8e 0x283c5658aea807b 0x2d4173851f007a) (w 0x19544f1855b0346 0x68c11784b100b6 0x16c32a89e30ab6 0x34743e6403d8962))) (q (q (w 0x5d43e387cb0fa6 0x6d43f24047812e 0x3fe195885280b7 0x88a0bac06102a1) (w 0x10520dac93703d2 0x1f4c3d887fb0666 0x1eac16287ba837b 0x7e6316879883d3)) (q (w 0x1f0c2418b3b0f65 0x1f744a881f90f7a 0x166c28185ff04f6 0xeec56584270656) (w 0xcaa0fcc4b1095a 0x7e450785230832 0xaac1dd836905ce 0x89c114820d041e)))))))) (q (q (q (q (q (q (w 0x12b4258822503ce 0xeec07f41f995d2 0x3fe106820f044e 0x2ba425684b10452) (w 0x243452b863a8403 0x1e5c36986d9113a 0xaa625e87990f1e 0xbfe36c890d1659)) (q (w 0x22c0de848f05bd 0x102c047439787ba 0xaa417f84bf072e 0x1dc0a989510362) (w 0xff40858a130256 0xf042d3803d0962 0x17740048a9d0832 0xc2c05a8c530b9a))) (q (q (w 0x243c15442ff895a 0x3b43c9816f12a2 0x2824106822705fe 0x140c31a8ae9095a) (w 0x106410085f5044a 0x314c2e68009153a 0x12c4003834503f2 0xf40158021005e)) (q (w 0x12c0db81b9016a 0x120c0de41f9833a 0x6dc11481f8837b 0x1e1a0fcc19d0096) (w 0x21c5e88201836a 0xbfc0de811e85ff 0xaa208fc7930476 0x12c43c9811f182e)))) (q (q (q (w 0x140c0fc803d095a 0x3645838164823f 0xf042d28a9d0012 0x173402584b1023e) (w 0x18ea08fc0b518a6 0x5961a9890f14f6 0x8e415f819902d5 0x5943cc823b05fe)) (q (w 0x1b4c36a889d1176 0x114c3c984bf0f2e 0x12b425884291596 0x169c0fc803d15d2) (w 0x34c05a8c530b9a 0x59654e8a9b0b4a 0x1b4c0bc846f1879 0xdd435a88df10aa))) (q (q (w 0x12c411b82ff198a 0xa643cc84ad0f26 0x5fc05342a9833a 0x2b7409281b5059e) (w 0xc6437682a90006 0x9ec17082e9063e 0x59430080e1084e 0x34c004800b01b2)) (q (w 0xf042d28a9d04a2 0xf402584ad0962 0x314c2e685a703f2 0x2a7206cc11f016a) (w 0x7421080a70016 0x4740bf83bb0656 0x5d200ec4ad0962 0x1941a240e19536))))) (q (q (q (q (w 0xda461883ba80cb 0x12c4170807d022e 0x3fa08bcae9095a 0x4640718a9d0842) (w 0x45c173801d02d6 0x83c229804b15d2 0xc0da806501c2 0x12c401e81f9095a)) (q (w 0x2d462985cd0bea 0x50447a819a803b 0xb3c252878d04a2 0x9ec14a801d121e) (w 0x314c2e685a70962 0xc0da8087016a 0x7601e81f9095a 0x22ec369860b1009))) (q (q (w 0x18e324880f00c6 0x13ac04380470401 0x73c51388f500c6 0xbfc15f4047921e) (w 0x12c402380638476 0x169c0fc803d095a 0x233c5cf404798a6 0x11c03181cf0282)) (q (w 0xf425684b1121e 0x11e62985a703f2 0x33143c98cb1070d 0xbfc11c84ad0f32) (w 0x7e411b84b1007a 0xe3406c81bc80c7 0x18c662879316a2 0x8dc258803d05fe)))) (q (q (q (w 0x29a031c4ad03f2 0x3b4032c0090016 0x1692053c19902d6 0x30bc1e9816f01a6) (w 0x3845748079013e 0x220c4a8811e81b3 0x8a40b6801d02a6 0x29c62985cd041a)) (q (w 0x7e40da80e101b2 0x2d40238063007a 0x7625884ad15d2 0x29e07680d31601) (w 0x6640b58a9b0299 0x29c031804715d2 0x2d4256801d0006 0x47c1c5808e81a7))) (q (q (w 0x106421f87930f32 0x4bc54d8a9d0782 0x169c0ce803d0962 0x12b400e800300c6) (w 0x2d462985cd0476 0x34c03c816f01a6 0x11c00e8003014e 0x7605a8ae9095a)) (q (w 0x275c15740479b0e 0xb242f0814480c7 0x331465889e4811f 0x1e1c0f3822281a7) (w 0x1e1a06cc08717a2 0x34c06c822718f6 0x8dc1e68a8681a7 0x1e6411d874081c3)))))) (q (q (q (q (w 0x12b43c9838d0716 0x4bc06984b10f1e 0x7e401e84b1008e 0x56c42e401d803a) (w 0xe1c1208798808f 0x1e7c04b83330906 0x1e1c258878f0f2e 0xf400e81a3045a)) (q (w 0x1d04585879e803b 0x202c3a040d38f1e 0x1e5a07fc78f0f3e 0xf4258801d01a6) (w 0x252200ec4ad0f26 0x8bc3c3878b129a 0x1e3c43789cb0dea 0x68c2588ae90f2e))) (q (q (w 0x12c00e8c530b66 0xf600e8ae91972 0x17b2069c2d70f19 0x1cd44158841102e) (w 0x1c041c58c3e822f 0x2ba43c9886f107a 0x12c25685b30f32 0x1e3c00e803d18a6)) (q (w 0x1214065403d8962 0x1e644288c3e8197 0x4664378b1b12a2 0x1e5441e87010375) (w 0x1e3c3ce879910de 0x12b43c9804b0962 0x47e32a8a54823b 0x12c400e803d023a)))) (q (q (q (w 0xf600e803d1792 0x7408ecae91a71 0x54e5748614828b 0x1844dd4165803a) (w 0x65a030c2b30296 0xe40188125013e 0x1840f8800d035a 0xf40e880b500ee)) (q (w 0x5942cd84210846 0x5e2030c4ad0006 0xe40978031010e 0x18414282ad035a) (w 0x10842118863117a 0x166c01e84ad0006 0xa44007406182ca 0x166c01e81d100c2))) (q (q (w 0x744007406182ca 0x1b443de416f807a 0x1ecc3dc87c10ebe 0x21243c7419b8f6e) (w 0x1fe20ddc8570336 0x45c47387d1193e 0x5544e587930f32 0x215c43781bb0f0e)) (w 0x22f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,864759855918538810),(1,15033811097),(2,2140056527769685803014),(7,102816283852946),(8,1121528813870317752),(9,41377170878458386737659304094605213784),(10,1657386792527667271),(12,238048629874702),(14,1135040711928504500),(17,4381532852081158947886562408562823),(26,139104396075228),(30,1094498968694898868),(33,72845750544066088493457553),(35,73449143412090745748889734),(37,1094501718212403380),(40,76171477229690779526430770),(43,76473745654660274002067534),(44,11611021358),(45,623995230898819314534237208590),(46,990911227583766667),(48,4929185147875040214403595772305526),(49,869297544500609178),(50,113259563843727),(54,73450508610777530451476545),(55,64877696311321),(56,1094504467595583563),(59,606664069832274635219849674901),(66,1116976278458261527),(68,25841342005265),(71,343045836670645431635831169204340744790045),(73,842266599142613106),(76,23575750664013640577925126),(77,562993388493168657),(78,9335110965419515945117),(80,113809252556943),(83,73450582438300519278772373),(84,113261375783055),(85,14362542231),(86,9334966834837874622625),(87,1067482319538315442),(90,1094498968695120052),(91,8707854107422428897417),(96,990906827523915921),(98,106394622792125097779667036),(101,64877696081949),(103,534854176828936409132123234440),(105,21476409400),(108,7600900826617550602255),(110,98416760938639),(112,8855446074959766855761),(126,3172948079714691530758),(127,1135020365459669089),(130,134156727574675),(131,76473487400253687496032457),(134,703177749821813142582290751511),(135,131953543463056),(136,7933050312382290796692),(137,133605495595214),(138,53332488675387),(139,185597556991182042798884864020547277699854552378195994),(140,42041865998560410303953650399472492641),(142,139104933011671),(143,9335137998015013961908),(144,1139544312495554741),(152,9298276029016866472033),(156,213858971246598),(158,837748700830187535),(161,1277979),(162,1121529913046393012),(164,626470204061664447322737991846),(166,8117405149934226931858),(167,481935742965506074),(169,139104597467351),(170,8670987641421523443881),(171,136351925075995),(172,76473708765688922161709228),(175,1121528812863299737),(177,37388756585692602962602792232005255304),(178,1099011914909540532),(179,9335174031211019157673),(180,66498779112442267255906444),(183,8966135551548208857244),(186,102264984453263),(202,1139531664554606765),(205,5030631862445970944704155878948920),(211,9187451429043555442842),(212,72544183261996334654947407),(213,133053457735850),(216,76169411023194644512636944),(218,8633913992245639692430),(223,136902150955161),(232,1094498968694907027),(234,563013182521270351),(235,1085496717980688557),(236,1094477525533655194),(238,3416435),(239,11585037196439035527179),(240,1585399025263820892),(242,134156727894237),(244,601709588337529731969444487182),(250,614092315158176105130213417135),(253,53331682893838),(258,9335151513212546629803),(261,1094503917571096749),(266,9298086840439994327101),(269,355820108448448529),(291,25841342038030),(292,1080994214375129232),(293,131954281660560),(294,1360200346827612202),(300,16643973235),(303,1139547061408858291),(307,1058458625931436205),(308,12322933991431280402446),(309,932341341542989959),(318,6899915548465623064591),(320,13651153631026661179442),(321,136355683942519),(322,1094477525533565062),(323,2361439975203838165016),(324,463919145969901590),(328,106114214764697),(334,1116998822540869784),(336,15385679000909203865659),(346,9298275989428407902297),(347,104576326562176978068389894),(350,166031557779498),(352,4612167947022185611293),(353,1058470169796796589),(354,8965680623106939904014),(364,9335174030111171772494),(366,64878770192464),(367,36271058496239748084465688),(378,64877696229402),(379,30830781564451929039388678),(381,7674777890850203615367),(388,102815948316811),(395,1062978719844016334),(402,75264598406561666725937320),(411,9003105611887832391855),(412,1121529912375025817),(413,106394770402106484475428961),(414,1058470171138973835),(415,128656887890123),(420,68725987008571),(421,11807051246234491912304),(423,12483526683),(424,1117024663345487984),(430,7895724436335620603946),(434,1504246261309030447),(439,7018560560292899092699414251388950),(443,63228093325338),(448,193520556695629),(456,11745468432),(457,1747449987371507729),(461,132505379938511),(462,75264598474125007253766312),(463,13651108587333000814642),(464,139101979648157),(465,8892389117548709028049),(467,10470252679),(468,76473745672679621185970321),(473,481941790816600143),(475,9335174031211086225629),(478,134702725243019),(482,8855491110951476633678),(495,172627352576042),(496,1139534415615697111),(497,37481165033591828967596120),(498,9334561461386609172536),(500,121510397894811),(504,139102986338472),(506,229253677924378),(513,886400735277397600363675836439),(514,127008761045161),(518,1121524965713928361),(533,9335174031210549403860),(539,136349643120727),(540,45084943278102),(541,1837521980254421017),(542,136902151151776),(543,9187523502581048737944),(545,123160135016604),(547,119311441690777),(548,175938504687681),(552,1121529912375287977),(555,123709622419609),(563,1117015867454570648),(564,517962341498183702),(566,510091144433862215064691474567),(592,8966176093294126833865),(594,70729761343769473827946510),(595,175938505015448),(596,138553499295900),(597,1585329197751664657),(602,104581381609634146198454364),(604,4361114253053664262018694674227336),(608,4169428079254035374094),(620,103367511526622777727115286),(627,856730677998548973067457716295),(629,157242646298638),(630,100953940049993599566864398),(631,4169446099150103339037),(632,108203214805083494590242854),(642,157242646298646),(645,7627077364375673550625158113984584),(646,36271648864101102483046444),(652,1843286),(653,531488535422451799),(656,5132066197314019215469570044534936),(659,9150670557827942711496),(663,7600896313668852375574),(665,94011398504462),(667,25841342005262),(678,279807396055062014498382626822),(682,1094503914617938054),(702,157235464552465),(709,114860719424487788795879453),(713,1695830),(715,1058470169796796572),(726,8633513126243366199325),(727,85771570864144),(728,106115020095641),(736,1139547611030438069),(739,531486884946968655),(744,19194413070),(748,614091710400100364491519549608),(749,50583038017550),(751,138550948364315),(753,15436791927),(754,562985691509096462),(755,119304931254364),(756,9150639005139001606187),(759,1094443435437858875),(764,37783101309056862776950863),(773,7708187235346473669495804486451260),(780,3473526),(781,213856219643910),(782,35738087563278),(783,1121528813870252205),(784,9298276039463032750258),(785,213308745809960),(787,222652312666118),(788,224851335921670),(789,1040455772629491847),(791,8966171588593578360978),(792,3547451),(793,66800826086393288456257672),(794,12483518599),(795,1040455773166362759),(796,531486884946960457),(798,3481873),(799,508965587066789905),(800,15436013655),(801,21476352065),(802,3547421),(803,133056343752823),(807,7919058958),(808,2351222),(809,76171182131347189663367340),(811,3539062),(812,220455571390504),(813,3187043),(814,102816082608267),(815,1914089222441812010),(817,1035930730377601158),(821,9150593986187239162008),(822,3481903),(823,481935742965334030),(824,3547439),(826,136904834941030),(827,1058470171071963306),(828,193522435891288),(829,1135035756072149085),(830,106114617417881),(832,129206643695786),(834,8117337594290481823883),(835,15906717905),(840,3547457),(841,3187015),(844,3285347),(845,106115288629401),(846,222656742391880),(847,224306009833544),(848,3285353),(849,131957099831405),(850,1523739),(851,76171182140351087295832212),(852,614090803668729545689150488646),(853,76171182126832591563522095),(854,4169450593403881996302),(855,8302025739450220544153),(856,3481935),(857,3514703),(859,8302025739450220486801),(860,117657878806671),(861,1099011914909302969),(862,3514711),(864,15772237997),(865,194069976924186),(866,2842945),(867,2842911),(870,3514715),(875,7637740269920173834383),(877,3023201),(878,105561505374237),(880,531484136838914090),(881,623996740284882100784003252284),(884,3449191),(888,8265069165717538734161),(889,869289297358069913),(890,3416427),(891,136903694753961),(894,13356005721448725102671),(898,1697919189174255696),(899,16980344949),(901,1121523314097250473),(903,455616342022563348727372857480),(904,3449203),(906,1441187618846343197),(907,64875548606520),(909,563014832191529040),(910,7084252354570109820987),(912,8375303745207303528490),(915,16174817460),(919,27649384508),(920,3383659),(922,3440758),(923,76473708761179823500034248),(924,517970587902730319),(931,8966176092743968186543),(932,4612217506962676211804),(935,1121528812057993369),(937,1558308698827866138),(942,1139547610761855157),(945,9150621011629736509529),(964,1121529913448865973),(978,963872585039691799),(996,9298280542513239957673),(1004,1099011915513651410),(1005,74962367014719950362878150),(1008,842272097640358027),(1015,864776896872423488),(1024,9335174030110903369933),(1027,1139547609687752872),(1028,136354878636151),(1030,13208413754460270772294),(1031,3383583),(1032,1139539912166957229),(1034,1135044011537080521),(1035,69518842983037269615321177),(1036,702640713217318928),(1038,9150666047626010296409),(1039,19193618454),(1040,1288165845353037846),(1041,83571004678233),(1043,136347026006119),(1044,1139543211641569480),(1045,3449209),(1046,1094503917638443206),(1047,1558304301452484637),(1048,3383599),(1049,436897547735482390),(1050,36574359997414816984203320),(1051,133053457834154),(1052,9150593984532132405340),(1054,3383414),(1055,8966176068551625236614),(1056,545000433883217976),(1057,64877696352336),(1058,2891894),(1059,64877696319568),(1060,355820108448653354),(1061,9150666051479267770566),(1062,119311240405195),(1063,436897547869970461),(1066,3547423),(1067,136352327991353),(1068,1058448728514674830),(1069,190222692925451),(1071,8560262142083443261511),(1072,1080949679992873053),(1073,3506294),(1074,128658296430691),(1075,19193618446),(1076,16643973207),(1077,16644751479),(1078,128654538793098),(1079,16644882551),(1080,58827831894030),(1081,1094477525801844870),(1082,9298276040561604960416),(1084,9003105611338009231545),(1085,7919329294),(1086,562985691508981786),(1088,1139543212648366288),(1090,1139547611231568050),(1091,1139543212648317130),(1093,4612208489316651565116),(1094,869296444989079705),(1095,3514721),(1096,8560329705974331482318),(1098,360331405865205777),(1099,436899746691629073),(1100,563013731605815356),(1101,102814874558598),(1102,3383643),(1103,8302007725051442626717),(1104,9335147005214604402909),(1105,1094443436847095837),(1106,3121499),(1108,139103322218696),(1109,16980345005),(1110,3449175),(1111,100949475365900790123339790),(1112,1135043459901522039),(1114,123709622001783),(1115,136354475982937),(1116,2892119),(1117,3416445),(1118,3514655),(1119,1121530462063755417),(1120,15436013683),(1121,123708011643037),(1122,1843278),(1123,106114953109672),(1124,213310893555784),(1125,1117010367815278650),(1126,1139547611231617208),(1127,12953485487),(1129,12550815883),(1130,15237573616967099367503),(1131,194068164861981),(1132,1062978718233223343),(1135,3383631),(1137,15827837887833084313622),(1138,9298167937122211668057),(1139,3416411),(1140,1094503917571162290),(1142,1139547611231748312),(1143,9335174031760439386296),(1144,360331405596770321),(1145,846824135369320540142844895254),(1146,1134992872366907451),(1147,7919378492),(1148,68727396114461),(1150,9297807593624872656977),(1151,116560246309013),(1152,436899746692022289),(1153,864759855918538781),(1155,481938492617252881),(1157,7919026190),(1158,3481969),(1159,138553498763357),(1160,1135039063399211180),(1161,1080987070167130256),(1163,1062238995113066032879649374222),(1164,139103321825437),(1165,133053457793194),(1166,4169450606595873783822),(1168,136352328261805),(1171,102816753819802),(1172,12080996520),(1173,1121530463808970936),(1175,886434588447054839993682411584),(1176,531488535422320690),(1177,508950193568702481),(1178,128655344099466),(1179,8633913992245169733770),(1180,531488535422361650),(1181,9298280542513307295960),(1184,1139544862318485724),(1186,1117027414004408500),(1187,3481963),(1189,133605831123122),(1190,16980344941),(1192,1080977169931051089),(1193,995394484165582994),(1195,1085494518957596873),(1196,1657393389933256784),(1197,66800678634040638034854036),(1198,1080969475833266320),(1199,136904298930380),(1200,8707727987383154073664),(1201,9298280542513307254996),(1202,4612217506962676211772),(1203,1035952721415782575),(1204,9187577558973267247304),(1205,136903694680233),(1206,1094498968627798197),(1207,138554573168849),(1208,12416614572),(1209,132506252378321),(1210,123709286916241),(1211,1139543212648243404),(1212,977398780709625990),(1213,436899747295928380),(1214,1585329197751697425),(1215,1121530462063894697),(1216,136905573990569),(1217,11678121999),(1218,10588962571449663111190),(1219,53332219764758),(1220,157236001456153),(1221,50582501416982),(1222,563016481593032760),(1223,64877696352344),(1224,64877360726042),(1225,531483586076491855),(1226,3099408829990284967942),(1227,1441220604597829661),(1228,1139547607473266861),(1229,1585329197751664719),(1230,1558298802350678045),(1232,106115221397657),(1233,1040445325121503367),(1234,3210107309380807507974),(1235,226507516026905),(1236,1558304301116940317),(1237,3948044635120364806186),(1239,134702725243050),(1241,436897547735482382),(1242,436897547668373521),(1243,157234122432534),(1244,1558314197057093658),(1246,436899747296067610),(1247,1040455772025503878),(1248,2744438),(1249,3579064711052628934726),(1250,9003105604190109917365),(1251,623993417178057513059625566343),(1252,12766200854577230307354),(1253,3407990),(1254,8670987639222433071242),(1255,563014831117631517),(1256,68727396376664),(1257,12766236898773518966810),(1258,1837521980254511180),(1259,106114953076896),(1260,1589839395724034140),(1261,1067482319471329453),(1263,6936876264897720742038662235111430),(1264,58829174169647),(1265,1062978719843991756),(1266,360331405865205774),(1267,123708011643033),(1268,932356183070220359),(1269,69520909405732027682111622),(1270,1013416030574543001),(1271,1121523315976634537),(1272,101716839465128),(1274,73450914556265487358607560),(1275,8560329705974331457736),(1276,1117024664487215270),(1277,1121530463808970968),(1278,1139547611231781084),(1279,131953878499355),(1280,129758143275051),(1282,8855446081008154804368),(1285,114857140314784724117061689),(1286,190221686227003),(1287,9298276039463033012434),(1288,8560329690578484002950),(1290,508963939007791184),(1291,8117382642381584810124),(1293,68727396376656),(1294,224855966539786),(1295,13873000948671133417560),(1296,1121528814205984976),(1297,157235464585233),(1298,1842129483595890698),(1301,1139543212648169641),(1303,2842742),(1304,1558314197728223261),(1305,1058448728514699406),(1307,1099011914909532372),(1308,1139543761397178538),(1309,134702725242923),(1310,34457559077345613054541847),(1311,157236001480729),(1312,76171182131347189864710316),(1313,139104395952333),(1314,9187573055923462873301),(1315,1085495618804547756),(1316,7919058966),(1317,623994323983120669882763231311),(1319,50583038017558),(1320,76171292834334579537576138),(1321,26297235985448174767718406),(1323,111225787599529900205940815),(1324,30830486416546749686562822),(1325,64877696319517),(1326,1139547609688015048),(1327,75264524642109967228846280),(1328,190223900885021),(1329,12550619187),(1330,12549775387),(1331,66498742309027761852973196),(1332,1062978719844114638),(1333,72544182757557987654713358),(1334,7919329302),(1336,139103053611165),(1338,28723585139),(1340,8855446047466539646998),(1341,14020088509751939129436),(1343,1842015679511912458),(1345,190229672329242),(1346,1121523315976626377),(1348,1080987069696835665),(1349,139102986346675),(1350,76171477315286115515269330),(1351,1094504467595583690),(1352,1139544311555645621),(1353,4543804506497560867060990052827280),(1354,1121530462734844057),(1356,134702188298408),(1357,133605830647955),(1358,1094498968359354514),(1359,127008761258150),(1360,25390357139784014084825094),(1362,968390481809039495),(1363,436899746758737942),(1364,1117015867454570701),(1365,1099011914909311157),(1366,102816082534539),(1368,118207768879242),(1369,68727396114491),(1370,1044962122310992040),(1372,76171182131347189529133243),(1373,129205167038618),(1374,9298244509318174605513),(1375,64875548598301),(1376,9335043359743427674168),(1377,1292591922296774670),(1378,136905573728345),(1379,1711436585662947388),(1380,1085496717980852429),(1381,136903762043084),(1382,1121523315976560841),(1383,136903761952921),(1384,102816485367922),(1385,623997044361407791259610415304),(1386,9298280542513911234761),(1387,139103993299117),(1388,1121498024121827481),(1389,1139541013624946888),(1390,1121523865061171353),(1391,1441220604597854264),(1392,175930249584699),(1393,139104932823221),(1395,531488535422451794),(1396,16309264599),(1398,136905372663977),(1400,864786797443743888),(1402,70729023424472431063023751),(1403,9335137998015416770772),(1406,1121529911972421813),(1407,139104933011692),(1409,76473745663681218024734920),(1410,1058462474557808840),(1412,481929145895567374),(1413,563008783803605009),(1414,6937391257021560563716393039151176),(1415,139103993299149),(1416,1139539913106686152),(1417,14020088512500852293692),(1420,13208765037980051890274),(1424,112160656171146),(1425,1121529913046376658),(1428,1099011913835520147),(1430,1657456618093281384),(1431,1121528813870399662),(1433,134702590951592),(1434,1121523315305160857),(1436,8634121186418619629703),(1437,508963939007823951),(1439,1540294300385599510),(1440,1540294300385599558),(1443,1139547609419415733),(1445,139104530170037),(1446,2974031),(1448,1134986277444886544),(1449,1121523315305357481),(1450,16980541613),(1451,8486344543253510054022),(1452,106114953052305),(1453,12953485457),(1455,1558296054108479517),(1456,74962367014719950362837190),(1457,134155586912370),(1458,11142878382632477253646),(1459,134154512908402),(1461,102816082649194),(1462,136349642924089),(1463,1058448728716075162),(1464,1094503917571096746),(1468,8966176092742961545362),(1469,27179311110),(1470,123709890822301),(1471,534854175943384603354314457224),(1473,129205167055002),(1474,1094503917571219669),(1475,132503232176296),(1476,119311374639250),(1477,71032915207958055708082318),(1478,1035924132972314758),(1479,124259378307186),(1480,32039412254177976394047494),(1481,99517816004722),(1483,114912791191690),(1484,16376365180),(1485,133603213615274),(1486,1058470171071824010),(1488,990879889489027212),(1489,15637995687),(1490,1121529913046163637),(1491,12550750355),(1492,1585335795895246865),(1493,226507784724560),(1494,1761376),(1496,19193372686),(1497,175926223003677),(1499,1040450824424702118),(1500,65289336892081614470955143),(1501,157243988377626),(1503,128655343083563),(1505,9664323599),(1506,127008760782983),(1507,1121528814205796553),(1508,1139547611231772898),(1509,129207784546474),(1511,1121530463943221474),(1512,113259361722383),(1513,1657386792259280913),(1514,64876488024086),(1515,13825605647),(1516,190221686292539),(1517,1585335794821431325),(1518,1085496717980573866),(1519,1135039063265132714),(1522,436899746759131162),(1525,16979435613),(1528,4381495701185263034733794614706310),(1530,73450914551752541345202310),(1531,1094503917571063974),(1532,1094503917638443174),(1533,121510397894802),(1534,1139539913509134509),(1535,1139539913509036205),(1536,102816082665626),(1537,102816753819818),(1538,1288135606031474747),(1539,9150287705671201398812),(1541,10469777501),(1543,1504261104783188038),(1544,1504261104783187982),(1545,98967791927441),(1546,8633886970647539433488),(1547,16912228445),(1549,1139544862251368620),(1550,76473561182699992212930731),(1551,76473413397078220452782240),(1553,124258908258418),(1554,1058470170803527855),(1556,102816350888050),(1558,123709286932626),(1561,130304208887976),(1562,16174710959),(1563,139104932954293),(1564,1085496717980590253),(1565,9187577558973266985127),(1566,1585329197751697487),(1567,1657463765858132048),(1569,139104597450987),(1570,1558304301116940314),(1572,1094503917571219657),(1574,7896161342680993431751),(1575,1044962122310992039),(1576,102266662445191),(1578,1139547611231772903),(1580,1121524415823773900),(1582,1117024664621293736),(1583,1080981022584717456),(1584,1135035757279961163),(1585,1855545176132223056),(1586,76472675432724834878128272),(1587,136904298733721),(1588,102816485163155),(1589,136902150979737),(1590,1103511113872875695),(1591,131955220553809),(1594,9187582063122851659957),(1595,1062978720179241074),(1597,13824811023),(1599,1058473471284658290),(1601,1008925627905581208),(1602,106115020071065),(1603,15637840044),(1604,9187573052624927580329),(1606,7600761199081552486428),(1607,130305752514731),(1613,9298240006267967209642),(1614,9150639029324163661929),(1617,9298244509318241714317),(1618,1135012665723953216),(1620,12550594707),(1621,1121529913650340019),(1623,8265136729060617158800),(1625,70729835225346106966786186),(1626,102815746875531),(1628,139104395952301),(1629,13651122103080490647639),(1632,14905532195049333653533),(1634,1761358),(1636,136347831410803),(1637,136355683213429),(1638,111612980969628),(1639,136353804386393),(1640,7453326875124634099821),(1641,113643491687329515422146616),(1643,1841985993033531402),(1644,8670811983992216232071),(1645,136903225057464),(1648,563016481593065532),(1652,102816082665619),(1653,139104932995265),(1654,1139547611231748280),(1656,481935742965604374),(1657,66498447125093785481150608),(1659,14362542103),(1660,1504330932227276814),(1671,136901614207129),(1672,12322888959833724805134),(1674,157234122579985),(1675,12081029265),(1680,70729798237268071574225031),(1682,1094498968627724434),(1688,1121529912375124149),(1689,1558298802887548957),(1690,1121523864255791257),(1692,139104933011676),(1693,123708011618457),(1694,64876487852049),(1696,1860055372090916890),(1699,139104060121269),(1701,121503954509912),(1702,1139547611231355037),(1705,157235464855599),(1707,75264635291046463315312792),(1708,1135043453593067613),(1712,842271545871089778),(1716,102261091696727),(1718,27649384504),(1719,7919378488),(1720,119305401188449),(1723,134702188167317),(1724,1094503917571121322),(1725,1058458625931321514),(1726,16241320023),(1727,7919083534),(1728,102815948292142),(1729,123159665131676),(1731,12550774938),(1733,1558314198265159709),(1734,106394622792065170369339409),(1737,157235464757270),(1739,1288077327485755417),(1741,1139547609419391129),(1742,15906275496),(1744,85769826607192),(1749,9335174031210079502548),(1751,1053945129088696492),(1754,9335174031209408135340),(1760,202326246522960),(1763,4169450606599229636687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084366 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c17380431525 0x4bc30b8117033a 0x10e15581d3055a 0x1d8c40b870519a5) (w 0x72c2364117906a 0xa740c2822b0386 0x5bc469800d0086 0x12b44378061014e)) (q (w 0x7402580b515d2 0x51401e81d10962 0x169c21084230782 0x19da021c1650b36) (w 0xc1c170856b03ee 0x4bc3274061800e 0x1694439803c82cb 0xc080866302df))) (q (q (w 0xf4021804b095a 0x6f642487c68377 0x6f41f2881d14f1 0xcac0cd837f0182) (w 0x157412581d305ce 0x12c256811f0cee 0x2d4053803d0962 0x2ba400e86170f0e)) (q (w 0x66a053c14510ae 0xcac39b80c19ade 0x12b442b80a70d0e 0x51443784b1016a) (w 0x2ba400e86170096 0x8f45e8890a814f 0x51443784b1014e 0x7c21280f10096)))) (q (q (q (w 0xf40e881bb0206 0x302053c787039a 0x233c117810390ae 0x12c425681bb014e) (w 0x29e025814510de 0x30642b886f0181 0x12c4256822f119e 0x210208fc04b028a)) (q (w 0x215c3ad879d0882 0x20fa0ddc79310de 0x2d433b855d154a 0x7430b803d0962) (w 0x59415741bd95d2 0x1845e8886d02cb 0x6f40dd823f047a 0x12c408f87870c2e))) (q (q (w 0x67400e8ae9095a 0x21bc2cf85a70b4a 0x109c0258145007a 0x3702021c043014e) (w 0x20f4380879312a2 0x185c2a4822f045a 0xc025886f15d2 0x740a284ad0086)) (q (w 0xe9c33140438962 0x10640b740618296 0x1f9c2e387fc814f 0x48c13d88410fa2) (w 0x111c04f8563032e 0x29c01c81ad0062 0x107420f8429095a 0x185c0a2886f0b4e))))) (q (q (q (q (w 0x1dc2588ae9003a 0xabc0f880b50b3e 0x744021841900c2 0x59203bc03d0096) (w 0xc4043886f043e 0x2ab40538039035a 0x514025822b00ee 0xf4021841d083e)) (q (w 0xb84117856a80ef 0x12c40aa807708d6 0x51401e80b5095a 0x7430b8043033a) (w 0x11240cd407795d2 0x8f441888570d12 0xc404380a9042e 0x15ac33b81d3107e))) (q (q (w 0x70c3c38003033a 0x29c11f81ba814f 0xc23582e1064e 0x167c2d3861700ee) (w 0x106420f841d0b4a 0x2d457484ad0086 0xf4258801d0096 0x2ba400e83f1028a)) (q (w 0x3b40cc8170803b 0x12c44a88846807b 0x1d2c37888948087 0x2ee2025c7c70fca) (w 0x10a4011842702b6 0xf4080804b0086 0x1554196834105ca 0x834360829b0612)))) (q (q (q (w 0x8a41128061044e 0x16740d184ad0962 0x13740978ae904b6 0x40a011c86f003a) (w 0x10e256886f0962 0x8dc5e889e51989 0xb84293804301c2 0xcb40348b970682)) (q (w 0x4bc258820f0d82 0xc3c384ad055e 0x68c25684dd0046 0x53a011c2af003a) (w 0x1e7c3c787970906 0x4bc3c387930087 0x120c2fc4077855e 0x1e643cf878f0f2e))) (q (q (w 0x2d626d84d3014f 0x1f1c3f183330095 0x8a411380b50097 0x12c401184db00ee) (w 0x166430a81a3095a 0xabc0978ae9003a 0x2f9444a8b508047 0x19ec44b40778666)) (q (w 0x25443c78077182a 0x2d60d182270096 0xb944b484530079 0x184034834105c2) (w 0x83405a84db0d82 0x12c41128229044e 0x185412d81a3095a 0x4bc574801d0b32)))))) (q (q (q (q (q (w 0xf2030c023055e 0x14941ad8ccd0476 0x2b2c222844f1af6 0x12b414c85ff0bfa) (w 0x107c20e8030807b 0x8dc4b480a9009a 0x1a41a0800d05c2 0x12b400182af0962)) (q (w 0x6dc01e82390d82 0x8c12d81a309b6 0x166403084ad0006 0x318201ecae9003a) (w 0x5e44f2880f1756 0x1ffc2418a6a809b 0x1e3c04b804d0716 0x13625687930962))) (q (q (w 0x24ac054c2390531 0x1e1c01e84dd009a 0x4bc01180610006 0x18540d184ad055e) (w 0x8e574801d0b32 0x8a01ec0a70f25 0x2b1400940239252 0x8c0f782aa8027)) (q (w 0x79c155404d8346 0x29e4eb82aa80c3 0x12c403080430f0d 0x8c0ca82ad025e) (w 0x2eb40268ae90346 0x241c0a087aa8047 0x1d02021c741112e 0x120c44b804d846e)))) (q (q (q (w 0x1e4c3c5879f0282 0x68c258878f095a 0x68c57488ab0046 0x68c57488aa80c3) (w 0x1f4c03687b2816b 0x152c19986ac80db 0x22c02d81e901c3 0x40603689510362)) (q (w 0x12e3d381410095 0x4042ef80770ff5 0x89c036804b12a2 0xccc298404b8452) (w 0x12a03bc78f0f2e 0x8c0308003016a 0x12e25884ad0346 0x16c3c589330e81))) (q (q (w 0x1d2c4a881b080b7 0xcb4036805b0116 0x89c10786c10c2e 0x12c4001804b0452) (w 0x8c0d18ae9095a 0x120c44b404b80c2 0x1e2c0a0879f0e82 0x331205ac79300b7)) (q (w 0x12b4011879300b6 0x14c45a6837280b7 0x16e609805a8203 0x25c3c582c50f19) (w 0x1e1c3c9879f0f1e 0x18401184b100b6 0x2b5c26e405b895a 0x21c43cb406195d2))))) (q (q (q (q (w 0x1e1c081c0970f16 0x1e3c03084db023f 0x26d41c840618962 0x1e74220878b0282) (w 0x184258878f0eb6 0x16c00e81a31a72 0x1e4c57480230096 0x19442754023895a)) (q (w 0x16e22284508097 0x2b6a030c22d0045 0x16cc4fe805b12fe 0x1e3a0a2c02315d2) (w 0x21bc3c5887b0116 0x136c29d82ab0e82 0x51430a86170b32 0x18400e8ae90962))) (q (q (w 0x56e0978b82829f 0x120c16288970f16 0x1e3c3a087930116 0x12c40a7878d0f3e) (w 0xcea0a7c061095a 0x286c3cf4165908a 0x208c41a416f8f26 0x215c3c9886f0f3a)) (q (w 0x21bc0b789410b4e 0xc00e84db15d2 0x15120b7c14f095a 0xab4426812f0a66) (w 0x33142ac80b50b0a 0x18045e885991596 0x12c40e482410bfa 0x16c28e801d095a)))) (q (q (q (w 0x53c3c381450046 0x7342c2405b82de 0x21bc5ea8cc4816b 0x1ba458c842682df) (w 0x274439a84290ec6 0xf3c0b780f10f3e 0x147c43782e70f26 0x136c26985030a3a)) (q (w 0x12b40a780030f0e 0x2d42ac801d1456 0x5be011805b06fe 0x59643781650f25) (w 0x9040b28acb0c01 0x2d42ac816f0392 0x12c402d837f1456 0xc00e84db0046))) (q (q (w 0x78202dc4ad029e 0x1e4c24180190dbe 0x12b4258878d0f3e 0x5be04b8cc482cb) (w 0x514060416582ca 0x7426d84b102ca 0x12b40a780030f0e 0x40c3c7405b80b6)) (q (w 0x16c081c4b10183 0x1c2c20e8600829f 0x8b43a041658a2e 0x11040a089b5032b) (w 0x1e743c9875b0f16 0x1e1c0e481650f1e 0x8c25684b1029e 0x53e00e805b09ba))))))) (q (q (q (q (q (q (w 0x2c220cac08b0329 0x1e4c3cc87970716 0x1e3c0ca878b0282 0x12b4258814f0006) (w 0x1c3a0a7c05b0046 0x11c0cb4195832e 0x109420e812b0252 0x72c11684ff1672)) (q (w 0x6bc0a784ad039a 0x7402d84dd0046 0x1e5c46f8c0e808f 0x1fbc22486890f1e) (w 0x6a43e3419b8d52 0x2ce417482850336 0x6bc0a781cd09fe 0x74011805b09ba))) (q (q (w 0x12c42568a89008e 0x11e01181c900c2 0x8c02381c902c9 0x11e00e805b09ba) (w 0xe2c67c80190d69 0x12b43c9878d0962 0x11c3c3805b0f32 0x1f4a030c4b10f1e)) (q (w 0x5bc030414f8906 0x36ba023c0470f0e 0x5be30a80618b32 0x66e36f869101a5) (w 0x215c0cd833b0f25 0x90427f841d0022 0x144c25881c90386 0x12b4001816f095a)))) (q (q (q (w 0x11c1178ae9033a 0x8c02d801d09ba 0x11c11787870182 0x11e258805b0046) (w 0x8a02dc11f0f1d 0x28ca060c047047e 0x47e0bd8787010e 0x8c256822b0005)) (q (w 0x8ac023419b808e 0x25c02541a98046 0x12e43784b10f1e 0x9ec0bc811702ad) (w 0x2a245e881190ca2 0x169c2a487990f26 0xa7430a8617030a 0x66c57484b10096))) (q (q (w 0x51443780c1095a 0x11c3c3801d09b6 0x1664057404b8352 0x2ba402586150c2e) (w 0xccc080404b803a 0x2ba4115816e815f 0x12c0238023033a 0x8ac02d4101803a)) (q (w 0x8c258804b0202 0x40c3c3404b808e 0x16e02380230456 0xa4c2fe816500c1) (w 0x16c26e819d0a2e 0x16e00e8023008e 0x1cc425a86a300ed 0x243c06286d3113a))))) (q (q (q (q (w 0x1e5c46a879e80c3 0xcec3c786d30f32 0x16c030829d030a 0x30426984b10f26) (w 0x12b400e80470336 0x8f4544405b8096 0x8a030c4831086 0x2cea03bc047047a)) (q (w 0x22c134879509d2 0x1b4c46f80770e82 0x1843c78799187a 0x11c06084b10906) (w 0x16c26d84ad0046 0x1e4c025879f003a 0xdc25c401d895a 0xc574828502e2))) (q (q (w 0x5fc00e80e7095a 0x11e5748b988047 0x7402385bb0f3d 0x12e30280fe808f) (w 0x215410b8a3b09d5 0x25c06286df0ce2 0x6141218787121e 0x16e13a82db0462)) (q (w 0x24042a480710f2d 0x120c3a08607120e 0x12c36a886f1176 0x169c302805b0676) (w 0x1e5a025c78f0b6e 0x1e3c3b781f5105e 0x1b4c44e883d10de 0x8cc4878a89097a)))) (q (q (q (w 0x12c0018c850316 0x18145d684ad0962 0x9d416d85b7008e 0xa843c5404b803a) (w 0x168c0978a8280b7 0x30143c58257055a 0x1b7c3698855113a 0x1d6c24184410cf2)) (q (w 0x2aac3c540618f3a 0x22c3cb886709b6 0x20f443787411616 0xcec36f86d310aa) (w 0x1863c7860500c2 0x1d043c58d150f0d 0x1f32038c2430466 0x10c54483c50af6))) (q (q (w 0x14943ec8013030a 0x1b6442a890d00e2 0x67c24186790dbe 0x1e24281844f0852) (w 0x34c420c82db15fa 0x11c0258061051a 0x7425884ad175a 0x10e082800e8027)) (q (w 0xf6c51e406184ae 0x13ac0b982f508ee 0x218c36688bd0a0a 0x1c64e888430626) (w 0x243c5d6858707fa 0x12b464280610c0a 0x8cc3cc4077803a 0x22743698c3d0183)))))) (q (q (q (q (q (w 0x1dbc19b87971462 0x12c403b886f0f1e 0x11c302890f175a 0xc642828b117e) (w 0x7402584ad0026 0x12c46378bac8027 0x12e05b8446808f 0x9bc13681270246)) (q (w 0x26e41e0832d0b46 0x4d455380f114c2 0x1b4c44e801d15d2 0x15243b78bad097a) (w 0x1a44486834b0aee 0x11c25e86df0db2 0x243c0018235175a 0x1de25680130c0a))) (q (q (w 0x1ffc3d888d71879 0x1f4c3e1890f0f0a 0x2eb4258807702a6 0x12b400182350026) (w 0x21bc26d803c80ef 0x1e7c038803d89a6 0x4444878a0f00e3 0x16f413a82770b76)) (q (w 0x161c1fe80770b6e 0x8d45d6801d0962 0x12a03bc4ad0006 0x49c0918569068a) (w 0xef44d78ab103e6 0x12c413a82770b76 0x8d400e81a115d2 0x3a025c4ad0006)))) (q (q (q (w 0x3162d180b787a6 0x7403b82570096 0x1de12b80c48097 0x108c09440c5803a) (w 0x11c42140ff8832 0x11e30a803d121e 0x2eb457484b10b3e 0x243c0384101895a)) (q (w 0x3fc13786150b42 0x161c1fe88bf0202 0x2eb400e8ae90962 0x1aea038c0c5095a) (w 0x314038828f008e 0x2eb400e8ae90962 0x8543d94047895a 0x1b4c1a5860b0716))) (q (q (w 0x20f442188bb0d12 0x243c507803d1396 0x9d413b85bb01fe 0x11c2d385b70b7a) (w 0x12c411a804b017a 0xc0098bad003a 0x2afc3a1403d895a 0x210c1c68c8d0e8a)) (q (w 0x1dbc19b808e808f 0x11c3cf886f0f1a 0x4c5d684b100da 0x1dc023c4ad121e) (w 0xc00e8153117e 0x2262025c4ad007a 0x1e7c3c6876f0592 0x7402585a70b76))))) (q (q (q (q (w 0x11a025c013175a 0xa3c0a985a3016e 0xf4025827504da 0xf62568003003a) (w 0x10e12b82750085 0x1e343b782c91115 0xf4c59440478f3e 0x1b74603404b803a)) (q (w 0x11e3718047056a 0x265c3ce84410ebd 0x263c34482b5180e 0x176a036c857107a) (w 0x4d43c383c1012e 0x21bc3b783370fb2 0x11c2d3806d0f1e 0xf40098bad0962))) (q (q (w 0x28c2023c4ad121e 0x1dbc3cb89970d8a 0x11c3c7879f0f1a 0xf400988570962) (w 0xf600e8ae91696 0x1414275817308ed 0x3c344880f113a 0x10642ff827b05a6)) (q (w 0x16dc02585a30782 0xf408e890f003a 0x16c3cf4047895a 0x17fc21484bb0daa) (w 0x2eb4023825704da 0x474487801d0b6e 0x1ec2023c4ad007a 0x16e47a87710592)))) (q (q (q (w 0x11c02d8257001d 0xf42db804b023a 0xf6009878d003a 0x1e7c3c685ef0f15) (w 0x95c5748b4b175a 0x5aa023c013003a 0xdb423c404b829a 0x22f40bc88430f1e)) (q (w 0x269c3b6406d90c6 0x288c5a880230906 0x3c443188bd107a 0x239c0368d591492) (w 0x11c156812f1396 0x7401e8b4b0962 0x53c6528bad15d2 0x4c4e588e700da))) (q (q (w 0x2d2c09784b1175a 0x11c00e82ad15d2 0xf0447487968047 0x1b64378477188a) (w 0x18dc1e087210f2d 0x10a43c3842703e6 0x5e433c80f1012e 0x227442a86d302ee)) (q (w 0xc0c241806d0d9e 0x8c3c7886f0f3e 0x2eb45748b4b001a 0x51c09788d30962) (w 0x7415581d3055a 0x1e1a011c047007a 0x176c4d5809716d6 0x2e943c784d303a6)))))))) (q (q (q (q (q (q (q (w 0xaac60b8afd0782 0x11c01182ad025e 0x745d68ae91696 0x2d2c60b40238962) (w 0xf65d68ae9003a 0x21ec506836d0f1d 0x239c01e88430f16 0x8c2588bad1396)) (q (w 0x1c65ec878a807b 0x1de3a082350f31 0xe343c58d530f0e 0x215436984bd187a) (w 0x1e3c03886cf113a 0x2eb402385a30782 0x2b1a038c0230962 0x50415d806d114a))) (q (q (w 0x1e3c3cf878d0f16 0x11c03885a70b6e 0x2eb40098ae91696 0xf401184b1003a) (w 0x745a58bad182e 0x1b5c111401395d2 0x8e1328cc0803b 0xf62a08c330a8d)) (q (w 0x33a023ca6909a1 0x27c4442406d808a 0x11846cd8ad880e3 0x2de4af8600811f) (w 0x16cc466898100e1 0x3162db8bce80e3 0x29c441440ff807a 0x116c66d84d08203)))) (q (q (q (w 0x44632885048207 0x178c158811799ee 0x14ec1f48cab011e 0x36ac466807112d2) (w 0x125c24f855f0aae 0x1b1c51f40718c1e 0x1d0431f8796811f 0x1e3c08cc7990ede)) (q (w 0x48e4c988c4823b 0x51624d849718b1 0x35f4455847d0245 0x1e5c1e3820f15fe) (w 0x83c57f879a8247 0x48e28c8123029b 0x22a428a84df0a85 0x83c57f82070246))) (q (q (w 0x134c55a41239156 0x2d7c36487110b1e 0x234457414f878e 0x1ac43ca87990e82) (w 0x53c1e38b5f0d96 0x169c3b784af0f1e 0x11f40ce87870bf6 0x35f409188ab093e)) (q (w 0x8dc675820f15fe 0x1c5a0a6c14d044a 0x35f4091860104f6 0x1e3415c820f15fe) (w 0x534455849f0ede 0x2bfc10381aa8247 0x1e44091878b041e 0x28bc6224123895a))))) (q (q (q (q (w 0x1b40d1414d8f2e 0x48410282aa80db 0xcc42f414f84ae 0x2f4c05882690a06) (w 0xe3c486863d0d62 0x23fc072800e8067 0x492058c0cf025a 0x20f20a9c12b04e6)) (q (w 0x127c3b741579afa 0x54c106897082cb 0x21c07880c30256 0x59409a8bb102ee) (w 0x203c26184c7098a 0x48c49080ce82cb 0x724036416f8342 0x32a4007406d8346))) (q (q (w 0x272c2e987c082e7 0x11e43df88e715fe 0x66e3da896106ee 0x1dc44938929055d) (w 0x72409781350282 0xabc06e82aa8353 0x21ac328817c81bb 0x12b46cd815301e2)) (q (w 0x6b604384c3098e 0x1ecc0d1820f0335 0x6a40d6892905ae 0x11f425684af0392) (w 0x9ec0b28689093e 0x2c0848b7e82cb 0x5940618b21000e 0x126c24b849f095a)))) (q (q (q (w 0x59626184c7098a 0x30c04180070211 0x33c07286b90342 0x12b40b2812d0256) (w 0x131424d8497093e 0x1d0a041c4c3098e 0xae405887ad0066 0x1a2416b82d504f6)) (q (w 0x2f0c5d8864d101e 0x22a426184c7092e 0x23142628083093e 0x310c25241658f1a) (w 0x4b406780b104ee 0xb5c16a827b0572 0x66e5d8880f0d12 0xae4058813d0f45))) (q (q (w 0x1a2416b82d504f6 0x54c0788177101e 0x1e1c11782290346 0x5943c6819b17a2) (w 0x125c23e84af026a 0x20c24f84c3098e 0x310c678877c827b 0x2c413b80f10ee2)) (q (w 0x9ec096812b019e 0x3c40a940cf85ae 0x203c2be816f00da 0x22a426184c7092e) (w 0x12bc3ba80830e7e 0x1934282406d893e 0x4ac058803301e2 0xb5c067827b0efe)))))) (q (q (q (q (q (w 0x22a4045806d0d12 0x4f43ba87730e7e 0x131c24b847d095e 0x1314041849f0986) (w 0x21546be865680db 0x2c66be88628107 0x12940198af70f59 0x1d0c511808b0c9a)) (q (w 0x22a409a83290082 0x11f425787710f46 0x130c2628497093e 0x18743bf40cf80da) (w 0x220430e877c827b 0x19343378033027a 0x11f43a08a230116 0x127c0a084c3098a))) (q (q (w 0x231403680410652 0xce3c688a9019e 0x2e9a067cb830f0d 0x1040d18ce915e2) (w 0x22a4022803b001a 0x35b2020c06d0066 0x9d41f485a302ae 0x1e4409382ad04f6)) (q (w 0x10407282551952 0x130c26384ad001a 0x1b4454803b0066 0x4f6084895a8083) (w 0x54e00788ff04da 0x2c0a989530279 0x125c24d84c70076 0xcc454849f095a)))) (q (q (q (w 0x23b414d413d80da 0x68c0f6813d0356 0x12b4020800b02a6 0x131c24d8497093e) (w 0xca402280330986 0x1e3403688a90076 0x21ac69e88c48067 0xcc25682db052a)) (q (w 0x13434d403b898e 0x131c019803b05b6 0x4bc031834e8077 0x34ec263849f0076) (w 0x48c14e40338066 0x11f4527403b8342 0x106256803319ee 0x1e4402083c70f35))) (q (q (w 0x131c16d81a9095a 0xf04020404d893e 0x127c0d4804d0b46 0x131c16d827504da) (w 0x68c37b829c8083 0x130c019803b0082 0x20c282403b898e 0x10624f84ad0f22)) (q (w 0x1363c081351491 0x68c4c98abb0ef9 0x293c09781350eea 0x1e446be804d078e) (w 0x11f425684af0082 0x4d44c8404d893e 0x3dc3b48759078e 0x11f402685191afa))))) (q (q (q (q (w 0xd3a026c033093e 0x1df2031c12f1802 0xf1c3c389931466 0x1dd43ac87811b2e) (w 0x292404381350eee 0x12b425780411216 0x22f424f803308fa 0xcc2568cf710c6)) (q (w 0x35f43c8404d809a 0x13602684ad00db 0x2922041c4af1021 0x18e5ea878700c6) (w 0x36ac4358cf7118a 0x125c019804d093e 0x21ac0314135895a 0x1454476406399ee))) (q (q (w 0x4d426e88c500c6 0x20c45484c3093e 0x12b402680330346 0x9ec466885680c7) (w 0x17a42e988628107 0x2f442758247117a 0x232c67887f8826b 0x2163c885d3010a)) (q (w 0x1a443af87150eb1 0x292432b80f70f4a 0x51426e413d8f22 0x4f404288ed1b56) (w 0x130c24b847d118a 0x12b402680330076 0x51624f8063069e 0x136c57f88090279)))) (q (q (q (w 0x12bc0a2855f008e 0xec26184c7098a 0x12b402681a30066 0x11e24f8063069e) (w 0xcc02684c30105 0x1d92023c0470076 0x3dc36687591352 0x23140428a4910c6)) (q (w 0x11f41a784ad0f22 0x2602031c49f0066 0x8b42d740838b66 0x1e3410d88490f0e) (w 0x53409782af03a6 0x11f467b885710d6 0x127c2568063118a 0x11c041803b0066))) (q (q (w 0x442031c4c3009a 0x21ac0198cf7093e 0x1340238083095a 0x365c08f40858986) (w 0x215c34780d2823f 0x364c09780ce81a7 0x21406988bd02ee 0x20c03188c519ee)) (q (w 0x130c256804d008e 0x53a023c0330076 0x4bc524404d8b76 0x35f45ea87871706) (w 0x1e4402388c5009a 0x136256803319ee 0x310c2dd81071151 0x13402384c5095e))))))) (q (q (q (q (q (q (w 0x18e6be8a48809b 0x1e3c042c6e10f2d 0x34e12f8549019f 0x74c0698927168d) (w 0x18c09782ad055e 0x12bc3c88cf71afa 0x11c01984c3095a 0x16ec4e2404d809a)) (q (w 0x13602384ad009a 0x215c031cd6f0f19 0xec09083b710d6 0xee25680470066) (w 0x1d72069c809022d 0xec45080d300e2 0xcc261849f095a 0x10201dc04d008e))) (q (q (w 0x12b4026803319ee 0x2ecc3c540338076 0x262440786890ede 0xee1a784ad0f22) (w 0x1e4407b85d71491 0x1d6c01d878c8083 0x1e2c55f876e8077 0x1e3425687911afa)) (q (w 0x13645e8916808f 0x3e44ca84350f39 0x103c20b83dd01f6 0x34e4ba86b680e3) (w 0x22f4256886b10c5 0x11c0198d3909d6 0x15741168118820f 0x41c46280970f0e)))) (q (q (q (w 0x1d0208bc0330c2e 0x2314045811701a6 0xcc30a85b9020e 0x16ec6ce803b008e) (w 0x11c01986170c2a 0x1e1c0698134820f 0x155c2b185b9045e 0x12bc30b86151a72)) (q (w 0xd3c25687910066 0xee08380470076 0x45e43188bd1775 0xcc2b28b4b0345) (w 0x185c01d8107008e 0xcc455403b8066 0x63c67b8a48808f 0x11c0d181c905b6))) (q (q (w 0x21ac0198b4b069e 0x185401d84ad0b66 0x33dc29741078066 0x12b43c88d7d095e) (w 0x8ac0e4878713ce 0xfc2090c1070076 0x48401d80331a76 0x1dbc04789d28077)) (q (w 0x12b43c884af0eb6 0x4d601d8107069e 0x104c21b8ad7100d 0x28fc1e3864b115a) (w 0x35f43ad879b0ede 0x41c3c88033026a 0xec2568cf70242 0x12b405887908077))))) (q (q (q (q (w 0x12b467b881f117a 0x1e440a089888163 0x218c45e875b095a 0x41c69c886a820f) (w 0x1e2c25680330162 0x246469d888c8163 0x41e01d80b11342 0x204092803f0345)) (q (w 0x5c400580d70422 0xb94074804b02d6 0x34a025c5c9128a 0xcc0b88c6500f6) (w 0x48601d80b10306 0x4d640489c109d9 0x41e08381c90535 0x6942f48a1f09fd))) (q (q (w 0x19c44158219049a 0xc1443586570e6a 0x13440b684290c6a 0x15ac170835f06ce) (w 0x84c2d38183095a 0x1aba09ec4af17a2 0x185c09e856312e6 0x2c40c186150b72)) (q (w 0x5b209ec03b0066 0x117418283670c6a 0x8bc26884ff0ad6 0x1e1c0d78687039a) (w 0x60c25684af027a 0xcc30b803b0162 0x31940718c2d16f2 0x16e401d80b10306)))) (q (q (q (w 0x18ba09ec0330c2a 0x16e463280e3185a 0x12c02381a3027a 0x2c40c186170c2a) (w 0x5b209ec0330076 0x42400386350102 0x115c17380450256 0x38c2dc813d0aba)) (q (w 0x41c02381a318ca 0x60c30b86150096 0x12b4019803b0162 0x5b45d08174808b) (w 0x34c1af83670186 0x11c0d18045007e 0x185c30a804b0b72 0xec05881830066))) (q (q (w 0x18542e28120808b 0x2c401981a101ce 0x2b64081404b8076 0x134430b835f05ce) (w 0xec058818308be 0x11401986150b7e 0x11422f81230096 0x2cb201dc0b10096)) (q (w 0x140c30c890d0752 0x57c4c086010c8e 0x12b42578297166a 0x9f448540458066) (w 0x1e444628d7d038a 0x73467b8601095a 0x36d40d18045095a 0x116019803b15c6)))))) (q (q (q (q (q (w 0x12e01985f70c29 0x33b4477842b09b9 0x2c625685b31b56 0x1e4467b86bd11e5) (w 0x145c069c64710c6 0x115405880d281c7 0x12c256842908be 0x257c2ae84e081a7)) (q (w 0x116c25780d313ee 0x12c22a80b101c6 0x185c256842908be 0x68c02288c50066) (w 0x32022c03315c6 0x73427f8029196a 0x28cc26f8065035e 0xa60f9822d02aa))) (q (q (w 0x28e2025c3a7055d 0x2312032c03b0066 0xa0c32b8671057a 0x68c0148787095a) (w 0x11403281d30076 0x25c6bf4029895e 0x19c415e40658efe 0x74c0f986570f0e)) (q (w 0xcc0148a8b0556 0x12b402282830076 0x1c423d4029918a 0x1fac1bb83c705de) (w 0x239c37087d70fee 0xa0c43186bd1396 0xab4294812f13ee 0x67c54582e103a6)))) (q (q (q (w 0x5642a4856b135e 0xec27086170c2a 0x11446280290066 0x1e42014c4af095a) (w 0x12bc156812f13a6 0xa0c4e588e70076 0x1fda038c4ad008a 0x2c637087d71272)) (q (w 0x34e3e289390f9d 0x34c05881d31235 0x12bc03882511516 0x169c30b85490076) (w 0x11414180330c2a 0xcc0148035095a 0x1c604b85d08053 0x1c4326866d042d))) (q (q (w 0x2472058c8c5012e 0x34e04b8799104e 0x20b427e802f0aa9 0x1e6448e85030f2a) (w 0x14ec462809701a6 0x74c0f987870162 0xa430b85490aae 0x2c6019803b008a)) (q (w 0x34e15585990ced 0x185401d84af0162 0xfd2058c0290066 0xccc4e58863009a) (w 0x1e5c4358791012e 0x1e1c1168116809b 0x21ac25788c5009a 0x68c157812f095a))))) (q (q (q (q (w 0x2c401986150b76 0xa601d80450052 0x74c3c7886b0109 0xcc30b85490052) (w 0x12b402280b1095e 0x29944984029808e 0x2b52019c3c706ee 0x95c4eb403b8b0e)) (q (w 0x17fa022c2ad055e 0x10c442340478d76 0x2e6c0b381a2809b 0xf1c1e582f6810b) (w 0x311423a801700a6 0x237c44e8c1106e2 0x151467c40b18666 0x19c446f821703a6))) (q (q (w 0x38e2bc870d0e02 0xb9a081c5a70e91 0x1fca083cb851892 0x48629a835d0a96) (w 0x1d9a091c3e70249 0x48a09ec9ff1312 0x28c5ab412387da 0x35bc3d94145800e)) (q (w 0x18643588bd109da 0x53e0cf895c829b 0x1a7a0a9c22513d9 0xb0c64d41578912) (w 0x59650b825c82b3 0x1b942d584d715cd 0xcd41998627132a 0x121c1e1899282df)))) (q (q (q (w 0x5660f981588337 0x1a7a0d4c43d13ad 0x263c423847f070a 0x218c44783810876) (w 0x117c56a889e835b 0x246c0568c1e8363 0x2162056c1f3184a 0x34d20dbc02b004a)) (q (w 0x79c0d541bb851e 0xf2407c836e8357 0x72e11286f2837b 0x13fa0e7c08b0bc9) (w 0x33620e8c1cd0386 0x16d44ba41e18366 0x1362e9804c83d3 0x25920edc1db0a6d))) (q (q (w 0x303a0f6c5cf0b52 0x282c56f41f19382 0x2fdc3cd41f58576 0x11fc24088c883ef) (w 0x806150879a83f3 0x3072102c0290f25 0x8940d18b9b0b76 0xefa10ac2330456)) (q (w 0x13e41be84af0886 0x137c0f9801d0442 0x85c01484b2842f 0x5745d380ad0a72) (w 0x306c2ae8b8303e6 0x8c410a86130c2a 0x8cc11581a3183e 0x8740148148815b))))))))) (q (q (q (q (q (q (q (q (w 0x68c0568c6d135e 0x8540d582330456 0x35f4019879a815b 0x52623e85a70f22) (w 0x68416d89990539 0x6741248616842b 0xa40568002842f 0x8dc65782168437)) (q (w 0x85401480ad0472 0x85610d8207055e 0x31545e4853b0109 0x8542d98aff1836) (w 0x5260a4808599d6 0x68c0e481cd0bf9 0x3210bc2150292 0x6446ab40318062))) (q (q (w 0x67c13682db0492 0x52430980ad042e 0x344075419199d6 0xa3413c40eb87ee) (w 0x180c2678192842f 0x68c0e481cd047a 0x6a40ae80eb042e 0x5240c882ad0556)) (q (w 0x2243a540eb842a 0x224037873c8293 0x22401481488113 0x2b8c48d81d31afa) (w 0x2b43c88cf70f0e 0x2b8c0d1823d010a 0x1d6a042c21501d6 0x8143c8808980de)))) (q (q (q (w 0x21610d808510d6 0x13f2056c43d0e4d 0x136c29240eb989e 0x64620e81d08293) (w 0x22ba10acceb0b81 0x30040d142178116 0x87e009879a8437 0x792110c61f0739)) (q (w 0xdfc268847d0206 0x251c37e84d30e36 0x23e43cf41038c32 0x7963c6876f0052) (w 0x4c3cf89030f21 0x7963b781e50052 0x278a11dc0970c9d 0xb8c172884b0afe))) (q (q (w 0x136c2ec8271146e 0x4c5fa8ba3035e 0x136c3ed86528483 0x25b40eb8a468487) (w 0x68a009c4db0026 0xb043c541d796aa 0x1e5c3cf8bbf0ede 0x25d40348168848f)) (q (w 0x17e1d5834100be 0x13b20b4c0e902e1 0x15e42818891012e 0x218c03287010d66) (w 0x13841bf84ad107a 0x12b403684af118a 0xa3c2e18a948493 0x1e1c1da8248849b))))) (q (q (q (q (w 0x131405d81691a2e 0x25d405dc24d099a 0x137c18b814c8493 0x5361bf84ad095e) (w 0xd0400383051421 0x53452f84e10d82 0x16042578787048a 0x13242c1860104f6)) (q (w 0x2e1c25687911afa 0x160c56e85fb0b6a 0xb941268c5f02be 0x53626484af05c6) (w 0x218c3598bd709d9 0x12b425788910bc6 0x73c3c5424586fe 0xaac3c6879f0e82))) (q (q (w 0x231401482450b32 0x1b040348b96839f 0x68c106816d039e 0x79413d82971252) (w 0x2b7430085fb0672 0x131401484af12c6 0x73e0a684c9099a 0x1e643cf8cd1015d)) (q (w 0x13d412e80d90f2e 0x231451b85a309a6 0x30b42578029095a 0x2bc6be8116815f) (w 0x4bc25784ad0f22 0x35c0688bf0815f 0x13241bf80af0012 0xd542a28525099a)))) (q (q (q (w 0x12bc19183b906be 0x2bc0b6811c815f 0x24a4125824f0a8a 0x131414782950bea) (w 0xd541af81cd099a 0x73c19183b906c2 0x2be257814d12e6 0x5d454e84f50369)) (q (w 0x6cc5e2822281af 0x35c15582850b32 0x7945d0816d185a 0x93c49485cb0d82) (w 0x1314014824b029e 0xd540e68525099a 0x12bc19183b906c2 0x5344b98a9518ce))) (q (q (w 0xdc2057c0af039e 0xf4353832d09ce 0x13141bf8029062e 0x12bc1da88c5099a) (w 0x137c3cd82970176 0x2b4c4b483f9049a 0x1b3435984c90762 0x191c05783b510c6)) (q (w 0x2ee25687910052 0x1804096803f0a49 0x2b4c4b483f90176 0xed426684c90052) (w 0x1e6a01fc0af0762 0x134c05dcd7d0a36 0x12bc2d385f51122 0x35e2568791007e)))))) (q (q (q (q (q (w 0x140c3c382dd00c9 0x36c05f812481b3 0x131406b83fb07ae 0x12b426480af099a) (w 0x68c11380d8817f 0x2fc07483f90bf6 0xa3c3c88d7d05ce 0xeac1d8837f095a)) (q (w 0x2cd405783b5118a 0x1e4205fc4c9007e 0x19205dc4d30176 0x1e446be883d18c6) (w 0xf418b805f0a92 0x68c11387870176 0x13141bf84ad095e 0xfc59a83b5118a))) (q (q (w 0x2a5430085030b4e 0x133405780bf0992 0x25d201ec0af0492 0x2fc54a803d0b86) (w 0x7a454a403d815e 0x25d201fc03d015e 0x68c0f2807902d2 0xce401f8297052a)) (q (w 0x133426280af007a 0x8dc14c403d8992 0x13244c081a3007a 0x317a01fc9750b6a) (w 0xfc01e84af0152 0x17e26489810346 0x17c51b89730291 0x12b42fd89810646)))) (q (q (q (w 0xd54360405f8992 0x1e1c5e8837280cb 0x1b0411286b3065a 0x12bc0f285e310c6) (w 0x5b2054c37f095a 0x1a65cb806900ea 0x299c10482110a89 0x131425780a900d2)) (q (w 0x34a034c8c5099a 0x1a203ac4af03de 0x1944b983b90942 0x1962da803d095e) (w 0x33cc040800b01d9 0x794034ca6706c2 0x17d403281a30dee 0x1334262805f0b6a))) (q (q (w 0x17e01f803d0992 0x79426284cd00d1 0x68c37b89810b6a 0x19601f803d0992) (w 0x1940ce803d0531 0x9142cc85fa8153 0x38c35540bb8992 0x2ec4b78bd10a06)) (q (w 0x8341128a670f0e 0x8e405388c518be 0xdfc01480650152 0xfc01e84cd098a) (w 0x196257805f067e 0x464053c20d14cd 0x13342628973118a 0x291443c40a9807a))))) (q (q (q (q (w 0x12bc0548c5f0b6a 0x17e032805f007e 0x1962be808b1585 0x26040f285b500d1) (w 0xfc02f81a30dee 0xf426484cd098a 0x17e0e48298807f 0x275c41b40a9807a)) (q (w 0x29c34082468177 0x1e1c4628c5f0772 0xa425782250472 0x2ec0d484cd098a) (w 0xf42668029102a 0x1bdc0d1803f0152 0x2d6201fc4c90152 0x17c01f84c90dee))) (q (q (w 0x7543ff403f807a 0x7543cb405f8fea 0x12b43c8879b0f3e 0xc2053c029118a) (w 0x1cc05980b901be 0x5c40b584f509e6 0x13140f285a10b46 0xab40884031899a)) (q (w 0xfec1eb80df02d6 0x25a40188d7d12ea 0xa3426684c5076a 0x2ac3c8827304da) (w 0xc8c01e84ad19ee 0x132401f82750bf6 0xfc146814e8063 0x9d42fd85830062)))) (q (q (q (w 0x1802018c4c9007e 0xfe01884c90b06 0x25d4000809b0e81 0x230c3c8879f0f1a) (w 0x16d425688c50052 0x1ce26480310bfe 0x133403982db03c9 0x1b6256806d0062)) (q (w 0x15cc2a48317014d 0x1804281837f095e 0x20f438084c90062 0xb0c3c3407380da) (w 0x1d9c02f8d971482 0x12bc43188bd00e6 0xfc462803d0052 0x12b43c8879b00da))) (q (q (w 0x1cc269851a80e7 0x17fc2d384ad0f22 0x1e6c03684c90062 0x180428182dc80e7) (w 0x4f41bf84c90062 0x1e440368863117a 0xf401f84ad00e6 0xc426682da80db)) (q (w 0x1f403c83b880e7 0x131425781a314ce 0xfc66d803d099a 0xc42ff85b50b6e) (w 0x1b403981e50992 0x17fc0f4806c807f 0x67403484c90062 0x16d403981e5007e))))))) (q (q (q (q (q (q (w 0xc42ff806d0b6e 0x133426484c5007a 0xf6559878a8063 0x12bc43581170bbe) (w 0xc43c68029095a 0x85c26d8794807f 0x1e643a08bd719f2 0xdfc25788630d66)) (q (w 0x25cc462886b0f22 0xc401f8875146e 0xfe2568029099a 0x1e7c1e38ccb15cd) (w 0xfc3cd879109a6 0xa401884ad10d6 0x1a65eb8cf8807f 0x25cc4b7803f062e))) (q (q (w 0xc443588630d66 0x12bc256837f0052 0x136c1d189f4807f 0x1ce352811680db) (w 0x1e2c0a081bd1329 0xdd41b982eb05e2 0x22b425687910116 0x1b3435988bd0e6a)) (q (w 0xf641bf878f10c6 0x12b443584af007e 0x1e6a01fc7410062 0x133426481d50206) (w 0xc4256886b0f22 0x29e4e08d1080f3 0x1acc1ba8a5306e5 0x3ec4b9886307b2)))) (q (q (q (w 0x5f2054c37f01f2 0x22f44ca8931019a 0x218c1ec879b1996 0x1e544d2897300da) (w 0xebc1bf80a70f3e 0xbc4175886b0152 0xdcc19783350f22 0xdfc43588630d66)) (q (w 0x5f41b98473082e 0x218c45688bd0d66 0x1d0404580a90e6a 0x12b43c8803110d6) (w 0x1b6257802906fe 0x90a054c9c106e9 0x2ce01484af0416 0x2e60d081ef1235))) (q (q (w 0x29042698a630b29 0xa4257879b0172 0xc4256886b007e 0x2e62168994807f) (w 0x104c01f80b30fe2 0x5f409784730276 0x218c4568711117a 0x1b4053832d0e6a)) (q (w 0x2a417882eb05d2 0xc443587410116 0xfe256879106fe 0x22c01f89c106e5) (w 0x12b4018886b0e82 0x2cc3cd403f86fe 0xbac204832d02de 0x1acc1ba837305d2))))) (q (q (q (q (w 0x3ec3ca879f10c6 0x29c036803f01f2 0xc443587410116 0xa41bf84ad0f22) (w 0x218c3598068807f 0x21ac1bf84af007e 0x12bc3c78031095a 0xc5c4ed8a40807f)) (q (w 0x12bc1b98135065a 0xc41bf8029095a 0x1b601f83b5118a 0x29043f683b30fe9) (w 0xdfc25782270aee 0x25c3c3883d0e02 0x231443186b300da 0x1b6014803f076a))) (q (q (w 0xecc3f981030fd9 0x1334264837f0052 0x2a601f83b5118a 0x1b2059cc9d0fe9) (w 0x2cc036c3170a92 0x12bc28188910152 0xfc1da8031095a 0x1b6257806c8177)) (q (w 0x2a403682dd0fe9 0x2ec01f83b506fe 0x14a40e389f880db 0x12bc03680bb9122) (w 0xed41d88031095a 0x12b4435406d807e 0x2902066c031017f 0xa42578317041e)))) (q (q (q (w 0x482069c03f076a 0x2cc16e40d78666 0xc41bf84ad01ae 0x34c02f8619128e) (w 0xed4462879b019a 0x2ea059c029007e 0xec401884ad095e 0x327205dc03f076a)) (q (w 0x2cc2bb82dd0a5a 0x1c04069805f0176 0xa4036879b107a 0xed4462803106fe) (w 0x12b43c880cd007e 0xf1c2d48ae680bf 0x1fc43f9879b00db 0x8b462e88910152))) (q (q (w 0xecc60880970f0e 0xc41bf84ad095e 0x17c01f83b5118a 0x1e5c06680290a32) (w 0x17e06689c101a6 0x2a609f833508f5 0x15da059c13b0379 0x244314869f0aa2)) (q (w 0x1fb4059899506e6 0x1acc366879b09b6 0x1b438088ad117a 0x174c41e873510c6) (w 0xbc417582ef09a6 0x18a40ab84748177 0x1b3405980a9132a 0x1cd443188ad117a)))))) (q (q (q (q (q (w 0x136c3cd8283078e 0xbac17880bb0fe2 0x8c43e040a985de 0x1ebc0a082a50576) (w 0x1ef205dc031007e 0x20343d440cd925e 0x8c406640d38f5a 0x134c01f83b50576)) (q (w 0x136c06983df00be 0x18c405d806d0f36 0x134c39a86570dd2 0x24442a281d311b2) (w 0xcb41b28787044e 0x25d41ec80a906e2 0xfc1da88c500be 0x12b4014837f0062))) (q (q (w 0x202426d82828153 0x336014879e8177 0x2ec43186b30152 0x1e4402f84ad0062) (w 0x1e43cb40a9895a 0x2a8203cc0a9118a 0x14c41b980b30a9e 0x1b344a382eb05e2)) (q (w 0xccc45688bd0d66 0x1cd4431861903e2 0x146403c83510fea 0x17c4ba83d909a6) (w 0xc401f83b5118a 0x1e605484ad06fe 0x2cc29880910a99 0x251c17582f11822)))) (q (q (q (w 0x22b445e86b30d9a 0x1cd4431861903e2 0x1f7c3ff87fb18c2 0x134c05480791162) (w 0x231402f897507b2 0xdfc018803f076a 0x1f62018c029095a 0x31202fca8d0b7a)) (q (w 0x16dc3cd407989b6 0x2ee2de879a8153 0x1e6a069c5bb0f35 0x161c27040d789b6) (w 0x38e2cc879a81b3 0x1e6a074c5b30f35 0xf443cd40ed879e 0x4462c383d68207))) (q (q (w 0x1e6a08ec3d30f35 0x161c26f41218b6a 0x4d62c38944824b 0x1e6a09eca0f0f35) (w 0x252c3cd4149951a 0x53e547879a829b 0x1e6a0abca370f35 0x2f3c3cd416996c2)) (q (w 0x5be528879a82d7 0x1e6a0bac5871275 0x18843cd4105820a 0x6a64fa879a82fb) (w 0x1e6a0dac5870f91 0x2bf43cd41bd99da 0x7a654e879a839f 0x1e6a0f8ca910f35))))) (q (q (q (q (w 0x35343cd42099a72 0x846692879a8417 0x1e6a111cb710f35 0x161c14142399912) (w 0x9162c3891a8487 0x1e6a123c5870c8d 0x1f643cd42498d76 0x936290879a8497)) (q (w 0x1e6a12aca9b0f35 0xa143cd41138226 0x7660ec879a84af 0x1e6a12dc8a30f35) (w 0x59c3cd425f9956 0x9b66d5879a82cf 0x1e6a137c3250f35 0x34c43cd42739606))) (q (q (w 0x9e64b6879a84eb 0x28e213ec7470f35 0x2fe43cd42838b0e 0xa2e3c4879a850b) (w 0x1e6a149cd790f35 0x10ac3cd4295938a 0xa86591879a853b 0x1e6a152cb4b0f35)) (q (w 0x10c3cd40c5818a 0x116022879a8087 0x1e6a030c0610f35 0x3fc3cd40838106) (w 0xaa65cd879a81ff 0x6c2083c1070f35 0x11c3cd41b18b0e 0x6ae2c381aa808f)))) (q (q (q (w 0x1e6a110c2210f35 0x9043cd42ad8672 0x4e009879a8483 0x1e6a0f2c1e50f35) (w 0x17c3cd407580ea 0x1e603c879a80bf 0x1f9a01fc03f09a1 0xc4460742b1890a)) (q (w 0x1b4c6e388df0162 0x1e5c3cf84bd0a96 0x17543c9878f0f32 0x19e03386848163) (w 0x175430c84d50cbd 0xad61c589c28567 0x16b215ec44b0951 0x68a15fc78f0852))) (q (q (w 0x12c415f82670322 0xaf461b898f1182 0x112c1b183570f26 0x1dbc214847d1596) (w 0x9642148d4a8323 0xb6a133c3e10f26 0x1e344e78793099e 0x2634670827b0592)) (q (w 0x1e7412c82670f3e 0x1dbc214847d0322 0x8744fc87948323 0x1e5c06c82330566) (w 0x15244d78c6d03a6 0x4d630a8617026a 0x1254249869d0045 0x70453d81ed0a0e)))))))) (q (q (q (q (q (w 0x8e3cf87970182 0x134c2c882510555 0x8c0f9823302b2 0x1c6439187110bd6) (w 0x33244c6883d0e6a 0x1dbc21481350f3e 0x8e12c879d0322 0x273c5b6844d0f25)) (q (w 0x1e743b78429131a 0x10a452d40c184b2 0x1134133c793026b 0x2b02159c76f04b2) (w 0x3043cf82b316da 0x1e7412c80230f1a 0x68a011c1910852 0x2b8c20e870b0356))) (q (q (w 0x162444e8a608183 0x12445ed888b0da6 0x2304060879f0592 0x6443b78429026a) (w 0x4d6011844b0f26 0x2b8c1158c330489 0x8c40c942b38c2e 0x23040da88c7087a)) (q (w 0x1e34159879f139e 0x6443b78429026a 0x8c225879308a6 0x157425882be8047) (w 0x2b2c0c884850c2e 0x4d63b7844b0f26 0x1e1c2588c7b1761 0x1e7c5ed86df10aa)))) (q (q (q (w 0x10a42258793026a 0x179a011c0230ede 0x1dbc242802304b2 0x96452d4023975a) (w 0x6463b781358852 0xb4c099810d136d 0x1b7c34888550c8a 0x114c3ad8c0b0976)) (q (w 0x1dbc15c84290322 0x4365d680230f16 0x1e62099c2e10cd5 0x64e3c781918b8e) (w 0x1dbc25681350f25 0x1dbc2568266826b 0x99e1198b2e836b 0x99c3cc84ef1989))) (q (q (w 0x8c3c5879701b2 0x4d43b784ad0f26 0x6d4460810d0f1a 0xa9c500899c821b) (w 0x1b7c3698631113a 0x213c242858d0976 0x1e2c214855d026e 0x1dbc25687930046)) (q (w 0x4340da81351596 0x227445d858a821b 0x1b7c36986d50c62 0x10a4086879f17b6) (w 0x1e4c011878b0ede 0x10a46d04023895a 0x81401187910bae 0x1af42148b3e821b))))) (q (q (q (w 0x8c3c885d710c6 0x10a44e78792826b 0x33da09bc79f0ede 0x43409a813708be) (w 0x4d601187910bae 0xa1a09bc48b1625 0x23e409b82cb059a 0x704391876f01ee)) (q (w 0x332441e87190bd6 0x263401187910bae 0x4343cf81350f3a 0x218c35e8b3f0852) (w 0x8c3c884290bae 0x263413d89a08047 0x135a086c0230852 0x196c30d813903be))) (q (q (w 0x188c2a9850a826b 0xaec30481350dd6 0x142c16381ec826b 0x1a64350865909ae) (w 0x139409a82530ce6 0x1024188828115ce 0x18c439a87110e46 0x1c642f581c10cae)) (w 0x9fc2e785a9107a 0x3e407d8429131a 0x26b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864759855918538810),(1,15033811097),(2,2140056527769685803014),(7,102816283852946),(8,1121528813870317752),(9,8892389117549044260978),(10,1657386792527667271),(12,238048629874702),(14,932341341542989970),(17,14563901555),(20,2072801),(24,1843409),(25,6899613772102794707031),(26,139104396075228),(29,9298280541962477576307),(30,102262970957889),(31,1013430876934242448),(32,117655461904409),(33,842274847291834482),(34,869297543158382706),(35,9187577551275746082930),(37,102815746982023),(38,66526963753040),(40,76171477229690779526430770),(43,76473745654660274002067534),(44,11611021358),(45,1135009371148263485),(46,990911227583766667),(47,76171477279255118063509618),(48,1098981125563580530),(49,12885868600),(50,481929145895534609),(51,990885936802988171),(52,1504330932227801168),(54,4612231018861204095063),(55,64877696311321),(56,157240632401967),(57,113262181089398),(58,9039963065737721258098),(59,11744968720),(60,1121525515335147634),(65,1139547609419292786),(66,139102583791803),(68,83570803351639),(71,190771106127897),(73,842266599142613106),(76,23575750664013640577925126),(77,562993388493168657),(78,9335110965419515945117),(80,113809252556943),(83,4353895519991198507022),(84,136905640812658),(85,14362542231),(86,136905372475552),(87,1121520016300384400),(88,5111761502069503445974439401586768),(89,104584702257706211398508563),(90,132506990543017),(91,1121523865665241272),(92,299608391316637746457267552262),(93,134704470073458),(95,16644841591),(96,5132066193687020364172150571393139),(98,1121525514999603314),(101,64877696081949),(102,1843324),(103,1053955570422087722),(105,139104664068210),(107,129208120270962),(108,15705333875),(110,102815746982031),(112,4612194984014522212366),(113,134705409581170),(116,139104933027954),(117,127558852821166),(118,118211795902578),(126,3172948079714691530758),(127,9187537018878160076914),(128,1139543211104600221),(129,117112149532786),(130,134152969150578),(131,1058472920589369458),(134,8006756206839057031283),(135,131953543463056),(136,117661905338483),(137,121510464962674),(138,53332488675387),(139,113259362304026),(140,1080992563899531343),(142,118211661160562),(143,708172733762983316444768575510),(144,136905641074802),(145,7859263322892843270280),(146,15436898419),(152,9298276029016866472033),(153,1117015867454496920),(154,537303760446348024096309649431),(158,9298276030116244635762),(161,1277979),(162,1035941726299480203),(164,76171477279255118197964914),(166,124259109585010),(167,1062978720179503218),(169,1013416030775869593),(170,8670987641421523443881),(171,1099002568255373426),(172,9298240006267967332527),(173,129205167054875),(175,1121528812863299737),(177,37388756585692602962602792232005255304),(178,66497783073830679860101260),(179,9335174029561080127602),(180,74962256311735308865028210),(181,1121530463406276722),(183,76171182131349938308202610),(185,102816283852951),(186,9298280537015010918515),(190,9298276030114096889970),(200,1080928788265238607),(201,1080977168186220632),(202,37222278560237887437003879249375002760),(205,4612217502013128876111),(211,9187451429043555442842),(212,71032952232058840738758770),(213,102816082665587),(214,1837533525663408153),(216,5111783787105867669662878122844275),(219,1058448728514551943),(221,1121523864255766681),(222,1139547610493157490),(223,136902150955161),(229,869290946625511577),(231,1121511768487010418),(232,15503769769),(234,563013182521270351),(235,139104596951208),(236,842269348861263986),(237,481917598875959310),(238,3416435),(240,8671010148973494280327),(242,123707944304754),(244,1017928976990093426),(248,1139534963089514610),(250,940931153109909574209830920251),(251,1058472919313989746),(252,213311766110280),(253,53331682893838),(256,15385147570105860194363),(260,139104932823154),(261,1139547607271710834),(264,1017931175476478066),(266,1139547610627449013),(267,12322934004626561294353),(269,842272098110210202),(271,1761394),(272,75264524642104469267742834),(273,1058472919582457970),(284,9187537021625127215218),(285,64876488024090),(288,5030619483952530710022265420955762),(289,136353804116083),(290,102816418185331),(291,126458199466099),(292,1099002566376104050),(293,1099007517198532722),(294,5132066192176010650078611258933362),(298,124255217016946),(299,842269348122902642),(300,16643973235),(301,563014832258244637),(303,1121525513992953970),(308,12322933991431280402446),(309,932341341542989959),(310,9335174021863425343602),(311,75263971163218862876721266),(313,76473745654662473360932978),(314,1121515067424546930),(316,1017931176080744562),(318,8671010169865020760178),(321,1139531664554541171),(322,1058473471284396146),(324,463919145969901590),(325,1121523863517569138),(328,106114214764697),(329,1058472919783784562),(330,9003006521148205080690),(334,9335174025712856891506),(336,1121520566325100658),(338,139102986346610),(340,102816485294194),(342,1121515066619011186),(344,1117015860944019485),(345,76473745560072036101251187),(346,4169401058206027432006),(347,104576326562176978068389894),(353,1058470169796796589),(364,9335174030111171772494),(366,64878770192464),(367,36271058496239748084465688),(378,64877696229402),(381,7674777890850203615367),(414,1058470171138973835),(420,68725987008571),(423,12483526683),(443,63228093325338),(448,193520556695629),(457,1747449987371507729),(461,132505379938511),(463,13651108587333000814642),(464,139101979648157),(497,37481165033591828967596120),(500,121510397894811),(513,886400735277397600363675836439),(514,127008761045161),(518,1121524965713928361),(540,45084943278102),(543,9187523502581048737944),(545,123160135016604),(547,119311441690777),(548,175938504687681),(555,123709622419609),(563,1117015867454570648),(564,517962341498183702),(595,175938505015448),(597,1585329197751664657),(608,4169428079254035374094),(620,103367511526622777727115286),(632,108203214805083494590242854),(642,157242646298646),(645,7627077364375673550625158113984584),(646,36271648864101102483046444),(652,1843286),(659,9150670557827942711496),(667,25841342005262),(702,157235464552465),(713,1695830),(715,1058470169796796572),(728,106115020095641),(749,50583038017550),(753,15436791927),(780,3473526),(781,213856219643910),(787,222652312666118),(788,224851335921670),(789,1040455772629491847),(792,3547451),(793,66800826086393288456257672),(796,531486884946960457),(800,15436013655),(801,21476352065),(808,2351222),(811,3539062),(814,102816082608267),(824,3547439),(826,136904834941030),(828,193522435891288),(829,1135035756072149085),(830,106114617417881),(840,3547457),(841,3187015),(846,222656742391880),(847,224306009833544),(850,1523739),(856,3481935),(857,3514703),(862,3514711),(865,194069976924186),(870,3514715),(877,3023201),(884,3449191),(890,3416427),(894,13356005721448725102671),(899,16980344949),(901,1121523314097250473),(904,3449203),(910,7084252354570109820987),(915,16174817460),(919,27649384508),(922,3440758),(924,517970587902730319),(935,1121528812057993369),(937,1558308698827866138),(1008,842272097640358027),(1024,9335174030110903369933),(1028,136354878636151),(1031,3383583),(1036,702640713217318928),(1040,1288165845353037846),(1045,3449209),(1049,436897547735482390),(1052,9150593984532132405340),(1054,3383414),(1057,64877696352336),(1059,64877696319568),(1066,3547423),(1067,136352327991353),(1068,1058448728514674830),(1069,190222692925451),(1072,1080949679992873053),(1073,3506294),(1074,128658296430691),(1075,19193618446),(1076,16643973207),(1077,16644751479),(1085,7919329294),(1086,562985691508981786),(1088,1139543212648366288),(1091,1139543212648317130),(1095,3514721),(1101,102814874558598),(1102,3383643),(1110,3449175),(1111,100949475365900790123339790),(1114,123709622001783),(1115,136354475982937),(1116,2892119),(1117,3416445),(1118,3514655),(1120,15436013683),(1121,123708011643037),(1122,1843278),(1124,213310893555784),(1127,12953485487),(1135,3383631),(1137,15827837887833084313622),(1138,9298167937122211668057),(1139,3416411),(1144,360331405596770321),(1147,7919378492),(1150,9297807593624872656977),(1157,7919026190),(1158,3481969),(1159,138553498763357),(1160,1135039063399211180),(1161,1080987070167130256),(1171,102816753819802),(1172,12080996520),(1176,531488535422320690),(1178,128655344099466),(1179,8633913992245169733770),(1184,1139544862318485724),(1190,16980344941),(1195,1085494518957596873),(1196,1657393389933256784),(1197,66800678634040638034854036),(1199,136904298930380),(1203,1035952721415782575),(1204,9187577558973267247304),(1205,136903694680233),(1209,132506252378321),(1211,1139543212648243404),(1212,977398780709625990),(1213,436899747295928380),(1214,1585329197751697425),(1216,136905573990569),(1217,11678121999),(1218,10588962571449663111190),(1219,53332219764758),(1221,50582501416982),(1222,563016481593032760),(1223,64877696352344),(1225,531483586076491855),(1229,1585329197751664719),(1233,1040445325121503367),(1239,134702725243050),(1241,436897547735482382),(1242,436897547668373521),(1246,436899747296067610),(1247,1040455772025503878),(1251,623993417178057513059625566343),(1252,12766200854577230307354),(1253,3407990),(1254,8670987639222433071242),(1256,68727396376664),(1258,1837521980254511180),(1260,1589839395724034140),(1263,6936876264897720742038662235111430),(1264,58829174169647),(1265,1062978719843991756),(1268,932356183070220359),(1269,69520909405732027682111622),(1270,1013416030574543001),(1271,1121523315976634537),(1277,1121530463808970968),(1282,8855446081008154804368),(1290,508963939007791184),(1293,68727396376656),(1294,224855966539786),(1296,1121528814205984976),(1297,157235464585233),(1298,1842129483595890698),(1301,1139543212648169641),(1304,1558314197728223261),(1305,1058448728514699406),(1313,139104395952333),(1316,7919058966),(1317,623994323983120669882763231311),(1323,111225787599529900205940815),(1324,30830486416546749686562822),(1326,1139547609688015048),(1331,66498742309027761852973196),(1334,7919329302),(1336,139103053611165),(1338,28723585139),(1341,14020088509751939129436),(1343,1842015679511912458),(1346,1121523315976626377),(1349,139102986346675),(1356,134702188298408),(1359,127008761258150),(1364,1117015867454570701),(1366,102816082534539),(1369,68727396114491),(1370,1044962122310992040),(1372,76171182131347189529133243),(1374,9298244509318174605513),(1376,9335043359743427674168),(1380,1085496717980852429),(1381,136903762043084),(1382,1121523315976560841),(1383,136903761952921),(1384,102816485367922),(1387,139103993299117),(1392,175930249584699),(1393,139104932823221),(1398,136905372663977),(1402,70729023424472431063023751),(1410,1058462474557808840),(1413,563008783803605009),(1414,6937391257021560563716393039151176),(1415,139103993299149),(1416,1139539913106686152),(1431,1121528813870399662),(1433,134702590951592),(1434,1121523315305160857),(1437,508963939007823951),(1439,1540294300385599510),(1440,1540294300385599558),(1443,1139547609419415733),(1449,1121523315305357481),(1452,106114953052305),(1453,12953485457),(1457,134155586912370),(1458,11142878382632477253646),(1459,134154512908402),(1463,1058448728716075162),(1469,27179311110),(1470,123709890822301),(1471,534854175943384603354314457224),(1473,129205167055002),(1475,132503232176296),(1476,119311374639250),(1477,71032915207958055708082318),(1478,1035924132972314758),(1479,124259378307186),(1480,32039412254177976394047494),(1481,99517816004722),(1486,1058470171071824010),(1488,990879889489027212),(1492,1585335795895246865),(1499,1040450824424702118),(1503,128655343083563),(1507,1121528814205796553),(1509,129207784546474),(1514,64876488024086),(1515,13825605647),(1516,190221686292539),(1518,1085496717980573866),(1519,1135039063265132714),(1525,16979435613),(1533,121510397894802),(1534,1139539913509134509),(1535,1139539913509036205),(1537,102816753819818),(1541,10469777501),(1543,1504261104783188038),(1544,1504261104783187982),(1547,16912228445),(1553,124258908258418),(1554,1058470170803527855),(1556,102816350888050),(1562,16174710959),(1564,1085496717980590253),(1565,9187577558973266985127),(1566,1585329197751697487),(1567,1657463765858132048),(1570,1558304301116940314),(1574,7896161342680993431751),(1575,1044962122310992039),(1576,102266662445191),(1582,1117024664621293736),(1588,102816485163155),(1589,136902150979737),(1590,1103511113872875695),(1594,9187582063122851659957),(1595,1062978720179241074),(1597,13824811023),(1599,1058473471284658290),(1601,1008925627905581208),(1602,106115020071065),(1603,15637840044),(1607,130305752514731),(1617,9298244509318241714317),(1625,70729835225346106966786186),(1628,139104395952301),(1629,13651122103080490647639),(1634,1761358),(1636,136347831410803),(1638,111612980969628),(1639,136353804386393),(1643,1841985993033531402),(1652,102816082665619),(1653,139104932995265),(1659,14362542103),(1660,1504330932227276814),(1671,136901614207129),(1675,12081029265),(1680,70729798237268071574225031),(1689,1558298802887548957),(1696,1860055372090916890),(1699,139104060121269),(1705,157235464855599),(1707,75264635291046463315312792),(1708,1135043453593067613),(1712,842271545871089778),(1716,102261091696727),(1719,7919378488),(1720,119305401188449),(1723,134702188167317),(1728,102815948292142),(1729,123159665131676),(1731,12550774938),(1733,1558314198265159709),(1734,106394622792065170369339409),(1739,1288077327485755417),(1741,1139547609419391129),(1742,15906275496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084366 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cfa09bcb410f21 0x4343c68137026a 0x218c35e844d0f22 0x215a086c4290b9e) (w 0x263413d810d1186 0x43601184290bba 0x175c43186bd167d 0x117c3c88cf7026b)) (q (w 0x10a4086879d0896 0x1543a9410d819a 0x186c09f817900ab 0x211c4c7830d03f2) (w 0x22f409a80f901f6 0x4de2eb88630d9a 0x2d0209cc0850f3d 0x218c35e8137826e))) (q (q (w 0x1e4c21487910bae 0x46c06141b5821a 0x1ec5d081710142 0x266c255878f0e82) (w 0xdfc23e8a430f32 0x2744423898f0f3e 0x1e7412c8a75111e 0x10a40da844708a6)) (q (w 0x1ee08687930046 0x299a050c5d700dd 0x128c30b8ae306ce 0x2b02061cacb088a) (w 0x46e21482db04f6 0x365c3c38231094d 0x27c0b141718216 0x89c0d18257006e)))) (q (q (q (w 0xf40188187045a 0x218c45e81710eb6 0xa43cf883d0d12 0x1e3c256879110d6) (w 0x8c43c6403d895e 0x643c6403d807a 0x8ec3c5812f008a 0xf43c38c7b1aa6)) (q (w 0x61c4318657117a 0x12b443584af0f1e 0x9ec2f18d6e807b 0x2a421f85ff0a2a) (w 0x89c3c681a3055a 0x13445be8231045a 0xf42568031030e 0x272c5708000808b))) (q (q (w 0x1bf437d86f50d22 0x1e6403c84d30f2e 0x8d43c681a304de 0x1e44118822d044e) (w 0x115467b82890f2a 0x1e3c022842908be 0x1e7c2568791095e 0x1e32022c03d0052)) (q (w 0x242c00c8cf7037e 0x278400040198cae 0x2a406b8b5b0f2e 0x2df428a85fb01d6) (w 0x178c3c7803109a2 0x1e1c2578c7b0032 0xa43cf803d008a 0x27e2568791030e))))) (q (q (q (q (w 0x278400082a916b5 0x74c1498797177e 0x22d44af8cf70a6e 0x31ec00c85e3013e) (w 0x1e3c01e80450f0e 0x1e7c2568791095e 0x49455c40198052 0xf60ba803b0a2a)) (q (w 0x1e2c01e8cc90065 0x1b3423a8bd9065a 0x218c23e8b7d093a 0xf1c2eb84d10f2e) (w 0x1e4400c810d03aa 0xc4256879f0f1e 0x660c38029095e 0x260a019ccf71215))) (q (q (w 0xf64858a4902b6 0x2fc019c4ad0065 0x1e3c00c87410116 0x9640894045895e) (w 0x85c28c409f90d6 0x1e6400c8741118a 0x1e5446088630d66 0x12bc5eb8032817f)) (q (w 0xce00c88c10306 0x3ec3ce80b908e9 0xec05983c70e72 0x22f435e86cd0f22) (w 0x242c1858863095a 0x2f5c23e849f16fa 0xcc257803f0f1e 0x1e5446080bf0032)))) (q (q (q (w 0x135c0364033821a 0x60c0d886e70f3a 0x1e4467b81d5144a 0xa401884ad0f3e) (w 0x4fc2be803309c6 0x22f400c87411446 0x1e3c00c8bd710c6 0x1654131800480db)) (q (w 0x2dec37284d70b1e 0x31c09f801b08e6 0x9a443d8c1106e6 0x1d045eb857d1446) (w 0x218c35988bd0f1e 0x1d041c787350e22 0x1b43cc80190f1e 0x6e257803309c6))) (q (q (w 0x6e00d85d70a31 0xaec34588bb0c11 0x3a43cf854b15c2 0x127c10440338b4e) (w 0x1d0400d809b0f3e 0x76c3cb406d8032 0x145c38581a90f0e 0x1f4533409b8f2a)) (q (w 0x26c16d828d0346 0x1934358826905d2 0x1e4467b84c10afa 0x116c225895f08aa) (w 0x1d0400d803f08be 0x2f5c036878d0312 0x23c2036c78f0032 0x5043c885db080e)))))) (q (q (q (q (q (w 0x1b423e811310f6 0x12bc3c78bd7071e 0x1d043c5801b0f32 0xaec397406d8032) (w 0x9cc2be879f101e 0x116c22a8cf716fa 0x1e3c00c874108be 0x72421f407d8036)) (q (w 0x178c287809b8022 0x178a059ccf71216 0x2bc0af80730442 0x1e2c3c6807d0166) (w 0x645eb806d0036 0x143c145872680fb 0x6c03e80730bc6 0x12bc256801900da))) (q (q (w 0x219c00c8bd680db 0x218a03ec4af0f16 0x22f428c806d10d2 0x21ec3c5407d80fa) (w 0x12bc00c8072815f 0x5a2036c06d10d2 0x9a4034879505d2 0x1d042b8838f0982)) (q (w 0x1a65eb878f0f22 0x764157820d03f9 0x2d4009805d02da 0x6c03e85270b0a) (w 0x1760188019007e 0x33e40cd83891191 0x1e6402e85590f2e 0x4bc09f861b00d2)))) (q (q (q (w 0x45c06380fb0d62 0xa43cf890b0c32 0x1e441a3878f17ae 0x113422e8457095e) (w 0x1d0401f845f116a 0x4f202ec01b0032 0x2af44c984dd0782 0x10b434f40698f2e)) (q (w 0x22b409f862913be 0x45c1c180c701f6 0x29c177890b0e6a 0x35c627828480e7) (w 0x1cc3ca851104fa 0x1d043ce809f00d2 0x1e3c4b9830b08fa 0x1a6256879117ae))) (q (q (w 0xab40af8d9d178d 0x64257897300d2 0x126424f801b00fa 0x1a602e8b7d08ba) (w 0x35bc13282c70a19 0x426088f705ba 0x2f5c089838f0f22 0x6fc25788c50f1a)) (q (w 0x1f414f801b0bba 0x1e7c5be830b0e82 0x5ba039c799093e 0x1e5467c8373065a) (w 0x1e4430c80a70d62 0x1e3c5eb8113071e 0x1e6403984af013e 0x17424f849d00d2))))) (q (q (q (q (w 0x17600d80190e82 0x56455a4069808a 0x145406b8b5300e7 0x1943ca80010f2e) (w 0x1e4467b84c11216 0x23145eb8113071e 0x2df4257879f08b6 0x1d0403e829f093e)) (q (w 0x3fa04fc01b0f32 0xcb463f80d70a2e 0x22bc1b982e90f2a 0x194358879704d2) (w 0x15f4045838f0c9a 0x112c3c88cf7118a 0x1e64034809f007e 0x17400d80190e82))) (q (q (w 0x242c05680008037 0xa4257879f17ae 0x12b467b8791053e 0x6c02e807d0032) (w 0x11200dc05d008a 0x2ca01fc01b0306 0x645eb84ad0996 0xfc00d81890306)) (q (w 0x401e403f895e 0xa43cf80e10f2e 0x2f5c0c4807d053e 0x1e64257878f071e) (w 0x1e4400c8741007e 0x6c0c184ad19ee 0x6e06b81588033 0x210c02682b10f05)))) (q (q (q (w 0xfe11a8002807b 0x308a022c31b176d 0x9dc6bb80ef01aa 0x1bbc285404d87f2) (w 0x20ac2f583150d3a 0x1cd4423834d091a 0x1e7412c8cc9131e 0x1e4c21484e3165e)) (q (w 0x17606c8799021a 0x175c12c8acb0f21 0x4346b8879280cb 0x2b2c050879080d3) (w 0x4343c98acf0eb6 0x1a4c1e38b0c80fb 0x186c0fc408b83f2 0x2861c68cc4813f))) (q (q (w 0x6040c284670e82 0x11f442380230236 0x1e7c03e879d131e 0x194086879313a2) (w 0x111c22440a78852 0x29c3c681370f22 0x20f403e88ad0d12 0x4343c984290e6a)) (q (w 0xc099406580ca 0x30fa03ec065021a 0xe2c4cd86d9121a 0x4043cc8cc50f3e) (w 0x4343c982e105ca 0x8c25181b50852 0x1a4053c0650f3e 0x237c5b2837480d3))))))) (q (q (q (q (q (q (w 0x1b7c369808d0ce2 0xdfc1d684bf0e82 0x12c42ac878f1442 0x10a43cc867500ba) (w 0x1e1c032810d0f26 0x23042ea807d014e 0x17603485d70f22 0x13fc0d28c7b0431)) (q (w 0xdac3c38a150a06 0x266c36f86710716 0xba463d837480fb 0x1a4460878700fa) (w 0x1b4c46f838b06d6 0x17408687931336 0x175c2c9405d8852 0x1743c7406980d2))) (q (q (w 0x128c159405d80d2 0x4bc5c1879680d3 0x1e3c03ec9b51616 0x1d04034879f0962) (w 0x226a034c793030a 0x19d2046cb8303c2 0x36427d850314ae 0x1b64486808d0f2e)) (q (w 0x274433c85d51182 0x2304067408d8f1e 0x3042a4855d03a6 0x1e7c25186170506) (w 0x10a4258841d011a 0x19408687930046 0x1a40cc808d80ba 0x8c214813308ca)))) (q (q (q (w 0x19417282e1021a 0x284423406980ba 0x1e4c21482591552 0x6d2050c065021a) (w 0x5fc3a080a108a6 0x1d02034c02300d2 0x2343cf878f00fa 0x6d422980c30962)) (q (w 0x4343c980230852 0x4ca011c06900ba 0x1a4032810d00f6 0x24466240238046) (w 0xe4c04c406990f6 0x1a4314861b035a 0x29b423f80f501e6 0x1a64c7884710f6))) (q (q (w 0x243415a894d0029 0x1e5a00ac99b0db2 0x1e7c00a8333161e 0x5623e848303f2) (w 0xa8c153820303c5 0x545ec8c450b1a 0x227430d86270cca 0x1b7c36980f30c62)) (q (w 0x1e641c5899b1066 0x2f5c04a8091046a 0x1a40a084b10f1e 0x1e2c0da84530eb6) (w 0x1e4c03282130046 0x5602e8429021a 0x20043cc838b1989 0xdfc36986790f3e))))) (q (q (q (q (w 0x5443389b3101e 0x10a40a080691182 0x84c032810d0f26 0x1d6c011878b00ba) (w 0x64a00ac1b508a6 0x1e7c12c84b11486 0x2aa44c7847d13a2 0x1e4c214801504b2)) (q (w 0x1e4a00ac065021a 0x12fa011c78f0322 0x302c1bb405d9172 0x4459989fa80cb) (w 0x1f9a034c22f0452 0x1c743e1407b9ab2 0x1c8c0fa407d80b6 0x10e43d3408d8d22))) (q (q (w 0x28647188628133 0x29e1d2818d09a1 0x1e82056c8e51005 0x104a02dc07d00b6) (w 0x244a02ec43100ba 0x261203ec37d095e 0x14428280990862 0x534308825102ca)) (q (w 0x14fc64781510102 0x25a413581b7040e 0x7dc2f184af0006 0x3c403e832d0686) (w 0x1c05587910782 0x424012802d0056 0xb8c0888bfb1712 0x36c1ea83eb05ca)))) (q (q (q (w 0x323c023852680fb 0x7dc012837d0a7e 0x3562023c02d0056 0x1b4c20984bd0862) (w 0x206325880f115a 0x176040805d1041 0x1fa43d3814110f9 0x160c2fd805d0f6e)) (q (w 0x8cc0e9804706fe 0x6dc01580f104d6 0x2ac3c883c10006 0x25045c484af05c6) (w 0x2fec1ea83eb00fa 0x44401581f70bc6 0x11e06d8109005a 0x13fc040c4dd04f1))) (q (q (w 0x348411785831252 0xd0c1be800304d6 0x94016802b000e 0x2ac03e84af008e) (w 0xf5417281110212 0x204690404781b6 0x10c44bd407d800e 0x243c3c6805b00a2)) (q (w 0x944545812d02fe 0x146156814d0492 0xdf4308837f00b9 0x8c4028853f0a76) (w 0x29c0018d17055a 0x13fc03e81b70f26 0x345c156886b0a52 0xfc001822d04d6)))))) (q (q (q (q (q (w 0xfb41f58047014e 0x2fec1ea811105c6 0xb400f80251712 0x4243c880ab0056) (w 0x12c406d83c101e2 0x9621c878a803f 0x1d043cc897d0f25 0x1b6c5d4402d8da6)) (q (w 0xb941ea403f92b2 0xfe1cc803e808f 0x1e643cb87410f3e 0x16e14e84dc80a3) (w 0x7c45fe84050345 0x55a00dc0d70036 0x1d412e405d971e 0x273203ec2711532))) (q (q (w 0xb940b483410026 0x84403e815705c6 0x71c06b84af043e 0x240fb81b318fe) (w 0x1f41084013800e 0x35c009816b095a 0x7dc0048c7f038e 0x84412f82408013)) (q (w 0x2e72009c0d703d2 0x9f4009800b043a 0x35c4df821f095e 0x2600481f718fe) (w 0x5244f7822100e5 0x2c1ea81e90052 0xc6418e82fd0682 0x41c11182e705f2)))) (q (q (q (w 0x4e00480d71796 0x4c0a6825f0541 0x1c182407d81ae 0x88c07684af0682) (w 0x4c17180091796 0x87c182408181ae 0x31dc5ee84af138e 0x4c17180091796)) (q (w 0x1f4040805f01ae 0x14a403981e88133 0x31dc04c856f033a 0x35c00982e31796) (w 0xd02009c08100fa 0x88c009800b095e 0x2e01480d71796 0x2c12009c41b1899))) (q (q (w 0x17cc0d4407385f2 0x4c5b18149095a 0x4e014800901ae 0xc1403a8c511845) (w 0x12b40d18157189a 0x2406b80c513de 0x47400640138026 0x4c0a48c4d0606)) (q (w 0x35c03989e305c2 0x53c03580290012 0x12bc4f140738016 0x1ce06b807305ca) (w 0xb8c10f857f0351 0xa4172816f095e 0x1ce00580730a7a 0x4c0a4821f1899))))) (q (q (q (q (w 0x4e03980290012 0xc740e1821d1569 0x2c00480d7153e 0x2425780128013) (w 0x24409f81788013 0x4e0798cd68017 0x12ca039c13b14fd 0x28cc0dc4075843e)) (q (w 0x40c173407d90b2 0x116402d81568103 0x87c04180e9037a 0x23f43ff405b852e) (w 0x1b4c25f89d1131e 0x10a43c98091907a 0x401987988133 0x2643cf878d0f2e))) (q (q (w 0x73430085fd0f22 0x87c117822b045a 0xce001829700b6 0x1edc3f48ab30f4d) (w 0xaaa02dc5e30122 0x7cc0ac809981c6 0x18042fe842900b6 0x8ac11681cd02ce)) (q (w 0xc0198239045e 0x25aa019c297043e 0xce14b803308be 0x292a02dc01903c9) (w 0x1e442f1823d0512 0xcc67b802900b6 0x7343008429043e 0x1fa053c8c50392)))) (q (q (q (w 0x16c0ce823d0032 0x25e4003834506d2 0x15a405384ff016e 0x12bc0188029033a) (w 0x180426181c3043e 0x79203fc1c9039a 0x1fc11f8ca314ce 0x180426584c308aa)) (q (w 0xcc0cf81c9039a 0x231203fc0310052 0x178c115878717aa 0x1fc004805b19ee) (w 0x1e2a03fc033043e 0x10340de40a794da 0xfbc52e40ab849a 0x20c641804508ca))) (q (q (w 0xcc03f80ab038a 0x2e3c1364045843e 0x11426e40ab843e 0x1e4a022c0830156) (w 0x87c2f187910112 0x20c6418045020e 0x11603f8033043e 0x1e4a02ec21f00b9)) (q (w 0x1e7a041c79f0cf2 0xc845e340898cf2 0x48453d84650f32 0x17f42b687970b4e) (w 0x178c45d8517020e 0x120c33c89d10daa 0x10a40ce87930f3e 0xcc0e4821f1906)))))))) (q (q (q (q (q (q (q (w 0x1d6a055c04500fe 0x276433c40b38866 0x35c4f740b58906 0x116022879e816f) (w 0x218c3cb80b70bc5 0x223c10f87990a96 0x169c21980b50cf2 0x1d6c10f87911302)) (q (w 0x11401980ab15da 0x1e4a019c07f0f26 0xcc10f886b0262 0x28cc1bd8154808b) (w 0x9e461282c30346 0x5c52c40ab843e 0x28421780530276 0x175c09a890b1492))) (q (q (w 0x34c1254053878e 0x7bc122405f80be 0xbc013837c816b 0xbe10f8278804f) (w 0x136205bc5d509e1 0x68405a40b98baa 0x2fe07b811e816b 0x30606c8a8514b9)) (q (w 0x4c48580731491 0x218c45e800b035a 0xe840604013998a 0x12b4258807515ae) (w 0x5e404a82b680e7 0x1e6433a809a8183 0x13fc17e8b108137 0x26040e280d90b7e)))) (q (q (q (w 0x2b8c14c851713de 0x96400a82d108fa 0x12c403a80131182 0x190a061c10b095a) (w 0xe2c25e86df0d22 0x120c061879e818b 0xb4404d8cc5018a 0x17544608259002a)) (q (w 0x12b425880750026 0x120c59d40c38216 0x31e28180c58f3e 0xe843b784851675) (w 0x2d1c2df81a305ce 0x140c28a8517018e 0x26c06185ff0c02 0x17540858cc505a2))) (q (q (w 0x4c00a82591182 0x26e25684b100ea 0x1e1c3b7809703f5 0x68c17382250742) (w 0x3142ff8b470b7e 0x1e6428185150716 0x545a980110c02 0x219c05a878a8023)) (q (w 0x25c02c8bd6816b 0x16636f8855016a 0x15c41c58c3d0162 0x1e62058c79f0906) (w 0xa340d180b10e4e 0x9645a98cc50022 0x1d400988c1002a 0x1dba05ac4ad0962))))) (q (q (q (q (w 0x17d40fd861514e2 0x8943c38ab5012e 0xa340d180d9150a 0x1d400a8b530022) (w 0x1e641c584ad0962 0x30f204bccc519d6 0x157c30b847d00b2 0x2d46758799012e)) (q (w 0x2d4c008828d0346 0x96400a809b0f1a 0x1d40098cc51182 0x27a008c4ad0962) (w 0xdc41b98017061e 0x4e005813b08e2 0x3241e587071261 0x29240bc809501fa))) (q (q (w 0x286c00580130f3e 0x12c403a8cc50022 0x22f442384ad07fa 0x210c23e88630d66) (w 0x68c56b87968017 0x1e7c1878d9b181e 0x11f41ee848305be 0x1b4c25e84bf0702)) (q (w 0x4e326880f0d62 0x1dbc6cd80730345 0x11f424184850f3e 0x96400a88c1166a) (w 0x5e25684b100ea 0x1660fd822717ad 0x3640a0809d0f15 0x29c41858a850182)))) (q (q (q (w 0x68c02c876f00e6 0x2cd400980031b36 0x173c12c80151182 0x5c25e86d511ce) (w 0x3314008875b0016 0xff425884ad00ea 0x2c411487988027 0x18040638674802f)) (q (w 0x4c00b81a3051e 0x230412c8015166a 0x1d6c001800b0baa 0x12c403a8cc50022) (w 0x1dc001400b895a 0xe2c25680110eb6 0x1e4c662800b071a 0x2a45b3400b895a))) (q (q (w 0x2c3c840119726 0x4c05987928027 0x249c1f481ce802f 0x360202cc00b03ae) (w 0x1ce5248bd5025e 0x68a03bc00b199d 0x141204ac5d700e6 0x175c43188bd00da)) (q (w 0x5c67b800b0f22 0x249c0d3406d8016 0x1060058040812f 0x1e1c05f870b0fd5) (w 0x365c04a80b903aa 0xba443186bd117a 0x23142eb83c70142 0x25c0058791019a)))))) (q (q (q (q (q (w 0x10a40368041025e 0x5c0058cf700ee 0xccc01240418eb6 0x1e2c53683ff0f2e) (w 0x29a012c0130012 0x231400580250bc6 0x5c020801301ee 0x9d45ac8118804b)) (q (w 0x1e3c00c82210012 0xc4320879f0002 0x1fc00984af0052 0x4bc04b4031853e) (w 0x23140398a490346 0x1fc00980f70062 0x5c2148077004a 0x1ba00bc75b0082))) (q (q (w 0x96005879110d2 0x1e4a020c1390f19 0xa243ca4025804a 0x2922036c4af0f1e) (w 0x1e742e980190286 0x940058cf70026 0x3dc09a40258eb6 0x35a2039c0170026)) (q (w 0xa94105847d00b2 0x202cc0a90066 0x355c10440018692 0x1e7c07480590532) (w 0x1e4c4c3876f0002 0x9401980170016 0x4c07b807300b6 0x16623e82088003)))) (q (q (q (w 0x4c000806f0f25 0x68a000c07300b6 0x1ce612837b1466 0x79c32e8d610555) (w 0x2d04186808a80ef 0x218c4c788470d7a 0x1b7c42a850480ff 0x24d2045c90f0976)) (q (w 0x614087801d00ce 0x4416d87930116 0x11941f383f3039e 0x143c27a8d57042a) (w 0xa3403c805d0a2a 0x9413a80a90516 0x1e4467b84b3026a 0x1e4a008c0170016))) (q (q (w 0x214104847d1ad2 0x260c0bd40678f22 0x20c36f822510aa 0x440d18067046e) (w 0x1e4467b81350066 0x2c00b80250002 0x178c03787908003 0x63c980010016)) (q (w 0x33dc3c880170269 0x23c51840118016 0x1e5c00c878f0ede 0xa400487910f3e) (w 0x4008800b095e 0x5c0008cf700da 0x63ad800b0f22 0x7e4004c85b0c35))))) (q (q (q (q (w 0x5e00588b68023 0x1e4a012c00b0965 0x2c121806780fe 0x138c009802506d6) (w 0x25c10d406d802e 0x1e442eb80a680df 0x2924097806f0016 0x2c3c885d70006)) (q (w 0x40368429166a 0x1d4c5c8817880f3 0x218c36688bd05ea 0x2e0c35240838bae) (w 0x3e42958083025e 0xcc423a408b81f6 0x18a430d89d503f2 0x10bc045879710b6))) (q (q (w 0x100407c80fb0f26 0xc012836b00f2 0x175c43186cd0002 0x8a03cc00b0f22) (w 0x4001801500d2 0x2c3c885d700da 0xdac033402380f2 0x1e442eb80790046)) (q (w 0x2f7a011c4e30016 0x51c634406797fe 0x6ec63a85fe80d3 0x1d3c56781a3051e) (w 0x262c3c5406d8002 0x351c073812901e2 0x68c194847d0886 0x28ac4408527006a)))) (q (q (q (w 0xcb41bc897705b2 0x2b241b58557110e 0x8c09280251872 0x26f201ac0010006) (w 0xf1c45b8141182e 0xd4009800b0f16 0x2274046878c806b 0x1e7c2418bd90d9e)) (q (w 0x1b401a4079878e 0x49461c80251592 0x1e4c00080030046 0x39c00a8128806b) (w 0x216402581b70042 0x1cc601837b00fa 0x30e401a81f3184a 0x4940008003004a))) (q (q (w 0x7ac03340158046 0x3e407d8082806b 0x1e2c45b814108d2 0x4c1b5852b0016) (w 0x321c300404b804a 0x366c00081a3052e 0x5401a801300f2 0x40018023024a)) (q (w 0x12c005878b036a 0xdc31940138f26 0x93c03e86150b2e 0xde40cf82af135e) (w 0x3094039815906f6 0x5401a801303e6 0x4940008003004a 0x28744ea40138046))))))) (q (q (q (q (q (q (w 0x5603f805305ea 0xd628180b70cf5 0x27aa01bc02b15e9 0x15c300803b0b06) (w 0xdac21480171a1e 0x8c0518b8d00d6 0x9400380010006 0x211c4f48b408097)) (q (w 0x28c5c6806b0096 0x1e440008003000e 0x8c12388630d7a 0x242a003c0250016) (w 0xa3c072812901e2 0x68c0248087001a 0x91c0008003171a 0x4c0ff800b0046))) (q (q (w 0x4a407381968097 0xdc010828f0256 0x8d40258d210346 0x5c0af80570076) (w 0xdac00080030852 0x860098007004a 0x2c0118247015d 0x7fc0118b8d010e)) (q (w 0x40018013000e 0x185c01a8584806f 0x694013834306b2 0x11f41bf80371a42) (w 0x844c788470f2a 0x1cd43748025000e 0x8c12380010006 0xc114800b0026)))) (q (q (q (w 0x1ba003c7930002 0x218c45e8177025e 0x216c13080048043 0x3ec3cb81a3073e) (w 0x57c010840101f2 0x1e440008003116e 0x218c366829f0016 0x1621489cb03ba)) (q (w 0x1e4407c80110f2d 0xbb417984090d9a 0x4609a898f1682 0x8a43c88795000a) (w 0x1af400380010006 0x2c011824710c6 0x22002c7930026 0x29b40fc80f901f6))) (q (q (w 0x91c1e3878b022a 0x1b343cb800b0f22 0x8c009824710c6 0x143cc86390016) (w 0x2c3c88023048e 0x100c01040058f26 0x1ba42fd89810a06 0x32ea003c4290e6a)) (q (w 0x22dc43280070b4e 0x272c0ee80010006 0x1e0058791048e 0x8c0098795000a) (w 0x218c35e87950022 0x1e440098023048e 0x1c2002c7930016 0x362c3b740098032))))) (q (q (q (q (w 0x1b34014879f0032 0x2c3c885d710c6 0x8cc002c0050023 0x5402a887a8027) (w 0x1b343c9878b0d4a 0x563c885d710c6 0x34cc44e82310059 0x2c3c883c7090a)) (q (w 0x1dba010c0050f26 0x43c580210cfa 0x24442a24021800a 0x3746668b8b06fa) (w 0x2140f982250cfa 0x8400280010016 0x86009800b0966 0x54a011c67d0001))) (q (q (w 0x84012c0010456 0x138c00a4021800a 0x5600584b306d6 0x1e64020803f0e81) (w 0x62c3cb800b05a2 0x68c00280010b62 0x540d5822b004f 0x1401087930026)) (q (w 0x8ac0d589ec802b 0x2722016c001000a 0x218c366802d069e 0x8400a84af0046) (w 0x2c00287910bae 0x23143288008802b 0x2c3c885d70013 0x400a80030f0e)))) (q (q (q (w 0x1e440328792802b 0x1433e834f0016 0xa010c0010006 0x263a009c0010026) (w 0x5643c98795000e 0x40018125010a 0x175c00a80210026 0x1e00580050f22)) (q (w 0x1c4878291004d 0x49400981590f26 0x840d5800b010a 0x40018005002a) (w 0x2c6c140058022 0x1e2c065876e800f 0x2b404840118f26 0x2c113820f0c2e))) (q (q (w 0xa92009c0010006 0xd2408a879f08fa 0x1e44002878b0f26 0xe544ef40158016) (w 0x24dc3cc82e9009e 0x6bc11784ff050a 0x1e4400281a3190e 0x32e400940218016)) (q (w 0x1e7c23e84bf0042 0x45436986bd116e 0xbd404380fb0692 0x29b43c9883d10c6) (w 0xc3c5814110f6 0x2c3c888690002 0x2040064013802a 0xcf4564862b12ae)))))) (q (q (q (q (q (w 0x5600280d700be 0x1b543cf82bb0401 0x1e3400b8089000a 0xa9423e8114802f) (w 0xf8c3ce4021800a 0x22dc3cc80278f2a 0x5c3028021186a 0x1e4400280010006)) (q (w 0x1e4c3c580130016 0x45402c879e8027 0x1e443c980050692 0x4e009878b0016) (w 0x21a40008c850021 0x233c009800b0f22 0x4600980010006 0xcc00381cb0001))) (q (q (w 0xc00980050022 0xa5430a40078002 0x46002800b01a6 0x20e2009c22f170e) (w 0x65a00bc79110d2 0x118c0938129017a 0x41405d839b157a 0x764007817301a2)) (q (w 0x10c568822f0016 0x1d40038013002a 0x2e1c0008003000a 0x3e0008003045e) (w 0x2c008890f002d 0x345c0014013800e 0x12ac40c40158002 0x5c3698861096e)))) (q (q (q (w 0x1e44434883d007a 0x4c00a800f0016 0x22dc36184ba801f 0x1c646a0879e802b) (w 0x5403d84310bd6 0xd0c0238b670b4e 0x160c281837d065a 0xc0405281b309fe)) (q (w 0x7645568257025e 0x2b44034801101ae 0x1c3c88869005e 0x1d4117800f0016) (w 0x2e1c0008003000a 0x460008003045e 0x13fc62e8cb30a51 0x95c18080a50366))) (q (q (w 0x1400d819f155a 0x6e4d18256802b 0x5400281a303ce 0x95c18081d0802b) (w 0x1d40078011002a 0x1c0008003000a 0x2a40828b88801f 0x1c00581cf055a)) (q (w 0x46000800f000a 0x1401980e903ad 0x1404c85fa802b 0x2642fe402183ce) (w 0x1b7c34882d704f6 0x13d401084290976 0x79c4d1878d00ee 0x1403a80330346))))) (q (q (q (q (w 0xc0088015121e 0x86003800f0002 0x4245bf81230541 0xb600280010016) (w 0xd600282550125 0xb40ca85f700b9 0xd408481970092 0x1401981a303ce)) (q (w 0x2c00380010006 0x268c0108acd044e 0x1d400881a303ce 0xcc00080070006) (w 0xab2008c005001e 0x2c0e780691712 0x1d2010c0050002 0x400181e70036))) (q (q (w 0x1c00880210346 0x3e002800f0066 0x2d9c06f81450295 0x2b4426e8c6d16de) (w 0x52a008c005005e 0x68c0a28d8719d2 0x374519401b8022 0x8600d84dd03e6)) (q (w 0x118c1a18a0505f5 0x1340968aa9171e 0x65c0ca801f16c6 0x29411680390392) (w 0x2ac03a800b001a 0x40018005000e 0x21843028026803f 0xf400b817d096e)))) (q (q (q (w 0x84117801f1852 0x4400d8791028a 0x4001800500ea 0x3c0058809000e) (w 0x1400d80748023 0xcc00380010006 0x4600780050022 0x140178ad112cd)) (q (w 0x5840ae895a8037 0x24400083a10c2e 0x10c4006801d0056 0x1e440ec879d0536) (w 0x1f8467482290bc6 0x79c03a820f044e 0x4400d800b0346 0x40018007001e))) (q (q (w 0x178c031400d800a 0x33a400e8c3b04f6 0xaac07180750452 0x6c00581a303ce) (w 0x1c0008003001e 0x142008c00d000a 0x3400a80110156 0x6c0d18229044e)) (q (w 0x40018007001e 0x2fac2bb400d800a 0x1c043a083991b1a 0x202441e87990da6) (w 0x8bc022800b0f22 0x3c0068033045a 0x1e4c0008003000a 0x1840548012801b))))))))) (q (q (q (w 0x5a007c007000a 0x89400781a30066 0x243c00280010006 0x2c003800d010a) (w 0xc00680230f26 0x1402d80038002 0x2c635886a800f 0x360018001031e)) (q (w 0x143c5825b0edd 0xa4003800d0f3e 0x3600180190006 0xc2007c0250005) (w 0x4005886b116a 0x60068003000a 0x400780090f0d 0x3000e))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h31 h55 h61 h64 h79 h88 h91 h94 h95 h109 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2084366 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4165,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1076,Z2174,(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z296 u66 66),Z1411,(R u45 Z2331 45),Z3595⟩,⟨Z547,Z1791,(R (R Z2646 u119 119) u123 123),Z3826⟩,⟨Z815,Z2013,(R u88 Z2901 88),Z3958⟩⟩,⟨⟨(R u65 Z117 65),(R u88 Z1161 88),(R u111 Z2207 111),Z3321⟩,⟨Z333,Z1455,Z2374,Z3642⟩,⟨Z610,(R u98 Z1836 98),Z2693,Z3868⟩,⟨(R u82 Z910 82),Z2044,(R (R Z2960 u123 123) u125 125),Z4050⟩⟩,⟨⟨Z185,(R u88 Z1227 88),Z2242,Z3452⟩,⟨(R u88 Z399 88),Z1512,(R (R Z2461 u16 16) u64 64),Z3726⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1900 u97 97) u109 109),(R (R Z2747 u119 119) u125 125),(R (R Z3901 u27 27) u91 91)⟩,⟨(R u18 Z985 18),Z2064,Z3004,Z4077⟩⟩,⟨⟨(R u65 Z231 65),Z1288,Z2269,Z3500⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3765⟩,⟨Z704,(R u98 Z1944 98),Z2789,Z3928⟩,⟨(R Z1044 u17 17),(R u34 Z2132 34),Z3075,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1108 82),Z2185,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u15 Z308 15),(R Z1418 u27 27),(R u45 Z2337 45),Z3614⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1796 u97 97),Z2665,Z3830⟩,⟨Z819,Z2018,Z2915,Z4032⟩⟩,⟨⟨(R u65 Z127 65),(R u88 Z1212 88),Z2223,Z3327⟩,⟨(R Z350 u79 79),Z1490,(R Z2378 u109 109),Z3665⟩,⟨Z615,(R u98 Z1841 98),(R Z2699 u114 114),Z3877⟩,⟨Z936,Z2051,Z2966,Z4059⟩⟩,⟨⟨(R Z190 u66 66),(R u88 Z1231 88),Z2254,Z3462⟩,⟨(R u1 Z420 1),Z1516,(R u111 Z2466 111),Z3737⟩,⟨Z652,(R u34 Z1906 34),Z2753,Z3907⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u45 Z2077 45),(R Z3015 u114 114),Z4108⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),Z2274,Z3536⟩,⟨Z498,Z1746,Z2602,Z3787⟩,⟨Z719,Z1955,(R Z2801 u114 114),Z3937⟩,⟨Z1052,(R u98 Z2148 98),Z3091,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1121 82),(R Z2192 u47 47),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z315 15),Z1437,Z2345,Z3619⟩,⟨Z597,(R u34 Z1802 34),Z2679,Z3837⟩,⟨Z823,Z2025,(R Z2934 u61 61),(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨Z139,(R u88 Z1216 88),Z2229,Z3339⟩,⟨(R (R Z378 u16 16) u24 24),(R (R Z1498 u94 94) u125 125),(R u127 (R u111 Z2425 111) 127),Z3684⟩,⟨(R u15 Z620 15),(R u45 Z1860 45),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨Z953,Z2055,(R Z2990 u50 50),Z4064⟩⟩,⟨⟨(R u1 Z195 1),Z1235,Z2258,Z3467⟩,⟨(R u65 Z437 65),Z1606,(R Z2487 u128 128),Z3756⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1918 34),Z2767,Z3914⟩,⟨(R u82 Z1012 82),Z2100,(R u63 Z3023 63),Z4112⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1323 82),(R u45 Z2285 45),Z3543⟩,⟨Z512,Z1764,(R Z2616 u55 55),Z3800⟩,⟨(R Z723 u94 94),(R (R Z1979 u47 47) u55 55),Z2859,Z3945⟩,⟨Z1063,(R u98 Z2157 98),(R Z3096 u64 64),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1154 u24 24) u31 31) u55 55),(R u111 Z2197 111),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨Z323,(R Z1441 u91 91),Z2368,Z3635⟩,⟨Z605,(R u98 Z1826 98),Z2683,Z3858⟩,⟨(R Z828 u79 79),Z2031,Z2947,(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨Z175,(R u88 Z1223 88),Z2235,Z3375⟩,⟨Z392,Z1503,(R (R Z2456 u47 47) u64 64),Z3716⟩,⟨(R u15 Z630 15),(R Z1875 u33 33),Z2732,Z3885⟩,⟨(R (R Z967 u81 81) u91 91),Z2060,Z2997,Z4073⟩⟩,⟨⟨(R u1 Z212 1),Z1271,Z2265,Z3493⟩,⟨(R u65 Z446 65),(R u88 Z1649 88),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3761⟩,⟨(R Z697 u16 16),(R u98 Z1937 98),Z2782,Z3918⟩,⟨Z1037,Z2117,(R u63 Z3035 63),Z4120⟩⟩,⟨⟨Z287,(R Z1337 u94 94),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3585⟩,⟨(R u15 Z525 15),Z1778,Z2636,Z3808⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u111 Z1986 111),(R (R (R Z2884 u24 24) u55 55) u64 64),Z3952⟩,⟨(R Z1070 u81 81),(R u98 Z2163 98),Z3117,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4167,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1081 18),Z2179,(R Z3123 u128 128)⟩,⟨(R Z298 u66 66),Z1412,(R u45 Z2332 45),Z3596⟩,⟨(R (R Z559 u79 79) u91 91),Z1792,Z2647,Z3827⟩,⟨Z816,Z2015,(R u88 Z2904 88),Z3959⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1181 u95 95) u119 119),(R u111 Z2209 111),Z3323⟩,⟨Z342,(R (R Z1470 u31 31) u61 61),Z2375,Z3644⟩,⟨Z612,(R u98 Z1837 98),(R Z2695 u114 114),Z3873⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2045,(R (R Z2961 u123 123) u125 125),Z4053⟩⟩,⟨⟨Z186,(R u88 Z1228 88),Z2247,Z3456⟩,⟨Z401,Z1513,(R u111 Z2462 111),Z3729⟩,⟨(R u45 Z637 45),(R (R Z1903 u97 97) u109 109),(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨(R u88 (R u82 Z997 82) 88),(R u45 Z2065 45),Z3007,Z4078⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2270,Z3521⟩,⟨Z486,(R u98 Z1736 98),Z2594,Z3771⟩,⟨Z706,(R u98 Z1948 98),Z2793,Z3934⟩,⟨(R Z1046 u17 17),(R u34 Z2134 34),Z3081,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2186,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u15 Z309 15),Z1432,(R u45 Z2339 45),Z3615⟩,⟨Z565,Z1799,(R Z2670 u50 50),Z3831⟩,⟨Z820,Z2019,Z2922,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u88 Z1213 88),Z2224,Z3328⟩,⟨(R Z351 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2379 u109 109),Z3670⟩,⟨Z616,Z1850,Z2700,Z3878⟩,⟨(R (R Z941 u17 17) u27 27),Z2052,Z2971,Z4060⟩⟩,⟨⟨(R Z191 u66 66),(R u88 Z1232 88),Z2255,Z3463⟩,⟨(R u1 Z421 1),Z1519,(R u111 Z2468 111),Z3738⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1910 34),Z2755,Z3909⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u45 Z2083 45),(R Z3016 u114 114),Z4109⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1308 18),Z2275,Z3538⟩,⟨(R Z507 u66 66),Z1751,Z2604,Z3793⟩,⟨(R Z720 u94 94),Z1958,(R Z2802 u114 114),Z3938⟩,⟨Z1053,(R u98 Z2151 98),(R Z3092 u64 64),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,(R Z2193 u47 47),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z317 15),Z1438,Z2348,Z3620⟩,⟨Z598,(R u34 Z1810 34),Z2680,Z3848⟩,⟨(R Z825 u79 79),Z2026,(R Z2935 u61 61),(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨Z141,(R u88 Z1217 88),Z2230,Z3341⟩,⟨Z383,(R (R Z1499 u95 95) u125 125),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3686⟩,⟨(R u15 Z621 15),(R u45 Z1866 45),(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨Z962,Z2056,Z2992,Z4067⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1256 u17 17) u27 27),Z2259,Z3488⟩,⟨(R u65 Z440 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2488,Z3758⟩,⟨Z671,(R u34 Z1923 34),Z2768,Z3915⟩,⟨Z1023,Z2106,(R u63 Z3024 63),Z4113⟩⟩,⟨⟨Z275,(R u82 Z1328 82),(R u45 Z2294 45),Z3559⟩,⟨(R u15 Z513 15),Z1766,Z2623,Z3801⟩,⟨(R u15 Z735 15),(R (R Z1982 u47 47) u55 55),(R (R Z2880 u55 55) u64 64),Z3946⟩,⟨Z1064,(R u98 Z2158 98),Z3111,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1155 u31 31) u55 55),Z2198,Z3317⟩,⟨Z329,(R Z1442 u91 91),Z2369,Z3637⟩,⟨Z606,(R u98 Z1827 98),Z2690,Z3860⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2040,Z2948,(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨Z176,(R u88 Z1224 88),Z2236,Z3385⟩,⟨(R u88 Z395 88),Z1504,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3719⟩,⟨(R u45 (R u15 Z631 15) 45),Z1881,Z2733,Z3886⟩,⟨Z970,Z2061,Z2998,Z4074⟩⟩,⟨⟨(R u65 Z225 65),Z1280,Z2266,Z3495⟩,⟨(R u65 Z447 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2525,Z3762⟩,⟨Z698,(R u98 Z1938 98),Z2783,(R (R Z3923 u27 27) u91 91)⟩,⟨Z1038,(R u34 Z2119 34),(R Z3042 u27 27),Z4121⟩⟩,⟨⟨Z288,Z1394,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3586⟩,⟨(R u15 Z530 15),Z1779,(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u111 Z1999 111),(R (R Z2885 u24 24) u64 64),Z3955⟩,⟨(R Z1071 u81 81),Z2166,(R (R Z3118 u123 123) u128 128),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1094 18),Z2180,Z3177⟩,⟨(R Z299 u66 66),Z1413,(R u45 Z2333 45),Z3602⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1794 u97 97),Z2652,Z3828⟩,⟨Z817,Z2016,(R (R Z2906 u119 119) u128 128),Z3960⟩⟩,⟨⟨(R u65 Z125 65),(R u88 Z1210 88),(R u111 Z2214 111),Z3324⟩,⟨Z345,(R (R Z1471 u31 31) u61 61),(R Z2376 u109 109),Z3651⟩,⟨Z613,(R u98 Z1839 98),(R Z2696 u114 114),Z3874⟩,⟨Z917,Z2046,(R (R Z2964 u123 123) u125 125),Z4054⟩⟩,⟨⟨Z187,(R u88 Z1229 88),Z2252,Z3458⟩,⟨(R u1 Z408 1),Z1514,(R u111 Z2463 111),Z3733⟩,⟨(R u45 Z638 45),(R (R Z1904 u97 97) u109 109),(R (R Z2750 u119 119) u125 125),Z3903⟩,⟨(R u82 Z998 82),(R u45 Z2070 45),Z3010,Z4103⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2271,Z3524⟩,⟨Z488,(R u98 Z1739 98),Z2597,Z3773⟩,⟨Z712,(R u98 Z1949 98),Z2794,Z3935⟩,⟨(R Z1048 u17 17),(R u34 Z2137 34),Z3085,Z4137⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u88 (R u82 Z1114 82) 88),Z2190,(R (R Z3201 u61 61) u64 64)⟩,⟨Z310,Z1433,Z2341,Z3617⟩,⟨Z568,(R u34 Z1800 34),(R Z2671 u50 50),Z3832⟩,⟨Z821,Z2020,Z2928,(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1214 88),Z2226,Z3335⟩,⟨Z353,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u127 (R u111 Z2414 111) 127),Z3680⟩,⟨Z617,Z1852,Z2707,Z3879⟩,⟨Z949,Z2053,Z2978,Z4061⟩⟩,⟨⟨(R Z193 u66 66),(R u88 Z1233 88),Z2256,Z3464⟩,⟨(R u1 Z423 1),Z1520,(R u111 Z2470 111),Z3739⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1916 34),Z2756,Z3912⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2088 u33 33),(R Z3017 u114 114),Z4110⟩⟩,⟨⟨Z244,(R u82 Z1316 82),(R u45 Z2281 45),Z3540⟩,⟨(R Z509 u66 66),Z1754,Z2614,Z3797⟩,⟨(R Z721 u94 94),Z1962,(R Z2804 u114 114),Z3939⟩,⟨Z1057,(R u98 Z2152 98),(R Z3093 u64 64),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2195 u47 47),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z318 15),Z1439,Z2349,Z3632⟩,⟨Z603,(R u34 Z1811 34),Z2681,Z3854⟩,⟨(R Z826 u79 79),Z2028,(R Z2938 u61 61),(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R Z165 u2 2),(R u88 Z1218 88),Z2231,Z3353⟩,⟨Z384,Z1501,Z2435,Z3688⟩,⟨(R u45 (R u15 Z622 15) 45),(R u45 Z1867 45),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R (R Z964 u81 81) u91 91),Z2057,Z2994,Z4068⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2261,Z3489⟩,⟨(R u65 Z441 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2499,Z3759⟩,⟨(R Z694 u16 16),(R u98 Z1932 98),(R Z2776 u50 50),Z3916⟩,⟨Z1025,(R (R Z2112 u97 97) u109 109),(R u63 Z3029 63),Z4118⟩⟩,⟨⟨Z281,(R u82 Z1329 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3561⟩,⟨(R u15 Z517 15),(R Z1769 u33 33),Z2624,Z3803⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z1983 u47 47) u55 55),(R (R (R Z2881 u24 24) u55 55) u64 64),Z3949⟩,⟨Z1065,(R u98 Z2160 98),Z3112,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 Z1156 88),(R u111 Z2201 111),Z3318⟩,⟨Z330,(R Z1444 u91 91),Z2370,Z3639⟩,⟨Z608,(R u98 Z1828 98),Z2691,Z3861⟩,⟨(R u82 Z906 82),Z2041,Z2958,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨Z177,(R u88 Z1225 88),Z2240,Z3395⟩,⟨(R u88 Z396 88),Z1507,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3722⟩,⟨(R u15 Z632 15),Z1894,Z2736,Z3895⟩,⟨(R u18 Z972 18),Z2062,Z3001,Z4075⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1282 u81 81) u91 91),Z2267,Z3496⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3763⟩,⟨Z701,(R u98 Z1942 98),Z2787,Z3924⟩,⟨Z1039,(R u34 Z2128 34),Z3071,Z4122⟩⟩,⟨⟨Z293,Z1406,Z2329,Z3589⟩,⟨(R Z536 u27 27),Z1780,(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z2007 u119 119),Z2897,Z3956⟩,⟨(R Z1072 u81 81),Z2170,(R (R Z3119 u123 123) u128 128),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u88 (R u82 Z1103 82) 88),Z2184,(R (R Z3198 u61 61) u64 64)⟩,⟨Z300,(R Z1415 u27 27),(R u45 Z2335 45),Z3613⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1795 u97 97),Z2664,Z3829⟩,⟨Z818,Z2017,Z2912,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u88 Z1211 88),(R Z2220 u123 123),Z3325⟩,⟨(R Z348 u79 79),(R (R Z1473 u31 31) u61 61),(R Z2377 u109 109),Z3661⟩,⟨Z614,(R u98 Z1840 98),(R Z2697 u114 114),Z3875⟩,⟨Z924,Z2047,Z2965,Z4056⟩⟩,⟨⟨(R Z188 u66 66),(R u88 Z1230 88),Z2253,Z3460⟩,⟨(R u1 Z417 1),Z1515,(R u111 Z2465 111),Z3735⟩,⟨Z650,Z1905,(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨(R u82 Z1000 82),(R u45 Z2076 45),(R Z3013 u114 114),Z4105⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2272,Z3525⟩,⟨Z497,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3774⟩,⟨(R Z718 u94 94),(R u98 Z1950 98),Z2799,Z3936⟩,⟨Z1051,(R u98 Z2145 98),Z3087,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u88 (R u82 Z1115 82) 88),(R Z2191 u47 47),Z3220⟩,⟨(R u15 Z314 15),Z1436,Z2343,Z3618⟩,⟨Z594,(R u34 Z1801 34),Z2678,Z3835⟩,⟨Z822,Z2021,(R Z2933 u61 61),(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1215 88),Z2228,Z3337⟩,⟨(R (R Z377 u16 16) u24 24),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u127 (R u111 Z2416 111) 127),Z3682⟩,⟨Z618,(R u45 Z1854 45),Z2710,Z3880⟩,⟨Z950,Z2054,(R Z2989 u50 50),Z4063⟩⟩,⟨⟨Z194,(R u88 Z1234 88),Z2257,Z3465⟩,⟨(R u65 Z434 65),Z1525,Z2474,Z3741⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1917 34),Z2761,Z3913⟩,⟨(R u82 Z1011 82),Z2093,(R u63 Z3019 63),Z4111⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1322 82),(R u45 Z2283 45),Z3542⟩,⟨(R Z510 u66 66),Z1763,(R Z2615 u55 55),Z3799⟩,⟨(R Z722 u94 94),Z1971,(R Z2805 u114 114),(R (R Z3944 u27 27) u91 91)⟩,⟨Z1058,(R u98 Z2154 98),(R Z3094 u64 64),Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1153 u24 24) u31 31) u55 55),(R Z2196 u47 47),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z320 15),Z1440,Z2367,Z3633⟩,⟨Z604,(R u34 Z1814 34),Z2682,Z3856⟩,⟨(R Z827 u79 79),Z2029,Z2946,(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨Z172,(R u88 Z1222 88),Z2233,Z3355⟩,⟨(R u88 Z391 88),Z1502,Z2446,Z3697⟩,⟨(R u45 Z628 45),(R u45 Z1872 45),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R (R Z965 u81 81) u91 91),Z2059,Z2995,Z4070⟩⟩,⟨⟨(R u1 Z211 1),Z1268,Z2262,Z3491⟩,⟨(R u65 Z443 65),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3760⟩,⟨(R Z695 u16 16),(R u98 Z1936 98),Z2781,Z3917⟩,⟨Z1027,(R (R Z2116 u97 97) u109 109),(R u63 Z3030 63),Z4119⟩⟩,⟨⟨Z283,(R u82 Z1334 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3582⟩,⟨(R u15 Z519 15),(R Z1770 u33 33),Z2630,Z3806⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1984 u47 47) u55 55),(R (R (R Z2883 u24 24) u55 55) u64 64),Z3950⟩,⟨Z1069,(R u98 Z2161 98),Z3113,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 Z1158 88),(R u111 Z2203 111),Z3319⟩,⟨Z332,Z1447,Z2371,Z3641⟩,⟨Z609,(R u98 Z1829 98),Z2692,Z3866⟩,⟨(R u82 Z907 82),Z2043,(R (R Z2959 u123 123) u125 125),(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨Z184,(R u88 Z1226 88),Z2241,Z3424⟩,⟨(R u88 Z398 88),Z1510,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3724⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R Z1899 u97 97) u109 109),Z2745,Z3896⟩,⟨(R u18 Z973 18),Z2063,Z3003,Z4076⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1285 u81 81) u91 91),Z2268,Z3498⟩,⟨(R u65 Z450 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3764⟩,⟨Z702,(R u98 Z1943 98),Z2788,Z3925⟩,⟨Z1043,(R u34 Z2131 34),Z3074,Z4123⟩⟩,⟨⟨(R Z294 u66 66),Z1407,(R u45 Z2330 45),Z3591⟩,⟨Z542,Z1781,(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨Z814,Z2011,(R u88 Z2898 88),Z3957⟩,⟨(R Z1074 u81 81),Z2173,(R (R Z3120 u123 123) u128 128),Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
