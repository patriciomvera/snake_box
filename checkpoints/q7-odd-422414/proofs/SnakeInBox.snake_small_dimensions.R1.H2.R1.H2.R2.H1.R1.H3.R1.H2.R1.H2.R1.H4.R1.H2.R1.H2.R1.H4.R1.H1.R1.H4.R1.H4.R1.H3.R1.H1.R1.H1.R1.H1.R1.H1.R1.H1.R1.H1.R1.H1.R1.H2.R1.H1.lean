import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12148170901) (lf 3309941) (lf 141838208024582)) (node (lf 10403094675) (lf 127007486173319) (lf 10403094675) (lf 10403094675)) (node (lf 1318945) (lf 16443482325) (lf 1318945) (lf 1318945)) (node (lf 837765199746654346) (lf 58830449360938) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 900812294115631238) (lf 32989308665882) (lf 123155503644696) (lf 900812294115631238)) (node (lf 100615582834835) (lf 129206509461643) (lf 100615582834835) (lf 100615582834835)) (node (lf 106113677893777) (lf 794717) (lf 106113677893777) (lf 106113677893777)) (node (lf 26391433494542) (lf 138005152948403) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 95118293082253) (lf 4094124077) (lf 113262180548666) (lf 95118293082253)) (node (lf 1269787) (lf 122609439694991) (lf 1269787) (lf 1269787)) (node (lf 30239724216359) (lf 123710025113761) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362477585) (lf 136355885252788) (lf 4362477585) (lf 4362477585))) (node (node (lf 783705509597364358) (lf 35738154893344) (lf 1982578) (lf 783705509597364358)) (node (lf 121506572230797) (lf 123709085556881) (lf 121506572230797) (lf 121506572230797)) (node (lf 11342766217) (lf 127558852821158) (lf 11342766217) (lf 11342766217)) (node (lf 63225878470707) (lf 16846315707) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 9799024774) (lf 16443154581) (lf 95667175669776) (lf 9799024774)) (node (lf 12013723795) (lf 7047094345) (lf 12013723795) (lf 12013723795)) (node (lf 6509830173) (lf 66526963769369) (lf 6509830173) (lf 6509830173)) (node (lf 12684992683) (lf 1126029664987136202) (lf 12684992683) (lf 12684992683))) (node (node (lf 11476770955) (lf 103916399648923) (lf 136349643374616) (lf 11476770955)) (node (lf 1253401) (lf 15906480331) (lf 1253401) (lf 1253401)) (node (lf 123705863905425) (lf 123709890928797) (lf 123705863905425) (lf 123705863905425)) (node (lf 97318524477583) (lf 133605898215603) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 3154255887) (lf 106115557187765) (lf 113262583201856) (lf 3154255887)) (node (lf 3959644179) (lf 999913480378728590) (lf 3959644179) (lf 3959644179)) (node (lf 127005338443943) (lf 1013431976714698912) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524493969) (lf 942183) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 97317584773263) (lf 106115489988768) (lf 133055940280416) (lf 97317584773263)) (node (lf 6936696433977169445004) (lf 1008921229187940496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 8121032807) (lf 15637749897) (lf 15637749897)) (node (lf 102816485367955) (lf 7785381948) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 13355835527) (lf 3691405335) (lf 1179664) (lf 13355835527)) (node (lf 14161436819) (lf 14564335817) (lf 14161436819) (lf 14161436819)) (node (lf 4362346513) (lf 136904298930377) (lf 4362346513) (lf 4362346513)) (node (lf 11879686285) (lf 1941613) (lf 11879686285) (lf 11879686285))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 1277980) (lf 13624270987)) (node (lf 119307817394325) (lf 15906611405) (lf 119307817394325) (lf 119307817394325)) (node (lf 1008911880453062808) (lf 1843297) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96768768655502) (lf 1126033512673722546) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 3154239495) (lf 103916399599773) (lf 1687630) (lf 3154239495)) (node (lf 102814874558603) (lf 6510223439) (lf 102814874558603) (lf 102814874558603)) (node (lf 127005875364007) (lf 133606435250403) (lf 127005875364007) (lf 127005875364007)) (node (lf 864788446912544936) (lf 8121131065) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 114910844690577) (lf 12953452704) (lf 136354877866086) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 7852466261) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96218878664843) (lf 136904835670185) (lf 96218878664843) (lf 96218878664843)) (node (lf 133602945163411) (lf 3162371) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 84122371432583) (lf 12282282134) (lf 85772107743256) (lf 84122371432583)) (node (lf 954862087250813074) (lf 1663051) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 53330676293657) (lf 1008925627771322520) (lf 53330676293657) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 7248609328) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 7453250302387237781643) (lf 1126002723126591642) (lf 105564793733166) (lf 7453250302387237781643)) (node (lf 972865490711134356) (lf 43985767317518) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1482921) (lf 123710025212121) (lf 1482921) (lf 1482921)) (node (lf 3288719401) (lf 136905641320661) (lf 3288719401) (lf 3288719401))) (node (node (lf 96216999387271) (lf 851282596235411612) (lf 133054732320846) (lf 96216999387271)) (node (lf 102264984453258) (lf 123709085573325) (lf 102264984453258) (lf 102264984453258)) (node (lf 1035923583082487942) (lf 128108608643239) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 864788446778294416) (lf 16712106200) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 7674638256168252850316) (lf 1745101) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2147696662) (lf 14295916693) (lf 2147696662) (lf 2147696662)) (node (lf 102816082649227) (lf 1925227) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089973376486105234) (lf 3326245) (lf 1089973376486105234) (lf 1089973376486105234))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 3187075) (lf 1138823)) (node (lf 12013707411) (lf 113263121064070) (lf 12013707411) (lf 12013707411)) (node (lf 2214830105) (lf 14832803989) (lf 2214830105) (lf 2214830105)) (node (lf 1053937981860438154) (lf 130307900137643) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 900812294652502150) (lf 32989308600346) (lf 126454038577176) (lf 900812294652502150)) (node (lf 100615582834823) (lf 113263389532298) (lf 100615582834823) (lf 100615582834823)) (node (lf 123705863938193) (lf 6510321693) (lf 123705863938193) (lf 123705863938193)) (node (lf 25841342136334) (lf 134706483716275) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 112710479126669) (lf 4094124061) (lf 1523770) (lf 112710479126669)) (node (lf 3959660571) (lf 122609439662223) (lf 3959660571) (lf 3959660571)) (node (lf 30239724199943) (lf 123709622460577) (lf 30239724199943) (lf 30239724199943)) (node (lf 106114751783085) (lf 991347) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 927837190347636870) (lf 35738154827808) (lf 2031736) (lf 927837190347636870)) (node (lf 121506572181645) (lf 123709085524113) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637749927) (lf 127558852591782) (lf 15637749927) (lf 15637749927)) (node (lf 102816619602099) (lf 16846250171) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 10134560903) (lf 3825655847) (lf 102264245534736) (lf 10134560903)) (node (lf 14161207443) (lf 14027399367) (lf 14161207443) (lf 14161207443)) (node (lf 2214797329) (lf 136904298930389) (lf 2214797329) (lf 2214797329)) (node (lf 11611234445) (lf 1126029664987136170) (lf 11611234445) (lf 11611234445))) (node (node (lf 13624254603) (lf 138001394393267) (lf 102265050841116) (lf 13624254603)) (node (lf 119307280507029) (lf 13758980237) (lf 119307280507029) (lf 119307280507029)) (node (lf 123708011454617) (lf 123709890863261) (lf 123708011454617) (lf 123708011454617)) (node (lf 792729753094504590) (lf 1126034063570518226) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 5301739535) (lf 106115557187757) (lf 1572928) (lf 5301739535)) (node (lf 3959644171) (lf 999913480378695822) (lf 3959644171) (lf 3959644171)) (node (lf 100616656707719) (lf 1013431976446263456) (lf 100616656707719) (lf 100616656707719)) (node (lf 106114751783057) (lf 942135) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 114910844559503) (lf 12953551024) (lf 136354475212896) (lf 114910844559503)) (node (lf 8117288054694580748428) (lf 1728595) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1400875) (lf 13282196222757367775272) (lf 1400875) (lf 1400875)) (node (lf 133603213615283) (lf 7248511036) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 11208417415) (lf 100617327796375) (lf 123154966773776) (lf 11208417415)) (node (lf 86321931657363) (lf 15638077641) (lf 86321931657363) (lf 86321931657363)) (node (lf 6509830161) (lf 123709622395033) (lf 6509830161) (lf 6509830161)) (node (lf 15906250925) (lf 893035) (lf 15906250925) (lf 15906250925))) (node (node (lf 11476885643) (lf 1126003273486450858) (lf 123155772080156) (lf 11476885643)) (node (lf 119307280490633) (lf 14832738445) (lf 119307280490633) (lf 119307280490633)) (node (lf 1008911880453062800) (lf 53332488683552) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96218677297294) (lf 2007157) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 5301985295) (lf 106115557138589) (lf 123159127523406) (lf 5301985295)) (node (lf 85772310036618) (lf 5436465169) (lf 85772310036618) (lf 85772310036618)) (node (lf 127005338427527) (lf 15705358563) (lf 127005338427527) (lf 127005338427527)) (node (lf 797232803100295312) (lf 8121032761) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 6493974569610265067656) (lf 178126521466952) (lf 133056611369066) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 14564368595) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129204361732267) (lf 128108541313192) (lf 129204361732267) (lf 129204361732267)) (node (lf 133603213598867) (lf 3187075) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 92919001391241) (lf 35737953558553) (lf 102264782405656) (lf 92919001391241)) (node (lf 954862087519248530) (lf 7181295691) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 88521223381137) (lf 6174687258) (lf 88521223381137) (lf 88521223381137)) (node (lf 1433647) (lf 7248412720) (lf 1433647) (lf 1433647))) (node (node (lf 86321394720907) (lf 1548349) (lf 1425454) (lf 86321394720907)) (node (lf 972861642219094152) (lf 114912858300615) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1482925) (lf 123710025212113) (lf 1482925) (lf 1482925)) (node (lf 35737416622097) (lf 136905641320629) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 113811198713999) (lf 864795044384964764) (lf 1835104) (lf 113811198713999)) (node (lf 1286173) (lf 114912858316945) (lf 1286173) (lf 1286173)) (node (lf 1035927981128999046) (lf 128108608413863) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1466419) (lf 136905574121688) (lf 1466419) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 14228750536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2147696654) (lf 14832836821) (lf 2147696654) (lf 2147696654)) (node (lf 129205167055019) (lf 59380809351242) (lf 129205167055019) (lf 129205167055019)) (node (lf 4094107701) (lf 3293509) (lf 4094107701) (lf 4094107701))))) (node (node (node (node (lf 1204359) (lf 12685058197) (lf 83572547584016) (lf 1204359)) (node (lf 14161191059) (lf 126457260597382) (lf 14161191059) (lf 14161191059)) (node (lf 2214830097) (lf 16443416725) (lf 2214830097) (lf 2214830097)) (node (lf 1053944578930204810) (lf 138004481728683) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 9597722763) (lf 32438948806682) (lf 128653061865496) (lf 9597722763)) (node (lf 83573018345606) (lf 14027432139) (lf 83573018345606) (lf 83573018345606)) (node (lf 123708011454621) (lf 761885) (lf 123708011454621) (lf 123708011454621)) (node (lf 97318524510375) (lf 134706483585203) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 918828892453707914) (lf 4362575917) (lf 123157785346106) (lf 918828892453707914)) (node (lf 237595) (lf 999913480378728646) (lf 237595) (lf 237595)) (node (lf 56628540203047) (lf 1013431976714764496) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318524526737) (lf 991335) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 79724190736521) (lf 35737886392352) (lf 126458870415456) (lf 79724190736521)) (node (lf 121508719730837) (lf 1008921229322191048) (lf 121508719730837) (lf 121508719730837)) (node (lf 11879653513) (lf 127008761233574) (lf 11879653513) (lf 11879653513)) (node (lf 100617462112403) (lf 7785513052) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 10134610055) (lf 3825655831) (lf 105562780467216) (lf 10134610055)) (node (lf 12013756563) (lf 14564270279) (lf 12013756563) (lf 12013756563)) (node (lf 4362346521) (lf 123709622493337) (lf 4362346521) (lf 4362346521)) (node (lf 15906218155) (lf 1126029664986939562) (lf 15906218155) (lf 15906218155))) (node (node (lf 10403045515) (lf 138001260109995) (lf 105563585773596) (lf 10403045515)) (node (lf 119307817394327) (lf 15906513101) (lf 119307817394327) (lf 119307817394327)) (node (lf 123708011454609) (lf 15101321423) (lf 123708011454609) (lf 123708011454609)) (node (lf 96768768688294) (lf 1126034063570518194) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 43433863553039) (lf 106115557187741) (lf 123158187999296) (lf 43433863553039)) (node (lf 483355) (lf 999912930287337614) (lf 483355) (lf 483355)) (node (lf 127005875314855) (lf 1013430876934635680) (lf 127005875314855) (lf 127005875314855)) (node (lf 106114751766673) (lf 843831) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 114908697043081) (lf 12953551008) (lf 128658296356966) (lf 114908697043081)) (node (lf 8117414157133615939732) (lf 14228807826) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 136904835915977) (lf 58827831894059) (lf 58827831894059)) (node (lf 102816619585683) (lf 2056415) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 13355901063) (lf 12282380454) (lf 126453501706256) (lf 13355901063)) (node (lf 99516339658901) (lf 15638143177) (lf 99516339658901) (lf 99516339658901)) (node (lf 6510092321) (lf 136904298930329) (lf 6510092321) (lf 6510092321)) (node (lf 15906349229) (lf 15906472108) (lf 15906349229) (lf 15906349229))) (node (node (lf 13624369291) (lf 1126003273486450842) (lf 126454307012636) (lf 13624369291)) (node (lf 720660063086346376) (lf 15906480269) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 160532187676712) (lf 53332488618016) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 8121131123) (lf 1450033) (lf 1450033))) (node (node (lf 96216999387275) (lf 106115557073053) (lf 126457662455886) (lf 96216999387275)) (node (lf 102265051635858) (lf 6510223437) (lf 102265051635858) (lf 102265051635858)) (node (lf 127005875298439) (lf 16242229475) (lf 127005875298439) (lf 127005875298439)) (node (lf 864788446912544912) (lf 136905641238745) (lf 864788446912544912) (lf 864788446912544912))) (node (node (lf 7674566190327676371080) (lf 1679561) (lf 136355683172466) (lf 7674566190327676371080)) (node (lf 17593931055118) (lf 14832804051) (lf 17593931055118) (lf 17593931055118)) (node (lf 102815948431499) (lf 1117020816129196200) (lf 102815948431499) (lf 102815948431499)) (node (lf 837769598330101906) (lf 3350935) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 110511187435657) (lf 66524816023607) (lf 105563317338136) (lf 110511187435657)) (node (lf 1237015) (lf 129206509478091) (lf 1237015) (lf 1237015)) (node (lf 106113677893785) (lf 6174621722) (lf 106113677893785) (lf 106113677893785)) (node (lf 26391433527334) (lf 6979977264) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 95117487743115) (lf 4362575931) (lf 123156980039726) (lf 95117487743115)) (node (lf 972865490711134344) (lf 122609573945547) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12081004712) (lf 123710025179345) (lf 12081004712) (lf 12081004712)) (node (lf 4362477615) (lf 136905641074869) (lf 4362477615) (lf 4362477615))) (node (node (lf 113811198697611) (lf 1581121) (lf 1884262) (lf 113811198697611)) (node (lf 86322065875085) (lf 123709085573321) (lf 86322065875085) (lf 86322065875085)) (node (lf 7046897705) (lf 127008828350631) (lf 7046897705) (lf 7046897705)) (node (lf 32439284441139) (lf 16712007896) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 7674638256168252833928) (lf 127007486189767) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2147663886) (lf 16443449557) (lf 2147663886) (lf 2147663886)) (node (lf 129204361715851) (lf 59380809351210) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852236853) (lf 3318163) (lf 7852236853) (lf 7852236853))))) (node (node (node (node (lf 1204363) (lf 16443220149) (lf 85771570872336) (lf 1204363)) (node (lf 10403111059) (lf 5973352521) (lf 10403111059) (lf 10403111059)) (node (lf 4362346525) (lf 1777753) (lf 4362346525) (lf 4362346525)) (node (lf 11879686315) (lf 129207851638955) (lf 11879686315) (lf 11879686315))) (node (node (lf 10403029131) (lf 103916399648939) (lf 133051108442136) (lf 10403029131)) (node (lf 100065692762246) (lf 14832738507) (lf 100065692762246) (lf 100065692762246)) (node (lf 106113677861009) (lf 6510321693) (lf 106113677861009) (lf 106113677861009)) (node (lf 97318524510351) (lf 138005018599603) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 1171471) (lf 4362575901) (lf 126456320278586) (lf 1171471)) (node (lf 3959660571) (lf 936862535504150670) (lf 3959660571) (lf 3959660571)) (node (lf 100617059377319) (lf 1013431976714764448) (lf 100617059377319) (lf 100617059377319)) (node (lf 106114751783081) (lf 991287) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 114908697059465) (lf 106115557105825) (lf 128657893703776) (lf 114908697059465)) (node (lf 121508719730829) (lf 941365585509941392) (lf 121508719730829) (lf 121508719730829)) (node (lf 15637815465) (lf 1908841) (lf 15637815465) (lf 15637815465)) (node (lf 133602945179827) (lf 7785513020) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 11208351879) (lf 3691405351) (lf 113259361976336) (lf 11208351879)) (node (lf 14161240211) (lf 15638012103) (lf 14161240211) (lf 14161240211)) (node (lf 6509830169) (lf 136903762026649) (lf 6509830169) (lf 6509830169)) (node (lf 12685025453) (lf 1126029114627145898) (lf 12685025453) (lf 12685025453))) (node (node (lf 11476787339) (lf 138001260109979) (lf 113260167282716) (lf 11476787339)) (node (lf 119307280507017) (lf 14027432077) (lf 119307280507017) (lf 119307280507017)) (node (lf 1008894837687255184) (lf 15034212558) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 96768768688270) (lf 1126034063570387122) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 3154239499) (lf 103916399665309) (lf 126456722931776) (lf 3154239499)) (node (lf 102814874558611) (lf 1712209) (lf 102814874558611) (lf 102814874558611)) (node (lf 100617059360903) (lf 1859683) (lf 100617059360903) (lf 100617059360903)) (node (lf 106114751733905) (lf 2039929) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114910844559497) (lf 106115489988768) (lf 133056342933606) (lf 114910844559497)) (node (lf 8117414157133615939724) (lf 16242073746) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 136904835915945) (lf 102816082665643) (lf 102816082665643)) (node (lf 133603213631667) (lf 2048222) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 13356032135) (lf 12282380438) (lf 128652524994576) (lf 13356032135)) (node (lf 117108525703317) (lf 15638012041) (lf 117108525703317) (lf 117108525703317)) (node (lf 53330676293661) (lf 136903761928345) (lf 53330676293661) (lf 53330676293661)) (node (lf 15906218125) (lf 7248609360) (lf 15906218125) (lf 15906218125))) (node (node (lf 13624500363) (lf 1126003273486385306) (lf 136349911810076) (lf 13624500363)) (node (lf 7969714099905612644488) (lf 1695823) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1417385) (lf 53332220182560) (lf 1417385) (lf 1417385)) (node (lf 3288719405) (lf 13724918087124272185396) (lf 3288719405) (lf 3288719405))) (node (node (lf 113809185431691) (lf 864795044787683500) (lf 128656685744206) (lf 113809185431691)) (node (lf 102265051635850) (lf 6510223377) (lf 102265051635850) (lf 102265051635850)) (node (lf 819750800968704134) (lf 16242262243) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 864788446912512144) (lf 16712106216) (lf 864788446912512144) (lf 864788446912512144))) (node (node (lf 7674638247921714299016) (lf 1745097) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 17593931055118) (lf 16443416787) (lf 17593931055118) (lf 17593931055118)) (node (lf 129205167038635) (lf 136355079848104) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089971177462849682) (lf 3178789) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 110512261177481) (lf 32989308665898) (lf 1245208) (lf 110512261177481)) (node (lf 3691192343) (lf 113813212455051) (lf 3691192343) (lf 3691192343)) (node (lf 123705863938201) (lf 1810525) (lf 123705863938201) (lf 123705863938201)) (node (lf 26391433527310) (lf 1990771) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 95118293049483) (lf 4094124085) (lf 1490998) (lf 95118293049483)) (node (lf 972865490711117960) (lf 113813078204559) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1368103) (lf 123710025179297) (lf 1368103) (lf 1368103)) (node (lf 3288719377) (lf 134706416484532) (lf 3288719377) (lf 3288719377))) (node (node (lf 113811198697607) (lf 35738154893360) (lf 1917034) (lf 113811198697607)) (node (lf 121506572230805) (lf 123709085573265) (lf 121506572230805) (lf 121506572230805)) (node (lf 11879653543) (lf 127558852821190) (lf 11879653543) (lf 11879653543)) (node (lf 32439284424723) (lf 16846315755) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 10134659219) (lf 113812943986823) (lf 10134659219) (lf 10134659219)) (node (lf 1745010702) (lf 14564368533) (lf 1745010702) (lf 1745010702)) (node (lf 129205167022219) (lf 59380809154602) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685058227) (lf 3342697) (lf 12685058227) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f620981bf0879 0x10e60df81c10871 0x10e420481bd0819 0x10e6148827a8813) (w 0x3e2211c3090845 0x108c2324477819a 0xd441af442388e2 0x11ee0b1837688f3)) (q (w 0x10e616582a50871 0x86223ec17b0365 0x99223fc0a3029e 0x27410b4481837a) (w 0x12161e2845c8907 0x33407d448788c6 0x118c1e3843e8913 0x940eb8198878f))) (q (q (w 0x96017805d00ae 0x4f20ccc4390599 0x5b40cf4025804a 0x45408884128873) (w 0x12360f980088917 0xdd6147835b06e9 0x96212fc23d04bd 0x123e1368271031e)) (q (w 0x35606b800701a9 0x6ba06bc2d904f5 0x70c137449182e2 0x10fc10e84628927) (w 0x58c09e44958896 0x12660e1813c892f 0xfd609a83f507f1 0x12621fcc02d0365)))) (q (q (q (w 0x61c1194499838e 0x125a24dc24b04d6 0x125e1ec83dd0776 0x127611a80330465) (w 0x127e1f1817b0719 0xfba250c3510715 0x59c09e44a3865a 0x63c1ec83dd040e)) (q (w 0x4ac1368271062a 0xc0c072809a894b 0xc40304205840a 0x9ea181c2cb058a) (w 0x129e1a482c5054e 0x129a254c1ff0429 0x1fc10242d985b2 0x544254849880ff))) (q (q (w 0x12ae0a88362840b 0xdc256c1510365 0x17416582c9050a 0x5e41fc82368593) (w 0x80404d43f987da 0x12be06284328403 0x12c610183a103f1 0x8ca259c3c908c1)) (q (w 0x85a25ac24903c6 0xba225bc0a103da 0xb2c1668291054a 0x12ee19284328973) (w 0x12f60c481950719 0xba613b827905d1 0x88a25fc24704c1 0xdf2260c24302da))))) (q (q (q (q (w 0x100c1f8437d8726 0x100e09a800107ee 0x204dc2ff0135 0xfaa000c3f307e2) (w 0xecc1f343f18726 0x130e0c3818487e7 0xe3a262c25904d5 0xfaa263c033006a)) (q (w 0xc41c744c98722 0x87413244cb805e 0x5160a281a0843b 0x13360c4818f035d) (w 0x98a267c15f035d 0xe4c1cd44d18476 0x135617d827a89a7 0x9ea26bc13b03b1))) (q (q (w 0x4dc0ea43118622 0x59c1ee41d583ae 0x13660be81b283af 0x35a26dc393072d) (w 0xf8c1c440d785ba 0x7740ef840285bb 0x77e1b4839c83bb 0x8da1b4c1ef0471)) (q (w 0x63c13644038496 0xecc1f444dd84e2 0x7e00f827a89bf 0xcda270c28d0505) (w 0xd416644e385ae 0x139e0f7821689cb 0xec2274c3010755 0xd22275c3e103de)))) (q (q (q (w 0xb9a276c12d05c2 0x9dc1a283470246 0xe4c1bd44ef84f2 0x13ce08e826c89e3) (w 0x9ea27ac0cd0639 0xc42189c313061a 0x31418e43118616 0xa6c1c044f78536)) (q (w 0x80c10382328703 0x13ee02580fa89f3 0xfba27ec0c301f1 0xc8418e44ff87c2) (w 0x133e26781b28a03 0xc0e165800f0605 0xf02281c2d1072d 0x14161d583b10406))) (q (q (w 0xcca283c0c501f1 0x142e08785098642 0xcba286c3230665 0x5fc1b4450f8662) (w 0x73c138451187be 0x14560af81588a27 0xf9228bc23b07cd 0x6340c045198642)) (q (w 0x147604382168a37 0x13ca28fc14b0431 0xf7c1f74521849a 0x149616783348a47) (w 0x149e12180c70441 0x862294c12b04d9 0x4c0ac452b802a 0x85a296c215042e)))))) (q (q (q (q (q (w 0xdbc1ee452f8116 0xdbc0a683608a63 0xd8400b82828a67 0xd9229bc35f0a6b) (w 0x11ec1b245398502 0x334111447b86be 0x14f606682248a77 0xf7429fc16306e5)) (q (w 0xeec0f383ae8a83 0x9ce1fd82728a87 0xccc1fdc30707b1 0x151e02582b88a8b) (w 0xc722a4c3210669 0xc441ec431d818e 0xe2401b82a28a97 0xbec1a5454d8716))) (q (q (w 0x86c132454f8692 0x85c00982148aa3 0x80604182008aa7 0x147a250c3df0941) (w 0xca4277451f8146 0x129e19684a689df 0x4d216cc27505b1 0xff4139413587ee)) (q (w 0xdd60b1837484e7 0xbb2164c0030591 0xcc0c143f78122 0x155611e826287fb) (w 0x13a22abc0cd0441 0xbdc1d844e985ea 0xc9427b4559875a 0x156e04582ec89ef)))) (q (q (q (w 0xd222aec1550431 0x157e19582e10246 0x9b22b0c3590429 0x6341ca4563849a) (w 0x3c0044565871e 0x15a61c983e68acf 0x9c4136818f03a5 0x15b61d983d88ad7)) (q (w 0x8d22b7c09d01f1 0xd4428245718406 0xd441c4450587be 0x15d60e7813c8ae7) (w 0xffa2bbc2ab00e9 0xb403a43f587ea 0x15e608a826087ff 0x15ee1b2828f06c1))) (q (q (w 0xd442b982a70a99 0x15fe06882368afb 0xf8c1f7458182fe 0xb740bb83948b07) (w 0x1fc05f42dd871e 0x3f203fc26d017a 0x7bc10a4585813a 0x162616883348b0f)) (q (w 0xd841af801702ad 0x16361b6835e8b17 0x163e1af828d0a6d 0xc3e18b830f04f5) (w 0x9c412a82530ae9 0x93c0f18234862f 0x138600a84e08b23 0x162a2c9c3bb07b1))))) (q (q (q (q (w 0x28c2ae45958a62 0x165e0f782348abb 0x16661dd81eb075d 0xeb22cdc18f0465) (w 0x9aa1fbc3ab07ee 0x7bc296459d8496 0x168602b82cc8b3f 0xfa22d1c0890469)) (q (w 0x10041db43b5876a 0xa9c26a427384e6 0x7f41788272876f 0x9ce1dc83aa83fb) (w 0x7f61f581fd07c9 0x8e2178c20704d9 0x40413643eb83e6 0x13560aa85388803))) (q (q (w 0x8d229cc27d0b19 0xbf41df458d891a 0xf5a2d3c3d70b4b 0x59c1bb45a9840e) (w 0x15b41f445ab852a 0x16b61a8847a8adb 0x8e20cfc16b033d 0xd441c745af82f6)) (q (w 0x16ce0b581ae8b63 0x9ea2dac1bd04c5 0x8da2dbc32b0652 0xbcc1d545b9849e) (w 0x1640d845bb85fa 0xb3602e82cc8b7b 0x6ca2dfc2f305d9 0x6ca2e0c4cf02b6)))) (q (q (q (w 0x6b2261c1b10986 0xbcc2ad45c3830a 0xe2c15482a285e7 0x94c136455b871e) (w 0x171e0f982348b8b 0x9542e4c2530279 0x3bc04080f28b97 0x17360b1815a8103)) (q (w 0x15962b983510ac9 0x173e0f583bb0759 0x8ca2e8c1490359 0x13022e9c237011a) (w 0x31407d40c7818e 0x175604480088983 0xec41d5820303e9 0x17660a882188baf))) (q (q (w 0xd7c1b2816302ad 0xe3c28d838882af 0x176e0df840a8a37 0xf742eec3670731) (w 0x13602681a08bbf 0xd922f0c1950729 0xa122f1c00f0022 0xa3414245e5851e)) (q (w 0xe2c154838e8bcf 0x17a62dd83f68553 0x17ae0298049081d 0x10322f6c05301f9) (w 0xf62206c44d0226 0x178411b45e98bd2 0x11222f0c2a90716 0x6240c2444980a6))))))) (q (q (q (q (q (q (w 0x6b40168566830b 0xf840fb4567835e 0x159a0fbc2370462 0x8d22f7c2370ba6) (w 0xa0a2f8c2390312 0xd441b245f38af6 0xbd617a82ec8beb 0x171a2fbc3e30ab5)) (q (w 0xf8c0c145c787c2 0x2f404d80b48bf3 0x17ee124826c8137 0x17da2a4c2d70a91) (w 0xc8425d45f782f6 0xf8404783ae8977 0x54c0d845fd8b8e 0xb84171827a8bff))) (q (q (w 0xab414982e485c3 0x3400981b085cb 0x854301c5d50c03 0xa5429f46058432) (w 0x18261eb83d90c0f 0xefc17e82770a81 0xa3423c42fd8c12 0xdbc1b04541852a)) (q (w 0x15961ef85648c17 0xbb2306c3770b15 0x7d2307c283000a 0xdda308c0150432) (w 0xc2420f46138526 0x71c138461588b6 0x186614983728c2f 0x186e13b827905cd)))) (q (q (q (w 0x118a1f3c39107cd 0x80c10a461d8c2a 0x188601781ac8c3f 0x86410a808903f1) (w 0x188631081b08c47 0x6c2312c3df0bd1 0xb2a313c16702c6 0x18722f2c5e50c32)) (q (w 0x4f2314c30707ba 0x5e42ea462b8292 0x2fa316c235046e 0x27407f462f812a) (w 0x9d413c83188c63 0x15ce1ef85728c67 0x1712206c48b0819 0x49c289448b823a))) (q (q (w 0x16061f185808c6b 0x173a1f5c3e107d5 0x9e416c45cf87c2 0xb761f182dc85b3) (w 0x15f208bc1170a19 0x7cc2fe457d87be 0xb6619682d883e7 0xeb22f2c4cf0bc9)) (q (w 0x6aa2fec5590782 0xd4429a4185830a 0xd6c2e6453588f2 0xa9415145cd802e) (w 0x18e6266826a8c6f 0x18ee0fc800502b1 0x182231ec00d0431 0x23c1d8463f82a2))))) (q (q (q (q (w 0x190e31f82188c83 0x15ee1b0857b06ed 0xe2c1c480370301 0xdae1fa836a8303) (w 0x114a1fac3050131 0x852322c41305a6 0x80c10b41e583ca 0xaa41ca464787ae)) (q (w 0x17cc1b246498716 0x8e14b80228be7 0x21c11885f90469 0xff411a4297800e) (w 0xff6124813b096a 0xed22fcc51d01a5 0xf84119464b864a 0x17f40a683528c9b))) (q (q (w 0x19460f785870c9f 0x161a329c2d309a5 0xe6232ac59f02be 0x1406946578726) (w 0x196e0a8857a8cb3 0x167232ec1e30279 0x71c135465f8386 0x8dc01a80d28cc3)) (q (w 0xc941f846638ba6 0x199e19385888ccb 0x19721f8c24707e1 0x19a611c823704a2) (w 0x19ae12781e30461 0x19b60e681cf0cb9 0x85a326c1ef0c99 0x19be0f785870026)))) (q (q (q (w 0x52c338c65d042d 0x1874199414b8026 0x127e24f83568ce7 0x2ea33ac3e30715) (w 0x3c31e40bb8146 0xa4c14883dc8c7b 0x9fe13f82c68cef 0xefa33cc3150149)) (q (w 0x6ca33dc1ef03c6 0x344335467d829e 0x19fe0c786208cd7 0x1a060f6851d0461) (w 0xe2a265c4cb08f9 0x852341c6490326 0x53432e468582a2 0x292343c2170432))) (q (q (w 0x89c1354689824e 0x1a360a685f28d17 0xf72347c0ad0149 0x169c29846918b4e) (w 0x59403f45a786de 0x1fe0958271068e 0x862349c12b04e1 0x12c2444695828e)) (q (w 0x1a660b785d28d2f 0xdfa34dc0490341 0xa6c27a437f82da 0x27e04f841e8d3b) (w 0x10fa215c0c50855 0x43c209409f813e 0x124260469f8216 0x5b402484168d43)))))) (q (q (q (q (q (w 0x1a960bb864c8d47 0x1a9e10d810d04c1 0xe520a5c14b0431 0x14c0d046a9856a) (w 0x1ab602480fc8d57 0xfea1e5c3cb08c1 0xcac18943fb8766 0x1c0fa46af8862)) (q (w 0x1d40b281d08d63 0x73413741d180f2 0xf4e1e9839884df 0x1ace066804901f5) (w 0x10c2244c0470911 0x4f225fc11b097e 0x8d235ac1c50392 0x189c2bd41e983d2))) (q (q (w 0x33c004462786c2 0xf2c1a8845c8d6f 0xd4423046b9879a 0x118c24383c30d77) (w 0xe4c1e9825e8d7b 0x5f60be81ae84bf 0x9821e9c05d035d 0x14ea1e8c3e907a2)) (q (w 0x32c00043e9847a 0x32e18a83d88003 0x47c07586af0171 0x52430540db81b6) (w 0x112a305c3510a77 0x10c21f4c16b07d2 0xfa422146bf8186 0xe2c1d983e687d3)))) (q (q (q (w 0x10fc1e386b90c4a 0xf9e22f844b047a 0x11840f0823d0aad 0x7861f3843f0896) (w 0xb821f3c1c10821 0xd2c1a386c18652 0x11722afc55f0626 0x116a361c43f079a)) (q (w 0x157c21846c58af2 0xa6c1bd455f8822 0xfcc1c983ad069e 0x1b1425184510726) (w 0xf9c131437b847a 0x140c22881b300b6 0xeb41eb836706b2 0x116c1c983f3022a))) (q (q (w 0xecc2b443e7847a 0x107c1f3831507b2 0x1b0c1bd84950436 0x784225823d087e) (w 0x110c21f83e90796 0x1044360843083c3 0x41c18a83470696 0x98420f81010222)) (q (w 0xf1c2bc845b0d4e 0x116a130c23d087e 0x45408881070abe 0x83423b434b8202) (w 0x98410d841f0696 0x9861f6844b087e 0xd2e086834b083d 0x786221826103c1))))) (q (q (q (q (w 0xbb2130c0330011 0x9821bdc3b10ab2 0x98604381af0c02 0x33423b82110441) (w 0xf9e12a813c8423 0x27a108c211087d 0x90c218847709e6 0x16ca108c2110476)) (q (w 0x88e07d8223008e 0x110a1f4c11d04e1 0x962108c1e10422 0x122c24c4503840e) (w 0x494136455f87d2 0x107c24584308ad3 0x104409e810b020a 0x9c40e381cb0386))) (q (q (w 0x786108810103c2 0x8f40f081db0aad 0x11da108c4430896 0x844221855f013e) (w 0x16ce29384308af3 0x7840ed84430af2 0x9b411d85568af3 0x76c22185790202)) (q (w 0xb820f0c21103c2 0x8461a38349061a 0x87a186c1bd0aa9 0x155e0ce8347841e) (w 0x10ec22d81150619 0xa6c1bf45798896 0x1a9e22f837f8726 0xb8413d832b0699)))) (q (q (q (w 0x17a41ee83b906da 0x11741e583150d72 0x1144353843f079a 0x104421883ed065a) (w 0x444083834b083e 0x112c1868101021a 0x110c2bc843b078e 0xf7c2d8457983c2)) (q (w 0xd1e1a381a28b63 0x6dc0dc81dd043d 0xd1c02780510aae 0x10fc22181e10876) (w 0x8940648000809f 0x61078141026a 0x10fc21d81a30286 0x9a2064c23f0482))) (q (q (w 0x209ac19d036a 0x1044090813500a2 0x8fc21880c90092 0x13c11d82430482) (w 0x110c0f0843b087e 0x15042ca40018af2 0xee4154827b06da 0xf3435c845d0c4a)) (q (w 0x5ac0b6845f07be 0x10ec21f84430002 0x10fc1e383cb03c2 0x13e0df84108003) (w 0x17ca028c23b0441 0x64c1c640c986a2 0x15542214135830e 0x110c06682228283)))))))) (q (q (q (q (q (q (q (w 0x110c11e8141036a 0x188430141418876 0x50e0a885d9042a 0x112c0a0830d0885) (w 0x182410182fc8283 0x112c08a8140836f 0xf0c23041b988b6 0x786310860483bb)) (q (w 0x18842e1420f828e 0x88e2b782168443 0x1172112c0a10011 0x51c311423f8966) (w 0x84609482108483 0xd1e0a0834b0895 0x6a410b80af00e9 0x25407984a903fe))) (q (q (w 0x23400445558d6a 0x2cc02a821701b6 0x1f403c8019015e 0xd3418980430aaa) (w 0x1ad4037862e8aab 0x1b413080ea8aaf 0x155c05c80bf00ce 0x155419e82e1012e)) (q (w 0x41c21881010002 0x43420f81110822 0x112c0a081b9068e 0x4d404a825680cf) (w 0xb401880eb01de 0x3ca130c63d00c6 0x74403a818f0166 0xb406d426184c2)))) (q (q (q (w 0x6405780b300c6 0x10c130807d00f2 0x2e2059c34d0626 0xcf417080970c62) (w 0x14c1bf845f0166 0x40400080670876 0x114422180cd07da 0x10440838431065a)) (q (w 0xd1c086841f0222 0x19e22581410372 0xfdc1a8825f08bd 0xf041da8461090e) (w 0x4d2059c23d08c6 0x2403e80750062 0x38c051813d08be 0x2f41b883930126))) (q (q (w 0x2cc1ee85df017e 0xcec18f83ed0886 0xca413d801d0c5e 0xce408884110656) (w 0x10c4086841f00ce 0x112c0dc8347020e 0x2ce00081410202 0x6d403e80e3017d)) (q (w 0xcac13d801d0166 0x19c19c833b0652 0x4342188411083e 0x112c1a381070222) (w 0x19e0a081010372 0x2ce033831704d9 0x78206dc1bb0439 0x5e42bf4141829e))))) (q (q (q (q (w 0xcca0f0c3ed0373 0x62412d421d8976 0x8f61f682350472 0x88a12fc585042d) (w 0x6ec131426183de 0xca602f85fe862f 0x3c21a3c05d099d 0xdfe1f682370052)) (q (w 0x16fa267c3510551 0xc1c2b64555811e 0xe941d486248aaf 0x2400c80ba874b) (w 0x12dc1ec867b060a 0x15b605683d88177 0x74a2b7c05f0365 0x9ac2bcc1390276))) (q (q (w 0x3de02480f68aff 0x103a2cac2d709a5 0x100a168c2d705a2 0x100e1f6859d030e) (w 0x2428886510279 0xfb424e45c387da 0x177e1b78362893b 0xc622f4c3010cf5)) (q (w 0xf641eb82fb052a 0x5bc0e281ae85f7 0x7240a381b08bff 0x104408085488393) (w 0x155c28646038236 0x10c4123845b0646 0x180c080844b0647 0x1524208450d88b6)))) (q (q (q (w 0x36c25f84108c07 0x112c080843f092a 0x7bc0ee40db88c6 0x8ec0cf8232892b) (w 0x6ec024849507a2 0xf420cfc32107da 0x104408d8431048e 0x40419080db033e)) (q (w 0x143422d84630896 0x12740c140db8876 0x52a0c1c3ed0466 0x1304216414b8146) (w 0x93c2b8419f8892 0x36c03341bb87da 0x76c24184fc81b7 0x53431143d18a4e))) (q (q (w 0x125624e80088893 0x152225fc1ef0cde 0x10c2286c411022a 0xc3a2a4c4110d42) (w 0x3b407483d90566 0x6ee04a824f0376 0x61c004801900e5 0x10411b85c702ea)) (q (w 0x1d22b8c3ed04a2 0x14c418782db0086 0x15c409e46058036 0x45407c45718376) (w 0x117430285710182 0x11c21f83cb079a 0xf341068480879b 0xf3621f81150876)))))) (q (q (q (q (q (w 0x6f407e820d04c9 0x45421d843f079a 0x143408a80db0646 0x22106c32f078e) (w 0x57c03943238cde 0x94409e803b0036 0x161c25f8323049e 0xb6c03a43cd896e)) (q (w 0x52c05e8041061e 0x19a20a5c0190146 0x3441f6813d02ea 0xb6c302823e85b7) (w 0x52c00480d10376 0x52e25b8047079a 0xc1c05d853105b5 0xc84259845d0666))) (q (q (w 0x52c12f81ef03c6 0x27428340bb822a 0x6ee08a82608297 0x10ec21882470b69) (w 0x143410680bb022a 0x5d411b40bb81b6 0x344067832282eb 0x147c25b85c284bf)) (q (w 0xfb42c84261827a 0xf3606886b685b7 0x97c0eec1dd08c5 0x8d4128826084bf) (w 0x77416d83ed03de 0xc32c425f84be 0x77406081ba84c3 0x220ddc20d0176)))) (q (q (q (w 0xbfc10044bf896e 0x28c2a980bd016a 0x149416342018032 0x8e41a9803706ba) (w 0x7bc2c3837b0a22 0x15c25b832107da 0x80608a8201097e 0x77211cc0c50861)) (q (w 0x83405d825f0402 0xcbc0dd80db0a1a 0x8dc0c580e88177 0x5d206dc3ed04a2) (w 0x4f20bac3ed04a2 0x59c348418b8406 0x80602180ea8377 0x1f2106c021017d))) (q (q (w 0x58410c425f803a 0x2ee05d806682c3 0x116a105c20b0d55 0xd4434640bb8176) (w 0x12de33d83d886bb 0x2225fc3ed0ab5 0x115a286c35302aa 0x93c09e45118726)) (q (w 0xe2c0c481808a4b 0x58405e418187da 0xdec047823482c3 0xeec1eb455b8762) (w 0x164613a85ac8ae3 0x10b205dc0bb0895 0x5b429e442d8212 0x61c09e453d83b6))))) (q (q (q (q (w 0x18162f581a08b87 0x18be0848113080d 0xfb40ff82070759 0x18c60298440875b) (w 0x1966218866708a1 0x103a236c3c908d9 0x92c136440f837e 0x85c2a982248ccf)) (q (w 0x102c06184068d1b 0x1afc22146a1837e 0x1afe34b84128d4f 0x1b0600085210175) (w 0x9b4362c18f0279 0x1522363c5fb04e2 0x1b1e3638101024e 0x405d843b0d82))) (q (q (w 0x1b2629080008d83 0x18d4364862f0c05 0x180e22d80bb0d82 0x1b0602481050981) (w 0x1b2e24583e709e5 0x2ec36581090861 0x10c41e884428d9b 0x2ec30186cb0d9a)) (q (w 0x1b1e05d86cb0d8e 0x1044359c1130d65 0x11da367c4430d9b 0x27422184110226) (w 0x1484138815f0432 0x152208ec635023a 0x1b1c31a811d0c5e 0x10ec22d80bb0c06)))) (q (q (q (w 0x454087841c8177 0x8d424e85f8823b 0x9ac136812f0cda 0x42420c441d87da) (w 0x1242054549821e 0x2ec30e45f981fa 0x1422301c3310336 0x66c05d86358c3a)) (q (w 0x48436746c78662 0x11dc31846d184da 0x13d422146318342 0x27431882c70532) (w 0x85c296813f06b6 0xf6409e8203042a 0xccc183860307ba 0x1a403883210336))) (q (q (w 0x6d4368812f039a 0x2ec136826b0202 0x1b1a27ac3310336 0x59c284830707ba) (w 0x13d4136826b0202 0xb1c14c850089eb 0xdcc004863d0502 0xf641df827705d2)) (q (w 0x7b40f780c101a2 0x100c18386290c3a 0x15e40e985090936 0x9ac13683ed025e) (w 0x66c05d84f50a1e 0x48420e45018662 0x66c05d826d0a02 0x18d220ec4f50662))))))) (q (q (q (q (q (q (w 0x57c0b385870d22 0x2ec20e813904d6 0x100427a83310336 0xcc425d85448803) (w 0x94c10384bb0ce6 0x1004198819b0176 0x8ec2ab8332883b 0x4f412a84bb0802)) (q (w 0x18d420e84010662 0x1076198819b0176 0x13d6124824b0279 0x1522280c4bb0769) (w 0x66c05d841d0b96 0x9c220ec4010662 0x15160e7850f8242 0x1074200824d0d9e))) (q (q (w 0x59c2c386908aaf 0x862301c13902be 0x161c11f4631836e 0x18a429881630d8f) (w 0x12ec1998331060e 0x155c12c819b0176 0xcc420e81370272 0x12ec33944018802)) (q (w 0x66c05d85570802 0x43c20244018662 0x15242a285578226 0x66c05d841d0802) (w 0x31c22f44018662 0x188a20ec4430862 0x100422546298952 0x85c0aa80a48803)))) (q (q (q (w 0x9ba367c52d042a 0x1514262426f8242 0x9742008522898b 0xb5c0df84d28a8b) (w 0x2ce09080b289a7 0x9b413581cf025d 0x1b4609b813904b2 0x954135819101e1)) (q (w 0x9be12a826e8323 0x143e0e7850f0da1 0x85a368c10f08ed 0x117c368809d0a7a) (w 0x97420084430a46 0x4842e4826c8a7b 0x1b4422145c984de 0xcc431a46d1813a))) (q (q (w 0x1b4e08780a90c6b 0x102a36ac3a107dd 0x3f407c8049019a 0x4e432782148daf) (w 0x100427f853c8c9f 0x94c135453d84ba 0x4ec2b581d3025e 0x10c409086cc8db3)) (q (w 0x11ba366c4430a4e 0x11d2237c3c3078a 0x1b3413644758792 0xbec18083be8d9b) (w 0x7e404680830322 0x15ac36c812f027a 0x7fc3664083842e 0x110a0c8c21703b6))))) (q (q (q (q (w 0x64409e826f0b66 0x76c198819b0106 0x191c3484191842e 0x1b440c886d283f3) (w 0x11220c8c0a90a7a 0x11d421142fb8272 0xc24311816307ba 0x4e417d850b060e)) (q (w 0x14f405483310322 0x11bc23a84708323 0xff60f183fc8613 0x108e32e866d0b39) (w 0x85c21184e30821 0x1126318852c8847 0x116622a83c908b1 0x117c237c3930a31))) (q (q (w 0x10041ec85830766 0x43c054863504ba 0x2a628583070322 0x9aa087c46d08e5) (w 0x64610a852d02be 0x11b608085630a91 0xf5a1f3c48b07cd 0xf9c20244718daa)) (q (w 0x40413681130c5e 0x4f4129854888e7 0x63c19884050a1e 0x11d6080826d04e2) (w 0x142e08083e704d9 0x10c428581cf0821 0x424089827108ea 0x11d605485090202)))) (q (q (q (w 0x106a134c25904d1 0x9b2285c4050d66 0xf0c214451984aa 0x158e2e484188a7b) (w 0x109426980c7080a 0x27407b40c78836 0x66c041840508e6 0xbc409e40838662)) (q (w 0x334041826f0242 0x14f417d841b07b2 0x11d41838545084e 0xf4420c40838152) (w 0x2a420d80830a92 0x148c17d86ca8107 0x9aa07bc25d0802 0x1962178c579040e))) (q (q (w 0xefc1ad82e90606 0x66c23982f10c46 0xf742a282fb0152 0x974200830707b2) (w 0x11d404180f70662 0x9b40c7850285f7 0xf6417d812704e2 0x11d404180f7060e)) (q (w 0x20c2a281dc8107 0x117c26984108107 0xcc428780c681ef 0x31e054808301ee) (w 0x49c245857504e1 0x31c20e82fb84de 0x142a041c08301ee 0xbf431140c78152)))))) (q (q (q (q (q (w 0x11242b6856a87a3 0x15141e8813905e2 0x109e041819b018e 0x14b40ed85270ac5) (w 0x106e198841b0a1e 0xf9c12c81ff0a59 0x9c413681cf039a 0x66c213841b024e)) (q (w 0xc221f3c0830152 0xf9e04183e70a8a 0x4e409b81cf04d1 0x14b431d8622839f) (w 0x66c20d80c684d3 0x4f2063c0830152 0x66c296841b83ce 0xf9c17d80f6884f))) (q (q (w 0xf9c07b42fb818e 0x9c40c7842681ef 0x49c0e7812704da 0x20c17d80c701ee) (w 0x9a40ff826c87cf 0x3dc09381cf0a5a 0x66c06383e705f6 0x165420240838106)) (q (w 0x9b41358121036a 0x20c2c18425049a 0x31e054825d0802 0xccc07bc3fb07c9) (w 0xe4c0638419064e 0x9742008583084a 0x2a421480a90106 0x3dc0a584228153)))) (q (q (q (w 0x14cc25d845f0726 0x160c1ab83310862 0x97420080830a42 0x20c05484ff03ba) (w 0x193a063c25d0802 0x9c405683dd0b06 0x167c32a821702c6 0x66c1f081ef0b0e)) (q (w 0x2a4063825d0802 0x2a6063823f0106 0x92412586030279 0x3de1368271018f) (w 0x11b407b8521086d 0x20c05481010212 0xf3c27f81dc8153 0x97420080830152))) (q (q (w 0x5340b383608107 0x92412585748153 0xe3a093c26d04e2 0xe9c054414b8cc6) (w 0x2f40b08020839f 0x8e0b4802282c3 0x102212ec1970d51 0x3440ba42698336)) (q (w 0x2ce059806682eb 0x132a17dc3e10b31 0x22414b432787c6 0xd8609c85a6852f) (w 0x178218bc111062d 0x4e432843e787c6 0x1016084850687f7 0x4f21fdc3e107f5))))) (q (q (q (q (w 0xe4c233418d831a 0x1066041845a8813 0x1042211c1bf0ca5 0x494218812d0d82) (w 0x6fc20b44258832 0x90c325416d82da 0x11ac2808468837f 0x10a6212826c884f)) (q (w 0x9620ddc1390375 0x18c03a44378b92 0xb8427682b305b2 0x8c36780070a96) (w 0xf6418584a507ae 0x14b41eb815506b6 0x10dc0ff82070952 0x63c0cd84190ad6))) (q (q (w 0x9c40dd826d018e 0xfba063c1dd084a 0x121c0af8215039e 0x4f4129841c839f) (w 0x10a427f818f039e 0x148c06341cf818e 0x31e2128271039e 0x220e7c1950c91)) (q (w 0x5ec2f742b383da 0xe9c10a42d987c6 0x121c1f7865b02a2 0x31c0ee843b038e) (w 0xc2c0a184868617 0x124a063c0c70876 0x94c2b4430b84aa 0x90609c8240874f)))) (q (q (q (w 0x95612a81c304d5 0x17b220ec1c70285 0x6941194425813a 0x5f2214c65d042a) (w 0xacc11a417d80aa 0x11260f7837a886f 0xda2216c1150859 0xc14078436987c2)) (q (w 0x11b60a381ac88d3 0x1902048c0910a5d 0x124409e408d811a 0x5e42e044738932) (w 0x155c34f842088eb 0x124e05d83ee8923 0x10ca0ebc1d704e1 0x10b6216844d020e))) (q (q (w 0x4f2265c51107c9 0x1632269c1eb02de 0x134c11a44ed8372 0x54c2de44d3846e) (w 0x165c01986b68a03 0x5242ef45038c9a 0x6e435b84ec8a0f 0x13b60ba813c8373)) (q (w 0x19321cec2cf0739 0x19c2019c5970066 0x59c310450b8d2a 0x2400681b28a1f) (w 0x19f2296c1ed0426 0x19fc1fc452f801a 0x30e06180fa87f3 0x56a18ec3250639))))))))) (q (q (q (q (q (q (q (q (w 0xcfc1ec415b801e 0x14f614d845e8a67 0x10ae07c84770855 0x52a2a2c0490821) (w 0x50c21d414b82f6 0x3f22a5c1b50a93 0x16d42a54557808e 0x187c1ec454b84c6)) (q (w 0xc424f85f28ac7 0x64c256852f0a5a 0x50c10a8623030e 0x9c224fc1510bb2) (w 0xd5c1b2452d8d8a 0x15a60aa82810b06 0x10603b80410261 0xb1c1b2838706ad))) (q (q (w 0xc00380a48adb 0x106020807a8aeb 0x3fa0aec15d06d5 0xf7406340ff80a6) (w 0x2bc1ff80ea86d7 0xc4c1a640ab8156 0x129406340af8252 0x141c16181b08253)) (q (w 0x6942b643ff8292 0x17400441a7834e 0x15e629780a48adb 0xe022c6c3e30b5d) (w 0xd921c0c16b069e 0x1004226459582a2 0x17dc0f0814a8803 0xf720a5c32d07da)))) (q (q (q (w 0x40407c41e1867a 0x166615382a28b2f 0x113608e810d0899 0x15322d3c6d70875) (w 0xd7a2d7c389054a 0x18aa145c5370516 0xc419384cd075a 0xd442d884bf0296)) (q (w 0x6c20a5c17b065a 0x49428c43278932 0x133e1f684ce86bf 0x17c228cc32d08a1) (w 0x1474191453787da 0x14f415c432383de 0x1984214826a8573 0x924214c65f07da))) (q (q (w 0x150c04880a48a3b 0x85c2a983ed094a 0x3fc21d453d83ce 0x27406284850d0a) (w 0xe9c21881e7042e 0xadc197853d08c6 0x2742cb826c81ff 0x18fc21d4485842e)) (q (w 0x14cc13881b50d56 0x8ec10383b508c6 0xcbc10a813f090a 0x14cc23143b5856e) (w 0x80c221826d037e 0xe9c21881e303fe 0x3fc2308325076a 0xcbc1d38431018a))))) (q (q (q (q (w 0x57c31440ff856e 0x9c4136813d049a 0x13720dfc12506be 0x112a1afc32f0256) (w 0x16e409e4107820e 0x1f403c801b005e 0x45422d40798076 0x146407f848e876b)) (q (w 0x40c22d841f0252 0x10c400081010212 0x2ce08081270166 0x19405b40ff820e) (w 0x2fa032c62d01d2 0x194127813d0036 0x10c405980670202 0x804189401b81fe))) (q (q (w 0x6c03140658672 0x2404980db07da 0x10c4080810d083e 0x19c225834b01fe) (w 0xcac100401b8166 0xcec35a825e80c7 0x3a4075824f0b6e 0x7431680b681d3)) (q (w 0x2fa083c5b701ce 0x41c036c0af00da 0x19403383ed01d2 0x2404980630696) (w 0x2cc225810d083e 0x3a608080ff0862 0x18e049806300d9 0x39c00e8297016d)))) (q (q (q (w 0x19c06d80630b6e 0x107c004809300ca 0x40407f8431021a 0x2cc225834b01d2) (w 0x3ac19d81d080c7 0x19400d80e900c6 0x404004809301b6 0xcb407f843100ce)) (q (w 0x112c086841f0696 0x7405f401b8166 0x40403280eb0b6e 0x10c401d810d083e) (w 0x2cc225834b01fe 0xc5410c83c6803b 0x8dc072834d0156 0x57c0b28075005e))) (q (q (w 0x254170813d00f2 0xec0ba801d012e 0x10c403381010036 0x43420f83ed01fe) (w 0x6e059844b0696 0xd8c21f814508b9 0xd3418a85ab0c7a 0x6d40078011008e)) (q (w 0x1d402c843b00fa 0x25c1708019001f 0x2cc225810d083e 0x6c08080ff0862) (w 0x7435780bc803b 0x640808075001a 0x107c04b82e10036 0x10c4059844b021a)))))) (q (q (q (q (q (w 0x38c057401d81fe 0x25c170801d0086 0x43420f80ff0862 0x2fa00ec0b30896) (w 0x6c00c801d00ca 0x4041a5810d083e 0x3fc21880b30896 0x40419e80be8037)) (q (w 0x43420f80190696 0x10c400d83cd0896 0x76059806701fe 0x10c03a800d0169) (w 0x64080801d015e 0xf34225810d083e 0x19c07f84310036 0x3403a401d8166))) (q (q (w 0x1abc19d80e1016e 0x641a58101003a 0xf34225810d083e 0x19c07f84310036) (w 0xb84007401d8166 0x7404b80dd01be 0xf34086841f0032 0x112c03381010036)) (q (w 0xed407f84310166 0x116a007c0b30896 0x6e00784110226 0x6c18a80c70d91) (w 0x13cc28f85ca803b 0x1044088844b0d92 0x414218402f801e 0x3c208802f0087)))) (q (q (q (w 0xbc085841e805f 0x1fa017c00f0822 0x42c218841f003a 0x6c0078411020a) (w 0x742e58042803b 0x404136800f0822 0x117c1ae845c803b 0x118c169843903be)) (q (w 0x13cc25285cb037e 0x6d429084430002 0x157c24583e90876 0x42c0258431083e) (w 0x741968451020a 0xbc00d800f0822 0x6c088844a8037 0x1492007c00f0822))) (q (q (w 0x1a64004401b84a2 0x23c004401d80aa 0x82c132402f85f6 0x2ec2a8841e8087) (w 0x10c22884a307de 0x10fc1e583e1001e 0x22021c19b0002 0x171c28381790502)) (q (w 0x1661f084d3046e 0xf742188307022d 0x141c1b78281079a 0x4021843b078e) (w 0xb5c19a40638d86 0x1a642b381c50822 0xbec031813d02de 0xf84007831b05d6))))) (q (q (q (q (w 0x10c21d80590182 0x1b0c1e3843f0796 0x3c19784d10002 0xf2c00083e107de) (w 0x116c190845b087e 0x18e1b3865680b3 0x86c1ee8315083d 0x52c22f806304ca)) (q (w 0x10c21d83ef00b2 0xf841e386c3001e 0x10e000843f0796 0x5bc12581c30bdd) (w 0xb0c008828280b3 0x141c2988327051a 0xfbc02c813d0292 0x145c0c1401187c2))) (q (q (w 0xecc1bc858f0746 0x142422d40598726 0xf8400780590946 0x4dc00085710022) (w 0xf2c3618531060e 0x1661e383d7087e 0x19618a809f0bd9 0x112c1f0805907dd)) (q (w 0x421f83cb0086 0xadc032832e80db 0x1042032c3c7001e 0x101421884e304de) (w 0x128c22d80bb013e 0xf84007806508a2 0x1b409e83070876 0x10c22585710022)))) (q (q (q (w 0x1b0c1e3843f0796 0x41f083ef0002 0xf1c1ee843f0796 0xbec2aa859280cb) (w 0x13d41f0801109a6 0x18e031806480db 0xdb40bb84cf04f5 0xf841f7858b027a)) (q (w 0x10c22585cf0022 0xd4431283b90002 0xf2c031845f0d86 0xc62032c3c7087e) (w 0x150403cc4a30176 0x1941b785310b1e 0x173c31280110772 0x18c22f835107de))) (q (q (w 0xf1c36180430896 0x421f83cb07c2 0xee403c858e8023 0x11e43128531051a) (w 0xf2c1f0835107de 0xf1c1b78001087e 0x16422540438d86 0x10c22f836f037a)) (q (w 0x1b0c1e380110876 0x10fc1e583e107de 0x5ac1be40438002 0x14ec2e8845f069e) (w 0xf1c36180430c16 0x440da843f0796 0x16a40f984948087 0x117a02cc3bb03d6))))))) (q (q (q (q (q (q (w 0x10c425080638cca 0x7411d8251032a 0x16409e816f0bfe 0x6d40e084110a02) (w 0x112c1f083ef0022 0x10fc1e5804300da 0x16600086c3078e 0x114412784f70861)) (q (w 0x6c4017805b09a6 0x1ae41ac845f0c42 0x104428080590b9e 0x1b422583e10382) (w 0xf1c21f83cb0086 0x1b0c00881b50002 0x1234046823c805f 0x15412883590012))) (q (q (w 0x5bc2ff801d035a 0x1044280802f027a 0x1b422581c100b2 0xf841e386c307de) (w 0x6d4000843f0796 0x9aa00ec0430022 0x6f4225802f89ea 0x6d4021801d0876)) (q (w 0x2ea000c0010022 0xeb42ad40118256 0xb6200ec3e103d6 0x6b2021c1950326) (w 0x146202cc1af02b6 0x3c07e406580a6 0x1e60a9856e80db 0x1f6119817b06a5)))) (q (q (q (w 0x6840d1816d0bb5 0x24e1a884be80ff 0xdca04ac29b0a8d 0xf5c09c809f852a) (w 0xa4403b40ab87a2 0x15da00fc27b003e 0x21c2d140b3854a 0x2de17c80f0816b)) (q (w 0x5ec0d7815f08f9 0x36e0518224817b 0x29206ec39d0595 0x40407e40df8196) (w 0x386023809d01ee 0x78c0f7850f0d21 0xa5425b40e38426 0x7bc348837304ee))) (q (q (w 0x4f424f80e583c6 0x17407181e303de 0x39e05d80a481c7 0xd5c2e180a9047d) (w 0x7bc23e81410a5e 0xacc31e821303c6 0x1a441b7823e81d3 0x4160f181ef01ff)) (q (w 0x97403b82690731 0x9e4151838d0722 0xfb429983410cf6 0x4f40bb869106ce) (w 0x78c31e800b020a 0x3a4159843b03de 0x17ac0364107865a 0x18dc0cb838c80db))))) (q (q (q (q (w 0x1b4083807b00e6 0x2c082813d02ee 0x78c074843b0c7a 0x27415983ed065a) (w 0x198c09180b280f7 0x1ec09a818f0546 0x41409e817700da 0x2c31e809d0876)) (q (w 0xacc074832d07da 0xd5416e400b83c6 0x9e409e82a306de 0x14cc069867b0806) (w 0x7b400580f7024a 0x78c0f78691065a 0xd5c1b2823e8017 0x84c0f7800b00db))) (q (q (w 0x9c2005c2b3002a 0x1134210407b8cda 0x404248807b023a 0x2ce0f7823e80f7) (w 0x3e406086690471 0x28c03d83ed013a 0xdbc1ab813d02ee 0x2c059836506c6)) (q (w 0x5410981e303de 0x160c036400b8566 0x84c15980150016 0x1a2c0d5400b83de) (w 0x3fc09e406d8932 0x28e0f181ef0b3a 0x2ce04186ad0825 0x292074c22b07dd)))) (q (q (q (w 0x91c18b40ff861e 0x12cc2278435082a 0x17a4234867a820b 0x426128803f020f) (w 0x42e16583430971 0x117c22583f10861 0x5e410981b2821b 0x38e00580e30016)) (q (w 0x14c07d41118876 0x17b4199845281f7 0xc7c2f483d9060e 0x44e0078111013a) (w 0xf6405882ff0131 0x7b408380f101de 0x17b422c40b183c6 0x3c088809d06de))) (q (q (w 0x41e0f781e30d22 0x132c07d8589095d 0x13841ec83b30976 0x2c207dc35706ca) (w 0x39407d80d1007e 0x7bc0898107027a 0x444005821303c6 0x17ac07a403f801e)) (q (w 0x4d4011826b0082 0xdbc2c1813d0176 0x1061f1819b013a 0x5a413580770209) (w 0xb9402080e502ce 0xb401a8027071a 0x5fc2c082370182 0x7bc348803f07c6)))))) (q (q (q (q (q (w 0x444005800303c6 0x169406f403f801e 0x17b4062842e8083 0x44403bc09d01f2) (w 0x3441bf40b1801e 0x17a4058830509de 0x7bc02083d90cf6 0x2c00181e303da)) (q (w 0x16d40cf403f807e 0x44401f823b085a 0x114c08085ec8163 0x274058808301ee) (w 0x162422c40b18222 0x3162f684530642 0xdbc062849300f5 0x78c05886690d22))) (q (q (w 0x89c114822b013a 0x7bc088819b007e 0x13bc2f68518807f 0xc020809d00ee) (w 0x1041ec867b001e 0x44401f81e30006 0xfe0f781ed0016 0x20c020c4b308c9)) (q (w 0x4f41b084a30876 0x1b401f822b0496 0x78c0f7821301c2 0x102425d83e480ef) (w 0xf642c180830766 0x129405680110876 0x3dc03b80a509e6 0x2c070806d0006)))) (q (q (q (w 0x460f681e30426 0xdbc01283910731 0x117402b826906ce 0x1a4400580e90966) (w 0x7bc008843b03c6 0x195a012c0e3007e 0x43c227806d837a 0x78c34883670966)) (q (w 0x160c0f780110876 0x195c22f407781c6 0x12ec086407b84d2 0xc0408482110163) (w 0xa7c07f827b07b2 0x8bc03d803d0072 0xfbc09e80a5045a 0x9403b836f06da))) (q (q (w 0x2c00181ed0b06 0x7bc3488367007e 0x44071843b03c6 0x4428c80e68023) (w 0xc01f82b701c6 0x432005c1ed0016 0x1d403982bd026a 0x13b401e84bb0262)) (q (w 0x8c1f6836f027a 0x46001832d0176 0xf9a011c06d08bd 0x961f6817f098e) (w 0x7bc0f18011047d 0x4433680a28023 0x4bc0b184ec8023 0x2c201cc0f70432))))) (q (q (q (q (w 0xbf41ac84ed004a 0x2ec01c821902c6 0x15c0084039865a 0x2c0f181ef0072) (w 0x460f181ef0d22 0x1741a384ad01c9 0xbf2008c01102f2 0x7bc28583f902a2)) (q (w 0x86201cc00b03c6 0x1a1c0db403d8016 0xfe00581ef007a 0x10ec22583670045) (w 0x8e0f181ef0d22 0x6d433686050875 0xd6401280230b3a 0x7bc09f81590d22))) (q (q (w 0x4dc008800303c6 0x2c10c8039007e 0x8e20c843a8023 0x1242c240398cbe) (w 0x19b40af84130432 0xe40f18083027a 0x1b6136810104d6 0x1b603684290875)) (q (w 0x11b2039c083084d 0x1d60f1813d038e 0x93403a80730875 0x7bc036823b044e) (w 0x5ec33a406d8072 0xe401f806c80e7 0x14740a3813c8073 0x1d614b800880db)))) (q (q (q (w 0x12d412483fd02fe 0x1de03683ed027a 0x9d40228557003d 0x93418c8575025e) (w 0xf741eb81910772 0x58c0a6815f0d22 0x3dc08080770272 0x2ec10b809d0aa6)) (q (w 0x8541f6849b00da 0x127403a401f8072 0x154c10b83ed0936 0xf1423240458072) (w 0x53421d808308d6 0x1b40228249027a 0x8541f6849b003e 0x71c107401f8072))) (q (q (w 0x1162ab84d88073 0x18ba036c30b0279 0x1d608082710396 0x185c03a85c500d9) (w 0x4f2036c43b0202 0x76c11140758072 0x122c06684310a4e 0x10ec03680750ce6)) (q (w 0x1d600f84430642 0x18e203bc01f0885 0x1dc244807b8386 0x1b621d806d00ea) (w 0x1b203ac2d1066d 0x137c31f406d8336 0x8ec0c481ad0976 0x1b40e1826b04aa)))))))) (q (q (q (q (q (q (q (w 0x40402380c280ef 0x95413884cd0866 0x1dc22281c304d6 0xa6418e4077803e) (w 0x11da051c3ed0712 0xd5c32d40b1813a 0x1a142b184d903ce 0x13f421940c582a2)) (q (w 0x79c3218308819b 0x37e10b85d90406 0x164a036c06d08b5 0xfb4259854305e6) (w 0x111a070c06d01be 0x27400f80e108ee 0xcba070c10101be 0x2b400480c500ba))) (q (q (w 0x79406f813908fe 0x1d2062c0e102a2 0x18741bb861304fe 0x69c03a40e388b6) (w 0xdb4183831905d2 0xd941c380e307b2 0x18f400a84c30956 0x7c05285750af2)) (q (w 0x80c0f2813908b6 0x37c062868503ce 0x5440a181cb0202 0x1824036407581c2) (w 0x9b42548207040a 0x4f2036c07504e2 0xe601c806d00ee 0x10f434d406d8046)))) (q (q (q (w 0xa240ae40758826 0x13ac048837a80ef 0x37e18a83dc818b 0xdaa070c31107b9) (w 0x5440d4868f0bca 0xe41f740e38026 0x51c32e40e78946 0x3a610c82170cbe)) (q (w 0x6dc1d080e708a1 0x86410b86430bb2 0x76c29340e7818e 0x8541f9863e81eb) (w 0x8ec291851101ea 0x50c13583d1085e 0x31c09d81c304aa 0xeec25940fb8882))) (q (q (w 0x51c31f8455027a 0x3ee07d80c702a2 0x12a4136810108ed 0x1102082c09d0932) (w 0x414138810108ee 0x39c04e844101f6 0x4f40a3822081f7 0x110c08080b0820b)) (q (w 0x179c0cc40b184e2 0xf441de85e506d6 0x54431f81a50352 0x1a3a083c0c70026) (w 0x15b2084c10b002a 0x9b42b18109001a 0x85431486230112 0x360e580c7020e))))) (q (q (q (q (w 0x85431f83bb0931 0x71c0e1800d0836 0x31c07380fb0162 0x40404e86d6801b) (w 0xd6c08540b18876 0x39e06383d907ae 0x9b207dc5450341 0x4f40c781cd0162)) (q (w 0x13c07d40b182be 0x10ec041845b025a 0x13e0588271027e 0x4e417880e70ad5) (w 0x39e096845a8163 0x6d41b3835b01b9 0x31c13682710b52 0x564058808301ce))) (q (q (w 0x4c21d804f0272 0x2c621e81a0809f 0x18405884a50ae9 0x1860238013027e) (w 0x9b206ec43b0106 0x39a034c26b00d2 0x40c07e40e78106 0x2841a484210866)) (q (w 0x1ac1628009076e 0xa541ad80e704e2 0x81c2d4825307b2 0x10ec041813902b2) (w 0x15c0238013013a 0x31c02780dd00d2 0x39c289852c80d7 0x13c06e806900d6)))) (q (q (q (w 0x106a027c43b018e 0x9b41388629031e 0x1112034c2150a26 0x4040968121019a) (w 0x1ae04e808300d2 0x101a059c1010165 0x17e408084fd0d5a 0x2cc092809d0202)) (q (w 0x10ec027806b013a 0x18a40b384708167 0x2cc13682710ad6 0x31c027821500d6) (w 0x5b410f404f8876 0x1a8c03f406b8bb6 0x1a6c205407f833a 0x1ac03fc07f0167))) (q (q (w 0x57c362406b825a 0x4fc11d806b04e2 0x4b403f406b83b6 0x1fe135826d036a) (w 0x10ec03f81ff00d5 0x13c10b8219027e 0x9c40af856a80d7 0x2ce2ed80b280ff)) (q (w 0x37609f80fb0875 0x6d4350805104d5 0x1fc09280b301ba 0x85c0ed813f0876) (w 0x129a028c04f0432 0x14409682df0a9e 0x6dc0fc836d06b6 0x85c10c806b0a46)))))) (q (q (q (q (q (w 0x1b12028c0c7009e 0x9b4138851303fe 0x10cc07a821680d7 0x85c0358121088a) (w 0x10ec0418051009e 0x86409f805100ea 0x13e21d8083009e 0x1142028c13f0c09)) (q (w 0x1812006c00d009e 0x181c10a404f881e 0x1ae0f385930ae2 0x15fa03ac4a904d9) (w 0x2ce12985c50242 0x36006851900d9 0x64432a81bb01c9 0x7c1f740dd84d6))) (q (q (w 0x8540b1869081cb 0x92c1158249027a 0x39e1f0801f018e 0x3d60e982970d11) (w 0x8c41ad84e50011 0x61c34880610d02 0x55407a813b039a 0x37407b8215042e)) (q (w 0x7e2030c26b0376 0x6d4030800b0bba 0x3941f080e704d6 0x20c22985830812) (w 0x3400f80c70876 0x38c237845680c3 0x1ac0d286810082 0xecc09e824904d6)))) (q (q (q (w 0x8540a3863f02a2 0x160c32f80e9007e 0x7c06380f700c2 0x1a04052403f801a) (w 0x4f4124826b034a 0x2c10a8147029e 0x2e252865f01d2 0xfc28c800d018e)) (q (w 0xfc28c80c68083 0x12426d841680c3 0xb3c2ce81b50342 0xd9c0b18345027a) (w 0xefc34885a50602 0x3dc096843b05e2 0xc0c0274049827e 0xf641eb835b0686))) (q (q (w 0x10ec09f80490c12 0x1042c180f7025a 0x3401f851900c2 0xf601e82148083) (w 0x13fc00680610082 0x36006803f0a32 0xfe1f080b50011 0xce01f83e10065)) (q (w 0x140a01fc3e10371 0x10c039404187c2 0x12607b80688087 0x30a027c06d018d) (w 0x494218406180a6 0x104402581010982 0x1a6027812d001a 0x161c0ee40738cce))))) (q (q (q (q (w 0x4f4289861700fe 0x1ce03485fb00e6 0x1044221800f0d2d 0x2d6006807300ff) (w 0x13c1d3826f0279 0x13e03480b50a26 0x117c1a884c90145 0x10c412183250d3a)) (q (w 0x1cc00684870886 0x13e06381dd009e 0x18fc21d80530019 0x63c09e820700ea) (w 0x684027826d04e2 0x4fc103863f0876 0x9b40c7813d00ea 0x14e0278271036a))) (q (q (w 0x3dc029851300fd 0x1a9a029c00d009e 0x40400684fb024a 0x1a6029812d0822) (w 0x14bc1b283850985 0x544028843a80e7 0x4b40278069007a 0x6d400682b700a6)) (q (w 0x1a401e814d005e 0x2c06e4051809e 0x2e0288069009e 0x58c1ee833f09fd) (w 0x99c124802f05fa 0x1a401e80510016 0x132005c04f00a6 0x8a026c413087a)))) (q (q (q (w 0x48402440518016 0x148c23384230826 0x10cc059806d0c46 0xf40ed84450a4e) (w 0x20c027800d042a 0x1ca029c00b0876 0xfbc2ea863d002a 0x54434285d9007a)) (q (w 0x2ac2b14069809e 0xfbc30084990962 0x2c01c80690a46 0x864044803d00a2) (w 0xf5a039c04f042a 0x9041018563013e 0x2c01c806907a2 0x13c01e821500a2))) (q (q (w 0x12640c2826a80ff 0x1ac01e863d00e6 0x2c01c806900fe 0x224004804f00a2) (w 0x116a039c2150432 0x41412a84bb0b12 0x9c401782070202 0x51c00681a904d6)) (q (w 0xe403480730c12 0x1fe02780510016 0x13c035807b0279 0xe40348073028e) (w 0x8fc03f80510016 0x144005803900d2 0x1ac291823e80d7 0x144005803900d2))))))) (q (q (q (q (q (q (w 0x3400586be8073 0xae2028c00b088a 0xadc168823f0a46 0x1044006804b00a2) (w 0x2c2025c00b00da 0xadc21d80830bd6 0xf409f800b001a 0xe5a028c04f0096)) (q (w 0xd9c2c486450812 0x4bc25d80ad07ba 0x160c0a3813d0cd6 0x1440bc80e90cbe) (w 0x3dc00682b70072 0x12c01e800b003e 0x1094273401f809e 0x10ec0ac813905fa))) (q (q (w 0xf401c8003001a 0x72c017404b809e 0x13c01e804b028e 0x81c239404b803e) (w 0x154304814700a3 0x13c0e5826b0072 0x5c412c4069803e 0x48403484a90356)) (q (w 0x72c02a826b04e2 0x156025801f0072 0x12404e81210199 0x126222804f0432) (w 0x145409c81370989 0x10ec041804902b2 0x2c00f804b00aa 0x14200fc0390006)))) (q (q (q (w 0x182428a81a902be 0x126401140498006 0x9b4138804900ea 0x2c027801f0202) (w 0x1141ab401f8072 0x158c08084e106ca 0x81424c841b04da 0x14c0a1841d0386)) (q (w 0xadc10a8219013a 0x7c01c804f001a 0x3409f804c8047 0x8c0a8843b0106) (w 0x3201cc00b003e 0x54421d813f0d56 0x182022c01f0046 0x1140da82710202))) (q (q (w 0x17242198445001a 0x10ec041814d0072 0x2c00f802302a2 0xbc0da86aa8017) (w 0x5340a8843b0016 0x3400f8023027e 0x24c35885fc8017 0x4f432d81730086)) (q (w 0x1532006c35107da 0x131c0fb401f872a 0x3ca011c3ed097e 0x9e06c80d5004e) (w 0xe22017c1730125 0xe61f682b50556 0x6ca016c02d01b1 0x161a022c4c302e2))))) (q (q (q (q (w 0x4cc04d4049828e 0x9e01380ec8097 0x1361c4818d071d 0x19c027c00b0001) (w 0x14e1dd862480a3 0xe8c0114055809a 0x142011c2330ba6 0x19e0ee8061807a)) (q (w 0x112a034c48d0b19 0x15a411f406b8016 0x112411f406d89fe 0x1410c81550a1a) (w 0x1b603683ed0006 0x1b603680130079 0x121c26a866f06ad 0x17d40ee406d80da))) (q (q (w 0xf403681550502 0x78c17e406d82aa 0x121c01e866f0aa6 0x1112036c05100da) (w 0x7bc0624073861a 0xc02e847480eb 0x1ee09c84d68007 0x192203fc1cf0715)) (q (w 0x12b2021c17b0086 0x79c1bd408382f2 0x10e1f180428113 0x24e0bd83e309f1) (w 0x1c3108151014d 0x148c230409b8652 0x28e0a8803c813f 0x1082055c5f508c1)))) (q (q (q (w 0xf8423040ad822a 0x2ce27f84608163 0x118205ac3b108c1 0xfac23040c38afa) (w 0x31e27b845e818b 0x10c4225824700c5 0x8f409c859e80c7 0x3361b481ef02f6)) (q (w 0x19e401a84bd092d 0x85c19180870066 0x9840f783ed0b0e 0x42438051019a) (w 0x1d4028403380c6 0xfb4031803306a2 0xfdc13b847a8067 0xd441f6800d0406))) (q (q (w 0x3606485cd0292 0xd441f68591003d 0xce0198000803f 0x16e05d805b065d) (w 0x25c07580d100a1 0xee1a0833b0076 0xec28c80c70861 0xcb430d403b85c2)) (q (w 0x175c1ac8044812f 0x6ca016c3ed005a 0xfc1d181530bc6 0x3bc176802d0466) (w 0x63c09a80330102 0x1ec0ec85c3077e 0xd0419d83ed03aa 0xabc152816706e6)))))) (q (q (q (w 0xb6196829305ce 0x14a41af82070279 0x25c19680cb005a 0x1652016c1e102ce) (w 0xa0c34283bf0746 0x32c2ae81d500f6 0xa4c1b9802d0016 0x25c19681e102ce)) (q (w 0x1161d18560805b 0x1141d8821306c9 0xa0c0b080a105da 0xcf419683ed0aba) (w 0xae2022c2930682 0x10ec1d185eb0b5e 0xdcc29f820f042a 0xb3c1f683bf008a))) (w 0x1464065802d012e 0x37c14982e7055a 0x2d865a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,182),(1,8486434621845811880075),(5,1581239),(6,337600488052886129315450858990777235005574),(7,33),(8,9187482954240879911051),(13,103916399558813),(14,1094498969231777973),(15,614091710400100373839113404588),(17,340323079457516809423017677124865271169194),(18,1058470172212813963),(19,66497856892333821558685842),(22,616562149869661909604816330896),(23,601709892007997351097147957386),(25,1094498419476005020),(28,1058470172212961421),(29,70730462486706602156105867),(30,136901748514982),(31,8965964399368870273158),(32,8965964399369407144070),(33,129207784399023),(36,1094477526070583465),(37,4543735174600477716932271952494728),(38,9224430507025579278504),(39,193),(40,186),(41,1121529913650462901),(42,75567051298966948011393192),(44,8486322025807343861928),(45,1008928922346332303),(48,16711606438),(49,15705047196),(50,123710023786511),(51,16241844390),(52,73450914353572713774268550),(53,1499200),(54,13893034119),(57,8264979067333490630688),(58,1126033512673534135),(59,36271648864106050285371436),(60,1040445325121503367),(62,75566350250608711869808815),(63,1126029114627039402),(65,8523238035801190285451),(68,9224466535821323182226),(70,1126033512673271955),(72,14161469587),(73,1103511113872875695),(74,58829241442321),(77,8523328103945447071883),(79,15772401778),(81,1121523313359118511),(84,1040455771018895529),(85,1058472919313989746),(86,1008889883777048600),(87,8302025739450220486801),(88,16845856882),(89,14899699826),(90,1126024165750882418),(91,66498779342142890883367052),(93,123160269013145),(94,1058448728514699406),(97,8707921675711766184050),(98,842266599142613106),(101,136905574064281),(107,123709286916303),(109,100615582834826),(111,136904768757913),(112,136904768757964),(127,9187455941986816770182),(161,127005875372207),(165,73450914551758589800177839),(171,8523413684433464967302),(190,1058442681200550027),(192,71335294344913888814252206),(197,134702188298408),(228,824254950418817166),(235,1121515067424448672),(238,2031858),(244,9224218816401206624403),(254,36271980932527024283156552),(262,534850549461091679044518412422),(264,1013431976714248337),(270,1008892084948238368),(287,1982694),(313,9224493566767822184658),(325,1044962122311278798),(340,1126029114627170474),(345,842273747645841542),(356,67103057766501668680491147),(358,8191286724913870004363),(364,1058449279075877039),(365,8228090130622240235674),(368,123709286916241),(372,123159598211216),(378,14832787602),(381,1121529911972421813),(419,932341341543014539),(436,1094477526070542490),(442,136355079839911),(445,1126033512673460370),(448,124806046244943),(466,1121529913650340019),(483,2031798),(486,102814874558598),(489,932341891634380939),(506,1103480874954039442),(507,1126034063570518228),(508,8228090126223656927371),(509,9150679563924799938729),(511,75264155671189248107995305),(512,8265145753304180457519),(514,6509797398),(518,123158188392481),(530,83018429882400),(533,102265050628118),(539,75564800543959784178663558),(572,1094503917638443206),(573,1117019716349132998),(576,35737886384160),(577,12282380311),(579,2031846),(582,1094477525801844870),(587,1121529912374952103),(592,1094504467595583658),(593,16779059407),(598,1040432130981970062),(605,15033663581),(606,1126029113016426669),(607,8670987650768647307402),(611,1126029114626760843),(614,103915594293390),(627,133603213631638),(628,1126033512673812693),(630,8228090128972100378763),(632,7181451338),(642,9150679564477508780242),(644,6510280736),(652,15101321294),(653,75566534713553545852207242),(661,109413689245831),(664,136904701575337),(666,8966176093294126809288),(667,1004405533187612826),(668,1121523315976560841),(669,1121523315976298665),(671,128108541313191),(673,9224493566766748197045),(676,127005875372078),(677,1040432123599093792),(678,9224435015574619799756),(681,12282380423),(684,1126033512673747122),(690,1094503917571113162),(697,1094504467595583690),(698,10201784459),(701,1117019716348870822),(705,15772401851),(707,133603213631654),(710,1058448728716075162),(713,136905506881717),(716,121509860958346),(717,9224214307853508649130),(720,8191286724913869758603),(723,837765197866467350),(726,9150679564477508681926),(727,9224435015574619824334),(728,1094503917571096746),(730,35738154819616),(731,123709890822301),(733,1126033512673779925),(735,14564352146),(746,98416425255046),(747,75566829861463123251609746),(767,842269349196734606),(774,74961924229792541808378024),(775,954879133305340103),(776,60150922525369571753476231),(778,123155503849561),(780,128108541386920),(784,96768768655499),(786,1121530463943221474),(787,9150625516330419536014),(793,123159866613912),(795,114912791191690),(806,1094478076094898346),(813,9150625516330956480680),(823,133603213631623),(824,842273747176325270),(827,16711819465),(833,1126029114626941098),(834,127005875388591),(835,1040434330542112918),(838,100617260572810),(840,136905439903924),(841,123708011577497),(844,9224218816400804126867),(850,8966176069101918019757),(853,43433930907686),(861,129208120270962),(862,16644923619),(865,1884342),(867,126456388051110),(875,837748698682490902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x80c10485530419 0x32c149802d0272 0x419e834101be 0x14401e8000805b) (w 0x94028404586b2 0xfb4022804d0c6e 0xf7411f8531065a 0x1a340004025867a)) (q (w 0x64012803b0baa 0xefc18280b9017e 0xcf4065802d0682 0x641de82e08033) (w 0xb8200cc02d0196 0x6401680cb0772 0x94412580328033 0x943528022804b))) (q (q (w 0x8e19683ed02ee 0x7c412b8099004d 0x8542c380330772 0x1b0c09c813703ae) (w 0xcec1b9853f047e 0xf641ee80190682 0x68200cc677067a 0x112c21d8065037a)) (q (w 0xf4005813f02a2 0x6600c80510002 0x25422f4025878e 0x121c0ee807506a2) (w 0x146402883ed0822 0x961678019004a 0x9e02880750001 0x11ec1ba852b0505)))) (q (q (q (w 0xcb424383c70516 0x9601282e30032 0x13c200cc0190d7a 0x14641a7845f0536) (w 0x118200cc0250032 0xd4402940258942 0xee0f58460805b 0x1182022c3ab08c1)) (q (w 0xf7c2304065875e 0x206246846080f7 0x118204ac39f06ad 0xea423040978746) (w 0x2861cf82ee8133 0x118205cc1ef08c1 0x7c423040c78772 0x32e24b84608193))) (q (q (w 0x1182066c54308c1 0x11e423040d18a0a 0x366274846081ab 0x118206ec55908c1) (w 0xfdc23040df8ae6 0x3962c9846081c7 0x1182073c5ad08c1 0x189423040e98b76)) (q (w 0x3ce2b2846081db 0x118207ac53508c1 0x193423040f78cde 0x4062c3846081f7) (w 0x1182081c3fb08c1 0x175c230410585f6 0x4261bd8460820f 0x772085c5b108c1))))) (q (q (q (q (w 0xe7c11f410d873e 0x2360468460821f 0x118201fc03f08c1 0xe9423040418082) (w 0x44e1b484608223 0x118200ec01d08c1 0xe7c34841158296 0x4762738460822f)) (q (w 0x19a090c27308c1 0xbc2304067873e 0x14e0298460805f 0x1182024c04908c1) (w 0x224230405580aa 0x1a603484608113 0x118203ac07508c1 0x7c230400d801a))) (q (q (w 0xce0198460803f 0x1182011c02308c1 0xb42304027804e 0xe6c03b8398805b) (w 0x2b608c80ac80ef 0x84208cc3070665 0xf4a057c0af0032 0x21405a412382e2)) (q (w 0x49605080b2810b 0x36c045806d0149 0xac01a80ea81b7 0x1be03780be806b) (w 0x26c09e83530111 0x724037812302fa 0x15d405d805d07da 0xbe42df82e9065a)))) (q (q (q (w 0xcb404580a105da 0xd4c084406f81b6 0x5f40a1809b8426 0x1bc17480710c42) (w 0x22c05082ed058e 0x15d405d805d07da 0x6ca037c0db065a 0xa8401b84ad0136)) (q (w 0xcb405d805d00de 0x28406d857507da 0xf6c243406f8116 0xb2425683470c32) (w 0xbb417b82770b7e 0xc401b808b00de 0x46c36b403181b6 0xc421d842b006a))) (q (q (w 0xbd42ba800f013a 0x1bc09282ed05f2 0x1b5a018c08b01b6 0xc4166843b0b42) (w 0x3c04e806f024a 0x2ea018c08b01b6 0x2bc05980358106 0x128c01a406f80a2)) (q (w 0x1ba01ac0b30162 0x9e413b828500ae 0x15e17a80a105da 0x47c07580290959) (w 0x10ac06080470876 0x3c07c80fd0dae 0xbe417a832d024a 0xb242d3402985da)))))) (q (q (q (q (q (w 0x189c04c8684808f 0x11c05d82c302a2 0x2c206827705d2 0x2cc1618034808f) (w 0xd41ec8046806b 0xbdc14280570052 0x16fc17680a104ee 0x22c00a80a5013a)) (q (w 0xc400a80090062 0x96a00ac0010116 0x8c0fa4029879a 0x39a018c2030316) (w 0x42401880e304ee 0x58c35d807b07de 0x14055815501aa 0xd140188108806b))) (q (q (w 0xf5413d82a5054e 0x3b41b68055018e 0x58c35d807b006a 0x2ac0aa800501aa) (w 0x424088800c8063 0x3603d86bb020e 0xbc09e802d003d 0xcb408a800d000e)) (q (w 0x58c35d8157013e 0x3601880ab01aa 0x324046808501e1 0xe0c00480390302) (w 0x146c25f82a30b32 0x2da00fc07b00ea 0xfd2016c2ed05ea 0xbe07780f1023e)))) (q (q (q (w 0x3642db836d0781 0x1fc0168045005e 0x224026802b006e 0xcc00f8007098e) (w 0x58c35d807b065a 0x544005803101aa 0x3604f80ab001a 0x1ec15480e101a1)) (q (w 0xa8c00382ed0d76 0x42c13d827d051e 0x3403d86bb0552 0x3740888120803f) (w 0xae35d807b003e 0x5c00482a101e9 0xe5409b857b06ee 0xaa408580250d76))) (q (q (w 0x1ec00f8277001a 0x1832004c02b0d76 0xe5434181af026e 0x1c06482a3057e) (w 0xaa408580250012 0x7c06e8277001a 0x1e01586bb00f6 0x9ea004c0d70b5d)) (q (w 0x3d200fc27d053a 0x183c02280d107aa 0x9600686bb00f6 0x2d400280170c21) (w 0x38c30782830046 0x14c2988345027a 0x9400686bb00f6 0x1430780d0800b))))) (q (q (q (q (w 0x15340618275000b 0x1aec03d8009003e 0xd12004c0df001a 0x3642a6832d0576) (w 0x37c004827901d2 0x2600686bb00f6 0x241c1827901e5 0xab40024017800e)) (q (w 0x24006827b0562 0x9d40794005802e 0x1e00380090706 0x1c002832d013d) (w 0x1e12781e8800b 0x2605883e30129 0xf32006c36f022d 0xdc42db401781ee))) (q (q (w 0xcc18a83dd069a 0x8e0808050803f 0x2012c15f0d86 0x9429d80970d0a) (w 0x1b0a012c16707ae 0xffc1a9805100ea 0xcbc05d83ed004a 0x9405e8050804b)) (q (w 0xa4034402b8176 0x14409b813905b2 0x17402f8025009e 0xae05d832f0056) (w 0x25c03480290465 0x5ec021805f00ba 0x59c1eb8051017a 0xcbc012802b038e)))) (q (q (q (w 0x4dc09c83ed0176 0xcc08f801e804b 0xc541ee81670d26 0x85a00cc0250032) (w 0x12405c843b084a 0x3c02884510002 0x1424039401f865a 0x51c21d8401004b)) (q (w 0x2e406480a50432 0x64183804f001e 0x400f832f00da 0x8d411d85b48053) (w 0x10ec0438401004a 0x85410b814701fe 0xfb4197806d0052 0x4183804f001e))) (q (q (w 0x6600c801f0c66 0x6409b80cb0045 0x10200fc0010033 0xb540fe40238036) (w 0x117c30a82870726 0x1ac0568333066a 0x44a012c3210662 0xf340284017802e)) (q (w 0x6e00d80508053 0x16fa015c0b100e9 0xb607280cd0122 0x402017c15500cd) (w 0xbe017805102aa 0xbc02880130d8d 0x4c08e80508027 0x8da009c02f021e))))))) (q (q (q (q (q (w 0xbe1f68187031e 0x152a008c0110565 0x2c2258431048e 0x4c01180328063) (w 0xd600080510016 0xfb401386bd0049 0x96000845b021a 0x118c1e18005090d)) (q (w 0xe0400b4037804a 0x2c1e1802700c6 0x118c028845108be 0x9419683ed0002) (w 0x6f4355400b806e 0xf4342813f0876 0x14400080130022 0x6c2768436804b))) (q (q (w 0x10c401482db001a 0xcb4036845b080a 0x2c1f6802508a2 0x360288001021e) (w 0x6e02886870001 0x4429b80290061 0x144000800b0026 0x112c006809d0036)) (q (w 0x8c218400d821e 0x116c197840500da 0x40058019006a 0x14405c848300a2) (w 0x4f2005c00d0002 0x3600c83ed005a 0xfe40d680810b35 0x2a008c16f07da)))) (q (q (q (w 0x19a005c04f001e 0x400580bb02a2 0x12f416084cc8033 0x1e06780068037) (w 0x112a00cc019021d 0x6428c810d004a 0x40200cc04f021e 0x1441e3801902a2)) (q (w 0x872012c00b0176 0x6400780e5060e 0x4641ee4027804a 0x1e4007801106b2) (w 0xcbc00f813d02de 0x2ec01384bb0032 0x4602880250016 0x641f6808d0189))) (q (q (w 0x29c010804a8053 0x7c09e816f0052 0x14400580bb0032 0x8402d85fe8043) (w 0x5bc03c80110a72 0x28c1978027027a 0x7c00580510176 0x392008c019004a)) (q (w 0xfb408280070b7e 0x1e401f40078032 0x2ec128816f065e 0x44003813d0016) (w 0x64012801f00a2 0x34c3388002800f 0x1634032808f002a 0x7401d83530126))))) (q (q (q (q (w 0x641f681390276 0x3ec00d83528023 0x5bc00c83ed0056 0x63c34c80d2802b) (w 0x540018059005e 0x441f6813d02de 0x4600c80488007 0xcba00dc007090d)) (q (w 0x14400580bb0006 0x1c00c801b003e 0xec127807c8007 0x6e00c83ed003a) (w 0x6c09e80150d85 0x2ec02880070006 0xf1a001c32f0016 0x1440018011003e))) (q (q (w 0x116c00580bb0032 0x340814003809e 0x2e41e685370046 0x6400180050026) (w 0xc01980510002 0x5fc34640058032 0xac05c801706a6 0xcc00080190016)) (q (w 0x1402880190006 0x161f78003809e 0x160a003c0030165 0x54421d40038006) (w 0x3632d843a8017 0x7ec1c9824500ed 0x1e00380508023 0x142001c00300a1)))) (q (q (w 0x43c00340098012 0x3405485488027 0x340048004801b 0x182002c013078e) (w 0x4c00280010016 0x98c0088480800b 0xf3c002845f037a 0x4001806b0792)) (w 0x3800f021a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h43 h55 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u56 := (R (R (R Z4120 u43 43) u107 107) u120 120)
  have u62 := (R (R (R Z4123 u43 43) u107 107) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u59 := (R (R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64) u191 191)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1322 82),Z3848,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z437 65),Z1791,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z777,(R u98 Z2160 98),Z777,Z777⟩,⟨(R Z1070 u81 81),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3931,(R Z190 u66 66)⟩,⟨Z541,Z1894,Z541,Z541⟩,⟨Z817,(R u62 (R u45 Z2332 45) 62),Z817,Z817⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2945,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z287,(R u62 Z1509 62),Z4053,Z287⟩,⟨Z618,Z1999,Z618,Z618⟩,⟨Z922,Z2470,Z922,Z922⟩,⟨(R u56 Z1202 56),(R (R Z3017 u114 114) u126 126),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R Z347 u79 79),(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R Z4121 u43 43) u107 107),(R Z347 u79 79)⟩,⟨Z706,Z2052,Z706,Z706⟩,⟨(R u82 Z999 82),(R (R Z2642 u119 119) u123 123),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1248,(R u127 Z3163 127),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1334 82),Z3900,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u34 Z1811 34),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u15 Z781 15),Z2242,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u82 Z1107 82),(R Z2747 u119 119),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1479,Z3938,(R u65 Z226 65)⟩,⟨Z565,(R u98 Z1937 98),Z565,Z565⟩,⟨Z821,Z2368,Z821,Z821⟩,⟨Z1161,Z2958,Z1161,Z1161⟩⟩,⟨⟨(R u15 Z308 15),Z1527,Z4067,(R u15 Z308 15)⟩,⟨(R u15 Z630 15),(R Z2008 u119 119),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z950,(R Z2485 u128 128),Z950,Z950⟩,⟨Z1214,(R u63 (R u59 Z3029 59) 63),Z1214,Z1214⟩⟩,⟨⟨Z387,(R (R Z1653 u92 92) u95 95),Z4138,Z387⟩,⟨Z718,(R Z2063 u120 120),Z718,Z718⟩,⟨(R u82 Z1012 82),(R u56 Z2652 56),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1267,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u59 Z1357 59),(R (R Z3907 u43 43) u107 107),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1836 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u15 Z785 15),Z2266,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u82 Z1114 82),Z2753,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1494 u95 95),(R (R Z3950 u43 43) u107 107),(R u65 Z233 65)⟩,⟨Z604,(R u98 Z1948 98),Z604,Z604⟩,⟨(R Z826 u79 79),Z2435,(R Z826 u79 79),(R Z826 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2964 u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z317 15),Z1534,(R (R Z4103 u43 43) u107 107),(R u15 Z317 15)⟩,⟨Z652,(R u56 Z2019 56),Z652,Z652⟩,⟨Z961,Z2525,Z961,Z961⟩,⟨(R Z1230 u120 120),(R u59 Z3075 59),(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩,⟨⟨Z399,(R (R (R Z1657 u92 92) u95 95) u128 128),Z4156,Z399⟩,⟨Z722,(R u34 Z2131 34),Z722,Z722⟩,⟨Z1052,Z2693,Z1052,Z1052⟩,⟨Z1277,Z3317,Z1277,Z1277⟩⟩⟩,⟨⟨⟨Z172,(R (R (R Z1392 u92 92) u95 95) u123 123),Z3918,Z172⟩,⟨(R Z509 u66 66),Z1852,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z796,(R Z2271 u107 107),Z796,Z796⟩,⟨Z1126,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z1126,Z1126⟩⟩,⟨⟨Z244,(R Z1499 u95 95),Z4019,Z244⟩,⟨(R Z614 u92 92),(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u82 Z907 82),Z2462,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u56 Z1189 56),Z2994,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z332,(R Z1551 u126 126),Z4111,Z332⟩,⟨(R (R Z670 u79 79) u109 109),Z2039,(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R Z966 u81 81),Z2624,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1234 u120 120),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z1234 u120 120),(R Z1234 u120 120)⟩⟩,⟨⟨Z403,(R u98 Z1739 98),Z403,Z403⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z2152 98),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1063,Z2700,Z1063,Z1063⟩,⟨(R Z1286 u81 81),Z3496,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z3866,(R u65 Z24 65)⟩,⟨(R u65 Z440 65),(R (R Z1794 u97 97) u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u15 Z778 15),(R u98 Z2161 98),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R Z1072 u81 81),Z2736,(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3934,(R Z191 u66 66)⟩,⟨Z546,(R (R Z1900 u97 97) u109 109),Z546,Z546⟩,⟨Z818,(R u45 Z2333 45),Z818,Z818⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2947,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z288,(R u62 Z1510 62),(R (R Z4054 u43 43) u107 107),Z288⟩,⟨(R u15 Z621 15),Z2002,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z934,Z2479,Z934,Z934⟩,⟨Z1210,(R u63 (R u59 Z3019 59) 63),Z1210,Z1210⟩⟩,⟨⟨(R Z352 u79 79),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z4122 u43 43) u107 107),(R Z352 u79 79)⟩,⟨Z715,Z2055,Z715,Z715⟩,⟨(R u82 Z1000 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1262,(R u127 Z3165 127),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u59 Z1350 59),Z3902,(R u65 Z116 65)⟩,⟨(R u65 Z447 65),(R u98 Z1826 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u15 Z782 15),Z2261,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u82 Z1108 82),(R Z2748 u119 119),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1480,Z3945,(R u65 Z227 65)⟩,⟨Z595,(R u98 Z1938 98),Z595,Z595⟩,⟨Z822,Z2370,Z822,Z822⟩,⟨(R Z1176 u95 95),(R Z2959 u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z309 15),Z1528,(R (R Z4068 u43 43) u107 107),(R u15 Z309 15)⟩,⟨(R u15 Z632 15),(R Z2009 u119 119),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z951,(R Z2486 u128 128),Z951,Z951⟩,⟨Z1216,(R u63 (R u59 Z3031 59) 63),Z1216,Z1216⟩⟩,⟨⟨Z389,(R (R (R Z1654 u92 92) u95 95) u128 128),Z4139,Z389⟩,⟨Z719,Z2064,Z719,Z719⟩,⟨Z1023,(R Z2671 u50 50),Z1023,Z1023⟩,⟨Z1268,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1381,Z3909,(R u65 Z128 65)⟩,⟨Z486,(R u98 Z1837 98),Z486,Z486⟩,⟨(R u15 Z786 15),Z2267,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u82 Z1115 82),(R u62 (R u56 Z2755 56) 62),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1495 u95 95),Z3952,(R u65 Z237 65)⟩,⟨Z606,(R u98 Z1949 98),Z606,Z606⟩,⟨(R Z827 u79 79),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2965,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z320 15),Z1538,Z4105,(R u15 Z320 15)⟩,⟨(R (R Z666 u79 79) u109 109),(R u56 Z2021 56),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z962,(R (R (R Z2537 u81 81) u97 97) u114 114),Z962,Z962⟩,⟨(R Z1231 u120 120),(R u59 Z3080 59),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z400,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4159,Z400⟩,⟨Z723,(R u98 Z2145 98),Z723,Z723⟩,⟨Z1053,(R (R Z2696 u114 114) u120 120),Z1053,Z1053⟩,⟨Z1280,Z3318,Z1280,Z1280⟩⟩⟩,⟨⟨⟨Z184,Z1400,Z3924,Z184⟩,⟨(R Z510 u66 66),(R u45 Z1866 45),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z814,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z814,Z814⟩,⟨Z1129,(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z1129,Z1129⟩⟩,⟨⟨Z275,Z1500,(R (R Z4023 u43 43) u107 107),Z275⟩,⟨(R Z615 u92 92),Z1985,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u82 Z910 82),Z2463,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1190,Z2995,Z1190,Z1190⟩⟩,⟨⟨Z336,(R Z1552 u126 126),(R (R Z4115 u43 43) u107 107),Z336⟩,⟨Z671,Z2041,Z671,Z671⟩,⟨(R Z967 u81 81),Z2630,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1235,(R (R Z3121 u92 92) u123 123),Z1235,Z1235⟩⟩,⟨⟨Z404,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z404,Z404⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z2154 98),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1064,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1064,Z1064⟩,⟨(R u18 Z1299 18),Z3639,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1331 82),Z3895,(R u65 Z25 65)⟩,⟨(R u65 Z441 65),(R (R Z1796 u97 97) u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u15 Z779 15),(R u98 Z2163 98),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R Z1074 u81 81),Z2744,(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3935,(R u65 Z221 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1932 98),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z819,(R u62 (R u45 Z2339 45) 62),Z819,Z819⟩,⟨Z1156,Z2948,Z1156,Z1156⟩⟩,⟨⟨(R Z298 u66 66),(R u62 Z1515 62),Z4056,(R Z298 u66 66)⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z2005 u119 119),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨Z935,(R Z2482 u128 128),Z935,Z935⟩,⟨Z1211,(R u63 (R u59 Z3023 59) 63),Z1211,Z1211⟩⟩,⟨⟨Z380,(R (R (R Z1631 u31 31) u64 64) u160 160),Z4135,Z380⟩,⟨Z716,(R Z2058 u120 120),Z716,Z716⟩,⟨(R u82 Z1008 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1264,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u59 Z1351 59),Z3903,(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R u98 Z1827 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u15 Z783 15),Z2262,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u82 Z1109 82),(R Z2750 u119 119),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1491,Z3946,(R u65 Z231 65)⟩,⟨Z598,(R u98 Z1943 98),Z598,Z598⟩,⟨Z823,(R u127 Z2416 127),Z823,Z823⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2960 u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z310,Z1529,Z4070,Z310⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z2010 u119 119),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z952,(R Z2487 u128 128),Z952,Z952⟩,⟨Z1222,(R u63 (R u59 Z3036 59) 63),Z1222,Z1222⟩⟩,⟨⟨Z392,(R (R (R Z1655 u92 92) u95 95) u128 128),Z4153,Z392⟩,⟨Z720,(R (R (R Z2112 u97 97) u107 107) u109 109),Z720,Z720⟩,⟨Z1038,Z2681,Z1038,Z1038⟩,⟨Z1273,(R u127 Z3255 127),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z3912,(R u65 Z129 65)⟩,⟨Z497,(R u98 Z1839 98),Z497,Z497⟩,⟨(R u15 Z787 15),Z2268,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R u82 Z1120 82),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1496 u95 95),Z3955,(R u65 Z238 65)⟩,⟨(R Z612 u92 92),(R u98 Z1950 98),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2459 u47 47) u64 64) u176 176),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R u62 Z2966 62),Z1182,Z1182⟩⟩,⟨⟨Z329,Z1540,Z4108,Z329⟩,⟨(R (R Z667 u79 79) u109 109),(R u56 Z2025 56),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z963,(R (R (R Z2538 u81 81) u97 97) u114 114),Z963,Z963⟩,⟨(R Z1232 u120 120),Z3111,(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩,⟨⟨Z401,(R u98 Z1735 98),Z4165,Z401⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),(R u98 Z2148 98),(R (R (R u15 Z745 15) u31 31) u143 143),(R (R (R u15 Z745 15) u31 31) u143 143)⟩,⟨Z1057,(R Z2697 u114 114),Z1057,Z1057⟩,⟨(R Z1282 u81 81),Z3328,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z185,Z1401,Z3925,Z185⟩,⟨Z512,Z1881,Z512,Z512⟩,⟨Z815,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z815,Z815⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z276,(R u62 Z1504 62),Z4025,Z276⟩,⟨(R Z616 u92 92),Z1986,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2466,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 Z1191 56),Z3007,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z342,Z1606,(R (R Z4118 u43 43) u107 107),Z342⟩,⟨Z702,Z2042,Z702,Z702⟩,⟨(R u18 Z985 18),Z2636,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1236,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1236,Z1236⟩⟩,⟨⟨Z405,Z1778,Z405,Z405⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z2157 98),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1065,Z1065⟩,⟨(R u18 Z1306 18),Z3756,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),Z3896,(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R u34 Z1810 34),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u15 Z780 15),Z2223,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u82 Z1103 82),Z2745,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1478,Z3937,(R u65 Z225 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1936 98),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨Z820,(R u62 Z2345 62),Z820,Z820⟩,⟨Z1158,Z2956,Z1158,Z1158⟩⟩,⟨⟨Z300,(R u62 Z1516 62),Z4059,Z300⟩,⟨(R u45 Z628 45),(R Z2007 u119 119),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z948,(R Z2484 u128 128),Z948,Z948⟩,⟨Z1213,(R u63 (R u59 Z3025 59) 63),Z1213,Z1213⟩⟩,⟨⟨Z386,Z1646,Z4136,Z386⟩,⟨Z717,(R Z2060 u120 120),Z717,Z717⟩,⟨(R u82 Z1009 82),Z2647,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1265,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u59 Z1356 59),Z3906,(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u15 Z784 15),Z2265,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u82 Z1113 82),(R Z2752 u119 119),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1492,Z3949,(R u65 Z232 65)⟩,⟨Z600,(R u98 Z1944 98),Z600,Z600⟩,⟨(R Z825 u79 79),(R (R (R Z2430 u79 79) u107 107) u109 109),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2961 u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),Z1532,Z4073,(R u15 Z314 15)⟩,⟨Z650,Z2011,Z650,Z650⟩,⟨Z960,Z2488,Z960,Z960⟩,⟨Z1225,Z3071,Z1225,Z1225⟩⟩,⟨⟨Z398,(R (R Z1656 u95 95) u128 128),Z4155,Z398⟩,⟨Z721,(R (R (R Z2116 u97 97) u107 107) u109 109),Z721,Z721⟩,⟨Z1051,Z2682,Z1051,Z1051⟩,⟨Z1274,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z3913,(R u65 Z130 65)⟩,⟨Z498,(R u98 Z1841 98),Z498,Z498⟩,⟨Z793,Z2269,Z793,Z793⟩,⟨(R u82 Z1121 82),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1497 u95 95),Z3959,(R u65 Z239 65)⟩,⟨Z613,Z1958,Z613,Z613⟩,⟨(R u82 Z906 82),(R (R (R Z2460 u47 47) u64 64) u176 176),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u56 Z1186 56),(R Z2989 u50 50),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z330,(R Z1548 u126 126),Z4109,Z330⟩,⟨(R (R Z668 u79 79) u109 109),(R u56 Z2031 56),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R Z964 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1233 u120 120),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩,⟨⟨Z402,(R u98 Z1736 98),Z402,Z402⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u98 Z2151 98),(R (R (R u15 Z746 15) u47 47) u143 143),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨Z1058,(R (R Z2699 u114 114) u120 120),Z1058,Z1058⟩,⟨(R Z1285 u81 81),Z3488,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨Z186,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z3929 u43 43) u107 107),Z186⟩,⟨(R u15 Z518 15),Z1882,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z816,Z2329,Z816,Z816⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2912,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z281,(R u62 Z1507 62),(R (R Z4039 u43 43) u107 107),Z281⟩,⟨(R Z617 u92 92),Z1997,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z917,Z2468,Z917,Z917⟩,⟨(R u56 Z1192 56),(R (R Z3016 u114 114) u126 126),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z345,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z4119 u43 43) u107 107),Z345⟩,⟨Z704,Z2046,Z704,Z704⟩,⟨(R u82 Z997 82),(R (R Z2641 u119 119) u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1247,(R u127 Z3161 127),Z1247,Z1247⟩⟩,⟨⟨(R u65 Z434 65),Z1779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z2158 98),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1069,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1069,Z1069⟩,⟨(R u82 Z1319 82),Z3800,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
