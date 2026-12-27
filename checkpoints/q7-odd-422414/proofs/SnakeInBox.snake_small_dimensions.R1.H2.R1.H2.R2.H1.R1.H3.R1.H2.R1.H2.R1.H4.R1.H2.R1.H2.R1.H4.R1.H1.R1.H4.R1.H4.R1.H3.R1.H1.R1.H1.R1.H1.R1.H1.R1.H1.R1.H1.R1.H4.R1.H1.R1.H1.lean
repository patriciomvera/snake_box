import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2418180 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089971177462849682) (lf 8121131123) (lf 141838208024582)) (node (lf 6493974569610265067656) (lf 12953452704) (lf 83572547584016) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 15101206733) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 123709890961569) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 12282282134) (lf 2056315) (lf 84122371432583)) (node (lf 86321931657363) (lf 13490512009) (lf 123155503644696) (lf 86321931657363)) (node (lf 6509830161) (lf 14832804051) (lf 6509830161) (lf 6509830161)) (node (lf 8707709976289488486540) (lf 60479716769830) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 13624270987) (lf 549472143847800858) (lf 1056891) (lf 13624270987)) (node (lf 83573018345606) (lf 14832738507) (lf 1490998) (lf 83573018345606)) (node (lf 1417385) (lf 8120901657) (lf 1417385) (lf 1417385)) (node (lf 35737416622121) (lf 1062978719843958954) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 5301985295) (lf 103916399665309) (lf 3326211) (lf 5301985295)) (node (lf 3959644179) (lf 936862535504150670) (lf 128656685744206) (lf 3959644179)) (node (lf 15637749927) (lf 123709890928797) (lf 15637749927) (lf 15637749927)) (node (lf 11879653521) (lf 15906513073) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 9799024774) (lf 16443154611) (lf 134706416484532) (lf 9799024774)) (node (lf 7674638256168252850312) (lf 1745101) (lf 105562780467216) (lf 7674638256168252850312)) (node (lf 2147696662) (lf 123709085524113) (lf 2147696662) (lf 2147696662)) (node (lf 1053944578930204810) (lf 1013431976714698912) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 110512261177481) (lf 35737953558569) (lf 8255332459) (lf 110512261177481)) (node (lf 117108525703317) (lf 15638143177) (lf 105563585773596) (lf 117108525703317)) (node (lf 106113677893785) (lf 16443449557) (lf 106113677893785) (lf 106113677893785)) (node (lf 495422350444281870) (lf 15638012073) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 7453250302387237781643) (lf 102816351084699) (lf 2056415) (lf 7453250302387237781643)) (node (lf 119307817394327) (lf 15906513101) (lf 113262180548666) (lf 119307817394327)) (node (lf 1368103) (lf 136903762026649) (lf 1368103) (lf 1368103)) (node (lf 11879702701) (lf 1639370194860736556) (lf 11879702701) (lf 11879702701))) (node (node (lf 113809185431687) (lf 864795044787683484) (lf 3227941) (lf 113809185431687)) (node (lf 102814874558603) (lf 1712209) (lf 1917034) (lf 102814874558603)) (node (lf 1044931881915957384) (lf 123160135041180) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 63225610002451) (lf 15839396016) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 11208302727) (lf 1499191) (lf 576527280542384184) (lf 11208302727)) (node (lf 10403094675) (lf 647239) (lf 128652524994576) (lf 10403094675)) (node (lf 2214830105) (lf 7718199315) (lf 2214830105) (lf 2214830105)) (node (lf 12684992683) (lf 7718396003) (lf 12684992683) (lf 12684992683))) (node (node (lf 900812294652559497) (lf 66524279136281) (lf 16846315707) (lf 900812294652559497)) (node (lf 3691192343) (lf 129206375243915) (lf 133051376877596) (lf 3691192343)) (node (lf 106113677861009) (lf 5906251846) (lf 106113677861009) (lf 106113677861009)) (node (lf 97318524510351) (lf 130307900334251) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 112711552966797) (lf 1126003273486385306) (lf 1056833) (lf 112711552966797)) (node (lf 972865490711134356) (lf 8707854109071898132620) (lf 133053390143546) (lf 972865490711134356)) (node (lf 96218610196615) (lf 136903761928345) (lf 96218610196615) (lf 96218610196615)) (node (lf 106114751783057) (lf 130307833036972) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 783705509597364358) (lf 1581121) (lf 3293509) (lf 783705509597364358)) (node (lf 102264984453258) (lf 14027448525) (lf 133055940280416) (lf 102264984453258)) (node (lf 58827026554891) (lf 1843297) (lf 58827026554891) (lf 58827026554891)) (node (lf 102816485367955) (lf 134706483716275) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 11208417415) (lf 100617327796375) (lf 16712106216) (lf 11208417415)) (node (lf 12013756563) (lf 13423403142) (lf 102264782405656) (lf 12013756563)) (node (lf 2214797329) (lf 14228807826) (lf 2214797329) (lf 2214797329)) (node (lf 11879686285) (lf 7449665575) (lf 11879686285) (lf 11879686285))) (node (node (lf 11476770955) (lf 1531963) (lf 7852499005) (lf 11476770955)) (node (lf 188423) (lf 128656686538890) (lf 136351119769646) (lf 188423)) (node (lf 1008894837687255184) (lf 6510288981) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 96768768655502) (lf 129207851638955) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1140973575) (lf 4362575901) (lf 3162371) (lf 1140973575)) (node (lf 1269787) (lf 114912858300559) (lf 123158187999296) (lf 1269787)) (node (lf 95668787273862) (lf 1810525) (lf 95668787273862) (lf 95668787273862)) (node (lf 12953460909) (lf 909359) (lf 12953460909) (lf 12953460909))) (node (node (lf 114909770817679) (lf 106115557105825) (lf 3309923) (lf 114909770817679)) (node (lf 103914654638221) (lf 114912858284177) (lf 103914654638221) (lf 103914654638221)) (node (lf 102815948431499) (lf 123710025212121) (lf 102815948431499) (lf 102815948431499)) (node (lf 133603213631667) (lf 1126034063570387122) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 1138823) (lf 1089973376486105234) (lf 136905641320661) (lf 1138823)) (node (lf 7674566190327676371080) (lf 178126521466952) (lf 85771570872336) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 123709085556881) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 123709622460577) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 92919001325703) (lf 100617260679318) (lf 1007731) (lf 92919001325703)) (node (lf 117108257235091) (lf 14564335817) (lf 128653061865496) (lf 117108257235091)) (node (lf 6510092321) (lf 16443416787) (lf 6510092321) (lf 6510092321)) (node (lf 1433647) (lf 1908841) (lf 1433647) (lf 1433647))) (node (node (lf 11476885643) (lf 103916399648939) (lf 1056879) (lf 11476885643)) (node (lf 100065759912082) (lf 15906480331) (lf 123157516910646) (lf 100065759912082)) (node (lf 1482921) (lf 66526963769369) (lf 1482921) (lf 1482921)) (node (lf 35737416622097) (lf 1126029664986939562) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 96216999387275) (lf 103916399599773) (lf 3244315) (lf 96216999387275)) (node (lf 3959644171) (lf 999913480378728590) (lf 133054732320846) (lf 3959644171)) (node (lf 11879653513) (lf 123709890863261) (lf 11879653513) (lf 11879653513)) (node (lf 12953460881) (lf 15638077617) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 1105927) (lf 12685058197) (lf 136355885252788) (lf 1105927)) (node (lf 7674638256168252833928) (lf 14228750536) (lf 113259361976336) (lf 7674638256168252833928)) (node (lf 2147696654) (lf 15101206673) (lf 2147696654) (lf 2147696654)) (node (lf 1417261) (lf 1013431976446263456) (lf 1417261) (lf 1417261))) (node (node (lf 900803498022609030) (lf 35737953558553) (lf 8255332411) (lf 900803498022609030)) (node (lf 954862087250813074) (lf 14564270217) (lf 113260167282716) (lf 954862087250813074)) (node (lf 123705863938201) (lf 14564368533) (lf 123705863938201) (lf 123705863938201)) (node (lf 495422350444249102) (lf 136904835670185) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 86321394720907) (lf 846779546229620890) (lf 2048222) (lf 86321394720907)) (node (lf 119307817394325) (lf 14027432077) (lf 1523770) (lf 119307817394325)) (node (lf 3691372583) (lf 136904298930377) (lf 3691372583) (lf 3691372583)) (node (lf 106114751783081) (lf 15906726093) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113811198713999) (lf 864795044787617948) (lf 3309861) (lf 113811198713999)) (node (lf 85772310036618) (lf 53331750395921) (lf 1982578) (lf 85772310036618)) (node (lf 1400875) (lf 121510263619740) (lf 1400875) (lf 1400875)) (node (lf 102816619602099) (lf 15570960560) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 10134610055) (lf 30790016974870) (lf 576527280542253112) (lf 10134610055)) (node (lf 10403111059) (lf 581639) (lf 136349106503696) (lf 10403111059)) (node (lf 2214830097) (lf 1522279351851835410) (lf 2214830097) (lf 2214830097)) (node (lf 11611234445) (lf 194621209395299) (lf 11611234445) (lf 11611234445))) (node (node (lf 1138699) (lf 66524816023605) (lf 16846250171) (lf 1138699)) (node (lf 204823) (lf 129206509461643) (lf 136349911810076) (lf 204823)) (node (lf 123705863905425) (lf 5906251798) (lf 123705863905425) (lf 123705863905425)) (node (lf 96218744414351) (lf 138004616011979) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 918828891648401546) (lf 1126002723126591642) (lf 8658034785) (lf 918828891648401546)) (node (lf 972861642219094152) (lf 1695823) (lf 136351925076026) (lf 972861642219094152)) (node (lf 100616656707719) (lf 1117015867454554312) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953460911) (lf 909419) (lf 12953460911) (lf 12953460911))) (node (node (lf 927820697673220230) (lf 576496490458316832) (lf 3342661) (lf 927820697673220230)) (node (lf 1286173) (lf 114912858316945) (lf 136354475212896) (lf 1286173)) (node (lf 102816082665643) (lf 576514084792107040) (lf 102816082665643) (lf 102816082665643)) (node (lf 133603213615283) (lf 133605898215603) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 13355901063) (lf 100617260679318) (lf 16712106200) (lf 13355901063)) (node (lf 14161240211) (lf 14027399367) (lf 105563317338136) (lf 14161240211)) (node (lf 4362346521) (lf 16242073746) (lf 4362346521) (lf 4362346521)) (node (lf 15906250925) (lf 60480119652422) (lf 15906250925) (lf 15906250925))) (node (node (lf 13624254603) (lf 33539064487963) (lf 576527830298230844) (lf 13624254603)) (node (lf 450583) (lf 1679437) (lf 102266795671606) (lf 450583)) (node (lf 1008911880453062800) (lf 6510288969) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96218677297294) (lf 138004481532075) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 3154255887) (lf 106115557187765) (lf 3187075) (lf 3154255887)) (node (lf 1946378259) (lf 122609573945543) (lf 128655746220096) (lf 1946378259)) (node (lf 100066833784966) (lf 6510321749) (lf 100066833784966) (lf 100066833784966)) (node (lf 11879686289) (lf 7449731119) (lf 11879686289) (lf 11879686289))) (node (node (lf 114910844559501) (lf 12953551024) (lf 3244397) (lf 114910844559501)) (node (lf 121508719763613) (lf 15101206735) (lf 121508719763613) (lf 121508719763613)) (node (lf 129205167038635) (lf 123710025179297) (lf 129205167038635) (lf 129205167038635)) (node (lf 133602945163411) (lf 1099011914909499570) (lf 133602945163411) (lf 133602945163411))))) (node (node (node (node (lf 1204359) (lf 12685058227) (lf 136905641320629) (lf 1204359)) (node (lf 7674638247921714299016) (lf 1679561) (lf 100065222246416) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 14027432081) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 1013431976714764496) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 92919001391241) (lf 35737953558581) (lf 1007723) (lf 92919001391241)) (node (lf 99516339626131) (lf 15638077641) (lf 136349643374616) (lf 99516339626131)) (node (lf 53330676293661) (lf 14295916693) (lf 53330676293661) (lf 53330676293661)) (node (lf 61026184060943) (lf 16712016073) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 13624369291) (lf 138001394393267) (lf 1007727) (lf 13624369291)) (node (lf 100065759912070) (lf 13758980237) (lf 128655075131446) (lf 100065759912070)) (node (lf 1482925) (lf 136904298930389) (lf 1482925) (lf 1482925)) (node (lf 106114751783085) (lf 1126029114627145898) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113809185431691) (lf 106115557138589) (lf 3326235) (lf 113809185431691)) (node (lf 10404224881745549475850) (lf 999913480378695822) (lf 136353267253326) (lf 10404224881745549475850)) (node (lf 15637815465) (lf 123160135106764) (lf 15637815465) (lf 15637815465)) (node (lf 1466419) (lf 15839592656) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 16443220149) (lf 2039929) (lf 4764852231)) (node (lf 5570256915) (lf 1630279) (lf 1179664) (lf 5570256915)) (node (lf 2147663886) (lf 8265082710607389065360) (lf 2147663886) (lf 2147663886)) (node (lf 7315267629) (lf 1013430876934635680) (lf 7315267629) (lf 7315267629))) (node (node (lf 900812294115631238) (lf 66524816023607) (lf 8255266875) (lf 900812294115631238)) (node (lf 954862087519248530) (lf 15638012041) (lf 1277980) (lf 954862087519248530)) (node (lf 106113677893777) (lf 16443482325) (lf 106113677893777) (lf 106113677893777)) (node (lf 495421800352890894) (lf 136355079848104) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 95118293082253) (lf 1126003273486450858) (lf 1056889) (lf 95118293082253)) (node (lf 720660063086346376) (lf 15906611405) (lf 123157785346106) (lf 720660063086346376)) (node (lf 3691307015) (lf 123709622395033) (lf 3691307015) (lf 3691307015)) (node (lf 97318524493969) (lf 15906726061) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113811198697611) (lf 851282596235411612) (lf 3350935) (lf 113811198697611)) (node (lf 102265051635858) (lf 53331750363153) (lf 2031736) (lf 102265051635858)) (node (lf 58827026571307) (lf 15101321423) (lf 58827026571307) (lf 58827026571307)) (node (lf 100617462112403) (lf 1990771) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 11208351879) (lf 30790016876566) (lf 136905641238745) (lf 11208351879)) (node (lf 12013723795) (lf 113812943986823) (lf 85772107743256) (lf 12013723795)) (node (lf 4362346525) (lf 133604958691475) (lf 4362346525) (lf 4362346525)) (node (lf 15906218155) (lf 1917155) (lf 15906218155) (lf 15906218155))) (node (node (lf 1812062219) (lf 66524816023593) (lf 138004951548090) (lf 1812062219)) (node (lf 3691192343) (lf 113263389532298) (lf 100067235512366) (lf 3691192343)) (node (lf 123708011454617) (lf 5906153494) (lf 123708011454617) (lf 123708011454617)) (node (lf 96768768688294) (lf 138004616011947) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 918828892453707914) (lf 1548349) (lf 8658034753) (lf 918828892453707914)) (node (lf 972865490711134344) (lf 61028197523471) (lf 113262583201856) (lf 972865490711134344)) (node (lf 100617059360903) (lf 1008925627771322520) (lf 100617059360903) (lf 100617059360903)) (node (lf 11879702673) (lf 7449960495) (lf 11879702673) (lf 11879702673))) (node (node (lf 927837190414786698) (lf 576496490458251296) (lf 3342675) (lf 927837190414786698)) (node (lf 103914654638235) (lf 123709085573321) (lf 133056611369066) (lf 103914654638235)) (node (lf 96218878664843) (lf 576514084792041504) (lf 96218878664843) (lf 96218878664843)) (node (lf 133602810945683) (lf 1126034063570518226) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 13356032135) (lf 12282380454) (lf 136905574121688) (lf 13356032135)) (node (lf 14161436819) (lf 14564270279) (lf 113259898847256) (lf 14161436819)) (node (lf 6509830169) (lf 1744981) (lf 6509830169) (lf 6509830169)) (node (lf 12684992653) (lf 60480119652390) (lf 12684992653) (lf 12684992653))) (node (node (lf 10403045515) (lf 549472143847866410) (lf 576527830298099772) (lf 10403045515)) (node (lf 100615582834835) (lf 7315628109) (lf 105565330604086) (lf 100615582834835)) (node (lf 1008911880453030032) (lf 8120967257) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1450033) (lf 1126029664987136202) (lf 1450033) (lf 1450033))) (node (node (lf 5301739535) (lf 106115557187757) (lf 3227907) (lf 5301739535)) (node (lf 1946378251) (lf 122609439694991) (lf 1687630) (lf 1946378251)) (node (lf 11879653543) (lf 6510321741) (lf 11879653543) (lf 11879653543)) (node (lf 106114751733905) (lf 15906709713) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 114910844559497) (lf 12953551008) (lf 3252619) (lf 114910844559497)) (node (lf 121508719730837) (lf 123709085573265) (lf 121508719730837) (lf 121508719730837)) (node (lf 102816082649227) (lf 123710025113761) (lf 102816082649227) (lf 102816082649227)) (node (lf 133603213598867) (lf 1126033512673722546) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 1204363) (lf 12148170901) (lf 136905641074869) (lf 1204363)) (node (lf 7674638256168252850316) (lf 1745097) (lf 102264245534736) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 15101206729) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 1013431976714764448) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 110511187435657) (lf 31339772813337) (lf 1007675) (lf 110511187435657)) (node (lf 99516339658901) (lf 14027399305) (lf 102265050841116) (lf 99516339658901)) (node (lf 88521223381137) (lf 14832836821) (lf 88521223381137) (lf 88521223381137)) (node (lf 495422350444281894) (lf 16712016041) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 13624500363) (lf 138001394393259) (lf 8590934126) (lf 13624500363)) (node (lf 100065692762246) (lf 14832771277) (lf 136351656640566) (lf 100065692762246)) (node (lf 12081004712) (lf 123709622493337) (lf 12081004712) (lf 12081004712)) (node (lf 97318524526737) (lf 1941613) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 106115557073053) (lf 3178789) (lf 96216999387271)) (node (lf 102814874558611) (lf 999912930287337614) (lf 1835104) (lf 102814874558611)) (node (lf 15637749897) (lf 123160135106716) (lf 15637749897) (lf 15637749897)) (node (lf 63225878470707) (lf 15839592624) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 10134560903) (lf 1098981675319574676) (lf 576527280542384216) (lf 10134560903)) (node (lf 10134659219) (lf 598087) (lf 123154966773776) (lf 10134659219)) (node (lf 1318945) (lf 1728595) (lf 1318945) (lf 1318945)) (node (lf 11879686315) (lf 1859683) (lf 11879686315) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 31339772715033) (lf 16846315755) (lf 900812294652502150)) (node (lf 1237015) (lf 129206509478091) (lf 123155772080156) (lf 1237015)) (node (lf 123708011454621) (lf 14832803989) (lf 123708011454621) (lf 123708011454621)) (node (lf 97318524510375) (lf 1925227) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 112710479126669) (lf 1126003273486450842) (lf 1056865) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 128655343566906) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 136904298930329) (lf 100617059377319) (lf 100617059377319)) (node (lf 11879702697) (lf 15906480301) (lf 11879702697) (lf 11879702697))) (node (node (lf 113811198697607) (lf 864795044384964764) (lf 3178821) (lf 113811198697607)) (node (lf 102265051635850) (lf 123709085573325) (lf 128657893703776) (lf 102265051635850)) (node (lf 58827831894059) (lf 15034212558) (lf 58827831894059) (lf 58827831894059)) (node (lf 133602945179827) (lf 138005152948403) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 13355835527) (lf 30239925518358) (lf 136905574121688) (lf 13355835527)) (node (lf 14161207443) (lf 13826064583) (lf 100065759117336) (lf 14161207443)) (node (lf 6509830173) (lf 16242082003) (lf 6509830173) (lf 6509830173)) (node (lf 12685025453) (lf 1982691) (lf 12685025453) (lf 12685025453))) (node (node (lf 10403029131) (lf 66524816023577) (lf 8255152189) (lf 10403029131)) (node (lf 188435) (lf 128656552321162) (lf 1425454) (lf 188435)) (node (lf 123708011454609) (lf 1777753) (lf 123708011454609) (lf 123708011454609)) (node (lf 96768768688270) (lf 130307900137643) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1171471) (lf 4362575931) (lf 8657838145) (lf 1171471)) (node (lf 972865490711117960) (lf 495439944778039310) (lf 1572928) (lf 972865490711117960)) (node (lf 100067236446375) (lf 1117012018828214424) (lf 100067236446375) (lf 100067236446375)) (node (lf 106114751766673) (lf 909391) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 927837190414786694) (lf 576496490189815840) (lf 3318163) (lf 927837190414786694)) (node (lf 121506840682651) (lf 14027448521) (lf 136355146301546) (lf 121506840682651)) (node (lf 129204361732267) (lf 576514084523606048) (lf 129204361732267) (lf 129204361732267)) (node (lf 102816619585683) (lf 1126034063570518194) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 7305658333200028598407) (lf 12282380438) (lf 16712007896) (lf 7305658333200028598407)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 1245208) (lf 7748434236364146507923)) (node (lf 4362346513) (lf 14564368595) (lf 4362346513) (lf 4362346513)) (node (lf 15906349229) (lf 60480119423014) (lf 15906349229) (lf 15906349229))) (node (node (lf 11476787339) (lf 549472143847866394) (lf 576527829761228860) (lf 11476787339)) (node (lf 100615582834823) (lf 14027432139) (lf 113261912113206) (lf 100615582834823)) (node (lf 160532187676712) (lf 6510288921) (lf 160532187676712) (lf 160532187676712)) (node (lf 35737416622125) (lf 1126029664987136170) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 106115557187741) (lf 3293443) (lf 43433863553039)) (node (lf 3959660571) (lf 999913480378728646) (lf 123159127523406) (lf 3959660571)) (node (lf 11342766217) (lf 6510321693) (lf 11342766217) (lf 11342766217)) (node (lf 12953460905) (lf 15906709681) (lf 12953460905) (lf 12953460905))) (node (node (lf 114910844690577) (lf 106115489988768) (lf 3187075) (lf 114910844690577)) (node (lf 8117288054694580748428) (lf 14027448465) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 123709890961617) (lf 129205167055019) (lf 129205167055019)) (node (lf 837769598330101906) (lf 2007157) (lf 837769598330101906) (lf 837769598330101906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6a227cc2a30515 0xafc27c44fb80b6 0xbe414544fd85ca 0x5fc0dd42f385e6) (w 0x13fe0a581a685f3 0x2fc280c1550441 0x10b621684ca8a07 0x123a27ec4fd05cd)) (q (w 0x22282c123023e 0xa7c1d6450783fa 0x6dc02083c28a13 0x142e0bb81c9079a) (w 0xe2a286c1d30501 0x77c140450f85f6 0x144e183838a8a23 0x145607380e90011))) (q (q (w 0x65c13645178996 0x3b228cc27d0502 0xa2a076c0ef000e 0x71413f40ef85de) (w 0x130c19e84c68a37 0x147e0b081468a3b 0xa0a290c4230879 0x63c126446f88de)) (q (w 0x147a291c25d04f6 0x149620d841f080a 0x149e12780430499 0xf0a294c17f0369) (w 0x9ea295c43302fe 0xdb4225452d83a6 0x113c22684f28a5f 0x8340b281468a63)))) (q (q (q (w 0xd3c0cb841b083e 0x14ce09a827d0502 0x82c19780fd0159 0xb7c0208070815b) (w 0xb04145407185ca 0x87207ec38905be 0x10b4274432f840a 0x3f617780fc885b)) (q (w 0xb9229ac08f0159 0x111a29bc06d0532 0xe4427745398846 0x1b40be81b68a77) (w 0xf9c15283ac8a7b 0xfbc10142a587d2 0x72c0dc43ef8412 0x7dc10f453f829e))) (q (q (w 0xaa41f54541817a 0x67c1e145438546 0x2d410a45458322 0x152620084128a8f) (w 0x104a2a5c25904e5 0x79c11f454d8682 0x153e0a584c0847f 0x9321a1c3430825)) (q (w 0x11fc22c441383ca 0x5c409f800108ce 0xaac016416d82da 0x116c22c800082e3) (w 0xa6e14d829888b3 0xb921a1c2310685 0x79c11e445b8036 0x119e1188214847b))))) (q (q (q (q (w 0xa6e173829b05c5 0x129223fc18f0311 0x9ea2a8c22b045a 0x5040a181df04da) (w 0x134c0b784b88aa7 0x155617b828a8973 0x155e02180450789 0x156601f80410789)) (q (w 0x6da13bc22d04ed 0x52c0d5455b82fe 0x6440cb81b68abb 0x15860ae81b68abf) (w 0x5a22b1c2fb0709 0xa2a150c2a1053e 0x5941d64565864e 0xa2a2b3c3e507d2))) (q (q (w 0x52c1ce45698696 0x15b60b2841e8ad7 0xb7a077c2f501dd 0xc1c14542f585f6) (w 0x15be0fc8222860f 0x9f22b8c1f904a5 0x10f22b9c281032e 0xa8c1c3457587fe)) (q (w 0x52c10b45778712 0xa8615082988af3 0xda2014c0290515 0xb9a1b3c3670512) (w 0x7e410f4369808a 0x15f619683f48af7 0x12122bfc44104e5 0x42225ac4b500b6)))) (q (q (q (w 0x2cc084458181b2 0x10c40fc83fc8b07 0x161e0f6821e8b0b 0x152a2c4c0df0b05) (w 0x1154139454b88a2 0x162e16683d088ab 0x9f217ac36d05e9 0xd1c145458d8252)) (q (w 0xd142b4458f869a 0xc1e18083068ad3 0xfac1f2819b0b15 0x824106824c8b17) (w 0x164e02e810a8b23 0x112a2cac0df0211 0x15840dd45978862 0xb9400a80708ac3))) (q (q (w 0x16661ed844680e3 0xa022cdc1f907ed 0x2d419a459d83c6 0x168605d81088b3f) (w 0x168e21781830ae1 0x5622d2c1dd0501 0xd7c1b945a782ba 0x16ae049821e8b53)) (q (w 0x8822d6c3d7088d 0x97c2c645af82a6 0x11ce23982828b63 0x112a2d9c427088d) (w 0xac0b445b5885e 0xb8c00b82de8057 0x5a600d82e6802f 0xa622dbc13504f9)))))) (q (q (q (q (q (w 0xb8200bc2df002e 0x640ac45b98532 0xa2a2ddc21d043e 0x25c10f45bd8796) (w 0x170615780168b7f 0xfe22e1c28b01de 0xa0a2e2c40503de 0xcdc20d428388e2)) (q (w 0x171e202847186e6 0xe6a2e4c33706e5 0x15a420d45cb8522 0xe24193838a8b9b) (w 0x158e1b685628b9f 0x8722e8c23708a9 0x159a2e9c21f0032 0x114c1a145d58836))) (q (q (w 0x16be05f85ae8687 0x3f22ebc45706e5 0xcfc2cf40fd850a 0x117e22f80008bb3) (w 0x2230c4610001 0x11a409f400188ba 0x4fe235813e88bb 0x1172000c47d0001)) (q (w 0x11dc22f445d88fa 0xa0e23b828288bf 0x1182232c46d08c9 0x584284446188da) (w 0x11ae001853688d3 0xc62236c1110b11 0xf4c2234477813a 0x5041d683ea88fb)))) (q (q (q (w 0x106a284c3d10336 0x95c13a4537868a 0x1776136827c8bb7 0xff22bec3210af9) (w 0x84a2efc3f70646 0x10415b45e18176 0xf422f1c2e505be 0x66e1f283eb0336)) (q (w 0x43405c80b708c1 0x2e604b8318816f 0x432230c11b0b05 0x95422a45e58176) (w 0x17a60ae821c8bcf 0x17ae1a080b30665 0x111a2f6c0150011 0x95c22a45ef8852))) (q (q (w 0x76412e827e8be3 0x17d61f182808be7 0x106a2fbc0b30219 0x2bc08445f987fe) (w 0x40c04880aa8bf7 0x11ec1e440ab820e 0xf260f1827e8207 0x112a23dc265028d)) (q (w 0x26410f45fd8842 0x180618383888bff 0x35a301c4330895 0x14d613e80d50a6a) (w 0x181612e817b04a1 0x872303c0af0219 0xf2c1de460983f2 0x18361d2828a8c17))))) (q (q (q (q (w 0xd461a883490515 0x13e2307c2090811 0x107a163c327058e 0xf2c1f244f9874a) (w 0x90606f82408c23 0x1022309c4070835 0x9406a4615841a 0x185e19b85d681ab)) (q (w 0x106a308c3070c21 0x7e41274619880a 0x10140f983f88c37 0x20602680808c3b) (w 0x11de1fa847707ed 0x16ea30fc25d04f5 0xa7400b462183f2 0x184c0a3401785be))) (q (q (w 0x189603282e68c47 0x562032c0650011 0x10a423e4627874e 0x18a604a824e88fb) (w 0x824315c20d049d 0x182e157860a8c5b 0x1592317c4010a41 0xb0c1f242c18582)) (q (w 0x155617885548acb 0x14222e0c2850b81 0x67c13f45098586 0x66a318c1d907d2) (w 0x14242b3419b8aca 0x159614683348a13 0x18ce14582cd07c9 0x106c13e832d0c29)))) (q (q (q (w 0x18de19484088c6b 0x83420c46398832 0xb1616280528c77 0xf0a2fcc5f90879) (w 0xd7c2eb463d8302 0x190611b84c68c7f 0xdda321c17f04a5 0xd841454645867e)) (q (w 0x70409f464786c6 0x81412941bf837e 0xc7c1fa41c184a2 0x74414046498652) (w 0x1260c080488c97 0x942326c1d5036d 0xf840db464f82fe 0x14ae0bf852b0ca3))) (q (q (w 0xb9a329c1c9036d 0xc7c18c465580da 0x15840ad81ba8caf 0x6e423f81ba8cb3) (w 0x196e0c481b488ff 0x19761a286110ad1 0x112a32fc1d50371 0x2e21dac3e9076a)) (q (w 0xb0c15a40b9863e 0x9f2330c3c5077e 0x39c080466384ca 0x199e22b84468ccb) (w 0x1992334c26708f5 0x5840ad40a5814a 0x7cc20283f68ccb 0x94404c824c8cd7))))))) (q (q (q (q (q (q (w 0x4040ce80528cdb 0x5240d5419d81fe 0x5040e482a48cdf 0xc3615f830c8ce3) (w 0x22339c20504dd 0x8240ff4675812a 0xd0a33bc3fd07ea 0x6541f343438802)) (q (w 0x50c101821e8cf3 0x187a33dc22102b2 0x54110467d83b2 0xd84077467f8cf6) (w 0x119e05a84668d03 0x16f2341c1c304e9 0xa7c14c45bd8a86 0x1a161d283e4853f))) (q (q (w 0x1a1e1df82c30789 0x1a26030805b0915 0xcca345c0610219 0x484244468d8176) (w 0x37c255468f89b2 0xf341df46918992 0x6d401e85ec8d27 0x10c410045ed836e)) (q (w 0x17b2100c2510496 0x88a34ac2510cda 0xf42111c155017e 0x1a5e1f383eb0592) (w 0x1a661298191049d 0x11fa190c3210631 0x94234dc1bb02ee 0xfaa34ec1730abe)))) (q (q (q (w 0x10cc330469f860e 0x1a8e1af84ac8d43 0x61a352c40109d5 0x96c13e41878866) (w 0x1a860bf86a08d4f 0xdaa354c17f0789 0x139a1b5c285050e 0xdac2bb46a38d46)) (q (w 0xc0c184828a8aef 0x4c00c81b88607 0x88410e86750d57 0xf0421783968ceb) (w 0x5dc34946ad8786 0x1644021824e8d5f 0x1ac62248209041a 0xe12359c3f1072d))) (q (q (w 0xd6421e46b5860e 0xbf403582e28d6f 0x51413546b986da 0x114426c426984d2) (w 0xd04250426b889e 0xcfc27946bb867a 0xa0235dc6bb094a 0xf8c0db46bd8396)) (q (w 0x1b060cf81468d7f 0xfc0da46c387d2 0x87404a8202807f 0xfc0dc46c58442) (w 0xa142c78512807f 0x106419485bc8a27 0x8722dec41f0d2e 0x6e2122c6c5048a))))) (q (q (q (q (w 0xb92363c16502c2 0x1a5a364c29f0d7e 0x107c35d46cb874e 0x7640a346cd866e) (w 0xa2a368c1df0d9f 0x29c06b46d3880e 0xaa415680d68dab 0xa241aa46d7875a)) (q (w 0xec16246d9850a 0x18162198604858b 0x198a282c5050d1d 0x4c42d2468f8252) (w 0x176e22885da8b4b 0x19aa052c2610149 0xbdc342466b8862 0x18be226862e8d0b))) (q (q (w 0x3f236dc1770ca5 0x11342a440fd8512 0x496092863e8a93 0x170a31fc1410d95) (w 0xc03b45c386da 0x14062407580ea 0x11c15a40778186 0x3f2061c3bd077e)) (q (w 0x102c1fb40c586da 0x1b1c0a340fd8bbe 0x1b7e00e86648dbb 0x11c370c1950311) (w 0xfc37046e3876e 0xdac35a46e1836a 0x1b96060821e86d7 0xad21e8c28507a1)))) (q (q (q (w 0x140ac42bf857e 0x4c11046e78406 0xf461e883ac8dd3 0x11da2f6c0430bd9) (w 0x11c0c2457d8afa 0x8720c2c3bf077a 0x82410f46eb83da 0xacc14d46ed8832)) (q (w 0xdf422546ef8006 0x1bce04980ea8de3 0x4e237ac2ad005d 0x21237bc2ff05f6) (w 0x58434b46f980d6 0x1bf612d81468df7 0x1c0629686ff84ba 0xb641de4703829e))) (q (q (w 0xca430a43bd87d2 0xe9c13d841f0832 0x61c127461583be 0x61e00380930496) (w 0x932125c1df04f5 0x57430447058862 0x7ac0a347078c42 0x1c2e0e2861e8e13)) (q (w 0x1a52386c1cb04f5 0xb9234ac43302fe 0x98c384470f803a 0x1c12388c25304a2) (w 0x6410f470583f2 0x87a389c1f90c12 0x640a987158e12 0x1c6635d83728e2f)))))) (q (q (q (q (q (w 0x1022374c0150dd1 0x6ea38dc1f903d6 0x16ac129471d82aa 0xf461e886968e3f) (w 0x107a2a4c3410a91 0xcf41b947218c72 0xe1c0b185348e47 0xa020b1c1350502)) (q (w 0x18ac2cd4725826a 0x53c110459b8862 0x1c9e0b9866c8c57 0x42c394c0df0959) (w 0x8fe215823e8e57 0x1312215c1e70425 0x14a396c4bb02de 0x1cbe0838101006e))) (q (q (w 0xc00a8189036d 0x1cce05984988e63 0x1cd605d80b3092d 0x1cde08c811d091d) (w 0x1576243805b0ab9 0x1c1239cc0bb0429 0x52c233473b82f6 0xe4e1c9839c8e7b)) (q (w 0x1cfe115811b04e5 0x1d061ed80610355 0x12ba3a1c10f0219 0xf642234745822a) (w 0x1d2602d810c8e8f 0x9fa3a5c1f907f1 0xf5c16b41d783ae 0x5440dc42d78522)))) (q (q (q (w 0x1d361ad828282a3 0x11ce1ae835b08e5 0x8821aec35d0e99 0x7c4127474d817e) (w 0x1d3e0c081b683e3 0x11fa3a8c06d036d 0x38c22c475380de 0x1d560de85da81c7)) (q (w 0x9ca3abc34f0835 0x40a3acc25708a2 0xbf41c5410388ba 0x109c333445d86da) (w 0xff42ef83188eb7 0x1d7e11687588ebb 0x163a3b0c12f04f9 0x81429642ef85de))) (q (q (w 0x33400881708ec7 0x1992008c20b01a2 0xd4420f4171802a 0x18041a283868ecb) (w 0xe241a383028ecf 0xb341454303870e 0x38a166c3e90a86 0x4dc14040e181c2)) (q (w 0x143e1b6850e81c7 0x3bc3b4c5690715 0x7fa077c36106c6 0xc9c1664363813a) (w 0x1dae17d83ea859b 0x18323b6c1770785 0x18361f483eb079e 0x19d23b7c04d010d))))) (q (q (q (q (w 0x1dc60a78675807e 0x107a32dc03f0cb5 0xea414547738b92 0x1dde0a786c48eeb) (w 0x1b52181c1330605 0x4410d477980fa 0xf9a008c2050286 0x74c2dd45bd8b7a)) (q (w 0x12c620084b08ef7 0x13aa3bec42509d1 0x8b439c477f8846 0x52427684d70982) (w 0x179426047398372 0x131a3c1c0570f03 0x1e0c39c47858bca 0x16c2f24783821e))) (q (q (w 0x12dc3c4c4c10f0f 0x135a3c1c10f0f06 0x13b40de84c104ee 0x1e2e19e84ec84ef) (w 0x9ac08782770f05 0x1c440b987088f07 0x364057821f0c56 0x1e36224810b021a)) (q (w 0xe8c207843904e9 0xdcc1bb82e907d6 0x103e3c684b70386 0x14f40dc81550011) (w 0x103c02b805b096e 0x13b426b854106de 0x10e60aa8674881f 0x1c42207c26b081d)))) (q (q (q (w 0x88c10e8517035e 0x8e40e481cf0e12 0x108c3a342238892 0x12dc389867589d6) (w 0x2401980b68f1b 0xbb42a084730f1a 0x12dc02d837306ee 0xce135840f0446)) (q (w 0x43c09d87830f16 0x88e3518372816f 0x3640f285e7049d 0x2ec109c5a10426) (w 0x11240878485045a 0x2dc246440f8912 0x103e2078492816f 0x112438881930209))) (q (q (w 0x644137419384c6 0x1124239c24f04a6 0x423180e48bcf 0x87c12481b68003) (w 0x42408580af00ae 0x1a8c2eb424981b2 0xcf4135822288c7 0x67c0ca82508e23)) (q (w 0x1514159836e8f07 0x11240c1825104de 0x17ee2fd821e8f1b 0x1c44276478f83f2) (w 0x139c05b8127021e 0x1b7636e84b6816f 0x106a0d2c1a500ae 0xe9c0a346178c2e)))))))) (q (q (q (q (q (q (q (w 0x15d62ba86168e23 0xc4c072846508e9 0x69413a408d811a 0x1a3419b841f01cb) (w 0x17942d08035011a 0x111c2ba835b0982 0x341888000834b 0x16843468335006a)) (q (w 0x626080bb0bca 0x111c26080e50bc9 0x6940008337083e 0x36388841e8003) (w 0x6a2072c373066e 0x5fc25b84b50386 0x6960b58485098a 0x1b74188c05b0919))) (q (q (w 0x2343468337083e 0x17942d08057006a 0x108c11c80e506b6 0xd62228425034a) (w 0x95413082630002 0x112411c8253049e 0xe9c1f5408d81e6 0xc442b084b681cb)) (q (w 0x51c01a85e500ae 0x12dc3418490806b 0x98c128817302f6 0x10940798449006a) (w 0x7cc27540358982 0x12dc0bf84e8834b 0x95412887810622 0x109421181a5006a)))) (q (q (q (w 0x12da01ac08d0892 0xd6e0b983138e8e 0x8e4000826304a2 0x49c01a80f30892) (w 0x6f41f44001821e 0x14c16782cb04ea 0x29c12881050072 0x1124000814504c2)) (q (w 0x43c13580b7024e 0x3ce1d3841e8003 0xf92232c0bb0e85 0x41402982cf0596) (w 0x5f4363841f0196 0x119402b8311096e 0x51c2248251024e 0x159417042cf816e))) (q (q (w 0xb2c1b785e500ae 0xb1401c8053066e 0x29c10481050836 0x49c05b810f059e) (w 0x2ec224825504a2 0x49c01a808d06b6 0x944087826b016e 0x6224800104aa)) (q (w 0x130201ac17f0c7d 0x43c2d040018002 0x4029c4c101b2 0x2362d084c08003) (w 0x1c22162c787096d 0x884124814f0392 0x42402d80af096e 0x43c24680d90216))))) (q (q (q (q (w 0x49c08780d90bf6 0x5840c987088493 0x106406480cb0442 0x64c0a340cb8836) (w 0xe408241938b5e 0x1c22082c44904a2 0x41413182cb874e 0x2a420f81930012)) (q (w 0x7ac065871b0c6e 0x107a065c54103f2 0x98413180c90a3e 0x32c127821f043a) (w 0x405b84490492 0x32e12c85748003 0x195a082c3a70b79 0x67c13741938136))) (q (q (w 0x926224824d0786 0xa2a065c0cb0959 0x100c1d582bb8576 0xce420d841f08de) (w 0x51c09283370676 0x116422f813f0316 0x15fc0058229044a 0x96406e80db0012)) (q (w 0x109427484ad0f1a 0x171c2f381fd0196 0x2e2d086a304d6 0x1a8c005877f0195) (w 0x4029810f04d6 0x1792005c4c1016e 0x32430c405380c2 0x32e0fc85e7043e)))) (q (q (q (w 0x24031817d0c99 0x15041ec84b70a06 0x36e135813b088e 0x1140fc85c70491) (w 0x3ac27484eb0086 0x1504087826b0d46 0x37606d8423084a 0x108c06e80cb09d5)) (q (w 0x2dc000800b01b6 0x1bc0e781508003 0x600084d68017 0x13ba05bc06f0375) (w 0x427340cb87a6 0x36e05f80088003 0x179206ec3d9096d 0x62e260813f8622))) (q (q (w 0x1582114c0bb0981 0x14f4121800900de 0x7f40a381cb0e1a 0x9e40db424983e6) (w 0x14b2167c44904a2 0x1792167c2cf0486 0x2ec2c082cf00ae 0x113c18984c1021e)) (q (w 0xd6e28e8372859f 0x1a8c29884b7027e 0x117e39184ec88b3 0x11963518531021e) (w 0x130409fc13f096d 0x9e431f86fe88eb 0x364129824f02fe 0x1304224810f0b42)))))) (q (q (q (q (q (w 0x43c09882cf08ea 0x4160ef8104859f 0x1192156c2ad0059 0x922167c129059e) (w 0x123427582c50e16 0x9261b784230982 0x4fc0bf858104a5 0x109427484c10176)) (q (w 0x9242248131021e 0x4fe0878131059e 0xcdc20f867d0595 0x926227810f06e6) (w 0x58400486b1028d 0x32405f841f0836 0x112410f821d0a46 0x1a8c12482cb8a82))) (q (q (w 0x88209fc13f0252 0x4fc000424982c2 0xb3e351845e827f 0x4a4087813f0a62) (w 0x149a000c4e70002 0xf640d4413f8892 0x5cc25b805b0386 0x1b1c3b941a982d6)) (q (w 0x1e2425b878100ae 0x6a60d481f3028e 0x172420d832d0c1d 0x135c24683590352) (w 0x3dc128826b021e 0x1124000813b01f6 0x70e0e781468353 0x9ac02b82770e71)))) (q (q (q (w 0x8b43c24277821e 0xb1408782770bc2 0x43c1ad810f09ae 0x40f2826b06b2) (w 0x6a60d4840f0352 0x40d4812706cd 0x3ec07b824e8353 0x6a407bc3670892)) (q (w 0xcb438d40fb8002 0xd6408784708353 0x407d81a904d6 0x43c019848c8353) (w 0x6a43c5812701f6 0x407b800106ce 0xcc09483668067 0xd52000c4e70002))) (q (q (w 0x106419380338552 0x7841f540f78836 0x6da07dc2ff074e 0x190424b41a9838e) (w 0x53c0dc41e58aa2 0x7840a3426b839a 0xacc1e1427783b6 0xf9a154c4490306)) (q (w 0x1e0a162c3a703c2 0xf4075432d8892 0xd6e116854a86b3 0x132a1b3c2590c5d) (w 0x37c085440f8b66 0x11963a4848c8217 0x88223ac42d088d 0x1dfc22344918cde))))) (q (q (q (q (w 0xe4e23c8392892f 0x100c1c982bb0505 0x115c223877f0846 0xe9419c833b0296) (w 0x109420f841b0746 0x130425b83730cce 0xdcc19b84570246 0xa0e06e812308ae)) (q (w 0x9d40df82250afd 0x6fe22b843706ba 0x6fa112c4c10676 0x199c1128335051e) (w 0x8a414184c10246 0x1dba0dfc0dd096e 0x10dc22a422583b6 0xcf41168373088e))) (q (q (w 0x374091845709da 0x16ea0dfc1bf0982 0x1c4c00442758e12 0xa3e3bf86668507) (w 0x199c3bf81230f1d 0x168c1ca42bb81b2 0x11240fc875d0506 0x3742a082bb051e)) (q (w 0x10a427541bf837e 0x5ec1df428f89d2 0x1c8215dc449065a 0x14078432d82ca) (w 0xbfc11243398006 0xcee27c828a844b 0x3321aec02d01ad 0x1d6c2654393814e)))) (q (q (q (w 0x10de25c84f68853 0x6fe0df80dd0851 0x139a214c4270995 0x2f43ae41bf837e) (w 0x68222bc449043e 0x686026817b079a 0x139223cc4490cc1 0xfda25ac4bf045a)) (q (w 0xd8e22483f506c6 0xff43ae809b049d 0xff608b84a8849f 0xf9a0dfc1bf09ad) (w 0x63c0a344b9833e 0x45c09084828a3b 0x81410683f68a3f 0x37c2c943f78892))) (q (q (w 0x149e3be844681bf 0x134229ec1310b39 0x51a268c4270846 0x12ba2a0c6a70be6) (w 0x2f400445518226 0x159610f85d30ac3 0x106c19b844f06e5 0x1164136820d021e)) (q (w 0x6fc09486a3021e 0xba422783748aeb 0x1a8c2ba819f07d2 0x6fc140810f0252) (w 0x15d627381bf0a7a 0x113c106847108b1 0x19a4351851f04da 0x6fc2ba81e3032e))))))) (q (q (q (q (q (q (w 0x147c0c5445989ce 0x139c2c6827b03c6 0x62e22c81bf096e 0x6fc0c580010a81) (w 0x6000826c8317 0x77c140827b0252 0x6fc0c581410286 0x132c188872a8317)) (q (w 0x1634133814688b3 0x147c22c45758d1e 0x1c2416544598a7a 0x15d422c85410cfa) (w 0x116628f845e8597 0x1162167c51f059d 0x15d4351853d0596 0x1442165c1bf0316))) (q (q (w 0x18242ee44598252 0x106411086370192 0x50c0b2815d083e 0x4140445f8282) (w 0x5040a1845f04f6 0x42d282ce8003 0x6fc0c582cb08b2 0x625b84e7089e)) (q (w 0x62e091811d0935 0x45e08e81170929 0x9f413d81e30271 0xb2e03085f6837f) (w 0x160a167c0b30e91 0x12ca22cc49d0d22 0xc442fb445f86be 0x40968311893e)))) (q (q (q (w 0x9f408783710346 0xdc40d18001037e 0x11c63518470837f 0x834351871906e2) (w 0xdc40d1800104ca 0xcdc2fc4575837e 0x15fe0df825506e6 0x15fa2c0c6f707d1)) (q (w 0xdc40a382670d46 0x15fe2ba8429037e 0xdc40a382670445 0x42ba857f0d76) (w 0x1bfc0df83710346 0x1a8c3174223837e 0x88c33481168aeb 0x6fc1b881a30002))) (q (q (w 0x7740968280837f 0x4160a081048447 0xc422bfc5f7093d 0x88c1b881a30002) (w 0x1824390458d837e 0x5960a1815d02ca 0xdcc1b883a70d99 0x16340d180010d46)) (q (w 0x1c622c9c371037e 0x42c685930d46 0x12022c6c3710346 0x88c090c121023a) (w 0x40df858d022e 0x1b120dfc3710346 0x6fc26b458d865e 0x75e09681d6837f))))) (q (q (q (q (w 0xf222c9c12d0b39 0x156437743c9825a 0x9c40df85968b4b 0x15be009856e8b67) (w 0x111c1ea860309d1 0x171e3bf8271037e 0x16cc2e4c4290e8d 0x1a422d9c5c90b8e)) (q (w 0x171e086810900c2 0x9ea0ebc26703ad 0x160225cc1d90972 0x19ea2e4c267033e) (w 0x1776110867f0e1e 0x9ea13ac67d04e9 0x17ce10e85bb02ba 0x51a2fcc61504e9))) (q (q (w 0x183e28f85fb8d1e 0xdca30bc26704f9 0x198c0a3437388be 0x161e05e858688bf) (w 0x1b12317c2050b75 0x12b2320c5bb0dce 0xcfc24c46618b2a 0x199e19f84948cc7)) (q (w 0x1bd219fc33f093d 0x10c43a5467b82ce 0x1876218861c8cff 0x166a0c3c095030d) (w 0xe9c3bd459b83d6 0x6860ed81a08d07 0x3ba0edc44d0821 0x98c0d040ef86da)))) (q (q (q (w 0x10460ca81468343 0xc42346c5b309cd 0x43c3468137026a 0x150628885408623) (w 0xd5e1c585cf06ad 0x15dc1ab82fb09b9 0x123408c849e86af 0x13cc2ba84f08aef)) (q (w 0xe1c1a386008aeb 0x1806188827c8b9f 0x139c1ab861708f5 0xc4428885b30c02) (w 0xe221abc49707b6 0x100426e82fb0d6e 0x16cc2738255088a 0x125c18883db04fa))) (q (q (w 0x1844234832e88f7 0x138c27a828b018a 0xb406b834708f6 0x9b41058011017e) (w 0x1504289853d0a22 0x9f4140819709ce 0xf6c1ea83570b66 0x17ec2768311092e)) (q (w 0xd5c13e8281032e 0x51a008c3110a22 0x3160cb825b02ca 0x10620b2c1430659) (w 0x82e102820d0d06 0xa0406281650c82 0xc440d1801104fa 0x442cb84748023)))))) (q (q (q (q (q (w 0x5942da801082cb 0x53c294401187b2 0xc460fb800882cb 0x13ca196c33d0999) (w 0x14b425b434786e6 0x181c10d43578022 0x14fc0da80570486 0x4425b86ff029e)) (q (w 0xdce1ab8279021e 0x137a1e8c3d10549 0xd7c25843d587ae 0x11ee268843f0876) (w 0x1284257846d0999 0xa941a383c708f6 0x1aec13c8255021e 0xd1e1ab83730aa6))) (q (q (w 0xb7c1ee82f70055 0x62415083bd076e 0x6d401f86e900e6 0x51c0a7853f048a) (w 0xd1c096826504ce 0xdcc25b839704f2 0x10fa015c3570022 0x154c15283c70d46)) (q (w 0xdcc268802b0252 0xae1ab825504f2 0x1cc17a86f70a11 0x90c10d86ab0542) (w 0x1a5c0da803f0752 0x1bfc0b2814f0a7e 0x4d4097852d04ba 0xdaa096c1d3026e)))) (q (q (q (w 0x5961d682870a86 0x9e626886a50875 0x134a150c05d0bed 0x9e425984a508da) (w 0x9542a982a5078e 0x12dc0e9812d06ae 0x44015812f026a 0x147c2a8848e8057)) (q (w 0x9e603686ee825b 0xac17ac50d096d 0x99c28d40118022 0xbde1e984ce8057) (w 0x11d41a3c3d309d1 0x4600885b50b2e 0x1d821abc111095d 0x6c4171436b84ca))) (q (q (w 0x50c3bb41b18d5a 0x99c0e2827a86e7 0xea62f485ba84cf 0x932196c32d09a5) (w 0xef6384821d035e 0x1d3a21fc14f007d 0x3e4042406380c6 0x166c07e446d8112)) (q (w 0x7e421885a3072a 0x5fc0fb825288eb 0xff609183fc88f7 0x135a24bc12309a9) (w 0x10c42b844b18246 0x1354148833089c7 0x13ce1a384468663 0x13a627483470bdd))))) (q (q (q (q (w 0x10cc2d285ad09b9 0x11d41cb84eb09d2 0x12b4351836688eb 0x10cc23d800886cf) (w 0x11d418984f308f7 0x13a609e810088eb 0x1b417186510781 0x10fa279c1810566)) (q (w 0x13cc26e443f839e 0x24223834707ae 0x1d1c25b84f3872e 0x73c0a781b489eb) (w 0x146e1e686708a13 0x15460f68373028d 0x34406981270059 0x53c18b8287063e))) (q (q (w 0x2842a8821b013e 0x127c05e843d0d46 0x100412b8455046e 0x13ac26584d706e2) (w 0x13d422383470a36 0x11d40088747096e 0x111c2da8346813f 0x27e2fe809f0143)) (q (w 0x16fa10dc3d70991 0xa4426a409d813a 0x13ac28b8366862f 0x4411c837109ae) (w 0x13441894239813e 0x8e426884f30472 0x24c2ff4239800e 0x8e604f82390012)))) (q (q (q (w 0xc4e1e983d709c1 0xc6209ec13d0e5d 0x10c42c285df0136 0xe5411c809f03f2) (w 0x10b40508238813f 0x27e11c85b5013e 0x27e04f80110961 0x13b2050c0270531)) (q (w 0x5543a94239813e 0x10f608d849c86cf 0x1962215c0b10855 0xadc173447582fa) (w 0x138637083e889a3 0x13ce08f81150905 0x48609087370941 0x136a24bc49709bd))) (q (q (w 0x13d627784db8246 0x126a28bc1150959 0x12522a8c4a90222 0xa1c1b245718236) (w 0x1d541f44365850a 0x169625884e68b37 0x13722d6c3d709a9 0x15b414045bf87ae)) (q (w 0x15c608a85708adb 0xc2618481330715 0x17a626a811f0915 0xff61fe874509b1) (w 0x135a2a8c5710aa1 0x52c242457188a2 0x10c0738008890b 0x137a021c7050c36))))))))) (q (q (q (q (q (q (q (q (w 0x2e410f45ef889e 0x17ee31587148173 0x42a2ffc0130e39 0x18e407946018226) (w 0x18460a18607874e 0xe6a31cc3cb0729 0xe3c2288443062e 0xb4401c86ac862f)) (q (w 0x1dc00f80090562 0x7bc0fa815700ea 0x74c0ec8031028e 0x170c14b831703c6) (w 0xf941ca83a3074e 0xc1c2b4863907d2 0xd3c1a583f907ea 0xe639a83328063))) (q (q (w 0x1d61a783370d06 0xfa403a84510661 0xe5432e85c30796 0x15a4183834b066e) (w 0xc6018830f07e6 0x7fa03ac4510979 0x9ec102814704ba 0xc6018847682af)) (q (w 0x9ec1c1819f07d1 0x51a0ffc1d90502 0x2e41fd429783de 0xe9c0ff82970173) (w 0xcdc01c41ff8832 0x10bc1ca81ff069e 0x74c25b42978062 0x11242fa83888563)))) (q (q (q (w 0x1d8c361852c862f 0x67c136433183a6 0x55c13d83e903ea 0x157425d41578862) (w 0x12dc0ab81bd0cc2 0x4dc09787350662 0xe9c18b810f0706 0xa5c18783fb0832)) (q (w 0xd3c221839503fe 0xc60188431085e 0x15c20abc1ef0171 0x4642fb40318062) (w 0x126c26a848900be 0x73c0ef81e1096e 0x5a0f0c451028e 0xf941e781e106da))) (q (q (w 0xc1c2b4869f0336 0xc420a8405069e 0x5e01884150cba 0x51a018c3070719) (w 0xfa40ec81e18c32 0x1bc427c828b0796 0xc6079842f0062 0x51a0fac1d90c19)) (q (w 0xe5414bc477080a 0xc1c35a844903ea 0xfa40cf827a83eb 0xdf4140431783b2) (w 0xc407981f48663 0x15ac03a4031802e 0x18340e484b70752 0x110c1c7814707e2))))) (q (q (q (q (w 0x4ac2e34075880a 0x19dc11080af0182 0x1c12885a70632 0xb4415c80450006) (w 0x7240cc8687096e 0xf3c306818f032e 0xe8c1d38075052e 0xe340878563083e)) (q (w 0xc418384f90516 0x114426a4075802e 0xe8c1c785ca8333 0x110c03a841708ee) (w 0x5c2b180310332 0x5c18383850892 0x5c2018536802f 0x4bc30b401789d6))) (q (q (w 0x3cc18b81e08063 0x100c18384eb0ae2 0x112a03ac4eb0836 0x66600b807506f2) (w 0x8141fd830f0071 0x191c13e83370a32 0x162c1ca841503fe 0x15c40cc842f0862)) (q (w 0xd3c1c0834b09d6 0x5e00b807506fe 0x9d42dd82050c81 0x1d600a815a8073) (w 0x1bc20ccc2910669 0x5cc13f83e9086a 0x1cc20cac191032a 0x540db81950e02)))) (q (q (q (w 0x6220f0c63f02b6 0xfc0da81950e02 0x106a0cac63f03c2 0x30a0f0c3b50706) (w 0x106a061c30107ba 0x8340f081f586f6 0x14b4140812f04da 0x5c1f6819502fe)) (q (w 0x54308815a83c3 0xfb40f081b5036e 0x5c40db41e1802e 0x5dc1f38171836a) (w 0x6540f081ff879a 0x127a0cac01707da 0x4bc09a84ad0b12 0x61a0f0c4cb021e))) (q (q (w 0x3040a3825b0a5a 0x1c2410f821d0e2e 0x119213ac67d0c2a 0x9d439a8137021e) (w 0xfb40f084b7026a 0x74c0ca4297802e 0xfb40f08275052e 0x3fa0cac135002e)) (q (w 0x15c08642978096 0xc00380c08573 0x1ee03d810685a3 0xba180c0070bd9) (w 0x163c1c6402f8556 0x55417c42ab8266 0x7dc0498252862f 0x7de0fb871e84a7)))))) (q (q (q (q (q (w 0x13621a5c4330c85 0xe5c06141bf837e 0xdb422483e707d2 0xdf61d384188187) (w 0xdf2079c35101e5 0xfb420f81430c6e 0x73c25b437d874e 0xe0636d814686ff)) (q (w 0xe160e486790ca5 0x1a142aa85c10515 0x62c08d84d8871f 0xf3e2b884468737) (w 0xf3a1f9c6610995 0xc26843f587b2 0x111a00ec627003a 0x12d426a44518626))) (q (q (w 0x6a60bb81a8896b 0x12aa25dc2810ae1 0x112434c4115822a 0x7e42d58282897b) (w 0x83410283f88507 0xef413d44d18892 0xef638584490e1a 0x14fc0a7803f00e5)) (q (w 0xef612d83bc89f3 0x14661b781350ae5 0x186a29bc2ff07d1 0x84044455d8862) (w 0x191c2e7456b80ce 0x2fc06645138a26 0xc1404540238046 0xfdc127404f809e)))) (q (q (q (w 0x6d2045c43103e6 0xc2203ac1b700ea 0xb6c1f540cd869a 0x4ac28941f388d2) (w 0xb6e1168454849f 0xc26126817f0729 0x51a22ac3d909fd 0x11ba27fc26304c2)) (q (w 0xb02175c2eb05da 0xb8c172829d853a 0xe2414e838a85db 0x15c214ec2e305ca) (w 0x145c26b446f8ae6 0x1ac176845c8a27 0xbf41c4836d05fa 0xbf41b6838885db))) (q (q (w 0x9f406282808a2f 0x162e1a0859e818b 0xe3a2cfc2d50669 0xa8c042438f8796) (w 0xf12014c28b0052 0x18a2042c2b30302 0x57417c42a38126 0x12da2d3c17f036e)) (q (w 0x2641ac45ab8d16 0x1ee03f807a8133 0x3021acc3b705c1 0x7e430a45c18eae) (w 0x170c33e81468b87 0x7240a345c383d6 0x6d60f58509036a 0x14722e3c0010181))))) (q (q (q (q (w 0x7ac21c85ff039e 0xe6c25045cb8622 0x7e433a418b8316 0x2fc13a85708737) (w 0x12dc1cd81f90622 0x1d2424742758b96 0x6d60be81b48737 0x12da2e5c4330d25)) (q (w 0x172c14785f907ea 0xe9c0a38179072e 0x5e60fc81eb0e42 0x6d610c8275036a) (w 0xff428280e9052d 0x194c0a340e9821e 0x7ac0be806d087e 0x6d40ac822082fb))) (q (q (w 0x7e40be86070006 0xa3c228417d83d6 0x17ec33e850b0ae2 0x11240da81f902f2) (w 0x6d4110417982fa 0x7e4303814682fb 0x92c0a341b583d6 0x15d213ac67d03d6)) (q (w 0x95429881f90b66 0x1bfa14bc4b704be 0x9d412182970a12 0x51a121c67d036a) (w 0xa5e1de8275829e 0xae4014415982b2 0xb4409c828500aa 0x17cc201825f06aa)))) (q (q (q (w 0x574390841f0832 0x43c0ac814302c2 0x87c05785d3018a 0x112429182970002) (w 0x12da014c243043a 0xa414b85310d1a 0x90c10e84490a46 0x566224857c8053)) (q (w 0x147a0aec1cb0ee1 0x586087828103a2 0x5820e8c1ef043d 0x11420b0c10f0056) (w 0xba41f44243885a 0x113c0cf81c506ea 0x1cac253428586be 0x99c2af8057050a))) (q (q (w 0x714014827b02c2 0x43c02b810a82c3 0x99c140855f095e 0x58426681c504f6) (w 0x1bdc1b741618052 0xbd40e983e90192 0x87a0e2c1a30836 0x16a425342858ec6)) (q (w 0x14c40878661065a 0x9ec13284e70052 0xa5e14280af03a6 0x7141b783dd0df1) (w 0x4e4168828900aa 0xe94064802f06aa 0x58414b863b0836 0x99421c82850286))))))) (q (q (q (q (q (q (w 0xbd40e9827b041a 0x5740a3402f8346 0x12ba017c02f02c2 0x15626684a10b12) (w 0x576273844f0b65 0x612017c02f096e 0x2743ae4161872e 0x1d2424341858b0a)) (q (w 0x101405c8618838b 0x105405c428583de 0xa5e1a7841e8173 0x196a15cc1370c95) (w 0x13f2196c147029e 0x17041a286e90036 0x25400883ef0836 0x120c167849486bf))) (q (q (w 0x12ac344810a859f 0x113c1cd4375825e 0x9f40f1810f03c2 0x884057832f04f6) (w 0x9ec06485c883c3 0x7840a381d908de 0x88404a83ef0836 0x42a0f0c44b043a)) (q (w 0x134c24984b300b6 0x4bc09b810f089a 0xcbc13e43bd8a62 0xb340ec814707bb) (w 0xbec1de850f0712 0xa020f0c1e10a62 0x9ea166c3dd0d9e 0x3240a381d90b92)))) (q (q (q (w 0x112c04a83ef0836 0xd7c1cd40958022 0x254197827b03c6 0x88405782cd021e) (w 0x112c0f085b3043a 0x1bb41f185dc812b 0x78610c81ed03de 0x66e17183b30335)) (q (w 0x9ea0f0c1e10751 0x720f0c1e10c5e 0xfa437485b505e2 0x12e40cf86270072) (w 0x784367827b028e 0xe608582ce803b 0xf940d580570335 0x6f40f1807108d2))) (q (q (w 0x110c0a4844b096e 0x74008853105f6 0xb0c1d985e280e3 0x1dac1f4846905be) (w 0x4429882fb00e2 0x12dc2258095003a 0x43401c8732803b 0x1c629880108073)) (q (w 0x1c430885b50c7d 0x154c0ef8511025e 0x4dc1ba401d803a 0x11342724095821e) (w 0x1b3a008c0110217 0x144413e82810416 0x12dc00880950337 0x16ca008c01d0992))))) (q (q (q (q (w 0x7400884df0bde 0x1ac1724011896e 0xa6437b8139003b 0x87c1d2841b0192) (w 0x18ec106826502aa 0xa04296832f0ec6 0x155204ac07103a6 0xd4420d84350806)) (q (w 0x160417882d90d5a 0x6442af819f07d2 0x112c04a814704ce 0x74c140852d00e2) (w 0x16d430a8070812b 0x2540a18141065a 0x17340b2409583a6 0xbec1f4876b0796))) (q (q (w 0x112c05c84348193 0x3241ca83d10836 0x154c0a38763041a 0x1dac09783e9033e) (w 0x14b4140809505f6 0x4600881d309ba 0xa04087813508b1 0x256008836d06d6)) (q (w 0x2e60088331005d 0x9fc2db810f08b1 0xc405c83e9033e 0xc6008802f06da) (w 0x1c94087812f08b1 0x25401881470a22 0xc6008802f06da 0x1a241b586010955)))) (q (q (q (w 0x77c25b848b028e 0xc40e981d903c6 0x44017836d0992 0xc60be821c8023) (w 0x14942cb837b0051 0x4433e8031018a 0x9ec29683a8812b 0x25430a814704b6)) (q (w 0x1c4008867d036a 0x1c5c0c380c0812b 0x51c0f5821d043e 0x91205cc67d0dfe) (w 0x50c12581df0df6 0x4d422584330172 0x256008867d012a 0x1bfc28482470895))) (q (q (w 0x150400880950a5a 0xdb426e40958022 0x4404a80298052 0x165c0148010812b) (w 0x15ba008c011012a 0x6441514015802a 0x2ec0cc402984a6 0x2e617482d6812b)) (q (w 0x9ca062c7750d3d 0x32622084d70a26 0x13cc25481130911 0x59601785708227) (w 0x15c20bec4330c9d 0x10cc3544187832a 0x6660bd85ca832b 0x27a0b2c165037d)))))) (q (q (q (q (q (w 0x10c4021409f88a6 0x6fe1b685c68087 0xf3432980410d59 0x103404f41e182ee) (w 0x82e37f8570813f 0x13e20abc40502ad 0x1bc0a842458396 0x1c6017807082a3)) (q (w 0x91e24f82a10919 0x4dc09a810f0022 0x1134276424b80e2 0x9ce226849284a7) (w 0x43c09a8137048d 0xb4c34482f4848f 0x1c213fc24b0022 0x12da13fc27f0572))) (q (q (w 0x9fe008827f00c2 0x15ca150c44d09a5 0x6f433742a38496 0x9fc136828107ba) (w 0x92c15182f507b6 0x9fe125827d0022 0x9fc37f824b04f9 0x51a13fc24b0a22)) (q (w 0x1444038827f06d6 0x132a038c2a30496 0x1bf413d424b8e52 0x109c266427f8c3e) (w 0x1d040de86968547 0x1c5c00881a30c4e 0xc40a4802f0c06 0xc2161c0710cfa)))) (q (q (q (w 0x12da166c0710e06 0xe7a161c2cd0586 0xf5431d83a30522 0x16340a4801105a6) (w 0x1c4296802f0b6a 0xa46161815d096e 0xf0415a83050619 0xf340bb81e107d2)) (q (w 0xb4c3908147074a 0x16d41cb86110022 0x57425b81d3005e 0xe72017c29100e2) (w 0x106c0ab84f10a76 0x18ec10681490746 0xb4c1ea852d065e 0x12dc01783950022))) (q (q (w 0x123a0a4c07102ba 0x12bc1f4807901be 0x51c133855f033e 0x1334017863f0292) (w 0xa04087852d0022 0xb0c0ae84b703a6 0x2e41f4402f80e2 0x442af819f00ae)) (q (w 0x12dc03cc1d30a5a 0x1d0c14040df82ba 0x15c0ae84b703a6 0x9b43b1821f015e) (w 0xb0c0ae84b70a5a 0x9140a3414981be 0x1ba40a4859304ca 0x12dc296801105a6))))) (q (q (q (q (w 0x11c20a4c0df02ba 0x51c2278265041a 0x14b406f81490a7e 0x12dc0e98281021e) (w 0xbe017807102ba 0xe0c18384030835 0x80c0a3819f07d2 0xb34296802f0ec6)) (q (w 0x1b9403881d30502 0xae41228073000e 0xbc299801105a6 0x1672039c0710dd2) (w 0x66c03840df826e 0x44057868a8293 0x5240e984b7021e 0x12dc1ed86890922))) (q (q (w 0x4416981bd03a6 0xe20abc02f01be 0x1e425b82d30d12 0x37c299801104da) (w 0xbc0a4812f021e 0x1c40ab827b040a 0x442e180708023 0x107c1c183ea8023)) (q (w 0x1c40ab802f0292 0x1c1da81888073 0x106c0fa85c10706 0x51c039820d036e) (w 0xe41d3862704fe 0x55c13d802f0292 0x4410f821d0032 0x1e42dd402f80e2)))) (q (q (q (w 0x46008802f0282 0x1282017c28f088d 0x169a01cc11706ae 0xf0a038c6a10ab2) (w 0x7840e483e9057e 0x802039c3cd02ee 0x1e622484790aae 0x3c40768037020d)) (q (w 0x37e094802a806f 0x102a076c0010241 0xac07641078652 0x5c2015c10f03ae) (w 0x3b61f483eb0762 0x40208bc14f0c11 0xf5c2724037806e 0x484347812c8203))) (q (q (w 0x161c28180088293 0xc9c1638632829f 0x3960e780e482af 0xb020aec1cf0ee1) (w 0x1ae422e8303019a 0x8404040cd86da 0xd84062406780ce 0x94185804f0556)) (q (w 0x94404c824c804b 0x26600883ce809f 0x31624f822b09ad 0x66e26b811f0919) (w 0x93433683f100f1 0x78621e84d480f3 0x110c149814d0741 0x7d6144838e829b)))))))) (q (q (q (q (q (q (q (w 0x2100c391099d 0xcf4199420380ea 0x836283834a840b 0x62a0b3c1670559) (w 0x4426b42458022 0x441b68164849b 0x99e037831682cb 0x1412136c01107e9)) (q (w 0x1dfc136427f8022 0x1df41a38098851f 0x12dc389828e8523 0x51a133c29104ce) (w 0x55400182670d36 0x175c02a428f80de 0x73c14742918d46 0xa3e03781550372))) (q (q (w 0x4432f80f709d1 0x8741038209065e 0xa3c03781550672 0x165433140f784ce) (w 0x3dc14880550cce 0x8840578245049a 0x5543a6815504ce 0x3de2ed84cc80ab)) (q (w 0x26613384290131 0x12dc103c42904d9 0x11fc1dd81688413 0x55405b852f0a02) (w 0x8241b6800300de 0x4c22d416984ce 0x12dc1ec80988413 0x1ea02ac16900aa)))) (q (q (q (w 0xbcc05480cf064e 0x20402681970106 0x2a414a835280f7 0x54c01180d5003e) (w 0xff41c9807b028e 0x43c13f80690042 0x7e05f80550022 0xd9a010c2670851)) (q (w 0x7c12240238006 0x1a604b857a803f 0x7da03dc1f90309 0x8415980090772) (w 0x2063be842100f6 0x13b2041c0070505 0x123424f85d1058a 0x12dc0c581650e92))) (q (q (w 0x95426883b1028e 0xd2c25e80af017a 0x20c2bd855d09c6 0x7e43be836d0022) (w 0x1a4210859700f6 0xa1c29585b880d3 0x45c0a384d10632 0x67c01e857b037e)) (q (w 0x2409f82a90b46 0x7e43be808100d2 0x10a43bf80210b2e 0xf6159863c8043) (w 0x1a6001806d08e9 0x16f40018665007d 0x18fc03a81910312 0x5f2040c52d03a6))))) (q (q (q (q (w 0x822041c34b0ce6 0xbbc1c3409985fe 0x7bc3ae40a98712 0x3560e9855a819f) (w 0x434084805901c1 0x386058874880b3 0xbe2084c25f0791 0x164209fc0190026)) (q (w 0xa720a9c17f0866 0xb741e2416585f6 0x1af20b4c449036e 0x1b7c172417d8252) (w 0x1cfa0c2c3eb0372 0xb7a0cfc2710ae2 0x1bc0b883b7053e 0x74c0c2876b07d2))) (q (q (w 0x6fe1ef8170836f 0x13aa0fbc44d0949 0xfb431a42098b6a 0x61c1a78571002e) (w 0xc1a10ec44f09de 0xe3428c81050c46 0xd3c287821d070e 0x113c27781870ae2)) (q (w 0x52c05a8216843b 0x5c0f3821d0946 0x13bc2b88011098a 0x113421b421d889e) (w 0x8760d184cf043a 0x113427b81870a81 0x113c2778571043a 0x88622784cc843b)))) (q (q (q (w 0x15c2122c21d02de 0x1a9c2b882810da2 0x18d42b8426d8ae2 0x7a40a6816c84e3) (w 0x85410b8227045e 0x2e20a6c14b016a 0x121c264838d00be 0xd3c29e850f04e2)) (q (w 0xfb42b8814d0932 0x8040b782a1002e 0x9b439682a1002e 0x8740b785710022) (w 0x2e413682448173 0x53621884ea8173 0x15c412281370389 0x2e4087821d02de))) (q (q (w 0x5be2cb84ea82db 0x15c4298813503ed 0x2e40878748838b 0x806227848e83d3) (w 0x15c412d827b03c6 0x51c0ef86ca842b 0x14c42b8867d042a 0x9ca0b6c16d03d2)) (q (w 0x7a40b68137030e 0x131a0b6c0b90ae2 0x440c381e9889a 0x113c26142158ae2) (w 0x15c40088215042f 0x85405d816c842b 0x4410b40b98172 0x2c40f4416d8ae2)))))) (q (q (q (q (q (w 0x61c0e282730e92 0x7162b88011021e 0x7a210ac27b0ae1 0x14da0f4c5710022) (w 0x8040f180fb0d82 0x14c4030805b0bde 0x110411e405b8ae2 0x80622784ae81f7)) (q (w 0x2e410a81bd08a9 0x904100421582da 0x110412d82650442 0x2e410a857104aa) (w 0x85c02d81ac842f 0x110c0b6814b042a 0x71425d405b8172 0x38c2b841ad80b6))) (q (q (w 0x13ea02dc05b035a 0x2e402d81bd0886 0x16c0f18011090a 0x6f422181a70ae2) (w 0x15e202dc0b900b6 0x10bc27580b503ce 0x15c400884c100b6 0x2e602d84330996)) (q (w 0x15c422583790c69 0x30a071c01707da 0x582061c1d9079a 0x9f412d863b07be) (w 0x68c06181470502 0xfb42b8851100b6 0x38c3b3405b802e 0x16a05cc0b900b6)))) (q (q (q (w 0x2e424f405b8892 0x91c2b840b9830e 0x30e05c836d0216 0x179408c859d04e5) (w 0x42c03081e90ae2 0x2e40fb80c306da 0x17c0b2810a80c3 0x78c13981ab00ae)) (q (w 0x15c42218281037a 0x9ca02fc0b900c2 0x17c087813701c2 0x2e42b881e903ee) (w 0x17c0a581e880bf 0x77c392405f8172 0x4d402d825280c3 0x34202dc57100be))) (q (q (w 0xb4002800f015a 0xe2c29a807d054e 0xa0402d8163070e 0x94c1a781350b6e) (w 0x139a002c57100be 0x1652002c005089e 0x1417a400f8162 0x14158402d8ae2)) (q (w 0x5042de405b8ae2 0x94c008817100ea 0x15c400284b703a6 0x2b60c8852c80bf) (w 0x15c400284b700be 0x94c30c800c8163 0x17c0b580fa801b 0x94c016818702da))))) (q (q (q (q (w 0xd601a820a8173 0x3427580b90442 0x17c058827b04aa 0x1425b857103a6) (w 0x36129802d030e 0x15c40e9803500bd 0xd61298005096e 0x51c04084d10b69)) (q (w 0x16f413d83a7006a 0x5c1aa831f0162 0x1425b80110a86 0x94c1f6800d0ae2) (w 0xd42ca8220801b 0x4a405d827b0402 0x5c006810f02da 0x15c41f68253005a))) (q (q (w 0x8f4110400d80b6 0x5b413d8255006a 0x15c4220802d030e 0x13ac02f816b04a6) (w 0x1425b81d3001a 0x3622380058ae2 0x135200bc00508f9 0x14293402d822a)) (q (w 0x16e1b68313006b 0x1e3a02fc0c9088d 0x8b402f40818a26 0x103a02fc0050982) (w 0xf5c26b805f0102 0x17e002836d09ba 0x5fc2f381430c41 0x1302058c4e303f2)))) (q (q (q (w 0x36412580b106b6 0x144c12c84ed00be 0x17e256805b09ae 0x137404083d7081d) (w 0x1682040c00506da 0x16aa05cc4c10a26 0x11cc35982bb0106 0x3141a787570c32)) (q (w 0x364125854b0892 0x144c26082290172 0x12b402f805b09ae 0x92a02fc36d09ba) (w 0x17c02d80d90162 0x20c040805e8107 0x1374002859880bf 0x39425b40818852))) (q (q (w 0x4035836e8107 0x7340e381468163 0x98c12e805e8173 0x2ec39d80788177) (w 0x1e61b6844902f6 0x30e08f811b0901 0x16fa064c36d0625 0x1cc18940d186da)) (q (w 0x123402e82d681c3 0x1761b684dd05d2 0x172071c3d70019 0x143a3405d8616) (w 0x42e0f784ea81f7 0x13aa08ac40509d5 0xfec275411f87f2 0x4de21784ea8253))))))) (q (q (q (q (q (q (w 0x13aa0a5c3ed0811 0x141bb41618a0e 0x59618a84ea82c7 0x10ea0b5c3ed0635) (w 0xfb421a416d800a 0x6460fc84ea830f 0x13aa0d1c40309d5 0x7ec27541a783fa)) (q (w 0x6b600285208357 0x13aa0e2c3ed072d 0x177c27541c78b8a 0x76623b84ea839b) (w 0x13aa0efc61909d5 0x19ac27541e38c92 0x3f607e84ea83cf 0x13aa0f4c70709d5))) (q (q (w 0x1c1427541ef8e26 0x7e630484ea83ef 0x13aa0fdc0050a99 0x187427541fd8cfe) (w 0x82e3ae84ea8403 0x13aa10ac45709d5 0xfdc275421786c6 0x8861f68640843b)) (q (w 0x8e2113c3ed06e5 0x10c275422d800a 0x8be27184ea8087 0x1912045c08b09d5) (w 0x13442754239800a 0x9060028722847b 0x1dfa0acc15909d5 0xfb4390424587da)))) (q (q (q (w 0x94e2bd84ea848f 0x13aa121c0050485 0xa142754015802a 0x976002853884b3) (w 0x13aa08bc11709d5 0x83427540cf819e 0x1ee03d84ea841b 0x161f68005005d)) (q (w 0x13aa017c1d109d5 0x2ec275405f80be 0x1e603c84ea8177 0x9620e8c78b09cd) (w 0xf1c0b64259872a 0x9c61a781de84db 0x1d42139c4290019 0x5cc03a417582ea))) (q (q (w 0x524282427d8282 0x4058865e8293 0x55c32e836484ff 0x21c025800882af) (w 0x32141c1d50ad6 0x1942824285884a 0x5be0b5816e80cb 0x12da147c0210019)) (q (w 0x1aec199429181f6 0xa4401181370a5e 0x2bc060805504ce 0x25c0b58021061e) (w 0x3fa010c09701b6 0x194282804b06d2 0x44289810f0006 0xec02280fe81b7))))) (q (q (q (q (w 0x43c1c380da8077 0xc043bc8146808b 0x12c01b80ff0abe 0x1414074826b05c2) (w 0x1141b6800100ca 0xc6419285130076 0x4408786570642 0x1f406b40378006)) (q (w 0x51c1ca80ce808b 0x9ac022817500c6 0xb44000806d0892 0x10fc1ae404586da) (w 0xa1c32b8003008a 0x25c0b58319064a 0x841b682d10002 0x3e407a8048808b))) (q (q (w 0x42c067820f072a 0x10fc1d68385028e 0x112414380110276 0x8641ca820a8093) (w 0x1fc01f80630097 0xb84022841b0092 0xc6419183250cae 0x1b4224809702d6)) (q (w 0x841b682d10002 0x11c02581ba807f 0x4036803f0566 0x84168844906da) (w 0x139a01fc09702d6 0x1afc20e822d0ac6 0xc8432b800308d6 0xfc18c8323050e)))) (q (q (q (w 0x840208047012e 0xec09384648083 0x2bc02084b707e6 0xc9419082d1006e) (w 0x8401f816f0632 0x1894232403b812e 0xfc01d8655096e 0x841688037015e)) (q (w 0x4cc1c64021812e 0xa1c14c403785fa 0x8404b801b0632 0xee0ce812c8043) (w 0x4c17086e30ba9 0x814276403f8036 0x10407b84d88083 0x141401f83e3082e))) (q (q (w 0x1aac05b81bd03a6 0xfe09f8019015e 0x3c4232810f0075 0x12dc18c83250512) (w 0x180c32b83210ac6 0xc842b1803f0002 0x195c18c82870646 0x1dc0638003061e)) (q (w 0xee05780970042 0x73c28e83950115 0x435580b70ea6 0x6400182b705ce) (w 0x158c01d80130036 0x195c01080c700ee 0xc64144816b0642 0x9fc04c4013812e)))))) (q (q (q (q (q (w 0xc8400980370032 0x25c06380770cae 0xe5409440138042 0x37c0a3401b826e) (w 0x4431f815a8043 0x6e00d811e806f 0x67c230823b0bc1 0x1a3c010403b8456)) (q (w 0xf4c142403f82fa 0x1161e6876c8083 0x22023c1e303b1 0x12e0e680498356) (w 0x1452032c26103e1 0x7040a3407783de 0x1f60bf85a70d3a 0x74c34a81050dfd))) (q (q (w 0xfac1da81be80ff 0x25e1b682fb0b02 0x127425f800f0955 0xf5c03f80970992) (w 0x4d4087801103a6 0x594145400f825e 0x8f420d83a50cae 0xa5a03fc1150c76)) (q (w 0x2bc114849f0492 0x151a04bc68b0596 0x127c260854f018a 0x7a42ed84ca8133) (w 0x50404c85bd037a 0x12dc08284d7074e 0x25c26e40998002 0x25e25b809906da)))) (q (q (q (w 0x139c079833f02c5 0xf9c174805d0592 0xe9c04b81cf01ca 0x43c35e84b0812f) (w 0x127a04cc05d09ce 0x191a05bc4d70236 0xd3c20f838d0756 0x2642d280c780be)) (q (w 0x25c08786bd016e 0xd3c2b680c68133 0x15da063c00100ba 0x31c05b828103ba) (w 0x25e04b810f0132 0x30c24d81190911 0x30e1ec837e8133 0x1c2023c449008d))) (q (q (w 0x6640a385a705ba 0x7fa038c08b032a 0x10a063c3470392 0x7241f4404389fe) (w 0x11416e838081af 0x5040a284490b5a 0x11416e865281b7 0x1160bb844900e6)) (q (w 0x168402b80d900f9 0x164175407d8bca 0x37e115842a80b3 0x2a6054834d0c8d) (w 0x2a41c58681070d 0x10cc03e40a98256 0x3960c3844a80fb 0x1ea03bc077045d))))) (q (q (q (q (w 0x51403c407b829a 0x1c6224807080f3 0xe52074c7310cb5 0x3342a840ed81da) (w 0x33608783fd0226 0x77c0e3809d0cad 0x3c60e28084813b 0x26407ac5db09ad)) (q (w 0x6f40e7851d029e 0x5540dd81b90cbe 0xc0088207096e 0x86c00640f78dd2) (w 0x3de214836d01ee 0x640fc83d904b9 0x94c07b401981ee 0x661ec825d0032))) (q (q (w 0x1a8417c81c50029 0x6425b815500b6 0xe001836d01ee 0x43c30b85110c1d) (w 0x141428f83710242 0x1cc25b401586e2 0x63c0cb82508033 0x95413d40f78892)) (q (w 0x97c34a40f9847e 0x42e25882a281ff 0x12da089c1a30035 0x494273411980d6) (w 0xc4208dc4ad09ae 0x72425b412782f2 0x4be19f84e68253 0x106a099c0d90b05)))) (q (q (q (w 0x4ba09bc4490c5a 0x4fe12e813b81a2 0x13b20a6c1530835 0x145425e41558682) (w 0x77c0c8805f028e 0x58e04b80110006 0x5ae345807d096d 0x130426e800d0efa)) (q (w 0x58e0b1836d0166 0x4bc19b815504e6 0x51a097c49f027e 0x15dc25681df03ae) (w 0x4ec0978337016e 0x554088813f012e 0x4be24f813b025e 0x4426b82370a91))) (q (q (w 0x8c4260413b89da 0x4ee276813b0a92 0x132a09fc28f06dd 0x13b412682370eb2) (w 0xffc18781fc82ab 0x5be11b85eb03f6 0x13b4008815509ae 0x4ee008818b0276)) (q (w 0xee260803b0995 0x13042ec839908cd 0x556139813b09da 0x13b4109813b0981) (w 0x7940aa84490e6a 0x1cf425b41778276 0x4ec27684c100fa 0x4e209dc03502aa)))))))))) (q (q (q (w 0x14340e9806b01fe 0xf6426e84b701aa 0x4ec26b834707ae 0x474273815502ee) (w 0x3fe1ec82f481ab 0x16b206ac0d509cd 0x13b412e8549046e 0x130400880d506da)) (q (w 0x135c0b78272823b 0x167c26e41398022 0x4bc2608139021a 0x47427680b306da) (w 0x5ac26e411d81aa 0x4e605a836d04e6 0x43426e82d50b15 0x13b405a836d0272))) (q (q (w 0x12b205ac0d5023a 0x10a42bb81110212 0x3fc0064109816e 0x2d408780b70212) (w 0x2d402d80d4816b 0x112404e405b893e 0x2d60d18554813b 0x17c001804304e5)) (w 0x97402d8097027e 0x1ab 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(1,123710024900743),(2,15704416366),(5,113811198910599),(6,999534),(7,75264303254141340390531183),(8,1581239),(9,14161666199),(10,9664471073),(11,942187),(12,1126029113284730926),(13,134154512908402),(14,8191291231262276444305),(15,1008920128266493985),(16,7121253956603356618905),(17,8634008573885799587975),(18,68008571368433145332572305),(20,9224214310602019102867),(21,8265145753853265944609),(22,927847086824210465),(23,100617461874802),(24,136901748514982),(25,1049461873043996824),(26,1917038),(27,9187532497134846009478),(28,123155772538913),(29,102266795728921),(30,9224435015573344477323),(31,106114617417881),(32,107),(33,6899906534668695027826),(34,129207582974125),(35,1099002568859394162),(36,824257147361607794),(37,75566202613602975342444658),(39,9224218816400468443279),(41,43434400669728),(42,136903090692231),(44,29319550543483148248989713),(45,16644825240),(46,15101321425),(47,1013432524591038578),(48,123708011520153),(49,1058442681200550027),(50,9224214309501433757843),(51,435807790716356108556700885127),(52,932347939418136715),(56,8670987650767372279922),(57,1126029113284747437),(58,819751900950118568),(59,842273747042017394),(60,74055377434543204695646322),(61,124257364795506),(62,1058448728513765408),(63,9187482963587131416690),(64,13825949743),(65,136903157686318),(66,9224430507025914781835),(69,1017936123883069554),(70,12214075418),(74,5906227255),(75,136904164319346),(76,105563317993505),(78,1121518915044155506),(79,999899731583770721),(80,896300448218161286),(82,8117409665079062012051),(84,1013431975841865881),(85,544757697290793403921059741836),(86,106114617548971),(88,1008928922346332303),(90,1121531011417104498),(91,12886147105),(92,98967926202513),(93,8302039239802601447538),(97,11879653487),(98,105563317280823),(99,100067303596143),(100,128657961771119),(101,128657893744736),(102,932350687727288353),(103,9224389950988023382130),(104,15101321327),(106,1004408282302054510),(107,129756332155053),(109,71032620015003685807317056),(110,1425519),(111,517949695235383321),(112,1126013168285753455),(113,999503),(114,128657760141427),(116,8633913992795529773191),(118,1022431476837646511),(119,9187491980133442781341),(120,9224430496578406539379),(121,136902889250969),(122,105557076082720),(123,1004405533120503962),(124,7121235909212182601754),(125,999471),(126,9224489053819258683506),(127,12953321583),(128,136353267253359),(129,4021867631414115401768),(130,16711688361),(131,136355885293748),(133,1008911882130513953),(137,1121513419297931378),(138,136905640812658),(139,842273747377660018),(140,113809185431598),(141,123158188490840),(143,1126034061355532402),(144,123155504037921),(146,53332220059677),(147,9187482954240879911046),(148,11879686190),(150,123155772473377),(151,14966521945),(153,10402136089),(155,9187482970184066965658),(158,37222846517228019213326997614924824720),(164,123157450194977),(165,134704402956403),(166,9187537013379595411631),(167,824258249356419210),(168,932341891634372743),(169,1103511113872875695),(171,1121525515402584281),(172,1099002568859426930),(174,12282355881),(176,842271545871089778),(177,5050877131732528635877799055589401),(178,117112149532786),(179,128102769434758),(180,71032730835097308901007530),(182,67077994807356),(184,1049438780548047018),(186,932341891634405515),(194,67103057766491772606079118),(197,123158188458017),(200,102816619585650),(201,14564352155),(202,1058470170803527855),(205,12886081569),(208,1058448728380383377),(210,102816485367922),(211,102816350888050),(212,1058442131310518414),(213,100617327632498),(214,63779392684092),(216,584378731125893080478945517743),(218,1121499123834839212),(219,581899828732773283355606565039),(225,98967926202540),(226,1859699),(232,16644833369),(237,66528238960696),(239,136903694655602),(240,927847086555775009),(243,1121520564580032626),(249,9150589477089650802855),(250,1121525514731380941),(251,846779546565165170),(255,1058445979802788013),(256,1121511768487010418),(257,67708073966028008858124441),(260,15772401778),(262,71031291772857637833588850),(266,8338932724650881523826),(267,73752813929218680074698866),(269,113262180819002),(270,1017936124017287282),(272,6863013053119486820467),(273,106114214764689),(274,7637731257222756966542),(275,837770147750289523),(284,53331682918425),(288,66526963793952),(289,15705161914),(290,1007731),(291,136904768389235),(293,12483526683),(295,123709957578905),(300,1121524962358108274),(302,942190),(308,105565801365660),(309,824254950418817166),(310,130300316123196),(312,1121520014421336178),(313,1523822),(314,824257699600760999),(315,12081045649),(316,1058467972115718283),(318,842273197689004205),(319,1008928923218813073),(321,515035952750991587235421364366),(327,13893034094),(328,1425530),(333,999912930286878854),(338,136355280978088),(360,10201784459),(365,544971293066715168),(374,8302034746097773314193),(377,116562259992721),(379,128655343607866),(388,9224394457336832737455),(393,15705161839),(406,70729023460508926341406892),(413,136903694909644),(417,544998783340437529),(419,1917039),(421,1058448728716075162),(424,136903761952921),(428,71637525718743957326094478),(446,16711491699),(488,1117021362260902056),(490,123159127646304),(520,130304208887976),(521,1126003273486385203),(532,1523835),(534,15704998011),(543,100617059377291),(559,869289297358094493),(561,8264843959895968981024),(566,62871116281940435107168392),(573,71031291808897980798419078),(587,1008919579114192929),(602,9150512907648506642489),(621,1053947873035296801),(624,8634013077484957196454),(634,1053965470992777249),(640,100617059221639),(641,100617059246215),(642,123158188392481),(646,12953444512),(649,12886179873),(650,102814874558598),(651,1013430876330262673),(653,136355213861037),(660,1058448728581857446),(662,12953551023),(667,129756265054353),(674,1126029113016426669),(681,106115355713692),(682,14228791503),(687,103915594293390),(688,824242854582894726),(690,100617260572810),(691,136355281240264),(692,136904298930380),(693,62870636662092568835793031),(703,10200809486),(705,2147696665),(707,100617461899411),(711,123709622419609),(717,1062963865631285280),(723,1058448728514699406),(726,113262583472192),(727,100616656593031),(728,106115422724249),(734,136904768356524),(744,544971293066526745),(749,35738087718944),(752,3758546994),(756,927847086018904097),(760,544971292999614496),(766,1818747),(769,15772401851),(770,1058452027854921882),(773,1126029114627186893),(774,1121512869407883437),(777,136903694917813),(789,100617059377302),(792,114362162716832),(797,136904768463029),(803,123709890822301),(805,106114617442449),(806,96218677125262),(811,14564352146),(813,8633913992795529773222),(820,106115557032093),(829,128103306305670),(834,136905037045961),(848,8670987641421523443850),(849,15033663581),(851,106115422920864),(855,1126029114626924717),(862,106114617516192),(868,70428120279262218010345606),(873,1121531011081502901),(874,7969808679346547925128),(875,9150634491642830332052),(876,123159866613912),(885,100617462005907),(889,85772310077578),(896,106115422871720),(904,136904835498156),(906,842273747176325270),(915,9224218816400804126867),(916,10469466139),(936,932341891634380939),(938,97311141617696),(939,136905574064281),(943,544971292999606304),(946,136904768585881),(948,9187491980683266064544),(949,127558450012336),(952,100617126535337),(958,1917051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2418180,get4 s2418180 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2418180 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x4dc18f80330831 0x9cc100858301b2 0x195a019c05b022a 0x8041bc837b014a) (w 0xcc02f827302c6 0x104a052c25d00b6 0x49425685e104c6 0x135c27384c1018a)) (q (w 0x9cc006877d02f6 0x2942248147025e 0x16c12e809701aa 0x2ac0288568818b) (w 0x2ec1bc837b068a 0x31402f827302c6 0x16c04b80a5028e 0x6bc1df405184ba))) (q (q (w 0x11b424640a587be 0x6cc11c82e900b2 0x83c13480a502d2 0xc7430983290656) (w 0x2cc1d2867b0516 0x16c224860b00aa 0x55c09e811a80b3 0x23c20f863b03aa)) (q (w 0x7b410f80590b7a 0x15430580090dd6 0x71409784cb00b6 0x51c1b7844901e2) (w 0x1441a3805101ba 0x16602d837d09ce 0x1372040c081096d 0x1641b6808f81c6)))) (q (q (q (w 0xd1a02cc051088a 0x71411080a58d5e 0x5040a280510892 0x114065405980b2) (w 0x51c02283468157 0x37402d8097013a 0x2ee07080808167 0x16602880590165)) (q (w 0xee02c803b09ad 0xa622480290181 0x304049847b068d 0x1540f5821f05a2) (w 0xc202cc05b06de 0x37402d805904ea 0x71422480a48063 0xec028803101ba))) (q (q (w 0x1a84168821e8063 0x71418983d9096e 0x1661b6805b036a 0x1640148127043d) (w 0x14402d80310006 0x1f426040038076 0xd1c001803b0053 0x169c0a3400380a2)) (q (w 0x372018c19505ba 0x2aa001c0510006 0x51c02180db08c6 0x1ec04e8055072a) (w 0xdbc02d8097025e 0xd2c0c9814c8087 0x69410081e7072a 0x5cc0e4807480b3))))) (q (q (q (q (w 0x10c02c8093828e 0xc04b803b00a2 0x10e02880dd00b6 0x12dc02c8073028d) (w 0x10c1b6831307b2 0x112401d8003012e 0x1dc2001c05100b6 0xc4c02281470186)) (q (w 0xa01dc3d9096e 0x4cc3024003816e 0x340a3877d0852 0x16c12e80970066) (w 0x25426e40338006 0x4bc019836d0982 0x1302019c0030022 0x96c265872901f2))) (q (q (w 0x4429681d304ca 0xcc00183d9096e 0x12dc05281468087 0x16c224810507b2) (w 0xcc0018043038a 0x1fc29680dc8087 0x14602d81df0db2 0x51c06e8011018d)) (q (w 0x25c001803300a2 0x1432021c04300b6 0x3241ec84b7001e 0x10c019800300b6) (w 0xac111845e801f 0x43c00180390242 0x3fc12e402b801e 0xce001800f021e)))) (q (q (q (w 0x1a9c01cc429011d 0xac1b68003021e 0x18c40a34043801e 0x17404b804300a3) (w 0x3c08780330056 0xe24f805b0006 0x3e276875f09ad 0xae2a282dd0abd)) (q (w 0xd62019c0e700c9 0x9fc29b864d03e6 0x403581d505fe 0x5740a340438006) (w 0x1b4a02cc003029e 0x51c3b2841b074a 0x16e00180f306a2 0x2140a78227028d))) (q (q (w 0x40e286af06de 0x1302032c4490006 0x194007c4cb001e 0x1940a78030812b) (w 0x714357836f010a 0xc622480030002 0xdbc305805b0129 0xc00081c50d5e)) (q (w 0x401880290892 0xd1c12e40298006 0x72413e40298052 0xa0c00381888063) (w 0xc32682ff044a 0x182c02d8042800f 0x403581a90892 0xf5c24b805b8006)))))) (q (q (q (q (q (w 0xa40e2825d002a 0x5400b84da802b 0x16c1ea40158052 0x54282825d0196) (w 0x97406881c50052 0x5e125808c802b 0x1af40a480210259 0x43c3258003021e)) (q (w 0xc09a850c8043 0x4401f80168053 0x5e0018001002a 0x3a432d803707a1) (w 0x40e98143028a 0x2b40a340378006 0x40e980110406 0x4c4140405b8006))) (q (q (w 0x196001800103a6 0xfc032812d002d 0x5e0018001002a 0x8600180210001) (w 0xdf4273824109d9 0x5401f86a30e02 0x8400b80030002 0xa400a4017802a)) (q (w 0x561228291002e 0x18ac2d7843f0ac1 0x12407e40178006 0x7241ca802302ea) (w 0x112400b8147008a 0x74419a4021802a 0xa341f082e08047 0xacc0c087510046)))) (q (q (q (w 0x2bc1ca803d00da 0xbc06785030012 0x400a84490b0e 0xc00080210006) (w 0x12410a402186de 0x1140e4839502ea 0x2740a380150006 0x40108055012e)) (q (w 0x8600a836f0006 0x6f407a400f801e 0xe541e5855507d2 0x4541a48351008e) (w 0x132c00a800303be 0x35c05a82168047 0x80c0ff8411072a 0x5400180010392))) (q (q (w 0x3c04b8023028e 0x3e00a836f0042 0x21c1ca804b05e5 0x402180068043) (w 0x144c087836f0006 0x3c00185050162 0xbcc0ea80ec800f 0x77c08a8349008e)) (q (w 0x8e00a8003013a 0x6a40ba802102b5 0x51c0dc8067009a 0x1c04b80230172) (w 0x43c28985050162 0xc0008449001e 0x872003c01506de 0xdc10182a50762))))) (q (q (q (q (w 0x400a81d30a5a 0x1c0a180110006 0xfc2a9805a801f 0x3c00380030002) (w 0x87417880ec801f 0x74c296805b00fe 0x1c008800f012e 0xc000801506de)) (q (w 0xcc32b81de800f 0x3e00a84490402 0x4c075871500d1 0x54c1a5811f0136) (w 0x51404581a5072a 0x4e00a84490286 0x1ec0fb802b0729 0x860b980150892))) (q (q (w 0x3dc0cb872701d5 0x5cc010806900ea 0x8e0098449028e 0x13a015c015022d) (w 0xe540bf85a704de 0x8c0a080130892 0xce0d380fc805f 0x11240e781510012)) (q (w 0xbc00a802b00d2 0x41b780130046 0xdba017c0070006 0x1c00180010046) (w 0x5401780970047 0x6941308308805f 0xde00a84490116 0xdc0a380210061)))) (q (q (q (w 0xc0008007005e 0x1454106402186de 0xf61ca85a700de 0xac034800b0011) (w 0x4003836f0042 0x1a401e80330006 0xdbc01080970056 0xbc01b80150892)) (q (w 0x2e0018001000e 0x34a010c5b10005 0x2440af801b020e 0xd2c29486f30136) (w 0x240b080fd072a 0x4c04b81cb02a2 0x11241b780690046 0x2c0108011002a))) (q (q (w 0x60018001000e 0x146c0ea806300b1 0x1b5c3aa83ea800f 0x5c0398147014e) (w 0x17413985ad0436 0xc02f812b06da 0x20400a84490002 0x90a005c00106da)) (q (w 0x2e005800106da 0x16b410d875f0201 0xdb400584c104e6 0x2ec139400b8002) (w 0xc138814706da 0x5400580970892 0xa406e400b8002 0x2c00680138002))))))) (q (q (q (q (q (q (w 0x60c2b2400b8852 0x1ec0c88077072a 0x3b200bc0150006 0x402e80310386) (w 0x3403e877c8037 0x402f80170982 0x1372010c00b002a 0x5c260836d00a6)) (q (w 0x2c00a800100be 0x142010c021096e 0xc09a805d00c2 0x4d4011c6a70002) (w 0x2c00080030042 0x6e01b801a8043 0xf6418984b700e2 0x84009805f002e))) (q (q (w 0x2c000836d002a 0x1741e585668017 0xc000834d0b1e 0xd8420581588043) (w 0x11a014c001002a 0xa6014838d020e 0x12da015c3d704e5 0x17a41ec8313000e)) (q (w 0xdb4139800b0056 0x9c401d40078002 0x541398003000e 0x76a003c00106da) (w 0x3b41d1815907fe 0x841c681d507d6 0x17a41ec8313096e 0x174080802b096a)))) (q (q (q (w 0xdb4139800b021e 0x1e00a80070002 0x51c1ec80190625 0x9cc003809704e2) (w 0xdb400a80030892 0x66c00540078002 0x9dc01281468033 0x2c08780010006)) (q (w 0xe3432380270daa 0x17400180210342 0x86000800b021e 0x400a805f000e) (w 0x22c01440198032 0x43c000805d002a 0x641ca40258016 0x54000805f004a))) (q (q (w 0x1e43ab4019800e 0x1c0078097028e 0xc00c801500be 0x9200cc0350002) (w 0xf6c25b80170036 0x25c00780928037 0x5c1ed84b70036 0x3240004017802a)) (q (w 0xd84306401b8042 0x3c1c6814704ee 0x17a400d834f012e 0xc0038019002e) (w 0x2c087836d00ba 0x600a800100be 0xe000801304e5 0x4005810f0045))))) (q (q (q (q (w 0xe10480018006 0x127a003c10b0019 0x1302005c4ed0ba2 0x166a007c25705b6) (w 0x4e200825704da 0x78424b824f0059 0x422540158002 0x2a428b8098802f)) (q (w 0x12da00cc001021e 0xbdc002401b8a02 0x76000801c800b 0x2c1ec80bf0035) (w 0x3c0008257013e 0x139c265825d09da 0x3e21180128017 0x6b415e818d0205))) (q (q (w 0xebc21185db02da 0x8cc26582570802 0x93a009c4ed046a 0x4c2f8401b8002) (w 0x13da009c4ed0996 0x3a010c0130082 0x1412e831305f6 0x135c00580130042)) (q (w 0x1613983470006 0x2242b580a10039 0x12dc0ea82ff00d6 0x52005c3d907aa) (w 0xbb404c400f87ae 0x12009c001021e 0x62c282800b000e 0x1e0028123021e)))) (q (q (q (w 0xf6425b801b0025 0x1c214800d001e 0x1626b80050a26 0x1e0d4826b028d) (w 0x2e2768343093d 0x3e2007c00101c9 0xd1c006401383a6 0x6e00884c0802b)) (q (w 0x2c1be86690a59 0x54104824b007e 0x5410480130002 0x139c148801b0002) (w 0x2e26580010bfa 0x417d8011036d 0x10a4047800b0522 0x6140d981708027))) (q (q (w 0x440e984e10ed6 0x400582fb0026 0x4c216800c8017 0x2c25b83d9001b) (w 0x2c189800c8017 0x4301400b8026 0x4600086c8801b 0x6c2009c0010535)) (q (w 0x413c40158002 0x7600081f48037 0xbec00e80010ed1 0x7603684b68003) (w 0x12da008c011096d 0x6c25b4015802a 0x8621f84b68037 0x12da011c32d096d)))))) (q (q (q (q (w 0x7fc25b402582ea 0xa606684b6804f 0x12003c007096d 0x3bc00c40058016) (w 0x541f44019821e 0x561e582f1055e 0x106c20f84070e21 0x9a015c49f06a2)) (q (w 0xac19d40278252 0x9c06f849f06a2 0x844005801509ae 0x9cc1ec84cb000a) (w 0x43c00040278006 0x9e01380388003 0x9ca00cc0190051 0x1832013c027068e))) (q (q (w 0x9401140298252 0x4642c380068047 0x7c282818b0012 0x9c26040078036) (w 0x107c194828a8037 0xecc00886850832 0x5402a80130776 0x28c0694011802e)) (q (w 0x2f4123814b02ce 0x15fc1a8841b0b0e 0x15c00a80550012 0x14008801d0232) (w 0x8a007c00f0036 0x4601081470252 0x51a009c1650225 0x4c2aa80290106)))) (q (q (w 0x2400182590356 0x15400182590022 0xe00d800f000a 0xa3a000c001000d) (w 0x400c84f507a6 0xc26080050016 0xe421480fb004e 0xd1c01a8001801a)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h15 h31 h45 h79 h92 h95 h107 h109 h115 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u43 := (R (R (R Z4114 u45 45) u107 107) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u51 := (R (R (R Z4127 u45 45) u109 109) u115 115)
  have u62 := (R (R (R Z4132 u45 45) u109 109) u126 126)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u59 := (R u63 (R u51 (R u43 Z3035 43) 51) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2418180 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1285 u81 81),(R u62 Z2966 62),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z400,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3895,Z400⟩,⟨Z720,(R u120 Z2051 120),Z720,Z720⟩,⟨Z1065,Z2474,Z1065,Z1065⟩⟩,⟨⟨Z172,(R (R (R Z1392 u92 92) u95 95) u123 123),Z3124,Z172⟩,⟨Z486,(R u98 Z1829 98),Z3931,Z486⟩,⟨(R u15 Z786 15),(R u98 Z2148 98),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1126,(R (R (R u51 Z2620 51) u59 59) u179 179),Z1126,Z1126⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1471 u31 31) u157 157),(R u63 Z3232 63),(R u65 Z233 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1936 98),(R (R Z4040 u45 45) u109 109),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z906 82),(R u43 Z2233 43),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1187,(R Z2749 u119 119),Z1187,Z1187⟩⟩,⟨⟨(R u15 Z320 15),Z1532,Z3327,(R u15 Z320 15)⟩,⟨(R u15 Z630 15),(R Z2007 u119 119),Z4109,(R u15 Z630 15)⟩,⟨(R u82 Z1000 82),Z2368,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u120 Z1227 120),(R u120 Z2901 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1323 82),(R (R Z3016 u114 114) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z404,(R u98 Z1739 98),Z3903,Z404⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2055,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1074 u81 81),(R Z2485 u128 128),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z186,Z1399,(R u63 Z3135 63),Z186⟩,⟨Z498,(R u98 Z1839 98),Z3946,Z498⟩,⟨Z815,(R u98 Z2157 98),Z815,Z815⟩,⟨(R (R Z1153 u31 31) u151 151),(R u120 Z2692 120),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z244,Z1490,(R u127 Z3255 127),Z244⟩,⟨Z598,(R u98 Z1943 98),Z4053,Z598⟩,⟨Z917,Z2265,Z917,Z917⟩,⟨(R u120 Z1212 120),(R (R Z2776 u50 50) u56 56),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z333,(R Z1549 u126 126),Z3491,Z333⟩,⟨Z652,Z2011,(R (R Z4128 u45 45) u109 109),Z652⟩,⟨(R Z1021 u92 92),(R (R Z2379 u109 109) u126 126),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1251,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z1251,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1341,(R (R Z3093 u59 59) u188 188),(R u65 Z117 65)⟩,⟨(R u65 Z437 65),(R u51 (R u43 Z1763 43) 51),Z3913,(R u65 Z437 65)⟩,⟨(R u15 Z778 15),(R u43 Z2080 43),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u82 Z1107 82),(R u51 Z2499 51),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1404,(R u127 Z3163 127),(R Z193 u66 66)⟩,⟨(R u15 Z518 15),Z1888,Z3958,(R u15 Z518 15)⟩,⟨Z820,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z820,Z820⟩,⟨Z1158,Z2733,Z1158,Z1158⟩⟩,⟨⟨Z293,(R Z1497 u95 95),(R u63 (R u62 Z3268 62) 63),Z293⟩,⟨(R Z614 u92 92),Z1955,Z4062,(R Z614 u92 92)⟩,⟨Z949,Z2269,Z949,Z949⟩,⟨Z1216,(R (R Z2804 u114 114) u126 126),Z1216,Z1216⟩⟩,⟨⟨(R Z347 u79 79),Z1606,Z3639,(R Z347 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u120 Z2040 120),Z4138,(R (R Z670 u79 79) u109 109)⟩,⟨Z1039,Z2435,Z1039,Z1039⟩,⟨Z1267,Z2947,Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1381,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u65 Z449 65),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3924,(R u65 Z449 65)⟩,⟨(R u15 Z782 15),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u82 Z1114 82),(R u51 Z2613 51),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1447,(R u62 Z3196 62),(R u65 Z226 65)⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1904 u97 97) u109 109),Z4032,(R u43 (R u15 Z530 15) 43)⟩,⟨(R Z825 u79 79),(R u43 Z2224 43),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2745,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z305 15),(R u62 Z1516 62),Z3317,(R u15 Z305 15)⟩,⟨Z618,Z1988,Z4070,Z618⟩,⟨(R (R Z966 u81 81) u115 115),Z2329,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R u120 Z1223 120),(R u63 (R u51 Z2824 51) 63),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z388,Z1646,Z3773,Z388⟩,⟨Z711,Z2044,Z711,Z711⟩,⟨Z1057,Z2462,Z1057,Z1057⟩,⟨Z1274,(R Z2961 u123 123),Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1286 u81 81),Z2994,(R u65 Z24 65)⟩,⟨Z401,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3896,Z401⟩,⟨Z721,Z2052,Z721,Z721⟩,⟨Z1069,Z2479,Z1069,Z1069⟩⟩,⟨⟨Z175,(R (R Z1393 u95 95) u123 123),(R u63 (R u62 Z3125 62) 63),Z175⟩,⟨Z489,(R u98 Z1836 98),Z3935,Z489⟩,⟨(R u15 Z787 15),(R u98 Z2151 98),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1129,Z2647,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z237 65),Z1478,(R u63 Z3234 63),(R u65 Z237 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1937 98),Z4041,(R (R Z561 u79 79) u107 107)⟩,⟨(R u82 Z907 82),Z2242,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1190,(R Z2750 u119 119),Z1190,Z1190⟩⟩,⟨⟨Z329,Z1534,Z3445,Z329⟩,⟨(R u15 Z632 15),(R Z2008 u119 119),Z4111,(R u15 Z632 15)⟩,⟨(R u82 Z1008 82),Z2370,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u120 Z1228 120),(R u120 Z2904 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1331 82),(R (R Z3017 u114 114) u126 126),Z88⟩,⟨Z405,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3906,Z405⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u120 Z2057 120),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1076,(R Z2486 u128 128),Z1076,Z1076⟩⟩,⟨⟨(R Z189 u66 66),Z1400,(R u63 Z3137 63),(R Z189 u66 66)⟩,⟨(R Z509 u66 66),(R u98 Z1840 98),Z3949,(R Z509 u66 66)⟩,⟨Z816,(R u98 Z2158 98),Z816,Z816⟩,⟨(R (R Z1154 u31 31) u151 151),Z2693,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z275,(R Z1494 u95 95),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z275⟩,⟨Z604,(R u98 Z1944 98),(R (R Z4055 u45 45) u109 109),Z604⟩,⟨(R u51 Z935 51),Z2266,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1213,(R u120 Z2782 120),Z1213,Z1213⟩⟩,⟨⟨Z336,(R Z1550 u126 126),Z3495,Z336⟩,⟨(R (R Z666 u79 79) u109 109),Z2026,(R (R Z4130 u45 45) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,(R (R Z2380 u109 109) u126 126),Z1023,Z1023⟩,⟨Z1262,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z3094 u59 59) u188 188),(R u65 Z125 65)⟩,⟨(R u65 Z443 65),(R u51 (R u43 Z1766 43) 51),Z3916,(R u65 Z443 65)⟩,⟨(R u15 Z779 15),(R (R Z2089 u33 33) u45 45),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u82 Z1108 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨Z194,Z1407,(R u127 Z3165 127),Z194⟩,⟨(R u43 (R u15 Z519 15) 43),Z1894,Z3959,(R u43 (R u15 Z519 15) 43)⟩,⟨Z821,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z821,Z821⟩,⟨Z1167,Z2734,Z1167,Z1167⟩⟩,⟨⟨(R Z296 u66 66),(R Z1499 u95 95),(R u63 Z3270 63),(R Z296 u66 66)⟩,⟨(R Z615 u92 92),Z1958,Z4063,(R Z615 u92 92)⟩,⟨Z951,(R Z2270 u107 107),Z951,Z951⟩,⟨(R u120 Z1217 120),(R u63 (R u51 Z2817 51) 63),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1629 u31 31) u160 160),Z3641,(R Z348 u79 79)⟩,⟨Z671,Z2041,Z4139,Z671⟩,⟨Z1051,(R (R Z2458 u47 47) u176 176),Z1051,Z1051⟩,⟨Z1268,Z2958,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1388 u92 92) u95 95),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u65 Z129 65)⟩,⟨(R u65 Z450 65),(R u98 Z1826 98),Z3925,(R u65 Z450 65)⟩,⟨(R u15 Z783 15),(R (R (R Z2116 u97 97) u107 107) u109 109),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u82 Z1115 82),(R (R (R u51 Z2615 51) u59 59) u179 179),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1453,(R (R u62 Z3199 62) u190 190),(R u65 Z227 65)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1905,Z4034,(R u43 (R u15 Z531 15) 43)⟩,⟨(R Z827 u79 79),(R u43 Z2228 43),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2746,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),Z1527,Z3318,(R u15 Z308 15)⟩,⟨(R u15 Z619 15),Z1989,Z4074,(R u15 Z619 15)⟩,⟨(R (R Z967 u81 81) u115 115),(R u62 Z2341 62),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R u120 Z1224 120),(R u63 Z2826 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z395,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3813,Z395⟩,⟨Z713,(R u120 Z2045 120),Z713,Z713⟩,⟨Z1058,Z2468,Z1058,Z1058⟩,⟨Z1277,(R Z2962 u123 123),Z1277,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),Z2995,(R u65 Z25 65)⟩,⟨Z402,(R u98 Z1735 98),Z3901,Z402⟩,⟨Z722,(R u120 Z2053 120),Z722,Z722⟩,⟨(R Z1070 u81 81),(R Z2482 u128 128),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z184,Z1395,(R u63 (R u62 Z3126 62) 63),Z184⟩,⟨Z491,(R u98 Z1837 98),Z3938,Z491⟩,⟨Z793,(R u98 Z2152 98),Z793,Z793⟩,⟨Z1139,(R u120 Z2690 120),Z1139,Z1139⟩⟩,⟨⟨(R u65 Z238 65),Z1480,(R u63 Z3238 63),(R u65 Z238 65)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1938 98),Z4045,(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 Z910 82),Z2261,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1210,(R Z2752 u119 119),Z1210,Z1210⟩⟩,⟨⟨Z330,Z1538,Z3449,Z330⟩,⟨(R Z643 u45 45),(R Z2009 u119 119),Z4112,(R Z643 u45 45)⟩,⟨(R u82 Z1009 82),(R (R Z2376 u109 109) u126 126),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1235,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1332 82),Z3071,(R u1 Z101 1)⟩,⟨(R u1 Z424 1),Z1746,(R (R Z3908 u45 45) u109 109),(R u1 Z424 1)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2059,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1089 18),(R Z2487 u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1401,(R u63 Z3139 63),(R Z190 u66 66)⟩,⟨(R Z510 u66 66),(R u98 Z1841 98),(R (R Z3951 u45 45) u109 109),(R Z510 u66 66)⟩,⟨Z817,(R u98 Z2160 98),Z817,Z817⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R Z2697 u114 114) u115 115),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z287,(R Z1495 u95 95),(R u63 (R u62 Z3265 62) 63),Z287⟩,⟨(R Z612 u92 92),(R u98 Z1948 98),Z4056,(R Z612 u92 92)⟩,⟨(R u51 Z937 51),Z2267,(R u51 Z937 51),(R u51 Z937 51)⟩,⟨Z1214,(R u120 Z2783 120),Z1214,Z1214⟩⟩,⟨⟨Z342,(R Z1551 u126 126),Z3613,Z342⟩,⟨(R (R Z667 u79 79) u109 109),Z2029,(R (R Z4131 u45 45) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1027,(R u127 Z2416 127),Z1027,Z1027⟩,⟨Z1264,Z2912,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z3111,(R u65 Z126 65)⟩,⟨(R u65 Z446 65),Z1779,Z3918,(R u65 Z446 65)⟩,⟨(R u15 Z780 15),Z2100,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u82 Z1109 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1412,(R (R Z3175 u109 109) u126 126),(R u1 Z205 1)⟩,⟨(R u43 Z522 43),(R (R Z1900 u97 97) u109 109),Z4017,(R u43 Z522 43)⟩,⟨Z822,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z822,Z822⟩,⟨(R (R Z1177 u95 95) u119 119),Z2735,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1500,(R u63 Z3271 63),(R Z298 u66 66)⟩,⟨(R Z616 u92 92),Z1977,Z4067,(R Z616 u92 92)⟩,⟨Z960,(R Z2271 u107 107),Z960,Z960⟩,⟨(R u120 Z1218 120),(R u63 Z2821 63),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R Z350 u79 79),(R (R Z1630 u31 31) u160 160),Z3706,(R Z350 u79 79)⟩,⟨Z700,Z2042,Z4159,Z700⟩,⟨Z1052,(R (R Z2459 u47 47) u176 176),Z1052,Z1052⟩,⟨Z1271,(R Z2959 u123 123),Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z3121 u92 92) u123 123),(R u65 Z130 65)⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),Z3928,(R u65 Z452 65)⟩,⟨(R u15 Z784 15),Z2117,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u82 Z1119 82),(R (R (R u51 Z2616 51) u59 59) u179 179),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1469 u31 31) u157 157),(R (R u62 Z3200 62) u190 190),(R u65 Z231 65)⟩,⟨Z541,(R u34 Z1922 34),Z4035,Z541⟩,⟨(R Z828 u79 79),(R u43 Z2229 43),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1182,(R Z2747 u119 119),Z1182,Z1182⟩⟩,⟨⟨(R u15 Z309 15),Z1528,Z3321,(R u15 Z309 15)⟩,⟨(R u15 Z620 15),Z1999,(R (R Z4104 u45 45) u109 109),(R u15 Z620 15)⟩,⟨(R u82 Z997 82),(R u62 Z2343 62),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1225,(R u120 Z2897 120),Z1225,Z1225⟩⟩,⟨⟨Z398,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3854,Z398⟩,⟨Z716,Z2046,Z716,Z716⟩,⟨Z1063,Z2470,Z1063,Z1063⟩,⟨Z1280,(R Z2964 u123 123),Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1322 82),Z3007,(R u65 Z28 65)⟩,⟨Z403,(R u98 Z1736 98),Z3902,Z403⟩,⟨Z723,(R u120 Z2054 120),Z723,Z723⟩,⟨(R Z1072 u81 81),(R Z2484 u128 128),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z185,Z1397,(R u63 (R u62 Z3128 62) 63),Z185⟩,⟨Z497,(R u98 Z1838 98),Z3945,Z497⟩,⟨Z814,(R u98 Z2154 98),Z814,Z814⟩,⟨(R (R Z1151 u31 31) u151 151),(R u120 Z2691 120),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1482,(R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u191 191),(R u65 Z239 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1942 98),Z4048,(R (R Z564 u79 79) u107 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2262,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,Z2753,Z1211,Z1211⟩⟩,⟨⟨Z332,Z1540,Z3488,Z332⟩,⟨Z650,(R Z2010 u119 119),(R (R Z4124 u45 45) u109 109),Z650⟩,⟨(R u82 Z1012 82),(R (R Z2378 u109 109) u126 126),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1248,(R (R u120 (R Z2907 u119 119) 120) u128 128),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1337 u92 92),(R (R Z3092 u59 59) u188 188),(R u65 Z116 65)⟩,⟨(R u65 Z434 65),(R u51 (R u43 Z1754 43) 51),Z3909,(R u65 Z434 65)⟩,⟨Z777,Z2064,Z777,Z777⟩,⟨(R u82 Z1103 82),Z2488,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1402,(R u127 Z3161 127),(R Z191 u66 66)⟩,⟨Z512,Z1881,Z3952,Z512⟩,⟨Z819,(R u98 Z2161 98),Z819,Z819⟩,⟨Z1156,Z2700,Z1156,Z1156⟩⟩,⟨⟨Z288,(R Z1496 u95 95),(R u63 (R u62 Z3267 62) 63),Z288⟩,⟨Z613,(R u98 Z1950 98),Z4060,Z613⟩,⟨Z948,Z2268,Z948,Z948⟩,⟨(R u120 Z1215 120),(R u120 Z2795 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z345,(R Z1552 u126 126),Z3632,Z345⟩,⟨(R (R Z668 u79 79) u109 109),Z2039,Z4136,(R (R Z668 u79 79) u109 109)⟩,⟨Z1038,(R (R (R Z2430 u79 79) u107 107) u109 109),Z1038,Z1038⟩,⟨Z1265,Z2945,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z3118 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R u65 Z447 65),(R (R (R Z1793 u97 97) u107 107) u115 115),Z3923,(R u65 Z447 65)⟩,⟨(R u15 Z781 15),(R (R (R Z2111 u97 97) u107 107) u109 109),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u82 Z1113 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1413,(R u62 Z3187 62),(R u65 Z225 65)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1903 u97 97) u109 109),(R (R Z4024 u45 45) u109 109),(R u43 (R u15 Z525 15) 43)⟩,⟨Z823,Z2223,Z823,Z823⟩,⟨(R (R Z1179 u95 95) u119 119),Z2736,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u62 Z1504 62),(R u63 Z3274 63),Z300⟩,⟨(R Z617 u92 92),(R (R Z1983 u47 47) u167 167),(R (R Z4069 u45 45) u109 109),(R Z617 u92 92)⟩,⟨(R (R Z965 u81 81) u115 115),(R Z2273 u107 107),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨Z1222,(R u63 (R u51 Z2823 51) 63),Z1222,Z1222⟩⟩,⟨⟨(R Z351 u79 79),(R (R Z1631 u31 31) u160 160),Z3756,(R Z351 u79 79)⟩,⟨Z701,(R u120 Z2043 120),Z4160,Z701⟩,⟨Z1053,(R (R Z2460 u47 47) u176 176),Z1053,Z1053⟩,⟨Z1273,(R Z2960 u123 123),Z1273,Z1273⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128),Z139⟩,⟨Z455,(R u98 Z1828 98),(R (R Z3930 u45 45) u109 109),Z455⟩,⟨(R u15 Z785 15),(R u98 Z2145 98),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨(R u82 Z1120 82),(R (R (R u51 Z2619 51) u59 59) u179 179),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1470 u31 31) u157 157),(R (R u62 Z3201 62) u190 190),(R u65 Z232 65)⟩,⟨Z546,(R u98 Z1932 98),Z4038,Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u43 Z2230 43),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1184,(R Z2748 u119 119),Z1184,Z1184⟩⟩,⟨⟨Z310,Z1529,Z3325,Z310⟩,⟨(R u15 Z621 15),(R Z2005 u119 119),Z4105,(R u15 Z621 15)⟩,⟨(R u82 Z999 82),(R u62 Z2345 62),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u120 Z1226 120),(R u120 Z2898 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z399,(R (R Z1656 u95 95) u128 128),Z3866,Z399⟩,⟨Z719,(R u120 Z2047 120),Z719,Z719⟩,⟨Z1064,Z2472,Z1064,Z1064⟩,⟨(R Z1282 u81 81),Z2965,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
