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
private def s2577878 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16644014200) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 14832738445) (lf 1007675)) (node (lf 3154239495) (lf 35737416622097) (lf 16443416725) (lf 3252619)) (node (lf 3691175943) (lf 100617260679318) (lf 1013431976714764496) (lf 12886237248)) (node (lf 2214830105) (lf 581699) (lf 15839592624) (lf 15369502784))) (node (node (lf 11208302727) (lf 129204361732267) (lf 113813078204559) (lf 70376932425838)) (node (lf 97316511015053) (lf 12953460905) (lf 66526963769417) (lf 9664503824)) (node (lf 119307280490633) (lf 1531963) (lf 1941733) (lf 1335420)) (node (lf 88521223381137) (lf 1876173) (lf 1126034063570518194) (lf 15705071722))) (node (node (lf 900812294652559497) (lf 12684992683) (lf 123709085573321) (lf 3293461)) (node (lf 7674638256168252833928) (lf 102816485367955) (lf 67076383981594) (lf 123155503644696)) (node (lf 102814874558611) (lf 1126002723126591642) (lf 61030211084363) (lf 102266795671606)) (node (lf 811043) (lf 15638012103) (lf 8121147495) (lf 1876054))) (node (node (lf 86321394720907) (lf 495422350444281870) (lf 133604958691475) (lf 3293509)) (node (lf 10182981059645553156114) (lf 16443154611) (lf 15101321423) (lf 10469687324)) (node (lf 121508719763613) (lf 106115557073053) (lf 13429720636300764741676) (lf 13087752250)) (node (lf 1368103) (lf 927853687049044106) (lf 136905574121688) (lf 15705350250)))) (node (node (node (lf 1597575) (lf 15637749897) (lf 61028331806795) (lf 138004951548090)) (node (lf 96216999387271) (lf 97318524526737) (lf 65426781003799) (lf 85771570872336)) (node (lf 100615582834823) (lf 31339772813337) (lf 1013430876934635680) (lf 1335382)) (node (lf 2214797329) (lf 1630403) (lf 1990771) (lf 136352327729216))) (node (node (lf 11208417415) (lf 129205167055019) (lf 936862535504150670) (lf 8658067553)) (node (lf 114909770817679) (lf 1466419) (lf 136903762026649) (lf 133050571571216)) (node (lf 972861642219094152) (lf 549471593488007194) (lf 4353927054535982596134) (lf 11677491246)) (node (lf 123705863938193) (lf 56630687948871) (lf 2007157) (lf 1015875))) (node (node (lf 5033385995) (lf 11879686285) (lf 123709085573265) (lf 3309861)) (node (lf 5570453523) (lf 133603213631667) (lf 6510321749) (lf 133051108442136)) (node (lf 102265051635850) (lf 68723570860061) (lf 130307900334251) (lf 113261912113206)) (node (lf 1859747) (lf 14027399305) (lf 7986896983) (lf 16643981398))) (node (node (lf 95118293082253) (lf 97318524510351) (lf 7852433491) (lf 3342667)) (node (lf 99516339658901) (lf 1098981675319574676) (lf 576514084792107040) (lf 10469818396)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1067481769849749676) (lf 12483076154)) (node (lf 56628540137479) (lf 7315497035) (lf 16712007896) (lf 16644874360)))) (node (node (node (lf 1335443) (lf 58827026571307) (lf 495439944778072078) (lf 4722929499900524331068)) (node (lf 113811198697607) (lf 11879702697) (lf 531472590289027094) (lf 100065222246416)) (node (lf 100065692762246) (lf 31339772715033) (lf 1053967672365564066) (lf 1335398)) (node (lf 6509830161) (lf 11953940565911115726914) (lf 4501537042520552914994) (lf 704579))) (node (node (lf 84122371432583) (lf 8633913991695816810658) (lf 1712209) (lf 8657838145)) (node (lf 114909770817673) (lf 63225878470707) (lf 136903761928345) (lf 10939990040)) (node (lf 1946378259) (lf 138001394393259) (lf 13282196222757233557544) (lf 123156980039726)) (node (lf 123708011454617) (lf 113263121064130) (lf 136905641320661) (lf 15369617486))) (node (node (lf 13624254603) (lf 15906218125) (lf 14027432081) (lf 3277107)) (node (lf 10403111059) (lf 8929043885775664726162) (lf 8389369885) (lf 10940022812)) (node (lf 88521223397525) (lf 68723839311917) (lf 129207851638955) (lf 15369420854)) (node (lf 1482915) (lf 8560262142083443769480) (lf 7986667575) (lf 15033221216))) (node (node (lf 918828892453707914) (lf 96768768688294) (lf 14832804051) (lf 3342691)) (node (lf 954862087519248530) (lf 531455546046693414) (lf 123710025212113) (lf 10469998620)) (node (lf 8117414155484147122316) (lf 576496490458251296) (lf 7449927759) (lf 133053390143546)) (node (lf 100617059360903) (lf 14027432139) (lf 8389615723) (lf 16241279078)))) (node (node (node (lf 2617319431) (lf 58827831861259) (lf 114912858300559) (lf 1056879)) (node (lf 927837190414786694) (lf 106114751766673) (lf 66526963769431) (lf 13087408144)) (node (lf 88520954929301) (lf 35737953443865) (lf 893029) (lf 16241680498)) (node (lf 53330676293661) (lf 1679561) (lf 134706483716275) (lf 1876163))) (node (node (lf 110512261177481) (lf 3288703019) (lf 12396576851988690042896) (lf 3326211)) (node (lf 7674566190327676371080) (lf 92487031319405306755432466) (lf 8255152155) (lf 105563317338136)) (node (lf 3959660571) (lf 846779546229620890) (lf 136904835670185) (lf 128654538260526)) (node (lf 1008911880453062800) (lf 5973352521) (lf 1117027414004498612) (lf 136353267253326))) (node (node (lf 11476885643) (lf 61026184060967) (lf 15101206673) (lf 3350935)) (node (lf 14161240211) (lf 7852204085) (lf 123160135106764) (lf 105563585773596)) (node (lf 121506572230805) (lf 106115557187741) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 1482925) (lf 129206509478091) (lf 4722911483303528562744) (lf 15033401440))) (node (node (lf 3154255887) (lf 1450033) (lf 16443449557) (lf 3309933)) (node (lf 3691192343) (lf 100617327796375) (lf 123710025113761) (lf 12215148598)) (node (lf 2147696654) (lf 12953551024) (lf 15906709681) (lf 113262583201856)) (node (lf 1384489) (lf 14832771277) (lf 1007731) (lf 136355146301546))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 15906480269) (lf 16846315755)) (node (lf 5301985295) (lf 35737416605713) (lf 9003002018649834406036) (lf 3187075)) (node (lf 5838659591) (lf 12282282134) (lf 1013431976714764448) (lf 1597603)) (node (lf 2214830097) (lf 614467) (lf 129757943038128) (lf 12885737536))) (node (node (lf 10134610055) (lf 102815948431499) (lf 122609439694991) (lf 2056415)) (node (lf 114908697059469) (lf 11879653521) (lf 66526963769369) (lf 15369109520)) (node (lf 720660063086346376) (lf 549472143847866410) (lf 2007269) (lf 100067235512366)) (node (lf 106113677893785) (lf 1876181) (lf 1126034063570387122) (lf 16241942642))) (node (node (lf 1138699) (lf 11611234445) (lf 14027448521) (lf 3178789)) (node (lf 3422724115) (lf 133603213615283) (lf 67076383916058) (lf 15369175064)) (node (lf 102814874558603) (lf 1548349) (lf 59930564976683) (lf 105565330604086)) (node (lf 1368227) (lf 13490512009) (lf 8121147479) (lf 835670))) (node (node (lf 95117487743115) (lf 495422350444249102) (lf 116562394103954) (lf 3342661)) (node (lf 86321931657363) (lf 12685058197) (lf 15034212558) (lf 123155772080156)) (node (lf 103914386137229) (lf 864795044787683500) (lf 15906726093) (lf 113262180548666)) (node (lf 30239724216359) (lf 1053954476615417994) (lf 16712106216) (lf 16241279077)))) (node (node (node (lf 1204363) (lf 1044931881915957384) (lf 61028331806735) (lf 4722929499901061333084)) (node (lf 113809185431687) (lf 11879702701) (lf 531473140380483654) (lf 9663963152)) (node (lf 83573018345606) (lf 35737953558569) (lf 1859683) (lf 15033720928)) (node (lf 4362346521) (lf 1663171) (lf 67627817787443) (lf 12885917760))) (node (node (lf 13355901063) (lf 129204361715851) (lf 999913480378728590) (lf 8658067521)) (node (lf 114910844559503) (lf 32439284441139) (lf 136904298930377) (lf 136349106503696)) (node (lf 972865490711134344) (lf 103916399648939) (lf 4353927054535982366758) (lf 13087653934)) (node (lf 123708011454621) (lf 56630687883271) (lf 68727597867123) (lf 1597564))) (node (node (lf 5033517067) (lf 15906250925) (lf 14027448465) (lf 3326245)) (node (lf 10134659219) (lf 133602945163411) (lf 6510321741) (lf 136349643374616)) (node (lf 102264984453258) (lf 35738221977629) (lf 138004616011979) (lf 12214517814)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 7986896951) (lf 1015894))) (node (node (lf 112710479126669) (lf 97318524477583) (lf 7852466261) (lf 3211601)) (node (lf 117108525703317) (lf 1499191) (lf 576514084792041504) (lf 128653330300956)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 7449960551) (lf 15369453626)) (node (lf 100617059377319) (lf 6241787981) (lf 136905574121688) (lf 1015909)))) (node (node (node (lf 1597587) (lf 32438747488267) (lf 495439944778039310) (lf 4612235521360850026556)) (node (lf 783705509597364358) (lf 106114751783057) (lf 1777753) (lf 102264245534736)) (node (lf 1253401) (lf 66524279136281) (lf 1089996469384528034) (lf 15704342563)) (node (lf 6510092321) (lf 1646787) (lf 4501537041969656250418) (lf 1597526))) (node (node (lf 92919001325703) (lf 8633859947400709554314) (lf 53331750412305) (lf 3162371)) (node (lf 114910844559497) (lf 63225610002451) (lf 1117015867454554312) (lf 95667712540696)) (node (lf 1946378251) (lf 102816351084699) (lf 16712016073) (lf 11677769774)) (node (lf 123708011454609) (lf 109964519030918) (lf 136905641320629) (lf 13825261646))) (node (node (lf 10403045515) (lf 8707709976289488486540) (lf 15101206729) (lf 3309875)) (node (lf 12013723795) (lf 8929061900174174208146) (lf 68725987057693) (lf 95667980976156)) (node (lf 103914654638235) (lf 68723839311901) (lf 138004481532075) (lf 12214648886)) (node (lf 1417385) (lf 1663051) (lf 2039929) (lf 128657893703776))) (node (node (lf 1171471) (lf 96768768688270) (lf 16443416787) (lf 3211625)) (node (lf 1237015) (lf 531455546046693398) (lf 123710025212065) (lf 11677319203)) (node (lf 8117414157133615890572) (lf 576496490189815840) (lf 7449927727) (lf 136351925076026)) (node (lf 819750800968704162) (lf 14832738507) (lf 1024123) (lf 16643981414)))) (node (node (node (lf 4764917767) (lf 90068884478223274941366282) (lf 122609573945543) (lf 1007735)) (node (lf 927837190347636870) (lf 12953460909) (lf 53332287348761) (lf 113259361976336)) (node (lf 84122774184073) (lf 66524816023593) (lf 958565) (lf 16643981347)) (node (lf 35736342700049) (lf 1745097) (lf 134706483585203) (lf 835651))) (node (node (lf 900803498022609030) (lf 7315267629) (lf 123709085573325) (lf 3350935)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 8255070235) (lf 13087473688)) (node (lf 221203) (lf 1126003273486450858) (lf 1117020815994978472) (lf 133052584837166)) (node (lf 1008911880453030032) (lf 7047028745) (lf 1103514964915290292) (lf 13825441870))) (node (node (lf 13624369291) (lf 61026184060943) (lf 8265082710607389065360) (lf 3178821)) (node (lf 14161436819) (lf 7852236853) (lf 123160135106716) (lf 10469531676)) (node (lf 121506572230797) (lf 103916399665309) (lf 1126029664986939562) (lf 12214829110)) (node (lf 1876141) (lf 113813212455051) (lf 4722911483303528431672) (lf 835685))) (node (node (lf 5301739535) (lf 35737416622125) (lf 14564368533) (lf 3285391)) (node (lf 5838675991) (lf 100617260679318) (lf 123709890961617) (lf 12482723875)) (node (lf 2147663886) (lf 12953551008) (lf 15906513073) (lf 12885606464)) (node (lf 3825541159) (lf 15906513101) (lf 8255332411) (lf 15704490090))))) (node (node (node (node (lf 1204359) (lf 11879653513) (lf 8707854109071898132620) (lf 16846315707)) (node (lf 96216999387275) (lf 35737416572945) (lf 65426915254355) (lf 3219847)) (node (lf 5838921751) (lf 100617260679318) (lf 1013431976714698912) (lf 13825761358)) (node (lf 4362346525) (lf 680003) (lf 15839396016) (lf 128655746220096))) (node (node (lf 11208351879) (lf 129205167038635) (lf 999913480378728646) (lf 2048222)) (node (lf 114908697059465) (lf 12953460881) (lf 136904298930389) (lf 9664512016)) (node (lf 7969714099905612644488) (lf 549472143847866394) (lf 61029808365639) (lf 102266258800686)) (node (lf 123705863938201) (lf 1026937276964864194) (lf 1099011914909499570) (lf 16643981379))) (node (node (lf 5033287691) (lf 15906218155) (lf 114912858284177) (lf 3195173)) (node (lf 3422740499) (lf 133602810945683) (lf 67075712827418) (lf 10201382936)) (node (lf 85772310036618) (lf 35738222026781) (lf 4501501009324950503466) (lf 12214362166)) (node (lf 1400995) (lf 14564335817) (lf 8121147447) (lf 15704342614))) (node (node (lf 112709673787531) (lf 495421800352890894) (lf 133055068520594) (lf 3162439)) (node (lf 99516339626131) (lf 16443220149) (lf 1843297) (lf 10469810204)) (node (lf 121506572181645) (lf 864795044787683484) (lf 15906726061) (lf 12482953274)) (node (lf 30239724199943) (lf 1053955576127045770) (lf 16712106200) (lf 16242221170)))) (node (node (node (lf 1335435) (lf 1400875) (lf 61028197523471) (lf 4722929499901061333052)) (node (lf 113811198713999) (lf 106114751783081) (lf 531473140380483606) (lf 10939924496)) (node (lf 100065759912082) (lf 35737953558553) (lf 63229100089443) (lf 1876131)) (node (lf 6509830169) (lf 1728707) (lf 64329148424243) (lf 13825065027))) (node (node (lf 13356032135) (lf 129205167022219) (lf 999913480378695822) (lf 8658034785)) (node (lf 97316510998665) (lf 63225610018867) (lf 123709622395033) (lf 9664692240)) (node (lf 972865490711117960) (lf 103916399648923) (lf 4353927053985891008550) (lf 113261375242286)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 112434528969722038816768052) (lf 13825130574))) (node (node (lf 10403029131) (lf 12684992653) (lf 15101206733) (lf 3244331)) (node (lf 10403094675) (lf 133603213598867) (lf 8389402717) (lf 10201563160)) (node (lf 1286173) (lf 68723839311925) (lf 138004616011947) (lf 123157516910646)) (node (lf 1384611) (lf 14564270217) (lf 7986798679) (lf 15033213024))) (node (node (lf 112711552966797) (lf 96218744414351) (lf 7852433429) (lf 3318163)) (node (lf 117110136348821) (lf 31339772796951) (lf 576514084523606048) (lf 133051376877596)) (node (lf 8117414157133615939732) (lf 1581121) (lf 7449960527) (lf 12483084346)) (node (lf 96218610196615) (lf 7315529805) (lf 2056315) (lf 1876092)))) (node (node (node (lf 873787397950750854) (lf 58827831894059) (lf 495439394686681102) (lf 1056891)) (node (lf 927820697673220230) (lf 12953460911) (lf 53332287348821) (lf 105562780467216)) (node (lf 3246879176145877778452) (lf 35737953542169) (lf 827491) (lf 15704809578)) (node (lf 35736342732825) (lf 1679555) (lf 138005152948403) (lf 15033172035))) (node (node (lf 92919001391241) (lf 8633913990596238000266) (lf 53331750395921) (lf 3187075)) (node (lf 114910844690577) (lf 92484965266054652776169490) (lf 1008925627771322520) (lf 100065759117336)) (node (lf 3959660571) (lf 138001260109995) (lf 16712016041) (lf 15369355310)) (node (lf 864779649611399312) (lf 113263053914246) (lf 134706483601589) (lf 128656685744206))) (node (node (lf 11476787339) (lf 1433647) (lf 123709085524113) (lf 3326259)) (node (lf 14161207443) (lf 3825639475) (lf 123709890928797) (lf 100066027552796)) (node (lf 121506840682651) (lf 106115557187765) (lf 1126029664987136202) (lf 128655075131446)) (node (lf 1482921) (lf 7181295691) (lf 66528440393785) (lf 133055940280416))) (node (node (lf 1140973579) (lf 96768768655502) (lf 14295916693) (lf 3342697)) (node (lf 1677910035) (lf 531455546046595094) (lf 123710025179345) (lf 11678277678)) (node (lf 17593931055118) (lf 106115557105825) (lf 7449731119) (lf 12483264570)) (node (lf 783718705347707014) (lf 15906480331) (lf 8389615675) (lf 1015910)))) (node (node (node (lf 9597689991) (lf 102816082665643) (lf 122609573945487) (lf 1007727)) (node (lf 1187857) (lf 11879686289) (lf 66526426882073) (lf 9664380944)) (node (lf 119307817394327) (lf 66524816023577) (lf 1876195) (lf 16644333688)) (node (lf 53330676293657) (lf 1876169) (lf 133605898215603) (lf 1597542))) (node (node (lf 900812294115631238) (lf 7315365933) (lf 14027448525) (lf 3178773)) (node (lf 7674638256168252850316) (lf 100617462112403) (lf 8255004699) (lf 113259898847256)) (node (lf 221195) (lf 1126003273486450842) (lf 1925227) (lf 136351119769646)) (node (lf 352291) (lf 14027399367) (lf 1117027413064843444) (lf 15033172054))) (node (node (lf 13624500363) (lf 61026049810447) (lf 1728595) (lf 3195205)) (node (lf 7748434236364146507923) (lf 12685058227) (lf 123160135041180) (lf 13087506460)) (node (lf 121506840682645) (lf 103916399599773) (lf 1126029114627145898) (lf 105565599039546)) (node (lf 1876149) (lf 129206375243915) (lf 4722911483302723125304) (lf 1876070))) (node (node (lf 43433863553039) (lf 35737416622121) (lf 16443482325) (lf 3309941)) (node (lf 47832447000599) (lf 12282380454) (lf 123709890961569) (lf 12483584058)) (node (lf 1745010702) (lf 106115489988768) (lf 15638077617) (lf 123158187999296)) (node (lf 7046897705) (lf 14027432077) (lf 1007723) (lf 136355683172466))))) (node (node (node (node (lf 1335431) (lf 15637815465) (lf 1695823) (lf 16846250171)) (node (lf 113809185431691) (lf 106114751783085) (lf 65426915254295) (lf 83572547584016)) (node (lf 100615582834835) (lf 35737953558581) (lf 1013431976446263456) (lf 704547)) (node (lf 6509830173) (lf 811075) (lf 15570960560) (lf 133053792796736))) (node (node (lf 13355835527) (lf 102816082649227) (lf 8191291231262545068174) (lf 8658067577)) (node (lf 97317584773263) (lf 7084346957107568115856) (lf 123709622493337) (lf 128652524994576)) (node (lf 972865490711134356) (lf 549472143847800858) (lf 4353927054535982596166) (lf 105564793733166)) (node (lf 106113677893777) (lf 1630279) (lf 1126033512673722546) (lf 16644595832))) (node (node (lf 2885902347) (lf 12685025453) (lf 15101206735) (lf 3227941)) (node (lf 3422773267) (lf 102816619585683) (lf 1810525) (lf 128653061865496)) (node (lf 102265051635858) (lf 68723839311931) (lf 4501501008774590709802) (lf 13087719478)) (node (lf 1466531) (lf 15638077641) (lf 7986896999) (lf 16241279062))) (node (node (lf 112710479093899) (lf 97318524510375) (lf 5973385299) (lf 3162443)) (node (lf 117110136283283) (lf 16443154581) (lf 576514084792107088) (lf 15369207836)) (node (lf 121508719730837) (lf 864795044787617948) (lf 15906480301) (lf 123157785346106)) (node (lf 56628540203047) (lf 5436448843) (lf 136905574121688) (lf 16643981413)))) (node (node (node (lf 1597579) (lf 32438747504683) (lf 495439944778072134) (lf 4722929499901061201980)) (node (lf 113811198697611) (lf 97318524493969) (lf 531473140380385302) (lf 95667175669776)) (node (lf 100065759912070) (lf 66524816023607) (lf 106994141370980030466244642) (lf 835619)) (node (lf 4362346513) (lf 1859779) (lf 4501537042520553046066) (lf 13826023502))) (node (node (lf 7305658333200028598407) (lf 6862972516324592599178) (lf 999912930287337614) (lf 8658034753)) (node (lf 114910844559501) (lf 32439284424723) (lf 136904298930329) (lf 85772107743256)) (node (lf 1269787) (lf 138001394393267) (lf 1908841) (lf 11677646894)) (node (lf 123705863905425) (lf 113812943986823) (lf 112434676543674628493180980) (lf 123159127523406))) (node (node (lf 11476770955) (lf 15906349229) (lf 123709085556881) (lf 3162419)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 6510321693) (lf 10469269532)) (node (lf 3394471143134332141588) (lf 35738221912093) (lf 130307900137643) (lf 12214640694)) (node (lf 1417379) (lf 15638012041) (lf 7986798647) (lf 15369764960))) (node (node (lf 918828891648401546) (lf 792729753094504590) (lf 14564368595) (lf 3260771)) (node (lf 954862087250813074) (lf 65424767508503) (lf 123710025212121) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 576496490458316832) (lf 7449960495) (lf 128655343566906)) (node (lf 100616656707719) (lf 7315628109) (lf 8389615731) (lf 15704342630)))) (node (node (node (lf 1105927) (lf 58827026554891) (lf 122609573945547) (lf 1056887)) (node (lf 927837190414786698) (lf 11879702673) (lf 53332287348809) (lf 9664225296)) (node (lf 3246879176145877778440) (lf 66524816023605) (lf 860261) (lf 16241279011)) (node (lf 35736342732817) (lf 1745091) (lf 134706483716307) (lf 15033983072))) (node (node (lf 110511187435657) (lf 8633913991695749628042) (lf 53331750363153) (lf 3293443)) (node (lf 6493974569610265067656) (lf 92487031301390908245950482) (lf 1117012018828214424) (lf 102264782405656)) (node (lf 237595) (lf 138001260044443) (lf 15638012073) (lf 11677777966)) (node (lf 1008894837687255184) (lf 7047028807) (lf 136905641074869) (lf 133054732320846))) (node (node (lf 13624270987) (lf 26941189349391) (lf 14027399313) (lf 3211577)) (node (lf 12013756563) (lf 7852171315) (lf 123709890863261) (lf 102265050841116)) (node (lf 103914386186389) (lf 106115557187757) (lf 1126029664987136170) (lf 133053121708086)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 4722911483303528562776) (lf 136354475212896))) (node (node (lf 1140973575) (lf 96218677297294) (lf 14832836821) (lf 3244397)) (node (lf 1677910023) (lf 531454995955236886) (lf 123710025179297) (lf 12214255651)) (node (lf 2147696662) (lf 106115489988768) (lf 15906709713) (lf 13087801408)) (node (lf 819747502366670982) (lf 13758980237) (lf 8255332459) (lf 133056611369066)))) (node (node (node (lf 10134560903) (lf 96218878664843) (lf 122609439695047) (lf 974959)) (node (lf 79724190736521) (lf 106114751733905) (lf 66526963769429) (lf 123154966773776)) (node (lf 119307817394325) (lf 94300641405253634983526424) (lf 1908965) (lf 1015843)) (node (lf 53330676293649) (lf 1745101) (lf 1126034063570518226) (lf 15704342595))) (node (node (lf 900812294652502150) (lf 11879686315) (lf 114912858316945) (lf 3277077)) (node (lf 7674638256168252850312) (lf 133602945179827) (lf 67076383981642) (lf 10201251864)) (node (lf 483355) (lf 1126003273486385306) (lf 61030211084387) (lf 11677958190)) (node (lf 417827) (lf 14564270279) (lf 8121147507) (lf 827478))) (node (node (lf 7453250302387237781643) (lf 495422350444281894) (lf 7718232147) (lf 3260741)) (node (lf 1220629) (lf 12148170901) (lf 121510263619740) (lf 113260167282716)) (node (lf 103914654638221) (lf 106115557138589) (lf 1941613) (lf 12482797626)) (node (lf 1026919682631073954) (lf 129206509461643) (lf 136905641238745) (lf 15704342629))) (node (node (lf 3154239499) (lf 26941189333009) (lf 14832803989) (lf 3342709)) (node (lf 5838659603) (lf 12282380438) (lf 123709622460577) (lf 12885426211)) (node (lf 1318945) (lf 12953452704) (lf 15839592656) (lf 12885729344)) (node (lf 11879653543) (lf 15906611405) (lf 8255266875) (lf 16241361010))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa401c3c50749 0x982402c42f077a 0x79c296480780f2 0x202e25186c49013) (w 0x64c406c13f02ed 0x154049480f8ee6 0x204e21f842a9023 0x202e3f9880b0fa1)) (q (w 0x13b240ac13f0ecd 0x4fc3b648178326 0x206e30086209033 0x155240ec0790d49) (w 0x200a40fc38b071e 0x208e216882187e2 0x209621f84450749 0x97a413c22904ed))) (q (q (w 0x7c4181482983ce 0x13b2416c1091057 0x414406482f8862 0xbfa419c1931063) (w 0x3cc17f4835820e 0x20e629785d6906f 0x20ee2e085c30f85 0x20ec3f985cd0f91)) (q (w 0x20fe09f8178907b 0x17443ac48418326 0x17143a548438b86 0x10ba422c8430f92) (w 0x85413048239046 0x64c0c7869e908f 0x71c16680149093 0x193e341864e9097)))) (q (q (q (w 0x21360e582b70c86 0xfa427c3c10a75 0x15c2ad48518042 0x884145856504e6) (w 0x64c1a3836e90a7 0x6943be48558c52 0x111c2bf48578346 0x216e14a837e90b3)) (q (w 0x5242ec4470a0d 0x17aa42fc7930e12 0x147c29187e9095e 0x218e150837e90c3) (w 0x1dd2432c4530a0d 0x17cc3d548678be6 0x21ae31587d890d3 0x21b639087ab0029))) (q (q (w 0x1c063bb87010029 0x1c2e38587970029 0x1bf63b086fd0029 0xdec1bf824706d1) (w 0x524005814690df 0x52621d83a4828f 0xc92386c70d0029 0x170c40048718552)) (q (w 0x17143a448738f96 0x34408848758f72 0x1dec2e8874290ef 0x1d1c37c801490f3) (w 0x21ee143837c8df3 0x1dec3a5830f0f91 0x21fe2e8875a90fb 0x1d343a584990eb1))))) (q (q (q (q (w 0x220e10181de9103 0x1d343be830f0fad 0x195c3428644910b 0x170c3eb48878396) (w 0xa340ef48898f7a 0x1f04384872f06aa 0x183a445c2470eca 0x1c240ef488d8bde)) (q (w 0x196c1c847098f82 0x1fb439081de911f 0x1d942e187728e43 0x224e25788449123) (w 0x18ee0e5863b0c95 0xd5c1bc823f0675 0x148c2d988828c97 0x220e0e185e50bd2))) (q (q (w 0x225628e85230b41 0x225e19e80590675 0x226639882270e15 0x156a44dc22904e1) (w 0x1e1a44ec6070452 0xde244fc77b0b92 0x138431248a1852a 0x18ac31387889147)) (q (w 0x229e22387ba914b 0x1f5a454c2950e7d 0x1e22455c6290c4e 0x1f5a456c77d0c5a) (w 0x22b645686310c5e 0x17a4172820703bd 0xdf2457c2470bca 0x71c17e48b18536)))) (q (q (q (w 0x12bc43088af0386 0x6c41bd837f0ba6 0x11fc0b380f090c3 0x15c049416785c6) (w 0xeca457c42d084a 0xfcc1d248b38712 0x22d628284250716 0x1dba45bc2dd05f9)) (q (w 0x22d245cc5fd0c02 0x32c0b348b58876 0x1fa42e187c09177 0x23c1d9842c917b) (w 0x230622f87f0917f 0x230e1a383450de1 0x1de2462c5ef0c41 0xc7a463c7270aea))) (q (q (w 0x1cac00a4887910e 0x123c3bd48c98dea 0x1eb42b887c29197 0x1e3c3828014919b) (w 0x233e28687d28e0b 0x1b8a468c2df01e1 0x148c2cf48d3826e 0x89c13948d58a3a)) (q (w 0x15fa46cc08f11af 0x70c0fa48db8ace 0x2376101858683eb 0x16142c083c70a75) (w 0xb842ca82d291bf 0x7ac146827491c3 0x17342e387c691c7 0x239e09a86e891cb)))))) (q (q (q (q (q (w 0xaec19d48e98eda 0x147c29185e291d7 0x41c16382fe91db 0xf141e5858691df) (w 0x1cbc24c873c91e3 0x1cc42b787d291e7 0x1b8c26887d891eb 0x904127855a91ef)) (q (w 0x23ee07e82f491f3 0xdba47ec5ab0bb5 0x85419348ff86a6 0xcf43b349018692) (w 0x241624e85da9207 0x2da483c2b10649 0x176a484c04f00aa 0x14842b4490b8946))) (q (q (w 0x243e10a8264921b 0x432186830c65 0x84410b89118396 0x244e29785d8842f) (w 0x223248ac3cd0079 0x18cc00049178692 0xef445946358c6a 0x242e189890a877b)) (q (w 0xc8a48cc02b0859 0xef4215491b8562 0x83419343bd885e 0xc3447d491d84e6) (w 0x247e11f823491f7 0xdba490c17f06dd 0x9e41b8492390fa 0x249e15482f2924b)))) (q (q (q (w 0x1b2a494c34306dd 0x7ca495c30d061e 0xda41bc41f38386 0x24b60e981d50542) (w 0x24be3b982150e79 0x992498c4430749 0x1474289493383ce 0x16c2ae45138392)) (q (w 0x15c2ae493580b2 0xc3c1b9493780aa 0x24ee1a2836e9273 0x98a49ec22904e5) (w 0x3e4179493f83ce 0x90412382729283 0x25160ff82729287 0x199a4a3c34306e1))) (q (q (w 0x16ac3dd46678d06 0x252e22385009293 0xcf24a6c52f0bb9 0xf0410549299252) (w 0xaa417f494f8786 0x254e189878892a3 0xe924aac3490db1 0xb4213495788ee)) (q (w 0x81c29d4427804a 0xe924acc57f0b0a 0x157c305495b8956 0x257e0f3852892bb) (w 0x17a24b0c2b10b21 0x11040a44963840e 0x259622384248293 0x1ac635d86b10029))))) (q (q (q (q (w 0xabe15582af1221 0xe920e6c1cd0029 0xb24182491188a6 0x141c1fc850292cf) (w 0x25a61cc839f096e 0xcfa4b5c2c90681 0x91c1bd496d86ae 0x16a4307496f86fe)) (q (w 0x14141e2850292e3 0x25d60f382f692e7 0xeca4bbc1390dc1 0x1474288494f929e) (w 0x75c01c83a48a23 0x18a4318878a8073 0x136c1cf84dc92f3 0x137602d842e89b7))) (q (q (w 0x167a4bdc2c905fd 0xd141b8497d88fa 0x1c8c03c869092ff 0x260e09781769303) (w 0x5da485c5c51215 0xb242d3498581f6 0xaf417f49878c0a 0x262e1a383249313)) (q (w 0x26360d9844f0a09 0x18824c7c5bf0c41 0x117c26049918c52 0x26124cac6011327) (w 0x18ac47f4997826a 0x2666317836e91ff 0x16022b4c3ff0ad1 0x13844b2499b8542)))) (q (q (q (w 0x267624384e892cb 0x68c1bd499f8c2e 0x268e09f84c29343 0x19ac00080770871) (w 0x197434186850c66 0xf9c02283910cb6 0x129c1d240458816 0x12944ad440b895a)) (q (w 0x18ce22689108873 0x17f41ea81370985 0x15fc12585688cb7 0xf542a3465d8b0e) (w 0xb84172833a8a8f 0x244603d81788cd7 0x18924adc13502ed 0x60c35749a58c0a))) (q (q (w 0x7401f49a78d0e 0x130a4d4c0c1017a 0x9da4d5c5f3099a 0x944574945928a) (w 0x14c21549ad885a 0x64c0bc49af80b6 0x26ce2ba86209363 0xf5c31c86590cd1)) (q (w 0x170431046698002 0x26de16485a0936b 0x167c2d382e10b79 0x26ee152837e9373) (w 0x26f6347807b0829 0x5ea4dfc13702ed 0x189c39f49c180f6 0x2716082848e9387))))))) (q (q (q (q (q (q (w 0x13a44e3c4cd0e7d 0x1cfa4e5c18d1393 0x6344c249cd8c52 0x1a3c4dd8726939f) (w 0x27460bf81910326 0x5da4e9c4cf09d1 0x17cc39f49d5820a 0x8b44b549d78c42)) (q (w 0x128c27449d98c06 0x277626684e893b7 0x13b24efc29f06fd 0x7fc0fa49e18866) (w 0x27964e6873093c7 0x1cf42d885e50872 0x17cc31049e79386 0x27ae266860a93d3))) (q (q (w 0x279a4f6c4d309d1 0x279e1cf872b0e6a 0x18824f7c0d105fd 0x27ce39b89f18ae2) (w 0x12a439889cb0d65 0x16c42f284930872 0x272e1cf872b0e6a 0x27224fac1ef0605)) (q (w 0xd644d049c993a2 0x1cc447989c893ef 0x17044eb49c989c2 0x198e331839093af) (w 0x275a4fcc5f50c41 0x1cf44e4872d0ae2 0x27264f387371396 0x27244e5c6030c49)))) (q (q (q (w 0x275e0c884ec9393 0x149a4f3c22d1095 0xec10549fb8a16 0x82e1d4840e8077) (w 0xc924fec31305e5 0x1b4c4ffc3490272 0x280e09f898a9403 0x281621580270849)) (q (w 0x10ba503c43109cd 0x111c5024a098056 0x28360d8837a9417 0x283e2128a050765) (w 0x2846016802b0605 0x18821d9c3b30851 0xa40fa4a138b9a 0x123a50ac2fd05fe))) (q (q (w 0x124c25786b301f6 0x28662b183a4942f 0x272639a872b1392 0x122a50dc13f0981) (w 0xfec2804a1d8752 0x15ec1bf4a1f87fe 0x288e47984e89443 0xbfa512c5e50e79)) (q (w 0x4fc1934a2781aa 0x28ae012842c9453 0x1302516c4cd097d 0x4fc1944a2f825e) (w 0x28c607c81768653 0x524519c3d9141d 0x42417f4a35874a 0x16cc15f85a2946f))))) (q (q (q (q (w 0x198633083909473 0x13a251dc5b30b45 0x124c2f24a3d831a 0x16cc520c4e9147f) (w 0x8fc0ef89d11487 0x156c2bf85850a6a 0x18a430183d9087a 0x1cac1d2873f099a)) (q (w 0x291637a87351392 0x1cc4523c62913d1 0x1cbc2e685710e7e 0x1cdc3988a450e5a) (w 0xb7427b837a948b 0x77c2d985a30bca 0x18ac3104a498536 0x15c429a8a490e4e))) (q (q (w 0x1cb42bf85850b9a 0x2914270844d0e5e 0x180c37a873f0be6 0x1cac1d287371392) (w 0x13aa37ac9cb0e6a 0x1cf43168a45899a 0x1cc434781910e7e 0x2564218863308a2)) (q (w 0x1cac1d289c90dea 0x1ec20946f58e6a 0x124c2744a498d1e 0x293625485e49497) (w 0x1aca4d1c6011345 0x179424984a9147a 0x28f637a85b1099a 0x15c4527c3a90a4d)))) (q (q (q (w 0x13842f0872d0a5e 0x1cd451e87310872 0x167c285839f0e56 0x272c30186f50b62) (w 0x1cfc39b872f0b9a 0x294621c85e4947b 0x1cac39a86290e62 0x28f439f85b1073e)) (q (w 0x1bc0b846f58dea 0x281e5038958947b 0x2922529c0eb0905 0xea44ac84590862) (w 0x1cd4270872d0ae2 0x13345034a498e6e 0x1cfc524873111e6 0x270c4e587350e5e))) (q (q (w 0x1bd64e486f50e7a 0x23ce28284770a0d 0x2662503c4e11295 0x4dc2604a49863a) (w 0x295e186837294ab 0x296617f802905f9 0x27c252dc5e512b1 0x17cc39b8a5d8b9a)) (q (w 0x297c4a5872c94bf 0xe94238846f0e5e 0x27a24a5c7350e56 0x13843968a5f8ae2) (w 0x173437a873f1296 0x144a4a5c7370e5e 0x8044284513871e 0x234606788d090a3)))))) (q (q (q (q (q (w 0xb4a288c1c90a21 0xe3423142d3838e 0x16ee29185ba88c7 0xec21dac3890769) (w 0x71c16843b18712 0x8be0e2822e85a3 0x8d2118c1c50461 0x7141194235838a)) (q (w 0xf861c583e08467 0x7da232c38d08c9 0x147c42741f78386 0x16e629185b8909f) (w 0x16f2167c1c7059d 0x71411b45bd8a46 0xf8e1c583e2846f 0x20821f2c38b07c9))) (q (q (w 0x147c29d48218716 0x23860e388e08a77 0x86a48fc1c5123d 0x146c2d7421b837a) (w 0x205e31888168b5f 0x14c21ebc38307ad 0x146c2d645178a2e 0xae60df82b88a63)) (q (w 0xad215bc1bf056d 0x14642b042b5837e 0xeb61c083ac8ac3 0x242a287c1c10a1d) (w 0x138450545ad8c5a 0x27d608489f49217 0x2402426c1bf1099 0xe244a749018bea)))) (q (q (q (w 0x19a61c18668929f 0x85a45fc00f117d 0x17cc25f4217837a 0x298631884e89417) (w 0x27124c5c5f51315 0xe6445a49c58ba2 0x298e31588c4916b 0x2032532c5d10c41)) (q (w 0x18dc0004a678312 0x631c80008c6f 0x72a31cc6430395 0x191c0e546438c8a) (w 0x72e32481ca8c8b 0x19921c8c65f0721 0x1a1432146478d06 0x191634086448c87))) (q (q (w 0xe42324c67b0cdd 0x19b432043918cf6 0x18de33686368c83 0x195232fc66d0cc1) (w 0x196400046558cb2 0x70e0e180148003 0x520e8c1d10029 0x71400a41c98392)) (q (w 0x71e0e38014838b 0x520e7c1cf0029 0x1c6400a46598e22 0x199636880148cc3) (w 0x52336c71d0029 0x1a3400a466f8e2a 0x1e00381de802b 0x77a006c00d03bd))))) (q (q (q (q (w 0x1c0c0ef40118022 0x14541c3850e83bf 0x143e3cc870c870f 0x213a28ac38f0a21) (w 0xe3c0e4467b8406 0x77e3cc81de8393 0x198232cc79d0cb1 0x1b7433246618f46)) (q (w 0x19b63d3866c8ccb 0x52337c7a10cdd 0xc45f40158d32 0x1a0e0c089968d03) (w 0x2772342c1911221 0xe8445a468d8c52 0x252c3138a248da3 0xe94239873f08de))) (q (q (w 0x1c0e39a872b0dea 0x1242386c3a70849 0x1c563918711820a 0x15fc10381f5060a) (w 0x36c1d4844d0b0a 0x1cb42e6800501aa 0x272c270872f08c6 0x1cdc37a845d1392)) (q (w 0x118a381c703073e 0xf54105471981b6 0x1c762b586208417 0x15ac10547998bfa) (w 0x74c29d85868417 0x1ce2427c90d0496 0x1cbc2e687030f32 0x12942f248b58e6e)))) (q (q (q (w 0x22d4313873d117f 0x1cac39a83a50e7e 0x1cdc2e087989297 0x16c439e873f0c4e) (w 0x1cac39a83a51296 0x7d23ccc7030e72 0x1c0e3494b8042 0x4fc4c249c9801a)) (q (w 0x1882534c6b3144b 0x4e43694a6b8bfa 0x29b626384d70982 0xda2537c3ff0b09) (w 0x161414d837b05ba 0x113427e83ff09ae 0x14140d58a0094e3 0x1c9c22685e514e2))) (q (q (w 0x1c94313862b0e7a 0x169430282a90e7e 0x280639c85fd0b3e 0x13444d183d50e59) (w 0x14140d586d3115e 0x1c9c2268a6d131a 0x181439f87250c56 0x1406d88b30b42)) (q (w 0x22d4500845d08c6 0x1e641cf872b0a22 0x263638187390bfa 0xc92500c34706e1) (w 0x270c39e4a6d827e 0x130c2a186129387 0xdea2a1c5fd064e 0xd242a1461386d2)))))))) (q (q (q (q (q (q (q (w 0x131c26b86d30272 0x1c9439f85a90e72 0x5fc0d88a688a87 0x1c942a185050e5e) (w 0x18ac393844d134a 0x22d43cc87030e7e 0x3f42464543931a 0x29a609b89d4931b)) (q (w 0x169a4bec47112f9 0x1b4a538c5a108e6 0x1cb426384d70cb6 0x4141794a7389c2) (w 0x1c0c539873894eb 0x26e2539c7990a86 0x29de1cf87350ba6 0x14224dec1b31379))) (q (q (w 0x18ac39389bd142e 0x144453b873d0e7e 0x1734311856b0e56 0xea4381873907aa) (w 0x150c39784e10e5a 0x22d43cc844d0e6e 0x289c38a451194e6 0x144422e846301b6)) (q (w 0x17341d48799073e 0x150c270872f0e5a 0x15b453545118e6e 0x109402b83e28a87) (w 0x92c4864703885a 0xdba38ac57f0b0e 0x13c0b54799863a 0x40c07f8000916b)))) (q (q (q (w 0x13444d149bd82f6 0x29de1b0837c94e7 0x118a53cc5ed0c41 0x6a42824a7b81aa) (w 0x5ba53ec4d7089e 0x17143104a7f825e 0x4400388c89503 0x11742d14a83801a)) (q (w 0x2a1e09b8984950b 0x6c40d586b30da6 0x62c4c24a8982fe 0x2a36082817a9517) (w 0x2662547c5f10c41 0x7fc17e4a918686 0x2a5622385049527 0x1c9c54bca890e5d))) (q (q (w 0x13c43124a998c56 0x2a762fc89929537 0x1cbc52ac45f14a9 0x17e426a86d3098e) (w 0x1cac39a83a50e76 0x157c2c24a9f8a22 0x4e42604aa18c22 0x2a962b58a4e9547)) (q (w 0x15c00188b30859 0x1882554c3e3154f 0xce43044aab8bf2 0x2abe07d848c955b) (w 0xd641bd4ab1893a 0x13441a9860e9567 0x2aba55ac5ab0bf2 0x940e14aaf8b7e))))) (q (q (q (q (w 0x23f62df88fc956f 0x1cda55cc5f9131d 0x60c0bc4abb8ae2 0x1cb455d8ab8957b) (w 0x1cec39e8a9f140e 0x124c5574abf8a22 0x144439d872f08be 0xe9455f84a70d66)) (q (w 0x2abe39e872b0e6a 0x1ec55fc13702f1 0x19e2561c6d31583 0x8f433cc5610cbe) (w 0x5fc0d58ac2958b 0x2b1e22f8a1c9587 0x1882564c5f70c41 0x81c1bf4acb8bf6))) (q (q (w 0x15b41ea840e959b 0x245e2688916881f 0xdf2567c3471331 0xdfa568c29b06ae) (w 0x27cc3964ad38afa 0x1cbc2fc85c909c2 0x2a7c28185110e76 0x1cd41d28aaf094a)) (q (w 0x2aec5314ad58e56 0x3ec0bd4ad78e7e 0x2a2456b872695b3 0x1cec56a872f0b92) (w 0x188256ac72d0a22 0x171c3104ad78b92 0x2b7609789d495b7 0x179256fc5650b01)))) (q (q (q (w 0x281c56a4ae18b52 0x1cd41d284a5153e 0x5da54fcaaf0e56 0x13442604aaf81e6) (w 0x13cc3124ad5826e 0x2b962fc84be95c7 0x5cc0b780cd01dd 0x20e641c857e95cf)) (q (w 0x2982541c7351505 0x10242734ae98332 0x102622f8621097e 0xcf22b0c6770ac1) (w 0xa941be467785c2 0x2bb6152858695d7 0x175c2ee82d90b5d 0xad617682b48baf))) (q (q (w 0xdba176c35f0019 0x17b43124aef8326 0x2bce17285bc95e3 0xd0419f82dd05a1) (w 0x2bde0a1833e95eb 0x35c17f4af9845a 0x2bf6319850495f7 0x4b257fc6070c49)) (q (w 0x22ee1bd812b1176 0x5ea580c1ab09bd 0xb2417e4b0381e6 0x4b406580f0960b) (w 0x193410d40f18256 0x158c2aa421b8c8a 0x2c1e29983a48c9b 0x2c2625884a90749)))))) (q (q (q (q (q (w 0x200a585c2e10b75 0x17a2401c47707f2 0x158c2bf4b0d8a66 0x2c4609a8326961f) (w 0xcec19f80d705a1 0x2c5616383049627 0xcf258bc5b70bc9 0x16ea58cc35b0576)) (q (w 0xd40954b1b85ca 0xe6c1cf8a9e963b 0x2c862498a60963f 0x2c3a591c5c7158d) (w 0x16cc2f24b0f8c66 0x2c9e2718624964b 0x1cbc594c5cd0e6d 0x2cb6164833c9657))) (q (q (w 0x27ce59585f313e5 0x2cae2d982c30b45 0x2da4f9c9f30e7d 0x1c642d04b2f80d2) (w 0xd5c1bc47198b3e 0x2cce1648a149663 0x1c3259ac4ab1619 0x1c3624584bf07a6)) (q (w 0x283a59bc45f0915 0x8ba59cc425077e 0x2c5c5414b3b848a 0x21c2174b3d8536) (w 0x22c04388c8967f 0x223c33383d69683 0x199e29a81f487af 0x1c724c6c49b1319)))) (q (q (q (w 0x34c19e4b438bee 0x2d1e172833c968b 0x6c1d64b4985c2 0x1c3200dc48d0916) (w 0x15421543ad88be 0x19361ec864c9697 0x22325a6c1b706fd 0x1c7439b4b4f8b56)) (q (w 0x197c33e853096a3 0x255e1f9895696a7 0xb6e16d846b16a5 0x182a235c5b10b3d) (w 0x204a16dc61105b6 0xfd42bf481387b2 0x2d5e1ec842496ab 0x28ca498c43d1261))) (q (q (w 0x8401e4a338732 0x213e1fa884e96b3 0xa6c2c2824f06f9 0x2d565aa871496b7) (w 0xd02427c84f12b1 0xe9c2474b5d859a 0x4f41f3866896bf 0x5e425f810301fe)) (q (w 0x4ec02243e782f6 0x1161f384bf0982 0x27a42f9873309d6 0x1bcc2748497092a) (w 0x172422f853d0e52 0x27cc39f873b0e5e 0x2d4439c43e78e62 0x1cfc2f983e70e73))))) (q (q (q (q (w 0x2744397873b0b92 0x11431043e78e62 0x17a429986f508ba 0x125c24a8b2909d6) (w 0x1ccc29e84e90926 0x17cc4f986f30e52 0x2ca439c40458e7e 0x1cfc2f9872f008a)) (q (w 0x1cc4511873107ce 0xf9e0bf837a808b 0x11639889d10089 0x120a379c5ef15b5) (w 0x271c39846f58b72 0x16a42c84045808a 0x197c33e85d68e53 0x197e22f848c8baf))) (q (q (w 0x1c9a399cad90e5d 0x1cc399818b15da 0xf2c1df86b3085a 0x141c53e8a9f0816) (w 0x1cb458f814909c2 0x6a4395873513e6 0x20f43104739808a 0x2746425833c938f)) (q (w 0x138421683bf096d 0x1cd40228b1f0292 0x288e4f9872d0e56 0x288c39785c9142d) (w 0xe9c1df85110e76 0x2c7c0a484e1085a 0x1cd44f9872d008a 0x3ec32f4a178e56)))) (q (q (q (w 0x1cca576c5c91447 0x1acc50b8b2980e6 0x1404282817f034a 0x11458f814909c2) (w 0x1cac39a89f30e5a 0x2d461af8168942f 0x1cc20587330d65 0x2a7c28383bf085a)) (q (w 0x5242708a1709ae 0x27cc3968045163e 0x1acc0c4872b0e6a 0x52427085070816) (w 0x1cd44f9872d163e 0x135c39c868f0e56 0x1cea399c045142e 0x1c9425f845f134a))) (q (q (w 0x10ac1e9872f1346 0x1cb458f814909c2 0x114395873513e6 0x1acc594873f0be6) (w 0x131c399817f034a 0x1c32392c045142e 0x124c397845f0b92 0x11458f814909c2)) (q (w 0x1cac39a89f30e5a 0x1b4c39f84d10bde 0xfcc50746d38e4a 0x1b4c28084df0732) (w 0x11458f814909c2 0x1cac39a89f30e5a 0x2ca421646d38e4a 0x12b41df817f0d66))))))) (q (q (q (q (q (q (w 0x138426f85010a0a 0x27cc3968b1f0292 0xe64392872b0e6a 0x114369873b0a22) (w 0x1b4e1df8702808b 0x1cdc2498b230e5d 0x1cf429985110e76 0x141a386c0450c4e)) (q (w 0x2794396870d152e 0x1c36022862b0e4e 0x1cbc39d8ac70e6d 0x17a42f184930b66) (w 0x161c14d82a11506 0x1cf439686170e1a 0x11431587270c4e 0x2b0c393470d8e7e))) (q (q (w 0x2652392c0450c56 0x1c941bf47338272 0x18ac393872d0afa 0x279438684590d1e) (w 0x140a39bc0450e7e 0x12942f0847d0e4a 0x1cdc02286270e7a 0x1c3431984590d1e)) (q (w 0x1cb439a872b0e7e 0x2b92347c04513ca 0x2734022470d88be 0x1cde54c80448e4b) (w 0x1cdc28283f31671 0x1cf439a872b0872 0x1a3c02284470c4e 0x2ab239bc7250e62)))) (q (q (q (w 0x20440498559135e 0xfcc1708a050856 0xa6c26f8a830bca 0x1ce62c28375167a) (w 0x137c408c47d0bc9 0x14442898739143e 0x189c39e85330a6a 0x141c0d581b3140e)) (q (w 0x1c9c34784470e6e 0x1cc4022873f0c56 0x189c39e85e90e4a 0x1894022873f0e6e) (w 0x1c9621d84388d1f 0x14443598a230e75 0x124c30b84ab095e 0x270c02289e50e5e))) (q (q (w 0x2b4c28446b3808a 0x18ac39386b31512 0x11431487310e5e 0x1ce623e8b1a8e6f) (w 0x13cc4cac5e506f6 0x17a429987370a22 0x18a431587310e4e 0x1acc34780450e7e)) (q (w 0x16ea022c0451386 0x1ace2f1868f88f2 0x14a239bc2e50bc5 0xfdc03749c38a16) (w 0x2796570860e939b 0x27ce01480d50385 0x298250bc4cd0eb5 0x27743ad4a1f899a))))) (q (q (q (q (w 0x2a2610682609447 0xd0254bc31d0eb1 0x128c3464a998452 0x2ab64928272953f) (w 0x2b0e18b834d06dd 0xd341b782d90c1d 0x9ec13e863885b3 0x4ec09e8636958f)) (q (w 0x135c26a83a495cb 0x2ba2591c501163f 0x171c5654ae9899e 0xcfc16e83409597) (w 0x4400686f89653 0x27843a44b3d8ea2 0x2d862b8875293c3 0x1d5a5b1c35b067d))) (q (q (w 0x15ac3a94b6595da 0x133c2604b678eaa 0x2cf60038b3c96d3 0x64c34889bb0e85) (w 0x1d225b5c17f0322 0x13a25b6c4e116c2 0x2db43a684cd16d6 0x2dbe3ad86190926)) (q (w 0x133420483ad0e91 0x187430c89ea875b 0x2bb43a544098b56 0x10243a6840b0d6a) (w 0x1d1c2af85630eb6 0x1d5c5b384930ea2 0x10242d588388813 0x187430c83ac8813)))) (q (q (q (w 0x1d221d6c75b0c3e 0x10e43a98a330ae2 0x1d443a383ad0e9a 0x2dbc3ab8b670926) (w 0x10243ac43ad8e96 0x1864249875b075a 0x167a1d6c7570c3e 0xeb2204c47908de)) (q (w 0x288a1d6cb671396 0x1d345b586190926 0xeb65b783ac9073 0x5e24f5c29306fd) (w 0x22413a4a2380e6 0x2dbe115805e96d7 0xcfa5b8c29704e5 0x272c5b24b738452))) (q (q (w 0x524253874b0d6a 0x1d441d6849309c2 0x20e45b087490e8e 0x2d962bd82729073) (w 0x1d025bac229113a 0xa2c1394b77901a 0x186424989d696f3 0x1a44223874d0862)) (q (w 0x15b43a483ad0896 0x10ba1d6c8390eaa 0x11bc2314839811e 0x25140fb827693af) (w 0x9d448f827696f7 0x2df611a8270923f 0x2dfe2528b0f0871 0x18925c0c29704e9)))))) (q (q (q (q (q (w 0x29ea5c1c5850a9a 0xfc41f14a7b88de 0x2e1e4e986d4970b 0xf825c4c2c30675) (w 0x2e2e2ae855707ea 0xdea59ec7511679 0xa6453b4b8d86be 0x2e3e53e840a94ef)) (q (w 0x18825c8c14102d9 0xd7c59e4b938c62 0x3945c84b9586c2 0x8241e789a881cb) (w 0x80c0fb49a98182 0xb0c2d985a09723 0xd5c1aa8b3c972f 0xcfc06b833a9733))) (q (q (w 0x197e2e4865e9737 0x5ac0b6824d00dd 0x2e7e1ea84c2973b 0x19f415c85f50b5d) (w 0x1f522d7c2d70ca6 0x17d42f787670592 0x19f60f082628ca7 0x2e860e9828b11bd)) (q (w 0xdaa5d1c3f108b5 0x34c0e34ba585ba 0x167c17082ce974f 0x2e142164ba98b4e) (w 0x2eae1138af4970b 0x9da5d6c1e105ed 0x16025d7c1c50386 0x65c4bf4bb1848a)))) (q (q (q (w 0xa04225869e832f 0x157459d855492ff 0x2ece43e83729677 0x7d40ea82d305fd) (w 0x23b43f44bb58606 0x2ee614d8b30976f 0xa9a5ddc50d0a51 0x9e45004bbd8896)) (q (w 0x2f0610a8322977f 0x2f0e5da80250605 0x110c38a83c10859 0x141c26a8148978b) (w 0x2f261408370978f 0xf8a50cc8f11431 0xf044594bcb87e6 0x2f3e1df88b2979b))) (q (q (w 0x15725e8c5330afd 0x1a1a5e9c55707ea 0x102438c4bd5930a 0x20c03c869a97af) (w 0x2f6e041817a97b3 0x2f7608285d10919 0x2f7e3be81910d29 0x26325f0c0fd05ed)) (q (w 0x4d436f498d8ba2 0x15942ab4be38ec6 0x2f9e2e889e897cb 0x137a5ebcbd70bc9) (w 0x2fa6280850702aa 0x1f9400680070cc1 0xa34143800697d7 0x3400386fc97db))))) (q (q (q (q (w 0x70c1384bef8ed6 0x77c0068007038a 0x9c40298ab697e3 0x445f74ab784e6) (w 0xce430282d097df 0x77c0e24bf3867e 0x2fde5cd8ab697eb 0xcfa5f8c01117e1)) (q (w 0x2fe610e8bf797ee 0x1c025fdc45f0b21 0x89c0038bfd8022 0x2ff25ffc781043a) (w 0x2ff63c08007001a 0x16042c383fb1219 0xd04120833c9803 0x1e0c1d4877a9807))) (q (q (w 0x301e2388462980b 0x302613b8221123d 0x302e10e8943067d 0x303626684cf0de1) (w 0x303e0ed856511bd 0x1b5a608c6330b0d 0x2e2a609c767099e 0x13342604c158c0e)) (q (w 0x30664e986d8982f 0x1eda4edc4d313b5 0x303427449499292 0x8ce30382329837) (w 0x305260ec35506f5 0x8a42ae4c158452 0x2a162d48a84983f 0x30861cc839b09bd)))) (q (q (q (w 0x25ca47bcc0d11ed 0x8a460049739842 0x7b45b54c2384e2 0x7b4044826e96d7) (w 0x11541d2426f851e 0xa413a444f889e 0xbf45d38c258046 0x180c2894c278606)) (q (w 0x2f92614c55b0ab2 0xe7c22d4c2b8442 0x30be13382fc985b 0xb9433580590679) (w 0x144a618c62305c2 0x31415a4c338b32 0x180455142b585aa 0x30d631985009547))) (q (q (w 0xe9252bc63114ad 0x131c307445788ae 0x30e62fa8a64986f 0x10aa61dc05b0295) (w 0x30f62708449011a 0xd961b281d906cd 0x283c45983f30e05 0x18b440043678c46)) (q (w 0x1df2455c8ab0fb2 0x295a435c97910d6 0x127435b4979833a 0x12645db4a578ee6) (w 0x12743604c3f8f9e 0x126c3eb4c418932 0x1afa621cc410d96 0xdfa622c7bd0946))))))))) (q (q (q (q (q (q (q (q (w 0x36c1694c47851a 0x9ca2cdc2e10b36 0x31143e44c498afa 0x133c5514c439886) (w 0x1af424d87ac9897 0x313e17082fc989b 0x31463e9849b0d8d 0x314e2c2824f17e1)) (q (w 0xb4a62ac05504e1 0x315e18182fd01a6 0x9d262cc3c90079 0x102c4324c5598aa) (w 0x11645ec48658732 0x11e450c4c5b888e 0x28662f48c010bc6 0xbf25ebc60317ad))) (q (q (w 0x9d262ecc57065e 0x10b262fc2070406 0x2f12630cbcd1892 0xf8c4024bc58732) (w 0x66450048058732 0x318e29a8c008333 0x310a518c1811461 0x2e9a632c4930bd2)) (q (w 0x319e19e833f044e 0x2cf2634c9571671 0x5e2635c2a10536 0x6440bc4c6d9302) (w 0x31c62db83a498df 0x31ce14c829f1679 0xf263ac8450c41 0x3a40964c77803e)))) (q (q (q (w 0x31ee041874898f3 0x188263ec0f302f9 0x32063aa8c7f8ade 0x31e2423c56f108d) (w 0xf3c0964c839612 0x12d2642c53b0796 0x27ca643c399073e 0x1444e649f3871a)) (q (w 0x15a62908568939b 0x2aea5a0c08d1681 0x21245ef4abb8aea 0x2f7e0d18b8c9093) (w 0x3112644c1ad13bd 0xe2c4ab4c419882 0x2be63038af892af 0x2d72622c62b1401))) (q (q (w 0xd6c0724b5d8c0a 0x272600889c881cb 0x16ba5cbc605172d 0x110c5e8458b8b16) (w 0x2d3e3138b4e8b5f 0x27fa645c22116f1 0x172459b4c8d8be6 0x2a1e0c08a86966f)) (q (w 0x1b42561c6271585 0x23544dc46d1873e 0x23f631388fc9373 0xf5a28dc51b16a5) (w 0x74c60743d78706 0x303e0e98c6296a7 0x263a641c1dd1905 0x138451a4c8f8c4e))))) (q (q (q (q (w 0x2ad63138ab4946b 0x1e62648c62b0c1d 0x18ac16c47998c5a 0x324e2b68ab885b3) (w 0x26264ac62d09d9 0x43a04bc0970006 0xf8204cc10d000a 0x4362aa855700ba)) (q (w 0x2b52087c1df1391 0x138436849c98be6 0x2b560ed8ba08da3 0x323a5d0c00b1755) (w 0x15b42a34bab8bde 0x2ac62e18ab08a8f 0x27e23ccc19d0f31 0x171c5a14c8f8c56))) (q (q (w 0x66631881989687 0x2fba64bc5c91591 0x16f42d04bef8ed6 0xb45c84c9994e2) (w 0x1eec21986ac9937 0x1a2421986de993b 0x32861228234993f 0x3282651c54f00ba)) (q (w 0x30d2650c27118aa 0x42c17f4ca59842 0x32a61cc890c994f 0x32ae00780130e01) (w 0xf82656c1e104e9 0x14840864caf87e2 0x32ce28e8cb18742 0x7d265ac94306f1)))) (q (q (q (w 0x317465bc2d3000a 0x14842c04cb985ba 0xea43fa4cbb8a3e 0x7ac46f4cbd8f76) (w 0x33060118302997f 0x1312654cca90a75 0x33162158cc387a6 0x1c62663c059156d)) (q (w 0x1741174cc992fa 0xbfa665c5570aaa 0x2eba666c5e305c2 0x2fb40068baf8022) (w 0x333e143828d03be 0x1c00680110cd9 0xef2669c7e919a3 0x1ef266ac00307be))) (q (q (w 0x145266bc7d50cbe 0x1f2a66cc5a30c06 0x33763e38cdb8b56 0x151266fc4f90c49) (w 0x3440a24ce187aa 0x3396110827099c7 0xfa673c3591141 0x2e644504ce9879e)) (q (w 0x112c22381b69733 0x33b604680ba99d7 0x2fc2677c2031801 0x2284678c35706aa) (w 0x155267ac1eb19e7 0x2c6a67bc5850832 0xde42f485e308f2 0xcf267cc2a10a6a)))))) (q (q (q (q (q (w 0x2c06883390466 0x33ee15083788467 0x2d3a67ec9ef0289 0x13e446e4cff89a2) (w 0x25364a6858691bb 0x3262680c6050675 0x2a72681c2c90a2a 0x2c1254ec13709a2)) (q (w 0x1fb2682cb3303fe 0x341e3f487e50b56 0x19b443685ab17d5 0x341c003800d0022) (w 0x342600281449a0f 0x1c00680110391 0xaec0874d0b8a3a 0x343e00881c29a1b))) (q (q (w 0x2cc2688c1df001a 0xa341bc4d13850e 0xcfc02d81449a2b 0xe242124d179736) (w 0x138427f8b399672 0x346e1148bf69a33 0xb42164d1d8c0e 0x4cc09880009a3f)) (q (w 0x4ce28985568263 0xd0419f835d1a19 0xd6c15d83389a43 0xa6414f8d0c9a47) (w 0x34061648d009a4b 0xbfa693c1410671 0x34a61648b050052 0x7bc695cd0d05fd)))) (q (q (q (w 0x310c2744d2d8052 0x34c630385569a5f 0x4a2699c49d0cbd 0x946604d358212) (w 0xf1c1e285e89983 0x34de257810a878f 0x34e616482bb0b75 0x34ee1a080531285)) (q (w 0x348a69ec1f104ed 0x34ec19d4d3f8286 0x35064f783409a77 0x23f2654cca91801) (w 0x2a1430748fd893a 0x1acc2f44a858982 0x24dc20c80949a87 0x12642744d458aba))) (q (q (w 0x140c10288ba9a8f 0xdfa6a4c1b106fe 0x2d1c4db4d4b8362 0x443584d4d8c0a) (w 0x1b0c00386c3001a 0x34003866e9a9f 0xc0a6a8c7e10022 0x1ec41f4d5383d6)) (q (w 0x355e10e8b9a9aab 0x356600880070389 0x1c126adcd0b1931 0x1ec4008800d000e) (w 0x357e0f682709abb 0x173c4af4d618542 0x1fba6b1c56f0a1a 0x2a926b2c5730ade))))) (q (q (q (q (w 0x98a552c5c70a1a 0x15bc2a24d6780f2 0x1eba2a2c5ff042a 0x17ec4834d6987aa) (w 0x35ae4c286c4920f 0x1afa6b6c1f718a9 0x14aa6b7c10501f2 0xbca6b8c1e70b9e)) (q (w 0x1d526b9c2b10b96 0x1c2a6bac741042a 0x35de0068011000e 0x5cc0b6804d00dd) (w 0x9411a82729af3 0x4dc36b4d7b8006 0x35fe6bd81f69afb 0x360635b80fb0ec9))) (q (q (w 0x35bc35a80fb0e95 0x6240c6869e9b07 0x361e00680149b0b 0x19626bbc7cf1aed) (w 0x36260068011000e 0x445f54d8b8fba 0x363603c893e97d7 0x2afa6c7c6930eda)) (q (w 0x12745764d9180f2 0x36561548a149b27 0x31be09f807918dd 0x15bc6cbc215100d) (w 0x366e22585869b33 0x367600780130295 0x1ef26cfc10505e9 0x8946804da193aa)))) (q (q (q (w 0xe9e1d3802e9b47 0x369633883870a51 0x369e186818b06dd 0x36a60ea82e11429) (w 0x76461882330385 0xbf417f802905ca 0x20c1314dab85c2 0x1f5a6d7c5751b5b)) (q (w 0x172c2e287d50b66 0x36ce2f987d89b63 0x36a43a68db10c41 0x234c0bb4db19b66) (w 0x36d61bd89a102fe 0x188c097813f1205 0x5a403584d89207 0x6143714db782da))) (q (q (w 0x36ee2b986209b73 0x1cc46dec5730fa1 0xb844818da09b7f 0xdec0bf8da90e9a) (w 0x21ac6d8490385ca 0x23143ea49039206 0x1e40bd4da18fb2 0x240e6df89029b53)) (q (w 0x19fa4b0c45f12c1 0xb5c15b85310caa 0x172c2e887c6856f 0xf24052803c8a63) (w 0x148c28f85e0814b 0x19fe0c586c48cab 0x26e26d8c29306f9 0x26e61c7838d072e))))))) (q (q (q (q (q (q (w 0xdf26dfc2c90b45 0x15c42094dc18532 0x18042614dc38752 0x371e0f682749b8b) (w 0x4fc6e4c07902f1 0x3736039883e9b97 0x373e0d088ff0dc1 0x31126e8c8cd0c41)) (q (w 0x93c5fb419f833e 0x1f1c47288c49ba7 0xa2414787089bab 0x376608483029baf) (w 0xcf26edc58918ad 0x89c69d4ddd8582 0x377e0a0885e9a77 0x1f0a6f0c3d31345))) (q (q (w 0x4240934de38b9e 0x379e11582729bcb 0x21446b4de9926e 0x37ae047827291af) (w 0x9d26f6c091123d 0xdba6f7c09103e2 0x186c30745d58baa 0x17d451445d58baa)) (q (w 0x9e46224df1868e 0x37d625785e49be7 0x37de1a3862b06dd 0x1dea2b0c6450ac1) (w 0x141a322c20d1be2 0x11642c249219242 0x191632287649bf3 0x37ee148828b0e11)))) (q (q (q (w 0x233442a88a30f79 0x21f42fa862b0c42 0x10e44904dfd8ef6 0x1ef422384e11466) (w 0x18ac3c987c110aa 0x156a42ac8cd068e 0x2c1a490c56307b2 0x2c242f285e90b62)) (q (w 0x215418686bf1242 0x323c3c987c1119a 0x1dec3a58dfd0f8a 0x29b242ac74b1bc6) (w 0xac41a38dfd8bea 0x1d2c3bd87c71bff 0x138422485069c03 0x215642a8e009c07))) (q (q (w 0x380a700c56b0f85 0x113a5c7c4e1171e 0x141c2818e0589aa 0x382653e840b1c0f) (w 0x1d2c3e185cf191d 0x38367008e0b8ef6 0x383e34e8e090dc1 0x1d943228e0d10a9)) (q (w 0x215670087c48c8b 0x1b82577c62b15dd 0x140c283869d1c0a 0x5fc0c78185095e) (w 0x1f046d3836f0d7e 0x211457787bd0f26 0xd1c315874b191e 0x61470787bc95df))))) (q (q (q (q (w 0x1f040bf8193031e 0xbbc4064c8f8f26 0xc3435f8c8f0c42 0x1d2c301885515de) (w 0x188c3bd862b0bea 0x62c64786be95df 0x1f1c1588a6c991f 0x17d43a5864515de)) (q (w 0x19163b2877b068e 0x29b62d38a7108c5 0x37da577c12f0649 0x373448e4e01861e) (w 0x4fc2fa82951c0b 0x299a706c6450eca 0x68c34e86bf1b06 0x1b8414a837d034e))) (q (q (w 0x1d9470683430692 0xee428d4a678c8a 0xd8438443b988ce 0x6ac1bd446786be) (w 0x1afc5ef86e08a37 0x1a7438481890306 0xdfc1468293050e 0x1916533817f0c8a)) (q (w 0x102a177c2ef06dd 0xb744504a678876 0x383e48887ac9c1b 0x38461e783c90b0d) (w 0x49c09180211229 0x18c41b8491585c6 0x38560128b909c27 0x142270bcb090bd1)))) (q (q (q (w 0x14cc6084e1988b2 0x387622785089c37 0x140a322c6450f95 0x113a70fcafd094a) (w 0x38862818505094e 0x2b2a711c9230ef5 0x17fc3104e258ad6 0x38a609a8a309c4f)) (q (w 0x1cbc715c5730f85 0x15161ea85449c5b 0x1d943e58e2d1c15 0xedc28b4e0b8c8a) (w 0xe921dbc5290a5a 0x1614478851787fe 0x38c61528d9a9c5f 0x1d92719c6451c59))) (q (q (w 0x378c3e5862913f2 0x38ce71987bd0e96 0x38d61a48135120d 0x21143228e2d13f1) (w 0x1d943e587c90c4e 0x38e631389f89c6f 0x1d2c13281e70f85 0x380c53e84389c77)) (q (w 0x1e43d6869d09c2 0x1b840d58e3b0106 0x1e4c3e083270692 0xeda71dc13f0bea) (w 0x18ec3388675070e 0x1efc131827f0f86 0x9fe2e985890e0e 0x84c0f281e3055d)))))) (q (q (q (q (q (w 0x6cc1bf4213841e 0x9e413f869d055f 0x1e44155821304c6 0x83c3a587070f7e) (w 0x360a107cdfd042a 0x83c1a1817d141a 0x38b471b8e3b027e 0x1d943e58e0b1c66)) (q (w 0x1d2a107c6450e5e 0x10e470142139bc6 0x1a7427081b31026 0x1cc04180790f5a) (w 0x83c13fc7930f82 0x38ec10a87c50426 0x38b43e5872f1c6e 0x1d943228e0b1c66))) (q (q (w 0x14c471c87ca841f 0x1f2c2fa83288c77 0x19c63e3874b0562 0x2c6a33ac4e110b9) (w 0x49c6fa8a0d0902 0x3cc6c1817f095e 0x9fc09f817d02f2 0x1f143a5863b0f92)) (q (w 0x1cbc7168671042a 0x19143b28e33041e 0x10e4283420f9c16 0x135426b814904ff) (w 0x141c26b84388c77 0x1fc31b46458a0a 0x36c16746718102 0x217623b8e2e9027)))) (q (q (q (w 0x2a126fec4470b0d 0x382e2fa84cd027e 0x2ab2717c4cd169d 0xd1c3188df1041a) (w 0x37343de81930eca 0x1d943de81931c67 0x38e62ea86209c6f 0x64c71b8e2d099a)) (q (w 0xd1c2fa87bd0c62 0x38de3e487650f96 0x2d3a717c3471c5d 0x740944e3b868e) (w 0x4fc4388e0a9c7b 0xfa41dc48718bea 0x13ac307861105b2 0x4fc4d184c109d2))) (q (q (w 0x17d43188791099a 0x174c3b287cb068e 0x1ef40c985891c6e 0xee6110855a85b3) (w 0xfa611f824b0ab5 0x1eb4705c083107d 0x161c2b38b069c6f 0x114422b4b078b0a)) (q (w 0x1c2271fcb0708af 0x1f2a720c2a3053a 0x38ce39787651c66 0x2b2a721c0690179) (w 0x1ef431887c30ae6 0x38cc16c87c70eca 0x1ef43bd81930ef6 0x2b2e4c787c685b3))))) (q (q (q (q (w 0x7ac613cc55184d 0x2df662a8b7c9c67 0x1882722caaf05fd 0x16fc3e34e4791ca) (w 0x392e083885e9c93 0x36ea726ca4b0bd1 0x9e47024e4f907a 0x31143b283470bea)) (q (w 0x1dec3b287cb027e 0x17d44e58e469c0b 0x1dec3e5862b0eca 0x381439787c30ae6) (w 0x39442708e369ca3 0x3814397876505b2 0x1cbc10a8df09c6f 0x1f2c3bd87651c0a))) (q (q (w 0xe92702ce370f8a 0x23943e14e378a6e 0x394e41e8dd09ca3 0x140a72ac1eb18ad) (w 0x6bc7104e578872 0xb642708c8e9c43 0x191272cc77b1c0a 0x14ea72dc4d50c66)) (q (w 0xa5c2c380c10412 0x1f042b189589cbb 0x397c42387c49cbf 0x1ac72e872f0106) (w 0x1f04257840b095a 0x39643d6817f0f26 0x1afc0c286e10eca 0x63c34e84590316)))) (q (q (q (w 0x397e16c8e050ef6 0x3904729ce1b1ca5 0x135c1d2803718f2 0x116472f850909aa) (w 0x62c370869d0d7e 0x1e4c3e08185031e 0x17d4702817f05b2 0x1dec3b287cb0c56)) (q (w 0x15143974e599cb2 0x1ac2b18e5d0f8a 0x1f0425788f10816 0x38140bf87650f26) (w 0xb6422c85850abe 0x135c72983a48a8b 0x11642a2850909aa 0x62c370869d0d7e))) (q (q (w 0x13843d68185031e 0x18ac72c8279191e 0x1e4c3e087cb0bea 0xb64702817f0eca) (w 0x2cc63c42d98ef6 0x381607483628a8b 0x1b82729c1650259 0x245417d4e59830a)) (q (w 0x160248ac2dd03aa 0xa7c2334a199432 0x397616c837b06fe 0x1bc272fc2951429) (w 0x1ff2730c6ed0b56 0x367a731c5c30b92 0x13343c5875b061e 0x399626688009b3f)))))))) (q (q (q (q (q (q (q (w 0x78442184e91b3e 0x188c4944d9f84ea 0x399e01081289253 0x1fca6cfc17f1b3d) (w 0x20043fc85f10e3a 0x9cc1148d9f0932 0x2772734c84310d6 0x8746004e6b90d6)) (q (w 0x39ac546875a9cdb 0x2a343ac4e6f80e6 0xc2c14181ca9ce3 0xc1e1b78371060e) (w 0x1cc7378a8d1101 0x24e2185c17f1cd2 0x1e45464e6f8502 0x39d6346875b1ce7))) (q (q (w 0x11473a8e731101 0xc2e0bf830b1cef 0x39e63c589390eb5 0x200273dc2790d1a) (w 0x275273dce7b13ba 0x10d433180010276 0x1dc266800189d6 0x1c6c4008a8d00ea)) (q (w 0x125444087a50fce 0xc2c73d8499092e 0x309a185c86b02fe 0x164a73ec00903e2) (w 0xad400d86210a4a 0x117c32f85f9166e 0x223c2eb86470c9e 0x161c29785dd0992)))) (q (q (q (w 0x10c4219843707d6 0x21cc40084e909da 0xc844ee87a90fd6 0x89c57b401b90d6) (w 0x251c1f5c623056b 0x2774436878b0867 0x10de13c88ef105a 0x92c31081331ac9)) (q (w 0x10c4de4133847e 0xa9c11f8d208993 0x2c0c18145258c46 0xa9c2fc81328baf) (w 0x188c69489f50ffe 0x3cc32f4133808a 0x7fc58283030ffe 0x4cc43681430a4a))) (q (q (w 0x23bc73588730fda 0x6e435801b086e 0x7ac11381431a41 0x188c73e8c270cda) (w 0x1241eb41338f4e 0x188425f84c10ade 0x157c16d85c908be 0x13ac21884350b0a)) (q (w 0x138c20384cd0be6 0x1f9c3d28495092e 0x4cc02280498932 0x19b2099c499187e) (w 0x9e4477882d0866 0xf5e22f8a2e85b7 0x34a44fa87fd0a4a 0x10cc264866c8867))))) (q (q (q (q (w 0x17cc27584350cc6 0x1f9c3d288ef099a 0xb6c02280790e36 0x4ce09982db8f12) (w 0x125c24a8c3f1002 0xc2c477801b0932 0xc2e435817f0372 0xcf2219c8f709d1)) (q (w 0xbcc09782a91522 0x1a44187810513aa 0x170c34a862302fe 0x13260bf868c886f) (w 0xc2c35686ab0932 0x14964ea87568617 0x5c221bc4370d55 0xd743118d210486))) (q (q (w 0x198e24c868c8c8f 0xdaa447c6ad0d56 0x188c19e83410482 0x1bbc5348758937b) (w 0x1b6424c89ec945f 0x1bc2548c78b0f12 0x2cde3ad8af794d2 0x6840bf8a2f0cc6)) (q (w 0xccc1394a2f8616 0x5e4079807305fe 0x2982735c12f02ee 0x3a0624c8e7f91ee) (w 0xd4c11380851559 0x3a0440086ef0cda 0x3a06477886b105a 0x10ca741cb0305fd)))) (q (q (q (w 0xcfa219c49910d6 0x325a742c24f048a 0xf7c2714c978ade 0x8b419f836b11f2) (w 0x15bc5474e878c46 0x70c4ec87f91d13 0x1e9c0228b051a52 0x15cc5314e8b9002)) (q (w 0x21ac74587fd0fe6 0x2004740804511de 0x20f40bf81a10866 0x2a162f98a8494c7) (w 0x4bc740c2c91c89 0x3a3654e87fc9d17 0x20043778a631d16 0x2a440d0817f0866))) (q (q (w 0x684435817f145e 0x249c494430b8616 0x9d2493c889020a 0x2b7449349298122) (w 0x1df4435874d110a 0x1e46b28262924f 0x22640f0822d0502 0x27d447782fd0e16)) (q (w 0xcf41ad835d1aee 0x2fea517c6230682 0x16ac32982a91112 0x1a7c51782c90faa) (w 0x2fea531c7d70efa 0xaa4548c7d50b56 0x17cc08482ff1a52 0x298c0a181410e16)))))) (q (q (q (q (q (w 0x1f5c444817f124e 0x23fa745c30b0fb2 0x3a2c0dc4885910a 0x1df444286e29d17) (w 0x2a3c3e948858fb2 0x744113822d11ea 0x26f41a082ff0212 0x1f643cb886b0c46)) (q (w 0x194c5484e8f91de 0x3a3c548c2a90592 0x4bc7224e8f8fb2 0x221474787d91522) (w 0x22243eb8e8b0342 0x1792185c17f0616 0x1334442c9711642 0xe041c284909523))) (q (q (w 0x2a462f98a908703 0x3a2e311833d0686 0x1882747c5350b0d 0x3a4e0228e919aca) (w 0x2a4274ac21d044a 0x2a46435830b02fe 0x292c74bc5350bd1 0x21ac0bf810f099a)) (q (w 0x10a274cc30b11da 0x3a6e546807316be 0x1bc24983fd09c6 0x5c42f289cd009e) (w 0x5fc74c80e905c2 0xd0c19f81a10616 0x3a2c74a81050c46 0x5fc435830b0be6)))) (q (q (q (w 0x188c5488343067e 0x3a661d68e969d2b 0x188274ec229181d 0x124c3464e9f9d32) (w 0x89464080449d43 0x1794170810f043a 0xcfc74a8e9f1d42 0x3a2c2f98a910686)) (q (w 0x23b4435862302fe 0x5fc4ea4a918616 0x36ec0224c81825e 0x8413b87531d17) (w 0x31b274ac333003a 0x2cf474a833b043a 0x1d5a636c12f0c46 0xcc63685b31326))) (q (q (w 0x17940bb80f30252 0x1be426685f31d42 0x5040a881531902 0x5fc548812f0286) (w 0x2a4618581a110d6 0x5da636c56f0089 0x1d4a74ac4e9090e 0x2a44751c5d10b9a)) (q (w 0x1142b787fa9523 0x1d6a752c21d044a 0x251439f4c819902 0x43c546807300f2) (w 0x1fb4311833f06ba 0x1bc1fe8e9a9d4f 0x47c0b8804f139a 0x3a940878e970926))))) (q (q (q (q (w 0x17440d087ed02fe 0x3a9c310832b020a 0x17440d086ad02fe 0x3a6e739804480df) (w 0x17f43fd8ea70452 0x684356817f00de 0x117c2498bdc80df 0xb0c17087ff0bca)) (q (w 0x2b94183406f80de 0xd0c54689d500ee 0x5fc271806f067a 0x1c7c3f587a90c46) (w 0x32043ad81a10d5a 0x1be435830b1522 0x39ac0f5828b1a19 0x1e407980450606))) (q (q (w 0x4bc476817902ee 0x17342e487f0860f 0x124c73383029523 0xc1c00a84c90212) (w 0x54472288ef02fe 0x6840bf812f0286 0x1141128d6482a3 0x27d441680071a42)) (q (w 0x23c4a24bdd8c46 0x80c3238d0c9903 0x178c08e811f0606 0x1a08fc8ed0bca) (w 0x5c2733c9f50c8e 0x39ae311833f009e 0x1334752c5f30c1d 0x3aa629a8d0c9d4f)))) (q (q (q (w 0x71c735ce6b06ba 0xe5c07585e91cce 0xaec08f8d390d1e 0x3aae47788ed0592) (w 0x17a4101800d17e9 0xd6c1ae811d0212 0xd0419e82ff05fa 0x23b431181511d56)) (q (w 0x546037830b11de 0xbfa5fac2030bd1 0x50c4368109060e 0x39ac4364eab91de) (w 0x1a3c07585e91cce 0xb2415d811f1a72 0x1c82733c8ef11da 0xd6c1ae811d17ea))) (q (q (w 0x399c19e82ff05fa 0x1bc0a886ad1d56 0xc2c311817f0342 0x4a42d888d080df) (w 0x17243ab41518bca 0x35c0a24bf58ba2 0xe944ae84049ccf 0x16a42d880370162)) (q (w 0x3c47685e502a2 0xb442f9817f1496 0x2c2421f83b28163 0x2c417085e50962) (w 0x13408888f709c6 0xc007805300b6 0x6e443580d71cce 0x2c618588ed00de))))))) (q (q (q (q (q (q (w 0x188c2d185a91d49 0x1b5454e875682a3 0x165c2f2495d93aa 0x188c536815113ae) (w 0x5422cbc12f12ba 0x23dc4ae859701b2 0x188c19d8343025e 0x8fc71f415190d6)) (q (w 0x292c094459791da 0x23b42cb8011006a 0x188c2d185b10026 0x36406880cd12ba) (w 0x16409788f7028a 0x399e1a988848b2f 0x2862404c3a91011 0x165c0a84e6b8a6a))) (q (q (w 0x3644eb415190d6 0x17944ae8b2b0b2f 0x3a9609786230cd6 0x51406c8b2b12b9) (w 0x4bc3118ea500b2 0xc2c0bf80b102a2 0x1d6a058c06f0372 0x5fc058815193aa)) (q (w 0x15cc37440b1825e 0x250c022862112bb 0xcfc1b58a8d00e6 0x1992752c5d10c46) (w 0x5c0228eab844e 0x18e40e586350ce2 0x5e36786e50db6 0x89410e8c6d0dd5)))) (q (q (q (w 0xd441a680168ce3 0x43c44281f9151a 0x19c4310401791da 0xb0c1668ea5002e) (w 0x26f409e813b0ba2 0x16a464840179486 0x5a09dc4930bca 0x23dc43585f31cce)) (q (w 0x17442c8401793aa 0xaa45a389bc8b23 0x124c2f285a90b22 0x188c376845f0cbe) (w 0x5c2f981051cce 0x5fc00bc86b11ee 0x2c6185806f0162 0x3a5431083ad13c9))) (q (q (w 0x1b542698353026e 0x2c443585f30ce3 0x2c6037830b02fe 0x1eca367c5d114e9) (w 0x124c74b46e58ae6 0x399e2ba86e4968f 0x1bc4752c17f14d1 0x3abe0418a8c9d5b)) (q (w 0x1d6a5b5c28f16d5 0x2c603780b11d5a 0xd4c68089930dd9 0x96c1b84ead8686) (w 0x3ac44ce86209d63 0x5dc0bc8b71008a 0x51402980591d5a 0x2676477812f11ee))))) (q (q (q (q (w 0x3ab6435817f0372 0x3aae477882d1d55 0xd04758c2bb06d5 0x2d046058eab067e) (w 0x3aae4778623008a 0x26f417f811d1649 0x257456b4eb38592 0x3a5a56bceab0dda)) (q (w 0x302c6868d53023a 0x23b431180451682 0xc469a4b4191de 0x34e41cb8481038e) (w 0x5fc59088ef0bca 0x34d474387ee9a6b 0xaec5a085730ade 0x17925a0c8f70372))) (q (q (w 0xcf417f82e5023a 0x2d0469ac623137a 0x3a1e09b8e949683 0x2b5c5a08eab8c42) (w 0x21ac0bf88f70372 0x2dc256bcead1d66 0x19625a0c085044e 0x20b45a087050ae2)) (q (w 0x3ad64778e67008a 0x6e475a8a910c41 0x3ab4759886b15ae 0xf5c3ff4ad78be6) (w 0x39121ebc8f70592 0x1ffa756c12f02fe 0xb241eb8eb58bf2 0x1bc21ebcad71d5a)))) (q (q (q (w 0x1ffc47b8ead94aa 0x2c456b83d71d66 0x1ffc2fc830b00de 0x2c456b83d71d66) (w 0x371a037c30b00de 0x2ffc058c0910522 0x2b5e6d4804487af 0x1d0c082869507ae)) (q (w 0x1e1463f804487af 0x1c0465589e707d6 0x260c311833f07ae 0x21e43a181051486) (w 0x251439343d7859a 0x2ff4546807300f2 0x290c1eb835d0656 0xf21ebc7430d2a))) (q (q (w 0x1406981290412 0x16ec168839b01d6 0x124c2f285e905c2 0x138c1eb87870cbe) (w 0x13343a1810510d6 0x25c42f143d78f16 0x1cc03c872718be 0x2ff42668743151a)) (q (w 0xcf41a1835b06ba 0x4144c1862307ae 0x21ac3c586950e86 0x1e2c0bf81a10be6) (w 0x1b6243cc1b907af 0xc2c3a183d71d4a 0x1ca408f43d780de 0x1e1c44f845f060e)))))) (q (q (q (q (q (w 0xc1e0bf82a90592 0x50c618864717f9 0x17a42f287010406 0xbf408e81190212) (w 0x466477878105fe 0xb243c385ef060e 0x1e2c18581b90232 0x466037869507ae)) (q (w 0x134c1648a550f0d 0xc1e3c581a10db2 0xbfc69a80f31305 0x6840bf83070c8f) (w 0x1ca60428b70860f 0xf5c08c85f3060d 0x1be185806f0f16 0x1cc208cc09104ed))) (q (q (w 0x36a439843079ce6 0xd744a28d7687af 0xf5c1f58227011e 0x4741d389c487af) (w 0x81462f85e90926 0x302c6bb8dc703da 0xf5c38583070122 0x188c0bf82c3059a)) (q (w 0x15ac3e84205820a 0x8a41ebc7d3074f 0xb441ad833f0e63 0x1cc4a2489f8c46) (w 0x2e6c1ae8d77151a 0x227c16087310c46 0x39cc0228a650e9a 0x1a7c0bf84e3040a)))) (q (q (q (w 0x1d340bf8add0e9a 0x1cc60bf8982840b 0x11411483d70c41 0xd0419e83431792) (w 0x814311817f0e62 0xc2c43581b9020a 0x1a7c3a685d10efa 0x1bc3ec85f300de)) (q (w 0x1cc653486e2840b 0x1d3410281a102fe 0x36f4310420580de 0xb243ea85c9113f) (w 0x50c084870a92e3 0x27164778a2f05fe 0x7ac3478963184d 0x22640a18d21023e))) (q (q (w 0x25c4022882d0e16 0x188c4e282c90576 0x1e5c3e7877d10d6 0x81418588ef00de) (w 0x17cc037869f0372 0x1c2a08fc06f0fb2 0x25c4022882d1682 0x21ac0bf864711de)) (q (w 0x47c2f986478342 0x814185806f0fb2 0x5dc0828c6a80df 0x30a46b2411f8586) (w 0xb4417085e30af2 0xcb41bc8d17023e 0x188c097833301ae 0x4dc344411f808a))))) (q (q (q (q (w 0x43a102c17700f2 0xcac1bc823f0542 0x3a8474b42d191da 0xb0c168896d021e) (w 0x5ea168c8ed0c46 0xc2e0228573103a 0x41436a8a550ead 0x188408f82d10616)) (q (w 0x1b544c08abe823f 0x47e08f85d105a3 0x4dc082807902e9 0x5d6378875b0d5a) (w 0x47e02288f7023e 0x17941708e97021d 0x344c476817f1d42 0x68c0d6811f166e))) (q (q (w 0x18a459b411f82fe 0x47e0d1817f023e 0x29a454680790d11 0xcb644084e88617) (w 0x23dc45580450616 0x29a46a386ee8667 0x23dc455896d82fe 0x5fc47b832d0346)) (q (w 0x47e08f88ab0346 0xb46168830b0089 0x8a41ba8c0f19e1 0x27540978341067a) (w 0x174c5db862302fe 0x1cc62f8b98938b 0x1d6c75085e9157e 0x68c0bf89c50daa)))) (q (q (q (w 0x68c0d6811f05a2 0xa84735411f82fe 0xf3e1e7803c85a3 0x22ac0bf896d0659) (w 0x47e0d1811f11ee 0x47c4b6c5f3166d 0x3aa208fc17f0346 0x13a424985e91772)) (q (w 0x2716314817f11da 0x77a4f3cc310019 0x5140e1833d06aa 0x17a42f2820313ce) (w 0xbf4325811d0212 0x23bc0d1862305fe 0x3ab43ff4a2f91da 0x23dc51782c9138a))) (q (q (w 0x3ad24e2c11f0346 0x47c1648b418be6 0x19825ccc06f138a 0x80c4f3886d0bde) (w 0x4242f485e51106 0xbfc17e864b023a 0x188c47689c51732 0x2e66037811f11de)) (q (w 0x13a424c8e8d0ddd 0x238c6678bf097ff 0x1cc03c80451a26 0x22ac47b8bfe9863) (w 0x15c43ee4bff8592 0x2d0452a4cab8f62 0x2ffc3ff86f111ee 0x26fc3774a558592)))))))))) (q (q (q (q (q (w 0x27646814bff8932 0xbf431189b90386 0x3cc5ff84e89a2f 0x22ac47b8bff85fe) (w 0x68c0bf8b9914aa 0x1d3208fc06f023e 0x68c08f8b998e62 0x2afa690c17f00de)) (q (w 0x39ae15d87cf1862 0x3a0a44bc623112d 0x225c1aa87cf1862 0x23bc17f81090e16) (w 0x1b8c34f8d211cd6 0x1bc0d181ad023e 0x3594130406f82fe 0x89402280790502))) (q (q (w 0x3a6208fc20d043a 0x1e41408261151a 0x317c7264c31841a 0x3a7a726c0731a43) (w 0x1147268ea3151a 0x23b4161810f1862 0x11f4585411f823e 0x47c5258b0b8bca)) (q (w 0x2a3a08fc5f3098e 0x89402286a71aca 0x2045724e6b843a 0x1cc4ea8d21008a) (w 0x2a341a8834d0396 0xb0c087888503f2 0x1a84345869711da 0x7e634885d11cd6)))) (q (q (q (w 0x117c2498ae10b21 0xaa40fc86a90cbe 0x17cc2638691020a 0x87456b411f823e) (w 0x2a34726804483f3 0x23b4161810f1862 0x7e63ad810503f2 0x1ffc32f84931615)) (q (w 0x1d6c356810503f2 0x131c0bf8879023e 0x5840aa833f10d6 0x47e311806f0372) (w 0x33420fcc21d1ced 0x39ec24c8c3f0522 0x309471e459190d6 0x89c42585911cd2))) (q (q (w 0x21ac26380451496 0x55419f81f902ba 0x5fc0dc806f02c2 0xb0c08f86231372) (w 0x27820aec17f1ce6 0x89c6cf884b0122 0x220473d8e75008a 0x21ac0bf89b902ba)) (q (w 0x6e40b08155067e 0x57608f862300de 0x1e943f3871b0001 0x39ec24c8497092a) (w 0x1cc03b80751cd2 0x5fc435806f098e 0x29d41878e708003 0x6421817f0002))))) (q (q (w 0x1e1c03bc4990cbd 0x474d41f98f12 0xcb40bf810503f2 0x21ac263817f02ba) (w 0x10dc08f806f0552 0x68426d4001823e 0xcf2000c06f0002 0x136c311816102aa)) (q (w 0x60378001023f 0x29020aec47d1a71 0x57443584c702fe 0x6a0fcc06f0002) (w 0x4cc355401b8932 0x126424b8495187e 0x40d0886b0992 0x13382fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4543811930510834698096210191589463),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,22747117217988188652909524323249118311020197503008),(13,185596095411445819151062169117109085995927160247025681),(28,7822338328240803946633),(29,574464631013412292564383563910),(34,1425454),(36,2765597334674358833958897468634418246884524049),(55,67708074137170841408053335),(59,544998783340699670),(75,113261375783055),(76,12215058583),(82,941344690694856838),(88,113811198910599),(114,8117409665079062012051),(120,65289816489413132611166344),(134,9224435015574619799756),(135,1026919683100868776),(140,932341341542989959),(143,8265145769247368429729),(152,15089733908563463725062),(153,2765597334674683498600363077310157165700063319),(157,75260244506518831560663100),(163,12483526811),(164,8412728724089973891266),(168,819723307741085722),(174,1103503417291497651),(179,121508719665298),(186,55011880825203146730364960),(203,4722659249284238778385),(204,4612122903329330561053),(207,4612122903329330561041),(225,873790146729820294),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(249,100067236446375),(250,95668787273862),(251,100066833784966),(252,41376765180736017378815580162535202903),(258,5756032695184392372239),(261,481941790816600143),(263,12483739734),(265,12214788182),(267,2170465435547780508135207559380998),(269,2150183021712667094620374800023562),(279,837765199746654346),(280,1053944579064430763),(281,56826413405907541311021203),(282,1053944578930204810),(283,1053944579064422538),(311,788223404620783751),(319,616563056637872157412197679264),(343,123708011577489),(346,9224218816400803995787),(347,36272091640008663909163026),(348,11289920815357093109778),(359,837769598330101906),(360,9187505476087978492073),(361,1089973376486105234),(364,12886425686),(365,6847300826242774915735834211810475088235067691221867491318314419385270289),(374,68915893012521213693763723),(375,38690016845524641283047447),(387,67706265797750281382133777),(389,5756032717176168636448),(404,67074169126954),(409,5030592233855759077546064716947488),(434,105565801365660),(435,621516630036106096921072386182),(448,64877025058838),(451,194621209395299),(456,14794739153262386675778),(467,123152752271456),(470,119309226336310),(472,13826064583),(473,62871780481844321750990982),(474,13826056326),(475,891353100413989290788501389350),(476,9224435015573008933037),(478,999912930286878854),(483,16711819465),(487,1049431081818857606),(491,128657893744736),(496,113263389532298),(497,128656552321162),(498,128656686538890),(499,12953550881),(500,1126029113016328365),(501,8228094636420488208523),(516,1126033512673779925),(517,8412728726838417309849),(519,58829241442374),(531,8191291231262544814215),(537,67706930150771607084916768),(540,9187505493132019597506),(551,8412728724089973784721),(555,1026937277300359313),(561,14228807826),(562,16242073746),(563,869298643206905942),(565,9224493566767822184658),(621,15034196124),(622,8191286722711960797323),(647,125903880405126),(648,1094498417932353582),(649,1982691),(650,1917155),(651,8744783633163631526082),(653,123708011675805),(658,8929043849485605928986),(664,16241319991),(669,136355079848104),(673,70376663900239),(674,534853270023877722919169892497),(675,549497984988602410),(688,269902968788123804504984715298),(692,130307833176236),(709,14905523218638552064018),(715,14564352155),(717,134704335896755),(726,544999333096251417),(727,136905037045961),(732,136355885498548),(733,134706416484532),(734,136355885252788),(746,316950433453568352311151394848),(747,100616454275086),(777,7121280980950168371356),(793,1026944424327389378),(794,14351864145614343323654),(795,14942159955973048975366),(796,14315123789751604543522),(797,5050884559977448772069167811788957),(800,3318037),(801,14499591230488700059682),(802,616563056637872157411526312093),(803,2776747707273948810177780176028313846633201751),(804,3285347),(805,1126006022265520301),(806,1126029114627186893),(807,3186995),(809,8264965602168368226400),(810,16711983320),(812,80273610948710),(813,58830046748701),(814,1053969871456149712),(815,63227824889878),(816,1089951383434608754),(817,563016480385064992),(818,702641815480746012),(819,1121524411998199942),(820,262466865186225991416331452422),(821,1126034609567867050),(822,1116972981198831736),(823,1053922586415644778),(824,338951480554531665048780619506951706296352),(826,123709555335328),(827,9224475522130125430938),(828,269902968788159846498022473772),(829,136355079839911),(830,752161614132011022),(831,83569729347617),(832,8191291231262410662027),(833,47832715468825),(834,53331615760401),(838,68725987016736),(839,134706416525492),(856,684627416971264024),(857,1121529363693248692),(871,47832514355250),(872,1013423729370775712),(873,70730351779220016003121353),(882,113257147383855),(889,576529479498580071),(890,614091407615175588478832771220),(892,819735405792378934),(894,837749804301860922),(896,864771402066083904),(897,8634076139976448901318),(898,927821796849270862),(900,98967590600790),(901,1008886590141939808),(902,63228093325386),(904,531472590289027127),(906,128658431410380),(908,1126034063570518228),(910,576527830432440423),(912,98967590600828),(914,75264044999737504878420162),(916,96218677125259),(920,8264843959346145976352),(921,517964540521439261),(923,136904768463029),(924,134706416558269),(972,544988885588344857),(1025,1026942225639678146),(1026,8634076139426289926282),(1027,495422350444281873),(1028,292187098531859826960205537327),(1029,1117015863091576921),(1030,3959685142),(1031,9150422796067836272662),(1032,136904030486741),(1033,950361788171845811),(1034,123157785346075),(1035,53332220182593),(1036,12483084315),(1037,70376663924795),(1038,79171682689039),(1039,137454793089219),(1040,1026940026280878283),(1041,564567761303963822196887404686),(1042,8412670175645416308881),(1043,1058448728514674830),(1044,4058747597217511890986),(1045,100617059221639),(1046,100617059246215),(1047,941322697374892064),(1048,47832715681824),(1049,436896996973305911),(1050,100617260572819),(1051,12282380311),(1052,8191286724913870004363),(1053,991351),(1054,2031735),(1055,3959685134),(1056,53330676506638),(1057,136351656632407),(1058,16644489335),(1059,481917598943272974),(1060,123158188392481),(1061,8965991420966902775942),(1062,282280554095039643588122443794),(1063,9150639028231028170952),(1064,109962371203209),(1065,1126029111204356235),(1066,15704383574),(1067,725165861937872960),(1068,129757943177423),(1069,12953444512),(1070,8412710712440176263344),(1071,80273610948694),(1072,1121520015226888345),(1073,12953395360),(1074,68917073752776663471751321),(1075,12483256378),(1076,1597563),(1077,15033958529),(1078,80273610948732),(1079,869296994744795292),(1080,75566829420063624551432251),(1081,16644014199),(1082,1117005969500332110),(1083,100065961238662),(1085,869298093920985248),(1086,1116998272918667321),(1087,100063880601687),(1088,1117015865104736310),(1089,1121529912374952103),(1091,2434136757675242939008448914014232),(1092,136354475204704),(1093,7121294490094010843182),(1094,4722929496602459209788),(1095,9150233632238431633424),(1096,136351925067834),(1097,1013429225385042039),(1098,137455262802098),(1099,1004406083547447435),(1100,67706745750898610778406958),(1101,1058448728581857446),(1102,1062978718233223343),(1103,8264717872852311474223),(1104,12953551023),(1105,16779059407),(1106,136352327803005),(1107,123709084893262),(1108,106114751365166),(1109,16644833409),(1110,136354475802753),(1111,67103057766500568564629638),(1112,106115489964192),(1113,13423403142),(1114,66497229585940075653529739),(1115,103916131229862),(1116,15704998011),(1117,8154433764212744593544),(1118,16644874359),(1119,136905574064341),(1120,133047752777811),(1121,85766269542459),(1122,576529479699947630),(1123,927847088032440384),(1124,783706608773414958),(1125,7084081197443707306006),(1126,13825335382),(1127,8634085096041432768608),(1128,116560246309013),(1129,123155772080155),(1130,137455262802130),(1131,842269899086766219),(1132,932347939015483531),(1133,127557309145261),(1134,8302039232654567858337),(1135,1117022465262223528),(1136,1130538209128112274),(1137,869295345141883022),(1138,16241320039),(1139,85768752554011),(1140,102265051201563),(1141,9224218816401341063338),(1142,2040037),(1143,102816619372691),(1144,14564270256),(1145,1013431976244936864),(1146,1053965469784858720),(1147,15033663581),(1148,1126029113016426669),(1149,4353823450300854616089),(1150,4612231017210057261081),(1151,562985691307573277),(1152,4612167936026263920666),(1153,9039913525041905909856),(1154,38690090871222504845148185),(1155,517946946456313882),(1156,6494024117452704669832),(1157,123708951314567),(1158,130307833036972),(1159,4058765613814977445902),(1160,43432856993809),(1161,8596759265629327753272),(1162,57128497300361709953925264),(1163,4722929496602458939421),(1164,8191291231259122057351),(1165,4501523500931586908202),(1166,53199193063047703353057306),(1167,8633913992245169733770),(1168,1126029113352102058),(1169,614076294640081469416294285344),(1170,797207507151323168),(1171,5030592246247912951015146403848224),(1172,932341891634348167),(1173,1116976274834137143),(1174,106115355713692),(1175,9150422825756194070571),(1176,1026937277300465858),(1177,4058747597217444741134),(1178,1126029114626760843),(1179,1126029114626662539),(1180,4722911454162376327200),(1181,4722659249284775673885),(1182,1058448728581857422),(1183,4058747597217511890958),(1184,531455546046693401),(1185,103915594293390),(1186,96218677321870),(1187,851250702679670816),(1188,1089984367642452046),(1189,95668787273865),(1190,62870636450401943523360824),(1191,896313094212731014),(1192,12282150963),(1193,9150449786876590481433),(1194,7084252354570109820987),(1195,1026942225639629000),(1196,1117022465262485704),(1197,32437740740630),(1198,85769356435484),(1199,35667370430758769427669039),(1200,36876591452328369815248951),(1201,136903694622889),(1202,123708951314630),(1203,1094477526070509718),(1204,9150598492535645274264),(1205,9224466514380846350490),(1206,819740902343499808),(1207,12953428128),(1208,4543722796107627665462498278694959),(1209,1013431975439237276),(1210,4353895502396998934550),(1211,85767678812187),(1212,436884901674221593),(1213,133603213631638),(1214,1126033512673812693),(1215,67707557569739948162424879),(1216,819750799357165583),(1217,10402136086),(1218,47830903504921),(1219,1094498968359362743),(1220,100617461874835),(1221,562985691509047322),(1222,436896998114123801),(1223,576527830633832558),(1224,563017031550353505),(1225,549502382632525850),(1226,9187568541327712329888),(1227,391845605321973785),(1228,544971293066723360),(1229,129757942915241),(1230,167633783123323446430207380756172180528038812156698656),(1231,4390761989290101833751),(1232,106115489833113),(1233,6174621755),(1234,16309272763),(1235,702645114417455128),(1236,70427603630808318149271692),(1237,68725986902042),(1238,67103057766500568564818064),(1239,999913480378343563),(1240,53330676236302),(1241,576527830432210991),(1242,576527830633791591),(1243,9224471048769685119159),(1244,137455598461123),(1245,12953321617),(1246,67404698835511979269128346),(1247,2147721238),(1248,43432856961041),(1249,8375353294700285845542),(1250,41376765180736319610189414626409324631),(1251,136348032778350),(1252,8389279773),(1253,16309379294),(1254,111611974123661),(1255,53332152631321),(1256,619043469044415206315850285190),(1257,576514084523212829),(1258,47832447057946),(1259,14564352146),(1260,8966176068551893532811),(1261,38690238458675444352000025),(1262,576529478290440224),(1263,106114214789265),(1265,97318457368710),(1266,75263601840979988619952188),(1267,74055119171099181291208843),(1268,70377133752430),(1269,106114617442449),(1270,4722929486155286315037),(1271,100617260589203),(1272,576527830432407631),(1273,116009685147786),(1274,100616656593031),(1275,106115422724249),(1276,576529479699906619),(1277,8375353294700285845574),(1278,4464643520833666621462),(1279,563017027590438941),(1280,4722929468561154244640),(1281,563017027993165874),(1282,999913480378728583),(1283,123709823844559),(1284,8191286724910715617415),(1285,68725651423306),(1286,123708011675801),(1287,8191291231262545084610),(1288,13356163207),(1289,576527829895536727),(1290,100617260744872),(1291,100062068449334),(1292,9187523509178252787884),(1293,67076383981627),(1294,4353895520541424107599),(1295,563003285641371680),(1296,130306155225248),(1297,9596829722),(1298,47832715493401),(1299,116010759110803),(1300,67074236309546),(1301,8191291231262276378759),(1302,563017030140837962),(1303,616561544299848378675719577753),(1304,30238516133913),(1305,8670969628123868012738),(1306,71032804631083553853604034),(1307,100617260572807),(1308,9224493566766748197045),(1309,9224493566766748180658),(1310,4462635249165255837419295248351370),(1311,16712106073),(1312,9187577497391689596960),(1313,75264598203852396776095776),(1314,576529478290374688),(1315,68727396483169),(1316,544971293066526745),(1317,977351494393888800),(1318,136905573965977),(1319,35667370430758769427931215),(1320,9187577552375861838018),(1321,73752592536779443454320793),(1322,5030592235367248497047066456547360),(1323,9150422813659485626426),(1324,12282380423),(1325,9003074082841143410888),(1326,576527829425643599),(1327,576529479699849295),(1328,436899747295928352),(1329,22655773365655007220588643691090289257302530457687),(1330,576527829895405623),(1331,68917073730263064254103705),(1332,47832447057949),(1333,70376663924843),(1334,1126033512673460370),(1335,121509995192496),(1336,1126033512673747122),(1337,68724443275293),(1339,869289846577012881),(1340,137997300187246),(1341,14564352151),(1342,1013431975707648145),(1343,8117414157133615824923),(1344,576527830633791543),(1345,810743601982406702),(1346,619043468453849145890480554010),(1347,5838708761),(1348,770176012641493006),(1349,47833118097433),(1350,47832447057934),(1351,576529479699906667),(1352,16241320023),(1353,100617260769449),(1354,1013431976714690720),(1355,9150404751430072582169),(1356,9224430485583491883162),(1357,137454054777041),(1358,68727194968093),(1359,563016480384614425),(1360,62870636450404142815084604),(1361,50583038287901),(1362,4243233079294843084879),(1363,8191291231262612193419),(1364,70730351738687069399638216),(1365,70376663965806),(1366,52896777140706607834300448),(1367,10133700634),(1368,66526292623385),(1369,106115422748829),(1370,563016481592844317),(1371,7158129430352400441490),(1372,70376865292398),(1373,11677851727),(1374,15944663572494),(1375,2147721230),(1376,43432857018385),(1377,563016478237302816),(1378,269902968788159846498022473789),(1379,117269494144196338226946082),(1380,576525631207882859),(1381,8928800659506056773718),(1382,128106058031264),(1383,4612230989720387518496),(1384,106115422855328),(1385,128107131969696),(1386,136355280969901),(1388,47830903496718),(1389,576527830231138407),(1390,85217990074400),(1391,129208186962093),(1393,137454054776993),(1395,544757697290793403921059741836),(1396,53332220059677),(1397,106115489857681),(1398,63227824889881),(1399,698125016478736434),(1400,1818747),(1401,136355885252797),(1402,75566792792319196128297106),(1403,702629717429641248),(1404,1058449279075721355),(1405,100615717044371),(1406,68917073752787110040453280),(1407,15772401851),(1408,8302030245248871440545),(1409,10133700622),(1410,133603213631654),(1411,75264044941185760913391789),(1412,9187505488733100589209),(1414,16711876809),(1415,71032952218554089573294274),(1416,549472143847800861),(1417,75566792796825545340256426),(1418,842273746773524627),(1419,136903694917813),(1420,9224214310602556022938),(1421,134706416484541),(1422,7969754636150751019153),(1423,8412728729037172129949),(1424,977334451627892768),(1425,564568668182813988854263464093),(1426,136905506881717),(1427,16779051214),(1428,1126002723327918234),(1429,9224493566766748229813),(1430,9224466514930870706330),(1431,53199119357155448965939336),(1432,106115422879917),(1433,1094477526070575272),(1434,16711950537),(1435,819740902410608672),(1436,999918428248203466),(1437,75566534713553545852207242),(1438,819754099772031030),(1439,8191286724913869758603),(1440,1982587),(1441,70376462573671),(1442,9224218816399394660499),(1443,16711491673),(1444,1126034609567867034),(1445,8191291231262544846987),(1446,8265010636517455102096),(1447,563016481593065532),(1448,58337349238422802915295372),(1449,136355213869229),(1450,128658431410379),(1451,8670969628123868012742),(1452,900812295659192457),(1453,114362162716832),(1454,1094477525197996179),(1455,896281202939060246),(1456,100063007858742),(1457,9224214309502306197658),(1458,1067468022397354126),(1459,128655075172406),(1460,549492486356312090),(1461,96218610016391),(1462,1013432523919581238),(1463,71031845175179849388621963),(1464,96218677125262),(1465,9224430486133851676826),(1466,8670911078028834889870),(1467,837769589873180694),(1468,96218878656654),(1469,819751350858530950),(1470,8633913992795529773222),(1471,75264303285685782591512770),(1472,96218408689806),(1473,1058467972182835371),(1474,70730351734181270345859210),(1475,55011880753130709352628256),(1476,9224466514930870689962),(1477,9224430507025847632010),(1478,106115020095645),(1479,564568667629312561060009681041),(1480,128105319817350),(1481,549504033108009025),(1482,7121294492848293650486),(1483,1121529913046163637),(1484,8264961085922410684448),(1485,1126003273486385299),(1486,544755278406032920444406988938),(1487,549497984585949210),(1488,75566792792319196463841419),(1489,8265082710607321956496),(1490,864795044317855900),(1491,873796744135131270),(1492,75566829861463123251609746),(1493,68727597850734),(1494,752166012648308758),(1495,4624869764775942602002249773301894),(1496,127555161399467),(1497,614076294640081469416294187040),(1498,73146875099734884410867846),(1499,1876088),(1500,12953542829),(1501,35667554925223303713710118),(1502,63174011891699337045311656),(1503,6530723931569323991072),(1504,4501487472134567903279),(1505,73146875099734884410867855),(1506,1053964372488560782),(1507,4624946529753796700167508703051933),(1508,4722659249833927507985),(1509,128657693171850),(1510,15637995654),(1511,14564253830),(1512,136905037054153),(1513,1126029114627170474),(1514,5608458764584948547600),(1515,1121530463943221474),(1516,113259361722383),(1517,43433863675926),(1518,37887521320256606390777649901641719919),(1519,106115020071065),(1520,4353823444802960932889),(1521,927843788289327131),(1522,1126029114626908330),(1523,576529479162847287),(1524,68010268680585699823026331),(1525,8929251051358054056050),(1526,8412584591307564245127),(1527,837768498281513018),(1528,8412526042313250930856),(1529,56826413423925238221193362),(1530,133053121749079),(1531,75565021909394468820607146),(1532,75565021909394468820607149),(1533,4501537042520552955954),(1534,864790096045736000),(1535,5030490721562947647835611845025824),(1536,128658431148204),(1537,1126002723126616218),(1538,105558418448448),(1539,14832787602),(1540,6862977020473640075402),(1541,9224214306203972616334),(1542,10469777501),(1543,136904902574249),(1544,8560316194625559216304),(1545,1008908581582118970),(1546,8670987641421523443850),(1547,563017030140837914),(1548,58034195302167282289475616),(1549,702631917124255776),(1550,106115422920864),(1551,9224430507025579335855),(1552,14832705692),(1553,8560131520100318937254),(1554,96768768532615),(1555,873798944836411558),(1556,129758144315562),(1557,1126029114626924717),(1558,8265100726655300206736),(1559,824256600223375531),(1561,16443531443),(1562,68917073752787110309036226),(1563,8154037410059590205500),(1564,4722929493302045007927),(1565,111612913737874),(1566,1013423729169260689),(1567,125909114495063),(1568,123155503849561),(1569,136354475475033),(1570,562985691509030944),(1571,106114617516192),(1572,1049453623887872142),(1573,53331817357341),(1574,927825092632322126),(1575,134702456807590),(1576,8634085116382599127127),(1577,68916446414847823563841704),(1578,96768768655499),(1579,1089973376687440038),(1580,941344690761965702),(1581,123709084262415),(1582,9261355500028149792934),(1583,128104850071694),(1584,70428120279262218010345606),(1585,1121524961888272553),(1586,127558382452825),(1587,619028659481759488027248484486),(1588,564567761451560293335060512962),(1589,869294795721678902),(1590,11677851755),(1591,53330273755153),(1592,75264672202539662455619765),(1593,7121262966551994310710),(1594,1116992771736944750),(1595,900812294585450633),(1596,7969808679346547925128),(1597,927841582420713487),(1598,10133651470),(1599,576527830432440367),(1600,932341341543014539),(1601,616555801939071663091001532552),(1602,9150634491642830332052),(1603,123159866613912),(1604,106114214731921),(1605,129204361732238),(1606,68723436568605),(1607,122051562577953),(1608,4612235521359776063548),(1609,576527280475299919),(1610,544988887132012576),(1611,576523981403381807),(1612,9224489063168194543794),(1613,128106460790951),(1614,927820696397815889),(1615,7600761199081552486428),(1616,8744810635517526139046),(1617,130305752514731),(1618,564568668182813991053353828508),(1619,824256598545416326),(1620,9150652542326297428136),(1621,15369617519),(1622,96768768458791),(1623,114912791191690),(1624,1126029114828669134),(1625,137454725931214),(1626,869291496851218574),(1627,73146875086226835918618791),(1628,621519046707054613074659360936),(1629,1876144),(1630,113258019872839),(1631,74962108706231131907154087),(1632,12282093703),(1633,111608618172442),(1634,67103057766469778748882970),(1635,7158129430351393734795),(1636,1126034063570518237),(1637,75566571647587284057178284),(1638,1121523862846480534),(1639,8412584591307564245134),(1641,1116991675178483832),(1642,1058467972115447947),(1643,1089994261569142806),(1644,1099011914976608434),(1645,66528306159702),(1646,133049028091990),(1647,137454054678689),(1648,4501501009324950544426),(1649,85772310077578),(1650,1058442681200779430),(1651,106115422871709),(1652,1049431082355728518),(1653,941366132379713688),(1654,62871780364736984255660168),(1655,1053939081372049575),(1656,68915893012529460567990440),(1657,8412584595155787833512),(1658,68915893003520062289993895),(1659,75566571647587285466480783),(1660,136905439584425),(1661,12953551017),(1662,824256598813925514),(1663,563016481592803357),(1664,1094478076094898346),(1665,75567014405478248219074740),(1666,1094477526070599854),(1667,9150675030637351862389),(1668,85772309971079),(1669,124806650757288),(1670,8412557571359201657000),(1671,564559297457987292910505246854),(1672,8412526040113757872262),(1673,106115422871725),(1674,106115489980585),(1675,41210997047043860971596701347173515398),(1676,1013429227063165089),(1677,75566534569430661262082223),(1678,8670843516337842946223),(1679,8191291231260195799175),(1681,6899906541816393212058),(1682,68915893003520062491336849),(1683,6936818042713054355603),(1684,133603213631623),(1685,8412557571358731862166),(1686,8412557571358731853959),(1687,74961665642069549325713440),(1688,1062978719843836074),(1689,544998782669103126),(1690,41376744821572619986598604695967842457),(1691,9187491977930661314694),(1692,1103498469489172659),(1693,9224214307853374431371),(1694,824254950485901447),(1695,6899906541816393212043),(1696,9224214310602354802835),(1697,136905439903924),(1698,619041052373462164020567072902),(1699,4722911471757045719072),(1700,8302034751046783672473),(1701,123708011577497),(1702,73450582312183786861117594),(1703,810742502202212376),(1704,1053941280395296874),(1705,100617059377302),(1706,43434668982289),(1707,9224218816400804126867),(1708,68915929865476964667949194),(1709,75567014405448560801054888),(1710,927840490828922958),(1711,792729753094529159),(1712,869290946759827591),(1713,4243233079294842822703),(1714,15704383535),(1715,495422350444249105),(1716,1008919573410086987),(1717,684603224292065306),(1718,6715407572583236853894),(1719,10200997911),(1720,4058752127206894788655),(1721,517946396499173398),(1722,8633913996085943459883),(1723,1008905284121591904),(1724,544755279439118145865691332752),(1725,70729023428980979902242951),(1726,102265050841115),(1727,579412160151577621492919500967),(1728,102264782405655),(1729,12215058455),(1730,123154966257689),(1731,564555065922452710034360025104),(1732,1026919682631073894),(1733,98967590600806),(1734,4058747597217511890961),(1735,56220363769801333514043439),(1736,25840670973969),(1737,66528171712537),(1738,100616992260147),(1739,4058765613815044628497),(1740,481917598943272977),(1741,127557241798801),(1742,13087752347),(1744,8929233008368617898080),(1745,8966176069101918019757),(1746,1010194739574902038924224159782),(1747,576496490458308633),(1748,25840670916625),(1749,74054934573054055740252334),(1750,495439392941662246),(1751,43433930907686),(1752,869298093920878737),(1753,15033393248),(1754,8265010643114323083286),(1755,554661217604986372478236524689),(1756,1008892084880941089),(1757,576527830432407599),(1758,123152752181295),(1759,9224471048768611377335),(1760,869298093786661009),(1761,463918595744325646),(1762,50582501416986),(1763,792729753027199111),(1764,25840670949393),(1765,32438747398161),(1766,9597050912),(1767,398662939412611486696004321312),(1768,927811900170747990),(1769,619041655655681274726556475562),(1770,8928800661154585960534),(1771,810745251450986582),(1772,100616455266439),(1773,837770148085809267),(1774,9224218816401206624403),(1775,6899789433930282745942),(1776,13623853115),(1777,7986659383),(1778,7969817686545534189703),(1779,1058442681200525451),(1780,9224430507023834407051),(1781,932341891634380939),(1782,70729798237268071574225031),(1783,932345739992227975),(1784,68723839295530),(1785,797205857883873312),(1786,136905574064281),(1787,562985691509096480),(1788,129757473013905),(1789,98967926202454),(1790,127558450012336),(1791,563013179702468663),(1792,4612230989720387510304),(1793,1013428677307007121),(1794,58035413048526161824653461),(1795,564568668182813981154997411985),(1796,564568668182714883271296229521),(1797,43434669105184),(1798,106115020251311),(1799,927788804386013201),(1800,13490323593),(1801,436884902009765920),(1802,128105319817359),(1803,9187523509178924023961),(1804,1013430876934242449),(1805,75264044999734755562373296),(1806,564568668109027014758045581457),(1807,75264044999740254395580576),(1808,68917073752787108832157841),(1809,74960485185556819997065248),(1810,576523981403512891),(1811,576525630872313915),(1812,32439284244505),(1813,7449788463),(1814,11677851734),(1815,4612231017210728423483),(1816,127557241938065),(1817,873798944836411561),(1818,563013179299782685),(1819,8597209675625615868073),(1820,2596457951153937265092541393895456),(1821,4612231017210392879163),(1823,75264044941178063124013201),(1824,98967925956694),(1825,62870636653085369849487502),(1826,100617259581466),(1827,1089941486756020327),(1828,133049028108374),(1829,6752197464743073595478),(1831,1116963084520185903),(1832,16241320022),(1833,66801121247810366739685512),(1834,8929061901823508865193),(1835,616563056637872164009267445920),(1836,85767678861345),(1837,616563056637872164558351892637),(1838,837757502158413910),(1839,869295345343275176),(1840,1089956879851757596),(1841,136355683164247),(1842,136347495702621),(1843,13825335343),(1846,8634121164425769902251),(1847,38690090632498186805313553),(1849,391843407305375761),(1852,58035154532873960807596064),(1854,100617126535303),(1855,8264843959895968981024),(1856,1094477526069411866),(1857,100617259581454),(1858,1126030211521290394),(1859,38690016989657423692431389),(1860,576529479699882031),(1861,783696712094892135),(1863,136903157743785),(1864,1053912689737121839),(1865,1053937978907246710),(1866,38690016989657423692431386),(1867,16711876777),(1870,9187320818606443684009),(1872,119305401016352),(1873,12214788183),(1875,576529479565582396),(1877,316949526353276192527334244381),(1879,391856601981902880),(1880,58035413053035810242527388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577878,get4 s2577878 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577878 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e356801b1001 0x684000817f0266 0x136c00082c703f2 0x6037811f00de) (w 0x4099c1a309b5 0xe9c532400180de 0xc1c11487d30be2 0x6840aa833f0d3e)) (q (w 0x1f64311817f02c2 0x7e6037800110d6 0x7e60fc84db00dd 0xcfc02281f11131) (w 0x5840aa89710606 0x191c2f281b9023a 0x1d34163865302ba 0x21ac3ec862303f2))) (q (q (w 0x249a0aec06f0002 0x1f4a0fcc00102fe 0x5545314307992e 0x5740fc84db0342) (w 0x47c03780010fb2 0x6037813300de 0x1be31089b30dc9 0x11dc08fc3cb0969)) (q (w 0x161a099c5e50bc6 0x57622585350546 0x8740fcc28904e5 0x24ac54b86b4865b) (w 0x24ac4a986b8874f 0x13261128be4886f 0x136e14781eb04e9 0x16460ef800d1ab1)))) (q (q (q (w 0x191e008800d0289 0x194e2fc85fd0fed 0x24fa345c82f0b0d 0x1a863e186978ae6) (w 0x11403c82810e96 0x1f0c4728dba8dcb 0x1f2c2f986e50592 0x68434e80450c62)) (q (w 0x18c409d89ec8dcb 0xd4c2f987bd099e 0x1c6e3e5813b8dc2 0x1dec372817f0ef6) (w 0x1a82372c0010f7a 0x68434e828100f2 0x4ee3bd817f0276 0xd740bb812f1a69))) (q (q (w 0x225c6d582030e12 0x47442f85e50bd2 0xbfc17e8a5901e6 0x1f2c09d874b11de) (w 0x43c9804502fe 0xa8c087413b8dca 0x22045c346a1853a 0x1e961ef855a8dcb)) (q (w 0x1e92417c9d30dd5 0x18823d2c623045a 0x17f43e948799d2a 0x39bc6e7869c910b) (w 0x1dec0bf874b10fa 0x19e244cc7cb0f92 0x163c31083510a7e 0x33742df83710c16))))) (q (q (q (q (w 0x1e4415482c90f8e 0xcea1a8c7cb0f7e 0x38ac71c83431512 0x127c250843506a2) (w 0xa0403c84e909d6 0x1f2c26685f30c46 0xd4c7158e3886a3 0xd4434e81a10dc2)) (q (w 0x1f2c2f984cd1132 0x1ef43e4877b02fe 0x11409d88ad0002 0x14d415185808277) (w 0x12863f28bea893f 0x188c68585910aad 0x22662638a4a8a7f 0xbf2456c431102d))) (q (q (w 0x1c00689278386 0x254e2e48aaa9257 0x23424b8c4cd0d59 0x188c74249d38902) (w 0x292e029814493c3 0x19de311835b0ced 0x1f22531cabf0de1 0x191c1a04a759cde)) (q (w 0x1ab2323c6230b22 0x1e412e86931be2 0x1d0473986929513 0x2a5e0228a89107e) (w 0x2b5e09f860110f1 0x2b863a08be70ee9 0x1e4082880d0d25 0x2a343a04ae59302)))) (q (q (q (w 0x2b960228ae5107e 0x1e42e8881b0d25 0xb624c0c0451302 0x2b9609d817f15ca) (w 0x5e43ad825d1be1 0x15cc3b6813f13aa 0x2b5c570425d808a 0x23dc5cc825d1617)) (q (w 0x1d9a12ec2d910d6 0x9725c3c74d1062 0x4ec0bf8ae50342 0x2b9609a817884bb) (w 0x1d0a5ccc25b02f1 0x1d740bf8be79062 0x97609d825d05b2 0x18845f5c5730ed9))) (q (q (w 0x36a2618c7750be6 0x1dd44cfc4cd133e 0x1a4c16c817f1862 0x21e2618c13b008a) (w 0x4dc3ba85f317d6 0x5fc6098c978dae 0x7ec4434cd185b2 0xdcc131834b069e)) (q (w 0x68466841fb86e2 0xd2e09d80451862 0x1140bf8a89107d 0x1e44b88ad6869f) (w 0xd3c443c045107e 0xd2c09d82d902fe 0xdc409f8b98869f 0x2b5a544c0451186)))))) (q (q (q (q (q (w 0x684544ca8911ee 0x4ec16c817f069e 0x1724376434b8696 0x157c47b8610869f) (w 0xa0434f85850342 0xd1c1b8827912fe 0x114300817f0fb2 0x25fe09d834b0ece)) (q (w 0x6845cccae50dc5 0xd1c1b882810d3e 0x1ebc04187d902fe 0xd2c3b3804512fe) (w 0x12644ee434b8276 0x30c620b858492ff 0x1dd2668c207054d 0x22e43104d218d1a))) (q (q (w 0x20fc12d8c449a6b 0x367e30086211ab3 0x296408e86670bd1 0xd2a6e7c2ff05fa) (w 0x372c34a434b90d6 0x32343c54df182fe 0x68436c8dcf0552 0x1d7412e80451be2)) (q (w 0x306212ec13b0696 0x1140bf8df10342 0x9743c484990eba 0xd2c3be813b05b2) (w 0x19f4181413b90d6 0x1142b9881c84bb 0x20760c98a8c8697 0x306602285730f86)))) (q (q (q (w 0x306402285730ea5 0x225c0e4434b8696 0x188c1648d2914da 0x11403c89b09833) (w 0x1fbc57c86589b9f 0x188c19e82bb17ba 0x23bc022856f0ae6 0x18c44a34bdd91da)) (q (w 0x373c0978bdd0326 0x15cc1a586a50502 0x17cc3ad434b808a 0x4142e6862117bb) (w 0x1a5c3a54dcf8c62 0x64c0bd82811b9e 0x4143a94df180f2 0x1e40c9817b1c73))) (q (q (w 0x37c66f887c31be2 0x2e4a71ec5f30d59 0x37c434e86910ba2 0x1146f88e3d008a) (w 0x18c44f486ac9be3 0x39a65a086209c9b 0x384e14081931c25 0x39ae4728a910f85)) (q (w 0x39ce5a08e718c42 0x18c470983431832 0x17343524e7591de 0x37c473a869d1c9a) (w 0x20021a5c0450696 0x25fc3ac4df19cf2 0x1e40c98631151a 0xa040c986311be2))))) (q (q (q (q (w 0x37c453a874a9be3 0x13a26f8c1930c62 0x1a74355849912e2 0x25c60c986311be2) (w 0x125402487e905b5 0x13342748499092e 0x6c0c980450c62 0xd443e4401b8326)) (q (w 0x25c40c986310036 0x1a7200dc0450696 0xd2c0c9801b111e 0x26c409780168037) (w 0x18c430e87f50ce2 0x1142b980790326 0x12603c881c802f 0x1d3c37b81fb0da9))) (q (q (w 0x5c02481930c62 0x114089828100f2 0x1a4200bc5d30036 0x64c02280170616) (w 0x364437040178036 0x11400b80498d3a 0xc2a00bc01b0326 0x64c3188a750326)) (q (w 0x1a74534868885b7 0x11400b86e505b6 0x5e00d81930c62 0x8f41a986db0cf1) (w 0x16a4305860f0a32 0x125421a85e50fea 0x13a42758493092e 0x15cc2b78631181a)))) (q (q (q (w 0x8f60c980450c3a 0x7ea16dc63112a5 0xb6c38b86ed0fc6 0x8f470983431832) (w 0x1e414082eb0226 0x174c0c980450c62 0x2afc37041fb91de 0x11403c81fb047b)) (q (w 0x25fc37841fb8326 0x2afc0c986310dde 0x8f40c9804500f2 0x64c022807903f6) (w 0x8f62b986a483f7 0x4dc11e8e3d10f1 0x7ec34484cf0d3a 0x5c0c98631008a))) (q (q (w 0xfb456240178036 0x12fa00dc60b0c1e 0x1f6c00d8383070a 0x13ac2f287f50b52) (w 0x13a424a84970926 0x15cc30e81930c62 0x1fd200dc0450ade 0x15cc00d81fb899a)) (q (w 0x12e40bb423d808a 0xb6e14e8e428503 0x57416d8a430e41 0x2e4c2f98b410896) (w 0x2752185c1930c62 0x64c1858b930972 0x19dc2f2430b80e6 0x21e4249812f0697))))))) (q (q (q (q (q (q (w 0x290c3ab85f90cbe 0x57416d8b3d142e 0x18c4039830b0896 0xc2e0c9817b0326) (w 0xc2a1a8c68d0eb5 0xa04274430b9b9e 0xfb611e8b928503 0xfb421ac5f30fe9)) (q (w 0x8f6751823d0616 0x1882185c5f30f95 0xfb618586311c56 0xfb224ac06b0171) (w 0x11411e874b1bc6 0x125e606801a847b 0x64c5c985f315ed 0x2f7443c4497892e))) (q (q (w 0x1b5409b84cf0036 0x6e0c98631092e 0x174436a8a171d0d 0x8f431881930036) (w 0x2afa00dc0170276 0x6c38d449780e6 0x5c0c9813b047a 0x13a424c87f28037)) (q (w 0x64c31884cd047b 0x64c31883728973 0x19c418788008ce3 0x1142b9825b0972) (w 0x2e4c2f988008973 0xa0431046798932 0x64c31884b90cf2 0x12e60c98a8d020a)))) (q (q (q (w 0x22043ad8193143d 0x12e600d88450972 0xfb233cc0eb024d 0x6c42280450972) (w 0x343450a401b89c6 0x112c0ae82db07db 0x330432c44b991da 0x1142b984b9010e)) (q (w 0x72453644b991de 0x1b6e31182c91a52 0x2da372c4cd10f1 0x342c030803503fe) (w 0x29b436d835b06ba 0x188c1648b051832 0x2d045c9471791de 0x1cc38b8a910e37))) (q (q (w 0x1f2c7288a468fc7 0x12e403987170fc6 0x3a0c164871a8e2f 0xb2454887e38326) (w 0x1f8a40ec1931d06 0x3a0c164881d1ca2 0x12e625c81930e2e 0x64c318899d0fe9)) (q (w 0x43c11287ee8e2f 0x188c19e833f0576 0x96c0ae894711da 0x15bc2b981930c62) (w 0x64c55f895c8fc7 0x15cc30e87170fc6 0x6c25c80451c56 0x3a0238bc13b002e))))) (q (q (q (q (w 0x18c443c47e38326 0x20760978c0d0326 0x4bc40e87e31681 0x223e4ec8514903b) (w 0x188c1648a6d0db6 0x25c675586ec92bb 0x2d044b885c91725 0x64c318881d12ba)) (q (w 0x12e4606871711de 0x207609d80170036 0xbfc1648dd50f85 0x1f2c09b817701e6) (w 0x64c318881d0dc2 0x4ec00b801b0972 0x88c19f44b98e2e 0x50c0a086da8e2f))) (q (q (w 0x27d44778d16903b 0x7ec11e495d9a16 0x2c624b8c573047b 0x50c6ef497f8c46) (w 0x15cc4b887c2933b 0x18c4731862092e3 0x2b2c3e449b19682 0x20743188b411362)) (q (w 0x1f2455c87c6903b 0xcf41ae895c943f 0x25fc31182c91932 0x257450f89b112bb) (w 0x1144b8881d0c62 0x1fca40ec1930c62 0xc684495d8866 0x15cc0c9895c92e3)))) (q (q (q (w 0x12e440e87c3008a 0x257602285730036 0x287a4d8c035016d 0x64c3188b4110f2) (w 0x4bc3f14a1f981a 0x20744ae812f143e 0x217a3f1c01b0972 0x290e477866d0866)) (q (w 0x4ac091847b11a1 0x2346018810914b2 0x188c164888f14d9 0x64c4688a4311de) (w 0x1b8421986ee911f 0x64c4478a1f026e 0x6c25c881d12ba 0x5e3f1813b002e))) (q (q (w 0x6e3fc8499105d 0x138a219c10f0c8d 0x90c0b44017802e 0x12e6311835d067e) (w 0x191e311835d0e2d 0x188c19e8af91095 0x1c0088d868e2f 0x2076170810e8fc7)) (q (w 0x138a417c2071a85 0x64c54b488f880e 0xc002814a91a3 0x49c4ea83ac92bb) (w 0xb6a521c0e3143f 0x340a542db8896 0x290e0978a4314eb 0xb6c52180e9143d)))))) (q (q (q (q (q (w 0x23b4097807302ba 0x290e0088a74943f 0x257443b8a1f02f1 0x4bc0c9813b09c6) (w 0x287e00b82d911a2 0x64c318898102f1 0x64c51182da9303 0x5745214a75825e)) (q (w 0xeca521c8ed14ea 0x29d64ae8d9d1876 0x22e43108a3b17e9 0x35c06c822f1242) (w 0xb643118a750016 0x2c24511843f03b2 0x290c07481270962 0x36740c9863111da))) (q (q (w 0x4bc4c0895d10ee 0x1b943ad487785b2 0x1fb2372c61b0ba2 0x64c318876b1b3e) (w 0x4ec43b84e29477 0x359243bca1f002e 0x287e14e85850aca 0x74401884951905)) (q (w 0xe2c2ae87a0892b 0x188c1178495071e 0x49c2638b20892b 0xc030811102d6) (w 0x12560748193092a 0x2c2401b8c710bc9 0x22c32c4a439906 0x359224ac495010e)))) (q (q (q (w 0x2c1178a431242 0x15bc31184950026 0x5742258a1f1b12 0x138c51d80450ae6) (w 0x4ec46880450c3e 0x125643b801705b2 0x18c44c0813f15c1 0xfcc02f81ce91a3)) (q (w 0x5bc07584d9072a 0xc411f824702d2 0x260603480b9017a 0x287e37e8d9f10d9) (w 0x18c44c080870116 0x23e469a4a758326 0x91c05e84231523 0x188c53a80e302d2))) (q (q (w 0x5a253ac0690c62 0x21b2548c6231522 0x2400780e3148e 0x10fc54880eb074a) (w 0x18c453a8417088a 0x1d0253ac06903b6 0x17443728a91827e 0x1c846cf8bee8dcb)) (q (w 0x287a54bc1930c62 0x2a5a50fc1930c62 0x4ec4688a7502ba 0x18c40c982d90dca) (w 0x290a54bc045002e 0x5a46db806b072e 0x8bc4904a4381d2 0x118c28a83a50016))))) (q (q (q (q (w 0x1c6c2d18719071a 0xb942f284b10952 0x28ec54b8a4305ba 0x188c46886e514ea) (w 0x64c31880450276 0x1eea258c01705b2 0x12c43b187491872 0xb643188877092a)) (q (w 0x1ac0b54495802e 0x1b9658683a48963 0x38140b5471b9612 0x223c24a487782de) (w 0x223e01e812c892b 0x2c2438d839b01d6 0x2c2474b88d191da 0x35c41a4a3b91da))) (q (q (w 0xe6421e83b2906b 0x30ec4ae8d9d1476 0x29d641a814b00a6 0xeca54bc47d09b1) (w 0x29d422580b9006e 0x52c61d804d00a6 0x4ec6ce895d106a 0x379241ac495002e)) (q (w 0x2c2438d88d101d6 0x267c310471b91da 0x359444387750d26 0x2c1c11f89211172) (w 0x188c38d839f087a 0x23b40c98631008a 0x4fc74a488783a6 0x21b450f86fd099a)))) (q (q (q (w 0x18c4004800f0026 0x27d438d48d18326 0x33442bf471b9476 0x100c43b499f8b0a) (w 0x1c6c21e899f07fe 0x1c6e02288d1110e 0xe9422280370181 0x5ac0b780eb048e)) (q (w 0x2c242f28a9700d2 0x33040e7444591da 0x38fa43bc981010e 0x21dc0718db7048e) (w 0x23b4222839f087e 0x290a21fc04511a2 0x57450a810f05ba 0x4ec41a871b087e))) (q (q (w 0x1254476801705b2 0x10fe07481228277 0x24aa09dc13b09c5 0x71c4934445821e) (w 0x1c6e1008302892b 0x30340c98631192d 0x64c31880451512 0x4ee00b82d90276)) (q (w 0x8f241ac6011725 0x1142b981930c62 0x8f600b813b05b2 0x21de3ba86630ee5) (w 0x2004443c4cd15ad 0x23442e1883491a3 0x20d60c9863110ee 0x20d243bc92f0ff1)))))))) (q (q (q (q (q (q (q (w 0x5c09d82d9047a 0x4ee2f987ba802f 0x219a11ec30f0ce1 0x17343e846718c02) (w 0x11400b889e906b 0x5c3de883510d6 0x219e249865e906b 0xcec44b8a590389)) (q (w 0x504385489f8c46 0x5c6d9492b8286 0x18ac6cf4017906a 0xbfc0838a6c906b) (w 0x1594129492f8c46 0x1f5a4c0c069044a 0x188c5c5499f9502 0x398c72487c8943f))) (q (q (w 0x17cc2fe87fa9477 0x20262e888089487 0x29d600780130cb1 0x3572540c80302d5) (w 0x1c22544c6df06b6 0xc3c3dc4a9786b6 0x3ac0964ac58e92 0x21fe43f87ca9597)) (q (w 0x1992109cea30425 0x2b8600680070022 0x19e21a7c34f0dc1 0x8044a546798952) (w 0x16041278c009297 0x2be626687fa95ef 0x188c2ab82411995 0x167c40985a09633)))) (q (q (q (w 0x1c6c09548138c46 0x2c862f9878a8e37 0x169c53680d90679 0x2e4e0c38a689717) (w 0x26d25eec5b30bc5 0x36ec3934bf58ae6 0x5c3c1877b0b9a 0x30660c386d88e4f)) (q (w 0x5e00b8b210e4d 0x164e30b86150b25 0x5a194c2150651 0x133c36c401790d6) (w 0xca615483288e4f 0x1d72590c24f0b01 0xb2c0e34c398bf6 0x26ae1e989aa98e3))) (q (q (w 0x1642618cc3111f1 0x171c3a94c97847e 0x61c36b45cb8b96 0x34265ec826299a3) (w 0x17de2f785f70ff5 0x345e087801114d9 0x1a226c3c2151621 0x1fe26c8c1870322)) (q (w 0x43c5364d9d8bfa 0xb7417285a09b3f 0xda428a85a18c46 0x32744f68c9e9b9f) (w 0x4d44884c9f89da 0x377e41f87749bab 0x356e311810f1ab5 0x1a126f2ca430c41))))) (q (q (q (q (w 0x442224df1826a 0x6b44dd444583be 0x384e2e387ee9c0b 0x256a715cabf0dad) (w 0x17d43ff4e43830e 0x17bc3b845fb8bf6 0x10ca2fdc5fb0eea 0x2b441be8cbb06b2)) (q (w 0x6b415289df183a 0x188c65884329c93 0x32c42c84e4d9a16 0x32c66858623143e) (w 0x1ee2728c1830dc5 0x41c0e14e638b86 0x39d617f82fd14b2 0x164a4bbc9770ec9))) (q (q (w 0x1ffc158845f0a1a 0x1dd43ad87fb0fea 0x179424984e90c52 0xda4172817f1b9e) (w 0x23dc0bf820f0666 0x1bc22c9c0170346 0x361e3ba87fb1b0e 0x10c46c3862909d5)) (q (w 0x23dc2c9824f0b0a 0x1141bf817f0346 0x38141a188b9002e 0x8545144593802e) (w 0x164c514c7d30ece 0x164e02283431172 0x35442e8862918fd 0x22e45ef8b950e42)))) (q (q (q (w 0xb9452083329b9f 0x36446c383690c52 0x22e41078dcf11ee 0xa9412380450686) (w 0x11451480170b26 0x1baa199c3431172 0x3644585459394d2 0x1dd46cc86ac9453)) (q (w 0xa9451486290ff6 0x268447b837904f2 0x4147214b0b841e 0x15bc3aa876f0dd6) (w 0x2c2e10789a11616 0x2f7c0d188b11aed 0x1b8c1a483269163 0x1f6410a813f1162))) (q (q (w 0x11458587d30ece 0xcce19988b9002e 0xd842e889910e41 0x22c63388bdf172a) (w 0x3644514862902e9 0x11445888f702eb 0x22c600b8e05041e 0x342c58c85211b11)) (q (w 0x1d4a4c8cbdf06c2 0x30c2514c6e914d2 0x188c14d8b0b8aca 0x361e6c88a289863) (w 0x11445885731322 0x5c1998e05041e 0x1b8c0c187309163 0x1a7c6bb874d17be)))))) (q (q (q (q (q (w 0x83c7028c311162 0xcce27180170666 0x1cc619989a1002d 0x83c1bc82a502e9) (w 0x38146c3417591ee 0x1cc40ba8573041e 0x5d600b80450666 0x5d43a681051b69)) (q (w 0x5d610780170666 0xcce60e8ad10865 0xccc219c0010091 0x392402288ed0e63) (w 0x25b2458c01702ea 0x22c463a830b1b22 0x5d472489f71b22 0x2714199430b802e))) (q (q (w 0x18a445587ed0f96 0x5c4fb830b0c2a 0x1f74398430b82ea 0x1142b989f71b22) (w 0x5c0ba8e490616 0x5fc0d684328617 0x22c61ab8dc08e63 0x25b660e8ad11aed)) (q (w 0x5d418587bd0002 0x10cc1b44175802e 0xdfc1bc817f0346 0x32240e981d50542) (w 0x5d600b8175008a 0xde40d1800106d1 0x35f443c400186fe 0x60c55f430b95ae)))) (q (q (q (w 0x354243cc0790867 0x1c6458c8a3b1d12 0x148c1d1852111da 0xd8439084451a16) (w 0x188c5ef89f71342 0x1a746e587649323 0x1e455f86e8938b 0x271418585730d4a)) (q (w 0x2b5e3388e051b22 0xccc5dc8d0d145d 0xcce4c888ed15ae 0xc2e338830b1389) (w 0x1e455f8dcb0dad 0xc2e18585730d4a 0x29545ff4a2f9b22 0x1247028d9111ee))) (q (q (w 0x38146c88333145e 0x5c0ba899111ee 0x2646637869c8667 0x184a56bc1a310c5) (w 0xc0c347811d160a 0x81c0ff85e90bc6 0xda2309c1d303aa 0x184c1bc837f0e62)) (q (w 0x28ba309c1d303aa 0x40ff82fd14aa 0x364447b81d303aa 0x364402486131912) (w 0x5d41998c8915ae 0xa842224001802e 0x68c4d0837f06c2 0x1e4531804997be))))) (q (q (q (q (w 0x2edc70286ad0322 0x5d4000862d0c52 0x1e463e4001802e 0x32240ff869f0606) (w 0x1d9c1b0813f1aee 0x68c4fb89a106fe 0x234c55e433397be 0x1b8c702869f00f2)) (q (w 0x5d402280010666 0x63435c4001802e 0x126c14040178326 0x367a0bac0fb0c42) (w 0x1b2a140c0111a16 0x33f2199c5c301f6 0x6dc692833d112e 0x184e311837906f6))) (q (q (w 0x1a3e0c681870d5d 0xdec1bc82a5036d 0x234e0418ad88e63 0x1f8a517c5fd173d) (w 0x1e43494a558d46 0x3ec6d44a6382f6 0x1af45f18984957b 0x2e7e26986ee9633)) (q (w 0x2ffe27484cd0f95 0x2f5609f8dcb17a9 0x2f565ea8d8114c5 0x139412a800117fe) (w 0x139412a80011886 0x13a42668c9c9863 0xb842224c7d89da 0x1794476829b1cbe)))) (q (q (q (w 0x34964c8876499fb 0x1c846c3c2bf1429 0x1b3457687ff0536 0x362612a84e9099a) (w 0x34946c4849319f9 0x139412a80011862 0xde41bd817f034e 0x139412a80010e62)) (q (w 0x50444f473199f6 0x1eac3908d0d12fe 0x33f4621497f8fda 0x25fc26684e90926) (w 0x25fe1bc84e50536 0x30c6366849b0f95 0x1cc41bd897f036d 0x25fe27282550002))) (q (q (w 0x184c2748c3f0f81 0xdec4bf81a7181a 0x1cc427282550002 0x1cc65cf88008c27) (w 0x184a4bfcdc90d39 0x2902309c3e719f6 0x34bc2728b9f91ee 0x41af82e511ee)) (q (w 0x303630984e504aa 0x13a424989e51861 0xd0c27282550002 0x33ac2c24c3f8c26) (w 0xd8447b8c3e99fb 0x184c27288ed088a 0x2fba61fcc0d0ce2 0xd842338d4f144a))))))) (q (q (q (q (q (q (w 0x303461f8c431836 0x184c27282550002 0x1b9c4ed8bb6981b 0xd5c22287211a9e) (w 0x4606835506b2 0x276e30984e504aa 0x2d3a606c5c30e11 0x6346a74c1b91ee)) (q (w 0x276c347835f06c2 0x184c27282550002 0x30fe0d3837e93b7 0x2f544e24d25853e) (w 0x349427282550002 0x184e4ed861306b2 0x7fc1038b051a85 0x14d463249c583aa))) (q (q (w 0x447b84e909ca 0x13944ed861304aa 0x2f5447b8d2e97ab 0x139412a80010c26) (w 0x6440c686868c27 0x184c3478d2517ab 0x139412a800113b6 0x276e73187ac8c27)) (q (w 0x1f2c632c5cd0fe9 0x362624d86c49a5f 0x183a6ccc8b718ad 0x33763e587c919ba) (w 0x400b89dd0f15 0x1dea6cfc4e504aa 0x435c8d9f0936 0x184e30984e504aa)))) (q (q (q (w 0x37026cfcbb7021d 0xd7c2504db5834e 0x372e55e86a69b83 0x27726e7c1a71375) (w 0x20343ba4e43831a 0x126c07d818d1c86 0x39264ee87fe9c87 0x6341b68613134a)) (q (w 0x390e72185c90936 0x272a731c93719a9 0x269273bc36d0c26 0x259a73cc36d0c26) (w 0x27743fa49678046 0x2bfc32f87f69cf7 0xdb430986210ade 0x15cc73d4e859682))) (q (q (w 0x126c0c686710c42 0x3a1473c8e879c86 0x3a1c72180fb0936 0xde41b086e09c87) (w 0x1f2c3b2829b191a 0x20c5f14e858e12 0x3972743c17b02ee 0xa7c0db4e5d834e)) (q (w 0x7541b4837b06f2 0x133450d4e8d83a6 0x36d61b08db49d2b 0x2c8614d8b2106f1) (w 0x30fe14f8c3f1d19 0xbfa746c18d1019 0x1f1474680f30652 0xdb430987651396))))) (q (q (q (q (w 0x4fc3ba43298ce2 0xd841278cfc9d33 0xca672183289d37 0x390c0798e8d0ec9) (w 0x1e409f86929d1b 0xca274fc17b02ee 0xca61b68613134a 0x323437081a71321)) (q (w 0xbb24c8c7cb0eca 0x182431242ed86c2 0x32e44c8837a9d4b 0xbfc15482550c4a) (w 0x15f44d68d089323 0xb741bc8279054a 0x3594002802d05a6 0xdb430982550cce))) (q (q (w 0x184c4c84d0983c2 0x390c1948e8d06da 0x1f245d587c69323 0x32343774e8d8f96) (w 0x1fea754c7731002 0x36ea755c775042a 0x347c5da4ead8bde 0x1a2a5dac3031786)) (q (w 0x7540c68c570406 0x1a2e4c882a10652 0x202c3fe857315b5 0x128c62b82030bd2) (w 0x26440ea868b0926 0xca408984e50bf6 0x23b45dc83ec8d17 0x2bfc6b28e8c87db)))) (q (q (q (w 0xdb4309825507da 0x1a2e34583291c86 0x26460c68e4317fd 0x1eda56dca3b0c41) (w 0x36ea5e1c7b30b8e 0x2bc467c880b1476 0x44c1b6861309ca 0xca634589910652)) (q (w 0x340ef80071a1d 0x28540ff83788d17 0xb84169480b85fa 0x343e0d3816c9323) (w 0x354268fccf907d9 0x249a721cbdf06c2 0xd8422249278022 0x36443438e8d97be))) (q (q (w 0x3ace0bf837b0322 0x3ad61b089dd0e41 0x36443518bdf0fc5 0xbb41bb47e38322) (w 0xda41bb42ed8346 0x1a1c63786b69d6f 0x25de4bb897e9d73 0x25fe5ef8eb51341)) (q (w 0x13a275ac36106f5 0x2e346a747318e62 0x1abc6da81a71d77 0x23b474689a09d7b) (w 0x262608389889d7f 0xd84669849908cd 0x1892760cbdf1342 0xdb43098a7994f2)))))) (q (q (q (q (q (w 0x1aac43c86ee9d87 0x3ae61948eb89d8b 0xa6c6cf82e11481 0x3acc47b8cb906f2) (w 0x272c67c8ebf142a 0x23b42e984e50c4a 0x68c5668ebe9483 0x3ae2566cbdf1a86)) (q (w 0xdb430982551482 0x323475e4a418652 0x1b3461f8a150552 0x285261fc4e50d6e) (w 0x3a341b48cb985ba 0xdfc1bd829f0532 0x23b45208c3f035a 0x2fd214cc32904aa))) (q (q (w 0x1b3436586c50bea 0x25fa520c3290d6e 0xd8415087e31d82 0x25fe0d189a106fe) (w 0x25fc6c888f70615 0xc2e14c8a4109ca 0x29024bfc02d03e9 0xa7c75b42998532)) (q (w 0x315a520c1d503a6 0x277c5faca15196e 0x2baa62bc1ad17be 0x290450a8bf505ba) (w 0xa640d68e7718ae 0x3ae214cc30b04aa 0xc2e1948255187e 0x43c3ee85c118fd)))) (q (q (q (w 0x2684721836119a6 0x95475f8a15057e 0xc2c14c8ad71172 0x1fd464686e89483) (w 0x284c7424ad78eda 0xafc14c8d651172 0x95450a82a915ae 0x2906520892d1482)) (q (w 0x359445c8acd15b5 0x2b36520830b0532 0xdec08e8d090605 0xb8416e85e50bc6) (w 0x9544968a1517ea 0x2b34520830b0532 0xa646b288b915b6 0x1a1435242999482))) (q (q (w 0x290614f8ae08617 0x15cc4d286f30d91 0xdb430986cd0d8a 0xa62194c2990652) (w 0x95468f46f39cf2 0x3ab43f94acd8532 0x2b344008a3b0ffa 0x50435846f38de6)) (q (w 0x2b5e4d28a3a959b 0x184c14c86f30ba6 0x1f1261fcec306da 0x2bfc61f856f0036) (w 0xa641b6861313ee 0x6e19486f30ba6 0x3642379c6e715c1 0xa64194801b13ee))))) (q (q (q (q (w 0xd541ab8a4095c3 0x27dc373837b06fe 0x5fc57081871483 0x6e14c83290036) (w 0xa663f785cd0f89 0x1ecc194c07d121d 0x1eb2570c76d0d4a 0x17343b2869d0652)) (q (w 0x31443e2432995c2 0x1ba42e686e095c3 0x1adc24d8764987f 0x1abc24d86e098a3) (w 0x32de2698b4e98af 0x198443686650cda 0x2f41e4803e9a13 0x8246744e43816e))) (q (q (w 0x7600e80a499d3 0x378a052c6051b7d 0x50c3234dbf8ba2 0x378e72e82d88c8f) (w 0x2caa4dbc605136d 0x148c4f34b2b8c0a 0x151e2fe854693cf 0x28ca587c3a1161d)) (q (w 0x34c1194a33872a 0x21961c988648467 0x3532482c5c31209 0x14d472f4d4d8576) (w 0x260614e89809cbb 0x2f02404c5711011 0x32ec46f4bc18bfe 0x25862fc896091bf)))) (q (q (q (w 0x158272fc5ff18fd 0x6845c745198a32 0x2e3e1cd8e1a8ac3 0x2f22704c1a11c11) (w 0x63c6d44bc9831e 0x29060d68a409c37 0x17622edc62d0bb5 0x138431d4e778c4e)) (q (w 0x2c1e0ed8b068c77 0x243a71fc1db1c7d 0x754681490f8ade 0x175630b85d49a07) (w 0x2c3a50cccbb1431 0xe744324b0f872a 0x39e63148ea690cb 0x25824c0c35d1301))) (q (q (w 0xe4c5c749618ba2 0x39be3178e6e971f 0x217249cc62f1271 0xa7471f485d9976) (w 0x26fe0c389be9c7f 0x340a742c187157d 0x75c1684d038c0a 0x21c6314887085a3)) (q (w 0x1642616c39b1859 0x4e45b44e8d848a 0x1a742e186aa96d3 0x30366068cd29d4f) (w 0x1ef2756c9170ecd 0xc1e00d87d5060e 0x1b8c0d18aed0d81 0xc1c57f8767122e))))))))) (q (q (q (q (q (q (q (q (w 0x1f643ea85ab0f7a 0x2bfc75643078036 0x215c371862111ea 0xdb412a83071886) (w 0x1f543eb85ab0bde 0xc1e00d8a3b0fb2 0x1aac3658abd0f91 0x1aa455e86c89d5b)) (q (w 0x3ade57686cc9d67 0x372c3634eb98b56 0x245c3664dcb8ade 0x3a7c07d8d810d5e) (w 0x372e75c8dcb15fe 0x17bc3568abd0d99 0x3acc51d8dcb0c42 0x2bfc48b8a569b97))) (q (q (w 0x16ac462856f0d8e 0x127435786c90d9a 0x25da462ca3b1b96 0x18842b787c515fe) (w 0x23143e587c70bde 0x6c475688c59476 0x5fc18381ab0366 0x9544e588f4860f)) (q (w 0x17d44d287669b97 0x2224756c6210fb2 0x3ace00d83071b96 0x3ae63b683a90ec5) (w 0x1b1c3538abd0f89 0x5fc53c856f1396 0x3acc0d881b3060e 0x1e4199817a9d7b)))) (q (q (q (w 0xccc4d289768667 0x6cc0d88ebd1d4e 0x5fc1838eb30356 0x36f400d8da0860f) (w 0x20343b343338036 0xccc6e58eac92ef 0x2b6436043338036 0x2e626d0c69f00f2)) (q (w 0x1a7c03c8da110ae 0x26943b3817f06da 0x1b0434186e29733 0x1d9c5cc81ad034e) (w 0xccc2e487d5134a 0x1ba2199c01b0f7a 0x39a42b986a510f2 0x2e6619981b30356))) (q (q (w 0x1a9a6d0c5f90f8d 0x15bc4e586eb10f2 0x2e640d981ab14f2 0xe342cf4a798666) (w 0x36f643c86a89733 0x36f42e488790d39 0x29e40d5834f0366 0x7842eb434f8666)) (q (w 0x93c67e8bd90652 0xafc6cf829b06f2 0x5fc12a8299142a 0x2694496861f0ba6) (w 0x29e40d981ab1396 0xc1c1998861069e 0xc1e431896c8533 0x12da194c9170dc5))))) (q (q (q (q (w 0xd3e283833391e6 0x33fa2ebca570ec9 0x4e437848f38692 0x245e48b86de92db) (w 0x229c3dc87631292 0x229e4b9834f088e 0x1a22199c8f10665 0x306c3ec49738312)) (q (w 0x1bc252bc7d70faa 0x2b6a43cc6ad10f2 0xd546694a799682 0x102c2834c1b86ae) (w 0x36f61af837699ff 0x23144d3818112e5 0x140c2538afc918b 0x269e14c837a92e7))) (q (q (w 0x310c36080fb19ad 0xccc2834dcb8f7a 0x22ba199c459054a 0xd3c1ce83bf000e) (w 0xd7c6ae8675088e 0x229a457c3331d6a 0x23143fe87f915fe 0x269c6e58333115e)) (q (w 0xa64431801b04aa 0xcce53c856f0aea 0x16ac3b3835f0651 0x1f543ec83071aee) (w 0x3542183c8630fae 0x91c431835515fe 0x1412194c37b06fe 0x1d8a453c447186e)))) (q (q (q (w 0x21e42d588a7122e 0xc1c19483430c3a 0xdec00d837f048e 0x381414c85750ade) (w 0x22da43cca790666 0xe943688b0f0cf6 0x21e43d187b70fee 0x42401e812d094e)) (q (w 0xda40ee82e3122a 0xca44328e0510c6 0xdec1bf8247060e 0x15d42b783330036) (w 0x3572194c29914f2 0x2f7c3908d07114e 0xca476246d18686 0xdfc12383070da2))) (q (q (w 0x15d41998e0506f6 0x6c4318a790c3a 0x3449343078532 0x27140ef8d9f000e) (w 0x91c47685d306aa 0xcce0ea882e8653 0xb741728e5d0bc5 0xca41998bf50da3)) (q (w 0x954183837b06fe 0x1b4c1a742998532 0x34d2183c9690a0e 0xcce41e8299134a) (w 0xa621a7c3810f21 0x272c6b283331396 0x342438542998532 0x226a1c0c1070667)))))) (q (q (q (q (q (w 0xb1c0e346d383d6 0x1d9424c8766905f 0x1cc639887d690f3 0xa64453c8a10089) (w 0x1fdc2b587f0915f 0x1fec2b587f4918b 0xcac58182fa922b 0x7ac471827100e6)) (q (w 0xa640228cbb19e2 0x245e457837502fe 0x1eba493cca911bd 0x1eea4b4c7d10ae2) (w 0x327c4b449a78ae2 0x134c73049c58c42 0x30de2fd86110c1a 0x1b0437186830ecd))) (q (q (w 0x30de2af8c370f7a 0x1bc436689970ee9 0x237c3988c370f96 0x310c1ba834302fe) (w 0x1cc64578917125a 0x10942bb84430075 0x8d44a78cf70a9e 0x9c462a8cc1012a)) (q (w 0x2fc40f588e318ba 0x1cc40d3835f06c2 0x11428983751976 0xee4578299122e) (w 0x315417d8cc10701 0x27121c0c34304ea 0x153c1de44438bf6 0x2624199473184e6)))) (q (q (q (w 0x7c42218731011e 0x249c1a18a3b0702 0xcce46f824f06d2 0x20021c0ce110079) (w 0x337452b84990c22 0xda4706833311ee 0x24b446f855f049e 0x11401d81ad0346)) (q (w 0xd0c1ba89170bf6 0xee0bf8299115e 0x2544b28ceb109d 0xcac17d8c25129e) (w 0x30041388c550a6e 0x33c436981eb11c6 0x6c40d588a106ae 0xbee14a8cbb0366))) (q (q (w 0xcce1cd88f11949 0x33ac2c3853b0726 0x134473044439976 0x1a9229bc6110c1a) (w 0x245e03d86d38ae2 0x2b6229bc5fb0a6d 0x1b343dd894f80f6 0x1dca4e2c7cb0d5a)) (q (w 0x1f2437786cb0d06 0x30dc29b89c4986f 0x24b446f84430abe 0xa5417d88af0686) (w 0x6ac0d881b3008a 0xee14c817f0076 0xbee6c88e510d3d 0x4b2221c08f19a9))))) (q (q (q (q (w 0x11229bc50718b2 0xa6401d88af90b6 0x1f6424c87ca8077 0x21ee1b0887a986f) (w 0x2df262cc8b9138d 0x327e60089270406 0x32963b7856b0ed9 0x32a6374856b0dd5)) (q (w 0xdf40bf883f1949 0x9cc0398c59049e 0xa5464f8ad5048a 0x272c14c89a5008a) (w 0x604371403b8076 0x31661af851a8533 0x10aa64fc3611aed 0x395266ecc2904d2))) (q (q (w 0xa1c1bc4cf783aa 0x6043764d0786c2 0x9e44234d098d92 0x372e2b687b29a6b) (w 0x1fd2708c571148d 0x24c21749a7934e 0x241c4800f0716 0x2a4e5498a148127)) (q (w 0x1dca728c6010ed9 0x1174558487990f2 0x398609c8a2e9cab 0x319a756c29f06ed) (w 0xbfc085801301a2 0xbf4133833a9d67 0x286a75ecd0d04cf 0x315275fc4cd08be)))) (q (q (q (w 0x2146f34ec183d6 0x9cc1218e429bcf 0x2fc0af80ba9d87 0x39e61a38e789d8b) (w 0x276428a8d4d1931 0x1b626a6c2c90c0a 0x1c040c38d4d0286 0x126416c4ec78326)) (q (w 0x33560438cd49d93 0x29b2765c5fd0f09 0x180437e4ecd8592 0x38c0d081229d9f) (w 0x3b4e0d081689da3 0x3b5611482c70681 0x1d72661ccc30779 0x64c60c4ed78c02))) (q (q (w 0x3b660c987789833 0x1c0276dc1930f05 0x64c76b4edd8326 0x3b866e68cc29dbf) (w 0x1ff24b5c60512d5 0x18042fc877313b2 0x30142454ee39b3a 0x2f947584ee58ef2)) (q (w 0x181c1168341067e 0x4dc4c988549d63 0x18844628ca9099e 0x144c41e803b1d62) (w 0x133448a49939a9a 0x215424c8eb189d2 0x399c4e34ee7938e 0x14840068945008a))))))) (q (q (q (q (q (q (w 0x24dc7318be51a7e 0x3b9c303822d0aae 0x264e6a685131326 0x34fe3c1856b0f09) (w 0x39ea5a5c05d1695 0x2b6c2b987c30932 0xe2c0e34d4d808a 0x3b5411483410aba)) (q (w 0x3ac43104e638c0e 0x3b5642a86209d63 0x3ba651d8eb10932 0x3bae32c856b0cdd) (w 0x264c2898e631dcd 0x1fd24c9c9a51a9a 0x1e0c3b68045106a 0x2b6e0228adb0ae6))) (q (q (w 0x35364c98a3b0076 0x3fc09f86690989 0x15ac2b887130206 0x23c66140438086) (w 0x1fbc2b6813f0f66 0x117c26580770086 0x188465288c509d2 0x5b2021c2d90932)) (q (w 0xec02140778376 0x10e6a689931476 0xb6424c844318f9 0x10ac5b2855881ff) (w 0x40e11583df011e 0x10c115872901fd 0x10e4c9803b1a9a 0x3fe26683470ba9)))) (q (q (q (w 0xec16c84991d61 0x1e0c07f87f48bab 0xec2ea88910b82 0xa4476040ff9326) (w 0x10c4e580fe8bab 0x3fe71787f48087 0xe641d083f512b1 0x3b82334c703084a)) (q (w 0x38bc4364713827e 0x2d9638086fd0cc2 0x1264661c9dd0ee9 0x252473c87789a9b) (w 0x117c38949498f76 0x18846a685711292 0x264c01d82d91476 0x1c4c07f87828e27))) (q (q (w 0x264c01d82d91a9a 0x264c16c84991c92 0xd1c64840ff8076 0x21b2389c4cd0b56) (w 0x117477049498d1a 0x1b3408380e301ba 0x4fc27488f7130a 0x13942b889dd0f76)) (q (w 0x2524165862105b2 0x264c0218cc3107a 0x126473d803b01fe 0x10e4c9803b05b2) (w 0x37614881eb04e1 0x10a07fc56515a9 0x15c43b1404395e2 0x36c51349938eda))))) (q (q (q (q (w 0xefc1e1812881b7 0x289e60287788787 0x109256acdcb0fdd 0x17d475c4c059262) (w 0x194c7744cc3997a 0x372e06c84649a9b 0x353260bc45f182d 0x28ec56d4e2f95fe)) (q (w 0x2b6e01d8e2f0bf6 0x2b6c394810318f9 0x10c2898d4d00b2 0x2b6e717803b1d92) (w 0x2d9457dc0d115f5 0x10c01d8e2f15b6 0x15ac2b887b495b7 0x6ec6bc47b595aa))) (q (q (w 0x16c02983bc95ab 0xf0e1e188b296cb 0x29c46a6c0d908c5 0x10c1648605130e) (w 0x3a4a717c51515b6 0x2d9463e4e499172 0x2bec4a480590e52 0x20f416c84991c92)) (q (w 0x10e71780430076 0x10a4a4c41907c1 0x1dea021cadb1396 0x15cc53c4adb8326) (w 0xec02180451db6 0x5c4778ec695f7 0x38be76f862098fb 0x31f47174e498b82)))) (q (q (q (w 0x11476d85c10ae6 0x2bee57d80430076 0x87c01b853b1801 0x17543948de71212) (w 0x212414b801702fe 0x3b72484c4e50076 0x392263ec01711de 0x2f342c14e2f8076)) (q (w 0x234225842d0e62 0x38bc69f85710ef2 0x31f42728849052e 0x10c57d8edb1212) (w 0x10e02181930076 0x1e022c1c0371165 0x3b8c31047318326 0x1fcc39e85730cda))) (q (q (w 0xd1c43849098086 0x242641e890895f7 0x40c38ec71d0ff1 0x40c70887b88207) (w 0x19b43f98ee31002 0x10c51d85131212 0x15ac4e587f88207 0x1fe43018afa9213)) (q (w 0x20042fa89c695f7 0x10c3f989090ee6 0x1b2a081c103134a 0x23bc41e87c902ea) (w 0x24263f9873d0ae6 0x10c39e8e4f0fe5 0x64c48487730c02 0x40c01d80430f12)))))) (q (q (q (q (q (w 0x17e4731871c8e7b 0x271e2638de09213 0x24243b98e951001 0x2c3f987c908be) (w 0x28ec289873d0206 0x40e02187fd0bf2 0x2bea2fcc9510649 0x1f2440088d10ad6)) (q (w 0x1fcc08189a50ee6 0xec02187890326 0x1cf60f88dec8207 0x1092468c18b0d79) (w 0x2d52484c3890716 0x15fa427c84f0a3e 0x35ca57dc51f0a42 0xa6c2c84c7d81f2))) (q (q (w 0x38be03e88469c23 0x1692724c3a706e5 0x2dea727c47108fa 0xf8c2174e79844e) (w 0x27f615489fc9cf7 0x2ea26b9c0fd1ae5 0x3a4e1c7838d0026 0x1d0a74ac5c50ea9)) (q (w 0x28bc3dd4437886e 0x32842c24a2f8ff6 0x25b64b68a2e9943 0x28be0c781850d11) (w 0x1d32758c07b0d59 0x3614360499f933e 0x3b643d74bd597aa 0x3ae60c987849b0b)))) (q (q (q (w 0x60435c4ec18fa6 0x62c3574ec78db2 0x3a5674a87f89d93 0x240276cc18b0eed) (w 0x37cc2c24901827e 0x1de42b687849dc3 0x29be1fc8a6e9dc7 0x3b9e3bc85710f05)) (q (w 0x3ba61f983e914dd 0x1e0a776cb8d1aed 0x141a777c7890b82 0x6ac3224ef188aa) (w 0x3bd64b1837e9de7 0x3b2277bc18f1aa9 0x6bc2834ec9830a 0x63c34d4ef988aa))) (q (q (w 0x36e43be4efb8ef2 0x180450d4c199832 0x36e62e7874c9437 0x36c2778c1b31de1) (w 0x18bc3c54efd834e 0x3b1a452c8a51002 0x196c3fd4ec79d92 0x1bc40c2878a9d93)) (q (w 0x1eec76486f09dff 0xf5403e84149d93 0x3c063bc87850d2a 0x3c0e35281e70d21) (w 0x2ada4e8c2b513a1 0x3c160a18141038a 0x2cb402c81410389 0x1ed46f24f079a02))))) (q (q (q (q (w 0x36e66dc87d09e13 0x3c2e3d786290f75 0xcea786c1410391 0x3c3e4258141038a) (w 0x3c324e8c2b513a2 0x50c7874f0d8286 0x191e323800c9e1f 0xdbc13c834317ed)) (q (w 0x146e1ac851a9e23 0x13661d083a309b1 0x24e2789c07b0d25 0x36743104f1584f2) (w 0x3c660c286e69e2f 0x1f5a788cf1106e5 0x64c3a64f1b8326 0x38461508e109e3b))) (q (q (w 0x340278fc5350afd 0xbfa02ccb2d00b2 0x11645174a7b94f6 0x1fe2790c17f0a0e) (w 0x1fea791c7b90ada 0x34aa792c7bb0ada 0x8c69e4f279aa6 0x3ca631487fe9a7b)) (q (w 0x161450783f51551 0x2a1c3e34aa9888e 0x18541e984c29e57 0x3cb424b842a9e5b) (w 0x138433a817f026e 0x2c7c37684c7088e 0x1f9463487e50f46 0x125e22384e10f46)))) (q (q (q (w 0x1b240d58f2b0dd9 0x281c2708505095e 0x1ffa24bc447092e 0x125c634c7870c56) (w 0x2b643644497966a 0x6cc354807b0362 0x18ac3c384970f6e 0x3cae3e3817f0ffe)) (q (w 0x3cb625789850d91 0x3cb4797c9950a11 0x1ffc31587870f8e 0x3422796cf2b026e) (w 0x3cb4797814d095e 0x1ffc31587871e56 0x3ad45c684a09e57 0x1bb40d58f2d90c6))) (q (q (w 0x1ffc31587871e56 0x3cb67968c689e57 0x31a679681ab18d1 0x1bb422c84330d51) (w 0x2b92219cf2b18d2 0x1ec2194c698306 0x1edc79584590d52 0x1acc74b4433892e)) (q (w 0x1ace0ea84978a6a 0xea430c83d50829 0x2e661c78b989e57 0x1e0a796c5630a29) (w 0x186430b8a270a4e 0x1d6c6b887f49e5f 0x3cbc31587cb197a 0x2b6435c4f318c32)))))))) (q (q (q (q (q (q (q (w 0x5c476389c50c56 0xb640778bd91876 0x14447988b330596 0x91c12483e90516) (w 0x12ac2578d0b0d42 0x271261dc5150a16 0x1b340cdc6ad0336 0x11414b8f2f0c56)) (q (w 0x12bc61d82bf1e62 0x13c61449c58a16 0xbc0e483dd080a 0xb140f980970132) (w 0xa6c020810f057e 0xec44e282a5052a 0x14542978535146a 0x10e479685850afe))) (q (q (w 0x23542d1859f0c66 0x13e5cc84af0956 0x1f0a04bc6170919 0x360c04b874b127e) (w 0xa5472e851117b2 0x12ac2498619054a 0x1dea04bc279095e 0x122a1d8c7cb0c56)) (q (w 0x3b921eec617197a 0x25c1d883dd0c56 0x2dfc51a85630b0a 0x12ac24986170a2a) (w 0x167428e84390c66 0x13e027845d1732 0x1d0a04bcd830919 0x1b321eec75b0c56)))) (q (q (q (w 0xb3a2cec6b90c56 0xde416e8d9f06ae 0x1fd4315878291ab 0x13e0278718927f) (w 0x2bf40d589c90dc1 0x27163e087cb0f26 0xde427f824f0b09 0x367a61dc29b06fe)) (q (w 0x29ec2d24e5d857e 0x14d461d8e5d14f7 0x25a61dc5d30bc6 0x12bc24980978c2e) (w 0x271430185151876 0x1124e2c04f0c46 0x2b4c2824f2d852a 0x314c4504ad38c46))) (q (q (w 0xda2629c2951c1a 0xde42c282c5049e 0x1d0246ac60511aa 0x235413c880d1b1e) (w 0x6ac6c18c530a22 0x2b4c0bf84ff0366 0x169447685e30a6a 0x145461d89c508ba)) (q (w 0x12ac25785d30c32 0x235602786050c06 0x27161c7851d0c65 0x2b4e3f6862b0f01) (w 0x314e3d5862b0eed 0x185c6c7c0fd091d 0xa2c78085109e5f 0xafc0878e3f160e))))) (q (q (q (q (w 0x14d4797874314f6 0x124c30c8a270bc6 0x314c31983b10956 0x18ac25786b915a6) (w 0x28442164f018a2a 0xb2c0e38cc11423 0x185c5af4f3194f6 0xb3c0ec82a696bf)) (q (w 0x1442167c0050122 0xb14008828b12ea 0x185c15482cf0e02 0x117424642c58e86) (w 0x10b405382c50b4a 0x3cc43a180fd16be 0x2aa45538b550a6a 0x145449f8f011672))) (q (q (w 0xec425584930c2e 0x1ae45698c530c66 0x180c311862b095e 0x1f479540a78c0a) (w 0x1a8414586ad0a22 0x1d6c53d82bf0e42 0x1fd428a8cbd1e5e 0x12ac24985e30a6a)) (q (w 0x180c3fd8ad30762 0xb163dd84af0d9a 0x3282167c2bf14f5 0xf746b880451afe) (w 0x1c8428a8cbd059e 0x303c583852f0fea 0xb1462986190b0e 0x29c30186330762)))) (q (q (q (w 0x188c5698c5315fa 0xb16027860511aa 0x2d7c21680731bbd 0x2a9c79883dd01fa) (w 0x1b3416285151672 0x18cc57e817f014e 0x23541d88ad318a6 0x13c31186030c0a)) (q (w 0x13e25584af0926 0x24fc1ee81e711f5 0xa8428882fd0f16 0x159c390829103fe) (w 0x18cc21c8c110afe 0x185c3d587cb0d9a 0x1de2053c4af0956 0x144434a8b391c5e))) (q (q (w 0x18cc14882a316aa 0x314c3c2875d17fa 0x52162cc0104f2 0x4400685111b2e) (w 0xa540038d5117de 0x9e416282a50542 0x10e2162c6191802 0x2c84629863311b6)) (q (w 0x1654053862b058a 0x12ac31186030c0a 0x13c2ef85b30a46 0x1f40c48ad8814f) (w 0xec435c87790d2a 0xa4415082a30a22 0xbf479786f8858b 0x43c6ae81c30752)))))) (q (q (q (q (q (w 0x362c6a78011001a 0xb161628709000e 0x1b3439082a30335 0x2ce20cdc2c50c56) (w 0x15fc2b3819b09c2 0x18cc21c8c1116aa 0x66e25784ab0926 0x1c54162c4f50c49)) (q (w 0x5ea0cdc19b072a 0x234c3dd45119b06 0x16cc291819a8e2b 0x66e053804f0bbe) (w 0x157470882c50b0d 0x2dfc1c7838b18a6 0x16cc2ef80a70336 0x32c2027c04f0a46))) (q (q (w 0x1c6400785650b66 0x11344e28633021a 0x281c32a85030a12 0x159408740a78c06) (w 0x2e6408685a70b66 0x180c1c7838d072a 0xa6c592853e8337 0x2c341d285630b0a)) (q (w 0x29c66f85010336 0x3a5c50386550c06 0x66e14d8b06814f 0xb1638c85b31a2d) (w 0x30d4311819b0a2a 0x93c1bc453f8c66 0xdfa46ac29b0b0a 0x189414d88db89f2)))) (q (q (q (w 0x2e642d981df11aa 0x244400a48fb9d2e 0x1d840bf81b3027e 0x23ec31186050a06) (w 0x2400780130f1e 0x3a5c50386550a7e 0x18ca053c04f014e 0x29c027865518a6)) (q (w 0x2a4c4af83dc8a7f 0x1664583828b008a 0x186430b850b1a16 0x3a1a47dc93f0b66) (w 0xc0c079810b034a 0xcfc4f184631752 0xf9402d80030016 0x9245e98045080a))) (q (q (w 0x2c1c11f82470516 0x14d447d82c50ace 0x5fc50385e90a5e 0x14fc58683a50a12) (w 0x13c32a80a718a6 0x1eec31587788493 0x14bc2858a4e858b 0x9242f08719127e)) (q (w 0xb141d886190c2e 0x188c0278a07014e 0x13e027853f0a02 0x29e2b283e90b09) (w 0xea430c861713f5 0x13c2d888be8493 0x9244be404f8866 0x1b62124c62309be))))) (q (q (q (q (w 0x3b2431587850cb6 0x2c9468543e5858a 0xfcc7748f1f0aaa 0x9241f2862307fe) (w 0xec4162893f098e 0x15fc2d885168493 0x14bc12443e98bc2 0x13bc5868b1f07d2)) (q (w 0x13c21984e109e2 0x25f2124cad318a6 0xfa630c861713f6 0x1de2202c2490c49) (w 0x29cc73083d3141e 0x283c0018bca8a2f 0x145c3ae453f86ce 0x314c3c587850db2))) (q (q (w 0x18ac4b687748a2f 0x180c302853f0a2e 0x131c2198b1f080a 0x9245698c53009e) (w 0x159e31587fa880b 0x145a202cb0d0809 0x2c7c31286030c0a 0x314c2558433098e)) (q (w 0x924202804f15a6 0xb3c79783dc8a2f 0x1c8431286030a2a 0xea42ce84930516) (w 0x18ac1d8893f058a 0x23ec38a804491f7 0x145c31586f1032a 0x15fc59c85350bbe)))) (q (q (q (w 0x2c7c2ce83ff10ba 0x12ac25789570872 0x13c21983b1080a 0x6561248ad318a6) (w 0x14bc49f860307d1 0xea41f285b10bc2 0x2c7c16283b1127e 0x114c22384fb0c66)) (q (w 0x13c2638433032a 0x3ad20cacad318a6 0x24045f742498356 0x16cc39086f31aa2) (w 0x161414a85e5008a 0x141c0d588d50ad2 0x188c02781951d2e 0x18cc21986050c06))) (q (q (w 0x2c9474b865503be 0xf9621985e50b62 0xa6c5378b0106fd 0x6542f285b107ca) (w 0x16121f2c433009e 0x25f428a85651536 0x3a5c59282810536 0x10cc0ca83e50caa)) (q (w 0x3ad426f43e9809e 0xa6c5378ae307d2 0x3a5c32a83e50502 0x10cc0278195164a) (w 0xfa641f8e2a87cb 0x13c1f284ef0c49 0x169422e8096880b 0xdec249886f05ba))))))) (q (q (q (q (q (w 0xd7c0ef4097841e 0xdec14d8097163e 0x14542ef8c3b06fe 0x181457d88630cba) (w 0x10cc0ca84050c06 0x13ec25784fd0956 0x2fd2027c04f07ca 0x25e1f68a1505ba)) (q (w 0x3cba1f2c02503ed 0xb845fa44058752 0x337a219c5e5142a 0x8741be85850c12) (w 0x35ea27ec241048a 0x9413984fd19e6 0x145e6078cbb03ee 0x9c427e8cf30469))) (q (q (w 0x32ec607851718aa 0x2e0c27f85e489fb 0x11342bb810c8a2f 0x1c5627b85e4821b) (w 0x145a46acb7f0bd5 0x6ac1b482e50e2a 0x13f411488a106fe 0x7da28bc04f0b12)) (q (w 0x9c413980250d66 0x145e02785890a2e 0x23ee1388e1504e5 0x24062b282210b02) (w 0x13c2c484fd0a2e 0x1acc1f6851089fb 0x124c21943ed8b12 0x117c248848b1b06)))) (q (q (q (w 0x9542c486b30c2e 0x1b14512876c8917 0x1d8a245c48b0752 0x122c35e8517944a) (w 0x122c5fa820e8917 0x1acc12a8bd907da 0xb4c65343ed8b12 0x250c66080950016)) (q (w 0x2fc44508d1309fa 0x5fc1f68045052a 0x1acc47681b30362 0x158c30443ed8b12) (w 0x189400983a50b0a 0x1c5408584a509fe 0xb9417f81f10bca 0x38345c784fd1b32))) (q (q (w 0x23b40d882951142 0x1b8464687648917 0x281c1f6495f8f96 0x179424585bb08fa) (w 0x24b402785890866 0x20346be44338356 0x5fc0d5896d82ee 0x1abc4e486cc92fb)) (q (w 0x6ac22f897d01f6 0x83a4bec04f0362 0x3652219c97d0866 0x954107895f125a) (w 0xfb24afc97d0356 0x11402785890916 0x13446f043ed92be 0x1b843b28a0f0917))))) (q (w 0x242421984ab0f96 0x6ac1f684e1088e 0x228411943ed92fa 0x34b4085801106aa) (w 0x23b468682ff05fa 0x219cbb919f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,105563317608481),(13,869295341987176495),(14,114910240563337),(28,7822338328240803946633),(29,1117014766332076160),(33,74961591994708143551488097),(34,1425454),(36,1026926830194761881),(39,136904298209394),(44,9224466514930870706315),(55,927811900170747951),(59,4543804502870635766708869174296720),(73,999912929817378960),(75,75264561364440985762119848),(76,12215058583),(82,1099011913835569335),(83,1126029113419186349),(88,113811198910599),(109,14161469587),(110,100617059385513),(114,8117409665079062012051),(120,65289816489413132611166344),(127,136355213861037),(129,74961591994719139070476385),(134,75566534745091940000866510),(135,1026919683100868776),(140,932341341542989959),(143,1049461873043996824),(152,15089733908563463725062),(153,1121530462668038296),(157,13825433678),(163,12483526811),(164,8412728724089973891266),(168,819723307741085722),(174,136903090577553),(179,121508719665298),(186,38689980154718820208214041),(202,1121520015159337074),(203,4722659249284238778385),(204,4612122903329330561053),(205,9187433426190589239469),(207,4612122903329330561041),(225,873790146729820294),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(249,100067236446375),(250,95668787273862),(251,100066833784966),(252,788225053955334286),(253,6845898845),(258,5756032695184392372239),(261,481941790816600143),(263,12483739734),(265,1491063),(267,2170465435547780508135207559380998),(269,2150183021712667094620374800023562),(279,837765199746654346),(280,1053944579064430763),(281,6936818040514165268627),(282,1053944578930204810),(283,1053944579064422538),(286,544988885588303920),(292,123708011552925),(302,6752183931398162604046),(307,75564800543959785789595823),(311,788223404620783751),(319,616563056637872157412197679264),(320,9224466536920633409704),(332,1008892084880678937),(343,123708011577489),(346,9224218816400803995787),(347,36272091640008663909163026),(348,11289920815357093109778),(354,113262583619662),(359,9003105606939090280629),(360,1121502972796567721),(361,1089973376486105234),(364,12886425686),(365,7637731257222756966542),(374,68915892953972218776461451),(375,38690016845524641283047447),(381,123155772473377),(387,614088989948030818806362538136),(389,648574427944575002),(404,9187347847351838892209),(406,842269349196734606),(409,68917073752776663471882396),(421,75263860491747876582695066),(423,7919394838),(424,819708464401399840),(434,105565801365660),(435,621516630036106096921072386182),(448,792725903058739334),(451,194621209395299),(456,14794739153262386675778),(467,1116992773347090489),(470,119309226336310),(472,12885958742),(473,62871780481844321750990982),(474,13826056326),(475,891353100413989290788501389350),(476,9224435015573008933037),(478,999912930286878854),(481,896300448553795718),(483,16711819465),(487,1049431081818857606),(491,128657893744736),(494,105565331136566),(496,113263389532298),(497,128656552321162),(498,100066833784975),(499,12953550881),(500,102265050628110),(501,8228094636420488208523),(502,9187491964738870714497),(514,38991658108215576318369817),(516,1126033512673779925),(517,8412728726838417309849),(519,58829241442374),(531,8191291231262544814215),(537,9187568525932603302040),(538,1007718),(539,9150449851754151936057),(540,9187505493132019597506),(543,6678442016945168629896),(545,1058467972115718283),(546,1026921332435419304),(551,8412728724089973784721),(555,1026937277300359313),(561,14228807826),(562,16242073746),(563,869298643206905942),(565,9224493566767822184658),(581,111608819310621),(586,873798942822842502),(587,136905439477929),(591,136905036734609),(592,1089970077414260850),(600,66498483964537087903039633),(604,67404514305009850864844948),(612,1126029114627023021),(620,15369765085),(621,824254950418817166),(622,8191286722711960797323),(638,75263934175138630876913793),(647,125903880405126),(648,100065758937102),(649,1982691),(650,1917155),(651,7600896275733016739865),(652,32947139636544433371283490),(653,123708011667613),(658,8929043849485605928986),(664,16241319991),(667,4564091871487261640088991546081414),(669,136355079848104),(671,621516630073058132413872931010),(673,70376663900239),(674,534853270023877722919169892497),(675,58830449401898),(688,68917073685218818287411345),(691,128651518361665),(692,130307833176236),(705,896300448218161286),(709,14905523218638552064018),(712,1026919682631098536),(713,8633778846317895147552),(715,14564352155),(717,134704335896755),(718,105563317870616),(720,1094498969231794357),(726,544999333096251417),(727,136905037045961),(732,136355885498548),(733,134706416484532),(734,136355885252788),(741,12214788211),(746,100617059377291),(747,1116994972370542650),(749,4464643554371925901368),(763,15704481907),(764,6752183937996037775386),(765,16241868923),(777,8228072085981523083311),(793,1026944424327389378),(794,14351864145614343323654),(795,14942159955973048975366),(796,14315123789751604543522),(797,616563056637867653262143127709),(800,3318037),(801,14499591230488700059682),(802,616563056637872157411526312093),(803,68916999808162835058630795),(804,3285347),(805,1126006022265520301),(806,1126029114627186893),(807,3186995),(809,16242262139),(810,16711983320),(812,80273610948710),(813,58830046748701),(814,1053969871456149712),(815,63227824889878),(816,1089951383434608754),(817,563016480385064992),(818,702641815480746012),(819,1121524411998199942),(820,9150639024932493320390),(821,1126034609567867050),(822,1116972981198831736),(823,1053922586415644778),(824,1523835),(826,123709555335328),(827,9039909001651069100186),(828,9187437903399454187670),(829,136355079839911),(830,752161614132011022),(831,83569729347617),(832,8191291231262410662027),(833,47832715468825),(834,53331615760401),(837,1026919682631073959),(838,68725987016736),(839,85772108308513),(843,463901001410535438),(848,1026919683100909713),(856,684627416971264024),(857,16712089769),(871,47832514355250),(872,9187347847351570440369),(873,79172286930960),(877,8966122025356365021322),(882,9187505488183881728194),(889,810742502202245148),(890,614091407615175588478832771220),(892,819735405792378934),(894,837749804301860922),(896,864771402066083904),(897,8634076139976448901318),(898,927821796849270862),(900,98967590600790),(901,1008886590141939808),(902,63228093325386),(904,531472590289027127),(905,37783433413509930180681787),(906,1121530462735163553),(907,4929207432910592668744105266987142),(908,1126034063570518228),(909,7969817691493806317718),(910,74962034468861335468687463),(912,98967590600828),(914,75264044999737504878420162),(915,864776896872423488),(916,96218677125259),(920,125906967076897),(921,517964540521439261),(923,136904768463029),(924,134706416558269),(926,70729798237272470224715911),(972,544988885588344857),(978,8707921671312779993227),(986,15705161839),(1009,58337017233056073467568161),(1025,1026942225639678146),(1026,8634076139426289926282),(1027,495422350444281873),(1028,3800470679781707800623),(1029,869298094457897134),(1030,3959685142),(1031,9150422796067836272662),(1032,136904030486741),(1033,73753441132048326315131060),(1034,123157785346075),(1035,53332220182593),(1036,12483084315),(1037,70376663924795),(1038,1103507265045233832),(1039,137454793089219),(1040,1026940026280878283),(1041,564567761303963822196887404686),(1042,8412670175645416308881),(1043,1058448728514674830),(1044,4058747597217511890986),(1045,100617059221639),(1046,100617059246215),(1047,7158178974346951868550),(1048,47832715681824),(1049,436896996973305911),(1050,4612217478921505333280),(1051,12282380311),(1052,8191286724913870004363),(1053,991351),(1054,2031735),(1055,3959685134),(1056,53330676506638),(1057,136351656632407),(1058,16644489335),(1059,481917598943272974),(1060,123158188392481),(1061,8965991420966902775942),(1062,282280554095039643588122443794),(1063,1117021364408639688),(1064,109962371203209),(1065,1126029111204356235),(1066,15704383574),(1067,725165861937872960),(1068,129757943177423),(1069,12953444512),(1070,995414828620726448),(1071,80273610948694),(1072,1121520015226888345),(1073,12953395360),(1074,1013431975439237273),(1075,119304729845782),(1076,1597563),(1077,15033958529),(1078,80273610948732),(1079,869296994744795292),(1080,9224466480290213625915),(1081,16644014199),(1082,1117005969500332110),(1083,9150639005139001606187),(1084,1117015865373171770),(1085,869290946961080477),(1086,1116998272918667321),(1087,12214829175),(1088,1117015865104736310),(1089,1121529912374952103),(1090,128657893843040),(1091,38690238409135852142157856),(1092,136354475204704),(1093,7121294490094010843182),(1094,4722929496602459209788),(1095,534850549461091679044518412422),(1096,136351925067834),(1097,1013429225385042039),(1098,137455262802098),(1099,1004406083547447435),(1100,995414823251222560),(1101,1058448728581857446),(1102,1062978718233223343),(1103,67404772626995722361127058),(1104,12953551023),(1105,16779059407),(1106,16644571265),(1107,12953550894),(1108,106114751365166),(1109,16644833409),(1110,114905475383361),(1111,12953321518),(1112,869297544030847121),(1113,13423403142),(1114,66497229585940075653529739),(1115,103916131229862),(1116,15704998011),(1117,8154433764212744593544),(1118,16644874359),(1119,136905574064341),(1120,133047752777811),(1121,85766269542459),(1122,133056611369071),(1123,927847088032440384),(1124,783706608773414958),(1125,7084081197443707306006),(1126,13825335382),(1127,8634085096041432768608),(1128,927825091357057057),(1129,391856601444909081),(1130,75264635340592107470201026),(1131,842269899086766219),(1132,932347939015483531),(1133,1013432525732192432),(1134,8302039232654567858337),(1135,136355280978088),(1136,1130538209128112274),(1137,869295345141883022),(1138,16241320039),(1139,85768752554011),(1140,102265051201563),(1141,9224218816401341063338),(1142,2040037),(1143,102816619372691),(1144,14564270256),(1145,563016481592795165),(1146,1053965469784858720),(1147,15033663581),(1148,1126029113016426669),(1149,1049438780548047018),(1150,4612231017210057261081),(1151,562985691307573277),(1152,1058445979802788013),(1153,9039913525041905909856),(1154,4722911482202070384665),(1155,517946946456313882),(1156,122059751022787),(1157,123708951314567),(1158,130307833036972),(1159,481917598876090382),(1160,43432856993809),(1161,8596759265629327753272),(1162,15704490095),(1163,79172286930959),(1164,8191291231259122057351),(1165,4501523500931586908202),(1166,53199193063047703353057306),(1167,8633913992245169733770),(1168,1126029113352102058),(1169,614076294640081469416294285344),(1170,797207507151323168),(1171,1117021362260902056),(1172,932341891634348167),(1173,8264983604474263158880),(1174,106115355713692),(1175,8966135555946456694937),(1176,1026937277300465858),(1177,4058747597217444741134),(1178,1126029114626760843),(1179,1126029114626662539),(1180,544971292731113504),(1181,4722659249284775673885),(1182,1058448728581857422),(1183,12885958758),(1184,531455546046693401),(1185,103915594293390),(1186,96218677321870),(1187,851250702679670816),(1188,941364485930737802),(1189,11678310537),(1190,62870636450401943523360824),(1191,391856600438218769),(1192,12282150963),(1193,70376462598231),(1194,7084252354570109820987),(1195,1026942225639629000),(1196,1117022465262485704),(1197,32437740740630),(1198,12483518599),(1200,522480784532529207),(1201,136903694622889),(1202,123708951314630),(1203,8965959893569615552647),(1204,123159127646304),(1205,1094477526070542490),(1206,102265050628118),(1207,12953428128),(1208,10470252679),(1209,68917073752787108832215193),(1210,4353895502396998934550),(1211,1008908577555087382),(1212,436884901674221593),(1213,133603213631638),(1215,109413085282471),(1216,1058448728380383377),(1217,10402136086),(1218,47830903504921),(1219,1094498968359362743),(1220,100617461899411),(1221,562985691509047322),(1222,436896998114123801),(1223,576527830633832558),(1224,1103514962096447634),(1225,113262180819002),(1226,9187568541327712329888),(1227,391845605321973785),(1228,544971293066723360),(1229,129757942915241),(1230,842259452384034902),(1231,74961665777177539824697440),(1232,106115489833113),(1233,6174621755),(1234,16309272763),(1235,13825441903),(1236,70427603630808318149271692),(1237,111608819621914),(1238,67103057766500568564818064),(1239,999913480378343563),(1240,53198971783200660266270860),(1241,576527830432210991),(1242,576527830633791591),(1243,1099011914909311159),(1244,137455598461123),(1245,12953321617),(1246,67404698835511979269128346),(1247,6509797398),(1248,43432856961041),(1249,8375353294700285845542),(1250,124809670983889),(1251,14832721979),(1252,8389279773),(1253,16309379294),(1254,111611974123661),(1255,53332152631321),(1256,619043469044415206317259726982),(1257,134702188167317),(1258,47832447057946),(1259,14564352146),(1260,8966176068551893532811),(1261,136353267245134),(1262,576529478290440224),(1263,106114214789265),(1264,1067475719784079514),(1265,97318457368710),(1266,75263601840979988619952188),(1267,9039909001650465210507),(1268,70377133752430),(1269,106114617442449),(1270,4722929486155286315037),(1271,100617260589203),(1272,576527830432407631),(1273,116009685147786),(1274,100616656593031),(1275,106115422724249),(1276,576529479699906619),(1278,6604479378817808539670),(1279,563017027590438941),(1280,4722929468561154244640),(1281,563017027993165874),(1282,999913480378728583),(1283,123709823844559),(1284,8191286724910715617415),(1285,68725651423306),(1286,123708011675801),(1287,8191291231262545084610),(1288,8191291231261269540999),(1289,576527829895536727),(1290,100617260744872),(1291,100062068449334),(1292,1121523863584637100),(1293,6174687291),(1294,4353895520541424107599),(1295,8670987650768647307402),(1296,130306155225248),(1297,9596829722),(1298,47832715493401),(1299,113262583144512),(1300,819740900934213664),(1301,8191291231262276378759),(1302,563017030140837962),(1303,85771571175457),(1304,30238516133913),(1305,1058467972183089357),(1306,71032804631083553853604034),(1307,100617260572807),(1308,9224493566766748197045),(1309,16644980855),(1310,4462635249165255837419295248351370),(1311,16712106073),(1312,869297542688546844),(1313,1917051),(1314,576529478290374688),(1315,68727396483169),(1316,544971293066526745),(1317,85772310036623),(1318,136905573965977),(1320,9187577552375861838018),(1321,73752592536779443454320793),(1322,810742502202146832),(1323,9150675054825533341756),(1324,12282380423),(1325,9003074082841143410888),(1326,576527829425643599),(1327,576529479699849295),(1328,436899747295928352),(1329,6862837345655286136854),(1330,576527829895405623),(1331,68917073730263064254103705),(1332,47832447057949),(1333,70376663924843),(1334,1126033512673460370),(1335,14832738480),(1336,1126033512673747122),(1338,13087326310),(1339,869289846577012881),(1340,136355683237998),(1341,9003105606939090280626),(1342,1013431975707648145),(1343,8117414157133615824923),(1344,4624926718783162843926515575586956),(1345,810743601982406702),(1346,619043468453849145890480554010),(1347,5838708761),(1348,62266653421680964301078556),(1349,47833118097433),(1350,47832447057934),(1351,576529479699906667),(1352,102266795638811),(1353,100617260769454),(1354,1013431976714690720),(1355,6973711527561804357718),(1356,9224430485583491883162),(1358,68727194968093),(1359,563016480384614425),(1360,62870636450404142815084604),(1361,50583038287901),(1362,4243233079294843084879),(1363,8191291231262612193419),(1364,70730462482201906171625648),(1365,70376663965806),(1366,52896777140706607834300448),(1367,10133700634),(1368,66526292623385),(1369,106115422748829),(1370,563016481592844317),(1371,7158129430352400441490),(1372,70376865292398),(1373,11677851727),(1374,391839008252174353),(1375,2147721230),(1376,43432857018385),(1377,563016478237302816),(1378,9150512902143969075257),(1379,117269494144196338226946082),(1380,576525631207882859),(1381,7969952794534623781000),(1382,56523075042764573104979992),(1383,4612230989720387518496),(1384,106115422855328),(1385,15369502849),(1386,37222846517228019213326997614924824720),(1387,136354341544055),(1389,105559626530849),(1390,85217990074400),(1391,129208186962093),(1392,1053965468308422745),(1394,32437740740622),(1395,544757697290793403921059741836),(1396,53332220059677),(1397,106115489857681),(1398,63227824889881),(1399,698125016478736434),(1400,1818747),(1401,136355885252797),(1402,75566792792319196128297106),(1403,128658431254704),(1404,128649974784093),(1405,1876176),(1407,15772401851),(1409,10133700622),(1410,133603213631654),(1411,9187433426190589100205),(1412,9187505488733100589209),(1413,75566534700045495950508205),(1414,16711876809),(1415,1058473470882119885),(1416,549472143847800861),(1417,75566792796825545340256426),(1418,842273746773524627),(1419,136903694917813),(1420,62266542601593933043187744),(1421,134706416484541),(1422,7969754636150751019153),(1423,8412728729037172129949),(1424,15570837677),(1425,564568668182813988854263464093),(1426,136905506881717),(1427,16779051214),(1428,1126002723327918234),(1429,1121529911972421813),(1430,9224466514930870706330),(1431,53199119357155448965939336),(1432,106115422879917),(1433,1094477526070575272),(1434,16711950537),(1435,819740902410608672),(1436,999918428248203466),(1437,75566534713553545852207242),(1438,819754099772031030),(1439,8191286724913869758603),(1440,1982587),(1441,70376462573671),(1442,9224218816399394660499),(1443,16711491673),(1444,1126034609567867034),(1445,999913480378474635),(1446,8265010636517455102096),(1447,563016481593065532),(1448,58337349238422802915295372),(1449,136355213869229),(1450,128658431410379),(1451,8670969628123868012742),(1452,900812295659192457),(1453,114362162716832),(1454,1094477525197996179),(1456,100063007858742),(1457,9224214309502306197658),(1458,999912927132737670),(1459,128655075172406),(1460,549492486356557853),(1461,96218610016391),(1462,1013432523919581238),(1463,71031845175179849388621963),(1464,96218677125262),(1465,9224430486133851676826),(1466,8670911078028834889870),(1467,837769589873180694),(1468,96218878656654),(1469,819751350858530950),(1470,8633913992795529773222),(1472,96218408689806),(1473,1058467972182835371),(1474,70730351734181270345859210),(1475,8264979114614571327520),(1476,9224466514930870689962),(1477,9224466535821658775730),(1478,106115020095645),(1479,1121521666641961136),(1480,128105319817350),(1481,53332152868893),(1482,7121294492848293650486),(1483,1121529913046163637),(1484,137455330025667),(1485,1126003273486385299),(1486,544755278406032920444406988938),(1487,75264635291010723415334944),(1488,75566792792319196463841419),(1489,8265082710607321956496),(1490,864795044317855900),(1491,873796744135131270),(1493,68727597850734),(1494,752166012648308758),(1495,4624869764775942602002249773301894),(1496,127555161399467),(1497,614076294640081469416294187040),(1498,4908892832332927361214670544486546),(1499,1876088),(1500,12953542829),(1501,35667554925223303713710118),(1502,63174011891699337045311656),(1503,6530723931569323991072),(1504,481918149437308975),(1505,133054732361806),(1506,1053964372488560782),(1507,4624946529753796700167508703051933),(1508,576496490458243089),(1510,15637995654),(1511,14564253830),(1512,136905037054153),(1513,1126029114627170474),(1514,123155504037921),(1515,1121530463943221474),(1516,113259361722383),(1517,43433863675926),(1518,136905507012789),(1519,106115020071065),(1520,4353823444802960932889),(1521,927843788289327131),(1522,1126029114626908330),(1523,7084369427269700509728),(1524,68010268680585699823026331),(1525,102262030942255),(1526,8412584591307564245127),(1527,837768498281513018),(1528,8412526042313250930856),(1529,56826413423925238221193362),(1530,8929061901823508857000),(1531,75565021909394468820607146),(1532,75565021909394468820607149),(1533,4501537042520552955954),(1534,864790096045736000),(1535,576514084523655200),(1536,128658431148204),(1537,1126002723126616218),(1538,68916963027279524012802242),(1539,14832787602),(1540,6862977020473640075402),(1541,9224214306203972616334),(1542,1116991675178483831),(1543,136904902574249),(1544,8560316194625559216304),(1545,1008908581582118970),(1546,8670987641421523443850),(1547,4612235520810355974170),(1548,123158188490785),(1549,9150454359204419666040),(1550,106115422920864),(1551,9224430507025579335855),(1552,14832705692),(1553,8560131520100318937254),(1554,96768768532615),(1555,873798944836411558),(1556,129758144315562),(1557,1126029114626924717),(1558,1008923428546789520),(1559,824256600223375531),(1560,83571206004825),(1561,16443531443),(1563,123153624801369),(1564,864793391291850816),(1566,1013423729169260689),(1567,10469957660),(1568,123155503849561),(1569,136354475475033),(1570,562985691509030944),(1571,106114617516192),(1572,1049453623887872142),(1573,53331817357341),(1574,927825092632322126),(1575,134702456807590),(1576,837753100084912186),(1577,13087801473),(1578,96768768655499),(1579,702645111263797276),(1580,123708011618461),(1581,123709084262415),(1582,9261355500028149792934),(1583,128104850071694),(1584,70428120279262218010345606),(1585,1121524961888272553),(1586,8322474071),(1587,619028659481759488027248484486),(1588,32437539315726),(1589,869294795721678902),(1590,11677851755),(1591,53330273755153),(1592,8965991418767879520390),(1593,7121262966551994310710),(1594,1116992771736944750),(1595,900812294585450633),(1596,7969808679346547925128),(1597,927841582420713487),(1598,517946396499173401),(1599,576527830432440367),(1600,932341341543014539),(1601,616555801939071663091001532552),(1602,9150634491642830332052),(1603,123159866613912),(1604,106114214731921),(1605,129204361732238),(1606,68723436568605),(1607,122051562577953),(1608,4612235521359776063548),(1609,576527280475299919),(1610,544988887132012576),(1611,1026919682966642856),(1612,9224489063168194543794),(1613,128106460790951),(1614,927820696397815889),(1615,67706967192910982565568608),(1616,8634013077484957196454),(1617,130305752514731),(1618,128655343607866),(1619,824256598545416326),(1620,128653330341916),(1621,15369617519),(1622,96768768458791),(1623,114912791191690),(1624,71032620078056829302931594),(1625,137454725931214),(1626,869291496851218574),(1627,4612231017210728382493),(1628,851280947035095208),(1629,1876144),(1630,113258019872839),(1631,74962108706231131907154087),(1632,12282093703),(1633,927843786074808391),(1634,67103057766469778748882970),(1635,7158129430351393734795),(1636,1126034063570518237),(1637,75566571647587284057178284),(1638,1121523862846480534),(1639,8412584591307564245134),(1640,837755299107913761),(1641,1116991675178483832),(1642,1058467972115472523),(1643,1089994261569142806),(1644,1099011914976608434),(1645,66528306159702),(1646,584378731125893080478945517743),(1648,4501501009324950544426),(1649,85772310077578),(1650,1058442681200779430),(1651,106115422871709),(1652,128103306305670),(1653,941366132379713688),(1654,62871780364736984255660168),(1655,1053939081372049575),(1656,68915893012529460567990440),(1658,68915893003520062289993895),(1659,1089973376687399081),(1660,136905439584425),(1661,12953551017),(1662,8707795544681603104920),(1663,564568668182777957857818312857),(1664,1094478076094898346),(1665,9150679563924799938729),(1666,1094477526070599854),(1667,106114617548957),(1668,1089956881932107809),(1669,124806650757288),(1670,8412557571359201657000),(1671,66498041368780108440174737),(1672,8412526040113757872262),(1673,106115422871725),(1674,106115489980585),(1676,1013429227063165089),(1677,75566534569430661262082223),(1678,8670843516337842946223),(1679,9187568525932603302062),(1680,837722862910914592),(1681,6899906541816393212058),(1682,106114214764689),(1683,6936818042713054355603),(1684,133603213631623),(1685,8412557571358731862166),(1686,8412557571358731853959),(1687,1015927),(1688,1062978719843836074),(1689,544998782669103126),(1690,797195961876471822),(1691,9187491977930661314694),(1692,1103498469489172659),(1693,9224214307853374431371),(1694,824254950485975175),(1695,128655746261056),(1696,9224214310602354802835),(1697,136905439903924),(1698,619041052373462164020567072902),(1699,4722911471757045719072),(1700,8302034751046783672473),(1701,123708011577497),(1702,14228807835),(1703,810742502202212376),(1704,1053941280395296874),(1705,100617059377302),(1706,43434668982289),(1707,9224218816400804126867),(1708,4612185953724113739808),(1709,74962366960670154341843112),(1710,927840490828922958),(1711,792729753094529159),(1712,869290946759827591),(1713,4243233079294842822703),(1714,15704383535),(1715,495422350444249105),(1716,1008919573410086987),(1717,684603224292065306),(1718,6715407572583236853894),(1719,10200997911),(1721,4243142982560129671193),(1722,8633913996085943459883),(1723,1008905284121591904),(1724,544755279439118145865691332752),(1725,70729023428980979902242951),(1728,102264782405655),(1729,12215058455),(1730,1008919579114192929),(1731,1094475326913101992),(1732,684603224963620951),(1733,98967590600806),(1734,4058747597217511890961),(1735,4353827965996116664345),(1736,85771571437601),(1737,66528171712537),(1740,1089975026156232870),(1741,127557241798801),(1742,136355146326136),(1743,810746350761476216),(1744,16241352790),(1745,8966176069101918019757),(1746,1010194739574902038924224159782),(1747,576496490458308633),(1748,25840670916625),(1749,74054934573054055740252334),(1750,495439392941662246),(1751,43433930907686),(1752,869298093920878737),(1753,15033393248),(1754,106114483200145),(1755,554661217604986372478236524689),(1756,123157517099104),(1757,576527830432407599),(1758,869294245697290397),(1759,974903),(1760,73147133381172415805235314),(1761,463918595744325646),(1762,50582501416986),(1763,792729753027199111),(1764,25840670949393),(1765,16242073755),(1766,9597050912),(1767,12953297041),(1768,927811900170747990),(1769,619041655655681274726556475562),(1770,355816808303009809),(1771,810745251450986582),(1772,100616455266439),(1773,837770148085809267),(1774,9224218816401206624403),(1777,102265118662742),(1778,128651451351150),(1779,1058442681200550027),(1780,9224430507023834407051),(1781,932341891634380939),(1782,70729798237268071574225031),(1783,932345739992227975),(1784,436892598523895825),(1785,797205857883873312),(1786,136905574064281),(1787,562985691509096480),(1788,129757473013905),(1789,98967926202454),(1790,127558450012336),(1791,563013179702468663),(1792,4612230989720387510304),(1793,1013428677307007121),(1794,12953264273),(1795,564568668182813981154997411985),(1796,68917073752772812697968785),(1797,43434669105184),(1798,106115020251311),(1799,927788804386013201),(1801,128650847346794),(1803,9187523509178924023961),(1804,1013430876934242449),(1805,35737282199569),(1806,564568668109027014758045581457),(1807,75264044999740254395580576),(1808,68917073752787108832157841),(1809,74960485185556819997065248),(1810,576523981403512891),(1811,576525630872313915),(1812,32439284244505),(1814,11677851734),(1816,127557241938065),(1817,873798944836411561),(1818,563013179299782685),(1819,8597209675625615868073),(1820,100062403944471),(1821,4612231017210392879163),(1822,9664684048),(1823,1121512868468334737),(1824,98967925956694),(1825,435805674616520401644369838214),(1826,100617259581466),(1827,1089941486756020327),(1828,74960116115567355575533600),(1829,6752197464743073595478),(1830,581899223679473075245322403996),(1831,1094498969097773234),(1832,12483256422),(1833,66801121247810366739685512),(1834,116006597615641),(1835,616563056637872164009267445920),(1836,85767678861345),(1837,616563056637872164558351892637),(1838,8965941876972485673080),(1839,576525630670594095),(1841,581900129672843494267743715462),(1842,136347495702621),(1843,13825335343),(1844,133049497862254),(1845,1982583),(1846,8634121164425769902251),(1847,4464404830053214715921),(1848,133049497895022),(1849,16241393774),(1850,873798944970449034),(1851,4612231018861271253048),(1852,6899902034916351762566),(1853,70730351734181820101673098),(1854,100617126535303),(1855,8264843959895968981024),(1856,1094477526069411866),(1857,100617259581454),(1858,6509797390),(1860,576529479699882031),(1861,783696712094892135),(1862,1067478468093370536),(1863,136903157743785),(1864,1053912689737121839),(1865,1126033510593151158),(1866,1117021362663121002),(1867,16711876777),(1868,12483264539),(1869,62569032459546609885388952),(1870,9187320818606443684009),(1871,837748698682490902),(1872,119305401016352),(1873,12214788183),(1874,133056612253882),(1875,136349106495504),(1876,1116994972639232050),(1877,1053944575707963435),(1878,869298093518225553),(1879,391856601981902880),(1880,79173159346191),(1881,619026846056118565188234576006),(1882,106114483224733),(1883,684615320799477847),(1884,1053947873035296801),(1885,58337017233059922631131160),(1886,5071166958397245167819355738964136),(1887,4612235520810355974203),(1888,1053965470992777249),(1889,3570137421548684402711922130141318),(1890,62871116281940435107168392),(1891,105563586494497),(1893,128655746359360),(1894,9224466535821591634066),(1895,837749804301860987),(1896,5792966772361025167496),(1897,56825306493165181198278796),(1898,1053912689737121878),(1899,105565599522880),(1900,107215268880409),(1901,105559962165281),(1902,7084207325725359611937),(1903,864793391291703329),(1904,8707800020237240721440),(1905,1053955575388168256),(1906,62266763791350847345672256),(1907,113262583472192),(1909,1053922586415644783),(1910,67706967116343191293632608),(1911,136352327721024),(1912,8302034751047320739985),(1913,616563056637872157411526582429),(1914,1121515067424448672),(1915,43435071856657),(1916,8302034751047320412305),(1917,927847086018904097),(1918,869298093920854161),(1919,105563586265121),(1921,819734300173066256),(1922,58639802126322834567553158),(1923,619043469044415206317796597894),(1924,128656685924470),(1925,123159127793742),(1926,1022419930287661190),(1927,619043469044415206316051751046),(1928,5071082778171899526625495701979168),(1929,837748700830187535),(1930,797203658860584992),(1931,9150638973249540505710),(1932,125904550895649),(1933,1117015860943790113),(1934,1008906376451637281),(1936,8302034751044299792417),(1937,1117021364273741935),(1938,128656685891695),(1939,8412557571358933221526),(1940,133049564938337),(1942,12953460782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577878 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea4afc0790d39 0x6cc0d5817f040a 0x1140d884331b06 0x816027858907da) (w 0x10cc102829509f9 0x6c4027858907da 0x13f610e8708840b 0x5aa4bece090dd9)) (q (w 0x6240bd49fb80c2 0x4dc5184a4f80f6 0x29ce039817a9463 0x1ffa54dcc4f0bc9) (w 0x141a56cc771188a 0x95c1934ae390ba 0x282e1e98a0a84af 0x42a57ec2c71a4d))) (q (q (w 0x161a580c0030016 0x115c05c4b5f8a66 0x2ea608d80eb16ff 0x2dc6da829f0941) (w 0x1e1a08dc11b01d2 0xd41764bcb854a 0x1840298bcb016e 0x1aa436487870fca)) (q (w 0xbb4520814a85db 0x1aa4364878701a2 0x13946db42ed8dda 0x31e468784770dda) (w 0x2b425080e906be 0x1bb4034837f053e 0x128414f89b09483 0x46c0b4836106be)))) (q (q (q (w 0x5f208dc6ed1482 0x3a45a849b1827e 0xdfc050829f0942 0x1bb4176811b1b6a) (w 0x6440c386c90d52 0x64c3c3817f031a 0xd422b80c08237 0x3ac07484a1053e)) (q (w 0xa7e53b87a30fca 0x48c0b480351b81 0x128214fca77053e 0x3a40b182ed9d5a) (w 0x2b46de84a09483 0xa7c5208123006a 0x61c35486ed14ee 0x64c3c3817f0322))) (q (q (w 0x2f7c250429f8236 0xbb2520c123006a 0x36d4520815701d2 0x6440c386a90dda) (w 0x46c0c9878702fe 0x634364411b853e 0x3bc458f411b8236 0x2bc0b941578a06)) (q (w 0xbb6041817c853f 0x1164520c85d0a09 0x1e8c3f28157054a 0x55e08d87d502fe) (w 0x1b240ab81890d51 0x60c35441579a12 0xffc3768585054a 0x141c282840b163e))))) (q (q (q (q (w 0x5fc43287a30fca 0x29de0ab811b0faa 0x140c58f81830dd9 0x116431986a9094e) (w 0x1e8c3f2886514ee 0x55c08d87d502fe 0x55c0c7878682af 0x6144be46a98d52)) (q (w 0x1aa43d181570f0e 0x1aa608d87d50fca 0x3024bec00b198d 0x29de035816b0242) (w 0x1e1c354818b0d91 0xf3401f415782ae 0x6bc2058508807f 0x1aa61f88948879b))) (q (q (w 0x2924a4c1f1104d 0x23c0e34b5188ba 0x3441a04bcb8232 0x62435c4c35858e) (w 0x331e22f84909877 0x188c66fc2c71a81 0x2e165c2842e99e7 0x70a684c4d11509)) (q (w 0xc0c17f81f1058e 0x2bf61ae8afc9a1f 0x12fa54cc6071531 0x142c2a34d1788be) (w 0x16a45a84547841a 0x32562188c9496a3 0x1c5a309c6130ef9 0x43238bc6231e1e)))) (q (q (q (w 0x188c2c085850a26 0x2c2474b410d89c2 0x65422f8ee49a4f 0x13843bd8617114a) (w 0x12426a0c86b0926 0x1dec0ca845f0c2e 0x21ac27088a5144e 0x19e407485ba9ae3)) (q (w 0x1ae42f28857024e 0x13946b880f301f6 0x6542c48d410ef6 0x1b6242bc86b114a) (w 0x65422f88571392 0x21ac3bd878b114a 0x3506148804490af 0x6bc17f89d3024d))) (q (q (w 0x1d6c35684af1bea 0x29a448880f30d9a 0x1bc40c28177150e 0x21ac3e584e10f76) (w 0x274e45288570c56 0x69433c86330a11 0x1f2c07980fb0d9a 0x18ac4528b0d163e)) (q (w 0x21ac5698c5310ae 0x12bc54586cc9ae3 0x1ab40d48e189afb 0x35c458f817d00f6) (w 0x1eec4e98d7d161a 0x22945698c5309c2 0x215c315886b0f96 0x185c65e849093a7)))))) (q (q (q (q (q (w 0x35c43e5845f09c2 0x4dc37888a5032a 0x215c315886b13a6 0x124c2578eb693a7) (w 0x1f2c452819513a6 0x215e43588570c56 0xec42498aed0329 0x21ac45284af0b3a)) (q (w 0x16742f488a48b3b 0x1c361e9870c93a7 0x14cc50783d31a2d 0x111c50384c713a6) (w 0x65462988570c2a 0xec42ce886b114a 0x1d74315877493a7 0x117c55186d89a2f))) (q (q (w 0x35c643588a5032a 0x35c43158aa30de1 0x21ac452819508be 0x35c457f8d169ae3) (w 0x167442b8501098e 0x1c4268bc86b0762 0x2c3458f47118c2e 0x215c2808c531a2e)) (q (w 0x22942ce886b15a6 0x159e2b387849a2f 0xec432e852f154a 0x140449f89d3058a) (w 0x21ac0ca8ad310ae 0x2a9668b88a50b3a 0xb141d88dc3127d 0x2a94039843113a6)))) (q (q (q (w 0x215e42b86249a2f 0x16dc5fa8c8b17e1 0x181c2f485e50afa 0x1c5d74d719d2e) (w 0x322e6458baf801a 0x16243888d7107b9 0x2a945698c530c66 0x215c22f859d1a2e)) (q (w 0x21ac45281950762 0xf761d4893e832b 0x274c16283b1032a 0xa2c5d88b78832b) (w 0x274c20782c48b3b 0x6542b38aa50862 0x274c16283b107ba 0x24c451983a4832b))) (q (q (w 0x2c5ce42c58b5e 0xf761d384368763 0x232a207c07b0821 0x148c3194437944e) (w 0x5c0c5877c8acf 0x82e105879c8e23 0x1b0242bc1950c41 0x6543be874d1b4e)) (q (w 0x2296329885690d7 0x39ea465cd6510ad 0x24fe333802d0006 0x1ed47338c2b0e59) (w 0x274e1458bf88e5b 0x1882513c7b50c41 0x8a478849db93b6 0x2b165628778954b))))) (q (q (q (q (w 0x7e2569ca690e91 0x333c13a41f98442 0x314e1bf81949763 0x300a667c1850dbd) (w 0x27bc36d4c038c46 0x12240bb46db8592 0xb9416e85a28913 0x3af41bc49ef8c46)) (q (w 0x345e68986231a2a 0x238c0f58c550129 0x7741aa8d169ae3 0x134432d8d509a2f) (w 0x138428d8e4d0de6 0x1a244a786ae8a37 0x196e0bf81b30362 0x25ba379c0db0215))) (q (q (w 0x3bf24a7c4e30362 0x112c2c24d7d86b2 0x2cb63028b2c9aff 0x36560448031017d) (w 0x365e42f899d1bb9 0x36f614b82b51b2a 0x217c2c880351da1 0x2fdc6de89d318ce)) (q (w 0x26743e08793056a 0x323a6dec2971b2a 0x36c43bd8dbd0c46 0x36c43bd8e5902fe) (w 0x8a44864dbd82fe 0x80c06082710806 0x1b841ad8709006a 0x93c1bf877b030a)))) (q (q (q (w 0x161c2c2817f1b7a 0xdfc16c4dbd852e 0x1ef44f58ada9b83 0x5fc6e08dbd08b2) (w 0xdfc3bd4adb852e 0x1afc14b817f0316 0x26ec16c4adb95b6 0x5fc4dd4dbd82fe)) (q (w 0x37040c5877a9b83 0x37040c2877a9bbf 0x1545b187089bc3 0x18406080bd006a) (w 0xdc58f83cc96c7 0x384605e80bf0806 0x267404d89e116c5 0x470884e10c46))) (q (q (w 0x102a5b1c7930f82 0x8c060812b0806 0x16147088b630062 0x1b84647800108b2) (w 0x1e4c6ef86bf1bc2 0x36f456d817f0f82 0x492201cdc10ef6 0x284011817309de)) (q (w 0x102c63c4adb8062 0x2b6c05c8b6380d6 0x2b6e074835b0062 0x26740b480ad16c5) (w 0x62c35f80e915b6 0x1dec0bf87c10f26 0x100c720835b1b82 0x1dec64784591b7a))))))) (q (q (q (q (q (q (w 0x64c3de40ad9b82 0x2b66e0877b015a 0x2b60568de10dc1 0x22c44ef8c1d0e11) (w 0x13bc258840a8807 0x12c626b84b09163 0x2b6e09280230171 0x1afc4fb8049041d)) (q (w 0x1f040c181890dc2 0x25ca024c0ad0d3a 0x1dea647c865163e 0x2b434e8049031e) (w 0xb6401d820e8093 0x26844318466815b 0x48a233c2d90346 0x2aba4d0c0330212))) (q (q (w 0x383a6dec12f0092 0x102c282869d0876 0x1243e087931c12 0x10ec4ee87bc8877) (w 0x48c09581590926 0xcc0978049032a 0xce2338dbd133a 0x1f2a21dce410181)) (q (w 0xce23389f70066 0x4aa4eec49317fd 0xc40978049155e 0x119c02489dd133a) (w 0x1f043c98e090f7a 0x2f7c3844467832a 0xce01984671b6a 0x142401181650171)))) (q (q (q (w 0x3ac071844f0222 0xd40d0812d0342 0x1f043c981a10256 0xa8c53b4467806a) (w 0x119c27784f50816 0x119e0d087c10f26 0x5bc074835d0e11 0x382427781a11162)) (q (w 0x1e4c3e0840b00d6 0x277651180b89163 0x22c4097899d0062 0x12427a840b00d6) (w 0x1e4c704820f0342 0x2abc09248b18f82 0x124284844f01d6 0xc43e087930342))) (q (q (w 0x5642788ada97ff 0x26740188bff02b6 0x1e4c70481a1025e 0xb7c64b41598f82) (w 0x188c19f833d02d2 0x2a5e1ae8a9682b7 0x1c220adc15b0181 0xdc0ad806916c6)) (q (w 0x38240d08b1f09e2 0x56e54b87c10f26 0x5b428480eb089d 0x22c40ac8a9702b6) (w 0x1e4c3e0820f0342 0x102c03589dc82b7 0x119c097815909ea 0x1e4c704815b006a))))) (q (q (q (q (w 0x83c0d080490f82 0x2346eb8dc682b3 0x267401984e30002 0x7540ac81a1041e) (w 0x28e0518a8082b7 0x1cc0248b030249 0x38c088812a88cf 0x119e0d0803508ce)) (q (w 0x68423380230255 0x2c245d94467806a 0x10c42638e4114ee 0x1f043c984ed09d2) (w 0x5643de81a10092 0x27dc3bd819503aa 0x22c6249815b041e 0x277603584510181))) (q (q (w 0x68405180eb08ad 0x1f24422887d129a 0x1f043c989dd1612 0x27dc0ca80350342) (w 0x119c249815b041e 0x28c13c88b08147 0x22b405f40a388ce 0x5643de81a11c82)) (q (w 0x27dc3bd803503aa 0x4b20adc0a3041e 0x56c24980350342 0x1f043c9845688cf) (w 0xf42456c46701d6 0x4ac0e683a50056 0x2e4103806100d6 0x3ac07188ad017e)))) (q (q (q (w 0x28c0ad849308ce 0xd40d087c10f26 0x56e44c8c788147 0x83c54b804902da) (w 0x124018898301d2 0x36c40ca81590f7a 0xcb43848a970342 0x119e07980a3041e)) (q (w 0x1e4c233899d18cd 0x188c10780a3152e 0x365c018812288cf 0xcb438480e908ce) (w 0x2a5c0d0862307d6 0x30921f5c20f0146 0x320c09287c91e2a 0x5a46db840108ee))) (q (q (w 0xcb438480e902da 0x1d2c02487930062 0x2a5c6d8877b02b2 0xfac019820f0146) (w 0xa5c6bf44678342 0x15a4523856d0f5a 0x1f2c38480e902da 0x181419687c50a62)) (q (w 0x5643de874b0c0e 0xcc10780a3152e 0x13f22b4c1a107d6 0x15a415a833f1b2e) (w 0x6841f5803308ce 0xfae10780a3152e 0xfcc1d2803716fd 0x38c42f822300be)))))) (q (q (q (q (q (w 0x1a40b4816f01d6 0x28c54b87c10f26 0xfac0008033041e 0x365a233c1a102b2) (w 0x1c24074816900c2 0x6840ac80010066 0x119c10780a3152e 0x18b40ad446787d6)) (q (w 0x1a43848c830f92 0x1e4c0b681690802 0x28c54b87bd0092 0xfac0008033041e) (w 0x119c01881a102b2 0x1c240348ba882b7 0x1f043c9815b01d2 0x2dfa0adc1a10146))) (q (q (w 0x3ac074870900d2 0x13f60d087c10f26 0x2c243e4862d1131 0x5b40b481250802) (w 0x119c018815b09fa 0x1ef402487c10f26 0xcc10780a3152e 0x6840ac83eb0002)) (q (w 0x1f2c2b78a4682b7 0x181c30287c50a62 0x1d2c1f5872f02b6 0x56e10781590f7a) (w 0x56c03980491605 0x5a404f812287d7 0x83c0518a970342 0x138a04fc3eb02b6)))) (q (q (q (w 0x6844ce80330116 0xce0ad820f02b2 0xc427584310875 0x1545f941698092) (w 0x36d40ca816910be 0x1c24034816f098e 0xcc04f80e301d2 0x1ef40518a9702b6)) (q (w 0xce10781a102b2 0x2fda02ac049128d 0x27e10e8357050e 0x28e1aa83570e11) (w 0xde20acc0010969 0x16845c5415b8146 0x18820b4c6050586 0xf94138416f8426))) (q (q (w 0x28c1bd43e584e6 0x10060d9840287d7 0x3be2201c9790d7d 0x181c552443b895a) (w 0x13f6024893888cf 0x106e33d841b0b0d 0x14c614a8bb30ef5 0x15a62c08dd31801)) (q (w 0x1243bd887d11fd 0x69464748998ba6 0x8744898c00915b 0xa543e586270452) (w 0x2a43038d449163 0x35842c38c0106fe 0xf9447d827303a6 0x32dc3de4913852a))))) (q (q (q (q (w 0xd0c1ac8d4b0dc2 0x22c418983790d7e 0x84c3a582951226 0x5ba458c7cb041e) (w 0x83c114894d90aa 0x30024bcc7cb0c4e 0xf9447d81d308ce 0x83c024879312f2)) (q (w 0x21f43bd87cb0c4e 0x9e427e499d8ba6 0x1d2c458877b133a 0x100a27ecda10f8e) (w 0x23542f587bd1612 0x2f4c2ab866b0af2 0x9e43e087930c0e 0x100e76a82291bf6))) (q (q (w 0x233420845578f92 0x10c420c83d30f5a 0x161c03986070aba 0xf9447d8273181e) (w 0x8a476a4411841e 0x1dec2ab84118822 0x83c109874b032a 0x155e27e87c91b42)) (q (w 0xa541148c0f02b5 0x1f242ab815b9226 0x83a27ec20f09fa 0x1044107415b82b6) (w 0x1f240ad81950426 0x1dec20187cb0b56 0x16ac3e4815b032a 0x1d2c3e58da109fa)))) (q (q (q (w 0x144c3e38213041e 0x100e187899882b7 0xce0198e6f0d39 0x1f0c2b98da10c41) (w 0x56e0ad872f0426 0x1ef4102886307d5 0x65431386290f92 0x83c0ad87cb07d7)) (q (w 0x5ec080813082b7 0x14d4491410182f2 0x83c3e583eb0092 0x192432841318ef6) (w 0x14a406282b9070e 0xbc60f382f105ea 0x1dec3e5804911fd 0x1ef21c3ca970dc2))) (q (q (w 0x1afc24984af13da 0xe1c43e830d0bca 0x1dec0988a970dc2 0x1f2c1f5874b0092) (w 0x3692098c343041e 0x1243c887070202 0x14bc0ad85890426 0x1d2c3e181e70ae6)) (q (w 0x310c4f6410192be 0x12420081ad0f7a 0x14d43e583eb0202 0x406150820f06fe) (w 0x28c1ac86e11d12 0x1f2c1f582130262 0x21545474131841e 0x222c47d82290f8a)))))))) (q (q (q (q (q (q (q (w 0x1f2c1f582130642 0x6b61078131008a 0x14f410783eb1299 0x130a1c3c7cb0be2) (w 0xf92200c6110a82 0x1f2c1f58049124a 0x8a40d6877b0686 0x4c402283870f8a)) (q (w 0x80c13841ad841e 0x1f1411481ad0522 0x83c0988045070e 0x6b674487c48263) (w 0x1f2c1f580491c45 0x4043704411841e 0xe6c29d841106b2 0xb941a1820f0b7a))) (q (q (w 0xfc458341018262 0x1c241d2824711f2 0x40429a85330b62 0x18143e087930f8a) (w 0x4c4172820f02b6 0x1f2c1f582131d12 0xe1c3e24101841e 0x1146fd88fb0452)) (q (w 0x4c4172820f0202 0x4c644c87ca8203 0x12409880330dc1 0xae2019c77b0e96) (w 0x193c0bb8941018e 0x360c5618e49158e 0x1d2c02487070f7e 0x56c2c482130642)))) (q (q (q (w 0x1f2410787cb07d6 0xcc35f887d0ef6 0x25e45fb40338f92 0x83c0ad86050f26) (w 0x36ea063c7c90202 0x84c10787cb07d6 0x31e3e180c70e5e 0x1cbc208834d05e1)) (q (w 0x18742f887c51a36 0xde43bd887d018e 0xc843a587930f86 0x56c30285890426) (w 0x404297820f0f96 0x4c64e18bd6818f 0x159458383fd04a5 0x16c438483a5044a))) (q (q (w 0x4c43e087930b66 0x14bc107815b0426 0x15cc29985350202 0x31c3e1874b03ce) (w 0x1f2c1f58213035a 0x14545cb41ad841e 0x1144e98d1b0e12 0x1e4c0638535035a)) (q (w 0x404107815b0c0a 0xcec1148514818f 0x37ec1618b97035b 0x270c5cb42538c0a) (w 0x15cc4e142f18ae6 0x2a3c3e2434d83ce 0x1c2464b834d17ca 0x1cbc2b981e705e2))))) (q (q (q (q (w 0x1f043a587c304a6 0xfac0ad86050426 0x404297820f0f96 0x20a2178c0c7040e) (w 0x8343e1834d8ae6 0xe1e38482c30676 0x18143a580330536 0x9e4080820f02b6)) (q (w 0xce17880c7040e 0xbc401985310089 0xfac02480c704f2 0x1f22019c20f0f96) (w 0xfac02a40c79272 0x1dec10782790f96 0x94c0634055852a 0x12414a877b00aa))) (q (q (w 0x9e4107815b0e96 0xa6c051838680ab 0x56c302874b0542 0x1543978279041e) (w 0xcec106834c8147 0xfac024894704f2 0x18143bd82790f96 0x1f0c051820f02b6)) (q (w 0x28e02a872f0e96 0xb0c350895f0d2d 0x15439787c30146 0x56c3e0874b04f2) (w 0xfac4f44055841e 0x15cc3e58213041e 0x39b42b440a38f86 0xd040a0836a818f)))) (q (q (q (w 0x754425885f10b6 0x379c1f281ed0152 0x16042b28d1b0b0e 0x31c114827304e2) (w 0x1e4c0ad86050066 0x83c051872f00aa 0x9cc4be80948203 0x13e4095851083db)) (q (w 0x1cc2c3804909ea 0x8a4138820104e6 0x56c3028033018e 0x28c39780550f26) (w 0x44431284e3041e 0x9408081ed16ba 0x8a413883e504e6 0x56c3028033018e))) (q (q (w 0x28c39780550f26 0x3a143704101841e 0x217c3de83410282 0x1cc46c8dfd1096) (w 0x8a41388273004a 0x56c3028033018e 0x28c39780550f26 0x2fc2019c101041e)) (q (w 0x109202ac35d06b6 0xd1c19340a387e6 0x4060ca84ec818f 0x10b40adc3bf12ad) (w 0x56c28341ed8856 0x56e215842d0a0a 0x24ea107c96f0329 0x14544c34253830a)))))) (q (q (q (q (q (w 0x89c1148b0513e6 0x2340f68e0285e3 0x112428284e10892 0x4dc375438789c2) (w 0x11242708504877f 0x380c256895707d7 0x102c2248a328823 0x1fda27ec4e11c06)) (q (w 0x1fec3fc86eb156a 0x65451d8c7f0f0a 0x61437745319486 0x21dc13045418f12) (w 0x12bc27085c3134a 0x138442b89a5015a 0x290c02284af032a 0x9e427e85311aca))) (q (q (w 0x1cc70184af0ac2 0x1882056c387008a 0x2b421542618b86 0xa94208844909c2) (w 0xdec194837e815b 0xe1e24e8d8e8653 0x123a208c9b30089 0x158c162448f881a)) (q (w 0xe41e280ba89fb 0x4143e340bb874a 0xf7c115855c878b 0x189c02787fc8a63) (w 0x15a60688b448aaf 0x8a413981ff104d 0x19260848e4a8bd7 0x1aa2328c0d71495)))) (q (q (q (w 0x2d414f46a180ae 0x1aa62708000853f 0x5aa383c54f0851 0x21b4537806712fa) (w 0x1fb44c4811d1612 0x200c42e40678f56 0x8d45a58c9c8e5f 0x13b42188b831d8a)) (q (w 0x1d2e19084930482 0x11bc51c865f0ffd 0x1d2c31182d9096a 0x3cc39b853309ca) (w 0x179424982dd05fe 0x9040f5859105ca 0xc841b281950fda 0x22e44f887ba8e97))) (q (q (w 0x16141fa85630852 0xb645e6844d0b9a 0x1fd43d587ed0872 0x1d2a3dfc321032a) (w 0x33a43df87d9033a 0xc841b280670d9a 0xb942f2873705c6 0x7ac2c882dd05fe)) (q (w 0x19e3c587ed0482 0x239432989150c41 0x19c3ba82f10452 0xb7417f87f5032a) (w 0x1fb412081eb0b22 0x1b3434187ca80cf 0xdfc3ba86f1023a 0x17940338cf106be))))) (q (q (q (q (w 0x164416e82e505fe 0x9d412087ed03d6 0x6766fa810a80cf 0x43a341c2c919f1) (w 0x23b415d86831772 0x1d2e145810e8d07 0x1efe15d80dd04e2 0x1ac23e0c1951591)) (q (w 0x3b740c587971bea 0x3cc341817b0e02 0x1fde03982c7038e 0x1fda414caff1dd5) (w 0xb1c0e383971a72 0x21f676e817a8fef 0x1caa3e0c7c10cdd 0x19647758573104e))) (q (q (w 0x222e69b81588e57 0x19845a08bfb10bd 0x22c6000810a9133 0x222c2f285a91131) (w 0x23941cb83930552 0xb1c0e382c90cb2 0x307c5d887c09117 0x1964472872b1116)) (q (w 0x72417c82bb0c46 0xe2c28782c90cc2 0x143e3fb82c7038e 0x1eaa395c8610215) (w 0x1c2c00d87c18c52 0x20a4310472b8e56 0x143c464872b032a 0x9da395c2c7038e)))) (q (q (q (w 0x1cac19ac625066a 0x143e28787f705f2 0x2d0428788e514e9 0x71e16381c70592) (w 0x39f469e8291192d 0x143e47681c70576 0x1cae3e8818d0d89 0x1c4600b87110d81)) (q (w 0x1fde3e588d30d99 0xb247358b411d21 0x222e46787d09053 0x71c08484330329) (w 0x1a414c8290592 0x350c264c5350992 0x23b431182bb1052 0x11416481c70a26))) (q (q (w 0x654734450f8a1e 0x15bc57f87ee9053 0x654739456f8ae6 0xb24287856f1133) (w 0x232419a80449193 0x143c0e38cc105f2 0x23266d4869e8a1f 0x42416484330a1d)) (q (w 0x6a472b41c7838e 0x331a219cb1f14fa 0x654745450f8752 0x23562b98856919f) (w 0x2f923dfc2270f7d 0x65473848ff8c0e 0x347c0228d651227 0x88c28988ff0ca6))))))) (q (q (q (q (q (q (w 0xaec6a18535021e 0x71c47687bf0592 0x27c435241c785f2 0x21240a189fa8447) (w 0x1f3a0a1c17f1832 0x391c3e847318e62 0xc0318e428f7f 0x2de44768bae80c7)) (q (w 0xaec113808f0baa 0x7d41814923801e 0x24e624b8003038e 0x248e15d82c91246) (w 0x24e249dc7b51ce1 0x116a49cc2c90576 0xe8432a8afb09ea 0x194c49d4947873a))) (q (q (w 0x2ee4429894d832a 0x89c39489471e4e 0x188c0e382c91272 0x71c18148539246) (w 0xb2424b810e838f 0x6c541410f8576 0xde467d82951aee 0x125e4558bb90576)) (q (w 0x22ac164801b14ad 0x248e02283590686 0x37449cccbb19e1 0x125c1958923052a) (w 0x125e1148d308657 0x248e2e98bb7021d 0x1112195cbb90656 0x7d44a3cd1703d6)))) (q (q (q (w 0x2ea4afc5d3176e 0xe4c1cc807114e6 0xd6425a8b01036e 0x17a42f1880b0b62) (w 0x75410181ff1a86 0x2964194817f12be 0x251c00082ff01e6 0x174c5db86230c96)) (q (w 0x27a205dc32b05fa 0x1f643e885c10ae6 0x22ac022801b0fae 0x188c32580bb128e) (w 0x1b9a1c9c32b05fa 0x12841a18359196e 0x192c0ee851d136e 0x148c3f681d70c46))) (q (q (w 0x99c1bc45c18fd2 0x18b400d87350b82 0x188c1c987e90f9e 0x32ea05dc0bb0656) (w 0x22ac00d4267852a 0xe4e3118cc88657 0x334a2e0c28d1c65 0x192e5c68c4710f6)) (q (w 0x68c3658a250f91 0x2ec3b9864b02fe 0x11a42c682b68c97 0x17d45b4860f0192) (w 0xbac7548349099a 0x22ac400864b0dde 0x3642064c0bb0ee6 0xade0bf837f0526))))) (q (q (q (q (w 0x309a234c17f115d 0xa340f58cf71372 0x99c222464b8c46 0xaa472242678c96) (w 0x351c09f86e1191a 0x1cd615f82fe8c97 0x26fc22f80f30ffe 0x192c37887cb0982)) (q (w 0x3244558bdf027e 0x13a2325c0bb0ce2 0x192c06488ab1882 0x2ec022846904ce) (w 0x5dc07d87ca8193 0x2f7c366864b827e 0x99c06484cd11ee 0x32605d804508d2))) (q (q (w 0x1334455846909d1 0x21e405d80c90eea 0x21e2064c0bb0192 0x1dd426684e90176) (w 0x99e05d84691156 0x99c6e682871969 0x99e02284690192 0xade0bf887b056d)) (q (w 0x1882234c8b9144d 0x2b94378480b8ce2 0x10c42c249478eea 0x18a4127828709d6) (w 0x250c039894709a6 0x20fc36b44d39a0e 0x341c4a1807309a6 0xa1c05d8379056e)))) (q (q (q (w 0x134e0398ae4856f 0xdfc4a186e302fe 0x1d9c14383791a0e 0x138a15bc0bb056e) (w 0xa542c2811d19d6 0x257e12a85e5115e 0x5fc07980bb12ed 0x26664ad86e292f3)) (q (w 0x25e44cece0d05fd 0x1e5c2e08d7710b6 0x27b436b4979856e 0x5fc406877510f2) (w 0xd7c4bc80bb1156 0x2674079829506f2 0x138c2bb8cec9387 0x2c041cf807112be))) (q (q (w 0x47401f84b5036e 0x270c39b85e50a66 0x39f44ce81d5056e 0xa541bc82e506be) (w 0x111201fc255115e 0xfc15b807191da 0x311c03880c892bf 0xfc4bc82b704aa)) (q (w 0x25e412a82668193 0x4c0d1810a84cf 0x17041b48e7d0606 0x257c68a828d03d6) (w 0xadc01f80c904ce 0x4c168403f8176 0x32601f80010216 0x16c4133c8f10969)))))) (q (q (q (q (q (w 0x80c2f485e31a86 0xfc00080c90606 0x3262e98bb7088a 0x1114064800905a1) (w 0x111415085d3176e 0x1f4a064c5d3176e 0x265c37142b79cbe 0x257e3b386c10f7a)) (q (w 0x25e640680fb0f79 0x1b8c50a82a913fd 0xde43ec83610bea 0xfc05d87670536) (w 0x1eea4cbc0c903a6 0xd841278cfd0fee 0x18a4000829b06f2 0x265c00d820f02fe))) (q (q (w 0x326064803f008a 0x1fde0bf89df17a9 0x1fdc5758c9f0dc5 0x1b040bf8bd50302) (w 0x1d9a3fbc03f0002 0x1b0405d899792f2 0xcac3fb803f0002 0x32601f80450192)) (q (w 0xcae45588890c41 0x285424982bf19ad 0x1ef407d832b0bca 0x4360890311ea) (w 0xfc06488b903aa 0x3a644e7432b8176 0x6c31486cd0f96 0x4022832b0fef)))) (q (q (q (w 0x332a195c0bb007e 0x7546c348898a26 0x43fb8044933b 0xde23fbc0bb007e) (w 0x144c04b8ccb0af2 0x754311899d0bc6 0x5fc4bc499d83b2 0x1b0405d876706f6)) (q (w 0x295a4bcc03f0002 0x26744bc834306be 0xfc06487f71206 0xfc6c3832b0176) (w 0x1e3a01fc0c903aa 0x12244e440c99212 0x36c536432b826e 0xb243028489930e))) (q (q (w 0x30fc0f88f0c8fef 0xb2428a88271532 0x16c405249799cd6 0x3b144ec882513e6) (w 0x1ecc1008f071e1a 0x2ccc17f8d050d4a 0x1e40418b051a52 0x18142e6883d187e)) (q (w 0x14741c78e6b0592 0x25e4022851500e6 0xb2474147b380e6 0x84c3fb87b31cd6) (w 0x2c923d9c32b1cd6 0x25e615f85b314f6 0x17a24cec5df14f5 0x1ecc3b649c3895e))))) (q (q (q (q (w 0x6cc4f547b38b9a 0x84c4308d6a939f 0x187c44387d1027e 0x274e41e85cd0c2e) (w 0xaa410988371019 0xd1c09f861b064a 0x274e2e689d30f06 0x27b65f881eb16f9)) (q (w 0x274e2e689d30fe9 0x27c61c4838b085d 0x27ee21783f10859 0xdfc6cc82471cb9) (w 0xbf42e989df06f6 0x291e6d486ac93ff 0x24660802b1045 0x23842f2819d094a))) (q (q (w 0x208e069803b11da 0x1b82525c5cd1cbd 0x295e34486af157a 0x6ac36f8bd915c9) (w 0x29de1548bc094eb 0x29ee18180f312b5 0x23224a3c079128d 0x5fc1f68a470c52)) (q (w 0x22dc1bc837b054a 0x3a6a523c30301e6 0xa6c1078379023a 0x23842f28a471b3e) (w 0x174c17e830301a6 0x1e45724a478c4a 0x189c3b986ab0dde 0x22ac0d581b302fe)))) (q (q (q (w 0x29f44a386ac94fb 0x22ac0bf81b30356 0x29f645b837a928f 0x334c540c6270e41) (w 0x217414d8a7d1507 0x3244a386750a0a 0x217652388ab088e 0x29f41bf829b1b3d)) (q (w 0xa6c74d8378928f 0x179408e85d31b3e 0xec31280d311c2 0xa9441188c881a7) (w 0x5fc06988b706f2 0xbf418180f3128e 0x217401d801b0ba6 0x15f45da40d38c4a))) (q (q (w 0xbe415e82bf199a 0x10ac2a58b54857b 0xaf615e8a929047 0xaf615e8cb906f1) (w 0x33044e5843d127d 0x93c33380970b0a 0xde450a8d9f1642 0xa6c345485d8ba6)) (q (w 0xaf615e88ed10ba 0x208a42ecae514ad 0x19ec2bf826300e6 0x11413c82a5135a) (w 0x111c30c81e10c4a 0x208e15e803b1156 0x10941fa854b0e05 0x208c6fe85850cf6))))))))) (q (q (q (q (q (q (q (q (w 0xaf401d88ab088e 0x34e022862501a6 0xaf60fa897f1455 0x36022abc5570ffd) (w 0xea33dc17b10ba 0x272c60748239156 0x218c0d588230d66 0x34e069892d0542)) (q (w 0x21760bf81b314e9 0xec464c6270f71 0x1b4414d8d5c927f 0x25fe431837b06fe) (w 0x1143dd893f10ba 0x6a42ec0d30ec6 0x34c42e87af1e16 0x383472240d3808a))) (q (q (w 0x20fc0398c8b10bb 0x5fc3c78cbb027e 0xa54785803b12fe 0x1b7c0398e84935b) (w 0x25e45f88d071286 0x18943d78cbb0c12 0x1d8c4d6851506f2 0x34c14a8f0b0076)) (q (w 0x74c29a8a18935b 0xa54785803b135a 0x21724d6c78f01a6 0x6ac5f180d302fe) (w 0x21764d6803b12fe 0x179461485b10c11 0x25431984ff00ae 0x93c12089430b0a)))) (q (q (q (w 0x29ec0f8885d17e2 0x5fc0d586df125a 0x18944bf8379139e 0x34c14a8cbb0076) (w 0x21764d687630f1e 0xdfc1f6893f0f75 0x21744d680d3052a 0x2176046842c87db)) (q (w 0x4744598ceb036e 0x7c417f85330bca 0x383439b82e506be 0xa541bf88a1116e) (w 0x3a14332411d9046 0x24fe58480130f2e 0xbfc3b080f31019 0x18242d885951262))) (q (q (w 0x1064614893f0bca 0x2442c28cfd087a 0x250c1278073011e 0x4745f88d070482) (w 0x228465d88230c4a 0x47614a837f02fe 0x27b44e58cf91045 0x32ec08e81d503a6)) (q (w 0xccc29d411d852a 0x37f465d856314a2 0x1822199c4470b0a 0x249c2f28625133a) (w 0x383417283330a2a 0x1614127892d17e2 0x111c6fe81ab0192 0xfb4450837f023a))))) (q (q (q (q (w 0x32606982951976 0xdfc0bf81b11631 0x32427087ad18b2 0x32446d803e81a7) (w 0x28340bf8b18823b 0x4742c2824f06fa 0xfc27082490f5a 0x6ac58c411d8192)) (q (w 0x35744318d4b02fe 0x13843d680d3023a 0x1b7a069c0c9007e 0x35745ec8c5918d2) (w 0xa9415080450d36 0x1d8c06982950536 0x326064803f09c2 0x2ea069c1c705f9))) (q (q (w 0xca444189a509ee 0x4760648bb901a6 0xd541bc88a11525 0x34b408e8cf91a22) (w 0x23b40698bb9021e 0x476411810f8192 0x71e1aa8a811835 0xbfc69682330215)) (q (w 0x2a0c0ee82bb05fa 0x8ce01d8bb9038e 0x33ec1508cef18b9 0x1894303823303aa) (w 0x2ee408e81b1021e 0xcc4312411d8192 0x47445081c701ba 0x43c01d80c91772)))) (q (q (q (w 0x2b440e3837a823b 0xec08e88630467 0x227a08ec10f0192 0x34341aa82ff0ad2) (w 0x1ec43c786231aba 0xcc606480bb09c2 0x1eb41248a9d0dbd 0x2ec27087bb0f6e)) (q (w 0x1af2199c11d0192 0xcc41508d4b1562 0x1edc3dc845f0666 0x47405d84e10f5a) (w 0xbf2087c10f0192 0x476150886311ba 0x13e468082450b09 0xcc4568829b06ae))) (q (q (w 0x43c16480bb023a 0x32408789a50192 0x3265e480448177 0x15a2087c02512cd) (w 0x261a08ecc350482 0xcc60e281c9071a 0xcce3028d010ad2 0x30421bec4311b85)) (q (w 0x8f43fe43ed9c6e 0x10662908e8c847b 0x15a63ae85ff0f09 0x28bc36c81830d29) (w 0x236e01f8194913f 0x16246ec39f161d 0x181c5b940598c0a 0x8161028194927f)))))) (q (q (q (q (q (w 0x23fa4b3c607183d 0xe745c748ff844a 0x25f6007897c92ff 0x184a258c1a90961) (w 0x164199461391b6 0x10e316804280b3 0x3c1a199c60513a1 0x75c693462d8c0a)) (q (w 0x2b60d780ac91b7 0x22c2397ccbb0e5d 0x74c03148b189c2 0xca619489fe80c7) (w 0x256232ecafb0cb9 0x2424507495995f6 0x183a4e8caa7135b 0x15cc499460f8c52))) (q (q (w 0x27fe0ef8bae9267 0x5d210dc1bd0435 0x74c7614175831a 0x291e2b689e89457) (w 0x188204bccf9012d 0x18c44f2462f8c5e 0x27960d08b628c63 0x15945bc80571851)) (q (w 0x6541b84a518442 0xac5e74a5786da 0x10e2e9804294eb 0xb420e3c1c70329) (w 0xc5b242d183a6 0xb3e2d982ce94f7 0x35c2515c2891455 0x17245234a81851a)))) (q (q (q (w 0x2a3e2708aa8948f 0x1e82549c0911b8d 0xfc41145fd8bfa 0x9e442388a89047) (w 0x6ac32d86e0908f 0x22a675386208cb7 0x2afc32d4a979c7a 0x2a5c03d865b82fe)) (q (w 0x2a5e41181b30176 0x2c044f989ef1141 0x356c15f82ff05fa 0x17042038cab0362) (w 0x15d402286231372 0xec41180bb152e 0x1ba454e87f08b83 0x6ac2e088cd0fea))) (q (q (w 0x2ec54b8571080e 0x3fc3f745c19046 0x15c42ba80450b82 0x170605d8a970ada) (w 0x1aaa54bc07b02f9 0x1ab2552c6ef1582 0x2a9431386f11582 0x6cc0d5817f0176)) (q (w 0x1aaa2e0c5c11046 0x353a553c6ad0c4e 0x2aa625087091b26 0x2ec2038bd9115d) (w 0x273c4114abd8b82 0x20c0224abd957a 0x1dd255ec0bb157a 0x25ba560c7730c4e))))) (q (q (q (q (w 0x9e433e496f8b82 0xda4561c37f14fa 0x25bc4578575157a 0x17041bd80bb0b82) (w 0x1fde3fb8aa8958f 0x1fda554c5c106f5 0x2aa41aa8c1b1a16 0x25bc2e08863158e)) (q (w 0x307428d87208fef 0xda433e8a7c8a37 0x28341bf82790a36 0x2af4411803b0fee) (w 0x25bc457857510c6 0x2a0a01dc0bb0b82 0x218c55e803b1586 0x17044b788af0aea))) (q (q (w 0x2a0c310403b8176 0x2ec4578575181a 0x208c01d8c590c02 0x146e4b785c110c6) (w 0x188c6588cb30019 0x316428d8bee8cfb 0x170443188230076 0x170401d8ab312de)) (q (w 0x146e43986208077 0xd54038c0710075 0x1d9a2e0cb3106f2 0x103a3fbc7d90bea) (w 0x2662207c4071ad2 0xc0c19480f3034e 0xca40bf87670076 0x30020d3c03b01a6)))) (q (q (q (w 0x9543338daf04f2 0xfc57f8d2d0176 0x2edc5dc80d303c2 0x33d2194c03b0ba6) (w 0x34c2e98bb7052a 0xca402248238076 0x272c04b43299046 0x1fea04bc03b06f2)) (q (w 0x1dd40418097121e 0x2ec12a8329007e 0x1d9c041890e90e7 0x6e314801a921f) (w 0x6c05d890f0fa5 0x25c19481e110e6 0x2ea439c255007e 0xca43b3817f1c16))) (q (q (w 0x21cc13c8dac921f 0x21ce05d857503c2 0x1fd40418dc30f95 0x101c04b82a5193a) (w 0x6c05d8255007e 0xde40418846812f 0x1fec3ba80bb1b32 0xa8472e48478036)) (q (w 0x25be01d85d30536 0x25bc1bc83431781 0x25c3fd884712df 0xaa4194801b0eea) (w 0x25ba00dc87305fa 0xca43b382fd0552 0xde204bc01b10e6 0x1d9c04b8d991a6a))))))) (q (q (q (q (q (q (w 0x69c34f807d0652 0x25e05d801b10e6 0x272c359890f128d 0xfc00d80970fa6) (w 0xec2e9887305fa 0x14ac1d487bc8037 0x101c4b487370a5e 0x7843e888e50176)) (q (w 0x228401f89cb1b32 0xca400d80450076 0xf842288ba2812f 0x88452885850ab2) (w 0x350c03885330aca 0x144c35980bb080e 0x11414a803f1396 0xfe04b803b0036))) (q (q (w 0x1f54472888b0a51 0x78429785e5059e 0x228445b873705ca 0x1f4405d840712d2) (w 0x6c022803f0a2a 0x375434f40978076 0x93c37185850152 0x25c0388d071286)) (q (w 0x2ec3b3803f181e 0xa541bf817f1142 0xec194801b008a 0x1a746f886e0807f) (w 0x69e474830a812f 0x69c6e180970ec9 0x1cc2c284310152 0x2ec6838943049e)))) (q (q (q (w 0x11414a837f1142 0x25e01f83290036 0xa541bf817f02f5 0x3cc039801b008a) (w 0x22841b48e0d05fe 0x25c194801b008a 0xd7c5408070834f 0x101c66081a71b9e)) (q (w 0x6c02288a10176 0xb945cf41a7812e 0x19c2c8862906be 0x9d413988e303e2) (w 0x174c5db8097034e 0xa541bf817f1142 0xfc01d801b008a 0xfe2d885e48037))) (q (q (w 0x93c2c284ff0c66 0x2edc70682d300e2 0x208c450801b0ba6 0x329c01d829506fe) (w 0x2a0404a800f0016 0x218405d8407139e 0x19e01d8cc10036 0x1c204bc1b31375)) (q (w 0x218c1bf82470da2 0x2f6a0d3c03b06f6 0x5fc05d82cf81e6 0x9740d38295008a) (w 0xa54022857517b2 0x25c05d840704f2 0x19c5bc425d8036 0xc2e12e83790482))))) (q (q (q (q (w 0x1142038bd90cf5 0x218405d83690616 0x69c0d5817f012e 0x9741bc82dd0036) (w 0x1a0c01d40bb8076 0x13fc2c340bb8176 0x97400d81a70bd2 0x2e0c11a42dd8076)) (q (w 0x1c540ce84ff0016 0x19c17282730bca 0x14d433385c100e2 0xde400d81a705ba) (w 0xbfc17e802904ba 0x285200dc03b0176 0x2ec00d81d30616 0x5ac57787608037))) (q (q (w 0x12bc27d843901de 0x76c0ec84ff094a 0x1e4c52587a08077 0x2f94319879d0ec2) (w 0x17944708c330b62 0x65422686710076 0x934120834303b6 0x93c12385850552)) (q (w 0x2f043d0403b86ca 0x2854154876100cf 0x2f243494071808a 0x6ec0b5812f064a) (w 0x450a82a9032a 0x29bc022801b0c26 0x3bc0388457074a 0x18945f280011172)))) (q (q (q (w 0x76c4708c330b62 0x161412682410686 0xec1b2824f048e 0x7645fa80450596) (w 0x1c600d81d3142a 0x2ee311840902b1 0x399c50984ed0fa1 0x39446618526833b)) (q (w 0x676733819d0c36 0x5ac0d3c05b195d 0x11ec6f1819d02fe 0x30a420b88211746) (w 0x65405d850b0a2a 0x124c022801b0862 0x52c02980628177 0x2c2422d847b02d6))) (q (q (w 0x200c1268247074a 0x91c6bf845103b6 0x6c0bf8849049e 0x676276876680c7) (w 0x6744e984ed056d 0x2ec4e5806305b2 0x9040ed81951006 0x1614218852f049a)) (q (w 0xec1b2824f048e 0x7645fa80450596 0x124c00d81d3142a 0xee29980710bca) (w 0xe2c3b0855900cd 0xd0c022803b071e 0x74c50a82a90482 0x194c3df403b849e)))))) (q (q (q (q (q (w 0x124c3188c3080c7 0x194c0ca88f709ce 0x3594031801b0c26 0x4022801b032a) (w 0x74c1ae8b330686 0x111c3da891280cf 0x1894264865300ce 0x2ccc19781f50a26)) (q (w 0x1614218803b01a6 0x91c0ed81d90036 0x16040e98a15049e 0x1f4201dc24f048e) (w 0x6c2e68783102e 0x208461482d908d2 0x9040ed801b032a 0x189427a84930862))) (q (q (w 0x19e12782470b0a 0x30b42d1808518e1 0x13d420e806708de 0x177c2c286251732) (w 0x19e12782470b02 0x1c632c8dc30e09 0x1f4c3d7840f0d3d 0x1ed40ca884909da)) (q (w 0x113421c40bb8036 0x1c400787290176 0x7c40ed801b05b2 0x9045bc807304e2) (w 0x93c12385850862 0x173453540bb8926 0x19643378eeb10be 0x267416580bb011e)))) (q (q (q (w 0x65403386030a2a 0x9c40f885810036 0x93c01d824116f2 0x3bac4434067848e) (w 0x1eac3cb87610f26 0x24c442489cb0026 0x111c6bf841d011e 0x2ee2c2801b032a)) (q (w 0x67600984570129 0x67424a80710f25 0x17942d8843100e6 0x274c3b6407183e2) (w 0x1654741419d8b9a 0x1ca43198849164e 0x16c405d8071001e 0x76c00d80670bca))) (q (q (w 0x2de4039827103e2 0x93c01d85850482 0x27cc4c34067848e 0x33cc17f8d3b0392) (w 0x19c4d282c90c0a 0x91c120827103e2 0x23945dd40678076 0x19643378eeb0cc2)) (q (w 0x23bc763817a80e3 0x7c40f0801b00e2 0x2ee079807304e2 0x6c05d88d91299) (w 0x1604297824116f2 0x91c0ed81d300aa 0x144c127803b092e 0x214c03840bb80ce))))) (q (q (q (q (w 0xbfc163832f0c4a 0x7c40f084970176 0x1604297824104e2 0x144c12782470076) (w 0x19c452407180ce 0x2ee0338e6b0036 0x1ce41b281bb1739 0x257a12ec5e50252)) (q (w 0x2e7422f8ca91896 0x9744018b090376 0x10f46bf884905b2 0x231465287b5088e) (w 0x740ed801b0176 0xec2c2824116f2 0x4c0e9824f048e 0xb4c06780d70016))) (q (q (w 0xbfc033807103b2 0x2ee3508c28803b 0x111c6bf884902f5 0x2ec039801b0f6a) (w 0x6c08040cf8b0a 0x3b7408380168203 0x13b2080c01b0202 0x18c08087291092)) (q (w 0x10c40f8801b032a 0x740798271019e 0x2de403385850176 0x91c120824f0076) (w 0x111c4a641018926 0x2ec00d81010377 0x91c127858500ce 0x40601d824116f2)))) (q (q (q (w 0x6ec2f28c2d1635 0x2de403380bb0202 0x904127801b0b0a 0x5ea080c03b048e) (w 0x21443e8107002e 0x1cc0dd80630202 0x3cc13880cf03e2 0x2de42c280bb003a)) (q (w 0x91c01d80670482 0x5e00d8195049e 0x1c400b841d1d49 0x2de42c280670176) (w 0x91c120803b049e 0x1a3c14c86c0802f 0x305449b85ea803b 0x1614657855a8077))) (q (q (w 0x15941108a510516 0x5fc0b68ec680c7 0x287c49a8bf280cf 0x1340b940718c46) (w 0x1dca05dc14b028e 0x21ea067c6b7063a 0x4fc3b141018346 0x19f411083e4828f)) (q (w 0x9760ff83028377 0xa66002800b0129 0x1e2215bc00117a9 0x3b5c31042d39e36) (w 0x30a41fb83e085bb 0x16f2026c251009a 0x173c3b6425188f2 0x21ec15b430b8e82)))))))) (q (q (q (q (q (q (w 0x369a15bc17f1b6a 0x1d8c3bc86bd068e 0x1f62194c1950e92 0x152447d432f988a) (w 0x1d721b2c5850b0e 0xf863bc86951aaa 0x17aa1fbc1eb1609 0x103e0bd804500e6)) (q (w 0x230c36b83530ee9 0x2ee05d816c882f 0x1fca228c2910e95 0x9da22bc7b90ae2) (w 0x2f7c17d447b9796 0x1cc49944c997aa 0x155420c855c89cf 0x13fe2238b4a89db))) (q (q (w 0x1252293cd3f0c41 0xca294c989105a 0x1daa16cc2d90036 0x311c424452b8c02) (w 0xa44747455582fe 0x11c11c821a8ab3 0x38ca023c3250646 0x115421943238522)) (q (w 0x10ec4ab43258c8a 0x138461e8e031c42 0x10ee329898e8867 0x11560448031165d) (w 0x27741e684d507d9 0x380a1e6c03508b2 0x5fc5178ec7095e 0x1f0c54386c487db)))) (q (q (q (w 0x15c435e45818dd2 0x4e609c84c28b2b 0x130e19f86510675 0x170609b813f0dad) (w 0x103a318c10502f9 0x6143bb440f91a6 0x10c428446518dba 0x199e00d88568ca7)) (q (w 0x19ee3a1818f0d21 0x357433e856d1aa1 0x144b88af48d07 0x1e9c2fe82608d43) (w 0x1b52359c1950f26 0x1c2368cabf151a 0x1c619d8b9b0b32 0x34022ccc8d10ef1))) (q (q (w 0x17e2126c24d0486 0x275416c470581e6 0xeac0f4852c8e53 0x21220f4c6190c2e) (w 0x13f21d5c17f0a0a 0x24c45af44fd873e 0x14343b6452d874a 0x27543a647398ede)) (q (w 0x1d961f280008e97 0x1e0a3dfc4990919 0x1dec40bc1951426 0x208e04880449043) (w 0x205a423c84b1531 0x3b2c41048179dce 0x2e22410c4071dce 0x8241e7486186aa))))) (q (q (q (q (w 0x1a544568c3a879f 0x22b2439c7810eee 0x63c34386990d46 0x286a439c8730316) (w 0x126464a487d88be 0x22962e687829117 0x230e00d877b0036 0x184c02281f11701)) (q (w 0x2346045801b09c2 0x2344045844b0859 0x112469c01b0e02 0x238e3c185731702) (w 0xb400d808b1052 0x6c38088c311a6 0x234e00d87109053 0x269416ec19505b9))) (q (q (w 0x112c216802d11c6 0x1c0404588c311a2 0x1e0a414c8290036 0x4fc26248d19b76) (w 0x184a472c45f11c7 0x31fa474c01b09c2 0x6c2b48785032a 0x15a439e80448ad3)) (q (w 0x11422b4c01b0e02 0x117c3c385a7057e 0x3b5c09f84c508ba 0x1e041e985510aa6) (w 0x46404882750eba 0x15a400d870103e2 0x243e266878a8ad3 0x1e242498b250f0d)))) (q (q (q (w 0x286c6a384e908be 0x242c3be8849121e 0x6c3c08195192e 0x24413a875d0522) (w 0x6c38081f10232 0x65446845698ad2 0x6c76b801b008a 0x2d0446845698ad2)) (q (w 0x65402288e9134a 0x1dec46188290ad2 0x2444a448d18036 0x15a438088d11217) (w 0x6c3bd88c31052 0x6c0ca85268ad3 0x230c2b4801b1d96 0x1f0c54586c48a4f))) (q (q (w 0x109e21383028ad3 0x232a414c9a51cd5 0x6c42448c38036 0x18ec39285029197) (w 0x15bc31046458c8a 0x26945a0801b032a 0xc122b7c829008a 0x242c5c2802b066a)) (q (w 0xc2b7809103e2 0x290c4618044866b 0x15bc7668e6a8adf 0x1418181f10a2a) (w 0x34a2b7c3350c46 0x3a422b7c56f0052 0x6c0ca8045107a 0x2152414c56f1486)))))) (q (q (q (q (w 0x34a433388c50cbe 0x3cc621883d1486 0x20b400480031a1e 0xcd4270856f1052) (w 0x144c47f8d2c8adf 0x20a647680d31a52 0x1f0c3f88aed0d89 0x6c0ca8b411b76)) (q (w 0x20a4694883d1886 0x15bc48580450002 0x1b2a19ac33509c2 0x15be3e487fd15da) (w 0x1a414c18b0d95 0xc19a8c0911da 0x257a461c09103e2 0x230a468c8f714c2))) (q (q (w 0x2440f882750522 0x2e0409980769187 0xb7c17088b70036 0x2440f8895d05fa) (w 0x314203bc3351186 0x23444af8c5712b6 0x14469852700ee 0x7c419a830301e6)) (q (w 0x1de0f88dd90006 0x1d9a099c3f31409 0xfe4099432f865e 0x179424083a48267) (w 0x2c2409483c7878e 0x2415e89fb11da 0x9403b80010212 0x3764010802d03de)))) (q (q (q (w 0xcd43388666857b 0x11f46fa81b487f3 0x6941f984de9187 0x52421385070a02) (w 0x166c470899108d6 0x12bc4768a371866 0x2400281091bea 0x2384451442789c2)) (q (w 0x1384508446b800a 0xc0226fc0090292 0x11ac26f8023004a 0x199a180c5b10a46) (w 0x167c29f83ab033a 0x12ac51a85151aca 0xb6433884e10036 0x52400284630602))) (q (w 0x244022808b0012 0x14cc58f43ab89be 0x17842838501036a 0x52426f808b0756) (w 0x109c270801b0012 0x23b418088bf0602 0x1f9407d8866836b 0x180c6c30caa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,136901882732717),(13,1581239),(14,123155772538913),(25,1491030),(28,7822338328240803946633),(29,75566534713555744942579881),(31,136905506881749),(33,999899731583770721),(34,1425454),(35,20272877118744098060168285864786772008),(36,704545),(38,8670897551285893161101),(39,136904298209394),(42,68915745429563624255717533),(44,8965964399369407094918),(49,1126029113284747437),(51,66498004475290311619412001),(55,927811900170747951),(56,340323079457516809423017677124865271169194),(59,9187487468835623526535),(73,999912929817378960),(75,15101075601),(76,12215058583),(79,9224245841297908555949),(81,8191349778607792300230),(82,1099011913835569335),(83,1126029113419186349),(86,68917073685218819629588625),(88,113811198910599),(93,66497856892333821558685842),(99,4612235493320014774298),(100,783696708269211665),(103,9150422813657874776121),(105,136901748514982),(109,14161469587),(110,100617059385513),(114,8117409665079062012051),(120,65289816489413132611166344),(127,136355213861037),(128,869290946961055897),(129,74961591994719139070476385),(134,8929287110395200004272),(135,1094477526070321287),(140,932341341542989959),(141,133048558166049),(142,9224214310602019102867),(143,1049461873043996824),(152,5050924179499351243925618344910886),(153,999920627204333703),(156,549489737040617501),(157,13825433678),(161,67707963330605608711839777),(163,113262180548635),(164,8412728724089973891266),(168,819723307741085722),(171,133055806062625),(172,8265145767050023076014),(173,68917073752780512634863758),(174,136903090577553),(179,121508719665298),(180,1094498969231777973),(183,100064149061742),(186,4722897968105324732441),(202,1572993),(203,4722659249284238778385),(204,4612122903329330561053),(205,9187433426190589239469),(206,102262568050720),(207,4612122903329330561041),(211,114912791191707),(214,9224394457336832737455),(218,75264598402054217063129223),(221,581899223679450557247454044328),(225,873790146729820294),(226,873792345753075846),(227,9150436343705391923329),(228,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(244,4759723895660592160775),(246,68916963067817418620002446),(249,100067236446375),(250,95668787273862),(251,100066833784966),(252,1058442131310518414),(253,6845898845),(258,136904298471553),(261,878260757048459343),(263,11611144321),(265,1491063),(267,2170465435547780508135207559380998),(269,262473513392659557448776220682),(273,5313238821058783076368),(279,837765199746654346),(280,1053944579064430763),(281,9150454358103632904321),(282,1053944578930204810),(283,1053944579064422538),(286,74962329553702372451475504),(292,123708011552925),(294,1094477526070567053),(296,136355885293748),(297,576496490391207965),(299,36874451373274354178801679),(302,100617193595030),(304,576527830633791575),(307,1008925627771125912),(311,788223404620783751),(319,616563056637872157412197679264),(320,9224466536920633409704),(332,113259563843727),(335,66498631664601462463430801),(343,123708011577489),(346,9224218816400803995787),(347,8265145753853265944609),(348,11289920815357093109778),(350,9187487468835623346311),(354,616565474858473297439620718786),(359,83018429882400),(360,136902218358953),(361,1117015865776078881),(364,1523798),(365,7637731257222756966542),(366,864793390956265536),(374,43433863626774),(375,38690016845524641283047447),(376,8965959893570219761815),(381,123155772473377),(384,1121529363491389527),(387,614088989948030818806362538136),(389,102266796171322),(401,106664910250153),(402,616563056637872149712663191697),(404,62266764097647303415799886),(405,563015380201898013),(406,842269349196734606),(407,8264979067333490638880),(408,73449143448125039587704966),(409,73449401725068867697614982),(410,113812004331655),(421,75263860491747876582695066),(422,463901001410535466),(423,7919394838),(424,819708464401399840),(434,8670992146120326906031),(435,621516630036106096921072386182),(446,941308952808382478),(448,792725903058739334),(451,4464643538427195088921),(456,14794739153262386675778),(457,1099011914909606109),(467,1116992773347090489),(470,119309226336310),(472,544755278406032920444407013520),(473,62871780481844321750990982),(474,13826056326),(475,891353100413989290788501389350),(476,9224435015573008933037),(478,999912930286878854),(479,128653330300955),(481,896300448553795718),(482,133048557821975),(483,75264044959200709849923733),(486,4624946521289655544203447127711889),(487,128102769434758),(491,128657893744736),(494,1116998272919207993),(496,7600923351761035984928),(497,128656552321162),(498,819751900950118568),(499,12953550881),(500,102265050628110),(501,1013430876330262673),(502,75263934238194521875161121),(507,1094477526070583465),(508,932345737240297582),(512,316950433490425819909700681754),(513,544971293066715168),(514,38991658108215576318369817),(516,1126033512673779925),(517,8412728726838417309849),(519,581888341981587066630772563990),(520,783696712094892111),(523,102265050898493),(524,130304208887976),(525,9150589477089650802855),(531,75263934238191225152938119),(537,564568667629312569306548215953),(538,1007718),(539,7600923314373882544150),(540,9187505493132019597506),(541,8929278044365092970606),(543,6678442016945168629896),(545,1058467972115718283),(546,1026921332435419304),(551,8412728724089973784721),(552,1026919683100909743),(554,435807790716356108556700885127),(555,136353267253359),(561,14228807826),(562,16242073746),(563,581890458266250522592830488608),(564,1053955574985654390),(573,62569069307998211073687698),(580,9224466535821591634098),(581,111608819310621),(583,35667407252180525440483343),(586,873798942822842502),(587,1062978719843836079),(591,136905036734609),(592,1089970077414260850),(600,8301958157414907936913),(604,67404514305009850864844948),(609,9224218816400468443279),(612,1008912431550955553),(617,78619041071133),(620,15369765085),(621,824254950418817166),(622,8191286722711960797323),(627,644071375254183978),(630,9224430507025579278504),(638,75264303267668084339089602),(639,1013431975841980555),(647,4353949571983289737238),(648,100065758937102),(649,1982691),(650,1917155),(651,7600896275733016739865),(652,32947139636544433371283490),(653,1116963084654559342),(658,8929043849485605928986),(659,932345737978658880),(660,7158160958848662446218),(661,15369453691),(662,75264044941185211828814000),(664,9224430507025914781835),(667,4564091871487261640088991546081414),(669,136355079848104),(672,1116998271174115361),(673,70376663900239),(674,534853270023877722919169892497),(675,124806046244943),(682,1008902535140999201),(683,133056007512178),(684,136903157735593),(688,68917073685218818287411345),(691,1103505617992687810),(692,83569729347610),(695,1117025758696374360),(704,10470228070),(705,896300448218161286),(709,14905523218638552064018),(712,1026919682631098536),(713,8633778846317895147552),(714,927825093571960856),(715,14564352155),(716,927847086555775009),(718,127555094290574),(720,1094498969231794357),(726,544999333096251417),(727,136905037045961),(732,136355885498548),(733,134706416484532),(734,136355885252788),(736,12483526683),(741,12214788211),(746,100617059377291),(747,1116994972370542650),(749,4464643554371925901368),(757,1058448728514699406),(763,15704481907),(764,6752183937996037775386),(765,16241868923),(766,15705071739),(775,4612235521360111829052),(777,8265145753304180457519),(790,73449401725068868234485894),(791,549505682912428097),(792,47832447008782),(793,1026944424327389378),(794,14351864145614343323654),(795,14942159955973048975366),(796,14315123789751604543522),(797,616563056637867653262143127709),(800,3318037),(801,14499591230488700059682),(802,616563056637872156861770498205),(803,68916999808162835058630795),(804,824242854582894678),(805,68173680607257),(806,1126029114627186893),(807,3186995),(808,107215269888033),(809,1013430876934242385),(810,16711983320),(812,80273610948710),(813,1013416029835616270),(814,128658431516880),(815,63227824889878),(816,1089951383434608754),(817,563016480385064992),(818,702641815480746012),(819,100613502189678),(820,9150639024932493320390),(821,1126034609567867050),(822,1116972981198831736),(823,1053922586415644778),(824,1523835),(826,123709555335328),(827,9039909001651069100186),(828,9187437903399454187670),(829,864791193677381665),(830,8670974130622171545768),(831,83569729347617),(832,8191291231262410662027),(833,8228175697365288943727),(834,53331615760401),(837,1026919682631073959),(838,68725987016736),(839,85772108308513),(843,463901001410535438),(848,75566792792319196128313479),(852,122609439457433),(856,684627416971264024),(857,1117021363536134254),(871,47832514355250),(872,819740899927130126),(873,79172286930960),(877,8966122025356365095050),(882,9187505488183881728194),(889,950360136890900614),(890,614091407615175588478832771220),(892,819735405792378934),(894,837749804301860922),(896,864771402066083904),(897,8634076139976448901318),(898,6752057803121543561239),(899,71637525718743957326094478),(900,98967590600790),(901,1008886590141939808),(902,111608148492375),(904,123158188458017),(905,37783433413509930180681787),(906,1121530462735163553),(907,601709891712718831633801912454),(908,1126034063570518228),(909,7969817691493806317718),(910,74962034468861335468687463),(912,98967590600828),(914,75264044999737504878420162),(915,864776896872423488),(916,102258272632858),(917,123155503693857),(918,9224389963631869943886),(919,121510599082160),(920,125909115338785),(921,517964540521439261),(922,133602945179798),(923,136904768463029),(924,1053944575104409658),(926,70729798237272470224715911),(933,8264961052936457420826),(946,67708073966028008858124441),(972,544988885588344857),(978,8707921671312779993227),(985,563015380202111008),(986,15705161839),(991,4464643543925894299670),(992,13087285345),(1009,58337017233056073467568161),(1019,123157785567328),(1025,1026942225639678146),(1026,8634076139426289926282),(1027,495422350444281873),(1028,3800470679781707800623),(1029,102263172284526),(1030,3959685142),(1031,9150422796067836272662),(1032,136904030486741),(1033,73753441132048326315131060),(1034,123157785346075),(1035,927847084542582848),(1036,12483084315),(1037,70376663924795),(1038,1103507265045233832),(1039,137454793089219),(1040,128655745998912),(1041,113809051148334),(1042,8412670175645416308881),(1043,1058448728514674830),(1044,1116976278525190177),(1045,100617059221639),(1046,100617059246215),(1047,7158178974346951868550),(1048,47832715681824),(1049,436896996973305911),(1050,4612217478921505333280),(1051,12282380311),(1052,8191286724913870004363),(1053,991351),(1054,2031735),(1055,3959685134),(1056,53330676506638),(1057,136351656632407),(1058,16644489335),(1059,601709890642776143012215996550),(1060,123158188392481),(1061,8965991420966902775942),(1062,282280554095039643588122443794),(1063,1117021364408639688),(1064,109962371203209),(1065,9187482954240879911051),(1066,15704383574),(1067,105561304514670),(1068,129757943177423),(1069,12953444512),(1070,8191291231262276444305),(1071,80273610948694),(1072,9224466517679649759402),(1073,12953395360),(1074,1013431975439237273),(1075,119304729845782),(1076,1597563),(1077,8265006136216093720636),(1078,80273610948732),(1079,869296994744795292),(1080,9224466480290213625915),(1081,8302034737850228015137),(1082,1117005969500332110),(1083,9150639005139001606187),(1084,1117015865373171770),(1085,869290946961080477),(1086,63228093325371),(1087,12214829175),(1088,1117015865104736310),(1089,1121529912374952103),(1090,128657893843040),(1091,38690238409135852142157856),(1092,75566793013024716001493164),(1093,941318849084186656),(1094,4722929496602459209788),(1095,534850549461091679044518412422),(1096,136351925067834),(1097,1013429225385042039),(1098,137455262802098),(1099,1004406083547447435),(1100,16241918062),(1101,1058448728581857446),(1102,1062978718233223343),(1103,105563586428961),(1104,12953551023),(1105,16779059407),(1106,105561102934080),(1107,12953550894),(1108,9150233649283211313168),(1109,16644833409),(1110,8412728729586524987545),(1111,12953321518),(1112,8228180197664971964550),(1113,13423403142),(1114,66497229585940075653529739),(1115,103916131229862),(1116,15704998011),(1117,8154433764212744593544),(1118,16644874359),(1120,133047752777811),(1121,616562149795892952655014887568),(1122,133056611369071),(1123,927847088032440384),(1124,1117005965943611470),(1125,123157584412705),(1126,13825335382),(1127,864786794154999911),(1129,123157584478241),(1130,864758206584119343),(1131,842269899086766219),(1132,932347939015483531),(1133,1121508470421790873),(1134,129208187363533),(1135,136355280978088),(1137,67075712827451),(1138,549502382296875067),(1139,85768752554011),(1140,1004416528638541871),(1141,9224218816401341063338),(1142,2040037),(1143,102816619372691),(1144,14564270256),(1145,563016481592795165),(1146,1053965469784858720),(1147,15033663581),(1148,1126029113016426669),(1149,1049438780548047018),(1150,4612231017210057261081),(1151,129207784399021),(1152,1058445979802788013),(1153,9039913525041905909856),(1154,4722911482202070384665),(1155,517946946456313882),(1156,122059751022787),(1158,130307833036972),(1160,43432856993809),(1162,15704490095),(1163,79172286930959),(1164,8191291231259122057351),(1165,4501523500931586908202),(1166,53199193063047703353057306),(1167,8633913992245169733770),(1168,1126029113352102058),(1169,1121499123834839212),(1170,797207507151323168),(1171,1117021362260902056),(1172,932341891634348167),(1173,8264983604474263158880),(1174,106115355713692),(1175,8966135555946456694937),(1176,1026937277300465858),(1178,1126029114626760843),(1179,1126029114626662539),(1180,7121294495597609738408),(1181,1089999766509584506),(1182,1058448728581857422),(1183,1058449279075868826),(1184,531455546046693401),(1185,103915594293390),(1186,96218677321870),(1189,11678310537),(1191,1004415979554709657),(1192,12282150963),(1193,70376462598231),(1194,7084252354570109820987),(1196,136355281240264),(1197,32437740740630),(1198,12483518599),(1200,522480784532529207),(1201,136903694622889),(1202,123708951314630),(1203,1058470170803527855),(1204,123159127646304),(1205,1094477526070542490),(1206,102265050628118),(1208,10470252679),(1209,68917073752787108832215193),(1210,4353895502396998934550),(1211,1008908577555087382),(1212,1121529913046130869),(1213,133603213631638),(1214,96768768565387),(1215,136904298799280),(1216,1058448728380383377),(1217,10402136086),(1218,47830903504921),(1220,100617461899411),(1221,562985691509047322),(1222,436896998114123801),(1224,1103514962096447634),(1225,113262180819002),(1226,9187568541327712329888),(1227,1008908577555087385),(1229,129757942915241),(1231,74961665777177539824697440),(1232,6752269527285920596103),(1233,6174621755),(1234,16309272763),(1235,13825441903),(1236,70427603630808318149271692),(1237,111608819621914),(1238,999913480378728648),(1239,999913480378343563),(1240,3959603214),(1241,576527830432210991),(1242,576527830633791591),(1243,1099011914909311159),(1244,137455598461123),(1245,12953321617),(1246,67404698835511979269128346),(1247,6509797398),(1248,43432856961041),(1249,136904768757913),(1250,124809670983889),(1251,14832721979),(1252,8389279773),(1253,16309379294),(1254,111611974123661),(1255,123708011569297),(1256,999913480378712203),(1257,65426780807200),(1258,47832447057946),(1259,14564352146),(1260,8966176068551893532811),(1261,9150512872460108283982),(1263,106114214789265),(1264,1067475719784079514),(1265,97318457368710),(1266,4624946521289839957597139598680200),(1267,9039909001650465210507),(1268,70377133752430),(1269,106114617442449),(1270,579424854020289055635369484460),(1271,1094497319091937461),(1272,122059683815566),(1274,100616656593031),(1275,106115422724249),(1276,576529479699906619),(1278,6604479378817808539670),(1279,8412526041763293757582),(1280,4722929468561154244640),(1281,563017027993165874),(1282,999913480378728583),(1283,123709823844559),(1284,8191286724910715617415),(1285,111608819581010),(1286,123708011675801),(1287,8191291231262545084610),(1291,100062068449334),(1292,1121523863584637100),(1293,6174687291),(1294,4353895520541424107599),(1296,130306155225248),(1297,9596829722),(1298,47832715493401),(1299,1053955571093291126),(1300,819740900934213664),(1301,52896887902249042893193350),(1302,563017030140837962),(1304,3691225113),(1305,1058467972183089357),(1308,9224493566766748197045),(1309,16644980855),(1310,4462635249165255837419295248351370),(1311,16712106073),(1312,68010268685087099487387808),(1313,1917051),(1314,576529478290374688),(1315,4722929496052166484047),(1316,544971293066526745),(1318,136905573965977),(1319,43432387198993),(1321,73752592536779443454320793),(1322,810742502202146832),(1323,35738154827808),(1324,12282380423),(1325,9003074082841143410888),(1326,576527829425643599),(1327,576529479699849295),(1329,6862837345655286136854),(1330,576527829895405623),(1331,68917073730263064254103705),(1332,47832447057949),(1333,70376663924843),(1334,1126033512673460370),(1335,14832738480),(1336,1126033512673747122),(1337,9596829718),(1338,14564253847),(1339,806203161198420015),(1340,136355683237998),(1341,122059683487883),(1343,8117414157133615824923),(1345,1116991675178483841),(1346,619043468453849145890480554010),(1348,62266653421680964301078556),(1350,47832447057934),(1351,8634089650225105354928),(1352,102266795638811),(1353,932341891634372743),(1354,1013431976714690720),(1355,43432454307857),(1356,1058448728716075162),(1357,1121515066753458342),(1358,68727194968093),(1359,563016480384614425),(1360,62870636450404142815084604),(1361,50583038287901),(1362,9150287701274698309664),(1363,136349106577424),(1365,70376663965806),(1366,52896777140706607834300448),(1367,10133700634),(1368,66526292623385),(1370,563016481592844317),(1371,7158129430352400441490),(1372,70376865292398),(1373,11677851727),(1375,2147721230),(1376,136351925149754),(1378,9150512907648506642489),(1381,7969952794534623781000),(1382,56523075042764573104979992),(1383,4612230989720387518496),(1384,106115422855328),(1385,7600878261334507257885),(1386,37222846517228019213326997614924824720),(1387,136354341544055),(1388,8929061863882639147040),(1390,85217990074400),(1391,129208186962093),(1392,1053965468308422745),(1393,68010268703101497996869792),(1395,544757697290793403921059741836),(1396,53332220059677),(1397,106115489857681),(1398,63227824889881),(1400,1818747),(1401,136355885252797),(1403,128658431254704),(1404,128649974784093),(1405,1876176),(1406,6899906537418346700947),(1407,15772401851),(1408,10201784459),(1410,133603213631654),(1411,9187433426190589100205),(1412,9187505488733100589209),(1413,75566534700045495950508205),(1414,16711876809),(1416,549472143847800861),(1417,75566792796825545340256426),(1418,842273746773524627),(1419,136903694917813),(1422,7969754636150751019153),(1423,8412728729037172129949),(1425,564568668182813988854263464093),(1426,136905506881717),(1428,1126002723327918234),(1429,1121529911972421813),(1430,1094478076094898330),(1431,53199119357155448965939336),(1433,1094477526070575272),(1434,16711950537),(1435,819740902410608672),(1436,999918428248203466),(1437,75566534713553545852207242),(1438,819754099772031030),(1439,8191286724913869758603),(1440,1982587),(1441,70376462573671),(1443,16711491673),(1444,1126034609567867034),(1445,999913480378474635),(1446,8265010636517455102096),(1447,563016481593065532),(1448,1094477526070108243),(1449,136355213869229),(1450,128658431410379),(1451,8670969628123868012742),(1452,900812295659192457),(1453,114362162716832),(1454,1094477525197996179),(1456,100063007858742),(1459,128655075172406),(1461,96218610016391),(1462,1013432523919581238),(1463,71031845175179849388621963),(1464,96218677125262),(1466,8670911078028834889870),(1467,837769589873180694),(1468,96218878656654),(1469,819751350858530950),(1470,8633913992795529773222),(1472,96218408689806),(1473,1058467972182835371),(1474,8634076139426088599690),(1475,8264979114614571327520),(1480,128105319817350),(1481,53332152868893),(1482,7121294492848293650486),(1483,1121529913046163637),(1484,137455330025667),(1485,1126003273486385299),(1486,544755278406032920444406988938),(1488,75566792792319196463841419),(1490,864795044317855900),(1491,873796744135131270),(1493,68727597850734),(1494,752166012648308758),(1499,1876088),(1500,12953542829),(1502,63174011891699337045311656),(1503,6530723931569323991072),(1505,133054732361806),(1506,1053964372488560782),(1507,4624946529753796700167508703051933),(1508,576496490458243089),(1510,15637995654),(1512,136905037054153),(1514,123155504037921),(1515,1121530463943221474),(1517,43433863675926),(1518,136905507012789),(1519,106115020071065),(1520,4353823444802960932889),(1523,7084369427269700509728),(1524,68010268680585699823026331),(1525,102262030942255),(1526,8412584591307564245127),(1527,837768498281513018),(1528,8412526042313250930856),(1531,75565021909394468820607146),(1532,75565021909394468820607149),(1534,864790096045736000),(1536,128658431148204),(1537,1004405533187612826),(1538,68916963027279524012802242),(1539,14832787602),(1540,6862977020473640075402),(1541,9224214306203972616334),(1543,136904902574249),(1545,1008908581582118970),(1546,8670987641421523443850),(1547,4612235520810355974170),(1548,123158188490785),(1549,9150454359204419666040),(1550,106115422920864),(1552,14832705692),(1553,8560131520100318937254),(1554,96768768532615),(1556,129758144315562),(1557,1126029114626924717),(1559,824256600223375531),(1560,83571206004825),(1563,123153624801369),(1564,864793391291850816),(1566,1013423729169260689),(1567,10469957660),(1569,136354475475033),(1570,562985691509030944),(1571,106114617516192),(1572,1049453623887872142),(1574,927825092632322126),(1575,134702456807590),(1576,837753100084912186),(1577,11812470913),(1578,96768768655499),(1579,702645111263797276),(1581,123709084262415),(1583,128104850071694),(1584,70428120279262218010345606),(1585,1121524961888272553),(1586,8322474071),(1588,32437539315726),(1589,869294795721678902),(1590,11677851755),(1591,53330273755153),(1593,7121262966551994310710),(1594,1116992771736944750),(1595,900812294585450633),(1596,7969808679346547925128),(1597,927841582420713487),(1598,517946396499173401),(1599,576527830432440367),(1600,932341341543014539),(1602,9150634491642830332052),(1603,123159866613912),(1604,106114214731921),(1605,71032804491454371071328398),(1606,68723436568605),(1608,4612235521359776063548),(1609,576527280475299919),(1611,1026919682966642856),(1612,9224489063168194543794),(1613,128106460790951),(1616,8634013077484957196454),(1617,130305752514731),(1618,128655343607866),(1620,128653330341916),(1621,15369617519),(1622,96768768458791),(1625,137454725931214),(1629,1876144),(1630,113258019872839),(1631,74962108706231131907154087),(1632,12282093703),(1634,67103057766469778748882970),(1637,75566571647587284057178284),(1639,927827290380312609),(1640,837755299107913761),(1641,1116991675178483832),(1642,1058467972115472523),(1644,1099011914976608434),(1645,66528306159702),(1646,584378731125893080478945517743),(1647,1126002723462135955),(1648,4501501009324950544426),(1649,85772310077578),(1650,1058442681200779430),(1651,106115422871709),(1656,68915893012529460567990440),(1657,1004405533523132563),(1659,1089973376687399081),(1662,8707795544681603104920),(1663,564568668182777957857818312857),(1664,1094478076094898346),(1665,9150679563924799938729),(1667,106114617548957),(1668,619043468453849145888332816410),(1669,124806650757288),(1670,8412557571359201657000),(1673,106115422871725),(1676,1013429227063165089),(1678,8670843516337842946223),(1680,837722862910914592),(1681,6899906541816393212058),(1682,106114214764689),(1684,133603213631623),(1685,8412557571358731862166),(1686,8412557571358731853959),(1687,1015927),(1689,544998782669103126),(1691,9187491977930661314694),(1695,128655746261056),(1696,11879653422),(1700,8302034751046783672473),(1701,123708011577497),(1702,14228807835),(1703,810742502202212376),(1704,1053941280395296874),(1705,100617059377302),(1706,43434668982289),(1707,9224218816400804126867),(1708,4612185953724113739808),(1709,74962366960670154341843112),(1710,927840490828922958),(1711,792729753094529159),(1713,4243233079294842822703),(1714,15704383535),(1715,495422350444249105),(1718,6715407572583236853894),(1719,10200997911),(1721,4243142982560129671193),(1722,8633913996085943459883),(1723,1008905284121591904),(1724,544755279439118145865691332752),(1725,70729023428980979902242951),(1726,869297544165040273),(1727,129756265054353),(1729,12215058455),(1730,1008919579114192929),(1732,684603224963620951),(1733,98967590600806),(1734,4058747597217511890961),(1736,85771571437601),(1738,62870636662092568835793031),(1741,127557241798801),(1742,136355146326136),(1745,8966176069101918019757),(1747,576496490458308633),(1748,25840670916625),(1749,74054934573054055740252334),(1753,15033393248),(1754,106114483200145),(1756,123157517099104),(1759,974903),(1761,463918595744325646),(1762,50582501416986),(1764,25840670949393),(1765,16242073755),(1766,9597050912),(1768,927811900170747990),(1773,837770148085809267),(1774,9224218816401206624403),(1778,128651451351150),(1779,1058442681200550027),(1780,9224430507023834407051),(1781,932341891634380939),(1782,70729798237268071574225031),(1783,932345739992227975),(1785,797205857883873312),(1786,136905574064281),(1787,562985691509096480),(1788,129757473013905),(1790,127558450012336),(1791,563013179702468663),(1792,4612230989720387510304),(1793,1013428677307007121),(1794,12953264273),(1795,564568668182813981154997411985),(1796,68917073752772812697968785),(1801,128650847346794),(1803,9187523509178924023961),(1805,35737282199569),(1806,564568668109027014758045581457),(1807,75264044999740254395580576),(1808,68917073752787108832157841),(1810,576523981403512891),(1811,576525630872313915),(1812,32439284244505),(1814,11677851734),(1816,127557241938065),(1817,873798944836411561),(1818,563013179299782685),(1820,100062403944471),(1821,4612231017210392879163),(1822,9664684048),(1823,1121512868468334737),(1828,74960116115567355575533600),(1831,1094498969097773234),(1833,66801121247810366739685512),(1834,116006597615641),(1837,616563056637872164558351892637),(1841,581900129672843494267743715462),(1842,136347495702621),(1843,13825335343),(1844,133049497862254),(1845,1982583),(1848,133049497895022),(1849,16241393774),(1850,873798944970449034),(1851,4612231018861271253048),(1852,6899902034916351762566),(1855,8264843959895968981024),(1856,1094477526069411866),(1858,6509797390),(1865,1126033510593151158),(1866,1117021362663121002),(1867,16711876777),(1868,12483264539),(1870,9187320818606443684009),(1871,837748698682490902),(1872,119305401016352),(1873,12214788183),(1877,1053944575707963435),(1879,391856601981902880),(1880,79173159346191),(1881,619026846056118565188234576006),(1882,106114483224733),(1884,1053947873035296801),(1885,58337017233059922631131160),(1887,4612235520810355974203),(1888,1053965470992777249),(1891,105563586494497),(1895,837749804301860987),(1896,5792966772361025167496),(1897,56825306493165181198278796),(1900,107215268880409),(1901,105559962165281),(1902,7084207325725359611937),(1903,864793391291703329),(1904,8707800020237240721440),(1905,1053955575388168256),(1907,113262583472192),(1909,1053922586415644783),(1910,67706967116343191293632608),(1911,136352327721024),(1913,616563056637872157411526582429),(1914,1121515067424448672),(1915,43435071856657),(1917,927847086018904097),(1919,105563586265121),(1921,819734300173066256),(1922,58639802126322834567553158),(1924,128656685924470),(1925,123159127793742),(1926,1022419930287661190),(1928,5071082778171899526625495701979168),(1929,837748700830187535),(1931,9150638973249540505710),(1932,125904550895649),(1934,1008906376451637281),(1936,8302034751044299792417),(1937,1117021364273741935),(1938,128656685891695),(1939,8412557571358933221526),(1940,133049564938337),(1942,12953460782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577878 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc079882b119d 0x19c400d813f0ad2 0x39ac00180050a4e 0x11ae33888d48757) (w 0x20ac48f85531411 0x2440f881191146 0x261226fc4e10006 0xeaa29fc6cd1d32)) (q (w 0x1db21d5c427036a 0x39ac00d83ab08d6 0xeae0da84df008a 0xeac0bf86451d8d) (w 0x2416c81b50602 0xcd421384e10036 0xc060118918836b 0xeae3fa85731035))) (q (q (w 0xeaa0cec19d05b1 0x6741fc8beb106a 0x14293801b032a 0x1dc02283350006) (w 0x1de0da82bd11a6 0xa7a0dac9a51681 0x2094075812508ee 0x2cbc03482470172)) (q (w 0x3ac1d784b2857b 0x7bc4d08b1d005e 0x1cc421f82bd000e 0x232c04580311832) (w 0x1dc00d800902fe 0x24c4334408b8212 0xaf619a867083df 0x234a1d7c0030e79)))) (q (q (q (w 0x3544bd408b8116 0x109e164848887f3 0xf7c0e4855119bd 0x290c2f68427057a) (w 0x11ae00586da887f 0x1f243eb81750d95 0x1b32244c61b0c3a 0x127c24444b38be6)) (q (w 0x36a471e84b31492 0x1644022871111d2 0x41c1a189ef0a92 0x25ac54c8c0301e6) (w 0x654235897b165a 0x290c44a84e10036 0x17b44d284270592 0x2dd41d943f987f2))) (q (q (w 0x342c4f784630736 0x14c4bd88b107ee 0x225c3d289d9049e 0x10fc1c783f90392) (w 0x26941648a43084e 0x19c45a082bd0bda 0xf7c5a5855a857b 0xfe631487fa8767)) (q (w 0x10fe001808f1cf1 0x28640018b9118a9 0x303c1f28241046a 0x1e02235c8a1052a) (w 0x61433244899e32 0x1945a5805e893f 0x17e04389af07b6 0x215a032c49f0e01))))) (q (q (q (q (w 0x127e2f986df0aea 0x137e54c8ba5127d 0x84100804303ed 0xc0622583008aa3) (w 0x156e2828a670a05 0x195c2df80f7063d 0x72c321884d0c6e 0x8644c580c505aa)) (q (w 0xa143a286f70e9e 0xd1c2ff83270506 0xd1c1b7834706e2 0x3160bb862b1c4e) (w 0x389c06282ef02ed 0x2482062c3470c56 0x337411740f78c06 0xf642b180a70b0a))) (q (q (w 0x29e21e860301ee 0x3de1af83610021 0x29b20e5cd890fa1 0xdd46784219857e) (w 0xc7e14a893c85df 0x30021bac24111f5 0xbbc45045699a26 0x1b44019459b9976)) (q (w 0x68c2cd8c5f00e6 0x15a400d837f02fe 0x166c67381b68b37 0x22ac0548aa08b37) (w 0xd0c177853518be 0x166c6be88f71142 0x32ec2f9856906fe 0x249c1018c548153)))) (q (q (q (w 0x15a647d8241046a 0x2bda2cdc1050065 0x228400d80a90ad2 0x8d40018d6c8ad3) (w 0x15a4607837507ca 0x2a400d88a115ee 0x1fe42ff85f886eb 0x20022b4c17701e6)) (q (w 0x15a400d8789068e 0x3e46d44569827e 0x39ac7948e688bf3 0x39cc2b987f08bff) (w 0x155c3ea462b8e76 0x18ae31585579e52 0x19d2292c5250f8d 0x2b8c28246379482))) (q (q (w 0x380c056872e8c8b 0x195e27081af1c42 0x2a2332c3710f0d 0x8c41340a9852a) (w 0x34454c46d18052 0x1b443d18661174e 0x19ac2f146618c56 0x18aa397c6230452)) (q (w 0x1bb409a8349123a 0x1cc63b887ff0bf6 0xdc2332c2950cc9 0x256a1a4c2790692) (w 0x1e1c00d8757078a 0x1ffc0bf87310692 0x134c3b886ed0aae 0xd263b886ed02fe)))))) (q (q (q (q (q (w 0x19aa1e2c2790cc9 0x2492269c2290c0e 0x19963c381950686 0x5fc3328a231279) (w 0x141a332c62b025e 0x14920f6c4e103da 0x111c0ad45258036 0x1494063878682b7)) (q (w 0xf1431540c78bea 0x149606387fe878b 0x39a2398c31d0ff9 0x1dc22abce6b0aae) (w 0x4dc09f86ed00aa 0x1dc239dc62b0fca 0x8fc123833f027e 0x1dc239ec12f0c46))) (q (q (w 0x1cf409f873b17f2 0x188c31587a303a6 0x18ac11488c48e77 0x144c4b388c48e7b) (w 0x18ac39e82730846 0x1cf609f87710aae 0x1cf43db85710fe1 0xd6c49f473d8aae)) (q (w 0x4dc09f86ed0ee2 0x1cf446282910942 0x155c315812f0e76 0x1cbc11e87568e77) (w 0x125c33085791a56 0x13843ea85310fca 0x1e1c13c85710f6e 0x30ac14884a1052a)))) (q (q (q (w 0x2314311862b0fe2 0x1ffa11ec5130aae 0x1e1c11e87711402 0x18643158279052a) (w 0x1edc27087d50236 0x8f62ab87f10ae2 0x188c13984230ab9 0x8a429287708943)) (q (w 0x46c11e84a1041a 0x15c43db84e10faa 0x18ac3f88513118a 0x1dc208dc73b0aae) (w 0x18ac1068229018e 0x119c6fb8770818f 0x46c0ab862b0f46 0x12860d18c46847b))) (q (q (w 0x10b2330c1f10085 0x1cbe2c382751936 0x17fa292c13f0a49 0x834292473b918a) (w 0x46c0ab862b04e6 0x46c0ab87711b9a 0x149639d811b15fe 0x1e1c312860715b1)) (q (w 0x46c0ab862b052a 0x17fc462852504f2 0xdb40ca8da68a4b 0x17fe0d88cfe86db) (w 0x109239dc155127d 0x24447d854f179a 0xa543978dfd0b0a 0xbac08d862b084b))))) (q (q (q (q (w 0x15c43db8447118a 0x1fc42ab85250faa 0x55c09f80c68a9f 0x1dc43ff88c50236) (w 0x55c1e28584818f 0x1edc22386190236 0x155c29287d50ae2 0x15e447d473d8fe2)) (q (w 0x1e945df85868f4b 0x1edc223862b05d6 0x1fc429287d50ae2 0xd1c063873d0c32) (w 0x155c2a787870ffe 0x2bfc08d81570ee2 0x31e2ab88c50236 0x1eda2a7c01b1131))) (q (q (w 0x46c46285711466 0x10e42a7873d8fe2 0x31c3ab87a30fca 0x8f22a7c5250faa) (w 0x1cf420586c9063a 0x153c3fe8621118a 0x1f5473587a30fca 0x6c3c381950a4a)) (q (w 0x2d043ff80c70eae 0x1edc52e87c68a9f 0x14943ea854f088e 0x1d5c00d81950fe2) (w 0x1dc22a7cb41018e 0xd4c1a386ed0e76 0x6c3c3862b0686 0x23143ff80c70eae)))) (q (q (q (w 0x15c43db8675140e 0x1f542a787f10aae 0x14b439846ed8a4a 0x1f9445684d50d92) (w 0x1ffc3c3823d0f46 0x1bb41e28a6f118a 0x31c3ab801b032a 0x1edc503811b02ae)) (q (w 0x153c3f885570ae2 0x347211ec5250faa 0x8f41a484df0cca 0x1e8c1e285850aca) (w 0x6c0ca811b02ae 0x231431580c70eae 0x15c43db8675088e 0x1f542a787f10aae))) (q (q (w 0x1e22063c6ed0a4a 0x189c366411b84c2 0x10ec06341578d96 0x4e62688138847b) (w 0x393a130c9cb018d 0xd2623e847119b2 0x1b021e2c953018d 0x1654362443b8326)) (q (w 0x149631486cc88e3 0x14b66928db51d75 0x1d222a7c871018d 0x259a2abc69100f6) (w 0x1b022cac38f0716 0x6443eb45258a4a 0x16244ca462b8d56 0x12bc0ca804f0ccb))))))) (q (q (q (q (q (q (w 0x1b261fc87d3040a 0xb443198b171aa1 0x1b242818509129e 0x8140ca84af0cea) (w 0x1f843d083f90fa6 0xbb609f82ec8d93 0x79c17b80fd0065 0xac436486c70fde)) (q (w 0x6c3aa8617009e 0x1b261fc87d3032a 0x1b2443b86271d55 0x3542364c2550ede) (w 0x8144318ad1183a 0x1b243fd86270ff2 0xfe61fc87d3032a 0x8543b386291d55))) (q (q (w 0x189c3d346c987f2 0x75c54146ed8f56 0xf2c32e473183ba 0x6541aa8a0d096e) (w 0x2a0a23bc4fb08ee 0x654568847710c6 0x353c07e865e88ef 0x6c027886318d6)) (q (w 0x124c1bf820f032a 0x12bc0ca801b0066 0x11de0ca8c1d08ee 0x2a5225bcc1d0329) (w 0x362c2028d5d09c2 0x12bc4318c6b1a9e 0xcc23b84b70926 0x6541bf820f0036)))) (q (q (q (w 0x10141508a82880b 0x65425b837f041e 0x101646487ba841f 0x65223bc8630329) (w 0x26540ca42338466 0x12dc3298dc2896f 0xd5452a8d8b00fa 0x654568837b012e)) (q (w 0x357227dc04f0b12 0x11dc11984fb183a 0x83c33a819515a2 0x83e0ca801b0066) (w 0x79415982ad042d 0x185c17a82f303c6 0xacc0f4821683c7 0xbd417b83090622))) (q (q (w 0x1d7c3b4861701fa 0xdf20f2c1e7042a 0x1a4c3b1850900fa 0x12bc7028675096e) (w 0x16240ca81e50d6e 0x8543b68ac1009e 0x2b0402787390066 0x65400d820f1aea)) (q (w 0x1c820f2c3f9042a 0x30740f4cd770c52 0x1b240ca8ad110c6 0x181406341e583ca) (w 0x1b240d98a62841f 0x5fc1fc8215032a 0x18a43fa421583ca 0x18a43ca42178fa2))))) (q (q (q (q (w 0x1f32119c2050f52 0x31a156c7eb0c52 0xb5432142b3934a 0xbdc0fe83b70ce6) (w 0x1fd40f38d630a1a 0x186430b80c703c6 0x174c1fc8211037a 0x6f60f28205055a)) (q (w 0x65445581b102ad 0x7940bf8da883c7 0x846314869e83fb 0x2e5c1bc81bd054a) (w 0x794119819506aa 0x7a41508c62837b 0x6545dc8515037a 0x6f610a81fd1156))) (q (q (w 0x7a2108c2110d59 0x814553421586aa 0x6540fe81bd0366 0x189c3ad41bd83ca) (w 0x6c10281fd8eb2 0x18a43ad4233832a 0x6c11982ad8e9a 0x166c0de4233832a)) (q (w 0x65400d81e50466 0x6541ab8214837b 0x65400d82ac83cb 0x8ce291881c842b) (w 0x2a9c6d480f903f9 0x6c0bf820503c6 0xde40ca41e3832a 0xb56102837e855b)))) (q (q (q (w 0x7f60ca801b03f9 0x5746bf824f03d1 0x1e47858211054a 0xbce0ca88ab0106) (w 0xc263b386290ee9 0x1b8a188c6151235 0xd321bec6f10c52 0x8540de82ad04f2)) (q (w 0xc24588837c855b 0xd0c30a835506be 0x6f410b82ad032a 0xd341798264869b) (w 0x85410b81e7055a 0x314a156c1bd0c32 0x1fca0f1c2ad03c6 0x18da179c7f50c4e))) (q (q (w 0x31a21a6c4e1088e 0xabc0ca407980f2 0x10aa0f1c2ad03c6 0x186440342ad888e) (w 0x3c0c0de81e304f2 0x6540f182a50036 0x78c13c861904be 0x169c06341bd837a)) (q (w 0xe2c4b2878e83c7 0xf040f7425f8712 0x1b520f7c53b0736 0x17e203cc69100f2) (w 0x185c5f043b78312 0x6f412a8b3a87f3 0x11de1c5800f071e 0x218c5688c1d03bd)))))) (q (q (q (q (q (w 0xca23bc477032a 0x1e7415881e707f2 0x181c3018761018e 0x6c3a386bb08ee) (w 0x13021fcc1bd032a 0x387c58f84c711ce 0x18543ee88c1166a 0x185c07e82b112ea)) (q (w 0x6f430180c70c46 0x11de0ca801b0066 0x131c72d87330da9 0x188c23b87511c3e) (w 0xcc0de8603018e 0x143a23bc1950036 0x1d043b1876d01fa 0x181c1fc861708ee))) (q (q (w 0xcc0de8603018e 0x10e223bc1950036 0x111c33a8a3315f6 0xfe431181bd08ee) (w 0x1894277899488ef 0x12de0278589032a 0x13ee14d85650219 0xd5439b85791111)) (q (w 0x13ec33e837f06f6 0x218c0de825509c2 0xd560278589032a 0x32ca25bc4b71c3d) (w 0xd5425b8afb088e 0x11de1fc81bd08ee 0x396c35b8aa30d5d 0x12dc70f8607098e)))) (q (q (q (w 0x6c01986c308be 0xd5225bc04f032a 0x6f425b83558c46 0xfe6102847707f2) (w 0x1014041865b0329 0x2a9a23bc3f909c2 0xcc54681891376 0x20c0fe81950036)) (q (w 0x55c23b84e1080a 0x56c202447787f2 0x2a9c131807300fa 0x18641bf8279054a) (w 0xfe40ee8477032a 0x6cc2fc8aa680fb 0x7f40ab807d02fe 0x37e203ec3f9032a))) (q (q (w 0xbca0adc195054a 0xfe403e81fd03ce 0x2a0c14d8b5280fb 0xfe40de819500fa) (w 0x11640d9864480fb 0xedc0fe4263832a 0xa841318aa702ae 0x11dc376807d032a)) (q (w 0x6c44b9407d87f2 0x2b440e38a0c82af 0x1cc20e3c1950362 0x28842ff426383b6) (w 0xbce13181950362 0x14da150c2a11a95 0x6c4093812d003e 0xe940ad847f032a))))) (q (q (q (q (w 0x98c17981570816 0x6540d888650542 0x6c4432853b11ba 0x1f415081bd0dda) (w 0xbb45604157832a 0x7f40e38405020a 0xa840ab84e10066 0x55e0ca807d0036)) (q (w 0x65403e81b106aa 0x7c0b3812682b7 0x2cc1e4803d000a 0x352428185071176) (w 0x6c4506837f02b6 0x65403e8157095e 0xf658b86e4803f 0x7c10a81e7042d))) (q (q (w 0x55e30c8d6680fb 0xc220adc7c10f2d 0x16c45dc80c712c2 0x14d401e83a503d2) (w 0x7c0ad82150a66 0x6c01985230b52 0xa6c56f403d832a 0xf42f44167832a)) (q (w 0x84403e8156807b 0x59c50c8279054a 0x56c0de803d0bbe 0x85a01ec01f032a) (w 0xa9410882151b1a 0x65430c837904f2 0x7c0f482e5003e 0x180c47c837880fb)))) (q (q (q (w 0xa6c0cd85bb07e2 0x55e1cf819503b2 0x55c03e85351335 0x56c0de803d0ac6) (w 0x178c01ec01f032a 0x186430b813080fb 0xf410b81e7037a 0x1f4297801f042a)) (q (w 0x4c443380c68263 0x4c60ca801b0066 0x3c2a0abc1591395 0x564162845f143a) (w 0x56c00d86170066 0x158c249851f042e 0x14cc1cf8157018e 0x6540de825500fa))) (q (q (w 0x3f42924157803e 0x4c40ab8b090066 0x6540ad82150036 0x179403e851f003e) (w 0x7e00f88ab007a 0xca01ec0f912b5 0x197a03ec4930cbe 0x7c45741319b06)) (q (w 0x13843974157832a 0x1cc03d8405088e 0x11414a88ab0036 0x2a9c0bd8195003e) (w 0x35bc0ab817f0366 0x352c0ca81fd1156 0x1140ca82951156 0x7c7964159803e)))))))) (q (q (q (q (q (q (q (w 0x74c50c4167832a 0x56400d88fb07ca 0x65400f8045052a 0x11414a82d502b6) (w 0x66e0ac8195003e 0x66c0dec2411141 0x71e0ca801f008a 0x8145928e9703d1)) (q (w 0xc420fec15902ae 0x81410a819b041a 0x792108c15902ae 0x84418481e59d3a) (w 0xde41a181fd018e 0x65414a819b038e 0x55c102801f008a 0x7940cd41fd82b2))) (q (q (w 0x7c0228195052a 0x7960ac8157040a 0x7a423589ef1395 0x28641bc853503ca) (w 0x56c25a846f038e 0x11400d88f1009e 0x16240fe8195003e 0x256c184415b82b2)) (q (w 0x4141bc837d03ca 0x56c0bf82150346 0x16240ac8157009e 0x59c0ca801b0066) (w 0x79448d8308809f 0x81410a83790686 0x5640ca861502ae 0x13c063819b041a)))) (q (q (q (w 0x65400f8045052a 0x1882027cc75003f 0x288c13b4157803e 0x9e41b8878882b3) (w 0x288c5bd82730036 0x181c5cd8343003e 0x7c097871d000a 0x1f5c21986aa82b7)) (q (w 0x6040c381830d96 0x1bbc3d387e902fe 0x6d456b815a82cf 0x32fa0adc14102ce) (w 0x1fa47938247049e 0x1d620cac6231736 0x1f5c0ac81951726 0x34409787c909c2))) (q (q (w 0x5660a086ef02ce 0x5660ac815b0fe5 0x306c3c483431559 0x322a0adca73003e) (w 0x15ac3fc860711d6 0x6563f987a70fd2 0x7c0ad82bd0c42 0x56416383388337)) (q (w 0x66c04780910cda 0x2eb413b419b82b6 0xaa40cd875914e6 0x56e4c1815b0672) (w 0x1f220cdc29104e1 0x6d63ac81a3820a 0xd0415481a305ed 0x244336815903c2))))) (q (q (q (q (w 0x7ac3ac8c81128a 0x2d0c3fc419b8336 0x31c3f9819b0c0e 0x244336815916ba) (w 0x66e00f89451902 0x7c2f686070e39 0x59c082815a838f 0x68c0ad41e18f92)) (q (w 0x71e0e387f283cb 0x334c3ac835d03c1 0x2e6c1a08b29058e 0x5660cd8159038e) (w 0x250c6f58091039d 0x2ca419f8cd3048e 0x71e0ac819b0f4e 0x56c0798d2b0369))) (q (q (w 0x91c669835b02ce 0x56455b819b0fd2 0x66c0f2415b8f4e 0x1e2414986aa836b) (w 0x48c36588290312 0xad433680290042 0x1d640da817f02ce 0x1fa46698d0d05be)) (q (w 0xcec23d8ab70336 0x5643d381c702b6 0x34040ca83c482cf 0x63c0da87590f92) (w 0x27c14487890d56 0xcec23d826b02ce 0x71c55b819b02b6 0x56600f87a702b2)))) (q (q (q (w 0x1fe400f8b430fe5 0x181430380c702b7 0x9c20acc83d02b2 0x1814594834108a2) (w 0x68c4e041678fd2 0x1aac3ac87b9031e 0xc0fb81ff11ae 0x6560ac816712d6)) (q (w 0xd6437781831549 0x235c35581950f12 0x1ee40b381f703fe 0x18144b5833f02b2) (w 0x24f46ce41678006 0x55c4928271004a 0x181419f8343107a 0x9bc6694025803e))) (q (q (w 0x15040c7835d0d56 0xcfc5948789004a 0x357c60d40258c0a 0x2ca43f4802517da) (w 0x59c4258605067e 0x115c3d386050682 0x115c53c402582b2 0x9600f802502b2)) (q (w 0x8a42a08a2316e1 0x310c3464167825e 0x322440087d702fe 0x347460d89cf06fe) (w 0x59e3d381670526 0x5e2012c2290049 0x59a0cac789031e 0x1e9c04482971e0a)))))) (q (q (q (q (q (w 0xa540ca4167804a 0x59c3558299156e 0x4bc0ac87a700e6 0x1b2a012c0250452) (w 0x7c78b41679a96 0x960128f23107a 0x3cc0828b150eb1 0x19b40ac826d0f92)) (q (w 0x656012808f0122 0x62431581670f11 0x6540bd86ab031e 0x940ac808d04d2) (w 0x364241402580e6 0x59e0738b290cd6 0x65619088a505b1 0x66e3bb86571dcd))) (q (q (w 0x66c0ca801f13f1 0x3b1c44f84890f16 0x61461f41959832 0x66e02485cd0f06) (w 0x18820d1cccf0ef1 0x61437885f30336 0x7c4f441b5803e 0x6d42b886e8838f)) (q (w 0x30640c284e10346 0xa5c24f8044836b 0x102c1ff8585015a 0x1bc40da8e211e42) (w 0x3b1c2448651030a 0x227c60c84590336 0xa5c46381c6836b 0x102c1ff8585015a)))) (q (q (q (w 0x11640cd8e210a0e 0x12243bb8eff02fe 0x6d460c8ec7113e 0x18842708ee6815b) (w 0x6d477f85f3015a 0x2b600f8c190336 0x1e2c2708ee7038d 0x66e3bd878b0656)) (q (w 0x6d63c2801f14d5 0x6d20f0c8a50ef5 0x1b620dac1e11a7e 0x1df43bd87431726) (w 0x15942118c2883cb 0x3a5c2228c8b0442 0x124c24c8789164a 0x13a43bd87810eee))) (q (q (w 0x184c0228ee70e4e 0x79600f877d03ca 0x7940f081c70f15 0x2b436c819b036a) (w 0x6d600f8de48337 0x6d20f0c01f0801 0x109a0f2c4e10f6a 0xcac16c80330a2a)) (q (w 0x2b40f286231a5e 0x3a020f4c1e5187e 0x75459941fd815a 0x25ac1648229137a) (w 0x1b7c52f86e8840b 0x8ac2944211803e 0x136c5b885810502 0x1e743118073122e))))) (q (q (q (q (w 0x1140318abf0ae2 0x8563118cb31cce 0xafc33e84511c65 0x2a1431180631966) (w 0x399c10a80450f1e 0xd4c31184d1038e 0x66c0568211003e 0x27a2108c1e909c2)) (q (w 0x28a210ac01f0426 0xcc05682150ae2 0x85e01980ad166e 0xcc10b8ad30dbd) (w 0x170210bc4e1015a 0x85c0f4812f040a 0x202c10b81fd0457 0x85c2708211134e))) (q (q (w 0x220a0fec01f0456 0x16469b805b11f2 0x2c1417f86db01a2 0x8144b882c90c46) (w 0x85c0fe883d033a 0x26ca0fec1e9015a 0x20d43b14205803e 0x81633882050f76)) (q (w 0x1ae2108c5590089 0x63429642178876 0x13940bf868f17aa 0x404684e28457) (w 0x98e2db8df48483 0x9be147828913fd 0x7c52184e11275 0xa642d88df48533)))) (q (q (q (w 0x5be00f816e8533 0xb16352818f0f05 0x19f42b2803f0219 0x138474b82630532) (w 0x15f42f4403f89ea 0x1e8201fc4f5007e 0x82e3c7881f0416 0x270c31985770f26)) (q (w 0x195421884e10c46 0x82a01fc03f09ea 0x138431186330aee 0x82e27a86550862) (w 0x1d72131c01f14c9 0x291c3374195832a 0x4c1c587ab09da 0x188c1c78009001e))) (q (q (w 0xd5c0fe4299803e 0x368c03842c786ba 0x13843118225058e 0xb56037804480e3) (w 0x19f43908a471aa1 0x792176c01f09c2 0x82c2d8810d821a 0x15f42bb85e50066)) (q (w 0x3c22179c4f50bd2 0x5cc0b68243009a 0x7c27c84f109c2 0xf1c00980ee809b) (w 0x111400b804d0902 0x11342f2803f0caa 0xbcc27a85e90a6a 0xb9c1728d78802f))))))) (q (q (q (q (q (q (w 0x13e4278801703b2 0x113422c84f50bca 0x18cc1058792802f 0xfe27a85e90caa) (w 0x15dc00b81fd0219 0x13e42f4857d06fe 0x16c4735401789ea 0x13d42f2803f002e)) (q (w 0x16f44e28718802f 0x49a01fc623002e 0x31e407483c918ee 0x62c343404d83aa) (w 0x77431940ef831e 0x188c00b89b9007e 0x1d8477b8776807f 0x436270878f0d32))) (q (q (w 0x75c0ed82ed0f61 0x434319812783ba 0xb64270803f018e 0x4362708126807f) (w 0x1d1c03d813f0c61 0x18cc3c786990ec2 0x6c16c84e1021a 0x159c38c403f807e)) (q (w 0x271401f80c71372 0xec201fc0170c46 0xb94241846501b2 0xe7c0ec80ed1af2) (w 0x82e158898a824f 0xa441bf8ee70ea6 0x15d4022857109c2 0x3b8c10587548487)))) (q (q (q (w 0x90c1768d0700c6 0x1142b684e10c46 0x13c409380c70aea 0x4fc01f84f909ea) (w 0x41454b424385b2 0x23cc36a868905cf 0x38d437742f3827e 0x31c12182f30eb2)) (q (w 0x7f2121c2d9002e 0x1a9a179c4f910b6 0x9240318ee31dee 0x1142b684e10c46) (w 0x13843da42f78aea 0xc4602686c48613 0xdfc195cef71dcd 0x15d402284e10522))) (q (q (w 0xc4472a84828683 0xd046ad80ed0b6a 0xb6427c84f509e2 0xfc17b85710746) (w 0x15d402282f3002e 0x15c422b86a50486 0x35e2076c4e1002e 0xca4075804d06c6)) (q (w 0x399c022885b073e 0xfc27c84f509e2 0x3bec0bb424389c2 0x90e124824285e7) (w 0x90c36f818314d1 0x1d2408282f30d36 0x138409f80ed05b2 0x90e0758d7881db))))) (q (q (q (q (w 0x1eec3568e9905cd 0x138416c80ed0eb6 0x926270899281db 0x6c270832b0d49) (w 0xb9e2b8824901da 0xa440f58dcd04e9 0xbde03187b485e7 0x23cc36f81271aba)) (q (w 0x13d42788623018e 0xbcc00b87b909f2 0x1de430f8835008a 0x3b4173801b1df6) (w 0xc4601f84e10492 0xca6270862305ed 0x168c52c86f305fd 0x1a0c2da82bf009a))) (q (q (w 0xbcc18881fd0652 0x3bec3bc8835008a 0x13e427a862305ce 0x6c30f84e1007e) (w 0x13844d3824901da 0x7c338851a807f 0x35540c7811a809b 0x3b600f801b05b2)) (q (w 0x1c6c0928b590609 0xfc07688a88237 0x276c00f80170ce2 0x138400b803f0ce2) (w 0x224431040ed803e 0xfc338801701da 0x19c401f8c75003e 0x31d201fc01f002e)))) (q (q (q (w 0x1b4c00f8e3d002e 0x2272076c4e10d36 0x2ca455b857b034e 0x13c4270862302ce) (w 0x496114859509ea 0x1b141b582011595 0x1a0c1488bf704e2 0x18cc42d8063024a)) (q (w 0x32ac27c84f50c46 0x496114859509c2 0x216c3c2818f1519 0x4920b3c0330eaa) (w 0x13e40b38e39149e 0x3b403d8033007e 0x15d4022856d0ae2 0x370c21a862082cf))) (q (q (w 0x2114076807b02ce 0x7c2188033002e 0x15c4092804482cf 0x211451341258aea) (w 0x59c3dd85f3002e 0x1de20d3c01f09c2 0x216c77d8ac51e22 0x5c27c86230452)) (q (w 0x13840b3878f007e 0x1d220d3c01f034e 0x316c2708033151a 0x69e0b381a7008a) (w 0x1af436f83590485 0x3bec0c4818315a2 0x1ec42268633034e 0x138407681670f1e)))))) (q (q (q (q (q (w 0x3b601f84f909e2 0xd0c54483230191 0x13e427880eb1af2 0x6c3bc869b007e) (w 0x1e3c319844d01da 0x7c0a684e10f62 0x2ac45a889048193 0x3ec18e8d33018e)) (q (w 0x2a740634167803e 0x1eb43dd81fd0dbe 0x119437a41a789c2 0x5b40b98141049a) (w 0x32407581d906ba 0x18cc0b386bd034e 0x1ec43d687b90ef2 0x13d427884e10f1e))) (q (q (w 0x6c01f801709f2 0x372c0b640c981da 0xd7431980eb14a6 0xfc27c84f509e2) (w 0x5b600b81d90b72 0x272437580630821 0x5b400f84e10c46 0x2d040ec81d30532)) (q (w 0x117c08680171476 0x7c06480c7148e 0x69e48880c882db 0x69c09784df0821) (w 0x227c4e486890dd6 0x2d04076801b007e 0x291c22f80171476 0x90e00f80c9018e)))) (q (q (q (w 0x120c38d810708c9 0x49c07582ed0b72 0x5c27c84f509e2 0x49e06380c901da) (w 0x3c3d08c1505a9 0x90c0938633138a 0x28ec5a0803f09c2 0x31c523810d002e)) (q (w 0x5b600f816d0192 0x1bc407584b9024d 0x18cc0d3812f026e 0x5b43d586ad031e) (w 0xfc27c80c7021a 0x3c3445a896a821b 0x46c08481070392 0x13c4229863301d6))) (q (q (w 0x5c4dc84f909ea 0x1474164801b03fa 0x3b4311803f084e 0xfa086c10d0237) (w 0x1f1455c80c9024a 0x32408687c91926 0x5c08d80c70226 0x2ae43c4410d803e)) (q (w 0x7c076801b002e 0x46c063810d1dce 0x436076801b09c2 0x170c24e80fb086d) (w 0x6c3bd87890d72 0x115c0b386c48237 0x46c01f86210ae2 0x434270801701da))))) (q (q (q (q (w 0x3742092c01f0192 0x4962708125003e 0x1a7435581670d0d 0x1f2c65e8412824f) (w 0x20f4092861d0be6 0x46c01f812700f6 0x10c400b80ed0192 0xca00bc10d09c2)) (q (w 0x5a01fc2d9084e 0xa2c672401788b2 0x436041878e8193 0x31a037c01f00dd) (w 0xb0c063411b857e 0x49e2d980c6824b 0x31a0b3c59f018d 0x1694063416d8b46))) (q (q (w 0x90e30180c6834f 0x31a124c5890b75 0x7c1b9424d9096 0xa6600f84e884e3) (w 0x176215fc01f0bb9 0x118406342c3803e 0xb9e2c4846485ab 0x1842176c01f0c15)) (q (w 0x7c30642f3803e 0xcae00f84ea8623 0x31a1a0c5890c11 0x16c406342c98592) (w 0xb3616680c686ab 0xdba165c2cb018d 0x7c446436f803e 0xdce44180c686e3)))) (q (q (q (w 0x31a1bec5890a25 0x7c2a143b19472 0xf1653880c6876f 0x31a1e3c01f1571) (w 0x2c9406343c98e32 0xfe620480c687e3 0x31a1ffcbd7018d 0x16245d04401972e)) (q (w 0x65e00f8196880b 0x31a204cc99018d 0x26dc06344119a52 0x10d668080c68827) (w 0x31a21bcb05018d 0x26e4063444d9a06 0x118600f890488b3 0x31a052c0a5018d))) (q (q (w 0x368c06344659656 0x11ee00f8e2488ef 0x206a23fca6d018d 0x7c5e44483803e) (w 0x127e2c48a3a8913 0x39aa0bac01f02e9 0x24bc06344b78b12 0x134640980c68973)) (q (w 0x26d226fc5a1018d 0x16245e144e9803e 0x13c62c485fa89d7 0x40a27ac58919ed) (w 0xccc0634103803e 0x13e600f8e488667 0x31a27dc62d018d 0x7c4a9450d9d26))))))))) (q (q (q (q (q (q (q (q (w 0x144e4b580c68a1f 0x2c4a140c281018d 0x1c5c063451b8b12 0x14b65cc80c68a4b) (w 0x31a129c01f04a5 0xbc4063416982d2 0x14de00f8a5c85e3 0x31a2a0cbdd018d)) (q (w 0x7c233454393de 0x162400f8e7088cf 0x88e00f82228acf 0x31a2bbc01f110d) (w 0x16245a043938726 0x31c00f8d088af3 0xcc619880c68af7 0x31a2c0c97b018d))) (q (q (w 0x7c234405980b2 0x43e08780c688d3 0x31a2cdc895018d 0x1624350459f92f2) (w 0x168e00f8c7e8b43 0x39ca2d2c01f133d 0x31a2d3c01f0b12 0x7c1d543f787ee)) (q (w 0x16c600f8a448757 0x31a2d9c861018d 0x16242b742198432 0x16d642380c68adf) (w 0x31a2dcc5891321 0x109c06340a7814e 0x16ee00f8aaa884f 0x7e2c4801f0479)))) (q (q (q (w 0x31a11ec349018d 0x66c06343498e6a 0x7a60f480c68337 0x31a0fec1fd018d) (w 0x1c406342c7858e 0xfe01f80c680e3 0x31e28180ed0a11 0x55a076c5c702ad)) (q (w 0x172c0ab45898f6a 0x174e34686cc8b83 0xcaa2eccee702ad 0x15b43b745dd8862) (w 0x13ac2c445df8ec6 0x17b42af8ce089d7 0x153427587b5041a 0x384c0ab44eb8bda))) (q (q (w 0x153427585ed0f6a 0x249c08d8c2e89d7 0x8c411a85d50832 0x17e6122854d041e) (w 0x187c74a8ce110e9 0xd1c4508ee28bf7 0x17b40a383270686 0x8c41db85df041a)) (q (w 0x13ac792820f048a 0x22843c243b78a9a 0x4fc1938343068e 0x55c2ef8f25076e) (w 0x8342af85ed0bf6 0x83c122854d0462 0x167a1dbc4eb0bf2 0x1064109859f8a2a))))) (q (q (q (q (w 0xfec10782310ab2 0x13ac12283b7121a 0x174416c42318a9a 0x17b41188588876f) (w 0xe6445942318a9a 0x2814290839f180a 0x243421e83f5072a 0x9142a682310c46)) (q (w 0x9162e384828463 0xc420c3c1870dd5 0xeb428743958abe 0xdec3a143998066) (w 0xfee0e3875a87eb 0x1a42275c845075a 0x60435a81831c0a 0x6143a141818daa))) (q (q (w 0x14220c0c6d50302 0x31ca0c1c40b1ca6 0x60478e874317be 0x177e78e87428a9b) (w 0x15322fcc0e918e6 0x2e405f806b0306 0x6040bf87470ea2 0x58c1bb85de8173)) (q (w 0x1d0a0b1c18102fe 0x2bc0bf8f1d06fe 0x102c565844e8a9b 0x1d1c3a883fd0a9a) (w 0x31ca1fec18102fe 0xa7c2ef844f86be 0x1d1c3a8812d1006 0x38242fc818102fe)))) (q (q (q (w 0x1d4405c83fd016e 0x2de0c0817f0e8e 0x1d0c1bb8c891729 0x382405b80ab1e3a) (w 0x1d443a3817f0302 0x2e6258840a8157 0x5fc060844f1da5 0x322407b429f8302)) (q (w 0x1d0c14f80a106ee 0x1be406880b91e3a 0x2ac0c087470ea2 0x5fc0918023025a) (w 0x2c08840a1816e 0x5fc09180230142 0x382478e40a1816e 0x1d1c3a88c730e86))) (q (q (w 0x60c0b140b78302 0x1d1c3a880c100d6 0x284055818102fe 0x60407480b68157) (w 0x5b2050c0a10156 0x2e542ef40ab81ae 0x6043a38e08816f 0x48470e40d18ea2)) (q (w 0x35e01b8b1f01d6 0x28401a80b70301 0x3c741fa40a181a2 0x286050817f01a2) (w 0x1d440c888ad0e99 0x28434881810e8e 0x21ec6238b3c8143 0x3c743a180b797be)))))) (q (q (q (q (q (w 0x6040bf86a909c2 0x5fc05b40d18142 0x28400085df0302 0x3040358182816f) (w 0x28400b80350546 0x1d1c0bf8181016e 0xa8433d40eb8ea2 0x2832075c0b701d6)) (q (w 0x2dc0c0867b172a 0x17241f840f781d6 0x4860198893108a 0x150a091c4af07e1) (w 0x1ac0b98d4d0732 0x13bc20584a70172 0x2cf409081568173 0x1d243918575053a))) (q (q (w 0x1d6c05b85f301a2 0x2e2068c0f701d6 0x2840bf87470ea2 0x60407480f7016e) (w 0x2c7c01b8c788173 0xa2459e80b90a12 0x5fc3a3875101a2 0x28405b80170302)) (q (w 0x302068c0f701d6 0x142458f803713ca 0x5fc3a387510172 0x28405b80170302) (w 0x2aa05cc0d101ee 0x12bc57986f91a9a 0x5cc0298399094e 0x35c58f816b0a12)))) (q (q (q (w 0x30405e80370062 0x34405c8b3d00d2 0x2dc00b80eb01ee 0x1d1c3a880a10c46) (w 0x1d0a029c18102fe 0x14c35a818b055e 0x2ae19284ea8143 0x284639818b0e85)) (q (w 0x1a42050c0530d6a 0x14c35a80a10312 0x2840c6874c8143 0xf9a050c0530d6a) (w 0x1ad40c5874306be 0x14e0c080a100a6 0x1d6a050c84507f5 0x381a05bcb6d042a))) (q (q (w 0x6a405540b98352 0x1d443a380b70172 0x1d0c1ee8df68157 0xf8c50240b780a6) (w 0x11415a8333127e 0x360c6998e1b041e 0x34635a87470066 0x58406880b70e81)) (q (w 0x1d6c2208be90a0e 0x1d4458f84d709aa 0x1d6405586910e8e 0x2de3a183ad09c2) (w 0x141a068c3ad140d 0x2c7c05b84410356 0x1d1c3a883ad01a2 0x1442050c0a109c2))))) (q (q (q (q (w 0x2ac348807b00a6 0x31a05bc0a10e92 0x15c40ab40d1978e 0x281c075c74901af) (w 0x25fc6f9874081ef 0x1c8c3aa80a1127e 0x15c42b9856b0e92 0x2c7c0aa81610b82)) (q (w 0x6943a1875b01ee 0x14c3a387510356 0x15e42e587530732 0x3dc33a80ea81ef) (w 0xe643a985cb0af2 0x3de2e585ba81d7 0x1d6a0aacd831381 0x3420b0c053188a))) (q (q (w 0x13840d58ef30e4a 0x14c0ce815682c7 0x5ce3a48b610ce2 0x1d520c0cb0d1645) (w 0x4fc3ad80c509fa 0x1d0c0c083ad0872 0x5cc2708163088e 0x1d1c3a880ab0d22)) (q (w 0x2c7a0b1c74100a6 0x6942ad80d1095a 0x1d1c3a880ab0142 0x155a050c16309c2) (w 0x1d04029883f0156 0x224c1fd40a18142 0x31e05580c7075a 0x17cc42280d70ea5)))) (q (q (q (w 0x2cf2068c7490eb6 0x3a5c4bf8bd10496 0x19d431980d107e2 0x2c7c25684d501d6) (w 0x31e3a88747018e 0x387c270855702f5 0x34602987470ea2 0x3a5c2b281271679)) (q (w 0x14cc5e885e10cba 0x34458f84ab08a6 0x1d443a380ab1b06 0x31c05b80c701d6) (w 0x3ac10788a2816f 0x5543a440a18142 0x1a4405b81a50142 0x55a050c0530156))) (q (q (w 0x3b3c0ab40ab8ce2 0x4c76e8796816f 0x55a063c009001e 0x2e4c3b340d18ae6) (w 0x3ae17580330dae 0xf920aac21f1bd5 0x1f420b1c1d3043a 0x132442441739db6)) (q (w 0x41208b808303 0x1c2c0c880148307 0x2f403081c2842b 0x87e14b8b811b2a) (w 0x1eba125c3510e99 0x5843a1429f989a 0x126c48185e482c3 0x14bc16142af8926))))))) (q (q (q (q (q (q (w 0xb0e2ca8d1c856b 0xcce20b89550f15 0x55a1bbc8590f61 0x23b445e43ad8be2) (w 0x197c209876a87bb 0x3ec291851d101a 0x1b0c24987090316 0x2ff42918df50caa)) (q (w 0xf9e0ee81db03ae 0x15cc3f084970089 0xfd6290851d0ad6 0x148428f857106ed) (w 0x148428f885886ef 0xf74295815687f7 0x75c0ed8d8b06ee 0xf1c20943fd83ba))) (q (q (w 0xf9c3f4837707fa 0x75c291851d1b16 0x1fb21e3c1db03ba 0xddc3ee43e78be6) (w 0x1fa42e283e702ae 0xdde1e3875111da 0x1f721e3c3e710ad 0x16fc5db43f587ea)) (q (w 0xfd61fa83c7878e 0x14741fa820f0791 0x10a1d1c3a30a46 0x67c35143f5875e) (w 0x2ff465d8279052e 0x75c39083770f9e 0xe8c3b581dd03b6 0x32ec5de87b0833f)))) (q (q (q (w 0x76c0eb85750afe 0x67c02285210a3e 0x371453f86e687fb 0x1f84266819907aa) (w 0x1f3c1e3824309b2 0x75c3908bfd06ee 0x166a0ccc1dd03b6 0x75c5fe834714ee)) (q (w 0xf1c02281db03ba 0x1ec40cc8ccb0fc2 0xa9c22580b5015e 0x14742bf8cbb04f2) (w 0x1dac1b185210a3e 0x76c0eb87210746 0x2be1fe819f03ba 0x77402285731b15))) (q (q (w 0x55a0ccc1db03ae 0xa9422d419f87ce 0xe841ce857f1976 0x2bc27285210a3e) (w 0x36346c542a7880e 0x9e414a80450332 0x1ec47188cbb0d46 0x76c0eb81dd054e)) (q (w 0x2bc00d87510a3e 0x2bc1fd87ce815f 0xf74655819e815f 0x4c08540af815e) (w 0x3b7438541998012 0x21e4248087033f 0x55a0ebc2e70565 0x20d41d541db857a))))) (q (q (q (q (w 0x1140ab85730eda 0x310c24641dd907a 0x90c41e88a305b2 0x1dc19a81dd075e) (w 0xaf422e80f30216 0x77606a82e70a4e 0x17341218eeb0905 0x1964209847f17de)) (q (w 0x7245d381cf03a2 0x7740848649039a 0xe3423182e708e6 0x275c05c41d181aa) (w 0x1c4476380ef09c2 0x2e605780d5071a 0x19438585610029 0x64c0c780b90212))) (q (q (w 0x3541c6852703a2 0x5aa032c0af0036 0x21c424806109ba 0x6c056817f0006) (w 0x14402d816a8173 0x5fc28180b880a3 0x25f42a2800c8173 0x18405d816b1286)) (q (w 0x21240a184db0852 0x2e42708001010e 0x118c23a80ad00a2 0x6c0bf89d7180e) (w 0x4b205cc0af0006 0x145410c40b38166 0x37ac0aa8de70b22 0x23c31184db0166)))) (q (q (q (w 0x2bc2708b010002 0x2cc2ea888e8167 0x11d41cd89d70006 0x406a82e708c6) (w 0x2ce03284e11602 0x14540af815316dd 0x3408d821905d2 0x6e42ea853b0b3a)) (q (w 0x2bc311839b0036 0xbe428a847e8237 0x2d462a8de70287 0x10a405985e50236) (w 0x118c239847513ae 0x23c31180d505ce 0x1942708b010002 0x1740a182768167))) (q (q (w 0x404780b307be 0x194580862309c2 0x25da059c0d505ce 0x31242f38103140e) (w 0x2e400180f30d02 0xe6c60389d71602 0x2cc0eb846308e6 0x16c02b805d01aa)) (q (w 0x68474f405780ca 0x15c022896d00a2 0x301c58080b901e6 0x2cc0eb846308ea) (w 0x3a7a028c0d500ca 0x14441c8045167e 0x2e407980b303ae 0x14606a80651602)))))) (q (q (q (q (q (w 0x15e22481af0a11 0xac231839b1165 0x2002028c05101aa 0x105c3ae405b986e) (w 0x2e7417d405d8666 0x10a46518a5a80cb 0x2ce057802b0046 0x1efc05ac80f0f11)) (q (w 0x2e4197877c8173 0x2124059857d0bc2 0x309408c8279052a 0x2ce368802901e6) (w 0x52c74f817f00c9 0x1142318475073e 0x2bfc4eb8c07140e 0x301c50380b30002))) (q (q (w 0x275c231839b08e6 0xc109845d0066 0x35402880990222 0x14540b4406581e6) (w 0x4646f68291192e 0xf8c2178001184a 0x8c01580290006 0x2645038065015e)) (q (w 0x301c4eb80510222 0x354231839f05ce 0xa40c183008057 0x275c603802b00ae) (w 0x14406a81110132 0x146505855c8057 0x55a02bc18d0d6d 0x98c01940659dd6)))) (q (q (q (w 0x90c28a81a68167 0x2bc0808bf08173 0x44657c829881ab 0x52208cc0af0749) (w 0x2bc21c411b815e 0x526057840a8287 0x32008c0af0021 0x2bc003400d815e)) (q (w 0x52e0578b08800f 0x24c20a9c0af1645 0x2bc5f8415f815e 0x6860578d0c82d7) (w 0x18ea0d3c0af1a59 0x2bc69541af815e 0x74605784448373 0x2c7a0ebc0af0c8d))) (q (q (w 0x2bc64541dd815e 0xa9e05789fe8433 0x152140c0af0501 0x2bc4564055815e) (w 0xbe60578c9685cf 0x27b2180c0af1049 0x2bc345432f815e 0xdde0578e168667)) (q (w 0xf321cdc0af1e4d 0x2bc192439d815e 0xe860578450864b 0x13f21d1c0af0865) (w 0x2bc0f643a5815e 0xbbe05782ee83db 0x156a1e3c0af0cad 0x2bc70f43cd815e))))) (q (q (q (q (w 0x7be05781ee87ab 0x9fa137c0af04dd 0x2bc72d427f815e 0x2be05785fe87bb) (w 0xf7e00d8c0f03ed 0xf9e442801b0b49 0x303c45082ef08d5 0xa5442d801b0f2e)) (q (w 0x1f4c3e8856b07ce 0x2ce059874c87cf 0x100a1fdc5a902d9 0x1b3c154833d0686) (w 0x7640d380d2867b 0x2e605c816c87fb 0x1e446df8105069d 0xc3412d8270869f))) (q (q (w 0x2f7c06a425b808a 0x191206ac2950942 0x133450d4403852e 0xe141c188e28817) (w 0x105e2f987a88827 0xe0e1c283831459 0x104a1c2c56b0759 0xe0c3d443ad8c02)) (q (w 0xee62b283b88827 0x55a1c1c3830f29 0xfe41e444298b86 0x1e342b881c68793) (w 0xe0c3cd85cd1146 0x17341c243838486 0xfe41c1879e87f3 0x1e6c3c887a90be6)))) (q (q (q (w 0x187420987948707 0x105c076838287f3 0x1d7a1fcc3f90f36 0x159c1c143ad875a) (w 0xe0c2e487908827 0x10ce2b8879a882f 0x10cc1a786670e89 0x1e6a1a7c78d082e)) (q (w 0x2bfc3cf84130ad6 0xfe41d6834f09c2 0x70a1a7c3830af2 0x70e1cb83c50596) (w 0x11fa1c1c35b1bb9 0xb2410781411e1a 0x16dc08c43978822 0x8940d381c4875b))) (q (q (w 0x17ac0fb41a7845a 0x2ca415343c5904e 0xfe611485eb1816 0xbbe16182d105dd) (w 0x1b143748e291326 0x101c2b887530f3a 0xbba209c2950036 0x2e0c3d242ef852a)) (q (w 0x13842238cfd0b0e 0x1d2401e86de882f 0xbbc20b87630d7a 0x6c14a841304be) (w 0xf60d581b102fe 0x14cc4eb82d50231 0x49c39b85430bca 0x188c1238b0a85df)))))))) (q (q (q (q (q (q (w 0x142429c81dc8827 0x105e0fe84af0bd2 0x400b84af1dea 0x10e60bf88628867) (w 0x3bc35c81890d29 0x17cc29b878281df 0x62c02484418f16 0x19fa222c4e10b32)) (q (w 0xd8c06980530d2e 0x50c041806b15ce 0x129422286bb0d72 0x9e40ff896309de) (w 0x16640bf81d303aa 0x161a227c0ef09c2 0x5c0a1806b1352 0x18404d44518d76))) (q (q (w 0xf4405f80c1004e 0x135c0ee80390a72 0x11442f2850906aa 0x7f427080170d76) (w 0x114077844f088a 0x1c4421c817f03fa 0x3b6435d40278872 0x26e29b867e80c3)) (q (w 0xd8c44d8a431042 0x1ac0608ae710a2 0x166414780610286 0x13bc25284ab01de) (w 0x1c4400b84e103fa 0x1240bf81d303aa 0xf42035c0270872 0x2dac01c8539076a)))) (q (q (q (w 0x3bc03084d703ba 0x5c27081fd0a12 0x1c442f2835502fe 0x9e21c802700d6) (w 0x309412080870129 0xe60008c5504ea 0x1ddc060818f0029 0x105c0b28009001e)) (q (w 0x32c01c80170a12 0x81c09680f10256 0xdcc2f483550412 0x74c0ea85e51dea) (w 0xc0201cc02702fe 0xd404680bf018e 0x5fc2718555051e 0x12bc0008c470002))) (q (q (w 0x5fc01380390952 0x6742138212804f 0x41488c0e806b 0x7ac2868a188073) (w 0x188c62f82750bd6 0xe6000803903a6 0x138c01c841d0ab1 0xe600082910002)) (q (w 0xe601c84af1d2d 0x188c28a803503c9 0x6c0b74035804e 0x1ae7338d4080c3) (w 0x1f2c3dd80fb081d 0x9c33885f30966 0xd601a84e10072 0x21e4e987b318c9))))) (q (q (q (q (w 0x9c043803502ad 0x21e7338210806b 0xb2402282cf05fd 0xb643d6803307ee) (w 0x13840438027006a 0x5d43ec4035802e 0xf22043c5f30966 0x124c12540958c46)) (q (w 0x32e0138ea08183 0x11429a82911431 0x1e5c078c1d30ae6 0x32c2e887d102ae) (w 0x9c01a80c10be6 0x1eac07840cb8066 0x1f6436687f502ea 0xcc06085d10196))) (q (q (w 0x9e01a8039004e 0x80c2f1835504cd 0xb2c085825d0606 0xd427180770072) (w 0x66450c40c1804e 0xbf417f820303fe 0xe401381d30182 0x21140da40279d2e)) (q (w 0x20044fe84088073 0x186c30e80868183 0x32e3e5811309ca 0xffc39080710fb2) (w 0x17b40b480c1004e 0x290c33885790c36 0x6ea060c7cb01fa 0x119401387210516)))) (q (q (q (w 0x12441c3845d1002 0x290c33885790c36 0x3c665e80fd05d6 0x1eec07888090e7d) (w 0x142c06587d909c2 0x3063fa87cb0182 0xa042f584230075 0x32e0b4896711fe)) (q (w 0x20c20a84bd02f9 0x15cc3fa40f18c3a 0x1af451886de825b 0x41432f41658e92) (w 0x79647e87728377 0xa020ffc28b1201 0x188c27d835b06ba 0x8261458584840f))) (q (q (w 0x8620e5c1cb0f85 0x1ddc77383b90846 0x92e0e981d90c46 0x18c1dc842316f1) (w 0x101212ec2210c46 0x99e3118c15126a 0xa3e2f4820301a5 0x15d43da82670089)) (q (w 0xfe2167c37d080e 0x2a344ea8073025e 0xd8e1868c7c85fb 0xdce1e684ad03b9) (w 0x141c28184d50235 0xbf208dc1a506e6 0xd0431242fd8c0e 0x64c6ac85768683)))))) (q (q (q (q (q (w 0xe461a7839086e7 0x144a1a7c34f0c69 0x7cc0174397872e 0x7ce19082d8805f) (w 0x13fa1dac01b0c25 0x83c2d943b989c2 0xf3630383f88793 0x3b21e8c20f084d)) (q (w 0x170c1c343f98ad6 0x1c60ec8070870f 0x32a1eac3dd07a9 0x35ec5be40cb8c46) (w 0xffe4e981f287bb 0x1921b2c3650a29 0x17340ab40659b7e 0x2124439889e881f))) (q (q (w 0x105e6b28156882b 0x3b1a213c49f02ad 0x5fc60c889f0746 0x10e642181568747) (w 0x275a222c57901d9 0x36e1f883b101b6 0x10f42b183b3014d 0x11342198324814f)) (q (w 0x69c1ae835b0e42 0xbfc47784fb05e2 0xb243d584370822 0x1b343ec86ad072e) (w 0x62c0c980ad031e 0x69e00d878b02fe 0x1eea192c34306dd 0x1ab40bd80831b36)))) (q (q (q (w 0x278c07982030912 0x10dc20882ff03ea 0x6c3c582c90686 0x16417f4203808a) (w 0x16610182c90822 0x3cc17889830a25 0x69c02c82c905fe 0x69e20787ca80b3)) (q (w 0x162101c91502ad 0x20fa178c6710af2 0x1643ba87bb1d62 0x6c3c5818f013a) (w 0x1dd204ec8a30eb6 0x1b343c5818b0c96 0x16400d87ab078e 0x245469781568763))) (q (q (w 0xbc40d343b385e2 0x1ab41d889a70fea 0x27612182eb013a 0xeca0d3c83d02ad) (w 0x9e4138409d813a 0xec641e80aa85e3 0x6c1d9ce6710ad 0x10462708671107a)) (q (w 0xf8462289a70099 0xa4417c852901de 0x9dc13a8b8104f2 0x6c208804503e2) (w 0x330427080090006 0xbe64c98156809b 0x19c4270883d009a 0x7f40d2812a809b))))) (q (q (q (q (w 0xc0c41685b91296 0x37d408484af14b2 0x4ae02680050036 0x138400d83b30089) (w 0xf8641583b38ce2 0xb7c05d806712d9 0x2a6c38a8a5909de 0x1400d88b7189e)) (q (w 0x19e095804d12ba 0x19c00384f50069 0x13466080031812 0xf841d9802901e6) (w 0x173433f819c809b 0x136095804d05b2 0xb6402684e1102d 0xf42026c01b0ce2))) (q (q (w 0x169a033c5150ace 0xa421b80bb9cce 0x132014c4e1009a 0x399c2d380290b02) (w 0x19c026402989c2 0x19e52184e10f6a 0x43a044c0891701 0x19c60a882706fa)) (q (w 0x134014804503e2 0x20aa014c00309c2 0xa413040238046 0x19e62289a6809b) (w 0x792087c0771325 0x1adc3ba810f019e 0xbc413a410f85b2 0x19a095c1f10046)))) (q (q (q (w 0xc74400406780ee 0x4ac0338c450d9a 0x17242788157021e 0x9e4415810905b2) (w 0x7c4011882704ea 0x19c2938ee680cf 0x14001801b02ae 0x209c27882d90b92)) (q (w 0x3ba002c1f10046 0x42400d80051702 0x1340f880231056 0x132c2c684c0800b) (w 0xe442c582b9027a 0x18fc320864f069e 0x30c23680e10c7a 0x45c08a83bb0032))) (w 0xafc17a82d7031a 0x128c07c89410b5a 0x33 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123160269013145),(2,1058469619772547207),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,15101321425),(12,20106967008197409923056361667995861017),(13,1581239),(14,123155772538913),(15,128650981564526),(18,1116995523670302840),(19,136904164319346),(20,123710024900743),(21,14161666199),(23,490279268102026679348727185543),(25,1491030),(26,1121520017240039538),(28,136355146809454),(29,75566534713555744942579881),(30,75264303254141340390531183),(31,137454121009238),(33,999899731583770721),(34,1425454),(35,20272877118744098060168285864786772008),(36,704545),(39,136351656657006),(40,75566534713535949571850322),(41,12214255649),(42,6973711529761297465501),(43,837753100084658209),(44,102816619135090),(45,136354475245657),(46,105565599793213),(47,8191291231262745960587),(48,12953010286),(49,1126029113284747437),(50,8633733827916962152503),(53,113261577314415),(55,113257885909039),(56,74055377434543204695646322),(59,136903090692231),(60,6715317483540943650863),(62,119309226369046),(67,8264825959793124294743),(68,96218408689799),(69,1008920128266493985),(73,999912929817378960),(74,1099002568859394162),(75,15101075601),(76,12215058583),(77,5608359685396300832801),(78,123707340062834),(79,9224245841297908555949),(80,123707273224246),(81,8191349778607792300230),(82,1098993770350174322),(83,75566534695541897396961394),(84,8634085138928024019069),(85,12483215470),(86,12886179873),(87,68010268644552503817937049),(88,113811198910599),(89,1008906380277301344),(90,9150449853951027978262),(91,6862846396840845164654),(92,134154512908402),(93,13825368111),(96,1004370894879383577),(98,3691708066123833297627614183374865),(99,123158390112289),(100,129204361732262),(101,8670987650767372279922),(103,9150422813657874776121),(104,67078128984111),(105,136901748514982),(106,106114617417881),(107,67078128984143),(109,1126036808322687090),(110,100617059385513),(114,8117409665079062012051),(117,1008908581581832247),(118,67077927714919),(119,105563317993505),(120,553986189573873686),(123,12214755438),(127,136355213861037),(128,869290946961055897),(129,9150584960292863656033),(134,113262784274447),(136,1053900593431248928),(140,116561924391106),(141,8302034746099048358041),(142,9224214310602019102867),(143,1049461873043996824),(144,1013409983864447095),(145,1121520014421336178),(146,102816485367922),(147,136905640812658),(150,8322408495),(152,819738702783381591),(153,999920627204333703),(156,563017028597145629),(157,13825433678),(161,1121520016837673154),(163,113262180548635),(164,1013429226861772953),(165,1121515617918664857),(168,819723307741085722),(169,68010268680583500262817949),(170,932341891634405515),(171,8188248174),(172,9150517408498885935224),(173,136355146301555),(174,136903090577553),(175,116562259992770),(176,864791187973128240),(177,842273197689004205),(178,927841589266677838),(179,1126034062429536370),(180,1017936123883069554),(181,810744701695393960),(182,1126034061355532402),(183,12214812782),(185,123158188048417),(186,531485235679518745),(192,123157450194977),(193,1008928923218813073),(195,1053928081825996833),(202,864793393506025505),(203,292766414593564689),(204,13087473815),(205,1004408280489803840),(206,12483223584),(207,8265006116423945207841),(208,842273747646120104),(209,927847086824210465),(211,16643997806),(214,9224394457336832737455),(215,75263934301253165546471581),(218,15704440942),(220,842273747176325270),(221,63227824889911),(222,106114617548971),(225,619038331810635589948493840498),(226,873792345753075846),(227,8389574766),(228,124804368777350),(229,123155503693913),(230,873791246241448070),(231,873793445264703622),(232,100617394946216),(235,8228090128972100378763),(237,113811735363694),(238,1013431425616593053),(239,107214464712872),(240,37783433368469535524880410),(241,1126024165750882418),(244,8634089659020661194866),(246,8302030243050049241230),(247,74962034941794277763072168),(249,704571),(250,95668787273862),(251,100066833784966),(252,1058442131310518414),(253,6845898845),(254,1013432524591038578),(255,129204831510701),(257,128651182948470),(258,7600896292774574678048),(259,552179897323437446788677681266),(260,129756332155053),(261,4612203968122623287322),(263,16845856882),(264,136903157686318),(265,1491063),(266,8264798949741574537249),(267,1008911879848075288),(268,8670843511938991063182),(269,262473513392659557448776220682),(271,4219221571191198449120566513377422),(273,648585424470138896),(277,106113073422369),(279,837765199746654346),(280,16846266539),(281,134702188298408),(282,1053944578930204810),(283,1053944579064422538),(286,121510330515570),(288,1008928922346332303),(289,16846250098),(290,63229301415995),(292,134704402956403),(293,71032620015003685807317056),(294,7158178972145177116786),(296,136355885293748),(297,35738087784477),(299,36874451373274354178801679),(301,52592368623184947116711951),(302,129207582974125),(303,15101091918),(304,15772401778),(305,67077591982135),(307,581900131001112656965210071155),(311,810745251450986638),(312,35737886392352),(319,75263934305757315601023136),(320,1125998874433224818),(327,1121515067021910185),(332,53332488683552),(335,1008919576429928526),(336,123708011520153),(339,810744151738220686),(342,1013431975842234510),(343,616561847638080900204046508057),(345,14899699826),(346,1049405241550602296),(347,8265145753853265944609),(350,13893034107),(353,1058449279075877039),(354,105562780778529),(355,8302039239802601447538),(356,102816619585650),(357,100617327632498),(358,102816350888050),(359,8228090130068054859855),(360,136902218358953),(361,1117015865776078881),(362,117112149532786),(364,1523798),(365,7637731257222756966542),(366,864793390956265536),(371,1013431974969450649),(374,563017031416119388),(375,75263860437708529882013810),(377,563017030879117372),(379,1126013168285753455),(380,927843786007953466),(381,123155772473377),(382,8670811983986913894432),(384,954878033860771985),(387,614088989948030818806362538136),(388,128657961771119),(389,102266796171322),(392,563017031416119356),(399,1058452027854938254),(401,106664910250153),(402,103908211359776),(404,1013432523450327151),(405,53332488618016),(406,842269349196734606),(407,70729023460508926341406892),(408,56524034345510701504708722),(409,98967590600871),(410,113812004331655),(414,5071065437035718897287591499325472),(416,128657760141427),(420,100617461874802),(421,75263860491747876582695066),(422,1013423728632397984),(423,1751918947952836614),(424,819708464401399840),(426,136905641074802),(433,517949695235383321),(434,1022431476837646511),(435,621516630036106096921072386182),(438,35738154885145),(439,35738154893344),(440,563013732813996092),(441,4612122915424361209903),(442,8634085138927285821565),(443,1121523864255873177),(446,1859699),(448,792725903058739334),(449,9224214309501433757843),(450,68727396458599),(451,544983388365709337),(457,1099002568859426930),(458,1067421839351775292),(459,842273747042017394),(460,119309226369078),(461,842273747377684630),(462,557131657074687543473834500241),(464,98968060436655),(465,7637825850408325840929),(466,9187537016679472668866),(467,1116992773347090489),(469,68177640251439),(470,9187582042779671871669),(471,8634008573885799587975),(472,16644522094),(474,1008928924358934575),(475,12483223607),(476,123708951060619),(478,999912930286878854),(479,128653330300955),(481,896300448553795718),(482,8670811987841110884486),(483,1013423728632209553),(484,869297544567799922),(486,1058448728514576526),(487,128102769434758),(488,124257364795506),(490,9187491980682326179997),(491,128657893744736),(494,8633913992795529773191),(495,9187532497134846009478),(497,128656552321162),(498,819751900950118568),(499,1053965471060451424),(500,102265050628110),(501,1013430876330262673),(502,75263934238194521875161121),(504,136903694655602),(506,579423041406336397235490594913),(507,842273747377660018),(508,67077927690343),(509,1126015367509876850),(510,1121499123834855559),(511,7986438176),(512,1121520564580032626),(513,68010268644547004984459409),(514,75564763627949240576204915),(516,9224489053819258683506),(517,68725986967611),(519,67077592113239),(521,1058468521871646893),(522,122058676764705),(523,128651048697903),(524,130304208887976),(525,9150589477089650802855),(530,581899828732773283355606565039),(531,136347630067822),(532,67078330368087),(538,846779546565165170),(540,1116992771334193239),(541,1008889883777048600),(543,932347939418136715),(544,105558955384896),(545,1058467972115718283),(546,7718420583),(554,435807790716356108556700885127),(555,136353267253359),(556,137455598067826),(560,544999332425170969),(562,1121511768487010418),(563,71031550081329405268262944),(564,128656686399606),(568,113259899117592),(571,8670816494190054449266),(573,63229100089403),(577,7919747131),(581,111608819310621),(583,35667407252180525440483343),(586,873798942822842502),(591,16643973235),(601,10201554968),(603,974963),(604,8338932724650881523826),(609,9224218816400468443279),(616,73752813929218680074698866),(617,1103511113872875695),(621,824254950418817166),(623,1017936124017287282),(627,644071375254183978),(628,67078330368103),(630,9224430507025579278504),(632,12483256435),(634,837770147750289523),(636,9150404799259365212192),(637,58639839069354975934070898),(646,1126007121710071922),(647,7718420567),(650,1917155),(651,7600896275733016739865),(652,32947139636544433371283490),(653,75564800543959236167942259),(658,581899223236755724923204321394),(659,932345737978658880),(660,7158160958848662446218),(662,137455329632370),(664,9224430507025914781835),(667,67077122220111),(671,837753101896835104),(672,136904768397426),(675,124806046244943),(679,9223935049486869954619),(680,999890935692075105),(691,8188223598),(692,9150639003486109786144),(695,1116976278525599832),(699,4612181467718551560224),(700,1007731),(701,75564431329817193630375962),(704,102816619348082),(705,896300448218161286),(708,128656685875318),(713,8633778846317895147552),(714,129205704024239),(715,14564352155),(716,927847086555775009),(719,1121524962358108274),(720,75564763627946491931320435),(721,67078129016879),(723,942190),(726,544999333096251417),(727,136905037045961),(728,68725986951200),(730,581890458266250536891381235826),(733,7919788142),(734,136355885252788),(736,100063746351214),(741,12214788211),(745,684600475580104728),(746,100617059377291),(747,1116994972370542650),(748,927847084542836800),(749,4464643554371925901368),(750,114905475416096),(757,1058448728514699406),(763,15704481907),(766,15705071739),(775,4612235521360111829052),(791,549505682912428097),(796,14315123789751604543522),(802,8302034746648804327584),(804,824242854582894678),(806,1126029114627186893),(812,80273610948710),(814,128658431516880),(815,63227824889878),(816,8191178623677325320289),(817,563016480385064992),(818,9187473962985214705779),(820,9150639024932493320390),(821,1126034609567867050),(822,1116972981198831736),(823,1053922586415644778),(824,1523835),(826,123709555335328),(827,9039909001651069100186),(828,9187437903399454187670),(830,8670974130622171545768),(832,8191291231262410662027),(833,8228175697365288943727),(834,53331615760401),(838,68725987016736),(843,463901001410535438),(852,122609439457433),(856,684627416971264024),(857,1117021363536134254),(871,47832514355250),(872,1058448728514551943),(892,819735405792378934),(894,837749804301860922),(896,864771402066083904),(897,8634076139976448901318),(898,6752057803121543561239),(899,71637525718743957326094478),(900,98967590600790),(901,1008886590141939808),(902,111608148492375),(904,123158188458017),(905,37783433413509930180681787),(912,98967590600828),(916,102258272632858),(917,123155503693857),(918,9224389963631869943886),(919,67103057766491772606079118),(923,136904768463029),(933,8264961052936457420826),(946,67708073966028008858124441),(972,544988885588344857),(985,563015380202111008),(986,15705161839),(1009,58337017233056073467568161),(1019,123157785567328),(1026,8634076139426289926282),(1030,3959685142),(1032,136904030486741),(1034,123157785346075),(1036,12483084315),(1041,113809051148334),(1043,1058448728514674830),(1044,1116976278525190177),(1046,100617059246215),(1047,7158178974346951868550),(1048,47832715681824),(1049,436896996973305911),(1051,12282380311),(1053,991351),(1054,2031735),(1055,3959685134),(1056,53330676506638),(1057,136351656632407),(1058,16644489335),(1060,123158188392481),(1063,1117021364408639688),(1065,9187482954240879911051),(1066,15704383574),(1067,105561304514670),(1069,12953444512),(1070,8191291231262276444305),(1071,80273610948694),(1073,12953395360),(1075,119304729845782),(1076,1597563),(1077,8265006136216093720636),(1078,80273610948732),(1079,869296994744795292),(1084,1117015865373171770),(1085,869290946961080477),(1086,63228093325371),(1087,12214829175),(1088,1117015865104736310),(1093,941318849084186656),(1096,136351925067834),(1101,1058448728581857446),(1104,12953551023),(1105,16779059407),(1107,12953550894),(1111,12953321518),(1113,13423403142),(1116,15704998011),(1121,616562149795892952655014887568),(1123,927847088032440384),(1126,13825335382),(1129,123157584478241),(1132,932347939015483531),(1133,1121508470421790873),(1135,136355280978088),(1138,549502382296875067),(1143,102816619372691),(1145,563016481592795165),(1146,1053965469784858720),(1147,15033663581),(1148,1126029113016426669),(1149,1049438780548047018),(1152,1058445979802788013),(1155,517946946456313882),(1156,122059751022787),(1160,43432856993809),(1162,15704490095),(1166,53199193063047703353057306),(1169,1121499123834839212),(1171,1117021362260902056),(1172,932341891634348167),(1173,8264983604474263158880),(1174,106115355713692),(1178,1126029114626760843),(1179,1126029114626662539),(1180,7121294495597609738408),(1185,103915594293390),(1192,12282150963),(1196,136355281240264),(1197,32437740740630),(1198,12483518599),(1200,522480784532529207),(1202,123708951314630),(1203,1058470170803527855),(1204,123159127646304),(1206,102265050628118),(1211,1008908577555087382),(1216,1058448728380383377),(1217,10402136086),(1218,47830903504921),(1220,100617461899411),(1222,436896998114123801),(1225,113262180819002),(1227,1008908577555087385),(1233,6174621755),(1235,13825441903),(1237,111608819621914),(1238,999913480378728648),(1240,3959603214),(1247,6509797398),(1249,136904768757913),(1251,14832721979),(1252,8389279773),(1254,111611974123661),(1256,999913480378712203),(1258,47832447057946),(1259,14564352146),(1263,106114214789265),(1264,1067475719784079514),(1267,9039909001650465210507),(1269,106114617442449),(1272,122059683815566),(1274,100616656593031),(1275,106115422724249),(1281,563017027993165874),(1283,123709823844559),(1287,8191291231262545084610),(1291,100062068449334),(1293,6174687291),(1297,9596829722),(1298,47832715493401),(1301,52896887902249042893193350),(1304,3691225113),(1310,4462635249165255837419295248351370),(1311,16712106073),(1313,1917051),(1318,136905573965977),(1323,35738154827808),(1338,14564253847),(1341,122059683487883),(1351,8634089650225105354928),(1352,102266795638811),(1353,932341891634372743),(1356,1058448728716075162),(1358,68727194968093),(1359,563016480384614425),(1367,10133700634),(1368,66526292623385),(1370,563016481592844317),(1373,11677851727),(1378,9150512907648506642489),(1382,56523075042764573104979992),(1383,4612230989720387518496),(1386,37222846517228019213326997614924824720),(1390,85217990074400),(1392,1053965468308422745),(1395,544757697290793403921059741836),(1396,53332220059677),(1397,106115489857681),(1398,63227824889881),(1400,1818747),(1404,128649974784093),(1406,6899906537418346700947),(1407,15772401851),(1408,10201784459),(1411,9187433426190589100205),(1414,16711876809),(1419,136903694917813),(1428,1126002723327918234),(1436,999918428248203466),(1437,75566534713553545852207242),(1443,16711491673),(1444,1126034609567867034),(1446,8265010636517455102096),(1447,563016481593065532),(1450,128658431410379),(1451,8670969628123868012742),(1453,114362162716832),(1459,128655075172406),(1461,96218610016391),(1464,96218677125262),(1467,837769589873180694),(1468,96218878656654),(1470,8633913992795529773222),(1472,96218408689806),(1474,8634076139426088599690),(1475,8264979114614571327520),(1481,53332152868893),(1493,68727597850734),(1506,1053964372488560782),(1510,15637995654),(1514,123155504037921),(1517,43433863675926),(1519,106115020071065),(1523,7084369427269700509728),(1527,837768498281513018),(1536,128658431148204),(1537,1004405533187612826),(1543,136904902574249),(1545,1008908581582118970),(1546,8670987641421523443850),(1547,4612235520810355974170),(1548,123158188490785),(1550,106115422920864),(1552,14832705692),(1553,8560131520100318937254),(1556,129758144315562),(1557,1126029114626924717),(1560,83571206004825),(1564,864793391291850816),(1566,1013423729169260689),(1569,136354475475033),(1570,562985691509030944),(1571,106114617516192),(1576,837753100084912186),(1579,702645111263797276),(1584,70428120279262218010345606),(1590,11677851755),(1591,53330273755153),(1596,7969808679346547925128),(1597,927841582420713487),(1602,9150634491642830332052),(1603,123159866613912),(1606,68723436568605),(1608,4612235521359776063548),(1616,8634013077484957196454),(1617,130305752514731),(1618,128655343607866),(1620,128653330341916),(1622,96768768458791),(1634,67103057766469778748882970),(1640,837755299107913761),(1642,1058467972115472523),(1645,66528306159702),(1646,584378731125893080478945517743),(1649,85772310077578),(1657,1004405533523132563),(1662,8707795544681603104920),(1676,1013429227063165089),(1680,837722862910914592),(1681,6899906541816393212058),(1682,106114214764689),(1689,544998782669103126),(1695,128655746261056),(1696,11879653422),(1703,810742502202212376),(1704,1053941280395296874),(1705,100617059377302),(1707,9224218816400804126867),(1708,4612185953724113739808),(1710,927840490828922958),(1714,15704383535),(1721,4243142982560129671193),(1723,1008905284121591904),(1727,129756265054353),(1729,12215058455),(1730,1008919579114192929),(1733,98967590600806),(1736,85771571437601),(1738,62870636662092568835793031),(1749,74054934573054055740252334),(1753,15033393248),(1756,123157517099104),(1759,974903),(1764,25840670949393),(1766,9597050912),(1773,837770148085809267),(1779,1058442681200550027),(1780,9224430507023834407051),(1783,932345739992227975),(1785,797205857883873312),(1786,136905574064281),(1787,562985691509096480),(1790,127558450012336),(1791,563013179702468663),(1792,4612230989720387510304),(1794,12953264273),(1814,11677851734),(1816,127557241938065),(1817,873798944836411561),(1820,100062403944471),(1821,4612231017210392879163),(1822,9664684048),(1823,1121512868468334737),(1841,581900129672843494267743715462),(1842,136347495702621),(1843,13825335343),(1850,873798944970449034),(1851,4612231018861271253048),(1855,8264843959895968981024),(1858,6509797390),(1867,16711876777),(1868,12483264539),(1873,12214788183),(1879,391856601981902880),(1881,619026846056118565188234576006),(1882,106114483224733),(1884,1053947873035296801),(1887,4612235520810355974203),(1888,1053965470992777249),(1895,837749804301860987),(1896,5792966772361025167496),(1901,105559962165281),(1903,864793391291703329),(1904,8707800020237240721440),(1907,113262583472192),(1909,1053922586415644783),(1910,67706967116343191293632608),(1911,136352327721024),(1914,1121515067424448672),(1917,927847086018904097),(1926,1022419930287661190),(1929,837748700830187535),(1942,12953460782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577878 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8a011c34f0c71 0x2f540bf8eb510c6 0x112026cd9109ca 0x13442440678ae6) (w 0x434132404d89ca 0x3862b6825e8187 0x16ea084cb3b046d 0x19642e380450ae6)) (q (w 0x90c1078236821b 0x79c2b980c2821f 0x83420380450df2 0xe2c08781090662) (w 0x196408681c9038a 0x217c0ba86b08187 0x139c4f841158d52 0x42419886f9041a))) (q (q (w 0x4340e4838b021e 0x30c3c780450cb2 0x4543854117838a 0x30c3c7811709c2) (w 0x42419886f90b9e 0x1142b9810d021e 0x19640e2838b0392 0x77c01384588187)) (q (w 0x173405b8623043a 0x78c0b3885f05c2 0x19641c681c90c46 0x217a05bc0c3038a) (w 0x1bf424181098b9a 0x2dc159810d8cb2 0x14344208526816f 0x3bac11486fd0486)))) (q (q (q (w 0x2dc4b2870b0186 0x7141c4838b0f1e 0x11640138232821f 0x1cc21781e302ce) (w 0x3bac1218221021e 0xe241c681c9016e 0x7143c780c30716 0x187475f885e816f)) (q (w 0x8a437e89650e16 0xe2c1c48eeb10da 0x2dc06181c50f1e 0x196422280b6821f) (w 0x15c422240b7821e 0x196406b80b6821f 0x3b3c2ca85fc816f 0x4240e280c3016e))) (q (q (w 0x18c02240b78cb2 0x4262e381c68187 0x269a08ac6231bd1 0x91c19f4117899a) (w 0xde2095c623047e 0x1d7209ec9070686 0xd641614167827e 0x1c0068214838b)) (q (w 0x7264488156800f 0x1fda0efcdbf02ad 0x34402241e39dbe 0x540c7870083cb) (w 0x79e1aa80b8802b 0x1e220f8c08d0089 0x43c0b9420d9052 0x1a5c022410f9b0a))))) (q (q (q (q (w 0xa5c022420f80e6 0x88619a83ae842b 0xd7c1b089df1aa1 0x2baa119ceb902fe) (w 0x13475c823302fe 0x4460888187830e 0x164a119c8310edd 0x1d543e2818713ee)) (q (w 0x1f140c382330036 0x4420c3c01b0eaa 0x4460c384e515c2 0x188c14e82a30501) (w 0x8ce19586c0830f 0x20ba11bcc310d81 0x3acc6d5423f90a6 0x300a132c62305ca))) (q (q (w 0x3a5c6a781d7159a 0x17944e486af04ca 0x1dc50d8c51047e 0x133435d8c430926) (w 0x1afc22f82370d82 0x28fc62141d789c6 0x4ac4f08584853b 0x19dc1198d4f0862)) (q (w 0x2034628812f053a 0x13340bb81370d5e 0x75c6c182370d82 0x2b541a18c908467) (w 0x1ae40e98c4302ba 0x12041cf85a909c6 0xa7433b824908fa 0x5dc09781370d5e)))) (q (q (q (w 0x360c4068c510966 0x75c3608237099a 0x310c11982d10466 0x8ac10b41d78d76) (w 0x75e36081d7042f 0x15dc119c7b3038d 0x8de11b86c10d7e 0x15cc124c28b0089)) (q (w 0x310c0af81cb160e 0x1aec14ec5e506aa 0x8dc1f8828109c6 0x310c01386230926) (w 0x75e360821703ae 0xff415d82650bc9 0x99610e8044846f 0xca10bc2170d81))) (q (q (w 0xa8e3c982d9046e 0xdfc6bb8293055d 0x745ea82b71dea 0x315c1a9857a855f) (w 0x188c2718077040e 0x4bc00d877b0f26 0xa3c1f887091806 0x30c416c80330592)) (q (w 0x75c24d84931886 0x75a15fc5a70573 0x1ef2161c2bf132e 0xb0c3ec83210f66) (w 0xafc3ec81c7057e 0xb464c18c028587 0x234c16bc26300a5 0xafc3de87d90be6)))))) (q (q (q (q (q (w 0xadc6bb42bf8586 0x13b442a42c39dea 0xcec4a1842306fa 0x1c244668623043a) (w 0x1dc11f8e2d05b2 0x1e4c151828f119a 0x124c24d803305b2 0xa8e15f81d71886)) (q (w 0xdf4586864d0231 0x188c58b896907ae 0x1e5c15f8c430926 0x3ec388880c85c3) (w 0x20340bf82ae85cb 0x3ec621849305ca 0xabe15187bd03ae 0x1c446bb823f05a1))) (q (q (w 0x6c14782e100ee 0x138c3cb8c430926 0x1d9c3de81d701f6 0xd2a168c2a3055e) (w 0x124c51886e31306 0x1ef40eb80fb1886 0xb443a682af0ece 0x89447a41d78546)) (q (w 0xd5c43542e1843a 0x188c170851b0686 0x35dc5a38c4285c3 0xabc3b382d105c2) (w 0x75e0eb82a3057e 0x1c4400e8c1d0585 0xabc3b381d702fe 0x75e62184930546)))) (q (q (q (w 0xafc14f85710395 0x124c1f88c42853f 0x4bc4c242a383ae 0xafc3cb829c855f) (w 0xa8c14082b90926 0x75c62180270c46 0x127c2dd41d7853e 0x115c24e8470853b)) (q (w 0xa7e0eb84e1119a 0xa72151c49d08ad 0x1384466429f853e 0x188c5a485e48573) (w 0x169c15c81d6857f 0x138451289928587 0xaec0cc82fe85a3 0x1120ccc493046e))) (q (q (w 0x1cb211bc5750652 0x1a0c11b82bb86fa 0x188c168828f0332 0xa7c0eb84e10926) (w 0x17920ccc2c30b4e 0x399c022428f89a6 0xb963da828f05c3 0xb0c0cc82cf05a1)) (q (w 0x1a0a0ccc1d70b4e 0xb940cc8e970576 0x169c161862305a2 0x124c0eb84e1053e) (w 0x75c27085a708e2 0x62c3328ee68333 0x142402484e10546 0x124c00b819902fe))))) (q (q (q (q (w 0x169c23881d70b4e 0xc920ccc1d709c2 0x7f43bd84fb063a 0x1f2416c801b0052) (w 0x188c0cc84590066 0x20342eb429f83ae 0x127411988008547 0xa7c07d82a30642)) (q (w 0xa410381fc8467 0xcc16c87930036 0x1ec5158692853f 0x2f6c0bd804500e6) (w 0xa4279819d0906 0x188c24983f10502 0x1ee0eb8199006a 0x6742418f1302f5))) (q (q (w 0x124c03d85090352 0x75c00d81fd002e 0x138428b807b8332 0x8cc01a829f01f6) (w 0x1d02151c1d70332 0x17445bb42bb84c6 0xd414f82bb0906 0xa7c07d82a30ce2)) (q (w 0x8cc0eb8199006a 0xa047868c028547 0xfc416483d103fa 0xd4311801b0052) (w 0xd4751829e8577 0x3043ad42c38576 0xb3e0ab80c18be6 0xa8c168c2bb0586)))) (q (q (q (w 0x6640eb84930466 0xa8e21486ca8467 0xb9611984b30d7e 0x1744243807b0d69) (w 0x138411986bd0d7e 0x1adc24182e503ae 0xb0c0ab407b8466 0x8cc25982e500f6)) (q (w 0x1ee0cc81d70926 0x11403183f10501 0x115c01a8e670f6a 0x23342498623093a) (w 0x75c270847109c2 0x6c21c42338332 0x1274400820d0be6 0x836119807b0092))) (q (q (w 0x1d740ab84851435 0x142426380490036 0x75c249801702fe 0x8cc03d818b0ce2) (w 0x8cc03d804905ae 0x174416742c38ce2 0x83416182bb00a6 0x12424981d70332)) (q (w 0x122106c23300f6 0x12cc119807b0546 0x286c35b42a3841a 0x174424280530576) (w 0x142426380490332 0x5c119807b02fe 0xa8c0eb820d0926 0x8cc10684b302ae))))))) (q (q (q (q (q (q (w 0x1f24317877a80f7 0xc7466d85da8333 0x1f243de801b0ef6 0x1ec2b741d7893e) (w 0x8ce03d865e841b 0x3ec03d865f03ad 0x620ebc07b03ae 0x34ca151c71f0fd6)) (q (w 0x8340eb80331b06 0xaf441d819883af 0x6663e4801b09c6 0x3ec00d85c30169) (w 0x138c15e81570332 0xc843d98058841b 0x138c15e820d02ae 0x2d202cc19903ae))) (q (q (w 0x29205ac0fb0036 0xd0c307802b0b52 0x13ec4008e650b02 0x26fc37780b5066a) (w 0x1e9c3e484e301f6 0x2a7c3ba40b58c3a 0x3ec16c4199901a 0x75c02c80b50332)) (q (w 0x16a422e80a48333 0x4dc2ed84c1014b 0xd0c3cc420d899e 0xc7410686e109f6) (w 0xf441c7801b0ef6 0x2ac40528460841b 0xcd410680a5863a 0x83630e861f09c6)))) (q (q (q (w 0x1141cb82291a7d 0x66410683b50336 0x75c02c80b50036 0x2944cb805980f6) (w 0x1df43eb87bd03ae 0x6c388801b00b2 0xcc42180aa80b3 0x1dcc07e880c816b)) (q (w 0x620ccc0330eb2 0x1da4075820d829a 0x3ae40687410df6 0x360c075831316ed) (w 0x16401988430332 0xcc421817481d7 0x964022417580b2 0x1d6427c846705ea))) (q (q (w 0x1d6a0ccc3a70f4e 0x1c3c00c4259953e 0x1142b989bf0fb6 0x16b422e83fa8033) (w 0x96436782a9131a 0x75c3118d830332 0xe9c07580331086 0xe20ccc17500b2)) (q (w 0x32b215dc19900b2 0x9427c82f504f2 0x210c3ac87f918da 0x966c183a70066) (w 0x3ac0cc82bb04b2 0x133c151425980b2 0x260c19e42a3899a 0x188c6c1802504b2))))) (q (q (q (q (w 0x1641d380eb0066 0x2002012c2bb0332 0x1ec1a841998d1a 0x8340cd425980b2) (w 0x66e18986ff0efe 0x16d41468f0d1699 0xf24048808d0502 0x8a40cd831f013e)) (q (w 0x642ca843f0196 0x3f4190862309c6 0x66412c83130066 0xcc42181d700f6) (w 0x5d401280eb00b2 0x1d6c0548c6c8033 0x200204fc7430eaa 0x1e243fc8c6d0152))) (q (q (w 0xc4c15182988153 0x1ec00c809f0152 0xc8402c80331086 0x660ba802501d6) (w 0xa5404681c5036d 0x96022831f10b6 0x3f424684bb13a9 0x1d3407e8976813f)) (q (w 0x119c02240a98066 0x3ae3cb87d10ae6 0x1df43e885730049 0x210c0ab896901d6) (w 0x2b7419e40258066 0x9447a83e70efa 0xc4c04f81570152 0x188c00c87d70e9a)))) (q (q (q (w 0x164019884300f6 0x961e680448033 0x22ba04fc18d0031 0x5fc38887d10ae6) (w 0x6404f8db302ae 0x6602c80331086 0x1663e582b91755 0x1f2c2f988cd034d)) (q (w 0x6432f809f89c2 0x6404f80fb00f6 0x1fcc2f985368153 0x1de2075c8010f72) (w 0x30429b41758882 0x63627087490ea6 0x6c0ba80a50155 0x123c0a3419989c2))) (q (q (w 0x664052898502f6 0x1ec0c6801b02ea 0x20f407580fb09c2 0x6404f84e10152) (w 0x174417582ce814b 0x51c20683868153 0x1144c2817b05fa 0x3f427080a91cce)) (q (w 0x138404f80a501d6 0x62c3c5409f8032 0x166404d8174814b 0x29605285f30137) (w 0x138404f80490036 0x30404d40a98032 0x22ba04dc04909c2 0x30407ec1571cce)))))) (q (q (q (q (q (w 0x5fc41e80a90136 0x26e00c84e1013e 0xfc0f48547072d 0x1eb43e2801b00b2) (w 0x188c01987c905b2 0x1384075403f89c2 0x16600c809b007e 0x138452187b50851)) (q (w 0x26c00c803f00b2 0xfe03d85d28033 0x1ae4360843b0032 0x14dc36240598032) (w 0x138425986bd0137 0x16600c86bf00b2 0x26e259809b0d7d 0x1ec098409f8032))) (q (q (w 0x6402c801b0d7e 0xd642a786b68153 0x5fc5ea8aeb0686 0x2e4c35780a90d1a) (w 0x27c35e84e10d82 0x16400d86b50d9a 0x6435f807b0c46 0x1dc10386e08033)) (q (w 0xa7c3de84e3137e 0xb640198019004e 0xb6416488370f26 0x36a02cc5a70066) (w 0x2a600c809f8c46 0x300a06dc35502bd 0x188c0548281055e 0xb2400c802700b2)))) (q (q (q (w 0x1eca075c5a7033a 0x17443a6887f0aee 0x51e05081fc8263 0x169c2e880eb0262) (w 0x4c605580eb80b2 0xafc237811f0bc5 0x2ac2328985025e 0x275a08fc019024e)) (q (w 0x119427784f701ca 0x47c0fe80ab05a2 0x3ac02c85a70032 0x21c075815681cb) (w 0x55a02cc0eb00b2 0x2b9c036814310d2 0xb1c27784f7094a 0x1640fe813105a2))) (q (q (w 0x188c01380e50502 0x16607585a70032 0x1b603d8aed05b1 0x187c0228205118d) (w 0x39612e8ca4810f 0x392075c25d07ad 0x188c04f8281144a 0x47e16c8019004e)) (q (w 0x1f443b683730755 0x47c02283b50ae6 0x21a08fc2d90c3e 0x47c270813185ee) (w 0x1b4013809f0502 0x1b602c80190c46 0x3ec4068d210ecd 0x37da08fc07b05b2))))) (q (q (q (q (w 0x3b9c4d38993061a 0x2bb408f84e1028e 0x1ec02c82d900da 0x188c08e810a80db) (w 0x14c4679885e8217 0x1f0c2b980450452 0x47603b862310aa 0x47e06981eb03a1)) (q (w 0x6403d8aed0239 0x1b402c837d09c6 0x305458082fe823b 0xdf43da8e67008a) (w 0x5d627080191246 0x42c3c7823f05fd 0x13840148175046e 0x1b402c8019023a))) (q (q (w 0x47617e83988217 0x5d66c182330065 0x17ac153410b8216 0x3aa0c6c9670846) (w 0xa04103824b1cfe 0x27c03b838f0a2a 0x9c03d862307a2 0xa3a075c4e30032)) (q (w 0x100428a8a990b2e 0xf920ccc12508ca 0x664140821d0516 0x1b402c862301d6) (w 0x3ae00c810b004e 0x2a43a9825b02f5 0x1142b987c301f6 0x107c04c802e8153)))) (q (q (q (w 0x11dc29280410846 0x8944c085af1852 0x2a414085650826 0x1e0c07d89bf0dd2) (w 0x15cc3e1879d0fa2 0x138c07580451aca 0x9c03680590c46 0xa02017c0190216)) (q (w 0x399c022819900c6 0x9c01784e10f6a 0x64311806d0216 0x1ac719402f80b2) (w 0x1143da825d1aba 0xba020c78f1cce 0x138405240598e22 0xbe017804900b2))) (q (q (w 0xbc00d80c100c2 0x1ae08887d280b3 0x5d2036cb790089 0x240204cc02f0036) (w 0x31bc3b640a5850e 0x1142b987d10d4a 0xde44508465054a 0xf2c25a82ef08de)) (q (w 0x49c2a08c870a5a 0x2a600c862307e2 0x6c48083751229 0x1a343e840c18536) (w 0x3040228573025a 0x164054828100f6 0x640138623005e 0xf442d407b8132)))))))) (q (q (q (q (q (q (q (w 0x641848e67008a 0x1ec2708059005e 0xadc6928eec807b 0xbc115801d17aa) (w 0x29200ec03d02fe 0x25c11140598036 0xdec338835f02ca 0x14c2e8817f183a)) (q (w 0xbc00d81890066 0x1ee01e801d09c2 0x1ec04bcb5b0501 0x26400e8017006a) (w 0x188c017803d02fe 0xfc36040198032 0x7600c82170032 0x74270809b0d79))) (q (q (w 0x19241cd40198032 0x1d0200ec01905b2 0xbe01988790376 0x250a01ac1bb03e5) (w 0x1d3201ec8f90846 0x260c15f403f9062 0xd741df817680f7 0x1ec6a8821d0a36)) (q (w 0x5041c140998c46 0x2dc420d87068137 0xa5c22581831afe 0x29600c8001011a) (w 0x376a00ec01d0065 0x5aa054cbef03d6 0x30600c85290646 0xddc2f285330759)))) (q (q (q (w 0x236c0a58bef01d7 0x5aa07dc0190ec2 0x446d814b01d6 0x21e469040eb8032) (w 0x1d8429480a88217 0x262439040a98032 0x20b427a801910da 0x102c05441118032)) (q (w 0x35da054c01d08be 0x2a43cb852909ea 0x30ac27185310222 0x188c00c800106fa) (w 0x44641888808153 0x4fc01a8a170981 0xbc22f81110af2 0x138c2988c2b003a))) (q (q (w 0x64000862306fa 0x4fc0a8402f8152 0x30ac00e845f0816 0x188c1be84e30a62) (w 0x157201ac0190002 0x24009838b016e 0x14a40c641118c46 0x138c29881110152)) (q (w 0x64000837d1856 0xd407d40a98c46 0x30ac271864d005e 0x188c00c800106fa) (w 0x30ac00e8b870152 0x188c1be84e30a62 0xbe05480190002 0x84074811d0251))))) (q (q (q (q (w 0xf1441385a10da2 0x8a44b3818d0846 0x30ac00e80a9005e 0x6400084e30a62) (w 0x162200ec37d0c46 0x7ec260402f896e 0xb6422f876d027e 0x742fb8566806b)) (q (w 0x117c57c8a1a8153 0xd4054856b194a 0xd616c801d0bee 0xb6401a83d70a1d) (w 0x17dc0174035803a 0x3ee42a8156805f 0x476336822702b1 0x47c4f380b70cd5))) (q (q (w 0x126408e8e970bca 0xe6c08386230926 0xe6c079865f0032 0x17dc01780fb0442) (w 0x47600c8001096e 0x4bc6ab8c1710d9 0x10742c289e1049e 0xa2c10e88d904e6)) (q (w 0xbc11080fb023a 0x12dc00c80010c46 0xf5c0ab402f8bee 0x17dc25b8035005e) (w 0x15ac3fc402f803a 0x15ac3aa40fb8fe6 0x58a08ece39020a 0x1ec6c5411f8516)))) (q (q (q (w 0x3ec74b80990ad6 0x408f84930932 0x4741eb80350032 0xbc01980a9003a) (w 0xcc054811d0cbe 0x8d200ec01d005e 0x112c16d821f0016 0x292005c01916e2)) (q (w 0x188c326829701d6 0x64000808d03f2 0x31c2b88d85005f 0xdf42d3804d1db6) (w 0x15ac0b94035803a 0x7401a8eb90b4e 0xf5c0178968806b 0xd43cb88490b4e))) (q (q (w 0x2a62017c37d003a 0x305401d81a1126a 0x30201ac4e10c46 0xba01dc297022a) (w 0x14a203dc5a70572 0x295c13c81150222 0x264c27a83470cfa 0x269c1be8019006a)) (q (w 0x399c02280631dce 0x13842d387b50c46 0x28436a4035805e 0xd1c47989070133) (w 0x27244b080988153 0x2a422b8df50b52 0xd41338993027e 0x1ed44d38ee7008a)))))) (q (q (q (q (q (w 0x6422f837d1cce 0x1ec2d3802f09c2 0x1e7401d86a4806b 0x1e3c01d8efa80f7) (w 0x63c031807b0ae2 0x399c3da8ee7008a 0xbc270862306fa 0x264a01dc0350b4e)) (q (w 0x3b9c02282671bfe 0xdf473387b5134e 0x14c2d3802f09c2 0x1a017c0350076) (w 0xbec08080078022 0x640bf8c470302 0x216a01ac17f13d6 0x249a01dc0190362))) (q (q (w 0x7641ee8b7d07be 0x64000829503aa 0x1d940de816a80f7 0x6400082950036) (w 0x6401a80008133 0xba00ec02f003a 0x11201ac01d0076 0xcc2e4803500de)) (q (w 0x15e4270802f0036 0x41c05b401d803a 0x354c4fa85d501ba 0xb2c0e7402f8032) (w 0xebc22c81550812 0xa0412e828b0a2a 0xd600e8623005e 0x1d9a037c1ff1949)))) (q (q (q (w 0x3cc40680b78216 0x401a801d0692 0x103a01ac4e30032 0xb64000876d01ca) (w 0x9c1408019057a 0x39600e809f0c46 0xd4072819d0905 0xb2c77540e589c6)) (q (w 0xa2c28a81550972 0x39400e801904ba 0x1dc013809f0502 0x640008623006a) (w 0x220201ac01d09c6 0x1a340a840e59066 0x2f9c09f82d901ca 0x2dc16c803f05b2))) (q (q (w 0x124c690403f806a 0x1dd205bc01d07e2 0x2dc140806f038e 0x174400e80270c46) (w 0x43b382d90e82 0x27540b0406f8032 0x59c6228e98816f 0x57c2c28279016e)) (q (w 0x52c04a85150ac6 0x641f881270952 0x74311850d05b2 0x36c268406f80de) (w 0x240420c85150412 0x64000828b0eca 0x2de311801d0a1a 0xa0206dc2891201))))) (q (q (q (q (w 0xfc013806f016e 0x742718623006a 0x14540e18300806b 0x294005403f817a) (w 0x5fc27180190002 0x212412080c7015a 0xd92005c0350032 0x12a404a8301052e)) (q (w 0x6404f83f1024e 0xfc0fb406f803a 0x115403481f902aa 0x1bc137828104ea) (w 0x31c120800b004e 0xd40bf80ad1092 0x138c00c80010c46 0x152426f400b803a))) (q (q (w 0x228403d876511be 0x64000801d052a 0xd600581d50036 0x406a892d0131) (w 0xd601a800b0032 0xbbc26f843d06c9 0x9c14a88a10132 0x2c00d850d006a)) (q (w 0x400e862309c6 0x275c1f8400b8032 0x7431184650136 0x5140dc843e806b) (w 0x2a640b680d90056 0x5a4092851509a6 0x7431181d503b2 0x10d401e85148057)))) (q (q (q (w 0x87400e862307a2 0x91c6ab8144807b 0xf421f83e50256 0x743118281043a) (w 0x741fb403f8056 0x17ac1b584c280d3 0xac31185150452 0x732037c03f03a6)) (q (w 0x102203dceeb0d66 0x2a4c03d8099859a 0x1a421f86230522 0xfc037801d0196) (w 0x6400084e30056 0xfc271406f8016 0xfe00580190002 0x1be00e806f004e))) (q (q (w 0x5a4092835b0359 0x47a04dc01d0c46 0x26c3118281007a 0x64000800b00de) (w 0x16d201ec01d09c6 0x17ac048809f9e1a 0x1ea052c38f0a2a 0x29406580270162)) (q (w 0x138c01e8069087e 0x400e800b00de 0x10fc05280990032 0x138c01e802700d2) (w 0x1bc04d801d0c46 0xf600c80010016 0x4a2034c9f70031 0x33410080b904a2))))))) (q (q (q (q (q (q (w 0x2a6444d8ce301b2 0x73412684090a2a 0x9c14684591526 0x138c21f803f0056) (w 0x1a400d801d0c46 0x64000800b007a 0xa5c6f380c08003 0x17d406b400b81fe)) (q (w 0xf629b81728057 0x2aa01fc263028d 0x37cc2c34069833a 0x18c33e80e9190a) (w 0x3b9c4c989a7005e 0x694270801700d2 0x188c000801903fa 0x21c42b402f803a))) (q (q (w 0x67433884e1005e 0x1384234402f8002 0xbe0178001033a 0x38044d34063816a) (w 0x18c773899308ae 0x138400e802f028e 0x4c4034402f8002 0x64091828109c2)) (q (w 0x7401780270c46 0x284437402f8002 0x6c16c85d10242 0x18e00080190362) (w 0x4270803b05c1 0xbc03181570077 0x8b473a402f8ce2 0xb241cb838f0a2a)))) (q (q (q (w 0x18e00e801907a2 0x401781fd02de 0xa44140406f803a 0x74311811f06ca) (w 0x290a03dc001002e 0x51c019806f05fa 0x7400081fd00c6 0x3abc09d4087805e)) (q (w 0x51c01984e100de 0x7400081fd00c6 0x1be0438045005e 0x7431182a1012d) (w 0x400c81b1002e 0x1bc0d88087983a 0x1be01780010032 0x32c03dc09b00f5))) (q (q (w 0x18c73387b5008a 0x74037803b03fa 0xbe017800109c2 0x52400b856312b1) (w 0x12b400e862308b2 0xe4a037c0190002 0x400e84d50b7a 0x14241288094812f)) (q (w 0x157c1764095812e 0x9c1408209013a 0x131c00e81230c46 0x5fc00b84af0a12) (w 0x646fa85a9005e 0x25e1d886710002 0x1242e689b10ed9 0xc0c0798157005e))))) (q (q (q (q (w 0x25c02281f50106 0xa400e80270ce2 0x772014c3b10002 0x270c014878f0a66) (w 0x142400e81fd09c2 0x5c00c83b1095e 0x5bc017817f0002 0x2c35240298ce2)) (q (w 0x11477387b5031e 0xa401785750ae2 0x188c000845909c2 0x2c0224083803a) (w 0x20c77d8e670f6a 0xa4017862308b2 0x2e00084e1003a 0x1043da825d1575))) (q (q (w 0x2c01381230d06 0x138400e80290032 0x16a473b400b8002 0x161c1b2852f0726) (w 0x1a94020c509052e 0x269c0c7830f00de 0x15c40228ee70f6a 0xbc0bf80170aea)) (q (w 0x115c00581470c3e 0x401484e1003a 0x11403780408107 0x2b1477d8e670f6a) (w 0x5c22b80830f76 0xa430f802f02fe 0x74005800109c2 0x399c06187b48017)))) (q (q (q (w 0x2c01381230d06 0x7400c86230052 0xfa005c00109c2 0x740fe800b00c6) (w 0xa601780490002 0x38f42f9818f0f15 0x27a014c02f0052 0xa042f58b6b010a)) (q (w 0x18c065802901b6 0x7f404d862308b2 0xa6005801d0002 0x26c01485150129) (w 0x7f4017817f002e 0xa6005801d0002 0xb141d480f102ad 0x18c0a381050ba2))) (q (q (w 0x400e81fd0016 0xa0201fc02f0092 0x643118187073a 0xbc0bf8001003a) (w 0x14240ee803718f2 0x5c00c806f1302 0x422c802f02fe 0x2c020c01d0c46)) (q (w 0xfc000801d03fa 0x252014c029008a 0x400b801d02d2 0x3bea01fc02f02fe) (w 0xfc28a80290082 0x40fe802f09c2 0x37d2014c00b003a 0x9c311828100e2)))))) (q (q (q (q (q (w 0x740fe800b006a 0x6d400080190052 0x12403181470ba2 0x400581fd005e) (w 0x1ec01f4029803a 0xfe2ba804500c6 0x9c01a811f0d05 0x18c2ba8045007e)) (q (w 0xfe00084e1003a 0x10602083090001 0x1a0c0c384d5160d 0x12bc01380350a12) (w 0xfc3c78efb0082 0x5c00c800b0052 0x7f4017817f09c2 0x2aa000c01d0002))) (q (q (w 0x6c02985d10076 0x2e01780490002 0x4017817f010d 0x2e13080018016) (w 0x1240f1842905a5 0x6608282d8802f 0x331200ec4990e95 0x1cc44580278002)) (q (w 0x740dd874d107e 0x54200ec45f027e 0x2f9c09f801d0152 0x28c381401d85b2) (w 0x112c04940298002 0x3b82017c0011212 0xd62d58347072a 0x1e3c6c282e70345)))) (q (q (q (w 0x5f201dc0010b32 0x2c45c403f80e6 0x18e00086248083 0x5fc08d83eb01dd) (w 0x329400f406f8002 0x41fa40718ee6 0x20e000885c80f7 0x269c1a38b4f08ad)) (q (w 0xa744b481171326 0x311413c891c810b 0x4fc41f8073068e 0x21e3b9880109e2) (w 0x112049c4c705e5 0x21e3f98573010e 0x131c21e83431479 0x1b343788a5701d2))) (q (q (w 0x2ba415384c1004e 0x9e4148845f130a 0xb6402d80890192 0xc4ae8def0122) (w 0x3a6427880430cc2 0x15cc022801d0002 0xa7404384f10fea 0xb6200ec10b010a)) (q (w 0x1c4c00e40278cc6 0x42c14e808709e2 0x4511842e803b 0x38c1e188e507a6) (w 0x9e46f7870b020e 0x1b0416c8443188a 0x38ec47b8085063a 0x2054022820b0e9a))))) (q (q (q (q (w 0x1f6414e87d10ae6 0x13c400e87670fae 0x1d9c3ec8df70002 0x245400f401d803a) (w 0x56a00fc01d1002 0x1ec022405b803a 0x55c03dc7b51aca 0x21e7008b66810b)) (q (w 0x7c02d808502ae 0x7403884f1093e 0x1d9c23d87d0803f 0x7600e801f0fa6) (w 0x437482e70d89 0xb9c29f82d8803f 0x4a202dc0010f56 0x4d40a780df155e))) (q (q (w 0x158c0a48a07098e 0x9e46fe8585079e 0xc7436683c714ae 0x1dd437884470f56) (w 0x1d6c1b78045000a 0x1743788135120e 0x55c4d3857300b6 0x200424f87750fea)) (q (w 0x1e7400f4005803a 0x127c0028202803f 0x17bc21340058af2 0x3cc4a8405b800a) (w 0x176377895b191a 0x86c2c6804b0989 0x17bc02383270622 0x6a42af86ab0506)))) (q (q (q (w 0x311413c834d0b0a 0xc5418c805d027e 0xd1c3d387e70a7a 0x1b2c1b18759088e) (w 0x115c3b980051bee 0x16c3f98573003a 0x5240498a06808f 0x9e42c2855f0ac6)) (q (w 0xf1c37786ab032e 0xd1c223804705ce 0x17bc3d3877308ae 0x402d801d000a) (w 0x9e415a8dfc808f 0x12e2d580cf04e2 0x1d841738ab50dad 0x127c4c9804b0002))) (q (q (w 0x14023805b003a 0xd62f780348097 0x14640df81c10b1d 0xc441b883ef0476) (w 0x14f42f7849f188a 0x1402583470b56 0x176023831b062e 0xb9c00f857104bd)) (q (w 0x1c60008113029a 0x11c025805d159d 0xe143fc4047800a 0x11c002849f0fe6) (w 0x127c65281568097 0x111c01a405d8bde 0x12c02e805b0f6a 0x16002801d008e))))))))) (q (q (q (q (q (q (q (q (w 0x760028c39084d 0x1e2401380050f15 0x117c16c4027800a 0x1cc15683d3098a) (w 0x1df40b38c3902f2 0x1400e8ee7004e 0x7600580058002 0x457840279172)) (q (w 0x9e01381c8806b 0x13c00082610ad1 0x1fd2013c027000a 0x14020802709d2) (w 0x106382880c804f 0x4fc023c6710391 0x11c1a380408097 0x13c013804b0ce2))) (q (q (w 0x213c15640278ce2 0x42238bc50002 0x329400282608083 0x1ed2023c001004e) (w 0x2c48a404b84c2 0x12a027c005004e 0x160008027000a 0x3ec1eb807b010d)) (q (w 0x11c0278027003a 0x12e1e989ac804f 0x9c00e8dcd0081 0x120a002c047000a) (w 0x3bbc3ae801d1a7e 0x160c0414005800a 0x112c04680bf1b2a 0x15cc4b48045052e)))) (q (q (q (w 0xec2b8801e803b 0x7a013c18b030a 0x100a01dc18b030a 0x97c0bf80ef0892) (w 0x12023c001080e 0x1c44424801d002e 0x140c9817f02e6 0x1140388046802f)) (q (w 0x69c013803b0ae6 0x1405680170ce2 0x5c41e82dc802f 0x2fc2a8877c803b) (w 0x23414b8b810c8a 0x15cc20a844b008a 0x1e243c1801d1dce 0x140bf80170eee))) (q (q (w 0x2a4448840058002 0x1dd200bc6910e92 0x136c153401d8b62 0x8c42c2402783f2) (w 0x11e18581568077 0x2aa027cb0d0231 0xd54526405b876e 0xb9c0d5830680bb)) (q (w 0xd0203dc001088e 0x60400340838002 0xdfc1468293050e 0xa4c0b5408582fe) (w 0x21ec5ef8c47000e 0x219c33a400782fe 0x14c024810502fe 0xa5409e40878036))))) (q (q (q (q (w 0x24e09f87288113 0x1d6a04ac01b1521 0xa5400d809306ea 0x112c046872e812f) (w 0x31b40ef408d8002 0x1a4204dc0950133 0x10aa04ec04518de 0x1cc63d844b1356)) (q (w 0x1d6c04e883f0002 0x25c02280990136 0x222035c01b00d6 0x40358261027e) (w 0x24a204ac095012f 0x4a43a483810042 0x24b41b482e30d0a 0x1a4445080d5052a))) (q (q (w 0x3cc6c1801b1c0a 0x1641cc81770036 0x25400d809700d6 0x86000806b04c2) (w 0x11402cc5731031 0x5dc0108dbf02ae 0x15cc2e040958032 0x25413080450ea6)) (q (w 0x4035801b0042 0x1d341eb81de8043 0x256010881480d7 0x8400d80890e99) (w 0x6c6dc81e5012a 0x1aa044c0210fa2 0x224130801b0042 0x16403040218002)))) (q (q (q (w 0x1660108085008a 0x2fc1e080311165 0xa942258e31085a 0x40bf872b0d4a) (w 0x1847338573007e 0x644042804500b2 0x840298049020a 0x15cc05940318036)) (q (w 0xc43e88085008a 0x4578801b0042 0xc600d80470043 0x3e435b80d507d1) (w 0x15cc022801b0e82 0xfe010876d0062 0x1cbc2188c130655 0x1adc06a803f00e6))) (q (q (w 0xa543b3874101f2 0xc42b980451326 0x4010801b0eda 0x1cbc218801c807f) (w 0xa5401f817b00e6 0xc42b98993008a 0x843b3801b0eda 0x1c0f2401d8002)) (q (w 0x1db400e8cd100ae 0x843b3801b0616 0x1d02003c00115e2 0x109200cc01b0032) (w 0x7600084470036 0x172c003876d03ca 0x6c6c140218036 0x101c12f8447015e)))))) (q (q (q (q (q (w 0x4fc0bb8001000e 0xee411740218042 0x742c28c290536 0x111c010856307b2) (w 0x83c0f6401d800e 0x1914282885b04f2 0x101c12f84470356 0x1d0400c896d0002)) (q (w 0x66003801b0eda 0x19d428289c71671 0x8600084470356 0x2446518bcd12c9) (w 0x37f43978cfd11f6 0x111c00d8295069a 0x4003840704be 0x346424583aa8063))) (q (q (w 0x42238a070a0a 0x308402589a2807f 0x15cc374803f098e 0x55c0108031008a) (w 0x29c05780191b7e 0x97c223801d0486 0x860008007080e 0x84c241803100cd)) (q (w 0x6401087530142 0x7412180a7015e 0x6c203844704be 0xbe200cc001000e) (w 0x7600c801b0b96 0x1d4c3a4802b0eb5 0x6c2e5801d0126 0x19c400082610032)))) (q (q (q (w 0x6404380068033 0x64109817f01fa 0xd400082610036 0x1cbc13688fa8033) (w 0x6c14a8ca11bfa 0x400384470032 0x6445c81de803b 0x6ac1ea807a8043)) (q (w 0x2846df85890002 0x1c00d80191172 0x7b42108b388057 0x111c33a85050052) (w 0x1ed40b740298002 0x6c00c88b90052 0x1e43a04029800e 0x740228d650042))) (q (q (w 0x6cc015801b0032 0x5a00ec0070052 0x6cc00e87b50042 0x1c00d802902fe) (w 0x1943a340078032 0x1c004800f0026 0x1e00d80191172 0x10aa00bc0010a01)) (q (w 0x434040198002 0x8600082b2803b 0x26b2014c001141d 0x44e8402b8002) (w 0xfe0008b388063 0x54a023c00116ad 0x457f404b8002 0x1660008bc480af))))) (q (q (q (q (w 0x3182030c0011009 0x41de40658002 0x1e60008cdc80cf 0x19a2021c0010085) (w 0x4081407b8002 0x21e0008442810b 0x2e12044c00119a9 0x417340918002)) (q (w 0x2560008a7a8127 0xe9204bc00113e1 0x409940998002 0x17e000805e8137) (w 0x9fa04ec00103dd 0x41ea409f8002 0x111c04c809e8003 0x28e0f580448133))) (q (q (w 0x112052c2290089 0x9dc02240a784ea 0x2be11380448153 0x112058c26d0089) (w 0x23c02240b384d6 0x2d61348044811f 0x11200ec01d0089 0x308c02240b7880a)) (q (w 0x2f660a80448173 0x11205fc16b0089 0x24e402240c1987a 0x19603280448187) (w 0x112064c32d0089 0x374022407980f2 0x21e04380448197 0x112066c5d50089)))) (q (q (q (w 0x86402240cf9cc6 0x35e47d804481ab 0x11206cc2a70089 0x15402240db9532) (w 0x376298804480ab 0x11206fc3e50089 0xe8402240e5865e 0x3ae21f804481d3)) (q (w 0x112077c9290089 0x47c02240f182b2 0x3e60aa804481e7 0x11207ec3a30089) (w 0x95401740ff8412 0x2360468044805f 0x112013c0270089 0x3443fa404589ea))) (q (q (w 0x36fc068876c8203 0x40e003800481a3 0x36fc085c0070bb1 0x4561868d728223) (w 0x1ba08dc50f0091 0x2b4037c17f035e 0xf6403c8584823b 0xaa03cc563087a)) (q (w 0x2c3419584310e1a 0x41432f84cd0926 0xbac3b387750066 0x20c4019411f8206) (w 0x13a08fc11f05d6 0x2a027c14b00ba 0x854046411f823e 0x46a090c849011b))))))) (q (q (q (q (q (q (w 0x48400381730ae6 0x2c08f800705d6 0x2c3440881188237 0x97c03c8143140e) (w 0x47e081811b080e 0x4862b98d590f05 0x1c068810102ae 0x34608f86711b7e)) (q (w 0x101c12f817f0131 0x40c08d80d10133 0x4064c9806881a3 0x42c0ab8a03134d) (w 0x19c46df81010562 0x344003810f01a2 0x19c408841018016 0x24c35e410b81a2))) (q (q (w 0x7e00f85710dbe 0x11c40388c8d0dba 0xac44d38033022a 0xbac085805b1326) (w 0x1c6005810101a2 0x652049c14b0bc9 0x346003877700de 0x5207ec06f01f9)) (q (w 0x3c009838b0182 0x1e8200ac0fd0012 0x22e450140c181c2 0xac40038d3f122a) (w 0x386038805b194a 0x37a07ec249160d 0x210201dc2110076 0x8e4142821b00ea)))) (q (q (q (w 0x4fc1558327188a 0x22e43ef86a71406 0x34fc6528915068e 0xbac3da808d000e) (w 0x1d6038805b1aca 0x15ac40c84cd03c1 0x24541a388b900ea 0x1c402d8d3f194a)) (q (w 0x8f45834075800e 0x354406fc0170492 0x8443638123095e 0x12bc06f8d8a8203) (w 0x4042b586c50246 0x844501836d0552 0x1d41eb80c1088e 0xd1c3da8d651172))) (q (q (w 0x16c69f8ca5122a 0x384081800700e2 0xf5c060811c80eb 0x40c0468075009a) (w 0x1c02d8d650f6a 0x392026c07105d6 0x2624013405b81f2 0x2124388819f03e2)) (q (w 0x76a013c0870116 0x22ca038c0490b92 0x1bf2030c09100c2 0x117c2054075907e) (w 0x1d343a0875b05b2 0xa2045c00b009a 0x1d04610813907a6 0x1b5400b875b0ce2))))) (q (q (q (q (w 0x1e43a38143088e 0x22c0508007000a 0x2a440624005809a 0x1d0c04686910eb6) (w 0x2d9c3aa8741000e 0xa62002c005009a 0x21c37e898918a2 0x1d84022807701aa)) (q (w 0x5e0028775099a 0x3fc628898917dd 0x1334031854b0532 0x2c3401440878eea) (w 0x1bf42ee8087007e 0x1dd42668017011e 0x11403b87610ece 0x46200bc0050206))) (q (q (w 0x16bc2f185e908f2 0x19c2a9854b00ca 0x18c03c8077012e 0x140818dcd0053) (w 0x230c08c4017802e 0x27c5868a070096 0x5c223825f0286 0x40c03c802903e2)) (q (w 0x20c0028407000e 0x34124805a802f 0xb540f3400d819a 0x3f410880108053) (w 0x4c165802902be 0x1d4014c00b0b3e 0x167c006806100e6 0x5c08180770016)))) (q (q (q (w 0x2640134005800a 0x3b042b58070802f 0x1c00b801502e6 0x13400280530206) (w 0x54014819e802f 0x1dc005859f001a 0x1402980170206 0x1dba002c04d000e)) (q (w 0x1d6a006c0050b46 0x1d0c00282d906e6 0x560268741000e 0x1fc07a83150045) (w 0x94c13d827d0102 0x1ad452b817902ee 0x4d46e48691078e 0x1d3405086d5068a))) (q (q (w 0x1d3c3a38053002a 0x1c3a187410dee 0x1e0a00ac005009a 0x46200bc00701da) (w 0xdc1e18301008e 0x41c76880e30cf2 0x5fc03b8089033e 0x1c4442480c71832)) (q (w 0x9e03783ec8047 0x1db43ba85730211 0x15cc1224029800a 0x311201bc0050fea) (w 0x171c40c883f04ae 0x48400b83470156 0x140038029006e 0x359405540178ce2)))))) (q (q (q (q (q (w 0x36338800c8053 0x3200bc0170015 0xa2006c017033a 0x341ff8005002e) (w 0x38fc008819e801b 0x13c02e859f00be 0x5cc0118ec107f2 0x112c388802f00ee)) (q (w 0x19c4003884902ba 0x340818005002a 0x4401380d08023 0x14003802f001a) (w 0x21f416c40058206 0x264c4b4800b022e 0x3600280690f6a 0x2c4d38a9d05b1))) (q (q (w 0x3403487b5003e 0x11c2005c113000a 0xb640558993144a 0x2e0ce800b000a) (w 0x2b4000803d1b09 0x19c4005817f0092 0x600280070206 0x4c00485710219)) (q (w 0x1e74002878f001e 0x1616080018002 0x2003c6070001 0xcdc000400b814a) (w 0x4619c8000801b 0x200ac2650001 0x23bc0004017815e 0x860108000803f)))) (q (q (q (w 0x2011c0570001 0x2e40004027816e 0xbe05e80008053 0x201bc1a10001) (w 0x30c000403d9a46 0x11e0648000808b 0x2024c92b0001 0x36c000404b819e)) (q (w 0x13e57e8000809b 0x2029c0550001 0x3ac000405581a6 0x16e19a800080af) (w 0x202ecb290001 0x3cc000405f81e2 0x6012800080d3 0xf5a012c0a300a9))) (q (q (w 0x242037c0fb0086 0xb641180ef005a 0x1c60038935005d 0xdf40388027005d) (w 0x35c6004027800e 0x8c0da407580d2 0x126442a4079908a 0x1e448a868d01f6)) (q (w 0x11445340798046 0x18a022cf2d181e 0x117c42a403b8076 0x2d400c83d3097e) (w 0x14c6544019899a 0x39c03982e91d0a 0x140af80a70b6e 0x2fc01d8eeb03ee))))) (q (q (q (q (w 0x15c0348c0f005a 0x5c416f80e8800b 0x5dc1f9812f0022 0xac08283e3139a) (w 0x17a465485330066 0x6452b834306a6 0x1413c832b0862 0x290c04680570926)) (q (w 0x11469f8b670042 0x1a3448a84cd00d2 0x1e401080f7122a 0x8c521806b0046) (w 0x5fc4578848800b 0x16ea002c08d000a 0x3dc01040198f6a 0x1601180050f6a))) (q (q (w 0xb602d804300bd 0xbc03880030109 0x1ef2001c00b005a 0x1f6447b805108be) (w 0x16c06e804b0092 0xdf40058007000a 0x1c449b8000805b 0xdf4001802d005e)) (q (w 0x60108007000a 0x290c02d806f02ad 0x162424f80050002 0x840008a43093e) (w 0x4403287368003 0x18401b8017012a 0x940f8804701b2 0xe00d884900ee)))) (q (q (q (w 0xccc2db809315c1 0x2a4036815f0532 0x16400b803107b6 0x1dc012806100ce) (w 0x40118af90006 0x2c402a4011800a 0x13c01e8d508037 0x4bc09b8ca90036)) (q (w 0x4404784c10cde 0x2be40ab87c508be 0x8c03b8579004a 0x1252008c0050002) (w 0x10c4586801d003e 0x1a3419584930396 0x16ec48a856b099a 0x8c00180770022))) (q (q (w 0x625b80050002 0x43e883d701d9 0x62000c0230af2 0x8400084b70046) (w 0x3a406b8dfc8003 0x2c013804d00ba 0x2f340144003800e 0x1ec41180b1016a)) (q (w 0x400184470082 0x15e44228589002a 0x281a002c0010006 0x27432e8b55007e) (w 0x350400c8007888e 0x4001800500ea 0x18a001c021108a 0x1a001c003001a)))))))) (q (q (q (q (w 0x401180751a82 0x1ed401c40038006 0xf8a001c0230006 0x281c1b3802b0136) (w 0x1f2002c447161a 0x141cc8033020a 0x400180571146 0x1ed407b40038046)) (q (w 0xe0108003004e 0x1845e680b50b0d 0x1ec001805b002e 0xc12003c001088e) (w 0x10450380b314ea 0x161c12480370cba 0x1ec00380cb013a 0x1e00084470006))) (q (q (w 0x12ac54780b300a9 0x18c02d8061000a 0x72001c0030002 0x1c001808f00b2) (w 0x60118001088e 0x290c001c5670041 0x600080230f6a 0x172c0008023082d)) (q (w 0x2ec00040058af2 0x1625b800503b6 0x400280231ac9 0x1600480018042) (w 0x2003c00f0001 0xd400140018026 0x8c00280071dd6 0x2)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h45 h79 h92 h95 h107 h109 h115 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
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
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577878 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4167 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u98 Z1949 98),(R u63 (R u45 Z3140 45) 63)⟩,⟨(R u15 Z317 15),Z1190,(R u98 Z2163 98),Z3854⟩,⟨(R u15 Z529 15),(R (R Z1391 u92 92) u123 123),(R Z2482 u128 128),Z3988⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1663 1) 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4072⟩⟩,⟨⟨(R u65 Z117 65),Z1053,Z1997,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191)⟩,⟨Z382,(R u120 Z1226 120),Z2240,Z3910⟩,⟨Z606,Z1447,(R u98 (R u82 Z2586 82) 98),(R Z4016 u126 126)⟩,⟨Z814,(R u98 Z1740 98),(R Z2960 u123 123),Z4094⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1107 82),Z2042,Z3418⟩,⟨Z405,Z1267,(R (R (R u45 Z2299 45) u47 47) u173 173),Z3931⟩,⟨Z650,(R Z1499 u95 95),Z2703,Z4034⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R u63 Z3023 63),(R Z4117 u107 107)⟩⟩,⟨⟨Z275,(R (R Z1153 u31 31) u151 151),Z2100,Z3639⟩,⟨(R Z484 u2 2),(R u82 Z1323 82),(R u127 Z2416 127),(R Z3950 u107 107)⟩,⟨Z713,Z1540,(R Z2776 u56 56),Z4052⟩,⟨Z917,(R Z1900 u109 109),(R (R Z3118 u123 123) u128 128),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1012 82),Z1961,(R (R Z3175 u109 109) u126 126)⟩,⟨Z332,Z1211,Z2186,Z3896⟩,⟨Z546,Z1397,(R Z2487 u128 128),(R Z3996 u107 107)⟩,⟨(R u15 Z782 15),(R u98 (R u65 Z1689 65) 98),Z2912,Z4077⟩⟩,⟨⟨(R u65 Z128 65),Z1064,(R Z2007 u119 119),(R u63 Z3267 63)⟩,⟨Z388,Z1235,Z2265,Z3915⟩,⟨(R Z615 u92 92),(R (R Z1473 u31 31) u157 157),(R Z2616 u179 179),Z4020⟩,⟨Z818,Z1763,Z2965,(R Z4101 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1114 82),Z2046,Z3495⟩,⟨(R u1 Z426 1),Z1274,(R u45 Z2330 45),Z3937⟩,⟨(R (R Z668 u79 79) u109 109),Z1510,Z2733,Z4038⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),(R u63 Z3030 63),(R Z4122 u107 107)⟩⟩,⟨⟨Z287,Z1158,(R u34 Z2125 34),Z3670⟩,⟨Z497,(R Z1337 u92 92),(R (R Z2458 u47 47) u176 176),(R Z3955 u115 115)⟩,⟨Z718,(R Z1551 u126 126),(R Z2804 u126 126),Z4057⟩,⟨Z937,(R u34 Z1911 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1027,(R (R Z1982 u47 47) u167 167),(R Z3201 u190 190)⟩,⟨Z345,(R u120 Z1215 120),(R (R Z2196 u47 47) u171 171),Z3901⟩,⟨(R (R Z564 u79 79) u107 107),Z1402,(R Z2537 u115 115),(R Z4006 u115 115)⟩,⟨(R u15 Z786 15),(R u34 (R Z1729 u2 2) 34),(R Z2935 u185 185),(R Z4081 u107 107)⟩⟩,⟨⟨Z172,Z1071,Z2011,(R u63 Z3274 63)⟩,⟨Z397,Z1248,Z2269,Z3921⟩,⟨(R u15 Z619 15),Z1482,(R Z2673 u56 56),Z4025⟩,⟨Z822,(R (R Z1793 u107 107) u115 115),Z2994,Z4107⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1121 82),(R u120 Z2053 120),Z3559⟩,⟨(R u65 Z443 65),Z1285,(R u45 Z2339 45),Z3942⟩,⟨Z698,Z1515,Z2745,Z4043⟩,⟨(R u82 Z903 82),Z1850,(R u63 Z3037 63),(R Z4135 u115 115)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3774⟩,⟨(R Z510 u66 66),(R (R Z1363 u31 31) u155 155),Z2463,(R Z3960 u126 126)⟩,⟨Z722,(R (R Z1630 u31 31) u160 160),(R u63 Z2823 63),Z4062⟩,⟨Z960,(R u98 Z1932 98),(R u63 Z3126 63),(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1043,Z1988,(R u63 Z3234 63)⟩,⟨(R Z351 u79 79),Z1222,Z2229,Z3905⟩,⟨Z592,Z1411,(R u34 (R u18 Z2560 18) 34),Z4012⟩,⟨Z793,(R u98 Z1735 98),Z2947,Z4090⟩⟩,⟨⟨Z186,(R u18 Z1077 18),(R Z2034 u56 56),Z3327⟩,⟨Z401,Z1260,(R u45 Z2286 45),Z3925⟩,⟨(R u45 Z628 45),(R Z1494 u95 95),Z2693,Z4029⟩,⟨(R Z827 u79 79),(R u34 Z1810 34),(R Z3013 u126 126),Z4112⟩⟩,⟨⟨(R u65 Z237 65),Z1136,(R u120 Z2057 120),Z3613⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),(R (R Z2376 u109 109) u126 126),Z3946⟩,⟨Z704,Z1529,(R Z2749 u119 119),Z4048⟩,⟨(R u82 Z910 82),Z1881,(R Z3093 u188 188),(R Z4140 u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z1182,(R u98 Z2157 98),Z3816⟩,⟨(R u15 Z518 15),Z1381,Z2470,Z3984⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u120 Z2898 120),Z4067⟩,⟨Z970,(R u98 Z1942 98),(R u63 (R u45 Z3136 45) 63),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),(R u98 Z1950 98),(R u127 Z3161 127)⟩,⟨(R u15 Z320 15),Z1196,Z2166,Z3866⟩,⟨(R u15 Z530 15),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2484 u128 128),Z3992⟩,⟨(R u15 Z779 15),(R u34 (R u1 Z1666 1) 34),(R u120 (R Z2908 u119 119) 120),(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1057,Z1999,(R u127 Z3255 127)⟩,⟨Z383,(R u120 Z1227 120),Z2242,Z3911⟩,⟨(R Z612 u92 92),(R (R Z1469 u31 31) u157 157),(R u98 (R u82 Z2587 82) 98),Z4017⟩,⟨Z815,(R u98 Z1742 98),(R Z2961 u123 123),Z4098⟩⟩,⟨⟨Z194,(R u82 Z1108 82),(R u120 Z2043 120),Z3488⟩,⟨(R u1 Z414 1),Z1268,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3933⟩,⟨Z652,Z1500,Z2710,Z4035⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R u63 Z3024 63),(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨Z276,(R (R Z1154 u31 31) u151 151),(R (R Z2112 u107 107) u109 109),Z3641⟩,⟨Z486,(R u82 Z1331 82),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3952⟩,⟨Z714,(R Z1548 u126 126),(R u120 Z2782 120),Z4053⟩,⟨Z922,(R Z1903 u109 109),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1021 u92 92),Z1968,(R Z3198 u190 190)⟩,⟨Z333,(R u120 Z1212 120),(R (R Z2191 u47 47) u171 171),Z3898⟩,⟨(R (R Z560 u79 79) u107 107),Z1399,Z2488,Z4000⟩,⟨(R u15 Z783 15),(R u98 (R u65 Z1692 65) 98),Z2919,(R Z4078 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1065,(R Z2008 u119 119),(R u63 Z3268 63)⟩,⟨Z389,Z1236,Z2266,Z3916⟩,⟨(R Z616 u92 92),Z1478,(R Z2619 u179 179),Z4021⟩,⟨Z819,Z1766,Z2966,(R Z4102 u126 126)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1115 82),(R u120 Z2047 120),Z3496⟩,⟨(R u65 Z434 65),Z1277,(R u45 Z2331 45),Z3938⟩,⟨(R (R Z670 u79 79) u109 109),Z1512,Z2734,(R Z4039 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R u63 Z3031 63),(R (R Z4123 u107 107) u126 126)⟩⟩,⟨⟨Z288,Z1161,(R u34 Z2131 34),Z3690⟩,⟨Z498,Z1341,(R (R Z2459 u47 47) u176 176),Z3956⟩,⟨Z719,(R Z1552 u126 126),(R u63 Z2817 63),Z4058⟩,⟨Z948,(R u34 Z1916 34),(R (R Z3123 u92 92) u128 128),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1037,(R (R Z1983 u47 47) u167 167),(R Z3202 u190 190)⟩,⟨(R Z347 u79 79),Z1216,Z2223,Z3902⟩,⟨Z565,Z1404,(R Z2538 u115 115),Z4007⟩,⟨(R u15 Z787 15),(R u98 Z1730 98),(R Z2938 u185 185),(R Z4082 u107 107)⟩⟩,⟨⟨Z175,Z1072,Z2020,Z3317⟩,⟨Z398,Z1251,(R Z2270 u107 107),Z3922⟩,⟨(R u15 Z620 15),Z1490,(R u120 Z2690 120),Z4026⟩,⟨Z823,(R (R Z1796 u107 107) u115 115),Z2995,(R Z4108 u115 115)⟩⟩,⟨⟨(R u65 Z231 65),Z1126,(R u120 Z2054 120),Z3560⟩,⟨(R u65 Z446 65),Z1286,Z2345,Z3943⟩,⟨Z700,Z1516,Z2746,(R Z4044 u115 115)⟩,⟨(R u82 Z906 82),Z1852,Z3071,Z4136⟩⟩,⟨⟨Z300,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3794⟩,⟨Z512,(R (R Z1364 u31 31) u155 155),Z2465,Z3981⟩,⟨Z723,(R (R Z1631 u31 31) u160 160),(R u63 Z2824 63),Z4063⟩,⟨(R Z965 u115 115),(R u98 Z1936 98),(R u63 (R u45 Z3127 45) 63),(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1046,Z1989,(R u63 Z3237 63)⟩,⟨(R Z352 u79 79),(R u120 Z1223 120),Z2230,Z3906⟩,⟨Z593,Z1412,(R u34 (R u18 Z2561 18) 34),Z4013⟩,⟨Z794,(R u98 Z1736 98),Z2948,(R Z4091 u115 115)⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1089 18),Z2039,Z3328⟩,⟨Z402,Z1262,(R u45 Z2295 45),Z3927⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1495 u95 95),(R Z2697 u115 115),Z4031⟩,⟨(R Z828 u79 79),(R u34 Z1815 34),(R Z3016 u126 126),(R Z4113 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),Z1139,Z2059,Z3632⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),(R (R Z2378 u109 109) u126 126),Z3947⟩,⟨Z706,Z1532,(R Z2750 u119 119),(R Z4049 u126 126)⟩,⟨(R u82 Z912 82),Z1882,(R Z3094 u188 188),(R Z4141 u115 115)⟩⟩,⟨⟨(R u15 Z309 15),Z1184,(R u98 Z2158 98),Z3823⟩,⟨(R u15 Z519 15),(R (R Z1388 u92 92) u95 95),Z2472,Z3985⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u120 Z2901 120),(R Z4068 u107 107)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R u63 Z3137 63),(R Z4161 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1008 82),Z1955,(R u127 Z3163 127)⟩,⟨Z329,Z1199,Z2173,Z3868⟩,⟨(R u15 Z531 15),(R (R Z1393 u95 95) u123 123),(R Z2485 u128 128),Z3994⟩,⟨(R u15 Z780 15),(R u34 (R u1 Z1668 1) 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z126 65),Z1058,(R Z2005 u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z386,(R u120 Z1228 120),Z2261,(R Z3912 u115 115)⟩,⟨Z613,(R (R Z1470 u31 31) u157 157),Z2606,Z4018⟩,⟨Z816,(R u98 (R Z1745 u66 66) 98),(R Z2962 u123 123),Z4099⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),Z2044,Z3489⟩,⟨(R u1 Z420 1),Z1271,(R (R (R u45 Z2302 45) u47 47) u173 173),(R Z3934 u115 115)⟩,⟨(R (R Z666 u79 79) u109 109),Z1503,(R Z2724 u181 181),Z4036⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R u63 Z3025 63),(R Z4119 u107 107)⟩⟩,⟨⟨Z277,(R (R Z1155 u31 31) u151 151),(R (R Z2116 u107 107) u109 109),Z3642⟩,⟨Z491,(R u82 Z1332 82),Z2435,Z3953⟩,⟨Z715,(R Z1549 u126 126),(R u120 Z2783 120),(R Z4054 u107 107)⟩,⟨Z934,(R Z1904 u109 109),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1023,Z1977,(R Z3199 u190 190)⟩,⟨Z336,Z1213,(R (R Z2193 u47 47) u171 171),Z3899⟩,⟨(R (R Z561 u79 79) u107 107),Z1400,Z2499,Z4004⟩,⟨(R u15 Z784 15),(R u98 (R u65 Z1694 65) 98),Z2922,Z4079⟩⟩,⟨⟨(R u65 Z130 65),Z1069,(R Z2009 u119 119),(R u63 Z3270 63)⟩,⟨Z391,Z1239,Z2267,(R Z3917 u126 126)⟩,⟨(R Z617 u92 92),Z1479,(R Z2620 u179 179),Z4022⟩,⟨Z820,Z1769,Z2989,(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1119 82),(R u120 Z2051 120),Z3521⟩,⟨(R u65 Z437 65),Z1280,(R u45 Z2332 45),(R Z3939 u126 126)⟩,⟨Z671,Z1513,Z2735,Z4041⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),(R u63 Z3035 63),Z4133⟩⟩,⟨⟨Z293,Z1167,(R u34 Z2137 34),Z3756⟩,⟨Z504,Z1344,(R (R Z2460 u47 47) u176 176),Z3958⟩,⟨Z720,Z1606,(R u63 Z2820 63),(R Z4059 u115 115)⟩,⟨Z949,(R u34 Z1917 34),Z3124,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1038,(R (R Z1984 u47 47) u167 167),(R u63 Z3232 63)⟩,⟨(R Z348 u79 79),(R u120 Z1217 120),Z2224,Z3903⟩,⟨(R Z588 u140 140),Z1406,(R u34 (R u18 Z2551 18) 34),Z4008⟩,⟨Z789,(R u98 Z1731 98),Z2945,Z4085⟩⟩,⟨⟨Z184,Z1074,Z2026,Z3318⟩,⟨Z399,Z1256,(R Z2271 u107 107),Z3923⟩,⟨(R u15 Z621 15),Z1491,(R u120 Z2691 120),Z4027⟩,⟨(R Z824 u79 79),(R (R Z1798 u107 107) u115 115),Z3001,Z4109⟩⟩,⟨⟨(R u65 Z232 65),Z1129,Z2055,Z3561⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),Z2368,Z3944⟩,⟨Z701,Z1527,(R Z2747 u119 119),Z4045⟩,⟨(R u82 Z907 82),(R u45 Z1866 45),Z3075,Z4138⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3800⟩,⟨(R u15 Z513 15),(R (R Z1366 u31 31) u155 155),Z2466,Z3982⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),Z1646,(R u63 Z2826 63),(R Z4064 u126 126)⟩,⟨(R Z966 u115 115),(R u98 Z1937 98),(R u63 Z3128 63),(R (R Z4157 u115 115) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1051,Z1993,(R u63 Z3238 63)⟩,⟨Z353,(R u120 Z1224 120),Z2233,(R Z3907 u107 107)⟩,⟨Z598,Z1413,(R u98 (R u82 Z2577 82) 98),Z4014⟩,⟨Z796,(R u98 Z1737 98),Z2958,(R Z4092 u115 115)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1094 18),(R u120 Z2040 120),Z3412⟩,⟨Z403,Z1264,(R u45 Z2296 45),Z3928⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z1496 u95 95),Z2700,Z4032⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),(R Z3017 u126 126),(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),Z1145,Z2064,Z3633⟩,⟨Z455,(R u82 Z1319 82),(R (R Z2379 u109 109) u126 126),Z3948⟩,⟨Z710,Z1534,(R Z2752 u119 119),Z4050⟩,⟨(R u82 Z914 82),Z1888,(R Z3096 u188 188),(R Z4142 u115 115)⟩⟩,⟨⟨Z310,Z1187,(R u98 Z2160 98),Z3848⟩,⟨Z522,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2474,Z3986⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z1656 u95 95) u128 128),(R u120 Z2904 120),Z4070⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R u63 (R u45 Z3138 45) 63),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1009 82),Z1958,(R u127 Z3165 127)⟩,⟨Z330,Z1210,Z2180,Z3895⟩,⟨Z541,Z1395,(R Z2486 u128 128),(R Z3995 u107 107)⟩,⟨(R u15 Z781 15),(R u34 (R u1 Z1669 1) 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z127 65),Z1063,Z2006,(R u63 Z3265 63)⟩,⟨Z387,Z1229,Z2262,Z3913⟩,⟨(R Z614 u92 92),(R (R Z1471 u31 31) u157 157),(R Z2615 u179 179),Z4019⟩,⟨Z817,Z1746,(R Z2964 u123 123),Z4100⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),(R u120 Z2045 120),Z3491⟩,⟨(R u1 Z423 1),Z1273,Z2329,Z3935⟩,⟨(R (R Z667 u79 79) u109 109),Z1504,(R Z2726 u181 181),Z4037⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R u63 Z3029 63),(R Z4121 u107 107)⟩⟩,⟨⟨Z282,Z1156,(R u34 Z2119 34),Z3661⟩,⟨Z495,(R u82 Z1334 82),(R (R Z2456 u47 47) u176 176),Z3954⟩,⟨Z716,(R Z1550 u126 126),(R u120 Z2795 120),Z4056⟩,⟨Z935,(R u34 Z1906 34),(R (R Z3121 u92 92) u123 123),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1025,(R (R Z1979 u47 47) u167 167),(R Z3200 u190 190)⟩,⟨Z342,Z1214,(R (R Z2195 u47 47) u171 171),Z3900⟩,⟨(R (R Z563 u79 79) u107 107),Z1401,Z2513,(R Z4005 u115 115)⟩,⟨(R u15 Z785 15),(R u98 (R u65 Z1695 65) 98),(R Z2934 u185 185),Z4080⟩⟩,⟨⟨Z139,Z1070,(R Z2010 u119 119),(R u63 Z3271 63)⟩,⟨Z395,Z1247,Z2268,Z3918⟩,⟨Z618,Z1480,Z2647,(R Z4023 u107 107)⟩,⟨Z821,Z1779,Z2990,Z4105⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1120 82),Z2052,Z3553⟩,⟨(R u65 Z440 65),Z1282,(R u45 Z2333 45),Z3941⟩,⟨(R Z694 u142 142),Z1514,Z2736,Z4042⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R u63 Z3036 63),Z4134⟩⟩,⟨⟨(R Z296 u66 66),(R Z1176 u95 95),(R u98 Z2145 98),Z3771⟩,⟨(R Z509 u66 66),Z1351,Z2462,Z3959⟩,⟨Z721,(R (R Z1629 u31 31) u160 160),(R u63 Z2821 63),Z4060⟩,⟨Z951,(R u34 Z1922 34),(R u63 Z3125 63),(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨Z88,Z1039,Z1986,(R u63 Z3233 63)⟩,⟨(R Z350 u79 79),(R u120 Z1218 120),Z2228,Z3904⟩,⟨(R Z590 u140 140),Z1407,(R u34 (R u18 Z2557 18) 34),Z4011⟩,⟨Z791,(R u98 Z1732 98),Z2946,Z4086⟩⟩,⟨⟨Z185,Z1075,Z2029,Z3325⟩,⟨Z400,Z1259,(R Z2273 u107 107),Z3924⟩,⟨(R u45 (R u15 Z622 15) 45),Z1493,(R u120 Z2692 120),(R Z4028 u115 115)⟩,⟨(R Z825 u79 79),(R u34 Z1802 34),Z3007,Z4111⟩⟩,⟨⟨(R u65 Z233 65),Z1132,(R u120 Z2056 120),Z3582⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),Z2370,Z3945⟩,⟨Z703,Z1528,(R Z2748 u119 119),Z4047⟩,⟨(R u82 Z909 82),Z1875,(R Z3092 u188 188),Z4139⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3813⟩,⟨(R u15 Z517 15),(R (R Z1367 u31 31) u155 155),Z2468,Z3983⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R Z1653 u92 92) u95 95),(R u120 Z2897 120),Z4066⟩,⟨(R Z967 u115 115),(R u98 Z1938 98),(R u63 Z3135 63),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1052,Z1995,(R u63 Z3241 63)⟩,⟨Z380,Z1225,Z2235,Z3909⟩,⟨Z604,Z1418,(R u98 (R u82 Z2583 82) 98),(R Z4015 u126 126)⟩,⟨Z797,(R u98 Z1739 98),(R Z2959 u123 123),Z4093⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1103 82),Z2041,Z3417⟩,⟨Z404,Z1265,(R (R (R u45 Z2297 45) u47 47) u173 173),(R Z3929 u107 107)⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1497 u95 95),Z2701,(R Z4033 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R u63 Z3019 63),(R Z4116 u107 107)⟩⟩,⟨⟨Z244,(R (R Z1151 u31 31) u151 151),(R u45 Z2076 45),Z3637⟩,⟨Z459,(R u82 Z1322 82),(R (R Z2380 u109 109) u126 126),Z3949⟩,⟨Z711,Z1538,Z2753,Z4051⟩,⟨(R u82 (R Z916 u66 66) 82),Z1894,Z3111,Z4143⟩⟩,⟨⟨(R u15 Z314 15),Z1188,(R u98 Z2161 98),Z3849⟩,⟨(R u15 Z525 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2479,Z3987⟩,⟨Z777,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4071⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R u63 Z3139 63),(R Z4166 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
