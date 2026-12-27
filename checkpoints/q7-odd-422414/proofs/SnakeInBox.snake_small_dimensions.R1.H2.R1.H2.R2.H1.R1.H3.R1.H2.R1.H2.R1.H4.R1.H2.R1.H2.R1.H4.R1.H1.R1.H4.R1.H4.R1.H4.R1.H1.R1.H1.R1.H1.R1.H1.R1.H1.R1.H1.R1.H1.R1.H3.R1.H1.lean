import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573788 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136355146301546) (lf 141838208024582) (lf 141838208024582)) (lf 102816082649227) (lf 14027432139) (lf 2007157)) (node (lf 3154239499) (lf 106114751766673) (lf 1098999269653364884) (lf 3178789)) (node (lf 963853893275631750) (lf 100617260679318) (lf 122060556337312) (lf 3359079)) (node (lf 12953329817) (lf 35737953509409) (lf 130307900137643) (lf 126454038577176))) (node (node (lf 13355835527) (lf 11611234445) (lf 1504253957957533710) (lf 66527500640313)) (node (lf 114908697043081) (lf 63225878454323) (lf 66526426865689) (lf 3522863)) (node (lf 1269787) (lf 66524279021593) (lf 1612345848116297798) (lf 3539313)) (node (lf 56628540137479) (lf 5839069255) (lf 132507057627309) (lf 1490998))) (node (node (lf 1812062219) (lf 131403519221927) (lf 1080978823225868432) (lf 1711438234930348092)) (node (lf 10403111059) (lf 133602945163411) (lf 999920078253867210) (lf 3375425)) (node (lf 981870491076804746) (lf 136901614182553) (lf 66528037642343) (lf 3391869)) (node (lf 3825541159) (lf 7047028807) (lf 13577380161132188991536) (lf 128655075131446))) (node (node (lf 15944059559947) (lf 62125695688721) (lf 133605361344659) (lf 3293443)) (node (lf 954862087519248530) (lf 16443187381) (lf 14832738461) (lf 3359063)) (node (lf 990879889489035404) (lf 12550750362) (lf 136905372803241) (lf 100065222246416)) (node (lf 32438747504683) (lf 7181262859) (lf 64329148555347) (lf 136352327729216)))) (node (node (node (lf 9799024774) (lf 837765199746654346) (lf 14832771277) (lf 8121131093)) (node (lf 79174434898054) (lf 132504104607913) (lf 12617996333166656798742) (lf 3309861)) (node (lf 1253401) (lf 66524279136309) (lf 63229100089443) (lf 3539303)) (node (lf 160532187676712) (lf 11806492703664302850080) (lf 1071986469458493610) (lf 1277980))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 5436448785) (lf 13872528070709319761976)) (node (lf 7674566190327676371080) (lf 63225878437907) (lf 51133398212635) (lf 3359031)) (node (lf 50031738724379) (lf 106115288719529) (lf 128108608643271) (lf 3473779)) (node (lf 127005338443943) (lf 56630687883271) (lf 131957301805228) (lf 1785946))) (node (node (lf 5033517067) (lf 792729753094504590) (lf 63228026200147) (lf 1958111)) (node (lf 14161240211) (lf 1089973376486105234) (lf 990912328639266970) (lf 3547567)) (node (lf 1286173) (lf 1531963) (lf 66527500754985) (lf 3539325)) (node (lf 7046897705) (lf 14027399367) (lf 132507192074417) (lf 117660227125306))) (node (node (lf 95117487743115) (lf 62126769446953) (lf 1089990970819895442) (lf 3449251)) (node (lf 47830433718279) (lf 31339772796951) (lf 778331) (lf 3539287)) (node (lf 35736342732817) (lf 35738222026781) (lf 1080992019110232232) (lf 119856431841296)) (node (lf 58827831894059) (lf 129206375243915) (lf 1666395641519816754) (lf 131955757547606)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 14832738445) (lf 136905641320629)) (node (lf 1187857) (lf 8855301943827497320616) (lf 122060220809414) (lf 3162411)) (node (lf 48932092911641) (lf 66524279136297) (lf 133606435250403) (lf 3359083)) (node (lf 12081004712) (lf 12953452704) (lf 7584194667) (lf 117658213859356))) (node (node (lf 110512261111943) (lf 26941189349391) (lf 62127843385361) (lf 16712106168)) (node (lf 7674638256168252833928) (lf 102816619602099) (lf 12765570287405265141786) (lf 3506487)) (node (lf 102814874558611) (lf 136901614297257) (lf 131407143526567) (lf 3252619)) (node (lf 100617059360903) (lf 127008023044231) (lf 16040943847) (lf 1982578))) (node (node (lf 13624254603) (lf 1071952929991475342) (lf 63228026183699) (lf 1056833)) (node (lf 46731190542357) (lf 4094107701) (lf 6241869901) (lf 3342661)) (node (lf 85837127663781805736280076) (lf 1414163272303001642) (lf 13282196222757367775272) (lf 3441023)) (node (lf 15637749927) (lf 14027399305) (lf 132507057660081) (lf 133053390143546))) (node (node (lf 112711552868493) (lf 97318524526737) (lf 7852466261) (lf 3383707)) (node (lf 100615582834835) (lf 1396146124410372118) (lf 14967070935) (lf 3473755)) (node (lf 88521223381137) (lf 4094124061) (lf 59930564976683) (lf 136349106503696)) (node (lf 10994736874783114616842) (lf 128656552321162) (lf 134706483716275) (lf 131956025983066)))) (node (node (node (lf 11208302727) (lf 4094042157) (lf 6375956551) (lf 134706416484532)) (node (lf 82209907429036952849072140) (lf 8855301943827363070096) (lf 48934106603545) (lf 3408175)) (node (lf 828750302635278484) (lf 66524279119897) (lf 1892455) (lf 3408241)) (node (lf 56628540153895) (lf 1745097) (lf 7584194605) (lf 131951865233436))) (node (node (lf 756688309946753158) (lf 1360113478899384334) (lf 16174948553) (lf 7852630109)) (node (lf 5570453523) (lf 133603213615283) (lf 121510733373595) (lf 3440955)) (node (lf 120409073885339) (lf 136901614280857) (lf 1044962122311188646) (lf 3539321)) (node (lf 819750800968704134) (lf 126458200121478) (lf 1974385) (lf 136351119769646))) (node (node (lf 11476885643) (lf 35737416622121) (lf 133604958691475) (lf 3162371)) (node (lf 99516339658901) (lf 12416622771) (lf 14832853205) (lf 3440975)) (node (lf 8117288054694580748428) (lf 102816351084699) (lf 132506789404841) (lf 83572547584016)) (node (lf 15637881001) (lf 6107537483) (lf 1085498367919390896) (lf 126456722931776))) (node (node (lf 1171471) (lf 132503030849705) (lf 14295916693) (lf 3178785)) (node (lf 118209782161559) (lf 100617327796375) (lf 14832771233) (lf 3514795)) (node (lf 10805813393) (lf 4094074909) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 129204361732267) (lf 6241755211) (lf 134156727894194) (lf 133056342933606))))) (node (node (node (node (node (lf 1138823) (lf 133057014022256) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 14832738507) (lf 8121131123)) (node (lf 3154239495) (lf 132504104607917) (lf 48934106488855) (lf 3195173)) (node (lf 963870386017198226) (lf 1515577) (lf 14899871904) (lf 3424615)) (node (lf 12953329809) (lf 11806492703664571351088) (lf 131407411962027) (lf 128653061865496))) (node (node (lf 11208417415) (lf 15906218155) (lf 1504253957554880526) (lf 13872528070710125199448)) (node (lf 114910844559501) (lf 32439284424723) (lf 66526426767385) (lf 3162419)) (node (lf 32437539397651) (lf 106115288719541) (lf 1612345848116297766) (lf 3359091)) (node (lf 10847144912192706764806) (lf 6912925767) (lf 131957302051020) (lf 1523770))) (node (node (lf 2885804043) (lf 96218744414351) (lf 1728595) (lf 1711438234393477180)) (node (lf 12013723795) (lf 133603213598867) (lf 8191345281055680184474) (lf 3408193)) (node (lf 981886983818403986) (lf 7084382990303170461848) (lf 62129454243913) (lf 3416479)) (node (lf 7046766631) (lf 5973352521) (lf 13577380161132188794928) (lf 131953610063926))) (node (node (lf 24740957921293) (lf 35737416605713) (lf 1089990970954121427) (lf 3326211)) (node (lf 1237015) (lf 16443154581) (lf 995415378645057692) (lf 3408215)) (node (lf 1318945) (lf 102816283967642) (lf 132506789159081) (lf 102264245534736)) (node (lf 58827026571307) (lf 12175328519691929477130) (lf 64329148424243) (lf 119861129461846)))) (node (node (node (lf 1105927) (lf 1053937981860438154) (lf 15906513101) (lf 8121131061)) (node (lf 95667176464522) (lf 132503030800529) (lf 12617996332616565440534) (lf 3326245)) (node (lf 31338296188951) (lf 35737953558569) (lf 194620672491619) (lf 3178857)) (node (lf 1417385) (lf 106115288670369) (lf 1062978719843958954) (lf 100066027552796))) (node (node (lf 22541666230281) (lf 1062946280693907596) (lf 7583965257) (lf 136905641238713)) (node (lf 7674638247921714299016) (lf 11289668611578937106450) (lf 12765570287955625001034) (lf 3408183)) (node (lf 50031738707987) (lf 106115288719513) (lf 128108608643239) (lf 3539315)) (node (lf 100616656707719) (lf 127008023060679) (lf 16175194347) (lf 1884262))) (node (node (lf 9597722763) (lf 1071953480082866342) (lf 63228026216531) (lf 1949918)) (node (lf 14161436819) (lf 1482805) (lf 999919527894007962) (lf 3178821)) (node (lf 33537319477275) (lf 33539064487979) (lf 66528037642313) (lf 3359103)) (node (lf 11879653543) (lf 15638012103) (lf 132507191877809) (lf 126456320278586))) (node (node (lf 95118293049483) (lf 62125695639569) (lf 1089990970954113170) (lf 3482023)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 778327) (lf 3359067)) (node (lf 35736342700049) (lf 4362575931) (lf 1117020816129196200) (lf 126453501706256)) (node (lf 58827026554891) (lf 129207314768011) (lf 1666395641519685682) (lf 136353804124246)))) (node (node (node (lf 4764917767) (lf 3288703019) (lf 15906480269) (lf 134706483601589)) (node (lf 26940249612303) (lf 8855234388183685070992) (lf 122060220809366) (lf 3195179)) (node (lf 48932092846089) (lf 66524279136281) (lf 15705358563) (lf 3391851)) (node (lf 1368103) (lf 106115221553312) (lf 7315742797) (lf 119857237147676))) (node (node (lf 92919001391241) (lf 26941189316623) (lf 16174948557) (lf 136905574121656)) (node (lf 1204243) (lf 100617462112403) (lf 122610379350227) (lf 3522871)) (node (lf 120407060603027) (lf 136901614297241) (lf 1071984270166999238) (lf 3375481)) (node (lf 127005875364007) (lf 126458200129735) (lf 16040943791) (lf 2031736))) (node (node (lf 10403045515) (lf 1450033) (lf 120410953392339) (lf 8658034801)) (node (lf 86321931657363) (lf 7852204085) (lf 6241869853) (lf 3244363)) (node (lf 121506840682651) (lf 1414163272303001626) (lf 13282196226605859799080) (lf 3473791)) (node (lf 12416589993) (lf 15638012041) (lf 132506789224625) (lf 136351925076026))) (node (node (lf 112711552966797) (lf 132503030849709) (lf 7852499029) (lf 3522833)) (node (lf 118207768879251) (lf 101717107957927) (lf 14967087313) (lf 3490139)) (node (lf 106113677893785) (lf 4362575925) (lf 58830516477995) (lf 85772107743256)) (node (lf 10994736881380184383498) (lf 128657491845258) (lf 134706483585203) (lf 136354072559706)))) (node (node (node (lf 13355786375) (lf 7315267629) (lf 5033746447) (lf 136355885252788)) (node (lf 82209907429036952849072136) (lf 1466419) (lf 66526426882121) (lf 3440943)) (node (lf 828746454143238280) (lf 35737953443865) (lf 57731273482311) (lf 3441009)) (node (lf 30239724199943) (lf 1745101) (lf 132507057873101) (lf 133051376877596))) (node (node (lf 900812294115631238) (lf 1360112928808026126) (lf 14027399313) (lf 7852630077)) (node (lf 10403094675) (lf 133602810945683) (lf 122610245066955) (lf 3506491)) (node (lf 120409073868947) (lf 106115288604825) (lf 1071984270166769830) (lf 3187075)) (node (lf 1035923583082487942) (lf 1646665) (lf 62129722695729) (lf 105565330604086))) (node (node (lf 13624369291) (lf 62125695688745) (lf 133605361377491) (lf 3187075)) (node (lf 117108525703317) (lf 12148170901) (lf 14832853197) (lf 3457359)) (node (lf 990879889489084564) (lf 102816283967642) (lf 136904835915977) (lf 85771570872336)) (node (lf 15637749897) (lf 7181279307) (lf 1085498367650955440) (lf 128655746220096))) (node (node (lf 1140973579) (lf 106114751783057) (lf 16443482325) (lf 3244321)) (node (lf 118209782145171) (lf 101167352135846) (lf 14899970256) (lf 3162467)) (node (lf 12953329821) (lf 4094009373) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 102815948431499) (lf 6241787981) (lf 134156727763122) (lf 136354877866086))))) (node (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 15906480331) (lf 7852679253)) (node (lf 96216999387275) (lf 132503030833297) (lf 12617996333166656897094) (lf 3227941)) (node (lf 963870386017198214) (lf 35737953558581) (lf 14765654176) (lf 3457383)) (node (lf 864779649611399312) (lf 11806492703664571351072) (lf 1071986469458690250) (lf 131951596797976))) (node (node (lf 13355901063) (lf 11879686285) (lf 1712209) (lf 13872528070710125199416)) (node (lf 114910844559497) (lf 63225878470707) (lf 1794139) (lf 3277107)) (node (lf 50029725442067) (lf 101717107974297) (lf 1612345848116068390) (lf 3391859)) (node (lf 100617059377319) (lf 5839052807) (lf 131957302050988) (lf 1572928))) (node (node (lf 5033287691) (lf 131403384971431) (lf 50033618231379) (lf 1056863)) (node (lf 14161207443) (lf 837769598330101906) (lf 999920078253867162) (lf 3473729)) (node (lf 981886983818403978) (lf 9150418326558640242840) (lf 62129454243881) (lf 3441021)) (node (lf 3825606697) (lf 7047094345) (lf 13577380161131920359472) (lf 136351656640566))) (node (node (lf 42333143965709) (lf 62126769446957) (lf 981902380739747986) (lf 3350935)) (node (lf 30238247673875) (lf 1499191) (lf 1826911) (lf 3424599)) (node (lf 18143888220177) (lf 102816283967642) (lf 136904835670185) (lf 105562780467216)) (node (lf 58827831877675) (lf 129207314784459) (lf 63228563054643) (lf 126458199326806)))) (node (node (node (lf 1543626759) (lf 1053944578930204810) (lf 14027432077) (lf 13724918087124272185396)) (node (lf 95667176464518) (lf 132504104607889) (lf 122609976631495) (lf 3211559)) (node (lf 48930482233367) (lf 35737953558553) (lf 194621209362531) (lf 3211625)) (node (lf 1482921) (lf 12953518256) (lf 1071985919098699946) (lf 102265050841116))) (node (node (lf 84122371432583) (lf 1433647) (lf 7583965201) (lf 16712106216)) (node (lf 7674638256168252850316) (lf 11289920813158069854226) (lf 12765570287955625000986) (lf 3424567)) (node (lf 50031738707979) (lf 136902151184567) (lf 131407277777063) (lf 3309941)) (node (lf 127005875314855) (lf 118210990497927) (lf 16175194343) (lf 1917034))) (node (node (lf 10403029131) (lf 1071953480082866318) (lf 50033618214931) (lf 1056889)) (node (lf 15944596496403) (lf 3825639475) (lf 1810525) (lf 3227973)) (node (lf 51129505521691) (lf 33539064487963) (lf 66528037642281) (lf 3383707)) (node (lf 12416524455) (lf 13490512009) (lf 132507057856721) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 1744981) (lf 3514795)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 1827035) (lf 3391835)) (node (lf 1297054836503805968) (lf 4094124085) (lf 1117024664621220008) (lf 128652524994576)) (node (lf 58827831861259) (lf 128657491853515) (lf 1666395090623021106) (lf 126458467762266)))) (node (node (node (lf 9597689991) (lf 4094009387) (lf 8707854109071898132620) (lf 136905641074869)) (node (lf 44532435656719) (lf 8855301943827497320592) (lf 122060220711062) (lf 3244331)) (node (lf 101715631349911) (lf 35737953542169) (lf 16242229475) (lf 3457387)) (node (lf 30239724216359) (lf 178126521466952) (lf 7315742765) (lf 126454307012636))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 14027432081) (lf 16712007864)) (node (lf 3422740499) (lf 133602945179827) (lf 121510733439179) (lf 3359035)) (node (lf 102814874558603) (lf 106115288703129) (lf 1071984270166999206) (lf 3424633)) (node (lf 127005338427527) (lf 117661167575174) (lf 16040911023) (lf 105564793733166))) (node (node (lf 11476787339) (lf 35737416622125) (lf 133605092925651) (lf 8658034753)) (node (lf 117108257235091) (lf 7852236853) (lf 6241820701) (lf 3359055)) (node (lf 121506572181645) (lf 1414163272302936090) (lf 136905372803303) (lf 3506559)) (node (lf 15637815465) (lf 1044949476249747592) (lf 1085498367919587536) (lf 117660629778496))) (node (node (lf 918828891648401546) (lf 106114751783081) (lf 14832804051) (lf 3244315)) (node (lf 100615582834823) (lf 101717107957911) (lf 14967087265) (lf 3539291)) (node (lf 10805813401) (lf 4362575917) (lf 1630362445917470794) (lf 1245208)) (node (lf 102816082665643) (lf 1679437) (lf 133605898215603) (lf 128658296356966)))) (node (node (node (lf 10134610055) (lf 7315365933) (lf 1504253957957566534) (lf 2039929)) (node (lf 114908697059469) (lf 32439284441139) (lf 48934106505241) (lf 3457327)) (node (lf 828750302635278472) (lf 66524816023593) (lf 57731273482279) (lf 3457393)) (node (lf 56628540203047) (lf 14228750536) (lf 132507057873069) (lf 136349911810076))) (node (node (lf 900812294652502150) (lf 97318524510375) (lf 132505178546321) (lf 1711438234930479196)) (node (lf 12013707411) (lf 102816619585683) (lf 122610245066907) (lf 3522875)) (node (lf 120409073868939) (lf 136902151184553) (lf 1071983720075411622) (lf 3219847)) (node (lf 1035927981128999046) (lf 5436416071) (lf 62129722499121) (lf 119858981978166))) (node (node (lf 13624500363) (lf 35737416622097) (lf 120410953375891) (lf 3227907)) (node (lf 810733705035423890) (lf 16443154611) (lf 14832853149) (lf 3490127)) (node (lf 990879889489084556) (lf 12550815914) (lf 136904835915945) (lf 1179664)) (node (lf 8560118009301034123400) (lf 7181393995) (lf 1085497268139327664) (lf 131954281152576))) (node (node (lf 1140973575) (lf 132504104607919) (lf 14832803989) (lf 3293473)) (node (lf 118209782145159) (lf 101167352135830) (lf 122060556337312) (lf 3309923)) (node (lf 106113677861009) (lf 1581121) (lf 131407546245323) (lf 117657945423896)) (node (lf 129205167038635) (lf 7315529805) (lf 1099011914909499570) (lf 131957099724906))))) (node (node (node (node (node (lf 1204363) (lf 136355683172466) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 13758980237) (lf 7852679221)) (node (lf 96216999387271) (lf 106114751733905) (lf 12617996333166656897046) (lf 3260709)) (node (lf 963870385950048390) (lf 31339772813337) (lf 1859683) (lf 3506535)) (node (lf 368681) (lf 11806492703664571285536) (lf 1071986469458690218) (lf 136349643374616))) (node (node (lf 13356032135) (lf 15906250925) (lf 7583965261) (lf 13872528070710125068344)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 51133398278171) (lf 3522869)) (node (lf 50029725442059) (lf 136901614297269) (lf 1612345298024710182) (lf 3424627)) (node (lf 96218610196615) (lf 6912794631) (lf 130307833036972) (lf 1753174))) (node (node (lf 2885902347) (lf 131403384971407) (lf 63227757764691) (lf 25636634718)) (node (lf 12013756563) (lf 1089971177462849682) (lf 999920078253801626) (lf 3522881)) (node (lf 981886983751221386) (lf 9150449853405299277976) (lf 66527500755017) (lf 3473789)) (node (lf 7046832169) (lf 7047159881) (lf 132507192074449) (lf 105565599039546))) (node (node (lf 86321394720907) (lf 62125695672337) (lf 1089988771796639890) (lf 3416479)) (node (lf 47830433718291) (lf 31339772796967) (lf 6376087639) (lf 3490135)) (node (lf 35736342732825) (lf 35738222026805) (lf 1117024664621465768) (lf 117657408552976)) (node (lf 32438747488267) (lf 120410282221707) (lf 1666395641519816786) (lf 128657222615126)))) (node (node (node (lf 2617368583) (lf 1053944579064422538) (lf 15906611405) (lf 136905641320661)) (node (lf 95667109314694) (lf 7084346957107568115856) (lf 118211661586583) (lf 3326247)) (node (lf 48932092846103) (lf 66524816023607) (lf 194621209395299) (lf 3342697)) (node (lf 1482925) (lf 12953518240) (lf 1941613) (lf 105563585773596))) (node (node (lf 92918464454791) (lf 26941189349415) (lf 62127843418129) (lf 136905574121656)) (node (lf 7674638256168252850312) (lf 11289920815357093109778) (lf 12765570287955624935450) (lf 3473719)) (node (lf 10404224881745549475850) (lf 101717107875993) (lf 128108608413863) (lf 3342709)) (node (lf 127004935774343) (lf 127007083520135) (lf 16175194287) (lf 1966192))) (node (node (lf 11476770955) (lf 1071953480082833550) (lf 63227757748243) (lf 1056881)) (node (lf 29139004497941) (lf 4094074931) (lf 6241869909) (lf 3293509)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 13282160193960348811304) (lf 3408255)) (node (lf 11342766217) (lf 15638077641) (lf 132507057856689) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 106114751783085) (lf 5973385299) (lf 3547567)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 1827031) (lf 3440987)) (node (lf 1297071879269613592) (lf 4094124077) (lf 1925227) (lf 131951059927056)) (node (lf 10994520702001000833034) (lf 119860459298954) (lf 134706483716307) (lf 128657491050586)))) (node (node (node (lf 10134560903) (lf 7315234859) (lf 5436432455) (lf 136355885498548)) (node (lf 44533509398543) (lf 8855301943827497287824) (lf 66526426882133) (lf 3359023)) (node (lf 720660063086346376) (lf 66524816023605) (lf 16242262243) (lf 3375473)) (node (lf 56628003282983) (lf 1679561) (lf 7584194637) (lf 128653330300956))) (node (node (lf 110512261177481) (lf 1360113478899417102) (lf 132505178579089) (lf 136905574121656)) (node (lf 3422773267) (lf 102816485367955) (lf 121510733439131) (lf 3391803)) (node (lf 120407060603019) (lf 136902151184565) (lf 8781695141208057757862) (lf 3449251)) (node (lf 127005875298439) (lf 126457260597382) (lf 1080995317913796782) (lf 131953073193006))) (node (node (lf 13624270987) (lf 62125695688749) (lf 133605361361107) (lf 8657969217)) (node (lf 117108525670547) (lf 93091568025198314593337364) (lf 6241755165) (lf 3408207)) (node (lf 720662262378037388) (lf 1414162721943142426) (lf 132506789404873) (lf 3539327)) (node (lf 12416524425) (lf 1663051) (lf 1085498367919587504) (lf 119859653066816))) (node (node (lf 918828892453707914) (lf 97318524493969) (lf 16443416787) (lf 3522845)) (node (lf 118207768879239) (lf 101717107859607) (lf 14966988961) (lf 3318163)) (node (lf 106113677893777) (lf 4362575901) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 96218878664843) (lf 5436448843) (lf 134156727894226) (lf 131956831289446)))) (node (node (node (lf 11208351879) (lf 11879686315) (lf 1504253957957566478) (lf 66528306077753)) (node (lf 114908697059465) (lf 63225610018867) (lf 66526426882073) (lf 3506479)) (node (lf 828750302635262088) (lf 66524816023577) (lf 57731273252903) (lf 3482023)) (node (lf 56628003266567) (lf 1630279) (lf 130307900154029) (lf 1425454))) (node (node (lf 1138699) (lf 131403519221931) (lf 16174948497) (lf 1711438234930479164)) (node (lf 14161191059) (lf 133603213631667) (lf 120410684874907) (lf 3350935)) (node (lf 837755303000948874) (lf 136902151184537) (lf 1908841) (lf 3375485)) (node (lf 1384489) (lf 5973286983) (lf 13577380161132188991568) (lf 126456051843126))) (node (node (lf 7453250302387237781643) (lf 62126769446959) (lf 133605092909203) (lf 3285391)) (node (lf 954862087250813074) (lf 12416622741) (lf 14832803997) (lf 3539279)) (node (lf 990878240020267148) (lf 12550815898) (lf 136905372803273) (lf 95667175669776)) (node (lf 1400875) (lf 6107521035) (lf 1990771) (lf 133053792796736))) (node (node (lf 3154255887) (lf 132503030849681) (lf 16443416725) (lf 3326241)) (node (lf 819738705199775878) (lf 101167352037526) (lf 14899970208) (lf 3342691)) (node (lf 10805780625) (lf 35738222010417) (lf 130307900334251) (lf 119856968712216)) (node (lf 129204227498123) (lf 7315628109) (lf 133605831098546) (lf 133056611369066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed2404c45b0921 0x1d923dac26104da 0x1d7e3da875f04be 0x1a6a380c74d0e01) (w 0x202e38187b58e6e 0x1b1a406c74d0d81 0x4841af46c78cde 0x204639b8734901f)) (q (w 0x1cd639a87370e35 0x1a5a409c5110a65 0x150431148158e9a 0x19c43a58646902f) (w 0x206e3a6874a9033 0x1c1235ac74d0d69 0x207e293881d8cd6 0x208618081cd05f9))) (q (q (w 0x191c40dc81b0e65 0x1a5e40686969047 0x1c5a412c1d10ad9 0x17143a588278e9a) (w 0x80c12848298c8e 0x20b60ce82349057 0xbfa417c1df06c1 0x1c5a418c0f50362)) (q (w 0xafc1ae4833902a 0x20de12f8388906b 0x1d5a41cc7550c8d 0x1e8a41dc6470cde) (w 0x125241ec79f0406 0x7a411b483f81ee 0x210e3cf87a31083 0x22422c6210b89)))) (q (q (q (w 0x1cec35148478586 0x62415686810d47 0x212618782ea855b 0x186a425c36b0705) (w 0xdb431f484d85c2 0x1702427c64d0c16 0xf2428c25b0a9a 0xf2424a48538032)) (q (w 0x93402b858890ab 0x215e0fc82730b3a 0x8e242cc2d90589 0x13b427f485b8d36) (w 0x217e338873e90bb 0xe4a430c71f0db5 0x10e428148638512 0x1b7637c86dc90cb))) (q (q (w 0x19a4356469f8d3e 0x1d043a186c290cf 0x22435c38710d3 0x1baa436c131026a) (w 0x19b435d486f8e9a 0x21c63a186b68d77 0x1cfa35dc6bb0de5 0x1994368487390de)) (q (w 0x21de345839510eb 0x1aca3a8c7510c8d 0x89c1c8483b9076 0x21ee0d9824a90f3) (w 0x21f627484eb0fc5 0x50a43fc66b0d39 0x1e9a0a1c145000e 0x1d34354414589d6))))) (q (q (q (q (w 0x19b633686b08d53 0x1b82358c7370dc9 0x1b9639986e18e9a 0x22062e2866f0e41) (w 0x191c34e871f0ea5 0x1a82441c2390d3b 0x9bc1c848858cde 0x22260d98300910f)) (q (w 0x642445c7430e81 0x197c352488d84de 0x1a2a157c687055e 0x94232fc1890cca) (w 0x13bc325466580a6 0x1a2e09e83608d0f 0xd72352c2751119 0xd72446c38d043e))) (q (q (w 0x22447c35f00b2 0x117424948918402 0x225610185889127 0x161a44bc27d0719) (w 0x1d3436a48998a22 0x1bb63a186ec9137 0x19343f046e38dc6 0x112c3d4489d8ca2)) (q (w 0x1ab63da86ac913f 0xe3a3dac2830721 0x228e19588a18302 0x14ea36cc7370db1) (w 0x942452c1b30b6a 0x20343a548a78366 0xddc3a5c647070e 0x22a62a08524901b)))) (q (q (q (w 0x1924100866506c1 0x22ae28487ac8ccb 0xb6c07048ad8f62 0x22be100824c81c3) (w 0x17642eb83cf0ad5 0x1d5637c87549163 0xbf2459c2b106b9 0x1c7245ac0f1057a)) (q (w 0x162428b48b78cd6 0x102c2d448b980b6 0x1c463a687109177 0x22f61b881e906a9) (w 0x22fe0c5818f0689 0x1702460c25d0711 0x1cdc39348c39066 0x29a35cc6b90e4f))) (q (q (w 0x1c8a462c04f00aa 0x102c2d3474d8e9a 0x764463c5db0bae 0x232e337872a9193) (w 0xe12466c1d3051d 0x1d0c35548cf90d2 0xa6c1ae46ab8e4a 0x217c39148d183be)) (q (w 0x217e16c835e8e47 0x8ea469c21f0321 0x1cec32c46ad8d5a 0x624000868111ab) (w 0x7ae0f181eb11af 0x1c9246cc6030f65 0x7a411d47258e86 0x200418787da91b7)))))) (q (q (q (q (q (w 0x8dc34b838691bb 0x196c32c800091bf 0x196e44587188cb3 0x83238cc6030bd5) (w 0xc3c3c348e1843e 0xa241c64787861a 0x1f4c0f487b891c7 0x23960ce82ee8f73)) (q (w 0x1af2473c3130ee9 0x674293466f8cde 0x1ad635a873e8d7b 0x1632474c66b0d5d) (w 0x17aa475c05900b6 0x15c2c648ed8d56 0x209c36a48ef80aa 0x1c7433586c48dab))) (q (q (w 0x209e18787a48cd7 0x1c52478c13b0989 0x23a438247158e3e 0x23a615283528e0b) (w 0x1c4a479c1e90af1 0xca41c648f58e86 0x23e6337835091ef 0x1482419c833046d)) (q (w 0x9743b748fb8a7e 0x8b412f87b78f6e 0x1ede3af87b691fb 0xd9247fc5910c85) (w 0xc4c3f0490183be 0x15ec20c85269207 0x199c33487130e06 0x7a411d86990d36)))) (q (q (q (w 0x116c26544198a12 0x19a62c885c28ccf 0x8e234cc7370e05 0x136c1ce469b9186) (w 0x1cde26c84fa8e27 0x17b2461c3710f1d 0xa62465c6b31196 0x7542b54905831e)) (q (w 0xe72483c5d50bb2 0x13ec24a84010792 0x242e0c583469213 0x1862486c4750739) (w 0x243e316863505c2 0x189a389c4d90e25 0x62c14a4911893e 0x14243ed4295852e))) (q (q (w 0x1c1417742978fb2 0x180431649138a4a 0x170431e853f122b 0x245e32287170e7e) (w 0x15a248cc2d90685 0x246e316863103b2 0x74c48ec1d50c69 0x248638a8578923f)) (q (w 0x22ea491c87f046d 0x2204350487990f2 0x7340dd46a18a82 0x2496180888185fa) (w 0x6340c782930721 0x19c439f8642924f 0x446a86ca8ce3 0x16cc28948d5872a))))) (q (q (q (q (w 0xa8c46b49298b6a 0x10e41ce429d853a 0x24b615f83009257 0x24be281840909fd) (w 0xe3a498c2bf06c9 0x21dc0c449338652 0xde01b839c90ef 0x17da49ac45b0925)) (q (w 0x115c262893788f6 0x18b40ec86309273 0xabe15781889277 0x131244cc5b11131) (w 0x17fa49ec4cb0806 0xacc17e493f857e 0x191c40d86268567 0x1d3a4a0c6031037))) (q (q (w 0x191c25589438dda 0xf641ef88d4928b 0xf3c1e4853a87b3 0x252628885f6928f) (w 0x1314260805b07e1 0x19441bb83849297 0x13fc0bc8440929b 0x253e1cd839909f6)) (q (w 0x1baa4a8c40f0b4d 0x15d2338c4ab0ce2 0x15542ed46eb8b22 0x1d4e3a9864692a7) (w 0x14fc2ed471f8e3e 0xe24314895584a6 0x10cc4954957863e 0x175411389509257)))) (q (q (q (w 0x7dc0c849598bb6 0x256e0da81a90012 0xf24aec2dd06b9 0x257e05880ad002a) (w 0x17e24b0c2690b81 0x15344b04963857e 0x259614d85fa92c3 0x1b9a41dc83b05d9)) (q (w 0x1c7c36d466d8cda 0x25924b3c4230db7 0xcf40c849658c02 0x25ae18182ec92d3) (w 0x14d24b6c2071261 0x1d3c323496f8ab2 0x1d044b9c74312e3 0x191c3aa86e692eb))) (q (q (w 0x25de11182088eab 0x25e60d5832f05fd 0x1d063a087430e9d 0xe523a1c9750c79) (w 0x1cfc31f46d18da2 0x25ee1cd83ee8e9f 0x6442d481af12dd 0x25be2e6862c835f)) (q (w 0x190a373c6f90dcd 0x211a3a0c6470e82 0x5fc281497d840e 0x2606003820892ff) (w 0x191c1ab866f0ead 0x26161db84909307 0x1aca39ac7350b7d 0xc4c41d46b38d92))))))) (q (q (q (q (q (q (w 0xdc43a0498781d6 0x124401284928e83 0x262e19986309313 0x2aa4c6c37106a5) (w 0x26244c2402f805e 0x9c01282fe930b 0x26461988634931f 0x16fc38ec71f0e39)) (q (w 0x264e41188168e3f 0xbf44cac0230375 0x6344ca499785f6 0x12124cac2fb05fa) (w 0x102c27d49998746 0x208c314499b881e 0x1bec39d86ca9047 0x16ac32546cb872a))) (q (q (w 0x267e2a08520933b 0xbea4d0c1d305fd 0x9418049a38652 0x73431a49a58a7a) (w 0x14d24d3c55d0a6a 0x26ae2ae89a9835a 0x26b630882b50bf1 0xe524d7c5b10c95)) (q (w 0x196c31e46cd8d9a 0x9c1da49b18b7e 0x26d629989b38a6a 0x209629988250a79) (w 0xd5435bc9730d6d 0x26de2aa862c92e7 0x140a4dcc4770c59 0x136c26049bb82c6)))) (q (q (q (w 0x7442b449bd87ca 0x19024e0c635137f 0x1b3c1ca49c38c02 0x271628385f68d9f) (w 0x17dc2ff82dd0c35 0xe5443a868e938f 0x1a3e37c86f2872b 0x241a379c13d0995)) (q (w 0x36c24046f98b56 0x161402e83ee90eb 0x1adc1a949c98b0e 0x1b6636c87028d6f) (w 0x1c0e32389430959 0x192a4a1c3a30839 0x30c00449cb89da 0x273e2aa85d4939b))) (q (q (w 0x274617e802305f5 0x214a4e9c32d0c61 0x2f40704853839e 0x199e278866681c3) (w 0x13ea3dbc37d0f6d 0x194c40b49d589de 0x25e607a8978902f 0x214242bc5af10ad)) (q (w 0x13bc39b48518ca6 0x253e26f894e8e6f 0x2406c6511019 0x198c00046618cc2) (w 0x632e80008cc7 0x62232ec6810311 0x1a140c446818d06 0x62634481888d07))))) (q (q (q (q (w 0x191a16bc6a705ad 0x1b2433946478eae 0x19de36486768ce7 0x1bea16bc6c905ad) (w 0x1cec34846858e76 0x1a4639e86928d13 0x2340c73d0d01 0x1cc434140018e62)) (q (w 0x1a4e39886cc8d07 0x198233ec6f70cf9 0x1bdc36746618dee 0x19fe35f867e8d4f) (w 0x212a331c6bf0cc5 0x16445c46bf8ca2 0x126c24b86a68d93 0x1b3e0db82c48d9b))) (q (q (w 0x32c00483b108c9 0x1bee1ee89428def 0x1b5a398c5c70c59 0x4a44c646d78dda) (w 0x1cf617a88588e77 0x12c23abc0190375 0xda41c2484b87ba 0x250e1ee89449173)) (q (w 0x17e24a2c40f0bb1 0x21da4c6c4650196 0x152443b43c38786 0x16410545478a8e) (w 0x14062892493af 0x276e064835e93b3 0x12b24eec8190d81 0x277e4b886ed101e)))) (q (q (q (w 0x6424f0c71d0b85 0x1b9424349e38512 0xa0c4f146e58c4e 0x279635982ec93c7) (w 0x17fa49bc475126d 0x192a4f3c5f908ee 0x89c2d349e98b5a 0x5624f5c5d50bb6)) (q (w 0xdd432f49ed809e 0x190c43984ae93df 0x27c61b884d30252 0x23524f9c60f136d) (w 0x21da4fac3a50742 0x110c4e249f78a96 0x27e60bc8504938b 0x1bfa4fdc1b705fd))) (q (q (w 0x1b6c20f49fd8cc6 0x27fe0bc85008db7 0xe22500c65b0c7d 0xa0c0c84a0393ba) (w 0x281e22185fa940b 0xbea504c42d0b85 0x28363178a0b8a56 0x2782507c55512b1)) (q (w 0x72c17d49e18b22 0x284e15f835e9423 0xe4250ac4010981 0x222c3204a1784a6) (w 0x1f41d384209433 0x28764ba86409437 0x12b250fc6c70709 0x3ac3724a2190e6)))))) (q (q (q (q (q (w 0x288e23d891a8dcb 0x19c62c883dd0ce1 0x25a2512c4ef1309 0x27741c24969866e) (w 0x2886510864093bb 0x190439d85e30959 0x28a62c78584944f 0x21ae1bb886b0c81)) (q (w 0x1634515c2230b51 0x28be0718494945b 0x1b92518c01f0011 0xe841ec46e58626) (w 0x28d630085e69467 0x28de340870d0a9d 0x261251cc44109f5 0x3040044a3b88a6))) (q (q (w 0x28fe07a8116947b 0x29062cc859710ed 0x252c4dcc5c71371 0x29162aa89b49487) (w 0xc0c523c6010c61 0x289a525c6411493 0x1712513c4d30252 0x2762526c3890cd6)) (q (w 0xa6c1af49d98196 0x57405d80de949f 0xcac1c74a5182c2 0x2724201858494a7) (w 0x17140e2862494ab 0x164431e4a578a9a 0xe7c221849094b3 0x1244062846894b7)))) (q (q (q (w 0xeac2994a5d892a 0x2986184862494bf 0x298e2ec83cf0bad 0x204a532c4170a41) (w 0x14444e348138b62 0x1224006842294cf 0x14442c2400d874a 0x1072535c5b114d3)) (q (w 0x642536c3fb07f2 0xba41554a6f8396 0x29c6143819085d3 0x29ce2cd83e50b09) (w 0xe4a53ac4f10c95 0x1141f1428d851a 0x1252022c421083a 0xfe42ba43e3873e))) (q (q (w 0x197c38743f987fe 0x29de1d5849087ff 0x296253cc937138d 0xfac2634a598c06) (w 0xcc0ee4a7b827a 0x4f41f584c883bb 0x14f41e5853494fb 0x2a060c581b894ff)) (q (w 0x265630d884d1329 0x144453484031391 0x2a161d884949507 0xd82543c3ad0739) (w 0x2a2e1038a89826a 0x22546c6c10711 0x2a3e07b80f381e6 0x26f426380c908cd))))) (q (q (q (q (w 0x13b41cd84db07ca 0x9a418e86be9523 0x2a561b5874a9527 0x119254bc443138d) (w 0x276a54cc3ef000e 0x9a41c149db8196 0x182c3048a41063a 0x16a254dc6430c82)) (q (w 0x2a762c6858503fa 0x2a7e21385970b7d 0x2a861cc83c914b9 0xe5c2d6855713d5) (w 0x2a961f884c69547 0x28aa553c2bf05f5 0x28ae2c2858d081e 0x7c6341869503e1))) (q (q (w 0xe3a341c3ad0929 0xcb41c64695867e 0x14cc01381b89553 0xb641644aab8a6a) (w 0x283a556c30105fe 0x157c1ce4a0f8b5a 0x297e2ad8a5e955f 0xe4a558c0fd1509)) (q (w 0x11ec4874ab3867e 0x2ade2aa89b7156b 0x2ae61cc855f121d 0x64255dc90d1309) (w 0xd040c84abd83a6 0x2b0619f8634957f 0x1312561c36b0709 0xdac1c341338266)))) (q (q (q (w 0x73417b81b8958b 0xbde24a85390046 0xd741b080c7058d 0x2b262d88514958f) (w 0x2b2e1cc83cf121d 0x7be32e868903dd 0x2b363a887270bcd 0xc02514c3d71451)) (q (w 0xc9c3184acf857a 0x2b4e158835e95a3 0x64256ac9a70321 0x100c4ea4ad78662) (w 0x63430c4ad98802 0x112c4cc4adb8ad2 0x184456847558eaa 0x233e46786409333))) (q (q (w 0x2aaa568c1fd06b9 0x11842ff4add934e 0x2b8614285dc95bf 0x27ea571c5b70c95) (w 0x10241ce49fb81ea 0x184415c85fa95cb 0x2ba640e852095cf 0x29a575c29b05d5)) (q (w 0x26342fb4aed80da 0x2bbe15f8996931b 0x297e28885b114bd 0x2bc628786850cb9) (w 0x18c2513c371144d 0x15540dd4af38c2a 0xa142ec4af58ac2 0xf3c3164af78b3a)))))))) (q (q (q (q (q (q (q (w 0x2bee181863295f3 0x17a231bc6010c6d 0x190257ec607053e 0x9a432f4aff8c06) (w 0x6642914b0184ca 0xb341564b038a92 0x2c1e196838e960b 0x11c4353872d0c19)) (q (w 0x3ec24942d585aa 0x183c2fb447188be 0x18f2584c4550e5b 0x176a16ac64305aa) (w 0x6401d4b0b83a6 0x2c3e426838e961b 0x2432588c2c306c9 0x1184099490d8806))) (q (q (w 0x15741a086348267 0x2c5622584869627 0xd7a58bc44b0909 0x1b8c2454b19908e) (w 0x1aec1aa46e38956 0x2c6e14d82fa8d77 0x18d258ec6b305dd 0xcf431a4b1f8716)) (q (w 0x2c8e129838c9643 0x2902592c37b10ed 0x12b2593c60b0c12 0x291c3204b298252) (w 0x2cb628888249657 0x2cbe01180c50011 0x2cc632e868903e5 0x1f12599c20106c1)))) (q (q (q (w 0x80c1b247c5863e 0x2cde288858c966b 0x12ba59cc3710c85 0x15345204b3b87ba) (w 0x165c2e14b3d8a96 0x19ae3358668967f 0x2d0618b83730709 0xdcc1c282d30c81)) (q (w 0x95412c865c9687 0x138426f839c968b 0xd9c18a8384968f 0x95412c818886cf) (w 0x13841bb878a9693 0x2d2e043824e8f17 0xd825a6c5070a65 0x17441264b4f8406))) (q (q (w 0x93a5a8c203112a 0x9325a9c52b0ba6 0x23841284b5584e6 0x6a429a48e1849e) (w 0x2d661ee857a96af 0x16342c3840507dd 0xa1c19d839296b7 0x2d7e19a838e96bb)) (q (w 0xd7a5b0c2810721 0x2ec0b04b638586 0xf4c4af4b6582ba 0x6f24afc0b103b6) (w 0x14445164b6783a2 0x18442fc4a2d94d2 0x8424a4b698572 0x27164e286ea96d7))))) (q (q (q (q (w 0xd725b6c1a90495 0x22f25b7c361018e 0x38c4f24b718252 0x2dce1b8878893cb) (w 0xdc445e86b511fd 0x2ad655a862c96eb 0x2b6e4878adb1235 0x1aae2f386ab05dd)) (q (w 0x2dde2488b2f0929 0x1c1617787050a4d 0x2de60c582731161 0x20ca5bdc885046d) (w 0x192a419c66903d2 0x11d45724b7d89ca 0xb12572c4cb098e 0x2dfe2ff85f705ba))) (q (q (w 0x17fa5c0c45b0bfd 0x2e0e22d85f705ba 0x17fa5c2c21511ad 0x2e1e22d8b83058a) (w 0x19ae136866b1589 0x130a5c4c5af0499 0x6cc17f4b8b87e2 0x2e3e11185d6971b)) (q (w 0x14cc29e81d10371 0x16344bb85849723 0x73416482fc92ef 0x2e4e55681bb031a) (w 0x2e560cf819711ad 0x17aa5cbc5090bcd 0xa942f546b98d72 0x2e6e2c785889733)))) (q (q (q (w 0x14fc3008a010b81 0x1972500c6350c62 0x1c942f546898d12 0x2e7e4428234973b) (w 0xe325d0c2a505d5 0xf2c24a4ba38506 0x2e9e1178350974b 0x17aa5d4c5ab12ed)) (q (w 0x219c39382ed1492 0x7c010853c9757 0x2ebe12e8ac4975b 0x2c6a5cdc1df1735) (w 0x19bc11a83510326 0x155429a4b1b910a 0x2ece47d862c9763 0x18fa5dac22b0321))) (q (q (w 0x18c46b4bb78b22 0x3340a7406380c2 0x14242f44125824a 0x2eee2af85d49773) (w 0x15f62be84bb0c95 0x10162c384050b19 0x1e925dec07f0eb9 0xe8c2104bbf84be)) (q (w 0x2f0e26d84c69783 0x8ea5e2c42d0b89 0x6744414bc78d3a 0x2f260b081409107) (w 0x2f0e27683e51785 0x2f2e2d5859d0b0d 0x2f361b0805b07dd 0x10141ce84570b1a)))))) (q (q (q (q (q (w 0x24ec16c819103fa 0x17e4065863110b2 0xed45c84bcf8bee 0x26325e8c3ef0006) (w 0x2f322bec5f70afa 0x2f3c1cc857d08b6 0x7f4202858d0b0e 0x18c416c819110b2)) (q (w 0x17e42fb80cb1276 0x2f3632785be8afb 0x13ec281815309c5 0xe5c42c8361179f) (w 0x246c22d83cf0732 0x21640fe8bcb0b62 0x24ec31882d90322 0x18b42fc85f70196))) (q (q (w 0x1e225e9c57d0c92 0x1e9a5eac7a5129a 0x12dc27d4bd78746 0xf3c5e9898d06c2) (w 0x19242d8891b0732 0x6440fe8bcb0afa 0x24ec316885905b2 0x17e42fb80cb0c62)) (q (w 0x23e647c864697a7 0x16d40de4bd986d6 0x28c25edc24d0492 0x28c6126824b00a6) (w 0x7d45eec36116de 0x1eaa5f0c19117bf 0x11d42344be38746 0x1b5420f4be5896e)))) (q (q (q (w 0x2f9e216875c8dab 0xc025f4c1f50321 0x2de25f5c1b101ea 0x279c4264b798b5e) (w 0x16bc1254bed8bf2 0x2fc601d811697df 0x2fce2c7850d0ae9 0xed25fac0cb0995)) (q (w 0x144429e4bf794fe 0x1f641d187d497f3 0x2ff606485fa97f7 0x2ffe0e981cd0495) (w 0xfc2600c47508c9 0x2382601c4cb127a 0x192a602c25103f2 0xb641ae4c078b66))) (q (q (w 0x74c0e682489813 0x303627189d49817 0x18a607c92b0bb5 0x1bfc286402b8056) (w 0xf7420e4c118cbe 0x302e6058bda9827 0x14ea60ac5b316b5 0xb1c1af4c178b62)) (q (w 0x180c3ff4c1990be 0x16ac2d685129837 0x307e1638364983b 0x308627f892f09c5) (w 0x20aa60ac2031829 0x80c2c6482b8b66 0x281e3008a069847 0x30961cb839909c5))))) (q (q (q (q (w 0xcf41c94c2789fe 0x30ae29a87aa9853 0x1eb25fecbfd16c5 0x133427f4c2d8b22) (w 0x16bc10188c6985f 0x12dc6004c3197de 0x13b427784649867 0x124c4c480fe986b)) (q (w 0x2eb40da824e986f 0x30ee0d38b4a9873 0x7d410080090322 0x21c0428008987b) (w 0x30f661e824d187f 0x69c620c0870491 0x10ec1ce41a784ee 0x8c1274c43886a))) (q (q (w 0x311e3248c45803a 0x2732624c2230321 0x312e17f82fb188e 0x9e4626c2730321) (w 0x89c2d98bde989f 0x314e0fc8bca98a3 0x18c430c83991381 0xb441fd83c29383)) (q (w 0x18f42df8219038a 0xf0e32785c10c7e 0xd7a5a6c39f1699 0x315616e895d00b2) (w 0x192411182270495 0x93c02a820c98af 0x316e2a085c098b3 0x17c428a4c5d84be)))) (q (q (q (w 0x318601a811698bf 0xb3616680b505d1 0xba61cc892b1545 0x175a631c4ef0929) (w 0x1b6a632c5550b5a 0x252a36dc4e907ba 0x16c09f4c6789da 0x31a649584fa827f)) (q (w 0x31ae6348649181d 0x1eaa636c3dd0f51 0x10f41ce4c6f915a 0x1b6636c852098e3) (w 0x11a452e8005076d 0x193c2c8871e98e7 0x31d60f485768e3f 0x6a4162800712ed))) (q (q (w 0x18444be8191035a 0x14442d885f70bfe 0x31e62ae853498ef 0x2ea263dc15f0f11) (w 0x6b40d482c5000e 0x25f40c885590a6a 0x29ac2c68a2d0446 0x31ea5d4c5110b62)) (q (w 0x163c2d489f10452 0x46c473862498fb 0x180427488190e66 0x1ecc32985110bee) (w 0x3206278849298ff 0xed43d78c7f0f52 0x14fc2ac81d903b6 0x8240d4853514fe))))))) (q (q (q (q (q (q (w 0x17428885b10322 0xfbc1cd89c698ff 0x2aac1e583b51902 0x1e8463f818b03f2) (w 0xaec16080bd0186 0x14442d880050196 0x76417f4c7f80ba 0xe6c37b89c69907)) (q (w 0x144402e86f787de 0x321e0af8b72990b 0x260c438812106a2 0x320c0c8822112e2) (w 0x184c23f82c50c9a 0xe7449b84570bee 0x26d40a28c8507ca 0xec41d78027004a))) (q (q (w 0x16c43d18c7f0012 0x1740ef87b30a22 0x13b449c49838536 0x1bdc28883e5073a) (w 0x260c4238359075e 0x119237bc05d0a22 0x224c1c3b5000a 0x260a63fc3b108be)) (q (w 0x22642c39d07ca 0xe5c1d789c908c2 0x17fc4f38c7f190a 0x16c42c0805d0dee) (w 0xfac00446f78a22 0x2a6654c8c8988c2 0x1312645c69f0471 0x2a644e34c8d89da)))) (q (q (q (w 0x10141cc83ab075e 0x323e28885b10dee 0x140618c810769 0x62c5e5856c9903) (w 0x241d881af136a 0x115c2fb86131902 0xe744f3858707d6 0x16c437b8405191e)) (q (w 0x134c63d4c818a22 0x193440c873f0c7a 0x11542fb860108fe 0xc028805b076a) (w 0x32043d483ef09d2 0x163c647839d126e 0x16c437b8587080a 0x2ea237bc7b30a22))) (q (q (w 0x279c22a85f70c26 0xbf25d4c5110736 0x15b455582b517da 0x320c29a4c7b831a) (w 0x6442fc82c5035a 0x271c2478c7b0c36 0xed45d4839d0b36 0xc0038205040e)) (q (w 0x1bdc2c68a6b0446 0x271a63dc5110b62 0x14441d88c7f1752 0x260c4e34ba98dee) (w 0x93c1044c818a22 0x28b40d785cf0572 0x2eb42c68a6b0446 0x14444f3839b0b62))))) (q (q (q (q (w 0x26d41da852f1902 0x14442d88c7b1752 0x184c0d74c7b8dee 0x32061cd84570bee) (w 0x1b4c24b849b0d25 0x226c3708045090a 0x1d7421685bf0e2e 0x194c0ea84430156)) (q (w 0x102c3d7856d138e 0xe741fa8a730826 0x14fc5d6801b1902 0x1e9c0a289b5076a) (w 0x163c3d9839f0ade 0x1bdc2c68a6b0446 0x31ec25285110b62 0x199c02c8ba8808b))) (q (q (w 0x1bdc2c68c7b008a 0x2aa022c5110b62 0x8ec11a8bbd04a6 0x21fc326875287eb) (w 0x814027879f07ea 0x16340ef87b311de 0x5141e683c90dee 0x11453f81930756)) (q (w 0x271a369c5110b62 0x127c37246e188c2 0x1b9417e87a08def 0x2fc08d8775093e) (w 0x193422180cb165e 0x263430089c7109a 0x51436980090dc2 0xebc1e68a7f0f4e)))) (q (q (q (w 0x1ecc02283990756 0x2b52022c5110b62 0x2a64535858d0446 0x14442d88397075e) (w 0x1b4e02286110c1e 0x1014535855d1891 0x1b4c1ce8c85136a 0x183c28885b118fe)) (q (w 0x31da369c0450c22 0x6442ae8535004e 0x14442d88a6b0446 0x25f410446e1808a) (w 0x157429a80270352 0x11428885b10322 0x9c16080088dcb 0xed244dc5351556))) (q (q (w 0xbfc1624ba993aa 0x2ea4002802518ef 0x7e444d852f0c56 0x100c372818b03fa) (w 0xe7420286e10802 0x114308860f0b62 0x321a370c5110bfe 0x1cfc31e863f099a)) (q (w 0x193c40c858f0452 0x314c0fc87af0b0e 0x14442d8818b1136 0x31c05e87a315aa) (w 0xebc0a28009108e 0x17fc370855b0756 0x16c430086110da6 0x15f2369c0450a22)))))) (q (q (q (q (q (w 0x14442fc85b1056a 0x321425d897a8dc3 0x16c460289af12ee 0x2f4a372c5110bee) (w 0x1b840c886e5057e 0x2eb401389b50aba 0x31fc0658009075e 0x16c436985f70bf2)) (q (w 0xed21d7c0450a22 0x26bc316848d0ab6 0x1141d780030bee 0xbcc31a448d8a22) (w 0xe74369c55b14fe 0x7fc202848d0c1e 0xebc15a89ab0322 0x123628885b1008a))) (q (q (w 0x269c56e8c510321 0x161c202839d0ab6 0x183c30882c512fa 0x1c00185110b62) (w 0x15f42468045075e 0x11428885b1091a 0xe741d58a98891b 0xc2d8858d080a)) (q (w 0x12344f385ff075e 0x139427d46e18a22 0x1b840ff8ad48dcb 0xebc24685f90c22) (w 0x11628885b1008a 0xebe2cd85570739 0xebc2b683971459 0x17e44f38611091b)))) (q (q (q (w 0x29ac5c88191056a 0xc02e820503fe 0x14442d8853d03a2 0x22370c0451026) (w 0x17e410480cb036a 0x226e3088b690bee 0xae400481b50411 0x25ee2fb85f90196)) (q (w 0x226c4bd86130919 0x74411185810322 0x204c28885b10a7a 0xaba246c6e1008a) (w 0xbac12b825b01ca 0x2214359823505de 0xc4c1a486250e72 0x6d43d0879f0412))) (q (q (w 0x1ecc0ef8193036e 0xfd4274869c81cb 0x155c1ce8401080e 0x39408d877484af) (w 0x12fc3d482570f5e 0x8245d6801906be 0x14fc2ef879f1722 0x29a40ef81931026)) (q (w 0xb8c30082cb091a 0x2cbc17e87b30c9a 0xb741708613138e 0x1b840c7889b12f6) (w 0x14442d880450a7a 0x1e240ba815a81cb 0x12c42558129099a 0x95e0c087a48237))))) (q (q (q (q (w 0x2044312830f0232 0x1bdc3ba811b0dde 0x3243d487a710fa 0x20f40048c8908be) (w 0x1e84072822d036a 0x110c597864d05fa 0xb7417082e3138e 0x25ec3d986010c26)) (q (w 0x144429e818f1136 0x1b8402288130a7e 0x16c42468a6907ae 0x18ac17e8b9081cb) (w 0x17cc232861b000a 0x3940c881f908ee 0x14f4597881303a2 0x1b8428885b1008a))) (q (q (w 0xfd636780088237 0x275408d44bf8196 0xe74486840107ca 0x17e44f3861b0ab6) (w 0x123453486e1097e 0x744072819103fa 0x204c28885b10a7a 0xb045c8411b808a)) (q (w 0xfd629e83f5000a 0x7f41fa811b0bfd 0x1b84072819103f2 0x14442d8853d03a2) (w 0xb12072c0451026 0x46e0c781b318a2 0x1d745de82610d35 0x14fc1fa88ef0156)))) (q (q (q (w 0x11429e81931026 0x144407285870b1e 0x1a22246c79f0b62 0x10c0f983090622) (w 0x1acc11a823905d6 0x9842e08721110a 0x2e445d680ab0eba 0x12341a482bf0f42)) (q (w 0x17e414d811b0f3e 0xe641e783d30c36 0x14fc2b787b30ada 0x204c29e81d10326) (w 0x1ebc327858f008a 0x8a41138211031e 0x3942c384050b52 0x15f2246c5b10a22))) (q (q (w 0x204c2ad839d0c1e 0x16c40728405008a 0x16c63e44bf8a22 0x12fc15f87a307ea) (w 0x115c23c887d0f52 0x279c58485f70236 0x156c1ce860f126e 0x16a4327818f091a)) (q (w 0x11429e88130f5e 0x16341eb84050b0e 0x46e28885b101ca 0x24028805b02bd) (w 0x27c43c48bd1036a 0x115422b87a910fa 0xae416d85f70f46 0x279c309864d056a))))))))) (q (q (q (q (q (q (q (q (w 0xebc3d98191126e 0x46c2aa85571796 0x114409853d03a2 0x163c2c683d7080a) (w 0x16c428880e50b0e 0x64415d89e68237 0x14f40e88bcb075e 0x3942c380451026)) (q (w 0xb6e08d85b10a22 0x16c41cc860f1659 0x12362ad839c87eb 0x32c2fb83f5138e) (w 0x39420280451026 0xb6c08d85110b62 0x186c0c785a88237 0x17e44f3839d0ab6))) (q (q (w 0x161c20282db0236 0x1444022881301ca 0xcb417d40458b62 0x142440f875281cb) (w 0xb6e22586e28237 0xfd63e9849f0ef1 0x18d225fc3cf0ad9 0xca41c94557865a)) (q (w 0x17cc06582c88afb 0xe8c292469b85ba 0x15a42e98b888d9f 0xe6c22046e1879e) (w 0x243c27d86e38732 0xb7417d481f956a 0x1a6e34d82fc9137 0x136c24883cb0739)))) (q (q (q (w 0x13b427d8737096e 0x229e2da88a68e6f 0x18fa4bdc7170b7d 0xf2c4c2497d8e46) (w 0x9bc1c649ab8922 0x2a6602a824a94d3 0xbfc17d80c30591 0x2b7621284fa95ab)) (q (w 0x2ef254cca99049d 0x1143d84b09887e 0x7540e8824e9713 0x31ee2b088c69753) (w 0x18d263ec33f1141 0x64263fc4910796 0x192a640c5130352 0x14403b4c838b6a))) (q (q (w 0x29c61408a70990b 0xea643c4dd10b9 0x310c1494c89802e 0x36408f4c8f9256) (w 0x2f960648be49923 0x29ca404c4f11011 0x16cc44a4a738b56 0x273e2d689ce912b)) (q (w 0x2d72649c17316bd 0x19445624b5d82fa 0x19a63278668958b 0x23fa57fc64d15fd) (w 0x139c58a48ff8c9e 0x2db62da8b6c962b 0x2d0237dc4e90df5 0x194c62e4b418c9a))))) (q (q (q (q (w 0x1d56274875498bb 0x2d4a5a8c5ab16a1 0x193c5ba4b53983a 0x19ae32b866a96eb) (w 0x264a63dc18b18f5 0x19344a049938ca6 0x26c632789b09283 0x295a006c4eb0019)) (q (w 0x19444674a578ca6 0x2d0e3288b42919f 0x280259fc64f167d 0x19544ab4a018c9e) (w 0x22c001808c92af 0x40c00281048117 0x40e27689bc811b 0x2c5a082c64f153d))) (q (q (w 0xb0c5fe49bd89ce 0x29663298a58953f 0x28b258bc651175d 0x13a44a14a2d8b62) (w 0x2a0e2d88a829287 0x2a52596c5b11659 0x19445ec4a958ca2 0xb6e27382da975f)) (q (w 0x2422419c64f1065 0xda43a5490989de 0x279c30d85f897b3 0x32560d88aac97fb) (w 0xe3a64bc377119d 0x14444d94c99866e 0x142429149b39026 0x9c2978b669937)))) (q (q (q (w 0x3276191838c8a5f 0x92c54c82230419 0x32861918190993f 0xe5c2d34ca38652) (w 0x329620083ee8b4f 0x329e16480050375 0x16bc0d981a51161 0x2a64044824e9953)) (q (w 0x32b600e82fe9957 0x17fa2d3c5a70ad5 0x29fc2b64caf8192 0x60c3ae4cb18a6a) (w 0x1eb265ac42d1967 0x24dc4c64cb783f2 0x32ee1ee87ac9973 0xe641cd84751471))) (q (q (w 0x15461ff85509473 0x18ba65ec47f01bd 0xb7417e4cbf8aaa 0x18bc3d94cc18c5e) (w 0x33161b88afe9987 0x331e2c384050b51 0x33263fc8541100d 0x332e3fa85411001)) (q (w 0x14f2666c3230d49 0x13dc3254bf797ee 0x33462768c82999f 0xf2669c1f917dd) (w 0x13b42634cd587a6 0x33661418aa899af 0xd7a66dc0c106bd 0x63c45989d793ae)))))) (q (q (q (q (q (w 0x23de14488f699bb 0x175a66fc0f905f9 0xafc5f64ce18afe 0x2ff40d6851299c7) (w 0x339e15f8aa719cb 0x27a2480c1211201 0x33c16b4ce989de 0x1cd639a862485af)) (q (w 0x162a675c5411789 0x33b61f58bc30b52 0xd72218c4311481 0x642677c24905e6) (w 0x11dc30c4cf18562 0x33d6301880299e7 0x33de3ce84d30fe5 0x33e6459823d0719))) (q (q (w 0xd7a67dc40107e1 0x33f609d88f10196 0xcf467fc2750719 0xd8402d81409a03) (w 0x11ec56d4d0396de 0x341e2f98c369a0b 0xd7a684c5410c49 0x2f725fac13b17ea)) (q (w 0x1452685c2030b66 0x33c0314d0d836a 0x18e0a8814f019a 0x2622066c45b0bed) (w 0xfac37940cf88b6 0x343e41880088de7 0x94232dc65b0cd1 0x2b242c54d11810e)))) (q (q (q (w 0xa1c6784ac98b12 0x4c41ad4d138502 0x2a9c01182fc9a2b 0x33c417e4d17857e) (w 0x2268cc0230356 0x31140044d1b810e 0x347e26987889a3b 0x1192690c53f1789)) (q (w 0x12e46814d23896e 0x31be63785e89a4b 0x18d2656c01f1959 0xac430c4d27879e) (w 0x6c41284d29857e 0x34b606082fc9a57 0x1dd2697c5b30b19 0x89c2c34d3181f2))) (q (q (w 0x9843ae4d33998e 0x34de5f385c49a6b 0x1ea22d3c5a7118d 0x6cc17d4d3989da) (w 0xbfc0d68cf09a77 0x6b45fb4d3d85fa 0x35062698d389a7f 0x350e326897515fd)) (q (w 0x1cfc2568a070c81 0x281e41c88190d1e 0x351645685410a45 0x28c26a3c5610aad) (w 0x1143d64a318276 0x18d26a5c7b11a93 0x188a6a6c33d0aba 0x19345208b3d0936))))) (q (q (q (q (w 0x35460c083929a9f 0x6cc5fb4d538676 0x355e15282ec9aab 0x2b5a4bec97d0bd1) (w 0x1743334d59864e 0x1ae41ab4d5b80b2 0x131c26081210886 0x1ae63248c3886af)) (q (w 0x6426aec1f516dd 0x202c11c4d5f839a 0x358603f88409017 0x358e2aa85ad1555) (w 0x244a6b2c5af0f3d 0x38c2494913833a 0x56c02680749acf 0x4a43c44d6982c2))) (q (q (w 0x304e2748c129ad7 0x107a425c4e91095 0x191a34fc2370d3e 0x16b429a4b9f973e) (w 0x24d627889349adb 0x20226b7c3cb1011 0x14a44d54d718792 0x35bc1ce89371012)) (q (w 0x116c27884c5127a 0x35ce4948a74927b 0x2e126bac64f0ea5 0x2e1611c82350086) (w 0xe1a424c29b1091 0xa8c1784d7784be 0x35ee20985a89af3 0xc19c832701fd)))) (q (q (q (w 0x336c0044d7d800e 0xbec17e802318aa 0x2e6262ac2dd05c2 0x27c01d4b998896) (w 0x12c5da4d7f87a2 0xf743fa404b80aa 0x2ed6210841f0746 0x23f647e875f0fb9)) (q (w 0x31d26c0c1d30521 0x1c1624d838b22 0x280e1878a029b0b 0x17ea6c3c27b0721) (w 0x30c2494d89857e 0x242e0c7890a9b17 0x3636327842d13c1 0x2b235dc6bb095d))) (q (q (w 0x27ba6c7c229044e 0x2c0439749ef86e6 0x364602181f28e5f 0x6426c9c9d908c9) (w 0x18326cac27104ee 0x1632169c2d30e5e 0x364411c460d87d6 0x177c56a472f846a)) (q (w 0x180c3058c109b23 0x14cc1e489b49b2f 0x8dc00781a29b33 0xc2432f400f846a) (w 0x6940c84d9b8622 0x367e100835c9b3b 0x18fa6d0c1310011 0x17026d1c5c10c3e))))))) (q (q (q (q (q (q (w 0x1a2a6d2c6250c76 0x814126468b840e 0x14f45d683b49b4f 0x2144574da994fe) (w 0x36ae38a8576915f 0x31e26d6c1b1049d 0x16cc2888c798352 0xebe1d785d89b5f)) (q (w 0x36c62c88dab1ae9 0x310a6d9c43f0bb1 0x36d628184ff09be 0x11926dbc26d1789) (w 0xbc26dcc5ff13ce 0x15c42574dbb8326 0x18045104dbd8c86 0x27cc4954a218886))) (q (q (w 0x5ce0b983909b7f 0x2db26e0c5af0c95 0x324c3524c5998b2 0xcdc318417382e6) (w 0x310c2814dc38c22 0x371e11281569b8b 0x47408f80d3020d 0x372e27a864a9b93)) (q (w 0x303a5b3c01f16cd 0x310c2824dcd8abe 0x374615286b69b9f 0x2a526e9c3351141) (w 0xf042a94dd584be 0x17026ebc5230a4e 0x32640c84dd98b22 0x23e60f488f89bb7)))) (q (q (q (w 0x2c9a4b5c0e312d5 0x78411a4ddd84b6 0x377e2d585d883c3 0x28124ffc43f13fd) (w 0xe3c6e983910676 0xcfc3184a058302 0x305c28b85389bc3 0x37962888bf69bc7)) (q (w 0x16226f3c1f90b11 0x2aba6f4c21f044e 0x2abe2ec85db0b42 0x31c6557843718e1) (w 0x2c126f5c1e906a1 0x2c161aa8351016e 0x27326f6c06d0159 0x2e3417d8a99188a))) (q (q (w 0x14246d849cd8366 0x18c416e89c09b63 0x312e54c8c4a9bdf 0x226f8c5090bd9) (w 0x7644d44df381e2 0x37d60c985249353 0x20a26fbc25f0e95 0x156c31a48298a82)) (q (w 0x158c1ce4df98666 0x23ce1ee88f29bf7 0x13fa6fec1a515a9 0x24ac2814dff82fe) (w 0x380e5b081909c03 0x8da3cdc6030f35 0x1c62702c25d00fe 0x7d44634e078896))))) (q (q (q (q (w 0x382e0d88c4a9c13 0xd82544c2011511 0x93c3cf4e0d8446 0x94c03c81930466) (w 0x383e2b085da8467 0x38461b0804f02bd 0x1af22cfc59f0b11 0x80c68846bd8746)) (q (w 0x28663008a189a23 0x384e2f985f517a5 0x31c270ac5650c69 0x7f42cf4c71850a) (w 0xe3410f83609c2f 0x386e23d8d289c33 0x230640c86c11181 0x1dda70ec2710499))) (q (q (w 0x1dea3bbc7870f8a 0x1dd23c3c7871206 0x7f45e547c581d6 0x6944d0824e9207) (w 0x38861d1811a9c3f 0x237a4ebc9d706b9 0x277246fc25d00fe 0x274400449dd861e)) (q (w 0x1eac71087ac9c47 0xddc3cc4e218f62 0x2afe19c8abe9c4b 0x27763d089dd0f65) (w 0x322e0ce8c8b1781 0x2b5235bc29b0d6d 0xc0c17f4e27835a 0x38a611c83890326)))) (q (q (q (w 0x2b1a715c5550c69 0xa146f64e2d83fa 0x38be15c89d69bdb 0xd82718cd170011) (w 0x33c44cb4e3383f6 0x38de03680a89c6b 0x38e600180050281 0x38ee1c288371c49)) (q (w 0x38f61af8a8b108d 0x1e7271fc2dd0321 0x140a34e4186ee 0x157c31a4e438006) (w 0x158431a4e45873a 0x392601d811e9c8f 0x2002725c1cf05fd 0x77c5cf47b98f72))) (q (q (w 0x195412f8a029c9b 0x388e4478e229c9f 0x171257bc64915ed 0x1ab41784b3d967a) (w 0xbf40788db88d5b 0x37de32b8df69ca3 0x1622729cd290c61 0x73429a4e5587de)) (q (w 0x4ba72bc64903b2 0x36a2000c0010cea 0x19245ad412f8c92 0x2d6e1d1899e8ceb) (w 0x226d4c0f51be5 0xd047234e59836e 0x397630886309cb7 0x6743674e5f8672)))))) (q (q (q (q (q (w 0x398e15c835e9cc3 0x1ec2732c8fb0c69 0x97c3d74e679b12 0x39ae1d187ca9cd3) (w 0x2d62736c0db02c1 0x73c3ab4e6f83d2 0x1d5e4f387b0839f 0x2e9e1528ba71741)) (q (w 0x17dc2fc80cb10b1 0x39c63088cbe90b3 0x472739c12d0cc1 0x39d61978e4b9c96) (w 0x148a739c12b1ce5 0x1844317480b9016 0x132622184c89cef 0x18f273cc3971659))) (q (q (w 0x754469487390e6 0x39f60ce8c9a9cf7 0x39fe15288d90bd1 0x45a740c9e30721) (w 0x34d43d74e838046 0x3a1644282391a6b 0x2214743c8430f59 0x3a2e3da81909d13)) (q (w 0xa4a746c2810321 0x1eba747c18d031e 0x642748c7a31066 0x25ca66eccf119ba) (w 0x27446f94e939ad6 0x1cec3d14df385fa 0x3a5e44780089d2b 0x50274cc1cb0719)))) (q (q (q (w 0x3282447c35f111e 0xe441c78281050e 0x3a760bb8b609d37 0x30a2707c2891c1d) (w 0x1eaa0bbc28702ee 0xca44314e9f9a92 0x107c03f876890c7 0x11f406f4ea1895e)) (q (w 0x284a751c15702ba 0x345c17e81010182 0x744964ea5857e 0x162c113838c9d4f) (w 0xfbc2c54ea983fe 0x3aae11080730452 0x268a6e3c38b1b8d 0x144a4d1c18d19ca))) (q (q (w 0x24b41968ce30a62 0x130a672c2bf05fa 0x25044014ead87ae 0x1ee46d888049d5f) (w 0x36c640387fb1002 0x276455680271725 0x389e0c68e269d63 0x38d61968cd91c69)) (q (w 0x1632757ceaf1009 0x15044114eb3840e 0xbec74c89969d6b 0xb2616e82c89d33) (w 0x1eb275bc99713a6 0x15644634eb9935e 0xd4a463c18b0512 0x351c71a4ebb9ad6))))) (q (q (q (q (w 0x3af60ea8aa89c6b 0x170a159c0f10565 0x15542ab4b3d967a 0x3b067478aa89d7f) (w 0x3b0e130871d1789 0x8da762c9c115a9 0x329c56a4ec7977a 0x33d45dc4ca7932e)) (q (w 0x306a5dcc8030ffa 0x180c5db4c1b8b22 0x1fe63fb87f90fea 0xafc4d7888d19b9) (w 0x1d0a446caa7035a 0x23fc3f84bb78b22 0x168c2058d8e99bb 0x392c01d45a58b4a))) (q (q (w 0xf4401e4d8f823a 0x1dc201ec0a7015a 0x76c66a4e4b80fe 0x35fe00a8d7e99ab) (w 0x33a6bdc2291af5 0x8b447e40cf89e2 0x2cde2d88b3691fb 0x2f02719c1351c65)) (q (w 0x195c6db4bc189d6 0x387e3248e1e9b6f 0x3302705c6491c15 0x16c44d94cc1864e) (w 0x336e0618cda9367 0x273241bc657106d 0x194c62d49cd8b6a 0x312e3248c4a98b7)))) (q (q (q (w 0x36d26e6c3991b99 0x139c5da4ec982e2 0x2ed6692836089cf 0x259a673c18d19cd) (w 0x13ac710496789d2 0x2cf63268b3c89d7 0x2a6a031c16500c5 0x16cc6884a9b8cae)) (q (w 0x2cee2748b3a9a23 0x280a67cc32319f1 0x193c4f046558caa 0x20145dc87f693c3) (w 0x11d41cd8aa49407 0x2442233cc0308ce 0x1e1440287e919ea 0x2ee611685b6954b))) (q (q (w 0x15f2692c21f0415 0xc8c1c7457d850e 0x182419084309c43 0x18a42e085c50c16) (w 0x14fc2ee44318c46 0x2f042908253084a 0x18a603f83a31082 0x18fc26b84d51649)) (q (w 0x1e242c88a590632 0x1ebc2a587ad0eea 0x236440d86230392 0xc6640c87330e7e) (w 0x1ebc4c989af0f55 0x1ecc3d8831911b2 0x264e24f87748633 0x1ecc18c8b258f4e)))))))) (q (q (q (q (q (q (q (w 0xbec0c984ea8633 0x1eac45685e90536 0xc0c4f487510e4e 0xc6446c899d1036) (w 0x1ecc3d389930f62 0x3632275c17b0302 0x3b2e3ae87af1a6a 0x3b2e76589e917c5)) (q (w 0x3b2c3d6804517c5 0x17ec26c884c9d97 0x1ea414d84c505fa 0x2dc41b883510242) (w 0x33943d181e9117a 0x10c2672c7ad0c96 0x1eac3d78d350a82 0x110c6728045133a))) (q (q (w 0x3b2c244848501c6 0x1b9c33787170e66 0x1d7441c86471032 0x1e243d98775093e) (w 0x60c0bd84eb0f4e 0x18a469a4ce58302 0xb0409f46298eba 0x4fe2ff84c50982)) (q (w 0x3b2e3ae8d351789 0x1eba56ec4cd15b9 0x14fc3a988b71d96 0x60c1168e350aae) (w 0x163c3144ecd99ca 0x22b40f48c751636 0x3b0476246298f5a 0x1c541b88629133a)))) (q (q (q (w 0x1e2443f8861103a 0x1d4c32387a30f56 0x5ec196822d1d9a 0x3762314cce50306) (w 0x155c69a87af0a7e 0x1d4c45b87ad13d2 0x18a46728183135e 0xcb475246298f4e)) (q (w 0x3a9647189969bb3 0xd4458d829b1a6a 0x1eb43d181e906e2 0x8b4323866f0f12) (w 0x21845e04ec1865a 0x1eac3d78d75196a 0x3b044ce8bbd0f4e 0x18a46ec818302f6))) (q (q (w 0x34d2760cce51146 0x7a41b88b1b13d2 0x191c3c487ad0f46 0x5ec1968ec1135e) (w 0x228c3148dd90306 0x1c7462d462999ca 0x38840c8471d8b22 0x218c672c7b51637)) (q (w 0x24bc22085029bb3 0x196e32d8a589d83 0x3452617cc2f1a85 0x309c2204d15857a) (w 0x1a440f94ecd925e 0x68c02485710d1a 0x133411b82391d42 0x21b400584ff177a))))) (q (q (q (q (w 0x3b3468a8ea30242 0x17142e1854d0a82 0x87c3d98503084a 0x8b41498211044a) (w 0xc8c194834905ca 0x1bb438b839104a6 0x1d4c430887f12e2 0xc0c40c8733154a)) (q (w 0xe447468629071e 0x18a41c783230652 0x1ec468f8d428347 0x294c0d141f38f52) (w 0x109459e41a38c52 0x125c1b685030d1b 0x1a464a08c2f07ea 0x2a943d987a70f62))) (q (q (w 0xe3c1c8830304a6 0x1ccc38b81a30c52 0x18a452941a39032 0x4e418c41a38346) (w 0xca4149821f06c2 0x18a4116838f0722 0x294c3148e9b0346 0xdb434641a38c52)) (q (w 0x1df43e485030942 0x2a9461789410d22 0xe3c1c8830304a6 0x1ecc40c87330e2e) (w 0x294c3d886290346 0x68e3148dd90c52 0x68a149c1d50aad 0x24ca0d1c629160e)))) (q (q (q (w 0x87c65143198c52 0xfdc1ca436d906a 0x7a43348579001e 0x10bc43b400f8b22) (w 0x182c304854d0a96 0x1f34488843113c2 0x1f4c3e783f50ec6 0x1ccc38b87c90ef2)) (q (w 0x182400743959032 0x206c2a685410a96 0x23d440c87171046 0x10c63a9887f12e2) (w 0x140c346c42513c1 0x1fd424f8eb48d23 0x1a4634888010f06 0x1f943f3859118b5))) (q (q (w 0x206438b86910fd6 0x21444278c108d23 0x1c5c3bec5911b06 0x25c447a88190e7e) (w 0x21fc4208e4b0a32 0x10bc353484f8ea6 0x15342a58189167a 0x2444411860b0c12)) (q (w 0x1f9c3b68783093e 0x1c5c348884f1002 0x1ff2217c8190e66 0xe54217876f1ac2) (w 0x2cf21cac75310fe 0x182c304876b085a 0x1c5c411881b0a82 0x33ac3c0442f9032)))))) (q (q (q (q (q (w 0x33ac3f246918eb2 0x1a44217849f0ece 0x2f02217c8190e2e 0x1fec7258691885a) (w 0x218421787eb0ee2 0x10a443b442f8ea6 0x152430586091782 0x1d4c411881b10c2)) (q (w 0x1dbc3fb849f00fe 0x10bc40287e90f0a 0xe544d78ec10776 0x177c65082110502) (w 0xc0c195836d04a6 0xc643148391071e 0x10b441941a38346 0xc6467281a286db))) (q (q (w 0x4a45ba41a38c52 0x62426b86a68633 0x127c3c143959672 0x16d43cf44298fce) (w 0x222a4c64b085f 0x16d46584629857a 0x250466447598366 0xdc43fc47679046)) (q (w 0x1f964e6879e8f07 0x1e7a2d3c5a71161 0x1dca3f5c1a31b82 0xfd61fa849f06e2) (w 0xfd43c883710f91 0x9bc13a8b1a87eb 0x161e2d985868ee7 0x13ac0d187730f3d)))) (q (q (q (w 0x1d9e3b38eae8ee7 0x13ae27587730721 0x1e7c3b9c27d0721 0x2ff467c8aa68f23) (w 0xafc3cf892919c6 0x1a943cf47c98c96 0xbec120864a8ff3 0x1e7c1c586a5056a)) (q (w 0x23fa120c1a309d6 0xfd4427c71f15ba 0x1ecc75a85410852 0x206439f87ab0f5e) (w 0xe34181832b02f6 0x68c3e4879f180e 0x1e7c64184eb0482 0x33341c842418346))) (q (q (w 0x68c1fac79f071e 0x268c4cb41a38482 0x192c15f8ce30b5e 0x68a120c99d0a26) (w 0x1c5c76541a38fd6 0x1eac38e87ac8853 0x13ae12987b30f5e 0x137c26e8aa10739)) (q (w 0x1c76497850309fe 0x18923e4c5410f55 0x1c5c3e485c11836 0x10a23f5c8190e66) (w 0x1eac3d988190a82 0x21460c184298f5e 0x15047654933871e 0x268e3d787b30f56))))) (q (q (q (q (w 0x24cc1c58e9b0851 0x294c428839094a7 0x1894089862294a7 0x1c6c33988110136) (w 0x44e2168bc50e42 0x3672529ca530f3d 0x29a417e82ff0562 0x44e2a08112954b)) (q (w 0x2b76301850912f9 0x64c3d78d450f55 0x1a6435282b105f6 0x294c3d9838d0ea2) (w 0xbd45b5808896eb 0x7d41b0835d00a6 0x1a941c88cef0306 0xca40c881f50346))) (q (q (w 0x2dae5298b750646 0x2ff2517c39f145d 0xafc55382451166 0x144c5b58ce30c96) (w 0xe32529ca53180e 0x9c63144eb89d6 0x72c6534b6b8376 0x1e0c3ca4ad595aa)) (q (w 0x1fac3d747838f96 0x1fae27582530606 0x294c3f58ccd1b61 0x5ec38e47eb89d6) (w 0x213c1b8879a8e3b 0x16fc212850302f6 0x180c60d87ff0fa2 0x1ccc312873f0e2e)))) (q (q (q (w 0xc0c52985411032 0x1c743c1479b89d6 0x1d0a3c1c8190e7e 0x151c3cc859309ae) (w 0x189425082a10e3a 0x1ff43c28a030f9e 0x1e0c3cd880319ea 0x1ccc39281910422)) (q (w 0x68c40c89710ece 0xcac191830314a6 0x21da26bc4eb0652 0x18fc1fc84730c0e) (w 0xe421fcc3711672 0xfe43ce854782f6 0x14242c885450a86 0x1c5440c873f0422))) (q (q (w 0x299438f45939aea 0x207438a85750b26 0x6446ba85910a12 0x20143fd87d31002) (w 0xca43f584d7100e 0x135e52984eb0646 0x1eb42c88b2318b5 0x13ae3d588190e2e)) (q (w 0x1fb42c9c6010199 0xdc459c84d30c7e 0x13ae27587ae8e3b 0x15042e284250a05) (w 0x3a3b3c8190e2e 0x1df425184a1030e 0x1f2c3fa87810862 0x1c5c39f88f50ece))))))) (q (q (q (q (q (q (w 0x191c40c8971110a 0x294c17286a50f3e 0xc8c18184d70bbe 0x13ac1c582530656) (w 0x61e52987a2801f 0xe44427817b16e5 0x3c0c388190e7e 0x1e520c3c7ad0a82)) (q (w 0x206439f871d0a8e 0x61c3e587f50b22 0x135c52985130346 0x33da007c7af001e) (w 0xdc459c863f0b26 0x5ec1c741878f3a 0x360c28e8b9e8863 0x9bc2e0879f0f72))) (q (q (w 0x6440bd839104a6 0x61c21883230652 0x206445b87150e7e 0x16443e981a31aea) (w 0x3c3fd88051002 0x3e529851309ae 0x61e1c68e8f15a9 0x35d445b81831345)) (q (w 0x301c499879e89af 0x180c3d844eb801e 0x151c3e486248a8f 0x13ac18188190e66) (w 0x37742df45478f5e 0x164e2a086250b8a 0x164a38ec4cd1a85 0x1c5c3998503084a)))) (q (q (q (w 0x1de475a88190946 0xe723b3c3030f96 0x164c1dd898508aa 0x1ccc281892f084a) (w 0x2c9c1ca45939032 0x15342a586090c16 0x206439f88231036 0x2c9c12d8b3c872b)) (q (w 0x13343208b390c16 0x128428184ff084a 0xdc410883950946 0x164c3ca81910f02) (w 0x35d440c88b70e7e 0xe5622a898484b7 0x12866138d710a05 0xc0c26b825b0ecd))) (q (q (w 0x13ac194832b0646 0x151c603879f0346 0x96e3d78a53001e 0xbfa251c18d1bf9) (w 0x10a226bc0f914de 0xc8c19481911d3a 0x301c3cf825b0862 0x1d72007c7b3001e)) (q (w 0x96e3d68d351b1a 0x1e7c00789af0306 0x9841b644298f5e 0x1d742168e9086db) (w 0x10c65de87ad1a6a 0x1e243d484d30631 0x10a218cc7a30f5a 0xe3c214c00f1906))))) (q (q (q (q (w 0x1e7c12d87ae89d7 0x10a4701800f135e 0x96e27583290646 0x1e8c3c4837103e5) (w 0xc6618c87ae8853 0x3e0078c8304b5 0xe7212dc4310f5d 0x4f40f9443194ee)) (q (w 0x7ec5ca835b059e 0xe7c004811b007e 0x124c248898901f6 0xc8c19481910422) (w 0xa6c05c84431d4a 0x236445685e90bce 0x1c943d587ad0f62 0x68c4ce879f12e2))) (q (q (w 0x3c6ec817b001e 0x4842218eac83e7 0x7a445e8acd0af6 0x23d4323866f0a12) (w 0x10a41b8871d12e2 0x1e8c3d587890f5a 0x5ec3d8879f0c06 0x7ce0f9800f133a)) (q (w 0x3a167c8631635 0x7ce3d981f31bb2 0x7ca1adc4d31989 0x3a4a0f9c00f13d2) (w 0x1eb43d4837103d2 0x4fa214c7a30f12 0x10a409fc45b14f2 0x1e7c0d1899d0a26)))) (q (q (q (w 0x5ec0f9800f0482 0x3c4f4800f1bb2 0x7ce3478b3a8347 0x3e0078dc10345) (w 0x265a0d1ca8b0011 0x44c3ae42419422 0x1ebc3d987ab0eea 0x1d72089cbbd1a6a)) (q (w 0x5963ba878902ca 0x14245ad44299d1a 0x151e59287b289d7 0x1eca2c9c6a50719) (w 0x9d41c9471d9326 0x1de66b587a88ecf 0x1ea421683dd0d3d 0x2ef43d7875d1a6a))) (q (q (w 0x1df61cf899e8d3f 0x33c417d823d06b9 0x1e0e0428da68f03 0xf23cac0fb1125) (w 0x8d23cdc24d0442 0x2b4c5fe47b9977e 0x1f2615f896d0a26 0x1f4615f88811259)) (q (w 0x1fae18080cb1559 0xd823ffc8290f55 0x18a41af48039c9a 0x213e3638836900f) (w 0x18362d982050c19 0x2b7a431c17102ad 0x16cc3c148818582 0x224e2258df08f07)))))) (q (q (q (q (q (w 0xfba499c9430f59 0xc7c488496d8806 0x9e40d2824a9327 0x2ccc40349a38b5e) (w 0x27664ec8b929423 0x2e4a3e4c7c90011 0x16441a4a538b5e 0x31e0638cae94cb)) (q (w 0x2d62537cb3b0f59 0xa845ca4a778a12 0x5142728ab08543 0x13946348ada94f3) (w 0x125425b8453075a 0x51407e8493019e 0x21f4569ca7909ca 0x192c398891a90fb))) (q (q (w 0x2f9423489d508ee 0x9c1d68e43125a 0x21f407e8493092a 0x142728a7915a6) (w 0x2b6426d8cd68e63 0x125422983ad073a 0x13940a280fd0926 0x13a43d447318e62)) (q (w 0x345a398c73109d3 0x33c0a2487d99c6 0x2b4e621844094f3 0x2a1a56fc4e515c5) (w 0x13944c4849508a6 0x13ec621825a950f 0x32543cf839b09ca 0x3f40028a8709b6)))) (q (q (q (w 0x45a53cca79028a 0x2b9409c816501c2 0x58c27e84011886 0x136c1cd839709ca) (w 0x9440e98be881c3 0x29343d244fd849e 0xd6412482530716 0x242427d8cd7084a)) (q (w 0x15040708adf125e 0xc0417f83030f5e 0x125401380210036 0x1eac543839b09b6) (w 0x19142728a790f66 0x6e0a280fd0e62 0x31a2070c5a10321 0x3f4543839b09b6))) (q (q (w 0x2ac400d84e5028a 0x2a1a00dc14509ca 0x1252398c45b0206 0x139454381031d62) (w 0x51407e801b0e62 0xd644cd8ac89213 0x125253cc4e50602 0x2f0c1f28a79004e)) (q (w 0x1cc42728909150e 0x24260a280fd0036 0x2a1c55682030809 0x1448481b10b66) (w 0x3f400d87310a2a 0x16ac5be401b828a 0x514558801a8e63 0x1e3200dc4e909ca))))) (q (q (q (q (w 0x8041b24909992e 0x2ac663f839c94f3 0x24f449c8635138d 0x4fa49cc45b09ca) (w 0x130426d84d91562 0x2449c805b026e 0x17fc49f849305ea 0x116c00d84e51102)) (q (w 0x24241b588ce827f 0xc0c3d281631103 0x139463f85570942 0x16cc2d48588919f) (w 0x233c30d8995031e 0x1bcc6ad85fb0c02 0x35bc2668667026e 0xfac26084d9073a))) (q (q (w 0x40c00d84710012 0x139422d813f0a26 0x191476548cf828a 0xdac1a949098f5e) (w 0x24240c187a30f4a 0x199c09084e50942 0x24263d587af0a82 0x24243cf85b304a1)) (q (w 0x1c24380866f0e2e 0xbd431987b3133e 0x233c14d85f105f2 0x1bcc6ad839f0a0e) (w 0x35bc333813700a6 0x13641ce87af0f56 0x11c400483eb0982 0x40c24988090036)))) (q (q (q (w 0x139422d813f0a26 0x183c48d4633828a 0x18ce31984e88ccf 0x13943ca801b0011) (w 0x2e5a467c4e9028a 0x1c043a6899f14b6 0x242628484e50e7e 0xe62b3803907a9)) (q (w 0x29622b3cad50719 0xf9c26049099212 0x1c4445686ea9273 0x19142c885bf0e2e) (w 0x1d342218b96927b 0x16fc1eb87170982 0x13942a08603127a 0x1ec43d685910c8a))) (q (q (w 0x2b2c51d8ada927b 0x13ec212893d0f66 0x24f63d787ab09ca 0x242252dc633028a) (w 0x1c8c5cb49098c06 0x17a391c6450c7a 0x2140c8806903ee 0x274c31881851afa)) (q (w 0x3e456f87230c02 0x140c2218be5096a 0x2b2c4d58ba50aca 0x13742c884e5156a) (w 0x136446784db073a 0x296c26689090f66 0x1ebc3d686330f62 0x1cd202fc1450f56)))))))))) (q (q (q (q (q (w 0x1ecc18185410c06 0xe740c28acb1d52 0x266c2128c431176 0x276407c84fb09fe) (w 0x1645648d2f0b1e 0x130466b8453026e 0x6c32284e514f6 0x1ebc3d583eb0a2a)) (q (w 0x233c02f86330f62 0x60c0c34137828a 0x317431287a50606 0x1d1c3a288b71022) (w 0x150431986450c7a 0x6341948566830f 0x220201cc039030a 0x123c01c4567863e))) (q (q (w 0x1643d284cb0306 0x61c2c78ac90ace 0x1ebc3d5850302c6 0x136c1ce84dd099a) (w 0x3e43ba879f09b2 0x1c272868b1726 0xfac09b8a2b0b66 0x1ecc301801b0a2a)) (q (w 0x233c02f86330f62 0x5940894039828a 0x1ecc30180391886 0x137426c87b10c8a) (w 0x1a2c5c980f90f3e 0x4dc51585b3000e 0x18cc28a88cf07d6 0xe60a2801b00be)))) (q (q (q (w 0x2aa089c32d1d6d 0x1540ff81878522 0xc0c42741ff809e 0x63c2e08ca70e42) (w 0x7fc5648ced0b1e 0x44c3d2818504be 0xf4c39b850302c6 0x2ad4565853f0aca)) (q (w 0x1a2c5c980f90072 0x28ac1ce85b30f3e 0x4dc26d84d909ba 0x139402f83eb0f5e) (w 0x18cc28a801b0c8a 0x13a44678007028a 0x17e56584408073 0x44e1f3813d098d))) (q (q (w 0x31d410d81230541 0x1c4442180631bd6 0x1cfc44286770cde 0x19040cf81970e92) (w 0x1e8c3ae83710832 0x1e940c18bbd0f12 0x294c07c87750ace 0x1e54004803f0c8a)) (q (w 0x16bc3cf801b09ca 0x16ac3d687ab0a12 0x4fc3d8860302c6 0x5142748039183a) (w 0x233426b8184807f 0x158c47b85dd0516 0x25441af82b10322 0xfc09e836103f6))))) (q (q (q (q (w 0xe742818ab90f66 0x133426d84d909ba 0x16bc60e813f0dca 0x1e5400480390b56) (w 0x6c272814509d2 0x28ec495403f96fa 0x10e40a284e509d2 0x23c201cc039007e)) (q (w 0x1394089800908ba 0x60c1af825a807f 0x1e9418f883680c7 0x1d3438c829b00c6) (w 0x29643a4873f0d8e 0x1ec42218be50eea 0x1254404849101f2 0x13940b1839d0756))) (q (q (w 0x1eb43d781450072 0x18e26c84db099a 0x1e7a091c9391295 0x16d42d8850300c6) (w 0x1b945be803909ca 0x202455a40638f66 0x13641ce83ab0ab6 0xe403189d509b6)) (q (w 0x27a2031c4e9028a 0x18c09bc03909ca 0x252c1f584c080c7 0xeac1e78538827f) (w 0x44c11c84410326 0x20cc39087a3110a 0x1d745de82610b86 0x48c2c884531886)))) (q (q (w 0x16c43cf87ad0a2e 0x1e543258c830012 0x109401c864509ca 0x6c274814500c6) (w 0x22089c1370f5e 0x1314260805b0f2a 0x514272811308b6 0x3ae200dc01b09d2)) (q (w 0x1ecc3cf82610cb6 0x2b2c1e788a50f62 0xe743ae83ab1ae2 0x133426d84d91886) (w 0x51427487af0036 0x18c212803909ca 0x1b826e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,12619077197077225750535),(7,9150584965792367902814),(13,1499231),(21,128754529720290032476517113862),(23,62870636635062723996123271),(27,954875282531164297),(30,435805674616520401644369838214),(31,66499000721095521769406559),(34,16309379303),(37,8707673947492133757067),(47,9187568551772603121808),(69,11678122127),(70,117659959230615),(99,133605830647955),(102,1099011914909573335),(103,133605361377415),(112,1085497816082972840),(114,1121502422369714342),(121,968358042658750598),(129,129207314825421),(130,202317723664461),(141,38689869460746878073749542),(145,8634076146574324023435),(146,703177750965524787600633831443),(151,8523413698179507732623),(153,8966117539901095518355),(159,8191345281055680200843),(161,119859250954395),(162,1753183),(178,85772108693537),(185,106114617417881),(187,1121502421430018193),(195,39881059090166605439738300584648867976),(196,222104838832168),(209,1058448727306551430),(211,788223404620783751),(215,589331096078066865362450088071),(231,126455515504777),(238,70124486732194071539032209),(240,11142099159290017587238),(245,32340684347767820887670790),(247,17531343052985563827470346),(248,32038452888361113923944458),(249,1932103070188789786),(281,130845172359183),(288,8486331036855090684078),(299,10805780544),(301,1080992565912797231),(326,1085473625417711761),(329,1121502422369706153),(330,1080969475564880016),(331,8634112159971199967296),(334,17833685210871661313736710),(342,34456378341592113233592338),(343,34456525915544702910005266),(345,828762948898070675),(356,1103514962096447634),(358,1378133375638200343),(359,1085473625350701216),(361,297140974715081595626671513649),(362,7707632598309672750977353947643976),(363,1072091135083769661873400815641),(365,34760011924705551143452694),(372,132506856513737),(379,574474002033427431032815558830),(396,8855491117552640426031),(427,4503239691824098032424754027577386),(429,14020070494802197045277),(435,96718788228419618550841369),(438,4169446078257234583566),(458,8966153569797358133448),(471,596759038692839543301761269936),(481,7708226808319567020413126003294265),(492,3357685765020355543046),(497,122060220317767),(506,106115154313262),(508,4237634337858100592877346213997377552313024541),(511,198465338834984),(514,1071985919098724522),(532,58337312421501896609693729),(535,16040910894),(536,8523395679382817882316),(563,599233709365912283561411625098),(568,1094496769671618707),(582,1121524415823773900),(592,8966117537151108513948),(593,8929061902373466005673),(607,1117024664621293736),(612,990912328102002771),(627,100953940049925980071526414),(628,1785951),(629,108203325485551235583762519),(638,71937986182618902122774670),(663,128106460790951),(675,136353804386393),(676,15503966254),(680,36271648864101102147436584),(683,136904768495799),(702,869295344739156113),(707,1062978719843737770),(713,106115221586095),(719,8781708637711677890730),(722,8855504637145870639246),(723,614091106047884545611942690984),(774,1058470171944280203),(788,842273747645841542),(795,136904768422005),(803,28992077918),(810,4464535439940503601184),(812,213856219643910),(814,213308745809960),(815,224853617901608),(816,222652312666118),(817,224851335921670),(818,1004405532986228875),(819,9187573055373639852232),(820,1657386792460615728),(821,34156102367668756306722833),(822,2810167),(823,3547451),(824,316946806159488084370820579388),(825,3547409),(826,8670987650769452613770),(827,3547421),(830,3318049),(831,3350817),(832,216057524879400),(833,999917328266346631),(834,3187043),(835,1949911),(836,164380478373928),(838,941314451708821552),(839,3514715),(840,12322934004626560786446),(841,218258695880776),(842,136902150979737),(843,2629935),(844,3449191),(845,9039854957905986379926),(846,20335034462),(847,72543592605871064368930858),(848,91580853747288713860874288),(849,3186995),(850,106114953126063),(851,222656742391880),(852,3383607),(853,287236849347453308771902996502),(854,16624574905800796888285198),(856,3449175),(857,3547447),(858,3121467),(859,6604510890821396422682),(860,8523413698176957669511),(861,232760536037143348928926007322),(862,13208332681419566800943),(863,1441187618846343216),(867,3547457),(868,8929296118144344219787),(869,195168951697480),(870,1824024375511933004),(871,1612345848116207654),(872,224306009833544),(873,75264413961645524098932915),(874,1661879944915533838),(875,2842959),(876,1508763056686776390),(877,576519582283071502),(878,3514703),(880,70428415436174596618125454),(881,131955691233424),(882,14765654111),(883,3514711),(885,1630365194696540234),(886,3416411),(889,8670969634171383144587),(891,316949224343168704206558650393),(892,74962293209729256948105416),(893,12322906983029065572432),(896,3383655),(897,4722789871818260496410),(898,31133455732197912253612054),(904,3383659),(905,14832853192),(906,3481963),(908,1666398390298755122),(910,136349643120727),(911,508965588745044048),(913,287236849716500806077986340946),(914,3416435),(915,3449203),(918,1121529913046376658),(919,747805852612901954708832616486),(920,16175161439),(925,1414180314733232157),(926,837771247530205330),(928,4722852923312622231581),(929,576524531226361948),(933,4722789856972772868128),(934,3383667),(935,1855553423006335036),(936,28186771550),(937,28455207006),(938,4722884453457749278807),(939,124259109585010),(940,74962256293718160435437736),(943,864786795631353905),(947,869295894897696928),(953,132504104591520),(955,1116992773347090489),(956,119857236893723),(958,13208765039629923311714),(960,56524071293059089365827752),(961,1058442681200550027),(963,1116998270905163831),(965,8154384218563153469494),(968,132504104468526),(970,999919528229396627),(973,39548103012022795903290971965470392454),(986,132504104575136),(987,1080959577744744497),(988,11142698173774585741350),(994,83568722632727),(996,614091710215434752724690944134),(1000,73450729886136376067539078),(1010,1040432681274703918),(1013,8929174493463661822102),(1020,106114953125934),(1023,69517957539321730818506800),(1025,56522964240671049030950950),(1027,842273745968119942),(1028,133605361377478),(1029,31435871780638697625796622),(1030,423374102322216989),(1031,12550815771),(1032,3449209),(1033,1094503917638443206),(1034,3383599),(1035,13872496542763753201752),(1036,27717009502),(1037,4722911482202540408888),(1038,3481959),(1039,9187568551774146773136),(1040,100617260703894),(1041,4722911475605470642232),(1042,74962256325246109491986630),(1043,105561236906039),(1044,38690090848697360352673840),(1045,1058448728514674830),(1046,11142297321521979711530),(1047,12550619179),(1048,828762948495417479),(1050,133603213631658),(1051,11806425149669892284448),(1052,28723642462),(1053,4722789852024635015190),(1054,129204092354606),(1055,999917328065044615),(1056,11142315338119512449038),(1058,911162559004888571988586995760),(1059,1094477525801844870),(1060,11437787536558037327910),(1061,1558304301049856026),(1062,136355885252793),(1064,614090803521097051254200975407),(1065,109962371203209),(1066,999917328803635350),(1067,1085496714558021771),(1068,9003105606937009922230),(1069,1891538234929102862),(1070,14765744288),(1071,102816753819802),(1072,3481935),(1073,5792971277609987088524),(1074,132506050961568),(1075,3449143),(1076,3121473),(1077,38689906286660137274048541),(1078,102814874558598),(1079,3383643),(1080,3416379),(1081,1562819447227252828),(1082,9003002017000365203609),(1083,3099395317540793450536),(1084,1080994216724144288),(1085,8781690611216795689130),(1086,9150679559526753427591),(1087,3481903),(1089,38689426680315922522431502),(1090,3547439),(1091,106114617548960),(1092,1040432131183337622),(1093,3416445),(1094,601708682750001224707623805102),(1095,981887535050621074),(1096,842269349062525062),(1097,111829881547431942942285874),(1098,1062978718233223343),(1099,132504104665263),(1100,1094504467595583658),(1101,1103483076057931942),(1102,16644571265),(1103,119854485659731),(1104,12953518233),(1105,12953510041),(1106,1044962120432017583),(1107,1040432130981970062),(1108,13208413754460270542886),(1109,128650578813027),(1110,133056611278947),(1111,8781492448984833335435),(1112,74962293218737005958398120),(1113,102816619602090),(1114,842274297670213779),(1115,3481969),(1116,96718788228419618752167965),(1117,131957301846188),(1118,11585037195888474431514),(1119,1116994424628682904),(1120,38689094508318756245340177),(1121,864776894657568827),(1122,6494024117452704669832),(1123,8892402628897682235561),(1124,72846562335904522965450921),(1125,1400682712608161842),(1126,7084382987553988771984),(1128,12549775403),(1129,98967926169768),(1130,3099395317538511470598),(1131,1918659564040838266886),(1132,16643956851),(1133,11142315338119445266446),(1134,9150639008432972570679),(1135,38688024574639534816624657),(1136,71939720181062681064751242),(1137,132504104665257),(1138,11437445227251558113302),(1139,83571004350519),(1140,11585073225236054728730),(1141,1071985919098314891),(1142,1400683263504826418),(1143,1071985919098216587),(1145,13355929156955450859567),(1146,3416427),(1147,132504104657065),(1148,38689574254271261716135983),(1149,1612416766616289350),(1150,1080969473349263407),(1151,1711429987989159996),(1152,102816282927131),(1153,1085496717980688557),(1154,8855301946026721869968),(1155,74962293218737005958660296),(1156,532350791142016963281033093212),(1157,1116998273120706712),(1158,121510196502728),(1159,136905439903956),(1160,113643749955257344492765209),(1161,31435871654542306642878486),(1162,16712007797),(1163,124528546407821650248302640),(1164,7084382990303103352984),(1165,1121530463741853896),(1166,136901547139241),(1167,16711557289),(1168,1914089222441615402),(1169,1914056233065988110),(1170,8486326530506415587462),(1171,8855306449626147848336),(1172,16040878255),(1173,16174973137),(1174,1094477526070509718),(1175,14899847328),(1176,1094477526070542490),(1177,1053912687723634770),(1178,133605361377430),(1179,133605831188693),(1181,16712106153),(1182,599235523197413106173001523295),(1183,1094498968359362743),(1184,544998783139381304),(1185,576519582350270546),(1186,8892402621749313249456),(1187,1071983718934585510),(1188,1099011915513651410),(1190,1441187618644819997),(1191,131956295245981),(1192,130307833176236),(1193,9187564047074940551344),(1194,1085498366039498801),(1195,62480206769723252257225476491819876377),(1196,8892402628897749573840),(1197,8523206506205483950226),(1198,134702725243050),(1199,70427603630808318149271692),(1200,111225898316026438285271081),(1201,1099011914909311159),(1202,133604756594739),(1203,576510785049116686),(1204,136902151184556),(1205,1396217599444312114),(1206,121510666264714),(1207,1121530463809020113),(1208,27918336094),(1209,4722789854223926640666),(1210,25569525854),(1211,71939757254709658328088714),(1212,100616656593031),(1213,15200693639618629533776),(1214,38689906390266571559239730),(1215,122059750580369),(1216,837765199746654355),(1217,8043744303020015943879),(1218,1035949974516023496),(1219,38690090763120168722120729),(1220,122060220809351),(1221,136905573720217),(1222,9003105606939157643476),(1223,109413756493959),(1224,136904768413865),(1225,113643749955257344492838937),(1226,74962440756647601322213550),(1227,8486331036855090659496),(1228,136905506611381),(1229,15906619597),(1230,16175161566),(1231,13208413754460270772294),(1232,824256049930616982),(1233,1085468127255675049),(1234,71939609680746622754275463),(1235,1121527164602957993),(1236,8781690634856899731625),(1237,1049465171914449106),(1238,1121529913046130869),(1239,15772475614),(1240,4280153591239116816464),(1241,8966176093294126874824),(1242,8781695141208057888968),(1243,136905574195431),(1244,9187564047623488430289),(1245,14899871777),(1246,12618090910408166268998),(1247,1080992019110232231),(1248,75264561576132708304060583),(1249,1711502557165879356),(1250,109416789780668749611425866),(1251,1117026313418997970),(1252,8781713157805590659276),(1253,1949915),(1254,1040432681274704047),(1255,1121528814205984976),(1256,101167352135815),(1257,136905573802167),(1258,14765711568),(1259,1053945129088696492),(1261,14161502355),(1262,74960116007462272821067808),(1263,56523849684386590042579026),(1264,508965588073840688),(1265,132504104632497),(1266,1950141655537868850),(1267,133605831123122),(1268,16175128798),(1269,8892402628897749467340),(1270,66497229585940075653529739),(1271,224854490456104),(1272,38689611147776452572176413),(1273,1121529914053157077),(1274,3210111812980367835146),(1275,299615645535660739432410349608),(1276,120960238985361),(1277,1040432681274515591),(1278,195164521971718),(1279,1085489570752209041),(1280,9187307273168448094256),(1281,916150591401302634678472015922),(1282,16174817433),(1283,601692661014457536417509113882),(1284,13577380161132188532753),(1285,8597223194669492920498),(1286,75264635322574957228515506),(1287,9187564044875917402320),(1288,842273747377537158),(1289,133603213631642),(1290,8191345281055680241869),(1291,12953321521),(1292,1878135743378587708),(1293,12322888963682014994439),(1294,576524530286821436),(1295,15975456864322930016288),(1296,606654394809610878207796936730),(1297,9187559539076595622088),(1298,126458267320520),(1299,7708172398800219968447085843800093),(1300,1071985919097937995),(1301,8855509141299683631306),(1302,8966198612941531087050),(1303,122060219670551),(1304,71939166783244619765596315),(1305,27506272508045244336586758),(1306,1666466560019808338),(1307,33853797224871843798024232),(1308,1080985970655518864),(1310,85222285721734),(1311,6752228991040647921799),(1312,4169455099202062680104),(1313,41377110021326055726907674303168913612),(1314,75264524673637914204881096),(1315,16711614581),(1316,16711065657),(1317,14020646962701393166393),(1318,316946806048744554688024018976),(1319,12550619187),(1320,66498742309027761852973196),(1322,8781713157805590683866),(1323,113652604392412726822567977),(1324,14020070494803673833564),(1326,8929224050653896802502),(1327,9187573052624927908041),(1328,113643749955257345633607733),(1329,1085498367919333552),(1330,1094477526070419595),(1331,9150679564477508780242),(1332,106115221545133),(1333,1094504467595583690),(1334,1504253958830006342),(1335,1558374120105402394),(1336,106114953126033),(1337,1085496717980950733),(1338,15973703895),(1339,13355960682153648021546),(1340,842270998598467723),(1341,8670969634721742938251),(1342,8670960626972128403595),(1343,1071983720075436198),(1344,819750801304248454),(1345,8966180598543021744346),(1346,1040453574142902407),(1347,8080642290364921733215),(1348,102816082534539),(1349,129205166907531),(1350,15200693613226860347424),(1351,118207768879242),(1352,1090000317138518221),(1353,11806461204855794393129),(1354,423374103060545568),(1355,1117026313418997843),(1356,1071953480082833547),(1357,940931148387079202435282509884),(1358,72544330885527007166808251),(1359,134156727574675),(1360,8929224050653896777929),(1361,1085496168560591049),(1362,7121285486749557317782),(1363,1094477526137757862),(1364,136902151168176),(1365,71939646596776408078729384),(1366,8929061901822569136274),(1367,75264524673627467636146349),(1369,1121502421899804825),(1370,136905439903965),(1371,1121529364297343197),(1372,136905439977673),(1373,8486502194534134939848),(1374,101716906614956),(1375,136901614207129),(1376,136904768495769),(1377,11806492703664504242208),(1378,1441187618846277664),(1379,1089973926376145066),(1380,1090000867967975594),(1381,136905439715529),(1382,4722888963654916227154),(1383,842273746773524627),(1384,129205167079597),(1385,1080980472828887240),(1387,1121498024323219628),(1388,14430085323),(1389,9187568551774012473544),(1390,316949224306338277450448338994),(1392,8892393620597372199057),(1393,1080992568866226350),(1395,1121529911972421813),(1396,1914087023150121030),(1397,1396214294534086694),(1398,53199119357155448965939336),(1399,73450729886136926427529384),(1400,4206335084795594637352),(1401,136903493353653),(1402,9187564044322335940742),(1403,8892389112049942503569),(1404,136905573933257),(1405,136905574121529),(1406,1666395090622799925),(1407,1711434386572542012),(1408,1842034374364004401),(1409,13208413748962376736809),(1410,6368958884011645846577117779017768),(1411,136902151168160),(1412,132505177284623),(1413,8892402627796627038377),(1414,900812295659192457),(1415,1117027411990945952),(1416,1094477525197996179),(1417,136904701190297),(1418,12618090910408166268950),(1419,11806208973588639514641),(1420,1094477524124123270),(1422,1950089428668301334),(1423,1121523863517536417),(1424,136904768495785),(1427,4464639049123836264488),(1428,104575551798932480008347677),(1429,14020646993490134925372),(1430,74962367014719950362837190),(1431,116009685147786),(1432,32038674276311596202786826),(1433,102816082509963),(1434,1058448728716075162),(1435,1094503917571096746),(1436,14020102016151365050397),(1437,1558304301117038618),(1439,1657386790648651824),(1440,1441218405574549536),(1441,14020966698481915174944),(1442,1747432393037717551),(1443,14832697501),(1444,1819489987075645487),(1445,8781442908838572466311),(1446,1071984270165958727),(1447,129205167055002),(1448,72846451542859436610936974),(1449,72846377854976078946623630),(1450,8892402596458196713614),(1451,8781695141208057569449),(1452,1630361895557619754),(1454,106114214731921),(1455,106115020095641),(1456,106114483224721),(1457,133603213394067),(1458,990879889489027212),(1459,1049465169229701263),(1460,1121529913046163637),(1461,8486470643495065673878),(1462,1040428282691272873),(1463,12550750355),(1464,11585037213481465929757),(1465,10469482555),(1467,999917328065159306),(1468,9150670557827942441133),(1469,1950085030084952078),(1470,1949791),(1471,8966135548799832473746),(1472,1094498968963571890),(1473,1094498968963571893),(1474,6125438744705404038538038238920710),(1475,73450582456316567458594962),(1476,15772475506),(1477,579423041886100376784995565706),(1478,1040432681274695830),(1479,8892402627794479456427),(1480,71939609680754869359984774),(1482,31131758528153741401669642),(1483,13651113095330943262802),(1484,111829918476942290041921591),(1485,1071985917487325227),(1486,1878064824006098994),(1487,4722789847626051567654),(1488,11437499272096421175334),(1489,132504104665261),(1490,1049460773398061206),(1491,6369444173129812637842476311650351),(1492,1071984816164249742),(1493,127248629510947468810272790),(1494,1071983720074961031),(1495,423374103060561962),(1496,9187564047074940698790),(1497,13208990287230585815110),(1498,995407130629849244),(1499,4722888962556008579164),(1500,1080995317913796655),(1501,9187564047075276095689),(1502,9664061455),(1503,105560699969583),(1504,1504258906229702670),(1506,13577380161131920097297),(1507,4722789847075960176654),(1508,544759509646392561148594585738),(1509,1085496717980573866),(1510,1657386792527921232),(1511,8191336270008000544923),(1512,39549218670834482865042382888338112686),(1513,9187577560622870315190),(1514,1441257444344266784),(1515,14362140743),(1516,38689094508320405579890717),(1517,55012618834602977764950150),(1518,1071959527463968938),(1519,1071959527463968941),(1520,8781492451183923945640),(1521,15435751495),(1523,9664602193),(1524,842272098110234792),(1525,824256600088977543),(1526,1117026313418776754),(1527,1085464278964977830),(1528,495226796502223161188336926854),(1529,109420848037343917704527946),(1530,999919527357014163),(1531,8781690634858845749382),(1532,8966189605742276296870),(1533,1035945574924869696),(1534,1117026313418735794),(1535,1071958427885191337),(1536,995415378779332754),(1537,8634076146023963771018),(1538,71937949244090909535092874),(1539,15772401839),(1540,102816753819818),(1541,55919534564749182701256838),(1542,8043748806619442020508),(1543,1085498367650988208),(1545,1504261105521393734),(1546,8670987648018593210506),(1547,1058473471284658342),(1548,8929066406522781909138),(1550,16175194339),(1551,73146911988722732079726738),(1552,999918978272067740),(1553,8781708649256550097071),(1554,121510666248348),(1555,999918977533870236),(1556,1121502421899878560),(1557,1071984269830963302),(1558,15704399981),(1560,72846340763301508094984358),(1561,995413179554291858),(1562,122609775304850),(1563,8191322758107861549202),(1564,8781690634856295686279),(1565,8781442908838773792903),(1566,71937986160098704962502801),(1567,96217066512527),(1568,6494042137350181625991),(1569,14228791441),(1570,1071953480082710663),(1571,1004399485672153223),(1572,130304208887976),(1573,8228076619823022727334),(1574,1085466478122492072),(1575,132503232192687),(1576,1067482316853862573),(1577,1085496717980590253),(1578,134702725259445),(1579,1067475718978773158),(1580,4827792911429812183138106617438374),(1582,111225640025577860217970735),(1583,134705611301043),(1584,7416311777694326096017),(1585,14430027926),(1586,1121528814205984944),(1587,1053963273782313164),(1588,132506051117268),(1589,1085495068310798512),(1590,14630608971),(1591,111834567592453638510764082),(1592,9187564047073665196177),(1593,599232500440088165886258208968),(1594,13355929156955920621615),(1595,56221839824645732097507474),(1596,9187550532427431927977),(1597,9187564047075141615785),(1598,16711688345),(1599,9187478466036227449016),(1600,8634098642579275219111),(1601,15503966383),(1602,918845935957803149),(1603,14698152093),(1604,900812294585450633),(1605,255044061059643067450268180494),(1606,120960977617050),(1607,7822360836893427728552),(1608,6789217058629136621704),(1609,106115020071065),(1610,73146875099735434166681735),(1611,4280058992004220321821),(1612,136902151151776),(1613,13208386729564038815782),(1614,106115154485424),(1615,71939831077705953421156518),(1618,119860794843274),(1620,74962293209700666021634215),(1621,8781442908838572458118),(1622,101167351849095),(1624,74962256325246109491724454),(1625,12953329680),(1626,106113677533265),(1627,96218878664810),(1628,9003105606939359002838),(1629,15704219723),(1630,1103480874954039442),(1631,1121530463808970936),(1632,1121523862846480534),(1633,134155989352568),(1635,8855509141299683229866),(1637,9150639029324163661929),(1639,15973621921),(1640,15503941807),(1641,8892389086209204658342),(1642,128103306305670),(1643,120960977551514),(1644,1121528811319910573),(1645,12550594707),(1646,114856808282388700995469372),(1647,968375087236792473),(1648,72846562340433964538658987),(1651,74962366987671961165291689),(1652,16175128791),(1656,842273747646120104),(1657,134706416476340),(1661,128656887865482),(1662,999920078253678739),(1663,106115221545129),(1664,136902151102633),(1665,981896331747737756),(1666,75264672265609850461593800),(1667,606664069684700666137431703698),(1668,113643749955257346237980728),(1669,129205167063215),(1670,1089995916138832007),(1671,6789226074074460078218),(1672,8670811983992216232071),(1673,7121285486199533084817),(1675,1094477526137757831),(1676,6899911046515666509959),(1677,788210208870621322),(1678,8781442908837565841546),(1679,10469744731),(1680,13577853047339735187473),(1681,8154424767462272884882),(1682,1053939631262097546),(1683,136903225057464),(1684,1103498469489172659),(1685,8781474434036232470663),(1686,828762948696760467),(1687,1058470170803429546),(1688,118209782145048),(1689,8855509141299683270826),(1690,131951059410991),(1691,13577452226972899672112),(1692,1826906),(1693,1040432681274720431),(1694,8523238036351483216022),(1695,71939609680763665520074886),(1696,14966038557),(1697,544998783139414076),(1699,1121528811319910569),(1700,16309346410),(1701,15503081578),(1702,136904701386921),(1703,7626485627525553365355790273511464),(1704,106115221553305),(1705,106114684625049),(1706,71939609680763665520124038),(1707,11437499272096421175318),(1708,136901614297260),(1710,102816082665619),(1711,101716906573991),(1713,75264524642109965081100456),(1714,16175194158),(1715,122060220809239),(1716,66498447125093785481150608),(1717,85768014356507),(1718,1085495069049110694),(1719,1094502817254269129),(1720,1094495120404390089),(1721,124809268355247),(1722,28455084126),(1723,96718788444595699669393440),(1724,11437247068317056942099),(1725,16108069005),(1727,114910240563337),(1728,8855301948225745174700),(1730,837769598330101899),(1731,106114617442449),(1732,1099011913835569335),(1733,999917328870563987),(1734,508965588073578513),(1735,495231633054083373942468378758),(1736,6863017558368784269427),(1737,69521278372144197561409710),(1738,98967926202513),(1739,4464639043075850993704),(1740,8781695141208057888977),(1741,1842038771873669164),(1742,824257699600760999),(1743,102816284008587),(1744,842259452384067718),(1745,7708226811946639649682388093968432),(1746,7627097173532032967984400132669488),(1748,100615582834826),(1749,1914089222441812010),(1750,8781474434586323828871),(1751,9187573052624927580329),(1753,1085498367919128721),(1754,122056529387665),(1755,1657386792259166225),(1756,8966135553199758000274),(1757,1396207697397170198),(1758,63145347830451359732031829871780257818),(1759,1121529914053157073),(1760,16175055023),(1761,136905506693301),(1762,122060019073169),(1763,58337496888945382551404692),(1764,529893954117180535691449270406),(1765,15973720225),(1766,1121528814339956912),(1767,120960507445393),(1768,38689869402176441069002778),(1769,12953493657),(1770,4169387534761419202592),(1771,891425031574052344718489354278),(1773,1121502421631434912),(1775,1085497268340654256),(1776,136905573802137),(1777,1089998668676251814),(1778,73451025250240728497700998),(1779,8781713157803979694253),(1780,1071985917487882413),(1781,11585037196439035723823),(1782,72845455256526777952116878),(1783,75264561576132708304052391),(1785,828762948696744074),(1786,1612380482799722566),(1787,4169387534761486311456),(1788,1121523314298642585),(1789,1085495617529675945),(1791,122060555886737),(1792,132506051051680),(1793,869293695404605585),(1794,1360122824748253201),(1795,13651135613328006242354),(1796,596759038655941527363042795691),(1797,8228076619823022727303),(1798,130304678666394),(1799,9187564047073396924585),(1800,8117409651884519751819),(1801,9187573052623585460403),(1802,136902688047273),(1803,8781708637711678005421),(1804,869297544769151130),(1805,1103503417291497651),(1806,8781438404139701903502),(1807,8228072111824878878862),(1808,106115154485408),(1809,842274297670418578),(1810,1080949679992610877),(1811,8929264565456276480169),(1812,53175245572228331539964286925090848782),(1813,136905372786872),(1814,8929282580404407533741),(1815,8966171564952132108460),(1816,8965959894120512241802),(1817,102815948316811),(1818,75264524637588223847489710),(1819,62870525914072482363588744),(1820,119857237680263),(1821,792354166447780901173491785760),(1822,8966176068550148702342),(1823,134702188298408),(1824,1116978477548445757),(1825,119859250946183),(1826,1121528812595151032),(1827,136905372401833),(1828,495231632500681051731047612550),(1831,36574175430877293685628960),(1832,601707171445247327774319198361),(1833,9187433414645045977267),(1834,71939794188738999694475402),(1835,1040455773703315625),(1836,1040432130444902538),(1837,136905372278937),(1838,136905506619573),(1839,136905506594969),(1840,13208337187767973240879),(1841,133603213615258),(1842,13208990254245236981830),(1843,1098993770350174322),(1844,131945757810735),(1845,1035930174715650106),(1846,8117526747124300193932),(1847,13355924648408021164079),(1848,9187573055923462537397),(1849,1824007880823758854),(1850,824251651280019606),(1851,1121529913448792245),(1852,74962367014719950362878150),(1853,128105185681579),(1854,108203104088588605979025455),(1855,13651707570481151828023),(1856,132504104632480),(1857,6161933180681942270087),(1858,15975961310911032246286),(1859,11142887365099632590862),(1860,15975934312411535114254),(1861,1085473625149341856),(1866,1414232543683035165),(1867,102816283771014),(1868,8486371569801828384942),(1870,106114483200145),(1871,16308322406),(1873,54407565547911714012545164),(1875,8965959893569615552647),(1877,71032730812560617791135882),(1881,8781708649256550097035),(1882,38690090848697360352739384),(1885,11585257889863274291250),(1886,1121524413273399465),(1887,1121528813870129335),(1889,4722875446808451342353),(1890,616567288431679147526644490420),(1891,1360166255524700202),(1892,122056328028305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573788,get4 s2573788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8201cc9a91c4d 0x3045c540638036 0x10042614113800e 0x124c61b80c10226) (w 0x44e0a2801b09ca 0x99c2a183f90f11 0x1cfc33485bf038e 0x1ca43a688b70e2a)) (q (w 0x1d7408984430bda 0x19140bd81830302 0x10943d18063054a 0x44e3d685090b22) (w 0x1ecc300843b1235 0x19ac56e897d0eba 0x58c08987a506d6 0x1e8c03182a50c8a))) (q (q (w 0x14243d78591084a 0x14e2089c7ad0f56 0x209209bc53f0326 0x5141cb803f0762) (w 0x139450a8c66832f 0x44c12d8548833f 0x114c621892b09ca 0x13fc1a48145033e)) (q (w 0x44e37287b109ca 0xe741d583cf0a65 0x65e4958145032e 0x1d3411b88d10bd5) (w 0x19a43908717110a 0x16d43cf8bbd04c2 0x10943d98603032e 0x24ac3d78c430eba)))) (q (q (q (w 0x2640158788832f 0x1e7c5de82610136 0x16d4339829f054e 0x14f4390871b1756) (w 0x16fc09c80e30eea 0x2a141d880f70046 0xfc29f84c70016 0x65c02f881f0802)) (q (w 0x164427f893d02c6 0x18c3d8864509ca 0x110c28b87ad084a 0x310c3ae892b0f5e) (w 0x1b940a2819f08a6 0x28f2005c1130f46 0x124c015c4c5027e 0x10cc49584531312))) (q (q (w 0xaa01fc14509ca 0x13944c484930206 0x77c564402b828a 0x1394200899b06ae) (w 0xc3c12b87748133 0x215204dc0630626 0x1c641ce872b13ca 0x180c27282a50132)) (q (w 0x8dc35087aa8133 0x192c5de82610b62 0x2b2444a81df0f3e 0x191427284011336) (w 0x216a07bc75d084a 0x15040ce86251022 0x1e7c3d58bbd04c2 0x2cbc00e882b182e))))) (q (q (q (q (w 0xe7454383cf0792 0x1e8c53d800901ee 0x1ecc301809b0132 0x13fc03187b10c8a) (w 0x110c01f87af09ca 0x114c621875d08ba 0x1b940a2800b0056 0x2b2c4d78ada8133)) (q (w 0xfc01584530132 0x2c372814509ca 0x124c0608c368017 0xae00d84e5098a) (w 0x124a005c00b09d1 0x16c067802b01e6 0x2c22d84c50982 0x1e9a005c14509ca))) (q (q (w 0x2c274402b8f8a 0x164439187aa8017 0x1ebc22186010ab6 0x2ae463f86310c6a) (w 0x1394281809b0f66 0xc0c3d8800b099a 0xbbc09b8624807f 0x1d243a286b31022)) (q (w 0x1ebc24a8a5901c6 0x191427282e90756 0x1eb4031800b099a 0x6743cf40998c06) (w 0xe7c4f587050b5e 0x124c24889ab01c6 0x2c26d806309ca 0x60c5de40f38f56)))) (q (q (q (w 0x67411c87a501ef 0x16bc129879f0712 0x189429f89eb0bba 0x163c36388850e66) (w 0x2e5c391872b0e9a 0x24243d780f30886 0x58c03184cd0c8a 0x180c27284db0a06)) (q (w 0x1eb43d585090016 0x136c26c839d0132 0x232c6ab40f38016 0x18c460c87a3054a) (w 0x38c28487230c02 0x1eac221845d096e 0x156c4d58ba50b22 0x1ecc55c890f0f5e))) (q (q (w 0x133400d84e501e6 0xfc28b80630f62 0x136c26c839d0f5a 0x23b4178403f8016) (w 0x1e7c3d1819d054a 0x38c51585b306be 0x2e9416e87ab0a2a 0x12dc30086190ab6)) (q (w 0x18c431a8443096a 0x26c3d98ab918fe 0x18c3d884e50a06 0x2c26c84db073a) (w 0x26ba079c303007e 0x28bc454411389ca 0x16cc3cf819d05de 0x1ccc359870116fa)))))) (q (q (q (q (q (w 0x1ebc2a086250e72 0x139408987ab0e62 0x3cc01f80630c8a 0x1ee2089c7b10c06) (w 0x18c0ce823b01ee 0x1d741308916826f 0x1e942c581830b1e 0x1b0409b883703be)) (q (w 0xbbc35786a910fe 0x28ac2d9879f033a 0x1eac28a84b501c6 0x1ebc2ad89ab174a) (w 0x44c3d98ab9121e 0x1334272850302c6 0x136426d839d00c6 0xfe079803f0016))) (q (q (w 0x30c63f8115186d 0x124c00d8b81138e 0x136426d839d0942 0x139400584dd08b6) (w 0x6c60e8a748037 0x259431240f3807e 0x1c04359873305da 0x26c2a0899f0e12)) (q (w 0x1e7a04dc0630c8a 0xc0c382819d1ae6 0x1ebc04d87b318fe 0x128400d850701e6) (w 0x139424980e309ba 0xeac3d5839f00c6 0x136426d839d1012 0x6e01f845b0016)))) (q (q (q (w 0xc0c187838f0f49 0x145c04c403f89f2 0x141c35540998f62 0x16c460b8a2b0326) (w 0x110c031800b0132 0x1ec430184e50922 0x1acc472879e8133 0x189451587390b66)) (q (w 0x145448485410f5a 0x180c01f80990f56 0x124407187b3096a 0x191427288551596) (w 0x1ebc03187b1099a 0xe741e483cf1256 0x6c00584d909b6 0xfc6b8839c807f))) (q (q (w 0x2c26c84db0036 0x2434515400b828a 0x246a00dc937138e 0x2c274403f9a0a) (w 0x18e03f836c8017 0x23fa04cc26d1411 0x24642fc409b86ee 0x1f0a079c6311276)) (q (w 0x1f32089c7611b6e 0x72c63d41158b22 0x4de6b185551ada 0x4fe4f984551449) (w 0x155430a83430c69 0x5162d689b7134e 0x65e23a847b0bf9 0x2f4a0cfc3c90921))))) (q (q (q (q (w 0x25a41c741ff8be6 0x96e005881884af 0xfb2133c7870f75 0x33743f742918806) (w 0xd5e64f85d88543 0x20121b6c00b13b9 0x2cea1f3c64d0c9e 0x24cc3d443eb8dae)) (q (w 0x227420cc44307f3 0x2d1c1e5855f0922 0x133427c817b12b2 0x114e26f892b0a06) (w 0x117621686d50cd1 0x2a52247c00b1071 0x2b143d244c38016 0xdc435d44c584a6))) (q (q (w 0x1d02263c00b0252 0xf9c3f887930b22 0xd3c47f44d78016 0x1a3c39f85791676) (w 0x35d441c88190e2a 0xf7400585910c9e 0x1f5c1b582a0869f 0x13a650b866889cb)) (q (w 0x152600586b7140d 0x1444207893709c5 0x19344b845639506 0x7a437684c70f3a) (w 0x2c6b583dd1676 0xdc43268548898f 0x35ac26387971002 0x1eb445e8788898f)))) (q (q (q (w 0x110c25686f50cde 0x4fc4958a0f130a 0x13346128d6b098e 0x2c2778dc10f3e) (w 0x131e277899d0f52 0xdac32888df0eb9 0x5e43d687a503d2 0x140c3cf816302f6)) (q (w 0x13bc229892b0b5e 0x131c277899d09be 0x131e30889b688a7 0x26122b3c2891851) (w 0x6745e345798832 0x10244a245eb8016 0xfe449b8a968bfb 0x25a472e46338a26))) (q (q (w 0x1be2322c28313c6 0x64232dc409081e 0x19ce141838b1cba 0x1eb2345c5611321) (w 0x114c26687af069e 0x19c600586708d43 0x1334350897509c9 0x1396005845307ce)) (q (w 0x1aa61b881290a91 0x1baa355c34f0f5d 0x150443b8d9707b6 0xdbc38f89e104d6) (w 0x10ec15084250ed2 0x182c30485030776 0x5ec5a388f51116 0x13bc26b8971176e))))))) (q (q (q (q (q (q (w 0x1fcc3f883e7099a 0x1394350800b0fde 0x114c3d742a188a6 0xdac6b5854889af) (w 0xf9c26686a90f1e 0xeec52044e588a6 0x18243d28a93168e 0x133432186410c16)) (q (w 0x25c444586470d8e 0xdac3d245498016 0x135c27285490d6f 0x140a272c45307ce) (w 0x13943d945498876 0x1334354878889cb 0x26ba35dc45307ce 0x117c16246d589de))) (q (q (w 0x182453081888daf 0x19841ec859904d6 0x150450d85bf0b8a 0x1e843ae812d0256) (w 0x110c25684ab0f56 0xeec21d83c90922 0x1c5c39987af168e 0x20e440c86ed0dba)) (q (w 0x140c21286d512e2 0xa8426686bb02f6 0xf9c27284ef001e 0x1ea43d9800b08a6) (w 0x1384246862c8257 0x2d1c2b1426b89be 0xa8609586a114be 0x1e3c48d836b1385)))) (q (q (q (w 0x2b0a246c4cd184a 0x1e9418183cf1376 0x190430086310c5a 0x25c444586470d8e) (w 0x12345a386b70016 0x222c26686a909de 0x114c150800b12e2 0x16d417b448d8256)) (q (w 0xeac2f786350a66 0x9ac5a384310ab6 0x17fc061873c84d7 0xbde277849318fe) (w 0x35ac5128a211235 0x139600584cd184a 0x16662c888731675 0x182632786510fb9))) (q (q (w 0x17da246c453091a 0x12aa350c62d0a52 0x30b43d746b79976 0x17e419b86d68d77) (w 0x1b5e4e986310bee 0xdc43cc85990f2d 0x16662668d6b09ca 0x390c4b48dc70721)) (q (w 0xcfc22f80ff01be 0x349c17b8855065a 0x16640bd8b470a06 0x24dc36b86010c22) (w 0x4ac24683490a26 0xbde27784530542 0x30941e7817b0a05 0x1666277891b0c5a))))) (q (q (q (q (w 0x4ac1508b7309c9 0x3aac75144e588a6 0x3fc0018e4312d2 0xcfc248845f0bde) (w 0x349c1e48855065a 0x13940bd8b470a06 0x13bc17b85990c22 0x4ac24684530692)) (q (w 0x247461440ff8542 0x193c26b412b867a 0x1a8424840ff81fe 0x13bc23a847b0543) (w 0x3fe07f87a885ef 0x30a2229c5b30f3d 0x1644479448d84ea 0xcee19d876689af))) (q (q (w 0xf7437544e58322 0x1ea46b58a6e8d43 0x1b9621d897e8daf 0x2c133883b0f75) (w 0x1ade00586b68e03 0xe0a341c0fd0d05 0xa0c2ee470584be 0x12540118b908e13)) (q (w 0x16c428883ab14fe 0x15260c185488e37 0xe22390c99f0f55 0xa1c61447238eee) (w 0x1cae005874a8e53 0x1cc64b182bf1329 0x227426689e90af1 0x1a822bccc2509de)))) (q (q (q (w 0x393c72047358a0e 0x1cde0058e250f16 0x1e943ba81670f11 0x1ebc4ba809a8e73) (w 0x271239ec00b0f5a 0x2edc4a188f50c02 0x1e643a0c3dd12e2 0x22743d2873d0f2e)) (q (w 0x15e62bc84cd0016 0x1cf6277865b1575 0x26123a2c0ff0f45 0x1d26277874788ea) (w 0x1e9439b87770709 0x17d41b24737913a 0x23f411b81df0b16 0x48439b817f177a))) (q (q (w 0x1bb43638885095a 0x227426689710c8e 0x103c201844302c6 0x48438143658016) (w 0x192c39885831262 0x227427784cd06ca 0x103c20188950f3e 0x2614005844309c6)) (q (w 0x1d243a2873d09de 0xd9661285790ac6 0x1d241b284ef1841 0x1ea42bc8c250ac6) (w 0x110c39a85f686cb 0x1cc600587408af3 0xfe439ac64d0f65 0x30743a489c70886)))))) (q (q (q (q (q (w 0x192c61284cd13d2 0x1cc43d7473789de 0x1cdc26683e70f5a 0xf9c42847378f52) (w 0x22543cf8c210016 0x13bc2718403081e 0x1cf43a480ff0f46 0x1cdc2b18365184a)) (q (w 0x283c20c8a2486cb 0xd94266813f1256 0x19443d24419984a 0x1cf632887d68e6f) (w 0x8aa20cc7370831 0x158411d819103be 0x1eac3d085dd033a 0x1adc37a88850c8a))) (q (q (w 0x38d43d4851316d2 0x60c3cf8bbd0f46 0x289422184191b82 0x3084507840f0822) (w 0x133409f892b09c6 0xd942778c2501fe 0x1ff4690862c8823 0x19041ee86010eda)) (q (w 0x21bc44588b70956 0xe1c36086c30d8a 0x1b0a20cc00b06ee 0x110c1c382a11432) (w 0x117220cc41906ee 0x1e5c3cc875b07ba 0x10643d2445d8016 0x182447e8bbd08ba)))) (q (q (q (w 0x1e1418687c28833 0x11761bb8d77129a 0x190422186010541 0x1b0c437888b0d6e) (w 0x1e241bb845d0d82 0x502150c6090f4a 0xafc238835f14ca 0x1e8c20c817f0542)) (q (w 0x3fc2668c830f3e 0xd940b1841109de 0x1e7c4348d768543 0x1cf464183770136) (w 0x1e4c3eb87ef0fe2 0x104427784cd0542 0x18244b842a182c6 0x223c3d144198016))) (q (q (w 0x289422f891b0be6 0xd9461280ff0542 0xbdc33342a18822 0x30dc0ef8b1085ef) (w 0x2cec22181210d3e 0x107a22ec00b0d6e 0x11743788861196a 0x2c5de87af07ba)) (q (w 0xcb4446445d8f5a 0x1e7c3d487a308ba 0x6040c184ef1906 0x191632787ae88bb) (w 0x1174512844307f2 0x104417b8c210542 0x13bc61280ff099a 0x13bc4ce82a186ca))))) (q (q (q (q (w 0x10460058a1c85ef 0x1e8c103814106bd 0x246c2f985ef0b16 0x2434271840f05ee) (w 0x158c512874908be 0x3fc61283650542 0xbde15c8be88543 0x2c621b2cd8b186d)) (q (w 0x2c34e445d9512 0x17be2778dc08ac7 0xbde1b082f706bd 0x1172333c1b51695) (w 0x3f4496445d90da 0x1646d0469d836e 0x1a7434fc8351426 0x33a444e86328d6f))) (q (q (w 0x341c1af4633899a 0x18b40ba8a1316c6 0x24ac2af8865179e 0x1d1427784e1168e) (w 0x144c49b82a10c66 0x172c281463399d2 0x13bc0bd864b0722 0x38022e5c2a10c66)) (q (w 0x365a319c4ef02f6 0x1cfc350863d12c2 0x1bc443788b70e2a 0xf7433884ab06ea) (w 0x10c2338c00b0b22 0x10c627784df09c2 0x1f3c3e986710886 0x146426687cd0f8e)))) (q (q (q (w 0x17d44ef4671913a 0x2c221889d099a 0x1b162778c828beb 0x1c8a218c5f50861) (w 0x77c38082370d2e 0xd8447e8bbd0536 0x54c0ba817906be 0x2c40145f582c6)) (q (w 0x14e40c98b77026a 0x140c62183cf11fa 0x1b143cf889d0bea 0x1254071843109be) (w 0x1adc2778b470756 0x172c15080ff0ce2 0x137c270826a8863 0x16d463c426b89de))) (q (q (w 0x1eb435087ae8a73 0x19c6436835e8beb 0x10c234bce330321 0x10c63d482a104d6) (w 0xf9c3e687310f9d 0x217c0fd81908d6f 0x74c4368b1906c2 0x323a362c391071e)) (q (w 0x13bc41f8503117e 0x1b141d881d309be 0x320c35b8391071e 0x1334277817b001e) (w 0xa8407f800b07ce 0x1a3235bc4310b96 0x5ec1c8850304a6 0x1fbc3f8800b09de)))))))) (q (q (q (q (q (q (q (w 0x10c42e582a10d6e 0xfe2218c2a104d6 0x271c22183e7099a 0x172c2188513126e) (w 0x1f3426687308d1b 0x106235bc7cf0c9e 0xd7c09084ad0dda 0x20fc22180f30be6)) (q (w 0x144c22e83ad1312 0x13bc5a384cd0016 0x3fc35b84ef15c6 0xa842e584310d1a) (w 0x3cc341869e81e7 0x3fc35b84ef168e 0x16da079c2a10b96 0x5ec32583910d4a))) (q (q (w 0x1adc5b484ef01e6 0x1a3407f82a10b96 0x3ce3d484310a26 0xeb607984ef180d) (w 0x225220cc25317b9 0x3ca218c40f0806 0x6a2dbc4ef133a 0x13bc2d885110e36)) (q (w 0x3b242a081128037 0x1b0472787230f7e 0x2c12f88190e2e 0x140c21287fe8b97) (w 0x1ebc12f85cb02c6 0x13bc3d9800b07ce 0xf7c05b80008b97 0x38c25584ad05e2)))) (q (q (q (w 0xe9c24884950886 0x1eec0ce88a9073e 0x172c3ee87d90fc2 0x1d4437688670d32) (w 0x13bc0a484cd12e2 0x3fc3cf800b07ce 0x3cc1d685b70036 0x2a3c42a401b8542)) (q (w 0x140c49381d3068a 0x15241c88a8b071e 0x3cc5a3801b02f6 0xa8427783ad0e8a) (w 0x21b43e4401b8b6e 0x26bc5a384710d06 0x3cc15084ef0036 0x11ec6c4401b8e8a))) (q (q (w 0x167446640b788ea 0x2eec6e6863502f2 0x16ac495855f10ca 0x160c0ff8c3681ff) (w 0x5d41b08b6306be 0x54e277864b02a6 0x1bb411b89010959 0x2c3238971110a)) (q (w 0x18b424884430be6 0xf3c1e488fd177a 0x13340a985031886 0x1e7c5a384df09de) (w 0x137c5a380ff0c12 0x6c3a283ad09de 0xd7207fc2a101e6 0x89c10f858b18be))))) (q (q (q (q (w 0x140c2cc8c8f07de 0x18cc0958a8b0722 0x1d141d680ff02f6 0x138426f84ef01e6) (w 0x6e00d82a104d6 0x6c341869f0e89 0x1ea415084ef168e 0x3ce00587508037)) (q (w 0x17fa07fc00b0ca9 0x77c5ac415386ca 0x1e240b4875c83ff 0x9ae20c838882d3) (w 0x1c0a150ce3906bd 0x31b43d643458016 0xeb613e8e2e86cb 0x171220cca651425))) (q (q (w 0x1d1c6394417882e 0x1cea238c01b130a 0x12121adc35b0d6a 0x2c25744858016) (w 0x12b600584ac895f 0x1222255c00b0955 0x2c24544898016 0x121e00584868917)) (q (w 0x107a258c00b0961 0x2c210441f8016 0x1076005841c8843 0x2032211c00b0845) (w 0x2c4a045838016 0x1666005883a8b17 0x206a2dbc00b130d 0x2c32345cb8016)))) (q (q (q (w 0x191e00589708c13 0x1bda32ac00b0ea5 0x2c51346838016 0x1ad600589f08d1b) (w 0x2eba35bc00b14d9 0x2c59446c58016 0x1c06005871e8def 0x2b3208dc00b0235)) (q (w 0x2c5ec47038016 0x1c7e00587428e37 0x3632391c00b1a85 0x2c6ba47318016) (w 0x1cf60058dbc8e77 0x27823a0c00b11f1 0x2c6ea47438016 0x1d1e0058b9e8e8b))) (q (q (w 0x322a3a4c00b1105 0x2c4b9474b8016 0x1d460058e4e8e9b 0x37423a9c00b1bed) (w 0x2c75a47678016 0x1e1e0058bb68f0b 0x208a3c5c00b1d85 0x2c00747938016)) (q (w 0x1e5e00588c0801f 0xbf2005c00b1051 0x1e660c88cf11812 0x1e640d28bff05fd) (w 0x74695479d8c92 0x1f2638984708f8b 0x2c823ffc24d0f3d 0xcdc57948038ac2)))))) (q (q (q (q (q (w 0x203637384889013 0x108a015c02b0f41 0x19443ea481997c6 0x207e32887ba9037) (w 0x108a411c6510fb1 0x9f43cf482990c2 0x108c2b986bc9067 0x1c222b9c861103a)) (q (w 0x24ac28247098b42 0x20ee2d58cce9073 0x20fe6e6855f163d 0xe742cd86730bb1) (w 0x16ac41c883b107e 0xa0c55746739006 0x263430881909073 0x131e26381909077))) (q (q (w 0x13b441c883b0a26 0x210e4958c6913aa 0x210a427c4f70f69 0x31a2339c6731006) (w 0x2af2339c6730c92 0x89c31686350c22 0x210e6e68bbb0abe 0x18d42ea81d301c1)) (q (w 0x1924421839d18d6 0x67440540e189f6 0x1e7c1208bbd103e 0x2bdc557825304e6) (w 0x141c28981910be2 0x202e41186110c92 0x205436084c50f45 0xfcc02d83611d0e)))) (q (q (q (w 0x10143cf8415177a 0x94c10f8273044a 0x20ec63885a1155e 0x15842aa862b1016) (w 0x58c30880e10a7e 0x13b4421839d0a0a 0x24ac4ea84fb0c92 0x1b6421140e18ce6)) (q (w 0x110c245421f8746 0xb6419c85fb0056 0x87a262c1911ab2 0x37a43cf83d7177a) (w 0x1b9c2628c7104e6 0x17641d185210e0e 0x14fc28385130b36 0x24ec318898d1046))) (q (q (w 0xe7407089b70c5a 0x13ec27686491086 0x19cc49589d51036 0x2f8c48987a081c3) (w 0x2f743cf87a70f56 0x6442ce851310b2 0xe2c01585d91892 0x1cdc4048de113a6)) (q (w 0x27cc27d85050c92 0xc0c316853f1276 0xe6409f860f0c62 0x13dc1c8413f81c2) (w 0x35ac26983ea843f 0x1ea43d187891826 0x192a1f5c7ad17c6 0x18b42e985c7043e))))) (q (q (q (q (w 0x386070860f027e 0x4fe31685c70c95 0x3863d880e10e6d 0x62c0e989510bb9) (w 0x116c60e8152843f 0x18cc2508c0d107e 0x10e41cc839709de 0x54e2af85571582)) (q (w 0xbb435685730d5d 0x2f8c3d687a1033a 0xa6c3d58bbd0f4e 0x1ba2250c02b0bfe) (w 0x1e84245819d163a 0x1e9c262c7ab17c6 0x16b401584a10886 0x192c3cf85ab183a))) (q (q (w 0x2b0427685491b82 0x157c31a83030aae 0x54e3d8873702a6 0x644250c17b0f69) (w 0x18444018153184a 0x38439b855f0c5a 0x372c3da41538f62 0x1cdc6e188030322)) (q (w 0xe322b9c7b101c2 0x138c20487090c56 0x263441d82830942 0x307449b87130036) (w 0x1cdc40181530ae6 0x1c4a070c7b101c2 0x54e07085df1572 0x31a427d839b1485)))) (q (q (q (w 0x272c0a984ed0b56 0x128600f81bc82a7 0x30da2b9c1bd1955 0x6d404489b5000e) (w 0x213c5f7824d0a2e 0x64462484770b3a 0x10fc40489b71582 0x353463285db181e)) (q (w 0x17622d0cdcd0aaa 0x18ce1118391199e 0x18cc339c969112d 0x16840de801f049a) (w 0xcdc44b46ad98f6 0x1ab412586330322 0x17344e4463398f6 0x2d9c12646ad8866))) (q (q (w 0x7e42eb86af97de 0x168431986730b3a 0x1ab22d0c0e10bbe 0x176463285d70a2a) (w 0x3842ef859d0c67 0x139c3f3467382a6 0x2f043f144e787ba 0x39843de46ad8fda)) (q (w 0x131236cc7ed0fc6 0x13163d387a90896 0xe3418186870056 0x19cc28b8d6318fa) (w 0x54c07085df0316 0x12b2339c5a10f3e 0xea433146e99a3e 0xefc75f86d10f56))))))) (q (q (q (q (q (q (w 0xbf407184870916 0x34414d87a1065a 0xd4c474806100ca 0x1ac40a88125029e) (w 0x1bd437786770cde 0x35ac26983710dee 0x1e243ba87a30896 0x5ec0b187a90eba)) (q (w 0x54c07081830302 0x274a032c7a700c3 0x31a2068c32d0d36 0x155423b812588e2) (w 0x2ae427786350c62 0x4962778124829f 0x1ba20a8c8610841 0x54437887a31ad6))) (q (q (w 0x171c2d0879f177a 0x49423a89d5084a 0xe2c67989b70c5a 0x110c068814f066e) (w 0x12542498ab9073e 0x60c0bd806509de 0x19607085df02a6 0x171c2e9867312d1)) (q (w 0x27544e9862d0c62 0x11ac234847508ee 0x3842ef8153018a 0x27a41db406580ca) (w 0x13bc4c484911572 0x1843d380e10bbe 0x1860a987a900ca 0x27546348477027d)))) (q (q (q (w 0x54c6748a2508e2 0x3842ef8ab909de 0x346466d810080cb 0x351c67882fd01ca) (w 0x2572068c32d19b2 0x20643d340e58416 0xf5c0ef8b7b0dbe 0x2ef4072858506ba)) (q (w 0x173c2ef85150f3e 0x19431a86310b92 0x200c0c8838d04a6 0x1c0308ba301c2) (w 0x18474b8e2b0306 0x1840a9817b0542 0x64416e863081cb 0x3964018ba301ca))) (q (q (w 0x3846248c650989 0xe2c56383030056 0x1e7c072833d066e 0x18403280d102a6) (w 0x3960c080e10bbe 0x39413e85af0b41 0x604030806501a2 0x1960c98dd680c3)) (q (w 0x3961018d031a5d 0x1f92092c2e10685 0x1f9209fc30304a6 0xe120a7c25304c2) (w 0x4fe1c38d77027e 0x546193889b0c61 0x92c5fb81f90a2d 0x54e2da82710cce))))) (q (q (q (q (w 0x1e52150c1f90495 0x16bc5aa43b789e2 0x11c60e984a2877f 0x125600180070201) (w 0x772262c5ad12a5 0x6b60d68559065e 0x7764e782270989 0x38a22a8c1c90aa1)) (q (w 0x1cfa2d0c6c7110a 0x19ce32185c984b6 0x96c363873f1535 0x19de328836b0c12) (w 0x141234dc3d71455 0xddc6bb46e982fe 0x1bc65da8ac88ddf 0x199437ac2f31b3d))) (q (q (w 0x1c1e0d9853c8def 0xd12384c6031221 0xc9417e47958896 0x305454480e49007) (w 0x21b471e40e589da 0x19240db89a49013 0x13b432486329017 0xe7c2998bfa8c67)) (q (w 0x112c25848198c92 0x207e11c879e9037 0x208e1398b8f077d 0x1f2463489b909f5) (w 0x1fc241dc5ad130a 0x2b1a3f4c7e90896 0xf5c40d483f9812 0x213e170889a9087)))) (q (q (q (w 0x85e10e821706a9 0x13fa10ec77704cd 0x26ac316426782f2 0x214600383ee8eef) (w 0x2156003805d183d 0x2a32231cc7308c5 0x112c256485b84b6 0x21a6225848a895b)) (q (w 0x1e5a437c44b0e05 0x10044e4487382d6 0x9cc5ef48778b0a 0x1c9c07948818b5e) (w 0x216c3d248838bd2 0xcc40d28c4a911b 0x225645b8654911f 0x2c401a8b470a09))) (q (q (w 0x60c1c9489b80da 0x1c0c5a689bc913b 0x171429f861f0c42 0x123c32a86e7116e) (w 0x3622310c6490896 0x22dc42248bd909a 0x1aa2422c65510b6 0x144407246a989a6)) (q (w 0x4bc5d4853481cb 0x19d245fc6491962 0x7e470e48c183be 0xa1e143889c9197) (w 0x38c244ec6e70915 0x216a466c2bf1a5a 0x192436948cf84be 0x139e273841e8da7)))))) (q (q (q (q (q (w 0x33fa468cb9d0c8d 0x1e041c648df8652 0x34323c0ca6911be 0x195246fcd110572) (w 0x287c30448e590c2 0x23fa476c30311d3 0xb405748f18b92 0x248432a48f3810e)) (q (w 0x21945a384fe91f3 0x242639b848e9203 0x24362ac85ad0bb5 0x10de03784370161) (w 0x244e0fa826f17b9 0xed248bc3371ced 0x49431a49198042 0xcdc1c641258c5a))) (q (q (w 0x249e38a86549243 0x1644327825b0e9d 0x32425e84648e9f 0xae41af85ff13ce) (w 0x24ce0158598897b 0x128612684a10495 0xb1a49cc81d0ca9 0x195c46742c78196)) (q (w 0xbac3598608919f 0x2d605a82ae927b 0xabe10185b304d5 0x28da4a0cd010321) (w 0xf2448c4945838e 0x6a4486824f0a6e 0x2f7229bc5af0ab2 0x5d4480490d8b5e)))) (q (q (q (w 0x252e18985ca9233 0x159e3da85671bb5 0xae417b8c330bf5 0x23e24a9ca9f031a) (w 0x31c69148f987ba 0x144a4acc35f0bfe 0x24f24b0c35d0406 0x604015493d861a)) (q (w 0x63c2d589d692cb 0x382448649718572 0x44c3dd490d8b5e 0x1ec4225884a8227) (w 0x13fa425c7a90f5a 0x239437d49738e26 0x1b0439989568df7 0x10ac21386d092af))) (q (q (w 0x1ef658a87bc884f 0xe3c4bac1d311a5 0x2034247497d8722 0xdac339480d8746) (w 0x261e301871e92ff 0x19724cac5110ce9 0x27521bdc37906f6 0xf9a4cdc4ef0f92)) (q (w 0x39924cfc737065a 0xe8c28480f30d32 0x26a639b8646934b 0x2232493c9270af5) (w 0x158c11c488d8e6e 0x374c0c849b98326 0x270e12f82349377 0x27164428d35046d))))) (q (q (q (q (w 0x2db24e5c64f091d 0xc8c3c049cf84f2 0x4ec4ed8c028f03 0x11e40af413b800e) (w 0x27660b88c6093af 0x198a4edc14106c1 0x15c65240b38166 0x277602983608cc7)) (q (w 0x18d42b483991ca5 0x268c6268bee93bf 0x16cc61149a38562 0x220e284888293c3) (w 0x382c3e2891d11a5 0xbd432486290562 0x26a43928c6e923b 0x26943d649e58f62))) (q (q (w 0x1cdc3d887a70f56 0x27ae47e8ec6934b 0x27c632488bb10ed 0x5e4694839b00ed) (w 0x27c405780ab0c62 0x18240ef888513d6 0x15742b085150cea 0x18d4276818b03aa)) (q (w 0x281e3cf8737057e 0x21be3d8886f0f51 0x1cdc31886010f4e 0x6440fe86750a0e) (w 0x32b407e8017140e 0xafc17a82b109da 0x1eba503c91d0c52 0x195445b8a099a6e)))) (q (q (q (w 0x285e47e8737142b 0xfbc2ae85151539 0x34a470c839b0322 0x2c1c0bd86310282) (w 0x3d415e8a0701a2 0x18d4276864901fa 0xac417a82bf0c52 0x2866327878a940f)) (q (w 0x60c3cf875d0f5e 0x14f44d280d1160e 0x18d429f8a070a2e 0x3f407a82f9057e) (w 0xbd43248629004a 0x97c334491d923a 0x281e2da89a48cd3 0x26c250dc2bf0c96))) (q (q (w 0x1ebc3c484d30d76 0xbd41c64a1d8f52 0x1d7439887ac943f 0xa4c4ef89af0f5e) (w 0x18a407a80fd01a2 0x287c17a8d1304a6 0x2d1c13340d1923a 0x1ebc35d85c084cf)) (q (w 0x28861d18868943f 0x82a512c4071909 0x1e7a513c0ab0442 0x22dc2e0825f140e) (w 0x1ebc3d286550d76 0x18a4068873701fa 0xbd415f86350a7e 0x1eba503c91d0c96))))))))) (q (q (q (q (q (q (q (q (w 0x281c415879f177e 0x34417a8cad05f2 0x22542e24a2f8c52 0x28bc51bc7af112b) (w 0x159401f84fb084a 0x26bc31a89df0a7e 0xbd448e82bf140e 0x2692503c0d10e6e)) (q (w 0xbd407e82bf1c56 0x281c4ce862901a2 0x291c2f440d1923a 0x1c943d88bcb115a) (w 0x6440fd8ba31352 0x38ac2b085150f56 0x344158829b0c6a 0x268a07ec2bf05ea))) (q (q (w 0x16b45d841fb8402 0xc09e8a10923b 0x11dc23449a381a2 0x269464189aa934b) (w 0x268c27786310c6a 0xc08082f5057e 0x268e3cf82bd01a2 0xac42c9c5930f3d)) (q (w 0xbd450d49a585ea 0x199460389a301f2 0x26943cf80d105f2 0x1bc610386f09347) (w 0x344c080805f13a9 0x386c07e88a3071a 0xc3188d290736 0xbd415f82bd01a2)))) (q (q (q (w 0x29f46818ac88203 0x28042c786bb040e 0x1e943c4837704be 0x33cc07e89a30f5e) (w 0xac406886311c36 0x3f608082f5057e 0x3f423f81351c21 0xbd43188d291c36)) (q (w 0xfa456440d181a2 0x96c38b8a1e81fb 0xbd647583608203 0xf21f4c649040e) (w 0x6ea451c00300d2 0x1d6a4d1c2ff1c56 0x1b04451838506ee 0x216c12d879704a6))) (q (q (w 0x15602a89dc8eb7 0xa140c2875b0f49 0x277639c8737134b 0x175c6f1859d13c9) (w 0x11ac24086010c56 0x13bc27684f3076a 0x277400186491256 0x64402a829b1596)) (q (w 0xcb43cf869701ba 0xccc15e830305e6 0x344001868b1346 0x1f5206ec2b1057e) (w 0x1d6c3ef87d70f2a 0x61428284ef099a 0x8a4090813d0156 0x176c2ec8cd51c1a))))) (q (q (q (q (w 0x1cdc18180030c92 0x2694199832d0e72 0x64434b873901ba 0xcb439b879f00aa) (w 0x3444d183030666 0xafc158868b0006 0x18c430089e480ab 0x6cc1798ba310ae)) (q (w 0x15410081fb0f3a 0x15606882bf0536 0x199437b81b31381 0xbfa06ec2b1057e) (w 0x7ee06882b115ae 0x7ec1798d3d1bdd 0x287a0fdc0d1057e 0x1e7c39b87af04be))) (q (q (w 0x14fc12d87170f4a 0x1822332c6350e6e 0x1e7c5de8e850c8a 0xfa4332838d1a26) (w 0xbcc0dd86350a56 0x7ec0c580030326 0x1e920ddc05501ba 0x199612d86c11c76)) (q (w 0x38cc39c899f0606 0xbfc199832d0f3e 0x15406e81fb0376 0x23dc0c8405581a2) (w 0x6ee101858681bb 0x220fdc7811b39 0x29d400d458799b6 0x12cc4c646f78c92)))) (q (q (q (w 0x312a259c9370bee 0x9d613a81a50652 0x3a8a194c2b51005 0x1d6e003813500ce) (w 0x16fc12f85910fb5 0x1e1a3c0c7370b8a 0x1f5c3ed878f09a6 0x19943cf478f8e6e)) (q (w 0x7723cac7370e72 0x10b4210479d9b7e 0xf161e285508fab 0x6422a8c179015d) (w 0x39c247bc1cd10be 0xccc31a499f864e 0xc5d68c049347 0x26960d985b517ee))) (q (q (w 0x277a4e0c0eb0911 0xcb45548e990526 0x3440fd82fa8527 0x7ee1968a69154a) (w 0x3a9a068c0d105fd 0x1d0c6a449dd803e 0x24a429887d093bf 0x336c1808a13018e)) (q (w 0x1f7a3e8c2bf000a 0x1cdc3ed87d91106 0x14de13c85368fbf 0xbea441cdfb181d) (w 0x6ac19880d181a2 0x281e0b487a49403 0x25c2030c0610e6d 0x1bdc25949718b5e)))))) (q (q (q (q (q (w 0x1bde2d688c68967 0x2b0a159c3250565 0x16d433348c78ca2 0x6b614581ac8ccf) (w 0x2d5a145c4190b0d 0x10a439c45878b6a 0x1bbe32b86ee8853 0x6ea384c64d0e11)) (q (w 0x62c4514a1198a2 0x196e1cb865a9147 0x87a357c5af0d5d 0x16c42a421f83b2) (w 0x286e277850290ab 0x29323c3c64f0f0d 0x194c0054a2f8cae 0xd5e2d783568017))) (q (q (w 0x256209fc657027d 0x62c3cd4197832e 0x1e6e324883a8caf 0x3692378ca8b0de1) (w 0x1cdc1c3483b8ca6 0x194c3c2495986fa 0x193632689868ca7 0x4da3c2c65112fd)) (q (w 0x9c432b41378b5a 0x1f2627787c88caf 0x29e20b8c1711135 0x209c3d0489b827a) (w 0x25fe2768c68904f 0x3a4c3c17b09fd 0x28f62768a3b8e6a 0xbec459829b1d29)))) (q (q (q (w 0x8e411b819303be 0x1fc30488850cde 0xe2c13e89e30f3e 0x327406e423784a6) (w 0x1cd411b8ddf0b3a 0x1e246598a3d0f52 0xdea06ec4f702f6 0x1e4c32186590642)) (q (w 0x113429f858f024e 0x176c2ec8b3b001a 0x222c43086e707f2 0x123c26982370dda) (w 0x32cc39a86470caa 0x13dc324817b0f12 0x1ecc27787a7093e 0x1eb41ee81810eea))) (q (q (w 0x28ec51e87a901ba 0x277c31087b0801b 0x152c59387ab0b96 0x170c5e2854d0a82) (w 0x195445b87a70f66 0x92c3508cb681bb 0x6cc19185070322 0x19243d7814f0eb2)) (q (w 0x28f43d4864711ea 0xf9c007827504a6 0x1a4411988a8846f 0x1e7c11b87ab17c6) (w 0x218440e80dd1a6a 0x13bc3d3849f0caa 0x1ebc0078cb50c92 0x32cc3ba800d07ce))))) (q (q (q (q (w 0x60451e87b30f52 0x139c356400d8306 0x1ed400682ce801f 0x2f8c45440dd801a) (w 0x1e9c3d987af0f56 0x9d624f8652846f 0x15f4701800d1c41 0x1ea470387b2859f)) (q (w 0xc8e006838e8643 0x1dd43d988d91221 0xf9c3d380f31022 0xcac18180dd09de) (w 0x1fb2191c7b10646 0x277c3d5432b8d22 0x1ebc69a842d0016 0x374191875d0f66))) (q (q (w 0x1da419587f081bb 0x3741fa43238fc6 0x3600682cf001a 0x28ea06ec1930e8d) (w 0x6943cf400d801a 0xcae554800c859f 0x15a21c5cb070019 0xcb431a83cf1d7a)) (q (w 0x3af400643e7801a 0x1e7c50c8cb287eb 0xfd40c8838d04de 0xcb431a853f1b86) (w 0x1eaa1fac38b001a 0x19540c9881d0d9e 0x14fc3228ec502a2 0xfd4006832d0c6a)))) (q (q (q (w 0x26c460386ba87eb 0x13bc4ea879f099a 0x32cc65a87a70f16 0xfd419686350a7e) (w 0xe2c4e9860107ce 0xf9e3d7800d0c8a 0x191451b853f0aad 0x34196814f001a)) (q (w 0x32cc3d7842d07ce 0x32cc1c5414f8716 0xfd60fe867487cf 0x1eba226c5570019) (w 0x8e440a8717178a 0x14fc1f381930c8a 0x6cc3cf8bbd089a 0x34196814f01a2))) (q (q (w 0xcac129838b0306 0x340fd82928657 0x18d20a7c32b029e 0x239434841fb8a5a) (w 0xcae472800e8527 0x341968ebf0481 0x60c1464241829e 0x53c13e8240851b)) (q (w 0x3417c81508483 0x53c14482830322 0x26e417f42418482 0x9f43cf8bbd0482) (w 0x184196828d04a6 0x53e0a7838b001a 0x90632484f70bb1 0x36006814f1551))))))) (q (q (q (q (q (q (w 0xfb20a7cb170eb9 0x14c451432d8802 0x242436e800e8717 0xfb63cf83e7977a) (w 0x3a226c01b1319 0x15642c344e7977a 0x2ff2296cc530322 0x7e450889951b0a)) (q (w 0x144429681910eb2 0x176465285888a5b 0x16740fc885704e6 0xfa61f48c148a9b) (w 0x9322abc5a91391 0x17522bec8ef1a66 0x166c43b85d91cf6 0x56c39c4587880a))) (q (q (w 0xbd433a459b82c6 0x1340b042f58c92 0x29ba026c1470286 0x26520a1c3610242) (w 0x7e4250462183f2 0x1b3e32481910d5b 0x192420984070b09 0x104e5008190880f)) (q (w 0x19d23b4c8eb028d 0x17fa2bec6490afa 0x26823f8c45f0586 0x1340ad48118396) (w 0x14e0298146809b 0x205647081f704a1 0x2052411c6491045 0x15c1f948158c92)))) (q (q (q (w 0x14003808880af 0x1e7c0fa82509167 0x21124cac079177a 0x209c3d9484584da) (w 0x1eac68487b29343 0x26e66b5874c9363 0x274e3d488f90f59 0x231a508c97d06b9)) (q (w 0x39bc6a44a3b861e 0x1e0a51ec7a90f46 0x9b43ae4a4384e2 0x29363d2826d8f5e) (w 0x294e13b86491875 0x377c2ed857f0d5d 0x7542ea46af8c92 0x316252cc6490bb2))) (q (q (w 0x62c32485131902 0x6400a824e94b7 0xddc3c64a5f8c92 0xe8c242478d86d6) (w 0x1614624858c94c3 0x192452a850494cb 0xacc6874a558a06 0x26b45e942b3864a)) (q (w 0x14fc6fa4a698c22 0x29e65348a6494db 0x1f623fbc74b0fed 0x197253dc737101a) (w 0x7143218b430436 0x7c210dc387070a 0xd4c1a880470426 0x1dd418f87b283e3))))) (q (q (q (q (w 0x29f61818cdf070f 0x2a163c483691d75 0xfe2543c0bb022d 0x2a363d487a70896) (w 0x2a3e0698cdb022d 0x13343c485c90135 0x37fc76487af0f5a 0x1cdc32485af0b66)) (q (w 0x17260b1833b0f4a 0x13bc2768d411519 0x11f408f4a958f62 0x1c8c3d983411842) (w 0x37fc37284cd0e26 0x1e2401987b1152a 0x2d8c66d8a86952b 0x2a3c3c48377152a))) (q (q (w 0x1e9439b80331a16 0x17246ca8c3d0676 0x286c49945c982c6 0x166c18684df1886) (w 0x201c14d80bd0f42 0x1cdc003877506be 0x361c39c81310f4a 0x162a2cdc00502c6)) (q (w 0x77c47c4807863e 0x321c00487a9034e 0x1aec39b87390eb6 0x166c61e85af1b0e) (w 0x342c3d685c902c6 0x365c2bb41a79b2a 0xac24f880c8b93 0x23e43d4475b8f4e)))) (q (q (q (w 0x2a1e64386bb1267 0x99a0d3c18d034d 0x1924576850307a2 0x99a547cc3d0322) (w 0x7fc5ee42678876 0x191c47a8db50c92 0x1ea45478b69115a 0x1eb46c38c870e6e)) (q (w 0x2404385130f56 0x43432941ff9512 0x10fc18982ef0f5e 0x640d880af0f42) (w 0x6604381630326 0x9242d781df150d 0x3cc4338019049e 0x21c0ff87b30e6a))) (q (q (w 0x1dd40b1859b0012 0x2a243d587ad034e 0x22bc2cd80088033 0x6600c85b50cce) (w 0x166401584ef1b69 0xa6c15887a1061a 0x9ec3d287370eea 0x7fe0b180191b2a)) (q (w 0x1704456853f1855 0x195447a88b70aee 0x9263d685170c8e 0x92417b81391265) (w 0x77c11e823f0d76 0x1ebc39b81ff06ba 0x64129827f04f6 0x24f200cc1a70f5a)))))) (q (q (q (q (q (w 0xac468887a10326 0x2439b87a50536 0x9ec6ca813106ba 0x20f46858b4f1516) (w 0x1dd41a4822d0032 0x646c387388033 0x1334478401982c6 0x16cc6ff87af0f5a)) (q (w 0x1eca0ffc6490b5e 0x9263d884cd0e46 0x2894038806907e1 0x242768cfc80d3) (w 0xd404280570e26 0x342c47980b1015a 0x1c6389885c80af 0x1a402b843b065a))) (q (q (w 0x10ec03840579a16 0x1c626988f080d3 0x1ebc1bb80690f52 0x361c3d28737087e) (w 0x19ca056cd0b0f5a 0x1ebc2d78db30b1e 0x1eb41bb84d311e2 0x1e9439b8d0b0f52)) (q (w 0x7fc457427b9b0e 0x13b45fa800906ee 0x15c05688f304f6 0x361c3c487a50e6e) (w 0x140202bc1630032 0x1a427686e50e26 0x1eb403887a900d3 0x1e941bb87af0e6e)))) (q (q (q (w 0x18c446c40719b0e 0x1ec432387250bd2 0x2574283829b0572 0x16cc663835d1812) (w 0xd241168071107a 0x9c413f8d870e6e 0x35046ff40719b2a 0x1c402b40ad899a)) (q (w 0x15e0b180190f12 0xd7400488df1a65 0x2a2c5b7827f1b2a 0x8b441e85b31a16) (w 0xb464840718692 0x58c15b82d90012 0x77c09c89d283ff 0x1aec0ff835d06be))) (q (q (w 0x1c40b18d870e6e 0x7fe00c80571512 0x9fc436843f11e5 0xadc68e811884f7) (w 0x9fc13d835f10be 0x58c06c81ff0b5e 0x6602b8a890032 0x35744408d1b0b49)) (q (w 0x6440fa806d0456 0x58c54480191b2a 0x6602b81a700e2 0x1dd202bc6010f0d) (w 0x99c50d40718eb6 0x1ba426f8882834f 0x7fe019843f086e 0x1cd2133c26d0e55))))) (q (q (q (q (w 0x1ce44a640e181c2 0x26a213dc7a50f12 0x13343d7809b1116 0xade3d28b470f12) (w 0x15543ce89910321 0x346a482b7133e 0x18044c58738865b 0x222c3608641027e)) (q (w 0xddc39b89a904b6 0x1ebc3c4800d0f4a 0x2d1c266832d156e 0x1e941bb8722865b) (w 0x1e2421bc00d07e3 0xad462745018f66 0x11922cdc9cd1a76 0x362405b82bf14fa))) (q (q (w 0x2dc430087a3153e 0x26a439f88710c82 0xc0c2cd879f04b6 0x1e941bb87370f52) (w 0x1ec46a482b70f12 0x1c4c5a3832d0a02 0x5a22d2c00d099a 0xe142c782531b66)) (q (w 0x222c36086430706 0x19ce39b89a904b6 0x16b43c487a506ee 0x14043d88d49056e) (w 0x342668b47065a 0x180465f432d8b4a 0x222c18189a10c82 0xadc2d689a90ce6)))) (q (q (q (w 0x13341be865106ee 0x35241968b470f12 0x6441d685d8856f 0x13d427987b512a2) (w 0x1bb439e43ad8c96 0x96c32389b90e7e 0xeb43d183711ad6 0x13342d680e10dee)) (q (w 0x2d1c3c487130f52 0x1e940228d490bbe 0x15e41fc42b7856e 0x1e1c323860111ea) (w 0x11415b87af0c9e 0x1c4c3d484cd1a92 0xfe42f086a0856f 0x23d43d6864f0f52))) (q (q (w 0x13343d687870c8e 0x193c15b87b10e26 0xa941ad43ad8f5e 0x140634387a686b7) (w 0x28ac28385e70896 0x19342c786f112da 0x16c426687b311b2 0x1bb434687a30e4a)) (q (w 0x96c39f87b10c8e 0x182433787130f52 0x1e2415b87af0c9e 0x12aa2bcc3ad168e) (w 0x122c129853f082e 0xac1c88ab50896 0x1a1c63e84f50f4e 0x13341bb87a5135e)))))))) (q (q (q (q (q (q (w 0x123c37387170b62 0x96c3d886470dda 0xadc32787130f52 0x105e5a38789065a) (w 0x28ac2838a4f0bd9 0xd14255812107ae 0x1a343d187250b62 0x1c4c3d486470dda)) (q (w 0x2d1c3c486090cde 0xeb412d873f0f62 0x13343d7864f056e 0x18c44b58492868b) (w 0x112c2f187a709de 0x190430083450886 0x1cfc3598579082e 0x13341d6825b0c12))) (q (q (w 0x1ec43d087130f52 0x1ebc327832d056e 0xadc55b8248868b 0x22843ba4249868a) (w 0x1e8418189a10626 0x127c28043ad8f66 0x278c19a87750b16 0x1ecc2d6838f0722)) (q (w 0x112c3414335875a 0x6043ba8501082f 0x9241bb87a5066a 0x2adc3d9873511b2) (w 0xadc3d883450b5a 0x1c4c3d4832d0f42 0x1f24124cb470f12 0x1dd420b87a7056f)))) (q (q (q (w 0x1ec43d9873511b2 0xcb638987a90f42 0x18943d283031141 0x96c391873306ee) (w 0xfc219ac7b10a82 0xcb419a87af140a 0x1eac5a38789099a 0x236439a87b30492)) (q (w 0x13343d984370f62 0xcb63d88b470f12 0x1cdc26686010821 0x2d1c3c487a506ee) (w 0x1ce44768630866b 0x1cdc19683351316 0x1e2400687a506ee 0x92401f4335968e))) (q (q (w 0x1f245464345865a 0x9243d88713099a 0x77c5de85ea87e3 0x1eac4f0858d0f3e) (w 0xf5c5f182da886f 0x1e9c2d584cd086e 0xa34343802b0f52 0x1c4c502890312d2)) (q (w 0xcb412485150f62 0xfc42d583350f42 0x35ac3b3428d868a 0x1ea414687a306e2) (w 0x1ec45a387890e26 0x159a146c3350f42 0xcb4146806180c2 0x28a4255428d868a))))) (q (q (q (q (w 0x1cfc37685ab0c86 0x112c12d864707f2 0x1ea426687c90f4e 0x92428a87b10e26) (w 0x1e941bb83450e6e 0xa365a38789051a 0x1e9216dc4f51339 0x17f441c825310d6)) (q (w 0x2bbc3d0432d899a 0x1aa440e87a31cc2 0x16bc3d3879f0caa 0x15840c8832d0f36) (w 0x18d430086110a7e 0x1e2438987a90c62 0x177c07087ab168e 0x144c49b839d02c6))) (q (q (w 0x13e416d828d0492 0x64414187a4865b 0x18ac3088c970bba 0x87c22683030c02) (w 0x24dc1ce840f065a 0x58c27c82db0a26 0x2d1c3c48713099a 0x195210fc28d0492)) (q (w 0x12cc29f850715d2 0x1eac281862d17c6 0x1e9c14685df01c2 0xa0e124821f0f92) (w 0xb6e1bb8e810f49 0xcb630086110822 0x148419ac50710ed 0x14fc2e387ad103a)))) (q (q (q (w 0x2f8c31686fb0caa 0xcb4141842512de 0x133410f87c90f4e 0x2d1c3c487130f52) (w 0x177c07082490f56 0x2e6c59c421f851a 0x2d443d183711372 0x1fc1eb85ab0f3e)) (q (w 0x10743ae87ad00f2 0x109421f86fb1782 0xae416d42838f12 0x2ce432185fb0f46) (w 0x1be41ce858f08ea 0x2f8c14187890cb6 0x96c39f865510c2 0x38410f801b0f4e))) (q (q (w 0x9243d5828d0bbe 0x13345a387130f52 0x144c259850285b7 0x21845f1828305b6) (w 0x96c32a87a70e7e 0x1c4c3d484cd0036 0x177c07087ab168e 0x1c2141c249051a)) (q (w 0xddc05b87a50302 0x2ce4321839d0f46 0x1e24266858f081e 0xa0c3d987ab168e) (w 0x96c39f87130036 0x87c14685df01c2 0x307465c42db8492 0x13e400d82db120e)))))) (q (q (q (q (q (w 0xa3412487130506 0x1aa43d14283843e 0x103c483897105b7 0x11ec30d839d1256) (w 0x1ea4070821f0506 0x9245a387890e26 0xdea070c28d0bbe 0x398428785450d0a)) (q (w 0x177c00d87a70d7a 0xddc3d2800d0f42 0xdc43d184310f3e 0x1e1c320839d0f5a) (w 0x1c4c266860108f6 0x9243d58b470f12 0x195440e825b0e7e 0xa3407087af0c9e))) (q (q (w 0x1ecc2838bd2843f 0x674141c8a90a4e 0x2dc6c9432d85ca 0xcb43d082db1b12) (w 0x1e2438987a9045a 0x207412487ab168e 0x3843d7864f0caa 0xe7216dc28d043e)) (q (w 0x1aa43d18431016e 0xf7c0598c3e816f 0x1084211875d084e 0xe7403c846d0526) (w 0xa72059c4311056 0x2ce410b84af0092 0xdc46b589b91d76 0x6640d080b30f46)))) (q (q (q (w 0x2dc3d082830326 0x1e9c5f182db0f3e 0x1c4c3d484cd056e 0x1a3c36e8b470f12) (w 0x1cfc12487ab1396 0x2074304866f04b6 0x3843d7864f0caa 0x192a059c21f051a)) (q (w 0x92405985130966 0x1132059c21f051a 0x87c1248513126e 0xb6a05bc28d0e26) (w 0x6c3cf87a717c6 0x92438980b70b66 0x28aa059c0b3051a 0x107429083d70a0e))) (q (q (w 0x1eb205bc861103a 0x14fc37d8521066a 0x13fc324863517c6 0x38621287ab0f52) (w 0x1daa0ccc2af0f3d 0x1eba10bc7610e96 0x1d2a10fc75d085a 0x1e8a124c07f04c2)) (q (w 0x1cdc3d287890e36 0x112c15288d084c3 0xa4e41486548507 0x2f3214ec3dd083d) (w 0x310c37442b78b22 0xcb624f895685b7 0x8da19ac50b0e05 0x24c1c143458326))))) (q (q (q (w 0xa745e08e9e8127 0x1ec45f1886886f7 0x23f444643f18f52 0x99c3d244118f3e) (w 0x212c3d342678e6e 0x1fcc4c9877e8863 0x10de39b87e30fae 0x1ecc226cbe30e41)) (q (w 0x17c417a44758f5e 0x1bb421842f586ba 0x97c2e144319352 0x1f8c27587ec89f3) (w 0xa52280c7f30fde 0x21922b3c2250152 0xccc4fd45798302 0x171e11088348b4b))) (q (q (w 0x19722eec5df1571 0xc141858b4503c2 0x79c04085ea83c3 0x17860768d7883cf) (w 0xfde1fb83fd0ae9 0x7060e481c10a45 0x18c20e4ca730b0d 0x14243e543fd90b2)) (w 0x5238f9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,544997684231667760),(6,1581239),(7,100953940049995807582715918),(12,102816082436129),(13,133605495619799),(21,117659959230487),(23,62870636635062723996123271),(27,954875282531164297),(28,73148793777319922036564137),(30,435805674616520401644369838214),(31,9187568551774012547272),(34,16309379303),(37,8707673947492133757067),(38,66498963696978244131782802),(41,981886983751221391),(42,9187482954240879911051),(43,134697758580828),(47,9187568551772603121808),(48,136905372475521),(49,508965585724760081),(50,891425033308082321392344514600),(52,120407261913233),(56,7896026202251344158823),(69,11678122127),(70,117659959230615),(73,792320313167218020417454350351),(76,13577380161132188672017),(77,14020034461607198728221),(86,84122371072029),(89,1810632),(90,34456525915544702910005271),(91,8620618364710574144847311926853702),(99,133605830647955),(102,1099011914909573335),(103,133605361377415),(104,1121499123901980838),(110,752171509736661034),(112,487325726439370870564925864389278107172951),(114,8966176092743833968815),(121,3440768),(123,106113676992527),(126,8929287110393857392779),(127,544971292731113504),(128,1080992562020155440),(129,129207314825421),(130,202317723664461),(137,111230030706492458335535158),(138,1053944574970273850),(141,4722884455657577693222),(145,8634076146574324023435),(146,9187523489386238115992),(149,136902151053472),(151,8523413698179507732623),(153,8966117539901095518355),(155,75264524655623515695136942),(157,1053964373293752467),(159,96722588789153246367678496),(161,12766200844135560872027),(162,616566985868164850988013240472),(167,11806564761258542096416),(168,136901480063142),(169,73148535446313658018480273),(178,85772108693537),(180,85771571175457),(184,7674638263315883827345),(185,106114617417881),(187,1121502421430018193),(195,39881059090166605439738300584648867976),(196,222104838832168),(203,8966135554849025515698),(204,792352656434204515457015595040),(207,999917328870809801),(209,1058448727306551430),(211,999917325514940561),(214,8892371075658583056529),(215,589331096078066865362450088071),(221,1062978719843836079),(224,1612345298024603689),(228,8892402629447102603444),(231,126455515504777),(238,1121528813870252205),(240,960732746783178471124440047654),(243,4722830386070548766731),(245,32340684347767820887670790),(247,17531343052985563827470346),(248,6368939076971017257972522568499240),(249,1932103070188789786),(253,1121527714358427815),(255,596759036515835473191528243345),(267,4665404862538723675837768451358734),(269,960756330244811201601631387680),(270,1116998272919207993),(271,16107307089),(281,130845172359183),(283,13208985781440458965030),(288,1085497267535085729),(292,34155954825249610090799121),(299,136902151078048),(301,3383424),(304,864793393505894432),(307,1080969473349353504),(309,6490960389150973569765994414932000),(310,131951059542065),(314,4464621029226292117529),(317,1441257444345053240),(321,38689906390257224972197943),(323,106115221495953),(325,1094477526070386822),(326,16242155720),(328,128657693294795),(329,70373710807054),(330,1080969475564880016),(331,8634112159971199967296),(334,1504261105521393678),(336,8781708621766947348646),(342,34456378341592113233592338),(343,792352656434416219274722344992),(345,824258249356419210),(347,1657386792460812368),(355,1089987120515678387),(356,1103514962096447634),(358,1378133375638200343),(359,100616656707630),(361,297140974715081595626671513649),(362,7707632598309672750977353947643976),(363,1072091135083769661873400815641),(365,120960507388049),(372,132506856513737),(378,74055672627484382402666666),(379,1094477525533655194),(396,8855491117552640426031),(400,13651707627107141738546),(401,827016490278295077665666449422),(404,1094475326912929942),(405,70730646931632088215584782),(406,8356949515742184425547256006180889),(410,106994657924858337414660178),(413,869290946692645017),(418,13208985781440458965159),(423,508965587939713083),(427,72846414644858892733243558),(429,4464630029826598035485),(434,15705260107),(435,96718788228419618550841369),(438,9150404786065225777184),(445,12323519465981049700366),(451,136349642924089),(453,53199119357154349924098187),(458,8966153569797358133448),(470,16644489273),(471,596759038692839543301761269936),(475,120410953146515),(479,1085463729074946190),(481,7708226808319567020413126003294265),(482,36271648864106050285371436),(492,3357685765020355543046),(497,122060220317767),(499,579425459663930101850738130991),(500,8670987650769452753071),(501,70730646931616696931901520),(502,579425459663930101852751921232),(504,12618662943985624604694),(506,71032730835103356953141386),(507,1630361895557537869),(508,1053962168162811986),(510,9187577560622266007734),(511,198465338834984),(514,1071985919098724522),(515,1058470172212961421),(520,8855301942176215662624),(521,9187320822455069933703),(523,316949224343263281998092230681),(524,133603213631627),(526,183623811153990),(527,183623811153934),(528,183623811121166),(529,183623408467982),(531,224307956056145),(532,6641625096038930120737),(535,16040910894),(536,8929278093849357975578),(539,931005870987166365753912754266),(550,13208904651218371756119),(553,16040943662),(558,1094477525533565062),(561,73148498588877949735952584),(563,599233709365912283561411625098),(568,8929061901823307538601),(570,13208985781440458014807),(578,1540279456911474758),(579,1540279456911474710),(580,1540279456911376406),(581,1540278906820018198),(582,1121502421832769696),(583,3506304),(586,117657945956491),(592,71939572589096243238879400),(593,8929061902373466005673),(597,1558296054712647754),(598,12765664863547799822362),(599,1558296054712582170),(600,1558295504352788506),(601,1099011914909606109),(606,8966135555948537143477),(607,1117024664621293736),(609,35738087718944),(610,1121528813870252208),(611,9187573055923462439080),(612,990912328102002771),(619,13355951674953587712047),(626,7121253956603625078937),(627,827014676889565655721904308271),(628,13577672920946826895440),(629,108203325485551235583762519),(636,111225898279994890608189487),(638,71937986182618902122774670),(640,7261716727097430492021553269448794),(657,8634112156672665083962),(662,5030639291597622262496612872216744),(663,128106460790951),(667,8892371099301103132841),(668,1121523315976298665),(675,136353804386393),(676,122059281146001),(678,8892402629446565486765),(680,7674638254518985408648),(683,72544330885527008106348716),(689,2482304),(691,4868293345967713892567445568340104),(697,589328978649876424612765630598),(700,1085489569477435545),(702,72544220164528519935025322),(705,35737349390365),(709,66528171720760),(713,106115221585966),(716,576491542320398358),(717,8966203114338980913327),(719,8781708637711677890730),(720,8782736489774992637541603795533838),(722,1121523313090437255),(723,614091106047884545611942690984),(731,4722911466257004249113),(739,1094477526070567053),(740,7342531893376476957884493351698472),(741,576527280542253112),(750,136905372541043),(752,11437373171306787553299),(757,4722830383870988599310),(759,16174997679),(762,1630435022207729755),(766,1085498366912733360),(772,3539072),(774,1058470171944280203),(784,601709892007997357694217724042),(788,842273747645841542),(793,75264561580639609889218736),(795,136904768422005),(802,1966209),(803,3408000),(806,66528171884636),(809,544997684231733304),(810,3473536),(811,589312355587743259894876323974),(812,213856219643910),(814,213308745809960),(815,224853617901608),(816,222652312666118),(817,119860794843279),(818,72542633429233969322647584),(819,1040428282691068039),(820,13577312603837364183087),(821,34156102367668756306722833),(822,2810167),(823,3547451),(824,102816283861126),(825,596759037106072699365507956792),(826,8670987650769452613770),(827,4464621023177971605563),(830,3318049),(831,3350817),(832,216057524879400),(834,3187043),(836,164380478373928),(837,136905372393641),(838,940939013525417476616874319901),(839,3514715),(840,12322934004626560786446),(841,218258695880776),(842,136902150979737),(843,842272097640358027),(844,3449191),(845,8855509141299683631179),(846,8966158069546815512711),(847,1094477526070435974),(848,1630365194696540251),(849,3186995),(850,106114953126063),(851,222656742391880),(852,1094445084302598173),(853,1080922740615766075),(854,589330491578065396123341004968),(855,4888642615820127154968210158518447),(856,3449175),(857,3547447),(858,4722852921662146830365),(859,183624683593798),(860,8523413698176957669511),(861,16108044397),(862,13208332681419566800943),(863,1441187618846343216),(866,35738087735338),(867,3547457),(868,8929296118144344219787),(869,195168951697480),(870,1824024375511933004),(871,581901339926824181354634535080),(872,224306009833544),(873,75264155684708844760916147),(874,15772475607),(875,12766200861177051578427),(876,886434589406704404525478527023),(877,576519582283071502),(878,3514703),(880,70428415436174596618125454),(881,131955691233424),(882,122059280818321),(883,3514711),(884,120960238952593),(885,1630365194696540234),(886,3416411),(887,11806425149669288181789),(889,8670969634171383144587),(890,6899915550115495207051),(891,1085496168560468137),(892,74962293209729256948105416),(893,4722848424660730306640),(896,62129588469840),(897,576524531696156754),(898,96718788444595699669467183),(899,8781690634857772146863),(900,13872496542212252172313),(904,3383659),(905,14832853192),(906,3481963),(908,1666398390298755122),(910,136349643120727),(911,70376529690716),(913,66528171753532),(914,3416435),(915,3449203),(916,1121502421430042769),(917,576496490458251296),(918,1121529913046376658),(919,747805852612901954708832616486),(920,62129588011025),(922,2031745),(923,1572993),(924,105563586494497),(925,3473521),(926,7708172342584394489531290641326106),(928,4722848401019082522671),(929,62129588273200),(930,508942495980576800),(931,576487143736950822),(932,4722830383871055749134),(933,31133049948863736691679246),(934,576493741612023834),(935,63779258589244),(936,4464621008333423632416),(937,508942496047685664),(938,4722884453457749278807),(939,124259109585010),(940,74962256293718160435437736),(943,864786795631353905),(947,4722884429816101527578),(948,71939757254718454420955282),(953,132504104591520),(955,9187577553475172229330),(956,119857236893723),(958,13208765039629923311714),(960,111229809345525637985206319),(961,1058442681200550027),(962,59379802447931),(963,63779258589276),(965,576522881690099729),(966,102265050898493),(967,70730204092648842232471616),(968,132504104468526),(969,576527279736946744),(970,8855301942177021755448),(971,4722659247634904252433),(972,6899906536868590977174),(974,1121529914053157037),(986,132504104575136),(987,1080959577744744497),(988,11142698173774585741350),(990,846816880043501910492797386774),(994,8781474434036232544391),(996,126458670014664),(1000,1094506113641406611),(1002,1504264402646474766),(1007,73148646198845036336513074),(1010,1040432681274703918),(1012,8855419057754814152787),(1013,8929174493463661822102),(1016,1094498968694907027),(1019,4868347791147605219670446240555022),(1020,106114953125934),(1023,1071953479747092526),(1025,824258249557745814),(1027,544998782736539673),(1028,1094503914617938054),(1029,8523413698177427456135),(1030,576517383058546710),(1031,12550815771),(1032,100617193595030),(1033,1094503917638443206),(1034,70730388533078430749868174),(1035,13872496542763753201752),(1036,70126036470390186383564864),(1037,12765664862997775466522),(1038,3481959),(1039,1360182748199043086),(1040,100617260703894),(1041,8892375601248845799566),(1042,74962256325246109491986630),(1043,105565331071033),(1045,1058448728514674830),(1046,11142297321521979711530),(1047,12550619179),(1048,828762948495417479),(1049,132504104607790),(1050,133603213631658),(1051,11806425149669892284448),(1053,931042135182631542382517485616),(1055,1089973926577488042),(1056,11142315338119512449038),(1057,12766061192959392145434),(1058,316949224232465717916732751889),(1059,1094477525801844870),(1060,11437787536558037327910),(1061,12766236898774324273178),(1062,136355885252793),(1063,134702456807590),(1064,119860459298963),(1065,109962371203209),(1066,8929138465216331677835),(1067,1085496714558021771),(1068,9003105606937009922230),(1069,576496490189815840),(1072,3481935),(1073,5792971277609987088524),(1074,132506050961568),(1075,3449143),(1078,102814874558598),(1079,8929205986770719359063),(1080,3416379),(1081,4722659247634904195089),(1082,9003002017000365203609),(1083,8781713157805590659281),(1084,1080994216724144288),(1085,8781690611216795689130),(1086,9150679559526753427591),(1087,3481903),(1088,132503701938349),(1090,3547439),(1091,106114617548960),(1092,1040432131183337622),(1093,3416445),(1094,105556874756128),(1095,9187482952041386860713),(1096,842269349062525062),(1097,111829881547431942942285874),(1098,576522881690370096),(1099,132504104665263),(1100,1094504467595583658),(1101,986391134678147211),(1102,1932092074401251350),(1103,119854485659731),(1105,53199119357152700186869899),(1106,1044962120432017583),(1107,1040432130981970062),(1108,13208413754460270542886),(1109,128650578813027),(1110,133056611278947),(1112,74962293218737005958398120),(1113,9866182799),(1114,842274297670213779),(1115,3481969),(1116,96718788228419618752167965),(1117,131957301846188),(1118,74962366888605413948203191),(1119,614090803558139192279955792038),(1120,8670987650769452351531),(1121,864776894657568827),(1122,6494024117452704669832),(1123,1441187618846343200),(1124,72846562335904522965450921),(1125,8781708621217057087630),(1126,8965959894120512315530),(1127,508942495779250208),(1128,576524531696025650),(1129,98967926169768),(1130,3099395317538511470598),(1131,1918659564040838266886),(1132,16643956851),(1133,11142315338119445266446),(1134,9150639008432972570679),(1136,71939720181062681064751242),(1137,132504104665257),(1138,2744448),(1139,83571004350519),(1140,576496490458316832),(1141,1071985919098314891),(1143,1071985919098216587),(1146,3416427),(1147,842274846687944858),(1148,576520133112717354),(1149,1612416766616289350),(1150,1080969473349263407),(1151,1711429987989159996),(1152,132506050625693),(1153,1085496717980688557),(1154,8855301946026721869968),(1155,74962293218737005958660296),(1156,3506368),(1157,1116998273120706712),(1158,8892384613396708196527),(1159,136905439903956),(1160,113643749955257344492765209),(1161,1071962826737049773),(1162,16712007797),(1163,1121529913448865973),(1164,132506050601113),(1165,1121530463741853896),(1166,1121528813870399654),(1167,16711557289),(1168,136902151151792),(1169,1914056233065988110),(1170,8486326530506415587462),(1171,576519582752784426),(1172,16040878255),(1173,16174973137),(1174,1094477526070509718),(1175,14899847328),(1176,1094477526070542490),(1178,133605361377430),(1179,133605831188693),(1180,2941056),(1181,16712106153),(1183,1094498968359362743),(1184,1121502422168363180),(1185,576519582350270546),(1186,33853797224871843798065196),(1187,1071983718934585510),(1188,1099011915513651410),(1189,4722911482202137485337),(1190,1441187618644819997),(1191,131956295245981),(1193,73753441109525380443054255),(1194,1085498366039498801),(1196,1441187618913386528),(1197,8523206506205483950226),(1198,134702725243050),(1199,70427603630808318149271692),(1200,1035952721415782575),(1201,1099011914909311159),(1202,963876435344498711),(1203,576510785049116686),(1204,136902151184556),(1206,121510666264714),(1207,1121530463809020113),(1209,122060489162912),(1210,101716906614955),(1211,71939757254709658328088714),(1212,100616656593031),(1213,15200693639618629533776),(1214,106114953076896),(1215,132505916891348),(1216,837765199746654355),(1217,8043744303020015943879),(1218,1035949974516023496),(1219,122060556214429),(1220,122060220809351),(1221,136905573720217),(1222,9003105606939157643476),(1223,109413756493959),(1224,136904768413865),(1226,8781492447334961905679),(1227,8486331036855090659496),(1228,136905506611381),(1229,126458267304136),(1230,16175161566),(1232,136352328237113),(1233,136904768413849),(1234,69823804974938738677637293),(1235,1121527164602957993),(1236,3408064),(1237,1049465171914449106),(1238,1121529913046130869),(1239,15772475614),(1240,113648177664733993184927800),(1241,8966176093294126874824),(1242,8781695141208057888968),(1243,136905574195431),(1244,5755960661781489606698),(1245,106114416181401),(1246,12618090910408166268998),(1247,1080992019110232231),(1248,12617969311017995788313),(1249,11142342363015744405542),(1250,15975961310911032279054),(1251,1117026313418997970),(1252,8781713157805590659276),(1253,3506289),(1254,1040432681274704047),(1255,1085494515534741673),(1256,101167352135815),(1258,14765711568),(1259,8117526775161846710412),(1260,7416298266895443984529),(1261,8043622682736641327242),(1262,1094477526070321287),(1263,1094501710627995696),(1264,1058470170803527855),(1265,132504104632497),(1266,8929278100444950724658),(1267,133605831123122),(1268,16175128798),(1269,11142914389993918423082),(1270,66497229585940075653529739),(1271,224854490456104),(1272,72544220164528519935303852),(1273,1121529914053157077),(1274,3210111812980367835146),(1275,299615645535660739432410349608),(1276,120960238985361),(1277,1040432681274515591),(1278,195164521971718),(1279,1085489570752209041),(1280,1121499123834757255),(1281,916150591401302634678472015922),(1282,16174817433),(1283,105563586428961),(1284,13577884581334226894896),(1285,8597223194669492920498),(1286,75264635322574957228515506),(1287,9187564044875917402320),(1288,869297544500756640),(1289,133603213631642),(1290,1080943083996905520),(1291,1080969473349713967),(1292,62129386676241),(1293,14430109856),(1294,72544183234974735011741776),(1295,13577884630812250144816),(1296,12618090917005437362198),(1297,9187559539076595622088),(1299,4746598883509989897574609851596936),(1302,8966198612941531087050),(1303,34155991687204313848217632),(1304,71939166783244619765596315),(1305,27506272508045244336586758),(1306,1666466560019808338),(1307,1080934286293073968),(1308,1080985970655518864),(1309,11806461178467112640544),(1310,109416752833195136326058031),(1311,6752228991040647921799),(1312,4169455099202062680104),(1313,1058442131310518411),(1314,75264524673637914204881096),(1315,16711614581),(1316,16711065657),(1317,14020646962701393166393),(1318,131954281414705),(1319,12550619187),(1320,66498742309027761852973196),(1321,1004398935513636999),(1322,8707921672962785804448),(1323,113652604392412726822567977),(1324,1085497267535347881),(1325,579424553153906724231464738985),(1326,8929224050653896802502),(1327,1004399485672038535),(1328,1540287703315832914),(1329,1085498367919333552),(1330,8781708649256550039720),(1331,9150679564477508780242),(1332,1121529913650462901),(1333,1094504467595583690),(1334,1612416770911297606),(1335,1558374120105402394),(1336,106114953126033),(1338,15973703895),(1339,13355960682153648021546),(1340,75264598460616408066244776),(1341,8486367013419199496214),(1343,1071983720075436198),(1344,819750801304248454),(1345,8966180598543021744346),(1346,11585257889863609835570),(1349,129205166907531),(1352,1090000317138518221),(1353,11806461204855794393129),(1356,1071953480082833547),(1357,940931148387079202435282509884),(1358,72544330885527007166808251),(1360,8929224050653896777929),(1361,1085496168560591049),(1363,1094477526137757862),(1365,71939646596776408078729384),(1366,8929061901822569136274),(1367,75264524673627467636146349),(1369,1121502421899804825),(1370,136905439903965),(1371,1121529364297343197),(1375,136901614207129),(1376,136904768495769),(1378,1441187618846277664),(1379,1089973926376145066),(1380,1090000867967975594),(1381,136905439715529),(1383,842273746773524627),(1384,129205167079597),(1385,1080980472828887240),(1388,14430085323),(1389,9187568551774012473544),(1392,8892393620597372199057),(1395,1121529911972421813),(1397,1396214294534086694),(1398,53199119357155448965939336),(1399,73450729886136926427529384),(1400,4206335084795594637352),(1401,136903493353653),(1402,9187564044322335940742),(1403,8892389112049942503569),(1404,136905573933257),(1405,136905574121529),(1406,1666395090622799925),(1407,1711434386572542012),(1408,1842034374364004401),(1409,13208413748962376736809),(1410,6368958884011645846577117779017768),(1412,132505177284623),(1413,8892402627796627038377),(1414,900812295659192457),(1415,1117027411990945952),(1417,136904701190297),(1418,12618090910408166268950),(1419,11806208973588639514641),(1427,4464639049123836264488),(1429,14020646993490134925372),(1430,74962367014719950362837190),(1432,32038674276311596202786826),(1433,102816082509963),(1434,1058448728716075162),(1435,1094503917571096746),(1436,14020102016151365050397),(1437,1558304301117038618),(1439,1657386790648651824),(1440,1441218405574549536),(1442,1747432393037717551),(1443,14832697501),(1444,1819489987075645487),(1448,72846451542859436610936974),(1449,72846377854976078946623630),(1452,1630361895557619754),(1454,106114214731921),(1455,106115020095641),(1456,106114483224721),(1457,133603213394067),(1458,990879889489027212),(1460,1121529913046163637),(1461,8486470643495065673878),(1462,1040428282691272873),(1468,9150670557827942441133),(1471,8966135548799832473746),(1472,1094498968963571890),(1473,1094498968963571893),(1474,6125438744705404038538038238920710),(1475,73450582456316567458594962),(1476,15772475506),(1478,1040432681274695830),(1480,71939609680754869359984774),(1482,31131758528153741401669642),(1484,111829918476942290041921591),(1488,11437499272096421175334),(1491,6369444173129812637842476311650351),(1492,1071984816164249742),(1494,1071983720074961031),(1497,13208990287230585815110),(1500,1080995317913796655),(1501,9187564047075276095689),(1502,9664061455),(1503,105560699969583),(1504,1504258906229702670),(1508,544759509646392561148594585738),(1509,1085496717980573866),(1510,1657386792527921232),(1512,39549218670834482865042382888338112686),(1513,9187577560622870315190),(1514,1441257444344266784),(1515,14362140743),(1517,55012618834602977764950150),(1519,1071959527463968941),(1520,8781492451183923945640),(1521,15435751495),(1523,9664602193),(1525,824256600088977543),(1526,1117026313418776754),(1527,1085464278964977830),(1528,495226796502223161188336926854),(1529,109420848037343917704527946),(1531,8781690634858845749382),(1532,8966189605742276296870),(1533,1035945574924869696),(1534,1117026313418735794),(1536,995415378779332754),(1537,8634076146023963771018),(1538,71937949244090909535092874),(1539,15772401839),(1540,102816753819818),(1541,55919534564749182701256838),(1543,1085498367650988208),(1545,1504261105521393734),(1546,8670987648018593210506),(1550,16175194339),(1554,121510666248348),(1555,999918977533870236),(1556,1121502421899878560),(1560,72846340763301508094984358),(1562,122609775304850),(1563,8191322758107861549202),(1564,8781690634856295686279),(1565,8781442908838773792903),(1567,96217066512527),(1568,6494042137350181625991),(1569,14228791441),(1570,1071953480082710663),(1571,1004399485672153223),(1572,130304208887976),(1573,8228076619823022727334),(1575,132503232192687),(1577,1085496717980590253),(1578,134702725259445),(1579,1067475718978773158),(1582,111225640025577860217970735),(1585,14430027926),(1586,1121528814205984944),(1588,132506051117268),(1592,9187564047073665196177),(1594,13355929156955920621615),(1595,56221839824645732097507474),(1597,9187564047075141615785),(1598,16711688345),(1601,15503966383),(1603,14698152093),(1604,900812294585450633),(1606,120960977617050),(1608,6789217058629136621704),(1609,106115020071065),(1610,73146875099735434166681735),(1612,136902151151776),(1613,13208386729564038815782),(1618,119860794843274),(1620,74962293209700666021634215),(1622,101167351849095),(1624,74962256325246109491724454),(1625,12953329680),(1626,106113677533265),(1630,1103480874954039442),(1632,1121523862846480534),(1633,134155989352568),(1637,9150639029324163661929),(1640,15503941807),(1641,8892389086209204658342),(1643,120960977551514),(1645,12550594707),(1648,72846562340433964538658987),(1651,74962366987671961165291689),(1652,16175128791),(1656,842273747646120104),(1661,128656887865482),(1664,136902151102633),(1669,129205167063215),(1675,1094477526137757831),(1676,6899911046515666509959),(1682,1053939631262097546),(1683,136903225057464),(1687,1058470170803429546),(1688,118209782145048),(1689,8855509141299683270826),(1690,131951059410991),(1692,1826906),(1693,1040432681274720431),(1695,71939609680763665520074886),(1700,16309346410),(1701,15503081578),(1703,7626485627525553365355790273511464),(1704,106115221553305),(1705,106114684625049),(1706,71939609680763665520124038),(1707,11437499272096421175318),(1708,136901614297260),(1711,101716906573991),(1714,16175194158),(1715,122060220809239),(1716,66498447125093785481150608),(1719,1094502817254269129),(1720,1094495120404390089),(1725,16108069005),(1727,114910240563337),(1728,8855301948225745174700),(1732,1099011913835569335),(1735,495231633054083373942468378758),(1736,6863017558368784269427),(1738,98967926202513),(1739,4464639043075850993704),(1740,8781695141208057888977),(1741,1842038771873669164),(1742,824257699600760999),(1745,7708226811946639649682388093968432),(1748,100615582834826),(1749,1914089222441812010),(1750,8781474434586323828871),(1751,9187573052624927580329),(1753,1085498367919128721),(1754,122056529387665),(1755,1657386792259166225),(1756,8966135553199758000274),(1757,1396207697397170198),(1759,1121529914053157073),(1760,16175055023),(1761,136905506693301),(1762,122060019073169),(1764,529893954117180535691449270406),(1766,1121528814339956912),(1767,120960507445393),(1769,12953493657),(1771,891425031574052344718489354278),(1773,1121502421631434912),(1776,136905573802137),(1777,1089998668676251814),(1778,73451025250240728497700998),(1779,8781713157803979694253),(1780,1071985917487882413),(1781,11585037196439035723823),(1782,72845455256526777952116878),(1783,75264561576132708304052391),(1785,828762948696744074),(1788,1121523314298642585),(1791,122060555886737),(1793,869293695404605585),(1794,1360122824748253201),(1798,130304678666394),(1799,9187564047073396924585),(1801,9187573052623585460403),(1802,136902688047273),(1803,8781708637711678005421),(1804,869297544769151130),(1807,8228072111824878878862),(1809,842274297670418578),(1813,136905372786872),(1814,8929282580404407533741),(1817,102815948316811),(1819,62870525914072482363588744),(1820,119857237680263),(1823,134702188298408),(1825,119859250946183),(1826,1121528812595151032),(1827,136905372401833),(1828,495231632500681051731047612550),(1832,601707171445247327774319198361),(1834,71939794188738999694475402),(1835,1040455773703315625),(1836,1040432130444902538),(1837,136905372278937),(1839,136905506594969),(1840,13208337187767973240879),(1841,133603213615258),(1843,1098993770350174322),(1844,131945757810735),(1845,1035930174715650106),(1846,8117526747124300193932),(1847,13355924648408021164079),(1849,1824007880823758854),(1850,824251651280019606),(1852,74962367014719950362878150),(1854,108203104088588605979025455),(1855,13651707570481151828023),(1857,6161933180681942270087),(1858,15975961310911032246286),(1859,11142887365099632590862),(1860,15975934312411535114254),(1861,1085473625149341856),(1870,106114483200145),(1873,54407565547911714012545164),(1881,8781708649256550097035),(1892,122056328028305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4a2c3c6dd0845 0x2fe2149c73717f6 0x211c59a464f8b62 0x196e37287128ca3) (w 0x1f5c3ed83dd0525 0x11c1d388d48527 0xef4228844916b2 0x142459d842307ee)) (q (w 0x21841ee829d1286 0x123c34786550e2a 0x1e4c24182ee877b 0x112634d84aa87ef) (w 0x225214ec6dd0539 0x1e2a228c505084a 0x14fc3ee87650e6e 0x1eac3a587a08907))) (q (q (w 0x1d243b04683885a 0x1a0c3d746878ed6 0x1e9c07a8bbd0d0e 0xf4c2ad8a1b023a) (w 0xf4e47e8737079e 0x14fc0b18b4708a1 0x2ef4341868688a3 0xf4c50d83330f4e)) (q (w 0x1cdc22883cf0ab6 0x1ebc47e8a0702c6 0x11460168e8287a7 0x1a1e2d78ca9049d) (w 0x26c234dcd25144d 0x224c3b646f191b2 0x224c3d6471b8ed6 0x1d2e3d587a90e43)))) (q (q (q (w 0xbfc18081d919e1 0x1d8637384868eb7 0x284a3b2c0051929 0xafc49f8db90192) (w 0x7d41398bee8ed7 0x1b2472a476d8362 0x16b42ce881303fa 0x199639b86648d93)) (q (w 0x1e7a3bfc98b11b1 0x634482478b810e 0x14d40ec8cb08f37 0x1f5e3c688e88a6b) (w 0x1f761c185bb0c7d 0x1eba3f1c4d10da1 0x19ac3d247ed8e02 0x2c2c31a466b8f5e))) (q (q (w 0x10e41ca47ef8ac2 0x26121cac4ef1256 0x181419a419f833e 0xf7433083d90dfa) (w 0x16d4383433587be 0x181615a8db887bf 0x365a0d3c179034d 0x11144a1470783ca)) (q (w 0x34cc6854445899e 0x25f2414c2030b66 0x21944b948399932 0x55408f483d89da) (w 0x8c00e882a90bb 0x21a618982ee90bf 0x80c604895d0c5d 0x21ae24f89c08c5f))))) (q (q (q (q (w 0x3382441c33305f9 0x192429b89cf0ab2 0xb64444489384f2 0x22be0c085029143) (w 0xdf439b861f11d1 0x237e00687a48c3f 0x83400480f11215 0x16c46f248ed801a)) (q (w 0x5340a58afe91e3 0x5362ac81908297 0x2bba2acc3710e45 0x11540cf48f399ce) (w 0x241627784fb18d2 0x1c4a499c8e51825 0x231a49ec01b1ae2 0x1a824a8c36b1496))) (q (q (w 0x102402f49578a12 0x10264338d5680bf 0x1c8c3b384a711a1 0x1ec2391c603054a) (w 0x2e043d8464f8c9e 0x5dc74e8dda92bb 0x1dbc03f87f682ef 0x24f455b476f8f86)) (q (w 0x2fb43d847c38f92 0x18603087368f93 0x179439bc5ff0f61 0x15a22f2c4430a0e) (w 0x35bc38947f78a22 0x110c3b0496b8036 0x25ce54187b092e3 0x354a4c9c18109fd)))) (q (q (q (w 0x36ec29e42898512 0x25064a0879e933f 0x15ea4e0cbe30839 0x1ec20f6c1ed07c2) (w 0x18432243e197fa 0xff43d840618e6a 0x1916030880c87fb 0x1c0a124c42d0491)) (q (w 0x1c542ba89430c72 0x18e603083dd0caa 0x1cd63d2826d1119 0x6c6ff480d9342) (w 0x131a446c4ef00d2 0x309416d44c783ba 0x3524300891b0732 0x96c39f809b0c82))) (q (q (w 0x1ebc0348377015a 0x281c39c87890f4a 0x3662034c06102c6 0xe043c9409b897e) (w 0x126c16dc42b0b8a 0x1c5c39f8a9b0a96 0x2b41bb825b0d82 0x1e243d287af0f66)) (q (w 0x281c0b1888d0f4e 0x1a603080690e72 0x96c38b854b05b5 0x29046d142db80c2) (w 0x1841c18317063a 0x10ae3688b010703 0x12fe43280b31bfd 0x1dac553852b15dd)))))) (q (q (q (q (q (w 0x1e8c18189a104fe 0x1aa43398db30baa 0x1cfc321858f14b2 0x1ea4446843f04b6) (w 0x1e241bb80ad107a 0x1ce403484bf0c92 0x9fe0308163140e 0x9fc181873f1655)) (q (w 0x12fc324867304b6 0x58c3c480ad06ee 0x1840348739140e 0x36fc1b640698f4a) (w 0x17642fb8d890a26 0x19043d7858f0c02 0x94c22188ff0c86 0x1cac4a187a30e7e))) (q (q (w 0xddc26986a904b6 0x1a43c487a90f5a 0x18427687a50c92 0x14fc30f8cc2815b) (w 0x1a14300850f0a42 0x1cfc181821b0c82 0x96c47486990d82 0x134c3d58be301e6)) (q (w 0x1e9c3d4804506ee 0x13bc03485df0f12 0x2b42b784ed0f4a 0x173c5ed404580c2) (w 0x81447788251392 0x263400483990736 0x192429682dd0576 0x23c429781a90a22)))) (q (q (q (w 0x7e42be427f89de 0x192473c85568a5b 0x240c0a6452f8a22 0x53628884ef097a) (w 0x6422a5c6491225 0x155e35288871852 0x34ec4e682b51b29 0x187e3078c428b8b)) (q (w 0x36c0ac81210861 0x13b427984ef00ce 0x1e3a218c4f71566 0x18b430087ad0cd2) (w 0x1ebc38b87810a7e 0x184276842504b6 0x18c430a81908cd3 0x7dc4628abf0066))) (q (q (w 0x10c4334879f049a 0x10fc27b86491566 0xce457946739886 0x10fc53886688d4b) (w 0x28c7368d950f3e 0x1e0635284f709e6 0x19a4042c0850f3d 0x1e0455984310ce6)) (q (w 0x10c627b843f1886 0x1e7c5ef83eb0f4d 0x19240078b090322 0x123c36e842509de) (w 0x582339c06109da 0x1e3e324824d0442 0x47c00e8333020d 0x21964598d7f022e))))) (q (q (q (q (w 0x1e7a3c7c78f0321 0x36c432878f09ce 0x291424786dd0ce6 0x109427786490a2e) (w 0x396c352839909e6 0x18427684f70dc6 0x21943c783ec89cf 0x139c4f980ad01b6)) (q (w 0x13cc21284ef09da 0x2acc3718e5b0d4a 0xdec36c43ed89ee 0x3cc24786990dba) (w 0x1ea2273c0610f4e 0x139a36cc6dd06f6 0x2ef4307853f1316 0x1e7c31985d718ca))) (q (q (w 0xfb40c8854d0b3a 0x109427784ed0c92 0xfb63718e5b0d4a 0x192428a887707cd) (w 0x175e276842509de 0xc1da81b91bc5 0x291428b8de907de 0x19243cf828f0bae)) (q (w 0x13bc2e985d109da 0x22341df8190911b 0x18b4307847f10ca 0x174c46989a31582) (w 0x1a943718e5b07da 0x13dc27783990736 0x64c17587a087db 0x219c36e800f132a)))) (q (q (q (w 0x2dfc14d80f3091e 0x13bc3248d990bfe 0x219603084ed084a 0x22363d286bf0f45) (w 0x2316030825b0d82 0x23be43285f106ba 0x23bc6f4805b1949 0x8945b2815d186a)) (q (w 0xc0c1a088d30322 0x18d43168e5f008a 0x19244d1890f1582 0x94c27b84f309da) (w 0x1b6424748ef87da 0x14ac16289950db3 0x1e9c324898d0bf6 0x18461a84ed09de))) (q (q (w 0x23c456388c491e3 0x30405d8bf0932b 0x13dc2128995000a 0x98205dc3cf0ad2) (w 0x2ec0ae8361140e 0xcfc31588d30532 0x94c27b84f30672 0xf3c220840d03aa)) (q (w 0x2ee1f6892b11de 0x14c5bf852b1029 0x2eb4128426189da 0xd7422e85f1036a) (w 0x2d940ae8c3504c2 0x234c30c8de9008a 0x192414a879b0532 0x7542b484f709e6))))))) (q (q (q (q (q (q (w 0xf3c220840d0802 0xfb4495863118fa 0xc0c05d426191de 0x17c41ef40bb84c2) (w 0x1e6c1da8d3b0c32 0x262c19989fb052a 0xf3c2b480bb001a 0x13bc49588ef03aa)) (q (w 0x17c450540bb87da 0x17fc17c853c84c3 0x363c0788c3504c2 0x13bc32489fb076a) (w 0x1b7a130c3cf09ee 0x23f443b800f1d12 0xbec3cf85f1177a 0x15a44df888f154e))) (q (q (w 0x13b4324861904c2 0x2acc1f6842509de 0xccc4c584f70176 0x268c1e784410816) (w 0xb8c4e88e4884c3 0x98214ac18d05ba 0xccc1e782951256 0xfb427b89a31316)) (q (w 0x1e7c5de84e684c3 0x4740698107188a 0x15a402281db023e 0x1094276864915b6) (w 0x349c27b80bb1566 0x98431a892b0a7e 0x402083c3ed09de 0x1924622879f11fa)))) (q (q (q (w 0x2852080c0610a7e 0x297c0edc79f11fa 0x2ec5598101023a 0x18d4495853f09ee) (w 0x3722080c06107da 0x11453581010076 0x102c27b80bb1566 0x98449584410802)) (q (w 0x2c4c69383ed09de 0x322408f403b820e 0xec30c82e30232 0x18c469381071626) (w 0x120a01dc3ed09ee 0x1e7c1e988fd10b6 0x145a080c0610606 0x40435c81b50542))) (q (q (w 0x2ec55986490322 0xec1a0833909ee 0x4061f6890f1256 0x123c36e8365083d) (w 0x7dc07e8bdb00f2 0x1e8a07ec06109da 0x44c17582a503ea 0x96c079871710ce)) (q (w 0x224127824d0326 0x1ec4324819101fa 0x102c08081db00c2 0x243c29f892b0882) (w 0x2acc1f684251596 0xc0c13084f70176 0x18401d83410672 0x23c4459824e81fb))))) (q (q (q (q (w 0x26342958a170f3e 0x13b4324853f0c56 0x4063ce842509de 0x1e4083c0610db1) (w 0x44e27787a709da 0x9340edcb6512b5 0x10341da853b0226 0x13dc2798425072e)) (q (w 0xa5632484ef008a 0x44c126822103b5 0x109414a839d128e 0x64402284f709e6) (w 0x251c1da41138c92 0x192408981b90a76 0x2394210411389de 0x84127879f177a))) (q (q (w 0x184324853b073e 0x1e7c5de810683b7 0x40408981db036a 0x109427680fd0322) (w 0x13dc05d8ab307da 0xce427782610f4e 0x2dfa07ec03b0682 0x128400281f5186a)) (q (w 0x3c5de879f0ae6 0x1924289848f0dba 0x40603084ef09da 0x23f410b86830edd) (w 0x404367879f177a 0x64449584ef0f4e 0x24ac56d4101884a 0xd0407e81011596)))) (q (q (q (w 0x2acc130803b0672 0xee27b83ed0176 0x3a05dc4510379 0x1924367824f00f2) (w 0x3a07ec4ef09da 0x192403c866314ca 0x40621284ef09da 0x192453283d71381)) (q (w 0x1aec27c4107884a 0x44e03087a50f5e 0x44c3c080fd0f3d 0xd0419f80bb020e) (w 0x1a9428a84f7084a 0x10ec56d891b08fe 0x123c36e825b0e2e 0x13bc3d3803b087e))) (q (q (w 0xcc2b440bb80c2 0x2ea07ec635023e 0x246c23f80fd0666 0x10ec21f84f715b6) (w 0x18443740bb8076 0x41e6cc850701fb 0x13b432486010c56 0x44e27787a70176)) (q (w 0x1e7c3d78bbf1129 0x16fa0dec0610a7e 0x1e343d789b9022a 0x1c5c3d480610f4a) (w 0x232c12681df04b6 0x56c052809f037a 0x3140c8835f022e 0x14fc23582c70192)))))) (q (q (q (q (q (w 0x1924089862d0902 0x10fc27b84f3084a 0x2ec58984ed0076 0x13bc199833f0672) (w 0x1ae4004409f80c2 0x10c43c086690f3e 0x35406d833f0a2e 0x10fc05d839d013e)) (q (w 0x29601d843b086a 0x32945e882270f05 0x13bc3248a6510ee 0x13b40c884350876) (w 0x14ac0a981bc818b 0x18b40528191018a 0xcfc1ce809f08fe 0x109427783330672))) (q (q (w 0xec21f84350876 0x1e9a04fc0bb1626 0x1eba052c50701fa 0x21dc2c7825b12f6) (w 0x10942778649014a 0x14fc30084ed087e 0xec04f86310c6a 0x56450e40a580c2)) (q (w 0x29421880090182 0x46408f802d0142 0x13cc212861908fe 0x13b401d843f09ee) (w 0x18d429f86310c02 0x185462140a5813e 0xec04f8631014a 0xec30f8630813f)))) (q (q (q (w 0x39b462140a5813e 0xcfc0c8804500da 0x27c72f80a50682 0xee27b84f30076) (w 0xec27b8b610685 0x21ea04fc93b0322 0x18438240a58c92 0x30603088948177)) (q (w 0x228c12980c58f5e 0x2d940ae8053028e 0x13dc279842509da 0x18b429f843f0076) (w 0x356006804500da 0x3546c4847902c1 0x27c006804500da 0x13cc307893b0322))) (q (q (w 0x1e9a04fcc4309ee 0x1e7c0308bbd0db2 0x109432486e30a9a 0x13bc49d8191013e) (w 0x24ac3fb40d589da 0x24ec1e780d5131a 0x35627784ed0c5a 0xf5c3cf8bbd083d)) (q (w 0x123c6f4826f0dba 0x109432480450722 0x57207ec06109ee 0x37a41128ca500b6) (w 0x13dc27984ed0c92 0x16c035815c8227 0x8a42c4405b994a 0x3f402d8a510442))))) (q (q (q (q (w 0x13dc27984ed0c92 0x13b40fe82f480b7 0x183c01d805a80d7 0x1d400380de80b7) (w 0x1d6528840d1ad2 0x16c0c8812b008a 0x13dc27980d50c1e 0x1d202dc09f0076)) (q (w 0x183c02284f309ee 0x13dc0c8812b1276 0x294206ac09f0076 0x171c2898dbf0dc6) (w 0x13b402283430ed6 0xec27b84f309de 0x3540c5805b013e 0x21942f8862c81bf))) (q (q (w 0x3f429f8a3681fb 0x1b8c1618253186a 0x343da8a110722 0x13dc21280d501be) (w 0x18402d809f0606 0xe441128a5081ab 0xc642ab879e81bf 0x13cc49580df01fb)) (q (w 0x37e01d84ed09ee 0x183c4f9851310b1 0x27c00680df0dc6 0x13206fc0d500b6) (w 0x279c2fb82c108f2 0x1b8c30789f30a26 0x16c04f84f709e6 0xd0c02280d509da)))) (q (q (q (w 0x13601d818b01be 0x1d743d1816b0cd5 0x24ac3d687750f4a 0xec21280df009a) (w 0x13606a805b013e 0x24ec022860f00e9 0x27c02681910256 0x13601d84f709e6)) (q (w 0x123c3d48bbd0539 0x21dc4d287ad0f3e 0x13bc21284ed0c92 0x7e40de405b80c2) (w 0x64402d85170b3e 0xd0c220840b0802 0x18640ec892b1236 0xec2128649121e))) (q (q (w 0x51a02dc04d1596 0x7dc110815d01ae 0x2c243cf86e10f1e 0x13bc2768101001e) (w 0x62c27b84f3084a 0x123c33986dd0ba6 0x25bc2e985150c66 0x1b8c026862d136e)) (q (w 0x1d6030818b00b6 0x3c4118b090f3d 0x109424786dd0202 0x14540c584ef09da) (w 0x21da04fc061009a 0x192428a809f0b3a 0x18ac083804d09da 0x13b432480750c02)))))))) (q (q (q (q (q (q (q (w 0x1b8c27787a7009a 0x1f5c3d2407580b6 0x11fc6b4816500c2 0xe6c03a81911276) (w 0xec27b84f300b6 0x141c437405b8606 0x27e03084ed00eb 0xa400488551d65)) (q (w 0x192404f81450766 0x2343d3893b0c02 0x14ec1f840d589de 0x1ac406a8005076a) (w 0x30c463d808b01e6 0x243c3d3802b0dc6 0x7340e981d71322 0x13bc324818b03b2))) (q (q (w 0x13456584ed0076 0x145a06ac06100b6 0x249457a8d990d92 0x336c1da835f159e) (w 0x13b43248005057a 0x35e2198acb09de 0x2914632859d0a2d 0x145448183e681bf)) (q (w 0x29443ca40df81be 0x13cc3718441081a 0x406565803b09ee 0x18b402a847f1791) (w 0x8942e9836106ba 0x35c06f892b11a6 0x13b4324879f0202 0x13dc279842509de)))) (q (q (q (w 0x1bd404440d79596 0x1db413983bf0496 0x4ba044c1f50c92 0x385c0d988a70a2e) (w 0x1b8c2208adb0802 0x13bc32481f50112 0xd0c0c880d71596 0xc0c01d805b01aa)) (q (w 0x25f441f405b809a 0x10243d14089801a 0x22403080f30f42 0xac27b87b10606) (w 0x13bc02d800d0076 0x198c451405b809a 0x13b407e40d5994a 0xa0474e80d51592))) (q (q (w 0x21e40c880891072 0x13b401d84f70256 0x22602d843f009a 0x195a06bc061091d) (w 0xc6206fc6491b5a 0x29c576822106ba 0x10fc276885305e6 0x29e27b80df0f3e)) (q (w 0x5c18083591c85 0x2bb40ae822b007a 0x13dc27984ed00da 0x37c05387950316) (w 0x10d42d1830309ee 0x26941f5403d887e 0x13bc3ca81f50f4e 0x246a053c51709da))))) (q (q (q (q (w 0xd6423f80091016 0x2d940ae816100a6 0x12c11580a714a2 0x1094276803d013a) (w 0xd0c18184f709e6 0x10d42d185170316 0x2b2c02d8089087e 0x31201ec03b009a)) (q (w 0x58423f862d0a7e 0x13dc279842514a2 0x28c13887950076 0x10fc181803d04a6) (w 0xf601d808900b6 0x44c3cf84290cc9 0x62c21f803b04e2 0x14e18187948097))) (q (q (w 0x1c5c2f685bf0fd1 0xa6c4d4825b0e4a 0x14fc115835d0b1e 0x11fc0a3862d03fa) (w 0x2d940ae81610716 0x1094277805300da 0x141c21f87b109e6 0x12c06a8a651886)) (q (w 0xec181804d0112 0x192401e84ed09ee 0x14e030805b0316 0x145402981f90149) (w 0xf402580d514ca 0x13b4324818b0686 0x134181803b09ee 0xfc201ec08900b6)))) (q (q (q (w 0x27c4d380f30d62 0x264430087a70056 0xf40c881d91276 0x13bc2768649009a) (w 0x2201ec0610076 0x27405080c90052 0x56c295852900ce 0x1142fc85fb02c2)) (q (w 0x9ea025c4f709e6 0x3240ad825b0d82 0x12c621848108d6 0x13cc276843f1236) (w 0xb6419b830309ee 0x13bc193808d05be 0xb8431683cf0076 0x302025c061007a))) (q (q (w 0xcdc21287af149a 0xf4170862d0a7e 0x15cc3cf404d8096 0x11423585d7000a) (w 0x24ac2e98d690902 0x13421989b712de 0xb7c193862d0096 0x6340c7833705c2)) (q (w 0x13bc2768649007a 0x1e7a01ec4f709e6 0x13cc03c8b090f1e 0x123c36e800f09ee) (w 0x183c23f86330ce6 0x13bc276892b0c2a 0x17347158631084a 0xf431a85d30ac2)))))) (q (q (q (q (q (w 0x163c43b404b80c2 0x163c43b86ba809b 0x109432485bf00a7 0x12c01e86350a7e) (w 0x184276825b0e2e 0x1e9c03a804b0f5e 0xf4318860109de 0xe3a02dc06109da)) (q (w 0x110203ac03d09ee 0x2944039c07300da 0xec27b84f30322 0x183c308804b1a4e) (w 0x1d4022803d0c62 0x1a64070403b80b6 0x13dc27984ed01e6 0xec2ae818b1176))) (q (q (w 0x184025803d0c6a 0x113201dc4ef0f4e 0xf63d9826d13be 0x1ebc07986990f4a) (w 0x24ac28387a7084a 0x13b401d861b131a 0x35a2025c06109de 0x16e16f8161081a)) (q (w 0x1e943d1826d0985 0xf44644811880eb 0x2260c68c9101b2 0x2763ae816b0ee9) (w 0x1d43d2809f8112 0x13cc025892b00b6 0xf2025c04509ee 0x1e9403087af1272)))) (q (q (q (w 0x186c495898d0a0e 0xec212804b031e 0xf627684ef0f4e 0x1eb4445804d0c7d) (w 0x1d0c4d4836b0a0e 0x1e8c3d7826d0e06 0x1ea422588d90f4a 0x13b43d384250c92)) (q (w 0x184277803b0f62 0x352201ec03d1256 0x1ea43d7844d0d42 0x1a6438a804b8f66) (w 0x263428380f30caa 0x24ac27784ed0f4e 0x13dc01d803d161e 0xa0c3d0404d80c2))) (q (q (w 0x1ec446c87a90f46 0xec01e800d009a 0x18427684ef0f4e 0xe7c1ef879e807b) (w 0x1b6c49987ab1612 0x163c43b87ad115a 0x343d2836b0c7e 0x2e6443787a10a0e)) (q (w 0x109432485df11b2 0x96c39f84ed0f52 0x18401d80f30e4e 0x130c02d809e809b) (w 0x16e1298273189e 0x1e145f184a90839 0x77c2c781b30e9a 0x16c1268687049e))))) (q (q (q (q (w 0x192400687a506d6 0x1aa43c484f709e6 0xdec584879f00f2 0x1b743d1804d0f62) (w 0x1e9c212803b091e 0x1b8c27687a909de 0x231a02dc061007a 0x1e944d0836b0126)) (q (w 0x1e7c02d877300c2 0x1343d8837b1612 0x96c24786c10dba 0x1b8c3d384f7084a) (w 0x13b43d4875d007a 0x184277803b0f46 0x45c5868300807b 0x63c716404d9cea))) (q (q (w 0x2f8c36e841c80b7 0x1d60308d49091e 0x1f403d84d30001 0xa9c20f881b0956) (w 0x123c46886dd0d1e 0x1ec446c80610896 0xec1a4842500ea 0x62b784ed0f52)) (q (w 0x366458485eb0f55 0x27c42e6879f03be 0x141c43b89e10b1a 0x1ec402d88d910de) (w 0xec27787a70c92 0x16e03087a109da 0x2d444f085070095 0x2f0403c8bbd0f3e)))) (q (q (q (w 0x1eac34c86dd0e2a 0x3524079848f0caa 0x15bc00083d700b6 0x13bc3d3803d084a) (w 0x1e84276875d0076 0x141c6cc400180c2 0x1ebc3f686a10a7e 0x1ea421284ef0c92)) (q (w 0x64c1fb405b89da 0x19246cc853d0a7e 0x13bc07988670f4e 0x117203ac061073e) (w 0x2d4c022853b036a 0xeb43b980750a2e 0x1e45de879f00b6 0x1c543d5839f083e))) (q (q (w 0x195437d89330dba 0x43d68365091e 0x19243d987a90f42 0xf427b842509da) (w 0x18401d84ef0f4e 0x241e88a3e8003 0x56c0b0813100e6 0x1edc0ef80dc80b7)) (q (w 0x2fac1ae83010f3e 0x2342039c06101ea 0x34c00480730536 0x427b84f300b6) (w 0x16e030803d1c66 0x21d40ad80c908d5 0x27b4498407381b6 0x3d4078800910da))))))) (q (q (q (q (q (q (w 0x10e449580db009a 0x3402284f709e6 0x136000803d057e 0x4d44668c351179) (w 0x1343718a130262 0x3401e803b008a 0x18ec2ba404d8002 0x23a41ee85070e2a)) (q (w 0x35243b586550b96 0x18400687a50f52 0x1ee24f858a80eb 0x21cc28986c10331) (w 0x1ec43b5807504b6 0xe1c04e849f00f6 0x13b43ae87b30eea 0x343d284ef0f4e))) (q (q (w 0x22b44a2407580c2 0xdcc3cf82af0c4a 0x1e5c24d884504c6 0x1ec42c5885b11d2) (w 0x18412d87330d82 0xc0c45a8e2280f7 0x21bc00687a500f6 0x1e9c22588d10536)) (q (w 0x1ec427687a909de 0x34fc1f8407b80c2 0x37cc04480e30d2e 0x13dc32489d105fa) (w 0x21bc28380f30d62 0x1e9c22588d10536 0x1ec0b484ed0f52 0x1d402687b111b2)))) (q (q (q (w 0xec3d9875d09de 0x343d28425007a 0x16a03ec0610002 0x185c0c880731256) (w 0x5a403e8325065e 0x1ec446c844b00f6 0x1e9c3d28075009a 0x343d9875d0f52)) (q (w 0x13bc276803d0002 0xec27b84f3084a 0xcbc04d86f0807b 0x1ccc3d786490606) (w 0x2364437850704b6 0xf421f803b0f62 0x18427787a709da 0x38c41283f0809b))) (q (q (w 0x1344e882fd076a 0xa6c358843b0c92 0x141c07987270642 0xec3d888d910de) (w 0x1e9c276803d087e 0x27da026c06109de 0x170c2df84d10432 0xa7c6a7864d0c7e)) (q (w 0xc8452b804d0f42 0x1ecc21287b111b2 0x11b43d787a70f52 0x1cfc39987171886) (w 0x10fc079872704b6 0x13bc01d84ed007a 0x1924029404d80c2 0x14e01e843f09da))))) (q (q (q (q (w 0xe1c006853f1031 0x1e8428384850c46 0x105c437849f1222 0x13446c844b0eea) (w 0x1e9c3d487b30f62 0x3cc358825b0e66 0x184277803b09da 0x14fc6cc8236809b)) (q (w 0x14c2e185bf0466 0x134025837b0a0e 0x1c5c34c86dd0e2a 0x96c079848f0caa) (w 0x19243d487a70f5e 0xec21284ef09da 0xee030803d087e 0x1c0a01ecccb0ff9))) (q (q (w 0x12e030844b0c06 0x18426885970e3d 0x299c3098948809b 0xa9418281f080a7) (w 0x9cc669405b838a 0x1d644c87b080e7 0x326203dc51114d1 0x1ec203ecbbd0306)) (q (w 0xad43d8408988b6 0x26e15c87b08127 0x1ec204fc2bb0f61 0x17dc3d840a38c22) (w 0x3062fd87b0814f 0x1ec2062c5110f61 0x177c28b40c9908e 0x376030838881ab)))) (q (q (q (w 0x11a206fc0610705 0x18431340e18bbe 0x3f6030862481e3 0x1ec2080c4550f61) (w 0x11643d8410788ae 0x45623087b08227 0x1ec208fc45f0f61 0x1842e141318be6)) (q (w 0x516030863c826b 0x17020a3c0610c85 0x18431f415380c2 0x56e030864082b3) (w 0x1ec20b0c2bf0f61 0xb043d841698c1e 0x666030838482d7 0x243a0dec5df0a29))) (q (q (w 0x24fc3d841db8bbe 0x7de4e387b083e3 0x1ec210bc0610b31 0x1842db4219925a) (w 0x93653387b08457 0x1ec2130c5df14b9 0x204c3d8426393e6 0x96e030825a84db)) (q (w 0x1822140c0610b95 0x184079428380c2 0xa56030864681e7 0x250a14cc0610ca9) (w 0x24dc3d8429d80c2 0xad6030868c8543 0x2ada15cc0610d69 0x29ac3d842bb8bbe)))))) (q (q (q (q (q (w 0xafe03082d4857b 0x2a82160c5df1595 0x26343d842c38bbe 0xb564cc87b0858f) (w 0x2a4216fcaef0f61 0x1843aa42e38bbe 0xc6659687b085eb 0x1ec219bc06106cd)) (q (w 0x2e1c3d841338266 0xd0e5c187b08673 0x1ec21b3c5df1559 0x28b43d8438397a6) (w 0xe265b487b0870b 0x46a1c5c5df1569 0x2d8c3d8411b80c2 0xf4603087028767))) (q (q (w 0x1ec21e9c9b30f61 0x3343d840cf819e 0xf7e68b87b0819b 0x1ec21f3c9630f61) (w 0x2a9c3d843eb906a 0xfde57387b087db 0x1ec2204cb7f0f61 0x1844b3440d926a)) (q (w 0x10a62ef8ac8882f 0x1d02218c0610e79 0x184395443380c2 0x10e64d687b0886b) (w 0x37ba228cdb90f61 0x2cdc3d844558bbe 0x11666d787b088af 0xdb222dc0610e8d)))) (q (q (q (w 0x1843a4436d80c2 0x1186030874c88bf 0x1d9a234ce510f61 0x177c501446b80c2) (w 0x11fe030879288db 0x128a240c0611671 0x177c3f544838bbe 0x128e43e87b0891f)) (q (w 0x1ec201cc5df0071 0x6c3d840c7818e 0x12a634e87b08037 0x17aa22ec45d0f61) (w 0x10643d844e780c2 0x13ce34f87b08833 0x1ec2135c06104d5 0x1841fc42f785ee))) (q (q (w 0x1ec403086a887f3 0xfe2ef803e89ef 0x378a27cce130f61 0x177c23845118bbe) (w 0x119e2ef846688e3 0x2b1a28ac5df107d 0x20243d845178bbe 0x14ae030885a8a53)) (q (w 0x118a2abc0610b41 0x370c3d844638bbe 0x158603088728abb 0x1ec225ec4bd0f61) (w 0x1842b140e581ca 0x15a603088b88ac7 0x249a2b9c9170f61 0x254c3d8458d80c2))))) (q (q (q (q (w 0x65e0cb87b08b2f 0x23e22ccca130f61 0x184157459f80c2 0x16862ef884a855f) (w 0x1ec22d1c0610df5 0x177c3ef44b38966 0x16fe3ce87b08b6f 0x2822145c28b0f61)) (q (w 0x18450f45c180c2 0x171e2ef89e48b87 0x23422e5c7d10f61 0x27743d845cd80c2) (w 0x175e39687b08ba7 0x1ec2195c0610655 0x28f43d845eb8c42 0x17ce53487b08be3))) (q (q (w 0x1c22fbc06111d1 0x18404c407180c2 0x17e603089b08133 0x1ec22fdc0611295) (w 0x177c146437b86f6 0x17fe3f887b0851b 0x86a1f8c5df07e1 0x1844dc421b80c2)) (q (w 0x183e53c87b08c13 0x1ec20f3c06103cd 0x18143d846119cc6 0xef603083bc8c0b) (w 0x1d921cac3950f61 0x18437846138bbe 0x186603087dc8c2f 0xcd230fc6510f61)))) (q (q (q (w 0x177c164433580c2 0x18863b587b08593 0x1ec2222c0610889 0x23cc3d8459b8b36) (w 0x189648287b08c47 0x368a313c0611265 0x1844a8463380c2 0x18fe49e87b08c7b)) (q (w 0x1c8a02fc5df00bd 0x25ac3d8406180c2 0x131e26387b08bbf 0x1ec2320ce5f0f61) (w 0x1a43d843298652 0x2b605687b080d3 0x1ec213fc27f0f61 0x5343d8452f8a5e))) (q (q (w 0x11602287b0829b 0x1ec22e2c5c50f61 0x14c3d8406b80d6 0x1ee03d87b080a7) (w 0x37fa321c75f103d 0x428246478cb6 0x28e4070400189fe 0x19560c588c88ca3)) (q (w 0x195e1d9889106c1 0x35a32dc25b0e7d 0xa520f9c4d303e6 0x110c25886638dda) (w 0x19a630180fc8ccb 0xd52335c30d0bed 0x4a426983710862 0xd56300815a8253))))))))) (q (q (q (q (q (q (q (q (w 0x10c614c85091b55 0x326a339c25b0d81 0xf140a946838a82 0x1b9c06b4153826a) (w 0x1eec15285b6878b 0xf161e28b148d0f 0x1a36374803b1bfd 0x141206fc67301bd)) (q (w 0x5546e7467390ba 0x28428240db81b6 0x19ca01ac035168e 0xcc05480af03a6) (w 0x28606d81168067 0x29a06dc29b0181 0x221c09241178886 0x156c0de8a9c82ab))) (q (q (w 0x36d2339c38b0bba 0xdac2fb469d82f2 0x1b0c44581588d3f 0x1a9626e801a8d43) (w 0x1eca354c8291555 0x207414c46b5861e 0xdb61b687a48d73 0x124221ec43d15c1)) (q (w 0x157c21e449189e2 0x1b0e22585cc887b 0x1282364c19d08b5 0x1b3e0c585af03ea) (w 0xa16142806d0161 0x1cda214c58f0851 0x30c20646d9817e 0x36a19cc33912ba)))) (q (q (q (w 0x141c5d940db8c02 0x1b7e5d481908db7 0xf143f983130b15 0x80c06a46e181d6) (w 0x1ba60e98e5716da 0x14da317c62f01a9 0x4ba29bc89301aa 0x92c127820301aa)) (q (w 0xc3c0cc46f18c92 0x1bee2ee8a448deb 0x1c0e1cc855b03b5 0x12b2382c78d1185) (w 0x196c47f44ad89a6 0x1c7e2c884308cb7 0x1f1a0ddc1bb0f3d 0x35a391c7cf119e))) (q (q (w 0x1e343e3472b913a 0x268446747058e0a 0x3002396c7af0f4a 0x38400d44b5896a) (w 0x1cf632287aa81c3 0x72206cc0d902ad 0x3ac43441c98b56 0x1d1e32a85a68e83)) (q (w 0x17dc21a847305a5 0x1eaa169c74f0cb6 0xe7c28f853f0a76 0x1d04435847f0326) (w 0xa0c35987750626 0x2562239c0d70dce 0x11ca32dc7a5149a 0x11ce30e87a70e3a))))) (q (q (q (q (w 0x1992272cc9309c9 0x198c2d046658242 0x4841b2866507ee 0x346406844a5894a) (w 0x2b12331c18f064e 0x16e1b588c700b6 0x379a332c2151661 0x6c31247498b3a)) (q (w 0x5f60be8ab28e9b 0xb12209c6630825 0xb1616e8e3f00d6 0xc641f7814d12ed) (w 0xb1416383990736 0x16c432584ef08a2 0x6dc13681d1018a 0xc002864f036a))) (q (q (w 0x13ec1628450836b 0xe742008ad90806 0xe0c2ad860f02d2 0x74406285b1036a) (w 0x193c0db800504da 0x3146418b90836b 0x13bc162c1b50b62 0x114427c827e8633)) (q (w 0x14ba13fc0c50812 0x27c03d8757075e 0x17ac33a8191047a 0xec072827f000e) (w 0x16c45c88319058a 0x193c13681d1018a 0x1b640af407b836a 0x24203816b018e)))) (q (q (q (w 0x18844bb83ef12da 0x12d44eb409f89de 0x5d465e40e5986a 0x186a13fc15d02be) (w 0x9fc1508b470ab6 0x299402880e5014e 0x27c00388eb0c0a 0x3142d884ef008a)) (q (w 0x340da826d03a2 0x26bc327807b0366 0xbcc31a824c80a3 0x16c4202839d14fe) (w 0x131c354407b818a 0x1ec204824d134e 0xfbc003845108ca 0xe741e483cb0756))) (q (q (w 0x3142d8840508ae 0x57c022407b80a2 0x35ec00687690c96 0x44c27c847907ce) (w 0x1d413185d702d2 0x1ec15087570b62 0x15b41e9409f818a 0xed2072c5a90316)) (q (w 0x115c08083ef0006 0xe6402885b1080a 0xed2080c0c500f6 0x1d45e581af19d2) (w 0xe6402885b1080a 0x40402980c500f6 0x1aa42044053813e 0x124c658856d05f2)))))) (q (q (q (q (q (w 0x16a4072818b09de 0x16c4202807500a6 0x31403d87570732 0x115c4288101013e) (w 0x14e06285b1080a 0x9c012862b18ed 0xf4c0358737000a 0x6441638983076a)) (q (w 0x17cc4d389d509f6 0x1d602880c50b62 0x260c1d8811f0011 0x25cc1cb8075049a) (w 0x3142d888771392 0x14c15e805d00a2 0x1ec1cd89c880f7 0x25da03dc0c50b62))) (q (q (w 0x9c2e7814d049e 0xed41e98003175a 0x1442d884fb09de 0x16041cd83850732) (w 0x314150805300f6 0x27c01d864a813f 0x27544c1409f8b62 0x103c2058075049a)) (q (w 0x27c03d8051073a 0x1144310898080eb 0x72c11e8e3f1556 0xeac1c28c0f058e) (w 0x16c41cb8a7f0796 0x88c2c08051018a 0x1d404f805300f6 0x82c3108a8080a3)))) (q (q (q (w 0x269c0dc4053841e 0x2d1c6fc8ea280eb 0x34022827f09ea 0x7dc4ad864b00ea) (w 0x13c228846505ba 0xb1c001800700b2 0x18840d9820e809f 0x1ee5a3804480eb)) (q (w 0x18ac1ce8e19082a 0x88c1108aab0ab6 0xec163820b0316 0xbda04fc05100ea) (w 0x10241ac809f0352 0xfcc228846503ee 0x14402780750c96 0x31606383b2813f))) (q (q (w 0x18ac5a3838d0089 0xec1ce89b5082a 0x13d40ab84e281cb 0x1144b2872a8203) (w 0x2fc080800102be 0x85c3d040bf8886 0x40af804512ca 0x1cdc14d80bd0202)) (q (w 0xf3418180ab017e 0x156c2998635073e 0x88430d80e5072e 0x314106818f0446) (w 0x31c029823d0486 0xec03a809f000a 0x14402783f30c96 0x492000c2c70f4e))))) (q (q (q (q (w 0x3964204404f8ab6 0x8944598c0a80a7 0x34c080811913b2 0x13841ce800509ea) (w 0x6e41ce855b02aa 0x14c00280c302d6 0x1cdc0fb89a71c7e 0x14e1b084e109ea)) (q (w 0x26d203ac4cd07f1 0x30941c78b0f0c56 0x13b42778649008a 0x1d204fc4b309ea) (w 0x1d627680510886 0x2fdc04f800100a5 0x13bc0028007018e 0xa8403a84b309da))) (q (q (w 0x29fc07240078c92 0x383400088d30442 0x13b4277864906c2 0x2d1c71c40018322) (w 0x112029ca7f17ee 0x26d45a3862b071e 0x12cc27a84ef0c92 0x14cc01380c8813f)) (q (w 0x27c612855b0d2e 0xb7427684ef00a6 0x432489a70966 0x1cdc16e82910812) (w 0x7dc32489a70966 0x13b402882a100ea 0x1b4c03d4001800e 0x1cdc0fb8001001a)))) (q (q (q (w 0x85a000c2a100ea 0x69a003c5cd1492 0x9c4620402789de 0x1d626e850480a7) (w 0x1ee39c81a70139 0x1fba04fc18b0d59 0x2d1a05ec6490076 0x11431a85050aca)) (q (w 0x58c09540bf8682 0x31604e87a48187 0x2c40108067011d 0xdc2b283d5015e) (w 0x14140b484e1168e 0x31448f803b1276 0x23e0618163008a 0x116429c845d14b5))) (q (q (w 0xdc2b283d50772 0x3142708b4714a6 0xec0228505123e 0x5a40c6816309de) (w 0xde061808f1276 0x58c095803b017d 0x5d405f4037806e 0x18d40ea8d51008a)) (q (w 0x1702047c3410076 0x14140bc80bf949a 0x18d429f8565168e 0x96c38b80450076) (w 0x110c5f1872a8187 0x1e84176829b0e6e 0x144c18183310056 0x30c27780f310ce))))))) (q (q (q (q (q (q (w 0x23e277808f0f4e 0x34e14a88f50be9 0x30e3248c7b0185 0x30c72b85070be9) (w 0x1ea4047829511ea 0x2872047c64918f6 0x180429f87af196a 0xe4c0bd86310c6a)) (q (w 0x192463d808f067a 0x2bc208408f923e 0xf541dc8021049e 0x18d418181cd03ae) (w 0x1fbc2828b470aca 0x247c022803b0c92 0x13bc01b808f00a2 0x1c5c29f80be8187))) (q (q (w 0xc0c39a40e584b6 0x5e43f780e50c6a 0x11401d86490186 0x1a443ae4037806e) (w 0xa6443087ab0f5e 0x1e7c70780c3977a 0xcf414387a71a02 0xec0478051006e)) (q (w 0x301a01bc4ef0c92 0x59c2b4408f89da 0x20c040865881cb 0xefc62485d88103) (w 0x372080c64904e6 0x189c2118095012e 0x1b1c14c886107ba 0x1adc46a40978506)))) (q (q (q (w 0x105c25584b10082 0x112c24d849707b2 0x222c363863c8083 0x466324854c8227) (w 0x5ac1ce81690181 0x244588a63037a 0xf9425d81b30362 0x314c03982730232)) (q (w 0x16740c588570e92 0x74406840738c92 0x141208cc3311322 0x7f428b411f82ea) (w 0x53627686468257 0x25640cc81c51609 0x153a0aac6c70cde 0x158c42041578e1e))) (q (q (w 0x2820afc79f0ffa 0x6743a04035806a 0x59e31f84fe8143 0x2b4a0d3c5cb0c95) (w 0x140c4978d2702d2 0x6a60c0833f1bc2 0x140a0d7c6590435 0x36c10b416782ce)) (q (w 0x13bc24940db8502 0x6e627784bc836b 0x296a070c0e11801 0x16d461c41c5831a) (w 0x27e2d9809e8397 0x11a2095c18f0255 0x1abc28941cd89de 0x7562d7854c83a3))))) (q (q (q (q (w 0x130a106c1b706cd 0x83e3ae87a304ba 0x1bbc3c4421b8f3e 0x28ec40042218f4a) (w 0x8f63e087db0f9a 0xce2121c65511c5 0xf8c454424d8bfe 0x9b635c8c9a84c7)) (q (w 0x5841ef828b05f9 0x35c2f1876084ff 0xc4c07585fb042e 0x57e0af87ce8517) (w 0x1ccc1b5883b0fa5 0xa4612d80df0e2e 0x21c129815f0f4a 0x21e03c830302e2))) (q (q (w 0x36dc3b186770ee1 0x237c3d7825b0e2e 0x14141dd84cd010e 0x14ec29f803b0ada) (w 0xd1c0ba80210c92 0x32b40c5830105b2 0x7400f8367008a 0xd5a043c00d000a)) (q (w 0x21c142808b04e6 0x5401d834702ea 0x114656830105b2 0x1400e801f06ce) (w 0x163200ac18b001a 0x2f9c517408787ba 0x21c0ef824b04a6 0x1eb446f87af0f52)))) (q (q (q (w 0x14140b181790116 0x542aa855b168e 0x141c289853b0a7e 0x84276803b0c92) (w 0xd9c0228cad0606 0x34002801d003e 0x21e0628734802b 0x1b40afc1791d45)) (q (w 0x94c1ab8086850b 0x22c06287a50a56 0x12ca043c03b050a 0x218c0ae847d109a) (w 0x87c19542bd80da 0xaf40458c5716f2 0x14f404381750666 0x390c2778649002a))) (q (q (w 0xc0c010807909da 0x114656830105b2 0x1400e801f06ce 0xdec1914015801a) (w 0x35c36e87a7043e 0x5744b68de8810f 0x1924001806d02e2 0x5760ba803b09da)) (q (w 0x1ce0458073010d 0x390c277834702ba 0x32b418082d900f2 0x13b4028818b008a) (w 0x7400f8367002a 0x1ca045c00d000a 0x1440458333050a 0x13b472184ef002a)))))) (q (q (q (q (q (w 0x32b418082d900f2 0x7400f8367008a 0xa4200ac00d000a 0x97c3d987ab0a82) (w 0x35ec1f785890526 0x1e7c1048ea300de 0x1ebc0438a5302f2 0x25e401b853b0bb6)) (q (w 0x540c881d303b2 0xd9c18182d9008a 0x8400e8cad0602 0xc0068079003e) (w 0x390c01d8649000a 0x194a00ac4ef09da 0x1ecc3d580218e3a 0x2a2037c7af0f4e))) (q (q (w 0x159a01ac179006a 0x5fc057819104e2 0x340168979064a 0x36b43cf402d8076) (w 0x34462825304be 0x1dec13a87e080e7 0x343d780730fb2 0x21e526888c80e7)) (q (w 0x341818073005a 0x5427787a70c92 0xbfa016c25b0d82 0x1ce27780f5068a) (w 0x13bc039838700dd 0x1e940168299103a 0x12c028402d801a 0x192445f88e10a0e)))) (q (q (q (w 0x1be27787a709da 0x2ec18189fb070d 0x96c03786c10f3e 0x1ecc3d487af06d6) (w 0xb40db88df0f46 0xb600a84ed0006 0xa6c0808deb0f3d 0x83418081911a96)) (q (w 0x25e44fd80f5064a 0x6dc00a803b000a 0x11fc4aa86be80df 0x1bc039c71d070e) (w 0x96c14a86c110e2 0x1e9c01d86490f66 0x237c1b5802d09de 0x1cc3d9406f8f46))) (q (q (w 0xb1a039c25b0d82 0xe6430086030a0e 0x14fc2b581590a42 0x1cfc45885db0b1e) (w 0x22e14c881d04b6 0x2a1411c80351779 0xa6c0c981cf0f3e 0xc0c4e882ff1062)) (q (w 0x3d40458253111a 0x21fc438807312f2 0x96c14c82950d82 0x1ecc3d487ab06d6) (w 0x192400687a517c6 0x13bc3d384ed0076 0xb6037802d002a 0x14ac1ba831d0cb9))))) (q (q (q (q (w 0x96c3608b41086a 0xb601687a2806b 0x73c02281750239 0x274417f88310592) (w 0xccc2d2898b01ea 0x1be0168005001a 0x64414280c5029d 0x1eac292853f1982)) (q (w 0x1e9c721800517c6 0x96c360802d09de 0x64c0d58299103a 0x40603784ed001a) (w 0x6f42d088c108c1 0xc02287050ef2 0x3448487a30d1e 0x47627787a709da))) (q (q (w 0x1e7c08e81010f45 0x58c6f680c48203 0xdac05d88c70f5e 0xcc419381910177) (w 0x47408082ff0606 0x1e7c12d86c10f46 0xb400a803b001a 0x24c0c8410180de)) (q (w 0x301470f86130602 0x53e32480030362 0x96c36080bb0f45 0xbfc02283031ab2) (w 0x1e7c08081b7041a 0xec002800d029e 0x2ee037802d002a 0x223426181110789)))) (q (q (q (w 0x1ebc12f87750be2 0xa6436087150f46 0x343cf8d3904b6 0x1bc27787a709da) (w 0x155429e850701c6 0x8c01286490a76 0x1b7a080c02d0176 0x14ec0808c0502a2)) (q (w 0xb400a86490006 0x40605d8023004a 0xda0a7c1510059 0x311c0a7819108e2) (w 0x13b43248003180a 0x56011802d002a 0x64401b83311b21 0x86a016c02d09da))) (q (q (w 0x53c0168285018a 0x8c0808015023a 0x390c002800d0176 0xa1200ac06f09da) (w 0x1e92016c18f000a 0x1b0a00ac00d002a 0xc0414d806f91b2 0x2ee0db85a501ea)) (q (w 0x1d7420981791c6d 0x1c242b0827b0f66 0xc041818017003a 0x5401d800d05f6) (w 0x1ccc36088df036e 0x1d72080c77504b6 0x158413d8b4713f2 0x344283830314fe)))))))) (q (q (q (q (q (q (w 0x40414d806f0bda 0x3cc36087270eea 0xec324800d04b6 0x2ec22581b7002a) (w 0x1ea427787a711be 0x35429e406f89da 0x2e344c780bb90be 0x9405d4101836e)) (q (w 0x210c3d44025836e 0x35c6f4868f0f4e 0x4bc1b080d50242 0xac467884fd11a6) (w 0x40437480250602 0x1924037879f0de2 0x6dc00a84ef09da 0x1eb41b2857a804b))) (q (q (w 0x58c06e86c10e22 0x94c42785970a0a 0xec3248c4709fa 0x86402885d311be) (w 0x141c0db83ed0606 0x77c27784ed0c42 0x1be012801507d6 0x13143db80c50a55)) (q (w 0x82c692869b1216 0x5c07a830300de 0xfb42e9805107d6 0x6dc46f80250432) (w 0xec2768003001a 0xfc43d34025802a 0x2ee06b86e700df 0x2ea080c5130c42)))) (q (q (q (w 0x30d406040bb81c6 0x234c37c884f0732 0xec0068d8103a6 0x2ef44e28282823b) (w 0x104c08e85d90aa2 0xfac0ef81fd0afe 0xfb40b08621008a 0x8c00e81010176)) (q (w 0x1400680e3002e 0x13bc01d84ed0c92 0x5e012822d002a 0x94c3dc85d90f5d) (w 0x15fc141845b110a 0xfac0c9851303be 0x192400682190c42 0x54277803b09da))) (q (q (w 0x61a011c017004a 0x340e781ab003e 0x2c40bc87948177 0x360467881d712f2) (w 0x2ec17f83010606 0xe5c203890713d6 0xec324800d1392 0x221400b822d002a)) (q (w 0x6f433a81df0506 0xc27680250046 0x27ac6bd815e8163 0x20444bc85db0f2a) (w 0xc0c1588cf106b2 0x3417f83010eb6 0x5401d8649000a 0xa0c4428017045a))))) (q (q (q (q (w 0x15445de40bb83be 0x8d411d814104a6 0x73c68c801f11ee 0x77c05880bb0326) (w 0xec00280030cea 0x22140de822d002a 0x9427680230506 0x1d1c30b846c8163)) (q (w 0x208417f829b0606 0x82c3cc88110356 0x5432480030162 0x96c3998017045a) (w 0x8c01280f30e4e 0xa6c3a587a68163 0x3cc39380170602 0x13b401180bb89de))) (q (q (w 0x5e40544101804a 0x8e41b08bbd0282 0xc1298d25044a 0x8b400a803b000a) (w 0x2a62768283110a 0x2ef408ec55113b5 0xc11a823903be 0x221400a803b000a)) (q (w 0x902097c4ed0506 0x2ac0578e690452 0x2be01d8bbd0f4a 0x13b400280030239) (w 0x1eb208ec0150076 0x23f42ed853f04da 0x2bc11d81df023a 0x73c00f80a9025e)))) (q (q (q (w 0x343d581010326 0x2214116803b0c92 0x2c401280230506 0x13b400180b107ea) (w 0x9401181bd002a 0x73c00f869a815f 0xb43ca40b18006 0xc04181833306b2)) (q (w 0x17644f580b105fe 0x340ef8d250446 0x5c116803b0c92 0x104c1fa8283110a) (w 0x9401181bd015e 0x5e00184ed002a 0x2bc20983f50175 0x540128023037a))) (q (q (w 0x1492016c00309da 0x23f42ed853f17ae 0x7c054812f023a 0x5c0168193039e) (w 0x2bc20983f50f56 0x8c0de8299103a 0x1924001800d045a 0x54277803b09da)) (q (w 0x1c6c3d34017804a 0xc8c007829b085a 0x1f1402980790602 0x1db40fa87af04a2) (w 0x5c3cf81b10c92 0x3cc39380d70dba 0x13bc00a85130c42 0x1c82007c4ed004a)))))) (q (q (q (w 0x288407183010536 0x255c3f3401f8362 0x1e7c3d78501003e 0x35c37387ab002e) (w 0x1c9c14c8715103a 0x13bc289862101e6 0x3c20984ed004a 0x38c037401f802a)) (q (w 0x93c13c8cf10602 0x6c406b86e70c92 0x1d1c1588c4e8047 0x8c00e8cad0602) (w 0x18840078413003e 0x13bc27686490a26 0x1e7c0d88025002a 0x6f42e9400f802e))) (q (q (w 0x6c40078c151056 0x5401280170f3e 0x192c007c00309da 0x34cc12540158b66) (w 0x180408b40178b66 0xd4a00ec81714c2 0x1cda00fc351008e 0x161c06b40238136)) (q (w 0x13c460340258746 0x11e28e85e8805b 0xbaa054c8a11719 0x1f92057c3030326) (w 0x145a058c2531692 0xb6406040bb92fa 0xb0c5a3410185c2 0x45e28186a509ba)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040455773703610482),(3,9186996507748172447766),(5,544997684231667760),(6,1581239),(7,14966775943),(10,129204898619527),(11,8855495625549576224934),(12,102816082436129),(13,121510666362994),(14,7627032830268672713277070407041111),(15,1414163272303001611),(16,74959009171303100767199288),(17,1017928977057489010),(18,56630687907854),(19,14429692049),(21,117659959230487),(22,129207314866351),(23,62870636635062723996123271),(25,62870378340119893224071310),(26,1747463180235702304),(27,1121518917392867442),(28,71939609680748272357286003),(29,1827025),(30,9150666053128802877545),(31,9187559539076595515507),(32,57495885442121480643095490468843241478),(34,122608432676978),(35,111829918476949987696984103),(37,544998783407841367),(38,63779258458189),(39,75264155572101810371231896),(40,129208120197234),(41,6457139642003507781767),(42,9187482954240879911051),(43,134697758580828),(45,6491148534273734070906387322748960),(47,9187559534127987425395),(48,4464630029826665177143),(49,508965585724760081),(50,891425033308082321392344514600),(52,105563586183201),(53,9039963064638209630322),(55,12618608894192758186006),(56,963870386016952423),(57,614091106047767409134704009275),(58,120410483196061),(61,8191322748210242920481),(62,1121502422234423311),(64,213858165866511),(66,79724190720046),(67,11806997176650281648184),(68,120410953375858),(69,22655962942412451207953098313147777384340039188540),(70,117659959230615),(71,15772377263),(73,100617462112370),(75,3948013097827204268049),(76,1657386792527601681),(77,102816485367922),(78,83572547919905),(79,8671005642625155195053),(80,93696215596118192817561625),(81,136905640812658),(82,8523400165387843002538),(83,134155586912370),(84,1040432131384664214),(86,1053964921237373042),(87,1396217600518053938),(88,122110031005602541570785329),(89,1810632),(90,34456525915544702910005271),(91,8620618364710574144847311926853702),(93,7121285485649844240499),(94,136905372721321),(95,1657456617153757288),(96,134154512908402),(97,1080990364070502447),(98,105563317993505),(99,124255217016946),(100,842271545871089778),(102,1099002568590942322),(103,120410952753266),(104,1121499123901980838),(105,131957099610203),(106,15705333875),(107,428),(108,6678442016945235763340),(109,63473070155292609173970966),(110,1441187618644951072),(111,35738154893360),(112,995415378645115026),(114,11806208973589243469849),(120,1693419988130136120),(121,420),(123,106113676992527),(126,1693419988130267192),(127,544971292731113504),(128,115461137539186),(129,129207314825421),(130,202317723664461),(131,120410819158130),(137,130881605679287971040682016),(138,120410684416114),(139,999920627740835997),(140,136901748514985),(141,517972787932479526),(143,120960238985369),(145,8634076146574324023435),(146,9187523489386238115992),(148,114860719424477891580616733),(149,1058448728984494195),(152,134704335839346),(153,8191345281052122964082),(154,1657386792527724592),(155,75264524655623515695136942),(157,1053964373293752467),(159,96722588789153246367678496),(161,12766200844135560872027),(162,208914994790492),(163,208914457788476),(165,14020070494798304485403),(166,14698094737),(168,136901480063142),(169,7464223873909382567510261274902572),(170,8782565628357388804040473824280608),(171,15053047625036465766440),(173,208914994659388),(176,102816619585650),(178,85772108693537),(179,122060220399730),(180,136905641074802),(181,100617327632498),(185,106114617417881),(187,1121502420826038417),(190,1121502421899747473),(196,222104838832168),(203,8338923734494661197938),(204,1441187618913452064),(207,1035949974516023505),(209,1058448727306551430),(211,999901933895573618),(212,9187559534676669571186),(214,8892371075658583056529),(215,7708107958820469602575515224457222),(218,14430126230),(220,1017936123883069554),(221,1062978719843835950),(222,15436898419),(224,1612345298024603689),(226,70730536273670254154342569),(228,1085496717980836020),(229,1040455770549117063),(230,559616303415044578916955267186),(232,596756620546007360221388079279),(234,1085496717443719341),(237,136904768651379),(238,1121528813870252205),(240,960732746783178471124440047654),(243,463903200903553035),(245,32340684347767820887670790),(246,1630361895557357579),(247,17531343052985563827470346),(248,1017928977057505394),(249,58829979230234),(251,1117016966630621298),(253,1121527714358427815),(255,596759036515835473191528243345),(263,837748699890573344),(267,30790016974870),(268,842273746773524594),(269,837765197866737696),(270,1116998272919207993),(272,11806780984072058822688),(277,544983387359035417),(281,130845172359183),(283,13208985781440458965030),(286,792356587177400502835592642592),(289,8892402628895131959465),(292,4169428079252425007121),(294,8338914727844826472562),(299,136902151078048),(301,413),(304,8191336271657536372851),(305,886432171444096446914219532326),(307,1080969473349353504),(309,792353563128780953336347557920),(310,517972787999858726),(319,102816686727282),(320,66528238829624),(321,432),(323,106115221495953),(324,132504104542361),(325,4464630028179209642009),(326,14832697459),(330,416),(331,8634112159971199967296),(332,424),(334,58830046847058),(336,124259646742642),(342,34456378341592113233592338),(343,96722736381154319414001696),(345,824258249356419210),(346,114860719424482289627127837),(347,1657386792460812368),(348,486438792501616669),(349,1121528813870358643),(351,940870701837821535947617566792),(352,136903225057395),(353,8191336271657335070835),(355,9003029041347177382002),(358,1378133375638200343),(359,100616656707630),(361,36271980955053267146473504),(362,136901480063090),(363,1072091135083769661873400815641),(365,4464621020979015458849),(367,69520134538887693346340978),(369,1058466323318284403),(372,132506856513737),(378,517970588104065111),(379,842269348861263986),(400,13651707627107141738546),(404,824258247879999602),(406,8356949515742184425547256006180889),(410,284757040001714394091854381062),(411,11806208973589042167833),(412,8338914727845095194738),(413,869290946692645017),(417,1017933926738862194),(423,508965587939713083),(426,208923651702844),(429,4464630029826598035485),(434,15705260107),(435,6863013045421294633075),(438,1116998272918454304),(448,63145794518835847095676069033602940976),(451,136349642924089),(452,1121520564580032626),(453,136904768725107),(458,1085493968463601778),(470,16644489273),(475,120410953146515),(478,4243233078744349106190),(481,7708226808319567020413126003294265),(482,517963990832963606),(488,63779392733266),(492,3357685765020355543046),(496,1117016964482875506),(499,1099002566443196530),(500,8670987650769452753071),(501,102816619511922),(504,12618608894186114179094),(507,1121511768487010418),(508,128657490935890),(510,9187577551273732784242),(511,198465338834984),(518,120410952876146),(521,1121499123834781831),(524,102816619257970),(526,183623811153990),(527,183623811153934),(528,183623811121166),(531,224307956056145),(532,1058456974515921005),(533,517290348698303259407778375541522428297268),(535,16040910894),(536,517973337956999210),(537,481918149437308975),(538,35738154827808),(539,931005870987166365753912754266),(540,1121520564311597170),(542,9187564045973415370897),(546,58829979705429),(548,7018308006022092203937797904228434),(550,13208904651218371756119),(553,16040943662),(554,75264487744095128089059443),(558,842269348122902642),(559,463901001410535438),(561,69521425964111185747443827),(563,579423041849184339849221587059),(565,517946946456313882),(569,1071974369259888695),(570,13208985781440458014807),(575,66527433523256),(576,1711427238203187229),(577,6863017558368448749683),(578,1540279456911474758),(579,1540279456911474710),(580,1540279456911376406),(581,1540278906820018198),(582,1121502421832769696),(583,7785363769252576936051),(584,120410953367750),(586,117657945956491),(592,71939572589096243238879400),(593,9150602976892342558834),(594,75264266189509808718831703),(596,8523364138790316728434),(597,1558296054712647754),(598,12765664862997775097882),(599,1558296054712582170),(600,1558295504352788506),(601,1099002568859426930),(607,1085489566725644433),(609,35738087718944),(610,1121528813870252208),(611,9187564043225106022514),(612,990912328102002771),(619,13355951674953587712047),(626,7121231436955415453849),(627,463901001343385614),(628,13577672920946826895440),(629,108203325485551235583762519),(633,842273746169413746),(635,62678270173213),(648,1044962120431878259),(650,842274847359058035),(651,842273197957398643),(657,8634112156672665083962),(660,1058448727306453106),(661,35737886392352),(662,72544220164528519935025325),(666,74962256325246109491863718),(667,72846304031963837982122099),(675,136353804386393),(676,122059281146001),(677,1004408832326492333),(683,1072111387911702669827462397966),(684,544998783004925981),(686,136902151151730),(688,292764765258981393),(692,11806208973589243494429),(697,1121523863517569138),(700,1085489569477435545),(702,72544220164528519935025322),(705,35737349390365),(709,66528171720760),(713,106115221585966),(716,102816619380850),(717,8892371076209278574706),(719,59380809293866),(720,12766200861174300074010),(721,481941791085092944),(723,614091106047884545611942690984),(731,70730646814484620961644594),(735,1121528813869965426),(736,1657456613932204080),(737,1657456619972001840),(738,8523224525002308198514),(739,8634112159971267207218),(740,7342531893376476957884493351698472),(742,63779392602162),(747,1121520566325100658),(750,136905372541043),(751,128107937456242),(752,11437373171306787553299),(754,97863179329587),(759,16174997679),(762,1630435022207729755),(763,35738154893344),(764,13873068562588793446456),(766,1085498366912733360),(767,1017931725836279922),(772,702611573675876394),(774,1058470171944280203),(776,102816485163122),(779,13873068562588726337592),(780,940931148202611768844542771256),(783,71031291772857637833588850),(784,8338910223695779127410),(785,614088990132340620360750055538),(786,1085493968799195250),(788,842273747645841542),(791,75264192582680799255847027),(793,940945655496914586780666634288),(795,136904768422005),(796,517972787597107282),(798,114859759901043834822811680),(799,121510464987250),(800,136901345615986),(801,91280983714334314741415950),(802,56630755123222),(806,66528171884636),(808,72543740513147204565860467),(809,544997684231733304),(811,842269347921576050),(812,213856219643910),(813,11806997176647462387744),(815,224853617901608),(816,222652312666118),(818,32038784983802034270830602),(819,1040428282691068039),(820,1693419988063158328),(821,292766964819165209),(822,2810167),(823,3547451),(824,102816283861126),(825,5050909321800512058659149337550963),(827,4464621023177971605563),(830,3318049),(831,3350817),(832,216057524879400),(833,108203325485551235583762470),(834,3187043),(835,579425458704555253046377447483),(836,164380478373928),(837,136905372393641),(838,14765203601),(839,3514715),(840,12322934004626560786446),(841,218258695880776),(842,136902150979737),(843,842272097640358027),(844,3449191),(846,14899454097),(847,35738087784480),(848,176479401771068),(849,3186995),(850,121510464561266),(851,222656742391880),(853,1080922740615766075),(856,3449175),(857,3547447),(858,136343804387383),(861,16108044397),(862,13208332681419566800943),(863,1441187618846343216),(865,522480784801194034),(866,35738087735338),(867,3547457),(868,463901001410535466),(869,195168951697480),(870,1824024375511933004),(871,72846266976328511858794669),(872,224306009833544),(874,15772475607),(875,12766200861177051578427),(877,13208990287238907355206),(878,3514703),(880,74961444114485487694438425),(881,131955691233424),(882,122059280818321),(883,3514711),(885,1630365194696540234),(886,3416411),(889,8670969634171383144587),(890,11806461178467179749408),(891,1085496168560468137),(893,75264524673637914204881011),(896,62129588469840),(897,136904701452403),(899,299616854535348407794569404456),(900,13872496542212252172313),(905,14832853192),(906,3481963),(908,1666398390298755122),(910,136349643120727),(911,517976086736068650),(913,72542633564303475236790304),(914,3416435),(915,3449203),(916,1121502421430042769),(917,47834259308566),(918,9150666030035836985376),(919,747805852612901954708832616486),(920,62129588011025),(922,1080969473349320736),(923,124258908258418),(924,105563586494497),(925,3473521),(926,126449743486998),(929,62129588273200),(930,508942495980576800),(934,1085493968664977522),(935,63779258589244),(936,4464621008333423632416),(937,508942496047685664),(939,124259109585010),(940,74962256293718160435437736),(955,9187577553475172229330),(956,119857236893723),(958,13208765039629923311714),(959,1098978924660957299),(961,1058442681200550027),(962,59379802447931),(963,63779258589276),(965,79724190687278),(968,132504104468526),(986,132504104575136),(990,846816880043501910492797386774),(993,9187564037728017981640),(996,1117016964818419826),(1002,1504264402646474766),(1009,1837519781365448776),(1014,131948576833616),(1020,106114953125934),(1023,1071953479747092526),(1025,824258249557745814),(1027,544998782736539673),(1030,9150666030035837780000),(1031,12550815771),(1035,13872496542763753201752),(1037,12765664862997775466522),(1038,3481959),(1040,100617260703894),(1043,105565331071033),(1044,1080993118353318063),(1046,11142297321521979711530),(1047,12550619179),(1048,828762948495417479),(1049,132504104607790),(1051,11806425149669892284448),(1052,136902151069856),(1054,16175030432),(1060,11437787536558037327910),(1072,3481935),(1075,3449143),(1077,12618117929805699014681),(1080,3416379),(1087,3481903),(1088,132503701938349),(1089,1121496924475826326),(1090,3547439),(1091,106114617548960),(1092,1040432131183337622),(1093,3416445),(1094,1441257446357532720),(1096,842269349062525062),(1099,132504104665263),(1101,986391134678147211),(1103,119854485659731),(1106,1044962120432017583),(1107,1040432130981970062),(1109,128650578813027),(1111,122059750908057),(1112,74962293218737005958398120),(1114,842274297670213779),(1115,3481969),(1123,1441187618846343200),(1127,508942495779250208),(1131,1918659564040838266886),(1132,16643956851),(1133,11142315338119445266446),(1134,9150639008432972570679),(1135,1499200),(1136,71939720181062681064751242),(1139,83571004350519),(1141,1071985919098314891),(1142,5030616993865876554747850454548614),(1146,3416427),(1149,1612416766616289350),(1151,1711429987989159996),(1152,132506050625693),(1158,8892384613396708196527),(1161,1071962826737049773),(1162,16712007797),(1164,132506050601113),(1165,1121530463741853896),(1166,1121528813870399654),(1168,136902151151792),(1169,1914056233065988110),(1170,8486326530506415587462),(1172,16040878255),(1175,14899847328),(1184,1121502422168338478),(1190,1441187618644819997),(1191,131956295245981),(1198,1017933926738837618),(1199,70427603630808318149271692),(1200,1035952721415782575),(1204,136902151184556),(1206,121510666264714),(1208,1932160244524965910),(1210,101716906614955),(1215,132505916891348),(1218,1035949974516023496),(1219,122060556214429),(1220,122060220809351),(1221,136905573720217),(1224,136904768413865),(1225,122060556214425),(1227,8486331036855090659496),(1229,126458267304136),(1230,16175161566),(1231,767594763966616525298293162006),(1232,136352328237113),(1233,136904768413849),(1236,3408064),(1237,1049465171914449106),(1239,15772475614),(1242,8781695141208057888968),(1245,106114416181401),(1246,12618090910408166268998),(1247,1080992019110232231),(1249,11142342363015744405542),(1252,8781713157805590659276),(1253,3506289),(1258,14765711568),(1265,132504104632497),(1268,16175128798),(1271,224854490456104),(1274,3210111812980367835146),(1278,195164521971718),(1279,1085489570752209041),(1280,1121499123834757255),(1282,16174817433),(1283,105563586428961),(1286,75264635322574957228515506),(1287,9187564044875917402320),(1288,869297544500756640),(1292,62129386676241),(1297,9187559539076595622088),(1304,71939166783244619765596315),(1305,27506272508045244336586758),(1306,1666466560019808338),(1312,4169455099202062680104),(1313,1058442131310518411),(1315,16711614581),(1318,131954281414705),(1319,12550619187),(1322,8707921672962785804448),(1334,1612416770911297606),(1335,1558374120105402394),(1338,15973703895),(1339,13355960682153648021546),(1341,8486367013419199496214),(1349,129205166907531),(1353,11806461204855794393129),(1356,1071953480082833547),(1358,72544330885527007166808251),(1361,1085496168560591049),(1367,75264524673627467636146349),(1375,136901614207129),(1376,136904768495769),(1378,1441187618846277664),(1384,129205167079597),(1397,1396214294534086694),(1400,4206335084795594637352),(1402,9187564044322335940742),(1403,8892389112049942503569),(1404,136905573933257),(1405,136905574121529),(1406,1666395090622799925),(1409,13208413748962376736809),(1412,132505177284623),(1417,136904701190297),(1419,11806208973588639514641),(1427,4464639049123836264488),(1433,102816082509963),(1439,1657386790648651824),(1440,1441218405574549536),(1442,1747432393037717551),(1443,14832697501),(1452,1630361895557619754),(1454,106114214731921),(1455,106115020095641),(1461,8486470643495065673878),(1474,6125438744705404038538038238920710),(1476,15772475506),(1478,1040432681274695830),(1482,31131758528153741401669642),(1484,111829918476942290041921591),(1488,11437499272096421175334),(1491,6369444173129812637842476311650351),(1500,1080995317913796655),(1501,9187564047075276095689),(1502,9664061455),(1510,1657386792527921232),(1514,1441257444344266784),(1520,8781492451183923945640),(1521,15435751495),(1529,109420848037343917704527946),(1531,8781690634858845749382),(1533,1035945574924869696),(1537,8634076146023963771018),(1539,15772401839),(1540,102816753819818),(1545,1504261105521393734),(1546,8670987648018593210506),(1550,16175194339),(1555,999918977533870236),(1563,8191322758107861549202),(1565,8781442908838773792903),(1567,96217066512527),(1569,14228791441),(1573,8228076619823022727334),(1578,134702725259445),(1582,111225640025577860217970735),(1585,14430027926),(1588,132506051117268),(1592,9187564047073665196177),(1594,13355929156955920621615),(1597,9187564047075141615785),(1598,16711688345),(1601,15503966383),(1603,14698152093),(1606,120960977617050),(1609,106115020071065),(1612,136902151151776),(1625,12953329680),(1626,106113677533265),(1640,15503941807),(1643,120960977551514),(1656,842273747646120104),(1661,128656887865482),(1683,136903225057464),(1687,1058470170803429546),(1688,118209782145048),(1690,131951059410991),(1692,1826906),(1701,15503081578),(1705,106114684625049),(1706,71939609680763665520124038),(1707,11437499272096421175318),(1708,136901614297260),(1711,101716906573991),(1714,16175194158),(1715,122060220809239),(1738,98967926202513),(1741,1842038771873669164),(1742,824257699600760999),(1748,100615582834826),(1754,122056529387665),(1755,1657386792259166225),(1760,16175055023),(1762,122060019073169),(1766,1121528814339956912),(1769,12953493657),(1771,891425031574052344718489354278),(1773,1121502421631434912),(1776,136905573802137),(1780,1071985917487882413),(1782,72845455256526777952116878),(1785,828762948696744074),(1793,869293695404605585),(1794,1360122824748253201),(1802,136902688047273),(1813,136905372786872),(1823,134702188298408),(1826,1121528812595151032),(1827,136905372401833),(1840,13208337187767973240879),(1843,1098993770350174322),(1845,1035930174715650106),(1847,13355924648408021164079),(1849,1824007880823758854),(1854,108203104088588605979025455),(1855,13651707570481151828023),(1858,15975961310911032246286),(1859,11142887365099632590862),(1861,1085473625149341856),(1892,122056328028305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e16087c300bd 0x2ca08ec35b0f11 0x4be27784ff0a92 0x13bc08b414182c6) (w 0x13fc0a0816502c6 0x1a920a0c16309de 0x13fa0a7cb470586 0x2ea08bc4ef022e)) (q (w 0x1ecc2ac87a31ba6 0x1334281805f0f12 0x50408b84ef09fe 0x59a02fc163001a) (w 0x4bc0b1805f09de 0x359c6ab405f82c6 0x185c3d740bb89de 0x93c4ba82508283))) (q (q (w 0x13bc0a784fe82b3 0x5763bc846a829f 0x8720afc05f0f49 0x3f20b3c31f11be) (w 0x321c0a741718c32 0x281c372828c829f 0x1ec28184ff0c7e 0x58c277805f02be)) (q (w 0x58c2778503029e 0x18b430a81da80bf 0x53e15286c280f7 0x18c202ac0550c51) (w 0x1e7a0afc32718aa 0x13bc3d3417983ea 0x18f432f87e2830f 0x1b0439f831b062a)))) (q (q (q (w 0x23ea0c5c25b0bee 0x13bc2a341ab8a0e 0xdac09f87ae8363 0x1e941f887a30aaa) (w 0x38fc17e80e302be 0x63c03d83270c62 0x1b9c00681b1031a 0x13b412d86c101ae)) (q (w 0x1a9c058407b830e 0xc0c08784d107e2 0x130c46383370c7a 0x6c43d487a50f46) (w 0x1b0406b86e7001a 0x1274276825b0e7e 0x1682087c1870932 0x1541af812115a2))) (q (q (w 0x1ec08781190322 0x35c347800f0362 0x1ee3ba84ed030e 0x1e8422582a5000d) (w 0xac0d887a90f46 0x13bc03d87a709da 0xe941538a32821f 0x112c40d872b000e)) (q (w 0x35c34787a90f42 0x46627787a709da 0x1e842258a4f000d 0x43c08c81210f52) (w 0x1e9c01581b10932 0x1dd427684ef00f6 0xfc438180b2800f 0xec0b18505021a))))) (q (q (q (q (w 0x1c3d380d70dce 0x1dd40d884ed09de 0x1ee04c875c800f 0x6441b582110315) (w 0xdc00682d50f4a 0x43e3d184ed0f52 0xd3c28684d10d95 0x1446a587af0bea)) (q (w 0x4663d48519098e 0x1e7a09fc36b0cd5 0x5dc3da88870186 0x1e942ae817b0322) (w 0x23d43c48119027e 0x43c3d0829509ee 0x127401d87a90f46 0x6c401b81870932))) (q (q (w 0x112061c00709da 0x3400781610ce2 0x1a9c2688142821f 0x167c28681df0dfa) (w 0x1446a586bb0bea 0xdc01d8519098e 0x17920a1c4ed0f52 0x1af4178815f8536)) (q (w 0x14fc2e04177833a 0x22041298271024a 0x5dc3cf8be11226 0x1cac22183f70322) (w 0x1a640a187ab17c6 0x1a3c38b88f50d66 0x96c14a828301e6 0x43c01587a101ae)))) (q (q (q (w 0x61c24e84990186 0x13bc32481b1006e 0x30e3ba800709da 0x16ec3d58be3016d) (w 0x37c3d68d4b0b7a 0x1ebc1a782990f0a 0x3140c8836b18e2 0x192400682d50f4a)) (q (w 0x44426684ef0f4e 0x1ea40d88007006e 0x2cc1cc87a309da 0xec06181630a0a) (w 0x3041a68354816f 0x1cac1ec8443095e 0xbbc3d58be30342 0x1cfc47a86b30232))) (q (q (w 0xa0c14d82a30d1e 0x85c06b825b052a 0x1ea43d180b70f42 0xec0b18505099a) (w 0x126424e8111021a 0xdc27780c30f4e 0x2de00384ed0362 0x6aa08cc55d1421)) (q (w 0x65c09287ab17c6 0x23d434c81190286 0xa54079829b0d1e 0x43c3d0821701ae) (w 0x12640d88037016e 0x13b40868111093a 0x141427787a7000e 0x1dd401d80c302c6)))))) (q (q (q (q (q (w 0xac14587bc800f 0x2de06b86e70f66 0x14cc3cf85071cdd 0x36a061c649114a) (w 0xc4c06dc0d712e2 0x10da087c7b3021b 0x96c00687330c06 0x162a088c0b7078a)) (q (w 0x1e8400687a5070e 0x1efa08cc0070f66 0x231c73541258c8a 0x96c37386c10912) (w 0x14a418f800701ae 0x3453d8045001e 0x49400384ed00a2 0x4962768051000e))) (q (q (w 0xcb418f86530f5d 0x1eac006825b0f4a 0x1443d981250056 0x13b427786490232) (w 0x46600381870076 0x61c08c84ed0dc1 0x464075810f000e 0x2da087c007030e)) (q (w 0x42c2c540b7801a 0x13bc3d380070222 0x1e8a088c7b309da 0x1ebc039811989e6) (w 0x42c3d587a50ca6 0x3400780690e7a 0x1443d9803b0c92 0x13bc08787a70222)))) (q (q (q (w 0x1cf2092c00709da 0x13bc01587a7000e 0xac08687a08317 0x1e9c08887b3024a) (w 0x43600384ef021e 0x2dc3d988070f49 0x1c0c384ed09de 0x43e06d87a0816f)) (q (w 0x1e8a088c1670f65 0xe7c22180c31cce 0x14fc3008489090e 0x11fc14086e711ea) (w 0x61c3d680d7052a 0x1ea439e8111021e 0x61c3d980b709da 0x462061c007021a))) (q (q (w 0x96c360802b118e 0xb6c268842a821f 0x1cc35d87af0f0a 0x111401d864906d6) (w 0x1c5c36087a90f5a 0xa04305825b0e7e 0xac007831f021e 0x1ecc05680c30f4a)) (q (w 0x43405b8007030e 0x3c08c84ef09da 0x13bc05680c30056 0x1e82056c0b7021a) (w 0x34277864908e6 0x2b63ba87b3015a 0x28c21c80931419 0x175a05bcd590322))))) (q (q (q (q (w 0x18bc37d40c3820e 0x43627786490aaa 0x2c419a8e731035 0xac07483a10606) (w 0xcdc4638ac501ce 0x1b0422583c5137a 0x96c3d486e70d1e 0x1c3d184ed01ae)) (q (w 0x2c627787a70a32 0xcd402a880f1035 0xac07483a1001e 0x1b9c347848501ce) (w 0x1ea406b844b078a 0x1e9c28c80ad000e 0x2c4276805589de 0xbd43d440b18f4a))) (q (q (w 0x2c4088c7a70f56 0x2c627684ef000e 0x1e8c14d84a506bd 0xac186813f042e) (w 0x1e9c05682d50f42 0x85a08cc7a909de 0x1e84015829b061a 0x77c3d183eb06ba)) (q (w 0x1aec169859f06d6 0x4640c885bf0f5e 0x2e246a587a50f52 0x2c401b861d09de) (w 0x198208cc4ed015a 0xc6c0c482ad003e 0x1b04438836b066e 0x1e8c07380e9021e)))) (q (q (q (w 0x13cc322825b052a 0x1e943d58045001e 0xb9408c80070f4e 0x13bc16a81910422) (w 0x13b405880ad006e 0x2c408c818a8163 0x4b402a87a28163 0x12ac26884cf13ea)) (q (w 0x26f41d083351036 0x39c07486ed0d62 0x112c1e2829501e6 0x146427787a7000e) (w 0x40431840558f52 0x3cc35884870886 0x64405b80a30056 0xdc27787a7000e))) (q (q (w 0x1aac3d140a3815a 0x133400784f31a96 0x7742828b47009e 0x58c39c803b0146) (w 0x15401b80b10f52 0x56a027c4ed015a 0x94c266895f122a 0x2234036850506d6)) (q (w 0x222c36381910f46 0xa0c01b82d509e6 0x42c3d28111052a 0x1ce4062800f0e7a) (w 0x2b4003803b0316 0x13b427787a702c6 0x267a027c04f0162 0x156324850702be))))))) (q (q (q (q (q (q (w 0x1ea2036c41b0dd5 0x16fc3d0805501a6 0x121c1cf855d0322 0x3cc35986b10912) (w 0x1e9c00380510506 0x13c00684ef0056 0x9bc04f4055806e 0x1c1e28d38813f)) (q (w 0x343d387a101d6 0x27a003c4ef009e 0x1c02a409f801a 0x340c580ad09da) (w 0x1d62003c775009e 0xcbc24140398072 0x29b40a8404f800e 0x15600383330c6a))) (q (q (w 0x1dfa051c2730d9d 0x141c00383d10c02 0x3c32481b317ee 0x13b40c3889f09de) (w 0x1d7458b87a2815b 0x2a2c6d440b18f4a 0x9742c185570f12 0x1c05887a50eba)) (q (w 0x2ef412d86c10506 0xd2058c0ad0f3e 0x142c3428035968a 0x23643d9844b07a2) (w 0x38ac05bc7a50f52 0x6b40c882cb064a 0xec00380b115ee 0x2b43cf85190ade)))) (q (q (q (w 0x68a058c18709da 0x88418187a3116a 0x1e943d788cf0e8a 0x1e7c12d86c10162) (w 0x2b60078007015a 0x154058c29b0641 0xa5439280071006 0x1e9c27680f30d32)) (q (w 0x2c4410405589de 0x27242ce8191017a 0xfc407180550392 0x19243d587a717c6) (w 0x1c9406b86e7037a 0x13b427780ad052a 0x13c159819080ab 0x15f4414852d040a))) (q (q (w 0x18a2027c4ed000e 0x8843d189251516 0xfc43d7874501c6 0x13c3cf87a50f4e) (w 0x35c36086e700aa 0x13bc05681bd04b6 0x1e22027c00f09da 0x112c14e84d3023e)) (q (w 0x1e9c3d487ad0166 0xec00384ef05d2 0x18e202ac04f09da 0x22ac3d487ad0896) (w 0x154056c7ab0f4e 0x15602784ed09de 0x270c090882f0f45 0x1e9c2d087af0e8a))))) (q (q (q (q (w 0xa0c34788850f4a 0x64c0d9879f01ae 0x13b4277864917ee 0x15402780d5001e) (w 0x13b4277804f015a 0x96c360805a809f 0xaba02ac29510e2 0x1543d1810d075a)) (q (w 0x8b429b81d50322 0x13bc276825b0d82 0x268202dc7a10ade 0x2da058c3031c56) (w 0x3741b98253098a 0x16c3cf80b10332 0x1b0401d856f0f4a 0x13c3d384ed04b6))) (q (q (w 0x3f202dc51909de 0x1ecc29f80b111b2 0x35417486fb136a 0x96c399864900b6) (w 0x6ba02dc4ef009e 0x12b42698377024e 0x2cc28281750f12 0x3bc02087b30bba)) (q (w 0x1ea41f8811101da 0x16c3d287a117c6 0x1cfc360803b000e 0x1a3c37386dd04b6) (w 0x13c3d384ed01ae 0x1d1402a405b89de 0x268452385e68163 0x20a415785070606)))) (q (q (q (w 0x13b43d4844b0f4a 0x19ca05bc4ef0f4e 0x1414059896d09c2 0x1cb411081751516) (w 0x2c43d180b70f3e 0xec00386490ade 0xa54392825b0d82 0x13c3d087a509da)) (q (w 0x1d72027c05b0f5e 0x1aec26680990d1a 0x1ebc225804f07f2 0x1c5c02d87a50f52) (w 0x1c27787a704b6 0xaec282404f89da 0x2c60a584ac80b7 0x1e7c03f825d0471))) (q (q (w 0x3c5fb81930366 0xa3a05bc4ef0c92 0x4ac1f485db037e 0x1e8c24d853f0a9e) (w 0x26845cc858b01fa 0x5b404880b70f42 0x1a1433e870b0162 0x12c283850b0dfa)) (q (w 0x146402d87b311b2 0xec00381090c92 0x96c39f873302c6 0xa5439280d70d1e) (w 0x13c3d38283110a 0x13b43d487a509de 0x1eca02dc5b90ade 0x2cc2c785dd0c9a)))))) (q (q (q (q (q (w 0x6f42828a55099a 0x58c01d84ed00b6 0x19f40b6405b809e 0x141c28580b70dfa) (w 0x1c084804b0162 0x35c347825b0e7e 0x13bc3d38283110a 0x2c628c84ed0f52)) (q (w 0x1c0c05bc0b30a09 0x1b342c540bd8076 0x13428589a10dfa 0x1ecc46c804b0162) (w 0x1e9c0b18519017a 0x1ea43d284ef009e 0x16c3d7856f09da 0x141426684488097))) (q (q (w 0x192402d804b037a 0x35c34781630076 0x1e9c27687a90896 0x1412025c4ef009e) (w 0x112c02583f9099a 0x13c0b187a70f52 0x12e276803b09de 0x13bc324800f1aa9)) (q (w 0x13e1448e8a809b 0x604027405b800e 0x378446c404f800e 0x2c602580070c02) (w 0x1ea4277814f0f4d 0x12c00687a109da 0xa6c50840bd8162 0x2f43d18b5f0b9a)))) (q (q (q (w 0x6043d4844b0162 0x13bc02587a709da 0x24c17d404b800e 0x12c00381b3064a) (w 0x2f60ac8b8c8163 0x2582069c36b05a5 0x26e02581b90136 0x24476816b1111)) (q (w 0x2a6462580a50cce 0x19240d9819104e2 0x268446340a58096 0xa0c36387a30f4a) (w 0x240b58df281cf 0x1c418804b1486 0x99c181859a81d3 0x12c3d1836b0bee))) (q (q (w 0x9dc0e240eb91be 0x13405880eb014a 0x39c02584ed00a2 0x29612a8154809b) (w 0xdac26181e90506 0x1e9417287a31a96 0x39c025804d0f3e 0x222c35d8144809b)) (q (w 0x156c31686011352 0x133426f84e1073a 0x13401b8505098e 0x5d4276803b00a2) (w 0x136003804b008a 0x3672058c9fd0a1d 0x1e0c62580e90566 0x130c46382530606))))) (q (q (q (q (w 0x69404540e9800e 0x19240748c4b0cb6 0x1ecc01d84ed09de 0x94c14186c70f56) (w 0xdac2fb83030986 0x7fc04540e98f4a 0x1e7c10d87450f5e 0xdac261825301d2)) (q (w 0x1e943d987ab17c6 0x1e9c01d86490f46 0x134003804502ea 0x22e02584ed09de) (w 0x12c00387c90399 0x1e43ff40e989da 0x940ef81e904a6 0x1eb41b286c50986))) (q (q (w 0xa6c3d187a50f56 0x1924045851301d2 0x13b4277804d0f4e 0x44c141404d81ce) (w 0x13343d187a51352 0x1140ba804d0a0a 0x13601d804b000e 0x16c6a584d70f5d)) (q (w 0x1ea400381810096 0x278c2ed405b89da 0x8da045c03b0c92 0x14fc04580eb9582) (w 0x16c3d58e61033a 0x1e2464981730f3e 0x1ea43d187a109ee 0xa5407988f50d32)))) (q (q (q (w 0x13bc3d3804d001a 0x136276804b000e 0x3e025800f09e5 0x28c0e882790321) (w 0x152c4dd408b8076 0x40600381810676 0x72a045c09b0115 0x77c22e8b590a0e)) (q (w 0x268407f826b04a6 0x1e843d286490f66 0x26a447a8045001e 0x1ea402682830d8e) (w 0x42e0258d4b09da 0x14140a183bb0165 0x1c02281750076 0x11144d488f50dda))) (q (q (w 0x1ea4026804b1a96 0x43627787a709da 0x1cb43428bf30bb1 0x2d043cf8253168a) (w 0x4343d9810b01fe 0x14640288d4b06ca 0x1e843d2803b0c92 0x26a447a8045001e)) (q (w 0x13b402682830d8e 0x30ec3ae410b8096 0x1eb422e8be1012e 0x268407f82af04a6) (w 0x1e843d286490f66 0x1ea414186c7001e 0x13bc3d38be309da 0x13402580450136)))))))) (q (q (q (q (q (q (q (w 0x37a453740978216 0x1a5c266896d0242 0x141417b8be10322 0x192404d8097006e) (w 0x1c02281750076 0x1ea402689a90dda 0x25e08584ed0096 0x12c3d9884907c1)) (q (w 0x65c1818aea8137 0x6e404d85050c6a 0x67435e853f0a0e 0x1eac04b879f1cc2) (w 0x1e8435986990216 0x5d4007828301e6 0xec00380450f4a 0x13bc3d3804b009a))) (q (q (w 0x141c0008504812f 0xec000c0510bea 0x6045af804f0f52 0x25c14a88f5000e) (w 0x3aa04dc04b09da 0x1eac730819d0a7e 0x3cc02786990136 0x4043d08b5f0f3e)) (q (w 0x1e9c04b800d0302 0x13600384ef009a 0x12c26f861b0965 0x3a404980978a0a) (w 0x1340b1803b0096 0x12c0dc80968127 0x25e02681630076 0xec04dcaa3016d)))) (q (q (q (w 0x12c028804d02c6 0x1c1c2cf40b789da 0x17d435d8a930e9e 0x1446a580b70f5e) (w 0x23d43d987a90a32 0x12c14186c71352 0x1e943d1836b09da 0x29540d585d4816f)) (q (w 0x141426687850b1e 0x1e940b1803b0c92 0x1e8c27680f30d32 0x1e9c05b8be30f56) (w 0x169a074c4ef009a 0x1d7412980331bda 0x268403c8095111a 0xd9404985a3004a))) (q (q (w 0x192407485130f5a 0x1e9c0b1803b000e 0x1b1c3d48045009a 0x13b402584ef0506) (w 0x1b42019c0b70f56 0x5b424b849b0cfe 0x141c0828db7003a 0xcc3d784750a82)) (q (w 0x1c08480b70f56 0x1140a4804d0f4e 0x35c37387b30f4a 0x1a6412d87330e2e) (w 0xce02584ef01e6 0xec028809b0be9 0x1ea4025804d02c6 0x22c3cf407989da))))) (q (q (q (q (w 0x1e43d584750d7a 0x3c04b87a10a0e 0x3cc47a86990066 0x11427787a71352) (w 0x1aec3c2400f8096 0x12c2768051141e 0x3c28284cd0f4a 0xce02681630076)) (q (w 0x56c30086db058d 0x26a4079888b0d32 0xdac01987ab17c6 0x1e9427684ef0f4e) (w 0x3c28284df099a 0x11402681630076 0x11140a140338096 0xeec3d487a71a96))) (q (q (w 0xec00785050166 0x23d4376804d02c6 0x13bc01987a31352 0x2eea028c04b09da) (w 0x6443248aaf044e 0x137c27680370c82 0x1414059804b008a 0x58c01d8007001e)) (q (w 0x1ac36d4079809a 0x13840c88649153a 0x190401b869712da 0xec003800f0a0a) (w 0x1e8c079869902c6 0x13b402580450066 0x1e9c0288be30f56 0x3e03c84ef009a)))) (q (q (q (w 0x144c3d680570965 0x14403c87af001e 0xec0258505099a 0x1132007c04d02c6) (w 0x1ebc02d84d70a1e 0x19e4027879f0d0a 0x1e240b78c9302e6 0x1ea43d987a309ee)) (q (w 0xa5407988f50d32 0x13b402580070212 0x1343d3800f06fa 0x12c000403389de) (w 0x1c5af804f0076 0xa5447a87a902c6 0x6026800f09da 0x43d5819d046d))) (q (q (w 0x1e7c02780f30d32 0x1c019810116be 0x3c00687a102c6 0x3c63e84ef009a) (w 0x2a405e4001800e 0xc7c07240078366 0xce00089e8801f 0x370201bc001180d)) (q (w 0x1163cf803b8002 0x130a025c0011339 0x1a026c283014a 0x44d740078b6a) (w 0x19c06c8494809f 0x229c0038d9500b2 0x6cc2da824f11c2 0x14601b879e800f)))))) (q (q (q (q (q (w 0x1e7a02bc0010c95 0x464140398072 0x64c13140598f3e 0x16e0008493091e) (w 0x15da033c2a91729 0x27fa035c1e50b2a 0x1a840cc40798002 0xfec5e6408b8b1e)) (q (w 0x1e9c24d82da8127 0x182c0b8409580be 0x9a406e4097862e 0x110c51a409b8616) (w 0x29600089851236 0x60c27f85490e25 0x5a431840a98002 0x2f60c0883c816f))) (q (q (w 0x1442047c08f0f3d 0x3660c9853f073e 0x1e7a06ec00109fd 0x366c05d40e5912e) (w 0x110c3d3850b0dfe 0x1c6436185e906de 0xa9428c860300c2 0x3cc39382830d66)) (q (w 0x2ee000877680c3 0x2c407781770e55 0xe8c35e81e70bc2 0xa0c359856f033a) (w 0x21aa074c0f30d32 0x140a050c0a10cda 0x427d40eb8002 0x41600084ca8203)))) (q (q (q (w 0x253a085c0010981 0x44c4410d8002 0x44e000892e821f 0xb0a08cc00104c1) (w 0x4099411f8002 0x49e0008c36824b 0x31a2095c0011355 0x4613412d8002)) (q (w 0x50e0008c028267 0x3b220a2c0010de5 0x4091414b8002 0x53e00086e48247) (w 0x118a0a8c00108cd 0x448c41558002 0x4ee000813a82b3 0x261a0afc0011b89))) (q (q (w 0x42bc41678002 0x5ae0008db482d3 0x264a0b7c001033d 0x425f41718002) (w 0x61e000890082e7 0x1a720c4c001115d 0x4328418b8002 0x65e00081a6831f)) (q (w 0x1282000c0010351 0x16bc13e800d0486 0x67e0ef81e90f3e 0x4dc48e80af112d) (w 0x2be00680d5054a 0x180c5d0804701f9 0x127c1454047854a 0x68e5de845e826f))))) (q (q (q (q (w 0xeec22041a59a6a 0xf0c05481891482 0x110c23787750206 0x205c18883130612) (w 0x236415281410e32 0x1cec45b87b30a82 0x96c39f87330f46 0x1ebc3d580f30e4e)) (q (w 0x16cc11986908207 0x5343cf875d0b82 0x1e9c03882371cc2 0x1eac3d98541001a) (w 0x1df424841898f5e 0x62419c80890a0e 0x22dc3d9800d0206 0x1eac39d881d10c2))) (q (q (w 0x45c3d341038f5e 0x47446c817b1732 0x3cc39387b30f46 0x1e2401381a4822f) (w 0x47601b84f70f3e 0x77c3c483710c11 0x1e7c04f801709ca 0x39840c081930a0e)) (q (w 0x1e9c038823708ea 0x40c3d48117023a 0x1ecc39d8541103a 0x343d187af0f56) (w 0x40e697879e802f 0x1e8c3d588ab1cfd 0x109465a80ea822f 0x1ecc3d685410fda)))) (q (q (q (w 0x5c0c4c7af0f56 0x1ea40ae84f6802f 0x23e0d2808e834f 0x95a0d4c7ab0152) (w 0x5ac0d2879f013e 0x1ea43d582b50f12 0x3a43cf409f8352 0x27c08e80370f4e)) (q (w 0x1a3c3d181a90f52 0x1cfc141866f1396 0xde3d787ab04b6 0x27e3c48371034d) (w 0xdc0bd8183011e 0x57a01bc7a30f56 0x5ac06e81331446 0x1d7421684e8811f))) (q (q (w 0x133436b411d8f5e 0x4740b580dd0152 0xf5c26441a78f5a 0x11ac37585ed0242) (w 0x3cc39388ab054a 0xff43d6829511ea 0x1ea43a784cd0c02 0x1e2409483710902)) (q (w 0x1eb435d81a702f6 0x343d187af0f56 0x19bc06b868f0a26 0x96c39f87170506) (w 0x5e00b8037806e 0x37441e81330165 0x67c1a84133830e 0xa0c33787ad054a))))))) (q (q (q (q (q (q (w 0x67e3d1878906e2 0x2f8c39581770f3d 0xce43d3802b0076 0x1e2409487a9033e) (w 0x1acc337873f0d32 0x3cc0c0817b0d1e 0x4cc06b828304b6 0x343d187ab0f5a)) (q (w 0x5c01dc04b0a26 0x13742ac8788802f 0x1e8c5c480dd099a 0x5ec03087a882f7) (w 0x2e242b787b30f46 0x8ac36a87a680c3 0x1dd43d18b89054a 0x5c3d980610302))) (q (q (w 0x34d45de8e8680c3 0x33443cf417b8f3e 0x2a43ae419f80c6 0x1ebc3d1819f833e) (w 0x13340b341a78f5a 0x1ea4094834f0f12 0x1eb43d787a3034e 0xa0c33780d70d1e)) (q (w 0x5c030825b0e7e 0x59e0fc879e8253 0x1e7a0d3c2030f3d 0x8043cf41a98496) (w 0x6b60d9879e8357 0x1e7a0d7c2470f3d 0x8fc3cf41b1848a 0x6de494879e8367)))) (q (q (q (w 0x1e7a0dcc22d05bd 0x30543cf41bf9666 0x7261168af4838b 0x1e7a0e5c22d132d) (w 0x221c3cf41cd9462 0x746306879e839f 0x1e7a0e9c2f70f3d 0x12843cf41d58bde)) (q (w 0x776486879e83b3 0x1e7a0f2c89b0f3d 0x30fc3cf40198032 0x7d61168b6a83cf) (w 0x1e7a0fcc61f0f3d 0x8b431141ff9052 0x80e2e2879e8403 0x1e7a102c22d0c85))) (q (q (w 0x28c3cf42099122 0x82e32b879e8147 0x1e7a029c0530f3d 0x543cf402d805a) (w 0x1e003879e802b 0x5ea106c48d0f3d 0x17c3d3417b845a 0x13c01d80368423)) (q (w 0xcc094406180c2 0x73c6ed4017802e 0x5ac3ae8063041a 0x1ea41b282b90f12) (w 0x1aec3d787ad033e 0x32cc03180588253 0x1e8c3d687af0252 0xde00b803700c2))))) (q (q (q (q (w 0x15542df85730321 0x1acc05787a280c7 0xec37b80630506 0x1e8400b8061006e) (w 0xb940738017801a 0x2c9c049842a806f 0x9a433b85f9012e 0x22dc44586c10e66)) (q (w 0x96c06f84970936 0x1504329873b1352 0xee3d2836b0f56 0x1a421f81590139) (w 0x1ccc359804701d6 0x26a412d82830e4a 0x1eac01d87af02c6 0x84417289a10f4a))) (q (q (w 0x1ecc00b87a3006e 0x17840778b84806f 0xee1a5819d05e2 0x117c41680430cc9) (w 0x5c3d240478f96 0x26c182804680c3 0x1f3c391825f0ea6 0x96c36080170f8e)) (q (w 0x18da023c283110a 0x110c29285cd0a7e 0x38c63181b5073e 0x1a6414186b305e2) (w 0x154030406381e6 0x1eba02ac7a30ade 0x15402380610e8a 0xb0401f40478ade)))) (q (q (q (w 0x1566218a06807f 0x3ac06e84dd09b2 0x2bea049c163002e 0x2cc0438601079e) (w 0x3ac3d486c301ba 0x96c360801702d6 0xa94049836b02ba 0x58c03080370f46)) (q (w 0x1dd201bc0470422 0xdac09f865b029a 0x96c36080170f4a 0x52c3ba40478f46) (w 0x27c1b5813f0cb6 0x1b043d180470f4a 0x1e8a023c01704b6 0x84401b87ab01d2))) (q (q (w 0xea01bc051008e 0x14ac41682d10616 0xa0c3598885086a 0x21e05b8e448077) (w 0xda049c6bd0f95 0x1afa01bc04f0096 0x1b1c359866f174e 0x66c178409786d6)) (q (w 0x364210409d81de 0xdac32d409f8472 0x70c0d088d6815f 0x181c08d8521089e) (w 0x2fec03581ed0bda 0x1f643ed82970d0e 0xa5447a869905ca 0x1ae0798727054a)))))) (q (q (q (q (q (w 0x36615281e90d89 0x37e2c8837502a5 0xc141ba871702a5 0x97c467875304b6) (w 0x15c420f40e78ea2 0x381404c807f085a 0x266092836480ff 0x1eb2074c6b50d3d)) (q (w 0x372069c7af01a6 0x16440a38125899a 0x1ebc3d287ad06d6 0x1e8c00b89a91116) (w 0x11e01b804702c6 0xa8c173808111b5 0x221421a8433168a 0x24a040c3050506))) (q (q (w 0xffc2a940938a46 0x19641bf801e8253 0x1e9c07785e10076 0x67417881e100c6) (w 0xa0c33786b3110a 0x16da01dc303054a 0x762031c7e10c06 0x1b1412981df18f6)) (q (w 0x18ec63a40ef8986 0x1f6c2db82970866 0x4fe152829511ea 0xee3fa803b012d) (w 0x180405d806b0f4d 0x18c22182e50d0e 0x1f1c14b82a50bda 0xdc0798727002e)))) (q (q (q (w 0x3bc01b811680c7 0x18c0238d6505ca 0x3cc39387a3054a 0x4cc0234063806e) (w 0x8f2031c06302c6 0x1e8c09f80d90076 0x96c36082e5002e 0xee03180370506)) (q (w 0xdc07986990125 0x1ae01d821100c6 0x78400f85e10cb1 0x1fd404b836b033a) (w 0xa9409f809d01b2 0x18c01d821100d6 0xa0c44286b30cde 0x2d200fc037002e))) (q (q (w 0xbac177837304b2 0x96c36081990a56 0x4b201dc2830d66 0xc0c04380b70bfa) (w 0x3a426188c704a6 0x96c360801f00c2 0x18e0238d650f46 0xdac03180810f59)) (q (w 0xdc12d86c1118e 0x1a201bc0610f46 0x58c00f8017030e 0x281a00fc047006e) (w 0x27bc0ab403782b2 0x11c019801e80c7 0x150452685c2803f 0x35401c40478f5e))))) (q (q (q (q (w 0x1ae16880de8073 0x1e82026c36b0099 0x16a42c24081803e 0x6a4012816707ae) (w 0x64c22982530466 0x1e9c11b82e30986 0x540e88009076e 0x1e8c3d587a5037a)) (q (w 0x20414c881d002e 0x64c1db8366802b 0x1eb4275826d0f4e 0x1eac3d98541002a) (w 0x20414c881d0f5e 0x1041548320804b 0x8dc08880110746 0x1ea402d806f0f4e))) (q (q (w 0x26a439286ed004a 0x1b9c14c881d10c2 0x1eac3d9808101ae 0x4600b87af0f46) (w 0x1e9c698831f0281 0x1ecc00a87ad09d6 0x96c39987af0f4a 0xa6440e80170f56)) (q (w 0x1e2200ac0110102 0x1bc698800f004e 0x1d7400880e3002a 0x1b0438b86e71b6e) (w 0x1ebc12d80d70a82 0x1eac3d987a30f4a 0x18f2008c081002e 0x29421d89d5099a)))) (q (q (q (w 0xa0c36387ad0a12 0x3cc393825b0e7e 0x1b1c03087a3015e 0x4401680170506) (w 0x46c3d640158f56 0x123c1cf819300a2 0x9604081b518c6 0x1e8c3c482b50f51)) (q (w 0x63c09581da805b 0x3ec0168027021a 0x1cfc337868f004a 0x20412d828301ae) (w 0x563d580150022 0x18d418185690f11 0x14241d185210a7e 0xa6440e818b0f5a))) (q (q (w 0x9602882830d8e 0xa0c3638017015d 0x1e9c03087a3004a 0x463d58011002a) (w 0x103407c83870d3d 0x740a6871c802b 0x543d384750a0e 0x1ccc3738db70eba)) (q (w 0x35c2a088b7103a 0x1e8c3d2829904b6 0x4404080170f66 0x187406987a2802b) (w 0x5400ec05100c2 0x563d787ab0022 0x1a343c4800f0ee9 0x1e8c00d87a5004e))))))))) (q (q (q (q (q (q (q (q (w 0x3e14186c7002e 0x863d983870041 0x960a780b30d19 0x3c3d380278042) (w 0x150445b8db70eba 0x1ecc3d287af0532 0x7400a8011002e 0x1d72007c7ab0022)) (q (w 0x147c3ea4011804a 0x2ef43ae85c1040a 0x1d4c1b487890316 0x1e8c3d587af04be) (w 0x22dc43f886100c2 0x16400780170532 0x1e8c3a287a4801f 0x3e3d7800f002e))) (q (q (w 0x1eac3d280270421 0x2fa00ac00f002e 0x150412d80150e2e 0x5600b87b30f56) (w 0x133404c401d809e 0xdac47f85070aea 0x1c29a81e70d76 0x6b401c80690406)) (q (w 0x1e943d18163085e 0x1c543d6801f0f42 0x17c14a888b0532 0x18ca003c017001e) (w 0x97c44686bb06d6 0x22dc44586c1000e 0x7414c829504b6 0x5c3d287a30f66)))) (q (q (q (w 0x5ec02c4007802a 0x1c00e829910fe 0x57a003c7af002a 0x1ce44c5868d08f6) (w 0x44c1ce401582d6 0x3ac19986e31a4e 0x1c0b18017018a 0x5400f800f0f42)) (q (w 0x1e840038163002e 0x564003c01f001e 0x560198006801f 0x5c3d2869f0f45) (w 0x5c3d2800f070e 0x760228006801f 0x1d74013c17f02e5 0xda4003843504ba))) (q (q (w 0xe1c00b87a30f4a 0x3c3c483690bee 0x5c00e87a30f4a 0x1c0138036801f) (w 0xb1a016c00f002e 0xa040398601183a 0x10fc26e84df0222 0x1ce41c3871d00f2)) (q (w 0x1ecc003802d018a 0x17c10887a50f46 0x1ca01bc017001e 0x16b401680c5087e) (w 0x1e940078211006e 0x3e00380170f46 0xccc72381f505fd 0x1a942af838a805b))))) (q (q (q (q (w 0xde00389d51336 0xb63ba8d310059 0x2c5c4cd843f0eb9 0x1c12d86c10bba) (w 0xe600b87a50f46 0x10f418186010115 0xdac0c286350c5a 0x266c01b85df0322)) (q (w 0xe5431282d50266 0xb4084868b0072 0x1e943d18007003a 0x3c00f87a1002e) (w 0x46c0f68066805b 0xa3408040378866 0xda01cc5ab1b9a 0xcdc01c87ad1156))) (q (q (w 0x1d74013843f0eea 0x130c58b825304aa 0x1e943d1800706d6 0x1b043d38be30f56) (w 0xb44d488f504b6 0x3e00e800f002e 0x8bc19b8af10a4d 0x1dd412a825903d2)) (q (w 0x83c01384c3009a 0x1b0440e801d001e 0x1e9c5f1825b0532 0x1e8c3d287ab005a) (w 0x54003801f002e 0x58c0998006801f 0x3e1a48007801e 0x19a200ac71f0ff5)))) (q (q (q (w 0x1f04400803d11ba 0x201200bc25b0e66 0xd840034015802a 0x7e0fe8006803b) (w 0x1a013c207000d 0x324003402d834e 0xe609e8006806f 0x1a01ec139000d)) (q (w 0xd8c003404186ba 0x16e1af8006809b 0x1a030c00f0555 0x5e4003406782c2) (w 0x1ce0d5800680df 0x1a03cc1f1000d 0x6e400340818432 0x22e1c48006810f))) (q (q (w 0x1a049c1bf000d 0x3c1664097838a 0x27660480068133 0x1a052ccf1000d) (w 0xf9c00340af828a 0x2ee00781ee816b 0x1cba05fc3eb000d 0x73400340c9801e)) (q (w 0x356251800681a7 0x1a06cc4a9000d 0x74c00340df8832 0x3be28a800681d3) (w 0x1a07cc517000d 0x77400340fb8376 0x4462cc8006821b 0x1a089c13b000d)))))) (q (q (q (q (q (w 0x2804003411783ca 0x34606880068257 0x1a00cc019000d 0x184400341398bfe) (w 0x4f60fc80068277 0x1a09fc1ff000d 0x80400341458c42 0x52e1048006828f)) (q (w 0x1a051c0a3000d 0x18a4003414d8416 0x54e2098006829f 0x1a0abc197000d) (w 0x8c003415d84fe 0x3e007803a800f 0x52c01b81150e6d 0x93408780088047))) (q (q (w 0xa84091403b8112 0x334044803b0c36 0xb3c068403b8686 0x115406840cd8662) (w 0x1eac53b87a8822b 0x1c540ef81238f5a 0x23ac04b415f8532 0x3fc3d2416188a6)) (q (w 0x24c04b40ff8f42 0x39204bc1bd02c2 0x37c00440e592d2 0x1bc0a9814a81bf) (w 0x506413814082a7 0x52c0a180cb00b5 0x32e00e8093005a 0x5402d829b0e31)))) (q (q (q (w 0x6240798727002e 0x50c0a8844303aa 0x1400e81df005a 0x3232002c0930196) (w 0x4f200ac4d9020e 0x43c0fb8513015e 0x8a00bc0150112 0x140a6402380e6)) (q (w 0x335c67d81008127 0xa41cf872a815f 0xe34046802b03ae 0x2aa014c7a71aa6) (w 0x1dc018880d1886 0x2bc26e84db0e26 0x3a40148003002a 0x35940d781b30362))) (q (q (w 0x110c00b806f00ae 0x14404980030286 0x1eb2002c01d000a 0x563d787ab0e3e) (w 0x1eca00bc09702bd 0x1aec2cf402981fe 0x14018c7ad0f52 0x74022802d03be)) (q (w 0x77c0228014800b 0x5043d9408d805a 0x24e12d87330312 0x20cc07f40ab80a2) (w 0x359406987b304a6 0x23604680050156 0x11404680970125 0x12e42e88100811b))))) (q (q (q (q (w 0xb4069810301f6 0x209c5ea402d88a6 0x1b1c0c480938f66 0x1401e80510506) (w 0x1c405e80928157 0xa0c36387ab0f66 0x144289803b007a 0x24e0558005011a)) (q (w 0x17e418185931341 0x110c00380a70c02 0x1ebc3d483650962 0x1a3c289808d03aa) (w 0x24c12d873301ae 0x1e02880050242 0x1a3c53784cd0201 0x1eac2d1842501ae))) (q (q (w 0x48404987ad0f52 0x1c3d38051000a 0x58c3c88188800b 0x321c02a80ea800f) (w 0x58c099405582c6 0x1ecc00c8046811b 0x23412d87170f56 0x160288005000e)) (q (w 0x77c03780e50029 0x1e00e8051000a 0x1eac3d488ab0be9 0x250200cc2990e2a) (w 0x304a023c13b00de 0x17d465a87ed0a36 0x1eac3d687a90f5e 0x35c14c86dd0e2a)))) (q (q (q (w 0x1c023801c8127 0x4743d64007800a 0x14412d87170152 0xde430382d6808f) (w 0x12405d829f060e 0x1d0c37581c70426 0x32d43c488ab056e 0x1eb400a87af0eea)) (q (w 0x11c0c087ab0f42 0x96c14c87170e2a 0x1c028803d0506 0x28e05180e4808f) (w 0x62023c005008e 0x1c0de804702c2 0x47200cc0050146 0x103401540478152))) (q (q (w 0x133415f40a381c6 0x110c1eb83db0216 0x2f8c322872b083a 0x1c042a180cf0f4e) (w 0x1aec0048047196a 0x1cfc3d587ad0f5e 0x35c12d86dd0e2e 0x14400080a30c3a)) (q (w 0x15c0db8039018e 0x1400c8045000e 0x1fe40498390800f 0x15c0db808b008a) (w 0x1400c8051000e 0x740ef8014800f 0x6602281bd027e 0xc1413280490175))))))) (q (q (q (q (q (q (w 0x26c4a685830dd6 0x1e943d787891156 0x1eac3d087ad002a 0x26a414188f50d8e) (w 0x6401e800700a2 0x94c29f810c808f 0x207445585830a42 0x1eac3d2878917c6)) (q (w 0xb453a87a70532 0x6401e80471aca 0x5ba00cc1bd000e 0x5a016c11f02aa) (w 0x246a00bc01d0032 0x47c0b7802d08ee 0xe2c1e58118805b 0xb44cd89d50732))) (q (q (w 0x1e9a023c0ad005b 0x5c090802d0b42 0x1404b89a90dda 0x5e0228019000e) (w 0x45c220813115f1 0x323466b80af0802 0x6602b8453008a 0x4c40a180030299)) (q (w 0x1c4c02d83cf0c5a 0x30c2298c430032 0xba001c057036e 0x8c0d9819100ee) (w 0x740db806f00e6 0x2143c580368033 0x64200cc05b0032 0x740378abf1c2a)))) (q (q (q (w 0x136c3898019030a 0xc08080eb09ba 0x15c0db808b000e 0x1d0a001c005002e) (w 0x310c3d687af149a 0x1eba00cc101084a 0x8e30087ad0f0e 0x6426684b7014e)) (q (w 0x30c2298045000e 0x1400b8057036e 0x77c00e40038006 0x114c00180450062) (w 0x62c03d401780ae 0x7cc12d87890e2e 0x1ea43d287af0b22 0xc00b81210f5a))) (q (q (w 0x1c022805708a6 0x15434a81648007 0x37438984d90876 0x1e0b18c8701d6) (w 0x58c06e803f01d5 0x5e0028003011a 0x59200cc08d0005 0x321c03480a90002)) (q (w 0x8c163400182c6 0x58c06e84cd0542 0x114c0db800100be 0x62c062400180ae) (w 0x2016c7390047 0x140018019002e 0x77c02880148003 0x7400081110007))))) (q (q (q (q (w 0x54c00a8156800b 0x5e000805103be 0x22002c0450009 0x400180d5018e) (w 0x1403980510a26 0x660208003808a 0xa6c00ec8d90b8d 0x144000800d0032)) (q (w 0xe0018001017e 0x660208017802e 0x1c0a780530e69 0x1400b800d0072) (w 0x29408a82f30606 0x40018067019a 0x6403380470032 0x114000800300a2))) (q (q (w 0x134c537400180b2 0xa1a001c7a90f12 0x1a240644005867a 0xc141754007842a) (w 0xf1c0314017853e 0x1ccc37a80fd01e2 0x4a200cc30f0d82 0x117c27381c703c6)) (q (w 0xde1818708805f 0x20dc18580071385 0x117a003c25f0ea6 0xfe490825300fa) (w 0x18d2020c9230531 0xe3a022c52b0606 0x117c0ef809d01ee 0x402023c0010d92)))) (q (q (q (w 0x1ecc32684cd1612 0x3bc2c781df09ce 0x94c1c689211162 0x16ac00087ab008e) (w 0x139a023c7a1031a 0x3e41c881df01ee 0x43d589e30f42 0x374c3ba4047808e)) (q (w 0xfc3d986170626 0x1ccc3d587a10f5e 0xfe000804704b6 0x2d743d988e70c2d) (w 0x1b240c88d35000a 0x1ebc3d581df003e 0x1e8407c825b0e66 0x160008047007e))) (q (q (w 0x1a01fc1770915 0x1e943d7819d002e 0x1b04002856f0f56 0x219c14c887f04b6) (w 0x1e84000804b01e6 0x244659812e800b 0x7aa023cbbd002f 0x2c0c2f48049854e)) (q (w 0x2bf4273802f0c06 0x46c1e080f30e4e 0xa6440e8e7d033a 0xea402482f080a3) (w 0x67408d87a70056 0x3a14129817d002e 0x1ecc433828308be 0x2bf400a819d0d06)))))) (q (q (q (q (q (w 0x151407987271156 0x20743d68e7d0f5e 0x43d580050532 0x16e40238050802b) (w 0x40ce811b074e 0x1ebc0368014808f 0x1c545f187a7008e 0x1eb408d88ab0532)) (q (w 0x43d5819d000a 0x209c00982ee802b 0x2bf4433802f00a2 0x46c1e080f30e4e) (w 0xa6440e8e7d033a 0x8c402280288027 0x16e4009841b0af6 0x39f429f88ab0e2a))) (q (q (w 0x1eb408d8299103a 0x4e3d287ab033a 0x97c375841b08bd 0x543d280130f5e) (w 0x1eb4455819d0236 0x1414c87150f56 0x13c002c7a10002 0xe3c01b87748027)) (q (w 0xa3200ac183004a 0x1cc2014c17102d2 0xbe3d7875d1a6a 0xde00087ad002e) (w 0x112c0c1812507f1 0x43d6802f0f52 0xbc01b87a70152 0x39c3d280010f5a)))) (q (q (q (w 0x1428c87af0d76 0x1401980130002 0x15944df40058f42 0x4e198899101a2) (w 0x62c0c98bbd0409 0xde006800101a2 0x10942c7807514a9 0xe1c0058c5d02ea)) (q (w 0x1c5c18180370f66 0x96c4678789110a 0x1ebc12f85830506 0x13c0de87ab0f4a) (w 0x2e0008005001a 0x233c3a9871700d5 0x2ee402b404584b6 0x1eb430e8044808f))) (q (q (w 0x343d2825f0016 0x1428c80010f5e 0xe1c03f80108093 0x233c44286dd0e2e) (w 0x12414180d704b6 0x343d2800b0f5a 0x11c00087af000a 0xcc005c0010016)) (q (w 0x34438680648023 0xdcc18181c10d02 0x187421a852b06ea 0x2a023c0f30d32) (w 0x17402640498096 0xef2026c143020a 0x48402687a9094e 0x72a028c4430f5a))))) (q (q (q (q (w 0x1e24095894d0606 0x13401c803d0012 0x2600687a50226 0x144004818b0005) (w 0x171c1e8829b0886 0xa0c36380d70d1e 0x22ac023825d0eba 0x16e402580110f56)) (q (w 0x343d280010016 0x18ec2fb4003800a 0x8bc06884310606 0x1a043868dd70326) (w 0x3cc34c861d0c0e 0xe6023825904aa 0x110c11880090245 0x171c1e880030536))) (q (q (w 0x1b1c47a80470072 0x1eb44558283052a 0x1e9400585b90096 0x1eac0008005001a) (w 0x1a8c01a40038022 0x741e880b900c2 0x22ac36386031682 0xc3d980490506)) (q (w 0x43d280110f56 0xe002800d05ca 0x312002c33301a1 0x1ebc0c580370666) (w 0x945034009801a 0x109404f400b8e72 0x62c0758bbd0b82 0x1e9412f81630016)))) (q (q (q (w 0xa0c44280d70dba 0x43d7825b0e2e 0x13541c040118006 0x1e2446c837702b6) (w 0xa0c36387a504be 0x412d873f0e2e 0x109c59f401d8f66 0xd633f867b0d26)) (q (w 0x162c2e68099090d 0x1a8c01a8497088e 0x1c5c06b86e70cf2 0x6943d0403584b6) (w 0x4005818b0012 0x236401a816c8013 0x42450c801d0292 0x1ecc0108541012a))) (q (q (w 0x22143d2825f0012 0x84400087af0506 0x4cc00887ab0006 0x3e2004c00302c6) (w 0x340b18c991072 0x10a2005c0090006 0x1eb409a81df07ae 0xbc2168041083e)) (q (w 0x1c5c06b86dd177a 0x34d43ae87af04b6 0x84412d8733002a 0x1ecc00480010006) (w 0xa400440118016 0x4dc3ba40118022 0x1e8400587b30022 0xc1088009001a)))))))) (q (q (q (q (q (w 0x261d1803e8007 0x2e3ba830d0f41 0x14ac007c255001d 0x1e843d5819d0023) (w 0x13c3d280010006 0x1a2005c7a50016 0xc00580158046 0x7646780008017)) (q (w 0x74010c04b0f5d 0x8e181815c803b 0xc0c1c38013010d 0x13c00087a5003a) (w 0x54001800b0096 0x62c3c4400b8006 0x1584335875d06ee 0x1e843ba830d0002))) (q (q (w 0x4e00187a5002a 0x25743ab80e10c49 0x55c0198c1d00f2 0x56001806700ae) (w 0x55c5dc80d901bd 0x4001801500ae 0x44200ac00b0026 0x1464022401d8006)) (q (w 0x43d78bb904be 0xa602b861d0f5a 0x1d5c0a284b712fd 0xb40148c1d00f2) (w 0x74001806700ae 0x543d2800b0026 0x2042988056803b 0x110c289848701c6)))) (q (q (q (w 0x180437380c1016a 0xe1c38e828101ae 0x1e943d3801d0f66 0x2c0098067002a) (w 0x127c06d400b8006 0x56001874c8027 0xc000800f01fd 0x5c0d2400f8f42)) (q (w 0x12c3d080010f56 0x76027800b001a 0x23a004c0090001 0x9243ae8cb30152) (w 0x13c00087ab0f5e 0x2c025801d0f4e 0xa6005800d0f42 0x2f8c3d580a10f65))) (q (q (w 0x1e9c02780010eea 0x343d08029003a 0x3264701401d8016 0x1eb401781830e52) (w 0x15c2d6801d0002 0x22409340298016 0x2ee400a8139001a 0x4001800b00ae)) (q (w 0xac00440158a26 0x1ac434c80150f4e 0x1e843d580f310ce 0x74005800d0052) (w 0x1e9c0158012802b 0x1eb4189802f002e 0xcc3ba87a10f66 0x74005800d0006))))) (q (q (q (w 0x622009c0150002 0x1c401d801b0c4a 0x4c28987ab0f66 0x34001801d002a) (w 0x2cc096400b8016 0x2dc31a87af0abe 0xc0c4d08305000e 0xa6400886c110fe)) (q (w 0x2e243d5819d04b6 0xc00087a50f42 0x8c29540078ade 0x1e943d7801184be) (w 0xc00080070096 0x20c07680b0800f 0xc00080090d7a 0x97c4e1845f0086))) (q (q (w 0x84000819d0422 0x219c358869910fe 0x1e842b780f30532 0x2e243d587a5000e) (w 0x36a400540078006 0xbf41948d5e8013 0x9c00f80090102 0x2c0018067017e)) (w 0x7800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,115),(2,136901479940249),(3,1925312),(5,152),(6,1581239),(7,58035154501316323460825120),(8,6752021803461985558560),(12,8356652373256976575592449934950432),(18,1253521),(24,131957100593194),(25,1974503),(30,14698127515),(34,297139765530958013923160612896),(43,238),(51,12282388594),(52,105563586183201),(95,12282314866),(117,1704096),(127,864791192133828640),(136,12282183794),(163,74962034928262586548764719),(172,16174522521),(209,648574974881562671),(210,1080943082318782511),(228,9187564044321865908271),(253,1121527714358427815),(301,413),(438,1116998272918454304),(735,1121528813869965426),(740,7342531893376476957884493351698472),(800,136901345615986),(920,62129588011025),(929,62129588273200),(996,1117016964818419826),(1089,1121496924475826326),(1127,508942495779250208),(1146,3416427),(1232,136352328237113),(1233,136904768413849),(1236,3408064),(1282,16174817433),(1417,136904701190297),(1500,1080995317913796655),(1690,131951059410991),(1701,15503081578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x23d400c863b0b91 0x6540ce822f04aa 0xdb44d4825b119e 0x1e94000800f01fe) (w 0x1eb43d989a10f42 0x1143d74009800e 0x146458981910b7e 0x97400186410c3a)) (q (w 0x400580250eba 0x3c0d187aa801f 0x24012875d04ba 0x43d287a10f5a) (w 0x3aa004c0070016 0x1ebc12f8743084a 0x1a40ac87a50f5a 0xc000800902c6))) (q (q (w 0x2ee2004c0070016 0x15c07a81c903f6 0x220c19980051346 0xc033800b0002) (w 0x3e01e8110800b 0x4600180110001 0x2fc0ef800f0061 0xcc3d7801100d2)) (q (w 0x1e9400380090006 0x144c3e48146801f 0x240338005001e 0x160018001000e) (w 0x12003c0250015 0x352a004c00b140a 0x34d43d780030e62 0x1c3ae80010012)))) (q (w 0xc0d287aa8007 0x1c00680010f42 0x9000a 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h79 h94 h95 h108 h112 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2573788 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4160,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1063,(R u98 Z1932 98),Z2965⟩,⟨(R u39 Z316 39),Z1222,(R Z2166 u108 108),Z3488⟩,⟨(R Z560 u79 79),(R (R Z1393 u95 95) u123 123),(R (R u112 Z2485 112) u128 128),Z3784⟩,⟨(R u112 Z822 112),Z1623,Z2736,Z3934⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1108 82),(R (R u39 Z1983 39) u55 55),Z3091⟩,⟨Z392,Z1242,Z2239,Z3543⟩,⟨Z618,Z1414,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z937,(R u39 Z1751 39),Z2795,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z205 1),Z1162,(R Z2060 u103 103),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u65 Z443 65),Z1277,(R Z2323 u125 125),Z3614⟩,⟨(R Z666 u79 79),Z1440,Z2652,Z3874⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),(R Z2881 u55 55),Z4045⟩⟩,⟨⟨Z249,Z1192,Z2109,Z3325⟩,⟨(R Z510 u66 66),(R u82 Z1329 82),(R u112 Z2370 112),Z3716⟩,⟨(R Z723 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2691,Z3901⟩,⟨Z1025,(R u39 Z1868 39),Z2920,Z4077⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1070 u81 81),(R u98 Z1942 98),(R u62 Z2977 62)⟩,⟨(R (R Z348 u79 79) u103 103),Z1226,(R Z2195 u59 59),Z3495⟩,⟨Z565,Z1398,Z2499,Z3792⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1631 u31 31),(R Z2750 u125 125),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z139,(R u82 Z1121 82),(R u39 Z2015 39),(R Z3096 u59 59)⟩,⟨Z401,Z1254,Z2285,Z3572⟩,⟨Z628,Z1425,Z2623,Z3839⟩,⟨Z950,Z1766,(R (R Z2805 u114 114) u126 126),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1176 u95 95),Z2070,(R u127 Z3260 127)⟩,⟨(R u65 Z450 65),(R Z1286 u81 81),(R Z2327 u125 125),Z3620⟩,⟨Z671,Z1447,Z2656,Z3879⟩,⟨(R u18 Z985 18),(R u98 Z1826 98),Z2892,Z4054⟩⟩,⟨⟨Z276,Z1200,(R Z2115 u97 97),Z3333⟩,⟨Z521,Z1344,(R u63 (R u39 Z2396 39) 63),Z3724⟩,⟨Z791,Z1503,(R Z2696 u114 114),Z3908⟩,⟨Z1038,Z1888,(R (R Z2934 u59 59) u61 61),Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,(R u98 Z1949 98),Z2995⟩,⟨Z353,Z1230,(R (R Z2217 u108 108) u123 123),Z3517⟩,⟨Z584,Z1403,Z2525,Z3801⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u62 Z2755 62),Z3950⟩⟩,⟨⟨Z177,Z1132,Z2030,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z405,Z1262,(R Z2302 u61 61),Z3578⟩,⟨Z650,Z1429,Z2633,Z3854⟩,⟨Z960,Z1792,(R u127 Z2843 127),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1181 u95 95),Z2083,(R u63 (R u62 Z3268 62) 63)⟩,⟨Z472,(R u18 Z1299 18),(R u62 Z2337 62),Z3641⟩,⟨Z695,(R (R Z1469 u31 31) u61 61),(R Z2671 u50 50),Z3883⟩,⟨(R u82 Z1000 82),(R u98 Z1838 98),Z2901,Z4062⟩⟩,⟨⟨Z289,Z1211,(R u34 Z2131 34),Z3341⟩,⟨Z541,(R (R Z1367 u31 31) u59 59),(R u127 Z2420 127),Z3738⟩,⟨Z814,(R u62 Z1510 62),Z2710,Z3916⟩,⟨(R Z1046 u17 17),(R (R Z1901 u97 97) u103 103),Z2947,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1087 18),(R u39 Z1969 39),(R (R Z3016 u114 114) u126 126)⟩,⟨Z377,Z1234,Z2227,Z3538⟩,⟨(R Z614 u108 108),Z1410,Z2594,Z3827⟩,⟨Z926,(R u98 Z1736 98),(R u62 Z2768 62),Z3957⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1154 u31 31) u55 55),(R u112 Z2054 112),(R u62 Z3194 62)⟩,⟨(R u1 Z426 1),Z1268,Z2311,Z3593⟩,⟨Z654,Z1436,(R Z2644 u123 123),Z3864⟩,⟨(R Z964 u81 81),(R (R Z1798 u97 97) u103 103),Z2859,Z4032⟩⟩,⟨⟨(R u65 Z237 65),Z1187,Z2100,Z3317⟩,⟨Z497,(R u82 Z1316 82),(R u112 Z2356 112),Z3683⟩,⟨Z719,Z1490,Z2680,Z3895⟩,⟨(R u82 Z1011 82),(R u39 Z1854 39),(R Z2909 u128 128),Z4073⟩⟩,⟨⟨Z300,Z1215,(R u98 Z2152 98),Z3469⟩,⟨Z548,Z1381,(R u112 Z2476 112),Z3763⟩,⟨(R u112 Z818 112),(R u62 Z1519 62),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨Z1053,(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4162,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,(R u98 Z1936 98),(R u62 Z2966 62)⟩,⟨(R u39 Z319 39),Z1223,Z2179,Z3489⟩,⟨(R Z561 u79 79),Z1394,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3787⟩,⟨(R u112 Z823 112),(R Z1628 u31 31),Z2739,Z3935⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),(R (R u39 Z1984 39) u55 55),(R Z3092 u59 59)⟩,⟨Z395,Z1247,Z2243,Z3553⟩,⟨Z624,Z1421,(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨(R Z941 u17 17),(R u39 Z1763 39),(R (R Z2800 u114 114) u126 126),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z206 1),Z1167,Z2064,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R u65 Z446 65),Z1280,Z2324,Z3615⟩,⟨(R Z667 u79 79),Z1441,Z2653,Z3875⟩,⟨(R u18 Z974 18),(R u34 Z1810 34),(R Z2883 u55 55),Z4046⟩⟩,⟨⟨Z261,Z1196,(R Z2111 u97 97),Z3327⟩,⟨Z512,(R u82 Z1334 82),(R Z2380 u126 126),Z3718⟩,⟨Z777,(R (R Z1498 u94 94) u125 125),Z2692,Z3902⟩,⟨Z1027,(R Z1877 u33 33),Z2922,Z4114⟩⟩⟩,⟨⟨⟨Z88,(R Z1072 u81 81),(R u98 Z1943 98),(R u62 Z2978 62)⟩,⟨(R (R Z350 u79 79) u103 103),Z1227,(R Z2196 u59 59),Z3496⟩,⟨Z571,Z1399,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3793⟩,⟨(R u82 Z906 82),Z1649,(R Z2751 u125 125),Z3944⟩⟩,⟨⟨Z158,(R Z1126 u94 94),(R u39 Z2017 39),Z3112⟩,⟨Z402,(R Z1256 u17 17),(R Z2297 u61 61),Z3574⟩,⟨Z637,Z1426,Z2624,Z3841⟩,⟨Z951,Z1780,(R u127 Z2834 127),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1177 u95 95),Z2076,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z452 65),Z1288,(R Z2328 u125 125),Z3632⟩,⟨Z674,Z1452,Z2664,Z3880⟩,⟨(R u82 Z997 82),(R u98 Z1828 98),Z2895,Z4059⟩⟩,⟨⟨Z281,Z1201,(R Z2116 u97 97),Z3335⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),(R u63 (R u39 Z2399 39) 63),Z3733⟩,⟨Z794,(R u62 Z1504 62),(R Z2697 u114 114),Z3912⟩,⟨Z1039,Z1898,(R (R Z2935 u59 59) u61 61),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1077 18),(R u98 Z1950 98),Z3001⟩,⟨Z361,Z1231,(R (R Z2219 u108 108) u123 123),Z3519⟩,⟨Z585,Z1404,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3803⟩,⟨Z917,(R (R Z1657 u95 95) u128 128),(R u62 Z2761 62),Z3951⟩⟩,⟨⟨Z184,Z1135,(R u112 Z2051 112),(R (R Z3121 u108 108) u123 123)⟩,⟨Z406,Z1264,Z2303,Z3579⟩,⟨Z651,Z1430,(R Z2641 u123 123),Z3858⟩,⟨Z961,(R (R Z1793 u97 97) u103 103),(R u127 Z2847 127),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),Z1182,Z2091,(R u63 Z3269 63)⟩,⟨Z486,(R u18 Z1303 18),(R u62 Z2339 62),Z3665⟩,⟨Z701,(R (R Z1470 u31 31) u61 61),(R Z2673 u50 50),Z3884⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),Z2904,Z4063⟩⟩,⟨⟨Z293,Z1212,(R u34 Z2134 34),Z3399⟩,⟨Z542,Z1369,(R u112 Z2463 112),Z3739⟩,⟨Z815,(R u62 Z1513 62),Z2719,Z3918⟩,⟨(R Z1048 u17 17),(R (R Z1904 u97 97) u103 103),Z2948,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1089 18),(R u39 Z1971 39),(R (R Z3017 u114 114) u126 126)⟩,⟨Z378,Z1235,Z2231,Z3539⟩,⟨(R Z615 u108 108),Z1411,Z2597,Z3828⟩,⟨Z934,(R u98 Z1739 98),Z2782,Z3958⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1155 u31 31) u55 55),(R u112 Z2055 112),(R u62 Z3195 62)⟩,⟨(R u65 Z437 65),Z1271,Z2313,Z3595⟩,⟨Z663,Z1437,(R Z2645 u123 123),Z3866⟩,⟨(R Z966 u81 81),Z1799,Z2872,Z4035⟩⟩,⟨⟨(R u65 Z238 65),Z1189,Z2102,Z3318⟩,⟨Z498,(R u82 Z1322 82),(R u112 Z2357 112),Z3684⟩,⟨(R Z720 u94 94),(R (R Z1494 u94 94) u95 95),Z2681,Z3896⟩,⟨(R u82 Z1012 82),(R u39 Z1855 39),(R Z2910 u128 128),Z4074⟩⟩,⟨⟨(R u39 Z304 39),Z1216,(R u98 Z2160 98),Z3471⟩,⟨Z554,(R (R Z1389 u95 95) u123 123),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3765⟩,⟨(R u112 Z819 112),(R u62 Z1520 62),(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨Z1057,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,(R u98 Z1937 98),(R u62 Z2971 62)⟩,⟨Z329,Z1224,(R Z2191 u59 59),Z3491⟩,⟨(R Z563 u79 79),Z1395,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3789⟩,⟨(R Z824 u79 79),(R Z1629 u31 31),(R Z2747 u125 125),Z3936⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),Z2011,(R Z3093 u59 59)⟩,⟨Z398,Z1248,Z2276,Z3559⟩,⟨Z625,Z1423,(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z948,(R u39 Z1764 39),(R (R Z2801 u114 114) u126 126),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z207 1),Z1168,Z2065,(R u63 Z3235 63)⟩,⟨(R u65 Z447 65),(R Z1282 u81 81),(R Z2325 u125 125),Z3617⟩,⟨(R Z668 u79 79),Z1444,Z2654,Z3876⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),(R Z2884 u55 55),Z4048⟩⟩,⟨⟨Z262,Z1197,(R Z2112 u97 97),Z3328⟩,⟨Z515,Z1341,Z2382,Z3719⟩,⟨Z788,(R (R Z1499 u95 95) u125 125),Z2693,Z3903⟩,⟨Z1032,Z1886,Z2932,Z4118⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1074 u81 81),(R u98 Z1944 98),(R Z2989 u50 50)⟩,⟨(R (R Z351 u79 79) u103 103),Z1228,Z2207,Z3500⟩,⟨Z572,Z1400,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3794⟩,⟨(R u82 Z907 82),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2752 u125 125),Z3945⟩⟩,⟨⟨Z172,Z1129,(R u39 Z2021 39),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z403,(R Z1259 u17 17),(R Z2299 u61 61),Z3575⟩,⟨Z638,Z1427,Z2627,Z3848⟩,⟨Z952,Z1781,(R u127 Z2837 127),(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1179 u95 95),Z2077,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z460,(R u18 Z1290 18),Z2329,Z3635⟩,⟨Z675,Z1453,Z2665,Z3881⟩,⟨(R u82 Z998 82),(R u98 Z1829 98),Z2897,Z4060⟩⟩,⟨⟨Z287,Z1202,Z2117,Z3337⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),(R u127 (R u112 Z2411 112) 127),Z3735⟩,⟨(R (R Z799 u15 15) u48 48),(R u62 Z1507 62),(R Z2699 u114 114),Z3913⟩,⟨Z1043,(R (R Z1899 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1081 18),Z1955,Z3007⟩,⟨Z362,Z1232,(R (R Z2221 u108 108) u123 123),Z3521⟩,⟨Z597,Z1406,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨Z922,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 Z2762 62),Z3955⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),(R u112 Z2052 112),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R u1 Z420 1),Z1265,Z2307,Z3589⟩,⟨Z652,Z1432,(R Z2642 u123 123),Z3860⟩,⟨Z962,(R (R Z1794 u97 97) u103 103),(R u127 Z2850 127),Z4019⟩⟩,⟨⟨(R u65 Z232 65),Z1184,Z2093,(R u63 Z3271 63)⟩,⟨Z489,(R u18 Z1306 18),(R u62 Z2348 62),Z3680⟩,⟨Z715,(R (R Z1471 u31 31) u61 61),Z2678,Z3885⟩,⟨(R u82 Z1009 82),(R Z1850 u108 108),(R Z2906 u128 128),Z4068⟩⟩,⟨⟨(R Z296 u66 66),Z1213,(R u98 Z2148 98),Z3445⟩,⟨Z546,Z1370,(R u112 Z2465 112),Z3741⟩,⟨(R u112 Z816 112),(R u62 Z1515 62),(R (R Z2721 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1051,Z1905,Z2958,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1094 18),(R (R u39 Z1979 39) u55 55),Z3071⟩,⟨Z383,Z1236,Z2232,Z3540⟩,⟨(R Z616 u108 108),Z1412,Z2598,Z3829⟩,⟨Z935,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,Z3959⟩⟩,⟨⟨(R Z191 u66 66),Z1156,Z2056,(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u65 Z440 65),Z1273,Z2315,Z3596⟩,⟨Z664,Z1438,(R Z2646 u123 123),Z3868⟩,⟨(R Z967 u81 81),(R u34 Z1800 34),Z2875,Z4040⟩⟩,⟨⟨(R u65 Z239 65),Z1190,Z2103,Z3321⟩,⟨(R Z506 u66 66),(R u82 Z1323 82),(R u112 Z2359 112),Z3686⟩,⟨(R Z721 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2682,(R (R Z3897 u15 15) u79 79)⟩,⟨Z1021,(R u39 Z1866 39),(R Z2911 u128 128),Z4075⟩⟩,⟨⟨(R u39 Z307 39),Z1217,(R u98 Z2161 98),Z3473⟩,⟨Z558,(R (R Z1390 u95 95) u123 123),(R u112 (R Z2483 u108 108) 112),Z3773⟩,⟨Z820,Z1606,Z2729,Z3929⟩,⟨Z1058,(R u34 Z1917 34),(R Z2962 u123 123),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4165,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,(R u98 Z1938 98),(R u62 Z2972 62)⟩,⟨Z332,Z1225,(R Z2193 u59 59),Z3493⟩,⟨(R Z564 u79 79),Z1397,Z2488,Z3791⟩,⟨(R u18 Z890 18),(R Z1630 u31 31),(R Z2748 u125 125),Z3938⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R u39 Z2014 39),(R Z3094 u59 59)⟩,⟨Z400,Z1251,Z2283,Z3570⟩,⟨Z627,Z1424,(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z949,(R u39 Z1765 39),(R (R Z2804 u114 114) u126 126),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z211 1),Z1171,Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z449 65),(R Z1285 u81 81),(R Z2326 u125 125),Z3619⟩,⟨(R Z670 u79 79),Z1446,Z2655,Z3877⟩,⟨(R u18 Z983 18),(R u34 Z1813 34),Z2891,Z4050⟩⟩,⟨⟨Z275,Z1198,(R Z2114 u97 97),Z3331⟩,⟨Z516,Z1343,(R u63 Z2394 63),Z3722⟩,⟨Z789,Z1501,(R Z2695 u114 114),Z3907⟩,⟨Z1037,Z1887,(R (R Z2933 u59 59) u61 61),Z4119⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1075 u81 81),(R u98 Z1948 98),Z2994⟩,⟨(R (R Z352 u79 79) u103 103),Z1229,Z2211,Z3506⟩,⟨Z575,Z1401,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3800⟩,⟨(R u82 Z910 82),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2753,Z3946⟩⟩,⟨⟨Z173,Z1130,Z2027,(R (R Z3119 u123 123) u128 128)⟩,⟨Z404,(R Z1260 u17 17),(R Z2300 u61 61),Z3577⟩,⟨(R Z639 u15 15),Z1428,Z2630,Z3849⟩,⟨Z953,Z1782,(R u127 Z2841 127),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1180 u95 95),Z2080,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z471,(R u18 Z1293 18),(R u62 Z2335 62),Z3639⟩,⟨Z694,Z1455,(R Z2670 u50 50),Z3882⟩,⟨(R u82 Z999 82),(R u98 Z1837 98),Z2898,Z4061⟩⟩,⟨⟨Z288,Z1210,(R u34 Z2119 34),Z3339⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),(R u127 (R u112 Z2414 112) 127),Z3737⟩,⟨(R (R Z800 u15 15) u48 48),(R u62 Z1509 62),Z2700,Z3914⟩,⟨(R Z1044 u17 17),(R (R Z1900 u97 97) u103 103),Z2946,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1083 18),(R u39 Z1959 39),(R (R Z3013 u114 114) u126 126)⟩,⟨Z363,Z1233,Z2226,Z3536⟩,⟨(R Z613 u108 108),Z1407,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨Z924,(R u98 Z1735 98),(R u62 Z2767 62),Z3956⟩⟩,⟨⟨Z186,(R (R Z1153 u31 31) u55 55),Z2053,(R (R Z3123 u108 108) u128 128)⟩,⟨(R u1 Z423 1),Z1267,Z2309,Z3591⟩,⟨Z653,Z1433,Z2643,Z3861⟩,⟨Z963,(R (R Z1795 u97 97) u103 103),(R Z2855 u103 103),Z4030⟩⟩,⟨⟨(R u65 Z233 65),Z1186,Z2096,(R u63 Z3273 63)⟩,⟨Z492,Z1311,(R u62 Z2349 62),Z3682⟩,⟨(R Z718 u94 94),(R (R Z1473 u31 31) u61 61),Z2679,Z3886⟩,⟨(R u82 Z1010 82),Z1852,(R Z2907 u128 128),Z4069⟩⟩,⟨⟨(R Z298 u66 66),Z1214,(R u98 Z2151 98),Z3458⟩,⟨Z547,Z1375,(R u112 Z2470 112),Z3756⟩,⟨Z817,(R u62 Z1516 62),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨Z1052,(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R (R u39 Z1982 39) u55 55),Z3086⟩,⟨Z386,Z1239,Z2233,Z3542⟩,⟨(R Z617 u108 108),Z1413,Z2604,Z3830⟩,⟨Z936,Z1746,Z2789,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z194,Z1159,(R u112 Z2057 112),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u65 Z441 65),Z1274,Z2320,Z3613⟩,⟨(R Z665 u79 79),Z1439,Z2647,Z3873⟩,⟨Z970,(R u34 Z1801 34),(R Z2880 u55 55),Z4044⟩⟩,⟨⟨Z244,Z1191,Z2106,Z3324⟩,⟨(R Z509 u66 66),(R u82 Z1328 82),(R u112 Z2368 112),Z3688⟩,⟨(R Z722 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2690,Z3900⟩,⟨Z1023,(R u39 Z1867 39),Z2912,Z4076⟩⟩,⟨⟨(R u39 Z310 39),Z1218,(R u98 Z2163 98),Z3475⟩,⟨(R Z559 u79 79),(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3774⟩,⟨(R u112 Z821 112),Z1617,Z2733,Z3930⟩,⟨Z1059,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
