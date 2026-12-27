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
private def s2573762 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751783085) (lf 999920078253801626) (lf 3359067)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 136905372803303) (lf 136349106503696)) (node (lf 981870491076804746) (lf 12953452704) (lf 132507192107185) (lf 133056342933606)) (node (lf 15637749897) (lf 14027432081) (lf 3187075) (lf 15637749897))) (node (node (lf 13355901063) (lf 8855234388183685070992) (lf 14832738461) (lf 3309929)) (node (lf 29139004497941) (lf 101717107974297) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 35736342700049) (lf 117661167575174) (lf 134706483716275) (lf 35736342700049)) (node (lf 129204361715851) (lf 133605092925651) (lf 3260709) (lf 129204361715851))) (node (node (lf 11476770955) (lf 133603213631667) (lf 14765654176) (lf 3473779)) (node (lf 118207768879251) (lf 9150449853405433594024) (lf 62129722712141) (lf 119858981978166)) (node (lf 1368103) (lf 7181393995) (lf 16443662517) (lf 1368103)) (node (lf 1433647) (lf 16443482325) (lf 3408183) (lf 1433647))) (node (node (lf 1171471) (lf 12416622741) (lf 1612345298024710182) (lf 3441023)) (node (lf 828750302635278484) (lf 102816283967642) (lf 16175194287) (lf 128655746220096)) (node (lf 127005875298439) (lf 15906480331) (lf 16712007864) (lf 127005875298439)) (node (lf 1071952929991475342) (lf 999917328870719638) (lf 3178821) (lf 1071952929991475342)))) (node (node (node (lf 9799024774) (lf 97318524493969) (lf 1567303803253391388) (lf 3490139)) (node (lf 10134659219) (lf 1515577) (lf 136904835915945) (lf 102264782405656)) (node (lf 1286173) (lf 1745097) (lf 1085498367919587536) (lf 136355146301546)) (node (lf 32438747488267) (lf 132505178546321) (lf 3350935) (lf 32438747488267))) (node (node (lf 110511187370119) (lf 63225475784723) (lf 778327) (lf 3506539)) (node (lf 117108525703317) (lf 136902151184567) (lf 131407546245347) (lf 1572928)) (node (lf 10805813393) (lf 5973286983) (lf 134156727894194) (lf 10805813393)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 3162411) (lf 1053944578930204810))) (node (node (lf 13624270987) (lf 1089973376620331187) (lf 194621209362531) (lf 3309941)) (node (lf 118209782145171) (lf 33539064487979) (lf 16175177963) (lf 133053121708086)) (node (lf 30239724199943) (lf 129207314768011) (lf 1117027414004367540) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 48934106587159) (lf 3522871) (lf 1360113478899417126))) (node (node (lf 96216999387275) (lf 1499191) (lf 131407143526599) (lf 83572547584016)) (node (lf 1269787) (lf 33539064504349) (lf 1080995317913796782) (lf 119861129461846)) (node (lf 3288670247) (lf 14027432077) (lf 1999084) (lf 3288670247)) (node (lf 62125695688749) (lf 66526426865689) (lf 3359055) (lf 62125695688749)))) (node (node (node (lf 4764917767) (lf 106114751766673) (lf 14832853205) (lf 3514795)) (node (lf 10403111059) (lf 66524816023607) (lf 132506789159081) (lf 128653061865496)) (node (lf 990879889489084564) (lf 5839069255) (lf 1085497268139327664) (lf 990879889489084564)) (node (lf 10994736881380184383498) (lf 63227757764691) (lf 3547567) (lf 10994736881380184383498))) (node (node (lf 756688309946753158) (lf 63225878437907) (lf 14967087313) (lf 3285391)) (node (lf 1237015) (lf 106115288703129) (lf 130307900137643) (lf 1917034)) (node (lf 12953329817) (lf 13490512009) (lf 66528306159701) (lf 12953329817)) (node (lf 7315267629) (lf 1089988771796639890) (lf 3408175) (lf 7315267629))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 16242229475) (lf 3424633)) (node (lf 963870385950048390) (lf 1414163272303001626) (lf 15906726061) (lf 119859250413626)) (node (lf 100617059377319) (lf 5436448843) (lf 13872528070710125199448) (lf 100617059377319)) (node (lf 97318524510375) (lf 12617996333166656798742) (lf 3473723) (lf 97318524510375))) (node (node (lf 1187857) (lf 1396146674501828630) (lf 1044962122311188646) (lf 102264245534736)) (node (lf 50031738707979) (lf 35737953509409) (lf 62129722499121) (lf 136353804124246)) (node (lf 11879653543) (lf 1504253957957566478) (lf 1056863) (lf 11879653543)) (node (lf 35737416622097) (lf 12765570287405265141786) (lf 3490127) (lf 35737416622097)))) (node (node (node (lf 10134610055) (lf 132504104607913) (lf 1810637) (lf 3424615)) (node (lf 14161240211) (lf 35737953443865) (lf 1117020816129196200) (lf 100066027552796)) (node (lf 1318945) (lf 127008023060679) (lf 1666395641519816754) (lf 1318945)) (node (lf 129205167038635) (lf 50033618214931) (lf 3391763) (lf 129205167038635))) (node (node (lf 5033287691) (lf 102816485367955) (lf 14899970256) (lf 3482023)) (node (lf 47832447000599) (lf 136902151184553) (lf 1071986469458493610) (lf 105564793733166)) (node (lf 1417385) (lf 1044949476249747592) (lf 1675405039931916340) (lf 1417385)) (node (lf 15906218155) (lf 7852499029) (lf 3522863) (lf 15906218155))) (node (node (lf 95118293049483) (lf 93091568025198314593337364) (lf 56631493189671) (lf 3416479)) (node (lf 101715631349911) (lf 12550815914) (lf 15906480301) (lf 136351925076026)) (node (lf 127005875314855) (lf 7315529805) (lf 136905641238713) (lf 127005875314855)) (node (lf 792729753094504590) (lf 122060220809414) (lf 3440961) (lf 792729753094504590))) (node (node (lf 7674566190327676371080) (lf 101717107957911) (lf 66528037642343) (lf 126453501706256)) (node (lf 120409073885339) (lf 11806492703664302850080) (lf 13577380161132188991536) (lf 133055537627226)) (node (lf 11879653513) (lf 7583965261) (lf 8658034801) (lf 11879653513)) (node (lf 62125695672337) (lf 121510733373595) (lf 3424599) (lf 62125695672337))))) (node (node (node (node (lf 1138823) (lf 97318524526737) (lf 990912328639266970) (lf 3391835)) (node (lf 3422740499) (lf 101167352135830) (lf 132506789404873) (lf 85772107743256)) (node (lf 981886983818403986) (lf 106115221553312) (lf 132507057856721) (lf 136354877866086)) (node (lf 1400875) (lf 132505178579089) (lf 3285391) (lf 1400875))) (node (node (lf 13356032135) (lf 1466419) (lf 1826911) (lf 3342697)) (node (lf 86321931657363) (lf 136901614297269) (lf 1630362445917470762) (lf 1425454)) (node (lf 106113677893785) (lf 126457260597382) (lf 134706483585203) (lf 106113677893785)) (node (lf 129205167022219) (lf 133605361361107) (lf 3309861) (lf 129205167022219))) (node (node (lf 13624254603) (lf 133602945163411) (lf 1859683) (lf 3506547)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 62129722712109) (lf 126456051843126)) (node (lf 30239724216359) (lf 6107521035) (lf 16712114389) (lf 30239724216359)) (node (lf 26941189349391) (lf 14832803989) (lf 3424567) (lf 26941189349391))) (node (node (lf 3154255887) (lf 16443187381) (lf 128108608643271) (lf 3473791)) (node (lf 828746454143238280) (lf 35738222026805) (lf 16040943847) (lf 131954281152576)) (node (lf 819750800968704134) (lf 13758980237) (lf 136905574121656) (lf 819750800968704134)) (node (lf 1450033) (lf 48934106603545) (lf 3227973) (lf 1450033)))) (node (node (node (lf 1543626759) (lf 106114751783057) (lf 14832853197) (lf 3539291)) (node (lf 10403094675) (lf 35737953558581) (lf 128108608430249) (lf 105563317338136)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 1085498367919587504) (lf 133057014022256)) (node (lf 58827831894059) (lf 16174948497) (lf 3449251) (lf 58827831894059))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 1827035) (lf 3178861)) (node (lf 954848893111279762) (lf 101717107875993) (lf 131407546245323) (lf 1753174)) (node (lf 12953329821) (lf 7047028807) (lf 134156727763122) (lf 12953329821)) (node (lf 1417261) (lf 133605361344659) (lf 3244331) (lf 1417261))) (node (node (lf 11476885643) (lf 1089971177462849682) (lf 194621209395299) (lf 3342709)) (node (lf 118209782145159) (lf 33539064487963) (lf 132507057873101) (lf 136351656640566)) (node (lf 56628540203047) (lf 128657491853515) (lf 2039929) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 47834326425623) (lf 3359035) (lf 1360113478899417102))) (node (node (lf 96216999387271) (lf 31339772796967) (lf 131407143526567) (lf 1179664)) (node (lf 32437539397651) (lf 1581121) (lf 1974385) (lf 126458199326806)) (node (lf 3825541159) (lf 15906611405) (lf 1999068) (lf 3825541159)) (node (lf 35737416622121) (lf 12765570287955625001034) (lf 3408207) (lf 35737416622121)))) (node (node (node (lf 10134560903) (lf 132504104607917) (lf 14832853197) (lf 3162467)) (node (lf 12013723795) (lf 66524279136281) (lf 136904835670185) (lf 131951596797976)) (node (lf 990879889489084556) (lf 6912925767) (lf 1990771) (lf 990879889489084556)) (node (lf 102816082665643) (lf 63228026200147) (lf 3383707) (lf 102816082665643))) (node (node (lf 900812294115631238) (lf 11289920815357093109778) (lf 14967087265) (lf 3375473)) (node (lf 30238247673875) (lf 136902151184565) (lf 131407411962027) (lf 1966192)) (node (lf 12953329809) (lf 15638077641) (lf 66528306159669) (lf 12953329809)) (node (lf 7315365933) (lf 1089990970819895442) (lf 3440943) (lf 7315365933))) (node (node (lf 15944059559947) (lf 4094074931) (lf 16242262243) (lf 3449251)) (node (lf 48930482233367) (lf 1414163272302936090) (lf 16175177933) (lf 126456320278586)) (node (lf 96218610196615) (lf 6241755211) (lf 13872528070710125199416) (lf 96218610196615)) (node (lf 131403519221931) (lf 12617996332616565440534) (lf 3522875) (lf 131403519221931))) (node (node (lf 82209907429036952849072140) (lf 1396146674501730326) (lf 1071984270166769830) (lf 105562780467216)) (node (lf 102814874558611) (lf 11806492703664571351088) (lf 70926084153425) (lf 126458467762266)) (node (lf 12416524455) (lf 1504253957957533710) (lf 25636634718) (lf 12416524455)) (node (lf 62126769446959) (lf 122610379350227) (lf 3539279) (lf 62126769446959)))) (node (node (node (lf 11208351879) (lf 132503030800529) (lf 14832738461) (lf 3457383)) (node (lf 14161436819) (lf 66524816023593) (lf 1117024664621220008) (lf 119857237147676)) (node (lf 18143888220177) (lf 118210990497927) (lf 1666395641519685682) (lf 18143888220177)) (node (lf 129204227498123) (lf 63227757748243) (lf 3375389) (lf 129204227498123))) (node (node (lf 2885902347) (lf 133603213615283) (lf 14899970208) (lf 3539313)) (node (lf 47832446984211) (lf 136902151184537) (lf 1062978719843958954) (lf 128654538260526)) (node (lf 1482921) (lf 1663051) (lf 16712114419) (lf 1482921)) (node (lf 15906250925) (lf 14832804051) (lf 3277107) (lf 15906250925))) (node (node (lf 95118293082253) (lf 12416622771) (lf 1612345848116297798) (lf 3359103)) (node (lf 101715094462601) (lf 12550815898) (lf 1080994218401956012) (lf 117660629778496)) (node (lf 100617059360903) (lf 7315628109) (lf 16712106216) (lf 100617059360903)) (node (lf 1071953480082866342) (lf 122060220809366) (lf 3473729) (lf 1071953480082866342))) (node (node (lf 7674638247921714299016) (lf 101717107859607) (lf 62129454243881) (lf 128652524994576)) (node (lf 120409073868947) (lf 106115288670369) (lf 13577380161132188794928) (lf 136354072559706)) (node (lf 15637815465) (lf 7583965257) (lf 8658034753) (lf 15637815465)) (node (lf 35737416572945) (lf 122610245066907) (lf 3473751) (lf 35737416572945))))) (node (node (node (node (lf 1204359) (lf 132503030849709) (lf 999919527894007962) (lf 3440987)) (node (lf 5570224147) (lf 101167352037526) (lf 132506789404841) (lf 1245208)) (node (lf 981886983818403978) (lf 178126521466952) (lf 132507057856689) (lf 131957099724906)) (node (lf 32438747504683) (lf 16174948553) (lf 3293443) (lf 32438747504683))) (node (node (lf 22541666230281) (lf 63225610018867) (lf 6376087639) (lf 3391851)) (node (lf 99516071190675) (lf 106115288719529) (lf 1630362445917274154) (lf 1490998)) (node (lf 10805813401) (lf 126458200121478) (lf 133605898215603) (lf 10805813401)) (node (lf 837765199746654346) (lf 133605361377491) (lf 3326245) (lf 837765199746654346))) (node (node (lf 10403045515) (lf 133603213598867) (lf 63229100089443) (lf 3539315)) (node (lf 118207768879239) (lf 9150449853405299277976) (lf 1639370194860736556) (lf 128655075131446)) (node (lf 56628003282983) (lf 129207314784459) (lf 16712114357) (lf 56628003282983)) (node (lf 26941189316623) (lf 16443416725) (lf 3473719) (lf 26941189316623))) (node (node (lf 3154239499) (lf 16443154581) (lf 131407277777063) (lf 3506559)) (node (lf 828750302635278472) (lf 35738222026797) (lf 16040943791) (lf 133053792796736)) (node (lf 1035923583082487942) (lf 14832771277) (lf 16443613405) (lf 1035923583082487942)) (node (lf 35737416622125) (lf 48934106505241) (lf 3293509) (lf 35737416622125)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 1810651) (lf 3178845)) (node (lf 12013707411) (lf 35737953558569) (lf 136905372803273) (lf 119856968712216)) (node (lf 121506840682651) (lf 14228750536) (lf 1085498367919390896) (lf 136355548954736)) (node (lf 58827026554891) (lf 1080978823225868432) (lf 3482023) (lf 58827026554891))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 1827031) (lf 3244397)) (node (lf 954862087250813074) (lf 136901614297257) (lf 131407546245291) (lf 1785946)) (node (lf 106113677861009) (lf 14027399367) (lf 133605831098546) (lf 106113677861009)) (node (lf 4094009387) (lf 1089990970954121427) (lf 3309867) (lf 4094009387))) (node (node (lf 13624369291) (lf 1089973376486105234) (lf 133606435250403) (lf 3252619)) (node (lf 819738705199775878) (lf 32439015923739) (lf 132507057873069) (lf 105565599039546)) (node (lf 56628003266567) (lf 119860459298954) (lf 66528306077753) (lf 56628003266567)) (node (lf 1360113478899384334) (lf 12617996333166656897094) (lf 3391803) (lf 1360113478899384334))) (node (node (lf 79174434898054) (lf 30239992635415) (lf 1071984270166999238) (lf 95667175669776)) (node (lf 50031738724379) (lf 35738222010417) (lf 70926084186217) (lf 128657222615126)) (node (lf 7046832169) (lf 15906480269) (lf 1933532) (lf 7046832169)) (node (lf 26941189333009) (lf 12765570287955625000986) (lf 3440975) (lf 26941189333009)))) (node (node (node (lf 11208302727) (lf 132503030833297) (lf 1810645) (lf 3309923)) (node (lf 14161207443) (lf 66524816023605) (lf 1117024664621465768) (lf 136349643374616)) (node (lf 990878240020267148) (lf 5839052807) (lf 63228563054643) (lf 990878240020267148)) (node (lf 129204361732267) (lf 63227623530515) (lf 3490065) (lf 129204361732267))) (node (node (lf 1812062219) (lf 102816619602099) (lf 14966988961) (lf 3441009)) (node (lf 47830433718291) (lf 136901614280857) (lf 1071986469458690250) (lf 1982578)) (node (lf 864779649611399312) (lf 14027399305) (lf 64329148440629) (lf 864779649611399312)) (node (lf 11879686315) (lf 1744981) (lf 3457327) (lf 11879686315))) (node (node (lf 24740957921293) (lf 4094107701) (lf 1892455) (lf 3539321)) (node (lf 48932092911641) (lf 1414162721943142426) (lf 16175177901) (lf 128655343566906)) (node (lf 127005338443943) (lf 7315497035) (lf 13872528070710125068344) (lf 127005338443943)) (node (lf 96218744414351) (lf 122609976631447) (lf 3350935) (lf 96218744414351))) (node (node (lf 82209907429036952849072136) (lf 1396146124410372118) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 102814874558603) (lf 11806492703664571351072) (lf 70926084153393) (lf 128657491050586)) (node (lf 15637749927) (lf 1504253957554880526) (lf 1958111) (lf 15637749927)) (node (lf 62125695688721) (lf 122610379350219) (lf 3359063) (lf 62125695688721)))) (node (node (node (lf 13355835527) (lf 132504104607889) (lf 1810589) (lf 3506535)) (node (lf 1220629) (lf 66524816023577) (lf 1925227) (lf 126454307012636)) (node (lf 35736342732825) (lf 127007083520135) (lf 1666395090623021106) (lf 35736342732825)) (node (lf 102816082649227) (lf 63228026183699) (lf 3178789) (lf 102816082649227))) (node (node (lf 9597722763) (lf 133602810945683) (lf 122060556337312) (lf 3391859)) (node (lf 47832446984199) (lf 136901614182553) (lf 1071985919098699946) (lf 131953073193006)) (node (lf 1482925) (lf 6107537483) (lf 136905641320629) (lf 1482925)) (node (lf 15906218125) (lf 16443416787) (lf 3391797) (lf 15906218125))) (node (node (lf 918828891648401546) (lf 12148170901) (lf 1612345848116297766) (lf 3383707)) (node (lf 101715094446217) (lf 12550750362) (lf 16175194347) (lf 119859653066816)) (node (lf 127005875364007) (lf 14027432139) (lf 136905574121656) (lf 127005875364007)) (node (lf 1071953480082866318) (lf 118211594469526) (lf 3522881) (lf 1071953480082866318))) (node (node (lf 7674638256168252850316) (lf 100617327796375) (lf 66528037642281) (lf 131951059927056)) (node (lf 120409073868939) (lf 12953518256) (lf 13577380161131920359472) (lf 128658296356966)) (node (lf 12416524425) (lf 7583965201) (lf 8657969217) (lf 12416524425)) (node (lf 62126769446953) (lf 999920078253867210) (lf 3490135) (lf 62126769446953))))) (node (node (node (node (lf 1204363) (lf 106114751783081) (lf 1810525) (lf 3473755)) (node (lf 82814444134824463330082835) (lf 100617260679318) (lf 136904835915977) (lf 100065759117336)) (node (lf 981886983751221386) (lf 1679561) (lf 132507057660081) (lf 133056611369066)) (node (lf 58827026571307) (lf 14027399313) (lf 3326211) (lf 58827026571307))) (node (node (lf 84122371432583) (lf 63225878454323) (lf 778331) (lf 3457387)) (node (lf 99516339658901) (lf 106115288719513) (lf 1630361895557480490) (lf 1523770)) (node (lf 106113677893777) (lf 5436416071) (lf 134156727894226) (lf 106113677893777)) (node (lf 1053937981860438154) (lf 120410953375891) (lf 3162407) (lf 1053937981860438154))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 194620672491619) (lf 3277173)) (node (lf 118209782161559) (lf 1531963) (lf 1639371844329504812) (lf 131953610063926)) (node (lf 56628540153895) (lf 120410282221707) (lf 16443416757) (lf 56628540153895)) (node (lf 25841409253391) (lf 1761367) (lf 3506487) (lf 25841409253391))) (node (node (lf 3154239495) (lf 1098979476296319124) (lf 128108608413863) (lf 3539327)) (node (lf 828750302635262088) (lf 35738222026781) (lf 16040911023) (lf 136352327729216)) (node (lf 1035927981128999046) (lf 15906513101) (lf 16376496348) (lf 1035927981128999046)) (node (lf 26941189365777) (lf 66526426882073) (lf 3342661) (lf 26941189365777)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 14832853149) (lf 3318163)) (node (lf 14161191059) (lf 35737953558553) (lf 136905372803241) (lf 126454038577176)) (node (lf 121506572230805) (lf 1630279) (lf 1085498367650955440) (lf 121506572230805)) (node (lf 10994736874783114616842) (lf 1728595) (lf 3514795) (lf 10994736874783114616842))) (node (node (lf 110512261243017) (lf 63225610002451) (lf 14967070935) (lf 3342701)) (node (lf 954862087519248530) (lf 136901614297241) (lf 130307900334251) (lf 1884262)) (node (lf 10805780625) (lf 15638012103) (lf 2007157) (lf 10805780625)) (node (lf 7315234859) (lf 981902380739747986) (lf 3359023) (lf 7315234859))) (node (node (lf 13624500363) (lf 1482805) (lf 15705358563) (lf 3375481)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 15906726093) (lf 117660227125306)) (node (lf 10847144912192706764806) (lf 128656552321162) (lf 66527500640313) (lf 10847144912192706764806)) (node (lf 1360112928808026126) (lf 12617996333166656897046) (lf 3440955) (lf 1360112928808026126))) (node (node (lf 95667109314694) (lf 1396146674501828646) (lf 1071984270166999206) (lf 100065222246416)) (node (lf 50031738707987) (lf 35738222010401) (lf 62129722695729) (lf 131955757547606)) (node (lf 7046897705) (lf 1504253957957566534) (lf 16376496348) (lf 7046897705)) (node (lf 62125695688745) (lf 12765570287955624935450) (lf 3457359) (lf 62125695688745)))) (node (node (node (lf 13355786375) (lf 106114751733905) (lf 14832803997) (lf 3342691)) (node (lf 12013756563) (lf 66524279119897) (lf 1080992019110232232) (lf 1277980)) (node (lf 990879889489035404) (lf 6912794631) (lf 1666395641519816786) (lf 990879889489035404)) (node (lf 102815948431499) (lf 63228026216531) (lf 3522833) (lf 102815948431499))) (node (node (lf 2885804043) (lf 133602945179827) (lf 14832771233) (lf 3457393)) (node (lf 47830433718279) (lf 106115288604825) (lf 1071986469458690218) (lf 2031736)) (node (lf 160532187676712) (lf 15638012041) (lf 1675403390463148084) (lf 160532187676712)) (node (lf 11611234445) (lf 7852433491) (lf 3506479) (lf 11611234445))) (node (node (lf 42333143965709) (lf 7852204085) (lf 57731273252903) (lf 3187075)) (node (lf 48932092846089) (lf 102816351084699) (lf 132507057627309) (lf 131953878499386)) (node (lf 100616656707719) (lf 6241787981) (lf 13872528070709319761976) (lf 100616656707719)) (node (lf 131403384971431) (lf 118211661586583) (lf 3375425) (lf 131403384971431))) (node (node (lf 6493974569610265067656) (lf 101717107957927) (lf 1908841) (lf 119856431841296)) (node (lf 120407060603019) (lf 11806492703664571285536) (lf 13577380161132188991568) (lf 131956025983066)) (node (lf 12416589993) (lf 1712209) (lf 1949918) (lf 12416589993)) (node (lf 35737416605713) (lf 121510733439131) (lf 3408215) (lf 35737416605713)))) (node (node (node (lf 11208417415) (lf 8855301943827497320616) (lf 14832803997) (lf 3539303)) (node (lf 15944596496403) (lf 106115288719541) (lf 59930564976683) (lf 128653330300956)) (node (lf 35736342732817) (lf 127008023044231) (lf 134706483716307) (lf 35736342732817)) (node (lf 129205167055019) (lf 120410953392339) (lf 3227941) (lf 129205167055019))) (node (node (lf 10403029131) (lf 102816619585683) (lf 14899871904) (lf 3424627)) (node (lf 100615582834835) (lf 7084382990303170461848) (lf 1941613) (lf 105565330604086)) (node (lf 12081004712) (lf 7181279307) (lf 16443662549) (lf 12081004712)) (node (lf 1062946280693907596) (lf 14295916693) (lf 3359031) (lf 1062946280693907596))) (node (node (lf 918828892453707914) (lf 16443154611) (lf 1612345848116068390) (lf 3408255)) (node (lf 720660063086346376) (lf 102816283967642) (lf 16175194343) (lf 126456722931776)) (node (lf 127005338427527) (lf 14832738507) (lf 16712106168) (lf 127005338427527)) (node (lf 1071953480082833550) (lf 122060220711062) (lf 3547567) (lf 1071953480082833550))) (node (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 13282196226605859799080) (lf 133050571571216)) (node (lf 837755303000948874) (lf 12953518240) (lf 132507192107241) (lf 131956831289446)) (node (lf 15637881001) (lf 16174948557) (lf 3162371) (lf 15637881001)) (node (lf 62126769446929) (lf 999920078253867162) (lf 3539287) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ae2387c3a507b1 0x19ca35cc1f503fe 0x19b635c866d03e6 0x175a35cc6530b65) (w 0x16442ee47118cba 0x194632986508bbb 0x113423647138bb2 0x16be32e85ae8e2b)) (q (w 0x15ca38bc4790aa1 0x193a2c9c5930cb6 0x197432d47198cba 0x172e32e85ca8e37) (w 0x118430dc58d0c35 0xa1c0b982828e3b 0x1c6e38d864e8e3f 0x1c642df47218ae6))) (q (q (w 0x1c8e0ba849a8e33 0x196c392c65d0c65 0x18b2393c57309fa 0x1ca6262859f0c9a) (w 0x7822cac6110b29 0x52c0e4472b833e 0x1cbe12082d88e5b 0x15ca398c1f305f1)) (q (w 0x164433347338cca 0xb9c35047358ae6 0x1a8c0cf86a68d43 0x31606283de8e6f) (w 0x1a9c39cc18b0395 0x914004473b8d46 0x1cfe148826e8e7b 0x7be0f7847d09f1)))) (q (q (q (w 0xc8a23ec32d07bd 0x96c1234741865a 0x1d160dc85688e87 0x10ea3a3c4c90a11) (w 0x14ec29547498856 0x1d36158813e8e97 0x17ba3a7c28901cd 0xdcc33187518c72)) (q (w 0x86418147538ae6 0x1d5e1c2843e8eab 0x16dc2f8c6110be1 0x162e2c585c28eb3) (w 0x1732300c65d0c01 0x16242f3475b8cb2 0x15ca3aec5a5060a 0x1cd42e446618cc2))) (q (q (w 0x106420a830c8e6b 0x15b40dd83008ebf 0x1d8e15b874c8ec3 0x40a3b2c58d0b69) (w 0x1aaa081c105000e 0x19742df41058852 0x163e2c785c68b7f 0x17d22fcc6530bf1)) (q (w 0x1d9e32785f58cba 0x1da627e85910c75 0x15cc2da86390cc5 0x16e23b5c1cd0b6b) (w 0x804180476d8b22 0x1dc60ae82868edf 0x4fa3b9c4130619 0x80409f4775840e))))) (q (q (q (q (w 0x8cc2c185ba8eef 0x16242d242338b42 0x1140f04583826e 0x169629d855e8b13) (w 0x1dda2ddc42d0aed 0x6d416c4777840e 0x12c16c477985fa 0x674004477b85b6)) (q (w 0x1dfe1d383da8efb 0xbf23c0c19f03b5 0x1ca409b4783841a 0x1e1629d85288e53) (w 0x1d7a32ec65d0bd1 0x19643014787870a 0x1aca3c5c5f70f13 0x15ec35b47878f0e))) (q (q (w 0x10e23c7c6a90f1b 0x12343af830d06fe 0x1e462af85610a86 0x1b9a3c9c53b0ab5) (w 0xc023cac5790afa 0x1ae42e147978eee 0x1ae610983008b87 0xa9c3ccc13105fd)) (q (w 0x1e760ae81e08f37 0x1e7e38083970de5 0x15cc17b87110cb5 0x1c4623c845e8cb7) (w 0x15d40ce858905b9 0xf0c08780ae8b13 0x1114358410f8116 0x2ba3d1c6b50f43)))) (q (q (q (w 0x6740ee47a584ba 0x142c19984988f4f 0x184433247a98a1a 0x1eae11a82d88ccb) (w 0x1eb605f823f0505 0xb0a3d7c58d0c6d 0xbe23d8c139027a 0x194c31f47b383e2)) (q (w 0xb023dac5cf0c7f 0x17023dbc139027a 0x1eee31e87b98cb2 0x4fa3dec25b05b5) (w 0x170c13747bf836a 0x170c0e747c1839e 0x1f0e32b857e8b87 0x1f1609b80010b3a))) (q (q (w 0x18f23e3c187031a 0x1eec138463d8cb2 0x16042bf80008f93 0x9cc38c85568aff) (w 0x1c6632c85b08b03 0x1a5614782910d29 0x1a123e5c21905f9 0x8b416a47cd8526)) (q (w 0x16462c885d28f9f 0x12f22e9c14b08c1 0x146a3e8c04b009a 0x12425e47bb8f76) (w 0xa4417c4049808e 0x1f5626484b68fa7 0x176a2f4c7250bd1 0x14bc2b3458d8b1a)))))) (q (q (q (q (q (w 0x16362c686368e4b 0x14bc2b547d785f2 0x1f6e14886a88fb3 0x15aa3b9c4110ee5) (w 0x18e431347dd84be 0x1f860b881dc8fbf 0x12923f1c22d05a1 0x12fc2b347e58316)) (q (w 0x1fa632c86248fcf 0xef41d847eb8b82 0x1fbe15282fc8fdb 0x15b23f8c50709b5) (w 0x164416747f3897e 0x1fde24185088feb 0x9ba312c7190c49 0xf042b647198296))) (q (q (w 0x1fee23b845a8ff3 0x7cc35e81f10cf9 0xa4c373467d8382 0x186632986188d7b) (w 0x180a329c09107b5 0x4e416246038f72 0x1ee61f38554858b 0x125a3fec25b057d)) (q (w 0x1ffe2ad855f02fe 0x1292400c17b0ac1 0x1d940e548038fbe 0x16e63b485b8900b) (w 0x1da6141817302c9 0x18cc27d4807850e 0x43e185e09013 0x139422745e1860a)))) (q (q (q (w 0x202e29487c389ce 0xc0417f81770585 0x203e1c2830c901b 0xa1a408c4430a51) (w 0xd9421d48138482 0xa9417f4815887e 0x1d763ae8136902f 0x156a40cc17b0441)) (q (w 0xe941ed481b8926 0x207e1e08526903b 0x15aa410c3a307fe 0x5fc2af4823881a) (w 0x8cc09b48258ab6 0x32406580088467 0x10141af83fe904f 0x20ae120852c9053))) (q (q (w 0x1c6e2b9871b0aa9 0xfac416c7890cbd 0x180c138482f8ae6 0x180e1cb822d07da) (w 0x20c6199832d08e5 0xffc1fe804d069d 0x97c29185489067 0x129c166851c906b)) (q (w 0x20de10c850a859b 0xbfa41cc4810a1d 0x198c2b941238246 0x143a41dc6390cc7) (w 0xbe42ab81e308ee 0xdfc407483d853a 0x189c31c8606901f 0x189e1a084a707d6))))) (q (q (q (q (w 0x78231cc25f05b1 0x90429447e18fc2 0x2106268813e907f 0x17f239ac73504e1) (w 0x20ec2f7458f8b1e 0x210e15c813e8bdf 0x21160ac848508dd 0x15ca423c17102c9)) (q (w 0x212632c865f8cbe 0x19962b986650bf9 0xa12425c1b90349 0xc12426c1570556) (w 0x5f418145e78bce 0x140e281855a909f 0x10fa2fec6110bf9 0x16443334851825e))) (q (q (w 0xf62429c57305aa 0x177c2e448558646 0x2e414987348b93 0xf6401083da90af) (w 0x216e157855e90b3 0x158242ac85910a9 0x20ec31b485d855a 0x20ee39087168c6f)) (q (w 0xa04141801f02c9 0x218618983cc90bf 0x218e1b583670871 0x1c842ab4865861a) (w 0x219e26e85768e43 0xa12434c47908b5 0xa94140486b82ee 0x21be19d84bc90db)))) (q (q (q (w 0x122423781730ac1 0x12240ac846e90e3 0x21d6271857690e7 0xc822f1c5e30609) (w 0x21de236846f0046 0x1c8e236872308e9 0xb4c2e6c8490b99 0x21e6240855a9093)) (q (w 0xff243dc30f07b9 0x125a205c3450816 0x1794182449782ea 0x17963088608860b) (w 0x12dc25a804f0699 0x17362e682d08c13 0x184629f84150acd 0x20b62b9882d07d9))) (q (q (w 0x15da43ec31306dd 0x24c004487f8856 0x220e24085089103 0x157a442c28f05f1) (w 0x2343d248878552 0x222621684388f4b 0x213238bc5790e2d 0x15e40f7484d8186)) (q (w 0x16162c2800083df 0x21a000c5870001 0x167409b40878b32 0x16662cf81368b0f) (w 0x4da2cec5a1026d 0x16f412c41378b46 0x15ce333857284b3 0x962043c659010d))))))) (q (q (q (q (q (q (w 0x177c2cb42598cb2 0x167e32b86128b2f 0x16a22d0c6570b4d 0x19342cc45a38cae) (w 0x169e32685e28b33 0x16122cec6310b39 0x183c18245858c1e 0x62ea8000860b)) (q (w 0x1fc22d4c3bd1069 0x109430145bd86ce 0x177e0b082468bab 0x1d0a2f1c34110f9) (w 0xbb42a9460384f2 0x184e1a083f08c1f 0x197a318c2e705e9 0xd04417464d8f12))) (q (q (w 0x19661b5850c8caf 0x199e1d7809b0a51 0x201a3f8c04b034d 0xb6a403c005012a) (w 0x164c2eb482f8132 0x21f610c813e906b 0x15562aa8767079d 0x207a3b3c21310f9)) (q (w 0xef4296481f8776 0x137c2bb488b8a52 0x223e0008616911b 0x10f22f7c5ef06e1) (w 0x106c1c088918252 0x224e41a82f88837 0x1c4e17c87130aad 0x14aa44ac213027d)))) (q (q (q (w 0xdf427d4897871e 0x204611188109133 0xb6a44dc1710501 0xd741fe489d8482) (w 0x22861d18832913f 0xbd2451c1e30601 0x2e42aa48a58bba 0xfac2f2861c8aab)) (q (w 0x18761a0831308b6 0xbd2421c2b31085 0x1d441ba4835906a 0x22a600d8008914f) (w 0x145a2aac2930aa9 0xc1431048ab8a5e 0x22b61c684388c43 0x22457c39f10a9))) (q (q (w 0xf6c42c88b18122 0x21fe26e887e9167 0x153418181e309f9 0x18cc32785570512) (w 0x1d4a45ac64f0aa2 0x150c2b547538626 0x22e62a18566916f 0xa2445dc52f0abd)) (q (w 0xbe42c684fc917b 0x201e04d88068b1b 0x22fe074822305b5 0xdd2460c63f0c09) (w 0x108418648c380c2 0x160c317441f883e 0x230e18788c2918b 0x86e10d8215027d))))) (q (q (q (q (w 0x231e187838f07b1 0xf7c1ec80950765 0x232e10e83009193 0x1422466c3070c11) (w 0x142a467c32f065a 0x1c52468c50d0666 0x113425a471589c6 0x14da46ac4e311a7)) (q (w 0x149a12bc55704ae 0x154246bc53f0742 0x1504294425784ae 0xd5c1a9836e91b3) (w 0xd5e1b0834e86a7 0xc0a46dc42f0aed 0x13743a348dd843a 0x237e18783de8e8f))) (q (q (w 0xf62470c5830c45 0xd2420048e38632 0xcbc23748e581fa 0xd7c30448e788ea) (w 0x15a2469c44d11a6 0xc6c18648e98a42 0x233e46783d891d7 0x233a476c22304e1)) (q (w 0x15a2467c4dd0992 0x3d416e48ef8a3e 0xbe2479c1a311e3 0x30400448f58bae) (w 0x23be477860891ef 0x23e620080990761 0x23ee1a68007075d 0x23f616d81b50fe1)))) (q (q (q (w 0x232247fc19905b9 0x2322480c309065a 0x146a481c3090632 0xd9c2b64905871e) (w 0x2426269856c920f 0x1c04c834f0801 0x11421d8c8330762 0x13743a386090906)) (q (w 0x904140490b8992 0x39c04480ae921b 0x16ac0c7408981ca 0xc6c1ef418f8b32) (w 0x16ae15482fc8b33 0x11bc236802302c5 0xa1412d824c8047 0x1234186490f850e))) (q (q (w 0x244e243846c9223 0x4fa48ac4cb0a11 0x23e41fe491782ee 0x2466268856c91f3) (w 0xc3248dc2bd027d 0x9ec0b1491d899e 0xf7c238801f02e6 0x1514151855c84f7)) (q (w 0xc6413d8560923f 0x248e2a2856a9243 0x92a492c4cf0ad9 0x249e16c82dd012e) (w 0x138c2284929895a 0x198431f85169257 0x24be2218870925b 0x2172498c2ad027d)))))) (q (q (q (q (q (w 0x151409f49338912 0x1d1e4078746926b 0x218249bc42d1191 0x203c48a4861872e) (w 0x19963328860922b 0x2186120819905b1 0x144249cc3ab0a59 0x13a42bb493b842a)) (q (w 0x24fe25f8568927b 0x25061b5836107f9 0x250e29e823b0a55 0x15a202dc05b00ed) (w 0x13542b449458a76 0x199e3338526928f 0x252618485430ffd 0xc324a5c4d10ad1))) (q (q (w 0x22e418648b7916e 0x249418648b98ee6 0x253e15482fe929b 0x25461d480c907b5) (w 0xb8241bc485106d 0x14fc2b54953848a 0xc16182864892ab 0x146a324c5fd0c85)) (q (w 0x135409f49578a5e 0x122415e856092b3 0x257618584da92b7 0x25324afc397079d) (w 0x15142af49618ebe 0x25962b2855a92c7 0x15a24b3c5410ad5 0x17c431449698a82)))) (q (q (q (w 0x25ae2e482728c53 0x15fa4b6c0b90ba9 0x140c45c496f8462 0x22e61bf83850a86) (w 0xbf24b8c1bb0ad1 0xd8c02e497383c6 0x25de07683ec92eb 0x224bcc5210975)) (q (w 0x6424bdc01f012a 0xb724bec5870b46 0xa74365497f833a 0x260e02580089303) (w 0x161a4c2c34107dd 0x4da4c3c1e503d6 0x15b24c4c1e503d6 0x1ac0ef498b882a))) (q (q (w 0x263e0cf82dc931b 0xb624c8c341094d 0xd841a649938476 0x95a4cac4bd096e) (w 0xadc1814257860a 0xac417f4305842e 0x26661088300932f 0x1c4a4cdc24505b5)) (q (w 0x45a389c1f308f2 0x15b24cec1130116 0x14f4294499f8376 0x5540ed49a18476) (w 0xb7404b82d89347 0x269e12f824a934b 0x26a631984bf09f5 0x26ae1ec897b07bd))))) (q (q (q (q (w 0x1ea609c82050f51 0x7324d6c76d0395 0x108c2bb45b98b72 0x149c12f8246935f) (w 0xe9429649b18a5a 0x149c12f852c9367 0x6b43e249b5874a 0x26d4123852c936f)) (q (w 0x57414249b5874a 0x11d40ba81629373 0x47c17b49bb88da 0x212c25a49bd85ce) (w 0x1894252484b897a 0xa0a4e0c1cb137f 0x59409d8173049a 0x5143e249c3921e))) (q (q (w 0x1ed428d4145829a 0x1ed60fa8670829b 0x161a4e2c22d0a35 0x18f428d45a38b46) (w 0x27263b681c8938f 0x15a24e5c22d04dd 0x7cc44249cd84be 0x273e10982fc910b)) (q (w 0x1424e8c32f07bd 0x11d2028c1b9037a 0x136a4e9c01b003a 0xbf42b489d58376) (w 0x276626c856c93af 0x1f124edc4450de9 0x146202ac05300aa 0x14ec41f49dd888a)))) (q (q (q (w 0x2786246850893bf 0x96c4f1c94b027d 0x14ec294855f104a 0x12dc1b084bc93cb) (w 0x27a6031866a93cf 0xdca4f5c1f30d51 0xdf427e49ed8626 0x27c62da81ce93df)) (q (w 0x91a3b5c14b0ed5 0x15f444249f385ba 0x1c6638c86a2910b 0x133626e84cd096d) (w 0x16b23fac7f50ae5 0x101c2b645ad8b0a 0x11445449f5897e 0x2694454c1dd03b6))) (q (q (w 0x27e60c989f785ba 0xc4c35749fb827e 0xfdc1dd83b293fb 0x15a41e0854893ff) (w 0x19aa501c56d1403 0x64c09f4a0586fa 0x1ea627087a8940f 0x1b6a504c8e70641)) (q (w 0x14aa36dc6df0626 0x5cc0ed4a0b8132 0x280448c4a0d82ee 0xc3c23a4a0189a2) (w 0x28461dd83ae941f 0xd3e2028829069d 0x136a202c7f90a91 0x15a40d3836b09c2)))))))) (q (q (q (q (q (q (q (w 0x1ea23fcc7450ad6 0x134425b47a989aa 0x284e27281951053 0xb6250ac4e50aed) (w 0x5cc0ec4a1784b6 0x203c2874a1982ee 0x2876264850a9437 0xdc250fc34106dd)) (q (w 0x229c3034a218682 0xa1a453c3eb061e 0x13944ca4a2382b6 0x289e2718472944b) (w 0x28a63de824b05b5 0x113a515c5010ad1 0x17a516c4dd09be 0xda603b807f06d2))) (q (q (w 0x67c517c36b09b5 0x77a518c56b0ad2 0x67c5124a3382e6 0x1cae272872a944b) (w 0xc0a44bc52f112d 0x11bc3574a358572 0x282e505899a946f 0x28be2b48a2f0ad5)) (q (w 0xeba51cc3f71421 0x33251dc42b085a 0x263251ec3db10b2 0x674004813f02a6) (w 0x1a400441538326 0x54e0a981dd00d6 0x28fe1c083870619 0x290600c801f03bd)))) (q (q (q (w 0x76a521c1b9027d 0x29162ba81b90376 0x6a60ef80470351 0x5dc0b98139141a) (w 0x291e23c84f8941b 0x10b41ef4a4983e6 0x2936264856c9497 0x14423fbc4df0fed)) (q (w 0x1d7c2b64a4f891a 0x120426f850a94a3 0x109c1a085ee8a17 0x294e21588328bdf) (w 0x294252ac04d01fd 0x15a252bc4d5070a 0x12343af4a598a8a 0x15940bb851094b7))) (q (q (w 0x1d7c3c3881b0ac2 0xbf240dc48f09d6 0x203c21c4a5d8572 0x297c2ba8a1a94bf) (w 0x15842a1817714c3 0x206e247881b104a 0x15aa531c5450ab5 0x299624685450ebe)) (q (w 0x298a533c4c90ad1 0x298e40d813f14ca 0x1aba532c3410d59 0xe241864a698f46) (w 0x2324002832294d7 0x62c2514a6d8766 0x38c3e6855294df 0x14bc21385930c9e))))) (q (q (q (q (w 0x1adc2bc844d0a4e 0x29c621783da8f9b 0xc8435987cd0d5a 0x11dc242817f0302) (w 0x6940aa846f11ce 0x13c22684e3027e 0x29ce469856c8f9b 0x8c197832114e2)) (q (w 0x1a943e68139032a 0x8f4121808d0126 0x113427180050136 0x12c453947cd8962) (w 0x14fc2934a7189c6 0x29d618683a38746 0x2418e8a71068a 0x1f36027844d0f9a))) (q (q (w 0xd14186842b1041 0xb5c18e8a73089a 0x12c427187cd0e7a 0x141d747cd809e) (w 0xea400448218642 0xd14410431f863e 0xeac0044345861a 0xd14183831d0c12)) (q (w 0x1f34296888b063e 0x113427184b1009e 0xeac1a48008863f 0x7323e6c8fb068b) (w 0x1344f948218eb2 0x10ac1ff48fb800e 0xd34004809713e7 0x159409f815911f6)))) (q (q (q (w 0x149c296825f09a2 0xc6418e88e70f9a 0xc7c4f384b70612 0x29d43e6c44d09c6) (w 0x1134271831f13ce 0xc46b832091f7 0x1f3418688fb069a 0x1134271831f13ce)) (q (w 0x247422688d6863f 0x95a3e6c31f11aa 0x193c27b837b06f2 0xf342fd85f50f5e) (w 0xefc071868507ce 0x149c2bc817f071e 0x132429f86b30936 0x5c010891d076a))) (q (q (w 0x1aac43b832108ee 0x144c35684270f9a 0x1adc187844d09c6 0x95e18f88d5097e) (w 0xc7c46a83a31239 0x1ea12bc257089a 0x73c0e489e903c6 0xdf428786b286f3)) (q (w 0x1ec33589e906e6 0xe8e11b88d886f7 0xdec0b8813f0046 0x1a8c1bc85b70be2) (w 0xc3c02481a10082 0x12f40c188d50372 0xcc4197832d063e 0x239c0a08319020a)))))) (q (q (q (q (q (w 0xde622684e304ae 0x14b404b85650805 0x15521bdc3ab0a4e 0x23c071868507ce) (w 0x914296838f12f6 0x5640aa86a51096 0x1acc09f857902e6 0x23540dc84c90a82)) (q (w 0x14bc22684e3097a 0xde4004837b0cce 0xcc447386ab020a 0x95c1848319063a) (w 0x138c35b831f11aa 0x11344f24257889a 0xcc62118438863f 0x4fa12bc31f04ad))) (q (q (w 0x6840cd89bb0746 0x138c23a81750006 0x66e12b8715089a 0x8ec004815f0349) (w 0x150429385290136 0x5d40dc813f0343 0x1c5422684e308ea 0x1aa21bcc19b04ae)) (q (w 0x4f40d0437b8262 0x66c12b844d08ea 0x177c00441a189c6 0x1412189ba876b) (w 0x126a1dac475076a 0x14a429d8379119a 0x6541da852d0756 0x68409f81990336)))) (q (q (q (w 0x1134271847502ea 0x14321d5c2570e2a 0x18cc4f743bf94ae 0x19ac0fa81c90b5e) (w 0xcdc00489d300f6 0x126c1d585790666 0x14ec35b83bf0d66 0x66435183b50a52)) (q (w 0x4fc0da81b7032a 0x60c0cd83790342 0x11d40ba814108ee 0x95c38a844d09c6) (w 0xfa43258536832b 0x155c2a981e90b06 0x1ebc32784f903de 0xa4c13785c50b7e))) (q (q (w 0x26ec00f80e30d0a 0x15e423a81410382 0x1ec33540e38d4a 0x13e427b81e306fa) (w 0x1ab421385930c66 0x241a280490086 0x97407186a302be 0x14a4111823704b6)) (q (w 0xcdc12785410a4e 0x126c09f85790666 0x132426886b70d66 0x5d423b8513063e) (w 0x12f412b871508ea 0x11340ca84b7097e 0x121c18640e389c6 0x5d411e88408337))))) (q (q (q (q (w 0x12dc12b871508ea 0x38c22684e3032a 0x14a42a0884081c7 0x5d40ca84b701c6) (w 0x113412b871508ea 0xaa414040e389c6 0x111438e8662832b 0x7a615485608343)) (q (w 0x81c0f7c2a50605 0x95e189845e847b 0xd16184830b0719 0xe3c29643798872) (w 0xeae12f8280871b 0x221dac4e70f39 0xcbc42a43e98192 0x80417e440387b2))) (q (q (w 0x11e02381da8a6f 0xa1414080930499 0x155e1bb84388aab 0xdbc2efc8c707e1) (w 0x17d619a803286df 0x77a2fdc0c70d55 0xdb402e4047808e 0x44408b856d007e)) (q (w 0x1c761c589e88e2b 0x1e623cec0e30d69 0xcbc2b047cd8576 0x674440484187b2) (w 0x15da425c2db05ba 0x1fcc27d48c789ce 0x1d262078748919b 0x27fa2dec1bb0b79)))) (q (q (q (w 0x10c4ba48d58132 0x1c3e217870e8087 0xc12441c4df1105 0x137c41b412d825a) (w 0x20de212895e860b 0x287247dc4e71345 0x32c511495f89ba 0x178e21385e292eb)) (q (w 0x29224d1c13d1401 0x109c33249ff8af2 0x20ee2bc883a8ccb 0x2452313c4270c4d) (w 0x10444aa491589ba 0x1876214861c8823 0x20f245ac5791169 0x10ac205483d8af6))) (q (q (w 0x25561228a0a8817 0x234a32bc4270cad 0xc1c48548d389c6 0x280620989249217) (w 0x196a389c57d0e25 0x6e426d4a0b85ce 0x288e3d882fc943b 0x3fe001800501fd)) (q (w 0x1172524c2b305fd 0xa7c17e4a71888a 0x4fa53ac13f14e7 0x140b24a77853e) (w 0x641424165849a 0x29ee04c852c94f3 0x29f623788e70935 0xdf453fc1330cd5))))))) (q (q (q (q (q (q (w 0x2a0e40f86669503 0x22b2542c3410d61 0x22b6184830b0776 0x12dc25a804f0349) (w 0x11e42ae86b6834b 0xa7c3bb44b788ee 0x28265048474950f 0xf6a1dfc4d5077d)) (q (w 0x10ac4634a89877a 0x2a3604881009517 0x17a547c42b0801 0x84c2d5436d86da) (w 0x2a4e04882da9523 0x1eac3f8c7f105b5 0x10342b64a95827a 0x2a6610c87ee952f))) (q (q (w 0x15b22fdc5fb0d09 0x10b44464a9b89aa 0x13542028946953b 0x2a860dc82d8953f) (w 0xbfa551c47913dd 0x9dc16c4aa58266 0x8d409f4aa783b2 0x2aae1be867e9553)) (q (w 0x2ab63d581d105f9 0xae4557c20705f9 0xb7402681009563 0x11e42a94ab3934a) (w 0x67c27289f6956b 0x2ae61d28858956f 0x78255dc02b027d 0x24ac25d41e180d6)))) (q (q (q (w 0x85c554492b8972 0x7c1414abd8422 0xa0a55fc241121a 0x2b0600f81571552) (w 0x23562d488d50ad5 0x2b0e0cc872f1345 0xfa2562c3e7106d 0xfdc1d743e992ea)) (q (w 0x2b1e20e810092eb 0x28bc501895d0a91 0x2aca564c26312bb 0x29a428c43f987f2) (w 0x29e600d8a7894d3 0xa0a565c3330ac1 0x8fc1708acd8122 0x2b4627284bc959f))) (q (q (w 0x280a569c0c70d09 0x2b5e4ae8ad58376 0x13f256cc1f50cd5 0xe5c30e4a05940a) (w 0x2b6e21586ac8c3b 0xa0c14281591551 0x2b7e0ac8a0895bb 0x23ea570c48f03d1)) (q (w 0x38c3584ae3840e 0x2b8a573c6b515cb 0x4c41814ae3833e 0x2e42c04ae9856e) (w 0x9c22c0c29307ce 0xa8c4984aeb845a 0xe3c0a682d49263 0x53620083fd01d2))))) (q (q (q (q (w 0x4fa576c1931349 0xa9409f4aef82e6 0x15a4282855c95e3 0x1876222861c8a0b) (w 0x26fe0c589bf0e71 0x1f2c49a850505f9 0x1572282c2fd0426 0x1114379455d8a76)) (q (w 0xae41598958926b 0x1fac13749598a0a 0x8b4222814b14de 0x2bce26f80228fd7) (w 0x11fc1aa83b70c41 0x147428c832b02da 0x72422e8461094e 0x1d94222818b0fd6))) (q (q (w 0x18f42e287df0c36 0x52c116826f0b82 0x1f5626e87d48c43 0x2bca57ac8430a09) (w 0x13843514af38902 0x156452b851095ef 0x2bd410985050ad2 0xfc02e450592b2)) (q (w 0x1a5a4acc1170222 0x109c50f4af581da 0x184e2138612943f 0xdc257cca210d89) (w 0x1ce23acc1cb0eb2 0x15ca57dc76513d2 0x52c38149c99392 0x10bc40e46cb8d96)))) (q (q (q (w 0x1c3e196870e903b 0x7340e48037136d 0x7cc3eb89fe936f 0x117429788108faf) (w 0x162c30c85530e7e 0x8ec46c48118ca2 0x20a60cc882895fb 0x9d257fc1f305ed)) (q (w 0xe5c4e2422b8456 0xc4c1a086fc938b 0x1b8a37ec37306e2 0x87a33ec67d0cda) (w 0x15ec3864b0182ee 0x5e410f4b038afa 0x224a03cc07d00f2 0x82c18048938522))) (q (q (w 0x1cba583c133160b 0x9042954b09832e 0x2c3604983da9617 0x642162c13d0589) (w 0x82409f4b0f806e 0x2c3c0e64b118406 0x144c2aa4b0f8392 0x11b419688769627)) (q (w 0x72c006814e88db 0x54409f414f8392 0x2c5e0798008962b 0x53e2c385a1029d) (w 0xc822d0c14b08b9 0x274e473847513a6 0x128a3d3c0690f4d 0xe2c2864b198fbe)))))) (q (q (q (q (q (w 0x10ec20b8a3e9637 0x7fc4f74b1d887e 0x14b444583ae963f 0x2c8e27085769643) (w 0x157a4acc26112b1 0x10fa592c53d0566 0xcd42874b27947e 0xedc29c4b29866e)) (q (w 0x14e62978904876f 0x24162a18a3f0881 0x1732595c53b0ad5 0xac43cc4b2d845a) (w 0xbf4131856a965f 0x2cce2bc8ab49663 0x1174230832b08fd 0x1fd60c587f488c3))) (q (q (w 0x2cd62c3859f088d 0xede28c83b70a39 0x160c2cf864b088e 0x1dcc2b54b378b0e) (w 0x2cee0c281c89673 0x143259ec09b048d 0x224259fc4c909ba 0x10742b648918716)) (q (w 0xc0415b88949683 0x2d0e09882ff165e 0x10ea5a2c40d0875 0x114c2384b478ebe) (w 0x6ec25c4b49944e 0x135c4884b4b836a 0x29aa26bc50d0a1e 0x135e26b83838706)))) (q (q (q (w 0xa040238a411101 0x15a2023c15d1372 0x111428e488184c6 0x23464688a509223) (w 0xc8205fc0bf0011 0x231426349b98042 0x29ae1aa84c6918b 0x1c9a5a6c1f30cb5)) (q (w 0x188c230472788f2 0x12441864b4f8b06 0x11e43078a4696a3 0xd043f2460f8af6) (w 0x2d4e1c3875e8fcb 0x23e25aac12f0875 0x208c2b685430956 0x2d664cc813e96af))) (q (q (w 0x7c45adc0630395 0x1f4e0f887d296bb 0x76a478c19d11e1 0x6e416e4b5f940e) (w 0x2d8e18985d296c3 0x27920f0c19f03c1 0x85426b45258a4a 0xbf40da82dc89af)) (q (w 0x1ece2eb87b296cb 0x26043434b678b26 0x1af434546878d2a 0x2e434246958d2a) (w 0x26060cc84cc8d7b 0x2da62a282b50abd 0x4fa5b5c53b0ccd 0x146a5b6c53b104a))))) (q (q (q (q (w 0x4fa5b7c4070fb2 0x2dc614182ab0542 0x20d23f8c7f105b1 0x12c41ab48358522) (w 0x18c339404f809e 0x2dce1e287a486af 0x2dd616e89a50201 0x20d635288350d6d)) (q (w 0x27b254fc13d153d 0x1552410c14b1042 0x12042b04b7782b2 0x2dee55f800896f3) (w 0x4025becaa910bd 0xb6a5bfc003000a 0x97c09f4b819552 0xc00281069707))) (q (q (w 0x2e1e2a1855e970b 0x27625c4c48f0ac1 0x9045b844218842 0x2e2e268894496e3) (w 0x2d322e1c5c304e9 0x113456f4b4d8afa 0x15d44e94adf8aea 0x26562ba899493a7)) (q (w 0x15a42b584af1505 0x27364e68a029507 0x2fa5c6c31310d1 0x21845b840bf8186) (w 0x9bc0a586ae96e3 0x2e2615e8b88971f 0xad615a853d0abd 0xb6a12bc14b04ad)))) (q (q (q (w 0xccc528453d8476 0x257e4af8b3f0992 0x26423fdc7fb0ac1 0xe5c28e4b918316) (w 0x1ad25cac22d1727 0x26c3a14b979116 0x2b7a3a1c5270a52 0x8b435a484d909a)) (q (w 0x2e66078858495bf 0x12fc474c8e905b1 0x114c25384a10306 0x2dc44d14b9b8886) (w 0x3be0778b9896e3 0x1782507c141141d 0xfd42b643918722 0x2e660bd87be87eb))) (q (q (w 0x25725cec14b14e1 0x272c353487d90fa 0x2e861448aea973f 0x1cea5d1c7670601) (w 0x5c42374ba593d2 0x15d415b830302f6 0x2ea609e8a2e974f 0xf7256ccad90d65)) (q (w 0x1cec3584bab8a3e 0x27a42b9876d175b 0x2ebe3518ad90d46 0x4fa3a6c74d05fd) (w 0x4f41104bb18422 0x1ed436b4bb38276 0x4f42a08a2e8f6b 0xb6c3bd8100976b))))))))) (q (q (q (q (q (q (q (q (w 0x84410b8a76976f 0x155253bc30105fe 0x2ee60ac84890aba 0x258a5ddc3130dfd) (w 0x2340564bbd8546 0x1d561528754977f 0x6925e0c0630ced 0x217a0d2c4dd0992)) (q (w 0x16408a4abd957a 0x2f0e235844e80b3 0x2dda5e2c4650aed 0x8d454a4b778276) (w 0x2f1e2978946952b 0x2f2608683f716fd 0x1c824b8c971145d 0xef4419472188f2))) (q (q (w 0x15ac2b6854909b2 0x2a26544854889b3 0x4fc40382a516f5 0x218425983a31056) (w 0x90416d804b09d2 0x2f240044bcb8e5e 0x2af25e4c56d0602 0x5c45544abd842e)) (q (w 0x2f3617e8283050a 0x2f3e42f8237027d 0x2e960e08ad91749 0x2f3a5e8caf505a1) (w 0x1f2e0e089cf0f96 0x6d40dc80991791 0x2c24397882b05b6 0x6ec1104b098482)))) (q (q (q (w 0x120624081e89793 0x27ba5e7cbb30b55 0x72a5e9c1f50c6e 0x5942aa4bd593d2) (w 0x273c5be416590be 0x2f5e031868096fb 0x2ae21b6c1bd06d9 0x70433e4ab9885e)) (q (w 0x211626f88448cfb 0x2c7a214c42913d9 0x141454f49ed8afa 0x2a4e0498a92963f) (w 0x1cc25ecc2b70f31 0x139c02347318afa 0x291e2bc8a46808f 0x2ee25edc4150ad5))) (q (q (w 0x15f43eb4bb9855a 0x109621286fc8faf 0x2d121fcc3f905b9 0x12745cd46fd8856) (w 0x78627281e0968b 0x2f6a4c2c4271309 0x15ec3e94b9b8a7e 0x2ee609d8bb88fa7)) (q (w 0x224a556c29f1559 0x1eac09f457b8af6 0x2f6e5d98a729127 0x7ba5eec1c109d1) (w 0xa7c17f41ef842e 0xddc23b851097bf 0x1ce4214845b03c6 0x10a25f0c0630626))))) (q (q (q (q (w 0x2f8e27e85e98bd2 0x1aac5f2c3e70d09 0x14bc41186ac97cf 0x88c28e8519072e) (w 0x2fa6251818305b2 0x2b643598a8109f5 0x2fa43d186af111a 0x70454a8a03097e)) (q (w 0x2fa635886b50266 0x2d6c3358be115b1 0x19ac3d18a6f097e 0x1db439985f10d56) (w 0x198c3ef861b0ae6 0x2e925adc6b10316 0x2d6c3578ba5911a 0x18cc0998be90d4e))) (q (q (w 0x1f7c2b9876d0b26 0x1ac4330863f0cc6 0x12fc5234b5b8d56 0x2f6c56c86b31406) (w 0x219c31b86b70382 0x2d6c09988750d5e 0x19544f489ac8c6f 0xa2451687b915b2)) (q (w 0x69c29787791612 0xb6c0c1804b0ff2 0x19560e082410e5e 0x18442b3840d0ccd) (w 0x291c41d84bf0a5e 0x4fa308cad90d66 0xa24152871b178e 0x1abc1d186110f96)))) (q (q (q (w 0x164c31983e7089e 0x4cc09886850c6e 0x1db45d286ab0d6e 0x1aac35886550ae6) (w 0x4c434281330d6e 0x27ba308c6370aee 0x27a423c8a810bd2 0x219c3578ad90d66)) (q (w 0x19ac31b861101c6 0x17a635586b70266 0x290c0dc887d0fdd 0x1522308ca0305ba) (w 0xde6206882306f2 0x2445848bc3050d 0x6e42b6840d0202 0x1cbc16d804b034e))) (q (q (w 0x90c52a46378482 0x195629683ff07fa 0x1de63358ad913dd 0x1acc4f48a810ea5) (w 0x141435586af0266 0x127c1b847538bd2 0x18cc27d8751135a 0x164c54086630ae6)) (q (w 0x78c4f486b30d62 0x141409982a905fa 0x17a62f4875310ea 0x1ae43a9cbdf027d) (w 0xd3449547cb8eaa 0x20ee0bd81e88fdf 0x224a43ec5e905fd 0x280c56b84d11486)))))) (q (q (q (q (q (w 0x2d6e2a4897094ab 0x10ec09f89a3082a 0x2f7c43e82a50602 0x17a45ef8ba30bd2) (w 0x205a43ec5e9129e 0x2a8c34748178bd2 0xdf421446698cd2 0x1a043818bd70d1f)) (q (w 0x1bb41f386909547 0x1cbc3df8300974b 0x18c5104bc397be 0x103432e86d106fa) (w 0x8443b0864f0ce2 0x1b5409f86890f72 0xa2436786d90dae 0x2f0c18089710a5e))) (q (q (w 0xa9c43e8bdf102e 0x198a32ec5e905fe 0x2e9438d468995f6 0x4fc10886890e12) (w 0xa2440b8bdf0cba 0x14bc0f182ff054e 0x19762f4830112e2 0x1bca334c6690d25)) (q (w 0x1c32344c69d01da 0x1ee433446cf9546 0x2ad437546698d9e 0x1d4433486f10dde) (w 0x164c33186330c9e 0x704110894b0a5e 0xa241538bb103c6 0x17a45ef82ff0602)))) (q (q (q (w 0x2e8c40b865d10ea 0x1a8a2f4c5e917be 0x13943c0465d840e 0x8fc004466982a2) (w 0x1b660cf88928d9f 0x674080809104fd 0x1bae16c82db03a2 0xca023c0470d45)) (q (w 0x17a435140339652 0x10fc2fa80e68ddf 0x1bc610683008beb 0x1c3617f8a870601) (w 0x18cc3bc47818d46 0x1adc2c984790ef3 0x205e09986b30d5e 0x1abc2c984b70ef1))) (q (q (w 0x35c2a844b78d66 0x165c32880750aa6 0xdf44f7863b0c6a 0xa1411a8b1481af) (w 0x35a2a8c5370506 0x5c40b240d788f2 0x4fa2cbcbb30aaa 0xa945bb463596ca)) (q (w 0x21f61d283fc8ef3 0x1d4a449c8e30619 0x23541ed47538eaa 0x1d5652182d904f2) (w 0x280c56b813905fa 0x238e54a861112ba 0xc242a484b70d45 0xb6416e88d510aa))))) (q (q (q (q (w 0x2af45ed8a03095a 0x1bbc2bb88e305f6 0xbf45398af0896f 0x238c4d184b711ab) (w 0xa9452a44b78dde 0x12dc1808bdf05fe 0x12dc5e58576896f 0x4fc14f8b7c896f)) (q (w 0x69a4f7ca99153e 0x113c16d804b1612 0x27bc43382410e5e 0x74c3d544b7896e) (w 0x25042b647ab95ae 0x4ac375840d0762 0x151c13f80910fda 0x25c455482db155a))) (q (q (w 0xbec100820715ae 0x103426c427f896e 0x2a9c022812b0202 0x4fc3088a4315da) (w 0xbf453982a51406 0x19a213fc4b704fe 0x1b664d186d9040e 0xa9450187550c21)) (q (w 0x15dc3d582fd14e6 0x2f7c56b46118db2 0x1b64308827f0602 0x1ea453a427f896e) (w 0x4fa308ca99041a 0x23640eb819310da 0x15dc120872f089e 0x12dc308827f142a)))) (q (q (q (w 0xbec099859684ff 0x9fc49e89a311aa 0x165e57882fe896f 0x24f44d184b717be) (w 0x18462068654896f 0x184232ac89b10bd 0x35c3354611874a 0x1acc35b86af0d0a)) (q (w 0x1a8a06bc9e915b2 0x1bae17f86d9902e 0x1a1434b811b0cd5 0x1a8c5d880d68237) (w 0x10f451f8bc88eab 0x46a3d5c41d0ada 0x14fc3d587551762 0x2f7c18089e30a5e))) (q (q (w 0x1bac15282a7127a 0x2e3225bc4b70db2 0x24fc52346d9888a 0x6a40ed46eb83c6) (w 0x1adc39086ae8353 0x1bac17e47558d66 0x1abc38b82890a5e 0x19443d787550d6e)) (q (w 0x1bae35986610cc6 0x1bac3aacbe70d6d 0x1ddc17e46eb8262 0x1eae5f286b68eef) (w 0x4fa40bc2070605 0x12dc3b7823d847a 0x8f2375c6eb17be 0x2bd4356423d97be))))))) (q (q (q (q (q (q (w 0x21b613f86a690bf 0x2bd41a085df10d1 0x177e35886ad0f46 0x10e41bb87f309ed) (w 0x18643d785df081a 0x1ccc33086630bca 0x2854095847910da 0x1abc35b84b70dd6)) (q (w 0xd041be836e8bbf 0x1ac433586ad15ea 0x1a9c39985f10bca 0x4cc2ef8611142a) (w 0x2854227827f0256 0x12dc38684b70dd6 0x28412c436f8d66 0x14cc11382e9052e))) (q (q (w 0x29bc2538355118a 0x1e8c0f381ed0316 0x1ad435886850cd6 0x13ac4f48bad0d2e) (w 0x4cc098812b0d46 0x1abc35b87e910ce 0x15cc32f876d0d4e 0x3b44fa89848143)) (q (w 0x1a9c34b86ad0fca 0x197c2f287e90d62 0x284308812b0e66 0x17a4433844f0256) (w 0x1f2c13f86a306de 0x2861b78b2306de 0xbfc56b82a51785 0x1bba0f3cbdf0602)))) (q (q (q (w 0x21d42bb863711c6 0x2eba0f6c12b0142 0x7b409980a110ea 0x13441383e083db) (w 0x18441ff83fd08d2 0x10ea12cc3a5081a 0x26645d7427f883a 0x79c5ef8779027e)) (q (w 0xa5e050887503da 0x1d62174c1ef16b1 0x2b64356837d0682 0x62c4f486b30cd6) (w 0x15dc35382590d62 0x7b40f386a30bd2 0x96614b80a110ea 0x10f418085bd0ad9))) (q (q (w 0xba412c4297883a 0x21d40f68bdf052e 0x223405088c70142 0x24442540a18142) (w 0x74416c41ed819e 0x9dc5af42598502 0x966554825885d3 0x7221b7c0c90efd)) (q (w 0x1da440943e193d6 0x26c48744b78482 0x65c5c045df850e 0xa7434245e985ba) (w 0x1b3c16d46378e26 0x73c22c83748dd7 0x1c3611f82da8ddf 0x24e23acc47d0645))))) (q (q (q (q (w 0xe5c48847698486 0x1f2e32b86b08eff 0x212e12188070a59 0xd32436ca9f0349) (w 0xa743dc489b86be 0x238e43386e091ab 0x270a488c97f0dd5 0xef42b54807900e)) (q (w 0x24241d888331273 0x24fe025872e927b 0x1ac24e1c09714f5 0x11144c849e3930a) (w 0xe461cd839093df 0x29421c6c2230719 0xe6e211830d10c6 0xf6c1ef839f0636))) (q (q (w 0x288621181050196 0xa5a213c4270d59 0xe7c47542978256 0x23ae211885907be) (w 0x109a31bc6370d65 0x10341ff4a219442 0x184252ac3a50846 0x20ac0048a5501ee)) (q (w 0xe9451084230ed2 0xd2420683fc8c23 0x113c51089510012 0x41421183a50c22) (w 0x1da6249885c8c23 0x14b2308c611084d 0x22121c2430752 0x414211836f1442)))) (q (q (q (w 0x4f426c4a55884e 0x1034211856d09b6 0x108c21c890709b3 0x16253ac40d120f) (w 0x4d4056813f01ee 0x1c0f4891f10ba 0x9340ca813480b3 0x151454780fd01ee)) (q (w 0x22dc3ff8497068e 0x10ec51f80590666 0x31c53a89491112 0x295420680070846) (w 0xf7a0f4c611020a 0x10340f488890eb2 0x7a60828a210846 0x93624a80310671))) (q (q (w 0xde23acc34707f9 0xccc02c813517b6 0x31c21c843b147e 0x2b442678807061a) (w 0xe7c07b804b1256 0x103447283fd151e 0x18442288a210846 0x41452a81e90692)) (q (w 0x3f42004059884e 0x103419840f7868e 0x22bc40741e9884e 0xe140828423084e) (w 0x20ca02cc05903d2 0x108c44643478eb2 0xd241fe437980b2 0x15c446646119066)))))) (q (q (q (q (q (w 0x28fc33581f506ee 0xdbc0048347073e 0x1acc51081e910ea 0x109c46386a306f2) (w 0x1d6602c8423020a 0x3f426c89330bd1 0x1db439c86a701ee 0x27a40fa87590c76)) (q (w 0xd1c1cf8a3f0cd6 0x28840f4836f0012 0x21d435883790d66 0x41421388c70d46) (w 0x2202cc0590846 0xffc1fe804d06de 0x4142118059074a 0x109c2068a21084e))) (q (q (w 0x294a07bc6a500b3 0x208a0f4c423113e 0x1ce42d8863d12ae 0x8b433589e903ea) (w 0x139c4d7434781ee 0xe6e183839a86f3 0x11f456580b11741 0x19142e4839b061a)) (q (w 0xde435784450a3a 0x8b448383470d46 0x1ac407b86b50846 0x203c3598a3f071e) (w 0xcc408281e9073e 0x15b450e82d8868f 0x241c491824b0736 0xe9c02c83470d4e)))) (q (q (q (w 0x4140f4839f101e 0x184445841e98662 0x21641ed834787fe 0x108c1bf880f073e) (w 0x102c1a34379820a 0x414211885907b6 0x5340c1892a868f 0x536211835d10c6)) (q (w 0xa4c148837b0d09 0x14cc59a437b81ee 0x14740b681f908f2 0x18f427d84f70a36) (w 0x2bac2e285c10f5e 0xdec25f847d0162 0x15c435b856d12c2 0x41421d849d06ee))) (q (q (w 0x8b451f866b0846 0x5320fcc6b501ee 0x53621188630e4a 0xa24575852f0f75) (w 0xccc56580b10ab6 0x7e40a6830d08fa 0x3dc35a8423045a 0xe7c1c783790d66)) (q (w 0x4140f48331068e 0x16bc4d4856c829b 0x27a40fa814b039a 0x1cac51386a30d5e) (w 0xccc196897b0032 0x2804004830d11d6 0x19ac0a686a711ca 0x1acc1d3839f147e))))) (q (q (q (q (w 0xddc0f48379068e 0x4142b884230662 0x24451e401981ee 0x16421183ff07b6) (w 0x6600c842680b3 0x2ae402c88f707b5 0xe941ff83fd009a 0x6608284230032)) (q (w 0x109a02cc6bd0d55 0x4cc4f440198032 0x66206801881ef 0x1692082cab30979) (w 0x64213414d81b2 0x7a618588a08033 0x14a20fcc1ff1131 0xcc62af88250ffa))) (q (q (w 0xd1e33789ed0d8d 0xf621bcc5030add 0x1dcc0f4437b865a 0x102e42182fe8737) (w 0x37c0728261015d 0x109e26486088847 0x1afa26cc0190b25 0xd7c1a545038d2a)) (q (w 0x15c600c88348697 0x1ab22c9c9e90d45 0x6439945af8f96 0x261400c864c8b83) (w 0x640a589f08b8b 0x2d2c1b286588c23 0xe1c21f435f86be 0x18ee216887486cb)))) (q (q (q (w 0x180a326c3a9048d 0x2a141f546038126 0x14a4159864c8cb3 0x1936443855f0a4e) (w 0x1c9615c88011469 0x1a8a395c4e50d45 0xadc40b4733969a 0x195c4bb869e8eb3)) (q (w 0x6432f87890032 0x1ab457a89e28f77 0x197c3fec7890f97 0x201e20e84070032) (w 0x1b8a40bc38710a1 0x3123cac7951606 0x1e3c40340c58636 0x26c4049852c8637))) (q (q (w 0x6432c480787b6 0xbd414e85fa8cb3 0x1a5c35b82e7106a 0xfb41c783db0d52) (w 0x197c2b987890bba 0x101c00c8af5078e 0x17ee216841d0f1e 0x219c50a87330ded)) (q (w 0x107434d82e7085a 0xc6c2fd86dd0032 0x17ee47788ce8637 0x1d7a2ccc0cb0b31) (w 0x2bd441647338eae 0xcb41ec838f106b 0x464203875f087e 0x214620e80190636)))))))) (q (q (q (q (q (q (q (w 0x19da399c7330f29 0x10fc34d8a3f023e 0x214436e8415083a 0xc6e18d81190e66) (w 0x132426e85fb0619 0x1cce0f982f28bf7 0xcc218dc42d0635 0x10fc0a6852904f2)) (q (w 0x121c19989d1089e 0x14ec2ad85a50ebe 0x2292428c31b0663 0x1acc30582e70afa) (w 0x2bd41f686970d52 0x10fc08c86ad0032 0x101c3af848d0666 0x1694144853b0ab6))) (q (q (w 0x21d4201841d071e 0xc6c29d855b10a2 0xf54301874a8637 0xc6e216831a87ab) (w 0x1644358818b05a9 0x2bd41f686038c16 0x88c1c786ad0032 0x223422785290a4e)) (q (w 0x21462038b230d46 0xf6c29580c1048d 0x189e0c586268183 0x221e38485790e09) (w 0x226637d85790ded 0x14ac06080930199 0x1ab2060c3db10b2 0x15e435b47bb8f76)))) (q (q (q (w 0x1acc060838f0f76 0x113a060cba9058e 0xc1c29387bb9126 0x230c126489f8612) (w 0xa9402884370266 0x15a45178301054e 0xd04303875113ae 0x6418384070cb2)) (q (w 0x110c31386a280a3 0x142126c5291016 0x62c4b886a3118e 0x934111800905aa) (w 0x2bd432c860b0b22 0x221c44f838f1132 0x2844a885990aee 0x21443af81030182))) (q (q (w 0xb1c18d834b080e 0x1aba028c41d0032 0x62c1a086270dde 0x181c3b687510d62) (w 0x27a457a83ed0c16 0x3061c786ad0032 0x2234099844f100e 0x1a8c203875f0eae)) (q (w 0x936163831b1646 0x84c28880c10805 0x203c3ab8133027e 0x9344468a990ebe) (w 0xc6c2038b230d46 0x1442a085650a7e 0x9363dd88068183 0xa9e35680191069))))) (q (q (q (q (w 0xd2e35b85790d65 0xb1c126838f054e 0xd2c050424d860e 0x101c060875f049a) (w 0x64028853f0636 0x24c2954051883a 0x4c406b8a3d0a5e 0xcb421f81190266)) (q (w 0x3061ed83d91126 0x239c1ef801f1375 0x7e271844d0632 0xa9a126c13306c9) (w 0x1d7c1a580c1071e 0x1a8c2038419082a 0xc6c0288867142a 0xa9e43486ae8183))) (q (q (w 0xd2a060c41d0181 0x14406080a110ce 0x4fa028c0190636 0x3064cb876f025a) (w 0x2c121b2c5650a55 0x10b40284659824e 0xf641ea83dc80a3 0x121c231830d0776)) (q (w 0x252c4a2844f06d6 0x209432682b3027e 0x14429d85a50ab6 0x1b8a028c2c70636) (w 0x6432d431b8d42 0x1a1408e869686d7 0x14435343d58d52 0xf761dd885480a3)))) (q (q (q (w 0x118e33c814b0cdd 0x28f2326c23b140d 0x642da465b961a 0x1a862168b228b6b) (w 0x193616e864d05b5 0x21ea0afc15f1319 0xe3c45346ef871e 0x1eee00c83db07be)) (q (w 0x202e0b080cb1025 0x1cbc44e804b162d 0x20d60f189f68097 0x2e3a408c2911021) (w 0x6433088518b16 0x2266259872e90f7 0x227e1dd83c11615 0x1bfe37f814b0d8d))) (q (q (w 0x19821afc4dd06bd 0xe3443d46618032 0x1a8c203844f0b5e 0x1aa435b82910d42) (w 0xe36352878f153a 0x224c1c787950b5d 0xe3420a8419080e 0x2c4476487b885a)) (q (w 0x15cc1ed852d0b92 0x642038657071e 0x113c21682910d62 0x22863ca86b70d52) (w 0x14b22bdc0190af5 0x228435648a78cb6 0xe36352887b071a 0xc3243dc1831321)))))) (q (q (q (q (q (w 0x10b420c88c7003e 0x17ea00fc44d11ae 0x17ee20a8419085a 0x1abc0a584791021) (w 0x1adc14887310bb2 0x285435187950d66 0xe3400f85fb085a 0xdf403185b89023)) (q (w 0x228637186730cfa 0x204635288110d51 0x22be34b811f0cd5 0x1054216843f147e) (w 0x52c45048c38232 0x11e421f8a3f0d7e 0x230c36f86e70dc6 0x105435188110232))) (q (q (w 0x285400f85fb0f2a 0xbe21c6c38d085a 0x10741c645fb906a 0x6745bf8008871b) (w 0xea429182d905b6 0x28bc4b88a228f2b 0x148c5bf82da9023 0x11c241ac811019a)) (q (w 0x58c4b883330a3e 0x3145ec8301087e 0xf7c1d488350262 0xc64463888d1126) (w 0x1eea062c3070612 0xce435883d70682 0x140409f82fd02fa 0x15dc2b4894709fe)))) (q (q (q (w 0x113c453844f15fa 0xea45db85230d5a 0x1a8c09889e9114e 0xc24350880f0eae) (w 0x58e062844f049a 0x5f64088795114d 0x13a40be81310f2d 0x3142278afd02c6)) (q (w 0x1442bb84070ebe 0x12a447440c5871a 0x6441641638966 0x11e454085b882fb) (w 0x1abc3598ad90296 0x2034352834b0d6e 0x15dc0b18afd10ce 0xf5e50a86a313d2))) (q (q (w 0x2f240cc8ab30975 0x4c45ec83010442 0x7c3af824d07ae 0x3140b18867142a) (w 0x1074028838d0aee 0x58e53286b0818b 0xb644fb823b0ee9 0x10b4062438d833e)) (q (w 0xf5e0bb85a4818b 0xcc621683310189 0x3342578b7f05bd 0x149421f814d128a) (w 0x100c19989d10752 0x14ec028875f0ab6 0x31419889e5003e 0x3344e8401f885a))))) (q (q (q (q (w 0x2694216875f16fe 0xacc15d8a4305ba 0x15a42d2855b104a 0x31429d8051003e) (w 0x16644c1401f883a 0x90c3af889d0e5e 0x31c1628a2e818b 0x11ac1ef851f121a)) (q (w 0x28b43af83191126 0x227c20c80c5089e 0x536028801f0aee 0x24121c93f1139) (w 0x10b40a642c59016 0x31444c85ba829b 0x10b400f8051029a 0x11a44138baa829b))) (q (q (w 0x15dc3fc80c5089e 0x7c121824105b2 0x2f2a062c42d00a2 0x67c2bb886710ea) (w 0x314216824105b2 0x31600f814d00a2 0x14ec58583a90589 0x218449885a4829b)) (q (w 0x1444ef814d089e 0x29b200fc01f018a 0x14600f885507ba 0xf32062c3e9050d) (w 0x641f7414d8032 0xc6600c83ec858b 0xf42198c01907d5 0x641e943cd8032)))) (q (q (q (w 0xf3e00c83ce87a3 0xdc21e9c01907e1 0x641b943718032 0xdd600c837486e7) (w 0x215a1eec0190e69 0x6438d43e98032 0xfb600c857287d7 0x198a1f7c0190cbd)) (q (w 0x6442943f18032 0xd4e00c835288d3 0x682254c01912ed 0x6449641a18032) (w 0x12ee00c8a0a8967 0x173227fc01915f1 0x643fa451f8032 0x15ce00c89c88a4b))) (q (q (w 0x20822e6c0190ed5 0x64424465f8032 0x1c6e00c8b4c8cc7 0x1c8239ac0191659) (w 0x645e947218032 0x28600c80a08ed7 0x1c9a3bac01916cd 0x1dcc02840198032)) (q (w 0x18c0ee86a280a3 0x17f41e6472780c2 0x16602c86a48f2b 0x170a3cbc75106e9) (w 0x203c22045c38296 0x1fe610a85928feb 0x156a410cb2b0d69 0x20b629d882794b6))))))) (q (q (q (q (q (q (w 0xf440a5896b0bfd 0x20d635789fd0d4a 0x2082424c12b0d71 0x59a416c6b5105a) (w 0x1094376401b8036 0x10a437441678682 0x2a4c06744258de6 0x2aa414181951582)) (q (w 0x214e1548a9115c2 0x215e17e82b3124d 0x215c0c9884305f9 0xafc0bb8a1a90af) (w 0x224e13185050a86 0xbd414481e3008d 0x157a023c2f715fe 0xdba17bc2a30756))) (q (q (w 0x1c067436f885e 0x5ac0e443ab8006 0x20e626f88389133 0x20e243cc54310f1) (w 0x131241cc8830376 0x22640a744c58316 0xa2c17182f29133 0x6140c48585026e)) (q (w 0x7340e581430292 0x37a09bc5dd0eda 0x175a44fc43b021e 0x2022450c2f309b2) (w 0x1f82404c4bf09b2 0x11a23f0c4e5033e 0x4bc22048a78316 0xd8e1b1834c9187)))) (q (q (q (w 0x15d426883f51695 0x1da63b4875e87eb 0x11d2466c3f91255 0xe5c0be447582ba) (w 0xa86150828282fb 0x15d430484190ad9 0x283c1e848cf8856 0x15d42c585f904ea)) (q (w 0x156c449856091cb 0x224e2ba848f10ba 0xf3a3a3cb510e8d 0x1aca473c6050bf2) (w 0xf42474c6a90afa 0x110c18785170c92 0x5cc2ba887108e6 0x298c35b46498ac2))) (q (q (w 0x224e5c4889290e3 0x248c09f48eb827e 0x10c44f0875e91db 0x23b2477c5750ada) (w 0x23ac4498545104e 0x1aa43c688ef09aa 0x1e36354857d0d66 0xc62449c1cd0d45)) (q (w 0x23ae16d878901d2 0x249a2b7c4d50add 0x2e435f48ed942e 0x1a1c281468b8d16) (w 0xec620683b08a07 0x10ea343c4191211 0x23de20e88ef8252 0x156a483c8c11389))))) (q (q (q (q (w 0x1d5c5a3491f8806 0xeb653683ac925b 0x203c44149318a86 0x1d7c21b890a927f) (w 0x103400f4947881a 0x144427087f892a3 0x1d7c26a848d13c2 0x152c474843710e2)) (q (w 0x150c2b747f98f1e 0xdfc2a58871061a 0x1e343fc8439070a 0x1ac21bfc8e90f1e) (w 0x1e1c21d456f928e 0x13ac3c6837f087e 0x2594288437f91d2 0x10e445c8a5e8f0f))) (q (q (w 0x1e3c474878d081a 0x1e3c40d88e88ff3 0x11141cb86269037 0x249c35786ab0d4e) (w 0x158406c82af0f76 0x6d410281350d46 0x20e4203841d042a 0xe143ab8a5f0f0e)) (q (w 0xdfc3c68309091a 0x4f43c7882d0a26 0x10e206cc34111d2 0x23a43c6875f14ae) (w 0x150c52f40d981b2 0x144c2b742158ace 0x364496878f105a 0x135410a878d11d2)))) (q (q (q (w 0x366474878f0f1a 0x298a1bfc879127d 0x366474878f01b2 0x209c2a283790871) (w 0x1e34474878f0a8a 0x249c31086d086f3 0x4d414482af0d82 0x86c0da87910d46)) (q (w 0x27843c386f509c2 0x1d7c21b8947091a 0x144c2a584eb083a 0x1bcc3c6892d105a) (w 0xde409f84d506fe 0x364474878f1036 0x4fc26a82150ff2 0x23a43c7881b06f2))) (q (q (w 0x136447a40d98f1a 0x8561cb83d0826b 0x182210dc4c914a1 0x27e21aec4b506ba) (w 0x15b21bcc4e1040a 0x19821afc4d506be 0x1aa21bfc5190c7e 0x1ebc1f844b5826a)) (q (w 0x182609983008adf 0x199a310c1330605 0x10ac46984150aca 0x222313c44d085a) (w 0x226a3c3c75f005a 0x2d2c48c88ff009a 0x3cc590404d8aea 0x188610b86208f1b)))))) (q (q (q (q (q (w 0x1e3e1208acd16f5 0x1c1435d814107c1 0x79c54689911026 0x10cc20e81830326) (w 0x2a842b6894505b2 0x90416d842b0ef6 0x181c3ef860b0eda 0x101c4f1460b8886)) (q (w 0x3a43058aa10ada 0x4d2305c24105b6 0x270c59046bb83e6 0x90416d8adb0c16) (w 0x15ca305c42d0856 0x36435187918cfa 0x6dc03782a900fa 0x10c42198183036a))) (q (q (w 0x15b44d28aed1406 0xa0c00380051542 0xb6c04882870282 0x2a84563856c80fb) (w 0x182c215807d0ef6 0x4ac3b0407d85b6 0x253c0f347bb883a 0xd2c06b86a283cf)) (q (w 0x16ac13b82e914fa 0x15b429781bb05fa 0x46421981330ad6 0x114c2ba879b03ce) (w 0x16ba0f3c07d0c16 0xfbc1cb863d16de 0x9de06c86ab0d6a 0x2614376817d0e0d)))) (q (q (q (w 0x1fe6111827685d3 0x182c03e842b085a 0xdc203ec13d15b6 0x271c1f7416782ce) (w 0x2b6a40dc3970c17 0x10ac413c1e704ee 0x20e609c813d085a 0x249a43cc2a5155d)) (q (w 0x24640cf8639071a 0xbf21c6c56b0aea 0x96629b887904b2 0xdaa43cc12b17bd) (w 0x1d441f848b981b2 0x229645283ec91a7 0x9e035802700fd 0x10ea401c80307e1))) (q (q (w 0x1702474c757083e 0xadc09148f581b2 0x121426f850e927f 0x2be1e180ae92af) (w 0x87e09d813d043d 0x25960c9820113ed 0xfc24b5c2b305f9 0xfec1d749778fbe)) (q (w 0xb6c296888b0132 0x1641ee43fb8476 0x77400d81da92f7 0x26e04d824a8037) (w 0x1d7a35dc57d0d75 0x260e5aa8817902e 0x6d40dd894511d9 0x9bc2e483ec931b))))) (q (q (q (q (w 0x8ce1298232932f 0x94e0cf84e50bf5 0x2412272c0d909b1 0x2da42af85430f0e) (w 0x14541e945fb825e 0x4cc21d47879322 0x26be558813e9353 0x26ee09e8545145d)) (q (w 0x183e29784bf0c1d 0x286a4e3c6390ad1 0x120e3af84150906 0x1182474c12511d1) (w 0xa4c1f5446184d6 0xbfc4ac880c9393 0x14aa424c12b1092 0x4ec11d864d1472))) (q (q (w 0xd04401495592aa 0x14b44e189749007 0xe0c288495985b6 0xfdc04c83ae8707) (w 0xa3c4cb43bb8776 0xd1e1a386be92eb 0x1ac435a83970c25 0x234c2f146138d5a)) (q (w 0x175c327883c8bc7 0xbfc0bb87be907b 0xce43af49978602 0xb9c45c49d1886e) (w 0x170208fc2eb023e 0x3623cac3130f2a 0x25e44a548b985fe 0x2ecc17e497989a2)))) (q (q (q (w 0x10b4028888893af 0x277e1f383ea80a3 0xb824f0c1e30269 0xb860ce8a19008a) (w 0x111433086190ff5 0x3641f747fb8626 0x25de4bb84a693e3 0x73225ac0d90969)) (q (w 0x281e0a08a018b6a 0x11a2505cb2f027d 0x7cc0e44469845a 0x1db456c81ca8393) (w 0x96614f8258941f 0x2e41e6858f15d5 0xf402f429f87ce 0xac2c7c07f0102))) (q (q (w 0x15ac31c89269433 0x1d7c01680e69443 0x11445124a35825e 0x67c104806911f6) (w 0x11416e4a398fc2 0xdfe222837e94ab 0x1ad44f8863d14d1 0x1144414882694af)) (q (w 0x124c2468487027e 0x904111842b0ac2 0x15d436780cb046a 0x2a6c41c482784f2) (w 0x1fec35848299232 0x36435a86ab0d5e 0x20e640082fc8ff7 0x21ce22988730ff5)))))))))) (q (q (q (q (q (q (w 0x21cc2af85431299 0x1d7c414813f1072 0x15d406582350446 0x2f52439c24104f2) (w 0x2814359494d8cfa 0x209c43986ce940b 0x15dc27387fa904f 0x12ac26d48738482)) (q (w 0x15b41fe83610376 0x296e13c82fc87fb 0x208c20687ed07f9 0x214c413823f0aee) (w 0x1b3c06180cb0482 0x20ec31a40c394b6 0x253c09580c30202 0x9e411a823f14b6))) (q (q (w 0xff620f88ee8187 0x22da31ac3130429 0x121c09f875f13b2 0x27623f6cb490912) (w 0x1fb43fd483b8832 0x32c13e82350482 0x1b3c06182790042 0x226c0cc892a90a7)) (q (w 0x10e409f840d0aca 0x25241868acb0926 0x2492477c55f0ac2 0x23be47789d98832) (w 0x296e06c867d1409 0x23ba2b7c56f09f9 0x8d4120885310ea 0x1fea429c279104e)))) (q (q (q (w 0x9e4065824116f2 0x214c43386cf0186 0x22ec28c40c3904e 0x18f435a84cd0f46) (w 0x4fc0cb89cf13e2 0x2de424784510d5e 0x30c11a82230ac2 0x1a7a065c24104f2)) (q (w 0x3f4488448f93ba 0xeca266c0c30006 0x231c20146cf877a 0x10b42af85610d9e) (w 0x33c13c8241099a 0x1a8c11f80c30006 0x1dde3bb86a2899b 0x21ca413c279046a))) (q (q (w 0x285426680c704f2 0x1a8c061827d0b12 0x68c46644cd904e 0x209e0cb81be8b13) (w 0x45408981250159 0x2b607a82dd0082 0x33c499879b0ff5 0x290c50e83671112)) (q (w 0x9e400182410346 0x8d4061856d0196 0x13e435940f5847e 0x36423b84d90c66) (w 0x17ec3cd85610cfa 0x10b44208864822b 0x3f43678115019e 0x12fc05680f505ba))))) (q (q (q (q (w 0x9042b5856d0a86 0x30c0018235047e 0x2b606584cd04f2 0x4fc2bb81e700f9) (w 0x121c249858909d2 0x1d7c2af85610aca 0x8d412080ad083a 0x70413c80cb0186)) (q (w 0x1f4416e40ad899a 0x32e54c813e8187 0x2207ac2591629 0x236c00f41159526) (w 0xfcc33341e78aea 0xa8211fc81f0a4e 0xf5c2aa4237846e 0x1cc4359425982e2))) (q (q (w 0xdf41b942a18bba 0x13363de813e87e7 0xabc2b0481f82e6 0x4cc105830290a7) (w 0x4fc0a881a890cb 0x22ee29d897090e7 0x29da466c12b129d 0x8442d548db8266)) (q (w 0x24464df86b091df 0x180e57a86030589 0x27765ef84331499 0x154405680f50501) (w 0x125a07ac2a90a6e 0x2b4142446788ce 0x65615481950aa3 0x22744ac83f7003d)))) (q (q (q (w 0x222c41584d50ada 0x11ac25b49598482 0xa1c44e89c30f86 0x299612080051526) (w 0x1b92150c2a10d51 0x36437086df06fe 0x29a62ba83b086ff 0x286a536c13d124d)) (q (w 0x103452f4a7596a2 0x287453684da94ef 0xc242a18b38943b 0x15462a8828094f7) (w 0x7c438283830cf5 0x10ac4c1438383e6 0x55c1568550950b 0x2a362068438950f))) (q (q (w 0x1aa2548c2631019 0xc2c48a48af915e 0x21f6217887c922b 0x362551c53b0a4d) (w 0x79c11f4aad8a0a 0x8fe209890883cf 0x4520afc4e702bd 0x10ac54641158486)) (q (w 0x1361fa804c8827 0x120a1fac42d087d 0xa4c14f448389be 0x16362be858c853f) (w 0x11a00cc5790031 0x10b453b40478afa 0x6be0d784c48afb 0xe0a262c8f30b11)))))) (q (q (q (q (w 0x1224324438383c6 0x35e1a580d68b13 0x109a2bcc5790e41 0x4bc482442789ba) (w 0xec621583b08c93 0x24c2390c42b1351 0xf942f349058a76 0xc3c1e843e587c6)) (q (w 0x52c23c85809263 0x15ac1dd852a8b03 0x10345bf49a985b6 0x1f6e3ed86a494ef) (w 0x27a2546c42b14bd 0x4ac21d4aaf849a 0x24f6206893c9567 0x20cc49e839f0af9))) (q (q (w 0x25621cfc23f081a 0x20ce54f8ac3089e 0x21fc1cf81e91519 0x10ac050840d0696) (w 0xe7e49c8a5e83d3 0x1e243f4878705a9 0xdc42f985eb0b22 0x17ae1a080630316)) (q (w 0x13843d48a7310e5 0x155c2f54787841a 0x11644c845578d6a 0x1d443ef81cf06ea) (w 0x88c16a85d10eca 0x18c0c585570a5a 0xb1c07687870d46 0x7a435683410d5e)))) (w 0x1166446849d089e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(12,544997684231667760),(13,71939572589096243238879400),(15,133605495619799),(17,71939646596776408078729384),(19,62870636662092568835793031),(25,72846562074686396581355654),(33,111611974123661),(35,96722588789153246367678496),(36,1071985919098216587),(37,1094477526070435974),(38,1058468520529371309),(39,15906463915),(40,126458267304136),(42,15717511525130361974661126),(44,117659959230487),(45,53199119357155448965939336),(60,4868293345967603203088656224075916),(62,72544183257512529123270829),(67,126033542186047456325828627),(68,64079857652130375701569672),(77,1089987120515678387),(80,1117014766332076160),(86,1121499123834839191),(87,995394484165582994),(95,100615582834826),(96,869290946088607889),(97,8781708649255543324811),(98,7932924208295196278922),(101,1085473625350766764),(107,614090803520912394322824257568),(108,1572993),(113,16309379303),(119,1824007880823758854),(122,1121502422638190767),(123,106113676992527),(127,102265051635847),(129,119859250954395),(130,71939757254718454488187036),(135,121508115734677),(138,1094477526070386822),(141,85772108693537),(143,292766414593564689),(145,106115221397657),(150,106114214731921),(154,576496490189815840),(155,8782600290678451883182326737420302),(162,31131758528153741401669642),(166,1540279456911474758),(167,6125540256393235927987932551790632),(169,71937986160098704962502801),(175,1040428282691068039),(177,15705260107),(178,599232499111769452597506064552),(179,100953940049993600305070094),(190,4722884447410435317786),(199,32038452888361113923944458),(202,1121502422638190758),(205,1121524415823773900),(208,4722884455657577693222),(210,8892389113697733558444),(212,71939720181063231424790694),(215,13429720619805338624043),(228,11142342363015744405542),(240,8670811983992216232071),(243,1099011914909606109),(244,136354140266679),(246,7896048732895475589254),(247,869295344739156113),(252,13577380161132188672017),(266,12618090910408099020822),(269,16175161544),(271,1080969475833340078),(277,11437247068317056942099),(281,34456636623030742931537938),(283,1094475326912929942),(286,869295345141907616),(287,16175030477),(289,133603213631627),(294,122059281146001),(297,792352656434416219274722344992),(299,13208337187767973240879),(300,75262495288569034909819049),(315,73148646144813940536467506),(317,574474002033427431032815558830),(319,14899478685),(331,128657760198813),(335,36574249186331140179812377),(336,15975961337299915366432),(339,13208904651218371756102),(346,136905506594969),(354,1558296054712582170),(358,7505387856700126030729720984199195),(368,6899915547366716153995),(372,856727655831609902486510067738),(379,136901480063142),(386,1085497268072095913),(396,1558296054712647706),(397,8855301932278463569979),(399,136905507037415),(408,1558296054712647754),(418,131955691233424),(419,111230030706492458335535158),(421,16644964481),(423,8634076146023963771018),(425,183624683593798),(427,864770297587687439),(430,8781713157805590659281),(431,132506923409581),(433,119860391682186),(434,1094505016411701426),(436,435806883542358030672054009992),(437,576496490458251296),(438,130302598029450),(439,120410953146515),(440,183623811153934),(441,183623811121166),(442,183623408467982),(444,132503701938349),(445,999917328870809801),(447,73148646198845036336513074),(449,584378429263391017159820189743),(454,71032620141114371918446767),(456,34759827421229969580310534),(461,8966171584196136050888),(463,132506051117267),(465,133605830877365),(469,117657945956491),(470,73148498588877949735952584),(472,8929278094399113953484),(474,1040432130981970062),(475,112443752355270242096021554),(477,121510397894811),(479,132507124498605),(486,1540279456911376406),(487,1540279456911474710),(488,1540278906820018198),(489,1558295504352788506),(490,105563586494497),(491,136905506562217),(494,576491542320398358),(496,11142698173774585741350),(498,1837517582073692185),(500,4722911466257004249113),(501,576527280542253112),(502,3539072),(503,3408000),(504,3473536),(505,1504264402646474766),(506,14430109856),(508,995407130629849244),(509,8966135555948537143477),(510,122059213742225),(513,1049465171914449106),(514,1117027414004564148),(517,136902151078048),(520,16309248213),(521,1794256),(525,122059549286545),(527,14832697501),(528,13758734493),(529,64078972100324597892792456),(530,100953792421997815033102350),(531,1085496717980942540),(532,1504258906229702670),(556,337600155482183665450022036395293610844177),(560,59822521210098784730594229708680224808),(561,8486322008206566809616),(563,1080992017096958119),(564,4722884429266077171738),(566,8781695141208057888977),(570,8781690634857772146863),(574,999917328803635350),(576,1121528813870129335),(577,132506655105200),(583,916146356987535491015058538524),(587,1080992019110232231),(596,12765561280206010277917),(601,576524531696156754),(602,105556874756128),(603,73450729886136376067539078),(605,4722659249284238802973),(610,8929287110394931273867),(614,842274846687953050),(619,9187564047073665196177),(620,3383424),(626,3383488),(639,100953939833753197487767566),(641,1116998272919207993),(642,16712081601),(645,1121528814205984944),(655,576493741612089370),(658,4722848401019082522671),(667,106115221545133),(668,1666466566462398514),(670,133603213615258),(680,1121499123901980838),(682,8929061902373466046630),(686,136905507012792),(695,576522881690370096),(696,9150404786065225777184),(697,576487143736950822),(700,544997684231733304),(701,544971292731113504),(702,132505849749716),(703,213856219643910),(704,316949224232528772159135670297),(705,224853617901608),(706,222652312666118),(707,213308745809960),(708,5050891987011265746743143816642582),(709,3449143),(710,34155991687204313848217632),(711,515044718053547161499015979144),(712,3547451),(713,11678121999),(714,3514641),(715,869295345477451936),(716,999917328266616967),(718,220455571390504),(719,3187043),(720,13208337187768711438383),(721,164380478373928),(722,16712097976),(723,218258695880776),(724,136355885244595),(725,136902151168176),(726,164378196393990),(727,1053962168162811986),(730,2482304),(732,316946806048744545341571121166),(733,1949911),(734,130307833077937),(735,3383607),(736,3506304),(737,31131869222130632009891854),(738,576519582350270490),(740,3547447),(741,3383611),(742,4722830383871055749134),(745,13208332681418425950255),(746,2332704912893443004169322554933270),(750,3547457),(751,8929174493463661822102),(752,3099395317538511470598),(753,4722848424660730306640),(754,3514715),(755,224306009833544),(756,842273746907775115),(759,576519582283071502),(760,3514703),(762,549700994229237783826609078406),(764,3449175),(765,1121497472755245201),(766,3514711),(768,3383643),(769,579403089887133717005141950511),(772,12953452689),(773,576524531696025650),(775,7627097208897392872371151748735037),(776,4722830383870988599310),(777,12766236898774324273178),(780,3449191),(781,3481959),(782,34760565385583354886971479),(784,106115221495953),(786,2973999),(787,1094503917571268829),(788,2974031),(792,96718788228419618752167965),(794,12618090917005437362198),(795,594257162502703872842423197728),(796,134702725243050),(797,15772475607),(798,3416435),(799,3449203),(804,1121531012154859665),(806,1094477525533655194),(808,3449209),(809,999917328870367379),(810,8486331036855090684078),(811,576519582350270546),(812,106114617417873),(813,8191322758107861770392),(814,106114751733806),(815,31133049948863736691679246),(816,3440768),(817,576493741612023834),(818,4722884453457749278807),(819,9003105606939157643476),(820,8670811988390934077609),(822,864786795631353905),(830,1080969473349263407),(835,1974477),(836,8486484144393913065499),(837,7084369463005371957271),(839,12322934004626560786446),(842,1116998270905163831),(848,16174997679),(860,132504104575136),(861,508942495779250208),(862,83568722632727),(869,9150620988537844391975),(871,1103514964244193426),(876,108203325485551235583762519),(877,1035945574924869696),(885,842273745968119942),(887,118207566995527),(888,132504104591520),(894,1794208),(895,8855473083357954695207),(902,102816619380883),(903,1094495120404390089),(904,13208413754460270542886),(905,299615645461891771489036132384),(906,8117342099539577962640),(907,13872496542763753201752),(908,11437765008663691845682),(909,508942496047685664),(910,132505177284623),(911,100617260703894),(912,120960977477777),(913,74962256325246109491986630),(914,136902151053472),(915,1071953479746068495),(916,4021867631414115401768),(917,16040943662),(918,11142297321521979711530),(919,133603213631658),(920,11806425149669892284448),(921,96718788444595699669467183),(922,4722884429816101527578),(923,129204092354606),(924,11142315338119512449038),(925,11142671185715952746510),(926,1094477525801844870),(927,11437526296992653131814),(928,126457864577158),(929,9003105606937009922230),(930,16375980203),(931,1085496717041303721),(932,14698152093),(933,136905506832562),(934,869289297358094489),(935,720660062952030265),(936,3481935),(937,1085473625350701216),(938,136353804386393),(939,132506050961568),(940,869290946692645017),(941,3416379),(942,3099395317540793450536),(943,1810632),(944,120959232483488),(945,106115288629401),(946,3481903),(947,132504104632497),(948,136904030216361),(949,576522881690099729),(950,3547439),(951,106114617548960),(952,1040432131183337622),(953,14832853192),(954,4722659247634904252433),(955,106115221585966),(956,8929264569304701395113),(957,12550815883),(958,842269349062525062),(959,111829881547431942942285874),(960,106115154313262),(961,132504104665263),(962,136905506963634),(964,3416411),(965,2842967),(966,601707171445247329423250923675),(967,8965959894120512315530),(968,72542633375190773190180902),(969,16712098024),(970,576517383058546710),(971,233651187531790),(972,12953518233),(973,12953510041),(974,15772475506),(975,8929260079443331440723),(976,128650578813027),(977,133056611278947),(978,116560246309013),(979,8781492448984833335435),(980,1117025214175502509),(981,136349643120727),(982,842274297670213779),(983,3481969),(984,1116994424628682904),(985,124524082079554439898988561),(986,8855274904080005603375),(987,1116998273120780461),(988,113643749955257344492765209),(989,12953428125),(990,102816753819802),(991,98967926169768),(992,16926990841658739207225358),(993,16040878255),(994,1918659564040838266886),(995,32340684347767820887670790),(996,1670866251771428886),(997,12766200861177051578427),(998,16711688345),(999,11585073224686030372890),(1000,1071985919098314891),(1001,96718529974000387191210001),(1002,132506923581610),(1003,299615645646426766220542205984),(1004,1802357),(1005,105565331071033),(1006,14765433011),(1007,3481963),(1008,1058448728514699406),(1009,11585073225236054728730),(1010,13355929156955450859567),(1011,16376365165),(1012,3416427),(1013,284758853980834193189330411567),(1014,9187568546824062402726),(1015,73148720008353628869181578),(1016,1053945129088696492),(1017,1802349),(1018,132505916833952),(1019,1085497268072218825),(1020,73148646144813940537188443),(1021,75264561549111112553201848),(1022,15385638519643807907899),(1023,1121530463741853896),(1024,136901547139241),(1025,576520133112717354),(1026,1914056233065988110),(1027,73450582469827367951351990),(1028,1067423488014942256),(1029,8966158069546815512711),(1030,9150454355355659141272),(1031,16174973137),(1032,74962403908207545475842200),(1033,1094477526070509718),(1034,14899847328),(1035,122060622995601),(1036,8855486591412219510928),(1037,4722888963654446407730),(1038,133605361377430),(1039,842274846687944858),(1040,16711909490),(1041,1999067),(1042,16712106153),(1043,8707705472689860870283),(1044,73148240325436674170789938),(1045,1094498968359362743),(1046,16712081522),(1047,116011027546259),(1048,1071983718934585510),(1049,9150670554526521942189),(1050,69519949634542259138846742),(1051,12618090910408166268950),(1052,136902151176361),(1053,1679533),(1054,8356949515742184425547805761994777),(1055,1099011914909311159),(1056,9187478466036227449016),(1057,136902151184556),(1058,1085494518957400233),(1059,1035925232752582790),(1060,5030634335302997038112891980677264),(1061,8966153571994233585811),(1062,601709892007997355495731306649),(1063,869291496448458889),(1064,15533194368767754649647),(1065,136904768413849),(1066,1035949974516023496),(1067,75264561364439886183399599),(1068,122060220809351),(1069,136905573720217),(1070,136904768413865),(1071,119857236893723),(1072,1094503914618151085),(1073,15906619597),(1074,106115221545105),(1075,16175161566),(1076,13208413754460270772294),(1077,824256049930616982),(1078,74962330125735402235445422),(1079,1071985919098437707),(1080,16174645368),(1081,589330187723301519778324537516),(1082,15772475614),(1083,8781695141208057888968),(1084,106115154485405),(1085,1630397080533745755),(1086,1094495670428688586),(1088,15839207605),(1089,1121528814205984976),(1090,96718234826095207838384153),(1091,1117024664687747178),(1092,14765711568),(1093,133605831123122),(1094,16175128798),(1095,195164521971718),(1096,1085489570752209041),(1097,1360182748199043086),(1098,1085473625149415592),(1099,133602609111123),(1100,6125540257300004097690147737665578),(1101,121510666264714),(1102,133603213631642),(1103,67102024537139617434091656),(1104,576496490458316848),(1105,12953321521),(1106,576496490458316832),(1107,4722848400468722704410),(1108,8781442908838840983698),(1109,1666466560019808338),(1110,1080985970655518864),(1111,105563586428961),(1112,85222285721734),(1113,999917328870367370),(1114,1020120928945452853645913292880),(1115,136903963279560),(1116,12349341825),(1117,1121529913986072753),(1118,16711065657),(1119,12549775387),(1120,3039579),(1121,120960238952593),(1122,4132561606655254822952),(1123,15503966383),(1124,8929224050653896802502),(1125,132504104468625),(1126,136902151168157),(1127,129758144512223),(1128,132507124990128),(1129,2744448),(1130,113643749955257344492838937),(1131,133605831139541),(1132,133605830860978),(1133,12953510033),(1134,1085473625417711761),(1135,122060220317767),(1136,198465338834984),(1137,1085489568872742976),(1138,8539466439748039542110470267093014),(1139,1562797455048327190),(1140,132506050601113),(1141,15385426828466793963602),(1142,1089973926577488042),(1143,1121502422369673361),(1144,102816082534539),(1145,129205166907531),(1146,3506368),(1147,14899454097),(1148,73148203431966121018425546),(1149,1040428282691272873),(1150,8633918497494803005611),(1151,129205167038618),(1152,8929224050653896777929),(1153,8929264585249767743689),(1154,75264672211556758523109576),(1155,104878595014158172287361079),(1156,16175038669),(1157,8929309628392866971849),(1158,1094477526137757862),(1159,8929061901822569136274),(1160,70726145277474539223506958),(1161,9187550532427432140998),(1162,132506923630797),(1163,101716906614956),(1164,15772385453),(1165,1121498024121827481),(1166,130307900211400),(1167,9187577553475172229330),(1168,616564265785070723021716136110),(1169,16711909557),(1170,15772385485),(1171,1089973926376145066),(1172,73148830697834615089316020),(1173,1090000867967975594),(1174,16175055008),(1175,1121527164602490979),(1176,1540340479806816278),(1177,136904701305001),(1178,8486484121854260568154),(1179,1089990971021230278),(1181,8892393620597372199057),(1183,106114214764697),(1184,1067475172176052429),(1185,1121529911972421813),(1186,16712098028),(1187,1090003616747200673),(1188,136905305669845),(1189,16376488109),(1190,11142914389993918423082),(1191,136902151168160),(1192,16309264599),(1193,1094477525197996179),(1194,73753441109525380443054255),(1195,1085494517749383337),(1197,136904701190297),(1198,9150675063626861543596),(1199,16175161520),(1200,15772319944),(1201,16711614645),(1202,1071962826737049773),(1203,16309256373),(1204,16309387445),(1205,136902151151792),(1206,2332704912893443004169322554933273),(1207,14352084835742194417670),(1208,134156526633137),(1209,12953518129),(1210,4722659247085349814297),(1211,576519582752784426),(1212,8966176076797962461354),(1213,64684246648843006986608690),(1214,32038674276311596202786826),(1215,102816082509963),(1216,1085496717980688557),(1217,14899421329),(1218,1558304301117038618),(1219,1747432393037717551),(1220,1819489987075645487),(1221,1933525),(1222,9187320823554715820205),(1223,129205167055002),(1224,1630361895557619754),(1225,133603213615274),(1226,8670987650769452613770),(1227,106114953076896),(1228,106114483224721),(1229,133603213394067),(1230,990879889489027212),(1231,14765400237),(1232,1121529913046163637),(1233,136355684114605),(1234,12550750355),(1235,1103514961828012178),(1236,1099011914104004786),(1237,999917328065159306),(1238,1950085030084952078),(1239,1121502422168363180),(1240,8966135548799832473746),(1241,1094498968963571890),(1242,73450582456316567458594962),(1243,6125438744705404038538038238920710),(1244,117661167575191),(1245,136905305702581),(1246,96718788228419618215272465),(1247,32644945066125572801159182),(1248,32644945066119525420056590),(1249,133605830647955),(1250,111829918476942290041921591),(1251,129754922918058),(1252,4722911482202137485337),(1253,11437499272096421175334),(1254,136355684122803),(1255,132504104665261),(1256,1044956622873698440),(1257,8523413698179507732623),(1258,1080994218401956017),(1259,8855306451275885166736),(1260,1925325),(1261,8634058074443668545626),(1262,8892389112048935952565),(1263,4722911482202070384665),(1264,797207507151290400),(1265,1558374120105402394),(1266,136905507037410),(1267,1071985919098724522),(1268,9664061455),(1269,105560699969583),(1270,1657386792259166225),(1271,13355960682153648021546),(1272,3408064),(1273,120960977617050),(1274,893021),(1275,1071959527463968938),(1276,1071959527463968941),(1277,8781492451183923945640),(1278,15435751495),(1279,111225640025577860217970735),(1280,576487143736918030),(1281,136355684122804),(1282,13577884581334226894896),(1283,752171509736661006),(1284,8781690634858845749382),(1285,106114416181401),(1286,8781704123665549222057),(1287,15975961310911032279054),(1288,995415378779332754),(1289,129207784300717),(1290,15772401839),(1291,102816753819818),(1292,4219246330294658387534535309074577),(1293,1085498367650988208),(1294,73148867591322213893497014),(1295,1504261105521393734),(1296,1089992068653564074),(1297,9150454355355390812312),(1298,8670987648018593210506),(1299,1058473471284658342),(1300,8929066406522781909138),(1301,134156593782961),(1302,16175194339),(1303,134156526633132),(1304,9003092074696912765099),(1305,8781483441785578791054),(1306,995396682987503761),(1307,1071984269830963302),(1308,73148683038287243408384145),(1309,122609775304850),(1310,8191322758107861549202),(1311,14228791441),(1312,1071953480082710663),(1313,130304208887976),(1314,1067475718978773158),(1315,13577348635934797389872),(1316,136902151151776),(1317,14430027926),(1318,16175161564),(1319,9187564045973885362352),(1320,1933512),(1321,1053963273782313164),(1322,102815746875531),(1323,8929278100444950724658),(1324,16712040629),(1325,13577884607723579703343),(1326,136902151110825),(1327,132506051117268),(1328,1085495068310798512),(1329,16712081580),(1330,1094506113641406611),(1331,16376537323),(1332,73148830684315021926367436),(1333,1639371844329496620),(1334,1089973926376087722),(1335,13355929156955920621615),(1336,13208386729564038815782),(1337,106115154485424),(1338,8892402616801242251433),(1339,121506505121927),(1340,101167351849095),(1341,16711901397),(1342,74962256325246109491724454),(1343,12953329680),(1344,106113677533265),(1345,9003105611886959968427),(1346,14698094737),(1347,1121499123834757255),(1348,74962440810696296556298390),(1349,15503941807),(1350,132505916891348),(1351,120960977551514),(1352,74962440589999571635273880),(1353,12550594707),(1354,1053945129424298158),(1355,1933531),(1356,132504104657065),(1357,16175038637),(1358,16175128791),(1359,136355684163757),(1360,130304678707373),(1361,136905506963666),(1362,12953518225),(1363,56524108186546687029100686),(1364,842273747646120104),(1365,1089950282312196177),(1366,16712081537),(1367,999909631147237391),(1368,136902151102633),(1369,122060556214429),(1370,113643749955257346237980728),(1371,129205167063215),(1373,810742501195522185),(1375,1094477526137757831),(1376,6899911046515666509959),(1378,103367622207080622914215958),(1380,74962440810706193436057772),(1381,136903225057464),(1383,842274297670353043),(1385,118209782145048),(1386,1117025760575889581),(1388,131951059410991),(1389,1826906),(1390,8523238036351483216022),(1391,133044866834483),(1393,8671010152272834715817),(1394,16309346410),(1395,15503081578),(1396,106114684625049),(1397,11437499272096421175318),(1398,102816082665619),(1399,101716906573991),(1401,75264524642109965081100456),(1402,85768014356507),(1403,16175194158),(1408,8855301948225745174700),(1410,106114617442449),(1411,12953444497),(1415,747805852612901954708832616486),(1416,98967926202513),(1417,6863017558368784269427),(1420,1914089222441812010),(1421,1085498367919128721),(1422,122056529387665),(1423,133057081778349),(1424,8966135553199758000274),(1425,16175055023),(1426,136905506693301),(1427,122060019073169),(1429,16712098012),(1431,12953493657),(1432,120959232549040),(1433,13872496542763753201720),(1435,7504788693721075031186426613301288),(1437,11142099159290017587238),(1438,950361788171845811),(1439,132506923434160),(1440,1933469),(1441,16174817433),(1442,1630427872228106314),(1444,1089998668676251814),(1447,7261399777570449922909246547361830),(1449,14832771217),(1450,122060555886737),(1451,616567288394808197170987753686),(1452,869293695404605585),(1453,74962330121231251912687793),(1454,1360122824748253201),(1456,130304678666394),(1457,13208332681419566800943),(1460,16711590041),(1461,9187573047676253159636),(1462,136905506586796),(1464,74962071628095399564353686),(1465,134702188167317),(1466,981887534513750154),(1471,119857237680263),(1473,134702188298408),(1474,119859250946183),(1475,16711852216),(1476,136905372278937),(1477,136905507037357),(1478,13208413754460270772311),(1480,13355924648408021164079),(1481,13651108582384393183282),(1482,111829881506892948957519927),(1483,124259109585010),(1484,128105185681579),(1485,1990869),(1486,108203104088588605979025455),(1487,11437819058456290058278),(1491,69823805015474982675021977),(1492,134156526633141),(1494,11142887365099632590862),(1497,1080963428250927248),(1498,133606770819253),(1499,981887535050621074),(1500,1121523313292009641),(1501,1080990361923018823),(1502,16711606453),(1503,954862089062776981),(1504,981863889644150799),(1506,128108608602279),(1508,8855504605810728960144),(1510,7121285486749557293206),(1511,75264487577461392254812304),(1512,11585257889863274291250),(1518,1080995317913796655),(1519,106115154485408),(1521,316946806048848149575692058638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573762,get4 s2573762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc3f8820d14e5 0x1a9c4198a991552 0x1166446849d08b2 0xe7c22c88670d61) (w 0xe7e095869714fe 0x10d44ee8767167d 0x29cc1df80ca88b3 0x26fc35345578aea)) (q (w 0x1a8c54a84bf00c6 0x78c10687670ada 0x116435883410aae 0x29fc0f486ad073e) (w 0xd0448886a6873f 0x12fc26486b1152a 0x195222cc6a30d5a 0x223422c856904be))) (q (q (w 0x78c1cf843303d2 0x1a8c031876705f6 0x2c8222cca7f041a 0x180c00f884b0446) (w 0x4fc4198a9f0d4e 0x144427084910d46 0x1d7c203812b0a1a 0xd04241844f14e6)) (q (w 0x1ab421b8b3f0d62 0xe7e1cf845903d2 0x29cc1cf84d50195 0x14bc1f540cb88b2) (w 0x10cc17e856b0512 0x28421686ab07ce 0x1a1435b80cb0696 0x20242b6439f8262)))) (q (q (q (w 0x1acc540839f03c6 0x32c1a580a10866 0x59e0b384248197 0x32c35c80cb0ea5) (w 0x1abc4fe8710873f 0x109635586b70d66 0x32c4f4823d0d45 0x32c4f486a30ede)) (q (w 0x2d640658bde847b 0x32c11e81ef83de 0xc043978ad4847b 0x165c0658bdf132e) (w 0xbfa21bc0cb17be 0x4fa152c2a50196 0x1e2425444599346 0x12461f78397080e))) (q (q (w 0x1b5434f86ed0ec2 0x4fc44387070dea 0xe7c0658bdf08b2 0xa9421681e9086e) (w 0x10545ad830088b3 0xe7c065813f0ec2 0xa9422c8bdf093a 0x13c43f242a58196)) (q (w 0xdc435386b30e76 0x7a435681c10682 0x1fa421b839f047a 0xfc43a8876507de) (w 0x7a61cf834b0d62 0x1aba11ec18310dd 0x2b9456c837d0032 0xa941cf86b70d66))))) (q (q (q (q (w 0x6633581e9093a 0x1e0400c80cb03dd 0x245c17f40198196 0x21e406587bb0602) (w 0xe7c1a540198032 0x154200cc0190142 0x16940e681650282 0x14dc17e86a303c6)) (q (w 0x4e409e80190552 0x16942aa40a18eda 0x117c0a081950197 0x17cc30f842909e6) (w 0x4f418984550142 0x882050c0190552 0x2f34560817103da 0x64154855105fa))) (q (q (w 0x7b65de813e83d3 0xaa412c41ef8032 0x32a12cc13b0032 0x732065c0190552) (w 0x54422f86a309ea 0x7bc09d80cb0282 0x17b43b6861903d2 0x4cc54084290be6)) (q (w 0x253c18983c70f36 0x1a8a050c0a10032 0x15743bc40cb82a2 0x7a409f86af0912) (w 0x1e6c1e380190552 0x64154813f0c42 0x28400c82a912c6 0x24ac20686128143)))) (q (q (q (w 0x17c454083710676 0x7342d885b70f12 0x15b416e814101d2 0xa9600c82a90aa2) (w 0x179c11385350a35 0x14c02b800100aa 0x27c118808680ab 0xe4402a80b501d6)) (q (w 0xc44012805700a6 0xdcc03a8073062a 0x1a145408a7f0d6a 0x16542f8879b0d4e) (w 0x7342d885b70c7a 0x251415285550282 0x1a8c5e481e3036a 0x4f4477853705fa))) (q (q (w 0x28445c81190272 0x211a012c0190552 0x10342b0848716fe 0x6d42b6830d05ba) (w 0xbf441d8b870376 0xaa42a881e90a6e 0xcbc23340538032 0x9f40cb82d880ab)) (q (w 0x1541ef89ab027e 0x3d42b08bcf02ea 0x15440998053085a 0x14e3cd80190552) (w 0x4fc29b8bc502c9 0x2ef42d2817b0aaa 0x64154842d0ac2 0x42401280530d56)))))) (q (q (q (q (q (w 0x14e2d58018804b 0x9600c80250b55 0x96012894f0031 0xaa429b88ef0b25) (w 0x96402940558032 0x1ce4b1813e80af 0x15400c82a900ae 0x1540b8807280af)) (q (w 0x9402b855105fa 0x9635980190552 0x15600c82a91171 0x154012812b0d2d) (w 0xbf45e48944804b 0x4e429b88ef0aaa 0x640ca82a9027a 0x4fc29b816480ab))) (q (q (w 0xaa42d28259177a 0x29dc2b640578032 0x14dc0dd82dd108e 0x5c42a2813f0f7e) (w 0x14c02b85510abe 0x14e00c88cd0552 0x10cc2bb84650ac1 0x5740998bc90ada)) (q (w 0xaa42a8894f02e2 0x2802029c0530032 0x78c012813313d2 0xaa40a082ff0d46) (w 0x236c11040258032 0x14c12c802500aa 0x9429b81ee804b 0x64154805304b2)))) (q (q (q (w 0x59a012c0190b56 0x120432a405391a6 0x15601280190552 0x15202bc13311b9) (w 0xbda02ac025041a 0x84c09f801904fa 0x15602a80250432 0x27a402a8a070509)) (q (w 0x15c0f1820d0d46 0x9400c8aad0552 0x1f8200cc0190b56 0x1f7409f40258092) (w 0x960128a248093 0xd742868b990a11 0xf5202ac9e70996 0x265202bc1190222))) (q (q (w 0x1d62ba80738186 0x41c081803f022d 0x27e550856c810f 0x41a050ca87027d) (w 0x5c443540c38fa2 0x21e043811081d7 0x1b207ac045020d 0x1f92036c005000e)) (q (w 0x2ad435941038fe6 0x1adc3ed86610ca2 0x1f6c35b41078d5e 0x1abc55a86b682cf) (w 0x15602a8426832b 0x1ab40f4c8030d61 0xfc1b184b883df 0x18a41b84231837a))))) (q (q (q (q (w 0x1a9c5c88ae484b3 0xa963f482858d5a 0x7fe35981ff0cd5 0x5dc48642a98d52) (w 0x1fc20a8c1510cd2 0x257a17bc56b0a42 0x5fc28743118432 0x536189814c862b)) (q (w 0x114428e82230ee1 0x221aec5130886 0xbc04443638b32 0xe461be865e86e7) (w 0xd241ed88b107fd 0x10b443e83a510b2 0x1a1414e86b68693 0x1a5c1738bd0873f))) (q (q (w 0x90c0d3872e878f 0x10a655f804a87ff 0xf4422f83990289 0x17e43ca83130a9e) (w 0xa120a2c6610c32 0xa1628986af0892 0x28fc56c89e90b71 0x2efa1ccc6b306ee)) (q (w 0xf1608882db078a 0x15d4270841b09b5 0x15b41e280f302a6 0x2c141ea841d0ad6) (w 0xf165888119156e 0xac048808b01bd 0xb6c4cd87f88057 0xac20dc6ad156e)))) (q (q (q (w 0x260c2ba842d02a6 0xf145888ae9150a 0x25ea015c1190272 0xa3c20b8a3f07ea) (w 0x88c04686a500ae 0x1c34282db0dd6 0xf5407986a901b2 0x15e0028119160a)) (q (w 0x1aac02c83e70f29 0xf1640186ac811b 0xff2015c13b0055 0x15d402d843f066a) (w 0xff202dc153027e 0x21ec4fb4153870e 0xfbc3f48b1d0aea 0x1ab402d89a10f46))) (q (q (w 0x1ac4582874901b2 0x24035844f0d5e 0x34c2bc405b91e2 0xe2c14982730d66) (w 0x540ad807f0d4a 0x5603581190282 0x5447b857503bd 0x1ac35b86610b16)) (q (w 0x36402b800900b6 0x1a1408c88f1160a 0x2200ac6af0056 0x139c0af87a700ae) (w 0x10b458e4015802a 0x1a9414783dd00b2 0x3643428223046a 0x54588820b0d52))))))) (q (q (q (q (q (q (w 0x12fc5a040578232 0x1e8c23b8a3680b7 0x1fa43d784a309f2 0x1ac422983ef07e2) (w 0x193407c83c480d7 0x7440e9805b00d6 0x36402b82d90306 0x78c107820b0d66)) (q (w 0x5601586b1002a 0x784352814112e9 0x3643548223046a 0x2c4407982d90012) (w 0x2adc4c788f30416 0xb1c0e080150e6e 0x2c141ea40158d0a 0x136a00ac119002a))) (q (q (w 0x260c528857513f2 0xe2c1c08387156e 0x17941fd861280af 0x25dc07485c10886) (w 0x1aac00481830836 0x10b43d389fb13ee 0x1ab41a089830aea 0x2adc3588b0501b2)) (q (w 0x545428057004e 0x97451a40578232 0xb6450b86390ad6 0x16e16381c10e6e) (w 0x60c2b684bf1005 0x98c1328639146a 0x1ab402d86b112e2 0x83c58280d9150a)))) (q (q (q (w 0x46400a80571622 0x23434240158056 0x15e0a983f48057 0x1a1202dcaf50ba9) (w 0xa240b382930f32 0x2f8a035c6b70d4a 0x17bc572408d88f2 0x3ce565844081a7)) (q (w 0x7cc35382530d45 0x136409a8af50bae 0x36435686b502fa 0x82450c40f985d6) (w 0x15a42ac849482a7 0xc94034836d0672 0x9c044807f0102 0x1d7c51f802d07ea))) (q (q (w 0x4e409e8415083a 0xac35b40278406 0x2194421815b8696 0x79a0afc3d50032) (w 0x1adc43485410886 0x5f45b486190d6a 0x54c06c813f0cc2 0x101c0af80c11306)) (q (w 0x543538af50d66 0xc4c20e840d0d5a 0x105451f83f50d56 0x9c1ea40c18832) (w 0x107435780c10ede 0x1dbc3ac8a0a804f 0x9c08d88af0183 0xdcc3af4027883a))))) (q (q (q (q (w 0x105420e813b056e 0x7c48083f482a7 0x57e3af840d085a 0x1acc1a5808d0d6d) (w 0x1aca0e8c9e90d5e 0x7420e9c66b06fa 0x57c35581d31146 0x22bc35182ff0576)) (q (w 0x9e013841d0236 0x57e03181f50cbd 0x66e20c84150335 0x187435741d1933e) (w 0x267c20381d108ee 0x267c20686ad0d62 0x74e4a286b483a3 0x7460e881e18376))) (q (q (w 0xcbc0e889370d55 0x6ec4a284150ebe 0x3620e8c99f081a 0x1db41f881cd155e) (w 0x52c12b861f0c36 0x1b4c483833083cf 0x1a940f386f30f3e 0x1c040f386c88407)) (q (w 0x59435586a30406 0x233c3f788c9098a 0x121c19784511426 0xcec29785590ebe) (w 0x11dc0e8892b0ad2 0x6d409c813d03c6 0x251420c8415080e 0x5964cf840d0376)))) (q (q (q (w 0x13fa0e8c11d0269 0xdf4031802309c6 0x271428b866f0886 0x181c30287510c7e) (w 0x8e35183970952 0x8c363896d0d25 0x2712011c6ad01da 0x1a6405c822d0f92)) (q (w 0x1a3a0f3c6830d36 0x1b0c363866f00c6 0x18143a8863f138a 0x80e1cb84a90c0e) (w 0x1b045e083910ced 0x8c10186f70de6 0x1a8c2ad852f03ce 0x4e40f182890576))) (q (q (w 0x267c206841d080e 0x844282801902ca 0x16c35240238402 0x1e2c1e841e78d5a) (w 0x59401185608407 0xa24450402383c2 0xb9c0b281e30ac2 0x182a104c0d90d52)) (q (w 0x1a6c34c8397045a 0x267c206841d0412 0x3640b2855b0a5e 0x267c20e86968413) (w 0x1a340e886dc8417 0x1584144820b0922 0x8c06c820910a6 0x10340f0816503c6)))))) (q (q (q (q (q (w 0x10343564023933e 0xb7435341d1933e 0x6d40e8817d01d2 0x6406c899f080e) (w 0x25140da8a6c83a3 0x8c0e886a70376 0x12d2011c6ab03c2 0xa2421f811905f6)) (q (w 0x23242b0875f065a 0x25140b28023085a 0x103420a81bb03c6 0x7c5014023933e) (w 0x267c0dd840d027a 0x1e5c1f841658046 0x7861a0837083a3 0x4fa104c1310ec1))) (q (q (w 0x2a0c16c420b86e6 0x2eda108c23b176a 0x22407387a5014a 0x39413080de84a7) (w 0x60c1b284b884bb 0xb4c111833b0d6a 0xb141c7839713c6 0x12a407682e7078e)) (q (w 0x101c34b86a70d52 0x222130c6010b96 0x163c4c7821f1602 0x242c0be80e911fe) (w 0x36435a83970b5e 0x22439787b6843f 0x4f40db8945058b 0x20401e805f06da)))) (q (q (q (w 0x6d416242d380fe 0x82a162c13d0046 0x2eda105c13f02ee 0x97411d82eb9526) (w 0x87c16982c50416 0x105420e84070856 0x2b6c21984310832 0x82e3af842d0d56)) (q (w 0x87e295817d0d69 0x9943d280a5075e 0x99635580e70112 0x6dc2f284b913c5) (w 0x226c02f836d0b82 0x78c03f8081007a 0xb9c132828905e6 0x1aa410586a701da))) (q (q (w 0x10ac21685750d2e 0x106420a841d080e 0x2b6c06c84330862 0x26f201ec4e50bae) (w 0x36435382610bae 0xb02040c6a90d2e 0x96c13c813f131a 0x26920dbc2eb02ee)) (q (w 0x6dc12e84230f7e 0x19ac040825302ee 0x10b42ba81e30d56 0x10cc20a841d0856) (w 0xb6a0dbc03d15b6 0x37c12e87a5021e 0x1a8c2df87b2821f 0x3443528a4104e2))))) (q (q (q (q (w 0x2a4c175822304f2 0x3642ba810f0162 0x22bc12982890d52 0x2743a7410f8cd6) (w 0x175c2cd810b05ea 0x1a9c13080ed05ce 0x1aac34b86a9021e 0x101c215842d0aea)) (q (w 0x2b6c06c8433082a 0x6dc20e803d115e 0x9842eb8630807b 0x36434b86a90d4e) (w 0x78c01981fe813b 0xb4014866b0102 0x2b6c20e8575005e 0x1d7c21686ab007a))) (q (q (w 0xb43af40338d52 0x382040c41d115e 0x1e94554825b01a2 0x1f2085c13d176e) (w 0x3443978a9f1346 0x2bc19b80e10ac2 0x1c085813f032e 0x10b420a84330052)) (q (w 0x1d7c20e802f0856 0xb0203ec03d0066 0x9da057ca6d0f26 0x2bc157872f16e2) (w 0x4fc3bd81970446 0x1c03e810b01b6 0x105420e842b085a 0xbc0198adb0866)))) (q (q (q (w 0xf43af8029066e 0x2bb43ba86a280fb 0x98c1dd821e815f 0x2bc09f82390f7a) (w 0x2b6c06c84070512 0x1aac01780810066 0x24016866b085a 0xf43af802900fa)) (q (w 0x29454980e081b7 0x294057813e814b 0x3642b087ad02ce 0x3a405784cc814b) (w 0x24052828901b6 0x364219866b00fa 0xcdc01780810066 0xf43af8029005a))) (q (q (w 0x34c20240298d52 0x6ec04685690d5e 0x2b641be834b0d6e 0x1acc15d830113d2) (w 0x1ae43cc86a30cd6 0x54c09f876f1332 0xa459786ab0d5a 0xa6219842b085a)) (q (w 0x4f418080231019 0x1c94406402d8032 0x12a2019c019027e 0x26a41c786a711ce) (w 0x17da01ec6ab0a56 0x16c41b86a711d6 0xf9c01e86b5072e 0xacc12d82630d6e)))))))) (q (q (q (q (q (q (q (w 0x1a9401982ff0512 0x101c35686970d0a 0xb400c80590d56 0x10cc20e842b085a) (w 0x23fc353402d8052 0x16bc0be80e901da 0x1a5c09f86b5072e 0x101c215842d0d56)) (q (w 0x1ab401680d9083a 0x1da435240338856 0x3e414e828f0d6e 0xe5c2d787470d66) (w 0x1aac34286a90d6a 0x10ac216803315b6 0x36420c8415080e 0x1074014802d07aa))) (q (q (w 0x1a8c31b86ae8067 0x10543a381510c4e 0xa7404e83e70832 0x1a1435487690d6e) (w 0x10b4355802907aa 0x10ac20e802d0d5a 0x225c1f5403d8aea 0x274120803d0b5e)) (q (w 0x1da435b83e7053a 0xf5406c84070aea 0x1aac21586ad083a 0x1aa40148685085a) (w 0x2d14296403d805a 0xf741c787e90446 0x1ac42d7834107de 0x1e4a02dc6ad080e)))) (q (q (q (w 0xac357407d8926 0x1a9404e805b0c4e 0x1adc01e87db00b2 0xf5406c857500fa) (w 0x1ab420e8029005a 0x1d7c21686ab0856 0x13411881be807b 0x15d426888ff0332)) (q (w 0x2d14333404d8856 0xfbc1f587e90a5e 0x27402686b10682 0x10542ba83e7053a) (w 0x1ab420e83d501b2 0x1a1421686ab0856 0x13601686a90052 0xafc22788610139))) (q (q (w 0x16945b584870512 0x4fc02686b70f26 0x1ab4355875f007a 0xf5420a842b0aea) (w 0xcc20e8029005a 0x14ec4124033885a 0x1362a08210807b 0x299c2a0890b0ebd)) (q (w 0x16e01984310856 0x1a94359828f01f1 0x101c35586850d52 0x1074014802d07aa) (w 0x10ac019805b009a 0x1e43c8404d885a 0x17c03781410d46 0x2dfc1438183033e))))) (q (q (q (q (w 0xb6c17582d90ef6 0x10ac02d804d046a 0x10cc2188419083a 0xcc09e802d01b2) (w 0x17042f28612809b 0x1b0440186c480b7 0x140c4e68271097e 0x258a03cc22301b2)) (q (w 0xb740c180790f7a 0x172402d80e905b6 0x1aac02c80d907da 0x3a402d86aa80f3) (w 0x10b403c823505b6 0xa401680d90856 0x1fc203cc04d0066 0x1e42a0823b12aa))) (q (q (w 0xcc09e842d009a 0x1e604e86ac809b 0x10ac2ba89630512 0x1074014802d07aa) (w 0x10b402686ab0066 0x1adc14e80788067 0xcc1ea86850d52 0xa4016804d0d56)) (q (w 0x10ac2168575083a 0x1bcc5c686fa8053 0xce51f88c2805b 0x47a026c38b1185) (w 0x15c203cc66b03e2 0xefc0ed8a6302ba 0x198c0f181ff0306 0x1a8c17385750976)))) (q (q (q (w 0x22bc06c86a700f2 0x1a9c21586ad15ea 0x63a03ec6970d52 0xa541ba83430682) (w 0xefc17a872710e2 0x7ec2f885dd0306 0x198c0f181ff03ee 0x27f408f85c107da)) (q (w 0x22bc335807900fa 0x36421686ab0aea 0xb9c21586ad15ea 0x1e635486970d4e) (w 0x1a1426c83e71079 0xefc438804d07aa 0x10b435580290aea 0x1e41c586a901b2))) (q (q (w 0x1ac40c58662809b 0x13410786a3149a 0x1ab457a80d90052 0x1a5c35382e70856) (w 0x1ad2026c0790d52 0x734142806712de 0x2c40a0859f028a 0xa6c14182810b0e)) (q (w 0x9442fd86b702ce 0x6240c282f30512 0x17743b687df0446 0xfc428f866307aa) (w 0x10b4355871b07da 0x10ac3568af501b2 0x1e434b86a705ce 0x13435986a903e6)))))) (q (q (q (q (q (w 0xdd41e5827280fb 0x57403086a502ce 0x2c440ed81dd0282 0xe3c3a5852b0a82) (w 0x15d4572834107a6 0x17242e085e50be2 0x2c42040c0d907da 0x50422181db11b2)) (q (w 0x1acc35b842510d2 0x2044fe8b2b0d5e 0x13403c86ab0aea 0x147c11186610c32) (w 0x1ab457a86630306 0x1aa434b86a705ce 0xa403e86a301b2 0x2fa040c42d0856))) (q (q (w 0x11c1da83d500d2 0xcec25e845106ba 0xe5c39a83d30d4a 0x1a8c04086b50c26) (w 0x17942ee863f0306 0xfb4330866300fa 0x15d402686b30b82 0x1ab457a80d90d56)) (q (w 0x1aa434b86a705ce 0x11e216842b00f2 0x18144728b4300b1 0xa4526861308a6) (w 0x1aac21586ad072e 0x1a9c35a822d085a 0xd2a026c0190d4a 0x23941f780590f9a)))) (q (q (q (w 0x184c22986050f12 0x1aac21586ad072e 0x1a9c35a822d085a 0x4fa034c0190d4a) (w 0x4c45978209174e 0x8f41e940798052 0x23942e7860505aa 0x642ba807900b2)) (q (w 0x8b421686ab072e 0x15142c4813e80f3 0x15ac48c80590a5e 0x18f41f7834b0f9a) (w 0x1a403c8443172a 0x1ab41cb8029009a 0x1ad421686ab0856 0x13600c86a50d4e))) (q (q (w 0x18f413888bd1389 0x1adc2ff85f70b92 0x1a1402c829f07a2 0x1aac21586ad072e) (w 0x1a94353822d085a 0x5e41a2808880d3 0x4fc09682b715d2 0x4c459782090882)) (q (w 0x1ad400c802900d2 0x1a9c57a804d13fa 0x1aac023842b0d5a 0x23043bf4079885a) (w 0x1ad435686b10c26 0x1e4597805480fb 0x1abc228807d00d2 0x1ad4116804d13fa))))) (q (q (q (q (w 0x1a9421686ab0aea 0x1a9c57a80470032 0x2932026c42b0d5a 0x95c35140558052) (w 0x198401586190eb2 0x1c9435b834b08f2 0x1aac21a8761027e 0xa400c86a5085a)) (q (w 0x4c422040698d66 0x2cac0ad40798052 0xa4216806900f2 0x15407186af0032) (w 0x81c50682fc80ab 0x134c53a40698aea 0x62c401834b0ece 0x1ab42ba80690d46))) (q (q (w 0x12fc358842b0d4e 0x288a034c0290ada 0x4fc03cc2090376 0x14ec29f856d00d2) (w 0x1344b380550ad6 0x11e02380190052 0xa42b6801900f1 0x18f43ec89c4809b)) (q (w 0x199422384b280ab 0x185420483b907c6 0xd0c2bf85850c1a 0xe5c1e98319067a) (w 0x145a034c0b7016a 0x199403cc4470fb2 0xf9400c80d9072e 0xd4c18980788103)))) (q (q (q (w 0x1854040833d0662 0x1a407880ef0002 0xe5c02381090052 0x2d406c842b0d5a) (w 0x10b43558685016e 0x27c431e85e50be2 0x11d435140018032 0xd4c1ad830f0fca)) (q (w 0x1a8c4c482f280d3 0x89c14187710512 0xee430582230596 0x1abc30680690812) (w 0x3c407784450afe 0x195c3098453059a 0x1774000849d0682 0x27c41f687e90c7a))) (q (q (w 0xe5c02381090aea 0x36435a842b0d5a 0x2d405880190d52 0x10b43558685016e) (w 0x244a000c5e50be2 0x24642a1830d08a6 0x2ef409f856b0842 0x1adc18789fd1772)) (q (w 0x42fe8ac507a2 0xe5c00c80d90b82 0x1ab435286850d6a 0x1aac014842b0aea) (w 0x277a000c047085a 0x2cac29786b7053a 0x6406c86a90ad6 0x10b435586a50d0a))))))) (q (q (q (q (q (q (w 0x2032000c0290002 0x4ac59580698032 0x1c2203cc02912ce 0x1bea040c6910f72) (w 0x2043f2868d0f72 0x9cc0a08a450d46 0x12fc3f485c90ca2 0x15b44f883ed0cc2)) (q (w 0x2cac48c852f0d2a 0x1af4014842b0ad6 0x36421686ab0002 0x1ada040c04700f2) (w 0x198432886850f72 0xf43ec80d90d2a 0xa44b38081027e 0x1aac000804700f2))) (q (q (w 0x2b7c1ee4079885a 0x1af434a808181b2 0x1e421686ab0002 0xbfc548856a811b) (w 0x11c014808d0256 0x1102046c00104d2 0x4ac205409d8b7a 0xa2404040a58f76)) (q (w 0x1b72057c6ab0d7a 0x1ad205ac68d051e 0x20431e80b5138a 0x1aac21586bd13e2) (w 0x29403c8001085a 0x2062978047011a 0x29404080af0abd 0x10b40008079011a)))) (q (q (q (w 0x1d8a000c6a7008e 0x11c00081230f76 0x17455d80de80f3 0x45c0038091037a) (w 0xc2c05480870222 0xcc38a40818a92 0x11c00081250052 0xc344188106810f)) (q (w 0x5cc50d844106ce 0x15d4155817702fe 0x3640238001024a 0x14fc297856d00f2) (w 0x11ca046c0290ad6 0xddc1998053140e 0x110419689e90cfa 0x37403b830d0d46))) (q (q (w 0x267408b80f51152 0x24640dd81bd0226 0x4fc5218a9b0842 0x3642168575011a) (w 0x15b4040853f00f2 0x10ac0238001024a 0x16c203bc0290ad6 0x110c0a081cd054a)) (q (w 0xccc029846d08e6 0xcb44f4867d06ee 0xc3401986a30882 0x6e4089899d1152) (w 0x108448c81bb037a 0x10ac21685751536 0x3640238001024a 0x15ac29f856d00f2))))) (q (q (q (q (w 0xd9c220408d8052 0x15b43fa812509b6 0x4092856b0a7e 0x26c2052c0470052) (w 0x10b4052844d109a 0x49438a80a31476 0x15ac29f80470002 0x27443940a58052)) (q (w 0xddc029409d8aea 0x27435189e90882 0x28c51d844f1362 0x364052853f0e2a) (w 0x10b4046813f00f2 0x4942b6856b0102 0x10ac01480470002 0x17402084bc80a7))) (q (q (w 0x10606181130086 0x10e14081410849 0xc5c2805d0225 0xbc02180e501a2) (w 0x133c0208521061a 0x198430c80530992 0x14fc03c80d90aea 0x4fc05287150146)) (q (w 0x15ac0408077011a 0x11c00081250ada 0xcc216842b0052 0x15b42b580810a7e) (w 0x409280290856 0x26e4513402f808e 0x39c06f817f02e6 0x21a020c3090152)))) (q (q (q (w 0x4f4053856b0a8e 0x10e02380010052 0xd9c186891b01e5 0x409284410ada) (w 0xa42b58543008e 0x184a029c043005e 0x44c4f880e90f12 0x2cac0298919037a)) (q (w 0x1e421686ab0ada 0xa4021802f0856 0x60238001024a 0x1b6c5dd89ed0cf1) (w 0x27b433f402f8626 0x1aba021c6e50e16 0x182c1e8826d08be 0xd1c0178043072e))) (q (q (w 0x18643d786ab0c92 0x19841f885510bfa 0x36423b81750b82 0x209441c85610a5e) (w 0x10b415e895b1712 0x10ac01486ad0002 0x10e48e805a805f 0x150c18689250ff5)) (q (w 0x10b40bf84890926 0x27f410a40478052 0x145a029c6ad0d6a 0x1ad40298397125e) (w 0x170431e85fd0d5a 0x2094297857513e2 0x10b4355842b01b2 0x10b4023885d00b2)))))) (q (q (q (q (q (w 0x2db409f802f104a 0x20e2017c0291246 0x4fc01780478572 0x19aa017c0291246) (w 0x17c418786b307e6 0x3640bd85c11692 0x184571815511f6 0x28e401287e108a2)) (q (w 0x289a012c575033e 0x1bc53c801d02fe 0x12f4228815914aa 0x17c42ba83750676) (w 0x4012806111ea 0x2d24228405d8856 0x29e40ab899502fe 0x295403740778006))) (q (q (w 0x9402e830f00ee 0x1f9a02ec42b0002 0x39c02084f716e6 0x10b4461812f06ee) (w 0x25841d58a5b0052 0x122c0c08add0502 0x364000847702fe 0x15aa020c159085a)) (q (w 0xc8403bc3090a92 0x2203cc42d0052 0x289c0bf8041159e 0x1ca020c00102b2) (w 0x15d403c804108a2 0x136431980250d46 0x409f802f01b2 0x27ac27d40418856)))) (q (q (q (w 0x4a402f407381b2 0x19da02fc07b00fe 0x17c55586751726 0x8438f80eb0446) (w 0xc215842d002e 0x17c33e402186ee 0x11dc0bd818109f2 0xddc1be8021144e)) (q (w 0xd3425c84bf00e6 0x27c431e80d90aea 0x2654228844302ae 0x1044ec842b0006) (w 0x4fc01286a300ba 0x36426c86330002 0x40148a210856 0x6451040038d66))) (q (q (w 0x401480030043 0x5ec1bb805e8007 0x274c5048073002e 0x18cc2ba872310ee) (w 0x5e21680d909b2 0x1aa4020c9ff0d5d 0x10435b405d8d96 0xf840a080170d52)) (q (w 0x1db44a684d90c66 0xc2435980d907da 0x12fc26784af0a92 0x1a8c0d1856d0ad6) (w 0x4014813f004a 0x10ac01780030306 0x283c1a583ec802f 0x265c351813313d2))))) (q (q (q (q (w 0x940018183002e 0xbc2158001027e 0xbfc09982208007 0xa0402e401785fa) (w 0x1acc1f0814114fa 0xfb435186330eda 0x12bc00b80d909b2 0xb641318183033e)) (q (w 0x15b43ee84bf0ad6 0xa42ba80030276 0x1c12001c02f0002 0x7a200bc6f71006) (w 0x24d437a402581b2 0xb637486f9005a 0x126c43b8017004a 0x18e409d83070306))) (q (q (w 0x15ac4ae84bf09b6 0x186422985750ada 0x10ac00080d90cc2 0xa40178003085a) (w 0x3a41a58042802f 0xc1c18587dd05b6 0x15b43558a1d12ba 0x10ac00180170032)) (q (w 0x10b401780010052 0x98c51982c28007 0x2c1c3c1820d00da 0x10ac2ba87f1176e) (w 0x10d418a40178032 0x1f7410c899705fa 0x9601485750092 0x6400b86591091)))) (q (q (q (w 0x1fc43c187630fe2 0x24240008021004a 0xa42b5802f0006 0x8630986aa802f) (w 0x1e2400082db01d2 0x10b4215801713e2 0x1bb440d8706804b 0x10606c86ad1006)) (q (w 0x60c493884514ad 0x88c02487dd0082 0x12fc2298001004a 0xa42b5852f0ada) (w 0x10b4001842b002e 0x1bec46a868c802f 0x9606c86e90dba 0xa40018a4d002d))) (q (q (w 0x1adc4fe82a68007 0xcc45740178d66 0x85c304403387aa 0x10e1a589c88083) (w 0x1a140bf83e71436 0x12635b8ae905fa 0x464098846f01ad 0x5c417f82f70d46)) (q (w 0x5dc0bd8219040e 0x14bc01785750092 0x10421686ab0a7e 0xc2b58541027e) (w 0x1a2024c0290002 0x4fc017893f0256 0xa4001856b0a82 0x6402486a480bb))))))))) (q (q (q (q (q (q (q (q (w 0xb6429081048093 0x4c457280d680bf 0x1a8c02f89970232 0x12424e8a4d071a) (w 0x15d400c804100ba 0x150409f852f005e 0xa400080030ad6 0x1e3c44e40418856)) (q (w 0x1abc3eb828902ce 0x12635b8ae50d66 0x17612082eb0e3d 0xe62019c0330091) (w 0x4640a5844108f2 0x1acc02486a50d5e 0x1a8c06c86b715ca 0x127426481a3033e))) (q (q (w 0x15ac29f80410d52 0xbc001856d097e 0x2272024c0290002 0xcc02482410f1a) (w 0x68c0cf84af0d46 0x14fc25f802f085a 0x10ac00080030ad6 0x132424e80410d52)) (q (w 0x1d2019c0290ada 0x10ac01982d90a42 0xc014856b0002 0x1e241e483d28067) (w 0xd044f883eb07ba 0x1ab435b87db0d4a 0x12635886ab01b2 0xb64111842d0856)))) (q (q (q (w 0x15ac29782dd01d2 0xbc02080330052 0x10ac0f7402f8002 0xa42b680d9097e) (w 0xbc0c180410066 0x12c0bb8a40805f 0x1c7c1ff805d0852 0x4fc019802f0482)) (q (w 0x15d4001856b0a82 0xe00080290856 0x27c11182411051 0xbe01480010006) (w 0x2874595804d0091 0x14bc41d842b085a 0x88c48c8a9b0ad6 0x15b45b080e9013e))) (q (q (w 0xbc00080030052 0x27c43c480208003 0x15ac36783db0032 0xb7407489a51232) (w 0x15b40dc82d9015a 0xd8c45b40038002 0x15dc00180fd14d2 0x15ac41d80010a86)) (q (w 0x6e416e89a51232 0x20ec52940038ada 0x6e416c85a91232 0x862b580030ada) (w 0xd144c182770049 0x36433086510002 0xb64111852f0032 0x15b426a89190372))))) (q (q (q (q (w 0x15ac00184390a92 0x860108001027a 0x1adc569829d0541 0x6406c83ed0d52) (w 0xf6419184e70d46 0x8454488590aee 0x16a403b843b0232 0x15ac09e80010006)) (q (w 0x15b40dc82d909aa 0x66426287ee8007 0xc206883b09a2 0xfc01188268043) (w 0x2bb40c982dd0202 0x4501857709d2 0xc206841d027a 0xba401640258042))) (q (q (w 0x27c433087890c32 0x2a9c13e83db0abe 0x15dc27486b303b2 0x3a416c840701b2) (w 0xecc5ba82dd008a 0x6ec0dc8415134a 0x103401080250aca 0x640008003083a)) (q (w 0x5f445f860a804b 0x3642038029872e 0x1aac001852f0032 0x3642e286ec805b) (w 0xb74074817d0032 0x84203802d0e8a 0x1ad4001801901b2 0xc743f68a02805b)))) (q (q (q (w 0x1c3400481b902c2 0x4e409e82dd0bd2 0xbe001875f004a 0x179401780e90c25) (w 0x103401686e911ea 0x8600c80030042 0x9401089030ebd 0x86001840d0002)) (q (w 0x10543af880f149d 0x8454f84d50046 0x103408040038006 0x29940dc856d083a) (w 0x15dc3978243113a 0x12a2001c0010006 0x861cb88370f16 0xb6c16e823b132d))) (q (q (w 0x261c59d8586804b 0x8aa016c28b051a 0xd64250402f8176 0x5ac22e403386a2) (w 0x1d0c2af403f82de 0x1b5422286d28083 0x36436d81d0808b 0x12636e86e10682)) (q (w 0x264401d83170bc1 0xcc193839d0726 0x195c222898506ea 0x1f7c3a8834103c2) (w 0x12e2e085e507e2 0x264c09f83d714b9 0x1ab43bf86b0809b 0x26444e405d8d5e)))))) (q (q (q (q (q (w 0x17e120882b1642 0x2eda034c0011305 0xdec42a406d905e 0x15e094805680e7) (w 0x4d203aca49132d 0x1ca203bc1eb0532 0x13c2b6407986b2 0x1ee0cf8638809f)) (q (w 0x29b203fc0011429 0x762040c1930006 0x4c421f40878306 0x8a41ca851c811b) (w 0x18ac316857f0b4e 0x5b427784c7118a 0xcac01c800f0362 0x1db453881cf0ae6))) (q (q (w 0x18f41f8861b07da 0x11144bb835507de 0x27600c88108073 0x10e452f83a100e5) (w 0x66c3c9409f885a 0x1c3c3b940a39656 0xecc51e40a5803e 0x218c4948a1c814f)) (q (w 0x642b68b2b1246 0x2b607f80cc8153 0x2db4020894b089d 0x2c9400c80a30a76) (w 0x2be25f87e48083 0x261430387df0ad2 0x2de4f286b4816b 0x15da061c9b30d69)))) (q (q (q (w 0x2b2451740d38002 0xb0c0bf8a1a81af 0x16ec4d482630a7e 0xbf44b288430032) (w 0x136a06dc9f705ae 0xd2c4ef40dd90c6 0x210c14486ab0d6e 0x36c517852f05fa)) (q (w 0x16ec3428965156e 0xf3423989fc81b7 0xf9c13885c70bfa 0x7434286b70d4a) (w 0x1934111873d02fe 0xa240ea80db05b6 0x210c35589f7033a 0x6402c82fd12ca))) (q (q (w 0x15044d4401d8b76 0x207c0b982d7027e 0x36c00e81de81b7 0xbf44b289f70b76) (w 0x640ad86ae803b 0xbf4517853b0ec6 0x36e27384e1156e 0x37e59583bb1545)) (q (w 0xb7406f81310f61 0x643e180db0326 0x7206dc30105fa 0xbf406d89650ec6) (w 0x264c2a08a30803b 0x8341038201027e 0x1fc517401d803a 0xd2c02d40db841a))))) (q (q (q (q (w 0x7400080dd152e 0x151403d820d0d56 0x36c12f82db01d2 0x2c8a02dc207027e) (w 0x67c06b807b8002 0x16c17e885711da 0x29b202dc01d0032 0x6400e805b0326)) (q (w 0xc3c1018318803b 0x3a45bf803113a2 0x24c202dc40d080e 0xc432189d10bfa) (w 0x28a411180050a36 0x1ab41cb805b05b6 0x4ac099840d00b2 0x280c17e85590576))) (q (q (w 0x265c0da852f0ada 0x1ad453687450372 0x4e409e80190d56 0x6d429d8a228063) (w 0x1a9202dc0190e8a 0x10e34286b70086 0x14ec34286b707ce 0x113a06bc6ab0a5e)) (q (w 0x35c4088aa30146 0x26945cd83af0032 0x203206bc03100b6 0x6417f8301131a) (w 0x2f2451140db827a 0x4e400c856d1656 0x35c1fc897881bb 0x4cc06e840d021a)))) (q (q (q (w 0x16c16e82d901b6 0x227a02dc031003a 0x344046875f066a 0x107420689a516fe) (w 0x4c40128761132e 0x4018813d0032 0x14143d889ce804b 0x9600c802500b6)) (q (w 0x28bc4f284af0099 0x1414012853b128a 0x94023813e8063 0x2f22026c545008f) (w 0x96c17e82ff0266 0x15a400e80470276 0x2aa023c505009a 0x99a02dc3c30116))) (q (q (w 0x5ec2b1408b8566 0x22c09f8a5d02ee 0xb6403a810d00b6 0x94026804705b6) (w 0x283c2ff8052808f 0x248c493818313d2 0x13628280190d46 0x11bc026800111f1)) (q (w 0x12b425884af00b2 0x15b400e86ab0fe2 0x64493856b0a86 0x85c0b8817b0062) (w 0x11c491813f14ba 0x170c352404d804a 0x1a8c02c86af13d2 0x69c25684af08de))))))) (q (q (q (q (q (q (w 0x13411189a7000e 0x5ec0b88183042e 0x248c09f892714ba 0xc4023856b0ada) (w 0xc6012801d0032 0x1adc1a585810d5d 0x1a8c34286a50d66 0x64018801d0d56)) (q (w 0x17f44fe83cc808f 0xf9c0a582730b8e 0x1a9443886af00d6 0x1aac35180590d0a) (w 0x640188025003a 0x4446401d808e 0x10a026c01d008f 0x94517852f0eaa))) (q (q (w 0x21d400c804d0062 0x271a00ec001003a 0x140409f87f105ae 0x1e62018c21909ba) (w 0x76012801d0ec6 0x2caa012c0011259 0x744dd892712a2 0x62c35340438032)) (q (w 0x59409f404d8d62 0xc04476823b02ee 0x13400e82d905fe 0x1360c180d90032) (w 0x275a02dc04301b1 0x16a035c0d90566 0x62c353834b0306 0xc417e405b8d62)))) (q (q (q (w 0x7c5304031939e 0x5fc51688d70afa 0x285c47682c30b76 0x2ab4098801905f6) (w 0x16ea03ac0d9003a 0x7416e80750062 0x13402d80d90d4e 0x7040c186b10316)) (q (w 0x451585768063 0x36410c82131706 0xacc5528bb2809b 0x36400c88bb0492) (w 0x16e02681c10696 0x1f3403ac09b0cb5 0x25c412f834b1176 0x36400c805b003a))) (q (q (w 0xf6a026c001009a 0x92c04d801d1526 0x96c06c80190492 0x10c020405b8002) (w 0x10e15c89451486 0x1f02045c0d90696 0x1a9404dc6af0296 0x16c045888d13d2)) (q (w 0xa2412d80010266 0x36400c830105fa 0x13602682230062 0x1ad202dc40d13e5) (w 0x2c7c3f8408b8a5a 0x34612c84a48157 0x11140e786250945 0x2cc406c40d78296))))) (q (q (q (q (w 0x37609882c281b7 0x36400c830105fa 0x38e06c850501bf 0x3644b4889512d2) (w 0xa24446883481cb 0x234047826700b2 0x1aac295838f075e 0x259c4118415003e)) (q (w 0x642de813f0a82 0x135400080d9009a 0x16441a40e581ca 0x23404782670512) (w 0xe3c1d7880f0906 0x105400f86ab0a56 0x642a089671046 0x37c00080d9009a))) (q (q (w 0x23e06c850501ca 0x2d657a80b50d61 0x1bcc34682930fd5 0x2d436086f50df6) (w 0x12fc06c85050032 0x3963f886a6816b 0x203c241808d016a 0x103420a841d0aca)) (q (w 0x70406c80db080e 0x38c26a8001009a 0x1ab205ac08f0d6a 0x16c43f486b10fca) (w 0x12fc01889e90396 0x36405a821d03c6 0xd0403189c081b7 0x36c36a86d10ce2)))) (q (q (q (w 0x8742de87f10826 0x12fc26a80b503c6 0x13401881c101b2 0x70458f80e4816b) (w 0x36e04780d9009a 0x38e06c81331195 0x27a40e587fd0b61 0x152444082fd03c6)) (q (w 0x15a414b8407081a 0x1414018856d1316 0x36c06c80e30002 0x10f2047c08f016a) (w 0x364031871d14fe 0xef45298162816b 0x134c1bb856b01a2 0x255c2418a1b097e))) (q (q (w 0x8643588485060a 0xe6c35a40d181b2 0x1f9406b83090d5a 0x1a1c35384bf14ea) (w 0x1340e087f111a2 0x1fa435881390002 0x1abc0a581cf0b62 0x23c10c86a501a2)) (q (w 0x34601880d90032 0x34453a84150169 0x36410c80010d0e 0x2bc35640b5811e) (w 0x16440789b30a22 0x162c35a82731116 0x16c42d9822d0fd2 0x52c4f481cf0136)))))) (q (q (q (q (q (w 0x1abc144817f0266 0x28b457482fd0602 0x1fc435380b509be 0x4e410c86a50d62) (w 0x70406c8019011e 0xd2a047c04d0062 0x36417e808f0572 0x2edc0368652815f)) (q (w 0x1b62ba801d05b6 0xb643f881b9152e 0x2d62ba80d9052e 0xec445b832d04f5) (w 0x114c21c886309d2 0x37c0218a7b0ab2 0x1034411856d04c6 0x3462ba80d905fa))) (q (q (w 0x16c435a875b0f9d 0x3b44dd81cb0086 0x1a941a58ad90d2e 0x2d406886a70d5a) (w 0x70400c82970266 0x15d4047804d0062 0x2bc06c830105fa 0x2d647e82d8815f)) (q (w 0x10042b6836113a9 0x3a457a86ad081a 0x22ec35a40d18aea 0xb54352834b045a) (w 0x36414b801901a2 0x1d6c04786a70aea 0xc40f181cb0b62 0x70402680af016a)))) (q (q (q (w 0x110c28a808a8063 0x7d437f404d871e 0x2be0e781cb08c6 0x27a205ac08f0695) (w 0x34606c8031042e 0xae406880f70605 0x34605a803101b2 0x23c06bc9bb027d)) (q (w 0x27a2047c0d1016a 0x36407b80d91332 0x882018c031011e 0x34a047c1770046) (w 0x2d4c21d40318062 0x2d60008133087e 0x70417f808f0601 0x23e55680d9016a))) (q (q (w 0x1d2068c8750061 0x2a4206806d003e 0x6400e85bb00d6 0x36409581330382) (w 0x1fba035c08f155a 0x159402d809b0306 0x1c04884390512 0x1cc18388410ab6)) (q (w 0xf6c42a8403147a 0x8b401889e90032 0x4cc068806b0d4e 0x16e35a808f01b2) (w 0xa2449581830135 0x156c2b0834d0aca 0x240419780070872 0xeb446480a7060e))))) (q (q (q (q (w 0x1a9c11689e90032 0x10402d89490d6a 0x2ab4068803100d6 0x1d606c808f0266) (w 0xc3454780ad08f9 0x22242b684cf0956 0x16c03a840d074e 0x10409580191292)) (q (w 0x2ab4068803100d6 0x2d5a02dc0d9011e 0x20041104075881a 0x15b4268884305fa) (w 0x26e01881c101b2 0xbf42b080231031 0x26c20381e70512 0x16c355805900ea))) (q (q (w 0x70400c80410d6a 0x2ab403586a70256 0x36404781330062 0x36400c86a50aee) (w 0x96c17e40238002 0xc44af834a80b7 0x203c485406b8046 0x25a44c5840d0ebe)) (q (w 0x1d601884c9149a 0x4047c24d0ebd 0x1ac0e080751766 0x4cc000843b01b2) (w 0x1ac0e080751766 0x87458d406b81b2 0x8c1a5407581b2 0x4fc109895e8047)))) (q (q (q (w 0x1ac01880d90046 0x156203805480d7 0x36403583110045 0x443a40238062) (w 0x10ea04dc03100d7 0x141c18040a78262 0x2a606c8131011a 0x17d2056c21915d1)) (q (w 0xac407080e70026 0xf0c06c8131027e 0x2a4053830d00ea 0x3640988757015a) (w 0x1d5c24c89150d72 0x26c01884dd0262 0x364011834b015a 0x36401187cd0002))) (q (q (w 0x8e12b86aa8027 0x1a8c06984e10695 0x141402140318026 0x10e06c80310566) (w 0x1f419788c90d55 0x208c2ad87ff10be 0x204353822d0256 0x6435280430d6a)) (q (w 0x14143b789490d5e 0x42bb84e70062 0x4c35180d90a6e 0x18404384a280eb) (w 0xc3c22d83f309da 0x504058805907be 0x186c3ef8b9f15d6 0x191432085c90ea2)))))))) (q (q (q (q (w 0x111403a852f0a32 0x42bb84e70d5e 0x1acc14482010f9a 0x29fc35880310a0a) (w 0x1ad404086a7045a 0x1dbc35285370086 0x36400c80130d46 0x141455880d68087)) (q (w 0x36400986a30062 0x26bc35140318086 0x18603f86a28087 0x1ad2009c0310026) (w 0xdf40af40318a52 0x1f61be858c80eb 0x12d2043c9530d69 0x59c04dc6a903fe))) (q (q (w 0x22bc03483d4814f 0x1d5c3af8b548153 0x3460098732815b 0x170206cc0130add) (w 0x48434240db8026 0x18c23140df8cd6 0x38e159896281c3 0x3964f481331491)) (q (w 0x1ad2073c52f14cd 0x8ec35a40eb874a 0x3c629386b481df 0x114a079c52b0d69) (w 0x4c17c40f58a26 0x3fe289824a81f3 0x1ad2080c5130765 0x14fc35a41058a76)))) (q (w 0x4260098552820f 0x1ad2085c3a90d69 0x4c27b410d8a46 0x44600984f8821f) (w 0x1ad2089c2410d69 0x4c17a4117848a 0x48600984fc823f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,223),(1,12550856877),(9,129),(10,102816082436129),(11,13208985781440458014807),(12,1581239),(13,71939572589096243238879400),(14,14362878139),(15,133605495619799),(16,284754017687192385712879280150),(17,13208832584277813551151),(18,1974432),(19,8855473104801653456929),(20,56522004955947568431063127),(21,7896026202251344158823),(22,960732746783178471124440047654),(23,11437373171306787553299),(24,134155586650226),(25,1630361895557537869),(28,2596433188423626103368691254378534),(30,16712097961),(31,1612345298024603689),(32,136905506693306),(33,1121502422168338478),(34,8634112156672665083962),(35,1974503),(36,70730646931632092510421006),(37,38689869460746877939703822),(38,97863179329587),(39,14765613227),(40,126458267304136),(41,12618662943985624604694),(42,126034759864846843623465015),(43,122060220375185),(44,117659959230487),(45,106115020251312),(46,111834272426527463511351346),(47,8966135553199758074039),(48,1925166),(52,1253521),(53,1925351),(54,8818525558067355336860),(57,1035949974516023505),(58,4169428079252425007121),(59,4722659242686699274265),(60,4021867634162894471208),(61,1974447),(62,34155991619645371098333201),(63,1925295),(64,133053457752237),(67,842266599142613106),(68,64079857652130375701569672),(69,124258908258418),(70,122059750908057),(71,122060623323281),(77,1080969473349320736),(78,9150684070826116391064),(79,1094507216039018711),(80,9187320822455069933703),(81,16712098023),(82,133605495595217),(83,9150666030035837780000),(84,12886179873),(85,73148904471277021301194926),(86,1085489566725644433),(87,747788327763868571996120236046),(90,1581201),(91,136904970092658),(95,100615582834826),(96,106114617442457),(97,1017933926738837618),(98,7932924208295196278922),(101,100616656707630),(104,11806425149670160793647),(105,238),(107,1121528264315469992),(108,62129386946608),(109,428),(110,74960522092585459421348001),(111,83572547919905),(112,8486322008206566809615),(113,16711688373),(114,1121502422234423311),(115,16175161461),(117,120410953375858),(119,102816485367922),(120,134155586912370),(121,134154512908402),(122,15705333875),(123,106113676992527),(124,1441187618644951072),(127,819754100241612915),(128,981901281160478835),(129,13356433560113716355119),(130,16712114290),(131,16443416690),(132,1693419988130267192),(133,118211661160562),(134,134704335839346),(135,1657386792527921232),(136,1657386792527921200),(137,102816619585650),(138,1094477526070386822),(139,102816350888050),(141,85772108693537),(143,1441187618913452064),(144,1657386792259289136),(154,576496490189815840),(155,8782600290678451883182326737420302),(166,1540287703315832914),(167,6125540256393235927987932551790632),(169,995401631863668889),(177,15705260107),(178,14429855917),(179,136352328237113),(190,4722884447410435317786),(202,113648177664733993184927800),(208,4722884455657577693222),(210,8892389113697733558444),(212,71939720181063231424790694),(215,13429720619805338624043),(228,11142342363015744405542),(233,16712040562),(240,1504261105521393678),(246,136901479989416),(252,13577380161132188672017),(255,131951059542065),(269,16175161544),(281,34456636623030742931537938),(283,1094475326912929942),(287,16175030477),(289,133603213631627),(319,14899478685),(331,128657760198813),(340,131954281414705),(346,136905506594969),(368,6899915547366716153995),(397,8855301932278463569979),(399,136905507037415),(418,131955691233424),(420,1094503916833038551),(423,8634076146023963771018),(427,864770297587687439),(431,132506923409581),(436,435806883542358030672054009992),(437,576496490458251296),(439,120410953146515),(440,183623811153934),(444,132503701938349),(447,73148646198845036336513074),(449,584378429263391017159820189743),(463,136349642924089),(465,133605830877365),(470,73148498588877949735952584),(475,112443752355270242096021554),(477,121510397894811),(487,1540279456911474710),(488,1540278906820018198),(489,1558295504352788506),(490,105563586494497),(500,4722911466257004249113),(501,576527280542253112),(502,3539072),(503,3408000),(504,3473536),(505,1504264402646474766),(506,14430109856),(513,1049465171914449106),(520,16309248213),(521,1794256),(527,14832697501),(531,1085496717980942540),(560,59822521210098784730594229708680224808),(564,4722884429266077171738),(583,916146356987535491015058538524),(587,1080992019110232231),(601,576524531696156754),(603,73450729886136376067539078),(619,9187564047073665196177),(620,3383424),(642,16712081601),(645,1121528814205984944),(658,4722848401019082522671),(668,1666466566462398514),(670,133603213615258),(680,1121499123901980838),(696,9150404786065225777184),(697,576487143736950822),(700,544997684231733304),(701,544971292731113504),(703,213856219643910),(705,224853617901608),(706,222652312666118),(707,213308745809960),(709,3449143),(712,3547451),(718,220455571390504),(720,13208337187768711438383),(721,164380478373928),(722,16712097976),(726,164378196393990),(730,2482304),(740,3547447),(742,4722830383871055749134),(745,13208332681418425950255),(750,3547457),(751,8929174493463661822102),(753,4722848424660730306640),(754,3514715),(760,3514703),(764,3449175),(766,3514711),(775,7627097208897392872371151748735037),(776,4722830383870988599310),(777,12766236898774324273178),(780,3449191),(781,3481959),(792,96718788228419618752167965),(794,12618090917005437362198),(797,15772475607),(799,3449203),(808,3449209),(813,8191322758107861770392),(814,106114751733806),(816,3440768),(818,4722884453457749278807),(822,864786795631353905),(836,8486484144393913065499),(837,7084369463005371957271),(848,16174997679),(860,132504104575136),(861,508942495779250208),(876,108203325485551235583762519),(887,118207566995527),(888,132504104591520),(894,1794208),(895,8855473083357954695207),(904,13208413754460270542886),(905,299615645461891771489036132384),(907,13872496542763753201752),(908,11437765008663691845682),(909,508942496047685664),(912,120960977477777),(917,16040943662),(918,11142297321521979711530),(919,133603213631658),(920,11806425149669892284448),(922,4722884429816101527578),(924,11142315338119512449038),(927,11437526296992653131814),(928,126457864577158),(934,869289297358094489),(936,3481935),(942,3099395317540793450536),(943,1810632),(946,3481903),(947,132504104632497),(949,576522881690099729),(950,3547439),(953,14832853192),(954,4722659247634904252433),(955,106115221585966),(958,842269349062525062),(959,111829881547431942942285874),(962,136905506963634),(964,3416411),(969,16712098024),(974,15772475506),(976,128650578813027),(980,1117025214175502509),(981,136349643120727),(983,3481969),(986,8855274904080005603375),(990,102816753819802),(993,16040878255),(994,1918659564040838266886),(995,32340684347767820887670790),(997,12766200861177051578427),(1000,1071985919098314891),(1001,96718529974000387191210001),(1002,132506923581610),(1004,1802357),(1005,105565331071033),(1006,14765433011),(1007,3481963),(1009,11585073225236054728730),(1012,3416427),(1016,1053945129088696492),(1019,1085497268072218825),(1023,1121530463741853896),(1026,1914056233065988110),(1027,73450582469827367951351990),(1029,8966158069546815512711),(1031,16174973137),(1033,1094477526070509718),(1034,14899847328),(1035,122060622995601),(1038,133605361377430),(1040,16711909490),(1041,1999067),(1045,1094498968359362743),(1046,16712081522),(1055,1099011914909311159),(1056,9187478466036227449016),(1063,869291496448458889),(1064,15533194368767754649647),(1068,122060220809351),(1069,136905573720217),(1070,136904768413865),(1071,119857236893723),(1072,1094503914618151085),(1073,15906619597),(1075,16175161566),(1076,13208413754460270772294),(1078,74962330125735402235445422),(1080,16174645368),(1086,1094495670428688586),(1089,1121528814205984976),(1090,96718234826095207838384153),(1092,14765711568),(1095,195164521971718),(1096,1085489570752209041),(1097,1360182748199043086),(1100,6125540257300004097690147737665578),(1102,133603213631642),(1105,12953321521),(1106,576496490458316832),(1107,4722848400468722704410),(1109,1666466560019808338),(1110,1080985970655518864),(1111,105563586428961),(1113,999917328870367370),(1114,1020120928945452853645913292880),(1122,4132561606655254822952),(1123,15503966383),(1128,132507124990128),(1135,122060220317767),(1136,198465338834984),(1137,1085489568872742976),(1140,132506050601113),(1147,14899454097),(1152,8929224050653896777929),(1153,8929264585249767743689),(1154,75264672211556758523109576),(1158,1094477526137757862),(1159,8929061901822569136274),(1167,9187577553475172229330),(1168,616564265785070723021716136110),(1171,1089973926376145066),(1174,16175055008),(1177,136904701305001),(1181,8892393620597372199057),(1184,1067475172176052429),(1185,1121529911972421813),(1187,1090003616747200673),(1188,136905305669845),(1198,9150675063626861543596),(1199,16175161520),(1200,15772319944),(1205,136902151151792),(1206,2332704912893443004169322554933273),(1209,12953518129),(1211,576519582752784426),(1214,32038674276311596202786826),(1215,102816082509963),(1216,1085496717980688557),(1219,1747432393037717551),(1220,1819489987075645487),(1224,1630361895557619754),(1227,106114953076896),(1229,133603213394067),(1233,136355684114605),(1234,12550750355),(1235,1103514961828012178),(1238,1950085030084952078),(1242,73450582456316567458594962),(1243,6125438744705404038538038238920710),(1245,136905305702581),(1249,133605830647955),(1253,11437499272096421175334),(1255,132504104665261),(1261,8634058074443668545626),(1264,797207507151290400),(1265,1558374120105402394),(1268,9664061455),(1270,1657386792259166225),(1271,13355960682153648021546),(1272,3408064),(1274,893021),(1278,15435751495),(1281,136355684122804),(1282,13577884581334226894896),(1288,995415378779332754),(1290,15772401839),(1294,73148867591322213893497014),(1295,1504261105521393734),(1298,8670987648018593210506),(1302,16175194339),(1303,134156526633132),(1311,14228791441),(1313,130304208887976),(1315,13577348635934797389872),(1317,14430027926),(1321,1053963273782313164),(1323,8929278100444950724658),(1324,16712040629),(1326,136902151110825),(1327,132506051117268),(1329,16712081580),(1330,1094506113641406611),(1333,1639371844329496620),(1334,1089973926376087722),(1335,13355929156955920621615),(1336,13208386729564038815782),(1343,12953329680),(1344,106113677533265),(1346,14698094737),(1349,15503941807),(1350,132505916891348),(1351,120960977551514),(1355,1933531),(1358,16175128791),(1359,136355684163757),(1361,136905506963666),(1364,842273747646120104),(1369,122060556214429),(1375,1094477526137757831),(1376,6899911046515666509959),(1381,136903225057464),(1385,118209782145048),(1388,131951059410991),(1395,15503081578),(1396,106114684625049),(1397,11437499272096421175318),(1399,101716906573991),(1401,75264524642109965081100456),(1403,16175194158),(1415,747805852612901954708832616486),(1417,6863017558368784269427),(1420,1914089222441812010),(1422,122056529387665),(1423,133057081778349),(1427,122060019073169),(1433,13872496542763753201720),(1435,7504788693721075031186426613301288),(1438,950361788171845811),(1440,1933469),(1447,7261399777570449922909246547361830),(1450,122060555886737),(1454,1360122824748253201),(1457,13208332681419566800943),(1461,9187573047676253159636),(1462,136905506586796),(1471,119857237680263),(1475,16711852216),(1477,136905507037357),(1483,124259109585010),(1485,1990869),(1486,108203104088588605979025455),(1487,11437819058456290058278),(1492,134156526633141),(1494,11142887365099632590862),(1498,133606770819253),(1502,16711606453),(1518,1080995317913796655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ad2091c51308a1 0x204c35a412d9056 0x51600983e88277 0x13620a8cb9b0d69) (w 0x4c1f541558026 0x56600983ec82af 0xfba0adc0130cc1 0x4c1f8415d8026)) (q (w 0x586289890082bf 0x1ad20b8c0130cc9 0x26d435a41738822 0x5de289890e82eb) (w 0x1ad20bcc0130341 0x4c259417b9336 0x6063c286b482ff 0x1ad20c4c513153d))) (q (q (w 0x20fc35a418f957e 0x66e39786b4832f 0x280a0d0c90d0d69 0x144c4ae41b18a26) (w 0x6ee4a186b4836f 0x1ad20dec8610d69 0x4c29241bf903a 0x746009836a8397)) (q (w 0x1ad20eac5a50d69 0xc7c35a41d98746 0x776009857283b7 0x17320efc0130ae1) (w 0x4c39a41e78026 0x7be5da86b483d3 0x268a0fac0130ed5 0x144c58f41f78a26)))) (q (q (q (w 0x806009877483f7 0x21b2101c4b70d69 0x144c2ef42078a26 0x82e4e186b48413) (w 0x1ad200fc01f0d69 0x4c308420f9016 0x84e40386b48423 0x1ad210ac87d0d69)) (q (w 0x2e2c35a42198486 0x5f6009817c843f 0x4d2110c513124d 0x4c09b41358026) (w 0x89e28983ac826f 0x1ad2114cb6b0d69 0x1e4c35a422b9546 0x8ee28989468463))) (q (q (w 0x16d211ec513134d 0x4c23442418026 0x91600986308487 0x1ad2124c01312ed) (w 0x144c309424b913a 0x94e00985e2849b 0xdfa12bc5131439 0x45435a42598a26)) (q (w 0x9760098a04822b 0x1ad2130c51314ad 0x144c536426394ca 0x99e5b686b484cb) (w 0x240a138c3490d69 0x4c45242778a26 0xae009802a84f3 0x229a0fcc01303f1))))) (q (q (q (q (w 0x4c0ca427b8026 0xf601e86b4832b 0xa2029c51300a5 0x4c4f040298026) (w 0x1de009807684fb 0x12a140c53d0d69 0x17c35a404b8026 0x206289808080bf)) (q (w 0x1ad2009c0130071 0x28c35a4039813e 0x28e05286b4813f 0x2aa020c0410d69) (w 0xad435a40a58a26 0x8de11b86b48157 0x1b5a142c66d1125 0x22b408042878636))) (q (q (w 0x5ec3be82dc8533 0xa7e075834e82f7 0x2c62150c28f04f1 0x175a152c15f088a) (w 0x5e436942a782aa 0x1e8453742ab8daa 0x29c2158c6af0d62 0x17f406d42b388f2)) (q (w 0x1afc1168258856b 0xade32383b684b3 0x2d5213dc22d04f5 0xe3c07842b98002) (w 0xb06207801e857b 0xb0e20e80011565 0x57a162c001118d 0x135454b42cb8c36)))) (q (q (q (w 0xb4e03181e6859b 0xb560f182050d46 0x24b2174c3891275 0x2bca175c0010232) (w 0xbce09c850b040a 0xba400f84770045 0xbd62d086de8047 0x273a17bc4d51681)) (q (w 0x141409c813d01ba 0x7a206ec2690d72 0x52c0ee41e985ce 0x188c23083b685f3) (w 0xa342ce85830c8e 0x70c02542fb8516 0x101c27086a31322 0x9f409a856d11a2))) (q (q (w 0x13ac36a86d105f6 0x186417584d50356 0x57c3ef815b0c7e 0x7ac5a742fd859a) (w 0x64c00d41eb8296 0x1a8a00dc13909c2 0x4d413e801b03d6 0x18640d5826909d6)) (q (w 0x146411282fb02b6 0x13ac17e85690a5e 0x186417584d50356 0x109a09cc15b0c7e) (w 0xb5433d41eb86be 0xb5626a88d109ae 0xe0c24689050805 0xa40c186ab03ba)))))) (q (q (q (q (q (w 0x52c16a857504ca 0x101c29785430d46 0x1bd42b6856906f2 0x9a409c8445008a) (w 0x48c0f5854b09aa 0x60c1104029859a 0x1b8422286e11322 0x7ac01486dd0d9a)) (q (w 0x1f7c091813d04d2 0x1abc16680dd02be 0x7a436f40298312 0xbea022c6890d3a) (w 0x3b40c187d513b6 0x9143f182cf0522 0xbac0d584eb05ce 0x16442ee822d0246))) (q (q (w 0x56c31f861902b2 0xbdc06e8029008a 0x14bc12c4139859a 0x90c0c187d50ad2) (w 0x9a409c86dd01da 0x48c16680dd09aa 0x7ac24741398052 0x4e426a85690a5e)) (q (w 0x8b40ad863f008a 0x37417b81230052 0xe1410d4029859a 0x1354179888301ea) (w 0xa613480290312 0x1c0c01182010d01 0x8e0ad86190dce 0x127413e83570091)))) (q (q (q (w 0x11413e88e2808b 0x11dc174851102ca 0x56c32880230212 0x429782eb059a) (w 0x1d7c3fb87a90d46 0x15b42b483c1101e 0x37401484d503a6 0x74c06e826902ce)) (q (w 0xf52011c4d50052 0x3540104029883a 0x1a9c07680b912da 0xe1c1fa86ab003a) (w 0x1a14356811b0d2e 0x101c08c840d0ebe 0xa400c86a5083a 0x50407a84708043))) (q (q (w 0xaec2e48b9f03ee 0x22400e81590512 0xccc196833504ee 0x1ae43af808d004e) (w 0x40108119027a 0x64352840d082a 0x54c3a64027915e 0x9c45780210232)) (q (w 0x840008816804f 0x24c0df4021804e 0x43a013c1750186 0x4143ff402986ee) (w 0x126080801e808b 0x7740ac80e11359 0xa8c56085508113 0x78c4af408d827a))))) (q (q (q (q (w 0x25f2049c29101f2 0x7c41040b9835a 0x23604680a081ab 0x1074050c0010875) (w 0x15e216805681bb 0x38622d86ef0a39 0x1aa2076c7dd01fd 0xaa412e40df81be)) (q (w 0x47608e82448237 0x19603380650afd 0x4e6371828704f1 0x10ea0a9c42f053d) (w 0x98c2bb40a38146 0x28e051843e82cb 0x23da0bac42d07b5 0x421f41d38002))) (q (q (w 0x7a628289ba83bb 0xa5a024c0491421 0x10b410941eb8002 0x84e46f871083ef) (w 0xa0a10dc2cb14e1 0x456089818f022a 0x1aaa0c7c7ab0af1 0x174355405380a6)) (q (w 0x53429782bc8487 0xec168414d8e2e 0xbbc167403b859e 0x5642c5859115d6) (w 0x22a12cc22d02b6 0x4c152426381de 0x9f62178a1484ef 0xb042078161083d)))) (q (q (q (w 0x23c21d4287887e 0xa1c21d408f885a 0x8421d4287885a 0x8608c8287085a) (w 0x84051c42d0145 0xe3c04540218232 0x26604c81008117 0xb40c2826b059d)) (q (w 0xbbc09b80650b0e 0x1db4178828d0516 0x340078178805b 0x3e0c986a2801b) (w 0x2d8c13a82230099 0xb9444c404d8296 0x1abc0b886ac826f 0x81400d41718d56))) (q (q (w 0x22e111808a8037 0x4720c9c88f0895 0x1ec351411d853a 0x9ae0008866840b) (w 0x24a143c2c50d45 0x5041094297854e 0x84e00083db0412 0xb242518a6b0491)) (q (w 0x160c317864b076e 0x56c31f82e305ca 0x5b40b4821a8493 0x111413c81350492) (w 0xa7e000889082d3 0x291c09081b300f1 0x11e414a829b05da 0xa625f802880f3))))))) (q (q (q (q (q (q (w 0xce01984c1021d 0x14bc2b380290871 0x176c32887af1666 0x423c811f0bb2) (w 0x15b4307856a8053 0x40948b26823f 0x4a620682708243 0x6ce000811904fd)) (q (w 0x3e614681fd01f1 0x257a0fec0011241 0x6963ea81a5036a 0x40758105123d) (w 0x9c61c788aa836b 0x33213fc7d90a31 0x41ef83d90216 0xa5639c86b0819b))) (q (q (w 0xad436986350da1 0x52c00985d28547 0x186435782b1088a 0x62c0ae87e902b6) (w 0x141437882068027 0x110c0738518840f 0x448f40e7840e 0xa9e0fa86a2840f)) (q (w 0xaa60c08b3d0455 0x504538854d1395 0x1a8c28c820d0352 0x1a9c00987a1045a) (w 0x18640ac85c90d5e 0x8c438815b0c7e 0x4e0098af68353 0x10e2106c00107b1)))) (q (q (q (w 0x442c42b58002 0xaf600088148577 0x218a0b0c00102c1 0x44a042c18002) (w 0xb3600084028597 0x2102168c00114bd 0x432d42d58002 0x89e000822685d3)) (q (w 0x2c9a176c00111d1 0x445942f38002 0xbee0008b1c85ef 0x2b2039c00100e5) (w 0x414c40ad8002 0x600081648533 0x1a40b2c8a304b9 0xbf635b86b308f2))) (q (q (w 0xbf4015808f02c9 0x11e400c81550c66 0x59635b86b30d5e 0x59453f807f054d) (w 0x1adc35986af08f2 0x130c194875c80ff 0xfd41bb810f116a 0x17429885330d56)) (q (w 0x51c43480330a32 0xacc3d0822d0dfa 0x18cc35884790d4e 0x56c31f861902aa) (w 0xce357815d0fd2 0x19ac0fa80c10d45 0x28c01540c180d2 0x1abc23c80330182))))) (q (q (q (q (w 0x2c407040338032 0x17243d0822d15d6 0x56c31f861902b2 0x42c12380308183) (w 0x1aac06081ef03ee 0x15e40ca87ab0a5e 0xcc09886850526 0x1fc22781550c9e)) (q (w 0x1acc35786b708f2 0x79a019c0190d4e 0x2d40308ad913d2 0x1540be407f8d5e) (w 0x1e84116827e80ab 0x6420681e90552 0x25414c40c18d4e 0xc3c525820d0082))) (q (q (w 0xdf41298a1f0d56 0x2d433580c10d5a 0x113c35986af0d62 0x56c31f80db0be2) (w 0x1fe019804180fe 0x25633887b505a5 0x1ac435380130351 0xf4c04587188027)) (q (w 0x1ab40b1885f00f6 0xac1498013004e 0x94098812b0d0a 0x36c0ac85e50b92) (w 0x6435386af0d6e 0x141403f826b089e 0xd144b0401380fe 0x1e741fa808f02c2)))) (q (q (q (w 0x15406e885e804b 0x1ab40ae80250d56 0x963ce86a70dfa 0x8b40a2863b0d55) (w 0x4c434286a70f3a 0x4c012c6b7004a 0x2b644f48bac804f 0x2a2c39080558d46)) (q (w 0x1ee0ac876d081a 0x1f2c35184070205 0x5743f482c3058a 0x36c2f2807b0d5a) (w 0x4c01386a70d62 0x1ee0cf86a2804f 0x1a8a03fc1c1034d 0x704037408b833a))) (q (q (w 0x3060eb86a280df 0x1a8a070c7c30d45 0x2894351410392fe 0x43e0e082028217) (w 0x1a8a095c1c10349 0x31435141458d42 0x51e0e087f0818b 0x1a8a0b2c2e10d45)) (q (w 0x2043514015802a 0x2960e080a48103 0x1a8a0bec1c10509 0x5ec351401b8036) (w 0x67613e86a282f7 0x1520cfc1c103f9 0x8435540558382 0x69e0f782a8834b)))))) (q (q (q (q (q (w 0x15b2019c26b0065 0x9426480e70476 0x1e74116815b0c7e 0x102012c6a70066) (w 0x96012850500d6 0x4e0098047004d 0xa1c012824100a9 0x141400980b50082)) (q (w 0x4e00c86a50026 0x1a5a012c02f0059 0x9e404d82e703a6 0x1aa414b80278d52) (w 0x4c353826902ce 0x19ac0ff807c805b 0x208c34b81070242 0x1acc23c802905ce))) (q (q (w 0x3740544029881a 0x4c01680338232 0x14e4166402d8d6e 0x99a020c5610abe) (w 0x7a03ec21f0156 0x26da054c821036a 0x52c13a802f017a 0x1cb401b80b88157)) (q (w 0x2cda05cc6d303ce 0x2e411682e50156 0x1c6c07c86bb04aa 0x1db40aa85d703e6) (w 0x56c31f81590b92 0x64404185ac8157 0x9cc01b800b035a 0x79c39689cb04de)))) (q (q (q (w 0x50c59b40838296 0x8b417289cb05c6 0x7cc06880830da6 0x37600986a88173) (w 0x20e0f9808301a1 0x9637f80251395 0x1a1420e81250141 0x10435540a18d2e)) (q (w 0x1aec05580d18512 0x56c31f854b093a 0x8b435486b3005a 0x2ae03080130d4e) (w 0x1d434580690ce5 0x9d414480410d56 0x1b7c371814b1396 0x18fc0ac85c904d2))) (q (q (w 0x2e1a020c22d02b6 0x20c04a8a3f0512 0x1b4c36686d703ba 0x5542eb849d0026) (w 0x1840ac85c90eda 0x1d60558119005a 0xbc13a800b0afd 0x2cdc2c3814b03ce)) (q (w 0xa2c01d82cf030a 0x7cc05c82ef051a 0x104012822d034a 0x4c05581a500ea) (w 0x175c2a5849d04d2 0x16442e4876d02aa 0x1840ad863f02b2 0x1aec17a400b805a))))) (q (q (q (q (w 0xccc0ee81190272 0x8c4144841d08ee 0x110c0ea8821008a 0x56c30c800b016e) (w 0x9ac016801300c2 0x52413a400b80d6 0x7cc0884025817a 0xbe22286ae805b)) (q (w 0x103413f800b0d62 0x1a9c116815b0c7e 0x4c0b380268077 0x8b4121402784d2) (w 0x9c103815b0c7e 0x147428c838f0a5e 0x18fc11686b1005e 0x2c01d86a702b6))) (q (q (w 0x1dfc13682aa804f 0x1b5436882a30626 0x692017c00b0da6 0x2c0ad863f00ba) (w 0x18fc37e802f045a 0x9c0d2811902b6 0x167411782b6804f 0xa1c013402f8f8e)) (q (w 0x221417380a0804f 0x1acc0aa85d70e36 0xee01380dd0d4e 0xb9405d81430f89) (w 0xd412c81c905c6 0xa540c5827b0396 0x8b4012876d0d62 0x69400581590b92)))) (q (q (q (w 0x37435386b303e6 0x69a012c03b004e 0x9e012800b04d2 0x18c1be849f06e1) (w 0x1a5a01acb5d03f2 0x29c0ef812105ce 0x54406e86a70026 0x113a01dc269004a)) (q (w 0x2c0128027013e 0x2e00980330076 0x107414f4025840a 0x9143358697004f) (w 0x5542eb82eb0fa6 0x9a435381670d6e 0x9406e800b0026 0xee470847e804b))) (q (q (w 0x94005802314c5 0x9617688ae8017 0x6ba020c1b3115d 0x153401680d906b2) (w 0x185c31784470a32 0x18fc0a785830592 0xb9414d86330eda 0x5540ac815b05c6)) (q (w 0xb60f9871b0d76 0x1aec3b682e3026d 0x1160f981590e36 0x67a02ec00b0d49) (w 0x5045894063890e 0x5041b7817680eb 0x1ac436c821b0d56 0x1abc35b847900c2)))))))) (q (q (q (q (q (q (q (w 0x1740af861b0d66 0x5c403487aa8107 0x186c04182130d56 0x27b4335805d02be) (w 0x55431986b708f2 0x4c35486b30d5e 0x9e4206811e8107 0x1b643558ad3053a)) (q (w 0x1aa435b80610d62 0x55432786330d66 0x57c30d80130d5e 0x1a5a04ac08300ba) (w 0x14c569811d00ae 0x19ac04180b1012a 0x175c31985fd13da 0x1acc0aa80db08f2))) (q (q (w 0x1abc35b86a70d52 0x15aa029c05d0026 0x18fc15a807304e2 0x1ac4222840d02b6) (w 0x1ac2041c6af033a 0xc3c0a0806102f2 0x1740ba8a4b0412 0x10743e586a6812b)) (q (w 0x4040398889080e 0x25406480611292 0x14c02e80db0bca 0x1a5a041c6af0106) (w 0x11dc2b08289048a 0x1ac4222831308b6 0x17740af861b03a6 0x1d204ac06102b2)))) (q (q (q (w 0x27f40bc8bbd0512 0x25400986b10136 0x20c35580dd0d4e 0x1abc029805d00c2) (w 0x31c1cf802880a7 0x1eaa014c6b7037e 0x5c221814d150a 0x27b433580290d56)) (q (w 0x1ebc30d864f0bfa 0x57c0aa80db08f2 0x4c35b86a70d52 0x208200bc05300ba) (w 0x14c00b8029881a 0x1a1200bc6b30d5e 0x15c15c8697023a 0x4c353801f0d52))) (q (q (w 0x63a02bc1590bba 0x17603486b7073e 0x27b433580570d56 0x1acc0af84790f5e) (w 0x14c00986b70d52 0x14c06a4057802e 0x5441144075802e 0x15c030844f00ea)) (q (w 0x5e3578053002e 0xfca029c0690cd5 0x19ac12e817d08ae 0xb9c34b81d313d2) (w 0x1abc35981f30e36 0x1d943a880dd0d4e 0x5c009815f0f5e 0x7745c38a3e802f))))) (q (q (q (q (w 0x5a02bc6bb0512 0xb45734075850e 0x1aa422a80450316 0x4c00586b70d4e) (w 0xb6359801700ea 0x74c02b812f0d05 0x1dc0b581cd13d2 0x1aec0f9815f0eca)) (q (w 0x15c59b8ae680af 0xb9c172818b0592 0x1a9c38d804505c6 0x5c22a800b01ba) (w 0xb40ad863f0a96 0x69200bc6b300ea 0x4c35786a900ba 0x18cc08d402d802e))) (q (q (w 0x1abc23c8155005a 0x1ac016c0130d6e 0x5c0e983d4808b 0xa1a02bc0690026) (w 0x1140af876500aa 0xb6359802d00ae 0x216c15c83c105e5 0xc32022c2fb07aa)) (q (w 0xabc1a28acb057a 0x46400980df03ba 0x2c00b86a5005a 0xb408c8013008a) (w 0x2e00580170d4a 0x9c0054017808e 0x116102800a805b 0x114176839f0401)))) (q (q (q (w 0xb433586a90016 0x4bc056402d8026 0x7440f8866b00ab 0x1a9c35482e70016) (w 0xb9c13c839f0026 0x1a9c354802d0d2e 0x92016c013008a 0xb4009800b00aa)) (q (w 0x37c01383d4804b 0x4c016800b004a 0x72c12888c4804b 0xfc2538249067e) (w 0x1e84158818b02d2 0x298c09581ab0d62 0x1a9c2a5800b09d6 0x27c43f486af0d52))) (q (q (w 0x48c0af861b0026 0x2c4168045004a 0xca005c017004a 0xb1c005c00b0026) (w 0x5e11e8a2e8027 0x994012c0e30085 0xb7400540278016 0xfe11a800a805b)) (q (w 0x2a021c2390015 0x664005404581de 0x1760d1800a80af 0x2a03ac07b0015) (w 0x3ec005407b81fa 0x25616b800a8107 0x2a04dc2d90015 0xb6c00540a185be)))))) (q (q (q (q (q (w 0x2b6089800a8157 0x2a007c00f0015 0x45c005408b8116 0x2f6096800a8173) (w 0x2a063c13b0015 0x26940054087810e 0x356081800a8193 0x2a06cc10b0015)) (q (w 0x2aa400540dd8f7a 0x39e0cb800a81c7 0x2a077c19b0015 0x4c58740f98342) (w 0x3f60dd800a81f7 0x2a081c1bd0015 0x83c0054107821e 0x43e10c800a8217))) (q (q (w 0x2a088c2210015 0x92c0054113828e 0x46e0b2800a822f 0x2a08ec2570015) (w 0x260400541218aa2 0x4ae132800a824b 0x2a00ac0150015 0xa0400540038006)) (q (w 0x17e02f800a825b 0x2a00ec01d0015 0x29400540818102 0x1b6036800a814b) (w 0x2a00dc01b0015 0x234005412f82f6 0x6000800a811b 0x2a08ac1150015)))) (q (q (q (w 0x4c119400b84c6 0x30c04a81528027 0x4e60828a2e826f 0x48209dc3f71041) (w 0x1ab20a0c2ad0196 0x50e35886af13de 0x51e0af87df0306 0x52639587d101b1)) (q (w 0x536352857b0d51 0x5e06480170135 0x35406c412b8256 0x252404c40d58292) (w 0x48c06a409982ea 0x26087800881ab 0x366102800f0271 0xb4206804f151d))) (q (q (w 0x16e02d80fe809f 0x13c087c0d5028d 0x43415d4139805a 0x74055809d025e) (w 0x4fc32e8ae900ea 0x27609c800f025a 0x47c034801f0055 0x1f6c35986a904f2)) (q (w 0x18cc35786b7014e 0x27402781550c9e 0x53435b404f8272 0xb4102804e813b) (w 0x29e160811c809f 0x81408ec40d0ada 0x57c3ef814300ea 0x26a03ac18300ea))))) (q (q (q (q (w 0x1d4041840d01da 0x20400b4083809e 0x81404180d500ea 0x1acc3ed8194802f) (w 0x193c411852f0d6e 0x5c09b801d02aa 0x13c03d8061089e 0x8541b08a5280f7)) (q (w 0x20e075840d0ada 0x15b408682cb14a5 0x1ec04d840d1046 0xb4203dc01700c2) (w 0x1ec00b840d02e6 0xa243bb816680f7 0x2c078852f032a 0x1ab40b183d3071e))) (q (q (w 0x113c00b81450d66 0x55432780db0bca 0x18402780e900f6 0x278c20382b48017) (w 0x94c1bb80db0bca 0x1ec35886ad0d5e 0x1aac030804f01d2 0x8400e400b8016)) (q (w 0x5c00a8040802f 0x3c012400b8016 0x9601680158016 0x5600a80270015) (w 0x34c070813b0455 0x9e0058015004a 0x58c1e9838f0455 0x3a406d85e50d5a)))) (q (q (q (w 0x9c01280d301c2 0x56005801500c2 0x21c2012c0610239 0x2c2a580250036) (w 0x58411380728037 0x9e03a802c804b 0x1cc01283bd0ffd 0x46c17b402582c2)) (q (w 0x40407f82d5027e 0x2524048805114b2 0x20404c8025014e 0x9412686aa804b) (w 0x3544f887890016 0x9c074801b002a 0x2c0148015840a 0x208404380488037))) (q (q (w 0x1cac06c822b02a2 0xb2012c0d301c2 0x6c01240278306 0x2082012c00b002a) (w 0xa611581510092 0x38400d80250416 0x2e005801501a6 0x561ea81d301bd)) (q (w 0x2ac01f81b70159 0xb400780610016 0x50400781ec8037 0x81400d802d0016) (w 0x2a5c16084da8037 0x43c007c00f00c2 0x34c06080c4804b 0x2c007802500be))))))) (q (q (q (q (q (q (w 0x2540458061089e 0x6da007c2050036 0x184007809b007e 0x65200dc00b0006) (w 0x55432780f90512 0x94065813e804b 0x2b401881d90a5e 0x1acc22780030036)) (q (w 0x6e10280610016 0x38a007c00f0135 0x6c0a0800f0006 0x2ba005c2870016) (w 0x3e0af876513d2 0x60c0078127132d 0x4cc42783688037 0xc607f80aa804b))) (q (q (w 0x1400d806f0049 0x4fc00782170062 0x60c005805d00ae 0x44400580d317ba) (w 0x3e428815a800b 0x6e0d881b9036d 0x1acc0f9872d0d5d 0x1aa40af87650d4a)) (q (w 0x88c05040258016 0x1600286a88063 0x1060d685a301f5 0x1abc35280270e59) (w 0x57c3b2800503e6 0x9ba002c6b30016 0x1fa027c2250516 0x1d9c07f895f000e)))) (q (q (q (w 0x1e01680ab03f6 0x6c2028c26b0009 0xc2030c2a5097e 0x52c030826f0306) (w 0x1a9435b86b10fb6 0x1440ad858b0d5e 0x1e0058005000e 0x152c352802310e1)) (q (w 0x842002c005000e 0x8bc050818300ca 0x61c01d40078446 0x8e0f3821102da) (w 0x60c35789730e59 0x1d94002802d01ba 0x722018c00b02be 0x1c6c398828d0082))) (q (q (w 0x1aa40a5803b83e6 0x93c01886af0d66 0x1d940aa85d7000a 0x1a9424e800b02be) (w 0x44c12f8ba88063 0x3940f34041827a 0x1472028c96b03c6 0x1f1c1178275010a)) (q (w 0x7cc0e481e7001a 0x11ec35b80510d52 0x1e840a58b9d0566 0x93c35786b30d62) (w 0x162c0af861b0eca 0xc4352815b0c7e 0x57a018c0050016 0x8740444051900a))))) (q (q (q (q (w 0x60c021805b03c6 0x14005802d0156 0x9c17c40318062 0x342021c00b004f) (w 0x8bc13a826f0176 0xb40c1821100ca 0x141278043130e 0x56c31f858b0296)) (q (w 0xc4354800b0d5e 0x1cfc00389868087 0x1aa402186b7013a 0x52c0188005049e) (w 0x2c357815b0b16 0x37417f40078d4a 0x2c01386ae8063 0x15402c40278d4a))) (q (q (w 0x56c335858b04e6 0x1aa40a581f105e2 0x1400580310d5e 0x1c35280210232) (w 0xc40124021804e 0x464002802d0306 0xbfa002c021000e 0x1341e8400781ee)) (q (w 0x60c02d809a8043 0x960e681cf03c6 0x84401281830191 0x29fc04740258296) (w 0x1d9401289e900e2 0x7400586af02be 0x4940498870804f 0x162c027803b0d66)))) (q (q (q (w 0x57c0ad85d70eca 0x9c354849d02aa 0x48c00586af0296 0x96c00340278d4a) (w 0x1e052809701fe 0xba018c27702f1 0x70c2bd813502de 0x18645ce863f001a)) (q (w 0x13c018818702b6 0x360ac85c90296 0x9cc11780110b09 0x262401182910e7e) (w 0x13c00681cd03e6 0x6340ac85c90eda 0x18645ce832b0062 0x360a5817902b6))) (q (q (w 0x1aa401280070255 0x52c0188183001a 0x1435786b10f42 0x9c00581590eda) (w 0x14c34240058d4a 0x175c0058885006a 0x1dcc2b640078c66 0x78452e86ad1486)) (q (w 0x144540806303c6 0x4440c189970036 0x1c354801d0082 0x1db40aa80f5000a) (w 0x1ac406d85f102b2 0x12003c6b30016 0x1e003800d808e 0x1aa444280690d09)))))) (q (q (q (q (q (w 0x27a435981550bae 0x2c4f480b50016 0x1ac352800d000e 0x124c24b4005800a) (w 0x4fc156885d0242 0x18cc03c86b7177a 0xc0aa86bb0e36 0x64354849d0016)) (q (w 0x1ac35786b3000a 0x365ee80d2800f 0x46499800301ad 0x14a00dc005000e) (w 0x17c4319839f006a 0x36c0aa86bb0eda 0x1c358801b02b2 0x1acc00280190d52))) (q (q (w 0x2c003800d0016 0x1a006c047000f 0x714018401b84d6 0xc53140238386) (w 0x294a001c005000e 0x1e840bf838f081a 0x14bc41140258d5e 0x6c006823f004a)) (q (w 0x27d42504025800e 0x9435681630096 0x5743f487a10d62 0x9600686af0036) (w 0x1842a681c714e1 0x44c111803f04c2 0x9401181350312 0x1400c86a9000e)))) (q (q (q (w 0x186435880030d6e 0x1abc005801b02b6 0x160198003801a 0xe00280170005) (w 0x41a002c3130041 0x4054808d019e 0xc005806b0206 0x12bc1dd80a0800f)) (q (w 0xafc2b4804501fa 0x4140ea803d1042 0x1c0ed80a9016e 0x1d0406640078006) (w 0x1f64084400d856a 0x194435786b708f2 0x5400587310bb2 0x1acc00f86a9073e))) (q (q (w 0xc135806b0252 0xe7c3894017800e 0x1abc35587ab0d6e 0x5400b86a90d66) (w 0x2c003826b00d6 0x5e13586b2800f 0x9ca00dc2890229 0x3c0a580130166)) (q (w 0x1acc0f28a9d0d5e 0x1aec09a82a10b92 0x2c001815900ee 0x3e3528685051e) (w 0x1adc023802b0d5d 0x3c35d86b3105a 0x1a14147800b0006 0x3e35480150d4a))))) (q (q (q (q (w 0x30c5cb80490071 0x40238a2d017a 0x4e00180ad01a6 0x45ee810b0011) (w 0x2c001801301a6 0x45a000c007001e 0x445ee40098006 0x2a32008c0d30016)) (q (w 0x2f45cb805f07ee 0x2b40698011145a 0x1c00780090006 0x11ac06940098002) (w 0x113c1e780b1018e 0x17f407980e7071e 0x1eac0ab80db0a5e 0x1aac00486b7073e))) (q (q (w 0x3c05680010d52 0x32000c003000e 0x15b4256802d16fe 0x641618129003e) (w 0x400e80d309c6 0x20c00e40078006 0x1b408682e88013 0x15ac069801d0032)) (q (w 0x1c0f58009003e 0x60008003003a 0x1f2002c0050015 0x7c404e80010006) (w 0x1aa400080690cd6 0x6c09a40078016 0x1aa4359800983e6 0xc005800704d6)))) (q (q (q (w 0x19c05d8192800f 0xc005800516c6 0x7cc0e481e7006e 0x5c005814b034a) (w 0x162c2fc86190eca 0x1a9424e815b02be 0x1e7435786a9000e 0x2fc00040058006)) (q (w 0xa0c11b8aee800f 0x17402b8007018e 0x400180ad01de 0x2e40144005800a) (w 0x27a003c0030302 0xc410400d8006 0x3c2068006801f 0x7c404e800d089e))) (q (q (w 0x2c03486a90cd6 0x1e01980050002 0x2600180090015 0x1c02386b30066) (w 0x104c02f400b8d52 0x24359880f0026 0xcc00180ad172e 0x1c354800b089e)) (w 0x28c00e4005800a 0x1400080030262 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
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
  have good : Claims4 f s2573762 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1210,(R Z2326 u125 125),Z3733⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),Z2678,Z3916⟩,⟨(R Z666 u79 79),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2889,Z4155⟩,⟨(R u82 Z1012 82),(R u112 Z2052 112),Z3318,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1231,(R u126 Z2375 126),Z3799⟩,⟨Z471,Z1423,(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨Z794,(R (R Z1794 u97 97) u103 103),Z2947,Z794⟩,⟨Z1065,Z2093,Z3493,Z1065⟩⟩,⟨⟨(R u65 Z226 65),Z1274,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3839⟩,⟨Z542,Z1442,Z2756,Z4040⟩,⟨Z917,(R u39 Z1866 39),(R u126 Z2998 126),Z917⟩,⟨Z1129,(R u98 Z2160 98),Z3574,Z1129⟩⟩,⟨⟨Z300,(R u82 Z1328 82),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨(R Z614 u108 108),(R (R Z1499 u95 95) u125 125),(R u127 Z2841 127),Z4074⟩,⟨Z963,(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z963⟩,⟨(R Z1181 u95 95),(R Z2222 u123 123),Z3632,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1214,(R (R Z2355 u48 48) u62 62),Z3739⟩,⟨(R u65 Z434 65),Z1394,Z2682,Z3924⟩,⟨Z671,(R u98 Z1736 98),(R Z2906 u128 128),Z4160⟩,⟨Z1037,Z2056,Z3328,Z1037⟩⟩,⟨⟨Z176,Z1245,(R u63 (R u39 Z2399 39) 63),Z3808⟩,⟨Z498,Z1427,Z2727,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u112 Z818 112),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),(R u112 Z818 112)⟩,⟨(R Z1074 u81 81),Z2106,Z3517,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1283 u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3848⟩,⟨Z554,Z1452,(R u126 Z2781 126),Z4047⟩,⟨Z934,Z1898,(R Z3015 u114 114),Z934⟩,⟨(R (R Z1151 u31 31) u55 55),Z2174,Z3579,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1341,Z2632,Z3895⟩,⟨Z618,Z1506,(R Z2855 u103 103),Z4114⟩,⟨(R u18 Z971 18),(R u98 Z1944 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R u18 Z971 18)⟩,⟨Z1186,Z2239,Z3680,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1222,(R u126 Z2361 126),Z3763⟩,⟨(R u65 Z443 65),Z1401,Z2692,Z3935⟩,⟨(R Z720 u94 94),(R u39 Z1751 39),(R Z2911 u128 128),(R Z720 u94 94)⟩,⟨(R Z1048 u17 17),Z2067,Z3339,(R Z1048 u17 17)⟩⟩,⟨⟨(R Z188 u66 66),Z1254,(R u112 Z2463 112),Z3823⟩,⟨Z512,Z1432,Z2736,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u112 Z822 112),(R u98 Z1829 98),Z2968,(R u112 Z822 112)⟩,⟨(R u18 Z1089 18),(R Z2114 u97 97),Z3538,(R u18 Z1089 18)⟩⟩,⟨⟨Z244,(R u18 Z1290 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3860⟩,⟨(R Z564 u79 79),(R (R Z1470 u31 31) u61 61),(R u126 Z2788 126),Z4055⟩,⟨Z948,(R u34 Z1906 34),(R Z3092 u59 59),Z948⟩,⟨Z1156,(R Z2195 u59 59),Z3594,Z1156⟩⟩,⟨⟨Z353,(R (R Z1364 u31 31) u59 59),(R Z2644 u123 123),Z3902⟩,⟨Z638,Z1623,Z2875,Z4122⟩,⟨(R u82 Z997 82),(R (R u39 Z1982 39) u55 55),(R u63 Z3235 63),(R u82 Z997 82)⟩,⟨Z1190,(R Z2302 u61 61),Z3686,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1226,(R u126 (R u112 Z2369 112) 126),Z3787⟩,⟨(R u65 Z450 65),Z1411,(R Z2697 u114 114),Z3944⟩,⟨Z777,Z1780,(R (R Z2934 u59 59) u61 61),Z777⟩,⟨Z1058,Z2077,Z3403,Z1058⟩⟩,⟨⟨(R u1 Z207 1),Z1267,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3830⟩,⟨Z522,Z1438,(R Z2750 u125 125),Z4019⟩,⟨(R u82 Z906 82),(R Z1850 u108 108),(R (R Z2991 u50 50) u62 62),(R u82 Z906 82)⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3543,(R u82 Z1109 82)⟩⟩,⟨⟨Z281,Z1311,Z2610,Z3875⟩,⟨Z597,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 Z2799 126),Z4063⟩,⟨Z952,(R u34 Z1917 34),Z3112,Z952⟩,⟨(R Z1176 u95 95),(R (R Z2217 u108 108) u123 123),Z3616,(R Z1176 u95 95)⟩⟩,⟨⟨Z401,Z1370,Z2652,Z3912⟩,⟨Z654,(R Z1631 u31 31),(R Z2881 u55 55),Z4130⟩,⟨(R u82 Z1008 82),(R u39 Z2014 39),(R u63 Z3269 63),(R u82 Z1008 82)⟩,⟨Z1198,Z2311,Z3719,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1211,(R Z2327 u125 125),Z3735⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2679,Z3918⟩,⟨(R Z667 u79 79),(R (R Z1657 u95 95) u128 128),Z2897,Z4156⟩,⟨Z1023,Z2053,Z3324,Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2382,Z3800⟩,⟨Z486,Z1424,(R (R Z2722 u55 55) u61 61),(R (R Z3963 u15 15) u79 79)⟩,⟨Z815,(R (R Z1795 u97 97) u103 103),Z2948,Z815⟩,⟨Z1069,Z2096,Z3495,Z1069⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2488,Z3840⟩,⟨Z546,Z1444,Z2757,Z4044⟩,⟨Z922,(R u39 Z1867 39),(R u126 Z3003 126),Z922⟩,⟨Z1132,(R u98 Z2161 98),Z3575,Z1132⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1329 82),Z2623,Z3884⟩,⟨(R Z615 u108 108),Z1501,(R u127 Z2843 127),Z4075⟩,⟨(R Z964 u81 81),(R u98 Z1938 98),(R (R Z3123 u108 108) u128 128),(R Z964 u81 81)⟩,⟨Z1182,Z2227,Z3635,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1216,(R u112 Z2357 112),Z3741⟩,⟨(R u65 Z437 65),Z1395,Z2683,Z3925⟩,⟨Z694,(R u98 Z1739 98),(R Z2907 u128 128),Z4162⟩,⟨Z1038,(R u112 Z2057 112),Z3333,Z1038⟩⟩,⟨⟨Z184,Z1247,(R u127 (R u112 Z2411 112) 127),Z3810⟩,⟨(R Z507 u66 66),Z1428,Z2729,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u112 Z819 112),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),(R u112 Z819 112)⟩,⟨Z1076,Z2109,Z3521,Z1076⟩⟩,⟨⟨(R u65 Z237 65),(R Z1285 u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3849⟩,⟨Z558,Z1453,Z2782,Z4048⟩,⟨Z935,(R (R Z1899 u97 97) u103 103),Z3071,Z935⟩,⟨(R (R Z1153 u31 31) u55 55),Z2185,Z3589,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1343,Z2633,(R (R Z3897 u15 15) u79 79)⟩,⟨Z624,Z1606,Z2859,Z4118⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R u18 Z972 18)⟩,⟨Z1187,(R Z2297 u61 61),Z3682,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1223,(R u126 Z2363 126),Z3765⟩,⟨(R u65 Z446 65),Z1404,Z2693,Z3936⟩,⟨(R Z721 u94 94),(R u39 Z1763 39),Z2912,(R Z721 u94 94)⟩,⟨Z1051,Z2070,Z3341,Z1051⟩⟩,⟨⟨(R Z190 u66 66),(R Z1260 u17 17),(R u112 Z2465 112),Z3826⟩,⟨Z515,Z1433,Z2739,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u112 Z823 112),(R u98 Z1837 98),Z2969,(R u112 Z823 112)⟩,⟨(R u18 Z1094 18),(R Z2115 u97 97),Z3539,(R u18 Z1094 18)⟩⟩,⟨⟨Z249,(R u18 Z1293 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3861⟩,⟨Z572,(R (R Z1471 u31 31) u61 61),(R u126 Z2793 126),Z4059⟩,⟨Z949,(R u34 Z1910 34),(R Z3093 u59 59),Z949⟩,⟨Z1159,(R Z2196 u59 59),Z3596,Z1159⟩⟩,⟨⟨Z377,(R (R Z1366 u31 31) u59 59),(R Z2645 u123 123),Z3903⟩,⟨Z650,(R Z1628 u31 31),Z2876,Z4127⟩,⟨(R u82 Z998 82),(R (R u39 Z1983 39) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z998 82)⟩,⟨Z1191,Z2303,Z3688,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1227,(R u112 Z2370 112),Z3789⟩,⟨(R u65 Z452 65),Z1412,(R Z2699 u114 114),Z3951⟩,⟨Z788,Z1781,(R (R Z2935 u59 59) u61 61),Z788⟩,⟨Z1059,Z2080,Z3451,Z1059⟩⟩,⟨⟨(R u1 Z211 1),Z1268,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3832⟩,⟨Z528,Z1439,(R Z2751 u125 125),Z4029⟩,⟨(R u82 Z907 82),Z1852,(R u126 Z2992 126),(R u82 Z907 82)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3559,(R u82 Z1115 82)⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨Z599,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2802 u114 114),Z4068⟩,⟨Z960,(R u34 Z1922 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z960⟩,⟨(R Z1177 u95 95),(R (R Z2219 u108 108) u123 123),Z3617,(R Z1177 u95 95)⟩⟩,⟨⟨Z402,Z1375,Z2654,Z3913⟩,⟨Z663,Z1649,(R Z2883 u55 55),Z4131⟩,⟨(R u82 Z1009 82),(R u39 Z2017 39),(R u63 Z3271 63),(R u82 Z1009 82)⟩,⟨Z1199,Z2315,Z3721,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1212,(R Z2328 u125 125),Z3737⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2680,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z668 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2898,Z4158⟩,⟨Z1025,(R u112 Z2054 112),Z3325,Z1025⟩⟩,⟨⟨Z158,Z1239,(R u63 Z2394 63),Z3803⟩,⟨Z488,Z1425,(R (R Z2724 u55 55) u61 61),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u112 Z816 112),(R (R Z1798 u97 97) u103 103),Z2958,(R u112 Z816 112)⟩,⟨(R Z1070 u81 81),Z2102,Z3496,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),Z1280,Z2499,Z3841⟩,⟨Z547,Z1446,(R (R Z2778 u50 50) u62 62),Z4045⟩,⟨Z924,Z1886,(R u126 Z3004 126),Z924⟩,⟨Z1135,(R u98 Z2163 98),Z3577,Z1135⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1334 82),Z2627,Z3885⟩,⟨(R Z616 u108 108),Z1502,(R u127 Z2847 127),Z4076⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),(R u126 Z3220 126),(R Z966 u81 81)⟩,⟨Z1184,Z2232,Z3639,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,(R u126 (R u112 Z2358 112) 126),Z3742⟩,⟨(R u65 Z440 65),Z1399,Z2690,Z3930⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2909 u128 128),Z4163⟩,⟨Z1039,(R Z2060 u103 103),Z3335,Z1039⟩⟩,⟨⟨Z185,Z1248,(R u127 (R u112 Z2414 112) 127),Z3813⟩,⟨(R Z509 u66 66),Z1429,Z2730,(R (R Z3971 u15 15) u79 79)⟩,⟨Z820,(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z820⟩,⟨(R u18 Z1081 18),(R Z2111 u97 97),Z3524,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u81 81),Z2525,Z3854⟩,⟨(R Z559 u79 79),Z1464,Z2783,Z4050⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),Z3086,Z936⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2191 u59 59),Z3591,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1355,(R Z2641 u123 123),Z3900⟩,⟨Z628,Z1617,Z2870,Z4119⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R u18 Z983 18)⟩,⟨Z1188,(R Z2299 u61 61),Z3683,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1224,(R u126 (R u112 Z2367 112) 126),Z3773⟩,⟨(R u65 Z447 65),Z1407,(R Z2695 u114 114),Z3938⟩,⟨(R Z722 u94 94),(R u39 Z1764 39),Z2932,(R Z722 u94 94)⟩,⟨Z1053,Z2074,Z3397,Z1053⟩⟩,⟨⟨(R u1 Z205 1),Z1262,(R u112 Z2470 112),Z3828⟩,⟨Z516,Z1436,(R Z2747 u125 125),(R (R Z3978 u15 15) u79 79)⟩,⟨(R Z824 u79 79),(R u98 Z1838 98),Z2975,(R Z824 u79 79)⟩,⟨(R u82 Z1103 82),Z2117,Z3540,(R u82 Z1103 82)⟩⟩,⟨⟨Z261,(R u18 Z1299 18),Z2594,Z3864⟩,⟨Z584,(R (R Z1473 u31 31) u61 61),(R u126 Z2794 126),Z4060⟩,⟨Z950,(R u34 Z1911 34),(R Z3094 u59 59),Z950⟩,⟨Z1167,Z2209,Z3613,Z1167⟩⟩,⟨⟨Z378,(R (R Z1367 u31 31) u59 59),(R Z2646 u123 123),Z3907⟩,⟨Z652,(R Z1629 u31 31),Z2877,Z4128⟩,⟨(R u82 Z1000 82),(R (R u39 Z1984 39) u55 55),(R u127 Z3260 127),(R u82 Z1000 82)⟩,⟨Z1192,Z2304,Z3716,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1228,(R u126 (R u112 Z2371 112) 126),Z3791⟩,⟨Z459,Z1413,Z2700,Z3955⟩,⟨Z789,Z1782,(R (R Z2938 u59 59) u61 61),Z789⟩,⟨Z1063,Z2083,Z3488,Z1063⟩⟩,⟨⟨(R u65 Z221 65),Z1271,(R (R u112 Z2485 112) u128 128),Z3835⟩,⟨Z532,Z1440,(R Z2752 u125 125),Z4030⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),Z2995,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3564,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1322 82),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨Z605,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u127 Z2834 127),Z4069⟩,⟨Z961,(R u98 Z1932 98),(R (R Z3119 u123 123) u128 128),Z961⟩,⟨(R Z1179 u95 95),(R (R Z2220 u108 108) u123 123),Z3619,(R Z1179 u95 95)⟩⟩,⟨⟨Z403,Z1381,Z2665,Z3914⟩,⟨Z664,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2884 u55 55),Z4153⟩,⟨(R u82 Z1010 82),(R u39 Z2021 39),(R u63 Z3273 63),(R u82 Z1010 82)⟩,⟨Z1200,(R Z2323 u125 125),Z3722,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1213,Z2329,Z3738⟩,⟨Z429,(R (R Z1393 u95 95) u123 123),Z2681,Z3923⟩,⟨(R Z670 u79 79),(R u98 Z1735 98),Z2901,Z4159⟩,⟨Z1027,(R u112 Z2055 112),Z3327,Z1027⟩⟩,⟨⟨Z172,Z1242,(R u63 (R u39 Z2396 39) 63),Z3806⟩,⟨Z497,Z1426,(R (R Z2726 u55 55) u61 61),(R (R Z3965 u15 15) u79 79)⟩,⟨Z817,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z817⟩,⟨(R Z1072 u81 81),Z2103,Z3498,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3847⟩,⟨Z548,Z1447,(R (R Z2779 u50 50) u62 62),Z4046⟩,⟨Z926,Z1887,(R u126 Z3010 126),Z926⟩,⟨Z1141,Z2170,Z3578,Z1141⟩⟩,⟨⟨(R u39 Z319 39),(R Z1337 u94 94),Z2630,Z3886⟩,⟨(R Z617 u108 108),Z1503,(R u127 Z2850 127),Z4077⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z967 u81 81)⟩,⟨Z1185,Z2233,Z3641,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,(R u112 Z2359 112),Z3756⟩,⟨(R u65 Z441 65),Z1400,Z2691,Z3934⟩,⟨Z704,Z1746,(R Z2910 u128 128),Z704⟩,⟨(R Z1046 u17 17),Z2064,Z3337,(R Z1046 u17 17)⟩⟩,⟨⟨Z187,Z1251,(R u127 Z2420 127),Z3817⟩,⟨(R Z510 u66 66),Z1430,Z2733,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u112 Z821 112),(R u98 Z1828 98),Z2965,(R u112 Z821 112)⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3536,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1288,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3858⟩,⟨(R Z560 u79 79),(R (R Z1469 u31 31) u61 61),(R u126 Z2787 126),Z4054⟩,⟨(R Z941 u17 17),(R (R Z1901 u97 97) u103 103),Z3091,(R Z941 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2193 u59 59),Z3593,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1363 u31 31) u59 59),(R Z2642 u123 123),Z3901⟩,⟨Z637,Z1618,Z2872,Z4120⟩,⟨(R u18 Z985 18),(R (R u39 Z1979 39) u55 55),(R (R u126 (R Z3229 u94 94) 126) u128 128),(R u18 Z985 18)⟩,⟨Z1189,(R Z2300 u61 61),Z3684,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1225,(R u112 Z2368 112),Z3774⟩,⟨(R u65 Z449 65),Z1410,(R Z2696 u114 114),(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z723 u94 94),(R u39 Z1765 39),(R (R Z2933 u59 59) u61 61),(R Z723 u94 94)⟩,⟨Z1057,Z2076,Z3399,Z1057⟩⟩,⟨⟨(R u1 Z206 1),Z1265,(R u112 Z2476 112),Z3829⟩,⟨Z521,Z1437,(R Z2748 u125 125),(R (R Z3979 u15 15) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R (R Z2990 u50 50) u62 62),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3542,(R u82 Z1108 82)⟩⟩,⟨⟨Z262,(R u18 Z1303 18),Z2604,Z3866⟩,⟨Z585,Z1490,Z2795,Z4061⟩,⟨Z951,(R u34 Z1916 34),(R Z3096 u59 59),Z951⟩,⟨Z1168,Z2211,Z3614,Z1168⟩⟩,⟨⟨Z400,Z1369,Z2647,Z3908⟩,⟨Z653,(R Z1630 u31 31),(R Z2880 u55 55),Z4129⟩,⟨(R u82 Z1007 82),Z2011,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1007 82)⟩,⟨Z1196,Z2309,Z3718,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1230,(R u126 Z2374 126),Z3792⟩,⟨Z460,Z1421,Z2710,Z3956⟩,⟨Z791,Z1792,Z2946,Z791⟩,⟨Z1064,Z2091,Z3491,Z1064⟩⟩,⟨⟨(R u65 Z225 65),Z1273,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3837⟩,⟨Z541,Z1441,Z2753,Z4035⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1855 39),(R u126 Z2997 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1126 u94 94),(R u98 Z2152 98),Z3572,(R Z1126 u94 94)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1323 82),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R Z613 u108 108),(R (R Z1498 u94 94) u125 125),(R u127 Z2837 127),Z4073⟩,⟨Z962,(R u98 Z1936 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z962⟩,⟨(R Z1180 u95 95),(R (R Z2221 u108 108) u123 123),Z3620,(R Z1180 u95 95)⟩⟩,⟨⟨Z404,(R Z1388 u95 95),(R Z2673 u50 50),Z3915⟩,⟨(R Z665 u79 79),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2886,Z4154⟩,⟨(R u82 Z1011 82),(R u112 Z2051 112),Z3317,(R u82 Z1011 82)⟩,⟨Z1202,(R Z2325 u125 125),Z3724,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
