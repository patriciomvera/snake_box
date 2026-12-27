import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2574731 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12214255651) (lf 155659) (lf 155659)) (lf 32438747488267) (lf 5436448843) (lf 68727329415221)) (node (node (lf 3154255887) (lf 13087801408) (lf 3154255887) (lf 3154255887)) (lf 132504104607889) (lf 16443482325) (lf 3522833)) (node (lf 31337759301653) (lf 35737953558569) (lf 8634112179769926238370) (lf 3342663)) (node (lf 106113677861009) (lf 1441222253865271344) (lf 62129722712141) (lf 3359103))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 5436399631) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 15704342595) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133602945179827) (lf 12765561280206010400794) (lf 3195173)) (node (lf 1269787) (lf 106115288719513) (lf 1612345848116297766) (lf 3473755)) (node (lf 1482915) (lf 1728707) (lf 9298226494919463764140) (lf 105562780467216))) (node (node (node (lf 92919001391241) (lf 126455514972206) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 14027432081) (lf 1711438235534524524)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 68725718605901) (lf 3522863)) (node (lf 120407060603019) (lf 32439015923739) (lf 66527500754985) (lf 3342697)) (node (lf 88858040197222780681601030) (lf 6912794631) (lf 62129454063665) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 62126769446957) (lf 133605361361107) (lf 3162371)) (node (node (lf 954862087519248530) (lf 133056342933606) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828630) (lf 16980353229) (lf 3473723)) (node (lf 14832378013) (lf 16980074677) (lf 9150666052578913616040) (lf 3473779)) (node (lf 7046897705) (lf 14027399305) (lf 1666395641519816754) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 90067113590792198824411146) (lf 7315529805) (lf 112434676557187076642734132)) (node (node (lf 122891) (lf 126456722931776) (lf 122891) (lf 122891)) (lf 63225610018867) (lf 1720518) (lf 3424537)) (node (lf 48932092846103) (lf 66524279136297) (lf 827491) (lf 3408207)) (node (lf 864779649611399312) (lf 12953526449) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 183623811121166) (lf 13872528070710125199448)) (node (node (lf 7674638247921714299016) (lf 16241279043) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213631667) (lf 121510733439179) (lf 3326245)) (node (lf 6107144219) (lf 106115288703129) (lf 128108608643271) (lf 3318163)) (node (lf 1482925) (lf 11953940565911115726914) (lf 1974447) (lf 15369109520))) (node (node (node (lf 900812294115631238) (lf 136351119769646) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 132505178546321) (lf 139104664527069)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 1515701) (lf 68725718491165) (lf 3277107)) (node (lf 837755303000948874) (lf 172627285327898) (lf 108807751456828358694338600) (lf 3178861)) (node (lf 127005875314855) (lf 15503777927) (lf 13577312604388730732592) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 12482797626) (lf 13624500363) (lf 13624500363)) (lf 91882494582086001678942224) (lf 133605361344659) (lf 3260675)) (node (node (lf 3691192343) (lf 133056611369066) (lf 3691192343) (lf 3691192343)) (lf 101717107957911) (lf 14832771233) (lf 3375425)) (node (lf 1812127759) (lf 12953493661) (lf 58830516477995) (lf 3309941)) (node (lf 15637749927) (lf 6107537483) (lf 134706483585203) (lf 13087506460)))) (node (node (node (node (lf 1597579) (lf 14630469667) (lf 1597579) (lf 1597579)) (lf 129205167038635) (lf 15906480331) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 136352327729216) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 1622166) (lf 3522845)) (node (lf 101715631349911) (lf 66524279119897) (lf 1876195) (lf 3244369)) (node (lf 811043) (lf 106115221553312) (lf 110016824881924623227781164) (lf 3309953))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 1941677) (lf 5436448785) (lf 136905641238713)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 8929061901273753084066) (lf 990912328639266970) (lf 3162411)) (node (lf 6107127827) (lf 136902151184553) (lf 15504007367) (lf 3342691)) (node (lf 1368103) (lf 1745097) (lf 131957100691630) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 12214362166) (lf 2885804043) (lf 2885804043)) (lf 62125695688749) (lf 63228026200147) (lf 3129472)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 2007221) (lf 16980353243) (lf 3424567)) (node (lf 1286173) (lf 12550758555) (lf 136904835915945) (lf 3375473)) (node (lf 8486285992611741450374) (lf 5973286983) (lf 16175145169) (lf 128653061865496))) (node (node (node (lf 24740957921293) (lf 15369453626) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 6241820755) (lf 3350935)) (node (node (lf 10268893331) (lf 136355548954736) (lf 10268893331) (lf 10268893331)) (lf 101167352135846) (lf 14765654176) (lf 3506497)) (node (lf 19193315342) (lf 16980123805) (lf 1630361895557480490) (lf 3424633)) (node (lf 12416524425) (lf 7181262859) (lf 134156727763122) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 15906611405) (lf 136905641074869)) (node (node (lf 95667176464518) (lf 1876035) (lf 95667176464518) (lf 95667176464518)) (lf 92484965266054652776169490) (lf 1549304248486494280) (lf 3473695)) (node (lf 828750302635278484) (lf 94298575369917379513745432) (lf 1892455) (lf 3277145)) (node (lf 1859747) (lf 680003) (lf 139104396091597) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 13087653934) (lf 13745036271623) (lf 13745036271623)) (lf 26941189316623) (lf 62127843418129) (lf 16712007864)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 120410617757850) (lf 3408175)) (node (lf 85232590957988797898440714) (lf 9150449853405433594024) (lf 66528037642343) (lf 3506535)) (node (lf 30239724199943) (lf 1876181) (lf 70926084186161) (lf 10200834072))) (node (node (node (lf 5033517067) (lf 15369420854) (lf 5033517067) (lf 5033517067)) (lf 35737416622097) (lf 12470512450370236071954) (lf 8658034801)) (node (node (lf 46731190542357) (lf 16912449637) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796951) (lf 139103053766861) (lf 3211577)) (node (lf 1279072873654468620) (lf 12953542829) (lf 132506789159081) (lf 3482023)) (node (lf 3825541159) (lf 14027399367) (lf 64329148555347) (lf 138548666662936))) (node (node (node (lf 918828892453732493) (lf 133053390143546) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030833297) (lf 7852433429) (lf 3547567)) (node (node (lf 12282159251) (lf 138555109113976) (lf 12282159251) (lf 12282159251)) (lf 1515577) (lf 63229100089443) (lf 3227973)) (node (lf 10805813401) (lf 1135009372759752860) (lf 15772246187) (lf 3375485)) (node (lf 1400875) (lf 129207314768011) (lf 68727597867123) (lf 136349911810076))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12215148598) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 6241755211) (lf 68727597867093)) (node (node (lf 139279) (lf 119859653066816) (lf 139279) (lf 139279)) (lf 8855234388183685070992) (lf 14832803989) (lf 3391763)) (node (lf 48929945346069) (lf 35737953558553) (lf 8929260084949279064226) (lf 3244363)) (node (lf 10805780625) (lf 175930450911288) (lf 62129722712109) (lf 3383707))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 5033746447) (lf 66528306077753)) (node (node (lf 10035389090457605750792) (lf 15705071722) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 102816485367955) (lf 1558296054712647706) (lf 3227941)) (node (lf 1946378259) (lf 136902151184567) (lf 1612345848116068390) (lf 3490139)) (node (lf 1417385) (lf 1859779) (lf 9298240007367613317292) (lf 13087408144))) (node (node (node (lf 110511187435657) (lf 128654538260526) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 132505178579089) (lf 1711438235534524508)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 51133398229021) (lf 3178801)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 66528037642313) (lf 3391851)) (node (lf 88859811120682653817520134) (lf 12027736542807803314182) (lf 70926083956785) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 136351656640566) (lf 13624270987) (lf 13624270987)) (lf 35737416572945) (lf 16309248211) (lf 3187075)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 14832738461) (lf 3506491)) (node (lf 14832345237) (lf 12550774941) (lf 1925227) (lf 3506547)) (node (lf 11879653543) (lf 15638012041) (lf 1666395641519685682) (lf 102265050841116)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (lf 90068884478223274941366282) (lf 7315628109) (lf 139104933028083)) (node (node (lf 3154239495) (lf 128655746220096) (lf 3154239495) (lf 3154239495)) (lf 32439150206995) (lf 14094483606) (lf 3244315)) (node (lf 10330573011789929414664) (lf 66524279136281) (lf 860261) (lf 3457359)) (node (lf 319523) (lf 12953526433) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 1417387) (lf 183623408467982) (lf 13872528070710125199416)) (node (node (lf 7674638256168252850316) (lf 16241942642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133602945163411) (lf 121510733439131) (lf 3162407)) (node (lf 50029725442067) (lf 136902151184565) (lf 15638257863) (lf 3514795)) (node (lf 1876141) (lf 1646787) (lf 1925351) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 138550143057966) (lf 900812294652502150) (lf 900812294652502150)) (lf 1450033) (lf 16174948497) (lf 16980549853)) (node (node (lf 14161207443) (lf 15705350250) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 12839352759550854397980) (lf 3309875)) (node (lf 981870491076804746) (lf 1414162721943142426) (lf 108807751488355205353373736) (lf 3244397)) (node (lf 100617059360903) (lf 1035937878814244998) (lf 13577380161132188794928) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 13087752250) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751783085) (lf 8929206032956583854226) (lf 3285391)) (node (node (lf 3691175955) (lf 136355146301546) (lf 3691175955) (lf 3691175955)) (lf 101717107859607) (lf 1802448) (lf 3408193)) (node (lf 157231907782670) (lf 16980123829) (lf 1630362445917470794) (lf 3342709)) (node (lf 12416589993) (lf 7181279307) (lf 133605898215603) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 14832771277) (lf 139104664576181)) (node (node (lf 96216999387271) (lf 138551351017536) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 14094483606) (lf 3359007)) (node (lf 101715094462601) (lf 66524816023593) (lf 1908965) (lf 3162451)) (node (lf 1368227) (lf 1597507) (lf 139104396091627) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 7583965257) (lf 16712106216)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 8929043885775664726162) (lf 120960977617050) (lf 3244331)) (node (lf 3959644171) (lf 136902151184537) (lf 15504007335) (lf 3408231)) (node (lf 30239724216359) (lf 1876169) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 13087719478) (lf 5033287691) (lf 5033287691)) (lf 35737416622121) (lf 63227623530515) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 16242221170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 14832853149) (lf 3473719)) (node (lf 51129237069837) (lf 102816351084699) (lf 128108608430249) (lf 3408241)) (node (lf 8486322021408760414342) (lf 7047028807) (lf 132507057856721) (lf 131951596797976))) (node (node (node (lf 42333143965709) (lf 126456320278586) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607919) (lf 7852433491) (lf 3449251)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135830) (lf 1704096) (lf 3522881)) (node (lf 157231907782670) (lf 16980025501) (lf 130307900137643) (lf 3449251)) (node (lf 15637881001) (lf 99740291233316286277107722) (lf 1099011914909499570) (lf 128653330300956)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 8633913991695816810658) (lf 14832738445) (lf 9150688575524852891828)) (node (node (lf 95667109314694) (lf 1876163) (lf 95667109314694) (lf 95667109314694)) (lf 92487031301390908245950482) (lf 1794139) (lf 3490079)) (node (lf 828746454143238280) (lf 106115288719541) (lf 57731273482311) (lf 3359067)) (node (lf 10773348927599370633250) (lf 811075) (lf 139104396091565) (lf 95667175669776))) (node (node (node (lf 40133852274697) (lf 119858445107246) (lf 40133852274697) (lf 40133852274697)) (lf 25841409253391) (lf 62127843385361) (lf 136905574121656)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 1810525) (lf 3440943)) (node (lf 102814874558611) (lf 9150418326558640242840) (lf 62129454243913) (lf 3178857)) (node (lf 56628540203047) (lf 1026937276964864194) (lf 62129722499121) (lf 10939990040))) (node (node (node (lf 9597722763) (lf 126456051843126) (lf 9597722763) (lf 9597722763)) (lf 62126769446959) (lf 14698586323) (lf 8658034753)) (node (node (lf 86321931657363) (lf 16913309820) (lf 86321931657363) (lf 86321931657363)) (lf 31339772698647) (lf 139103053766813) (lf 3359035)) (node (lf 10805813403) (lf 12953542813) (lf 136904835670185) (lf 3539313)) (node (lf 7046766631) (lf 15638012103) (lf 64329148555315) (lf 10469269532))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 106114751733905) (lf 14832804051) (lf 3383707)) (node (lf 12282159239) (lf 35737953558581) (lf 106994141352965631956762658) (lf 3260741)) (node (lf 106113677893777) (lf 1135012671294636188) (lf 1062978719843958954) (lf 3391869)) (node (lf 32438747504683) (lf 1053962173263995074) (lf 66528306159701) (lf 138548935098396))))) (node (node (node (node (node (lf 1138823) (lf 12482723875) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 7315497035) (lf 68727597867061)) (node (node (lf 3154255887) (lf 12885729344) (lf 3154255887) (lf 3154255887)) (lf 1466419) (lf 16443416725) (lf 3424531)) (node (lf 31337759301641) (lf 66524816023607) (lf 8929278099347788546210) (lf 3293515)) (node (lf 12953329817) (lf 175930450911280) (lf 68726792478797) (lf 3408255))) (node (node (node (lf 79187223900077411688054791) (lf 16241279011) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234859) (lf 183623811153990) (lf 70926621024345)) (node (node (lf 114910844559497) (lf 16107044931) (lf 114910844559497) (lf 114910844559497)) (lf 133603213615283) (lf 1558296054712582170) (lf 3260709)) (node (lf 1946378251) (lf 136901614297257) (lf 1612345298024710182) (lf 3539291)) (node (lf 1482921) (lf 630857) (lf 1974507) (lf 119856431841296))) (node (node (node (lf 110512261177481) (lf 131953073193006) (lf 110512261177481) (lf 110512261177481)) (lf 11879702699) (lf 16174948553) (lf 1711438235534458972)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 68725718605853) (lf 3309873)) (node (lf 120409073868947) (lf 172627285393450) (lf 66528037642281) (lf 3457387)) (node (lf 100617059377319) (lf 15503794375) (lf 13577380161132188991568) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (lf 62126769446953) (lf 14698569875) (lf 3195139)) (node (node (lf 1677910035) (lf 138553901154406) (lf 1677910035) (lf 1677910035)) (lf 1396146124410372118) (lf 16980353181) (lf 3522875)) (node (lf 14832345229) (lf 16980074669) (lf 59930565173291) (lf 3539315)) (node (lf 12416524455) (lf 1044949476249747592) (lf 1666395090623021106) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 1335363) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 14027432139) (lf 136905641320661)) (node (node (lf 122887) (lf 131954281152576) (lf 122887) (lf 122887)) (lf 63225878454323) (lf 1720470) (lf 3375389)) (node (lf 10330573028832560988180) (lf 35737953542169) (lf 893029) (lf 3490127)) (node (lf 352291) (lf 12953460897) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 1450157) (lf 1712209) (lf 13872528070710125068344)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133603213598867) (lf 120410684874907) (lf 3211559)) (node (lf 50031738724379) (lf 136901614280857) (lf 15638257831) (lf 3162467)) (node (lf 1876149) (lf 1745091) (lf 1925295) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 1080978823225868432) (lf 16980484317)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 14832853205) (lf 3522869)) (node (lf 981886983818403986) (lf 12550824107) (lf 136905372803303) (lf 3342701)) (node (lf 127005875364007) (lf 1646665) (lf 13577380161131920359472) (lf 15369175064))) (node (node (node (lf 1155085) (lf 119859250413626) (lf 1155085) (lf 1155085)) (lf 97318524526737) (lf 1744981) (lf 3293443)) (node (node (lf 3691175943) (lf 138554169589866) (lf 3691175943) (lf 3691175943)) (lf 100617327796375) (lf 14765654176) (lf 3440961)) (node (lf 19193348118) (lf 12953428125) (lf 1630362445917470762) (lf 3252619)) (node (lf 11879653513) (lf 7181393995) (lf 134156727894226) (lf 10469810204)))) (node (node (node (node (lf 1597587) (lf 1876003) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 15906513101) (lf 139104933028053)) (node (node (lf 79174434898054) (lf 14630469699) (lf 79174434898054) (lf 79174434898054)) (lf 63225610002451) (lf 66526426865689) (lf 3408159)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 1941733) (lf 3293523)) (node (lf 1400995) (lf 581699) (lf 139104127639757) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 26941189349415) (lf 5436416017) (lf 136905574121656)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 8929061900174174208146) (lf 120960977551514) (lf 3309867)) (node (lf 6107127819) (lf 136901614182553) (lf 1044962122311188646) (lf 3424615)) (node (lf 56628003282983) (lf 1745101) (lf 62129722695761) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 119858981978166) (lf 2885902347) (lf 2885902347)) (lf 26941189333009) (lf 63228026183699) (lf 8658067569)) (node (node (lf 15944596496403) (lf 16643981413) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 139103053766869) (lf 3506487)) (node (lf 1279038238836817932) (lf 102816283967642) (lf 136905372803273) (lf 3441009)) (node (lf 1384489) (lf 7047094345) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 128655343566906) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751766673) (lf 7852466261) (lf 3482023)) (node (node (lf 10268893319) (lf 136355683172466) (lf 10268893319) (lf 10268893319)) (lf 101167352037526) (lf 14765654176) (lf 3547567)) (node (lf 88521223381137) (lf 16979959965) (lf 15772442827) (lf 3187075)) (node (lf 15637749897) (lf 129207314784459) (lf 133605831098546) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 5436432455) (lf 9298262528114529304756)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 51133398278219) (lf 3522847)) (node (lf 828750302635278472) (lf 136901614297269) (lf 57731273252903) (lf 3391835)) (node (lf 1384611) (lf 1630403) (lf 9298240007368016167116) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 11677769774) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417126) (lf 12396716465226405969936) (lf 2072701)) (node (node (lf 5570453523) (lf 131956025983066) (lf 5570453523) (lf 5570453523)) (lf 7852204085) (lf 68725718605909) (lf 3457327)) (node (lf 120407060603027) (lf 9150449853405299277976) (lf 62129454243881) (lf 3228009)) (node (lf 56628003266567) (lf 1630279) (lf 70926084153425) (lf 95667712540696))) (node (node (node (lf 11476770955) (lf 128655075131446) (lf 11476770955) (lf 11476770955)) (lf 62125695688721) (lf 16309199059) (lf 8657969217)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 16980353237) (lf 3391803)) (node (lf 14832345243) (lf 16980123835) (lf 8855486620552901755048) (lf 3391859)) (node (lf 3825606697) (lf 13490512009) (lf 64329148424243) (lf 10940022812))) (node (node (node (lf 1140973579) (lf 138550948364346) (lf 1140973579) (lf 1140973579)) (lf 132504104607913) (lf 16443416787) (lf 3424519)) (node (lf 819738705199775878) (lf 31339772813337) (lf 106994141370980030466244642) (lf 3293509)) (node (lf 10805813393) (lf 1581121) (lf 1941613) (lf 3416479)) (node (lf 58827026571307) (lf 981896882577490058) (lf 66528306159669) (lf 11677319203))))) (node (node (node (node (node (lf 1204359) (lf 12483584058) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 6241787981) (lf 112434528969722038816768052)) (node (node (lf 3154239499) (lf 15369502784) (lf 3154239499) (lf 3154239499)) (lf 32439284441139) (lf 14161600663) (lf 3211543)) (node (lf 48929945346057) (lf 31339772715033) (lf 1876069) (lf 3359055)) (node (lf 12953329809) (lf 1441222253865271344) (lf 68726792478765) (lf 3441023))) (node (node (node (lf 10134560903) (lf 16241680498) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 183623811153934) (lf 70926621024313)) (node (node (lf 6493974569610265067656) (lf 16107724912) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 1558295504352788506) (lf 3309861)) (node (lf 3959660571) (lf 136901614297241) (lf 15638257891) (lf 3244381)) (node (lf 1876137) (lf 696397) (lf 1974503) (lf 9664503824))) (node (node (node (lf 110512261243017) (lf 133052584837166) (lf 110512261243017) (lf 110512261243017)) (lf 11745452175) (lf 14027399313) (lf 1711436585663037532)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 68725718556701) (lf 3162419)) (node (lf 120409073868939) (lf 172627285393434) (lf 108807456308923179341512744) (lf 3506539)) (node (lf 100616656707719) (lf 13490512007) (lf 13577380161132188991536) (lf 13087473688))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 62126769446929) (lf 16309182611) (lf 3227907)) (node (node (lf 1677910023) (lf 131957099724906) (lf 1677910023) (lf 1677910023)) (lf 101717107957927) (lf 9298154428528259072156) (lf 3350935)) (node (lf 8117288054694580748428) (lf 16980074653) (lf 59930564976683) (lf 3277173)) (node (lf 11342766217) (lf 1663051) (lf 134706483716307) (lf 10469531676)))) (node (node (node (node (lf 1335435) (lf 1597603) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 14832738507) (lf 136905641320629)) (node (node (lf 385039) (lf 133053792796736) (lf 385039) (lf 385039)) (lf 63225475784723) (lf 14094483606) (lf 3391773)) (node (lf 10330573028832560988168) (lf 66524816023605) (lf 958565) (lf 3539279)) (node (lf 417827) (lf 106115288670369) (lf 110016824868412175078228012) (lf 3277185))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 1417357) (lf 7583965261) (lf 13872528070709319761976)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 120960977617098) (lf 3309863)) (node (lf 3959644179) (lf 106115288604825) (lf 128108608413863) (lf 3309923)) (node (lf 1026919682631073954) (lf 1679561) (lf 1892527) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 105565330604086) (lf 1812062219) (lf 1812062219)) (lf 26941189365777) (lf 1728595) (lf 139104597410012)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 1482901) (lf 14832853197) (lf 3408183)) (node (lf 981886983818403978) (lf 12550824091) (lf 136904835915977) (lf 3285391)) (node (lf 6715398561535624495238) (lf 5436416071) (lf 16175177937) (lf 126454038577176))) (node (node (node (lf 15944059559947) (lf 12483076154) (lf 15944059559947) (lf 15944059559947)) (lf 106114751783081) (lf 5973385299) (lf 3326211)) (node (node (lf 10256632912558071889926) (lf 133057014022256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 828762948696850582) (lf 1802400) (lf 3473729)) (node (lf 19193348110) (lf 16980123821) (lf 1630362445917274154) (lf 3375481)) (node (lf 15637815465) (lf 6107521035) (lf 134156727894194) (lf 15369207836)))) (node (node (node (node (lf 873787397950750854) (lf 1876131) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167022219) (lf 14027432077) (lf 139104933028021)) (node (node (lf 95667176464522) (lf 14631329882) (lf 95667176464522) (lf 95667176464522)) (lf 63225878437907) (lf 66526426767385) (lf 3440927)) (node (lf 720660063086346376) (lf 66524279021593) (lf 2007269) (lf 3342675)) (node (lf 1466531) (lf 614467) (lf 139104127639725) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 11677491246) (lf 13356032135) (lf 13356032135)) (lf 26941189349391) (lf 7583965201) (lf 16712106168)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 990912328639266970) (lf 3359023)) (node (lf 6107389979) (lf 7084382990303170461848) (lf 1908841) (lf 3457383)) (node (lf 56628540153895) (lf 1876173) (lf 62129722695729) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 12214640694) (lf 5033385995) (lf 5033385995)) (lf 62125695688745) (lf 12470404363979179180050) (lf 8658067521)) (node (node (lf 29139004497941) (lf 16644874360) (lf 29139004497941) (lf 29139004497941)) (lf 31339772796967) (lf 121510733455517) (lf 3522871)) (node (lf 1279072873654468628) (lf 12953542837) (lf 136905372803241) (lf 3457393)) (node (lf 3288670247) (lf 7047159881) (lf 1990771) (lf 136349643374616))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607917) (lf 7852499029) (lf 3514795)) (node (node (lf 12282175639) (lf 138554706460786) (lf 12282175639) (lf 12282175639)) (lf 100617260679318) (lf 1859683) (lf 3178821)) (node (lf 106113677893785) (lf 864793395117523100) (lf 15772442795) (lf 3219847)) (node (lf 8560118009301034123400) (lf 120410282221707) (lf 2007157) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 5436432399) (lf 9298276040562678857908)) (node (node (lf 44531361882121) (lf 15436636262) (lf 44531361882121) (lf 44531361882121)) (lf 102816619602099) (lf 1558296054712647754) (lf 3178789)) (node (lf 828750302635262088) (lf 106115288719529) (lf 1612345848116297798) (lf 3440987)) (node (lf 1417379) (lf 1663171) (lf 8855504637150434525356) (lf 102264245534736))) (node (node (node (lf 110510650499207) (lf 15369355310) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417102) (lf 16174948557) (lf 14020102025498824900700)) (node (node (lf 82814444134824463330082835) (lf 133055537627226) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363716797751741530132) (lf 51133398294557) (lf 3506479)) (node (lf 102814874558603) (lf 1531963) (lf 66527500755017) (lf 3309929)) (node (lf 56628540137479) (lf 6912811079) (lf 70926084153393) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 35737416605713) (lf 14295916691) (lf 14167680481138641338432)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828646) (lf 14832803997) (lf 3440955)) (node (lf 10805813397) (lf 12550840477) (lf 9150634525732254580904) (lf 3424627)) (node (lf 7046832169) (lf 15638077641) (lf 1666395641519816786) (lf 95667980976156))) (node (node (node (lf 1140973575) (lf 12885450816) (lf 1140973575) (lf 1140973575)) (lf 132503030800529) (lf 14295916693) (lf 3457297)) (node (lf 1253401) (lf 66524279136309) (lf 133606435250403) (lf 3342661)) (node (lf 12953329821) (lf 175926222979120) (lf 68727060930667) (lf 3539325)) (node (lf 58827831877675) (lf 1053954476615417994) (lf 68727329415253) (lf 11678277678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x163a47dc4630911 0x99c41a458f8a1a 0x96c3d048fd84ba 0x147a47fc8fd0f36) (w 0x1482480c3950736 0x1eca481c18b0322 0x23fc2e6490584ce 0x2426040823e920f)) (q (w 0x1ba4349c7830d25 0x1cd43b986ba9217 0x243e3c186e8921b 0x1bca488c13702d9) (w 0x19dc37846f38cf2 0x1dc2489c69b070e 0x1e0c35b47718ee6 0x245e29c8628922b))) (q (q (w 0x246645c813710e5 0x246e33d87810ca1 0x1b6a48ec7830f01 0x19d439b46db8f06) (w 0x1dba48fc5250e6f 0x2486328891d923a 0xbca35bc90f0d6d 0x1e0c3a8492385f2)) (q (w 0x19442e68781124b 0x1a7633c869c924f 0x1d42494c1bb0479 0x96c1c3492b922a) (w 0x24be3c58650925b 0x1e32498c69b0cee 0x1a62499c6510cf2 0xbca49ac6bd0eb2)))) (q (q (q (w 0x6c417b493781c6 0x24ee07a84909273 0x241a49ec13702dd 0x80c11f49078a72) (w 0x65c1568016927f 0x1b1e3ba86c69283 0xa6e0cd829b0d3e 0x187a4a1c30505bd)) (q (w 0x18143204945859a 0x15142e349478ca6 0xf64248494984ae 0x253649a816e9297) (w 0x5c24a7c6e90705 0xb04157495181d2 0x255636d86e892a7 0x255e44184d11125))) (q (q (w 0xea4393876d0df1 0xd6c43e44cb8996 0xd9c43347279126 0x1c2a393c72706e2) (w 0x9f41c849598eb2 0x257622284f292b7 0x1afc386c72b0e19 0x19ce33986d092bf)) (q (w 0x1df437546d185c6 0x50400b49618ef6 0x1e0c38d4963827a 0x259e33b86e292cb) (w 0x1a544b4c77d0db9 0x259e4b3872292d7 0x21ac403896310d9 0x225c409801692c7))))) (q (q (q (q (w 0x50c09d813f1027 0x22cc00b496392c6 0x202c00b496d905e 0x201c00b480b9102) (w 0x8b41bc480790d6 0x19c437f496f8722 0x19424b8c6a90752 0x24cc36b47878f0e)) (q (w 0x138426e83ba9267 0x25d633a86bc92e7 0xdda4bbc6ef0482 0x5324bcc1ab035a) (w 0x5220a6c14f001a 0x5a0a7c011002a 0x12ba40bc3bb102e 0xd1a4bdc39f0742))) (q (q (w 0x19dc36a497d850a 0x193a36ac69b05c6 0x1a5a4bfc5150a2e 0x19e43ad49818ce6) (w 0x200c00b49838b9a 0x1d643c4480390a6 0x9044c2c6510d7a 0x262633c86c0930f)) (q (w 0x1dea4c5c4d90775 0x19dc34d498d8efa 0x26460f481ae931f 0x20bc425826b035d) (w 0x19dc35f499391b6 0x1b2233bc69b0482 0x19ae352829d0cd6 0x264e4c9826f1095)))) (q (q (q (w 0x6ba4cac6f70751 0x1aa2417c8db105e 0x12ca338c19b0ce2 0x182c31b46a98196) (w 0x145c3078990932f 0x26460c986370c72 0x12324ccc5170bdd 0x65c17b499b88ca)) (q (w 0xe84249499d8326 0x25a4367499f873a 0x268e17283471343 0x1c1a4d2c60b0bdd) (w 0x1df438e49a78f06 0x195c32988909353 0xeec21f84ea9357 0x18e430a855512e6))) (q (q (w 0x182c31949ad8c6e 0x196432e8890935f 0x26ce4ac86989363 0x19543e949b58852) (w 0x58c07049b78fb2 0x5c2167c2cf0906 0x1af635e86750d32 0x1e024dcc0c1059d)) (q (w 0x1e063288385121e 0x5c2487c5390a45 0x20e400b49139226 0x267400b47ff8ffe) (w 0xb14070499d933e 0x144428b85ec858b 0x26f635e82409377 0x7424dfc45f0919)))))) (q (q (q (q (q (w 0x49c3f849c18326 0x1cac3c549c390e6 0x24c40b8469b8d36 0x144c28b8634938b) (w 0x272633a8756938f 0x272e28a84150b45 0xe1a4e6c2030691 0x1dcc3af49cf84b2)) (q (w 0x17403080a68ebf 0x1864b0838280bb 0x274642a81bb1171 0xde24e9c9610c85) (w 0x1dd433049d58592 0x66c001869f13af 0x276e0fe820513b3 0x90a3aec77d0eb9))) (q (q (w 0xc1444549dd8406 0x1adc1c249df91d6 0xa1417746b7847e 0x198c330800285df) (w 0x198e4c687528cc3 0x1b423a9c5f90bc5 0x1df435c46d18616 0x1f5a4f1c6dd13c3)) (q (w 0xd224f2c303060a 0x6941bc495592aa 0x80c42449e78346 0xc1441a49e990f6) (w 0x19e437249eb9062 0x1b960dd85248cf3 0x140e0cc85110a05 0x9024f6c6db0ef1)))) (q (q (q (w 0xc141c349ef9256 0x1c1e492870693e3 0x193a33ac6750ddd 0x19d43ab49258bee) (w 0x26864d082de8ceb 0x262a4f9c5930c9d 0x119425c498b89aa 0x15f449249f5828a)) (q (w 0x1d643a249258bbe 0x193a4fcc6e113ef 0xa4c1a349fb85a2 0x27fe101856e93fb) (w 0x27e62b789f90691 0x1b3c500c77d0e85 0x281633c83449407 0x1d0a495c92b047d))) (q (q (w 0xe8425c474393c2 0x1dd438949e1873e 0x211412c87ae8e27 0x2826119825b140f) (w 0x1912503c8ff140d 0x7e41aa4a0b8afe 0x283e1858890941b 0x172a508c4630971)) (q (w 0x1dcc39a4a138afe 0x285626783ba8e6b 0xeea50bc18909dd 0x13ac248840d07b2) (w 0x286e14282f69433 0x219a50ec1a30679 0x11ec1dd4a1f8406 0x18e4166861c9443))))) (q (q (q (q (w 0x133450a42cd8c66 0x222427c888a942b 0x2496492856a9447 0xbe4512c5370c71) (w 0x28a61608336944f 0x18cc31b81f30ab9 0x28b60f786389457 0x8fa517c9f70add)) (q (w 0x28ce3708a3192ea 0x1b024e5c2311395 0x7944e046c19306 0x28d617b898385e6) (w 0x1eee3e387bb002d 0xe4251bc24b0721 0x6a41418a398592 0x1de43224a3b834a))) (q (q (w 0x275c37b467b8cf6 0xe437bc3a90006 0x43c06c80d50076 0xb0c157410d821a) (w 0x16bc2d68500821f 0xa1c14889d893af 0x192c168861e947b 0xd741ad84e6947f)) (q (w 0x123423d84ee9483 0x6760ce80169487 0xb32522c4450775 0x17ba523c6330a2e) (w 0xaa417b4a4989ee 0x13cc20984ee9497 0x293e29b8634949b 0xbc2528c2a906a9)))) (q (q (q (w 0x7460d2831b03a2 0xe424b8c9710335 0xf7c2794a53845a 0x295e33c834694ab) (w 0xeea280c5110a01 0x123252cc1a7008a 0xfd425a4a5b88c6 0x12042f64a5d89b2)) (q (w 0x298623084b314bf 0x18da531c55b0c65 0x1e72532c63303e6 0x66a533c8310102) (w 0x106c054466b8cd6 0x103c259441b8826 0xd3c0a44a698972 0x1df434a4a6b819a))) (q (q (w 0x29be4b5816e94db 0x29c60c3844109e1 0x18b6328891d0c59 0x26a43c2491d8bf2) (w 0x29d6328849f14e7 0x29de1f483ef0ded 0xffa53cc96b0691 0x29ee25984af00ce)) (q (w 0x29f6170898102e1 0x113253fc6570705 0xec427584ef02fa 0x10642d04a81876a) (w 0x15c41a085e48b43 0x19ee33d871a8683 0x15fc2b54a83893e 0x29b6536871c950b))))))) (q (q (q (q (q (q (w 0x1d64543c7890ca1 0x291621f8a449513 0x2a2e1f681290949 0x1d163a287590e41) (w 0x2a361f68571093e 0x5ba547c12702d9 0x23c34dc6510d36 0x177c39587629523)) (q (w 0x7c40244a938e46 0x2a5e47f8386952b 0xb8254cc2a90bdd 0x2a2438549339266) (w 0x2a76498816c9537 0x2a7e21389b302e1 0xb82550c0831389 0xbe417049819302))) (q (q (w 0x2a9610b8a509547 0x1942553c27b0721 0x2aae3be8aa98f0a 0x2abe3208aad8ef6) (w 0x1e6a558c3670fbd 0x1df43c24ab38152 0x2ab431f477b8ef6 0x1bfe37f83a8956b)) (q (w 0x18ca55bc0f70f79 0x1dec3224ab98ba6 0x60c279477b8ca2 0x2af61e584889577) (w 0x10b42124abf9072 0xd2c33c878c9583 0x1bcc53f4ac38ca2 0x1b5e37a86d6958b)))) (q (q (q (w 0xd624480350919 0xbe41c84abf957e 0x2b260f98390958f 0x2af2565c5ab157d) (w 0xc9431c4abd806a 0x1d5e5448756959b 0x10542754a898b8a 0xeec568c419159f)) (q (w 0x2b56490891695a7 0xbcc56bc0331381 0x69456b4ad985e2 0x28aa56bc2f105e6) (w 0x11741dd4adb88fa 0x2b4e22e8ad295bb 0x1e2e3c586550ca1 0x2b2a56dcadb0775))) (q (q (w 0x2b7e41f883915a6 0x1ef2490c9210c5d 0x14e428f4ae18306 0x2b960f582f495c7) (w 0xbca573c31f05e1 0x1be41d44ae98196 0x1b7655586dc8df3 0x15343194aab8692)) (q (w 0x2bb623e863295d7 0x193a577c32305e9 0x4dc1a54af18c16 0x212c4b98af095e7) (w 0x2bd641c883f0caa 0x18e457bc1e90ab9 0x2bee0be879a95f3 0x129257ec0830f35))))) (q (q (q (q (w 0x2bec27a4aff826e 0xea257dc42d086e 0x13dc2f646fd8dfa 0x17d4163861e9603) (w 0xc541c14b038bda 0x14940ed854a960b 0x2ac441941db8a3e 0x5ba558c1370252)) (q (w 0x2c1e38587590d32 0x484584c0830852 0x1c8e39587229617 0xd1a395c1470971) (w 0x2b8c4224b0d8dba 0xc5455b4b0f9082 0x193a4f5c83513d6 0x2c463088ab789ba))) (q (q (w 0x128a589ca9b0849 0x4b4539c65114e6 0x2c5e4b9864e962b 0x1df438e81290945) (w 0x148238ec6510f0a 0x103427547858362 0x12ec38e4b19881e 0x190a58dc4e30fbe)) (q (w 0x128c38d87830ef2 0x1c723c1c1290e37 0x138c3ef84bb089e 0x20fc41c845d0776) (w 0x5ba38ecacb1076 0xef42144b1d8106 0x38c3ac84910e16 0x1c2e32889c50f12)))) (q (q (q (w 0x1c2a3c4c303070d 0x2c7e3cd870b8106 0x2c86275842d0882 0x20fc22e83bb0e3a) (w 0xbc238ecacb1072 0x1c72591c2f30066 0x212238ecacb08c6 0x1c7457acaf50cb2)) (q (w 0x1c7656f85a5108a 0x140a56fc3230c6d 0x31416245038746 0x14060cc8500858b) (w 0x73a15ac1970569 0x145c30d41cf8326 0x187628b861c8c37 0xaca282c1990a09))) (q (q (w 0xe8423542b3832e 0x8660ca821888d7 0x87a10dc1950435 0x65410e421f832a) (w 0xff61cf83fc843b 0xf2a0e9c19303a5 0x65c15843cb873a 0xabe0cb82ae8563)) (q (w 0x187a4a2c5171289 0x14542cf461f8a2e 0xffe1cf83fe8b3f 0x15721fdc39f07f5) (w 0x144c2b0455d8a26 0x168e28a85a28ac3 0x157a2cec5150b39 0x65c4a9455f8a26)))))) (q (q (q (q (q (w 0x281e1be8a0692a7 0x28fa4ebc19913ad 0x6341054a3f8902 0x245e32c89168417) (w 0xf0a2a3c50b0a8d 0xe5c1f943c3872a 0x8360c6820c87e7 0x152a2a4c50b0a91)) (q (w 0x143c304454b8a16 0x181e28786068c13 0xa6214ec18f0539 0x62c0e04299831e) (w 0x164628685908383 0x115a2c6c50d0b19 0xe6422c44578732 0x8260c6820888b3))) (q (q (w 0x13ea0e1c18b0385 0x64427e44fb8322 0x252632c894889fb 0xa6a087c197021d) (w 0x6840e8429b831e 0x74626f8a808343 0x29da4edc18d13b5 0x271c4d64a77872e)) (q (w 0x2a0632b8780935b 0xa336c66d0005 0x1994001466f8cde 0x199e33380028ccb) (w 0x92001c6690005 0x1a0c05f40258cfa 0x2fe34280be8cd3 0x66a33ec69f0335)))) (q (q (q (w 0x1a8c0cd46838d42 0x1a7e352819a8d0b 0xafa0cdc6a70335 0x1bec1d442bf8d9a) (w 0x19463c686508753 0x197a350c78f0cbd 0x1df4347465f8f22 0x19a63be86688d1f)) (q (w 0x92344c7730d11 0x1dcc05f40258ee6 0x19fe3ac867e817f 0x1a42340c6f50d01) (w 0x1bd415f46918dea 0x1a8e3ba872c857f 0x1ac2352c7750d55 0x1ddc33246a78eea))) (q (q (w 0x1a0e3bb86828ccb 0x199a355c76d0e79 0x1db434246678eda 0x1ac63b686f88d0b) (w 0x1a7a001c74f0005 0x1d3c1d4469f8e9e 0x1b3639487048753 0x19b237ac7290e29)) (q (w 0x1ca437e466d8e52 0x19be373866e8df3 0x5a0c9c193002d 0x65400b41998332) (w 0x65e0cb8016832b 0x5a0cfc19f002d 0x206c00b46e7901a 0x1bf641380168df7))))) (q (q (q (q (w 0x5a382c823002d 0x20ac00b47158fba 0x1cb640f80168e53 0x6ba00bc799002d) (w 0x3c0d740098012 0x4e00981ae801f 0x13ea0d7c80f035d 0xe6c27e44fb8736)) (q (w 0x13ee28484fa89fb 0x140227ec50909f9 0x1444282473d8746 0x1d3e28889d68a0b) (w 0x6623acc517147d 0xe4c37341998746 0x6be44d81ae8dcf 0x1bf237dc89f0df5))) (q (q (w 0x229c38246fd9156 0x1c563f487148e0b 0x1cb2394c8af0e51 0x1e8c00b472d9146) (w 0x1db632b8380802f 0x212a3b9c659120d 0x17142be857f162e 0x210c41f88390a72)) (q (w 0x20fc56e47758e3a 0x1c223bbcabf1072 0x25a41a3477d9352 0x1e3e09683468f1b) (w 0x1c7441c85010bd9 0x1e6601489c08f23 0x1f760078009032d 0x10b421f87751089)))) (q (q (q (w 0x203625d84f08eeb 0x27243ba8b1b09d5 0x129a3bac44f150e 0x206e09b880f87da) (w 0x210441d87750eed 0x2aa23bac8490f22 0xfb453a481f9352 0x10fc27584bb1047)) (q (w 0x1ddc41f8a2b089e 0x1dd43c8871d1086 0x166458b47759076 0x194c32c884b108a) (w 0x29f23c8c83f1072 0x1ef441880e90106 0x61c0c283230f36 0x2c5c4258657106a))) (q (q (w 0x20fc41c828515a6 0x212431b82f9149a 0x14042f685ef0f22 0x1ddc3ba871d1072) (w 0x1e4621f85b08eeb 0x209e29f854112e1 0x12ec415caad0c85 0x275e25d8642920f)) (q (w 0x28fe00380cb1469 0x33c1aa822b0439 0x246c3744a75801a 0x25cc483884a95a7) (w 0x2c6e2fb883f1072 0x1c7458d879109d5 0xe123c8c7770eea 0x1d5c2e54b1b8de6)))))))) (q (q (q (q (q (q (q (w 0x2c9e33a85ca964b 0x129c594ca6d02dd 0x20cc09b83ed0106 0x1384538879b06ba) (w 0x194c32d884b106a 0x20c5944b2b9092 0x127c3ef879b0252 0x293425d84e3030e)) (q (w 0x210c41d84eb07da 0x1b2a596c43f089e 0x2cb441a4b2f8cda 0x212c32a8657108a) (w 0x2afc2278b2b0c16 0x1c7442187750f22 0x5223bac83b0eee 0x17d4066834f02b6))) (q (q (w 0x12bc1fb840d09e2 0x133c41c850114d2 0x1ddc3ba871d08c6 0x10fc57a88448eeb) (w 0x20c0b84415882a 0x1e363c686948eef 0x17d23c8c47b14bd 0x212252fc5ef08fa)) (q (w 0x1844306884b0ca6 0x2cae583842a957f 0x2cb649787231515 0x2a14598c5a71089) (w 0x212c1f68a8713ee 0x1e44421883b09ee 0x2a1a599c4cd09ba 0x210c4228a8513ee)))) (q (q (q (w 0x12241de8b12966b 0x10b453d883b07da 0xeec3ba8b3309d6 0x1c744218839107e) (w 0x2cce53684a69627 0x2adc2cfc2310b3d 0xeec22e8b12956f 0xe12589c839107e)) (q (w 0x18345754b3791fe 0x112c57e84269673 0x13145454afd885a 0x2c062278b009677) (w 0x2a2a59ec137068d 0x1f7c25d857f0cf6 0x23f233dcb3109c6 0x2cec2e587df02fe))) (q (q (w 0x1c244d389a90ea2 0x21142bf8083084e 0x10b4220843f0f36 0xfb4526867b09d6) (w 0x1c744218b130eea 0x1c2657d87de8cf7 0x1cc257dc4c51659 0x109a59fc4fb0cde)) (q (w 0x5f42784b419536 0x2a7e0418a9e9687 0xe1a593cb270709 0x29bc1a44b4595a6) (w 0x4c00487fe94df 0x113c2f84b47801e 0x2d2e34e81709693 0x172a5a6c2d10c3d))))) (q (q (q (q (w 0x2c1c2134b4f886e 0x2ac45a8c083160f 0x1104558c3ed0f36 0x212c38e8843085a) (w 0x2c1a5a9cb130cf6 0x13aa5aac083086e 0x212c58984e116a6 0x7fc4b8467b8cf6)) (q (w 0x29261428a4896a7 0x248a5abc57f0ef5 0x15fc5924b59850a 0x2d6e23184ae964b) (w 0x20ec2678b5d881a 0x13aa5afcb130cf6 0x2c4c33d883b099e 0x78c178467b96be))) (q (q (w 0x2c9e2bf8b269627 0x2d762678b5d09d5 0x2bd25afc3c90925 0x1c744228ab70b3a) (w 0x20e441f83bb157e 0x16763ba85a70cf6 0x1dd420c8af51661 0x1054275867b0b3a)) (q (w 0x241a20ac67b0b3a 0x212c20a88470bf2 0x20e441f83bb09ba 0x19ee4c686428b3b) (w 0x1fe03f83c10851 0x129438ec45514ed 0xef421247758946 0x16762ce8848957f)))) (q (q (q (w 0x28aa57ac6f30705 0x20e441f83bb0902 0xfb45414b318b3a 0x14ac2444a838afe) (w 0x120423d8b310c66 0x167441c883f0776 0x2d865698a7e9663 0x2bac5b1c47b1579)) (q (w 0x20fc1dd84811662 0x2d1a2cec59d1072 0x2bae41f832b0662 0x2b1a598cad30705) (w 0x12ec5964ac78496 0x2d9e4ac842a96cb 0x190c3c785dd0945 0x2dae485838296d3))) (q (q (w 0x253a5b6c5f91055 0x1ef44a7c91b062a 0x11340c38183106a 0x21242ce84ef09d6) (w 0x2dc655f848896df 0x13ba5b9c17d11fd 0x38c2484b758b3a 0x2de6142893696ef)) (q (w 0x1cfa5bdc5f70bbd 0x1d742ef4b7d8df2 0x1d844ac8afc96ff 0x193c42585f90bbe) (w 0xfb427c844f08fa 0x173c4218841157a 0x211c41c85a50b4e 0x1a6a2e7c4eb082a)))))) (q (q (q (q (q (w 0x2bf604187618252 0x169c55e4b818fbe 0x2e060bf8b809707 0x20e441f85cf0775) (w 0x173e4248b6f0b3a 0x1ffa5b7c44d09d5 0x19c2468035018e 0x116c3ffc4af0966)) (q (w 0x20e441f83bb170b 0x15fc5574b878b3a 0x173c5c3883a9713 0x2e1e4988b1c8b9f) (w 0x25c25c5c1271639 0xa0a5c6c58b0b12 0x2af2141c391045a 0x169c2e8863308fa))) (q (q (w 0x20fc1dd84eb089a 0x17445764b8f9072 0x16ac56d8abc9723 0x173c41c883f0b4a) (w 0x165c1648b4695b7 0x185453286370c9e 0xbe453f4b93907e 0x2e5e2fb8637172b)) (q (w 0x5f43918b3b0fbd 0x173c2ce8b8f125e 0x2ae42cf4b7596ea 0x2dd442586150c9e) (w 0xeec2e7859d09d6 0x2b6c4218839107e 0x167c32745cf9076 0x173a56dc6150b3f)))) (q (q (q (w 0x20fc1dd859d170a 0x48425a459d9072 0x193a5bac3e70b9f 0x113c2464b8f8c2a) (w 0x13140968b689733 0xe1c33a85cc96d3 0x4a426284a28ceb 0x28fe0688a3e9737)) (q (w 0x186a5cec9a91515 0x2a4c24f4b9f85a2 0x2e861de84929527 0x193a5d1c57f0c81) (w 0x20fc5a34b9f973e 0xf0e00e83c2968f 0x208a5d2c3831069 0x19c43a64ba7889e))) (q (q (w 0x2eae2fc8ab49753 0x15142e681dd0c55 0x2ebe2bf863e975b 0x2ec61de844f0911) (w 0x124424480cb08d5 0x2ed62fc86429767 0x10922c6c74b0b19 0x147a1e1c4270786)) (q (w 0xf2449d4bb7883a 0x184422e85ec9773 0x2ef607b84909777 0xffa309c6130bdd) (w 0xb6414c4bbf8822 0x2f0e1b4800e9783 0x10a4212805307e5 0x2d7e07d8b5e978b))))) (q (q (q (q (w 0x15aa5e3c3bd0921 0x1ffa5e4c40b0806 0x1aac3a547ff88c6 0x2f2e33887408d57) (w 0x8625e6c3c50911 0x17e45d74bcf8456 0x2f460a08a10975f 0x2f4e0a383f90969)) (q (w 0x872162c2c50235 0x2b5a5eac35506ca 0x124256bc61f128a 0xb0c1594bd78792) (w 0xb825edc35517b3 0x3341794bdd850a 0x17c4090897c97bf 0xc4c3b64be18966))) (q (q (w 0x34453a4be384ca 0x2cde59b883494eb 0x20d459b8b0515c1 0x16ac2bf884295c3) (w 0x1dcc47f88410b96 0x1dce20a842d088e 0x2e3418982650701 0x191432186050c06)) (q (w 0x4744dc811e966f 0x111421f859c9373 0x2b842774be589d6 0x19443798be5108a) (w 0x211c2fc89071092 0x2eca5f3c8491096 0x2eca5f4c3b107b2 0x13ca5f5c3b1078a)))) (q (q (q (w 0x1d5c3b94bed97d2 0x2b865698ae08ee7 0x2f94422877309da 0x13b65f3884b1092) (w 0x2574422877309e5 0x212c5f384151092 0x12344f58b608ee7 0x20d4425884908c6)) (q (w 0x38c5cc49eb97ce 0x210c4e2882317df 0x5f43cd80830b4a 0xebc4f5883b09ce) (w 0x12ec5f384150762 0x2c3a276c4ed0ee6 0x122427b83bd078a 0x212441f84631606))) (q (q (w 0x2b8442249eb8762 0x13b6424877309da 0xa143b9c44f0bc5 0x17e44838be495c3) (w 0x241e424884b108e 0x109a587c3e70969 0x263c0418b1d16ea 0x211421b892f0e1a)) (q (w 0x4a441d4907920e 0x1f7c3cd8b1d120e 0x13b4277817f030e 0x26344eb892f131e) (w 0x211c42485f91552 0x290441949079096 0x2aa44d484a3026e 0x113c231883b0976))))))) (q (q (q (q (q (q (w 0x13bc27983d90912 0x10541d883af09da 0x26a45cd4a41920e 0x2c742278b758d2a) (w 0x20ec1ec81290912 0x2f9e20a87ff09d6 0x1a5c39a85a513d5 0xf14071850102e2)) (q (w 0x118c5818489091a 0x1e6c0418be709ce 0x29040bf81870fbe 0x241c20a83af0762) (w 0x20fc41c884b09da 0x25cc2688bec89db 0x13b441f883909de 0x13b45678b9e8a03))) (q (q (w 0x16645cf4907876a 0x241e483859c93d7 0x111c3cd842d0e15 0x241e4838a4189d6) (w 0x20ec2728b650fbd 0x2b3e276890709a2 0x114422a80e714ed 0x4a425184a502da)) (q (w 0x1ff441e81830f7a 0x2e0447e85cc96cb 0x14e45b2879b086e 0x1c8c4e48beb1082) (w 0x21144978a87131e 0x20ec56788430b4a 0x139426883cd0fbe 0x140448384bb12e6)))) (q (q (q (w 0x211c276883f1072 0xaa417845019092 0x47c06080e091fb 0x290420a40c1823a) (w 0x26cc21345018a02 0x2a745f784a2920f 0x12ec55489a90252 0x134441d84e50fbe)) (q (w 0x1daa276c4ed0a02 0x1acc10545018ce2 0xf1c2484a418d0a 0x113c1f38924959f) (w 0xad2492c4b3096a 0x2e0617b82f50582 0x8625f3c3c50921 0x3ec5eb421980ca))) (q (q (w 0x2fb6199839097af 0xb325f7c4810599 0xb325f8c3b10aaa 0x12a45b84bf38a9e) (w 0xccc31c44a987ce 0x28c083817096e3 0x79417581ce97eb 0x2fde24885350066)) (q (w 0x2fe630b831d0c69 0x2fee1e28bf70c71 0x29742ca83510af5 0x17144224a5d87ea) (w 0x2aca5fec5370aaa 0x85c03d808300ee 0x15ec12581710422 0x12442be85cd01c6))))) (q (q (q (q (w 0xf8c1ef8bfd108a 0x13b429b855507b6 0x2ffe2d585029567 0x30061d883df0599) (w 0x30043cd84410b39 0x13ac216883f0e16 0x1a7458e4c0389da 0x2a042dd8644980b)) (q (w 0x10dc3cd8187106a 0x20ca603c91b0ef2 0x12a40718ab3151e 0xf6c4228c070922) (w 0x30041668bf109e6 0x134c3ef84bb1096 0x263c48d87510a06 0x16745f9892f0e1a))) (q (q (w 0x20ec60184cd099e 0x822254c83f09da 0x2ff2559c67d0d4e 0x13cc4228c070afe) (w 0x210c60082cd17e2 0x246c3a884bb1096 0x300c26684cf0b3a 0x12a441f84ed1076)) (q (w 0x12a42688b208953 0x111c58f4bf39076 0x13ac2168bf30b3a 0x12a641d84a909a2) (w 0x2c7e3c3875f0bbd 0x18725f9c31d0c6d 0x15445664bfd85a2 0xec41da859c9807)))) (q (q (q (w 0x15740d2861c980f 0x16942d58c099456 0x20fc1668bb307b6 0x301c27684a90936) (w 0x16744b98b209817 0x302c41f883907b6 0x301c254849b1766 0x29341c58ba49643)) (q (w 0x20d22cec2f90b3a 0x10dc3854a97952e 0x13943ef8b650f36 0x2fa427584f30976) (w 0x263c391859d079a 0x126c48d892f0dd2 0x13b431c88470952 0x302c59085a5108a))) (q (q (w 0x2afe2168abe8b3b 0x1c2625d84c50e11 0x1c2441185d90c7d 0x2cd43a887790b8a) (w 0x12a41f688471236 0x167442188450afe 0x20fc16685370a9a 0x17664258c0709da)) (q (w 0x291a384c3bd1765 0x1c2428f8b218a6e 0x210427c87870e6a 0x210c423849b0bb2) (w 0x301c27684a90b3a 0x13ac55f8bb28bb3 0xfb424d892f0e1a 0x301c254859d1086)))))) (q (q (q (q (q (w 0x20e441f85d912e6 0x13aa55fc4ed0a9e 0x25cc1de8ac19582 0x24bc3868beb17ee) (w 0x20e4282849b107e 0x12a42ce884307da 0x13b455f86390bb2 0x76c3558590957f)) (q (w 0xf5420485b5044a 0x109428f856b0ae2 0x2aa438687351402 0x13e4384892f0f0e) (w 0x176431e8abf1082 0x167442183ed180e 0x126c2768621107a 0x1c720edc8470952))) (q (q (w 0x1d7c3c344a988a2 0x2b2c1ed84888b3b 0x1aae3078bf28bb3 0x17d2030c0610c85) (w 0x3a40b6471d88d2 0x106420884ae957f 0x2cd607184929597 0x13cc273817f16e5)) (q (w 0x246c3a885cd09d6 0x14dc1d78c070936 0x2d960ed841507be 0xf6c5b288fb1075) (w 0x20d25b2c1db082a 0x1e6c279818716c2 0x18dc17c8b65086e 0x76c20a83df1096)))) (q (q (q (w 0x17dc4154b6589da 0x2d964258b6516e7 0x2d945d2cb730c65 0x2a5a5b2c84b09da) (w 0xe3c2ea4a9782fe 0x29fc31f88350afa 0x257448d86e90ef2 0x18cc31c85f705f2)) (q (w 0x2d944228a450aaa 0x1054603883f1072 0x18fe42584ed03b6 0x76c20a83df09d5) (w 0x13bc2238a9696cb 0xbe448d86e909d6 0x13143ef8b650c72 0x18fc25d884b1076))) (q (q (w 0x1ffc27681db082a 0x18fc25d8be5108a 0x2bd4392463f83b6 0xc8c41a81290946) (w 0x20ec27287df05f2 0x18cc1ef84eb09a2 0x105431f860b0c6e 0xd523ffc4ed03b6)) (q (w 0x48409688330aee 0x1c8c14284a30bde 0x1ffc418892f1266 0x1764248844f01c6) (w 0x1f7c31b82f907b6 0x13ac268883b09ca 0x1054305863307be 0x16c431f84ed03b6))))) (q (q (q (q (w 0x182c319854f0aaa 0x13b40ed84150c7e 0x18cc1ef84eb0976 0x76c20a863f0c16) (w 0x13e428f41db89da 0x186630c863689db 0x18fe1d886151455 0x18ca3ffcadb0775)) (q (w 0x2e3c1dd483387be 0x17dc31d4a979316 0xeec2ca8b9e8c77 0xdbc1b58b4695b7) (w 0x984132867095eb 0x15040db852096cb 0x2fce01781ce97cb 0x1da637c87690c0d))) (q (q (w 0x1232280c5010c0d 0x17b2603c46701f2 0x17ca605c45d0c1a 0xab41aa4c0d85d2) (w 0x30465368172981f 0x2882609c137094a 0x1b2414c4c15881e 0x306614285ee982f)) (q (w 0x18e24f5c3b513d5 0x15c260dc551066a 0x259c1a44c1d89f6 0x2b6e4b98ada92cf) (w 0x18d260fc28505e1 0x9f45758b470c2e 0x26a43ba4aeb84ee 0x2c2434a83c1077e)))) (q (q (q (w 0x1f7c2628129163a 0x20d43fe883d02fe 0x2d523bac1db0cae 0x1f7c3cd87fd8252) (w 0x197441a817f030e 0x113c2ec483d83b6 0x20ec27584bb0946 0x30860748a7c8bb3)) (q (w 0x193a611c6490c65 0x291430a84dd0ba6 0x1d1a612c83f1072 0x309431947478e1a) (w 0x20fc41c8a450c2a 0x309e5948b3a984b 0x1f7c0418c298252 0x13cc0c3817f0f36))) (q (q (w 0x211441a85a51086 0x30ae0ed86550cae 0x26a430585d90c65 0x5bc58486950e12) (w 0x1e6c21b80830252 0x20d41f681871086 0x1374279865d107a 0x212c27584e50fbe)) (q (w 0x176641d81db1856 0x9e424681110311 0x7ac5498b47089e 0x211c2ea84f915d6) (w 0x17dc30586170c92 0x2104421863307da 0x169c2d289ad0aaa 0x12ec27985d9108a))))))))) (q (q (q (q (q (q (q (q (w 0x139441c883f12e6 0x20ec615884b09d6 0x4a45948a8a8bb3 0x210c594c08315d7) (w 0x21140c385a50f36 0x212432d8659106a 0x12ec27287df0bb2 0x30ac42584f309d6)) (q (w 0x13ba2ecc1db1076 0x18cc42384810eea 0x2104236879b082a 0x291422584450ba2) (w 0x194c42288490b4e 0x76c41f88390caa 0x182c4194775885a 0x2e4c3844c2b882a))) (q (q (w 0x1e6c0948b091086 0x20f40c387df07da 0x20d421684ef02fe 0x30ac61288450cba) (w 0x176441d87751096 0x192c319470983b6 0x1c2441ec97307be 0x1dd4425883f1072)) (q (w 0x210a384c83b0bb2 0x21142d2844b1562 0x212c38488490cb2 0x76c2ec842d0eea) (w 0xa4c52b45d99076 0x1a544c686468e13 0x1754074857d02e2 0x17dc191838f1062)))) (q (q (q (w 0x1ef404186330c72 0x15540c381850f36 0x195c4228849106a 0x212c1dd86550ca6) (w 0x12ec26884cd099e 0x20fc41c84eb09e6 0x2e121c7c5d903b6 0x19544228a45099a)) (q (w 0x76c41f88391096 0x18e23bac38f0bb2 0x1942bd48438662 0x15440a485030b62) (w 0x12bc57a835d08ca 0x1134568840d096a 0x13bc0c3817f07be 0x18e252bcc2b09a2))) (q (q (w 0x20d41c78a570716 0x134427788450cba 0x295e0ed85d90eea 0x111430a8ab9152d) (w 0x295c522843f887e 0x176441f88390eea 0x2e145224775871e 0x1964425884509a2)) (q (w 0xe3c3ba88490ca6 0x17640ed883f1072 0x18dc2408bfc83b7 0x17661688634871f) (w 0x1dd630286031719 0x64a41cc12d0945 0x218a52bc0330196 0x8541aa4ab1862a))))) (q (q (q (q (w 0x2bd61f684a49573 0x2e162a185451719 0x2e3609781330cdd 0x190a5c9c30f0705) (w 0x19f2612c383057a 0xe12615c24d04a6 0x4d4336495592aa 0x137c1dd4c2d8262)) (q (w 0xc341c14c2f89c6 0x934129819a9863 0x30d616183549867 0x2164009800f1005) (w 0x2f414d4c378012 0x12d406784ae9873 0x12e410a83fe9877 0x15c261ec35514d2))) (q (q (w 0x216461b4c3f87da 0x9ec1978390986f 0xdb41b48c369883 0x200c4a0871c9887) (w 0x183c2f74c4590a6 0x2c045424c47854a 0xd641ab8c369603 0x59c11780749893)) (q (w 0x59e12e823e80eb 0x282a625c12902dd 0x12ca626c9cd13da 0x6c41204c4f9316) (w 0x28043ae892498a3 0x2fbe5f78632924b 0x3142166cc090599 0x295c2484c099312)))) (q (q (q (w 0x262411f4a578912 0x314e3a885cc98a3 0x24aa360c6c10481 0xdea495ca130406) (w 0x315e1168c558586 0x65a62cc2ed06a9 0xb1c1574c5b8192 0x17d262ec5f50bda)) (q (w 0xb1c2fa4c5f88c6 0x17d2630c4630bda 0x318e2318c61055e 0x2c9a632c21317b5) (w 0xffc2584b2784ce 0x26864d0834698cf 0x31a61aa83570565 0xd12635c4190b45))) (q (q (w 0x1d0c2b749e393c6 0x31b61e283ba8e87 0x6940f282b505e5 0x2762637cb811382) (w 0x1e7a638c1bd036a 0x271c46b4c7384ba 0x31de4c4823c98eb 0x1e2263cc29305bd)) (q (w 0x14244ec478984b6 0xf6c2484c7b8736 0x31fe11a834498fb 0xcda640c0850481) (w 0x18dc53282c90716 0x32163258bfc9907 0x307a4f1c9e30485 0x19e411e83450362)))))) (q (q (q (q (q (w 0xa1c1a24c1f9312 0x286e0d88a1a990f 0x2762644c4f91175 0x55a645c06f00e2) (w 0x1782095c12b01aa 0x182c54c4c8d89f2 0x144c1b287dc991f 0x299431989530582)) (q (w 0x17b41d080d10c6e 0x2c22160c60b0bde 0x1af41214c91886e 0x324e07489c48d7b) (w 0x90a64ac4370b99 0x23c4e24985930a 0x261a64cc0e9192f 0x96c4894c9b8376))) (q (q (w 0x1e2632e8788993b 0x327e1fa84cf0969 0x1fd2650c4630bd9 0x23ca651c877024e) (w 0x19542e24ca58cba 0x32a634e816e994f 0x1ad2502ca050ca1 0x223a104c2090cda)) (q (w 0x1bf2655c7b104e2 0x32b6469800f0012 0x32be137826b0011 0x32c6137826b0fb9) (w 0x201a659c22b043d 0x32d6438800f0012 0x74e12485af03a5 0x32d23bec77d084d)))) (q (q (q (w 0x1c1c2134cb58026 0x10dc1f68a130e0f 0x3c009880a996f 0x251265cc8870012) (w 0x122a65dc5ef14be 0xfb44414cbd88ca 0x12e453483fe997f 0x330e118864e9983)) (q (w 0x33160f581e50491 0x139a663c74f0bdd 0x1092664c4eb135e 0xfb42134ccb87da) (w 0x333e233848c999b 0x1c82668ccc503a5 0x2d9e24f83bd16ce 0x22669c1cb05ed))) (q (q (w 0x1ec266ac32b0662 0x1cf266bc7b50bf2 0x139a66cc5a50b4e 0x216a66dc4ef149a) (w 0x105c03b4cdd89f2 0x2d2220bc0a7015a 0xec42734b498bee 0x33862778cdf875e)) (q (w 0x3f2671c3310721 0x922672c48d006a 0x111c1dd4ce78126 0xec457c4ce98882) (w 0x12d257cc6370c3a 0x171a675c3f90282 0x2d45e04ced8a72 0xfb45a04bc18572))))) (q (q (q (q (w 0x33be03381489683 0x157e2ea85a70abd 0x13aa678c3670311 0x11241dd4cf3948a) (w 0x33d60a184b28893 0x11ac5d980070795 0x19542bf8a8899ef 0x33e6101856c9513)) (q (w 0xeea67dccbb05e5 0xc8c1784cfd8a9e 0x13e448f8a8699ff 0x15861ef8560923f) (w 0xe42680c3230c71 0x34161378d03863e 0x17a4683c0d10569 0x272464a4d09858e))) (q (q (w 0xec41da844c9a17 0x343e22785f49a1b 0xbca688c3ed11d9 0xc8c56f848d1a12) (w 0x249626889249a13 0x344e24483db1579 0xad268ac7330a41 0x345e17a82f10192)) (q (w 0x124268cc42d09d5 0xf2c2474d1b8796 0x12241ed8638891f 0x347e28e82409a3b) (w 0x348613e8277186d 0x5c2691c4d309dd 0xe8c2824d25811e 0x1d3e1d1874e8a0b)))) (q (q (q (w 0x1682642c4811909 0x144c57b45a18a2a 0x31060c08c4095ef 0xe1260ac3a11829) (w 0x19545094d278cae 0x1f7600987dc9427 0x282a5dac6531769 0x3ec6694a0b8caa)) (q (w 0x2fc61d98bf099a7 0x31ea5c9c6531725 0x25ec53d4c7b8322 0x2c0e4dd8b029a53) (w 0x1da231fc3b90c7d 0x195462647698a1e 0x2c9e32e8b26989b 0x2b52104c18d0411))) (q (q (w 0x194c48e4ad58cb2 0x2eb632c8bac923b 0x2e12030c65700c1 0x195c6124b858a16) (w 0x1dd62868774984b 0x209a638c18b18e1 0x267c50c48278a16 0x34ae3298aae9433)) (q (w 0x25e04b80050131 0x2eba04cc1af0fb9 0x195c4aa47dd8cb2 0x2ebe0068c6492ab) (w 0x24aa632c6571409 0x21c465a492b8caa 0x297c30f85ee996b 0x34be0e58b809a5b))))))) (q (q (q (q (q (q (w 0x34c600280070291 0x2ed2699c4bb09dd 0x13e42904d35898a 0xad400389c09a6f) (w 0x34ee06785f49a73 0xc6634186d90631 0x1b66472853911f1 0xec41da847b16dd)) (q (w 0x70635681c096df 0x17ba2a4cbcb0a91 0x10dc3d046ad8a66 0x238429c88f49797) (w 0x237429c88ea9a7b 0x3c00986fa9a7f 0x3506137826b195e 0x2400780130e51))) (q (q (w 0x31c07e4d4391ae 0x5ac1f689069a8b 0xf8e1f1804a82d7 0xbca18bc31712e1) (w 0xaa465d490781ee 0x1d163a285709a8f 0x35263bc89651675 0x352e69681c90e79)) (q (w 0xafa506c1211419 0x284a15fc31101ae 0x168c2bd4d4d886e 0x236a2d1c3f9193e) (w 0x353e46b88d30bf2 0x1ca44b685f91959 0x353c004800f0026 0x3c009819892db)))) (q (q (q (w 0x2626a8c5110012 0x4c0c94d53853e 0x355e0d7800f1aab 0x1ec26acc47d0c39) (w 0x17e44774d5b886e 0x13144604d5d91e6 0x10341ff4d5f8ff2 0x358e2fc88629ac3)) (q (w 0xb326b2c3df0ab9 0x14e43154d678902 0x35406b8c8a9ad3 0xd26b5c15902ae) (w 0x1bc0ac4d6d88c6 0xfe43954d6f80ae 0x282c3318a128e57 0xd541b18d528cc7))) (q (q (w 0x2ffe5ff857a9ae3 0xcc1794d7387ce 0xbca6bac2a911fa 0x35de01981c71aa6) (w 0x18e26bcc5371929 0xa7c30e4d7b87be 0x1a0c0e04d7d8552 0x36061f384b89aff)) (q (w 0x354a6c1c0f905e5 0x361617982f50392 0x190a5b6c65316d9 0x1de45a4c4a31692) (w 0x361e497891b0e46 0x18e26c4c5571a01 0x26e26c5c3310aa2 0x6141c884ef03da))))) (q (q (q (q (w 0x363e0c283909b1b 0xcac6a84d91865e 0xc741928d509b27 0x187423e80349b2b) (w 0x1940348a108c3b 0x26343748b369b2f 0xe026cccaa91236 0x4c3dd4d9b92ee)) (q (w 0x1f3400487cd001e 0x36762ce85e28f77 0x4c00780090e59 0x24c449e4d9f9196) (w 0x6526d1c0831b43 0x6bc6d2c0130012 0xbdc17982c903ca 0xc7c6a88d2c9b4f))) (q (q (w 0x49c3f54da98646 0x36b60b7893d1b57 0x1d0e1018743127d 0x90c29284230ae1) (w 0x1b844ba873713ee 0x13e40dd8203068a 0x16945a386fb1b3e 0x32d414985a90b4e)) (q (w 0x2644d28cad06ba 0x4c00780091aa2 0xdac1b7862118ea 0x108c1788c368847) (w 0x26400980090326 0x6bc3108c75001e 0x1fca211c36b06de 0xd141a38203024e)))) (q (q (q (w 0x2d1e6d6869512d2 0x27e231ac60b0c69 0x13e445c49f98406 0x36ae09b8daa9b5f) (w 0x108c6d8c5570c71 0x145c30a8a448847 0x2c5a6d9c5d50c66 0x36cc28986310aaa)) (q (w 0xcac1b78389035e 0x33ca58bc4230662 0x145431986150c92 0xcc458b859b035e) (w 0x13d26d9c4230656 0x15542e989730716 0x14542cd81af1b66 0x108c198832b162e))) (q (q (w 0x33e450182de8847 0x174e14984f90376 0x152c202847316f9 0x17942f083d303be) (w 0x8f429085250ae2 0x25d427c82030ba6 0x1d7436989f70e6e 0x6ec14982df0d9e)) (q (w 0x1b3e2d481da8ba7 0x1b4e426820310b9 0x1f3a501c1290fc5 0x24f258bc1bb01d2) (w 0x5a5bec23f126a 0x2437d4017801e 0x231c6d9c00f0026 0x32b60098cac9b6b)))))) (q (q (q (q (q (w 0xd226dbc1bb1379 0x257c2134a339466 0x19dc625495f847e 0x36e60408b7c8cef) (w 0x238a63bcc770ca1 0x23ea6ddc8630376 0xf6447d4dbd87b6 0x23ec2948d129b7f)) (q (w 0x27846de83bb0f22 0x370623184b314d2 0x10aa6e1c655150d 0x49c55f4dc5811e) (w 0x14842fb8a489b8f 0x19cc39a862b1286 0x96c1c24a498ee2 0x372e04782409b93))) (q (q (w 0x26f26e6c3030705 0x21c3364dcf811e 0x96404089129ba3 0x145c28986329ba7) (w 0x282447f888c9bab 0x21740dd88dc9413 0xe026ebc241127e 0x23c21c0c76d194a)) (q (w 0x33e26ecc65d0cb6 0xc145a24ddb8afe 0xe841d68b029bbb 0x195c3c14ddf8746) (w 0x16b410c4783898a 0x17c210cc57b14ba 0x3242464a5d8552 0x28760d48a1c9bc3)))) (q (q (q (w 0x378e32a84371649 0x5ba4b3c9670949 0x379e09b8de58102 0xaf43038b650ed5) (w 0x30662fb8c189bd3 0x15b26f5c1bb0a41 0x4dc5554ded93ee 0x37c609986609bdf)) (q (w 0x27122c6c6850b19 0x37b46e14df381c6 0x209c2904df58afe 0x13bc26f8ce89bef) (w 0x99c64a4df989e6 0x37f60d882e49bf7 0x37fe32285670949 0x1c6e22785f70e35))) (q (q (w 0x2d264c689a91691 0xd24700c96b02e5 0x38164e48dc29c07 0x381e307832b0c6d) (w 0x1982704cce909e5 0x196c6ee4e0b81da 0x383e5368a8a9c1b 0xe1437486931639)) (q (w 0x1a4c0b74e1184ce 0x1ba43498abe9c27 0x385e1818b309c2b 0x13d270cc4730c11) (w 0x17dc3b94e1b8896 0x49c3c68dc68ee7 0x387667484f48f1b 0x2d5270fc2931619))))) (q (q (q (q (w 0x19646b44e2187ce 0x38960938b869c47 0x5c2713c96913f9 0x96c5404e2981da) (w 0x19444c48dca9c57 0x27e61f689f89b97 0x148429283d30a95 0x38be1688d2c9c5b)) (q (w 0x382a6f8c12f1be1 0x6cc51e4e0b81d6 0x38c60fd82010372 0x2a8a502c2031409) (w 0x95c3ba4aa381c6 0x32060dd8c809c67 0x38662f08e190bc9 0x8f26e8c08b1ba1))) (q (q (w 0x16742f04e3583f6 0x38de2258b428b3b 0x13ba71cc93102e5 0xccc31b4e3b92e6) (w 0x16ac28285349c7b 0x390649a823e9c7f 0x2b62221c4430891 0x38c48844498542)) (q (w 0x37d627c8df49c87 0x2be631b82c715f1 0x24445bccb79068d 0xe1437486930db6) (w 0x185c31b46db826e 0x2b4e569892c9c8b 0x3722309c2a10c25 0x1642723c91b0dd2)))) (q (q (q (w 0x1d342c84ba99752 0x33e42b88671080a 0x2aa450085708e9b 0x392e3a08e2c9c93) (w 0xb241784e4d8ce2 0x4dc5484e4f8586 0x2d0e2698b429ca3 0x1a74729c08f1279)) (q (w 0xee01d80a29cab 0x30ca61cc2b91871 0x263c7294e579ba2 0x80c09b83490dc6) (w 0x27fe1f689fe9cb3 0xbd272dc1c51a2d 0x111c4b94e5d81c6 0x39860c184ee9cbf))) (q (q (w 0x1fea519c2031465 0x2422731c7f70bf2 0xc143f0490984b2 0xa76597829c9ccb) (w 0x27c2597c2670f01 0x9643c04e6784b2 0xd54115837a9cd3 0x39b603d89c49cd7)) (q (w 0x4e6333868b0271 0x1a52333c08f1225 0x207c5cd468b9692 0x39c604089bc9cdf) (w 0x217a5b0c2f916c1 0xa72739cc370aae 0x76a14ec18f0172 0x31443284e75992e)))))))) (q (q (q (q (q (q (q (w 0x39de17d867c98a3 0x18e233dc5f70cf5 0x39ee1dd8e798ab6 0x18da73ec08f03b5) (w 0x1ba44e74e7f990a 0x23c11f4e819236 0x279455887be9d07 0x279450787c29563)) (q (w 0x6bc0078da493cb 0x4c007814a941f 0x3a1612c8b1a9b4b 0x1ec2656c8d31959) (w 0x21435b4e87810a 0xc143ce4e8984b2 0xc145984e8b8f66 0x1a42b98bbe9d1b))) (q (q (w 0x15ce0c982f080d3 0x325a5dfc009001e 0x23c2144e8f81c6 0x30c24280e09d23) (w 0x121602f814a8187 0x3a4e3fa81291179 0xd524a6c94d047d 0x228274aca0f1b4a)) (q (w 0x3a5e1cc88951046 0x312a604cc0905e9 0x4847094e998d3a 0x4dc54e4e138dd2) (w 0x3a764858a7e9d37 0x271432880e31811 0x24de49b8a8e9813 0x302274fc2851619)))) (q (q (q (w 0x72468b4ea1811e 0x3a961018aaa9d47 0xe1c0d882f905e9 0xa144834ea78482) (w 0x3aae21684269d53 0x2b622a6c54d0c71 0x1c0a54ead9aa6 0x26474a4eaf800a)) (q (w 0x15442ab88de9d2b 0x3ac60d881bb03ee 0x5e0048013002d 0x2132163c2c70131) (w 0x185431b4eb3826e 0x2efe04c8bbe9d6b 0x23aa2b9c1970ae5 0xcd46d849e993d2))) (q (q (w 0x3be34380ee9b63 0x1a1e0c6818b0485 0x2caa06ec0dd0231 0x1da275bc395072e) (w 0x96c6ee476987aa 0x1a940e14ddd8cb6 0x2e142e64eb99856 0x391e32e8e46970b)) (q (w 0xdfe17c824b06fd 0x5ca21ec7110879 0x10408a47118242 0x4560f583388083) (w 0xce625284a90945 0x19b275dc483022d 0xb4431b4ebd80a2 0x399673287f89d7f))))) (q (q (q (q (w 0x3b0661b83051a85 0x3c00480130e29 0xdd41b98cb49d87 0x24009870486e7) (w 0x22944b84ec5801e 0x1e62763c821119a 0x31fc63c41e783ce 0x1c9c3f247998526)) (q (w 0x31fe31f8e7a8e4f 0x12da73dc36510cd 0x20d2764c3e70976 0x25d449f4ecb811e) (w 0x2bce1018af29d9b 0x2bfa767ce2f1531 0x2a123a2c2030e8a 0x8a45074ed18e8e))) (q (q (w 0x3b4e0dd8d368453 0x5ba76ac08f1935 0x3a643924ed7824e 0x3b660478c4a9d33) (w 0x1ff276dc1271c05 0x379c3d647fd87da 0x23c76b4de790ea 0x3b7e0478dac9dbb)) (q (w 0x3b861b7836b1aa1 0x3b8e1b7836b1a85 0x2732537c12714dd 0x21ec3fc8ee5824e) (w 0x21dc10188e69dcf 0x3bae49e887c9dd3 0x3bb647588231181 0x29ba777c1271555)))) (q (q (q (w 0x4c5df4ef1811e 0xb144834bbf835e 0x38c6e742c581ee 0x80c4f14ef38362) (w 0x31ce639887693c7 0x1a52498c9311b59 0xd5c74a4e279c4e 0x90449a81729deb)) (q (w 0x3bde0478127126b 0x3be63cf81270f29 0xbc277dcca304ba 0x22ea779c2f31de6) (w 0x38c5474de79bce 0x3bfe18d8d429dfb 0x4c00780091025 0x3b164678ec49e03))) (q (q (w 0x3a82780c8b71e01 0x1a045fa4f038496 0x1ea400b4bf58d3a 0x3c160408170802f) (w 0x3c1e13a82811d89 0x3402081c10302ad 0x3b643fd4f0983de 0x256e18f895a9e17)) (q (w 0x902786c0850f49 0x22f43d28f0d04ba 0x3c3e7278d169e1b 0x5bc788ca6d15e9) (w 0x3c5663a80989e27 0x3c5e1b683691959 0x3c661b683691e01 0x292a78dc0991349)))))) (q (q (q (q (q (w 0x15d42574f1d805a 0x32ec29888fa9e3f 0xed42408d289e43 0x3bac4614945928a) (w 0xc6c04c8da89dd7 0x21f409b88c29e47 0x6946a58ae69e4b 0x36a618d8da89a97)) (q (w 0x3c9e69683591aa1 0x3ca607c80fb0331 0x23aa5e1c36d1785 0x24744774ee79dce) (w 0x80c4764f2b91e6 0x1540b74f2d90fa 0x19444c789890486 0x31ba043c087125e))) (q (q (w 0x124451f8b81006e 0x6947514c6f891a 0x271c1ac8eac9d47 0x3cac4784ead8646) (w 0x2640048a349e57 0x6bc0048d549e5f 0x14e44904d55801e 0x1ebc0408a329e63)) (q (w 0x3cce43b88e71946 0x33fa79ac36d1d89 0x21b279bc0130326 0x1a6a79cc7e30252) (w 0x2e142e5469b8102 0x1b7636e8ee6970b 0x3b9e34a89691399 0x325279dc57d17fd)))) (q (q (q (w 0x2b623abc25d0eae 0x11241bc4f3d8586 0x11261c88a5304f6 0x34e656c8d391a2d) (w 0x1eb43d7857f19d9 0x35746464f3f8f6a 0x2e8a7a0c8ef11ce 0x239447088dd0bf2)) (q (w 0x49c5484f4391be 0x2a3c48887ea9e8b 0x3d262bf8ab49e8f 0x2a9a7a5c0811811) (w 0x1fbc7614f4d8302 0x323664688c69d87 0x59a7a7c25d1299 0x282c45e4167810a))) (q (q (w 0x1fac4ff87f29ea3 0x118c4a28ca093ff 0x2ac1f0804a9ea7 0x7d41f140a7814e) (w 0x30e16980c287c7 0x3702169c2331411 0x9ec7834a098a26 0xdce1b383729b83)) (q (w 0x37ea6a0c8c71a81 0xcbc6c64dfb8cba 0x24b632e892c9b1b 0x3002676c65919d9) (w 0x142c2a44c018766 0x2ace0c68ab28a93 0x16326d3c22b1b4d 0x63c718458d8a1a))))) (q (q (q (q (w 0x3c1e0ba8df89c63 0x28f25d4c50d1751 0x271c57c4a3d831e 0x2e163298b8495f3) (w 0x2ada59bc65d166d 0x196c73346118c22 0x2c9632a8b24956f 0x323210cc5950431)) (q (w 0x2646cf8cad12da 0x3d0446f4c8d850a 0xc42484e6791e2 0x3d5611985b09e83) (w 0x1232681c27b1a05 0xe2c683c2f31a0e 0x3d661c582f29eaf 0x33ba7adc4d109d5))) (q (q (w 0x17d425984af0556 0x342e12e8d0a9ebb 0x34627afca6d1071 0xe842f64f618976) (w 0x3d9612e87ac9ec7 0xd247b3c2031dd2 0x370a7b4c69512d2 0x23dc47788e91d9a)) (q (w 0xff45ff4ecd90f2 0x3dae09687fa87fb 0x3db643684c50fc5 0x3dbe490891d0db1) (w 0x1fec7b8c0811895 0x350a7b9c7b51186 0x3dde1b48f7586da 0x350a7bcc1371465)))) (q (q (q (w 0x32b27bdc35906ae 0x1fea7bec35906ae 0xda46a14f7f951e 0x3e0e7bb87f89f03) (w 0x3c54004800f1e6d 0x18841ab8f09035e 0x3c261168323138e 0x33b278ac4d109dd)) (q (w 0x10dc4954f378afe 0xb443568e4e9257 0x142414d46ad8542 0xd246ed89470172) (w 0x251e2bf8a050406 0x19140cd84c90df1 0x1fc409688b89bb7 0x3e1e13781da9f0b))) (q (q (w 0x65a7c4c5af03b5 0xc60b4f8b854e 0x24847b78d3c982f 0x270c5c387aa9edf) (w 0x1f545da87d89f1b 0x3e462d681da9f1f 0x3e4e3c98e250f6d 0x34b2795cf6f1e55)) (q (w 0x3d845054f6f86ae 0x10ec37c4f619512 0x9bc1358f808877 0x352c56c4f818722) (w 0x1cf41548d470b52 0x2043d64f958b4a 0x1d442e3857f1812 0x3d2c3d94f979236))))))) (q (q (q (q (q (q (w 0x3e6e7a587ae9f33 0x3cfa7cecf4b0f55 0x1d447cc8f9d1e96 0xbc279fc1871236) (w 0x37047cd47858f0a 0x3d244654f9b8496 0xeec6a788db119e 0x134c5f48bb3073a)) (q (w 0x13cc27784bb09be 0x2e8c3d64d4f949a 0x9743da8f9d99ae 0x2046f982f29f3f) (w 0x3e7c73387af050a 0x246c3bc8f3f030e 0x1eca7cfcaa90eba 0x3e7c478818704ba))) (q (q (w 0x25b45c44f3f9e7e 0x4143174b899b3e 0x2fd43b881710146 0x1d6c3aa869d0d02) (w 0x34f4082c437192a 0x19b2317c7d50f62 0x15cc00c8d771132 0x88c10685a30d6a)) (q (w 0x90c043846b031a 0x6c41a682a716de 0x267c24681210166 0x38c0b782f505e6) (w 0x24bc4e28975131e 0x158c281833f150e 0xe447508187011e 0x21e2d88f0306b2)))) (q (q (q (w 0x3cbc3158539118d 0xd647628d4312da 0x1dbc4c7817101c6 0x168e047891b125e) (w 0x168a3aacd3316d9 0x21c17c831b063e 0x1cf47b7408783b6 0x23c71c45a38552)) (q (w 0x14e45a48d1497eb 0x21244258841098a 0x2fd43ef883b108a 0x4fc27b8121028e) (w 0x6c40718d2d154a 0x360c17981a10326 0xd646d48d7511fa 0x21c1548ddf0b46))) (q (q (w 0x5ae094816a810f 0x35046cf8f371d89 0xd5c0d0c26f0496 0x168e1ac891b0ea2) (w 0x9223efc0910491 0xd3407188419cda 0x2e8a425c2f105ea 0x7146cf8ec512da)) (q (w 0x1de42d183571096 0x21022d1c3591236 0x38c07d81970426 0xbd4153829f1962) (w 0x13e429081b105e2 0x23cc47688e50db2 0x1cd447b88db1166 0xd3c25a48418f0e))))) (q (q (q (q (w 0x71425d8d5f05e2 0xf9c1ad8f7b1416 0x238c47584f9150a 0x21042d188f511e2) (w 0x280448d8779010e 0x9ac0d045a39552 0x18ac29c8db48343 0x2dda420cec512da)) (q (w 0xd64420484b877a 0xc6c17c891b0ede 0xc7c7bd85a3063e 0xaa47b745a38b46) (w 0x21c2d6873d0b46 0xe4479f81da810f 0x345c0f18d388b47 0x2e8c0d28f3c9747))) (q (q (w 0x38140d045a38b46 0x9bc11989931d8a 0x2a843d741a184d6 0x345627c88ec9327) (w 0xbb40688ba10a45 0xb0c68b82b50362 0x2a3c1b687f2856b 0x2a225d0c8751b3e)) (q (w 0xda43f94da98842 0x36a443a8ba1151e 0x6c40e28523138a 0xad417982f101c6) (w 0x1cd4328869d0a72 0x6c46fb4ba18f0e 0xa3458f82f108e2 0x16142c384f9050a)))) (q (q (q (w 0x399c43b8b6d0c82 0x20844528d5d11ce 0x1cd47a18ba111de 0x2aa43c387790eba) (w 0xad43c24ba19236 0x1b6427c87870e6a 0x23dc47988ed11ca 0x14f429d89708f0b)) (q (w 0x7fc78781b10a42 0x15b430085ff1792 0x1cdc4fb86410c8a 0x370c2bf84f90ef2) (w 0x238c43d88eb1236 0x20a445688d511e2 0x168c3c28ba111ea 0x5fc6a745a3810e))) (q (q (w 0x17e47b088e88f0b 0x246c3b7862b0ef2 0x398c77e84909743 0x13e45718785077a) (w 0x2e8447b88ed10fa 0x194434e85390c56 0x1e1c39a891b0ede 0x2e862d182f9010e)) (q (w 0x36a648d87791e85 0x1fd42c284c91569 0x12541468785104e 0x1f4c73388770c56) (w 0x22944798d5d11ce 0x36a45d088ef1042 0x1dbc3ae88410442 0x21c48d8aa91e56)))))) (q (q (q (q (q (w 0xc7c190831b05f2 0x18044b845858b46 0x19143208bc908ee 0x22b4414853d0a76) (w 0x88427c857f11aa 0x370c4fb891b0ef2 0x1e145db8a888f0b 0x13e439b89f70ad6)) (q (w 0x23ac6a18dc30afe 0x23d447c88f111c6 0x168c18d831f0b0a 0x17dc6508f6c8b0b) (w 0x31ca2d1c6410c8a 0xe444a385a302f6 0x33b44a4824b04a2 0x1ed22d1c5d70afe))) (q (q (w 0x92c12e8391030e 0x1e1643e8f2d183e 0x13cc4a3c1871f2d 0x252612585cd085a) (w 0x251e0c38f65128d 0x168c4a389490721 0x14e439e82d50f0a 0x1de43a886510cf2)) (q (w 0x168e5548a011236 0x230a3c2c5391ec1 0xa8463082f31c86 0x251e43e873d0342) (w 0x1a74547812716f1 0x1fea4a4c6510cf2 0x251c1c8894902fe 0x251e328869d10fa)))) (q (q (q (w 0x31841798e431175 0x21d439e81a10542 0x25240bf87f292e3 0x1e1443a89710722) (w 0x1de42d181db128e 0x21c328891b0d3a 0x80c60f45a38b0a 0xbcc72188b88f0b)) (q (w 0x76c6a082a118c2 0x251e34e824b0f0a 0x22e4262817f0fe1 0x282c32085f71942) (w 0x246c3bc89470722 0x21cc46e857f0ca2 0x21c39e85a311ca 0x17dc65045a38b0a))) (q (q (w 0x131432088b9128f 0x1e140ed49718c8a 0x2de65bc8a8e9743 0x2ede3f888731386) (w 0x31841798e431179 0x21dc39e81a10542 0x1a74473824b1742 0x2de20d0c8770ca2)) (q (w 0x19e434e87f51946 0xe440bf88770ca2 0x161404385a30342 0xa86606848c8343) (w 0x3d8221cc4390875 0x10ee29c891b0ef2 0x4dc7a384c50205 0x40e45d817f0fe6))))) (q (q (q (q (w 0x11743c782850be5 0x13bc1b684e70fe6 0x328445d8103149a 0x19e43b7862b0bee) (w 0x246c798869d0d22 0x21d43e88d9f0ca2 0x1614043873d0876 0xc7c190831b05f2)) (q (w 0x1ed2081c5390342 0x61c775843b8106 0x139c22e82a08b47 0x168c52684ef06da) (w 0x1dbc31585f71942 0x20bc328891b0d3a 0x21c39e85390206 0xc7c18d82f90b0a))) (q (q (w 0xdb46d941038342 0x246c3bc89710fe2 0x239446388dd0afe 0xc6c2c2873d0206) (w 0x2aaa081c1a1063e 0x22f4262812d1bfe 0x1de447388f31ea6 0xa8655489a91236)) (q (w 0x3b14150836d0fe9 0xc6c18f810310ee 0x1614043873d0342 0x19044a38d5e8207) (w 0x92c5d041a18c8a 0x19440bf83911f02 0xc7c7ba42a190f6 0x68415085a38636)))) (q (q (q (w 0x23ac2bf891b0ef2 0x2bd20d0c8f911e2 0x40c0d042a1825a 0x40e043873d0b0a) (w 0x1e7c0ed8c731e95 0xb0c2d68ad88343 0x3c3c11681e306f2 0x279c56c45858722)) (q (w 0x1cdc29c85ad056a 0x1a7433c8bb71b86 0x17ce04381030ca2 0x40a4a3c44d09e5) (w 0x1eba2c2c0870b0a 0x25c60c38ca3163a 0x17cc4f3c6510d3a 0xde22c2c0870b0a))) (q (q (w 0x16b42248a531476 0x302477d816e8893 0x61c328869d011e 0x16b40ed84490be7) (w 0x161608180870b0a 0x1a7439a82b5126d 0x23943fd86510f0e 0x342c34c42b590fa)) (q (w 0x49c0c3816f0f6a 0x11240ed8937811e 0x21f43fd82b50b5a 0x21c2c288f30db2) (w 0x20431742b58206 0x11262fc8cd704ba 0x14e44e18de50f55 0x1a740c384490c56)))))))))) (q (q (q (q (q (q (w 0x3e4448d876f0ca2 0x21c19082f90206 0x112604389e7056a 0x18ac2e68e330b89) (w 0x161629c89011206 0x125c2c28b6d11c1 0x13bc21684bb1f1e 0xbe4795832109e6)) (q (w 0x272448d87790ede 0xad42248dc30e6e 0x23ba317c1031f22 0x1126224862f0eaa) (w 0x18be0c38b8b0f69 0x2a3c0b780e51ba1 0x76c12b819b024e 0x1fec46c88b1105a))) (q (q (w 0x10b42e685ad10fa 0x18ac2fe862f09e6 0x19443a8876f0d3a 0x1f6447b82211236) (w 0x1b6443e87fb105e 0x40c043844911e6 0xc7c190831b05f2 0x1d5c3cf4449856a)) (q (w 0x18be4398539030e 0x36b43abc0e314b5 0x194434e808f138a 0x10b42c2462f8c5e) (w 0x1d443b7873509e6 0x3cc448d8787092e 0xf3456e8abc9207 0x13cc526842d0b0a)))) (q (q (q (w 0x246c3b789030f9a 0x18143ba8dda8b0b 0x18b42a285430c06 0x150e48d87791242) (w 0x18143ba82571709 0x10b425d86430c8a 0x125c24a84f309de 0x36d43e782210a86)) (q (w 0x206444e88c50fe2 0x272439b87790b0a 0x2af22a1cdc31236 0x36fc279460388ba) (w 0x118c55e462d99c2 0xbe431785429207 0xad418f83210636 0x11242d681db1bbe))) (q (q (w 0x1e3a15ac0870206 0x13140968d87050a 0x25c43168903117a 0x1fd4328869d0cf2) (w 0x11246ef82b510ee 0x180c66d42b5810e 0x1fec49b862d1206 0xad447986d910fa)) (q (w 0x11242d681db1bbe 0x396a15ac103010e 0x16b45d14449834a 0xad40bf839106d2) (w 0xeea2a1c0870206 0x6ac5f48bb3073a 0x13bc42084d309be 0x246c3b78a4d09e6))))) (q (q (q (q (w 0xc6c17c82b502fe 0x2e8a2a1c543063e 0x2d2c3ad462f86d2 0x1e7c420c0e3192a) (w 0x14e40f1827b05ea 0x92c4398cb5011e 0x24de21684f29243 0x14e46e189c90b9a)) (q (w 0x1aa4f3c3910496 0x7e4090806d07ce 0xd141a380a1084e 0x1a644b4867f12b2) (w 0x316c21b81710d2a 0x25c14280e301f6 0x9ec17882f50f56 0x279c6da808f03c6))) (q (q (w 0x92c1b481db1242 0x294c1b48f9b0722 0x1b60ed817f0722 0x370c4e487370b09) (w 0x16141b68db48b0b 0xc6c17c81db1bbe 0x5fc2d6831f0642 0x1b418d831f1e6a)) (q (w 0x150c2d68ddf056a 0x1ed2036c0870206 0x78c13d82f51082 0xda4125808f105e) (w 0x16160bf839114a6 0x210618f836d1e45 0x236c47986d90b0a 0x150c2d681db00da)))) (q (q (q (w 0x76a036c103056a 0x3b740ed42b58be6 0x1a7408187f90b5a 0x1b4043887b0ca2) (w 0x3e0431783908a87 0x150c0bf85a30b0b 0x3e62043c06d010e 0xda41258d4304f6)) (q (w 0x21040bf839114a6 0x21c2d681db0a86 0x1b6081806d11ae 0x36143d4825d1811) (w 0x23c64b80e306b2 0xe2c0ed806d030e 0x178c1428f58810f 0x1d74071848d089e))) (q (q (w 0x35744228aa9192e 0x1b42d7808711de 0x1f42081c2b5010f 0x378c48e80a3020e) (w 0x3bec7ce8ecd086e 0x1a74340877902de 0x28e04786511236 0x325a083c25d1255)) (q (w 0x38943da40a38146 0x16ac051887d0ff6 0x40c17c8321030e 0x28e043806d03b6) (w 0x28a081c31f1d45 0x1eba051c06d0b5e 0x76c0c38ca30d36 0x1b404380a30b5e)))))) (q (q (w 0x352c1ab8f26810f 0x2d22051c5ab0552 0x273414288bb098a 0x1a544b48127168e) (w 0x15fc4ff45439b5a 0x1a5450085430fe6 0x49c1a345439b5a 0x21c05182b48b47)) (w 0x263c6f242b580da 0x27340c386e30f5e 0x17ce43b88e71946 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,810742502202146832),(18,127242025229758921382625287),(26,1720455),(29,82209907541635740163252238),(32,55616823422429918951276689),(46,6494024117452704669832),(48,563013731270271032),(52,15906463915),(54,76171477301772565303713920),(58,544755278406032920444406988938),(63,1504258905759424519),(67,41875712504042077295303451823660073081),(75,11678122127),(76,1026919683100868776),(81,76171477315283913941672119),(83,435805674616520401644369838214),(95,127242468005662085500534803),(96,64079857652130375701569672),(97,134700644655253),(110,6789217058629136621718),(119,14462490561363849658374),(129,8929264569304701395113),(130,316949224232533254316272787470),(131,37783101309035418944151566),(134,3122240455364105195389349438561857214248787978),(135,102266796662930),(138,9150449853405433594033),(149,10478165015062468829203),(156,1825580289944514897476308764278790),(166,119859250954395),(167,107214867234971),(179,1360149213027319825),(181,3948013103322346209294),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(208,594267440696820685732303601722),(215,107214464712872),(224,14462490573459618586630),(225,10847144912192706764806),(231,819750800968704134),(232,16107872413),(233,55012618834602977764950150),(237,1425454),(243,126455515504777),(260,163425616307353245215308726278),(261,10994736874783114616842),(262,10994736881380184383498),(268,626468692609219500911581560987),(269,1053944579064430763),(270,1053937981860438154),(271,1053944578930204810),(276,1026919682966642856),(321,72542670448848202592682128),(332,11289668611578937106450),(333,282280554095039643588122443794),(334,282270278373146871828672757766),(336,12765628834750780629021),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,343045836792431508912046675162318469333113),(351,130870684607796143062229017),(352,1139547611231699126),(354,7822248250200070234248),(355,1103507265045233832),(358,623997044361407791260415721672),(359,14832279698),(361,1080969473349263407),(375,828762947891413043),(395,164713282643592123120496281013406914592793),(396,2028399433919380983149711151349784),(412,7017998479299053705291418459914246),(416,7505387856700126030729720984199195),(441,139099496489018),(447,175934277034049),(448,11807051246225968267312),(455,1135044011537178808),(468,14794739153262386675778),(481,12323893270796965593160),(485,126457260597382),(497,128103306305670),(505,12175328519691929477130),(509,128657491853515),(510,73148720008353628869181578),(511,128656552321162),(522,133604085973038),(523,435806883542358030672054009992),(525,8154384215269987958920),(529,139104932995265),(540,122407908650548009959440401),(541,138548129792015),(542,14610325754071552163856),(543,626472924403031014418945810626),(545,8892357580805304238225),(548,8929061902373466005673),(555,1522266157712302098),(556,1522279351851835410),(565,1089990970819895442),(578,981870491076804751),(583,1035943376439132294),(596,284756435538809090376894529542),(613,247616118703174372530829410332),(630,13208386729564038815814),(637,194621209362531),(638,194621209395299),(640,2434178864865468816020628893401122),(641,16242229475),(642,16242262243),(673,40380046995603084088652608456081399822),(675,13282160193960348811304),(676,297137347494716228791800496162),(677,13282196226605859799080),(678,136905372786872),(686,1080992019110232232),(687,74962293209714411527602344),(688,1117024664621293736),(697,7158165463545855164550),(706,41210976781967231369349504782220632184),(710,277331515939561726010775109666),(711,13429788191944845393964),(712,13429788193594314162220),(718,576524531696156722),(719,9335151511563212128460),(720,1135037413930541228),(721,172627285393437),(743,120960977551387),(745,163354646046384696539016463816118745096239),(748,136904768422069),(761,594281948138710958262033711151),(769,1094501167584051394),(771,13724918087124272185396),(772,13724936103172250435636),(776,9335147007963584700620),(777,1139544311555612853),(780,136903493353653),(781,1117027414004367540),(782,1135041812513587335),(783,1135043461982617780),(790,1135040710250332316),(794,1139547611231748280),(797,136904768422005),(799,1139547611030405333),(808,3539072),(815,14905550244087023403072),(816,14351864145614343323654),(817,4612194984015327526960),(818,14499438098204019736582),(819,4722659247634971484182),(820,126033542186047456325828627),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,38689795660247138023440432),(827,3357523620038325805070),(828,3547451),(829,1878135743378858076),(830,14315123789751604543522),(831,3481873),(832,3547409),(833,14499591230488700059682),(834,14647165183078376472610),(835,166029410197518),(836,3449113),(837,710651031360967286233016000538),(839,3416349),(840,3547421),(841,3383583),(846,3547423),(847,14794739135668052885538),(848,14757976291497346990144),(849,3187043),(850,3186983),(851,3186987),(852,990912324880752787),(853,136905506611381),(854,133606166421685),(856,14647165200672710262850),(859,4722659243236857823246),(862,211692274780913678),(864,316946806048744545341571121166),(867,3186995),(870,3318091),(871,1974318),(872,15532703475857474396182),(873,8633913996085943459883),(874,1292563883072208918),(875,3547447),(877,55617339787114704177422384),(878,74962034730088806090735663),(882,13208332681418425950255),(883,80273610948675),(889,3547457),(890,3318099),(891,2028448957264014187361744988487686),(892,14942313105852063088706),(893,1035908187906162790),(894,1089951383434608754),(895,15052993570294320398402),(898,1080944184179867760),(899,202865264640014),(900,1950121864529895450),(901,8590589969),(902,3514703),(904,157240564826126),(905,3187027),(906,702641815480746012),(909,74054491553924620336455706),(910,1094498968963268755),(913,3514715),(915,864759302471499804),(916,1116972981198831736),(917,1058466323049701515),(918,1053922586415644778),(922,3449191),(923,3481959),(926,15705358563),(929,32644945066125572801159182),(930,32342381650910975959195695),(931,2974031),(934,33067857343278268256500813882572209388418291269666),(935,1859759),(937,13651153631026661179442),(938,87969319821427),(939,16309248023),(940,16645005533),(942,3416435),(943,3449203),(944,70374851321870),(948,2434178864865653283477311055216692),(950,1441220604597829680),(952,3449209),(953,1666466566462398514),(954,2535600817311215543840439949131810),(955,19193315345),(957,70377133670492),(958,190770636734478),(960,8590467120),(961,4612208486017445404701),(962,130873009199320292917641263),(963,3440768),(964,11806425149669825175577),(965,28723617905),(966,265742617940303897),(967,1414180314733232157),(968,133605831188693),(972,777520040665255826518918438959),(989,810742502202212376),(1006,114852565094406983399596124),(1007,6494042137350181625995),(1022,508965587872096273),(1023,5132066196407620016681475903127746),(1025,819735405792378934),(1027,837749804301860922),(1029,864771402066083904),(1030,13959954525),(1031,1558304301049856026),(1033,981864992377716826),(1035,64080595611984007657504902),(1037,1558304301049856059),(1039,2842752),(1041,576519582350270546),(1043,2454431560583041301546289728946210),(1045,70377133736028),(1047,1135006073687965820),(1049,136905573933257),(1052,12765561280206010277917),(1054,9335174022963406708930),(1057,136904768495785),(1061,581655),(1149,16309248198),(1150,1094477526137757862),(1151,864786795631353905),(1152,196819561537603),(1153,1094501167986704578),(1154,9150233644884560453681),(1155,101167352135833),(1156,1360122824748253201),(1157,2629919),(1158,2941231),(1159,13208413754460270542886),(1160,157236270161942),(1161,4722659247634971279374),(1162,3383599),(1163,13872496542763753201752),(1164,1035947773545725979),(1165,3383424),(1166,563016481593032760),(1167,4722884455657577693222),(1169,100617260548153),(1170,126039851733699377004109922),(1171,576522881690370096),(1172,11142297321521979711530),(1174,1441214007528063023),(1175,3506304),(1176,981870489264152590),(1177,576491542320398358),(1178,1771099121151069306894),(1179,1310801),(1180,100617260548135),(1181,13288808583),(1182,157236270161934),(1183,11142315338119512449038),(1184,8965991420966902775942),(1185,11437526296992653131814),(1186,76171477324292764208873657),(1187,1080976074178035856),(1188,828762945340530717),(1189,14027399318),(1190,216198623455821838),(1191,70376864882713),(1192,157233853964302),(1193,837771247731761298),(1194,4611978784841981575194),(1195,995401079087382592),(1196,3481935),(1197,1085473625350676640),(1198,16174882976),(1199,2951812344557387202574),(1200,3121473),(1201,707150362641645626),(1202,3383643),(1203,3394610777814538207258),(1204,3416379),(1205,2580767),(1206,76171477310752275358351477),(1207,76169447916704787734986908),(1208,86447051408898360045961328),(1209,1139536064882999490),(1210,3481903),(1211,1445681871819423758),(1212,125906967806108),(1213,14765744323),(1214,172635338530842),(1215,16980418780),(1216,1292563883072307222),(1217,69519986937908557633470598),(1218,576486593645559822),(1219,576487143736918030),(1220,3547439),(1221,9335079443522806939842),(1222,3416445),(1223,3514655),(1224,1121529910227468455),(1225,1080943083996971030),(1226,14315123807345938333762),(1227,139104933011640),(1228,133606032556210),(1229,14698070163),(1230,824241204979908742),(1231,1597590),(1232,2176968032516785356826),(1233,2176963526167573512214),(1234,1139547611231699122),(1235,3383631),(1236,3416411),(1237,136352327803005),(1238,1139547611097219256),(1239,139104933011688),(1240,136352327802993),(1241,2744607),(1242,157785287868430),(1243,1135039057694302232),(1244,995396683457306760),(1245,16309330130),(1246,216198623187353614),(1247,14295416979),(1248,1035923583082487942),(1249,1035930179346415643),(1250,8590114830),(1251,16711983288),(1252,3481969),(1253,138554573168849),(1254,1414189110826229786),(1255,11806492703664302841873),(1256,8486484158686758821927),(1257,1445725857519665244),(1258,1135009373095297180),(1259,1711489363026616436),(1260,2028404384168011861222355525255174),(1261,2170465435547780508135207559380998),(1262,11142315338119445266446),(1263,9150639008432972570679),(1264,14698438810),(1265,3947868971642804027406),(1266,1116998270905163831),(1268,9150639005139001606187),(1269,9335169527061703000269),(1270,3121467),(1271,1661854653933207566),(1272,11806492734451232464944),(1273,1139544862318485724),(1274,120410080764051),(1275,3481963),(1276,3984978655113130663962),(1277,139104060407989),(1278,1414193508872806426),(1280,3416427),(1281,837755298705260571),(1282,576519580135342127),(1283,1080959577744744497),(1284,133606300934298),(1285,1711436585461702748),(1286,102816282927131),(1287,1026919682631098536),(1288,133605361270938),(1289,13577366650333239574576),(1290,1026942225773822146),(1291,990897481608003728),(1292,1026941675548270742),(1293,100615380688935),(1294,1116998273120706712),(1295,7084387452663326171179),(1296,8412710709141372993730),(1297,8634112159971199967296),(1298,16711614569),(1299,16710967353),(1300,7084382990303103352984),(1301,9187577558973267345608),(1302,136901547139241),(1303,1914089222441615402),(1304,1914056233065988110),(1305,3947868970543292301326),(1306,8486326530506415587462),(1307,106115221422129),(1308,106115020226720),(1309,8855306449626147848336),(1310,2028404386284037923462673126735878),(1311,1035943925054292115),(1312,2150183021712667094620374800023562),(1313,14295498902),(1314,1085492868750647490),(1315,1135044011537268948),(1316,69955552220664109067963232467118645286),(1317,1094477526070509718),(1318,1679520),(1319,136905573728361),(1320,1094477526070542490),(1321,106115221528736),(1322,15638012064),(1323,108864671637642),(1324,7822338328240803946633),(1325,16309248150),(1326,1099011913835569335),(1327,133605831123122),(1328,1094498968963555482),(1329,136905573867689),(1330,16712106153),(1331,819750799357165583),(1332,120410617782426),(1333,98416760938634),(1334,2842911),(1335,32438411829262),(1336,120960037953681),(1337,576511335945879578),(1338,1053958323832209555),(1339,247615514018863101733507317766),(1340,157783878352922),(1341,8634067138824709439682),(1342,252231819058135054),(1343,175930249584696),(1344,8389140528),(1345,38690238422652148918214738),(1346,13356005721448725102666),(1347,3473536),(1348,563012083009781840),(1349,1558304301117038621),(1350,3948044635120968810538),(1351,157234122432534),(1352,8590319642),(1353,35063091961364546388115530),(1354,900821639964467334),(1355,626472924218563573681246240962),(1356,1099011914909311159),(1357,2744448),(1358,8590147606),(1359,43985431347217),(1360,8590114833),(1361,1396217599444312114),(1362,8966176068551893532811),(1363,869295894494970001),(1364,3408000),(1365,70372703944730),(1366,3121280),(1367,70377133736044),(1368,1116992773347090489),(1369,247605539200129040543652315146),(1370,576529479565672540),(1371,11806461178466844139537),(1372,1058448728716075162),(1373,13959897233),(1374,126457931694274),(1375,157233853972505),(1376,183633206394950),(1377,576493191252230170),(1378,238052656554040),(1379,106113609965617),(1380,1049444827861950624),(1381,130306826453197),(1382,136904768413865),(1383,13490110599),(1384,1941709),(1385,576522879072927791),(1386,544999334170386520),(1387,623996742240588306150480822446),(1388,8486331036855090659496),(1389,626472622208501129054197973186),(1391,136905573802167),(1392,1666447872617250931),(1393,13208413754460270772294),(1394,824256049930616982),(1395,869295345343209638),(1396,950360688727310483),(1397,481935743770664974),(1398,136904768659667),(1399,1121502422369616022),(1400,1139547611231781084),(1401,11585037213481465954351),(1402,1558304301117038618),(1403,1080992019110232231),(1404,623997044361407791257462661287),(1405,576529478961553437),(1406,70374851321873),(1407,1558296054712582203),(1408,896342341883292443312474710090),(1409,9298276039463033012434),(1410,1441222257623441433),(1411,43985431379982),(1412,43985162944529),(1413,85217520435217),(1414,70372704010266),(1415,120960977158219),(1416,139104530301141),(1417,828762948696940713),(1418,4722780864068645773341),(1419,8486186851289478258711),(1420,1679563),(1421,238052857880624),(1422,19193348113),(1423,576524531696156754),(1424,1135044011537105001),(1425,101167352135815),(1426,563012083009585200),(1427,4612194984014522097681),(1428,481935743770664977),(1429,40686628061198),(1430,576519582350270493),(1431,70376328011793),(1432,8590467128),(1433,1292583126337929242),(1434,14094483479),(1435,517282369375258677201055587897399556186146),(1436,1121529914053157077),(1437,1558314197728321565),(1438,172629432950834),(1439,282281160218219458583758716934),(1440,576519582283071502),(1441,120410483171473),(1442,70373106712624),(1443,70730203930465924903460878),(1446,138555110105300),(1447,13577380161132188532753),(1448,43985431379985),(1449,145657470096019569166547312004427082432546),(1450,62127373238289),(1451,576529479364337756),(1452,100615380738099),(1453,133605428519114),(1454,16309248205),(1455,127007687368839),(1456,101713416527937),(1457,1035949424625909954),(1458,123616834470152191827386402),(1459,7342218522535402225678),(1460,7708172398800220013494626989596701),(1461,157788509052984),(1462,68727597850716),(1463,131955691249808),(1464,136904768495769),(1465,134698765361244),(1466,1292601818639646749),(1467,1622039),(1469,1666466560019808338),(1470,3357573160184586780686),(1471,1878064824006230098),(1472,8929061901822569136274),(1473,132505245647042),(1475,8590147601),(1476,41875712504040263426909148213960220785),(1477,157234122432529),(1478,15089733922307694616582),(1479,1139547610761887957),(1480,1121528812662317265),(1481,1441220608355999797),(1482,175934276608065),(1483,1441288778345783361),(1484,1228883),(1485,1558314196654506013),(1486,1878059874660343837),(1487,9335169527061367455956),(1489,599232499111769452597506089134),(1490,1121523859155034204),(1491,950329897300754523),(1492,307042983687456028022492430370),(1493,4722929499351238410332),(1494,113652604392412726822567977),(1495,8929066404873044705419),(1496,680007),(1497,133055538430150),(1498,1711436585998639196),(1500,15503401095),(1501,139104530219221),(1502,13289054361),(1503,8412544060560386654376),(1504,1378133375638200343),(1505,1026926829188128907),(1506,100957481266341228285886534),(1507,1228871),(1508,1630361895557636173),(1509,864770300876300352),(1510,15503868105),(1511,102266259726474),(1512,1094495119531548811),(1513,1058466873409495179),(1514,76473192009122789901680778),(1515,15503646855),(1516,133053122240658),(1517,8929066404872709161106),(1518,1396214294534086678),(1519,828762947153215635),(1520,94909679945352030904270907),(1521,11806479223655571660841),(1522,13208413748962376736809),(1523,15503794326),(1524,133055538405577),(1525,133056410894537),(1526,1121502421899804825),(1527,9298280542513307353309),(1528,1135044011537342665),(1529,819750800968704143),(1530,70371898507286),(1531,8560329705973257543854),(1532,1139547610493149365),(1533,9187523510829667917998),(1534,138554908754132),(1535,1090000867967975594),(1536,1135044011537080521),(1537,136904701305001),(1538,29058351121),(1539,16308953235),(1540,6789226048228889583630),(1541,136905506963669),(1543,1094477525197996179),(1544,190767012429838),(1545,3394610777814538043406),(1546,1026942225236975816),(1547,1338782651207984607975840436797446),(1548,133605830336563),(1549,136904701190297),(1550,109420847483397314911485994),(1552,252231819058159630),(1553,1139547610829095133),(1554,14020966716625669070901),(1555,4612167953617241980942),(1556,563008783400542222),(1557,117269494144196338226946082),(1558,14942272563556993163270),(1559,1026942224498704541),(1560,1441222253865246745),(1561,122105197422654854925770786),(1562,102816485294234),(1563,819754099772031030),(1564,282280555164973319511150526504),(1565,120960977551507),(1566,66196437098682903925309578),(1567,1630361895557619754),(1568,106114214731921),(1569,869294794916208694),(1570,601707171482019217629267410998),(1571,1121529913046163637),(1572,869297544634892342),(1573,157236269916174),(1574,37783101309053561691562010),(1575,76472970792326687394119834),(1576,576487143736950798),(1577,15200693639618360901680),(1578,1135012671227527324),(1579,1135012671227568284),(1580,6899906535768877908119),(1581,873796744135131270),(1582,8966135548799832473746),(1583,133605831172274),(1584,133605831172277),(1585,8966135553747634798738),(1586,562985691509047338),(1587,70730278001252019729547402),(1588,73147133372170714242826386),(1589,1135039063399309484),(1590,8523422699330777702594),(1591,8929260061856581927062),(1592,2089335797133173826439968242941962),(1593,8855274904080005603375),(1594,15369437304),(1595,576487143736950822),(1596,11437499272096421175334),(1597,29922832695026112912244742),(1598,15638012054),(1599,5132066196407472442720089462472873),(1600,11142297321521979711505),(1601,1121530459848974488),(1602,16443654365),(1603,1414162722278776874),(1604,8634058074443668545626),(1605,16616688715103144019930474951534026758),(1606,61481906586363887474495366038751117480),(1607,9335174031210079281335),(1608,62127104802833),(1609,70372435369998),(1610,13577380161131920097297),(1611,8590319638),(1612,70372435550233),(1613,4722830383871055749134),(1614,38689795484593557208219662),(1615,129207314784410),(1616,134156727894235),(1617,1080966175620202523),(1618,1135039056150757441),(1619,13577366650333306880080),(1620,29058351118),(1621,8929021365024385925136),(1622,1089970077414260850),(1623,8412584591307564245127),(1624,564559297937638673671957897362),(1625,128655344099466),(1626,837768498281513018),(1627,316950433158366403385373106190),(1628,864790096045736000),(1629,9298276039463032791218),(1630,120409812025491),(1631,981890279064297536),(1632,1053962723422060682),(1633,139104597278893),(1634,833262149740863630),(1635,1099011912761753775),(1636,616567590367932117104318840988),(1637,1504261105521393734),(1638,1504261105521393678),(1639,16308682899),(1640,55919534564749182701256838),(1641,100617260753031),(1642,9187505475537685807239),(1644,1974499),(1645,1135026967093182620),(1646,8486321992267675230262),(1647,1135028616763613340),(1648,1135026966354985116),(1649,1121502421899878560),(1650,115460935975058),(1651,6494042137350181625991),(1652,1026937277300359313),(1653,1058466873409249419),(1654,13577348635934797389872),(1655,914332989407846546),(1656,9334917295240631222416),(1657,1085492869287542978),(1658,990912328639144093),(1659,8929260079450714431688),(1660,13355929156955920621615),(1661,76171477315281164491440278),(1662,75264229494205887253414082),(1663,1121502422369714342),(1664,136904768495799),(1665,869295344739156113),(1666,869295345141883040),(1667,8929061902373466046614),(1668,1121502422571081878),(1670,131955691233424),(1671,133605830836307),(1672,1135035757280059467),(1673,128108541395138),(1674,9298212923639857995875),(1675,8929061902373466046630),(1676,1802321),(1677,126457260195974),(1678,136903292166328),(1679,91277773661069779199713294),(1680,8892199938323725557814),(1681,14698152093),(1682,19193520150),(1683,175930249584688),(1684,1053963273782313164),(1685,68727597858924),(1686,9298276039463032750258),(1687,73146875099735434166681735),(1688,102265051635847),(1689,1310813),(1690,14020088512500852285469),(1691,13208386729564038815782),(1692,599232499111769452597506064552),(1693,1094498966211616915),(1694,9150675058121249792105),(1695,9150639029324163661929),(1697,1116991675178483832),(1698,819740354534367366),(1699,76171477315281164759933111),(1700,1715940184686288925),(1702,13577366650333239312401),(1703,623996742129952889797581447296),(1704,124806650757288),(1705,8412557571359201657000),(1706,1026919682631073959),(1707,8412526040113757872262),(1708,1135041812513841332),(1709,1089950282312196177),(1710,9298249016208954138736),(1711,9150566931049000927325),(1712,128656887865482),(1713,9150404784419448447030),(1714,1080992019110305960),(1715,5111783788315420822729689170419912),(1716,113643749955257346237980728),(1717,386577386038278509654456906192164514570246),(1718,16309248135),(1719,10478165006266375741451),(1720,68915671624569631903293594),(1721,1090000867967713355),(1722,1094477526137757831),(1723,68915671629080378624761991),(1724,13577853047339735187473),(1725,136903225057464),(1726,9298262511619103187123),(1727,2028374673607142817089751238328326),(1728,120410617364555),(1729,101167352135827),(1730,69823878640316744065187990),(1731,73448811159008440918695962),(1732,1121528811319910569),(1733,136904701386921),(1734,12953395353),(1735,106115221553305),(1736,106114684625049),(1737,9187500971938058436776),(1738,1121521114201645228),(1739,133605361016971),(1740,21270183533374755776493231665146503202),(1741,38688024556625686398550030),(1742,576524531696025650),(1743,1053941280395296874),(1744,70374851567630),(1745,70374851567633),(1746,68916815309192502525001883),(1747,8412539554211376054410),(1749,119857236893723),(1750,1288149350664855566),(1751,8486484121854260568154),(1752,136905372278937),(1754,1035926881885814886),(1755,3800277003555106373646),(1756,3357573160184586780689),(1757,9150620988537844391975),(1758,133606300934345),(1759,133605361328329),(1760,869293696008462448),(1761,28455182449),(1762,183623408468015),(1763,1288061932712206361),(1764,1441222257086570543),(1765,70371965788198),(1766,1441222253865263129),(1767,26391433494550),(1768,14942159963120948363279),(1769,4722659247634904170513),(1770,2040037),(1771,747786514375139103323181146126),(1772,136355549028417),(1774,544997681681326127),(1775,138555110088899),(1776,14094327955),(1777,563012083009323025),(1778,157233317101585),(1779,86446830160559465074343983),(1780,19940793260981850140194676532354359330),(1781,13208337187768711438383),(1782,1914089222441812010),(1783,70374851567658),(1784,14351864159359312551942),(1785,10134487054),(1786,4612203994514123972650),(1788,1026927378407071889),(1789,1657386792259166225),(1790,1396207697397170198),(1791,7708172342585058639872490431930394),(1792,173174826385422),(1793,265735469504053262),(1795,136905506693301),(1796,1026937276293447825),(1797,14351864157160289263626),(1798,66524816007216),(1799,1292591923102179357),(1800,576522879072682001),(1801,21543215118),(1802,176475307458585),(1803,70373106704409),(1804,921139219441970303187357696050),(1805,132505916407953),(1806,8412706206090830020753),(1807,576523978181894170),(1808,111608013733905),(1809,13872496542763753201720),(1810,70372703838225),(1811,1292596318933803034),(1812,157233853874183),(1813,68727060570159),(1814,891425031574052344718489354278),(1815,9298276040563685605554),(1816,247607957310063223079140941863),(1818,11142099159290017587238),(1819,132505916383377),(1820,70370489188366),(1821,1139536063473664160),(1822,136905573802137),(1823,1089998668676251814),(1824,1292559484488859662),(1826,139104932528309),(1827,7583834159),(1828,576519582752784426),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1831,12282405030),(1832,70374851567663),(1833,157236270161967),(1834,238050374803503),(1835,2028404388097315963414624241598479),(1836,58829979476015),(1838,101167352037399),(1839,9335079443522135802001),(1840,14765203601),(1842,9150404801458388541468),(1843,7505115550093248009750285254524978),(1844,70373106638865),(1845,76169411027718040785748122),(1847,576529477887737885),(1848,216198623187353617),(1849,75264229273503114548084790),(1850,11677990934),(1851,960671696029278924051612762146),(1852,136902688047273),(1853,1139516270451359802),(1854,1425423),(1855,136905439813816),(1856,576496490189807633),(1857,166029477404714),(1858,1950129011758063633),(1859,1089950282311655439),(1860,576496489585786897),(1861,9150404794861318774800),(1862,70376864882743),(1863,10134487087),(1864,183623811121199),(1865,1080983767806246939),(1866,68916815340722098231640220),(1867,1053962168162811971),(1868,190771374563342),(1869,70374851567638),(1870,157788307726392),(1871,98414881103898),(1874,576519580135317530),(1875,6491118844266153752437046743785486),(1876,101167351930931),(1877,183632468197390),(1878,75264118642582117221253288),(1879,119857237680263),(1880,5050775606442694630595751628365863),(1881,837769592356388891),(1882,139104932765880),(1883,4496506894),(1884,138851822372180542020913183647253517320198),(1885,8154420235271450837128),(1886,122406174399872410482499590),(1887,16711614645),(1888,74960116241692341310070841),(1889,810742502202245148),(1890,1080962878159519856),(1891,594245071879327059109264850984),(1892,986403777450582091),(1893,105564793733135),(1895,76171477315281164759916722),(1896,12359881541468409315402),(1897,108203104088588605979025455),(1898,576517380843634735),(1899,157234122432526),(1900,157236270063645),(1901,265735469705379854),(1903,1288149350664855599),(1904,139103456207016),(1905,1139547058119966840),(1906,1414189110826229789),(1907,1292591920887226394),(1908,8855491099955487432747),(1909,10552672637127211581454),(1910,74962034874188600466702418),(1911,70372703944733),(1912,32438747480093),(1913,828762948695883823),(1914,68916815367747544286560412),(1915,2176931999320914501654),(1916,837755302261776400),(1917,72542412068313880431288347),(1919,74960522092586008640290936),(1920,981883686357368922),(1921,828762948629430319),(1922,157233317068817),(1923,1026927378205712529),(1924,1121502422638190769),(1925,10552672603038190100527),(1926,91282754799923772919242790),(1927,1089973376754573478),(1928,1292591923102179354),(1929,481935743770640398),(1930,16980336800),(1931,1089977223971315826),(1932,981890832914423898),(1933,626472924476817994559859818664),(1934,8965959893569615552647),(1935,1058470721767563474),(1936,76171477315283915686486194),(1938,1135026965348057115),(1940,124806851911818),(1941,5111781311528574055189794104475704),(1942,9298212957725321977899),(1945,594281947880321423892476723247),(1946,8855306449075989356656),(1947,111225787635561995961163824),(1948,981886983817609243),(1949,1090000315997306989),(1952,10067501191),(1954,70372703985693),(1955,1288149350664855574),(1956,4722929496602325114972),(1957,6789226048228889583633),(1958,869295894494912657),(1959,4169175852932334231566),(1960,114856808282398597606768730),(1962,131957100691503),(1963,73147133367667665042415766),(1965,16980336848),(1966,601707171519056836361146785948),(1967,10588845479508283187229),(1969,134156727894211),(1971,594281947880267333963476230187),(1972,5821645838195909679006824595316762),(1973,9297861642867312123931),(1974,8043618171438351753274),(1976,1288079524361379857),(1977,86447494243329625943932975),(1979,1116998821735538808),(1980,3948013091778749390862),(1981,1116998823010697336),(1982,1089977225246474354),(1983,10552672603038189838358),(1985,1116998821735235612),(1986,8486484144393913065499),(1987,106114751733806),(1988,1892398),(1989,7158178974346951868550),(1990,8486340029208656347238),(1992,1925166),(1993,5756068777314168037400),(1994,623996742166850879347819503799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574731,get4 s2574731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x974317c0811299 0x3cb409381870f6a 0x1a6e479887d0ff6 0x31cc2d58de310e9) (w 0x124a36cc1db0f3e 0x251417485ed0a62 0x150c420c4631e42 0x61c36c85ab011e)) (q (w 0x21c05181db056a 0x76c2d585f300da 0x1a6c03680870146 0x21c05185ab03b6) (w 0x21e03685af00da 0x14d41e28a4d128d 0xe4414181c903de 0xad46818b88856b))) (q (q (w 0x21c1ab8391045a 0x17ce03685ab0a0a 0xad234dc27b0569 0x1b661ab83911b82) (w 0x1b642f9869b105d 0x1b42d583570a0a 0x17ce0438391045a 0x3c3c0d88dcb03b5)) (q (w 0x21c1c8824b0be6 0xd643aa8cac8be7 0x13cc4a5844c8d37 0x1b6664b80e3149a) (w 0xc6c34d8359105d 0x1a6e04385f3063e 0x32d4093808f1465 0x92c13a8ec31b3e)))) (q (q (q (w 0x267c5218ce884eb 0x1fdc0b588be8eab 0x17c25c8b6d11d2 0x1ec04d80630976) (w 0x14d405384ef090e 0x1d5407182eb01f6 0x6ac279842d0ac2 0xc6c13a89d5045e)) (q (w 0x14140ed831f0642 0x1fec7968eee8ac3 0x1b436c856110fa 0x1a6c0ed85f3010e) (w 0xde22b0c06d0b56 0x17ce1c8822d0d5a 0x150c43a8de30f3d 0x36b22a1c08f1e66))) (q (q (w 0x1a6e6398efb1ed2 0x230a2a1c08f0a86 0x23b43fd87b50ffa 0x21022a1c54311e6) (w 0x5ac43646ad8b56 0x5ca36cc7e310ea 0xef436c89b51b56 0x44674845d0912)) (q (w 0x3ec053807b0136 0x13cc216875501c6 0x9d44ea822f0356 0x76c18f83210636) (w 0x17cc35685430137 0x15842d580a303b6 0x1b42d7808700da 0x21a053c35b010f))))) (q (q (q (q (w 0x21c6a7827582fe 0x2c0a190c06d0b56 0x121e29a848703a2 0x121c29885eb0911) (w 0x3cb45be88c2890f 0x121c17a454390fa 0xa0c0e48ae703de 0x32dc43641ef8722)) (q (w 0x367a243c8750f3e 0x15861b68f191ef2 0x121a36ccbcd0775 0x1ab4047831b0ac2) (w 0x1b42d581ef063e 0x4dc4fc448783b6 0x1eb43d288418afe 0x1ab42438c7304ba))) (q (q (w 0x76c03685ab03de 0x1ed412e8542890f 0x7bc356808f090e 0x3cd40ed806d0b56) (w 0x1b40f7831b063e 0xf9c26985ce83df 0x23c3a185611466 0x32d44178d9f0afe)) (q (w 0xe441b4824b1b82 0x2104780448786da 0x32d4762882f1b3e 0xdb4243831b0d5a) (w 0xc842d581ef1a06 0x1b405381db04ea 0x21e03685af010e 0x2c7405081530cc5)))) (q (q (q (w 0x284c3ad869d0d02 0x23c3d9825d086e 0x29e0bf81870ff2 0x29c15a831f1ef5) (w 0x212447885ab11d6 0x54c6818f7a82a7 0x16ac28288eb014e 0x27a2053c84911e2)) (q (w 0x974040894d0b56 0x61c3fc87b3024e 0x29c43d88f102fe 0x21c03688f91092) (w 0x38c3aa84f082a7 0x49c6268e030976 0x23c08387b31f06 0x23c446b88eb13d2))) (q (q (w 0x29c43d81031092 0x1b40a985ab11f2 0x20408340a7810e 0x17cc356809a820f) (w 0x21ec08387b3030e 0x23e447885ab11d6 0x29c05180871092 0x61c6818f7700da)) (q (w 0x23ac43d81070f66 0x212405385ab0146 0x21c47888f900da 0x1232036c06d0b5e) (w 0x271407182f315c2 0x17e4554875d011e 0x26e30282be810f 0x39c04d825513b5)))))) (q (q (q (q (q (w 0x1f543fb88e90f62 0x90c04388a911a2 0xbcc17a82850362 0x27140b780e30166) (w 0x263c0c2808f1812 0x76c3288989125e 0x21e1c5806d0b4a 0x179458f85fd0531)) (q (w 0x19b424686cb089e 0x38c05980e7024a 0x13e404089c502de 0x1fec47b87d90f6a) (w 0x20b445888ed11ca 0x2aa44c7875d010e 0xb540c281db125e 0xd6c03685a5067e))) (q (q (w 0xd5c6464087830e 0x113c55e409b95b2 0x36d427c8b1f12ba 0x6bc6cf8cad12da) (w 0x2aa43ae809b0636 0x1694043895b06b2 0x38c637408780da 0x76c497898f1a4a)) (q (w 0x21e477288e88137 0x21c04d40a38fee 0x2c7c3008298810f 0x23ac22784f90bca) (w 0x19b42d286cb091a 0x3940738127024a 0x1d744e2816f01c6 0x24bc5548081131e)))) (q (q (q (w 0x61c3fc87d70f66 0x1b416a817f030a 0x26e47c88ad1052 0x1b72053c95b1ef5) (w 0x3bfc2c241538b4a 0x256c053815306da 0x238c42488f50136 0x2e72043c06d010e)) (q (w 0x1fea04dc695098a 0x21a053c87d1dae 0x1e7a043c06d0b4e 0x54e43687e31ee2) (w 0x7be497898f1dbe 0x1e445814275830e 0xafe2318f5d056b 0x76c2d2873d04ea))) (q (q (w 0x5fc043806d1f2a 0x157c11889d484eb 0x7bc140844b0722 0x256c15f81db0c5a) (w 0x3e542d2873d04ea 0x37ba0f7c08700da 0x26ec04c42bf8406 0xafc780846318be)) (q (w 0xdb41b48cb51b3e 0x76c13a895b03de 0x21c2d28f950e7a 0x4dc773408780da) (w 0x1b42d3808683df 0x9d63918af4810f 0x1b603685a9010d 0x1b2043c31f0891))))) (q (q (q (q (w 0x3bec55542bf86ba 0x3d5a190c7850406 0xdac15f81db1d1e 0xe422a1c06d090f) (w 0x3d1476145619746 0x158418f8585996a 0xdbc1b8836b0a86 0x150e15f81db00da)) (q (w 0x2b622b0c4d11eb9 0xa1457945cf9626 0x158623185608be7 0x19444c783211bcd) (w 0x15840ed81a1125e 0x4120d0c73d030e 0x1f04639879f0a72 0x23c43d887710e6))) (q (q (w 0x134478f8560820b 0x23c498432188c6 0x61c08283210d03 0xdc41c581a1030a) (w 0x1b42a182bf03b6 0x4147818390820b 0xdbc2c2410583b6 0x41418f81a186e2)) (q (w 0xafc03681db06d6 0xc861378390820b 0x150e1b7836b1d89 0x14922c2c0e31541) (w 0x113c1de85e51436 0x32d2356c48d0922 0x7dc04c46dd86de 0xdbc6de83dd1962)))) (q (q (q (w 0xba417683cb073a 0x35b447d89bb091a 0x301c309846318be 0x1d0e04187b283ef) (w 0x1f8c3cf87fd10d9 0x1ff445c475b90ea 0x1e1646e87f10f56 0x1fe43d987fd1181)) (q (w 0x484492484191d6 0x1ff45c38aa910da 0x21d43f1879f09f2 0x16b40c3817f10f2) (w 0x212615f806d020a 0x11ac48780d11271 0x12342488b6f077a 0x2e7a490cf4701c6))) (q (q (w 0x10b468685c50afa 0x272449084d109d6 0x1e1c543898f0e6a 0x5fc29c8849125e) (w 0x1ab2424c06d030e 0x2a743ae873501c6 0x13e40938aa90f0e 0x23d4475887b0ff2)) (q (w 0x16b415f8f8d1092 0x1ab60c3817f020a 0x243c0d8838b05e9 0x3d1c0718491077a) (w 0x24bc3c3898f0e6a 0x1e1442085ad0eb6 0x5fc0c386ad0ac2 0x4142d6873d057e))))))) (q (q (q (q (q (q (w 0x137423546ad80da 0x122427780f909a2 0x13e457183bd0922 0x1e1c39a8d9f195a) (w 0x3c041508ec28eb7 0x13bc0fb84bb09ca 0x350c49787230eb6 0x34146da8d9f196a)) (q (w 0xafc356836b06de 0x1b408285ad0e7a 0xa860bf897083ef 0x3b122a1c0870a85) (w 0x184c150836f1a0a 0x7dc497898f0a86 0x1b408285ad0e7a 0x36b40a94105857e))) (q (q (w 0x23c0bf892f131e 0x5fc2438561030e 0x41403685a50e7a 0x3c020fbc2bf03b6) (w 0x13e42b88f1507da 0x367c1018db5195a 0x15846d544878b4a 0x280424383710692)) (q (w 0x80c3288aa90cf2 0xdac1b78d9f196a 0x169439e81f712b6 0x41415f806d03b6) (w 0x8fa082c1050b52 0x263c4c4816f1df6 0x23c101892f0ca2 0x38943d641f783b6)))) (q (q (q (w 0x40c36e81f70fe6 0xdac0bf81050b56 0x7de15f806d030e 0x12cc25781211c41) (w 0x1ff4436846309a2 0x21dc43a87e30f3e 0x36ac7a787a4890f 0x19c79484928a87)) (q (w 0x158425984af0a62 0x22f22b0c46309a2 0x5fc1018e590a86 0x1d222a1c187011e) (w 0x163c2a281c30d4a 0x32542e582410046 0x25d458481fb07d2 0x36e42a2cb551392))) (q (q (w 0x4dc34c825d086e 0x379c47388eb0f5a 0x121c2b085431176 0xafc0ed81f7011e) (w 0x18f416a817f030e 0x1b408285ab0a32 0xdac08181a083ef 0x1b4082835d03b6)) (q (w 0x121c68186dc8343 0xafe1b585ab06e2 0x80c34d8dab1299 0x151434c4487811e) (w 0x1a6c6d584371b72 0x23ac3d688bb1bce 0xb542b0848711ce 0x23c15f85190c7a))))) (q (q (q (q (w 0x16ac0fb835d03b6 0x121e03681a1020a 0x3c0404781ef1b59 0x121c681836f1b3e) (w 0x68415f83710ac2 0x7dc1b5835d03b6 0x16bc03681050b56 0x68608285a7020a)) (q (w 0x266a0f7c2a71b05 0x38bc66341f781f2 0xafe6ef82a90e9e 0xaa4552873d1d9d) (w 0xaa44c18a4a890f 0x151634e816c8a87 0x377c0cc8d470ae5 0xbdc0688b808ac3))) (q (q (w 0x163e2d688e68ae7 0x36940e28cc511f9 0xd841b2814700be 0x172e154821306aa) (w 0xd5234dce4703b5 0x119425946ad98b6 0x1d6e26d84b28dbb 0x1e16445880f1105)) (q (w 0x3af2407c07b1be5 0x23c2420c19b0036 0x136c3fc48499c8e 0x1c76155871c9243) (w 0x249623583b11a35 0x96474082f91e95 0x223c48f888a9257 0x249424649399112)))) (q (q (q (w 0x25161f68dc4924b 0x2ba24b8ca3f0919 0xf7408d498381a2 0x121e24385609337) (w 0x34ea2b0c2c906ed 0x13e461f49d5819a 0x27e62d288ea93cf 0x296a4ffc2851a1d)) (q (w 0x2d641a34a1b81f2 0x1bc637886e30706 0xd52519c0370921 0x337c57b4a3f8426) (w 0x290e0bf8d0119fe 0x17d256ec60d1455 0x2f52155c2ab08ce 0xdd40074ae1854e))) (q (q (w 0x34045fc8acd0312 0x2bce1fb84ae95d3 0xe761d0839d0911 0x18e2589cc010899) (w 0x51c25a4b4985d6 0x96c12043f787ee 0x2bce5798d289697 0x2d6600680c718cd)) (q (w 0x28aa5bcc11119c9 0x265c66f4b819ace 0x250a5c2c1790222 0x99c3314b898376) (w 0x2d3e1338b4e973b 0x2e8647d839d18d9 0x18dc5328a290bdd 0x1e7c6fd88769453)))))) (q (q (q (q (q (w 0x1e746fd885e9747 0x2f36505887c976f 0x180a5eac87510ee 0x182c64146039672) (w 0x30261ec848897f3 0x303646788a70775 0xe8c1d0801518b9 0x47416580e0983f)) (q (w 0x279442742cb822e 0x196432988f2989b 0x23b457a88c298cf 0x31be7b588c298db) (w 0x22ea646c40f07f5 0x31b42518cb79ea2 0x22ea662c98d1352 0x1ba410186931ca6))) (q (q (w 0x255632b838512aa 0x62266bc7fd0f69 0x19544784d0b81ee 0x4dc2514d0f8ca6) (w 0x24446a0ca6d1a77 0x20c3be8af49a97 0x232c3d4813707da 0x10b4522844b116e)) (q (w 0x38c2278d4a9a9f 0x1c1c5094d678912 0x2a82509c4370e0f 0x244c4414da981d2) (w 0x38c5cc8cc49b67 0x259e0968966998b 0x19545ab4db987da 0x372e0748e9a9b83)))) (q (q (q (w 0x2f524a8c08312a1 0x21f443a87e31a92 0x352674f8d8697ab 0x1a2a6c3c2031b71) (w 0x23c5a38e53050a 0x27344b58dac8d17 0x1c924e6cdab011e 0x2af422784a31caa)) (q (w 0x12ec66f81370b4e 0x22ea5a3c5a903b6 0x76c5a38ddb939a 0x2bfa5a3c5a50b52) (w 0x2bfe1f6893d14da 0x1eb409b825912a9 0x25560478aff1116 0x1e9410186571d11))) (q (q (w 0x25564aa88bb1106 0x3cb43da825916f9 0x23c4aa88c31126 0x13cc0ed817f02fa) (w 0xcfc25d8d4f0b52 0x38546e6495589be 0x2d1c2d2895495ff 0x2d1e41187ac92ab)) (q (w 0x2af25bec27d19c5 0x4dc6a44d4f974e 0x6ec4c24def8976 0x9fc13c8f00930b) (w 0x35066a08e5284ff 0x123e00380c9091d 0x2b3240fc81f18d9 0x123c4a94df78aae))))) (q (q (q (q (w 0x12042f88adf0c6e 0x26ec36c448f88f6 0x25546878dee8db3 0x306660c86429c0b) (w 0x3814556caad196d 0x38564aa8d0f0976 0x13ca6a4c12d1a91 0x14446964e21888e)) (q (w 0x119c1574e25835a 0x38ce1e08a769c5f 0x22e436683bf1789 0x162c30285ab0336) (w 0x191432183a50866 0x26343868be3166e 0x1944554892f0de6 0x22d444a85630976))) (q (q (w 0x230445e8d0f1022 0x1f240c28cda8c0b 0x1fac55e8dc708f6 0x9747c8481199be) (w 0x111c21687a50b9a 0x20440bf8c2f09e6 0x14e445b81a110aa 0x1a7446085ab1172)) (q (w 0x22f448d87510ca2 0x3854302888312aa 0x181670289551a1e 0x138c6ea8cfd0c65) (w 0x3ba46dc481189be 0x2f1619f88e70fea 0x2f8e31c85af17ed 0x4dc55e871b1455)))) (q (q (q (w 0x1c6e6ea84bb19be 0x28aa67ec327120d 0x195c4464e059baa 0x25546f78e158caa) (w 0x35ec2f38bf69bdf 0x336a721c54f078a 0x76a247ccdf091e 0x4dc25d85af0d16)) (q (w 0x390c279468b8b56 0x5fc61788110db2 0x1a2c721c4df09c6 0x18146f78dd50b5e) (w 0x18cc29485ec8d17 0x19e42f985ee8a53 0x2bd43a2872509ee 0x24f22f9c13707da))) (q (q (w 0xcac71747458d3a 0x2b7c31b85ed0bde 0x3f41b68cd49cab 0x5fc2794e5b88ce) (w 0x18cc66f83df1cc7 0x1f82515cdd51456 0x1a2c38d4e6d81d2 0x1222345c9550c0a)) (q (w 0x252c19183331cb6 0x30bc2798d7b07b2 0x37bc6ea868b02fe 0x28b4671468b8c0a) (w 0x3754721471b8662 0x16ac5e24e438b5e 0x12ec2d781db1c86 0x1a2c32a86051bde)))))))) (q (q (q (q (q (q (q (w 0x113c7af4bc592aa 0x123c3fa8abd0542 0x255419f84bb19be 0xf646b3894a9cb7) (w 0x396c0bf8c2f09e6 0x37543458655178a 0x1a2e30284bb1bde 0x2f16693825b1f11)) (q (w 0x12046b3c5290911 0x1bcc5e24def88f6 0x12ec2d58cb70efe 0x1a2c4aa8883117a) (w 0x337c5b98e04978b 0x255445e86550976 0x2dce302868b178a 0x2f163d282671501))) (q (q (w 0x274c1c04e5b82fa 0x18cc17c82670bee 0x33a41ef8d7b0f4a 0x137c6178e5b09e6) (w 0x22dc30284bb16e6 0x220c4aa88bd0caa 0x376c0ed43818d16 0x1a2c72185af0b56)) (q (w 0x30124e9c6050702 0x190c3d2877f1b56 0xcfc25d848f030e 0xb8c0dd8f90891f) (w 0x19447a486d71176 0x340407182f910aa 0x13cc1ef894b1af6 0x17dc247817f185e)))) (q (q (q (w 0x12ec4e988b91456 0x1a2c45e8655116e 0xe06302838112aa 0x12ec2d58c6f103d) (w 0x25541c088f30cba 0x208c2d588ec891f 0x138c36c844f0c0b 0x230c25d848f09be)) (q (w 0x25541c088f30cba 0x2c52247c3811126 0x337c3fd8abd089e 0x224c32e88c30976) (w 0xe04247895511e6 0x1a2e0be8e20891f 0x5f440fcda30f69 0x33a440f49d38cba))) (q (q (w 0x123c26f89d309e6 0x224c32e88c311b6 0x123e1c0895511e6 0x1e4466d81871ee5) (w 0x1a744fb857109ee 0x3cb41f687250e42 0x16ac63788ed18da 0x16bc0ed88c30976)) (q (w 0x1964302481f867e 0x390c36c88f9089e 0x12ec40f84df09c6 0xe044aa88f31186) (w 0x2c743da481f891e 0x336c39281870d3a 0x2af4227847b1072 0x12ec66f87fb18de))))) (q (q (q (q (w 0x319c47c49559186 0x20c6088d3a93a7 0x1224071844f026e 0x33a41ec894b0f6a) (w 0x137c0bf8c2f09e6 0x230c46d84bb12aa 0xe0640f848f0702 0x23aa247c1a1055d)) (q (w 0x207e4f487f91b72 0x326a4aac26f19c5 0xcbc1904b15810a 0x2dce1f68a848643) (w 0x23b439e8ba71605 0x208c41c87f2980b 0x3d1a41ccaa91352 0x20e4227848d01c6))) (q (q (w 0x220a41cc92f131e 0x20e446087c9160a 0x2c72582c6510de6 0x20e44c787a51b56) (w 0x111c55d4839925e 0x12ec58288391823 0xcfc272897912e6 0x196c40f48398702)) (q (w 0x196c441481f867e 0x376444649799182 0x3c4444549b19362 0x207e0ed881f1ca6) (w 0x207a49dc3c71275 0x25e44d881370b52 0xe0425d84e51072 0x3134499884e903f)))) (q (q (q (w 0x317406485f49073 0x1b540b64b05891a 0x376e0718e9a9bb3 0x390e06d80f1022d) (w 0x128c2278ddb0919 0x12ec09b8aa91352 0x376c2d289b09bb7 0x1a6c45e4ddb903e)) (q (w 0x376c44185a50b5a 0x3ec567481f903e 0x17bc1748a28959f 0x31f439e84f3170a) (w 0x265c4b9854f07be 0x28a630586331baa 0x2a3a6edc381103e 0x1fac45e865d16d6))) (q (q (w 0x31f40718d4b1106 0x375425d89730aaa 0x265c17c860b0c66 0x16ac68984e5089e) (w 0x207c30586331bb6 0x17cc473481f8702 0x361c4654d4b917a 0x76c4b988b70fde)) (q (w 0x376e25d83810b52 0x19e46f382030695 0x4dc25187250d3a 0x25ac1a54de7867e) (w 0x22ec1018dab1b5a 0x25740c3808f1bce 0x17b4142844f1bb6 0x76c2d3873d0bde)))))) (q (q (q (q (q (w 0xd2e40f84bb0b52 0x19642f78467091d 0x6b428889bb11ae 0x138426e8973181a) (w 0x17c407882ae891f 0xcfc2474ddb891a 0x379e1c0881f0696 0x239a72dc2031519)) (q (w 0x22f2744c8eb0cb2 0x17b2750c8c10cb2 0x16bc39e8cc71c5e 0x3a8e06480fc9c5f) (w 0x123401a85f11bb6 0x2fd66d58bf49bb7 0x196474485f31181 0xf1424880e317ea))) (q (q (w 0x119c15785ef0e7a 0x38bc0ed8d4b1bb6 0x1cf2157c36b067e 0xebc2f685f38db2) (w 0x396c0ed4bf58762 0x25f42f78cc709ee 0x4dc69d87250cf2 0x3a245fa844f1d42)) (q (w 0xd2c6f382af0342 0xdc440f83810976 0x1af2157c81f0702 0x17cc582434b81d2) (w 0xabe3ac82ae8be7 0x138424785170775 0x61c710448f89ba 0x238c32c88de92fb)))) (q (q (q (w 0x6ec2de885e97eb 0x256421485250a3e 0x5cc34b86990e6a 0x2c1407183bd09ee) (w 0x16f619f848d0912 0x113c69d87450e49 0x3a8409b8bf50b7a 0x12ec2d5808f0d02)) (q (w 0xabc2d285ad03b6 0x16f61c0881f06e2 0x189631386250219 0x148c0de81b51ad5) (w 0x1fd43e987af0c4a 0x189e47888cd1042 0x1a0632c84370f65 0x1cd44ac84290c4e))) (q (q (w 0xfa41f7868f0d12 0x3adc34a86970d32 0x4dc04781731826 0x122407180f7077a) (w 0x113c6a04173891a 0x1394247897d02e6 0x16ac2d28ea117ea 0x16b40ed85bd0342)) (q (w 0x207c19f84bb055e 0x3b8472a41738702 0x207c0b9860b14ca 0x232a0b9c381067e) (w 0xe1a157c9bb174e 0x2b7c71743819562 0x338a247c60b06d6 0xe740b945bd84f6))))) (q (q (q (q (w 0x213c0748e7482e7 0x222c55b885c8c4f 0x76c41188eb0f5a 0x207e73687b68e8b) (w 0x26a42518129192e 0x224a582c1db1552 0x26ae4d588f90cb6 0x12ec43a85a71a9d)) (q (w 0x189c3e14ba79356 0x2a641548ad68c4f 0x113c2d48b0515af 0x12ec2d38abd0e7a) (w 0x5cc66f8ba71356 0x1f8c594879e960b 0x2cb43f24ba790ea 0x1bcc3a24c139116))) (q (q (w 0x113c2d48ad70ca2 0x2e9c2d38abd0e7a 0x12ec66d8b050306 0x1d164d58cdf02e6) (w 0x337c3a2847b1705 0x2c1655883828e8b 0x224c4468b571115 0x23b47078f0a9707)) (q (w 0x26ac5c14d418ff6 0x352e41187f29707 0x2aa44d484a30252 0xafe15f8ad69ad7) (w 0x33165548cc51539 0x4a43fd8b570fe5 0x26ac25d8cc51d26 0x17dc58047458e8a)))) (q (q (q (w 0x2aa47a488231402 0x113c7374b0187da 0x21f42d58cdf157a 0x2b12662c1730fc6) (w 0x3312562c651060a 0x150a662c7451356 0x189a2a1ca4b1466 0xd52313c9ab160a)) (q (w 0x8fc0fc857b0bd6 0x189c0c1808f05a6 0x1bcc4c484a30242 0x12ec55486511352) (w 0x103c2d6844f1356 0x484539440f8832 0x103c56b857714a2 0x16b420a89ab0976))) (q (q (w 0x103e2278cdf09ce 0x2af22f5c4370ce9 0x2d8c66285a5081e 0x336c66f87450b56) (w 0x1d1466f85ab16c6 0xafc5628854881f 0x337c2d3873d16c6 0x5cc43688c31356)) (q (w 0x2ab420788831182 0x103c46189ab0976 0x16b472384148c4f 0x220c31385a5117a) (w 0x352a207ccdf081e 0x189e55489a91736 0x1fe433ace991735 0x350404786270ca6))))))) (q (q (q (q (q (q (w 0x157c56485d48e8b 0x2c0c2278744958b 0x169c66c841516c6 0x1d1666f84bb0b52) (w 0x11ec24485310569 0x274e68789d2856b 0x2b263fd8a8b11d9 0x2c0c2988b35192d)) (q (w 0x26a45648627089e 0x105415a89d31552 0xad666f84bb0b5e 0x2c0c22786271809) (w 0x274c15a873d16c6 0xad666f84bb0e8a 0x194c25d85a71559 0x1f223a2c8c31182))) (q (q (w 0x92c2af8d911926 0x16a420a808f1936 0x2304329806d10aa 0x106420988b91186) (w 0xad43a28b6309ce 0x194c5568cdf081e 0x12ec15a88c31182 0x2714625881e856b)) (q (w 0x194434e8185011e 0x4a455f474593a6 0x1f5c3fc88631593 0x10543a28cda960b) (w 0x274c03685ad19be 0x103c66f85a516c6 0x314a3a2c2b50b56 0x1e9448a843704ba)))) (q (q (q (w 0x336a59ac8bd1e1a 0x10540dd8b35030e 0x22f442a85ad0a72 0x1b43a288c11172) (w 0x16ac2d28b6313a6 0x1b666f840f056a 0x1de415acb970c85 0x127c39289650de6)) (q (w 0x21f443383ed0cae 0x23b2207c86d10ea 0x2af422786271a9e 0x60c18187c88e8b) (w 0x96437487a514fe 0x220c42a87811236 0x180c66d87451186 0x1c923a2c5a9082a))) (q (q (w 0x151609084a30a8a 0x9fc20d83e30ba9 0x6240a5805f0a8a 0x39ac2a180e301f6) (w 0x10643a282a919fa 0x103c2d48c4709ce 0x1cf455e844f08ce 0x336c6ea8a450b4e)) (q (w 0x1b425d81730c06 0x21421543e399be 0x103e44587a107da 0x195c3f2808f0ce9) (w 0x220a2a2c44f1a82 0x151433ac8c30cae 0x12ec2d4841507c6 0xf8e66f85a7157a))))) (q (q (q (q (w 0x21f43f18b7502a5 0x155c756454590da 0x2e6c3f947459a02 0x5c25bac49f07da) (w 0x1c9434e8c4b103e 0x3c025cbcd4116ea 0x92c2ea855706b2 0x1f240dd80e9137a)) (q (w 0x1d145cb88b910aa 0x10540478545188e 0xf8c2d48187030a 0x106455e873d089e) (w 0x29142738cdb0b4e 0x337c0b984bb0c06 0x2e721f1c06d1baa 0x35e43194b97886e))) (q (q (w 0xfb42fb87ad11ce 0x26344e4849f0c86 0x1ba437586ef12ca 0x19ec3754b9d870a) (w 0x2e7422783851ace 0x284e1f68a128cf7 0x2e763f987f50f2a 0x222c44687fd0f41)) (q (w 0xb4c0478b9d0cf6 0x217a33dcd411c2a 0x372453f87d30606 0x113c2fb8d6698a7) (w 0x25944c68b750c86 0x1bae62986e90dd6 0x1f94445808f1851 0x1bae6a08e150dd6)))) (q (q (q (w 0x369402f822d0835 0x2f5c735804b0296 0x300c35582a9180e 0x2f5433d81830dd6) (w 0x5cc25d85af082a 0x139c1f18dd519be 0x3722025c06d1bde 0x16bc505841512c2)) (q (w 0x220c45d88bd0cea 0x337c25d804b1186 0x2d240e9404b87c6 0x8b40d182490aba) (w 0x17c032849106f6 0x39ac757814b0796 0x17a430785b117aa 0x106e55e84671c0a))) (q (q (w 0x1f240b6810100c1 0x55c5cb87a50306 0x1a743488e6b0242 0x22ec45e8a0b0efe) (w 0x230c43687eb1106 0x17dc30785e90836 0x12ec0258e05157a 0xf8c0368cdf02e6)) (q (w 0x37546f78adc8097 0x239c7498c2680c3 0x106e0478aea8203 0x26a4244844f16e9) (w 0x5bc5848695077a 0x106c3d684370252 0x2e7233dc08f0202 0x19ec3fa879504ba)))))) (q (q (q (q (q (w 0x198a33dcd41011e 0x22f43d2843704ba 0x105433d88c31176 0x40233dc1870b5e) (w 0x19543fa87af0106 0x335c47941018c4e 0x40608087fb11da 0x22f42bf86551569)) (q (w 0x113c08088c31176 0x19ec7028abd0bee 0x18466d804b030e 0x1b466f84bb07c6) (w 0x1e72030c5a50097 0x213a080c7ab0376 0xf8e0478889130a 0x52e10b814b1cd5))) (q (q (w 0x1f8c433878310f9 0x52e0b9814b10da 0x1f4c42f8eb10695 0x19ee32a882a8c4f) (w 0x1fec3da81291e9d 0x7d4313867b1186 0x283c66a838d0c72 0x151410b8211032a)) (q (w 0x61c0c28a43011e 0x16b40fc84150296 0x183c2f485e70af6 0x10640308e050bee) (w 0x119c60a84e719b6 0x16ac55e8b63089e 0x337c0368dd50096 0x3392025c1730976)))) (q (q (q (w 0x113c5b340619bc2 0x21d2036c48d0922 0x3a045a3414b9046 0x12441de840f1562) (w 0x25640ed89c501c6 0x5f404789ab150e 0x76c617895d02f2 0x52c02582bf055e)) (q (w 0x1e44581844f0b52 0x5cc2d389ab0e7a 0x38c6e942bf8976 0x5844ae440f85f2) (w 0xafc20acdd5185e 0x30644a142bf8096 0x1e1c0dd898d0ce6 0x20ec56b88551552))) (q (q (w 0x1e4425d88c10b52 0x22e4441886d1186 0x1cf415f84150cea 0xafe02581730b4e) (w 0x10560bf8a4509e5 0x1cf43c8835b10e2 0xafc02581730b4e 0x10661ad886c857f)) (q (w 0x151626f84e30db1 0x21f443b8a83089e 0x189e4d584bb10ea 0x23ac4458d9911cd) (w 0x208c450881d1192 0x144461783cd0c0a 0x19ee22789ab0976 0x1a464658a83119d))))) (q (q (q (q (w 0x366a2a2c67b0a89 0x47c03d8b831562 0x5940b1834d00d6 0x4fc0e781a51a5a) (w 0x2fdc0d88a570066 0xf7c1f082d30a6a 0x12ec0b084f319d2 0x137c2d781db1356)) (q (w 0x30bc1e284910a8a 0x26ac25d86050d22 0x137c2a28b03089e 0x5963ac8a988067) (w 0x662019c5450066 0xcc31345458276 0xafc646804b02e6 0x153c1e28be28067))) (q (q (w 0x1b646ea85e7185e 0x138e26f84e31022 0x34922a2c13f0a89 0x3a469246058d3a) (w 0x19ee42f87d30c4f 0xce02584e30065 0x154c3d2804507c9 0x198c780842d086e)) (q (w 0x20ec12d835f06c6 0x12ec61783c50b5e 0x22ec44188c3116e 0x5cc019886d117a) (w 0x21da019c2bf0096 0x274c43a887d1602 0x12c0b984bb06b6 0x5cc20c8033057e)))) (q (q (q (w 0x12c27180330096 0x274c25d814a8067 0x23ac3ba88e6808b 0x7543228643103a) (w 0x2644c68823079a 0x2aa46028e97185e 0xd7c1b18d2d055e 0x2c0c22789d30976)) (q (w 0x113c022873d0f22 0xcc39e87911606 0x1160b9804b057e 0x274c0a5c4bb1559) (w 0x11615f80451186 0x195443a84bb1601 0x2e9220cc87d10ee 0x12ec0b084f307be))) (q (q (w 0x2a8a2a9cdd5185e 0x17d42468d1d050a 0x208c3c3844f0ce6 0x12ec2a988ed10ca) (w 0x1146ea8c2f0e7a 0x224a2a9c04b0066 0x652331ce15194a 0x57452886918426)) (q (w 0x1cf456782ab0b62 0xaac33185528557 0x11420c8dd5185e 0x12c15f803302e6) (w 0x12c15f841906b6 0x19540a5403382e6 0xcc46182bf117a 0x3662022c5ad0067))))))))) (q (q (q (q (q (q (q (q (w 0x194c434886f100a 0x169443b887d10f6 0x30bc1e688670976 0x5cc019804b10e2) (w 0x31cc58a88728297 0x25742d5884d0f3e 0x30bc0bf81a112fa 0x194c43880330096)) (q (w 0x76c0b9887d10f6 0xca0a5c0450296 0x3c1c3e942ab8b4a 0xb8c64d80e905a6) (w 0x217c18281bb011e 0x14e45db42bf91be 0x37741c0885b1e0e 0x96c48d87510dd2))) (q (q (w 0x274c3c38673057e 0x36ec0478b4a857f 0x2a1c4ba82bf11e2 0xc1452442bf93a6) (w 0x113c61684a28833 0xf0427e84890e5e 0x6ec4878521077a 0x2224448884f0a72)) (q (w 0xafc404887f111a 0x2aa43c389a90e6a 0x274c2b185d70976 0x11415585ab03b6) (w 0x52c1ad804b0066 0xd6c44342bf8096 0x14e40dd87870832 0x231c42c883f11ae)))) (q (q (q (w 0xcc2d582bf119e 0x274c02580450296 0x151424342ab8556 0x2b5c6178c07159e) (w 0xaac15485ab1c4a 0x52c019804b09be 0x2c5c16f414b808a 0xaae3c386731266)) (q (w 0xafe23d848114b9 0x169443b825b1da9 0x219c32b85ad03b6 0xdb465a4487909a) (w 0x28ac6bd860f0662 0x121c0bf841509e6 0xcc0b9887d10e6 0x375461784e309be))) (q (q (w 0x283425144878096 0x2aa44c489a9047e 0x122422785e90ca2 0xf64169808f0c66) (w 0x5842798ce907be 0x375461784df0976 0x1142d2866303b6 0x12c019814b090e)) (q (w 0x52c025848706b6 0x5f4495879e890f 0xbe407189128aa7 0x13ca375cd7b1296) (w 0x21dc12d86eb0aa6 0x21f443386570b4a 0x16b40ed808f185e 0x121c0258dd50066))))) (q (q (q (q (w 0x34022a9c1730296 0x652375c17f14aa 0x154c0ae8a51154a 0x121c6038acf0dd6) (w 0xcc0258dd5185e 0x6ec42f414b8296 0x96c741448791be 0x1e940748dd28aa7)) (q (w 0x25740bc817d0f92 0x2cd2375c8b7185e 0x1bac45e85390d16 0x16ac41d88b90376) (w 0xcc0258c2f008a 0xc144618653116e 0x23040a588551106 0x21b4025835b0296))) (q (q (w 0x1e92345c14b02e6 0x33a46bd894b081e 0x1e243e4440f916e 0x1ba420784f302f2) (w 0x96c0478241122a 0x20ec2d281bb117a 0x138c61780451172 0x22dc019804b09be)) (q (w 0x19d4441868b10aa 0x5cc436835b0296 0x204a022c14b0096 0x301c5678963154a) (w 0x11443688b7185e 0x5cc02580330296 0x21ec32d88228067 0x21b425d88671452)))) (q (q (q (w 0x13742f9844f10ea 0x1964411404589c2 0x76a025c5a910ee 0x12c43d415382a6) (w 0x1144be8153091e 0xfb424f87250d3a 0x12ec2f98875089e 0x139426e84e110da)) (q (w 0x2bfa022c87112e6 0x1bb41c3404b8cb6 0x14e412d81538832 0x6ec2d28877081f) (w 0x16b40ed85ab10e6 0x213443d865b060a 0x2e14641448f90ce 0x18cc63e83df09e6))) (q (q (w 0x25cc247860b09c7 0x5cc019804510e2 0x14e44f78c94891f 0x169443b8c730cb2) (w 0x5cc3cf808510f6 0x364a2f9c5ad03b6 0xb044cb8a6306de 0x21cc0dd85f30c16)) (q (w 0x16b44be81db0b56 0xcc4b98045091e 0x1160b9884d10e2 0x235c443865b055d) (w 0x3a043d542af916e 0x9644bb8ab6891f 0x35ac4ff82aa8be7 0x92c6cd42ab8e7a)))))) (q (q (q (q (q (w 0xa142f786490baa 0x19cc20c89430a6e 0x23c24787870376 0x76c25d82ab1822) (w 0xaae182873d0b52 0x1e92247c6d51a49 0x3a43e48c110be6 0x22e404781bb091e)) (q (w 0x16a40ed83050556 0x17ce60988828557 0x23043fc841b11d5 0x29140ed85f30556) (w 0x169c157897309ba 0xaae01984bb0b52 0x1a2e3f28aeb1115 0x196c3fc8aeb11d5))) (q (q (w 0xaac4bc808f0d16 0xaae25d85a903b6 0x213c36ac65b1659 0x215443187e110ba) (w 0x239a155c4bb0556 0x327445e46eb993a 0xc1404786eb1046 0x16bc0ed89b10be6)) (q (w 0x3bb41e2849101c6 0xabc4b986d9089e 0x26c426e84e10976 0x1c922f9c0330556) (w 0x113c071849f0c0a 0x25cc1e286d90922 0x215442c885d07da 0x12ec2d781db0be6)))) (q (q (q (w 0x17ce01984dd09c2 0x17d436b80e317b9 0x208c2278651091a 0x99c2f546058976) (w 0x12c3e88c110f5a 0x237447381290a72 0x1cf418286050fe6 0x1fe459688ea8097)) (q (w 0x17ac0258c128bd7 0x17d2025c4bb1362 0x3a3446045eb80c2 0xaac4d8804b1106) (w 0x12ec2f982af12e6 0x2cb442e404b8066 0x12ec02588550fc2 0x54a025c2ab1362))) (q (q (w 0x96c76081bb0a72 0x69c0d588c711ae 0x13844b98c0d035a 0x32043d7415389ba) (w 0x14e420c42ab91be 0x304450382aa855f 0x3a434c87d312ea 0x6ec047848f1896)) (q (w 0x23c43fa88df060a 0x3b643f842ab83b6 0x10640dd82ae8833 0x24b437486ed0d26) (w 0x23c33b42af860a 0x96c15787f91b76 0xaae0ed89b10556 0x22f418281bb081d))))) (q (q (q (q (w 0x54c15588c11172 0x16942d681db1362 0x54e019804b0b56 0xaae21b80850d81) (w 0xabe44687a105a6 0x27943e180e9091d 0x6ec29c82af1822 0x2224448888d12e6)) (q (w 0x76c4d88153110e 0x12c2d585a50b5a 0x30441c041538066 0x1a4c4e486e9176e) (w 0x96c0478c4b0d32 0x213c42f89730a72 0x218c42c87e110b6 0x76c4d8815310aa))) (q (q (w 0x12c2d585a50b5a 0xcc02283670066 0x116019804506ba 0x3c6a025c1eb132d) (w 0x138c4b941539aa2 0x11416085110c16 0x1b5443d40458066 0x12ec43387e310ea)) (q (w 0xcc272817310da 0xfb43be849e855f 0x1066375888a881f 0xb4c20c840f1b65) (w 0xf942168ce9011e 0x28741b08d5103e2 0x76c07180f705f2 0x26c4248844f11fa)))) (q (q (q (w 0xf1436c85330a4e 0x1cf43a78cd912e6 0x12ec27081650a22 0xabc02282bf0066) (w 0x304418a87c0855f 0x27243748ba3070e 0x4a40b786990d26 0x21dc12d8539011e)) (q (w 0x25cc2d588730b4a 0x196c43688710066 0x76c3f1887b10ce 0x13940b982af0b5a) (w 0xc545b542bf8066 0xf9647887d31a4a 0x372437486931a49 0x36471943e587ca))) (q (q (w 0x55c09584a115c6 0x1a5c34789a90e6a 0x22243e18d250d2a 0x220c44887e5111a) (w 0x113c1f288851012 0x38c07b8a5d03b6 0xf342a1864b0242 0x14442bb897314a2)) (q (w 0x5942d585ad09ee 0xcc2d289b10976 0xd9c02282bf055e 0x76a095c033057e) (w 0x13942d487e30836 0x12ec0d0865910ee 0x196443b416590f6 0x21d443d85a50342))))))) (q (q (q (q (q (q (w 0x4ac019886d02ca 0x4ac1ae8173008a 0xcc514812b8066 0x197412d866682cb) (w 0x155463e887701c6 0x25cc4cb863305f2 0x5cc43388710c16 0x4ac0b285ad03b6)) (q (w 0x36544cb41658066 0x5920b9cc8f06ca 0x4ac305817315be 0xce1ce8033008a) (w 0xcc55e8b6319ed 0x34d44f6878e808b 0x334c07c81948257 0xb24179416585ee))) (q (q (w 0xabe32b8afa82e7 0x32b215fc1291bb1 0x185453286370592 0x234c2cc859b0776) (w 0x285402243e59156 0x10665be8f16881f 0xf9630a83e50c9d 0x186220dc5571085)) (q (w 0x25a4051448f8656 0x6ec10182430d72 0xc8c1ac886110f2 0x10645be8391195a) (w 0x23842d288e91472 0x16a4423808f0b4e 0x1b8c4c78b1c8943 0x1fdc43c80a3024e)))) (q (q (q (w 0x149e20d8f7c89c7 0x128427182810f61 0x16a442385a50832 0x138c3d844198a4e) (w 0x149c20c818702fe 0x10662d488470b4a 0x128627984451c75 0x25cc2aa8c850c65)) (q (w 0x1064447865711ee 0xf92271c8d31156 0x23dc2718cf30762 0x22ac20c888f0cae) (w 0xe8c7b143e591a6 0x236c32b88868747 0x22cc32b88808833 0x149e1ce8cf289c7))) (q (q (w 0xeb430145439baa 0x150e1f285430762 0x138c2a1814b07c9 0x8c4417414b8cea) (w 0x15dc11685d48aef 0x16842ea4577905e 0x17522ccc1a303d6 0x195c65c822d0462)) (q (w 0x1664319860f0aee 0x11142aa86390b4a 0x138c20c814b142a 0x25ca0a5c54307ca) (w 0xe8c6ea86330aaa 0x33642f545778c16 0x375420a8cc908c6 0x11141d883af0756))))) (q (q (q (q (w 0x52c2aa8d0116e2 0x10561f285430aee 0x27840d78359029d 0x106c6ea84d3142a) (w 0x2bac3f145999c0e 0xca2f9c86d10ea 0x15dc0a584150b32 0x28521f2c3e50a86)) (q (w 0x108c6ea8bf1073a 0x34a220ac3e50bae 0x13ac1da85d115da 0x25ec2d28dd519e6) (w 0x53c4f04415882a 0x150e73f84ea829f 0x16660b689111405 0x180e1ce804519e5))) (q (q (w 0x33ca302ca7902d9 0x114307c4eb1722 0xe7420a85a7157a 0xf942eb8bf11baa) (w 0x195441744158846 0xcc419586199d8a 0x19d61ae87b48ccf 0x1a5233bc7fd11d9)) (q (w 0xb47a046c196fe 0x1b6634e87768dab 0x2fa2375c84b0851 0x37247c4477589a2) (w 0x1e0e07187768eff 0x9223c4c0f9137d 0x1e3e109814718b2 0x1572408c4bb1415)))) (q (q (q (w 0x50c6b8455d98fa 0x20472081709027 0x11c405d86f69047 0x1bcc4c48ea68def) (w 0x20ee6c588e09057 0x20fe19783291959 0x32b2421caa71959 0x38c417140418082)) (q (w 0x244e71882409097 0x2cc248ac2031585 0x258618a892b8cb6 0x33024b1c77d094d) (w 0x64a4b2c1450196 0xbd417981cb054e 0x26fe2fc889292ef 0x315462b81a303a5))) (q (q (w 0x27b65368abe93cb 0x1c9e09b81290e4d 0x1eba4f7c4f911d5 0x9040ed49ff8106) (w 0x2af4207860e9407 0x175c5f8860f8b4e 0x138c33189ab0296 0x26d43bb414b8832)) (q (w 0x196c43344198106 0x197444744e390f6 0xb24507466391de 0xcd41968a0e9357) (w 0x3b1432e8cb8936b 0x23ac32d888a941b 0x350c32d8cb8943b 0x1ca432d880a9453)))))) (q (q (q (q (q (w 0x221c44083ba9457 0x219a521cc0d0cba 0x1f92524c8770cba 0x22f252bc7f50cba) (w 0x164252ec8830cba 0x32a43b24a638e92 0x545154a6d8bbe 0x3132515c00b0022)) (q (w 0x6ac5144a839562 0x27aa514c1ad034e 0x197446f4aa389c2 0x5f42774aa59112) (w 0x16b44454aad89ca 0x177c04784f903b6 0x1c7c34e875f02de 0x2ad609484a30e4a))) (q (q (w 0x16b42e1894d03b5 0x2342bd842903f2 0x129419c888b07ce 0x1a644d4895915ea) (w 0x1234071816d0d2a 0x17dc3248ab5089e 0xef41ed81290c66 0x295c3318503154a)) (q (w 0xcc1e68beb1766 0x12ec4b984dd09ca 0x221444088870296 0x26c424d888d1012) (w 0x332c2d5888a8c93 0xf2c0b6869912b2 0xd407183bd07b2 0x13ac216848d0912)))) (q (q (q (w 0x265a4a6c1290c92 0xef45d984910222 0x1e840c48c91156b 0x2204443814b19d2) (w 0x13ac4d8849b111a 0x4a40a8864909de 0x126c2d58784956f 0x2b5e29584909587)) (q (w 0x1c9434e816d01c6 0x185431f86331586 0x4a44a6844f156e 0x35924a6c9b10296) (w 0x265c4d785ab03e6 0xfb41de888b1766 0x22340a58b551612 0x13ac21689b10936))) (q (q (w 0x295c0be87a103a2 0x1c9c32484ef129a 0x2a7a324c14b0c7a 0x33a450c87a101c6) (w 0x10b4440888708b6 0x12d41f384b309d6 0x192452e863d12ae 0x504405494d8296)) (q (w 0x50607b80fb0312 0x292254fc15b09dd 0x290c1fb85e30526 0x18dc6bd880b0bee) (w 0x2a7c0c4811101ea 0x1d742488141109e 0x2c745848695077a 0x116c3318ce90f42))))) (q (q (q (q (w 0x12bc61d8b5b089e 0x297444088871362 0x255c27784eb085a 0x4840a5863d0c92) (w 0x31c4054141929a 0x19c256848d006a 0x192452e894d0282 0x3a4c55a8b088283)) (q (w 0x39840bc87af1a1a 0x50432e89b10296 0x192627784eb085a 0x2c2409b83671491) (w 0x13bc216814b0312 0x19743d7864914ba 0x2832443c4eb0282 0x25360a5836106ca))) (q (q (w 0x1ffc16485971419 0x29944d8814b0c9e 0x110467486150c6e 0x229c4d8814b088e) (w 0x28322cbc4eb119e 0x2fe435583250462 0xef45d9899715e2 0x19242cb8d0d110e)) (q (w 0x50432e89b10296 0x2ba22cbc4ef09d6 0x28343828cc30c62 0x26c40a5831d01f6) (w 0x229c27588cf19d2 0x12d2318c4ef0222 0x124450c83bd1616 0x10b40fb86310c93)))) (q (q (q (w 0x13ac4678ce90f5e 0x165c0a0865d114e 0xcdc08886488c63 0x1ebc277842d0c62) (w 0x229c27588cf19d2 0x165c16481410cba 0x3dc4fe885e866f 0x12434a811b12d2)) (q (w 0x29240c48d31163a 0xdd41b281210186 0x1134506840d096a 0x18dc6bd86630c2e) (w 0x13bc4d88337132e 0x33a43d7814b0b2e 0x197445384eb119e 0x3d40ce43378282))) (q (q (w 0xddc06183f70236 0x113420684b51876 0xcd431c8d7b03ea 0x69427784eb02f2) (w 0x285c4d88a650346 0x229c27588cf19d2 0x38c36c870e8187 0x20c1f38a19084e)) (q (w 0x7d454f84b483eb 0x1ebc2cb842d0186 0x229c27588cf19d2 0x30e19b81410cba) (w 0x18dc532894d0ac1 0x30c0e886151986 0x45a061c9b10296 0x10f4214411781c2)))))))) (q (q (q (q (q (w 0xce41f4808d0d62 0x2744d48959094a 0x5b40c486950d32 0x114424680e30222) (w 0x23344528821089e 0x198c52e83cd0976 0x2ecc1ed8639077a 0xcc5f484f309ba)) (q (w 0x26c445388cf12e6 0x50432e84d11d26 0xcd60a580c309ca 0x23c27c858f03b5) (w 0x1a743af8c4b0bbe 0xcd425187250e3e 0x295c52e84bb1d26 0x2fac552866309ca))) (q (q (w 0x2ecc1ed86330bee 0x25cc26e84d10066 0x50432e88cf114e 0x30e0a580c31362) (w 0xca0a0c5a51145 0x4a44f6433589a2 0x169434543379516 0x30c31e84bb12ae)) (q (w 0x11f424443f78296 0xfb421eca1d13e6 0x1a641de8959084e 0x25e40948c4b1612) (w 0x28a467980830296 0x30c275842d1456 0x109c4d98b1c8ac3 0x12bc62783e70242)))) (q (q (q (w 0x10b4222856108b6 0xfdc2b0c4eb19e6 0x5e43d087e50106 0x28a451584a10306) (w 0x1fe22cbc14b0186 0x1ecc04181790ac2 0x12840c185970cb6 0x52c0618a291456)) (q (w 0x4a47898a1c8ac3 0x12ec26889790b4a 0x1ecc3fc80830ac2 0x5e40c185970cb6) (w 0x30c5148a2b0942 0x4a43fc45618296 0x23c1fb8f130cb6 0x169450e85a903b6))) (q (q (w 0x12ec26884e512f2 0x10f21fbc14b0186 0x109c21483ed077a 0x33cc49e869912b2) (w 0x6241b384e3085a 0x28a451584a10896 0x30c2b083f709d6 0x196c3d0443d8296)) (q (w 0x56c3ad44e38f66 0x20c21e897908b6 0x33cc225818909c6 0x12842b083f709d6) (w 0x52c0618a291456 0xf9c0908b0682b7 0x1b3a1fbc4af189e 0x138e061843d811e))))) (q (q (q (q (w 0x52a2b0cc230ba9 0x10fc679459789a2 0x165c4bd897f09d6 0x10fe0ad80c30296) (w 0xe74532861519e5 0x52c0ad80c3034e 0x2fa40f585608b2f 0x26bc1ce80450c72)) (q (w 0x10fc2cb85a70aae 0x1160a580c302b6 0x62431c811100d9 0x158425d84e504f2) (w 0x1554222895d19e6 0x56c27183ab0762 0xfb4061814b0356 0x54575871480db))) (q (q (w 0x13944b9800b0022 0x3c4c09b8ba68017 0x13ac1ba844b06ca 0x52c0d584e30016) (w 0x2e03685630186 0x12ec32786150a4d 0x166c0d5815b0016 0x21d2005c0c30296)) (q (w 0xc9c4ba83651bae 0x26b40ed86990312 0x16a4625824b04f2 0x15542d387f30ac2) (w 0x13944b98a450b4a 0x12840ad84e309ba 0x30c0d5800b0282 0x2e3c679406d8296)))) (q (q (q (w 0x2c0a0806d03d7 0x56c0a581ab0b36 0xb244d6400b8186 0x5042d28d9f00db) (w 0x4dc599893c84f3 0x149c5d88b2a8a4f 0x2c13c83ed026e 0x56c27180c3008a)) (q (w 0x3aac27545278296 0x3c4c34c84bb12b2 0x1f8a2cbc3ed02de 0x4a41b98ec306c2) (w 0x2c13c85270b2e 0x56c02284e30296 0x1b40ad400b8186 0x30c21f800b112e))) (q (q (w 0x174c436406d8296 0xbe4193885506ca 0x9fc4d681db0312 0x15542b088bb0b52) (w 0x13944b984e90b4a 0x22541f286210b66 0x22e445b84a1116a 0x1140368f010b4e)) (q (w 0x52c061815b112e 0x166c0f5843f0016 0x225c45b806d1e02 0x56c21f80450016) (w 0x5c14b0186 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(5,1572993),(7,1026919682631073931),(9,1026919682631073939),(11,810742502202146832),(18,127242025229758921382625287),(25,16309264602),(26,1720455),(29,82209907541635740163252238),(32,40212879281571180919325734689263722610),(37,1139547611231297705),(46,6494024117452704669832),(48,115460936196248),(52,15906463915),(58,544755278406032920444406988938),(63,1504258905759424519),(67,8929093428670369226921),(75,11678122127),(76,1026919683100868776),(77,1292601819713462301),(81,94909606117824643493412911),(83,10552672619533012271118),(95,127242468005662085500534803),(96,64079857652130375701569672),(110,6789217058629136621718),(119,14462490561363849658374),(128,8486322008206566809616),(129,8929264569304701395113),(130,1117019164378587264),(131,4612194984013112664081),(134,3122240455364105195389349438561857214248787978),(135,102266796662930),(138,9150449853405433594033),(139,524940984222544644121723814024),(149,37783396492986988307562525),(156,1825580289944514897476308764278790),(160,16174833770),(166,119859250954395),(167,120409610993820),(169,76473745663674068514472104),(178,58639654561377445085495434),(179,1360149213027319825),(181,3948013103322346209294),(185,100617462104214),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(208,136352395354240),(215,107214464712872),(224,14462490573459618586630),(225,10847144912192706764806),(231,819750800968704134),(232,16107872413),(233,55012618834602977764950150),(237,1425454),(243,126455515504777),(247,102816686727315),(250,8412706206091433345041),(251,14698340499),(260,163425616307353245215308726278),(261,10994736874783114616842),(262,10994736881380184383498),(268,626468692609219500911581560987),(269,1053944579064430763),(270,1053937981860438154),(271,1053944578930204810),(276,1026919682966642856),(314,1932103070188789786),(321,72542670448848202592682128),(332,11289668611578937106450),(333,282280554095039643588122443794),(334,282270278373146871828672757766),(336,10552618580187788091504),(341,38689795660229544629288977),(343,563008783400837149),(344,1089973376620331187),(345,1089971177462849682),(346,114859759901063630058913857),(351,3357559653233391280150),(352,1139547611231699126),(354,7822248250200070234248),(355,1103507265045233832),(357,64078972100324597892792456),(358,623997044361407791260415721672),(359,14832279698),(361,1080969473349263407),(375,828762947891413043),(395,164713282643592123120496281013406914592793),(396,2028399433919380983149711151349784),(400,869290946692645017),(410,16980533469),(411,3948017612971032420377),(412,7017998479299053705291418459914246),(416,7505387856700126030729720984199195),(421,2029353540382831616014),(447,175934277034049),(448,96723215973969597569703984),(455,1135044011537178808),(462,195),(465,16376553667),(468,14794739153262386675778),(481,12323893270796965593160),(485,126457260597382),(497,69520318997290987234385962),(498,136905371951218),(505,12175328519691929477130),(507,5132014196880787449238783898812430),(509,128657491853515),(510,73148720008353628869181578),(511,128656552321162),(519,1035953273453478082),(522,136905372475521),(523,435806883542358030672054009992),(524,43985162911761),(525,136905372475561),(529,139104932995265),(540,122407908650548009959440401),(541,138548129792015),(542,1974287),(545,8892357580805304238225),(548,8929061902373466005673),(555,1522266157712302098),(556,1522279351851835410),(565,1089990970819895442),(578,981870491076804751),(579,8855473083357954695207),(583,136903493427381),(592,1139543212178292896),(596,284756435538809090376894529542),(613,247616118703174372530829410332),(630,13208386729564038815814),(637,194621209362531),(638,194621209395299),(640,2434178864865468816020628893401122),(641,16242229475),(642,16242262243),(660,9187577560622601748679),(673,136905439707320),(674,1022419930287661190),(675,13282160193960348811304),(676,297137347494716228791800496162),(677,13282196226605859799080),(678,136905372786872),(681,1360149214235320362),(686,1080992019109970070),(687,74962293209714411527602344),(697,8929174493463661822102),(699,1139547611231822045),(706,10134487057),(710,277331515939561726010775109666),(711,131953140301930),(712,13429788193594314162220),(715,58829979205646),(716,1288131758479073302),(718,576524531696156722),(719,9335151511563212128460),(720,1135037413930541228),(721,172627285393437),(734,1121502421430042769),(741,626471110534501579180253347979),(743,8486331036855090684078),(748,136904768422069),(757,1094498968359321752),(761,70730204065627242857185294),(769,8892366596801256128712),(770,32438411804694),(771,13724918087124272185396),(772,13724936103172250435636),(775,1121528813668860098),(776,9335147007963584700620),(777,1139544311555612853),(780,9298239976027773534337),(781,1117027414004367540),(782,1135041812513587335),(783,1135043461982617780),(786,25577717216070220029365154163137664180975942377482),(787,157233854144537),(790,1135040710250332316),(791,216198623455821841),(794,1139547611231748280),(797,136904768422005),(799,1139547611030405333),(808,3539072),(815,14905550244087023403072),(816,14351864145614343323654),(818,14499438098204019736582),(819,76171514195240371220742273),(820,126033542186047456325828627),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(826,869297542084395024),(827,76170960270456616384700433),(828,3547451),(829,10552618574138192035887),(830,14315123789751604543522),(831,3481873),(832,1116971881083052113),(833,14499591230488700059682),(834,14647165183078376472610),(835,166029410197518),(836,3449113),(839,3416349),(840,7158178969948368552070),(841,3383583),(845,11677868097),(846,3547423),(847,14794739135668052885538),(848,14757976291497346990144),(849,3187043),(850,3186983),(851,3186987),(852,990912324880752787),(854,58639802099289691528446086),(856,14647165200672710262850),(859,4722659243236857823246),(862,211692274780913678),(864,1292596872448065618),(867,3186995),(870,3318091),(871,1974318),(872,15532703475857474396182),(873,8633913996085943459883),(874,1171591),(875,3547447),(876,29058318353),(877,55617339787114704177422384),(878,120960977158291),(882,13208332681418425950255),(883,80273610948675),(885,183623810736142),(888,129361814882706616601763866),(889,3547457),(890,3318099),(891,16617236416925606785221221818539524102),(892,14942313105852063088706),(893,1035908187906162790),(894,1089951383434608754),(895,15052993570294320398402),(898,1080944184179867760),(899,37783101309046965628436494),(900,1950121864529895450),(901,8590589969),(902,3514703),(904,157240564826126),(905,3187027),(909,136902151053472),(910,1094498968963309715),(913,3514715),(915,864759304283488283),(916,1116972981198831736),(917,1058466323049701515),(918,1053922586415644778),(922,3449191),(923,3481959),(926,15705358563),(929,136349106503695),(930,75264524637588223847489710),(931,2974031),(934,33067857343278268256500813882572209388418291269666),(935,1859759),(937,13651153631026661179442),(938,1026935624744222865),(939,16309248023),(940,16645005533),(941,1139531116342124698),(942,3416435),(943,3449203),(944,70374851321870),(948,2434178864865653283477311055216692),(950,1441220604597829680),(952,3449209),(953,1666466566462398514),(954,1139543761464467657),(955,19193315345),(957,70377133670492),(958,190770636734478),(959,1441278882942427201),(960,8590467120),(961,19194372113),(962,104580717454782197068726298),(963,3440768),(964,14295687315),(965,28723617905),(966,265742617940303897),(967,542274261241364605049249054859),(968,133605831188693),(972,777520040665255826518918438959),(989,810742502202212376),(1006,114852565094406983399596124),(1007,6494042137350181625995),(1022,508965587872096273),(1023,5132066196407620016681475903127746),(1025,819735405792378934),(1027,837749804301860922),(1029,864771402066083904),(1030,13959954525),(1031,10134610048),(1032,1711489362825191531),(1033,68916852234211894783967389),(1035,64080595611984007657504902),(1037,1558304301049856059),(1039,819740904289173527),(1041,216198623455789073),(1043,2454431560583041301546289728946210),(1045,1072111387911986405949902807054),(1047,1135006073687965820),(1049,136905573933257),(1052,614076294640189578897028169750),(1053,9187568525931394777190),(1054,9335174022963406708930),(1055,8929093428119875035250),(1056,16616688715104353277841031299877453839),(1057,599221316474133020535635976306),(1060,1117024657036812335),(1061,51509613241051774149857492653679403030),(1149,16309248198),(1150,1094477526137757862),(1151,864786795631353905),(1152,196819561537603),(1153,1094501167986704578),(1154,9150233644884560453681),(1155,101167352135833),(1156,1360122824748253201),(1157,2629919),(1158,2941231),(1159,13208413754460270542886),(1160,157236270161942),(1161,50180385245266858240042181398203031566),(1162,4722848400468722704410),(1163,13872496542763753201752),(1164,1035947773545725979),(1165,3383424),(1166,563016481593032760),(1167,4722884455657577693222),(1168,9335169515515353694236),(1169,100617260548153),(1170,8929260079446553149574),(1171,576522881690370096),(1172,11142297321521979711530),(1173,8120705080),(1174,1441214007528063023),(1175,3506304),(1176,981870489264152590),(1177,576491542320398358),(1178,1771099121151069306894),(1179,1310801),(1180,599233709660938544266187636774),(1181,13490135175),(1182,157236270161934),(1183,11142315338119512449038),(1184,8965991420966902775942),(1185,11437526296992653131814),(1186,1504261105521311791),(1187,1080976074178035856),(1188,828762945340530717),(1189,14027399318),(1191,70376864882713),(1192,157233853964305),(1193,837771247731761298),(1194,1121502421832769696),(1195,995401079087382592),(1196,3481935),(1197,1085473625350676640),(1198,16174882976),(1199,2951812344557387202574),(1200,8120705049),(1201,3357676760570014154766),(1202,8634062617628936134794),(1203,3394610777814538207261),(1204,3416379),(1205,2580767),(1206,76171477310752275358351477),(1207,76169447916704787734986908),(1208,1035928531287326867),(1209,1139536064882999490),(1210,3481903),(1211,58639802162356030840946826),(1213,14765744323),(1214,13490462865),(1215,16980418780),(1216,1292563883072307222),(1217,116010826260627),(1218,4722830383870988599310),(1219,576487143736918030),(1220,3547439),(1221,9335079443522806939842),(1222,3416445),(1223,3514655),(1224,1121529910227468455),(1225,1080943083996971030),(1226,14315123807345938333762),(1227,139104933011640),(1228,133606032556210),(1229,7416487435122425118868),(1230,824241204979908742),(1231,1597590),(1232,2176968032516785356826),(1233,2176963526167573512214),(1234,1139547611231699122),(1235,3383631),(1236,3416411),(1237,1026922431410167976),(1238,1139547611097219256),(1239,139104933011688),(1241,2744607),(1242,9187505471138766872729),(1243,1135039057694302232),(1244,995396683457306760),(1245,16309330130),(1246,216198623187353614),(1247,9298023770806375309376),(1248,1035923583082487942),(1249,1035930179346415643),(1250,8590114830),(1251,16711983288),(1252,3481969),(1253,138554573168849),(1254,981870487854866479),(1255,11806492703664302841873),(1256,8486484158686758821927),(1257,138555110064257),(1258,133605830647955),(1259,1711489363026616436),(1260,2028404384168011861222355525255174),(1261,2170465435547780508135207559380998),(1262,11142315338119445266446),(1263,9150639008432972570679),(1264,14698438810),(1265,3947868971642804027406),(1266,5111642644108036047927687804731526),(1267,13355960682153648021546),(1268,9150639005139001606187),(1269,9335169527061703000269),(1271,9150638968851158327395),(1272,11806492734451232464944),(1274,120410080764051),(1275,3481963),(1276,136355616063594),(1277,139104060407989),(1278,1414193508872806426),(1279,131951059927055),(1280,3416427),(1281,1360182748199043086),(1282,576519580135342127),(1283,1080959577744744497),(1284,133606300934298),(1285,1711436585461702748),(1287,1026919682631098536),(1288,133605361270938),(1289,37783101309053011197304846),(1290,1026942225773822146),(1293,133605361115283),(1295,7084387452663326171179),(1296,8412710709141372993730),(1297,8634112159971199967296),(1298,16711614569),(1299,16710967353),(1302,136901547139241),(1303,1914089222441615402),(1304,1914056233065988110),(1305,11208409223),(1306,8486326530506415587462),(1307,106115221422129),(1308,106115020226720),(1309,8855306449626147848336),(1310,2028404386284037923462673126735878),(1311,842270998598467723),(1312,2150183021712667094620374800023562),(1314,1085492868750647490),(1315,1135044011537268948),(1317,1094477526070509718),(1318,1679520),(1319,136905573728361),(1320,1094477526070542490),(1321,106115221528736),(1322,15638012064),(1324,7822338328240803946633),(1325,16309248150),(1327,133605831123122),(1328,1094498968963555482),(1329,14315231909132372639788),(1330,16712106153),(1331,819750799357165583),(1332,120410617782426),(1333,98416760938634),(1334,4280162592939336482830),(1335,32438411829262),(1336,120960037953681),(1337,576511335945879578),(1338,1053958323832209555),(1339,247615514018863101733507317766),(1340,157783878352922),(1341,8634067138824709439682),(1342,252231819058135054),(1343,175930249584696),(1344,8389140528),(1345,1116998272919207993),(1346,13356005721448725102666),(1347,3473536),(1348,563012083009781840),(1350,3948044635120968810538),(1351,157234122432534),(1352,8590319642),(1353,35063091961364546388115530),(1354,900821639964467334),(1355,626472924218563573681246240962),(1356,1099011914909311159),(1357,2744448),(1358,8590147606),(1360,8590114833),(1361,1139547061408899277),(1363,869295894494970001),(1364,3408000),(1365,70372703944730),(1366,16979828881),(1367,70377133736044),(1368,1116992773347090489),(1369,247605539200129040543652315146),(1372,1058448728716075162),(1373,13959897233),(1374,126457931694274),(1375,157233853972505),(1376,183633206394950),(1378,614091105973980459235259318432),(1379,106113609965617),(1380,1288079524898250777),(1381,130306826453197),(1382,136904768413865),(1383,13490380935),(1384,1941709),(1385,576522879072927791),(1386,544999334170386520),(1387,15638257814),(1388,8486331036855090659496),(1389,626472622208501129054197973186),(1390,75264598469620858676224200),(1391,136905573802167),(1392,626468388938756412872705859722),(1393,13208413754460270772294),(1394,824256049930616982),(1395,869295345343209638),(1396,5132066193989546813828910724284555),(1399,1121502422369616022),(1400,1139547611231781084),(1401,1053963273782313099),(1402,1558304301117038618),(1403,1080992019110232231),(1404,623997044361407791257462661287),(1406,70374851321873),(1409,9298276039463033012434),(1410,86447346507247450219020379),(1411,43985431379982),(1412,43985162944529),(1414,70372704010266),(1415,120960977158219),(1416,139104530301141),(1417,76171514204273410609610896),(1420,1679563),(1421,238052857880624),(1422,19193348113),(1423,576524531696156754),(1424,1135044011537105001),(1425,101167352135815),(1426,563012083009585200),(1427,4612194984014522097681),(1428,481935743770664977),(1429,40686628061198),(1431,70376328011793),(1432,8590467128),(1433,1292583126337929242),(1435,517282369375258677201055587897399556186146),(1436,1121529914053157077),(1437,1558314197728321565),(1438,172629432950834),(1439,282281160218219458583758716934),(1440,576519582283071502),(1441,120410483171473),(1442,70373106712624),(1446,138555110105300),(1447,13577380161132188672017),(1448,43985431379985),(1449,145657470096019569166547312004427082432546),(1450,62127373238289),(1451,576529479364337756),(1452,70730278001252019729522835),(1453,133605428519114),(1454,16309248205),(1455,127007687368839),(1456,101713416527937),(1457,1035949424625909954),(1458,123616834470152191827386402),(1460,7708172398800220013494626989596701),(1462,68727597850716),(1463,131955691249808),(1464,136904768495769),(1465,13356005721448725102683),(1467,1622039),(1468,7748465776955439112338),(1469,1666466560019808338),(1472,623997044361407791260415795400),(1475,8590147601),(1476,93696215596106098189680687),(1477,157234122432529),(1478,15089733922307694616582),(1481,1441220608355999797),(1482,175934276608065),(1484,1228883),(1485,1558314196654506013),(1487,9335169527061367455956),(1488,8966158076695788814540),(1492,307042983687456028022492430370),(1493,4722929499351238410332),(1494,113652604392412726822567977),(1495,8929066404873044705419),(1497,133055538430150),(1498,1711436585998639196),(1499,111230030661435568656228406),(1500,15503401095),(1501,139104530219221),(1502,13289054361),(1503,8412544060560386654376),(1504,1378133375638200343),(1505,1026926829188128907),(1506,8043429003210766630977),(1507,1228871),(1508,1630361895557636173),(1509,864770300876300352),(1510,114857250860134581490384954),(1511,102266259726474),(1512,1094495119531548811),(1513,1058466873409495179),(1515,15503646855),(1516,133053122240658),(1517,8929066404872709161106),(1519,828762947153215635),(1520,94909679945352030904270907),(1522,13208413748962376736809),(1523,15503794326),(1524,133055538405577),(1525,133056410894537),(1526,1121502421899804825),(1527,9298280542513307353309),(1528,1135044011537342665),(1529,819750800968704143),(1530,1117024664419311718),(1532,9335174031207126278296),(1533,9187523510829667917998),(1534,138554908754132),(1535,1090000867967975594),(1536,1135044011537080521),(1537,136904701305001),(1540,14094573769),(1541,136905506963669),(1543,1094477525197996179),(1544,13490135185),(1547,1338782651207984607975840436797446),(1549,136904701190297),(1550,109420847483397314911485994),(1551,133603750527158),(1552,252231819058159630),(1554,14020966716625669070901),(1556,563008783400542222),(1557,117269494144196338226946082),(1558,14942272563556993163270),(1559,1026942224498704541),(1560,1441222253865246745),(1561,122105197422654854925770786),(1562,102816485294234),(1563,819754099772031030),(1564,282280555164973319511150526504),(1565,120960977551507),(1566,66196437098682903925309578),(1567,1630361895557619754),(1568,106114214731921),(1569,869294794916208694),(1570,601707171482019217629267410998),(1571,1121529913046163637),(1572,869297544634892342),(1573,157236269916174),(1575,76472970792326687394119834),(1576,576487143736950798),(1581,873796744135131270),(1582,8966135548799832473746),(1583,133605831172274),(1584,133605831172277),(1585,8966135553747634798738),(1586,562985691509047338),(1587,138554572284025),(1588,73147133372170714242826386),(1589,1135039063399309484),(1590,104581381609640741120475162),(1591,9298140883638609731611),(1592,2089335797133173826439968242941962),(1593,8855274904080005603375),(1594,15369437304),(1595,576487143736950822),(1596,11437499272096421175334),(1597,29922832695026112912244742),(1598,15638012054),(1599,5132066196407472442720089462472873),(1601,1121530459848974488),(1602,16443654365),(1603,1414162722278776874),(1604,8634058074443668545626),(1605,16616688715103144019930474951534026758),(1608,62127104802833),(1611,8590319638),(1612,70372435550233),(1613,4722830383871055749134),(1615,129207314784410),(1616,134156727894235),(1617,1080966175620202523),(1619,13577366650333306880080),(1621,8929021365024385925136),(1622,1089970077414260850),(1623,8412584591307564245127),(1624,564559297937638673671957897362),(1625,128655344099466),(1626,837768498281513018),(1627,114856808354507320143347802),(1628,864790096045736000),(1629,9298276039463032791218),(1630,120409812025491),(1631,981890279064297536),(1632,1053962723422060682),(1633,139104597278893),(1635,1099011912761753775),(1637,1504261105521393734),(1638,1504261105521393678),(1639,16308682899),(1640,55919534564749182701256838),(1641,100617260753031),(1644,1974499),(1645,1135026967093182620),(1646,8486321992267675230262),(1647,1135028616763613340),(1648,1135026966354985116),(1649,1121502421899878560),(1650,115460935975058),(1651,6494042137350181625991),(1652,1026937277300359313),(1653,1058466873409249419),(1654,13577348635934797389872),(1655,914332989407846546),(1656,9334917295240631222416),(1657,1085492869287542978),(1658,990912328639144093),(1659,8929260079450714431688),(1660,13355929156955920621615),(1661,76171477315281164491440278),(1662,136901480038553),(1663,1121502422369714342),(1664,136904768495799),(1665,869295344739156113),(1666,869295345141883040),(1667,8929061902373466046614),(1668,1121502422571081878),(1669,7084373971557432877200),(1670,131955691233424),(1671,136355549028477),(1672,1135035757280059467),(1673,128108541395138),(1674,9298212923639857995875),(1675,8929061902373466046630),(1676,1802321),(1677,126457260195974),(1678,136903292166328),(1679,91277773661069779199713294),(1680,8892199938323725557814),(1681,14698152093),(1682,19193520150),(1683,175930249584688),(1684,1053963273782313164),(1685,68727597858924),(1686,9298276039463032750258),(1687,73146875099735434166681735),(1688,102265051635847),(1689,1310813),(1690,14020088512500852285469),(1691,13208386729564038815782),(1692,599232499111769452597506064552),(1693,1558296054712647739),(1694,9150675058121249792105),(1695,9150639029324163661929),(1697,1116991675178483832),(1698,819740354534367366),(1699,76171477315281164759933111),(1700,73446966471072129072193565),(1702,13577366650333239312401),(1704,124806650757288),(1705,8412557571359201657000),(1706,1026919682631073959),(1707,8412526040113757872262),(1708,1135041812513841332),(1709,1089950282312196177),(1710,9298249016208954138736),(1711,9150566931049000927325),(1712,128656887865482),(1713,9150404784419448447030),(1716,113643749955257346237980728),(1718,16309248135),(1719,10478165006266375741451),(1721,1090000867967713355),(1722,1094477526137757831),(1723,68915671629080378624761991),(1725,136903225057464),(1726,9298262511619103187123),(1727,2028374673607142817089751238328326),(1728,120410617364555),(1729,101167352135827),(1730,69823878640316744065187990),(1731,3948017612971301003293),(1732,1121528811319910569),(1733,136904701386921),(1734,12953395353),(1735,106115221553305),(1736,106114684625049),(1739,133605361016971),(1742,576524531696025650),(1743,1053941280395296874),(1744,70374851567630),(1745,70374851567633),(1746,68916815309192502525001883),(1747,8412539554211376054410),(1748,70372435370001),(1749,119857236893723),(1750,1288149350664855566),(1751,8486484121854260568154),(1752,136905372278937),(1754,1035926881885814886),(1755,3800277003555106373646),(1756,3948017612971300962333),(1757,9150620988537844391975),(1758,133606300934345),(1759,133605361328329),(1760,68727060914268),(1761,28455182449),(1762,183623408468015),(1763,1288061932712206361),(1764,1441222257086570543),(1765,576510784042360857),(1766,1441222253865263129),(1767,26391433494550),(1768,14942159963120948363279),(1770,2040037),(1772,252231818252861462),(1775,138555110088899),(1776,14094327955),(1777,563012083009323025),(1778,157233317101585),(1780,19940793260981850140194676532354359330),(1781,13208337187768711438383),(1782,1914089222441812010),(1784,14351864159359312551942),(1785,10134487054),(1786,4612203994514123972650),(1787,136905372393641),(1788,1026927378407071889),(1789,1657386792259166225),(1790,1396207697397170198),(1791,7708172342585058639872490431930394),(1792,173174826385422),(1793,265735469504053262),(1794,1121530463741853896),(1795,136905506693301),(1796,1026937276293447825),(1797,14351864157160289263626),(1798,66524816007216),(1800,576522879072682001),(1801,21543215118),(1803,70373106704409),(1804,921139219441970303187357696050),(1805,132505916407953),(1806,8412706206090830020753),(1807,576523978181894170),(1809,13872496542763753201720),(1811,1292596318933803034),(1812,157233853874183),(1813,68727060570159),(1814,891425031574052344718489354278),(1816,247607957310063223079140941863),(1818,11142099159290017587238),(1819,132505916383377),(1820,70370489188366),(1821,1139536063473664160),(1822,136905573802137),(1823,1089998668676251814),(1825,720662262310920328),(1826,139104932528309),(1827,7583834159),(1828,576519582752784426),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1831,12282405030),(1832,70374851567663),(1833,157236270161967),(1835,2028404388097315963414624241598479),(1836,58829979476015),(1838,101167352037399),(1839,9335079443522135802001),(1840,14765203601),(1841,13960224925),(1842,9150404801458388541468),(1843,7505115550093248009750285254524978),(1844,70373106638865),(1845,76169411027718040785748122),(1848,216198623187353617),(1849,75264229273503114548084790),(1851,960671696029278924051612762146),(1852,136902688047273),(1853,1139516270451359802),(1854,1425423),(1855,136905439813816),(1857,166029477404714),(1858,1950129011758063633),(1859,1089950282311655439),(1860,1117024664687747178),(1861,9150404794861318774800),(1863,10134487087),(1864,183623811121199),(1865,1080983767806246939),(1866,68916815340722098231640220),(1869,70374851567638),(1870,157788307726392),(1871,98414881103898),(1872,1117024663614005338),(1873,819753548673900678),(1874,576519580135317530),(1876,101167351930931),(1877,183632468197390),(1879,119857237680263),(1881,837769592356388891),(1882,139104932765880),(1883,4496506894),(1884,138851822372180542020913183647253517320198),(1885,8154420235271450837128),(1887,16711614645),(1888,74960116241692341310070841),(1889,810742502202245148),(1890,1080962878159519856),(1891,594245071879327059109264850984),(1892,986403777450582091),(1893,105564793733135),(1896,12359881541468409315402),(1897,108203104088588605979025455),(1899,157234122432526),(1901,265735469705379854),(1904,139103456207016),(1905,1139547058119966840),(1908,8855491099955487432747),(1909,10552672637127211581454),(1912,32438747480093),(1913,828762948695883823),(1914,68916815367747544286560412),(1915,2176931999320914501654),(1916,837755302261776400),(1917,72542412068313880431288347),(1920,981883686357368922),(1922,157233317068817),(1923,1026927378205712529),(1924,1121502422638190769),(1927,1089973376754573478),(1929,481935743770640398),(1930,16980336800),(1934,8965959893569615552647),(1938,1135026965348057115),(1941,5111781311528574055189794104475704),(1942,9298212957725321977899),(1947,111225787635561995961163824),(1948,981886983817609243),(1949,1090000315997306989),(1955,1288149350664855574),(1958,869295894494912657),(1962,131957100691503),(1965,16980336848),(1971,594281947880267333963476230187),(1974,8043618171438351753274),(1976,1288079524361379857),(1981,1116998823010697336),(1982,1089977225246474354),(1983,10552672603038189838358),(1986,8486484144393913065499),(1987,106114751733806),(1988,1892398),(1989,7158178974346951868550),(1992,1925166),(1993,5756068777314168037400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1167a3859910d9 0x1e02036c4c51a91 0xfb438340c38016 0x56e5178a868297) (w 0x7ae4ae8c2f09dd 0x263c13cc00b125d 0x45e1d8811684ff 0x2aba193c2c90bb1)) (q (w 0xaca1b9c57f0caa 0x1974569443f81a2 0x3984608897289c7 0x1586005891a8a4f) (w 0x7aa2ccc35d0015 0xb5c71645d382f2 0x56e1f6815a8bb3 0x175230bc00b1661))) (q (q (w 0x2edc42746318886 0x196e09485968c93 0x5fc3ce8b8b0fc1 0x28542774663830e) (w 0x1aae03d816e8d17 0x9041218f6718e5 0x1c5657188888e0f 0x14400d81ff13b1)) (q (w 0x263c54e816f0692 0x221e5548969125e 0x10be219842f0dfd 0xace23284630565) (w 0x27fa219c4451429 0x8bc762494d830e 0x2b451c80ab03e2 0x1ebc42282710722)))) (q (q (q (w 0x253403d8083011e 0x1292055c42d0016 0x12ec26888bd1d26 0x25361b8800a845f) (w 0x12d24bcca530015 0x26c60908e9309a2 0x25a41ae834910ed 0xf9c4d8816f0d2a)) (q (w 0xd7443b49b182fe 0x2c4d889d293db 0x13aa4d8c9370156 0x1a544d4822f845e) (w 0x274c4f9c42d02de 0x2836055800b02fe 0x283250bc35d1945 0x5fc4e98a171362))) (q (q (w 0x12ca4d8c00b126e 0x27ca506c4af19de 0x148a4f9c17f142e 0xbc407181b10c4a) (w 0x6ec6ec4a1985e6 0x286442f830b01d2 0x3ba42d588df083a 0x10044668821114a)) (q (w 0x217c0748624943b 0x10742b48a190a3e 0x16bc2d688df11ce 0xd1c1428a1d108a) (w 0x22941c5835d10ee 0x100400588cd1042 0x1a544b487f513e6 0x5bc34b87350d12))))) (q (q (q (q (w 0x6143e988f1142e 0x5fc4e981870f5e 0x26c400589370156 0x21142d68e8893e7) (w 0xd7443b8201040e 0x2c4e989b113e6 0x346425d8158908b 0x1bc0b786950d1e)) (q (w 0x49405581870f5e 0x2c49b817f0fea 0x10b411788f280df 0x5bc34a89a902fe) (w 0x8be00589370156 0x36626380d902ad 0x6143e9817f0fea 0x2ac0b786950d1e))) (q (q (w 0xf0446f44c78016 0x18e406a854f0cde 0x27c17c8a150216 0x12940ac810d117a) (w 0x13ac24884bb01c6 0x233c45388210932 0x1fd40c387af085a 0x18840c287d302fe)) (q (w 0x1a544d4868f00de 0x1bfc0b786970d12 0x2cac1de83a90e32 0x2294422822f098e) (w 0x2ac0058937119a 0x285425288bc80df 0x229c1e684eb0976 0x1a544d4842d119e)))) (q (q (q (w 0x10c4037409f82de 0x61c3d780ab013e 0x3b12037c00b126e 0xd641c583571cf2) (w 0x328c275809f942a 0x233c453806f1d26 0x2c49b817f085a 0x27c25a406f908a)) (q (w 0x229c0908e931946 0x2c49b817f119e 0x27e03783e7108a 0x36f439e8d010bd5) (w 0x158c50884ab1742 0x2c467849b07e6 0xec41d7840107ce 0x182c56f8c82845f))) (q (q (w 0x8bc0c2817f19be 0x10b4275800b030a 0x153c27688de845f 0xfcc523841d0a6e) (w 0xec4200849b09a2 0xea435043f391de 0x337c251863d08a2 0x8bc47783f3117a)) (q (w 0x5fc1be88cd114a 0x26a403784010c42 0x5bc34b87350d2a 0x2c49b80ab013e) (w 0x10b427584bb079a 0x103c275422f908a 0x76406b8ec687e7 0x564086810b00e2)))))) (q (q (q (q (q (w 0x941d487190932 0xce422880e70072 0x22f401984a311de 0x107427584bb142a) (w 0x2084452822f086a 0x10b446788a7119a 0x5fc3fa81870f5e 0x211431081850fa6)) (q (w 0x26a4347806f0802 0x5bc34b86890d2a 0x2c49b80ab013e 0x10d406c86b0804b) (w 0x1a3c3fa88cd114a 0x197c055816f0d2a 0x1ebc1be87030d9a 0x6143e9817f030e))) (q (q (w 0x1bc20088450c42 0xe60058937013e 0x10b427584bb1add 0x27c0b786950d1e) (w 0xe4012806f0156 0x61c3d7817f0fea 0x2d42012c00b126e 0xd94762403987da)) (q (w 0x3b12037c1c506c2 0x7144678d5302e6 0xd3c5b082f280e3 0x2234005806f11e6) (w 0x399a04fc07106b2 0xbe4179828515f2 0x19443af86f30706 0x27c52885ad0f0e)))) (q (q (q (w 0xd64115800b111a 0x1be03781cd00e2 0x1c6005832313a5 0xe0a04fc06f05e9) (w 0x682055c88d0016 0x246c37480ab0646 0xd7403840ab85f2 0x274a038c0ab0016)) (q (w 0x35e0d080ab86ba 0x2232037c06f15de 0xbe403780d98c2e 0x1c4178406f813e) (w 0x42e0058a9c813f 0x42c1ab83591d89 0xd54090809f038a 0x41204fc06f01c6))) (q (q (w 0x1ec3c741058156 0x1e044e28cc10496 0x113c1b3810b1d26 0x1e1c3af85e51cce) (w 0x237c27c806f01c6 0x2c47785ad11ce 0xa142d78105111a 0x27e04f82a9069e)) (q (w 0x1c459181ef0e09 0x27e04f8213069a 0x1c12082c31501b1 0x1bc085c0f901f6) (w 0x18dc1688ec4821b 0x5ce0058aa882b3 0x1fd45798b3b1179 0xd741ad88f31ab2))))) (q (q (q (q (w 0x1d8c3ae872302e6 0x16b447384f90bc2 0xa14477810d11be 0x32142fb82f1053e) (w 0x16bc31b807111fa 0x264a117c071013e 0x1bc08680e30122 0x26c47943a98016)) (q (w 0x1fd4762836502da 0x48409f88bd05a2 0xd543c7863711ce 0x27c03880e30b5a) (w 0x1bc176810d0426 0x1be1d4822f038a 0x1c4037822d02b1 0x1be11781c5013e))) (q (q (w 0x714037835902b1 0x1be038809f045e 0x1c647684c50fe5 0x26e43d830510cd) (w 0x21da04fc1b1130d 0x12ca086c8bd026e 0x19342d041598eb2 0x96c11e422f8462)) (q (w 0xc8c7848390847b 0x2b7c1ab8d588753 0x11464b585a28863 0xd1a24cc2930f19) (w 0x15ac45044c79c02 0x181a276c3970736 0x1de43bd864108ee 0x5a41a345a19236)))) (q (q (q (w 0x24cc6f88e768bd7 0x19e451e85eb153a 0x17ae1be800b0ca2 0x23d2061c37d0185) (w 0x195432988ef07ca 0x2bc02d80768c0f 0x3aac278405b815a 0x33b447a40ad92b2)) (q (w 0x211c4708d0104ba 0x16b42d580fd07be 0xeec277818509d6 0x16544e488ef16de) (w 0x2ffc34c857d0b26 0x21e43fb8065151e 0x2f4c67584b5095e 0x22ac46986fd07f2))) (q (q (w 0x2be07184d10f62 0x134405780c70d51 0x165626886dc815f 0x2d54350c5a511dd) (w 0x30ec1f385950242 0x2f1c21446a989a2 0x1a6447789591ab6 0x1945ff8b1d0b26)) (q (w 0x1bf41fc84b50242 0x20c26880af0d52 0xd7469840af8f62 0x1aa607e84908b27) (w 0x24bc32c88f515d2 0x2c744c785930dfa 0x5fc27583df07b2 0x25f43d884ef030a))))))) (q (q (q (q (q (q (w 0x116c67988ef0776 0x48446984d11156 0x164c0fa84b48b27 0x13ac4be842d0f62) (w 0x134445588d30776 0x7a412441f588b6 0x2bc31c8d8b0b62 0xe2c656805f00ca)) (q (w 0x524698838d06de 0x27ec5cf84b51876 0x2b44206817f06ba 0x234c67984eb09de) (w 0x134453883b51156 0x12bc61d81f480bf 0x2ba032c05f09a2 0x19c25683ff006a))) (q (q (w 0x134402f84ef030e 0x16540fa406580ca 0x134402f80650966 0x51453a8cc080bf) (w 0x34342754065801a 0x61c04b40af8122 0xb341d68c5b015e 0x1c6c2ad835d1702)) (q (w 0xb41548d891806 0x2be68082e9138e 0xa7c05783590131 0x203a057c2e9138e) (w 0x1672057c0af0016 0x2c747414989f2 0xa9c1ce819683eb 0x12b61698e8287ff)))) (q (q (q (w 0xffa2c9c00b192d 0x2d543da43ff81f6 0x1c9c441459591e6 0x1d140fa81da8b3b) (w 0x1b3617485a90a9a 0x1e3c1168a2d0131 0x271c1ff829f015e 0x11f423540af85d2)) (q (w 0x1b742d78d128dbb 0xaa405786370c72 0xa9c1ff801105d2 0x96c449401183b6) (w 0x2c4c27540af91e6 0x7d60fa80108dbb 0x7d41d481870db9 0x39fc31b8d7d076a))) (q (q (w 0x7d615482e90d9a 0x440fa835d0b25 0x26cc6e2401181c6 0x361457c41f59a4a) (w 0x2641928df705ea 0x1b36008829f0552 0x2efa36ec3ed160d 0x1c0e310832318ea)) (q (w 0x12e0f1804b1a2d 0x1c660718e9f05e5 0xbc44b482851679 0x1d8e6ea8e088e8b) (w 0x1e723c6c4370851 0x7944d5478f8106 0x23f61f38a84901f 0x61c4c3c2710721))))) (q (q (q (q (w 0xf3c1e985c49327 0xd640e28d52879f 0x2a3a4d5c2f505e6 0x34240d0445188a2) (w 0xe440f182829363 0x3b1432c8d429367 0x27ee1b589f386de 0x285e4e981871a06)) (q (w 0x7144d9817f06f1 0x286618f81a3034a 0xbd414280e308a1 0x20ba228c32319fe) (w 0x28a66a18a1d8ca6 0x18ba303c60711ed 0x1c6454e462f824e 0x72c1ab8d568e33))) (q (q (w 0x26ac00882f1038a 0x26ae19189c706b2 0xbd2297c52f15ed 0xc8c67f8a2b8022) (w 0x2be42968d00945f 0x28747bd4a438646 0xbc78e4a1d86ae 0x203c6a88998805f)) (q (w 0x7941548a510456 0xaa417982f70592 0x22240a4888e901f 0x2a20a4c00b1116) (w 0x1344679403f807e 0x28ae51582f09333 0x96447386310f59 0x28aa318c8a304b6)))) (q (q (q (w 0x29ea524c1c7064a 0x182c2f64a5388b6 0x105620a800a94af 0x184250bca170015) (w 0x13644f54611876a 0x29c632e8dc894bb 0x3d9a333c6670015 0x13146dc4a75867e)) (q (w 0x2596006896494f7 0x2872545c00d15c1 0xe7455e4a9f86ba 0x2abe6ea8bee954b) (w 0x86255ac39d1a25 0xec456e421987ea 0x2ade0658b5887eb 0x2902561c3b116c5))) (q (q (w 0xf8408b4a41831a 0x287650e800a822f 0x1bda32ec65d0efd 0x375416646f78732) (w 0x1dfe0058838859b 0x103a41ccdd51701 0x92c318440f873a 0x2b466338f2a8c63)) (q (w 0xfda312c50b0c49 0x2c1c243f79316 0x199c4e94ad386fa 0x2a7e54f800a8ccf) (w 0xfd249cc00b1271 0xeb456143f58772 0x2b0e3298baa875b 0x391232bc6570ef5)))))) (q (q (q (q (q (w 0x3e44b8477b863a 0xf8e00583e292e3 0x2b42318c8cb0c61 0x154439e4ad18c42) (w 0x28fe0a38a3e95bb 0x13ba570c50b0a41 0x116c4cc4ae982fe 0x3cb477881da9333)) (q (w 0x134c3fd81db10fa 0x2bae0d084d10ca6 0x9f42acc5590ba9 0x8bc1ac882f15db) (w 0xeec2198aeb06ae 0x133432988db1166 0x68426889d3099e 0x3dec1178aec95d7))) (q (q (w 0x133446b83bb0866 0x274c57588af099e 0x3bc2219c1a109a2 0x1fe4219887b13d2) (w 0x16a426981db15d6 0x16940d084d113a6 0x10ce0d084d113a6 0x116c5524aeb89d6)) (q (w 0x2bac522844515db 0x22bc46b89d30b4e 0x169c4e94aeb8342 0xec45764aef8342) (w 0x194c45988db19e6 0x2bb62d288ec91b7 0x274c5758aef11b5 0xd7446dc4330342)))) (q (q (q (w 0x31ec570819a95d7 0xa3414b83c10cda 0x1cd44ac83470852 0x1a640c681fb12d2) (w 0x3adc35e86950d2e 0x23c6928c731df6 0x76c216804d1b9e 0x21c275819d0362)) (q (w 0x17c07180fb1e1e 0x6840818d0717ea 0xc7c0ea81a512f6 0x236c2198aeb02fe) (w 0x10cc5068463030e 0x260a02fcaeb02fe 0x2f7a081c05f063e 0x17c08184b3018e))) (q (q (w 0x211202fc433063e 0x49c43d41038d02 0x1a0665186590ff2 0x260e3d986590f5d) (w 0x17c46d89fb0341 0x34a438e89ea80bf 0x25fc4cc49eb941a 0x169c39e89eb12f6)) (q (w 0x5fc575805f0b4a 0x13ba02fc43311b6 0x23aa02fc05f0866 0x1ecc4608d5f1652) (w 0x230a219c8f90ff2 0x1be246dc8c10ca6 0x23b2261c4c3097e 0x10cc32987fb0cb6))))) (q (q (q (q (w 0x274c0c3817f0b4a 0x10ce02f81a111b6 0x27ae3da86530f65 0x6844f580830865) (w 0x16940814433830e 0x2eec6794a0d830e 0x22f445f803319b2 0x10cc02f88b7112e)) (q (w 0x17c01984ea95c3 0x23a432d87f695d7 0x2b840bf8aeb15df 0xcc3274aeb8cb2) (w 0x2bee28b851511a6 0x2bbc22e85a71549 0x1114274839d19e6 0x1964570817f15d6))) (q (q (w 0x2bae02f843315f6 0x3a4c42286dd11cd 0x5fc02f8aeb108b 0x3b6a575c65915c2) (w 0xa2c0da819b03f6 0x35427e86690a42 0x12fc2618a770e5e 0x1224312844f0946)) (q (w 0x26a41f783e916ee 0xf0443b86890e6a 0x1a5434b83bd077e 0x2c745838b0906ba) (w 0x1fd445288cd1042 0x76c4c18e930fa6 0x16ac2d685a517ea 0x2b845758563141a)))) (q (q (q (w 0x61c0bf818500be 0x27b20dac6590866 0x39406a8669052e 0x12a419c84bf14ee) (w 0x25645fa807f077e 0x1a5434c85ab1352 0x208458e8b071612 0x3a4c3e987f5119a)) (q (w 0x61402f8ea11306 0x1964219818702fe 0xa2e2d28a0d036a 0x6c439682030d79) (w 0x3c3c07180fb100e 0x86c0358d0712e2 0x53404381db012e 0x169c0d2831f06ba))) (q (q (w 0x1e402f828b07f6 0x6d42eb836f1546 0x1ae0bf81870866 0xdac1ae838b1a71) (w 0x1ac2d384330b52 0x3a82035c1b50bae 0x1964145806b108a 0x26f2035c17f00be)) (q (w 0x1e607181db04ba 0x2b9c17981b1038a 0x3b8c43d8b3d050a 0x1ecc219835d0716) (w 0x312c34a8969030e 0x17c460817f0ff2 0x130a043c06b11e2 0xfb47898b51086a)))))))) (q (q (q (q (q (q (q (w 0x16cc32f89f90252 0x1fe43d988c1010e 0xdf403588ad11aa 0x18f40c3817f00be) (w 0x260a035c1a10866 0x20c3cd81a10b52 0x1ae0c3806b011e 0x285a043c6cf1305)) (q (w 0x20c0ed80870b52 0x20c00b4087811e 0x21e04381a0812f 0xdbc1b68ce11589) (w 0x21f20a6c2770462 0x12920dac87b0ca6 0x194c3fc421b8efa 0xa2e46d812d18de))) (q (q (w 0xd2410185a500e1 0x109c10d870f0cf2 0x236c0a6842d010e 0x6d414585a903b6) (w 0xdb41b781a106b2 0x27e2038c05f00d6 0x236c03883ed0ca6 0x2bb402f836f0342)) (q (w 0x68446d807107da 0x24d2038c05f06de 0x393c17980e30362 0x28e4125831b010e) (w 0x28a416186cf00d6 0x256c50e81b50516 0x17c0d0807100d6 0x1b8425d80ac829b)))) (q (q (q (w 0xfb4101834912ce 0x32d42d2812d1b3e 0xdac7808ec306ba 0x256c043805f029a) (w 0x2b603580710d9e 0x80c1b88a291555 0x256c05683690d9e 0x367c09b807100d6)) (q (w 0xda47808cb50b4a 0x1ac4ad805f015a 0x1c6056835b00e2 0x19643fa40ad81ae) (w 0xdc44e940d78ff2 0x21ea0a6c0710342 0x1a5210dc8770cb2 0x53406b8c4b0e8a))) (q (q (w 0xc7c50b821b1366 0x2b40358d05010e 0x684038805f1d42 0x6844e9836b13e6) (w 0xc8c025405f80e2 0x76a025c1a500be 0x1c0c02f406b838a 0x12e1b5804b00e3)) (q (w 0x1e424840878722 0xc8c51581b11356 0xf6c297407980be 0xc8c515863900f2) (w 0x61c33a407980be 0x345a03cc65500f2 0x17c1b58323132e 0x5360f48acc815b))))) (q (q (q (q (w 0xdac1b78071015a 0x71602f80790343 0x179c461857b0ced 0x8ac1188bfd11f6) (w 0x2dbc0a882d106f2 0x2c241f383bd0912 0x49c21b8adf0b2a 0x61c0e287b510fa)) (q (w 0x1e632a805f00f2 0xc8c4b782d115bd 0x25e4025805f0752 0x7161d4804b8722) (w 0x54402f832300f2 0x17c191804a80f3 0x2b4047806a8097 0xa2c1b580708517))) (q (q (w 0x61c21d428b86de 0x1954025828b0637 0x17c19180868097 0xea41ae831a810f) (w 0x17c32a80790096 0x68402f404b82a2 0x203c521407986ba 0x28ac071812105e6)) (q (w 0xc8c150817102de 0x61c3d7808300be 0xd644c884308343 0x328c7498a2b0972) (w 0xf9c02f83230242 0x68434c8959084e 0x61c3d7808302a2 0xa2e0258079004a)))) (q (q (q (w 0xd641ab814d1d89 0xa8602f83231456 0x237c29085690b1d 0x6c40128427039a) (w 0x7342968ad8839b 0x286414286390a6e 0x21dc22885a30692 0x1cd44ac828b0542)) (q (w 0x1a5434b869912d2 0x61c3d780830342 0x12c02f832300f2 0x17c1918151038a) (w 0x1fec32a87f48097 0x21c038836900f3 0xea41c8897903c6 0x21e025805f0646))) (q (q (w 0xdac02f814d00e1 0x1954025817f0ff6 0x5fc3fd836f010e 0x68632a80870096) (w 0x21c0d0817f0fe9 0x28bc05640878096 0x1c6a043c05f010e 0x12c043807902fe)) (q (w 0x25e403840ad80be 0x1e40bf8369015a 0x17c191804b010e 0x21e75f80708097) (w 0x17c1918391045a 0x26c2056c05f0e36 0x71604181a19be6 0xc8c0e289490f29)))))) (q (q (q (q (q (w 0x12c056818702fe 0x12c0d041c580be 0x61c0e2879f0106 0xd64038404b815a) (w 0x12c515814d06ae 0x16a4025c05f0646 0x17c20a8e8e80e3 0x536025827303b6)) (q (w 0x23c0a6809f05e9 0xc8c125827303b6 0x27e025805f082a 0x188463a83590d99) (w 0x17c02584230646 0x155420784ea829b 0xc8c3108c750baa 0x5fc0a683790462))) (q (q (w 0x2b404f84230586 0x18e204fc05f0096 0x17c191809f0ba2 0x27e02585a70096) (w 0x21a056cd0100bd 0xc8c02580ad0aae 0x1c456c408780be 0x27c2d380870346)) (q (w 0x12e02f83230096 0x53c4f0815d12f5 0x1c6306852880bf 0x21e3e480e910a9) (w 0x21ea04fcf2518d9 0x7d2056c7c1062a 0x29e46d6414d87da 0x99c061415d9b56)))) (q (q (q (w 0x36b479c816e8343 0x119c15685f4838b 0x78e0f18ae4839b 0x24aa145cd111185) (w 0x26c42642a1860a 0x223418288f08137 0x8c4578431f90be 0xda61828a7e8647)) (q (w 0x1d1c21343a99182 0x1e846d1886687d3 0x7121f7c00b1106 0x113c5cd43fb931e) (w 0x34e07880d28863 0x125424b8311062d 0x11e02380c08623 0x17d2060c3f917a1))) (q (q (w 0x12cc62d80c70332 0x118c01a83f9091a 0x18341dd431796b6 0x10d61118a408867) (w 0x11461a3834500aa 0x614d80011481 0x4aa251c40b0995 0x7e46b9412b8526)) (q (w 0x23c68f8428894b 0xcbc02389728953 0x137427281a5034e 0x1e743fe885c808f) (w 0x23aa0d2c85f0fc2 0x12fe445885d13e2 0x329a261c04b02e5 0x1fa44b944cb8afe))))) (q (q (q (q (w 0x3ce2294c4e50fde 0x296402d452f9b56 0xe0c3e1405b84f6 0x163e2a789728aaf) (w 0x155a2cac60b14c9 0x10b427a45578016 0x179e056892a8ba3 0x3acc42a462590f6)) (q (w 0x19a62ca81528cbf 0x223c4778dfb0f61 0x2c1698b1a8ceb 0x29c418f4677911a) (w 0x15aa344c00b0706 0x222c1f68a8713ee 0x1e2366c00b1106 0x12c3f24703882a))) (q (q (w 0x1cbe18583150fc2 0x22343d082d31a99 0x1d1e50880328e8b 0x2fc2397c72f0f6d) (w 0x38d433e477d8bae 0x1e6e17d83011856 0x100620084090ad5 0x7660f081d90a41)) (q (w 0x16546ea82c902a5 0x11742464153932e 0x21d427c887283c3 0x165666e885c8813) (w 0x152a403c07b1841 0x1ad4106454b8e82 0x4d46168137108b 0x261464d8e390446)))) (q (q (q (w 0x24d64a08ab89257 0x54a4a0cc111429 0x14e476941538646 0x1e8c3d485d29293) (w 0x4dc25347a38f26 0x256e2bf88e48f53 0x23d447b8f3711d1 0x242c488496791c2)) (q (w 0x1c697490b94fe 0x11fc0af82c492df 0x79c08e811b091a 0x46e07b82f50b52) (w 0x1fe20afcc110d15 0x2cbc3f2447f96da 0x19640c181850f2a 0x25e63fc847f1a66))) (q (q (w 0x25460c389510f29 0x1c0437f84030785 0x1f941c08b9316ca 0x1f6c3f682d512a2) (w 0x1c344c786e90fce 0x35a424b8495125e 0x17e432c891b0ede 0x1edc275842d09de)) (q (w 0x1cbc48e847f0976 0x1f921e1c7f912f2 0xf0c3f0804b0706 0x246c37489790e5e) (w 0x34a21e1c7f90cb2 0x222a201c4af1632 0x43a23fc7ad04ce 0x302455244958192))))))) (q (q (q (q (q (q (w 0x17bc233810e892f 0x1e4a257c60b14ae 0x1c42444701964e 0x1dac2d040718776) (w 0x31945b285db0b43 0x27dc2bf8c870ada 0xdcc32886791b86 0x16865b285a08fcf)) (q (w 0x1bcc4a8c2fb14fd 0x1da42e349798ca2 0x15b463287e70bb6 0x370c4fb89c9190e) (w 0xdcc23b86510cf2 0x176e2bf8657080e 0x101c2ed83d516a5 0x1db459285c70602))) (q (q (w 0x19443798dc31392 0x15fc32b837308ee 0x1c342b4842487ab 0x127405d8456880f) (w 0xf4c20385e5150a 0x24bc46a88ad0dfe 0x2aa43ae8dc313ee 0xdcc23b85b31a1e)) (q (w 0x101e38b857f0cae 0xe945e484f90a91 0x370c4fb85c1080e 0x15fc2d08b650cae) (w 0x20a413085b31a1e 0x2a221d2c8d504ca 0xa4c4fe83a5085e 0xf543f38b650b42)))) (q (q (q (w 0x19e446a88ad1052 0x11dc2d98d0f0ca2 0x23ac2bf865706e6 0x16cc687897910f6) (w 0xf560be8df8874b 0x2f4203c81b1181 0xae40ee829b18be 0xe141c181ff050a)) (q (w 0x26a43748349068e 0x235434a869312d2 0x224400582d511ea 0xa6e475804b0e7a) (w 0x1c8c2278463080d 0x224400586f1091a 0x5b407188eb0096 0x221a14dc5d70536))) (q (q (w 0x2cc4146829703ba 0xa6c47a8b0d0f02 0x2c46a88ad1052 0xa6e475804b1122) (w 0x118c530875b1605 0x49c09b87f91182 0xa6e39e829b0242 0x3142203c0810d79)) (q (w 0xc34598449d9d0e 0x322c33f80a0861b 0xc1c17e86990372 0x3a46108d25137a) (w 0x5fc0c287f70faa 0x218446888a9104a 0x9746ad80810096 0x1ec40588285108e))))) (q (q (q (q (w 0x263c1f2892e8143 0x30841858d2511ea 0x21840c287d501d2 0x1ec404082850096) (w 0x28642380a111de 0xb947be81bb1075 0x349447a86970ce6 0x21840748c210616)) (q (w 0x7b41c845498096 0x16861ac883e83db 0x2842a487d50232 0xa1442387b10102) (w 0x102050c0c50192 0x1060c085a106b2 0x105a2a4c3591085 0x7c41ad87d5100e))) (q (q (w 0x218417c8cad04f6 0x15262a483590096 0x1f540748c97108d 0x15222d0c04b10c2) (w 0x3140508041030e 0xa1400680c90546 0x2382020c04b17b2 0x19cc17281bb0b56)) (q (w 0x21840748abf0d2e 0xc2c4c040a18096 0x1942151c0e9157e 0x23d41ae88f70ca6) (w 0x3d347be45498d3a 0x1ec42e3c359107e 0x15262a488471bca 0x23840b385a711dd)))) (q (q (q (w 0x218432889851312 0x194c3d880810096 0x171c1aa81f911ea 0x4841ae88f7108e) (w 0x3df2020c0410a92 0x1041998bed145a 0x181a020c5a1030a 0x106020854986ba)) (q (w 0x21e430383711399 0x16842d288e88b43 0x39c22d0c041108e 0x3a477b45c781d2) (w 0x21840c387b104ba 0x21e438d85db8096 0x1042d588e10376 0x1fdc0258861108e))) (q (q (w 0xdbc1b58cad06e2 0x1da46c687d48ed3 0x1da61b5836f195a 0xdac1b78d8d1959) (w 0x1b8c4c78ac88fcf 0xdc43fb812d0692 0x23a4101804b10c2 0x211c43c88bf0ed2)) (q (w 0x196447a87e70faa 0x181c02085a111de 0x22fc72888788b43 0x16862d08041108e) (w 0x13ba345c95d0d15 0x129421346e3830a 0x9744ac88e9093a 0x356c6e181071396)))))) (q (q (q (q (q (w 0x181c27987b11d0e 0x28542688c1111ee 0x61434588ef0dc6 0x41e43c88d31156) (w 0x1f5478a86071931 0x218402085a1020e 0x23a224ec8470096 0x59c49f8e310142)) (q (w 0x234445485db04ba 0x49c3d8804b10c2 0x1fdc76b869912ea 0x2860c38e8702fe) (w 0x1a644ba89130c5d 0x1a8405144a59dae 0x3b5c34a89690142 0x61c0bf8e870fee))) (q (q (w 0x211c08387d5093a 0x1062d0804110f2 0x223a050c617111d 0x2c32886f3070a) (w 0x41e70b87d48147 0x494330830d1855 0x39407383d50fee 0x23c64b8b1b02de)) (q (w 0x1ec434e88ab11a6 0x209445488d11d0a 0x223c3ea800b0ca2 0x2aea072c8470082) (w 0x96447787b10896 0x104447884704b6 0x19444478b1b01ca 0x129a020c0410016)))) (q (q (q (w 0x1c8c0988a9d016e 0x16b402040e5925e 0x4c62a4800a81cf 0xc360718121153a) (w 0x1d4412587df0ce9 0x223c69e891b0f02 0x12c00882ed0016 0x16bc5d7835511de)) (q (w 0xc3402082130b52 0x31c45586ac85db 0x9a2186c2ed0dfa 0x15fc2c3878103aa) (w 0xd7c47b888f195a 0x1b143fb836706b6 0x5b40468c2d0252 0x22a441289c51542))) (q (q (w 0x24bc4c780410466 0x38c4b288bf02b6 0x83c0fc80e711d2 0x1bf40988041061a) (w 0xd6420b413185da 0x1ec4655818706b6 0xb42c2837d0082 0x15240988005004e)) (q (w 0x218452488f4805b 0x2cc46e68cad062a 0x149c3ea836106ca 0x22ac4698aa10f62) (w 0x223c071891b0dd2 0xbb6098802d0016 0xc5443080f30fa9 0x116c590430d860a))))) (q (q (q (q (w 0x22fc20f8cc10996 0x246c3a8815b0ade 0x107e47488f70afe 0x7e45ed83ff06a9) (w 0x27140038005083e 0x2a7409081731402 0x4c4071802d0016 0x16a447782ed01ce)) (q (w 0x11d421743ff8082 0x2b445448d2b16ca 0x259c69e8b93061a 0x23bc2bf83ff11ea) (w 0xbb447b85a90b5e 0x223c48d86e90ea2 0x23a4098802d0016 0x2344454882501ce))) (q (q (w 0x16bc020402d8082 0xbb63fe88be8263 0x2cc2186c1f90491 0xffe5b28373057a) (w 0x23bc20fc5a90081 0x12762d488ee88eb 0x1aa2265c37d0c2d 0xef461d84b51a62)) (q (w 0x109c20c88bf07ce 0x1a644ac808302d6 0x10663fb8879151e 0x3a4550860706ba) (w 0x61c27487d50f62 0x23a416a817f030a 0x234c71d4549885a 0x282c24e45a19156)))) (q (q (q (w 0x246c3bc84ef0976 0x15242d088f70c0e 0x14022a4c8e90082 0x11b42c383050602) (w 0x309432186451662 0x13bc52684bb0776 0x22ac46988d1104a 0x1de4374888f11d2)) (q (w 0x14062a4800b1236 0x68667481a10f61 0x234c2808e3b11ed 0x234c0d045019156) (w 0x223c4778d0d1156 0x37343ea41a18a92 0x168648d86e90306 0x22fa2edcda90fa9))) (q (q (w 0x312c2138121161e 0x174c3fb8083163a 0x16843d881a10bb6 0x1a74386850109d2) (w 0x2c4478651125e 0x22ac469842d0a92 0x23dc3038b568343 0x234c27584bb12e6)) (q (w 0x23bc0d088e91156 0x304408341a1883e 0x2cbc3d841078342 0x1ec2083c475020e) (w 0x13ca23ac97d1b52 0x11d43ea4501830a 0x684083888f0a02 0x2a246008d3c88eb))))))))) (q (q (q (q (q (q (q (q (w 0x16a44778475085a 0x23a4098804111ee 0x16144a544758342 0x15260d084470f62) (w 0x13443fb8ac9117d 0x161628087d509ca 0x15242c2854909d5 0x1a74083888f08ea)) (q (w 0x12ec27541078ca2 0x5fc3fb88e9066e 0x22fa19bc5010faa 0x2c27983371eb6) (w 0xb420c43378c0e 0x13a40bf80e91296 0x1ec421688e905aa 0xcdc3f387d5088e))) (q (q (w 0x41c303800b0342 0x134417687f6805b 0x1ec401684ef09ca 0xcdc222844711de) (w 0x23a40d081070c0e 0x12c051402d81ce 0x33a2051c02d10c2 0x28c13387b10c7e)) (q (w 0x223c09888ab11a6 0x16cc01688610096 0x149c4a787d481cf 0x39c47a8d3d0cea) (w 0x223c45588d30b66 0x12c005891b0ea2 0x1274098802d10c2 0x12c05040e78082)))) (q (q (q (w 0x1f52050c02d10c2 0x14e418a86750a4e 0x4c447088ab11a6 0xb4430804b111e) (w 0xf6c5d941078b66 0x13ac31c897309a2 0xbe408388f51d6a 0x39c45588d30142)) (q (w 0x12c005891b0ea2 0x10424e802d10c2 0x23dc40884ea8143 0x2c48d87790142) (w 0x2184025841f11de 0x1042d688e9005a 0x1bfc2648a0a81cf 0x11b40e8853b0fee))) (q (q (w 0x39c2168ce91512 0x16b43d888e907fe 0x246c3bc80a304ce 0x28447b841f11de) (w 0x2184025800b111e 0x10409888e1005a 0x22a446888d31156 0x188c598402d904a)) (q (w 0x20d2020c37d0016 0x202a050c04b0b5e 0x28e02580fb01f2 0x1792073c3e70681) (w 0x1984358828f08a6 0x16445d487490e96 0x7411381df0b6e 0x90c63b83d300a6))))) (q (q (q (q (w 0x1cdc32889891a6e 0x1014554875d150e 0xaaa029c4f91c92 0x9746f1410784ba) (w 0x6861ae87d88263 0xa3e016846317c1 0xdca155cb6d0059 0xcc67942ed8bf2)) (q (w 0xb465085ed08ba 0x1f1c3e685f70bf2 0x125a19bc73d0fae 0x13ac67987c908b6) (w 0x190c3db84bb098a 0x1f3448d877906b6 0xcdc3eb86530f8e 0x194c4eb44198fb2))) (q (q (w 0xfc409c441f8fb2 0x2a842138ccd0166 0x1ee40a88083163a 0x2564328869d0f8a) (w 0x1e4c03f8189150e 0x13bc275842d0896 0x2a1c3bc8959083e 0xcdc20c833f1236)) (q (w 0x1f5c32987cf0fa2 0x29fa09cc5a50fb2 0x1e4a0a8c7c31506 0x2ba40c387b71716) (w 0x1de40a889d709de 0x194448d86f30d3a 0x1f043eb87d90ca6 0x117424b41398272)))) (q (q (q (w 0x17c20a8c4eb19e6 0x118c52d8d6d1d46 0x17e401681510066 0x1f1c3e681390bee) (w 0x175209cc7d70fb2 0x1e04019824b1b7a 0x195c5b6857d005a 0x1f3425d840f088a)) (q (w 0x12c3e187d70ca6 0x190219bc7d90272 0x1de418784f90b1a 0x97c1318b1f0982) (w 0x246c5b687811662 0x1e4c22787c90bf2 0x112c24b845b005a 0xcdc2758cf302a2))) (q (q (w 0x194c09c804b0f86 0x1f1c3e687b90fae 0x4e63e787d90b66 0x1f3427584450c1d) (w 0x1d1a12fc1390f8e 0xf9c07e8cd913aa 0x624387842b0096 0x35b404e86d90106)) (q (w 0x296c07188fb077a 0x349204ec03309a6 0x61c3de87c31d3a 0x38c04e87930b52) (w 0x18e417c803314b6 0x103c2aa8bf112ba 0x4e43ec87cd04be 0x2a6c665409d8b4e)))))) (q (q (q (q (q (w 0x169c19a81508273 0x97e3e387cd013a 0x38c2d4814d0f79 0x1f445d983bd0f92) (w 0x33cc268825f0b4a 0x53604e87c70f9a 0x89415d85fb104d 0x15ac2f287d70802)) (q (w 0x1d7c3198ccb0a3e 0x17dc4ac873713ee 0x2a4c54687210e3e 0x534246844f093e) (w 0x16943e884f907da 0x1ee45d983bd07b6 0x12ec3e7802d0f8a 0x33cc26887c912e6))) (q (q (w 0x97c04e87c70f9a 0x1edc1b387c0829b 0x1f442cb8129026e 0x1e4c04187c90b4a) (w 0x53426e84eb0896 0x116c1fb425f813a 0x1f34041825f04c7 0x1e4c21683b10f8e)) (q (w 0x53426e84eb0896 0x26ba04ec5a7013a 0x28520a6c1530b1e 0x1f0a12fc0331b7e) (w 0x49c3db42bb8c2e 0x1e4c38c833787aa 0x1f1c3e6838504ce 0x1f0c005809d0fa6)))) (q (q (q (w 0xaec17c8a8307ef 0x1e4c19b8e1e8577 0xe141fb82670f7e 0x1f4c3e387cd05f2) (w 0x246c37487c3013a 0x246c37485570016 0xcde3e0802d0016 0xe1630884ff1775)) (q (w 0x13ac6748e690f25 0x1f1c3e68385066a 0x16bc3de800b066e 0x1f2219ac09d0f86) (w 0x1a4c7298d250eae 0xcd43ec8d270dd2 0x1f0c2d787bd04b6 0x2743e983370f82))) (q (q (w 0x1ba415d87c0866b 0x10b467487008577 0xfd40a984eb0fb2 0x2743e987c70f9a) (w 0xaec19a83370f86 0x158415d43858ac2 0x33a470887928577 0x4dc15d83f509d6)) (q (w 0xe143e883170f92 0x2743e987c70f9a 0xcdc3e087c30016 0x11e46f442bb866a) (w 0x190c0938157166e 0x1f643db8d2714fe 0xcc1e684d109a6 0x1de415d84bb081e))))) (q (q (q (q (w 0xcd42b086e90d1a 0x1ee43e083370bae 0x1f4c3e687cb0f8a 0xaee3e1800b013a) (w 0x3e2219acf910fa1 0x16b43e843379c8e 0x391c4c681db1416 0x1f0c04e87d302e6)) (q (w 0x2dca1c2c7d90976 0x1c8c19c43f789f2 0x1d844978a9d0036 0x2c3e587b9005a) (w 0x1f1c4b983cd0976 0x13443e481290f9a 0xcc1c284e50f6e 0x1f2219cc38509a2))) (q (q (w 0x1f1c3e6876104c6 0x125c23e859e84c7 0x23c0ed85af0b5a 0x111c22087b704c6) (w 0x1f1c3e68aad19d2 0x13ac216800b013a 0x33c427742638672 0x98e15d833904c6)) (q (w 0x99c7348b250669 0xabc52987c88577 0x29c40ed85ad0fa2 0xf5467484410f6e) (w 0x194437982bb0f26 0x1f0c00587c70f9a 0x98c3ec809d0fa6 0x98e19c84eb085a)))) (q (q (q (w 0x41a157c4310f91 0x1f3c3de81bb0a72 0x12c3df85ab0b5a 0x2743e9865904c6) (w 0x98c59281a0820f 0x2743e9825d0fa2 0x41c04e87d3086e 0x2a240d042bb8fae)) (q (w 0x16bc3e78539086e 0x2743e982bb03b6 0x1f5c08387d104c6 0xcc15587d8820f) (w 0x13bc50a84bb12e6 0x1f1c3e6818712fa 0x41c3c941a184c6 0x98a083c7d70342))) (q (q (w 0x2bf43e441a186ba 0x2743e987d90caa 0x61c3c9817f0f6e 0x31f2155c1a104c6) (w 0x1a741558a150f06 0x1f1c3e68aaf0ca2 0x6843ec8655020e 0x61c3c9809d0fa6)) (q (w 0xe2c68e42ab84c6 0x1f1c3e68a1508c6 0xcc1558263020e 0xd643dd42ab8556) (w 0x1c6c12f838f0656 0x1f1c3e682ab09e6 0x41e0d0810704c6 0xaae04186eb0eed))))))) (q (q (q (q (q (q (w 0x1f4c3ec86550e15 0x13ac21681a1013a 0x41c27781870f26 0x23ec157410784c6) (w 0x1a541de89a90912 0x1e4c0938b1d1612 0x2fe40c387b70fb2 0x1f3412f84ef15d2)) (q (w 0x1f04131804b0f8e 0x3f20d0c42d020e 0x2ecc06584b51a62 0xef41f384910912) (w 0x34340938b0916a2 0x2ba40c387b70f26 0x684216809d09de 0x41c3e082630096))) (q (q (w 0x2c4c3ba844c8197 0x4b470f42af8826 0x1edc3e487d90caa 0x25f41ea8a1512e6) (w 0x68401680cb055e 0x12c3df87c70f9a 0x1f4c08387c104c6 0x195471c40cb813a)) (q (w 0x34ec3e484d10fb2 0x124424480e3089e 0x2c2434a83bd1352 0x10dc04181271dae) (w 0x12ec0c387b70f26 0x32c27584f31cc6 0x1f04131809d0fa6 0xdbc33440cb820e)))) (q (q (q (w 0x1f62157ce070343 0x28544b987c90256 0x7440c387b709de 0x1f1c3e683b11a1a) (w 0x98c02587bf013a 0x32c3eb81070f82 0xaee15587928257 0x1a74386812b19d2)) (q (w 0x1f340168651125e 0x32c3eb86590f8e 0x4ae04e87d3085a 0x1a7438681870575) (w 0x97c328892f09de 0x19643e387cd0256 0x32c3eb809d0fa6 0x3e4a095c42d04c6))) (q (q (w 0x4ac279817f030e 0x1f0406587d70cb2 0x2743e98263020e 0x4ae160802c8197) (w 0xa8a15dcc5f0059 0xa8e093830b1096 0x63433e8df1098d 0x6e40d9823b03f6)) (q (w 0x80c45088c91c62 0x12c0ed833f0da6 0x1054473423b8016 0x1a5c33982a28657) (w 0x5fc3f98dc701d2 0x2324005804b10ba 0x232c45184a11142 0x1f440c284a08547))))) (q (q (q (q (w 0x27a43298f2d0546 0x8cc00588750656 0xa8e47388cb1146 0x23b4329841511d5) (w 0xa8e47382a30b32 0x308411dc2fd0475 0x23c07484a5137a 0x1f443f987ad14ea)) (q (w 0x8cc0c2817f030e 0x2284464804b10ba 0x1954476835d10ea 0xcd600582a30b66) (w 0xb4383861119d1 0x12c42e82931c62 0xd7443a88a11192 0x232c19a84f30016))) (q (q (w 0x195447688a30b66 0x8ec17043398546 0x19cc4ba833905ca 0x3a40b886970d32) (w 0x12c42e8233011e 0x1954476835d10ea 0x8ee3e8800b0546 0x149c27780470505)) (q (w 0x23b419a823b0666 0xa8c2d986551d12 0x8cc00588a31196 0xa0e2d388728477) (w 0x1282151c2e30376 0x80c10d886b10e2 0x21ac41e43358476 0xcd427984ef10e2)))) (q (q (q (w 0x2c1ae823b0406 0xce601984ee866b 0xe164598653115d 0xf360d681a71451) (w 0x1862209c3570015 0x169c207441986b2 0x107a218cdd5083f 0x13bc4ae8431079a)) (q (w 0x107e19a800b06b2 0x2c209871b0831 0x19543d7444593a6 0xa244ed44538f6a) (w 0x6cc0dc846d852a 0x217a23ac2e305c2 0x2c02588650caa 0xcd420f844488f3))) (q (q (w 0x13bc4ae8430883f 0x3cb40da865510ee 0x8ec1018335083e 0x22cc32a88a6866b) (w 0x233432a88d8883f 0x111607481068863 0x317c32384c51179 0x1484142802d0aca)) (q (w 0x121c46f82e51da6 0x1276005804b0caa 0x23cc472825d1b6d 0x17dc39e849d093f) (w 0x18e431b8d8b0a6e 0x5fc38184790476 0x1cd43398695131a 0x114c04081710d2e)))))) (q (q (q (q (q (w 0x127619a800b030e 0x127224fc081093d 0xe2c1ab8619088a 0x6142cc847906b2) (w 0x218a24ec3350016 0x2c025885f0cb2 0x2c24e80aa894b 0x10e401d86f88157)) (q (w 0x5540ab807308e2 0x276c06a8123017e 0x63461082fd0336 0x6e40d9869703fa) (w 0x19fc34a868f137a 0x20407481710d32 0x11d4157802c8077 0x1a5c339803b05ae))) (q (q (w 0x3a40408171137a 0x1f8c3cf8c731e5a 0x5fc0c386550f82 0x21a4774821b030a) (w 0x2ac369886f10e2 0x8ec101800b0096 0x19cc151403b866a 0x20418581710d2e)) (q (w 0x10543e0879f13d2 0x8cc0058185030e 0xec19a823b0406 0x36ec32988e480e7) (w 0x6ec1ae84150b4e 0x1cc01d804b05c6 0x5c434b86730016 0xa1469640ab8102)))) (q (q (q (w 0x169c39e8dbb05ca 0x1a5c339804b06ae 0xec039808102e2 0x13e471640bf8016) (w 0x2c0258dbb11c6 0x16cc05f802d0b4e 0x2040b886970e6a 0x19c43a0803b0616)) (q (w 0xc1c11d81fd05fa 0x1cc1ae818d0156 0x2ae01d84150016 0x2fe1ca83971b89) (w 0x2c329835d11b1 0x35420a88d481ab 0x2ae039803b0156 0x1f5a06ac4150075))) (q (q (w 0x2c0c287d90ca6 0x41e0c281068247 0x2ac06a835d0245 0x2ae0058073066a) (w 0x16640c3841513d5 0xcd400580730156 0xd7443240738076 0x12c20a88630ca6)) (q (w 0x12c42680ab8016 0x3a408340d58016 0xcd401d80d500e6 0x556005823b0406) (w 0x3a40aa81850f81 0xec06a800b00e6 0xee11d8203066a 0x293c494890d1da5))))) (q (q (q (q (w 0x55628b82c680e7 0x55e432865310c5 0x48c4f5882301d2 0x8ee005804b082a) (w 0xb84151c0e90195 0x20411f86bb0ce6 0xb863178982858f 0x20412e8c210fa5)) (q (w 0xd7442642c7858e 0xbf6005804b0cc6 0x48c0408c2102ad 0x2c0c3804b13d6) (w 0x11e41638452860f 0x6140c38307082a 0x138402d42c78016 0x16e0058ce909e2))) (q (q (w 0xc1e472865511bd 0x12442f4852b0c65 0xd6424a4335891a 0x12c6c58619066a) (w 0xcd64e982c30016 0xcd41588d8b0831 0x274c161800b0096 0x295a19ac2330b62)) (q (w 0x379220cc63515ba 0x1a044c1834512d6 0xe2c20c84398436 0xdc4142803b030e) (w 0x43c06882c30562 0x11d6005804b06ba 0x11d4671805b0871 0x34430889bb0132)))) (q (q (q (w 0xdbc08782b1002a 0x12c19a835d06e2 0xb0c142803b0016 0x35c170821a866b) (w 0x26ec04c827b0832 0xdc408782b101a2 0xb0c01d804b06ba 0x8b400583890496)) (q (w 0x1c6c00542e1866a 0x8b4170861913a6 0xb0c0058335071a 0x333a19ac41505c3) (w 0x106608782b10192 0x2c0258a2906b2 0x1d221cc3350586 0x2c0c3c883b51c36))) (q (q (w 0x33406880c502fe 0x12c0878379001a 0x169c39e81a30586 0x36ec35e40758016) (w 0x27ac074830b0102 0x61c16381230156 0x55a055c00b0096 0x29f2062c00b0096)) (q (w 0xe4417c808f088a 0x2c6c880c50156 0xa1401d80750157 0xcd417084390b4e) (w 0x1d405582b080eb 0x12c19a84390b4e 0xb0c142803b0016 0x1cc6da407585c2)))))))) (q (q (q (q (q (w 0x367c0aa83e50b4e 0x8b413e8d211452 0x12c03a824b0712 0xb84161803b0016) (w 0x1d626884b280e7 0x1cc025835d0831 0x31e2039c2c30016 0x25d43398929158e)) (q (w 0xa4c1a286e10dbe 0xb2055c1bb0016 0xec06280ab1976 0x55628c873d00e6) (w 0x1a2c3f08a7b10a9 0x216442988651886 0xf94198832b0156 0x16cc01d804b02aa))) (q (q (w 0x17ca055c00b0716 0x32d41b68f6d010a 0x21c43cf83310d16 0x2ac0da886b10fa) (w 0x2ae005838b0592 0x27ac0dd80810695 0x48e20a8123018a 0x48c00580ab0721)) (q (w 0x111420340ab8076 0xcc462480170376 0xd5c1ac804b0666 0xec09180ab0722) (w 0x111417141558016 0x21412186bb0ce6 0x2a7c4f581bb1b22 0xe4417c8155018a)))) (q (q (q (w 0x2c09180ab06b2 0x194c47140ab8076 0x10542d3812391ca 0x55e0408a6e82ab) (w 0x13ca055c0ab02a9 0x2ac225800b030e 0x23b432988ea8157 0x68e19c802c82ab)) (q (w 0x6d624d8c3f09f2 0x236a158c5f50059 0x1ae450081b50d16 0x92c11d81231252) (w 0xf3406283850076 0x2c055828104ee 0x2ae2d3841502aa 0x15ba062ce2702d9))) (q (q (w 0x361c435412387d2 0x228c44b87e906ba 0x1afa0aac0ab0016 0x149c3dd41b587f6) (w 0x55c701801701d2 0x8ee0d7808f024e 0x2c0258c3712fe 0x3c0213bcec3196a)) (q (w 0x9dc25d84d11b0e 0xdac6cf8cb51d86 0xec1ae837106de 0x156213bc00b0156) (w 0x8bc0aa8973148a 0x69c25d84d109ba 0x2ac1b8827704fa 0x165c43a41558016))))) (q (q (q (q (w 0x90c4e8852f02ba 0x12c2d3808f036a 0x2ac1b8835d0076 0x189c17e415d8016) (w 0x90c35f898f013a 0x270a0dac00b030a 0x3a41418e030b4e 0x1f8204ec1bb013a)) (q (w 0x27406a879d02ae 0x6140c3808f036a 0x5540ae897b0942 0x2c025835d06e2) (w 0x9dc0d380ab0076 0x2ae268897a813b 0x29c76b865510ed 0x29e005817f00f2))) (q (q (w 0x356476865511cd 0x29a0aac937084d 0x1af435f8445131e 0x27423c803b0486) (w 0xd5c6c58ec4814f 0x274c005815d86b2 0xa4c1488b3e836b 0x6e40c581b510ee)) (q (w 0x229423c81bb060e 0x57443b422f87e2 0x15bc2b6822f068a 0x3544e9803b0016) (w 0x25a423c81bb060e 0xc1a0aec09d1402 0x27423c81bb036a 0x1a8c02b8c1c836b)))) (q (q (q (w 0xd1433e8a3d0526 0x6d443b8c870692 0x2294479815d0b0e 0x62c06a84310076) (w 0x11e40dd81b90366 0x5765008969013a 0x1afc4c7862708f1 0x195412e87d9047e)) (q (w 0x274229803b02ba 0x8fc12e867a82bb 0x114c0ae86b90d2a 0x27401d800b0096) (w 0x199c553861882bb 0x2c0c3835906ae 0xfb465b828a836b 0x12ec2a78155142a))) (q (q (w 0x13bc193898d0e1a 0x271c30c86b90d7e 0xe24116827b047e 0x107c4e9803b0496) (w 0x274005818701aa 0x8be32a88bc8373 0x9de06a83ed0516 0x1b5c33c879910ed)) (q (w 0x257c091870f0b72 0x17c40168277084e 0x10b4266848108f6 0xbe427784f30ec6) (w 0x61c0da81b90722 0x2c0dd830702ba 0x11e44e980730076 0x48e04e80d5083e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,14794586003383372562438),(4,1026919682631073927),(5,1572993),(7,1026919682631073931),(8,1121499123834839191),(9,1026919682631073939),(11,810742502202146832),(18,131950053294161),(22,1982578),(23,1094477526070321287),(25,16309264602),(26,1720455),(28,481935193276629009),(29,128651517878315),(31,62871559003791606865297543),(32,66528306077761),(34,1288149352678916118),(35,76472712425310316846645401),(37,1581239),(41,11693395901397533929811390012770551132068507861026),(45,42041460281032812967133261991372791937),(46,6494024117452704669832),(47,14698438842),(48,115460936196248),(50,1053962721878720659),(52,15906463915),(53,100616656707630),(54,8965694149300729634845),(55,1080966727188471920),(56,616567590331083663853393346754),(57,128654873993263),(58,139102919475354),(60,1135039057962737692),(63,1504258905759424519),(67,981884784526180375),(75,810742502202146831),(76,1026919683100868776),(77,9150449853955188408377),(78,132506855677999),(79,104581381609640745281486940),(80,127005874454574),(81,100615448510528),(83,623992507900815324155369275406),(85,16980336835),(86,9150422813657874776121),(87,9298239982621621100591),(95,22414909487),(96,1094503916765421707),(97,532528),(98,517946396431826966),(101,1245208),(105,7748434236364347834515),(106,1135039063197229162),(107,1117024659453255708),(108,131954281152568),(110,6789217058629136621718),(114,70374851690515),(115,7505387883296789250697935456788507),(119,14462490561363849658374),(128,8486322008206566809616),(129,1117024658647949393),(130,8855301913037010116633),(131,106115422756888),(133,1080964526017429616),(134,1080983769819512859),(135,102266796662930),(138,9150449853405433594033),(139,517519691585273118271856623762),(141,1085493966383014041),(145,76170960396566199091388430),(149,1139547610090487922),(152,563012083009314833),(156,576519582283071558),(160,16174833770),(164,73148646198845036336513074),(165,37783101309053013345042446),(166,9335174031210415161538),(167,120409610993820),(168,8966203113792178192578),(169,139104933011676),(170,183629179863054),(171,265738219356921873),(172,1117027412460847258),(173,576520133112717354),(175,8412701692593316241553),(178,58639654561377445085495434),(179,1360149213027319825),(181,3948013103322346209294),(185,3408064),(201,873790146729820294),(202,873792345753075846),(203,873796743799586950),(204,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(208,9335174031210213548212),(209,14631043186),(210,72544183072845150305345590),(215,107214464712872),(224,14462490573459618586630),(225,10847144912192706764806),(226,1288149352678916110),(230,133605830910099),(231,819750800968704134),(232,16107872413),(233,55012618834602977764950150),(236,1612345298024603689),(237,1425454),(240,16309198998),(241,100617193595030),(243,126455515504777),(245,1085492867542286493),(246,869295894494969993),(247,102816686727315),(250,40686628233238),(251,14698340499),(260,163425616307353245215308726278),(261,10994736874783114616842),(262,10994736881380184383498),(268,76473229078273864857125019),(269,1117024661466521658),(270,1053937981860438154),(271,1053944578930204810),(276,1026919682966642856),(279,1080983765994414170),(285,42041460201798001212791637657004621853),(286,11142342363015744405542),(303,1094500068609368258),(305,12886147096),(314,1932103070188789786),(316,3506368),(319,2351296),(325,1135035763588563019),(327,11585654277559653646395),(332,11289668611578937106450),(333,74962366987695600597663803),(334,282270278373146871828672757766),(336,8120705079),(337,10200997911),(341,183637635629073),(343,1139547611231715521),(344,124258908258418),(345,986404329086156979),(346,114859759901063630058913857),(349,124259512238194),(351,3357559653233391280150),(352,1139547611231699126),(354,7822248250200070234248),(357,64078972100324597892792456),(358,76171514204273412018962632),(359,14832279698),(361,1080969473349263407),(374,563016481593237611),(375,828762947891413043),(387,1135039062928793702),(390,792729752825872427),(392,2454419176951112886146214660423705),(395,1094503916833038530),(396,2028399433919380983149711151349784),(397,1135013219774988303),(399,9150666030035837517881),(400,869290946692645017),(401,1139547611231649965),(411,15503073345),(416,7505387856700126030729720984199195),(436,1441220608355999799),(441,68727262290027),(447,175934277034049),(448,96723215973969597569703984),(455,1135044011537178808),(462,195),(465,16376553667),(466,614088988508747883508341940279),(468,96723216136084338197930039),(470,15436849365),(481,9150287690829002579996),(485,126457260597382),(487,13577380161132188737607),(490,125357345972369),(497,8486367065094702358570),(503,981890284366463040),(505,1035953272581062850),(506,1121529913986040021),(507,109412398879118454434881627),(510,73148720008353628869181578),(511,8295822478326691569802760092524578),(512,1630361895557537869),(513,128657626194130),(516,8634112156672665083962),(519,126459139825864),(521,12550840449),(522,16712081537),(523,435806883542358030672054009992),(525,136905372475561),(527,138554572824705),(529,139104932995265),(535,15053052125886106181698),(536,138554572284005),(537,75264672270106851274195138),(538,262473513392673069347169959946),(541,138548129792015),(542,1974287),(543,1089987120515678387),(545,8892357580805304238225),(548,8929061902373466005673),(552,6368939089060275454118814315561000),(553,1135039057157431312),(555,1522266157712302098),(556,1522279351851835410),(565,1089990970819895442),(566,19109822904843713564198842739080888326),(572,138554572283958),(575,8633940996796946661425),(578,981870491076804751),(579,8855473083357954695207),(583,136903493427381),(587,15436759249),(588,517946396431851545),(591,623994323835069286799552725009),(592,1139543212178292896),(593,269901155141203033518137425948),(594,136355549028406),(596,100956448244176647748976687),(598,11142914389993918423082),(599,9335174031210079273142),(607,792356587177400500632945508400),(609,3408055),(613,532536),(625,62126769504303),(630,199027308986435),(637,194621209362531),(638,194621209395299),(641,16242229475),(642,16242262243),(659,1139536063070675089),(660,139103053611036),(663,119859250954267),(673,136905439707320),(674,1022419930287661190),(675,13282160193960348811304),(677,15053083657681976754216),(678,136905372786872),(681,1360149214235320362),(686,1080992019109970070),(687,74962293209714411527602344),(697,8929174493463661822102),(699,1139547611231822045),(710,277331515939561726010775109666),(713,12885286934),(714,8634112154473641828406),(715,58829979205646),(716,16980074625),(718,981890280205058075),(719,9335151511563212128460),(721,172627285393437),(734,1121502421430042769),(739,2029358046731238055953),(741,626471110534501579180253347979),(743,8486331036855090684078),(744,14765260881),(745,1085492867542261913),(748,59822521210098784730594229708680224808),(755,9150422813661632929850),(757,136123914217843328727649065152279419633670),(769,8892366596801256128712),(770,32438411804694),(772,13724936103172250435636),(776,1139544312495554773),(777,1139544311555612853),(780,9298239976027773534337),(781,1117027414004367540),(782,1135041812513587335),(783,1135043461982617780),(786,1116994972370346042),(790,1135040710250332316),(791,2176931999321182937105),(792,584378429263391017159820189743),(797,136904768422005),(799,1139547611030405333),(804,111230030706492458335535158),(808,3539072),(813,58829979230222),(814,175937363517505),(815,981886985562406939),(816,14351864145614343323654),(817,10552406904956309168182),(818,14499438098204019736582),(819,1135039059909247105),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,3449143),(827,15975961337305821478959),(828,3547451),(829,10552618574138192035887),(830,14315123789751604543522),(833,14499591230488700059682),(834,14647165183078376472610),(835,166029410197518),(836,96723216235200369813626927),(837,1085492869220286624),(840,7158178969948368552070),(841,3383583),(845,11677868097),(846,3547423),(847,14794739135668052885538),(849,3187043),(850,3186983),(851,3186987),(853,19194306586),(859,4722659243236857823246),(862,211692274780913678),(864,1292596872448065618),(867,3186995),(870,8634058116775201751104),(871,1974318),(872,15532703475857474396182),(874,1171591),(875,3547447),(877,55617339787114704177422384),(878,481935193276629006),(882,13208332681418425950255),(883,80273610948675),(888,129361814882706616601763866),(889,3547457),(890,3318099),(891,2028471242300489109506482273075206),(893,1035908187906162790),(895,15052993570294320398402),(897,1135044005765062684),(898,1080944184179867760),(900,1950121864529895450),(902,3514703),(904,157240564826126),(905,3187027),(906,886434588447054839993682411584),(908,828762945340530714),(909,136902151053472),(910,1094498968963309715),(913,3514715),(915,864759304283488283),(916,1116972981198831736),(917,1058466323049701515),(918,1053922586415644778),(919,702645112874147868),(922,3449191),(923,3481959),(926,15705358563),(929,136349106503695),(930,911196411547415071453704880175),(931,133605495488666),(934,33067857343278268256500813882572209388418291269666),(935,1859759),(937,13651153631026661179442),(938,1026935624744222865),(940,16645005533),(941,1139531116342124698),(942,3416435),(943,3449203),(944,70374851321870),(950,1441220604597829680),(952,3449209),(953,1666466566462398514),(955,19193315345),(957,139104932520117),(958,1135044011469906035),(959,74960485185570012660121622),(960,8590467120),(962,104580717454782197068726298),(963,3440768),(964,14295687315),(965,28723617905),(966,1504264402646474766),(967,100065222246415),(968,133605831188693),(972,777520040665255826518918438959),(973,64473683330876377718920003313610309666),(977,1085453831522942992),(980,1558295504352788539),(1006,114852565094406983399596124),(1022,508965587872096273),(1023,5132066196407620016681475903127746),(1025,819735405792378934),(1029,864771402066083904),(1030,13959954525),(1031,1094477526070411414),(1033,68916852234211894783967389),(1035,64080595611984007657504902),(1037,1558304301049856059),(1039,819740904289173527),(1045,1072111387911986405949902807054),(1047,1135006073687965820),(1049,136905573933257),(1052,76171514204273412019036360),(1056,16616688715104353277841031299877453839),(1058,14905446625006609326090),(1060,1117024657036812335),(1091,21269818397994202005245981552445440018),(1149,16309248198),(1150,13356357008817132494946),(1151,864786795631353905),(1152,196819561537603),(1153,1094501167986704578),(1154,9150233644884560453681),(1155,101167352135833),(1156,1360122824748253201),(1157,4612095881731566403606),(1159,13208413754460270542886),(1160,157236270161942),(1162,4722848400468722704410),(1163,13872496542763753201752),(1164,1035947773545725979),(1165,3383424),(1166,563016481593032760),(1167,4722884455657577693222),(1168,9335169515515353694236),(1169,100617260548153),(1170,8929260079446553149574),(1171,576522881690370096),(1172,11142297321521979711530),(1173,174242186223778157641141144502577655824390),(1174,1441214007528063023),(1175,3506304),(1176,981870489264152590),(1177,576491542320398358),(1178,601709890642776143012215996550),(1180,73148646198845033249505318),(1181,13490135175),(1182,157236270161934),(1183,11142315338119512449038),(1184,8412710713538748031121),(1185,11437526296992653131814),(1186,1504261105521311791),(1187,1080976074178035856),(1188,886401642377635721902182293551),(1189,14027399318),(1190,16979828865),(1192,1441220604597821493),(1193,837771247731761298),(1194,1121502421832769696),(1195,995401079087382592),(1196,3481935),(1197,9298194903193631940710),(1198,16174882976),(1200,8120705049),(1201,3357676760570014154766),(1204,3416379),(1206,76171477310752275358351477),(1207,8929061901823173116039),(1208,126456119541907),(1209,1139536064882999490),(1210,3481903),(1211,58639802162356030840946826),(1213,14765744323),(1214,13490462865),(1215,16980418780),(1217,1117024658647949328),(1218,4722830383870988599310),(1219,869295894897623185),(1220,3547439),(1221,9335079443522806939842),(1222,3416445),(1223,3514655),(1225,106115221545105),(1226,14315123807345938333762),(1227,139104933011640),(1228,9335137994166253543618),(1229,7416487435122425118868),(1230,824241204979908742),(1231,1597590),(1232,2176968032516785356826),(1233,2176963526167573512214),(1234,1139547611231699122),(1235,3383631),(1236,3416411),(1238,1139547611097219256),(1239,139104933011688),(1242,9187505471138766872729),(1243,1135039057694302232),(1244,995396683457306760),(1246,216198623187353614),(1247,9298023770806375309376),(1248,1035923583082487942),(1249,1035930179346415643),(1250,8590114830),(1251,16711983288),(1252,3481969),(1255,11806492703664302841873),(1256,8486484158686758821927),(1257,138555110064257),(1258,133605830647955),(1260,2028404384168011861222355525255174),(1261,2170465435547780508135207559380998),(1262,11142315338119445266446),(1263,9150639008432972570679),(1264,14698438810),(1265,3947868971642804027406),(1266,5111642644108036047927687804731526),(1267,13355960682153648021546),(1268,9150639005139001606187),(1271,9150638968851158327395),(1274,120410080764051),(1275,3481963),(1277,9335169525958969720961),(1278,1414193508872806426),(1279,131951059927055),(1280,3416427),(1281,1360182748199043086),(1282,576519580135342127),(1283,1080959577744744497),(1284,133606300934298),(1285,1711436585461702748),(1287,1026919682631098536),(1288,133605361270938),(1289,37783101309053011197304846),(1290,1026942225773822146),(1293,133605361115283),(1295,7084387452663326171179),(1296,8412710709141372993730),(1297,8634112159971199967296),(1298,16711614569),(1299,16710967353),(1301,1121499123901980838),(1304,1914056233065988110),(1305,11208409223),(1306,8486326530506415587462),(1307,106115221422129),(1309,8855306449626147848336),(1310,2028404386284037923462673126735878),(1311,986391134678147211),(1312,262473513392659557448776220682),(1314,1085492868750647490),(1315,1135044011537268948),(1316,1121499123834757255),(1317,1094477526070509718),(1318,1679520),(1320,1094477526070542490),(1322,15638012064),(1323,1139547611231699154),(1325,16309248150),(1326,9335169527061702992077),(1327,133605831123122),(1328,1094498968963555482),(1329,14315231909132372639788),(1330,16712106153),(1331,819750799357165583),(1332,120410617782426),(1333,98416760938634),(1334,4280162592939336482830),(1336,175929444278319),(1337,576511335945879578),(1343,175930249584696),(1344,8389140528),(1345,1116998272919207993),(1346,13356005721448725102666),(1347,3473536),(1348,563012083009781840),(1349,76473192009125538680750227),(1351,157234122432534),(1352,8590319642),(1354,900821639964467334),(1355,626472924218563573681246240962),(1356,1099011914909311159),(1358,8590147606),(1360,8590114833),(1362,15436759240),(1364,3408000),(1365,70372703944730),(1366,16979828881),(1367,1135044011537268957),(1368,1116992773347090489),(1369,247605539200129040543652315146),(1370,15638249682),(1371,8634067138824306352275),(1374,126457931694274),(1376,183633206394950),(1377,563016481593196636),(1380,1288079524898250777),(1381,130306826453197),(1382,136904768413865),(1383,13490380935),(1385,21475369008),(1386,544999334170386520),(1387,15638257814),(1389,626472622208501129054197973186),(1393,13208413754460270772294),(1396,14765531293),(1400,1139547611231781084),(1401,1053963273782313099),(1402,1558304301117038618),(1403,1080992019110232231),(1404,623997044361407791257462661287),(1409,9298276039463033012434),(1410,86447346507247450219020379),(1412,43985162944529),(1414,70372704010266),(1415,120960977158219),(1416,139104530301141),(1420,1679563),(1421,238052857880624),(1422,19193348113),(1423,576524531696156754),(1433,1292583126337929242),(1436,1121529914053157077),(1437,1558314197728321565),(1438,172629432950834),(1440,576519582283071502),(1441,120410483171473),(1442,70373106712624),(1446,138555110105300),(1447,13577380161132188672017),(1448,43985431379985),(1450,62127373238289),(1453,133605428519114),(1454,16309248205),(1455,127007687368839),(1458,123616834470152191827386402),(1460,7708172398800220013494626989596701),(1462,68727597850716),(1463,131955691249808),(1464,136904768495769),(1467,1622039),(1468,7748465776955439112338),(1469,1666466560019808338),(1475,8590147601),(1476,93696215596106098189680687),(1478,15089733922307694616582),(1481,1441220608355999797),(1482,175934276608065),(1484,1228883),(1485,1558314196654506013),(1487,9335169527061367455956),(1488,8966158076695788814540),(1492,307042983687456028022492430370),(1494,113652604392412726822567977),(1495,8929066404873044705419),(1497,133055538430150),(1498,1711436585998639196),(1500,15503401095),(1502,13289054361),(1504,1378133375638200343),(1505,1026926829188128907),(1506,8043429003210766630977),(1507,1228871),(1508,1630361895557636173),(1509,864770300876300352),(1510,114857250860134581490384954),(1511,102266259726474),(1513,1058466873409495179),(1515,15503646855),(1516,133053122240658),(1517,8929066404872709161106),(1522,13208413748962376736809),(1523,15503794326),(1524,133055538405577),(1525,133056410894537),(1526,1121502421899804825),(1529,819750800968704143),(1530,1117024664419311718),(1533,9187523510829667917998),(1534,138554908754132),(1535,1090000867967975594),(1536,1135044011537080521),(1537,136904701305001),(1541,136905506963669),(1543,1094477525197996179),(1544,13490135185),(1547,1338782651207984607975840436797446),(1549,136904701190297),(1551,133603750527158),(1556,563008783400542222),(1557,117269494144196338226946082),(1558,14942272563556993163270),(1559,1026942224498704541),(1560,1441222253865246745),(1561,122105197422654854925770786),(1562,102816485294234),(1563,819754099772031030),(1564,282280555164973319511150526504),(1566,66196437098682903925309578),(1567,1630361895557619754),(1568,106114214731921),(1570,601707171482019217629267410998),(1571,1121529913046163637),(1575,76472970792326687394119834),(1581,873796744135131270),(1582,8966135548799832473746),(1583,133605831172274),(1584,133605831172277),(1585,8966135553747634798738),(1588,73147133372170714242826386),(1589,1135039063399309484),(1592,2089335797133173826439968242941962),(1595,576487143736950822),(1596,11437499272096421175334),(1597,29922832695026112912244742),(1599,5132066196407472442720089462472873),(1601,1121530459848974488),(1604,8634058074443668545626),(1608,62127104802833),(1611,8590319638),(1613,4722830383871055749134),(1615,129207314784410),(1616,134156727894235),(1617,1080966175620202523),(1623,8412584591307564245127),(1624,564559297937638673671957897362),(1625,128655344099466),(1626,837768498281513018),(1628,864790096045736000),(1630,120409812025491),(1631,981890279064297536),(1632,1053962723422060682),(1633,139104597278893),(1635,1099011912761753775),(1638,1504261105521393678),(1639,16308682899),(1640,55919534564749182701256838),(1641,100617260753031),(1644,1974499),(1645,1135026967093182620),(1647,1135028616763613340),(1649,1121502421899878560),(1650,115460935975058),(1651,6494042137350181625991),(1652,1026937277300359313),(1654,13577348635934797389872),(1657,1085492869287542978),(1658,990912328639144093),(1659,8929260079450714431688),(1660,13355929156955920621615),(1661,76171477315281164491440278),(1662,136901480038553),(1669,7084373971557432877200),(1670,131955691233424),(1674,9298212923639857995875),(1676,1802321),(1677,126457260195974),(1678,136903292166328),(1681,14698152093),(1682,19193520150),(1683,175930249584688),(1684,1053963273782313164),(1686,9298276039463032750258),(1689,1310813),(1690,14020088512500852285469),(1691,13208386729564038815782),(1692,599232499111769452597506064552),(1693,1558296054712647739),(1695,9150639029324163661929),(1698,819740354534367366),(1699,76171477315281164759933111),(1705,8412557571359201657000),(1706,1026919682631073959),(1708,1135041812513841332),(1710,9298249016208954138736),(1712,128656887865482),(1713,9150404784419448447030),(1718,16309248135),(1722,1094477526137757831),(1723,68915671629080378624761991),(1725,136903225057464),(1727,2028374673607142817089751238328326),(1728,120410617364555),(1729,101167352135827),(1730,69823878640316744065187990),(1733,136904701386921),(1734,12953395353),(1735,106115221553305),(1736,106114684625049),(1739,133605361016971),(1742,576524531696025650),(1743,1053941280395296874),(1744,70374851567630),(1746,68916815309192502525001883),(1747,8412539554211376054410),(1749,119857236893723),(1751,8486484121854260568154),(1752,136905372278937),(1754,1035926881885814886),(1757,9150620988537844391975),(1758,133606300934345),(1759,133605361328329),(1760,68727060914268),(1761,28455182449),(1762,183623408468015),(1763,1288061932712206361),(1765,576510784042360857),(1766,1441222253865263129),(1768,14942159963120948363279),(1770,2040037),(1772,252231818252861462),(1775,138555110088899),(1776,14094327955),(1777,563012083009323025),(1778,157233317101585),(1780,19940793260981850140194676532354359330),(1781,13208337187768711438383),(1782,1914089222441812010),(1784,14351864159359312551942),(1786,4612203994514123972650),(1787,136905372393641),(1789,1657386792259166225),(1790,1396207697397170198),(1791,7708172342585058639872490431930394),(1794,1121530463741853896),(1795,136905506693301),(1797,14351864157160289263626),(1798,66524816007216),(1800,576522879072682001),(1801,21543215118),(1804,921139219441970303187357696050),(1806,8412706206090830020753),(1807,576523978181894170),(1809,13872496542763753201720),(1811,1292596318933803034),(1812,157233853874183),(1813,68727060570159),(1814,891425031574052344718489354278),(1819,132505916383377),(1820,70370489188366),(1822,136905573802137),(1823,1089998668676251814),(1825,720662262310920328),(1827,7583834159),(1828,576519582752784426),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1831,12282405030),(1833,157236270161967),(1835,2028404388097315963414624241598479),(1836,58829979476015),(1838,101167352037399),(1839,9335079443522135802001),(1840,14765203601),(1842,9150404801458388541468),(1844,70373106638865),(1845,76169411027718040785748122),(1849,75264229273503114548084790),(1853,1139516270451359802),(1854,1425423),(1858,1950129011758063633),(1860,1117024664687747178),(1861,9150404794861318774800),(1864,183623811121199),(1865,1080983767806246939),(1866,68916815340722098231640220),(1869,70374851567638),(1872,1117024663614005338),(1874,576519580135317530),(1876,101167351930931),(1879,119857237680263),(1882,139104932765880),(1883,4496506894),(1884,138851822372180542020913183647253517320198),(1885,8154420235271450837128),(1887,16711614645),(1888,74960116241692341310070841),(1889,810742502202245148),(1890,1080962878159519856),(1891,594245071879327059109264850984),(1892,986403777450582091),(1893,105564793733135),(1896,12359881541468409315402),(1897,108203104088588605979025455),(1899,157234122432526),(1904,139103456207016),(1909,10552672637127211581454),(1913,828762948695883823),(1914,68916815367747544286560412),(1916,837755302261776400),(1920,981883686357368922),(1922,157233317068817),(1923,1026927378205712529),(1930,16980336800),(1938,1135026965348057115),(1949,1090000315997306989),(1962,131957100691503),(1965,16980336848),(1976,1288079524361379857),(1983,10552672603038189838358),(1986,8486484144393913065499),(1987,106114751733806),(1988,1892398),(1989,7158178974346951868550),(1992,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57609180a709e5 0x13bc5268433071d 0x35ec0dac9c70c6e 0x11e44e982e305f2) (w 0x375451041b9883e 0x12344a584ef149a 0x29c0ae81b901c6 0x48c12186bb0ce6)) (q (w 0x27420f89d30076 0x18e452a81b4814f 0x107c05381850666 0x29e04e800b13a6) (w 0x10a2091cd8b0015 0x38fc11f83bd0b86 0x1b840d8897512b2 0xb4149834513c6))) (q (q (w 0x3b8461b8d9f134a 0x12c0918cb51d8a 0xd7404e80730076 0x2c053836b06de) (w 0x40412e848680e7 0x16c2091c243047e 0x1ce04e823300e6 0x30da0aec09d1ea9)) (q (w 0x154465a8ec30476 0x12c039851302ba 0xdbc1b8835d0076 0x1ce00580a706d6) (w 0x2c0c381571305 0x3a820abc09d0076 0x6d6096815d9e2a 0x25640aa83ed02b9)))) (q (q (q (w 0x55c0da83490dc2 0x1cc744821b01ae 0x2c053835d06e2 0xee047809d0076) (w 0x13ba039c08108a5 0x2760c384f31cbe 0x1862053c9fb0015 0x5560d681a70356)) (q (w 0x55e43b865510f9 0x5761d083ab1549 0x2a0dcc22f1185 0xf7c523422f9c0e) (w 0x13cc1d6840f04be 0x55411dc5ab09de 0x68211fc39d0076 0x12c160822f0a22))) (q (q (w 0x283c1fe41a18016 0x68438d8a4d001e 0xe7404e8a3b0076 0x8be0058233047e) (w 0x8fc117864d09dd 0x8be005823f06de 0x4b44d082f9138d 0xd7465a81bb0526)) (q (w 0x25fc45b88c70a52 0xecc0d381ab10b2 0x684016822f035a 0x2c025823f0b56) (w 0x134432741a18076 0x8be28b851502aa 0x6841178f150475 0xec2d2839d0076))))) (q (q (q (q (w 0x8be2d5803a8343 0xa4c1068059084d 0x1cc43a08e2d09fa 0xae434286710d66) (w 0x1cd44ac82e505c6 0x9412a824f0ce6 0x1af434b86991042 0x6ec0b88655137a)) (q (w 0x1cc18380e9093e 0xec2b1843108a6 0x12c3258c82804b 0x86464f40738016) (w 0x125c67b844d0a06 0x1cc2758d7b055e 0xdbc1c58eb5138e 0x32c11780250076))) (q (q (w 0x6840058187082a 0x3cec2e440258c42 0x324420e84a907ce 0x7e4093803b16aa) (w 0x21343ce825d0c5e 0x1464005804b10b6 0x8642d5885a8433 0x27244ba8959055e)) (q (w 0x16644268ed70d32 0x217c23c87e114ce 0x8cc025802510b2 0x2c0bf81870076) (w 0x2852012c1a1082a 0x274a0d0c0331b7a 0x9401d82198b4a 0x8fe32c87d28477)))) (q (q (q (w 0x22bc32c8141114d 0x9405341418ac6 0x9562d2803a849f 0x9401d8219049e) (w 0x8fe11f87d68433 0x26f427e85bf0a41 0x28f433e808b0d46 0xec2b1820103f6)) (q (w 0x22b446a82930376 0x1cd4185834911e2 0x1a5434b8dd912d2 0x268c143818f1b8e) (w 0x2fd40ea84a50376 0xd7410d81b5045e 0x8644a680d70016 0x1294074823b004a))) (q (q (w 0x1b4447841fb804a 0x3a40b8825d0d2e 0x61c4c180810b8e 0x12945fa81bb03f6) (w 0x8fc11780250016 0x9601d80250b4a 0x2c0c2804709dd 0xec0a0802513a6)) (q (w 0xee12a89d3014e 0x1c01382cf0231 0x26e405283e10092 0x2fb46c684ef09e6) (w 0x9401d8333030a 0x271c63f40258016 0xee01286ce804f 0x1132023c0251f21)))))) (q (q (q (q (q (w 0x29c2798d7b149a 0x9bc138838d0712 0x2c01281db04e6 0xb41428cc6814b) (w 0x1c9433c89fd068e 0x1344780812d15ea 0xdc476184bb0c96 0x76c0238d9f035e)) (q (w 0x2c1b7836b004a 0x27404a82488283 0x283c6aa800f0012 0x940ed814112fe) (w 0xdac1b781af014a 0x48438441418016 0x10342f184b50eca 0x100c2758027089e))) (q (q (w 0x108c023835d00be 0x363403985af0662 0x76c052814119c6 0xa4c2fb800b004a) (w 0x33da0d7c60b005a 0x6bc27584971af6 0x363403985af0c16 0x940ed80a519c6)) (q (w 0x2c0a083311d6a 0x258a0a0c14114ca 0x260c041810307da 0x16a46d58ea11d12) (w 0x12c233810f18be 0x1cf40a0835d06e2 0x264c22780470b5e 0x43e005802503b6)))) (q (q (q (w 0x940ed85a9014d 0x317c01c8ea0814f 0x1cf41ae804b12a6 0x40c0238e890b5e) (w 0x2c4c1802503b6 0x18440da805b08ce 0x43c1c585a901ae 0x11c1b8836f0742)) (q (w 0x76c0a080a7034e 0x17d201cc00b004a 0x1a544b48347050a 0x35c151812702da) (w 0x11c2d7873d06e2 0x5040538d910072 0x2c052802503b6 0xe601281db0b52))) (q (q (w 0x35c15181270189 0x29c6c883710076 0xb4052800b0282 0xfc42b840398072) (w 0x113c536405b840e 0x35ec55e85950f1e 0x150c6c585f7005a 0xcc40238a65132e)) (q (w 0x49c42c8853013a 0xdbc61b803b094a 0x12c01c87e106d6 0x3e2201cc00b06e2) (w 0x1b0458e40a5804a 0x12d427c844f0242 0xb42fb8ab519ee 0x299431c83af1632))))) (q (q (q (q (w 0x9c0398eb5095e 0xcc40c281870f3e 0x21d4025842319c6 0xdbc65a826f10d6) (w 0x1cf401281db06d6 0xe40528873008e 0x86a013c00b06ba 0xd7401c80270b52)) (q (w 0x9e005802503b6 0x274a01ccd2d0059 0x940ed80270b52 0x1ce2f7802c808f) (w 0x11a052ca5f0059 0x2762053c2d10c6e 0x6dc0df82071d6e 0x16b403d830701aa))) (q (q (w 0x92414382910b5e 0x6c40c58349068e 0x49c34a8dd912d2 0xd6403c81571b8e) (w 0x26dc151822106da 0xe445f682f90cce 0x11c005802503b6 0x9c01d843108f2)) (q (w 0x316005838b00f3 0x113c40d8c5f0371 0xd1c01682850bea 0x5fc38181271c4e) (w 0x16b406a874f008e 0x1ddc34a89a912d2 0x11e4151802503b6 0x1e40c2818708a6)))) (q (q (q (w 0x35e013803b0016 0x92462f848506a9 0x7a46ac85e908ce 0x18646418639156a) (w 0x35c0ab83590826 0x614023804b0e9e 0x9c01d807902fe 0x2c01281db018a)) (q (w 0x1e601281db0b5e 0x381c31b848f17f9 0x9c13586190cce 0x2c03c826f0076) (w 0x1e6023802503b6 0xe441378ebf0451 0x11c005802503b6 0x1e4115866702aa))) (q (q (w 0x126401640c5804e 0x2c2098e0702ae 0x35e0138479008e 0x20c0b58a090371) (w 0x18e42168d0d17fa 0xd4406a84eb0c6e 0x3a406b8379042a 0x6140bf8703136e)) (q (w 0x114c23c8047018a 0x1e411586671326 0x9c005802503b6 0x18e40d08542818b) (w 0x55420f804709d2 0x9c03c822b0cce 0x29c1144047818a 0x199c023839104de))))))) (q (q (q (q (q (q (w 0x2c01281db0456 0xec013815500f2 0x9607b833c8017 0x2c4758b411181) (w 0x32841598158804f 0x4a41ea87f88077 0xef4244844f094e 0x235c01381390e86)) (q (w 0x230447583ed115e 0x2c2d6892f0e46 0x39841ea8b04804f 0x263c01384370f66) (w 0xec4608033125e 0x23c43a788af11ae 0x30d41aa800b0b52 0x2414478402794a2))) (q (q (w 0x92c12485a90126 0x12c44881cb0f02 0x1c0138bd90016 0x22bc62d848c8077) (w 0xee01d872901a2 0xfdc023c5a911e1 0x1e60058a8713ee 0x23e403c85ad11d5)) (q (w 0x2343b040799182 0x15ac11284550412 0x13e41f68c3f0bca 0xd9c3fc85ad11d6) (w 0x2a1c3af89f700f2 0xcfc45688c10f0e 0xb4142804d0466 0x2c01d802711c6)))) (q (q (q (w 0x282c7648a848077 0x113c03a88f9008e 0x1d7c3bc89f70bca 0x13e43c3891b150e) (w 0xa1401d85ad11d6 0x2c013802d11c6 0x2c5c3402786aa 0x11e2328cc08077)) (q (w 0x22bc46b85d30545 0x1e6607802c809b 0x2232049cccf0059 0x29e449888b05da) (w 0x31600587811119 0x3560af80331cc1 0x2a4206bc42d1759 0x2c64b41038016))) (q (q (w 0x249a09cc1db021f 0x69442a41418016 0x55e005892e82ab 0x2a820acc00b1389) (w 0xf0c3fa415f8016 0x69669f88e682d7 0x11420d7c7151119 0x6d60ee829305f6)) (q (w 0xb20dbc4630059 0x17c401641b9854a 0x7ee27f802c83d3 0x1412100c5d70c35) (w 0x2c1c342078bae 0x86e2eb846a8433 0x18a2114c60b0059 0x2c315422f8016))))) (q (q (q (q (w 0x8fe22e802c8477 0xb2127c4610059 0x17a4016425588d2 0x9ce00585c484df) (w 0x190213bc00b0c89 0x2c321427d8016 0xa0e154802c8503 0xb2143c60d0059)) (q (w 0x2c1c142a5855a 0xab600585cc8553 0x291a157ca110059 0x298401642b38bae) (w 0xb0e581802c8583 0xb2163c00b1265 0x292c01642c995e2 0xb86588802c859f))) (q (q (w 0xb217ec6110059 0x175c5cf430796ba 0xcae2eb8bb2864f 0x246a19acb390059) (w 0x2c32843398016 0xd2e0058786867b 0x2a1a1b8c00b1551 0x1e4401643798016)) (q (w 0xe160058a9c8707 0xb21c3c00b16d1 0x175c5f543899816 0xe3647d802c8717) (w 0x2fa21c7c5d71801 0x175c56d43ab8bae 0xf7e0058c30879b 0xb21f2c00b0d6d)))) (q (q (q (w 0x318401643e998c6 0xb362eb82cc87f7 0x31a21fecc470059 0x175c5d744038bae) (w 0x104e622802c880f 0x247a20ac5d7155d 0x2c58f44198016 0x107e4d2802c883b)) (q (w 0xb2211ccc70059 0x35b401644319a8e 0x10e6650802c8867 0xb2222c5d71ab9) (w 0x175c4b644539aea 0x117654c802c88ab 0x1872230cddf0059 0x317401644638bae))) (q (q (w 0x11a66cb802c88cf 0x3732235c00b1619 0x282401644758016 0x12066df802c88f3) (w 0x2ffa242ca5b0059 0x2c6ff448f8bae 0x12660058a04892b 0xb224ec00b0db5)) (q (w 0x184c016449f932e 0x12a62eb8af8894b 0x31da260ccfb0059 0x2c4e744c78016) (w 0x13760058c9a8993 0x387a270c00b1555 0x175c69c44e98016 0x1406005893089ff)))))) (q (q (q (q (q (w 0xb2281c9030059 0x175c22445058c5a 0x14a62eb89388893 0xb21fac3f50059) (w 0x2c378452b8e3a 0x15260058e9a8a87 0x15ca2a8c5d714b9 0x175c49245578bae)) (q (w 0x15862e5802c8ab3 0xb22b2ca1b0059 0xcc016456f93aa 0x15ce00589848067) (w 0xb21c0c00b0701 0x2e84016458596b6 0x16460058a728b1f 0x1b22cccc1f0059))) (q (q (w 0x20e2036c02d0016 0x2c58d45a18bae 0x16de2eb8e3e8b63 0x2d122dcca510059) (w 0x2c41545bf8016 0x17162eb8cf68b87 0xb22e3ca570059 0x26bc01643a38746)) (q (w 0x15de2bb802c8b93 0x221a2e5c5d71ab1 0x2c6e545cd8016 0x17a600587608bb7) (w 0x56a2f6c00b1c91 0x2c71c415b8016 0x17c600587188bdf 0xf3a0a4c5d70291)))) (q (q (q (w 0x203c01643cf8016 0x17d62eb8bda8be7 0x3842303c00b1b39 0xbc016460b8016) (w 0xc8e191802c805f 0xb218bc3170059 0x2c5a7460d8e8e 0x184600589148c1f)) (q (w 0xb2309c00b1b41 0x73401640c18182 0x12fe00584be839b 0x39a2257c4af0059) (w 0x2c75246178016 0x186e005892a8c33 0xb2038c0710059 0x175c4b7429b8536))) (q (q (w 0x54e0a9802c8c3b 0xb2311c9350059 0x2c74241e183c2 0x10fe2eb843e8c4f) (w 0xffa072c00b01c9 0x2c02943ff8016 0x5460a8802c80a7 0xad20a6c14d0059)) (q (w 0x97c016400b8016 0x6860d0802c84bf 0x280a016c0d50059 0x3a2c3d040d591fe) (w 0x175e4a08e60856b 0x19f41a1822315a5 0x1bcc18082fb05b2 0x2dbc10d43438cf2))))) (q (q (q (q (w 0x22244f388828c53 0x131413a81568c57 0x18b64d4837084eb 0x8ea317c1b71981) (w 0xc0c26546358bf2 0x131424a83488c83 0x17dc1404349825a 0x190e55885be892b)) (q (w 0x37b2322c293058d 0x15b2323c37909f2 0xde44fb815b1b5e 0x21d420c88728c9b) (w 0x194e0c282a28ca3 0x213232ac5391a6d 0x195e43a88731da6 0x196642782930291))) (q (q (w 0x22244458ed3109d 0x217c18186448ccf 0x1842322c88d0fa6 0x4841c246118526) (w 0x19d6176885e8cd3 0x17e45da84a304f9 0x19fe3c786128947 0x6dc20683171a51)) (q (w 0x37c70e440d8b0a 0xcf2021c043185e 0x23c2f740df8d3a 0x1a1637482a88d03) (w 0x1a3642c885307a9 0x10a4347c3bd0655 0x134c26f878f086e 0x217c34684ef0f3a)))) (q (q (q (w 0x10a642f878b0e1a 0x213c3ce826715a5 0x1ba4214817f02fa 0x10a642f88650672) (w 0x1d4417c8a250559 0x99c19c86430b7e 0x1e744278179085a 0x2ab457484ef09d6)) (q (w 0xab642f842909ca 0x1c34275842d0555 0x5843ce8157131e 0x216415681eb0d1a) (w 0x269c155416190a6 0x134c01941eb8d26 0x33cc19a8150855b 0xcd64298859055a))) (q (q (w 0x13ba214c6930d09 0xab427744df82f2 0x584156464382c2 0x1a5e0f586e88d0b) (w 0x13ac418842d0992 0x214c42c81510b5e 0x1e740b08a830d0a 0x5e40bf884f0d1a)) (q (w 0xcd60b083350c86 0x99c0bc86970701 0x10dc321817f109e 0x1a343ce833510be) (w 0x86451386488703 0xe040f586e90ea2 0x190c0bf884f04ce 0x1e7419a885f086e)))))))) (q (q (q (q (q (q (q (w 0x1cdc1bc43358d1a 0x33643ac84388703 0x119c2b784b28993 0xb541b28cd9036e) (w 0x155431944678992 0x13641d18a970993 0x6ac23383230452 0x13244c542298b36)) (q (w 0x49c27443a38356 0xd941d187e910d6 0x13721d1c4db0452 0x192c1d14467810a) (w 0x132609084e88747 0xe841cf886b096e 0x4842278c4e896f 0x195c14984e90bc6))) (q (q (w 0x14dc2aa85a903b6 0x1cd42fb81ab05aa 0x169425b834b0ebe 0xe8c1b28cc30b4e) (w 0x126431844d98452 0xb54149865915a6 0x219c30b879e8c63 0x110c2d481db0c62)) (q (w 0x1bcc25b84d90baa 0x17dc30a85a5067a 0xd9466185a7045a 0xdbc2cd81ab0746) (w 0x26c26543a38452 0x237225bc8670887 0x12644f4888b1712 0x19e425b8293068a)))) (q (q (q (w 0x16940ed833d0dae 0xd941b782d50b52 0x8a62d382290746 0x38621d1cdeb1111) (w 0x19c43b387410bb2 0x136617d83010d3e 0x21bc40285d98996 0x1cd4110863d0b66)) (q (w 0x18561b2834b0ebe 0x188430a83650811 0x18561b78e7b0b4a 0x12da318c4cb10cd) (w 0xd9443944b786ca 0xdbc16a84b70c2a 0x190e7c284e88c2b 0x22d42d28c8909b1))) (q (q (w 0xd14182812d031a 0x18f42d982a913fa 0x19e437982930442 0xd2c3af8735067a) (w 0x8a41ba86150c86 0x220c09684e8868b 0x1854114836f068a 0x136427c87f2825b)) (q (w 0x1fb426585a5060a 0x190c09687db0fca 0x18541a587350ebe 0xdd4110863d0b66) (w 0x4b62d3822906de 0x1752114c5770645 0xb542cc8a450342 0x4b42cd82e10356))))) (q (q (q (q (w 0x33ca0d0c22d067e 0xb5419f81a10b32 0x4b42cd82e10356 0xb540968229096e) (w 0x2a5475d412d86de 0x40a0d0c4830232 0xcbc00742298252 0x16dc444400f8652)) (q (w 0x14dc06a878d0a3a 0x55c0a089890e1a 0x20d42d982d3067a 0x1212170c7a1086e) (w 0x3261f482bb0192 0xb0c31c8b7909e5 0x29a41dd848109a2 0x214c23c82c10966))) (q (q (w 0x32415d82a5036e 0xaea160c8590e7a 0x6dc06484b3069e 0x200c39582c08647) (w 0x121453484330b1e 0x32415d82a5036e 0x10cc20942c190b2 0xb02194c0c9028e)) (q (w 0xb0619183290706 0x124c1e383c90a05 0xe12191c1b710a6 0x484191832981c6) (w 0x1212191c1b70966 0x19c1918803018e 0x19e0db85850966 0x25642eb878d0f39)))) (q (q (q (w 0x33940478a8f0d32 0x1cac060884d0fc2 0x15d430680c71006 0x14c442f88310e7a) (w 0xef40718cd90e9e 0x19c219838d090a 0x216442981b70582 0xb061de878c80cf)) (q (w 0xaa2191c0e30b85 0xbb4417432f860a 0xdd60538890868b 0xdda1e3c4d112fd) (w 0x6ac0d6897f09ca 0x1ba417c892c86ef 0xce40ed84ff119e 0x32e42d685a50b56))) (q (q (w 0xf260d581ad034e 0x9642ea844b002d 0x6ac0d381ad0496 0x96c46785150a26) (w 0x104e216827287d3 0x1444235828500e5 0x86223cc1370a2e 0x16a412585cf05f2)) (q (w 0x2c7400b844b0abe 0x69c65c85150766 0x232a240c1ab035a 0x69c1e48377068a) (w 0x120446781ab035a 0x55c4c783390dd2 0x235c23c846b050a 0x232a1a2c871026e)))))) (q (q (q (q (q (w 0xd1445b437785da 0x16b434d43459baa 0x69c0d58cb90793 0x1a3c5714479835a) (w 0xee423c88cb09f2 0xd2c39a8dd511ae 0x144428b834508ba 0x6b40d381ab1b6a)) (q (w 0x32e41f486ce868b 0x11760d581ad034e 0xbe418a811b0f99 0xd14467845d0432) (w 0x375446b833d0de6 0x6ac0d681a71972 0xef44a288ca8237 0x9040d885350b56))) (q (q (w 0x25642898511011e 0x76c1f4837912ea 0x69c65c811b0b5e 0x46e45b81ab035a) (w 0x6b417c89c71d81 0x32e426581ab034e 0x46c0d581ad034e 0xd1617c85f08237)) (q (w 0x76c46785ad06ed 0x32e406183e908ba 0xf1c4178dd511ae 0x144408d85170872) (w 0x46e0d581a7035a 0x132a1bbc4d319e9 0x3ec30e43e985f2 0x16b471581da88bb)))) (q (q (q (w 0x12061ad87ee88f3 0x10e2233c25d08cd 0x6ec28b85111a6e 0x120e08d804b10b2) (w 0x2b0a249cdd511ad 0x10e40c388d7101a 0x10b42dd80171baa 0xf9c467842708ce)) (q (w 0x145c288857b0b4a 0x13741bc89590a2a 0x16ac6da857303f2 0x6b40d581a7011e) (w 0x46c025885903b6 0xf045bb861a896f 0x216444c8815077a 0x36d42b181db011e))) (q (q (w 0x6ac08d804b0b56 0x233a26cc1ad034e 0x3a4421685c10baa 0x1cd428a85130a46) (w 0x6ec1bc89590696 0x23c42c84dd0496 0x13fe08d804b03b6 0x22dc1e384b7105d)) (q (w 0x16ac6da84ff09b2 0x12de0d581a7035a 0x146c22a846d0bc1 0x6b424184390a82) (w 0x6ac28b81a70a22 0x1cd442c88990a0e 0x46c025834b0ebe 0x11566ea88d70782))))) (q (q (q (q (w 0x115445b8b3b0901 0x2774438835d105e 0x21640dd857309fe 0x6b40d581a7011e) (w 0xdc44d4833d1312 0x232c08d804b03b6 0xd6c20b4455896e 0x9744388017030e)) (q (w 0x9044ee80050496 0x6c40e78bf30052 0x26240d681ab011e 0x12dc46581db067a) (w 0x115446385a7119e 0xa60d3811b0096 0x20bc25d87dd0871 0x22dc0c383c709e2))) (q (q (w 0x1e3421683ed002e 0x14d41de8e911b8a 0x169c24988cf0052 0x12dc4658455118e) (w 0xce41bc877912b2 0x23c28985170a22 0x76c0d681ab034e 0xa62d780178236)) (q (w 0x92420b835b043d 0x46c00b81ab04e2 0xdc018802b128e 0xedc1d983cb000a) (w 0xa601485b30ac6 0x16cc1db83b3128d 0x24402e81d28063 0x3c407a8113102e)))) (q (q (q (w 0x264c138833b0922 0xedc1d980290062 0x5c025889b0772 0x6b40d38dd50236) (w 0xc62d480168053 0xa40c282a302b1 0x233c08d804b10b2 0x16b4465405d8062)) (q (w 0x5a02ec01700ba 0xa446740178b5a 0x5e00b88cb0062 0x17400b8187012d) (w 0x46c0d581a7035a 0x5c0558526802f 0x1ec07187108053 0x244409b8b328063))) (q (q (w 0x2465038ad280bb 0x7b208dc2f905e1 0x1407e811302ee 0x5c5e141138096) (w 0x6ae10d8032834f 0x3a089c113034d 0x5dc089811f06da 0x5c025800501fa)) (q (w 0x3f40bb84ee801f 0x3c0b1804b000a 0x3e07185ee800b 0x3a089c01707a9) (w 0x5c1dd400f811e 0x58e00b8972823f 0x29120bbc0171315 0x5c00941a7802e))))))) (q (q (q (q (q (q (w 0x2600b80088027 0xf320d6c0170ffd 0x5c04c41cf802e 0x74e00b8cb08133) (w 0x33a20f6c017195d 0x5c679421f802e 0x9c600b8d5284bb 0x369a19dc0171aed)) (q (w 0x5c6c2436d802e 0xede00b8f068767 0x283a1dcc0171b49 0x5c3aa43bb802e) (w 0xf3600b858e878f 0x30ba1eac0171429 0x5c4da4455802e 0x120600b8e9488db))) (q (q (w 0x1282207c017081d 0x5c4094483802e 0x128600b86028927 0x3bd225bc0170ba5) (w 0x5c29344d9802e 0xfce00b83f289ff 0x2662283c0171aa9 0x5c0384511802e)) (q (w 0x144e00b868a80e3 0x2720a6c0170299 0x5c2eb409d802e 0x54600b81508a2b) (w 0x97a016c0170059 0x5c2b0425f802e 0x5e00b80428a2f 0x10e03982d10071)))) (q (q (q (w 0x132c06184771bd1 0x28aa168c3731b82 0x6a60d4831d0676 0x2fa28dc2db0b7d) (w 0x17b205fc1570e1a 0xe6c1cb81db0406 0x6d4693451d90d2 0x169445041b594fe)) (q (w 0x2fe05f88368a4f 0x14c61cc83970f51 0x20dc0dd83810a49 0xe542d3889d0b52) (w 0x18b429845358736 0x16d42d684ec8a63 0x25644fb851f084a 0xe541a583790e6a))) (q (q (w 0x227405f839b072e 0x3d6a29ac535114a 0xe5c1ca8425085a 0x2fc2d785348abf) (w 0xf5418b8af28a6b 0xe340fb83c50dce 0x21441c981b716be 0x157c45841f78a6a)) (q (w 0x1ccc3868a01150a 0xe5c1ca8ae30e72 0xe362d488a50736 0x1344164857d09d9) (w 0xe6c1cb8a851162 0x130c42842c99142 0x22b41648a010a6a 0x16a445288a1071a))))) (q (q (q (q (w 0x2fc2d681f7113a 0x6b626a81ac83ef 0x149a164c74f0861 0x13aa1c6c5a90a3a) (w 0x542218c1a70066 0x29421844c38066 0xe3414185a50e7a 0x14d442883930b4e)) (q (w 0x3b44212438d83ee 0x13ac0a9842d1162 0x22941cd8397072a 0x22840fb8033071a) (w 0x96c1418ef28727 0x21fc1c985ad106e 0x229429a88510096 0xbac2484425871a))) (q (q (w 0x16b42d589c1006e 0x214421283250726 0x38c0fa40378a6a 0x16b441b803705ee) (w 0xa0c1cb83950726 0x228201bc53510a2 0x2b8c542889d03f6 0x129c390873713ee)) (q (w 0xe542f984c10242 0x22941cc839b072e 0x14d44288283071a 0x22544588037115a) (w 0x25843e241fb83ee 0x12c43f81fb01ee 0xdc456853510a2 0x145c0fa883683f7)))) (q (q (q (w 0x3ec07c86e706ce 0x14d44288397072a 0xb3a175c0e303f6 0xd9428343938a66) (w 0x7940fd8393094a 0xbac167828305e6 0x2b020f2c53510a2 0x227457187390e1a)) (q (w 0xe5c1ca803303ca 0xdc45681f70736 0x225201bc38d114a 0xdc43481f70a62) (w 0x1cd40208900806f 0xe641cd841d0696 0x14d4428804b10fe 0x106456889d006e))) (q (q (w 0x10405fc5af017d 0x240429b86328083 0x10741a585f70e6a 0xe641cd80bf113a) (w 0x47a01bc041006e 0x4d40b74041878a 0x87c27540bf8112 0x7de524800883cb)) (q (w 0x71c0ed800f059d 0x114c0fb80090592 0x38c214816c801f 0xe840c9899d0236) (w 0x4842a2880b0562 0xa0c025813f0276 0xd9c1af8363001e 0x9b4673400f8242)))))) (q (q (q (q (q (w 0x71e58e87aa827f 0x21da0fdc2670b7d 0xeb4259426d80de 0x116c10f42c988b6) (w 0x96c1298ba885d7 0xda4478438d844e 0xe4e479888d10be 0xe5619c86e90d11)) (q (w 0xf44117437d86fa 0x7da117c53f0a3e 0x1a419341f78352 0xe5e1a284ca80d3) (w 0xe66748870d04f1 0x5e472181f10231 0x51c38241f181b6 0x16b473e439b828a))) (q (q (w 0xf4611b8ed6875b 0x55c06284e1131e 0x28d2212c7f510ee 0x31c00384318466) (w 0x14ac3a781db019a 0x7744208ed6819b 0x3144c7828d0446 0xe1423584e101b2)) (q (w 0x21dc466882102ae 0x334062c0370fea 0x51409080b10096 0x132443b40cd827a) (w 0x336066885f028a 0x24e06680c70125 0x263c76b808f1f11 0x1fd40a2887702ae)))) (q (q (q (w 0x3e42049c093027a 0x122466083bd03ea 0xf9c006848501c6 0x31e12a80930972) (w 0x3782066cca308d5 0x328c06240d181a2 0x277472b84c6818b 0x4f601b837912ea)) (q (w 0x43c12ac0e30919 0x114c61e81da88a7 0x3442328093001a 0x130627c88e688a7) (w 0x1d6c6c18b9511e5 0x2c4025888d018a 0x1ba423280d10126 0x131e22980c70672))) (q (q (w 0x5ec33d898703b5 0x19143fa87af05f2 0x3a46e38777058e 0xa4c0ab898f0fa6) (w 0x36c066417b90be 0x217c149817b01a6 0x114c43b8093098e 0x24e23280d1018e)) (q (w 0x184a063c25f09dd 0x217a066c7af0106 0xca417940d38c82 0x5ee19788f081b7) (w 0x43a229c10d072d 0xe5c44644c781c6 0x21dc049810d0096 0xdb407181588993))))) (q (q (q (q (w 0x1bc0ed8355011e 0x34264813b054e 0xdb617c82a88277 0x13ca264c015076d) (w 0x390c0f8804907c2 0x1c0bc84c901e2 0x217c151815e8093 0x44c02487af0276)) (q (w 0x3a4c1c24049802a 0x7c604980490277 0x38c0c183c709e5 0x17a20f8c1f10546) (w 0x22f40f887af0106 0x7c604980490fea 0x3a4c45e84bb0b21 0x123422780930092))) (q (q (w 0x7c442f800d0216 0x543c481e50993 0x2c2226ac1f110be 0x13241de84eb085a) (w 0x42c26a87af0922 0x3a4c00681f110be 0x1132024c0930092 0x29346bd8287043e)) (q (w 0x6141998e3d09e6 0x7c6078848c8217 0xa264c03713b5 0xdc3364003806e) (w 0x13b601b866e89ab 0x1bfa28bc0371329 0xdc330451d806e 0x14ae01b86648a4f)))) (q (q (q (w 0x2e32298c0371859 0xdc1044533806e 0x14d601b8c708413 0x382a29fc0371ba1) (w 0xdc6f84545806e 0xa7601b829c8abf 0x17aa2b0c0370b99 0xdc2174577806e)) (q (w 0xc4601b8310885f 0x14a2bdc037182d 0xdc2514053806e 0x2b241ad87f4806f) (w 0x3e00785b886b7 0x10a607184291a49 0x10a41548e130be5 0xbe426382f28853))) (q (q (w 0x22340ed808f0852 0x10a6025806f0506 0x1c1209cc5af0271 0x11a41aa44a38092) (w 0x14071813b0736 0x3b12002c4a3001a 0xa9407e83591b1a 0x1602580050372)) (q (w 0x41c006c0c709e5 0x1f4a063c8a701fe 0x22f442f80c706b6 0x1214063c157131e) (w 0x31a002c04b000a 0x1600284330096 0x76c2dc89e5147d 0x1c140fa846900c6))))))))) (q (q (q (q (q (q (q (q (w 0xf9c2448433077a 0xddc04984b900ea 0x38c3348005036e 0x10a40694063890a) (w 0x16002888d0fa6 0x398421682ab0f5d 0x55c4c7870d09d6 0x1603180050066)) (q (w 0xfca031c04b0805 0x12c33140c782ba 0x41e055851081a7 0x219c3f280df1dad) (w 0x4ee09384e081bf 0x2174445836911d5 0x18443cf41f591da 0x5bc6f28a670f5a))) (q (q (w 0xa960ed8157131e 0x23b21adc29505c9 0xdde41688d90ac2 0x3221cdc1b70965) (w 0x2f1c48743f3839a 0x15ac11282088807 0x34da112c3ed187e 0x48408143818702)) (q (w 0x11a609b81028853 0x19f2212cca30849 0xb641c244898a8a 0x287c44544a388d6) (w 0x131e21489e08973 0x16bc11585ab0439 0xe841a682b0843b 0x191a115c1950332)))) (q (q (q (w 0x23c2b9451180a6 0x87437d81f90ad7 0x154c382458583b6 0x154e025880b0b4a) (w 0x15c41f684c7112d 0x25d42a9872d09f2 0x214c37d837913ee 0x87411581db0b0a)) (q (w 0x225a263c1f9032a 0x17b445983ed0156 0x1cb438284f91bea 0x8ac26385ad0b52) (w 0x87437d819503f2 0x6542d68cb2832b 0x53a0cac195179e 0x6520a7c97b09b6))) (q (q (w 0x560b28cd3002a 0x5960e481f30b6d 0x18220e4c3df0531 0xf0421541f387be) (w 0x4dc433421d811a 0x1ba4197422b9106 0x3be29580ee87bf 0x2fc49e8911011a)) (q (w 0x131e074810e8857 0x136e26983ab08a9 0x18845b684c50785 0x13cc26d82ac8787) (w 0x11541d582ac898b 0xe7426284ee88ab 0x5ae0b587fa898b 0x136628a835909b1))))) (q (q (q (q (w 0x136429786811f11 0x38c20785151b1a 0x25f427984ef078e 0x6640cb8038878f) (w 0x136639e82c2881f 0xe6222ac45509dd 0xe9447c44db877a 0x33e067821a874b)) (q (w 0x9f2295c24903b5 0x19c428e45538bf2 0x115622a84f28ae3 0xf32299c08d0a65) (w 0x17b2038c0710762 0x150a02bc05500ae 0x83c0ed458581c6 0x163e26a86ae841f))) (q (q (w 0x1c1206ec32d01b9 0x149c39d40938126 0x22f4066826c865b 0x9b65e288c2819b) (w 0x16c43d082c105c1 0x6c40ab870d0cee 0x26240ed82d30482 0x1ba40da42c1867a)) (q (w 0x6d61b889690672 0x2b4c15482670569 0x13f4276873085c3 0xfb4072852689fb) (w 0x2fc42b885d0a2e 0xa8a28bc157131e 0x218c3a1859189fe 0x215c21a459b915e)))) (q (q (q (w 0x13fc55882a8886b 0x13fc3cf45b58f1e 0x16ee0818f888b6f 0x21da234c4691f11) (w 0x11a623485a7066e 0xcf4379865d1179 0x16ea234c5a708d2 0x2132234c4690456)) (q (w 0x1c5c22c45c1865e 0x170e238845989da 0x87c27845cd81ca 0x13c617e84e50b32) (w 0x173e5408e0d10c9 0x82e10584d50d69 0x994044808d0aed 0x174e061815904c2))) (q (q (w 0x175652080891dad 0x126c25d8bb512ad 0x7c2c781c28937 0xcbc43241d783ae) (w 0x23c12d83e48b1f 0xce437485c087cb 0x175e197885e8b83 0x4bc49f81d713b9)) (q (w 0x16ec047810f0266 0x202428c82d50142 0x4f2050c33d1312 0xc4c18780c31d72) (w 0x128c15441d78406 0x16ee19c86e9024e 0x65e0cb81990575 0x62e0c5823d1041)))))) (q (q (q (q (q (w 0xe120a7c14f08c1 0x13b20ccc1590a66 0x8f60cc80ed01d6 0x1242299ce4710ed) (w 0x13ac26dc42d09b6 0x76c08780e309a2 0x27722f5c4690b5e 0x239c53f81d7003e)) (q (w 0x4bc12d80af119a 0x23c0b78ad30d0e 0x212429985eb021e 0x26242d385af03b6) (w 0x55c19e86e9131e 0x16ac16a85190672 0x219c050888a815f 0xf32050c5ab015e))) (q (q (w 0x110a057c4cd099e 0x2d42b041d78142 0x2a3c42b88010572 0x77409385bb0b46) (w 0x263c26580c31cca 0xf3619e867902ae 0xf3419a82a10749 0x1ba41c981f503ae)) (q (w 0x16ac2d385eb0672 0xa8c3bf41d78142 0x1f0c0c187a08727 0xe960938dc7163a) (w 0x1f921c9c393109d 0xdd21d2c3a502f2 0xa4c1c983a51e2a 0x263c427886708d2)))) (q (q (q (w 0x169c05085ab02ae 0xa43d043a583ae 0x49c6e3803b0f86 0x13c60be84f0879b) (w 0x1e8401d81210735 0x13441e687e509e2 0xa3a1e6c84f10ce 0x9dc1b984bb0bee)) (q (w 0x9de449857f10ce 0x1cc425a84fb11f9 0xa3e1c281990242 0x22341d283cd04ed) (w 0x1de44c786790b4e 0x222c19c8157067a 0x2842d5846903ae 0x75e54787e48143))) (q (q (w 0x12d2186c30d03b5 0xe9609081271242 0x100a073c44f01cd 0xf3624685570362) (w 0xce4374832f10b5 0x7fc2c3856c8807 0xa3429a813c88d3 0x186424c8133025e)) (q (w 0x20a446a81db13d2 0x1d4460412f91d6 0xa342b08121026e 0x10742f0844f052e) (w 0xd2c3af882911aa 0x7fc113856c827b 0x13c42d4812e89e3 0x238c47584f90186))))) (q (q (q (q (w 0x5cc500887b0b4a 0xe94460412f8142 0x15841a08d3b07ce 0x7cc14b85dd08ee) (w 0x13fc3b587d71c32 0x99c15e87b316ca 0x23540ec80c3027a 0x1ba447c88af1052)) (q (w 0x1cd40ab87230672 0x132c27c834b0ebe 0x5cc50083c911d6 0x238c43d812f11e2) (w 0x12dc3e7413d8142 0x185c36741f38fe2 0x2b427f82bd8f3e 0x7ca1a0c86b0996))) (q (q (w 0x13fc3ca41f3913e 0x13e4101874c874b 0x1fcc3f887db0fda 0xf241e8813a8793) (w 0x16cc2d481db049a 0xc3c0618157131e 0x1e8a1e4c4cb0626 0x38dc2d481db04b2)) (q (w 0x30c18a83c909ca 0x5cc50083410996 0xd062d2813d0142 0x49c2d1829706ed) (w 0xc4c3ec84b70ff6 0x19e4265830f062a 0xd0443e88b3067a 0x16da1a0c13d0b4a)))) (q (q (q (w 0x132c06180ad04ce 0xd0443b837790d6 0x263c2ea813a8793 0x15f420943d182ae) (w 0xf44556872e87cf 0x99c12d82610f26 0xc5418787d30f96 0x99c1d244138626)) (q (w 0x82a1d2c7f50fd2 0x88c028801b052e 0x3b5c2d1818d046e 0x55c4c7813b151e) (w 0x137a105c33d0cf2 0x82c1d2847789ca 0x158c26580c30826 0x104e1e48341027a))) (q (q (w 0x1a0c57180230381 0x13e432a84f104b6 0x1f4c3e587b90f9e 0x195446241c18fa2) (w 0x92406285610362 0x7e403d829703b6 0x168c1058619031a 0xe94093813b1dae)) (q (w 0xd2c39a8157131e 0xc4c187833d0cf2 0x11dc061824b0996 0xc3c18a83130382) (w 0x104c26580c3065e 0x1ba41a0813d0792 0x28041a587350672 0x5aa062c0a102e6))))))) (q (q (q (q (q (q (w 0x82c3ec87b5076e 0x132c061831504ce 0x22cc43e813d0ac6 0x7061a080c511e6) (w 0x926200858104e5 0xc3c18982611afd 0x132c061832f1c8e 0x13e432a8ae30046)) (q (w 0x20b447981c111da 0x1cd406288e511b2 0x28419c834b0dd2 0x13aa062c341027a) (w 0x388c2fb864f07ce 0x1bb437787711392 0x1a7a09ec5390552 0xa64364827d0b0e))) (q (q (w 0x201443783050626 0x2e4c2f080bd0996 0x107437487790ebe 0x21d420483390696) (w 0x1fc07740bd8bf2 0x7cc3ed87950266 0x56476b816f0166 0x1c344c780a1087a)) (q (w 0x137c225842d02ae 0xc5425d826309d6 0x2f42658b6d060a 0x31405085a5025e) (w 0x2f623c88f080ff 0x147429d83cf0a3d 0xdcc1ff8bc90bfe 0x23ac2bf84f91b82)))) (q (q (q (w 0x272439b89f7017a 0x238c4788dc31502 0xbba05ec8d51052 0x113c48787530362) (w 0x3dc5de848d077a 0x8ec17c809b015a 0x14e43b787350ebe 0x21cc43b83390696)) (q (w 0x3aa4228409b8bf2 0x20842c640ad9c56 0x82c0b58335015a 0x77419e86790c7a) (w 0x132c187830505f2 0x89c5b6840b0a1a 0x17e419c877904fa 0x3b1a056ca81017a))) (q (q (w 0x13e420e822f08e2 0x98c056857f11be 0xc5413e840b044e 0x1de439a81dd061e) (w 0x2a042658b6d0ede 0x26c2fc83390696 0x314050807f017a 0x48425a822a80ff)) (q (w 0x158204dc22b09a2 0xe1423580b5051a 0x26c0738074815b 0x1d7c43381210456) (w 0x26e0b98a010696 0x222c04d86190d9d 0x28443385a51446 0x37a05ec07f1126))))) (q (q (q (q (w 0x108427987a102fa 0x1fc05e888d086e 0x8e47c840c5885a 0x37e0ab898f02de) (w 0x49c3f28b431795 0x31448780df0456 0x219c6768273085a 0x2224448888d0a72)) (q (w 0xd2c39a83390ea2 0x31603f80a1017a 0x1344327847d064d 0x37e090822b00ea) (w 0x37c0b785ad1d95 0x263c44980c50afa 0xc32062c07f02ae 0x33b467c86470496))) (q (q (w 0xf34151851681bf 0xefc57a84ff08e2 0x202444083ef0f0a 0x5cc50082490e46) (w 0x148401183390ea2 0xd2c39a88890a72 0x26c1c280e302ae 0x8e4418a231116)) (q (w 0x17dc05681d90475 0x15f401184d10c9e 0x26c0b7807b01be 0x222c0d785210362) (w 0x1cd450080c51446 0x14e43a8876f131e 0xce40ab834b02e6 0x202444980bd111a)))) (q (q (q (w 0x22244488867110a 0x13d2011c0a100fe 0xa340bc831901ae 0xc443a987c30526) (w 0x12cc2c4858b089e 0x49c24d87e50aa6 0x221440481210456 0x1dbc3a885f910ce)) (q (w 0xd2c3af83390ef2 0x26c1d6816e8137 0x16944468ad51c46 0x224401185f91112) (w 0x55c4c783390ede 0xda04dc0a100fe 0x4dc0938b6d08e2 0xdc21e816e806f))) (q (q (w 0xd2c39a876f045e 0x26c511841d1112 0x8c19c87790bf2 0x263c44288671122) (w 0xdd4050807f02ae 0x1fc011863d0136 0xde1bb810c8047 0x21ec43584b70bcd)) (q (w 0xde792852f006e 0x1e9203fc2a10cbd 0x16a471b81db0c2e 0x44c6fd87a48137) (w 0x139404d88bd0a72 0x22e444b83390ea2 0x14bc01b81371182 0x1d201bc0a11e4a)))))) (q (q (q (q (q (w 0x21f405ec023036e 0x2f609080bc818b 0x2f43fd84d30735 0xdc09080c5024e) (w 0x10442cf40378046 0x3160718484817b 0x21f206bc1030d9d 0xdc06b887706ee)) (q (w 0x76c2d6829a81bf 0x1fe2073c0d71092 0xe1443185bb009a 0x9842bb404d81ce) (w 0x4be061808904ca 0x7ec03e85450685 0x23c203ec385067a 0x184c076804d025e))) (q (q (w 0x23040738863070a 0x8c05088d51052 0x1eaa026c0df006e 0x3e42073c7cf09fe) (w 0x4143e9417d8206 0x4f2066c0cd09fe 0x55c4c781c7068a 0x4f64b080ca820b)) (q (w 0xcc066810509fe 0x35c1c280e3133e 0x284011810303b6 0x33601b80df009a) (w 0x35e42f85910f5d 0x1ba44cf82a10b69 0x5bc1c280e30672 0x1340668157131e)))) (q (q (q (w 0x1f4073404d806e 0x231440c885b01d2 0x55c4c7816f070a 0x33627f8a8280fb) (w 0x27c14585cd1035 0x76c04485ad11da 0x184c00d882d0206 0xe140ab87231186)) (q (w 0x134011803701be 0x27e0628384809b 0xde011804d006e 0xae413082650001) (w 0x1ba459e8d2714e2 0x181434a869312d2 0x609b890b1222 0x3e42026c98f0a85))) (q (q (w 0x4071804d1ca6 0x158c16a85a511e2 0x230409b803711aa 0x132a000c02310f6) (w 0x4dc00088630946 0xaf2000c87b1182 0x14cc7c8404d9c6e 0x37e019852f009a)) (q (w 0x13d4086821f04d9 0x3dc0f081790136 0x4dc26583150f92 0x18f4230803301be) (w 0xdc000817d0a5e 0xc4c21a409b8046 0x173c53f836909c2 0x158c08180890b82))))) (q (q (q (q (w 0x5bc19c86e91726 0x55c4c7800100fe 0x601b863d0136 0x56c13082651565) (w 0x434299857f19da 0x21cc4378033009a 0x1ba45c9875110ea 0x4d4297887b0672)) (q (w 0x12f422c404d90da 0xfb457a80e5094e 0x5bc00d87230112 0x1341c28157131e) (w 0x284402886d10ea 0x60118001006e 0x474086801704d9 0x14bc25b81790232))) (q (q (w 0xc543e480f7112e 0x4dc46084cb05f2 0xdc00083970c7a 0x197c09b83a8802f) (w 0x2d42158854809b 0xe1423584a3031e 0x29fc54180ff009a 0x1ba40ab898f0002)) (q (w 0x600b80370672 0x424280f70c49 0x30cc06140178046 0xce43748b930a7e) (w 0x135c1fc84d8809b 0x3ec09e87f90e52 0x1214157839b01ee 0x1fe09081b70aca)))) (q (q (q (w 0x26e287850d04f9 0x1fa06fc4d3051d 0x8c31e80a1024e 0x1fe01b80170002) (w 0x17dc18b84bb0501 0xa1415d81e90e7a 0x6dc4b4898d068e 0x1a5412a816c81cf)) (q (w 0x1fc0db814f01ce 0xdc01180a1002e 0x1fe22180178002 0x121407a80f10e51) (w 0xda439e8e650182 0x132c03380c90b76 0x132c54183390dd2 0xdc000801700fe))) (q (q (w 0x1252000c0a10046 0x8ac0be40178976 0x2dc2e140378002 0x20243c28af50112) (w 0x184c00d888b0456 0x1c8c43388830a92 0x8c01b801b82ae 0x134c18b40378002)) (q (w 0x219c44081270fca 0x12cc26987e480ff 0x6dc04f8121024e 0x8c000803710ce) (w 0x1f0427f887c8003 0x862011c86b0f3e 0xcc0a9403784ca 0xde18080368113)))))))) (q (q (q (q (q (q (w 0x30e204fc08d1c51 0x25a424e8b3d04ca 0x17434a82f903fe 0xb54488890b0c0a) (w 0x286192844880bb 0x774134855f0d85 0x2a0453f8469072e 0x208447388f309f2)) (q (w 0xbca060c3390dd2 0x113c2f2828507d2 0x1d7c0ac80e3091a 0x2ad431940e78696) (w 0x23240da88ec81e3 0x3fe2278b7a81eb 0x31e2082caa51c0a 0x157c46684870f36))) (q (q (w 0x19cc061810304b6 0x27c19e89890696 0x193a08cc157131e 0x17dc227859f1596) (w 0x11209ec5e10bca 0x53e2778ae90ca6 0x263c1c5839d02c6 0x11ec27341af82ae)) (q (w 0x12342778a4d08aa 0x7061ce80e30ca6 0x704022817f08a9 0x6bc0ab898f073a) (w 0x21944be8162835f 0x34d40f4c78f09de 0x21343f081c501a6 0x218c0b0885310aa)))) (q (q (q (w 0x55c3bc898f035e 0x53a0f9c04b0672 0x7ee0198157131e 0x39647c441f383e6) (w 0x7fe42a884d10ba 0x7ce02585ab03e6 0x124427783c507a9 0x4e41ce80e30ca6)) (q (w 0xf52105c1f30273 0x1e3c10cc4ef12fa 0x263c113ced701a6 0x214c42681570fc2) (w 0x12c105824982c2 0x10a4259420b83e6 0x16bc0ed81b7015e 0x348a057c1f30416))) (q (q (w 0x61c10c41f382fe 0xe1c04e88648417 0x1de439186790f1e 0xce40ab833d0a02) (w 0x5843f0885510a6 0x12c0d7884d0096 0x12c2d581ff03f6 0x6dc1838070813b)) (q (w 0x274057805f00e3 0x92409c809c815f 0x276025809d015e 0xf146e28177161d) (w 0x116c02040af877a 0x18da020c48d0922 0xa4c24c4139850e 0x1784239845682ef))))) (q (q (q (q (w 0x7448741af8bca 0x1cd407681bf02b2 0x28dc26e401d8696 0x5a404382f90302) (w 0x119c1728c790f4a 0x4dc48c810d13a2 0xd2c33981db0096 0x6060818293013a)) (q (w 0x13220dfc19109f9 0xb9404582950512 0x7fe1a5867302b2 0xb9417182b90539) (w 0x13e02781bb0116 0x15411184d51089 0x3b40b4857309ba 0x76c081805581d6))) (q (q (w 0x5b402781708117 0x22a027c69d0dae 0x21cc40285630b5a 0x22e025884d013a) (w 0x22c04ec10f1f21 0xf6465e82ca8117 0x2934686844d07c2 0x194c28a84c509e6)) (q (w 0x1f820b4c0e30546 0x5a40b0816d844e 0x866045804b00be 0x13940b18013022d) (w 0x6040ed411786d6 0x263c10c808b0b5a 0x34c0f4416382ae 0x21543f08501070e)))) (q (q (q (w 0x8640b1885302c2 0x1de44c787230cf2 0x12c19c8157067a 0x197c0be408b8116) (w 0x12c04580c503f6 0x3be2045c5a5013a 0xe140ac80830416 0x5b4426409d83e6)) (q (w 0x263c0f9809d02d2 0x276289804b02ae 0x263c1c287771df1 0x34c426416182ae) (w 0x2740c381610ca6 0x7cc0258157131e 0x34e0bf84c4813b 0x14bc1c283c70545))) (q (q (w 0x2bd20b1c09d01a6 0x21540ab87231a66 0x22c025816310ba 0x58e04e80d30a5e) (w 0x3434273836f022d 0x53c2798a4d0642 0x38c0fd82a3054a 0x12c0ab8385131e)) (q (w 0x274069852f0116 0x12c0b1815502c6 0x45e069809d0116 0x5540b4c6530709) (w 0x22c0258117030e 0x22e04e80d30a5e 0x3aec0d0802b0915 0x25742418cdb08f6)))))) (q (q (q (q (q (w 0x38c151898f029e 0x34c297838502ae 0xae0b1809d0116 0x22e426867f10a9) (w 0x27402581630056 0x61c0b4808a8057 0x274069852f0056 0x134c258402b8096)) (q (w 0x4dc09388970fd2 0x22e1cf83a10242 0x22c1c280e3133d 0xae015808b90d6) (w 0x7c2029c0530dc9 0x14c67c409d88ca 0x113c6c085ec80a7 0x45e1a5875f0bca))) (q (q (w 0xc5c28184d30a09 0x55610a81da829f 0x76a0b1c1cb03b5 0x91c0ed41698426) (w 0x5f612281da82db 0x27020c0c26b03b5 0x1d3c0ed41a18466 0x7a620381da8397)) (q (w 0x76a0e9c1d303b5 0x33440ed41ed83da 0x7ee21181da83e3 0x79a109ccd303b5) (w 0x540ed41e78466 0x8561198970802b 0x2a2a10cc97703b5 0x1bc0ed42278466)))) (q (q (q (w 0x196119806480df 0x76a122ca3f03b5 0x188c0ed42479326 0x9e01381da8493) (w 0x76a06ac23301a9 0x8cc04842558d22 0x4fe09f81da8123 0x2fea134c2330581)) (q (w 0x2840ed42338466 0x9ae22e81da8143 0x105a0edc95503b5 0xac000426d807a) (w 0x18dc3b98ab484e7 0x14242f042818c72 0x3d6c02242878a1e 0x1e7c0748113043e))) (q (q (w 0xaaa146c63d0046 0x21dc146828f886e 0x190430b8022851b 0x1e82011c02b10ce) (w 0x6ec23382e50b22 0x1b5c4408889111a 0x229c06b4297867a 0x121c172861701af)) (q (w 0x8c14982971c8e 0x1b5c31e82d50056 0x219a011cf91067a 0x1e8214bc02b0a66) (w 0x138c1d1429b89fe 0x172417c853701b2 0x8c09584f7093e 0xac7c8834b0e6a))))) (q (q (q (q (w 0x18ea011c27305aa 0x113c29186070a6e 0x38c248848d077a 0x1cd419e86d705ca) (w 0xa3c3d040d98696 0x1f94095c8810226 0x263c43382930b46 0x224c446878b0e1a)) (q (w 0xac19e86790046 0x13bc1c785a0851f 0x60c3cf429d89e6 0x190406187c104ce) (w 0x8c43b829d0543 0x13a2152c28f04e6 0x1d7c14381b51e4a 0x1ed2155c2930696))) (q (q (w 0x30c3fd82670226 0xa1c0da88f30b76 0xd2c155875f00be 0x8c2b182a50526) (w 0x44c3f2405f851e 0x6ec2d180d5036b 0x2204444888d011e 0xcf433c89890056)) (q (w 0x391c410811881ab 0xa5c14982d501aa 0x174a02fc05f01ab 0x46619c87790136) (w 0x27c0cc81bf1c95 0x128c099811911be 0x63c1a587350d3a 0x114414882d905ae)))) (q (q (q (w 0x77419e867905f6 0x26c3748a7f1502 0x53a08cc3390ef2 0xb542cc80230542) (w 0x21dc015886700be 0x4cc15081a28267 0x17c015886710ee 0x1fe015807e8267)) (q (w 0x20b446c85d311e5 0x3141c2807f0232 0x8c13986210ac6 0x115203fc13300be) (w 0x1b43e187e502f2 0xac44988830bb6 0x4ba036c2d50b32 0x23644798eeb013e))) (q (w 0x158c0368119105a 0x1a7402f80230c42 0x1fc0998273067a 0x1b6062810e8047) (w 0x68c0c1809107dd 0xac0368d250546 0xcf434e83390dd2 0x8e02f802300db))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644571322),(1,1805962143481282566),(2,131953945624688),(4,98967590600839),(5,14020966784797604806721),(6,13020430450),(7,842273747042017394),(8,1121499123834839191),(9,98967590600851),(10,6752310065730753216558),(11,208923652759677),(13,8634058116780436373568),(14,544997684231462919),(17,1080993118621745207),(18,74960485199097861758058647),(19,74961887160647514367918126),(20,139102919008401),(21,1581242),(22,873786298908942450),(23,842273745229897842),(24,157240565883023),(25,14832844914),(26,1720455),(27,1441214007528054825),(28,9298276030114096889970),(29,213009),(31,62871559003791606865297543),(32,1040451924137623702),(33,1135043460707270770),(34,1288149352678916118),(35,1053962719663906954),(36,16107331696),(37,1581239),(38,309521583517029985815810424847),(39,130870426294835065087451158),(41,270913261951396899402534614981561110813514900795867170),(42,262474420308425731350481559575),(43,58830448975883),(45,1630361895557357579),(46,2040688345792803603851908647090665693724753942),(48,115460936196248),(49,7121285479051029528691),(50,1053962721878499375),(51,120408737988662),(52,76473708666594335116320883),(53,100616656707630),(54,1080966172801163311),(55,1080966727187955758),(56,1121523315506692210),(57,134155586650226),(58,139102919475354),(60,842266599142613106),(62,5132019140781561267300290770984986),(67,981884784526180375),(68,139104932806770),(69,1597626),(73,1080984316354281584),(75,810742502202146831),(76,98968060395688),(77,25502392421),(78,14698094739),(80,9187316318854703898670),(81,100615448510528),(82,124259109585010),(83,76171182126824892633342016),(85,16980336835),(86,34760565367544763631550490),(87,827020419324106808714549477423),(94,76473561182727483963441355),(95,19193880587),(96,33069284765216649257817554085844912805065212952582),(97,532528),(98,14697775127),(99,15436742856),(100,1017933924792713330),(101,1245208),(102,76473708549489748278911033),(103,981901281160552563),(104,1466515),(105,1581213),(106,8855473085557179342895),(107,9335133465270676545552),(108,75262421190800376928288806),(109,101167352135706),(110,9187293788211378331798),(111,492765258102551334408676080026747796733974),(114,6107512851),(115,824221960304599054),(119,16321753051493542756696070),(120,136905574105298),(122,623992506203507668607664840750),(127,1666466566462398562),(128,8486322008206566809616),(129,385050),(130,111834825873892273845854306),(131,139104395944147),(133,9187559519283506782322),(134,1080983769819512859),(135,385046),(137,13020405905),(138,9150449853405433594033),(139,66194370739048437453832234),(141,100617260679225),(143,116561924391106),(145,747788327763868571996120236046),(149,12323713176295061725248),(150,139104395567159),(152,563012083009314833),(156,136903493353586),(157,3959767069),(158,7505118023555179703296150748282930),(159,6383339152709354840110),(160,62129386946608),(164,70730646814484620961644594),(165,37783101309053013345042446),(166,1139547610426130546),(168,1085493968799023218),(169,139104932823154),(170,129205167022126),(171,428),(172,180238),(173,59380809293866),(174,1884355),(175,180241),(176,102265051545622),(177,100616522227758),(178,8523287576497140080755),(179,1360149213027319825),(180,102815813951534),(181,9298276037809067155484),(182,11476787246),(185,3408064),(187,517972784979566639),(189,11807033231830612975671),(190,11879669806),(192,106114751766574),(197,11142914320168420458531),(201,873790146729820294),(202,94018043199622),(203,8080547682886104432754),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(208,1035920284480225327),(210,9150666053128802877545),(211,132505379938498),(212,1121499123834855559),(213,995415378645115026),(214,5132066196407619976145230966096066),(215,111838108831314865574789138),(218,873803890557452316),(219,14698569842),(220,102816485367922),(224,1135026965817253911),(225,10847144912192706764806),(226,1288149352678916110),(227,1288155946929668122),(228,792374110366181863118170431506),(229,1859630),(230,124257364500594),(231,76473708734148329325740147),(232,16107872413),(233,58640023505268317957013550),(235,10552402387056521076758),(236,1612345298024603689),(237,1121502421430042670),(240,14295416946),(241,100617193595030),(242,120960507723921),(243,126455045496879),(244,6899902023371278147630),(245,27716616209),(246,869293696008380462),(247,102816686727315),(248,55919534564746432043073582),(249,14698422429),(250,96723363845204846925234282),(251,1121499123834781831),(253,1098984973652607022),(255,2332742053813524014039424399884310),(256,1117027411990839411),(259,15705333875),(260,17531121683048928624328710),(261,120409543942289),(262,10994736881380184383498),(263,102815948431406),(265,100617260425262),(266,126456119320623),(268,58639802162356029163126830),(269,981901281160478835),(270,183625354657799),(271,116562259886225),(274,7342497225312351914061631659786246),(275,76473192009125537338515503),(276,6107291677),(277,981890284365807643),(279,113652235457531251960594505),(281,9187523510829667917871),(285,1693419988130267192),(286,1842004686878818314),(287,14295916658),(290,986391134677852206),(291,106115221299246),(292,581890458266155952502844833838),(295,120410819158130),(298,7158178967747667476526),(302,132505916833986),(303,121510062211186),(305,12886147096),(308,8855301925681595015182),(309,837770145065492526),(310,3570129992699227704892217206325383),(311,134704335839346),(312,842273747646120104),(313,2031802),(314,563008783400542234),(315,63144699100387026160286970811599642688),(316,3506368),(318,208915598835820),(319,2351296),(320,13651712137308469616690),(321,102816619585650),(323,203417369485362),(325,1135035763588563019),(326,6775032985795542641766086226690103),(331,131953878057007),(332,11289668611578937106450),(333,9334926305188127440912),(334,9298280541413660950643),(337,10200997911),(340,21475369016),(342,14832345202),(344,124258908258418),(345,1135044010866016371),(346,9150449851753615007760),(349,124259512238194),(351,3357559653233391280150),(353,9298276030116244635762),(354,7822248250200070234248),(355,30790016974870),(356,126458535780506),(358,76171514195260713998024819),(359,842273746773524594),(360,309521281802300121994276380706),(361,1080969473349263407),(368,96723216019022087591960641),(373,986404330898210961),(374,563016481593237611),(382,1139542662825287794),(395,1058466873409552498),(397,1135013219774988303),(399,9150666030035837517881),(401,130872971774374953070288910),(404,1237018),(405,119860996128883),(406,1625818158386462726),(407,175929981149239),(410,12215099446),(411,15503073345),(412,413),(413,6899911046515666509959),(414,432),(420,940939013525403961419945697309),(421,420),(429,11437499269896189689875),(438,21476352065),(440,416),(441,68727262290027),(442,76171477301774764259303488),(444,424),(446,1117024661197561903),(447,175934277034049),(448,517972787999858726),(449,124259646742642),(450,213014),(452,136904366006386),(454,307042075775556668590215520290),(455,1135044009322422387),(457,9150449851754151936050),(458,9150666030035837132847),(459,100609676501018),(460,105558485549103),(462,195),(469,119860794826867),(473,8523238036351483216022),(475,106663165239441),(476,8043591158639566749851),(477,98967590625448),(481,5755947167478973341787),(485,126457260597382),(488,262473513650940997178052902941),(490,121510733349058),(495,226507516026935),(497,8486367065094702358570),(498,62126769430570),(500,1515585),(503,981890284366463040),(505,1017933924523991154),(506,1121528264047370354),(507,109412398879118454434881627),(509,124259512262770),(510,1121520564580032626),(513,1035927977974349889),(516,8634112156672665083962),(518,990912328572092530),(519,623996740358795194363834056818),(522,1135044010866090099),(523,435806883542358030672054009992),(524,517972787932479526),(525,136905372475561),(526,63779392733266),(527,1139547610090455154),(530,8855301948774091194415),(535,1837530777085706321),(536,8486326530504804843567),(537,14697947250),(540,134155586986098),(541,138548129792015),(543,950359589014364275),(546,9298239943588489093232),(553,72543592795064031368454203),(555,1522266157712302098),(561,1135041808352469107),(563,508963386433069073),(565,3959832602),(566,1121498023584948377),(570,175926222970905),(575,8633940996796946661425),(576,8043622688235273388188),(578,14698070130),(579,8855473083357954695207),(580,247604632505755320172889169930),(583,1062978718233084019),(585,8080516178031825715357),(587,15436759249),(588,58827831918639),(592,1085493968664953032),(593,32439418675226),(594,1139534962821079154),(596,623997044287575753677247668339),(598,11142914389993918423082),(599,9335174021861546049650),(603,132504171552921),(604,8633941019883402027051),(607,96723216208178772049739824),(608,8855491060922825105507),(609,1085493968664805490),(611,3691372569),(612,264949393471234821048244518918),(613,532536),(618,1823976541990764550),(621,114911851233327),(622,463901001410535438),(623,14765236377),(625,62126769504303),(630,1841990940500246534),(639,139101241286801),(643,98967590600871),(648,20605366676720917908702815054700265506),(650,120409543614609),(653,292764215570391063),(654,1837523629186318408),(659,1751918947952836614),(660,70730646814484068185931814),(661,792727004046802990),(664,1824007879146037254),(665,1080966169512853551),(666,255045873156951779398740230154),(671,1823983689890152463),(674,1751930493898776586),(675,13282160193960348811304),(677,15053083657681976754216),(678,136905372786872),(680,9335169526510470668403),(683,7785363769252576936051),(684,8486484141098331586675),(686,1080992019109970070),(693,56628540203050),(695,124255217016946),(696,247613398103517349159771635746),(697,463901001343385614),(701,143617366974359995321851920390),(706,15791237121565272522775),(710,277331515939561726010775109666),(711,11807051214344091017281),(713,12885286934),(714,8634112154473641828406),(715,58829979205646),(717,9335169494068232380431),(718,981890280205058075),(719,9335151511563212128460),(728,29058670640),(732,842273747041992818),(733,35738087776285),(734,1121502421430042769),(735,4362534960),(738,8486484175187554664563),(739,1139547610090717298),(741,1135041810433212531),(744,14765260881),(745,34155844045694431159140374),(747,11806997171148361171009),(748,33801217365467661710479232388333880493770010886178),(749,50031738937369),(756,6107144206),(758,58830449360938),(761,842273745968218226),(762,6899902032168378056819),(771,63779392602162),(773,62126769258513),(774,121509592121458),(775,1657386792527601681),(779,4362461201),(783,1135043461982617780),(787,238048629874705),(788,8855419056107627348083),(789,896338109720888330699430953002),(791,1053962719663833202),(792,105565598990392),(794,13872514559911175979064),(799,1139547611030405333),(800,4362526745),(803,517973337956999210),(806,8486484121854327742506),(808,70730646787462470421659686),(809,106113677058071),(812,579425458704555253046377447483),(813,58829979230222),(815,981886985562406939),(819,7261682063566002567025611843829807),(821,2312442300355490579888528234397714),(824,15089887040847405711394),(825,3449143),(826,72542264354737062352347190),(827,15975961337305821478959),(828,3547451),(835,166029410197518),(843,21542600721),(846,3547423),(850,3186983),(851,3186987),(853,19194306586),(867,3186995),(870,8634058116775201751104),(871,1974318),(874,1171591),(875,3547447),(878,481935193276629006),(882,13208332681418425950255),(889,3547457),(890,3318099),(891,2028471242300489109506482273075206),(898,1080944184179867760),(902,3514703),(905,3187027),(913,3514715),(915,864759304283488283),(917,1058466323049701515),(922,3449191),(923,3481959),(926,15705358563),(929,136349106503695),(930,911196411547415071453704880175),(937,13651153631026661179442),(942,3416435),(943,3449203),(950,1441220604597829680),(955,19193315345),(957,139104932520117),(958,1135044011469906035),(962,104580717454782197068726298),(967,100065222246415),(972,777520040665255826518918438959),(1022,508965587872096273),(1029,864771402066083904),(1037,1558304301049856059),(1039,819740904289173527),(1049,136905573933257),(1155,101167352135833),(1156,1360122824748253201),(1159,13208413754460270542886),(1163,13872496542763753201752),(1164,1035947773545725979),(1166,563016481593032760),(1169,100617260548153),(1172,11142297321521979711530),(1174,1441214007528063023),(1181,13490135175),(1185,11437526296992653131814),(1188,886401642377635721902182293551),(1189,14027399318),(1192,1441220604597821493),(1196,3481935),(1197,9298194903193631940710),(1210,3481903),(1220,3547439),(1223,3514655),(1229,7416487435122425118868),(1236,3416411),(1238,1139547611097219256),(1247,9298023770806375309376),(1249,1035930179346415643),(1263,9150639008432972570679),(1267,13355960682153648021546),(1271,9150638968851158327395),(1274,120410080764051),(1275,3481963),(1279,131951059927055),(1280,3416427),(1289,37783101309053011197304846),(1297,8634112159971199967296),(1299,16710967353),(1301,1121499123901980838),(1304,1914056233065988110),(1305,11208409223),(1329,14315231909132372639788),(1332,120410617782426),(1333,98416760938634),(1343,175930249584696),(1346,13356005721448725102666),(1348,563012083009781840),(1362,15436759240),(1369,247605539200129040543652315146),(1370,15638249682),(1371,8634067138824306352275),(1377,563016481593196636),(1382,136904768413865),(1383,13490380935),(1385,21475369008),(1387,15638257814),(1393,13208413754460270772294),(1401,1053963273782313099),(1403,1080992019110232231),(1410,86447346507247450219020379),(1437,1558314197728321565),(1446,138555110105300),(1448,43985431379985),(1462,68727597850716),(1464,136904768495769),(1467,1622039),(1481,1441220608355999797),(1482,175934276608065),(1484,1228883),(1485,1558314196654506013),(1500,15503401095),(1504,1378133375638200343),(1510,114857250860134581490384954),(1513,1058466873409495179),(1515,15503646855),(1522,13208413748962376736809),(1523,15503794326),(1537,136904701305001),(1544,13490135185),(1549,136904701190297),(1556,563008783400542222),(1557,117269494144196338226946082),(1561,122105197422654854925770786),(1562,102816485294234),(1563,819754099772031030),(1568,106114214731921),(1589,1135039063399309484),(1597,29922832695026112912244742),(1615,129207314784410),(1628,864790096045736000),(1631,981890279064297536),(1632,1053962723422060682),(1638,1504261105521393678),(1645,1135026967093182620),(1647,1135028616763613340),(1650,115460935975058),(1654,13577348635934797389872),(1662,136901480038553),(1669,7084373971557432877200),(1674,9298212923639857995875),(1676,1802321),(1677,126457260195974),(1678,136903292166328),(1681,14698152093),(1682,19193520150),(1683,175930249584688),(1684,1053963273782313164),(1691,13208386729564038815782),(1698,819740354534367366),(1712,128656887865482),(1713,9150404784419448447030),(1733,136904701386921),(1734,12953395353),(1735,106115221553305),(1736,106114684625049),(1752,136905372278937),(1754,1035926881885814886),(1757,9150620988537844391975),(1762,183623408468015),(1776,14094327955),(1777,563012083009323025),(1786,4612203994514123972650),(1787,136905372393641),(1790,1396207697397170198),(1794,1121530463741853896),(1798,66524816007216),(1809,13872496542763753201720),(1814,891425031574052344718489354278),(1827,7583834159),(1829,1010267275345448851108805279782),(1830,487304290122605574901487157182466651111458),(1831,12282405030),(1838,101167352037399),(1845,76169411027718040785748122),(1849,75264229273503114548084790),(1865,1080983767806246939),(1879,119857237680263),(1887,16711614645),(1890,1080962878159519856),(1897,108203104088588605979025455),(1899,157234122432526),(1922,157233317068817),(1930,16980336800),(1938,1135026965348057115),(1962,131957100691503),(1965,16980336848),(1976,1288079524361379857),(1983,10552672603038189838358),(1987,106114751733806),(1988,1892398),(1989,7158178974346951868550),(1992,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574731 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce437484750fb1 0x16ac2d2802280bf 0x19e43cc876c8047 0x6b203fc6f30dae) (w 0x100c47140918762 0x431f828c813f 0x1c3419e869d0056 0x2aca08cc86b02ae)) (q (w 0x18c406182fb04c2 0x21f46fa8a8500b2 0x219c43b80370232 0x21bc439840910ea) (w 0x280419c86e90056 0xa8a01bc02306e2 0x174c3f9847f076e 0x1f3a02cc5bb0186))) (q (q (w 0x1f44e1830302f2 0xb5402c84f90996 0xd2c3af8293050e 0x8c0158a230322) (w 0x46626088de80fb 0x2ac268813d00fa 0x8c1a5875f1e2a 0x2a2203ec0370526)) (q (w 0x8f428e842f0a76 0x2a1402d85ff07d6 0x22344458a230cb2 0xb5440488891126) (w 0xa4c14383711402 0xa0202dc34b0ebe 0x13e4265809f05f2 0xd2c3af829305aa)))) (q (q (q (w 0x179422780f0813f 0x3d404f85e10bee 0xa4c1a5875f00b6 0xdc011802b04e6) (w 0xefc2b8405b80fa 0x22445718be50bfa 0x1604227847301e2 0x1b342f285f70b06)) (q (w 0x22344458a230cb2 0x1cd416a88091112 0xd2c3af8293050e 0x207402c88e680fb) (w 0x17dc078827280b3 0x27c2f285e1089e 0xa4c143808b00b2 0xdc03e834b0ebe))) (q (q (w 0xde015802300b6 0x223444183f71115 0xda02cc8891126 0x222a01bcf8901aa) (w 0xac433805b82ee 0x14cc03ec023006e 0x1264473409f806e 0xdc04f82931c8e)) (q (w 0x12fa01bc07d0046 0x12ba03ec8e704b6 0x1cf204fc03705aa 0x8c139809f1f12) (w 0x9cc31082d0813f 0x20144378875006e 0x21dc01588670046 0x2ae14b809f10fa))))) (q (q (q (q (w 0x21421b8567084d 0x2232042c9090c1e 0xd2444140d586fa 0x2ac01b87e504ee) (w 0x1de4449888b111a 0x1c8c19e86790672 0x3d6015802302ae 0x44c0bc8d2307dd)) (q (w 0xac04f888101ea 0x176c0648882825f 0x1cf4055803705aa 0x4bc01587c30046) (w 0x176c06f88828267 0x202405580f50546 0xdc449888b111a 0x1f0c01183711402))) (q (q (w 0x4cc28c812f0056 0x5e400640df813e 0x1fb43ed82d081eb 0x3d43fd87f30fea) (w 0x2ac01b808b0b76 0x27c139862101be 0x1ee416840ab8046 0x190404d87d10fa6)) (q (w 0xce43bc80ab00be 0x37c04f82730c42 0x2d4204dc023006e 0x27e79287b50516) (w 0xde04d803700d9 0x13442a881071a51 0x26e367803680db 0x2ae0fe824d1251)))) (q (q (q (w 0xdc2d984090bb1 0x21bc40286210c7a 0x2ac1a5875f0e6a 0x21cc139833d1312) (w 0x8c43a802b10ce 0x80c0dd805281bf 0x202444588891446 0xa1c1b88a010e6a)) (q (w 0x132c1a5875f0526 0xa4c0dd80d880a7 0x37c04d40d985f2 0xac029809a81bf) (w 0x14e06f863d0046 0x14c17c89ad006d 0x1cf4257808b04e6 0x169c139802305aa))) (q (q (w 0x26fc0a44053806e 0x17dc31b40df9122 0x3d61a5875f0bc2 0x1fa083c3011c99) (w 0x3c203fc8dd01b2 0x113c16a86590bee 0x288c14985e501be 0xd2c3af802b10ce)) (q (w 0x3d206cc02300a6 0x21b428a816105b2 0x1f0425b87e31676 0x426582f90606) (w 0x55c39180370056 0x102443a886b01b2 0x366029887d0046 0x5dc476807f03e9)))))) (q (q (q (q (q (w 0xb5401580d900b6 0x14c19e83390dd2 0x18c202dc09b0046 0x5c12e407f8056) (w 0x1fc17c86370272 0xce43bc805b0002 0x14c43e802b10d6 0x32400d4017806e)) (q (w 0x8c39e82d50056 0x12dc3fd401b80b6 0xb54064405f80be 0x8e011805b0e7a) (w 0x8c3f584b70f91 0x190453f84a3026e 0xdc04585bb00be 0x6c02983390dd2))) (q (q (w 0x5e01b85a7002e 0x24200dc1d90159 0xae41e84023876a 0x11ac265822304ca) (w 0xde093813b0186 0x8ca029c02b0971 0x1b74441405b8a9e 0x50202fc02b0456)) (q (w 0x1fe12d84e3144e 0xaa439b84f90035 0xde43748037024e 0xcd442d83390fc2) (w 0x213c426880110ae 0xaca00dc0170056 0x116c1e583d91eb6 0x22e246855d0922)))) (q (q (q (w 0xac433812b03ad 0xcf434e837912b2 0x12ec2688bcc8123 0x1024082844709d6) (w 0x1ddc7c8879f10ea 0xce43bc833d0d3a 0x22c071834b0ebe 0x9cc00d80a104d6)) (q (w 0x232401b87f28137 0x13440058f7e806f 0x41422384eb0976 0x574089803709f2) (w 0x1de419e869d0de6 0x2e1a5875f0672 0x167a056c7770f59 0x13ac1c7849701fe))) (q (q (w 0xd2c3af8105075e 0x32426981608193 0x26c00580ad09f2 0x38c19e869d0122) (w 0x3e44050826b0116 0x1eaa005c2730036 0xe140af89c30226 0x22c071800b02ba)) (q (w 0x9cc00d826b0142 0x106427280368017 0x3e4427585290ca2 0xacc1de83d90362) (w 0x12442ab845f0b8a 0xac246855d0ab2 0x9cc00d826b0142 0x2ad415940378016))))) (q (q (q (q (w 0x11408981d10c52 0x1394022408b82ba 0x18fc10d849709d6 0xdc07180f90116) (w 0x9cc00d833d0d3a 0xe5c44440378016 0xdc48c88730056 0x302005c01b0016)) (q (w 0x324046808309a2 0x21dc015888d01ce 0x4641bc89f711be 0x9cc00b885f1f22) (w 0x223443b84530016 0x5c015800b10be 0x6e00b80668017 0xaec55a82e90c71))) (q (q (w 0x9cc0e58485036e 0x79200dc00b0036 0x1e7401bc3f50066 0x217c000865f0c16) (w 0x5c015884f10a6 0x17a000c01b0016 0xac3d0888b0106 0x99c041814a802f)) (q (w 0x116436879f10ea 0xfb4391858500b9 0x1e9c3d681371036 0x1a5c693405d8f4a) (w 0x5c022805d04ce 0x346404f8497089e 0x57401b815309d6 0x6c0058f910066)))) (q (q (q (w 0x165a000c2730002 0x22f4453803713fe 0x3e4400088e7021a 0x600d800b04e6) (w 0x1f92005ce47109d 0xac433808f1dae 0xac446812b002f 0xb4c061401b8002)) (q (w 0x116000802b0226 0x6c0228e470849 0xde40ab8959131e 0x13aa00dc0010056) (w 0x229a022c1b7092e 0xac00d88811c8e 0x46c27140018002 0x1767c480008037))) (q (q (w 0x44c25685ab00a5 0x9e44c78001002e 0x1741bc89750056 0x19da00bc05d1c8e) (w 0xcf401584250226 0x13aa00bc05d002e 0x2f9c02083d50882 0x13ac2208ab680a7)) (q (w 0x145402983d501fa 0x220419b88a680a7 0x60158001002e 0x5e079816305e9) (w 0x202ec5a70001 0x155420a405f8d9e 0x31c15684e50107 0x20a045c00109d6))))))) (q (q (q (q (q (q (w 0x69c12e80c709a2 0x22a041c00108b6 0x23c1cc81c5085a 0xef40158279131e) (w 0x17c08780e30922 0x20c0db402b84e6 0x43c071848d0056 0xae02e805f04e6)) (q (w 0xaa02ec30f0719 0x600085a702ba 0xd74000402b867e 0x20e1b3800080bf) (w 0xce4374817b10bd 0x24619788e28117 0x26e4718df511f1 0x23b40d289df0c69))) (q (q (w 0xce43b7885d11d6 0x26e04d88f0813f 0x286176858f014d 0xd540f4843f1981) (w 0x2053c001186a 0x6e400040c1853e 0x39e1ab800081b3 0x2078c3610001)) (q (w 0x84400040f386be 0x3e610b800081eb 0x207ec1550001 0x51400040ff828e) (w 0x4360a18000820b 0x2093c3530001 0xd54000412f869e 0x4de015820c8267)))) (q (q (q (w 0x209cc02b0531 0x83c000413b8506 0x5060b48000827b 0x20a1c3590001) (w 0xd340004145854e 0x52e1b28000828f 0x20a7c3630001 0xb3c000415586a2)) (q (w 0x57e5e9800082bb 0x203cc0790001 0x18c000416187fa 0x5a60f4800080c7) (w 0x2f020bbc02b0411 0x9c4000417b8056 0x6463958000831f 0x20ccc33b0001))) (q (q (w 0x7bc00041a38766 0x69e7358000834b 0x20d6c5b90001 0x120400041b98432) (w 0x7162498000837f 0x20e8c2270001 0x194000406f80de 0x75e122800080cb)) (q (w 0x20ecca2b0001 0x17cc00040118022 0x7962fa800083bb 0x20f4c02b0cd5) (w 0x734000402f805e 0x7be1248000839b 0x20fac02b0af5 0x30d40004027804e))))) (q (q (q (q (w 0x82612a80008407 0x20d4c1a90001 0x7dc000420d9f16 0x3e007800083ef) (w 0x2107c9f50001 0xac1124001800a 0x72601581c8800b 0x13a02ac02b00a9)) (q (w 0x16542f2402b8056 0x13e07580b5016e 0x49e15d81270c5d 0x103a108c147083d) (w 0x6dc1f983fb006a 0x187c1c18af2842f 0xfec21c81b7042e 0xcf434e86aa842f))) (q (q (w 0xc9403581d88433 0xeec18e8ebe8437 0x762112c21b027a 0x132c17c82278952) (w 0x58c017852a8457 0x177a017c19f045a 0x8ce2ca88651ac6 0x239211ec9ef11c5)) (q (w 0x91611e85f91a2a 0x2192050c0a10bad 0xe2124c85b1bea 0x2d340fd4039828e) (w 0x82401a823f028e 0x279c45e41fb839a 0x18fc067423f91be 0x39400240cf891a)))) (q (q (q (w 0x2394476828b09f2 0x1a7405f837913ee 0x38c0674255867a 0x48409940cf870a) (w 0x9860718011070a 0xfb427c821d0009 0xeea10ec0bf000b 0x3ce0e280f3029e)) (q (w 0x11e07e80470411 0x5a40238f91014d 0x134403484b4829f 0x286050837480d3) (w 0xce4374809f0136 0x1ebc17687b48137 0x9b20e2c0ad0f66 0xa8c3bb81c5030e))) (q (q (w 0x2607380091b22 0x26c0f9816d02fa 0x1d7c03482330d9e 0xd2c227845b131e) (w 0x3f409e8cc102ae 0x53c00381e503f2 0x93c259409b82d2 0x6440f7414f899a)) (q (w 0x1d401a82c30e7a 0x13aa01ac14f036e 0x1ca03ac4b51ac2 0x2f425a414f969a) (w 0x2f626886cf0c9e 0x222a04dc09b0069 0x33415441c58c56 0x17c0e280cd85c2)))))) (q (q (q (q (q (w 0xde44fb83390dd2 0x7bc04581c483df 0x1b3c1bc89f700be 0x22e0fc809b1f22) (w 0x263c0b885e9010d 0x37d445d408782ae 0x7b20f7c8b91186 0xf0c12a41ed81ce)) (q (w 0x17a46c8808d160a 0x34c073816b0776 0x7bc0ab898f027a 0x124046cf9103f2) (w 0x5f404d808b0412 0x93e4f3895a83e7 0x7bc0f9809f0c9a 0x27dc04581f90092))) (q (q (w 0x82404d8f9106f2 0x7bc45e41f38d9e 0x234004885e83df 0x50409e8f9101a6) (w 0x5b40f68157131e 0x1934127823e8013 0x7e40f78009013e 0x267c8837913ee)) (q (w 0x263c0b88087103d 0x1b3c004408d82ae 0x2604d808b03e6 0xa143c7865305c9) (w 0x6c40bf8133011a 0x14ac12383911b1e 0x22e19e86d703e2 0x3e1c0f282030025)))) (q (q (q (w 0x232045c08b0302 0x34c04a80131882 0x50c0b481e50406 0x792009c08b00f6) (w 0x24003c013000e 0x1ba406640138136 0x874445408b8672 0x12404588831112)) (q (w 0x263c00481e50162 0xde44fb81570e1a 0x126009809b1f22 0x4c02480a1013d) (w 0x9c7c883390dd2 0xe2004c6cf0012 0x1cf400480e700be 0x1c9c3c2401381fa))) (q (q (w 0x22c1588883089e 0x55c391863d028e 0x3f4009873d0002 0x53a009c0090136) (w 0x4c0fd4039828e 0x1b3c00480fd0e7a 0xe4c3fe829a8027 0x22c441888b0fca)) (q (w 0x12602f80830002 0x2360e0830b058d 0x21743f08b3b10c9 0x32c0468855012b) (w 0x34c0a181bf1b22 0x1c8c09982850406 0x88c0bb408d82ae 0xfb40ad8ced01ca))))) (q (q (q (q (w 0x222c05f801d0afe 0xcbc44188891126 0x263c19c87510dd2 0xcd404a401d82ae) (w 0x23400e409590aa 0x55c39180950002 0x74c00e888c811b 0x1e404a832f011a)) (q (w 0x1c8c19c86e90406 0x3e44024813302ae 0x4cc14280270136 0x2636780090026) (w 0x4e42e824910bd 0x1ebc3d68df50f55 0x3abc68d401d8876 0x22024c1131822))) (q (q (w 0xec3d0408d82aa 0xa6151832f0052 0xee42f808b109d 0x5bc1c280290b35) (w 0x55c4c783390dd2 0x1b3c00481210076 0x39c04b402980be 0x1d0c19783751b1a)) (q (w 0x5bc1518515012f 0x217433a88648137 0x28cc295409f90c6 0x27c04d819f045a) (w 0xe14071816f00f6 0x1ba408280ff0242 0x3e440ab898f0672 0x1b3c0048029011a)))) (q (q (q (w 0x222c02880048053 0xcbc0e288831112 0xce4374805f0076 0xde44fb81570e1a) (w 0x5bc027859b1f22 0x1d7c0ab898f070a 0x240908f910696 0x50c1ba403b8052)) (q (w 0x1243a18097065e 0xe140b780e30546 0x1ba40048121012a 0x55c391898f0672) (w 0x1b3c01d80291f22 0x43453582ba8053 0xa47c8873d01fe 0x22c3c2403b8012))) (q (q (w 0x55c39182b1089e 0x1b3c000805f025e 0x4540f840498242 0x3abc07083cb1336) (w 0x7840a780d909be 0x2540e082a30922 0x5bc071807b0092 0x55c391898f070a)) (q (w 0xcc04680090242 0x3e4439e81cd0076 0x76c1dd40098052 0x72014c13d01ce) (w 0x61c32981590eee 0x17c36780130052 0x240fc8157131e 0xee7c880a71f22)))))))) (q (q (q (q (q (q (q (w 0x1fec3f88df50fe5 0x194c1c28e930252 0x5fc36781ef0026 0x240fc802900be) (w 0x1e7c8803b000e 0x3a4c05683730635 0x254151838502b2 0x61c0ab898f0e46)) (q (w 0x1cc2fb812702fe 0x1b3c0a08029028e 0x14aa014c1cb1f22 0x56403d878f1bfa) (w 0x2a9201dc33d0dae 0xea024c1b71a3a 0x91c0628133050a 0x39c0a180990662))) (q (q (w 0xa8c01d40518266 0x1440ab8723012a 0x74c04c8331048e 0x1e40998143050a) (w 0x3e4402f810b0052 0x2400386cf01ce 0x2402f829c800f 0x5bc151878e8053)) (q (w 0xee0ab898f070a 0x4840148187030a 0x19a014c6cf000e 0x48408583850546) (w 0x2401486cf000e 0xee01b803a80a3 0x1c367810b0242 0x1e004802900a2)))) (q (q (q (w 0x1d41ea893b008d 0xa67c880a702d2 0x87c023817d007d 0x5c43bb807b003a) (w 0xf544c780290546 0x7e42688013099a 0x29c09e84d300ee 0x5a40ab8075099e)) (q (w 0x11fa009c6cf1f22 0x288c0e38ad309f2 0x13ac064821f0232 0x1bcc0ab898f0242) (w 0x3e442688023067a 0x7600480070026 0x116c275838f0599 0xe14071848d0956))) (q (q (w 0x4c004801d0242 0x171424b40138d9e 0x2a40c4401d8756 0x139431c807708da) (w 0x13cc1d783db07ba 0xcac00e80c709d6 0x52c31f816d02fa 0x5a400980070012)) (q (w 0x79406881328047 0x11f470240238046 0x761d58497003a 0xec420a83db0655) (w 0x7600e80c709d6 0x8e00980090046 0x4c0048121019d 0x4c004801d0046))))) (q (q (q (q (w 0x44403040138d9e 0xaec024825f09e6 0x8e02281b7090a 0xa600480130396) (w 0xbf40a980790355 0x3e4436782110b8e 0x1904095403f8396 0x263c0d381790196)) (q (w 0x3812024c1570e1a 0x12419a40519066 0x125c028826f034e 0xcc00084ef09d6) (w 0x72c0b086cf000e 0x240098029007e 0x5e475783ca800f 0x13bc27584911296))) (q (q (w 0xec1c2803301c6 0x1b3c01480070242 0x224a003c0090026 0x222c44187e504ea) (w 0xc5448380ca8013 0x12c1ba84cb05f2 0x179412286068027 0x3304109844f050a)) (q (w 0xb240a0804700d2 0x1c01a834b0ebe 0xf7407982c48053 0x124417a83cb00d6) (w 0xc54065801701ee 0x2f406f84cb05f2 0x80c0998201050a 0xd41648029004e)))) (q (q (q (w 0xa67c880070096 0x5201ac11b0995 0x51c07883bb00d6 0x560a0813d000e) (w 0x3ec12a8b950371 0xcf437981ef0032 0x69201dc0071f22 0x71401d820907d2)) (q (w 0x3e44025837913ee 0x540a081f90052 0x29401c403b800e 0x1cf4003803b0276) (w 0x64a00ac0151f22 0x30c2ce403982c6 0xe1403d852b0496 0xee02580e302e2))) (q (q (w 0x15640f186d50a55 0x5140c7806b0076 0xa431e814b0266 0x540d6833d0d3a) (w 0x3dc2ac403b800e 0xbe418a80cb002e 0x9c00981450996 0x6b41bc89f700b2)) (q (w 0xa400a803b0096 0x1a009c0071f22 0x15741594015844a 0x63c0a580178592) (w 0x6b410d81330022 0x52c0c781328023 0x1641158132804f 0x44013837913ee)))))) (q (q (q (q (q (w 0x4c10d8015035a 0x1b3c7c880070096 0xbdc72780248023 0x12009c04b05e2) (w 0x220c1f680bf01ca 0x1c344c788891116 0x161bc89f702ae 0x84c0c9819d0025)) (q (w 0x4407f8105000e 0x96008812f0027 0x1ac02580350009 0x3c404180250772) (w 0x52c7c88011025e 0xca40ae4005800e 0x940358506804b 0x1cf40a58005094a))) (q (q (w 0x3e4400380110242 0xaa417c80da800b 0x44090833d0de6 0x27dc002801300b2) (w 0x1c0258f9106f2 0x9672e83848027 0x1bcc012837f0a55 0x263c0b7807b067a)) (q (w 0x4bc008402582ae 0x4ec02140138026 0x1cf400380050026 0x141c01a40059f22) (w 0x12c0a580f11972 0x1636780048027 0x86c0094015802a 0xc4116852a8027)))) (q (q (q (w 0xe472782f706f6 0x12c086810501fe 0x132c1308922804f 0x44025802700b2) (w 0x263c00280150026 0x1c1bc89f702ae 0x62466d40139f22 0xbc0eb8cfd006e)) (q (w 0x294007856f06f6 0x12c0098161083e 0x140088f910e7a 0x1e82007c015000e) (w 0x92c44588931bc6 0x4fc10c852b004a 0x48402580ff041a 0x4400a8f9100de))) (q (q (w 0x63c0a5822705ce 0x1c002813b0436 0x63c0a5801d001e 0x1410d800f0276) (w 0x167c486cf000e 0x1f9400481291105 0x25d40478122800f 0x1b5420b400986f2)) (q (w 0x654069803d030e 0x7e4004827b01f2 0x3e07a83bb000a 0x5ac107808f010d) (w 0x24620800f01a6 0x1407a85790776 0x147aa805f03f2 0x240c385bc801f))))) (q (q (q (q (w 0x7e400280f50776 0x260028f55001e 0x794099843f1bc1 0xf8c00240098012) (w 0x5ba007c00506fa 0x2224427801180aa 0x6341be8593011e 0x9e44c78563001e)) (q (w 0x440ac400f800a 0x3a009c08f0023 0x2524445400f8012 0xe544448891109e) (w 0x3c06a83790e6e 0x4a007c009000a 0x9e44c780158ac6 0x213c012c8891012))) (q (q (w 0x7fa013c0050012 0x14f41de851116ee 0x9c44586670a52 0x213c40488850376) (w 0x1cdc31e80091112 0x14723800506f2 0x9e44c78012804f 0x1446f885f1042)) (q (w 0x4e2b18009004e 0x25d439b80ab0bb1 0x239c0b983790eba 0x237c44680130232) (w 0x9c41088cd10be 0x188400480050c7a 0x391c0124013801e 0x1c5c0d740278016)))) (q (q (q (w 0x132427683f70512 0x8140ff804f01da 0x288c0dd8df50a7a 0x2214449888b0cce) (w 0xde439b88891012 0x280400580299c8e 0x9e01381730eba 0xbe14482fb05bd)) (q (w 0x132a00ac8210029 0x46447380ab020e 0x19cc01780150063 0xd2c4c789750e6e) (w 0x121c446827906f2 0x2084466885f11be 0x240028013004e 0x1694004c00f0c42))) (q (q (w 0xa242fe8148801f 0x7fc02780ed0992 0x6ec2a084190a22 0x2024442888b0cce) (w 0x1cdc4448891109e 0x4e1a5875f06f2 0xce4374832f1b75 0x142c2644027800a)) (q (w 0x13c07682530702 0x263c0ac84dd0022 0x19cc017875f02ae 0x30a01ac18d0696) (w 0xd62b58035046e 0x3b4264853f0485 0x75417182951866 0x36d418289431c1a))))))) (q (q (q (q (q (q (w 0x206446288e311ba 0x4b4013802f006a 0xd2c339837912ea 0x1741544027800a) (w 0x191c2f684050186 0xde19c86e90c7a 0x178201cc2350b61 0x3bc2fe86c90392)) (q (w 0x8401dc4c90006 0x1ba411b8159009e 0x20041a5875f0672 0x1504292885d040a) (w 0xcf442b80390a42 0x216c1bc87370b2a 0x218c42e80370186 0x9c400885b0b2a))) (q (q (w 0x18f40078013000a 0x9e002800900be 0x81471685450e75 0x32e428881d503fe) (w 0x288c0dd812d0dca 0x213c40488851116 0x1cdc31e85b31112 0x6ec01a403786f2)) (q (w 0x131c6d887ce8073 0xe609680391b6a 0x6f4202852714c5 0x25d412186470bda) (w 0xf04196403d86f2 0xf411a84191c5a 0x2cc02b8253049a 0x40c087808f0186)))) (q (q (q (w 0x200442d859510ba 0x188431e85b30072 0x169401b83790e6e 0x1402f80270c42) (w 0x23c00240278012 0x263c3438010806f 0x461bc897502ae 0xbfc16f4039811e)) (q (w 0x142c0cd403f8512 0x13e476984d517ca 0x13c076820503fa 0x56434385730022) (w 0x1d7c1bc873712ea 0xd2c33981bb007e 0x11e0028043811e 0x77c10284ed1c95))) (q (q (w 0x13742b9804f01da 0x14841a5875f02b2 0x1261bc87370376 0x20a411e88eb011e) (w 0x11e00285b3008e 0x1cfc389853108ad 0x11bc1eb85470e76 0xb7448e823b0c0e)) (q (w 0xce43b781b305b6 0x8ea028c0ed0bf2 0x90c264830903be 0xfe028803f0482) (w 0x5640b7804f01da 0xce43b78157131e 0x1d7c339837912ea 0x237446288190696))))) (q (q (q (q (w 0x238c472808f0bf2 0x11e2d98005008e 0x2db413e840b0ded 0x6f4010841880a3) (w 0x5640b7805700a2 0x8bc3bc8157131e 0xce43b783790e6e 0x358c42e808f00a3)) (q (w 0x8cc432859510c6 0x11c400885710b6 0x14007834b0ebe 0x12202ac0270012) (w 0x25d4343801109f2 0x18842d9808f06f2 0x199a024c0050023 0x14dc17c83330996))) (q (q (w 0x12342e586330c6e 0x56407180e90f9e 0x12400283790e6e 0x9c0078005011e) (w 0x213a007c00900aa 0x17840bd82a90286 0x215c11085350c02 0xd2c3af83390dd2)) (q (w 0x20040de80030d92 0x77c276854a8007 0xe04120802107a6 0xfa442740598832) (w 0x30dc739841b0c72 0x13c02b80590006 0x18842d9815902de 0x55c4c788651002)))) (q (q (q (w 0xd2c3af837912ea 0x23c42e859510b6 0x9c02a800f0b4a 0x39c001c009000a) (w 0x3e1f280248013 0x237c0ab898f0029 0xc10181f9001e 0x2a004c009000a)) (q (w 0x24005c85f01ce 0xa2004c0050006 0xde41a5875f13ee 0x3c02188f0801f) (w 0x2334018888c802b 0x54310800f1042 0x25d415b81bb01e2 0x2222007c3790e6e))) (q (q (w 0x39c00788df1c8e 0xc00280090016 0x2e51883788013 0x22007c0eb06b5) (w 0x6cc24440158b4a 0x9040ac81fd040a 0x961bc89750016 0x5d406e4027811e)) (q (w 0x15143e781250fe2 0x5640b780e301d2 0xa640c8157131e 0x3e11c800f0a7d) (w 0x231440c82b7004d 0x3c0148090804f 0x185c6198c2b0f56 0x237401380e71112)))))) (q (q (q (q (q (w 0xc15b8819118a 0xd2c33983390dd2 0x11a007c005002a 0x3c00a80090022) (w 0xd40094011800a 0x4431e80e70092 0x24001800f0376 0x14d2007c005002a)) (q (w 0x56410281fd009e 0xde44ba800b0482 0x14d2008c34b0ebe 0x39c02c884f049a) (w 0x20042d982b70c42 0x358c028401390ae 0x15c00988630466 0x5640b78011009e))) (q (q (w 0x263c15b8865011e 0x1d7c1bc897502ae 0x216c42b88010696 0x42009c85d0b2a) (w 0x216c42b82b7011e 0x84292401190ba 0x13c02b84d50a6a 0x55c4c7815902de)) (q (w 0xd2c3af83790e6e 0x8dc2888524804f 0x93461980270472 0x18f400880e7109e) (w 0x216c2ca885d0026 0x1cdc007880110ae 0x14004801506f2 0x12001c003056e)))) (q (q (q (w 0xe00181210206 0x260c6818b1011 0xb4c07484ff0f85 0x30ca007c159000a) (w 0x3c12d802f119a 0x90c120820509aa 0x56407680eb0dae 0x1419e89890d0e)) (q (w 0x306c0a58cb8801f 0x17f45cc85e28023 0x9415b80111122 0xcf44c4868701c6) (w 0x1f0c1a5875f050e 0xb4a008c15901d2 0x3a43e1801109fe 0x56400782dd000a))) (q (q (w 0x185c49680d68023 0x1ba400782db0022 0x3e00281590672 0x3c4738e471115) (w 0x3712007c05f000a 0x141de80af197e 0x3e2d3800e8023 0x3a009c51b0481)) (q (w 0xa007c003006e 0x17c42740158b4e 0x5442f80051c8e 0x3e00185ab001e) (w 0x561fc80f9091d 0xa012c10f0009 0xf7c47840278b56 0xa619c80c304b6))))) (q (q (q (q (w 0x391c4498ad716e1 0x220a017c8f30fb2 0xef46e283ed00a6 0x1f0c3a28bb90922) (w 0x1d440ab870d1116 0xc65f380050672 0xfc42a289511855 0x239c24883bd1b8a)) (q (w 0x1a1c009825b119a 0x50c1dd403581c6 0x704032806301ce 0x1c3401a80311b16) (w 0xbc0b781210de6 0x38c0748157131e 0x9c19e898902b2 0x23c0028003001e))) (q (q (w 0xfc4213402f800a 0x17ec3388c7b085e 0xb7408b86070bfa 0x2c121825704a2) (w 0x18c53481f9089e 0x55c38680650082 0x1419e89890d0e 0x23e444981c101c6)) (q (w 0x3ac47688d911e6 0x14543d9400b81da 0x90c0b382dd0ea6 0x18c53481f9089e) (w 0xcf44c480650082 0x38c002834b0ebe 0x5640e080e90196 0x55c4c7816f0242)))) (q (q (q (w 0x23c4222803e8063 0xdd401888cd11ce 0xce43b786d70016 0x262434385190052) (w 0x56407680eb067a 0x55c4c7816f0242 0xc017808f000a 0x2e0138005001e)) (q (w 0x2a013c4c90485 0x1e72005c0030b4e 0x391c427820b0262 0xa642e885f000a) (w 0x215461483350fc1 0x16ac42e88650052 0xc002808f0b4e 0x31aa001c00f0016))) (q (q (w 0x2e0af80150462 0x23c19e8323021d 0x156c57b400f84b6 0x561928acd03b2) (w 0x32e476280990035 0x1dec0a581f70342 0xa600280150096 0x28c0818121002d)) (q (w 0x381200ac01d002a 0x5e0d48acf08c6 0x5400b8e470e09 0x854014801d0016) (w 0x342c4a54015800a 0x125c22d81cf043e 0x20c26884eb09de 0x17a40da40178096))))))))) (q (q (q (q (q (q (w 0x12c047888304d2 0x3a4a00ec0050006 0x23c33b816f0226 0xcf44c7801d001e) (w 0x14025801702ae 0x5e2d58003002a 0x98c0f381830239 0x388c17c810905ea)) (q (w 0x17e413480e3122e 0x224c04788910b26 0xce43b78889111a 0x3c002401d8096) (w 0xb24567811e8053 0x24c0b78121193e 0x263c0058029011e 0x5400b801d02ae))) (q (q (w 0x2e00280030b56 0x30cc2ac80190a61 0x5bc0618b9301c6 0x23cc47888bd02b2) (w 0x2c00788cd011e 0x1bcc4c48009003a 0x5c0ab833d131e 0xc0258215002a)) (q (w 0xbd2004c5ab000a 0xc3c154400b8332 0x32e4283801a802b 0x12c0a5818f01e2) (w 0x13ac1758af2802f 0x220c03283d51016 0x23c08987e51852 0x7aa00cc88b000a)))) (q (q (q (w 0x1d143d08751086e 0x224c02d8bd70032 0x222c0028c03002e 0xc00482070096) (w 0x3d540028003001e 0x68a00cc009000a 0x52c00b801102ca 0x48408780e31116)) (q (w 0x12c0ab870d0206 0xdd400480050006 0xc00c80090096 0x3d540028003001e) (w 0x18e2007c009000a 0xaa417c81d90a5a 0x12c446833d0de6 0x52c1f481a28023))) (q (q (w 0x4e45cc8752802f 0x23cc5c98c2b0d8e 0x1d7c07180b3002e 0x30c0ac81030de6) (w 0x44478833d0696 0x2084466800505aa 0x1072008c04b111a 0x447aa401780a2)) (q (w 0x14001800f011e 0x3e2d380098012 0x15c01e823500b1 0x262434380b309f2) (w 0x37dc04c4011867a 0x43c07184310182 0xc0a581f7000a 0x9a00cc00f0012))))) (q (q (q (q (w 0x94c61586a50386 0x1df426d80c68037 0x14025810f01c6 0x24001800f0032) (w 0x90c2b485e08033 0x8400f81391b8a 0x6e615801b0d8e 0x6a00ec1370485)) (q (w 0xd2c3af81570e1a 0x23c19e89890d0e 0x2ec05c87528037 0x1d7c1c28159009a) (w 0x2dc303401f8696 0x1b42ce4021816a 0x1444985a50206 0x288c00b40278096))) (q (q (w 0x9c2fc85a51116 0x202444288891122 0x24001804b011e 0x9e00c800f000a) (w 0x42014c5a50011 0x23ac47185b1049a 0xcf40478103021e 0x15641b6800a8023)) (q (w 0x1bcc0e8806d0296 0x48408780e3067a 0xea005c0050206 0xf411a84190782) (w 0x13e4126825300ae 0x239446c88ed0b62 0x1a1c05980110016 0xb54047810f0206)))) (q (q (q (w 0xcf44c486f30b66 0xa4002834b0ebe 0x6400780090006 0x1634561400b804e) (w 0x1d4c22b83a708e2 0x30ac37a86c70272 0x16c412682531866 0x1bcc5c989890d0e)) (q (w 0x14d4353801c8023 0x1a1c2d8824d1856 0x4d4008401d9312 0x55c4c7816f003a) (w 0x1bcc5c9834b0ebe 0x4600f8021067a 0x1b2c2f0817b0995 0x6f429a84d50c02))) (q (q (w 0x16c402b824d00b2 0x235447588e3047a 0x23c343834b0ebe 0x40c059833d1312) (w 0x6c2d8401d821e 0x2cc19e88c511ba 0x5a00dc10f0206 0x2624343801109f2)) (q (w 0x7d2008c5f9067a 0xa1c69b8057037a 0x4428585091192 0x742fc8b930036) (w 0x43c08186870166 0xcf44c486f3011e 0x16941a5875f0e6a 0x6400780270016)))))) (q (q (q (q (q (w 0x16cc00182d5000a 0x21418f40038012 0xb4c03e85bf056a 0x262437982790e1a) (w 0x2619c8751067a 0x5bc071812103b9 0x23c00180051a4a 0x391c000400b800a)) (q (w 0x2152007c0050006 0x19c008c7e10452 0xcd40084017866a 0x2e13f800a8023) (w 0x9200cc0e90049 0x1400b801b8546 0x130a00bc00b0006 0xac19e401d8006))) (q (q (w 0x8602f8016803f 0x351430685750399 0x1214219831719ca 0xc0db80170096) (w 0x9400c8010804b 0x5c02580050196 0x30a403388548023 0x219442e83350fc2)) (q (w 0x84025801b011e 0xc00b80050022 0xc00f80048023 0x2740c88196802f) (w 0xc0088433036e 0x6e313879c8033 0x1442780391111 0x3a00fc5ab0ac6)))) (q (q (q (w 0x642d5800f803a 0x5441be4019803e 0x7600180050066 0x40415a82bf0f29) (w 0x2c00c401f8f4a 0x8600180888033 0x1400180c50b25 0x9e001814c804b)) (q (w 0x1344001840d09d5 0xae00180448053 0x196a017c00302a5 0x1e843f288830102) (w 0x13fc00c80051116 0xa601480830022 0x6400285a70011 0xa4013801109fe))) (q (q (w 0xbc2688020804f 0xa6268802a8043 0x1e843f28f711105 0x250c12981e88057) (w 0x383400a80ab01d6 0x4043cb87a70f5a 0xc3d987ab003e 0xd2c33983390dd2)) (q (w 0x263c015837912ea 0x3c1200ac00504f2 0x5404082590026 0x263c015837912ea) (w 0xac00d800504f2 0x9e419e898f0052 0x6400280270042 0x4e041801109fe))))) (q (q (q (q (w 0x1a00ac00300e1 0x6e00980190226 0x1e8416980811425 0x220c2d3888d0036) (w 0x64002888b1126 0xb200dc0150026 0x7e00880030306 0x1fc17c854d0001)) (q (w 0x10b400180050996 0x6c001803309d6 0x5e42e84001802a 0x23c0198007199a) (w 0x256444180110006 0x1400c888b06f2 0x972003c0250026 0x56400480e303c2))) (q (q (w 0xcc00c80070002 0x7c0478003004a 0x337c2504001800a 0x223412e8485096e) (w 0x5c233838901c6 0x4c42788890f42 0x6400280010e7a 0x1e00f80030022)) (q (w 0x439e80030045 0x3c00340098032 0x85a003c0010012 0x6439e80130006) (w 0x1f92004c001000e 0x243c5cd888d096e 0x124424683bd089e 0x220c0dd801701c6)))) (q (q (w 0x213c44488931122 0x2400e8011000a 0x5cc4d4834b0e6a 0x2c0098001000e) (w 0x440c2800c8003 0x1ce80030002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h94 h95 h107 h108 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2574731 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3983,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1037,(R u34 Z1906 34),Z2972⟩,⟨⟨(R u15 Z308 15),Z4066,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1228,(R u98 Z2160 98),Z3399⟩,⟨Z568,Z1399,Z2537,Z3651⟩,⟨Z820,(R (R Z1628 u30 30) u31 31),Z2756,Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u39 Z1965 39),Z3071⟩,⟨⟨(R Z377 u16 16),Z4093,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1265,(R Z2298 u47 47),Z3489⟩,⟨Z618,Z1426,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1694 65) 98),Z2804,Z3903⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2052 112),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),Z2337,Z3543⟩,⟨Z653,Z1464,Z2656,Z3800⟩,⟨Z938,(R u39 Z1765 39),Z2878,Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1197,Z2096,Z3317⟩,⟨⟨(R Z510 u66 66),Z4155,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1364 u31 31) u59 59),(R u112 Z2369 112),Z3594⟩,⟨(R u94 Z713 94),(R u94 Z1533 94),Z2699,Z3839⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1044,(R u34 Z1917 34),Z2991⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4073,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1239,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3434⟩,⟨Z575,Z1403,(R u34 (R u18 Z2551 18) 34),Z3682⟩,⟨(R Z824 u79 79),(R u94 Z1643 94),Z2767,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3092 u59 59)⟩,⟨⟨Z402,Z4097,Z402,Z402⟩,Z1274,Z2307,Z3496⟩,⟨(R u15 Z622 15),Z1432,Z2623,Z3756⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2841 119) 127),Z3911⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4032,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1176 u95 95),Z2056,Z3220⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R u82 Z1325 82) 94),Z2349,Z3559⟩,⟨(R Z665 u79 79),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2671,Z3810⟩,⟨Z952,(R u107 Z1792 107),(R Z2882 u55 55),Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4051,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1205,Z2109,Z3323⟩,⟨⟨(R u15 Z518 15),Z4159,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1370,(R u112 Z2476 112),Z3614⟩,⟨(R u15 Z735 15),(R u94 Z1538 94),Z2719,Z3848⟩,⟨(R u82 Z1000 82),(R u39 Z1854 39),Z2948,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3997,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1058,(R u98 Z1937 98),Z2997⟩,⟨⟨Z329,Z4077,Z329,Z329⟩,Z1247,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3458⟩,⟨Z597,Z1410,(R u98 (R u82 Z2577 82) 98),Z3691⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1657 u95 95) u128 128),Z2779,Z3891⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u39 Z2015 39),Z3112⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,Z1283,(R Z2324 u111 111),Z3517⟩,⟨(R u15 Z631 15),Z1438,(R u119 Z2632 119),Z3774⟩,⟨Z917,(R u98 Z1736 98),(R u119 (R Z2855 u103 103) 119),Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4036,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1186,Z2070,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u82 Z1332 82) 94),(R u112 Z2358 112),Z3575⟩,⟨Z671,(R u94 Z1481 94),Z2682,Z3826⟩,⟨Z966,(R u34 Z1801 34),(R u119 Z2891 119),Z3935⟩⟩,⟨⟨⟨Z261,Z4058,Z261,Z261⟩,Z1216,(R u34 Z2122 34),Z3328⟩,⟨⟨(R u107 Z542 107),Z4163,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1389 u95 95) u123 123),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3618⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u94 Z1542 94),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1010 82),(R u39 Z1868 39),(R (R Z2961 u123 123) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z1070,(R u98 Z1948 98),Z3007⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4088,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1256,(R (R Z2244 u43 43) u48 48),Z3464⟩,⟨(R Z614 u108 108),Z1415,Z2594,Z3729⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2793,Z3899⟩⟩,⟨⟨⟨Z146,Z4021,Z146,Z146⟩,Z1135,Z2027,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨Z643,Z1442,Z2652,Z3791⟩,⟨Z934,(R u98 Z1742 98),Z2874,Z3920⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4043,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1190,(R Z2088 u43 43),(R u63 Z3269 63)⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,Z1344,Z2363,Z3582⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1528 94),Z2692,Z3830⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),Z2920,Z3939⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4062,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1224,(R u34 Z2137 34),Z3339⟩,⟨⟨(R u107 Z554 107),Z4167,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1394,Z2499,Z3635⟩,⟨(R u112 Z816 112),(R u94 Z1551 94),(R u119 Z2742 119),Z3873⟩,⟨Z1023,Z1898,Z2966,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3984,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u34 Z1910 34),Z2977⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4069,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1231,(R u98 Z2161 98),Z3403⟩,⟨Z569,Z1400,Z2538,Z3665⟩,⟨(R u112 Z821 112),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2757,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u39 Z1971 39),Z3086⟩,⟨⟨(R Z378 u16 16),Z4094,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1267,(R (R Z2299 u47 47) u61 61),Z3491⟩,⟨(R u15 Z619 15),Z1427,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1695 65) 98),Z2805,Z3905⟩⟩,⟨⟨⟨Z185,Z4029,Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),Z2053,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2338,Z3545⟩,⟨Z654,(R (R Z1468 u30 30) u31 31),Z2664,Z3803⟩,⟨Z941,(R Z1770 u43 43),Z2879,Z3925⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4048,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1199,(R u107 Z2102 107),Z3318⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,(R (R Z1366 u31 31) u59 59),(R u112 Z2370 112),Z3595⟩,⟨(R u94 Z716 94),(R u94 Z1534 94),Z2700,Z3840⟩,⟨(R u82 Z997 82),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1046,(R u34 Z1922 34),Z2992⟩,⟨⟨(R u15 Z317 15),Z4074,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1241,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3445⟩,⟨(R Z587 u16 16),Z1404,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),(R u94 Z1644 94),Z2768,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 (R u82 Z1107 82) 94),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3093 u59 59)⟩,⟨⟨Z403,Z4098,Z403,Z403⟩,Z1277,Z2309,Z3498⟩,⟨Z625,Z1433,(R u119 Z2626 119),Z3763⟩,⟨(R u82 Z912 82),(R u98 Z1730 98),(R u127 (R u119 Z2843 119) 127),Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4033,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1182,(R u112 Z2057 112),(R u94 Z3222 94)⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),(R Z2351 u48 48),Z3560⟩,⟨(R Z666 u79 79),(R (R Z1473 u31 31) u61 61),Z2673,Z3813⟩,⟨Z960,(R Z1795 u103 103),(R Z2883 u55 55),Z3932⟩⟩,⟨⟨⟨Z244,Z4052,Z244,Z244⟩,Z1210,Z2115,Z3324⟩,⟨⟨(R u15 Z524 15),Z4160,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1375,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),Z3615⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u94 Z1539 94),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u82 Z1007 82),(R u39 Z1855 39),Z2958,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R u98 Z1942 98),Z2998⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,Z1248,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3460⟩,⟨Z599,Z1412,(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),Z1659,Z2781,Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u39 Z2017 39),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4102,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1285,(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨(R u15 Z632 15),Z1439,(R u119 Z2633 119),Z3786⟩,⟨Z922,(R u98 Z1737 98),Z2859,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4037,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1187,Z2074,(R u63 Z3265 63)⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R u82 Z1334 82),(R u112 Z2359 112),Z3577⟩,⟨Z680,Z1490,Z2683,Z3827⟩,⟨Z967,(R u34 Z1802 34),Z2897,Z3936⟩⟩,⟨⟨⟨Z262,Z4059,Z262,Z262⟩,Z1217,(R u34 Z2125 34),Z3333⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,(R (R Z1390 u95 95) u123 123),(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3619⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u94 Z1545 94),Z2736,Z3861⟩,⟨(R u82 Z1011 82),Z1877,(R Z2962 u123 123),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1071,(R u98 Z1949 98),Z3015⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4090,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1259,Z2276,Z3465⟩,⟨(R Z615 u108 108),Z1421,Z2597,Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u1 Z1669 1) 34),Z2794,Z3900⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,Z1141,Z2030,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),Z2329,Z3539⟩,⟨Z650,Z1444,Z2653,Z3793⟩,⟨Z935,(R u98 (R Z1745 u66 66) 98),Z2875,Z3921⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1191,(R u107 Z2091 107),(R u63 Z3271 63)⟩,⟨⟨Z486,Z4152,Z486,Z486⟩,Z1349,Z2365,Z3589⟩,⟨(R u94 Z700 94),(R u94 Z1529 94),Z2693,Z3832⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),Z2921,Z3941⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,Z1225,(R u98 Z2148 98),Z3341⟩,⟨(R u107 Z558 107),Z1395,Z2512,Z3637⟩,⟨Z817,(R u94 Z1552 94),(R Z2751 u125 125),Z3874⟩,⟨Z1025,(R Z1899 u103 103),Z2968,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3985,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R u34 Z1911 34),Z2978⟩,⟨⟨(R u39 Z310 39),Z4071,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1235,(R u98 Z2163 98),Z3405⟩,⟨Z573,Z1401,Z2539,Z3668⟩,⟨(R u112 Z822 112),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2761,Z3882⟩⟩,⟨⟨⟨Z113,Z4011,Z113,Z113⟩,(R u18 Z1083 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3088⟩,⟨⟨Z398,Z4095,Z398,Z398⟩,Z1268,(R (R Z2300 u47 47) u61 61),Z3493⟩,⟨(R u15 Z620 15),Z1429,(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨(R u82 Z907 82),(R u34 Z1719 34),(R u127 (R u119 Z2834 119) 127),Z3908⟩⟩,⟨⟨⟨Z186,Z4030,Z186,Z186⟩,(R u119 Z1159 119),(R u112 Z2054 112),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),Z2339,Z3550⟩,⟨Z663,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2665,Z3806⟩,⟨Z948,(R u107 Z1780 107),(R Z2880 u55 55),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1200,(R u107 Z2103 107),Z3319⟩,⟨⟨(R u15 Z513 15),Z4157,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2371 112),Z3596⟩,⟨(R u94 Z717 94),(R u94 Z1535 94),Z2707,Z3841⟩,⟨(R u82 Z998 82),(R Z1850 u108 108),(R (R Z2938 u59 59) u61 61),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3991,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,(R u98 Z1932 98),Z2994⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4075,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1242,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3451⟩,⟨(R Z588 u16 16),Z1406,(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),(R u94 Z1646 94),Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1113 82) 94),Z2011,(R Z3094 u59 59)⟩,⟨⟨Z404,Z4099,Z404,Z404⟩,Z1280,Z2320,Z3500⟩,⟨Z628,Z1436,(R u119 Z2627 119),Z3765⟩,⟨(R u82 Z914 82),(R u98 Z1732 98),(R u127 (R u119 Z2847 119) 127),Z3913⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,Z1184,(R Z2060 u103 103),(R u94 Z3223 94)⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),(R u112 Z2356 112),Z3570⟩,⟨(R Z667 u79 79),(R u94 Z1478 94),Z2678,Z3817⟩,⟨Z961,Z1799,(R Z2884 u55 55),Z3933⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,Z1211,Z2117,Z3325⟩,⟨⟨(R u15 Z529 15),Z4161,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1381,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3616⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u94 Z1540 94),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u82 Z1008 82),(R u39 Z1866 39),(R (R Z2959 u123 123) u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,(R u98 Z1943 98),Z3003⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4083,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1251,Z2239,Z3462⟩,⟨Z612,Z1413,(R u98 (R u82 Z2586 82) 98),Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2787,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1130,(R u39 Z2018 39),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1286,(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨(R u15 Z633 15),Z1440,(R Z2644 u123 123),Z3787⟩,⟨Z924,(R u98 Z1739 98),Z2871,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1188,Z2083,(R u63 Z3266 63)⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,Z1341,Z2361,Z3578⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z1499 u95 95) u125 125),Z2690,Z3828⟩,⟨Z970,(R u34 Z1811 34),(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4060,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1222,(R u34 Z2131 34),Z3335⟩,⟨⟨(R u107 Z547 107),Z4165,(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1392 u95 95) u123 123),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3620⟩,⟨Z814,(R u94 Z1546 94),(R u119 Z2738 119),Z3866⟩,⟨(R u82 Z1012 82),Z1886,(R (R Z2964 u123 123) u125 125),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,(R u39 Z1959 39),Z3016⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,Z1260,Z2281,Z3467⟩,⟨(R Z616 u108 108),Z1424,Z2604,Z3735⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1689 65) 98),Z2800,Z3901⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R (R Z1151 u31 31) u55 55),(R Z2037 u48 48),Z3177⟩,⟨⟨(R u1 Z426 1),Z4129,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1303 18),Z2335,Z3540⟩,⟨Z651,Z1446,Z2654,Z3795⟩,⟨Z936,Z1746,Z2876,Z3922⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4045,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1192,(R u107 Z2093 107),(R u63 Z3273 63)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1355,(R u112 Z2367 112),Z3591⟩,⟨(R u94 Z707 94),(R u94 Z1530 94),Z2696,Z3835⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),Z2922,Z3942⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4064,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1226,(R u98 Z2151 98),Z3343⟩,⟨(R Z559 u79 79),Z1397,Z2513,Z3639⟩,⟨(R u112 Z818 112),Z1606,Z2753,Z3875⟩,⟨Z1027,(R Z1900 u103 103),Z2969,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R u34 Z1916 34),Z2989⟩,⟨⟨(R u15 Z314 15),Z4072,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1236,(R u107 Z2211 107),Z3424⟩,⟨Z574,Z1402,Z2541,Z3680⟩,⟨(R u112 Z823 112),(R (R Z1631 u16 16) u31 31),Z2762,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1089 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3089⟩,⟨⟨Z400,Z4096,Z400,Z400⟩,Z1273,(R (R Z2302 u47 47) u61 61),Z3495⟩,⟨(R u15 Z621 15),Z1430,(R u119 Z2621 119),Z3745⟩,⟨(R u82 Z909 82),(R u34 Z1723 34),(R u127 (R u119 Z2837 119) 127),Z3910⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,(R u119 Z1171 119),(R u112 Z2055 112),(R (R Z3202 u30 30) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),Z2348,Z3553⟩,⟨Z664,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2670,Z3808⟩,⟨Z951,(R u107 Z1781 107),(R Z2881 u55 55),Z3927⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1202,(R u107 Z2106 107),Z3321⟩,⟨⟨(R u15 Z517 15),Z4158,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1369,Z2380,Z3613⟩,⟨Z719,(R u94 Z1536 94),Z2710,Z3847⟩,⟨(R u82 Z999 82),Z1852,Z2946,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3992,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,(R u98 Z1936 98),Z2995⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4076,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1245,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3452⟩,⟨(R Z590 u16 16),Z1407,(R u34 (R u18 Z2561 18) 34),Z3688⟩,⟨(R u18 (R u1 Z838 1) 18),Z1649,Z2778,Z3890⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1119 82) 94),(R u39 Z2014 39),(R Z3096 u59 59)⟩,⟨⟨Z405,Z4100,Z405,Z405⟩,Z1282,(R (R Z2323 u111 111) u125 125),Z3505⟩,⟨(R u15 Z630 15),Z1437,Z2630,Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),(R u127 (R u119 Z2850 119) 127),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4035,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1185,Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R u82 Z1331 82) 94),(R u112 Z2357 112),Z3574⟩,⟨(R Z668 u79 79),(R u94 Z1479 94),Z2681,Z3823⟩,⟨Z964,(R u34 Z1800 34),(R u119 Z2888 119),Z3934⟩⟩,⟨⟨⟨Z249,Z4057,Z249,Z249⟩,Z1213,(R u34 Z2119 34),Z3327⟩,⟨⟨(R Z536 u43 43),Z4162,(R Z536 u43 43),(R Z536 u43 43)⟩,(R Z1388 u95 95),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3617⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u94 Z1541 94),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1009 82),(R u39 Z1867 39),(R (R Z2960 u123 123) u125 125),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4004,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1069,(R u98 Z1944 98),Z3004⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4084,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1254,Z2243,Z3463⟩,⟨(R Z613 u108 108),Z1414,(R u98 (R u82 Z2587 82) 98),Z3706⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2788,Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1132,(R u39 Z2021 39),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,(R Z2327 u125 125),Z3536⟩,⟨(R u15 Z634 15),Z1441,Z2647,Z3789⟩,⟨Z926,(R u98 Z1740 98),Z2872,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4042,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1189,(R Z2086 u43 43),(R u63 Z3268 63)⟩,⟨⟨Z471,Z4150,Z471,Z471⟩,Z1343,Z2362,Z3579⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1527 94),Z2691,Z3829⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),Z2912,Z3938⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1223,(R u34 Z2134 34),Z3337⟩,⟨⟨(R u107 Z548 107),Z4166,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1393 u95 95) u123 123),Z2488,Z3632⟩,⟨Z815,(R u94 Z1547 94),(R u119 Z2739 119),Z3868⟩,⟨Z1021,Z1887,Z2965,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,(R u39 Z1962 39),Z3017⟩,⟨⟨Z366,Z4092,Z366,Z366⟩,Z1262,(R (R Z2297 u47 47) u61 61),Z3488⟩,⟨(R Z617 u108 108),Z1425,(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1692 65) 98),Z2802,Z3902⟩⟩,⟨⟨⟨Z174,Z4027,Z174,Z174⟩,(R (R Z1153 u31 31) u55 55),(R u112 Z2051 112),(R Z3198 u61 61)⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,(R Z1311 u30 30),Z2336,Z3542⟩,⟨Z652,Z1447,Z2655,Z3799⟩,⟨Z937,(R u39 Z1752 39),Z2877,Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1196,(R u107 Z2094 107),(R Z3290 u48 48)⟩,⟨⟨Z498,Z4154,Z498,Z498⟩,(R (R Z1363 u31 31) u59 59),(R u112 Z2368 112),Z3593⟩,⟨(R u94 Z709 94),(R u94 Z1532 94),Z2697,Z3837⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4065,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1227,(R u98 Z2152 98),Z3395⟩,⟨Z565,Z1398,Z2525,Z3641⟩,⟨(R u112 Z819 112),(R (R (R Z1627 u16 16) u30 30) u31 31),Z2755,Z3879⟩,⟨Z1032,(R Z1901 u103 103),Z2971,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
