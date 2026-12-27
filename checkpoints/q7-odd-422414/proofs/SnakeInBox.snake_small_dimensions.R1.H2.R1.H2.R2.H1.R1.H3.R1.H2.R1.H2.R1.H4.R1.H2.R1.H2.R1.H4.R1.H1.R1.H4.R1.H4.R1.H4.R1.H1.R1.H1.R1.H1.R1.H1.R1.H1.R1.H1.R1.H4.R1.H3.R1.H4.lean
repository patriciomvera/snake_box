import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2576589 : Store4 := (node (node (node (node (node (lf 155655) (lf 123709890977949) (lf 102266795671606) (lf 155655)) (node (lf 56628003266567) (lf 16175194287) (lf 138555109113976) (lf 56628003266567)) (node (lf 1499191) (lf 3482023) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 3482023) (lf 7583965261) (lf 7583965261))) (node (node (lf 1425551) (lf 63229100089443) (lf 128655343566906) (lf 1425551)) (node (lf 58827831894059) (lf 1990771) (lf 58827831894059) (lf 58827831894059)) (node (lf 2039993) (lf 3522863) (lf 2039993) (lf 2039993)) (node (lf 7852433491) (lf 3408255) (lf 7852433491) (lf 7852433491))) (node (node (lf 5972893719) (lf 15973802150) (lf 128657222615126) (lf 5972893719)) (node (lf 1071953480082866342) (lf 2039929) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 68723570860085) (lf 3342661) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526963769431) (lf 133050571571216) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 121508719730837) (lf 15973843179) (lf 136354475212896) (lf 121508719730837)) (node (lf 16174686353) (lf 139104597409980) (lf 16174686353) (lf 16174686353)) (node (lf 7047028807) (lf 3490145) (lf 7047028807) (lf 7047028807)) (node (lf 122610379350171) (lf 138548666662936) (lf 122610379350171) (lf 122610379350171)))) (node (node (node (lf 5033385995) (lf 15101321435) (lf 123157516910646) (lf 5033385995)) (node (lf 1515687) (lf 1080995317913796782) (lf 1515687) (lf 1515687)) (node (lf 1396146124410372118) (lf 3408159) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6510223377) (lf 3375481) (lf 6510223377) (lf 6510223377))) (node (node (lf 5570256915) (lf 1892455) (lf 138550948364346) (lf 5570256915)) (node (lf 15704899755) (lf 1666395641519685682) (lf 15704899755) (lf 15704899755)) (node (lf 32439015923739) (lf 3424567) (lf 32439015923739) (lf 32439015923739)) (node (lf 1540279456911474758) (lf 3539327) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 3959660571) (lf 1621361844068098120) (lf 138552827412566) (lf 3959660571)) (node (lf 1450033) (lf 13872528070710125199416) (lf 1450033) (lf 1450033)) (node (lf 16980091067) (lf 3457359) (lf 16980091067) (lf 16980091067)) (node (lf 136904298930391) (lf 95667712540696) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 157231907782670) (lf 15973834922) (lf 133056342933606) (lf 157231907782670)) (node (lf 32439284424723) (lf 1949918) (lf 32439284424723) (lf 32439284424723)) (node (lf 6107521035) (lf 3408231) (lf 6107521035) (lf 6107521035)) (node (lf 122060556427418) (lf 117658213859356) (lf 122060556427418) (lf 122060556427418)))) (node (node (node (lf 3154255887) (lf 1843297) (lf 133053121708086) (lf 3154255887)) (node (lf 1908913) (lf 70926084153393) (lf 1908913) (lf 1908913)) (node (lf 1515577) (lf 3178789) (lf 1515577) (lf 1515577)) (node (lf 50033618231379) (lf 3187075) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 5838675991) (lf 1612345848116297798) (lf 1884262) (lf 5838675991)) (node (lf 26941189349415) (lf 16376553650) (lf 26941189349415) (lf 26941189349415)) (node (lf 1414162721943142426) (lf 3391803) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610110881943) (lf 102264245534736) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 6107127827) (lf 16712081641) (lf 131956025983066) (lf 6107127827)) (node (lf 1450159) (lf 136904768684216) (lf 1450159) (lf 1450159)) (node (lf 1540280) (lf 3490135) (lf 1540280) (lf 1540280)) (node (lf 123159866687640) (lf 117657945423896) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 204817) (lf 68726792478765) (lf 133056611369066) (lf 204817)) (node (lf 11289920813158069854226) (lf 8658034801) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6241755211) (lf 3309929) (lf 6241755211) (lf 6241755211)) (node (lf 68725987057755) (lf 128653330300956) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 122891) (lf 123709958095064) (lf 117660227125306) (lf 122891)) (node (lf 32438747504683) (lf 13577380161131920359472) (lf 32438747504683) (lf 32438747504683)) (node (lf 12416639129) (lf 3359023) (lf 12416639129) (lf 12416639129)) (node (lf 50033618214931) (lf 3416479) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 5838659591) (lf 15973810407) (lf 2031736) (lf 5838659591)) (node (lf 1360113478899417102) (lf 139104933028083) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 103366643826858) (lf 3350935) (lf 103366643826858) (lf 103366643826858)) (node (lf 1777753) (lf 123154966773776) (lf 1777753) (lf 1777753))) (node (node (lf 120409073885339) (lf 1630362445917470794) (lf 126458870415456) (lf 120409073885339)) (node (lf 16174686383) (lf 14020102025498287898684) (lf 16174686383) (lf 16174686383)) (node (lf 5839069255) (lf 3490139) (lf 5839069255) (lf 5839069255)) (node (lf 1558296054712647754) (lf 128653061865496) (lf 1558296054712647754) (lf 1558296054712647754))) (node (node (lf 19596214316) (lf 16913375466) (lf 136355548954736) (lf 19596214316)) (node (lf 16241868979) (lf 3187075) (lf 16241868979) (lf 16241868979)) (node (lf 183623811153934) (lf 3506539) (lf 183623811153934) (lf 183623811153934)) (node (lf 68725718605853) (lf 138548935098396) (lf 68725718605853) (lf 68725718605853))))) (node (node (node (node (lf 141838208024582) (lf 139103053766813) (lf 1490998) (lf 141838208024582)) (node (lf 1324114369164140550) (lf 16040943847) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1396146674501828646) (lf 3514795) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 6510223433) (lf 3359091) (lf 6510223433) (lf 6510223433))) (node (node (lf 1187857) (lf 194620672491619) (lf 131953878499386) (lf 1187857)) (node (lf 58827026554891) (lf 64329148424243) (lf 58827026554891) (lf 58827026554891)) (node (lf 16711622809) (lf 3178801) (lf 16711622809) (lf 16711622809)) (node (lf 6241853525) (lf 3441023) (lf 6241853525) (lf 6241853525))) (node (node (lf 5973155865) (lf 1908841) (lf 131955757547606) (lf 5973155865)) (node (lf 1071953480082866318) (lf 66528306077753) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 68723570860077) (lf 3162443) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287348761) (lf 136349106503696) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 221207) (lf 130857723322538) (lf 138553498501216) (lf 221207)) (node (lf 1466419) (lf 139104060407996) (lf 1466419) (lf 1466419)) (node (lf 6107537483) (lf 3514795) (lf 6107537483) (lf 6107537483)) (node (lf 14899970267) (lf 100066027552796) (lf 14899970267) (lf 14899970267)))) (node (node (node (lf 5033517067) (lf 15101321431) (lf 126456051843126) (lf 5033517067)) (node (lf 1908903) (lf 1974385) (lf 1908903) (lf 1908903)) (node (lf 101717107957911) (lf 3440927) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965201) (lf 3408249) (lf 7583965201) (lf 7583965201))) (node (node (lf 1278101) (lf 57731273482311) (lf 1753174) (lf 1278101)) (node (lf 15704998059) (lf 1666395090623021106) (lf 15704998059) (lf 15704998059)) (node (lf 1414163272303001642) (lf 3473719) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1540279456911474710) (lf 83572547584016) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 6107144219) (lf 136905372803303) (lf 123159932829786) (lf 6107144219)) (node (lf 62125695688749) (lf 13872528070710125068344) (lf 62125695688749) (lf 62125695688749)) (node (lf 16980091037) (lf 3490127) (lf 16980091037) (lf 16980091037)) (node (lf 123709622509721) (lf 100065759117336) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 237593) (lf 1941613) (lf 136354877866086) (lf 237593)) (node (lf 63225878470707) (lf 8658067577) (lf 63225878470707) (lf 63225878470707)) (node (lf 7181262859) (lf 3424615) (lf 7181262859) (lf 7181262859)) (node (lf 14765744282) (lf 119857237147676) (lf 14765744282) (lf 14765744282)))) (node (node (node (lf 139279) (lf 6510321745) (lf 136351656640566) (lf 139279)) (node (lf 1515657) (lf 13577380161132188991568) (lf 1515657) (lf 1515657)) (node (lf 66524279136309) (lf 3195173) (lf 66524279136309) (lf 66524279136309)) (node (lf 63227757764691) (lf 3219847) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 47832447000599) (lf 1612345848116297766) (lf 1917034) (lf 47832447000599)) (node (lf 26941189316623) (lf 1990834) (lf 26941189316623) (lf 26941189316623)) (node (lf 103916399648939) (lf 3473723) (lf 103916399648939) (lf 103916399648939)) (node (lf 14899937495) (lf 1179664) (lf 14899937495) (lf 14899937495))) (node (node (lf 3959644171) (lf 1925227) (lf 133055537627226) (lf 3959644171)) (node (lf 11879702673) (lf 14020102025498824900700) (lf 11879702673) (lf 11879702673)) (node (lf 1540272) (lf 3391835) (lf 1540272) (lf 1540272)) (node (lf 136354006220952) (lf 119856968712216) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 794649) (lf 68727060930637) (lf 136355146301546) (lf 794649)) (node (lf 133603213631667) (lf 8658034785) (lf 133603213631667) (lf 133603213631667)) (node (lf 7315497035) (lf 3342697) (lf 7315497035) (lf 7315497035)) (node (lf 53332555816989) (lf 131951865233436) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 3154239495) (lf 123709958095056) (lf 119859250413626) (lf 3154239495)) (node (lf 58827026571307) (lf 1085498367919587504) (lf 58827026571307) (lf 58827026571307)) (node (lf 16711622839) (lf 3408175) (lf 16711622839) (lf 16711622839)) (node (lf 63227757748243) (lf 3441021) (lf 63227757748243) (lf 63227757748243))) (node (node (lf 5838921751) (lf 130857454854310) (lf 2064508) (lf 5838921751)) (node (lf 1360113478899384334) (lf 16645005554) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 103366643826842) (lf 3547567) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332287348821) (lf 126453501706256) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 12483526811) (lf 1630362445917470762) (lf 128657893703776) (lf 12483526811)) (node (lf 132503030849681) (lf 139104664527037) (lf 132503030849681) (lf 132503030849681)) (node (lf 6912925767) (lf 3539291) (lf 6912925767) (lf 6912925767)) (node (lf 1558296054712647706) (lf 131951596797976) (lf 1558296054712647706) (lf 1558296054712647706))) (node (node (lf 1368103) (lf 16913400045) (lf 138554572243056) (lf 1368103)) (node (lf 3825639475) (lf 3293443) (lf 3825639475) (lf 3825639475)) (node (lf 183623811121166) (lf 3539307) (lf 183623811121166) (lf 183623811121166)) (node (lf 68725987057749) (lf 1425454) (lf 68725987057749) (lf 68725987057749))))) (node (node (node (node (lf 4764917767) (lf 139103322218653) (lf 117659958689846) (lf 4764917767)) (node (lf 15503646887) (lf 16040943791) (lf 15503646887) (lf 15503646887)) (node (lf 1396146674501828630) (lf 3547567) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 7583965257) (lf 3391859) (lf 7583965257) (lf 7583965257))) (node (node (lf 792713258540826760) (lf 194621209362531) (lf 133053390143546) (lf 792713258540826760)) (node (lf 129205167055019) (lf 1666395641519816786) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531963) (lf 3162419) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 3473791) (lf 1761367) (lf 1761367))) (node (node (lf 972878684850651272) (lf 66528037642343) (lf 133055269191766) (lf 972878684850651272)) (node (lf 1071953480082833550) (lf 66528305946681) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68723570810909) (lf 3359055) (lf 68723570810909) (lf 68723570810909)) (node (lf 66526426882073) (lf 138548129792016) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 221199) (lf 130857723322538) (lf 128658296356966) (lf 221199)) (node (lf 32439284441139) (lf 3129472) (lf 32439284441139) (lf 32439284441139)) (node (lf 7181279307) (lf 3309923) (lf 7181279307) (lf 7181279307)) (node (lf 122060556427418) (lf 102265050841116) (lf 122060556427418) (lf 122060556427418)))) (node (node (node (lf 1278093) (lf 14967070935) (lf 128655075131446) (lf 1278093)) (node (lf 1515697) (lf 70926084186217) (lf 1515697) (lf 1515697)) (node (lf 101167352135846) (lf 3473695) (lf 101167352135846) (lf 101167352135846)) (node (lf 132506252353681) (lf 3424633) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 1237015) (lf 57731273252903) (lf 1785946) (lf 1237015)) (node (lf 4094042157) (lf 1999091) (lf 4094042157) (lf 4094042157)) (node (lf 1414163272303001626) (lf 3506487) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1540279456911376406) (lf 85771570872336) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 50031738724379) (lf 16175145191) (lf 126458467762266) (lf 50031738724379)) (node (lf 62125695688721) (lf 13872528070709319761976) (lf 62125695688721) (lf 62125695688721)) (node (lf 12617973936) (lf 3359063) (lf 12617973936) (lf 12617973936)) (node (lf 136903762043033) (lf 102264782405656) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 237585) (lf 68727060930667) (lf 138553901154406) (lf 237585)) (node (lf 63225610002451) (lf 8658067569) (lf 63225610002451) (lf 63225610002451)) (node (lf 58829979607051) (lf 3457383) (lf 58829979607051) (lf 58829979607051)) (node (lf 14899962010) (lf 123155772080156) (lf 14899962010) (lf 14899962010)))) (node (node (node (lf 3154255887) (lf 12987084341976316444752) (lf 138550679928886) (lf 3154255887)) (node (lf 1908921) (lf 13577380161132188991536) (lf 1908921) (lf 1908921)) (node (lf 66524279136281) (lf 3309861) (lf 66524279136281) (lf 66524279136281)) (node (lf 63228026200147) (lf 3375485) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 5838659603) (lf 1612345848116068390) (lf 1966192) (lf 5838659603)) (node (lf 25841409253391) (lf 2007157) (lf 25841409253391) (lf 25841409253391)) (node (lf 103916399583387) (lf 3506491) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060287959190) (lf 117657408552976) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 6107127819) (lf 59930565173291) (lf 136354072559706) (lf 6107127819)) (node (lf 16174686383) (lf 14020102025498824900668) (lf 16174686383) (lf 16174686383)) (node (lf 1507504) (lf 3440987) (lf 1507504) (lf 1507504)) (node (lf 1794139) (lf 123155503644696) (lf 1794139) (lf 1794139))) (node (node (lf 794641) (lf 139104396091627) (lf 138554169589866) (lf 794641)) (node (lf 12483739827) (lf 8657969249) (lf 12483739827) (lf 12483739827)) (node (lf 5033746447) (lf 3391851) (lf 5033746447) (lf 5033746447)) (node (lf 68725718605909) (lf 133051376877596) (lf 68725718605909) (lf 68725718605909)))) (node (node (node (lf 122887) (lf 123709958062288) (lf 123157785346106) (lf 122887)) (node (lf 58827831877675) (lf 1085498367919390896) (lf 58827831877675) (lf 58827831877675)) (node (lf 16711622839) (lf 3440943) (lf 16711622839) (lf 16711622839)) (node (lf 63228026183699) (lf 3359103) (lf 63228026183699) (lf 63228026183699))) (node (node (lf 118209782161559) (lf 15571148966) (lf 119861129461846) (lf 118209782161559)) (node (lf 1360112928808026126) (lf 16913441010) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 103366643761306) (lf 3178821) (lf 103366643761306) (lf 103366643761306)) (node (lf 66526426882133) (lf 128652524994576) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 6241624093) (lf 1630362445917274154) (lf 131956428636256) (lf 6241624093)) (node (lf 1450129) (lf 139104664395965) (lf 1450129) (lf 1450129)) (node (lf 5839052807) (lf 3318163) (lf 5839052807) (lf 5839052807)) (node (lf 1558296054712582170) (lf 133051108442136) (lf 1558296054712582170) (lf 1558296054712582170))) (node (node (lf 30239724199943) (lf 16175194347) (lf 136355683172466) (lf 30239724199943)) (node (lf 4094074931) (lf 3326211) (lf 4094074931) (lf 4094074931)) (node (lf 183623408467982) (lf 3375473) (lf 183623408467982) (lf 183623408467982)) (node (lf 68725987057693) (lf 123156980039726) (lf 68725987057693) (lf 68725987057693))))) (node (node (node (node (lf 2885902347) (lf 138553499295900) (lf 119858981978166) (lf 2885902347)) (node (lf 1450151) (lf 16040911023) (lf 1450151) (lf 1450151)) (node (lf 1396146674501730326) (lf 3383707) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 7584096337) (lf 3424627) (lf 7584096337) (lf 7584096337))) (node (node (lf 3422773267) (lf 194621209395299) (lf 136351925076026) (lf 3422773267)) (node (lf 12483674283) (lf 1666395641519816754) (lf 12483674283) (lf 12483674283)) (node (lf 33539064422427) (lf 3408183) (lf 33539064422427) (lf 33539064422427)) (node (lf 47834326425623) (lf 3506559) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 1269787) (lf 1621361843598311496) (lf 136353804124246) (lf 1269787)) (node (lf 1071952929991475342) (lf 13872528070710125199448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12685107357) (lf 3440975) (lf 12685107357) (lf 12685107357)) (node (lf 66526963769369) (lf 85772107743256) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1812127759) (lf 15839617194) (lf 131956831289446) (lf 1812127759)) (node (lf 63225610018867) (lf 1958111) (lf 63225610018867) (lf 63225610018867)) (node (lf 7181393995) (lf 3342691) (lf 7181393995) (lf 7181393995)) (node (lf 122060556427418) (lf 1277980) (lf 122060556427418) (lf 122060556427418)))) (node (node (node (lf 1171471) (lf 123160269373654) (lf 131953610063926) (lf 1171471)) (node (lf 1450121) (lf 70926084186193) (lf 1450121) (lf 1450121)) (node (lf 101167352037526) (lf 3490079) (lf 101167352037526) (lf 101167352037526)) (node (lf 16107839632) (lf 3449251) (lf 16107839632) (lf 16107839632))) (node (node (lf 3691192343) (lf 56631493189671) (lf 1835104) (lf 3691192343)) (node (lf 1433647) (lf 16376553650) (lf 1433647) (lf 1433647)) (node (lf 1414163272302936090) (lf 3522871) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1540278906820018198) (lf 100065222246416) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 3959644179) (lf 16712016103) (lf 128657491050586) (lf 3959644179)) (node (lf 1369155862660481040) (lf 136905574121656) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12617973936) (lf 3424599) (lf 12617973936) (lf 12617973936)) (node (lf 136904298930329) (lf 1245208) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 794653) (lf 68726792478797) (lf 131957099724906) (lf 794653)) (node (lf 63225878437907) (lf 8658067553) (lf 63225878437907) (lf 63225878437907)) (node (lf 12175328519691929477130) (lf 3539303) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1810525) (lf 126454307012636) (lf 1810525) (lf 1810525)))) (node (node (node (lf 3154239499) (lf 123710025179345) (lf 1523770) (lf 3154239499)) (node (lf 1400875) (lf 13577380161132188794928) (lf 1400875) (lf 1400875)) (node (lf 1515703) (lf 3211559) (lf 1515703) (lf 1515703)) (node (lf 63228026216531) (lf 3391869) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 3691175943) (lf 1612345298024710182) (lf 1982578) (lf 3691175943)) (node (lf 1360113478899417126) (lf 68727597867123) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 102816351084699) (lf 3522875) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899929238) (lf 119856431841296) (lf 14899929238) (lf 14899929238))) (node (node (lf 6107389979) (lf 59930564976683) (lf 138553095848026) (lf 6107389979)) (node (lf 11879702673) (lf 14020102025498824769596) (lf 11879702673) (lf 11879702673)) (node (lf 178126521466952) (lf 3473755) (lf 178126521466952) (lf 178126521466952)) (node (lf 50033349713947) (lf 126454038577176) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1946361873) (lf 16108069098) (lf 133057014022256) (lf 1946361873)) (node (lf 16241836211) (lf 3162371) (lf 16241836211) (lf 16241836211)) (node (lf 183623811153990) (lf 3457387) (lf 183623811153990) (lf 183623811153990)) (node (lf 68725718605901) (lf 136349911810076) (lf 68725718605901) (lf 68725718605901)))) (node (node (node (lf 385039) (lf 123709823844560) (lf 126456320278586) (lf 385039)) (node (lf 32438747488267) (lf 1085498367650955440) (lf 32438747488267) (lf 32438747488267)) (node (lf 1515673) (lf 3457327) (lf 1515673) (lf 1515673)) (node (lf 6241820755) (lf 3383707) (lf 6241820755) (lf 6241820755))) (node (node (lf 12215058583) (lf 130857454854310) (lf 123159664394326) (lf 12215058583)) (node (lf 792729753094504590) (lf 16913465589) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1548349) (lf 3293509) (lf 1548349) (lf 1548349)) (node (lf 48934106603545) (lf 131951059927056) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 121508719730843) (lf 1630361895557480490) (lf 133055940280416) (lf 121508719730843)) (node (lf 1974449) (lf 139104597410012) (lf 1974449) (lf 1974449)) (node (lf 6912794631) (lf 3375457) (lf 6912794631) (lf 6912794631)) (node (lf 1558295504352788506) (lf 136349643374616) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 56628540203047) (lf 16175194343) (lf 138554706460786) (lf 56628540203047)) (node (lf 7852204085) (lf 3449251) (lf 7852204085) (lf 7852204085)) (node (lf 1712209) (lf 3457393) (lf 1712209) (lf 1712209)) (node (lf 139103322218715) (lf 136351119769646) (lf 139103322218715) (lf 139103322218715))))))
set_option maxRecDepth 65536 in
private def p2576589 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff61dc80cd07f9 0xdac18ec38f0639 0x116412284608907 0xe361c7838c890b) (w 0xc62243c0570839 0x9141634319873e 0x113402b841e8913 0xc1c1ce82e48917)) (q (w 0x12361cf839c860f 0xdb21afc2e506be 0x123e11b836d8602 0xb94246c48d0711) (w 0x124e1cf837c8923 0xe761728299073a 0xdf224ac07f016d 0x7cc1f943198632))) (q (q (w 0xe9c172449788a2 0x126e18783030933 0x127617283050751 0xc9224fc0a10171) (w 0x1e407883110722 0xc960e682d081e3 0xd82250c27504c1 0xe041a4436186c6)) (q (w 0xb940bd83a50947 0x4a60948108894b 0xd2a253c0df02a9 0xbfc194434b86c6) (w 0xcd6181833485ff 0xc24254c3990661 0xcd619a83588957 0xcba1d1c3a305c9)))) (q (q (q (w 0xc0418f449d893a 0x12be071812c895b 0xd3a258c3030659 0xe7c1a6434f871e) (w 0xc7c1c083a4869b 0x12ce05d831f85ca 0xd1a190c3050641 0xe5a1a3c1ad069e)) (q (w 0xc0c18744b58732 0xc3e19e81568607 0xaba25bc4a9064d 0xe641a944b98572) (w 0x11b4125847a86a7 0xbbc17584608497 0xbc417a84608977 0x10241798412897b))) (q (q (w 0xc7618e8328897f 0x11aa015c0610055 0xfba030c45905e6 0xe9a194c41f0092) (w 0xbcc23c43a786c6 0xdfa25ec4bd08ba 0x7e422543018602 0xe1a260c3ed08c6)) (q (w 0xe7c1c14387871e 0xe7e135829a8707 0x130e203807f0899 0xbda18ec31d0179) (w 0xc18884c58722 0x26c051831180f2 0x131e1cc83848137 0xa264c0a10179))))) (q (q (q (q (w 0xda217bc2f905ee 0xadc15442f98952 0x132e1cc831a86d3 0xffe21380a107fd) (w 0xb4a182c305066d 0x9ac131433783fa 0x124c1a244cd812e 0xe162658384868b)) (q (w 0x30a1bbc38106ed 0x3ac0964493810e 0x133e050825c8997 0xc9c1bac39906e9) (w 0x134e182812a89a3 0xb2a18cc3190171 0xe441a144d5856a 0xe4613682d88687))) (q (q (w 0xdaa26bc26d052d 0xddc12e436b871e 0xc262833c871f 0x3a4188433d82ae) (w 0xb7415f44c581ca 0x54c046815085bb 0x136e12182ce89b3 0xfa226ec11702a1)) (q (w 0xaca26fc43d009a 0x123416544e181e6 0x123615b82cb85ca 0x764271c3530741) (w 0x5a419e44e585ca 0x64419e416382c6 0xe9417241698332 0x7721c0c381074b)))) (q (q (q (w 0xf1a273c1670096 0x31a274c3ab00da 0x22c12040c78926 0x1274082408b8472) (w 0x127625883508927 0x5f41a4c3810691 0x13ae126823a8963 0x542276c0dd02a9)) (q (w 0x45c0aa44ef8296 0xb92279c0df09e3 0xe661cc83a18742 0xe9c1a84397872e) (w 0x13d60d683a785ca 0x51c0a844f782b6 0xb4e1cb82d289f3 0x5521a0c34102ad))) (q (q (w 0xec27a40938126 0xd461b1835089eb 0xea227dc15b09e9 0x13f61728131060a) (w 0xcba27fc11f02a9 0x454249432f8676 0x2540aa433b8066 0x140e06f81528a03)) (q (w 0xb42282c32f0211 0xe041bf411d823a 0xb42149c29306ff 0x56c0d442d18242) (w 0xb3624882cc8703 0x8c2248c27d05d1 0x45c0864507848a 0x142e14182e88a13)))))) (q (q (q (q (q (w 0x4bc198c3990661 0x14361af82148733 0x432287c0570261 0xcfc0ab45118236) (w 0xcfe15f82ac82af 0x4b21acc36306b1 0x4fc0a743318662 0xb9427181da829f)) (q (w 0x5de0ad817686c7 0xa244c2f10911 0xbf400142fb85f6 0xbf618980788007) (w 0xb9203cc31500f1 0xe4c17e42e58752 0xbee1ae82fa85fb 0xa0abc35d02ad))) (q (q (w 0x19c0be40038672 0xd3c25181df035e 0xe841d183a506a6 0x128c0b381768627) (w 0x42c07a4177874a 0x4540178492862b 0x15c0b381de8673 0xe4e0b384e486bb)) (q (w 0x4e21d4c39705ad 0xdfc14b44e38152 0x5740ac833c89cb 0x14560fc84e68a27) (w 0xb2a28bc11f02a1 0x4440a74519822a 0x139613684e4829f 0xd8a0cec19d02c5)))) (q (q (q (w 0xd440d54363832e 0x14760ac81628a37 0x55c1b8451f82ba 0xdc6001837282af) (w 0x12921b9c13f02a1 0x7e40ed44a582b6 0x38c09d45218096 0x4640a84523808e)) (q (w 0x149e1b982d68a4b 0x1432294c2bb05bd 0x3840a9450d830e 0x88e11182a68a57) (w 0x1a2296c14b0a2d 0x834174452f82ea 0x4f60a4813c8a63 0x982299c15b0359))) (q (q (w 0xac022453584f6 0x3cc086402b82a2 0x3ce064839e808b 0x91a1cfc0970255) (w 0xd40d7424782ae 0x6ec10a419b8336 0x48c27641fb83f6 0x14e609181548a6f)) (q (w 0x4e229dc12302a1 0x6540ce40f781ee 0xe9c0cb8380833b 0xe9e1c383a28703) (w 0xb5a29ec28905d1 0x52428b453f856e 0x150e0cb81aa8a83 0x4ba2a2c1970351))))) (q (q (q (q (w 0xd2c1bc4335866a 0x151e197810686f3 0x4842a4c09102a9 0xaf4167454b85a2) (w 0x15360b381dc857b 0x153e02780530005 0x1546028805505f5 0x13fa2a9c16704bd)) (q (w 0x33405c455581ba 0x9e013809a8aaf 0xc622acc13f025d 0xaca18cc4d70142) (w 0x28422d44d781ea 0x29c134455b883a 0x15760408310814f 0x2da2afc0eb0551))) (q (q (w 0x3ac08145618642 0x159613e80a68ac7 0x4aa2b3c07f08b1 0xb52072c0e50282) (w 0xae4156414184da 0x15ae0ad817a8ad3 0x2f22b6c18b0531 0x1fc259431f863e)) (q (w 0x159e2b384088967 0x6aa2b7c18b0771 0x1cc1e945718076 0x108c02483f28ae7) (w 0x15de0c381788aeb 0x15e6233815b02f9 0xb92131c27b04c5 0xaec170427b89a6)))) (q (q (q (w 0x134e15f82ae8577 0x3022bdc2790535 0xba22bec08d0112 0x22405f457f850a) (w 0x7cc1fc40bf811a 0x9d414d458183e2 0x160e0b381788537 0x8fa2c2c28504d1)) (q (w 0x7f422b45878506 0xb822c4c58107d6 0x34012458b8572 0x9604480c4801b) (w 0xac22c2c0a50b09 0x1624260458d856a 0x163e09081548983 0xa522c8c0ab0af9))) (q (q (w 0x1640f34295848a 0xbb4136829283cf 0x164e050825a8527 0x12ec23182f30901) (w 0x88424783a48977 0x109c0e283cc891f 0x104c0e283ca8b2b 0x7040e283d48b2f)) (q (w 0xf7c0e184608b33 0x71c1e841c38b32 0x34427841c7887e 0x166e0ad82348b33) (w 0x70e0e181c7088d 0xba207cc0f90219 0xbd41a441c7850e 0x12b400580b88b3b))))))) (q (q (q (q (q (q (w 0x7c41a183a502de 0xd7c0fd8215061e 0xdfc17a829704e6 0x16740bc817b02b2) (w 0x91a005c18705ea 0x48c27c416f82b2 0x61c272800a842b 0xc3e02483e2848f)) (q (w 0x14fa1a1c01f00d1 0xbb41c8435f85d6 0xa6e13e829a8723 0x5ba29fc2e7036d) (w 0xbac246416f82b6 0x143617a850c891b 0x7ea123c2ed048d 0xbb418c41fb85de))) (q (q (w 0x62400a817a8633 0x1bc1fc459d82b6 0x7e41af459f88c6 0x168e11082328b43) (w 0x3e22d2c15b08d9 0x91423945a7810e 0xadc22445a988ca 0x9142b645ab888a)) (q (w 0x16be01885428b5b 0xb222cbc5970809 0xd440d742c9848a 0x16ce0e285428b63) (w 0xd7a120c0850481 0xb5a1cbc2eb072e 0x93c15e458d8b1a 0x23c01545b58242)))) (q (q (q (w 0x23e0aa82190057 0xaa2082c0eb0209 0x1241f54219874e 0xa9c1c280b68553) (w 0xae615c82ce816f 0x112a167c2210899 0x15c154438582ce 0xe9e06f858e8553)) (q (w 0x1fc2c984d10205 0x4e2268c0eb0442 0x6840ab41398292 0xa9c0b0824902e6) (w 0x8cc11b825f0556 0xdb411080a109a2 0xc9c263832b06ee 0x55e03f80eb0206))) (q (q (w 0x5ce01d802f07a1 0x5cc1e580310809 0x6862c1840c82e7 0x8de03880730771) (w 0xb92193c07f0ac5 0x1fc23544d18ac2 0xbb41d245618826 0x16e600f817c8b6f)) (q (w 0xec08345bb82b6 0x1e607f80788b7b 0x10fa07fc24f05a1 0x157a168c20d0076) (w 0x59c232455f832e 0x16fe0bd817902b6 0x127c206807f08c9 0x9b42c945c18176))))) (q (q (q (q (w 0x170e06b81528b27 0x1716176818b09c9 0x96a19ac33503b9 0x14c17b45c786ee) (w 0x9b42e385b685ef 0xcc403184928b93 0x163625a858c8b97 0x13fa2e6c28105d1)) (q (w 0x12ac03445cf81a2 0x54a2e8c12f0957 0x70c16545d381a2 0x175e07583308bab) (w 0x254140829b0b21 0xad417882c88537 0x13c07484fc8bb3 0x19e033810881d3))) (q (q (w 0x1f418845db817a 0x4ac02981430bb6 0xc8407280e909fa 0x14e1728305065e) (w 0x4c2072c04f05ed 0x1e411140e98956 0x131203cc2fb06ce 0x50e04c809f00fa)) (q (w 0xb92111c0a104f5 0x32405d427b8a0a 0x9de13b858a85ef 0x63413a827d0539) (w 0x12ae00f80bc8623 0x13fa24dc49b00d1 0x3ac2e5450581be 0x12bc0f8858c8b17)))) (q (q (q (w 0x28409544af80ae 0x172611085c88b1b 0xae206ac0d50535 0xdd412f429b8122) (w 0x177611085cb8742 0xfea267c167099d 0x3c03d80b3018a 0x61c1df40b38192)) (q (w 0x65c29040c58312 0x177e176845c8a43 0x12aa1d4c1f10751 0xcae084832b095a) (w 0x178603f815b091d 0x4ee17181e10275 0x2e20f0c01f02f5 0x14419e4127824e))) (q (q (w 0x178e1ff847285c7 0x90218ec31d0211 0x22411d424185ce 0x141a2f2c2e7012a) (w 0x6740ed450782b6 0x1fc2cd419d83ba 0x17a605085528bcf 0x12aa1cfc13f073d)) (q (w 0xcb22f5c07f0142 0xdc4124432d8b62 0x8c40b581830102 0x16ec2b5819b091e) (w 0xdb4251822102b6 0x9261d1834f074a 0x60c04081930679 0x123c0d4816b02ca)))))) (q (q (q (q (q (w 0x7042dd856b0336 0xd3c1d284a302b6 0x28428740818746 0x60e0f984e682cb) (w 0x65c2a1806303b5 0x1540b681de8327 0x83c2a4832482db 0x3ac0b2419b83aa)) (q (w 0x11a42f584708353 0x107a1b6c4250822 0x7c0d085c10966 0x32406f80dd018a) (w 0x128c172832102aa 0x5240a841a1874a 0xaea0d0c1a106e3 0x284135841d0292))) (q (q (w 0xe14110825f04b2 0x68422d845f08b2 0x7541d083750336 0x7c2e0419b87f6) (w 0xaee03783e48343 0x52c064801f0b82 0xb94190815102aa 0x1fc2d1442587f6)) (q (w 0x10961b8842489cf 0x112c2f0820d087d 0x116c204845f08b2 0x66e1fd819b084a) (w 0x97c1bd830502c9 0x2841bdc22102ce 0xbd4207842581d6 0x10ac01d832a8a1f)))) (q (q (q (w 0x143c22885bb841a 0x1fc21180a101d6 0x11bc1b882f5081e 0xbd41d3847708ce) (w 0x12fc075837a8a1f 0xdec2dd845486f7 0x12fc21383ff01d6 0x11cc23e837105e6)) (q (w 0xbcc28780610ac2 0xcaa030c19b07f6 0x10720cdc44b05a2 0x109420442d186e2) (w 0x1fc05080eb0336 0x117c22c82d10812 0x1861fd806108b6 0x1084206832708c9))) (q (q (w 0x59c04d825e8337 0x41c07680e7000a 0xbfc03f848f0206 0x8841d083750746) (w 0x142f48400800b 0x161d083750442 0x1420f81a90815 0xe8c17f836d0336)) (q (w 0xb9419083a10952 0x39e106842a800b 0x41c20d81038076 0x10aa0d4c07f0ac6) (w 0x104c00f820d0102 0x10aa040c1a9080e 0x40c08241a98076 0x20420f840b089a))))) (q (q (q (q (w 0xc84002836d0336 0x161d182e505fe 0x116420e82ff064d 0x141d1840908be) (w 0x18608f8060800b 0x554064801f0965 0x8340d481088103 0x40e210844f01d6)) (q (w 0x7c10682490855 0x164c12f8167080e 0x103420a80a10442 0xe841ba80810802) (w 0xb94190836d0582 0x3ac1b982228103 0x107c205846508d2 0x40c1b983a88337))) (q (q (w 0xbfc2398475056e 0x75c15541038746 0x28407584fd04be 0xe841ba83a3070e) (w 0x97c01382a68493 0x44c16181f1033a 0x109c214815f02ce 0xdd41a983870492)) (q (w 0x8cc24781610742 0x1fc1d1836b0442 0x2f403384fc804f 0xe8c17f80a101d6) (w 0x39a033c2e50642 0x9c033841b0bc2 0x12aa013c07f0206 0x5ac07d80ef0aba)))) (q (q (q (w 0x96c12f82a704e2 0x10540508221056e 0x9c200840d0826 0xe841ba83a3070e) (w 0x141b682e50642 0xb94190819b0102 0x9e03783f0800b 0xe8c1b5807f0b46)) (q (w 0x83428a840680cf 0x884118815b080a 0x19c206841507c6 0xe841a983a306d6) (w 0x19c03783ee80cf 0x83428a845280cf 0xdac1a985e7088a 0x11fc1fa83a30742))) (q (q (w 0x19c208846908e2 0xfec10a82bd0486 0x9bc0c183f88103 0x65405180030682) (w 0x77412f82590052 0xd4c0af81670726 0x160411083a106ea 0xe03f848f09f2)) (q (w 0xcdc22180f30965 0x16ac2248245003e 0x90c173844707d2 0x2f4076809a8147) (w 0xb5c00f82a7028a 0x115c1f58589056e 0x57c051820d08aa 0xe1c18383950bc2)))))))) (q (q (q (q (q (q (q (w 0x88417283210746 0x584001807f091e 0xe27c807f091e 0xb5c071813f09c5) (w 0xf8c15b81fd054e 0x8840018413082a 0xc1c1ca80670102 0x13e401383a3070e)) (q (w 0xe1fd8061000a 0xfbc15b81fd0a4d 0xe54001846b08da 0x1427c8081060e) (w 0xfd2001c3fb00c2 0xe841a984f90a2a 0x11140e084fa80cf 0x11fc0338453041a))) (q (q (w 0x104423e846908e2 0xfec00280810006 0x3da001c11f00c2 0x10741f68097028e) (w 0xe14124851504be 0x8341a983750896 0x1784110843f0742 0x102422f845908c6)) (q (w 0x1841fd800308b6 0x105421284288007 0x142dd8456800b 0x1fc21480a101d6) (w 0x8542cf4005882a 0x11b423f8475000a 0x552002c4bb05de 0xdbc190801f05ee)))) (q (q (q (w 0x88415e82430466 0x102422f845900fe 0x12ec091800508b6 0xe1fd80610006) (w 0x8ea002c0dd02a5 0x2ec03d80618122 0x7c27f82e70192 0xc172832107f6)) (q (w 0x11bc1d3847280cf 0x13405083348103 0x7541f984970846 0x1340f983348137) (w 0xe9c21383f707fe 0x4c204dc3fb0136 0x60c075835b060a 0x109c1fb83ff00ae))) (q (q (w 0x26c09f853b0826 0xbcc04081670a5a 0xc9204dc06705ea 0x26c25d824b0246) (w 0xc11481d5041e 0x26e03382f505de 0xec277857501d1 0x7c05080eb0856)) (q (w 0x103c2288423041a 0x13aa051c123074e 0x10ac01d831d00f6 0xffc00f80eb041a) (w 0x104c2138455097a 0x2041fd82e70146 0x19c04d82f505e6 0xbbc21d40038006))))) (q (q (q (q (w 0x11dc1d3847c8103 0xbd417980810006 0x202001c42f00ce 0x10bc00180670a82) (w 0x19e03783ea8007 0x107c21182c9084d 0x44415a80c90342 0x52c27782ad02a6)) (q (w 0xb9419083070712 0xfca040c56907f6 0x59c00f81830aee 0xe9425183a106a6) (w 0x44426a82ac8137 0x3242b081550382 0x28400f85c1017a 0xc1c1c483fb0576))) (q (q (w 0x83421582e50642 0x204013809b00ce 0xfec00185050ad2 0x14b403783f680cf) (w 0xc2b4806705e6 0x48c12782b880cf 0x7c24f82ba8103 0x9c08f81550192)) (q (w 0xfec17283210296 0x21c11d40278a2e 0x47c0aa809b8122 0x1d41d640a385ce) (w 0x20425e40e780de 0xc03380270a0a 0x1d41d840278a82 0x7c17283210b82)))) (q (q (q (w 0x28c06480dd07f6 0xbbc23d40678a72 0x1554073408185ea 0x19c19f80028147) (w 0x9e01385050102 0x19e21180a108dd 0x90c116823f08c9 0x19c14b829904ae)) (q (w 0x2e403d817902f6 0xdf419084a30176 0xb9c18382e5074a 0x39a074c01f0177) (w 0x13fc08f84f901ba 0x12f405d4027804e 0x15bc15c80150177 0x47c06e80910772))) (q (q (w 0x3b627f80c908ba 0xee42b780150631 0x13fc064855501df 0x141422e80ed08c6) (w 0x116c00183fb083a 0xff42e24003804e 0x150423185550772 0x9c22d850508ba)) (q (w 0x46425340038006 0xae400f80ba804f 0x24404380c501f2 0x55406480270aaa) (w 0x2ee00183fb0232 0xc076c11902a9 0x32407440f381be 0x20408c83fb02aa)))))) (q (q (q (q (q (w 0x21c08740e9818a 0xa081c15501f7 0x2ec079855501d2 0x3a627c80e68177) (w 0x46405d84f90145 0x1242ac40bb8006 0xc6c1f681510952 0x54231849f09de)) (q (w 0x3242aa83b901de 0x46420e80a101da 0xc013845d08b6 0xee2013c0bb07f6) (w 0xfb42aa80ed80da 0x2ec01384f901e7 0x28a001c0030232 0x9e27780f309de))) (q (q (w 0x161c135829708cd 0x167405c809704ca 0xe941a583210602 0x54173849905ca) (w 0x9cc0e0816e8147 0x7ec14b8299048e 0xc041e283bf02f6 0xe94051834b06c2)) (q (w 0x119a051c0810932 0x9ac14b840f0966 0x2e404b858704ca 0xb941d283210602) (w 0x21c062801f05ce 0x32400185550122 0x129c04083fb02aa 0x25c13140bb804e)))) (q (q (q (w 0xb9c17283210172 0x118c22e82ed003e 0x32425380270176 0x47c1fd800302aa) (w 0x2ee07683ec804f 0x15b2076c14702a5 0x21c0aa40f3890a 0x4c601e81028227)) (q (w 0x5160138119041e 0x31403a80a30769 0xbb425240a3803e 0x10fc23184590ade) (w 0x21c12080a308ba 0x55406480df0122 0x155400f81190296 0x39c05d40a3841a))) (q (q (w 0xc0a280a30177 0x54401383fb0aaa 0xf1a001c0270232 0x163a013c07300de) (w 0x11415e40a381ba 0x31608b80870122 0xf840a2c06b07f1 0x1d403983aa82bf)) (q (w 0xc08b84ed02c3 0x12820b5c211015e 0x15c22b416f84fa 0x15c1d841838852) (w 0x28423a4195876e 0x444246419b8852 0x68612282cc833b 0x75606f824d0af5))))) (q (q (q (q (w 0x106a0eec4ed0755 0xed20f9c3e50096 0x1d41df83c50016 0x14e40648091064a) (w 0x24429c400b803e 0x124400581b9023a 0x2e0b0825302d6 0x2c29b802303b9)) (q (w 0x552005c33f00e6 0x2e00580238b4e 0x1d41d882230779 0x4fc043810d01c6) (w 0x2c276815102aa 0x119415b81408017 0x476233846d08d2 0x45c27781170015))) (q (q (w 0x39a0a0c0270017 0x50408c800b09da 0x9c08b84f90017 0x39c08c80e881cf) (w 0x39c08c84ed0016 0x39e00a85568017 0xa52047c11f011d 0x46c15e40e985e2)) (q (w 0x5ae17684e48283 0x5e20eec2ef095d 0x2bc14441fb8312 0x85606e84f083fb) (w 0xa92077c0ef08b5 0xe342a282c70456 0xe541cd834d0706 0xd142b5422b832e)))) (q (q (q (w 0x8c600a8299045b 0x1162116c22d0ad9 0x3a2119c45b0a16 0x113a074c26d06fe) (w 0x3a425a83f10b42 0x3a615b84890716 0x11440fc822b06bd 0x3a615b80e907e6)) (q (w 0x63e0c781d30439 0xf7a0e9c5950831 0xf4a10ec3c300e2 0xfd2115c3b700e2) (w 0x91e1ee824180d6 0xf1c124c0710759 0x8ac123839703f2 0x51c10a815f043a))) (q (q (w 0xe5a0afc4dd027e 0x118422f84630982 0x3a411e811c843b 0x7c05c809704ce) (w 0xe540dc83a5095a 0x1b41fc40e9860e 0x7e41f4411d878a 0xb5413580e9087a)) (q (w 0xc1c1ca8397056e 0x1b41fa40e9823a 0x148422a41f98782 0x7e4074844707ee) (w 0x23c0488087023a 0xd4c08c81550192 0x4fc0a3821d0742 0x854005815f0a4a))))))) (q (q (q (q (q (q (w 0x3a408b802281d3 0x1ac27c83ec81d3 0x11841ea85d50222 0x142c079415f8016) (w 0x9b410a845b0772 0x55409f80c905aa 0xe540af811902a2 0x117415b830706fa)) (q (w 0x2c230845f08c6 0x57e03583f281e7 0x3ce10a818f01e5 0x7bc21d83970871) (w 0x4640a8813f03c6 0x8c07480f3086e 0x1ac12440e9822e 0x13cc07440f389d2))) (q (q (w 0x554048814081d3 0x1132074c0e90236 0x5060d6854302b6 0x3a40a881490045) (w 0x16b41eb40e9822e 0x62c2b5421d8756 0x92e0c583188493 0x8b2111c2230865)) (q (w 0x107c12280150316 0x106421384230762 0x95e19f80e8845b 0xf9212cc06b0799) (w 0x85412fc3b100da 0x45c0a881490296 0x1424071822304ae 0x54409f8155010e)))) (q (q (q (w 0x8c41dc4223822e 0x117411984850ade 0x8741ed4231887e 0xfbc026844c843b) (w 0xcc41a784df0a66 0x7fc0f142338746 0x23c0dc823304c7 0x38c0168231031e)) (q (w 0x21c1168509021e 0x55409f814b0192 0x2c08b821502a2 0x88c28584e104a6) (w 0x3a6279825701d2 0xfba0c7c0d107f5 0x1b41df422380d6 0x8c6074818e845b))) (q (q (w 0x8ce1ef806b07ed 0x552118c23109e1 0x16641fd425781a2 0xf5403583ec84cb) (w 0xb54135826684df 0x51404b8241056e 0x32400f821d0172 0xe541be8151027e)) (q (w 0x8cc1d284ad060e 0x14f40a88147042a 0x13841fd811702aa 0x4c20a2c11704ae) (w 0x4c611881450232 0x8a01ec03d01f5 0xefa07dc1170262 0xcfc07d413180e2))))) (q (q (q (q (w 0x516066824a81f7 0x8f2077c0ef0839 0x3ec0aa80850122 0x9641f240fb822e) (w 0x460088144843b 0x20a07dc4f301f5 0xbf407883170002 0x4bc05e80ad01fa)) (q (w 0x6050849f02ca 0x52c01e80dd01e5 0x3a407d815102aa 0xf62cc811707f6) (w 0x20e1ea8215046d 0x10e2056c2210aa5 0x7240d940e98392 0x3ee04c84c481e3))) (q (q (w 0x12dc265409f813e 0xbac23d40fd820a 0xbb423c414585e2 0x15c0ed416585d6) (w 0x58411b83d483b7 0x8c603f831e82c3 0x7720eac27f03a9 0x1cc1ec41dd8952)) (q (w 0x8de03a83bc8467 0x163a0a2c1450901 0x28c0b0424181a2 0x9662e780028497) (w 0x99e23982f108dd 0x9ce22a82f108a1 0xeca14ac06d076d 0xbcc22d429980da)))) (q (q (q (w 0x4941fd80a10bc6 0xa5614a83ea824b 0x9ba152c14b09b1 0x170c0b0426f804e) (w 0xaae03983de854f 0x3c215cc06b079d 0x5940a240f18416 0xaee09f85c2828b)) (q (w 0xaf613682ed05a5 0xf32161c14709b1 0x177c23142c780e6 0x6e42a542c98102) (w 0xb460a484d8859b 0xfea14dc08d0535 0x1fc18e40c38186 0xb5602d81ec85a7))) (q (q (w 0x1102111c22307ad 0x10f216bc1670b7e 0x92217bc44d0ad6 0xa419e42fd8026) (w 0xc0c0344029833e 0xa1405280c6833f 0xc5e05084fc818f 0x2de03f80eb016d)) (q (w 0x10aa18cc0eb0211 0x9f4130431f8366 0xb5c0bc43278866 0x77c0b682e285af) (w 0x5641a981f703ea 0xc4c1d0839302ba 0x6ba0b6c19702ce 0x5d60ef806902ea)))))) (q (q (q (q (q (w 0x5540a881470b4d 0x37403683b483ef 0x7de0aa81f707d2 0x29406c857d02a9) (w 0xe3c1d240a584fa 0xb142af42e382ce 0xcbc01d8571020a 0xd541c3834f06b6)) (q (w 0x150c20342c5832e 0x514152815e8627 0xf6c2aa822c82bf 0x51415283f302be) (w 0x8b60e7854a82bf 0x4c60af80a30261 0x57c098822d07b5 0x5b4228413188ba))) (q (q (w 0x114402b842282bf 0xcde07584fc8657 0xcf61d581150785 0x31608d80c502a9) (w 0xcc0d6849d0209 0x9d41934341838a 0x42e085837084eb 0x312193c2e70a69)) (q (w 0x1cc1eb40c58216 0x13b40b0410b88b2 0xeec27b83b4868b 0x43c0d881d0869b) (w 0xc2a5858f010e 0x3e20d8c11b0b32 0x20a07cc0870536 0xaaa041c5990006)))) (q (q (q (w 0x20c00582f30006 0x20e0d8859907f6 0x178c09282f30839 0x74606b8154824b) (w 0x46c28880c5021d 0xa6e08a8340818b 0xd0612780850479 0x6821aac1210289)) (q (w 0x15c00041a185e2 0x12f4041803c8003 0xbac21d408389e6 0x82401e81ff06b7) (w 0x10e21afc4390106 0xbc41df435b86b6 0x8240f143618786 0x154a1afc35f0106))) (q (q (w 0xbac1e1422f845e 0xb5c17b436d878a 0xbde00f826485af 0xdbe21382eb0851) (w 0x65c025836907ed 0x7e403481f7052a 0x12642638303023a 0x43c071802d0742)) (q (w 0x51401e820b021a 0x44c0a48147008a 0x20c08b821502a2 0x11627982f706be) (w 0x67a011c1170046 0x1c41d8849900ae 0x4360b280310456 0xf6414b84cd01cd))))) (q (q (q (q (w 0x16dc0088301095a 0xf6c1e6818b019a 0x460b2810d0756 0x15c19582490899) (w 0x5941d283310946 0x45e173823e821b 0x4342118249083d 0x4360b283a50946)) (q (w 0xc0c086819500d1 0x38c01681170932 0x44c0488509021e 0x149408c813f02aa) (w 0xb9c17b842b0022 0x13cc0b280830416 0x854132835f008a 0x411780bc8023))) (q (q (w 0x69c0ef40018142 0x10641f2804b00d2 0x59c0be81670002 0xe6409f85248003) (w 0x1ac15480a107a6 0x404000841b07d6 0x82c02282f706be 0xd4c25480230542)) (q (w 0x128c25683a106ea 0x20c24c8303074a 0x1b410a83bc8003 0xfca000c00107e2) (w 0x1b4011c3f705e2 0x410a808386c2 0x25c134400189e6 0xbc41d284ad01ce)))) (q (q (q (w 0x13cc03683f707e6 0x40a000c00105ce 0x1a401680f30232 0xeb402584990606) (w 0xd7c00083b706c2 0x99410a84f305ee 0x46401681028003 0x1c418183e100d2)) (q (w 0x5141e281830932 0x13cc17b835f054a 0x8540008011008a 0xf415281448003) (w 0x109a008c4f30002 0x20a022c42305e2 0xf427982150022 0x46c07c40018002))) (q (q (w 0x408d81550002 0xfe417683f28023 0x408d8112807b 0x20e06280108097) (w 0x12c06280110591 0x12c04140118002 0xd1c12440838002 0x112423680150b4a)) (q (w 0xd0409882ed078a 0x152c1fd81b90392 0x844087802d0b32 0x12c0088083042a) (w 0x10c2008c0010236 0xd0421581b909ee 0x554043810f005a 0x42a581c90236))))))))) (q (q (q (q (q (q (q (q (w 0xd24124404b8022 0x3e61a482d681cf 0x39c0b081cd087d 0x11741dc8459002a) (w 0x3441fd854b0016 0x408d8155042a 0x142a073c04b0022 0x8541fe80ef0362)) (q (w 0xfec005845d08c6 0x39c041804b0022 0x2142cc8001018a 0x3640aa400181ce) (w 0x627980008017 0xb540f6805f03c5 0x12e2e7810a8023 0x10241ea833908c1))) (q (q (w 0x20e161802680bf 0x8ec04a85490475 0x1794089408585ce 0xc941a24085810a) (w 0x82c2c78091011a 0x135a062c2ad057e 0xb4406240e78002 0xde40bc40c581ce)) (q (w 0x40e105825881df 0xaf2085c32d0211 0xa641f3410d856a 0x10ac105831e821f) (w 0x45e10283e68227 0xfc208cc2a903e5 0x115208dc3bd00da 0x30a08ec44d0a0e)))) (q (q (q (w 0x30e173800f003e 0x12a4082814f0995 0x41618582ff0612 0x41420385b30825) (w 0x416185834f0002 0xb1414d852f03bd 0xfdc1f18197020a 0x403583eb07ea)) (q (w 0xf6418880f2820b 0xf740cb82c506ba 0x4141e983cb07be 0x82407381190856) (w 0x13fc105800102e6 0x41627f821d074e 0xcea0a7c4ff0439 0x8c1fb83e301d6))) (q (q (w 0x4215858f00d6 0x13fc12341658416 0x76c02e85d68307 0xf7c0cb82c505e2) (w 0xf4c1e383db0796 0x53c0c1858f02ca 0x46400084ff020a 0x82c21580e70412)) (q (w 0x416173823880bb 0x12b408282690b81 0x1a42e8830d012e 0x97c0a8813f05ce) (w 0x7c064808d0122 0x17406e80d107f6 0x17610480010232 0x174082c03b0805))))) (q (q (q (q (w 0xa94000820b0856 0xb3c227405d85a2 0x46621e8453023a 0x126a0a7c095047d) (w 0x148c10c41658076 0x15fa0c1c19706c6 0x50c1cc4195818a 0x9b423641438662)) (q (w 0xf7a0cfc25d0bba 0x111c23e84550b5e 0x160c06480c2834f 0x6441c9416b82d6) (w 0x50c08341b183ea 0x54c0aa813f0222 0x742083c2e5065e 0xd40ba4025804a))) (q (q (w 0x9ac26741438332 0xd5c09f837705c2 0x2840b3854d066a 0x14e050805282eb) (w 0xbd41ef83a707b5 0x52c00241cd85e6 0x1405182be800b 0xac418a81b68147)) (q (w 0x834088858b086e 0xf2c0a383cd027e 0x136406e81550002 0x141f082ef0146) (w 0xf54013816107aa 0x9e01383d48147 0x126c0dc802d0369 0xf540e6801f0a1a)))) (q (q (q (w 0x6d605183d300ae 0xdc198809f0731 0x3842958107027e 0xf540e681b507b6) (w 0xf4c02b80010796 0x77421b40378146 0x4fc0a585d707c2 0xf4c1d08057054e)) (q (w 0x7341e580270146 0x27e1e4800107aa 0xdc0f8800507c1 0x28c1e983d5013e) (w 0x1741744005804e 0x103c17a8408804f 0xf4c0e28454806f 0x27e0d681af032e))) (q (q (w 0xe9c03382f50ab5 0x19e05783fb024a 0xb4421980a1082d 0x38603b83c48147) (w 0x41e051812106b5 0x38617680e107c1 0x3841ed8077077d 0xe9c0e7803d01ba)) (q (w 0x5440a381550146 0x37c0a2403d820e 0x28c0838155007a 0x1de1d3835a807b) (w 0x152c0a240e18146 0xf1417683be820f 0x1054176840e824b 0x38408341b58002)))))) (q (q (q (q (q (w 0x108a01ec0a3007a 0x66c1b782ed074e 0x10cc05080a3007a 0xe9c16884ba807b) (w 0x52413b80f68147 0x19c05182c9097a 0xf604b8001007a 0x19e21d82ed0869)) (q (w 0x104a051c02f079d 0x386000840f05e2 0x3de22c82ef08d9 0x41e1f082eb07bd) (w 0x48e09182510649 0xf520cdc4bb07c2 0x12ec0cd82ef0246 0x125424184e68247))) (q (q (w 0x102417784148337 0x136c0cd41cd8002 0x1054175841283bb 0x11b4176846683e3) (w 0x514127823c83e7 0x10ac01d831d00f6 0x7de00f81b501c6 0x7dc0a281c901fd)) (q (w 0xba401e80af0512 0x7de0a480f481ff 0x3fe26c800101fe 0x163a0fcc00103ed) (w 0xb4c03d81f300c2 0x6d401d801f063a 0x82c02e842b028a 0x38c01e80ff05ce)))) (q (q (q (w 0x3d207fc3a700c3 0x40f841b58002 0x28c169822283e3 0x51c27f81f1003e) (w 0x1364071803d036a 0x37c07f806103aa 0x18626c81f900c2 0x10aa07fc1f909b1)) (q (w 0xb4c017803b0246 0x38c01e81d501ee 0x7c07f8061039a 0x40fb82c881ef) (w 0x18626c806101ee 0x10da07bc4d3086d 0xbe409540ff8566 0x10e2091c0eb0b46))) (q (q (w 0x6d61d3842f05e6 0x8e2077c0ef04b9 0x5d20e6c27f049a 0x2a409c8417009a) (w 0x2bc219842d07ce 0x7fc16e807700c2 0x52c0da83a703de 0x59c14a413980ee)) (q (w 0x5fc0c6811b01de 0x17401e801f0436 0xb7c135814b036a 0x14a2077c0770272) (w 0xb6c1d3800109ae 0x4e403b814901de 0x6d402e813903c6 0x98a03bc50300ee))))) (q (q (q (q (w 0xa3c09840ef80ba 0x13b208dc17904ba 0xd540aa413986aa 0x6d603b806682eb) (w 0x8f20eac4b9086d 0xc3a05ec0bd00f6 0x4097812b01d6 0xc6c2548417086e)) (q (w 0x18401e84b9017a 0x6d40a58149027e 0x1dc057828909b2 0x93c03b81fc817b) (w 0x3bc13940bd817a 0x13625e804d03e3 0xddc08d816703e1 0x13409783330946))) (q (q (w 0x99c02280230422 0x5240a580bd097a 0xf426c813f036a 0x77205ec01f00ee) (w 0x55c05b8111056a 0xc6c1ba825b051a 0xb0424a82210336 0x10ac0e4831e816f)) (q (w 0x4be00084028237 0x1fc05b82910245 0x10d421984170862 0x52409f8077007a) (w 0x2f4045812f09b2 0x12f201ec06103aa 0xf403b80bd004e 0x1dc0408130804f)))) (q (q (q (w 0x8b41f0403d804e 0xbb409c812500e2 0x9c1648145007a 0x65c085402780ee) (w 0x10b408d803302b6 0x10c407780eb00fe 0xb9c1418067086e 0x3d405385650566)) (q (w 0x100c01380af082e 0xb44033403d8002 0xf61e7803d074e 0x10d2030c07106d9) (w 0x10e41ad82f104ea 0x44407e406784a6 0x1360708155009a 0xf6013803d00cd))) (q (q (w 0xf41168067004d 0x52c06e80ba807b 0xb24090815102aa 0x12f2033c03d074e) (w 0xf403384bb02de 0x1742e64027804e 0xfea01ec02707f6 0x552033c0270ba6)) (q (w 0x9c0c7407781aa 0x39a053c58f0103 0x13205bc0670292 0x55406a80230146) (w 0x19c0a4814b027e 0x9c1fd80a709fe 0x8e05b84370102 0x425f83a7006d))))))) (q (q (q (q (q (q (w 0x163c0704037807a 0x9c1fd80d1006e 0x1dc02240238046 0x52401180d1014e) (w 0x8e01383fb00ce 0x51201bc5010af5 0x8c01383fb0016 0xa7c0c680608017)) (q (w 0x13fc083800b012a 0x51414080d90976 0x2e01383fb0046 0x163a01ec2af086d) (w 0x2c01383fb01b2 0xfec068802302ea 0x8e27b800b804e 0x87c0f7810d0559))) (q (q (w 0xb8c04b816b02fe 0x2c1d284a304da 0x116005839c804f 0x1262026c2170a95) (w 0x57c23d40618016 0x592033c00b08de 0x105c201801300ae 0x824215842d0766)) (q (w 0x1de005820b0002 0x29401bc0d9006d 0x9c21b408185ce 0x82c215821702da) (w 0x31c1de40a38016 0xfec04083bf0146 0xf1403b800f003e 0x20610483b700ba)))) (q (q (q (w 0x1440b181bd0355 0x126c0ac815d03ae 0xd2c040817b02f2 0x5fc1d18499069e) (w 0x8241db804d0786 0x82c21583af0076 0x6f421c40818016 0x75c02881ab02c6)) (q (w 0x5641d1849b069e 0x5e4082800b02ba 0x5fc21584990696 0x5e40eb81af0016) (w 0xd3c181834b00d2 0x4c08283a30932 0x82c215804d0102 0xc9a051c00b02fe))) (q (q (w 0xb0c1f540a580ba 0x1dc051820900da 0x50a03bc0010102 0x89c1b282fb0aa2) (w 0x74061809705c6 0x3e2040c00b0032 0x1741058209064e 0x2c03b818d02fe)) (q (w 0x119c0bb846e8147 0x2040648297064e 0xd3c183837d02fe 0x28c1ac83030746) (w 0x17403b818d0932 0x9c23340818016 0x5fc02e817708da 0x2c03b818d042e))))) (q (q (q (q (w 0x29e2d4846e804f 0x206130826b0101 0x90c11c8027014e 0x1dc0c6804d05ce) (w 0xb9c04040b78542 0x2cc11a40818542 0xe8c022815b06d6 0x20407c846f08ca)) (q (w 0x82c10482e7004e 0x2dc03b818d02fe 0x9e173808b0016 0x2061498327089d) (w 0x17422b817f0486 0x82403b818d08a2 0x11341228080816f 0x115c22880b70472))) (q (q (w 0x824173802708aa 0x634026817f00ba 0x634052402780ee 0x166c232408180ee) (w 0x59c0cf40a5814e 0x2cc02240bb8016 0x46405d80a7014a 0x5fc10582e70146)) (q (w 0xddc1d1836b009a 0x10dc0408067074a 0x82402e8077031a 0x25c04580a58016) (w 0x9542d440a785ce 0x30c0648297008a 0x29c04280a3014a 0xc1c1be808100ce)))) (q (q (q (w 0x1741048027086e 0x1dc0c6804d02fe 0x9e105842b0016 0x30a022c20b0855) (w 0x7c04b83fb01a6 0x1dc0bf85830aa6 0x10cc1d28377004e 0x472033c00b0102)) (q (w 0x19c22880b70472 0x82417383a306d6 0x9c03b818d009a 0x2c1a4800b008a) (w 0x1160288142804f 0x784026c51f02f1 0x2d413d4067803e 0x1de005833701d6))) (q (q (w 0x124a040c00b05b1 0x2c27a40a38016 0x29e0058306814b 0xb92059c00b0595) (w 0x2c1d140b58016 0x2ee00583a0816f 0xe4a05ec00b0749 0x2c1c040c38016)) (q (w 0x34e26b8436818f 0x16d206ac33f086d 0x2c25840e18542 0x3d600584d081cf) (w 0x175a07cc00b0965 0x2c11841058016 0x42e0058336820f 0xb8a086c00b0b95)))))) (q (q (q (q (q (w 0x2c0bb41198016 0x476005849a8237 0x10da091c00b0699 0x2c18b412589c2) (w 0x4e600585188263 0x10da02fc00b00bd 0x2c0c140c5818a 0x5160ca84368287)) (q (w 0x6c20a8c2a1034d 0x2c02941578016 0x14e17f80b68017 0xa0401b415f8212) (w 0x5960538394806f 0x171a0b5c0eb0145 0x1820b6c0bd0442 0x31c205416f86a2))) (q (q (w 0x4c60758130818f 0x4720bac16f0a85 0x38c01e4177803e 0x5600a80f882f3) (w 0x1be217806f07cd 0x60e21780750765 0x9ba0c6c1c10341 0x1dc08e418f854a)) (q (w 0x9bc15c811680ef 0x1ae03583e6822f 0x43c2aa82a5022d 0x5e615a8178822f) (w 0xe420cac51d03b1 0x15c082416582ca 0x82410081e68337 0x560668014833f)))) (q (q (q (w 0x16e02d820103c5 0x182066c16f0355 0x16440aa416f8b62 0x69e076826e8343) (w 0x90402f80eb083a 0x4204811f011a 0x47c04681a6835f 0x11642ec803c811b)) (q (w 0x17c143838d01c6 0x6bc0468591016e 0x422e8111023e 0xf612b824108c2) (w 0x3640a98149006d 0xa0406c81550b22 0x1340bd4037807a 0x13610381e2807b))) (q (q (w 0xa02fc0c5041d 0x3741154003845a 0x904001812102aa 0x15e40c581228007) (w 0x5640b1803d047e 0x6b40cc819102ba 0x2f41a784a30356 0xfec0b9801f016e)) (q (w 0x9040dc80870122 0xe9c2a5815501ba 0xc17380010242 0x17a001c0c50856) (w 0xe001854b039e 0x4aa01ec5cf07f5 0xe7c0a64087827e 0x151c05a408d8182))))) (q (q (q (q (w 0x2cc0bc80a28123 0xc601880228167 0x28c03082a30a35 0x30608a80330272) (w 0x1e09580070259 0x2a208cc26d0231 0x22e0458283050e 0x6cc054c1cb007d)) (q (w 0x6dc0d44123836e 0xb9c03f8109005a 0x10d2016c0b705fe 0x161414084330232) (w 0x7b4216802d07f6 0xb4421d411985ce 0x3fc07181370232 0x22c21881250806))) (q (q (w 0x7c0834119812e 0xfec0458431012e 0x16408b412d825e 0x59c21681ed03c6) (w 0x8842e4810d0876 0x16141408433086a 0x10c404b8119025a 0x2aa08bc2e70116)) (q (w 0x34a08cc117050a 0x3ac01641398002 0xfec09c80010806 0x10c408b84170232) (w 0x314091402d8116 0xec08bc42b018b 0x35c01241198202 0x4c1d9812d005a)))) (q (q (q (w 0x9ac0b64025801e 0x4d409b813b01fe 0x35e04b81e303d6 0x16e104805b03d9) (w 0x48e0f1820305a9 0x61c21a84a10155 0x48c106842b0ad6 0x94016808b0862)) (q (w 0x202055c05b085e 0x84c05383950576 0xecc06d829d04d6 0x5fc0c38189086a) (w 0xd2c106842b0ad6 0x4426c408180c2 0xd2c055843b0102 0x4b4012843100c2))) (q (q (w 0x16c217808b005a 0xa7406d83b28023 0x10ac2b5817f0312 0x164026405b8a62) (w 0x16c21a404d83da 0x834215856b030e 0x16142188279009a 0x80c037404d8422)) (q (w 0x94108804d01ae 0x1841a585850866 0x10c4016812d0022 0x170c087402d8116) (w 0x67c10481ed026a 0x4b4008802d085e 0xb60ad80e68023 0xecc21a81330a55)))))))) (q (q (q (q (q (q (q (w 0x8840fd857701fe 0x25c030810d0696 0x94045843102ce 0x10b409685850866) (w 0x16e09c804d8022 0x16c02b810b025d 0x10b404b804d082e 0x49408b404d8022)) (q (w 0x10cc0b380ad005a 0x10b401280970b0a 0x13421780bd06ee 0x22c218812d0022) (w 0x1a4085811880b7 0x105c000840300ae 0x10bc030830300b6 0x94008842d009a))) (q (q (w 0x15c07e4011812e 0x55409f841d0222 0xbc06e815301da 0xf540b080010806) (w 0x17c225825904de 0xf32012c20b041a 0x136409f81470336 0x4201857304de)) (q (w 0x1cc105820d00be 0x14012c103004a 0x20c1e680730422 0x16039821102c2) (w 0x5aa026c0f10679 0x940d9405b822a 0x694074811280bf 0xfc29f857c80d3)))) (q (q (q (w 0xfe00081d10022 0x3da040c0710765 0x22e051808381c6 0x3442c783b102d6) (w 0x1342e981470296 0x42018071005e 0xfe01f80f3079e 0x95a026c145006d)) (q (w 0x1074026816b0222 0xfc01b802f0b0a 0x141e780010806 0x5ac041800a807f) (w 0x51c0a5841d08c6 0xfec088812109b2 0x55422d83cf005e 0xfc00280010806))) (q (q (w 0x20e2b3815e809b 0x42c385670121 0x55408880950112 0x4201802f009a) (w 0xfc1fd8005079e 0x314017805a800b 0x140768069082e 0x3741e780010806)) (q (w 0xf3c04083cf00d6 0x940e5808e800b 0x1554002402f800a 0x6da002c02f0306) (w 0x1554119402f804a 0xb340e1403f846e 0x5740ca404d804a 0x115404f8197008a))))) (q (q (q (q (w 0x16e0e281bf0082 0xadc09f814303a5 0xf841cb819703b6 0x17402d83df07a6) (w 0x6e4013821f03de 0x1841ac83510606 0x94215804d0412 0x22c2cb405b859a)) (q (w 0x13402d805d0002 0x10601280430082 0x134021c2090005 0x1061e7804100b6) (w 0x5440b980c10625 0x101a026c06106a2 0xaac230405b818e 0x420180c100d3))) (q (q (w 0x1ae01280410856 0x1a4040c1150165 0x100c019806b0082 0x1ae01280010856) (w 0x132018c03108d5 0x1ac10480410002 0x100a026c0250856 0x10aa035c1730102)) (q (w 0x1ec0a74081804a 0xf0c27681110b7a 0x104c05a832f00e2 0x20417380310002) (w 0x403540318082 0x104012804d0062 0x13602e818e8063 0x5841f0819d09d9)))) (q (q (q (w 0x5d41e98209009a 0x941e8804102e6 0x136000803107be 0xeac1ed82fd07ad) (w 0x55406e80df0136 0x184059834b0222 0xf441ef804105ce 0x5cc018804d0796)) (q (w 0x502018c0250002 0x16c05b8033069e 0xfe01f845a8067 0xc2026c24b0061) (w 0xcc026805d01c2 0x10ac020804d0412 0x132019c0250002 0xce01880330086))) (q (q (w 0x77c2a281f50a39 0x18c1a883590326 0x5d403080350072 0x941e88041032e) (w 0x82402e83e107a6 0x8240018033009a 0x112a018c031009a 0xec18c4033890e)) (q (w 0xe612c8030806b 0x87c08f802b09fd 0x100c01d81410372 0x824013806106a2) (w 0x10ac01880850072 0x5a2012c0250002 0x17406a402780aa 0x82400180250072)))))) (q (q (q (q (q (w 0x15fc001c0250072 0xae00185cc804b 0xc248403187f6 0xfec00181c68073) (w 0x274138825a8083 0x6140c081688087 0x2c4043814c809b 0x5c4014405b8192)) (q (w 0x14340ac815d0ae2 0x240308351014a 0x153c04c80788013 0x1634003812b009e) (w 0x2dc1c380eb020a 0x1e03e80b5060a 0x1c03b8065024d 0x95c1fd800780b6))) (q (q (w 0xc841828111006a 0x2dc05a80a305fe 0x3ac002842b0076 0x105c11480010806) (w 0xc1419080068053 0xec0518111016a 0x2dc17f803501d6 0x420180050856)) (q (w 0xc02381ec800f 0x184181803b0686 0x44403d808c809f 0x2dc17f80a30212) (w 0xec202dc0b5060a 0x107416380750aaa 0x19c0dd800880bb 0x4741a580510aee)))) (q (q (q (w 0x34a004c03b00c2 0x682014c0010052 0x1fc01a406381a2 0x142158403000e) (w 0x1e05b82ff0002 0xd6001820303d1 0x4e2033c0cb0989 0xf6a035c3fb000e)) (q (w 0x1a2038c257023e 0x1c4088818d0b9e 0x1cc02582570482 0x1ac01b80050856) (w 0x1a601280378052 0x41a003c00707f5 0x5da035c07f0252 0x13c1fd40718076))) (q (q (w 0x100c002842b00d2 0x194035404f8002 0x1a6002842b0076 0x122c035803d0ae5) (w 0x10ac01d806500ae 0x2dc17f804f0806 0xf60148001000a 0xf4012807107f5)) (q (w 0x100c002842b006e 0x3ec07a403d8002 0x159c00d801700ce 0x47401283fb0106) (w 0x13c01e845d0066 0x10ac01d8029006e 0x5e0008403000a 0xca4005803508d9))))) (q (q (q (q (w 0x15c2ed84c300fe 0x409880eb008e 0xc8405b82ff0142 0x2e1fd8029016a) (w 0xa0400dc0d900b5 0x14215803b002e 0xfc00580010806 0x2e000840301d6)) (q (w 0x14215803b0035 0x3ac00380010806 0x2c13e80010806 0xa040314007802e) (w 0x33c11280428017 0x153c236832306ce 0x122c03e803501ca 0x1a405c84c90652))) (q (q (w 0x284201804700ca 0x2d419080b705fe 0xa400080bb06ea 0xfec03083030686) (w 0x5c145803f0016 0x100c002842b0076 0x1e00380750002 0x12c08f81c30045)) (q (w 0x10ac01d82570482 0x2e0008403000a 0x5c00380290aca 0x14038842a800f) (w 0x1a200dc0010806 0x5c01583fb00a6 0x1c22c80010806 0x6c1fd40078052)))) (q (q (q (w 0x17401480070016 0xf9c10081e4800f 0x11c02b8049085a 0x2fc0e8400b8006) (w 0xd0c00983fb0766 0xec08e800f0022 0xc0c00580050856 0x1c20b840300c2)) (q (w 0xc0f640018002 0x2e00181e2800f 0x82001c003063d 0x170c1fd400f815e) (w 0x5e2c283fa8027 0x2002c0050855 0x4f4000401b80b2 0x5e00b80008043))) (q (q (w 0x2011c19f0001 0x24c006400181da 0x960c08512801b 0x6e003801b00dd) (w 0x472014c2830a69 0x1c02380050076 0x104003c01f025e 0x61c00480048057)) (q (w 0x10b421a842f025e 0x17a004c01f0056 0x82019c02f0152 0x942dc40118022) (w 0x10cc0b3858302ae 0x154008843b0052 0x4741a5804700a2 0xcc215803b00c2))))))) (q (q (q (w 0x4bc21684350202 0x26015801f0012 0x9c06181a30199 0x6140c0815d0a26) (w 0x4742c1817d00aa 0x1141a5803b02ce 0x1841ac83510606 0x2600480408023)) (q (w 0xecc06480010019 0x3c097801501f2 0x242188435003e 0x10b408d80048003) (w 0x10d421781870036 0x5c21980090862 0x4fc009400d8002 0x7bc03681650766))) (q (q (w 0x3bc00583e70876 0x2e00b84330046 0xa007c0110009 0xe215802f0152) (w 0x56c08d804d02dd 0x6400e80030076 0x5c2198101001e 0x34097800b085a)) (q (w 0x2421884350002 0xb421881cd0003 0x14003842d02ce 0x401c8433003e) (w 0x10062 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576589 : (runProg 5 (evenMask 217) (s2576589,get4 s2576589 0) p2576589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2359,Z4034,(R u1 Z9 1)⟩,⟨Z936,(R u127 Z2841 127),Z4167,Z936⟩,⟨Z1341,Z3335,Z1341,Z1341⟩,⟨(R u39 Z2014 39),Z3830,(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),Z2499,Z4060,(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103)⟩,⟨Z1038,Z2912,Z1038,Z1038⟩,⟨(R u96 (R u84 Z1438 84) 96),Z3543,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u34 Z2125 34),Z3882,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨(R u16 Z572 16),(R (R (R Z2646 u99 99) u113 113) u123 123),Z4119,(R u16 Z572 16)⟩,⟨(R Z1177 u95 95),Z3071,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1507,Z3641,Z1507,Z1507⟩,⟨Z2229,Z3915,Z2229,Z2229⟩⟩,⟨⟨Z716,(R (R (R Z2747 u101 101) u113 113) u125 125),Z4139,Z716⟩,⟨(R u96 Z1228 96),(R (R Z3225 u125 125) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u34 Z1802 34),Z3762,(R u34 Z1802 34),(R u34 Z1802 34)⟩,⟨Z2306,Z3939,Z2306,Z2306⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u127 Z2411 127),Z4041,(R u1 Z212 1)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2855 u103 103),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3462,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u39 Z2020 39),Z3858,(R u39 Z2020 39),(R u39 Z2020 39)⟩⟩,⟨⟨(R u1 Z424 1),Z2594,Z4064,(R u1 Z424 1)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z2935 u59 59) u61 61),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1464,Z3575,Z1464,Z1464⟩,⟨(R (R Z2191 u47 47) u59 59),Z3886,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2673 u20 20) u50 50),Z4123,(R u15 Z621 15)⟩,⟨Z1182,(R Z3093 u59 59),Z1182,Z1182⟩,⟨(R u96 Z1530 96),Z3684,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2255,Z3922,Z2255,Z2255⟩⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z2752 u101 101) u113 113) u125 125),Z4155,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1247,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1247,Z1247⟩,⟨(R u39 Z1867 39),Z3786,(R u39 Z1867 39),(R u39 Z1867 39)⟩,⟨(R (R Z2326 u101 101) u125 125),Z3950,(R (R Z2326 u101 101) u125 125),(R (R Z2326 u101 101) u125 125)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z2435,Z4047,(R u15 Z308 15)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2877,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1394,Z3488,Z1394,Z1394⟩,⟨Z2065,Z3866,Z2065,Z2065⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z2615 u55 55) u59 59),(R u97 Z4092 97),(R u15 Z519 15)⟩,⟨Z1130,(R (R (R Z2961 u105 105) u123 123) u125 125),Z1130,Z1130⟩,⟨(R (R Z1473 u31 31) u61 61),Z3591,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2203,Z3902,Z2203,Z2203⟩⟩,⟨⟨(R u15 Z631 15),(R u84 Z2691 84),Z4129,(R u15 Z631 15)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z3122 u123 123) u128 128),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3722,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R (R Z2271 u100 100) u106 106),Z3929,(R (R Z2271 u100 100) u106 106),(R (R Z2271 u100 100) u106 106)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z2762,Z4159,(R u16 (R u15 Z782 15) 16)⟩,⟨(R Z1259 u17 17),(R u63 Z3269 63),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u34 Z1910 34),Z3799,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨Z2332,Z3956,Z2332,Z2332⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z2484 u80 80) u128 128),Z4054,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1025,(R Z2884 u55 55),Z1025,Z1025⟩,⟨(R u96 Z1426 96),Z3536,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2077,Z3875,Z2077,Z2077⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z2641 u99 99) u113 113) u123 123),(R u97 Z4100 97),(R u15 Z530 15)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2992,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3613,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2223,Z3909,Z2223,Z2223⟩⟩,⟨⟨Z654,(R (R Z2721 u55 55) u61 61),Z4135,Z654⟩,⟨(R u96 Z1217 96),(R Z3201 u61 61),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u39 Z1751 39),Z3739,(R u39 Z1751 39),(R u39 Z1751 39)⟩,⟨(R (R Z2297 u47 47) u61 61),Z3935,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R Z2804 u86 86) u102 102) u114 114),Z4163,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),Z3318,(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),Z3808,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,⟨Z2339,Z3960,Z2339,Z2339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2365,(R u97 Z4037 97),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z941 u17 17) u20 20),(R u127 Z2843 127),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3337,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u39 Z2016 39),Z3833,(R u39 Z2016 39),(R u39 Z2016 39)⟩⟩,⟨⟨Z353,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4061,Z353⟩,⟨Z1039,Z2922,Z1039,Z1039⟩,⟨(R u96 Z1439 96),Z3545,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u34 Z2128 34),Z3883,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨(R u16 Z584 16),Z2647,Z4120,(R u16 Z584 16)⟩,⟨(R Z1179 u95 95),Z3086,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1509,Z3661,Z1509,Z1509⟩,⟨Z2230,Z3916,Z2230,Z2230⟩⟩,⟨⟨(R u16 (R u15 Z725 15) 16),(R (R Z2748 u113 113) u125 125),Z4140,(R u16 (R u15 Z725 15) 16)⟩,⟨Z1235,(R (R Z3227 u125 125) u128 128),Z1235,Z1235⟩,⟨(R u39 Z1854 39),Z3763,(R u39 Z1854 39),(R u39 Z1854 39)⟩,⟨(R (R (R Z2323 u101 101) u105 105) u125 125),Z3944,(R (R (R Z2323 u101 101) u105 105) u125 125),(R (R (R Z2323 u101 101) u105 105) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u127 Z2414 127),Z4044,(R u1 Z213 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2859,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1370,Z3463,Z1370,Z1370⟩,⟨(R u39 Z2021 39),Z3859,(R u39 Z2021 39),(R u39 Z2021 39)⟩⟩,⟨⟨(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106),Z2597,(R u97 Z4082 97),(R (R (R (R Z510 u66 66) u73 73) u90 90) u106 106)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R Z2938 u59 59) u61 61),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3577,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2193 u47 47) u59 59),Z3895,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z622 15),Z2678,Z4124,(R u15 Z622 15)⟩,⟨Z1186,(R Z3094 u59 59),Z1186,Z1186⟩,⟨(R u96 Z1542 96),Z3686,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2256,Z3923,Z2256,Z2256⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z2753,Z4156,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1248,(R u63 Z3265 63),Z1248,Z1248⟩,⟨(R u39 Z1868 39),Z3787,(R u39 Z1868 39),(R u39 Z1868 39)⟩,⟨(R (R (R Z2327 u101 101) u105 105) u125 125),Z3951,(R (R (R Z2327 u101 101) u105 105) u125 125),(R (R (R Z2327 u101 101) u105 105) u125 125)⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),(R u16 Z2450 16),Z4048,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2880 u55 55),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1398,Z3489,Z1398,Z1398⟩,⟨Z2067,Z3868,Z2067,Z2067⟩⟩,⟨⟨Z522,(R (R Z2616 u55 55) u59 59),(R u97 Z4094 97),Z522⟩,⟨Z1135,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z1135,Z1135⟩,⟨Z1478,Z3594,Z1478,Z1478⟩,⟨(R (R (R Z2217 u99 99) u105 105) u123 123),(R u97 Z3905 97),(R (R (R Z2217 u99 99) u105 105) u123 123),(R (R (R Z2217 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R u15 Z632 15),Z2700,Z4130,(R u15 Z632 15)⟩,⟨(R u84 Z1214 84),(R Z3198 u61 61),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z3735,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨(R (R Z2273 u100 100) u106 106),Z3930,(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z2767,Z4160,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1274,(R u63 Z3270 63),Z1274,Z1274⟩,⟨(R u34 Z1911 34),Z3800,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨Z2333,Z3957,Z2333,Z2333⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z2485 u80 80) u128 128),Z4055,(R u15 Z317 15)⟩,⟨Z1027,(R Z2907 u128 128),Z1027,Z1027⟩,⟨(R u96 Z1427 96),Z3538,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2080,Z3876,Z2080,Z2080⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2642 u113 113) u123 123),(R u97 Z4102 97),(R u15 Z531 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3620,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2224,Z3912,Z2224,Z2224⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z2722 u55 55) u61 61),Z4136,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨Z1218,Z3221,Z1218,Z1218⟩,⟨(R u39 Z1763 39),Z3741,(R u39 Z1763 39),(R u39 Z1763 39)⟩,⟨(R (R Z2299 u47 47) u61 61),Z3936,(R (R Z2299 u47 47) u61 61),(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨Z917,(R (R (R Z2805 u86 86) u102 102) u114 114),Z4164,Z917⟩,⟨(R u18 Z1290 18),Z3325,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),Z3809,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,⟨Z2341,(R u97 Z4021 97),Z2341,Z2341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z2371,Z4039,(R u1 Z103 1)⟩,⟨(R u84 Z952 84),(R u127 Z2847 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3339,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u39 Z2017 39),Z3835,(R u39 Z2017 39),(R u39 Z2017 39)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4062,(R Z400 u80 80)⟩,⟨Z1064,(R (R Z2933 u59 59) u61 61),Z1064,Z1064⟩,⟨Z1447,Z3553,Z1447,Z1447⟩,⟨Z2170,Z3884,Z2170,Z2170⟩⟩,⟨⟨(R Z617 u80 80),Z2652,Z4121,(R Z617 u80 80)⟩,⟨(R Z1180 u95 95),Z3087,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1519,Z3680,Z1519,Z1519⟩,⟨Z2233,Z3917,Z2233,Z2233⟩⟩,⟨⟨(R u16 (R u15 Z726 15) 16),(R (R Z2750 u101 101) u125 125),Z4153,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1236,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1236,Z1236⟩,⟨(R u39 Z1855 39),Z3773,(R u39 Z1855 39),(R u39 Z1855 39)⟩,⟨(R (R Z2324 u101 101) u105 105),Z3945,(R (R Z2324 u101 101) u105 105),(R (R Z2324 u101 101) u105 105)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z298 u66 66) u69 69) u86 86) u102 102),(R u127 Z2420 127),Z4045,(R (R (R (R Z298 u66 66) u69 69) u86 86) u102 102)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2870,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3464,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2057,Z3860,Z2057,Z2057⟩⟩,⟨⟨Z512,Z2604,(R u97 Z4084 97),Z512⟩,⟨(R u18 Z1087 18),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3578,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R (R Z2195 u47 47) u59 59),Z3896,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨Z628,(R u84 Z2680 84),Z4127,Z628⟩,⟨Z1192,(R Z3096 u59 59),Z1192,Z1192⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z3716,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2259,Z3924,Z2259,Z2259⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z2755,Z4157,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1251,(R u63 Z3266 63),Z1251,Z1251⟩,⟨Z1872,Z3789,Z1872,Z1872⟩,⟨(R (R (R Z2328 u101 101) u105 105) u125 125),Z3952,(R (R (R Z2328 u101 101) u105 105) u125 125),(R (R (R Z2328 u101 101) u105 105) u125 125)⟩⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z2456 u47 47),Z4049,(R u39 Z310 39)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2881 u55 55),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1404,Z3495,Z1404,Z1404⟩,⟨Z2070,Z3873,Z2070,Z2070⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z2619 u55 55) u59 59),(R u97 Z4096 97),(R u15 Z525 15)⟩,⟨Z1141,Z2965,Z1141,Z1141⟩,⟨Z1481,Z3595,Z1481,Z1481⟩,⟨(R (R Z2218 u99 99) u105 105),Z3907,(R (R Z2218 u99 99) u105 105),(R (R Z2218 u99 99) u105 105)⟩⟩,⟨⟨(R u15 Z633 15),Z2707,Z4131,(R u15 Z633 15)⟩,⟨(R u84 Z1215 84),(R Z3199 u61 61),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z3737,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨Z2276,Z3931,Z2276,Z2276⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z2781,Z4161,(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u63 Z3272 63),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨(R u39 Z1971 39),Z3803,(R u39 Z1971 39),(R u39 Z1971 39)⟩,⟨Z2335,Z3958,Z2335,Z2335⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z2486 u80 80) u128 128),Z4056,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1032,(R Z2909 u128 128),Z1032,Z1032⟩,⟨(R u84 Z1429 84),Z3539,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2083,Z3880,Z2083,Z2083⟩⟩,⟨⟨Z548,(R (R (R Z2644 u99 99) u113 113) u123 123),Z4114,Z548⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3632,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2226,Z3913,Z2226,Z2226⟩⟩,⟨⟨(R u16 Z687 16),(R (R Z2724 u55 55) u61 61),Z4137,(R u16 Z687 16)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z3222,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u39 Z1764 39),Z3756,(R u39 Z1764 39),(R u39 Z1764 39)⟩,⟨(R (R Z2300 u47 47) u61 61),Z3937,(R (R Z2300 u47 47) u61 61),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨Z934,(R u127 Z2834 127),Z4165,Z934⟩,⟨(R u18 Z1293 18),Z3327,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z3826,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩,⟨Z2345,Z4025,Z2345,Z2345⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),(R (R Z2381 u102 102) u106 106),Z4040,(R u1 Z211 1)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u127 Z2850 127),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3341,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u39 Z2019 39),Z3837,(R u39 Z2019 39),(R u39 Z2019 39)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4063,(R u1 Z423 1)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z2934 u59 59) u61 61),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨Z1455,Z3574,Z1455,Z1455⟩,⟨Z2185,Z3885,Z2185,Z2185⟩⟩,⟨⟨Z618,(R (R Z2671 u20 20) u50 50),Z4122,Z618⟩,⟨(R Z1181 u95 95),(R Z3092 u59 59),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u96 Z1529 96),Z3683,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2242,Z3918,Z2242,Z2242⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z2751 u101 101) u113 113) u125 125),Z4154,(R u15 Z735 15)⟩,⟨Z1239,(R u127 Z3260 127),Z1239,Z1239⟩,⟨(R u39 Z1866 39),Z3774,(R u39 Z1866 39),(R u39 Z1866 39)⟩,⟨(R (R Z2325 u105 105) u125 125),(R u97 Z3948 97),(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2430 u79 79) u103 103),Z4046,Z300⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2873,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3465,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),Z3861,(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩⟩,⟨⟨(R u15 Z518 15),Z2610,(R u97 Z4086 97),(R u15 Z518 15)⟩,⟨Z1129,(R (R (R Z2960 u113 113) u123 123) u125 125),Z1129,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),Z3579,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2196 u47 47) u59 59),Z3901,(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨(R u15 Z630 15),(R u84 Z2682 84),Z4128,(R u15 Z630 15)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z3119 u123 123) u128 128),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3719,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2268,(R u97 Z3927 97),Z2268,Z2268⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z2761,Z4158,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1254,(R u63 Z3267 63),Z1254,Z1254⟩,⟨(R Z1877 u33 33),Z3792,(R Z1877 u33 33),(R Z1877 u33 33)⟩,⟨Z2329,Z3955,Z2329,Z2329⟩⟩⟩,⟨⟨⟨(R u15 Z314 15),Z2466,(R u97 Z4052 97),(R u15 Z314 15)⟩,⟨Z1023,(R Z2883 u55 55),Z1023,Z1023⟩,⟨(R u96 (R u84 Z1425 84) 96),Z3500,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2076,Z3874,Z2076,Z2076⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z2620 u55 55) u59 59),(R u97 Z4098 97),(R u15 Z529 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2966,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1490,Z3596,Z1490,Z1490⟩,⟨(R (R (R Z2222 u99 99) u105 105) u123 123),Z3908,(R (R (R Z2222 u99 99) u105 105) u123 123),(R (R (R Z2222 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R u15 Z634 15),Z2710,Z4132,(R u15 Z634 15)⟩,⟨(R u96 Z1216 96),(R Z3200 u61 61),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3738,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2294,Z3934,Z2294,Z2294⟩⟩,⟨⟨(R u16 Z788 16),(R (R (R Z2802 u86 86) u102 102) u114 114),Z4162,(R u16 Z788 16)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),Z3317,(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3806,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩,⟨Z2337,Z3959,Z2337,Z2337⟩⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z2487 u80 80) u128 128),Z4059,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1037,(R Z2910 u128 128),Z1037,Z1037⟩,⟨(R u96 (R u84 Z1437 84) 96),Z3540,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u34 Z2122 34),Z3881,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z2645 u99 99) u123 123),Z4115,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R Z1176 u95 95),(R (R (R Z3017 u90 90) u106 106) u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1500,Z3639,Z1500,Z1500⟩,⟨Z2227,Z3914,Z2227,Z2227⟩⟩,⟨⟨Z707,(R (R Z2726 u55 55) u61 61),Z4138,Z707⟩,⟨(R u96 (R u84 Z1226 84) 96),(R (R Z3224 u125 125) u128 128),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u39 Z1765 39),Z3758,(R u39 Z1765 39),(R u39 Z1765 39)⟩,⟨(R (R Z2302 u47 47) u61 61),Z3938,(R (R Z2302 u47 47) u61 61),(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨Z935,(R u127 Z2837 127),Z4166,Z935⟩,⟨(R u18 Z1303 18),Z3333,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2011,Z3829,Z2011,Z2011⟩,⟨Z2358,Z4032,Z2358,Z2358⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576589 ok2576589)
