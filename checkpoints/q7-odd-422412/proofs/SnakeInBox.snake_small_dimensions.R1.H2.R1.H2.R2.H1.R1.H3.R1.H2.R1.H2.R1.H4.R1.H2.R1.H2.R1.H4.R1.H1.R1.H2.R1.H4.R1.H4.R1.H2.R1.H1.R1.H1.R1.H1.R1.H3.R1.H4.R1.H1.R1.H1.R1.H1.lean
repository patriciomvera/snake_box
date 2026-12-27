import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677319198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 14027448521) (lf 9150688575524852891828)) (node (node (lf 97317584773261) (lf 131953610063926) (lf 97317584773261) (lf 97317584773261)) (lf 63225878437907) (lf 118211661586583) (lf 3244315)) (node (node (lf 7969822190145161560200) (lf 16913309820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124085) (lf 1089999767986790562) (lf 3424599)) (node (lf 1400995) (lf 7047159881) (lf 110016382146554406048989228) (lf 3359103))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 63227623530515) (lf 1693423836756607064)) (node (node (lf 12013723795) (lf 13825065027) (lf 12013723795) (lf 12013723795)) (lf 12685058227) (lf 16711885015) (lf 3162411)) (node (lf 102814874558611) (lf 139100906021021) (lf 15638257863) (lf 3424615)) (node (lf 30239724216359) (lf 58829174300683) (lf 13577380161132188991568) (lf 113259361976336))) (node (node (node (lf 614411) (lf 15704809578) (lf 614411) (lf 614411)) (lf 11745444006) (lf 1089990970819895442) (lf 16980541628)) (node (node (lf 30238650343447) (lf 131955220676686) (lf 30238650343447) (lf 30238650343447)) (lf 100617327796375) (lf 120410684874907) (lf 3359035)) (node (lf 846764701413228692) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 3342701)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 63228563054643) (lf 100065759117336))) (node (node (node (lf 5301739531) (lf 15369355310) (lf 5301739531) (lf 5301739531)) (lf 132503030849705) (lf 1761367) (lf 3260675)) (node (node (lf 819738705199775878) (lf 128657491050586) (lf 819738705199775878) (lf 819738705199775878)) (lf 33539064487963) (lf 6375989279) (lf 3293509)) (node (lf 18144022437905) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 3342709)) (node (lf 1400875) (lf 12322848423588720623686) (lf 66528306159701) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 13825064990) (lf 1204363) (lf 1204363)) (lf 8633913990596238000266) (lf 14027448465) (lf 2039991)) (node (node (lf 936845489248239752) (lf 12482797626) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213615283) (lf 1777753) (lf 3408159)) (node (node (lf 32437539397651) (lf 136354877866086) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860077) (lf 958565) (lf 3211609)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 14564368537) (lf 3440943)) (node (lf 120409073885339) (lf 1135011022027194524) (lf 15504007335) (lf 3178857)) (node (lf 56628540203047) (lf 129206509478091) (lf 132507057856721) (lf 15369109520))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 62125695688745) (lf 6241820755) (lf 1056863)) (node (node (lf 30238650327059) (lf 119861129461846) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 14698496154) (lf 3522875)) (node (lf 2214846491) (lf 1745101) (lf 132506789404841) (lf 3441009)) (node (lf 7046766631) (lf 7315529805) (lf 1666395090623021106) (lf 117657945423896))) (node (node (node (lf 5301854225) (lf 133052584837166) (lf 5301854225) (lf 5301854225)) (lf 797232803100295312) (lf 52232775720983) (lf 3350935)) (node (node (lf 963870385950048390) (lf 138553095848026) (lf 963870385950048390) (lf 963870385950048390)) (lf 1414163272302936090) (lf 1769632) (lf 3342663)) (node (lf 2214830097) (lf 127008023109831) (lf 130307900137643) (lf 3424633)) (node (lf 32438747488267) (lf 114363102478534) (lf 112434528969722038816768052) (lf 117658213859356)))) (node (node (node (node (lf 1105927) (lf 1875998) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 132505178579089) (lf 1892567)) (node (node (lf 1812127763) (lf 12483076154) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 48934106505241) (lf 3178789)) (node (node (lf 50029859659795) (lf 136355146301546) (lf 50029859659795) (lf 50029859659795)) (lf 4094009373) (lf 2007269) (lf 3490139)) (node (lf 1417385) (lf 14564270217) (lf 139104396091565) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 14362632278) (lf 92919001325703) (lf 92919001325703)) (lf 3154468903) (lf 133605092925651) (lf 68727329366077)) (node (node (lf 117108525670547) (lf 16643981379) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424759956) (lf 9150562459341049888920) (lf 3277107)) (node (lf 981870491076804746) (lf 175930450870304) (lf 1908841) (lf 3391851)) (node (lf 100617059377319) (lf 120410416439435) (lf 132506990739664) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 7583703085) (lf 7852499029) (lf 1056893)) (node (node (lf 47830836371463) (lf 128657222615126) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297257) (lf 68725718605901) (lf 3408193)) (node (lf 52228882915351) (lf 1630279) (lf 9150666052579048063176) (lf 3359091)) (node (lf 12416524455) (lf 13758980237) (lf 134706483716307) (lf 126454038577176))) (node (node (node (lf 5301985291) (lf 12214362166) (lf 5301985291) (lf 5301985291)) (lf 1466419) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 10330573015638421454856) (lf 15705350250) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103916399583387) (lf 1859683) (lf 3457359)) (node (lf 10805813393) (lf 963883583378350214) (lf 129207784521898) (lf 3187075)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 139104664576213) (lf 126454307012636)))) (node (node (node (node (lf 581639) (lf 16241279006) (lf 581639) (lf 581639)) (lf 12684992683) (lf 16174948497) (lf 2039929)) (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (lf 4094074931) (lf 12691900403601361141784) (lf 3326245)) (node (node (lf 50031738707987) (lf 138554572243056) (lf 50031738707987) (lf 50031738707987)) (lf 103916399665309) (lf 1612345848116297798) (lf 3309923)) (node (lf 1876141) (lf 58829174317131) (lf 9298226494919463764140) (lf 95667175669776))) (node (node (node (lf 900812294652559497) (lf 1876131) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768688294) (lf 120410953375891) (lf 14020102025498287898684)) (node (node (lf 17044108140563) (lf 13825253454) (lf 17044108140563) (lf 17044108140563)) (lf 170427993702422) (lf 12765570287955625001034) (lf 3424567)) (node (lf 88521223397517) (lf 581699) (lf 66527500755017) (lf 3539307)) (node (lf 127004935774343) (lf 1053955576194228362) (lf 1085497268139327664) (lf 10200793112))) (node (node (node (lf 774704907479523466) (lf 113261375242286) (lf 774704907479523466) (lf 774704907479523466)) (lf 91882494582086001678942224) (lf 16443449557) (lf 3162371)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 6376087631) (lf 3547567)) (node (lf 1318945) (lf 47834057990151) (lf 1925227) (lf 3506547)) (node (lf 15637815465) (lf 1062963875027697804) (lf 16309182643) (lf 136349643374616))) (node (node (node (lf 5301985311) (lf 12214640694) (lf 5301985311) (lf 5301985311)) (lf 63225475784723) (lf 119311441748167) (lf 3293463)) (node (node (lf 6789122479188201341064) (lf 16242221170) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643761306) (lf 106994141370980030466244642) (lf 3277139)) (node (lf 352291) (lf 5973286983) (lf 62129722712109) (lf 3416479)) (node (lf 129204361732267) (lf 12396576851988690042896) (lf 139104933028021) (lf 136349911810076))))) (node (node (node (node (node (lf 1138823) (lf 12214255646) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 132505178595529) (lf 2040051)) (node (node (lf 114910844690577) (lf 133053121708086) (lf 114910844690577) (lf 114910844690577)) (lf 92487031319405306755432466) (lf 14430134423) (lf 3277083)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 827491) (lf 3473751)) (node (lf 1466531) (lf 14027399367) (lf 110016824881924623227781164) (lf 3383707))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 63228026216531) (lf 1693423836756508760)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 12148170901) (lf 14564384921) (lf 3244331)) (node (lf 120407060603027) (lf 139100905971869) (lf 15638257831) (lf 3457383)) (node (lf 56628003282983) (lf 58829979607051) (lf 13577380161132188991536) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 16107044899) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 1089990970954113170) (lf 16980476092)) (node (node (lf 47830836387863) (lf 133054732320846) (lf 47830836387863) (lf 47830836387863)) (lf 12282388647) (lf 14698561738) (lf 3391803)) (node (lf 846763051944411276) (lf 1679561) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 1666395641519816786) (lf 102264782405656))) (node (node (node (lf 2080514055) (lf 126455514972206) (lf 2080514055) (lf 2080514055)) (lf 132503030849681) (lf 52232775721043) (lf 3285391)) (node (node (lf 963853893275631750) (lf 131956025983066) (lf 963853893275631750) (lf 963853893275631750)) (lf 32439015923739) (lf 14564335777) (lf 3342661)) (node (lf 2214846489) (lf 127007486189767) (lf 1630362445917274154) (lf 3252619)) (node (lf 32438747504683) (lf 114912858300615) (lf 66528306159669) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 14362001438) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 132505178595473) (lf 1990887)) (node (node (lf 936845490254913672) (lf 113262180548666) (lf 936845490254913672) (lf 936845490254913672)) (lf 102816619585683) (lf 66526426882133) (lf 3440927)) (node (node (lf 32437539397643) (lf 138553901154406) (lf 32437539397643) (lf 32437539397643)) (lf 68723570860061) (lf 1876195) (lf 3342681)) (node (lf 1384611) (lf 14564335817) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 891803995751907463) (lf 13825064995) (lf 891803995751907463) (lf 891803995751907463)) (lf 26941189349415) (lf 102157552558725185994768402) (lf 1121530463204868280)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058197) (lf 16711885001) (lf 3457327)) (node (lf 120409073868947) (lf 4094042145) (lf 127008828350631) (lf 3309929)) (node (lf 56628003266567) (lf 113813212455051) (lf 132507057856689) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 3288719377) (lf 7852433491) (lf 25636634718)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974297) (lf 120410617757850) (lf 3277117)) (node (lf 2214846487) (lf 1876173) (lf 136905372803273) (lf 3457393)) (node (lf 3288670217) (lf 7315628109) (lf 16443662563) (lf 119856968712216))) (node (node (node (lf 5301985297) (lf 136351119769646) (lf 5301985297) (lf 5301985297)) (lf 1080961229026328720) (lf 52232641470535) (lf 3416479)) (node (node (lf 1253401) (lf 15435874405) (lf 1253401) (lf 1253401)) (lf 1414162721943142426) (lf 1704096) (lf 3342667)) (node (lf 2214797329) (lf 118211393151111) (lf 129758144512202) (lf 3449251)) (node (lf 58827831894059) (lf 13960339658) (lf 112434676543674628493180980) (lf 119857237147676)))) (node (node (node (node (lf 73735) (lf 15435874334) (lf 73735) (lf 73735)) (lf 7315267629) (lf 16174948553) (lf 1892535)) (node (node (lf 3422740499) (lf 15369453626) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3195173)) (node (node (lf 32437673615371) (lf 138554169589866) (lf 32437673615371) (lf 32437673615371)) (lf 8389107757) (lf 1892455) (lf 3318163)) (node (lf 1482921) (lf 15638012041) (lf 139104127393965) (lf 9663922192))) (node (node (node (lf 110512261243017) (lf 14630469667) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417126) (lf 133605361361107) (lf 14020102025498824900700)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 1794139) (lf 3309875)) (node (lf 981886983751221386) (lf 1441222253529661472) (lf 66528037642343) (lf 3441003)) (node (lf 96218610196615) (lf 129206509461643) (lf 132506990739632) (lf 136349106503696))) (node (node (node (lf 13624500363) (lf 100067235512366) (lf 13624500363) (lf 13624500363)) (lf 3288670225) (lf 14564368595) (lf 8658034801)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 51133398229021) (lf 3440961)) (node (lf 6375596059) (lf 47834058006599) (lf 8855486620552901755048) (lf 3391859)) (node (lf 15637749927) (lf 15906513101) (lf 134706483585203) (lf 128653061865496))) (node (node (node (lf 3154370567) (lf 113261912113206) (lf 3154370567) (lf 3154370567)) (lf 32439284441139) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 88520954929301) (lf 16107044965) (lf 88520954929301) (lf 88520954929301)) (lf 102816351084699) (lf 63229100089443) (lf 3490127)) (node (lf 10805780625) (lf 1035941177416278150) (lf 1941613) (lf 3219847)) (node (lf 90068884478223274941366282) (lf 62127843434573) (lf 139104664576181) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 16643981342) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 8855378520966094717072) (lf 66528306077785)) (node (node (lf 5570453523) (lf 133053390143546) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 14564384981) (lf 3162407)) (node (node (lf 50031738707979) (lf 136355683172466) (lf 50031738707979) (lf 50031738707979)) (lf 139100906021045) (lf 1612345848116297766) (lf 3342691)) (node (lf 1876149) (lf 58829979623499) (lf 9298240007367613317292) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 15435874339) (lf 1138699) (lf 1138699)) (lf 96768768688294) (lf 133605361344659) (lf 139104664527037)) (node (node (lf 30238247673875) (lf 15369617486) (lf 30238247673875) (lf 30238247673875)) (lf 170427993604118) (lf 12765570287955625000986) (lf 3473719)) (node (lf 103914654638235) (lf 614467) (lf 66527500754985) (lf 3178861)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 1990771) (lf 10200834072))) (node (node (node (lf 918828891648401546) (lf 117659421818926) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524526737) (lf 14564368533) (lf 3187075)) (node (node (lf 118207768879251) (lf 14630559834) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628740264) (lf 6376087583) (lf 3178821)) (node (lf 18144022470681) (lf 56630151012359) (lf 59930565173291) (lf 3539315)) (node (lf 15637881001) (lf 1695823) (lf 1099011914909499570) (lf 138548666662936))) (node (node (node (lf 9961593105863934033926) (lf 15369420854) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 32439284424723) (lf 14564384979) (lf 3375385)) (node (node (lf 7969714099905612644488) (lf 16643981413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846779546229620890) (lf 133606435250403) (lf 3342675)) (node (lf 417827) (lf 7047028807) (lf 68726792478765) (lf 3441021)) (node (lf 129205167038635) (lf 14027448525) (lf 139104664330421) (lf 138548935098396))))) (node (node (node (node (node (lf 1204359) (lf 12482723870) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 114912858284177) (lf 2040039)) (node (node (lf 792721505079361672) (lf 136351656640566) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619602099) (lf 14430036119) (lf 3391773)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 4094124061) (lf 860261) (lf 3490135)) (node (lf 1859747) (lf 14564270279) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 50033618214931) (lf 16712114393)) (node (node (lf 12013756563) (lf 14630469699) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 119311441666201) (lf 3309867)) (node (lf 102814874558603) (lf 139100905906333) (lf 128108608413863) (lf 3506535)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 13577380161132188794928) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 16107462768) (lf 5033385995) (lf 5033385995)) (lf 3288719405) (lf 1744981) (lf 139104597409980)) (node (node (lf 47830433718279) (lf 136353267253326) (lf 47830433718279) (lf 47830433718279)) (lf 12282388631) (lf 120410617757850) (lf 3440955)) (node (lf 846764701413179532) (lf 1745097) (lf 136905372803303) (lf 3375473)) (node (lf 1384489) (lf 7315497035) (lf 1666395641519816754) (lf 10201096216))) (node (node (node (lf 5301739527) (lf 128654538260526) (lf 5301739527) (lf 5301739527)) (lf 132503030833297) (lf 48934106587207) (lf 3293443)) (node (node (lf 963870386017198226) (lf 133055537627226) (lf 963870386017198226) (lf 963870386017198226)) (lf 1414163272303001642) (lf 1769680) (lf 3162439)) (node (lf 2214846481) (lf 113812943986823) (lf 1630361895557480490) (lf 3375481)) (node (lf 58827026571307) (lf 114363102478534) (lf 68727597867093) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 14630469662) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 16174948557) (lf 1990871)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 48934106603545) (lf 3490079)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 4094074909) (lf 1908965) (lf 3359067)) (node (lf 1417379) (lf 15638077641) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 13825761358) (lf 84122371432583) (lf 84122371432583)) (lf 3288719403) (lf 102158438020455122562727954) (lf 2072701)) (node (node (lf 86321931657363) (lf 16107044931) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 14564270233) (lf 3522863)) (node (lf 120409073868939) (lf 175925887369248) (lf 15503777959) (lf 3342697)) (node (lf 56628540137479) (lf 129207314784459) (lf 132507057660081) (lf 128652524994576))) (node (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (lf 7583703087) (lf 6241853525) (lf 8658067577)) (node (node (lf 47832446984211) (lf 15369683030) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 68725718605909) (lf 3350935)) (node (lf 52229017165847) (lf 1876181) (lf 136905372803241) (lf 3482023)) (node (lf 7046832169) (lf 14027432139) (lf 16443662547) (lf 10201374744))) (node (node (node (lf 3154370571) (lf 138550143057966) (lf 3154370571) (lf 3154370571)) (lf 1080961229026295952) (lf 52232641470487) (lf 3449251)) (node (node (lf 48930482233367) (lf 15436914790) (lf 48930482233367) (lf 48930482233367)) (lf 103916399648939) (lf 14497218720) (lf 3359055)) (node (lf 88521223381137) (lf 127007486173319) (lf 129758144512170) (lf 3473785)) (node (lf 58827026554891) (lf 13960339654) (lf 112434676557187076642734132) (lf 10469810204)))) (node (node (node (node (lf 188423) (lf 15704342558) (lf 188423) (lf 188423)) (lf 7315234829) (lf 14027399313) (lf 1761463)) (node (node (lf 5570224147) (lf 126456320278586) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 66526426767385) (lf 3260709)) (node (node (lf 50029859659787) (lf 133057014022256) (lf 50029859659787) (lf 50029859659787)) (lf 8389107741) (lf 57731273482279) (lf 3514795)) (node (lf 1876137) (lf 1663051) (lf 9298240007368016167116) (lf 9663963152))) (node (node (node (lf 900812294115631238) (lf 14631067738) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 120410819158163) (lf 14020102025498824900668)) (node (node (lf 117110136348821) (lf 117661569302606) (lf 117110136348821) (lf 117110136348821)) (lf 30239992635415) (lf 52233044189267) (lf 3359031)) (node (lf 1286173) (lf 175930450772000) (lf 62129454243913) (lf 3457387)) (node (lf 127005338443943) (lf 129207314768011) (lf 132506990543024) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 102266258800686) (lf 95118293082253) (lf 95118293082253)) (lf 7583703081) (lf 16443416787) (lf 1056889)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280857) (lf 68725718605853) (lf 3473729)) (node (lf 6375596055) (lf 56630687899719) (lf 9150634525732254580904) (lf 3424627)) (node (lf 12416589993) (lf 14027432077) (lf 16309313747) (lf 131951596797976))) (node (node (node (lf 5301854215) (lf 117659958689846) (lf 5301854215) (lf 5301854215)) (lf 63225610018867) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 101715631349911) (lf 16108003440) (lf 101715631349911) (lf 101715631349911)) (lf 103366643826858) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 88521156264080) (lf 1035945575462789254) (lf 68727060930667) (lf 3375485)) (node (lf 90068884532266470469812234) (lf 62127843434569) (lf 134706483601589) (lf 131951865233436)))) (node (node (node (node (lf 4764917767) (lf 16912449566) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 1728595) (lf 13872528070710125199448)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 4094074901) (lf 119311441764505) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 138554706460786) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 103916399599773) (lf 1612345848116068390) (lf 3359079)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 221195) (lf 15436374118) (lf 221195) (lf 221195)) (lf 11812593834) (lf 981902380739747986) (lf 16980541676)) (node (node (lf 47830433718291) (lf 126457662455886) (lf 47830433718291) (lf 47830433718291)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3506487)) (node (lf 103914386186389) (lf 680003) (lf 66528037642313) (lf 3244397)) (node (lf 127005875364007) (lf 1053962173398212746) (lf 64329148555347) (lf 10939990040))) (node (node (node (lf 918828892453707914) (lf 119858445107246) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849709) (lf 16443416725) (lf 3195139)) (node (node (lf 100615582834823) (lf 15369715802) (lf 100615582834823) (lf 100615582834823)) (lf 1531963) (lf 6376054863) (lf 3195205)) (node (lf 18144022470673) (lf 56630687883271) (lf 58830516477995) (lf 3277173)) (node (lf 15637749897) (lf 44535523139655) (lf 2007157) (lf 10469228572))) (node (node (node (lf 1187857) (lf 126456051843126) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 14564384967) (lf 3490073)) (node (node (lf 7969822186296669536392) (lf 16644874360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816283967642) (lf 1053968771944571042) (lf 3359063)) (node (lf 811043) (lf 5973352521) (lf 68727060930637) (lf 3506557)) (node (lf 102816082649227) (lf 132505178595533) (lf 9298276040563618513108) (lf 286750))))) (node (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 16174948559) (lf 2040023)) (node (node (lf 936836693155217544) (lf 138550679928886) (lf 936836693155217544) (lf 936836693155217544)) (lf 102816485367955) (lf 972895731106496662) (lf 3359007)) (node (node (lf 50029859676187) (lf 133056342933606) (lf 50029859676187) (lf 50029859676187)) (lf 8389107771) (lf 893029) (lf 3539287)) (node (lf 368681) (lf 15638012103) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 13355901063) (lf 12482723875) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 63227757748243) (lf 16712016089)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 12685090997) (lf 16711885013) (lf 3359023)) (node (lf 120407060603019) (lf 851282596235411612) (lf 15504007367) (lf 3539303)) (node (lf 30239724199943) (lf 120410416455883) (lf 13577380161131920359472) (lf 9664503824))) (node (node (node (lf 5033517067) (lf 16241279011) (lf 5033517067) (lf 5033517067)) (lf 3288719401) (lf 5973385299) (lf 139104597409980)) (node (node (lf 47832447000599) (lf 138552290541646) (lf 47832447000599) (lf 47832447000599)) (lf 12282290327) (lf 14698561690) (lf 3473723)) (node (lf 18144022454295) (lf 1876169) (lf 132506789404873) (lf 3408241)) (node (lf 3288670247) (lf 6241787981) (lf 1666395641519685682) (lf 113259898847256))) (node (node (node (lf 3154370577) (lf 131953073193006) (lf 3154370577) (lf 3154370577)) (lf 132503030800529) (lf 52232775721031) (lf 3326211)) (node (node (lf 963870386017198214) (lf 136354072559706) (lf 963870386017198214) (lf 963870386017198214)) (lf 1414163272303001626) (lf 14497218720) (lf 3211591)) (node (lf 2214830105) (lf 127007083520135) (lf 130307900334283) (lf 3408249)) (node (lf 58827831877675) (lf 114363102478534) (lf 68727597867061) (lf 113260167282716)))) (node (node (node (node (lf 89070240874630) (lf 827422) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 14027432081) (lf 1990839)) (node (node (lf 1812111379) (lf 119859250413626) (lf 1812111379) (lf 1812111379)) (lf 133603213598867) (lf 66526426882121) (lf 3522847)) (node (node (lf 32437673615379) (lf 133056611369066) (lf 32437673615379) (lf 32437673615379)) (lf 8389107765) (lf 1941733) (lf 3391835)) (node (lf 1482915) (lf 15638143177) (lf 139104396091597) (lf 83572547584016))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 120410953392339) (lf 68727329366109)) (node (node (lf 117108257235091) (lf 16241279043) (lf 117108257235091) (lf 117108257235091)) (lf 16443154581) (lf 16711884953) (lf 3211569)) (node (lf 837755303000948874) (lf 175930450870320) (lf 1044962122311188646) (lf 3359083)) (node (lf 88859811084653856798556166) (lf 129207314800843) (lf 132506789224625) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 7852466261) (lf 8658067569)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 101717107875993) (lf 51133398294557) (lf 3375425)) (node (lf 2080595991) (lf 125358554317000) (lf 132506789159081) (lf 3539313)) (node (lf 11879653543) (lf 15906480331) (lf 16443662515) (lf 15369175064))) (node (node (node (lf 5301854219) (lf 102266795671606) (lf 5301854219) (lf 5301854219)) (lf 1080961228892078224) (lf 47834326425623) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 15704342629) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103916399648923) (lf 14497218720) (lf 3440975)) (node (lf 10805813401) (lf 1035945575865450695) (lf 129758144315562) (lf 3539321)) (node (lf 58827831861259) (lf 13893189830) (lf 139104933028083) (lf 15369207836)))) (node (node (node (node (lf 319495) (lf 16107044894) (lf 319495) (lf 319495)) (lf 11879686315) (lf 132505178546321) (lf 1117025763931635894)) (node (node (lf 3422773267) (lf 128655343566906) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 12691760790363645214744) (lf 3309861)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 95509714816837451367415836) (lf 57731273252903) (lf 3162467)) (node (lf 1482925) (lf 50033081294923) (lf 8855504637150434525356) (lf 10939924496))) (node (node (node (lf 900812294652502150) (lf 1876003) (lf 900812294652502150) (lf 900812294652502150)) (lf 96768768688294) (lf 133605361377491) (lf 14020102025498824769596)) (node (node (lf 1237015) (lf 119860592590926) (lf 1237015) (lf 1237015)) (lf 170427993702438) (lf 50033349713947) (lf 3408183)) (node (lf 85837127663781805736280076) (lf 1441222253529661472) (lf 62129454243881) (lf 3506539)) (node (lf 100616656707719) (lf 981897982156300426) (lf 132506722107568) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 11677491246) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 14295916693) (lf 1056881)) (node (node (lf 84023517438318590189256710) (lf 136353804124246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614182553) (lf 6376087639) (lf 3522881)) (node (lf 10551960966121102983190) (lf 56630687948871) (lf 9150666052578913616040) (lf 3473779)) (node (lf 11879653513) (lf 15906480269) (lf 16309313715) (lf 133051108442136))) (node (node (node (lf 5301985287) (lf 119858981978166) (lf 5301985287) (lf 5301985287)) (lf 63225878454323) (lf 12617996332616565440534) (lf 3244303)) (node (node (lf 119309428072601) (lf 16241279077) (lf 119309428072601) (lf 119309428072601)) (lf 103366643826842) (lf 106994141352965631956762658) (lf 3162451)) (node (lf 319523) (lf 1646665) (lf 62129722712141) (lf 3391869)) (node (lf 102816082665643) (lf 62127843434513) (lf 139104933028053) (lf 133051376877596)))) (node (node (node (node (lf 10134560903) (lf 11677319203) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 63227757764691) (lf 1693423836756607080)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 12416622771) (lf 14564384969) (lf 3309863)) (node (node (lf 85232590957988797898440714) (lf 138555109113976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 139100906021037) (lf 1612345298024710182) (lf 3408231)) (node (lf 1368103) (lf 50033081278475) (lf 62129722695729) (lf 9664225296))) (node (node (node (lf 352267) (lf 15704342563) (lf 352267) (lf 352267)) (lf 11812593830) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 17044108140551) (lf 128656685744206) (lf 17044108140551) (lf 17044108140551)) (lf 12416639143) (lf 12765570287405265141786) (lf 3522871)) (node (lf 720662262378037388) (lf 811075) (lf 66528037642281) (lf 3309933)) (node (lf 127005338427527) (lf 1679437) (lf 64329148424243) (lf 95667712540696))) (node (node (node (lf 2080514059) (lf 11677769774) (lf 2080514059) (lf 2080514059)) (lf 97318524493969) (lf 1098997070630109332) (lf 3227907)) (node (node (lf 118207768879239) (lf 126458467762266) (lf 118207768879239) (lf 118207768879239)) (lf 33539064487979) (lf 6376054815) (lf 3227973)) (node (lf 2214846493) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 3309941)) (node (lf 8560118009301034123400) (lf 5302214727) (lf 68727597867123) (lf 10469269532))) (node (node (node (lf 114908697043081) (lf 128655075131446) (lf 114908697043081) (lf 114908697043081)) (lf 63225610002451) (lf 14430134471) (lf 3522841)) (node (node (lf 7969822190145161576584) (lf 16912449637) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 1089997568963535010) (lf 3408215)) (node (lf 1368227) (lf 7047094345) (lf 68727060930605) (lf 3539325)) (node (lf 129205167055019) (lf 114912858316945) (lf 9298276040563618513076) (lf 1335326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248612b824d0f31 0x248e19c833f0a31 0xfaa492c38b069d 0xe0c1f5492787e2) (w 0x24842d3492987de 0x24b603387aa9257 0x1a1a497c7830e39 0x24c636786878f06)) (q (w 0x1dac354493382ae 0x24de3c186ce926b 0xfaa49cc11702ad 0x19cc36b493b87fe) (w 0x24f63b587688daf 0xcd430f893f8da6 0x250e3b587489283 0x95c19a49458ed2))) (q (q (w 0x25261c683ec928f 0x1a9a252c4a5069d 0x14cc30e494b8f06 0x19d43c0864a929b) (w 0x25463c18764929f 0x1d924a9c7830f01 0x253428c8955925e 0x1e0c36049578a66)) (q (w 0x1b84389869692b3 0x1c8a4adc3410312 0x257e28f895d8cde 0x192c4a9c9530ec9) (w 0x187a4b1c94d12c3 0x24dc35349658eca 0x259e4a886b48d4f 0x24924b4c3af0985)))) (q (q (q (w 0x25ae1f68925879a 0x1d124b6c3cd07d9 0x25c63c0896f8f06 0xd3a4b9c64b0b4e) (w 0x1a3a1ffc3ff080a 0x7fc12044058ce6 0x25de0d4823292eb 0xcd24bcc1e105f1)) (q (w 0x1e2c325497b849a 0x192c339878c92fb 0x1fd2347c68f12ff 0xd441f64981860a) (w 0xcc418287ea9307 0x25ae4b583ee930b 0x24aa4c3c3b107dd 0xa3c007492b8a66))) (q (q (w 0x10241f649898306 0xe1c29285549317 0x263e183832e931b 0x26462d0896f0e39) (w 0x264e31189450b45 0x265632685750a66 0x18fa4cbc25d0479 0x1b3a4ccc2190436)) (q (w 0x16142d8499b92b2 0x13ac2298924933b 0x267e26484c709d2 0x15aa4d0c7630dbd) (w 0xc8417b49a38b0a 0x269e418800e934b 0x1bc24d4c2cf01f1 0x104c27646f18e9a))))) (q (q (q (q (w 0x26b638a86f29357 0x1b424d7c66d0d71 0x20324d8c7770ef2 0x49c00749b389ae) (w 0x1e0c38649b58246 0x1b0e3bc86c2936f 0x26d444749b98d12 0x20d400749b59052)) (q (w 0x4a40908125106b 0x26dc3ba49b5936a 0x26f6428800e9377 0x192a414c829001d) (w 0xfec27549bf8f0e 0x12b4254834f1383 0x25fc35f49c389d2 0x27161d384c892ff))) (q (q (w 0x22da24ec49d0949 0x22d2252c8dd1386 0x19bc35549c79386 0x27261fd834e8d57) (w 0x272e40e84df11b1 0x273640484df1169 0x273427084dd1015 0xd3c41c800e939b)) (q (w 0x273e3c186b49073 0x1b3a4e8c93f0c41 0x275615d89d3939e 0xd0438487730db9) (w 0x1af2384c4970dbb 0x1a3415d89d78ce2 0x143c288863c93b3 0x27763b5870093b7)))) (q (q (q (w 0x278623a89df8d16 0x1d944f1c7830df9 0x279e310847513cb 0x3a4f4c9af0d15) (w 0x1d343c44825904a 0x1ab633986ac93d7 0x11d44f6c9dd0ddd 0x27c63bc877693df)) (q (w 0x1bf2338c6710d19 0x198c358468d926e 0x672331c6950506 0xd02358c8cd1062) (w 0x144431f48318db6 0x21440ce49f38a1e 0x19a434c48519202 0x28c26346698312))) (q (q (w 0x27d60ff82388d33 0x1ada4fbc1ff0add 0x1de438749f98d86 0x206a4fec6ff13f7) (w 0x151448c49ff8caa 0xda41f64a019216 0x281632a88d69407 0x281e4698545119d)) (q (w 0x1474504c95d0e05 0x28364ea832c9417 0x216a49ac9350d71 0x2332507c80109be) (w 0x2002508c81109be 0x202a509c85909c2 0x136c46449b39366 0x130a4d9c9b309be)))))) (q (q (q (q (q (w 0x6f41204a158762 0x286621188de942f 0xc143fd4a1b920e 0x24dc3c04a1d860e) (w 0xc5449bc64b0666 0x225418287f0943f 0x1fdc182889a9443 0x1f8418a886c9447)) (q (w 0x206c26d88e6944b 0x28a6299851c944f 0x28ae40d84e11189 0x28b640d84df11ad) (w 0x3a517c821001d 0x13cc40a482d905a 0x8f2519c8191463 0x5fc0e04a3583fa))) (q (q (w 0x16cc1c685548383 0x1c543c54a378b6a 0xe2c1c785b68f17 0x28ee337874a9473) (w 0x1d9451ec7830e5d 0x16844a28622947f 0x290e1b683ec9483 0x1b0633a86c105d1)) (q (w 0x16c2522c24b0669 0x90c11f4a4787c6 0x292e3b587549493 0x25bc3974a4d8d8a) (w 0x1584527c5a312df 0x294e3c1875094a3 0xb6a52ac36b07d9 0x9a216dc191032e)))) (q (q (q (w 0x26c41984a5783aa 0x6a446f4a598c6e 0x294c3a24a5b90ee 0x1d4c3bc86b694bb) (w 0x29863b2862294bf 0x2452531c96f0ac5 0x1e8a532c8d30c1a 0x1662533c7b10c1a)) (q (w 0x183448345998a1e 0x182c46a4a698c22 0x2902534ca69119e 0x290632485750a66) (w 0x29ae14f82a705ed 0x8f2536c9f10ecd 0x266c1734a6f83ee 0xc1c13e8a718662))) (q (q (w 0xbf410c820694e7 0x1dc432c4a7585ee 0x624000869114ef 0x29ee0f281ed14f3) (w 0x206a53ec5e10c41 0x1de43a94a7f8bbe 0x171452f82b89503 0x188423482b894bf)) (q (w 0x19d433587650d6e 0x11a632487510ea6 0x118c15c89670c41 0x192423485c708da) (w 0x1d4c3bc871e88d3 0x242430888d688db 0x181430388ce8cd7 0x29fc40e466b8cd6))))) (q (q (q (q (w 0x180c30388d48ea3 0x246c30688d68ea7 0x183c46a49678ea6 0x220a541c87514ff) (w 0x2a0e54186150c1a 0x196632d86590001 0xdd232dc27d14d1 0x1cbc2b14a858706)) (q (w 0x2a1e4f887468e5f 0xfb2397c6750e5d 0x177c2344a89804e 0x177c2e34a8b84fa) (w 0xb944fc82bc951b 0xfbc54283ea951f 0x2a4610b8208950b 0x8fa523ca470a5d))) (q (q (w 0x902548c2411522 0x2a44549c17f0302 0x2a564cd82e89523 0x2a5e32483070662) (w 0xfba54cc2430669 0x100c1a74a9b874e 0x2a7e13e82ea953b 0x18da339c6730d91)) (q (w 0x181c46246c98bbe 0x147a551c8b51543 0x142c27f4aa58352 0xc1c31a4aa7830a) (w 0x13c02885709553 0x2ab61d783ee9557 0x15b2557c5330c45 0x19bc36a4ab18b0a)))) (q (q (q (w 0x2ad62ee863c9567 0x2ade0cf81e10481 0x8f255cc029047d 0x2acc3a54abb83fe) (w 0x169455ec3351567 0x2b0617f8640957f 0x1b3c19a4ac38bba 0x2b1e4fc82b6958b)) (q (w 0x1722564c5850c79 0x180c27f4acb84fa 0x184c27f4acd8c0a 0x11643004acf8c1e) (w 0x2b4e4e982b895a3 0x127624e80db090d 0x170c55ac5731569 0x2b5e2ee864095ab))) (q (q (w 0x285256cc12b098d 0x2b6e1d883ef08fe 0x1cd24fcc9f905c9 0x1b1e36387358e9a) (w 0x2b7632182ad0c79 0x2b7e10d82210479 0x864570c21d0479 0x2b9656f864315c7)) (q (w 0x902573c1cf0479 0x9f41734ae9809e 0x3c5498a2e95d7 0x158c36382e89527) (w 0x1de439846c783d6 0x15cc2ee863e8e63 0x2bbe22a843e95db 0x8fa578c40307d9))))))) (q (q (q (q (q (q (w 0x13cc4b34af384be 0x15cc3214af58cd6 0x1cca57cc2ff15ef 0x170c2b287550ed6) (w 0x2bee33982e48eab 0x1bda57ec5470b61 0x10ac36d86f78ee2 0x177c4634aff8682)) (q (w 0x2c0e20384e49603 0x29d617e818114e9 0x1eba4a3c649128d 0x188a582c8670496) (w 0x9345824b078926 0x24845824b098452 0x2c2e3248aae960b 0x1692586c5750c71))) (q (q (w 0x1dac3904b0f8aea 0x2c4e1b483ee9623 0x1bb631089510dd9 0x2aea4a8c19704dd) (w 0x156c2d14b158486 0x15522adc2330a36 0x2c5e2d885b503b2 0xd3a58cc459069d)) (q (w 0xc9a58dc49b093e 0x24d41194b1d843a 0x2c7e255834e926b 0x1882590cb1b090d) (w 0x6441354b238926 0x2b542af426b84da 0x2b564e7874484db 0x156a592c05107d5)))) (q (q (q (w 0x19bc3a286a90e46 0x1ae435d86750cda 0x192429982bb0d6a 0x187a2adc24f0352) (w 0x1cd42b1466d8bba 0x1ae61c283ec8cdf 0xf924e4c4011391 0x1ef40074b27880e)) (q (w 0x2ca63a285a48f7b 0xd040008a770db5 0x9cc13d8a7894ef 0x62e0c5800e9657) (w 0xbf2596c413069d 0xe2c2744b2f851a 0x116431e4b3189d6 0x2cd622984c29667))) (q (q (w 0x2cde42c84dd10b5 0x9f448381a910d1 0x19d435a82b90576 0x19d632483350d9e) (w 0x1ad642d84d710b9 0xf9227ec50b09f9 0x274c19a4b39875e 0x19c3cd4b3b8572)) (q (w 0x62259fc853167b 0xbbc09746638cc6 0x30c0ab4b41814a 0x14ac5534b4389be) (w 0x192c4a986208a57 0x1e125a2c5df12a7 0x192c25c8b4793f6 0x183430884fe9693))))) (q (q (q (q (w 0xe5c1cf8a7689ff 0xe7e112863c872f 0x131c26180510771 0x194418a83309697) (w 0xa942e98600969b 0x19544e88330969f 0x13a40b8841a96a3 0x2d4e1a4834509ca)) (q (w 0xb8e2b282e30b91 0x1bd25aac5750abd 0xfe61fc83411342 0x1bd625684a9069d) (w 0x268612185310b6d 0x2c7a5abc3350c46 0x10345964b1f894e 0xe7408384bc965b))) (q (q (w 0xa9415682f496b3 0x2d76082815696b7 0xfaa573cae70481 0x162c2b54b5f872a) (w 0x2d8e0ac833096c3 0x1c124bfc97f0571 0x1f824ebc2b913ae 0x1a3c0ab4b658166)) (q (w 0x2da64f482b896cf 0x16144364b6b82ae 0x2db6329864d10ce 0x34c4f0c9e102ad) (w 0xbfc0a187e096df 0x2dc6319863509aa 0x1e2e325878b0e09 0x1a3c49c4b7388ea)))) (q (q (q (w 0x2dde3c2864a96eb 0x18cc3bbc7770ef2 0x1b8e371834096f3 0x2dca5bdc2270289) (w 0x2dfe4008b7d81a6 0x146432589eb0e45 0x1392391c8670a66 0x255431149eb87e2)) (q (w 0x218c43385330a32 0x2e064d8863892ab 0x14625c1c40707d5 0x1c543be49919322) (w 0x166c10d85708efb 0x2e161a485f10b96 0x13b25c3c7150e09 0xfc41fb879902e6))) (q (q (w 0x1e0c3a285a11713 0x122429985190e3a 0x13545b2845e8e3b 0xa44004820496cb) (w 0x166c32082a105da 0x2e2e2ed85710436 0x20845c584f112a9 0x2dfa4aac34910c2)) (q (w 0x2e3e26c8b8d86ae 0x2e463cc80691001 0x21642748b9382e6 0x2e2c278871c972b) (w 0x15cc430882110ce 0x19cc3c6471d8692 0x2e6632582eb172f 0x25345cdc9450b41)))))) (q (q (q (q (q (w 0x218c4338533173b 0x1bcc3be8b70973f 0xd5c1f08aab009a 0x2e7c2038859076e) (w 0xd242b984e507e2 0x216c2b3839510c6 0x1ad442e860310d6 0x117422c85dd0c1a)) (q (w 0x2e02379c5f110da 0x1f845128b4d09aa 0x1efc274816f02b2 0x17c443686f30926) (w 0x183442d857308b2 0x1bce42e860310d6 0x25fa35fc6d90d7d 0x101c1f6477d818e))) (q (q (w 0x2e061f885a096e3 0x12242498b950f7d 0x2e425bfcb7f173f 0xd444c84ba18832) (w 0x14cc1f583f107de 0x124c06389e69323 0x21641ab8b950f7e 0x1bcc35a8b851606)) (q (w 0x183c429886310c2 0x180c435860d10b6 0x27ba379c4590bba 0x1efc1f08493018e) (w 0xd5c2728b9507e2 0xe541d78859166e 0x218c22c86f30986 0x183442d860f10a6)))) (q (q (q (w 0x2162379c60310d6 0x25541a8835707de 0x21ac42d860f10c6 0x255630686f30c06) (w 0x25545c18b8f10b1 0x216c307885310c6 0x1c724aac60d10ba 0x13c44c8885906ae)) (q (w 0x218441088671716 0x183c43183490ae6 0x255424987bf0de6 0x180c435860d10b6) (w 0x1c745c18b948e3b 0x255424484930f7e 0x1834301886b10b6 0x2004069897e8e3b))) (q (q (w 0x1e0c530482190a6 0x183c138882092ab 0x176c30686b510b6 0x1c76379871d0ace) (w 0x56427548218986 0x11d24f3c3f11323 0x214c40080d313ae 0x2cdc1ab8b9f04e2)) (q (w 0x159c1d785db10b2 0x21ac379871d1042 0x183c306860310b6 0xaf22b3c60b10c6) (w 0x180c43546f38d7e 0x13922b3c56716da 0xd5c5bf471d8942 0x21ac4f7c8591043))))) (q (q (q (q (w 0x214c42d86b507d6 0x183c30686030986 0x193c1e983cf10c6 0x162c436858710ce) (w 0x182c4308567069e 0x2dfe06981568acf 0x192a5c2c3d309c9 0x5cc3df497192e2)) (q (w 0x1c5c3b886da9717 0xfd42f284f90682 0x1c942d0894d0a32 0x1e0c38a87450eca) (w 0x14cc23886fd0e0a 0x14cc28c46db86ae 0x1c044a185a08dfb 0xd5c36d847107e6))) (q (q (w 0x1b7c1a046db8a66 0x2cdc5cf86da8dbf 0xf4c1f5886d10b2 0x207c42b83cf0b16) (w 0x218c2b9855910be 0x219c4358b6d10b6 0xcd40b989208db7 0x1db431184930f7e)) (q (w 0x16843a5874d0daa 0x13a4272815907e2 0x14cc36d834f08a6 0x15cc2dd886110ce) (w 0x182c4318567083a 0x21ac5b6860d10b6 0x289419846db8c06 0x1ad458189ee8e0b)))) (q (q (q (w 0x161c1a7843308a6 0x216c4358b6d0db6 0x1834301886310a6 0x21842b3860b0c1e) (w 0x1b6e2f7863c8acf 0x27243a5c3a907d5 0x193c36d886c8e9b 0x1d363a6834e9287)) (q (w 0xfa24f7c3ad0985 0x30c3df43e986a2 0x2db624484af08ea 0x192a1a0c6e10681) (w 0x59c19846e189b6 0x1e263c4864a971f 0x2e8e1d483fd07d5 0x146428f81c90a85))) (q (q (w 0x2e965d1834e8393 0x192a388c7150e21 0x34c15c4b97972e 0x2ea64b18866974f) (w 0x218a391c72310c5 0x1d144954ba99752 0x218c32587810f06 0x2eb62048bab90ce)) (q (w 0x1efc2498a2516a1 0xd245a9841b02e6 0x2ebe274815909ca 0xeda5d8c407162d) (w 0x2ece2b6856b00a6 0x1ad25dacb9705cd 0x17c431e4bb792d2 0x2eee326886d1773)))))))) (q (q (q (q (q (q (q (w 0x21ac307882110a5 0x183442d88590c06 0x454000482190c6 0xe5438984bd0cca) (w 0x1efc2b5871916ca 0x13c427c8425035a 0x11dc28e84890926 0x207c42b8b7d0e46)) (q (w 0x219c299855910be 0x1de438780d310c6 0x1dac39087010f0a 0x16a212c6e10f0e) (w 0x2cc0b7813f0812 0x15bc1f581fb0406 0x41c1ca88550fc2 0x12ec25c8103022e))) (q (q (w 0x124c23287bf16ca 0x188c1a4885b0912 0x1de43b2870f084a 0x1b843c087850f06) (w 0x219c299885b10a6 0x25543c0442590c6 0x2d1c25d46e18c96 0x109440047018c96)) (q (w 0x21b4306860f0b76 0x21ac41085670c7a 0x25a442e8bb10c06 0x180c2b388611042) (w 0x1c3e29885b2884b 0x1c865cf8b8d10c5 0x2c5a391c85910a6 0x1d343914781965a)))) (q (q (q (w 0x21ac306885b0c1e 0x109643084250c06 0x24aa391cbb7166d 0x219c43187858812) (w 0xd5c1f0478787e2 0x1d243c388591043 0x187c3b4876b0dde 0x177422c84e507e2)) (q (w 0x1bbe43188670a66 0x13ac2728b930961 0x1d341e6876990b2 0x216c43086ef069e) (w 0x15ac1ca860310d6 0x183439184250b96 0x1bb41f046ef8ace 0x101c42c8357173e))) (q (q (w 0x21843778b1707e2 0x180c435885b10c6 0x172c2b583950bba 0x159c3068723084a) (w 0x2eec3c08866884b 0x180c43584250ca6 0x812212c56710c2 0x16c2376c2ed0432)) (q (w 0x182c21246ef8a8a 0x1dd45128636884b 0x41c25d870d0f06 0x1c3643687e109b2) (w 0x1c8e4a1865310d5 0x13f23b5c3f10f09 0x60c14a44fd830a 0x17f628885fc852b))))) (q (q (q (q (w 0x1402300c5110c01 0x60c1494501830a 0x8160c082048527 0x81a104c1810411) (w 0x5fc0e142078302 0x1e06286898c8387 0xa422ffc5110bfd 0x143c2cb42918306)) (q (w 0x154628685508b2f 0x155a2a9c50d0aa5 0x143c2cd45578a1a 0x165628785948b37) (w 0x2b422aac50d0aa9 0x61456647838a22 0x1e1e0c28ace8f0b 0x13fa4a1c511169d))) (q (q (w 0x60c37644ff830a 0x7ce0bc81f28ddb 0x15024a6c6531299 0x14242f545418a0a) (w 0xe9619d83a48bd7 0x150a0fac17903e9 0x14242f645438a0a 0x17a628485e88bdb)) (q (w 0x160a141c17b0505 0x141c2c045838a0e 0x10b619e842c8b03 0x7c2215c33d0855) (w 0x5dc0d741f182f2 0xd8619c8360835f 0x13da1afc33906bd 0x5f427a44f782fa)))) (q (q (q (w 0x13e60be84f889eb 0x255a49cc4db1271 0x5e453d49558ca6 0xe5e19d839692af) (w 0x2db24c6c651143d 0x19940004a1f89be 0x199e33380008ccb 0x232ec65d0001)) (q (w 0x1984000465f8cbe 0x198634881888003 0x622348c6930311 0x1a5c0c446938d2a) (w 0x192e3c6864a8313 0x19f2342c7790d09 0x1b6433f467d8e2a 0x1a563b887168cff))) (q (q (w 0x1a6a34bc7710dc9 0x1dc4350469b8ee2 0x19763b9865c8d43 0x197a348c7730d21) (w 0x1d8c36f465f8ec6 0x63a180008db3 0x19e2349c7430d25 0x1c4c33246798e26)) (q (w 0xd0638983408ccb 0x3a333c6cd0ccd 0x63c007417f82fe 0x6160c2800e831f) (w 0x3a0c0c181001d 0x63400741838306 0x1b363ff800e831b 0x3a36fc83d001d)))))) (q (q (q (q (q (w 0x211400746e59092 0x1c56426800e8e27 0x3a38bc841001d 0x1c0ce400f8f2e) (w 0x2e005819c800f 0x13da006c00d0339 0xcfc27a419d867e 0x13de19f84f889eb)) (q (w 0x13d20cec5030339 0x140c27b44f58a06 0x13e6285850089ef 0x250a280c1d30f01) (w 0x19444c7474388aa 0x1dc626f8b7e8ec7 0x2df23b9c6531255 0x282428c477989be))) (q (q (w 0x10245818baa8f03 0x21ac5d983f10c9a 0x21b430185d509ca 0x114c22a86b50c7a) (w 0x21841a784330862 0xd02218c4250ace 0x11da2eac48f0916 0x27ec4ee84bf029e)) (q (w 0x1c823c6cb77137e 0x21b459b88590c9a 0x18f442d874d10d6 0x1734306860310a6) (w 0x218421883490c1e 0x109630584250ace 0x2164218c39d1041 0x15d431e886c8acf)))) (q (q (q (w 0x219429985a10ae6 0x101c2b34721884a 0x15542db479787e2 0x1ffe2cc82210322) (w 0x2eb45d74821962e 0x1ad43c486f10f2e 0x1934431885d10b6 0x20f627283f110da)) (q (w 0x60a420c94f12c9 0x219a422c00b000e 0xfc420688498e42 0x24ae1828330909b) (w 0x159e1f883fb0acd 0x2d224a1c9fb16ed 0x14ec4ad498f873a 0x13c10345398a72))) (q (q (w 0x240538a749413 0x2b364a786ce94f7 0x1692567c9710b49 0x19943594ad19566) (w 0x18844f284728d67 0x2d1e1d383ea93cb 0xf4c206872310cd 0xfc43cb88488e47)) (q (w 0x21ac42d842510ca 0x183435a885d0c06 0x11642f8883c8f2f 0x183421288650bba) (w 0x1df241ec60310d6 0x12a42ed87bf04e2 0x20f43cb84e508a6 0x253c3c487450de2))))) (q (q (q (q (w 0x183c429886309fa 0x1ad4430834f10b6 0x21ac32a84250c1a 0x248455e47978c06) (w 0xae241ec1590ee6 0x31c138874f0d7e 0x11643df85db0e42 0x219c41e84e90952)) (q (w 0x218c1f884070812 0x183c429842509fa 0x180c435860d10b6 0x2d5c43347218866) (w 0x1b4c3b286230a66 0x9c415c89af139e 0x11643df85db018e 0x13940ac84890952))) (q (q (w 0x13f4431872109d6 0x180c435860d10b6 0xd3c21984251696 0x183c429879710c2) (w 0x1c86301886b0caa 0x20043cbc1070ee1 0x564258816f0fc2 0x1bc42b384eb09ca)) (q (w 0x218c3258789080a 0x180c42d860f10a6 0x183435a87210692 0x1096212886510ba) (w 0x219c2b3c58f162d 0x1c8c326865310da 0x1c84301886b10c2 0x17344b8884c8d6b)))) (q (q (q (w 0xf341fd84c3166e 0x1c8e301886b0c1a 0x10943918b470ed1 0x180c39083490d6a) (w 0x12fa212c8630c1a 0x8842cc46b593fa 0x165a390c5b10b6e 0x18f43208723844a)) (q (w 0x20f649085a48ed3 0x19a2424c3f10812 0x2894199484d8626 0xd4c53b4b379242) (w 0x25c42d04b4986b2 0x2d3e26a8b5892e3 0x1e6449083f7157d 0x1c6a5acc15902e2))) (q (q (w 0x5c42754b658cce 0xcd25bec40f16db 0x1b3c1994b7f959a 0x2e4e49f8622971b) (w 0x90c2988b9f866a 0x28ba5d5c5b50b62 0x28be005800d000e 0x2b3a5d6cb0516fd)) (q (w 0x2c1449b4acf8aea 0x152410e8268975f 0x163c2d885b50c86 0xc1c09488549763) (w 0x2ede5a683310fc2 0x2edc5ddc1631001 0x2ef620e84c6976f 0x2f062398bbf8206))))))) (q (q (q (q (q (q (w 0x2d0a5e1c3cd0985 0x182c212468f8d1e 0x2f1649e861e884b 0x2d9a382c6d70e09) (w 0x26ec25d4bc78182 0x26c64d88b4c9377 0x1a3a4f2c0c713c9 0x2b341984bc9820e)) (q (w 0x4344dd86369797 0xdd41f649bb8616 0x2f3e1dd8bcd8006 0x30c239868d0669) (w 0x24843df88010926 0x1a360ac817102de 0x5cc4008bc90f7d 0x11c25e4c1590836))) (q (q (w 0x3441ef8397091e 0x25f45c38b670196 0x3465bb89fb097e 0x2daa5e8c4550c81) (w 0xc843204b6b84fa 0x15c410d859a97a7 0x26c431b4bd58ad6 0x5642ef84d5062a)) (q (w 0x18545e388529363 0xccc57c8848978f 0x24844a786cf0e8a 0x2f244d8886d0812) (w 0x564211868d0fc2 0x2be6212886910ce 0x2d4c2b986431449 0xcc43b585a105fe)))) (q (q (q (w 0x14cc4a786cf0e8a 0x2be442d861110c6 0x139427483f102b2 0x219c4358861069e) (w 0x196401e84be95f3 0x2f40628661072e 0x94412a853d10b2 0xcbc2d0884908e6)) (q (w 0x1d144fd8b870bc6 0x2ddc4be89530d9e 0x207c42b885f129e 0x214a05ec3f10846) (w 0x3164f28ba90c26 0x18f417f85730179 0x3142ef886d0c82 0x219c435844509d6))) (q (q (w 0x12a43df84590912 0x2be424d885b0846 0x10944348861069e 0x190417f8bca817b) (w 0x1f844d880c590da 0x108c05e81590d1a 0x2be424d845910b6 0x21ac430834f10ce)) (q (w 0x31205ec42510d2 0x1e640b580c5968a 0x11643df84eb0832 0xd3c27484890952) (w 0x1094434886b10c2 0x16145d94397817a 0xcc456186209363 0x1c1c4f186d70eca))))) (q (q (q (q (w 0x16041a0873e93c7 0x21645d084e495f3 0x2d9427a4ba19606 0x157c39a870296cb) (w 0xe741ab84f308e2 0x11640624bc98846 0xe5c0ac8ba10912 0x21ac430834f017a)) (q (w 0x2d5205ec42510d2 0x177c279894d147e 0x1efc0b98bac818b 0x2eda1cbc1590926) (w 0x2f1c3df4a3f959a 0x139420d81731002 0x20025e3c4e902b2 0xf8c59080b716ce))) (q (q (w 0x130c2638103178e 0x1394430834f085e 0x1c12590c4e902b2 0x1074239870713c6) (w 0x30c3478103098e 0x2d4c0b988010f7e 0x564430834f0836 0x1394590885b072e)) (q (w 0x5645d6439789d2 0x13a427283970812 0x2e8405e885d10d6 0xbfc5dd8bca872f) (w 0x131c51f886d0c82 0x28fe0b08b428e0b 0x21b42ef89d1176d 0x27462638b4b1592)))) (q (q (q (w 0x12a422c87050f7d 0x2f442e839708a6 0x200205ec861069e 0xada1cbc85d09b6) (w 0x67c429870584ea 0x1b8c29786130cd2 0x15dc298853d0a7e 0x21242d388630af2)) (q (w 0x1b544e78a3b0ed6 0x13e449089470d9e 0xf8c433879910ca 0x284c581840912d2) (w 0x207c42b885f0986 0x5644348397088a 0x1dae27283f109d2 0xe5c3b5842f141d))) (q (q (w 0x1dac24d8a0e8ed7 0x21841a78425017a 0x5c45c840bd90d6 0x2c8618383308ed7) (w 0x2e860ac894f0d9e 0x256a4ddc4d51375 0x169a2bfc57f0afa 0x129c274495b8486)) (q (w 0x21841a780bd175b 0x27740638476976f 0x2e5421189bf0f7e 0x218c429885b06ae) (w 0x216430286090c0e 0x21841a780bd094e 0x2eee212886910ba 0x2dfa5e3c5f70ed1)))))) (q (q (q (q (q (w 0x139443384091242 0x2f42538bbb1606 0x2edc0ac8861069e 0x2eee08184c6976f) (w 0x130a5ebc5f70c79 0x2f6e20e8bd9872a 0x27744d6847707c2 0x1efc06389bf12fa)) (q (w 0xfc442c8357172a 0x181443184a709ca 0x181c42d860910a6 0x2f761d78bd4972b) (w 0x2f7443285751091 0x219c316894f0e8a 0x2aac17882049093 0x165c1d784c90ae2))) (q (q (w 0x17dc320863d044a 0x2e54581884910da 0x129c5db84e50f0a 0x2126430834f017a) (w 0x169a5cac307126d 0x283a5dbc3351566 0x212605e88490c0e 0x2f7e08384d50975)) (q (w 0x2f860ac89210669 0x2f825f1c2ad0c85 0x1034433864b0dae 0x1c325f2c849081e) (w 0x1f8431685df09aa 0x27ec26784ba8e1b 0x3460838b7701a2 0x2f82267c2ad0c01)))) (q (q (q (w 0x2f942724be782e2 0x9c417b4be589d2 0x18725f5c10317d3 0x161c2d8853112c2) (w 0x12244a949618bbe 0x10944348bed8bbe 0x133c3214bef90d6 0x13ac1e984cf8c7a)) (q (w 0xd242128bef10da 0x28ba5f7cbe51092 0x13cc2af4a2f90c2 0x15cc2c28865073a) (w 0x2fce334874097e3 0x187a5facb33099d 0xe0c2d84bf78a7e 0xe342d94383870e))) (q (q (w 0x5423a4bf98b6a 0x543334bfb86b2 0x10b437d83e10082 0x2ff62388475012a) (w 0x13d25ffc3cf0771 0xeb42b54c018e32 0xf440434c038b0e 0xf2c1e1855e87a3)) (q (w 0x301e334872c980b 0x302609683b50991 0x81e17e831f040d 0xa4a2e5c5cb0ad9) (w 0xbf417c8c0b8542 0xe2c1c7899c981b 0x30461c785b0981f 0x10fa609c12505f1))))) (q (q (q (q (w 0x27bc60ac4c9014e 0x1efa60bc349075a 0x139424484ad13a2 0x27461a28861165a) (w 0x18d260ccb4510d5 0x1754334857d0612 0x13d413b87190e36 0xd5c23285c30b8e)) (q (w 0x1efc5c483e117ee 0x215c42f84890926 0x3064184c5df103e 0x292c49e89f1135a) (w 0x219c4df8b7712fa 0xf6c261839513a2 0x2f42ac886b10b6 0x15f65f684e488cb))) (q (q (w 0xd144358861165a 0x26b4184895293a3 0x25f4525893d13e2 0x274443389bf16ee) (w 0x10fc05384c9072a 0x2f41a285fd08ca 0x21a42ef885b182e 0xc262ac886b10da)) (q (w 0x10345f2848912c1 0x2fba232c84910d6 0x21ac23288670d1a 0x119642d885d0846) (w 0x1192346cb2d09d5 0x1f843b5886d1662 0x108c43685df1376 0xc24435885b10ba)))) (q (q (q (w 0x2e84346430990d2 0x2f2232c8610692 0x2f6434846513a2 0x2f443385751551) (w 0x27c443588690bbe 0x21b4184886516ee 0xc261c78720817b 0x2c8205ec0bd10a9)) (q (w 0x9543b1446582b2 0x1b5c2328b3092c3 0xcca232c4250c96 0x119443649bb82b2) (w 0x21aa05ec0bd10aa 0x212420684658afa 0x2744434485590d2 0x1c3242ac86d10aa))) (q (q (w 0x216c211886b0ed6 0xd5c0638b728e1b 0x182c307886310a6 0x2aa61ab847093a3) (w 0x122425689d10f7d 0x216c212841309ca 0x5bc512485590aa 0x274627584e50962)) (q (w 0x130c264812b087d 0x15d431a89d1079a 0x21a42ef8c1710ca 0x21241a4886b10da) (w 0x2fbc386880093a3 0x2f443689d110ba 0x21544338b7713e2 0x15f443640bd90d2))))))))) (q (q (q (q (q (q (q (q (w 0x1c360548a7a8afb 0x10544338be11661 0x21a432586d70afa 0x2f64358855017a) (w 0xcc43f0863116b1 0x1b5c4358953169a 0x15f624481590c96 0x15f4272841517c1)) (q (w 0x192c36b886d1662 0x2f4212885510ce 0x1f845128b8e817b 0x1f840b48b368afb) (w 0x15f45c548558f32 0x9440c4457d90aa 0x15fc12a832e90ab 0x18e431b85e70bca))) (q (q (w 0x15f65f3857c8c6f 0x2746346849b09d1 0x1394209840d1091 0x219c2be84e8944b) (w 0x192c36b8bed144a 0x1834435886d10d2 0x10742e340bd817a 0x133a53dc4c70afb)) (q (w 0x13ac42483d30692 0x303c4d54b379662 0x2cde59b80bc9357 0xcd41a085e310a9) (w 0x14fc29e8a7d12a6 0x207c42b885f14c2 0x26fc49e894f02b2 0x2156244864b0dae)))) (q (q (q (w 0x163c1e9886709ca 0x21ac43480bd099e 0x21241df8349166e 0x1e2451d883c94c3) (w 0x5644908abe907b 0x219c1f884151243 0x15cc59b8a2509ca 0x29841a280bd099e)) (q (w 0x2afe1dc84c894fb 0x2d2c21f8009014e 0x30c5e0868e96b3 0x2f40ac89e31002) (w 0x122453084ad0f7e 0x216c4358b3714fa 0x1f840688800895b 0x12b442e84230ed6))) (q (q (w 0x21a440f885f10b6 0x34659b815910d6 0x2cdc26785731241 0x289443383f1068a) (w 0x34424f84e5082a 0x1092068ca61017a 0xcc2256c0d11662 0x1b5c4a9868f9586)) (q (w 0x564435876b8c96 0x289424480bd095a 0x190c17f8bae90bf 0xfc420a883d0ae6) (w 0x34421280bd09ca 0x217c43384ad02b2 0x344244876a81a3 0x12b40ac80bd10d6))))) (q (q (q (q (w 0x346303885a817b 0xcca256c6050179 0x163c31e483d8486 0x10741ca826c90bf) (w 0x11da136c4c70992 0x15aa490c4270196 0x2eec3b849e38b0e 0x30542614a25883a)) (q (w 0x29f609184c694c3 0x72259bc3070665 0xeb45b04b738e56 0x163418f864296c3) (w 0x17e418d86409713 0xbe405282929717 0xe545304b8f85ea 0xd5c42483e1068a))) (q (q (w 0x26b4303885b182e 0xfc4256886312fa 0x12b642e80bd09ca 0x2e8633086a103e1) (w 0xd241e6860714c1 0x2ebe42e80bd09ca 0x2f864df8a4b0b85 0x21241a2860716b1)) (q (w 0x2f41ed84ad175e 0x2f040ab44ad90ba 0x13ac0ac88010186 0x129c2448a61124a) (w 0x2e1c33884af0f7e 0x216c42e886112fa 0x12b605e84ad0942 0x21225d7c5310a39)))) (q (q (q (w 0x20025e0c3450692 0x25f45c3847701a6 0x1824431885306ae 0x21a425684230c0a) (w 0x34605e80d1017a 0xb5c3df80c710a5 0x2cb44ce42d185a2 0x1efe2118aa8895b)) (q (w 0x55a554ca4b137d 0xf3c2614be58182 0x2fb62c8863e97cf 0x2f605e860301a1) (w 0x2982068c39507d1 0xfaa5f7cbdd0692 0x114c5304bf7875e 0x114c4b44c1592d2))) (q (q (w 0x306e1d38a609833 0x1aba60ec21b0409 0x17b212cc2590d22 0x1abe2e185c90536) (w 0xd3a60fc45512d1 0xd2460d4c21978e 0x308e5eb834e9837 0x133a5f7c3af17dd)) (q (w 0x278a612c34f0b16 0x95433449e38752 0x69428d4c2784a2 0x14841f64c298a76) (w 0x30b61a885189857 0x24ea617c38707c9 0xf3c2d8493b8752 0x30ce1e783ea9863)))))) (q (q (q (q (q (w 0x2a7261ac3a907c9 0x2ccc1a74a9d87fa 0x30e62c28c0f186f 0x24e261dc38512d5) (w 0xf3c3ff4c3d81a6 0x30fe61887208fff 0x1c823ffc7ff162d 0xfb2390c3ed070e)) (q (w 0xbbc2634c418816 0x17c421986410bb6 0xdfe1bf85189887 0x29f2622c36d07dd) (w 0x17fc22f4a7d883a 0x31260f78564988f 0x133a3accb870eb1 0xd3a625c3490b1e))) (q (q (w 0xf4c3914c4d87a6 0x165a391c6410c7a 0xd941f64c4f8692 0x314e211847298a3) (w 0x2ea262ac42308e1 0x1ae44244c578bbe 0x2d462ef8b5098b3 0x2ea262dc98905ed)) (q (w 0x12c42ef83691756 0x1094434848910d6 0xfb41c28849079e 0x21845e089c907d6) (w 0x287a5d4c0bd10b2 0x2ea4250885b0f16 0x2f044e483ed06a2 0x200443080bd10b2)))) (q (q (q (w 0x1394275815902de 0x2f442c8bc11392 0x11da50fc86d10c2 0x31525d4c4b913fa) (w 0x1e2e1f683510f16 0x2f442c8bc11875 0x315a5d5c42510c2 0x12841b4886b162e)) (q (w 0x2f442c8bc11392 0x2de262bc48910c2 0x177c1f68c570ae6 0x2724250849f10d6) (w 0x218405e88591782 0x1f84436885d09aa 0x1e2c42d47e1943e 0x272424487e10f17))) (q (q (w 0x218405e88591782 0x2f044e484e510ba 0x1f8605e885910c2 0x272450fcb47163d) (w 0x218405e88591782 0x21645e089c908ca 0x21b43f08861017a 0x21645e089c909ca)) (q (w 0x21a2232c861017a 0x272427284651756 0x2f442c88611782 0x1f862508a6088cb) (w 0x21845e089c90f15 0x122425080bd10b2 0xefc42a886a8f17 0x2f044e484eb1092))))) (q (q (q (q (w 0x219c05e885910c2 0x2f044e486b90f16 0x217443080bd10b2 0xbfc49b478b90d2) (w 0x56412186290c8e 0x163c27585b50b62 0x21845e089c9163e 0x215605e885908ca)) (q (w 0x21845e089c91405 0x87430086469407 0x12c40b98269032e 0x16c458b81d91406) (w 0x21242c784eb0b6a 0x11944308bc11392 0x1ae442a80bd10b2 0x21645e089c90f16))) (q (q (w 0x27242728861017a 0x218405e88591782 0x2f044e484e51756 0x119605e885910c2) (w 0x1e2e261847907cd 0x11942728b4718b1 0x21644308bc11392 0x194443640bd817a)) (q (w 0x162c31e4465817a 0x280e58f862910ab 0x219a5bcc6250c79 0x2f0605e8bab8cae) (w 0xd5c3df84f30f01 0x1514501886310ca 0x216c43485b10a62 0x2c7c25084250b1e)))) (q (q (q (w 0x139443084890956 0x21aa501c85910ba 0x2f45018c578caa 0x18f2501cbc108ca) (w 0x26b439b4c598b52 0x216c5f888650862 0x218c303863d1592 0xfc442c85f70c0a)) (q (w 0x10944348861165a 0x2f045018c570826 0x1cde05e885d08ca 0xaea42ec67305d1) (w 0x18a431e4a038d7e 0x219c5f8c58f0b62 0x218458f83fb0cae 0x315c2328737017a))) (q (q (w 0x2eaa62ec4e5017a 0x2f462e8bab880e 0x114c5a547378e6e 0x31762c78585069e) (w 0x2e4262fc0a9087d 0x16e410e8a2f04ce 0x17e4314865710ce 0x29841e786430c7a)) (q (w 0x2c7c25084a7084a 0x194443688610956 0x16e605e873710b2 0x21842128c5d17e9) (w 0x2f42dc8c569723 0x129c1e68a608b73 0x219a62ecb1f0942 0x31744358b910ca6))))))) (q (q (q (q (q (q (w 0x21b42dc838b084a 0x1cdc05e88610ca2 0x1cdc4308a1e8b73 0xfec58f486b8b72) (w 0x16e4430886b10db 0x13942dcc0bd18ae 0x184332875e90d7 0xae403286af04fe)) (q (w 0x1c1c37f86bf1502 0x214c51782d108ee 0xd5c279841d054e 0x21945a5862b0c12) (w 0x16442d4886910c6 0x18143208ac910b6 0x181c6118799084a 0x106420984450bee))) (q (q (w 0x18b45e08b2d081a 0x215c430861908ca 0x21642dc8737103e 0x18605e8c5710d6) (w 0x16e40308bab09c9 0x17942bf4061817a 0x180c14940658bce 0xb460fe82f8817b)) (q (w 0x1d8a212c1ff05f9 0xc544434465959a 0x1abe2ba8a508b73 0xba439bc1e10479) (w 0x14f429f857e8ebf 0x207e5598b0e8f33 0x199a429c07910e5 0xcc242cc10f0226)))) (q (q (q (w 0x91c3304861861e 0x91c0c44863848a 0xa8417e4865848a 0xc145c6486b85f2) (w 0x2c4124a1f929e 0x28be003887b001a 0x21ca528c3210c85 0x15a411e4b8d80d2)) (q (w 0x2eae131823c9723 0x8fa5e0c1ff05f1 0x10f262bc5230b5e 0x70c1204c5d88a6) (w 0xa843204c6195ce 0x3196014824098c7 0x3052295c5bb0a55 0x29c2614c67875e))) (q (q (w 0xeec1f54c698992 0x31b6131823e98d7 0x185a637c453098d 0xeea638c4fd0bb6) (w 0x31ce1f683ef079a 0x1ad621186b50f7d 0x27f625f89fd08e1 0x15c42b683cf076d)) (q (w 0x28be43d8a2e876f 0xbda63ac40909d5 0x14cc5cf428f851e 0x74c0e14b9f849a) (w 0xbe405282f498ef 0x31ee10e85b498f3 0x4fc0a0822300b5 0x173422a86008447))))) (q (q (q (q (w 0x31f60cf82408b9b 0x31fe0cf82430475 0x32063988a8104d9 0x1ffa641c3150fb9) (w 0x9f42e243098612 0x297652e85a0990b 0x170a643c40307c9 0xa94149446d88da)) (q (w 0x15944b785a69913 0x323610d823c9917 0x323e0c8825d146d 0x168c28d822b0ac1) (w 0x192451d895d0e6a 0x324e4ea83349923 0x822050c0a10305 0x2a4463081c30322))) (q (q (w 0xcc264acc61009e 0x83453c49d593aa 0x32660fe8c0c992f 0x2cda59dc6491675) (w 0x2a4240fc257103e 0x19244ea4c9b8376 0x6040bf824093ab 0x2b1e56382e6993b)) (q (w 0x30762b88c1d0ad5 0x172264fc3af0ae1 0x68c53c4ca1883a 0x13cc2e141a38356) (w 0x328e52685c68357 0x171a350c6a10cc1 0x1ab41194ca59502 0x32a613e82b6994f)))) (q (q (q (w 0x29e2353c6a70465 0x23d2655c33f0a06 0x32b6286850f0b62 0x32be36789cf056d) (w 0xbda658c2250b35 0x29b431a4207840e 0x2bc61b28af094db 0x131a659c4030e41)) (q (w 0x164c3214bd197a2 0x13a443684ea996b 0xc1d98a84996f 0x2c1e3248b069973) (w 0x32ee3a786d7128d 0x2c2a65ec38506e9 0x19242498335127e 0x330627985c4997f))) (q (q (w 0x15c22a5c54b0b61 0x1e4a661c56d079e 0x1e82662c06b00f2 0x331e662880900ce) (w 0x169a664ca1300c1 0x34c2394ccb87ee 0x202408287e6999b 0x16242b64ccf9116)) (q (w 0x334e32b891899a3 0xbe266ac64f0b41 0x32c6661856d1962 0xc1c57dcafb0c95) (w 0x7c433286a499af 0x2c00386e499b3 0x60411c46e591f2 0x1c0bf800b000e)))))) (q (q (q (q (q (w 0x1c4144cdb8016 0x8f2414c8930016 0x344144cdd85e2 0x336e0068cda9053) (w 0x2044003800b0d99 0x187a66fc811001a 0xf4c2cc4a6d94da 0x8fa670c5b30b6e)) (q (w 0x33960ea8ce383a2 0xbd2673cae305f1 0x74411c4ce9854e 0xc7c5c74ceb83aa) (w 0x9040fc8a9099db 0x323e2c88c8e99df 0x33a2673c1f719cd 0x190c2ff4ce9853e))) (q (q (w 0x6642c48a368bff 0x33ce59685b699e3 0xfb267ac5850b65 0x1c6c0ce45018a02) (w 0xe741f04cf78cd2 0x33ee027820899f3 0x243a580cb011185 0x17bc31f4cfd8bbe)) (q (w 0x34061ab887299ff 0x172681c4f310f9 0x216042808b07aa 0x902682c1b3047d) (w 0x7fc1db4d07837e 0x34260ff8570876f 0x31c2685c02512e9 0x182c27e4d0d8c16)))) (q (q (q (w 0x34462ba88149a1f 0x13a2689c2a90c81 0x345e3108d158912 0x8da68cc1bf047d) (w 0xcba0d9c25f0366 0x12bc2744caf995e 0x103c20a834e9a37 0x3476012823e882b)) (q (w 0x168a400ccc71001 0x34861268d1f8a66 0x348e132826719bd 0x27b623889ed07c1) (w 0x2f8e2c28be31591 0x18fa692c051025d 0x1392693c5f90636 0x34ae2fb8d29965a))) (q (q (w 0x163c58f4d2d8c56 0x10644004d2f8c7a 0x15340ea85b719ca 0x20442a68d2d1606) (w 0x18ac15386409003 0x161431f4d2d8bf2 0x34b462c84e49a63 0x200466f8c598bf2)) (q (w 0x18944088d2e9003 0xe7425e48019002 0x105e20b834e9a5b 0x1462697c129098d) (w 0x15d44b8446d88da 0x7ac2b049718c9e 0x279624989e49a67 0x1e2269ac40907d5))))) (q (q (q (q (w 0x2ea24afc4f312be 0x124c3e14ba98846 0x18543e44d37913a 0x124c3e04d398f82) (w 0xe342ab4d3b910a 0x6641128a369a7b 0xd141a4841a9a7f 0x350e1ce89129a83)) (q (w 0x35161a485970c8d 0x190c02483d700b5 0x331a0a0c141028a 0x20626a3c4070832) (w 0x1d642e44d498c16 0x8fa3acc42318a6 0x352e0ec81d383a6 0x24a2659c3431965))) (q (q (w 0x2f926a6c3430776 0x2c6c2764be582b6 0x2e365c6879a9a9f 0x1e126a8c5fb069d) (w 0x142c3c347858a16 0x13fe28584fe8f0f 0x2c3a59bc651166d 0x344224b0f8c9e)) (q (w 0x354e201854a908b 0x2c32364c64d0d91 0x137c6664b0d8c9e 0x314e26b8c52999b) (w 0x10c2647c199191d 0x136c5ef443189b2 0x2d3e26c8b4e97bf 0x24823dfc4d90f7d)))) (q (q (q (w 0xe2c35c492189be 0x218632688608717 0x3482655c17d1955 0x195c40f4d218ca6) (w 0x33660bc8cd8903f 0x258a678c19119e1 0x19345a249638ca6 0x2fee26e8bfa968b)) (q (w 0x15fa52cc65114b1 0x136435a457f8a0e 0x27f626b89fc8d6b 0x1923ccc5050f31) (w 0x5dc0d140658a0e 0x14e628285388347 0x1f824f6c4dd13d9 0x13843c647e1894e))) (q (q (w 0x210632688408f1b 0x39a5abc65516ad 0x3152072c0e5000a 0x2464c40e789ae) (w 0x326632b897a98ab 0x2e524c7c4d9131d 0x194466b4b958ca2 0x2ea626b8ba899af)) (q (w 0x2e7a5e4c4dd1791 0x86c2cb4b9f8cae 0x197c33b807a9aab 0x19de449882880f7) (w 0x20a60018005025d 0x34d26abc26319e5 0x13cc28d4d59875e 0x35761d784c89ab7)))))))) (q (q (q (q (q (q (q (w 0x31de014852518ed 0x16626afc6090aa9 0x6c466d4d618686 0x82411e4d63847e) (w 0x359e0cf823e9acb 0x16ca27bc71b09ed 0x242a38dc50d0a1e 0x28da6b4c8c706ae)) (q (w 0x15526b5c1bd0362 0x35341ba4d619ac2 0x14cc48f437598e6 0x18544694d6d9216) (w 0x15ac02982049adf 0xe541f34d718ada 0x15b4661859a9ae7 0x241c299891a8b37))) (q (q (w 0x240c29989109aeb 0x2c0068c9c9aef 0x2c00687149af3 0x23626bdc8fd000e) (w 0x15926bec8d50bbe 0xd141b94d7f873a 0x265e0fb89969b03 0x16ca6c1c09f0261)) (q (w 0xf5c02e4d859a96 0x16dc280823e9b0f 0x362621185c28a03 0x17fe2c885ff17d9) (w 0x24025cdcb9b0c3d 0x362e47e88f90bbe 0x1c544de85df0dc9 0x362c003800b001a)))) (q (q (q (w 0x26f60ff856c8dcb 0x1c005800d0309 0xa144224d8d8a16 0x5fe006817e9b1f) (w 0x364648c85df1229 0x1b2a6c9c20d1741 0x2ae41f746cb8d26 0x220c2ef88849573)) (q (w 0x365e3a888189b2b 0x4c2687cd0f0bb5 0x366663c82f900a2 0x21d26cdc0c318a5) (w 0x31e405e4d3b9a76 0xe3461740bd85ea 0x138c1f54c2f8aa6 0x367e299861e9b3b))) (q (q (w 0x15cc2ba89f710fd 0x183c3048d9693ef 0x2c345438b0e9b2f 0x368614682f4950f) (w 0x8fa5e2cbc50e65 0x124c6294da38376 0x369e25884e49b4b 0x19043218c4f0c01)) (q (w 0x36a62b985a2989f 0x190a6d5ca810b89 0x15b26d6cc4f0442 0x1e4a6d7c59b0442) (w 0x6c411f4db1849e 0x35866b08ce09b67 0xfaa265c3950995 0x1ddc3644db580a6))))) (q (q (q (q (w 0x101c2db47778c9a 0x36e61ab88089b6f 0x18725fec35717f9 0x19342bf8799091e) (w 0x36ee13e82b88aff 0x36f66748ceb1b19 0x324a6dfc31b05ed 0x343de4dc18c92)) (q (w 0x1f3c00387cf0016 0xe7e1cf86408f7b 0x40c20e8ca305d5 0x1c5a651c4c90986) (w 0x23c4006800b000e 0x3400381809b87 0x2c003882c9b8b 0x21ca6e3c8bb001a))) (q (q (w 0x1faa6e4c8bd0352 0xc5424dcb820a 0x373e27988de9b9b 0x1f226e5c1171b95) (w 0x21fa6e8c0d30182 0x35926e9c86f03d6 0x45c3ee4d658006 0x136c4044dd5821a)) (q (w 0x41c3f24dd789b2 0x2014061888c9bb3 0x30c43a4ddb8f86 0x1f426eecdd10f82) (w 0x3a6efc1a90182 0x1c36f4de18016 0x378e476800b001a 0x37963d680671029)))) (q (q (q (w 0x2422653cca70c95 0x20626f3c8850352 0x16da6f4c7b100ce 0x34c4374deb8816) (w 0x37b6306860f111a 0xaea6f7c64f0f11 0xfc64b4df181a6 0x4145f24c978466)) (q (w 0x93455e8d209be7 0x37d60ff8ae6957b 0x1dc2353c6a7065d 0x90c6d44df782be) (w 0x37e60dd89749b53 0xcc26fdc24d0665 0x36bc11e4dfd82c6 0xb9c02181f29b5f))) (q (q (w 0x37c0c04dff85ca 0x11642fe4e0181b6 0x187c1c085408bfb 0x14546544e038c42) (w 0x192c3b286bf0c3e 0x1d8c4894515929e 0x119632884649c0b 0x381e32b8655122d)) (q (w 0x204a704c5751a65 0x371a705c7d102c6 0x12c2706c2d505ae 0x37745b54e0f88b2) (w 0x6fc2974b6b90ea 0x1e8c033880a9c23 0x160639f85809c27 0xcba39fc30f1099)))))) (q (q (q (q (q (w 0x2732426c623127e 0x7d270ac9b317de 0xdf41a04e17807e 0x17942b186230782) (w 0x26fc4208735127a 0x158a420c5750f12 0x147270cc23d03c2 0x309c3b0451d9306)) (q (w 0x385e70b82329c37 0x33de2ef85e719ed 0x6ba70ec28705ed 0x32a400d8dff030e) (w 0x25644e78dbb04fa 0x388600d81ae9c3f 0x388e45a80791015 0x389630f86310b45))) (q (q (w 0x389e18f831b0d61 0x12d625a844915fd 0x18dc37183c70b41 0x17941bc8c2700ca) (w 0x1bf430f86230bce 0x257436b89f1127a 0x192c5bb89bf1476 0x14cc18382551bde)) (q (w 0x198434d81ae95ff 0x38ae39a85609c53 0xfaa716c3af18d1 0x44c32c4e2f8762) (w 0x38ce1d78b829c63 0x119461384f715fd 0x9bc55c4aff8ca2 0x24a4219874c9c6b)))) (q (q (q (w 0x345a71bc9cd1366 0x194431688d71afa 0x38de4668e369a2f 0xfaa71cc0691169) (w 0x2d8c68b4e3b8ad2 0x4143604b638ca2 0x5bc19887e90d9e 0x233437a84ed02b2)) (q (w 0x45c4cf88c88d83 0xba40ac8d178206 0x192c36786730662 0x194471ec8cd129e) (w 0x132271fc1e1060e 0x59454b8e418206 0x26cc1d78d350f46 0x7844058e3f139a))) (q (q (w 0x38ac6f74e3f91a2 0x21743254e438aea 0x39160b7899e90bb 0x391e130825d0d61) (w 0x10cc5a38721069d 0x38f44e689b3080e 0xc1c405862d119a 0x21040c447218ca2)) (q (w 0x11944b8825504a2 0x15d41838a6d0bce 0xf0437148418ca2 0x28ec42c85630b42) (w 0x1b3c36a81ad147a 0x58c6fe89d5152e 0x1b041bb87c91bba 0x10cc4e48b47069e))))) (q (q (q (q (w 0x179442089cd1366 0x234c2ba853314da 0x233446588a30e42 0x202c2ac8875105e) (w 0x20821bbc651060e 0xf062038b471966 0x233471e89cd1366 0xc1c40581e10c5a)) (q (w 0x29b2360c88d0ca2 0x1b0446985750a66 0x13f41bb85db0bba 0x182c3018a6912ce) (w 0x78418386510b76 0xdde4468e3f0ab2 0x36ec198814d0c95 0x21d446a83070ca2))) (q (q (w 0x256433989af0d9e 0x235413e82e50d8a 0xc1c43a81e106ee 0x38da0a6c80b111a) (w 0xdde4e689b3075e 0x1b062c383a90add 0x8f2362c9cd129d 0x119623287218486)) (q (w 0x21065c183af1366 0x119242cc4190b6d 0x187a232c841139a 0x253c57f87650bce) (w 0x25a2420c5330ca2 0x21044e689b306ee 0x29a44b3846511a6 0x234441788cb1146)))) (q (q (q (w 0x1a9470f43778b76 0x32402186650d3e 0x36ec17282e70036 0x9f44e78959056e) (w 0x161c1d6856e9083 0x36ec0a882e6875b 0x273c4ac894f02a3 0x235413e83070ca2)) (q (w 0x27341d789b293ab 0x2bfe1838b62952f 0x25fa5b1c40909d9 0x273470fcbb5028e) (w 0x1e8c57f84af16c6 0xcc43e4815902ca 0x210436787651bfa 0xc1c328882f1146))) (q (q (w 0x21d446a827d1016 0x385470f83309083 0x18b44ea84650d9e 0x9f440583070ca2) (w 0x2344553887511aa 0x1194289884088cb 0xf021bbc22906ee 0xd3a1e0c62d119a)) (q (w 0x23345a384659876 0x10cc420c9c909ca 0x14cc53685dd1a1e 0x235c1e088d30aea) (w 0x15641838651119a 0x27344d98603119e 0x29b637a84e88783 0x1e8c3f48aff96fa))))))) (q (q (q (q (q (q (w 0x343e0ac816502be 0x1b3c6fe83310f92 0x23341e0894f1c2b 0x182c40583070ca2) (w 0x275470a437786ee 0x202c1838651119a 0x51c19843c190ea 0x253c5da897f0d9e)) (q (w 0x273c4ac815093ab 0xddc1e0415184fa 0x346a0a6c88d029a 0x37f419887c902b2) (w 0x1f244668d0e86ef 0x45c5da4d0f82c6 0x385640588c91366 0x31ca70fc6cf0ec5))) (q (q (w 0x31840018e378052 0x6d411f4e3d8482 0x2e5e5cb875e9c7f 0x8e2724c3fb168d) (w 0x19cc3af4e4b833e 0x7840cf8a8e8ebf 0x37f2547c23d047e 0x21d43e48ddd15a6)) (q (w 0x393e1e98bf69c9b 0x345c183865114e1 0x33c32c4d17919a 0xc1c3288e4c9ca3) (w 0x29c60828a709c9b 0x564726816f0fd2 0xc1c328814d04e2 0x1bd2726c88d1016)))) (q (q (q (w 0x345c4054e5387f6 0x3934446814d04e2 0x1ac20a6c80b1a1e 0x33d2192c323064a) (w 0x16443214d178a92 0x187c2998a689c9b 0x23341fb89c69cab 0x16942b9863c938f)) (q (w 0x28ec72a85dd138e 0xcc436986d5127a 0x180c3d1865711ae 0xc94130825f11a6) (w 0x395612185bb05fe 0x98435885f30c81 0x53446c8e5784ba 0x28ec4e385a49cb3))) (q (q (w 0xcd412f86d50f46 0x17cc2b982210d62 0x195c12186410c86 0x395472c89c791a6) (w 0x29b272ac14d11b2 0x23644668d850b1e 0x53446c8325029a 0x1b3c4e186c494db)) (q (w 0x195c17f88cd0662 0x5bc72a8a6d11a6 0x40405680e88d8b 0x28e40198d6501fe) (w 0x16141a786b119ca 0x190c2f885f30b1e 0x53446c8e4d0c82 0x16ec5344033919a))))) (q (q (q (q (w 0x14cc1f88b9a81ff 0x162c37a80ff09de 0x13ba07fc573119a 0x165c1e989530912) (w 0x23344e189cd01fe 0x17742f788d7191a 0x236432088d30c86 0xcc4698657029a)) (q (w 0xce0b78e550d8a 0x2c0c32a89cd16fd 0x163c30186f511ae 0x17cc12188cd0c7a) (w 0x1b1632a8b7e81ff 0x64c07f817304dd 0x233a536c21d064e 0x235c2d185330c16))) (q (q (w 0x190432185ef0ae6 0x1b5451d86570486 0x395c46986570666 0xc140a688d914da) (w 0x90c44680330fd2 0x270c4e68a1e94db 0xc9c07f88d30cae 0x29b412188cd043a)) (q (w 0x53446c80330fd2 0x270c71c40ff911a 0x271c46682630f46 0x53446c8a6d01fe) (w 0x195432540ff9016 0xc143af860311ae 0x1d7e44687e9020a 0x17c431d8b2d0b69)))) (q (q (q (w 0x273437a8b02938f 0x202c31e875f0b1e 0x23340a688d9138e 0xf241be87088ebf) (w 0x21342d185a7089e 0x233c4b385330c3e 0x1b5449e8a3b0c16 0x1e8c12b83330da6)) (q (w 0x1d7c469865702e6 0x3ac2dd88cb1146 0xcc3f4830501fe 0x180c280437d911a) (w 0x5cc3d18e39080e 0x187c57685a28a03 0x182c46789670a66 0x1b4c36a893d1476))) (q (q (w 0x234c32b82570662 0xdf40b987a30a02 0xc140a688d90b76 0x223440580330fd2) (w 0x19544b340ff81fe 0x270c4e685bb1796 0xcc3f4830501fe 0x168a019c88d119a)) (q (w 0x3fe299861f156a 0x195c46b860b119e 0x234c301893d1476 0xcb413086d30daa) (w 0xdf612182ff064a 0x18842d2848913d5 0x1b4c36a893d1476 0x98432a88d3066a)))))) (q (q (q (q (q (w 0x17bc2f986b111ae 0x19042b982210bba 0x90c46c837d0c86 0x370455b82e886fb) (w 0x1b3c343895917ca 0x1fa41828105065a 0x21d4405824306fa 0x273c6b382ba86fb)) (q (w 0x202c6ee83310d9e 0x180c46b450190ea 0xdf417f85010caa 0x22343e4880b1bba) (w 0x74c3584709829a 0x74e4668e4d19e6 0x1d7e5b382e112fd 0x1d7c4e688411365))) (q (q (w 0x17c446b86550a02 0x233438486410bde 0x37741be887511b2 0x53401987c91016) (w 0xf4c37a4033911a 0x1c260b784e88a03 0x12c23afc9c909c9 0x346c46b48419876)) (q (w 0x112c2f6484d8caa 0x1a6e34d86608bdb 0x270c4e6884d16fd 0x213612188cd02de) (w 0x27344e3c16f1385 0x15342d94a6d919a 0x38a255ac3250c76 0xadc6dd801b038e)))) (q (q (q (w 0x2ade180830304fa 0x2bb646a827d13a9 0x30ee16b854d0c55 0x195c46b88d3095e) (w 0x1902576caed0caa 0x29ea192caed064a 0x2ddc5da8a810206 0x21d446a827d1c2a)) (q (w 0x2ad40e94a7b8bba 0x235c46985f90bee 0xc9453d86550cae 0x23644268a6d1016) (w 0xc964468875029a 0x1cde08b87371731 0x235c5bf8515156d 0x192c35f882f1196))) (q (q (w 0x9f45bb8a810b8a 0x130a28ac87511aa 0x234439b88c91722 0x107428a861915ea) (w 0x2ddc54085c50b8e 0x19042ee86430452 0xbfc43a88d504fa 0x17e42fb81d28a2b)) (q (w 0x195432b88d711a6 0x53446c86410a2a 0x213419282ff111a 0x74e019880b14da) (w 0x235413e8a711015 0x13ba192c30510ea 0x1a43d181730832 0x234c2578b03116a))))) (q (q (q (q (w 0xc9432a865711ae 0xcc40581d30fd2 0xcc46a41d3911a 0xc9643a888d04fa) (w 0x37741218ad30659 0x377454788751016 0x15f228ac8751016 0x232432084c70bba)) (q (w 0x1adc08181171502 0x2cec46a8dbb16d6 0x377446c824306fa 0xbfc43a87c91016) (w 0x6fc11d437d8a2a 0x269c27981e1119e 0x40c09188d105d6 0x131c26183b1075e))) (q (q (w 0x202c49c88c9139a 0x8ec5dd8b6a8477 0x17742e285c7083a 0x2a0449c88c90c82) (w 0x1af435b86710d86 0xdf401988d51b76 0x145417f83050fd2 0x21d444681d31bba)) (q (w 0xc94405814d11b2 0x53620a84ee8067 0xce4058d0f0065 0x5120e9cbad0d19) (w 0x12a420a414588b6 0x2ed211dc4e909d6 0x2564575432584fa 0x194c6cf437d8d9e)))) (q (q (q (w 0x1b5c68783308a2b 0x15f618386510c96 0x273c0d481550575 0xcc430586cf119e) (w 0x21d41e0857d1a1e 0x236440583070ca2 0xf06019888d10b6 0x2eba2bec1a90cd5)) (q (w 0xdec2a1473786a2 0x1e8a426c51b0a3e 0x27e415b4a6d80ce 0x29c60d082b693f3) (w 0x38c253dc1eb11a1 0x1024536410f821e 0x2a3e0648e5094db 0x2ad65b18b7d163d))) (q (q (w 0x30a255bc1eb15f5 0x9ec595866709ee 0x17142f685c889ef 0x1a543b084f50bdb) (w 0xada569c6610cd2 0x2b560d48d2115aa 0x158a49ac935056d 0x1712022c04515ee)) (q (w 0x1c640c484f50bc6 0x1cc03686648e33 0x2bee2f8864095db 0x10645c8c5850b69) (w 0x93412588d30f46 0x5415d4bad8486 0x78c4e7892f09ee 0xcbc35386cf03d2)))))))))) (q (q (q (w 0x232c45188d1175a 0x13de0d48655105e 0x20bc4518aed1015 0x13dc0f586a710ca) (w 0x20bc465827304f6 0x29ea27bc1a90caa 0x1a9e65789f9175a 0x1954353827d09ed)) (q (w 0x5c434644f78352 0x93412588d30f46 0x56434649f9919a 0x1d1407f833511a6) (w 0x1aa44a5893d0d9e 0x19042f889f90466 0x233413e82df11aa 0x1fa417f81a90caa))) (q (q (w 0x234a07fc4f7060a 0x190c2b9858515aa 0xbac0a9880a8d53 0x192c35488d103d6) (w 0xadc35b86bf0d86 0x6a427b82ff01fe 0x235c32d80ff8caa 0x21d4019885b0782)) (w 0x4f7911a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(25,963872587053916246),(34,109417121574360793980559371),(48,11677712430),(50,2535600817311215543840439949131810),(61,193138595101796551330933850118),(66,53199082463666751790989448),(80,98416425255046),(94,9187325328253854843050),(98,309521584070648513799190675530),(104,114363101438023),(114,117659959230615),(115,12618090910408166268998),(127,626462341874327785642094157871),(135,117570471193471488694116358),(160,76471494841104117466824848),(162,8006846298075407032460),(166,1026939476524662929),(168,124825834054222369394188319),(191,68915413320611904489603206),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(206,194621209362531),(209,2089335797133173826439968242941962),(213,13651113095330943262802),(215,10847144907794660253702),(217,788223404620783751),(224,1035923583082487942),(225,1035927981128999046),(228,7302553858654636807934968194465862),(233,136905372762272),(248,10994520702001000833034),(249,10994736874783114616842),(250,10994736881380184383498),(258,837765199746654346),(259,76473192009122789901680778),(260,1053944578930204810),(273,61661120465599488792330378),(285,125355064238225),(300,2271877479334687806636249575604240),(309,131953275027600),(310,916185046192895401651203825762),(321,11289920815357093109778),(327,1094478076094660755),(328,837769598330101906),(329,1089971177462849682),(330,1089973376486105234),(360,846779546028163211),(365,136351858475181),(369,7505387856700126030729720984199195),(388,41875712501564385193265023557654118603),(402,38689869402176441069002778),(416,14942313105852063088706),(431,12027664488512367419398),(432,12027736546106405347334),(442,70730646931632093517660294),(443,96723253011559736106516511),(446,11843327642267988451354),(447,13208332681419164295238),(449,132506990485703),(453,14564319433),(459,119858445148206),(463,16980541613),(466,12175256455500821782538),(470,1085496717511073962),(475,71032730812578761746538634),(480,1135024766325276758),(488,7674768884197953249416),(500,114363102478407),(508,247613398288011824690650169360),(511,1026937277300465809),(514,3547423),(522,125358554357905),(523,8892357580805304320145),(530,1058448728716075162),(533,12470404365078758055954),(534,12470512453668838203410),(536,100949254004974105169363023),(562,1026940026280861900),(564,36574286205933822939684914),(566,35063091988392191936053318),(590,68916704763853643288092819),(594,981872689965383758),(598,9335137998015416795348),(602,2028476197083329784508317662986258),(613,120410617364555),(615,1139547061408858324),(634,194620672491619),(635,9150548933146990788659),(636,16242262243),(638,15705358563),(639,1859799),(640,1067478470576709785),(650,1693419988130340967),(654,13208805619304965660710),(661,124807925784691),(668,2454431560583041301546289728946210),(672,13282160193960348811304),(673,13282196226605859799080),(677,1121528814205796553),(680,1117024664621465800),(681,1080992019110232232),(682,1117020816129196200),(683,1117024664621220008),(685,2454451368833296749082463522963473),(691,626472622171585122908373622984),(702,540479237975826471),(703,4192710258614144095408718211193115768867061794),(704,14905473674646081077292),(705,13429788193594314162220),(714,1135039063399416012),(715,1080994218401956012),(716,1135037413930401964),(717,9298240006267967209642),(732,1135007165749575709),(741,1103515515208163498),(742,136355885244596),(746,122408203798455938494070850),(756,13724918087124272185396),(757,13724936101522781667380),(758,921139219441970303187357696050),(766,1135043461982863577),(767,76473708765689468830515373),(768,1117027414004367540),(795,4237577170420660731499775367793933014593404962),(805,28992077918),(812,14351864145614343323654),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,8053899350),(822,1693488158656634984),(823,1914089222441615402),(824,3514655),(825,3547451),(826,4908912629093553817874680128995350),(827,837768498281513018),(828,3318039),(830,3514649),(831,3547417),(834,3416349),(835,3383583),(838,132506453704864),(839,1441290977570365472),(840,14499591230488700059682),(841,14794739135668052885538),(842,3187043),(843,3187015),(844,120406859243667),(845,10884029392041627942946),(848,11031603344631304355874),(851,42041176119291790114107719357659734054),(853,3481903),(854,3547439),(855,316950433158366410535554383914),(856,963869287847886934),(857,11326598117525976858630),(858,284757342233196325944452268058),(860,119310971953353),(863,3547447),(864,1085496716705767594),(865,3416379),(866,66526762106912),(867,32644945066126123295170586),(868,14020088512500852293692),(869,11695686131284848214050),(870,80273610948638),(875,3547457),(876,14647165200672710262850),(877,139104933011692),(878,12728703817006916894786),(879,1035908187906162790),(880,576527279736995928),(881,15052993570294320398402),(882,76171477310752275358351477),(886,851278747542053002),(887,1121528814205984976),(888,3481935),(889,1950088878576943126),(890,125358889861273),(891,3187027),(894,13208413754460270772294),(896,4722789871818260496410),(898,1396179110094872614),(900,14496800921),(902,1053958323832209555),(903,132506990280809),(904,3514715),(905,1080944184179867760),(906,1116972981198831736),(907,1053922586415644778),(908,549957784193497929607120731413282958934050),(909,16175112368),(910,16711868624),(912,11745443889),(913,1139544862251368657),(919,1860046026913169450),(920,3416427),(922,3481963),(923,1612416773058781222),(927,15089999657227509891106),(929,136355885244595),(933,129206576603341),(934,1058471270986408136),(936,1135043453391888414),(937,16711041110),(938,35063092001900240965287978),(940,284755831186615783449415794710),(943,125358822817999),(945,175930249535536),(948,1139544862251368652),(949,9334629028576098975776),(952,10551929453568162258970),(953,111227595520068409375907920),(955,4612231017210527318076),(956,4722762847470307696671),(958,4722789869067065245721),(960,1544791853705740358),(961,1117027414004408500),(962,2040035),(963,1859767),(964,28455207006),(965,8080651303615383331018),(966,316940156329556390618482655263),(971,86441553801710807428620317),(972,2535600816102142132265419658395682),(990,810742502202212376),(991,103367400792108542938767439),(1008,1121529362820833482),(1023,5111781311226121239412233716981960),(1024,1139547611097038878),(1039,37783101309046964621672465),(1040,5111781311226121239412233716990152),(1042,819735405792378934),(1044,102265051635847),(1046,927821796849270862),(1048,14315123807345938333762),(1050,981864992377716826),(1052,7822338331537795268742),(1054,1441249196128043040),(1056,74961813508803401499664536),(1058,1026919683100868776),(1060,918844286824349742),(1062,891425031574052344718489354278),(1064,1135006073687965820),(1065,927841582420713503),(1066,139104597401805),(1068,132506721845393),(1070,4722789854223926640666),(1071,139104597450957),(1072,1441220608355901472),(1073,14315123789751940145186),(1074,14905419600110645796898),(1077,102816485294234),(1078,1121521666105155791),(1168,12618090908207934595091),(1169,196819561537603),(1170,1026940026280878283),(1171,13893189713),(1172,13893189833),(1173,1441222253462421533),(1174,1035907085977903135),(1175,3383655),(1176,2629919),(1177,11843233051280771596310),(1178,2029367054480852729894),(1179,576512433376854048),(1180,10551947470165694996502),(1181,129206509478033),(1182,3449209),(1183,3088705),(1184,4722911482203211169824),(1185,23287824478),(1186,3088753),(1187,1441214009541132305),(1188,128106997817542),(1189,3383599),(1190,13872496542763753201752),(1191,27717009502),(1192,1080963428250878096),(1193,576527280542302296),(1194,36574286196931022469922886),(1195,2170465435547780508135207559380998),(1196,3383611),(1197,13577600845760602898512),(1198,3481959),(1199,38689869460746878073749542),(1200,1441220607819079721),(1201,4464634545523806421080),(1202,1855553423341944936),(1203,8053997654),(1204,129207314825423),(1205,1026940026280861894),(1206,113813212455110),(1207,3023211),(1208,4612194984016132948048),(1209,4722875446808451612720),(1210,129205167055014),(1211,11142297321521979711530),(1212,103366643630123),(1213,1441222257086423072),(1214,28723642462),(1215,576512433041326102),(1216,1080949679992578107),(1217,13960339527),(1218,96722109052218387995254816),(1219,120410416398475),(1220,1094477525801844870),(1221,13893157009),(1222,563001633689305117),(1223,4722848418613416312911),(1224,1703969),(1225,38690090848700109802897456),(1226,37783396483988588098945072),(1227,132503701938349),(1228,139104596893867),(1229,2629947),(1230,1139543212648366288),(1231,125359023718554),(1232,132505110650929),(1233,1139543212648317130),(1234,1139513522008596634),(1235,963850593868234838),(1236,55314591967526261657600136),(1237,1139543212648112288),(1238,3514703),(1239,3449143),(1240,76473450479738995181469900),(1241,14631485535),(1242,707150362641645626),(1243,3383643),(1244,2580767),(1245,1441240400035020848),(1246,1062978719843836079),(1247,28186771550),(1248,13893214368),(1249,125358218412185),(1250,120410416455834),(1251,125358218387609),(1252,125358554357967),(1253,138552827412575),(1254,14362984543),(1255,3383607),(1256,132506453729440),(1257,2629943),(1258,38689094485802407912947743),(1259,188569935560726),(1260,157783609884694),(1261,2072805),(1262,3449175),(1263,2810143),(1264,232759326963731751916523438102),(1265,1085496717980852429),(1266,316949224343168704206558650393),(1267,663585),(1268,2547999),(1269,1769553),(1270,26599578134329822517215302),(1271,129207314825421),(1272,3416445),(1273,16980418748),(1274,1058448728581857446),(1275,500184299868763656465291255862),(1276,7896161312986125180975),(1277,3416411),(1278,27506309415048039130251290),(1279,16644055070),(1280,9298280537558256320614),(1281,238047958712342),(1282,136353804197974),(1283,9187528005075795230806),(1284,1053937981860438171),(1285,1544791853705510950),(1286,2213857013215481036822),(1287,117659421892654),(1288,15369683039),(1289,113261375381550),(1290,120410617798795),(1291,127005875364010),(1292,8486484121853924925523),(1293,8929260079443331440723),(1294,138548934582331),(1295,4722789853673432547357),(1296,1035930179346415677),(1297,1089973374874959933),(1298,86446276168209071780134943),(1299,136354072559711),(1300,13208413754460270542886),(1301,136353267253343),(1302,136353804124255),(1303,819754099772031030),(1304,1053905541636317214),(1305,1089999759597133854),(1306,102816149790859),(1307,74962293209726508034556072),(1308,132505715417264),(1309,3481969),(1310,3383659),(1311,10551929440373620023313),(1312,309521583996834513707028119632),(1313,127007553347719),(1314,1441222252657115153),(1315,596758434119240261596547211430),(1316,11745411121),(1317,3449203),(1318,3039547),(1319,13392912720395093475376),(1320,139104060137629),(1321,3383667),(1322,118211460325511),(1323,833263249520951440),(1324,563013731270230048),(1325,8486484158686758821927),(1326,13688060625574446301264),(1327,4280162592937524740118),(1328,1089991520709935306),(1329,1661887643308867626),(1330,131949046661206),(1331,79172488314896),(1332,7651246166),(1333,102816753819802),(1334,7896147829675033747487),(1335,102816149790893),(1336,1396146124410445865),(1337,38690238431632957410377754),(1338,8633918497494601515146),(1339,2028448957264014187361744988487686),(1340,2028404384168011861222355525255174),(1342,120407060537427),(1343,117660026028118),(1344,3416435),(1345,7651115062),(1346,1035945575932575878),(1347,37783101309053563100954672),(1348,114363102060679),(1349,37783396492989189209940023),(1350,13651153631026661179442),(1351,117570471175457090184601610),(1352,1053944579131490442),(1353,80273610948654),(1354,1445688469694529562),(1355,129206979223647),(1356,175933739761696),(1357,120410416455878),(1358,1085492868750647503),(1359,11585073224686030372890),(1360,118211325395022),(1361,113257751429198),(1362,13208332681418425950255),(1363,16242229475),(1364,24898437214),(1365,129207784136843),(1366,129207314800838),(1367,13872528070709923864664),(1368,1139543212648317098),(1369,3023169),(1370,9187505483232589357201),(1371,38689574254271261716135983),(1372,932356185352691847),(1373,129205167063215),(1374,38690090848700109735452704),(1375,8634062628077853425802),(1376,16980541501),(1377,16979501117),(1378,226507985649696),(1379,2213875031463086571546),(1380,139104597450987),(1381,13651108582383788974135),(1382,21542994014),(1383,38690238422652149052342320),(1384,11843386218203490943024),(1385,4125806661722910743014263376384913609589063714),(1387,16980082805),(1388,120410617634963),(1389,120410953343115),(1390,16980476085),(1391,15906234541),(1392,103915594293418),(1393,12685009069),(1394,16979976365),(1395,11745444009),(1396,96218408771723),(1397,11585073225236054728730),(1398,14942159963120948469778),(1399,1103514963975757970),(1400,132505044328583),(1401,96218610188433),(1402,65977879126102),(1403,16980082797),(1404,2271899778577775247328590166507564),(1405,139104530112700),(1406,1085497268072218825),(1407,1026908686508040337),(1408,9298248997517256466510),(1409,16175005903),(1410,131953073455153),(1411,13872496536165475344409),(1412,131951059410991),(1413,13872496541113814605912),(1414,14020088508102268911676),(1415,13577366650333239574576),(1416,3449191),(1417,127008023109834),(1418,129205167054897),(1419,74962293209726508034818248),(1420,1103507267595632840),(1421,125358889951436),(1422,851282596235452572),(1423,136904500256972),(1424,1441222257891827744),(1425,13872528070710125060121),(1426,114363102093451),(1427,132505044336838),(1428,15200693639618629337136),(1429,16616688732438838669006218255830958086),(1430,132506453704913),(1431,1094477526070542490),(1432,1646752),(1433,139104060383445),(1434,120411087610058),(1435,1441220604195110944),(1436,1058466322915647686),(1437,3505129099475332366358),(1438,819734300642893855),(1439,819750799357165599),(1440,851278746333962378),(1441,10551929440923711389721),(1442,563016481593081944),(1443,120410483581133),(1444,16617114724944771795730637837180223498),(1445,1053962723422486732),(1446,175930249314333),(1447,104576695564619044209549341),(1448,4612231017210124402720),(1449,1080982672120594589),(1450,13356005721448725102666),(1451,113650834045464184061886496),(1452,73148646149317541506957516),(1453,134702725243050),(1454,86441664356061815668711446),(1455,13960339531),(1456,1139539913509396685),(1457,118761148645521),(1458,262474119589653374185372729350),(1459,4722789838828884672534),(1460,157783609982998),(1461,35560540662162896232638749283430162458),(1462,13959930001),(1463,232759326963731764560974307354),(1464,16174932166),(1465,8194979881215310306588647251050566),(1466,38689094625413994817773590),(1467,27918336094),(1468,139104932954329),(1469,8744603462786767626388),(1470,13758603409),(1471,70375052804128),(1472,13577744960948678787176),(1473,16174932170),(1474,15906570445),(1475,3514711),(1476,139103993028781),(1477,139104932552885),(1478,927841588460568607),(1479,8929070911221921120426),(1480,1139543212648169648),(1481,1445725857251131480),(1482,563001634427633696),(1483,53199192999981915407081498),(1484,4722789853673566847002),(1485,38690090862213657732644944),(1486,2596448045819939095722619451408464),(1487,4464621029226359152672),(1488,2028384577127457100133599765872650),(1489,132506923425997),(1490,8892389114798990287048),(1491,1396163716932059167),(1492,34760011924705551143452694),(1493,132502896590993),(1494,9335110964862981120047),(1496,76473450461714700194660496),(1497,8707921672962785788108),(1498,4722789854223926706202),(1499,4722875446807511826464),(1500,139104530301141),(1502,14698102867),(1503,14697521179),(1504,1058449279075868826),(1505,120410617815245),(1506,1634877041600790632),(1507,9335174029561348923596),(1508,284758853980834210783664201807),(1509,70375052902432),(1510,8486466158589753491595),(1511,4746653365566915466453483746058440),(1512,1139531116543705242),(1513,139104597008541),(1514,9298240006267967471818),(1515,139104932954325),(1516,14698561611),(1517,14697521227),(1518,76171182131347190535807180),(1519,12765709898993713274909),(1520,4722888963654916227154),(1521,139104396075189),(1522,86441664338046867269173273),(1523,130306826453197),(1524,103366643630131),(1525,103366642786331),(1526,1139544862318100653),(1527,623994928667413969166757707983),(1528,9335174030109963845837),(1529,13466573562360965169186),(1530,1139547061408858329),(1531,129207314809039),(1532,132506990485680),(1533,1540279456911450119),(1534,31243321877582079523831428445331070963849705832482),(1535,1067481768373346442),(1536,222108463186019),(1537,1085496717980950733),(1538,1630361895557636173),(1539,13318999609771288756258),(1540,129207314636939),(1541,1089975025887764626),(1542,8929066404872709161106),(1543,1139543212648243401),(1544,1085497267132694729),(1545,846779545692643467),(1546,73148683042807338327728330),(1547,1090000317138518221),(1548,1058466323519676623),(1549,1089991520709894349),(1550,8670987639222433071242),(1551,1103511116020621519),(1552,76473745650166571388731592),(1553,9335174027361922941128),(1554,76473708765686172980248776),(1555,15089945614031377539106),(1556,13208413748962376736809),(1557,128108608487631),(1558,1612398074985767010),(1559,8855486620551492485288),(1560,1085495067505434827),(1561,130306088231117),(1562,1058460275534569670),(1563,9335115476167982416072),(1564,9335137998015148269772),(1565,9187577559522083152025),(1566,86441553801713007995387935),(1567,9298244509318241714379),(1568,132505044304017),(1569,9335147000265996673211),(1570,127007486197895),(1571,623996742129844791865008095380),(1572,13355924648406880313355),(1573,1139547061408899277),(1574,1067478470241165512),(1575,626472622208523650349258932396),(1576,114363102470279),(1577,12618090910408166268950),(1578,8929066404873044705419),(1579,1085495618804785327),(1580,1139547611097399477),(1581,8965964399367460831366),(1582,981904030141407378),(1583,1089988771796639923),(1584,1035927981598785670),(1585,139104596959411),(1586,109413152407687),(1587,8929282597998942666959),(1588,14698496147),(1589,8634058125577939419274),(1590,132502896558225),(1591,120411087610010),(1592,614092012594657280801826586802),(1593,1053962173465280650),(1594,13892845713),(1595,128106460790951),(1596,103366643761299),(1597,1085497266528559277),(1598,11745443879),(1599,96218676338727),(1600,126039851733699377004109922),(1601,85770296074270),(1602,13651113095330338922551),(1603,1085481323207401670),(1604,1103514961828012178),(1605,2596428236058895349062786290679850),(1607,9335169526511208620205),(1608,8620303888645783627377463232553007),(1609,4722614207239980056598),(1610,70730646787499311108415622),(1611,3367548648892260790728930442054176270729756678),(1612,175929444130848),(1613,8633913996643820191879),(1614,96217066455174),(1615,1058470171944542378),(1616,1666447868322136114),(1617,66196141630987508627423274),(1618,1878064824006098994),(1619,4722789847626051567654),(1620,1396179110363324454),(1621,29922832695026112912244742),(1622,15369633904),(1624,76171182131347188388020378),(1625,1135039612953682121),(1626,139101979771053),(1627,136904500175008),(1628,1058472370632253579),(1629,1661890391282286609),(1630,1035947225669755014),(1631,299615645461923308780518637593),(1632,13651113095330943262770),(1633,129207784546474),(1634,9664323631),(1635,13825605679),(1636,13825851438),(1637,111225898279992691517685777),(1638,12617969311018801094687),(1639,927843788289327131),(1640,1085496717980573866),(1641,138554572284028),(1642,13577366650333306880080),(1643,563001634427650090),(1644,163425616307353245215308726278),(1645,8412526042313250930856),(1646,851283145722814619),(1647,98967590600734),(1648,9298244509318241452204),(1649,101716638163113),(1651,102816082665626),(1652,102816753819818),(1653,101716571013289),(1654,76473487157030168680571050),(1655,837765749569536138),(1656,9150670557278186635437),(1657,1085495068847669424),(1658,1139543212648366256),(1659,2535600817310809674953263623241762),(1660,100949253964441708053258310),(1661,1053944578930204827),(1662,8929278042715825545322),(1663,1139547611231781052),(1664,7600878270131204579382),(1665,8486321992267675230262),(1666,96768768680071),(1667,127005338452103),(1668,1058470170803527855),(1669,1058448728514551943),(1670,614092012926716688527107997874),(1671,117653515804703),(1672,1053911039865626654),(1673,139100838895797),(1674,1310809),(1675,9335137998015349260457),(1676,127005405601927),(1678,96768768532615),(1679,111225898316026438285582384),(1680,13577348635934797389871),(1681,1085466478122246174),(1682,914332989407846546),(1683,1139547610761617589),(1684,132506453737684),(1685,9335174032310597877976),(1686,104576031423286146071388186),(1687,120410617634973),(1688,1139544862318485692),(1689,13355929156955920621615),(1690,13893189777),(1691,9150422813659485626426),(1692,83568655515672),(1693,9150548930945954291766),(1694,1117024664621293736),(1695,74962293182682366792278184),(1696,1080981022584717456),(1697,9298212923638247186507),(1698,76473561182725833286451372),(1699,16174948399),(1700,15503081502),(1701,15637799081),(1702,1053962173465305226),(1703,1026938926500774048),(1704,9335156008563756302517),(1705,1121528814205788361),(1706,1080994218401956011),(1707,8892375604000107913361),(1708,129207314800785),(1709,13208386729564038815782),(1710,129207314800794),(1711,1049465170437791912),(1712,5111781311226231937892171847663784),(1713,8412539555311223431340),(1714,8633913992795529773191),(1715,11812593703),(1716,9298194954321929101383),(1717,614091105974070521880817033383),(1718,9298276032309361516649),(1719,131953677172822),(1720,8707921672960638042284),(1721,114363102445643),(1722,9150675058121249792105),(1723,9150639029324163661929),(1724,8412526041763293757574),(1725,1116991675178483832),(1726,9298249001915302977622),(1727,13355924648408021327914),(1728,1035945026109628550),(1729,981870491076845706),(1731,1067447680156934282),(1732,13651113095330339184727),(1733,1135043461781430389),(1734,124806650757288),(1735,8412557571359201657000),(1736,9298249016208954138736),(1737,2028392006581302911773276692037642),(1738,9150675031733708955702),(1739,138550746980382),(1740,8043694750228364476572),(1741,103367400738063698075312153),(1742,119310904803489),(1743,13872528070710125273191),(1744,1094478076094898346),(1745,100617126535303),(1746,103367622207080622914215958),(1747,9150548947442387714200),(1748,13577871088677286715496),(1749,1878064824006230066),(1750,626472622208523650349258932401),(1751,9298240006267967234218),(1752,648580472037040158),(1753,100617126535337),(1754,114363102224523),(1755,132506722099376),(1756,927798153926205470),(1757,1396179110363324438),(1758,8375664084311025746090),(1759,1139513522210095258),(1760,3505129098375149649942),(1761,1053941280395296874),(1762,8412526040113959207050),(1763,927840490828922958),(1764,8486430115490425069607),(1765,981870484633411611),(1766,1035945575932575883),(1767,8486484121854260568154),(1768,963853886832238615),(1769,8633913996085943459883),(1770,85768014356507),(1771,13825204315),(1772,6862891406993494630427),(1773,963872585039691799),(1774,963870386016215063),(1775,69518842685763405895426071),(1776,564555065922452710034360025104),(1777,1035926881885814886),(1778,128652524994607),(1779,9150620988537844391975),(1780,133050571571247),(1781,1085495067438088337),(1782,1094476967924981783),(1783,233104854622302),(1784,1396163716931960863),(1785,86441664356074460052430873),(1786,129205167055017),(1787,10551929453568095133722),(1788,1058448729051619463),(1789,11806492730052850343968),(1790,1441222253529522201),(1791,777516413555760094553181634604),(1792,968367938397724810),(1793,931039717589282765553613455400),(1794,11807051242930184871984),(1795,16644964481),(1796,109412398870107956040917039),(1797,126454038577185),(1798,9187406391946964574286),(1799,9150688561780017922200),(1800,8560329705973257461895),(1801,117657408553007),(1803,747805852612901954708832616486),(1804,13356235439114648641610),(1805,13761780040724289822754),(1806,846779546430816403),(1807,226507784413232),(1808,10847144907794660253719),(1809,117661569302575),(1810,7627097173532180577970737516093488),(1811,9335016375533689962582),(1813,1914089222441812010),(1814,129207314800787),(1815,120410483581067),(1817,132506923524303),(1818,594273788221420419294094819463),(1819,8634058125025498710151),(1821,1067482318263410859),(1822,70730646931628243549544618),(1823,127005405601961),(1824,14698496027),(1825,4612194984015730294826),(1826,1026941122101067929),(1827,8892294512816187367510),(1828,14698537165),(1829,96768768688167),(1831,1067482319001608397),(1833,1026940026079535257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c332871914d1 0xb9c172809103d2 0x273c4ac8a530572 0x23445d6832f0d9e) (w 0x3fc41788cb1146 0x195435381a1034e 0x1a9e20c84ea8cb7 0x92c0ac88d30f46)) (q (w 0x1b3c1978331049a 0x196c0f582e512b2 0xf0446b865509ee 0x223443a803310b6) (w 0x1aa60ac84e88cb7 0x188419a8a7b8912 0x3b404880d695ab 0xcd4175862102aa))) (q (q (w 0x1b5c339876514be 0x17143ad8a531552 0x1a5427a860b11aa 0x6840c486610cf2) (w 0x20bc4658935034e 0x35e2ee88cf0caa 0x1b3c2d289e70669 0x3b635d89cf1476)) (q (w 0xae43308a8f1015 0x35c0f480ed14e2 0x19042b9858511a6 0x228c4688bad0c86) (w 0x3fc32a882f1196 0x55620c8b6c81af 0x93412588d30f46 0x11433241e9926a)))) (q (q (q (w 0x25fc5cc87310122 0x11641788a316ee 0x1ccc36b893d15a9 0x15cc2ee8d330e72) (w 0x16ec0ce86430c82 0x24f470140918caa 0x328c1ca85630e66 0x190432185dd0ae6)) (q (w 0x3774405419d9366 0x165a27ac16f05d7 0x1bd4258845b16f6 0x13ac59884e907a6) (w 0x15cc07682b909ea 0x23540ce859d0c86 0x3fc32a88cd0122 0x7ac0f481a10ab2))) (q (q (w 0x2352048c87511ae 0x27e4126819d15f6 0x1a5439680450122 0x6840c486610cd2) (w 0x35c0f581e9034e 0xc1418087e909ee 0x3fc32d82ff0606 0x223441788cb0caa)) (q (w 0xf04019885b10ea 0x1224272404591ae 0x13a42808bf48123 0x1b3c1bb40d789d6) (w 0x3b613e89d502a2 0x23340b789c31c45 0x5462fb864081ff 0x58c4bf8b3b13f2))))) (q (q (q (q (w 0x1fa407f87c91bba 0x202c07682ff060a 0x2322076c87504fa 0x41408b87e91c8a) (w 0x2b1a07fc8cd0206 0x9f430c80ff0afa 0x23240b8899e81ff 0x41408b87a30fd2)) (q (w 0x58c5b580670206 0x13ba0cec8cd0f92 0xc143f4816f1a8e 0x234c0ce84af01fe) (w 0x202c07686490cae 0x223430188d510ea 0x1141e0803310b6 0x15c402784c88067))) (q (q (w 0x3b62a686b0808b 0x172207fc411082d 0x2f8c723419d89e6 0x33d46a58a3683d3) (w 0x7a6466858503d2 0x17aa1bbc2ff0c8d 0xf0630f8623089e 0x160a208cbf30b05)) (q (w 0x1d042c14417878a 0x34cc2b28669078a 0x13d62998972889f 0x13cc5bb87310ac9) (w 0x19a4396884c89ef 0xc1c3288bca8a03 0x15aa2bec88d11b2 0xcc3078aa7152e)))) (q (q (q (w 0x1b444f886350ae6 0xcc444683070ca2 0x35f444683070ca2 0xcc46b88d90c1e) (w 0xde430e45eb8afa 0x15ec29c84b50a32 0x112404d8277180a 0x6ac66086c90c6a)) (q (w 0x28f452989f1127a 0x1b3c36886d3125e 0x23546be833109e6 0x20bc46588a30c1e) (w 0x223446c83070ca2 0x233c2be803311ae 0xcc30985eb11a2 0x15b410b8cf08137))) (q (q (w 0x184c46744b59ae2 0x15f637a84e48a73 0x26e01986090135 0x234a2f5c6550669) (w 0x19042c285dd1b3e 0x90c5cb82ff0c86 0x253c36787650bd6 0x195404d8613119e)) (q (w 0x2234464811711ae 0x2a1445a46478066 0x78427b8395073a 0x90c11f823d0376) (w 0x235c32a88cf0bd6 0x184c019860f11aa 0x191c468894f0d9e 0x235c32a88c90066)))))) (q (q (q (q (q (w 0x19545e546479016 0xbfc33686408cb7 0x234c299865b0cdb 0x253c3b288cf03d2) (w 0x184c46b86550136 0x2b9467d41e98066 0x9b42f58243047a 0x1b3c5bb87311502)) (q (w 0x184c467894f09e6 0x23540f488d10c8e 0x195404d80330c1e 0x2b342f541e991ae) (w 0x235c32a809b175a 0x253a323c1e910b6 0x2bb4432465b8caa 0x2e6413b82810bd6))) (q (q (w 0x195441788cb1146 0xd3a13bc11703d6 0x9dc53f46798a9e 0x196c367888d0066) (w 0x7a442d864711a2 0x2b3213bc80b11ae 0x17aa323c8d70caa 0x2bbc31e465b975a)) (q (w 0xe542b98c690986 0x1cc427984f71a66 0x23543098b77119e 0x22340f580330c1e) (w 0x2324323865b11a2 0x19540f4885b04ee 0xca0f4c09b11ae 0x2d2a0f4c1e90c12)))) (q (q (q (w 0x26cc0f4427788aa 0x4ec57283268c8f 0x13a41568455098e 0x2fd4321863d099e) (w 0x26c019860f0c8e 0x2c0c25a8b4a8cb7 0x2fd462587870b9a 0xab4019860f0c26)) (q (w 0x133a156c6430c7a 0x307c4b4856b0ba2 0x12d64e6863d152e 0x23440f5815305d1) (w 0x190c17f880b096a 0x93419986cf12b2 0x190c17f82ad11a6 0x223432d885b0c8e))) (q (q (w 0x54e0f486490136 0x1ccc36b893d16ad 0xe54156c55f0e72 0x101c581848907d6) (w 0x161446884f3139a 0x23540a9857311ae 0x7a430988cf0c1e 0x17aa04dc0330136)) (q (w 0x1e8c12b8d1f1566 0x2b7c2cb42e99ab2 0x15cc46b8c1b05d2 0x233c04d89cd11a6) (w 0x1924019860f0c26 0xba6323815303d2 0x14e225acb5f0ac5 0x7a43248033157a))))) (q (q (q (q (w 0x234c0a9857311ae 0x1824174885b0136 0x2c7c274409b8066 0x7a62078b1e82a7) (w 0x202a11dc1730475 0x26e04d82e99a1e 0xa0a207c4231519 0xc7451742838d66)) (q (w 0x7dc67045398632 0x191e0fe8c128bd7 0xca232dc5491bd5 0x1a5617b82fd0432) (w 0x47e32f8681023d 0x1ace19c833d08ed 0x67c117823f00c1 0x25c14146c98486))) (q (q (w 0x94c19a428382f6 0x34c5b487708eb7 0xc5e3658316926b 0x2a92365c25b0479) (w 0x1d408f497386ae 0x19c3d749d580de 0x27e6176823c93cf 0xd253fc0670f21)) (q (w 0x1a43d843938726 0x2ace2118bde9553 0x231224cc6dd0931 0x1b3c52246dd80f2) (w 0x99c2db4ac7929e 0x200a566c40b0a9a 0x31c3dc485390a6 0x206256ac4611bba)))) (q (q (q (w 0x97c6d94adf80f2 0x2da6126893696bf 0x4c25b5c00b1b89 0x314a5bdc00d0016) (w 0x163c3214b9793be 0x205a5d7c34f175b 0x15a45ff4bbb80f2 0xc5448c4bf380a6)) (q (w 0x41c4714bff8fea 0x196439d4c138fea 0x21145b582fc991b 0x32be03387a49947) (w 0x222a672c0670f39 0x34c43b4cf180f2 0x44453b4cf59192 0xc002813099f7))) (q (q (w 0xcc44bd8bfe9a37 0x1c0068de092f7 0x356608b886e97ff 0x2dfa6c2c09715d9) (w 0x196a5bfc655049a 0x1e642d3465b84ce 0x2da632b8b688f33 0x158a6d9c0d90d99)) (q (w 0xd5c28f497992f2 0xc7418c8cde9b8b 0x22fc2ba88c09bc3 0x385618c86b09c07) (w 0x2c003800d0e25 0x9f421185c89c47 0x16cc1128ce09c53 0x46408d86649c63))))))) (q (q (q (q (q (q (w 0x46e2c786ee8233 0xe8e08a83a3097d 0x38e60ec821716d5 0x204a722c1a91ab5) (w 0x367c44e4e4d80f2 0x2302728c8951132 0x36c440b4bbb9776 0x1ed4034881c9b63)) (q (w 0x205a72bc8c71cab 0x1c41a4e5993ce 0x388a41ac00d0016 0xd5c4824e2391ea) (w 0x20d646e88349cb7 0x231a5ffc7a917fd 0x1e445e4e039c06 0x35c62c28d709cbb))) (q (q (w 0x34bc17b8bd118bd 0x45c4744bd18252 0x2d1448a4c5f913e 0x15c272fc9171232) (w 0x1c0bf42038406 0x14cc370400b8016 0x39861b4896a82ff 0x190c300859304ed)) (q (w 0xa9414a42778c82 0x398e2a48ce08b27 0x7023ccc7990b49 0xebc60e41c18052) (w 0x24346c88cc0983b 0x15d467e4e65922a 0x231403487b299fb 0x2d7449c87ea9ccf)))) (q (q (q (w 0x39ae0c085709cd3 0x2312736c0511509 0x361a737c7b300d6 0xacc56a4227844e) (w 0x344e1538d1295ab 0xe8a67cc4d919f1 0x194c68f43a389b6 0x28de38d8a369a3f)) (q (w 0x2e822ffc1970bfd 0x5e46c94ba182f2 0x2be62838af89b0f 0x2bfa67bc17d19ed) (w 0x137c5b7416d82da 0x1046283841095ff 0x2caa55ec6571579 0xc845e84b2b82f6))) (q (q (w 0x1e66326879896df 0x34b231bc6570c6d 0x17c43b444d989b2 0x33de2848cf697a3) (w 0x1d62696c6551489 0x193c56744d789ae 0x137626e8bfc8eb3 0x2b3e48b8e651209)) (q (w 0x131c21f8349157d 0x234c6c88b22957f 0x238a591c7d5122e 0x86c5b54bfd9a3e) (w 0x19046258d509b27 0x83c1724e658336 0x36e66dc88129ce3 0x39ce3d984930f1d))))) (q (q (q (q (w 0x2232672c10519c9 0x2d146b64e759a6e 0x5142744e778dc2 0x205c0ad87f4828b) (w 0x13ac4928a6082b7 0x13a4254868c924b 0x314c1ab88de9cf3 0x2fd42744e7b88ea)) (q (w 0x39fe1f884ea9cfb 0x166a359c6b31145 0x25144a64e81844a 0xa2c0c149459a3e) (w 0x298e5318b0e9d07 0x39de3708e771ae9 0x397a6b0cd61146d 0x34fc6b04e779cee))) (q (q (w 0x56e0ad87d49a7f 0xd7a742c0691181 0x11c5d04e878dd2 0x3a2e03487ae9d13) (w 0xb9a746c0691031 0x3a461858e8f820a 0x2ff646f8bfd11cd 0x3a4e08184c71b95)) (q (w 0x177432185731289 0x3a5e034879c9d2b 0x372c4064e999116 0x7dc5b54e9b9baa) (w 0x3a7e0c0859a9d3b 0x35d2750c24d0465 0x7fc6d74ea398a6 0x3a9630a809a9b5f)))) (q (q (q (w 0x602160c2c10481 0x3a9e17c82f70516 0xbf21e0ce1b0781 0x3270dc1ff0516) (w 0xd5c461400d8362 0x5ec0be85c89d53 0x676211819c9d57 0x386c0ff818305f9)) (q (w 0x11d475489069c37 0x159c1a74ea998a6 0xff61a483fd0acf 0x3ab613081b10471) (w 0x35c655882191ae1 0x318a168c2d11d4d 0xe2407e42a5854a 0xe9c2624389870a))) (q (q (w 0x3a9e2798d7e98c7 0x38ba757c40b1305 0x10cc4e44eb18816 0x205426f88d09d67) (w 0x3ade1d38b1e9d6b 0x19247048575149d 0x203427088b6949f 0x7541374dd79bae)) (q (w 0x5bc65f87b89c13 0x264a75cc4df02b2 0x264e73e84890ae6 0x10fa74ace950c81) (w 0x1b444dd4ebb88a6 0x1f74640899f060a 0x26ee40286491052 0x12242cb82251d29)))))) (q (q (q (q (q (w 0x26ec75c84e91cfa 0x9342998a4f103a 0x306c5168a11102e 0x20642798805139a) (w 0x2d5a4ddceb509be 0x56436b893d0912 0x13ac39c87331606 0x2e0c20383950aca)) (q (w 0x204c0f584f31376 0x26c26f88051032 0x28b40018c1d1d6a 0x183c30987870c12) (w 0x1902399ca0f139a 0x306460f84e90276 0x2e0c4e4882917de 0x2a441d78bf71aba))) (q (q (w 0x1e1c30787330376 0x1cce4e68a110006 0x118e231846708d9 0x2512236c31f1d29) (w 0x25162ba873988c6 0x13924ddc489173d 0x119c74a4a6d94da 0x24bc19986fd05fe)) (q (w 0x1dcc3a787450dae 0x5cc37a84e507e2 0x19240ac8cbf0f72 0x11b42cb446789be) (w 0x119c2748e7d0912 0x205c1268a2d1422 0x11b626f8a33141e 0x11b46cb89451395)))) (q (q (q (w 0x206412685331466 0x28b426f88171026 0x183c75a87330c12 0x283c4e686131c92) (w 0x343c4dd8a6c928b 0x233c4058a0f139a 0x234c3048a2d0c26 0x15cc1564945928a)) (q (w 0x13ac2448bf502b2 0x101c3048a2d1606 0xab64e68b83072a 0x294c28c846b0b85) (w 0x118c30e8765125e 0xab46cb8c3f0a62 0x137c40988191466 0x3ad43048a2d0c92))) (q (q (w 0x101c5c186130c1e 0x2bc441049bb939a 0x2a0c46784f3055a 0xacc4a284071376) (w 0x183c75a86091422 0xab64e686131c92 0xbc418d85cd098d 0x1ce22e6c6430c7a)) (q (w 0x365c2ba85331466 0x137c40b88131032 0x1aba39cc6130c1e 0x233c46984f30a66) (w 0x17344e587391506 0x28b415986491aaa 0x184c7248eb50c12 0x8fc121824103c2))))) (q (q (q (q (w 0x273415687330376 0x1c18d8e648d5f 0x101c57882611042 0x90411f81f70d5e) (w 0x184c72482ad0376 0x273450886090c1e 0xbc432042ad8e66 0x1abe1d7857117ba)) (q (w 0x2a9c39cc36d1559 0x25a460f84330d5e 0xfac1fd89c90992 0x1ccc15683af1706) (w 0x22ea156ca11139a 0x22f2399c81109c2 0x1f1a410c81309c2 0x1384460494582c6))) (q (q (w 0x75474e49bb902e 0xab2536c23f0482 0x204a156c9b30c2a 0x207260cc8df09b6) (w 0x237260ec8e909b6 0xab265fc81109b6 0x138441642ad8c2a 0x13844634d0f8d9a)) (q (w 0x136c40b4e7d903a 0x38941974e9591c6 0x24bc36b87450eca 0x14cc5db47278e4e) (w 0x31440b4e9d8c92 0x235275cc8131032 0x137c3664ebd818a 0x137c4094ebf934e)))) (q (q (q (w 0x137c40b4ec1919e 0x294c0d54ec391a6 0x25344aa876508d6 0x28cc3a8846b88c6) (w 0x28b426f85331032 0x119c4c984e89d8b 0x28b42998a4f1396 0x273460d8a110c92)) (q (w 0x2014507824d1366 0x306c26f846d1466 0x3ad476189b3139a 0x4ac145820688cf) (w 0x3afc4d984670136 0x2532103c609055a 0x365c64884630eda 0x14cc26f88191466))) (q (q (w 0x107456c809a88c7 0x13cc64887570356 0x15d423188d51afa 0x183c50782071396) (w 0x28b42998eb51366 0x3b0c1568ebf0c12 0x1d9c58342079d82 0x183c26f88191902)) (q (w 0x1b5c0b3892a88c7 0x2c1c091876f0fba 0x118e26f864908c6 0x2a4457285fb0019) (w 0x272421a80af08be 0x118c3dc86f509ca 0x273460d8a11100a 0x182451685331d6a)))))))) (q (q (q (q (q (q (q (w 0x137c51989b31d86 0x3afc103860f1d82 0x35542e6400d855a 0x306c095828b05fa) (w 0x2be30489b3139a 0x183c057800d0135 0x11aa006c2ad1d7e 0x137c40c8a331b2e)) (q (w 0x2f145aa40af8a66 0x13cc2998649040f 0x31a41ca820688c7 0x2bc46a8d7d09e6) (w 0x28b4299800d1396 0x183c3248eb50c12 0x3afc7618ec11366 0xab475f8e2d055a))) (q (q (w 0x1da2006c9cd1366 0x273460d8a1515de 0x1322057c0091366 0x3b1475a4207825a) (w 0xec473684c888cf 0x2734156800d1366 0x3ae426d88e4801b 0x11ae74a8c19018a)) (q (w 0x11b647084db1029 0x9da2e6c4db0f49 0x133c2cb8197044a 0x230a13bcb4b085e) (w 0x28cc279875789c2 0x16843a28a3d16aa 0x22fa4c9c6490aea 0x2062527c81509c2)))) (q (q (q (w 0x10740d547578eae 0xe543a284c314a6 0x14cc2ef89930b42 0x1d5c52785750c92) (w 0x239426d88189327 0x3630a800c95cb 0x1db41f58a3b1701 0x1224062894d072a)) (q (w 0x2c1e29985750c92 0x314068c0d112a9 0x23e44788d8b09e6 0x362c2ba8b9c92ab) (w 0x14cc32488f11202 0x157c4b785a09703 0x29740d5496f8c92 0x36c252ec6490aea))) (q (q (w 0x173674a824f0b9a 0x65c11287830c81 0x319c2cb4b9d97ea 0x2e7660d8bf5173a) (w 0x2f161a483cf14c1 0x319e5818cbd07d9 0x360068407055a 0x2c7c6ce8a970611)) (q (w 0x26cc2038b471422 0xc2620384ea855b 0x2d1e24d849f0acd 0x2c9e59384790985) (w 0x1ffe3ff850d187d 0x320620384a1168d 0x32648c7ff07d5 0xe3c61f400d8c2a))))) (q (q (q (q (w 0x32f61f583af0ffe 0x16c26cbc1ff04d1 0x273275cc50d0a1e 0xe1c1b9400d801a) (w 0x3630a800c870f 0x3b1644584e11009 0x1e4a763cd471425 0x130a764c7a109c2)) (q (w 0x2fd21dacb4b076a 0x3b2e2508b1b07a6 0x93c6d884df0f45 0x137c4024db19d86) (w 0x184c006488d911a 0x200c2708872801b 0x1ffc26144e1801a 0x1d9452981ab083a))) (q (q (w 0x312c73e85df0c42 0x2c6c24f84890c92 0x1c7451584e50e66 0x20843ab8a4f139a) (w 0x33260ff8cc88357 0x9da5e1cbc31695 0x2cea13bc4cf170a 0x2f640624b3b84ae)) (q (w 0x6ac244847b1376 0x181c515875709ca 0x293c4e686111042 0x10bc59689ba818b) (w 0x3141f88bc31326 0x20843038a2b0e66 0x2f9a062c9cd0c22 0x181c58d8bf508f6)))) (q (q (q (w 0x10bc59682768357 0x39f40d584e51786 0x27343038733018a 0x2c6c23d89ee818b) (w 0x343c04f84868357 0x29ca13bc9cd06e6 0x264e08181590c92 0x16b42b4823d1d8d)) (q (w 0x15b40ff8ec6949f 0x13844c98ec5149e 0x130c26384e909ca 0x284c0d48ea09327) (w 0x78454f8ec503fe 0x28ec2d085730ada 0x1dbc3b686ad0ce6 0x264c4dd85330c3e))) (q (q (w 0x138432484c70206 0x177c27283f11042 0x3b14664856c9327 0x169c13e8573049e) (w 0x294c51d8a8d0b42 0x14cc30f87650eda 0x2cb420a89bb1d92 0x177c4c9841d085e)) (q (w 0x138439989cd0c92 0x93e27283f11042 0x190c178813b1051 0x104c2c28ab104ee) (w 0x24f43368aea84ef 0x19243a787490ce6 0x17ec10c83268cdb 0x15b431e864316a6)))))) (q (q (q (q (q (w 0x19b42d08573099e 0x13941f8864905ba 0x24f4347861e8cdb 0x19243a787490dae) (w 0x15b417886428d1f 0x3b1434785a10ae6 0x9dc4dd85330cda 0x192426383b50206)) (q (w 0x13941f8882109c2 0x39f45b084e902b2 0x28ac39981ab049e 0x13fc3ab86110c0e) (w 0x168213bc0c5139a 0x15cc1dac5331976 0x105426789bb1d92 0x39f413b842f165a))) (q (q (w 0x13a41f88159049e 0x208406281ab09ca 0x13fc30386111456 0x19244e687330eae) (w 0x6ae1d38b1a818b 0x3426f8a8b1005 0x23b45c088f4849f 0x13860d48dc084ef)) (q (w 0x19b65938eb90355 0x23d4480895511f9 0x184424481ab11da 0x314336871d0f16) (w 0x276c0d5878a8cdb 0x25a2336c0c50cda 0x3143368b3908f2 0x137c43a447989ca)))) (q (q (q (w 0x2062336c00d1006 0x290c156473389be 0x119c75e42ad9d7e 0xab47618a431d82) (w 0x2c7c51684891d7e 0x3ad44e58a111836 0x31450a84eb08f2 0x2062156c4c3072a)) (q (w 0xcc44684df049e 0x2b64156424f801a 0x2c7c51689cb049e 0x11e450880c51836) (w 0x114c35c84b0855b 0x2c7c37a82ad0eaf 0x11e450880c51836 0x31454b8c14855b))) (q (q (w 0x3452186168f17 0x11e45088c1b163e 0xbfc5754821818a 0x177435b86410d86) (w 0x206413e84690572 0xcc44684df15aa 0x40c4108ebf15b2 0x1bd4336800d098e)) (q (w 0x1e2c1568e2f145a 0x11e45088c1b163e 0x1bd458f8757018a 0x31423c8c1b1422) (w 0x184413b42ad89ca 0x2c6c28588fd17ba 0x21f213bc4890942 0x11e600688811d3a))))) (q (q (q (q (w 0x11e427086751129 0x945488849160a 0x1924097816f01c2 0x27c05b8159001a) (w 0x3654231887c88f3 0x220443f88871106 0x17c0004463801a 0x7843aa842b0df2)) (q (w 0x9fc03388670482 0x22b43d784f314be 0x241448688171086 0x7841218a6289c3) (w 0x24b44248241047e 0x192440989030aea 0x15d4279896e8ceb 0x8fc51d895a8d6f))) (q (q (w 0x19c30f88490eda 0x14cc35b88150f5a 0x19d62ef86490cea 0x23d427084451391) (w 0x101c1f885df0cea 0x13861fd84010812 0x8fc0f082431915 0x14cc2ad88490482)) (q (w 0x242c48c87b509e6 0xfc432484e11226 0xfec2008409080e 0x1d140f0872e89c3) (w 0x15d442485a10482 0x35d4487891d0ab6 0x138448a890714ce 0x384008802508c6)))) (q (q (q (w 0x101c1f8800d0c92 0x2dc1fd84010812 0x63c623883888c7 0x2122079c0df01e6) (w 0x2c3c0338243047e 0x1ecc5aa8a3d0e8a 0x206c48f891115ea 0x3842318025122e)) (q (w 0xf8c243809f01e6 0x285426384c3072a 0x1024259800d0c92 0xfec13b84610802) (w 0xab4203861107e2 0x14cc52e40e1818a 0x23f46c588f111da 0x272447a890111f2))) (q (q (w 0x1844070841d085e 0x314156840707e2 0x10bc28589c881c3 0xfec203896917ba) (w 0x13a430380e081e7 0xfc420383fb04ee 0x38606282ad01e6 0x31842998b05176d)) (q (w 0x37c70087130dbe 0x192423c8d2f02ea 0x56420483f1001a 0x25a450a861109d2) (w 0x27c1fd84070802 0x3b2c26183e3090e 0x276c4e4842f098e 0x3ce06282ad01c2))))))) (q (q (q (q (q (q (w 0x21245488d2f02e9 0x1c5406f802500ce 0x27c079881b0f66 0x130c61083e3090e) (w 0x10bc4b48a15098e 0x276c76584e91392 0x1024203864901c2 0x31415683fb0802)) (q (w 0x1d2449e862081bf 0x384450740e18c92 0x2c3c2d08db10a62 0x3ce76185750c92) (w 0x272c6be85df0e65 0x28b407080f284ef 0x2c1c46a40e18912 0x3afc0708ec108ce))) (q (q (w 0x130c1f1824f15b2 0x10241f88453142a 0x28444e484071d86 0x9dc4e580c5055a) (w 0x37c75a84f9145a 0x2d6c151845e81c3 0x78417f82f50526 0x28f44f885630c6a)) (q (w 0x3afc07987450e8e 0x130c56c839507c6 0xfc40068649142a 0x13e450889c90812) (w 0x37c7618eb50aea 0x118e06282ad080e 0xdb41f182071d7d 0x13861d8820688f3)))) (q (q (q (w 0xfbc1ca84c112f1 0x28f44f8863505fe 0x3afc07987450e8e 0x1924231843508f2) (w 0x28444e4840907e2 0x3b0c75a857509f2 0x37c27082ad080e 0x2f6c52e40f3818a)) (q (w 0x119c29988d50d6e 0xab42038ec307e2 0x28b413b89cb018a 0x93a231c0df1d6a) (w 0x118c76080e101e6 0x37c51682771396 0x93c23c8aac81c3 0x37c54b8c69055a))) (q (q (w 0x3845f78aa7018a 0x3141568407145a 0x1e4a070c0df1396 0x382079c7a309be) (w 0x207c446424f8c0a 0x95c587427782b2 0x13cc5aa8a3d0e8a 0x119e399875288c7)) (q (w 0xfc4261839508c6 0x102407984071d86 0x38406282ad1396 0x37c1278ec11d6a) (w 0x36c455c8a0e88c7 0x30141d244798486 0x199c17f86eb150e 0x11c138827f05ea))))) (q (q (q (q (w 0x172419d817903c2 0x28f45298b550ac2 0x95c2ba8b0f0e8a 0x9dc2708ebf0022) (w 0x107421a846709e6 0x3ad41278ec108c6 0x19b41f883db0966 0x3cc4e484071d86)) (q (w 0x32dc15689cb0812 0x38406f8a11018a 0x2fbc3028aa6849f 0x37c20380e1049e) (w 0x2cea070c0c5055a 0x93e0ac816f15aa 0x27422f85dd08d1 0x206413e824f025e))) (q (q (w 0x34019888d09be 0x3cc4e48ec30cda 0x2e742748a2d0812 0x284407082ad080e) (w 0x93e26380c501be 0x17ec18f806719bd 0x15cc507863d0c86 0x14bc2d281b9037e)) (q (w 0x2edc36a85311476 0x2b6475f8257128e 0x192426183e3049e 0x3cc4e48ec307e2) (w 0x2e7427481590812 0x37c05784f91422 0x314156840701c2 0x343b484550c2e)))) (q (q (q (w 0xab420389c907f6 0x31406f8a1101c2 0x2bac52685c8815f 0x2aac40c84f104fa) (w 0xcc446812f09be 0x6e6081866d001a 0x3afc23c8ad1128d 0xbfc09d81b91812)) (q (w 0x107431e86410ae6 0x25a460f8c690992 0x13a40ac80af152e 0x3b0c1f88649173a) (w 0x3cc50889c9080e 0x314156840901be 0x1e1435740af81c2 0x107417f813b0372))) (q (q (w 0x25a43208c690992 0x32dc61085f7152e 0x28444e480e1015e 0x101c20083fb01be) (w 0x21da057c0c5055a 0x316006880309b6 0x11c28281a91b0d 0x146428f86350abe)) (q (w 0x30a42b0827d04ea 0x13cc66083510ae6 0x398460c83ed162e 0x24bc51e8a5313e2) (w 0x127c31087650ece 0x192458184890936 0x31465f8dd71366 0x11b45728a270bbe)))))) (q (q (q (q (q (w 0x34423540df815e 0x13cc74a85df1bae 0x18440488ae51832 0x11b451389b301be) (w 0x14cc5cd40d1815e 0x3a5430885751832 0x11b406883f1080e 0x177c6eb89b30c92)) (q (w 0x3460578ae5144e 0x26cc1f583a91635 0x201206fcdd7197e 0x1392070c88f09b6) (w 0x2bc60e80d101be 0x2bc30889b281bf 0x67c65480e08373 0xe5c2b681ff047e))) (q (q (w 0x169c2b982430b9a 0x1db435f8a3b0b42 0x314324861f0ede 0x6e460c8533154e) (w 0x177c06883f10812 0x3a545138ae5183a 0x2bc6eb80df080e 0x34605789b30c0e)) (q (w 0x1d9449789830df9 0x13cc6408e951616 0x122424d8e611832 0x2b9465f89b309ca) (w 0x289c23680d11bae 0x2bc4d9871d015e 0x8e4700817481bf 0x121c0708a3514a2)))) (q (q (q (w 0x9f42b98243072e 0x169c0cf81a906a2 0x146c37e8cc10b42 0x1db44978a531476) (w 0x177422a861f0eca 0xfc406286490ed2 0x2c6c27489c90812 0x13cc65f80d107f6)) (q (w 0x30642998ae508da 0x3a5451389b30c22 0x2bc6eb80df080e 0x37e05789b30c0e) (w 0x139424d849f1849 0x1a3c2d0424f8e3a 0x19242b582778ae6 0x3b2c274815907e2))) (q (q (w 0x6e460c8533154e 0x93c2038e95144e 0x26cc65f80d101be 0x18f2156c0af1bae) (w 0x14cc0ac864904ee 0x13a451381b91832 0xfc476584071d2a 0x34406f8cbf049e)) (q (w 0x9de05789b31bae 0x6a41218abb072d 0x36ec15d85a701c2 0x1db405b86bf1476) (w 0x115430f84870ede 0xab41f182770bba 0x289c0dc8c190a66 0xfc40628ae50c92))))) (q (q (q (q (w 0x3b2c2038e951392 0x3444d980df049e 0x181c0578dd7197e 0x1834057c0af1366) (w 0x3b0c0ac8abc818b 0x37e1f589cc81a3 0x1d945078a3d1c31 0x2654585824301a2)) (q (w 0x32f41ca8ec30aea 0x182c27580df1d82 0x28b475a89cd015e 0x34624480c51396) (w 0x3b0c3058a411d81 0x122406883f1080e 0x28b475a89cd015e 0x3b02068c0c51396))) (q (q (w 0x564079860b076a 0x139427483f10812 0x15d451680af0c92 0x27340688b031d86) (w 0x3460628eb51396 0x2d02070cad505d5 0x31bc3208c710276 0x119430584330be2)) (q (w 0x13942758e2f1c92 0x34405789db001a 0x2722006c0c5139a 0x101c079c3fb17a2) (w 0x3144e6800d0373 0x180c05780d113b6 0x3acc06f400d815e 0x27345088a9712d2)))) (q (q (q (w 0x36057800d018a 0x2bc006860d1365 0x2be6cc8570801b 0x1f1a024c04900b1) (w 0x63474f40c58926 0x87c02e40d1830a 0x158a02ec0870116 0x85c6cb40878aea)) (q (w 0x16d42b685b103b2 0x37e0fe8c608117 0xee20c6cc0b05f9 0x23d41a7424f879a) (w 0x143416c862a84ef 0xab60cd81950a22 0x253a16cc33f16c9 0x193448c42eb801a))) (q (q (w 0x345e543978ca6 0x19343278916876b 0x5940af87908773 0x118e0068b9488bf) (w 0x1faa233c00d1285 0x1eda234c80d02be 0x304499446b82c6 0x337a236c00d1bfa)) (q (w 0x16dc2da854d0b12 0x127e0d282ba88f3 0x247a26dcd11102d 0x57c23544df872e) (w 0x156e1ce8b5488d7 0x162640481650f41 0x239a2e6c6551189 0x27640ab46498caa))))))))) (q (q (q (q (q (q (q (q (w 0x16145fc466d801a 0x1a3e126832e8ceb 0xb9a35bc6fd1025 0x3449b46f99baa) (w 0x194432a891e8e3b 0x1ee40b387dc8e5f 0x1d1e641881c8e67 0x1fea235c46b0e65)) (q (w 0xee426f473382be 0x137e32888e88773 0x1d263d581a90f35 0x1d4e14481f71089) (w 0x316a3aac1911cc5 0x1d4c17b47578c8e 0x99c33b475385f2 0x984682476784ca))) (q (q (w 0x1e2e0038d788edb 0x2624090818105e9 0x20b23abc6470eae 0x334a40fc1250242) (w 0x7f40c048218ca2 0x6a46ef881290cf 0x24140d48880911b 0x24b600689be91db)) (q (w 0x27fa497c6551cdd 0x34362493380f2 0x1f740b487928d8b 0x1c863908334926f) (w 0x1c024a1c267198d 0x16143214701801a 0x24de22f8936928f 0xaea4a7cb011189)))) (q (q (q (w 0x1b5c35f833518fe 0x55e006815692ab 0x12f2238c00d08e1 0x3425d44bd801a) (w 0x12e600684b88977 0x11da23ac00d08e9 0x342394477801a 0x12fe00684be88e7)) (q (w 0x26321f0c00d07c1 0x345a2495b801a 0x25e60068b5c92df 0x1df24bfc00d12fd) (w 0x344a9477d801a 0x192e006864a92a7 0x25f24c1c00d16ed 0x343c4497d801a))) (q (q (w 0x263600689e48f13 0x2d9a4c9c00d1731 0x340304995801a 0x26ce0068cd680c3) (w 0x257a4b8c00d12e1 0x345f0495f801a 0x26fe0068a1e9377 0x2f924b1c00d12c5)) (q (w 0x343bb49cb801a 0x27360068bb48eef 0x37ba4ecc00d1be5 0x3472149e5801a) (w 0x28460068ab6941f 0x13da3acc00d0eb1 0x3465344f7801a 0x1b2600686c89427))))) (q (q (q (q (w 0x2dfa42ec00d10b9 0x345b44a15801a 0xc960068324943f 0x5fa513c00d1ced) (w 0x3472f417f801a 0x28b60068e7a9457 0x1b8251ec00d1cd1 0x3435946e1801a)) (q (w 0x29060068ac68d67 0x13d2526c00d1d51 0x344f044f5801a 0x293e0068b7493c3) (w 0x2d3a006c00d0ed5 0x2f3a233c65108ce 0x101c2da83eb079e 0x29461e78b788ed7))) (q (q (w 0x19b252ecbf1163d 0x194448e4a5f820e 0x2c7c3138c3094c7 0xfac5818627880e) (w 0x2782533c40711f2 0x297427249e18186 0x230a531ca6311f2 0x1ec45338a739d1a)) (q (w 0x8f40304a678832 0x298e5338a62950f 0x200a533cb8708e9 0x2362070cddd01c2) (w 0x1e042384a8b8ca2 0x3ada3c0cd691216 0x2a5e20383eb1d72 0x20410f81390091)))) (q (q (q (w 0x11ca024c5b507b2 0x19443ed413993ae 0x282e505847093af 0xfaa480c6511201) (w 0x19444634a9f987e 0x2ae6328881c956f 0x298a55ec23f00c1 0x1e40304ac78c06)) (q (w 0x277e4ef847695a3 0x4e2572c6510f69 0x24e46ec4139818e 0x19c0304af582ae) (w 0x2c1e5bd8ca29603 0x46a057c1ff015d 0x95c3d8411b881a 0xc00480e29617))) (q (q (w 0x112404c8a76964f 0x29de2c88c7a8893 0x2e4077808f02ad 0x2ce61758774811f) (w 0x1dd431b4b3b8c72 0xc1c32582eb0dae 0x59440c46378ca2 0x5b43fb4b458f62)) (q (w 0x2d1447c881902be 0x2d7617586ce968b 0xbac5944b65865e 0x1f5c0b188189653) (w 0xe4401b4b45968a 0xe460f58992806f 0x13ba5b3c6550019 0x7fc6304b698dea)))))) (q (q (q (q (q (w 0x2dde6c782fc96eb 0x24d2380c4230e01 0xfc41f04b7b84fa 0x2e0621184be96ff) (w 0x24425cac8011035 0x2e5c5a14b9989e6 0x12bc3ed81630186 0x25746164b978912)) (q (w 0x314c279870312d6 0x30fc26f85311402 0xfac1d48eb71226 0x2df440e80c31cae) (w 0x129c2448ac70b3a 0x12bc4eb84a11516 0x24043978b1f081a 0x41c5cb49d79042))) (q (q (w 0x2b1c1f58eb709be 0x2c7c20684a11516 0x275c3fd88211202 0x282a500cab90e5e) (w 0x13140cf84df0846 0x24025843f0482 0x87c040805904d2 0x16d41ec85310a9a)) (q (w 0x2b1c2dd85b10092 0x128454584a70912 0x1cbc58f840d09d6 0x137a024c8211202) (w 0x161c4898bc90fc2 0x242c6b480490ae6 0x2a2c2448ac70b76 0x280455b89d70942)))) (q (q (q (w 0x2084480872f163e 0x160a024c72f0c0a 0x1594107803f191a 0x2e1c3988bfb0abe) (w 0x146421387250e3e 0x13cc2d885310f02 0x12242ce8ac71226 0x2adc459884f077e)) (q (w 0x1bbc6b4890b072a 0x2c7c2068049079e 0x128454588211202 0x2ae2025ca010e5e) (w 0x305c26f86b5020e 0xf3c377890b0096 0x280455b8049072a 0x2b1c2dd89d70ff6))) (q (q (w 0x10342508a8b0912 0x2084480872f163e 0x2c0c41040498ca2 0x124272404b8092) (w 0x1c1c35f8dba8093 0xf845ed847680b3 0x1aec35e86f1170e 0x2adc0348ab88103)) (q (w 0x12420c8ae50096 0x13411340499042 0x222025c3eb0112 0xd444b5404d84c6) (w 0x3ae46408b028113 0x18443038e07080e 0x195444e421f8092 0x131632a891a87b3))))) (q (q (q (q (w 0xcb226fc6d70659 0x2c0c703432d8d9e 0x1aee6da8c6a8d6b 0x308213bc65704ed) (w 0x10041fd8277069a 0x1bbe35a84070092 0x139238fc6571229 0xb545b546ef8dde)) (q (w 0x252c19642d585ae 0x18458281a90466 0x30bc31542d782b2 0x7fc1938193054e) (w 0x1814440890505ae 0x26640f086b50c12 0xb5e32b82ff0092 0xcb644c811716f5))) (q (q (w 0xb5c4408321102e 0x87c32b88d311c6 0x18f42b484e902b2 0x1904301871f0c12) (w 0x9dc02485f70dde 0x1ad4272840107f6 0x1c960c98e3485af 0x2b22397cd531749)) (q (w 0x161435a872f0bee 0x1bbe377804905ae 0x1bbc3c0c4071d71 0x182435a42d785ae) (w 0x208613e88988ddf 0x15c438f83951701 0x27ec3c286030ed2 0x205c60987970d12)))) (q (q (q (w 0xb5c3fa86ef1102 0x13a40ac86b50bee 0x10041fd82770092 0x238c10f88d309ca) (w 0xcb216bcb030cae 0x1904440871f0642 0x195c02486090c06 0x234c47182d7102e)) (q (w 0x1ad42fb821f0cae 0x9dc02484e902b2 0x2c0c272840107f6 0x814392832685af) (w 0x15c4357813b0302 0x163432084c918d2 0x308c2fb8cb9075e 0x276c20082771842))) (q (q (w 0x12427284e91c92 0x87c16b87850c0a 0x381a102cb030d6a 0x195448842d78956) (w 0x1ad632a8d7a865b 0x5d21c5c38b0409 0x190427586f50276 0x182377c04908b2)) (q (w 0xf8c37747258482 0xd3c22984c716e2 0xe9c1c582050f02 0x1bbe4ed8b1e87c7) (w 0x8141d383e31c0e 0x180c53043e38092 0x87c70384a71167 0xf8c5c183e3040a))))))) (q (q (q (q (q (q (w 0x240632a871487c7 0x9da4a5c6550fb1 0x129c1f5896b87f6 0x2e0c70382050716) (w 0x9dc2538e069333 0x81402483a91872 0x2f3a1d4c9990716 0x23f420383a907fa)) (q (w 0xe2c10f80491c0e 0x275e32a899907c6 0x26644eb86270409 0x1774190863e8c4f) (w 0x2a0449c85c31132 0x314c38386ff080a 0x13cc40b81750186 0x1f54486871f0846))) (q (q (w 0x189c46988e3120a 0x13ac1e781590db6 0x87c02483a9163e 0x195c4cc83e30912) (w 0x32b44eb8205095e 0x101c4b546278cae 0xe2c10284a70c4e 0x45c4ff462793ae)) (q (w 0x1904309818c9273 0x24e44fe418d8092 0x63404d83d90846 0x182c262496b8b76) (w 0xfb41a8896b13af 0x240298051080e 0xea41dd8e070c92 0xd341a48459094e)))) (q (q (q (w 0xf8c1028489043e 0xea63138999072a 0xf8e7038bb10091 0x9744b5cadd0d69) (w 0x16d42d8854907c6 0x1e0420386f5079e 0x87c0248e070962 0x189c4cc838b040a)) (q (w 0x195c44c42058752 0xe2e32b87f4843f 0x205a1d4c65711c5 0x181410243e38cae) (w 0x195c3ea42058c4e 0x41c4e283a88c4f 0x195c46949998206 0x27f404489e093fb))) (q (q (w 0xe2c1f186271332 0x12842538b1f0236 0x56427284890092 0x814275817302e2) (w 0xd2473084b08113 0x2bf461b411b8686 0x1b1c02680609403 0x3ac42618227072a)) (q (w 0x27844a5404d8ae6 0xf6474983ed06a2 0x114c320831b0136 0x164435a846508b2) (w 0x196c08d8b1b1402 0x276c0448e0713fe 0x56427284890092 0x814275817302e2))))) (q (q (q (q (w 0x1340c980368113 0x5c41ec83271052 0x2ccc2c8820502e6 0x116432082ff065a) (w 0x2f341dd84c70206 0x2242758c811b3a 0xd144ed83491872 0x381c02484e508a6)) (q (w 0xbc133804a806f 0x2b6418d89010d6a 0x19042c883bb006e 0x114c5998bcd1872) (w 0x5c41a2834908b2 0x276c6408d9d040a 0x13ac2728e070092 0x381c64088410112))) (q (q (w 0x5cc272804913b6 0xbe044820509d6 0xea436d84230e3d 0x1246ce8e49079e) (w 0x2d0c34589dd08e6 0x5c41c5899902b2 0x30c25584a704ee 0x8141f181730c4e)) (q (w 0x297424484a113fa 0x276c27284eb005e 0x1024102402f8092 0x2c7c196402f805e) (w 0xbc58f85cc806f 0x22653184c4809b 0x46e32a8b1f1211 0x138c0248b330d19)))) (q (q (q (w 0x1f6413e8138840b 0x81209cc655110a 0x25ac02442058e36 0x81412e82610dde) (w 0x2c7a102c40d0092 0x89e20682050a1e 0x1ad418d813907b1 0x27b41a8852f036a)) (q (w 0x4e630980490846 0x190409c86550cd5 0x122402485bb09f2 0x88a09cc51307e2) (w 0xa4405283270012 0x164409c89d68523 0xe7422c86f50b52 0x1a342298b4b0c92))) (q (q (w 0x134113802f09c6 0x143c0248585006e 0xa4209cc40d040a 0x1904152860f13f2) (w 0x16b42c884190bb6 0x1a34229845b08b2 0x13f4206850f09c6 0x12410285850272)) (q (w 0x2245e48a048523 0x192409c811b0522 0x1a3458d84531696 0x16140268037044e) (w 0x124102850f0ae6 0x138c2068489005e 0xbc253892e8273 0x4e609c80610832)))))) (q (q (q (q (q (w 0x2cb2102c9db0091 0x343209cc2050272 0x2212102c5db0f0e 0x89e32a87d9018e) (w 0x1afc32a82b91109 0xd5c11384750e0e 0x9c4305860f0236 0x114c22c8489040a)) (q (w 0xd2461c804d0952 0x126c5028049069a 0x141b84291894e 0x16dc0e7818d0a5e) (w 0x1ad408d81e10a92 0x164418d8bc90ac6 0xf645fa86410ae6 0x27ec25f81031272))) (q (q (w 0x122438186ff0e6a 0xe7409c8459068a 0x108c27c8037009a 0x126c50282910112) (w 0xd3461c8b4b0c92 0x124017834908a6 0x184c1134037894e 0x1efc08d84a918a6)) (q (w 0x126c502804d006e 0x192414880890912 0xbc2298c391696 0xd241a684a70092) (w 0x2f242b98bf4806f 0x46c5028b590c92 0x173424480491636 0x1ad2026c32d005e)))) (q (q (q (w 0x46e0cd81950332 0x1afc15d86551109 0x67c1138c530e0e 0x2d6429786490c26) (w 0x13e41c78385140a 0x1341a78b1b0dea 0x12408d8c4b1872 0x22401b8489005e)) (q (w 0x1244ed8b1f009b 0x13409c804917e2 0x1242898566809b 0x16ec563811b006e) (w 0x2261c78139009a 0x1ad20c6c6551211 0x2240c6854914ee 0x2b742dd8ac70272))) (q (q (w 0x16c4024804d0c86 0x24cc2e640898272 0x1342dd8ac7005e 0xc8c0ba418d80c2) (w 0x98435a85f30c82 0xe3c0c68d571472 0x16442c786f5069e 0x46c02480370112)) (q (w 0x13ac02685bb158e 0x180c70340378272 0x1814703404d806e 0x195c4824089806e) (w 0x5c04b8cd88237 0x135c2b282e3041e 0xd5c5e4851f007a 0x2574456890509e6))))) (q (q (q (q (w 0x12fc54087030e6a 0x108c23986ff13f6 0x12240448657073a 0x27f4026871f0452) (w 0x13601b8e070942 0x27f402680c307c5 0x381c25786270942 0x1e41f1404d806e)) (q (w 0x1360268061006e 0x129c16b8a5104ed 0x22cc01b80491c0e 0xea470384a70942) (w 0x2302026c037009a 0x2de2044c02f0cae 0x9dc32b890d0b16 0x12416b8e07094e))) (q (q (w 0xde01b8089009a 0x182026c17109d1 0x87c486813992ea 0x36ec67c819f0352) (w 0x1c0c35f86f10576 0x220406384770e0e 0x46c1ab86570c12 0x181c4fe84230c0a)) (q (w 0x63670386030e3e 0x8ec113ce8b07c5 0x195c47a818d0faa 0xea401b84e507e2) (w 0x67c4ba821e831b 0x1e415d8dbb00c2 0x5cc1f180e10102 0xd141a48d411842)))) (q (q (q (w 0x13941f888f5005e 0x1240c6803709d2 0x1c7c32b86091102 0x181408d83570c06) (w 0x206703860713fa 0x13940408415044d 0x20632b88f5006e 0x46e2c785851695)) (q (w 0x34aa0c6c6c90575 0x19543d9421f8a22 0x89c20c84e4844f 0x20401b89ff00d2) (w 0xa9c6718cda844f 0x16a42d686410c56 0x308c03085f70b22 0x10342098d47165a))) (q (q (w 0xdc02484e513b6 0x34a2040c2270102 0xdc02488bb17ae 0x204044802f0b9a) (w 0x92c6e48a0c844f 0x1f1c0638abd10e6 0x182470681d110e6 0x16b46e3862b1546)) (q (w 0xbfc11385910b52 0x17dc30287a10c82 0x13946948c590832 0x13a40ac85cd0caa) (w 0x204044802f1176 0x2b12017c049006e 0x108c25d403785d6 0x20621184768093)))))))) (q (q (q (q (q (q (w 0xbfc044c02f0769 0x28f457a888e83a3 0x15ac1e68bb2844f 0x22dc08d863c84ef) (w 0x177420e8aa30846 0x186413e85c50b92 0x1824439892d1496 0x202208dc02f1606)) (q (w 0x1f9c13681031bee 0x1cc44968a4b16de 0xbc4be86711306 0x46c445860910e6) (w 0x2c0c30c8aa31186 0x59c3e3426d8c0e 0x15343158e0d0662 0xc7c1908dc70fce))) (q (q (w 0x17743208b8b05fe 0x222c01782eb0d9e 0x46e58188c30236 0x26ec211826d116d) (w 0xbc30c8aa30236 0x230c2798b031186 0x181458188bd0c06 0x46c56488be8237)) (q (w 0x1534256426d9606 0x17dc32182191b8e 0x22ec558826d0bf2 0x2c0c08d88bf0b0a) (w 0x58c649411b8f0a 0x9c45d342198182 0xa460b1846c84db 0xb5e2d382eb0e89)))) (q (q (q (w 0x11ca171c6c90a35 0x1692196c4930186 0x34c4ca437184ae 0x7e60fc86ca870b) (w 0x1ea1c5c1631685 0x454088835d04ae 0xe2c23b8c99066a 0x11da1c7c0c302c6)) (q (w 0x2ce431a43a9970e 0xf8e18f8cb487b3 0x1f9a232c02f12f9 0x93401b446d82be) (w 0x12ee6528982895b 0x133425f83a319f5 0xd641a989fb09a2 0xe743c68983131e))) (q (q (w 0x142428189ba86a7 0x5e40be856486b3 0xd6419c83528747 0x1cc41d184230f1a) (w 0x16d21a9c39d1306 0x2aec03043598816 0x131633787888747 0xc601880dd1351)) (q (w 0x55c266c67108c9 0x144664c88d289af 0x38522b3c8cd02d9 0x15242db45a9863a) (w 0x17de39a87888b9b 0xf662ba864f07b1 0x862313c2ff0769 0x2e7c46b4219849a))))) (q (q (q (q (w 0x5cc2768489095e 0x86445a87c90812 0xbc709880b00f2 0x216c43a81a905d2) (w 0xba450a866a8433 0xba401b44ed90b6 0x193e05482928c93 0x12b210cc21909d9)) (q (w 0x24c33144ed8cae 0xadc15d82990cb7 0x94436b86bf0662 0x19be01b864b04aa) (w 0x1c8235ac2990cc5 0xbc17546c783fe 0xaec11d80e08d97 0x95c3d1892d135e))) (q (q (w 0x233417486cf066a 0xbc1758875005e 0x17e62fc86408db7 0x1b6c0cf823f0431) (w 0xbc17480370486 0x1b6e2ee85148433 0x269c13881fd05e9 0x1bbe0cf81bf056e)) (q (w 0x18fa38dc2e90d89 0x2ac238fc31b16b6 0x17ec694478583fe 0xbfc00686410912) (w 0x233417586cf0662 0x38fc35882e911a6 0xbac367872103ee 0x90c019821905d2)))) (q (q (q (w 0x1582006c02f0e36 0x1c8417f81e115ee 0x1e2436787350662 0x3446784f305d6) (w 0x234446a82e9005e 0xcc10c88d30f0a 0x349c07685b2801b 0x7840fb85610ae6)) (q (w 0x1e2439a8033047a 0x2a6410c88d3005e 0x233c27982eb0d9e 0x181401788d105d2) (w 0x23543c2800d11ae 0x3610c88d30066 0x8f2076c5130cd5 0x86446985ab8b56))) (q (q (w 0x15b42d68aba8e37 0x1bbc120478583fe 0x27c431a82ff18f2 0xcd436786d1139e) (w 0x193443a82e90486 0xcc0ff856d0ae6 0x1c6c3c285b68ddf 0xcc0ff856d0dde)) (q (w 0x1b12377c21911a6 0x1e36174871b8486 0x5bc73c47bf847a 0x22ce17589649083) (w 0x1e3467089018a62 0x35f437787bf03ee 0x234c01980ed0c9a 0x3b600688d90432)))))) (q (q (q (q (q (w 0x25f2377c2430c91 0x257417147bf935a 0x192427987890a62 0x7fc0fb88d119c2) (w 0x235401786ef047a 0x3410c88d30066 0x22d2006c0ed119e 0x90c01b40ed880e)) (q (w 0x8f43c688d685c7 0x13e40ff8aa70c0a 0x12f2006c033001a 0x10ac1a0810309a6) (w 0x9c413f844705fa 0x1cac37b85c50b86 0x187c1c085410e52 0xe5445188cb0c42))) (q (q (w 0xd042ee8ac88683 0x26dc529893d11ae 0xccc36786d30c0a 0xc84121802f0fd2) (w 0x2e3c0e28d1705fe 0xba438f8ced0d62 0x144c27888d510ea 0x1614019856f154e)) (q (w 0xd0610c88d309f2 0x16c412185311281 0x251c469442b8b6a 0x1ac07644d38432) (w 0x1524133899d0f46 0x134a076caa709f2 0x134e01986b10636 0x216c26980ed1a2d)))) (q (q (q (w 0x2a9c10c88d3001a 0x13e4019834103f6 0xbc174862681db 0x106452087a28683) (w 0x216c10c88d305d2 0x24022b7c02f001a 0x1bbc2db472b805e 0x35f42b7872b0f1b)) (q (w 0x3b410c88d311ae 0x3b65538605005e 0x26740fd81d909a5 0x234c0198ab11722) (w 0x22ca395c0ed0432 0x9fc15b48b39afa 0x1dc12382451956 0xa5c119851b00e2))) (q (q (w 0x153450386b10352 0x21d429888b311ae 0x1ab446a821911a6 0x1e244ae864b0d7e) (w 0x1e34006885b116a 0xcc0f081fb0467 0x15bc395821911a6 0x15bc39582328a9b)) (q (w 0x153410c88d319a2 0x8b432440ed81da 0x3b6076800d10b6 0x8ce18d85fb0c81) (w 0x17342a386b1069e 0x163c2c88e45119e 0x1bbc2db85b50a62 0x234c46688750066))))) (q (q (q (w 0x23442b788d50432 0x216c076878912ba 0x281c46b454d801a 0x21d429888b31c8a) (w 0x257442d88d50432 0x15343c6800d0f12 0x86446980ed11a2 0x1e3446940ed8ade)) (q (w 0x18fa2a6c56f0432 0x10ac2ee8d7d1c4e 0x8cc35845cd85d2 0xcc2e688b30b22) (w 0x235c2a485310ade 0x864469854d0a8a 0x17342c788b28467 0x151446b8233069e))) (w 0x233401985490a8e 0x14c42b7821911a6 0x2338a9a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073959),(6,1089988769783078998),(7,657604719695413264),(23,129),(24,6752269527285920596103),(25,117660227911766),(27,8590327840),(34,1058470171944501387),(36,12765664863547799822362),(37,71636529590043332133920904),(38,14496800913),(44,1544797898066550806),(46,62871669612204502599942280),(48,1425454),(50,2535600817311215543840439949131810),(61,193138595101796551330933850118),(64,12618090910408099020822),(66,53199082463666751790989448),(67,13356005721448724906026),(68,491552),(69,72846488553454369890590864),(71,86448526675461624815624211),(72,1704025),(77,14362820694),(80,98416425255046),(87,71032730812568866141888668),(94,9187325328253854843050),(98,7600743172038122463310),(104,9298240006262598221958),(107,9335169527060830093465),(111,8486344547104015343750),(112,117659959230487),(114,117659959230615),(115,12618090910408166268998),(118,8929188015257592791126),(121,76473524289237686874153167),(127,1085492868750647441),(135,117570471193471488694116358),(140,122407096840672632358789126),(141,1139547611097399374),(143,1825580289944514897476308764278790),(156,129205166981166),(160,76471494841104117466824848),(162,959370085461631116),(166,1026939476524662929),(168,139104932765884),(169,136904500150432),(170,16174522513),(171,1288047087694594070),(173,1080949682677350433),(182,125354862911633),(191,576527280341049432),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,170427993694230),(199,99515601338502),(206,111829881547431942942285874),(209,2089335797133173826439968242941962),(213,8412701705241391390923),(215,10847144907794660253702),(217,788223404620783751),(220,9335147004664647131343),(224,1035937327380496551),(225,1035927981128999046),(228,7302553858654636807934968194465862),(232,1548320),(233,136905372762272),(244,1121521666105155729),(248,10994520702001000833034),(249,10994736874783114616842),(250,10994736881380184383498),(252,129204361732241),(257,1058470170803527819),(258,74962403921718345767469234),(259,120410080764043),(260,1053944578930204810),(268,117659958911062),(271,1139547611366039768),(273,61661120465599488792330378),(275,86446239720617418101612566),(281,8929264580849304600662),(285,15302074513),(295,1053957225595887754),(300,2271877479334687806636249575604240),(309,131953275027600),(310,1396214296614461471),(315,8707921672962785812686),(321,282270278373146871828672757766),(327,1094478076094660755),(328,4722636729085937795097),(329,1089971177462849682),(330,1089973376486105234),(338,16980025523),(342,1121522215793639576),(352,824257149844930711),(360,6936818045462168944774),(362,9187505471138766872729),(363,576522881690370096),(364,32040297801453765893636102),(365,136351858475181),(369,11879317536),(372,14362001441),(373,3383424),(388,16174932128),(395,2515266397298923014271456770277404),(402,4722884429816101527578),(406,12618117929806504124441),(416,14362845270),(425,316950433232153379682829066271),(428,1085497266461343889),(431,12027664488512367419398),(432,12027736546106405347334),(440,13577380161132188794897),(442,70730646931632093517660294),(443,139104597409853),(446,11843327642267988451354),(447,13208332681419164295238),(449,132506990485703),(450,4722758326275943948314),(451,1049465170840576134),(452,7416487435122425118868),(453,1288077324264357913),(455,255944015925117849386679486360004447275060946335424537),(456,4722848400468722704410),(457,1049431081818857606),(459,138554572284025),(463,16980541613),(465,129205167063086),(466,12175256455500821782538),(468,1932092074401251350),(470,1085496717511073962),(474,8590426144),(475,71032730812578761746538634),(476,138555110064257),(480,511805950012342414503751356693258778845218),(488,7674768884197953249416),(492,563013732679901244),(496,1504246261309063238),(497,139101979762861),(500,114363102478407),(508,247613398288011824690650169360),(510,626472622171585122908306514120),(511,1026937277300465809),(514,3547423),(519,111830250545370408986271794),(520,307042983687456028022492430370),(522,125358554357905),(523,13429788193594314154028),(530,1058448728716075162),(533,72846488431803298042773536),(534,12470512453668838203410),(536,100949254004974105169363023),(548,16617236416925606785221221818539524102),(551,33067857343278268256500813882572209388418291269666),(559,85771570913311),(561,68723436552224),(562,428),(563,4612167953620597465117),(564,119857237147681),(565,10470228001),(566,927827290380050463),(568,1540279456911474758),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(572,75264524660114467851730974),(588,297135835857880420980431011864),(590,68916704763853643288092819),(591,1396172513025007638),(594,981872689965383758),(598,70376327864352),(602,13356379571894910541866),(604,1558296054712647754),(605,576524531696025650),(606,1558296054712582170),(607,1558295504352788506),(610,576520133112578090),(613,120410617364555),(614,287),(615,1139547061408858324),(617,76473229024210326148939862),(619,17594266632214),(620,12765628834750780792858),(621,1080992561818869790),(622,3813882065134531181969828853543102339344777250),(623,238048294338592),(624,120410416308363),(630,7583686688),(634,4722911480553876881456),(635,4722884455657577725994),(636,16242262243),(638,15705358563),(639,1859799),(640,487304290122605574901487157182466651111458),(648,11806997188738197872672),(650,1693419988130340967),(654,13208805619304965660710),(661,124807925784691),(668,6973711533059362496566),(672,13282160193960348811304),(673,13282196226605859799080),(677,1121528814205796553),(678,8929269084448931971158),(680,1117024664621465800),(681,1080992019110232232),(682,1117020816129196200),(683,1117024664621220008),(685,109412398870107956041179215),(691,963856642188910678),(695,1089988771595075670),(702,125358285881497),(703,4192710258614144095408718211193115768867061794),(704,14905473674646081077292),(705,13429788193594314162220),(708,113259361976353),(713,1103514962096447634),(714,1135039063399416012),(715,1080994218401956012),(716,1135037413930401964),(717,9298240006267967209642),(724,7896057746692873887830),(725,1085497817961980074),(732,1135007165749575709),(741,1103515515208163498),(746,122408203798455938494070850),(756,13724918087124272185396),(757,623994626214584604382704558251),(758,921139219441970303187357696050),(763,2973824),(764,139104932561077),(766,1135043461982863577),(767,9335169527061702738093),(768,1117027414004367540),(787,12684623904),(795,2535600816101810032318700660940834),(803,846779546028187787),(804,117656334811184),(805,3539072),(807,1089987120515678387),(812,14351864145614343323654),(813,2312442300355490579888528234397719),(814,14499438098204019736582),(815,14647012050793696149510),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,8053899350),(822,2029313002488157388822),(823,2596430713752214895134958768373792),(824,3514655),(825,3547451),(826,1139543212648112304),(827,837768498281513018),(828,8892380107599735521449),(830,3514649),(831,3547417),(834,3416349),(835,3383583),(838,132506453704864),(839,1441222257086529583),(840,14499591230488700059682),(841,14794739135668052885538),(842,9298001285247925452954),(843,3187015),(844,120406859243667),(845,10884029392041627942946),(848,11031603344631304355874),(851,16174547089),(852,1769505),(853,3481903),(854,3547439),(855,4949502225542595383057993164087451),(856,963869287847886934),(857,188030850195478),(858,2312442301262406305528384630046738),(859,108207346902780901425987614),(860,119310971953353),(861,8634058125577939419307),(863,3547447),(864,1085496716705767594),(865,3416379),(866,8120565792),(867,11806974655902627397664),(868,401447),(869,413),(870,80273610948638),(875,3547457),(876,14647165200672710262850),(877,1693488158186807399),(878,1117005965338992671),(879,1035908187906162790),(880,70376865202264),(881,15052993570294320398402),(882,76171477310752275358351477),(886,851278747542053002),(888,3481935),(889,1950088878576943126),(890,125358889861273),(891,3187027),(892,11585257889863274291250),(894,13208413754460270772294),(896,4722884447410435317786),(898,1396179110094872614),(900,14496800921),(902,1053958323832209555),(903,132506990280809),(904,3514715),(905,1080944184179867760),(906,1116972981198831736),(907,1053922586415644778),(908,549957784193497929607120731413282958934050),(909,11879260192),(910,70372771102752),(911,1139540460647653546),(912,1441248099435544608),(913,1139544862251368657),(914,11409866798),(915,108505815239912319534039088),(919,75264524664632914107597007),(920,3416427),(921,1134992876326101023),(922,3481963),(923,1612416773058781222),(924,1058472920723611783),(927,15089999657227509891106),(929,136355885244595),(931,138548934582302),(932,8486322008206566809616),(933,129206576603341),(934,1058471270986408136),(936,1135043453391888414),(937,73450656103665879947215002),(938,9298244509318174343337),(939,8965964399368870273158),(940,563012083009585200),(941,1441222252254461969),(943,125358822817999),(945,175930249535536),(947,8892168412026620747834),(948,1139544862251368652),(949,596757829582484924594896044208),(950,132502896582791),(952,10551929453568162258970),(953,111227595520068409375907920),(955,563016481593065532),(956,4722762847470307696671),(958,576508584750628889),(960,16175112399),(961,1117027414004408500),(962,8892389113699277168815),(963,1859767),(964,3473536),(965,1026919682832433320),(971,86441553801710807428620317),(972,61147023406922231373257586619848196130),(990,810742502202212376),(991,2744448),(1008,1121529362820833482),(1023,623996742093032377856596467912),(1024,1139547611097038878),(1039,7600900817820719300686),(1040,8855274888140710928435),(1042,819735405792378934),(1044,102265051635847),(1046,927821796849270862),(1048,14315123807345938333762),(1050,981883686357368922),(1052,7822338331537795268742),(1054,1441249196128043040),(1056,132506453254297),(1058,1026919683100868776),(1060,918844286824349742),(1062,891425031574052344718489354278),(1064,1135006073687965820),(1065,113261911916591),(1066,139104597401805),(1068,132506721845393),(1070,576493741612023834),(1071,139104597450957),(1072,1441220608355901472),(1073,14315123789751940145186),(1074,14905419600110645796898),(1075,842269349062525062),(1077,102816485294234),(1078,1121521666105155791),(1094,8486186851289478258711),(1142,8855473083357954695207),(1168,12618090908207934595091),(1169,196819561537603),(1170,73148424788390306394046624),(1171,13893189713),(1172,13893189833),(1173,1441222253462421533),(1174,3440768),(1176,2629919),(1178,3209981194294905790490),(1179,10470162465),(1181,129206509478033),(1182,3449209),(1183,3088705),(1185,1085480771773603887),(1186,927825091356794911),(1187,139104396075196),(1188,128106997817542),(1190,13872496542763753201752),(1191,9298276038911934242894),(1192,1080963428250878096),(1193,70376865300568),(1194,130872677099391715593420822),(1195,2170465435547780508135207559380998),(1196,3383611),(1197,68722698223645),(1198,3481959),(1199,4722884455657577693222),(1200,1441220607819079721),(1201,544999334170386520),(1203,8053997654),(1204,129207314825423),(1206,113813212455110),(1207,68727597850712),(1208,563012083009781840),(1209,108202661326189092844003375),(1210,129205167055014),(1211,11142297321521979711530),(1212,10551803340134145040406),(1213,96723363809133164656713760),(1214,3506304),(1215,70372435574806),(1216,1080949679992578107),(1217,3408000),(1218,96722109052218387995254816),(1219,120410416398475),(1220,1094477525801844870),(1221,13893157009),(1222,38690090862199362336251929),(1223,4722848418613416312911),(1224,1703969),(1225,576493191252230170),(1226,576478346570055702),(1227,132503701938349),(1229,2629947),(1230,1139543212648366288),(1231,125359023718554),(1232,132505110650929),(1233,1139543212648317130),(1234,1139513522008596634),(1235,963850593868234838),(1237,1139543212648112288),(1238,3514703),(1239,3449143),(1240,76473450479738995181469900),(1241,68723436568618),(1242,707150362641645626),(1243,3383643),(1244,2580767),(1245,576524531696156754),(1246,1062978719843836079),(1247,576493191117930525),(1248,13893214368),(1249,125358218412185),(1250,120410416455834),(1251,125358218387609),(1252,125358554357967),(1253,10551785325185745502233),(1254,576493741612089370),(1255,3383607),(1256,132506453729440),(1257,2629943),(1258,1825612478804273427332050008104978),(1260,10551803352778528759833),(1261,2072805),(1262,3449175),(1263,1292580927314640918),(1265,1085496717980852429),(1266,28455182449),(1267,1080943082922696735),(1268,2547999),(1269,1769553),(1271,129207314825421),(1272,3416445),(1273,16980418748),(1274,1058448728581857446),(1275,500184299868763656465291255862),(1277,3416411),(1281,238047958712342),(1284,1053937981860438171),(1287,563012083009732650),(1288,4722848401019082522671),(1289,576487143736950822),(1290,66528037167136),(1291,127005875364010),(1292,8486484121853924925523),(1293,8929260079443331440723),(1294,138548934582331),(1295,62126433886240),(1296,1035930179346415677),(1297,1089973374874959933),(1298,86446276168209071780134943),(1299,623996742129952887596410413144),(1300,13208413754460270542886),(1301,9298276038914215903320),(1302,846820508149126327687409426454),(1303,819754099772031030),(1304,1053905541636317214),(1305,1089999759597133854),(1306,102816149790859),(1307,9150670557827942449320),(1308,132505715417264),(1309,3481969),(1311,10551929440373620023313),(1312,70371898556433),(1313,127007553347719),(1314,1441222252657115153),(1315,596758434119240261596547211430),(1316,11745411121),(1317,3449203),(1318,846824135369716858559388114966),(1319,4722776342873476685846),(1322,118211460325511),(1323,833263249520951440),(1324,563013731270230048),(1325,8486484158686758821927),(1327,27505091709235301881978902),(1328,1089991520709935306),(1330,131949046661206),(1331,1932092624492609558),(1332,7651246166),(1333,102816753819802),(1334,8412557572458780418214),(1335,102816149790893),(1336,1396146124410445865),(1337,133054732320785),(1338,8633918497494601515146),(1340,2028404384168011861222355525255174),(1341,729121),(1342,120407060537427),(1343,702640709861367836),(1344,3416435),(1345,7651115062),(1346,1035945575932575878),(1347,11812552750),(1348,114363102060679),(1350,13651153631026661179442),(1351,117570471175457090184601610),(1352,1053944579131490442),(1353,80273610948654),(1354,1445688469694529562),(1355,1121528813065019599),(1357,120410416455878),(1358,1085492868750647503),(1359,9298244509318241714383),(1360,118211325395022),(1362,13208332681418425950255),(1363,16242229475),(1364,1089950282311917599),(1365,129207784136843),(1366,129207314800838),(1367,13872528070709923864664),(1368,1139543212648317098),(1369,104576695600647841765384221),(1370,9187505483232589357201),(1373,129205167063215),(1374,11812519982),(1375,599233709255209296722970951818),(1376,16980541501),(1377,16979501117),(1378,226507985649696),(1380,139104597450987),(1381,13651108582383788974135),(1382,1121528812259319953),(1383,7505115550093248009750285254524978),(1384,11677589535),(1385,4125806661722910743014263376384913609589063714),(1386,83568722632727),(1387,16980082805),(1388,120410617634963),(1389,120410953343115),(1391,133048558018607),(1392,103915594293418),(1393,12685009069),(1395,11745444009),(1396,96218408771723),(1397,11585073225236054728730),(1398,14942159963120948469778),(1399,1103514963975757970),(1400,132505044328583),(1401,96218610188433),(1402,86445058993852977741291542),(1404,277331515939597768003812868140),(1405,139104530112700),(1407,26599578080272879938953242),(1408,11677196305),(1409,16175005903),(1410,131953073455153),(1411,68916815340722098231640220),(1412,131951059410991),(1413,1089950282312196145),(1414,14020088508102268911676),(1415,13577366650333239574576),(1416,3449191),(1417,127008023109834),(1418,129205167054897),(1419,74962293209726508034818248),(1420,1103507267595632840),(1421,125358889951436),(1422,851282596235452572),(1423,136904500256972),(1424,1441222257891827744),(1425,7626810007715158032282968411603056),(1426,114363102093451),(1427,117657945956491),(1428,576522881958805552),(1429,2028404386284037923462673126735878),(1430,132506453704913),(1431,1094477526070542490),(1432,1646752),(1433,139104060383445),(1434,120411087610058),(1435,1441220604195110944),(1437,576529479028670524),(1438,819734300642893855),(1439,819750799357165599),(1440,851278746333962378),(1441,10551929440923711389721),(1442,16241279009),(1443,626472622171585122908977684688),(1444,16617114724944771795730637837180223498),(1445,1053962723422486732),(1446,175930249314333),(1447,104576695564619044209549341),(1448,4612231017210124402720),(1449,1080982672120594589),(1450,13356005721448725102666),(1451,113650834045464184061886496),(1452,73148646149317541506957516),(1454,2629760),(1455,100617059377297),(1456,1139539913509396685),(1457,118761148645521),(1458,8590426160),(1459,139096341807136),(1460,1026935077941280921),(1461,1026919682631098536),(1462,13959930001),(1464,16174932166),(1465,8194979881215310306588647251050566),(1466,8671005645374336917638),(1467,68915671624570731549229210),(1468,139104932954329),(1470,13758603409),(1471,1504317179809054790),(1472,12765664862997775466522),(1473,16174932170),(1474,15906570445),(1475,3514711),(1476,139103993028781),(1477,139104932552885),(1478,927841588460568607),(1479,8929070911221921120426),(1480,1139543212648169648),(1481,1445725857251131480),(1482,1139543208419590174),(1484,9150638968851158327395),(1487,4464621029226359152672),(1488,247605539200129040543652315146),(1489,132506923425997),(1491,1396163716932059167),(1492,34760011924705551143452694),(1493,132502896590993),(1494,139104395829436),(1495,9335137994165783691452),(1500,139104530301141),(1501,131955220676655),(1502,14698102867),(1503,14697521179),(1504,1058449279075868826),(1506,1090001416650145997),(1507,9335174029561348923596),(1512,9335147007963584700620),(1513,139104597008541),(1514,9298240006267967471818),(1516,14698561611),(1518,76171182131347190535807180),(1519,12765709898993713274909),(1521,139104396075189),(1523,130306826453197),(1524,103366643630131),(1525,103366642786331),(1526,1139544862318100653),(1527,623994928667413969166757707983),(1529,130305953980587),(1530,1139547061408858329),(1531,129207314809039),(1534,911198831170329092483483123760),(1535,810742502202146832),(1536,222108463186019),(1537,1085496717980950733),(1538,1630361895557636173),(1539,13318999609771288756258),(1542,8929066404872709161106),(1543,1139543212648243401),(1544,1085497267132694729),(1545,8855419025868774957083),(1547,1090000317138518221),(1549,1089991520709894349),(1551,1103511116020621519),(1552,76473745650166571388731592),(1553,9335174027361922941128),(1555,15089945614031377539106),(1556,13208413748962376736809),(1557,128108608487631),(1558,1612398074985767010),(1561,130306088231117),(1562,1058460275534569670),(1564,9335137998015148269772),(1565,9187577559522083152025),(1566,86441553801713007995387935),(1567,9298244509318241714379),(1568,132505044304017),(1569,9335147000265996673211),(1570,127007486197895),(1572,13355924648406880313355),(1573,1139547061408899277),(1574,1067478470241165512),(1575,626472622208523650349258932396),(1576,114363102470279),(1577,12618090910408166268950),(1578,8929066404873044705419),(1579,1085495618804785327),(1582,981904030141407378),(1583,9298140900131283918875),(1584,1035927981598785670),(1585,986403781008269466),(1586,109413152407687),(1587,8892366589104003604614),(1588,14698496147),(1590,132502896558225),(1593,1053962173465280650),(1594,13892845713),(1595,128106460790951),(1596,103366643761299),(1598,11745443879),(1602,13651113095330338922551),(1603,1085481323207401670),(1604,1103514961828012178),(1607,9335169526511208620205),(1608,623996742093032377856596500680),(1610,70730646787499311108415622),(1611,3367548648892260790728930442054176270729756678),(1612,175929444130848),(1613,8633913996643820191879),(1614,96217066455174),(1615,1058470171944542378),(1616,1666447868322136114),(1620,1396179110363324454),(1621,29922832695026112912244742),(1623,981863889644150815),(1624,76171182131347188388020378),(1625,1135039612953682121),(1627,136904500175008),(1628,1058472370632253579),(1632,13651113095330943262770),(1633,129207784546474),(1634,9664323631),(1635,13825605679),(1637,111225898279992691517685777),(1638,12617969311018801094687),(1639,927843788289327131),(1640,1085496717980573866),(1642,13577366650333306880080),(1644,163425616307353245215308726278),(1646,851283145722814619),(1647,98967590600734),(1648,9298244509318241452204),(1650,6862837339606898417691),(1651,102816082665626),(1652,102816753819818),(1653,101716571013289),(1654,76473487157030168680571050),(1655,837765749569536138),(1656,927843781712404511),(1657,1085495068847669424),(1658,8043744286519219970071),(1659,37783396502000237560561704),(1660,12322906976431257542726),(1662,73148645725928042867335277),(1663,1139547611231781052),(1664,7600878270131204579382),(1665,8486321992267675230262),(1666,96768768680071),(1667,127005338452103),(1668,1058470170803527855),(1669,1058448728514551943),(1673,16980058293),(1674,1310809),(1675,9335137998015349260457),(1676,127005405601927),(1677,119857237680263),(1678,96768768532615),(1679,13577348635934797389872),(1680,13577348635934797389871),(1681,1085466478122246174),(1682,914332989407846546),(1684,132506453737684),(1685,9335174032310597877976),(1686,1441218404366417937),(1687,120410617634973),(1688,1139544862318485692),(1689,13355929156955920621615),(1690,13893189777),(1691,9150422813659485626426),(1692,83568655515672),(1693,9150548930945954291766),(1694,1117024664621293736),(1695,623996742093032377855321178280),(1697,9298212923638247186507),(1698,76473561182725833286451372),(1699,16174948399),(1700,15503081502),(1701,15637799081),(1702,1053962173465305226),(1703,1026938926500774048),(1704,9335156008563756302517),(1706,1080994218401956011),(1708,6863008500583537827867),(1709,13208386729564038815782),(1710,129207314800794),(1711,1049465170437791912),(1712,623996742093032377854448730280),(1713,8412539555311223431340),(1714,8633913992795529773191),(1715,11812593703),(1717,614091105974070521880817033383),(1718,9298276032309361516649),(1719,131953677172822),(1720,76473450479738993235148974),(1721,114363102445643),(1722,9150675058121249792105),(1723,9150639029324163661929),(1725,1116991675178483832),(1727,13355924648408021327914),(1728,1035945026109628550),(1729,981870491076845706),(1730,122406174435908355400917019),(1731,247606446115881703097323814922),(1732,13651113095330339184727),(1734,124806650757288),(1735,8412557571359201657000),(1736,9298249016208954138736),(1737,1067478468093370536),(1740,8043694750228364476572),(1741,103367400738063698075312153),(1743,13872528070710125273191),(1744,1094478076094898346),(1745,100617126535303),(1746,103367622207080622914215958),(1747,9150548947442387714200),(1748,13577871088677286715496),(1749,1878064824006230066),(1750,626472622208523650349258932401),(1751,9298240006267967332527),(1753,6752197464743073595422),(1754,114363102224523),(1755,132506722099376),(1756,1035941169831927838),(1757,1396179110363324438),(1758,8375664084311025746090),(1759,1139513522210095258),(1761,1053941280395296874),(1762,13208332681419566997542),(1763,927840490828922958),(1764,8486430115490425069607),(1765,981870484633411611),(1766,1035945575932575883),(1767,8486484121854260568154),(1768,963853886832238615),(1769,8633913996085943459883),(1770,85768014356507),(1773,963872585039691799),(1774,963870386016215063),(1776,851283145185796126),(1777,1035926881885814886),(1778,128652524994607),(1779,9150620988537844391975),(1780,133050571571247),(1781,1085495067438088337),(1782,1094476967924981783),(1784,1396163716931960863),(1786,129205167055017),(1788,1058448729051619463),(1789,11806492730052850343968),(1790,1441222253529522201),(1791,777516413555760094553181634604),(1793,9298240005716868702286),(1794,11807051242930184871984),(1796,1080965627274166416),(1797,126454038577185),(1799,9150688561780017922200),(1801,117657408553007),(1803,747805852612901954708832616486),(1805,71031291808897980798419078),(1806,846779546430816403),(1807,226507784413232),(1808,10847144907794660253719),(1809,1080962878159519856),(1810,7627097173532180577970737516093488),(1812,111829881506892948957519927),(1813,1914089222441812010),(1814,129207314800787),(1816,9298244509318241558704),(1817,132506923524303),(1819,8634058125025498710151),(1820,1049464069583937707),(1821,1067482318263410859),(1822,70730646931628243549544618),(1823,127005405601961),(1824,14698496027),(1826,108203104088588605979025455),(1827,8892294512816187367510),(1828,14698537165),(1829,96768768688167),(1830,126450682945583),(1831,1067482319001608397),(1832,931005871798895159291025457210),(1833,1026940026079535257),(1834,138548129792079),(1835,138552290705532),(1836,131951059927087),(1837,8855473044873370263623),(1838,1035941170838364191),(1842,76473708765689469635887285),(1843,1117005966950203423),(1845,8670987639219748421766),(1846,8486466158036507517062),(1848,11585046203638290464813),(1849,9150269686874108518416),(1850,9150548933144977547322),(1855,1310801),(1856,76171182140359338062487722),(1857,842273747645841542),(1858,1080977167783026705),(1859,15052930516600733884422),(1860,247610677356250354299502420008),(1861,1080943082922958879),(1863,11584825526706189361181),(1864,11585118260681968443421),(1867,837748700830187551),(1868,927843787483856927),(1869,119857236893723),(1872,1360149213027319846),(1873,56829527456619355599091873626943315990),(1874,12483747926),(1875,109412029908202684592807978),(1877,203417369329699),(1878,1085468127255675049),(1879,132505043869767),(1884,16175112400),(1885,1089990421198299282),(1893,9335142497765746729169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b43c4895d0a39 0x21d40d4854d0a62 0x216c2b78233119e 0x1312006c02f001a) (w 0x28e469440ed873a 0x23342c78233869e 0x190c2f98e470be2 0x864469800d0c82)) (q (w 0x2cb421543418682 0x16da262c8cd05d2 0xcd43d1824301fe 0xd3c2a78b5d1a5a) (w 0x17c446b84c50b1e 0x233417485dd0bde 0xbc006821911a6 0x190207fc34110b6))) (q (q (w 0xba428ec02f0c4e 0xbd207fc6b101fe 0x134c6df85459412 0x3fc0c982890636) (w 0x3fe1a08033001a 0x235a1a0c54505ed 0x33fc2ee85f1098a 0x3fc18f859117da)) (q (w 0xcc006821911a6 0x2d745a640ff805e 0x131646c802f05d2 0x134e0ff860b1ac1) (w 0x34b2262c0ff0989 0x1fa42b387a316ba 0x131601782e9098a 0x21944ca8d8512fd)))) (q (q (q (w 0xa0a2a2c861066a 0x187c01e80170bce 0x24f40ab82b90576 0x1b3c3698687139e) (w 0x20bc4658ddd0a8a 0xb7443a82e91146 0x2364017800d0b76 0x235c298803301fe)) (q (w 0x2d343f445459016 0xbac3d186cf0ace 0x236401782e91482 0x13142a2454d81fe) (w 0x134c11e44c591ae 0x342628061132e 0xcc10c88d301fe 0xaea269cd4b098b))) (q (q (w 0x21d40d4854d01c2 0x216c017864b0d7e 0x234c2a488cf09a6 0x32262c4c50432) (w 0xba417184c50c06 0x1b1446b44c5805e 0x90c00682e90c06 0x134e0178648801b)) (q (w 0x134c12588590f45 0x34262821911a6 0x1516017864a89a7 0x2aec2a4c5eb0479) (w 0x86446980ff098a 0xcc269885b001a 0x108c1ce84be801b 0x21dc439887f0067))))) (q (q (q (q (w 0x2054019881881ff 0x2d5a10cc809101a 0x2612262c6cf0eca 0x2abc43e44d3805e) (w 0x10c22a6c8850ca6 0xfcc37144318f7e 0x2c6c58143f387ea 0x182c27c852e87eb)) (q (w 0x434182885c8a9f 0xbc12b871c8acf 0xcde01783368adf 0x25f22e6c02f0e39) (w 0x24b22f5c35714ce 0x17c64ee85ef805e 0x4c108829d14f1 0xcd404780ef0396))) (q (q (w 0xc1c59d40ef81e2 0x130c69284c68397 0x17ce0af892a853b 0x13cc5258ad70b89) (w 0x15c4017890d125a 0x9c448a8aa700a2 0x31e417a8da10e26 0x6ec16881bd120a)) (q (w 0x108c27989ba8c7f 0x4ac469891511c6 0x185430785dd005e 0x7f448686410e26) (w 0x6f4482863f03fe 0x388a31fc1bb05a2 0x18fc358c31b063e 0x10744dd463f8362)))) (q (q (q (w 0x243438984f30156 0x241417e842503fa 0x265423789ba8ddf 0x166c48684f312be) (w 0x57c377810305e2 0x245c48a8d91102e 0x1824307878711a6 0xaac30a87f5005e)) (q (w 0x23d46c78e230632 0x18fc0dd81b1033e 0x6f657181bd120a 0x166e3fa815f102d) (w 0x1bbe0de81bb05a1 0x1cae09081250e25 0x6f40fb82c305e9 0x1e3602782f48f0f))) (q (q (w 0x234c1dc87011229 0x135430a86090c1e 0x1e34389812b11c6 0x6c447a87871b1e) (w 0x40c0de863f1232 0x6ec377872b0fea 0x90231fc241037b 0x292c56746ef85da)) (q (w 0xbb44968c4f0f0f 0x1e3613889f50472 0x1e1e6d687871259 0x6443c686ef12ea) (w 0x15b43c346ef84e2 0x7dc11c821d0442 0x2a9c30486ef1c46 0x9c40de860f0c26)))))) (q (q (q (q (q (w 0x166a11cc02f050a 0xb3c1988b230642 0xbac71186cf0eca 0x183c17f802f054e) (w 0x6f430a86090592 0x1bbe11c863f03ee 0xb3e16582cf1c45 0x28ac3c3cd13189d)) (q (w 0x1bbc16787d50926 0x234c31f81ff03ee 0xb243048615122e 0x6f60de860f0472) (w 0x1b3c077c0ef0661 0x265401e867d0ce2 0x205c0b1897d05d6 0xbc4798843115a))) (q (q (w 0xbc0af89948473 0x6ec39587f5102e 0x2dc17e81030482 0xb060de82c1037a) (w 0x1f543d7816d0fe9 0x1c740b1816502be 0x23d4163823f0486 0x6f401782ff102e)) (q (w 0x1f542498238858f 0x234c04f871301ba 0x2dc30a82c505ee 0xb1c0de81fd122e) (w 0xbc4c141bd8582 0x6f630481bc8473 0xcb2160c15f12b5 0xb16211868b13ba)))) (q (q (q (w 0x1fca163c5f70ac9 0x33d440642cf82be 0xda2fbc0e708ea 0x11a4269463f805e) (w 0x57c3fc44d3911e 0x238c08b88988cfb 0x1bce379864a8ddf 0x8e2395c02f058d)) (q (w 0xbc508478d9502 0x6442c88a36905f 0x216613e89928323 0x3a421b3c3670a5d) (w 0x16423a485b9372 0x21d624980c700b3 0x2c82459cc390235 0x10b2467cdbb13a6))) (q (q (w 0x10b623a8477088e 0x17a2223c5870e5d 0xc1c0e5863508a2 0x19820e5c2eb0eea) (w 0x53c54782e70602 0x192c3398b2b12fe 0x8042b845e9805e 0x307c56442018766)) (q (w 0xebc022472f953a 0xf361e683d0808b 0x26721e8c0c1149d 0x13aa468cb9103b2) (w 0x97442248d982de 0x205c665879284bb 0x22f40ce88b49203 0x22d645b88c3117e))))) (q (q (q (q (w 0x54a497c24d161d 0x2020a9cb7d02e2 0x93440b408186ae 0x239466088e09267) (w 0x250653384649273 0x171e2e384231271 0x110249cca2d116d 0x36ac11c444188aa)) (q (w 0x252e40c88131466 0x169a21fc457087d 0x2ad24b2c02f049a 0x31c23a496b82e2) (w 0x266630a8374930b 0x1ffe5c186090ffd 0x39b24cec0031cd9 0xfba4d4c04f142e))) (q (q (w 0x216c4bc496d92da 0x7060e083ec90b7 0x26e60338e731c25 0x275e30a8e0f0c81) (w 0x20223b9c7731035 0x1d6440e4945928a 0x27b6256891493c3 0x33b24fac2611c7d)) (q (w 0x19e467949f9832e 0x27f658d8d288cf3 0x27fe6aa89f90b2d 0x16da500c36b1535) (w 0x3b2c4924a0584c6 0x249627484eb08b2 0x1054204842f1695 0x28262878d92940f)))) (q (q (q (w 0x36ca505cc9900c1 0x7ec6684a0d81ba 0x285e1a48bd09423 0x37ea515c6511641) (w 0x5cc63a4a2d8cae 0x2f630480bc9467 0x233a51bceb9162d 0x27fc2ca46518ca2)) (q (w 0xee61dc8b228b2b 0x112227ac65309e9 0x11842fb4449867a 0x233e3298e248bef) (w 0x10aa1cbc397144d 0x194c0bf442b8caa 0x195600189a882ff 0x47a1cbc619072d))) (q (q (w 0x8942cc49a9807a 0xc7c18d8d8c93ff 0x2c0c07984e4944f 0xf400b828281e7) (w 0x24a462683ea8507 0x27f621789fc9253 0x10342298c391695 0x114e27589db0d1a)) (q (w 0x337a346c6c91451 0x28a251ccbff00d2 0x206c40b88131b72 0x103c40d4a299016) (w 0x171c50d4a3d901a 0x21122e3c4bb1502 0x38e42d84a1b854a 0x330c2c382770b6a))))))) (q (q (q (q (q (q (w 0x1f2c06088768b0f 0x294e36486c494a3 0x222a3abc3210ead 0x297640488b7022e) (w 0x206a531cd4311d1 0x26c2533c8131b3e 0x95c3c949b18b0e 0x36c0554a77902e)) (q (w 0x1f9418a889e81b7 0x98412e4a1d943a 0x29e61ab847084bb 0x2a2e2b58a090ae1) (w 0x216254cc4071b69 0x396c4604a9b805e 0x21f406988129547 0x67c0d48724955f))) (q (q (w 0x2ade20e8472956b 0x2aba55cc03d01dd 0x11cc2388ccd1a02 0x1c72563c4711b72) (w 0xc1437c4acf960a 0xc8423546f98fba 0x2b96094899e95bb 0x202c07084930bd5)) (q (w 0x2bf6244804c95ef 0x1ee2587c02f16c9 0x10645a94af795ee 0x2cc458c4b17882a) (w 0x102458b4b19809a 0x2c5e5be8d4f1636 0x1c7254bca9709c9 0x31dc1f64b2194ee)))) (q (q (q (w 0x2ce6308800c9647 0x1fba59dc4231319 0x1c025a9c81102be 0xbc3c44701805e) (w 0x2d6e4fd823896af 0x26ea4dfc02f137d 0x13cc37e4b5d805e 0x15d466a4b6586ae)) (q (w 0x66475c826e96df 0x37543f24b7b832a 0x41e6e5888f020e 0xbc3ea86c71415) (w 0x2e5e18287e69417 0x2e6e4ca80d31719 0x21725cec4930989 0x5943cd4ba583d6))) (q (q (w 0x2ece0b287a49763 0x345a5dacd5910ed 0x18043b44bb784c2 0x2c82300c343068a) (w 0xbc1984b21805e 0x206c6dc86b68663 0xfdc1b846b7902e 0x28ec2d289e686e3)) (q (w 0x184582894b0f12 0x2d2c3098409047a 0x2e242ee83e3005e 0x9c42c882210ae6) (w 0x190c10d82f50e86 0x1e0c27283f1063e 0xfde0cb839f0c12 0x238c486819d1209))))) (q (q (q (q (w 0x16923a1c8d3122a 0x28ec3a1894b849a 0x212449687891496 0xf8c0178a6f0c26) (w 0xbd413882210ae6 0x16445c486010436 0x13941f8831f0c86 0x65c1cf86090f06)) (q (w 0x237a18fc61507ee 0x239c47088c916ca 0xc7e307831e87c7 0xfde40d84930f71) (w 0x5a43ec823b0f65 0x17aa0b4c8fd02ce 0x12ac3a64601818e 0xd2422344ab894e))) (q (q (w 0xc1454a85f2888f 0x161e60185868e9b 0x2252424c2eb1c3d 0x21fa464c89709e6) (w 0x312c61c49e79a06 0x2a5627f857094df 0xe4a5b2c5331c89 0x59440b439383ba)) (q (w 0x2ec44014b898f5e 0x1e3c3d488409763 0x2d8a5e1c16302ca 0x10cc4b44bc982e6) (w 0x2f362048b6c9797 0x12fa5e7c5311859 0x24dc01b4bd1822e 0x29b45358bd78252)))) (q (q (q (w 0x29ae11f8243005e 0xb24536c4071511 0x7dc0c9828504de 0x2f6e0dd823f0482) (w 0xfbc17980270591 0x2f860dd82410992 0x13dc5f2c5751215 0x21842bf4bed8ac6)) (q (w 0x244c68f816519fa 0x244448187ad102a 0x11145f688ab107e 0xbb41b28dad069e) (w 0x78401782c90056 0x15fe30986090486 0x35dc27b8e0b006d 0x37454483f10b4e))) (q (q (w 0x1d143b287350afe 0x192c17587890dae 0x71413081d7037a 0x7840178bdb0f16) (w 0x8fc121824103ee 0x18243078df90c26 0x2d1401b41d78376 0x2f841ca83a703ae)) (q (w 0x8fc121802f14d6 0xda0ebc60f0376 0xbc3d4881102ca 0x15fe0dd823f0486) (w 0x90c2bf81d70c91 0x75e01781bb047e 0x24dc263843f0445 0x13241d3863f02b2)))))) (q (q (q (q (q (w 0x10fe307802f17ae 0x8ac2b9870f0a35 0x2e0c1ca84f70abe 0x92c3d887ab09e6) (w 0x257421f82431612 0x18430987890e6a 0x3794307802f03ae 0x385a21fc1d700c2)) (q (w 0x1a943d5830d0346 0xdb45678b090622 0x1e545c187910cca 0x1b455687a70f3e) (w 0x1ab470980cb00ce 0xb74017864b132a 0x40c2ac80610022 0xebc2648129126e))) (q (q (w 0x24a460f86ae8347 0x92c4ad881d0e5e 0x143c0d187930fba 0x1ce45538c170ad6) (w 0x13241f58129126e 0x75c030843f075e 0x307c32041a38c1e 0x2fbc287892905e2)) (q (w 0x2a9c205856b0ae2 0xebc39c8bf70992 0x3aec26341d78c1e 0x564094843f89ce) (w 0xb402e44e78c1e 0x564273846b1836 0x1760d184090c1e 0xbc32586d712f5)))) (q (q (q (w 0xb8c11f44e780c2 0x139e01784e70376 0x10fa2bfcaf10ffd 0x15fc273812902e2) (w 0x102430781d70c26 0x1fc202ec05d0346 0x17221fc90b062a 0x286a02ec003000a)) (q (w 0x189c4eb44e793b6 0x2c7c5fa859715e2 0x5cc27289db02b2 0x102401784eb063e) (w 0x183c02e8c1b03ae 0x17600280030346 0x154c0d1c3651291 0x1c2b48ce883af))) (q (q (w 0x321c1dd8a110116 0xc1a183650806 0x183c553805d1abe 0x75c30981db0a1a) (w 0x1542003c61303b6 0x232a045c6090346 0x140c46d88f71b12 0x7643b541a38a12)) (q (w 0x22c3048d4d0aaa 0x75e02e80030c26 0x1e943d9840f0f69 0x20720edc7b103b3) (w 0x19c6f48365947a 0x100e4c18a8103b6 0x103e3098b710115 0xc55886ed128d))))) (q (q (q (q (w 0x100e2018e128aa3 0x9c16482710aa2 0x37e4030840f0052 0xbc045860903ae) (w 0x183c3098aa700ba 0x2ecc4064007800e 0x75e3a88a668117 0x1eac3da8533119d)) (q (w 0x75e0eb81650f66 0x229c408838f0f9d 0xb4c7058cb7106e 0xb4e0ac802f07b6) (w 0x13a40a0845b1391 0x75c18f89f31322 0x24dc045842305a6 0x2d1419782ff1712))) (q (q (w 0x1d143b2815905d2 0xdc3388b870dae 0x2c244be864b05d6 0x184c02e860f005e) (w 0x8fc0fb8e088117 0x22c03081bb0482 0xcbc0eb8b448117 0x1d1432586d7006e)) (q (w 0x260a0a0c2eb0eca 0x36b40a041d78b8e 0x9c0c982c905da 0x7dc639824304de) (w 0x37e40de823f0c12 0xc01781bb0482 0x22c309805d0c1e 0x1e8c1748a408283)))) (q (q (q (w 0xb4e017814100c2 0xe3e3d5819d0f59 0x204c406819d1029 0x32bc033838e881f) (w 0x2a0403082d3081e 0x184c01781411306 0x2d1464c42d380ba 0x1b5c030874305a6)) (q (w 0x5044c18a810c96 0x174307802f0c26 0xbd40f08a1285a7 0xe3e01782c9033e) (w 0x116e001802718e5 0x9c422d8e370591 0x22c02e800305a6 0x15cc4a58b8885a7))) (q (q (w 0xfc438e81e10ada 0x6dc0e082ff1426 0x2a9c164838f033e 0x1d1458280610c1e) (w 0x2b720dbc02f05d6 0x32c40ac850f1386 0x1bb4177871d0ada 0x2c14001802f05fe)) (q (w 0xe540818b808383 0x77a1c7c57105f2 0x77e54583ef0046 0x190c0ed806706c9) (w 0x384c6f481df0ad2 0x37a20edc9831502 0x15cc7098bfd071e 0x22c00381db0ada)))))))) (q (q (q (q (q (q (q (w 0x1c441358b0500c2 0xbc175874512fa 0xb0c14282710c12 0x2a9c0a082d30382) (w 0x70602e860f0c26 0x1e920edc7731025 0x76c03389b91d46 0xfc47098e5905ae)) (q (w 0x2dc06e802707da 0xb4c30481c1036e 0x25f41758b870e8a 0x22c0a08061160a) (w 0x183c309805d005e 0x22a0a0ca6d0117 0xbc20141b7880e 0x234416482710c1e))) (q (q (w 0x9a41dd8609039e 0x16c411083cf14ae 0x5040db83eb0b6e 0x1c02e800300c2) (w 0x101c64840078116 0x1c6fc8af10c26 0xff435d41418116 0x184c0a0840716f6)) (q (w 0x6ec11f824115e2 0x22c0038df900ba 0x22e20480078c12 0xee20a0cc991209) (w 0xbac3b28b9f16ce 0xbc32586d70282 0x1f646cd881a836f 0x70646b891b11ce)))) (q (q (q (w 0xd541e485e107f1 0x93427a8d21129a 0x6dc0e041cf81ce 0x6de02e8465170e) (w 0x13d469083c907f1 0x1f54247848b049a 0x14420e0c7c90f8a 0x245a0edc1c10926)) (q (w 0x5040db81db1932 0x1d1432586d700fa 0x260c54081a305d6 0x1c02e802f07b6) (w 0x1f640b1881a836f 0x124c0bf881683b7 0x7040e741df82c6 0x77c3e587c50faa))) (q (q (w 0xba45a28e0b03b6 0x1d9454081a3036e 0xbac4c18b870e8a 0x1c03e802f08ca) (w 0x17430783db00c2 0x15a41338b7680fb 0xeec68d804b1422 0x13ac01183cf02e2)) (q (w 0x2bc41f68eb9146e 0x1c02e80031706 0x183c553808b00fa 0x12e30980071466) (w 0x102435d83491b4d 0x25d412080031a9a 0x174003804b0376 0x34d41e686ba80fb))))) (q (q (q (q (w 0x1f4016840902e6 0x12c0dd824112ea 0x1e304800700ba 0x2d0a025cb8708e5) (w 0x1763ed881d18be 0x1f6164860f0529 0x3262045c0031935 0x37a0dbc4931726)) (q (w 0x28cc49b40df8006 0x2d4c11d41c188d6 0x77e49b846b039f 0x18ca133c19312a1) (w 0x1b8c2f28953089a 0x1dd4367832f0e7e 0x1d142d1853d05d6 0x167c31a426985d6))) (q (q (w 0x95c362426b865e 0xa560ac81730f22 0x13a4169c48912dd 0x1fc214ac7f9052a) (w 0xbac3b28d9f0c22 0x124c3f485df0ca6 0x1fe414a896f0f6e 0xb5e740856c852b)) (q (w 0x14e21aac2570f59 0xd960ff8bc115ce 0x72a1c7c6070019 0x26a0e5cc270ec2) (w 0x18c08743c98c22 0x5c458b43cd82ae 0x51402a8d4487f3 0x13ac5be84151632)))) (q (q (q (w 0x5160b88b0a80ab 0x12d21fec6091105 0xda201c7890e6a 0x2904434445b848e) (w 0x1ec43eb816b005e 0x144636586ce896b 0x2d3229ccb450c7d 0x5c43fb85518a22)) (q (w 0x90c5c8891d168a 0x13ac25a84190a72 0x21a44f684b50832 0x21a225acb45005e) (w 0x8b4201455595be 0x245412183590ae6 0x230c20484ad006e 0x206403387b10aaa))) (q (q (w 0x21a45a284b5121e 0x8ec3d84403805e 0x100c43488f9148a 0x2d1401782eb0d9e) (w 0x265404a84be8807 0x4464be87110222 0x12b612b8657006d 0x12d65a287b1122a)) (q (w 0x1342aac48916cd 0x1b1c12b8a230f62 0x1b3c5a28403066a 0x181448d865305d6) (w 0xf04362457f922a 0x1d9447b88470a66 0x29822e3c02f05d6 0x181c61e88e502a2)))))) (q (q (q (q (q (w 0x2d142e3891b12ce 0xbc32584050c5a 0x35d41e08d1e82a3 0x54444186091236) (w 0x15ac44d85730602 0x100c47b88471a12 0x206448a862d05fe 0x1d142bf8aa7120e)) (q (w 0x54601782eb0eca 0xcd447b88470781 0x36a44de43c18602 0x14cc1e0889b1576) (w 0x2fcc32143c18806 0x239415e83af156a 0x2f0444d8c3d05c2 0x220c06987710206))) (q (q (w 0x246c0a8860912ce 0x1d9420286bf0782 0xbac32586cf0e8a 0xbfc5a28403005e) (w 0x241c40c89150c5a 0xae20a8c57f154e 0x1afc060899505c2 0xa0c0ab43c18c96)) (q (w 0x124c4c24283915e 0x171e58a871c8aff 0x21722f2cd750b4d 0xbc4c94627805e) (w 0x23e40a280548c67 0xc7c4fc46498b3a 0x367c48d46af83ee 0x24f430989070c12)))) (q (q (q (w 0x1aee32085dd125a 0x19bc06082830571 0xc3440c86bb1106 0x19243eb87f7060a) (w 0x26bc33887b10476 0xdc496897d04ae 0x23e447b884702a2 0xde17f86570b3a)) (q (w 0x14e1f7805318e5 0x1b1c141ca2b1135 0x8fa324cb450806 0x321a32bc5b71646) (w 0x144c534466f86c6 0xed4170897e8d77 0x1b12376c02f132a 0x2d1444180d3031a))) (q (q (w 0xbc32586bf0d76 0x2064302891b0c26 0x180630088c2831b 0x95c6ba81e90f61) (w 0x63447c875916de 0x31c52641e987e2 0x235426e86bb8fae 0x274446184450952)) (q (w 0x7a448a8407165a 0x22bc42384e90912 0x243c0c6890711f2 0x26b4175874507e2) (w 0x7a6017897d170e 0x12a446a86bb11c9 0x101c59689d108a6 0x13a4244818d11f2))))) (q (q (q (q (w 0x246c6ba86e08953 0x1224017818d094e 0x1ec412b8538894f 0x12a448a84a7082a) (w 0x23e40f4891d09d2 0x7a6017897d170e 0x25fc44d82ff17d5 0x3044e589d91bfa)) (q (w 0x5cc40c87f70fae 0x101417586cf02e2 0x101c53944a78c96 0x129c3d884b50953) (w 0x20620f4c02f03d2 0xfac46144a79552 0xe5447c823b094e 0x243c11e81e10ac6))) (q (q (w 0x16d42b987890e6a 0x100c01785390486 0xfac30044a783d2 0x131448d84a111aa) (w 0x158c1ca84a70fae 0x16d411e857303c2 0x139424485390486 0xbc17587890e6a)) (q (w 0x243c0c68907168a 0x1392253c40303d2 0x2ae44e544b583d2 0x5cc40c87d70182) (w 0x95c0a287b10fee 0x14e4367867b080a 0x13ac01782eb0c96 0x22bc42384b50912)))) (q (q (q (w 0x24540f48b4511ee 0x303c6944145894e 0x251c0a841e9868a 0xed432482ff123a) (w 0x2d1401782eb0d9e 0x182451b4145828a 0x13120a8c58503d2 0x13940f4cb450912)) (q (w 0x101c17586091236 0x129e0a28883005e 0x23e458f817f1235 0x12d6244818d120e) (w 0x129c48a84e51866 0x139425a8349099e 0x220c30484a7122a 0x18242f244b5828a))) (q (q (w 0xfc420487b104ae 0x24541758745096a 0x220c017818d094e 0xdc1da44a7828a) (w 0x12d62498b66806f 0x10643d884a714e5 0x2c4434685e489bb 0x2454175892d0e8a)) (q (w 0x18241ab891b09ba 0x220c01783f11506 0x241c25388c3028a 0x2d1401b44a7831a) (w 0x5141fe4037805e 0xd0c2c78a36828b 0xff625384e48687 0x16c441e862906ed))))))) (q (q (q (q (q (q (w 0x23e458f858f0b6a 0xbac36784a7168a 0xdc48a83fd005e 0x129c0f4891a86ef) (w 0x24541fe802f05d6 0x246a01bc377006e 0x6342448037072e 0x246c0f48377828a)) (q (w 0x7a601782eb028a 0x1f5c2f580c31031 0x274446186f511aa 0x138c1bb8407081a) (w 0x241c47c848903d2 0x1ec20f4c02f031a 0x7a427284190952 0x35d44f5897086ef))) (q (q (w 0x100c6d7890f028a 0x7a401b891d154e 0xa0c1bb8915031a 0x1b3c01b891d168a) (w 0x250201bc02f05d6 0x10842e441458926 0x1cf432c86d904f2 0x167c2c184110e76)) (q (w 0x10400c8213039a 0x25746ad8a1306f6 0xf144c18a810f12 0x55a0c6c4f3058e) (w 0x1a43dc41e99352 0xa0e2ef83d884f3 0x14cc32984890dc1 0x12843ec87d506ef)))) (q (q (q (w 0x2d1a1fec6110fa2 0xff459684a10c22 0x254a1fec7cf0936 0x12243ec87db0c9a) (w 0xda201c4a107fa 0x100c2ef84118c1a 0x12843ec83fd0fb6 0x106413c878e87fb)) (q (w 0xff458184e50f8e 0x100e3df8cf884f3 0x183469c827d006d 0x2b5c6cf442188c2) (w 0xbfc18387650fb6 0x126e017832505d6 0xbfc56e8c270665 0xde424b86410e16))) (q (q (w 0x1eec3e984f30a32 0x25740bf85330f9a 0x177432586d70f12 0x177c3ed85e10bc6) (w 0x1184496893d1b3e 0x1f5430887d1005e 0xdc30387d904f2 0x1aa450543338c1a)) (q (w 0xff432586d70666 0x1f6a199c279005e 0x28ac6cf83b51586 0x25fc3678765028e) (w 0x1f0c21082eb0936 0xdc3e887d90666 0x183430886071a72 0xbc13c87d508c2))))) (q (q (q (q (w 0x59423141478f72 0x13cc2ad427984ae 0x303c59984b08667 0x2d6c26c43b58b0a) (w 0x1086305803687fb 0xb9224bc603006d 0x126e13e8ca90456 0x9f442c8bbf0975)) (q (w 0x1f540638880894f 0x2942e78c888953 0x29fc6728994814b 0xc2422984e88963) (w 0x51e060814688a7 0x8c01a44d981c2 0x8e24380fd0712 0x185a01ac4f3006d))) (q (q (w 0x51c6e843898b76 0x1284629800c828f 0x172c31e44dd8912 0x183401a82c689c7) (w 0x24240f081ff1222 0xbc1b583ef072a 0x206c33e8ac4806b 0xc639812905d6)) (q (w 0x245a175c02f06d6 0x26f42b985ad1652 0x8f412184ff05d6 0xdac1f683f1006a) (w 0x191448f4035805e 0x17142b986310bba 0x1e2452587350abe 0xc9401782ff125a)))) (q (q (q (w 0x221401b827d09e6 0x2424488808b0c1a 0xdac1f783950206 0x4ca175c02f113a) (w 0x1400182eb155a 0x171a01ac03506d6 0xbae0178c7905fe 0x14175899918c1)) (q (w 0xbae289812b0012 0x5640ae8c750f65 0x206c17585398ff2 0xe1444242eb8242) (w 0x184430988d7070b 0x206c29c82eb1212 0xbae01781030242 0x22140cf80d30cd9))) (q (q (w 0x195446b85390482 0x1c54308881b024a 0xe122adc1031a0e 0x11844ce8715000e) (w 0xe16017855b0206 0x2a9c4af8d091221 0x183c0cf8351006e 0x14406f824107de)) (q (w 0x235a028c02f1212 0x14438a8035070a 0x1afc2a240358ab6 0xe165718d7a80a3) (w 0x31e44358ae11af5 0xbe2175cae705d6 0xe16573886b070a 0x35ec18c85390069)))))) (q (q (q (q (q (w 0xbac11e8ae7043a 0x160e17580348ab7 0x9401080f903b5 0x56429c86470e2a) (w 0x35ec14f82a30b06 0x156c17a824115ce 0xd214fc2eb070a 0xa7c12d87b302ca)) (q (w 0x206c1758385047a 0x263c31789ba806b 0xe743c487350abe 0xdfc201429f805e) (w 0x3364351835b0db2 0x2c441ce82c703e2 0x18fa0f8c02f125a 0x166c38e42c794ee))) (q (q (w 0xbae01788991302 0x1b820e7c1cf126d 0xcba1adc02f0a7a 0xcbe3718c27005e) (w 0x20121bfc1650f55 0x1a3a1c2c81d0ec6 0x58c3c74403805e 0x5943dc45398f26)) (q (w 0x223a0b5c53902d6 0x35dc486427984f2 0x14f6307800c8a73 0xbc21185df1375) (w 0x9f411886f28ab7 0xe3a2c1c02f10b2 0x10dc01b45c781a6 0x172e3078036886f)))) (q (q (q (w 0xda144c289006d 0x176c01b45cf8bea 0x13ee27d80368bb7 0x13e22f0c989006d) (w 0x175c01b44f98b76 0x17462e880368baf 0xa4a19ac02f0669 0xbc31042938b76)) (q (w 0x17d601786228bcb 0x187a300c02f0c39 0x10cc01b4603805e 0x110e2dd84428867) (w 0xda21dc43b006d 0x174c01b45d98bb2 0x169601785a48ba7 0x18e22d0c02f0b41))) (q (q (w 0xbc2d1460b805e 0x183601786348b47 0x169a146c28d006d 0x16ec57745a7805e) (w 0x185e2dd8aa68c1f 0x25fa30ec5bb0f05 0xbc3be461f805e 0x188e5dc80368c43)) (q (w 0xda317c02f0ef1 0x16ec2674631942e 0x18d60178952899f 0x2d6231cc02f1319) (w 0x16ec53046458b76 0x19262dd8c168c8f 0x1f82325c5bb17e9 0x16ec5f7464d8b76))))) (q (q (q (q (w 0x19b662180368ca7 0x257a33dc5bb18a9 0xa3c01b467d805e 0x17fe2dd85fe851f) (w 0x313a346c5bb0dc9 0x37b401b468f8b76 0x1b6601789cc8d77 0x35a372c02f1bf9)) (q (w 0xbc27b40d78b76 0x1bce0178a1289ef 0x1d6a385c02f1489 0xbc728470f805e) (w 0xc9601783248e2b 0xe5a1dcc5bb0771 0x16ec73243978b76 0x1b8601786e08e3b))) (q (q (w 0x293a397c02f1481 0x16ec5e24739805e 0x1cf62dd8c4a8e77 0x1c82148c02f0521) (w 0xbc4aa4721805e 0x1d4e3a980368e87 0xda3adc5bb129d 0x16ec55f476b965e)) (q (w 0x1de62dd8b8e8ee7 0x3222102c205006d 0xbc2f9477d8b76 0xf4601783d08be7) (w 0x3ba3c1c02f1255 0xbc2f540ef805e 0xd4e01783528bd7 0x1b1a076c02f01d9)))) (q (q (q (w 0x16ec10c46c7805e 0x10c601784308433 0x17f22cac5bb0b29 0x3cc01b45fd8b76) (w 0x1e262dd88b481e7 0x306a3c7c02f1201 0x16ec60647a98b76 0x1eee2dd89248f63)) (q (w 0x110225dc02f0975 0x16ec4fc44418b76 0x1f160178b9a8f7f 0x159a3abc757006d) (w 0xbc57b4567805e 0xdc601783708f93 0x299a1c8c02f0721 0xbc59d47cd805e))) (q (q (w 0xb8e01782e28fa7 0x116a3ebcafb006d 0xbc0db445b805e 0x1f860178ba4836f) (w 0x75a3f4c02f1091 0x68a0ebc5bb005e 0xbc13541a38b76 0x1fde017894a84d7)) (q (w 0x164a134c02f04d1 0x16ec32745938b76 0x6e60dc80368c9f 0xda0e5c02f0395) (w 0x16ec53747ff9796 0x1d36017874c9023 0x4421e0c02f0781 0xbc3934111805e))))))))) (q (q (q (q (q (q (q (q (w 0x1abe2dd86ae8e4f 0x129a0c6c02f0319 0x16ec3c344a7805e 0xbe01784b08b77) (w 0xda258c4e3006d 0x260444c40378a7a 0xa3c43382f889c7 0xff626a83fc8a7b)) (q (w 0x36ea3c3c5df0c05 0x187a40cc6cf139e 0x163c6a8483784fa 0x20f60cd86430c82) (w 0x38aa423c0ed10e5 0x22fc424cb5709e6 0x373c2b04859917a 0x21765ab873501da))) (q (q (w 0x21fa05ac0b50285 0x19f444a4847908e 0x14cc6ad4869912e 0x2254722886e9107) (w 0x20dc440489b912e 0xe4613e8390914f 0x81610285dd0c69 0x2212162c2c51685)) (q (w 0x2d9c44348af85a6 0x1224442815f115e 0x22be30388030fc6 0x21ca45acb350c8d) (w 0xf4c1e7837107ca 0x1cf432588810ae6 0x12bc37a823b0f36 0xd44365874510f6)))) (q (q (q (w 0x12242328b8701ce 0x39e4578877001a 0x3821e7c4ad1101 0x11945c38c5301ce) (w 0x22bc43b800d0912 0x1cec37a87c081cf 0x21ec442864b096a 0x12b607388af001a)) (q (w 0x21ec58f873b16f1 0x12b2461c8af01ce 0x1bd43e087e302ce 0x39c457864b0e76) (w 0x2d32073c8c310f6 0x1b2c36787e302ce 0x39c44384af0f82 0x12b44b78884895b))) (q (q (w 0x39e24480e7110e 0x1a40818c6310e5 0x10740a9879b147e 0x2e1c629847310ee) (w 0x37743e084650ce2 0x128458f84af001a 0x122443d82d3110a 0x31ca169c80301ce)) (q (w 0x21b461a83e70756 0x25041a88b8d0f52 0x54c58f88030912 0x128400680e710f6) (w 0xeae40184a11bba 0x21dc26381030715 0x2e1c1968c53083a 0x346ee84650ce2))))) (q (q (q (q (w 0x22143e088030912 0x1554442438b8756 0xfe43cd81610756 0xb4c443887b0716) (w 0xb4e3e0880301ce 0x5bc11d89c31719 0x39c43d880305a6 0xb4e2f88c5281cf)) (q (w 0x200a0dac1b515e5 0x200a1c5c7c102c6 0x5b21d5c7e302be 0x5321d5c3ab10f6) (w 0x1fc5b440b38166 0xeac5d8407f80ae 0x1bd405980fa829b 0x5341c5405780ae))) (q (q (w 0x11945c3832c8167 0x1b2c3b2854c81f7 0x106444080e70842 0xfe40a9816d1a76) (w 0x1ce20a6c87b009a 0xe2e059880301c2 0x5360b8814d09d5 0x10841a880df18e5)) (q (w 0xb4c5c38b3f08ea 0xd921d5c4b308ca 0x2cc26b8b3f0206 0x12b65988e0e86cb) (w 0xe2c43783650755 0x340a6880301c2 0x2cc51543659a76 0x12d21c5c6cb0d9e)))) (q (q (q (w 0x343e088850166 0xe2e1c588868757 0x200a1d5c86f0756 0xeac697841d01f6) (w 0x2214006836510ee 0xe2c43740fb8f82 0xe2e073841086cb 0x2cc1c58b03079d)) (q (w 0x3ee0a680fb0f36 0x13a21c5c14d1719 0x95c19a43ab81ce 0x1b3c1d581710f36) (w 0xeae44080b30d96 0x39c4018b031719 0x200a0a6c3ab029a 0x27c4306438b8716))) (q (q (w 0x53424b43ab8da2 0x21ec4e380fa879f 0x13a207dc38b079e 0xf4c321438b8946) (w 0x2d5a1e7c32111b2 0x10840c8454d92ba 0x15562c88643043a 0x664695464b892e)) (q (w 0x8742d9839f0c52 0x114a314c5910c86 0x17fc17f808902b2 0x1fe22ffc64b0c52) (w 0x18741cf416982d2 0xe7e2aa81970d52 0xe7c0cc815903a5 0xe4e1c980fc873f)))))) (q (q (q (q (q (w 0x15566f88ca91009 0xdf2314c0d309ad 0x225c0868783060a 0x190a086c8e10fe6) (w 0xe7c2c8808905fe 0xe7e123850086fb 0x140615c8e21056d 0x126a016c02d0109)) (q (w 0x177c31c40858656 0x164624482d28657 0x239a1d4c3a908c9 0x13540244639873a) (w 0x5bc5a687ee8093 0xab4274864b82b2 0x151436b88510c12 0x276c0cc81950336))) (q (q (w 0x1ea616988dc855b 0x15d42798bd90abd 0x2f7420e88f511e2 0x1cc445d84730f02) (w 0x17bc11c85eb13ba 0x31c3d489db10a2 0xab424484af0f9e 0x18246f1800d10f6)) (q (w 0x66c24b86050c0e 0xd2c0cc81950a16 0x122438487ee855b 0x1f3c66f8ccd17be) (w 0x6540cd84230fa6 0x1c2615688fd0332 0xc2c25d8a7d0fdd 0x1de441c889304fa)))) (q (q (q (w 0x158c17f81e11a0e 0x23c41d882830aea 0xd2c1a3850b0ca6 0x1cc4159859d10a2) (w 0x6640ca819b0472 0xd1e1a68647072a 0x26f40f084a71125 0x23741a386450ada)) (q (w 0xd341a5850b0e12 0x1a3442888fd0a1e 0x8e44fd85ef13ba 0xe240cc81950336) (w 0xd1e15982ad08c2 0x23f42768a7b12dd 0x21441a38061055a 0xd1e0cc81950336))) (q (q (w 0x233430885151bc5 0x1a342f7893d068e 0x23f40cc81950336 0x192c3e74347855a) (w 0x5fc244849309d2 0xab447e85450dae 0x10842088de3001a 0x65442882b3068e)) (q (w 0x14521a3c19b0332 0x378c1a5c5ef127a 0x21ec2e586130d1a 0x65415688fd068e) (w 0x28e2156c19b0332 0x22ec0cc81950336 0x143c28685b10832 0x276c15688f50f02))))) (q (q (q (q (w 0x6662ba8848832b 0x8ea0cdc3f10b41 0x18241fb42ad832a 0x29dc4f04347941a) (w 0x101c2218631102e 0xfb41d883f11392 0xd360ca881507de 0x129e2e584e10885)) (q (w 0x277423b83510699 0x10744058cb90bde 0x12245e480a3016e 0x28342f789dd08e6) (w 0xd3605b841d1016 0xd1c270c5f108e5 0x107405b834d164e 0xd1e24186131016))) (q (q (w 0xd360ac813f126d 0x26e2285c4ed1131 0x17bc4ee84730812 0x26c556808b00c2) (w 0x38c30480071512 0xd1c051841d016e 0x262c007408b8906 0x37464e806100ce)) (q (w 0x3e1a380a30116 0x28c045c4430b95 0x22a007c483001e 0x3c4c380a30906) (w 0xd4420e83a8801f 0x28c05b84a70136 0x182045c00f0902 0xea44d340e39cb2)))) (q (q (q (w 0x9c0458351083a 0x2dc051800f0902 0x27241c48432801f 0x3c05180e91512) (w 0xe9c2be408b832a 0xba1a3c19507ce 0xb1c14980610d2a 0x5bc0c98d4b0ed2)) (q (w 0x13a42ab860f02b2 0x394c20484070982 0x25b42a784210802 0x2dc0458a4307de) (w 0x9c556802501ca 0x65400780a301d2 0x1a5458482ea805f 0x1d14149806112ca))) (q (q (w 0x130436581931a96 0x181461083ef0aa6 0x5bc07a862b0a62 0xfec27484550866) (w 0xfc420089c9080e 0xbc257823b068e 0x3a40138aad01ca 0xbe0ca800f0146)) (q (w 0xf2c29985350931 0x16942d384730972 0x11943a28b870e22 0x205c4068a770d96) (w 0x107440788071026 0x4040b782268117 0x4cc02d81d5069a 0x904685821704de))))))) (q (q (q (q (q (q (w 0x9400180b71a3a 0x1d2415d401f803e 0x7c03080670f36 0x11942a286710d7e) (w 0x2a241f8808b08ae 0xe541a483bb0842 0x3a4013800307de 0x3174221843d088a)) (q (w 0x394075802f0146 0x2c0c05b800f001a 0x7e051802f18ba 0xbc00f8c5d1791) (w 0x120c00780a301ca 0x7e0298240801f 0x960ca842f0ebd 0xfe2013c4ed102d))) (q (q (w 0x6542c3402f832a 0x6541a7408b93c6 0x3960ca89c28147 0x2722074c1950939) (w 0x65458d40eb832a 0x4060ca8b2c81eb 0x1bd2099c195163d 0x6546114217832a)) (q (w 0x8ee0ca8c20844f 0x2112175c1951871 0x65420a4347832a 0xd3e0ca8d28869b) (w 0x33ca1fcc1951539 0x6546c74401832a 0x10f60ca8d6a882b 0x5b206bc19501ad)))) (q (q (q (w 0x6545b5416d832a 0x6ae0ca81aa8887 0xb52222c1950ea5 0x6543c542d5832a) (w 0x120e0ca8b068903 0x267a24cc1951081 0x6541ff449d832a 0x129e0ca88b287ff)) (q (w 0x25aa25cc1950cf1 0x65450344c1832a 0x143e0ca8d628a1b 0x3ca005c1950015) (w 0x6543dd40f3832a 0x15f60ca8cb68adb 0x2eba2c3c19513f9 0x65457245a7832a))) (q (q (w 0x12ae0ca84aa8c8f 0x9720a9c19502a5 0x654223425d832a 0x192e0ca89b0888f) (w 0x152329c1950ebd 0x6540dc4055832a 0x74e0ca81d28373 0x54233cc1951021)) (q (w 0x6541194151832a 0x1fe0ca807e8467 0xfd202bc19500ad 0x31c15d4195832a) (w 0xbfc13682f687eb 0x17cc498897884db 0x204a346c15f01a6 0x369437085170842))))) (q (q (q (q (w 0x1ee407083f50afe 0x2e1c2a286bf0566 0x29dc19b46f588ca 0x202c1fb86f48e13) (w 0x184445146f58c32 0x1d7e06983a88ea7 0x1e0619882ff128d 0x1e2e19e833f1595)) (q (w 0x1ea619e833b17a1 0x1d4c19e83390ebd 0x1d7e3c6878a8ea7 0xfe23a9c753100d) (w 0x1ea44528bf70ffe 0x67c40389751112 0x1bfc35f89fb1be2 0x201c06986b30e0e))) (q (q (w 0x28143cf43f99146 0x146403483f10a62 0x1c0c378895d07c2 0xcec19c80d30d66) (w 0x1d4c45488a3067e 0x10441fc88a1100e 0x201a378c75f07f3 0x98c3cf863f02ca)) (q (w 0x26f42d585b70486 0x185c378888903fe 0x22222d5c75307f2 0xfe430b875f0f0a) (w 0x147a1fcc5ab0ea6 0x16ae42b81a90a9a 0x22a419f833907f2 0x181c35943f98ea6)))) (q (q (q (w 0xe0e1c18a368b6f 0x2c440f08c7d0a3d 0xcec19c85ef0e56 0x22a41fc88ab067e) (w 0x1d4c45485ab0ea6 0x22c219dc33f0672 0x108424b88a90dfa 0xfe62a6833f0672)) (q (w 0xebc5ee8e4f0ad5 0xcec1fc88ac8b57 0x22c415a85b687f3 0x292c37e851f0b92) (w 0xce42f789dd1622 0xcec456833d067e 0x172219dc8a907f2 0x1d4c19d43f98f1a))) (q (q (w 0xcec2e588708677 0xcec30a88708b6f 0xcec30988708d67 0x1bfe1828e8e8de3) (w 0x1c0e36b8a490669 0x2c44238861b1245 0x11945ae85ef170e 0x1acc45186091162)) (q (w 0xcfc19c86f11152 0x16dc19d8871067a 0x13ac24c841a8673 0x2cc415680e5079e) (w 0xcf607583ec8677 0xcc219fc3191c39 0x18fa1e7c1571262 0x2262238c25702ca)))))) (q (q (q (q (q (w 0x31a409745b7837a 0x3274568412f8992 0x372230dc82d0d9a 0xa9414946b39c9a) (w 0x339c4358480854b 0x182378c1ff1bea 0xbc0b547539776 0x102c52a475f88d6)) (q (w 0x1e2e35f8df08f0b 0x323cfca770f1d 0xda61a883690c5e 0x22620b3c1670f05) (w 0x23023d4c9191456 0x1c432c47bb89da 0xa64431833900ee 0xaec15b86c50126))) (q (q (w 0x210c44088ed122e 0x26bc3dd84ed11e6 0x19823ddc0890bde 0xaec15b8a8f0532) (w 0x914123822f00da 0x17bc04486c5135e 0x245c440884311e6 0x34c16947cf8672)) (q (w 0x2fcc26747d391a6 0x5f46e2883a8fdf 0x2f8c325480782ee 0x204619c8b488c97) (w 0x20b63b881030de1 0x20e615c89e902ad 0x1de23a9c4250ea5 0x16020fdc31d03f6)))) (q (q (q (w 0xf1402082150cca 0x4dc3058095002a 0x27c40ab8bdf097a 0x1b4434389b70d0a) (w 0x4de19c84d50d9e 0x8562cd84e30111 0x29d2091c1230256 0x48c26343c5837a)) (q (w 0x241221dc43b097b 0x1cb42a045818842 0x182e05484bc8a83 0x2e9a342c4a9114d) (w 0x1322368c5ef135e 0xa2c1e24841872a 0xd8c19e428b8012 0xe342978904867b))) (q (q (w 0xaf41f684f3033e 0x2a044d783510b92 0x34c11c85ef0752 0x205c21c88d3083a) (w 0x48c6ae84f9121a 0x13cc1fc43638876 0xd8c4408613120a 0x48c6ae890d083a)) (q (w 0x10d41d380a30876 0x1ec0b285cc86c7 0x19f411e80190486 0x67c0f081ef05be) (w 0x16dc4828a9109ee 0x234004828b0c26 0x205c11483db1086 0x10ec0918d5d121a))))) (q (q (q (q (w 0x1ee19c8363072a 0x78427b833d1209 0x220413e889905fa 0xe9c051836300f6) (w 0x24340548435072a 0x132421d81231aba 0x38e071807b8246 0x1ec0918d5d0e19)) (q (w 0xffc5b6821480f7 0x12f403d843501c6 0x3040b1865080f7 0x48c30582f681c7) (w 0x48c03d8752847b 0x65c18e8694867b 0x1fd42cd8b4c86c7 0x24641b18e230632))) (q (q (w 0x1b2c367823d0d62 0x6d43d7423d8246 0x23045dd806900c2 0x11dc551823d102e) (w 0xcf4145888101a6 0x10e4469841d102e 0x1ec2328b87097a 0x24320dac60b0246)) (q (w 0x2ef425d423d89e6 0xcf63328b728517 0x257408980750b82 0x135c1d484910926) (w 0x241455185eb16ae 0x30c46088f31086 0x16f419e43638672 0x124c4ae811300ea)))) (q (q (q (w 0x135c1d4828b0922 0x2a8c1b185eb16ae 0x23cc421808d120a 0x226403d88c10246) (w 0x234c061843b036a 0xce440b87d502c6 0x5bc24e407b8c26 0x44e0da8123042a)) (q (w 0x1ea02bc07f00ad 0xf54275407b8226 0x5bc09f80570446 0x1bfa03fc009015a) (w 0x166c4bc86890d86 0x1fa089c8170fea 0x226409181130d32 0x9f40698685036a))) (q (q (w 0x6d444c807b1102 0x1ee46988170876 0x304453407f8c2a 0x44e44088170faa) (w 0x44c06d80ad0429 0x6d444c812300fe 0x1ec21c860b0876 0x1fe40c878280f7)) (q (w 0xfd206dc5cb1101 0x58c0e841138352 0x205c090828f0247 0x15fc28b8580836b) (w 0x245c24483f50bea 0xbc0a9804d11a6 0x1d9435f8b870f5e 0x1b2c2a2846502c2)))))))) (q (q (q (q (q (q (q (w 0x238c0da889907a2 0x3a120b0c81700f6 0x5843ea87af01ca 0x5843ea816d102e) (w 0xc1c14840db81b6 0x14f20b0c8990dde 0x564002812103a2 0x5c43d7806700c2)) (q (w 0xa420dac81701b6 0x6d444c86ef0782 0x5bc3ea85cb1102 0x205c03d80db02b2) (w 0x6d60b780e481b7 0x1f540b687af1d0a 0x36c3048917058a 0x205c377861511a6))) (q (q (w 0x245a145c07b11c6 0xb4c3d7849302a6 0x3643ea88e300ce 0xa2c0de8061016e) (w 0x36640b80db00f6 0x1f540568057027d 0x5c40a98917065a 0x11940338b870f5e)) (q (w 0x184471842301b2 0x1ec1458121037a 0x15e6b7881701b6 0x58c3ea816d1711) (w 0x15e40b8057015b 0x238c24484a30fa5 0x15c440881700f6 0x3660b784e901b6)))) (q (q (q (w 0x3d427583fb1d09 0x4fe40b87af09d2 0x3ac08180b10445 0x10142758a3f07f6) (w 0x314c03487071182 0x4fc46984e90912 0x1ec47180090f5e 0x3640a387d501b6)) (q (w 0x2c602b8881102e 0x220440b81470b21 0x238c06d80d900ae 0x4fe058804d00f6) (w 0x2c409f802f11a5 0x187c0918be88163 0x220403d81610242 0x2e142ca4123902e))) (q (q (w 0x48419086431782 0x1bbc13e8838827f 0xcfc30e41619132 0x48409f8bd30942) (w 0x88c09189188447 0x5c43d7806700c2 0x2c40ac87d502c2 0x15c44080d9028e)) (q (w 0x48e03d881701b6 0x1b5c202867f01dd 0xce4629870700be 0x13441cd8ba881df) (w 0x31cc32c83511062 0x454460890d00c6 0x2451f8069105a 0x238c4798843011a))))) (q (q (q (q (w 0x133419c881700f6 0x12340b0806700c2 0x5c43d780ef0922 0x22040a380b102b2) (w 0x238c40b80db00ae 0x1f5442188f300f6 0x18e09188d301b2 0x18c244813f1231)) (q (w 0x58409188d301de 0x5c43d7806700c2 0x1f540a380b102b2 0x36c02b888101b2) (w 0x1ec47188f31086 0x304c26b4057902e 0x166c03d881700ae 0xab40a3406380ae))) (q (q (w 0x2304745881700c6 0x2dd410a40b1902e 0x234c30882b31602 0x205c002806301a6) (w 0x294c33e40d980ae 0x31cc3038351122e 0x1ebc0ae80d9121a 0x241403d80570fea)) (q (w 0x234c00480b10c22 0x2f2440b806301a6 0x51c46984a30162 0x18e40b806301a6) (w 0x2c02058c0570429 0xab43d780b1037a 0x220440b80c30faa 0x205c60984d700c6)))) (q (q (q (w 0x35bc02b859b00f6 0x172c058c0631102 0x1b3c38786628187 0xf3c34382990622) (w 0x34c3cb868d1072 0x57447988431102 0x23415687af0186 0x205c60987f511c6)) (q (w 0x15c0588a6500f6 0x22040a384d681b3 0x304c06c815b0186 0x15e02b807b102e) (w 0x1752061c33912ad 0xce432f40d98672 0x619c800081b7 0x199a077c3390cc9))) (q (q (w 0xce441841158672 0x4fe19c86e28247 0x19720adc3390cb1 0xce4032415d8672) (w 0x58619c8cd880cb 0x325a10ac33915f1 0xce457642238672 0xa3e19c8a8e8517)) (q (w 0x43a148c3391655 0xce408f410f8672 0xcb619c89d4823f 0x1e6208cc3390231) (w 0xce431b433d8672 0xd8e19c85e8867f 0x9a21cdc33907e5 0xce41e642698672)))))) (q (q (q (q (q (w 0x63619c818c878b 0x7c20f4c33903d1 0xce419741f18672 0x23b45018544865f) (w 0xcc219cc88100c2 0x16a404d43cd85fe 0x65e0cb81fa87a3 0x2a120fdc60913ad)) (q (w 0xf561d8800308c2 0x3a921f9cbc3126d 0xec4103861307aa 0xf560828626840f) (w 0x37321fac3b10991 0x90c2e643f98762 0xffe50e85cc87f7 0x13fc26480451929))) (q (q (w 0xec40018b1301be 0x2ba4264443b840e 0x10ec54283ef0a5a 0x1dc221dc3b10006) (w 0x225a246c0d313be 0x32e2248c9131456 0xfd402783b1152a 0x12f61d88b82809f)) (q (w 0x13361fa84111339 0x1cac37585770749 0x374c43781151a66 0x208c4f3887f1102) (w 0x8e439880d30196 0x14d4743867c8197 0x209c44d81a9022a 0xe961c88899112a)))) (q (q (q (w 0x540658adb0019 0x12cc1ed84cd09ae 0x10ec03081030076 0xfd4096804f097a) (w 0x5421640cb840e 0x198414886f706ba 0x8445c38249001a 0x1bcc208829904f6)) (q (w 0xe4431987e108ca 0x201440b81eb0352 0x203c3fe88151026 0xaf2124c4b31006) (w 0x6a41d2827b84fe 0x160c44a889700e6 0x17bc58885450d7e 0x13341fc84610296))) (q (q (w 0x12f412480cb0166 0x81c01d83db009e 0x4b4081843b00c2 0x10243ce403b87ea) (w 0x4b4081858300ce 0x34c21d806107d6 0xec589800d0166 0x13e10383f50762)) (q (w 0x130a065c4210075 0x292c02284f11942 0xe4413e85ef102a 0x2cc065804f100a) (w 0x4b4081843b00c2 0x13e10383f50762 0x1e342e4841d12d1 0x9f440a804509e2))))) (q (q (q (q (w 0x40c21d80610722 0x4b440282071006 0x92601d842107ea 0x374c4378ac10c4d) (w 0x130c20e860f091a 0x40c21d80610012 0x92402783ef06a2 0xec401d8b13001a)) (q (w 0xfd409680cb040e 0x221c18586268013 0x1846e987e310de 0x40c21d80090c52) (w 0x924027812d024e 0xec401d8b13001a 0x112004c20707ea 0xec1f780090a4e))) (q (q (w 0x38b473540098762 0x31a400481850012 0x157c10781608077 0x182022c39d1afe) (w 0x15346ad404f9522 0x11942df804a8197 0x12e06386350c3e 0x49e2f285bf0571)) (q (w 0xefc4a0806f1021 0x107c244884f11fe 0x4cc27088c7084e 0x11c43ce41618912) (w 0x14cc46787da840f 0xe140ed8e0b02c6 0x1d143678335161e 0x182107c6cb0eca)))) (q (q (q (w 0x83c121824d1b46 0x92653b8384841f 0x222c44a8ddb0101 0x2e1c02e8a2b111e) (w 0x151423286cf080a 0x120202ec09b0d96 0x1f611f807d03aa 0x1b2c3b2820f0771)) (q (w 0x185430985cb03ab 0xb3415382a90c82 0xc677807d0596 0x752107c1bb000a) (w 0x164c15082ad0c82 0xb2430486150b96 0x1f4133820f0c26 0x144ba800319de))) (q (q (w 0x9da0eac1bb047e 0x172107c4070b5a 0x185c10784eb02b2 0x172c30a823f0c26) (w 0x1760dd81d512ea 0x2e0c5788569146d 0x126449b83fe84ef 0x31b4121805d0523)) (q (w 0x8fc30b820f04ee 0x25d42e586130c12 0x2f8c0dd824103aa 0x7540018cef00fa) (w 0x1760dd8975000a 0x22d42b48c11146d 0xa4401c420f89ca 0x83c209836f0056))))))) (q (q (q (q (w 0x64c11f82430482 0x1854304861318da 0x1f402e8be31c66 0x25d4002800319de) (w 0xae0ea85cb0376 0xe60dd82e3047d 0x40c08b849d0f95 0x1f0c3ed83070c4e)) (q (w 0x1b3c1c2815902c6 0x9040f080390d96 0xac06e823f0486 0x7ea01cc1bb12ea) (w 0x2d7c59884810646 0x5640b5846b0d52 0xe40018cef0c7e 0xac11f824301ba))) (q (q (w 0x3122001c1bb12ea 0xa3c40b402b8742 0x23cc44c83010cc2 0x10c17340399086) (w 0x2b42cd404385ca 0x24d41e4405d902e 0x1bbc44c827d00fb 0x23c009811e815b)) (q (w 0x1982009c03d01e2 0x15d4076408f82b6 0x3c60c6884881bb 0x220208fc19f0cf9) (w 0x30441c415b9042 0x266c198418d84fa 0x7e403041d595d6 0x1ddc26a829483f3)))) (w 0x57437341fb8c32 0x1fec14a87f4841f 0x5641c5875e8483 0x4ef)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,129204898619527),(3,963884132261617799),(4,14698537099),(5,98967590600871),(6,14362787926),(7,14161666199),(9,3189387694596430508555433217016259999137210390),(15,8634058125027579388070),(17,4381532852081048213366829793575056),(18,986407080080072911),(19,131944549711902),(21,13355924648407215857675),(22,435806883542358035070301847687),(23,14429692049),(24,6752269527285920596103),(25,104576326629737570555781146),(26,9150517408498885935224),(27,14362230870),(28,4868238852423188762918383685656586),(29,1058466322848497798),(33,1414163272303001611),(34,60149737269758787654810196241998233606),(36,104576695600647841765367834),(37,4464630028179209642009),(38,14496800913),(39,1053944578527281198),(40,311),(41,1053962173465280683),(42,76473413581726353521352849),(43,16107331696),(44,34759864332729216101965846),(46,16107044897),(48,1425454),(49,1080944732391997495),(50,309521584144435491191459741730),(61,131956093378672),(62,69822328519265724236292122),(63,4243016879569929216022),(64,103367400792108542871592982),(66,777520040665255825968759955489),(67,13356005721448724906026),(68,491552),(69,1085496717980836020),(71,247603725516224686323537100806),(72,1704025),(77,14362820694),(80,98416425255046),(81,14228750536),(82,134702389682331),(86,4868350299067870623202587168735263),(87,71032730812568866141888668),(88,131951261278320),(89,12214255649),(90,7859159751646554308748),(94,1121499673859096746),(97,264949393471234821048244518918),(98,7600743172038122463310),(101,517972787999858726),(104,9298240006262598221958),(107,1139547055905251443),(108,14942407690241203429452),(109,1787947744971800582),(110,4612194984015260409898),(111,1035930730847658123),(112,117659959230487),(113,4612203964823819771929),(114,13892845721),(115,119309226369078),(116,7933045819780329840787),(117,14228791503),(118,486447589735653418),(119,1823976541990764550),(120,20605366676720917908702815054700265506),(121,1139539363082395762),(122,14564384972),(125,12215099446),(127,7018293144695921571928420030791706),(128,16174973137),(131,981886983817388059),(134,579421831705618386133667209248),(135,14351832620417824284678),(136,409868250168680467),(137,11437445244293988343833),(138,1841990940500246534),(140,14942272559708702466054),(141,1139547611097399374),(143,752164366870962246),(145,1747451636638908488),(147,931024605758256128664122351638),(151,986399381552070794),(153,16711885004),(155,436943330585811472800078864689718490275866),(156,129205166981166),(159,1837523629186318408),(160,11806997197535364636704),(162,544983388365463574),(163,83566574952471),(166,100066095161398),(168,9335137998015282413751),(169,16711393425),(170,16174522513),(171,1288047087694594070),(173,8855274924974552252467),(174,1769933346462318598),(176,5111783779851611397373189702279190),(179,175925820104729),(180,136349911810081),(181,10201727009),(182,10537345169),(191,66528037625944),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,34758794277436860271902745),(199,99515601338502),(200,9335169526511208628397),(202,132505581248716),(203,8670811987840976789619),(204,4612203994514123972650),(205,1657439569421631592),(206,111829881547431942942285874),(209,1666451723256750181),(213,986407629835854027),(215,10847144907794660253702),(217,788223404620783751),(218,13892821145),(219,36574175475925384050245657),(220,1139539362612633714),(222,1080966727188471920),(224,13892812833),(225,1035927981128999046),(228,7302553858654636807934968194465862),(229,20771621605576233810990787261303758882),(231,10470236193),(232,1548320),(233,16712081568),(234,4243021385370123370522),(235,70730646931578211273465906),(236,7505115550092362133623752429551632),(237,136349643374625),(239,1277985),(244,47521726409786392713951341594420592646),(248,9774940824157369249809953751065154881345405730826),(249,10994736874783114616842),(250,10994736881380184383498),(252,129204227285038),(253,47152719195987749615919164),(256,1058470171138973835),(257,1058470170803527819),(258,614088989542148389490777800792),(259,837748703111888927),(260,1053944578930204810),(263,1472695771055865862),(266,33853944816845430664527916),(267,14564294809),(268,856725237389638826925274415130),(271,1139547611366039768),(273,411077715827796721407849408258558233034758),(275,1139547610761756872),(281,132505379897520),(284,416),(285,9335174029561348849864),(286,8855491060922825105507),(288,9298276037809067155484),(292,11807051246234089160734),(295,1053957225595887754),(300,2271877479334687806636249575604240),(302,1085466478256726191),(307,131953543487632),(308,2535600816102105216254874847871010),(309,114859759342610678390005820),(310,93698650796019503876988959),(315,1761313),(316,65893319920804791843020817),(317,11437499269896189689875),(321,4612231017211802509372),(324,102816485367922),(325,1823983689890258962),(326,102816619585650),(327,14351814606019314769930),(329,819754100241612915),(330,9150287690829002579996),(334,986403779598581906),(335,37783175096033157212422223),(338,1139510773296545907),(342,1253521),(352,68722698215453),(354,299616249482075199291347124249),(355,131951059271710),(359,1053928081825472543),(360,6936818045462168944774),(361,517963990832963606),(362,1121498023584948377),(363,9298240006267967348906),(364,32040297801453765893636102),(365,136351858475181),(369,1450016),(372,14362001441),(373,1139543212648243404),(388,16174932128),(395,2515266397298923014271456770277404),(399,139100771770541),(402,517946946456313882),(405,37783396492984790827851801),(406,222853085496281290389990891538),(407,6490650877843657917288518311641122),(408,21475328032),(409,896306371617738378730550288463),(410,21475229728),(411,175925887369248),(412,8855473083362115977238),(413,1139513520800637081),(414,7464236255727811446930856802123810),(415,309521583996802982460778831906),(416,8633923006042299809964),(417,9335169526511208890573),(419,98968060395688),(421,66528239034471),(422,14228791441),(423,16175005908),(425,37783175096029308653264927),(426,1053921485226065969),(428,1085497266461343889),(429,66528037503049),(431,12027664488512367419398),(432,12027736546106405347334),(433,2028387053914156230609479690960902),(434,138550948839478),(435,8560329705973458714759),(436,69823103931107737904537631),(440,1657386792527716369),(442,70730646931632093517660294),(443,119305132712039),(446,16980517037),(447,1035907085977788447),(449,9150670557827942711495),(450,1441290431706300446),(451,1049465170840576134),(452,1117019165787865203),(453,14429716633),(455,16711598166),(456,4243233054552609906714),(457,576945347090337350419834077318),(459,9298240003512141242456),(461,15053052125886106181711),(463,3991996744684384869592982791661288652735299618),(465,129205167063086),(468,47834259308566),(469,1445724207648178236),(470,1085496717511073962),(474,76473708761182572614697112),(475,71032730812578761746538634),(480,2250768519609297657881),(482,963203790936997240536834424849),(484,15503671382),(486,21476384800),(487,270233571908861974),(488,963874235381686358),(490,270248416054075421),(492,563013732679901244),(496,1504246261309063238),(497,59487983428382150590640564383324520527),(500,114363102478407),(505,132500815093791),(507,1116976276444995614),(509,11878760480),(510,4612167953620597448730),(512,132506722140336),(513,175929444237359),(514,3547423),(519,916146359718112981084990226462),(520,1761394),(522,842273747646120104),(523,13429788193594314154028),(528,1892466),(530,1058448728716075162),(533,8892393607397393727520),(534,846853145309220564801958363154),(536,3948067152569081397327),(537,120410819158130),(539,120410953375858),(542,74962293209700666021634215),(543,1135033560404377661),(544,1103501769634365555),(545,98967590625448),(546,6936818041063652671602),(547,1121528814138679501),(548,2028471242300489109506482273075206),(551,33067857343278268256500813882572209388418291269666),(553,139104395944096),(557,3154452512),(559,85771570913311),(561,68723436552224),(562,428),(563,4612167953620597465117),(564,119857237147681),(565,10470228001),(566,927827290380050463),(568,7583555601),(569,1540279456911474710),(570,1540279456911376406),(571,1540278906820018198),(572,75264524660114467851730974),(576,98967791960232),(577,8043622688235273388188),(582,26297162157928485549760538),(584,11807051242935553966112),(587,2039922),(588,16174522521),(589,777520040665260331767813251119),(590,14698152090),(591,1396172513025007638),(594,981872689965383758),(595,9335174030111171772494),(596,8855256894083166822423),(597,136904970019023),(598,9150688561780017594520),(600,1139540463868788850),(602,1139477232016949273),(604,1085484072120484009),(605,63779392602162),(607,1558295504352788506),(608,136903090479249),(610,15201202598604197003296),(613,120410617364555),(615,1139547061006008435),(617,1441271740009513050),(619,17594266632214),(620,819738698756382743),(621,1080992561818869790),(622,103372345032980684209872918),(623,238048294338592),(624,48384350765078),(625,1080966175620202557),(627,139100234809512),(630,7583686688),(634,544997684231667760),(635,517972787932512298),(636,15705333875),(637,129208120270962),(638,15705358563),(640,93702598165046504173453352),(645,1080966169043001376),(646,8634062633025991704721),(647,824257699667894444),(648,321),(650,1693419988130340967),(654,16980541472),(661,124807925784691),(668,9150666053128802877545),(670,6936818041062712983666),(672,15053047625036465766440),(673,13282196226605859799080),(674,432),(676,76171219020335034714685615),(677,1121528814205796553),(679,1053969871657287846),(680,8388870173),(681,1080992019110232232),(682,11437819058458370433062),(683,1117024664621220008),(685,4612231017210795745367),(691,50031738830877),(694,1139545410597290099),(695,62126433763345),(702,16711803040),(703,12618117929805699014681),(707,1085487921149665484),(708,113259361976353),(714,72544293987523164351414387),(715,1080994218401956012),(716,1135037413930401964),(720,1657386792527921232),(721,1657386792527921200),(722,1657386792527724592),(723,1139543211104600252),(725,9298240006267967594703),(732,1135007165749575709),(733,626472622134709627167687671923),(739,1121496366464622615),(741,1499250),(742,4026925088),(743,134704470073458),(744,134705409843314),(745,134704335839346),(747,15235178610),(748,14161436786),(749,1099002567986659442),(752,842271545871089778),(754,206716307144792),(757,463919145969901590),(758,921139219441970303187357696050),(759,420),(760,343),(761,175925820121117),(762,206716307046488),(763,103371201177185291808202822),(764,139104932561077),(766,1135043461982658675),(767,139104395944109),(768,1693419988130267224),(769,206716307144808),(774,1711436585663037500),(775,1103499570611110003),(779,15436898419),(781,113259496685702),(783,3691397142),(784,47832447205401),(785,139104060350578),(788,391843406298734618),(791,396364600662482975),(792,1139542662825287794),(793,32438948806682),(794,8121122904),(796,9150566911256583331915),(799,393248),(802,70730241085246973819846771),(803,120409073909917),(804,1058466323318284403),(805,9335137998015014060238),(806,1121516718302773363),(807,950359589014364275),(808,4612203964823819780118),(809,14497251535),(810,7896138809287613046923),(811,8892267506062165672111),(813,2312442300355490579888528234397719),(816,14315123789751604543522),(820,15089887040847405711394),(821,8053899350),(822,9335070435223637811314),(823,1085494517682487497),(824,3514655),(825,3547451),(826,1139543212648112304),(827,837768498281513018),(828,9335169526511544508531),(829,6899902034917157068915),(830,517972787932479526),(831,3547417),(835,3383583),(838,391845606865494045),(839,626472622134709627167352127603),(840,14499591230488700059682),(841,14794739135668052885538),(843,3187015),(845,10884029392041627942946),(848,11031603344631304355874),(851,16174547089),(852,1769505),(853,3481903),(854,3547439),(855,1139513521807401075),(857,8486430115492035682343),(858,2312442301262406305528384630046738),(859,886440030384621480387759759390),(860,119310971953353),(861,837732206746263575),(863,3547447),(864,1085496716705767594),(865,3416379),(866,8120565792),(867,1441281085925613600),(868,401447),(869,413),(870,80273610948638),(872,47832447205407),(875,3547457),(876,32989308665882),(877,1693488158186807399),(878,1117005965338992671),(879,1035908187906162790),(880,8121024600),(882,175925887229977),(886,265742616732360726),(887,8855419042361449373723),(888,129205167055002),(889,26391433527334),(890,7895891077217609244702),(892,11585257889863207108638),(894,13208413754460270772294),(895,1414162721943052317),(896,517964540790104090),(897,238056012824608),(898,1396179110094872614),(900,11806997150253545947166),(901,175925014822929),(903,175924612169745),(904,3514715),(905,1080944184179867760),(906,113648177709826069249294394),(907,1053922586415644778),(908,549957784193497929607120731413282958934050),(909,11879260192),(910,76473708761163329214783603),(911,1139540460647653546),(912,175933605888032),(913,1139544862251368657),(914,11409866798),(915,13245325261404917006384),(917,58830449360938),(919,3154378769),(920,3416427),(921,1134992876326101023),(922,3481963),(923,1612416773058781222),(924,409860003831472150),(925,1067473522573025395),(926,1139547061341495411),(927,15089999657227509891106),(929,15975668591229441146902),(931,138548934582302),(932,8486322008206566809616),(933,129206576603341),(934,265735469839654938),(936,1135043453391888414),(938,9298244509318174343337),(939,9334894770645156020338),(940,563012083009585200),(941,9298276019114752237646),(945,175930249535536),(947,8892168412026620747834),(948,1139544862251368652),(949,842273747041992818),(950,132502896582791),(952,10551929453568162258970),(953,579422134970316159343226077299),(956,6936818044912748806259),(958,1103481976277581939),(960,1441290985154633760),(961,175925820129309),(962,1085485721588998279),(963,1693422187489157224),(964,7505070978810781986970028349177906),(965,1950106471098531871),(967,111230030490276790905733150),(971,86441553801710807428620317),(975,13577884581332616077342),(980,11807051246234088898592),(984,6899902032168378056819),(989,74962256289203565623631904),(990,810742502202212376),(991,9334894774494520754291),(994,62266394973562410019053594),(996,64684246648839161850224670),(998,13873068562588793446430),(999,74962256072979097403523103),(1003,139102516641906),(1012,8389091376),(1015,76473708630562239562473587),(1019,1657386792527724591),(1023,1058466323251191922),(1024,1139547611097038878),(1027,1612415116274950179),(1039,7600900817820719300686),(1042,819735405792378934),(1044,102265051635847),(1046,708172733763010338040922243103),(1047,481918149437308975),(1050,981883686357368922),(1051,63225878470678),(1054,1139543210299195573),(1056,14698102859),(1059,70729761325728686972256298),(1060,517973337956999210),(1062,891425031574052344718489354278),(1064,1135006073687965820),(1065,113261911916591),(1066,139104597401805),(1068,70730646877534465519370282),(1069,37781108803955435071840278),(1070,69521277926230652866912298),(1071,139104597450957),(1072,1441220608355901472),(1073,14315123789751940145186),(1074,14905419600110645796898),(1075,842269349062525062),(1076,70730646787462470421659686),(1077,102816485294234),(1082,36574249186331140179812377),(1089,108203325485551235583762470),(1094,8486186851289478258711),(1101,7261682063565781206096727329161263),(1124,8634112156672665083962),(1127,931042135330241528719900909616),(1132,13959930009),(1142,8855473083357954695207),(1168,12618090908207934595091),(1171,13893189713),(1175,13577366650333239574575),(1176,2629919),(1177,131944684052510),(1178,3209981194294905790490),(1179,10470162465),(1180,6937153602761000305435512970862614),(1181,129206509478033),(1182,3449209),(1183,3088705),(1185,1085480771773603887),(1186,113259898847265),(1187,139104396075196),(1196,3383611),(1197,68722698223645),(1198,3481959),(1200,1441220607819079721),(1201,544999334170386520),(1207,68727597850712),(1209,108202661326189092844003375),(1211,11142297321521979711530),(1212,10551803340134145040406),(1221,13893157009),(1224,1703969),(1227,132503701938349),(1228,70730646931628243616350342),(1232,132505110650929),(1233,1139543212648317130),(1234,1139513522008596634),(1237,1139543212648112288),(1238,3514703),(1239,3449143),(1241,68723436568618),(1242,707150362641645626),(1246,1062978719843836079),(1247,32438814507037),(1248,13893214368),(1250,120410416455834),(1253,10551785325185745502233),(1255,3383607),(1257,2629943),(1262,3449175),(1265,1085496717980852429),(1266,28455182449),(1267,8634112154473641828406),(1271,129207314825421),(1272,3416445),(1274,132506654728361),(1275,500184299868763656465291255862),(1277,3416411),(1279,1135037413930401981),(1280,986406529787338887),(1284,130304208887976),(1287,563012083009732650),(1288,1085496717980688557),(1290,66528037167136),(1292,8486484121853924925523),(1294,138550948626493),(1295,62126433886240),(1296,1035930179346415677),(1298,86446276168209071780134943),(1299,1139535512979595432),(1300,886440030384621484793053626398),(1301,175930249535520),(1302,1441214007192444960),(1303,819754099772031030),(1304,1053905541636317214),(1305,13892788369),(1306,102816149790859),(1307,9150670557827942711496),(1309,3481969),(1313,127007553347719),(1315,596758434119240261596547211430),(1317,3449203),(1320,8043600154838469697559),(1324,563013731270230048),(1325,8486484158686758821927),(1326,981897980947316763),(1327,27505091709235301881978902),(1329,9298212975317508284491),(1336,1396146124410445865),(1340,12618036865563303231567),(1341,729121),(1344,3416435),(1346,1035945575932575878),(1347,11812552750),(1350,13651153631026661179442),(1353,80273610948654),(1355,1121528813064945871),(1356,132505044082827),(1357,517946396431958042),(1359,9298244509318241714383),(1360,118211325395022),(1362,13208332681418425950255),(1365,129207784136843),(1367,1035927976699158551),(1368,1139543212648317098),(1369,104576695600647841765384221),(1371,1540347076943732758),(1374,11812519982),(1379,103371644007166285533864018),(1380,139104597450987),(1382,1121528812259319953),(1385,4125806661722910743014263376384913609589063714),(1386,83568722632727),(1387,16980082805),(1388,120410617634963),(1390,1139514622124163105),(1395,11745444009),(1400,132505044328583),(1402,86445058993852977741291542),(1406,10537279577),(1407,26599578080272879938953242),(1409,16175005903),(1412,131951059410991),(1414,14020088508102268911676),(1415,491568),(1416,3449191),(1422,851282596235452572),(1424,1080943079432912926),(1426,114363102093451),(1432,1646752),(1435,1441220604195110944),(1436,15503638614),(1438,819734300642893855),(1440,851278746333962378),(1445,1053962723422486732),(1446,175930249314333),(1447,104576695564619044209549341),(1448,4612231017210124402720),(1450,13356005721448725102666),(1451,424),(1453,347),(1454,63779392733266),(1456,1139539913509396685),(1457,118761148645521),(1458,886401642377635721902182293551),(1459,139096341807136),(1464,16174932166),(1466,8671005645374336917638),(1470,13758603409),(1471,1504317179809054790),(1472,12765664862997775466522),(1473,16174932170),(1474,15906570445),(1475,3514711),(1476,131951059927073),(1477,139104932552885),(1478,927841588460568607),(1482,1139543208419590174),(1483,927827290380279867),(1484,9150638968851158327395),(1486,124528251687765581783891993),(1487,4464621029226359152672),(1488,247605539200129040543652315146),(1489,132506923425997),(1491,1396163716932059167),(1493,132502896590993),(1494,139104395829436),(1497,981863889644036127),(1498,8043618185727237677083),(1499,9335137998015349252265),(1501,131955220676655),(1503,14697521179),(1507,9335174029561348923596),(1510,13892821137),(1511,1612416773058781282),(1513,139104597008541),(1514,9298240006267967471818),(1519,12765709898993713274909),(1521,139104396075189),(1522,9298194903193631940710),(1523,130306826453197),(1529,130305953980587),(1531,129207314809039),(1536,222108463186019),(1537,1085496717980950733),(1538,1630361895557636173),(1539,13318999609771288756258),(1545,8855419025868774957083),(1555,15089945614031377539106),(1556,13208413748962376736809),(1557,128108608487631),(1565,9187577559522083152025),(1566,86441553801713007995387935),(1567,9298244509318241714379),(1568,132505044304017),(1570,127007486197895),(1576,114363102470279),(1577,12618090910408166268950),(1579,1085495618804785327),(1583,9298140900131283918875),(1584,1035927981598785670),(1586,109413152407687),(1587,8892366589104003604614),(1590,132502896558225),(1593,1053962173465280650),(1594,13892845713),(1596,103366643761299),(1602,13651113095330338922551),(1607,9335169526511208620205),(1608,623996742093032377856596500680),(1612,175929444130848),(1615,1058470171944542378),(1620,1396179110363324454),(1621,29922832695026112912244742),(1625,1135039612953682121),(1633,129207784546474),(1634,9664323631),(1635,13825605679),(1638,12617969311018801094687),(1639,927843788289327131),(1646,851283145722814619),(1647,98967590600734),(1648,9298244509318241452204),(1651,102816082665626),(1652,102816753819818),(1653,101716571013289),(1656,927843781712404511),(1658,8043744286519219970071),(1659,37783396502000237560561704),(1666,96768768680071),(1667,127005338452103),(1668,1058470170803527855),(1669,1058448728514551943),(1674,1310809),(1675,9335137998015349260457),(1676,127005405601927),(1677,119857237680263),(1679,13577348635934797389872),(1681,1085466478122246174),(1686,1441218404366417937),(1688,1139544862318485692),(1690,13893189777),(1691,9150422813659485626426),(1693,9150548930945954291766),(1694,1117024664621293736),(1695,623996742093032377855321178280),(1699,16174948399),(1700,15503081502),(1701,15637799081),(1702,1053962173465305226),(1706,1080994218401956011),(1709,13208386729564038815782),(1710,129207314800794),(1712,623996742093032377854448730280),(1714,8633913992795529773191),(1715,11812593703),(1718,9298276032309361516649),(1720,76473450479738993235148974),(1721,114363102445643),(1725,1116991675178483832),(1728,1035945026109628550),(1729,981870491076845706),(1731,247606446115881703097323814922),(1734,124806650757288),(1740,8043694750228364476572),(1746,103367622207080622914215958),(1751,9298240006267967332527),(1755,132506722099376),(1756,1035941169831927838),(1757,1396179110363324438),(1758,8375664084311025746090),(1759,1139513522210095258),(1761,1053941280395296874),(1763,927840490828922958),(1764,8486430115490425069607),(1768,963853886832238615),(1769,8633913996085943459883),(1770,85768014356507),(1776,851283145185796126),(1777,1035926881885814886),(1779,9150620988537844391975),(1781,1085495067438088337),(1784,1396163716931960863),(1786,129205167055017),(1791,777516413555760094553181634604),(1793,9298240005716868702286),(1794,11807051242930184871984),(1797,126454038577185),(1803,747805852612901954708832616486),(1805,71031291808897980798419078),(1809,1080962878159519856),(1812,111829881506892948957519927),(1816,9298244509318241558704),(1819,8634058125025498710151),(1821,1067482318263410859),(1822,70730646931628243549544618),(1824,14698496027),(1826,108203104088588605979025455),(1828,14698537165),(1829,96768768688167),(1834,138548129792079),(1835,138552290705532),(1836,131951059927087),(1838,1035941170838364191),(1843,1117005966950203423),(1848,11585046203638290464813),(1850,9150548933144977547322),(1855,1310801),(1857,842273747645841542),(1860,247610677356250354299502420008),(1867,837748700830187551),(1868,927843787483856927),(1869,119857236893723),(1872,1360149213027319846),(1874,12483747926),(1875,109412029908202684592807978),(1877,203417369329699),(1878,1085468127255675049),(1879,132505043869767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2072148cbab00c1 0x3a6c19242a18e66 0x1f940af8804854f 0x18e03187128553) (w 0xb2e6a481650f59 0x182166cc6d00c1 0xb9e1218237846e 0x180a131c26300c1)) (q (w 0xda41f6426b84d6 0xfb41a880588617 0x48c34b836080b3 0x5c00c867c8247) (w 0xc8e6fa8060802f 0x1820fbc1f700c1 0xc1c044436199ce 0xdbe62988e686d3))) (q (q (w 0x1dc21d0c30716a1 0x1c8403040138026 0x1b1c498882c874b 0x1bc403043b980c2) (w 0x25142f58e0a87eb 0x247c1a988c487f3 0xffe47389111036 0x26bc4ee812708e5)) (q (w 0x1b1c0304127927a 0x107e16989388827 0xdba21dcd0900c1 0x337a1b7c9dd024e) (w 0x1ec389447397c6 0x12f62ee8b5c80f7 0x75e2ee827103ad 0x203447482790f49)))) (q (q (q (w 0x2054211829e84f3 0x202c518880d103a 0x221c61e889e853f 0x2acc3f144c391d2) (w 0x3fa266c0fb10ee 0x1a343f540ff8ee2 0xc1404444d190ee 0x72e0e587e889ff)) (q (w 0x207228bc69b0a01 0x2874044452786d2 0xf2607f83c88a5b 0x1e742a6c02f0135) (w 0x51c3e180691b4a 0xab43ce45818932 0x160457a8069028e 0x2e1c338861310de))) (q (q (w 0xf222c0c89d08ca 0x184c08b83db0f02 0x119436789fb0ce2 0xf262c086cb0472) (w 0x14b407d8499028d 0x16041e486130e72 0x56435383f28793 0x1f8a1e4c3c90b03)) (q (w 0xf2421045838be6 0x134c24c8a508793 0x58c24c87ca89a7 0x134c376459188d2) (w 0x151436b861310ee 0xf261e4888f0b22 0x134e2a286d70f01 0xc0c0e381ef06c5))))) (q (q (q (q (w 0x1b1454d8ca9019e 0x22fc439873903aa 0x20ac4458a5d118a 0x7be2a286bf1172) (w 0x1394244830b01cd 0x184c26981ef080e 0x28ac46341ef8792 0x25bc44f430b9116)) (q (w 0x6d469b4591913a 0x333461e87e50b27 0x108c26184cd17be 0x1b5c18586110136) (w 0x15144fd8671170e 0x7bc309823908ca 0x18020f7c4210792 0x90c2988b37127e))) (q (q (w 0xc2e2ef85b50b62 0x24f459b89a10c01 0x18343bf877b0dae 0x177c183830b0ae6) (w 0x130e14588648617 0x101c24c8b9d0f95 0x26c2688ba7139e 0x239c1e488b70c22)) (q (w 0x223c309887704fa 0x11b20f7c42103de 0x2642266c9450932 0xf2426683f30816) (w 0xa3c33041ef83de 0xc0401f82550793 0x18cc31f87390606 0x221448b827d0db2)))) (q (q (q (w 0xfce08b88fb1096 0x2bd22cdc25506c5 0x1f0c0a38da50a9a 0x19c45c3879d055a) (w 0x21bc44c846508e2 0x56c03e45a9913a 0x184c2d481171102 0xc0c2cd407d83de)) (q (w 0x2243ca87a70d8a 0x5342c1415b971a 0x1d40ad82ad028e 0x151439c86d700de) (w 0x16a41f9807d00d2 0xe2a03ec1ef0c26 0x1f1c0adc09b02de 0x7540c68935172e))) (q (q (w 0x45c03e887304fa 0x1f60f786130b52 0x11c452882ad0f49 0x1afc30988771b76) (w 0x1f444788e30a8a 0x2b4440407d83de 0x41a056c61303de 0x26c211848d179a)) (q (w 0x10241f6861106a2 0x2b443784710f3a 0x1f8a056c07d0c26 0x184404d8c3d029a) (w 0x15140448405060a 0x238a056c613015a 0x12943e5418d88e2 0xd44268887502e2)))))) (q (q (q (q (q (w 0x1e94308898b0136 0x223c4738877031a 0x1f41ed8613015a 0x34c41b407d83de) (w 0x63615687c2815b 0x122c09141ef8f3a 0xea416983790032 0x1c4425f83c300f2)) (q (w 0x48e380842308ca 0x58c0b2883703dd 0x2cc13b82e901a6 0x108403e838b8c26) (w 0xf0e27f87e280fb 0xfce0ed816d0f65 0x28c5648455098d 0x1a92252c73d0cea))) (q (q (w 0x7ce0f984bf81de 0x2f8c3b38d170ced 0x2edc6bd44d18bfe 0x2b4c18080888b37) (w 0x8e412882551502 0x221448b827d0c7e 0x247a2d4c8fb1096 0x95428b45b186d2)) (q (w 0xd8a2dbc3030602 0x94412a806f00ea 0x34c32843638c7e 0x49e06981268b7b) (w 0x133a01dcc450075 0x2f8c2cd45bf8b0a 0x12643fc459b8bfe 0x247c071885b0fb2)))) (q (q (q (w 0x34c13e80610b36 0x26c44e88850dba 0xcac3458a2481c7 0x126469b87c3024e) (w 0x3a5a195c89f0a5a 0x222c437832b09a2 0x184c30880e30136 0x27c1c940e380fa)) (q (w 0xa7441485b305b6 0x4ec58e8175064e 0x115422e8419098e 0x2b245f1864309ca) (w 0x114c2c286790b7e 0x1f8c2de87fa813f 0x139420c8b8c8277 0x4ec08281d501ce))) (q (q (w 0x3744376429d943a 0x27c14e8499029a 0x1f4308809b01c6 0x18b42d8409f8c26) (w 0x2d9a071c89d0b52 0xcb214ec2ad1a6e 0x187c09a82db84fe 0x1e7414e852d09ae)) (q (w 0x222c43780d300d2 0xf0a193c4b3104e 0x34c376432b829a 0x26c193832b065b) (w 0x27c28980e30c22 0x108403e85590c26 0xee1d7803a813f 0x1e7204fc07d013e))))) (q (q (q (q (w 0x632071c0b3106e 0x2cc06980e302c6 0x594309827705d2 0x2cc0698837013e) (w 0x27c13b82e90c26 0x9f437f409f8842 0x38e44e88850ff2 0x2ca0c6c5b70661)) (q (w 0x1b3c2f943938c26 0x3a8442144d18d96 0xab4663459b82ee 0x15b439184ea8b53) (w 0x115428e456d88a6 0x1cf43088b4b0c8a 0x1156296809f00fa 0x135c41382db1115))) (q (q (w 0xb6e09a88370c3e 0x53424c851d828e 0x184c03e84b308aa 0x13945c2850c88ab) (w 0x2d9c04d879d0912 0x1d14445832706e2 0x151433980e30d96 0x190c2b984e30c26)) (q (w 0x27c22a808905fe 0x1fb41b140e380fa 0x2e5c18283c30fbe 0x115404484e301c6) (w 0x5bc28e40e38c26 0x12cc2b680e3029a 0x38e04f861300fa 0x51a193ca1d0661)))) (q (q (q (w 0x53416d80d302b6 0x1b2c36780e3064e 0x1084309807d0966 0x1645b3889c81c7) (w 0x122410b809b028e 0x1cf4581819501ce 0x16630980e3080e 0x227444c829d040d)) (q (w 0x16602c86110136 0x16419680fb0785 0x16630986110136 0x4bc0ba83a7042d) (w 0x164210412f8012 0x1f0c33f801280b3 0x34c24c876f0d16 0x287418a85e5024e))) (q (q (w 0x18445a885df0136 0x12cc413889d113e 0x16458180e70912 0x4e30980e300fa) (w 0x51c15c89d30661 0xd440828afe829b 0xe9c04d83e50276 0x28740a682170946)) (q (w 0x4c13e8489080e 0x1f402c8b0301ce 0x247a03ec61301c6 0xae432889cf098a) (w 0x9f403e8499028e 0x2c0c24480e70026 0x184c02c80e3080e 0x16407d852c8027))))))) (q (q (q (q (q (q (w 0xa0c44f407d8c26 0x134444e88971132 0x164209dc241143a 0x38c308809b0b26) (w 0x27c02c80130276 0x26c03e80d30dda 0x4e1c584210c22 0x5640da8c7502d5)) (q (w 0x4e009842080b3 0xf5203ec85d10b1 0x392c03040e3860a 0x43c46d86608277) (w 0x7c030410f822e 0x1b1450a818c803f 0x23ac41d887d04fa 0x26bc36586cf120a))) (q (q (w 0x1b2415b414d8bde 0x1345818e6682b7 0x78417580e30ff2 0x63630b8ab10e7a) (w 0xb7c2b084170e55 0x19a43a087610bda 0x17bc52583010606 0x79c1098560853b)) (q (w 0x84e0e380ca83cf 0x22431f829d039a 0x8e439881cd89e6 0x23ec2ce818d1222) (w 0x227400989091096 0x12b4320418d923e 0xab40268171005e 0x1e0c17f87b30ff2)))) (q (q (q (w 0x1b3c44e808908e2 0x104077429d8d96 0x63414e89168573 0x12643e8418d923e) (w 0x17c077429d8fe2 0x9641e280bf0172 0x1ed205cc1890cc2 0x94c37080bf95fa)) (q (w 0x5543da42538a76 0x18fc12980b900ce 0xc0418184990fb6 0x23fc44f859d143a) (w 0x2242328671109e 0xb6e0a38dba84a7 0x242a16fc21701f9 0x4c269825384a6))) (q (q (w 0x85c5814327831a 0xe2e203834306e3 0xab43ce80691116 0x2124744855e8787) (w 0x10f46ad85730a76 0x225c448823f033e 0x2a6410443c58452 0x9640348743199e)) (q (w 0x21bc61481471396 0x16743f2830d078a 0x2c4423286710a8a 0x1f0c41388910bde) (w 0x8a431f82110486 0x143c14b83c48413 0xc5c14c861e84b3 0x9644378c29028e))))) (q (q (q (q (w 0x2c446478209026a 0x225441388910bde 0x18fc10882431192 0x8ac42442098786) (w 0xd6429885730196 0x1e7467882431b6e 0x18fc104806100ce 0x6340448895112e)) (q (w 0x4c11c8731064e 0x1a41c587e68413 0x8ae24c82ad0f22 0x84a12cc2ad0f21) (w 0x1fb43db80b90a76 0x84e3f987f10fbe 0x163c11983451079 0x143c11f843d0533))) (q (q (w 0x167416d821301f6 0x17bc4d784650ce2 0x323c114863f0486 0x7ac22742138456) (w 0x1f7c3f6822b89e6 0x8aa11fc7f30fe2 0x1eb43d587950f4e 0x92c123823f02aa)) (q (w 0xc0c31f821300c2 0x63417f83050602 0x8e439883270b3a 0x94c04482090026) (w 0x1c52104c18d0026 0x1b2c3b282ff15ae 0x84e04480130412 0x11c43d584b50a99)))) (q (q (q (w 0x8ae48287f10fa2 0x1f8c0bf84931d49 0x2e211fc4e30f6e 0x23cc3ea853b1612) (w 0x1454301804d1086 0x19045b385dd0912 0x1d9416d822b047e 0x26bc23286710d96)) (q (w 0xc0418282ff0bde 0x96205cc63f0606 0x2d9a115c4e308e2 0x2e4115816f1a2a) (w 0x15cc0cd40b9860a 0x5414081f282df 0x5e4116820b007e 0x19c407189790dfe))) (q (q (w 0x38e2a2867308ca 0x8240c680b90111 0x15205cc2130026 0x11c405f405582e2) (w 0x22448c8a1d072e 0x82405c8013031a 0x18f40b784e48173 0x14542fa85dd0912)) (q (w 0x1b4c36a893d1476 0x227205fc5330662 0x5be36586cf1456 0x14c40268db71d31) (w 0x180c50e82430912 0x18b4044863f12de 0x2e436585df0eca 0x1b3c51580b902de)))))) (q (q (q (q (q (w 0xcc20c6c0b90d96 0x244185419b8756 0x22541a588988123 0x6340b783690bbe) (w 0x39d205cc0b90026 0x227424c8b670822 0xbfc36d864082df 0x5bc377818d8112)) (q (w 0x227444a86cb0eca 0x2e462f81070026 0x43c0d282b683e7 0x84418082e1019e) (w 0x20cc36283310dda 0x26bc36586cf022e 0xd34275410f8bde 0x172c5da41a582e2))) (q (q (w 0x45c47388df021e 0x43e05c801303e6 0x29e4156812f1115 0xd3c25a84890f86) (w 0x107421b84330136 0x2e40b784c708a6 0x11945c38895113a 0x63444c412f8026)) (q (w 0x22543658765025e 0x4be009889d113e 0x172a0b7c32d0fc5 0xcb407d418d8172) (w 0x10dc04d818d02de 0x40c0978105098e 0x135a087c0b9021e 0x4be08780b90d76)))) (q (q (q (w 0x5be3e882ad0f55 0x26c3b880fb0b05 0x19c436586cf0822 0x4bc05c818d08ca) (w 0x2e4208410f821e 0x101c6598c90825f 0xa2c432863e83e7 0x82636586cf10c2)) (q (w 0x1832105c865066d 0x1ad2109c5090a0e 0x26bc1898097093e 0x8ae2f780890c3e) (w 0x43c097809b01a6 0x225441388910172 0x2e60c6886f0026 0x2e409786290135))) (q (q (w 0x43c1b4818d10de 0x43e311834e8173 0xdfc3f8816d1c15 0x4c05c812f82be) (w 0x8fe1e385a0831b 0xfca129c5e704d5 0x96605c81df02ca 0x9ae0ac837709d1)) (q (w 0x63412c858100ba 0x17445b040b98172 0xcd20c6c9ef10aa 0x125c05c425984aa) (w 0xb6e6b889468503 0x242a170c3691225 0x2f9c31e430b9366 0x17242ee841d0ed2))))) (q (q (q (q (w 0x283c42743278b8a 0xd2e0bc817d107e 0x1f0a062c0c51189 0x2cc420d434d8096) (w 0x3194630437789d6 0xe5427b438b87de 0x1e46e482bc872f 0xf0e6b382bc8757)) (q (w 0xf0a1e2c40b0cad 0x22721e1c5ef135e 0x225c44a88830c0e 0x324107835e878f) (w 0x3c2067c0d3019e 0x9d4061420f8332 0x26bc15e807304fe 0xd7406143d58bde))) (q (q (w 0x14dc13f8275041e 0x6a444d82bd10d2 0x21bc44a88271122 0x17bc58889af112e) (w 0x1afc0d482ba841f 0x16141da810e87e7 0x223c040888a821f 0x10de2f88417912a)) (q (w 0xb6606a82d91c51 0x3002227c8410ac5 0xf9208cce290232 0x2a942988351187e) (w 0xf96464889b112a 0x172420e84cb0e55 0x1f2222ac5ef1496 0x124c025449f8822)))) (q (q (q (w 0x28c43a88c848097 0x17aa249c8051026 0x103451b44ad8912 0x2a5a175c9ab05d6) (w 0xd3444e44b5880e 0x131604d834d9cea 0x1820d8c1b100c1 0x6ec03041ff83fe)) (q (w 0x6fe0df80608377 0x182130c26100c1 0x97c03041fd83fa 0x96e12d806084bf) (w 0x18211ac23500c1 0x2b9c03044cb946a 0x138e62b806089a3 0x182286c67b00c1))) (q (q (w 0x33ac03041b38366 0xede1db80608a3b 0x18221ec43d00c1 0x352c030453b93ee) (w 0x160668280608ac3 0x1822c1cd6500c1 0x3ab4030458f9b7a 0xb4616880608b23)) (q (w 0x18216dc22905b5 0x111403045939c36 0x168668c8060888b 0x182240c48100c1) (w 0x109403040af815e 0xd061148340884b 0x1820dec1bd00c1 0x27d403045b1937a)))))))) (q (q (q (q (q (q (q (w 0x80610080608b67 0x1822a4c54900c1 0x341c03045b78eda 0x16fe32a80608b7b) (w 0x1822e8ccdd00c1 0x974030450f8a1e 0x175671e806084bb 0x18206fc0df00c1)) (q (w 0x342c03045e79b5e 0x17ae35780608bd3 0x18201ac03500c1 0x219c03045f18eae) (w 0x17fe4cb80608be7 0x18229ec53d00c1 0x2dd403046018e06 0x8a611483388c17))) (q (q (w 0x182001c00300c1 0xf140304339976e 0xf0e1e18060878b 0xba2030c38b00c1) (w 0x38a427d42e984ee 0x2eb4119438b89e2 0x18361218abc89f7 0x32a431f861d833e)) (q (w 0x1732311c5450d7e 0x1343ee462785fe 0x5fc16383050912 0x204c26988170112) (w 0x18ce05c88050a4e 0x5fc40b858505d5 0x56440986a90912 0x19411f832e85d7)))) (q (q (q (w 0x95419f87cd04a6 0x28ec4f886cf0eca 0x1b2c587848b091e 0x14cc0bf89e50472) (w 0xc1c409880f0ffa 0x106424c816a80cb 0x8fe0ac84eb03be 0xbac40e8065102e)) (q (w 0x2e4402863305d2 0x227c2ef871484ab 0x95405c881a85d7 0xcbe0cf8abc84ab) (w 0x1afc31f82430aaa 0x140c2e2433f8a8a 0x24c25f448f8a12 0x540bc820d03ea))) (q (q (w 0x32a415b82bb007e 0x2b4a0fac1a912ee 0xc0c65483010342 0x7d444a883b04fa) (w 0x100a106c24d0806 0x32a20fac24d03ea 0x125c12a44bf91da 0x181c19f800c8a13)) (q (w 0xea219fc2b304aa 0x34c3b88437177e 0x222c1ab8545080a 0xab456a4633912a) (w 0xcb46dd82c70c6f 0x1aa2196c5450d7e 0xe542b5858b0266 0x2254445835707c2))))) (q (q (q (q (w 0x13ac1f8857d05d2 0x2df423543e182b2 0x1aa4257813302d6 0x125c12a833f0ad7) (w 0x13b425f458b84aa 0x151435f82b30a16 0xf82322c58b0a17 0x185c12a8465135a)) (q (w 0x123c10643e18c8a 0xacc1f084bf04fa 0x1b3c31686190ab2 0x151435f86ad0d96) (w 0x9542c585ef1496 0x81a106c255092e 0x1343da42078982 0x5940a9879c87c3))) (q (q (w 0x2072154c8050552 0x13a225fc2e9015a 0x9dc0ac86490266 0x9e408b82488983) (w 0xa9c36586cf02a6 0x130425f8307064a 0x954106805d0552 0x32a208bc5090c8a)) (q (w 0x1afc485820d8352 0x256473842498a8a 0x98c1e24215842a 0x2e8c0998b0284f3) (w 0x126a153c255022e 0x118c35f8673060e 0x152a124c2490a8a 0x268c113839516fe)))) (q (q (q (w 0x1b92113cc030b0a 0x1b3c40e87db0782 0x434143c18d96 0x10c06680d5023a) (w 0x1514339861f0db2 0x22544b9888a8003 0x89e113864a878b 0x1d4490855103d1)) (q (w 0x2e1c2a2840501a6 0x2014259882708ca 0x34c4024075913e 0xd5c1138075082e) (w 0x22544458607001a 0x185c15381170566 0x9542328b87135a 0x45c16d824880eb))) (q (q (w 0x125c19f80750c2e 0x5640e9407584aa 0x1d612a811700ea 0xcb440241178c22) (w 0x45c0068075013e 0x5dc28b41178566 0x32a41818301038e 0x151435f80890c7e)) (q (w 0x9f42f78a4b091e 0x1a441818042838f 0x15540d7869d02ba 0x354066853f0bc6) (w 0x1b8431a86c30d7e 0x9f411c85450c3e 0x203c3fe82e914f6 0x206c40b815d900a)))))) (q (q (q (q (q (w 0x45c03a809f0a26 0xdf419c8472822f 0x12541e58214835f 0x66c52c86cf089a) (w 0x1d4451583070742 0x12643dc81af103a 0x9f440d859d0ab2 0x14040c38dfe8337)) (q (w 0x6c077869f0d4a 0x4244e78959056e 0x1fc0ea86cf0216 0x66c3ee83050f06) (w 0x9f43fe85130ab2 0x564353816a8037 0x42624c81ce80ff 0x27c402823f0035))) (q (q (w 0x2a6a00dc11700ea 0x62411880ef007a 0xc0c1808ca914e2 0x2c3c35f80d5019a) (w 0x9f42a2861f05d2 0x1ff440784ed049a 0x27c00d8817100a 0x126c3b1410b80ea)) (q (w 0xc1c36b86bf0ce6 0x1d404f8804822f 0x1e04515881c830f 0x1b2c3678075013e) (w 0xaf20cdc10b030e 0x1c620d3c0d5034e 0x47409a816914e2 0x69c06d80ef0d02)))) (q (q (q (w 0xb94021817903c6 0x177469882ff0db2 0x17241c585c5084e 0x1afc3398a4b091e) (w 0x144c2ac85450bde 0xb6c278827d05d2 0x42c00d8075013e 0x2072021c1870336)) (q (w 0x27c0218545022e 0x10840c3801b00ea 0x9342d1401b80ea 0x27e02c81c08087) (w 0x6e03a86050035 0x1d613e86d105d1 0x1d43fe83070001 0x17bc52584f31c52))) (q (q (w 0x2422000c2e904fa 0xc040474075829a 0x5dc0d6809504a2 0x32a46dd863f0112) (w 0x9f424785450d7e 0x1b3c12c85ef1496 0x476015810b8d96 0x1cc442181cd1209)) (q (w 0x292c13e848f0472 0x6741c741358bde 0x107425e8768829b 0xf1a0b4c4c7138a) (w 0x1dc426b800d056a 0x2c442a284050566 0x20140c3c01b0bde 0xc9c44c81690206))))) (q (q (q (q (w 0x6c2f78a4b1192 0x2e4319838e82d3 0x5a60b482b3100a 0x11c044830f1b0d) (w 0x5a444f819916aa 0x232444b889904b2 0x1b2c3678891112a 0x5a600d82390e62)) (q (w 0x205405c832d071d 0x71a0cdc01b0566 0x24120d7c19b09e6 0x6bc19341c1847a) (w 0x9f400d85ef1496 0xda41e041af82d2 0x7560da852c839f 0x73a0f1c0b90ea1))) (q (q (w 0x7560b481af03aa 0x13cc40983631179 0x9f4247817d0382 0x1c220f4c5ef1496) (w 0x34056881d060e 0xacc0e782ad0c0e 0x17140f186cb0d9e 0x17bc52582e103d2)) (q (w 0x6bc0b4827d0036 0x81c083416983aa 0xacc05c814d030e 0x225c44a85ef1496) (w 0x201444788990036 0xfc0f8410782d2 0x17242e2844b0852 0x15e475385ef1496)))) (q (q (q (w 0x1cc41ce855f0aee 0xfc5d041878472 0x157c2bc818704ea 0x41c4458ea7073a) (w 0x225444882390e62 0x5a444788971192 0x1b2c367889904b2 0x41e0cd803f8036)) (q (w 0xb1c4068bcd0df1 0x2b41c741878172 0x61c0a6880d0566 0x19cc15981c7020e) (w 0x5a42f78a4b0a8a 0xd8a056c03f04fa 0x343c4840f100e 0x9f42478b110566))) (q (q (w 0x152083c5ef1496 0x224086835505fe 0x6c36586cf066a 0xde4015835e80ab) (w 0x1bf40bf810b035a 0x1a5c3ae85ed1106 0x1cc458886610d26 0x1b3c12c848f0472)) (q (w 0x292c27985c90d96 0xc0c180827d0bde 0x20cc753882a8217 0xf8c3c4410d82f2) (w 0x2240858461033a 0x2c441598075021a 0x8e439885ef1496 0x1e2203ac27d0036))))))) (q (q (q (q (q (q (w 0x13cc2e48607023a 0x8e439885ef1496 0x15403a81c704fa 0x5a401f80ad0c5a) (w 0xe46dd40558036 0x79c61483310056 0x18fc46081350382 0x18b402a8905121a)) (q (w 0x151435f86cb0d9e 0x8e439885ef1622 0xe6056803f0036 0x41c2e2860703c5) (w 0x9f42f78a4b03d2 0xe40b480ad05c2 0xe43d4803f0036 0xd3201cc6cb0d9e))) (q (q (w 0x9dc0ac82a901ca 0x15ac05c403f85d2 0xba401f827d081e 0x17bc52581590ada) (w 0xad443440558036 0x10dc4458357033a 0x6c44a8897111e 0xba405c840e80eb)) (q (w 0x9f400d85ef1496 0x15b402a80750ad6 0x56400d85ef1496 0x227202ac03905d2) (w 0x1b2c3b282a905d6 0x124a03ac0550072 0x17bc52580ad8172 0x1eb2072c01b00aa)))) (q (q (q (w 0x2054167816502a6 0x40b083e0820f 0x57c0b280d303be 0x14d4224400185d2) (w 0xc945868399035a 0xc1c5aa867d0a32 0x202440e8db90056 0x1dd427985c90002)) (q (w 0x8e43988b110d96 0x292c13e848f05d2 0x204a000c05d0bde 0x41c000802b825e) (w 0x27c072805d0696 0x6c01c805500ea 0xe627689048003 0x2d7202ac50b0001))) (q (q (w 0x11bc06185c90536 0x14dc06a80cd1d42 0x226410781a9154a 0x2254464889b112e) (w 0x151435682b31122 0x6c2f78a4b1622 0x2abc41b40758002 0x1541748075041a)) (q (w 0x42a286bf0566 0x7ac106830a8003 0x4c402405584fa 0x181400040758002) (w 0x144c0e3407580ea 0x396000807501ab 0x174009815d1035 0x39400085130ad6))))) (q (q (q (q (w 0x3342ae82d881cb 0x2a6c41b8b81008e 0x3aac71484650e22 0x17bc52582e90846) (w 0x5940a987b4808f 0x9a085c81d0542 0x39400086050026 0x4360bc859a8027)) (q (w 0x31c27484dd0989 0x1ac3ce81ef055a 0x15b401f888f1116 0x5642328b870566) (w 0x6c00982e904ee 0x684047403f81ca 0x3a841808303019a 0xe44417803d106e))) (q (q (w 0x46402340c783d6 0xba42f78a4b11c2 0x564356856d018e 0x69c2f78a4b091e) (w 0x6c2a286bf04fa 0x52440b404785d2 0xfc023890d0722 0x1ab40008513021a)) (q (w 0x4c00d80e50a8a 0x1b2c3678e048003 0xfe03a80010036 0xe443f481491039) (w 0x1d40008013007e 0x4c03a808501ca 0x3942a286bf0ce6 0x2012009c4970003)))) (q (q (q (w 0x11e009803f8172 0x2240d283050fb9 0x18c402380b9058e 0x1d6009801b0002) (w 0x1d4042c0b90a4d 0x18f203ac013008e 0x13ac1bb85dd07a6 0x12240d2863500b2)) (q (w 0x56435481df1036 0x6c000863100ea 0x4fa009c0130172 0x33dc60280d906b6) (w 0xf64613818908a2 0x94c586851304a2 0x1941c28961060e 0x20543fe880f103a))) (q (q (w 0x11c05c881b102e 0x1b3c11c89f10e62 0x1d417486cb0eca 0x12bc07040598036) (w 0x72c13984e90c3e 0x41c18385750426 0x186402e834b0216 0xacc11c89f100b2)) (q (w 0x9dc0ac80470002 0x600d801300ea 0x4e39e85871695 0xadc023c61d0d89) (w 0x212c0e6890880b3 0x18b42ce80591222 0x8e439885450d7e 0x9f42f78a4b091e)))))) (q (q (q (q (q (w 0x354000801b007e 0x126437c4059807e 0x20342a286f50ce6 0x1640ac827708a6) (w 0x9f400080b91036 0x1f5c119403f807e 0x18fc17f8243175a 0xfe000803f0112)) (q (w 0x77c40684990de9 0x56422982771036 0xfe00080b9007e 0x1663c981550fb9) (w 0x16202ecd2d0f06 0x2034404856700d6 0x1740ac84530612 0x20540f586cb0d9e))) (q (q (w 0x2e400d88051036 0xc5a01fc03f0002 0xadc0e2805984ea 0x2af42c1819f0386) (w 0x22431f82430422 0xdf4316801b0566 0x1afc0008891104e 0x301c2a1405d8a8a)) (q (w 0x21a46ad81c506f6 0x2af42c1819f0386 0x18fc188830d0486 0x18641be859d0112) (w 0x225444b8891104e 0x6c24b85ef1622 0x1961598001007e 0xadc108824700b1)))) (q (q (q (w 0x151435f80890c7e 0x794122897680b3 0x164186839e80d7 0x167446480890c7e) (w 0x209c30c862d0002 0x17bc58881a91122 0xfc2a286ad00d6 0x16600d8897112a)) (q (w 0x16602c806500b9 0x554510405d8c46 0x1c2c0d480890f56 0x1b3c0008ca900ba) (w 0x1642a286bf0d96 0xfc302803f092e 0x1642b5803e80b3 0xa3c13f861e807f))) (q (q (w 0x1cb442681ad01de 0xc4c39f81890cc2 0x1b2c3678331061e 0x73202cc5ef1622) (w 0x1b3c51581c7109e 0x123c11c87310d96 0x1762f78a4b04fa 0xcc431f830f073d)) (q (w 0x17bc58886cb0d9e 0x17c02c406580d6 0x74c0b8879d0e1e 0x42ce8331143a) (w 0x224441386cb0d9e 0x2e430c803f113e 0x225400d88c9100a 0x6c01f80ac80b3))))) (q (q (q (q (w 0x17c30c805c80bf 0x16417080010b3a 0x6c01f85ef1496 0x40e9805e80bb) (w 0x1740ac85ef1496 0x16402a849080bb 0x151435f86cb0d9e 0x16602e801b007e)) (q (w 0x23241e2840707c9 0x17bc58880010566 0xba402e801b007e 0x45c489405980b2) (w 0x1afc02e805900aa 0x6e00d803f0a8a 0x196a02ac8050502 0xadc15d830f048e))) (q (q (w 0x1b2c36783310c7e 0x21202cc5450d7e 0x6c24b803f807e 0x8fc000401b80aa) (w 0x201200dc01b0003 0x600080b9007e 0x201fc73f0a81 0x7a000c01b0c0a)) (q (w 0xd4402783ef0762 0x200a00dc519033e 0x7e05c80010c26 0xe4a027c349178d) (w 0x38c2e640558002 0x176000886f060a 0x3ec3f184ff10dd 0xfdc2fa405f8002)))) (q (q (q (w 0x20345c08dd5036a 0x26c5428395075e 0x14cc40280030c2a 0x1c4440988171036) (w 0x2e4365876508ca 0x172c02f860900be 0x9ac40d407580be 0x2e440b80b91026)) (q (w 0x1d604f8074810b 0xd442af859f0a31 0x1e6c69a898b072a 0x26fc588873104ae) (w 0x21f427985ef0472 0x21fc14080fb0fc6 0x403a886f1102 0x356a04dc0011006))) (q (q (w 0x14cc2798b110036 0x205440988170bde 0x182403a80b91036 0x6e04d85cb0136) (w 0x206c409826b102d 0x6e04f801a80eb 0x6c04dc61300bd 0x6e00d80010726)) (q (w 0x4073811b06c9 0xf6c05c84970172 0x2b600088030036 0x2072063c40702a1) (w 0x201420380c70122 0x2b400d80b91036 0xe0a048c0ad0c12 0xfb41ca855f0ae6))))))))) (q (q (q (q (q (q (q (q (w 0x8e439884071706 0x24440a881309e6 0x2b430480b90036 0x2b430980ad0b96) (w 0x564184801a8123 0x2e4013401b8122 0x1e4a042c0850036 0x1ee43978b9d0a9a)) (q (w 0x1b2c05c881b0932 0x92c51987928123 0xc140b383370f72 0x6c20380910fba) (w 0x2e436586cf100a 0xc240424091810a 0x26c042c09102b2 0x21604280010726))) (q (q (w 0x2cc2ac805d092d 0x407d87e3010a 0x1746e9874c80bb 0x200c07d87e3020a) (w 0x182400d800110de 0x2403d401b810a 0xf6c22384a68013 0x1ee30480b280bb)) (q (w 0x216000832b10dd 0x185451486c90c7d 0x2145ab895d0172 0xb8c55e40858036) (w 0xbe01787aa8123 0x214056c60900bd 0x206c1fb817e810b 0x172a066c2ad018f)))) (q (q (q (w 0x331a02fc05f010a 0x6c663408582a6 0x17e04d805e81ab 0x2e440980cd05d1) (w 0x1d143cf409b80be 0x6c40486cb0136 0x2e440d88130a66 0x6c02a805e8037)) (q (w 0x6c05c88168037 0x402f80b30c12 0x10f202ac1550037 0x64455e850f0532) (w 0x28ac12182ff103a 0x1b2c367863f0112 0x201400088030036 0x7c02a80d50172))) (q (q (w 0x2e427f8804803f 0x7e05c801f0fba 0x1fc00f81090035 0x2b400dc01f0036) (w 0x15603c84cc803f 0x400d807b003d 0x11945c3841e8003 0x7e16e80008037)) (q (w 0x18202fc60b0001 0x18600081ff075e 0x104440b83b911a5 0x18203dc0011102) (w 0xebc21d86170b96 0x2a456c40618002 0x203fc001054a 0x1df4320409b87ea))))) (q (q (q (q (w 0x28042ca84ce815b 0x190434781810bf6 0x7f40fb82f10256 0x66448f40b98002) (w 0x14e43c340cd9212 0x1b2c3b289111226 0x36613b838881ab 0x1dc2071c0cd122d)) (q (w 0x6641ca88871c82 0x131a072c00d09ee 0x443582fd0c9e 0x242c2ba844e820b) (w 0x1cd42a2840501ca 0xe5c26440e596ae 0x66440e4107920a 0x41c07288130213))) (q (q (w 0x40f081290c0e 0x45e279890a8217 0x208cc2850001 0xa24000411d850e) (w 0x4d618d8000825f 0x209fc3190001 0x1784000414d83fe 0x4b6096800082a3)) (q (w 0x2095c12b0001 0xbcc00041298252 0x586177800082bb 0x2092c1250001) (w 0xbd400041218242 0x5a617c800082cf 0x20b8c2fb0001 0xc84000417f85ee)))) (q (q (q (w 0x61e17e80008303 0x20c8c28d0001 0x7f4000419b83ee 0x67e1768000833b) (w 0x20d3c31d0001 0x7c4da41ad85e2 0x70e2658000835f 0x20e3cb8b0001)) (q (w 0x31e400041cb8cda 0x73e2868000839b 0x20eac3b70001 0xd8400041398272) (w 0x79e674800083c7 0x20f4c4150001 0x366400041eb8a76 0x7c600f8e1683df))) (q (q (w 0x20fbcdbf0001 0x378400041fd8b1e 0x81e168800083ff 0x2106c5930001) (w 0x1114000420f903e 0x80e10180008423 0x2109c76b0001 0x1de400042158906)) (q (w 0x2be0578000844f 0x211ec4250001 0xd0400042498e3e 0x6f60de800084a3) (w 0x2129c5b10001 0x152400042558746 0x9ae191800084af 0x2139c4130001)))))) (q (q (q (q (q (w 0x165400040bd817a 0x9f6513800084eb 0x2140c5d10001 0x10ec00042858f62) (w 0xa265088000850f 0x2146c7bf0001 0x191c0004299863e 0xa9e56e80008537)) (q (w 0x2154cbd30001 0x179c00040df81be 0x1e00380008567 0x215ac5e90001) (w 0x21ac00042cf8bd6 0xd601a800085a3 0x216cc5f10001 0x17fc00042db8be6))) (q (q (w 0xb8629e800085bb 0x2136c26d0001 0xcec00042e59d06 0x65e0cb800085d7) (w 0x2022c01f0089 0x7c1154001934a 0xbb600f86b48457 0x120200fc01f00b1)) (q (w 0x15bc3cd405989a2 0x279c2e442ef9102 0xbc60648093012a 0x78e16881e300b1) (w 0x247a179c7710206 0x8aa043c911010e 0x241448c877101a6 0x1014440884311e6)))) (q (q (q (w 0x97c2c0422b8a8a 0x34c09d82bc85eb 0x1854003413b8d7e 0xbe630685cc85ef) (w 0x242217dc2430669 0xfec14042fd9732 0xa060b3818705fe 0x4bc180c25d150d)) (q (w 0x47c16643038502 0x2abc43f887306ae 0x10143e284d70ee2 0x474347411f8a8a) (w 0x2af2183c19f060b 0x664443430b9c6e 0xd44639430d90fa 0xc5e17f81688623))) (q (q (w 0x244218cc41106e9 0xc6e04388c50c72 0x22042088771006d 0x3a9c4394037902e) (w 0x230218ec87d10ee 0xc7e48288e31d4e 0x59a190caab03a9 0x3e2191c1cd015a)) (q (w 0x3e60a682b503ce 0x135c3888b8119e9 0x7520f3c00d08ca 0x7220eac321039e) (w 0x72614780cf0e52 0x2162022c1110089 0x185c0ea43259c06 0x151436b827283ab))))) (q (q (q (q (w 0x56e35f815a84e7 0x169a193c13500b1 0x60416c87d715e2 0x33842b08d6085b3) (w 0x5fa196c2430657 0x13cc022433984e2 0x1cd4485891314c6 0xdd2022c06f16ae)) (q (w 0x4840c7406f85ee 0x2f3c1f6433b824a 0x131a19fc4f3153e 0xe2426481ab004a) (w 0xb6c21c84c68357 0x1322082c389020a 0x2a3408b43418fde 0xbfc0bf827108aa))) (q (q (w 0x78406a80e30662 0x10bc1a086cb0d9e 0x131c2f78a4b083a 0x73c142814d0ee6) (w 0xd3c08280050356 0x1dcc263842f08f6 0x1414281cf029a 0x28a082c1ab020a)) (q (w 0x187a08bc0eb18a2 0x93c27241ab81c2 0x7440bf424f8992 0x41426385d9050b) (w 0x11740cf80aa820b 0xd2413a87690c86 0x11fc242847d0ca6 0x41404d838900a6)))) (q (q (q (w 0xd060cf868e8157 0x14a1a5c73d0329 0xd2c05582db06d6 0x2ae082809b0712) (w 0xa121a6c3cd02fd 0x360425c4307860e 0x284221825d090e 0x3d4142811d0152)) (q (w 0xb6c183873d0712 0x2860ce819b0136 0x28400282a50509 0x42440a40a18156) (w 0x66447040ab9026 0xba07ac8df11d2 0x2574441843f08e2 0x38c198804716ae))) (q (q (w 0x78406a86cb0d9e 0xc340ad86c4805f 0xa1413880d501c6 0x2840f082db00ae) (w 0x38a023c09b0a8a 0xc2c12180d50d8a 0x784082809b008e 0x26c0f980a1033a)) (q (w 0x3a9c5f240478142 0x3d607a88e28213 0x35403e8109063d 0x1cd40f0832501ea) (w 0x2032084c09b16ae 0x204c40a88091d4e 0xa96196863e82b7 0x66c05080470212))))))) (q (q (q (q (q (q (w 0x11e0f181050136 0xb82050c1eb108d 0x4bc0fb410983a2 0x110c2c0810883d7) (w 0x4260cd804703d6 0xb1c40482ad093d 0x4220f5c8131036 0x11c18c410985c6)) (q (w 0xb86082814d033a 0x10b425b86c5010d 0x5dc04c81150df6 0x1dc43c583a9007a) (w 0x2e1c338854501a6 0xf65ab873508ca 0x1f8c4438315066d 0xf4115408781f6))) (q (q (w 0x5de362881a807b 0xdac0068087007a 0xc2c029824306a2 0x78402382e10022) (w 0x42436586cf033a 0x1e2a008c14d020a 0x284443403d865e 0x11c20840a190ee)) (q (w 0x3401e854485c3 0xb84006822b0142 0xef408481e1008e 0x6740a681050022) (w 0x203426d80ec807b 0x28640a881d1012 0x4405082e30079 0x5340f081050212)))) (q (q (q (w 0x98431382108023 0x44084832b0486 0x46023814d0336 0x1f8c4438b4f10e5) (w 0xf643b80fb10fe 0x9d2008c01103c5 0x53432180b90e76 0xc344404047835a)) (q (w 0x9424340b990fe 0x51c00684a306d6 0x19c426b80b70ee2 0x2ac40b402588ca) (w 0x3b605c80250157 0x40c09582db008e 0x11e0a681e10022 0x534639847d0ca5))) (q (q (w 0x1a3c2fd8389033a 0x440d6819b0c82 0x18a082c047029a 0x34639836b005e) (w 0x19c40ce81030ee2 0x7840a680b908ca 0x4402381050156 0x7ca017c14d03c2)) (q (w 0x53401783890696 0x170c31a82fc805f 0x2f9c5c2841d0912 0x190432185dd04ea) (w 0x1eaa023c5ef1496 0x39543d787ad0332 0x1a40a38063855a 0x2e419280ab09ae))))) (q (q (q (q (w 0xa92023c047020b 0x40c02383890026 0x440d6819b03c2 0x1102009c14d005e) (w 0xc7443f4047814e 0x11c0c980228213 0x16ec34782ad055e 0x18a011c4a30c82)) (q (w 0x34011832500d2 0x1194388867101fe 0x135c0848147016e 0x2d5c39a815b0206) (w 0xd1417d84008047 0x29c074838706e6 0xa9468d81310e7a 0x4240a380230932))) (q (q (w 0x56c07f84d7001a 0x19c438887350026 0x1b2c2328b570d9e 0x66c0ce81ad005e) (w 0x4408181e1029a 0x8e19381668027 0x21fc44382831101 0x2f34137402f910a)) (q (w 0x17c26882551a36 0x1b3c00983a4808f 0x355432140138d96 0x346c1ba40639c92) (w 0x37c081877101f6 0xdc3e680a7801a 0x104432085dd00c6 0x119433881ad0206)))) (q (q (q (w 0x21a01bc6cb0eca 0x160416382430ee2 0x173c27284430812 0x45c21985db08b2) (w 0x104472482db001a 0x66c27e81030256 0x151436b84650ce2 0x4c139803702ba)) (q (w 0x104405340638022 0xb1a053c4650ce2 0x136c2b183951a6a 0x18c0538815103a) (w 0x4c5ab8735006e 0xde139801103c2 0xd0c0ba821709c9 0x7cc203830905b2))) (q (q (w 0x9cc009803704f2 0x28c35c80f2806f 0x21a031c6310372 0xb1c2a280250dae) (w 0x54439280291316 0x90c031862702ce 0x440818a871c92 0x9cc01b80df0026)) (q (w 0xc0c01b82730baa 0x382012c013006e 0x1f1426b8029855a 0xf3a031c00d006f) (w 0x139410b80a381c2 0x137c3a785a507e2 0x59c0528640814f 0x204c68f881a814b)))))) (q (q (q (q (q (w 0xbfc26f80a70e9e 0x1ec2588573014a 0x4c0818411031a 0x440a68a870486) (w 0x28c0b980f8814f 0x99c15581390042 0x28e17f821d0652 0x2de0fc825f068d)) (q (w 0x21a074c7711719 0x3a434386cf126a 0x59c138812f016e 0x34121814d0146) (w 0x14cc39340a38822 0x204c40d86b7103a 0x104403d800d0146 0x29c15980d109e2))) (q (q (w 0x4b40958a870486 0x4c00881030252 0x9f203dc025029a 0x4c2eb816704d6) (w 0x4403d8321029a 0x4c208407b804a 0x29e314800c8147 0x5da05bc511010d)) (q (w 0x95412180b7014e 0x44081807b0146 0x13ac10b817480f7 0x4a412985ad09ca) (w 0x5345438263075a 0x86010813881e7 0x206c6dc857f0f71 0x1c1c07083cf1006)))) (q (q (q (w 0xbfc01084df05be 0x36340b382b50556 0x3cc0fe85d7030a 0x2a1c1d6824304c2) (w 0x44081812d0256 0x3416e814d004a 0x86009807b0822 0x363409f8d1b00bd)) (q (w 0x175c12a816704c2 0x1ec16e80210642 0x940098011029a 0x17743e688168043) (w 0x1b2c3b2864100c6 0x3840b9802c80bf 0xb600680e902ae 0x1ee40e8b4d0fb9))) (q (q (w 0x1dc40168243010d 0x19c436b805f00f6 0xb6c00684650a8a 0x40c0cd81ad0822) (w 0x4b409480250026 0x2d2a016c0110256 0x190432185d317ce 0x17e09681291682)) (q (w 0x204c40d80bf102d 0x17c0b3806305fe 0x40c01b405f8206 0x34c0434037801a) (w 0x2fe2a284d70dae 0x4c0128411006d 0x15443ee40e98022 0x17c07480f9903a))))) (q (q (q (q (w 0x842088129005a 0xb60088013004a 0x1ec17d81cb09f5 0x6b42a280630dae) (w 0x13f420881290206 0x4400980250042 0x4c0168303005a 0x7ac1a18216805b)) (q (w 0x206c3e4801309ca 0x2024409843107e2 0xb40318815101a 0x840088103004a) (w 0x1f72009c0a3001a 0x4c40e83fd11b2 0x203421887c907e2 0x204c40d88151012))) (q (q (w 0xb4051800d00c6 0x4408180250042 0x4e09481de8023 0xa0a010c09f0021) (w 0x41c05580cd04da 0xc4423b402585d2 0x242a016c0d30846 0x12241fc405f86a6)) (q (w 0x28e174804d02da 0x16241bf84ad09d1 0xba40ac80d30146 0x110a051c1df0166) (w 0x3a60cd82db05ea 0x8411f80a300e9 0xa7c40440118022 0x1fc15940219026)))) (q (q (q (w 0x13c329407f847a 0x3f40ee8552809f 0x3c30784570c56 0xb6c08b8345098e) (w 0xb543038e490266 0xd54160400f8336 0x15c07287f31226 0x4cc02781e1001e)) (q (w 0x185c03f86071c92 0xbba007c2ad036a 0x3c0b482f305fe 0x181c00684650ce2) (w 0x1d1c590400f855a 0x13c0da82ad001e 0x185c03f8e490266 0x1024272400f8022))) (q (q (w 0xcd2072ce490266 0x5d4085890d06aa 0x151436b81e301ca 0x3924099804f0afa) (w 0x44007861700fe 0x1284563800c801f 0x107412780e58912 0x11945c3800f098e)) (q (w 0x73c30b801100fe 0x1fe25a8010801f 0x10d45c380e5069d 0x131c3b98465083a) (w 0x3c303807f0136 0xb6a007c011039e 0x4ac08181e101da 0x3924099804f001e)))))))) (q (q (q (q (q (q (w 0x137a03fc01100c2 0x2a1c12180bf0e8e 0x1514099804f00fe 0x184303800d1c92) (w 0x3c09481030022 0x9bc28e862a809f 0x18ec041841b071a 0x88405284e509d2)) (q (w 0x94c1598a870266 0x2e1203fc14d1986 0x20e13a8bf30c9a 0x6b404186430209) (w 0x13c03f810303c2 0x1fe0088617001e 0x13c041c607006d 0x1b32052c011001e))) (q (q (w 0x29466f8b210366 0xb3c19182ff026a 0x1fc007812d0256 0x1fc041807a80ff) (w 0x4402785450dae 0x95a027c00f0252 0x256c28c82430a62 0x1f746dc895d1462)) (q (w 0x2d5c4098b95103a 0x181c00684b5023e 0x4a402782dd01e6 0x4430c800f0206) (w 0x11c04d400f8c2e 0x94c0ea82b30b1a 0x194a023c617029a 0x17dc11d84890692)))) (q (q (q (w 0x346398d4d06a2 0xbfc19c404f8c0e 0x2e1c027801080ff 0x37c007804708ca) (w 0x2ac01680b8809f 0x37c2328b8701ea 0x7840f1402d801a 0x11c0278607005a)) (q (w 0x1902041c011001e 0x340e8817f03ae 0x3c02380110c0e 0x20402f8902814b) (w 0x4ea02fc0f5064a 0x5a413882ff07f6 0x17c0f08545030e 0x2e1c4fd803d01a6))) (q (q (w 0x294303800d08ca 0x11c11c80110106 0x2943038021001e 0x3c02380110106) (w 0x3403182188103 0x4402780838c0e 0x3c023823913f6 0x1752027c0810206)) (q (w 0x20c303802d03c2 0x27ec0408103009e 0x3c00880470472 0x4cc312885e805b) (w 0x106461d8174808f 0x71c27282a90902 0x4402384e9043e 0x42023c02d05ba))))) (q (q (q (q (w 0xc44317404f8c0e 0x20624480df001a 0x20407082d31019 0x2c0c24480e7095e) (w 0x340168011001e 0x12ac272404f809e 0xb40088407009e 0x13e11a8600805b)) (q (w 0x13c1e182710699 0x18c01e814f03c6 0x181c2a286d713f6 0x75411c8011008e) (w 0x754010800f005a 0x4400780470c0e 0x840318103005a 0x11c01681d50c0e))) (q (q (w 0x4424b8011001e 0x1aa4257846a801f 0x3a016c1590536 0x270400d40478d52) (w 0x1224257813301c2 0x5640088047005a 0x125c007827705d2 0xbec55e400f8022)) (q (w 0x371c19988508023 0x20d46f18dc31c46 0x6c428e82c88037 0x60409a8d83042a) (w 0x1ef2016c14d02ce 0x6bc0ff83d1058a 0xc22023c103027e 0xdc4148804702ea)))) (q (q (q (w 0xacc2c8823f0c2a 0x8340b38225005a 0x330c100803505ca 0x172c30b860904a6) (w 0x534007800300c2 0x4ac096861a805b 0xb40078003008f 0x185c2e540038136)) (q (w 0xb400780030642 0x74410340038136 0x27c00782f7005b 0x1860f48186809f) (w 0x3a031c609001d 0xb400740818c2a 0x56414d81de805b 0x1dcc2e5402d805a))) (q (q (w 0x3c0ce802d000a 0x78c001804f0102 0x4641a08190800b 0xa9c156845e805b) (w 0x1cd40ad82f90107 0x110c0d885cb16ae 0x5fc0fb800105fe 0xc027800f005a)) (q (w 0xb60cd81e1000a 0x2e1c174814b00bd 0x7840e8805f88ca 0x26e007817f0b96) (w 0x82052c1d90f45 0xb404085cb0136 0xc007804f000a 0xb9417a80a48137)))))) (q (q (q (q (q (w 0x1a404d827103d2 0x8419285ef1496 0x67401680810b96 0xc02781e10336) (w 0x1d2016c005001e 0x1732041c1810106 0x7a40d8808305ce 0xa640b4818705fe)) (q (w 0x7a2041c00f005a 0xb9204dc25f04b6 0x26c0e182370376 0x9c43c48069014a) (w 0x20c30a8021030e 0xb410985ef1496 0x3c001804f000a 0x8614c8060800b))) (q (q (w 0x1600786090009 0x110c17f81b105f1 0xb60cd81f702fe 0xb40f485b705c9) (w 0x66c0078005047e 0x8d46b0402d833a 0x5fa027c19b0362 0xcaa030c2f905fe)) (q (w 0x13c030811904ba 0x1411f819b005a 0x34fa016c003001e 0x18617f85cd0486) (w 0x5c4034c1190601 0xb42c8802100c2 0x3c002823f0006 0x1cec2e5400580c6)))) (q (q (q (w 0x3c32185970c2a 0x140d6819b0006 0x3c17b89988043 0xb6010819d0006) (w 0x2444481848912c5 0x15cc2cb807d170a 0x20e00a84d680fb 0x784016807d0c85)) (q (w 0x19042ee800f037a 0x140d6819b0006 0x8600785cb0042 0xb6c0dd80130021) (w 0x151436b80050256 0x334488402d801e 0xc037800e80fb 0xc540fd406f833a))) (q (q (w 0x6ec008409b8482 0x11404d812105b6 0x1bc192805f0106 0xb407a807d0102) (w 0x40c05585450dae 0x3c0de800503c2 0x3c2e580210006 0xac42fd82328043)) (q (w 0xafc00582db013a 0x440d881bb046a 0x66c39e85450dae 0x172c11f81ad02ba) (w 0x4600780050042 0x44027823f0121 0x4600780030042 0xa02010c18f00b1))))) (q (q (q (w 0x584347402d8022 0x4400280230232 0x172c00782990006 0x4c0164023801e) (w 0x16fc1ba4045800a 0x1417b802d04ee 0x13e0228003001e 0x62c0d9803102d5)) (q (w 0x4f409f81a70036 0x4840ac8003001e 0x9040b38005024a 0x13c016807502be) (w 0x1cd40118011008a 0xb0c392400596ae 0x172c00780050022 0x2c17c4005801e))) (w 0xa640b382ff026a 0x17 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(1,15772467246),(2,136355549855790),(3,117661637206151),(4,1080984320984793200),(5,76471310400690476431032352),(6,14362787926),(7,15436529710),(8,136354878283822),(9,14698111009),(11,63229100089351),(15,2535583481010590713603295122047008),(16,6346445653566349688878),(18,231992561293567987472876308342112257658459740520661025),(19,131944549711902),(20,117659959173143),(21,15435874337),(23,623996742056138863314656002102),(25,104576326629737570555781146),(26,1117006518450847790),(27,7896134305136886677535),(28,1080990361251602464),(29,129208120205519),(30,856730678146176996344949293087),(31,2535578530763325079249585648762914),(33,1657386792527921199),(35,120410348937350),(36,104576695600647841765367834),(37,544998782669348889),(38,14496800913),(40,311),(41,1053962173465280683),(42,1085480763048337439),(43,16107331696),(44,98967590617134),(46,1139547611097555151),(48,623996742093032377855321112608),(49,16711991342),(50,27587237364549848229505221950135171011674642858016),(52,1085468127524110382),(53,11142315362309238022189),(61,1441290429692903454),(63,10335264819),(65,17594266632199),(66,136903023370287),(67,11807051214339392798752),(68,491552),(69,1085496717980836020),(71,247603725516224686323537100806),(79,1695777),(80,76171182126839191988158494),(81,1035941176206958623),(83,7896026148918587023386),(85,76171182126845782951018526),(86,9334899278094550581363),(87,8670987648018660163630),(88,131951261278320),(89,12214255649),(90,7859159751646554308748),(91,1135007165279764512),(92,623994323983120690773282439210),(94,136901815599274),(97,264949393471234821048244518918),(98,9150512885652033036366),(99,9150269669832617811998),(101,517972787999858726),(103,193140409412957761349448032266),(104,9298240006262598221958),(106,76171477301774766809440362),(107,1139547055905251443),(108,1117019163639832609),(109,1787947744971800582),(110,4612194984015260409898),(112,117659959230487),(113,623996742056120814831286444074),(115,119309226369078),(116,810741950969946158),(117,14228791503),(119,1823976541990764550),(120,20605366676720917908702815054700265506),(124,138548934344734),(125,12215099446),(127,470998320466051795553780915749505871372314),(128,16174973137),(131,594280740171977894985959563306),(134,166042362306595),(135,76473708761182572412862578),(136,409868250168680467),(137,11437445244293988343833),(138,1841990940500246534),(140,12282405043),(141,1139547611097399374),(142,12148170899),(144,10537361555),(145,20106906165921267037176037952750567446),(146,10537361547),(147,127243907144467899847467039),(148,14698127515),(149,14698111123),(150,14698111115),(154,16980091061),(155,436943330585811472800078864689718490275866),(156,15771942958),(159,12685058205),(160,11806997197535364636704),(162,544983388365463574),(166,15771983918),(169,16711393425),(170,16174522513),(174,12013887643),(179,12617924778),(180,12617859226),(181,10201727009),(182,10537345169),(183,126450682494992),(184,103366039781530),(187,136342663331870),(191,12617924762),(192,16980091037),(193,98416089710726),(194,124804368777350),(195,11946770586),(196,14905419600110310195234),(199,99515601338502),(202,132505581248716),(203,1058445979601313907),(205,11611234350),(206,11476754478),(207,12685041835),(209,1666451723256750181),(210,14228365457),(213,963870386016411698),(214,12684976283),(215,86322065752154),(218,13892821145),(219,36574175475925384050245657),(220,1139539362612633714),(223,127004801294382),(224,8855491124144945102947),(228,32702437332454480851705722888155690388986840408074),(230,12617859219),(233,16712081568),(237,136349643374625),(239,1277985),(241,11409768494),(243,539806541374907979988367302682),(244,100617327837352),(247,981896331814846620),(248,91284894117780385517895718),(249,9298276038364058403023),(250,6491138687271034112440052677533743),(251,139100369076378),(257,129207784521867),(258,614088989542148389490777800792),(260,309521583516948913875558064146),(261,1000352269497775491762478137376),(263,927827845304074318),(267,14564294809),(268,856725237389638826925274415130),(273,411077715827796721407849408258558233034758),(275,846776797584769139),(276,8855473083357954695190),(282,97318256042030),(284,416),(286,129204562903086),(287,1974305),(288,9298276037809067155484),(292,139104060088490),(296,1053945678844493871),(300,175929444081696),(304,132503030800430),(305,132503030603822),(308,2535600816102105216254874847871010),(315,1761313),(316,1085481321864765486),(317,11437499269896189689875),(322,11946639392),(323,129207784521774),(324,132506923581613),(325,1823983689890258962),(326,1139510772894089331),(327,14351814606019314769930),(328,132502560841774),(329,819754100241612915),(330,9150287690829002579996),(332,16980041901),(333,14698152093),(334,1085493960878817304),(336,138548935098401),(339,139100905734177),(340,16980541597),(342,1253521),(348,1823999083052941318),(355,131951059271710),(357,8634116637182481219617),(358,132502292406318),(360,12148097178),(363,9298240006267967348906),(365,94018043166766),(372,704545),(373,139098959618201),(374,282280554353289553171869614098),(376,916146359717950851494646571027),(379,13893034119),(382,9150639029324633497699),(386,5132063720527541265754398873772147),(395,11409768509),(397,7342856273263739399358935544504362),(400,8670987648019868114990),(403,1139514621117677614),(408,21475328032),(410,21475229728),(411,175925887369248),(412,12617728051),(413,99516339675270),(414,7464236255727811446930856802123810),(415,7261726632733512488302098630140007),(416,5132063720527541229725601855004787),(425,37783175096029308653264927),(426,1053921485226065969),(428,1085497266461343889),(431,12027664488512367419398),(435,8560329705973458714759),(439,1042420474522404676952757035030),(440,132505044353177),(446,16980517037),(447,1035907085977788447),(455,16711598166),(461,15053052125886106181711),(468,47834259308566),(469,6288116491816483679071804720406550),(474,76473708761182572614697112),(484,2028377149487147582856308617043978),(486,21476384800),(490,19109822904840388723010964683852341270),(500,114363102478407),(505,1950115267191627798),(507,1116976276444995614),(511,623996741834705890030578982999),(513,175929444237359),(514,3547423),(520,1761394),(528,1892466),(533,8892393607397393727520),(543,1135033560404377661),(545,98967590625448),(557,3154452512),(562,428),(563,4612167953620597465117),(564,119857237147681),(565,10470228001),(566,927827290380050463),(570,1540279456911376406),(572,75264524660114467851730974),(582,26297162157928485549760538),(587,2039922),(588,16174522521),(590,14698152090),(594,626472622171607635956560248947),(595,9335174030111171772494),(596,8855256894083166822423),(605,63779392602162),(609,30225064172451617707384850),(617,139104396075040),(619,17594266632214),(620,819738698756382743),(624,48384350765078),(625,1085495618804785198),(627,139100234809512),(630,7583686688),(634,544997684231667760),(636,15705333875),(650,1693419988130340967),(661,124807925784691),(674,432),(679,1053969871657287846),(683,1117024664621220008),(685,4612231017210795745367),(688,15637749806),(693,2039841),(694,1139539363283337331),(708,113259361976353),(712,1085468126920122414),(716,1135037413930401964),(720,127005405274158),(724,13825679407),(725,9298240006267967594703),(729,132506654679086),(732,1135007165749575709),(734,127005002620974),(739,1121496366464622615),(741,1499250),(742,4026925088),(754,206716307144792),(759,420),(764,139104932561077),(766,1135043461982658675),(769,206716307144808),(779,15436898419),(783,3691397142),(784,47832447205401),(788,391843406298734618),(795,79720431935511),(799,393248),(805,9335137998015014060238),(807,950359589014364275),(820,15089887040847405711394),(821,8053899350),(823,1085494517682487497),(824,3514655),(830,517972787932479526),(839,626472622134709627167352127603),(848,11031603344631304355874),(853,3481903),(854,3547439),(857,8486430115492035682343),(863,3547447),(864,1085496716705767594),(866,8120565792),(869,413),(870,80273610948638),(875,3547457),(879,1035908187906162790),(889,26391433527334),(890,7895891077217609244702),(894,13208413754460270772294),(896,517964540790104090),(898,1396179110094872614),(904,3514715),(905,1080944184179867760),(907,1053922586415644778),(909,11879260192),(910,76473708761163329214783603),(914,11409866798),(915,13245325261404917006384),(917,58830449360938),(920,3416427),(922,3481963),(923,1612416773058781222),(926,1139547061341495411),(932,8486322008206566809616),(933,129206576603341),(936,1135043453391888414),(938,9298244509318174343337),(940,563012083009585200),(941,9298276019114752237646),(952,10551929453568162258970),(953,579422134970316159343226077299),(960,1441290985154633760),(962,1085485721588998279),(967,111230030490276790905733150),(971,86441553801710807428620317),(989,74962256289203565623631904),(994,62266394973562410019053594),(999,74962256072979097403523103),(1003,139102516641906),(1019,1657386792527724591),(1023,1058466323251191922),(1024,1139547611097038878),(1042,819735405792378934),(1054,1139543210299195573),(1060,517973337956999210),(1065,113261911916591),(1073,14315123789751940145186),(1074,14905419600110645796898),(1089,108203325485551235583762470),(1094,8486186851289478258711),(1127,931042135330241528719900909616),(1142,8855473083357954695207),(1171,13893189713),(1175,13577366650333239574575),(1177,131944684052510),(1179,10470162465),(1181,129206509478033),(1185,1085480771773603887),(1186,113259898847265),(1198,3481959),(1207,68727597850712),(1211,11142297321521979711530),(1239,3449143),(1255,3383607),(1265,1085496717980852429),(1267,8634112154473641828406),(1279,1135037413930401981),(1284,130304208887976),(1290,66528037167136),(1292,8486484121853924925523),(1295,62126433886240),(1300,886440030384621484793053626398),(1302,1441214007192444960),(1303,819754099772031030),(1304,1053905541636317214),(1305,13892788369),(1313,127007553347719),(1315,596758434119240261596547211430),(1317,3449203),(1325,8486484158686758821927),(1327,27505091709235301881978902),(1341,729121),(1344,3416435),(1347,11812552750),(1350,13651153631026661179442),(1353,80273610948654),(1359,9298244509318241714383),(1360,118211325395022),(1362,13208332681418425950255),(1365,129207784136843),(1367,1035927976699158551),(1368,1139543212648317098),(1371,1540347076943732758),(1374,11812519982),(1382,1121528812259319953),(1406,10537279577),(1409,16175005903),(1412,131951059410991),(1415,491568),(1426,114363102093451),(1436,15503638614),(1438,819734300642893855),(1450,13356005721448725102666),(1451,424),(1453,347),(1457,118761148645521),(1458,886401642377635721902182293551),(1464,16174932166),(1472,12765664862997775466522),(1475,3514711),(1476,131951059927073),(1482,1139543208419590174),(1486,124528251687765581783891993),(1487,4464621029226359152672),(1491,1396163716932059167),(1497,981863889644036127),(1501,131955220676655),(1510,13892821137),(1514,9298240006267967471818),(1521,139104396075189),(1531,129207314809039),(1545,8855419025868774957083),(1556,13208413748962376736809),(1557,128108608487631),(1568,132505044304017),(1587,8892366589104003604614),(1612,175929444130848),(1615,1058470171944542378),(1621,29922832695026112912244742),(1634,9664323631),(1635,13825605679),(1647,98967590600734),(1674,1310809),(1681,1085466478122246174),(1693,9150548930945954291766),(1694,1117024664621293736),(1699,16174948399),(1700,15503081502),(1710,129207314800794),(1718,9298276032309361516649),(1721,114363102445643),(1756,1035941169831927838),(1761,1053941280395296874),(1763,927840490828922958),(1764,8486430115490425069607),(1777,1035926881885814886),(1779,9150620988537844391975),(1781,1085495067438088337),(1784,1396163716931960863),(1797,126454038577185),(1816,9298244509318241558704),(1821,1067482318263410859),(1826,108203104088588605979025455),(1835,138552290705532),(1836,131951059927087),(1838,1035941170838364191),(1855,1310801),(1872,1360149213027319846),(1879,132505043869767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2c0b3859100c1 0x44002823f0b22 0x14034800f0006 0xe031800f0022) (w 0xc54443879711d1 0x16120807b0662 0x155a005c09f0509 0xfb4297838d0ac2)) (q (w 0x24da007c1bf06da 0x460fb800101d2 0x2ecc3da83530f59 0x90409f80e90b12) (w 0x44050815f02ca 0x340bf8773050a 0x6740f080030c22 0x1e92008c23d0016))) (q (q (w 0x1ed41aa87a101ba 0x600081de8037 0x6a011c1590939 0x9045878489009a) (w 0xc6c0b2815f024e 0x78417f80230142 0x8f45ab87350bde 0x15c0bf800105d2)) (q (w 0x2c00882850166 0x4612185a08017 0x61c001800b0841 0x64c69e854e8017) (w 0xa4c0df836d1486 0x6e0a6800305b6 0x6c08e814d0681 0x6aa011c19b0016)))) (q (q (q (w 0x131c00280fb036a 0x11943388611001a 0x8c05485450dae 0xc00582710036) (w 0xc140cf80ac800b 0x6e0a6819f0336 0x1dcc0508ba70079 0x11943888611001a)) (q (w 0x1400d85450d7e 0x9c40f0814d033a 0x2ce2011c0030016 0x131c050803d174e) (w 0x1afc00d80230152 0x1423285450e22 0x2c0f082710006 0x6c0054005829a))) (q (q (w 0x8e5d380a08037 0x9dc0ce81e10ee6 0x5342a286bf05d2 0x2a42638022805b) (w 0x27c2a286bf005a 0x1417480b30036 0x2c0a681e104e2 0x1a2a002c0030842)) (q (w 0x140f1400b86de 0x14bc27183ec800b 0x2af200dc1bf06da 0x8e0a68e310a46) (w 0x27fc52385af1855 0xc11a84c9074e 0x53427c8023029a 0x2a7a011c003000a))))) (q (q (q (q (w 0x8c20380530a42 0x16cc22181f702fe 0x66c002814d0006 0x110c00d82db023a) (w 0x66c00280030b66 0x1d52011c14d09f2 0x18443b9402d84c2 0xc60a6819d0006)) (q (w 0x21cc43b84670fc5 0xf6401887f110e 0x1034080805b0169 0x55472b85df0856) (w 0x1362a38366808b 0x1400185b309cd 0x1662027c2850336 0x674022814307ae))) (q (q (w 0x341ff82a3033e 0x110c08e80310c22 0x66c0018005005a 0x534011804f050a) (w 0x1b5c069807a808b 0x11401e85450c3e 0x4740188611001a 0x9c4027802d0886)) (q (w 0x140018023050a 0x1411f814d0336 0x16001842103c6 0x39c069800b0ee1) (w 0x17ec07584e50912 0x2e308800d0c82 0xb1c40682ad0de9 0x6b4081800b1006)))) (q (q (q (w 0x3c16d812b0c22 0xc002814d09f2 0x206c31488848017 0xb626a87008047) (w 0xba018c80d103a 0x90401886290b72 0xb6c090812b0016 0x18440068023001e)) (q (w 0x40c0a684f90006 0xb443b400b800a 0x9040188629110e 0x4ac090800b0d1e) (w 0x1844006800f05b6 0x6b40cd81030006 0x2e0a684f9000a 0x3401180110d89))) (q (q (w 0xc09582db0c22 0xa007c0050206 0x3fc10c40118c22 0x1c440078011001a) (w 0x40c00584650ce2 0x15b2005c14d000a 0x29ec1b7400f82b2 0x864011c0d30023)) (q (w 0x3e1748103001e 0x8640698d1506dd 0x11942f787110026 0x56417480b3013e) (w 0x53400281030016 0x1c743e280f88017 0xb3400685b30886 0x6fc308801b009a)))))) (q (q (q (q (q (w 0xc094812b05b6 0x140d6819b0206 0x4e005814d09f2 0x1cf41dd866f1079) (w 0x16cc22181ad033a 0x2c0a680130336 0xac2016c0050006 0x13ac2fe817501ee)) (q (w 0x27401684071606 0x6c22182db0242 0x66c00182790b66 0x13e4002815d035a) (w 0xda00dc00b029a 0x14001801b0c22 0xb45ad8218805b 0x40c0018611001a))) (q (q (w 0x6c009814d000a 0xc210800b047e 0x4b40c282868017 0x89a009c3af0256) (w 0x4940c780d10302 0x14ac1f7401b8242 0xb605781ef0e4a 0x6c016828d064d)) (q (w 0x1400185bd0026 0x14a4392402f8016 0x6c016802f05ae 0x1400185bd0026) (w 0x11c00240138016 0x4c00580030b7a 0xc8429481388037 0x14009801b005b)))) (q (q (q (w 0x29c36640138006 0x4b42de8611104a 0x1408180030256 0x1c6c543401b8016) (w 0x2ce2017c00b006a 0x14081800301fe 0x119438886710036 0x2ce2018c013005e)) (q (w 0x119438880310432 0xc009801b005e 0x8200dc0050206 0x16f40cb8121024a) (w 0x5d427540218006 0x1b04148840706e2 0x6c00280210016 0x16f454940218016))) (q (q (w 0x2c002812b025a 0x14010802d0006 0x2c940c140218006 0x9240b381cd0b5a) (w 0xa345438059026a 0x2a7a016c0030b7a 0x101c39283ed0a4a 0x2c00d8005005a)) (q (w 0x5da010c0210006 0x90c131800d0f8a 0x140818a870c22 0x84001800b0036) (w 0x1c5a010c09f0037 0x4940d7820f0066 0x11a2016c1030242 0x9041508049008e))))) (q (q (q (q (w 0x3c1748103005a 0x16f42f784650e22 0x1400180210026 0x8fc00d80b30016) (w 0x184c00184210036 0xe00186050006 0x242c4898d6d1c89 0x223430f4005910e)) (q (w 0x2e2f789af056e 0xbfc0cf80010111 0x3e3dd80028003 0x15a43dd89270fed) (w 0x1b2c3a286430ae6 0x9c3e780010006 0xab470540138006 0x1aac0f0824d12ee))) (q (q (w 0x4c059800316ae 0x205c4768df08037 0xba4059801b0043 0xc2f789af0026) (w 0x190c10d868e8027 0x9a000c0130002 0x1bcc3a48067013e 0x40018b09198e)) (q (w 0x25dc359400183c2 0x2cc5dd824d1d42 0x16ac5ab800f0d56 0x1f3a007c0030c2e) (w 0x6e013801389da 0x204c55781490245 0x3a844bb8de714b6 0xba45ab86ab049a)))) (q (q (q (w 0x2a0413b81a30166 0x84016c0030472 0x26bc00d82e90166 0x784001800f0bde) (w 0x2ac50a87ce801f 0x1200dc0d501c6 0x35405c8107004a 0x17bc4d78b5712ba)) (q (w 0x8a2002c0030036 0xba40698005005a 0x3c05c80ab0036 0x600081e10006) (w 0x1600083170111 0x5940b181f502dd 0x204a007c0b30006 0x1aac4d7800f03ea))) (q (q (w 0x1b2c5ab85ef0d9e 0x61a007c0b30006 0xba2012c4c70c9e 0x2d9440d40238046) (w 0x8400780231026 0x2d5c2f7895d135e 0x1417480b3004a 0x5c2000c0010006)) (q (w 0x7840b4400584e2 0x9635081f08047 0x32016c4ed0005 0x17bc4d786071be2) (w 0x220440b8001005f 0xc6016800311da 0x2022019c24d010d 0xfc41ee839507ce))))))) (q (q (q (q (q (q (w 0x173418981f0806b 0x36c14586a310ca 0x238c5ea83950222 0x1cc03685ab1276) (w 0x1ebc48c85591776 0x23cc40b884300ce 0x243201bcb570d56 0x1fc201ec1c100ca)) (q (w 0xc0d4874902a6 0xba40af81651be2 0x1162f789af0166 0x6000856b0061) (w 0x8bc362403189a6 0x1260018de7008f 0x219415b827f0515 0x20aa026c83f11de))) (q (q (w 0x14141ca80f107de 0x19f4065872b06a2 0x25dc03c804d09e6 0x26bc3828b570d56) (w 0x8b431f404d8bde 0x130a026c04d009f 0x242415b86c504fe 0x1c14026883b11d6)) (q (w 0x17bc4d7862d0092 0xf3432140498006 0x1b2c36788490ae6 0x1e4620887280a7) (w 0x14c118851f06a2 0x279c43f80670f36 0x2d5c4ae804910fa 0x78400240498006)))) (q (q (q (w 0x6a402982b705fe 0x204c40188150112 0xc42f789af0092 0x129a002c0030002) (w 0xa24045880100f2 0x2b3445f40318006 0x1e52024c7ad1b86 0x3c42b9882b06b2)) (q (w 0x391433e88490a0a 0x1e403382430092 0x1aac02781a912ee 0x3972024cb5712ba) (w 0x14e03387ab159a 0xdf402480579bc6 0x1e408d40498c5a 0x2e52024c04901ce))) (q (q (w 0x1864018804906fa 0x430b8003000a 0x1b41478862800b 0x23fc36287050576) (w 0x17bc4d7891f109e 0x1fc15b40318352 0x17bc4d781a90662 0x12600186cb0d9e)) (q (w 0x1b14431828f0575 0x26bc45c882b0e0a 0x16603680790bde 0x180c01fc381007d) (w 0x177c19881c512de 0x23ac484890b1bc6 0x1b3c3b280491076 0xa24002859d0d96))))) (q (q (q (q (w 0x1792024c6170002 0x1d941988603007e 0xe54088403f8d9e 0x3574205887707d6) (w 0x19c3cd88530412 0x21e44018887110a 0x400180491046 0xf241ea4049800a)) (q (w 0x30a407881ed03ca 0x23fc48984f30cfa 0x1c145ab895d109e 0x16e2f789af0352) (w 0xbc410485050c05 0x17bc52586cb0eca 0xaec15b817b0bbe 0x6a42f789af00b6))) (q (q (w 0x1e462088c480b7 0x19c55287b306a2 0x2d5c4ae805b05fa 0x1b14123803e80b7) (w 0x23ac484890b0bbe 0x1b2c2ce805b1076 0x104047405f8006 0x212439580170af6)) (q (w 0x10400c80c28083 0x2a942e2870504fe 0x207451881a91852 0x204c3a8881b102a) (w 0x257402f87fd101e 0x17bc52589af16ae 0x7cc42940198006 0x400180490032)))) (q (q (q (w 0x171c15e4019800a 0xc2f789af0352 0xdec6f8835e8083 0x1260d48aa50a36) (w 0xba02fc3a9071d 0xc02b80030352 0x185c00080190512 0x1bcc17f8022805f)) (q (w 0x1b2c367824b066e 0x11e2011cacd0f26 0x8c6638d231a8e 0x204c0d4828919be) (w 0x185c0008019005e 0x3abc02f40238006 0x12427985c10f5a 0x5ec13f81150dd2))) (q (q (w 0x2d5c4ae85c70082 0x1e403985ef135e 0xbe001806700da 0x19f41bd81c90575) (w 0x22e441584f31c8a 0x1e4036802f117e 0x257430c859d0352 0xc2f789af16ae)) (q (w 0x89450480bc805f 0x378c20582650b6a 0x19c02988bd0f56 0x126001802f00f2) (w 0x2d5c4ae8d47067d 0x15e40988150006 0x2a9402b8db9071d 0x257402488131462)))))) (q (q (q (q (q (w 0x14001802316ae 0x214a011c0010032 0x28bc033879b159a 0xcfa024c8030512) (w 0x21fc4298b3d0816 0x200c5ab895d0092 0x1400c802310fa 0x1600086170006)) (q (w 0x660af81630539 0x140ac81d301b1 0x4c00140018002 0x4e0f082d0800b) (w 0x8e08688fb0445 0x504020827103ed 0x1b2c3678001000a 0x6a401b40498006))) (q (q (w 0x185c02484ed120a 0xde0018001052e 0x1b3c01b8c99102d 0x220201bc0030d96) (w 0x1b2c36780371932 0xdec06740378006 0x17e464c87ce8093 0x15e36586cf026a)) (q (w 0x14dc03c80cf07a9 0xdec28281ed02f2 0x19f45ab895d1c8a 0x35400d87cf0352) (w 0x23cc01e89188037 0x6c30c84ed1086 0x2d5c35581a900ae 0x6e36586cf0282)))) (q (q (q (w 0x9fc15e80950b91 0x14dc75080170186 0x205451881a91c8a 0x6c4078813102e) (w 0x2d5c4ae86ab052e 0x5e2f78a4b135e 0xd441f88d730e55 0x220c37e84f50462)) (q (w 0x19f200dcb5712ba 0x8c41f8839507d2 0x221c05c892f16aa 0x214c00d88850bf2) (w 0x21fc50f824d05fe 0x5c43e888113ce 0x2d5c3a28735006e 0x5e00080030d96))) (q (q (w 0x9ea00dc1a90de5 0x8bc036828b051e 0x219443185ef135e 0x414b80030c7e) (w 0xde40988eb1076 0x9c40b882ff066d 0x1b3c00d81e10082 0x2dc201ec0030d96)) (q (w 0x2a9202bcdeb0e6e 0x1041a8827f1956 0x1cc000829716e2 0x2574122824700da) (w 0x5c01b803d16ae 0x9fc1d540418006 0x2194431828b051e 0xf4020882b1172))))) (q (q (q (q (w 0x17bc4d78001052e 0xc01b806d00f2 0x106064827a807b 0xd445b880591189) (w 0x9140208cab0a3e 0x1b401e863f048e 0x414b807300f2 0x2d5c4ae81a9002e)) (q (w 0xc01b85ef135e 0x4e009801a807b 0x17e1ac840b1c75 0x1ec15b813f0671) (w 0x1b3c0d48001007a 0xdc2f789af0d96 0x45f1803d8006 0x1a940f84061802e))) (q (q (w 0x214c117805680c7 0x2dc12180670f36 0x2d5c4ae8803002e 0x2f8c001806110fa) (w 0xada02bc0170002 0x6c0f0817104e2 0x4d40d485ef135e 0x9fc00e80c280c3)) (q (w 0x19f415b82bb01e2 0x1343fe880f102a 0xf43168061048e 0x414b80370352) (w 0xc02b85ef135e 0x1594118867c803b 0xfac1f6839506a2 0x1cd44298b3d0816)))) (q (q (q (w 0x279c401887d16ae 0x5c02b801d10fe 0x4c40940178006 0xc0098018803b) (w 0x5c0598003003a 0x26bc6f8401d8002 0x6401bc1a90bde 0x5c05982e90006)) (q (w 0x26bc01482ba8033 0x6a412585ef0f26 0x9dc00180191026 0x6600e80170166) (w 0x382c022816d0529 0x242c1bf890502be 0x7600b80191026 0x400b80130165))) (q (q (w 0xba2009c01d0006 0x17bc4d780b31be2 0x740d480131266 0xc00c80170166) (w 0x206c02080ee8027 0x141429b818906ba 0x19f40f68883021a 0x3c7508e4500d6)) (q (w 0xac2fc81a90042 0x25744d78013026a 0x645ab85ef0d56 0xa5c00b82e90166) (w 0x1232000c0030002 0x4dc105400f9432 0x2343f8843f0516 0x343c286df0676)))))))) (q (q (q (q (q (q (q (w 0xfb446f8351001e 0x19c3d5840b17ee 0x2aac2ce8559052e 0x242c475883b0c2e) (w 0x40c0018079117a 0x177c01f400f8002 0x14c48486cb0027 0x242c0078de3038a)) (q (w 0xa242ce883b11d6 0x1eca007c0030c2e 0x19c3ca87a70412 0x82451987d8802f) (w 0xd44552817d0a06 0xc400b840b07da 0x3045ab895d0b8e 0x5e00184d70192))) (q (q (w 0x22e441582091541 0x3240068017118e 0x1e400784d701a6 0x3e00081030006) (w 0x20345c081950019 0x40c2b88c9f072a 0x5e30b89e30002 0x90c125805f0f25)) (q (w 0xc00b81e10036 0x18dc15d40179026 0x3ba00cc8130352 0x5dc43282b704fe) (w 0x1dc00c800d0c0e 0x5c4048cc500e2 0x17bc38889af0e0a 0x203c40981a908ca)))) (q (q (q (w 0x3e001800f0ffa 0xfac1ca819503cd 0x1e6c4f1840b17ee 0x200c03c806710e6) (w 0x40c30b8003001e 0x934031400f8002 0x2243e7828b0626 0x15643038031021a)) (q (w 0x135c0648b570d56 0x11943388771001a 0xe400181a90206 0x5e001800f0002) (w 0x93412c83130049 0x205c0d48705145a 0x1ff44078813103a 0x1b2c3678559002e))) (q (q (w 0x17bc4d78b570d56 0x220200bc003001e 0x1b2c36780170066 0x190a007c003001e) (w 0x5e5588585035a 0x96401140198c2e 0x2243828a15049a 0x5040d486070f9e)) (q (w 0x1aac36586cf0106 0x3242f789af16ae 0x6426b80d3001a 0x40818003001e) (w 0x32643c088168037 0xc00d86cb0d9e 0xb4440401b801e 0x40078019003b))))) (q (q (q (q (w 0x12428d400f8036 0x257442181c1154a 0x19aa00cc1a916ae 0x20ec475890b0412) (w 0x119433887710006 0xbc02d401b8206 0x40c26b82f10036 0xc00785ef1496)) (q (w 0x13b400c40218002 0xbc4036801b0042 0x4081807909ae 0xc00785ef1496) (w 0x8b430381768033 0x36e41ef800d0aca 0x28c439a8b711012 0x205433e835116ae))) (q (q (w 0x24ba00dc8130352 0x6c40b8b55006a 0x20740d4867d06a2 0x6440988151462) (w 0x2d5c39a86cb0e8a 0x19f200cc003001e 0x18b4026401b81e2 0x19c060816f0352)) (q (w 0x86001810309ae 0x20540d4804f0035 0x8440987fd101e 0xc00080190c5a) (w 0x2c0c4404001801e 0x1e443980e709da 0x4007c8030006 0x10143b88b388003)))) (q (q (q (w 0x2f3460940198a8a 0x1e464c88c08043 0x162011c6cb0d9e 0x9603c88c5008e) (w 0xcd4014c22f0575 0x1b3c35f8019029e 0x400186cb0a8a 0x9fc15c85628057)) (q (w 0xadc2b9801510ca 0x8b432182bb0e0a 0x2240bb82ff045e 0x203c3fe80010c0a) (w 0x8e439885450d7e 0x56001802b102a 0x1392013c0270005 0x200c59e802f8816))) (q (q (w 0xc00a80e710a6 0x134c00ac015003a 0xc012801d804e 0x62012c0010c0a) (w 0xec2768e590042 0x400a800300ba 0x7200cc025003a 0xa2002c019000a)) (q (w 0x662a2863f0d7e 0x1600a84d30009 0x5600288530005 0x2cf4016802f1101) (w 0x140738803002a 0x91c00940058006 0x1b2c40787fd02ee 0x4e2ce86051036)))))) (q (q (q (q (q (w 0x5606980190005 0x2074009802b004d 0x428980030056 0xa000c00f000a) (w 0x184c000400580f2 0x4e30a8000801f 0xa00cc6090001 0x16a43dc401d8046)) (q (w 0x1854299880b036e 0x3c40986091036 0x740018001102e 0x94408c868e803b) (w 0x26404b8a8c8043 0x17bc52584d70412 0x24c04a84ba8047 0x7da011c0230412))) (q (q (w 0x12944a18dc703d2 0x1446380170c96 0x6400e80010512 0x5e001800f0c2e) (w 0x6e116822f0035 0x22e441588bf0c7e 0xc00b8005117a 0x1d6c0114017801e)) (q (w 0x1e445c882b118a 0xc00c80170c5a 0x202c5ce87b8802f 0x1e4c30a82ad0832) (w 0x74365863f0496 0x6440d80030002 0x10c4794017802e 0x80a00ec5050a0e)))) (q (q (q (w 0x2c438940238766 0xbdc30b8023005a 0x2601680088047 0x2432010c2990041) (w 0xcdc50f89050036 0x1b5c316802105fe 0x6e2a286ad021a 0x238c0e0855b1231)) (q (w 0x6c016891711a6 0x292c00486150346 0x3c01180030bde 0xbdc00080170032) (w 0x319a004c001002e 0x3c0098007080e 0x600b80010012 0x56406b829b08d5))) (q (q (w 0xa6c12040078002 0x57c3028159000e 0x442f740078002 0x2cc0698605000e) (w 0xc02a800105d2 0x37246f840078002 0x2cc2a286bf00f2 0x1c001800105d2)) (q (w 0x145446240078c26 0x22f40a982eb0eb6 0x162423688c1128a 0x5643658765000a) (w 0xc02a80070002 0x1e000809f0002 0x179440e85dd0551 0x26365876512de))))) (q (q (q (q (w 0x3e001808503bd 0x77c00040118002 0x19a41cd833c8027 0x233c189848b0a7e) (w 0xbac40e896f061e 0x2cc02584030f72 0x93440787fd02b2 0x1d943a285450dae)) (q (w 0x1c40d80130d96 0x184c00082e90006 0x1c40b88090022 0x1e3a008c001013e) (w 0x206c0638533055a 0x1d141268809001e 0xba400188170d96 0x1c00888130002))) (q (q (w 0x22007c001013e 0x74c24c881b07ee 0xba40ac800f03be 0xaea000c0070002) (w 0x424b40079b92 0x3e00085ca8013 0x1082008c0010821 0x1e406240138002)) (q (w 0x1e4003401787ee 0x326436789cf10a6 0x2e7c40d40079776 0x5c00388171026) (w 0xa9c3eb81a4800f 0x5e00081df02d6 0x38400b810f000d 0xc0098011001a)))) (q (q (q (w 0x42e580090002 0x13641f98544800f 0xc0028873117a 0x91400f40058026) (w 0x20740d4863f0033 0x1ff440788031026 0xc0038001000a 0x2bf423a40078026)) (q (w 0xd5c15d86bd170e 0x25140708e0b0352 0xba40ef80b302d6 0xc009800704ee) (w 0xaea003c0010b96 0x2c0d482ed0176 0x1afc12280131026 0x151422d863f0112))) (q (q (w 0x203c3fe80030002 0x812005c8030f72 0x11941388b87156e 0x54c0ed83f70c42) (w 0xba40ef816b01c2 0x1ee4401800b04ee 0x172c0038001000a 0x12a411440058002)) (q (w 0xc008800d09da 0x1e00980010b96 0x4402e83b51605 0x2212003c005000e) (w 0x206a005c7c1028a 0x2c00a87b9028a 0x240dc83ed06a2 0x1c008800d01c2))))))) (q (q (q (q (q (w 0x5c00080050b96 0x138404c8208800b 0x221469d888709ae 0x38400a882310f2) (w 0x140018011001a 0x1e00085cb0012 0x203c3fe80190d89 0x6a440180010006)) (q (w 0x200c409881b103a 0xc0048013000e 0x1600280010b96 0xc00980371c15) (w 0x172c00280b305d2 0x14408940078002 0x1c3dc84211c16 0xc00282e90166))) (q (q (w 0x22f2002c0010b96 0xc2a2807907e6 0x4c008800d01a6 0x2fdc3ff80ea800f) (w 0xc2d480048017 0x214a005c0010016 0x1e42003c003000e 0x19c3d2874914be)) (q (w 0x5e50a87b28027 0x10243a5821716c5 0x396200cc00502e6 0xc00c8067002e) (w 0x4a00bc009000e 0x34c00b84991466 0x140018011001a 0x1c000800b0842)))) (q (q (q (w 0x141568b3c8017 0x5da005c00b0006 0x263c9824b0012 0xc0058005055a) (w 0x15ac005c0010b96 0x1e40b685888027 0x2c0ef80050006 0x108451987aa802f)) (q (w 0xdc00281650002 0xba40598003002e 0x28a200bc00b001e 0x9342998727036a) (w 0x207440b881b0352 0x4c00b8d491026 0x3c059849905d6 0x2c0ac827703be))) (q (q (w 0x2e00280010006 0xc00680151679 0x2400282ad0022 0x260028003055a) (w 0x28cc003400d8ad6 0xefc10b4007800a 0x6841f8826909de 0x1ed46f8892f0aea)) (q (w 0x2e2458482cb0f66 0x4340b2801d000e 0x2d5c3a289af0d56 0xbac00686cb0bde) (w 0x40ef849902b2 0x2cc0058003000a 0x28a003c00905d2 0x240ef8007036a))))) (q (q (w 0x39fc3ac4007800a 0x205440e8817049a 0x77c24c82eb000e 0x14001800902b2) (w 0x85cb0016 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h7 h28 h31 h32 h55 h59 h61 h79 h95 h96 h97 h110 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3963 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,(R u112 Z2042 112),Z3015⟩,⟨⟨Z393,Z4046,Z393,Z393⟩,Z1254,Z2211,Z3445⟩,⟨⟨Z617,Z4152,Z617,Z617⟩,(R u32 Z1501 32),(R Z2539 u97 97),Z3719⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2776,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),Z2074,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1319 82),(R u112 Z2255 112),Z3517⟩,⟨Z650,Z1536,(R u123 Z2628 123),Z3787⟩,⟨Z922,Z1868,(R Z2880 u55 55),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4008,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2115 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z518,Z4110,Z518,Z518⟩,Z1381,Z2320,Z3589⟩,⟨(R Z720 u110 110),(R u34 (R Z1729 u2 2) 34),Z2670,Z3817⟩,⟨Z966,(R u34 Z1906 34),Z2932,Z3923⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4027,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1215,Z2170,Z3323⟩,⟨⟨(R Z559 u79 79),Z4128,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1453,(R u63 Z2402 63),Z3639⟩,⟨Z782,Z1769,(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z1023,(R Z1979 u55 55),Z2968,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3969 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1074,(R u112 Z2046 112),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R Z402 u71 71),Z4051,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1268,Z2223,Z3462⟩,⟨⟨Z624,Z4156,Z624,Z624⟩,Z1509,(R u34 (R u18 Z2561 18) 34),Z3726⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2783,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2083,Z3111⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),(R u112 Z2262 112),Z3539⟩,⟨Z654,(R Z1552 u96 96),(R u123 Z2635 123),Z3793⟩,⟨Z935,Z1881,Z2897,Z3911⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1189,(R u34 Z2122 34),(R u63 Z3235 63)⟩,⟨⟨Z524,Z4114,Z524,Z524⟩,(R Z1388 u95 95),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3596⟩,⟨(R u7 Z726 7),(R u98 Z1739 98),Z2680,Z3828⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4031,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1229 u96 96),Z2177,Z3328⟩,⟨⟨(R Z564 u79 79),Z4132,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1471 u31 31) u61 61),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3651⟩,⟨(R u32 Z791 32),Z1789,Z2736,Z3860⟩,⟨Z1037,(R (R Z2007 u71 71) u119 119),Z2989,Z3950⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3974 u79 79),Z88,Z88⟩,(R u18 Z1087 18),Z2053,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4057,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,Z2232,Z3488⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3739⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z2794,Z3896⟩⟩,⟨⟨⟨Z175,Z3996,Z175,Z175⟩,(R u7 Z1141 7),Z2093,Z3195⟩,⟨⟨Z492,Z4099,Z492,Z492⟩,Z1337,Z2273,Z3559⟩,⟨(R Z666 u79 79),(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2647,Z3803⟩,⟨Z948,Z1893,(R (R Z2906 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1197 32),(R u34 Z2134 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,Z1429,Z2337,Z3615⟩,⟨Z737,Z1746,Z2694,Z3833⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z2946,Z3934⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4036,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,(R Z2191 u59 59),Z3337⟩,⟨⟨(R Z590 u28 28),Z4144,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1481,Z2488,Z3684⟩,⟨(R u112 Z818 112),(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨Z1044,Z2011,Z2997,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3978 u79 79),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z1107 82),(R u112 Z2057 112),Z3071⟩,⟨⟨(R u1 Z424 1),Z4061,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1293 18),(R Z2249 u48 48),Z3496⟩,⟨⟨Z637,Z4164,Z637,Z637⟩,Z1532,(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R u82 Z912 82),Z1855,Z2804,Z3900⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4004,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2103,(R Z3201 u61 61)⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2297 u61 61),Z3575⟩,⟨Z699,(R u34 (R u1 Z1663 1) 34),Z2655,Z3809⟩,⟨Z953,(R Z1901 u97 97),(R Z2911 u128 128),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4022,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1205,(R u98 Z2157 98),Z3317⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,(R Z1441 u96 96),(R u63 Z2396 63),Z3620⟩,⟨Z777,Z1764,Z2700,Z3840⟩,⟨(R u82 Z1009 82),(R Z1955 u110 110),(R u123 Z2954 123),Z3938⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4042,(R u7 Z320 7),(R u7 Z320 7)⟩,Z1245,Z2198,Z3428⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R (R Z1497 u95 95) u125 125),Z2513,Z3703⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),Z2757,Z3875⟩,⟨Z1053,(R Z2033 u48 48),Z3004,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3964 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,Z2043,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z399,Z4047,Z399,Z399⟩,Z1260,(R u123 Z2212 123),Z3446⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2779,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1119 82),Z2076,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1322 82),(R u112 Z2256 112),Z3521⟩,⟨Z651,Z1545,(R u123 Z2629 123),Z3789⟩,⟨Z924,Z1872,(R Z2881 u55 55),Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4009,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R Z2116 u97 97),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z519,Z4111,Z519,Z519⟩,(R u123 Z1382 123),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3591⟩,⟨(R Z722 u110 110),(R u98 Z1735 98),Z2673,Z3823⟩,⟨Z967,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4028,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1218,Z2171,Z3324⟩,⟨⟨(R Z560 u79 79),Z4129,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1464,(R u112 Z2479 112),Z3641⟩,⟨(R u32 Z783 32),Z1778,(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z1025,Z1985,Z2969,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3970 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z2047,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R Z404 u71 71),Z4053,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1273,Z2226,Z3463⟩,⟨⟨Z626,Z4157,Z626,Z626⟩,Z1510,(R u98 (R u82 Z2577 82) 98),Z3732⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),Z2787,Z3885⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3993,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1130,Z2086,(R Z3123 u128 128)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,(R u82 Z1331 82),(R u112 Z2266 112),Z3540⟩,⟨Z663,(R u32 Z1620 32),Z2636,Z3799⟩,⟨Z936,Z1882,Z2898,Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1190 32),(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1423,(R (R Z2328 u111 111) u125 125),Z3602⟩,⟨(R u7 Z729 7),(R u98 Z1740 98),Z2690,Z3829⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),(R u123 Z2940 123),Z3930⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4032,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1232 u96 96),Z2181,Z3331⟩,⟨⟨Z565,Z4141,Z565,Z565⟩,(R (R Z1473 u31 31) u61 61),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3670⟩,⟨(R u32 Z794 32),Z1790,(R (R Z2747 u119 119) u125 125),Z3861⟩,⟨Z1038,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2990,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3975 u79 79),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1089 18),(R u112 Z2054 112),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4058,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,Z2233,Z3489⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,(R u32 Z1515 32),Z2594,Z3756⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z2799,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z187,Z3997,Z187,Z187⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R Z3198 u61 61)⟩,⟨⟨Z498,Z4101,Z498,Z498⟩,Z1341,Z2276,Z3560⟩,⟨(R Z670 u79 79),(R u32 (R Z1630 u31 31) 32),Z2652,Z3805⟩,⟨Z949,Z1894,(R (R Z2907 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4017,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1199 32),(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1430,Z2338,Z3616⟩,⟨(R u7 Z739 7),Z1751,Z2696,Z3835⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),Z2948,Z3935⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4038,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1236,(R Z2193 u59 59),Z3339⟩,⟨⟨Z592,Z4145,Z592,Z592⟩,Z1490,Z2499,Z3686⟩,⟨(R u112 Z821 112),(R Z1795 u97 97),Z2753,Z3868⟩,⟨Z1046,Z2014,Z2998,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3979 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),Z2060,Z3085⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),(R u112 Z2250 112),Z3498⟩,⟨⟨Z638,Z4165,Z638,Z638⟩,Z1533,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u82 Z914 82),Z1860,Z2805,Z3901⟩⟩,⟨⟨⟨Z194,Z4005,Z194,Z194⟩,(R (R Z1178 u71 71) u119 119),Z2109,Z3221⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2299 u61 61),Z3577⟩,⟨Z700,(R u34 (R u1 Z1666 1) 34),Z2656,Z3810⟩,⟨Z960,(R Z1903 u97 97),Z2912,Z3920⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4023,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1211,(R u98 Z2158 98),Z3318⟩,⟨⟨Z542,Z4125,Z542,Z542⟩,(R Z1442 u96 96),(R u63 Z2398 63),Z3632⟩,⟨Z778,Z1765,Z2707,Z3841⟩,⟨(R u82 Z1011 82),Z1958,(R Z2963 u125 125),Z3939⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4043,(R u7 Z323 7),(R u7 Z323 7)⟩,Z1247,(R u123 Z2199 123),Z3432⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,(R Z1498 u125 125),Z2525,Z3706⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),Z2762,Z3876⟩,⟨Z1058,(R u112 Z2039 112),Z3010,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3965 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,Z2044,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z400 u71 71),Z4048,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1262,(R u123 Z2216 123),Z3452⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2781,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2077,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),Z2258,Z3524⟩,⟨Z652,Z1546,Z2630,Z3791⟩,⟨Z926,Z1874,(R Z2883 u55 55),Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4010,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1184 32),Z2117,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z521,Z4112,Z521,Z521⟩,(R u123 Z1383 123),(R (R Z2324 u110 110) u111 111),Z3593⟩,⟨(R Z723 u110 110),(R u98 Z1736 98),Z2678,Z3826⟩,⟨Z970,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4029,(R u7 Z307 7),(R u7 Z307 7)⟩,Z1224,Z2172,Z3325⟩,⟨⟨(R Z561 u79 79),Z4130,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1469 u31 31) u61 61),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3642⟩,⟨(R u32 Z785 32),Z1779,(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z1027,(R (R Z2005 u111 111) u119 119),Z2977,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3971 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),(R u112 Z2051 112),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,Z1274,Z2227,Z3465⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3733⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2788,Z3886⟩⟩,⟨⟨⟨Z172,Z3994,Z172,Z172⟩,(R u7 Z1132 7),Z2089,Z3177⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,(R u82 Z1332 82),(R u112 Z2267 112),Z3543⟩,⟨Z664,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u123 Z2640 123),Z3800⟩,⟨Z937,Z1886,Z2901,Z3913⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1191 32),(R u34 Z2128 34),(R u63 Z3265 63)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,Z1424,Z2335,Z3613⟩,⟨Z731,(R u98 Z1742 98),Z2691,Z3830⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R u123 Z2941 123),Z3932⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4033,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1233 u96 96),Z2183,Z3333⟩,⟨⟨Z572,Z4142,Z572,Z572⟩,Z1478,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3680⟩,⟨Z814,Z1791,(R (R Z2748 u119 119) u125 125),Z3862⟩,⟨Z1039,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2991,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u79 79),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1095 18),(R u112 Z2055 112),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4059,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,Z2243,Z3493⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,(R u32 Z1516 32),Z2598,Z3763⟩,⟨(R u82 Z909 82),Z1852,Z2800,Z3898⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3998,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,Z2097,(R Z3199 u61 61)⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,Z1355,Z2277,Z3572⟩,⟨Z671,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2653,Z3806⟩,⟨Z950,Z1898,(R (R Z2909 u119 119) u128 128),Z3917⟩⟩,⟨⟨⟨Z287,Z4018,Z287,Z287⟩,(R u32 Z1200 32),(R u98 Z2151 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1436,Z2339,Z3617⟩,⟨(R u7 Z742 7),Z1754,Z2697,Z3837⟩,⟨(R u82 Z1007 82),(R u98 Z1944 98),(R u123 Z2952 123),Z3936⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4039,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1239,(R Z2195 u59 59),Z3341⟩,⟨⟨Z597,Z4146,Z597,Z597⟩,(R (R Z1495 u95 95) u125 125),Z2511,Z3691⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1796 u97 97),Z2755,Z3873⟩,⟨Z1048,Z2017,Z3001,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3980 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),Z2064,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4063,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1305 18),Z2253,Z3500⟩,⟨⟨Z640,Z4166,Z640,Z640⟩,Z1534,(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,Z2859,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4006,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2112 u97 97),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3578⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2664,Z3813⟩,⟨Z961,(R Z1904 u97 97),Z2920,Z3921⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4024,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1212,(R u98 Z2163 98),Z3319⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,Z1447,(R u63 Z2399 63),Z3633⟩,⟨Z779,Z1766,Z2719,Z3847⟩,⟨(R u82 Z1012 82),Z1959,Z2965,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z353,Z4044,Z353,Z353⟩,Z1248,(R u123 Z2204 123),Z3437⟩,⟨⟨Z615,Z4150,Z615,Z615⟩,(R (R Z1499 u95 95) u125 125),(R Z2537 u97 97),Z3716⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2767,Z3878⟩,⟨Z1063,Z2040,Z3012,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,(R u112 Z2045 112),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z401 u71 71),Z4049,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1267,(R Z2218 u111 111),Z3460⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2782,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2080,(R u123 Z3105 123)⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1325 82),(R u112 Z2261 112),Z3536⟩,⟨Z653,(R Z1547 u96 96),(R u123 Z2634 123),Z3792⟩,⟨Z934,Z1880,(R Z2884 u55 55),Z3910⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4011,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1187 32),(R u34 Z2119 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z522,Z4113,Z522,Z522⟩,(R u123 Z1387 123),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3594⟩,⟨Z725,(R u98 Z1737 98),Z2679,Z3827⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4030,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1227,Z2175,Z3327⟩,⟨⟨(R Z563 u79 79),Z4131,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1470 u31 31) u61 61),(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3644⟩,⟨(R u32 Z789 32),Z1782,Z2732,Z3859⟩,⟨Z1032,(R (R Z2006 u71 71) u111 111),Z2978,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3973 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),(R u112 Z2052 112),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z411 1),Z4055,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1280,Z2231,Z3467⟩,⟨⟨Z630,Z4159,Z630,Z630⟩,(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3735⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),Z2793,Z3895⟩⟩,⟨⟨⟨Z173,Z3995,Z173,Z173⟩,(R u7 Z1135 7),Z2091,Z3194⟩,⟨⟨Z489,Z4097,Z489,Z489⟩,(R u82 Z1334 82),(R u112 Z2268 112),Z3546⟩,⟨(R Z665 u79 79),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2643 u119 119),Z3801⟩,⟨Z940,Z1892,Z2904,Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R u34 Z2131 34),(R u63 Z3266 63)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,Z1428,Z2336,Z3614⟩,⟨(R u7 Z735 7),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2692,Z3832⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),(R u123 Z2942 123),Z3933⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1234 u96 96),Z2185,Z3335⟩,⟨⟨(R Z588 u28 28),Z4143,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1479,(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3683⟩,⟨(R u112 Z816 112),(R Z1793 u97 97),(R (R Z2750 u119 119) u125 125),Z3864⟩,⟨Z1043,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2992,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3977 u79 79),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1103 82),Z2056,(R u123 Z3068 123)⟩,⟨⟨(R u1 Z423 1),Z4060,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R Z2245 u48 48),Z3495⟩,⟨⟨Z634,Z4163,Z634,Z634⟩,Z1525,Z2604,Z3765⟩,⟨(R u82 Z910 82),Z1854,Z2802,Z3899⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4002,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1176 u71 71) u95 95),Z2102,(R Z3200 u61 61)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2294,Z3574⟩,⟨Z695,(R u32 (R Z1632 u28 28) 32),Z2654,Z3808⟩,⟨Z951,(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128),Z3918⟩⟩,⟨⟨⟨Z288,Z4020,Z288,Z288⟩,(R u32 Z1202 32),(R u98 Z2152 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z534,Z4122,Z534,Z534⟩,Z1440,(R u63 Z2394 63),Z3619⟩,⟨(R Z747 u31 31),Z1763,Z2699,Z3839⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R u123 Z2953 123),Z3937⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4040,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1242,(R Z2196 u59 59),Z3385⟩,⟨⟨Z610,Z4147,Z610,Z610⟩,(R (R Z1496 u95 95) u125 125),Z2512,Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2756,Z3874⟩,⟨Z1051,Z2021,Z3003,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3981,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),Z2067,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1316 82),(R u112 Z2254 112),Z3505⟩,⟨⟨Z643,Z4167,Z643,Z643⟩,Z1535,(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨Z917,Z1867,Z2872,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4007,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z517,Z4109,Z517,Z517⟩,(R u123 Z1376 123),(R Z2302 u61 61),Z3579⟩,⟨(R Z719 u110 110),(R u34 (R u1 Z1669 1) 34),Z2665,Z3816⟩,⟨Z962,Z1905,Z2922,Z3922⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4026,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1214,(R Z2166 u110 110),Z3321⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,Z1452,(R u63 Z2401 63),Z3635⟩,⟨(R u32 Z780 32),Z1768,(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z1021,(R u7 Z1971 7),Z2966,Z3941⟩⟩,⟨⟨⟨Z392,Z4045,Z392,Z392⟩,Z1251,(R u123 Z2210 123),Z3439⟩,⟨⟨Z616,Z4151,Z616,Z616⟩,Z1500,(R Z2538 u97 97),Z3718⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2768,Z3879⟩,⟨Z1064,Z2041,Z3013,(R Z3962 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
