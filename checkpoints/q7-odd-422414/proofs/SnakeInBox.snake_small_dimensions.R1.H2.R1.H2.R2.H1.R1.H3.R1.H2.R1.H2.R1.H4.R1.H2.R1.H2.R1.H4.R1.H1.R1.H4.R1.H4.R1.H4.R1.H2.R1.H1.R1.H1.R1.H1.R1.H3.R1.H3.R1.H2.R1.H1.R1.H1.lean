import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11584834534455803985946) (lf 7584194609) (lf 131957099724906)) (node (lf 10268893319) (lf 14564270217) (lf 3449251) (lf 10268893319)) (node (lf 127005875364007) (lf 16443482325) (lf 3342697) (lf 127005875364007)) (node (lf 7583703057) (lf 6376054863) (lf 102266258800686) (lf 7583703057))) (node (node (lf 11208417415) (lf 4094074909) (lf 134706483585203) (lf 11208417415)) (node (lf 10404224881745549475850) (lf 893005) (lf 3162411) (lf 10404224881745549475850)) (node (lf 58827831894059) (lf 53332287234073) (lf 3449251) (lf 58827831894059)) (node (lf 11289668611578937106450) (lf 16242229475) (lf 133053121708086) (lf 11289668611578937106450))) (node (node (lf 9961593089371192508422) (lf 4228341807) (lf 2072701) (lf 9961593089371192508422)) (node (lf 990895282651873428) (lf 6510207049) (lf 3375425) (lf 990895282651873428)) (node (lf 3288702989) (lf 120960977551514) (lf 100065222246416) (lf 3288702989)) (node (lf 12416622741) (lf 132506789159081) (lf 126457662455886) (lf 12416622741))) (node (node (lf 3422740499) (lf 56630687948871) (lf 210015311609918) (lf 3422740499)) (node (lf 6509830161) (lf 133605361377491) (lf 3539287) (lf 6509830161)) (node (lf 11142112669538808283150) (lf 121510733389981) (lf 128653061865496) (lf 11142112669538808283150)) (node (lf 1515577) (lf 62129722712141) (lf 128657491050586) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 103366643826842) (lf 16175169712) (lf 133057014022256)) (node (lf 14429642899) (lf 58829979639883) (lf 3162383) (lf 14429642899)) (node (lf 7046766631) (lf 12617996333166656897094) (lf 3244397) (lf 7046766631)) (node (lf 132503030849681) (lf 106390194929471084095537184) (lf 123156980039726) (lf 132503030849681))) (node (node (lf 900812294115631238) (lf 95509714816837451367415836) (lf 2007157) (lf 900812294115631238)) (node (lf 14698127515) (lf 15906611405) (lf 3408175) (lf 14698127515)) (node (lf 10994736881380184383498) (lf 123709622493337) (lf 3391869) (lf 10994736881380184383498)) (node (lf 133603213615283) (lf 1612345848116297766) (lf 117660227125306) (lf 133603213615283))) (node (node (lf 113811198713999) (lf 4094042145) (lf 14020102025498287898684) (lf 113811198713999)) (node (lf 1261718) (lf 6510206993) (lf 3547567) (lf 1261718)) (node (lf 15906218155) (lf 53332555816989) (lf 123154966773776) (lf 15906218155)) (node (lf 31339772796951) (lf 58830516477995) (lf 1687630) (lf 31339772796951))) (node (node (lf 12013723795) (lf 118211393151111) (lf 1056881) (lf 12013723795)) (node (lf 1482925) (lf 1089990970819895442) (lf 3490139) (lf 1482925)) (node (lf 96768768688270) (lf 139103322218701) (lf 100066027552796) (lf 96768768688270)) (node (lf 3825639449) (lf 13429788193594314162220) (lf 138553095848026) (lf 3825639449)))) (node (node (node (lf 4764917767) (lf 4094124085) (lf 64329148555315) (lf 2064508)) (node (lf 828746454143238280) (lf 1053962173398221003) (lf 3490077) (lf 828746454143238280)) (node (lf 11879653543) (lf 14564384967) (lf 3457393) (lf 11879653543)) (node (lf 1466419) (lf 1843416) (lf 102266795671606) (lf 1466419))) (node (node (lf 2885902347) (lf 139100906021021) (lf 134706416484532) (lf 2885902347)) (node (lf 14698111123) (lf 13893189830) (lf 3359031) (lf 14698111123)) (node (lf 129205167055019) (lf 12765570287955625001034) (lf 3408255) (lf 129205167055019)) (node (lf 7852171315) (lf 15504007335) (lf 128655343566906) (lf 7852171315))) (node (node (lf 927837190414786694) (lf 11806492702015303843872) (lf 139104597409980) (lf 927837190414786694)) (node (lf 2214830105) (lf 1728595) (lf 3342661) (lf 2214830105)) (node (lf 15906349229) (lf 68725987057749) (lf 1179664) (lf 15906349229)) (node (lf 11437260579666835849238) (lf 1630361895557480490) (lf 126458199326806) (lf 11437260579666835849238))) (node (node (lf 14161436819) (lf 598087) (lf 3195139) (lf 14161436819)) (node (lf 56628003282983) (lf 5973385237) (lf 3514795) (lf 56628003282983)) (node (lf 3288719405) (lf 139103053652125) (lf 119857237147676) (lf 3288719405)) (node (lf 101717040857240) (lf 139104127639725) (lf 133055940280416) (lf 101717040857240)))) (node (node (node (lf 13355786375) (lf 33539064504349) (lf 1666395641519685682) (lf 13355786375)) (node (lf 1269787) (lf 1679437) (lf 3260709) (lf 1269787)) (node (lf 32438747504683) (lf 53332287348821) (lf 3277173) (lf 32438747504683)) (node (lf 63225475784723) (lf 194621209362531) (lf 123157516910646) (lf 63225475784723))) (node (node (lf 1171471) (lf 516155) (lf 1892567) (lf 1171471)) (node (lf 1286173) (lf 113813011087502) (lf 3391803) (lf 1286173)) (node (lf 128655344124075) (lf 121510733439131) (lf 3539327) (lf 128655344124075)) (node (lf 12685058227) (lf 1621353597059530792) (lf 138550948364346) (lf 12685058227))) (node (node (lf 96766755192968) (lf 1745097) (lf 1139544861982818492) (lf 96766755192968)) (node (lf 6509830173) (lf 63227757748243) (lf 3408215) (lf 6509830173)) (node (lf 25841409253391) (lf 123709890977997) (lf 113259898847256) (lf 25841409253391)) (node (lf 12416639143) (lf 129758144315562) (lf 1753174) (lf 12416639143))) (node (node (lf 47832447000599) (lf 14564270279) (lf 3293443) (lf 47832447000599)) (node (lf 10847144907794660253702) (lf 16443416787) (lf 3359079) (lf 10847144907794660253702)) (node (lf 3288702993) (lf 6510338135) (lf 131951865233436) (lf 3288702993)) (node (lf 33539064422427) (lf 1135039063399170220) (lf 131956831289446) (lf 33539064422427))))) (node (node (node (node (lf 1204359) (lf 11584834533905444192282) (lf 13577380161132188991536) (lf 133056611369066)) (node (lf 12282175639) (lf 1663051) (lf 3482023) (lf 12282175639)) (node (lf 127005338427527) (lf 14832803989) (lf 3391851) (lf 127005338427527)) (node (lf 132503030849709) (lf 1843297) (lf 113261375242286) (lf 132503030849709))) (node (node (lf 13355901063) (lf 8389107765) (lf 16309313747) (lf 13355901063)) (node (lf 10404368996933625331722) (lf 630797) (lf 3244331) (lf 10404368996933625331722)) (node (lf 58827026554891) (lf 123709622509781) (lf 3187075) (lf 58827026554891)) (node (lf 11289920815357093109778) (lf 16242262243) (lf 1490998) (lf 11289920815357093109778))) (node (node (lf 9731956871) (lf 4228309039) (lf 68727329366109) (lf 9731956871)) (node (lf 10403111055) (lf 7583948873) (lf 3408193) (lf 10403111055)) (node (lf 7315267629) (lf 120410617757850) (lf 102264245534736) (lf 7315267629)) (node (lf 16443220149) (lf 128108541313192) (lf 128656685744206) (lf 16443220149))) (node (node (lf 5570224147) (lf 56630151012359) (lf 8658067569) (lf 5570224147)) (node (lf 160532187676712) (lf 120410953375891) (lf 3391835) (lf 160532187676712)) (node (lf 97318524510351) (lf 139103053766813) (lf 131951596797976) (lf 97318524510351)) (node (lf 3825655861) (lf 62129722712109) (lf 131956025983066) (lf 3825655861)))) (node (node (node (lf 2617368583) (lf 103366643761306) (lf 16175136944) (lf 1966192)) (node (lf 12282159239) (lf 50033081278475) (lf 3211535) (lf 12282159239)) (node (lf 3825606697) (lf 12617996333166656897046) (lf 3342701) (lf 3825606697)) (node (lf 132503030833297) (lf 15101296856) (lf 126455514972206) (lf 132503030833297))) (node (node (lf 900812294652502150) (lf 103916399665309) (lf 1675403390463148084) (lf 900812294652502150)) (node (lf 102814874558611) (lf 1695823) (lf 3457327) (lf 102814874558611)) (node (lf 102816082665643) (lf 123709622395033) (lf 3416479) (lf 102816082665643)) (node (lf 102816619585683) (lf 1612345848116068390) (lf 119859250413626) (lf 102816619585683))) (node (node (lf 11745222791) (lf 3825606689) (lf 139104664527069) (lf 11745222791)) (node (lf 1261710) (lf 7583948817) (lf 3178821) (lf 1261710)) (node (lf 12685025453) (lf 51133398294557) (lf 126453501706256) (lf 12685025453)) (node (lf 30239992635415) (lf 1630362445917470794) (lf 138552290541646) (lf 30239992635415))) (node (node (lf 14161207443) (lf 127007486173319) (lf 1056865) (lf 14161207443)) (node (lf 12081004712) (lf 6241820755) (lf 3318163) (lf 12081004712)) (node (lf 96768768655502) (lf 123709890863261) (lf 102265050841116) (lf 96768768655502)) (node (lf 3825541145) (lf 139104396091627) (lf 126458870415456) (lf 3825541145)))) (node (node (node (lf 4765048839) (lf 4094124077) (lf 64329148424243) (lf 4765048839)) (node (lf 972861642219094152) (lf 119860593524939) (lf 3178789) (lf 972861642219094152)) (node (lf 12416589993) (lf 14430134471) (lf 3482023) (lf 12416589993)) (node (lf 32439284441139) (lf 1859683) (lf 113261912113206) (lf 32439284441139))) (node (node (lf 5033385995) (lf 139100905971869) (lf 1990887) (lf 5033385995)) (node (lf 14698373275) (lf 113813011087502) (lf 3424567) (lf 14698373275)) (node (lf 102266259734699) (lf 12765570287955625000986) (lf 3441023) (lf 102266259734699)) (node (lf 4094107701) (lf 1044962122311188646) (lf 131953878499386) (lf 4094107701))) (node (node (lf 79724123619464) (lf 11806492702015035408416) (lf 139104597278908) (lf 79724123619464)) (node (lf 53328528777241) (lf 63228026200147) (lf 3408207) (lf 53328528777241)) (node (lf 1433647) (lf 68725987057741) (lf 138548129792016) (lf 1433647)) (node (lf 11437260579116744491030) (lf 130307900137643) (lf 128657222615126) (lf 11437260579116744491030))) (node (node (lf 86321931657363) (lf 7047028807) (lf 3227907) (lf 86321931657363)) (node (lf 30239724199943) (lf 7852499029) (lf 3162467) (lf 30239724199943)) (node (lf 3288719401) (lf 8265136760400524181660) (lf 123155772080156) (lf 3288719401)) (node (lf 101717040758936) (lf 139104396091597) (lf 1835104) (lf 101717040758936)))) (node (node (node (lf 10134610055) (lf 68723570860085) (lf 1666395090623021106) (lf 10134610055)) (node (lf 50031738724379) (lf 630859) (lf 3309861) (lf 50031738724379)) (node (lf 58827026571307) (lf 53332287348809) (lf 3309941) (lf 58827026571307)) (node (lf 32439284424723) (lf 194621209395299) (lf 126456051843126) (lf 32439284424723))) (node (node (lf 43433863553039) (lf 516151) (lf 1892535) (lf 43433863553039)) (node (lf 85837127663781805736280084) (lf 6510207053) (lf 3522875) (lf 85837127663781805736280084)) (node (lf 1417261) (lf 121510733373595) (lf 83572547584016) (lf 1417261)) (node (lf 12148170901) (lf 1621357445551554600) (lf 117661569302606) (lf 12148170901))) (node (node (lf 96766755176584) (lf 1745101) (lf 1056863) (lf 96766755176584)) (node (lf 2214797329) (lf 63228026183699) (lf 3424599) (lf 2214797329)) (node (lf 11142112670088899674150) (lf 139103322218715) (lf 119856968712216) (lf 11142112670088899674150)) (node (lf 12282388647) (lf 129207784521898) (lf 138552827412566) (lf 12282388647))) (node (node (lf 47832446984211) (lf 15638012103) (lf 3326211) (lf 47832446984211)) (node (lf 127005338443943) (lf 14295916693) (lf 3424615) (lf 127005338443943)) (node (lf 7583703085) (lf 6510338127) (lf 1277980) (lf 7583703085)) (node (lf 32439015923739) (lf 1974385) (lf 133056342933606) (lf 32439015923739))))) (node (node (node (node (lf 1196166) (lf 103916399583387) (lf 16175169768) (lf 1917034)) (node (lf 14429659287) (lf 50033081294923) (lf 3547567) (lf 14429659287)) (node (lf 1035927981128999046) (lf 48934106587207) (lf 3457387) (lf 1035927981128999046)) (node (lf 97318524493969) (lf 6510321753) (lf 117659421818926) (lf 97318524493969))) (node (node (lf 13356032135) (lf 8389107757) (lf 16309313715) (lf 13356032135)) (node (lf 10537361555) (lf 14832738507) (lf 3309867) (lf 10537361555)) (node (lf 10994520702001000833034) (lf 123709622509769) (lf 3219847) (lf 10994520702001000833034)) (node (lf 102816619602099) (lf 1892455) (lf 138550679928886) (lf 102816619602099))) (node (node (lf 11745239183) (lf 4094107697) (lf 14020102025498824900668) (lf 11745239183)) (node (lf 10335993998) (lf 5302198289) (lf 3506497) (lf 10335993998)) (node (lf 11879686315) (lf 1810525) (lf 113259361976336) (lf 11879686315)) (node (lf 1499191) (lf 1925227) (lf 131955220676686) (lf 1499191))) (node (node (lf 10403094675) (lf 56630687883271) (lf 8658067553) (lf 10403094675)) (node (lf 1417385) (lf 133605361344659) (lf 3440987) (lf 1417385)) (node (lf 96218744414351) (lf 139103322218709) (lf 1245208) (lf 96218744414351)) (node (lf 3825655849) (lf 68726792478765) (lf 133055537627226) (lf 3825655849)))) (node (node (node (lf 4764852231) (lf 102816283967642) (lf 132506990739632) (lf 138554572243056)) (node (lf 14429642887) (lf 129207314784459) (lf 3162395) (lf 14429642887)) (node (lf 7046832169) (lf 12617996333166656798742) (lf 3285391) (lf 7046832169)) (node (lf 132503030800529) (lf 15101296856) (lf 131953073193006) (lf 132503030800529))) (node (node (lf 2885804043) (lf 139100906021045) (lf 1675407238955171892) (lf 2885804043)) (node (lf 120407060603027) (lf 43435743043599) (lf 3522863) (lf 120407060603027)) (node (lf 129204361732267) (lf 977398781112287384) (lf 3359103) (lf 129204361732267)) (node (lf 133603213598867) (lf 1612345298024710182) (lf 123157785346106) (lf 133603213598867))) (node (node (lf 13892706439) (lf 11806492702015303909424) (lf 139104127525053) (lf 13892706439)) (node (lf 1228942) (lf 6510157841) (lf 3227973) (lf 1228942)) (node (lf 11879686285) (lf 51133398229021) (lf 128652524994576) (lf 11879686285)) (node (lf 11437260579666835947558) (lf 1630362445917470762) (lf 119861129461846) (lf 11437260579666835947558))) (node (node (lf 12013756563) (lf 1035945575462789254) (lf 3162371) (lf 12013756563)) (node (lf 1368103) (lf 7852433491) (lf 3375457) (lf 1368103)) (node (lf 96218677297294) (lf 139103322218653) (lf 113260167282716) (lf 96218677297294)) (node (lf 101717107974297) (lf 132507057873101) (lf 128657893703776) (lf 101717107974297)))) (node (node (node (lf 9597689991) (lf 4094124061) (lf 1666395641519816786) (lf 9597689991)) (node (lf 7969822186296669536392) (lf 128656686547147) (lf 3195173) (lf 7969822186296669536392)) (node (lf 15637815465) (lf 972895731106496662) (lf 3391859) (lf 15637815465)) (node (lf 63225610018867) (lf 63229100089443) (lf 117659958689846) (lf 63225610018867))) (node (node (lf 5033517067) (lf 139100905906333) (lf 1990871) (lf 5033517067)) (node (lf 120409073868947) (lf 13893189774) (lf 3522871) (lf 120409073868947)) (node (lf 128654538801323) (lf 12765570287955624935450) (lf 3473791) (lf 128654538801323)) (node (lf 3825639445) (lf 1908841) (lf 133053390143546) (lf 3825639445))) (node (node (lf 792713258540826760) (lf 178126521466952) (lf 139104060407996) (lf 792713258540826760)) (node (lf 2214830097) (lf 63227623530515) (lf 3457359) (lf 2214830097)) (node (lf 26941189349415) (lf 68725987057693) (lf 85772107743256) (lf 26941189349415)) (node (lf 101717107957927) (lf 129758144512202) (lf 131955757547606) (lf 101717107957927))) (node (node (lf 954862087519248530) (lf 729161) (lf 3260675) (lf 954862087519248530)) (node (lf 56628540203047) (lf 14564368595) (lf 3309923) (lf 56628540203047)) (node (lf 3288719377) (lf 9298154428528259072156) (lf 126454307012636) (lf 3288719377)) (node (lf 1531963) (lf 139104396091565) (lf 138553498501216) (lf 1531963)))) (node (node (node (lf 11208351879) (lf 68723570860077) (lf 16443662563) (lf 11208351879)) (node (lf 50031738707987) (lf 7315497035) (lf 3326245) (lf 50031738707987)) (node (lf 58827831877675) (lf 53332287348761) (lf 3342709) (lf 58827831877675)) (node (lf 63225878470707) (lf 133606435250403) (lf 128655075131446) (lf 63225878470707))) (node (node (lf 43433863536651) (lf 516143) (lf 1761463) (lf 43433863536651)) (node (lf 85837127663781805736280076) (lf 7583948877) (lf 3277117) (lf 85837127663781805736280076)) (node (lf 3288703019) (lf 120960977617098) (lf 85771570872336) (lf 3288703019)) (node (lf 16443154611) (lf 132506789404873) (lf 119860592590926) (lf 16443154611))) (node (node (lf 1204243) (lf 14228750536) (lf 1056831) (lf 1204243)) (node (lf 53328528744465) (lf 133605361361107) (lf 3473751) (lf 53328528744465)) (node (lf 11142112670088899674126) (lf 123709890977949) (lf 123155503644696) (lf 11142112670088899674126)) (node (lf 12282388631) (lf 1941613) (lf 123159932829786) (lf 12282388631))) (node (node (lf 47832446984199) (lf 13490512009) (lf 3350935) (lf 47832446984199)) (node (lf 100616656707719) (lf 14832836821) (lf 3457383) (lf 100616656707719)) (node (lf 3288670225) (lf 6376087639) (lf 138548935098396) (lf 3288670225)) (node (lf 11584834534455804051498) (lf 7584194665) (lf 1884262) (lf 11584834534455804051498))))) (node (node (node (node (lf 1105927) (lf 103366643826858) (lf 132506990739632) (lf 138554169589866)) (node (lf 12282159251) (lf 58829174317131) (lf 3383707) (lf 12282159251)) (node (lf 3288670247) (lf 47834326425623) (lf 3178861) (lf 3288670247)) (node (lf 132503030849705) (lf 6510288929) (lf 119858445107246) (lf 132503030849705))) (node (node (lf 92918464454791) (lf 8389107741) (lf 1099011914909499570) (lf 92918464454791)) (node (lf 12550643867) (lf 15906480331) (lf 3359023) (lf 12550643867)) (node (lf 10994736874783114616842) (lf 123709622509721) (lf 3375485) (lf 10994736874783114616842)) (node (lf 102816485367955) (lf 1612345848116297798) (lf 113262180548666) (lf 102816485367955))) (node (node (lf 13892722831) (lf 4094107681) (lf 14020102025498824769596) (lf 13892722831)) (node (lf 10335993998) (lf 7584096335) (lf 3522881) (lf 10335993998)) (node (lf 12684992683) (lf 68725987057755) (lf 119856431841296) (lf 12684992683)) (node (lf 31339772796967) (lf 59930564976683) (lf 133054732320846) (lf 31339772796967))) (node (node (lf 10403111059) (lf 127008023109831) (lf 1056893) (lf 10403111059)) (node (lf 1482921) (lf 1089988771796639890) (lf 3473755) (lf 1482921)) (node (lf 96768768688294) (lf 123709890928797) (lf 138548666662936) (lf 96768768688294)) (node (lf 3825655833) (lf 13429734148749316948012) (lf 1785946) (lf 3825655833)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 1990771) (lf 1982578)) (node (lf 7896026202252887867526) (lf 129207314800843) (lf 3244315) (lf 7896026202252887867526)) (node (lf 7046897705) (lf 12617996332616565440534) (lf 3375473) (lf 7046897705)) (node (lf 1080961229026328744) (lf 1843420) (lf 1425454) (lf 1080961229026328744))) (node (node (lf 5033287691) (lf 139100906021037) (lf 138554908754100) (lf 5033287691)) (node (lf 12550627475) (lf 12322848423038629232654) (lf 3277107) (lf 12550627475)) (node (lf 129205167038635) (lf 1794139) (lf 3383707) (lf 129205167038635)) (node (lf 1089971177462849682) (lf 15638257891) (lf 126456320278586) (lf 1089971177462849682))) (node (node (lf 13892968591) (lf 11806492702015303909408) (lf 139104597410012) (lf 13892968591)) (node (lf 10335993998) (lf 7584096273) (lf 3293509) (lf 10335993998)) (node (lf 15906250925) (lf 68725718605853) (lf 131951059927056) (lf 15906250925)) (node (lf 11437260579666835947542) (lf 1630362445917274154) (lf 123159664394326) (lf 11437260579666835947542))) (node (node (lf 14161240211) (lf 1646665) (lf 3187075) (lf 14161240211)) (node (lf 30239724216359) (lf 7852466261) (lf 3490145) (lf 30239724216359)) (node (lf 1450033) (lf 139103053717661) (lf 117658213859356) (lf 1450033)) (node (lf 101717107875993) (lf 132507057873069) (lf 131956428636256) (lf 101717107875993)))) (node (node (node (lf 10134560903) (lf 8389107771) (lf 1666395641519816754) (lf 10134560903)) (node (lf 972878684850667656) (lf 128657491853515) (lf 3227941) (lf 972878684850667656)) (node (lf 1400875) (lf 1777753) (lf 3424627) (lf 1400875)) (node (lf 63225878454323) (lf 194620672491619) (lf 119858981978166) (lf 63225878454323))) (node (node (lf 112161730035853) (lf 1135011022027194524) (lf 1990839) (lf 112161730035853)) (node (lf 981886983818403986) (lf 13893157006) (lf 3359035) (lf 981886983818403986)) (node (lf 128655344107691) (lf 12765570287405265141786) (lf 3506559) (lf 128655344107691)) (node (lf 12416622771) (lf 62129454243881) (lf 1523770) (lf 12416622771))) (node (node (lf 96766755192972) (lf 1679561) (lf 1139544861982818492) (lf 96766755192972)) (node (lf 53328528777233) (lf 63228026216531) (lf 3490127) (lf 53328528777233)) (node (lf 26941189349391) (lf 123709890978005) (lf 102264782405656) (lf 26941189349391)) (node (lf 101717107859607) (lf 129758144512170) (lf 133055269191766) (lf 101717107859607))) (node (node (lf 1237015) (lf 860233) (lf 3285391) (lf 1237015)) (node (lf 56628003266567) (lf 14832804051) (lf 3342691) (lf 56628003266567)) (node (lf 7583703087) (lf 6510338139) (lf 128653330300956) (lf 7583703087)) (node (lf 33539064487979) (lf 1135037413930401964) (lf 128658296356966) (lf 33539064487979)))) (node (node (node (lf 13355835527) (lf 68723570860061) (lf 134706483716275) (lf 13355835527)) (node (lf 50031738707979) (lf 761933) (lf 3162407) (lf 50031738707979)) (node (lf 32438747488267) (lf 53332287332377) (lf 3252619) (lf 32438747488267)) (node (lf 63225610002451) (lf 15705358563) (lf 131953610063926) (lf 63225610002451))) (node (node (lf 43433863536647) (lf 4228341815) (lf 133056343752886) (lf 43433863536647)) (node (lf 121506572230805) (lf 5302231057) (lf 3350935) (lf 121506572230805)) (node (lf 4094009387) (lf 120960977617050) (lf 95667175669776) (lf 4094009387)) (node (lf 12685090997) (lf 132506789404841) (lf 123159127523406) (lf 12685090997))) (node (node (lf 1812127763) (lf 1630279) (lf 778303) (lf 1812127763)) (node (lf 6509830169) (lf 120410819158163) (lf 3490135) (lf 6509830169)) (node (lf 11142112670088899641358) (lf 121510733455517) (lf 126454038577176) (lf 11142112670088899641358)) (node (lf 828762948696850582) (lf 68727060930667) (lf 126458467762266) (lf 828762948696850582))) (node (node (lf 10268893331) (lf 15638143177) (lf 3416479) (lf 10268893331)) (node (lf 100617059360903) (lf 16443449557) (lf 3211625) (lf 100617059360903)) (node (lf 7583703081) (lf 6376087631) (lf 100067235512366) (lf 7583703081)) (node (lf 11584834534455804051482) (lf 62129722695729) (lf 138553901154406) (lf 11584834534455804051482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fe0c081770a7d 0x17cc309c2c70b91 0x14bc26046158c16 0x12602482b48c2f) (w 0x129a263c485098d 0x8ec2bf44a78a5e 0x14b42304619847a 0x14bc296461b890e)) (q (w 0x126a30ec46109da 0x187e07184cf09d6 0x120c27e462184aa 0xcf2311c3ad09fb) (w 0x4c40b64625851e 0x18a607a815a8c4f 0x18ae2f183490af1 0x332316c53708c1))) (q (q (w 0x8ec2c8462f8102 0xde42e646318472 0xdf42ee463386ee 0x572319c6330b9e) (w 0x8e42c046358242 0x6b40024637847a 0x18ee10b824c8c73 0x18f60a3814908a1)) (q (w 0xe3a31fc3eb0809 0xfac1ea464186b6 0x191619583908c87 0x32a323c0850191) (w 0x8e41284649809e 0x13be27884ee8c97 0x144c26a44c5898a 0x135e27884d689ab)))) (q (q (q (w 0x12e2240c4810965 0x29400244b38a56 0x14ce29984608c9b 0xca412e8369071d) (w 0x972327c3910656 0x16f2328c36906ca 0x17322c3c587009e 0x12aa329c37f0702)) (q (w 0xe042e746558906 0x13c2c4465786f6 0x13c2c246598b7e 0x196e32c83790b76) (w 0x12c232ec0b10009 0x744258c4c10a5e 0x136e29084da8a5f 0x118425585130a69))) (q (q (w 0x12b232fc15f0957 0x14ac29444ad890a 0x198602780ce8a53 0x12ba331c04f02d1) (w 0x68e24c81a308ee 0x11de071847d0939 0x6d612a81b50c3d 0x32223ec06b067d)) (q (w 0x187e057849d80fe 0x19962d683790b51 0xf5a333c0af0009 0x2c40644669873a) (w 0x138e29584e28cd7 0x99c15b466d89b2 0x19be328838e84cf 0x972338c46b0be5))))) (q (q (q (q (w 0x19ce1c782b1054a 0x19d62fd82d70bbd 0x19de10b82150af9 0x118412886170a59) (w 0x15d230bc2270a5b 0x181a33cc5af042a 0x1d233dc577044e 0x1d60328303017e)) (q (w 0x102a05fc4f10a6d 0x120c288430384fe 0x17d41a785dc8907 0x1fc00245118ae6) (w 0x33433ec0810a6f 0x1a0613582b68cff 0x1a0e10f81210401 0x7c60f980e703e1))) (q (q (w 0x145a0f9c17504a5 0xf7420445178a42 0x1a1e13482b68d0b 0xcfc1a182a50529) (w 0x54c2c3804f0d13 0x1a3602680048d17 0x322347c0690191 0x3d42ef46918112)) (q (w 0xc4c1a146938b2e 0x9a415c43138562 0x1a5e04480048d2b 0x1a6e0678699811a) (w 0xf741ef84090ba9 0x175421a86088d3b 0x10e421a85fa8d3f 0x174421985d68bf7)))) (q (q (q (w 0x8c15b45d18bf6 0x1a8604680048bf7 0x1a8e06680cb00ce 0x1a960db81bf0411) (w 0x14335c0890cd5 0x51c09a46a7809a 0x199c354c209041a 0xdfc2ee46ab809a)) (q (w 0x148c23646ad8b7e 0x38c00084930d5f 0x48e08d81230d63 0x2cc33380430a8d) (w 0x1ad61bc85d88d67 0x1a2228ac52b0a29 0x177400280b105c6 0xaac1bf86570096))) (q (q (w 0x1a2a2c4c6590b12 0x12c00280b105c6 0x161c35385870b06 0x16a402786aa8b0f) (w 0x19661bc837b0b76 0x1a2e2ec84390bf9 0x322355c12102c1 0x1ae605886b7810e)) (q (w 0x1a9c2e446bb800a 0xdec1bc85d90bce 0x1af62f986a786ee 0x1afe30784350bb1) (w 0x1b062ca84370bad 0x1b0421e84350b41 0x11bc23680008b43 0x11be043800488db)))))) (q (q (q (q (q (w 0x2a406546c18116 0x149c34e84488d87 0x5bc0ad469d88b6 0x121c23f869d0952) (w 0x3d410084b70972 0xada34ec45f0242 0x11f406746c5804a 0x51409b447d8162)) (q (w 0x1401080cc8d8f 0x1b2e36080cc8d93 0x5aa362c6c502d9 0x1614363c16d0d8e) (w 0x334010868b0d3a 0x85c1aa86cb0b2a 0x2a400286650ade 0x174c04c80b30162))) (q (q (w 0x1af42f983790bb6 0x1a7635e80cb0c66 0x12366c1e70ac9 0x4842c746cf8d0e) (w 0x2c436746d18b6e 0x1af434d869d0d7a 0xdec2e3469d8d3a 0xdec2c946bd8be2)) (q (w 0xdec2e446cf8b32 0x2cc19f46d38be6 0x1a7634e86d28dab 0x1ab41bb837b0b79) (w 0x1b5e1bb85e68d5b 0x80a34ec69d0be6 0x58236cc45f033a 0x121425d46db81ea)))) (q (q (q (w 0xf541ee8448890b 0x15bc1d08355043e 0xae4134826b0bb6 0x14369837908b6) (w 0x103c34e80b10152 0x332134c3770bce 0xa3c369426b811a 0x149c34e82690dae)) (q (w 0x9a606584b7090e 0x32225bc28f0b91 0x1a9c13444bb80ee 0x32400d869684d3) (w 0x1ac17346978d36 0xd0c1a082f70192 0x18cc2dd828f0d37 0x9a436c80990d2e))) (q (q (w 0x45c1bc837b0d3a 0x1ac0644269881e 0xa3c059869a8d4f 0x1a7431985bb0b52) (w 0x1a4434dc37906f6 0x32236ec40f04d2 0x9a434d86dd0d42 0x13434a46a1881e)) (q (w 0x2c42d38005051e 0xdec34e86a10166 0x9a620782690d36 0x179a343c04d0d0d) (w 0x165a134c37704d2 0x1a52350c633087a 0x2c40998005009e 0xf540a483130166))))) (q (q (q (q (w 0x164c189c3a1051e 0xad234ac43d0872 0x7d409986dd809e 0xe841ea81490d36) (w 0x16ec14785950876 0xde41bd840f0d2a 0x1a741bb82690d42 0x1a5634682b484d3)) (q (w 0x1a74147834305ca 0x1b7e02682b48d37 0xa3c34d80b10d29 0xdec34e85bb0bae) (w 0x171a2ebc37904d2 0x1a742eb84350626 0x9a42e883a506f6 0x10d42f2431386f2))) (q (q (w 0x9a418985d78c66 0xe841ed426986ee 0xeb2189c5c7051e 0x13e42c2869581ea) (w 0x97c012848702da 0x13422482b90a4e 0x19942b78005043e 0x2cc05880a9068a)) (q (w 0x108c1ee8343067a 0xa3c1ed83d90726 0xc4c21a85db0b76 0x17442d083a50bae) (w 0xdec1bb869d08b6 0xf6a012c26906f2 0x1ad421c83a1096e 0x103c134837b0d3a)))) (q (q (q (w 0x1340664025804a 0x17cc01286d684d3 0xc4e14782b4804b 0x16ea211c6a70685) (w 0x1712243c5bf06f2 0xfac1eb44b7859e 0xddc14785e689f3 0x113a2d0c6d30be6)) (q (w 0x10f42d145d187d6 0x199602580048bb7 0x32405980b10266 0xf541f886a30d32) (w 0x10d421c83a107b6 0x10dc21d83a08d37 0x13c33381328d3b 0x1a5c34c80cd009a))) (q (q (w 0xf541f883db0d5a 0x18cc21c84350742 0x121a34bc0250b42 0x117c36d44878cae) (w 0x1ad601180048d33 0xae434dc69b090d 0x32c06680b10d6a 0xae634b85a1004a)) (q (w 0x1a5c2d0869b0049 0x108e05884228d37 0x168434d804d000a 0x18f215cc2b90d2e) (w 0x10c22d0c0e90862 0x12c40e7469785fe 0x8b40d7469b849e 0xcfa369c6a90416))))))) (q (q (q (q (q (q (w 0x144c28246d7816a 0x11540e1844e8a0b 0x51c0a581688a27 0x1b8608881688db7) (w 0x115422781c30861 0x1b960ce81fe8dc7 0x140a350c3770d41 0xad4243452b8a56)) (q (w 0x1ad406646e78d46 0xadc351863308fa 0x32a23ec6a3090e 0x18cc373847d0676) (w 0xe5435f447d8d46 0x12140fe46a38d16 0x1b9e1de84048d6b 0x1654374c6c10191))) (q (q (w 0x1421186328b2b 0x108e23e8487009a 0x196c090868f0cb1 0xae42e985cf0cae) (w 0x121c02680050162 0x174a32cc63308fa 0x1652347c2b90d46 0x140c23f84a90d32)) (q (w 0xa0c32c868f07a2 0x174c01c868b0846 0x2c432b865b0572 0x11f4243804d000a) (w 0x2c424e44238c66 0x140e3488422890f 0x140c05886670b55 0x3222cac00306ee)))) (q (q (q (w 0x16542d686338cce 0x22621180890006 0x1b4a2cac68d0d9d 0x83232bc435087a) (w 0x1a3435646598166 0xdec02685a68cb7 0x1a3e23e85ad000a 0x196c34780b30cad)) (q (w 0x195e23e82b9004a 0x1a3e21181530d22 0x108c0a980890cad 0x16ac1bb85ac8113) (w 0x222351c0b1015e 0x140a044c1170242 0x170c02680050162 0x17b41bb837b0bc2))) (q (q (w 0x22623e82b90112 0x1ab62f583770bbd 0x175a350c6a10b31 0x12e436c85f106ee) (w 0x1a8434c84a908fe 0x140c04c80b10d5a 0x10e421e847d0072 0x140e0448423086a)) (q (w 0x140e28186a30d1d 0x16842ebc30108a9 0x4d40a3863d0292 0x10d415c80250a06) (w 0x6ba012c1530846 0x4d405986a901d2 0x4e621a843d0272 0x1a642f5837b0b81))))) (q (q (q (q (w 0x1b6425c847f0952 0x264064447f8d7a 0x14046804d08fe 0x165421a84390072) (w 0x196c09c8657087a 0x940a982b908fa 0x161a012c4230112 0x942c4837706f6)) (q (w 0x9623e82b90846 0x9601283790be5 0x18ba044c65d0bcd 0xa0402d4139809a) (w 0x16340ba854e8503 0xdee0a981770573 0x112215cc53f0571 0x148427d442387be))) (q (q (w 0x11fe1ac825c88fb 0xf0a254c2fd04b9 0x12e62028409022a 0xc8e191832504b9) (w 0xe4227dc27904b9 0xd5c23f45038646 0x14fe1c880248a43 0x132a1e7c505079d)) (q (w 0x132e12a80010d5e 0x161e0c9819b0d61 0x16262e4837f0bcd 0x16562a382cb0bc5) (w 0x95c12d832d0721 0x16f41be85ba8b43 0x19c06645f18ca6 0xbfe17f844e8c5f)))) (q (q (q (w 0xac231ec0f50abd 0x12c41294653851e 0x68c07144b1839e 0x187630e83888347) (w 0xcc432bc4e30a61 0x10e41d0465b88c2 0xa2c265468f886a 0x5442274285850a)) (q (w 0x1a6614a833c8517 0x1a862338227049d 0x10860de84210861 0x822351c2a907ed) (w 0xf7c1e546ad8166 0xcac194825c8d5f 0x10140a786a28653 0x5401546a38816))) (q (q (w 0xcd2015c05b00ae 0x1b840b64057868e 0x118405f84de80b7 0x14c62988460817f) (w 0x187235ec3550c39 0x134412a46cf868e 0x137e27884de89a3 0x80c369c4850a71)) (q (w 0xc5c1c8420388c2 0x12d626484b48db3 0x132623081cf0a72 0x332370c21f03fd) (w 0x1bb615b86eb8046 0x1b7e15886df04d9 0xad2266c4cd04a9 0x133c12a46ef808e)))))) (q (q (q (q (q (w 0x133e29a846084ab 0xe9c1d681090775 0x13a627884e88213 0xf5229ac6d308c1) (w 0x14d40ff46d38526 0x118432b83328a6b 0xe3c17e83908caf 0x1bce328844e8de3)) (q (w 0x15a37ac1e704a5 0x8e431d405786ee 0xdde1bb86ce8c77 0x230bc4670c2d) (w 0x11ec000447988f2 0x11c6238800088f7 0x2239c4730001 0x124c071400188ea))) (q (q (w 0x124e24a80e288eb 0x38a24ac49701c5 0x126c07144978932 0x118629c846081c7) (w 0x13ca248c4f10921 0x148c24444998a46 0x1236291848c8913 0x128224dc523093d)) (q (w 0x1494238449f8a46 0x124e292849288e3 0x1252239c51f08e5 0x147c26644958a3e) (w 0x628680008943 0x11e224bc50d092d 0x13ac12a447989d6 0x11ee25f847a84ab)))) (q (q (q (w 0x18ea17cc2f90841 0x904341442188ce 0xdde23283768483 0x102a25fc4e309a5) (w 0xfdc0a780e50786 0x133604d86e08787 0xe3a269c36b071d 0x85412744eb868a)) (q (w 0x13ce271853089e3 0x23a286c2890cb5 0x147e06580c90036 0x1302291c06f0d51) (w 0xa5c15845258c36 0x102c0a783f68a73 0x11ec27b43f7880a 0x12fe25f833688f7))) (q (q (w 0xa12310c11d0c41 0x131c127428585b6 0x133420983328c77 0x1e41854413888e) (w 0x7600e8004899b 0x137223dc47b072d 0xe5418483cb0a0a 0x137616b828904c2)) (q (w 0x33232dc0430199 0x26425d46838116 0xd3c04d84128d9f 0x70e0e184548827) (w 0x972370c2a507a9 0xdbe22a836f06e2 0xdc6204814b08a9 0xbfa37bc4770a15))))) (q (q (q (q (w 0x1be637182ff85fa 0xf9a37dc0df049d 0x9ec20243e78a12 0x1bfe23b85008dfb) (w 0x6ba262c4c50711 0x83410587018372 0x1c1613f863e8e07 0x1c1e25a8191039d)) (q (w 0xb9a384c4c104a5 0x192a385c34100de 0xc22292c2170a4a 0x1c4291470d84c2) (w 0x1c3e19283908a47 0x1c4612b83bd07ed 0x1bc389c2950681 0xe8234cc69905ce))) (q (q (w 0xfac31f86d3077a 0x1c5e11780ea8e2b 0xd7e1b0835f04b9 0x49e24a84a3024d) (w 0xcf21b0c0390195 0x85c127433d8e16 0x2b6056833e8e17 0x115238cc2170c95)) (q (w 0x6ba38dc3f1045e 0x1c76103820b00da 0x127e23a849f0249 0x1c7e29985170829) (w 0x18fa390c3b50755 0xb4c1424723876a 0x1c3616b870c850b 0xfd422840bf817e)))) (q (q (q (w 0x104e10f84128e4b 0x1b7a393c0470195 0x1892394c2b104f2 0x52409942f585ea) (w 0x133618e84cc8c4b 0x11da17ac2fd05e9 0x18fa395c17b02fe 0x97c1d343af875e)) (q (w 0x146c21543fd87fa 0xa94254451b84aa 0xb9405a83428953 0x1cbe15384048e5b) (w 0xfac38282ff04b9 0xf0e15383c28e63 0x12e2397c72f07ed 0x6b410643c38786))) (q (q (w 0x1cd61f584088e67 0xe9a0d0c4af0341 0xb9405643a784ee 0xb9602382b6815b) (w 0xfce12d83f30dc5 0x31a257c2d70615 0x19b418746e3814a 0x1c1429c466d8662)) (q (w 0x80229cc25704f2 0x20c0664737890a 0x1cee1c983a88e73 0x6d239ec0470199) (w 0x42c0a082a305e2 0x57205dc0bd0176 0x4c410640bd822e 0x5c40b984748283)))))))) (q (q (q (q (q (q (q (w 0xdac1b3825c836b 0xbc615083e88547 0xd9e10881e9049d 0x1cfe0b8817301c5) (w 0x8323a0c0b30685 0x5b23a1c20b0372 0x114a02dc05b020a 0xbf423f41b98372)) (q (w 0x1d1609b816688ff 0xada3a3c0a70195 0x12c3194749809e 0xf5c15382928c67) (w 0x1b1402d474b87b6 0x6b4104474d809e 0xadc15284fa8e9f 0x4d410344fb856a))) (q (q (w 0x3ee07d81668ea3 0x1b6105806d040d 0x9023a9c14b0811 0x3b40b642418136) (w 0x1a400d80048eab 0x1d660c184088eaf 0x117c22d81e70d35 0x79c258469b842a)) (q (w 0x1d6e29782528963 0x11123aec0690009 0x14bc12743e587ca 0x1d7e16585488a5f) (w 0x12c622f845b0961 0x117c22d86cd0a5d 0x1d6e0f3875a8a5f 0xf523b0c04d0d05)))) (q (q (q (w 0x106a312c3db0c4a 0x3c4358476385a2 0xf741ec40f181ee 0x145420c47658506) (w 0x1da6256815a8ecf 0x1bd23b5c19d0399 0x5441fc46f582ee 0x1db620485b287f3)) (q (w 0x1dbe0ba821704a1 0x64425380bd0419 0x116c37a84b10982 0x17aa05ec17708be) (w 0x9ec15b445b81ea 0x86c0fe43f787ee 0x1210dc23f0326 0xe4066423f8102))) (q (q (w 0xe4437884fa894f 0xdf42f344b1871e 0x1dc61c7802489f7 0xa5a34dc19d0d35) (w 0x9ec1364773854a 0x1dde13c826c8eeb 0xf6a3bcc395082d 0x150a3bdc3d7054e)) (q (w 0x5823bec5a70596 0x3d432f44ab8956 0x116e22d85988cbf 0xd6614683590681) (w 0x82a3bfc3ef07ad 0xfe63bd83d707f2 0x85c35ac6b508c1 0x129623c84a48f03))))) (q (q (q (q (w 0x12c0664783824a 0x1db23c3c0810f0b 0x1db62d385430596 0x760b4801d02cd) (w 0xce619c82f705d1 0x1e2622883010861 0x2bc067478b88aa 0x20c064478d80fe)) (q (w 0x1e4634e874a8f1f 0x1c6a0dfc1bf040d 0x1c6e11783f10f12 0x1b1a218c5d70861) (w 0x182a096c16d025a 0xfd43ac45d78596 0x1e2602580ce8eb3 0x1b6e09586db0415))) (q (q (w 0x6fa3c9c67d0191 0x1e1c33341b7836e 0x8ec11c86190b22 0x10c421741bf8f26) (w 0x10c616484b6885f 0x12de1a383490af9 0xaba30cc739037d 0x16bc13082d7097e)) (q (w 0x10dc21d85a90b6a 0x1e442d88289087a 0x2bc05885a70b56 0x13c01c809908be) (w 0x8e43c98619037e 0x12fe30c804b000a 0x12fc2d4c23d0b1d 0x8f4095858e897f)))) (q (q (q (w 0x7b40f784bf01d6 0x1e1431b45b5837e 0x16d60df80830b6a 0x3ac31b81d90259) (w 0x4b60df81ed03de 0x4b4022804f0ed9 0x5240a282390c6e 0x6fc0f681ef01d6)) (q (w 0x1e4c2da8667097e 0x6fe163856c825b 0x7662de82c70bc5 0x101a0f7c77d0b65) (w 0xc94337440787d6 0x29434844bf8722 0x186605786908b6b 0x153a096c12d03e1))) (q (q (w 0x10f409641f1858e 0x153e059820a825b 0x151a31bc75d019d 0x1542348c5bd0592) (w 0x1e462e4876d8592 0x12dc2b883550bd1 0x32c3ab8208896f 0x1e5611682068eaf)) (q (w 0x1d2a047c08f0191 0x8ec2d147978262 0xf6e09883da8f33 0x5b23cdc0210c4d) (w 0x1d7c2f7479d8096 0x7c42a2475f8b7e 0x1a220f8c75f0862 0x9641ba44318d4e)))))) (q (q (q (q (q (w 0x12dc288425984ae 0x96612c838e8a23 0x1a9e00d802102d5 0x70e1f581c30ba1) (w 0xcd22e8c3eb08a1 0x188c267475f8512 0xc742f94623872a 0x1e862ec879f8aca)) (q (w 0xfda3d1c3290721 0xa5c15a43f784ae 0x59410647a584ae 0x21c0d587a7819e) (w 0x1eae1ae838e8f53 0xce223fc32508fd 0x119c38c406f80de 0x108e23184228673))) (q (q (w 0x196a257c37d095d 0xdfc38647198102 0xd9e11c83668e1b 0x1bea38dc0e90e35) (w 0xdfc05f46fb88d6 0x1dbe11e876e817f 0x1a6a37ac23b0de9 0x2c4218469b81a2)) (q (w 0xdf61be866c8163 0x1d6a218c2390a49 0x8e43c045258476 0xde61bc84cc8cdb) (w 0x1bd2266c4670edd 0xdfc28646f588d2 0x1c5612b87148a1b 0x19b2218c4670861)))) (q (q (q (w 0xe0426e466d88ce 0x1d6e10a852c89bb 0xec61d884250741 0xcfa212c33b052d) (w 0xe541d4476f868a 0x172c16485528f03 0x14f4164856c8f5b 0x1ec605286b68f5f)) (q (w 0x1542136c7a504d9 0x1ed62e487b38596 0x3323dbc4a9071d 0x1bfc1dc47b9808a) (w 0x1eee04380ce8773 0x10223dec28907a1 0x19c10447bf87ea 0xfd421787248f83))) (q (q (w 0xdae1b58322885f 0x3aa392c2cb0b95 0x1c942a941a5834a 0x15ec1a785e68e4b) (w 0x1f1609f849e8f87 0x114a25ec4970979 0x134217cc2f900de 0xb443b742bd857a)) (q (w 0x1f1e1df840a8edf 0x8223e4c19d039d 0xa2c22947cb845a 0x1f36095806c8517) (w 0x1f3e2df82890bb9 0x35e06b80d30a75 0x11823b5c2390ed5 0x3d42fe47698ed2))))) (q (q (q (q (w 0xdb41c547d18b46 0x8e423184ce8fa7 0x14d611c85348fab 0x74a3ebc17704a1) (w 0x11a430547d98336 0x1f761a882548fb7 0x29c3abc7570191 0xd4c1a884d08fbf)) (q (w 0x1f761a987dc86a3 0x3e23f0c1a70411 0x29424e400f801e 0x127602280ca81f3) (w 0x186a3f1c5050799 0x12541f347e58472 0x125639b846087cf 0x1b8a39bc4d30f45))) (q (q (w 0xe543b146e380fe 0xf1c19a47638d12 0xefc20343c78892 0x101e1b6838e877f) (w 0x10b23d1c2390a59 0x126c23a442d85da 0x1f9e01c81688937 0x1b923d1c2150f45)) (q (w 0x67429a46e58472 0x1fae03380b68fd3 0x18923f6c1770861 0xb041dd47ef851e) (w 0x9cc1dd43ab8756 0x9723f8c3a9075a 0xc0e20483030552 0x1ad611c81210d69)))) (q (q (q (w 0x10b620b842d0835 0x11dc24c851d072e 0x4640ad47f388ea 0xbf617e83028feb) (w 0xf62181c1890811 0x106a3fbc145029e 0xbc41e647f9872a 0x4cc27c42f183ee)) (q (w 0x1fee08a863e8267 0x18d237bc6f707d1 0xdba253c239094e 0x12b4253436f8dce) (w 0x14c429583d0894f 0x1c5432847fd872a 0x1a5e34b838a8e2b 0x1ffe30883470bcd))) (q (q (w 0x8241068147046d 0x200e342860a9003 0x1cfc12a82a10891 0x5f4129480583c6) (w 0x12f4114480783ca 0x12f6113856c8453 0x7ca404c2610d29 0x168a405c61b0982)) (q (w 0x5dc296480d8d9a 0x182c1f58604901f 0x204e0ba85509023 0x63402a481584a2) (w 0x205e144805680ab 0x1812110c22108ed 0xb041a846d18da2 0x206613b851a86a3))))))) (q (q (q (q (q (q (w 0x203a3e3c18d0f8d 0x123c050480f88d2 0x38429e40a188e6 0xa14199481b81b2) (w 0x9841d6481d866a 0x31602180c4903f 0x11523adc0d90eb5 0x3642b6482186c6)) (q (w 0x67416b841a9047 0x1d6e235875a904b 0x1cea413c14b0f7d 0x27c23c473b876a) (w 0x514075409d813a 0x1e0208ac115013f 0x484302482981ea 0x9042f3482b8b6e))) (q (q (w 0x16dc30286110af6 0x16cc09086008483 0x18341658552905b 0x37429e460d8b96) (w 0x15ea06bc0d70aaa 0x157a06ec61106aa 0x34c2b6482f863a 0x34c2bc48318ab2)) (q (w 0x34e41882c70ac6 0x18722bcc08b0cb5 0xec2e440d381a6 0xa9421248318aa2) (w 0x7fe11c81fe884b 0x7f2100c2390401 0x8e431a41fd8472 0x1a603487c08c6b)))) (q (q (q (w 0x201a0f9c23d03e5 0x3a421747c18476 0x1ea605787a8885f 0x80a32fc2430cbd) (w 0x8e424a42038472 0x104e11c8412892b 0x1d7a3e4c2390f91 0xdfc40e475f86fe)) (q (w 0x2016233880486ff 0xb9c17b825b0e25 0xd8431a42f78d12 0xe44378832c86c3) (w 0x177a403c2590e27 0x177e18684af04c2 0xae1c882810055 0x12140c7b30c15))) (q (q (w 0x40d047b38356 0x6863da860a8003 0x20762e182cb0a99 0x3aa419c3490bcd) (w 0x1974065412b8256 0x21c3d481de8cbb 0x37c2ab47a98356 0x9b613682b68aaf)) (q (w 0x1f7a41ac047019d 0xd8c19f48378462 0x20ee35b80049073 0x1ec4002483d8cce) (w 0x210606c857b107f 0x1fe2405c23d1015 0x6f40dc47f985ae 0x9e413e80948373))))) (q (q (q (q (w 0x9f614485c0837b 0x210e07080df0a75 0x1722422c3950f79 0x1d841c0c5d90702) (w 0x5b4089812a908f 0x10f4423411382d6 0x13ec2ec412b8d76 0x4ae21e812b02db)) (q (w 0xa3c1e1827f0e5d 0xb8c36b48478e52 0x194c388884685c7 0x2cc3ab46d784f2) (w 0x83c33b82270b72 0x14ee06a853a908f 0x9232dc08d0cb5 0x14fc3b8858908fe))) (q (q (w 0x14fe290838e88ff 0x11fe012847f0be2 0x162606880db0a79 0xe4437883110ce5) (w 0x1552188c47f004a 0xc440b6447f8a76 0x5b429f802482db 0x5b4387802482db)) (q (w 0x13ee27d85d90623 0x14c02c814d006d 0x536188838080a7 0xe3c1c8835b0dad) (w 0x53427d816d004a 0xc4c30243818622 0x14a42c78423009e 0x1a8429784c30fa2)))) (q (q (q (w 0xd742bd80d1108e 0x534012845f068a 0xe04305843309f6 0x168c2b28079101a) (w 0x184418885d90256 0x943b8835b0c8a 0x163a211c4fb02da 0x32c01c804f017a)) (q (w 0x1a6c06885b70166 0x183c305857b00f2 0x53409585d90b46 0xd7421183810622) (w 0xe3c2b284fb004a 0x940b68645004a 0x2f61f586d2804b 0x186a095c58908fd))) (q (q (w 0x1d7c2f4414d804a 0xa420b6c6070b96 0x13cc3af4291854a 0xd76231860a8623) (w 0x1c2a1c0c0e10a99 0x9421844238472 0x117e04c875e8863 0x16b223fc0df0ac1)) (q (w 0xe042f644c3858e 0x157406d85488703 0x3d425544f39086 0xc442f644ab804a) (w 0x12e2188c0250b7e 0x943f244fb8552 0x14be14486ae8a53 0x101223fc47f0bd9)))))) (q (q (q (q (q (w 0x6240b5444b8896 0x15561f584b88a77 0x15c22aec0d50a8d 0x5dc126456181b2) (w 0x17c619286508b13 0x14b230dc80d04a5 0x119c308452d804a 0x12f625e85ca8ce7)) (q (w 0x1f5a2e5c3270721 0x3d42a0469b847a 0x18e435446d38a96 0x191e05386468daf) (w 0x130e2d384c30b65 0x156406f84c50de9 0x942df85c50b26 0x17e407a859e898b))) (q (q (w 0x14ce01285328deb 0x195a385c8230b7d 0x11ac2624657804a 0x94184446b8b7e) (w 0xe2601283888613 0xcca19ac0250669 0x941984333804a 0xc36012830c8663)) (q (w 0xc2a187c025061d 0x9419b430b804a 0xabe01282ae866f 0x1872262c0250c2d) (w 0x9426445bf804a 0x118601284608993 0x18b2298c0250a61 0x942674617804a)))) (q (q (q (w 0x80e0128202899f 0x19b2209c0250825 0x94311461d804a 0x18b6012871e8c47) (w 0x14d2336c0250f45 0x943ea4535804a 0xf1e01283c68e1f 0x1fb235ac0250d69)) (q (w 0x943fe471f804a 0x1da601287688ee3 0x125232fc0250cbd 0x943ad4495804a) (w 0x1e8e012880e8eb7 0x177a3eac0250fd1 0x9435e45df804a 0x34e01280d28d7b))) (q (q (w 0x163a012c0251015 0x1f5e01c803b02d2 0x13423f2c4df0619 0xe4218fc31f0642) (w 0x43c1dc42fd85fa 0xee632680c88643 0x84412647e98e32 0x47c23c80e303c6)) (q (w 0x57407780f30232 0x8ec26384ad02be 0xe3403a80928fdb 0x1ff60a6852680eb) (w 0x19f43f4480b8892 0x203e17e838e8fd3 0x80a3d1c23d0f45 0x89c34d48238242))))) (q (q (q (q (w 0x194e13c86529087 0x211e05a806b0d11 0xfbe1eb83ef07f1 0xcda1fcc2d70cad) (w 0xa94149484985ae 0xb5c213860e9097 0xe44338442785a2 0x6de0db871c909b)) (q (w 0x2122427c19d0b65 0x13406548518506 0x19c4320867290a7 0x213433987db0a72) (w 0x215e1c7867090ab 0x19c442a866f0ce5 0x159403c85a28cdf 0x2166378867090ab))) (q (q (w 0xcc234cc35b0d31 0xf7427186f9068a 0x1c3426e82d709b2 0x176434c85e70512) (w 0xc5c33983230bfa 0x181433785c90ce2 0x13761b483f28663 0x138425a81d10b45)) (q (w 0x3b44068855095e 0x1a641d985e70876 0xe8c13f82790bb2 0xcc412e83230652) (w 0x19cc22e84dd0e62 0x183c42c83170cde 0xcc621983298ce2 0xdf42708707084d)))) (q (q (q (w 0x168c4068855061a 0x17642f3845d086e 0xe7c2fe82610896 0x18142ec82890662) (w 0xcac382827f0bce 0xd14328835b0be2 0x19cc19485c910ae 0x1f6c33883170cde)) (q (w 0xd6c38a4329909a 0xcc60a687088657 0xc3a199c2d70665 0xfe42e3437d85ae) (w 0xc3e26f830e873f 0xcc21d1c7fd0889 0x1d9c29843b382ee 0x112e194852c884f))) (q (q (w 0x133a22ec63b08c1 0xd1c1c443cf879e 0x39c074818e89c3 0x17c628284ce831f) (w 0xe8e1ef84630745 0xeca231c3290cbd 0x1840d143b388d2 0x18ee194814c8347)) (q (w 0xf3a32fc1c70fe1 0xa2419b43cf8512 0x165c2c9859d05ae 0x19c63b986de8cdf) (w 0x134618c831b09a1 0x16fa15ec2c30579 0x85424a46738652 0x85422546998136))))))))) (q (q (q (q (q (q (q (q (w 0x1f9430b46df81aa 0xca430b46f984c2 0x59a384c4df0e0f 0x60421843b18762) (w 0x1c5619485328e1b 0x202a135c04b04d5 0x9e42544767842e 0x33a3b9c2b5056e)) (q (w 0xd3c2bb416582ca 0x17c41e847db8c0e 0x3b425d81d28be3 0xca42f847e582ce) (w 0x202e19485308ffb 0x80a426c3290d69 0x5dc0ad4203833a 0x215e0c380fa82b7))) (q (q (w 0x1d9c22282f30855 0x21660a68527042e 0x13e409981450e69 0x2d429186888267) (w 0x5163fd8734816b 0x4c40b481110c4d 0x5a60b783be8223 0x16ea1dfc18301d5)) (q (w 0x171c2e185c10ff2 0x1dbc18545238b7a 0x170629984db0b7e 0xa5a1bec26106f9) (w 0x17821b4c35b06d2 0x185a2e1c5e50ef2 0x170a2e3c329047a 0x16f220cc41905ae)))) (q (q (q (w 0x89c29e45c38bbe 0xf5e09883d68bbf 0x16f2190c2770641 0xc322f0c5a70e82) (w 0x1e622f2c31d00f2 0x18bc324476f838a 0x1a34066462f809e 0x16042bf80af0d82)) (q (w 0x1a3406545818472 0x1604064857f010e 0x15fe11e876f0b06 0x15fc3cc804f0d95) (w 0x334025883c8b03 0x15fc11c85810b4e 0x15fe3cc86c10f32 0x19041c785390ca1))) (q (q (w 0x13406745398722 0x160e04580ce8b03 0x1a4067476f8096 0x1fee0bb882c8ef3) (w 0x108a3bfc12f0efd 0x11a434d442388ce 0x18a612186288d37 0x210a270c46509c1)) (q (w 0x8e4278446988d2 0x56e11e815a89e3 0x13ea3adc2390eb5 0x8e436f44fb84ae) (w 0x1d9e11c87668dbf 0x2052232c4650d79 0x91440246bd847a 0x9461948250900b))))) (q (q (q (q (w 0x1d9a255c2430955 0x4c41f7446788ce 0x1d9e040878887df 0x8b6117822d01d5) (w 0xf92133c03904cd 0xf04206421d843a 0xd341a582548783 0xc3618b830c84ab)) (q (w 0x109c28a84190ce9 0xd362ab85ac8697 0x10121f2c1b901d5 0x1dec1f68409022a) (w 0xfb61fa8370822b 0x16e208ac1150179 0x106633b856b044e 0xc221dfc187077d))) (q (q (w 0x1edc1c8430984c2 0x157a213c2590dde 0xc24185859b00f2 0x15cc06a85488613) (w 0xae4296430b9036 0xd461a883888aaf 0x7f4018813d024d 0x9d405d412783fe)) (q (w 0x9d603b84c88177 0x24a269c4d30a05 0x15b2049c0970382 0x48424a4097842a) (w 0x140e0f3855a8383 0x133a33ac69b0c15 0x1fe42fc467789aa 0x175430485e30c02)))) (q (q (q (w 0xa2c07486968ddf 0x10f439483908517 0x524117820b084a 0x3a43c5828b0876) (w 0x1e2a212c71b045e 0x16ea34bc22f01d2 0xe7e2bf85e1073e 0x180c2fb80f70509)) (q (w 0x195c3af833502be 0xb2c16186b302ee 0x11842c784e9095a 0xe404c83290c2e) (w 0xfe207bc0cd0b52 0x18242f1858d047a 0x59c1cf80f70baa 0xca421e81dd03b6))) (q (q (w 0x81c148834503ea 0x1b4174820b0132 0x8bc34b814f0292 0x1c6c145835b06ca) (w 0x8bc217843b084a 0x193c2f940f7886e 0x52606880d90aca 0x53e2f980e10aa1)) (q (w 0x16fc3d783490d21 0x6d43fa847483b7 0x12aa0eec1e303ca 0x1f62145c11f007a) (w 0xa841e5429180f6 0x1b3437d429b8536 0x71c21042c38aca 0x53435a87690982)))))) (q (q (q (q (q (w 0x15ca174c2170242 0xe542d7436581a2 0x484314439f8b62 0xbd4329825c884b) (w 0x1636194846085eb 0x14da151c2a3071d 0x20222dfc7b90f0e 0x12ac29983c908fa)) (q (w 0x17561308677055e 0x2f20a0c6390281 0x132a05ec3eb0dc2 0xb4c3de803104c6) (w 0xabc14d827105b6 0xa2428683950ebe 0x13a4267850509aa 0x2bc33242718c2e))) (q (q (w 0x162c06480cd0537 0xb4e11c85af047a 0x132e0b7868506f5 0xad22c5c08b0b01) (w 0x89c2ba43c38786 0x18400045e18bfe 0xd2c29840018362 0x152c3fc854c8697)) (q (w 0x17ee00d85fa8c07 0x119a15cc2b90661 0x17aa304c4310802 0x12c3414653905e) (w 0x294342c0050cef 0x1eec2c180048d2f 0x12c41f45838d2e 0x160e31885830d2f)))) (q (q (q (w 0x160c3cc86970e8d 0x1a940b281de8b07 0x199c3d9820d1002 0x1e1436084410b06) (w 0x59611d85a30d82 0x5942c1c2390b6d 0x147442c41658b52 0xf3430e872b0822)) (q (w 0x1c3c28283df0436 0x85c1d18461090a 0x206420146318472 0xf3430e86310822) (w 0x1c3c28284830436 0xe8c1798461090a 0x119c14f8239042e 0x9dc310469787be))) (q (q (w 0x100c0f2829f0d2e 0x131c38784830842 0x85c1d182f308c2 0x9de1ef84670472) (w 0x45c15e86630b91 0x5dc318872b0b1e 0xfec1ae827702de 0x8e410b83a305e6)) (q (w 0x16dc30283df08ce 0x73c3678534853f 0x12d414f81e30326 0x8e41fd835d08c2) (w 0x17620c9c5b7042e 0x183c21e862304c2 0x3b408085fd086e 0x181411c832902ce))))) (q (q (q (q (w 0x5bc33185c90b6e 0x1f92080c6d1022e 0x12d42d1816f0132 0x59e2db823908c2) (w 0x1b4404c849d0aa1 0x36c03f8564853f 0x12c002852d0192 0x59a179c2390196)) (q (w 0xca414f82f30202 0x7ec04c86d1022e 0x1e72080c5b703f2 0x121c00241038206) (w 0x7e6322853e82cf 0xcc214fc13902cd 0x15a0f5c17303d6 0x1c640b340578506))) (q (q (w 0x117424880ba82cf 0xbce1aa861708ca 0xd5609c86e30009 0xd021aec04b0f35) (w 0xdec31a434186b6 0x66416a841a8747 0x141c284846d0942 0x4341ff83e90dee)) (q (w 0x9cc017800d0286 0x12b43c081610ed2 0x145426784fd08c2 0xe542f8829d0a62) (w 0x66621a860e805f 0xa76194880d08b9 0xcb216ac3950a5d 0xbfe1f5870505fe)))) (q (q (q (w 0x121c3c3870df1 0x183a1f4c65b0b6a 0x15e441f43ff8866 0x2942fd80048867) (w 0x10d60238727019a 0x11862b180790b3d 0x2540de80190051 0xd6c19f4095862a)) (q (w 0x10fe207843e837b 0x1892241c58703f9 0x145c3f9448782a6 0x8640cb81fe8a0f) (w 0x86620e860e832f 0x192402786c50ccd 0x215c0c28280883b 0x12c06540fb81f6))) (q (q (w 0x1c020c2c20d0c72 0x82c00181850ede 0xa0403680048503 0x9c41df87e680db) (w 0x105c16a84430c16 0xf2c0c885330a2e 0x133c28283950512 0x1e3440643bf8652)) (q (w 0x524138845d0072 0x8c4227857b068a 0xf2c1ee83bf0c22 0x69c0d585c90512) (w 0x1b41078281000a 0x105c21484cf0a0a 0x61430785fd072a 0x64420e85330a2e))))))) (q (q (q (q (q (q (w 0x1a242f343bf8652 0x140388605077e 0x18421dfc41d0502 0xb8c1a2844d0892) (w 0xe415782610bb2 0xf740a880eb0222 0xf6c3cb83d70506 0x53426b8527077e)) (q (w 0x10742fe85c90c2e 0x140d381850742 0xca4036820f0502 0xa0400281ab0f32) (w 0x98c1d384a080db 0x17c409287830946 0xca4299847d0512 0x1b6036820c824b))) (q (q (w 0x5363a187170415 0xe942f382d70d15 0x215c2eb415180da 0x4c4036841d0b92) (w 0x3ac0a583b0830b 0x4c43a1820d0416 0x3aa0c2c551030a 0x4c43a181110db6)) (q (w 0xfbc0228184834f 0x4c43a1814d01d6 0x3ec0364185834e 0x4c420e85c9030a) (w 0x1adc2d140fb8536 0x12c14d80050476 0xf3c1658802830b 0x6ae19486050bce)))) (q (q (q (w 0x58c0d588470191 0x172414d8185022e 0x12c00280fb009e 0x19620b1c0450aa2) (w 0x1f0a0d5c68900e2 0x53430887110546 0xb2430585f310ae 0x179c0a8850d0596)) (q (w 0x1b4399860f0356 0xa6c0c2860502c6 0x1407d804f0b92 0xca402285510096) (w 0x53603c856481f7 0xf9a0a8c3290b11 0x78c09341638286 0x9d20d5c10b033a))) (q (q (w 0x19a430742758652 0xa6e170860e8503 0x183a151c4370c1d 0xe7430741a98352) (w 0xb8e31c860e85c3 0x94a1cec41f0c1d 0xca412642538652 0x6be20781ae849b)) (q (w 0x183a1c4c3290711 0x103c17342dd85ba 0xe9e194844885cf 0x11121d8c3290805) (w 0xca422343bf8652 0x6b60d6860e87af 0x192a127c329049d 0x103c1d043db8652))))) (q (q (q (q (w 0xf9e19484c88743 0x14321f7c329099d 0xca420944038652 0xcf6207833c8827) (w 0x2fa20ec72d0c1d 0xca429440bf8652 0xfce20783f2883f 0x183a1b3c32906cd)) (q (w 0xca429240ad815a 0x1be207806e886f 0x183a221c3290c45 0xca431644458e9e) (w 0x1126194866c888f 0x1e2a217c40f085d 0x103c17c444d881e 0x113e194853485f3))) (q (q (w 0x1dc21e3c329078d 0xca43b444a18652 0x7ce19481f28947 0x1f0224ac3290929) (w 0xca43ea44c98652 0x34e19480d2899f 0x12aa012c3290049 0xca430d44ab8652)) (q (w 0x1426194865689af 0x1372286c6d70c1d 0xca41fc44dd881e 0xbde20782f687f3) (w 0x1c720dbc40f036d 0xca41984525881e 0x14a619487ec8663 0x80a195c40f0655)))) (q (q (q (w 0xca427842038652 0x14b619486bc89e3 0x17021e7c329079d 0x103c291452f8652) (w 0x14c620787028a47 0x1bba10ec3290439 0xca40ed4533881e 0x14d6194855683b7)) (q (w 0x11722abc3290d31 0xca4411445d8652 0xd4619483508ac7 0x7aa145c3290515) (w 0xca40e041eb8652 0xc4619483108383 0x9c215cc3290571 0xca42ea42718652))) (q (q (w 0x9de19482768b13 0xd2e20783290695 0xba20a0c1410c1d 0xca417942e98652) (w 0xbe194802e85e7 0xc2a194c329070d 0x3340648047014a 0x103e41985f2870f)) (q (w 0x12160c2c106fd 0x5942d2437f888a 0x1864135800482cb 0x79e0f3845c84d7) (w 0xd3c10f83c70401 0x2034198421f8136 0xf1e0ce83e6869f 0x11161f783950fc5)))))) (q (q (q (q (q (w 0x16ba2e0c63b0981 0xec22eac5b10886 0x20a42c843218642 0x10b21d8c5b10b5e) (w 0x6742b145d78a32 0xee633e83b88ac7 0xb0638384e90581 0x12ba061c0c30ee5)) (q (w 0x1a3c1ea45f18e12 0x17ee32680ca87ab 0x882080c10103f9 0x154426882510992) (w 0x18ec33984c10af6 0x16da110c3830616 0xc2c2bd84490a9e 0x5bc0c5809f0296))) (q (q (w 0xd6c1b180e501d2 0x153e27e83ee8297 0xdc41fa814b0811 0x209c217414b87ea) (w 0x183e0c5840886e3 0x10ba30bc1490af5 0x62c3df442f846a 0xdb430b461b829e)) (q (w 0x1d4c1fa84550c36 0x3642d6436d87ea 0x10942fe461b8ad6 0x109411446218b6e) (w 0x7cc0ba84c903c6 0x12b4307852d0aa2 0x18142fe858d098e 0x4ec22087590b1e)))) (q (q (q (w 0x8ec1fa80b906da 0x7cc21783fe83e7 0xed42a783a883e7 0xe4c2fe87d1080a) (w 0x27c2c784f90502 0x8ec0f987350306 0x10bc07280e9038a 0x103c2bd409f87ea)) (q (w 0x140432f842c83e7 0x79424b84770a32 0x26c2f3422983c6 0x8842ec42818af6) (w 0xdb422542218332 0xed63df816f0476 0x18fa207c6450d99 0x942a8442f8e76))) (q (q (w 0x1d642c7836d0c1e 0x1154328840f07ea 0xdb61fa83b5041e 0x8ec09d82210be5) (w 0x62c0b78299068a 0x114418083730812 0x27c22a814b06da 0xdc41fa83b5041e)) (q (w 0x7940b9824c813f 0x67c1038123041e 0x4ee08b8191032a 0x78c0f282db0245) (w 0x16dc09d81cd0836 0x1ef41d6812104c6 0x12d4263839501ea 0x1c5428b847d0b1a))))) (q (q (q (q (w 0x17f409dc3ef0a0a 0x7320a5c2430c0a 0x13ca007c1cf001e 0x37c1b2418b87d2) (w 0x3542bd42218aca 0x1d540e642638aa2 0x1b941018247022e 0x202c25987150902)) (q (w 0x90c0b24299833a 0x1e42f885e682cb 0xd9610987f28487 0x17ca1b6c14d07cd) (w 0xc3c38343718ffe 0xdce3178004861f 0x121dac5c10499 0x32c05782050206))) (q (q (w 0x8fe3c6823e8207 0xf9c2f381910d59 0x1e841fac5f10b46 0x1e642ec823f101a) (w 0x203436c83f4881f 0x1e64207823f0bb2 0x3ec08180cd00ee 0x1112081c58f0876)) (q (w 0xecc2d9423f87be 0x159412185a287bf 0xa3419e416582ca 0x45c24a424384b6) (w 0x108c0d5833884b7 0x1c141c5428d842e 0x8ac3f0433d86b6 0xfd604680c48457)))) (q (q (q (w 0x16020dcc1b9035d 0xdb42cf440f811a 0x1bda1b6c23d0766 0x13260a1817702e6) (w 0x766339834903b1 0x8f431d84c10ce9 0x19543e8815e8a9f 0x15ea2e0c17707de)) (q (w 0x1c7c23485b70e8e 0x1854406864f0c22 0x13041d985c10072 0xf423644698c76) (w 0x11a430545c1807e 0x2f605e81c288d3 0x3342c186330b51 0x16a43d480048387))) (q (q (w 0x70e0e1808b0b06 0x2307c6670b05 0x1fe41578415005a 0x8e414483950f7a) (w 0xb5c2bf82610476 0x139426a85050a2e 0x15fc144884909ce 0x183c00380990c0a)) (q (w 0x2cc1d283a10f2e 0x62bf82ab0b06 0x138c19b82890c09 0xb5c000837d09b2) (w 0xe941d087970132 0x15fc15585830166 0xa8c2c180b30bce 0x10ec16940018b52)))))))) (q (q (q (q (q (q (q (w 0x6000860f0116 0x2bc00086850b09 0x70c0968583047a 0x4b60c285828003) (w 0x40e186a50b05 0x70c2c1812d0226 0x7543d341138b52 0x160c0e1811303ae)) (q (w 0x63cc85a90002 0x42c641138e0e 0x2f605e8114825b 0x45607581a50f29) (w 0xf9a0c2c0010c75 0x440541a58002 0x75600081e68387 0xcfc12182df04b9))) (q (q (w 0x433941d786be 0x8e600083f883cf 0x5720afc00102bd 0x40b0415d8002) (w 0x8ee000825282c3 0x93211ec00104a1 0x40e742438002 0x74600081d0839f)) (q (w 0x732126c001049d 0x40e941cd8002 0x93e00084c483a7 0xdda128c0010d41) (w 0x438a42538002 0xb4e00083ee855f 0x2fa16fc0010805 0x422140bf8002)))) (q (q (q (w 0xdde000844686bf 0x12821f3c0010895 0x425143ef8002 0x100e000846487f3) (w 0x135a069c00101a5 0x428444158002 0xcc600083308887 0xf3a223c0010ff9)) (q (w 0x429743cf8002 0x76e00081da8897 0x1172232c0010a69 0x4148445d8002) (w 0x77600081dc8523 0xc420f5c00103d5 0x41d943118002 0xae600082b88767))) (q (q (w 0x1622138c00104e1 0x41a544a18002 0xb0e00082c28697 0xbca174c00105d1) (w 0x419442f38002 0xbe000802e8653 0xa72092c0010249 0x413a429d8002)) (q (w 0x546000815084eb 0x4ea1a7c001069d 0x411f413b8002 0xc3e000830e847f) (w 0x17c21e3c001078d 0x414c44a38002 0xb0600082c08533 0x1aaa222c0010889))))) (q (q (q (q (w 0x42ea44c58002 0xed600083b489ab 0xf7a007c001001d 0x40ec43df8002) (w 0x6000846883b3 0x1bd409684b503a1 0x412234c59f0b1e 0x6042a840e581ca)) (q (w 0x137c089410587ce 0x1366363858e89af 0xee0ba803b02b9 0x138e3c084fd05a5) (w 0x7fa272c20f08b9 0x8a2273c1fd0062 0xe5410984fd0a2e 0xf9c16982af0662))) (q (q (w 0xdca284c6010862 0x91c0fe41398272 0x4b424084850f92 0x1112297c19d055e) (w 0x394363402f805e 0xbcc1f340e5826e 0x3b41af42f3844e 0x15fe427859e8a6b)) (q (w 0x160e32d86190009 0x161608c811f0d61 0x125408c811f0b0d 0x7fe096848503fe) (w 0x74a22dc45b03a1 0x1f74071449581da 0x1d619380748b0f 0x1d42c4c043029d)))) (q (q (q (w 0x1d604680c9002a 0x1d404983270b11 0x2340668015011a 0xe3403780c8802b) (w 0xf52037c08d062a 0xc8c19284a90552 0x14fa03ac4f3071e 0x13cc00f806f064a)) (q (w 0x152a049c0150086 0x15142a3854d0276 0x24c21e80db0b46 0x163c2b2806f00ea) (w 0x12c00f804d09e6 0x33421c80150086 0x560028199011a 0x1d2c0a5401f8cd6))) (q (q (w 0x163c2b084390742 0x7c04c8203022e 0x2143dc861b0bb6 0x88418580470e16) (w 0x1064267401f8332 0x21400f80cc80df 0x133c2ed401f8442 0x7c2b982150332)) (q (w 0x214064861b0132 0x16d400a401f8442 0x3442bd4015803e 0x15941c8838f06d6) (w 0x5600a801f8b96 0xf1a03ac1930c21 0x163a042c4cf048e 0x160c18540938312)))))) (q (q (q (q (q (w 0x62a09dc01f002a 0x5400f813b0c8e 0x7e29b80c8802b 0x77408c81c703f9) (w 0x91c29485c108ea 0x12b412581e503c6 0x3643f485768277 0x52e1c1847f0702)) (q (w 0x2e005800d06bd 0xc60188033088d 0x163a019c1830b1d 0x85c0ea41118222) (w 0x62625785e68307 0x164c2cb80bf0b35 0x62e0d3858e817f 0x7420c9c80d0349))) (q (q (w 0x128c2e141a781da 0x2fc157807909b6 0x6ae12281aa817f 0x8f20c4c4db0311) (w 0x2ac11542a986ca 0x14542bf85328157 0x1304146422b8386 0xa360e184b3030a)) (q (w 0x3a18ac2cf0aa1 0x1fec0af400f8936 0xfac1b7432382c2 0x8f40b480ea864b) (w 0xc941078233046a 0x16b440b85b082d3 0x184410b86e48467 0x85c22e42358b46)))) (q (q (q (w 0xaf617582bc864f 0x7a423b831f06a1 0xa8428d42bb8576 0x149c10b846707ae) (w 0x87423b42a1830a 0x1d4305421d8a36 0xbae18885dc80eb 0xc462ee87cf1091)) (q (w 0x10f4076881f0bb1 0x58c1df431f83be 0x10b20b1c1270822 0x11dc285851d05e2) (w 0xabc28b82110426 0x4740a183cc85e3 0x43408384e2823b 0xe5422e833105e2))) (q (q (w 0x15d439b855e8287 0xcf619e855486a3 0x12e21a8c3510bd5 0x9ee1f5863f04f6) (w 0xf0a181c3030b1d 0xdf42f3436587ee 0x1d941d3436b8bfa 0x5fc11d436f866a)) (q (w 0x474114417f83ca 0x181a08ec3950286 0x18742ff423b851a 0x47608e85088703) (w 0xba0a5c14b0bd9 0x994091438d847e 0xedc0cf8195071a 0x3d41d881d309aa))))) (q (q (q (q (w 0x12042d885910b5e 0x169a132c2af08fa 0x135c2d785ab06fa 0xe3613f86a286fb) (w 0xefe02084710915 0xf0e03e847b1049 0x1b1a1e3c11f0405 0xf36027862f0d92)) (q (w 0x1214fc29f0f41 0x1b742c743d58f0e 0x10461cb841a87ef 0xc261bc83090ab1) (w 0x16dc30884130bcd 0x104e0b7880e86f3 0x163a098c1310b1d 0x12c2c740ff81fe))) (q (q (w 0x1460a980508097 0x163a0b5c16b0b1d 0x54c09a4187830e 0x116022858e826b) (w 0x163a027c04f0b1d 0x16c2c740498092 0x10b63a4858e80b7 0x163a233c7870b1d)) (q (w 0x742c744718eb2 0x11ee3cb858e803b 0x163a23fc6270b1d 0x19842c744818cca) (w 0x126e353858e8917 0x163a257c7b90b1d 0x54c3f744b38f9a 0x4ce0a981328973)))) (q (q (q (w 0x143226bc1530d51 0x12742c744db82a6 0x138e324858e893b 0x2d2284c1530ea1) (w 0x54c0c740b582a6 0x142e3b3858e831f 0xae2232c15308c9 0x1d342c742b982a6)) (q (w 0x14562df858e8a1b 0x163a28dc53b0b1d 0xd742c741418282 0x1b6036858e86bb) (w 0x163a07dc0fb0b1d 0x9ac2c742998532 0x14763a2858e84d7 0x163a0a9c15308d1))) (q (q (w 0x1e142c740e581ca 0x14ce33b858e88d3 0x163a09cc1390b1d 0xf542c743cd879a) (w 0xdce1b9858e87ab 0x1dd229dc0150bb1 0x35a00cc0590032 0x2641e3405987aa)) (q (w 0x1dc03d80c908f2 0xf1e00a851e81af 0xb82069c7a101a5 0x332170c393104a) (w 0x4e4366451f8936 0x122416780408a7f 0x74c0ee8009005a 0x5bc28f83728083))))))) (q (q (q (q (q (q (w 0xb3e29f804f0662 0x37c1b987190ac9 0xb3e2f982cf029e 0x12b425a81f70081) (w 0x4b42a7846307f2 0x182c15581770766 0x11c1aa85648083 0x1040a7861701be)) (q (w 0x17cc2fe82cf0fa2 0x10630a81c50b6e 0x206a0fbc27b0859 0x159428a84670772) (w 0xc0c3b642ab81be 0x17cc0fb85c907d6 0x1c8c1d442cf8082 0xc0e2fe82af08fa))) (q (q (w 0xc0a1aac20f07cd 0x4cc1c981c50fa2 0xada020c041059e 0xdc213dc04704f6) (w 0x182c304810502ce 0x11b2167c611042e 0x774002811f000e 0x544371829102b6)) (q (w 0x17f409c804701ea 0x53c06c857b0c26 0x12d416182cf0a76 0x4b410b84c1095a) (w 0x17cc3058611030a 0x12aa09cc0410b6e 0x2640fd80c70072 0x3e418540c783fe)))) (q (q (q (w 0x7ee193861081f3 0x18441e2828d0d7d 0x1042db85f30556 0x5e4166858683ff) (w 0xf52166c43103ce 0xd141b880dd015a 0x17cc1e2828d0542 0x17cc18c831b0c22)) (q (w 0x154402286c2815b 0x94c166857b0bce 0x78c05680dd8806 0x7fc0fd86cd03ca) (w 0x18442db85f30556 0xeac2e440ad8082 0x1dc35888350022 0x74c273809900be))) (q (q (w 0x1fc41cd819d099e 0x5c424c849309fe 0x14b40f281e303ba 0x130410b845d0862) (w 0x121425a84ad030a 0x46157847d025a 0x1dc03e8173018d 0x12d40e883b5039a)) (q (w 0x1c00240c7825a 0xe408f86e3077e 0x92c09d846307f2 0x384148857b018e) (w 0xb0c008853b01b2 0x4b426084b5090a 0x85c05687d1030a 0x16dc2f986110bfa))))) (q (q (q (q (w 0x714020813907f6 0x1cdc17f4011878a 0xdba020c7d309a6 0xbd41ba40ad84b6) (w 0xe441c786f109f6 0x13c37683728273 0xe3c04982fc83f7 0xd4406d854a83ff)) (q (w 0x13c4203857a84b7 0x1b32150c1850982 0x185a155c2a10c9e 0x4415582cd880e) (w 0x145414e42ab8b6e 0x85c30581c5020a 0x19c24d8004820b 0x6042a884af093a))) (q (q (w 0x294131406782de 0xf5403f84af0192 0x41403384210d9a 0x19e0c284c10c16) (w 0x74c34a819d0735 0x1264236807d001a 0x47c29d81dd0522 0x56c38f815102be)) (q (w 0x85c03387d102ee 0x12d423e82ab0c22 0x4b415784c1095a 0x16dc1e281c5030a) (w 0x1bca006c60b0bfa 0x133c14e82190c8a 0xcf41408215017a 0x1040fb86170af6)))) (q (q (q (w 0x441e281c51022 0x19e00683fb0b6e 0xa043e180ad0bcd 0x149c274873703f2) (w 0x7140c28113053a 0x1cdc13140a5842e 0x104c21086cd0a2a 0x294056c1850982)) (q (w 0x16dc00880670c22 0x10bc0994067801a 0x104c21840a58bfa 0x17242138262820b) (w 0x1b3409d873703f2 0x41429d80c70522 0x11f40528611042e 0x4b415784b5090a))) (q (q (w 0x16dc0e280670fa2 0x36008800d0bfa 0x4fc09480610949 0x7340e8802d0012) (w 0x3d423186290ed6 0x84407787f28023 0x16bc0ce82130ed6 0x460bb81510022)) (q (w 0xa440e9800908d9 0x1fcc23a80f508c6 0x78c27381fd0232 0x5dc008824703ca) (w 0x1272004c19d0a76 0x38423385430c9a 0x462d6834d0c36 0x138c016c0990531)))))) (q (q (q (q (q (w 0x1fc2404061809e 0x127406480cb09e6 0x13dc16c841080cf 0x29623b847508da) (w 0x3a077c07d0bb1 0x1dac1098211020e 0x4b425a845d0662 0x6ac154400f833a)) (q (w 0xa3400781e503c6 0xabc26084850a2e 0x16dc0ce841f025a 0x41e00683a5078a) (w 0x53c022802d0939 0x4a60838011005b 0x1dc25d84690c99 0xc3c009809c8277))) (q (q (w 0x13d409d808503a6 0x179c16b8825072e 0x14ec1d283c50f56 0xabc28b812d096a) (w 0x26424e4013833a 0x4c30b8263046a 0x340e2812d090a 0x4e2db8129020e)) (q (w 0x4ac25787eb0939 0x4a623383b8820f 0x6ae18585150441 0x7de26e87310721) (w 0xa362be80d50aa5 0x141a14cc55d0ae1 0xabc0f281e30426 0x182c1d9871f0f46)))) (q (q (q (w 0xe941e285b7033a 0x14a2154c013001a 0x113c101824902b2 0x1ec3b580c90132) (w 0x4b40d284b500ee 0x106a0acc19d0a76 0x3cc1cb847905b2 0x38c23a81d30932)) (q (w 0x139c04c81190976 0x121428b844f03fa 0x91c0f281e3096a 0x6740ac812d055e) (w 0xf14154853b0b6e 0x7f6009800d074a 0x7940f181710fe5 0x5a42bd84f10eb6))) (q (q (w 0x13041d283c50882 0x6741578517083e 0x10e4077858482d3 0x78c0aa81d300be) (w 0xce4211861d02e6 0x17cc0b48611046a 0x4b426084b5090a 0x7142db819d083e)) (q (w 0x17e0fe8013001a 0x16dc08281f70c21 0x74a02fc1fd00be 0x28a077c07d01e6) (w 0x3bc239848f0292 0x1744107844f09ce 0xb8420b82d90852 0x12d424285170836))))) (q (q (q (q (w 0x67429d812d055e 0x16dc00981330726 0x41600681fd00be 0x78c27381190149) (w 0x56410b861d03ca 0x121428b80ef0c22 0xf1409682af096a 0x16dc082819d0a76)) (q (w 0x17c009800d074a 0x4c1ff800c8027 0xc6c18c8804801b 0x94c218845d0a4e) (w 0x1112009c217030a 0x143408b82b707fa 0x11f40e284c3009e 0x16c41cf85af055e))) (q (q (w 0x39202fc00d0b66 0x80c04c848b0046 0x13c2868117056e 0x17c30a800d038a) (w 0x11f408e85f880bf 0xabc28b81c30a56 0x264054806e814b 0x136403b849480df)) (q (w 0x2a6006804f0916 0x32c04c80770109 0x190402f40e5819a 0x46611187c4820b) (w 0xf9c0f1817b093d 0x1abc01a811908ba 0x5fc08285b9047e 0x16bc1cf85b10b66)))) (q (q (q (w 0x70c29581850982 0x1bc054411d801a 0x4740ce812d096a 0x1c342a540a9820a) (w 0x3403a41498bfe 0x8ec3b1814882ab 0x674054806f093a 0x3408282af0a2e)) (q (w 0xf32054c60b023a 0xd5422c4105801a 0xc43af83450802 0xbb416d8429024a) (w 0x44c274841b082e 0xf8c1ee82af0a2e 0x14ac14483cb07c2 0xaf419b411d8386))) (q (q (w 0x127c23b80310ebe 0xf2c1f1811d032a 0x4142d388450512 0x70c295811309d2) (w 0x16ac2d8839f0b5e 0x13042d9817f0152 0xf9a08ec00d030a 0x4642a181258302)) (q (w 0xa0c01a85a70092 0x16e411f86af05aa 0x16cc2d5817f023a 0x13042d7839f0b62) (w 0x340e1852b030a 0x3430240498152 0x5fc24b85d68153 0x145c1ca81850982)))))))))) (q (q (q (q (q (q (w 0x84c108819d055e 0x121408084ce8233 0x4060ce800d025a 0x110405485fd0232) (w 0x29430041198092 0x12400684410232 0x1842db404982aa 0x1fe40e584d480c3)) (q (w 0x16ac1be85a704c2 0x29600685af0b62 0x1142ca82cb0c05 0x67408cc52301ca) (w 0x19041158061014a 0x341578517038a 0x12429d801500be 0x207413b872480bf))) (q (q (w 0x182c3e4824b03c6 0x1bc24e80c900ee 0x16dc082812d096a 0x17e006804900be) (w 0x41402f81190455 0x5429d85b7033a 0xabc28b81c50092 0x67c2eb4049801a)) (q (w 0x2c02fc123092e 0x78c191815b027e 0xf7c07a83b70d36 0xe7c1d885b10b66) (w 0x61426081c50b5e 0x145c23e812d095a 0x186024800d055e 0x3d421282450ed5)))) (q (q (q (w 0x1a4a037c19d109a 0x3cc1ee809d1042 0x5fc0ad832101c6 0x17e433c81770766) (w 0x83c108821300de 0x2a40908563109a 0x13040e28061033a 0x12d425681850a1e)) (q (w 0x1862208049025a 0x48c20d81b106ed 0x1f403d815b060e 0x99407a8695076e) (w 0xe7c1d885b10b66 0x4b425681c50b5e 0x34157851708fa 0x2430040a58092))) (q (q (w 0x12d425681850982 0xabc28b812d090a 0x2942208049001a 0x14ba004c0610a76) (w 0x46609085630d9e 0x18429d80a50012 0xacc2d340098092 0x97c14182ad0072)) (q (w 0x3d434a86af0646 0xe7c2d885b30b72 0x11f409684ad0b5e 0x340e1852b055e) (w 0xe02030c0090092 0x2a40ce812100de 0x12d4024800900c2 0x15ea004c12d095a))))) (q (q (q (q (w 0x40436682150252 0x16dc007c3a5001e 0x3e427940498012 0xf0a030c0450902) (w 0x212401a807b0792 0x44c2748203010a 0xabc28b853b104a 0x12ec00f8192806b)) (q (w 0x7142f380350132 0x184320801f833a 0xe942db80e50096 0x260aa80490012) (w 0x4b4256817706c1 0x18142b180990c16 0x262db800d0012 0x30417d807305cd))) (q (q (w 0x10aa01ac3631072 0x69c26c404985de 0x41430a407380ee 0x18140bb862080f7) (w 0x1ec006812d095a 0x2600483ff0c16 0x3403080730199 0xc6c18c821c80e7)) (q (w 0x3cc0e8407b89a2 0x2963278008810b 0x16dc052880d0541 0x1842052c009038a) (w 0x2940aa40a9842e 0x101c3208106814b 0x3542bb40c18c9e 0x36c2b340f38a9a)))) (q (q (q (w 0x4a414640f98aa6 0x41e20380f2820b 0x2605282cd0011 0x1d203ec07d0109) (w 0xb92004c00d0012 0x50a00cc40b0032 0x18142fe83950452 0x11041fd81010426)) (q (w 0x145c0e1852b08fa 0x2400685b7055e 0x16dc016800f801e 0x3e00785b6805b) (w 0x209400f8395020d 0x145c02580450bce 0x190429d82af01ca 0x342db802d001e))) (q (q (w 0x71409b850c801f 0x241ff809f001a 0x17940948564803f 0x17cc2fe85c904c2) (w 0x17641ff811309be 0xb6007801f0332 0x130416185150ed9 0x17242bd8185042a)) (q (w 0x7c2db802d0be6 0x4ec186402d801e 0x104c22440758fa6 0x172413080750af6) (w 0x44c26f85b70bfa 0xffc00f81990bb2 0x304004802d001e 0x11c00c400f805a)))))) (q (w 0x7e2e084c48033 0xfc0da82110905 0xa442e485c10516 0x1f441f485d90032) (w 0x5c40b785fd038a 0xb60ba855102e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8855473096556791848992),(4,16107651127),(5,517972787932028935),(6,15772106807),(7,139100703612974),(8,1008908575005065249),(9,2535541388632731717170229863112736),(10,1761313),(12,8892366589103936241809),(14,96768432947246),(15,963208628411365806957362724882),(18,30789479956497),(21,8301827559072893902988),(22,427446165326165589950712759955441423040527),(23,307043890308155370335036063782),(24,58830448975883),(25,132503030833198),(26,626463856463079546645904564339),(29,1360130521329647633),(32,1139543212648308893),(34,9731956782),(36,1675403390463189044),(37,9597673518),(39,13892706350),(40,927820697673187375),(41,918820095622496392),(42,8892091831589153112200),(43,12766061198457352970266),(44,5756041755714323333153),(45,8486322022506594091054),(47,4125806660891980966550614464600133954858975238),(48,123154899255329),(51,123155637452833),(52,103366643605651),(54,1035930730042179630),(55,767614102499549753682281553967),(57,93700015999179103626706977),(61,517249969219720247079276062945250390736936),(62,11437373169657520185351),(68,10402971738),(71,7896026203352466604166),(73,132503030603822),(74,4381532852081048213366829793575056),(75,927827290380279867),(78,1824007880823758854),(79,139104395567159),(80,2139948428184489377798),(84,16911933499),(85,102816485187731),(86,72846082229596969779970081),(88,128657558978707),(90,8634062628076712517679),(93,5760432135305116262818064030212122),(94,9335137998015014060238),(95,569518312129322200471960215577),(97,995414828553298071),(98,84672462856327),(99,255041944443239986826947452966),(105,594278926599015242028397895772),(107,1002766191648471154700264333318),(110,309514329519363421423553282080),(113,222104838832168),(119,11437373169107428827143),(120,31131758528153741401669642),(121,1053928084376207393),(123,1139534413333717165),(124,1134990678645768225),(125,12550529070),(127,100616522227758),(128,837732756636524599),(129,1040449174217056302),(130,9297848143065760776225),(132,108816532138533191454097478),(136,1058448728111824942),(137,428),(138,9334894775044209459368),(140,4243233054552609906721),(146,62126433763345),(147,6368939076971017257972522568499240),(149,85772108693537),(150,432),(152,129205167022126),(153,9335137998015013797935),(154,128654404575279),(156,76171219024837537380819100),(160,8670811972445196402734),(162,139104396075177),(165,128657893703713),(166,83568722632727),(167,15033565217),(168,1441214007192518703),(169,72544035498868365467181078),(174,1360113478899417102),(175,1360113478899384334),(176,1360112928808026126),(177,284378441922686214143768367949206506389699641397854248),(178,623987672972300109040642089007),(179,14698094737),(181,96768164479022),(182,856730678146176996341057290266),(193,562982392705581081),(194,413),(195,132503030800430),(196,15533140358010034118678),(197,1058448727105191982),(199,131953543487535),(203,11585073224685896048666),(204,1761394),(208,16107815056),(209,34456525915544702910005271),(210,30790016974870),(212,102816485367922),(213,123155771670561),(214,102816350888050),(215,819754100241612915),(218,213308745850927),(219,6936818046562150465651),(220,9335043393282626437235),(222,1139534415481421978),(223,927827292729384988),(224,481918149437284378),(230,1396146674501828646),(231,1396146674501828630),(232,1396146674501730326),(234,32989040082969),(235,581898015048859899945064489075),(236,72543592885088743304986653),(237,65894057930196371574030368),(238,117276946601783268303298598),(243,53332488683552),(245,25841274978329),(247,1080977172750008378),(248,131956429406352),(249,123159933321309),(252,15101288601),(253,1695790),(255,132506251829294),(256,1414163272302936090),(268,16443531378),(269,11585118260682304167978),(271,940939013525403961419945697309),(272,123155772538913),(278,139100906021032),(281,7018293146508572174869041974296602),(284,517964540790104090),(286,175925887369248),(288,94909975052723711884099631),(289,175925887434800),(294,175925887434784),(295,68722698223645),(296,1441220603993653277),(297,563003285842886688),(298,1824008982483238941),(300,1135030815786868892),(301,8486150848334270832668),(305,10470162465),(307,127008023109647),(308,13892763783),(309,14429937710),(310,70730646931632093517693062),(312,34760565381073707878440974),(314,83016886444082),(317,9335137998015282405521),(318,8486430074260350001227),(320,119857236893723),(322,34759974995184208725999622),(332,981870490338148385),(333,120410953375858),(334,100065759166496),(335,1008926727417225305),(337,1499250),(343,420),(348,1080943079164600352),(349,7139717694814575302245931530059801),(352,34760196396652087224778758),(353,1441235450152321079),(358,16980385825),(361,424),(366,120410819158130),(367,481935743771099215),(369,102816350781554),(372,4612167936026800947247),(373,70730425570698803507068954),(376,7342539320412397334309219953238056),(377,563003281882980378),(379,70730241085243671794827379),(380,9335002864184515059827),(383,9335137998014410047640),(388,56829162284100301369451494536578220087),(389,123155772473377),(392,7018268385895135562577349572223002),(393,129207314800782),(394,9664602209),(399,886420685468344603951462367311),(402,9335137998015349358749),(404,3800466176182080249878),(405,76473450479738445626982515),(408,3758489632),(409,12765664863547799822362),(410,1558296054712582170),(414,9335137998015282553051),(416,1139534415481356442),(421,70730646931578211273465906),(423,100065759068192),(426,12683968544),(428,1058469622188712090),(430,1058448726903808046),(431,517972787932479526),(434,9298244509318107488398),(435,1441184319908610073),(436,1139539363686490315),(437,103371644061172647355605014),(438,594266230589977039943995088928),(440,138553499271261),(441,13892632622),(444,940939013525975979601892892701),(445,131951059410991),(447,846779544618713202),(451,1008920126051999777),(452,1585320401323098144),(454,9298244509317503590601),(462,134705409581170),(464,15436898419),(465,91282754466637057448337422),(467,1711436585126035516),(471,1139543212648358115),(473,62126165450784),(474,4026990640),(476,10537345158),(480,1085497266058690729),(483,819739804778512417),(487,486447589735653418),(490,10268852270),(491,1711436585662906428),(493,1441184870067208224),(498,1139531664017686696),(499,4026925088),(500,14429692049),(502,139104395952301),(503,517972787932512298),(505,1139543211641512051),(506,118207835938951),(507,13893189678),(511,1892466),(515,16980385949),(519,118211392782471),(521,16175079473),(522,1441251946517626912),(524,138550948626493),(526,986399381619105906),(527,3383355),(529,1441220604195176480),(530,91277847448039477437923375),(531,9298172442926432616593),(534,13893156910),(536,68723436552224),(537,12282208401),(538,13892821137),(539,2029358041783033077782),(543,126458199982195),(545,50583642456090),(546,517973337956999210),(547,58830449360938),(548,32438814507037),(549,66194370657973198062354454),(550,1139540460714754163),(557,6288116497256650051988519800659990),(558,4026990624),(559,12765845015779298992207),(560,8855256894083166822423),(561,463901001410535438),(562,1080943079433035808),(563,10268762158),(564,10067435566),(565,4868332964280395761704454691864623),(567,12282159238),(568,139104395567150),(571,224853617901608),(573,8670987648019868377134),(574,3449191),(575,1058448727910498350),(576,9799065646),(577,6368825186185023938097789209231366),(578,3547451),(579,1058470170803519535),(581,113809789468718),(582,3186971),(584,3514653),(587,220455571390504),(588,3187043),(589,96767157788718),(592,32342566095827116572925966),(593,517963990832963606),(595,15975555966604409176111),(596,121510599155912),(597,463901001343385614),(598,3547439),(599,10067517486),(600,15101190286),(601,846779545893888046),(602,3547447),(603,1135026963334570077),(604,8670987648569691291695),(606,1135020366264647741),(607,16980386007),(610,11142315338119445266446),(611,3547457),(612,4575283464424284102703),(613,79172152467503),(614,11806479189566281744401),(619,1053945129088532527),(620,1053944578527313966),(621,8633918484297777299503),(622,1139543211977056371),(623,3514711),(624,12987070831177367224352),(625,13892796462),(626,12684034080),(628,3514715),(629,1843293),(631,3514721),(632,1441184320109936669),(633,123155504037921),(636,1139543212648317098),(638,3481959),(641,981868287690743863),(642,3481963),(644,8633923006042299793455),(645,84672664100910),(646,1035941725963894830),(648,1135030266030686301),(649,139104060407989),(650,10268844078),(651,3449203),(653,1085458779393343534),(654,8633913992795328397358),(656,123709890977992),(658,6936818044912748806259),(662,1441231049622675488),(664,6899902032168378056819),(665,12282028078),(666,752164366870962246),(667,10268893318),(668,139104395993295),(669,704545),(679,131945422250016),(683,50031738830877),(689,4243233054552609906714),(700,12282110087),(704,113809789468807),(708,123154899984417),(709,113811735658631),(720,123709421101208),(736,1751943688910684175),(739,3506223),(744,1139544862318485692),(751,702640715096104976),(752,1135033560404377661),(765,10537255046),(774,1135039061318303868),(778,16107962574),(779,16979820577),(780,14429937811),(781,1008908581581832225),(782,68723436568618),(783,12550611091),(784,91282385720906767338438703),(789,8855419025868775497821),(794,11142315338119512449038),(795,98416626614406),(798,8486186851289478258712),(800,16980386011),(801,1139543212648317130),(802,15101141145),(806,10537361542),(807,16980385945),(808,139103322218696),(809,8486511163792654278743),(810,3481903),(812,120409074057386),(813,14429593735),(814,14698004614),(819,12550627462),(823,7018293144695921571928420030791706),(824,70730646945145091893354696),(829,1135035759427665981),(831,1253518),(832,127007485706375),(833,12282085511),(835,14430101639),(838,13892731023),(840,981897978128900186),(846,1859767),(847,131949046661206),(854,120409141239986),(859,12282183827),(860,14698340499),(861,14698340486),(864,1499287),(865,14698127502),(869,1499278),(870,10201014327),(873,8486322008206566809616),(874,120960977617083),(879,32438814482449),(883,132506990731465),(884,1499290),(885,13355827335),(894,132506990485703),(895,198465338834984),(902,563012079787966481),(905,123709421060248),(908,10268844167),(911,563012079788089376),(912,1612416766616059942),(915,13892796561),(916,1035947225669820618),(919,1135039612953886923),(922,139104396075184),(923,15100780697),(924,12282175630),(926,13892763793),(927,222104838873135),(928,120410617757883),(933,1058470171877425322),(939,12617998490),(941,53330273763357),(942,12013723782),(943,12765628834750780792858),(944,13893034119),(955,1035947225669755014),(956,846779544618819726),(958,927843787484307514),(959,1085496717980688557),(967,12282183833),(968,13825605729),(969,1261721),(975,123155503587415),(976,123159664853081),(977,62126433886240),(978,1053962173465305230),(981,15101288605),(982,1135020365459718241),(983,927827294809759772),(984,12282208403),(986,13825605745),(989,100615649910926),(995,132506654679185),(996,11437499272096421175318),(997,1139513522210095258),(1000,126456051392551),(1003,792726998207307791),(1005,9298212941231439978587),(1007,12617998493),(1019,129206173704365),(1027,9298172442926902378648),(1030,12215058489),(1031,16175079600),(1033,9664077871),(1044,108203104088588605979025455),(1045,128655343083563),(1048,113259361722383),(1051,16980074653),(1053,12282183814),(1055,12282208390),(1056,100614307323937),(1060,12765664862997775466522),(1061,121510666289355),(1062,481918149437308975),(1064,12766061192959392145434),(1065,13892796551),(1066,100065759387671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6642e080190b91 0x13c442681dd0336 0x1544016857b042a 0x5bc0ba84c500de) (w 0x71431087d10bfa 0x3c41586050b6e 0x12d425681850982 0x24006812d090a)) (q (w 0x18d413385c880df 0xfa42a881750076 0x1cfa01dc12d095a 0x3bc19887c901ae) (w 0x67409684b50bb2 0x38c04e85e680eb 0x1d436681e5006a 0x26401d85d901de))) (q (q (w 0x158c10782130422 0x18142db8101033a 0x4b425a800f1056 0x7a01ac06f001a) (w 0x21340da819b038e 0x78c09684ad07ce 0x1bc01a83fe803f 0x85408083fe806b)) (q (w 0x16dc03780350af6 0x1f4401684c4806b 0x12d425681c50c42 0x16dc004812d090a) (w 0xffa016c00d1056 0x16dc30b802d0232 0x3c00680350296 0x3c1668034801f)))) (q (q (q (w 0xb637f83ba801f 0x40201ac2570529 0xee00785b70152 0x68a037c10501f1) (w 0x7340e8822302e6 0x614260824d0662 0x1cba03ac12d096a 0xadc15a825f0e42)) (q (w 0x2760078610810b 0xd4c0cc807b0bb1 0x125c28c804907ae 0x145406e855102f2) (w 0x17cc16181e303ca 0x27410b84310846 0x149c260803b0c0a 0x1262db800d030a))) (q (q (w 0x7e42bd821f0bcd 0x3430285650e6e 0x12404e807b8306 0x4b424281850a4e) (w 0x1262db811309d2 0x7c225829f0b91 0x7042f981c90132 0x27410b84230c3a)) (q (w 0x48401d81990bb2 0x340c284c10c0a 0x176200fc0490b6e 0xdc42f383e90026) (w 0x85c29685f30482 0x614260801f013a 0x34007812d090a 0x1842009c0490b6e))))) (q (q (q (q (w 0x12140c2852700f6 0x3c08984e9025a 0x53a009c0130b6e 0x7e03986cd0a2a) (w 0x12629d80f5018d 0xabc23e80470109 0x16bc004800d001e 0xb7c03180a080f7)) (q (w 0x16ac1a383290466 0xf401f80390d86 0x150c03d85a70942 0x186c07a80e101b2) (w 0x442d785b90b5a 0x14ec007811309d2 0x46009800d0296 0x84100811700b5))) (q (q (w 0x334123809909b2 0x71403080730196 0x340968485096a 0x31a01ec0110026) (w 0x3d4124803f8496 0x16e29d85ff084a 0xc4223827d0145 0x152c1cc80d90032)) (q (w 0x12424c848d0bd6 0x92c0ba819b036a 0x187410d81c102de 0x48402d821705d2) (w 0x240a58011007a 0x4b424284ad0076 0x4c00a800d001e 0x660ff806e8023)))) (q (q (q (w 0x4400c80ad0b6d 0x66004800f0026 0x16c2128217007d 0xee29d80f50c0a) (w 0x17fc01ec41305d1 0x4b4256803b0bee 0x3400780090b6e 0x4600c80110026)) (q (w 0x98c06d87370ac9 0x12d400f81ff0aa2 0x660098009025a 0xe64018807d0905) (w 0x5c40b981c10932 0x86c08c81b50496 0x184441582e9042e 0x441d2814b0b6e))) (q (q (w 0x3c0968485096a 0x64009853b001a 0x184401e86048023 0x3c00c80110b6e) (w 0x332004c009001a 0x242d186c1009e 0x2415185a2801b 0x4600485a2801f)) (q (w 0x1442480990f75 0x176415a82830bce 0x13a41d084b9087a 0x1a0c00680110226) (w 0x17407840138022 0x16dc2fe8005023e 0x57c0ae81b3027e 0x11c1bd82b908ca)))))) (q (q (q (q (q (w 0x12b40098039009a 0x44151800d025a 0xa6442884868027 0x141d0853b0f62) (w 0x1cf413480c90132 0x13a41d084b90d82 0x4c008800d0226 0x15ea009c0110546)) (q (w 0x182c0bb84490bf6 0x57200cc00d0b6e 0xe4023837b1056 0x4b425680130032) (w 0x1d840084019801a 0x11c1d140198032 0x11bc066401f8072 0x11c41f80f28063))) (q (q (w 0x1b2c00840318062 0x3543d8856a8077 0x11c00f8543000a 0x4b425680310076) (w 0x3400980110032 0xe22009c0110ec2 0x13c41a4809b0176 0x13bc24882150eb6)) (q (w 0x15ec0c284c10226 0x6641d85e70c9a 0x442db83130be6 0x1a7425c401f8962) (w 0x16dc008800d0032 0x17d434e81328063 0x184201dc549099a 0xec29c8551099a)))) (q (q (q (w 0x16dc00f80470062 0x4c00681850982 0x204c31a401f8022 0x143dd8039008e) (w 0x64302832f0112 0xa8a018c12d095a 0x48415a828307de 0xe2a01dc5ed0bd6)) (q (w 0xadc21e877706d2 0x4c01d8365056a 0x4400f85b70062 0x5d40ae4031801a) (w 0x11c01dc82b0aa2 0x4b425680310072 0x443b0800d003e 0x140438386801b))) (q (q (w 0x20fc09c401f8ec2 0x4c3b0801f0a72 0xc6004800d0b46 0xe3c394838d0951) (w 0xc400f83910a72 0x4c00680150b46 0x36008843b0012 0xf9a009c64d0f1d)) (q (w 0x342e4401f8826 0xc62f9860b058e 0x7ba01ec71903e1 0x1b7c2bd403f801a) (w 0x154438686108093 0xfe018803f0c82 0xfc02dc6c1095d 0x10f4008403f8022))))) (q (q (q (q (w 0x186006877c80bb 0x12bc031c00d0f69 0x1dc1b585c880df 0x137c02e85d900de) (w 0xfe006803f0226 0x182a02ec5330009 0x25c092403f807e 0x3a037c00d0a8a)) (q (w 0x10cc2bd400f807e 0x443d185b7042a 0x183201fc60b001e 0x3c38f800d080e) (w 0xb2c03740738062 0x18410a80730a7a 0xfc305800f0f46 0xfe21d8010801f))) (q (q (w 0x16c2d1400f801e 0x59c3a5405b8012 0x1ce401c815d022e 0x1435c829280c3) (w 0x5400685a1090e 0x184004800f0b46 0x341d082d30caa 0x5dc00485a30af2)) (q (w 0x168c151805b0062 0x11bc253400f8012 0x15e409685b70c0a 0x16c0bb80090b46) (w 0x168c21d8063001e 0x15e4002400f8012 0x3e007860a8063 0x16e1ca82c50211)))) (q (q (q (w 0x10c421181710575 0x5ac07f865c80c3 0x18e00780450126 0x18c2f980190b6d) (w 0x24c0b5801101fe 0x17ca031c00f008a 0x18c037c00d0f22 0x18440f5806080c7)) (q (w 0x1862db85c90aca 0x13042e384ef02ce 0xe840078133030a 0x18c2f9806f001a) (w 0xa1c26483da80e7 0x7ac1b383d105e2 0x18144158395088a 0x16dc2e485fd0aca))) (q (q (w 0x130400783fb0882 0x341698505030a 0x13bc0b3806102ce 0x340c284c10b8e) (w 0x34418803a80c3 0x12b42f980610077 0x1860318073025a 0x442db85790031)) (q (w 0xfc03085f300de 0x1eac20c801e8033 0x176200fc00f0c82 0x15ec1998379097e) (w 0x10cc2db85e70502 0x44c293848509d2 0x7c1a28185025a 0x641c780090b46))))))) (q (q (q (q (q (q (w 0x181429a851c803f 0x17f4007833d08e2 0xc7c15f8162807f 0x49c0028191010e) (w 0x3c1fd83c50a66 0x107c293800d0b92 0x13f409684850b6e 0x16c302406185a6)) (q (w 0x140401f861100c2 0x17f423b85d904c2 0x5e40f081e9087a 0x10ec27e816f02fa) (w 0xfec16986df08ba 0x7c2a8800d0b92 0x1eac2bd82150aca 0x6400781f90022))) (q (q (w 0x5d4024403f8b6e 0x16dc2a8803f0f56 0x17201fc019003e 0xb1412a405b8f62) (w 0x1f5c071860504e2 0x4f40b7810b017a 0x1b7c2788379022e 0x121427481970aae)) (q (w 0xa042bd84c10a4e 0x16c0c2812d0226 0x3c00883a10bfa 0x179c00685c90b6e) (w 0x10ec00f8551007e 0x10401d400d8022 0x4b421884ad0c22 0x5d42db8019001e)))) (q (q (q (w 0x124006801f0aa2 0x342db855102ea 0x16c2d1400d803e 0x14cc35d40198012) (w 0xee00c81aa803f 0xa403281ed0121 0xcc0c380b701d6 0x20c3c78645101e)) (q (w 0x7c01d81ff0256 0x168c00785330032 0x13ca007c009001a 0x162400940198062) (w 0x168c3d880190e72 0x1542009c009001a 0x1cdc2b280db0062 0x342d187b10026))) (q (q (w 0x21042f940138012 0x242d1830b0af2 0xde2004c013001a 0x13a4242856503f2) (w 0x171c09680d10a4e 0x16dc30b857b083e 0x3400780130012 0x7d4004c0110546)) (q (w 0x3e16385f2801b 0x22008c1a90011 0x4c40044013825e 0xa61718008803f) (w 0x22018c0b30011 0x2bc0044033814e 0xfe10380088077 0x22020c20b0011))))) (q (q (q (q (w 0x8c400440498412 0x186106800880b7 0x22031c1ad0011 0x8140044065845e) (w 0x1ce30f800880df 0x2203dc6670011 0x1d5c004407d883a 0x21623d80088107)) (q (w 0x22043c47f0011 0x1f2c00440898c32 0x24e25980088123 0x2204bc7df0011) (w 0x136c004409b89ae 0x2860db8008813b 0x22051c5250011 0x142400440a58daa))) (q (q (w 0x2a60888008814f 0x22056c0b50011 0x1d04004406980d2 0x2ce1168008815f) (w 0x2205ac7790011 0x1dfc00440b78a62 0x30635680088177 0x22063c0f70011)) (q (w 0xd7400440d18282 0x1b6036800881ab 0x2206bc0fb0011 0x196400440d9906e) (w 0x3761bf800881b7 0x22070c26b0011 0x2ac00440e38206 0x3960c580088157)))) (q (q (q (w 0x1d2004c1150011 0x7640df400d801a 0x3ac032809280eb 0x24e070843e80cb) (w 0x9b2077c3490471 0x384027842d0dd6 0x34402580e481e3 0x32c058848081a3)) (q (w 0x24c01880d109c6 0x1fdc42584568163 0x441ce80eb07e2 0x17f2008c0b3007e) (w 0xb4c18284fd075a 0x179c30882530886 0x3b400885110be6 0x1402580870152))) (q (q (w 0x740fd80850726 0x34404c80330076 0x24c07085d9003e 0xa9c22a40118162) (w 0x3841fb8671052e 0xfda00ec04f0f4a 0x13a42f3861100ae 0x1bc00e80990226)) (q (w 0x13c13680230916 0x44286842d01c2 0x12200ec5f30162 0x203413a819109ca) (w 0x7e025850b019e 0xf7430581870811 0x179c2e483cf058e 0x1404880650c0a)))))) (q (q (q (q (q (w 0x2c4049801f0052 0x1b408b8011003a 0xd243af40238b46 0x18142e4857b0053) (w 0x8c04c80330bce 0x74058811309d2 0x33a008c5f30022 0x83c06b82c30a6e)) (q (w 0x1304049801f01ba 0x1e840f3401f830a 0x1ec3c885110e32 0x442d1801f0066) (w 0x17cc070801d0162 0x76233807a8023 0x4200fc0d90355 0x3541b9402380ce))) (q (q (w 0x146c069403f81e2 0x38403d84670042 0x11406680330a22 0x16402280cd007e) (w 0x2c401180330076 0x462f98011003e 0x20ec045804b019d 0x16ec014856e803f)) (q (w 0x15b2010c5d30b9a 0x172011c5bd01de 0x4400f803f8076 0x156c38c85468023) (w 0xb7419f40458592 0x21542ec404f86ae 0x1cc24080ca80af 0x124107824c80b3)))) (q (q (q (w 0x15c2d181cf0322 0x131c25a8059101a 0xf52024c0e1025a 0x5bc20a405780e6) (w 0x4b426384690936 0x12401d801d000a 0x12606b80ca803b 0x4409585a100a5)) (q (w 0x11a400b804b0066 0x12400e803b000a 0x1562008c0e100ae 0x1f6a00bc4bd03aa) (w 0x7611c88490512 0x17a42b8850304a1 0x13a400b801d0093 0x5e09684c70226))) (q (q (w 0x110c13782850b75 0xd143288333066a 0x4200ec11309d2 0x46008803f003e) (w 0xcca00fc521067d 0x38a01fc5e70a22 0x441ff801101c2 0x6540f181cc8023)) (q (w 0x43408d802c8097 0x572016c4630956 0xe4029c2d30caa 0x97437e82b700af) (w 0xa94425830102de 0x115422887350676 0xfac321811700de 0x1661d0801109f2))))) (q (q (q (q (w 0x17a017c02f06bd 0x2c0ab8331021e 0xabc23e88290a2e 0x3d4025802f0236) (w 0xb2005c12d096a 0x12c005815f02ee 0x9cc09684b5095a 0xd7c157847d1052)) (q (w 0x16c192400b81ea 0x179c2708610805b 0x634206402f8be6 0x32400d80508097) (w 0x14431b405b8196 0x45c02b40518022 0x4d2020c041016a 0x26c05b81af01d2))) (q (q (w 0x44028809a80af 0x17602180ca80a3 0x1202fc0c503e1 0x364110806580e6) (w 0x19e06480cb0036 0x5dc0298117016d 0x11c29b84f280db 0x88438c807a810b)) (q (w 0x102043c0330616 0x83c002860b02ee 0x302048c0110a9e 0xdb410785e30322) (w 0x2034251854f0766 0x1dc04085d90f3e 0x18540488581081e 0x1c6418a40818022)))) (q (q (q (w 0x182c0bb834f0be6 0x206008808100f6 0x244045858100bd 0xf43d0405f8102) (w 0x1421e85f300ea 0xc401980810076 0x18ac160403d80be 0xf42e285ef0bc6)) (q (w 0x1c01980310132 0x1d8402f803b000a 0x20402f803b000a 0xd14007846a807b) (w 0x1cc03587a1014a 0x6c00a8011000a 0xf404380c90196 0x1e8403f806c801f))) (q (q (w 0x4400782af0312 0x32403b80150a76 0xf404380cb0072 0x1e3c00c400f8c16) (w 0x21400740198d6e 0x324065801b0032 0x1eba007c03d010e 0x132c1d34019844e)) (q (w 0x14443d78227049e 0x15ea01ec1850a4e 0x1e441f4861104a2 0x17e09684c7101a) (w 0x29410780710181 0x79c2638345049a 0x2243d0880d025a 0x7ca036c00500e6)))))))) (q (q (q (q (q (q (q (w 0x1b40b281e7005a 0x3c04487a10bb2 0xb6008800500e6 0xd141f687c707c9) (w 0x79c0b2809b00a2 0x1e842ec802d015a 0x14039800f0112 0xb44052402d8022)) (q (w 0x10fa028c3450612 0x17cc0028089005a 0x1b60ba86d2805b 0x14c25681610872) (w 0xfd40678039025a 0x2dc08b8011011a 0x1e8422540718006 0x1764062871900ee))) (q (q (w 0xb4008807100b6 0x14c036816080e3 0xfd406780390872 0xc05b8117011a) (w 0x2f2036c12d095a 0x59203ac00f075e 0x16a040c5d90f42 0xe82042c0810e32)) (q (w 0x1b404280bd00ea 0xb4007801100e2 0xb4001801100ae 0x15e41d802d8be6) (w 0x1e42036c69d0179 0xb402b808b018a 0x204c1f3402d8be6 0x1a440684e480af)))) (q (q (q (w 0xd54020406980fe 0x5d402385508083 0x140348041019e 0xb4429802d0022) (w 0x1c63ae809a8083 0x1042c5883b0081 0x643d6402d805a 0x17cc02f871900ae)) (q (w 0xcc008843900b2 0x66007802d00f6 0xfc016803100e9 0x44c27480330132) (w 0xb401880190bb2 0x17a41798570807f 0x16428882390bba 0x3c00c85d9007e))) (q (q (w 0xb401880330132 0x1e840a681888033 0xbaa01fc5d9055e 0x6e41a282390d22) (w 0x1c64296820f014e 0x4b4263809f007e 0x44c27485d90cde 0x17cc38c8790807f)) (q (w 0x1764337803f002e 0x44c2748439002f 0xec01980990022 0x3c016807b0062) (w 0xe54005403f8032 0x165c014859c8017 0xa62cc85930ad2 0x29c0c887d10399))))) (q (q (q (q (w 0x12d4406845d041e 0x6ec04a4041825a 0x28c05082f901ce 0x76c1078317014e) (w 0xcc02087190a5a 0x234018812d098e 0x2c2f54041826a 0x110404f80410bda)) (q (w 0x44c274802900f6 0x2e04c80310066 0xbac01e871900bd 0x1ec005851102da) (w 0xc4019811309d2 0x44c27480170132 0x4403d8019007e 0xec0198099001e))) (q (q (w 0xf2005c02d0062 0x10f43d086110e32 0x144400285f303ce 0xcc007801100da) (w 0x2c01680310076 0x6621e800a802f 0x8e4011831d0089 0x13a417583890042)) (q (w 0x152010c11309de 0xe140ed8043004e 0x17b418885ce8047 0xfcc01b8022804f) (w 0x12dc1f681350012 0x1ec0108345004e 0x5c00c811309d2 0x26400780110016)))) (q (q (q (w 0x2e01680310066 0x2c343807b0059 0x134340843e802f 0x5c005802d00f6) (w 0x5c3b0807a802f 0x3aa005c02d0016 0x75c05583bd0096 0x884057801307a6)) (q (w 0x1d74039806b01b6 0x3c008800500b6 0x324065801b002a 0x1cc04040178016) (w 0x540088067000a 0x2c06480cb0036 0xf0200bc43b002e 0x63405781d707a6))) (q (q (w 0x2fc25586528033 0x159405580eb0032 0x168c039806b0442 0x18408b86c1000a) (w 0xe8405d805b0eba 0x540078011002e 0x32c00d80390a76 0xbda007c00b0192)) (q (w 0x14dc0404017815a 0x5c064801b00ce 0x2c00a80cb001e 0x32c00d883b0022) (w 0x3e00580870192 0x11c18583b909e5 0x5e06480cb0036 0x2e005800f010e)))))) (q (q (q (q (q (w 0x39c373818f0055 0x624157400f887e 0x176400cc391062e 0x8600580c900ee) (w 0x1ba400280690191 0x9e1bd80528047 0x9422e85df0aa5 0x15ec409824e8053)) (q (w 0x16c008402b8c22 0x214c011805d005b 0x190401040238046 0x86011800b002a) (w 0xdc11b83d3001d 0xd643d58343003e 0x4c04180150022 0x1ac005875d00c2))) (q (q (w 0x32c00d86e9078e 0x843c980230192 0x182c0bb8052801f 0x3ac0558806803f) (w 0x3c00f880f031a 0xf1c08b80130042 0x5400886e900c2 0x2c3ae87930072)) (q (w 0x8c06480cb0036 0x6c008875d0136 0xb4007c0c90196 0xac41e984048027) (w 0xe44389827904fe 0x45c0028073004e 0x44009875d00c2 0x6c01c80150016)))) (q (q (q (w 0x3c01180c90196 0x32c00d8070800b 0x1600880050192 0xc400c400f80f6) (w 0x1dc32d85d9000a 0x3c0058043019a 0xcc09582b88027 0x1bc1ec4019901a)) (q (w 0xcac1498513089a 0x4400c84dd07d6 0x2c00980050062 0x6c03681a08037) (w 0xac00980050062 0xcc00880130256 0x13ac11c4013800a 0x26425f85d90bce))) (q (q (w 0x6e00580050062 0x964389865b00f5 0x2c00d80310066 0xd140dc401b800a) (w 0x83c3af809f014e 0x15342a285470a82 0x13a400c802508ba 0xec04c880d0b8e)) (q (w 0x4ac00880130062 0x6600280330036 0x10a4229801d0bcd 0x83c0ef81910696) (w 0x5d4012823d03c2 0x131c21e85d90aa2 0x2407e843b025a 0x4d400780070116))))) (q (q (q (q (w 0x2640058019018e 0x4ac00880130062 0x1e00280330036 0x1c019812b0055) (w 0x1e00280110036 0x2638c82630055 0x3e003864f0015 0x3c019800900f5)) (q (w 0x1e0028011000e 0x1403d804d0961 0x664002c0070016 0xcc40b8800c800f) (w 0x2e00282a28013 0xcc1e380030139 0x1400882210007 0xc414d81bc801f))) (q (q (w 0x6600283fe8027 0x4200dc0df0ac9 0xffc2f9801b0002 0x3d40064001800a) (w 0x2ca006c55f044a 0x2f410c85d1028a 0x1441c4401d800a 0x1e842ec85f30036)) (q (w 0x44c26f818509da 0x6e2d180070032 0x7e0c284ed005d 0x15940a680df08b5) (w 0x1764406801d003e 0x6409684b50f42 0x6c0088001000e 0x21540d2401d8b46)))) (q (q (q (w 0x117410780a70322 0x168c00f8011013e 0x1e8400e800f0036 0x440680070bb2) (w 0xecc23081528003 0x6e02e808e801f 0xe4200ec00f0021 0x3d42f0401f85fe)) (q (w 0x12d410781d1012e 0x4403c812d08ba 0x159c006829c8043 0x176400e801f0042) (w 0x1400883ff000e 0x742006c80d0002 0x1e409684b50fa2 0x20342b280110a76))) (q (q (w 0x168c002800d07fe 0xe2c01a832c801b 0x13c009835b0682 0xa2009c0050062) (w 0x1eac00981990036 0xc405683c7101a 0x440068001000a 0x19ec22f80828027)) (q (w 0x7200dc20f097a 0x1c2ec800507fe 0x36430b401d901a 0x201a010c01d003f) (w 0x540a8820f012e 0x182c00881850982 0x4c000801d0042 0x1e431e4021901a))))))) (q (q (q (q (w 0x29c0c881a5039a 0x4b425a8011013e 0x117410785a30047 0x203400680070bb2) (w 0x1e010800507fe 0x1241c783450035 0x13a410785a3012e 0x614089845d0982)) (q (w 0x2034009800d000e 0x6e00f80078002 0xc00ac015100d 0x3400980070036) (w 0x2c00280110002 0x3040a381348003 0x5d421b400381b6 0x176403c87d10aa2))) (q (q (w 0x440cc827b0aca 0x400282a30032 0xecc007869e800f 0x644068011000e) (w 0xa8c2d180050546 0xa8c00e4007800a 0x83c011400b800a 0x2c0cc85d908ba)) (q (w 0x1c00282a3101a 0x1415185a30032 0xc4c03e868c800f 0x1842005c005051e) (w 0x1400887d10012 0x1c00282a3101a 0x10d42b440098032 0x9422e8541044e)))) (q (q (q (w 0x203400380090b4a 0x1400082a30022 0x5c0198220800f 0xe3c06180cc8013) (w 0xe4409580470e4e 0x1c00480d9001b 0x25c006400f8002 0x182c0bb83b5041e)) (q (w 0x203400380090022 0x3600080050546 0x2e40b7846304b5 0x544078039008e) (w 0x44005800d0962 0xe0c00282a30b46 0x6400080070012 0x18c1e3400b801e))) (q (q (w 0xa8c00880310006 0xe0058007000a 0x2404b84270255 0xc0078001000e) (w 0x5bc407860a8007 0xc107824302a2 0x2440681850982 0x4400082a3000e)) (q (w 0x1c640324001800a 0x19fc00040038002 0x168c23185fc8003 0x401c855102ea) (w 0xa8c00880190006 0xa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h60 h61 h69 h79 h80 h95 h96 h111 h123 h124 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1471 u61 61),(R u40 Z2875 40),Z4158⟩,⟨(R u79 Z543 79),(R u98 Z1840 98),Z3333,(R u79 Z543 79)⟩,⟨Z961,(R u98 Z2160 98),Z3800,Z961⟩,⟨(R u32 Z1202 32),(R u63 Z2399 63),Z4018,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1512 32),Z2948,(R u65 Z128 65)⟩,⟨(R Z639 u15 15),(R u40 (R u34 Z1917 34) 40),Z3517,(R Z639 u15 15)⟩,⟨Z1038,Z2241,Z3861,Z1038⟩,⟨(R Z1256 u17 17),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4047,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z322 u15 15),(R u63 Z1568 63),Z3177,(R Z322 u15 15)⟩,⟨(R Z720 u80 80),(R u40 Z2016 40),Z3614,(R Z720 u80 80)⟩,⟨(R u18 Z1088 18),(R (R Z2326 u111 111) u125 125),Z3901,(R u18 Z1088 18)⟩,⟨(R u82 Z1328 82),Z2692,Z4108,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1763,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u1 Z420 1)⟩,⟨(R u32 Z797 32),Z2102,Z3724,(R u32 Z797 32)⟩,⟨(R Z1155 u55 55),Z2364,Z3935,(R Z1155 u55 55)⟩,⟨Z1394,Z2756,Z4128,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4162⟩,⟨(R u79 Z551 79),Z1866,Z3382,(R u79 Z551 79)⟩,⟨(R u18 Z974 18),(R Z2191 u59 59),Z3813,(R u18 Z974 18)⟩,⟨Z1218,Z2458,Z4025,Z1218⟩⟩,⟨⟨(R Z190 u66 66),Z1525,Z2965,(R Z190 u66 66)⟩,⟨(R u79 Z648 79),(R u98 Z1948 98),Z3538,(R u79 Z648 79)⟩,⟨(R Z1048 u17 17),Z2262,Z3874,(R Z1048 u17 17)⟩,⟨Z1268,(R (R Z2616 u55 55) u59 59),Z4054,Z1268⟩⟩,⟨⟨Z336,(R u32 Z1620 32),(R Z3201 u61 61),Z336⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 Z2020 40),Z3620,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2333,Z3909,(R u82 Z1109 82)⟩,⟨Z1344,Z2719,(R (R Z4112 u60 60) u124 124),Z1344⟩⟩,⟨⟨(R u65 Z446 65),Z1790,(R u63 (R u32 Z3273 32) 63),(R u65 Z446 65)⟩,⟨(R u82 Z910 82),(R Z2115 u97 97),Z3739,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2369,Z3944,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1406 32),(R Z2779 u50 50),Z4132,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1501 32),Z2921,(R (R Z4167 u60 60) u124 124)⟩,⟨(R Z612 u80 80),(R Z1899 u97 97),Z3456,(R Z612 u80 80)⟩,⟨(R u82 Z997 82),(R u123 Z2204 123),Z3829,(R u82 Z997 82)⟩,⟨Z1235,(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4034,Z1235⟩⟩,⟨⟨(R u1 Z211 1),Z1536,(R (R Z3015 u114 114) u124 124),(R u1 Z211 1)⟩,⟨(R u79 Z657 79),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3572,(R u79 Z657 79)⟩,⟨Z1064,(R Z2297 u61 61),Z3882,Z1064⟩,⟨(R u18 Z1297 18),(R u123 Z2635 123),Z4060,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1630 32),(R (R Z3225 u125 125) u128 128),(R Z349 u69 69)⟩,⟨(R u32 Z789 32),Z2064,Z3641,(R u32 Z789 32)⟩,⟨(R u82 Z1120 82),Z2341,(R (R Z3916 u60 60) u124 124),(R u82 Z1120 82)⟩,⟨(R Z1366 u59 59),(R (R Z2726 u55 55) u61 61),Z4118,(R Z1366 u59 59)⟩⟩,⟨⟨(R u65 Z452 65),(R u40 (R u34 Z1800 34) 40),Z3319,(R u65 Z452 65)⟩,⟨Z924,(R u34 Z2132 34),Z3763,Z924⟩,⟨(R u32 Z1184 32),Z2375,Z3951,(R u32 Z1184 32)⟩,⟨(R (R Z1443 u96 96) u124 124),Z2788,Z4138,(R (R Z1443 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1506,(R (R Z2935 u59 59) u61 61),(R u65 Z118 65)⟩,⟨Z618,Z1905,Z3493,Z618⟩,⟨Z1025,Z2224,Z3847,Z1025⟩,⟨Z1245,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4041,Z1245⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1557 32) 63),(R u127 (R u123 Z3061 123) 127),Z300⟩,⟨Z671,(R (R Z2010 u111 111) u119 119),Z3591,Z671⟩,⟨(R (R Z1075 u69 69) u81 81),Z2309,Z3886,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R (R Z2671 u50 50) u60 60),Z4064,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R u98 Z1736 98),(R Z3229 u128 128),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z793 32),Z2080,Z3718,(R u32 Z793 32)⟩,⟨Z1141,Z2357,Z3928,Z1141⟩,⟨(R u123 Z1376 123),(R (R Z2750 u119 119) u125 125),(R (R Z4122 u60 60) u124 124),(R u123 Z1376 123)⟩⟩,⟨⟨Z522,(R u98 Z1827 98),Z3325,Z522⟩,⟨(R Z940 u17 17),(R u98 Z2151 98),Z3784,(R Z940 u17 17)⟩,⟨(R u32 Z1196 32),(R u63 Z2388 63),Z3957,(R u32 Z1196 32)⟩,⟨Z1455,(R Z2805 u114 114),Z4154,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1473 u61 61),(R Z2881 u55 55),Z4159⟩,⟨(R u79 Z544 79),Z1852,Z3335,(R u79 Z544 79)⟩,⟨Z962,(R u98 Z2161 98),Z3803,Z962⟩,⟨Z1212,Z2435,Z4022,Z1212⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1513 32),(R u123 Z2952 123),(R u65 Z129 65)⟩,⟨(R Z640 u15 15),(R u40 (R u34 Z1918 34) 40),Z3521,(R Z640 u15 15)⟩,⟨Z1039,Z2250,Z3866,Z1039⟩,⟨(R Z1260 u17 17),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4048 u60 60) u124 124),(R Z1260 u17 17)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1571 63),Z3194,(R u79 Z331 79)⟩,⟨(R u79 Z761 79),(R u40 Z2017 40),Z3615,(R u79 Z761 79)⟩,⟨(R u18 Z1089 18),(R (R Z2328 u111 111) u125 125),Z3902,(R u18 Z1089 18)⟩,⟨(R u82 Z1332 82),(R (R Z2697 u114 114) u124 124),Z4109,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1765,(R u63 Z3266 63),(R u1 Z421 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2103,Z3735,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1158,Z2365,Z3936,Z1158⟩,⟨(R u32 Z1395 32),Z2757,Z4129,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1497 u95 95) u125 125),(R (R (R Z2910 u104 104) u119 119) u128 128),(R (R Z4163 u60 60) u124 124)⟩,⟨(R u79 Z555 79),Z1867,Z3384,(R u79 Z555 79)⟩,⟨(R u18 Z981 18),(R Z2193 u59 59),Z3817,(R u18 Z981 18)⟩,⟨Z1224,(R (R (R Z2482 u104 104) u111 111) u128 128),Z4028,Z1224⟩⟩,⟨⟨(R Z191 u66 66),Z1532,(R (R Z2989 u50 50) u60 60),(R Z191 u66 66)⟩,⟨Z650,Z1958,Z3540,Z650⟩,⟨Z1051,Z2267,Z3875,Z1051⟩,⟨Z1273,(R (R Z2619 u55 55) u59 59),Z4055,Z1273⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1623 32),Z3220,(R u79 Z343 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u40 Z2021 40),Z3632,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2336,Z3912,(R u82 Z1113 82)⟩,⟨Z1355,(R (R Z2721 u55 55) u61 61),Z4113,Z1355⟩⟩,⟨⟨(R u65 Z447 65),Z1791,(R u63 (R u32 Z3274 32) 63),(R u65 Z447 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2122 34),Z3756,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2370,Z3945,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1411 32),Z2781,Z4135,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1502 32),Z2922,(R u1 Z104 1)⟩,⟨(R Z613 u80 80),(R (R Z1900 u69 69) u97 97),Z3488,(R Z613 u80 80)⟩,⟨(R u82 Z1007 82),(R u123 Z2210 123),Z3830,(R u82 Z1007 82)⟩,⟨Z1236,Z2488,Z4038,Z1236⟩⟩,⟨⟨(R u1 Z212 1),Z1545,(R u127 (R u123 Z3055 123) 127),(R u1 Z212 1)⟩,⟨(R u79 Z660 79),(R (R Z2006 u104 104) u111 111),Z3575,(R u79 Z660 79)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2299 u61 61),Z3883,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),(R Z2643 u119 119),Z4061,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u32 Z1631 32),(R (R Z3226 u125 125) u128 128),(R (R Z401 u80 80) u104 104)⟩,⟨Z790,Z2070,Z3682,Z790⟩,⟨Z1129,Z2343,Z3917,Z1129⟩,⟨(R Z1367 u59 59),Z2736,Z4119,(R Z1367 u59 59)⟩⟩,⟨⟨Z486,(R u34 Z1802 34),Z3321,Z486⟩,⟨Z934,(R u34 Z2134 34),Z3765,Z934⟩,⟨(R u32 Z1187 32),Z2377,Z3952,(R u32 Z1187 32)⟩,⟨(R (R Z1445 u96 96) u124 124),Z2793,(R (R Z4139 u60 60) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1507,(R (R Z2938 u59 59) u61 61),(R u65 Z125 65)⟩,⟨Z628,(R u40 (R u34 Z1906 34) 40),Z3495,Z628⟩,⟨Z1027,Z2228,Z3848,Z1027⟩,⟨Z1247,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4044,Z1247⟩⟩,⟨⟨Z310,(R u63 (R u32 Z1560 32) 63),(R u127 (R u123 Z3062 123) 127),Z310⟩,⟨Z694,(R u40 Z2013 40),Z3596,Z694⟩,⟨Z1076,Z2311,Z3895,Z1076⟩,⟨(R u82 Z1322 82),(R (R Z2673 u50 50) u60 60),Z4103,(R u82 Z1322 82)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u98 Z1739 98),(R u63 Z3235 63),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z794 32),Z2083,Z3719,(R u32 Z794 32)⟩,⟨(R Z1151 u55 55),Z2358,Z3930,(R Z1151 u55 55)⟩,⟨(R u123 Z1382 123),(R (R Z2752 u119 119) u125 125),Z4123,(R u123 Z1382 123)⟩⟩,⟨⟨Z528,(R u98 Z1828 98),Z3327,Z528⟩,⟨Z950,(R u98 Z2152 98),Z3787,Z950⟩,⟨(R u32 Z1197 32),(R u63 Z2390 63),(R (R Z3959 u60 60) u124 124),(R u32 Z1197 32)⟩,⟨Z1464,Z2859,Z4155,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z1481,(R (R (R Z2906 u104 104) u119 119) u128 128),(R (R Z4160 u60 60) u124 124)⟩,⟨(R u79 Z545 79),Z1854,Z3339,(R u79 Z545 79)⟩,⟨(R Z967 u81 81),Z2172,Z3806,(R Z967 u81 81)⟩,⟨Z1214,(R u40 Z2446 40),Z4023,Z1214⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1515 32),(R u123 Z2953 123),(R u65 Z130 65)⟩,⟨(R u79 Z645 79),(R u98 Z1936 98),Z3524,(R u79 Z645 79)⟩,⟨(R Z1044 u17 17),Z2254,Z3868,(R Z1044 u17 17)⟩,⟨Z1262,Z2594,Z4049,Z1262⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1617 32),(R Z3199 u61 61),(R u79 Z334 79)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 Z2018 40),Z3618,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1103 82),Z2329,Z3906,(R u82 Z1103 82)⟩,⟨Z1341,Z2700,Z4110,Z1341⟩⟩,⟨⟨(R u65 Z437 65),Z1766,(R u63 Z3267 63),(R u65 Z437 65)⟩,⟨(R u82 Z906 82),Z2109,Z3737,(R u82 Z906 82)⟩,⟨Z1167,Z2367,(R (R Z3938 u60 60) u124 124),Z1167⟩,⟨(R u32 Z1399 32),Z2762,Z4130,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1499 u95 95) u125 125),(R (R Z2911 u104 104) u128 128),Z4164⟩,⟨(R u79 Z556 79),Z1886,Z3441,(R u79 Z556 79)⟩,⟨(R u18 Z983 18),(R Z2195 u59 59),Z3823,(R u18 Z983 18)⟩,⟨Z1227,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4030,Z1227⟩⟩,⟨⟨(R u1 Z206 1),Z1533,(R (R Z2991 u50 50) u60 60),(R u1 Z206 1)⟩,⟨Z651,Z1971,Z3543,Z651⟩,⟨Z1053,(R Z2273 u124 124),Z3880,Z1053⟩,⟨Z1280,(R (R Z2620 u55 55) u59 59),Z4056,Z1280⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1628 32),Z3223,(R u79 Z344 79)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u40 Z2029 40),Z3635,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2338,Z3913,(R u82 Z1114 82)⟩,⟨(R Z1363 u59 59),(R (R Z2722 u55 55) u61 61),Z4114,(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1796 u97 97),Z3317,(R u65 Z449 65)⟩,⟨Z917,(R u34 Z2125 34),Z3758,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2371,Z3949,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1423,Z2782,Z4136,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1503 32),(R (R Z2933 u59 59) u61 61),(R u65 Z115 65)⟩,⟨Z615,(R (R Z1901 u69 69) u97 97),Z3489,Z615⟩,⟨(R u82 Z1009 82),(R Z2218 u111 111),Z3835,(R u82 Z1009 82)⟩,⟨Z1239,Z2499,Z4039,Z1239⟩⟩,⟨⟨(R u1 Z213 1),Z1546,(R u127 (R u123 Z3056 123) 127),(R u1 Z213 1)⟩,⟨Z663,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3579,Z663⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2300 u61 61),Z3884,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1302 18),Z2647,Z4062,(R u18 Z1302 18)⟩⟩,⟨⟨(R Z402 u104 104),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3227 u125 125) u128 128),(R Z402 u104 104)⟩,⟨(R u32 Z791 32),Z2074,Z3684,(R u32 Z791 32)⟩,⟨Z1130,Z2345,Z3918,Z1130⟩,⟨Z1369,(R (R Z2747 u119 119) u125 125),Z4120,Z1369⟩⟩,⟨⟨(R Z510 u66 66),(R u40 (R u34 Z1810 34) 40),Z3323,(R Z510 u66 66)⟩,⟨Z935,(R u98 Z2145 98),Z3773,Z935⟩,⟨(R u32 Z1190 32),Z2380,Z3955,(R u32 Z1190 32)⟩,⟨Z1447,Z2794,Z4140,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1509,(R u123 Z2940 123),(R u65 Z126 65)⟩,⟨Z637,(R u34 Z1911 34),Z3496,Z637⟩,⟨Z1032,Z2230,Z3849,Z1032⟩,⟨Z1248,Z2525,Z4045,Z1248⟩⟩,⟨⟨Z316,(R u63 (R u32 Z1562 32) 63),(R u127 (R u123 Z3063 123) 127),Z316⟩,⟨Z695,(R u40 Z2014 40),Z3602,Z695⟩,⟨(R u18 Z1077 18),(R (R Z2323 u111 111) u125 125),Z3896,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),Z2679,Z4104,(R u82 Z1323 82)⟩⟩,⟨⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3236 63),Z406⟩,⟨Z795,Z2096,Z3721,Z795⟩,⟨(R Z1153 u55 55),Z2359,Z3931,(R Z1153 u55 55)⟩,⟨(R u123 Z1383 123),Z2753,Z4124,(R u123 Z1383 123)⟩⟩,⟨⟨Z532,(R u98 Z1829 98),Z3328,Z532⟩,⟨Z951,(R u98 Z2154 98),Z3789,Z951⟩,⟨(R u32 Z1199 32),(R u63 Z2394 63),Z3960,(R u32 Z1199 32)⟩,⟨(R Z1469 u61 61),(R u40 Z2871 40),(R (R Z4156 u60 60) u124 124),(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z1495 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z4161⟩,⟨(R u79 Z550 79),Z1855,Z3341,(R u79 Z550 79)⟩,⟨(R u18 Z971 18),Z2185,Z3810,(R u18 Z971 18)⟩,⟨Z1215,(R u40 Z2453 40),Z4024,Z1215⟩⟩,⟨⟨Z173,(R u32 Z1516 32),(R Z2963 u125 125),Z173⟩,⟨(R u79 Z647 79),(R u98 Z1937 98),Z3536,(R u79 Z647 79)⟩,⟨(R Z1046 u17 17),Z2256,Z3873,(R Z1046 u17 17)⟩,⟨Z1267,(R (R Z2615 u55 55) u59 59),Z4053,Z1267⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1618 32),(R Z3200 u61 61),(R u79 Z335 79)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u40 Z2019 40),Z3619,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1107 82),Z2332,Z3908,(R u82 Z1107 82)⟩,⟨Z1343,Z2710,Z4111,Z1343⟩⟩,⟨⟨(R u65 Z443 65),Z1789,(R u63 (R u32 Z3268 32) 63),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),(R Z2114 u97 97),Z3738,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2368,Z3939,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1400 32),(R Z2776 u50 50),(R (R Z4131 u60 60) u124 124),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,Z2912,(R (R Z4165 u60 60) u124 124)⟩,⟨Z562,Z1892,Z3445,Z562⟩,⟨(R u18 Z985 18),(R Z2196 u59 59),Z3826,(R u18 Z985 18)⟩,⟨(R Z1230 u96 96),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),(R (R Z4032 u60 60) u124 124),(R Z1230 u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1535,(R (R Z3013 u114 114) u124 124),(R u1 Z207 1)⟩,⟨(R u79 Z656 79),(R Z1984 u55 55),Z3559,(R u79 Z656 79)⟩,⟨Z1058,Z2276,Z3881,Z1058⟩,⟨(R Z1285 u81 81),(R u123 Z2622 123),Z4059,(R Z1285 u81 81)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1629 32),(R (R Z3224 u125 125) u128 128),(R u79 Z346 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u40 Z2031 40),Z3639,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2339,Z3914,(R u82 Z1115 82)⟩,⟨(R Z1364 u59 59),(R (R Z2724 u55 55) u61 61),Z4115,(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z450 65),Z1799,Z3318,(R u65 Z450 65)⟩,⟨Z922,(R u34 Z2131 34),Z3762,Z922⟩,⟨Z1182,Z2374,Z3950,Z1182⟩,⟨Z1428,Z2783,Z4137,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 Z1504 32),(R (R Z2934 u59 59) u61 61),(R u65 Z116 65)⟩,⟨(R Z616 u80 80),(R (R Z1903 u69 69) u97 97),Z3491,(R Z616 u80 80)⟩,⟨Z1023,Z2223,Z3837,Z1023⟩,⟨Z1242,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4040,Z1242⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1552 u96 96),(R u127 (R u123 Z3057 123) 127),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z669 u69 69),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3589,(R Z669 u69 69)⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2302 u61 61),Z3885,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),Z2654,(R (R Z4063 u60 60) u124 124),(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R u98 Z1735 98),(R Z3228 u125 125),(R (R Z403 u80 80) u104 104)⟩,⟨Z792,Z2076,Z3686,Z792⟩,⟨Z1132,Z2356,Z3924,Z1132⟩,⟨Z1375,(R (R Z2748 u119 119) u125 125),Z4121,Z1375⟩⟩,⟨⟨Z512,(R u40 (R u34 Z1811 34) 40),Z3324,Z512⟩,⟨Z936,(R u98 Z2148 98),Z3774,Z936⟩,⟨(R u32 Z1191 32),(R u63 Z2385 63),Z3956,(R u32 Z1191 32)⟩,⟨Z1452,(R Z2804 u114 114),Z4153,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1510,Z2947,(R u65 Z127 65)⟩,⟨Z638,(R u40 (R u34 Z1916 34) 40),Z3498,Z638⟩,⟨Z1037,Z2236,Z3854,Z1037⟩,⟨Z1251,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4046,Z1251⟩⟩,⟨⟨Z319,(R u63 Z1566 63),(R (R u123 Z3068 123) u124 124),Z319⟩,⟨Z704,(R u40 Z2015 40),Z3613,Z704⟩,⟨(R u18 Z1081 18),(R (R Z2325 u111 111) u125 125),Z3900,(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),Z2680,Z4105,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1746,(R u63 Z3246 63),(R u1 Z417 1)⟩,⟨(R u32 Z796 32),Z2097,Z3722,(R u32 Z796 32)⟩,⟨(R Z1154 u55 55),Z2362,Z3934,(R Z1154 u55 55)⟩,⟨(R Z1388 u95 95),Z2755,Z4127,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z1839 98),Z3331,(R u79 Z539 79)⟩,⟨Z960,(R u98 Z2157 98),Z3794,Z960⟩,⟨(R u32 Z1200 32),(R u63 Z2396 63),Z4017,(R u32 Z1200 32)⟩,⟨(R Z1470 u61 61),Z2872,Z4157,(R Z1470 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
