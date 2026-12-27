import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2564744 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 92487031301390908245950482) (lf 118761685827734) (lf 3350935)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 6376087583) (lf 3187075)) (node (lf 15100780697) (lf 14027399367) (lf 1941613) (lf 113260301500446)) (node (lf 90068884532266470469812234) (lf 12396576851988690042896) (lf 2072825) (lf 15369683030))) (node (node (lf 5033287691) (lf 4094074901) (lf 119311441666201) (lf 3162443)) (node (lf 10330573028832560988168) (lf 68723570860061) (lf 133606435250403) (lf 9663963152)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 16175145169) (lf 15435874339)) (node (lf 11879686315) (lf 50033618231379) (lf 3449251) (lf 126458870415456))) (node (node (lf 9961593105863934074890) (lf 1396146674501828630) (lf 120960977617098) (lf 3391835)) (node (lf 102815008792731) (lf 21475295280) (lf 128108608643271) (lf 86871619387416)) (node (lf 12282355879) (lf 7315529805) (lf 134156727894194) (lf 128655075131446)) (node (lf 1360112928808026126) (lf 133055538446547) (lf 3473695) (lf 16913309820))) (node (node (lf 1812111379) (lf 11511025036863824265240) (lf 68725987057693) (lf 3342697)) (node (lf 8117414155484147122316) (lf 12027664488512367419458) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 12416589993) (lf 12322848423588720623630) (lf 9298276040562678857908) (lf 15704342595)) (node (lf 97318524493969) (lf 1761367) (lf 3457327) (lf 97318524493969)))) (node (node (node (lf 1237135) (lf 133603213615283) (lf 53332287348809) (lf 3473729)) (node (lf 100615985504407) (lf 102816351084699) (lf 1843297) (lf 3416479)) (node (lf 123155906789520) (lf 14564335817) (lf 132507057873101) (lf 10604027934)) (node (lf 129205167055019) (lf 123709085573321) (lf 2040033) (lf 138552827412566))) (node (node (lf 94568470151309) (lf 12148170901) (lf 9150593986187708924056) (lf 3457359)) (node (lf 1269787) (lf 8389107757) (lf 827491) (lf 113259361976336)) (node (lf 30239724216359) (lf 129206509478091) (lf 1990771) (lf 2031651)) (node (lf 12685025453) (lf 50033618214931) (lf 3383707) (lf 138553498501216))) (node (node (lf 96217938927759) (lf 101717107859607) (lf 1810525) (lf 3318163)) (node (lf 102265185861787) (lf 811075) (lf 127558852591782) (lf 10201096216)) (node (lf 1384489) (lf 15906480331) (lf 68727329415253) (lf 113262180548666)) (node (lf 96768768688270) (lf 7852466261) (lf 3195173) (lf 16108044394))) (node (node (lf 3422773267) (lf 136901614297257) (lf 123709890977949) (lf 3309933)) (node (lf 1288081172555055118) (lf 13893181639) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 15637749897) (lf 936862535504150670) (lf 16712016057) (lf 16912449603)) (node (lf 132503030800529) (lf 47834326425623) (lf 3162419) (lf 132503030800529)))) (node (node (node (lf 1630359) (lf 133053390684339) (lf 12691760790363645214744) (lf 3178821)) (node (lf 118209782161559) (lf 102816283967642) (lf 1585320401457315920) (lf 3408255)) (node (lf 352291) (lf 8560262142083443769480) (lf 130307900154029) (lf 16107421726)) (node (lf 1417261) (lf 123709085573265) (lf 3187075) (lf 126458467762266))) (node (node (lf 17043571204107) (lf 16443220149) (lf 104575551798932480008470554) (lf 3293523)) (node (lf 50031738724379) (lf 103916399599773) (lf 1876195) (lf 9664503824)) (node (lf 10847144907794660253730) (lf 128656686547147) (lf 1666395641519816786) (lf 102266795671606)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 3522841) (lf 15705350250))) (node (node (lf 13892837519) (lf 101167352037526) (lf 53332555816989) (lf 3539297)) (node (lf 1286173) (lf 1876169) (lf 136905372803303) (lf 123155503644696)) (node (lf 3825606697) (lf 15906611405) (lf 139104933028083) (lf 126456320278586)) (node (lf 3288719405) (lf 14832804051) (lf 3326245) (lf 2031856))) (node (node (lf 1237015) (lf 1531963) (lf 139103053766813) (lf 3424627)) (node (lf 87421510402190) (lf 127008023109831) (lf 130307900334283) (lf 126454307012636)) (node (lf 58827026571307) (lf 1712209) (lf 68727329366077) (lf 13825253454)) (node (lf 1466419) (lf 12617996332616565440534) (lf 3424567) (lf 1466419)))) (node (node (node (lf 13490135177) (lf 7852171315) (lf 123709622509769) (lf 3342661)) (node (lf 14429905047) (lf 4094124061) (lf 63229100089443) (lf 3539327)) (node (lf 1417385) (lf 58829979639883) (lf 9298240007367613317292) (lf 12214255651)) (node (lf 4094042157) (lf 8855446076609906966672) (lf 3285391) (lf 16644784218))) (node (node (lf 25840603750411) (lf 31339772796951) (lf 121510733439179) (lf 3490135)) (node (lf 50029859659787) (lf 4094107697) (lf 1892455) (lf 133050571571216)) (node (lf 127005338443943) (lf 6241755211) (lf 134706483716275) (lf 119858981978166)) (node (lf 26941189316623) (lf 133605361377491) (lf 3490077) (lf 16242221170))) (node (node (lf 10035389090457605734408) (lf 3825655849) (lf 68725987057749) (lf 3359079)) (node (lf 10537361557) (lf 1630279) (lf 9150666052579048063176) (lf 128653061865496)) (node (lf 7046897705) (lf 1695823) (lf 139104664576181) (lf 138550948364346)) (node (lf 3288670225) (lf 16443449557) (lf 3162411) (lf 16913465468))) (node (node (lf 30238650343447) (lf 32439015923739) (lf 6510338127) (lf 3309941)) (node (lf 10671562897) (lf 1646665) (lf 129758144512202) (lf 10603487262)) (node (lf 58827026554891) (lf 44535523123217) (lf 1711436585126035516) (lf 138552290541646)) (node (lf 32439284424723) (lf 118211661586583) (lf 3359035) (lf 32439284424723))))) (node (node (node (node (lf 1237129) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3375425)) (node (lf 47832446984211) (lf 103916399648939) (lf 6376054863) (lf 3219847)) (node (lf 15100780689) (lf 14564270279) (lf 68726792478765) (lf 117658348077086)) (node (lf 102816082665643) (lf 123709085573325) (lf 2072817) (lf 126458199326806))) (node (node (lf 2885902347) (lf 7852236853) (lf 136903762043033) (lf 3244363)) (node (lf 12416393367) (lf 4094074909) (lf 128658297356515) (lf 100065222246416)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 16175145137) (lf 15704342563)) (node (lf 12684992683) (lf 63227757764691) (lf 3482023) (lf 128657893703776))) (node (node (lf 10671497359) (lf 1396146674501730326) (lf 120960977617050) (lf 3473755)) (node (lf 120407194837147) (lf 581699) (lf 128108608413863) (lf 10200834072)) (node (lf 127005875364007) (lf 5436448781) (lf 134156727763122) (lf 16107618358)) (node (lf 97318524510375) (lf 5973385299) (lf 3490079) (lf 16108011622))) (node (node (lf 1812127763) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3391851)) (node (lf 1302559) (lf 12027736546106405347394) (lf 1925227) (lf 86871887822876)) (node (lf 11879653513) (lf 12322848423588720590862) (lf 16712114361) (lf 1966147)) (node (lf 132503030849705) (lf 48934106587207) (lf 3506479) (lf 132503030849705)))) (node (node (node (lf 1368207) (lf 133603213631667) (lf 53332287348761) (lf 3506497)) (node (lf 118208171548823) (lf 103366643826858) (lf 53332555800657) (lf 3539325)) (node (lf 123155906756752) (lf 15638077641) (lf 132507057873069) (lf 15369224222)) (node (lf 102266259734699) (lf 132505178595529) (lf 1974497) (lf 123159932829786))) (node (node (lf 112161729937549) (lf 16443154611) (lf 1794139) (lf 3490127)) (node (lf 17044376608787) (lf 8389107741) (lf 860261) (lf 117657408552976)) (node (lf 56628003282983) (lf 129207314784459) (lf 64329148555315) (lf 16912449571)) (node (lf 15906250925) (lf 63227757748243) (lf 3244303) (lf 15435874405))) (node (node (lf 113810124972175) (lf 828762948696850582) (lf 53332555817045) (lf 3375457)) (node (lf 119857371906203) (lf 11953940565911115726914) (lf 127008761233574) (lf 113259898847256)) (node (lf 3288670247) (lf 13758980237) (lf 68727329415221) (lf 119859250413626)) (node (lf 96768768655502) (lf 5973385237) (lf 3227941) (lf 16644915306))) (node (node (lf 5570256915) (lf 136901614297241) (lf 121510733455517) (lf 3285391)) (node (lf 1288081172555022350) (lf 127008023060679) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 16711884985) (lf 117661569302606)) (node (lf 1080961229026328720) (lf 12617996333166656897094) (lf 3277107) (lf 1080961229026328720)))) (node (node (node (lf 1630375) (lf 1482805) (lf 123709622509781) (lf 3195205)) (node (lf 12282224791) (lf 1548349) (lf 1843417) (lf 3441023)) (node (lf 417827) (lf 1663051) (lf 9298240007368016167084) (lf 133051511095326)) (node (lf 3288703019) (lf 132505178595473) (lf 3195139) (lf 128657491050586))) (node (node (lf 25840603766799) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3342675)) (node (lf 32437673615379) (lf 139100906021037) (lf 1908965) (lf 126453501706256)) (node (lf 10847144912192706764834) (lf 128657491853515) (lf 1666395641519816754) (lf 12214362166)) (node (lf 8707709976289488486540) (lf 120410953392339) (lf 3244315) (lf 1966181))) (node (node (lf 13892968591) (lf 100617260679318) (lf 68725718605909) (lf 3162467)) (node (lf 51131384569877) (lf 1745101) (lf 132506789404841) (lf 10201374744)) (node (lf 3288670217) (lf 14832738445) (lf 136905641320661) (lf 128655343566906)) (node (lf 3288719401) (lf 16443416787) (lf 3162407) (lf 16913399932))) (node (node (lf 17044108140563) (lf 33539064487979) (lf 9298167940976408625308) (lf 3506547)) (node (lf 10671595673) (lf 14430101703) (lf 130307900334251) (lf 16107405340)) (node (lf 58827831877675) (lf 53331750412365) (lf 1711436585663037532) (lf 126457662455886)) (node (lf 32439284441139) (lf 119311441748167) (lf 3506487) (lf 32439284441139)))) (node (node (node (lf 92919001391241) (lf 4094107701) (lf 136904298930391) (lf 3162439)) (node (lf 963870386419859607) (lf 8389107771) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 1482921) (lf 50033081278475) (lf 132507057856689) (lf 13825064995)) (node (lf 3288702989) (lf 8855446076609906933904) (lf 3293443) (lf 138553095848026))) (node (node (lf 43432789794827) (lf 31339772698647) (lf 121510733439131) (lf 3539287)) (node (lf 50031738740763) (lf 175925887434800) (lf 1612345848116297798) (lf 16644177936)) (node (lf 12282306727) (lf 7315497035) (lf 134706483585203) (lf 123157516910646)) (node (lf 1360113478899417126) (lf 119861130461395) (lf 3359007) (lf 2031717))) (node (node (lf 114910844559497) (lf 3825655833) (lf 53332555767837) (lf 3424615)) (node (lf 12684861595) (lf 47834058006599) (lf 9150666052579048063144) (lf 16107372568)) (node (lf 11879653543) (lf 44535523139599) (lf 134706483601589) (lf 14362001475)) (node (lf 11215841098488869093392) (lf 16443482325) (lf 3244331) (lf 11215841098488869093392))) (node (node (lf 47830836387863) (lf 1414163272303001642) (lf 6510338079) (lf 3342709)) (node (lf 15100797081) (lf 5436416071) (lf 129758144512170) (lf 100066161770526)) (node (lf 58827831861259) (lf 53331750412305) (lf 16980549821) (lf 119861129461846)) (node (lf 63225878470707) (lf 118761685926086) (lf 3391803) (lf 63225878470707))))) (node (node (node (node (lf 1368201) (lf 102816619602099) (lf 1777753) (lf 3408193)) (node (lf 47832447049751) (lf 103916399648923) (lf 6376054815) (lf 3375485)) (node (lf 15100747921) (lf 15638012103) (lf 13429720636300764741676) (lf 119857371365406)) (node (lf 129204361732267) (lf 132505178595533) (lf 2072801) (lf 16107880534))) (node (node (lf 5033385995) (lf 12416622771) (lf 136903762026649) (lf 3342667)) (node (lf 14564139161) (lf 8389107765) (lf 133056343867619) (lf 102264245534736)) (node (lf 125356406571176) (lf 99740291233316286277107722) (lf 16174948529) (lf 1966115)) (node (lf 11611234445) (lf 63228026200147) (lf 3514795) (lf 16107962464))) (node (node (lf 11745239183) (lf 1396146124410372118) (lf 120960977551514) (lf 3490139)) (node (lf 120409073885339) (lf 614467) (lf 127558852821190) (lf 100065759117336)) (node (lf 15503581351) (lf 14027432139) (lf 133605831098546) (lf 16644489270)) (node (lf 792729753094504590) (lf 6241820755) (lf 3522847) (lf 16644882534))) (node (node (lf 3422740499) (lf 136901614297269) (lf 123709890978005) (lf 3457387)) (node (lf 17044242358287) (lf 118211393167559) (lf 59930564976683) (lf 100066027552796)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 136905641107641) (lf 16241279043)) (node (lf 132503030849681) (lf 48934106587159) (lf 3522863) (lf 132503030849681)))) (node (node (node (lf 1630351) (lf 102266796671155) (lf 53332287332377) (lf 3522881)) (node (lf 12282175639) (lf 103366643826842) (lf 1585320401457348696) (lf 3359103)) (node (lf 123155772539024) (lf 15638143177) (lf 139104127639757) (lf 126454441230366)) (node (lf 128654538801323) (lf 114912858284177) (lf 138555110064352) (lf 14630559834))) (node (node (lf 112161730035853) (lf 12685090997) (lf 51133398278171) (lf 3539279)) (node (lf 32437673631771) (lf 103916399665309) (lf 893029) (lf 119856431841296)) (node (lf 56628540153895) (lf 129207314800843) (lf 64329148424243) (lf 16107552814)) (node (lf 12684992653) (lf 63228026183699) (lf 3490065) (lf 15436914790))) (node (node (lf 113811198713999) (lf 101167352135846) (lf 53332555817037) (lf 3490145)) (node (lf 119859250954395) (lf 1679561) (lf 1908841) (lf 117657945423896)) (node (lf 3825541159) (lf 14832771277) (lf 13724904574675183108148) (lf 123157785346106)) (node (lf 96218677297294) (lf 7852499029) (lf 3260709) (lf 138554169589866))) (node (node (lf 116560313385109) (lf 136901614280857) (lf 139103053766861) (lf 3482023)) (node (lf 10671579287) (lf 14430052551) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 1400875) (lf 114363102445710) (lf 1121530463204868280) (lf 119860592590926)) (node (lf 1080961229026295952) (lf 12617996333166656897046) (lf 3309875) (lf 1080961229026295952)))) (node (node (node (lf 891803995751956616) (lf 3825639475) (lf 136903762043093) (lf 3227973)) (node (lf 14429708439) (lf 4094124085) (lf 1843409) (lf 3473791)) (node (lf 811043) (lf 50033081294923) (lf 8855504637150434525356) (lf 16644292638)) (node (lf 4094009387) (lf 132506252353681) (lf 3227907) (lf 16107913306))) (node (node (lf 43432789811215) (lf 1499191) (lf 12765570287955624935450) (lf 3359063)) (node (lf 50029859659795) (lf 139100906021021) (lf 1941733) (lf 128652524994576)) (node (lf 100617059377319) (lf 1679437) (lf 1666395641519685682) (lf 113261912113206)) (node (lf 1433647) (lf 133605092925651) (lf 3326235) (lf 1966309))) (node (node (lf 113811198828687) (lf 1515577) (lf 68725718605901) (lf 3309923)) (node (lf 10478164998020038606868) (lf 1876173) (lf 136904835915977) (lf 15369175064)) (node (lf 7046832169) (lf 15906480269) (lf 136905641320629) (lf 16107651130)) (node (lf 3288719377) (lf 14295916693) (lf 3211559) (lf 16644980850))) (node (node (lf 30238247673875) (lf 33539064487963) (lf 6510338139) (lf 3178869)) (node (lf 10671595665) (lf 15503843527) (lf 130307900137643) (lf 16644276252)) (node (lf 32438747488267) (lf 44535523155985) (lf 1711436585663037500) (lf 16107814990)) (node (lf 63225610018867) (lf 119311441748119) (lf 3522871) (lf 63225610018867)))) (node (node (node (lf 1812062219) (lf 3825639445) (lf 123709622509721) (lf 3211591)) (node (lf 1253401) (lf 68723570860085) (lf 106994141352965631956762658) (lf 85771570872336)) (node (lf 1876137) (lf 58829174300683) (lf 16175177937) (lf 14630469667)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 3326211) (lf 15033213024))) (node (node (lf 43433863536651) (lf 30239992635415) (lf 121510733373595) (lf 3211609)) (node (lf 85231410240267290920763402) (lf 21475328056) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 127005875314855) (lf 5167996941) (lf 133605898215603) (lf 12214640694)) (node (lf 1360113478899417102) (lf 133055269994707) (lf 3408159) (lf 2031845))) (node (node (lf 14027202705) (lf 3825639449) (lf 68725987057741) (lf 3457383)) (node (lf 121506572230797) (lf 56630687899719) (lf 8855486620552901755048) (lf 133051108442136)) (node (lf 12416524455) (lf 44535523106831) (lf 9150688575524852891828) (lf 14630469699)) (node (lf 97318524526737) (lf 14832803989) (lf 3309867) (lf 97318524526737))) (node (node (lf 47832447000599) (lf 1414163272303001626) (lf 6376087639) (lf 3252619)) (node (lf 15100797073) (lf 7047028807) (lf 129758144315562) (lf 102265185058846)) (node (lf 90067113590792198824411146) (lf 53331750395921) (lf 1139544861982818492) (lf 123159664394326)) (node (lf 63225610002451) (lf 118761685926038) (lf 3506491) (lf 63225610002451))))) (node (node (node (node (lf 1630345) (lf 133602945179827) (lf 53332287348821) (lf 3440961)) (node (lf 10671562903) (lf 103916399583387) (lf 6375989279) (lf 3391869)) (node (lf 123155906789528) (lf 13490512009) (lf 139104396091627) (lf 123155906297886)) (node (lf 129205167038635) (lf 114912858316945) (lf 2040049) (lf 16644751446))) (node (node (lf 95118293082253) (lf 12685058227) (lf 136903761928345) (lf 3359055)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 133056612303075) (lf 9664225296)) (node (lf 1368103) (lf 120410416455883) (lf 1085497268139327664) (lf 16241279011)) (node (lf 15906218155) (lf 63228026216531) (lf 3547567) (lf 16644833376))) (node (node (lf 13892722831) (lf 101717107957911) (lf 120410617757850) (lf 3244381)) (node (lf 120409073901723) (lf 680003) (lf 127558852821158) (lf 102264782405656)) (node (lf 15503646887) (lf 14832738507) (lf 2007157) (lf 138550679928886)) (node (lf 96768768688294) (lf 7852433491) (lf 3178789) (lf 138553901154406))) (node (node (lf 5570224147) (lf 101717107875993) (lf 123709890977997) (lf 3244397)) (node (lf 1288081172555055126) (lf 127007486189767) (lf 58830516477995) (lf 102265050841116)) (node (lf 15637881001) (lf 114363102478534) (lf 16712016089) (lf 2031683)) (node (lf 132503030833297) (lf 48934106488855) (lf 3211569) (lf 132503030833297)))) (node (node (node (lf 1368215) (lf 133053122248883) (lf 53332287234073) (lf 3547567)) (node (lf 14429659287) (lf 103366643761306) (lf 1585320401457348688) (lf 3383707)) (node (lf 319523) (lf 15638012041) (lf 139104127639725) (lf 128653464518686)) (node (lf 128655344107691) (lf 132506252353743) (lf 3162371) (lf 15369715802))) (node (node (lf 1171471) (lf 16443187381) (lf 12765570287955625001034) (lf 3244369)) (node (lf 50029859676187) (lf 139100906021045) (lf 958565) (lf 123154966773776)) (node (lf 56628540203047) (lf 119860593524939) (lf 63228563054643) (lf 16644423726)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 3424537) (lf 15704342629))) (node (node (lf 11745353871) (lf 101167352135830) (lf 68725987057755) (lf 3514795)) (node (lf 119859250970779) (lf 1745097) (lf 1621353596925313064) (lf 119856968712216)) (node (lf 7046766631) (lf 15906513101) (lf 13724936101521842143284) (lf 15369453626)) (node (lf 1450033) (lf 14564368595) (lf 3309861) (lf 16242311282))) (node (node (lf 116560313417877) (lf 1116994424494424216) (lf 121510733389981) (lf 3391859)) (node (lf 10671546511) (lf 15503794375) (lf 1630361895557480490) (lf 123155772080156)) (node (lf 32438747504683) (lf 113813011087502) (lf 2072701) (lf 123159127523406)) (node (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3359031) (lf 1080961228892078224)))) (node (node (node (lf 10268844169) (lf 4094074931) (lf 119311441764505) (lf 3293509)) (node (lf 118209782210711) (lf 4094124077) (lf 1859683) (lf 3506559)) (node (lf 10773348927599370633250) (lf 58829174317131) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 7315234859) (lf 8855446076609906966728) (lf 3260675) (lf 133055537627226))) (node (node (lf 43433863553039) (lf 31339772796967) (lf 12765570287405265141786) (lf 3424599)) (node (lf 32437673615371) (lf 1135011022027194524) (lf 2007269) (lf 16107307024)) (node (lf 11745435815) (lf 5436448843) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 26941189349391) (lf 133605361361107) (lf 3391773) (lf 16241279077))) (node (node (lf 1187857) (lf 3825655861) (lf 68725718605853) (lf 3342691)) (node (lf 10478164998020038606860) (lf 125358554317000) (lf 136904835915945) (lf 126454038577176)) (node (lf 3825541129) (lf 8707854109071898132620) (lf 139104664576213) (lf 16644522042)) (node (lf 3288702993) (lf 14832836821) (lf 3309863) (lf 138554706460786))) (node (node (lf 47830433718291) (lf 33539064422427) (lf 6510338135) (lf 3277173)) (node (lf 15100797085) (lf 15503909063) (lf 129207851638955) (lf 138548935098396)) (node (lf 58827831894059) (lf 53331750412361) (lf 1711436585662906428) (lf 16644685902)) (node (lf 63225878454323) (lf 119311441649815) (lf 3211577) (lf 63225878454323)))) (node (node (node (lf 2885804043) (lf 7852204085) (lf 136903762043081) (lf 3342663)) (node (lf 10330573028832560988180) (lf 68723570860077) (lf 106994141370980030466244642) (lf 86871082516496)) (node (lf 1482925) (lf 58829979607051) (lf 16175177905) (lf 15033172003)) (node (lf 7315365933) (lf 1728595) (lf 3350935) (lf 15369764960))) (node (node (lf 43433863667727) (lf 1396146674501828646) (lf 120410684874907) (lf 3359067)) (node (lf 85232590957988797898440714) (lf 21475328048) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 15503532199) (lf 6241787981) (lf 134156727894226) (lf 126456051843126)) (node (lf 1360113478899384334) (lf 133055538430163) (lf 3440927) (lf 16912449637))) (node (node (lf 7674638247921714299016) (lf 3825541145) (lf 53332555702301) (lf 3178857)) (node (lf 14832345237) (lf 56630687948871) (lf 9150634525732254580904) (lf 16644243480)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 9298262528114529304756) (lf 15033172035)) (node (lf 132503030849709) (lf 16443416725) (lf 3359023) (lf 132503030849709))) (node (node (lf 30238650327059) (lf 1414163272302936090) (lf 6376087631) (lf 3449251)) (node (lf 10537345169) (lf 5973352521) (lf 129207784521898) (lf 10603749406)) (node (lf 90068884478223274941366282) (lf 53331750363153) (lf 3129438) (lf 14362124374)) (node (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3522875) (lf 92484965266054652776169490))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb5a3edc3b907f5 0x23c20047dd8612 0x196634786588fbf 0x180c2ddc68f0b75) (w 0x180a3f1c0e70fc3 0x1f8415f47e58d1e 0x1fa605d80e68fcf 0x18323f5c38706d5)) (q (w 0x19fc2df460d8b4e 0x169430547ed8cb6 0xa323f7c5c30582 0x16043e847f18152) (w 0x1d323fac5830fe7 0xc2421447f78176 0x1fee25084c48ff3 0xdb43fec0090801))) (q (q (w 0x108621082d68fff 0x1242400c68f0bbd 0x16ec325480388f6 0x201e34b857e900b) (w 0x3ac404c5c30b4a 0x16a4346857e9017 0x203e4028802901b 0x15fc325868f0d19)) (q (w 0x17e2409c4911023 0x19242e748158d1e 0xb2c40bc1170c2e 0x19762d1865c9033) (w 0x203c073481b897e 0x177e3f285de901f 0x138240ec32d0881 0xee4220481f82be)))) (q (q (q (w 0x208e004836c9043 0xdb4412c3450fb9 0xe1c1c682d6904f 0x17162d385c49053) (w 0x7322d6c64f0b59 0x20b60a0882b8312 0x20b2417c12f0375 0x82c145482d80a6)) (q (w 0x1e5422886f29063 0x20d62c187d09067 0x20de2f0866d0b81 0x3a241cc2990de5) (w 0x209c1b7483b8176 0x13240b3824c904f 0x11ec382483d827a 0x1204383483f88ea))) (q (q (w 0x6f241fc83f0f16 0x514264484182ee 0x21161c8836c9087 0x171c2f4c6810bd1) (w 0x3c2423c1170402 0xa6c15d4849812e 0x213611785609097 0x213e18083090801)) (q (w 0x3a2428c38505ad 0xa4c3f84853906e 0x215603c80ea8fe3 0x6fa42bc8150c05) (w 0x170442cc5a30bc2 0x160c3d4485b81d6 0xafc3f080ea90bb 0x1936327864c90bf))))) (q (q (q (q (w 0x218e24788618c16 0x18aa432c66d0c51 0x178e2f1862b8c9e 0x18fa2d0c5a10be1) (w 0x219e32585f18d1e 0x17ea2fec5a50bf9 0x21ae2de88698d12 0xd9a2fec5fd0c89)) (q (w 0x1a4c2bf486d85e2 0x108620b84208d27 0x18222d1c5a30bc1 0xe0c16b460990b2) (w 0x1c04242876a8707 0x121c241870290b3 0x11d43c7485990b2 0x1a3c2f7486f8f3e))) (q (q (w 0x21c612186030bdf 0x13a2439c1f104f9 0x17ca43ac4a9095a 0x17ce2e182430b4a) (w 0x16fc31bc67f0c6d 0x18d243cc3ef10ef 0x203430146358d1e 0x1a5243ec2bf10f7)) (q (w 0x17862bf85e10cda 0x169c2f2487f837e 0x22060a182528bcb 0x1a1a441c6350c95) (w 0x16942e148858d12 0x16a42fc827c8b4b 0x1a0c2e445a98c06 0x93a2e1c1170bee)))) (q (q (q (w 0x1540e445f784d6 0x80c2cc85ea8bf3 0x184416545998b9a 0x22263e08124910f) (w 0x167e08b859f0ba1 0x876165821d102d 0x174624284770e0d 0x123a40bc4b70a81)) (q (w 0x218415f488b9022 0x223606380f090c3 0x3c2447c189038d 0x15442a0489180aa) (w 0x225625084fa9127 0x189a304c609057d 0x225e32586278d1e 0x170244cc6890c81))) (q (q (w 0x134c264489b90ca 0x21e4075489d8272 0x227e0a184c890f3 0x1e42450c1430399) (w 0xa6437b48a3874e 0xaac43e48a58536 0x1fbe3f780ea914f 0x9863dd85c304c1)) (q (w 0x17443be847b0e05 0x174624c870e8b87 0x1e7a3bec22900dd 0x14fa454c70b08f6) (w 0x1a5a455c4b1096e 0xd141ce46978c9e 0x22b61b6836f0612 0x1bbc3d484570f15)))))) (q (q (q (q (q (w 0xb3c169839c915f 0x22ce17a836c9163 0x111a45ac1d50581 0x19fc33848b7873e) (w 0x22e61b8836c8ce3 0xa3228bc4b50a2d 0xaf245dc225045a 0x68c0c645a98b52)) (q (w 0x163a45ec28d0522 0x42e388bf8d02 0x5c40bc88c1822e 0x19be344866e9187) (w 0xafa462c1770381 0x92a2efc1bd0bbe 0x163c00048c783e2 0x441b6458f8b22))) (q (q (w 0x63e0d0818e8b23 0x9fa464c25b0dbd 0x1cba42bc2bd10ae 0x1dda465c75702ee) (w 0xb5a466c7a708f2 0x169c2ff48cf8716 0x17fe09784be8b4f 0xdba252c4b10949)) (q (w 0x11ec38048d1865a 0x121c38348d388f2 0x732469c8d30ede 0x6240e448d582da) (w 0x1996336866491af 0x23660d181a90391 0x9f246dc15b0391 0x1a2433148dd83f6)))) (q (q (q (w 0x237e1e983bc8cc7 0x9ea470c38b06d9 0x31c14848e38b4e 0x1886340862091cb) (w 0x1ada473c32d088d 0x23ae39688e983aa 0x3c2476c49506d9 0x196a477c051001e)) (q (w 0xbc41b7465b8cfe 0x23ce23382d691e3 0x100a47ac4670881 0x23e600788f78026) (w 0xdaa47dc3d705ad 0x4c1b448fd80aa 0xb941b348ff8016 0x240e18183fc9203))) (q (q (w 0x7ba482c3470885 0x106416b4907823e 0xbcc20144138826 0x242e08c826e9213) (w 0x7ae0f6811903d5 0xe0a0f6c66509d9 0x1541b743838712 0x445f86108713)) (q (w 0x7e446046118596 0x82c12948bf83e6 0x243e1058290921b 0x1232251c4b10945) (w 0xee41fe486190c2 0x244e21087de9223 0x110c48ac3db0a7d 0xcb41b34917876e))))) (q (q (q (q (w 0x240e48184029233 0x17a2ccc599022d 0x111a1a9c34d06a6 0x1ec0734905920a) (w 0x82c2a2491b890a 0x247e34485bc923b 0x1a42408c8110919 0x15fc21789219132)) (q (w 0x249623a844f1247 0xc5618a831b0c21 0x249e18583010991 0xaf2494c4a10a7d) (w 0x14ec2ae492b8556 0x31c146492d8456 0x13bc13c8536925f 0xfbc44184909263))) (q (q (w 0x190648f86409267 0xe861d483a10c21 0x100a1d4c0ad01cd 0x113c21a491f85e2) (w 0x236e46d81cc926b 0x13e249bc8670919 0x12c1b649398a1a 0x24f610585409277)) (q (w 0x202a404c80901cd 0x134c263493f806a 0x250e05d88089283 0xfbc2bf86970c71) (w 0x2516348857e8d2f 0x9424a3c4611021 0x20424a4c13b04ce 0x1a24348494b889e)))) (q (q (q (w 0xb2a343c57f0d0e 0x4fc4a046198c32 0x131a348c1250a32 0x253626289418026) (w 0x19b434ac6950afd 0x253e2c3839c8cdb 0x1a34347864b091d 0x1a3e2c3872c8d1b)) (q (w 0x1a5a31cc64f0c71 0x169c34c4697810a 0x24aa4a8c57f0502 0x17d24a9c6510c1a) (w 0x90434c85f58c1e 0x441fe49558afe 0x341b3495787f6 0x1a3c397495986d6))) (q (q (w 0x1cbe004836e8d1f 0x9f24adc90905e6 0x44078495d8542 0x25861c7895892bf) (w 0x9424b1c5f50489 0x93a4b2c0130022 0x39a4b3c24d001e 0x5841284969810a)) (q (w 0x25b6008825292d7 0x10ba30ac6150595 0xbd42654937926e 0x131440f84ca92df) (w 0x17ec3448944903f 0xdb24b8c27f0bf7 0x11d44a549738016 0xa0605d82809297))))))) (q (q (q (q (q (q (w 0x137247ac32b11e9 0x185c165497582be 0x25de19584408c2f 0x15824bcc4810afd) (w 0x25ee29f85450456 0x12ec25f814f099d 0xd8444b848e829f 0x191225dc37b006a)) (q (w 0x19b431446458c9e 0x18fe3f2863e8c53 0x9f2336c0850481 0x254c24645fb8bf6) (w 0x1cb62c1872c8fcb 0x25e24a9c32f09f1 0xffa346c44f0d1a 0x248421943ff80e2))) (q (q (w 0x119440e49218afe 0x25f617883fa92f3 0x15724bfc03501d1 0x12dc2af455d896e) (w 0x213625b884c8abf 0x14522b0c4b70ac1 0x12cc26d4515896a 0x136625984d889b7)) (q (w 0x138226ec4b309b9 0x12d428c44e18966 0x144e25a85128a33 0x24b226fc4b309bd) (w 0x4440bf492d896e 0xc96162832482ff 0xc82191c2c50645 0x4440c04321858a)))) (q (q (q (w 0x133e25584ce8303 0x15322a7c4af0a9d 0x44c101454d895e 0x80608982008407) (w 0x14120ffc11303fd 0xb1c1d84505895a 0xebe16383ae8763 0x4ca0bec11102f9)) (q (w 0x43c0984133821e 0xb8e16182e28263 0x1272170c2c305c1 0x45424d449d822a) (w 0x127e08a849e8937 0x1fa242ac47b10a9 0x2344a447e98902 0x24d623a89349293))) (q (q (w 0x211a4c0c47b1075 0x1ca413048478226 0x230e08888c284c3 0xc52499c4771265) (w 0xb1c1d04315858a 0x203e23d880e8743 0x2346c47b0d19 0x1674000459b8b36)) (q (w 0x164e2c980008b3b 0x22cac5950001 0x171c08b40018b2e 0x171e2e481168b2f) (w 0x45a2e4c5cb022d 0x173c08b45cb8b9a 0xb2e30982ca822f 0x16da2bfc6990afd))))) (q (q (q (q (w 0x19fc2d745b78d12 0x16e632785b88b5f 0x194a2d8c60f0b61 0x1a0430d45cd8d02) (w 0x174e34085d28b9f 0x164a2ecc6810bb1 0x1a0c2e345938d06 0xb2e34182ca8b8f)) (q (w 0x17222cac67d0b29 0x19f430a45c98cfa 0x633580008c1f 0x18c22e5c66b0b95) (w 0x19242cd46138c92 0x185632486168b37 0x16722dac6010b69 0xb2424e459d8c02))) (q (q (w 0x126e164849a893b 0x127224fc2c9093d 0x12a424d449d8952 0x127e254849e8937) (w 0x24b2253c4b1094d 0x12144b4460187a6 0x186e24286968c2f 0xd92318c4b50d21)) (q (w 0x219421b83f101ca 0x1a4c34a88990c6e 0xbdc1dd4649928a 0x194e058895c8c9f) (w 0xaf2335c00b04a5 0xc64491467d8532 0x1a062cd85ec8cff 0x902341c32712b1)))) (q (q (q (w 0xf4448a46898bea 0x15041e985448d23 0xd9444d80e88d2f 0x226e19983668d33) (w 0x167248ac0c10519 0x24b607589238102 0xb024aec2a90b3d 0x59c270496990f6)) (q (w 0x18a631483609307 0x150a4c2c59d0c65 0xbdc2014987873e 0xc561d683149313) (w 0xd921d6c87b0579 0x14b4219487b90ca 0x15da4c5c5770ca6 0x69c28c452d8a5a))) (q (q (w 0x13e44c7c4ff131b 0x264e03884009323 0x19a24cac07d07d9 0x19a60cf85050c2a) (w 0x265e2ce861f05c5 0xc4c4ccc0a90889 0x267619689909337 0x21f24cfc39f07f9)) (q (w 0x2c44c549a18536 0x34201498b88ae 0x269624b85369347 0x14124d3c3bf07f5) (w 0xaa408b45058cce 0x1f7e17b87de8ccf 0x13e24d4c4a112f5 0xed429f49ab8942)))))) (q (q (q (q (q (w 0xbac26449ad8aae 0x26c62ac8540935f 0x26ce19f833906bd 0x7fa4dac3490661) (w 0x191c23149b78472 0xcac27c44638c1e 0x8419246478a12 0x255a4dcc36306be)) (q (w 0x6c0b549bb8772 0x1576115855c8037 0x26f62658305098d 0x15824dfc0c50519) (w 0x118424649c18462 0x271617b84009387 0xa441478227041d 0x15641048540938f))) (q (q (w 0x272e30182c09393 0x267a343c6870aed 0xcc4222499f80e2 0x273e105824c939b) (w 0x2746237846b05ad 0x13e427f83511319 0x17242ed817e931b 0x275604a89c493a7)) (q (w 0x26e64dc8621110d 0x8424ebc2ed0801 0x27661298251044a 0x20924edc093028e) (w 0x2041f84825879e 0x142427c49dd8756 0x107c20a82d693bf 0x13fc288818a93c3)))) (q (q (q (w 0x109416b451189f2 0xd343ee4427884e 0xef422047dd87ae 0x279614d82bc93c7) (w 0x279e20084c304a1 0x231a4f4c29b057d 0xcac49c48c784aa 0x27ae107828a9273)) (q (w 0x27b634986710a61 0x218218ac3a50629 0x61c14549ef8536 0x1e407349f18416) (w 0xd441a4844093e7 0x27d61a682d686a3 0xa324ccc4491331 0x8242a149f78416))) (q (q (w 0xeec29f49f98aaa 0x27f6105896693f7 0x262a4ffc5cd0b2d 0xbc4262498b8542) (w 0x280e1e7881c9403 0x62a502c32713c5 0x171c2f34a07834e 0xbcc3ff41db83b6)) (q (w 0x221c31083228bcf 0xf6c1e9881c8647 0x1886205899487b7 0x11123ffc2d31409) (w 0x7d4299499593a2 0xb8c1f54a058a96 0xb3c17289a69413 0x280e1eb8a02934f))))) (q (q (q (q (w 0x277a505c6010af9 0xcb44ac49df8652 0x283e04280ea941b 0xdaa508c215108d) (w 0x1440784a138626 0x185433c854c942b 0x88e11183c90cf3 0xed42a9c5530a7d)) (q (w 0x15e41118572942f 0xca619487ea8447 0x24023f5c385119d 0x2143f448cf8716) (w 0x2866172889a9203 0x14da2f5c5eb03fd 0xbd41b74a1b83e2 0x287e0bd84ee943b))) (q (q (w 0x51c510c2f50991 0x28961e783be9447 0x289e262830d103d 0xfaa514c3a707d9) (w 0x17d41214a2b874e 0xc340b284e0945b 0xae1a5802a945f 0x207a518c0b10865)) (q (w 0x514251481f8942 0x3c2519c1890396 0x183415f4a35812a 0x28e62c18742946f) (w 0x1d1251dc2f30801 0x28fe3a18a3d8b0e 0x8724f7c44f13dd 0x5440cd83430796)))) (q (q (q (w 0x1d0a06ac0d701aa 0x162c3a140d78b0e 0x87614c887c8337 0x21821a1c4610fc9) (w 0x27a21e5c2ab08c2 0x13fa3f2c44f10c6 0xe1c19948638942 0x10fc1b7438786de)) (q (w 0x209a520c90905e6 0x24241798401079e 0x291607a86e49487 0x291e05980b70b39) (w 0xa9415e821f0aed 0x7440e985969493 0x2d405c859a9497 0x123c4338430949b))) (q (q (w 0xa5412e82bc949f 0x7440e9811694a3 0xa3c113829094a7 0x2956062828e844f) (w 0xf661ec83cf0a7d 0xa3a52bc0450395 0x12841ec4a598312 0x29760ef81c894b7)) (q (w 0x23ca52fc0130399 0x63c0e648f387ae 0x1ec43c418f8396 0x298609c84c690f3) (w 0xcca531c05506d9 0xd241974a65868a 0x29a627f8a6789f6 0x263e4d584a1131d)))))))) (q (q (q (q (q (q (q (w 0x155610485550a81 0x3a2535c139038d 0x1c42536c0af0902 0xa843714a6f8b06) (w 0xbcc023836c94e3 0x234c4ad85c294e7 0x29de1c5836694eb 0x1c4453cc5870e29)) (q (w 0x29f62e4862294f7 0x1e9a53fc00f0801 0x29d4540c32713c2 0x20fc53d847b07f6) (w 0x29d645485c311a6 0x29d2541c5870f49 0x29d646985c305e6 0x20fa542c5e50379))) (q (q (w 0x11ec46988a91502 0x2142540c5c314f6 0x1e945408367119e 0x11ec46988a907e6) (w 0x170c53a83b314f6 0x1cbc20043f3907e 0x234c1c287a490a3 0x170c53a83b305ae)) (q (w 0x29ec23d88a9107e 0xfcc2e188d30bce 0x233c1728850919f 0xb961f985c311a6) (w 0xc9c16b838b0f49 0x11ec46988a90766 0x170c41f8a7514f6 0x234c1f985e705ca)))) (q (q (q (w 0x21c416042e58b86 0x170e512840087e7 0x111c22283d113e9 0xdb2180c301107f) (w 0x21c61c4885194ca 0x20961b688250801 0xe2617989090712 0x1512454c5030ae9)) (q (w 0x8ac2a248cf8772 0x2302469c3b90a7e 0x8342a249f5832a 0x942469c3b911a6) (w 0x2541c44a658286 0x96c1f9438980aa 0x24241e7840087e7 0xe4c35743cf85e6))) (q (q (w 0x2a060ea87a514eb 0x281e27f8a0709f1 0x132a543c30d0991 0xc041b54a8985e2) (w 0xbac16b430186de 0x4ae09588c09517 0xb94076886f1485 0x21be17280ed1482)) (q (w 0x21be43780f105c9 0x14d22ecc5d90b2d 0x17940dd4a418cde 0x2a3e0fd823e951b) (w 0x12c42598a010f59 0x23c4412891e9523 0x12a4460482585e2 0x2544374a938592))))) (q (q (q (q (w 0xc14200486f85ca 0x161c4664a95861a 0x2a5e43787a5119b 0x1dd254cc4790ee9) (w 0x21bc54b8479119a 0x21be54c87a488f3 0x146254bc98d0889 0x2c4ec41af835e)) (q (w 0x2c00684ca9533 0x21be466886e9537 0x213e166884f1431 0x21ba466c1d513d1) (w 0xb96172847900a2 0x3c223cc0110995 0xdc4509486f8126 0x286600982509427))) (q (q (w 0xef254ec09304a1 0x11dc3d24a9f87a2 0x1e9a550c2e50f0a 0x1e1c550858708ee) (w 0xb9655082e50b0e 0x2382550c5870f0d 0x134426348e185d2 0x7cc14e827a9547)) (q (w 0x2a9602888b2853b 0x94a553c58905c9 0x2aae0e68aa98512 0xd2627d834909fd) (w 0x2ab601b803f0d3d 0x2ab438080330d51 0x2abe16f8362955b 0x202a2f0c5e10381)))) (q (q (q (w 0x4bc43f4ab1807e 0x2ace15586ee90ff 0x2b43794ab58f52 0x13ea55bc7550e22) (w 0xb7c1b24ab98a16 0xa3a55dc7750f86 0x6be1a484fb035e 0x2af6184830b0ad9)) (q (w 0xa6c471c8e30afd 0x5f42cd85dc957f 0x2b063a7812482fb 0x71a339c64d0ce5) (w 0x60c561c1c90016 0x2b1e2c58710958b 0x2132564c70b0249 0x52426c5410d2e))) (q (q (w 0xc1c2644acb85ea 0x12842654307861e 0x2b3e25084c6959b 0x71a568c22d0515) (w 0x132a569c16102ba 0xf441dd4ad585b2 0x7340c2818e95af 0x2b6e28784fa95b3)) (q (w 0xa3a56ec04f01e1 0x2b4256fc18311b2 0xdec3ba4ad1844a 0x113c22886f695c3) (w 0x2b960a081cc95c7 0x14fa573ca9509bd 0xd7a574c3fd0aca 0x4c2e14aeb8632)))))) (q (q (q (q (q (w 0x241419845c391f2 0x25456e4331888e 0xb6443d864295db 0x5041294643885e) (w 0x2bbe0608aec90f7 0x2bc604a800d01e1 0x2b8c37684610f35 0x1cfe24c873e95e7)) (q (w 0x29a257ac2af0515 0x151c4c34a698312 0x22be57988ae930f 0x2a6c579c1450395) (w 0x2be609b8a5695ef 0x2bee004800f0395 0xe6a57ec1851571 0x29521ccc399059a))) (q (q (w 0x1944db439b856a 0xc6431449b7842a 0xb94408462988fe 0xc6421a4a558912) (w 0x2c06062844295ff 0x27be24482e513dd 0x1c12581c17709d5 0xc0c3fd4b05889e)) (q (w 0x135c263430d861a 0x2c262698710960f 0x1384585c16704a1 0x27ec2ac820d0b06) (w 0xcbc169864f12f6 0x253400880130e16 0x128417a82ef05ee 0x9ec0708a708ab3)))) (q (q (q (w 0x25144a888690152 0x2c2c56481a50346 0xf7c2ab820d0e2e 0x1a441db853f0ab6) (w 0x21642ac832b05ae 0xbbc0098011129a 0x128438586fd05ee 0x8360f8816d05ea)) (q (w 0x61c5648b091299 0x836250820d0412 0xbbc16b832b0775 0x8342a2869705ee) (w 0x6fa106c4a10e16 0x2ae427045598bc6 0x155c318894d0232 0x13ec1db853f0ab6))) (q (q (w 0x8341a482ef05ae 0xd2419784a10e16 0x83617a84a1041a 0xb5c1dd850d12f5) (w 0x72c0c5450d8942 0x263c318851b0412 0x2a6c27f89ab034e 0x146e250869705a6)) (q (w 0x143428d85070e21 0x1c2c17b894d0986 0x141e10689ab0942 0x14fc2ad85570c61) (w 0x1c42286c2d3076e 0x1c2c28682d70c8e 0x83427f89ab034e 0x83617785070942))))) (q (q (q (q (w 0x83610685870e21 0x1c5a283c56904a1 0x134438a450d94de 0x83610687fb0e22) (w 0xdaa268c32d06d5 0x25a228dc391009a 0x206c34a453f84b6 0xc2c27045578932)) (q (w 0x1b7c20587a68ab7 0x102c3b545e38f0e 0xe5455646318d96 0x834389438f871e) (w 0x5940af81ca872b 0x1c2e16f89328d23 0x25d220cc41911e5 0x11f4514476b8966))) (q (q (w 0x216604c887a9037 0x20ea479c48712fd 0x12144ee483b8902 0x25362428a0e9267) (w 0x2a4a4b4c47b100d 0x22ac4bd4975822a 0x19e625786789157 0x5f2191c2c50645)) (q (w 0x244d1417d8222 0x1f9623a87e492f7 0x4aa4bfc475149d 0x121443c412b821e) (w 0x1216242892c90f3 0x1882324c4870c91 0x11f4515462188ee 0x24b620f89a688fb)))) (q (q (q (w 0x21c233fc47f0cfd 0x69c28a487180aa 0xdec01b83628a2b 0x1024d3c47705be) (w 0xcca020c5950b56 0x15842a0443d887a 0x5044ec45ab8d2e 0x27ee12f859693bb)) (q (w 0x2502507c4490885 0x12f24a0c7fb0942 0xdec35e4a298932 0xdec3744a2b8ef2) (w 0x241284a4f8d3a 0x131c4de84e094e3 0x2b260c584fa9527 0x1642584c1411539))) (q (q (w 0xd2428c4b0b80a6 0x1ef40924b0d89f6 0x2c4618c84ee961f 0xb2385c37b0e15) (w 0x82c426435586aa 0x14c61d38530909b 0x492589c4b10249 0xf4c2af4b15840a)) (q (w 0x1bd422b8798962f 0xf541e982329633 0xf56065828e8467 0x2b0a50ec0531439) (w 0x3142224b1b8312 0x2c54158828e963b 0x2c541274b1f8522 0x23ea590c00f0276))))))) (q (q (q (q (q (q (w 0x23ee1fe84030606 0x29c2591c2f70991 0x6ac27d4a718016 0xc4c2234b25961a) (w 0x2ca60a1824c964f 0x15da595c39f141d 0x1a144c3c433130e 0x2cb6403880d0c8a)) (q (w 0x1c3a29acb2b0a69 0x902106c713041a 0x2b4c5894b2f83f6 0x9a45894b3195a2) (w 0x1b540924b3384ca 0x1dcc0978734966b 0x21403c86cc966f 0x2cee05786e69673))) (q (q (w 0x2ce4362807b0e6d 0x4bc03c86d68e6f 0x6f441b883a9673 0x2cfe3cf8124967b) (w 0x15fa59ec0331679 0x4bc3e24a8d951a 0x5dc59e4b418e8a 0x241447d8442967b)) (q (w 0x121c34c48fb8772 0x2d0e04282428d33 0x24f256dc18715b5 0x149a5a2c84d0ac6) (w 0x96c15e4b478726 0x2d2e59082509693 0x1dba5a6c1f90489 0xfc42d4b4f807e)))) (q (q (q (w 0x2d4e01f80ea96a3 0x2d560ea80330fdd 0x242a5abc20b0a85 0x4dc0e5490b823e) (w 0x2d6e019870296b3 0x25725aec4590c29 0x5040e3495d854a 0x2d8600f818096bf)) (q (w 0x116622e84590c31 0x2d860dd8b61037d 0x9425aec45d16b9 0x2d960a38b63811a) (w 0x29925b3c14512dd 0x4cc0dd4b6995f6 0x131c3488a9296d7 0x165c2e98b6a96db))) (q (q (w 0x2dbe017836c96d7 0x13aa5b8c0471165 0x14c0c74b738cca 0x14c0a081ca96eb) (w 0x2a86550878496ef 0x163a5bcc1e316bd 0xcb44b04b7b816e 0x2c1e09c8b0696fb)) (q (w 0xeb2282c5c90a09 0xcac27e45c988f6 0x1a5c1dd4b7f8a12 0x139421a46978a8a) (w 0x22644c344e58af2 0xbc0e54987910a 0x2e0e09381c49703 0x153a518c4511461))))) (q (q (q (q (w 0x174c2cb454f878e 0x2e1e0fd85fa970b 0x2056301881511b9 0x12f425f82fd099d) (w 0x2dee0598b7a9713 0x1fc2c74b8b8b2e 0x2e3e2278576971b 0x12fa471c17711c5)) (q (w 0x153c29b4b91893e 0x19ec24d854f8a66 0x2e4e2cb859f0b9a 0x6ea5cac0390b35) (w 0x1cdc3814b9782de 0x113c05d89869733 0x1042439c0bb10e6 0x13f2165c2cb0c7a))) (q (q (w 0x2842208c1a10356 0x18f613f827b00d2 0x13ba5cdc4990a6d 0x2e7624c89450cc6) (w 0x167c5cfc6611711 0x2e8e5ca8a529743 0x80a5d2c94b0e71 0x113c3cc42038d02)) (q (w 0xdec3bb46818fb2 0x16cc05f4ba7891e 0xd042bc4ba98b2a 0x185612b8a530c2a) (w 0x20de07588370381 0x73c5d5c0530395 0x2fc2da8632975b 0xfc205fc06b0762)))) (q (q (q (w 0x1a3a2dac2c3058e 0x49c0dc86338396 0x80a5d7c1cf005e 0x2bca101c11300d2) (w 0x7641604bb180a6 0xcc42f4bb384b2 0x2ed615586e890bf 0x165a5dbc2df0bfd)) (q (w 0x14c0e64bb984ae 0x217e0ea885e9777 0x1aea5c8c5cd1721 0x11843ec4ba7974e) (w 0x2efe5d38bbd8dea 0x13225e0cae10d6d 0x180c45a4bc389ae 0xdec3b64bc5901a))) (q (q (w 0x1a1e2278686978f 0x2f260c181dd0391 0x1d1a5e5c8c90e89 0x1c745d44ba5974a) (w 0x1cdc03e86c0979b 0x61c55c4bcf87c2 0x2f4603d8b529573 0x2f4e0f081350395)) (q (w 0x2f5632283e50865 0x20225ebc13f1379 0x2f56408880717aa 0x202431c842d07d9) (w 0x1aea216c8071022 0x2f6615f881183aa 0x1ab24dac4f51369 0x1c5a5edc6bd089e)))))) (q (q (q (q (q (w 0xaac3e94b05960a 0x2bc3ca4bdd8de6 0x116c30c4bdf8de6 0x2ec5ea445f88be) (w 0x4bc2ac8aae97ab 0x2f8624286188ab3 0x25c42d281b71075 0x2ec14d88071342)) (q (w 0x49c12a8250836f 0x1ce25f1c1bf0582 0x18425f2c77b010a 0xd043344be7816a) (w 0x10d22b9c5730aee 0x25144458899066e 0x51c5654669889a 0x2b2e00b808d008e))) (q (q (w 0x11625f4cbdd0579 0xa4c0d94beb92ba 0x2fbe05d873097db 0xe0259ec1d51679) (w 0x1f2a5f8c60f0c5e 0x142c0d948cb9196 0x2f25f9c027030e 0x2f603585950b66)) (q (w 0x10ca2d9c1470945 0x249218ac435062a 0xb7c25f4bf5874e 0x2fe600f859a97ef) (w 0x20625fdc2570b3d 0x206639287b30ec6 0xa021d1c3a30c21 0xc7c21b428182ee)))) (q (q (q (w 0x684092431f8172 0x2ffe0978a2897fb 0x30063aa81770f91 0x300e3ac883b0e2d) (w 0x10b6205807b0859 0x1f0a602c7b50249 0x1e3c0924c0785be 0x1ddc1bd86ba9813)) (q (w 0x1f4c23086f29817 0x2e9c22787d8981b 0x1b842058788981f 0x304e20586d69823) (w 0x281a60ac94b1111 0x244864c17865a 0x23de47b82509833 0x1e6260dc3d91155))) (q (q (w 0x300c3cd4c0f981e 0x1d6405d879a9807 0x307e0198bda983b 0x290a610ca270801) (w 0x2ec3524c23808e 0x3ac07380330d5a 0x309e1698428984b 0x30861788a911841)) (q (w 0x3082614c00f1525 0x12cc2624c218972 0x30b617884009857 0x2132617c2f1104d) (w 0x1bb2618c9f10946 0x2ea2619c3a90fd2 0x214c0de4c358756 0xcac4c689e290a7))))) (q (q (q (q (w 0x1184527498d85a6 0x102c3c249e39456 0xdb45e04c378db6 0x102c3754c3986e2) (w 0x51c54e46eb8d7e 0x10f61a3843c953b 0x2f3a0d8c1b106a9 0x120c5574355846a)) (q (w 0x2bae23f8aea955f 0xea2518c4751461 0x120418f447b88f6 0x12062438b50863f) (w 0x14120f3c1e717e5 0x120c5e84505895a 0x1d763ae8bcc8907 0x2ac245fc113117d))) (q (q (w 0x11dc5df4487890e 0x21ce23a887288ef 0x2bfa0f3c2b103cd 0x11d43434ab188fe) (w 0x1a1e323898c88eb 0xd8218ac47f0629 0xb4c4e6447f86f6 0x263619883bd07a2)) (q (w 0x170e04b80c70b85 0x1dd20d3c1a70249 0x6324e6c7c3134e 0x219455741a18342) (w 0x2d4605886f695ff 0x223a2dac5b50eb5 0x42f54135826a 0x17ae16c89928003)))) (q (q (q (w 0x2a24610815f1851 0x2a4479475b9402 0x264e056827c911f 0x44c2e385d50265) (w 0x12a42568b028b8f 0x66410b814b0b8e 0x2104140827f0382 0x21a433185a302ee)) (q (w 0xa0605d85bd0b82 0x1bc22e3c4510f31 0x4921d4c70d0752 0x82c34b48418306) (w 0x2efe07c86da9403 0x45a5e6c4710885 0x45429b4bcf97f2 0xe9c5cd4bd18226))) (q (q (w 0x2fce3f583669737 0x1ab25fcc193108d 0x126458846ad978e 0x30861c9836c978f) (w 0xe8a614c5830fb1 0x73c5a343a38756 0x30ee1968300968f 0x234450382f50949)) (q (w 0x51c4b74a07865a 0x213642689fc92df 0x1f4261ec14116e9 0x5844204aa7954e) (w 0x2a9a61fc1cb039a 0xaea172c2e50b16 0xefc48442bb8526 0x30ac5134aa7879e))))))))) (q (q (q (q (q (q (q (q (w 0x30ae1938412944f 0x2e62620c1cf038d 0x3ec5e5435586aa 0x310e2c587d09733) (w 0xb5a3edca8b0fb5 0x25450a4a8b8f6a 0xd3e1a784f8988b 0x1ff25a8cb510f35)) (q (w 0xd435e47fd801a 0x3126172848e988f 0xb945a480790fc5 0x268617289a08fc7) (w 0x1782625c5870eed 0x1f222f0c2e5025e 0x12c42d54c4d8632 0x21a443945ab8246))) (q (q (w 0x222a627c5bd10e7 0x161c3ba488b85ca 0xbb6176891298a3 0x72a406c2e51019) (w 0x2644eb491383ca 0x314e53f89bc93af 0x123262acbcb0581 0xb9443e448d85ca)) (q (w 0xeb617283ac90fb 0x1d0a5dacbb50ef1 0x1a8a62bc6db04b6 0x210262cc6b3025e) (w 0x7405e48418412 0x17c41b0842f1562 0xdec247864b0c4e 0x12ea05ec2e50632)))) (q (q (q (w 0x2104146448f85ca 0x51452b44bb851e 0x10041cf86428c4f 0x2432321c2e507fa) (w 0x210a420c1470132 0x4e45e14a5785ee 0xbdc0a284ca9787 0x317601b86b698b7)) (q (w 0x31361728c4d06c9 0x1c4436d807916a5 0x255a62fc2e50e86 0x2b0a1e8c3d107ae) (w 0x2ce438643d7839e 0x4bc3a14b39825e 0xb943494c618f86 0xb942f98b528d27))) (q (q (w 0xf5e1eb82c08be7 0x2482631c80d0c95 0xc64247492185ca 0x319615989f0891f) (w 0x94c12a81f10b51 0x39a2d4c14314ca 0xb9407540e785ca 0xfae17283ea81d7)) (q (w 0x3a2248c2e50921 0xb9421a40e985ca 0x10ce1728432886b 0x10ba218c2e50861) (w 0xb941f7442f85ca 0xfc617283f087df 0x10da1f6c2e507d9 0xb941b0443785ca))))) (q (q (q (q (w 0xd8e172836286c3 0xd921afc2e506bd 0xb94405436585ca 0x216e172885a9017) (w 0x229a3f7c2e50fdd 0xb9443048a785ca 0x2556172895490c3 0x25122bfc2e50afd)) (q (w 0xb94403494585ca 0x1a561728694900f 0x20224a8c2e512a1 0xb944c5480985ca) (w 0x26ce17289b29317 0x28224dcc2e51371 0xb9455d4a0985ca 0x204e17288129577))) (q (q (w 0xf2a55fc2e5157d 0xb942ab43cb85ca 0x27b617289ec8aaf 0x27ca29fc2e50a7d) (w 0xb942fd49f385ca 0x2cb61728b2c8bf7 0x238a272c2e509c9 0xb944c348e385ca)) (q (w 0x2e761728b9c930f 0x2f52546c2e51519 0xb9443f4bd585ca 0x1566172855890ff) (w 0x19a21a1c2e50685 0xb944b8466985ca 0x217e172885e92e3 0x24fa5aac2e516a9)))) (q (q (q (w 0xb945d3493f85ca 0x876172821c974f 0x10b20dbc2e5036d 0xb945c3442d85ca) (w 0x214e1728852970f 0x11fa41bc2e5106d 0xb94619447f85ca 0x30961728c249867)) (q (w 0x303a4e1c2e51385 0xb944a34c0f85ca 0x16d617285b4928f 0x250a5e2c2e51789) (w 0xb945a9494385ca 0xea617283a896a7 0x2b92172c2e5126d 0x191440349378012))) (q (q (w 0x31a631c83ee98cf 0xd5639b83550df5 0xfc239bc87707e1 0x2264219487785be) (w 0x1fa459d44338b7a 0x2d6c3554b3b81ce 0x31ae01a80ea96b7 0x21b2636c03301d5)) (q (w 0x17ac1b14c6f864e 0x17ae4028c4886c7 0x1036206840f0c31 0x3122207c0991475) (w 0x2c5a402c373089a 0x160412783fd0456 0x28ee02e81ee8457 0x167258bc0ad01d1)))))) (q (q (q (q (q (w 0x31458f4c7180e6 0xf140358610963f 0x6ee0a681ba878b 0x18c011814d13e9) (w 0x3ac07481bf037a 0x184610d85c50bca 0x6f403180230b39 0x16ec4008b5301d2)) (q (w 0x99c00d49f5807e 0x312200dc13d09a6 0x6ec5b54897912e 0xb0430882be8377) (w 0x18407346118c1a 0x2f8a030c073013e 0x15b2039c60d0bca 0x1dac128422b8456))) (q (q (w 0x9ac200822b060a 0x17142bf43058846 0x2dae44289448ed7 0x15725f1c60d0afd) (w 0x21f22aec57d0b02 0x5dc4a84c73839e 0x31de149887c98eb 0xc2618483031231)) (q (w 0xfb22e1c9fd0b85 0x21441b74c798c6a 0x31f60a0825098f7 0x94263fc1430995) (w 0x24822e1c0950b86 0xe9c21b4c81874e 0x1b7c08286ba9907 0x321e24c87ca990b)))) (q (q (q (w 0xcba320c641086d 0x17140744347868e 0x6c402f462d8c5a 0x32260fd87548363) (w 0x1d12645c86b0c2d 0xd82646c6df00fa 0x190441d462d8c5a 0x20344e546418176)) (q (w 0x323e01980e89397 0x272a435c86b04fd 0x19f43774c9184aa 0x2cec3a54c938e9a) (w 0x11246244b3b9866 0xf5e0c483d69867 0xa2a64ac639100d 0x32541f84c97856a))) (q (q (w 0x326e04288089933 0x327640385a501d1 0x29044a24c9f807e 0x10dc18f8be69483) (w 0xb6c44c845508a6 0xc6432489450cfe 0x12bc25489ec85b7 0x44408a84ee863f)) (q (w 0xc7c16182da88a7 0x198c22983a70c92 0x27ca161c319128a 0x219434a42db815e) (w 0x22d41eb868e863f 0x1c0c5ad80e887af 0x7b60f6869488ab 0x39a324c44f0919))))) (q (q (q (q (w 0x1f8407547038fc2 0x328605480e697cf 0x1a52651c6650d29 0x11444454ca58cba) (w 0x32a612d8bc4994f 0x1662655c0650b31 0x5145dd4599842e 0x32be11b8b88995b)) (q (w 0x222a0f6c31903d9 0xab40924cb1889e 0xc6421b4cb38562 0x1ce439a8741074e) (w 0x2dae5b58578996b 0x186265bc3370641 0x327265cc4070812 0x11844454cbb805e))) (q (q (w 0x31a66348806997b 0x8844604cbf85be 0x18404f81530332 0x2daa050c0a10582) (w 0x12644f641538536 0x2b4c0d48c048443 0x1c42569c22d038e 0x13c14786b7111e)) (q (w 0xaf40e28293008a 0x2eec3ba89cb039e 0x15fc30688070b4a 0x9a4602818304aa) (w 0x5041028c7d0fa2 0x98c1338c04838b 0x5040e28252911f 0x28605082bc838b)))) (q (q (q (w 0x1f4413282691809 0x60c569828a96d7 0x714124824716d6 0x9261618794848f) (w 0x30d2569c24713f9 0x30dc21683ed128e 0x202c00e808d0db6 0x16243e987a51012)) (q (w 0x1c943b183e10b02 0x1f440e2807104e2 0x2b4c3e788070c72 0x1c440e280990f0a) (w 0x13ba0e2c2471612 0x2ec3aa42479946 0x258c2bf4ad38f2a 0x25460fd895092c7))) (q (q (w 0x20ea5b5cbe313c9 0x2e2c0744be38ed6 0x171412b8259052e 0x31f62bf89cb10fa) (w 0x2e3413e82950b2d 0x2dec5dc4ca381ca 0x22fc651880912aa 0xec45fc57f0b4e)) (q (w 0xb0463e829704b2 0x2ee64068603057e 0x54411f82730579 0x11c458e42738296) (w 0x6600c80a698fb 0x2c042ae83d30af9 0x1fba651c2b508e2 0x20aa660c25b00f2))))))) (q (q (q (q (q (q (w 0x330e0c481c902b6 0x1e2a48ac2b51229 0xfc1b24cc59892 0x26661898998998f) (w 0x33261318205049d 0x332e25b84b50af9 0x333604287371299 0x93c667c1f10bf5)) (q (w 0x334e0ef812499a3 0x33561028b79038e 0x18dc01c8c3507d9 0x251c349880b1012) (w 0x1c143bd878b0816 0x102c34d477b8d9e 0x295459583ec8d37 0x30dc61ac6930c6e))) (q (q (w 0x2a8438888090152 0x26404680710b0e 0x32e266bca830126 0x1c743bd4cd98b3a) (w 0x30dc324477b8f2e 0x16d4403864d0ef6 0x206a3bdc6930c6e 0x1dec3eb879b1822)) (q (w 0x1a3c3d286930c6e 0x161c2c08aa1038a 0x264046807104e2 0x1dee049820b19ae) (w 0x6321a5c34b0059 0x1dea3cbc05f034a 0xaac42f477b8b12 0x1f5e3e386f10d66)))) (q (q (q (w 0x21f242fcc370f49 0xf4c1df4c3791d6 0xf4e5ee82be877f 0x335e38884870ee9) (w 0x1a3a66dcb050e0d 0x2f043d24cd799ae 0x337647489ca9783 0x13ea66fc2ab0d39)) (q (w 0x1c46684ce18312 0x2f562278bd499a3 0x338e2e280e70e21 0x1c415e87030e29) (w 0x273c48682551666 0xaf45f387148e07 0x243412a8b3300e2 0x22ec09249cf939e))) (q (q (w 0x2a6c56c4be782ba 0x1444374ce58286 0x23fe47f825090df 0xd161b7834506d9) (w 0x1aea4b9c01312e5 0x33444044ce78066 0x1dee3bd825099a3 0x192403080390eb9)) (q (w 0x1c544e7870311a2 0x24c004868f0bc6 0x243409a80990022 0x3442dd85af0c9a) (w 0x181c305813b02c2 0xaf409282b70c06 0x16ac1388293045a 0x1f6412a884d0416))))) (q (q (q (q (w 0x1864fe809d1216 0x1244202840f0bc5 0x1aec1eb860b0c9a 0x13dc4ac83710726) (w 0x213404e80611062 0x2cb2030c9fd04aa 0xa4458c87990152 0x61c15888d10526)) (q (w 0x19ac09280131862 0x2524046826304a6 0x16ac25180610dbe 0x1f6442689fd0416) (w 0x2429088b280c3 0x51c17a890d0992 0x4c008890c826b 0x161c09a806087af))) (q (q (w 0x180c15d40618b06 0x2a0427b880d1062 0x2c4b9868f06de 0x128c4fe82550282) (w 0x2f1435742bb87ae 0xdb441583930d1e 0x18415d890d0012 0x95409a84a307ae)) (q (w 0x161c62589fd109a 0x1382030c58b0b06 0x20f426489270ad2 0x10fc2bd89f6826b) (w 0x128c48e8541168a 0xaee4fe820b0666 0xad41588b330b19 0x13dc41882910196)))) (q (q (q (w 0x4d415d88d10d2e 0x241b6834506de 0x82c00780990126 0x331209ac3d713fa) (w 0x182c2f8864d0862 0x2d5c5f4839f0c06 0xac42c688af0ac6 0x2b440548b1318ca)) (q (w 0x95427b88310522 0x2344189813b13fa 0xf5c10582530016 0x10c43fa8b448863) (w 0xd141b782bb06e2 0x94c005814712e6 0xf5c4fe820b026a 0x4d41eb88ec826b))) (q (q (w 0xaee0058c18826b 0x18415d81350ee9 0x4d6589881680c3 0x82c48781a317ce) (w 0x94c4fb822d02ba 0x620d1c20b049e 0x1ffa00cc26b084e 0xa1c561422d88da)) (q (w 0xbcc193836e850f 0x1dec126443180a6 0x158e09d826908db 0x16ae02f8017020d) (w 0x69a2f8c04711c1 0x4d409241a7896a 0x181e63c8602826b 0x6a381c2b5137d)))))) (q (q (q (q (q (w 0xb34176401b83d2 0xbb649c868683d3 0xf12343c11113a5 0xb1c1d143c5858e) (w 0xe8e15c8614858f 0x620f4c2d103d1 0x2441824019811a 0x2f624780bc860b)) (q (w 0x3a220ec41d1375 0x123e01981d50fce 0x253230ac4231375 0x2d623bdcba9003a) (w 0xc0b547e780a6 0x205e0438adc8fff 0xabe15982af1625 0x21da037c0d900dd))) (q (q (w 0x2ebc5a140d9810a 0x20f60e78b808567 0x29ca43bc3b91311 0x30bc53f491d9052) (w 0x26265448a9b05e2 0x1bba14fc29f1151 0x311c38b48a98162 0x304465e86ea937f)) (q (w 0x3d435946eb9026 0x204c4f18a54939f 0x304422786ce93a7 0xf842488c490816) (w 0x27de12d83ac93c7 0x260614d8c4f1301 0x2b4636780790e71 0x2986530816514d5)))) (q (q (q (w 0x1c043b680bb0e91 0x56e0ad896a94d7 0x80a4b5c37b1115 0x2d3c3834add842a) (w 0x2cce22787789633 0x2d3e39a853f0d95 0x2d5e388803f0ee9 0x229437382ab0eb1)) (q (w 0x2296599876c8dcf 0xfaa599c1e319a5 0x2a7c22343eb85be 0xcdc1914a9f888a) (w 0x13e40d384fe8647 0x13e6009882a834f 0x625c0cc070ee9 0xddc22c401980de))) (q (q (w 0x165a037c48d0922 0x5442bc8a49033a 0x1a1a2bcc2bf057a 0x9f413d80230326) (w 0x93c04b87148d0f 0xbfc06a4baf84aa 0x24413589e681ab 0x17f62fe88dc93cf)) (q (w 0x39a5f3cc671561 0x23cc35144338866 0x201c04285a50e6a 0x5dc4b84c079012) (w 0x2fbe5f787389833 0x30c63b188e90c21 0x1b6c08287250f66 0x2e6c3e144838906))))) (q (q (q (q (w 0x1e143e787950f92 0x2d961358b64988f 0x6b60d681a51061 0xaf462480d50919) (w 0x16dc301864b057e 0x313e14c85bd0b76 0x3124401840908bd 0x293c22886ac88bf)) (q (w 0x165a356ca551026 0x95c12c8a4b172e 0x5d401e85e0972f 0x20e0418b4c98cf) (w 0x5660ac814d0979 0x2d361da841707f9 0x1284175830d18a5 0x31e646482bc98a7))) (q (q (w 0x2a3430182371095 0xa6c0bb880d11c6 0x1cfe39f87409097 0xdec01a8aff0b81) (w 0x4c63d4aff98d6 0x20ba662c055039a 0xc2416b4cd382ee 0x198426743099406)) (q (w 0x33a63158364899f 0x25ea675c5dd0301 0xbc6664ced8772 0x2d8e1358b62999b) (w 0x13162628567144d 0xc3652d830d05ad 0x2e422680e517c1 0x10dc21783f10812)))) (q (q (q (w 0x182513c3a708fa 0x73c6484a5b86b2 0x1f2a648c1cb17c3 0xc4c677c7c5173a) (w 0x92c008836f19e3 0x14c5dd816d040a 0x18441684a712de 0x33ce0a0846d06b2)) (q (w 0xdbc14480110495 0x14c1ac8061153e 0x712125c1411776 0x60c679812503c6) (w 0x50402981cb1776 0x504648846d0faa 0x32461ac806100a6 0xc4c4e582550495))) (q (q (w 0x1ee43d687b1173a 0x72c0e78bbb02da 0x129c4b780530282 0x32441ac8061105a) (w 0x67c53e83208497 0x1bc20cfc4ad0676 0x12a424c81bb054e 0x43c0a6819f09d6)) (q (w 0x17940de8a8d0042 0x86c34a86650afe 0x1acc19e8058833f 0x5640ab8cb70642) (w 0xeac2ce88c30c4a 0x7c42998537095e 0x5b427381790516 0x1a5432e819f0222)))))))) (q (q (q (q (q (q (q (w 0x272c10d89450cde 0x166162887d0526 0x1ae40abc0330c21 0x1edc393819f8e26) (w 0x1662bf82c500b2 0x286a0cfc765033d 0x5b4461828b0756 0x197424c8b9d02b2)) (q (w 0x5664a2866f0d2a 0x15fc0ac81570e19 0x21f414989cb0436 0xb1634a866508a6) (w 0xb161628c8f0dfd 0xb1435381590d65 0x86c22a857f033e 0x114c43e82931396))) (q (q (w 0x16443a86950cca 0x2a406280c708aa 0x16634a86650856 0xb240dd8159033d) (w 0x91c0c88b5b095a 0x5b40c681bd09da 0x21f410d8293051e 0x179434782351396)) (q (w 0x1a5433284530afe 0x16454f886f0626 0x201c2d285ad046a 0x92c34784a712de) (w 0x248a02cc35900c2 0x117c40480e90072 0x1abc1b8869d0d3e 0x256405480c5018e)))) (q (q (q (w 0x1a9c3588a9f12c2 0x1aea0acc6ab0d42 0x16447481d50b0e 0x55a02cc24b0d1e) (w 0x31c437415783aa 0x1ad40ab870e833f 0x1643b087af0e46 0x92c347819f0afe)) (q (w 0xa8c0958b6080b3 0x23a415385dd0d66 0x1a742cd82f5186e 0x1ac435386a102b2) (w 0xbc019803911a2 0x179422a80e90102 0x15fc40485a50c9a 0x138c3478271100e))) (q (q (w 0xcb454f80c50152 0x29c4283898282b3 0x249c46885210012 0x25640a382f51446) (w 0x229c28641bb865a 0x56434f86e303aa 0x1641968a9f018a 0xd64030824b0d1e)) (q (w 0x2aa427f4059833e 0x2a7c25280130022 0x18419681bb11a2 0x15b20acc04706b2) (w 0x5c13580a707be 0x137442f81bb811a 0x12443e884050ac6 0x20a41c688070c9a))))) (q (q (q (q (w 0xdc41c983910f6a 0xd6403084a712de 0x5641c983910f4a 0x11c003836c8497) (w 0x6860d08796858b 0xb260238a191089 0xb24007846d0fa1 0x15fc3068be904aa)) (q (w 0xb2602c858b0206 0xa4c0e581a1051d 0x9544e583ad039e 0x4c003801104a2) (w 0x564062804706da 0x149a0d0c0590496 0x137c4e581cf0362 0x41c128894904aa))) (q (q (w 0x161c1b680130022 0x25bc023819f0be2 0xd6403082c5094e 0x1f1c15586f0820f) (w 0xda400888fe8363 0xdb412a8964858b 0xc8602c80470496 0x41c2bf860d17d1)) (q (w 0x92c19082c90342 0xa8c5d1410782b2 0x1e14379808101d2 0x1d8c3d987250e22) (w 0xa3c34780a919c6 0x16ac01681a51776 0x272c1d681cf0526 0x92c1908047033e)))) (q (q (q (w 0x201c2d28107045a 0x67e1ac80610afe 0x1c0c1cd85151945 0x41c1168159033e) (w 0x41c2c1835900c2 0x92c4b981070b0a 0x3742ae405980b2 0xb3c1ea828f0366)) (q (w 0x59c58a84e1055e 0x2453884f704a6 0x51c4598aa512b2 0x16042c18a230966) (w 0xd64030896f094e 0x59c538834481bb 0x51c493855b073a 0x372083ca2305ea))) (q (q (w 0x7ac083895909e2 0x20b42c185810b0a 0xd64030896f094e 0x41e2b4846c81bb) (w 0x51c08385210fa1 0x22d431f842e82b3 0x1aec3d38681074e 0x33720cfc7d50f32)) (q (w 0xc4c12a819f0b16 0x564459895914e2 0x1a3c55080dd020e 0x288c4b784a7105a) (w 0x1641ac8061028e 0x226c55c8b1481bb 0x238417480090cd6 0x136c26f8521059a)))))) (q (q (q (q (q (w 0xd6403084a50ad2 0x37402c81670966 0x13642b184dc82b3 0x1edc298877e833f) (w 0x68625784a90f1a 0x320c3cd88a70dd9 0xc2c290819e834b 0x564538896506da)) (q (w 0x157c2b6415981ba 0x259c45688b1040a 0xd6403085810b12 0x67e538896506da) (w 0x5640cf88ed0b19 0x2c520cfca7112ca 0x161456d839d05a2 0x3742528967033e))) (q (q (w 0xccc1b6835900c2 0x25941b78059068a 0x1ffc5a5419f94e2 0x67c08c811d0276) (w 0xccc416815903d6 0x25941b78059068a 0x5ac58a419f94e2 0x2d2c5908003049a)) (q (w 0x1e7c5fa87c08007 0x2ae400187b90f1e 0x67c2c585830a4a 0xdb41b783330626) (w 0x1645388965068a 0xd6403080dd094a 0x25b2001caa102b2 0x20b461f8c7b040a)))) (q (q (q (w 0x1aea06ec0530282 0x1ef406e868f178a 0x7ba0acc2550b0e 0x3740e58183023a) (w 0x37602981411776 0x37408eccdd0d1d 0x164001825502b2 0xb1400488fe8007)) (q (w 0xc4c0548c8281bb 0x1c420acc4ff051e 0x2c520b5c6b70066 0x12cc128825302ce) (w 0xc1c987d082cf 0x1c5407a86f4833f 0x1afa0d9c42d08a2 0x1b046418103015e))) (q (q (w 0xc4b080fd0626 0x7ae36680590d9e 0xb7419f844b17e1 0x1b4423e881314aa) (w 0x18e432281eb0bc6 0x1b5c36486dd100e 0xd6436786cd0da6 0x7ae02c800300ae)) (q (w 0x1e643d381b314a9 0x7ac2c585e30f0e 0x296c02c80030fa2 0x11f42038a268367) (w 0x25a42d286390c8a 0x1e6439487a70e2a 0x1e1c3dd87670faa 0xdb416c89590626))))) (q (q (q (q (w 0xc07c80470726 0x4140d98a5b00b2 0x6ce3e880030366 0x11c0d9819f1165) (w 0x101460a419f8006 0x16242b68581167e 0x12dc09084b30f1e 0x20a421381ba8367)) (q (w 0x6ee0238973068a 0x1df4167858709b9 0x209a0f5c0a701fe 0x11c0dd81eb084a) (w 0xc00b8acb0ac6 0x2594046824f08da 0x8140d9819f04d6 0x164046826b049e))) (q (q (w 0x1e9200bc19f0ac6 0xdc4403864d13c6 0x21142c3858112e6 0x16423689651542) (w 0x5c0cf8003008e 0x5660c381588367 0x1f3c3c287950526 0x12940f883ad188e)) (q (w 0x251433788070c8a 0x95402c85870416 0x158c0d98265024a 0x24c129422d833e) (w 0x1a403b812719c6 0x17a433081ff1712 0x85c24c8a4b0b3e 0xeb411a8c470f92)))) (q (q (q (w 0x74c34a865d0afe 0x1f0c4a2866f0342 0x272c39287850f9e 0x1f3c3c2879502b2) (w 0xeb432282930db6 0x161c03084a5100e 0x9940928191045a 0x16413881b304aa)) (q (w 0x5c1ac868f0ac6 0x41c5114159833e 0x5660cf8159028e 0x160420586491111) (w 0x5c36a878f167e 0x4843c088070c9a 0x564091819f0ac6 0x5e0cf858900b2))) (q (q (w 0x5040e58be108d9 0xc023819f002e 0x22244f78c088007 0x102c2c38581133a) (w 0x2cd45608b1305aa 0x2b645508125167e 0x72c0e78003031e 0x42a00bc0530282)) (q (w 0x5c0b08bd31612 0x5e02981410396 0x72c0f7805d1615 0x994128811b00a6) (w 0x244c08540598282 0x14c0a08ad900b2 0xc00b82651612 0x1ea200bc14116c6))))))) (q (q (q (q (q (q (w 0x15fa02cc74d1342 0x1604239412382ae 0x109c05383dd01be 0x1ed206fc26b011a) (w 0xd1400280df0b0e 0x37e5b180130016 0x7c43d8829b11c5 0x16044b384fb0f82)) (q (w 0x48425a874f0316 0x7ac0dd41218962 0x4ec0a3826b011a 0x1f4a0abc0050026) (w 0x1a343ac41599342 0x16438881590e96 0x3cc55e853b0886 0xe74475877d0032))) (q (q (w 0x8a410881571162 0x25cc1b8858712ce 0x48421380a701be 0x2c1a280030d1e) (w 0x2d8c00280170026 0x662c0826b011a 0x292c3888b7b1235 0x1d5441c8a5101ea)) (q (w 0x1b6c3b187b30e4a 0xeb44e585a50c1a 0x1a3c403857f023a 0x1f4a053c25500b3) (w 0x25941b640df957e 0x55e00187548243 0xa6c40985811821 0xdb40f8827d06e2)))) (q (q (q (w 0x21bc4b2824f0152 0x169c00c80510126 0x2e2c48d41598afe 0x1c440e981d114a2) (w 0x1b6c3b187b30e4a 0x62e2bf860d10fa 0x1da448d8b7b13f5 0x1efc39587170dc2)) (q (w 0xa5c10d829b0b02 0x1643d281590316 0x169400c8aa102ae 0xc00b868f100e) (w 0x5c00c8aa1014e 0xdc409040198006 0x1f843f440599026 0x95408e40a793ca))) (q (q (w 0x4860048590823b 0x161c2c480511159 0x6fa0abc40f05e6 0x17940938581183e) (w 0x1c442bf8a5504a2 0x242447581570772 0x6420784050132 0x55e2c381b50b12)) (q (w 0x55c55383271515 0x2641e7837101ba 0x162400c840f083e 0x103c20288130b0e) (w 0x4742c385890032 0x6206ec587036a 0x2fb208ec5870b12 0x55e16082bd039e))))) (q (q (q (q (w 0x47608e856b081d 0x640acc0991845 0x15b420280588317 0x47402384b70966) (w 0x162406e818b01ba 0x16c1b640598b0e 0x26417988ad002a 0x5040e58017081e)) (q (w 0x5e2c3858900a6 0x1a3c02c879f02b1 0x22b206ec589002e 0x162420782f30b0e) (w 0x48c383411d81ba 0x374357811d00a2 0x16438f879d0ebe 0x6400b868f0b12))) (q (q (w 0x242200bc5870b12 0x161c37940198132 0x37637383ac80b3 0x13f208ec11b120d) (w 0xb6466641598a16 0x64629184c68317 0x67e0a28a9b0396 0x11e20d9cc1b12ad)) (q (w 0x5145b641bb801e 0x5a427041eb9536 0xacc4a64169861e 0x18342e285f50582) (w 0x8461c9812083ff 0x3c202cc0590de9 0x86e02781411556 0x95453842298126)))) (q (q (q (w 0x92e039857e845b 0x290a159c5891781 0x2a2400582c5801e 0xb461a282d68593) (w 0xb5620a83b512ad 0xb762588051185d 0xb461788a9105a1 0x1e82185c867085d)) (q (w 0x86c4ed430f9826 0x2ff2190cc7f0022 0x2c24129815b044a 0xcf610386968677) (w 0x1dba19dc1c30675 0x2d7a1b4c7a317ce 0xe36465816d039e 0x1d9c39482571181))) (q (q (w 0x54403187450f76 0x71c093823f048a 0x15fc2fa8745039e 0x5ec0b6887d071a) (w 0x9e43e581731196 0x39a0bdc75704ee 0x29445c5427996f6 0x6245928b1a871b)) (q (w 0x1f3c2c387d4879f 0xf760e7853e87ab 0x204c22583770c31 0x1934402840d14aa) (w 0x97c4e543df900e 0x19c21b441f83a6 0x201c32280b51012 0x112444b8360884b)))))) (q (q (q (q (q (w 0x10b622384430626 0xc4c3258c330881 0x2a4074862d0b76 0x16e406a442d885a) (w 0x201c4a38cbd075a 0x9d4120444188c2 0x15fc2fa80791012 0x3c004882a888f)) (q (w 0x117e112888088ab 0xdb2239cc710819 0x29da23cc1cb0026 0x9d44aa42e785ce) (w 0x39a13ac809075a 0x7c459444b18ef6 0x12d62c586da8967 0xd8e01a836318d5))) (q (q (w 0x221a25bcacd07a9 0x1f6a26cc44b089a 0x11ae237846b13c2 0x26ea237c8cf07a9) (w 0x21cc1ea44db861a 0x1aec01a877689c3 0x1b6c03e874289cf 0x2d0c0a881be89db)) (q (w 0x168c2df85a10252 0x1e425a44f18b82 0x13fe28b852689f7 0xf5228ac54507a9) (w 0x14bc28a45178932 0x2b22298c39f092e 0x15041ea453b836a 0x233c28b82468a83)))) (q (q (q (w 0xa243e584a318f6 0xc4c3e2816d0312 0x145e179805306de 0x1ef428b82c51775) (w 0xe2406742c580a6 0xbcc02987bd11a2 0x151c2be87d8819f 0x13a429985010ae2)) (q (w 0x1a4c34a86710cca 0x7ec24c8b870526 0x30f4469874507aa 0x1f2c2518c7b087a) (w 0xdbc18980a90f8a 0x33c3ab82f300a6 0x326c3a240cf858a 0x1e1c05483e10006))) (q (q (w 0x1c52162ccad019e 0xe2601780551016 0xa4c1c48c730391 0xe260298ae48393) (w 0x72414581f112c5 0x2eec09383890e8a 0xe2602988da8393 0xa3c587805311b1)) (q (w 0xb141c4c389044e 0x2ecc5c88596858b 0x183432c82a3054e 0xf94328864b10c2) (w 0x25fc62483a707d2 0x1b7c07d87a708a2 0x17435d81c900fa 0x1d14271831306e2))))) (q (q (q (q (w 0x1e6409387c50f0e 0x1bd463d836f06da 0x32b406780130282 0x14c06080c7039a) (w 0x2b0c0e782c50e2a 0x1ca43dd83890152 0x1f2c31487988393 0x2c3c52e87d08547)) (q (w 0x21f462081370016 0xa9e113828f0526 0x2a464e42c58312 0x1c540548cba8713) (w 0x1bd21f2c2c5009e 0x266c47943e981e6 0x112443285a508fe 0xdec4458695100e))) (q (q (w 0x33b42538c5a887b 0xaac2bc451787ca 0x11145d4858f0892 0x1614189831d0fb2) (w 0xa9c24c816d048e 0x2a403185170f8a 0x1a142d287a711e6 0x201c49f843d0c06)) (q (w 0x9c467683d5101a 0x1ca43dd8767005e 0xf943bb87150f96 0x13c02286bb0856) (w 0x23cc054898c854f 0x1ddc38a88070b4a 0x13c02286bb07ca 0x68c3a2443d854e)))) (q (q (q (w 0xe2449f8071010a 0x1aec1538787087a 0x13c38a802f008a 0x40427d42a78eee) (w 0x1f141e68220887b 0x129c1d28c7f0cfe 0x10f43a281a307aa 0x2a405c858f110e)) (q (w 0x29b447982d90dea 0x169403887a706ca 0xde41bd837510ca 0x1a54403893f084a) (w 0x1ca43dd87670546 0xbc3e587990632 0xf943bb804f0e2a 0x11435d4221854e))) (q (q (w 0x21f2110c0530442 0x14b2151c7551072 0x20342fd89210d0a 0x1db40db8748854f) (w 0x1f4a1bacc9f0ef2 0x92638887c90492 0x13a21bcc19d0a09 0xa6c13e43a58ae2)) (q (w 0xab458943cd8176 0x7ec12b868687cb 0x1c44aa443d82a2 0x316401b8b368a0b) (w 0x14b662e87748a2f 0xf522a2c89507a9 0x81c1ea43b98772 0x82610483d4840f)))))))))) (q (q (q (q (q (q (w 0xf522a1c54307a9 0x14a425344a18942 0x14e629c83d4894f 0x83a29ec53d07a9) (w 0x15441ea420f8a52 0xed61da83d48aa3 0xef21dbc3b707a9 0x14a41e043bd8a52)) (q (w 0x82e10583d48783 0x12922aec52911bd 0x245c1ea44a58a52 0x15ae45583d48abf) (w 0xf522b8c90d07a9 0x26b41ea45919352 0x16e63fd83d48b5b 0xf522e0ca1707a9))) (q (q (w 0x14a44ed45e99356 0x18964fe83d48be3 0xf52314c81f07a9 0x14a449643d987b2) (w 0x18fe46983d48c5b 0xf5232cc52913b1 0x15541ea469d931e 0x1a862948a988aab)) (q (w 0xf52353cae907a9 0x25041ea46b19126 0x1ae64dd83d48d6b 0xf5235fc93d07a9) (w 0x26c41ea46c99062 0x1b564fc83d48d9b 0xf5236ecb2d07a9 0x24441ea46f193e2)))) (q (q (q (w 0x1c4e47d83d48dff 0xf52391c9c907a9 0x1a5c1ea4727968a 0x1d2e4c383d48d2f) (w 0x27aa3a7c86307a9 0x24a41ea475f8a52 0xbb629482ec8ec3 0x281a3b2c529154d)) (q (w 0x21341ea477b8a52 0x1dfe42083d48efb 0xf523c0c82107a9 0x31941ea44bb8976) (w 0x1e3e3ed83d48f1b 0x26323cbc90f07a9 0x14a4115479f8a52 0xc1629483048457))) (q (q (w 0xf523d6cacf07a9 0x4d41ea406180c2 0x68e0d183d4826b 0x28923d8c529138d) (w 0x18541ea47b78a52 0xaee15d83d48c2b 0xf521dfc529077d 0x154c1ea43d787ae)) (q (w 0x1ee62948a9e8aa7 0xf520d6c1ad07a9 0x314c1ea47c19302 0xcf619e83d48f9f) (w 0xf523eac87707a9 0x14a40d0430d861a 0x1f6e29489dc8343 0xf52190c5290641))))) (q (q (q (q (w 0x2d341ea441d883a 0x6ce0d983d48a53 0xf5216ac2d507a9 0x33b41ea47fb9402) (w 0x11ae23583d48fff 0x1bd21eac4db07a9 0x1d5226dc0f3043a 0xe7c490481f9072)) (q (w 0x2954202879507fa 0x25410d48218f4a 0x25405488208437 0x162457788af0b0e) (w 0x208657680c70b02 0x20b652a89210f15 0x60c14487230269 0x4d646b8ac30946))) (q (q (w 0xa2c157857b0a81 0x2a41cf882c8af7 0x31c47c8493080a 0x20b60098a7f15da) (w 0x332c09281ab0af9 0x15ec14282090c02 0x112445781350386 0x23e424987b7105a)) (q (w 0x514009813714fe 0x13c57680c715de 0x171c3d341359042 0x2ac43bb41c380b2) (w 0x19143cc80cf0f96 0x28ba067c0a9100e 0xa164ea8a570a46 0x3152067c1c3019d)))) (q (q (q (w 0x180c14280cf01f6 0x72c41581cf101a 0x31c5778821026a 0x33e10d804f15da) (w 0xcc209ac88b0f51 0x139413f41c38772 0x2c605884570542 0x1b6a10dcbcb1395)) (q (w 0x12645b9428584b6 0xbc45c42a18d2a 0x1d445ff873088af 0xb3461344938ea6) (w 0x15ee64a881a89cb 0xf3a010c0211905 0xe4c23c45c78942 0x5ec13d404d809a))) (q (q (w 0x11e60ea855882f7 0x19dc3308caf0a9d 0x95c12c85cb0b3e 0x18060e98ba08ab3) (w 0x327a330c8a90f15 0x4c411f4751815e 0xc0e1818a868ea7 0xee420d85850ad5)) (q (w 0x1674206481b87b2 0x20b612a89e49043 0x492418c3a71411 0x217c52a48418d22) (w 0x1f42bd8798909b 0x219e0c484a690c7 0x1242439c82b094d 0x5140e648759106)))))) (q (q (q (q (q (w 0x17f45184877809e 0x2206318876e8bfb 0x1aba34dc69b0d5d 0x220e368873b1952) (w 0x1e92449c07100e5 0x1882426c8af109a 0x1a043d34895874e 0x226e0c48876912f)) (q (w 0x160c44d84a703d5 0x2d9a396c72d0b02 0x2bca433ccad10ce 0x22ae14988a998e6) (w 0x21c2f18ad518d1 0x22b644d84a71542 0x25540f880ed0519 0x22b407d8bcb0e8a))) (q (q (w 0x2ed418c879881db 0x31c06087cb034a 0x251444c80f10152 0x69403880ec834b) (w 0x72c0e7889b1542 0x219c45588a9028a 0x2132076c72d009e 0x3d407e80f1018e)) (q (w 0x132c0f7801101f2 0x129c58381cb1546 0x1cb4076889b028a 0x21cc19040ed809e) (w 0x1a3c02780ed0286 0x69607b805881db 0x1ef2190c25519a1 0x2643ed472d8b0e)))) (q (q (q (w 0x1f6e04c87648f7b 0x24413584230455 0x1cb639687b4909b 0x1c523dac3131249) (w 0x1fac3884867802e 0xc2e1858c4890e7 0x202a44dc3f5081d 0xe442f148a996de)) (q (w 0x1a4c31b83ed19ce 0x234461e868f1016 0xc00481211542 0x219c1cf8071002e) (w 0x178a1c8c08d1136 0x16941f68c25108a 0x2a8434988070c6e 0x23b408548ab8d1e))) (q (q (w 0xb042f18606915b 0x93427b82550a36 0x2f4c0928207067a 0x24dc56c81cf115a) (w 0x2a8445581cb187a 0x1c400b80030012 0xf040078867073e 0x234396889b0722)) (q (w 0x249c1db82d6849b 0x23440908345094e 0xcf639680090996 0x2a8416c839f1931) (w 0x9341c8c3f900e2 0xf060808b3a849b 0x253a24ac4950241 0x125409083bd059e))))) (q (q (q (q (w 0x146e0088009068a 0x30fa26ec69109b9 0x13742b68b7504da 0x47c107426d8e5a) (w 0x13763d888bd031a 0x28a2051c0a30ad9 0x3fc1d487c918c2 0x137405184cd0926)) (q (w 0x169432d826d0d1e 0x146c1c988070d26 0x1c41de855d059e 0x10fc09088d1001e) (w 0xd1404d842706de 0x1cb412680110012 0x9b60b580ea8147 0xea634787110ed6))) (q (q (w 0x21f45d98beb1115 0x1d0c3d986b70f4a 0x2eb4213c57f0c1a 0x18e433185b508a6) (w 0x3c0388807128a 0x1f243e982f906e2 0xb5c41487eb0752 0x1c405183b70b02)) (q (w 0x4841a2849511a2 0x24008836f0626 0x1f42051c72d049a 0x28c09083b70fd6) (w 0x180c5ec43a98e5a 0x124e3478453901a 0x2bea26ec5831161 0x27b228dc1210a4a)))) (q (q (w 0x1f1424c87d9074a 0x146c24989450cc6 0xea41de88b109ba 0xdbc1898121073e) (w 0x125405180090022 0x2400888d10f96 0x1ec43ab43a58146 0x12640b6853703f6)) (q (w 0x1d143e587c5173a 0x20a41db86930ce2 0x23441cf80a3074a 0xdbc21f83130242) (w 0x1cb412680090022 0x28e008800f067a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602537183590800834570),(1,117661637238967),(11,16711803063),(12,118211594543287),(13,8892371075658583056529),(16,104576326557677773400432651),(21,111611974123661),(32,193138595101796551330933891082),(38,1085481321462358161),(44,1277980),(48,102816619053134),(55,1010265462141132823407404638274),(57,15975704609030874193934),(65,11437373171306787553299),(80,3568508561317665567577733999289327069268459530),(81,8080637790617410453655),(83,4612095878432829988886),(88,940939013525403961419945697309),(94,17780392065163277217908578819422519313),(95,282277532887434866873424109578),(103,118210050777247),(106,3166841946426044148030950735741819418986127386),(107,16711598134),(108,103366957998188231465033759),(110,138550948626488),(111,1135039051452530730),(115,157232243359766),(116,157232243359758),(117,157232243326990),(118,69823362131476081516896302),(131,1121524412870746278),(139,14905419600110310195234),(142,131953543487632),(144,13960339607),(145,3689646078158121984017),(149,2089335797133173826439968242941962),(152,1324114368627277863),(153,1324114369164148775),(154,1135030259721928784),(167,108816532097999145540321350),(169,68726725247035),(171,11806979151805337927736),(172,1085496716369961130),(173,100617193595030),(179,8597025012095827361942),(180,136355549880457),(181,1080950781651574799),(189,777501306705948848661551530011),(190,19949416053143706691321866),(191,10994736874783114616842),(192,10994736881380184383498),(197,7342448203917374709791),(199,1053944579131490446),(200,1085494518957351078),(205,15100985398),(207,132506655146159),(208,1666451723256750181),(209,842273745968218226),(210,15100796956),(211,1058470170803470504),(214,842273747243212914),(215,76171182131347188388020378),(216,1135033560404377661),(217,9298276030116445962354),(219,562999985160183839),(221,15503999127),(225,8634062633025789968498),(226,131953946189999),(228,1117006519592149162),(237,247603725700719154157431570448),(243,8892389092256384262289),(244,14430052505),(245,1117024664487215279),(246,486447589735653418),(255,1950106471165779999),(256,11289920813158069854226),(257,34456821090472030252523530),(259,100617462112370),(260,102816485367922),(261,102816619585650),(262,1040418382992457758),(263,100067639189619),(264,132505043918993),(269,136351656902704),(270,3959816221),(272,136351992635535),(273,63140865383266934065693321275441217602),(275,102816485294234),(276,102816619552927),(277,616564265231618840321659682931),(278,12282093625),(281,7859263338288086687922),(291,58830449360938),(292,623994323983066634383614730319),(293,824241198402494478),(294,950373333110866071),(304,74955503988154381854113816),(310,86447051251249275692376086),(313,96725502816238651771805737),(314,265743168031678486),(316,117578587792402862385127446),(320,5821316506247402456388216608251918),(322,131951596347447),(323,851283145722814619),(334,11585118260682304167978),(335,14020088509751536082989),(336,517973337956999210),(337,131953878859824),(339,37783175028475312430604314),(343,1139535512979595432),(345,1121528262436192337),(349,102816619290738),(353,37783175096029308653264927),(354,1117021912754938010),(355,284756435391235138336973930506),(356,1040456873416515791),(357,247614909629780805311978291224),(360,69823399137573463825432678),(362,136903627808882),(365,10551947467966604615705),(366,69823841881953629843873951),(368,1468220762757857351),(369,1468229558850879559),(370,3579082731499056414794),(371,1085494517682487497),(374,8670987648570161209459),(384,8412701699742960402574),(385,127008157278374),(386,75264487744112170787610739),(387,127007083249801),(388,8670996655769617293516),(389,3579082731498653745226),(390,8671010171516301705330),(391,8486511163792654278743),(394,7017998479299053705295269300813850),(399,335),(400,6751778579394756599834),(401,262473514573408822846990909450),(402,12175328519691929477130),(404,1058459725644046478),(408,1053962723422486682),(413,68915524023598193443070102),(414,69823546707022453740454039),(417,563003285641297949),(418,113813212414094),(419,121510666289355),(420,129207784546474),(421,111611974221965),(423,1058470171273437386),(424,130306826453197),(425,8154384215269987958920),(426,963870386419859479),(431,1504246261309063238),(432,1504246261309063182),(433,827030392408698227366784393233),(434,1504245711217672206),(436,70730425516595134570651674),(442,76170370343981556345069594),(444,32947139636544433706827810),(449,1026944424327389391),(451,70730204169238078947467406),(452,10402127886),(454,53171148235782918548197830368667328537),(455,8892344068353730928655),(456,14161600663),(458,1058472916629209118),(460,1080987069898670224),(461,1139531114798727325),(464,247615514129579597174357114890),(465,34712057819312087065533747433496526225899220492322),(470,491576),(471,12470404365078758055954),(472,12470512453668838203410),(474,118211795902578),(475,120410819158130),(476,120410953375858),(478,117661972979827),(479,134704805863539),(480,86446498119166138905780246),(482,247616118444883924500303011850),(485,563003285641232413),(486,11585118278274758623263),(487,9298240006267967332527),(488,14832820437),(489,1441290435331063856),(490,71032915325062643820626034),(491,109413957820530),(492,124259378307186),(493,1103511116020621519),(494,11878719513),(495,123314123386406114666496025),(498,8375673092609590755485),(500,136350113407004),(501,12618036865563303231567),(502,1540279456911474710),(503,1540279456911376406),(504,1540278906820018198),(505,247724370334785558),(511,972895731106496535),(518,123314123386405014953541657),(519,118761685901495),(520,129206173704365),(521,1026944424662982860),(524,8412728729038447386839),(526,1013430327111262322),(527,3154452505),(528,1026940026482163865),(530,50032745373715),(531,39881383583952394402720068690694766626),(534,66196436693305054948745230),(535,1558296054712647754),(536,986406529787338927),(537,3394610782210705539094),(538,1558296054712582170),(539,1558295504352788506),(542,52174531574135881641439197620817240110),(544,2535548817783202245163791342084122),(547,2250768520160596975641),(553,136349106012207),(554,129205167054999),(555,113812741693455),(556,123315045737123898500644930),(559,8523229028602338467990),(561,2515266406971510306941989988876316),(565,616563963442912835274760495218),(566,1121499123901980838),(567,1017933926738837618),(569,16617317561419301641822435184342130698),(570,563013731606028348),(571,871585959134056323021737304151),(572,255041945181199821217583996942),(573,10551974491763392094230),(574,12618090910408166268998),(575,12322861933837510909966),(576,2914801762269296582678),(577,8782991532627495134653923331399694),(578,1012721393541574235948121702410),(579,43433863667734),(582,193520556802136),(583,270241818246070289),(584,193520556769360),(586,15101190295),(589,194620672491619),(590,194621209362531),(591,194621209395299),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(600,389297983337239243640005395210731258036242),(601,1040432681274695731),(602,15100739608),(603,1058472919313989746),(605,68915708536074926610923634),(610,1080990919330308294),(615,224307419086888),(616,1058466322915647630),(620,117269494288334069109948482),(621,1116980129030430768),(623,1117020816129196200),(624,1032479775902164654429017956383),(626,1117015867454496920),(627,1117005966949474319),(630,1080963976328306711),(632,86743637538542289527496718),(636,1058455326389821582),(637,1013393482733314071),(639,623994626214584615929455706284),(642,83016886444082),(643,1121524412602171542),(646,10604216350),(648,8670987640872774353070),(649,1135039063399415980),(650,124258908258418),(651,69520835506133846053937167),(652,1135039063399170220),(653,132505044115607),(660,968391028141899890),(662,1080977169930641423),(664,97863179329587),(666,111833718681875605451677746),(668,134705409581170),(669,8707921672960638025775),(670,124808731189362),(671,3691380761),(672,134155586650226),(673,134154512908402),(674,1062978720179241074),(678,1675403390463148084),(679,112443752373284640605503538),(680,139104933027954),(681,1121520566325100658),(682,1121520564580032626),(683,517972787932479526),(684,503677388511103849106479279673196870467618),(685,1117024664621293736),(687,1017933926604423282),(688,1135043461982617780),(689,136901748514985),(693,9298276030116244635762),(696,842273746773524594),(697,63140865388218089759925032312006836290),(700,960756330244797695202607726626),(701,517963990832963606),(703,432),(711,1751936541212688394),(712,623996741871657937073956601970),(713,1769950939722170378),(714,1787965338231652362),(715,14315123789751604543522),(716,2312442301262406305528384630046738),(717,1823994135250616330),(718,1842008533760098314),(719,15089887040847405711394),(720,3449143),(721,3481903),(722,3514655),(723,3547451),(724,69822218379288214724108314),(725,554660008236435892330417995916),(726,1139534964968824946),(727,3449113),(728,3547417),(729,128658095661223),(730,188030850195478),(731,3416349),(732,1058473471284658290),(733,3383583),(736,1121520566459342962),(737,7932942225992777457819),(738,3547423),(739,76171182131349937167130738),(740,53330340937759),(741,14794739135668052885538),(742,3187043),(743,3187015),(744,8633787858466026315806),(745,3186983),(748,11031603344631304355874),(751,270242369075757070),(752,463901001343385614),(753,1117015867252736089),(754,3547439),(755,118761685909711),(756,1062978720179503218),(757,157786428899408),(759,3383607),(760,1040433780786192499),(761,23878351220449002249248790),(762,3547447),(763,1121496924475826326),(764,932341891634380959),(765,32989308665882),(766,2332717292293651395036583345496090),(767,13208332681418425950255),(768,59485042147181789892837731798043901986),(772,270242369075724302),(774,3547457),(775,14647165200672710262850),(776,1072086299601816100144589037582),(777,3318099),(778,1121516718168154226),(779,1288077325875011610),(780,15052993570294320398402),(781,396364600662482975),(784,12618009843415447429145),(786,102816686727282),(787,127005405601937),(788,614090803705735665615608791154),(789,3514703),(790,9187460451637516640371),(792,7896134288640320413774),(793,96768164479022),(794,3383639),(795,3449175),(796,3514711),(798,52174511276858908223245567086349860904),(799,8338914727845095194738),(800,3357676757270472679438),(801,534855082268526168386226962446),(802,3514715),(803,1085496717980950733),(804,1585335794821455960),(806,3514721),(807,1040451374918820039),(809,11585118278274758623261),(812,837770147146154099),(813,3449191),(814,3481959),(816,8265123215508995792923),(817,3416427),(818,3481963),(819,122106119917489475364913186),(820,53332421484570),(821,100617260548239),(822,11437373169657520209951),(823,3416435),(824,3449203),(825,3039585),(828,35365286459720864111280180),(830,175925820325917),(831,481935743771099215),(832,1135043460169736285),(833,120410483581133),(835,52174349017582079009859655311515041832),(836,1950089428668399638),(838,563003285842821151),(839,1425454),(840,128104850071694),(841,420),(842,424),(843,1017933376915914866),(844,2914918868503522131982),(845,8264825971336050040848),(846,76171182131349938308202610),(848,837770146072354931),(851,75263971167721363864731762),(854,8043708243432174264408),(856,1139547610090455154),(858,129208187412594),(860,120411020517490),(863,1099002566443196530),(868,846779546565165170),(870,1139534962686836850),(874,1121511768487010418),(878,53801811172330366824841242),(883,138550948626493),(885,9298122869241979609168),(888,8670816494190054449266),(895,986407080079573106),(897,1139531114798792861),(901,31133418919791602167889937),(905,8412701704137785655410),(913,1139534963089514610),(915,9298176929482153582706),(918,229),(919,113813011087511),(923,1292580927314640918),(927,8634112154473641828406),(933,1032495794575179479632694444058),(935,1058472919582457970),(936,409870999954382877),(937,767611684168065468537604784168),(941,9150666051479267893455),(942,65889777844154731103141898),(943,6936818044912748806259),(944,1099007517198532722),(946,981902930159517811),(949,287),(957,71032472508611137922777203),(958,9298276030114566692978),(959,1040449723973427314),(960,990912328974811250),(966,9335110950026084720754),(967,571997215002210520882378014834),(971,842273747041992818),(975,8634062632476034154611),(982,1058473471284396146),(984,842273197286178931),(986,914299450343252050),(987,119861331779699),(988,986405979695562867),(990,968376186748395635),(992,37783138157505163081015310),(999,1058472920455127154),(1002,1040451924875460722),(1003,623991298790492225148673056790),(1005,981902930159788147),(1006,125359158403281),(1007,127008090284185),(1008,2629919),(1009,270246216292581401),(1010,4612122917624391098416),(1011,113811266068649),(1012,1288079525166702614),(1013,1085492868750647503),(1014,2941215),(1015,252227969492369422),(1016,102816283074587),(1017,2072816),(1018,253),(1019,8264979067335235330075),(1020,9150593986187708997784),(1021,8338910223695779127410),(1022,14497276047),(1023,120410952818802),(1024,3383599),(1025,1585320401054597151),(1026,1585320401255915597),(1027,428),(1028,2080587798),(1029,2080555022),(1030,413),(1031,3579064711049407315990),(1032,136349105922095),(1033,6510280784),(1034,11843327642267988451354),(1035,96217939001497),(1036,72538648572195291275821096),(1037,8338941751643963318386),(1038,1058466873409683663),(1039,131953878859837),(1040,2028481147634192094949027329753098),(1041,114363102445719),(1042,8523422700980246069390),(1043,8412692695292820635790),(1044,1026937277300465809),(1045,1058448728514674830),(1046,175934276608059),(1047,11142297321521979711530),(1048,6937391256114866212516770131591240),(1049,1080983767806124125),(1050,2072824),(1051,1734183115005848895502),(1052,131951864815675),(1053,1288079525166702606),(1054,96218407903247),(1055,8412701700842472407194),(1056,8597209658031483486350),(1057,127558852591791),(1058,1013423728900579470),(1059,282280554095039643588122443794),(1060,968374535870169230),(1061,4612167936026800947247),(1062,9187523502030688821363),(1063,8634058129426230091926),(1064,8634058125027915120782),(1065,1771099123350428139534),(1066,10551974489564368805902),(1067,270248416993689626),(1068,118209782366383),(1069,1771099121151404851214),(1070,132506184548448),(1071,1080987070233772121),(1072,436899747295887408),(1073,74961444114485487694438425),(1074,3481935),(1076,3416379),(1077,1292566082363932698),(1078,1040449725382910154),(1079,113811735699610),(1080,8634058125027579388063),(1081,8412670175645416013854),(1082,188572754444368),(1083,127005338452127),(1084,3247018808625449869326),(1085,100617260753046),(1086,491568),(1087,463901001410535438),(1088,8265105228602035347534),(1089,8264961083726608728111),(1090,3416445),(1091,14315123807345938333762),(1092,1135006073687965820),(1093,6510313552),(1094,986391133402873998),(1095,1080965627676819609),(1096,932341340804694166),(1097,15975704552955713871886),(1098,103367400765086945107173401),(1099,1135043460573380701),(1100,3416411),(1102,1085494517078286505),(1103,1044962120432017583),(1104,1040432130981970062),(1105,8486484121853924925523),(1106,9298140911124588765262),(1107,8389001245),(1108,936862535234347030),(1111,1135030266030686301),(1112,1080987070167130256),(1113,127007553347726),(1114,175925618925585),(1115,120410080493651),(1117,102816753819802),(1118,1053945129088696474),(1119,16616688732438838410733783526651584522),(1121,264949393987766175309473579026),(1122,11142315338119445266446),(1123,824250001340702771),(1124,136349642858551),(1125,1117021362932006955),(1126,1441220604195102737),(1128,1058466322848465038),(1130,96218408665131),(1131,1058448728581857422),(1133,96218677321870),(1134,11585073225236054728730),(1136,132505044328590),(1137,481918149437308975),(1138,986391134678106271),(1139,1058466323049865370),(1140,131951059410991),(1142,123708951281806),(1143,113810661957786),(1144,1040449725315760270),(1146,1058469622188753101),(1147,968389380955103382),(1148,14430126247),(1150,936862535503962271),(1152,10551947485560669921311),(1153,118211594494102),(1154,120410617782426),(1157,136351858401432),(1161,1085463728604979342),(1162,1139513522008613021),(1164,1058466322915647686),(1166,1026938926769234065),(1167,1040449725517127830),(1168,50583642456090),(1170,563003285842837578),(1173,175930249510941),(1175,986391685037965471),(1176,7505387856700126030729720984199195),(1177,12618090908207934595091),(1178,12765709902292852490266),(1180,1139539913509396685),(1181,936862535235395729),(1185,50031738740758),(1186,416),(1187,68725987016733),(1188,12282306713),(1189,68725987041368),(1190,1288077325875011598),(1192,517946396431958042),(1193,8707921672962785788108),(1194,30790016974870),(1195,14497276114),(1196,13960339658),(1197,118211594543306),(1198,15089999657227509891106),(1199,109412078534798),(1202,13356171447),(1205,53332488609809),(1207,127008761307319),(1208,32989308600346),(1210,3652689537967054798858),(1211,1058466873409683661),(1212,8670983144970466771151),(1213,14430126223),(1214,1040450275608510671),(1218,1526756559844163594),(1220,8523422707028097401039),(1221,940939013525403965817992208413),(1224,9298240006267967471818),(1225,11584825526706189361181),(1226,8412701696994047139994),(1227,252563344724350999822212415498),(1228,120402764980251),(1230,76171182131347190535807180),(1231,118761684885527),(1232,8389091376),(1233,118211594076303),(1234,1666456664415027250),(1235,100949106403997718168330257),(1239,1044962121573015718),(1241,1504253408134668358),(1242,130305953980587),(1243,1378133375638200343),(1244,454634856505781752285016908601761049657410),(1246,127008761258150),(1247,9297870661063897899023),(1248,1135043461982617789),(1249,1585335794821431325),(1250,127008090284182),(1253,458800),(1254,827016490278240970144882221073),(1255,1035915336006549520),(1256,1026942225773822109),(1257,9298086840444423774296),(1258,127008090284191),(1259,118761685852343),(1263,1085496717980852429),(1264,1121521666105204940),(1265,106394770266968805148909648),(1266,175930249535544),(1267,75264229494199290384801945),(1268,175930249535536),(1270,63779392733266),(1273,1288059732078313497),(1274,1022662088029662530512739385375),(1275,4026982425),(1279,13097638680886774136866),(1281,1058466323519676623),(1282,13651153627726985224245),(1285,76473708738656327737770163),(1286,129207314809039),(1287,120410617364573),(1288,282280554205729115229634494482),(1289,113808983597131),(1290,113810125045910),(1294,127007486197935),(1295,13355924648406880313355),(1296,127558852665510),(1297,127558852665527),(1300,13208386729564038815782),(1301,9298086833846011830353),(1302,1950089428668301334),(1305,8375664079363223412878),(1306,118208171557006),(1307,29058629680),(1308,16980033590),(1309,1080978821413699752),(1310,16174727222),(1311,1490998),(1312,63779392602162),(1313,1026938926433222798),(1314,819742553087066140),(1315,15089733922307694649371),(1316,1711543788650594357),(1317,14315123789751940145186),(1318,14942272563556993196059),(1319,7600761199081552486428),(1320,175925820301337),(1321,14905419600110645796898),(1322,6510313560),(1323,127558852731055),(1324,1058449279075868826),(1327,109413152407694),(1328,1040455770481967273),(1329,936862535235526815),(1330,1040432681274695830),(1331,8670987648019868508330),(1332,8670987648019868377263),(1333,8043708259925788049435),(1335,16979836958),(1336,12349530255),(1337,118211460325521),(1338,8892339564757392293904),(1340,16174530590),(1341,1294366),(1343,118761685827751),(1344,8265082711149895884847),(1345,16711942240),(1346,1950085030084952078),(1348,1040455773166624934),(1350,26391433527334),(1351,11437499272096421175334),(1353,9150666051479267508390),(1354,128107534688406),(1355,76171182131347190535766170),(1357,15503999119),(1358,127005942538399),(1360,1753174),(1362,127007553347743),(1366,927828394320977935),(1367,12322888959833724805134),(1368,12765628834750780792858),(1369,1008892086827352125),(1370,1135030261869445181),(1371,1080966175754780699),(1372,1085496717980688557),(1373,100954161410918086504693774),(1375,68723436568618),(1377,11812593834),(1378,102816149790893),(1379,15100788766),(1381,1040445325658235025),(1384,8043600154838469697559),(1385,1080983769818849307),(1387,121510666354899),(1389,1139539913509134509),(1390,34456821090474779031592970),(1391,842269349196808334),(1392,1080977166776803345),(1393,1134992874514653275),(1395,9150634525731381903510),(1397,12322906976431257542726),(1398,118209245339802),(1400,118210855952538),(1402,1139513522210095274),(1403,127008761053359),(1404,96768768680081),(1405,11812593815),(1406,1085496717980590253),(1407,31133418915283601272782865),(1408,990912328639144093),(1409,13355929156955920621615),(1410,9298140884736309698590),(1411,1121523315976298665),(1412,101167352111263),(1413,114363102257303),(1414,9298240006267967209642),(1415,136351522848936),(1416,13355924648408021327914),(1417,124806650757288),(1418,8412557571359201657000),(1419,1288061931101593614),(1420,8265069173412978876431),(1422,990912328102273181),(1423,68916852234211894783967389),(1424,8412557571909225906343),(1425,127558852731046),(1427,120410617364555),(1428,1040432681274720431),(1429,120406858768467),(1431,11437499272096421175318),(1432,8375664084311025746090),(1433,1085492866602901679),(1436,69519064483545852848431127),(1438,3948013091778682150929),(1440,1117019163639275559),(1441,11437373169657520111647),(1443,8892393620597304860721),(1444,175925887426585),(1447,927841588997636144),(1448,9298140883638609731611),(1449,1288072927291629590),(1450,252227419736555537),(1451,1080977170870165519),(1452,96768768680078),(1454,122408351372412926619615298),(1456,747805852612901954708832616486),(1458,136904701304985),(1459,127008761307311),(1460,1040432681274704047),(1461,8389091384),(1464,127007553347729),(1466,1053956124741853350),(1467,113811735838895),(1468,1085468127255675049),(1469,14351864159359312584731),(1470,1085496717913841871),(1471,1085496717511073962),(1472,1080990368231252039),(1473,792729753094307879),(1474,10884029392041627942946),(1475,517946946456313882),(1478,117570471175457090184601610),(1479,14020088509750865256508),(1481,503638508409663170661393010583121042931746),(1482,122406174417886809864421391),(1483,7870322672225898957079418149060642),(1484,1117016414861123641),(1485,111829881547431942942285874),(1486,517972787932512298),(1487,15054155509445018583078),(1488,7261357683982152086525294183497762),(1489,2028404384168196360188290884845583),(1490,9298140897930449190966),(1491,12987624833858474352732),(1492,222849156487367541195838472202),(1493,113811266068646),(1495,9150553435097082044446),(1496,127007485984943),(1497,175925551767569),(1498,1135020366264647741),(1499,108202661326189092844003375),(1500,247611886577249404253492232223),(1501,113811198918822),(1502,1135043456008986717),(1503,131952066830360),(1504,1080987069696835665),(1505,1121523314097250473),(1506,3758481425),(1507,109412029908202684592807978),(1508,842269349196734606),(1509,136351656902713),(1510,1139531116342124698),(1511,2028404384168011874736454016057359),(1512,203417369329699),(1514,4612122917624860860447),(1515,127008761258153),(1516,1441288229864570927),(1517,9298140877039728304144),(1518,138554572505149),(1519,1080983767805583387),(1521,50031738740750),(1522,8043744286519219970071),(1524,1441290435331063864),(1527,8043618185727237677083),(1529,8892357580805170086086),(1531,13208332681419566997542),(1532,2312442299146564760276648040136722),(1533,123616354661145993307029538),(1534,1026919682966642856),(1535,108203104088588605979025455),(1536,1080992565912002603),(1537,86447494243346119557873678),(1538,131953476337832),(1539,7600878292671192621082),(1541,1117005966950015057),(1542,1135039057962475613),(1543,106394770402113085169074273),(1544,9298122867041077305433),(1547,8670987648569691291822),(1548,481918149437284378),(1550,9298140900131283918875),(1552,1085481322938507406),(1556,16644972668),(1557,68917073739274662092333259),(1558,1040450275608486038),(1560,1072128614883428874845017071630),(1562,8080367511959618904086),(1563,131953073455164),(1564,8855328947281171587153),(1565,8670996655768945770638),(1566,1053956124741918895),(1569,2031841),(1570,118211392823450),(1572,193520556802128),(1573,16174923854),(1574,100954161428869262558674958),(1575,5821299173575732111562174269464602),(1576,16711794766),(1579,131953610391609),(1580,8486322008206566809616),(1581,127008761372847),(1583,86447051359343370377486383),(1584,1080990366620311591),(1585,353),(1587,3800385095994014294027),(1588,48384350666774),(1589,1288072926217814033),(1590,1288055334031769617),(1591,8523382168583667310797),(1592,123615100178952994213257226),(1593,1450044),(1594,481917599077490714),(1595,1548336),(1596,1441288230401441847),(1597,1053962173465280654),(1598,1139531115805499549),(1599,1040455772025577647),(1600,517964540790104090),(1601,12765664862997775466522),(1602,136354541535248),(1603,1117021358166696035),(1604,1080966172868272179),(1605,1418681715068755994),(1606,1116992773347270679),(1607,1288055334031802385),(1609,11806925115755695177784),(1610,343),(1611,1139513522008703133),(1612,47834259308566),(1613,47832447049754),(1615,43433863667738),(1616,157240564899862),(1618,359),(1619,53332421509149),(1621,2312442300355490579888528234397719),(1624,68725987041360),(1625,1026924631440031901),(1626,7018293144695921571928420030791706),(1628,123314123386405015691821122),(1630,68725986951197),(1631,463919145969901590),(1632,247724369865023502),(1633,1058448728514699406),(1634,8634058125026035843231),(1635,12322780866295170981919),(1636,842273747780182166),(1639,98410317701146),(1641,91277847448039477437923375),(1642,596756014607177867081553363110),(1643,1080977171944816662),(1644,2028481147634597968372238003617802),(1645,9298167939323516395550),(1646,131951059468335),(1647,702640715096104976),(1648,1062978719843836079),(1650,8523413677836462317741),(1651,1116971875579453455),(1652,1932087675817869326),(1653,14905446625006609326090),(1655,9150639029324297617450),(1656,9150639029330203533354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564744,get4 s2564744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9603884550781 0xe943478c6d0d75 0x1c4440385a50b12 0x241b782d30666) (w 0x26c05183bb0022 0x4821d2c071049a 0xb4c16783a5073a 0x31221cec0a30776)) (q (w 0x192c1d2c6af17b6 0xdc4405880d0066 0x1c428d868f0242 0x28c1ce85830b16) (w 0xf063da836e8753 0xdbc1b883130615 0xc2e00480110242 0x1c1c38283c10e2d))) (q (q (w 0xe742c585830752 0x28c0048011073e 0x1c14492850c873b 0x1eec66c43a98e0e) (w 0x113405c80b50e52 0xfb42da842f086e 0x1c440386390c8a 0x441b783130752)) (q (w 0x26c1ce81050012 0x16041cf824d1542 0x16043cc87a50146 0x26c1ce81050422) (w 0xc2a1d4c24d0146 0x1e543e983c1889e 0x8441cf83a90f4a 0x26c051839d020a)))) (q (q (q (w 0x28e047809b849a 0x1c1c3828b050615 0x75412d87ee8423 0x1b843a386bd0066) (w 0x26c047810a873b 0x1cac3df88208217 0x1a3422686e10ed2 0x2024212801d1026)) (q (w 0x1e94038830b1016 0xe7c108879506e2 0xc4c0858a730726 0xfe4051800906de) (w 0x29cc1c987f30136 0x2342051c10b0136 0x26c1fc80a30012 0x26c1fc872e8147))) (q (q (w 0x1c4136868e8217 0x2108c8070b4a 0x24c400e821900d2 0x202c40489ed0a6e) (w 0x1c6439987410e7e 0x251433186930ce2 0x1f2446a84ee8003 0x2eaa034c9450cc6)) (q (w 0x9b636c821987ba 0x9b424c82190dad 0x129c544808f00d2 0x1c400482110002) (w 0x3c5448313073e 0x93405184a70216 0x22a2000c09b0772 0xfe403880010fd6))))) (q (q (q (q (w 0x6396809b0766 0xfe400088291045 0x6396809b0766 0x7ec0b687b10df9) (w 0x19c4331853709de 0x1c3434989450ba2 0x2a2400086fb0e1e 0x42c189843f001e)) (q (w 0x9341cf83b9094e 0x1c52000c0a30136 0x1c5a034c2550ada 0x1a2085c9250b06) (w 0x4bc5ff8243099a 0xc4c1b780530d1e 0x1c3c1cf83bf0216 0x196c2bf85f50e0a))) (q (q (w 0x1fac2f340698d26 0x1c343888069076a 0x26c1fc83f500e2 0x93437d80010146) (w 0x21ca034c72d0e0e 0x26c1fa85e7076a 0x29fc544410b8e5a 0xfd4034810b094e)) (q (w 0x1a6051809b07f2 0x1c4405802f18f5 0x1a4051800107f2 0x2447640018136) (w 0x6000809b07f2 0xae1a580f50055 0x2b5a034c0930001 0x2a0c3d3409b8872)))) (q (q (q (w 0xdc443a40a3892a 0x2a842f1812107da 0x42e24a839f00e2 0x28c2c38001012a) (w 0x86604a80008423 0x3c1a2833d0665 0x936008800100a2 0x1f1c370812f07e5)) (q (w 0x1c94213426d8e8e 0xbe4474826d0ec6 0xedc2c082d71052 0x1baa136c72d06e2) (w 0xef42c088b101ea 0x382136c37104da 0x22c4086806d18ee 0x73c02e811d0056))) (q (q (w 0x1a3c5ba8bab15be 0x1c41b6810b04da 0x3c04d80a3092a 0x934008800100a2) (w 0x864199843f0422 0xc9c1dd402b80d2 0xf04367405d85a6 0x18d41f686211822)) (q (w 0x16044f18a3f0c96 0xcb41b683710216 0x144008805d0056 0x1c405182191542) (w 0x21c0348001073e 0x3bc1b7402b8002 0x6000802b0722 0x1cb41fb8417104d)))))) (q (q (q (q (q (w 0x1cb44f089568057 0x15fc28b8a8480bb 0x2e9439d4069951a 0xb5a04dc6df10c6) (w 0x1cb421040a38e5a 0x42e396838281df 0x209a086c72d0825 0x1cb42c842118e5a)) (q (w 0x49639681248433 0x1f72126c72d13c1 0x1cb44e8426d8e5a 0xbe6396862885af) (w 0x2092185c72d1485 0x1cb441f433d8e5a 0xc063968300868b 0x2c521a5c72d0fd5))) (q (q (w 0x1cb459043838e5a 0xea639687128723 0x2fca1dec72d1329 0x1cb461543bf8e5a) (w 0xf7639684ba8783 0x2c7a1f9c72d0f1d 0x1cb465943f58e5a 0xfe63968bfc87ef)) (q (w 0x3352209c72d1239 0x1cb44c444178e5a 0x109e3968b328843 0xc3221bc72d1875) (w 0x1cb4164430d8e5a 0xcee396833a8593 0xf52184c72d0611 0x1cb423543d58e5a)))) (q (q (q (w 0x106639684188873 0xec2226c72d1081 0x32641e1806b130a 0x202400e82df197e) (w 0xe4423643b19016 0x272a1c8c11f04ca 0x4616446b8476 0x161c3b3449392fa)) (q (w 0x12ee1268492892b 0x14c5d885251165 0x279421e89e8899b 0x280c1df443d8536) (w 0x128432383d4877f 0x124c17883be87ab 0x113c17243bf865a 0x6ce1dc81b289bb))) (q (q (w 0x108224ac4950ec5 0xf66250849307b2 0x84602982f30421 0x492277c0530615) (w 0x6243918adb14c2 0x68a286c4a10b8e 0x78c0e54517818e 0x137620284dc8a37)) (q (w 0x21b2292c2991325 0x3aa2aec49304da 0x18342e282c1107a 0xb3c1dd82188b23) (w 0x162426282f914fe 0x161425b84a10b16 0x4640098a92859f 0x15142c584a10a32))))) (q (q (q (q (w 0x162425082cf0692 0x193c10c41198b0a 0x8662c282cf0b12 0x86416982f512a5) (w 0x1a72167c2cf0942 0x13d42c282d30b16 0x46610c8119059e 0x86601d80b901d1)) (q (w 0x146a167c49518e1 0xab41ee44f58272 0xf7228dc691089a 0x158c09243e587ca) (w 0x36e06d86c88a8b 0x16d607387e10579 0x2674196834f1419 0xecc1e88442869f))) (q (q (w 0x171e0638a3487a3 0x4922e8c04301e1 0x6246618adf044e 0x181e028830a8bcf) (w 0x39a310c39314e5 0x7456e462990d6 0x185c4a682451686 0x18d624a85c50bea)) (q (w 0x193e42f894b0fa5 0xb64178861b1541 0x74410b859e8c37 0xf7c4aa83ad083e) (w 0xf7e24a825b0a7e 0xee435c88f50219 0x1e6444b82e4821b 0x14242f483130f4e)))) (q (q (q (w 0xbe42c1811905f2 0x100c1cf83b90ace 0x1f3c202830d0b72 0x100a172c9c505ee) (w 0x271417b84c50a7a 0x11ac39e861085f3 0x121c01f81bf021e 0x125434a85a30afe)) (q (w 0x125401e858e861b 0x327c0118b8c807b 0x1c419e4509892a 0x18d2346caa10bd3) (w 0x202c2bf89cb0372 0x29340734691810a 0x16043e9469d892a 0x1b3e08186b68d93))) (q (q (w 0x102400e80b5132d 0x15ec40588091932 0x21ea2bdc495074e 0xe442a246d98416) (w 0x10bc245835e8a8b 0x1c3e07984768917 0x1c82389c0f91781 0x1cb6087811517ee)) (q (w 0x1a6a187c30f0f05 0x1a6e37589d306f6 0x1242190c3210759 0x2a42f3440b8816) (w 0x1bae4a68617005e 0x1cbe092838315e9 0x12da399ca95135d 0x20cc246476385ee))))))) (q (q (q (q (q (q (w 0xb9400787628ecf 0x1d8e42888f085cb 0x146a3b4cc5f0ee9 0x1da43478bc91942) (w 0xb6c35b86f30992 0x1dfc3a182f718d6 0x1dac3ba87110db6 0x23c04a800f0ec6)) (q (w 0xbdc3ca80710012 0x5b464b400f85ca 0x1f4c33f82471066 0xb6e3ca831909ba) (w 0xb6c3d2841b0fa1 0x1f2417c84c5092e 0x100c1cf89c505ca 0x330216dc2f7001e))) (q (q (w 0x1f4421186db11d2 0x14c028868f0e22 0x1dd419e8413005e 0x271420183b505b6) (w 0x1dfc17b8743001e 0xb6e40f83ac801f 0x64c0a88bcf162d 0xb6c15185a503ee)) (q (w 0x1c9440385fb12e2 0x1bcc3aa87110f66 0x18f2151c495103e 0x169c15f82bd02a2) (w 0xd7440942db8c1a 0x202c42f82f998d2 0x1e943c286db00f6 0x1bcc07f8bc086bb)))) (q (q (q (w 0x155c11e83f08827 0xa8e55b82a28837 0x62e21b818b1231 0x168c4628ba31519) (w 0x121a262c4950d2a 0x12643e444dd80e2 0x16f443485248a37 0x1c441ae87748a4b)) (q (w 0xb7c4d9888a86bb 0x175c65c813106e6 0x2dc17c859b0b3a 0x18ac24388091016) (w 0x11ea31ec495100e 0x96c45a447b8a4a 0x1d8e1cf89a48a4b 0x1d9a039c02f00e5))) (q (q (w 0x9ba3b3c7a510be 0x1b22358c6b10d9a 0xc41c046cd8536 0x183c5c6862f0432) (w 0xc624a844b09b2 0x16521c0c4951185 0x12542cd444b892a 0x166e24a859c8b2b)) (q (w 0x118a242c4950909 0x12544434463892a 0x183e24a86188b3b 0x164a2c7c4950b1d) (w 0x12541114593892a 0x186624a86788447 0x2932317c4951371 0x12545234679892a))))) (q (q (q (q (w 0x5f624a817c8ed3 0x2d72095c4950255 0x125422c477f892a 0x1e0e24a8b9488b3) (w 0x2dea3c7c4951719 0x12541d147b5892a 0x1f3e24a8ba88747 0x80a2b9c4950ae5)) (q (w 0x125405e4203892a 0x184624a8610817b 0x27d2206c4950819 0x125445f47dd892a) (w 0x28624a80a08fc3 0xb2a3f5c4951771 0x125465c42cb892a 0x10624a80408fdf))) (q (q (w 0x1ba06ac49501a9 0x1254627406f892a 0x48e24a81229043 0x11021c6c4950719) (w 0x125413c4441892a 0x12c624a84b084f3 0x11ca26cc49509b1 0x12541d84473892a)) (q (w 0x12564a586c88763 0x1b26281815103b5 0x1a3c6308a2d0afd 0x6640ed48238e86) (w 0x31ac5a489cb042e 0x4bc09680cf0e22 0x1ecc12182411046 0x16943ba87c30e4a)))) (q (q (q (w 0x17d44068603100e 0x4b63a1825b0afe 0x15045f485510fa1 0x1adc0f8849701ea) (w 0x31845e2823f097e 0x1c4416c80cf0d1e 0x4b403880790802 0x180c3a187c304b6)) (q (w 0x196c2bf85f5101a 0x36c3cb412d8d26 0x215400e80e681b7 0x18342e285b10142) (w 0x1b6c24688c90ca2 0x23c224805d0e86 0x110c48280710132 0xee439287b30752))) (q (q (w 0x123202ec6b9080a 0x16bc325809f01a6 0x1f8c4f985bf0b76 0x94a04fc25b00f2) (w 0x1f42050c20b0132 0x1bcc04f86db0c2a 0x1e9402e80a9018a 0x2843a186b9080a)) (q (w 0x1c4202ec3b911f2 0x1763ff805d0b8e 0x17422184190d71 0x2a4404409f8772) (w 0x27e038809f0143 0x27e04f80950e21 0xbdc069c10d0945 0x27c37f84031036)))))) (q (q (q (q (q (w 0x4b202ec3b900ba 0x72a04fc3d705e6 0x1f42086c68f039e 0x1e3c243412d8b12) (w 0x1a3c388887f1496 0xacc1ad882b01f2 0x113c65887c91492 0x122c3e9831b0632)) (q (w 0x1c943d984950b02 0x1f0c3ba87a50f2a 0x221440386450c56 0x1742bf860d128a) (w 0x27c3a186db0fa2 0x3c3fe83d70026 0xff416c839f05e6 0x27e096805d0802))) (q (q (w 0x1a3a0ccc35b01d1 0x12543e842118422 0x4b43d2809f080a 0x31ea04fc05d0f2a) (w 0x1b6c12d882308aa 0x23c0088009001e 0x1d0c04f807100ba 0xeb2004c35900c2)) (q (w 0x25540f880e70fe2 0x33c388809f00e2 0x27a007c8070b4a 0x1d0c0078285011e) (w 0x1b6c0458710801f 0x1ecc3d283df090e 0x1c402e87950e4a 0x3c3478743013e)))) (q (q (q (w 0x1f442c480090eea 0x71404b8cd6801f 0x27c0388009001e 0x3e0a386588013) (w 0x3a415f82770379 0x15fc2d2860d0bca 0x1cdc30b405d900e 0xdc4445409f810a)) (q (w 0xace042880a84ef 0x62c4a683710bd5 0x1b8c65e87168317 0x2143a1431b8e0e) (w 0x122e0fe824488ab 0x26cc204840708c5 0x1a54432888b1006 0x110a231c80d0c96))) (q (q (w 0x65c0be448d8772 0x5f618c8b1109d2 0x327a0cbcca51451 0x18426e81a30152) (w 0x18224ac68f0eb2 0xbc46b868f007e 0xa4c1d644dd81d2 0x1ea44578c4889d3)) (q (w 0x17e02f837101fa 0x1af40ea80370c11 0x1a3c002812700be 0x24c3bc88d70ae2) (w 0x82c47280170576 0x137438b400581b6 0x182c2dd864d000a 0x6a405482bd0c06))))) (q (q (q (q (w 0x61c37887970526 0x9c424a4005835a 0x16d403886d880bf 0xa2c3cb82930152) (w 0x99413488890306 0x82c31282550fb2 0x1594200405f80be 0x16cc1eb86bf0ff6)) (q (w 0x99444480050ae2 0x145c12a87d904d2 0x189402f87170126 0x1e24608870a800b) (w 0x17e3c486e100fa 0x1e6a01bc03708f1 0xdec07986f7194e 0x11e606388168577))) (q (q (w 0x75c0ec8bfb0fdd 0x87418b83ad1026 0xdec39587bf0f9a 0xce409a41d98eb2) (w 0x1efc20484070c5e 0x1e2416f835f0912 0x1b9c0ec84e31026 0xd7c15d842b08f2)) (q (w 0x1a3c07986f705be 0x1e241bd805f006e 0xc7c5574037863e 0x1c5c0428afe80bf) (w 0x17a01bc789006e 0x1e241bd8057137e 0x30441358b0880bf 0x269c34788130fb2)))) (q (q (q (w 0xdc3a3805f063e 0xf1201bc37b0f12 0x1a3a02fc2fb067e 0x64c508404f809e) (w 0x244a0ecc151026b 0x279435e421d808a 0xaf4463827c8577 0xc7e04c830a862f)) (q (w 0x9f219fc31d143d 0x20221afc27b0046 0xafa1e2c5fb0472 0x19c42ac4479902a) (w 0x272c24c82970cba 0x268443e86950d26 0x122639287b30f92 0x254224ac58f0b2d))) (q (q (w 0x1c412244dd8152 0xaac220887c8a2f 0x154628082a08883 0x156616f8ce9100d) (w 0x29922b2cc890e85 0xce4445445f88be 0x201c315837306c2 0xd8605a858e8673)) (q (w 0x1e522d7c89f0d1d 0xc418a45b1989a 0xdcc1bb880901d2 0xc640386450b4a) (w 0x132a18acc9f0d1d 0x150a2dfc14705ee 0x165a112c22f044a 0x5d4299858f095e)))))))) (q (q (q (q (q (q (q (w 0x5be08881fb02de 0x9120bac5930c39 0xac24945c7824e 0xbac051402b867a) (w 0x17ae3bf811685d7 0x3ba30ec0ef0dfd 0x18be37f83b906a2 0x1afe20087b70805)) (q (w 0xfe236cc18f0d1d 0x5860e581cd02c2 0x28a371c6e7170d 0x279c115470b9206) (w 0x794347422b84d6 0xddc1e486188e6f 0x252c5c782a71492 0x19a414d844f1962))) (q (q (w 0x20343018945110a 0x1e260018c3c8eff 0xe1e5b882f5070d 0x1ede404899f1241) (w 0xc9622586230649 0x1fbc1f782fb0921 0x202222cc45d08b2 0x941234623816a)) (q (w 0x7ec12247bf8046 0x1fc60ef868e8fc7 0xc3a0c1c1830d1d 0x3d45e0430f85be) (w 0x205656f868e9007 0x1a3a40dccc30d1d 0xec43c848259786 0xa6c4fb48278e3a)))) (q (q (q (w 0x14c60f885309053 0x1a3a17cc2f91015 0x1bac34741eb83d6 0x179e2f3868e9067) (w 0xac61f282b107b9 0x1c543ec82c30eed 0x1a3a1f2c7990f96 0x1c6c02f450d8a1a)) (q (w 0xbe452a88130ee2 0xfb4404880b003a 0x154a02fc8070c72 0x17c1f743ed876e) (w 0x201c65f86390ede 0x1dcc17c87a080bf 0x173c26c405f80be 0x18e423e82fb1062))) (q (q (w 0xbee4038a551026 0xec07480250ab1 0x26cc1bb83eb058e 0x204c2e2863710ca) (w 0x15fc349869514aa 0x16542eb42c785be 0x1fdc3c541318262 0x11f604287e287df)) (q (w 0x166a26ccc6308ed 0x15ec33487ef0102 0x77c56242fb85f6 0x15fc618868e83bf) (w 0x173e2ca8a528aa7 0x21a440686030879 0x24043ac443d928a 0x1ce22ebc79b0e8e))))) (q (q (q (q (w 0x175a161c7410586 0x7022ebc7470dd6 0x2f8a334c111021e 0x1cc45f782fb0042) (w 0x2f4440386450e76 0x861d389450cde 0x21430b857b07dd 0x19bc0d08bd10042)) (q (w 0xe9c40389450b4a 0x185c65a40219542 0x1bae0e782be87df 0x2532398c16114c9) (w 0x201c2d2874509ce 0x28fa3a0c7151542 0xec43bb47e3810a 0x1d4a3fbc7290f8a))) (q (q (w 0x74416d4753970a 0x195a418c57f05b7 0x306232bc49f0b36 0x117c398483d8536) (w 0xd6c21a445f8286 0x95406e44359116 0xbc22f40dd8b06 0x169440480e900e2)) (q (w 0x2ec3ab445f900e 0x10d241fc45f0e63 0x201c2d280e9112e 0x22642c187310f4e) (w 0x10141b14435928a 0x10d621a879886c7 0x1f62398c4a1033d 0xa6c46e47c18f82)))) (q (q (q (w 0x16a2420c7450fb2 0x162c21a45a980e2 0xf3412a84b2886b 0x1fa42de8869014e) (w 0x12ce05d829b0b52 0x17a22d4c1e50c4d 0x29d41b545e9805e 0x320c5e8831305f6)) (q (w 0xcf455081a1074e 0x1c401780390066 0x250c5f188990cde 0xbee05d84b9128a) (w 0x29ac22f83750d1d 0x1d5a1bac43501c6 0x10d441f868f05f6 0xbee2c5858306ea))) (q (q (w 0x1d5c4a185e917c5 0x66c480875686eb 0x1ddc1ba8aa10042 0x12e417d88070b4a) (w 0x12cc3474021886a 0xdd63e682fb836e 0x85c10087830bd9 0x85e21a87768403)) (q (w 0x20ea21ac4a112dd 0xbec35e42818502 0x10941008c188967 0xbec05d872b18ea) (w 0x12cc1c9836b0626 0x8d4140802f167a 0x30f434783750972 0x160c10b84350eae)))))) (q (q (q (q (q (w 0x14c1b642018042 0x29c3d4428185e2 0x2f2c48f8071101e 0xe141a580ef076a) (w 0x124c202828106e2 0x843ab858b0176 0xa0610082170b06 0x1e9a17dc9350f4d)) (q (w 0xdd62c587d917aa 0xa043ab8aa10b06 0x19041cf897a8503 0x21b41b68313005e) (w 0x29c1ce443585e2 0xed45e5891f00e2 0xe4c1c2834b01de 0x1d5c249868f086a))) (q (q (w 0xa0410b85830042 0xdd43ab40218402 0x1e642c180211542 0xc5405d845e8043) (w 0x1a3a053c7750176 0x1e52100cc9f08be 0x1f42053c755014e 0x266423f40218042)) (q (w 0x1a94100803512d6 0x201c31587490e9a 0x85e0a18658806b 0x72c29189651085) (w 0x202c2c8802f04aa 0x15fc0a1821700e2 0x2ab4408805c8397 0x38c01a81cb0d1e)))) (q (q (q (w 0x117462440358042 0x103403741cb86e6 0x72c12e859f042f 0x4cc52986088503) (w 0x1ba12ec25f04ba 0x182c32681cb08e6 0x16542ea825d13ca 0x97614d82cf0b26)) (q (w 0x7dc18ac28104c1 0x2da441687d886eb 0x29220f2c1e50b06 0x9842a581f70a6a) (w 0x74c0e889e504ba 0x121c01f805d0fb2 0x2cc0f2868f0b06 0x1e9c10080a9016e))) (q (q (w 0x12e43dd87290eee 0x1a142bf860d046a 0x1d5c4a2866f101a 0x9e201ac021006a) (w 0x16542ee41e58f1e 0xd8a0bfc17f04bb 0x201c40985c50c56 0x38c3a082798afe)) (q (w 0x10f43bc436386f6 0x1eec271843c870b 0x2e5a1cec7450fb2 0x2afc11d85e50a12) (w 0xe74243857f075a 0x1d143ec81fb0536 0x160c3dd87290eee 0xe763e880350eae))))) (q (q (q (q (w 0x157c05181471379 0x80221ac4a10c8e 0xe7401084350152 0x1da40e587ee886b) (w 0xbe440688090c96 0x1eec39487d905f3 0xf5455084350fc6 0x1d5c1ce80210b06)) (q (w 0x1cc4347439d8fa2 0x1ddc1ce87a687ab 0x123c05487b8873b 0x10d6347832d0d76) (w 0x1b7c01782d910f1 0x2b2c26883670bc6 0xcb426684350726 0x1f6414d83bf1542))) (q (q (w 0xe7401087570b06 0x322c42044358fa2 0x1bd41de80a90b06 0x7ec550808508f6) (w 0x1d5c3a287a7077e 0x8419682e7086a 0x305a173c7d1073a 0xe7417384a116ce)) (q (w 0xbe2173cc430042 0x1d143d387d9010a 0x1a3a1cec7bb0e52 0x1fbc03743bf98fe) (w 0x2dc0728485086b 0x1f6410082f90396 0x1eec39487770f4e 0x201c2d2880d0c96)))) (q (q (q (w 0x76c02b836288bf 0x2afc0a8825702e6 0x1fac14d89e511c6 0x1d143d387d903f6) (w 0x1ddc3dd87290eae 0xb9c40686030f96 0xdec13c4035806a 0x1f442c1803480af)) (q (w 0x9e6253896e806b 0x5cc13d436385ce 0x2dc12c87e1052e 0x2a8430b894d0cda) (w 0x16942d085a70592 0x201c349857f03f6 0x1d5c3e583630e8a 0xb9c25387bb0e52))) (q (q (w 0xdec2164035806a 0xd8e3bb86bb09ce 0x232c01f88310bbd 0xa6c1b185a90d1e) (w 0x2a841dc85830fb2 0x8d43d387570f76 0x160c22f437b8eee 0xb9c01a837b0eae)) (q (w 0x1721bdc7d10042 0xbc28084c1168e 0xe4c1b58b0306ce 0x251435d83130cc6) (w 0x1a3c4658123048e 0x1ca43dd8497187a 0x1f4417387cb0eae 0x19f21b3c37b12de))))))) (q (q (q (q (q (q (w 0x180c0568299078a 0x3fc63c437b901a 0xd8c2c187d90536 0x1bd440686030772) (w 0x160c1ce436386f6 0xd401083631542 0xd9c3a287a70eae 0x12321b1c7d10eee)) (q (w 0x295440484490152 0xee4202891f00e2 0x117e010839d8926 0x54c2bb83410c31) (w 0x2034342829b1116 0x186414f859e88e7 0x11cc22e845908f7 0x95c61a8409080e))) (q (q (w 0x1a1431c80a904b2 0x201c40482750c96 0x1f6413ac085101a 0x1eec22f8aa10b06) (w 0xb9c3e587570e52 0xd8c3e880210e8a 0x8601a87a706ce 0x202201ac3a91541)) (q (w 0x162c01042e78ed2 0x10641f940218fa2 0xb6a1b1c46508ce 0x1f4c60089a10536) (w 0x1a3c2bf87550f66 0xd8c1e0878086cf 0xda43c543638926 0xf065c1868e86d3)))) (q (q (q (w 0x1f643bb80bb0efd 0x20d43d387570f32 0x14cc2a5868687e7 0x1a4c338824f03e2) (w 0x15d220cc57f0b4e 0xde6343852b06f2 0x2c3c55f816d16f1 0x10641bc821303ee)) (q (w 0x12940da8afd15f6 0x15fc2d3868509c6 0x1ddc0e587290f76 0x54412a829b0c96) (w 0x73c406860313ca 0x2cac52043799342 0x9842a581f71492 0x327c0e880a90502))) (q (q (w 0x26840a883790d1e 0x1ca43ec877713ca 0x1a1432586030f76 0x1af21bcc235101a) (w 0x14245254037806e 0x10f412b8abf090e 0x1d144f289a103f6 0x180c3dd87290fb2)) (q (w 0x1d5c1bc8777101a 0x8427183f3106a 0x2ec15343798f4e 0xa9e3ec87990d02) (w 0x6d421e8b770e89 0x26840e782a7182e 0x1eec3ab87d90536 0x1e9c01084a509c6))))) (q (q (q (q (w 0xa9e3e88379106a 0x14ca1bcc8350fb1 0x1ca43dd829f06ea 0x5cc28184ea853f) (w 0xa042a5826086eb 0x98639487bb053e 0x131214fc1cf16ed 0x2dc05981f70256)) (q (w 0x1a3c4658c1911c6 0x7de3e587290f76 0x8d4130829f0eed 0xeb40a886930ce2) (w 0x165a130c9a10536 0x210412b80b703ca 0xdd40fb82610e8a 0x1a142d3866302a2))) (q (q (w 0x26841d685a50c9a 0x203424c857f128a 0x1ca43e287cb100e 0x1d5c1bc829b0f76) (w 0x1e9c0108835054e 0x5cc0ce84ea83cb 0x1f442c581e482e7 0x156407283b0833b)) (q (w 0x7de04c83a883cb 0xd603880850069 0x582130c0ff0de9 0x50442c8251040e) (w 0xa7e34782518132 0x62153c4ef0d1d 0xfc14f43f38772 0x162c3d387c1005e)))) (q (q (q (w 0xde43e887990ade 0xeb214fc19d0eae 0x1e9a20cc745078a 0x16f427084598b16) (w 0x76222fc29b0fd2 0x9fc4f289e900ca 0x16ec4348603079a 0x76605d829b0b7a)) (q (w 0x764074802f063d 0x1e6405d87bb08be 0x1ddc3e882350eae 0x2ec20c819d053e) (w 0xde43ab829b0f32 0x544040813483b3 0x20244b885fb075a 0x8d40ec8aa11342))) (q (q (w 0x1e6414d80bb0832 0xde40ce87bb0eae 0x116022868e826b 0x1a3a0ecc2a910f9) (w 0x10143db427f96ee 0xc9214fc44f1296 0x2abc1b28337004a 0xcde05481f6864b)) (q (w 0x1fdc16f80e50649 0x1ca4403862b0eee 0xd043f743658f8a 0x12140a98a551116) (w 0x10dc222802f0892 0x10ac2718365065a 0x169405980b70152 0x1e9c39487bb100e)))))) (q (q (q (q (q (w 0x39424287ee82a7 0x1ddc3fb81cb07d6 0x18e42d2880d0c96 0x1f1439487bb100e) (w 0x232c16d43418f4e 0xd0416dc7890d1e 0x128c2af856b073e 0x2a411a842b02a6)) (q (w 0x15fc4d08aa1016e 0x1eec2b7829b066e 0x1ddc19682da82a7 0x11a4222831303ca) (w 0x1ca43e286f502a6 0x2a411a842b0f76 0xcdc2bf89a11542 0x15d2056c29b015a))) (q (q (w 0x2b20a9c4af095a 0x1d5c09a819d0042 0x64c18a40ad86f2 0x9f44f4821502a2) (w 0x16ec43486030c96 0x39c2da86290b7a 0x79639487bb0536 0xc4c347803f0d31)) (q (w 0xb5c16c878104a2 0x240c4d184030192 0x8d40f280710752 0x1dda064c3b901c6) (w 0x11ba064c0c907e6 0x21a413e81f101a6 0x95403888f681a7 0x18142de89e501ce)))) (q (q (q (w 0xa6c06487a701a6 0x54c42340c98772 0x1a1404082150326 0x20242fd897102a2) (w 0x2a844d0880d075a 0x1d5c14d80ad0192 0xde40ce8021046a 0x23c1d44081826a)) (q (w 0xeb451f83c50152 0x9d422c40ad8536 0x1ddc21b87cb0fa2 0x2144a683b1005e) (w 0x10ac39487c50e8a 0x1a140a988070b4a 0x2f2c0568aa1101a 0x2043ab829b075a))) (q (q (w 0x67409a802106f2 0x1d5c14d84190152 0x3a2040c3790102 0x14c18f40ad9042) (w 0x34e2c380808193 0x184209ac5810101 0x2e1a0cec5e50cd2 0x1f4c3aa87430536)) (q (w 0x4d405381e595a6 0x1dfc3e940a781a6 0x1e543aa87750176 0x1e9404080d30b02) (w 0x51c59140bb81a6 0x9f6069875484a3 0x11c455b80ad0de5 0x1ecc39280e30892))))) (q (q (q (q (w 0xb5e017842c815b 0x154a007c099001d 0x1c40728a6501fe 0xd7455b82f904d6) (w 0x38c39287b30fa6 0x4d40408aa10402 0x3e00780d304fa 0x1f4c0e587690869)) (q (w 0x1dd2100c7250f66 0x141a007c0d3001e 0x51c3d684b70022 0x14f45e082d684d7) (w 0xfe467281dd1142 0x2da45948207024a 0x63a0eec4d70ad2 0x50c0ee889f001a))) (q (q (w 0x8d41b3858704d6 0x2042c3813504d6 0x20462880bb001e 0x63e3f782c6801f) (w 0x7443d9838d0db5 0x327c334805d03a6 0x1ef43478305007e 0x20342bf86030bca)) (q (w 0x3c06987550102 0x1da43d9818e80bb 0x201c2d2833901d2 0x3441b9846283bb) (w 0x38c3d982a3031e 0x201c31c82df1266 0x72c0a9818e840f 0xec2cd82070536)))) (q (q (q (w 0x192c16f893303ba 0x201c31c880d0d0a 0x1a4c32d872d0f86 0x34c3aa805d1542) (w 0xee00780bb0856 0xec02ec0d30ee9 0x7dc05483208077 0x16043aa87d30536)) (q (w 0x20405d803b0b0e 0xc4c056844483bb 0x3a455d80a90402 0x18ac2d2880d0c96) (w 0x1b3419040ad900e 0x1cb43e183b101ca 0x2b404086930cb6 0x10ac0ee8aa10eaa))) (q (q (w 0x2ec01d8587001e 0x202007c05d0102 0x153a007c00f1506 0x95c33d863d0952) (w 0x19b417380b3029a 0x7ec042861708fa 0x19c42d088070b4a 0x10f43e6403b8d26)) (q (w 0x54c17c405d8f5e 0x1a14042803b0536 0x1ecc3f5403b901a 0x7760698742815b) (w 0x2cc24a41f7801e 0xd7c12c82570326 0xa6c4f28abf170e 0x1c943d987d3015a))))))))) (q (q (q (q (q (q (q (q (w 0x15fc2d3880d0c06 0x4d40fb827d03f6 0x2b6069877501a6 0x1d5423e810f0075) (w 0x1b6a01dc6930b42 0x16043e988290c2a 0x2ec51f85870eaa 0x2ee04080ad001e)) (q (w 0x21440482010ea9 0x16043ba880d0c96 0x2ec55080d30e86 0x4c205dc081001e) (w 0xbaa069c14d021e 0x4c61fe84010766 0x2cbc05980d30489 0x108c37f40b383f6))) (q (q (w 0x202c22b881281a7 0x20ec36341358c36 0xcf4211802f15a2 0x21403c8aa10926) (w 0x1054168414d80e2 0x5320fbc4b90926 0x536403880b0b4a 0x1372100c0ef0261)) (q (w 0xeac10f88e702de 0x14dc2998129073e 0x25542d0867108fa 0x81e04281fb0d26) (w 0x87e25584a90979 0xeba13eca5f06dd 0xa8e29b8533078e 0x5fa163c3131739)))) (q (q (q (w 0x1fc088801f032a 0x1dd200fcb8712a2 0x202c243802f086e 0x1b2a0bfc0a9006a) (w 0x112440e897701de 0x1bfc1dc840514aa 0x185c03880791542 0x16940bf8c9f1012)) (q (w 0x45432b417f900e 0xe7c224818a822b 0x63e242818e8317 0x21403f817505c1) (w 0x90c10a820282eb 0x65600e812f048a 0x8c0c9859519d5 0x1fc07285e110fe))) (q (q (w 0x39c0ca80ea8407 0x18720cac5c50bea 0x11c468421596fe 0xc9c1a6878085a3) (w 0x20c08a42d798de 0x138c0978bb718ce 0x1a4c32d857f0bea 0x1f4c05886f28107)) (q (w 0x201c32287550f2a 0x2034342857f0b4e 0xb6e31681f68163 0x2a82170c8fd0d1d) (w 0x22543cd42eb8c7e 0x1a6c44042f98dc2 0x2c9c123431593a6 0x1a4c3388537073e))))) (q (q (q (q (w 0x1f642308ba68643 0x262c3cc43378dea 0x1a3a1a0c7570fb2 0x6243474185830a) (w 0x5060a0868e8313 0x1a3a029c0530d1d 0x4dc3474145828a 0xd36421868e826f)) (q (w 0x1a3a0e3c1c70d1d 0x6d40c641e383c6 0x7360e6868e831b 0x1a3a0a1c1430d1d) (w 0x15434740498092 0x4e609c868e80ab 0x1a3a0f0c1e10d1d 0x6d4288435f91b6))) (q (q (w 0xd9e44e868e86cb 0x1a3a1b9ca330d1d 0x2b0c347437990e2 0xebe534868e871b) (w 0x1a3a1e3c82b0d1d 0x224434743cd90b2 0xfe6584868e87e7 0x1a3a20acafb0d1d)) (q (w 0x2c2c347441994c6 0x115e5ac868e885b 0x1a3a22ccb310d1d 0x6d460b445f9776) (w 0x118e0da877a88c3 0x1a3a1eec3dd0d1d 0x6d445e4465960e 0x11a662d868e88cf)))) (q (q (q (w 0x1a3a23ec6270d1d 0x2964347448594ae 0x12562fc868e891f 0x1a3a0e2c1c50d1d) (w 0x2ec434744ab99c2 0xa1e143868e895b 0x1a3a259cb290d1d 0x10c43474417882e)) (q (w 0x137640b868e8863 0x30da270c7e70d1d 0x109c34744eb836a 0x13be57c868e884f) (w 0x1a3a27cc4f90d1d 0x3314347450195ee 0xcee19d868e8a0f 0x1a3a1e7c3cf0d1d))) (q (q (w 0x67c34742298452 0x14265d5868e833f 0x1a3a288caed0d1d 0x88434742c5858a) (w 0x7260e4868e8443 0x1a3a226c44d0d1d 0x77c347452b96ce 0x136026868e83bf)) (q (w 0x1a3a29ac8770d1d 0x133434740cf819e 0x13d627a868e899b 0x208a158c2b10d1d) (w 0x58434741b5836a 0x154e2eb868e82c3 0x1a3a10ec21d0d1d 0x287434745698f7a)))))) (q (q (q (q (q (w 0x9f613e868e8ad7 0x2072064c0c90d1d 0x1c422bac4610ec6 0x20438a45918102) (w 0x16a65b587d88b27 0x1bfc07980cd0a21 0x3122288caa1012a 0x10f428840d581aa)) (q (w 0x1f643dd84e3080a 0x20d43ab85a91192 0xdfc2f545118b26 0x26844098a5503ae) (w 0x95c07c86bb0a22 0x1ca42d488c904b2 0x20d43ec87570f76 0x2ef21bfc5930f4e))) (q (q (w 0x10f4239851181e6 0x1f643dd87a709c6 0x11ce3d384070812 0x11cc2dac94707d1) (w 0xdfc2d488c904ae 0x1f643ab87a70b26 0x3e45ec437f906a 0x31e440686030536)) (q (w 0xa6c1bf880d0c06 0x164c41a87570fb2 0x19f407b86f486ff 0x8d45cc880d0c06) (w 0x20438a875706fe 0x8d45cc89e48103 0x2021bfc80d0c06 0x12a429944738b02)))) (q (q (q (w 0x10f43e944a9895e 0x12be34986710952 0x1d540fd847309c6 0x17560f287108b53) (w 0x1294239823508c2 0x2b605687108baf 0x13aa2ebc5a90bae 0x1f4c14d8829177e)) (q (w 0x16a42eb875508e6 0x20222ebc0810b12 0x1c5c6018c1d003e 0x171433884a9087a) (w 0x7e0fd857f0d26 0x2e7a2eec4730fa5 0x2dc3e182e7022a 0x44c349865b078a))) (q (q (w 0x1a1c0fc8239046e 0x5442bf85a704ae 0x54c30189e51342 0x1c4414d880d0d0a) (w 0x175c23984e30fa6 0xbc0c541158eaa 0xcb421b88e7088a 0x17740db879482a3)) (q (w 0x1e943aa871102fe 0x2042c485d7022a 0x5fe0098632822b 0x137402c80a90881) (w 0x44c3d286db01e6 0x54c12c82570d0e 0xa6c41489a113ca 0x11cc27187d30eaa))))) (q (q (q (q (w 0x20343428603022a 0xb420c5c57f0b4e 0x1f0c35b85ff05b2 0x118424b87d3119a) (w 0x196c406860308e6 0x6de0c587550d26 0x20c550808b01a5 0x20a43e187750db6)) (q (w 0x175c23981b70fa6 0x2040c58755022a 0xf2417f83a28107 0x11d4658894b089e) (w 0x279439287b30f2a 0x180c3e9829b1342 0x1d54041880d0d0a 0x1624239818b0f4a))) (q (q (w 0x161c04040838102 0x2e419140838106 0x96c03e868881a7 0x45617c86e10c76) (w 0x1b9c37b8b510bf9 0x1e6c1d3811501e6 0x4563ac81fb0f52 0x1a4c33884a90709)) (q (w 0x2141d8418b83f6 0x96c2238b48836f 0x203430187170dc2 0x1b8437389f68473) (w 0xaea168c0fb01ee 0xcb42b542bb978a 0x52c087875285cf 0x272c5478297052a)))) (q (q (q (w 0x12a42bf85f5075a 0x52e0fd86930ce2 0x24ea14ac07d0dbd 0x30c1de43238726) (w 0xec60288462870b 0x1d3a1dec3a31891 0xf540f5444594ce 0x101c1d141eb8942)) (q (w 0x26841d686850812 0xa6c406894b1962 0x1a141de82be8747 0xb6a1dec6030c96) (w 0x8d4053814d005e 0x220a053c0810106 0xec3a4414d9026 0x2e4a1eac6fd0e9a))) (q (q (w 0xa5c0a5872b04b2 0x7ec254827b087a 0x20c25c84e307aa 0x19c42bf85a708e6) (w 0x7bc28042978d26 0x7ec13d86e701ea 0x5b41a782970eaa 0x2c3423281250426)) (q (w 0x2a8423980830b0e 0x11a4040857f0b4e 0x11cc2c385190a76 0x217a13dc0830102) (w 0xd9423442978e26 0x20c13d832b05da 0x14dc05488b684f7 0x1a4c33881fb12a2))))))) (q (q (q (q (q (q (w 0x5b427b875505db 0x13041fd4365892e 0x9542a3839f0ada 0x7ec59785330a6e) (w 0x19c42bf85f5092e 0x1c413d87550d26 0x20c040824d0262 0xb9e17380828263)) (q (w 0x10f438b803b0f51 0x12a423984e30316 0x1a4c33883d503f6 0x5b427b82ec8077) (w 0xb9c01d418b892e 0x1d540c585348077 0x5ba01dc0830076 0x152c4f48abf03a6))) (q (q (w 0x14cc40686030fa6 0x19c40fd85370756 0x11cc01d87550d26 0x4c4550827b092e) (w 0x13f201dc0810b0e 0xec195827b06ca 0x19c42b285368263 0x4c41a8839f0d26)) (q (w 0xec13d8497046a 0x7a01dc0810b0e 0x12ba00fc47309c6 0x8d42ea413183f6) (w 0x3d4275416f88e6 0x1f4c329829b0de6 0x7ec2bf85a70f2a 0x5be239816f0eaa)))) (q (q (q (w 0x2042c3803b0b52 0x15405387108077 0xb9c040808305b6 0x1d54173801e814f) (w 0x17bc28b83f2803f 0x27a423c86030152 0x73414d81cf024e 0x7c02a8115092a)) (q (w 0x1d540fd80a71542 0xec239818505ce 0x15d43398490803f 0x21b42ae840506e2) (w 0x2a8201dc32d0926 0x1d540fd803b040e 0x5bc3d28461092e 0x1c4201dc083003e))) (q (q (w 0x7c0b7803b0762 0x4c200fc0810b0e 0x2efc388403b89c6 0xec05d882909d6) (w 0x7c3aa87d30536 0x2042c387a508e6 0x14aa00fc0810b12 0x113c1d1403b8942)) (q (w 0xa6c0a987250f2a 0x1d5440686850fa6 0xec1728aa10f4a 0x2042508581069e) (w 0x140201dc01f0106 0x29e3e989a1039e 0x2043aa85810942 0x10d208ac01f0106))))) (q (q (q (q (w 0x7440e982570b3e 0x26844f281530e4a 0x1dd43e981cb0536 0x180c32586850eaa) (w 0xb9455087a5101a 0x7c2c0803b022a 0x2042c480830102 0xfea00fc0810b0e)) (q (w 0xbcc2188001049a 0x2062c8803b854e 0x153a041c5810b21 0x19d43f0849906ea) (w 0x1ed405b80b304ae 0x2144a686170cda 0x198c2bf85f50b8a 0x19c40fd84a9128a))) (q (q (w 0x122455f82730d26 0x1c943e187d30e22 0x17d4406860300ba 0x1d5404181fb0afe) (w 0x2b400f80811542 0x20411a81e48103 0xfca040c7110106 0x31ec4a880a90022)) (q (w 0x1b8a041c50702da 0x171a056c0a90186 0x1541f986d900e2 0x1ac2c740b3803e) (w 0x2e1c12b82590b2e 0x27940b98537067e 0x12243ba84990536 0x180c39287c30fa6)))) (q (q (q (w 0x12a44a28663101a 0x2cc02e86930ce2 0x204056857f0bea 0x1d5400f87f303f6) (w 0x7c02a808280d7 0x20e03587550102 0x1e5405888031961 0x20c02e80810fa6)) (q (w 0x1d5400f87f300d6 0x146c3e1405d8f4a 0x169c0bd8b8680d7 0x2060fd801f0afe) (w 0x1f2202ec12d00b9 0xae45474083803e 0x7ec471812f19a6 0x17943aa80830f86))) (q (q (w 0x17602e857f0bea 0x232438a829907d1 0x12e40a580210102 0x1743aa85810043) (w 0x17425380a68107 0x1763aa801f0106 0x1f240fd817701bd 0x17400f87550fe6)) (q (w 0x20e1e4854c80bb 0x124c16982dd0841 0x1fcc3e940a78976 0x2b4c13a82ea815b) (w 0x54c1e287250f92 0x8d4056829b13ca 0x180c251875500ba 0x2c600f880d0d0a)))))) (q (q (q (q (q (w 0xbfc1be83c91031 0x251c65e857703ae 0x3e43798c0d0d6e 0x268414d868501e6) (w 0x180c4f2825904ae 0x1c4441486db101a 0x2c43aa87f3015a 0x1024203847a8163)) (q (w 0x73c25640b38fde 0x1d5405680b11342 0x1f546588794816f 0x22e07c808b1782) (w 0x2cc4a384131025 0x72c388808b1542 0x1b6c05b87750176 0x9640a987250f92))) (q (q (w 0xeb4325868504ae 0x7c02e880d1052 0x1d54056829b0162 0x3e4388405d8f4a) (w 0x7cc0fc8237098a 0x20a455f83ad0db6 0x23a414d87b30e4a 0x1f4c3e48c011096)) (q (w 0x7c02e87f30eaa 0x1bca045c58500bb 0x1743aa837b0202 0x2c641486da815b) (w 0x22c38880ad0472 0x2c416840ad8eaa 0x22c02e875501f6 0x22e2c1805d815a)))) (q (q (q (w 0x2312056c58b00b9 0x292c0fc8237007a 0x15fc2f2887d11c6 0x744417403d84ae) (w 0xa6c3ec40b182e2 0x22c3ab8081016f 0x2ee02e85870103 0xaf44e582a50c01)) (q (w 0x1a4c32d880d0c06 0x3ee12c8ba081bf 0x45602e85870ead 0x90c15281d31955) (w 0x180c15e89cb047e 0x4c62bf85f5101a 0x52e02e85870b25 0x2a820b7c08b0fb1))) (q (q (w 0x1e6422e863f0166 0x19dc04184750aee 0x16d435d81d70b96 0x31e412b825901f2) (w 0x26844f287290f4e 0x1f2c0b7829b02a6 0x180c05d84a3046a 0x45400f880d0d0a)) (q (w 0x2ce02e85870296 0x2ca05dc08b05a1 0x161c02e40ad815a 0x1a1428885768167) (w 0x75c2e54115901a 0x3e404186bb0cee 0x95c12c85b5022a 0x27943d3872918f2))))) (q (q (q (q (w 0x5bc14d81531342 0x22c40686850c06 0x2b43ab80210b26 0x20e2c980bb0043) (w 0x843ab837f0b25 0xc4c12340218106 0xe4c025849d06d6 0xf452587770b9a)) (q (w 0x26844f2829d17b2 0x1eec3ec87290536 0x12e43ab81770102 0x1f2c2bf85a7015a) (w 0x22c02e880d0c06 0x2cc2c98021003e 0x860a28a20803f 0x117a01ec01f0e85))) (q (q (w 0x24c0a0827f0676 0x7c2c88a3f0097 0x20600f8a3e80bb 0x17601e801700b9) (w 0x20e25d82cd03ed 0x172045c5890b21 0x20402585930b0e 0x174407a80cc8097)) (q (w 0x7c3a2405d8126 0x2ce0498606815b 0x2ee07b8b7d0199 0x1aec36f81d509b5) (w 0x19341b883930816 0x2dc18b4115900e 0x2de1b685830026 0x28543ab80a900a2)))) (q (q (q (w 0x180c3e885930126 0x2b42bf85a7101a 0x2a044d0885c8297 0x2a84025814b022a) (w 0x285405d87570166 0x1f442c980ad0126 0x2a408a80b68167 0xc7c5508093142a)) (q (w 0x180c3e8859300a2 0x12c2bf85a7101a 0x1e8a05bc757015a 0x20d42c587a9107a) (w 0x28540548757016e 0x164c02580b30126 0x161c025c0ad0fa2 0x5c025403d807a))) (q (q (w 0x193c3ca403d807a 0x14404a830a8097 0xf400787108167 0x7c0ee86fa801f) (w 0x9541fc400f801e 0x2de2c087d313ca 0x1c4044885f197d 0x203430180b68113)) (q (w 0x2de04087d10eaa 0x74440c40bb801e 0x1bcc1bb887d08b6 0x204c52a83351072) (w 0x1afc202824d0186 0x180c20f8a510802 0x203436d80131092 0x1d5405d83050d42)))))))) (q (q (q (q (q (q (q (w 0x25c32c803d0eea 0x17c400780810fa2 0x17ea009c081001e 0x20e405483eb0a62) (w 0x3d42e884bf10be 0x22432c812701f2 0x1f0c5c089cd0d6e 0x18e431587750eaa)) (q (w 0x2a84349865b100e 0x2ec00985f1007a 0x4e3d2800f0102 0x25dc373844910c1) (w 0x1c2c20280c30946 0x1bfc1d488f70d4e 0xb5404b85810772 0x1c1a98976822b))) (q (q (w 0x268c38581cf11d2 0x2ec1dc81150806 0x7c3a1800f012e 0x1e3e8801305aa) (w 0xf45e088e90fc9 0x212208ac0bb0eaa 0x45407a8043019a 0x1f442c087d30f2a)) (q (w 0x10e00f8743001e 0x1c47b84a30d4d 0x4c04b80430772 0x1f44007801f0e86) (w 0x21f403b8bf8800f 0x294465f89710bf6 0x217c0548839083e 0x3e42e880f50db6)))) (q (q (q (w 0x2243aa87b30026 0x7c3a187750f86 0x1adc2bf860d001e 0x2ec34a8865139a) (w 0x1e01e80071542 0x1d0c474852d0495 0x10e05d803d003e 0x954054883910ad)) (q (w 0x300454e85d101ea 0x1d0c3aa801304d6 0x1f4405d800f003e 0x1d0c0498043000e) (w 0x1e3d2800f003e 0x1a007c04f0c65 0x7e05b80138116 0x10e00380fd0025))) (q (q (w 0x10c27580f7103d 0x1e009801f000e 0x4e07a83410de9 0x164c00fc587000d) (w 0x1de2c180068087 0x26844f281d10501 0x22e0e582168113 0x1cdc31981410101)) (q (w 0x12600380430092 0x203432584770f4d 0x15a40798aa1007a 0x13c07840b78102) (w 0x30c05dcc3500e2 0x178c3d38315022b 0x20401e85691542 0x303c3d340b7816e))))) (q (q (q (q (w 0x20340a5c03d0c96 0x12403b80b702a7 0x107c04440498086 0x1ca43bb86df0fb2) (w 0x193407c87570f76 0x160c4068603100e 0x3c2044c03d000e 0xcdc06180930d42)) (q (w 0x201c32687a70112 0x2b401e80070b06 0x4a024c0430092 0x15fc2d3880d0d0a) (w 0x201c32280070b06 0x1c2c1814a8027 0x10c0248013101a 0x4c2c580068027))) (q (q (w 0x203430182ba8027 0x4e00f80128093 0x1dbc37489470ef1 0x2b604b83a88113) (w 0x12205bc1150f4d 0x3c407a8757045a 0x2b45508c3500e2 0x1e9c02180130186)) (q (w 0x2b42f18aa1016e 0x20406180f30026 0x23da024c0770086 0x1c04b83b901ba) (w 0x12400980430102 0x178c5de8a548027 0x2a8401e847701f2 0x1dc3d3880d0c96)))) (q (q (q (w 0x4e00980490086 0x1c2c180f502a5 0x2bc2024c0430026 0x1ab42028401019a) (w 0x1de04b803d00ba 0x198414c8ccf175d 0x1dc3a686ef1926 0x180c00980e30092)) (q (w 0x1de0218081101a 0x12402e858308ed 0x20343258013000e 0x2a8401e80430102) (w 0x1c2c587a700ee 0x4e2f18c34800f 0x1f1a003c01f000d 0x9c4003401f806e))) (q (q (w 0xf60e28006806f 0x2c1498c73038d 0x1c0c485e7091e 0x16445387d28087) (w 0x10c1c680c5039e 0x1c3e885810312 0x2f344da8a0a8087 0xad463e870308e2)) (q (w 0x1a024c007018a 0xb1c3dc405d8f62 0x5b4062803b0f86 0x2ac2c74077800e) (w 0x2f7422087bf0af2 0x1f4c03586f3181a 0x1a1430187250f66 0x1f243888077101a)))))) (q (q (q (q (q (w 0x1e943f987d10086 0x206102800680ef 0x1a055c209000d 0x61c00340ad855a) (w 0x30e0c48006816f 0x1a062c0c5000d 0xa2400340c7818e 0x3060608006819b)) (q (w 0x1a06ec28b000d 0xa340034115851e 0x54e14880068297 0x1a0b7c0370301) (w 0x60c00341718416 0x5de141800682e7 0x1a0bdc8bb000d 0x189400341818ae2))) (q (q (w 0x6161b980068307 0x1a0c3c1af000d 0xebc00341898aaa 0x6be01b89b68317) (w 0x1a0e2c3c7000d 0x2c0400341d7902a 0x7961cd800683bb 0x2d820f9c383000d)) (q (w 0x1b5400341f7806e 0x7ee378800683f3 0x1a102c723000d 0x116400342078e4e) (w 0x82e01b875c8413 0x2fa116c0370f9d 0x79c00340bf806e 0x8de3be800683cf)))) (q (q (q (w 0x2f211cc3dd000d 0x119c00340bd806e 0x9ae58e80068497 0x1a138c797000d) (w 0xfd400342738ebe 0x9ee2e1800684eb 0x1a13fc3f7000d 0x206c00342838956)) (q (w 0x18603080068513 0x1a145c2af000d 0x158c003428d95b6 0xa1e1438006851f) (w 0x1a148c46d000d 0x68c0034299882e 0xa6e48a80068347 0x1a14ecab9000d))) (q (q (w 0x24bc00342ad9992 0xad61eb8006855f 0x1a0d6c1ad000d 0x59c00342b989f2) (w 0xaee1e7800682cf 0x1a083c107000d 0x1fec00342298452 0xe0018006859b)) (q (w 0x12c2162c2c5000d 0x89c00342d1806e 0x8861108006844f 0x1a169c78d000d) (w 0x77c00341c98392 0x33e067800683bf 0x1a076c0ed000d 0x143400342d58722))))) (q (q (q (q (w 0xac6158800685b7 0x1a16ec545000d 0x223400340db81b6 0xbae2f3800685cf) (w 0x1a42176c0370c69 0x20cc003430b806e 0xc5e3978006862b 0x1a002c005000d)) (q (w 0xdc0be40078012 0x5f601b82028013 0x652101c0370b31 0xdc0984195806e) (w 0x4c602187c8806f 0x7f4445822d0331 0x31413583210892 0x15fc2e2842b01a2))) (q (q (w 0x666123831d0626 0x29244b5825903b5 0x1bcc60683d31256 0x1ac15085030332) (w 0x1ecc3ba87c30fa6 0x1a1430187430e4a 0x1fcc3d28711101a 0x1dc0b680430262)) (q (w 0x4c61af812480ef 0x194033873f0a6d 0x75c098406580fe 0x2a40178067844e) (w 0x1d0c098c617129a 0x1f4c22086f28333 0x75e39287b30f4a 0x160402e80a9018a)))) (q (q (q (w 0x222a03bc7d100ee 0x5461c8001141e 0xc0419380a305d2 0x7f6062810883b7) (w 0xfb40fe81db0f49 0x138409b816303c2 0x1f440c4812500a6 0x5cc03b80430946)) (q (w 0x11bc06681c282c7 0x1c4404287f683b7 0x7f6550842b0e86 0x32620f0c1e109dd) (w 0x2a4198839f1702 0x15fc2e280850c2e 0x76c55087430e22 0x1dc02181630946))) (q (q (w 0x16b410886b882c7 0x17140cc871084d7 0x9ac0cccaa10afe 0x58c03b80430946) (w 0xba6029806684d7 0x2a843a281310e21 0x128c2bf85c50366 0x9ac0b180770086)) (q (w 0x10c01d81988087 0x16040fe403b82c6 0x10e01d8077000e 0x1a098c02f0781) (w 0x185c388419980ee 0x2534098824483fb 0x4c62fa85c5010a 0x1d0a122c2930dd5))))))) (q (q (q (w 0x7c412287110262 0x1b92098c11502a6 0x1c6439e87470882 0x2a406281fd048b) (w 0x20343018aa10262 0x1dba098c57f0b8a 0x1c1c3d0871f036e 0x2a8421581310e76)) (q (w 0x58c01d80430332 0x324001403b80ee 0xee01e803a8087 0x171401780e90e21) (w 0x138203bc1cd0afe 0x33c418040c983c6 0x4c6061816d00a6 0x1c543e280d90eed))) (q (w 0x115a06ccaa10e8a 0x2b409281e30442 0x17220b1c1df0296 0x229c15080570d92) (w 0x1f143e587770fb2 0x84c02c87bb0e2a 0x30c149816d024a 0xaf))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14161666199),(1,14362992823),(2,138550747037810),(3,16107888754),(4,896300930824261719804348612618),(7,96768164618286),(9,5030592245039798639504480138878998),(11,16711803063),(12,118211594543287),(13,8892371075658583056529),(15,76170813101845037817012303),(16,127558852665390),(21,1040449725315358862),(24,19109680920556404512522981911174570010),(26,8080367521303252688919),(27,2535583481010627643121889230241826),(29,8855473106454880436270),(30,16107626542),(32,23575750736072334194630666),(33,13893034030),(34,9731956782),(36,9335169514414970069149),(37,76171182081803196252225633),(38,1085481321462112302),(39,10671480878),(41,13892706350),(42,113810124955694),(43,1544941101836201345118803968870105833406510478274276474914),(44,1277980),(46,100066967896179),(47,69521499696976107013398550),(48,12281856078),(50,916146359717950851494646571027),(51,93468824289326),(52,69520835506133846121111594),(53,1080992568865349731),(55,123323420671525002857349199),(57,15975704609037249544239),(59,8855202858587306442778),(64,12282405043),(65,1121523315238363278),(68,9298167932726312370254),(69,123323420671525002857275417),(77,5111781306087595994025131221123159),(79,3210102802481504575514),(80,10402127894),(81,14228750536),(83,1121523315238363295),(85,12148170866),(86,12685058205),(88,11142315362309238022189),(89,14430101663),(91,15772000427),(93,66194555382124061787873326),(94,264948488252807814147538649105),(95,34457706651298199509360650),(96,10671595675),(97,15771983918),(98,14698127515),(99,14698143899),(100,132505044066350),(102,12013887643),(103,14429708334),(105,17614299410440978063892817466552999963),(106,3925317732327529427855651474731282295419019290),(107,16711598134),(108,846825948758482372528396550226),(109,100616723734642),(110,12617924778),(111,2535556246331312895761632679215138),(115,157232243359766),(116,157232243359758),(117,157232243326990),(118,8523359626942741372974),(119,119311441690777),(125,59485042147181790077332196881682710562),(131,136904835522726),(133,123709286916303),(134,91268994965550),(138,12617859226),(139,14905419600110310195234),(140,1058472921126355058),(142,131953543487632),(144,13960339607),(145,450385803542257681),(146,12081004712),(149,255045873156951779398740230154),(150,1966305),(152,614087780800782700953740402734),(153,1324114369164148775),(154,69823103471688896651452438),(155,11342766126),(156,127004935774254),(160,12282290222),(161,127005875298350),(162,15503515694),(165,12617924762),(166,67706561197888378164084783),(167,108816532097999145540321350),(168,581898014790398284340425842719),(169,11946770586),(171,11806979151805337927736),(172,1085496716369961130),(173,100617193595030),(176,833264898251276334),(177,9150670525937206116398),(179,1049439330035351702),(180,136355549880457),(181,1080950781651574799),(183,1342130966025822218),(184,12282388594),(185,11611234350),(186,193140409412957761349448032266),(187,12685041835),(189,12416622746),(190,262474420197709230964178378775),(191,109413219287086),(192,100616455241842),(193,12349530226),(194,1022413883913125934),(195,9298240006267967193242),(196,136904365744242),(197,1058470171877425198),(198,128654404575279),(199,3189163110394501667810622568855292361517940746),(200,1085494518957351078),(202,130870426294833415283007510),(203,517972787999858726),(205,15100985398),(206,15975330754186642186254),(207,132506655146030),(208,1666451723256750181),(209,100615649935474),(210,15100796956),(211,1058470170803470504),(214,100616924930162),(215,168229104672791),(216,1135033560404377661),(217,9298276030116714438770),(218,8855473083354196598806),(221,15503999127),(225,8634062633025789968498),(226,129203757498414),(227,96768433111086),(228,136353334771758),(229,1585335794821357645),(230,93469629595694),(235,1135039062526361626),(236,8389001261),(237,70730499362183653157593202),(238,120960977617053),(239,16174653486),(240,11342585902),(241,132503030800430),(242,139102919147677),(243,1085496714423672977),(244,14430052505),(245,1117021915707228206),(246,486447589735653418),(249,100617327837352),(251,91284894117780385517895718),(252,136903292002418),(253,1058449278807416946),(255,1950106471165779999),(256,8523382168583398432918),(257,282280554353289553171869614098),(258,139103388999794),(259,1135031363327942770),(260,1022418831782789166),(261,8043185755498802724874),(262,1040418382992457758),(263,100067639189619),(264,977399330868158510),(266,596758131408097923638817374322),(267,1010265462141132823406800633881),(268,1288079526508879883),(269,136351656902704),(270,132502292406318),(271,196819494412326),(272,16644169774),(273,7707625168855826912316079257256008),(274,115461137539186),(275,12148097178),(276,12282224686),(277,616563963000163936112596926579),(278,3320567071050024763402),(281,7859263338288086687922),(283,1135043460707311730),(284,846769099258085422),(290,9297978754050212413466),(291,58830449360938),(292,623994323983066634383614730319),(293,128654807089199),(294,136903762043084),(296,127558852731063),(302,164379270201354),(304,136349710688284),(310,14832836817),(312,100616723710066),(313,846776797584769139),(314,986388935117963421),(315,14026547292),(316,1053969320290738291),(317,968375087236636827),(318,932356184949768238),(319,12684951709),(320,58488567363354082089614506812867100697),(321,129758144512046),(322,131951596347447),(323,103915661254702),(324,129203958825006),(325,139103456174248),(326,139103993348269),(327,16711606441),(328,136901547188390),(330,1116976276310515735),(331,72543814282106352987480145),(332,8892154900677513232430),(333,139100167594141),(334,132506923581613),(335,7932662954980949614618),(337,916177787546131378791088799762),(339,118211392749614),(342,100617461899414),(343,120409141166239),(344,8375578500523533156398),(345,47832447049742),(346,13356163186),(348,129205972090926),(349,1135039063265132590),(353,4746623644122356301449358861582367),(354,136355213688878),(355,914293953456300074),(356,127008761372879),(357,30226429398166602210934808),(358,1017933376915955826),(359,15089589791725851959306),(360,5800992002147614981304119950753810),(361,1139539910623338610),(362,16711606453),(363,8523382168583600185458),(365,1080993118688264238),(366,16711606444),(368,936862535503831086),(369,1468229558850879559),(370,129208120172658),(371,120407194779790),(372,113810863243310),(373,129202952192046),(374,130870426222775820641099798),(380,6937208072120736654353789046415415),(381,104581233990601025664925722),(384,986402131404865678),(385,127008157278374),(386,75264487744112170787610739),(387,127007083249801),(388,1058466323519627468),(389,4206249492763375951903),(390,819698566112337951),(391,569520125813064405312535650375),(394,10552596003906742763551),(395,1139511322582794408),(397,9298167906338033238046),(399,118211393020046),(401,1085481322938622097),(402,454634856566628982002629350540937854599182),(404,1058459725644046478),(408,1053962723422486682),(411,106394770402106484743864417),(412,53331616178190),(414,1040449725315334286),(417,563003285641297949),(418,986403230916870298),(419,121510666289355),(420,129207784546474),(421,132505379938511),(422,127558852591662),(423,9298240006267967594703),(426,963870386419859479),(430,8855446079358685659288),(432,14351976735605900140554),(433,8523409192380924551282),(435,1085494517078237230),(436,70730425570698803507068954),(444,8634058125027579256878),(448,32342455257719094366240786),(450,986399382491619485),(451,8634116677870652891278),(452,10402127886),(454,11812552750),(455,8892344068353730928655),(458,1058472916629209118),(460,1080987069898670224),(462,69823546725036846612226079),(464,247615514129579597174357114890),(466,106394770294026689950908432),(468,986406526230118514),(470,491576),(474,118211795902578),(475,120410819158130),(476,120410953375858),(478,4594123668698086405237449602121261216914858018),(479,1040455772025577518),(485,563003285641232413),(486,118209782366254),(488,120410953392282),(489,1441290435331063856),(492,1058472920455176306),(493,1103511116020621519),(495,2028481148238765635688335702958102),(498,623996741834705890033129119831),(503,57494912166266088324436146942078345242),(504,1540278906820018198),(505,932332544376094766),(511,972895731106496535),(518,15052993577442018426905),(519,118761685901495),(520,129206173704365),(522,11812397102),(524,936862535235395630),(525,6936868843000473018281953585455155),(526,1013430327111262322),(527,3154452505),(530,50032745373715),(531,132503232192558),(534,114363102060590),(535,1558296054712647754),(536,986406529787338798),(537,3394610782210705539094),(539,1058466322848104590),(540,75264155662188648540119154),(544,4612136431718720839706),(546,71032915316054894205812850),(549,218255339962378),(550,1049437680767713326),(553,136349106012207),(554,1080963971965771799),(555,96768365805614),(562,1121523315976249390),(564,127008761372718),(565,30239791308823),(567,1017933926738837618),(571,871585959134056323021737304151),(574,127005405356078),(575,12322861933837510909966),(576,2914801762269296582678),(577,8782991532627495134653923331399694),(578,127558852730926),(579,43433863667734),(581,11437499269896189689875),(582,990912328974418034),(585,127008090284239),(586,932341891298746414),(589,194620672491619),(591,194621209395299),(592,129208120270962),(593,15705358563),(594,15436898419),(595,15705333875),(596,203417369485362),(601,1040432681274720302),(602,15100739608),(603,1058472919313989746),(614,132506654990382),(615,224307419086888),(616,1058466322915647630),(620,76171477148609492753850455),(622,87421510426670),(623,1117020816129196200),(626,1117015867454496920),(627,1117005966949474319),(628,1548344),(629,131951059501103),(630,1080963976328306711),(632,86743637538542289527496718),(634,1085494515131858990),(637,1013393482733314071),(639,623994626214584615929455706284),(640,127008761053230),(642,83016886444082),(643,8634058125025700208686),(644,113811265994798),(649,1135039063399415980),(650,124258908258418),(658,1441182120482643985),(660,968391028141899890),(661,127008761307182),(662,1080977169930641423),(666,127005002817582),(668,134705409581170),(670,124808731189362),(671,3691380761),(672,134155586650226),(673,134154512908402),(680,1067416340786896938),(681,5801393139456613075406372146102303),(683,517972787932479526),(684,463918595677175822),(685,1117024664621293736),(687,1017933926604423282),(688,1135043461982617780),(697,7707625169460216035147098670899272),(701,2332729673507765141262236760924182),(703,432),(711,213857293451274),(714,222653386473482),(717,224852409729034),(718,1747451636638908488),(719,15089887040847405711394),(720,3449143),(721,3481903),(722,3514655),(725,554660008236435892330417995916),(727,1044962120432017454),(728,100954161428939081547038734),(729,128658095661223),(731,3416349),(732,1058473471284658290),(733,3383583),(735,127008761372855),(736,1121520566459342962),(738,3547423),(742,3187043),(743,30225064172451617707278346),(744,87421510402193),(745,3186983),(748,11031603344631304355874),(752,463901001343385614),(753,1117015867252736089),(754,3547439),(761,23878351220449002249248790),(762,3547447),(763,1121496924475826326),(767,13208332681418425950255),(774,3547457),(775,1837523629186318408),(776,130869909538296972991258638),(777,3318099),(778,1121516718168154226),(779,1288077325875011610),(784,132505581248657),(785,50029859618835),(789,3514703),(791,8744743097464490475634),(792,7896134288640320413774),(793,96768164479022),(795,3449175),(796,3514711),(801,534855082268526168386226962446),(802,3514715),(803,1085496717980950733),(804,1585335794821455960),(806,3514721),(813,3449191),(814,3481959),(818,3481963),(819,122106119917489475364913186),(820,166029410197518),(821,100617260548239),(824,3449203),(828,1824007879146070043),(831,481935743771099215),(832,1135043460169736285),(833,120410483581133),(838,1040445322906222615),(841,420),(842,424),(843,1017933376915914866),(846,14943150779228225789974),(856,76472896852210410891444338),(858,129208187412594),(863,981902929555538035),(871,131956496113680),(878,53801811172330366824841242),(895,986407080079573106),(903,7140032177226189411709821834240087),(921,1040449724912812182),(923,132503030603822),(933,1032495794575179479632694444058),(936,409870999954382877),(941,9150666051479267893455),(944,1099007517198532722),(946,981902930159517811),(947,106394327572168925619912856),(949,287),(961,14942074387581001416719),(967,14351814606019314769930),(975,8634062632476034154611),(982,1058473471284396146),(988,986405979695562867),(991,58830448975883),(1003,623991298790492225148673056790),(1005,981902930159788147),(1006,124836680667673518697365535),(1007,127008090284185),(1014,2941215),(1016,132503030833198),(1017,2072816),(1018,253),(1020,9150593986187708997784),(1022,14497276047),(1023,120410952818802),(1024,3383599),(1026,1585320401255915597),(1027,428),(1028,2080587798),(1029,2080555022),(1030,413),(1033,6510280784),(1042,1121523314097201198),(1043,569518308734706944349917405206),(1050,2072824),(1051,1734183115005848895502),(1058,1013423728900579470),(1060,968374535870169230),(1062,9187523502030688821363),(1063,8634058129426230091926),(1065,1771099123350428139534),(1069,1771099121151404851214),(1071,1080987070233772121),(1079,113811735699610),(1086,491568),(1087,463901001410535438),(1089,8264961083726608728111),(1090,3416445),(1093,6510313552),(1095,1080965627676819609),(1097,15975704552955713871886),(1099,1135043460573380701),(1100,3416411),(1105,8486484121853924925523),(1106,9298140911124588765262),(1107,8389001245),(1111,1135030266030686301),(1113,127007553347726),(1114,175925618925585),(1124,136349642858551),(1136,132505044328590),(1140,131951059410991),(1143,113810661957786),(1154,120410617782426),(1157,136351858401432),(1164,1058466322915647686),(1167,1040449725517127830),(1168,50583642456090),(1170,563003285842837578),(1173,175930249510941),(1177,12618090908207934595091),(1178,12765709902292852490266),(1180,1139539913509396685),(1186,416),(1187,68725987016733),(1188,12282306713),(1189,68725987041368),(1190,1288077325875011598),(1194,30790016974870),(1195,14497276114),(1196,13960339658),(1197,118211594543306),(1198,15089999657227509891106),(1199,109412078534798),(1210,3652689537967054798858),(1211,1058466873409683661),(1212,8670983144970466771151),(1224,9298240006267967471818),(1246,127008761258150),(1248,1135043461982617789),(1249,1585335794821431325),(1253,458800),(1255,1035915336006549520),(1257,9298086840444423774296),(1258,127008090284191),(1259,118761685852343),(1263,1085496717980852429),(1265,106394770266968805148909648),(1275,4026982425),(1279,13097638680886774136866),(1282,13651153627726985224245),(1286,129207314809039),(1289,113808983597131),(1290,113810125045910),(1297,127558852665527),(1301,9298086833846011830353),(1307,29058629680),(1308,16980033590),(1309,1080978821413699752),(1310,16174727222),(1311,1490998),(1314,819742553087066140),(1316,1711543788650594357),(1317,14315123789751940145186),(1319,7600761199081552486428),(1321,14905419600110645796898),(1322,6510313560),(1335,16979836958),(1336,12349530255),(1340,16174530590),(1341,1294366),(1343,118761685827751),(1345,16711942240),(1350,26391433527334),(1354,128107534688406),(1355,76171182131347190535766170),(1357,15503999119),(1360,1753174),(1362,127007553347743),(1366,927828394320977935),(1368,12765628834750780792858),(1369,1008892086827352125),(1370,1135030261869445181),(1373,100954161410918086504693774),(1379,15100788766),(1387,121510666354899),(1392,1080977166776803345),(1393,1134992874514653275),(1395,9150634525731381903510),(1397,12322906976431257542726),(1400,118210855952538),(1415,136351522848936),(1417,124806650757288),(1420,8265069173412978876431),(1436,69519064483545852848431127),(1440,1117019163639275559),(1447,927841588997636144),(1449,1288072927291629590),(1450,252227419736555537),(1451,1080977170870165519),(1458,136904701304985),(1464,127007553347729),(1471,1085496717511073962),(1472,1080990368231252039),(1479,14020088509750865256508),(1485,111829881547431942942285874),(1487,15054155509445018583078),(1495,9150553435097082044446),(1497,175925551767569),(1498,1135020366264647741),(1502,1135043456008986717),(1504,1080987069696835665),(1506,3758481425),(1507,109412029908202684592807978),(1509,136351656902713),(1512,203417369329699),(1515,127008761258153),(1516,1441288229864570927),(1517,9298140877039728304144),(1518,138554572505149),(1519,1080983767805583387),(1522,8043744286519219970071),(1524,1441290435331063864),(1538,131953476337832),(1539,7600878292671192621082),(1541,1117005966950015057),(1542,1135039057962475613),(1543,106394770402113085169074273),(1552,1085481322938507406),(1556,16644972668),(1562,8080367511959618904086),(1569,2031841),(1570,118211392823450),(1572,193520556802128),(1573,16174923854),(1579,131953610391609),(1580,8486322008206566809616),(1584,1080990366620311591),(1589,1288072926217814033),(1593,1450044),(1595,1548336),(1597,1053962173465280654),(1600,517964540790104090),(1602,136354541535248),(1603,1117021358166696035),(1606,1116992773347270679),(1607,1288055334031802385),(1610,343),(1612,47834259308566),(1613,47832447049754),(1615,43433863667738),(1624,68725987041360),(1630,68725986951197),(1635,12322780866295170981919),(1645,9298167939323516395550),(1646,131951059468335),(1647,702640715096104976),(1651,1116971875579453455),(1655,9150639029324297617450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c02b811b056d 0x19c45e880d90b06 0xe7c40386930c72 0x52c3d381310662) (w 0x15e061803b03be 0xc6c20283ff1011 0xdb41d983711026 0x14c21882f30146)) (q (w 0x1c24220871682c7 0x185c02c81998df2 0x58c5508745036f 0x14c470857f0b8a) (w 0xec2c187a70076 0x7f62c1803a82c7 0x115c01780e90e29 0x9ae2bf85c503c6))) (q (q (w 0x1cdc38a84e701d1 0x1f342a885268543 0x204c4a383710f8e 0x1ff40bf8400856f) (w 0x5b457382b7080a 0x6620bfc4150186 0x1640bf8aa10c2e 0x7f413582450542)) (q (w 0x58c2bf85c50076 0x15c3d380a9018a 0x238434180a280af 0x3620bfc0530696) (w 0xedc0bf80d9992a 0x11bc01d8515073e 0x15e06184a300ae 0x4c20bfc16d19dd)))) (q (q (q (w 0x1f12098c057019a 0x9ae29b8199990e 0xcc41cf86930ce2 0x3340f880c30262) (w 0xe7c06c413180ae 0x8e4064833103b6 0x15c06681770262 0x15e01d80c30946)) (q (w 0x54c1498c73050d 0x169415040c981ba 0x3141c68163100e 0x15c01d805d0152) (w 0x49409b81c681b3 0x36406480ab084e 0x15e01d81df00ae 0x1de2026c7370099))) (q (q (w 0xea00fc7a9003e 0x91202bc0570b0e 0x3262bf85c5036e 0x3662bf8a37156a) (w 0x161c0a082210c65 0x7cc63b814a8263 0x4c40e787f103c6 0x94a098c0570076)) (q (w 0xe340668141082a 0xcda09bc0570262 0x1bba0b1c80d0c96 0x7f400f8163114e) (w 0x1cdc0f181f3079a 0x31409b81cf0fe2 0xec2c381310086 0x2f1c3ba401f80ae))))) (q (q (q (q (w 0xee3e487c30f2a 0x1e5202bc4551015 0xb64098cc99074e 0x2144a6802f18f6) (w 0x53a09bc57f0b8a 0x1e3c0ba814f8cbe 0x163c16c814e82c7 0x58c405802f18f6)) (q (w 0x1f4c658894b05fe 0x1ecc3e1874300d6 0xd6405a80b90e4a 0x129415d86950cba) (w 0x1c4153414f8f2a 0x15fc2e2814f01ce 0x2a8409b8742829f 0x1c4425282bb029e))) (q (q (w 0x154a09bc7f3003e 0x2a845f28313126a 0x3a401782a704fa 0x202444c85c500e2) (w 0x1c4406189450afe 0x7c06182e90152 0x8444ab414f8fe6 0x58e2e082a70002)) (q (w 0xcd408787b30741 0xb6419982ed1932 0x25340178c7b06d6 0x2e42bf85c5010a) (w 0xdc420487430c2e 0x1e543e98cb11296 0x58c550857f0b8a 0x4dc0a787110946)))) (q (q (q (w 0x4de3f987d1003e 0x1ac3ba80090f91 0xaec14f80b50172 0x2634a8665094a) (w 0x2e4217835b0081 0xfbc1d3894d016a 0xec08880091542 0x1e54658844f15c2)) (q (w 0x171432286650fa6 0x15fc40386950e86 0x2625287110576 0x7c3f98137000e) (w 0x2a843b583148077 0xee3a1803b0083 0x19fa05ac8270ed9 0x1f24402844f0742))) (q (q (w 0x1c943d987750fa6 0x17c00e8409016a 0x2a8430b8085129a 0x20342e2864b000e) (w 0x1c4401d87430afe 0x7c3f981370012 0x30c02e40098f4a 0x17e252818a8077)) (q (w 0x1e6416280a9053d 0x1d142c187d90082 0x1e9c00f80090e2a 0x22020c0090b0e) (w 0x284c12340b58b06 0x6643e5816d1962 0x1e6411081c90fb2 0x2e600f8041016a)))))) (q (q (q (q (q (w 0x167c49283c30c1d 0x88c1b585030626 0xdf45d982ff06e2 0x1f2c4a58cb11492) (w 0x1e643ec86810d76 0x1a143dd87290442 0x1342bf880d0c1a 0x7c02080b50012)) (q (w 0x242c387450172 0x2e62c387a6809b 0x1672026c009009a 0x19fc1e1837706c2) (w 0x32c410c88051562 0x1a043bb87cb1296 0x1e643dd87290fb2 0x2034325857f0b8a))) (q (q (w 0x2d438a88070c8a 0x1e9c020804d003e 0x10c004c0090b0e 0x7c252818b0083) (w 0x9c406d80ca8087 0x2400f80c30086 0x5b40a081cc8087 0x1e643bb87cb178e)) (q (w 0x1a5433282210f8a 0x1040218009003e 0x5c41e682cc8083 0x7c02184a30082) (w 0x161c01e401f8012 0xea004c009003e 0x5fc02e401f818e 0x31c02a83010626)))) (q (q (q (w 0x31c3cf8009003e 0x7e00480cf003e 0xae41448a3b0831 0x125402a81ab0a3e) (w 0x1294061828300be 0x1e542288c808077 0x22bc64087988083 0x2a455080410b06)) (q (w 0x441f980c100b2 0x33c00f803b06f2 0xbe2020c7a70012 0x19fc49288af01e6) (w 0xe9c3a287cb0632 0x2a8441a87770f32 0x33c01d86930c6e 0x2e6c1d3841a8087))) (q (q (w 0x1e2c3d1876f05be 0x19c4021873b0f42 0x2a8402086930c6e 0x24067801f0076) (w 0xee02782ea803f 0x31c06784dd0bc5 0x31c0678aa10176 0x722020c7a70012)) (q (w 0xd1c2be40438186 0x14e4589850f0822 0x13614580dd0156 0xf8c32e84bf0f89) (w 0x1f644a589210d2a 0x13445787a70f32 0x13c0e28289024e 0xe34021818b092e))))) (q (q (q (q (w 0x30c01d80a90182 0x7c00480cf1542 0x33434b40438082 0x33c00883f30946) (w 0x104021850706f2 0x52a00fc009003e 0x2f2c28281f109d2 0x13602784dd01e2)) (q (w 0x2ac202fc0091472 0x1f2c3bb86f508a2 0x17c05480c10f32 0x7c02088070c8a) (w 0x10e3d380090086 0x2952026c04d0011 0x11dc45780f90bc6 0x2a8451f804d0182))) (q (q (w 0x104021880d0c96 0x1e9c00480cf003e 0x7c1148008803f 0x112413b842c803f) (w 0x31c1f980010886 0x31c01d40418012 0x160400f403b8012 0x30d418786308087)) (q (w 0xe7c0388aa11932 0x13c26e833105ce 0x31c06780410076 0x2a0c00f403b8012) (w 0xde201dc03b0083 0x1541f982eb0022 0x295407a8ae2809b 0x278c42f8bc10f2a)))) (q (q (q (w 0x192c26e85870b02 0x2a8400f804d101a 0x13601d8009019e 0xdc42c088af1115) (w 0x15602a82b90832 0x1e443c982c705c1 0x2a844458c8106e2 0x1a5c283816d019e)) (q (w 0x141c0668043115e 0x7c06780550946 0x13406080a90076 0xa5c52a40438012) (w 0x161c2c088af1116 0x30401d80cf003e 0x1040218009009a 0x150200fcc430013))) (q (q (w 0x15c550403b9382 0xee0bb803a8083 0x10e0b981e10249 0x260048589003d) (w 0x1b2a00fc92b0de9 0x432026cbb513ee 0x2a8202ac87d005e 0x11a43cf405f800e)) (q (w 0x2d606184a70012 0x1f643cc80af0881 0x2be3dd87290f4e 0x2ee3a382c30e69) (w 0x67a05ec0bd0d3d 0x30c00487d1094e 0x42206ec05d01b7 0x1334004410d8562))))))) (q (q (q (q (q (q (w 0x162c08641378fa2 0xd9a086c145043a 0x4340a0c4f5001a 0x160c19883b70076) (w 0x30c09b87d10012 0x49201dc0dd0296 0x2bc02c410d8282 0x2b408640af8e2a)) (q (w 0x162c0a5803b015e 0x5cc3e880090b06 0x5dc0a082388077 0x1f4406e803b0012) (w 0x109c0a281c68077 0x243e8803b044e 0x3a401780148077 0x201c40485a500e2))) (q (q (w 0x121417b81690e22 0x2401d80a9028a 0x1d0c64d8710815f 0xec05480af1542) (w 0x12142918184815f 0x1c1a06ec19f0ffe 0x3745508c070192 0x2a40628145043a)) (q (w 0x160c2c581370076 0x37600480db015e 0x121429182210309 0x50600480af033e) (w 0x1c0466d80bd0e0d 0x301c37c820d0e0a 0x2a40688145043a 0x160c2c581370076)))) (q (q (q (w 0x37400480db015e 0xda205ec1411542 0x2a8405e88af0192 0x162c2c180dd0282) (w 0xec0548137015e 0x148c1a6403b8186 0x3260e6800d017b 0xe3203bc14500ed)) (q (w 0x2bc00481450192 0xf601e803b8076 0x131c1df801102cd 0x50c0618173094e) (w 0x642057c0090076 0xa643f884b30412 0xf40a180af038e 0x1052057c0090076))) (q (q (w 0x2bc0c082b5017a 0x2401d8143007a 0x39412c82408077 0x19e433f852f022e) (w 0x140c2d88031089e 0xc6412381ed15d6 0x1f243ba87d30f2a 0x17d43a187250f66)) (q (w 0x15fc38887a50c56 0xc6061816d100e 0x1c4405d80850261 0x132c05a8aa105b2) (w 0x16040a2852b08d2 0x30c25380090076 0x2a840e780d8807b 0x160406284690a02))))) (q (q (q (q (w 0x162405480c3094e 0xf601d8009007a 0x14ac26582d90061 0x4941098581028a) (w 0x5cc06184a708ca 0xec0048589007a 0x4740d482728063 0x114006882503de)) (q (w 0xc40a281cd038e 0x15a018c0090076 0x52c388829300aa 0x2f6a01ecaa10a7a) (w 0x169404288a518d6 0x1e9440387431116 0xcc2022cbc10e22 0xbdc5508045007a))) (q (q (w 0x209409c82f503c2 0x16040b9812508ca 0xc416d803b0b12 0x6a4589403d8012) (w 0x3454d81c7104a 0xf408a8067028a 0x8201ec0090076 0x156004803b09ae)) (q (w 0x73c02280c501b1 0x78417b81851542 0x11944128055001a 0x16242c08173024a) (w 0xf405480090076 0x2401e80a900ee 0x5402d811c807b 0x14c28488b30002)))) (q (q (q (w 0x8e200ac14505ea 0x1ff4020404598ee 0x34388834d0ace 0x1140e78185005e) (w 0x624004811b044e 0x106018803b007a 0x15fc3a1825503fd 0x2a841dd82330e22)) (q (w 0x2ac05680c5000e 0xec01e81f90082 0x36455040458062 0xc1c181831080a7) (w 0xd5c05184d505de 0x73c23e83990052 0xedc21f843b00a6 0x5402280cb0772))) (q (q (w 0x162402080a9028a 0xf408f851303f2 0xc416d803b0b02 0x5601d85870012) (w 0x58400681070b5d 0x50c01d829104ca 0xfca00ac009002a 0x5cc29a40018002)) (q (w 0x3b4014c0150012 0xc60048015019e 0x494412804f12bd 0x5cc00a80090fa2) (w 0x73c0a2800e8077 0xa4c43e80150012 0xc401d811b0472 0x3e00a80090a6a)))))) (q (q (q (q (q (w 0x843d28bc11115 0x22bc0148043089a 0x16040608589018e 0x3c02780090fa2) (w 0x24843ca4021802a 0x2a401081f9073e 0xc42c480c7115e 0x160400a800f0182)) (q (w 0x5400485350fa2 0x240b9810c801f 0x2400a8535001e 0x1e9c07c84768043) (w 0x193414983ad1796 0x8c42a18001100e 0x8e4056858b0156 0x840678aa10236))) (q (q (w 0x5401885830b0e 0x13641b44001801e 0x22bc0a284cd043a 0x2a406380c10b16) (w 0x160c2c381eb0002 0x24550800f0062 0x541148015019e 0x8fc59c89548003)) (q (w 0x3a2004c6930b42 0x7da007c80b02fa 0x19e408b40158bb2 0x8fa014c7910043) (w 0x7da018c1f504ae 0x176c529887d0552 0xc4c212844b0f06 0xd3c19487951322)))) (q (q (q (w 0x3c0178b570072 0x48c35b87d309c6 0x168c3d987110e4a 0x3ec06f403b8d2a) (w 0xf603587c90162 0x19742d080310076 0x1a5434985a50b46 0x1f0c3e98c61100e)) (q (w 0x1fcc39287b30e86 0x160c020c001094a 0x1694334800e8087 0x3e34a85a3100e) (w 0x1e0c4ba8a5303b1 0xc4c16c8425097e 0xe4c3cc836b06da 0x1aec0188149086e))) (q (q (w 0x1eec3948b0f0eee 0xbc01f80390066 0x409787d9001e 0x129414e84e30086) (w 0x168434a865d0082 0x1d1438a87c50d26 0x5e42cd8b9e8063 0x21fc2f0806502aa)) (q (w 0x12f434986711016 0x10e34a865d025e 0xbc01f8c210eed 0x17fc02186bb05b2) (w 0x1ca40cc87cb0246 0x10e34a865d0f76 0x11638a80010f8a 0xc602080310e8a))))) (q (q (q (q (w 0xdc41c783930749 0x421b804f86da 0x166c2674053805e 0x65c0df82fd02aa) (w 0x161c01840558aae 0x5b411340318082 0x1694097803a8083 0x12943f987c3100e)) (q (w 0x1d0c00080310426 0x15e17e81748077 0x1c943d9803d0fa5 0x168c109812f0fe6) (w 0x1d0c3e186950cba 0xee01880010076 0x6f201ec12f1519 0xa202dc6950b46))) (q (q (w 0xaa43b980e7086e 0x1694094846b005e 0x2a3402d887d061a 0xc41098001100e) (w 0x1f1c38687ab0e42 0x8f433c82a28053 0x202c4a680e900fe 0x201c2d286130372)) (q (w 0x122a032c6930ce2 0x70401c87830f1e 0x1a4c2d185a100ca 0x292c2e6849b0d2a) (w 0x84c000802914a6 0x1eac39084e30062 0xa601880410e1a 0x8e011825d02dd)))) (q (q (q (w 0xa601d85830051 0x52020c5870075 0x21f412c82a90f76 0x4bc01e81111396) (w 0x138c3ec86950b46 0x1fc24540158002 0xb640298776807b 0x74401e8975097e)) (q (w 0xcc020801503a6 0x84c007803f0072 0x4bc271803b0062 0x1a5432e88070c9a) (w 0x401486930b42 0x540208714802b 0x1d1200ac03b0b06 0x11200ac0150082))) (q (q (w 0x28f400a803b0b0e 0xa61c480158076 0x2a82018c8a3013d 0xdb416c80310c42) (w 0xcc359839309a2 0x327c3b98029005e 0xa600a80a90002 0x1b7c3cc810505f5)) (q (w 0xe4c268836b0626 0xbc2c387d919ce 0x201c32284e3001e 0x312c000880900f2) (w 0x2a40008c9f0052 0x1cea007ca79002a 0x1ce418989350b16 0x3a401784d106d6)))))))) (q (q (q (q (q (q (q (w 0x1a8c2d286450726 0x327c09188070e6a 0x1c6439e86fb0e8e 0x540548001001e) (w 0x1c41a78764801f 0x169430b8aa11012 0x3a45ab80a9100e 0x169400a80a9094a)) (q (w 0x1c44000800f100e 0x3e0078743001e 0x3a014c02f00b5 0x15c25e400f8fea) (w 0x1974392806b0bfe 0x1aca018c12f0d2a 0x327c3b987c30c42 0x201c2d28001191e))) (q (q (w 0x161c021403b8152 0x169430b8aa10076 0x400780a9100e 0x2a8401d8031002a) (w 0x202407486170072 0x169400a80a9193e 0x29ec000800f100e 0xcf43ba400f947e)) (q (w 0x202430b80711542 0x15fc2e2803f005e 0xc6041875a802b 0x2f7c2bd81030f49) (w 0x185c346403b8f2a 0x1062bf85c51012 0x90a021c03f0eed 0x2a6c01840458372)))) (q (q (q (w 0x15e23581be8063 0x112032c2b31541 0x15fc10d80458bea 0x121c00040679192) (w 0x1b6c21187de80ef 0x281204fc80b00f2 0x19e432a8a530936 0xacc04f8aa0815b)) (q (w 0x27e388800f0fa2 0x6fc0e081930045 0x70411e85368047 0x241424b816d073e) (w 0x15fc2f2864716fe 0x1b7a057c6930ce2 0x1c400080af0402 0x1eec0568798815f))) (q (q (w 0x19a405480af0fb2 0x179433880e900ae 0x15fc34980790b4a 0x12e4000880b100e) (w 0x3c2c3806509c6 0x27a056c09f0fea 0x27e05687150b0e 0x404f858716ad)) (q (w 0x27c0008043015f 0x27c0578714813f 0x292c12b892a813f 0xc643c7822d015f) (w 0x100416c8cc7063a 0x1ecc3e486db0846 0x1fc038866900ae 0x3a4306862b00f2))))) (q (q (q (q (w 0x16944a68aa10fa6 0x15fc2f2880b100e 0x1dd400087f5013e 0x2d63e8800116ae) (w 0x15fc306892b04c1 0x8ec1c081c08177 0x1b7c35d80bb04ae 0x1e403f87cb0f76)) (q (w 0x202c02b81d303aa 0x15e000857f0bca 0xc6452a84050c85 0x2ee3cc88970f4e) (w 0x10c2c380570fb1 0x43fa80b50b0e 0x29e43888043813e 0x8f401140438086))) (q (q (w 0x247c24b839f0a6e 0x3a43928aa10062 0x19c4038807f010a 0x1a4c40585a50bca) (w 0x8e00088070afe 0x10cc21780d31891 0x8a02bc44f080e 0xc4032402389c6)) (q (w 0x19a011c023094e 0x10c00080830056 0x5aa015c02f001e 0x10dc0158aa10076) (w 0x5405480e50e4a 0xbc1ac84b90002 0xee00780430046 0x1e9465e803d05a1)))) (q (q (q (w 0x132c4228371024e 0x169421582f516e2 0xe1c2bf85f5100e 0x2a84072872502d6) (w 0xec2538031002a 0x1f4c0008023005e 0x5600787f50086 0x82c2c780af114d)) (q (w 0xfc41d3871d0f36 0xb640d08aa11266 0x39402984370056 0x193430686710152) (w 0x15fc34980410c72 0x1fd40218015100e 0xcc01c802f001e 0x2dc2011c001015a))) (q (q (w 0xcc015c6bb0726 0xb2455080851016 0x542c38001094e 0x3e00780430046) (w 0x28fc0078a790e22 0x5602481e4801f 0x8e0a3810704a1 0x16340118b6506b9)) (q (w 0xa42011c00f0fe6 0x121a018c269027a 0xe601f857f1126 0x5ec09e80b70249) (w 0xee127825302a6 0x255a011c12d0045 0xd24126832f087e 0xb740d380b7030e)))))) (q (q (q (q (q (w 0x85a01ec28f05aa 0x160401e404192ba 0x1f440078023094a 0x10e4eb80a2807b) (w 0xce40748025031d 0x1e943c287c31576 0x1c943d98b570eea 0x440385a50c56)) (q (w 0x1e12011c03d0046 0x16945ab87750906 0xf400088070afe 0x1b6a011c7110046) (w 0x1bc20684050456 0x1b2012c7a50f66 0x9c1d980e116ca 0x112460681dd04fe))) (q (q (w 0x84c2a58c050aee 0x1c405480250b3e 0x180c2dd80eb01d2 0xc439287b3057a) (w 0x40e981d111d2 0x1e9432881cb0d16 0x24436d40278fa6 0x1ecc037840d004a)) (q (w 0x1e52012c7a50396 0x167c013854b171e 0x1944345802512ba 0x1e943e987250f66) (w 0x9e00081d303a2 0x9d40b681330381 0x19e43ca403d846a 0x294c52585d3007a)))) (q (q (q (w 0xaf45f480e9054a 0x9c30685e50b8a 0x1f4c3ba87250f66 0x40e980310972) (w 0x2442618400804f 0xa42018c423109a 0x9e0138255028e 0x97c14880310db5)) (q (w 0xafc160895d04aa 0x194401287dd0c06 0x1ecc0008027033a 0x963e987750e4a) (w 0x92464f80a90f3d 0x85a013c7750f0a 0x1b6c32687bf059e 0x201c19c880b193e))) (q (q (w 0x4012806b060a 0x1f4c3ba87250f66 0x9c3e887c90f4a 0x400787f316ae) (w 0x8e388812d0046 0x1041d640258b0e 0x201c32681cb0502 0xa044ae82bc804f)) (q (w 0xc604581d103a6 0xb2a01ec6030c96 0x222c52a854906ee 0x79c24b8bbd0a66) (w 0x1b7c00d8b0f053a 0x1e9c35d8339007a 0x19c425481d5101a 0x179433487d90d26))))) (q (q (q (q (w 0x7c404085830afe 0xe403880a90076 0xfc1f08487193e 0x29541f38cc68077) (w 0x79c0ac8bbd0626 0x6c1568b0f016e 0x18ac3d386bb0dbe 0x121c03d8071100e)) (q (w 0xe40ea803b1542 0x16fa00dc0010b06 0xf9201cc01b094e 0xe405487870f3e) (w 0x160c012801b193e 0x162c000800f0046 0x943bb401b8046 0x30a4011401b8036))) (q (q (w 0x3bc0214039804a 0xb7c192403b87a2 0xf43d3404180c6 0x1e1c01d858b0dbe) (w 0x138c21586470082 0x1eec0548001007e 0x225c52485ce8077 0x1bd408187bb0ade)) (q (w 0xec3cc87510432 0x1eec09186110d76 0x1834403862b0b4a 0x1794334880d0d0a) (w 0x121c64f87c500c6 0x1294000857f007e 0x6bc1d6403b8eee 0x152c15285ed0a66)))) (q (q (q (w 0x74402a812b0b2a 0x1f140cc86110f7e 0x1a4c33887bb0f96 0x15fc2f2803f0cd2) (w 0x1ddc2438c9f00c6 0x9400d80390076 0x6e011800f0002 0x6e00d80250e29)) (q (w 0x1f44011c00f002e 0x1e6432487d8804b 0x148448c40398f4e 0xbd451180030fb6) (w 0x6c012800f04f2 0x103c18487da8077 0x129401289df0006 0x96007801b0076))) (q (q (w 0xe7c33581f104d5 0x19c400c8099063e 0x6c011803b0d26 0x3c0018025001e) (w 0x11c1c340038036 0x6604a85d0801f 0x83c0a5829309d5 0x8e0b680288037)) (q (w 0x9602e816d00d1 0x15fc3068c5717d1 0xc07a858101f2 0xee08f818c8053) (w 0x106125805d041e 0x275420284230299 0x220a021c0030002 0x6ec27b87b90096))))))) (q (q (q (q (q (q (w 0x17401180f1010e 0x23a42c080030086 0x8e0148bc10002 0x8c02e803b0035) (w 0x9200dc0010052 0x400d802911d2 0x2a406081d68037 0x1604001801b0047)) (q (w 0x3c447480728037 0x6fa012c0930ba2 0x942bf40298a5a 0x8c00d80030002) (w 0xf4a00dc0030b02 0x15fc47480f30c1a 0x129c27b805c8047 0x23bc028836f0996))) (q (q (w 0x9600d800305ea 0x2a3201dc28517d1 0xec07a88e918c2 0x183402e816d0e86) (w 0x285404385810afe 0x6c0018001004a 0x2a42c081d6804b 0x9600180250182)) (q (w 0x1f4401280170035 0x293a00dc587002f 0x7c3ec40258556 0x19345e58c0f01ea) (w 0x7e2bf860d100e 0x274a021c0f51565 0x2a6c20284f7070a 0x2c04a89d50e66)))) (q (q (q (w 0x11c0ea8c58808f 0x15fc02d85e50382 0x64078802f0b06 0x1740b68001012a) (w 0x160c00b40478006 0x3e403880128093 0x30d2009caa10ba2 0x1d1407985e3052a)) (q (w 0x4c403864d08ee 0xc02380491542 0x1afa009c01b002e 0x26a023c09515e2) (w 0x1c3a025caa10bc6 0x124550804b01f2 0x4c403864d008e 0x402080030036))) (q (q (w 0x4c05c80168027 0x101460588128027 0x161c42480190ffa 0x6600980170006) (w 0x13dc269827508ed 0x3454d84c91542 0x1564354400b8016 0x1dda006c6ab0d66)) (q (w 0x1934005800d08fe 0xbc02488070c56 0x17443dc80f10626 0xc2c380190126) (w 0x303a005c013002e 0x1744403864d0b06 0xc2c3800b0126 0x161c3d38013002e))))) (q (q (q (q (w 0x56c27f400b802e 0x10a4137890b152a 0x2942c384e50ff2 0x1ff41d9808114e2) (w 0xcc43cf824b01e2 0xc00080490126 0x2e0058013002e 0x1e9c403864d181d)) (q (w 0x160c04985d10b0e 0x5c00180130016 0x1cec29286d08017 0x18342c189e3074a) (w 0xdc4403857f0c9a 0x440908aa10646 0x28546228437010e 0x2c001800100a2))) (q (q (w 0x21bc0008041002e 0x28aa005c0030016 0x7c07c8453004a 0x160c45787a71892) (w 0x42c388070c9a 0x5c00580c70182 0x1104376400d8006 0x32043c5871d0f36)) (q (w 0x19c40d08583115e 0x1e6a008caa10d26 0x1641cf892b1242 0x2a413d83fd04aa) (w 0x183404980c1018e 0x11dc55040138afe 0x101400985e301f2 0x1e9c4038a550c9a)))) (q (q (q (w 0x5c2c18587115e 0xc00580c70182 0x2cc001400d801a 0x4400b400d801a) (w 0x2c06380c10152 0x1614005c00d0006 0xeb466f86bc801b 0x229c0d24011978a)) (q (w 0x162c07e88e90fa6 0x4001800b001a 0x1c405481a28007 0x1840008b5301d2) (w 0x184000803f0006 0x363b5800b8006 0x4e365825b0e69 0xc1ca80770ee9))) (q (q (w 0x660018006802f 0x1cec36280310e8d 0x6542bf401b8e7a 0x272c0e88036803f) (w 0xc60018182804b 0x95445a86cf17d1 0x2c2dd86030062 0x162c3fa8ac70002)) (q (w 0x11e2c180188083 0x1dc39a80130615 0x11c55083550027 0x2024c0010006) (w 0x1b7a025cb4f061a 0x1794334801b00f2 0x15fc243864d0c1a 0x1c2c3803f100e)))))) (q (q (q (q (q (w 0x202a00dc0030002 0x1de403c80370372 0x1dc438d86cb0e6a 0x1c2c38bcb0036) (w 0x4001804b03a2 0xc009401b8092 0x6c55083550002 0x203401e853e8027)) (q (w 0x1c2437c87170037 0x1c0438386fb14de 0x4e00080130d82 0x13ec24340498b0a) (w 0x1aa4081804c8097 0x13ec12d804b16aa 0x4c25a80010336 0x4e0098ac70092))) (q (q (w 0x201c2d2800b14dd 0x76401340498026 0x107c0248717007a 0x1be438486c10e0e) (w 0x201c40685a50016 0x4c00180610002 0x4e0068012804f 0xf6001858b000d)) (q (w 0x4c38a8589004d 0x31c04981a28027 0x2f5c09240278006 0x157c19580b70146) (w 0x128454b81870312 0x135c35a40498006 0x12840c480b7024a 0x1e52025c4a1088a)))) (q (q (q (w 0x6c3e9404d87be 0x1e9436d87b30e4a 0x42c087750e86 0x1460638c348037) (w 0x1ecc39284ed009a 0x1dd43a187a50db6 0x6c00c8aa10bc6 0x6c200dc0130002)) (q (w 0x87c101404d939e 0x90c11f80750226 0x27dc0e8804d025e 0x96c29f8bc5083e) (w 0x15fc2fa80030002 0x6a026c6930cb6 0xc17240538b0e 0xaa4097803680ab))) (q (q (w 0x1b4c36186e10dae 0x15401bc04d075a 0xc51f85830002 0x16e06381c2809b) (w 0x16402ec2ab0fb1 0x20343258c0f01ea 0x220c02187a880c7 0x160c1d6805b00c6)) (q (w 0x14c5e5804d0006 0x10e00080130036 0x160c406864b0071 0x7c464689548073) (w 0xeb414982af009b 0x10c0298bcb1542 0x178c01c8a3f0026 0x6e00d80530086))))) (q (q (q (q (w 0x13b40da40398b12 0x162c01c87d08087 0x9c009401b8036 0x2b5c2be40398036) (w 0xa2c117822509e6 0x93c09d826f062e 0x6416680930302 0x5c400982d30b02)) (q (w 0x14e01c80030036 0x93c2d9815d0d61 0x5c400980970302 0x1d9a02dc0030036) (w 0x14c02d880d0c96 0x6c0b880130536 0x1d9a029c0390006 0x9545f4860b0c9a))) (q (q (w 0x5c40d1824f0182 0xe402980190006 0x4c04980130036 0x1d2c3c540398036) (w 0xaac20286050686 0x22bc02c8a7f1256 0x68c05480c1056a 0x38c04b8baf0302)) (q (w 0x9c001800502e2 0xd0c36e878a80a7 0x95445780590556 0x68c12780a90182) (w 0x9c02985e30126 0xc00281710b0e 0x6c01c85830026 0xa2013c585000b)))) (q (q (q (w 0x3f430188e91002 0x93c093825517d2 0x5c4049818101ee 0x4c01380030002) (w 0x12009c0050036 0x1e9a002c0130b16 0x4e0018587073a 0x2a843a1830b0e21)) (q (w 0x11c2c08bcb0002 0xc002835900c2 0xc18580008037 0x6e2c1801a804f) (w 0xc2a014c4a1069d 0x1b6c000800304b6 0x6455087110e86 0xc002835900c2))) (q (q (w 0xee44ad40398b0e 0x14e0be829e808f 0x141b180130031 0x9c3a240138006) (w 0xe45e580131542 0xc002835900c2 0x9e017804e8027 0x213c1da858b0851)) (q (w 0x9c4058071123e 0x20345e2864b000e 0x41ec849305e2 0x57c09240078006) (w 0x1a5c2dc84b70156 0xc2c3a2402785ea 0x400980071542 0x18401c8bcb0036))))))))) (q (q (q (q (q (q (w 0x1c54001800506b2 0xcb402340078072 0x11440540138006 0x1d14000857f1396) (w 0x6e001835900c2 0x2436986c30405 0xc000807900fe 0x7440e9801b0e8a)) (q (w 0x2f2c00089cb075a 0xd640308039000e 0xe438a8003000a 0x1f4c4a58794800f) (w 0x1e94028885f0f4a 0x160442f86db00fa 0x29c55085870b12 0xd640308007147e))) (q (q (w 0x156a004c003000a 0x16e425b852102be 0x6e0018aa505ea 0x42017c0091069) (w 0xabc0a580c1001e 0xeb4149801b0002 0xbc0598aa1009a 0xd640308a3f1796)) (q (w 0x1400380090006 0x3d41428cdc8013 0x28fc40686030076 0x4001835900c2) (w 0x16042c38005000e 0x160c021805e801f 0x240078bcb0002 0xc002835900c2)))) (q (q (q (w 0x2d0401287d88023 0xc00087bb0e52 0x2f2c00880368037 0x1840038009001e) (w 0x14000800306b2 0x1a8c1558a448013 0x243a38bc5075a 0x40078bcb0022)) (q (w 0xc002835900c2 0x6543b94005800e 0x4001857f090e 0xc00f8000800f) (w 0x25343f685fe8013 0x1c445ab8b810f86 0x461e58778801f 0x127c0c9825713fd))) (q (q (w 0x13c441b84810be6 0x1ecc0078085129a 0x2d5c392877518c2 0x3e00080030e22) (w 0x7e00186150009 0x1e5508085000d 0x30345ee80d51385 0x2fa43d987d307a6)) (q (w 0x180c32587250f4a 0x185c2de85bb0b6e 0x2a4062874300b2 0x160400183950092) (w 0x1d0a012c01f1542 0x1c44012801f000e 0xe5c2d58108804b 0x4fc3d689bd02ca))))) (q (q (q (q (w 0x81401681251536 0xc250828d1272 0x2a8200ac58d002a 0x5400c8743001e) (w 0x542007c4e3004a 0x1e8200ac0850142 0x1d0c04280150012 0xc00980291542)) (q (w 0x3e3f98711001e 0x214009c4870eed 0xe542c38001002b 0x3c02a8aa10006) (w 0x9600785870e8a 0x214c58c803f0021 0x46c26f8527039e 0x1642a1826d0ac2))) (q (q (w 0x3140b680cd12ee 0x85420280ef0152 0x7a41d485290c5e 0xc1dc808f12ae) (w 0x42c38583000a 0x4400387448023 0x1c540078587004a 0x150a003c00f0b0e)) (q (w 0xedc1ed84fd019a 0xe2c1a5851d068a 0x3c003832d12b2 0x2342fb40078006) (w 0x3e0018171000a 0x60c4a482630249 0xc007858d05a6 0x13a40fd4011800a)))) (q (q (q (w 0x8dc12a82631626 0x160c2c381831292 0x1400180070022 0x1e0c33383bc800f) (w 0x96412b8409080e 0xc2c09a880b0c46 0x2140018001101a 0x151c3b04011889e)) (q (w 0x101c02b8573073e 0x192c3248c490812 0x16f42dd8899110a 0x2f7a012c44f09c6) (w 0x253430b816b01fe 0x1e543e987b3004a 0xe540028001010a 0x15402583591542))) (q (q (w 0x1e943a180030b02 0x243e14025800e 0x2a843a1802d810a 0x9638880250032) (w 0x2200bc085002d 0x1e9c3cc87d900a6 0xbe00087c50e52 0x60a012c0250fa1)) (q (w 0xb4c0028003111e 0x163201bc003004a 0x3e0128037001e 0x161c00740258b06) (w 0x15400a8aa0806f 0xdc3a280370002 0x541648026802b 0x1c00184a1053a)))))) (q (q (q (q (q (w 0x138c0174015801e 0x5401280070e8a 0x243e24007806e 0x2a843a28009810a) (w 0xdc00a8007004b 0x55a003c0370e2a 0x2c4c0d680b70a16 0x9541338263040e)) (q (w 0x2c2dd86030062 0x3c0018583000a 0x3c2c38715000e 0x1a005c589000f) (w 0x5c3a1400f8b0a 0x154550858b0052 0x5600780070006 0x107200bc3b712f1))) (q (q (w 0x3212013c0050006 0x1f5c097885b03aa 0x2140808105155a 0x66c0008005013a) (w 0x5c0858a0c8053 0x540138aa10052 0x2c0038003001e 0x7545a0885a801f)) (q (w 0x1a00ac6bb0066 0x41400a4017807a 0x400b8aa1010a 0x3c08c800b000a) (w 0x1c0cd80070006 0x1c0208007158e 0xc21c848c800f 0x6e41e9400b818a)))) (q (q (q (w 0x15fc405860305da 0x645508085101a 0x161c2c080010006 0x21f44ae87d2801f) (w 0xbb417181b90c3e 0x2fc64c87b30e4a 0x10242038259003a 0xc2c404857f1016)) (q (w 0x10ac0018487186a 0x406280d10972 0x31401a87a50b02 0x3c0058aa10006) (w 0xb4550400b8b0e 0x35c2c3800b003e 0x45c34e87948017 0x6e443e87d30552))) (q (q (w 0x16943d9872505da 0x15fc405825904ae 0x2a84042830b100e 0x160400080030032) (w 0x1c4406b85870016 0x3e3e8800b8b0e 0x327c04440158b06 0x1bfc05480c5080a)) (q (w 0xc0098071006a 0x5e00a80010016 0x5c24982d701dd 0x200bc0050006) (w 0x202c019802b0026 0x400b8aa1010a 0x2c3a2800f0016 0x1ddc01f80ba802f))))) (q (q (q (w 0x400980710f96 0x1c00a80170016 0x763408a548033 0x1e7438f81230d5d) (w 0x124c2028621003a 0x3c00580010032 0x42007c015002e 0xbb43cc810f0f76)) (q (w 0x1e9c04280030afe 0x2a8404280130fb2 0x5c0058001001e 0x3e0058745002a) (w 0xc00a81b30049 0x2c00780070946 0x292412c80208007 0x225c00d80b1053e))) (q (q (w 0x1e9c3e587d90f32 0x180c3dd87c50e52 0x434a85a3101a 0x251444280091542) (w 0x3c0038003002a 0x1c5400587450016 0xe53d800d0016 0xe0018c430b12)) (q (w 0x42c080f90045 0x1e3e88003000a 0x180c07c805d17b1 0x1640028001101a) (w 0x160c2c3800501e6 0x3000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h67 h69 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564744 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1259,(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3866⟩,⟨(R u80 Z816 80),(R u98 Z1826 98),Z2753,Z3969⟩,⟨Z1048,(R Z2034 u56 56),(R u128 (R u127 Z3291 127) 128),Z4117⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1305 18),Z2258,Z3661⟩,⟨(R Z590 u16 16),Z1510,Z2525,Z3898⟩,⟨(R u82 Z912 82),Z1874,(R u128 Z2902 128),Z4005⟩,⟨(R u82 Z1103 82),Z2065,Z3333,Z4135⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1364 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3735⟩,⟨Z647,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2623,Z3919⟩,⟨(R u67 Z960 67),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4045⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2116 u73 73) u97 97),Z3464,Z4152⟩⟩,⟨⟨(R u1 Z411 1),(R Z1418 u60 60),Z2345,Z3800⟩,⟨Z722,(R Z1768 u3 3),Z2699,Z3939⟩,⟨(R u82 Z1007 82),(R Z1982 u55 55),Z3017,Z4093⟩,⟨Z1214,Z2170,Z3540,Z1214⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1268,Z2228,Z3617⟩,⟨Z544,Z1490,Z2435,Z3875⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1836 98),Z2782,Z3973⟩,⟨Z1064,Z2042,(R u128 (R u127 Z3296 127) 128),Z4123⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u82 Z1322 82),Z2275,Z3684⟩,⟨Z618,(R u32 Z1515 32),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨Z922,Z1881,Z2912,(R Z4013 u60 60)⟩,⟨(R u82 Z1113 82),Z2077,Z3341,Z4140⟩⟩,⟨⟨Z334,Z1375,Z2329,Z3756⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 (R u1 Z1669 1) 34),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨Z970,(R u98 Z1937 98),Z2971,Z4053⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3489,(R Z4158 u56 56)⟩⟩,⟨⟨(R u1 Z423 1),Z1429,Z2359,Z3816⟩,⟨(R (R Z748 u16 16) u31 31),(R u67 Z1779 67),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),(R u128 Z3115 128),Z4101⟩,⟨Z1227,Z2185,Z3553,Z1227⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1286 u73 73) u81 81),(R Z2247 u60 60),Z3632⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R (R Z2460 u16 16) u64 64),Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2789,(R Z3977 u56 56)⟩,⟨Z1076,Z2046,Z3318,Z4127⟩⟩,⟨⟨Z302,(R u82 Z1332 82),Z2298,Z3704⟩,⟨Z628,Z1534,(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨(R Z940 u3 3),(R (R Z1901 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z4034⟩,⟨(R u82 Z1121 82),Z2089,Z3439,Z4144⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1392 u95 95) u123 123),Z2333,Z3764⟩,⟨Z671,(R u98 Z1737 98),Z2678,Z3931⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2992,Z4059⟩,⟨(R u32 Z1184 32),(R u98 Z2148 98),Z3496,(R (R Z4163 u56 56) u60 60)⟩⟩,⟨⟨Z512,Z1447,Z2365,Z3837⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,Z2732,Z3955⟩,⟨Z1027,Z2011,Z3195,Z4106⟩,⟨Z1235,(R Z2196 u59 59),Z3575,Z1235⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u18 Z1297 18),Z2254,Z3641⟩,⟨(R u67 Z558 67),(R u32 Z1503 32),Z2499,Z3886⟩,⟨(R u82 Z906 82),Z1866,Z2805,Z3983⟩,⟨(R u18 Z1087 18),Z2061,Z3324,(R Z4131 u60 60)⟩⟩,⟨⟨Z314,Z1344,Z2307,Z3722⟩,⟨Z633,(R u32 Z1617 32),Z2594,Z3915⟩,⟨Z950,(R u34 Z1910 34),Z2947,Z4040⟩,⟨Z1135,Z2102,Z3456,Z4148⟩⟩,⟨⟨(R Z379 u16 16),(R u32 Z1399 32),Z2341,Z3784⟩,⟨(R u80 Z698 80),Z1746,Z2694,Z3935⟩,⟨(R u18 Z985 18),Z1958,Z2998,Z4064⟩,⟨(R u32 Z1199 32),(R u98 Z2157 98),Z3517,(R Z4167 u60 60)⟩⟩,⟨⟨Z518,Z1464,(R u63 Z2390 63),Z3848⟩,⟨(R u80 Z808 80),Z1799,(R (R Z2747 u119 119) u125 125),Z3961⟩,⟨Z1039,Z2018,(R (R Z3201 u61 61) u64 64),Z4113⟩,⟨Z1247,Z2211,Z3589,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1260,(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨Z528,Z1478,(R u63 Z2399 63),Z3868⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),Z2762,Z3970⟩,⟨Z1051,Z2039,(R u128 (R u127 Z3292 127) 128),Z4118⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1306 18),Z2259,Z3665⟩,⟨(R u80 Z597 80),(R u32 Z1512 32),(R (R Z2537 u81 81) u97 97),Z3901⟩,⟨(R u82 Z914 82),Z1875,(R u128 Z2903 128),Z4007⟩,⟨(R u82 Z1107 82),Z2067,Z3335,Z4136⟩⟩,⟨⟨(R u67 Z331 67),(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3738⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),Z2630,Z3920⟩,⟨Z961,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),(R Z4046 u56 56)⟩,⟨Z1156,(R u34 Z2119 34),Z3465,(R Z4154 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z1423,Z2354,Z3803⟩,⟨Z724,(R Z1769 u3 3),Z2700,Z3940⟩,⟨(R u82 Z1008 82),(R Z1983 u55 55),(R u128 Z3110 128),(R Z4095 u56 56)⟩,⟨Z1215,Z2172,Z3542,Z1215⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1274,Z2230,Z3618⟩,⟨Z545,(R (R Z1495 u95 95) u125 125),Z2446,Z3879⟩,⟨(R (R u80 Z828 80) u96 96),(R u98 Z1837 98),Z2783,Z3974⟩,⟨(R (R Z1070 u69 69) u81 81),Z2043,(R u128 (R u127 Z3298 127) 128),Z4124⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1323 82),Z2276,Z3686⟩,⟨Z619,(R u32 Z1516 32),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨Z924,Z1886,Z2921,Z4015⟩,⟨(R u82 Z1115 82),Z2080,Z3385,Z4141⟩⟩,⟨⟨Z335,(R Z1388 u95 95),Z2330,Z3758⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z2972,Z4055⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),Z3491,(R Z4160 u60 60)⟩⟩,⟨⟨(R u1 Z424 1),Z1430,Z2362,Z3823⟩,⟨(R (R Z749 u16 16) u31 31),Z1780,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),(R u128 Z3116 128),Z4103⟩,⟨(R Z1232 u96 96),(R Z2191 u59 59),Z3559,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1288,Z2250,Z3633⟩,⟨(R u67 Z555 67),Z1500,(R u128 (R u80 Z2480 80) 128),Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2801,Z3978⟩,⟨(R u18 Z1077 18),Z2047,Z3319,Z4128⟩⟩,⟨⟨Z308,Z1337,(R Z2299 u61 61),Z3706⟩,⟨Z630,Z1535,(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R Z941 u3 3),(R (R Z1903 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),Z4036⟩,⟨Z1126,Z2091,Z3445,(R Z4145 u56 56)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1393 u95 95) u123 123),Z2335,Z3765⟩,⟨Z690,(R u98 Z1739 98),Z2680,Z3932⟩,⟨(R u18 Z982 18),(R u98 Z1949 98),Z2994,Z4060⟩,⟨(R u32 Z1187 32),(R u98 Z2151 98),Z3498,(R Z4164 u56 56)⟩⟩,⟨⟨Z513,Z1452,Z2381,Z3840⟩,⟨(R u80 Z804 80),(R u67 Z1790 67),Z2733,(R Z3957 u56 56)⟩,⟨Z1032,Z2013,(R (R Z3198 u61 61) u64 64),Z4108⟩,⟨Z1236,Z2198,Z3578,Z1236⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1299 18),Z2255,Z3642⟩,⟨(R Z561 u73 73),(R u32 Z1504 32),Z2511,Z3895⟩,⟨(R u82 Z907 82),Z1867,Z2898,Z3993⟩,⟨(R u18 Z1088 18),Z2062,Z3325,Z4132⟩⟩,⟨⟨Z315,Z1349,Z2309,Z3724⟩,⟨Z634,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),(R Z3916 u60 60)⟩,⟨(R u67 Z951 67),(R u34 Z1911 34),Z2948,Z4041⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3460,(R Z4149 u60 60)⟩⟩,⟨⟨Z398,(R u32 Z1400 32),Z2342,Z3787⟩,⟨(R u80 Z700 80),Z1751,Z2695,(R Z3936 u56 56)⟩,⟨(R u82 Z997 82),Z1962,Z3001,Z4081⟩,⟨(R Z1205 u56 56),(R u98 Z2160 98),Z3521,(R Z1205 u56 56)⟩⟩,⟨⟨Z519,(R (R Z1469 u31 31) u61 61),(R u63 Z2392 63),Z3849⟩,⟨(R u80 Z810 80),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3964⟩,⟨Z1043,Z2020,(R u128 Z3216 128),Z4114⟩,⟨Z1248,(R (R Z2217 u111 111) u123 123),Z3591,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1262,Z2223,Z3615⟩,⟨Z531,Z1479,(R u63 Z2401 63),Z3873⟩,⟨(R u80 Z821 80),(R u98 Z1828 98),(R Z2776 u56 56),Z3971⟩,⟨Z1053,Z2040,(R u128 (R u127 Z3293 127) 128),(R Z4120 u56 56)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2265,Z3670⟩,⟨(R u80 Z610 80),(R u32 Z1513 32),(R (R Z2538 u81 81) u97 97),Z3902⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1877,(R u128 Z2905 128),(R Z4009 u56 56)⟩,⟨(R u82 Z1108 82),Z2070,Z3337,(R Z4137 u56 56)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R u67 Z962 67),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),(R Z4048 u60 60)⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),Z3467,(R Z4156 u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z1424,Z2356,Z3806⟩,⟨Z735,Z1777,Z2710,Z3944⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),Z3113,Z4097⟩,⟨Z1218,Z2174,Z3543,Z1218⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1282 u73 73) u81 81),Z2236,Z3619⟩,⟨(R u67 Z546 67),(R (R Z1496 u95 95) u125 125),(R (R Z2458 u16 16) u64 64),Z3880⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1839 98),Z2787,Z3975⟩,⟨(R (R Z1072 u69 69) u81 81),Z2044,(R u128 (R Z3316 u96 96) 128),Z4125⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1325 82),Z2283,Z3688⟩,⟨Z621,Z1532,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z926,Z1892,Z2922,(R Z4030 u56 56)⟩,⟨(R u82 Z1119 82),Z2083,Z3397,Z4142⟩⟩,⟨⟨Z336,(R (R Z1389 u95 95) u123 123),Z2331,Z3762⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1735 98),Z2647,Z3929⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R Z2989 u60 60),Z4056⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3493,Z4161⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1436,Z2363,Z3830⟩,⟨(R u80 Z751 80),(R u67 Z1781 67),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),(R Z3121 u123 123),Z4104⟩,⟨(R Z1233 u96 96),(R Z2193 u59 59),Z3560,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u18 Z1290 18),Z2252,Z3635⟩,⟨(R u67 Z556 67),(R u32 Z1501 32),(R u128 (R u80 Z2481 80) 128),Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z2802,(R Z3979 u60 60)⟩,⟨(R u18 Z1081 18),Z2057,Z3321,(R Z4129 u56 56)⟩⟩,⟨⟨Z309,Z1341,(R Z2300 u61 61),Z3716⟩,⟨Z631,Z1536,(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨Z948,Z1905,(R (R Z2935 u59 59) u61 61),Z4038⟩,⟨Z1129,Z2093,Z3449,(R Z4146 u56 56)⟩⟩,⟨⟨Z346,Z1394,Z2337,Z3773⟩,⟨(R Z694 u16 16),(R u98 Z1740 98),Z2681,Z3933⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),Z2995,(R Z4061 u56 56)⟩,⟨(R u32 Z1190 32),(R u98 Z2152 98),Z3500,(R Z4165 u60 60)⟩⟩,⟨⟨Z515,Z1453,(R u63 Z2385 63),Z3842⟩,⟨(R u80 Z805 80),(R u67 Z1791 67),Z2736,(R Z3959 u60 60)⟩,⟨Z1037,Z2015,(R (R Z3199 u61 61) u64 64),(R Z4110 u56 56)⟩,⟨Z1239,Z2200,Z3579,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u18 Z1302 18),Z2256,Z3644⟩,⟨Z565,Z1507,Z2512,Z3896⟩,⟨(R u82 Z909 82),Z1868,(R u128 Z2899 128),Z3997⟩,⟨(R u18 Z1089 18),Z2063,Z3327,Z4133⟩⟩,⟨⟨Z316,Z1355,Z2311,Z3726⟩,⟨Z639,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨Z952,(R u34 Z1912 34),Z2958,Z4042⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),Z3462,(R Z4150 u60 60)⟩⟩,⟨⟨(R u80 Z399 80),(R u32 Z1406 32),Z2343,Z3789⟩,⟨Z706,Z1754,Z2696,Z3937⟩,⟨(R u82 Z998 82),Z1965,Z3015,Z4083⟩,⟨Z1211,(R u98 Z2161 98),Z3524,Z1211⟩⟩,⟨⟨Z522,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3854⟩,⟨(R u80 Z812 80),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨Z1044,Z2026,(R Z3228 u125 125),Z4115⟩,⟨Z1251,(R (R Z2219 u111 111) u123 123),Z3595,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1265,Z2224,Z3616⟩,⟨(R u67 Z543 67),Z1481,(R u63 Z2402 63),Z3874⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1829 98),Z2781,Z3972⟩,⟨Z1058,Z2041,(R u128 (R u127 Z3295 127) 128),(R Z4122 u60 60)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),Z2269,Z3680⟩,⟨Z615,(R u32 Z1514 32),(R (R Z2539 u81 81) u97 97),Z3904⟩,⟨Z917,Z1880,(R Z2908 u119 119),Z4011⟩,⟨(R u82 Z1109 82),Z2076,Z3339,(R Z4139 u60 60)⟩⟩,⟨⟨(R u67 Z333 67),Z1370,(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨(R u67 Z963 67),(R u98 Z1936 98),Z2965,Z4049⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3488,Z4157⟩⟩,⟨⟨(R u1 Z421 1),Z1428,Z2357,Z3813⟩,⟨(R (R Z747 u16 16) u31 31),Z1778,Z2719,Z3945⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R u128 Z3114 128),(R Z4099 u60 60)⟩,⟨Z1224,Z2179,Z3546,Z1224⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1285 u73 73) u81 81),Z2241,Z3620⟩,⟨(R u67 Z547 67),(R (R Z1497 u95 95) u125 125),(R (R Z2459 u16 16) u64 64),Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),Z2788,Z3976⟩,⟨(R (R Z1074 u69 69) u81 81),Z2045,Z3317,Z4126⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R Z2297 u61 61),Z3691⟩,⟨Z622,Z1533,(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨Z935,(R (R Z1900 u69 69) u97 97),Z2932,(R Z4032 u60 60)⟩,⟨(R u82 Z1120 82),Z2086,Z3434,Z4143⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1390 u95 95) u123 123),Z2332,Z3763⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1736 98),(R (R Z2673 u56 56) u60 60),Z3930⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),(R Z2991 u60 60),Z4058⟩,⟨Z1182,(R u98 Z2145 98),Z3495,(R Z4162 u56 56)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1446 u96 96),Z2364,Z3835⟩,⟨(R u80 Z755 80),(R u67 Z1782 67),(R (R Z2726 u55 55) u61 61),Z3952⟩,⟨Z1025,(R (R Z2010 u111 111) u119 119),Z3177,Z4105⟩,⟨(R Z1234 u96 96),(R Z2195 u59 59),Z3572,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u18 Z1293 18),Z2253,Z3639⟩,⟨Z557,(R u32 Z1502 32),Z2488,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),Z1855,Z2804,Z3980⟩,⟨(R u18 Z1083 18),Z2058,Z3323,Z4130⟩⟩,⟨⟨Z310,Z1343,(R Z2302 u61 61),Z3719⟩,⟨Z632,(R Z1552 u96 96),(R u98 (R u82 Z2587 82) 98),(R Z3914 u56 56)⟩,⟨(R u67 Z949 67),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨Z1132,Z2096,Z3452,Z4147⟩⟩,⟨⟨Z353,(R u32 Z1395 32),Z2339,Z3774⟩,⟨(R Z695 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2682,Z3934⟩,⟨(R u18 Z984 18),Z1955,Z2997,(R Z4063 u60 60)⟩,⟨(R u32 Z1196 32),(R u98 Z2154 98),Z3505,Z4166⟩⟩,⟨⟨Z516,Z1455,(R u63 Z2388 63),Z3847⟩,⟨(R u80 Z807 80),(R u67 Z1792 67),Z2745,Z3960⟩,⟨Z1038,Z2016,(R (R Z3200 u61 61) u64 64),(R Z4112 u60 60)⟩,⟨Z1242,Z2205,Z3582,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1303 18),Z2257,Z3651⟩,⟨(R Z588 u16 16),Z1509,Z2513,Z3897⟩,⟨(R u82 Z910 82),Z1872,(R u128 Z2900 128),Z3999⟩,⟨(R u18 Z1094 18),Z2064,Z3328,Z4134⟩⟩,⟨⟨Z320,(R (R Z1363 u31 31) u59 59),Z2320,Z3733⟩,⟨Z643,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R u67 Z953 67),(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),Z3463,Z4151⟩⟩,⟨⟨Z402,(R u32 Z1411 32),Z2344,Z3793⟩,⟨(R u80 Z710 80),Z1763,Z2697,(R Z3938 u60 60)⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),Z3016,Z4085⟩,⟨Z1212,(R u98 Z2163 98),Z3536,Z1212⟩⟩,⟨⟨Z524,(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3861⟩,⟨(R u80 Z814 80),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨Z1046,Z2029,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4116⟩,⟨Z1256,(R Z2220 u123 123),Z3596,Z1256⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
