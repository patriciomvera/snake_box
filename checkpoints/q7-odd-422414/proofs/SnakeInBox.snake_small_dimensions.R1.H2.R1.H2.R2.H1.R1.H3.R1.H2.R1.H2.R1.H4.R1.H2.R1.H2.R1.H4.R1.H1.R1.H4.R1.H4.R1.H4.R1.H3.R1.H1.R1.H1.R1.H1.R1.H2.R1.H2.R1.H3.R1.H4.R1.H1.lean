import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2466499 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 14362001475) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 133602945179827) (lf 53332287348821) (lf 3309861)) (node (lf 30238247673875) (lf 4094009373) (lf 139103322218701) (lf 3162451)) (node (lf 15100797081) (lf 50033081278475) (lf 7047274537) (lf 3391869)) (node (lf 128654538801323) (lf 101553310987325458780586000) (lf 7852433461) (lf 10603487262))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 16443187381) (lf 123709622509721) (lf 3506479)) (node (lf 118209782210711) (lf 811075) (lf 12986944728738600517712) (lf 3375457)) (node (lf 1482925) (lf 6241755211) (lf 129758144315562) (lf 9663963152)) (node (lf 15906250925) (lf 102158438002440724053245970) (lf 68727329235005) (lf 12214255651))) (node (node (node (lf 9961593097067841052682) (lf 15033213024) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 101717107875993) (lf 120960977617098) (lf 3473723)) (node (lf 32437673615371) (lf 12027736546106405347394) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 12282355879) (lf 52232238784587) (lf 7315726417) (lf 86871619387416)) (node (lf 96768768655502) (lf 7852499029) (lf 3195139) (lf 119858445107246))) (node (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916399583387) (lf 53332555702301) (lf 3342661)) (node (lf 10478164998020038606860) (lf 7047094345) (lf 57731273252903) (lf 3391859)) (node (lf 15637749897) (lf 114363102478478) (lf 134706483716307) (lf 86871887822876)) (node (lf 97318457409680) (lf 52232641470487) (lf 3178773) (lf 126456051843126)))) (node (node (node (node (lf 1237135) (lf 15435874371) (lf 1237135) (lf 1237135)) (lf 133053122248883) (lf 53332287348761) (lf 3309863)) (node (lf 30238650327059) (lf 139100906021045) (lf 6510338139) (lf 3359063)) (node (lf 15100780689) (lf 99740291179273090748661770) (lf 1925227) (lf 3506557)) (node (lf 3288703019) (lf 114912858284177) (lf 134706483601589) (lf 10603749406))) (node (node (node (lf 1155085) (lf 15369683030) (lf 1155085) (lf 1155085)) (lf 30239992635415) (lf 52233044189267) (lf 3309875)) (node (lf 1261056275853262856) (lf 1745097) (lf 1585320401323098192) (lf 3490145)) (node (lf 1368103) (lf 7315628109) (lf 8389501035) (lf 9664225296)) (node (lf 26941189349415) (lf 133605361361107) (lf 1711436585126035516) (lf 14630469667))) (node (node (node (lf 13892722831) (lf 133055940280416) (lf 13892722831) (lf 13892722831)) (lf 1531963) (lf 120410617757850) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 13893181639) (lf 133056612303075) (lf 3539307)) (node (lf 1384489) (lf 52232104534087) (lf 202317388120144) (lf 102264782405656)) (node (lf 3288719405) (lf 16443416787) (lf 3293443) (lf 126455514972206))) (node (node (lf 3422740499) (lf 103366643761306) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 1288081172555055126) (lf 15638012103) (lf 1612345298024710182) (lf 3342709)) (node (lf 58827831877675) (lf 53331750412365) (lf 134156727894194) (lf 102265050841116)) (node (lf 32439284441139) (lf 12617996333166656798742) (lf 3375389) (lf 12482797626)))) (node (node (node (node (lf 1630359) (lf 117661569302606) (lf 1630359) (lf 1630359)) (lf 4094074901) (lf 5973385241) (lf 3195179)) (node (lf 10671562903) (lf 21475328048) (lf 6376087639) (lf 3490135)) (node (lf 319523) (lf 129207314784459) (lf 1630362445917470762) (lf 3408255)) (node (lf 4094042157) (lf 1008921229187940496) (lf 206715971502168) (lf 123155906297886))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 1396146124410372118) (lf 52232909905995) (lf 3408183)) (node (lf 17044376608787) (lf 1876181) (lf 15101272273) (lf 3309923)) (node (lf 56628540203047) (lf 13758980237) (lf 8389500973) (lf 123154966773776)) (node (lf 1360113478899417102) (lf 133055538430163) (lf 16980484285) (lf 15704342563))) (node (node (node (lf 11745353871) (lf 15704342629) (lf 11745353871) (lf 11745353871)) (lf 32439015923739) (lf 68725987057755) (lf 3506497)) (node (lf 120409073901723) (lf 127008023109831) (lf 893029) (lf 3375473)) (node (lf 10920940892388331929608) (lf 12322848423588720623686) (lf 1990771) (lf 119856968712216)) (node (lf 401455) (lf 16443482325) (lf 3449251) (lf 102266795671606))) (node (node (lf 5570453523) (lf 4094124085) (lf 123709890977949) (lf 3342667)) (node (lf 10671579279) (lf 14564270217) (lf 1044962122311188646) (lf 3424633)) (node (lf 90067113590792198824411146) (lf 6510223439) (lf 133605831098546) (lf 119857237147676)) (node (lf 32439284424723) (lf 119311441649815) (lf 3440927) (lf 123157785346106)))) (node (node (node (node (lf 13490135177) (lf 15369617486) (lf 13490135177) (lf 13490135177)) (lf 12685058227) (lf 103971162662587912732344344) (lf 3359023)) (node (lf 14429659287) (lf 21475328048) (lf 6376054815) (lf 3473755)) (node (lf 10773348927599370633250) (lf 128657491853515) (lf 130307900137643) (lf 3539327)) (node (lf 12684992683) (lf 63228026216531) (lf 206715971502168) (lf 128653464518686))) (node (node (node (lf 43433863553039) (lf 126458467762266) (lf 43433863553039) (lf 43433863553039)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3522871)) (node (lf 32437539397651) (lf 56630151028807) (lf 1859683) (lf 3424615)) (node (lf 11745435815) (lf 15906480269) (lf 130307900154029) (lf 128652524994576)) (node (lf 792729753094504590) (lf 6241820755) (lf 2072801) (lf 102266258800686))) (node (node (node (lf 1187857) (lf 16912449637) (lf 1187857) (lf 1187857)) (lf 11584825526706189451290) (lf 68725718605853) (lf 3195205)) (node (lf 119859250970779) (lf 1646665) (lf 1941733) (lf 3482023)) (node (lf 12416589993) (lf 114912858300615) (lf 1666395641519816786) (lf 126454038577176)) (node (lf 401449) (lf 52232775721031) (lf 3383707) (lf 119858981978166))) (node (node (lf 116560313385109) (lf 68723570860085) (lf 121510733389981) (lf 3457359)) (node (lf 10671595673) (lf 50033081294923) (lf 860263) (lf 3539321)) (node (lf 129204361732267) (lf 5436448785) (lf 7852679221) (lf 126454307012636)) (node (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3178789) (lf 128655343566906))))) (node (node (node (node (node (lf 1237129) (lf 14630469699) (lf 1237129) (lf 1237129)) (lf 133603213615283) (lf 5973401685) (lf 3326245)) (node (lf 30238650343447) (lf 8389107757) (lf 139103322218653) (lf 3277139)) (node (lf 15100797073) (lf 58829174300683) (lf 860233) (lf 3416479)) (node (lf 128655344107691) (lf 123709085573325) (lf 112434676543674628493180980) (lf 95668115193886))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 16443220149) (lf 119311441666201) (lf 3522863)) (node (lf 14429905047) (lf 630857) (lf 1585320401457348696) (lf 3408225)) (node (lf 1876141) (lf 7315497035) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 15906349229) (lf 102158438020455122562727954) (lf 1711436585663037532) (lf 12482723875))) (node (node (node (lf 9961593105863934074890) (lf 15369764960) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 101717040857240) (lf 120960977617050) (lf 3522875)) (node (lf 50029859659787) (lf 12027736550504451858498) (lf 133606435250403) (lf 3391851)) (node (lf 127005875364007) (lf 44535523139599) (lf 7315726385) (lf 10200834072)) (node (lf 96218677297294) (lf 6241820693) (lf 3227907) (lf 123156980039726))) (node (node (node (lf 1812111379) (lf 133056611369066) (lf 1812111379) (lf 1812111379)) (lf 102816351084699) (lf 68725987057693) (lf 3162439)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 1612345848116297798) (lf 3424627)) (node (lf 8560118009301034123400) (lf 114363102445710) (lf 134706483585203) (lf 10469269532)) (node (lf 97318457376912) (lf 52232641372183) (lf 3490073) (lf 128655075131446)))) (node (node (node (node (lf 1368207) (lf 15704342595) (lf 1368207) (lf 1368207)) (lf 133053390684339) (lf 5973401673) (lf 3326247)) (node (lf 47830836371475) (lf 139100906021037) (lf 6510338135) (lf 3408215)) (node (lf 15100747921) (lf 99740291233316286277107722) (lf 59930565173323) (lf 3539325)) (node (lf 4094009387) (lf 123709085573265) (lf 1103514964915290292) (lf 113260301500446))) (node (node (node (lf 15944059559947) (lf 126458199326806) (lf 15944059559947) (lf 15944059559947)) (lf 170427993702438) (lf 52233044189259) (lf 3326259)) (node (lf 14563877001) (lf 1876169) (lf 15101305049) (lf 3514795)) (node (lf 30239724216359) (lf 14027432139) (lf 7315742797) (lf 113259361976336)) (node (lf 26941189349391) (lf 133605361377491) (lf 16980549869) (lf 15033172003))) (node (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 33539064487979) (lf 1810525) (lf 3408193)) (node (lf 102815008792731) (lf 127008023060679) (lf 1876069) (lf 3178861)) (node (lf 3288670247) (lf 43435743043599) (lf 202317388120112) (lf 10201096216)) (node (lf 3288719401) (lf 14295916693) (lf 3326211) (lf 128654538260526))) (node (node (lf 5570224147) (lf 846779546229620890) (lf 123709890978005) (lf 3162443)) (node (lf 1288081172555055118) (lf 14564335817) (lf 127008828350631) (lf 3252619)) (node (lf 32438747488267) (lf 5436465229) (lf 134156727763122) (lf 10469531676)) (node (lf 63225610018867) (lf 12617996332616565440534) (lf 3522845) (lf 113262180548666)))) (node (node (node (node (lf 1630375) (lf 119860592590926) (lf 1630375) (lf 1630375)) (lf 7852236853) (lf 6510288969) (lf 3244331)) (node (lf 100615985504407) (lf 2621500) (lf 6376087631) (lf 3178841)) (node (lf 352291) (lf 129207314800843) (lf 1630362445917274154) (lf 3441023)) (node (lf 7315267629) (lf 1728595) (lf 25233883240) (lf 10604027934))) (node (node (node (lf 17043571204107) (lf 123159932829786) (lf 17043571204107) (lf 17043571204107)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3424567)) (node (lf 17044376608779) (lf 125358554317000) (lf 15101272273) (lf 3342691)) (node (lf 10846928735012546469922) (lf 14832771277) (lf 110016824868412175078228012) (lf 9664503824)) (node (lf 1360113478899384334) (lf 133055538446547) (lf 16980353213) (lf 16241279011))) (node (node (node (lf 13892837519) (lf 15705350250) (lf 13892837519) (lf 13892837519)) (lf 1414163272303001642) (lf 53332555816989) (lf 3522881)) (node (lf 102265185861787) (lf 14430101703) (lf 958565) (lf 3408241)) (node (lf 11879653543) (lf 12322848423588720623630) (lf 64329148555315) (lf 123155503644696)) (node (lf 3288719377) (lf 16443416725) (lf 3482023) (lf 12214362166))) (node (node (lf 46732801122323) (lf 4094124077) (lf 139103053766869) (lf 3359055)) (node (lf 10671546511) (lf 15638012041) (lf 127558852591782) (lf 3449251)) (node (lf 90068884478223274941366282) (lf 53331750412305) (lf 2007157) (lf 123155772080156)) (node (lf 63225878470707) (lf 118211661586583) (lf 3473695) (lf 12483076154)))) (node (node (node (node (lf 5033271307) (lf 126457662455886) (lf 5033271307) (lf 5033271307)) (lf 12148170901) (lf 123709622509781) (lf 3408175)) (node (lf 118209782161559) (lf 581699) (lf 6375989279) (lf 3490139)) (node (lf 1417385) (lf 128657491869899) (lf 129207851638955) (lf 83572547584016)) (node (lf 11611234445) (lf 50033618214931) (lf 2072701) (lf 133051511095326))) (node (node (node (lf 25840603750411) (lf 128657491050586) (lf 25840603750411) (lf 25840603750411)) (lf 101167352037526) (lf 121510733439179) (lf 3359035)) (node (lf 50031738724379) (lf 56630687899719) (lf 63229100089443) (lf 3457383)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 1135037413930598604) (lf 133050571571216)) (node (lf 96768768688294) (lf 7852433491) (lf 2064608) (lf 11677491246))) (node (node (node (lf 44533509398543) (lf 16913309820) (lf 44533509398543) (lf 44533509398543)) (lf 1414162721943142426) (lf 68725987057749) (lf 3227973)) (node (lf 1286173) (lf 5436416071) (lf 2007269) (lf 3506545)) (node (lf 15637815465) (lf 114912858300559) (lf 1666395641519816754) (lf 128653061865496)) (node (lf 401425) (lf 52232775720983) (lf 3211535) (lf 123157516910646))) (node (node (lf 116560313417877) (lf 68723570860061) (lf 139103053766813) (lf 3490127)) (node (lf 10671595665) (lf 58829174317131) (lf 7047274569) (lf 3187075)) (node (lf 129205167038635) (lf 6510223433) (lf 68727329415253) (lf 128653330300956)) (node (lf 92487031301390908245950482) (lf 118761685827734) (lf 3195173) (lf 133053390143546))))) (node (node (node (node (node (lf 1368201) (lf 15033172035) (lf 1368201) (lf 1368201)) (lf 133603213631667) (lf 53332287348809) (lf 3162407)) (node (lf 47830836387863) (lf 8389107741) (lf 139103053717661) (lf 3293523)) (node (lf 10537345169) (lf 58829979607051) (lf 860201) (lf 3441021)) (node (lf 128655344124075) (lf 114912858316945) (lf 139104664576213) (lf 100066161770526))) (node (node (node (lf 5033385995) (lf 123159664394326) (lf 5033385995) (lf 5033385995)) (lf 16443154581) (lf 1008925627771322520) (lf 3162419)) (node (lf 963870386419859607) (lf 11953940565911115726914) (lf 1585320401457348688) (lf 3440993)) (node (lf 1876149) (lf 6241787981) (lf 129207784521898) (lf 100065222246416)) (node (lf 15906218125) (lf 120410953392339) (lf 1711436585663037500) (lf 13825064995))) (node (node (node (lf 10671497359) (lf 126458870415456) (lf 10671497359) (lf 10671497359)) (lf 101717040758936) (lf 120960977551514) (lf 3277117)) (node (lf 50031738740763) (lf 118211393167559) (lf 128658297356515) (lf 3441003)) (node (lf 15503581351) (lf 52232238784583) (lf 7315529777) (lf 95667712540696)) (node (lf 1450033) (lf 14564368595) (lf 3260675) (lf 11677769774))) (node (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 103366643826858) (lf 68725718556701) (lf 3211591)) (node (lf 1302559) (lf 14027399367) (lf 1612345848116297766) (lf 3539315)) (node (lf 1400875) (lf 113813011087502) (lf 133605898215603) (lf 95667980976156)) (node (lf 97318323159184) (lf 12617996333166656897094) (lf 3244315) (lf 133053121708086)))) (node (node (node (node (lf 1630351) (lf 16241279043) (lf 1630351) (lf 1630351)) (lf 1482805) (lf 5973401625) (lf 3424553)) (node (lf 47832446984211) (lf 139100906021021) (lf 6510338127) (lf 3424599)) (node (lf 123155906756752) (lf 120410416455883) (lf 59930565173291) (lf 3359103)) (node (lf 3020251149) (lf 123709085556881) (lf 1135041811574325428) (lf 117658348077086))) (node (node (node (lf 42333143965709) (lf 128657222615126) (lf 42333143965709) (lf 42333143965709)) (lf 170427993702422) (lf 51133398278219) (lf 3391797)) (node (lf 7969822186296669536392) (lf 1745101) (lf 15101305041) (lf 3539297)) (node (lf 56628003282983) (lf 14832738507) (lf 7315742765) (lf 117657408552976)) (node (lf 26941189316623) (lf 119861130461395) (lf 16980549853) (lf 1876003))) (node (node (node (lf 113810124972175) (lf 15435874405) (lf 113810124972175) (lf 113810124972175)) (lf 33539064487963) (lf 53332555817045) (lf 3440961)) (node (lf 120407194837147) (lf 14430052551) (lf 827491) (lf 3244397)) (node (lf 3288670217) (lf 52232104534031) (lf 202317387923504) (lf 113259898847256)) (node (lf 3288719401) (lf 14832836821) (lf 3350935) (lf 133052584837166))) (node (node (lf 3422773267) (lf 102816283967642) (lf 123709890977997) (lf 3195211)) (node (lf 1288081172555022350) (lf 15638077641) (lf 127558852821190) (lf 3375481)) (node (lf 58827831894059) (lf 53331750412361) (lf 1099011914909499570) (lf 113260167282716)) (node (lf 32439150206995) (lf 119311441748167) (lf 3359007) (lf 117660227125306)))) (node (node (node (node (lf 891803995751956616) (lf 123159127523406) (lf 891803995751956616) (lf 891803995751956616)) (lf 11363716799950764785684) (lf 6510288921) (lf 3309867)) (node (lf 118208171548823) (lf 21475328048) (lf 6376087583) (lf 3359067)) (node (lf 417827) (lf 119860593524939) (lf 1630361895557480490) (lf 3473791)) (node (lf 7315365933) (lf 50033618231379) (lf 25233883224) (lf 15369224222))) (node (node (node (lf 25840603766799) (lf 14630559834) (lf 25840603766799) (lf 25840603766799)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3473719)) (node (lf 32437673631771) (lf 1630279) (lf 1843417) (lf 3359079)) (node (lf 10847144907794660253730) (lf 15906513101) (lf 139104127639757) (lf 15369109520)) (node (lf 1360112928808026126) (lf 1744981) (lf 1139544861982818492) (lf 16912449571))) (node (node (node (lf 13892968591) (lf 16241279077) (lf 13892968591) (lf 13892968591)) (lf 1414163272303001626) (lf 68725718605909) (lf 3547567)) (node (lf 119857371906203) (lf 15503843527) (lf 1876195) (lf 3441009)) (node (lf 12416524455) (lf 12322848423588720590862) (lf 64329148424243) (lf 10201374744)) (node (lf 401453) (lf 1761367) (lf 3514795) (lf 113261912113206))) (node (node (lf 29139004497941) (lf 4094124061) (lf 121510733455517) (lf 3408207)) (node (lf 87421577519247) (lf 8560262142083443769480) (lf 127008761233574) (lf 3473785)) (node (lf 90068884532266470469812234) (lf 5436465169) (lf 8389566579) (lf 10469810204)) (node (lf 63225610002451) (lf 118761685926086) (lf 3490079) (lf 15369453626)))) (node (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 16443154611) (lf 119311441764505) (lf 3440943)) (node (lf 12282224791) (lf 614467) (lf 1843297) (lf 3244381)) (node (lf 1482921) (lf 1679437) (lf 129758144512202) (lf 85771570872336)) (node (lf 15906218155) (lf 63228026183699) (lf 68727329366109) (lf 138549069316126))) (node (node (node (lf 43432789794827) (lf 133055537627226) (lf 43432789794827) (lf 43432789794827)) (lf 100617260679318) (lf 121510733373595) (lf 3391803)) (node (lf 32437673615379) (lf 56630687948871) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 12282306727) (lf 1695823) (lf 1067481769849749676) (lf 138548129792016)) (node (lf 792729753094504590) (lf 6241853525) (lf 3162371) (lf 113261375242286))) (node (node (node (lf 10035389090457605750796) (lf 128658296356966) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 103916399648939) (lf 53332555767837) (lf 3260741)) (node (lf 10478020865789331144716) (lf 5973286983) (lf 1892455) (lf 3539313)) (node (lf 12416524425) (lf 114363102478534) (lf 1666395641519685682) (lf 133051108442136)) (node (lf 97318524526737) (lf 48934106488855) (lf 3244303) (lf 12214640694))) (node (node (lf 1237015) (lf 4094074909) (lf 139103322218709) (lf 3539279)) (node (lf 15100797085) (lf 58829979623499) (lf 7047274537) (lf 3219847)) (node (lf 129205167055019) (lf 5436416017) (lf 8389566549) (lf 133051376877596)) (node (lf 92487031319405306755432466) (lf 118211594469526) (lf 3227941) (lf 138550948364346))))) (node (node (node (node (node (lf 1630345) (lf 1876035) (lf 1630345) (lf 1630345)) (lf 102266796671155) (lf 6510288983) (lf 3211559)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 9298167940976408625308) (lf 3342675)) (node (lf 15100780697) (lf 99739700883462732043010058) (lf 128108407095464) (lf 3473789)) (node (lf 1417261) (lf 123709085573321) (lf 139104664576181) (lf 102265185058846))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 1499191) (lf 1794139) (lf 3277107)) (node (lf 1261056275853262868) (lf 1679561) (lf 1585320401457315920) (lf 3473761)) (node (lf 125356406571176) (lf 7315529805) (lf 1941613) (lf 102264245534736)) (node (lf 1433647) (lf 133605092925651) (lf 1711436585662906428) (lf 14362001443))) (node (node (node (lf 11745239183) (lf 128657893703776) (lf 11745239183) (lf 11745239183)) (lf 101716906541208) (lf 990912328639266970) (lf 3350935)) (node (lf 85232590831888008332066826) (lf 127007486189767) (lf 133056343867619) (lf 3457387)) (node (lf 15503646887) (lf 44535523106831) (lf 7047094321) (lf 100065759117336)) (node (lf 3288719405) (lf 14832804051) (lf 3285391) (lf 15369355310))) (node (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 103366643826842) (lf 68725718491165) (lf 3293511)) (node (lf 17044242358287) (lf 14564270279) (lf 1612345848116068390) (lf 3309941)) (node (lf 32438747504683) (lf 1712209) (lf 134156727894226) (lf 100066027552796)) (node (lf 1466419) (lf 12617996333166656897046) (lf 3277083) (lf 138550679928886)))) (node (node (node (node (lf 1368215) (lf 16912449603) (lf 1368215) (lf 1368215)) (lf 4094074931) (lf 6510288981) (lf 3162411)) (node (lf 47832447049751) (lf 1135011022027194524) (lf 6510338079) (lf 3473751)) (node (lf 123155772539024) (lf 129206509478091) (lf 1630362445917470794) (lf 3383707)) (node (lf 7315234859) (lf 123709085524113) (lf 7852597337) (lf 119857371365406))) (node (node (node (lf 94568470151309) (lf 133055269191766) (lf 94568470151309) (lf 94568470151309)) (lf 170427993604118) (lf 51133398212635) (lf 3359031)) (node (lf 1269787) (lf 1876173) (lf 1843421) (lf 3162467)) (node (lf 56628540153895) (lf 15906480331) (lf 8389501005) (lf 119856431841296)) (node (lf 1360113478899417126) (lf 133055269994707) (lf 16980549821) (lf 15435874339))) (node (node (node (lf 113811198713999) (lf 15436914790) (lf 113811198713999) (lf 113811198713999)) (lf 33539064422427) (lf 53332555817037) (lf 3473729)) (node (lf 120409073885339) (lf 15503794375) (lf 860261) (lf 3285391)) (node (lf 7046832169) (lf 52232104501263) (lf 202317119488048) (lf 117657945423896)) (node (lf 3288719377) (lf 16443449557) (lf 3416479) (lf 138550143057966))) (node (node (lf 5570256915) (lf 1548349) (lf 139103322218715) (lf 3244363)) (node (lf 10671579287) (lf 15638143177) (lf 127558852821158) (lf 3408249)) (node (lf 58827831861259) (lf 5436465225) (lf 1099011914909499570) (lf 117658213859356)) (node (lf 63225878454323) (lf 119311441748119) (lf 3408159) (lf 119859250413626)))) (node (node (node (node (lf 22541666230281) (lf 13825253454) (lf 22541666230281) (lf 22541666230281)) (lf 12416622771) (lf 5973286937) (lf 3326251)) (node (lf 12282175639) (lf 2621488) (lf 6376054863) (lf 3391835)) (node (lf 811043) (lf 128656686547147) (lf 130307900334283) (lf 3506559)) (node (lf 11879686315) (lf 63228026200147) (lf 25233784920) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 15369715802) (lf 43432789811215) (lf 43432789811215)) (lf 101167352135830) (lf 12765570287955624935450) (lf 3506487)) (node (lf 50029859676187) (lf 47834058006599) (lf 1843409) (lf 3408231)) (node (lf 100617059377319) (lf 15906611405) (lf 139104127639725) (lf 126453501706256)) (node (lf 97318524510375) (lf 5973385299) (lf 3129438) (lf 100067235512366))) (node (node (node (lf 113811198828687) (lf 16242221170) (lf 113811198828687) (lf 113811198828687)) (lf 1414163272302936090) (lf 68725718605901) (lf 3178821)) (node (lf 119859250954395) (lf 15503909063) (lf 1908965) (lf 3457393)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 63228563054643) (lf 15369175064)) (node (lf 3288670225) (lf 52232775721043) (lf 3547567) (lf 117659958689846))) (node (node (lf 10182981059645284720658) (lf 8389107771) (lf 139103053766861) (lf 3440975)) (node (lf 87421510402190) (lf 1663051) (lf 1908841) (lf 3506553)) (node (lf 102816082665643) (lf 6510223437) (lf 7852679253) (lf 15369207836)) (node (lf 63225878437907) (lf 118761685926038) (lf 3522847) (lf 126456320278586)))) (node (node (node (node (lf 2885804043) (lf 133054732320846) (lf 2885804043) (lf 2885804043)) (lf 12685090997) (lf 123709622509769) (lf 3457327)) (node (lf 14429708439) (lf 680003) (lf 53332555800657) (lf 3318163)) (node (lf 1876137) (lf 5436448843) (lf 129758144512170) (lf 86871082516496)) (node (lf 12685025453) (lf 102157552558725185994768402) (lf 68727329366077) (lf 11677319203))) (node (node (node (lf 43433863667727) (lf 138553095848026) (lf 43433863667727) (lf 43433863667727)) (lf 101717107974297) (lf 120410684874907) (lf 3440955)) (node (lf 50029859659795) (lf 12027664488512367419458) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 127005875314855) (lf 44535523139655) (lf 1135037413527748780) (lf 85772107743256)) (node (lf 96768768688270) (lf 7852466261) (lf 3187075) (lf 117659421818926))) (node (node (node (lf 14027202705) (lf 133056342933606) (lf 14027202705) (lf 14027202705)) (lf 103916399648923) (lf 68725987057741) (lf 3293509)) (node (lf 10478164998020038606868) (lf 5973352521) (lf 57731273482279) (lf 3359091)) (node (lf 15637881001) (lf 936862535504150670) (lf 1666395090623021106) (lf 138548666662936)) (node (lf 97318524493969) (lf 52232641470535) (lf 3490065) (lf 15369420854))) (node (node (lf 17044108140563) (lf 8389107765) (lf 123709890928797) (lf 3244369)) (node (lf 10671562897) (lf 58829979639883) (lf 7047274569) (lf 3375485)) (node (lf 102266259734699) (lf 6510223377) (lf 8389566517) (lf 138548935098396)) (node (lf 102816619602099) (lf 1777753) (lf 3260709) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0a434c3ab07e9 0x14ca435c73103a6 0x744391486d89a2 0x12341a8486f83b6) (w 0x45c272487186e2 0xbac15948738222 0xd941b1830f10eb 0xd94172836090ef)) (q (w 0x21ee04c83fa90f3 0x21f618782b3058a 0x6c243fc86f0a9d 0x1c3c35a4881806a) (w 0x17b2442c6491107 0x222632488878e1e 0x222e35c86f30c39 0x1d62446c4f91089))) (q (q (w 0x1c3c324488f882a 0x224e06280e89123 0x1aec2c985d30de9 0x194a44ac84509c6) (w 0x226614b88978bae 0x1942447c88f1089 0x226e2fa82970baa 0x1bc244ec0af04cd)) (q (w 0x2286326889f8de6 0x76c14b88a38b26 0x229627c84150e36 0x229e37886f30da9) (w 0x76c2c988a98a9e 0xe244528731111a 0x13d41b1888f06ce 0x21f4159800f0012)))) (q (q (q (w 0xfec2b0851d061e 0x136c1ff82d307ea 0x16142d585b90ae6 0x22ae0ed8296914b) (w 0x241b183890e62 0x22be06287f0915b 0x22b618788ad0565 0x15841fa82eb0849)) (q (w 0x16ac2dc851d06ba 0x136c45648b18b0a 0x22d626184ec9167 0x22de2dc84f7111a) (w 0xd8c45cc00907f5 0x22f617682ef1177 0x1243e1886f0361 0xfec43b803100aa))) (q (q (w 0x16ac28f81651166 0x193437685d90c32 0x22dc2cc86f10ba2 0x16142dc88a50ae6) (w 0xff2459c8b109b6 0x19344598561115a 0x22c42cc86f10ba2 0x22942c2857309b6)) (q (w 0xff2456c8b70b72 0x108c15948b38132 0x1474187887d0847 0x16ac26d88b30ac2) (w 0x1c3c30c487d8b0a 0x1f2245fc6ed1167 0x1bc40d8859909f2 0x19342ec85d10c32))))) (q (q (q (q (w 0x230643782970c92 0x2302461c8870dd9 0x21dc01880550092 0x1a92460c57309b6) (w 0x129c462c6f10de6 0x129a464c595118f 0x76c2a748cb891e 0x232c3cb871f09f2)) (q (w 0x1662466c6a50daa 0x233e3cb859989f2 0x166441c80c50fed 0x17b407480af04ce) (w 0x123c46586a10bb2 0x23342e886f1119e 0x27c17a83670712 0x23041fd807d0006))) (q (q (w 0x22942d785730ac6 0x22f42768313115a 0x136c2c2830f0566 0x147c0b2887d1162) (w 0x2443b487d8b56 0x21f443bc3f507fa 0x1a8243ec58509b6 0x232c07688a5910e)) (q (w 0x22c638b85b6915b 0x3b445ec5f50baa 0x176438685b69183 0x1bb2468c6ed119f) (w 0x158443b48d38e1e 0x21de2c284db10fa 0x21f6466889f0b31 0x232a466c70f0d41)))) (q (q (q (w 0x1c3c38648d5914a 0x129c46bc5b70d42 0x236e44186ec91b3 0x237627c859909c6) (w 0x1cda46fc70f0c75 0x1a7c30048e186fe 0x238e15281190cbe 0x1aea472c8d10b29)) (q (w 0x23a627488e78ba6 0x21da46ac8d501d1 0x5f43df487785a6 0x23ae3eb82070262) (w 0xd8a476c8d10b31 0x13b417688ef8016 0x20ac478c2c709ea 0x208c244857311da))) (q (q (w 0x16e443b88250626 0x16ac28e830f0566 0x164a479c4db0b0a 0x224430c48f58dda) (w 0xc4c2c283ac91ef 0x23e62d588770a3a 0x164c469c8d30c5d 0x79c3eb88eb0456)) (q (w 0x1dbc07c878c91d7 0x94c12d8275018a 0x16dc38885cf0c7a 0x13e447582050fda) (w 0x15c40f388f11056 0x23cc20a874f11f2 0x59441182b30912 0x147428f8313061e)))))) (q (q (q (q (q (w 0x161c2c2857309b6 0x16ac43b85b9104a 0x23ce27c859291d7 0x23ca47cc00906c9) (w 0xc4c22048fb91a2 0x23fe468859291fb 0x23f4411848911f5 0x23ac26185611056)) (q (w 0x16e42b98877104a 0x55c28348778b5a 0x13b41ae82ed11d7 0x23fa480c2d109ea) (w 0x2174481c4f90ae6 0x122426d882d1202 0x24062dc8877108e 0x20ec482c3ab0881))) (q (q (w 0x21dc41685ad1202 0x241e00483629203 0xb141fa83fd05d6 0x21d2484c30d0566) (w 0x24361b1890b8656 0x243e1fa83fd0012 0x243c16888fb10b9 0x136c484883b0912)) (q (w 0x16e442385850ae6 0x24264808877105a 0xffc1bf887d10b9 0x2c1fd873909ea) (w 0xd8c004804900a6 0x1c3c368487d8656 0x16dc2a7870d1223 0x21f418c491389f2)))) (q (q (q (w 0x240448483ab05a6 0x20b42dc88470ae6 0x22b43cc487d90ee 0xbac2448425012a) (w 0xd7441d803106ce 0x1f4487844106ca 0xb441fa83fd07fe 0x20b443e84c50ac2)) (q (w 0x16e426d8877108e 0xaca43bc5850b5a 0x22b61c2887d8712 0x1652480c8d71195) (w 0x101c46785730dda 0x21dc2dc88470916 0x176435084a69213 0x101c24588c8921f))) (q (q (w 0x232444688949193 0x14741b084b906ce 0xb2400682b3061e 0x15cc26d82b505aa) (w 0x22562d585850b72 0x21f22fbc5d70bed 0x1241b28363061e 0x196c37586cc90fb)) (q (w 0x177a464c2a50a66 0x5f40e145df8d56 0xdfc4548598922b 0x101c2b984f903b6) (w 0x22a447088d89153 0x1472454c4070916 0x16ac18984410ac2 0x21f445445618b5a))))) (q (q (q (q (w 0x16ae26d8585112a 0x3140b282690fe1 0x1f0c07581b1015e 0xc402980550f22) (w 0x1b542a7836706c6 0x17642e885ed0c32 0x17b60ed86ed0de2 0x164a30cc8b30da1)) (q (w 0x22dc41984910bda 0x16bc2dc85730b56 0x9922b0c8950ac2 0x101c47645ab840a) (w 0x158439887370916 0x225443e85b90ae6 0x136c2c2890910ee 0x55c47885068ac3))) (q (q (w 0x158426184ed09ea 0x21dc48484db112a 0x17b60e882968ac3 0xf9243bc2b506c9) (w 0x9d43b8487d856a 0xdfc25348958526 0x122424588229153 0x20942488832916f)) (q (w 0x31407548b7916e 0x23c6486836491c3 0x4fc279815f0469 0x21fe27c887e9213) (w 0x2436244848f0f1d 0x243441984950f21 0x245e0b681b0921b 0x1fb43f8840711b1)))) (q (q (q (w 0x246e32482969233 0xd8a48ec14509e5 0x1bec312491f8716 0x248605080f68c4b) (w 0xe9c1fb83cf0acd 0x249613b82909247 0x1692493c2210b19 0x152a494c57f04f2)) (q (w 0xfea495c1cd0a0a 0x1ad2496c2e505d6 0x152a497c5491222 0x13e4498c597114e) (w 0x9bc44e49338a52 0x24d646f8648913b 0x17cc2e9861f0365 0x50c277493781da))) (q (q (w 0x24ee2ec86fe9273 0x194449ec6ab0d51 0x1b6433c493f894a 0x19ee355867a9283) (w 0x192a319c5d10c65 0xa544a1c7010e06 0x251e248878e928b 0x1a844a4c70f0d29)) (q (w 0x2536381863c9297 0x253e3f8828d1095 0xd724a8c3870565 0x11b44a8495385a2) (w 0x255638985b692a3 0x11f6240847d0565 0x120623b830d0889 0x204a211c41d0845))))))) (q (q (q (q (q (q (w 0x208a4abc7c100ae 0x187a4acc493092e 0x125c412495b8ba6 0x122c3e1495d891a) (w 0xe0c159495f8f7e 0x1e7424c883092c3 0x1e2c24c881092c7 0x126c24b878c92cb)) (q (w 0x12443ec496592ca 0x122441b49678fae 0x1c3c31749699086 0x25b6450859492d7) (w 0x8bc4b7c96b0c91 0x8bc2ea863692e3 0x1bcc34649738bea 0x1a224bbc5f112eb))) (q (q (w 0x18cc2f849798e1e 0x153c2eb86dc92f7 0x233c32446538ca6 0x1c524bfc29512fb) (w 0x16dc30f89818db2 0x188a4c1c1b30c3f 0x25d433b46238bae 0x261e0a1823c930b)) (q (w 0x1f5a4c4c4770565 0x1a824c5c7db080e 0x1c0c380498d92f2 0x17562ea85f4931f) (w 0x19242ec863b04a9 0x1a224c9c2951323 0x15c0df49959122 0x7f42e38626932f)))) (q (q (q (w 0x20a409345c78bfe 0x266632b82a48c4f 0x180a4cdc85b024d 0x1e422e6c1190b9a) (w 0x15a2301c4990916 0x267e26a899d89b6 0x3da4d0c8d70949 0x122c3f649a381a2)) (q (w 0x5f40dd49a58fe2 0x1f6c4b88298934f 0x26ae02b80f69353 0x99a4d6c94d0c61) (w 0x130c28f49af83ce 0x26ce38786729363 0x1c0c34b49b58d42 0x17ca345c68b136f))) (q (q (w 0x12643df45f39282 0x126441449b98f06 0x1bcc33b49bb8f2a 0x1ef424d87828cef) (w 0x251e4a3878c937b 0x251c24c84951045 0x26fe0a181c2928f 0x1dfa4e0c3991071)) (q (w 0x25fa4e1c27704ea 0x9d43bc49c5850a 0x9d43fd49c78fee 0xa143e749c98efa) (w 0x13e427349cb8eca 0x273e44d80ec939b 0x180c412848f0f19 0x211424787968c07))))) (q (q (q (q (w 0x274e25d879893a3 0x12ec42349d58f36 0x2754247884913af 0x1e54247884293b3) (w 0x135426d856693b7 0x1c5e355871693bb 0xcac1c845f58bea 0x277e1b1836505d6)) (q (w 0x153c4f0c5d30dad 0x279620387be93c7 0x1dcc42584591065 0xaa4156839093cf) (w 0x27ae38786c093d3 0x229c2cb49ed8dda 0xb541b149ef8a92 0x9ec0b6825693e3))) (q (q (w 0x91408e824293e7 0x9160e782968487 0x1b02371c6f30dc5 0x27d62a589119222) (w 0x1b7a4fbc9ed0b25 0x27ee32489f98e1e 0x1b024fec2d306c5 0x224628882931122)) (q (w 0x169c4ffc9430525 0x1f6409888389403 0x143c4f586fe9407 0x281e4fc86d0940b) (w 0x282637087030c61 0x12a249dc93b0dbd 0x1bb42cb44a9918a 0x28361b383629417)))) (q (q (q (w 0x283e10b821f04cd 0xa4a508c98f0ddd 0x26441494a138c92 0x28560cc81809323) (w 0x28661338a1784da 0x286e40a84931065 0x17e450ec6fb0b79 0x164a50fc1190002)) (q (w 0x15dc2ca4a2189ee 0x289620a85949447 0x1bb2513c7030dc1 0xf6c1164a2993f2) (w 0x173c37686310b2a 0x28ae36f86e10bb2 0xf5c11688d30b29 0x28ae515855d07c2))) (q (q (w 0x1b8637087030d6d 0xf841f1855f09d2 0xf8e324829487c3 0xa52516c5750f39) (w 0x9dc517c1b111ee 0x16f40004a31839e 0x1b0428845bd8b7e 0x18bc11645bf8bb2)) (q (w 0x1b0637681e70bb2 0x1572519c01106c5 0x26b41184a358aea 0x8bc4698596946f) (w 0x18bc2ec8a1291a7 0x65c0c14a13845e 0x18f4381861a9473 0x24d649a82569477)))))) (q (q (q (q (q (w 0x28f6424848d103d 0x28fe3ed848d0fa9 0x2906410848d1095 0x204a521c0d10885) (w 0x286e50d8489091a 0x190a522c1f304b5 0x15d42d345d78bae 0x10542548a24948f)) (q (w 0x131e26a84c68953 0x18d2524c8df0dfd 0x149c28f4a4b8ba6 0x18ec0b28256949b) (w 0xd9231dc5d90386 0x15d45154a4f8626 0x2042529c1f314a3 0xc4c52ac8150916))) (q (q (w 0x153a52bc95d116e 0x165a52cc37f03a6 0x174c3274a5b89f2 0x1234247878a8ba7) (w 0x205424d879094bb 0x24341898a5d94ba 0x298600981c094bf 0x6fa531c2751321)) (q (w 0x174c36b4a6582fa 0x8aa533c2970ba7 0x7cc5314a69935a 0x1d04247875294d7) (w 0x1f6c247878494db 0x29c60f9855e94df 0x11044c4c4731311 0x29564ae8a5494e7)))) (q (q (q (w 0x29d6149896f0459 0x29de3e1848f0f05 0x29e6423848f0f31 0x1904363c6d90d8d) (w 0x6fa53dca450a2a 0x6fa53ec199033e 0x292c35d4a7f82a6 0x952525c4e90456)) (q (w 0x1c0c3614a8183e6 0x2a162eb82529507 0x296430cc6190361 0x14c51f4a5983a6) (w 0x2114246881a950f 0x1a0637d86809513 0xa941cf8a8b8cae 0x19ae37d866a951b))) (q (q (w 0x2a3e15283070cae 0x2542548c5751041 0x13dc2cb495188d6 0x2a5629485a89527) (w 0x1b4254bc86f0a95 0x12dc1b14a9992f2 0x3da54ec0131537 0xaca54fc053001e)) (q (w 0xff41fb82c50836 0x107c16283fa9543 0x14541a484e89547 0x173c2e886c30d72) (w 0x5b40da861b0c3a 0xeac22441b58976 0x173e294854c8693 0xd922e8c6f30d71))))) (q (q (q (q (w 0x11b422246c385a2 0x2a9e23682b2954b 0xff2554c46d0881 0xaca555c00f0026) (w 0x24b41fb8aad879a 0x15c1b04aaf8666 0x2c009835e9563 0x2ad600983fa9567)) (q (w 0x110a55bc2e707ed 0x4840f24ab9865a 0x29ee25d8a7a9577 0x2af620d841f0565) (w 0x110a55fc2d307f9 0x8f2560c2b3079a 0x12d41fd4ac383ce 0x2b1e08d8246958b))) (q (q (w 0x15d42ca8a290ab9 0x176436f85589593 0x2b2e2358aa68dbf 0x15d4566c40d0b29) (w 0x78c08d81e0959f 0x78e0f3826c83c3 0xfd24d6c9ad0459 0x28142d44ad186b2)) (q (w 0x2b4e3638512940b 0x15324b0c38712c1 0x15c1b246198c32 0x2064249883695ab) (w 0x29140f989ac95af 0x2b6636a854e935b 0x17662ec86ff0b51 0xa940008a1d0cad)))) (q (q (q (w 0x7a40f88a1e943b 0x1f6424987d495b7 0x1d34249875095bb 0x2b8625c856895bf) (w 0x2042571c2050479 0x2b964ac88130922 0x238a573c20504d9 0x20b2574c57f0afa)) (q (w 0x1caa575c81d092e 0x1efa576c72d092e 0x1fba577c7bd092e 0x20e2578c7ed0922) (w 0x1f02579c82b0922 0x1d4257ac7bf0922 0x131257bc74f0922 0x123442344c589aa))) (q (q (w 0x12343e14af9903a 0x1aac36d4afb8f7a 0x2bf61d583f68db7 0x2bfe23b83110889) (w 0x159a580c42310f5 0xea42218b0387a2 0x2c1e13a8992960b 0x2584584c31306b9)) (q (w 0x130c3e482bd0f7a 0xff2585c2b50f8e 0x25bc14b4ab7956e 0xd4392496f845a) (w 0x171c08c4b0d8f6e 0x7140df886e8b8f 0x3a445284a2961f 0x2ae655c8448914b)))))))) (q (q (q (q (q (q (q (w 0x2c4624c808501d1 0x131a589c2050ae1 0x1c0c2f74b1589d6 0x2c5e2ba88e48bdf) (w 0x1c4258cc8d70945 0x16dc2198b1b936e 0x2c7e2448451163b 0xbe617c83011439)) (q (w 0xc0617682e509e5 0x1102590c4c30acd 0xa141494b23862e 0x8742b1858a964b) (w 0x25b64b68292964f 0x94628a82510abd 0x176621985d90d29 0x159c27b85730b21))) (q (q (w 0x146c136469589da 0x143a594c0d10892 0x17bc34b4b2b8a52 0xe6c1ca8a1c8bdf) (w 0xbfc05b8436872b 0x2cb605a80e88737 0x13e420a88c70b2d 0x2cbe16883fc918f)) (q (w 0x70a598c451086d 0x16e41474a7f94fe 0x10d44a584a2851f 0x16dc2fa80ea9667) (w 0x172c32386708beb 0x1472338c0010612 0x2cde1878b358a6a 0x13e4468c8d10b2d)))) (q (q (q (w 0x21fc36d86a89673 0x1b6e391837f1152 0x13f459dc1d90a95 0x197c34f86010232) (w 0xefc1098283054a 0x1b4437f85a30b52 0x2cf6102856889fb 0x152259fc27f0525)) (q (w 0x16ea27dc4fb06f6 0x2cea5a0c59b093a 0x2d043e74b3b8a0a 0x129c4da83509683) (w 0x2d1613387b89687 0x8b245ec8bd01d1 0x243c35a497b92f6 0xdc42a4490f89c6))) (q (q (w 0x2d261b684a6968f 0x1a845a5c371094d 0x2d362db870d0e1e 0x1a425a7c0c51179) (w 0xfa438bc5b70e2e 0x1c0c35184a296a3 0x2d4e22885a30e02 0x2c625aac7110b6d)) (q (w 0xa343b24b5788c6 0x16145a987ce96b3 0x90411d4b538ae6 0x114458c4b5b827a) (w 0x1c04381871096bb 0x168c5afc5b70e03 0x198633082a496c3 0x13ba5b1c10b0e45))))) (q (q (q (q (w 0x2d9e2768b658026 0x14fc5b4c11b0a0e 0xab426185670b0a 0x2db625c852496d7) (w 0x138c2db89810d75 0x2db25b7c4f91303 0x1f1c29f88dd033a 0x138c46d859696db)) (q (w 0x18ba46dc7c909f2 0x8b4251862f919a 0x250c2d448cd8106 0x2dc638a85b69287) (w 0x2dbc3e44b738db2 0x24be49784e296df 0x1b5a5bac08f01d9 0x2de62a48b7796e6))) (q (q (w 0x13e44f7c37113dd 0x2df62498b4c96f7 0x2dfe27c8371125d 0x2d425c0c6ab0d21) (w 0x1c042d44b51811e 0x12e45bf47018b6e 0x124c15e8b530ace 0x11643b24b538a4e)) (q (w 0x15cc2c28b6c96ff 0x2db63de82bd055a 0x2db42b384b911b5 0x2db63e487bd057a) (w 0x159c5c1c4b916dd 0x149425c8980970b 0x1f1c29f84f9033a 0x1ef42498585055a)))) (q (q (q (w 0x2d8e1ba8b62970f 0x1ad438786d10a92 0x1c6235ac4f909c6 0x2e262db825b0bae) (w 0x25b2476c8ed0f91 0x1c0c5aa4b8b9396 0x16644538548971b 0x2e463e484f9171f)) (q (w 0x18e25c9c8971649 0x8b438c8b958caa 0x2d743e14b978b6e 0x1f1c05183f7157a) (w 0x441fb4b99855a 0x2df43de4b9b87ea 0x23343c1809f157e 0x10743a28b990f6e))) (q (q (w 0x1f1c55e87c308a2 0xf3c2b581e7055a 0x1f0c1ff84891736 0xab43e38b9b157a) (w 0xd84006835c919b 0xd9c46b84a096fb 0x2d343de4b9996fa 0x21fa5cec4511732)) (q (w 0x2df41b3838b16ee 0x2e743e18b6d173f 0x1f0446687bf15ea 0x166c5a04b6d8f92) (w 0x1ef415e8b869683 0x1ad43a24b87973e 0x2e7c3de82bd081a 0x149c5c385670972)))))) (q (q (q (q (q (w 0x1f0c3e488cd0f7e 0x233457a8b6d1682 0xb4c47c48cd8f82 0x2dec3e14b41957e) (w 0x2d041ff8abd0f7a 0x2db615687c71736 0x1241b282b5125d 0x13e45be83670722)) (q (w 0x2dec5a987bc96f7 0x2db43df82ad0f86 0x1f242c285670972 0x16e43e189e50a4e) (w 0x1f3c3e4852716da 0x23ea466c7c1119a 0x15cc1e78b9b15ea 0x1f2446685170ace))) (q (q (w 0x1aac38485a8919b 0x149c4e584a30d52 0x27943e1848b0f9e 0xf343e18b9b0f7e) (w 0x112c23a846b08e6 0x2e42384c8cd0882 0x2bbc47d4b5386e2 0x159c2b983cf1736)) (q (w 0x233438485170626 0x4407b47098f92 0x2db6131817e919b 0x2daa5bdc2650f71) (w 0x1292384c7090f8e 0xffc1fa4b6b86e2 0x2e46008823a970f 0x2e763b280fd0f05)))) (q (q (q (w 0x1f1c5cfc21d0b19 0xaf41fb87be9743 0x1ae42cb84e307fe 0x1f438786f30dda) (w 0x16dc5cb870d0e26 0x1e0a5d1c4f90f6e 0x1164062876501f6 0x152c2d4825510de)) (q (w 0x195436886ff0c86 0x16dc38687190e1e 0x2e8c10287b904ee 0x2e842b384b909f2) (w 0x124c3e787c903ce 0x14d419a8b7d0f7a 0x1c243e382b3065e 0x3c11b4ba18a4e))) (q (q (w 0x240c2b54ba3846a 0x2df43de84931742 0xacc3e48335065e 0x1f02481c7c70e12) (w 0xcbc4818ba18882 0x1f1c38482b3066e 0x159c5cf85709207 0x240c5d2c4c3173f)) (q (w 0x1f1c38482b30a6a 0x240e1bf84a48e13 0x2dee137827716f5 0xf925d3c5350b75) (w 0xdc415e85491532 0x1b6435384a69533 0xd9c5d4c5490dae 0x2a643de8b7d1757))))) (q (q (q (q (w 0xacc1d387bf13ca 0x149c3e384f9174e 0x12243e487090726 0x130446d4bad8f86) (w 0x1a7c1b186b1056a 0xa94391865f0092 0xd9c1bd837f06ee 0x2ea43e2879f0f76)) (q (w 0x279427c8a990f7a 0xe4c29385090aa2 0xe9c3df83b50912 0x1c243e3832f0566) (w 0x2ea63e18bad0f92 0x1ef25d6c08f01d1 0x279427c8a9916fa 0xacc245832f066a))) (q (q (w 0x1f041d583a90f7e 0x149c3e387c31752 0x2a663e487090726 0x2dfa5d4c10b0e89) (w 0xb7c43784fd0212 0x1b4450585490a96 0x124c2db870d0e1e 0xeac3e08b7d0f7a)) (q (w 0x13e43e2879f0f76 0x195a5bfc31d0f92 0x2ebe15286af0df6 0x138c1b7857d0982) (w 0x1bb435e85490b32 0x1a4438786ab0da2 0xaf427c83e50d12 0x1ac4260892e8d23)))) (q (q (q (w 0x197c391869f06ea 0x103415287450216 0xaf4348840b0806 0x1efc5be87bd15de) (w 0x14d419a87cf16fe 0x1e7c3dd831d065e 0x149c28485510f8a 0x13e454c87090726)) (q (w 0x103446846918f92 0x11643b281070e8a 0x13e45be82f7163a 0x1f241d38af50f7e) (w 0xea43e087cf0726 0x2a6438482b30b72 0x282a497c7c70d22 0x2ec61f28b7f92f2))) (q (q (w 0x149422c82f70bb1 0x41c25c87651396 0x2ec420687450d6a 0x67449787bd057a) (w 0x13e42dc87cf0a7e 0x1f041d38af50f7e 0x1a443e382b30752 0x1c241c987c91532)) (q (w 0x16e43e745d98a4e 0x13e41b38b788d6b 0xe9c57a85d90a4e 0x1f1c34882b30752) (w 0x138a2ecc7c90e12 0x56411d469189f2 0x2a6609f84ee925f 0x11125d9c2d709d9))))))) (q (q (q (q (q (q (w 0xcdc29c852516da 0x130c1d482b3065e 0x196e32d82a496db 0xaca5dac3711341) (w 0x2e9e24e87c7174e 0x141c5dbc2d509d9 0x2ede2618bb69773 0x13d25ddc4f716cd)) (q (w 0x2edc0ab8bbd85aa 0x2ede2618bb90986 0xad436c868f07c9 0x55c2a484f50dae) (w 0xdc45b384f70a0e 0x1efc4f28bb70f7a 0x149c3e38ba7074e 0x176426187090726))) (q (q (w 0x23ac27a468f8912 0x2eec2c846d789da 0x130c5b685690ae6 0xf94344870f0dda) (w 0xeac3df89e50916 0x1c241c9868f0f82 0x176426186d7056a 0x2e3431e46898f8e)) (q (w 0x1c22347c2570c7b 0x1b5c16b8427075a 0x23ae2ec87c70986 0xab45b485b90a7d) (w 0x130c34487c311d6 0x2d92344c5d90f8e 0x15a42c6811d0a0e 0xea41598b6d0a6a)))) (q (q (q (w 0x1f1c36b86890f82 0x17662ec84c30e12 0xfe2344c48916b9 0xc3c5be4709856a) (w 0x2aa2475c2b312c2 0x2db63e08b658622 0x2d025c6c0c5086d 0x2e9e3e382b3061e)) (q (w 0x165a32fc65f0549 0x128435486ab0dee 0x1102250c37109f2 0x112c22887c10622) (w 0x2bec5cd83ff0942 0x1f243e18ba70f7a 0x236a354c7c70566 0x1e0c04f83f707fe))) (q (q (w 0x236e24a85b68def 0x1bdc46d8aa90f81 0x138c35d86d90e2a 0x14741ae84b9056a) (w 0x1f2427c830f0706 0x13e424988d08d77 0x2e6c1ff8b6d0f92 0x176435486bb0f7a)) (q (w 0x2e62354c7c70566 0x114425087bd061e 0x1efc24887c913ca 0x1ef415e89808d77) (w 0x124435d87c311d6 0x12e43e484f90566 0x1efc3e3859b173e 0x279425046bb8d52))))) (q (q (q (q (w 0x2df43e187bd15de 0x1104225833308da 0x1aa435d87c10622 0x12863e382b30f92) (w 0x14cc379819315b1 0x16445a986cb0de2 0x159c35785730df6 0x1e7c3dd84b90982)) (q (w 0x13e428485510f8a 0x243a299c3710f92 0xdc424487c909f2 0x25448087828d53) (w 0x14cc35482b507fa 0x2e6c1b883ff084a 0x1f0c2448ba70f7a 0x12843e382b3063a))) (q (q (w 0x1aee25087cf0b72 0x1b6a37bc31114e5 0x1f241878b7d070a 0xaf429986a88db7) (w 0x1f244f286db0f7a 0x2bd43df87c1063a 0x14ce3e387cf0dee 0x1aec29985b90f85)) (q (w 0x12843e786f70f82 0x2322250c7c70566 0x23142c841938326 0x2dc5ac87b88a67) (w 0x2a2c15246a9818a 0x1a6a36dc3a30d77 0x2e243dc469b8d56 0x59405786f784c6)))) (q (q (q (w 0x236e0f385210892 0x8b2480cb730cf1 0x18f412a490f811e 0x260620d8b9a8c7b) (w 0x165a545cafb15de 0x2aa63db822d07ba 0x95405d80c51739 0x2aa410287b904ee)) (q (w 0x195437686390c86 0x16dc38687190e1e 0x79c3e48b6f09f2 0x1f0c4f28b5c8c73) (w 0x12e42b587bf0c72 0x2c643e146438ace 0x1f0c4f28b389553 0x1f2432187cf0b72))) (q (q (w 0x2b6618a851c8c87 0xa9429784570b45 0x1c3c37d86ff0cae 0x1304205870d0d5e) (w 0x1eec31c88ed0b6e 0x14242a887c50f3e 0x15cc47d87c88c73 0x114435284a28caf)) (q (w 0x190e32b864291db 0x1f2232bc9810941 0xffc5ae48fb8d22 0x190c32b87c31736) (w 0x2d4e1e78b9a8caf 0x190c1fa82b516dd 0x1f3c2c285670972 0xa4a321c4a10cae)))))) (q (q (q (q (q (w 0x16d413785971142 0x13e432183ff079a 0x176432b87cf0b0a 0x2e12321c7c90942) (w 0x11ac47e87bd057a 0xda436d46578f92 0x138c1a8806b09fe 0x1ae433c83e907ca)) (q (w 0x1c5437986d90d1a 0x19e62db82bd0e26 0x1f143dd88db05ee 0x1a363e083b50aa2) (w 0x1ef436cc31311b5 0x195c3e189e50d1a 0x17642b3856b0972 0x190c3e087c90942))) (q (q (w 0x24041a846578f7e 0x4242068b8a8d1b 0xdd45b187230e8a 0x1a363e482bd0d1a) (w 0x15443e287bb0cf1 0x1f2417b84a1076a 0x59437b46798c86 0x12e42b8851f03ce)) (q (w 0x1a343e189e50cf2 0x23f417b80af0f7a 0x16141e884410886 0x12842ec86570ae6) (w 0x195e3df86430f82 0x23ec43886770d71 0x27c46a87828cef 0x19dc15a83fd00fa)))) (q (q (q (w 0x110422182f7015e 0x2e6c1b883ff079a 0x195c4c087c30f7a 0x12e425086430f82) (w 0x1f042ec86d90ace 0x195c5a9856b0c86 0x11ac3e146438942 0x1efc57a848b11fa)) (q (w 0x19de54589810caf 0x12243e083131681 0x2a2c32b86770f86 0x10d2250c4a10c86) (w 0x5fa321c5b71636 0xc54221826316d2 0xab41e886d705aa 0x5fa1e8c5710ace))) (q (q (w 0xf4233bc25d0332 0x16e45cf43d18f8e 0x130c28e87c707a2 0xf462ec84a11362) (w 0x279433cc4f70b21 0x9dc12c468d96ce 0x1a3437886f30c7e 0x2bc13187b91736)) (q (w 0x79c2b98165160a 0x16143e783cf0ae2 0x1f0c15683150ace 0x1bc416a86948d73) (w 0x12244f288ed0de6 0x1b6616883f48d2b 0x1ae418987c10d2a 0x26c41e785850f9e))))) (q (q (q (q (w 0x1764261851d0ace 0x1a561e887c30942 0x1c3c37682d70d19 0x1b5c15a88710ce6) (w 0x159c2b987bd0f8e 0x1f0c34a82b3061e 0x147417b87c707a2 0xf462ec84a10986)) (q (w 0xd52250c03701d5 0x42454b4673856a 0x116431c87650b3a 0x1c0c36886970866) (w 0x16dc38687110e1e 0x19dc2da87cf09f2 0x159428f851d05ee 0x1f043e483930bb2))) (q (q (w 0xacc1e383c9076a 0x2dba31cc3d10f8e 0x21fa346c7c9057a 0xa4a34ac3670716) (w 0x2df428d869796f6 0x1c3c32486d10d2a 0x1a343de85b70e1a 0x12e457a87c90f7e)) (q (w 0x18e42b485b90f9e 0xf443e382b30792 0x162a31ccaf50f7e 0x136c493458b89b6) (w 0x163626d858c8d1b 0x141a29ec4d90a79 0x136429f450789ae 0x14ee26c853a8a7f)))) (q (q (q (w 0x5ca34ac4db164d 0x134c2c141738226 0xb0e14d82c28b07 0xc22185c29d0615) (w 0xa741834309853a 0x5d60898174860f 0x7ea0fec11503f9 0x4540fc41fb822a)) (q (w 0x4ce088813283f3 0xe7a1d1c29f0745 0xa7c1d0439f853e 0x5c608981708743) (w 0xb0209ac1110269 0xa6c15f42c18536 0x12fe08b84be857f 0x130225ec1170979))) (q (q (w 0x2a1c53744c1822e 0x1b6e24a88928d73 0x2cc2378c09716b5 0xa7433846f78912) (w 0xbe614e82f88ce3 0xe52386c48d1685 0x123c46a4395853e 0x1c462448b328e1f)) (q (w 0x22e4c5c90001 0x170400045cb8b96 0x170e2e180008b83 0x462000c5c50001) (w 0x17ec08c45c58bf2 0x17ee2fe81188bf3 0x4622fec5ff0231 0x18340a841198c02))))))))) (q (q (q (q (q (q (q (q (w 0x856316821482a3 0xa922ffc6590549 0x1c642db42a58cba 0x85638182148b6f) (w 0x178a0a8c6f302a1 0x19542f545e38d56 0x180637d86ae8bd7 0x1812306c6fb0cc5)) (q (w 0x1bec30746058df6 0x184637e86108c1f 0x1702316c6fd0cd9 0x1bf42fc45c18dfa) (w 0x17fe37e85fe8bf3 0x17ea2e1c6eb0b85 0x1bac32d45fb8dd6 0x636780008cab))) (q (q (w 0xa922fec6cf0bf9 0x1a7c33342a58d9e 0x196e34f86848cb3 0x197a2e4c69f0b91) (w 0x191c305465d8d3e 0x185e32386168c17 0x172a315c6470c55 0xa8425f45cb8c8e)) (q (w 0x12f615084bc897f 0x12fa260c2a10981 0x133425e44bf899a 0x130626684c0897b) (w 0x1a52264c4d50991 0x12645d646478792 0x198e24c8b508cbf 0x18e2333c9a51231)))) (q (q (q (w 0xf4415983a70752 0x100c32e46398f8e 0x14c1b0466d8816 0x1e0c1c1830f0d0b) (w 0x1a5624984950f7a 0x1a7e1b3838d10fd 0x41c071821b00f1 0x19dc22c80af0eca)) (q (w 0xcc419684330872 0x159428e851f05ee 0x19de34a82ad0726 0xa4c2cf85a109f9) (w 0x2dbc15c85970b26 0x1f1433b85690972 0x13e418e879f0f76 0x225c5aa89b7119e))) (q (q (w 0x1a544aa889f0b6e 0xad41ae44fd8f92 0x12e41878b6f0b43 0x19dc27e85690f7a) (w 0x26dc5b889e10d3e 0x13f634a87c916aa 0x227c27e85730b25 0x16e43e784f912aa)) (q (w 0xf4434a85d90f92 0xd5a27ec7c10c72 0x250421c83eb01ce 0x25545b889b712ea) (w 0x2e0c28e467796aa 0x14745858aef0622 0xeac18887bf11d6 0xf442ec87c709fa))))) (q (q (q (q (w 0x1b5a27ec639055a 0xea418a863985aa 0x51c10346958566 0x1abe16b83ac8d57) (w 0x1a5415683110dae 0x130c28e83d10f8e 0x8b21e8c4fd0bb2 0x1edc37c84fd972a)) (q (w 0x1e0c03e80a10b26 0x23fc57a84951246 0x159c0f3857309f2 0xacc3e484c50ae2) (w 0x17661e887c10f8e 0x152c2068ba910dd 0x2dc446789e11416 0x16e43e7852909f2))) (q (q (w 0x17641d387bf15ea 0xacc1e887cb0f92 0x29242d245d98f8e 0x3343dc89c304aa) (w 0x13e447f89b901a2 0x16143e785291736 0x2bc0f38573079e 0xea458285710ace)) (q (w 0x13143e382b30bb2 0x17661e887cb0f92 0x2c7234ac2750525 0x2ddc2a646cf85fe) (w 0x18a62e486288dd7 0x173433082df0b2d 0x15242a581d503b2 0x1b44376857f0afa)))) (q (q (q (w 0x1eec3e288cf11fe 0x27f2379c4f90f3e 0x1ef43c1838300a6 0x1bcc2498af5092a) (w 0x1f042dc87cf0a52 0xc741e887cb0f92 0x2bbc5bb46f38bb2 0x46234fc3830d3e)) (q (w 0x152c33681d503b2 0x23fc3688a0b0afe 0x1e7c3dd87c5119e 0x1bee1868b7c8cdb) (w 0x1a7c37d8aef0cd9 0x14a41d584f90f7e 0x1bcc2dc87cf173e 0x1f1c2ec82ad063a))) (q (q (w 0xf443e587c9098a 0x1a7e1e38b028bb3 0x1bce2b483c90ae1 0x1e0a2f9c5f301d5) (w 0x1b1c5b846fd81d6 0x1f02381c7cb1656 0x2bbc24983a71646 0xe9c57a47138f7a)) (q (w 0xbfc50247158752 0x1a7c3e089cb0972 0x14a4225846b08fe 0x1c0c3e747198f9e) (w 0x15cc27b88fe9127 0x224c25c856716ce 0x1c6459187c105fe 0x1f1c15985b90f7a)))))) (q (q (q (q (q (w 0x23561e887cb0bb2 0x2c3a46dc4b90e05 0x1e0c0c0854b0206 0x233c33b811b0da2) (w 0xad400684f70a0e 0xbfc46d86d716ce 0xea41d387c10f7e 0x1f3c29487c70726)) (q (w 0x1f2c2ec85b90f7a 0x1f1c15988d507a2 0x11fc4e587008cef 0x153223fc7cf0896) (w 0x23561b3838b10de 0x3b4475c08b0b95 0x23b4029878291db 0x19b401885030cc2))) (q (q (w 0xbdc17e830506c2 0xed43cf87bb0f8a 0x1b4446a88b10baa 0x16e43e78529119e) (w 0x23ee14185cc8cdb 0x15cc47f85a50a0a 0x12fc2b38b3f0d66 0x15443cf87c50972)) (q (w 0x240646786ff0c92 0x224c17b866d1741 0x137436c87bf1202 0x1f2c3e7852908fe) (w 0xe541f2466d8b72 0xad4281802705fa 0xd742cb85110f82 0x1bb44ba86c70882)))) (q (q (q (w 0x233c4aa8b7105ee 0x1efc2b384b91126 0xffc20d84b1079e 0x1e7c3e2847f0cda) (w 0x1f2c2dc87cf0a52 0x14440b2869685fb 0x192429484b90aca 0x1f2c5b886c7119e)) (q (w 0x21bc4e5829488ff 0x10343a2810b020e 0x1b5c15a83e50cdb 0x2554324897508fe) (w 0xe4c1d387bf119e 0xacc2ec867705fa 0xf442dc87cf0f8e 0x1ef438c871285fb))) (q (q (w 0x1b6457a447f8f96 0x2caa33bc3cd08d6 0xd8c25c88d51222 0x14c17b82d50dae) (w 0x1f1c57a89b90882 0x16e43e785290bb2 0x1b6234bc3d10f96 0x11fc33b86970836)) (q (w 0xf442dc82fd0e2a 0xbf63e382b30bb2 0x11fe13b85d30529 0x19de282850311c5) (w 0x153234bc4590735 0x1164380471393c2 0x1c062cd87651396 0x21bc38ac97d052d))))) (q (q (q (q (w 0x14a438087198212 0x1aca380c3d10f96 0xe4c43e48938b96 0x21f625c8b9f0dae) (w 0x235614b88a10b2d 0x13ca480c5cb0d0d 0x17cc1a949198252 0x2b822f9c03706ea)) (q (w 0x1c0435a492383ce 0x1bae29486ea8e03 0xe342dc886f0f9e 0xbf41e887cb06ce) (w 0x260616b83fc924f 0x9c1834a0581de 0x2c943b24a0b8a22 0x1692543c7cf1493))) (q (q (w 0x2dec0ec81d515d2 0x144419f81650a9a 0x12e42b282b70a1e 0xad41ae86d70f7a) (w 0x1f1c220839307ca 0x14a43cf87bb0f8a 0xbdc43e8702856f 0x2a0c3df87c7056e)) (q (w 0x233c3688b55131e 0x1f2c3e788b11702 0x1efc46786490cda 0x11b418e82ad0bb2) (w 0x249c17e87010f82 0x1ee215bc3d10b72 0xa4c3b28277019e 0xbdc46d466d964a)))) (q (q (q (w 0xadc1d58441173e 0xf443e385b90f9e 0x1c043e0846d055a 0xe4c22142b785fa) (w 0x238a380c0af07a3 0x14c1b1487d8782 0x1ef43c1838305a2 0x1f0457a8493092a)) (q (w 0x11041d58aee91b7 0x249e236832b0706 0x26e4577830d0d09 0xc3450289bc8d0b) (w 0x1a141d58ab90882 0xadc46d846d124e 0x1af215bc5d905fa 0x25f414942fd8d36))) (q (q (w 0x1a1644b82988bb3 0x2141f38995052d 0x21bc3a28783081a 0x236e084810701fa) (w 0x116414289450b4d 0x1f445e49278aea 0x26560748782928b 0x1494502c19d0a7d)) (q (w 0x1c2a54bc51d1517 0x116414285a71726 0x1c643b24ae18aea 0x1f342dc87cf15c2) (w 0xdc2fa4719856e 0x2ba618984448beb 0x12ec2cc89ed1655 0x25f433649ed8aea))))))) (q (q (q (q (q (q (w 0x2c2e1d28b9a9607 0x292258dcb030885 0x192458d839311b6 0x10fc5be48db919e) (w 0x2c2c46d87be9493 0x1f1c15985b90f9e 0x236e38c87c1095e 0xf142218b030d69)) (q (w 0xacc38c87c111b6 0x1d9235ac4af0f8e 0x16e43e780fd15c2 0x1c663e084950f06) (w 0x169438588970cd9 0x3343e589cb0a52 0x26e43e784430cae 0x2924466465795de))) (q (q (w 0x195c02984b706c6 0x1f3c4dc8aef0aea 0x1f3438c85b91616 0xacc15b86b5096a) (w 0x238a32bc4af0f8e 0x25b2336c5310a5e 0x14a42a446b5850a 0x172c33482c08e17)) (q (w 0xe4c17b84408cd3 0x236e1898a968e33 0x25fa54bc39307ed 0x194c14b4ae184ee) (w 0x194e32982949607 0x2c6e05b84590869 0x2c76084886f052d 0xe82593c00d07f9)))) (q (q (q (w 0x4a427746bb8d76 0xd4433282c29663 0x2cce209849f0bfe 0x168a5a1c5050b25) (w 0x21bc48d4b518a52 0x10543b28745020a 0x2d4e25284a708a6 0x2d4a5acc14b0231)) (q (w 0xdc445888cf127a 0x2d6e1d883f496a7 0x21ea5aec2c306a1 0x130c28e4b6385ae) (w 0x16141d3856696d3 0x2dce04d83fa96db 0xa4a5bbc5870ad1 0xc841a84b7b84de))) (q (q (w 0x1ac1d14b83864a 0xc5a5c2c3e507d2 0x1a742344b8b865e 0x27945a644698caa) (w 0x1564038839e8d3b 0x841854b938ab6 0x2602185c35506a2 0x2d8c3e44b998146)) (q (w 0x2e761ff84150e8a 0x12ec18582b510f5 0x1954337849f173a 0x104c20787bb0f8a) (w 0x117c1ff84150e8a 0x22c4371867b1726 0x15d44cc868112aa 0xf543dd87c508be))))) (q (q (q (q (w 0xc2a43dc40f0826 0x1954332866f0586 0x127c20784130bfe 0x2e0c15a8b00973b) (w 0x1f1c2848b9d063a 0x1d141ea87bb0f8a 0x2544ca4b9d882a 0xb5c1fd499580fa)) (q (w 0x111405789951743 0x1eec3e28b3305ee 0x103c1ff83d50896 0x16dc2fb84150e8a) (w 0x2cce3e488b10cf6 0x184408c81ef02e1 0x196400f81890aba 0xe4c2c785050cca))) (q (q (w 0x15341a98b5d0a26 0xca41908b230a92 0x2e743e58b33063a 0xf5419e879f0f8a) (w 0x2554371849f0826 0x22c433d8b551506 0x1a745a68b7113c2 0x18465a987c10896)) (q (w 0x15242a783290325 0x1f14284819389f2 0xc842874b338f76 0x14b45ac4b9d8652) (w 0x163c27285490a9e 0x26643408b930af2 0x1f2c25d8b9d0cba 0x2a0c4f086111666)))) (q (q (q (w 0x2d545b885d10dc6 0x1eec3e2887b12aa 0x2d4c34e83d50f3e 0x2d3424f840f0826) (w 0x21ee1d58b9a8c23 0xffc43d86110f99 0x2d4c3e0869d169a 0x1a762ba8b508c23)) (q (w 0x162a308c6111769 0xb3c27a458b843a 0x2d4e067826696a3 0x128a111c2230b19) (w 0x33c3b28b5988c6 0x9a410c8208974f 0xb341594ba984da 0x228e4518292975b))) (q (q (w 0x2ede2c382030ad1 0xf925dcc5430b25 0x7641484bbf857a 0x15fc2be866d1783) (w 0x14fa5e1c5a90b4e 0x2c745434bc582f6 0x225c30887c3150f 0x2f1428e4b1d8b6e)) (q (w 0x225c5434bc58a4a 0xb2c5ad4a878b6e 0x1f454b4b5b8552 0x2f1e17b8444952f) (w 0x18443e185b91639 0x2c7618b84448c23 0x8d25e4c3af1645 0x11d41594bcb840a)))))) (q (q (q (q (q (w 0xcdc502447588f2 0x5ca19bc51d0a4a 0x2e82502c5fb0c26 0x27c1fd4bcd813e) (w 0xc2c3358998979f 0x2f460fb855c8cd7 0x8f411d82170415 0x2f5604e814717a7)) (q (w 0x242a5ebc3ff094d 0x14e40bf490b878a 0x2e825ecc51d0a4a 0xccc43a4bdb8146) (w 0xebc2204875879a 0x2f7e13b829297bb 0x99259ac3111669 0x13dc2a44be18412))) (q (q (w 0x1714307817097c7 0x255437185588c1f 0x2f9e01b89ce97cb 0x1c8a5f4c4f709d9) (w 0x11fc2a74beb81f6 0x1c5c1cc8bbe88ff 0x8140bd82648e2f 0x2fb604180e8977f)) (q (w 0xaca5f7cbaf097d 0x8141334bf18666 0x2fd6068826897e7 0x159a5fbcbaf0981) (w 0x8145d14bf9875a 0x130430085c497f7 0x168617b85a097fb 0x236c19b82ad17b9)))) (q (q (q (w 0x2ffe16884ec866f 0x1bf2600c027151d 0x5fa37ec03100a6 0xb4c45d4c03833a) (w 0x1294602c3671177 0xcde1898336980f 0xf92604c0af0df9 0xb1c1ae4c0b8582)) (q (w 0x303e32385b4981b 0x10541fd80990e89 0x30242224c1187fe 0xc4c5be4c138626) (w 0x23f45248444982b 0x1bf443b4a498626 0x11141c980af07ca 0x23ba43bc31311fa))) (q (q (w 0xd642204c1785a2 0x231646284a29833 0x1f2260dc6ed14b5 0x7642e64c1d9672) (w 0x4bc2724c1f83aa 0x2b8c3dc4c218a02 0xcb61968aac9847 0x1f1c31cc2a90c71)) (q (w 0x282c5954c258986 0x1ef460387be9417 0x2aa41ff87c30c22 0x1f0c554840711ae) (w 0x301e44c86ac9553 0x81a613c08f0db5 0x19743734c298432 0x30ae0f385688dcf))))) (q (q (q (q (w 0x2bc35480c51689 0x13dc5d58c168d53 0x2d161688bff09ea 0x278428884fb1801) (w 0x2d545b887031506 0x18443dd87c50976 0xfa25d5c7cb0a52 0x30064aa89750582)) (q (w 0x304289802101d5 0x23ac6004c2d82de 0xdec33089990c1a 0x23ae22f845b093e) (w 0x1ab41b285f71825 0xc4c1b384a705a6 0x11443e0844b1492 0x18443de87c31552))) (q (q (w 0x14a45a287c89803 0x30043e584c91756 0x117c22d86110f7a 0x1f343e18aa908a2) (w 0x131c5ec88da968b 0xb4c1b280091742 0x30061898445019e 0xb441fd800f09e9)) (q (w 0x30042648bab0f92 0x116c2258b4507fe 0x1f04231876508be 0x1f0c55487cf08a2) (w 0x2d163e686110f7a 0x124600c2d506c9 0xcdc5ee84c713d2 0xf424f4ca490626)))) (q (q (q (w 0xb043dc83e5174e 0x23ac4cc8c2d0c1a 0x1eec3e284a706f6 0x117c22d844b0f3e) (w 0x1f0c55484510f82 0x233c35085290c22 0x2a0c4588b810baa 0x1f2c5d589e516aa)) (q (w 0x1ef45a287bf13d2 0x117c22d844b0c22 0x1f0c55484510f82 0x21da160c7cf0f9a) (w 0x1ab435085f712f2 0x29241b387c3094e 0x18443de8aa90896 0x21de0f98a7487a3))) (q (q (w 0x233c35084071151 0x27a60b7851491d7 0x2d143df88eb17d5 0x118c3b282c10f06) (w 0xb063e187cf1552 0x3343c18945157d 0x112c1d58443015e 0x18443de84630eca)) (q (w 0x1f3c22887c10582 0x1c0a475c7c31552 0x137425f8b7d05ee 0x13ca381c6110f7a) (w 0x2ebc381494585aa 0x1a84253836706f6 0xf443dd87c5119e 0x1efc2a8845f08b6)))))))) (q (q (q (q (q (q (q (w 0x11443e082c111d6 0x1c0e55487c30f9e 0x23b43db80c11845 0x1bf40058783011e) (w 0xd8c330803100a6 0xf9403e82b50576 0x1e7c3dd87c507ce 0x79c00f8b8891db)) (q (w 0xacc34186f30002 0xad4164806b170a 0x1e0c1b180e901d6 0x33c06686fd0f72) (w 0x23b41c98443015e 0x129c1b38b7d061a 0x22c435085d51702 0x1f241e884c5119e))) (q (q (w 0x1e7c3dd87c70e06 0x1efc2a8845f08b6 0x18443de82c111d6 0x11443e084630eca) (w 0x2aa422587c30f9e 0xbd41c4886e8dfb 0x14a43688be30a9a 0xacc1648019119e)) (q (w 0xc4c18683a90f96 0x1f3c3e384450886 0x7ea00cc6110f7a 0x7c12d825704f2) (w 0x23c04580eb0b96 0x2d5445e85d5129a 0x1ee43c1862b1162 0x6405780cf019a)))) (q (q (q (w 0x101420486610e8a 0x1efc37e83ff093e 0x1d94160855111d6 0x118c22d845f0f82) (w 0x1eec3e287cf08a2 0x2aa422587c30f3e 0x7ee1e283b08033 0x27f2160c26f0529)) (q (w 0x18443de82f58092 0x22a439184a706ce 0x1efc3e188cf0d42 0x1f0c1688c108c57) (w 0x127c20981928dfb 0x1bf43e488cf0da2 0x166c3dd87c50a12 0x2aa43e187c1089a))) (q (q (w 0x1b5a37ec6110f7a 0xffc3e382d116b6 0x1f2425d8b6e8e07 0x266430682be8f73) (w 0x1f143dc82dd11d7 0x2aa4226844f0f76 0x132438186110f86 0x1efc31586fd0f96)) (q (w 0x1f3400c86110f7a 0xbbc36b462b8f82 0x14cc25346fd89da 0x26643068c0a8a67) (w 0x1ee602483628e07 0xf941b38723056a 0x1a845c084a71152 0x18443de88cf1162))))) (q (q (q (q (w 0x1f3431583990f86 0xdec38147238f82 0x22c43508b81094e 0x18443dd87c5119e) (w 0xf544f287228e07 0x2e82315c7c30c56 0x221c00486a117ae 0xc4c1b383651826)) (q (w 0x2aa422587c31492 0x1c8e30887bd05a2 0xc342408c0906c9 0x1f1c55583a50566) (w 0x3c1fd48ed85a2 0x1a8425383ff13fb 0xd9c17688ed110e 0x13245ff84f5182e))) (q (q (w 0x18ac3e182d10e46 0x1c8e30887bd0032 0x18ac3e189e507a1 0x27c21e8c7230f7e) (w 0x17542538c0906ce 0x110c46788b10d42 0x2aa422587c30726 0x23b630887bd0c56)) (q (w 0x1c0c27685770cf1 0x129c1f28325056a 0x22c435086ed1702 0x2aa43e188ed119e) (w 0x132439187bf09ba 0x1c8c4f287cd07a2 0x19e660e83d18f86 0x2652391c3350565)))) (q (q (q (w 0x1b74057892d0bee 0x2cd459984450566 0x112c3e38a490626 0x23b630887bd0b36) (w 0x12ec5b782b51821 0x2c2c3a288ed0f96 0x1f344f28413082a 0x131c3e480190c56)) (q (w 0x1f0c24f83ff07a2 0xf465548679077a 0x129c2cb8547052d 0x233c49e889f0c92) (w 0x1f0c315c8b112aa 0x2e5c0f386a88cf3 0x26c3c187b7117a 0xfec3a2807d012a))) (q (q (w 0xb4433c83ff082a 0x1f043e186110f7a 0x30945fc40958032 0x1aa628484c30ac2) (w 0x12fc2cb85410a1d 0x129c1bd89990c02 0x10b449e889f1506 0x1c0c458895516aa)) (q (w 0x1efc4f286a90f96 0x1eec3e284dd012a 0xf442a886110f7a 0x2aa43e0844d089e) (w 0x164a04ac0190f86 0x1734149842d8426 0x192448d81d503b2 0x19844aa88cf113e)))))) (q (q (q (q (q (w 0x13e4226844f0826 0x2543e484f911a2 0x1e7c3dd87c50f82 0x1c3a04acaa90f86) (w 0x243c1836306ce 0xb44597807d013e 0x230c51246a9815e 0x27c03e878301d2)) (q (w 0x10942b982c507fa 0x1aa42628b6d0ace 0xc3405784230e8a 0xffc220844311fa) (w 0x1f0c3e3887b0756 0x641e88aa90896 0x6630887bd012a 0x19e204ac2c906c5))) (q (q (w 0x663e1801913ca 0xf921e8c39907cd 0x13e42a744258732 0x19e62ba896c8c23) (w 0xfd2354ca870031 0x1aa2381c3ab058a 0x8ba00cc0190b72 0x59428846a9972a)) (q (w 0xbbc0ad85068f3f 0x15fc2be866c8f7b 0x23b628285969187 0x26561bd85030a9d) (w 0x1ea4f2c0bb0869 0x130c36b407b8796 0x3dc04f87d69493 0x2a1e3ed8a6f0916)))) (q (q (q (w 0x1f82554c09f01ed 0x262c5d086118c22 0x28fc1b984a707fe 0x24f432789e10faa) (w 0x22a2585c7db0ca2 0x2e843eb898b0916 0x13e43f082d513be 0xfea454c7250fb6)) (q (w 0x22a42a749df85a6 0x24f432789e106fe 0x1c9458587db0ca2 0x22a614a810101fe) (w 0xb4c3eb848b12f9 0x1eda585c7db06c6 0x2cce0e281d10382 0x2d16048805f021d))) (q (q (w 0x13dc27c84f30fc1 0x129c35389e10a9e 0x1f5c3ed848b1316 0x2e9e60384a696df) (w 0x1f8a5d5c3710fa9 0x2ebe29385290a42 0x25042a6835305ee 0x5940d84bd793c2)) (q (w 0x2dc44ad8bd717bb 0x2f8e21083fa97af 0x1f9c0e8837517ad 0x125c39287b70b72) (w 0xdcc0e78b6e97af 0x1edc3928bd70fb6 0x114005800d0faa 0xf54018805300a2))))) (q (q (q (q (w 0x2fae324892497af 0x262a604c37311b1 0x3f43b34c118b72 0x305e0be87e29827) (w 0x2b16004800d1589 0x2e9a60ecbd70fae 0x241fd83ff0d72 0xdcc0068bd70fae)) (q (w 0x30743ed80530faa 0x1160228725039e 0x1eda1b9c17d04d9 0xa52022c04500a2) (w 0x13e44f146b984ea 0xb5c25387e10d4e 0x278e5cd83fd07fe 0x1a9c0a289e10c21))) (q (q (w 0xfb405584a7002a 0x1ec05640ab87fe 0x65c0f2811d02b2 0x4c00381c30382) (w 0x1144f180ab07f6 0x26cc33983fa80f7 0xe4604891b07fe 0x43c0ed807b0f6e)) (q (w 0x1ee02c85b90fb6 0xb5c3f040ab8b76 0x193c4f0854f09f2 0x12d41fd82850532) (w 0x1ec3f387670156 0x13a415c89988157 0x154c016802b0b7a 0x15ec07080df00ca)))) (q (q (q (w 0x1f9413d82590b4e 0x263c06883ab0fa2 0x1f642f585d71106 0x1c4435686a10d46) (w 0x12d43ed8463094e 0xe4c1fd87e107fe 0x4a45558013028a 0x1edc0df81c102ca)) (q (w 0x1f9c05581c5039e 0x1e843e9876700f6 0xae02280af0fba 0xb6228893f1249) (w 0x1d1c0ed8415174d 0xac07e80f90fb6 0xbfc1b287d48057 0xe1418c406585ee))) (q (q (w 0x2ae1b1807b86ca 0x11643ed85b90fcd 0x5940df40df88a6 0x7443db825704b3) (w 0x9d40e280af0bae 0x11407d87670fa2 0x1054253457b8e4a 0xdc458587d48c23)) (q (w 0x18441b382930ce7 0x40c3ed80ff0e8e 0x3ec3b387d104ea 0x15ec3568725008a) (w 0x10fc1b2457b81a2 0x1f5c49fcabf05a6 0x1f6c2bd8a3f0916 0x1c9402280ef0206))))))) (q (q (q (q (q (w 0xfec1e288f08af7 0x1eda4f1cabf05a6 0x71405581d114ca 0x2ac0098b328157) (w 0x11459940ab808a 0x1f8c03284369617 0x6fc350817d1292 0x7441b887b70c22)) (q (w 0x35c05587d50026 0x71407f8747015e 0x2c2c07d876701be 0x1f6c2bd87d90912) (w 0x19639280450206 0xdc421a894b0c21 0x278c1fb87d50726 0x1f7c1ff84090fae))) (q (q (w 0x1f6c07f8747015e 0x3ec3b380df0206 0x2ae392804501de 0x197418f83230a99) (w 0xeec4ca88ed0232 0xa6413e82810b2a 0xeee3ee87a10fa6 0x1edc2948c17175d)) (q (w 0x1c441dd84368af7 0x225c4a489e1113e 0x1ab435086a70d4a 0x2bc06f80ab0946) (w 0x1f6c03280fb0ece 0x19ca055c7250206 0x194449e861106ce 0x3443e88275052a)))) (q (q (q (w 0x3fc3a380ab0fb2 0x1f6c03280fb0ece 0x19602287250206 0x28fc24589e30fad) (w 0x40c3ed80650157 0x1143ef872501de 0x1143ef80aa80cb 0xac3ea40ab893a)) (q (w 0x19402287df13c6 0x6c29783948057 0x1bdc2d4843501c2 0x17ac4a4898f050a) (w 0x240c35686a10d46 0x1f4200dc7dd0f42 0x6c01687670196 0x304420287e703b6))) (q (q (w 0x2bc1bf802b0fae 0x6e07780ab00ca 0x194015c37f11b1 0x6e00d80ef0156) (w 0x3e43a384150055 0x19400d84530ece 0x22a200dc0ef0156 0x1d9c087827503b6)) (q (w 0x1f6406880cd0fa2 0x16402280ef0036 0x19b200dc49d00ca 0x278a015c5030a0a) (w 0x2ebc2a6402d813e 0x1f545cd8375087e 0x1f7c04f89e3096a 0x76c2dc87e7008a))))) (q (q (q (w 0x296c3f040ab80ca 0xd8c20682d5072b 0x11445484b70e8e 0x1f8a1ddc4970faa) (w 0xd943db831313e6 0xeec00780110386 0x2ac3eb84970faa 0x2784326889f008a)) (q (w 0x237c12b81650c9e 0x1940ed89250c92 0x3443e88275015e 0x16e43f380cd0ece) (w 0x225c2db801b0fb6 0x1f9c06887d1124a 0x1f6c03281db0b72 0x98c2b540ab8036))) (q (q (w 0xbdc1c98573175e 0x10dc21a85a70b52 0x192c3f28949131e 0x2bc14a89270c92) (w 0x35c14280df03b6 0x1942dc87e701b6 0x2ac3ec801b0fb6 0x6e00d87db1826)) (q (w 0x6c56e802d12cd 0x6e02287df0156 0x441b383631755 0x2dbc022801b01ee) (w 0x44007849d1616 0x11400d80f7013e 0x5b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(12,11677712430),(13,100066229706806),(21,309517956924196228995452665890),(22,100066229231670),(34,100066229608502),(61,70730204169238078947467406),(74,114363102470286),(140,14905419600110310195234),(153,1324087980348211239),(154,1324114368627277863),(168,15532626910815719833608),(184,10994520702001000833034),(185,10994736874783114616842),(186,10994736881380184383498),(201,61147003087371404818831084904031780930),(218,2332742054721694262400277683683342),(240,11879694480),(241,102815746965555),(252,11289668611578937106450),(253,133055538471123),(254,11289920815357093109778),(266,15385107008019447037972),(273,138554908508349),(289,12416630936),(290,21475221521),(296,7505387856700126030729720984199195),(300,96768768458795),(327,1013413832088191132),(338,14794739153262386675778),(347,1094498417932353582),(351,1468220762757857351),(352,21476384816),(353,1468229559387750471),(378,118211460325521),(380,247615514018881117783834509330),(382,2941275),(384,127007620407462),(387,12175256455500821782538),(388,12175328513094859710474),(389,6775141880085588885621298107613254),(406,1026942225639629000),(411,76171255918323485374070991),(420,1094495120404332698),(441,1058448728716075162),(458,1693479915943034934),(461,856686849419560108616812060701),(463,12470404365078758055954),(464,12470512451469814947858),(465,12470512453668838203410),(488,103367400751576146292432918),(496,284757342491482268171831132183),(497,27649343536),(529,1026940026482163865),(530,103367400751576146292432966),(534,206715165843509),(564,2515266406971510306941989988876316),(570,1026942225773822109),(574,1139536065151606984),(575,563007133395148848),(576,1139531116141191322),(592,10551960991959626235921),(596,522470889263595545),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(637,1657384043413250121),(638,238047958810646),(643,15638003880),(665,4280113052794485407824),(669,138554371817676),(670,130307833036972),(671,138554371571884),(688,1139545412208287850),(701,61057653792546199668441134),(705,13724936101522781667380),(709,134706416484531),(710,138554908508340),(716,206715971493976),(720,114363101438023),(725,1094478076094898346),(731,3539038),(734,1751936541212688394),(735,1860046026913366058),(736,1769950939722170378),(737,1787965338231652362),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616330),(741,1842008533760098314),(742,15089887040847405711394),(743,1657393389530382384),(744,3449191),(745,3023169),(746,3514655),(747,3547451),(748,770108),(751,3514641),(753,3514649),(758,2621487),(759,2842911),(761,3468343710911968788497),(762,423381797762711569),(763,3547423),(764,14499591230488700059682),(765,14647165183078376472610),(766,14794739135668052885538),(767,14499591248083033849922),(768,3187043),(769,123159664902239),(770,3186983),(773,3350823),(774,3187015),(775,2028384577127457100133599765872650),(779,3350827),(780,3984857034282886316046),(783,2482270),(785,3547439),(786,3186995),(787,963869287847886934),(788,1382641371768307722),(789,6510329944),(790,3219787),(791,2892087),(793,3449143),(796,1040456873416499407),(797,124828047983311868127567898),(798,423371354281492506),(801,423388948615282714),(803,16443400371),(809,57179973845040),(810,14647165200672710262850),(811,1013422079767593006),(812,3318087),(813,3318099),(814,14942313105852063088706),(815,1288077325875011610),(816,15052993570294320398402),(817,396364600662482975),(819,1008923976758067258),(820,252563344724350999822212415498),(821,3724368744495445259213762556098501381221564482),(822,2535571101611267883558907536539682),(824,32039412254177977467813898),(827,259997634494815537700442308642),(828,68727194976316),(829,3514703),(832,3187027),(834,29058629680),(836,68725987041368),(837,2842967),(838,138554908508345),(839,423371354281426970),(840,196819494387782),(842,21475319837),(843,856692290065372727563801321501),(845,3514715),(846,1711436585595920476),(847,133605831188693),(852,238047958712342),(853,1040433780585029799),(855,1040451374918820039),(858,68727262085149),(860,175925820260381),(861,2312442308819152052944432278290450),(864,207269954773014),(865,1040449725315760270),(867,3481963),(871,3948026620722459328591),(875,1040456873416392902),(876,1040450275608510671),(877,1288079525166702614),(879,1860050425496748114),(880,3039591),(881,3449203),(883,13761721485134651785282),(885,563008783602286640),(888,12282306713),(889,133605831123122),(893,120410483581133),(894,1040456873416532166),(896,120960976576539),(897,8966104026902922125513),(900,972895731106103367),(901,1657393389530579024),(902,3579064711052628934726),(903,3579064711049407315990),(905,233653469315120),(906,770096),(907,34760417766588171598618703),(908,120960976576587),(913,1067478470241165512),(975,1630397080600928354),(988,114363102445713),(990,15638143153),(1076,1094495120471548102),(1077,1008901983707070513),(1078,13429788191944845393964),(1079,11678122033),(1080,1504255607157899334),(1081,196819561537571),(1082,125359158403281),(1083,517946946456313878),(1084,113813011112078),(1085,133605361385687),(1086,19441987909594579362542394847122489378),(1087,1657420330048479312),(1088,11142049619144025038865),(1089,3383655),(1090,2941249),(1091,3383583),(1092,2629919),(1093,2941231),(1094,126458870440032),(1095,1035951069798907993),(1096,486447590205259818),(1097,1598814153882091530),(1098,1441271737995706427),(1099,3547457),(1100,3547184),(1101,2351152),(1102,102816283074587),(1103,3449209),(1104,3088705),(1105,7785480252),(1106,29319919527920161192624150),(1107,3088753),(1109,2621457),(1110,1026937277300465809),(1111,8264979067335235330075),(1112,3506270),(1113,3383599),(1114,1094503917638443206),(1115,123159933796447),(1116,118761685827727),(1117,118761685909711),(1118,51679127093270),(1119,3088687),(1120,51679127060494),(1121,309520374923409404246408626210),(1122,1697910392141611096),(1123,463924094241996825),(1124,2515288693821595292415957181939756),(1125,1585320401054597151),(1126,109412078534798),(1127,3383390),(1128,6980091992),(1129,468422743449452566),(1130,6980042800),(1131,2891870),(1132,53332622901328),(1133,9298217483321558556876),(1134,522474188201197638),(1135,3383611),(1136,10551960998558575091726),(1137,2028448957264014187371642338213922),(1138,7785398360),(1139,3481959),(1140,1914086473058533414),(1141,247614002861602096447494873154),(1143,114363102445735),(1144,8412692695292820635790),(1145,25233883239),(1146,27649802344),(1147,2629935),(1148,113813011087511),(1149,123617277192007761833295906),(1150,1058466873409683663),(1151,7785480286),(1152,1526756559844163594),(1154,1094495670428688586),(1155,114363102445719),(1156,1040440377856114857),(1157,1026940026213769419),(1158,123159933337695),(1159,1396163716932059167),(1160,3023211),(1161,56631157719088),(1162,1058448728514674830),(1163,11142315338119512449038),(1164,127558852591655),(1165,3375152),(1166,127558852591791),(1167,1013423728900579470),(1168,968374535870169230),(1169,134156726853683),(1170,175930249535536),(1172,1711436585125765173),(1173,202317387653161),(1174,118211527385238),(1175,824256049930616982),(1176,59380607942704),(1177,563008784206331952),(1178,1445688469694529562),(1179,28411527860064937010446350),(1180,1044962122311065775),(1181,3121523),(1182,3514721),(1183,8080642292014524842126),(1184,3481935),(1185,1445724207111176252),(1186,127558852665510),(1187,119861130018911),(1189,2892123),(1190,3416379),(1191,8264992611671437213754),(1192,8412728729038447321295),(1193,1040449725382910154),(1194,3440734),(1195,8043496567099238236206),(1196,119861129502799),(1197,3481903),(1198,123159664386127),(1199,1008923975952883758),(1200,1026944424327389391),(1201,1135024764445753439),(1202,117661569892447),(1204,125909115551839),(1205,3383607),(1206,7785349180),(1207,30239925600278),(1208,176475307556886),(1209,157783609884694),(1210,3449175),(1211,2810143),(1212,3383639),(1213,157783609982998),(1214,2629726),(1215,6308724784),(1216,127008023134358),(1217,423364756406321166),(1218,2810191),(1219,1040432131183337622),(1220,1139536064883155144),(1221,1008923976489705526),(1222,2892119),(1223,3416445),(1224,32989308665882),(1225,270248416591085594),(1227,932341891634380959),(1228,14315123807345938333762),(1229,1135006073687965820),(1230,133606032556210),(1231,16309330098),(1232,53332622934096),(1233,986391133402873998),(1234,1008923976758190138),(1235,1058448728581857446),(1236,67706560945640616858271766),(1237,932341340804694166),(1238,4243016879570600280086),(1239,103366643630131),(1240,1094504467595583658),(1241,3383631),(1242,2892111),(1243,3416411),(1244,963865988372881454),(1245,125908443971679),(1246,927837191353917486),(1247,1040432130981970062),(1248,8486484121853924925523),(1249,138548934582331),(1250,68725785362461),(1251,1035930179346415677),(1252,1089973374874959933),(1253,1135002774078464046),(1254,196819494158374),(1255,423364755332448270),(1256,1035951070201561183),(1257,8633787858466026315806),(1258,8929278060856559296542),(1259,8634085096041432768608),(1260,73148646171804746002489439),(1261,125909115060319),(1262,16309330130),(1263,118761685901462),(1264,3481969),(1265,1026938926433222798),(1266,104575551798932480008347677),(1267,9298167939323382202461),(1268,13355924648406880313355),(1269,3383659),(1270,4612203991215320531018),(1271,486445940870938703),(1272,127007553347726),(1274,199568609050672),(1275,24361468008),(1276,3383667),(1277,3039553),(1278,118761685827751),(1279,3121212),(1280,68727262117948),(1281,8486484158686758821927),(1282,2150183021712667094620374800023562),(1283,3039601),(1284,3039543),(1285,7343049354730749886066463599083596),(1286,113812742193233),(1287,102816753819802),(1288,3121529),(1289,32989040132118),(1290,128655545450667),(1291,8633927509641927180442),(1292,1053945129088696474),(1293,123159933730911),(1294,247613398103517356855681761290),(1295,247607957051759260403119570954),(1296,25234841716),(1297,206715904262229),(1298,206715971444761),(1299,3416435),(1300,3088755),(1301,4280162591290404823090),(1302,1134993975368638494),(1303,270242369075757070),(1304,4611951756646744727566),(1305,114363102060686),(1306,1666400589322010674),(1307,1418664122547224598),(1308,128655344148651),(1309,2580783),(1310,1089994268951330911),(1311,1008919578443243574),(1312,1135030265225117791),(1313,990912328639144095),(1314,11585073224686030372890),(1315,1711436585595797564),(1316,8966176092744169619654),(1317,3800470670434248310822),(1318,129207784259693),(1319,1058466322848465038),(1320,4612203984617176752178),(1321,4612203984617176784951),(1322,123159665295455),(1323,1058469072097337439),(1324,3837359642336783638542),(1325,25233776728),(1326,123159128031327),(1327,1058469071358771295),(1328,109413219557518),(1329,32438948700186),(1330,1058448728581857422),(1331,3022896),(1332,173176772771878),(1333,517946396431851546),(1334,1008893188150911000),(1335,1008906382693097526),(1336,13651108582383788974135),(1337,9335079442422691348680),(1338,32989040230422),(1339,1008901984646586414),(1340,1053965468711075935),(1341,284758551601674732553099362330),(1342,103915594293390),(1343,96218677321870),(1344,11585073225236054728730),(1345,3416427),(1346,1950091627960090666),(1347,8264961084825986129974),(1348,1035951073422786655),(1349,9298226495469085360330),(1350,2028463815567242959403672777801746),(1351,2028463814962558657141726528421898),(1352,1135020363647705166),(1353,25234841688),(1354,1711436585058926652),(1355,118761684885527),(1356,1044962122311065769),(1357,123708951281806),(1358,123708951027854),(1359,113810661957786),(1360,68917073721256414755258518),(1361,1013428127551529110),(1362,1013430326440575130),(1363,8412728729038447345864),(1364,118208171557006),(1365,14430126247),(1366,1026942225639637192),(1367,8412710711340798976150),(1368,936862535503962271),(1369,114363102478503),(1370,118761685573782),(1371,118211594494102),(1372,120410617782426),(1373,99517681959056),(1374,1026944424662982860),(1375,118211594543254),(1376,68916852369334729294020762),(1377,100616455241779),(1378,15101255823),(1379,101716906582168),(1380,563013181246160946),(1381,1026944424931451080),(1382,206715971362841),(1383,1693422187086274585),(1384,7969961829225159319755),(1385,1914089222441615402),(1386,932356186829086879),(1387,125908712800351),(1388,8707921672962785788108),(1389,2028404386284037923462673126932490),(1390,981897980679020598),(1391,981897978665754648),(1392,68725785452592),(1393,1094477526070509718),(1394,119861130412127),(1395,1094477526070542490),(1396,1058466873409659034),(1397,1053959974374162527),(1398,963883579619401744),(1399,963883581632667694),(1400,981902378993967162),(1401,1035947775424774239),(1402,981902378188660782),(1403,981902376712265752),(1404,1053965471932301407),(1405,1008919577906372654),(1406,1094495120471548054),(1407,1139539913039519898),(1408,1026938926232289433),(1409,6979977264),(1410,1094498968963555482),(1411,265739869027016730),(1412,1058466322915647686),(1414,6715398548333900587023),(1415,93468153200689),(1416,1288077324264357913),(1417,1094498968359362743),(1418,133056142303399),(1419,68727195025496),(1420,53332622934104),(1421,104576695506072249255059485),(1422,8634067138824441004186),(1423,563003285842837578),(1424,1099011915513651410),(1425,8634067138824709456076),(1426,21475860509),(1427,118211594076303),(1428,71032767710572707816292511),(1429,1630371791766306890),(1430,10551960980964509982742),(1431,1040449725517127830),(1432,127558852821031),(1434,1139539913509396685),(1435,1139539913509298381),(1436,6912983128),(1437,24696946729),(1438,1099011914909311159),(1439,21475860533),(1440,118211594543306),(1441,25233883177),(1442,8265082694661450203287),(1443,1657384043480358991),(1444,12986944728738332008521),(1445,1585320401457315919),(1446,53332622901327),(1447,423388396711567382),(1448,127008761258150),(1449,986391685037965469),(1450,3407966),(1451,563003286044213277),(1452,12987070831177568550941),(1453,8929264583050610270409),(1454,6775131975356348764950071230414920),(1455,3121246),(1456,563013732344250460),(1457,127008090284185),(1458,1058469622188753101),(1459,15571149026),(1460,1094504467595583690),(1461,1585320401457348687),(1462,1139544311555875029),(1464,3473502),(1465,972895730301067417),(1466,10551960996359283400718),(1467,1139544311555596466),(1468,59380607991888),(1469,2621629),(1470,13960339658),(1471,23019192408),(1472,3514711),(1473,12322848430735546228806),(1474,6937420966373282454330931436748870),(1475,118211594469465),(1476,423370803921633306),(1477,130307833053387),(1478,104575551798932479471476767),(1479,4280131071041889566800),(1480,109413756493990),(1481,916177787583101432530488442964),(1482,3547447),(1483,51680737902614),(1484,127008023134391),(1485,14497276114),(1486,1630361895557636173),(1487,9298253513218558951634),(1488,127008090284182),(1489,12349530290),(1490,76171292811814382176207058),(1492,1089973926376063130),(1493,927841585306673206),(1494,1026938926769209543),(1496,3837346154080910327878),(1497,127558852821207),(1498,53332622934095),(1499,1139544311555645621),(1500,206715971543089),(1501,15503999081),(1502,127008761307302),(1503,8966176069101918019757),(1504,21475328041),(1505,7708107968795399030618547114442786),(1506,9298217483320551882939),(1507,120960977158219),(1508,599233709292125307270466224332),(1509,1094477526137757862),(1510,127008090284191),(1511,118761685827743),(1512,13651113095329265180691),(1513,1089973376687325334),(1514,1089998115900416159),(1516,8670987640872774353070),(1517,127008090284215),(1518,1360181098931675150),(1519,21475860539),(1520,8929070911221921120426),(1521,1013428126947156118),(1522,522480785271013458),(1523,3468343696618317594641),(1524,127008761233513),(1525,226507784413232),(1526,10551960978765486702617),(1527,282281160255261593010564563010),(1528,1026942225304133832),(1529,1094478076094898330),(1530,986391685037899935),(1531,282282369181081207639739269186),(1532,9003105606939157643476),(1533,133603213639863),(1534,282282369181081190045405478946),(1535,1044962122311327951),(1536,127007486197902),(1537,130304611565739),(1538,118761685901393),(1539,2891824),(1541,6937391252185562137352696987500616),(1542,1040445877025063113),(1543,9335115471769533120691),(1546,129207314809039),(1548,8117553796213345214663),(1549,27649695832),(1551,1842027226665984034),(1552,1612345298024587305),(1555,10551947485560669921311),(1556,103916332564659),(1557,134156727894067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466499,get4 s2466499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15342be857f0055 0x227c4f085950b2e 0xa641ba864d0c9e 0xa1420681db0faa) (w 0x1f9c39283630ece 0x16e408184b701fa 0x1f5c3a3802d0fb6 0x1f4c04f80910022)) (q (w 0x6c07b87dd0f42 0x174c2e7401b808a 0x2f406085ca805b 0x9dc49a8924808b) (w 0x2fc06185c880cb 0x71c0e581188157 0x9a410c826c81bf 0x72e0678268838f))) (q (q (w 0x8661e783c50acd 0x9a214cc0470381 0x130c10c43bb82fa 0x174e4c688ca886b) (w 0x70a2f5c0210ce1 0xf3455346118026 0x70451c81c28ca3 0x19ce09d84ee8ce3)) (q (w 0xc62351c05706c5 0x1a2c1f246a78656 0xcbc18a468b8872 0x139237bc5250a3e) (w 0x13c0e04711910a 0x221627c88d48f6f 0x130c54548a983a2 0x4ec0dd48cb96d2)))) (q (q (q (w 0x180c1698a5c91ab 0x240e0e18a7691db 0x244d6816502da 0x2bc5558abf00fa) (w 0x180c4868a5d087e 0x240a493ca5f14f2 0xf3c2da88a904c2 0xffc52e89db11e2)) (q (w 0x118c50684a89207 0x296a254c79d145a 0x149c28786c5113e 0x2afc00484a91206) (w 0x33c3b08aab05a6 0xffc25d89270f0e 0x29e421f843d05ee 0xc342118a6d14be))) (q (q (w 0x276c301890d14ba 0x1f427e443d891e 0x15cc5128abf0df2 0x1e6c2b8856703ce) (w 0x297c26e84c5087a 0xc342118a6d087e 0x276c301890d14ba 0x1b042b5443d891e)) (q (w 0x132427b83cf0b2e 0x2427a84f311e2 0x2cbc168807d1556 0x297c21f843d0f2e) (w 0x243452e860313b6 0x296221ec3ff091e 0x13dc19a852102ca 0x1c7c53b82b30992))))) (q (q (q (q (w 0xe9449684f509e6 0x2c02480550756 0xd940188b410012 0x180c4ed895305a2) (w 0x12a6247890d14ba 0x2c2428e892d0e45 0x1544548a768d83 0xfec1ff89d106ca)) (q (w 0x180c52e82d30952 0x4c45618a6e8e47 0x188c4fc81b30abe 0x1e42481c6dd0da2) (w 0x2abc60c47238e46 0xf345cd492787fa 0xacc1d284411293 0x259e4ed8603121a))) (q (q (w 0x110c21e80a314dd 0x259c1ac83f510ea 0xe943c88a5d124e 0x243430189db0566) (w 0xe1652e83850712 0xd7a1c4c27b0ec1 0x110a493c2d30092 0x28c30149679312)) (q (w 0x180a4d6ca6f132b 0xe1652e838505ea 0xfd41fe843d1359 0x110c169843d8c06) (w 0x29745a08602935b 0x28360f9855a93e7 0x1562503ca070a91 0x2439146e18dc2)))) (q (q (q (w 0xfd2391ca5d06ca 0x289647e8b0910ea 0x19ba104c21d0411 0xb4c3914a398bf6) (w 0x2966301872394ba 0x297430189ad0881 0x225c45549ad921a 0x76c2a78a6d8dba)) (q (w 0xdfc553c4f91517 0xe161c2871f0f22 0x11cc557c00911e1 0x276c59786d9135a) (w 0xe143cb82d10f22 0x26b6486860314ba 0x276c52f84c90df9 0x29741c2879705a2))) (q (q (w 0x2b0e48686030756 0xe143cb87910952 0x3c5a844a9935a 0x297c18684c90566) (w 0xe9425483fb14b2 0x24344ed89ad0756 0x29741c2879705a2 0x1aa437c44a98c06)) (q (w 0x1f44ca859114de 0xffc5618b2f145a 0x13d427b812913fa 0xb443cd84c909da) (w 0x12a430183850f2e 0x2aba254ca5d14be 0x2cbc21e8443079a 0x276c25483ab10d2)))))) (q (q (q (q (q (w 0x1e5c1688791121a 0x1c8c3018a5d070a 0x4a446943858c06 0x10f627684f509ee) (w 0x25ac27986ed1525 0x15ac0f3822d1556 0x28941e7843d0992 0x265453783ff00fa)) (q (w 0x276c48682d10db2 0x2abc52e8603165e 0x2cbc4ed82d10db2 0x212a21eca5d0c06) (w 0x98429e85b513da 0x110c00481c302ee 0x4c40f98a770fe2 0x10f44e8822f045a))) (q (q (w 0x1f41ff8a2514f2 0xff44ca8a6f05ee 0x243452e89f3061a 0xf341c2848f13b6) (w 0xf3630183f5079e 0x12a61ff896b1835 0x12a411781290799 0xff44ca8a6f00fa)) (q (w 0xe14247884907ea 0x2abc21e89d10c06 0x180c1fa8a5d07fa 0x86455743cd93b6) (w 0xfd41fe84c5079a 0x297430189db144a 0x2974169843d121a 0x71416043cd8c06)))) (q (q (q (w 0x156221ec1c104ce 0x1442254c5991452 0x1b1c2a584e50352 0x21fa0d4c9e111ce) (w 0xeac42483931206 0x29dc1e6890d0c06 0x27641c2848f10d6 0xeac26e84c70d82)) (q (w 0x2c1b3803107de 0x154024843f06ba 0x276c48683a511e2 0x29741e6860307da) (w 0x59431181b08d53 0x13242a785210dba 0x211427984f509ee 0xcd453b886b0d52))) (q (q (w 0xacc02a800b0092 0xd74018836705d6 0x29744ed843f11e2 0xe941d58385091e) (w 0xf3430183ed121a 0x243452f844485d7 0x23c400584f48d53 0x24341d28a5d13b6)) (q (w 0x1b061e6860307da 0x29744ed805511e1 0x180c1f6890d074a 0xffc4544723879a) (w 0x27443918a7710ff 0xf341d584c90d82 0xbac3548603121a 0x180c47c83fa85d7))))) (q (q (q (q (w 0x29741698a5d05d6 0x13f437246a98c06 0x1f442483930abe 0x27641fd899514de) (w 0xb144fe830113a2 0x276c1d2830d0566 0xe1424782eb14ba 0x180c48683cd0756)) (q (w 0x10f227ec6a914be 0x14540c086c9112e 0x9b413381650332 0x13f40f381f30fe2) (w 0x212418089d113b2 0x29e421f82f70756 0x29bc00489fd14be 0xacc16283fb132a))) (q (q (w 0x276c1e683a5061a 0xbac3018385091e 0xe1652e890d0d52 0x22ea21ecb2b1095) (w 0x180c52e82eb070a 0x2974476835c85d7 0x24341e682eb0876 0x10ec0048878870b)) (q (w 0xbac19982b3125a 0x243430183cd074a 0xbae52e838513b6 0x2b02199c05506c9) (w 0x14417543859572 0x19c421f8aaa879b 0xc4404f80f701a2 0x13f61758a1b14aa)))) (q (q (q (w 0x70c0e2816500c9 0x29cc5558a410382 0x3443f880af1086 0xf341758a551436) (w 0x180e49a829480cb 0x70c0e2816504ea 0x71458346a98382 0x1c8e319822a8d83)) (q (w 0x6fc0b28a691489 0x28fc469c1f30d82 0x1aa4476c1290282 0x1dcc03283ab147a) (w 0x2bc06880cd0fe2 0xbac1e68a1b14aa 0xf3452a84fd1552 0xf34554406585d6))) (q (q (w 0x1aa227ec2eb14aa 0x3343f887731556 0xe9427e80af01a2 0x295442180650566) (w 0x19617583cd1436 0xbc451e88ed0029 0xb341fe83fb0756 0x3343f88773013e)) (q (w 0x286c52a80af01a2 0x19603282eb079a 0x7cc36082591489 0x9bc0f38a7484b3) (w 0x2aa2178c26904da 0xf341758a5500ca 0x144c294894e80cb 0x2b541b182f7168a))))))) (q (q (q (q (q (q (w 0x8bc09481c10022 0x25ac4f58165108e 0x1924136826706e6 0x1f453a829303ce) (w 0x1943f880d101ee 0x6a27ec2eb079a 0x34407b84fd013a 0x13f617587f1079a)) (q (w 0x278c476c09f05d5 0xf3442184fd116e 0x210c4f144fd80ca 0xbac03283cd013e) (w 0x6c0e2896e9207 0x79c54f809d0382 0x34407b826700fa 0x13f41378903116e))) (q (q (w 0x1fc403283cd05d6 0x240e4b8829689fb 0x2fc2486c1fb07f5 0xb942248445078e) (w 0x2b5452b867085cb 0xbac04f8011001e 0x253e08d8182925b 0x92403283cd1259)) (q (w 0xf8451b497189fa 0x9660f984bb04b2 0x15c42b3821d040d 0x209412c884907c3) (w 0x10fc42384c51556 0x21143ed8ad50626 0x4a40a281410026 0x2bc06687730d52)))) (q (q (q (w 0xf34175897101ee 0x96627e824900ca 0x2b54353c6a706c5 0xd8c48583fa92e3) (w 0xb4c55f8ad51217 0xf3442182eb132b 0x24b412c88b700ca 0xf3403284fd0492)) (q (w 0x96613a8a1280cb 0x15c21e6c89f0b25 0x7cc42484fd8756 0x8742b849ad83ce) (w 0x15c210ec3ab0ace 0x27461d5821d040e 0x2aac1d588d31479 0x1fac05786a90252))) (q (q (w 0x3dc066876d01a2 0x1442458811013e 0x19424682eb1436 0x76c016892491a7) (w 0x1db40a086a893b3 0x34406680f10fd6 0x19424682eb015e 0x276e4698a3f1436)) (q (w 0x28fc4ed80511241 0x123440882eb11a6 0x8ea469c0650916 0x27407b49db8286) (w 0xbac469805713e7 0x145426f854e944b 0x25ac4f589e1045e 0xc04324864f1056))))) (q (q (q (q (w 0x20b439683911156 0xd9c0e2805f02ca 0x70c17b8313061a 0x2a1c56a83630382) (w 0x289404f8011001e 0x19424580f700fa 0x289646982eb00ae 0x81c2b88a7b105d)) (q (w 0x1f5c0b281830242 0x15c44174183905a 0x6fc36081e703e6 0xc4c21f84c50306) (w 0x1f5c56a882b05ee 0x1aa40a08013028a 0x19424589a50ede 0x289406880cd015e))) (q (q (w 0x60e17588d300ae 0xb4c55f843f15a9 0x2894068892d0306 0x60e17588d300ae) (w 0x1aa602b809f1329 0x60c41b848b1046 0xbac46980650912 0x7cc44984c080cb)) (q (w 0x13a40b6816b00d2 0x220c0d7822f0456 0xa5c32488b312d6 0xf141fd41838262) (w 0x60a360c2d3157e 0x21c12c4893839e 0x37c0b585c884b3 0x225c2eb829104ae)))) (q (q (q (w 0x292c35f81f103d2 0x9520f8c13109d2 0x7c425c89ad14d2 0xad416b8a890262) (w 0x1eac420880507fa 0x28fc52a80650f86 0x6c451d825291a7 0x1494601851c925b)) (q (w 0x26b616884f4932b 0x20c413a847b0edd 0x20b40b68a31145e 0x73c22484430626) (w 0xb5c0f88a88944b 0x27441fe84b9056a 0x28fc5358a3d0756 0xb941b041f184ea))) (q (q (w 0xb2c15942e586ca 0x28de0e881ae9453 0x28ee11e81e714c5 0x1f0e03281d10f85) (w 0x278a520c12d143d 0x25a617580ef12d2 0x1c9a522c4bb0ab1 0x24fc4b44a4b83a6)) (q (w 0x148249fc2eb01de 0x5940f149698a4e 0x23ae14d88ea83c7 0x1572087c0db021d) (w 0x188c0d74a59944e 0x297e0f9822a94bb 0x24fc17588ed01ed 0x135c5ff884e91db)))))) (q (q (q (q (q (w 0x242c597493f89aa 0x23c2361c2d10d86 0x6ba1e2c3c507da 0x133450f48f791ee) (w 0xb44279490b8542 0x2064246884294d3 0xbbc17483fa94df 0x28f41d588d294ef)) (q (w 0x192446f825503e6 0x1fc40578275052a 0x286c066877301a2 0x287a469c22705d6) (w 0x1f0c4694a7983d2 0x234e17588ed01ee 0x1ada53dc0ff0ea5 0xd3427485151506))) (q (q (w 0x28f40da84bb069e 0x286c0948aab0756 0x26520dac06515f6 0x2aac1d584c700ca) (w 0x286c3f88a3b028e 0x2be40b681b4869b 0x2aac544843f069a 0x234c51f8a3b028e)) (q (w 0x2bec3f888150ee6 0x33406880af00ca 0x23b450d82eb01ee 0x9d40e88602836b) (w 0x19457d8af902da 0xeac2638065132a 0x1fac51d81471556 0x2aac21f8a1b091a)))) (q (q (q (w 0x3443f580af1476 0x3340da848d0eda 0xbac4768a1b01ee 0x1940f88afa869b) (w 0x1db43d287ff102e 0x12343f580af019a 0xd3450d80d1036a 0x27c47682eb01ee)) (q (w 0x68c29f41b585d6 0x7c60058bd28347 0xd36006887f07f5 0x3cc544806515f6) (w 0x13d21a7c1b505d6 0x28d2301c00b001a 0xeac26446b783ce 0x234e006860307fa))) (q (q (w 0xff41fb82cb0709 0x13cc53b82b2870b 0x342dd88d315fe 0xd3c1c283a50016) (w 0x3cc0788a1b14de 0xfea079c2eb036a 0x73c492434f87fe 0x6d402980f2870b)) (q (w 0x1944af40f385d6 0x25a42a641b581e6 0x20b44f08a5711a7 0x28c44ec864f02ca) (w 0x6d40e980f3070a 0x238a1c2c37f0916 0x89403c48ed841e 0x28942da80e30792))))) (q (q (q (q (w 0x3e423d85270052 0x1dbc289805d019a 0x9bc13a8a830bbe 0x6c4517861b0c42) (w 0xbdc189882d02da 0x33423d84448053 0x2784469882c80bb 0x28bc327816502da)) (q (w 0x1743b782750d72 0x26941c288310052 0x3cc45b8a5505d6 0xdfc0da81d30916) (w 0x6c40f1822c8053 0xa5c32488b312d6 0x74c04e87d700f3 0x34407b807d036a))) (q (q (w 0xa407988b705d6 0x295417580530916 0xd9c2a6402981e6 0x14841b081e38a4e) (w 0x5b44f0882d14ae 0xa54517864f02ca 0x7440798a5504ea 0x295c1724385836a)) (q (w 0x34441483c994aa 0x177e07988b705d6 0x1f5a03cc1d100f1 0x1f403c861b813a) (w 0xe143f680d101ee 0x1cb402680fb0ede 0x22dc52a82eb0052 0xa624581b501e6)))) (q (q (q (w 0x25ba026c0d113e5 0x285403cc26703ce 0x3dc03e804d0fae 0x1f44b7404d81a2) (w 0x79c30d80d101ee 0x34407b804d04da 0xc424585df00ca 0x3cc45b82eb0052)) (q (w 0x14840f18b7c809b 0x5b441681e394ae 0x237c4f0825702ca 0x9d414a86490c9e) (w 0x295405780cd0ede 0x74402689a5116e 0x3cc17581b50916 0x3cc1e488b6870b))) (q (q (w 0x13dc278882a8793 0x153c09484b909be 0x27ac4f081af0a2a 0xa5c324864f1166) (w 0x20b40b6836706b2 0xa401883850792 0x74402689a51052 0x295417b81b50916)) (q (w 0x27c4415435981e6 0x1dbc07d872d1126 0xad440087a704ea 0x242a2efc9f30fae) (w 0x7403681e90a5a 0x94c28985150256 0x237c4f581af04ae 0x177c14a86491166)))))))) (q (q (q (q (q (q (q (w 0xd641b189f30fae 0x22dc52a82e505ee 0xf24416816d0f4e 0x20a40148031070a) (w 0x122c0e8804d134a 0xa607982eb036a 0x1040638059021d 0x404985db0bce)) (q (w 0x1f0c14b40018b82 0x15cc56640418052 0x227c28985270b6a 0x104324864d13d6) (w 0xbdc189884702da 0x3e423d805d0ea6 0x9d413b87731096 0x6d445b8a5505d6))) (q (q (w 0x9bc0798029104a 0x3cc4a28a548083 0x5ac0468a78809b 0x6bc117822b02ce) (w 0x164094894480b3 0x165c42284f70a0a 0x20140da8a551152 0x3cc41287ab1082)) (q (w 0x227c324896b1166 0x1043e182950c9a 0xc9c37340598052 0x164c2a5854f0b06) (w 0x16ec2cd804d09ee 0x211409481f303d2 0xf6c0c189a9045a 0x164201840b07b2)))) (q (q (q (w 0x1eac4208805036a 0x19244b580f3104a 0x193c4f0864d113e 0xa43e187db052a) (w 0x407b404d8082 0xc400e80af00da 0x3940d8825304ae 0x3cc45b842712ba)) (q (w 0x1343d58805036a 0x192446f88b305d6 0x10401487c3052a 0x5b40f188468003) (w 0x193c4f0800102ca 0x6d40798a55052a 0x602080290f86 0x1692020c09d0475))) (q (q (w 0x2a7c020404d9422 0x269417580d114aa 0x16607988b70002 0x3da02ec3c7075d) (w 0x34452a823300a6 0x23607988b705d6 0x28bc01883c90301 0x9b413781650332)) (q (w 0x19402c808d04ce 0xa43e18843036a 0x44d282eb01a2 0x295202cc0f3116e) (w 0x23607982eb00a6 0xbc2049c0d1142d 0x1f6c032809304ba 0xa442183c900b2))))) (q (q (q (q (w 0x34404680f700fa 0x22dc1758001134a 0x3dc03e807901e6 0x34402c87db011a) (w 0xa43e18001134a 0x607988b705d6 0x94a014c1311089 0x240a02cc1e904f2)) (q (w 0x1cbc57b81cf010e 0x251c00081030202 0x14c4f840658922 0x2362dc800080f3) (w 0x2bcc049c4b700f1 0x251c00080650262 0x2a6c000406595ca 0x1f6402080530026))) (q (q (w 0x1244572894700ca 0x20f42ba883e80cb 0x51c4a28ae4818f 0x165c27b88a915e6) (w 0x193444f8243081a 0x1cbc57b81cf052e 0x403281030202 0x2b92032c491128e)) (q (w 0x251c03289571466 0x1922079c9590922 0x96414981290c76 0x12ec41e410f84ea) (w 0xeb44f585150ae2 0x131414b82ad0c92 0x5f40e2883b0632 0x70c0e0816504c6)))) (q (q (q (w 0x2bc403c801315e6 0x2bdc07e8771021e 0xbdc1b180010202 0x3dc0578ae506c2) (w 0x2564248895701e6 0x43e4a3806515ea 0x60e0e182630479 0x35c07b83630026)) (q (w 0x3cc07b810f0fb2 0x2b9457a800101fa 0x12444a3806512ae 0x1034442406592b2) (w 0x425b806481e7 0x43e25d855a80cb 0x6d628f832f0a49 0x78e01c803f0e3d))) (q (q (w 0x78c3c580350e55 0x8ce4de801883c7 0x153a12cc3710e55 0xfc460427986ea) (w 0xbc6098898285d7 0x2a92014c0290fb5 0xdc41a9432f8622 0xe16592876086b3)) (q (w 0x6d428f81a304d1 0x9dc54285b68347 0xf6e2e486148793 0x2c0dd417182e2) (w 0x49c0bb848b837e 0x1e5409345df8f2a 0x13602685928bcf 0x18560a080970479)))))) (q (q (q (q (q (w 0x186e2b486f30d19 0x13d2310c8c50b29 0x130c277463b8986 0x1b9e10f82648d1b) (w 0x1f0e0ac81550375 0x19c2442c28b17c1 0x147a449c1c302f2 0x14407b48b78a6e)) (q (w 0x5dc53e8268918b 0x1b9e10b86e691a7 0x240e0ac81550371 0x251622884530efd) (w 0x1d424abc4150e7d 0xdfc4634751882a 0x256635984be918f 0xbfc1a8495d8b9a))) (q (q (w 0x2aac009890c92bf 0x112455c831692d3 0x25be04f88c4862f 0x15724c1c1410479) (w 0x118c41f49a593f2 0x207a4a2c9450ee2 0x15d443149a99522 0x1cf42ba873a93b3)) (q (w 0x284625d87e093e7 0x279a37bc17d0ded 0x14a43cc4945928a 0x28560a281c093cf) (w 0x4e414c4a178c06 0x2400781c09437 0x46c09085de944b 0x13e42a545df8342)))) (q (q (q (w 0xd42518c1d1145f 0x72a4c2c3e5130a 0x18342e241cb851a 0x12740008b189477) (w 0x2d545418510947b 0x295617f878e947f 0x110a52bc2ff086d 0x1b842714a6f819e)) (q (w 0x29de2948b788dc3 0x57c53cc2ef0a0d 0x2a1e0b68510950b 0x22d2544c4510f1d) (w 0x8ea549c2ef05ce 0x81c2838a9f82be 0x1abc5cf8bf90b0e 0x4c3ca8315055a))) (q (q (w 0xb3c16b8b670022 0xe22552c4c305aa 0x2534057825301c6 0x66c0cc8b551712) (w 0x81c3ce8a9f0bce 0x159c2c483d30b0a 0xc44159869f0752 0x445b38965154a)) (q (w 0x1e1c16b82cf0026 0x59416a84c30f2a 0x2c1415940e383ce 0xe2626187950622) (w 0x1e441bf84070e19 0x2e7c03085b90e3e 0xab419583310d5e 0x2d9c0ad8389062a))))) (q (q (q (q (w 0x180c00385e70f1a 0x98c0bd82d7059e 0x130c3ca80e30406 0xbdc16a878b056a) (w 0xacc18883ac81c7 0x15c437982d7059e 0x38e261879501c6 0x14fc5b3811b0a0d)) (q (w 0x147c1d485670b0a 0x38c0da82cf0566 0x6d418a84c30f2a 0x38e16a84c301c6) (w 0x2e7a198c61b046d 0x130c15983ad0a6a 0xf4e15688ca8713 0x2b43a0840d1761))) (q (q (w 0x159c0af83930796 0x10d41e985850a0e 0x13dc00380110712 0x124c16b878d16ce) (w 0xad426187950f1e 0x38c5b482d50f16 0x159c2c2853e8713 0x19521e5c2ad0752)) (q (w 0xf9433784030816 0x1b444d989790616 0x18438f83750a92 0x141c5cf815b0726) (w 0xc7419c83350a6a 0x180c00383cb0566 0x1e344b28b6709ee 0x14243c987890f2a)))) (q (q (q (w 0x149c16a878b056a 0x38c2928b69033a 0xb5c1c484270986 0x5140bf4007859e) (w 0x1712071c5690406 0x2042e342cf8c4a 0x8bc11581c9039a 0x1be43118b95035e)) (q (w 0x1e0c0bf82490b26 0x1e040a381450f0a 0x2060b281290f26 0x1bf404080ad0e81) (w 0x22d427b8551000a 0x3c1128573041a 0x48407182210f2a 0x16261800709ea))) (q (q (w 0x2062b486f30b19 0x1872071c6ab09e9 0x1c7c0e981af079a 0xbb4179860300c2) (w 0x38c2b485730a0e 0x66c0bc817b0f06 0x59400285e7032e 0x13d40ab812909ee)) (q (w 0x1600388b50986 0x10440e6c6e90b05 0x165c2c981c90b9a 0x2784376854b1256) (w 0x1d04115863512d6 0x1e4c3c0800f015a 0x2b63c284f50252 0x86c05681450f05))))))) (q (q (q (q (q (q (w 0x15a40f38201042e 0x179c179820d0b0e 0x166c29b85070dfa 0x55c27b85510f2a) (w 0x149c00388b509ea 0x2b626180050a3e 0x4840a185df040d 0x130c00380e28393)) (q (w 0x1b745ca822a81c7 0x18438f81d30a96 0x38c10287850c06 0x15a40f381c90f06) (w 0xaa417682f30b1a 0x55c09484f70a0e 0x149c00388b509ea 0x14fc0d281a10242))) (q (q (w 0x1428f80ad036a 0xc4c1b040058986 0xe2c0278360800f 0x12ec4748b7080c3) (w 0x38e2068748815b 0x141a0d2c40d0e8d 0x10343a941c985da 0x10543a7421b880e)) (q (w 0x10543a04225904a 0x89610d82248617 0x169219ac2ff10c9 0x102442443399276) (w 0x82c11a43898eba 0x59401881b88797 0x56c0ab81c08373 0x14d620f865087a7)))) (q (q (q (w 0x2e32032c3d500c9 0x12441e84537892a 0x1626051898287a3 0x2c6a1cdc4930735) (w 0x126c25045df892a 0x189624986968943 0x2dd231ac49511c1 0x123c45846518932)) (q (w 0x1aae08b890a8d2f 0x1aea470c9dd173d 0x124c38b46bb853e 0x5c608981708e2f) (w 0x19b22f9c49b0be5 0x1244345466d89a2 0xae267802a8d17 0x2902461c4d11185))) (q (q (w 0x125c4c248e98222 0x24ee2468b4a9217 0xd62212c4910849 0x12345b54359891a) (w 0x1b3e24986ce8923 0x14f24b8c05712e1 0x1774021419d833a 0x2459349798b86)) (q (w 0x26160a08bd29307 0x110a520c31300c1 0x12ec2724a9f8896 0x14b429588e2954b) (w 0xc409481c09553 0xabc26c8ad8955f 0xaf44304ac189aa 0x2411d4ac39042))))) (q (q (q (q (w 0x13bc5a88506959b 0x2bce27c886095e3 0x147a57ac04f06c5 0x5040204af782fe) (w 0x1cc41ba881495f3 0x147c0da853e95f7 0x2c1e27c885e95ff 0x20c2585c4f910b9)) (q (w 0x145258cc82f0aea 0x15cc2b64b1b85fe 0x2c9e102861a8adb 0x216a599c3990ab1) (w 0x2d1642b8b418aea 0x13540934b4b824e 0x2dbe0ff812696d7 0x2dd639d8375103d))) (q (q (w 0x19125bcc18b0c1d 0x6943eb45fd8bfa 0x191602a8c00834b 0x159a5c6c17d0915) (w 0x2c42e54b9f8756 0x33c22240b18166 0x4f45b782368167 0x307c3304ba7801e)) (q (w 0x2ec60bb81ba975f 0xfdc1fe82e71559 0x2f5e0678760955b 0x1d02566c00b1599) (w 0x68428f4bf18136 0x74c38f4c0195fe 0x302617b84489807 0x2a7a608c1430469)))) (q (q (q (w 0x4fc5b74a9f8726 0x291a609c2370476 0x15fc08c4b5f96be 0x1e6c0028798982f) (w 0x1a441a285489833 0x1bfc383888313c2 0x1c1e2ba84f90b4a 0x156a60dc1f30459)) (q (w 0x1f0c5b543398672 0x7cc19c4c1d8dce 0x44609433984ee 0x4fc27784f502be) (w 0x22c433d83569847 0xa140ed8652984b 0x30b640c81268ca7 0x1dc2445c88b09c9))) (q (q (w 0x12ec41c4c2f816a 0x205417f88329863 0x30be0628c2e9867 0x1d3e04780830e9d) (w 0x30d605d80c50ec1 0x30de24984950f15 0x1fb261cc0b70ed1 0x30ee3a48787010a)) (q (w 0x1d3c3a380850fad 0x30f642781268e9f 0x20c01a8131126d 0x1d2439387f70f0e) (w 0x310617b8512987f 0x110a621ca5d0b6d 0x31161d58ab9155a 0xba617482ef10d1)))))) (q (q (q (q (q (w 0xd24174832d10f5 0x8ba174c3ab0886 0x299c51842ef811e 0x1c441484c4783a2) (w 0x13942b989228e23 0x18cc2e885930456 0x5ec45b4923913e 0x173429885a4916f)) (q (w 0x13042b486b30ae6 0x8c0b94c498972 0x2492625c25304aa 0x14a454349439286) (w 0x2b1e0908ac6950f 0x6bc08d812915e1 0x702626c16502fe 0x44674c4f8272))) (q (q (w 0x2e8e30d8ba298a3 0x149c285851d1059 0x2e8a629c2f70972 0x15fc5fe4ba3840a) (w 0x116c32e4bfd8aea 0x23ee13f88fa98ab 0x15f416f852f17ed 0x164c2a7854b0aea)) (q (w 0x1934327889f13c2 0x209c4008bf78522 0x165c450829098af 0x152c2988bfc9143) (w 0x193c44f89e10b32 0x228262cc4f90c9a 0x122a62bc4f918ae 0x1fb462dc17d1802)))) (q (q (q (w 0x315c62ec59b04ee 0x25fa62bc82d0972 0x315c41885b90002 0x10cc1cb84c098bf) (w 0x208c3008655089a 0x21b418986cb0d9a 0x314c0ca88110a3a 0xdec1bb83710a4e)) (q (w 0x278434d854f0a96 0x209c4008b711162 0x2094000882d0972 0x317c365c8310b72) (w 0x3162366c4f918ae 0x5940d7812d17ee 0x16e429388310a3e 0x233c4f080011462))) (q (q (w 0x2004324864f1166 0x20b425c87a7104e 0xa5436687bf09f2 0x28c42cf859290db) (w 0x1934327889f13c2 0x1b2c629c29709f2 0x1b343df84f910da 0x21b65fb88a08d9b)) (q (w 0x1e9c4138bfd1145 0x16e400085d89143 0x2592450c8a11062 0x12925fbc947066e) (w 0x104c33083770326 0x13e44504c57881e 0x228636681d903aa 0x164c62b82130b99))))) (q (q (q (q (w 0x278449e889f0b2e 0x20945b888b112aa 0x317441885b90002 0x1e9c41388011142) (w 0x75427c882d0972 0x1b340e887bf03b2 0x103c209865c8d9b 0x15cc59e8b189143)) (q (w 0x299e533854a98af 0x29860248a6106c5 0x298462cc10312c9 0x4243b74a618bb2) (w 0x29861b38a61050a 0x8ac62fc1290531 0x2f7c3f68c570fae 0x164c2b9856903ce))) (q (q (w 0x1b5444b8b95113e 0x13e453085490dba 0x144a530c8310a52 0x27ac17b81bf02ca) (w 0x1b44630c061009e 0x14a453b854912ca 0x76c530872c98c7 0x14a427c8a67038a)) (q (w 0x1efa530c5bb1062 0x20bc25c8a61188e 0x1b3441885290976 0xd840b28c4098cb) (w 0x1c52620c04f037e 0x3194633c5b90002 0x31ae60f86e898d3 0x164c20782130b06)))) (q (q (q (w 0x2282636c2930b2e 0x27842a488d90a56 0x31b463448a196e2 0x16dc4aa8897113e) (w 0x1b3425d87a7104e 0x2094000859b09f2 0x5d2366cc650b72 0x116c3304c65803e)) (q (w 0xd9c6204c6988be 0x15cc6154c6f9022 0x61c0b28afe98e3 0x8f20c3cc4b04a6) (w 0x1f5c0a18c73813a 0x12e42a881f317ee 0x79c2cd86cd1056 0x8345a18c4898eb))) (q (q (w 0x20bc2b480810ae6 0x61c0f388cf18ea 0x193446f898f113e 0x69c49286490c96) (w 0x166c25c87a7104e 0x12f43598617105a 0x2063f682770d9a 0x19720c3cc4d0a3d)) (q (w 0x15342be8503064a 0x149c2d285a90a96 0x22cc4c789e1030e 0x2494324864b0c9e) (w 0x1fb413b80810f7e 0x20ac25c88271002 0x1b3425e86b1105a 0x4a451084ee8103))))))))) (q (q (q (q (q (q (q (q (w 0x12e428f8165035e 0x192445986cd1056 0x16920c3c64d113e 0x61c293892b11f6) (w 0x12f435987a7104e 0x20462d87bf0d9a 0x263c25c882d0b36 0x61e32789e10c96)) (q (w 0x13bc14184f710d9 0x8ac095812917fa 0x315c2b487d703ce 0x209c40085731632) (w 0x1efc366882b0f4e 0x20b42cd808118b6 0x25ac0c3886d8972 0x31940d941878c92))) (q (q (w 0x21b42c9492b835e 0x24ac30e889f0c66 0x5242828af10252 0xa4413f82830b9a) (w 0x92462d87bf030e 0x12e43d388270102 0x185c416859b1056 0x20636684bd0d66)) (q (w 0x31520c3c4131691 0x48457f461d88be 0x79c129820702ca 0x2ee4494486d8ad2) (w 0x7540ec8c1f17fa 0x12f435987a7104e 0x192c4c780810d9a 0x1efa495c64d113e)))) (q (q (q (w 0x2045a4cc5b03a2 0x1fb425c859b105a 0x1fb2495cbdf1256 0x166c25c892b1692) (w 0x2fba040c081105a 0xb8419283c10aea 0x173c54a85a50a96 0x1b3441388010a52)) (q (w 0x193c4f0864b131e 0x15fc4ae42e18102 0x7540ec85a50aea 0x1e9c41382e10a52) (w 0x204325898f0d9a 0x14a45dd854a85c3 0x5145de492b8972 0xef4281866092bb))) (q (q (w 0x144c2ca85930642 0x12fc0b2869d0aea 0x307c3df86b30916 0x14a449581c503a2) (w 0x227c4f082e104fe 0x193432789eb131e 0x209c40086490c96 0x204366882b0f4e)) (q (w 0x2bc44a781ba8103 0x2bc408d8c2285c3 0x204149492b8286 0x2d2651289da929f) (w 0x2ee62488c6f0949 0x1cb2040c081052d 0x166c2dd81db0212 0x253c04082850ede))))) (q (q (q (q (w 0x56c0af8b488103 0x253e49c814315e2 0x2d26366882b0972 0x20c45f7c5b918a1) (w 0x1924611c08117fb 0x4d41154c49852e 0xa4c324896b189b 0x76460f827103d2)) (q (w 0x12f4359860b1892 0x69c36687a7104e 0x25620f4cb490fae 0x9c40948c1f14be) (w 0x19240e2829305c2 0x255446787150c66 0x2d243eb81e90a12 0x20ac25c87a7104e))) (q (q (w 0x20c42dc80010d9a 0xf8a0f4c7ed0102 0x7a43df81d11846 0x173428286ca85c3) (w 0x1acc170827304e2 0x1b343d38827097a 0x7a43df81d10fda 0xb5440842e18102)) (q (w 0x13bc27b854f06e2 0x188c0d7812909ea 0x5b446785b70da2 0x7a43df81d105c2) (w 0x1b3441584b90fda 0x20c42dc88250002 0x2e343df41e98102 0x20b462481c503a2)))) (q (q (q (w 0x181409a42e183d2 0x1714305c22b026b 0x164c10985530d97 0x7640e881d518da) (w 0x103c476822a8aa7 0x144c46c81290642 0x150c2a384ef1772 0x1b1c2a984f70a06)) (q (w 0x20042db8b71172a 0xb8400087a7104e 0x1a843eb81d903aa 0xa4c24581650dda) (w 0x20ac4958c230c92 0x1cb441484b90d9a 0x7142dc882503b6 0x31240e887bf03d2))) (q (q (w 0x2bc2040c0811062 0x13d20f4c4ef07a6 0x13bc578815f1722 0x154e207865c85c3) (w 0x2fda366c0270c1d 0x8f411a809d0c36 0x94c27281e70252 0x20446f8883119e)) (q (w 0x2fac11ac51f02ca 0x31744a7882b09f2 0x186e2cd8c5b0fda 0x13e430d852714cd) (w 0x208a30dc94f1056 0x10c417b844b0882 0x2914595869d0726 0x23fc4f589f9131e)))))) (q (q (q (q (q (w 0x20bc58c86d10da6 0x20b42948a610a96 0x13e4040859b0c36 0x20c2218c94f1056) (w 0x10c6218861b98ce 0x1fb42b9886d1631 0x147c0b280588da7 0x141429383bd0cda)) (q (w 0x16942d385950a06 0x263c44f86d30b26 0x1924325864d11be 0x316c62e87ed0522) (w 0x166c3eb87a71002 0x5a42be867680b3 0x2e742d289290a96 0x27ac4c789e10a22))) (q (q (w 0x250c324864b0c9e 0x5a62948277124a 0x15f41a08503151d 0x152c013842b0642) (w 0x144454a85a50b9e 0x233c4c789e11656 0x1924325864f13d6 0x251a1a0c5290522)) (q (w 0x59413480cb019e 0x19de4f588cf0a22 0x14a459586cd0a21 0x20ac0a284ee8d9b) (w 0x1b442a584f709f2 0x9bc142876f0cee 0x14a40b487ed0682 0x209c4008059105a)))) (q (q (q (w 0x10c430d80810f4e 0x165c16e88c280b3 0x13e4348812d0b26 0x193444f82e11056) (w 0x2043d388010522 0x147c0b281af0252 0x10c644188b30a4e 0x20ac170c14705c1)) (q (w 0x1efc32789e11462 0xf8c3df8431052a 0xb84629882a87c7 0xb8602c83e30f7e) (w 0x165c2a782df1185 0x20ac5b384f70b26 0x5940d781310256 0x1e9c40085270a3e))) (q (q (w 0x193444f87d70f7e 0x20aa095c64f13c2 0x4ac518854b1776 0x4ae3df864f13c2) (w 0x259423880cf15d1 0x3f446783e3928e 0x249414287ed0ede 0x4ae459812b0522)) (q (w 0x10c62c9859f0a95 0x13dc27c8b671055 0x1b4437682910862 0xb842dd812b0c92) (w 0x4ae2cd8059105a 0x9bc14286770edd 0x10c632485ec85c3 0x9bc142876f0cee))))) (q (q (q (q (w 0x20040b483410fda 0x1efc04087a7104e 0x2ff4095852900b2 0x16602c87bf0862) (w 0x20ac27c813109c9 0x10c602a89148257 0x13c4df851b06c1 0x186e1b3837f0e5a)) (q (w 0x16942c983b90055 0x263c44f8a470cef 0x7bc148864b0c9a 0x20bc58c85590ab6) (w 0x2043d388010986 0x251a436c83104ee 0xd1440886a31612 0x11fc476c2b506ce))) (q (q (w 0x21b441584f90d22 0x27e44418081119e 0x79c594447f9062 0x156c4b28ae50726) (w 0x20bc58c84310ab2 0x21b604084c30286 0x10c448a80f512c9 0x13941b9812915c6)) (q (w 0x20ac26384f9040a 0x220c04088cf10da 0x2fbc23f87ed13f2 0x283207ac7bf105a) (w 0x153a1b9c82f1632 0x20ac27c869111da 0x193c4f083730986 0x16404088cf124a)))) (q (q (q (w 0x20c43eb89f91106 0x11fe02780068863 0x263c44f86770b4d 0x9bc148864b0c9a) (w 0x156c0f381eb04ca 0x20044178b190ab2 0x19de41880810f4e 0xa143b780fd07c5)) (q (w 0x1b7444b829107c7 0x13e434888ed0a9e 0x233c33b84c31056 0x5f44fc88830102) (w 0x10c43f6883118a2 0x3d45f787d700b2 0x3d641680590f7e 0x153c408836f0549))) (q (q (w 0xe7c01588fd0d06 0x112c21483b91046 0x27842d285a70a5e 0x2004325864f131e) (w 0xa961c987a7104e 0x156c03881ef124a 0x2044178b190ab2 0x20c413b88cf13f2)) (q (w 0x16441de85a68863 0xb6c1a288c311d6 0x2784518854f0a5e 0x1934327898f113e) (w 0x1e9c41388010c96 0x4b4492834589f2 0x20ac27c869109ca 0x20413b84310986))))))) (q (q (q (q (q (q (w 0x10c646788311106 0x10a621483b91519 0x291c13f82cf03f1 0x140c29785310852) (w 0x1c42a7854d1686 0x193444f864b131e 0x10a20fcc64f13c2 0x140c2a085a3064a)) (q (w 0x263c44f81f90b26 0x7e6038864b0c9a 0xa42167c3e30001 0x2c642ac855b03f2) (w 0x1e9c4138801105e 0x1fb416782270102 0xd1414841f99062 0x13e434884e5025a))) (q (q (w 0xb3c0fc84c31056 0x20446784310fda 0x7e641889f91106 0x7ac16782a50521) (w 0x15642ad87ed00e2 0x2044178b1906e6 0x130c09540719062 0x220c04088cf00e2)) (q (w 0x1640fc87d713f2 0x16641680f517de 0x1c61b8861b1021 0x5a41a082e10fd9) (w 0x2043d388271002 0x27c202cc0590a52 0x1645fe40f58092 0x2e343f640599236)))) (q (q (q (w 0x27e42a188f48257 0x2043eb83730672 0x5a658c882f1062 0x164c29382350dd9) (w 0x13e40fcc831009a 0x2c640b4894f1056 0x9dc02c81d10f7e 0x79c30542359062)) (q (w 0x15cc2bf85690b8a 0xa9644f86330b26 0x209c152864d0525 0x20c43f682770f4e) (w 0x1c8a167c7d709ba 0x1b4c2b4863f03ce 0x20c43f682770ae6 0x27fc2d242e18fae))) (q (q (w 0x13bc09482e10673 0x253c16784f70a86 0x7443df81d903aa 0x8d4418827700b2) (w 0x4cc27242cf8fda 0x312c32088e70683 0x17140f386130c0a 0x15cc2bf85690bf6)) (q (w 0x13e41a0434589f2 0x89c1a281f88683 0x75404087a7104e 0x9dc02c81d103b2) (w 0x13e441682351062 0x228c62f82e083f3 0xb3c41584f903f2 0x7443df81c5046a))))) (q (q (q (q (w 0x20b402c81db0e5a 0x7e641887ed04ee 0x2f7a11ac1430531 0xd0435f82cf912e) (w 0x7440ec85c50c0a 0x1e9c040805903aa 0x15fc45142e1904e 0x20ac27c827705c2)) (q (w 0x1efc0e28227046a 0x1640ed872d03a2 0x152211ac8310fda 0x230c5e18661064a) (w 0x15fc2be82dd183e 0x227c34885930b2e 0x27844738897131e 0x2dc42db8b5512aa))) (q (q (w 0xb8627c827703b2 0x23b416e88c30a91 0x227c4f0869114b6 0x1924326864f1106) (w 0x13e404087a71002 0x4a43db8810868b 0x20434884e50572 0x12c4b2437389f2)) (q (w 0x7641a2829287c7 0xb8413b81d10f7e 0x20b40b484c31056 0x20c43f6823503f2) (w 0x209c3d3808100b2 0xb3c37c42e19002 0x20ac27c82e10b26 0x7e411a81690986)))) (q (q (q (w 0x20c441680590fda 0x7443df81c5171a 0x17120fcc82d00b2 0x297c1388135826a) (w 0x16dc44b8b950526 0x15a42b08810846b 0x8ac33081e71706 0x268415a8129081e)) (q (w 0x307c27684ef11b2 0x9c427b85470a06 0x250444f829318da 0x2dc44aa8897172a) (w 0x20bc2cd88010b6e 0x13744a787d7046a 0x16e400087bf104a 0x7540e881d903f2))) (q (q (w 0xb3e41387a700b2 0x103c170c3291191 0xdc45a3849111b2 0x4a40e0804f1022) (w 0x1b4447384e506e6 0x20044678b710d42 0x7540e28081104e 0x42cd81db0e5a)) (q (w 0x1efc0fc85b9104a 0xd1627c805903a2 0x2dc44738c5f09c9 0x76c39681c50102) (w 0x13e402c81d10f7e 0xd161a2882a8853 0xc841ac42cf859e 0x103c20988110cc2)))))) (q (q (q (q (q (w 0x23644d08031009e 0x50c0388c1f0382 0x8d414987d704e2 0x7143d388271002) (w 0x76c39681d903aa 0x137402c81d10f7e 0x2dc44a085b7112e 0xafa038c4c3105e)) (q (w 0x1c41a2443186e2 0x16e40008825059e 0x714095882d03f2 0x20b402c81d10f7e) (w 0x4ae30181c080e3 0x1c1c37f8c611021 0x20bc58c88ff0b4a 0x14a413b85bb14c2))) (q (q (w 0x1efc0e280810b36 0x1640ed872d03a2 0x22820fcc07109f2 0xd0430486590862) (w 0x2dc4473869106e6 0x20c42dc8001104a 0x204413880103f2 0x76c39681d9038a)) (q (w 0x20ac27c822700e2 0x1640e887bf129e 0x136294804c859f 0x13413f89f70d99) (w 0x1e9c413859b18ae 0x7640e881d50102 0x4214404d8fda 0xb3c02688310b72)))) (q (q (q (w 0x1efc4a7882b09f2 0x136038805903a2 0x1694281832110f9 0xa9459585a91252) (w 0x2d544aa86c7131e 0xa9613b852916e2 0x2242167c04f07c5 0xa9416781bf02ca)) (q (w 0x166c294827702d2 0x2043d388271002 0x1efc0ec81d5038a 0x1640ed872d03a2) (w 0x5a6038804d0fae 0x31b412585430a21 0x227c11a82930456 0x255444b8b950d8e))) (q (q (w 0x441285b716e2 0x4a40b488310b72 0x1e9c413882b0256 0x7640ea81c50102) (w 0x1f5c02c81d10f7e 0x2282026c071009a 0x307c08c866106ee 0x164c138812b8aee)) (q (w 0x227c149837318da 0x2dc44aa889711ce 0x16e400088250b6e 0x13427c81f91062) (w 0x7143d388271002 0x7443df81d903aa 0x1c402c81db0e5a 0x9fc2bf85a4809b))))) (q (q (q (q (w 0x2d54363898f0d9a 0x285a0b4c52916e2 0x1640e887bf038a 0x5942df86ec83f3) (w 0xb3c58c81bf0b26 0x166c294816914c2 0x71404087a7104e 0x7443df81d903aa)) (q (w 0x1c402c81db0e5a 0x7e441584f9009a 0x164c2bc812a809b 0x239c44f837318da) (w 0x16dc5b88955112e 0x7143d388271002 0x76c39681d903aa 0x7e441584f900e2))) (q (q (w 0x20c42dc88250002 0x1640e887bf009a 0x140c1b78c62809b 0x6fc33088110096) (w 0x59460f83c100c2 0x16a42d282f70642 0x263c59585111252 0x20045b88b550d8e)) (q (w 0x71404087a7104e 0x76c39681d10f7e 0x9dc038852900b2 0x3162095c59b0b76) (w 0xb3c0e084eb123e 0x166c2dd812b03f3 0x1cb40e887bf038a 0x134262805903b6)))) (q (q (q (w 0x154a095c0710a12 0x4645dc88d9173a 0x9c42a185470a06 0x209c400829318da) (w 0x7540e280810f4e 0x15440ed872d03b2 0x2094284804d0992 0x225c02c81d10f7e)) (q (w 0x227c5b886c70b6e 0x4458893d12aa 0x1c409588310b72 0x5a40fc85ba8257) (w 0x2043d388270b36 0x1efc0ec81d5038a 0x1640ed872d03a2 0x1c4284804d098a))) (q (q (w 0x1e7c245412b8256 0x1e9c4138c6d0a86 0x13242a881c50102 0x1efc4128509009a) (w 0x16dc44b805903a2 0x255444f8b710d8e 0x20c42dc800100e2 0x1b1c288404d8256)) (q (w 0x1c602a867080b3 0x20602a81410381 0x28fa060c0c10b79 0x123c2ec412b8a52) (w 0x2594189894682d3 0x8d60ed827883f3 0x9e62b886f30759 0x1bea152c0310381)))))))) (q (q (q (q (q (q (w 0x5940de42cf8706 0x2f605e80c0837b 0x2eba060c5731441 0x114c4f2434186ee) (w 0x1de1e18076868b 0x16f21b9c1f30c79 0x196c1cf43c38112 0x12f42bc855a873f)) (q (w 0x17221f1c6b10232 0x1d3c3c644298076 0x17341df81cc8863 0x65c0d08520839b) (w 0x94e0b6825289d7 0x2a62298c4bb0abd 0x25f42f6454182be 0x16fe1008b768aa7))) (q (q (w 0x164c2cb83bf0b05 0x2d5454185148b07 0xfc31a45fb8976 0x7f631481fc8c17) (w 0x3262e185e50191 0xfaa2f2c0550381 0x62309c29b053e 0xc409481ad0382)) (q (w 0x1b40fe461b838a 0x15450a41fd822a 0x75e0eb82968c53 0x18f6047897b0cbd) (w 0x83c143c5fd050d 0x14e629c85208bfb 0x14e231fc03d0191 0x1540e1417b82f6)))) (q (q (q (w 0x9661bf82588c83 0x91232cc0b71149 0x6fa33bc8cf0c92 0x21c3a0468383ba) (w 0x70235fc3d50e9e 0x25fa366c1df026e 0x114c32c46d383a2 0x1bee4ee88568cb3)) (q (w 0x2e2a0c0c18104c9 0x2a243ce47078a32 0x1e7e41a84688e47 0x1176230845d0cc1) (w 0xf2a230c27d0525 0x6ac31a413f827e 0x22c4570868f0baa 0x16420d5c0c504ee))) (q (q (w 0x1ce21e5c4d3099e 0x23c3ec47a785fe 0x2fc50e47b79046 0x26dc18f84368f7f) (w 0x21b62278b551342 0x31a243ec1d114b9 0x3143e8489191f6 0x228e20385969143)) (q (w 0x238a452c5291039 0x232641a87a91006 0x238e43284511075 0x2d1a476c4c315b1) (w 0x111a47ac2b517d2 0x114c1cd44478726 0x30c18284388737 0x65e0cb8126860b))))) (q (q (q (q (w 0xe6e3fc839b0ed1 0x17ce17f80b70be5 0x1e72492c8f30fed 0xfe2494c7fd0c6a) (w 0xfc3c3492b87fe 0x149c30c49438fd6 0x10543a6461982ca 0x25f639a812692b3)) (q (w 0x1d224f2c4150ebd 0xdc44ac49f7882a 0x235e46b84a3094a 0x16a24ffc8a51041) (w 0x2652506c821114a 0x245714a158626 0x28fe10c88e0942f 0x20fa494c929107d))) (q (q (w 0xfea523c7fd018a 0x2976168893f0dfa 0x2bc2530c1c906c5 0x137452e4a67801e) (w 0x2a260098bd294bb 0x47409f4a8d87f6 0x2a3e26b84ec827f 0x23c254cc2d107f5)) (q (w 0x13145934ae985a2 0x14a45174b29977e 0x27625a1c73d0e72 0x1b6c3b849d98a52) (w 0x14a45b04b49965a 0x2e2e231869c96cf 0x1025c8c37f0e39 0x15942784041828e)))) (q (q (q (w 0xba626b82e89773 0x257a35fc2270d7d 0x12241a2495f8926 0x123e2478b2c868b) (w 0x61a182c4950609 0x44c3074187891a 0x183e0898b78891b 0x1e7a170c4d105c1)) (q (w 0x45456d479f9006 0x1226244865895b7 0x3092175c49b05d5 0x126c2fa46598926) (w 0x295e2498a568beb 0x2de640d89a90b31 0xebc1e382ad1639 0x3444b44b1d862e))) (q (q (w 0x3448649698142 0x14a4423490d9306 0x184e30988009777 0x229e51788a70b31) (w 0x12a24d3c137134d 0x50c57844a98976 0x1fb420387f09787 0xdf61be865c97d3)) (q (w 0x20c642584071061 0x152c5f5c3cd0da9 0x1f2c27c85290aea 0x2fbe3e787c90f9a) (w 0x2d2c2c984f91879 0x2ff625d886497ef 0x1dca1bcc37906f9 0x2af45cd437d92ae)))))) (q (q (q (q (w 0x299a611c3ab16ca 0x2ffc4d68a5d02ae 0x2a145dc823c82af 0x299e22c881294bb) (w 0x183a5dcc0750429 0x1444013820f0296 0x27b42d2855b09ca 0x2fbc3e585290976)) (q (w 0x27ac44184f90f8a 0x1bbc4c786ed13f2 0x1f342ba87c90b32 0x183e0bb8126804f) (w 0x1bbe16284810565 0x9e23e2c3710f15 0x23dc14a47cb840a 0x2fbe635858291ef))) (q (q (w 0x1a52612c47b0885 0x1ac35d4c498c92 0x45408b855e9897 0x14c61cc853098a3) (w 0x2c6a629c1050e5d 0x298c3f54c558976 0x79c531c4970eda 0xea44b04c57809a)) (q (w 0x3176081800098b3 0x406b80fd01b1 0x237c0f3825281af 0xa540948649047a) (w 0x20b206cc16d11ee 0x27d2129c7990932 0x204a47bca870a52 0x27d661b878f0936)))) (q (q (q (w 0x206c07981010e99 0x4026849703b6 0x132543cc5d15da 0x315c11e4a6394c6) (w 0x2bc0668a87028e 0x305c4104a87813a 0x59c0a485b90b92 0x24b412380230172)) (q (w 0x8040e7896d14c6 0x2bbc206827503ce 0x1d343b6823d17a6 0xc4566800b00a2) (w 0x2a1c07b810101fa 0x205c3ff87eb0f4a 0x274000804d092e 0x2fd205ccc5d15da))) (q (w 0x22cc0d88165051e 0x2bbc12281cf0c92 0x2b340288a0f158e 0x3dc08080fd0062) (w 0x27400080b901a2 0x5ccc5d15da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835103),(2,1094503917570736158),(3,1058466322915647630),(12,11677712430),(13,12215115830),(19,5111766453829881804312532159512622),(20,8486511180284925698087),(21,37782953726089375183700002),(22,1445724207043969072),(32,127005942538399),(34,15089733922307694649371),(38,1753174),(44,1914089222441812010),(46,133055739773139),(48,1013423729169260689),(50,14630510679),(56,1053956124741853350),(59,10183021592041931055122),(60,127007553347743),(61,70730204169238078947467406),(64,113811735838895),(70,2072671),(73,127008694198431),(74,114363102470286),(85,14942272563556993196059),(86,4243233078744483151910),(88,15089733908563597959195),(89,990912328102273181),(92,8080637787867020779615),(94,14351864159359312584731),(96,25234940137),(99,1135040161635016794),(100,222849156487367541195838472202),(107,119859250946143),(108,55313890752509547045584943),(111,14905419600110645796898),(113,837753099548024890),(121,56630687694873),(122,127007553347729),(135,13651113095330943262770),(140,14905419600110310195234),(149,563008783870836778),(153,1324087980348211239),(154,252569993078376515249381892130),(159,8929264565456276480169),(168,15532626910815719833608),(171,127008761372879),(180,6510051359),(184,19949416053143706691321866),(185,10994736874783114616842),(186,10994736881380184383498),(189,1058458625931436205),(192,8633923006042299809964),(193,56524034363536096271450254),(195,193520556695625),(201,61147003087371404818831084904031780930),(203,1026919682966642856),(206,130307833036971),(209,9298217483319410770074),(210,963870386016690230),(212,128452353312716612721983535),(213,4612109406824099602463),(218,129207784546474),(220,792729752825061391),(222,792729752825872427),(227,102816485294234),(228,15638077608),(229,1139531114798727325),(230,2515308503280075520234416035397666),(235,21475172369),(240,11879694480),(241,927828394320977935),(244,1040455770481934478),(248,1089973376687194255),(252,1058463573800632415),(253,133055538471123),(254,34456821090472030252523530),(260,134706416238771),(266,15385107008019447037972),(268,133605831155925),(269,123155503587415),(270,1094498968963571893),(273,138554908508349),(274,123159664853081),(281,113261375897646),(282,202317119479825),(289,12416630936),(296,7505387856700126030729720984199195),(297,1053959971152937055),(300,113259362132049),(316,1094498968896454834),(323,2515266397298923014271456770277404),(332,96768768655505),(338,96768768655375),(347,1094498417932353582),(351,1468220762757857351),(352,21476384816),(353,1468229559387750471),(359,123709756661965),(368,307042076882487431396084695084),(370,8412701699742960402574),(372,1094502817254269082),(373,43433863667734),(375,1396163716931960863),(376,3800452647788931833870),(378,118211460325521),(380,247615514018881117783834509330),(382,2941275),(384,127007620407462),(386,12765628834200420605963),(387,12175256455500821782538),(388,12175328513094859710474),(389,711652310518538270),(395,1053962723422486682),(406,1026942225639629000),(407,1058469622188712090),(408,9298253512116161364118),(409,113813011087535),(410,9298212923638247186507),(411,76171255918323485374070991),(412,68727262249020),(416,2028481146123219314910669719347234),(418,12765583798204147130397),(420,1094495120404332698),(422,968356392854151215),(423,118210788769881),(428,1504255607157899278),(441,4243174508307478405146),(444,14942313105852398583825),(446,1008892088639234076),(450,1441238752647159838),(452,8929233021562488823895),(458,1693479915943034934),(461,7018293135022669957784852675117087),(463,14942268070955837972498),(464,12470512451469814947858),(465,12470512453668838203410),(477,1058449279075868826),(481,117570471175457090184601610),(482,8412692696942356586638),(484,563001634427650090),(485,25233760344),(486,28253782120),(488,12618090910408166268950),(489,128104850071694),(493,1346612574749343754),(496,1094498968359354550),(497,67133518563449852033142546417290903586),(529,1026940026482163865),(530,12618090910408166268998),(532,122406174417886809864421391),(534,206715165843509),(536,7896026205551489368087),(538,1094503917571219669),(542,109417084843002236905455690),(547,990912328102002771),(558,123314123386407213708361757),(560,21475270685),(564,2515266406971510306941989988876316),(570,1026942225773822109),(574,1139536065151606984),(575,8670956117324985655441),(576,1139531116141191322),(580,3579078226246335963158),(581,11812593834),(582,247605539200129040543652315146),(583,10551974491763392094230),(584,193520556802127),(592,1288072926217846801),(596,4280162597888548601938),(606,194620672491619),(607,194621209362531),(608,194621209395299),(610,15705358563),(611,16242229475),(612,16242262243),(629,129206173704365),(637,1657384043413250121),(638,1094498968963571890),(643,15638003880),(664,111829881547431942942285874),(665,4280113052794485407824),(666,8412728729038447386839),(667,12765561280205473407007),(668,1058458625931321514),(669,138554371817676),(670,130307833036972),(671,138554371571884),(672,1040455771153162409),(681,770095),(688,1139545412208287850),(694,1094498968359288949),(701,61057653792546199668441134),(705,13873626950668336824372),(708,118209782366383),(709,134706416484531),(710,138554908508340),(716,206715971493976),(720,114363101438023),(725,1094478076094898346),(731,3539038),(734,1751936541212688394),(735,1139544311555612853),(736,1769950939722170378),(737,1787965338231652362),(738,14315123789751604543522),(739,2312442300355490579888528234397714),(740,1823994135250616330),(741,1842008533760098314),(742,15089887040847405711394),(743,1657393389530382384),(744,3449191),(745,1544788004408262687),(746,3514655),(747,3547451),(748,770108),(751,12765709898993713274909),(753,3514649),(754,113811266068646),(755,810742502202261534),(757,32039412254177977467813903),(758,2621487),(759,2842911),(761,3948013102772724670481),(762,43432789884945),(763,3547423),(764,14499591230488700059682),(765,4243233078744483184682),(766,2515266397298923009767857142906908),(767,14499591248083033849922),(768,3187043),(769,15503999119),(770,3186983),(773,10551947481162623344671),(774,3187015),(775,8412557569709665771688),(776,109413152407694),(777,1540348726613663766),(778,100617260753049),(779,3350827),(780,8744526850458294542350),(781,51680335159311),(782,122408351372412926619615298),(783,2482270),(784,522470889397911640),(785,3547439),(786,104576695564619044209549341),(787,963869287847886934),(788,127007485984943),(789,6510329944),(790,3219787),(791,2892087),(793,3449143),(794,1288079525166702606),(796,1040456873416499407),(797,1094503917571063974),(798,391843407506694170),(799,14955417426364607916704153666395979791),(800,113811198918822),(801,423388948615282714),(802,127007486197935),(803,16443400371),(808,1288077325875011598),(809,563007133394903057),(810,14647165200672710262850),(811,1013422079767593006),(812,409871001766641678),(813,3318099),(814,14942313105852063088706),(815,1288077325875011610),(816,15052993570294320398402),(817,396364600662482975),(819,1008923976758067258),(820,252563344724350999822212415498),(821,3724368744495445259213762556098501381221564482),(822,309517956149306867213540851746),(824,1053944579131490446),(825,1044962122311000233),(827,6308618257),(828,68727194976316),(829,3514703),(832,3187027),(833,788225053955334286),(834,29058629680),(836,68725987041368),(837,27506309415048039130251290),(838,1094503917638443174),(839,423371354281426970),(840,196819494387782),(842,21475319837),(843,28723388447),(845,3514715),(846,1711436585595920476),(847,133605831188693),(849,936862535235526815),(851,8634058125027915120782),(852,1026938926433427615),(853,3652689537967054798858),(855,1040451374918820039),(858,68727262085149),(859,1666430276807319634),(860,175925820260381),(861,282280555275775397087943393298),(863,711652309847171095),(864,118211795869846),(865,8523422700980246069390),(867,3481963),(869,51509653890049695051188111275354030114),(870,824254950418817166),(871,481935743771099215),(873,6308724783),(875,1040456873416392902),(876,1040450275608510671),(877,1288079525166702614),(879,1860050425496748114),(880,35063091988392191936053318),(881,3449203),(883,102816753819818),(885,563008783602286640),(887,626466576730762747728709083290),(888,12282306713),(889,133605831123122),(891,8670987648019868377263),(893,15369650290),(894,1040456873416532166),(896,120960976576539),(897,8966104026902922125513),(899,130305953980587),(900,972895731106103367),(901,1657393389530579024),(902,3579064711052628934726),(903,3579064711049407315990),(904,3837386691973302583334),(905,233653469315120),(906,770096),(907,4243215057748501389391),(908,120960976576587),(913,9298140884736309698590),(935,963870386016215063),(936,981868288160776281),(975,539779337260333621221463228444),(979,8633724794875492786192),(987,8043744286519219970071),(988,114363102445713),(990,15638143153),(991,16617195854582279560451134474103775242),(993,101716571013289),(994,927828391167139870),(997,8966135553199758074039),(1048,1135030265761988697),(1076,1094495120471548102),(1077,1008901983707070513),(1078,436900847008981018),(1079,11678122033),(1080,1504255607157899334),(1081,196819561537571),(1082,125359158403281),(1083,517946946456313878),(1084,113813011112078),(1085,133605361385687),(1086,238047421874214),(1087,14563467311),(1088,11142049619144025038865),(1089,3383655),(1090,76473487157030168680571050),(1091,3383583),(1092,2629919),(1093,1364647868610920486),(1094,126458870440032),(1095,1035951069798907993),(1096,2535548817784198423396314847182882),(1097,837765749569536142),(1098,1441271737995706427),(1099,3547457),(1100,3547184),(1101,2351152),(1102,102816283074587),(1103,3449209),(1104,6863008500583537827867),(1105,206715166138455),(1106,1053955570891857998),(1107,522476937315811376),(1108,6912933935),(1109,2621457),(1110,1026937277300465809),(1111,8264979067335235330075),(1112,3506270),(1113,3383599),(1114,1094503917638443206),(1115,1139539913509134509),(1116,118761685827727),(1117,118761685909711),(1118,51679127093270),(1119,3088687),(1120,51679127060494),(1121,37783248892002355976142882),(1122,96217939001494),(1123,463924094241546257),(1124,539769061058762446553242501160),(1125,9298253517067185127626),(1126,109412078534798),(1127,3383390),(1128,6980091992),(1129,842269349196808334),(1130,1040428282691272873),(1131,927825092632363100),(1132,53332622901328),(1133,9298217483321558556876),(1134,522474188201197638),(1135,3383611),(1136,1135040711928479954),(1137,9298212975316300472413),(1138,7785398360),(1139,3481959),(1140,2089335797133173826439968242941962),(1141,30226318708691662164000839),(1142,73450951463264433928257740),(1143,114363102445735),(1144,8412692695292820635790),(1145,25233883239),(1146,111229698818180833809653831),(1147,37782879934617176829722671),(1148,113813011087511),(1149,15089999657227509891106),(1150,1058466873409683663),(1151,7785480286),(1152,1526756559844163594),(1153,833262149740863630),(1154,1094495670428688586),(1155,114363102445719),(1156,1040440377856114857),(1157,26599578134329822517215302),(1158,1089990971020722319),(1159,1396163716932059167),(1160,3023211),(1161,56631157719088),(1162,1058448728514674830),(1163,11142315338119512449038),(1164,127558852591655),(1165,3375152),(1166,127558852591791),(1167,1013423728900579470),(1168,968374535870169230),(1169,15533252941954410799142),(1170,1693479916211699770),(1171,968388282987135121),(1172,86447494243346119557873678),(1173,968389381894357081),(1174,18136064235226508149735438),(1175,824256049930616982),(1176,59380607942704),(1177,563008784206331952),(1178,1445688469694529562),(1179,28411527860064937010446350),(1180,1044962122311065775),(1181,193520556769359),(1182,3514721),(1183,125908511481958),(1184,3481935),(1185,7600896314764337471503),(1186,1135030266030686301),(1187,119861130018911),(1188,121510465020114),(1189,2892123),(1190,3416379),(1191,127008761110703),(1192,8412728729038447321295),(1193,1040449725382910154),(1194,3440734),(1195,702645111263797276),(1196,927825092632322126),(1197,3481903),(1198,127008761307311),(1199,12322906976431257542726),(1200,1026944424327389391),(1201,1135024764445753439),(1202,117661569892447),(1203,9335079442422691332250),(1204,73147945028910507017625755),(1205,3383607),(1206,7785349180),(1207,118209245339802),(1208,8634058125027579388063),(1209,157783609884694),(1210,3449175),(1211,2810143),(1212,193138595101796551330933891082),(1213,157783609982998),(1214,810742502202146832),(1215,6308724784),(1216,127008023134358),(1217,14430126223),(1218,1089973376687399062),(1219,1040432131183337622),(1220,1139536064883155144),(1221,1008923976489705526),(1222,2892119),(1223,3416445),(1224,32989308665882),(1225,270248416591085594),(1226,1058470170803519662),(1227,932341891634380959),(1228,14315123807345938333762),(1229,1135006073687965820),(1230,133606032556210),(1231,16309330098),(1232,53332622934096),(1233,986391133402873998),(1234,1860050425496617010),(1235,8670811988390934077609),(1236,1135040160829710414),(1237,932341340804694166),(1238,1040455773166624934),(1239,103366643630131),(1240,1094504467595583658),(1241,3383631),(1242,2892111),(1243,3416411),(1244,963865988372881454),(1245,125908443971679),(1246,927837191353917486),(1247,1040432130981970062),(1248,8486484121853924925523),(1249,138548934582331),(1250,68725785362461),(1251,1035930179346415677),(1252,1089973374874959933),(1253,1135002774078464046),(1254,196819494158374),(1255,423364755332448270),(1256,8966135553749580988598),(1257,8633787858466026315806),(1258,8929278060856559296542),(1259,8634085096041432768608),(1260,1089999761073676397),(1261,1040432681274695830),(1262,16309330130),(1263,118761685901462),(1264,3481969),(1265,1026938926433222798),(1266,1134990677303369817),(1267,1053929182612791326),(1268,13355924648406880313355),(1269,3383659),(1270,4612203991215320531018),(1271,486445940870938703),(1272,127007553347726),(1273,1135040156668960784),(1274,119860593147999),(1275,837753100084912186),(1276,3383667),(1277,3039553),(1278,118761685827751),(1279,1135035762783133774),(1280,68727262117948),(1281,8486484158686758821927),(1282,2150183021712667094620374800023562),(1283,203966655561808),(1284,3039543),(1285,7343049354730749886066463599083596),(1286,114857251076358489888112700),(1287,102816753819802),(1288,8486321992267675230262),(1289,32989040132118),(1290,8670987648569691291822),(1291,1094477526070509711),(1292,1053945129088696474),(1293,96768768680081),(1294,247613398103517356855681761290),(1295,247607957051759260403119570954),(1296,25234841716),(1297,206715904262229),(1298,11812593815),(1299,3416435),(1300,8523422700980582056135),(1301,4280162591290404823090),(1302,1134993975368638494),(1303,202317388111920),(1304,202317388111919),(1305,114363102060686),(1306,1666400589322010674),(1307,166029410254886),(1308,12212194965348715659298),(1309,12064621012759039246370),(1310,6510313560),(1311,1135040711928520914),(1312,8670983144970063831185),(1313,990912328639144095),(1314,13651113095330943262802),(1315,9298140900131283918875),(1316,8966176092744169619654),(1317,837748699420827695),(1318,129207784259693),(1319,1058466322848465038),(1320,4612203984617176752178),(1321,4612203984617176784951),(1322,8043492043707663343646),(1323,12765628834750780792858),(1324,1878064824006098994),(1325,25233776728),(1326,4929197527577516890613366943694998),(1327,1396179110363324454),(1328,1049452525919731854),(1330,1058448728581857422),(1331,8043708226386321326109),(1332,1044962121573064870),(1333,517946396431851546),(1334,3022865),(1335,990912328639144093),(1336,13651108582383788974135),(1337,9335079442422691348680),(1338,32989040230422),(1339,563008784273490000),(1340,15638143144),(1341,1008893737436971032),(1342,103915594293390),(1343,96218677321870),(1344,11585073225236054728730),(1345,3416427),(1346,15638143161),(1348,1089980523714371734),(1349,6979977233),(1350,8929197027404918743190),(1351,127008962789574),(1352,1135020363647705166),(1353,1094503917571219657),(1354,1711436585058926652),(1355,118761684885527),(1356,1040450275608486038),(1357,123708951281806),(1358,123708951027854),(1359,120406858768467),(1360,68917073721256414755258518),(1361,1013428127551529110),(1362,13208386729564038815782),(1363,6912868369),(1364,2211047596192684015254651919466530),(1365,14430126247),(1366,8412710711340798935190),(1367,96768767614991),(1368,936862535503962271),(1369,114363102478503),(1370,118761685573782),(1371,118211594494102),(1372,120410617782426),(1373,99517681959056),(1374,1026944424662982860),(1375,118211594543254),(1376,129207985979598),(1377,9298194954321929101383),(1378,15101255823),(1379,12416557208),(1380,563013181246160946),(1381,1026944424931451080),(1382,12349530255),(1383,1693422187086274585),(1384,7969961829225159319755),(1385,1914089222441615402),(1386,932356186829086879),(1387,125908712800351),(1388,8707921672962785788108),(1389,247607957310063223078939590666),(1390,981897980679020598),(1391,981897978665754648),(1392,68725785452592),(1393,1094477526070509718),(1394,119861130412127),(1395,1094477526070542490),(1396,69823878775441777262977166),(1397,1053959974374162527),(1398,963883579619401744),(1400,127008760987814),(1401,138553901154409),(1402,936862535235526801),(1403,8707921672960638042284),(1404,101167352111263),(1405,1008919575893114961),(1406,1094495120471548054),(1407,1135036313881641130),(1408,1026938926232289433),(1409,6979977264),(1410,1094498968963555482),(1411,133056342933609),(1412,1058466322915647686),(1413,128658296356969),(1414,6715398548333900587023),(1415,93468153200689),(1416,1288077324264357913),(1417,1094498968359362743),(1418,133056142303399),(1419,68727195025496),(1420,1135040161366581334),(1421,13355924648408021327914),(1422,8929278094399113904282),(1423,563003285842837578),(1424,1099011915513651410),(1425,8634067138824709456076),(1426,21475860509),(1427,9298253512116429856951),(1428,623995230529722300724615241901),(1429,1630371791766306890),(1430,10551960980964509982742),(1431,1040449725517127830),(1432,127558852821031),(1433,13651113095330339184727),(1434,1139539913509396685),(1435,1139539913509298381),(1436,6912983128),(1437,24696946729),(1438,1099011914909311159),(1439,21475860533),(1440,138553833988211),(1441,111230473617480518241484816),(1442,138554707320949),(1443,1657384043480358991),(1444,86446239585475346231975958),(1445,9298248983227028275317),(1446,53332622901327),(1447,423388396711567382),(1448,127008761258150),(1449,986391685037965469),(1450,3407966),(1451,563003286044213277),(1452,12987070831177568550941),(1453,8929264583050610270409),(1454,6775131975356348764950071230414920),(1455,563013181648896060),(1456,563013732344250460),(1457,127008090284185),(1458,1058469622188753101),(1459,563013732277141596),(1460,1094504467595583690),(1461,124806650757288),(1462,1139544311555875029),(1463,8412557571359201657000),(1464,3473502),(1465,972895730301067417),(1466,1089984369185931345),(1467,1139544311555596466),(1468,113648325292785859522396238),(1469,2621629),(1470,13960339658),(1471,23019192408),(1472,3514711),(1473,12322848430735546228806),(1474,6937420966373282454330931436748870),(1475,118211594469465),(1476,423370803921633306),(1477,14020088509201780580381),(1478,129205167063215),(1479,4280131071041889566800),(1480,702640713217220636),(1481,916177787583101432530488442964),(1482,3547447),(1483,51680737902614),(1484,127008023134391),(1485,14497276114),(1486,1630361895557636173),(1487,1099011914909573335),(1488,127008090284182),(1489,1135040711928275127),(1490,76171292811814382176207058),(1491,8412557571909225906343),(1492,1089973926376063130),(1493,927841585306673206),(1494,1026938926769209543),(1495,247613398103517356856889974818),(1496,842269899086995622),(1497,127558852821207),(1498,53332622934095),(1499,1139544311555645621),(1500,126034796609695310135140377),(1501,1053965466496508000),(1502,127008761307302),(1503,8966176069101918019757),(1504,21475328041),(1505,1040455771018879144),(1506,9298217483320551882939),(1507,120960977158219),(1508,599233709292125307270466224332),(1509,1094477526137757862),(1510,127008090284191),(1511,118761685827743),(1512,13651113095329265180691),(1513,1089973376687325334),(1514,1089998115900416159),(1515,8080516164286922604572),(1516,8670987640872774353070),(1517,127008090284215),(1518,1360181098931675150),(1519,21475860539),(1520,8929070911221921120426),(1521,1013428126947156118),(1522,522480785271013458),(1523,3468343696618317594641),(1524,1008923976758140986),(1525,24764121192),(1526,10551960978765486702617),(1527,930968390449340098374653059106),(1528,7932924197298468274200),(1529,1094478076094898330),(1530,986391685037899935),(1531,113648325292785857778253992),(1532,9003105606939157643476),(1533,133603213639863),(1534,9298212923639857995875),(1535,1044962122311327951),(1536,1135036313881682090),(1537,711647909250457630),(1538,118761685901393),(1539,2891824),(1540,120410617364555),(1541,6937391252185562137352696987500616),(1542,1040445877025063113),(1543,9335115471769533120691),(1544,1040432681274720431),(1545,69823878640316744065187990),(1546,129207314809039),(1548,1040418382992457758),(1549,1396179110363324438),(1550,8375664084311025746090),(1551,1842027226665984034),(1552,1612345298024587305),(1553,8966176091094701007063),(1554,1139531116342124698),(1555,10551947485560669921311),(1556,103916332564659),(1557,134156727894067),(1558,927840490828922958),(1559,981870484633411611),(1560,8486484121854260568154),(1561,8265123242997524987979),(1562,711654509138894875),(1564,6862891406993494630427),(1565,7896044219949998620695),(1566,1035926881885814886),(1567,38219077798237607465094493431413473327),(1568,896331460222980056011221336171),(1569,423364756406353958),(1570,8966144560948835467414),(1571,7248601135),(1572,27649335325),(1573,282280555275775397087943393303),(1574,93702598165046504173453352),(1575,96768768680078),(1576,203417369329699),(1577,981871040697942032),(1578,109412029908202684592807978),(1580,73450656270316660762222799),(1581,1135036313881764015),(1582,10671497311),(1588,123315045737123898500644930),(1592,133605830336563),(1593,100617260679327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14042cb83d909cd 0x59c2e488e90232 0x220c44f825702d6 0x19340f781f711be) (w 0x73c35c89930c92 0x24d435c416784ea 0x425b800682d7 0x2174079875a83df)) (q (w 0x9d4079873e83ef 0x1d22122c0d9138e 0x9143fb828f81e6 0x1340808b0f03ee) (w 0x91600080f701a2 0x1f243a2886f01e5 0x31740f78185048a 0x34402680fd0202))) (q (q (w 0x27405c805301ee 0x5640f241858002 0x50457c81c11126 0x14c07b80d118ba) (w 0x24c0c241ef813a 0x24e05c800103de 0x1d7205cc0f30ebd 0x1d5438d873f02ce)) (q (w 0xa3c079874b0e86 0x271c0b6816a82cf 0x59e0b387f70ef2 0x59c3e480f30e89) (w 0x1d020b3c86f03ee 0x1264000810701e6 0x61618982e482d7 0x36407980970e81)))) (q (q (q (w 0x94c06cc1d10932 0x34c3b08275030a 0x25943c389b91376 0x24c02684990f2e) (w 0x12640e8879702d6 0x7be04989b9009a 0x94c2dc88f712c5 0x13cc00284b909ee)) (q (w 0x7bc0a382d509ea 0x26e44b2800103a2 0x24c02684990f0e 0x265416a84c6800b) (w 0x3620f7c313149e 0x1d8206cc2750126 0x1e5c0e880d902d6 0x36604982530932))) (q (q (w 0x3640b5c1471779 0x1e1c00281ef0992 0x26e44b2804d0932 0x16e43ce40058126) (w 0x366000892d04ee 0x2654256856511f9 0x7be00083131612 0x7bc129816d01b1)) (q (w 0x1340e884990f0e 0x345e9823d03ce 0x14018800b0012 0x1604989651372) (w 0x293c0f28011125d 0x70444986711482 0x4002814100aa 0x1b82002c09312ca))))) (q (q (q (q (w 0x229c06cc3d707b2 0x1e6c4ea8a2d03df 0x74429484f91746 0x1344b184990f2e) (w 0x94c00084c50b72 0x7de04989b9000a 0x13240e482051211 0xb5427a84f313e2)) (q (w 0x13e40f74245828e 0x1e5c25d8a2d0a52 0x258c5d184990f36 0x7042dc804d038a) (w 0x91426281f70282 0x259400282530002 0x28b406c41ef8126 0x1e6c27c89d51266))) (q (q (w 0x1344b184990f2e 0x21bc12980010b72 0x24c4b280550092 0x7bc005800915c6) (w 0x2b8c2648603000a 0x140f7800b0012 0x1262dc88da800b 0x293c0e4815f1599)) (q (w 0x131c0a382d509e6 0x258447e83a90092 0xc4c5be838312a2 0x24c4dd8965000a) (w 0x16e42c640058002 0x21ec10e8b9f0836 0xd7a049c0050002 0x1bd20e4c30d03e2)))) (q (q (q (w 0x166425d85290352 0x215c42d8b4509f2 0x2af432b884f10a6 0x7220d4c3ff0002) (w 0x131404981a90706 0xb4c1fd80011546 0x1c20e4c0050146 0x7260e480718282)) (q (w 0x7be3ca849b1031 0x2e6c1fd83a51759 0x206a0f8c001157a 0x2a320fbc7970936) (w 0x26f40fb80a310fe 0x28c04681c9130a 0x7262628093000a 0x6c4433850d0abd))) (q (q (w 0x188c27c89331262 0x296c37689f90df2 0x1cec4f9810e843b 0x1bb44fc821d03a6) (w 0x28d4432421d94b6 0x1bb44fc821d10c6 0x9c3e7421d94b6 0x217c5648860804f)) (q (w 0x8f40f38027043a 0x249c1af8ab30062 0x24c0d48383061a 0x2340e48249098a) (w 0x2afc1c980011546 0x28c16983fb07fe 0x12c41b14027800a 0xb4c1fd802700aa)))))) (q (q (q (q (q (w 0x9e00280a30002 0x6a60fb88a91379 0x1e6c3cc8a2d021d 0x207c4d4810e843b) (w 0x27e410e849b103a 0x16240f38a5b0dda 0x6a60fb83ff0352 0x8742c9849b1351)) (q (w 0x192432689f9113e 0x7dc4de84f90bda 0x70c0ac860e843b 0x7fc10e82458382) (w 0x3411e823b03ce 0x7bc0d483fb0026 0x28c0e4808d004e 0x9e2628093000a))) (q (q (w 0x2484259843f06bd 0xb4c55f805307f6 0x6a600280a30002 0x1445e980d11241) (w 0x20e4c0a30282 0x2b1407b421d896a 0x2ad2147c00101a2 0x9c1478bd3043a)) (q (w 0x131404980050146 0x24e1428678804f 0x1f343e789cb0cf1 0xeac26484f4851f) (w 0x9c0a38b9905ae 0x27740f84027800a 0xd7e00083ab16ca 0x7bc0bf83130a45)))) (q (q (q (w 0x2f620bfc12309b2 0x5fc0f883d78622 0x28c013835f098e 0x1240f7417f800a) (w 0x2df2024c00103e2 0x14e21ecc00112c2 0x28c11b8ba704c6 0x98c57f44ad855e)) (q (w 0x6ba258c17b047a 0xffc0b28597117e 0x12b409383fb0dce 0x12c4094813d0026) (w 0x26f427c817b03a2 0xc442dc83d903ee 0x12415782ad065e 0xd7c263800102fe))) (q (q (w 0x5ee00280a3004e 0x1245e9817d0369 0xd7c263817b0282 0x12600280a3004e) (w 0x5945e982c117e9 0x188c0d981b10252 0xe411a86dd112e 0x213c39a881909f2)) (q (w 0x72443781a90f8e 0x14051802706be 0x27ca0bdc04918ba 0x2de42ca81b30072) (w 0x227c32488b3051e 0xffc43782970c9a 0x2a245e983fb0252 0xcbc2dc80d1019a))))) (q (q (q (q (w 0x6a40e4817b03e2 0xd7c000804918ba 0xe600280a3004e 0x46c11c8c130415) (w 0x135c2838a85023a 0x2f6c16b84f3083e 0x9c1af8039028e 0x1600080050146)) (q (w 0x9e00280650099 0x2e6c1fd83a71759 0x1e5a01cc001157a 0x1e72024c839092a) (w 0xada0bdc83f092a 0xa9c00280491152 0xfec1ff80010072 0x5fe01380a305a6))) (q (q (w 0xfec0bf80550789 0x9c05182d3157e 0x27d43608abf0762 0x5fe01380a3000a) (w 0x6a63ca8495106d 0x49a0bfc00502fe 0x2b8c5638b77027a 0x35c5fd82051746)) (q (w 0xb4c0298be31242 0x9c05180050002 0x35e06b8920835f 0x20fa0e4c027000a) (w 0x2082105c83b1266 0x82c249881d1266 0x20e4249881a8417 0xfec1ff820a851f)))) (q (q (q (w 0x2e8c06b420b801a 0xadc0e8808d0416 0x131401380a30002 0x82e002828f02fe) (w 0x5040288ae301ad 0xe415381af0416 0x131401380a3000a 0xec455f40d782fe)) (q (w 0x26a42c941af8d82 0x16e45a184f9046a 0x1934327889f13c2 0x6bc1478001052e) (w 0x21bc00280270146 0x49a105c17f18ba 0x2b1c0ff82631206 0x7241058af90b12))) (q (q (w 0x35c48689210202 0x9c05180050002 0x2cf40e440d782fe 0x136c56b8053035e) (w 0x14262817f01ae 0xf6206bc0270146 0xd3a0bfc2ad061e 0x72457188a90026)) (q (w 0x144fa80270146 0xa9c00082b7069a 0x9c051803902fe 0x14457181c883ff) (w 0x27d414781ff0282 0x28c002803902fe 0x72201cc0d7004e 0x125457b879500a2))))))) (q (q (q (q (q (q (w 0x48c26c8837167a 0x1401c84d509b6 0x2934517403981ae 0x98c14b864f13c2) (w 0x25a437b823d10de 0xa3c4908c5d0392 0x131c0d7890d13ea 0x28c00280d70072)) (q (w 0x124c3974039804e 0x26a424980c681af 0x13cc5428238818f 0x1020bfc9ad0aca) (w 0x28c0bf89f514ba 0x106c1d882d7028e 0x2e64002800117b6 0x2082002c0270072))) (q (q (w 0x1e0a013c79d0936 0xd7201cc7c1092a 0xe9c550404187da 0x20bfc38312c2) (w 0x27b43cd41c9896e 0x12643cb41ff8f2e 0x14a4623420b9056 0xf7c4fc8a448473)) (q (w 0x3642cc88dd0dda 0x13e43cd89d5145a 0x2e1a160c2530932 0x29142c882b50726) (w 0x220c4fc889f0d22 0x13e425d86ff0e0a 0xd3e5688440869b 0x27b40ff84951079)))) (q (q (q (w 0x12543cc41ff8092 0x1254397435f9076 0xf7e1a6869c87b3 0x12ec256c49b103d) (w 0x1b444f58b2b13aa 0x2072258c5290a92 0x1e6a259c7990936 0xe4c52244ad895a)) (q (w 0xbdc368844113f2 0x13e42ba84b10a92 0x12c625684b30a52 0x12a61ff85750951) (w 0x1e6a1efc57507bd 0x2372273c83d092a 0x12ec4f685018b42 0x143642b8853168a))) (q (q (w 0x216c5a28529171d 0x1522291c4f910a6 0x291229cc50f1222 0x300a2d0c529140e) (w 0x1d321ecc1d307b2 0x125c3a6465781e6 0x125c32b881a8d73 0x2084049876c8caf)) (q (w 0x3f40268497103e 0x132360c9650002 0x13435c86c1081a 0x1ae600089650202) (w 0x1b0641f84931041 0x282a370ca8f0df9 0x1954358866f097e 0x28342e7846706f2))))) (q (q (q (q (w 0x15f44f5898f13c2 0x1924325864f0a06 0x22ac33c893112da 0x2bb4206828503b6) (w 0x3f4081874d0eda 0x2b9421380010202 0x229457587ff102e 0x1b5a233c4971042)) (q (w 0x1e1a337c3ed0992 0x1cba37ec7eb0936 0x1caa382c49306ea 0x124c3b840d781ae) (w 0xe944b047438eda 0x1fb424c87868eab 0x4fe2a0813e8f07 0x143c2849b0fa9))) (q (q (w 0x150616b86d68937 0x259400081ef083e 0xee440b88ea8f83 0x12a44f682db067e) (w 0xc741ea84b107be 0x220c34881ef157a 0x41ff8a5b0dda 0x12b425984bb12ca)) (q (w 0x12c65cd89648953 0x7bc4b282a70a81 0x1f1e4fe8b508a83 0xe942a082b30596) (w 0x25940f787c10962 0x29141c984b08f83 0x12a42c986ed13f2 0x13243e081f709f2)))) (q (q (q (w 0x16e401385750966 0x2692254c001095a 0x16545b286ed0726 0x1f0600083ff157a) (w 0xfdc4fc83931469 0x21dc149807d0c92 0x15d40f982770f82 0x12e41c986de8f83)) (q (w 0x16542a08b650dda 0x259400083ff157a 0x27ec2ac454183de 0x13d44de84b90bda) (w 0xb5c0078009122a 0x150425883931742 0x28c44de454192ca 0x6d428e817d0a4e))) (q (q (w 0x5f411946df8622 0x12c421f81a30bda 0x278436f8abd178a 0x164c37c86f5112e) (w 0x15040fb84c709f2 0x15d425487c10dfa 0x259400085b9004e 0x68e24d84ad03de)) (q (w 0x1e120f7c30d1579 0x7de002849914a6 0x216a119c523109d 0xffc0f7884f0a1a) (w 0x12a626481570002 0x68c25480410881 0x23f2020c0010b72 0x68c0208b0907da)))))) (q (q (q (q (q (w 0x1f5a020c1a31176 0x12a600287850932 0x1e6a256c4990f35 0x1343c1849903ee) (w 0xa145eb826683ef 0xac1e6452384de 0x25b414984030c9a 0x79c0f585230672)) (q (w 0x1e043cd8a2d14a2 0x258c24c81f70f12 0x10425485b9009a 0x55c11940418002) (w 0xffc55e84d511b6 0x12ec29c41f78002 0x13e42d042338a52 0x215c5a28853109e))) (q (q (w 0xe4c1d2896110b6 0xe9426a8960879b 0x14e61c188fd11b6 0x13240ab83cd069d) (w 0xe0c1b381f70a72 0x16e400081a30082 0x15d425641f78002 0x1b5a1a7c9631632)) (q (w 0xb5400089bb070e 0x68c0fb80410992 0x8cc38c85a0870f 0xd9c16084f9105e) (w 0x94c1a789630082 0xe1c105423383ee 0x1a12119c1f70466 0x79c3c186e50a46)))) (q (q (q (w 0x28ac529855903b6 0x13424c879b0e3e 0x23f419b83930972 0x12a41c5834f0466) (w 0x258c0d180010082 0x126438f404183ee 0x16e402041a38e5a 0x12543ec40418002)) (q (w 0x7fa0fbc0050f0a 0x12ec2ba89f50a02 0x23220ffc4e70092 0x2cac5ce82dd0856) (w 0x220c4f584e31842 0x9fc14185930dda 0xf7c1a683bd0b4a 0x12427c84bb03fe))) (q (q (w 0x27d44a381570a52 0xd7c273857503ee 0x15220ffc4c90082 0x14a402484f917d6) (w 0x13240ff836702ae 0x15d44fa894706be 0x2af20ffc04109ce 0x254c45d8233861e)) (q (w 0x7140dd42c18002 0x1fbc24a8786869b 0xe413b8b8d069f 0xa5c2f68293038a) (w 0x13e42c986f9112e 0x27d44a382c10092 0x7fc27385750352 0x2160c04102f6))))) (q (q (q (q (w 0xe1e0d48947157a 0xb444fe8a2109e5 0x1bb41c3894713ea 0x12e41c9855913f2) (w 0x139c4a381570db2 0xf36020838713ea 0x7040948a5f069d 0x14741ad851f02fa)) (q (w 0x149c0e283d90072 0x2e544f085490a9e 0x7dc2c986f90dea 0xf3402484f9098e) (w 0x7fc1b3838b0706 0xb04273817b0aea 0xe602089f50002 0x10639784950e3d))) (q (q (w 0xe600085b90071 0x79c116807d1301 0x227c2ca85730ad6 0xffc36486c5172a) (w 0x110417b8b2b0936 0x131443d80390756 0x2c8c15688e10972 0xe41d584b3004e)) (q (w 0x9c0f7887a804f 0xeac22089dd0002 0x2df44b240278072 0x68c084876083ff) (w 0xb0600088ab164a 0xacc16388ef16a1 0x259431c89bb12ca 0x31040d142c79376)))) (q (q (q (w 0x28bc4dc81c503b6 0x12e4163820b188e 0x193c4f589e11656 0xbdc18682c10c92) (w 0x258c4b2852903fe 0x173a105c04d0932 0xe2c0d181db14da 0x94c4b1820b06ce)) (q (w 0x9e000802712ca 0x9a0d1c6bf0861 0x12c2013c0010b72 0x277447e8b65157a) (w 0x9c01c80010756 0x23f462c81fe8417 0x82c4b289bb03f2 0x9e01c8001004e))) (q (q (w 0x165c27b800b09e5 0x2cac16886c5113e 0x2ba437082f70972 0x106c1ff895305a2) (w 0x15415b41f98002 0x24cc47081d1078a 0x5ec0fc8049098a 0xffc20d841f0b72)) (q (w 0xd7c01c81a913ea 0x22ec01389470002 0x7e6013894713ea 0x8b42c981e70ad9) (w 0x1b7436a8b95113e 0x131429484f90a92 0x1f436c817b0092 0x5fc55e83a70b72)))))))) (q (q (q (q (q (q (q (w 0x7e41b3838312c2 0x6a44fa800106be 0xe4013894703ee 0x12e42dc88e082f7) (w 0x296c37688830d22 0xd7402482b507da 0xffc20d823312a6 0x27d40d4817b0072)) (q (w 0x22ec0138001128e 0x5ee01389f5128e 0x40bd838b0081 0x13e4545802713ea) (w 0xe1c1d386d90092 0x5ec1b3838312c2 0x9c4a389f50352 0x425780010072))) (q (q (w 0x1de40498860804f 0x31c35a403990be 0x1c1453340418d82 0x1c4a024c54d0b52) (w 0x27cc327837503b6 0x24e4b682931352 0x148419d819b005d 0x14a4249883a805f)) (q (w 0x2764049417b914a 0x9c081828512da 0x15e4554419b8002 0x140c2ca8a230a9a) (w 0x2c0c44f89e10a0a 0x22ac1ba864d0c9e 0x216439e882103b6 0x219c43287b5101e)))) (q (q (q (w 0x401381030336 0x12f45c988628337 0xce430086810a52 0x133c2c784f91332) (w 0x15d45ba85488353 0x6a20fbc59313b2 0xce4294852f1016 0x227c4f081f70b1e)) (q (w 0x1924326864f13f2 0x109c1ea8b25050a 0x4640f5822a8353 0x14ac29681290cba) (w 0x2bcc282854d09de 0x2c0c4b589e109ee 0x22ac1ba86490c9e 0x216439e882103b6))) (q (q (w 0x219c43287b5101e 0x66c20884170352 0x132400080270206 0xa142ba83388337) (w 0x1d7c3ae81a98a52 0x9c080819b0eb6 0xdd4016419b8002 0x1c743bd81db1156)) (q (w 0x110a016c77f0eda 0xeac57e80ef81de 0x3f4081802d0336 0x9c00280010036) (w 0x2d14500402d843a 0x1ddc5cf819b850a 0xacc26a84db10b6 0x112c236846b08e2))))) (q (q (q (q (w 0x42dc8001005a 0x26a411a89f2805b 0x40c04983390b1e 0xba049c001004e) (w 0x3bc1fb402f8622 0x2ecc5fb40ef804e 0x135408f812309ae 0x149c01782b3024a)) (q (w 0x193c44f89e10126 0x3f41428b250c9a 0x9c07783a50206 0xbe10e802d0002) (w 0x1f0419780d10ed1 0xbc3bb877d0566 0x9c07e80050036 0xb400080ef074a))) (q (q (w 0x29ac3fe402f843a 0xacc19780af01a2 0xbc42d88670efe 0x9c07e80050036) (w 0xb400080ef074a 0x87407783ab043a 0x216c0cd8776805b 0x11ac238887b0566)) (q (w 0x4016844b08da 0x2ee2016c08d043a 0x1ea441e866d03d6 0x105c22c85051006) (w 0x1042d385930822 0x192c4c78285018e 0x2b74592864d113e 0x30aa017c6c1000a)))) (q (q (q (w 0x163410a80418986 0x13e41068075051e 0x200c3d485930056 0x1b0422c84650b3a) (w 0x4a4346828e80eb 0x130428381511842 0x19b43588149002e 0x165c329841706f2)) (q (w 0x2b743ff87a50056 0x134444f81db000a 0x15f42a8817b0a52 0x1ea401540938afe) (w 0x24c24982351006 0xa3a015c57d0afe 0x1d427c82ad11da 0xbc01585a70b26))) (q (q (w 0x2784024852702f6 0x193c441898f113e 0x76c324864b0c9a 0x2b7c06b8285164a) (w 0x3f408081030e86 0x23436080270002 0x76c079402b805a 0x119c3a68aed005b)) (q (w 0x9c00081010206 0xac017c04d092e 0x195c2b9804080eb 0x10340ed896d14ea) (w 0x1d345768285010e 0x3f408081030eda 0x6c24b80270002 0x1403a8041809a)))))) (q (q (q (q (q (w 0x1d62cd802b004e 0x24e02684971041 0xac00080750b72 0x25b4206874c80eb) (w 0x344133826f0202 0x294c52887eb03ce 0x125c40f89a91042 0x1d42dc804d0036)) (q (w 0x14000802b15ca 0x12d445d402b804e 0x54203ac0010056 0xd8200bc017025e) (w 0x31e013844501e2 0xf82077c0790989 0x141d48b0501a2 0x19c40b340f1804e))) (q (q (w 0x4c07b80af01a2 0x1e402983630022 0xc3415980ef01e2 0x40408180c70626) (w 0x1940008acb01fa 0x9c0158075009a 0x3ce03c802681e3 0x23341b141518056)) (q (w 0x9c4ee843f00a6 0x143425d80d882cf 0x13e40b38857168a 0x214c0a8884f16fa) (w 0x1354157885b11b6 0x16e4026806501e2 0xae000802b00ea 0x1245a884c302f5)))) (q (q (q (w 0x284c4c789e10252 0xa140ed864b0c9e 0x40c3a180d7164a 0xb2c1fd807d01fa) (w 0x1456e802716b6 0x1b040158ae5083e 0x230a03ac0010b72 0x1e942c98049002e)) (q (w 0x263c44f89e10ffe 0x192c326864f0e0a 0x2c94142865303b6 0x40c3a18adf01ae) (w 0x9c00080fd0202 0xa3c27c800515ba 0xb642dc86c100ea 0x22ea00bc0010056))) (q (q (w 0xac000804d083e 0x9a00bc01700ca 0xaac15381f1013e 0x102024c02b002e) (w 0x24c0178027000a 0x23402486b90092 0x1dbc0168778805f 0x401380fd050a)) (q (w 0x40c07e82850e3a 0x2e2020c001004e 0x19639e886103b6 0x10453a8c7112d9) (w 0x6c0268087081a 0x1d12002c005004e 0x1d6411c82c90d46 0x40402480050eb6))))) (q (q (q (q (w 0x1e4063831301de 0x40158017095e 0x192002c027005e 0x401381030202) (w 0x16e403c80050057 0xbc0008049009a 0x3cc0174005804e 0xe401689f280cb)) (q (w 0x3f4206804112da 0xb600080270206 0x1d6c3ae81a90e7d 0x9c08080fd005a) (w 0x14032802b0002 0x13425780c70626 0x12401780170b72 0x28a443440018002))) (q (q (w 0x5e1698bce800b 0x9e3ea82350e49 0x1d5a000c1c90001 0x744581402b8202) (w 0x208452b883e805b 0x42ec402f90ca 0x10600688b88073 0x1263ef80830ead)) (q (w 0x2f9a032c0370e79 0x1d2439381db0106 0x1d600081070212 0x2b8203cc0010949) (w 0x4bc117408d8002 0x2e600089a08127 0x1a22063c1090e79 0xdc440940d787fe)))) (q (q (q (w 0x20cc305879081b3 0x3c61668b0081df 0x3a2079c001119d 0x160a0a8c00112e6) (w 0x50411d41678dd2 0x66e00084a282f7 0x1b4a0d4c00112fd 0x4c439241c98002)) (q (w 0x80c30741f18e6e 0x7e65128ba083ef 0x99a0ffc0010c3d 0xa620fbc26903ee) (w 0xe4c384420b828a 0x8ce16b891c843b 0x208440e88a50a21 0x94e5dd884a8473))) (q (q (w 0x2ed2065c0cb12dd 0xf1c4a4428f8002 0xade0e2848a8533 0x154a013c4f9004d) (w 0x12e444542c18002 0x59e2e68166858f 0x273a164c00112a9 0xb36000803703b6)) (q (w 0xa5a186c0010e29 0x446b42b7856e 0xd3e00086428677 0x2efa1adca550f31) (w 0x4310435d8516 0x3a600080e886bf 0xf92076c00101d9 0x425343798002))))))) (q (q (q (q (q (q (w 0x3ae00080ea8707 0x10ca1c3c001086d 0x41f443c78002 0xf6600083ea879b) (w 0x10e21efc00107cd 0x41a943e58002 0xd56000835486a7 0xd5a1a8c00106a1)) (q (w 0x446043578002 0xfa6000893687cf 0x2c5a1f5c0011389 0x459643ed8002) (w 0x105e0008b968823 0x23fa215c00111c9 0x42db44318002 0x10de0008b548867))) (q (q (w 0x2dc221cc0011161 0x45ae44658002 0x124e0008b8888cf 0x22f224ac0011709) (w 0x45c144978002 0x126e000866a8933 0x302a00cc0010031 0x446c44a38002)) (q (w 0xf2600083c8894b 0x2b2253c00114ed 0x45f240ad8002 0x12b600085328953) (w 0x2fb2258c001118d 0x45b044b38002 0x139e0008c3e8983 0x4aa280c00116bd)))) (q (q (q (w 0x4375412b8002 0x143600085fa8a0b 0xbc2291c0011885 0x45ab42f18002) (w 0x14e6000861a8a67 0x1a3a2a0c00110d9 0x40d5454d8002 0xdce00083728357)) (q (w 0x2d9a2a9c0011671 0x45a445598002 0x160e0008b588adb 0x184a2c6c00111a1) (w 0x433b45a18002 0x169e0008b4c8b4b 0x244a2dbc0010c55 0x45a745d98002))) (q (q (w 0x17ee05783e48003 0xfa2305c69b0871 0x2e041e6460f8262 0x1d3c0d187848c27) (w 0x139e27387d08347 0xf6230dc1c10031 0x1b6c61c461f92ee 0xd4076462181d2)) (q (w 0x18e6004890c8c57 0x104632488870821 0x277a321c1090ef9 0xfc1aa464b8146) (w 0xda422780788c9f 0x195e02f81e48ca7 0x3aa335c1db0e75 0x1bc50e4677816a))))) (q (q (q (q (w 0x26d403c46858772 0x1ad62ea80e88d1f 0x1fc053806301d1 0x1fe2fb843280c7) (w 0x10ca35cc98f086d 0x162c2da46bf912e 0x1b060e281a88b17 0x1b163cd810316e9)) (q (w 0xbba364c26f0351 0x74c44046d38c66 0x1a9e35383648dab 0xd3a36bc14309e9) (w 0x8fc11b46dd8732 0x1b7e5c08424847f 0xf92372c39907c9 0x17dc07545ef8bde))) (q (q (w 0x63c12b46e98cfa 0x1ba41a946eb832a 0x1bf607383d88dd3 0x18d2382ca970ab9) (w 0x1dca384c0c50bde 0x1fba389c7f10d2a 0xb222b6c56d0c42 0x112c03c47158dc6)) (q (w 0x1cb60be82b68e33 0xf7a3a1c9e108c9 0x10e23a2c40d010a 0x41c3a6474f9702) (w 0x1f060ed830c8f07 0x1a0a31bc6b50c6d 0x1d3c1ec468382f2 0x1f265ca84328d6b)))) (q (q (q (w 0x3aa3e7c08f092d 0xfc3ebc4390baa 0x21b652c84368fdb 0x119243bc94108c9) (w 0x11440cd487f95a6 0xa5c2a383829103 0x227c32486a10b2e 0x1192445c5f1110e)) (q (w 0x14a419c48938d8e 0x229647384648673 0x68a453c37f00f1 0x1a42e348ab8216) (w 0x8ac117827f1163 0x75444b8b950526 0x22ce186843303b2 0x8ac117820f1161))) (q (q (w 0x75444b8b950526 0x22c6186843303b2 0x19022e3c20f0b8d 0xbfc43f48b9828a) (w 0x2c605880ea90ff 0x2e245ec26f0071 0xbfc1f248bf88a2 0x1f543f183991183)) (q (w 0x1ae42d448c38fb2 0x100420286608b53 0xdbc1b58660918f 0xdbe23180b886d7) (w 0x10e2231c1db0351 0x232615e86138c26 0x5340c88211143d 0x2a414b8063014e)))))) (q (q (q (q (q (w 0x29e13b85a880c7 0xd841b182e70659 0x53606984428153 0x1452031c0630525) (w 0x22543f742119126 0xcb60e4801885cf 0x307a2d4c1f30925 0x1afc5ef489584e2)) (q (w 0x233608488488d7f 0x4621c4c1050711 0x1fc31a48cf84e2 0x95413885c480ff) (w 0x2b6c20b80e70786 0xa4a31ac4330bae 0x92e0a5822b0496 0x2ca468c0830001))) (q (q (w 0xc4c43c40b388f6 0x235e4fb893a90f3 0x2452454c40d1151 0x23660be81bf02a6) (w 0xfa246dcb070a9d 0x74430d43e9806a 0x13642da48dd838a 0x275c42248df89b6)) (q (w 0x23a613781c891cb 0x25d451e8a9f07bd 0x7442e748ed8592 0x1e744f3854a91df) (w 0x1c8e391879091ef 0x2bea474c8e904d1 0x1c8c05c425984b2 0x2a5247fc7910e47)))) (q (q (q (w 0x71418646b98d72 0x24360be851e9207 0xfa211fc201047d 0xaca435c73110d6) (w 0xe3e1c7838b1032 0x49a1aac37506a9 0x62488c155141e 0xd3647785cf069a)) (q (w 0xd8a489c0870799 0x2b8a195c3650656 0x141a493c0130022 0x24b648484f30602) (w 0x2c9c21f85af17e5 0xc642628b130ad2 0x16ea498cbfb040a 0x16ac13680d5051a))) (q (q (w 0x24c452782790a36 0xd8c1958365125a 0x3c051809d0012 0x16ea136c927040a) (w 0x146c3738b6b06ba 0x81411e813d17f6 0x15a42b08b26925b 0xd944988509125a)) (q (w 0x8f400581470656 0x249c5fd820504da 0x9b44938a9a84db 0x24b60058a1684db) (w 0x16bc56382450301 0x8142b48b270b0e 0x13dc206858c8303 0x20640c084c509e6))))) (q (q (q (q (w 0x206a0c0c74d1022 0x66461689091152 0x2bc5738bf3141e 0x17b432488871622) (w 0x1e2c0c089150032 0x28c04e874d1022 0x249c1028ae3012e 0x28da0c0c92d17f6)) (q (w 0x8840b28b3d058e 0x12e438842218dce 0xd745948b2704de 0x206c27c8221185a) (w 0x4f40948bfb03a2 0x6040a381410032 0x1be209ec92d04da 0x13e42c9816510fa))) (q (q (w 0x2c9c2b985af0b56 0x206c09e84c50ad2 0x4a40a081470032 0x2fec496826d0302) (w 0xb0400c413d840a 0x8865b5899c8303 0x81457381991222 0x8f45f9821f02aa)) (q (w 0x22120aac205046e 0x4860ce853d0242 0x66a0ccc89f1145 0x101c1c1421f880e) (w 0xaa41d28966846f 0x886110812684db 0xe3a163c28d16a5 0xa9c078435d871a)))) (q (q (q (w 0x9b6158826c81e3 0x14ea1c6c1131409 0xa7c34241218242 0x3c615580f0871f) (w 0x313a29dc1050e79 0x244462453d80aa 0x1a1607f87268b0f 0x2daa373c9970031)) (q (w 0x298237cc28b0512 0x2474314815b00aa 0x16cc133462985aa 0x1c462dc88428b67) (w 0x243c13e801d03f9 0x2e5414986510cbe 0xbba43ec8970bee 0x71415248858a72))) (q (q (w 0x228e45682f4854b 0x179a445c88b01d1 0x1e72454c97d006e 0x56c46a406580ca) (w 0x3143f546738ce6 0x2302462c78b1026 0x23443f848d5818a 0x1e4441987db0ea6)) (q (w 0x24460a9892e9213 0x20fa468c8d10e99 0x22342c94335866a 0x24be4798796923b) (w 0x1e5c3a084b10e3d 0x23443f547418f22 0x23463c588130faa 0x2f2a38fc1db0e3d))))))))) (q (q (q (q (q (q (q (q (w 0x4de09b89a702b2 0x1ff2498c4511041 0x24ce4e18769050a 0xde2498c9311025) (w 0x1742244935857a 0x1744274405d888a 0x4c48a44e98592 0x9dc0f98866926f)) (q (w 0x1e5a12dc25704b6 0x31a24a3c7e1011e 0x25260cd838306da 0x1324a9c0a117e1) (w 0x25561ff840710f6 0x1f8a0d2c1a50729 0x17ce3b387250be6 0xd4a4b1c60b14ad))) (q (q (w 0x12ec348496585fe 0x30d43b44969857a 0x1ddc23e40b7816e 0x2dc3f7447d8906) (w 0x9d43b640b7985e 0x1f5425087248907 0x125c21c808f0baa 0x25ce084872692db)) (q (w 0x20e2450c8a10fb1 0x208e41d882312d2 0x19824bbc8eb09c5 0xc9c287497d85ba) (w 0x10741fb431f863e 0x2a4c3e3497f874e 0x1fda3e3c4c30596 0x1f8a4c0c7f90976)))) (q (q (q (w 0x101c25249939422 0x267600986a6932f 0xd5a4d0c0570386 0xeac4c149a58cf6) (w 0x1d0e3a18a2e9307 0x186628e86190a49 0x10d621a8a930565 0xea4069847511f9)) (q (w 0xf9247ec2a9030a 0x26a61cc89a7818a 0x7024dac7150abd 0x14a443049b99206) (w 0x26f602a89b89377 0x28e418349c38282 0x6562688323032a 0x10f2183c9c30301))) (q (q (w 0x1d6a191c84711ca 0x10f641687991622 0x1d6e43082850ef1 0x20d442a8b33104d) (w 0x24ba413c4d3099a 0x8dc42249c3945a 0x57c5b7482b9056 0x57e26b823b047a)) (q (w 0x2c424e2c1c5052d 0x271e3af879d148e 0x2afa4e5c0091465 0x50400c49cf8146) (w 0x4ae25d812a93ab 0x1db24ebc3630ed9 0xd9c1b88b9105ea 0x2776512801893b3))))) (q (q (q (q (w 0x2aea4efc9330071 0x2e6c026411d823a 0x27b651f8b9a93d7 0x2fec49685bf0489) (w 0x1cfa122c1411746 0x77c378871d0962 0x1ddc0e081c3032e 0x2e4454544b18282)) (q (w 0x1dcc25880470e3a 0x91449985b90b7e 0x1ddc4a7877909f2 0x2e4455342458072) (w 0x180c02387790e3a 0x6643b744b18ee6 0x2c0c14b89d90c9a 0xb220ccc4f90ee6))) (q (q (w 0x66446e81291246 0x914258876709f2 0x7a60a281e88333 0x66625881990ef2) (w 0x1d0a0f4c60303d1 0x237448a877b0a52 0x1dbc48787608963 0x15a4020805103ce)) (q (w 0x4a42b983ff0962 0x18cc49188f30b2e 0x1de427c82c9113e 0x16e43bf893303d2) (w 0xe412287670332 0xdc44eb41998302 0x584283424586ce 0xffc2a9416185e6)))) (q (q (q (w 0x12c620385b685e7 0x2e5414b88850ca1 0x16322dfc8970bee 0x1db2301c4f9080e) (w 0x5143b2464d809e 0xd360b2834d11de 0x15f421583bd0b45 0x192414888fb0cc2)) (q (w 0x152c28180f30dfe 0x2eba148c0f30da2 0x16342be857f05be 0xc7c14885470862) (w 0x1dac3b18775069a 0x1b1c28880f30da2 0x1b4459d852908ca 0x142429484c501e6))) (q (q (w 0x1932148c1990972 0x307c3b2871d06d6 0x28c42a481db11ba 0x1dac3b187750a96) (w 0x167c5e0434d89f2 0xb742bf834d0cda 0x1d8c2a988f3077e 0x1bb436886490ed6)) (q (w 0x1a44272812901e6 0x1de427c82c90ba2 0x12e4148877b0986 0x11c38e42918332) (w 0xb0448d876503b6 0x4c46e434d81e6 0x26458183fb0a07 0x101c4ab804d13b2)))))) (q (q (q (q (q (w 0x153a2a5c77307fe 0xad4094824511ba 0x220c4f0869109ca 0x152c2cb86ed0dea) (w 0x1dcc0cc84b909f2 0xd34148877f0b72 0x16e42db87728333 0x132122c2910efe)) (q (w 0xffc203895716c6 0x1dfc2dc8773048a 0x6643bc42458522 0x101c4f54199848a) (w 0x714581424587fe 0xdc401687650382 0xb4c3bc876d09f2 0xfec0208ba10026))) (q (q (w 0x101c4ab804d0132 0x2374186402d87fe 0x1041fd80130523 0xd340078290869b) (w 0x42c38e434d8082 0x1dbc206873f0f82 0xb43b983ff069a 0x5040c180f6805b)) (q (w 0xd3604e818380a2 0x1dcc2dc83ed0efd 0xb40cc877d0b6e 0x66604b8984805b) (w 0xd422a5cacf0e7d 0xf1a2c6c6a11366 0x60c5ea459f9296 0x65a0c1c6d70022)))) (q (q (q (w 0x2be411e8911042e 0x2c6c3d845a3836e 0x2052326c113022e 0x3a2336c84712c6) (w 0x45c28846d7817a 0x1b440c941178226 0x4a45ef88b28deb 0x1f3449c84ef0fca)) (q (w 0x129c0e884f7160e 0x132442a87b30a0a 0x141621988970a12 0x31042be836b103d) (w 0x307c3e6873b0862 0x7140e881db0a8e 0x14a442a880d0f66 0x1894321457d86ce))) (q (q (w 0x2dd443384390d36 0x190e19e86c5067a 0x160a335c1090cd5 0x25ec2594583880e) (w 0xad448c46c58106 0x1d0e16087cc8e3b 0xf923b1c5b910cd 0x1a6c05f849700d6)) (q (w 0x1a3c1a947658872 0x112422182f70896 0x1a8438c84408893 0x3ac374888705ee) (w 0x16da220c449015e 0x101c2d34449882a 0x2e3408289c88d1f 0x1f0439d830d038a))))) (q (q (q (q (w 0x112446646e98e86 0x1cb40ed89c90e76 0x3cc3248743052e 0x2fba374c6e90eba) (w 0x245238cc8550f66 0x21223b7c00f0012 0x240c51247cd8b72 0x1afc43348858e86)) (q (w 0x3b43cd48b38ff6 0xdba048c07d0122 0x103448948cd86e2 0x5cc03483da91df) (w 0x5ce12b82550dd6 0xc40e08129045d 0xb24319874307ce 0x85e10b898684ab))) (q (q (w 0x259401e87650b95 0x25f4232894105fe 0x95e232894112be 0x20bc16889cd10bd) (w 0x95c40f82c90ba2 0x129405c83bd089e 0xad43d9880d10aa 0x70409486a70712)) (q (w 0x218c12b881f084e 0x114c3be80fb0f36 0x2e41de844f093a 0x1ecc4068855094a) (w 0x95c40f804f0e86 0x215440687b310c6 0x1e6c22783bd0e86 0x2e4229877d01f6)))) (q (q (q (w 0x1ba42a64257894a 0x5941c4c7fb018a 0x1d0c02781bf14ca 0x5940be838887b7) (w 0x10bc1ac43898e86 0xe240df803101d6 0x1e6c12b83db103e 0x11944a0874301f6)) (q (w 0x114c3be84390baa 0x1f0439d42578172 0x2441fd425784ae 0x142c27182b50696) (w 0xad444283fa8123 0x2c1c5a3809110e2 0x1b4416485d110be 0x1754232894101e6))) (q (q (w 0x101c41783ff0872 0x7e425284150eba 0x20bc43183ff0e86 0x462048c4a5080e) (w 0x14ac32e846908c2 0x2c1c2a481d503b2 0x24440f815711b6 0x1ecc2038413105e)) (q (w 0x1b443248855101a 0x129405c83bd01e6 0x166c43184c904ae 0x31a447d80388123) (w 0x203405c84a505c6 0x1b442e784a7029e 0x218c048886701e6 0xe2048c7b310aa))))))) (q (q (q (q (q (q (w 0x240c04881f98dd2 0x95e1ff85b68123 0x151c21685470e31 0x1924164889f0526) (w 0x166c186809101e6 0x207c57a873a85c7 0xd9c3a1837106fe 0x218c62d88b28713)) (q (w 0xbdc58a81650a26 0x13c1b081c1037e 0x15141c4881f0e76 0x714171837106fe) (w 0x11943638743061a 0xcca048c09106ce 0x13ca0dfc31305a6 0x1f320a9c15b02a6))) (q (q (w 0x2c540dd415b8122 0xb8e1fd8c5b02fa 0x212425588851166 0x240c41787430122) (w 0x15f414b433382b6 0x192423286c70a0a 0x263c54a821301e6 0xccc4318559086e)) (q (w 0xcce0ad88670896 0x1df41bfc2850071 0x2dd21c4c15b10ce 0x13240ab85050212) (w 0x20bc04888490a12 0xf6e1c4815b10ce 0xb8e3a1888505c5 0xb8c3fd866b0119)))) (q (q (q (w 0x24442483db10c6 0x56c4338903105e 0xcbc337408d8712 0xb8e20f80cf14de) (w 0x55c2828643103d 0x56c43384c910c6 0x2e340488849105e 0x240c3a182e3107a)) (q (w 0x20bc0468abd0666 0xe24048884910ae 0x3072046c15b1166 0x1afc3b1415b833e) (w 0x105a171c0911092 0xcbe24b8039049a 0x50c49c8bb102bd 0x1f9404782548667))) (q (q (w 0xb8c3fd88850666 0x7e4264808d0e86 0x21c080875c84ab 0x4a42198b95045e) (w 0x1e6c04680911092 0x1440e0408d84aa 0x9543cd8743011a 0x2340c187e4811b)) (q (w 0x13243a182550f36 0x15f2046c90303f2 0x141418688f30afe 0x119443386ed0d8e) (w 0x24442485b901e6 0x7e4431808d10be 0x30440ad8264811b 0x942048c1430376))))) (q (q (q (q (w 0x11ec1c9844505ee 0x15d419c415b984a 0x7e643b895e8307 0x62128c7c10e35) (w 0xdfc39f42558b12 0x9442dc875f0212 0xcce31d808c85c7 0xce6226844f1331)) (q (w 0x21b21c4c4fd0119 0xf6e0f985a90e02 0xde39280370fa9 0x17220fc4a50f21) (w 0x20c171405d81a2 0x21840e9860e85c7 0x11bc221442d806a 0x12ae2b8808c88c3))) (q (q (w 0x232273ca4b09cd 0x167425444fd8ad2 0x1194363850f0d9e 0x5c4108450585fe) (w 0x2bc3eb450b85fe 0x15a617f83568ab3 0xc322b8c10705c5 0x6ac3f5457d8e3e)) (q (w 0x6ae3f688211026 0x12a22bfc0850599 0x13022cec3990aea 0x1fda260c4570a5e) (w 0x26c4046452f8d22 0xeae1d5808c8b9f 0x232100c2010119 0x159c04642038406)))) (q (q (q (w 0x15ae2b5808c8acf 0x2322b7c56f0119 0x154426444c38986 0x15962b2808c8993) (w 0x2321d8c5510761 0x158404645858b0a 0xe9e1d3808c8ac3 0xeba1d4c3a90119)) (q (w 0x15441d943af8aa2 0x158e2b1808c8767 0x232102c2050119 0x154426343498692) (w 0x183e589808c898f 0x23231dcb050119 0x2b8c046464391c2 0x19be5d2808c8cd7))) (q (q (w 0x232367cb6d0119 0x1a7c04646e9916a 0x1bae379808c8d3f 0x232379cb690119) (w 0x15445e4470190d2 0x1cee2a88bd48e33 0x23239fcbf90119 0x86404647439492)) (q (w 0x1c0e381808c8433 0x23219bc551066d 0x15445e9475d93a2 0x1df6465808c8ec7) (w 0x2323cdc87b0119 0x15445a547b3973e 0x1f5e59e808c8f9b 0x2322d5c5ab0119)))))) (q (q (q (q (q (w 0x2bf404643e187c2 0xba6174808c8fcb 0x2323fdcc450119 0x9e4046480d976e) (w 0xcc6198808c84f3 0x23240fc55117c1 0x308c046482f9642 0x18e62a88638907b)) (q (w 0x2320d7c551035d 0x2e8c046417f82fe 0x4fe2a8813e9093 0x23242ac9050119) (w 0x1404641f783ee 0x215e2a88b1c800b 0x8222c5c5510b15 0x1a3404642098aa2))) (q (q (w 0x217e5f9808c8d1b 0x232090c5510241 0x884046413d827a 0x5560aa808c8443) (w 0x7ea431c5511751 0x24b404641fb8aa2 0x21a64cf808c90cf 0x96a43bc9270119)) (q (w 0x2554046425b8aa2 0x4de09b808c90f7 0x2323e3c7c70119 0x15444134435886a) (w 0x22162a88984904f 0x2320ccc5510331 0x27b404648b392fe 0x1f2e3e5808c916b)))) (q (q (q (w 0x232465c8fd0119 0x154402e48db9306 0x23611f808c80bb 0x1cc211ac88d0469) (w 0xd3c419423f8f82 0x8822a8c393147a 0x13140bb8263101a 0x13f2110ca650916)) (q (w 0x16be13286f90b5e 0x12d41ff80af0aa1 0x27f44b780d11556 0x6842da45518026) (w 0x80c32388df024e 0x8840db85af04be 0x7ec2a8844b128a 0x4e44fe8aab096a))) (q (q (w 0x34406581450026 0x1444dc805112de 0x6de0fd8aaa8197 0xc8a110c9e51095) (w 0x11644b1425f9866 0x12d61d5831688b3 0x105a2a8c5750b25 0x21fc3ea45af83e6)) (q (w 0x119425d80588c8f 0x238640d881d00b3 0x1b1c43f8c310a21 0x191c3f1451188ca) (w 0x23ee27c8aa48c8f 0x1c321a0c37b0681 0x169c3f548fd86e2 0x16e43ed49058fe2))))) (q (q (q (q (w 0xf463a783d09227 0x3ac48cc0210dc9 0xb6c19c85bd0186 0xf4404584a5147a) (w 0x248e21c869b0baa 0x1f9a2b5c1e70ad5 0x2152493c7d10d7e 0x1f04392492d8622)) (q (w 0x16e449349458212 0x25562618c5a9297 0xbc223ec47d0b69 0x1fc3c242f1806a) (w 0x1eca4abc7d10fb2 0x1a442cc84b90ae6 0x1c0400282b50fc2 0x10d41ca49638fbe))) (q (q (w 0x1f7c239847712c6 0x1a9444f86a11106 0x1f6a1cac44b0336 0x15cc1ff8abd06be) (w 0x2ae426287df0f66 0xd7e1d584430896 0x11ce1b8858d00f1 0x11cc3ed846f0c85)) (q (w 0x1c0438182b50faa 0xacc22582f706be 0x18ec22183491572 0xd7e3ef84c50756) (w 0x8641d585b90c85 0x1f444587848433 0x1c0410c87db07fe 0x1d742218a43015e)))) (q (q (q (w 0x190a239c3ab07fa 0x3a22c6c69f0756 0x1ab455685f700fa 0x1f6c2c6819b08ee) (w 0x1e143cd83ff0432 0x1f7c3ae83ab01a2 0xe541af44778896 0x2aac00883ff09e2)) (q (w 0x1f7c3fd82e90f36 0x1a7c321846f0fb6 0x2bc23b435f8756 0x23f43ed435f86be) (w 0xffc10c87d5072b 0xbdc15a879b05a6 0x8661af885508e6 0x1f54262883d0729))) (q (q (w 0xff455f82b505ae 0xbdc10c83ab0fbe 0x8663cd83ff10aa 0x1f404f84970f09) (w 0xeac22180af0432 0xd7e2b9856a8433 0x14d41cac5a70fb5 0x1f7c10c83ff0faa)) (q (w 0x11de00d878488e7 0x1f7c43a88db0151 0x2a63cd84730432 0x126a10cc10b0e49) (w 0x10e405c867b0932 0x1f742528401080a 0x2a402684270fa6 0x3122200c50906e2)))))))) (q (q (q (q (q (q (q (w 0x42c39284a1110e 0x2d405480e50346 0x1f6c3e889450ece 0x5cc2a444018802) (w 0x19dc3f6803d068e 0x25143b380b504f6 0x27844a687db0bee 0x119421b85a70866)) (q (w 0x1f443e987a10fce 0x10ec61485b482e7 0x15cc379882f09fa 0xdc44f784ad0a4e) (w 0x14240b985b90fb6 0x1ba427b84c307ba 0x2a402682bd0fc2 0x128a0b9c401056a))) (q (q (w 0xe543ea427b8732 0xe0e4c68382872b 0xf7602881451371 0x1dda200c49d0e21) (w 0x216a21dc5df020e 0x16e45a044738b72 0x12ec1cc84a90937 0x214c3138c3d0947)) (q (w 0x49448680cb1272 0x136426b8123023e 0x135426d87d7106e 0xa1407e802c8953) (w 0x47c4cd81d10352 0x12a400c8123024a 0x11f442d44a98b72 0xaac137827704ea)))) (q (q (q (w 0x1cfa155c4d909b6 0x11f615884db09aa 0xaac08184630e69 0x62231c4a90fea) (w 0x12ec2ce44a9921a 0x24342dc88531336 0x1364091811f024a 0x12b626a84db0fae)) (q (w 0x1f5c38b83071031 0x30f431384d509b6 0x15ae092811f0246 0x135401d8bdd0a3d) (w 0x63c0ba458d89b2 0x6c401f838082eb 0x19fc2c681750daa 0xc9c33086550c2e))) (q (q (w 0x132c4298a2f0bb2 0x128c124849d100e 0x7442b584030816 0x27844ad84ad0032) (w 0x136c26a87d708ca 0x30f423185e7106e 0x47c09281230c4e 0x1484251885282eb)) (q (w 0x26dc0b286e505ee 0x30f426c84370a9a 0x189c3fa80c50556 0xc9e08f81250246) (w 0x266c3ab83930875 0x79c2dc8b110ade 0x264419389b70baa 0xaac06284370872))))) (q (q (q (q (w 0x135431381750fea 0x118c2f3883709b6 0x5d6092811f0246 0x13544c881e709f9) (w 0x214a193c0c509b6 0x147c4cd83818306 0xc9c2a681650b72 0x13543fa82ab018a)) (q (w 0x118c2f3883709b2 0xc9e092811f0246 0x108400982470475 0x47c09283f707fa) (w 0x5d415883b10146 0x135426d83270fae 0xc9e2d2873482eb 0xfc0d9871d0c9d))) (q (q (w 0xac41b3832706ba 0x135c49c801903a2 0x2cc40d9432789aa 0xd7626b84d5007e) (w 0x173c1cc86fd0dc9 0xc41b082f70632 0xad429181b302ca 0x13bc27686270252)) (q (w 0xc9c1ae881917fe 0x25d44db895b1282 0x744164843708ca 0x179c0ba89390032) (w 0x135c15784d508c6 0x48c092811f09b2 0x1b4c1644175906e 0x47c5ff86270fbe)))) (q (q (q (w 0x4a40ba8123024a 0x6ce26a84d709de 0x18cc117810b0091 0x49409188a90592) (w 0x20643ef811f01ca 0x5d427781290366 0x1220d9c4d509ae 0x1f7c117807d17c6)) (q (w 0x6cc2b488188093 0x6ce41b884f127e 0x24fc0d98ac110a5 0x11942e88941139a) (w 0x20a402482b50592 0x5d43ef87c905de 0x138424d85928093 0xf6415a84f1187a))) (q (q (w 0x47c26a81250732 0x227c09484d70246 0x136c26a873f12ea 0x189c04788370562) (w 0xb2408f81250246 0x6ce02481750fbe 0xf0c16f86930831 0x20c42983050e16)) (q (w 0xe4c1038417121a 0xefc43486fb03ce 0x13e447980191682 0x266c61e85530262) (w 0x135409285b909de 0x136426b8123023e 0x4a424e88070f5a 0x26dc164889f07aa)))))) (q (q (q (q (q (w 0x1f7c23289e1086e 0x20dc0ba80490366 0x5d615580388093 0x11cc3ca8acf0055) (w 0x11f4164889f0092 0x47c09281230c4e 0x5d60ba87f48057 0x1e540ba80cb0301)) (q (w 0xe02015c02b0092 0x6a40e88019121a 0x5d4200899b09b2 0x135401584db0f66) (w 0x126091811f024a 0x99c1c981e710d9 0x1ddc23880cf14de 0x1f34024826f050a))) (q (q (w 0x47c0ba84011336 0x136c3d98123024a 0x105a024c4d50056 0x3f42f3808f135e) (w 0x9bc1428777019e 0x5d4200899b0072 0x48c02486270056 0xeba0d9c11f024a)) (q (w 0x11c453742ab8562 0x1c643f684a885bf 0x179c05783071032 0xac41578a430886) (w 0x47c092812309b2 0x135426d87d70556 0x266c0e883ea855f 0x494091811f0802)))) (q (q (q (w 0x1f5c15582df0eee 0x6cc3ef84d509b6 0x214a158c02b0092 0xac400c890d0d72) (w 0x1ddc14282af0896 0x10044cd82ab05be 0x136426d84d50fae 0x49409180490056)) (q (w 0x5d40d987df023e 0xac25888428057 0x5d605188848093 0xc340d9c3410171) (w 0x9bc13885b50896 0x136c2db8039081e 0x201c3d684d90996 0xaae3fa802b1086))) (q (q (w 0x16ea0d7c0a3035d 0x2062155c02b0556 0x124403c83ff180a 0x179c34b893d147a) (w 0x48c092811f0196 0xaae01588430556 0xaac22588bd11bd 0xae0c0802b0b76)) (q (w 0x48c01580490c4d 0xbc2015c11f024a 0x2f8c171404983a6 0x101c3a783de823f) (w 0xf7a092c78d0247 0x2f7c3ce41d396fe 0xaae07986490b72 0xf9a157c59f00f1))))) (q (q (q (q (w 0xd41f342b180fa 0xb7e06285ee806b 0x1b6a0e7c1cf07d1 0xea415942df85be) (w 0x272c19584c90602 0xac00484f5149e 0x20cc16f87f085e3 0xc06083856c85bf)) (q (w 0x1cf2193c4b71395 0x101c11f435d885a 0x13421c8b8107be 0xe06193839300fa) (w 0x211c203838307bd 0x7cc43186668707 0x143425d81650abe 0xf7c4c583831056))) (q (q (w 0xb243508b810dc6 0x22b41d480f30872 0x1341c9807d0702 0x272c1b38327149e) (w 0x441b2843f05ee 0xbc401583070012 0x1f9a178c011001e 0x1c7c2ec432786ba)) (q (w 0x1dbc180435d8f2e 0x7c4117430180fa 0xc0400c862b0e4a 0x10e421985d5172a) (w 0xccc4e5836706ba 0xd941568319001e 0xecc1d680110012 0x1f418380a505e2)))) (q (q (q (w 0x7c41c889ca83e3 0xbc41d682ad0552 0xd9c17b82ae83e3 0x2400889cb06ca) (w 0x1f40928790855f 0x101c2e983de824b 0x13403e81228603 0xc0441941238726)) (q (w 0x3cc37a83c68603 0x74c20584390d36 0x21144028841111a 0x1f42cd83010246) (w 0xccc0928509076a 0xeb41568319001e 0x24008836505ee 0x7c408589cb06ce))) (q (q (w 0x13417883b3014a 0x1efa091c393060e 0xf9420584570186 0x2e0434d83df078e) (w 0x2014420884b0872 0x1dfa0e9c8330f56 0x2c7c4188489020a 0x74c026807d0602)) (q (w 0xaba0e9c04d00fa 0x48c0e942af88a2 0xd941b382f7024a 0x2400883931396) (w 0x7c408583ad076a 0x29618380a505e2 0xac05283a71145 0x1cbc50181ce8247))))))) (q (q (q (w 0x158427e41258f1e 0x74e04c80a4839f 0x1d0427380010249 0x58c45b812683e3) (w 0x7c440681e10486 0xa443542f18056 0x49415783268053 0x6403e88ff0052)) (q (w 0x58c37c82648053 0x146c2b281e10486 0x6401482f103e2 0xc091839300fa) (w 0xd9c1b2800f0666 0x2419582b305da 0x74c45d83a707e6 0xac05283ef060e))) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,50031738740758),(1,4766920919889985027327945293881458),(2,571997215002210520882378014834),(3,1058466322915647630),(11,118761685901471),(12,1425454),(13,12215115830),(19,13577731479838690959414),(21,229),(22,1277980),(23,856730678146176996341057290266),(26,25840603807761),(27,7600878292668978028559),(28,60),(32,14497276047),(34,15089733922307694649371),(36,463901001343295505),(38,1753174),(44,517973337956999210),(46,8080637785668265959539),(48,1013423729169260689),(49,435608955238972847604703758254281460989962),(50,9297870661063897899023),(56,1053956124741918895),(58,68008940249226887129653279),(59,10183021592041931055122),(60,193520556802128),(61,70730204169238078947467406),(63,50031738740750),(64,113811735838895),(70,824258247879999602),(72,69823841746828046554751146),(73,1396172513025007638),(74,114363102470286),(82,963886332626845847),(83,68726725247035),(84,986406528108871734),(85,14942272563556993196059),(86,517972787932479526),(88,123623216890462264161968142),(89,1139531115805499549),(91,8043618172539943247899),(92,6510313552),(94,14351864159359312584731),(96,25234940137),(99,1135030811692597264),(100,222849156487367541195838472202),(101,118210050777247),(107,119305401016411),(108,981897974974726225),(111,14905419600110645796898),(113,837753099548024890),(116,157232243359766),(117,157232243359758),(118,157232243326990),(119,708169410360627974136431861807),(120,14430052505),(121,413),(122,127007553347729),(135,13651113095330943262770),(139,199018853261347),(140,14905419600110310195234),(142,12148154512),(143,68010010345069779467100183),(144,8744810645413869043827),(145,7785458331099849695346),(149,563013182521401386),(153,1324087980348211239),(154,252569993078376515249381892130),(155,8670811988390866919538),(158,102816619053134),(159,8523413677836462268531),(166,8117553796211801309340),(168,247718872306892822),(169,127006882013353),(170,842273745968218226),(171,127008761372879),(173,503678055741790088286143465109240276279323),(175,8597025012095827361942),(176,1908873),(179,7626493054560994085885157524701218),(180,6510051359),(181,127008761307319),(184,19949416053143706691321866),(185,4766908530817115286564888622915607),(186,968376186748395635),(189,101167352111254),(191,68917073721255864999002226),(192,174),(193,68727195131964),(194,8670996655768945770638),(195,193520556695625),(201,61147003087371404818831084904031780930),(202,2211005499581924213504224828604426),(203,1026919682966642856),(204,837770147750158451),(205,193520556802136),(206,130307833036971),(209,963870386419859479),(210,13872987489003837259830),(212,491568),(213,76170370343981556345069594),(215,981902930159788147),(217,247617327702780957955941867554),(218,129207784546474),(219,981904030208155763),(220,792729752825061391),(222,792729752825872427),(223,1058466323385409711),(227,102816485294234),(228,491567),(229,1139531114798727325),(230,2515308503280075520234416035397666),(231,9335070428624218636394),(233,950373331433103511),(235,21475172369),(241,927828394320977935),(244,15503999151),(247,68917073739274662092333259),(251,68915708536074926610923634),(252,481935193277063238),(253,119861331779699),(254,34456821090472030252523530),(255,303),(256,100617462112370),(257,102816485367922),(258,102816619585650),(260,134702389682291),(261,127005405601937),(264,58830449360938),(266,15385107008019447037972),(267,8523229028602338467990),(268,1013409981984587792),(269,123155503587415),(270,972895727079022663),(271,193520556802135),(272,1135030261601239129),(273,138554908508349),(274,123159664853081),(281,127558852731055),(282,13577839589316270612497),(283,193520556761168),(284,109417084888092659004588074),(287,15033565280),(290,14093656153),(293,96725502816238651771805737),(296,10201727000),(297,1135035763991093344),(298,118209782366254),(299,1777761),(300,123159127916625),(301,94909974516707936260407322),(303,60152678555913023355153157013407359072),(310,1139531116678127770),(316,1017933376915914866),(317,6937391256114866212516770131591240),(323,2515266397298923014271456770277404),(327,6510313551),(328,1360014),(332,14832820437),(338,96218407903247),(341,123705661808670),(344,10133692430),(347,21476270250),(351,1468220762757857351),(352,47),(353,1468229559387750471),(355,1139531114798792861),(356,420),(358,43432789852177),(359,123709756661965),(367,554663030919640546513952956438),(368,307042076882487431396084695084),(369,1013393482733314071),(370,8412701699742960402574),(371,1441271740009513050),(372,1049459124130234482),(373,43433863667734),(375,1396163716931960863),(377,1777767),(378,118211460325521),(380,247615514018881117783834509330),(382,2941275),(386,12765628834200420605963),(387,1695927),(388,12175328513094859710474),(389,711652310518538270),(390,48),(395,1053962723422486682),(399,1630361895557537869),(401,896344759403363218228358414410),(405,113813212414094),(406,1425468),(407,32439284260886),(408,9298176927282660294770),(409,1058472919313989746),(410,9298212975317508284491),(411,76170997623370208167714931),(412,117269494288334069109948482),(413,113259899002972),(416,247617327407619541977706930210),(418,12765583798204147130397),(420,986406529451376754),(422,102816619552927),(423,50583642456090),(424,1504246261309063238),(425,1504246261309063182),(426,1504245710948802574),(427,1504245711217672206),(428,1504255607157899278),(429,8634058098081557733406),(431,115456573587507),(437,15052993570294656000066),(439,68725986951197),(441,517946946456313882),(444,1540279456911474758),(446,1008892088639234076),(447,1024029),(450,1441238752647159838),(451,1558296054712582170),(452,1017933926738837618),(454,262473513392659557448776220682),(455,247616118444883924500303011850),(458,1008919578443186230),(461,7018293135022669957784852675117087),(463,14942268070955837972498),(464,12470512451469814947858),(465,12470512453668838203410),(467,118211795902578),(468,120410819158130),(469,120410953375858),(477,1058449279075868826),(481,117570471175457090184601610),(482,8412692696942356586638),(483,1558296054712647754),(484,68723436568618),(485,25233760344),(486,1540279456911376406),(488,517963990832963606),(489,128104850071694),(491,8670987648569557074094),(492,1540278906820018198),(493,66499000275189672045895722),(494,15503581343),(495,1540279456911474710),(496,1017928976990388338),(497,67133518563449852033142546417290903586),(498,1558295504352788506),(499,2080555022),(502,8389550168),(520,1445687918059560982),(523,3691397142),(527,1008893183855820830),(529,1026940026482163865),(530,12618090910408166268998),(532,122406174417886809864421391),(533,950360),(536,950376),(537,432),(538,8671010171516301705330),(539,416),(540,428),(542,86446830142529673938944026),(544,66196436693305054948745230),(547,990912328102002771),(548,794649),(556,4612167953620597448730),(558,123314123386407213708361757),(560,1139534415481421978),(562,424),(563,827042477460455760500823244872),(564,2515266406971510306941989988876316),(570,1026942225773822109),(571,12214255646),(575,8670956117324985655441),(576,1139531116141191322),(577,927827290380279867),(581,11812593834),(582,247605539200129040543652315146),(583,10551974491763392094230),(584,193520556802127),(585,32438948806682),(586,846853145309220565352855535686),(587,2080587798),(588,1504253408134668358),(592,1288072926217846801),(594,6510280784),(595,68726658236496),(596,1062978719843835950),(597,124258908258418),(600,794711),(601,1288059732078313497),(602,8634062633025789968498),(606,194620672491619),(607,194621209362531),(608,68727262109773),(609,129208120270962),(610,15705358563),(611,15436898419),(612,15705333875),(628,56631426072614),(629,129206173704365),(637,1657384043413250121),(638,134155586650226),(640,68727195009084),(641,13355827249),(642,37783175096033157212422223),(643,15638003880),(645,17780412345093373533898017019485372426),(646,517972787932512298),(648,69521277926230652866912298),(663,13208904686951492796474),(664,111829881547431942942285874),(665,68725987016733),(666,8412728729038447386839),(667,12765561280205473407007),(668,3288653839),(669,1134993428028817424),(670,113811266068649),(671,138554371571884),(672,53332421484570),(677,113644783112542010357768220),(680,206716575572072),(681,843864),(684,10402127886),(689,134704335839346),(690,124808731189362),(691,134155586912370),(696,1013396231512383511),(701,61057653792546199668441134),(702,10604380190),(703,391856600371109905),(705,1585335794821423133),(706,139104664330354),(707,96217939001497),(708,118209782366383),(709,76473265944736565080514675),(716,206715971493976),(718,563013181917323351),(720,188030850195478),(721,68915524023598193443070102),(722,385041),(723,6510280783),(724,517946396431958042),(725,846779546565165170),(727,63225878470678),(729,1139532214310420634),(731,794712),(734,1751936541212688394),(735,238050106335263),(736,1769950939722170378),(737,1787965338231652362),(738,14315123789751604543522),(739,2312442301262406305528384630046738),(740,1823994135250616330),(741,1842008533760098314),(742,15089887040847405711394),(743,1062978720179241074),(744,3449191),(746,3514655),(747,3547451),(753,3514649),(754,113811266068646),(757,32039412254177977467813903),(758,2621487),(761,579410950266383153657041829919),(762,43432789884945),(763,3547423),(764,14499591230488700059682),(765,1558330689328922698),(766,2515266397298923009767857142906908),(767,14499591248083033849922),(768,3187043),(769,6913007703),(770,3186983),(773,347),(774,3187015),(775,1017928977057505394),(776,109413152407694),(777,48384350666774),(778,100617260753049),(780,71032730740451889146880014),(781,96768164479022),(782,122408351372412926619615298),(783,1292580927314640918),(784,10552375365460568563734),(785,3547439),(786,104576695564619044209549341),(788,15503843503),(790,3219787),(791,2892087),(793,3449143),(794,16616688732438838410733783526651584522),(795,170976138706966),(796,119861197004915),(797,1017933926604423282),(798,391843407506694170),(799,14955417426364607916704153666395979791),(800,113811198918822),(801,1135031365140103282),(802,127007486197935),(803,70729761325728686972256298),(805,118761685901495),(806,1630431714076123171),(808,1288077325875011598),(809,1585320401255915597),(811,114910844780712),(812,409871001766641678),(813,3318099),(814,14942313105852063088706),(815,1288077325875011610),(816,15052993570294320398402),(817,396364600662482975),(819,1008923976758067258),(820,252563344724350999822212415498),(821,842273746773524594),(822,70730425516595134570651674),(823,76170997645893153972699250),(824,1053944579131490446),(825,1040455770481967273),(828,68727194976316),(829,3514703),(832,3187027),(833,1058442131310518414),(834,837756952133451792),(836,68725987041368),(837,27506309415048039130251290),(838,1058473471284396146),(839,6510272591),(840,196819494387782),(842,21475319837),(843,28723388447),(845,3514715),(846,1711436585595920476),(849,936862535235526815),(851,1053962173465280654),(852,1026938926433427615),(853,3652689537967054798858),(855,1040451374918820039),(858,47834259308566),(859,1666430276807319634),(861,282280555275775397087943393298),(863,1024059),(864,1450044),(865,8523422700980246069390),(866,247725469376659481),(867,3481963),(868,1548336),(869,51509653890049695051188111275354030114),(870,824254950418817166),(871,1139534964968824946),(875,117578587792402862385127446),(876,1040450275608510671),(878,517964540790104090),(879,15827824379233628250182),(880,127008761389254),(881,3449203),(882,12765664862997775466522),(883,932341891298746414),(885,124259109585010),(887,626466576730762747728709083290),(888,12282306713),(891,8670987648019868377263),(892,1139535512979595432),(896,986407080079966322),(897,8080646800015688802418),(898,111833608276130740463616023),(899,130305953980587),(900,3357676757270472679438),(902,3579064711052628934726),(903,3579064711049407315990),(905,1441275038544396384),(906,371),(913,76170591758938246581190686),(918,175937632559279),(925,1040433780786192499),(929,8671010171515160805490),(930,1540278906819698713),(935,343),(936,981868288160776281),(938,68917073739273562312286415),(941,1135033560404377661),(942,8338914727845095194738),(945,837770147146154099),(946,50032745373715),(951,129205167054999),(958,9298217486069330952306),(961,1013423176392753176),(973,120411020517490),(975,539779337260333621221463228444),(979,8633724794875492786192),(985,1099002568590942322),(987,8043744286519219970071),(988,114363102445713),(990,15638143153),(992,17),(993,101716571013289),(994,927828391167139870),(995,1058472920455127154),(996,311),(997,8338910223695779127410),(999,47832447049754),(1010,986407080079573106),(1014,43433863667738),(1021,8412701704137785655410),(1030,1139534963089514610),(1039,6936818044912748806259),(1041,886435798775263908915116195919),(1043,1666451723256750181),(1047,1099007517198532722),(1048,1135030265761988697),(1060,1135031363462160498),(1066,990912328974811250),(1067,8634062632476034154611),(1071,846779546565034098),(1073,842273197286178931),(1075,102816619290738),(1078,63779392602162),(1079,11678122033),(1080,1504255607157899334),(1081,196819561537571),(1083,109413957820530),(1084,1058466322848489614),(1085,120404174446681),(1086,1072090531617029073284517584925),(1087,486447589735653418),(1088,1585335794821455960),(1089,3383655),(1090,837770147750133875),(1092,2629919),(1094,126458870440032),(1095,1035951069798907993),(1096,2535548817784198423396314847182882),(1097,363),(1098,15089887045796214743074),(1099,3547457),(1100,3547184),(1101,2351152),(1102,102816283074587),(1103,3449209),(1104,8043618185727237677083),(1106,359),(1107,193520556802065),(1109,8301998703555718029335),(1110,1026937277300465809),(1111,8264979067335235330075),(1112,4206308040658043322402),(1113,968391028141899890),(1114,1135031365341429874),(1115,1139539913509134509),(1116,127007485976746),(1117,118761685909711),(1118,189),(1119,68725987041360),(1120,12765628834200420999194),(1121,7018293144695921571928420030791706),(1122,8043708259925788049435),(1123,123314123386405015691821122),(1124,463919145969901590),(1125,4766930823712604552256693688451186),(1126,68725986943005),(1127,122105197404644304371384354),(1128,65894058065325255210238030),(1129,842269349196808334),(1130,104576031409769848825667615),(1131,12987345580991609167930),(1132,1058448728514699406),(1133,120410952818802),(1134,11141234737),(1136,70730646877534465519370282),(1137,9298212975316300472413),(1138,8634112177563386011744),(1139,3481959),(1140,102815746965551),(1141,30226318708691662164000839),(1142,8080367511959618904086),(1143,1540278906014588953),(1144,8412692695292820635790),(1145,25233883239),(1146,111229698818180833809653831),(1147,111230473617488214889988126),(1148,113813011087511),(1149,1612351895698726950),(1150,436897547668766790),(1151,9298167939323516289054),(1152,1526756559844163594),(1153,177),(1154,1008919578711621690),(1155,114363102445719),(1156,67707889516604968001536096),(1157,26599578134329822517215302),(1159,1396163716932059167),(1160,100617193595030),(1161,139100435513398),(1162,1058448728514674830),(1163,11142315338119512449038),(1164,104576326557677773400432651),(1165,3375152),(1166,1693479918761836640),(1167,1013423728900579470),(1168,968374535870169230),(1169,19109680920556404770813436538367787039),(1170,1693479916211699770),(1171,138550948839478),(1172,86447494243346119557873678),(1173,968389381894357081),(1174,8670960626972464095346),(1175,1693479914332651550),(1176,9298140911124588765262),(1177,138550948626493),(1178,12618036865563303231567),(1179,1058455326389821582),(1181,193520556769359),(1182,3514721),(1184,3481935),(1185,7600896314764337471503),(1186,123707273224246),(1187,8486322015906839584791),(1188,1010265462141132823407404638274),(1189,123707541864502),(1191,127008761110703),(1192,8412728729038447321295),(1193,968374535332282392),(1194,9298217486068189880434),(1195,8043618185734217187342),(1196,927825092632322126),(1198,127008761307311),(1199,12322906976431257542726),(1200,1026944424327389391),(1203,9335079442422691332250),(1204,13208386729563971575887),(1205,3383607),(1206,7600878292671192621082),(1208,8634058125027579388063),(1209,1013412181276311568),(1210,3449175),(1211,59485062437019639940397353020015870024),(1212,193138595101796551330933891082),(1216,8634112156672665083962),(1219,1040432131183337622),(1220,1139536064883155144),(1221,1008923976489705526),(1224,32989308665882),(1225,8634112154473641828406),(1226,1058470170803519662),(1227,6510272592),(1228,14315123807345938333762),(1230,1053962173465026702),(1232,8634058125026035843231),(1233,986391133402873998),(1234,1932087675817869326),(1235,12765556771658043711519),(1236,104576326557677776622018591),(1237,932341340804694166),(1238,1040455773166624934),(1242,63228495937586),(1243,3416411),(1244,11745411214),(1245,1135033557250302054),(1246,13892968614),(1247,1040432130981970062),(1248,8486484121853924925523),(1249,13873086576990121517086),(1250,2621617),(1251,708177872841491411419981119575),(1253,13960339607),(1254,196819494158374),(1255,118211594543287),(1257,8633787858466026315806),(1258,12282290222),(1261,1040432681274695830),(1262,11812397102),(1263,16912957596),(1265,1026938926433222798),(1267,1053929182612791326),(1268,13355924648406880313355),(1275,837753100084912186),(1278,118761685827751),(1279,1135035762783133774),(1280,68727262117948),(1284,3039543),(1290,8670987648569691291822),(1292,1053945129088696474),(1293,96768768680081),(1294,247613398103517356855681761290),(1299,3416435),(1302,1134993975368638494),(1303,202317388111920),(1304,202317388111919),(1306,1666400589322010674),(1309,12064621012759039246370),(1310,6510313560),(1315,9298140900131283918875),(1319,1058466322848465038),(1323,12765628834750780792858),(1327,1396179110363324454),(1330,1058448728581857422),(1332,1044962121573064870),(1336,13651108582383788974135),(1337,9335079442422691348680),(1340,15638143144),(1341,1008893737436971032),(1342,103915594293390),(1343,96218677321870),(1344,11585073225236054728730),(1345,3416427),(1352,1135020363647705166),(1355,118761684885527),(1356,1040450275608486038),(1357,123708951281806),(1358,123708951027854),(1367,96768767614991),(1368,936862535503962271),(1371,118211594494102),(1372,120410617782426),(1374,1026944424662982860),(1377,9298194954321929101383),(1381,1026944424931451080),(1382,12349530255),(1386,932356186829086879),(1388,8707921672962785788108),(1400,127008760987814),(1401,138553901154409),(1403,8707921672960638042284),(1404,101167352111263),(1409,6979977264),(1412,1058466322915647686),(1413,128658296356969),(1414,6715398548333900587023),(1416,1288077324264357913),(1421,13355924648408021327914),(1426,21475860509),(1429,1630371791766306890),(1431,1040449725517127830),(1434,1139539913509396685),(1435,1139539913509298381),(1439,21475860533),(1443,1657384043480358991),(1448,127008761258150),(1458,1058469622188753101),(1463,8412557571359201657000),(1465,972895730301067417),(1469,2621629),(1472,3514711),(1477,14020088509201780580381),(1481,916177787583101432530488442964),(1482,3547447),(1484,127008023134391),(1485,14497276114),(1486,1630361895557636173),(1488,127008090284182),(1493,927841585306673206),(1505,1040455771018879144),(1507,120960977158219),(1510,127008090284191),(1512,13651113095329265180691),(1517,127008090284215),(1519,21475860539),(1521,1013428126947156118),(1524,1008923976758140986),(1530,986391685037899935),(1534,9298212923639857995875),(1536,1135036313881682090),(1539,2891824),(1540,120410617364555),(1542,1040445877025063113),(1543,9335115471769533120691),(1546,129207314809039),(1548,1040418382992457758),(1549,1396179110363324438),(1551,1842027226665984034),(1552,1612345298024587305),(1554,1139531116342124698),(1555,10551947485560669921311),(1561,8265123242997524987979),(1565,7896044219949998620695),(1573,282280555275775397087943393303),(1574,93702598165046504173453352),(1575,96768768680078),(1576,203417369329699),(1577,981871040697942032),(1578,109412029908202684592807978),(1581,1135036313881764015),(1588,123315045737123898500644930),(1593,100617260679327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73a014c51b0c81 0x1794284811d040e 0x1b5c4cc40298052 0x200c3d488350fde) (w 0x1754523845108be 0x10e424b84a5077a 0x242401488ff0172 0xd94007812300fa)) (q (w 0xcac15982d906ce 0x22ec1d383f30012 0xc3b780a507de 0xe015830703a6) (w 0xa605280990219 0x43641987510949 0x27dc0008c1b0f09 0x2e540c0807d0ede))) (q (q (w 0x43608684a50866 0x1e4416f876f0301 0xd9c1b282f7021a 0x1f40e982f50012) (w 0xfcc00183070726 0x293a001c029014a 0x2941f980030012 0x2941f988f88007)) (q (w 0x12447d87388053 0x12609882c90ba2 0xf9a01ac0350e6d 0x6401a8049161a) (w 0x3c4d689bd00fa 0xeac18380030992 0x22b44834035814a 0x2941d283f3006a)))) (q (q (q (w 0x218c3c340358056 0x157c28a81f302ca 0x10dc4e986e31506 0x1e143cc87970592) (w 0x10fc00789ad006a 0xeac264802905ee 0xc05283070726 0xfcc00486a68053)) (q (w 0xe00180a50052 0xd8a014c0310d4d 0x2a6a01ac02b0eaa 0xc05283f30012) (w 0x3c02982908007 0x107447840038006 0x20c2007c02b07e2 0x1262c985970aea))) (q (q (w 0x108a052c02b0565 0xac4c4410d8056 0x49601589608247 0x23c20b1c02b1579) (w 0xac33741cf8056 0x49e015812683a7 0x1d0a0f0c02b08e9 0xac4f141f18056)) (q (w 0x90e01586a8840f 0xb92157c02b0d85 0xac53942b38056 0xb7e015896685b3) (w 0x2542172c02b0789 0xac5b742ed8056 0xbd601587fa85e3 0x1bba0bfc02b02fd))))) (q (q (q (q (w 0xac0f743018056 0x7de01581f683df 0x2b2a002c02b0009 0xac0cb43198056) (w 0xc9e01588ac832f 0x10d20c2c02b0309 0xac2d1432b8056 0xe0601588ca86bb)) (q (w 0xe8a015c02b0a69 0x1ad41db806f1202 0x125c00e82bd1192 0x104434a406f87ce) (w 0x15644744383811e 0x6c40b289170fd2 0x23c2d041ff83fe 0x5b410843a39002))) (q (q (w 0xebe150829d0032 0xec636c80031531 0xece14f82a114e1 0xede14f829d134d) (w 0xde21d9c7150765 0xeda1dfc4070e9e 0xecc3f443c58c16 0xfae16087ba87d3)) (q (w 0x7fe3c4803f03fd 0x1a421f7c1030e51 0xa6c1df43f1914a 0x4043a543bf853e) (w 0xf1440143f3810e 0x15416981ce8803 0x106602a82068823 0x2024150829b07e1)))) (q (q (q (w 0x22dc339812687e3 0x130c4aa817d101a 0x21c445c87fe883b 0x22e2211c5b9100a) (w 0x59445c442d82fa 0xa74216880b0422 0xfa41f583f10542 0x2cac2dc880e87d3)) (q (w 0x21c440282a11016 0x10e433d84650d8e 0xa7414d83e90ffe 0x9940e286c8885b) (w 0x79c216817d14ca 0xc437187e90abe 0x1ffc1ab82c90766 0xa8414e829b07d2))) (q (q (w 0x10e433d83eb053e 0x2ec07e876a8767 0xf94216c78907d3 0x10d614f829d076e) (w 0xe8c2d083f30f11 0x10d4401875d1002 0x130c21c869b1702 0xfc41d9841d0fd2)) (q (w 0xfaa1d1c22707d6 0xfc41d984c312ba 0x21c41d188048767 0xa7414d83b30ffe) (w 0x203a1d1c4390cf6 0x5943638b2b0846 0xe8c405821108ca 0xa6c1f884390cf6)))))) (q (q (q (q (q (w 0xe8e1f582a1053a 0xece261841d0eb9 0x161440782771321 0x2bc0a38b51014a) (w 0x12ac22187e903ce 0x130c4178b650c1e 0x2921f9c3a30fa6 0xccc5a8887707ae)) (q (w 0xe8c3e984c3028e 0xfce1f983a907af 0xf5e1f9846b07ad 0x81450c80d103fd) (w 0x7441d787e9027a 0x202c3dd83a30fa6 0x224c59541ff87ae 0x203c4a784c31016))) (q (q (w 0xa8414e81ff0b72 0x7fe1f883a30fa6 0x25041a8837507dd 0xdc4203890a86eb) (w 0x200414f829d0536 0x7fc1df8804875f 0xeac5cc43d79002 0x1e6c1ff88fc87df)) (q (w 0x7fc402829d0536 0x273c3ff41ff87ae 0x1f4c1eb83ab03fe 0x102438641ff8746) (w 0xa7414d880506e2 0x17ec0aa43d78e96 0x1ad421b807d136e 0x1f4c14f829d0536)))) (q (q (q (w 0xfc60ff88030746 0x2cac40484c31015 0x1a6447386c70d22 0x55419880af07ca) (w 0xa7c150829d0536 0x203c1d187d3040a 0x200405181ff1006 0x5561d187d307e2)) (q (w 0xcc61d180a30fa5 0xebc1f8c5b91009 0x1f4a198c1550662 0xcc619883a3027a) (w 0x1f4c19881470cd5 0x21c41f843318746 0x202434886bd0cf6 0xa8414e829b0662))) (q (q (w 0xe8c3e9813d02aa 0x1a2c062842c82ab 0x1fa414f829d0536 0x20140ff880302aa) (w 0x4043c44331877e 0xcc4206874b078a 0x5543f483bf100a 0xcc640081ff1006)) (q (w 0x200c14f829d0e11 0xebe0aa87e903fe 0xc41d780530f11 0xbf434840538ffe) (w 0xabc057880907ca 0xa7414d80a11242 0xe8c3e9829f0542 0xcc43ff81ff1006))))) (q (q (q (q (w 0x28c15740a180a6 0x1a6447386911012 0x14c0508789076e 0xa8414d87ff0662) (w 0x7fc40183a30fa6 0x1002029c1550fd2 0x2860aa87e903fe 0x248440080f907ad)) (q (w 0xf941a280af0ed6 0x20144388675136e 0x1fa414f829d0536 0x14c0ff880302aa) (w 0xe8c3e980a10f12 0x7fc1f4880285fb 0x2843c481550fd2 0xdd434c433185fa))) (q (q (w 0x1e2417e833107ca 0xa7c14e829b0142 0x28602981ff1006 0x1e2414f83e907c9) (w 0xd5c33a89b7076e 0xa6c02980a10062 0x1fa40ff8803053a 0x105447e42fd82aa)) (q (w 0xbf440280f90e96 0xedc05d87890ed6 0xd5c33a89b707ca 0x1fa402980a10062) (w 0xa6c0ff880302aa 0x26d2029c29f053a 0x79c029829f0542 0xa8414d84e880a7)))) (q (q (q (w 0x20244c383ea8143 0x14c11e81290142 0x1ad4051880080a7 0x3b2050c29f0536) (w 0x225c2fb8297054a 0xe8c02987d28177 0x14c03e80a080a7 0x73a029c3a30fa6)) (q (w 0x28616883b10836 0x27f415483ad03a5 0xccc26186e103e2 0x4c57841558b72) (w 0x73e261853f0236 0x130c0aa81b50b9e 0x1abc0e941b58b72 0x2b620e9c5b902aa))) (q (q (w 0x130c0e982ad05aa 0xab43be415582aa 0x6d40aa85190b72 0x30c075415583a6) (w 0x12142da41b5807a 0x222414941d3879e 0x2c4440841ff81d2 0x8742af429b8e9a)) (q (w 0x226c075421d89c6 0x6ec01881c5053b 0xa7e0a1817d122a 0xa8639e810b1095) (w 0x110a152c36900f1 0x111214cc3a50532 0x71c09342a981a6 0xab60be88d911a6))))))) (q (q (q (q (q (q (w 0xbba168c3130691 0x301c45342ef972a 0x6ce02981b285fb 0x7540ec828708a6) (w 0x30606084fc8663 0x7c616b87c703e1 0xb5c370856507f9 0x1f415743459742)) (q (w 0xc340d682ee8693 0xbbe04783e70866 0x101400e80bf0cd1 0xf441f384970d6a) (w 0x16421bac0530732 0xe8e27f84e305ba 0x9621d2c1030e4d 0x16c14b43ad81fe))) (q (q (w 0x250417f81f906ae 0xebe219889708ca 0xf9400e84991439 0x100c17c8659078e) (w 0xede02983990816 0xce218ec31d0149 0x17541b681b50786 0x14c21c84a5147a)) (q (w 0xce416e81f8877f 0x8b21e2c053093e 0xd1c25243c78c6e 0x146c0dd43cf8c26) (w 0x2b411483d887a3 0xf5e08582e2815b 0x17221ecc0530b85 0x14c2e543e980a6)))) (q (q (q (w 0x64e029819287d7 0x19721f8c05308d1 0x14c4cc43f380a6 0x100e02986608803) (w 0x16f2202c0530bfd 0x14c2e0440980a6 0x2ae02980aa8817 0x5c2022c0530089)) (q (w 0x14c30e417180a6 0x106e0298c68881b 0xf0a20ec0530851 0x14c05e43c380a6) (w 0xb8602982e0817b 0x322211c05308b9 0x14c0fe40c980a6 0x10a6029863e83fb))) (q (q (w 0x2c2216c0530c69 0x14c03140b180a6 0x10d602988c680c7 0x25e21b5c05306d5) (w 0x14c43e443b80a6 0xd060298340887f 0x142a229c0531291 0x14c448445780a6)) (q (w 0xce6029833888bb 0x1ba231c0531245 0x7140e0405380a6 0x104400c406f8032) (w 0x10ac1af84168823 0x11a644e803886bf 0x6c205bc0e5016d 0x188c0758295049e))))) (q (q (q (q (w 0x10e421985d5112e 0x23c30f865e8363 0x21945ef87f888e7 0x1d841b7879c88eb) (w 0xeac221436f8f22 0x143c0c7817088fb 0xe3a0c7c2ff1636 0x8b21c7c2db064a)) (q (w 0x1c9a242c5950aaa 0x24a413b84898f82 0x175407986490526 0x4240f1449b8872) (w 0x141c153831483c7 0x13cc488815f09d6 0x5f443381bb098e 0x2400681410dee))) (q (q (w 0x16e424d415f80aa 0x144023803102be 0x1c9c61d82cc82bf 0x15fc3af42a78fd6) (w 0xa9c1e488210e7a 0x13412387c302ca 0x5e448181ba848f 0x1bc4123857c82f3)) (q (w 0x79c0a08179024e 0x2b3411e85b90402 0x11c004814111b6 0x57e0af805500a2) (w 0x260af80091109 0x131c057829f0af9 0x16e40cf8c5b04d2 0x219c02887c3024e)))) (q (q (q (w 0x5f40dd8047023a 0x26e456681410012 0x28c10340098282 0x57e004832c823b) (w 0x8520bcc30313d1 0x9c42c0807303da 0x181c20584050bf2 0x10242e240738266)) (q (w 0xaf44d284388267 0x85626f855a83db 0x1b1210bc21713b5 0xf0c19c424783e6) (w 0x24f40da8187053f 0x11443da88590baa 0xb36010843a854f 0xc3429c846901d5))) (q (q (w 0x2e2181c4390baa 0x19ec1b483530642 0x102419c43158872 0x2fc217835105ba) (w 0x103c200432d836a 0x17540da83c3077e 0x1fb400c43518872 0x101631480188793)) (q (w 0x3e157800f0761 0xff20f0c1e11259 0x620fdc3fb03f6 0x5640cb440b8ce2) (w 0xdca0acc1c10386 0x2adc05241979266 0x10be0ec85c48383 0xd5a234c04f0031)))))) (q (q (q (q (q (w 0x100a1aac3550f4e 0xb941fe43578b9a 0xb5403d42e587f6 0x2a5c1a7407b81ea) (w 0x194c1a8434f892e 0x3cc350800107fb 0xcb41a884968937 0x2e42ea867b089e)) (q (w 0x169c1b884390826 0x128e42887b1103a 0x23b2255c08f0001 0xb842a444ad815e) (w 0x3cc368858f0aea 0x127e24f840f0826 0x2e4c52f84df0979 0x1acc211844f050e))) (q (q (w 0x4642e6865b07e6 0x7ac382822c896f 0x164c0a7845d096e 0x1bb442887b1093e) (w 0x2e5421b8a2701e6 0x103c20983ff0866 0x53e0c88407105a 0x6ca22ec5470b25)) (q (w 0x53c05c845d0af2 0x1ec420782970072 0x3cc376864910a2 0x8c0128210829f) (w 0x5de0bb80188047 0x6222ec8d30031 0xf3c1f3449f91b2 0x132e13b8678879f)))) (q (q (q (w 0x620f4c1e90031 0xab400c42b7856e 0x25d424283de855b 0x1b7a242c89f0c66) (w 0xe3a231c69708c6 0x28f425288170f4a 0x125c1f3801d079e 0xf3421c8b8107be)) (q (w 0x10e44648b81102a 0xf363968018871f 0xb6c13d860d0671 0x28f42528b81084a) (w 0x1a04200427b8872 0x126422d836d092a 0x28f425289751282 0x182219cc2c908ca))) (q (q (w 0x22bc419436d87d2 0x1b942f580ea879f 0x10e434d85d50a82 0x4fe09f8bc287bf) (w 0x101c44087b508c5 0x10d404583ea884b 0x9ee13d83750a82 0x10e413d869b0609)) (q (w 0x270442e87f7018a 0x111a21ac7af1072 0x169c40d44478896 0x10d621a879688b7) (w 0x141224ac37b0949 0x1e3c3ce87990732 0x1fa26ac78d13a6 0x1f44450827b1232))))) (q (q (q (q (w 0x314421c869b0fb6 0x135e1cc8437144e 0x23c32f8375079d 0x289c4138c5109ae) (w 0xe6421c84370baa 0x262c1ca44d7809a 0x136e32f88c289b3 0xe0e3ec83830ee1)) (q (w 0x1f8226fc15913b5 0x9d401c44e18aa6 0xdbe3e2836e89cf 0x5ce04781730fa9) (w 0x85e0a1821709bd 0xd0e05c8343070d 0x3ac03e8031042d 0xe1e21c85d5092e))) (q (q (w 0x1fcc3e8818706a1 0xd4621c893d0ca6 0xd0c22882a70fcd 0x10e42ea80eb092e) (w 0xd461a887f08687 0x100417f87650811 0x17540da87dd0fc6 0x42c39344df8872)) (q (w 0x13ae34a876689d3 0x132276c09b0ec5 0xd22277c08f03e2 0x13a43a443498062) (w 0x52c0b7842c89e3 0xc342d48a5f04e6 0x20743ea807f06e6 0x205c3d287eb118a)))) (q (q (q (w 0x13d62198b9501ca 0x13c62d2874509e1 0x13fe3f58bdf1041 0x1fa1f6c3ed0ff9) (w 0x38a1a4c0010692 0x13b44ac40e3820e 0x75c13988ce89db 0x7f20ebc3e90526)) (q (w 0x125c20b8033041e 0x2202282c03907ce 0xe1a283c7f117d2 0x175433d8019065a) (w 0x169c21c82c10172 0x1fac196c7f106e2 0x142e3f787f30f46 0xf2428cc0c5070d))) (q (q (w 0x1f44c343c9818a 0x50c05187628a3f 0x146628c81808a43 0x148e3f683870031) (w 0x26c29ac1430ec5 0x265c3a88019009a 0x20cc1b885a70582 0x26e28585191026)) (q (w 0x105c45f81eb0661 0xdc418683510072 0x1fac3e887f1081e 0x7ae3f987a3120a) (w 0xefa285c3c30b89 0xbe21dfc49b0826 0x2d1c267858f17a2 0x7e44388c5105c2)))))))) (q (q (q (q (q (q (q (w 0xfec1fb82b50726 0x289c03e804d03aa 0x103c186867b0da2 0x2e44cb83ff0826) (w 0x10e407984370002 0x7e62cd83710b4e 0x7e421c869b0685 0xcc14f41f9818a)) (q (w 0x1cac0ed829d05fa 0x1d342418413020a 0x91c1b985b7078e 0x205c3d287d503e6) (w 0x26c0f580c503f2 0xa7e0ec842c83f3 0x1fc18682f9807a 0x1eac420837304e6))) (q (q (w 0x3140fc88150fb6 0xb9a04dc09b03d6 0x225c0ed875118a6 0x20cc219830d0b4e) (w 0x25ca04dc09b1026 0x148c0f5c0b70f82 0x620fcc09b0fd6 0x78e241838703c6)) (q (w 0x10cc03f88970526 0x7e41e480c501ca 0x42431041f98136 0x1754393810b05c6) (w 0xb9e3e884390f82 0x1ccc1868273053d 0xa7e01b80390e42 0xb8c17ec94509d5)))) (q (q (q (w 0x225c01e829f0216 0x17d4219807f0002 0x26c0fc82e7018a 0x91c3c184828687) (w 0x3141a187d506e6 0x7e604d81f905ce 0xa4c13b85b9107d 0x91e21988970fde)) (q (w 0x246a04dc09b03f2 0x27dc03141f983b6 0xc4026800f0e92 0xcf426e83e706ea) (w 0x17542f187a30fe6 0x3e21988970872 0xb0400c804f042d 0x1c9c061800f00fa))) (q (q (w 0x132007c0f303f2 0xc401d82af04f6 0x125c075801900fa 0x10e42ea800f070e) (w 0x1e8c3f9833d09ba 0xffc1d88be8801f 0x3e00787f080c7 0x132413dc51b137d)) (q (w 0x604030813f009e 0x26c3f7800f0912 0xb9e2f68018801f 0xd0e2198387112e) (w 0xffc20383b10099 0x3a1e3c5b706eb 0x13c148400f8a32 0x7e439781810286))))) (q (q (q (q (w 0x3e007809b01e6 0xd24244c5b70fe1 0x137426b83b107fe 0xd26007809b067a) (w 0x20ca031c0630911 0xd2604d8349078e 0xe642398109016d 0xd8c05082b5009a)) (q (w 0x1f04393838b009e 0xd243e882c10032 0x1d9a1b1c09b001e 0x2840268c27128a) (w 0xe42fb803104ea 0xd8c239c43300fe 0xd8e1a4800f0136 0x28402681090705))) (q (q (w 0x643e0872f009e 0xd241b187ef0582 0x2007c09b001e 0x85c00c409b877e) (w 0xd2644a8402842f 0xcb21b1c4c3129d 0xcb61e487f30f46 0x39419688c50685)) (q (w 0xffc5ed804c865b 0x36440985a7132e 0xcc2196c32d1066 0xe420b840f041e) (w 0x1fcc2d38351061a 0xdc445f87d10f46 0x235425143438fe2 0xfdc326839309be)))) (q (q (q (w 0x61c4cb804d03e2 0x150424883ff077a 0x1f406283710b4e 0x1a6c07986a10002) (w 0x9c421741f18872 0xe418683c304e6 0x7c43d588410fb6 0x421b803d1506)) (q (w 0x3c196834300fe 0x2074182843a83e3 0x13bc04486bb0d36 0x42a084390f82) (w 0x1fac3d2881700fe 0x12c42db8413081e 0x231440a87d50582 0x3c19680e503e2))) (q (q (w 0x1e7c15a849883e3 0x1f413b827507f6 0xffc209840f009a 0x2e419780390cf6) (w 0x1fbc21c85a70962 0x20cc3ec80d90687 0x7c619681f11026 0x7ae29180c503d5)) (q (w 0x231414981e300fd 0x10cc44b81eb0fd6 0x7c412381f101ca 0x171c1b68c4c83c7) (w 0xbfc0ea81d90eca 0x1fe418682930582 0x2e5444b87f30fa2 0x193421985f7036a)))))) (q (q (q (q (q (w 0x1f8a0f5c4371506 0x23c4a5432d87ae 0xee41f586870742 0xbfc46a8a570eca) (w 0x42fa829f065a 0x19340f580c500fe 0x1a6c21985f7036a 0x7ae21b8a830872)) (q (w 0x1caa123c24703e1 0x7ac46887c10216 0x7c40aa81e3048e 0x78e00784dd01ca) (w 0x6020f5c3630301 0x3c0f581f180e2 0x13c03d424783c6 0x55403181e280f7))) (q (q (w 0x262c2db429f801e 0x227c060432d8fb6 0x4a42f881e70d1a 0x13bc0a88c270c7a) (w 0x13406284c3065a 0x554261829f02ae 0x30612381e3001e 0x1d9402685c7121d)) (q (w 0x18402782f70142 0x2e540ea81d90e4e 0xc3401c87c10032 0x1f4416080630866) (w 0x78c00787f30f46 0x1ec11f400f848e 0xffc16085b70032 0x12ac196407b8762)))) (q (q (q (w 0x91c0f1807b009a 0x1d9a03dc00f0182 0x1ea050c94509ce 0x91c0f1800f08e6) (w 0x1ee258804c801f 0x1edc397804f055d 0xcbc3e0801900fa 0x3c3f787d90582)) (q (w 0x1e2007c1e3048e 0x313203cc36908be 0x30630483e31412 0xb045f485210031) (w 0x5463f587f10b4e 0x8b4060806b073d 0x163c25b820f0aba 0x7540ec82e1168e))) (q (q (w 0x103c3688b95144e 0x265c18680390826 0x3cc21984370172 0x1e8c3f982c10912) (w 0x5443e887f106e2 0x3c21384dd0b36 0x307a060c7eb0a12 0xc34324841b167e)) (q (w 0x169c07980b90826 0x1fc41b880c10ffa 0x3063f987a30fd6 0xfc00c827b027d) (w 0xf44222403f8062 0x2bc0e2813f0286 0x148c18680190896 0x3c1b882c10172))))) (q (q (q (q (w 0xf6c3d085f882a3 0xf4161838d0cca 0x9c41f883150932 0x133c2c780390d2a) (w 0x7540ec82e1168e 0x112c32486d10cf6 0x265c209840f061a 0xb0405c80f30872)) (q (w 0x13740a883710b4e 0x3040078509084e 0x6643a641518b36 0x101c276804c82ab) (w 0x2e820ccc1430b6e 0x78e4b58c1b00fa 0x289c2af83930489 0x181425e8c4d0c62))) (q (q (w 0x76413885c50c02 0x192414b829303aa 0x16dc02683ff03c6 0x6643ea81f30962) (w 0x205c3d282c10032 0x30428484dd02a2 0x4fc00c41518b76 0x157c25c813f8582)) (q (w 0x212c3b98c250726 0x9dc13a80af049a 0x3cc32482930a46 0x9c40ec86ca8333) (w 0xa4c18681e384e6 0x1f6c122c1f30582 0x2e545138199048f 0x3cc21984370c92)))) (q (q (q (w 0x5443d58841102a 0x30600784dd0182 0x226417b867d06b1 0x3944a181d10c32) (w 0x2fa4252415186e2 0x54400c83630766 0x130c00787f106e2 0x2bc29141518182)) (q (w 0x9ee36780048333 0x9ec14fc68f0099 0x3c2618b350656 0xbe213dc0c10b76) (w 0xc341f382af83aa 0x7ac3ed84ef0587 0x54413d87ab1082 0x3040f541518182))) (q (q (w 0x7ac3ae807a83d7 0x3042618151102a 0x18a40c040c1801e 0x23c24240c18182) (w 0x24cc28087fc82a3 0x7ae225847108de 0x1fac0f581990889 0x2d403e81fe8333)) (q (w 0xb2c016893307f6 0xc64238846f0056 0x148c41041eb801e 0x2f6c1ff85b90996) (w 0x6640f58445015e 0x2f6a0f5c00f0182 0x3040f5831102c6 0x2d42914163801e))))))) (q (q (q (q (q (q (w 0x280441041eb805a 0x11bc49981eb1522 0x7ae007844b08e2 0x72414d81070905) (w 0x643f684390baa 0x7ac22280af0012 0x3c06081630332 0x6403e853482c7)) (q (w 0x1fac01f82c107ce 0x7440d8419982c6 0x30401f80090032 0x120a01fc19902c6) (w 0x16940e4872b0212 0x66401f80090032 0x1d4499403f8182 0x1f442dc80758072))) (q (q (w 0x58e01f80c10fd6 0x24cc05a8373124d 0xb5c5f14199805a 0x25142d7807d05c6) (w 0x58c2dc80c10332 0x10a20b1c03f0182 0x105c06d819983ea 0x16e44ef849707ce)) (q (w 0x1e8c3f587d1011e 0x23c19741b1884e 0x1340d880a103a3 0x304007803f02c6) (w 0x73c08d8af6807f 0xc440a3833315e2 0x16e41b184c3132a 0x28601f800f0182)))) (q (q (q (w 0x1d63f580750fa1 0x1d44ef832f1289 0x1d7402681730b72 0x3c01f80a10986) (w 0xbb4606403f8182 0xc414e40758632 0x2bc322886f06ca 0x3054222838b05aa)) (q (w 0x30401f831300ea 0xa3c3f8403f801e 0x12443b940758fd6 0x5a2050c523016a) (w 0x1a8405088150906 0x286225807501e6 0x1924350821f0e25 0x277a060c04d01e6))) (q (q (w 0x16bc3b3411b8246 0x17541fd807d091e 0xb2c08d41478872 0x1c4c0cd83ff028e) (w 0x3cc06086490d42 0x112c00780a100ea 0x30610f87f08143 0x11d4248869d1095)) (q (w 0x192435086ff09fe 0x3c050847b01e6 0x4fa050c44b007e 0x307a08dc03f0992) (w 0x1da209fc42304fa 0xa4c393813f020a 0x61c46b81f9061a 0x1e8c3f587f100ea))))) (q (q (q (q (w 0x3cc35086490fe6 0x21c417b82a882c7 0x19ec0728147056a 0x51e2d383ff0872) (w 0x5ce19488f50931 0x6c626784d1168d 0x166c0a380db07e1 0x1a8424883bd084e)) (q (w 0x3cc36881b10b4e 0x36c5ef83f0828f 0x5cc0d8814713be 0x169c1de8407009a) (w 0x3c21381870922 0x1b4435086490992 0xfc21c867b01e6 0xa5c0f981e2828f))) (q (q (w 0x1e943ea82c102d2 0x3cc3248147102e 0x51e26e82c90c66 0xc340f981e30525) (w 0x1eac420824682e7 0x19243198163028e 0x137408d80f30592 0x103c22940a18142)) (q (w 0x1e603c81870806 0xfc264816b0141 0x101c0a8832c828f 0x7cc48741518592) (w 0x51c03181510fb6 0x55c02682c90c66 0x286050803f0992 0x250c00c81430ce1)))) (q (q (q (w 0x3941d584410062 0x1fc41b886670fd6 0x3c050803f0fd6 0x23b42b2851e828f) (w 0xe1c22580af0886 0xfbc0268407147a 0x2840078181129e 0x11ec5e3821082a3)) (q (w 0x2d41498773049e 0x3cc1c38649015e 0x16ec423894f0972 0x5440b1c2c10032) (w 0x51e01f800f028e 0x1f405782f50099 0x1f4417587ed05de 0x21ec244416b8fd6))) (q (q (w 0x1f920e7c0a1001e 0x2a4197807d04ae 0x1340e884d883c7 0x28400781cf03c6) (w 0x12e40bc41cf828e 0x9c408c875d07d2 0x764044804d1506 0x74421b803903aa)) (q (w 0x20543ed830d0586 0x211c3f887ab1082 0x28401f800f039e 0x12b424b4147828e) (w 0x5440b187f0839f 0xd7a0a8c00f007e 0xeac1ff8b2f00fa 0x272a0b1c3b10152)))))) (q (q (q (q (q (w 0xffc057870f06ce 0x1320f1c07d0762 0x1fc43ed816303a2 0x66c317822e82c7) (w 0x11f4534844b0252 0x2cbc03e81e305d2 0xec405483ab07fe 0xd9c07a87248153)) (q (w 0x101c07984a503f2 0x51c0a880a9009a 0x73a07ac00f0142 0x73e047819b880e) (w 0x51c054804d01ea 0x58c00780a102a2 0x3c0508151028e 0x11602284968143))) (q (q (w 0x12054c5b90141 0x16235846d0056 0x11c407ac9330525 0x261a0a3c0f30c92) (w 0x19c42b280310562 0xe1c4a780af0886 0x51c05041518286 0xb9a0a3c0a9001e)) (q (w 0x51c07981510c92 0x46e007811b007e 0x125c3d181990fd5 0x36c2d7841707ce) (w 0x5460c187e6828f 0x3d44a28571028d 0x109c07986490152 0x3d608d80a1001e)))) (q (q (q (w 0x2cfc14181d90269 0x1ff418682931162 0x1fcc3d187d102d6 0x192407a800f09ba) (w 0x4d6054811b01e6 0x1f417184210fc9 0x25140e8832f009a 0x3d4054813513be)) (q (w 0x3d608d80a1001e 0x277a09ac1ef10a9 0x46c05480a1128a 0x1fe40c187fc8237) (w 0x51e016893309ce 0x13405080e307d9 0x51c26480f502ae 0x23c197803f0152))) (q (q (w 0x13240ab804d0236 0x4d2054c03f01ea 0x10ea002c3b1000a 0x141420b801d00da) (w 0x1e8c17783e7092e 0x23c197808f067a 0x2a408d8005009a 0x1607a80a1001e)) (q (w 0x1fbc3f5839b0fe1 0x763368832801f 0x2382050c8850031 0x1dd404d40a98a22) (w 0x139c24181130ee2 0x3c3898a810b52 0x1a6c0798649016e 0x3e21985d70872))))) (q (q (q (q (w 0x308420b81890bf9 0xd44186829318aa 0x1fac3fc87f71302 0x89c3f787f30f46) (w 0xb242e880f30c92 0x36c00284371506 0x13d4409400f801e 0xfcc21182a481eb)) (q (w 0x46e13e81190b9a 0x1dca09ac1bd0031 0x51e05780b502b6 0x249420785790661) (w 0x56e244830d0526 0x1fbc07986490dda 0x58e3f987a30fe2 0x118a0b5c59b000a))) (q (q (w 0x101c06c85a70f4a 0x1b8c0268827132e 0xdc40c940d98592 0xe542488187081e) (w 0x5d43f087d50fba 0x166c160801901b2 0x1407986d10d42 0x2f40d885c48307)) (q (w 0x16a20ccc0e5118a 0x52c0cc80eb0372 0x9c413981290222 0xc34149822b038a) (w 0x60c0f982c10032 0x175407986d10c92 0x60e16486330872 0xe6449a82bd076d)))) (q (q (q (w 0x92c1c641998116 0x16a418685790312 0x1340ba87db123a 0x40da80190332) (w 0x2104422881501de 0x60c41983cf0f56 0x3cc376864901ca 0x1a6c5c0867b0baa)) (q (w 0x1416486330872 0x60e04583de81df 0x25da0c4c1af00f5 0x11342ab85550746) (w 0x7c29b83e50926 0x1a6c07986ed0042 0x66616485d10872 0x1d942ed862d0611))) (q (q (w 0x664160843b0086 0x42a081f90306 0x1f6445084f900fe 0x3cc3f087dd0f42) (w 0x20d42e24183800a 0x4d20ccc0c5017a 0x3ac2d48031035a 0x4a4088814b0332)) (q (w 0x8ac0e2827104e6 0x60c0f9830d0526 0x175407986490312 0xcf416486330872) (w 0x273429c830c826b 0xb242e882e5056a 0xc842f541838062 0x62636e89a90116))))))))) (q (q (q (q (q (q (q (q (w 0x1f40c481830099 0x1eac422807f0002 0xcf409a8833079e 0x1421c869b01de) (w 0x64a09ac16b0a12 0x5ae368840f0826 0x1fcc07980750b4e 0x14242cd87eb06e2)) (q (w 0x11fa0c4c0050fee 0x7e42a4872706ce 0x147429380f30da2 0x13e40c48a150626) (w 0x1409a84c70fee 0xe3c04281548313 0x13414f84071036 0x5cc3f0415582ea))) (q (q (w 0x3cc324884d0f5e 0x64a0b9c2c90c66 0x169c2488187081e 0x64a0d6c1b106e2) (w 0x103c20981b30682 0xc3414985b704e2 0x13e443981ad102e 0xb0400c815502e6)) (q (w 0x1a8432485090b36 0xb242e880f30da2 0x265a0aac0050312 0x5d460a804d06ce) (w 0x6120dcc4c7142a 0x1cdc2d4804f015e 0xd9c60a404f8fc2 0x13e40f1c549030b)))) (q (q (q (w 0x5940fc81b9009e 0xc4c28e85250a4e 0x3cc3688155142a 0x1409a84c70312) (w 0x1ad407381ec809f 0x3094222839305ee 0x2bc05a877308f6 0xdac2a44155857a)) (q (w 0x9bc2da8c1f0a4e 0x11ec2b985790aee 0x1c4c48e830d0526 0x13e442087ab102a) (w 0x1b443248135108a 0x1402780f30dda 0x147429381e28313 0x13e436881890626))) (q (q (w 0x131c027884501e6 0x602027c135000a 0x1f4206cc0d902ea 0x3e027859b001e) (w 0x100c03983c30089 0x7640bc8b9d0802 0x103c25d811103aa 0x12440b988fb061a)) (q (w 0x3c07781b10b4e 0x36416080f5030e 0x174407986d10d42 0x13c21b8a830592) (w 0x180c21a400f800a 0x1b8c0d7804d104e 0x1402780e50592 0x1fba022c00f067a))))) (q (q (q (q (w 0x19243f987a302b6 0xa206cc0f30dda 0x264c4ab8691056a 0xb242e880e50fc2) (w 0x14027800f008a 0x3ac0b7843a8053 0x2240a781990b52 0x7642db82710222)) (q (w 0xa4c115822d03aa 0xa40f9830d0582 0x3c19e80d903f2 0x175407986490b36) (w 0x13c16486330872 0xe5c200400f800a 0xae45ce87650812 0x74619817911aa))) (q (q (w 0x20cc21c869b102a 0x1a9c42087ab108e 0x1a4403f82b50062 0x20cc1e787f1108a) (w 0xb242e8800f11ca 0x1402784371506 0x760ba8018801f 0x166406d857707e1)) (q (w 0xc941bd845b0796 0x87c4cb840701a6 0x640ba804d10ae 0x1a842cd80e50582) (w 0x1402780f30dda 0xfc2014c00f084e 0x308420781d50236 0x61c5ce830d0526)))) (q (q (q (w 0x1fac03a87d1120a 0x1e8c3fc87f71302 0x3cc35086490fe6 0x1ca022c2c90ba2) (w 0x5e45ce81d503b2 0x61c1b884911606 0x1f543ee899311f6 0x2a0c07986a10fc6)) (q (w 0xb242e884f910e6 0x53c25d821c80e7 0x16dc026807d07fe 0x7cc258822d00eb) (w 0x1140b984f900e6 0x18cc2cd80290582 0x2a0c16486e30ba2 0x109c002804f086e))) (q (q (w 0x28ec15f4029801e 0x249420981d50426 0x308418682930962 0x26043e884890a5e) (w 0x19243f987a30fee 0xb242e880f30dda 0x1ebc12287e0808b 0x18cc0798649109a)) (q (w 0x2e7447540738592 0x265c05c83b50826 0xcf41b38327094a 0x9c401d819481a7) (w 0x1ee201dc12d0422 0x264c34882b501a6 0x2a0c3f187dd0e4a 0x1cc07981f9086e)))))) (q (q (q (q (q (w 0x34e00282c90ba2 0x7cc2588075065d 0x11403984f901a6 0x1744014833d03e2) (w 0x1402782c90dc6 0x14540e281bc8053 0xd1c1a580190a9e 0x3cc36888150582)) (q (w 0xec0e440458062 0x3cc3688a3102da 0xc4022833d0816 0x23ec44680eb0252) (w 0x1eac42281470d22 0xa447288470fe2 0x1b8c541800f084e 0xb2421b85d50ba2))) (q (q (w 0x3e002804f0872 0x9cc00f824b0a15 0x1f9c149825b04e2 0xc4026811d061a) (w 0x1ed44948001084a 0x39441f8a4710b2 0x175407986a10c92 0x175c16486330872)) (q (w 0x15d421840018866 0xee3fb802989f2 0x6fc50a40458ffa 0x6b44108001066e) (w 0x218407986a10da2 0x60228509098e 0x114000827702d1 0x212a000c00f000a)))) (q (q (q (w 0x1400088450052 0x1c400c4001801e 0x20c45b982208053 0x13e579859707fe) (w 0x12403e83931255 0x7cc20b855f0b6e 0x1a4415a804f0fce 0x218443284bb15e6)) (q (w 0x1b8c2e880f30dda 0x19245ef80498592 0x3c002804501e6 0x1afc42540018002) (w 0x3c00087f1008b 0x1cda007c5b90003 0x31a027c7c10212 0x401c89330f82))) (q (q (w 0x14ac2a44001801e 0x1afc01d400f863e 0x1fc2000c001000a 0x84c198403b8b72) (w 0x103c1868293124a 0x1fdc3d187f30aa6 0x3cc37686490fde 0x1d6523803b000a)) (q (w 0x664063c12f0455 0xa4c0c88271049a 0x192406287a9061a 0x34e164863301e6) (w 0x100445980f10639 0x104c3a8804d012e 0x2f42a98407081e 0x34c45088350f52))))) (q (q (q (q (w 0xf3a05ec0c51072 0x291c03a80bd0b72 0x1faa03ac001000a 0x9b422583010922) (w 0xffc5f4847d0e02 0xec3fe849d0aa6 0x1ff43fb80f30d42 0x1dca01dc001000a)) (q (w 0x1d9a05ec461184a 0x7443ed40c583a2 0xe4c3a2804c81a7 0x11c43af844308fa) (w 0x1db206cc84b020e 0x28f424883ff0e06 0x11f461282df0896 0x3be07986a10756))) (q (q (w 0xb6c1f883c10855 0xc94221839306f2 0x265c10f83cb0896 0x109c077804d080e) (w 0x3cc37686a1016a 0x2bc01d84391702 0x2052077c00100ea 0x16e44228155060e)) (q (w 0x41d5804d000a 0x3c605780b5017a 0x31406981d11289 0x2f41d5804d01e2) (w 0x2bc01d80b501de 0x88205ec00100ea 0x12742a981f90a76 0x39c02940c590c2)))) (q (q (q (w 0x31406c40ef83da 0x10e45c080bd0efe 0x1d401d80b501e6 0xee0578001000a) (w 0x73203ac0a305e9 0x24940ec81d50426 0x1bb418680390aa6 0x1e8c3f9800101e6)) (q (w 0x56205ac0050fee 0x5042c4823b0402 0x31600c80bd8146 0x1cda06cc2af0619) (w 0x3c642287590216 0x1f643f188c10fa9 0xce01981d681eb 0x2f600c80310179))) (q (q (w 0x46e0bd814102b1 0x8f2096c5b91029 0x46e0a0811b0402 0x125c03e82c10032) (w 0x10e42ea80eb0062 0x20e2097c03b0002 0x6c43d787e10136 0x3cc36886a1035a)) (q (w 0x103c20983488137 0x154c2a08039061a 0x206c40988170f4a 0xbf43ed409b8136) (w 0x21cc42080d8826b 0x128407884f90b72 0x175407582c90ba2 0x4b424b80830872))))))) (q (q (q (q (q (q (w 0x3660798649026a 0x1a6c46a83710685 0xc14216412d8872 0x204c40b87a503b2) (w 0xc341498191025a 0x19241f0839301ea 0x1754075869b01e6 0x26c28484c50872)) (q (w 0x4002812f01b2 0x81a04dc03b016a 0x3ac018849700fa 0x26c03d84390baa) (w 0x60c422407b8076 0x49a06cc5b900fa 0x2340c086830d9a 0x21043a980330e62))) (q (q (w 0xc407986490f56 0x22c042807d0b72 0x175407580d9009a 0x1ec0f884970872) (w 0xec05a8001000a 0x106400c40858136 0x36620384e0811b 0x1f8404187c101e1)) (q (w 0x7c24940f1892e 0x2243e082290876 0xb9415a89cd1226 0xc403e833d034e) (w 0x175407584f910e6 0xb242e884970872 0x862078c0f10302 0x34c3ee87a10066)))) (q (q (q (w 0x1340d1865f0116 0x1754075807b01e2 0x3cc21c84970c92 0x14072809b010a) (w 0x1a1a03dc0b50076 0x2f2042c3a107d6 0x60c41f807f0356 0x125c03e883f00fe)) (q (w 0x401d80b510c2 0xa8204dc07b000a 0x271c04586030066 0x2164072809b009a) (w 0x2d441f807f0f6a 0x10e42ea80f30c92 0x1403d8861092e 0x14ec3af409b8076))) (q (q (w 0x224041877f0066 0x192404d87e709ce 0x20fc03f80f3092e 0xec03d88590f6a) (w 0xbcc3f2407b816a 0x26e1d589ce80ff 0x1f44047807f0099 0x1f400080050fee)) (q (w 0x145c0e981c080ff 0xb64137814d0622 0x2adc14984c50246 0x2d61d5875d0fca) (w 0x180c01982190fb5 0x251c04587dd0f42 0x2d402681a30cbe 0x403d80e500fe))))) (q (q (q (q (w 0x3ac03e80f30c92 0x4bc24b84390baa 0x432019c03b000a 0x1f9455b84c503c2) (w 0x1343af83ab0eba 0x139c04780830efe 0x1f401987fd0fce 0x4002812f092e)) (q (w 0x1e6a019c07b0076 0x1ee49d803b87fe 0x6203fc185046d 0xc408e40098012) (w 0xfac03c40b581d6 0x2f6160800880f3 0x1a8403c80d3879e 0x1fbc07980c3017e))) (q (q (w 0x3c635f87f30f46 0x34c06bc0d70c95 0x39407888c50fde 0xc408d40d38d7e) (w 0x175403e801901d6 0x3c621c84970fda 0x3c2023c0470031 0x3c6000803301a6)) (q (w 0x1fac21c85d50169 0xcc07886bf01a6 0x7640558118816b 0x1fcc3d187ef0506) (w 0x2cfc1868bdf0526 0x24ca069c0f30c92 0xd4414982e3020e 0x19243d187ef0fa2)))) (q (q (q (w 0x2f7c019859b01e6 0x34c24b80f30c92 0x1fc2078c033016a 0xd841b3817f117e) (w 0x1d2445980a5061e 0xb143f787d10106 0x13fc5ef807d05ca 0x125c075803101e2)) (q (w 0x10e432485d501a6 0xcc2cd80b501e6 0x20400c40b58002 0x34e3f680088103) (w 0x1a843f780bd0a0d 0xcc05a86bf01e6 0x243c06181fc817b 0x43f787d10cbe))) (q (q (w 0x2cfc05e8bdf01e3 0xb2432485d50c66 0x2d402680f30872 0x76424640b58066) (w 0x14a4517887f03aa 0x1fe43fb87f30582 0x3cc3248b3f0da2 0x25ca05ec7ef0186)) (q (w 0xf3c2948a2f03b6 0x2dc05e88c501ae 0x1fe43f787f701ca 0x21205ec0f30da2) (w 0x295c3b283e508aa 0x3ac34d803d05fe 0x1faa042c4390baa 0x3ac03e80850306)))))) (q (q (q (q (q (w 0x10e42ea80bd092e 0x1e8c3fb87ef0ff2 0x405a8033000a 0x21601986bf07aa) (w 0x7b407380e31191 0xbdc03040bd85fe 0x76c24687270a26 0x28bc00c81d503b2)) (q (w 0x2f446285291462 0x1b4407280b70186 0x192459f87ef0fe6 0x41c3b440b781e6) (w 0x2f6588874908b2 0x1fac2948a310051 0x1fe428380b7017a 0x1a8402687f70fde))) (q (q (w 0x10e42ea80f30da2 0x21421b8a830d7e 0x21605a8033000a 0x2d604985c70459) (w 0xf0c0fe80c70b89 0x2d606180bf016a 0x114434483ff069d 0x2dc08387f0816f)) (q (w 0x2d424b80830e92 0x2cfc14989330506 0x1e8c3fb87ef0fa2 0x192416486330fe6) (w 0xcc2cd800501e6 0x19245ef8001010a 0x3c205ac03301e6 0x2d40268bdf167e)))) (q (q (q (w 0xb2432485d50c66 0xcc04280f30872 0x6406f8898810b 0x1fac584840d00e2) (w 0xde449a82b50576 0x112c1b384430726 0x1fc45f480c1132e 0x10cc3fb87a30fe6)) (q (w 0x2cfc21c8b810d42 0x13405780f30c92 0x19c59280c8816b 0x109c0778053004a) (w 0x57a029c0f30c92 0xc4c22284711266 0xe4c278801880cf 0x131431d864300e2))) (q (q (w 0x2d402987eb00ce 0x166c0578075009a 0x1e8c00080850066 0x1421c8b810fee) (w 0x26c4a180c480cf 0xf403c40758062 0x1fcc03f87eb00f3 0xe04092407f8f46)) (q (w 0x1fc406987eb000e 0xc407986a100fe 0x3ac03a804d0116 0x125c07284390baa) (w 0x107406f830c800f 0x1fe0798649167e 0x1fcc03c80710fd5 0x16c27440718f46))))) (q (q (q (q (w 0x14a427c8a2f094e 0x1fc00c80710fe2 0x30ec04580070ff2 0x125c0758075009a) (w 0x1a8436885d500ce 0x401980f30872 0x1e8c3f980e5010a 0x62003c0050fee)) (q (w 0x1afc003405b82f6 0x1b421440078066 0x121c06d841707ce 0x1f43e887a30b36) (w 0x220c29740678fd6 0x1c0414982b50c92 0x19c238802b1266 0x12e426282d10532))) (q (q (w 0x1d7417a847d1572 0xcc2cd80050756 0x1c0008085084e 0x24c2e34067815e) (w 0x105c319828300da 0x13404782c90072 0x1fcc000803300ce 0x1f4400287f70f46)) (q (w 0x1b624b8067800e 0x14cc42a84790ed1 0x108408687f10622 0x20c3f2874907fe) (w 0x1d74262806d00fa 0x2140198001000a 0x132000c0070fa2 0x1f4403380010f9e)))) (q (q (q (w 0x601986bf000e 0x2e2003c0550239 0xce07985a702d6 0x19e15183250325) (w 0x1faa036c1d9052d 0xec2d3407186e2 0x1d635f88648077 0x1e600c81c50415)) (q (w 0x218203fc61106c9 0x10a041c839016e 0x177420d8491114e 0x144a021c3d907d6) (w 0x20d40218021003e 0x1a8429480b709f6 0x10dc54180f30da2 0x10e21c85d501d6))) (q (q (w 0x19e1bb80670171 0x1252042c98b09c1 0x2abc11840938826 0x26e164863307ce) (w 0x19e07986d100cd 0xf4075802506b1 0xf62f987d4804b 0x2d619d83ad0171)) (q (w 0x265a05bc9f71209 0x1f1439140bd8f8a 0x87c3478930817f 0x113404989768183) (w 0x204c25d84f9089e 0xb242e8881b102e 0x206c548810e8187 0xf143068466818b)))))))) (q (q (q (q (q (q (w 0x19ec3c7835b018f 0x1e3a064c7930872 0x24f4228804d00f6 0x10e405c8033132e) (w 0x142460c87970f26 0x34e43d85a680f7 0xaf435884bf0421 0x87c19c840d067e)) (q (w 0x24f40c38997080e 0x21e41c840d78872 0x36e18980571562 0x107a06fcab10031) (w 0x302410840e38f8a 0xb24371855f0726 0x297c10a859281cb 0xd5a073c1f30aea))) (q (q (w 0x1f410e40ef85ba 0x2e544e981f31836 0xb2437185d10866 0x2b0c1d7883e81e3) (w 0x62086c73d1042 0x15400c410f82fa 0x46e0a2801880ab 0x6208ec1390031)) (q (w 0x6ec00c405180a2 0x4b60e180188247 0x62097c1430031 0x15c00c404b8096) (w 0x4d609d801880af 0x6209cc1df0031 0x2b5400c413b83ba 0x50e53e80188283)))) (q (q (q (w 0x620a2ca7f0031 0x25c400c41478486 0x53e2458018829b 0x620aac6f70031) (w 0x245400c415b8c2a 0x186030801882bf 0x620b4c9ab0031 0x1a8c00c416b95f2)) (q (w 0x5be1e9801882db 0x620b9cc4f0031 0x190400c4175929e 0x5f60d38a1482f7) (w 0x620bfc1f70031 0xeec00c41818466 0x6162c380188307 0x620c4c53d0031))) (q (q (w 0x24dc00c41919436 0x4de09b80188327 0x620cac9a10031 0x316c00c419986ba) (w 0x69e1a680188347 0x620d5c5e50031 0x32c00c40918122 0x6be1ee80188197)) (q (w 0x6205dc0bb0031 0x26c00c415982b2 0x1fe03f80188137 0x62003c0070031) (w 0x84c08c401981b6 0xa4c03383f303aa 0x104c14b806d0b26 0x154c32486ed081e))))) (q (q (q (q (w 0x13e43c9878101e6 0x43c887970b36 0x1afc3ce40678a12 0x4033878701b7) (w 0x17c00981aa80cf 0x5f400c80df0282 0x662638b370626 0x4a409880570c35)) (q (w 0x1cc5ca81c50456 0x7cc1138433061a 0x642cd806702c6 0x4a4037401980ce) (w 0x2e5452f805f861a 0x37e02b806f8866 0x1fdc03880330fd5 0x1caa038c7f30fe2))) (q (q (w 0x76c26987310066 0x1bc025825911e6 0x89c160830d00e6 0x3cc376859b0a12) (w 0x166c033850900e2 0x1a144fb40198032 0x3cc2a9803383f2 0x132038c7f70fe2)) (q (w 0x16dc25883ff002e 0x9c40b3401780ce 0xe437681d903aa 0x2234098c0f3061a) (w 0x140a0a0c7ab1082 0xffc04f83fb00a2 0x12c418685b7009a 0x58e13a802c813f)))) (q (q (q (w 0x1fc20b3c09f00cd 0x166c00c81670282 0x5c02240198582 0x5e033801900e2) (w 0x212c41081ad10c1 0x3cc13b86a10da2 0x142400b80710072 0xaac00bc01900ce)) (q (w 0xe9200cc0010f0e 0x16e400b404583b6 0xe407e893280cf 0x19c00c80170283) (w 0x21c07f8748802f 0x186c3938129045e 0x2e5418681c503b6 0x13342ad40198866))) (q (q (w 0x12c393406789a6 0x66186801903b6 0x1e420b3c4b10f21 0xffc0a3817d8b6e) (w 0x37c0b341478762 0x5c01f8063009a 0x18e00b803f028e 0x1fc405b87c10d09)) (q (w 0x37e01f8787016f 0x9d418581050ec1 0x1e4401c817d0afa 0x186a082c017007e) (w 0x46c02881810f7a 0x18c06f8105179a 0x265c11f4105802e 0x1ba0a3c06304b2)))))) (q (q (q (q (w 0x37c0b381470096 0x13400b803f00c6 0xaac3c3404b820a 0xc3201fc017007e) (w 0x16e40a04045808a 0xfe025803f00c7 0x9c40a581110d95 0xe41868a5f04e6)) (q (w 0x1b8c0338433172a 0xfa025c1f30592 0x130c0f4403f8582 0x5e1608017007e) (w 0x3c201fc0010f0d 0x5f402683ff09f2 0x43cb878702ce 0x1c6038806f802e))) (q (q (w 0x2bc066816306e5 0x8c403e816901bf 0x10cc5ca840b0252 0x3c602b81f3002e) (w 0x16a4057801102d1 0x4160ca81650d4e 0x3c600b805701e2 0x211c40e81ad10b9)) (q (w 0x51e07986d10d42 0x157c1c980df0885 0x37e0f982c90dc6 0x112c23d80b50e25) (w 0x51c03984bb01be 0x166c0798649044e 0x5c037807101e2 0x754138813281bf)))) (q (w 0xc3401c811100d6 0x10cc5ca8a5f1836 0xb2437181f300ce 0x5e4079864900da) (w 0x1b8c2af80c30223 0x10dc54181f30592 0x12c411380730976 0xb5816a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,14161666199),(2,15503671327),(3,118211393019950),(4,129207717257262),(7,13578434000146190319693),(11,15772106807),(12,6862904915593353682990),(13,12215115830),(14,968376186747904046),(17,58830448975883),(18,12323713124063024242699),(19,13577731479838690959414),(20,1053956124741918766),(21,1013431426891849943),(22,1277980),(23,856730678146176996341057290266),(25,15200954873685046140986),(26,68010157995617108115374222),(27,7600878292668978028559),(28,60),(29,986406523545329743),(30,579418204780585605598378639391),(31,12483543098),(32,14497276047),(33,296761949493011210512431552478759276986386),(34,123707541676090),(35,9731956782),(36,623992510446790262756242890811),(37,517970036200497198),(38,1753174),(39,126458937974886),(40,10671480878),(41,36390151968093990486555776143977603099),(42,13892706350),(43,113810124955694),(44,517973337956999210),(45,101167351906350),(46,8080637785668265959539),(47,9529835559),(48,1013423729169014830),(49,15101018271),(50,9297870661063897899023),(51,203417369485362),(54,2621481),(55,8486511182488110260279),(56,8486511182485224112183),(57,1035927977571696699),(58,138554169442363),(59,10183021592041931055122),(60,127003324194862),(61,71030221586950445435838494),(63,932356184949768238),(64,113811735838766),(65,623991301078208245865556205594),(66,1035951073960312886),(70,118211392749614),(72,69823841746828046554710062),(73,794697),(74,114363102470286),(77,6493501639416145502230),(79,10671104046),(80,837770146072125486),(82,14228750536),(83,68726725247035),(84,579425459663894030720105799722),(85,1824007879146070043),(86,6936868843000473018281953585455155),(88,15090724700481619468302),(89,1139531115805499549),(90,38219848678371671994877958653030654007),(91,1008919578712203322),(92,6510313552),(93,1950149901203791894),(94,927828391167189022),(95,76170591758964638954037278),(96,12987642854858214350935),(98,916151799884247203722090364978),(99,30510039908002542827154213493213548028575454150728),(100,21376892442267331404174018281321159004933319098398),(101,118210050646062),(105,120404174446671),(107,2535583483127871330100803462094890),(108,1035927976363614262),(109,138549068783646),(111,626467181378157995879075078190),(113,8265069173413046321182),(114,66194370739048437453832234),(115,931042746618464658804976345143),(116,157232243359766),(117,157232243359758),(118,157232243326990),(119,2028461339082406276874237492133922),(120,62568774069988046374625326),(121,413),(122,856725237389638863758578597914),(130,4746623651679397174250385212629038),(134,623991301078167736560466616407),(135,129205167022126),(136,896303349007973869788099731511),(139,199018853261347),(140,14905419600110310195234),(141,15503515694),(142,11342766126),(143,68010010345069779467100183),(144,8744810645413869043827),(145,96768433111086),(146,123709286916303),(147,12081004712),(149,563013182521401386),(150,93469629595694),(151,127005875298350),(152,4575305997818805051426),(154,127004935774254),(155,8670811988390463815726),(156,97318121644078),(157,97318390079534),(158,102816619053134),(159,247617327739620400158852005917),(160,138553566118047),(161,103915459821614),(162,93469830922286),(163,8634112177569493123178),(166,8634058125027579256878),(167,11812552750),(168,9297978731510895181878),(169,127006882013353),(170,8670987648019868377134),(171,127008761372879),(172,833264898251276334),(173,100617260572718),(175,1058448727910498350),(176,1908873),(179,123155906224158),(180,932332544376094766),(181,101167351980078),(182,936862535235395630),(183,128104447197230),(184,2140029502325308669962),(185,96768365805614),(186,127008761110574),(187,102815948431406),(189,113810863341614),(190,123155906232350),(191,6936818037214422122542),(192,127558852730926),(193,1058449279075696686),(194,87421510426670),(195,193520556695625),(196,113811266019374),(199,7342497225312352008643822783447050),(200,96768365830190),(201,1058455326389551150),(202,8634058125025700208686),(203,76169189527141825707958298),(204,6752305562130656182318),(205,986341650546810902),(206,130307833036971),(209,1135036313881763886),(210,13872987489003837259830),(211,102816619421742),(212,491568),(213,113811265994798),(215,15503450158),(216,202316918300751),(217,30226724573093377717182498),(218,1288079526508879883),(219,981904030208155763),(227,102816485294234),(229,1139531114798727325),(231,986341650547007519),(244,15503999022),(252,3375121),(253,981902929555538035),(256,100617462112370),(257,102816485367922),(258,102816619585650),(259,118211392749710),(260,134702389682291),(264,58830449360938),(267,1040432129304018990),(269,123155503587415),(270,61484056442545548688442607980019204146),(271,193520556802135),(273,138554908508349),(274,123159664853081),(282,13577839589316270612497),(284,109417084888092659004588074),(296,10201727000),(297,1135035763991093344),(298,118209782366254),(300,123159127916625),(303,60152678555913023355153157013407359072),(310,1139531116678127770),(316,1017933376915914866),(323,2515266397298923014271456770277404),(328,1360014),(339,8701777671066249073455387914788887),(341,123705661808670),(342,1058448727105191982),(345,986402131404865678),(347,21476229166),(352,47),(355,1139531114798792861),(356,420),(358,23576820701280601104318479),(359,123709756661965),(369,1013393482733314071),(376,842273747646120104),(384,76472638732920062094139546),(385,102816282894367),(387,1695927),(389,711652310518538270),(390,48),(395,1053962723422486682),(401,896344759403363218228358414410),(410,9298212975317508284491),(418,1040449723436286066),(425,1504246261309063182),(426,100953939662616411580710926),(429,8634058098081557733406),(439,76170591704895055012306974),(442,127007485337689),(446,1008892088639234076),(447,1024029),(450,1441238752647159838),(452,1017933926738837618),(458,1008919578443186230),(465,13873563895874768879689),(467,118211795902578),(468,120410819158130),(469,120410953375858),(471,481935193209880593),(481,14351814606019314769930),(483,15503843425),(486,175937632559150),(498,1558295504352788506),(499,2080555022),(504,307039356319764441765379637276),(510,58488060295684537173479764579749978135),(512,1747451636638908488),(514,15503843374),(516,213857293451274),(520,977399330868158510),(529,15052993577442286829597),(537,432),(539,416),(540,428),(541,23575750736072334194630666),(542,86446830142529673938944026),(543,130870426222777471049392157),(547,986399379404070995),(548,794649),(555,2170460491344405912926766057537546),(557,1035941170838773848),(558,842268248410013742),(561,284756435760206055206260326431),(562,424),(564,113809185431598),(571,12214255646),(574,990912328974418034),(576,1139531116141191322),(580,123157785280570),(584,193520556802127),(587,2080587798),(591,1058448728111824942),(592,1288072926217846801),(593,70729760983449067978154015),(594,6510280784),(596,1062978719843835950),(601,1288059732078313497),(602,8634062633025789968498),(608,68727262109773),(610,15705358563),(611,15436898419),(612,15705333875),(618,5111746641952959591896167779786782),(620,1008923978101080118),(621,57494912166266088324436146942078345242),(624,126456051728438),(638,134155586650226),(646,517972787932512298),(648,69521277926230652866912298),(664,111829881547431942942285874),(665,68725987016733),(672,53332421484570),(677,113644783112542010357768220),(680,206716575572072),(681,843864),(689,134704335839346),(690,124808731189362),(691,134155586912370),(701,61057653792546199668441134),(702,10604380190),(705,1585335794821423133),(709,76473265944736565080514675),(718,563013181917323351),(723,6510280783),(725,846779546565165170),(729,1139532214310420634),(731,794712),(735,238050106335263),(746,3514655),(763,3547423),(769,6913007703),(775,1017928977057505394),(781,96768164479022),(786,104576695564619044209549341),(796,119861197004915),(801,1135031365140103282),(803,70729761325728686972256298),(806,1630431714076123171),(808,1288077325875011598),(811,114910844780712),(815,1288077325875011610),(817,396364600662482975),(829,3514703),(840,196819494387782),(842,21475319837),(845,3514715),(846,1711436585595920476),(851,1053962173465280654),(853,3652689537967054798858),(858,47834259308566),(859,1666430276807319634),(864,1450044),(867,3481963),(868,1548336),(871,1139534964968824946),(881,3449203),(883,932341891298746414),(885,124259109585010),(888,12282306713),(892,1139535512979595432),(899,130305953980587),(925,1040433780786192499),(930,1540278906819698713),(941,1135033560404377661),(946,50032745373715),(973,120411020517490),(985,1099002568590942322),(987,8043744286519219970071),(992,17),(994,927828391167139870),(996,311),(997,8338910223695779127410),(999,47832447049754),(1010,986407080079573106),(1039,6936818044912748806259),(1041,886435798775263908915116195919),(1043,1666451723256750181),(1048,1135030265761988697),(1060,1135031363462160498),(1067,8634062632476034154611),(1071,846779546565034098),(1073,842273197286178931),(1075,102816619290738),(1078,63779392602162),(1081,196819561537571),(1087,486447589735653418),(1094,126458870440032),(1095,1035951069798907993),(1099,3547457),(1109,8301998703555718029335),(1112,4206308040658043322402),(1114,1135031365341429874),(1118,189),(1119,68725987041360),(1126,68725986943005),(1133,120410952818802),(1134,11141234737),(1136,70730646877534465519370282),(1137,9298212975316300472413),(1138,8634112177563386011744),(1139,3481959),(1141,30226318708691662164000839),(1142,8080367511959618904086),(1143,1540278906014588953),(1145,25233883239),(1147,111230473617488214889988126),(1149,1612351895698726950),(1153,177),(1159,1396163716932059167),(1166,1693479918761836640),(1167,1013423728900579470),(1175,1693479914332651550),(1177,138550948626493),(1186,123707273224246),(1187,8486322015906839584791),(1189,123707541864502),(1193,968374535332282392),(1199,12322906976431257542726),(1204,13208386729563971575887),(1206,7600878292671192621082),(1210,3449175),(1211,59485062437019639940397353020015870024),(1225,8634112154473641828406),(1227,6510272592),(1230,1053962173465026702),(1233,986391133402873998),(1245,1135033557250302054),(1249,13873086576990121517086),(1250,2621617),(1257,8633787858466026315806),(1258,12282290222),(1262,11812397102),(1267,1053929182612791326),(1278,118761685827751),(1279,1135035762783133774),(1302,1134993975368638494),(1306,1666400589322010674),(1310,6510313560),(1323,12765628834750780792858),(1340,15638143144),(1341,1008893737436971032),(1345,3416427),(1358,123708951027854),(1377,9298194954321929101383),(1409,6979977264),(1413,128658296356969),(1426,21475860509),(1465,972895730301067417),(1469,2621629),(1472,3514711),(1477,14020088509201780580381),(1482,3547447),(1485,14497276114),(1493,927841585306673206),(1519,21475860539),(1530,986391685037899935),(1534,9298212923639857995875),(1536,1135036313881682090),(1543,9335115471769533120691),(1554,1139531116342124698),(1561,8265123242997524987979),(1573,282280555275775397087943393303),(1576,203417369329699),(1578,109412029908202684592807978),(1593,100617260679327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466499 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x157c05a81111029 0x89c0a380730976 0x10dc54182c90dc6 0x166c07880df03e6) (w 0x2d6038806f002e 0x30e05780cd032d 0x3362af82f7088d 0x89c02480e700e5)) (q (w 0x10cc5ca80f30dda 0x2d400b82c90dc6 0x334053404980e2 0x94c42588e50646) (w 0xb2437180c30092 0x1bc00b84371506 0x1ce05a807103e6 0x1bc00b80570209))) (q (q (w 0x97a037c07300e2 0x1cc03780750092 0x10dc5418071016a 0x1be2dc8049802e) (w 0x12401fc045007d 0x156c0008a2c808b 0x7cc16486e30976 0x5c03780750096)) (q (w 0x1b242da4045808a 0x295c1a9844b0a8a 0x15cc22b8023003e 0x19ec2af855b073a) (w 0xb2437184390d36 0x143c296852718aa 0x8e21b8a8305fe 0x12403781410089)))) (q (q (q (w 0x1ea462a87a4808b 0xb0402240498226 0x55c08180b6808b 0x640ed804d0e4e) (w 0x13240028787061a 0x12a002c045002e 0xb04022800509ba 0x12240198786800b)) (q (w 0xfc07987f10002 0xce27c81308033 0xfe3cb87810f26 0x1cdc39987210065) (w 0x154a019c30d03b6 0x3fc07d877906fa 0x3cc32486950066 0x642cd8001007e))) (q (q (w 0x34c0644033800a 0xc343c587c50366 0x24c1ba840f04e2 0x5f401c87810f26) (w 0x5c3c881670f32 0xcc26e80010032 0x112438d4005800a 0x5e07c80fb0e62)) (q (w 0xc3434a81db005a 0x1400c80f30c92 0x24cc00b879c800b 0xc3401c8bdf03b6) (w 0x1400c80f30c92 0x5e2dc80058002 0x406d81410009 0x132002c019002e))))) (q (q (q (q (w 0x27405040178c06 0x1e4400380168033 0x400287850f2e 0x2040cc817a800f) (w 0x1c00d809d13aa 0x1400d4007800a 0x41e38790802f 0x27410b4033800e)) (q (w 0x1c0198057002e 0x24002894b000f 0x423b4007800e 0xb040038029000a) (w 0xa607f8746800f 0x1e4405e801d0099 0x1c00280010f0a 0x1e441b8807a8067))) (q (q (w 0xcc00380010f16 0x140008784807f 0xfe160803e808b 0x1e3a019c2c10065) (w 0x2dcc3f282b512be 0xffc20a830b12a6 0xdc421c85a70cf6 0xcc0228997009a)) (q (w 0x1e2c1b8803f0f32 0xce0008791000e 0x7e420a80290e49 0x1c00280f3072a) (w 0x6601980190066 0xa63f388bf0fb1 0x1f6a00bc0170065 0x165a00ec005003a)))) (q (q (q (w 0x223439880ff0436 0x143ed873b046a 0x3cc37686d1102a 0x1c019801d009a) (w 0x562002c2c10032 0x1440b5823d0402 0x5c01989d5013a 0xaac002c2c1000a)) (q (w 0x1403180010f0e 0x1db429988208003 0x9240004005902a 0x3cc32483cc800f) (w 0x15403f40178002 0x66000810f0626 0x7613786c10245 0x43c15681830016))) (q (q (w 0xc1fd400b8002 0x112c51e83ff07ea 0xe413782670b16 0xce000826d0602) (w 0x6a409381c50311 0x40bb826f0512 0x16d4225821e807f 0x4133804d0412)) (q (w 0x12040908033007e 0xce00080f30d42 0x81c01fc90313b9 0xb34286404580aa) (w 0x1f843f1808b03f2 0x197c07584970f42 0x2bc022804d02ce 0x59419e80f30066)))))) (q (q (q (q (q (w 0xce00b84330bee 0x1a442bb82dd11d5 0x24742a985bf001e 0x2104423888d11ca) (w 0xcc3ed8791108a 0x3cc37686d1067a 0x10cc23286c711ce 0x2c42114033802e)) (q (w 0x1242022c4910696 0xc341498187027e 0x1c1c607404b9036 0x2cc163847b184a) (w 0x18e00080cf051a 0xbdc0f385b30889 0x1be000821101ca 0x1bc26684bb0095))) (q (q (w 0x192418b839318a2 0xb2437180f30d42 0x4181878a80df 0x2c0c02088dc80e3) (w 0x1c42d3837107fe 0x239c27c88fb0252 0x25a4026404188ca 0x239c47d804100e2)) (q (w 0x2134025404188ca 0x1bc13180410f5e 0x59407986a10c92 0x1060008063005a) (w 0x15e42bb828101dd 0xa4c2a9800f09c6 0x2234472891d00da 0x10442288410f56)))) (q (q (q (w 0xcc0a38063005a 0x3cc37686d10c92 0x166c23286c711ce 0x192415b400f802e) (w 0x3c15b403381e6 0x1542007c0f30c92 0x3cc37688651616 0x1e743da80448083)) (q (w 0x8e4108869109a2 0x1a8425d80590256 0x239c21985f701e6 0x11604984650d8e) (w 0x11443088cd1035 0x3e00785ba808b 0x1e72025c8630001 0x12ec43040598256))) (q (q (w 0x1c6101800080df 0x2039c10f0001 0x3440004075819e 0x1fe131800080f7) (w 0x2040c2650001 0x9ac000408b84d2 0x29e13380008143 0x2058c28d0001)) (q (w 0x5dc00040b3840a 0x2de12e8000816b 0x205ec28b0001 0x183c00040c384c2) (w 0x33600381708193 0x2067cbf50001 0x57c00040d182aa 0x36e22e800081a7))))) (q (q (q (q (w 0x206fc1cb0001 0x15ec00040e785e2 0x3c62d5800081df 0x207cc007050d) (w 0x5fc00040fb9092 0x41640f800081ff 0x22c2087c1830001 0x12a40004111800e)) (q (w 0x4c642f80008243 0x2099c49f0001 0xb1c000413d827a 0x52e37c80008283) (w 0x20aac007087d 0x64c000415790ce 0x4de09b800082b3 0x20afc1a30001))) (q (q (w 0x1f2c0004163834e 0x246048800082d7 0x20b8c1c70001 0x32c000405d80ba) (w 0x64d180008197 0x14a0bbc007031d 0x1c0114053800e 0x8e0a28126800f)) (q (w 0x1a403589930abd 0x36c01140698112 0x2bc018802382e2 0x2072035c65f0ca2) (w 0x36e432877b119a 0x1e420a2c01f0199 0x158c2da417986de 0x11ec2408c25033a)))) (q (q (q (w 0x2c603a80b10282 0x506094846911b9 0x5fe3d985ad08f9 0x5fc02681cf0109) (w 0x13432f808482ff 0x5fc057807f0712 0x21621985f7098a 0x15cc0aa87b30099)) (q (w 0x5563ed891d0ee6 0x10cc05884c5010a 0x6ca042c0f30dda 0xc34207827d027e) (w 0x5f401c87610126 0x2143c087930f22 0x21600b800f0162 0x2c63f385830ecd))) (q (q (w 0x12d2042c0850b75 0x55209fc38900fe 0x59c376808f0336 0x134079843309b2) (w 0x60e09c819082ff 0x21409f806302fd 0x18e00b84c5001e 0x1e2c3ce80d70f31)) (q (w 0x59421381cf0f26 0x212c029865e81af 0x1e4442287ab102a 0x10cc26c85f701ae) (w 0x18c262813f009a 0x14e00b800f010a 0x18e36784110f35 0x59c0aa806b01b1))))))) (q (q (q (q (q (q (w 0x3cc21986ed0bee 0x131406f8063009a 0x18e029800f002e 0x8a042c3ab1169) (w 0x2c6058807500aa 0x101c058806b02f9 0x1f6c03587908163 0x17dc042804d0162)) (q (w 0x131407984330d42 0x18c029800f002e 0x1ae479881a80c7 0x1bb4035803b1239) (w 0x13143d9857301e6 0x3c00b84c502fe 0xee02980df00c6 0x212002c5a70009))) (q (q (w 0xec0078017098a 0x19245bd808a801f 0x197c0bc406b81e6 0x17dc03580af00ea) (w 0x3c026843309b2 0x3e02980630076 0x90425d888f08b5 0x8ec0f380e70abe)) (q (w 0xc5c12a80a30726 0x1b8c4ea80b510ae 0x894071403b8592 0x8f403e8097092e) (w 0xec057807f04aa 0x14e4ea859b028e 0x9541c986b7028d 0x1b8c42b83170076)))) (q (q (q (w 0x2e2c418403b8592 0x954016800501b6 0x14c01d807f00ea 0x1292002c0f30dfe) (w 0x4fc1b8815b044a 0x1314002813d0166 0x79c03f80e4800b 0x23944b4882504aa)) (q (w 0x239c423884502ca 0x1d143a9403b88ca 0x4fc0ad8393104a 0x2e0401d80b30192) (w 0x143c888150872 0x3c00b84c5060e 0xee075857c800b 0x10cc2fb8031008e))) (q (q (w 0x1ac0578053825a 0x16007800513aa 0x2182007c08f0135 0x482031c57517fa) (w 0x25e263810f0b62 0x2c602a899d0355 0x25e4818005012e 0x13426c800f02cd)) (q (w 0x4c0db89fc801f 0x3c31c861b0193 0x25c45e80a703ce 0x10cc44b89c5000a) (w 0x23ec11587e0801f 0x3e00785ba812f 0x35e3f0812b0fcd 0x14a41f88c5510c1))))) (q (q (q (q (w 0x24c288840f0652 0x19c06285a70922 0x119436380f30d42 0x3e2033c2c90dc6) (w 0x454294852d00da 0x1141498067041e 0x2a42688433112e 0x198c27040458082)) (q (w 0xad4169804d080e 0x1540c186a70afa 0x19e03988bd01fe 0x44418681410e61) (w 0x1f6c42087ab0f82 0x19e007800500ce 0x5ec05e811d024d 0x19e03381710116))) (q (q (w 0x1ccc39583fd0175 0x15f439087250e5e 0x3cc35084330306 0x22f407f81f9023a) (w 0x3c00280f30126 0x84c355400f80ce 0xe40da876500da 0x1b621985f7112e)) (q (w 0x3cc29686ed123a 0x20cc619887f0422 0x3c3c88815108e 0x19c002816500e6) (w 0x205a007c5bb00d6 0x2eac01440678362 0xc340e280b08053 0x101c04784e08163)))) (q (q (q (w 0x125c03e808d009a 0x13404c808c8177 0x2ec0be81670616 0x16d204cc00f015e) (w 0x164c05c85730896 0x3cc37685430a8a 0x2a405cc30d0a4e 0x30c022859b028e)) (q (w 0x14007816500e6 0x32409640458132 0x136c075804d0062 0x10e434d84330bee) (w 0xce02280328177 0xf0c21d82fb0801 0x144c2db8021081e 0x1b1c05c8089022e))) (q (q (w 0x3cc0fc809308ca 0x840ea81448043 0x312a010c30d0112 0x3d4301840f0a82) (w 0x843f083950fb2 0x10cc2fb849701d6 0x1b4403384390d36 0x1522010c09301e6)) (q (w 0x1e5c3e280b909f2 0x166c0a388bd0042 0xcc04c80f30da2 0x1400780af002e) (w 0x2084153802e8043 0x13e44398043107e 0x119447384390d36 0x20ea017c4970112)))))) (q (q (q (q (q (w 0x134041802f0946 0x8405f80290182 0x1400b80f30d42 0x8604c800f015e) (w 0x1f4047808d0099 0x1e443ed80af092e 0x5da014c021001e 0x6d448e81d500da)) (q (w 0x17dc37686c7052e 0x3cc2328765112e 0x20cc4238c330866 0x4a4069402f902a) (w 0x239c07584e50062 0x12e421984650bee 0x2114057802f01a2 0x843c88029111a))) (q (q (w 0x232007c005001e 0x1d940bb402180fa 0x9625d80250053 0x342017c9ff11c1) (w 0x12ec0144033898e 0x1b1c4308865066a 0x10cc2fb81b508ca 0x10e183800e8053)) (q (w 0x11600284c701a2 0xcf4068814b0b75 0x11409e813701e2 0x116007800500e6) (w 0x9541ff81e70439 0x169c25d84f90146 0x239c40988391046 0x1b616486e308ca)))) (q (q (q (w 0x118a041c0a303f5 0x92044c811080e 0xad4041808905fe 0x17dc25d80490d22) (w 0x239c21c867b0866 0x1b4403384650d8e 0x101c063402581e6 0x116c17f849106e2)) (q (w 0x1a8404980251036 0x1b4403384390cf6 0x952012c06d01e6 0x25a4003878d03ce) (w 0x943cb878b13a6 0x239c2cd814700da 0x238c248400788ca 0x1c05f8025103a))) (q (q (w 0x3c00280f30d42 0x5da003c043008a 0x30cc40a8765036a 0x1e44419884711ca) (w 0x11942fb86c7000e 0x1402280430866 0x2cc12a816a800f 0x1402284c5000e)) (q (w 0x1cc0254005801e 0x101c476400780f6 0x1ec026816900fa 0x1ec42b80050196) (w 0x3e00280cb000e 0x33c17b81650a19 0x211c01c826f00ba 0x32c003800f108a))))) (q (q (q (q (w 0x195c0b64007800a 0x15c0d081590266 0x1cc09080330dce 0x27c002400f898e) (w 0x10e00780b0804b 0x2b2022c005000e 0x205415e85310732 0x1f6c4228833108e)) (q (w 0xb244ba86e3013e 0x1c007804d008a 0x5a2003c0050196 0xfe002807b007e) (w 0x25d447781850ea5 0x14065804d0592 0x211440a82bd0fb6 0x32c026803f004a))) (q (q (w 0x9e201fc00500f6 0x440b484c500fe 0x5c0ca814d0196 0x1e0028007007e) (w 0x2e0439888ef14f5 0x205415e8439075e 0x1f6c4228833108e 0x14065804d004a)) (q (w 0x1e00b8007007e 0x4604e805101ed 0x1600381630009 0x26ea003c19f029d) (w 0x1b1c02085130a1a 0x59417b85b908ca 0x6402a804b0566 0x28d40374019800a)))) (q (q (q (w 0x9bc05381e701ca 0x3cc32480410526 0x16e4012c2c90dc6 0x59403983170726) (w 0x6600280190096 0x29201fc5b90109 0x110a022c125012a 0x112024c46b0752)) (q (w 0x1402482cf00aa 0x11f40158b9a80af 0x13f2015c0050756 0x124053805d8446) (w 0x1400585b9098a 0x240c0b940678032 0x2d40338071024e 0x9c4a340678032))) (q (q (w 0x1b442be80ed0ca2 0x11c21c85d501e6 0x13403380278062 0x11e00c80570056) (w 0x13402380270045 0x6600c80570056 0x8e26385b902bd 0x1e62013c5b90009)) (q (w 0x20ea023c79700b2 0x16641c883f0256 0x239c47d804f0eb5 0xa4c002805f08ca) (w 0x13e02080f30c92 0x1400c80230161 0x2a462a89ba80bf 0x59401780590082)))))))) (q (q (q (q (q (q (w 0x17c01184650d8e 0x17e0028019004e 0x48a033c99d02f5 0x79c04b8129138a) (w 0x104149826f0142 0x10cc5ca80f30c92 0x17c2dc846511ce 0x191a02fc0050046)) (q (w 0x251401e406d81de 0x17541f386510f6e 0xda01ec04d0872 0x10cc5ca803d121e) (w 0x1f9c1428294807b 0x2c2037c9450ece 0x1f9a041c0730032 0x172036c7d900da))) (q (q (w 0x3408f405d816e 0x144ee81730136 0x3fc05381e700da 0x59445a83a700ba) (w 0x131401380830636 0x21600c805f00e6 0x131413c81e7121d 0x1340398433172a)) (q (w 0x59402f808500da 0x64041831b004e 0x279c43f405f80e6 0x1e643ce878b0f1e) (w 0x1b44e2805e80db 0x9c07986490106 0x1ac03981650032 0x1f9c31287d48033)))) (q (q (q (w 0x1f644a287e30ece 0x20e06b87e280bf 0x1084169803507f1 0x1f432f82e3009a) (w 0xd621c85d5092e 0x2bc0758031009d 0x11c03984390baa 0x1cc0b28019004e)) (q (w 0x1ce40958736809f 0xb8c085806580ca 0x175407584970942 0x20c01780470872) (w 0x9c60040838b72 0x1f8a042c4c7029e 0xd409487e111f6 0x17540758031025a))) (q (q (w 0x22623288e70872 0x2243cb84f911ed 0x53c0e280f30da2 0x13c04280af000a) (w 0x1f8a044c0270032 0x12cc03b408d82a2 0x63404680e101ba 0x102406685e10316)) (q (w 0x8340418113003e 0x125c0348b7b020a 0x1924057800501d6 0x10e42ea80f30bd2) (w 0x21404482c90dc6 0x1d4013802d009e 0x1bb401389c30032 0x8c002401f81e6))))) (q (q (q (q (w 0x167422a89768047 0x13e434e84c10746 0x1e74516878f13a6 0x3ac3c987970f32) (w 0x1bfc2ea88e70b72 0x3cc21c84650dda 0x8c0338031067a 0x13c00c80af000a)) (q (w 0xcc05d4069803e 0x1a40278019015e 0x1bb401389c3003e 0x15454e401f81e6) (w 0xce039800502f6 0x2bc32f894501a9 0x1bac022404f809a 0x1fc26282cf00aa))) (q (q (w 0x1400c801f0066 0x125c010804e808b 0x10e42ea80af000a 0xbdc030857c8043) (w 0x1e643ce89e70a26 0x1b1c2dc80450042 0x640b2800508ca 0x225c03740218066)) (q (w 0x247c2be8433006a 0x16e40bd80550026 0x2bc002814f038a 0xea009c0210032) (w 0x10e401884690baa 0x64057801300ce 0x125a009c0210066 0x134010c96d1156)))) (q (q (q (w 0x3ac32f80368067 0xd445580e8806b 0xe143ce4035809a 0x2bc0104035806a) (w 0x5c262803f009a 0x1400c801f0026 0x1e741bf87608043 0x6403a85b90042)) (q (w 0x41c06a4021800a 0x125c2dc805f05c6 0x2bc21c869b000a 0x5c00980210032) (w 0x159c2b9892e806f 0x1e3c1ad83e50726 0x131400f80370f16 0x3cc37684390d36))) (q (q (w 0x5c00c80af0042 0x60c09340138026 0x13543c54017816a 0xc22140198f2e) (w 0xe03d8169095e 0xc5c0b283930049 0x8c2dc80030096 0xe009800500f6)) (q (w 0x40407e8b250a95 0x1bb40218103021a 0x16e402080f30c92 0x1340028003001e) (w 0x942001c0130196 0x144000400f810e 0x2c94561400180fa 0xb421986b5112e)))))) (q (q (q (q (q (w 0x190c07e83930002 0x2c02484c50b72 0x134002807b00ae 0x600180130196) (w 0x2040f387c90455 0x4cc03981e50286 0x14408180d30252 0x14039801b029e)) (q (w 0x404002400b8026 0x79c13c401b8026 0x2e54026800f045a 0x3cc37681a50866) (w 0x32c002801b0206 0x2c26280010006 0x2400240018026 0xc1c00040038002))) (q (q (w 0x157c031886c8017 0xc5c12a839303ce 0xb2437180050b72 0x3ea007c0010056) (w 0x1314000802710ae 0x3e001800b001e 0xad4084806506a9 0x2c943e08015005a)) (q (w 0xa4073805b02ba 0x275431c82550146 0x19ec0238059000a 0xc21988970872) (w 0xc005802f0002 0x9c05a8165001e 0x4c4375805c800b 0x131400080050166)))) (q (q (q (w 0x29a002c0270006 0x14a42884013917a 0xa0c08c80ab087a 0x64014803904fe) (w 0x1b1c32684390baa 0xb24371882708ca 0xc262800102d6 0x4c07381490de2)) (q (w 0x140b58059005e 0x13140b280b5004e 0x3c00080030016 0x4e409d80e6800b) (w 0x16002806a8017 0x275424b807d0479 0x11c002807f015e 0xc0008165004e))) (q (q (w 0x1314000802701f6 0x275402940038006 0x40028003015e 0xc00880008007) (w 0x275403f8c72800b 0x160008003000a 0x275400280510259 0x1014000c0030002)) (q (w 0x13240f480008007 0x54c4ee400580e6 0x1362007c34505ae 0x1342be84330b7e) (w 0x16e401e806c8023 0xc5c007804d0022 0x10140f480170aca 0x2dc002807101fe))))) (q (q (q (q (w 0x79c000816500e6 0x46025800f8026 0x1e00780070115 0x49c09a801d0115) (w 0x440098071000e 0xc32003c00f0002 0x29e2007c57d00f2 0x1e6c46d818102de)) (q (w 0x3ac01880148023 0x10e424b85d500fa 0xb5c0b0800f0027 0x1c057811b0302) (w 0x1f3c0b3400f8002 0x16e4007804d09b2 0x3e0018007015e 0x1b2008c0110001))) (q (q (w 0x60416b81610026 0x4403981650236 0xc0008007015e 0x16ea002c00f000a) (w 0x2bc0078075006a 0x10cc44b84390baa 0x460038003000a 0x4403680330b75)) (q (w 0x594057800f000a 0xe0018073000e 0x1c057811b00a5 0x2c0a001c0010006) (w 0x3412c84f309ee 0x714005817b0012 0x1cc06981230122 0xc0ba812f0992)))) (q (w 0x55c14840058002 0x4001812f000a 0xc0d780008007 0x582) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h80 h95 h96 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2466499 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4081,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1265,Z2224,Z3495⟩,⟨Z515,(R u32 Z1514 32),Z2369,Z3697⟩,⟨(R u80 Z810 80),Z1867,(R u60 Z2656 60),Z3874⟩,⟨(R (R Z1072 u69 69) u81 81),Z2033,(R u60 Z2981 60),Z3961⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1329 82),Z2256,Z3542⟩,⟨Z557,(R u34 (R u1 Z1669 1) 34),(R Z2456 u64 64),Z3758⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨(R u82 Z1115 82),Z2088,Z3196,Z3983⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4133,(R Z322 u3 3),(R Z322 u3 3)⟩,Z1428,(R (R Z2323 u111 111) u125 125),Z3594⟩,⟨Z632,(R Z1769 u3 3),Z2513,Z3801⟩,⟨(R u67 Z960 67),Z1960,(R u56 Z2871 56),Z3919⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3319,Z4024⟩⟩,⟨⟨⟨Z402,Z4157,Z402,Z402⟩,Z1481,Z2344,Z3641⟩,⟨(R Z695 u16 16),(R u34 Z1811 34),Z2604,Z3835⟩,⟨(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),Z2946,Z3940⟩,⟨(R (R Z1232 u96 96) u120 120),Z2183,Z3412,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4091,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R (R Z1285 u73 73) u81 81),Z2230,Z3505⟩,⟨Z524,Z1533,(R u63 Z2385 63),Z3716⟩,⟨(R u80 Z818 80),Z1875,Z2700,Z3878⟩,⟨(R u18 Z1077 18),Z2044,Z3001,Z3967⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,Z1355,Z2277,Z3560⟩,⟨(R (R Z590 u16 16) u28 28),(R u98 Z1736 98),(R (R Z2461 u16 16) u64 64),Z3762⟩,⟨Z917,(R u34 Z1922 34),(R u56 Z2755 56),Z3904⟩,⟨Z1130,Z2096,(R (R Z3201 u61 61) u64 64),Z3997⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4138,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1447,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z643,(R u67 Z1779 67),(R (R Z2539 u81 81) u97 97),Z3809⟩,⟨Z970,Z1969,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3924⟩,⟨(R u56 Z1186 56),(R u98 Z2151 98),Z3325,Z4028⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1497 u95 95) u125 125),Z2354,Z3651⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1828 98),(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨Z1032,Z2013,(R (R Z2960 u123 123) u125 125),Z3945⟩,⟨Z1236,(R Z2195 u59 59),Z3451,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4103,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1305 18),(R u60 Z2239 60),Z3519⟩,⟨(R u67 Z543 67),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u63 Z2394 63),Z3722⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R u18 Z1087 18),(R Z2063 u120 120),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z3972⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,(R (R Z1367 u31 31) u59 59),Z2287,Z3574⟩,⟨Z619,(R u98 Z1742 98),(R u128 Z2478 128),Z3773⟩,⟨Z935,(R u98 Z1938 98),(R u56 Z2768 56),Z3909⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),(R u128 Z3218 128),Z4007⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4143,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1464,Z2332,Z3618⟩,⟨Z660,Z1789,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R Z995 u28 28),(R Z1979 u55 55),Z2912,Z3930⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u98 Z2160 98),Z3333,Z4034⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1501 32),Z2359,Z3670⟩,⟨(R u80 Z752 80),(R u98 Z1840 98),(R Z2644 u123 123),Z3860⟩,⟨Z1044,(R u56 Z2019 56),(R (R Z2964 u123 123) u125 125),Z3951⟩,⟨Z1247,Z2205,Z3463,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z4107,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1319 82),Z2245,Z3536⟩,⟨(R u67 Z547 67),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u63 Z2401 63),Z3738⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1903 u69 69) u97 97),Z2736,Z3886⟩,⟨(R u82 Z1107 82),Z2076,(R (R u60 (R Z3097 u28 28) 60) u64 64),Z3976⟩⟩,⟨⟨⟨Z310,Z4127,Z310,Z310⟩,(R Z1391 u123 123),(R Z2302 u61 61),Z3579⟩,⟨Z624,Z1752,Z2488,Z3787⟩,⟨(R u67 Z949 67),(R u98 Z1950 98),Z2789,Z3913⟩,⟨(R Z1176 u95 95),(R u34 Z2122 34),(R u128 (R u127 Z3293 127) 128),Z4018⟩⟩,⟨⟨⟨Z353,Z4151,Z353,Z353⟩,(R Z1472 u61 61),Z2339,Z3633⟩,⟨(R (R Z670 u69 69) u73 73),Z1799,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u82 Z1007 82),Z1985,(R (R Z2933 u59 59) u61 61),Z3934⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2175,Z3341,Z4040⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1507,Z2364,Z3684⟩,⟨(R u80 Z804 80),Z1854,(R u60 (R u56 Z2652 56) 60),Z3864⟩,⟨Z1053,(R u56 Z2027 56),(R u60 Z2969 60),Z3955⟩,⟨Z1256,(R Z2220 u123 123),Z3488,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4083,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1268,(R u60 Z2226 60),Z3496⟩,⟨Z518,(R u32 Z1515 32),Z2371,Z3703⟩,⟨(R u80 Z812 80),Z1868,(R u60 (R u56 Z2664 56) 60),Z3875⟩,⟨(R (R Z1074 u69 69) u81 81),Z2039,Z2990,Z3963⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1332 82),Z2258,Z3543⟩,⟨(R u67 Z558 67),(R u34 Z1719 34),(R (R Z2458 u16 16) u64 64),Z3759⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R Z2751 u125 125),Z3900⟩,⟨(R u82 Z1120 82),Z2089,(R (R Z3198 u61 61) u64 64),Z3985⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4134,(R Z323 u3 3),(R Z323 u3 3)⟩,(R (R Z1443 u96 96) u124 124),(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨Z633,(R Z1770 u3 3),Z2525,Z3803⟩,⟨Z961,Z1962,(R u56 Z2872 56),Z3920⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),Z3321,Z4025⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4159,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1490,Z2345,Z3642⟩,⟨Z722,(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z1021,(R (R Z2009 u111 111) u119 119),Z2948,Z3941⟩,⟨(R (R Z1233 u96 96) u120 120),Z2188,Z3437,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4093,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1286 u73 73) u81 81),(R u60 Z2231 60),Z3506⟩,⟨Z525,Z1535,(R u63 Z2388 63),Z3718⟩,⟨(R u80 Z821 80),Z1877,Z2706,Z3879⟩,⟨(R u18 Z1081 18),Z2046,(R Z3015 u124 124),Z3969⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2278,Z3561⟩,⟨(R u80 Z609 80),(R u98 Z1737 98),(R u128 Z2473 128),Z3763⟩,⟨Z922,(R u98 Z1932 98),(R u56 Z2756 56),Z3906⟩,⟨Z1132,Z2102,(R u128 Z3214 128),Z3999⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,Z1452,Z2329,Z3615⟩,⟨Z647,Z1780,Z2541,Z3810⟩,⟨(R u18 Z971 18),Z1971,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3926⟩,⟨(R u32 Z1187 32),(R u98 Z2152 98),Z3327,Z4029⟩⟩,⟨⟨(R u1 Z421 1),(R Z1498 u125 125),Z2356,Z3661⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1836 98),Z2636,Z3854⟩,⟨Z1037,(R u56 Z2014 56),(R (R Z2961 u123 123) u125 125),Z3947⟩,⟨Z1239,(R Z2196 u59 59),Z3458,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4104,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1306 18),(R u60 Z2240 60),Z3521⟩,⟨Z544,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u63 Z2396 63),Z3725⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u18 Z1089 18),Z2064,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z3973⟩⟩,⟨⟨⟨Z302,Z4124,Z302,Z302⟩,Z1370,(R Z2297 u61 61),Z3575⟩,⟨Z620,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u80 Z2479 80),Z3774⟩,⟨(R Z938 u3 3),(R u98 Z1942 98),Z2778,Z3910⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2116 u73 73) u97 97),(R u128 Z3219 128),Z4011⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4144,(R u67 Z344 67),(R u67 Z344 67)⟩,(R (R Z1469 u31 31) u61 61),Z2333,Z3619⟩,⟨(R (R Z665 u69 69) u73 73),(R u67 Z1790 67),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u82 Z997 82),(R Z1982 u55 55),Z2921,Z3931⟩,⟨(R u56 Z1192 56),(R u98 Z2163 98),Z3335,Z4036⟩⟩,⟨⟨Z469,(R u32 Z1502 32),Z2361,Z3680⟩,⟨(R u80 Z755 80),(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨Z1046,Z2020,Z2965,Z3952⟩,⟨Z1248,Z2211,Z3464,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z4108,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1322 82),Z2250,Z3538⟩,⟨Z548,(R u34 (R u1 Z1663 1) 34),(R u63 Z2402 63),Z3739⟩,⟨(R u82 Z906 82),(R (R Z1904 u69 69) u97 97),Z2745,Z3895⟩,⟨(R u82 Z1108 82),Z2077,Z3177,Z3978⟩⟩,⟨⟨⟨Z314,Z4128,Z314,Z314⟩,(R (R Z1392 u95 95) u123 123),Z2307,Z3589⟩,⟨Z628,Z1754,Z2499,Z3789⟩,⟨Z950,Z1955,(R Z2800 u120 120),Z3915⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4020⟩⟩,⟨⟨⟨Z363,Z4152,Z363,Z363⟩,(R (R Z1473 u31 31) u61 61),Z2341,Z3635⟩,⟨Z671,(R u34 Z1800 34),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R u82 Z1009 82),Z1988,(R (R Z2934 u59 59) u61 61),Z3935⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2177,Z3384,Z4041⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1510,Z2365,Z3686⟩,⟨(R u80 Z805 80),Z1855,(R u56 Z2653 56),Z3866⟩,⟨Z1058,(R u56 Z2028 56),Z2971,Z3956⟩,⟨Z1259,(R (R Z2221 u111 111) u123 123),Z3489,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4085,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1274,Z2228,Z3498⟩,⟨Z519,(R u32 Z1516 32),Z2374,Z3704⟩,⟨(R u80 Z814 80),Z1872,(R u60 (R u56 Z2665 56) 60),Z3876⟩,⟨(R (R Z1075 u69 69) u81 81),Z2041,Z2997,Z3964⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4115,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1334 82),(R Z2275 u124 124),Z3553⟩,⟨(R Z561 u73 73),(R u34 (R Z1729 u2 2) 34),(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R (R Z2752 u119 119) u125 125),Z3901⟩,⟨(R u82 Z1121 82),Z2091,(R (R Z3199 u61 61) u64 64),Z3993⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4135,(R u67 Z331 67),(R u67 Z331 67)⟩,(R (R Z1445 u96 96) u124 124),(R (R Z2326 u111 111) u125 125),Z3602⟩,⟨Z634,Z1777,(R (R Z2537 u81 81) u97 97),Z3805⟩,⟨(R u67 Z962 67),Z1963,(R u56 Z2875 56),Z3922⟩,⟨Z1182,(R u98 Z2145 98),Z3323,Z4026⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4161,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1495 u95 95) u125 125),Z2348,Z3644⟩,⟨Z724,(R u98 Z1826 98),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),Z2958,Z3943⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2191 u59 59),Z3445,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4097,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1288,(R u60 Z2233 60),Z3510⟩,⟨Z528,Z1536,(R u63 Z2390 63),Z3719⟩,⟨(R (R u80 Z828 80) u96 96),Z1880,Z2707,Z3880⟩,⟨(R u18 Z1082 18),Z2052,(R Z3017 u124 124),Z3970⟩⟩,⟨⟨⟨Z262,Z4119,Z262,Z262⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2281,Z3564⟩,⟨Z615,(R u98 Z1739 98),(R u128 Z2475 128),Z3764⟩,⟨Z924,(R u98 Z1936 98),(R u56 Z2757 56),Z3907⟩,⟨Z1135,(R (R Z2112 u73 73) u97 97),(R u128 Z3215 128),Z4002⟩⟩,⟨⟨⟨Z335,Z4141,Z335,Z335⟩,Z1453,Z2330,Z3616⟩,⟨Z648,(R u67 Z1781 67),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u18 Z982 18),Z1973,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3928⟩,⟨(R u56 Z1189 56),(R u98 Z2154 98),Z3328,Z4031⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1499 u95 95) u125 125),Z2357,Z3663⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1837 98),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z1038,Z2016,(R Z2962 u123 123),Z3949⟩,⟨Z1241,Z2198,Z3460,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4105,(R u67 Z139 67),(R u67 Z139 67)⟩,(R Z1311 u28 28),(R u60 Z2242 60),Z3524⟩,⟨Z545,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u63 Z2398 63),Z3733⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1900 u69 69) u97 97),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u18 Z1094 18),Z2065,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z3974⟩⟩,⟨⟨⟨Z308,Z4125,Z308,Z308⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3577⟩,⟨Z621,Z1746,(R u128 (R u80 Z2480 80) 128),Z3784⟩,⟨(R Z940 u3 3),(R u98 Z1943 98),Z2787,Z3911⟩,⟨(R (R Z1155 u31 31) u55 55),Z2117,(R Z3228 u125 125),Z4015⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4147,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R Z1470 u31 31) u61 61),Z2335,Z3620⟩,⟨(R (R Z666 u69 69) u73 73),(R u67 Z1791 67),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u82 Z998 82),(R Z1983 u55 55),Z2922,Z3932⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2170,Z3337,Z4038⟩⟩,⟨⟨Z471,(R u32 Z1503 32),Z2362,Z3682⟩,⟨Z761,Z1850,(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨Z1048,(R u56 Z2021 56),(R u60 Z2966 60),Z3953⟩,⟨Z1251,(R (R Z2217 u111 111) u123 123),Z3465,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1323 82),Z2253,Z3539⟩,⟨(R u67 Z555 67),(R u34 (R u1 Z1666 1) 34),Z2435,Z3745⟩,⟨(R u82 Z907 82),Z1905,(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨(R u82 Z1109 82),Z2083,Z3194,Z3980⟩⟩,⟨⟨⟨Z315,Z4130,Z315,Z315⟩,(R (R Z1393 u95 95) u123 123),Z2311,Z3591⟩,⟨Z630,Z1763,Z2511,Z3791⟩,⟨(R u67 Z951 67),Z1958,(R Z2802 u120 120),Z3917⟩,⟨(R Z1178 u119 119),(R u34 Z2128 34),Z3317,Z4022⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4153,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1478,Z2342,Z3637⟩,⟨(R Z692 u16 16),(R u34 Z1801 34),Z2594,Z3832⟩,⟨(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3937⟩,⟨Z1211,Z2179,Z3385,Z4042⟩⟩,⟨⟨Z512,(R u32 Z1512 32),Z2367,Z3688⟩,⟨(R u80 Z807 80),Z1860,(R u56 Z2654 56),Z3868⟩,⟨Z1064,(R u56 Z2030 56),(R u60 Z2977 60),Z3958⟩,⟨Z1260,(R (R Z2222 u111 111) u123 123),Z3491,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4088,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R (R Z1282 u73 73) u81 81),(R u60 Z2229 60),Z3500⟩,⟨Z522,Z1525,Z2381,Z3706⟩,⟨(R u80 Z816 80),Z1874,(R (R Z2699 u120 120) u124 124),Z3877⟩,⟨Z1076,Z2042,Z2998,Z3965⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1341,Z2276,Z3559⟩,⟨(R (R Z588 u16 16) u28 28),(R u98 Z1735 98),(R (R Z2460 u16 16) u64 64),Z3761⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1917 34),Z2753,Z3902⟩,⟨Z1129,Z2093,(R (R Z3200 u61 61) u64 64),Z3995⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4136,(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R Z1446 u96 96) u124 124),(R Z2327 u125 125),Z3613⟩,⟨Z640,Z1778,(R (R Z2538 u81 81) u97 97),Z3806⟩,⟨(R u67 Z963 67),Z1965,(R u56 Z2878 56),Z3923⟩,⟨(R u32 Z1184 32),(R u98 Z2148 98),Z3324,Z4027⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1496 u95 95) u125 125),Z2349,Z3649⟩,⟨Z735,(R u98 Z1827 98),(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨Z1025,Z2011,(R (R Z2959 u123 123) u125 125),Z3944⟩,⟨Z1235,(R Z2193 u59 59),Z3446,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4101,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1293 18),(R u60 Z2235 60),Z3517⟩,⟨Z531,(R Z1552 u96 96),(R u63 Z2392 63),Z3721⟩,⟨(R (R u80 Z829 80) u96 96),Z1881,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u18 Z1083 18),Z2055,(R u60 Z3085 60),Z3971⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4121,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2285,Z3572⟩,⟨Z618,(R u98 Z1740 98),(R u128 (R u80 Z2477 80) 128),Z3765⟩,⟨Z926,(R u98 Z1937 98),(R u56 Z2767 56),Z3908⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),(R u128 Z3216 128),Z4005⟩⟩,⟨⟨⟨Z336,Z4142,Z336,Z336⟩,Z1455,Z2331,Z3617⟩,⟨Z654,(R u67 Z1782 67),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 Z983 18),Z1976,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3929⟩,⟨(R u32 Z1190 32),(R u98 Z2157 98),Z3331,Z4033⟩⟩,⟨⟨(R u1 Z424 1),Z1500,Z2358,Z3665⟩,⟨(R u80 Z751 80),(R u98 Z1839 98),(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨Z1043,(R u56 Z2017 56),(R Z2963 u125 125),Z3950⟩,⟨Z1242,Z2200,Z3462,Z4055⟩⟩⟩,⟨⟨⟨⟨Z158,Z4106,Z158,Z158⟩,(R u82 Z1316 82),(R u60 Z2243 60),Z3525⟩,⟨(R u67 Z546 67),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u63 Z2399 63),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1901 u69 69) u97 97),Z2732,Z3885⟩,⟨(R u82 Z1103 82),Z2070,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z3975⟩⟩,⟨⟨⟨Z309,Z4126,Z309,Z309⟩,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3578⟩,⟨Z622,Z1751,(R u128 (R u80 Z2481 80) 128),Z3786⟩,⟨Z948,(R u98 Z1948 98),Z2788,Z3912⟩,⟨Z1156,(R u34 Z2119 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4017⟩⟩,⟨⟨⟨Z346,Z4148,Z346,Z346⟩,(R (R Z1471 u31 31) u61 61),Z2337,Z3632⟩,⟨(R (R Z669 u69 69) u73 73),(R u67 Z1792 67),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z2932,Z3933⟩,⟨(R u32 Z1199 32),Z2171,Z3339,Z4039⟩⟩,⟨⟨(R Z483 u2 2),(R u32 Z1504 32),Z2363,Z3683⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,Z2647,Z3863⟩,⟨Z1051,(R u56 Z2025 56),(R u60 Z2968 60),Z3954⟩,⟨Z1254,(R (R Z2219 u111 111) u123 123),Z3467,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4111,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1325 82),Z2254,Z3540⟩,⟨(R u67 Z556 67),(R u34 (R u1 Z1668 1) 34),Z2446,Z3756⟩,⟨(R u82 Z909 82),(R u34 Z1906 34),(R (R Z2748 u119 119) u125 125),Z3897⟩,⟨(R u82 Z1113 82),Z2086,Z3195,Z3981⟩⟩,⟨⟨⟨Z320,Z4132,Z320,Z320⟩,Z1423,Z2320,Z3593⟩,⟨Z631,(R Z1768 u3 3),Z2512,Z3792⟩,⟨Z952,Z1959,(R Z2805 u120 120),Z3918⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3318,Z4023⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4155,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1479,Z2343,Z3639⟩,⟨(R Z694 u16 16),(R u34 Z1810 34),Z2598,Z3833⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),(R (R Z2938 u59 59) u61 61),Z3939⟩,⟨Z1214,Z2181,Z3397,Z4043⟩⟩,⟨⟨Z513,(R u32 Z1513 32),Z2368,Z3691⟩,⟨(R u80 Z808 80),Z1866,(R u60 Z2655 60),Z3873⟩,⟨(R (R Z1070 u69 69) u81 81),(R u56 Z2031 56),(R u60 Z2978 60),Z3960⟩,⟨Z1262,Z2223,Z3493,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
