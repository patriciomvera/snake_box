import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 12282290327) (lf 12987084341976450695256) (lf 3539307)) (node (lf 10403111059) (lf 56630687899719) (lf 132507057873069) (lf 136349643374616)) (node (lf 120409073868947) (lf 12322848423588720590862) (lf 16376496316) (lf 136351656640566)) (node (lf 1044936279962468488) (lf 52232775721043) (lf 3473723) (lf 16644964472))) (node (node (lf 10134610055) (lf 833265998702641304) (lf 893029) (lf 3342709)) (node (lf 47832447000599) (lf 7047094345) (lf 64329148555347) (lf 10603487262)) (node (lf 10671579279) (lf 114912858284177) (lf 3293443) (lf 15435874371)) (node (lf 319503) (lf 66526963769429) (lf 3244363) (lf 319503))) (node (node (lf 11476787339) (lf 12550824091) (lf 127008761233574) (lf 10470162460)) (node (lf 819742003734659206) (lf 58829174300683) (lf 2007157) (lf 12215148598)) (node (lf 319523) (lf 63227757764691) (lf 3375389) (lf 827478)) (node (lf 133603213615283) (lf 1117015867454455960) (lf 3473751) (lf 133603213615283))) (node (node (lf 113809185431691) (lf 12483739806) (lf 1117024664621220008) (lf 16644178040)) (node (lf 50029859659795) (lf 5436448843) (lf 66528306077785) (lf 1966243)) (node (lf 1368103) (lf 133055135768722) (lf 3408175) (lf 16107962464)) (node (lf 12416622771) (lf 53332555816989) (lf 3162467) (lf 12416622771)))) (node (node (node (lf 1335431) (lf 3825655833) (lf 15101264080) (lf 3342701)) (node (lf 14161436819) (lf 98531217785703672605851654) (lf 16175177901) (lf 102265050841116)) (node (lf 8043618172539877081226) (lf 114363102478478) (lf 16376496316) (lf 119859250413626)) (node (lf 7181000715) (lf 52232641470487) (lf 3375425) (lf 7181000715))) (node (node (lf 13355901063) (lf 32439015923739) (lf 56631493189671) (lf 3449251)) (node (lf 30238650327047) (lf 15638012103) (lf 1666395641519816754) (lf 10603749406)) (node (lf 10671595673) (lf 132506252353741) (lf 3449251) (lf 16643981379)) (node (lf 32439284441139) (lf 66526963769369) (lf 3457359) (lf 32439284441139))) (node (node (lf 13624500363) (lf 4094124061) (lf 1621361843598295112) (lf 12214992950)) (node (lf 12416393367) (lf 99740291233316286277107722) (lf 13724918087123332661300) (lf 13825064995)) (node (lf 1368227) (lf 50033618214931) (lf 3440927) (lf 16241279062)) (node (lf 6863008549520194945170) (lf 51133398212635) (lf 3391835) (lf 6863008549520194945170))) (node (node (lf 711647915559436422) (lf 614467) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 50031738707987) (lf 7315529805) (lf 13872528070710125199416) (lf 16644333688)) (node (lf 56628540137479) (lf 6241820755) (lf 3277107) (lf 15704342629)) (node (lf 16443187381) (lf 6510338139) (lf 3424615) (lf 16443187381)))) (node (node (node (lf 89070240874630) (lf 8120639541) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 954862087250813074) (lf 127007486173319) (lf 132507057856721) (lf 119857237147676)) (node (lf 10478164998020038557708) (lf 53331750412365) (lf 1056889) (lf 128655343566906)) (node (lf 129205167022219) (lf 12617996333166656798742) (lf 3547567) (lf 129205167022219))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3359103)) (node (lf 84023517438318590189256710) (lf 15638012041) (lf 134706483716275) (lf 123155906297886)) (node (lf 15100797081) (lf 123709085524113) (lf 3383707) (lf 13825253454)) (node (lf 32439284424723) (lf 136904298930377) (lf 3211601) (lf 32439284424723))) (node (node (lf 1171471) (lf 12685107373) (lf 136904835915977) (lf 1179734)) (node (lf 1269787) (lf 120410282221707) (lf 16443662549) (lf 14630469667)) (node (lf 160535408967714) (lf 102158438002440724053245970) (lf 3178789) (lf 126458467762266)) (node (lf 1482805) (lf 12765570287405265141786) (lf 3244381) (lf 1482805))) (node (node (lf 1812127763) (lf 696393) (lf 129758144512202) (lf 10201251864)) (node (lf 87421711769739) (lf 15906480331) (lf 136905641107641) (lf 12214517814)) (node (lf 127004935774343) (lf 7852499029) (lf 3408183) (lf 128658296356966)) (node (lf 31339772796951) (lf 6376087639) (lf 3211625) (lf 31339772796951)))) (node (node (node (lf 4764852231) (lf 136901614297257) (lf 133056343859362) (lf 3539315)) (node (lf 47830433718291) (lf 5436416071) (lf 16175169744) (lf 128653330300956)) (node (lf 17044242358287) (lf 132505178595533) (lf 3195139) (lf 13825065027)) (node (lf 15906349229) (lf 53332287348809) (lf 3293509) (lf 15906349229))) (node (node (lf 2885902347) (lf 103916399648939) (lf 127558852821190) (lf 3473791)) (node (lf 100615582834823) (lf 58829174317131) (lf 134156727894194) (lf 16107421726)) (node (lf 15100780689) (lf 8855378520966094717072) (lf 3277079) (lf 133054732320846)) (node (lf 92484965266054652776169490) (lf 1117015867454554312) (lf 3342675) (lf 92484965266054652776169490))) (node (node (lf 2080497671) (lf 851282596235411612) (lf 132506789159081) (lf 15436218470)) (node (lf 50029859676187) (lf 129207314768011) (lf 16443416757) (lf 15436374118)) (node (lf 1417385) (lf 133604958691475) (lf 3326245) (lf 136354072559706)) (node (lf 3825639445) (lf 14698496154) (lf 3440993) (lf 3825639445))) (node (node (lf 5570256915) (lf 1745101) (lf 1941613) (lf 126454038577176)) (node (lf 120409073885339) (lf 44535523139599) (lf 1121530463204868280) (lf 126456051843126)) (node (lf 12416524455) (lf 14295916693) (lf 3522871) (lf 16108044394)) (node (lf 1396146124410372118) (lf 6376054815) (lf 3391851) (lf 1396146124410372118))))) (node (node (node (node (lf 9518817198302440800262) (lf 828762948696850582) (lf 12987084341976450695248) (lf 3178861)) (node (lf 14161207443) (lf 56630687948871) (lf 15906726093) (lf 86871887822876)) (node (lf 120409073868939) (lf 12322848423038629232654) (lf 1999036) (lf 12482797626)) (node (lf 1400875) (lf 48934106587159) (lf 3522875) (lf 136355683172466))) (node (node (lf 11208351879) (lf 1531963) (lf 958565) (lf 3252619)) (node (lf 30238650327059) (lf 7047159881) (lf 64329148424243) (lf 10940039198)) (node (lf 1302683) (lf 132506252353743) (lf 3326211) (lf 15704342595)) (node (lf 2886000655) (lf 53332287332377) (lf 3293515) (lf 2886000655))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 1908841) (lf 10604380190)) (node (lf 1253401) (lf 58829979607051) (lf 66528306159701) (lf 12482723875)) (node (lf 352291) (lf 63228026200147) (lf 3490077) (lf 15435874390)) (node (lf 133603213631667) (lf 1794139) (lf 3490135) (lf 133603213631667))) (node (node (lf 113809185431687) (lf 499769) (lf 1925227) (lf 85772107743256)) (node (lf 32437673615371) (lf 6241755211) (lf 66528305946681) (lf 16241279011)) (node (lf 3691307015) (lf 133055538421906) (lf 3457327) (lf 133055940280416)) (node (lf 12685058227) (lf 53332555767837) (lf 3309923) (lf 12685058227)))) (node (node (node (lf 1204363) (lf 8120639543) (lf 1859683) (lf 3285391)) (node (lf 7748434236364146507923) (lf 127007486189767) (lf 132507057627309) (lf 10469531676)) (node (lf 1286173) (lf 114363102445710) (lf 1056863) (lf 123157785346106)) (node (lf 58827831861259) (lf 47834326425623) (lf 3440961) (lf 58827831861259))) (node (node (lf 13356032135) (lf 1414163272303001642) (lf 1612345848116297798) (lf 3187075)) (node (lf 47830836371463) (lf 14564335817) (lf 1666395641519685682) (lf 113260301500446)) (node (lf 10671595665) (lf 123709085556881) (lf 3482023) (lf 13825130574)) (node (lf 63225610018867) (lf 136904298930389) (lf 3490127) (lf 63225610018867))) (node (node (lf 147339658502154) (lf 4094074909) (lf 136905372803303) (lf 12483428410)) (node (lf 14563877015) (lf 120410416455883) (lf 16712114419) (lf 13825761358)) (node (lf 1400995) (lf 63227757748243) (lf 3473695) (lf 16643981398)) (node (lf 8929061901273753084066) (lf 12765570287955625001034) (lf 3440987) (lf 8929061901273753084066))) (node (node (lf 9731956873) (lf 680003) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 50031738707979) (lf 5436448781) (lf 13872528070710125068344) (lf 102266795671606)) (node (lf 10847144912192639614982) (lf 7852433491) (lf 3309875) (lf 1966181)) (node (lf 16443220149) (lf 6510338135) (lf 3457383) (lf 16443220149)))) (node (node (node (lf 1105927) (lf 8120639513) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 954862087519273109) (lf 113263121064070) (lf 132506990739664) (lf 123155772080156)) (node (lf 12684861595) (lf 53331750412361) (lf 1056865) (lf 16107651130)) (node (lf 837764100167843978) (lf 12617996332616565440534) (lf 3178821) (lf 837764100167843978))) (node (node (lf 1812062219) (lf 12685107379) (lf 128108608643271) (lf 3383707)) (node (lf 84023517546404981246148614) (lf 8560262142083443769480) (lf 134706483585203) (lf 10604027934)) (node (lf 15100797073) (lf 132505178546321) (lf 3178765) (lf 126457662455886)) (node (lf 63225878470707) (lf 123709622395033) (lf 3162451) (lf 63225878470707))) (node (node (lf 2080497675) (lf 12685107357) (lf 136904835915945) (lf 14630912090)) (node (lf 17044376608787) (lf 129207314800843) (lf 16443662517) (lf 15033172003)) (node (lf 1384611) (lf 102158438020455122562727954) (lf 3195173) (lf 128657491050586)) (node (lf 3825639475) (lf 120410684874907) (lf 3293533) (lf 3825639475))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 129758144512170) (lf 119856968712216)) (node (lf 120407194837147) (lf 15906513101) (lf 136905574121688) (lf 119858981978166)) (node (lf 127005875298439) (lf 6241820693) (lf 3424567) (lf 16108011622)) (node (lf 1396146674501828646) (lf 6376087631) (lf 3309929) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 136901614297241) (lf 133056612294818) (lf 3178869)) (node (lf 17044108140551) (lf 5973286983) (lf 16175136976) (lf 16107405340)) (node (lf 1288081172555055126) (lf 114912858316945) (lf 3227907) (lf 704579)) (node (lf 15906218125) (lf 66526963769431) (lf 3342661) (lf 15906218125))) (node (node (lf 5033385995) (lf 103916399648923) (lf 127558852821158) (lf 3506559)) (node (lf 711652314142883974) (lf 58829979623499) (lf 134156727763122) (lf 133051511095326)) (node (lf 15100747921) (lf 8855446076609772716176) (lf 3293463) (lf 136353267253326)) (node (lf 92487031301390908245950482) (lf 1008925627771322520) (lf 3359063) (lf 92487031301390908245950482))) (node (node (lf 43432789794823) (lf 1532087) (lf 136904835670185) (lf 15704653930)) (node (lf 32437539397643) (lf 981897982156300426) (lf 1117027414004367540) (lf 15704342563)) (node (lf 1482921) (lf 133605361344659) (lf 3162407) (lf 15033213024)) (node (lf 7852204085) (lf 120410617757850) (lf 3490145) (lf 7852204085))) (node (node (lf 5570453523) (lf 14228750536) (lf 200118431940684) (lf 128653061865496)) (node (lf 120407194820755) (lf 44535523106831) (lf 136904768684216) (lf 128655075131446)) (node (lf 15637749927) (lf 16443449557) (lf 3359035) (lf 133056611369066)) (node (lf 12416639155) (lf 6375989279) (lf 3441003) (lf 12416639155))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 12987084341976450662480) (lf 3244397)) (node (lf 12013756563) (lf 47834057990151) (lf 15906726061) (lf 10469269532)) (node (lf 6862900449933387776138) (lf 114912858300615) (lf 1933500) (lf 113262180548666)) (node (lf 3959775243) (lf 52232775720983) (lf 3277117) (lf 3959775243))) (node (node (lf 13355835527) (lf 33539064487979) (lf 1892455) (lf 3375481)) (node (lf 47830836371475) (lf 14027399367) (lf 63228563054643) (lf 100066161770526)) (node (lf 1302679) (lf 123709085573265) (lf 3350935) (lf 1966147)) (node (lf 166029074677774) (lf 66526963769417) (lf 3342667) (lf 166029074677774))) (node (node (lf 11476885643) (lf 1548349) (lf 66527500755017) (lf 1179683)) (node (lf 48932092846103) (lf 99739700883462732043010058) (lf 66528306159669) (lf 12483584058)) (node (lf 417827) (lf 63227623530515) (lf 3359007) (lf 15704342614)) (node (lf 133602945163411) (lf 51133398278219) (lf 3539287) (lf 133602945163411))) (node (node (lf 113810124972175) (lf 175930450870328) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 50029859659787) (lf 7315497035) (lf 70926621024345) (lf 16241680498)) (node (lf 6912663591) (lf 1744981) (lf 3522863) (lf 136354475212896)) (node (lf 16443154611) (lf 53332555702301) (lf 3342691) (lf 16443154611)))) (node (node (node (lf 1335435) (lf 66524279136281) (lf 63229100089443) (lf 3482023)) (node (lf 46732801187861) (lf 113812943986823) (lf 15906480301) (lf 113260167282716)) (node (lf 10478164998020038606868) (lf 113813011087502) (lf 25636634718) (lf 12483076154)) (node (lf 10994736881380117200906) (lf 12617996333166656897094) (lf 3506497) (lf 10994736881380117200906))) (node (node (lf 92918464454791) (lf 1414163272303001626) (lf 1612345848116297766) (lf 3219847)) (node (lf 47832447049751) (lf 15638077641) (lf 1666395090623021106) (lf 10603905054)) (node (lf 15100797085) (lf 132505178579089) (lf 3514795) (lf 119860592590926)) (node (lf 63225878454323) (lf 123709622493337) (lf 3539279) (lf 63225878454323))) (node (node (lf 918828891648401546) (lf 1423171021246464028) (lf 132506789404873) (lf 1179715)) (node (lf 12416393365) (lf 129206509478091) (lf 136905641320661) (lf 704547)) (node (lf 1466531) (lf 63228026183699) (lf 3490079) (lf 123159932829786)) (node (lf 8929061900174174208146) (lf 12765570287955625000986) (lf 3490139) (lf 8929061900174174208146))) (node (node (lf 936828446616682632) (lf 811075) (lf 130307900334283) (lf 10201096216)) (node (lf 85232590957988797898440714) (lf 7315628109) (lf 13872528070709319761976) (lf 12214362166)) (node (lf 100616656707719) (lf 7852466261) (lf 3326259) (lf 16241279077)) (node (lf 1499191) (lf 6510338127) (lf 3539303) (lf 1499191)))) (node (node (node (lf 1543626759) (lf 136901614297269) (lf 133606435250403) (lf 3473779)) (node (lf 1237015) (lf 126457260597382) (lf 16175169768) (lf 10469810204)) (node (lf 846763051944411276) (lf 1513254010252525640) (lf 3162371) (lf 133053390143546)) (node (lf 12684992683) (lf 1777753) (lf 3195205) (lf 12684992683))) (node (node (lf 2885804043) (lf 12685107371) (lf 128108608643239) (lf 3408255)) (node (lf 100615582834835) (lf 1663051) (lf 133605898215603) (lf 126454441230366)) (node (lf 10537345169) (lf 132506252353681) (lf 3162391) (lf 128656685744206)) (node (lf 63225610002451) (lf 136904298930329) (lf 3277139) (lf 63225610002451))) (node (node (lf 43432789794827) (lf 12685058205) (lf 136905372803273) (lf 15033565280)) (node (lf 17044376608779) (lf 120410416439435) (lf 16712114389) (lf 15033720928)) (node (lf 1417379) (lf 133605361361107) (lf 3260709) (lf 16107913306)) (node (lf 4094074931) (lf 14698561738) (lf 3318163) (lf 4094074931))) (node (node (lf 5570224147) (lf 1679561) (lf 129758144315562) (lf 123155503644696)) (node (lf 120407060603027) (lf 15906480269) (lf 136905574121656) (lf 123157516910646)) (node (lf 819747502366670982) (lf 14564368595) (lf 3473719) (lf 133056342933606)) (node (lf 1396146674501828630) (lf 6376087583) (lf 3342697) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 136901614280857) (lf 827491) (lf 3277173)) (node (lf 30238650343447) (lf 7047028807) (lf 132506990739664) (lf 133051376877596)) (node (lf 1288081172555055118) (lf 123709085573321) (lf 3260675) (lf 14630469699)) (node (lf 352295) (lf 53332287348761) (lf 3162439) (lf 352295))) (node (node (lf 13624254603) (lf 103916399583387) (lf 1044962122311188646) (lf 3539327)) (node (lf 819742003801809042) (lf 58829979639883) (lf 1099011914909499570) (lf 136350046027806)) (node (lf 86871888822416) (lf 1728595) (lf 3375385) (lf 14630469718)) (node (lf 92487031319405306755432466) (lf 1117015867454554264) (lf 3408215) (lf 92487031319405306755432466))) (node (node (lf 5301723143) (lf 1532063) (lf 1080992019110232232) (lf 1966224)) (node (lf 50031738724379) (lf 1053955576194228362) (lf 2039929) (lf 15704809578)) (node (lf 1482925) (lf 133055538430163) (lf 3211559) (lf 126458870415456)) (node (lf 4094074901) (lf 53332555817045) (lf 3514795) (lf 4094074901))) (node (node (lf 12013707411) (lf 1630279) (lf 16175177963) (lf 16107372568)) (node (lf 120407194820747) (lf 12322848423588720623686) (lf 1121530463204868280) (lf 16107618358)) (node (lf 15637881001) (lf 16443416725) (lf 3391803) (lf 136355146301546)) (node (lf 12416639143) (lf 1843297) (lf 3457387) (lf 12416639143))))) (node (node (node (node (lf 1204359) (lf 3825655861) (lf 15101272273) (lf 3309933)) (node (lf 14161240211) (lf 56630151012359) (lf 16175177933) (lf 100066027552796)) (node (lf 8043618171440365453450) (lf 114363102478534) (lf 16376496316) (lf 12482953274)) (node (lf 7181131819) (lf 48934106488855) (lf 3350935) (lf 7181131819))) (node (node (lf 11208417415) (lf 33539064487963) (lf 57731273252903) (lf 3424633)) (node (lf 47832446984211) (lf 14564270279) (lf 1666395641519816786) (lf 102265185058846)) (node (lf 1302671) (lf 132505178595473) (lf 3416479) (lf 16241279043)) (node (lf 1466419) (lf 53332287234073) (lf 3440975) (lf 1466419))) (node (node (lf 13624369291) (lf 4094124085) (lf 1621353597059760200) (lf 1335440)) (node (lf 10330573028832560988180) (lf 99740291179273090748661770) (lf 13724904574675183108148) (lf 1335363)) (node (lf 811043) (lf 63228026216531) (lf 3408159) (lf 1966166)) (node (lf 133603213598867) (lf 51133398278171) (lf 3359067) (lf 133603213598867))) (node (node (lf 113810124955783) (lf 581699) (lf 1630362445917470762) (lf 10939990040)) (node (lf 50031738740763) (lf 6241787981) (lf 13872528070710125199448) (lf 16643981347)) (node (lf 6912532487) (lf 5973385299) (lf 3162419) (lf 15435874405)) (node (lf 12685090997) (lf 12839352759550854397980) (lf 3408231) (lf 12685090997)))) (node (node (node (lf 1335443) (lf 3825639449) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 810733705035423890) (lf 127007083520135) (lf 1080994218401956012) (lf 10469687324)) (node (lf 10478164998020038606860) (lf 1712209) (lf 8658034785) (lf 126456320278586)) (node (lf 129204227498123) (lf 12617996333166656897046) (lf 3522881) (lf 129204227498123))) (node (node (lf 92919001391241) (lf 1414163272302936090) (lf 1612345848116068390) (lf 3416479)) (node (lf 47832446984199) (lf 15638143177) (lf 134706483716307) (lf 119857371365406)) (node (lf 10671562897) (lf 132506252353737) (lf 3547567) (lf 123159127523406)) (node (lf 63225475784723) (lf 136903762026649) (lf 3178833) (lf 63225475784723))) (node (node (lf 918828892453707914) (lf 12685107381) (lf 132506789404841) (lf 13825605710)) (node (lf 7969822186296669536392) (lf 129207314784459) (lf 136905641320629) (lf 1335382)) (node (lf 1859747) (lf 102157552558725185994768402) (lf 3522847) (lf 14630559834)) (node (lf 8929061901273685835922) (lf 12765570287955624935450) (lf 3195229) (lf 8929061901273685835922))) (node (node (lf 1204243) (lf 630857) (lf 130307900137643) (lf 113259898847256)) (node (lf 87421711769747) (lf 14027432139) (lf 136905641238745) (lf 113261912113206)) (node (lf 127005875314855) (lf 5973385237) (lf 3359031) (lf 16643981413)) (node (lf 31339772796967) (lf 6510338079) (lf 3178857) (lf 31339772796967)))) (node (node (node (lf 2617368583) (lf 101717107875993) (lf 128658297348258) (lf 3506547)) (node (lf 17044108140563) (lf 1646665) (lf 132506990739664) (lf 126454307012636)) (node (lf 1302559) (lf 123709085573325) (lf 3187075) (lf 136351925076026)) (node (lf 15906218155) (lf 53332287348821) (lf 3227973) (lf 15906218155))) (node (node (lf 5033287691) (lf 12685107355) (lf 127008828350631) (lf 3441023)) (node (lf 100615985504407) (lf 50033081294923) (lf 134156727894226) (lf 128653464518686)) (node (lf 15100780697) (lf 8265082710607389065360) (lf 3211543) (lf 16107814990)) (node (lf 63225878437907) (lf 136903761928345) (lf 3293523) (lf 63225878437907))) (node (node (lf 5301723147) (lf 12684992669) (lf 136905372803241) (lf 1179749)) (node (lf 32437673631771) (lf 129206509461643) (lf 16712114357) (lf 15435874339)) (node (lf 1482915) (lf 120410819158163) (lf 3309861) (lf 133055537627226)) (node (lf 7852171315) (lf 14698561690) (lf 3375457) (lf 7852171315))) (node (node (lf 3422773267) (lf 1745097) (lf 129207784521898) (lf 10201374744)) (node (lf 120407060603019) (lf 1695823) (lf 136905573990584) (lf 12214640694)) (node (lf 1035920284480454790) (lf 16443416787) (lf 3506487) (lf 136354877866086)) (node (lf 1396146674501730326) (lf 6376054863) (lf 3359083) (lf 1396146674501730326)))) (node (node (node (lf 11208302727) (lf 136901614182553) (lf 860261) (lf 3309941)) (node (lf 47830836387863) (lf 5973352521) (lf 1990771) (lf 136349911810076)) (node (lf 1288081172555022350) (lf 132505178595529) (lf 3285391) (lf 15033172035)) (node (lf 352271) (lf 66526426882073) (lf 3342663) (lf 352271))) (node (node (lf 10403045515) (lf 12550824107) (lf 127558852591782) (lf 10201727000)) (node (lf 819742003801809030) (lf 50033081278475) (lf 133605831098546) (lf 12214255651)) (node (lf 123155906789520) (lf 50033618231379) (lf 3244315) (lf 15033172054)) (node (lf 133602945179827) (lf 1117012018828214424) (lf 3424599) (lf 133602945179827))) (node (node (lf 5301854223) (lf 1499295) (lf 1117020816129196200) (lf 16241524850)) (node (lf 32437673615379) (lf 1053962173263995018) (lf 70926621122649) (lf 1966115)) (node (lf 98967590600866) (lf 119860996235410) (lf 3309867) (lf 128657893703776)) (node (lf 7852236853) (lf 53332555817037) (lf 3539297) (lf 7852236853))) (node (node (lf 14161191059) (lf 47834058006599) (lf 132507057873101) (lf 133051108442136)) (node (lf 120409073901723) (lf 12322848423588720623630) (lf 1999084) (lf 133053121708086)) (node (lf 15637749897) (lf 1098997070630109332) (lf 3440955) (lf 16242311282)) (node (lf 12282388647) (lf 53332555800657) (lf 3506539) (lf 12282388647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e16133826d0855 0x1e1e0a081470859 0xc223c4c2ab04f5 0x15123c5c30d054a) (w 0xea433e45458c66 0x46a3c6c7810ec2 0x1c5c1f4878f81ce 0x163a3c8c7590d7a)) (q (w 0x18a42a4458f8a5e 0x18a431347938bd2 0x1c2a3cbc58b0f2b 0x105421c479981ce) (w 0x189c31485d88f37 0x189e1f784048bb3 0x14323cec5450bad 0x1534296879f8c76))) (q (q (w 0x14323d1c11f0f43 0x18943d2c5310c62 0x1ea631986248f4f 0x18c23d5c79d0c4d) (w 0x18c628685d70c66 0x18cc2bd47ad880a 0x16642ea85568af7 0x1ec613987af82a2)) (q (w 0x17aa3d9c7a709d5 0x1ed621885eb8a56 0x15ba3d5c7ab0235 0xb4c1ea47a98f52) (w 0x1ee60bd84608f6f 0xc2c3c4c2ef0f11 0xc6c190827a8f77 0x153e297854e8637)))) (q (q (q (w 0x1ef63aa83e10d35 0xc2a3dfc2490d35 0xfac39e47c184fa 0xfc43a647c387d2) (w 0x4723e1c7c30e7e 0x1eec18647c581ce 0x5340e380108f77 0x15443158566838f)) (q (w 0x7ca2b3c1510376 0x7840e447c78416 0x8ac2bd85888f93 0x11f424947cb84ca) (w 0x1f3e26584ba8f9b 0x423e8c45509e5 0x17742ed47d38d9e 0x16a23eac58d0bb7))) (q (q (w 0x144c35845a98c1a 0x1f6628986748faf 0x15ca2d5c5dd0b55 0xfc435745298a52) (w 0x171e31985c68ae7 0x18bc2be47db8bae 0x1f7e289870a8fbb 0x423f0c5130e99)) (q (w 0x1b1400846d58daa 0x18de31b850c8d8b 0x158a3f1c2cb07b1 0xfdc39f452b8a56) (w 0xc5c13d47e587da 0x1aac1fc872a8fcf 0xfec1fb86ac8fd3 0x18cc2b747e98fd2))))) (q (q (q (q (w 0x1fae3cb84ea8adf 0x15da3f6c56f0b11 0x1fbe2a681f70a5a 0x15242dfc6290b7d) (w 0x16ea3f9c3910fe3 0x1fd631285bb8c66 0x16223fbc5290a91 0x1b0400847f98f4a)) (q (w 0x158c30686388d83 0x14bc2b245638a1a 0x1fee105874a8acb 0xe6c38047fd8de2) (w 0x175a3ffc6f50de2 0x14b42a648018b76 0x1bd410587648a5b 0x6f428f85689007))) (q (q (w 0x1b3c0af451f8aaa 0x20162c982728d9f 0x14960a885250ab1 0x156613981d90f5d) (w 0x13da3d7c2d507b1 0xfac35848078996 0x18c4201480987f2 0x1c2c1f587069017)) (q (w 0x203e2438492901b 0x11ca408c4cb0971 0x18bc2e44813882a 0x1af240bc5bd102b) (w 0xca420448198a22 0x206e26a845504f6 0x1d2a40ec4f709f6 0x132c279481f8a22)))) (q (q (q (w 0x208e2d4854a9043 0x20963a3844b0e85 0x1d92413c4870931 0x10fa414c5130a22) (w 0x10c034482b889e 0x47a034c30b060e 0x18a42d3482d8fe6 0x15ce2b986ac905f)) (q (w 0x15cc1fc83f50e79 0x20c616a83d48ae7 0x20ce38782490d2d 0x20d635e83f90e95) (w 0x1ab2365c6cb0021 0x2026404873f07de 0x1aec41bc40d0d6d 0x20ee206875e9073))) (q (q (w 0x20f634980d90e99 0x126a0bbc14902ed 0xab422f483f82f6 0x18ea22fc499092a) (w 0x15362a6863b8bba 0x210615582af0935 0x210e0ca819908e9 0xc2a2fbc6330bed)) (q (w 0x61c11748458522 0x21263148612908f 0x18cc307457f8afe 0x18bc2b846338b12) (w 0x18ac28a484b8c22 0x5440018551109b 0x13a2428c189109f 0xea427548538886)))))) (q (q (q (q (q (w 0x215e317861090ab 0x212e254884b03e9 0x15c4275838503e9 0x184429885270c4a) (w 0x13aa1c2c50b0c1e 0xe241c081f50f52 0xe0628583850956 0x179a1c2c1870349)) (q (w 0x1df21c4c6110c5e 0x145400145278416 0xa9414a45158a2e 0x14c6014830a8a2f) (w 0x145e18685170611 0x1a022b0c62f0ac1 0x1c5a2f3c2090416 0x3fc1eb460f830e))) (q (q (w 0x1ea60d9884a8c23 0x160a425c31f04f5 0x824338452f8a5e 0x215610688548b07) (w 0x106242cc1650861 0xb4c1864419829e 0x104021847690b7 0x1cbc1f5872a90bb)) (q (w 0x1f943e182d310bf 0x218e23e847290c3 0x140a432c4c109fd 0x21a62608867848a) (w 0x12b2435c47d09fd 0x1384253486d8366 0x1f963f2885e89c3 0x7d242fc37b09b5)))) (q (q (q (w 0x140a3f6c2650fda 0x11e4432486f83ca 0x13042814871894e 0x21d608083d690e7) (w 0x16042fec60d0bf9 0x14140f584fe8c1b 0x21e60d9822c90ef 0x8ba43dc18708d1)) (q (w 0x61c234887d8c1a 0x220631785f890ff 0xc2a441c37706c1 0x11e42824885863e) (w 0x22260978650910f 0x119430986290bf5 0x14bc1154613894e 0x223622684929117))) (q (q (w 0x11922b0c5610bf1 0x18ac2d945f988f2 0x223e19184088b67 0xc2a448c4d50a05) (w 0x18a42f448938516 0xf6401f83088c53 0x225e07d83d6912b 0x9ea44cc37b04f5)) (q (w 0xa9c13d489b8762 0x227e09183d8913b 0x13aa450c08707a9 0x130427948a3873e) (w 0x229e0f08220914b 0x13cc27b817d08b9 0x22ae2fe84689153 0xc1a456c31d0fcd))))) (q (q (q (q (w 0x199c00848af8646 0xc42685928ccf 0x6c4427459384e6 0x54c008484d8352) (w 0x22c6197827a82a7 0x1412459c40b0971 0xdec27f48b5848a 0x22e61ba83d4916f)) (q (w 0x22ee32883f70c9d 0x22f63a383f70e6d 0xf5a45fc2a70525 0xb4c18348c186aa) (w 0x13cc0be84f69187 0x147e28f8150918b 0x231e1fc809f0235 0x1002464c62f0a8d))) (q (q (w 0x205431a46318c62 0xadc15f85929197 0xab4152843e856f 0x233620a84b6857f) (w 0x233e281819909fd 0xf5c1ea804705b9 0x7d43fb811e91a3 0x79425984da91a7)) (q (w 0x14443f5826491ab 0x102409c83388fd7 0x12b246bc27904ee 0x139a46cc46b0452) (w 0x126a46dc4430982 0x23242e448dd8896 0xd2419f85928b93 0xd2631c850c867f)))) (q (q (q (w 0xece1d983ad04f5 0x13b431cc4430935 0xeac44d48c98426 0x22c619488b09137) (w 0x237e15e80d9079d 0x231c04f839d0fe5 0xc2c011806891c3 0xf343ed840091c7)) (q (w 0x14342a6811c8fb7 0x161c2d2454d80be 0xb1e00182c70a46 0xb342d2c48308e1) (w 0x70e0e184b891cb 0x7d23d0c7a10235 0x1fc408f47f78fee 0x1fcc08d48e7871e))) (q (q (w 0x10ea474c0ad0fe7 0x1012475c16f089e 0x39c3d048ed8626 0x143431d85c291df) (w 0x18d4286463b8722 0x166e2cd82728c6b 0x1022478c4d1096d 0x124427948f3861e)) (q (w 0x23de056811e91eb 0x18ea2e1c5dd0b85 0x14bc31e463b815a 0x18d247cc50d0462) (w 0x16442bc462f8c5e 0x14340fa863d0af3 0x13e610d84f88b23 0x23ee1848025060d))))))) (q (q (q (q (q (q (w 0x23ea47ec21b09ed 0x23ec14a48ff8646 0x2b408d4901860e 0x16642ea861e9207) (w 0x13ea482c273098e 0x241e229843b02f2 0x114c484c16f0875 0x133c0df84b89217)) (q (w 0x165e2cb8272921b 0x10e421d802b0525 0x24461488440921f 0x1ee621c87b90881) (w 0x8bc2bec62f0af9 0x244e22584f28c5f 0x13fa48ac0230615 0xb3c1ea49178996))) (q (q (w 0x8c607382309233 0x22b448dc2cd1201 0x5ec22e491d84f6 0x248607383ce923f) (w 0x13b22ccc59904e5 0x176427347a78f4e 0x248e224842a8bb3 0x7d22e6c5dd0b99)) (q (w 0x13408a4925815a 0x15f62be822c924f 0x11cc238804905b5 0x24ae3cb82649253) (w 0x13fa2f4c82f0bd1 0x232c1e6482f89a2 0xa0c17e48cb8a1a 0x8e40ca8192925b)))) (q (q (q (w 0x24c62258492925f 0x73220bc14f082d 0x5240ba41cd829a 0x106e0a7841a82eb) (w 0x73a0c9c14b0325 0x5340e541cf829a 0x7260a681c88397 0x24ba3e4c14d0f91)) (q (w 0x107c223492f829a 0x131e21184c6888f 0xb22313c5130c4d 0x9a416242c984d2) (w 0x6360a1818c858b 0x1322224c41f0891 0x5140de44c98846 0x6ee0a281ba837b))) (q (q (w 0x11ea0dcc1450371 0x9ac1a9447b8842 0xd3e135834e86a7 0x5aa1a8c26b06a1) (w 0x99c144416b8282 0x10460a384108513 0x104a207c147081d 0x143c42a4413828e)) (q (w 0x1e3e1fa878e90ab 0x159a499c3ef0f89 0x9a41634567828a 0x21460a18850858f) (w 0x238215bc269056d 0x9ac19f48e187de 0x1eae1f787aa867f 0xa3edc3e90fb5))))) (q (q (q (q (w 0x148c00145218a42 0x146628c80028a47 0xa28dc51b0005 0x15440a840038a3a) (w 0x15462a981508a3b 0x5422a9c55502a1 0x165413941518aae 0x143631e850c84e7)) (q (w 0x17822a1c5dd0a85 0x18ac2ce45558c56 0x14d631585348aaf 0x173a2adc62b0ab5) (w 0x18b428c45958c5a 0x154631685508a33 0x146a139c62d04e5 0x188c2cb451b8c46))) (q (q (w 0xe30580028b2f 0x14ea2a9c60b0aa5 0x17542d1453b8baa 0x168e2ea85b68b3b) (w 0x14822dbc5d50ba5 0x17542cc45218baa 0x15b62c3856c8b33 0x42291c5870a45)) (q (w 0x55c00841498292 0x53e0a7801082af 0x420a5c14b0021 0x554008414d829a) (w 0x161e363801082ab 0x422e7c6a30021 0x1b9400845d38db2 0x177637080108bab)))) (q (q (q (w 0x422f0c6e90021 0x191c008460b8dba 0x26004815e8023 0x57a006c00d02bd) (w 0x9b4208400f801e 0x103e136840e82bf 0x57a208c26d0825 0x1074207415f883a)) (q (w 0x104620e8410881f 0x240a209c37711a9 0xfe431d462387f2 0x18b6044835e8c57) (w 0x13fa31dc2bd1259 0x240a6463d91ea 0x9241324647801a 0x12e2363c2130d47))) (q (q (w 0x121c27f462d8c5a 0x1b7622287b08db3 0xf62370c5210ad5 0x35c11642d185a2) (w 0xb2c48046e58492 0x235626584b68dd3 0x240e25c8377097d 0x208e18188230239)) (q (w 0xc2c183804305bd 0x140c0cc848e925b 0x48c1eb493589fe 0x2ac0528522926f) (w 0x13344894939823e 0x24f629185b89277 0x22ca49fc0d9118d 0xcf41eb48b3834e)))))) (q (q (q (q (q (w 0x24ea4a1c0d11283 0x112c40749458756 0x129c42485a6928f 0x25263fc82648b4f) (w 0x10c00282950615 0x24044a6c2df1297 0x25461bb8502929f 0x129a4a9c2530a05)) (q (w 0x17c4223495590ae 0x17f42e049578aa2 0xa0c206838d08ca 0xf624acc347057a) (w 0x1443e0495b81fe 0x148c2cf82888f83 0x257e26a893492bb 0xad44b0c0d107b1))) (q (q (w 0x259626a84fe92c7 0x259e19e82b507a9 0x136a4b4c1eb0a09 0x21242e541eb83d6) (w 0x172e221849289b7 0x7ae27f81eb0a09 0x18224b5c47b08c9 0x22dc0f5496d8a4a)) (q (w 0x25c6226843892df 0x25ce15482a50925 0x25d624c82ad0929 0xa141c880150605) (w 0x25de20a8470850b 0x25e627681db098d 0x139a4bdc16f087d 0x134c25c497992f2)))) (q (q (q (w 0x11f424388d092fb 0xb9c17182fc92ff 0x260e13e84389303 0xe341c8807506a5) (w 0x261e22384e6930b 0x17462cb85d107cd 0x262623f82cf08e1 0x262e17682e308c9)) (q (w 0x64a4c6c5250be9 0xb641ec498f832a 0xbe01781809323 0x264e22082a90875) (w 0x10aa4cac2370a09 0xabc3e649978b96 0x70425c49998556 0x21c1b0499b89a6))) (q (q (w 0xb3c48c899d87b2 0xa0c1c6499f84f2 0x268e15a83d89343 0xbc44cec99d07a9) (w 0x9e424381ea934b 0x21c16e83d8934f 0x26a646883610016 0x21a63d9886904c9)) (q (w 0x5d24d5c20504c9 0x26b621d84390056 0x13da4d7c0c909ed 0x26b24d8c205072a) (w 0x10ec48384fb03fa 0xd2c052839283fb 0x26d623f84709367 0x10e24dbc45504f5))))) (q (q (q (q (w 0xa9c48749b988a2 0xebc13d49bb8872 0x27c3d549bd876e 0x12144218504937f) (w 0x270607a83d69087 0x26ea0fec44b03f9 0x85427a49c38896 0xb3c2d249c589ae)) (q (w 0x271e12885048b4b 0x93c28149c9890a 0xbbc4ce49cb89ae 0x18dc42484a6939b) (w 0x274613b89a8939f 0x14124e9c21509ed 0x13ea4eac48504ae 0x276622989d78432))) (q (q (w 0x11f44edc4570929 0x277e45887cc93bb 0x13fa4f0c30f0935 0xd1c4d049e38906) (w 0x279642486369343 0x26b24e9c4cf13a5 0xd6c25f49e7920e 0x27ae23c850093d3)) (q (w 0x2140fd82410391 0xbc41ea49ed83c2 0x27c6244850093df 0x27ce13d8487122d) (w 0x18b425b49f586aa 0x27de03885208c5b 0x26724fcc5550a39 0x9ea4fdc7b706ea)))) (q (q (q (w 0xa9c48049fd88fe 0xdd43db49ff860e 0x280e165899c9403 0xa22502c2cd04f5) (w 0x148c163859f04de 0xf3400e803b00e2 0x281e1c7838d0796 0x22a2504c1970325)) (q (w 0x1322454c27709aa 0x282e25384ad03ae 0x1eda506c4d504f5 0x86c4f34a0f86ee) (w 0x257c13d49e789f6 0x280e13c8a0292bf 0x24e2508c96504f5 0xa22509c11d01aa))) (q (q (w 0x28561c7838d003a 0x21aa503c347140d 0x1041844a1786ee 0x286616b84770083) (w 0x11f44cc88b70771 0x26d616689b49437 0xc2250ec1d30acd 0x110c21f4a1f856a)) (q (w 0x288e16b83089443 0xc1a512c4cd096d 0xc644254a27859a 0x246e13a891a9097) (w 0x2664514c8b704f5 0x26ac27a4a2b88fa 0x9e41dc4a2d8b1e 0x8ec1eb43b984ea)))))))) (q (q (q (q (q (q (q (w 0x13441aa8503097a 0x16ec2e38a06897b 0xf5a2ddc4010bae 0x62c23545c786ae) (w 0x24460b98910940f 0x10fa4e0c35b1381 0x1ee2517c1730522 0x1012518c439055e)) (q (w 0x87c27d45d98bb2 0xa2c4dc4a3388a6 0x28d6124822e9373 0x9ea51bc30f0f59) (w 0x86427a4a3985e6 0x5cc4154a3b88a6 0xa34185482b8522 0x28fe1a3838e947b))) (q (q (w 0x239a520c3470719 0x24b2473c09f068e 0x290e13a82a71332 0x75c0dc856d0b35) (w 0x291645684088adb 0x140a523c4d709ed 0x121c5064a4989ae 0x13d2525c5050a06)) (q (w 0x135c2804a4d86f6 0x234e04e88d2949f 0x1354528c49109fd 0x294e26a84f31162) (w 0x7da4aac9550b79 0x13bc27f4a558af2 0x234252bc4870926 0x226a52cc27b06ea)))) (q (q (q (w 0x148430f4a5b862e 0x297e277849294bb 0x1ee2530c0dd0799 0x20c0a447b9882a) (w 0xdbc2ac4027804e 0x43e087810d05d6 0x1c02175c1330de9 0x105423b436f8426)) (q (w 0x298e1d486308ab3 0x148a532c0770acd 0x1482533c0df01c6 0x11ea534c0e101ca) (w 0x83c13242e985d2 0xcb44134a6b848e 0x3c00686c094db 0x1f6e1f087da94df))) (q (q (w 0x12da537c00914dd 0x1054538c37b06ea 0x29d61ba835e94e7 0x189a53bc2f308e9) (w 0xdc16348019002 0x1ee03d856694f3 0xf6253dc2d313f5 0x95428148a19142)) (q (w 0x20b604f882c94fb 0x205e1e888170719 0xef61de82770781 0x9ea1e0c5130f3d) (w 0x133c25c4a7f855e 0xfd408e4a818382 0xa2c13d4a8381b2 0x22da543c7e3150b))))) (q (q (q (q (w 0x21942534a8988f2 0x265e2f589969517 0xc1a546c0630615 0xe242534a8f863e) (w 0x2a2654484649523 0x1fb2549c2ef066d 0x1fb6124850b0412 0x12fc25b81e50391)) (q (w 0x11040bd8174952b 0xc9c32a4a978872 0x11c254dc7611533 0x10fa504c4771412) (w 0x59c4274a9d855e 0x2a860d984aa953f 0x7ca551c8570955 0x10744274aa58366))) (q (q (w 0x79c1104aa784da 0x1102554c4f7118a 0x9ea012c023004a 0x3cc1ec4aab9082) (w 0x1f0c43083d8955b 0x221e443846890c3 0x2abe3a383eb0ec1 0x1252558c1650eb9)) (q (w 0x103423c87fb104a 0x1624235846904ca 0x8ac2c0857b0bfa 0x1fc49347fb8366) (w 0xf5c28288830912 0x924347812b0a06 0x1fee3a487fb048a 0x134c2448091124d)))) (q (q (q (w 0xf5c28289c106ee 0x1a3c094812b0a06 0x160a048c2450492 0x1bc428582651112) (w 0x22122c1c80904be 0x9ec3e98825851a 0x102c25f88c106b6 0x17dc115846b034e)) (q (w 0x1fec2c185890af6 0xb544308745030e 0x49c1ec82b50596 0x974406825f0de2) (w 0x1f0c55787e50246 0x1fec048850b1012 0xb2c16a8745030e 0x1bc41ec8861056a))) (q (q (w 0x97c3f28aaf0a16 0x2024091825d101a 0x230413d40918f86 0x1b541ad83d68af7) (w 0xb54165857b104a 0x2abc04883eb07b2 0x1f0c4048123024e 0x2a6c24c45838fca)) (q (w 0x16042fe846908f2 0x2abc1ec82b50456 0x21843af81870fca 0x1d8c0d987c30246) (w 0x1bd412e880d0b06 0x202412f809107d6 0x160e4a883d68b03 0x1a4c3e1c12b0ca9)))))) (q (q (q (q (q (w 0x2441f585810492 0x246404825d101a 0x18e21f5c44b0875 0x4cc3294581861e) (w 0x18e61f885730122 0x2a72033c0671089 0x6cc3f647e58516 0x1fee20687528fdb)) (q (w 0x22a2404c2a90529 0x1022406c8ad080e 0xa9c14a48619136 0x221620684a8852b) (w 0x124a0e1c4cb0385 0x1214323488988aa 0x1f240f0823f08e6 0x140a493c4f7118a))) (q (q (w 0x254626584b90466 0x25443e48a7f09e9 0x12e425b8089124e 0x94428049278996) (w 0x1f240f08647090a 0x249a4a8c4f7118a 0x2244f1895114e2 0x249e26584b9096e)) (q (w 0x254623982f108ed 0x29fe327805f0c85 0x69254dc2830601 0x17c3d145638ac6) (w 0x2ac655886f4955f 0x1a32559c0ad071d 0x2ad638286ab01ae 0x1c4c35c80d70d35)))) (q (q (q (w 0x1dcc1418302956f 0x222c2864ab98e6e 0x3400485d49117 0x3400486c49577) (w 0x342e74abd801e 0xa4a55fc00f0012 0x10542204ac19326 0x2b1620a843a9587)) (q (w 0x126a563c413119d 0xf843444ac99162 0x11f424a4acb8e16 0x2b3e15e82fc959b) (w 0x1bba568c4cb0a01 0x103437c4ad38506 0xcac198827a95ab 0x13dc157891e8663))) (q (q (w 0x3dc1ec491f89ea 0x9e419b4ad785b2 0x2b6e141892295b3 0x2b7603080630b9d) (w 0x20fa56fca710811 0x116421d8439054a 0x2b8e258841895c3 0x25a623e896910d5)) (q (w 0x1412572c44b0929 0x12244ba4ae78912 0x1ab41cd85d895d3 0xf5c02381048bb3) (w 0x110c2ec4aeb87aa 0x13fc26086bd092a 0x24435885131422 0x2ba43218335065a))))) (q (q (q (q (w 0x14022ecc489061e 0x18c2574c4d7049e 0x115c24d4aed8a26 0x87c129813c95df) (w 0xcd426a84fd0a06 0x2bce458840895e3 0x101257ac5131291 0x9942c685db13c2)) (q (w 0x140c10282450a26 0x2441ca845709ea 0xb9c3d849e187fa 0x1014200837303ba) (w 0x14f42eb8265018e 0x82405087a50b12 0x9ec3568665052e 0x1aa43508487137a))) (q (q (w 0xff404883950d66 0x31e24a86a50a26 0x77641c89e50951 0x135422b825b018d) (w 0xca440740c793c2 0x115c06386b11136 0x1eb41ce86ac818f 0x1ac4289849b061e)) (q (w 0x87c3328af30122 0x31c46284fb09aa 0x31e4e58abf08ae 0x1a9435a81b303b9) (w 0x106c0bc82190876 0x130422b89dd09f6 0x31c35384cb0d76 0x23141fe80910a26)))) (q (q (q (w 0x2bcc26a88c4818f 0x140a063c0c70d62 0xdce26b81dd83ce 0x2afc29ec4d709ee) (w 0x1b6444d40c7818e 0x10ac14087b0901f 0xd2431882e70bd6 0x29c441c85130f5a)) (q (w 0x121c13d86ad06ca 0x1acc35486a109fe 0x2440e88443072a 0x105c22a880f0d62) (w 0x112c35a84ef10d6 0x203e0638457157e 0x144c2028a2d0bbd 0x1ac426a8503048a))) (q (q (w 0x121c44d827b0122 0xaac1878395092a 0x31e40780c70936 0x9ea2efc2bd079d) (w 0x3e41eb480f8666 0x17a62f4842a81f3 0x119a4f0ca910855 0xa9c3cd49e5830e)) (q (w 0x120c4bb4a2d855e 0x11f435c4a91859a 0xb5c57cc97715ef 0x9ec47883590b9e) (w 0x1054148828b1522 0x2a46024819291e3 0x2a4457dc1950a09 0x8e42824afd88de))))))) (q (q (q (q (q (q (w 0xd7a11cc46f15fa 0xb3c57ec293000e 0xd6c2e74aff84f6 0x2bfc13a828f1252) (w 0x12411c84bf1206 0x8e6478841508de 0x8e4147caf708e5 0x25f211ccaf9082a)) (q (w 0x2a5c55f81bf837e 0x11040bd8005031e 0x63e11c879b082a 0x134c25c81c10325) (w 0x5ec0cb8abf0383 0x8e43cd84150882 0x5740e048f1831e 0x14120c7c18f082a))) (q (q (w 0x63c55f819511e2 0x1e6c20a844102f6 0x176424c418f8472 0x10540c7828e8383) (w 0x8e61698308831f 0xd22147c2570a11 0x19aa3dac40d0f6a 0x1182478c717073e)) (q (w 0xe7c33a4af7855a 0xe743b24af98736 0x19c257ccaf90d02 0x199257fc73f0752) (w 0x2240e64b018752 0x12b2259c1e50966 0x1d2a1c4c42b0712 0x1d8a57ccaf915fe)))) (q (q (q (w 0x13257fc67f073a 0x63c35d404d85ea 0x96c12f86a69607 0x2c1e02f86ee960b) (w 0x2c262cd80530a45 0x2262585c4d904f5 0xaac282850305e6 0x2b760328adc9133)) (q (w 0x191a490c3f51241 0xc7c4444647801e 0x2ace1fc8ab2961b 0x237a51fc3f1147d) (w 0xfcc31d48df87e6 0x1f161fa87c48c77 0x26ca4d0c3f31341 0xaac52149b387f2))) (q (q (w 0x23de1fc88f69487 0x2a9a1e0c3ef0781 0x144c1324aa7828e 0xa161fb8284961f) (w 0x205a374c2750dd1 0xfd4473481787e2 0x2a7e0a08a9e91cf 0x20b236ec41f0db9)) (q (w 0xfe449c482d87f2 0x232628888c89273 0x2fa2ddc3e90b75 0x290205ec0bd000e) (w 0xfdc4ac40bf87e2 0x14003810492b3 0x2c46206842c9483 0x10aa589c2d307b1))))) (q (q (q (q (w 0xb442bd4b158942 0x11cc5488470962f 0x2c66140833e9523 0x178258dc2590a05) (w 0x2c76004800d001e 0x145a560cac10881 0x1cfa58fc00505ae 0x2c863b1874d147e)) (q (w 0x702591c2bd08d5 0xbd402741c18912 0xbd61a384a6809f 0x24006800f029d) (w 0x2c9e0078148964b 0x21822c2c5530b09 0x101c4ff4b298596 0x35406985229657))) (q (q (w 0x12e0258110965b 0x44615682ab09f5 0x2b02597c3b50175 0xa0c3554b3182de) (w 0x2cd616989009667 0x2cde35d818f0d6d 0x2c9259cc1b303e9 0xc0a59dc2150432)) (q (w 0x199a59ec79f0b56 0x199e004800d001e 0x3c00680090c15 0x3c004814a967f) (w 0x3400486ca9683 0x59437746cb801e 0x121c2824b438e66 0x35c3484b4584f6)))) (q (q (q (w 0x2d2608e87c5168f 0x13d25a5c44b1359 0xaf43a64b4d8996 0x39c5a34b4f8e5e) (w 0x2b404e8670968f 0x1bac0c386fa96a3 0x2d56287880a96a7 0x1d8c33f850f14c5)) (q (w 0x2436a4a638122 0x1eb25abc00d001e 0x39c3414b598a1e 0x27c3834b5b81ba) (w 0x1bc25aec66b0d4e 0x2d7e5a88669013e 0x3400780090ba5 0x2aee0078aba8ba7))) (q (q (w 0x11e45b0c2b508d1 0x1c040b2877696c7 0x2d9e193849a96cb 0x1022411c3fb1045) (w 0x17c1814b69854a 0x2b40fb4b6b8506 0x10b426088b296db 0x14a431484e90f8e)) (q (w 0xc9c24b48b38f2a 0x2dbe0d881f8892f 0x76c0a84b7180e2 0x135c41441db8846) (w 0x2dd602f872e96e7 0x2a825bbc05f023d 0xaf43b84aa1868e 0x2de618082ff0506)))))) (q (q (q (q (q (w 0x1b2a5bdc5110f01 0xefa5bec21d043e 0x2e064208b7f86f6 0x23b25c1c213161d) (w 0xd6c43a48ed874a 0x2e1e0318844970b 0x119a5c4c051143d 0xb4c4504b8b8bfa)) (q (w 0x2e3e16988fa971b 0x2e4603082d50611 0x13d25c9c0e30a29 0xed427b4b958896) (w 0x2e6619a8498972f 0x11d21f7c3ef1291 0x26aa5cdc47f059a 0xb4c2b94b9d8b1e))) (q (q (w 0x7c43d04b9f8fd2 0x240c1af4ba18afa 0xc5c3744ba3897e 0x1d2c57c8b58974b) (w 0x14525d3c73f0122 0x95c3674ba98152 0x113c5664bab84aa 0x2ebe2658502975b)) (q (w 0x105a429c4c110a5 0x1cfa5d8c44b10d6 0x132257ac09115ea 0x78c437436b86d6) (w 0x142409a804c90df 0x1f40ae81e5022a 0x73c0e5800b010a 0x4d40cd804c8397)))) (q (q (q (w 0x2c042807d022a 0x141425884b3152a 0x2b22026c1cb0a06 0x3ac47c411588aa) (w 0x73e4b482588397 0x202a258c1b30af9 0x2a408f4ac987c2 0x37c071851500b2)) (q (w 0xf045d0851d0a5a 0x81c1f74ba187de 0x102c4f24ba19742 0x10c40c384109767) (w 0x2c400a801d034a 0x6c428e85550a6a 0x7cc0fb8aa50352 0xa7422441a982ca))) (q (q (w 0x15f25dac42d0862 0x14342bc81b116e2 0x69408c81f896e3 0x2e4e06f8b92976f) (w 0x28c5d44bb98a3a 0x222e0c3888a9753 0x6a25d0c5131741 0x15942bc86291706)) (q (w 0x144c28686370b1e 0x1c6c3a587fd1742 0x1cfc04886cd0e82 0x69c4454ba18de2) (w 0x2eee49388110e8a 0x13d4221842d0816 0x18dc31481650996 0x2b343a34bbd8de2))))) (q (q (q (q (w 0x148400e842f0886 0x7e43a2818502a2 0x1d240d9888b0456 0x2c3c1028207177a) (w 0x1f742c785790c52 0x18d4286863716e2 0x24436687410e36 0x1bc40b2873f0a26)) (q (w 0x2bd25b8c7071742 0x2b943a34af58ffa 0x1d140c3846708f2 0x22045dd840b082a) (w 0x121c13d4ba18c6a 0x144c5d087429777 0x2e8638380910e7e 0x12b25dec4d51095))) (q (q (w 0x103c1b5c4a906d6 0x147429285550c42 0x6740f94bbf840e 0x215c2bc822b177e) (w 0x222c31a850d0fba 0x1d045d087490366 0x24437887070d9a 0x2e8626e873f0a26)) (q (w 0x2bd25e0c415124d 0x131a57acb711742 0xea442a8aed06e2 0x149402986210352) (w 0x8940d28015109a 0x18a43e381f7154a 0x18dc2b285790f2a 0x91c28981650a1a)))) (q (q (q (w 0xea419388c88353 0x14c02b80b10e56 0x21343a386510a6a 0x8940d280150a3a) (w 0x1c6c3e381f70362 0x6c612386cd0e82 0x105425c88530875 0x214e172847a8a6b)) (q (w 0x1d14576c46b08ce 0x18240d382250a6a 0x91c36687410a4a 0x13b40268af896e3) (w 0x105429a843b0886 0x1a3c122873f0a26 0x1d2c3838af50492 0xec4fb404d8ffa))) (q (q (w 0x1d140c3846b11f2 0x57c5b88591009a 0x58c0a8851d0aaa 0x15e43ca81b102c2) (w 0x143431b88810aca 0x91c289849f0c6a 0x1d2c3fe81a90e86 0x1bc4048873f15ea)) (q (w 0x1c6c3a086cd0e0e 0x14840c281ca809b 0x12b42618075069e 0x168c31a88570952) (w 0x2e9c174846882bf 0x2c429080c30076 0x61c47c8b9300e2 0x1554304815f081e))))))))) (q (q (q (q (q (q (q (q (w 0x54428e85250a76 0x22042bc8aa502c6 0x6cc31a850d0b22 0x1c6c0d4804d0e92) (w 0x24437886cd0e82 0x2bd4123873f0a26 0x1363fe874b0e0e 0x2a92058c8730955)) (q (w 0x2ebc3a4815f84c6 0x2440b2850d0af2 0x6a6122873f0a26 0x221a0d8c26303e5) (w 0x1e405841cb8076 0x61c47c81cb0a42 0x1554310836b081e 0x58c0a8851d0a4a))) (q (q (w 0x220442b857902be 0x1d240d986350a1a 0x1d0438d81a9175e 0x1cfc28980910d9a) (w 0x13426e8247048a 0x136378870715ea 0x54420784c50951 0x14c29040b18bc6)) (q (w 0x2240e441a980b2 0xba626885028397 0xcd41a7c47d0931 0x194409982608a6b) (w 0x2d7c356404d809a 0x1556191849a8a77 0xf621f7c51307dd 0x1b3a2d1c477008a)))) (q (q (q (w 0x26da2f1c2150432 0x122e24c849b0916 0x122c407c32d101d 0x21ce0c3822a8917) (w 0x8bc11580771439 0x2be451b88c8936f 0x1e94312874b0ce2 0x27de048873f0a26)) (q (w 0x142250ec9891421 0x27d41af4a37848a 0x12dc53881c51082 0x2bd626584b9100e) (w 0x13da5b8c0b50fa5 0x271426b845d055e 0x5f60be89089743 0x134413d832d0ca1))) (q (q (w 0x11f41a7897510d6 0x2e9e0ca8ae69213 0x218c23880490326 0x242623e89090832) (w 0x22325e1c415037d 0x15343954bc58666 0x1ab406b8651064e 0x14145d5868f04be)) (q (w 0x11f4484834f175a 0x144c048804d0e0e 0x4d4347454d8e7e 0x15343a349098492) (w 0x2eae4db82648a9b 0x13a4276836d098d 0x564244845e86db 0x25b64b6847a898f))))) (q (q (q (q (w 0x22044f2885308d5 0x18045ce818090a7 0xa4c20589e5005a 0x10ec21f8479057e) (w 0x5bc24a849b16ce 0xccc24d4181889e 0x4bc3564293889a 0x4d4383868f01ae)) (q (w 0x24243838187045e 0x194428689f70a5e 0x1d1439f85130122 0x15362a687470e0e) (w 0x1944484c32d1421 0x27de23e834f12ea 0x2bd40d382050f95 0x1f2e02687071022))) (q (q (w 0x1494172860908f5 0x6b457ac9e508d6 0x103431a888b1102 0x1b343a087cb0e92) (w 0x18d23e5c707030e 0x18243a4840d10a6 0x9141238525175e 0x1d1420b81870f96)) (q (w 0x1b343a0874313ee 0x2b323e5c5130e0e 0x27de3e588538896 0x194424481810d9d) (w 0x112c4e2870715ca 0xa3a0c0c745009a 0x24c44b9890f177a 0x242c21c86cf0912)))) (q (q (q (w 0x9243478baf0836 0x27144fb8181048a 0x24438387cb0896 0x1d1c026873f0a26) (w 0x220423541818a9a 0x2ed2147c40d0c6a 0x12622a6c5250bea 0x97c2b947cb93fa)) (q (w 0x27f602f87c493ef 0x9ea5cec1a902a1 0x7144f44bc788b2 0x1d2c28887f893d3) (w 0x19c4363868e8ff3 0xcd420483b30272 0x1fe43a3865114da 0x604383874b0a22))) (q (q (w 0x226c2f1881c8d8f 0x297a2f1c4870912 0x13fc26a8af31162 0x13436387470bc6) (w 0xc8c24c46c78302 0x1343fcc25f0fd2 0x297e36381810e8e 0x23225e4ca431299)) (q (w 0x11a25e5c5fb0f2a 0x9144954b899712 0x2e04221850309da 0xecc33882130936) (w 0x1fa4191888f072a 0x1b1c285804d04be 0x297c24381810e96 0x97c3f4450b8e8e)))))) (q (q (q (q (q (w 0x178e2f187f89257 0x1d1a3fcc8a91489 0x134363850b0bc6 0x82c34341818302) (w 0x6f637081bc8a17 0x3b22f1c44f16cd 0xe4a076c51b0a7e 0x6f229fc26704d6)) (q (w 0x188a0dec14500ee 0x932363c0ad0fee 0x16160ea824d8b0a 0x3b2370c2070a39) (w 0x249a076c05500b6 0x66457244b5896a 0x297e02c8a688fef 0x2bba5c0c1350ca9))) (q (q (w 0x2c1c3524bcd864e 0x179c1b78668960f 0x2d7c050866486df 0x2f4604f8b76979f) (w 0x13da5a0c00d1681 0x18b25e9c4d7043a 0xe0c1e64bd58996 0x28142384bd78b9a)) (q (w 0x2f6e17182c697b3 0xd9c17080591611 0xf341e78a83069a 0x18c440a829f0a9e) (w 0xf8431a880b0a1a 0x2f5c3d043cd81b2 0xe3a584c6310f3e 0x18c43d085c3078e)))) (q (q (q (w 0x82c3244bd78f3e 0x2f7e1328bdd8cc2 0x1d525f0c20b1291 0x180a5f1c69b01b2) (w 0xf8c2cd4be58a2a 0x92c2924be787ca 0x1a945f086bc97d3 0x2fae289873e97c3)) (q (w 0x2a82584c0e71611 0x1e822bfc8790afe 0x139a550caaf156a 0x2a4a5f6c423083e) (w 0x112c27d4bef92ea 0x1cf405686f297e3 0x205417083ce8e7b 0xb861ef86351016))) (q (q (w 0x42600280070211 0x1df25f9c0e70dd5 0x1c94427460f8c1e 0x14dc059484f8ed6) (w 0x121412b8ad097eb 0x99c134882297ef 0x29a405287a097f3 0x2d9a534c0590352)) (q (w 0x156c0b54bfb88b2 0x7440a8455b8a3a 0x2ffe05a85ce97fb 0x300610e84cf09ed) (w 0x1482601c2830861 0x142c34f4035806a 0x1bbc105873a8a17 0x29bc1058b1c980b))))) (q (q (q (q (w 0x87c22984f4980f 0x95c12a8abc9813 0x2400785dc9817 0xd1c2564c0d801a) (w 0x3ac2904c0f8366 0x120c5ec40eb81d2 0xcf41ed4bd984f6 0x30461a0859287b7)) (q (w 0x46429182e10b35 0xe42609c05300b2 0x25e258cc38f1632 0x187c2cd8c15888a) (w 0x18c4534852307ba 0x1640298b19014a 0x16fc3d286250736 0xf7c3184a698c6e))) (q (q (w 0x8c2534c39b14d2 0xf8446f4231830e 0x39416183d091bf 0x1c4446f86888587) (w 0x2c660b28b1091bf 0x305e39a89a10ee1 0x2e8a60cc39b0f65 0x61c3bc4c1b8c8e)) (q (w 0x17c3534c1d8e26 0x27c5eb4c1f8e0a 0x2c9460d4bd7873a 0xa0c3b94c1b801e) (w 0x1c4c4fe87549843 0x291e10a8a469847 0x30962ac819712ed 0x309e3378ab5118d)))) (q (q (q (w 0x172608e85c90bbd 0x20422efc2d31411 0x29c43164c298c8e 0x29c422d83ba8c5b) (w 0x2a4222dcb4d100e 0x217458f4c2b88fa 0x194c073864a985b 0xe408e4c2f8236)) (q (w 0x14342968565034a 0x11da618c0530f3e 0x2459341918322 0x39c3964b27801a) (w 0x47c08d805f183e 0x247e265891e9867 0x1c2261ac1e50399 0x1443dd4acb9596))) (q (q (w 0x1a2406c8708986f 0x30ee01581769873 0x11da61ec1a90ad5 0xde40674c3f8296) (w 0x19f41ce874686f3 0x13e0cd804e9883 0x2f3a0cdc14103b5 0x94c60541db83da)) (q (w 0x2a6e1fb8a9a979f 0xb0a567c3f3159d 0xfdc5b542c387ea 0xfb61f688ec87eb) (w 0x2f4208ac2770229 0xfe447448ed87ee 0x25b6210896c91d3 0x21321f8c3f116f1))))))) (q (q (q (q (q (q (w 0xfec557484d828a 0xfce1f98b3c87f7 0xf32509c3f91425 0x143c1f643cd87d2) (w 0xfb6268893487d3 0x2b62557c25715cd 0x2fc38d4ad984ee 0x2d0259ec2670e4e)) (q (w 0x3743ed4197832e 0x140c4d38b0a8fb7 0x2cce59986b49683 0x2dae330839f0c7d) (w 0x1c1a252c4a508d5 0x14fc38d48f191e2 0x3c0a48ac08a7f 0x1d42007c009001a))) (q (q (w 0x1c2a5bcc69701ba 0x5aa5e8c7070736 0x15442b3855d0002 0x10844f24001828a) (w 0x6940ea8001083a 0x14ac0c38231045e 0x151c2a587dd1102 0x61c47c400181ce)) (q (w 0x3441eb8b468843 0x2c741cd8b568aa3 0x309c3554c0b8d9e 0x1d1c1cd8760984f) (w 0x2f4438b4c438f02 0x311e1f08758988b 0xf62624c24510fd 0x80a625c2d501fa)))) (q (q (q (w 0xf343ba4c4d840a 0x1d9c35a86970ea2 0x2ffa627c6d70e42 0x18451140b7816e) (w 0x2ffe1cd81809447 0x1ef4628c12b0cb9 0xe3c0c04c538c62 0x754039884e98ab)) (q (w 0x1de460e8231045e 0x39c286852f0dbe 0x4d43de484f8e26 0xc3c3138b550f1a) (w 0x16432e884f1446 0x308c47789330e6e 0xc438983fd0eaa 0x1e7c29687a50bae))) (q (q (w 0x69421483028f1b 0x307439b846b00be 0xad416c82d50ef2 0x9240cf862e8853) (w 0xf62511c69b023a 0x97c35c878d0852 0x18d42d585651102 0x1dcc12d879f0a1a)) (q (w 0x9940ec81508853 0xe94124810d0b32 0x314c34d87bd0742 0x1dac39286df01e2) (w 0xb843d285410b12 0x213a078c0d10eaa 0x308c02c8737163e 0x3c435c87a1023a))))) (q (q (q (q (w 0x34401887130eaa 0x3c63cf852d007e 0x3f407b8a230d71 0x1c4c3cf852d01e2) (w 0x3c612d842901a2 0x31443de8bff0c61 0x25e414c8b14821b 0x2ffc2228b5909ce)) (q (w 0x24841e883dd1826 0x213c30f8463058e 0x16402981a905c2 0x308c477893301ce) (w 0x1b7c3aa810d0d72 0x1bc389876b0e4a 0x173429687a50c4a 0x43631b86290f3e))) (q (q (w 0x2e0c32e812f0cf9 0x1624628869b0492 0x307414741d98f4a 0x9f439b88c30ef2) (w 0x6043bf838d07ea 0xf5c15a833d06b6 0x16ac5ac830f07b2 0x1ae4621879f0b86)) (q (w 0x1c4c1fe810d03b2 0x3bc3de410d8bba 0xe3405940ef81f6 0x25e421582130942) (w 0x111414c87a709ce 0x16bc29c831504e2 0x6a428a80030c3e 0x47402f805900a6)))) (q (q (q (w 0xb9c07786b90f42 0x189429685c30c52 0x1e7c31b8b590c62 0x1bc39286df0f4a) (w 0x17740868bff01a2 0x1dcc12d81ed01e2 0x3c609a867c81df 0xd2086c2451355)) (q (w 0x1e0201ac151002a 0x91c0dd40ef81de 0x5140a384ac83b3 0xa042cd852304e3) (w 0x28fc05f80ab014a 0x11e423442c7868e 0x10602480408853 0x1aec29cca690f89))) (q (q (w 0x268416386aa8a83 0x1ccc4fe86b4858f 0x24b4163870f0b5f 0x15023c6c0bf04fa) (w 0x1e343ba87150dc6 0xf7c187825f134e 0x2d6459e8bed07ba 0xc40c0839b0c62)) (q (w 0x1e543cf85c30a5a 0x3bc12d86371092 0x1e364ea8c2a8a83 0x1e34627484f8d3a) (w 0x97c50c884f058e 0xf7c1878b3d17da 0x1e5442483dd07c2 0x18dc3188b590b86)))))) (q (q (q (q (q (w 0xe6c20c80310f3e 0x3bc12d85410302 0x51447c86c28a83 0xa1418a478d8286) (w 0x9cc2d8878d067e 0xe3c14c83c7078a 0xa160c0853f0722 0x1b6c39185390d6d)) (q (w 0x186c60a88048a73 0x2c1405580a50a2a 0x186e5f687030d86 0x23e412283c9110d) (w 0x14e4427c1871116 0x22043cf852d0c36 0x18dc3ca8bed0c6a 0xe6c31883df07ba))) (q (q (w 0x8c435a453984be 0x69c29c870f0ee2 0xf7c142825f1746 0x18c45ac8bed07ba) (w 0x16ac2e187950a5e 0x1e7c31b850d0736 0x127c018800b0302 0x69c4274887882e)) (q (w 0x24ce413827a909f 0x150612d88870a81 0xc3c43588db0f99 0x221e31b8b590f2a) (w 0x150446dc0ef17fe 0xa642b6454184b6 0xd1c05f84ad139e 0x18dc424879f0b86)))) (q (q (q (w 0x10141ee83df0302 0x1e942eb81ed0802 0x103403787030e1a 0x1c54622870f0e22) (w 0x1aaa2b6c3fd0d8a 0x268460b82c70586 0x27f439c42c7868e 0x1aea163c2c70d76)) (q (w 0x9f402880bf0f8a 0x16ba4d5c92d0a2e 0x60459e89ab058e 0xc3c12f89a705be) (w 0x10145f683dd07be 0x18942eb80ef0802 0x17342e1852d0f4a 0x15b431b88490f3e))) (q (q (w 0x96c5ff825b0a82 0xe3c161861a858f 0x12fc19e8181160a 0x1c3c3628711038a) (w 0x2e8a2b6c49f082e 0x24e22d7c60b109e 0x1aac3648c3114d2 0x1e7c2968283084e)) (q (w 0x24b42f8898704ce 0x99c13e82730b36 0xe3413a829709ce 0x12e419e89330982) (w 0x16bc0e284bf1206 0x105c077818104be 0x2fb431a8881093e 0xf7c2b68405061e))))) (q (q (q (q (w 0x17342eb840107ba 0x1e94312879f0b86 0x2ffc12d8541058e 0x2e9c43142c784b6) (w 0x218a2b6cc2b0a83 0x236a0a5c14f0296 0x1262163c2c704b6 0x16be496830705e2)) (q (w 0x186e13c83191265 0x10ac18382830e59 0x1d4424984431012 0xa3c23382b508f2) (w 0x22041878187081a 0x18d43d687530c52 0x1c243a888870c6e 0x3bc0c0839b0eae))) (q (q (w 0x3062427c25b058e 0x91428184c104c6 0x8bc1088a6491b7 0x61c46d89491116) (w 0x143429788870ea6 0xe6c24f87090e9e 0x21a24c3c1ed0302 0x3ba434c7a50b12)) (q (w 0x96c163884f130e 0x218c0ca8c2a858f 0x288e04a8c549357 0x732532c83f02ed) (w 0x2994101808910de 0x21a419e82051446 0xb1c3d6830f07ae 0x96c077879f0b86)))) (q (q (q (w 0x126a511c25b17fe 0x13fc244800d08b2 0x81453282030826 0xe3c04a8b1710d2) (w 0x96c3cf85c30302 0x105c0df83d7067a 0x534626886894d3 0xc3c04a8a690292)) (q (w 0x170c3d6838f110e 0xd6c0c0879f0736 0x288c12d83d7067a 0x18ba443c0ef058e) (w 0x182c362818711b6 0x9642cc8bfc91b7 0x140c13382990912 0x220c1b2838d09fe))) (q (q (w 0x3dc1ea899d067a 0x1e340c088db008e 0xb9c3cf85c301a2 0x18945f686310f5a) (w 0x213c07788870f4a 0x2994101478d84b6 0x214434884f840a 0x1e343d6830f0102)) (q (w 0x145a3c6c0ef110e 0x962511c047007e 0x2ffc3c64a6983ce 0x106412d856d04b6) (w 0x10843b8478d81de 0x69c14285390e1e 0x127c46d8ba30062 0x16fc06882e1082e)))))))) (q (q (q (q (q (q (q (w 0xf743d683490b52 0x1e545f689870c62 0xa160c0839b0c6e 0x10860428087097d) (w 0x221c0778417050a 0x2c6a142c25b0f1a 0x8141018413158e 0xcf41c7809510d2)) (q (w 0x236c02380f707aa 0x1eb42df830f14ca 0x6fc1cd80d10c6e 0xa1412d8181082e) (w 0x108407788870f1a 0xa16443878d082e 0x1eb43d9830f109d 0x11423e84748827))) (q (q (w 0x3bc443814b008e 0x13042094047850a 0x21c08084bb17fe 0x3bc02380850102) (w 0x11e163878d110e 0x3042040c40d1645 0xc9c5c840858696 0x52e0d68a9e810f)) (q (w 0x226c20488911159 0x22b2142c0911406 0x2ebc14242c786aa 0x2c6a142ca410226) (w 0x14e62658413919e 0xa16495825f0509 0x1e363f487f90121 0x422142c25b0509)))) (q (q (q (w 0x140488107025a 0x41e142825b000e 0x42635b83f90e89 0xf62142c2cb1135) (w 0x1e323fcc0911652 0x1fa45d2889b111e 0x257a3c6c25f0122 0x11442258b130fc6)) (q (w 0x1e340b98291087e 0x27dc12f87e9020e 0x28241488418820f 0x1e3600282d310b6) (w 0xe541d988c90cc9 0x213e2fd888f0f2a 0x9ea443c1130a05 0x1ae246dc8ad147a))) (q (q (w 0xfb4456498787f2 0x261c0c04a65862e 0x213c2344ac784be 0xad4165849908f2) (w 0x24456388ff0646 0x61c08388350fd2 0xfe4582825f0212 0x221c52041078302)) (q (w 0x23ec45683d9141e 0x1fa4048810705a6 0x41e4fb825b04be 0x242427c2d907a9) (w 0xfe42e748878812 0xfe435a47d38fa6 0x261c3a349f78e86 0x66442f8502930f))))) (q (q (q (q (w 0x123a42fc96f02ba 0x280c4b7885f14f6 0x171e07d85c6891f 0x261a4d2c2791349) (w 0x27fc4474a7b84be 0xc8c08387d305aa 0x2b1e2b98a7b0122 0x199441c8bcb13c9)) (q (w 0x96c0c083f9160a 0x244191888f072a 0x27a44b784790212 0xecc5158835082e) (w 0x1ba44fb888f1136 0x15cc53d80910646 0xb4253dc25f158e 0x29ec49542d181fa))) (q (q (w 0x225616a88949257 0x11ac068824910f9 0x270420583d70d06 0x4240c389e906b6) (w 0x228415a892b031e 0x1f4c247818f8ae6 0x6041fc8b05112a 0x15cc3f4825b020e)) (q (w 0x1f4a43ec0910812 0x226c16588951142 0x41c048840910fa 0x11a243ec7e90ae6) (w 0x19944b784791796 0x63c08483b3030e 0x2c1415a8b9f0596 0x6043e983f91142)))) (q (q (q (w 0x96c0838835112a 0x1fa444783950ae6 0x24ac46e809110fa 0x1ec2083c25f10fa) (w 0x213c468418f8e32 0x24419187e88f63 0xfe43534107820e 0x41c4c347078e0e)) (q (w 0xfe4378410784be 0x27ea427c1070d4a 0x290243ec7e9173e 0x245a08255049e) (w 0x8c21e844d089e 0x1ea221ec8450522 0x140c35d88390982 0x44c1fc81db0bce))) (q (q (w 0x41c520804d0e0e 0xdec46d47a9909e 0x8dc09e850300c6 0x10f44fb87a901f2) (w 0x123c42f841b0766 0x244501889b10fa 0x21e221ec3d70fd2 0x15c428187dd048a)) (q (w 0x8341c081f50982 0x76c35d86650366 0x21d4026870707f2 0xf5c068843d0fa6) (w 0x20d41d9884f020e 0x244501889b112a 0x21041df43f98fd2 0x123c1fc8375087b)))))) (q (q (q (q (q (w 0x1fa450183b31136 0xfe604884090122 0x2441fc8323130d 0x213a1fcc5730fd2) (w 0x2e14130448f8416 0x1f943dd80230fa6 0x225408383bf054e 0x7d22b8c3f90fd2)) (q (w 0x1804026857903b6 0x12ec23281a70482 0x15c4538837b0816 0xf5415a82cb0766) (w 0xfe4083809107ae 0x20d4247884f0fd2 0x228447d87d2891f 0x1a0a383c7e9112a))) (q (q (w 0x11e424747a98272 0xfe42b8849906aa 0x2aaa247c0910812 0xecc247841714e2) (w 0x1fa41fc87070596 0x261c04884090212 0x76e0ed853a8213 0x424247c32314c9)) (q (w 0x4261fc80910fd2 0x1fa420482850e0d 0x88229dc0910212 0xdfc25d81e1019a) (w 0xd5426684f7118a 0x1fa429d88ad14b6 0xfe408380910212 0x1edc1638706819b)))) (q (q (q (w 0x24406687e9173e 0x5d2066c57307f2 0x10fc159883f003e 0xd544684109889a) (w 0x974026417584f2 0xace06681070c72 0xaca163c00505bd 0x4c41df8375126e)) (q (w 0xfe64438091019a 0x14ee20b8067029d 0x1a322b8c0fd1321 0x22ea2b9c68f07ee) (w 0x18e606680910266 0x1c1e3a483f70e71 0x1eea3e9c1270471 0x9dc20482a7024e))) (q (q (w 0x244066863907f2 0x1bc41fb86ee87f3 0xfdc33847e9820e 0x97406648358cde) (w 0x231445384b89073 0x78c408483f89ee 0x228407f853b0a72 0x1f4c62582850ff2)) (q (w 0x18e42048baf0566 0x244066812d07f2 0x2843f687048a73 0x1fa4083804d07ee) (w 0x20d4383825d07ef 0x1f4e098812d0ae6 0x1fa629c8091019a 0xeac3f482851339))))) (q (q (q (q (w 0x14e404883f90812 0x2aa45d743f98566 0x123c1fc45398996 0xb7c18647e98122) (w 0x22c40ba87d28fdb 0xacc1fc80cd0122 0x82c37e47d3917a 0x41c1fc80910646)) (q (w 0x6cc07f87128ff3 0x13041bb838107ae 0x1fa449a87f90efe 0x1d1c3c086fd04f6) (w 0xc5c15980cd020e 0x2443e9831d0646 0x14e438340ff87f2 0x4b4203857307ee))) (q (q (w 0x3fc1fc80cd020e 0x257a083c8350122 0xfe418b8323063a 0x41a07fc09101fe) (w 0x24409880ff1072 0xa4442d4091819a 0x41e23e892881ff 0x18e415982d3113d)) (q (w 0x2f84048c0cd0122 0xace048879e819b 0x24431843818bb6 0x2440b2856287ef) (w 0x14e622b89d687f3 0x202a2b1c1350cdd 0x27f435845738122 0x144439d46318e9a)))) (q (q (q (w 0x1c1e28887588c73 0x25d23cfc0910f49 0x84428e47a588fa 0x17de2fb89e48fa7) (w 0x2522200c0910801 0x2442e447e98122 0x1fe610588b28b93 0x202e3b981650df9)) (q (w 0x18da41ac09116a9 0x1fbc5bb46378122 0x4cc32447ef8122 0x213e04888ca9073) (w 0x30a242fc47d0a09 0x115c249487d964a 0x46e048811a910f 0xe3208fc091023d))) (q (q (w 0x244202438d8122 0x476048811c880b 0xf2a1e7c091079d 0x24420143cb8122) (w 0xe4604883908807 0xe3a1c9c0910725 0x2441e8438f8122 0xbfe04882fe87a3)) (q (w 0xbf2180c0910601 0x24418142fd8122 0x1e8e04887a28607 0x1eca2c8c0910b21) (w 0x24428647b38122 0x18d604886348a1b 0x23e21a4c0910691 0x2444c2489f8122))))))) (q (q (q (q (q (q (w 0x1e8604887a0914f 0x2852459c0911301 0x24455c48bb8122 0x1eb604887ac917b) (w 0x1ed2465c09114c1 0x2444e747b58122 0x23e60488b4891b7 0x2d622bec0910af9)) (q (w 0x244445492b8122 0x25260488ac89117 0x2c22147c091051d 0x24417049818122) (w 0x18be048862e85c3 0x234a4c2c09117ad 0x24425848d38122 0x261e0488c2e8963))) (q (q (w 0x2a823d3c0910f4d 0x24461949918122 0x14fe048853e939f 0x3ba023c091008d) (w 0x2443f940ef8122 0x23be04888ee8fe7 0x21a24fbc09116ed 0x295c44d40918122)) (q (w 0x27ee04f87f290d3 0x18f250ac8690811 0xeac529463d89aa 0xe4250aca151162) (w 0x76c3524a538b86 0xa144ff41db96be 0x97409e4a618646 0x2a860fd87c894f7)))) (q (q (q (w 0x1f4626587d113e5 0x17a614185e90605 0xe4a55cc4810931 0x12444944ac78fe2) (w 0x153c4fb4ac98652 0xe8c1d3859a960b 0x2c560f482209613 0xc2a4a3c329128d)) (q (w 0x4d434e4b1780c2 0xc0602f83009637 0x2c7e18883df0805 0x2ea594c0d70239) (w 0x101259ec0050016 0x164a5a4c5450bae 0x2aea5aac36900f2 0x122424c4b598912))) (q (q (w 0x113c10b802e96ef 0x1354489402f82de 0x2e0e2a7850c842f 0x2425c8c187113d) (w 0x19fc1098b9f8a22 0xe541d583ad0f06 0x166c1508978974f 0xb9c10885250c42)) (q (w 0x1eb41fb80910c4a 0x1c9c3b685130f3e 0x1d8c1b283950dc6 0x6742344091974e) (w 0xe34453842f078a 0x16cc2cc82990542 0x83c3ba851d02a2 0xc3c173826511ba))))) (q (q (q (q (w 0x16242f585fd0b86 0xd2415987ad07ee 0xebc3a4867f0f3e 0x1d8c28980910f06) (w 0x140c23c8245174e 0x1dfc435877b09fe 0xe5437187270eda 0x9ea048c37b06ca)) (q (w 0x10ec4dc8179149a 0xa9c461442f88a6 0x136c1e84a4d8556 0xd1c42744db895a) (w 0x2c1658285c4909f 0x1b1a199c3331211 0xca449949098366 0x277a194c27504f2))) (q (q (w 0x170c05f49df978e 0x2f1e1a383d0974f 0x19725e5c0c70d79 0x2f9423d4bd78276) (w 0x16b42a7811c97c3 0xbf44b383928b5b 0x15d42bb85a90b86 0x1b401e804e85fb)) (q (w 0x97c09e403d8612 0x2d5a036c21b009f 0x223c41445758a26 0x13cc5b9857497cb) (w 0x2ff658684550912 0x2914608c5130ec1 0x305655485029827 0x15d260bc48909fd)))) (q (q (q (w 0x2ba6574850104a2 0x1e0a60cc5110e2d 0x2f945bd4c238a22 0x2ba622b8ae897cb) (w 0x3042614c5130eb9 0x24c448d4c2b8812 0x30be586884b04f6 0x2842618c5130ebd)) (q (w 0x23d45f2831f0632 0xc7c18c827b09aa 0x11544a74c3397ca 0x126446e849b090e) (w 0x79c2ba494f869e 0x144c3b14c4b96ee 0x313e28986f4989b 0x314e43b8b770ae9))) (q (q (w 0x30ce5f28c33129d 0x1b427b4c2b9856 0xc5c13d8be509aa 0x30cc6088c2b063a) (w 0x13540988c1480db 0xc7418b827b17ca 0x30566198c111856 0x23145e984851819)) (q (w 0x1c4a62ac93509fe 0x135462a4c578366 0x2f940368c15027a 0x30ac18e831704f6) (w 0x2242036cc331822 0x304409b84d51552 0x30344ea895e9553 0x231427b8aa9042a)))))) (q (q (q (q (q (w 0x9ec5f284d500da 0x3044615831d062e 0x23341f6406d9866 0xc5e19e83470efe) (w 0x210c28181e71819 0x15d44478c0c863b 0x231427b88cf03ce 0x2ff2554c4d50a06)) (q (w 0x2674165827b15de 0x2aa4447884b0fa2 0x13f2554caa91826 0x1b25fecb73043a) (w 0x3042036cbe51552 0x1df2554cb7b0762 0x144458e4be58a22 0x1b44208aa89827))) (q (q (w 0x20a45778c4a982b 0x30ae43f87de95df 0x22dc23c82b5046e 0xf5c0688503048a) (w 0xeac618837b06ea 0x3054165827b00da 0x4743eb423785a6 0x44c090813c9867)) (q (w 0x20a419183b30616 0xf5c1bd8503046e 0x1b4165827b06ea 0x48c09e4121982a) (w 0x140c41483b30226 0x1844615423786f6 0x27ec3ec4c2b9862 0x26f45f58c2b0fae)))) (q (q (q (w 0x48413e82370756 0x11e41eb824501a2 0xdec45b83750a06 0x3054036839504f6) (w 0x48616982cb056a 0x4845bd889b1821 0x12e2090c06d0596 0xb4429d825910de)) (q (w 0x44c246813d12b6 0x245c2658baf13c6 0x2284456899d04f6 0x30441da83ab07b2) (w 0x48460a806d16f6 0xdd44fa83608227 0x305403683d51142 0x304a11bc1130242))) (q (q (w 0xb460aa815302ae 0xc8c47f88951142 0x48408982371052 0x48628886808227) (w 0x1a0441681270d79 0x14440288395075a 0x1b449985110e96 0x305418488af04fa)) (q (w 0x9ea11bc8290646 0xc8c1d58901128e 0x1fdc0f18c1a891b 0x106c0bc8baf0976) (w 0x2e542258439087e 0x279430688728a77 0x69c119840b0fbe 0x12ec25b824508f2))))) (q (q (q (q (w 0x18366188baf122e 0x8543ef8aa5189d 0x1422457c2051396 0x22bc2ba84890fee) (w 0x2fc0b085c50af2 0x106c626842f0876 0x2e5429d827d0c1a 0x1f845f583950896)) (q (w 0xdec18c8a2b0226 0x10be036884b06ea 0xe3a457c01d14b9 0x144c32a48ff8fe2) (w 0x1b460a848d14bb 0x1f9c6084237846e 0x20b409386b8891b 0xc1c184827d00a2))) (q (q (w 0xed424687470cfa 0x8dc5bd8c110756 0x49e60a806d072a 0x62404c801d17c1) (w 0x28fc05f83cb05da 0x170c2e6846508d6 0xd1c30a86170bfa 0x2dec1d58c10846f)) (q (w 0x1b41668a2b04f6 0xb7a246c127182a 0x253230bc94b14ae 0x2dec191848d0c36) (w 0x49c0898c151052 0x20b4434806c905b 0x1b7c11b8a8a929b 0x10341a387790e4a)))) (q (q (q (w 0x1dcc33e87790efe 0x245c4a687470eaa 0xe54246889b05e2 0xed409382b50226) (w 0xeac3f3882d00da 0x8de4168c1500da 0x2fc5058099115d 0xd1c2df8849147e)) (q (w 0x2642fd8a888133 0xc425b8c4d081a 0xdd41d782df0cea 0x1e2418c836506f6) (w 0x20b428882b5072a 0x44c3f08beb1822 0x49c369871f1852 0x12343af841700da))) (q (q (w 0x123430b82370a26 0x1b441682371822 0x2660938113182a 0x20a4608842f11b9) (w 0x144434f42378132 0x3740738819025a 0x10be1298a7a875f 0xebc40b46178a06)) (q (w 0x185c0c08c19068e 0x30641d7887e8c2f 0x20bc23c8be50f13 0x185c6118503048a) (w 0xc8c021830b04fa 0x1c1c13c82df16f6 0xad41d6848d0226 0x8dc1d58395024e)))))))))) (q (q (q (q (w 0x140c119806d06f6 0x9f430b8c230976 0x1c1c02183230616 0xeb424682df16f6) (w 0x9e41bd83750756 0xad4089806d072a 0x2dea021c237024e 0xefc19183b3104e)) (q (w 0x8dc60a806d16f6 0x37440b40438086 0x4b435c4617868e 0x185c40b869b01ce) (w 0x10bc0c08713068e 0x1dfc277843904fa 0x245c27f85050836 0x226c4a382f10eaa))) (q (q (w 0x8dc02183b5091a 0x44c09382b50132 0x1d52021c06d072a 0x1b606880d90fc6) (w 0x1d5448b88e70efd 0x1eec16582f100a2 0x1d1c4fd827d060e 0x1a6c35c867d00da)) (q (w 0xe541d5889b128e 0x4ec09c81330812 0x9e41df40998086 0x2234514411384ea) (w 0x8de149827a824f 0x11e41ea82b510fd 0x9f44fd8120885f 0x30642a8842f125a)))) (q (q (q (w 0x140c122824f0302 0x304c11b837b06ea 0x28ac5f281270912 0x2dec40c85e30226) (w 0x4cc20483950132 0x266021813b0272 0x2f9445b842f1831 0x3441bd8503048a)) (q (w 0x2cac4a582df07ae 0x9dc13c8a2b0132 0x44e5bd840906ea 0x304c031802d0079) (w 0x44c43a824f05a2 0x28ac281848905be 0xdec1ba88b71296 0x10c09c827704f2))) (q (q (w 0x2642048b7b1656 0x4ec2048b7b087a 0xd1c3bf402d8086 0x2e941788755122e) (w 0x15242df838f1656 0x4e434d806d118e 0x27c1d883ab04f6 0x4cc35c813b0cfa)) (w 0x21a41ca87470086 0xb62048099005a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,8523413688831377244328),(8,80274013634694),(18,127008760782983),(19,116009685147786),(22,123709018464385),(23,8892371075658583056529),(26,247607957051754753504219119631),(32,114363102224523),(33,13892714625),(35,74961887142613322904313953),(37,703230943738553392418940682250),(38,12483739734),(39,100615784169616),(51,1040445877024710791),(52,7674777888648294695046),(61,4206308054401871675443),(64,109412029908202684592807978),(66,19109680895795185690677187267669344262),(67,1085487920612253835),(72,133055471329394),(88,8195009592078595304595242908794914),(91,6752197464743073595422),(94,100066162573463),(95,12618090910408166268998),(99,1121528809910419486),(102,9150404802562128052254),(117,122407096840672632358789126),(118,14955417426364607916704153666395979791),(119,74962256289190918019350625),(120,131951932612632),(124,120410617634973),(127,8671010166567827783815),(131,8892389113699881304268),(132,72846304000435343800713398),(134,175934545535104),(135,3166841946426044148032764345845685444191428634),(136,136903225057464),(138,136905372737737),(141,157232243359766),(142,157232243359758),(143,157232243326990),(164,91819019944070),(165,2332732150293615613414440324710410),(166,98416089710726),(167,124804368777350),(168,222108060123170),(169,92918531571846),(170,95117554827398),(171,99515601338502),(175,11437499273196134129702),(181,1324114369164140550),(186,1094503367010066638),(187,126455112851590),(190,1040455771153162409),(192,1523798),(198,1342130966965346314),(199,510061522430471365928220524578),(200,1058470170803527819),(201,102266125508746),(203,130304208887976),(205,222109201014823),(212,14942159955973921456143),(216,1396149423280898086),(220,11289668611578937106450),(221,11289920813158069854226),(222,282270278373146871828672757766),(223,133605830877365),(224,132502762274846),(225,1121529913046163639),(227,1094477525801844870),(228,837769598330101906),(229,950361788171845811),(230,1089973376486105234),(231,8892389093356768428188),(236,92487031332919954129707026),(237,100066162573335),(238,16376078517),(245,136355684122836),(254,1121528813870399704),(267,1121528813870317781),(280,11585037213481465954335),(284,1058466322915647630),(294,3689623566208507068444),(312,203417369329699),(313,14499591248083033849922),(322,9187491979034602627275),(324,12027736546106405347334),(327,4722884455657577725994),(329,132506654941329),(330,126458401448070),(345,3506304),(347,2028466290842674116885172300431366),(351,127007620407462),(353,12765628834200420605963),(354,12175256455500821782538),(355,1053962173263995015),(356,12175328519691929477130),(368,576514084724908058),(372,16309199036),(373,819742553087410230),(378,13651113095330339184727),(382,94002062540798856465530902),(383,1504246261309063182),(384,1504246261309030431),(385,1504245711217672206),(395,604187283243797592831991406675),(397,116562259992721),(398,9003092101087003877544),(404,16175079629),(408,123709286916241),(409,1121528814205804689),(415,2028466291749516060052333485178886),(420,3473536),(423,16175161552),(424,12470512451469814947858),(425,12470512453668838203410),(437,112443752355270242096021554),(438,931043344366741608341088698420),(439,136351656902713),(441,16711622837),(444,65289853522526062416937096),(448,2891904),(450,1360145915297710094),(452,34760454700612563551961138),(454,1540279456911474758),(455,1540279456911474710),(456,1540279456911376406),(457,1540278906820018198),(471,9150598441400703344667),(473,123709622419609),(476,136354476007629),(478,136354476007576),(480,28723388447),(485,1558296054712647754),(486,2596433185703174020308356240236573),(487,1558296054712582170),(488,1558295504352788506),(493,120410080493651),(500,1585333595798102089),(501,1121528813870399654),(502,1094506666551582924),(503,53330340937759),(504,827014676888993628745944915982),(505,4722776353871411855374),(506,12322888959833657655327),(507,70375254491224),(508,576517380843585550),(509,70374046031894),(512,1585337444088905816),(513,1585337444088905808),(514,1585337444088873040),(519,194620672491619),(520,194621209395299),(521,134152902312092),(523,15705358563),(524,16242229475),(525,16242262243),(528,133605830647955),(532,1630433364417265706),(547,197919140266056),(548,197920146923592),(557,75264598406567162405003416),(559,1117025214578606248),(573,24428519500),(581,1121528812594897041),(583,1094503367412687055),(587,1085497268139319441),(594,109412029908191688335450154),(600,4722884429816101527578),(601,134704335896755),(602,9187573052623585460403),(606,1094498968963555515),(611,136355616964781),(612,1675405039931916340),(621,34760233285631686878838810),(624,111830102944390724457275474),(636,9187577554574280941721),(645,1116992773615460380),(646,3539072),(650,14351864145614343323654),(651,1035941727305842822),(652,14499438098204019736582),(653,14647012050793696149510),(654,213311967100962),(655,34458075469069042502090770),(656,14942159955973048975366),(657,15089733908562725388294),(658,224856839192610),(659,1117021357562339383),(660,3449143),(661,3481903),(662,3514655),(663,3547451),(664,936862532081139847),(666,132506923573393),(668,1121528812863414441),(669,616567892931500482128453976262),(670,16711876789),(671,22951780374),(672,132506923581613),(673,3514653),(674,3383583),(678,886401339703400408729478545442),(679,3547423),(681,220458792681506),(682,132506722246863),(683,3187015),(684,1094503917571096746),(685,30831297992210755663183878),(688,2973999),(689,927827844632526872),(690,3547439),(691,4206308038458818846738),(694,132506923581626),(695,3383607),(696,129207314407563),(697,70375254491216),(698,1008905284121591937),(700,3547447),(701,1094495119666118810),(702,576493741612089370),(703,287236849089221411937397956634),(704,16174096465),(705,120410818969754),(706,3689623566208439959580),(707,80273610948675),(711,3547457),(712,576491542320398358),(713,2028448957264014187361744988487686),(714,3219805),(715,14647165200672710262850),(716,14942313105852063088706),(717,15052993570294320398402),(718,3318091),(721,1058470171944501387),(722,129207784661197),(723,1508769654561849426),(724,3481935),(725,3514703),(726,184170278240270),(727,8892384605701536342214),(729,3187027),(731,3318109),(733,1427404240209083502869363181046295735891935266),(735,3449175),(737,3514711),(739,120410818732179),(740,32342160285471891861487630),(741,132506990542953),(742,3514715),(743,711649014735487006),(744,247616118703174372530829410332),(745,1035926881885814886),(746,1089951383434608754),(748,1085482420772519966),(749,3514721),(750,131951194357894),(751,8670987648569691291786),(752,1116972981198831736),(753,1085494517682217105),(755,136349642858551),(756,31435871780660140250316814),(757,3481959),(763,1860046026913366075),(764,1630433364417462346),(766,3481963),(773,1053922586415644778),(774,75264635376622003732234369),(775,1117021362931564587),(776,120410617634975),(777,35063092006408789468790858),(781,132505044361416),(785,1288077325875011610),(787,1585320401054597151),(788,3449191),(789,4722762847470307696671),(790,1099011914909565145),(791,576493741612023834),(792,86446461225662594499076155),(793,3039553),(794,3408000),(795,3440768),(796,136353267327054),(797,100949254004974105169363023),(798,1121528812863660241),(803,98968060395688),(819,810742502202212376),(849,1441222253462618141),(864,819735405792378934),(866,837749804301860922),(867,3209985700644520189978),(869,927840490828922958),(871,98967590600790),(874,1008886590141939808),(876,16376537293),(878,299613227610234533880162320418),(880,1747451634826797090),(882,1414162721943052317),(884,1035948324778795213),(899,136354072633434),(926,981884780364947479),(962,196819561537603),(963,196819561537571),(964,5030594710943103044761486348599356),(965,113813011112078),(966,73148683042801838890008711),(967,1288079525166702614),(968,708176663915671796788658708502),(969,2941215),(970,3449209),(971,3088705),(972,8264979067335235330075),(973,1094503917638443206),(974,2892063),(975,3383424),(976,70370824765462),(977,70370824732686),(978,16175161545),(979,576527279736946744),(980,1013396787307986972),(981,38689205292379182997913622),(982,70375254458448),(983,120410416038027),(984,986403780941152395),(985,576527280542253112),(986,4722884455657577693222),(987,129207314825423),(988,74962367014719950362837190),(989,977397681265098894),(990,1080983767806124125),(991,131951864815675),(992,114363101405199),(993,123155973906528),(994,1288079525166702606),(995,1396182408629731366),(996,837771247731761298),(997,1085496717041336520),(998,132506923630800),(999,136905506832562),(1000,1121529914053034196),(1001,1747463182584586274),(1002,2892097),(1003,123155906568222),(1004,123155503915032),(1005,38689205305894383349358621),(1006,3416379),(1007,123157785616442),(1008,123159933100122),(1009,120410416455834),(1010,1040450824827379878),(1012,8590426168),(1013,544999332492312632),(1014,70730204160229230425260170),(1015,2914837795464362057750),(1016,2810143),(1017,3247018808625449877526),(1018,3088727),(1019,1121528813870096557),(1020,1042418960044743255793500348454),(1021,8634058074443668545626),(1022,136351656362041),(1023,1117015865104736310),(1024,1544788004408262687),(1025,1117015865104793657),(1026,14315123807345938333762),(1027,136905506881720),(1028,128108541304966),(1029,131956831862823),(1030,9187559539076864024783),(1031,132505379938449),(1032,136905506963634),(1033,1094504467595583658),(1034,3416411),(1037,9187582063122851832024),(1038,1121528813467664568),(1039,16644055126),(1040,136905507012824),(1041,2914918868503522131982),(1042,1085481323139809415),(1043,16174940365),(1044,16644833409),(1045,8892371088853662244999),(1047,16309387477),(1048,120410617798795),(1049,1035930179346415677),(1050,66526963794000),(1051,8633787858466026315806),(1052,123707273240630),(1053,8634085096041432768608),(1054,8265123215508995563547),(1055,75264635376617605148623000),(1056,16175014089),(1057,15772237997),(1058,1040445877024571527),(1059,1414189110893436954),(1060,3449203),(1061,132505379938511),(1062,30225580726326077035724806),(1063,4722884447410435317786),(1064,32342455320772237928316934),(1065,136905372819687),(1066,13872496542762679066649),(1067,3416435),(1068,1612345298024710199),(1069,1058466322848465038),(1070,129207784038539),(1071,16175161532),(1072,136904298856652),(1073,132506923581610),(1074,1933429),(1075,1998909),(1076,1121528813467672784),(1077,16376537323),(1078,13651108582383788974135),(1079,1482931),(1080,1666395091361349714),(1081,1414189110893436978),(1082,120410617634963),(1083,1933493),(1084,11585073225236054728730),(1085,1630362445917274171),(1086,1121529909959033000),(1087,3984978645767349035034),(1088,3416427),(1089,134706416476306),(1090,13651113095330943262770),(1091,1121528814205796521),(1092,1121528814205796553),(1093,576519580202524722),(1094,1085497268072218825),(1095,132506252411087),(1096,16711852220),(1097,1040445877025054862),(1098,120410483581067),(1099,120410617405587),(1100,14564335804),(1101,136904298930380),(1102,119311240364231),(1103,576493191252230170),(1104,14698496147),(1105,113643749955257344492765209),(1106,136904768684149),(1107,846853145309220565352855535686),(1108,1121528264047395029),(1109,1914089222441615402),(1110,123709286916303),(1112,132506252378321),(1113,1504253408134668358),(1114,1933373),(1115,15839469781),(1116,120411087610058),(1117,846849518089030855946956030024),(1118,100954161410918086504693774),(1119,119310837670022),(1120,133605361361050),(1121,1058466322915647686),(1122,136905573990569),(1123,1288077324264357913),(1124,13873037025297109286937),(1125,12765561280206010277917),(1126,1099011915513651410),(1127,1999021),(1128,1053962723422486732),(1129,2066283061724846432270),(1130,136905506963666),(1131,8855450584058294812829),(1132,7505387856700126030729720984199195),(1133,576524531696156754),(1134,136905372786896),(1135,7018293135022669957784852675117087),(1136,3579060201952221806617),(1137,7674777888648898789520),(1138,129207784562893),(1139,34759975017706601956188174),(1140,3247018808627060531226),(1141,1085494518957400233),(1142,1288077327485624345),(1143,576510784042164246),(1144,1116994972370542650),(1145,15101263953),(1146,9187577559523492823249),(1147,1288077325875011598),(1148,10552519480646496935950),(1149,114363102478471),(1150,1121530462130856089),(1151,1292581477406097430),(1152,1035942277397692616),(1153,133605831123122),(1154,289712427268365160154757873716),(1155,1121523315976634537),(1156,34759827313132582266462234),(1157,1121523315976364201),(1158,1121529913046130869),(1159,1044962122311254216),(1160,1040455772629557383),(1161,1121530463808970968),(1162,936862535235461255),(1163,16712098028),(1164,129207314825421),(1165,1058472370229600461),(1166,8671005666267071373512),(1167,9187573055373639614631),(1168,12765561280205473407007),(1169,891425031574011810672575840326),(1170,11437373169657520209951),(1171,1121529913650462902),(1172,8707921672962785788108),(1173,66526963761232),(1174,8634058125577939419334),(1175,103915862712458),(1176,1121528814205984976),(1177,132505379930312),(1178,134156526633164),(1179,14698561695),(1180,1012721393541574235948121702410),(1181,9187573055923462799573),(1182,12507189738243388162054),(1183,10551947485558790660121),(1184,14698102867),(1185,14697521179),(1186,9187573055923462873301),(1187,1121528813870391501),(1188,576514084724932637),(1189,8486439136441965019275),(1191,1121528812997837007),(1192,129207784546474),(1193,16376094877),(1194,1544798451580813394),(1195,3874275677621411282978),(1196,284758853980834210783664201807),(1197,120410080764063),(1198,2068998919981883390543564107759622),(1199,1121528264315732168),(1200,14698496027),(1201,14697455643),(1202,16712040661),(1203,14697521227),(1204,16175161525),(1205,13430860047556111073354),(1206,59928484413474),(1207,136355684122841),(1208,1085494518957547718),(1209,132506990485703),(1210,16175169737),(1211,1094504467595583690),(1212,931043344366741608341088960596),(1213,1044962120432017577),(1214,133605830860978),(1215,1085497817022742734),(1216,38689205310399632579715103),(1217,127558852821063),(1218,4722803382067117940761),(1219,10552519497144875606038),(1220,1085496717980950733),(1221,1630361895557636173),(1222,198468560125986),(1223,103916332474506),(1224,62266542610603334072262678),(1225,127008761258150),(1226,15839223963),(1227,128457260727661745998151750),(1228,132506923507913),(1229,133605830910133),(1230,133055605539018),(1231,133056679338189),(1232,103367400792108542938767439),(1233,14698102859),(1234,133056813555917),(1235,136355684163789),(1236,8929278094398979686604),(1237,1085496717980704954),(1238,1044962122311057576),(1239,1121530462130610327),(1240,136905572950073),(1241,12618090908207934595091),(1242,1085496717980852429),(1243,777460802746696892727100358698),(1244,1121523315976560841),(1245,1044962122311344334),(1246,136903761952921),(1247,316941969755201819254670442521),(1248,133605360902291),(1249,9187564043226314383566),(1250,136904768413877),(1251,15839223981),(1252,15772115117),(1253,16711639221),(1254,1089991520575693005),(1255,86446239810705911779155990),(1256,8929278094398577017033),(1257,1121529912375042229),(1258,15772000413),(1259,1121523865061089449),(1260,1121523315305275561),(1261,136905372827817),(1262,136905372819625),(1263,8892389113149722820777),(1264,35063091988392191936053318),(1265,16376488141),(1266,1630362445917470779),(1267,9187523510829668040857),(1268,1094498968963309715),(1269,16376103021),(1270,12416606363),(1271,130306826453197),(1272,134156593365165),(1273,1121529914053001416),(1274,9187573055922657452232),(1275,157235464626198),(1276,195170025242658),(1277,3247018808625449877529),(1278,1288079526509109279),(1279,1035947225267167434),(1280,1058466323519676623),(1281,133055605498061),(1282,1058462474557808840),(1283,13355924648406880313355),(1284,1058470170803519626),(1286,136905641001160),(1287,1103511116020621519),(1288,136905037021384),(1289,1012721393541574235948121825294),(1290,16712081633),(1291,132506923475155),(1292,1058470171206344843),(1293,1117025214511448281),(1294,75264524664632913973436616),(1295,114363101986891),(1296,127006881923177),(1297,1035941724151701638),(1298,1121529913046376658),(1299,1058460275534569670),(1301,132506923507916),(1302,1094503917571219657),(1303,1044962121035997319),(1304,9150666051479267909830),(1305,1121523315305160857),(1306,1414162721406165018),(1307,16376496189),(1308,130306356682952),(1309,1121530463137489065),(1310,936862535436583047),(1311,12618090910408166268950),(1312,837756402579759239),(1313,1085487371528036553),(1314,123709555376335),(1315,136903694672053),(1316,16711647413),(1317,136905372532924),(1318,1058466323519627465),(1319,136905036890293),(1320,134156593733841),(1321,1932092624492609558),(1322,1950089428668301334),(1323,1121528812930728141),(1324,8634062634125302005960),(1325,1121520016837714127),(1326,15033565313),(1327,122407096840658888262115343),(1328,75264524637605818181296335),(1329,8929233021562958790748),(1330,8966198612391372660943),(1331,123615100291544634567647238),(1332,851282596570955932),(1333,1441222253462593561),(1334,16174915729),(1335,819754099772031030),(1336,133605831155925),(1337,1094503917571219669),(1338,119861331779730),(1339,1058460825156141226),(1340,262466865186225991416331493382),(1342,16376045725),(1343,113260302041103),(1344,1121529913046163637),(1345,1288079523287638030),(1346,1040448076048335047),(1347,8523382166934332694682),(1350,936862535235281031),(1351,1085481323207401670),(1352,1062978719843827884),(1353,8265082710607321956496),(1354,8966135548799832473746),(1355,1040455772025569414),(1356,1085490669526048864),(1357,12322888959833724805134),(1358,1040450824424702118),(1359,31133529501157608485175306),(1360,102266997989522),(1361,1878064824006098994),(1362,11437499272096421175334),(1363,445884951620042758),(1364,131955959603329),(1365,132505715507404),(1366,120410080534685),(1367,16174653597),(1368,1035951071812124711),(1369,12617969311018801094687),(1370,7600896314770914394139),(1371,1080966175754780699),(1372,132506923434157),(1373,1089970077414260850),(1374,837768498281513018),(1375,810742502202261534),(1376,1040455772562309254),(1377,1094503917571063974),(1378,1094503917638443174),(1379,1292580927314640918),(1380,596758131924656327539518218446),(1381,8265123232005697019962),(1382,16175161576),(1383,12322906976431257542726),(1384,136905507045564),(1385,7600878270131204579382),(1386,8486321992267675230262),(1387,129207314391179),(1388,1008923428546789520),(1389,7302553858654304753029742290657352),(1390,932325396946477086),(1391,1094498969366208720),(1392,1085494518957547689),(1393,134705611301043),(1394,136905372827879),(1395,16174776493),(1396,616567892931509490427622809729),(1397,8080619762471717273746),(1398,1639509283148939306),(1399,8892339564206429249665),(1400,41377110003992174872425757957728575646),(1401,132506252411092),(1402,896300930898080210301864984610),(1403,1117024664621293736),(1404,136354475475033),(1405,15839109291),(1406,8043735295270669844679),(1407,8929233021562488823895),(1408,5829855740962542395422),(1409,1058472916629209118),(1410,188571546017814),(1411,927841589400092687),(1412,123314123386405014953541657),(1413,134703866249397),(1414,1121528814205788361),(1415,175928370495544),(1416,13208386729564038815782),(1417,129207314800794),(1418,1103483625746530456),(1419,936862535235281035),(1420,13208386729564038815799),(1421,1089955232194904092),(1422,1116991675178483832),(1423,12987084341976249262157),(1424,103372086810108639601950742),(1425,13355924648408021327914),(1426,124806650757288),(1427,98967590600871),(1428,1288061931101593614),(1430,123615100178952994481725446),(1431,75263934283211826116313222),(1432,8523413688831578546310),(1433,8486430102296889712670),(1434,8671005662968268054728),(1435,1040418382992457758),(1436,11437499272096421175318),(1437,1121521114201645228),(1438,86871620378763),(1439,1053941280395296874),(1440,9150675064174335721653),(1441,1035941176207327271),(1442,132505379864764),(1443,981870484633411611),(1444,1292603468309790800),(1445,9187564043226314096808),(1446,136905507012792),(1447,8265123242997524987979),(1448,83566574952471),(1449,1053944579600334891),(1450,16617236416925606785221221818539524102),(1451,1008905284121591904),(1452,8929309629489828135026),(1453,711654509138894875),(1454,837756402310529047),(1455,100065758928919),(1456,1630414672786972714),(1457,1630433370859986986),(1458,1117019163639873575),(1459,132506722099345),(1460,123709555286215),(1461,1116976280135999575),(1462,11437373169657520111647),(1463,11437247068317056942099),(1464,6752197464743073595478),(1465,134705208270977),(1466,1008919572671356943),(1467,16174940333),(1468,8486484144393913065499),(1469,16644964481),(1470,9187406391946964574286),(1471,1117027412326547608),(1472,123155839656032),(1473,2351232),(1474,133605361148051),(1475,1040445877024596103),(1476,109415461452963107158966287),(1477,1914089222441812010),(1478,129207314800787),(1479,1058466322915647623),(1480,576519580135342106),(1481,117570471193471488694116358),(1482,1121530463808970936),(1483,1121530462734844057),(1484,132506990682257),(1485,1085496716705767594),(1486,30225580694789333429927951),(1487,8120893496),(1488,75264487744095128357609640),(1489,1094498968896159890),(1491,15827824379233628250182),(1492,117570471175457090184601610),(1493,6491148538203038290185648475652138),(1494,132506923622569),(1495,16712097980),(1496,1121530463808987363),(1497,1630427866926506043),(1498,13283268087715086483494),(1499,767614100285683726121861111835),(1500,247607957310049702933336121350),(1501,132507057684680),(1502,1121531013564604623),(1503,61479228978963046655695383447306911778),(1504,1121529913650503862),(1505,1094503917570941109),(1506,1085497268072161425),(1507,12765664862997775466522),(1508,4888640139939716515792737502068939),(1509,1085462078800461854),(1510,1121528812259319953),(1511,103915124400186),(1512,1008908579233275962),(1513,136903694655641),(1514,1121529913046417620),(1515,16107970713),(1516,1058470171474780360),(1517,262471398731836522570574807046),(1518,136351656837177),(1519,11807033199946923769916),(1520,32946032786854117174755334),(1521,1080983767805583387),(1522,136355146375274),(1523,123314123386407213708361757),(1524,1842027227269840925),(1525,15033442390),(1526,1693423836756484184),(1527,72846488503905428006592656),(1528,1121528813870317752),(1529,6863008500583537827867),(1530,118477903405421912725274630),(1531,1121529913650028701),(1532,355821206282387470),(1533,1085481323140030609),(1534,75264192569185943292158081),(1535,102262702350425),(1536,1121529912375025817),(1537,13208332681419566997542),(1538,1117005969499996217),(1539,9150404814659709632569),(1540,1121530463137374361),(1541,9150593965844059193433),(1542,131953476337832),(1543,111829881506892948957519927),(1544,16107962497),(1545,1116991675178483841),(1547,16376537261),(1548,136351925149754),(1549,1094494568299462824),(1550,131957100331051),(1551,927843788423381007),(1552,1080990360245231687),(1553,136355683246194),(1554,1094503917571096749),(1555,708163969013848120577982390350),(1556,126458870636646),(1558,1058472371437559947),(1559,9187564045975697391823),(1560,128657893892202),(1561,10552546503348470366222),(1562,1103514962096447634),(1563,977397681265098767),(1564,8043618171433854951451),(1565,126457193234599),(1566,11326598117526849339407),(1567,8670987639219748421766),(1568,131951596675161),(1569,136355549806681),(1570,1117015865373171770),(1571,9150566911255912357917),(1572,6973355707450805149722),(1574,133055940403314),(1575,123157517180982),(1576,16107430045),(1577,8892393616199325646977),(1579,1080966172868272179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e41eb80d110fd 0x271403281da807b 0xeec13e82af0f76 0xcf41ba838d071e) (w 0xf45e4406d872a 0x11942fd85bf00da 0x26f45f589ff056a 0x272c3ef848708f2)) (q (w 0x2044626840d048a 0x11f4618886f082e 0x140c5778b951852 0x314c244857516e6) (w 0x20a40218c11179a 0x140c57784f7005a 0x314c244857516e6 0xb44148c11179a))) (q (q (w 0xc94608402d8086 0xb60168043064e 0x24b414a82c713fd 0xb4289872e807b) (w 0x11e44cb85c08087 0x103414189591342 0xd340db84da80db 0x44e301847a8133)) (q (w 0x1d6a090c18b17c1 0x3a404c41278a26 0xe540368bea8133 0x18b2036c0431822) (w 0x1f840368c4d0996 0xabc27a406d9052 0x12dc4fa80891542 0x2962074c4cb1022)))) (q (q (q (w 0x9d44e8423794ae 0x105c03680e9046e 0x3044414802d1862 0x28aa036c2231852) (w 0x20a403680e994ae 0x13bc574406d9822 0x8de60888290926 0x1f5c0ed8b050721)) (q (w 0x2fac021825b04ba 0xb4626589a8858f 0x26f45f58283058d 0x1b43ef8237090e) (w 0x304441483951852 0x304441488dd0086 0x15d410c87c880db 0x204425b81e10112))) (q (q (w 0x270c61441e19052 0x256c42387de846f 0x18642a7852f1866 0x914260840d094e) (w 0x13fc618833d01a2 0x26241ea83d90a0a 0x313419b82f31526 0x30440168ad913e6)) (q (w 0x61c61842c79052 0x304412289ab045e 0x256411b434d8fbe 0x2fac021839508f2) (w 0x28ac46887e11862 0x12dc626802d065a 0x1b4407837506f6 0x203c45b88291822))))) (q (q (q (q (w 0x106a11bcc1100da 0xdd451582370c1a 0x2974407832d06f6 0x1b60368c111052) (w 0x8de036889b17c9 0x1b4016889b0c71 0xec650a8c22865b 0x1b4288889b0eed)) (q (w 0x101e203806c885f 0x14bc60c83af0459 0x102c23286010466 0x234438382bd14e2) (w 0x11e411b832d005a 0x69c2818245105e 0x9e4515837b0976 0x10f61ba806d0756))) (q (q (w 0x144434080a10e01 0x136e227849a891b 0x93c4ac8c13085e 0x25bc28184790912) (w 0x20541e883af1832 0x101c1bd83950b7a 0xd1c11b832d057a 0x1c1c40f843d0762)) (q (w 0x9e41ba8a2b11a2 0x10be03683ab005a 0x11e4122825b0f11 0xaf41bd896f0a06) (w 0xeb451f848d046e 0xe5440f832d085e 0x2344383843d0762 0xeac01683751456)))) (q (q (q (w 0x1c0211bc27900da 0x4cc330432d8a22 0x101c11b8932875b 0x14443bb43b1855e) (w 0x101c1d88492885f 0x121c11b8aaa8763 0x97438942378762 0x1ae412f86fc8763)) (q (w 0xed433e809f0142 0x8dc0368b7b0e8e 0x10f6099865c880f 0x153c47685518d72) (w 0xd1c203838f0b8a 0xed433e8747072a 0x101e036823716f6 0x1ae409982370cb9))) (q (q (w 0x1194300854f11da 0x245c5ea84790816 0x19f43a384070efe 0x8dc5bd83ab076a) (w 0x101e15e83c300da 0x10f611b843d00d9 0x46a2e2c9550719 0xcf4068838f0fe2)) (q (w 0x180617889ef07b2 0x1034306c4390ee5 0x16f445f8857094e 0xcf41b0838f000e) (w 0x245c20d877f005a 0x13fc27784c108c6 0xed433e809f0c02 0xe543a3843d0d72)))))) (q (q (q (q (q (w 0xeac13d84070eaa 0x8dc5bd806d1552 0x9f4141860c8b7b 0x16f41eb80d113f6) (w 0x245c27f841b09de 0x10f435c809f0c02 0xed433e8747072a 0x2aa45bd83ab04f6)) (q (w 0x101c3aa846300da 0xb439b4407846e 0x154402f88e6887b 0x245c3bf899f0eaa) (w 0x1d1c1ca87790906 0xeac13d83b50cfa 0x101c0368aa916f6 0x7e2036c237087a))) (q (q (w 0x10342d342378366 0x30421d5c3470c76 0xc743bc440797ae 0x20541e882b5057a) (w 0x24fc27b88c50a8e 0x1a6c5f184d5062e 0x4e419583310d72 0xa0c3b9865d0266)) (q (w 0x3044036840916f6 0xc76203867d0eaa 0xc5c04f8ac7127d 0x1ae434d84d51152) (w 0x4cc09c832b0662 0x3044036840916f6 0x19f43aa831d0cba 0x9446064317880e)))) (q (q (q (w 0xc765bd89cb0a06 0x1bf218bc3170e8d 0x86c35c8ab71212 0x8146088b7b0262) (w 0x13c110432b8e26 0x26a44ea89c90656 0x1dfc3a3899d05de 0xdcc60688cf0996)) (q (w 0xcc418b8b7b005a 0x13e608806d0812 0xcae08889cd0671 0x2dec016804f100e) (w 0x1b42048331062e 0x87c195404f9822 0x132c6088409005a 0x87e5bd806d118a))) (q (q (w 0xa0c17e816503ed 0x1bf421f80a10ee6 0x4444eb820502f2 0xbbc13d82a5055a) (w 0x87c33e8747133a 0xcc402788c50996 0x1b4204830f16f6 0x29a2027c3171822)) (q (w 0x233c27b88c5063a 0x13c46b84d50a06 0x30445bd806d005a 0xd1c12e8180809f) (w 0x132c5d884b6843f 0x1b450a8c4d1042 0xc5e4178af285fb 0x12ec03e886f011d))))) (q (q (q (q (w 0x306203ec4d106fe 0x1f4579408f84ba 0x20a4611812d0262 0xcf410f82fd00da) (w 0x24dc383407d809e 0x2bcc31e8408843f 0x1f410f806d063b 0x2fba195c04f067a)) (q (w 0x135412c8b770916 0xb427f88770a0a 0xf5c30880f312fe 0x1f84079c02d07aa) (w 0xcf403e821f0656 0x3cc027407d809e 0x9dc1b040f39052 0x2c414806d1042))) (q (q (w 0xb423e848705ba 0xcc626a84f28657 0x1b4243832b04f6 0x29a427e432b9052) (w 0x9ec26a895b0a06 0xdce556882900da 0xb44414806d09e5 0xb4195837304ee)) (q (w 0x11f424384891052 0xa0c0d983888657 0x10346278beb0fbe 0x30a412f8c4d1396) (w 0x115c22589f50aea 0x30c4195844308aa 0x1f4027848908fa 0x52a195c0f31052)))) (q (q (q (w 0x10b423580770076 0x17ac2fe834d0456 0x99c30c86150a5e 0x1f7c4f084a7030e) (w 0x15d41228251081a 0x141462684c11862 0x30a436c898910ee 0x112c50889f50832)) (q (w 0x20a4221845508ae 0x203c52e4127824e 0x49c27f84d50926 0x13c03e80f30656) (w 0x13541ae40f39052 0x20a4079891709fe 0x1b40f08806824f 0xa1c075414b9052))) (q (q (w 0x10ac3c3878507a2 0x132431485cd0c3e 0x119430985fb0bfe 0x1f7c0a58c4d081a) (w 0xd9426a81d11396 0x9ec2ba8c29082e 0x110c22a84570896 0xaf441484dd009e)) (q (w 0x229430940eb9862 0x208462682bd081a 0xd720f0c82900da 0x20840f08c29042e) (w 0x121c23e8c3101d6 0x1b409384790912 0x1f84414807d009e 0x106c0fe40eb81e6))))))) (q (q (q (q (q (q (w 0x1b4093cae508fa 0x20a407582fd093e 0x221c62941fd809e 0xb4238810705de) (w 0x172c4f0432b9052 0x13fc5f584c10506 0xcac618840d00fa 0x7f4614849f0832)) (q (w 0x3cc41480eb05fa 0x13041d5434d809e 0xd3418784ff17d6 0xcac6188c290fc2) (w 0xbf424f81fd0832 0x13c079882901d6 0x10ac1418bea869b 0x119422185fb0c52))) (q (q (w 0x30c415e840d03c2 0x30a41a6847908fa 0x1f8407582fd03fa 0x1f4027882901e6) (w 0x3ce248840881d7 0x3ac0368af3009d 0x13c07580f30662 0x259457940f380da)) (q (w 0x2594458849283c3 0x7f602780eb01e6 0x13fa17ec8b11261 0x3ac07981fd1036) (w 0x243a079c06d009e 0x9743c441fd805a 0x91415e80eb01e6 0x13fc2818be508f2)))) (q (q (q (w 0x3cc383804f10d6 0xc3c31d881e8663 0x129c30a84090b52 0x10640838be5081a) (w 0x1f4036802d084a 0x13c075849f134e 0xcc426080f30e0e 0x3ac1d7808e869b)) (q (w 0x15fc047435d81e6 0x1304282824506ba 0x3cc383825f065a 0x12440fe435d8662) (w 0x106c1a6842f06ba 0x3ac19780f3093e 0xd36079881f009e 0x207c2468b39011d))) (q (q (w 0x102c25386190af2 0xdbc204834d020e 0x1f4016825f065a 0x127c4d3806d0262) (w 0x130402780eb01e6 0x17c4491408f8662 0xae430a82730bd6 0x107c27282a304d2)) (q (w 0x27842e28613094e 0x119a151c40d0506 0x17f454d84310346 0x68e14185a90bd6) (w 0x17041c684df0cc1 0xa0c20682a30346 0x3ac079813300fa 0x1f40fe842e80fb))))) (q (q (q (q (w 0x2f9420d84790922 0xddc43584ff103e 0x2bcc187832f06ca 0x23c1e1821f0812) (w 0x1b402780f3093e 0xaf4624407d81d6 0x1c1c23c8503075e 0xb40ba882f09a2)) (q (w 0x2f9403e8c2301d6 0x3ac0278af301e6 0x9740798c1900da 0x23c23e8316811f) (w 0x13c079807d1846 0x1a7a03ec0eb00da 0x1444330408f81b2 0x3442d682fe81d7))) (q (q (w 0x3ce1ea83d7056a 0x13c414833501d5 0x3ae03688290812 0x1f5a0d1c04f142a) (w 0x68e03e81a300be 0x26a20fec4550935 0x9d413b87d10f4a 0x13c03680eb005a)) (q (w 0x15d42448494843f 0x1b40758539138a 0xccc16342a3809e 0x112c2488c290832) (w 0x87c07989f50546 0x1f5c0d180eb009e 0x220a079c30f00fa 0x22841ea89130996)))) (q (q (q (w 0xbfc54d82b51852 0x313c47b854b0b52 0x13c036830f01e6 0x1f43eb81a301d6) (w 0x1f3424382d081e7 0x244c10b844b1262 0xe4c4b38302858f 0x15242a585bf0b52)) (q (w 0x208a168c8f7015a 0xf541eb82b501a2 0xcb623e8a1c862f 0x153c197c0d10239) (w 0x10ac15a85ed07b2 0xcb4618840d0bd2 0xc5c4fa8c4d0832 0x313c10f82a30886))) (q (q (w 0xb1c614828305a2 0x13c036802d01e6 0x1f43eb81a301d6 0x13c036831d17d6) (w 0x16a41f840f381d6 0xc3c26a854b10d6 0x1be42048af311ee 0x68c61487510e86)) (q (w 0x31c036853901e6 0x3ac027807d02b2 0x36409b8686843f 0x47439e81db189e) (w 0x3cc0d1811f11ee 0x564063806d0a72 0xa8e075804f00fa 0x1f343f082bd1861)))))) (q (q (q (q (q (w 0x2a6c181830f0812 0xa0c151854b0b52 0x115c07981a300da 0x1022151c0eb009e) (w 0x2fac0c08af315e2 0x13c22b807d00da 0x277420d42c781d6 0xb4622b8821120e)) (q (w 0xb4416382a3043d 0x87e036804f01d6 0x29f2151caaf0ae9 0x87c02782a316e6) (w 0x262c3c381208547 0xa1c04c846508d6 0x208c20688810c52 0x151c2a48bf90b92))) (q (q (w 0x52c47c80e7189a 0x30c420b87df057a 0x5745b989691396 0x1f8403e87d70346) (w 0x30a422182a301e6 0x266075804f0896 0xaf420685e917d5 0x313420c832b1862)) (q (w 0x2642ba8489122e 0x13c221844b1852 0x1f8410f81a301d6 0x144c41e409981e6) (w 0xf441a38bea8297 0x2644108c4d0fc2 0x151c40a80eb00da 0x3cc151814b023a)))) (q (q (q (w 0x52e03e87d70346 0xad415e88431861 0x3ce07987e10296 0x1f7c10281b311a5) (w 0x272c27e87d9189e 0x15d45b98bfd138a 0x2644108c4d01e6 0x87c0d180eb00da)) (q (w 0xbf203ec07d0fae 0x285403e4099842e 0x13f2027c04f01d6 0x1b40f0407d94a2) (w 0x10f401686390086 0x2bcc26a88f5009e 0x10c01686390812 0xb6036804f087a))) (q (q (w 0x1b2c24487f70a09 0x10e48984d705a2 0x85c021884b11b9 0x10b40ce84668087) (w 0x18dc31a86291102 0x174c4088abb081a 0x11f45928647167e 0x110c01684790912)) (q (w 0x14f424c849b08ae 0x1b61a38392809f 0x13a075cb0d1421 0x1a8c349404f8086) (w 0x3aa079c02d0e16 0x13c5de831911ea 0x3ae00287ec809f 0x52e23882ef1251))))) (q (q (q (q (w 0x8144f882450fd1 0x14e452386cb09ee 0x11ac172896c8347 0x22040c381e193ca) (w 0x212425481ad0c6a 0x103436487050c6e 0x150439a825b0e72 0x14e452386cb0e66)) (q (w 0x68c26584190982 0x68e027802d0086 0x10ac2c8838b0e55 0x13cc27b8443040a) (w 0x13fa10bc6370c52 0x130410b421f92fe 0x1ccc0d984a9095a 0x68c37786371092))) (q (q (w 0x85e016804f0086 0x141412889db0d95 0x85c382897f0547 0x130446d833d09ae) (w 0xb1e0278739005a 0x9ec15d8297031d 0xa8c23c848708ca 0x1cc4163872d0686)) (q (w 0x1c1431a88810d92 0x236c26a84d7042e 0x212426084a90356 0x1bbc39c802d0c6e) (w 0x10b20c7c04f0346 0x63c27984431686 0x68c31b86290e66 0x63e016804f0086)))) (q (q (q (w 0x2244f882510391 0x12dc25c8bd316fa 0x68c40384cb107e 0x10340c74089809e) (w 0x118c20b80890e72 0x226021804f0e66 0x13c044886b0e69 0x6544ee86ca831f)) (q (w 0x218c0c784d70a0a 0x13c044873508fa 0x201c0868ad0831f 0x1cd423e818f0832) (w 0x13c3cf85890112 0x10e2021c02d0086 0x10aa044c90f054a 0x4ec337418f8502))) (q (q (w 0xe7c04f838e842f 0xa8e2e183928503 0x17c159852d0239 0xb1e55186348577) (w 0xbf60a1814708d5 0x126218bc5a90691 0x22ac1a4431d864e 0x13cc58a84fa8657)) (q (w 0xcc62fe8348865b 0x201a199c5eb0691 0xb2c5424343937a 0xd3618d83090616) (w 0x13544af8a0109ed 0x147a1aec27904ee 0x7bc5da437383aa 0xe2642f841a86ff)))))))) (q (q (q (q (q (q (q (w 0x1354281810d00f9 0x1a3c5f48be680fb 0x2be41f48265026a 0x1d0403e874b0ffa) (w 0x1cfc407871b0d9a 0x16241ca8747066a 0x1eb42b9879f0bae 0xc3c3a383350e7e)) (q (w 0x194203ec72b0ca2 0x1f63a3807d064e 0x93c086c4d90a05 0x1f424d87468717) (w 0x12241c586ce8757 0x113c03e804d0932 0x113449987470756 0xe2e1d5807d0e8e))) (q (q (w 0x1d243a283331631 0x1bc41d58443069e 0x1d1c03e838b0e86 0xaf4195407d805a) (w 0x1944407849a8657 0x2d32199c27b08b2 0x1d1c10287fd08ae 0x944573438b80fa)) (q (w 0xebe02687470757 0x1b3c28284870665 0x1f43a384d309a2 0x1fa203ec503075e) (w 0x13412786cf0716 0x1f4122802d075e 0xd1c15e83d0809b 0x1f637986ef0df6)))) (q (q (q (w 0x1d41b380370b25 0x173417088cb1242 0xacc296811d002a 0xfdc14f80d70f42) (w 0xd411743338ae6 0xacc29687a1023a 0x166a1c5c6350fba 0x23221d7c3970732)) (q (w 0x92431743f18c4a 0x294c159440781ba 0xcfc1c6442f8506 0x10f60168634867f) (w 0x1aba198c33108d5 0x116605f83910e7a 0x1c4a245c20b0e2d 0x227a246c75501ce))) (q (q (w 0x28ac02144918366 0xe4c1b383528927 0x13c3c144c98722 0x136640787ca89af) (w 0x1d2226fc47f185d 0x130412287eb0736 0x1bfc105886b0a0a 0x13963bf847d04be)) (q (w 0xd9419582b907cd 0x203c39c84690806 0x126c5b38479061e 0x18741b68443092a) (w 0x91c0a885530b6e 0x197c2eb86a304ca 0x1e7c2c788810f2a 0x61c28686350c6e))))) (q (q (q (q (w 0x1b8c3b684e50ef6 0x82c016825d0e2a 0xdb63bf825f0dfe 0x1d8c272c1330cbd) (w 0x295c555436d86da 0xe5404887ad061e 0x1e0c2728763005a 0x6c444544e586da)) (q (w 0x15e402b805d109a 0x1dec0c3850d07f2 0x59438a876d0e4e 0x97420c87750ada) (w 0x10c016825f0dfe 0x49c1b6878309ca 0x15e1b6878309ca 0x176282819508e5))) (q (q (w 0x1bfa02bc0570efd 0x30f43e241279752 0x153c05282470376 0x1434477862f113e) (w 0x6c6073802d030e 0x1d240d8834f0ef5 0x7b419386e30e4e 0x1aec38a877f04c2)) (q (w 0x2e0c3e241b180ae 0x106421987cc86db 0x21c19385df1186 0x14741238baa88e7) (w 0x69408e801b1726 0x1e7c2c481870f46 0x1434297854f0aca 0x11e418e44e5805a)))) (q (q (q (w 0x14418482b508d2 0x61c31a888109ca 0x6c43ab84730ef6 0x1c9c193826103da) (w 0x15c35d86e30eda 0x6c63bf802d0e2a 0x1472239c1ed09c9 0x4645d4822d048e)) (q (w 0x16445c986e089fb 0x14bc42684fd0f42 0x197a27ec02d0a1a 0x91442f41b18362) (w 0x166c18887628a27 0xc3c13f89390812 0xdd417f83030e92 0xf641b283d7056a))) (q (q (w 0x38c32f87a509b2 0x27f408e875701a2 0x1434159854f0b56 0x1b8c3b6872700be) (w 0x1dfc01680570d76 0x11cc130427f8e72 0x1b8c02b86bb00be 0x9fc3bd87270eda)) (q (w 0x6c638a81b10e72 0x21aa13fc13b0cbd 0x168a239c84b141e 0x27447744d985a6) (w 0x151e05c8b708a3f 0x13ea035c06b019d 0x152e27a84d5113a 0xc0a2a8c31b1125)))))) (q (q (q (q (q (w 0x20ec3ae457580be 0x16fc4a0838e8aff 0x148c1d745938c6e 0x1b6141806c8b4f) (w 0x1d4a2d6c2ef14ed 0xb415945b7910a 0x170662087608b7b 0x4722e2ca530b79)) (q (w 0x2e52000c0e70002 0xeea267c215099e 0x23741bd88411162 0xe421bdcb9517e2) (w 0x28f448e45c98142 0x1451145cb915a 0xc34177830a8bd3 0x5dc61d89148bdb))) (q (q (w 0x17c65b5865082ef 0x17ee13d884115e5 0x20922ffc39b0801 0xd5425d460180c6) (w 0x2c5c034460d89a2 0x2de05c80b680d3 0x11a1f6c27907d9 0x20c43d840478a1e)) (q (w 0x184e4a589008c23 0x255a30ac117139d 0x9dc2a84617883e 0x1a600280688aa3) (w 0x21230cc26b16a9 0x50c090408584d6 0x144628887f88243 0x2e82023c4dd008d)))) (q (q (q (w 0xc8c564461f842a 0xf3628783cc8c5b 0x105a29dc86b0a75 0x93c592463988a6) (w 0x82c352463b84a2 0x194631d85028c7b 0x1a3e4478a650811 0xc22366c41f0859)) (q (w 0x2c82367c78b1472 0x1bc62e185db080a 0x191a383c52d0b79 0x52c24c473f90de) (w 0x84c38b414b88fe 0x39c38247438cd6 0x1c2a3a2c6ab0e5a 0x1d3437a86750a3e))) (q (q (w 0x30e408e474b8d62 0x74c0de478591f2 0x245c0cc86468f0f 0x1af23c4c811175e) (w 0x122c375478b8c7a 0x1bf410587808917 0xcce1f083328f63 0xcda083c14b020d)) (q (w 0x126c243880f054a 0x66448b47c9892a 0x2d2408e4199975e 0x1f465ba86b08f97) (w 0x1ae43ebc05f0e6d 0xe0601683808fb3 0x185a3efc4d314f9 0xa0c1c646dd8dba))))) (q (q (q (q (w 0x11c40cb84768fc3 0x11c66108736832f 0x11de37c80ad0d69 0x19e23f3c98f08e9) (w 0x1f841c786f90142 0x1fb605681808fd7 0xe345598ad308ed 0x1fe61c68b33071e)) (q (w 0x1ff633282130d79 0x10ba087c29f021d 0x199435681db073e 0x205e23c8498853f) (w 0x1a2240cc21b172d 0x2d1c38480d916b6 0x207e26588c49037 0x1922346c2490d19))) (q (q (w 0xfc2411c7a1015a 0x61c3174829873e 0x20c609c8652905b 0x20ee23e882f13bd) (w 0x21f241ecbf30de5 0x4ec33e483f903e 0xb43d88264908f 0x1af41cf8664909b)) (q (w 0x7760f481dc90ff 0x100c313839917cd 0x221e0958660910b 0x172053c0a716dd) (w 0x9e426f405d890a 0x9ec42581fc89bf 0x12ec4f684f683fb 0xf6426683551402)))) (q (q (q (w 0x21f2449c2d31096 0x2ebc403881f03ce 0x108620a8420900f 0x162244ec5e7161d) (w 0x26240a545f78bee 0x2ebc0e182588297 0x1c3a0e1c1bf0332 0x1bea452c711081a)) (q (w 0x269c51548ab95aa 0x2804526827a915f 0x232e016850c9193 0x632469c02d062d) (w 0x1c1c08e418d8abe 0x664403455f81a2 0xc94191865c900f 0x23d615a85f891cf))) (q (q (w 0x9ea47cc1370c7d 0x24aa484ca73145a 0xd543db490f8736 0xc9c1bb89348f6f) (w 0x247607383d0922b 0xcbc1ec4939868e 0x1db417a8740865f 0xbd6211841d0e9e)) (q (w 0x1a5a3a0c39b0719 0xaca49fc679026e 0xbc447d46f18de2 0xd0c26584ff05e6) (w 0xbc6003886f039a 0x80a166c2cd1411 0x86c05c825b05e2 0x13dc1be827a85e3))))))) (q (q (q (q (q (q (w 0x26f4067c0cf0222 0x86c05c81770bda 0xac0b681730046 0x1c4a178c2f1003e) (w 0x231c33e42f384b6 0x231a1bec6b9091a 0x250635c8a6b1772 0x19f4392876b0dbe)) (q (w 0x97c4a5c50d0b1e 0xbc40c0801305e6 0x96c01685bd0a5a 0x1b7c4a0871285e7) (w 0x250633e87250ed6 0x14224a6c44b145d 0x24027848909e2 0x8643f482451282))) (q (q (w 0x6040098205042a 0x163c2de852d05e2 0x96c17b802d0a1a 0x1d844df867c89e3) (w 0x7ec1ae45098d72 0x9ec1aa84cd0976 0xa4451784510bda 0x18c32e41fb929a)) (q (w 0x19720fdc94d03f6 0x216c031835d929a 0x24440fd841b0522 0xcec031830c83f7) (w 0xeec13c82df125a 0x1144148800505e2 0x24b64a681fb145e 0x24b452d8b8706b9)))) (q (q (q (w 0xd7614881731586 0x1ae42e0848d0a11 0x1d842e087ac8a13 0x24b64a682f1005a) (w 0x261418780670d71 0x1d8433e8755125a 0x96c0c0802d05e2 0x1972496c94d03f6)) (q (w 0x24b42048941864a 0x25021aec94d06ba 0x14240c04941929a 0xb4187894105e2) (w 0x25340fd825b04be 0x24b4513886083f7 0x24441ae841b03f6 0x17b406741fb8522))) (q (q (w 0x5b4015801f02ee 0x2e40fd82030046 0x30d200fc21b076a 0x7c57184b311aa) (w 0x7ec003821b172e 0x206c09c8986803f 0xb42de87a10a5a 0xc8c434804e8047)) (q (w 0x16f4296894b05ee 0x7c0c0802d0026 0x2d7401186a68057 0x7e12f801f0056) (w 0x7c204828511f5 0x7ec406402384b6 0x298402740238046 0xbdc12d801f0046))))) (q (q (q (q (w 0x1ba40fe401f83f6 0x115c004402383f6 0x13c457584f504aa 0x13c26a8b7706ea) (w 0xbdc12d80071122 0x8429840238046 0x8e12f80228057 0xeec13c84930079)) (q (w 0x8c17b804f1486 0x8e00f81fb05e2 0xe04202839d0c7d 0xc9c187802d0caa) (w 0xbc412d81810046 0x11d200fc2f3003e 0x1182011c2d70082 0xaa020c2b102fe))) (q (q (w 0x2c941f540cf864e 0x2ae40c9416d964e 0x1b6a0bbc3191736 0x5fe0a181471646) (w 0x11a20fdc4d90bbd 0x17f45c441fd943e 0x1b72158c3490f46 0x1e9c0ef83710542)) (q (w 0x101417387e90f66 0x1c9c37183810802 0xbc61d48213005a 0xdc415083110db9) (w 0x1ecc3d387ad03be 0x1c9c37187e914c6 0xea410983fd005a 0xbc433f42f38cfe)))) (q (q (q (w 0xd7602b86ba85e3 0xe761fe8aff0e91 0x6c21d4c263136d 0x2d6418e44618446) (w 0x1f843a444b3979a 0x115c24e897f067a 0x12cc39c83ab1576 0x1e0c46e87751396)) (q (w 0x118438a82b30b86 0xe7401687ad061e 0x96c0d842f185e2 0xbc43bf41b18dfe) (w 0x1ce40ce832a85e3 0x7440ea84b303e6 0x1e5442a824d0f06 0x14342bc86370fd2))) (q (q (w 0x130423c847d0ef6 0x88c12989530a0a 0xf8434e876d0dc6 0xe7601682090efe) (w 0x166458483130f59 0x1fa412381510a4a 0x1940fe44578412 0x147c1a486bb0bfa)) (q (w 0xd3c23c877b030e 0xb43bf8327063a 0xe7438a84570e72 0x1c9c37183dd07be) (w 0x7ca032c02d0eda 0x1dd4292816503aa 0xc3c18888dd0b36 0x1e0c1d183a70a52)))))) (q (q (q (q (q (w 0xfdc31b85730fd2 0x1db439386e305e6 0xb433f82090efe 0x1e0c1ca804283fb) (w 0x1dfc1fe8a6307ee 0x1d5c03281fd005a 0x1960d882f10cfe 0x1eb41ee83130b35)) (q (w 0x176c58f8b0907ee 0x19432f41fd8566 0x19429a876280cb 0x1fa2178c77f0cbe) (w 0x145428e820f0496 0x26c09c869d01aa 0x17c1fd811d012e 0x15c35d865f0a9e))) (q (q (w 0x143437187270eda 0x19fc0328763005a 0x1e8c0cf82b0812f 0x26c04e81b08137) (w 0xc943bf831d08f2 0x1aec32f80970e72 0x1d8c178877b00ae 0x15e016867f00ca)) (q (w 0x4d402b406584fe 0x1e8403a83d0812f 0x26e15985cd01c2 0x139434e80f90e29) (w 0x1dec00180531426 0xd4c11c85b50b72 0x1db439386e30eae 0x10a43bd40f9867a)))) (q (q (q (w 0x4741a78499033e 0x2ac1b480f9078e 0x18ac1c8838d014a 0xd242fe85c30a5a) (w 0xc2c13e8309056a 0xacc2ed87630802 0xc9c3a48065005a 0xe6c26b40f98efe)) (q (w 0x19417b87630e92 0x3e63bf80f9072a 0x14b402b8a831635 0xb407c80510566) (w 0x96c093851c8363 0x1db439386e30496 0x1ac03f8874824f 0x1c5409383ef040a))) (q (q (w 0x4d434e80d51652 0x15c3b181b10eae 0x25403080630baa 0x3e4028811d0f46) (w 0xb4159852d00ca 0x1f8c0488aaa80c3 0xe5420083e10eae 0x2c6c032802d0ec6)) (q (w 0x14408e80d100c2 0x14b43bf805701f2 0x15e01682b30bb6 0x14cc046824b0095) (w 0x14542cd8be702a2 0x741888b2d0a42 0x17c2ba82ff0532 0x1d5c4d180d500e2))))) (q (q (q (q (w 0x34404b869d01b2 0x1ce402f83fb023a 0x150c29685ab00ae 0x1db439386e30566) (w 0x197c0328763005a 0x8340fb404b86ba 0x1861cf85c880af 0x19646e844b0111)) (q (w 0x2a3a035c2a10c2d 0x89c2c8407f8516 0x23601687a10fd2 0x246109839f173d) (w 0x236204bc39f0b89 0xf5c19e83d9056a 0x6bc1a284ac81f3 0x180c30285150b2e))) (q (q (w 0xdc00c847b12da 0x159458881a5053a 0x215c1a485eb0a1a 0x103419882e50c6a) (w 0x6be09c863e824f 0x2b3a0d8c3c905fd 0xdbc3f4427f862e 0x22dc1df42b1805a)) (q (w 0x3122178c47d1332 0xaf445b850308f2 0x198c06e82f10cf6 0xdd410f81af0ce6) (w 0x87e33783bf16fe 0x2f1c2f3821100f5 0x1734132822d07a2 0xacc124858f0a5e)))) (q (q (q (w 0x198c06e802d0a1a 0x19c43408677035e 0x1ee33d8673057a 0x22344dd84791765) (w 0x170c2fe87e10cf2 0xcf401682b30692 0x9d4157807b11a2 0x19c4178867b043e)) (q (w 0x21a41ca867d0cde 0x2b0c025407b8cfa 0xf741ef8804843f 0xace5d7804a855f) (w 0xb1a179c9270095 0xc5e0d984911286 0xd1633e80a10df9 0x192a1aec50f0809))) (q (q (w 0xe7632087a101ae 0xe7e028830b14fd 0xe8e5a6863911a9 0xc221d3c8f70099) (w 0x12fc02543c78646 0x5d60ba804a8853 0x12a22bc0ad0099 0xb43d144618f9e)) (q (w 0xaea259c0ad093b 0x204c02542bb805a 0x135658086bc897f 0x12a0e6c49f0399) (w 0x12e402544d389a6 0x12de25b804a8973 0x12a25dc4bb0095 0x71c0254415882a))))))))) (q (q (q (q (q (q (q (q (w 0x106e24f841a838f 0x1012257c4af0095 0xb42004405805a 0x132e265804a8803) (w 0x13aa268c4d10095 0xb427644d7805a 0x139e01684e689cb 0x12a274c02d09d1)) (q (w 0xd64025435586aa 0xd8624f836086b3 0x12a1b1c49f06c5 0xb4201435b86b6) (w 0x1336266804a8807 0x9920e2c1c50095 0x127c4414265805a 0x106624f841889d7))) (q (q (w 0x12a1fbc02d07ed 0xb42c844ed9182 0x142648b804a89e3 0x12a286c02d0f55) (w 0xfb4025450f905e 0x7ae24f81ea87db 0x12a28fc93b0095 0x1e6c0254531928a)) (q (w 0x14d6016879e8a67 0x18da2c8c02d0f65 0xb41a44597805a 0x172601689788693) (w 0x12a2eac02d113d 0xb43d046059206 0x18d64bb804a8c57 0x267231bc49f1351)))) (q (q (q (w 0x27d4025465f893e 0x19de4e9804a8ce3 0x25ba33fc49f133d 0x127c4d3469d893e) (w 0x1b763dc804a8d77 0x12a371ca710095 0xb453546e994e6 0x12f625e804a8dff)) (q (w 0x16ea38ac9c10095 0xb43d645bb805a 0x1ce6540804a8e4f 0x1ed22bdc57b0095) (w 0xb446d4749805a 0x1d8e56f804a8eaf 0x15ca3b6c8110095 0x2b440254573805a))) (q (q (w 0x1dee4be804a8eeb 0x12a3bfc02d1145 0x2a540254783969a 0x15f6016857c8f37) (w 0xfca3cfc99b0095 0xb444543f3805a 0x1e8e5e1804a8f43 0x12a0dfc1bf0095)) (q (w 0x2e8c02547ab921a 0x1ece5e0804a8f5b 0x25223dac49f1405 0x156402547b9805a) (w 0x1f3e5c2804a8ab3 0x332147c02d051d 0xb44c040cd805a 0x20460168bec901b))))) (q (q (q (q (w 0xb821fdc02d07f5 0xb431742e1805a 0x204e01689848c5f 0x12c2417cc250095) (w 0x233402544b1805a 0x218624f8b4090ab 0x12a3edc02d0fb5 0x247c025445b88b6)) (q (w 0x1e9e01687a690d3 0x3ba441c02d1321 0x27a402540ef805a 0x223601688ee9117) (w 0x1e3244fc49f1349 0xb41fc478d893e 0x228e5fb804a87f3 0x12a288c5110095))) (q (q (w 0xb458f44b5896a 0x213e016884e9183 0x12a466cc1b0095 0x235402548d997aa) (w 0x2086410804a91ab 0x1a8a46dc9f30095 0xd0c02546a3805a 0x124601684908687)) (q (w 0x2f7a1c5c02d0715 0x2b1402548ef805a 0x10be016842e9207 0xcaa198c02d0661) (w 0xb4199432b805a 0xe2624f83888667 0x164a2ffc02d0bfd 0x133c0254593805a)))) (q (q (q (w 0x1a3e347804a899f 0x12a163c02d058d 0x2894025460d8c1a 0x1f2e01687ca921b) (w 0x208a0ccc1990095 0x21f40254823805a 0x20fe41f804a90fb 0x12a41dc83b0095)) (q (w 0x1e2402547df8fbe 0x101e01684068f13 0xa7a3f4c02d0fd1 0xb45c8429f805a) (w 0xdb6016836c922f 0x221240fc81f0095 0xb43a54885805a 0x224e449804a8e97))) (q (q (w 0x20b2174c2e90095 0x1084025482d805a 0x2426484804a8843 0x7f217ac49f05e9) (w 0x201c02541fd805a 0x123e247804a900f 0x12a0e1c1c30095 0x127c37847b78f6e)) (q (w 0x127c45746f1805a 0x26e016809a893f 0x9fa093c02d024d 0xb418b427f805a) (w 0xb6016839c862f 0x12a1cec3a30095 0x1efc389404b9802 0x1efe12487e88747)))))) (q (q (q (q (q (w 0x10f2457cc470ec9 0x8243f4491f902a 0x24b612287e8924f 0x2c2a49dc1b309e1) (w 0x25062828503090e 0x250e1a4840d1715 0x25163a6839b0eb1 0xcae382832b0e11)) (q (w 0x1ad435b883713c9 0x21cc0ef82c69293 0x252e465852f035a 0xfda0adc15b0c3d) (w 0x24ea30fc70b1596 0x253633e86fd0412 0xfda4a9c1b3122d 0xe541fb495587c2))) (q (q (w 0x22e645c865e92af 0x256646883750c6d 0x139c14c84a10719 0x126c292844317ce) (w 0xdd41ea82b508ca 0x170c29a8625061e 0x8441a485fd0b7a 0x1bec5558395173e)) (q (w 0xee434e8a1b08f2 0x1bb435f86f70e02 0xf8437983fd009a 0xee61ca84050d0e) (w 0x26e444488ab0bf1 0x1ed432f827b056a 0x22aa250c41b0df6 0xad4232820506f6)))) (q (q (q (w 0x9141ea84790fd2 0x12844488375116e 0x26f437d83490bfa 0x2b6a250c7b51192) (w 0x18a449886f91156 0x1bdc4ac8597113e 0x1bbc26e86fd009a 0x1bbc18985990be6)) (q (w 0xf9437686f70942 0x1bf41dc80e907c6 0x1bcc1ca8405061e 0x255c1c0868707c2) (w 0xe0609d864881d3 0x76a1dcc0e90dea 0x28fc1dcc3b91072 0x1341ca85bd0b86))) (q (q (w 0xf9607486f50de6 0x24444f83b30cd1 0x1bd402687010d3a 0x1bd2202c3e501d2) (w 0x1be21dcc0e90772 0x10bc27785c51306 0x19fc37784ff0836 0x101444d8285113e)) (q (w 0x1bd41f288b90772 0x3a6026839501d2 0x1922142c13106dd 0xf9607483b98272) (w 0x28fc202c5bf0b2d 0x47401b8bc68943 0xa64157851501ca 0x294055892b07ee))))) (q (q (q (q (w 0x16f42e6852d0942 0x140c11981c889df 0x14d42c445f990de 0x22262f583489073) (w 0x34431181230381 0x203c549804d07b2 0x7b45bb88b11096 0x153c244850f12ea)) (q (w 0x7bc25441239196 0x1c444528b110fd2 0x165c42486290e1e 0x12ac06883da8383) (w 0xbbc0e081b30962 0x165c42484c116ee 0x218c22a8a110886 0x9143fb81950832))) (q (q (w 0x48c1d584890a0a 0x7062448495119e 0x2b9a0f7c48b0fd1 0x82c30742ef925a) (w 0x232c297822b05de 0x7045738251048a 0x992177c1230366 0xbbc0f743db8416)) (q (w 0x2b9c128824503da 0x94413041ef8382 0xddc49b81ed15ce 0x21ac4ba86bb04f6) (w 0x48c0e081ef0912 0x5660ac8b4a8247 0x187a0e0c97312e1 0xdaa0f7c71717a2)))) (q (q (q (w 0x149430e85f506fe 0x1fa2177c2070aa6 0x1c3436182ef116a 0x165c42486290912) (w 0x1b340b2854c86ff 0x6ac2cb862902ca 0x140426084a9028a 0x2124244837f04a2)) (q (w 0x271c45242518b2e 0x150426e848904a2 0x122c49642518832 0xdfe2448ae7138e) (w 0xdfc12889c70e1d 0x12c2128c48903da 0xdfe5bc86970492 0x1d3c43187fb05dd))) (q (q (w 0x82c06e81430306 0x92435188790456 0x14bc2c781b30832 0x165c42486291196) (w 0x48c557825106fe 0xbbc20686988963 0x6543f488630416 0x1a1434a8ae7048a)) (q (w 0x18a4424837f0962 0x2abc20c82510b2e 0x2b9428542518246 0x200c079437f8fd2) (w 0x102c43284a88963 0x13a2280c5971092 0x183c46784c10416 0x1254221850110c6))))))) (q (q (q (q (q (q (w 0x9143fb81950456 0x122411181b315ce 0x1e54465852f04a2 0x1fdc1c441958b2e) (w 0x13a20acc1590713 0x9942c5879510ca 0x125422187170916 0x13a43cb82648a03)) (q (w 0x9140ca85008aa7 0x9440ac8ae7138e 0x154a0acc48903da 0x22bc1bf41958416) (w 0x48c0f68573032a 0xc3c24a8443155e 0x94624484c70932 0x110c12881950ec9))) (q (q (w 0x5640cc8489092a 0x9442608c1684a3 0x143c458849884a3 0x22d40ac82510912) (w 0xdb435241598912 0x2a72128c6eb0de6 0x23fc08f42a7854e 0x229c3f8811c86ff)) (q (w 0x299c29185b300aa 0x294055859b100a 0x143c0e0827a892b 0x70620a898908fa) (w 0x243c1f483110929 0x1afc37b87010ffe 0xff402683c30dda 0x1f8224ac5bd0bb6)))) (q (q (q (w 0x1ffc24a85ff06d2 0x170c1fe804d0e02 0x142224ac5bd0bb6 0x1be424a850188fa) (w 0x125637586fd0382 0x70428084c7039d 0x1bf41dc847d0a0a 0x2a5a0e7c4950dea)) (q (w 0x9ec1aa879b000e 0x14cc37e8989089a 0x9f414186f9082a 0x1c9a0e7c04d039e) (w 0xf9437a8395061e 0x26841a085d0892b 0x1bb437b86f90fd6 0x1bf4515841b1386))) (q (q (w 0x42c1ca82f70626 0xb9c1f286f501d2 0x2372263c04d137a 0xf22a9c6fd092a) (w 0xdc43ab458b8786 0xa840c745b38682 0x22ac2d985d1031f 0x1be437e8a2b0b16)) (q (w 0x13426386ef0aa6 0x3a408586ed0dee 0x1c9c1fb82e7092a 0x16fc1f286f5072a) (w 0x22ea24ac5970c52 0x295c35d44c7868e 0x1bd437e8727061e 0x19222a9c39507ca))))) (q (q (q (q (w 0xf9407483bd026a 0xada074c553092a 0x21242cb42b78732 0x12561a284f087cb) (w 0x3a168c2d10659 0x85610c82151676 0x21fa151c2a30b79 0xcb62e780b7003e)) (q (w 0xc6a2a9c13b0c85 0x9f458b83271152 0x16fc1c78393072a 0x190c356833d0b2e) (w 0x25435880470d7a 0x162e2a980b70172 0xcb42d9c405071d 0xcf404a858b167a))) (q (q (w 0x16ca2c5c6ad0106 0x173e35686bd0736 0x29d41af837711fa 0x1ac4041833d012a) (w 0xe3c3fa84e48d9b 0x28bc35e87fd0886 0x2cf405d832d003e 0x1ab4041833d012a)) (q (w 0x239c034432d8b16 0x165c2df839304fa 0xcf4356832d016e 0x2b743214069812a) (w 0x16fc1c9827d061a 0x1a436682d50b2e 0x1ab4041833d012a 0x1272034c32d016e)))) (q (q (q (w 0xc340288069012a 0xcb648a831a816f 0x2be22c5c81b0c55 0x16fc1c785f1064a) (w 0x96c01581810b2e 0xcf404a80bb003e 0x117427c40bb8106 0xc9c1908c0b06ee)) (q (w 0xc2c1c783250636 0x165c02885bf0022 0x5540a9833d093a 0xdd461b401182ae) (w 0x2e42a38011093a 0x1a404180950176 0x2be419284088023 0x16fc296838f130e))) (q (q (w 0x29d40c085970b7a 0x53c12d801f067a 0xd5413d40bb8882 0xac2f6841b057e) (w 0x2ec010844110b6 0x44220814f0172 0x9c0348083012a 0x4d438389868023)) (q (w 0x2cf404a825b0b16 0x2da013c0690022 0x46008802705aa 0x60413e833d0545) (w 0x46008809504b6 0x22b41bb83231269 0xa442d802b0bda 0x4404180c10042)))))) (q (q (q (q (q (w 0x26f44d780bc804f 0x842f684eb017a 0x4404180c10052 0x2f4064811080d3) (w 0x17b4034835504f6 0x30401080290056 0xe3a034c0110106 0x1342de85c31886)) (q (w 0xcf404a83551096 0x4404180c10056 0x23ba013c02700d2 0x160c12285350b12) (w 0xc341e9802706c2 0x20c06080210052 0x216c19680690022 0x84014802b0bda))) (q (q (w 0x9e00880830182 0x4dc08d80d90c81 0x232c329854f012a 0x4405e80270d72) (w 0x1a419d802a80d3 0x9e413b80110182 0x1a6041802706be 0x21ac010802901d5)) (q (w 0x9e400880c100d2 0x20c013835f06ee 0x1ac440385ce80d3 0x20041c740b7812a) (w 0x1dbc2d340b98736 0xf7c07280e10dce 0x14fc1e583d10736 0x16f42e185cd071e)))) (q (q (q (w 0xad405b8013012a 0x4ec0108029061a 0x30402680bd00d2 0xd8c403833d0022) (w 0x86041802714ea 0xa63ac80b90e99 0x201c01480210ec1 0xac18780b7012a)) (q (w 0x2f4034813b019e 0x1340138a7506c6 0xcf400880830182 0x86105808c8023) (w 0x722008c1250021 0x61c1fc402790de 0xae4da814a8053 0xd4a02bc0a100ad))) (q (q (w 0xa8c1b38079127a 0xcc02d8283085e 0x1ad2034c49d0c56 0x9f42138443087e) (w 0x15c03087a702c2 0x232c2bc8665041a 0x1ab443f85bd0b86 0x96c376407989ba)) (q (w 0x2e64698574816f 0x9b413481870661 0x2b415140bb8e06 0x30628983da817b) (w 0x326135826d10d9 0x33e13582691239 0x2e2064c3e50191 0x2f205cc26904ce))))) (q (q (q (q (w 0x2f638d826b04ce 0x1aa206cc0b90e31 0xe32075c0bd04ba 0xa8a088c39b080a) (w 0xc0a092c26b04ce 0x324381414b91a6 0x54e4de82208193 0x55e136826710b1)) (q (w 0x87a05ec0bd0d51 0x99c08841c982e2 0x3ac064411184d6 0x88620a81fa8193) (w 0x14fc05081310cd9 0x1c82050c4050e36 0x165c31481570f66 0x2ec39180c903da))) (q (q (w 0x99c3a040c981d6 0x324394871b04d6 0x2f4050871f080a 0x2f648f80ce8143) (w 0x5cc4c984d104f5 0x215448c86110b0e 0x28437684151116 0x9ec1678a088193)) (q (w 0x161c0b9899304b6 0x28437684151116 0x3ac16c85a281d7 0x32620a80c906aa) (w 0x284376825b0175 0x32606480eb8e46 0x2cd20abc25b0e05 0x97c35480d90646)))) (q (q (q (w 0x32405086ed0e4a 0x9dc4cc8af28193 0x32607587250192 0x1c8a05bc0a1016d) (w 0x1bb2134c0bb0442 0x1c6a13cc0a104be 0x326064871f0222 0x2ae429c86771649)) (q (w 0xb4c13489ff03f6 0x2e439187191126 0x1c9413c86a90176 0x1ca405086ed04b6) (w 0x97c35440b98192 0x2e438e8703019e 0x173412d80a10dda 0x2e605086ed0b7a))) (q (q (w 0x1bb412f80bd0d51 0x9240ab40bb8142 0x2f605086ed0fd2 0x8e432683270e49) (w 0xf04296832f00a2 0xb4c38f82790d52 0x36438180bb0e3a 0x3ac05b82790d52)) (q (w 0x1a2c09c864c816f 0x19b205dc0b7017a 0x138c06287291032 0x170c260838d0176) (w 0x99c09285bd0eae 0x2dc05c826b04da 0x28638d80a10dda 0x211445684cd15ed)))))))) (q (q (q (q (q (q (w 0x12fc4a8848105b6 0x79411f8647032e 0x5ec25b84290f36 0x9400380050a66) (w 0x9610f8173082a 0x1d8c25a862d0db9 0x14cc20a82770c0a 0x5cc003802506be)) (q (w 0xd644864025843e 0x9420a8a96816f 0x10540ff84288173 0x7fc30240bb843e) (w 0xd7c05c821f082a 0x2ee00580b90176 0x28240c9846f15f5 0x2ec05c841504b6))) (q (q (w 0x18140e28148817b 0xb6c4848a44818b 0x31405e855912a2 0x87c01280b90176) (w 0x2da413d4025882a 0x10544a889090173 0x235c12c40bb804a 0x21bc2048233060a)) (q (w 0x218c24284d10a06 0x254448480bb0c0a 0x9420a84bf0ab2 0x4e426884128177) (w 0x21bc152833904f6 0x239c3b140bd8812 0x8fc05e828b04f6 0x242423e80bb082a)))) (q (q (q (w 0x2e205ec0250906 0x120c48480bd0c0a 0x2bf205cc025082a 0x2e4287892904ea) (w 0x281205ec415004a 0x24bc21440c58516 0x12406280bd0a0a 0x105405c850f0c6a)) (q (w 0x472012c0bb004a 0x26c2024c05501ca 0xb1c27884a10982 0x2ee45a882c8173) (w 0x1caa05ec80f0931 0x100a062c66f118e 0x228408240c98622 0x18641c740cf87b2))) (q (q (w 0x2db4019878681b3 0x15e431188f703f2 0x1e0a075c0a10a9e 0x2362082c45b0c72) (w 0x125437e41118dc6 0xf7c1ee8904824b 0x162442641578142 0xe9c37e417b8a6a)) (q (w 0x14720c9c5bd0a5a 0x7dc0f98ba903aa 0x14a40c981a100a6 0x1b7c3b5859702f6) (w 0x5ee05087b10dfa 0x232c02c81a101d5 0x46a075c0ad093a 0x64e050811f14be))))) (q (q (q (q (w 0x25720f2c1390cb9 0xe6401980e10032 0x128424e862b0546 0x192a10fc0a1068e) (w 0x300c36b42398266 0xd720a3c141028e 0x243c39d423f8736 0x1245d482ae84b3)) (q (w 0x1c9c1fb852d0626 0x9fa133c0a10b7a 0x2841ff82af0536 0x9ae51087a684d3) (w 0xc02136cc510d35 0xe8c3f4427991a6 0xa6e0cf8b2884ff 0x1ae42de862f0a5a))) (q (q (w 0xa961d1869b0e26 0x3ec08082bf81a2 0xd459440f581ea 0x15f4317852d035a) (w 0x1dac36f85bd0c56 0xe8c34d87130d72 0x188c3a340358142 0x99207dc5bd0a5a)) (q (w 0x4062c7852f136e 0xd6c16cc0f507ad 0x171417d87268607 0x27c24e85c10643) (w 0xcb63b087470cfa 0x7e40cd81690a41 0x5a605080ad124a 0x66e35c87d90965)))) (q (q (q (w 0x11a201acab70069 0xf6426082b513d6 0x17f416c833d058e 0x30743d08349048a) (w 0x1c4c0d980f50ef2 0xa8a163cb8d0606 0xcf4056849d0f82 0xd5c18d825d0d72)) (q (w 0x197412d86fd0e8e 0xb1e16386fc865f 0x47c08e80ab1725 0x14b438986df0d72) (w 0xe1219dc0a10b7a 0x2841a4852b173a 0x68419d851c86a7 0x1bc12f86b906a6))) (q (q (w 0x252c3a3876b0dbe 0xcbc389833d0ef2 0xb1e19782c70606 0x177c4618a870831) (w 0xcbc32e831b058e 0xc0c07a800b06ae 0x1bf40cd80f585b2 0x66e3a3825d04b6)) (q (w 0xfea163c40d0ef1 0x1d1c39b867d013e 0xc6e09b803485b3 0xc6c35c80f505b1) (w 0xb66181819b00de 0xc6e35c832d0e6d 0xd4196c1350cb9 0x3d403782d90636)))))) (q (q (q (q (q (w 0x197207ac3030336 0xc6e07a82d9825e 0x1d1a07ac25f01e9 0xc6c07a894d068a) (w 0x3d6181819b0e26 0x162410486a304d9 0x19f412f86fd0a6a 0x15a0cdc3b105b2)) (q (w 0x2f8c315426d82ca 0x3d40cd86b903ca 0xb645eb8b5085b3 0xd216cc19b0d72) (w 0x1bf412d819b00de 0x18aa16cc1e505b2 0x25aa181c6fd16a2 0x96c152431b857a))) (q (q (w 0x79407a86b917c6 0x2f8c5eb83030336 0x66c0f280f50d72 0xcbe0cf862e8607) (w 0x96c389875506da 0xcee0cd86b901ea 0xd663b684350f05 0xe8a1aec20310d2)) (q (w 0xcb619d832d04b6 0x2384272829d02ad 0x1dac3c082130efe 0x175c20085490f2a) (w 0xcee3a388c70a8a 0x1db40418b3b06b9 0x1bfc19d84610332 0x15142c4825b0e26)))) (q (q (q (w 0x19f43a385c1118e 0x3d43aa81c5065a 0xc0c3b0819b0d72 0x20c07d86fc8107) (w 0x55a041c19b0d72 0x175c26b840103ae 0x15242a282990f2a 0x188c474850d0d8e)) (q (w 0x1bf43b587b1015a 0xa843d340fb8f02 0x75e050885082af 0xa181c0a10a35) (w 0x28429040038142 0xcee0508522865b 0x16621aec0a10ba1 0x284402435f8142))) (q (q (w 0xd8e050859a86c3 0x1452139c0a104e5 0x28428c43678142 0xec605085ba874f) (w 0x2a7a1e5c0a114cd 0x2840d444038142 0x10160508ba88353 0x2f9a213c0a11725)) (q (w 0x2841e6445b8142 0x6f605081bc879b 0x482076c0a101d9 0x2841c541218142) (w 0x117605084fc8717 0xcca1d7c0a1075d 0x28408743338142 0x11be0508884821f))))) (q (q (q (q (w 0x49a0fec0a103f9 0x28415741278142 0x120605084ee855f 0x232a034c0a100d1) (w 0x28637e880b14aa 0x206a24ac58904c9 0x45c44144b3822e 0x97c07b82be896b)) (q (w 0x212c18442bf84b6 0xd5416a803f057e 0xafe16a87af07aa 0x4fa25fc0d70c5d) (w 0x7ec49a8087078e 0x78c0f38203086e 0x3dc12f85030826 0xc3432f83770f6a))) (q (q (w 0x96c1ea80110bd2 0x1ebc01f82d5057e 0x2b456386228023 0xb540028516810f) (w 0x7e207bc7af007e 0xcf41ea413f836a 0x102c1f284ad03cf 0x254c0d986b709b2)) (q (w 0xb5400886a501a2 0x1ebc08180fd0d4e 0x18343678504857f 0x20b448b8245034e) (w 0x34435382bf166e 0xfc07b80fd0206 0x208a07ec2d50f5e 0x3dc02680d1069a)))) (q (q (q (w 0x3f400887af007e 0xafc1aa83d4857f 0x219c31742bf85aa 0x13ac0438b530dd6) (w 0x34400583d5067a 0x13407e830d04fa 0xafc008803f05aa 0x21a081c7af0206)) (q (w 0xc3413e80d103ce 0xb54008804d01fa 0x1922043c7af007e 0x13cc38040fd864a) (w 0x21c07e86f5121e 0x10cc36788c9141e 0x40c26c84750b5a 0xc34184804d061e))) (q (q (w 0x1ebc022803f01ee 0x30fa008c2d50022 0x440a78011171a 0xe5c1ae403f9142) (w 0x15cc31388b30732 0x14d42eb83490b52 0xc4c0ef8616808b 0x243c2c887a707de)) (q (w 0x3de1b38360810f 0x5da07ec8891621 0x8e18c847f0046 0x1862081c2050fd1) (w 0x7d20bbc29905ce 0x77e10584d70946 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480110094),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,8523413688831377244328),(8,14698537099),(15,136903090692231),(16,544967994196090902),(17,1085496716705767610),(18,1058472921126355058),(19,102266796662930),(20,481941788937347086),(21,132506923581645),(22,837755302261809174),(23,8892371075658583056529),(26,8855274911783164207122),(30,70730646931633742852776140),(31,1058466322848497798),(32,136355549880457),(33,136905372663886),(34,2028481147936829441297443048382492),(35,1035928528602734689),(36,1288079526508879883),(37,1121515066619011186),(38,1491030),(39,1121528812863610958),(43,11437526309087280939033),(46,15772434605),(48,12618117929805699014681),(50,1121528813870399694),(51,1040445877024710791),(52,282281462117727569246540783638),(53,472934041403162658),(54,103367400792108542871592982),(60,711652312128872478),(61,68010084177112863414378520),(62,7018293144695921571928420030791706),(63,1085494517682487497),(64,109412029908202684592807978),(65,131951261270042),(66,2332724718724998253256490438705158),(67,2454424131129564483342029243564063),(68,1044962122311278798),(70,265743168031678486),(71,9150287688078612226075),(72,8120885273),(75,544983388365463574),(76,9187564045975429062872),(77,50032745373715),(80,1080990366620385302),(83,11437373171306787553299),(88,8195009592078595304595242908794914),(91,1121520566324584562),(92,616528899539132577154924429334),(93,129749553209370),(94,132506990575761),(95,12618090910408166268998),(96,1441284387681280055),(98,10552465435253220302874),(99,1121528809910419486),(100,1585320401323024461),(102,1116992773749702686),(103,8080583733674698309770),(108,3813563557349565451057300626683036591835922438),(116,119309226369078),(117,513458190168809503),(118,1825612476385536330874805383479311),(119,9150666050926625734753),(120,131951932612632),(121,11806925115755695177784),(122,16107921555),(123,247613398103517339262421909510),(124,7505387888133931411227947395670043),(125,41210936098281900725735429453853745178),(126,517972787999858726),(127,8671010166567827783815),(128,130870426281325365985460266),(129,1515580),(130,75264266356144645139005554),(131,1085496717980942542),(132,72846304000435343800713398),(134,14295728309),(135,47189622319132747471766728702609825818),(136,1121520566660702322),(137,26039132236),(138,136905372737737),(141,157232243359766),(142,157232243359758),(143,157232243326990),(144,32947176530036429013794822),(145,132505849405495),(146,8855256894081488846898),(147,2332747007691072466023374716715042),(159,11437499269896189689875),(163,1612415116274950179),(164,91819019944070),(165,43435675926542),(166,98416089710726),(167,124804368777350),(168,222108060123170),(169,75263639076774697095299240),(170,95117554827398),(171,544983938859868216),(172,16174653495),(173,1121528264047124661),(175,11437499273196134129702),(180,51509958133631061579194127011230662666),(181,1324114369164140550),(182,9187564043223227007144),(186,1053962723623813234),(187,2028471242300673572443619741220870),(189,136355549462559),(190,1040455771153162409),(191,1630431714076123171),(192,1523798),(198,1819512527466618890),(199,13208332681419567013961),(200,1058470170803527819),(201,14943150779228225789974),(202,544999333566054455),(203,1058470170803470504),(204,16711524466),(205,1966239),(209,1121528812863414350),(212,1823976542863245327),(215,123705595461656),(216,100948737442090797922213902),(220,11289668611578937106450),(221,11289920813158069854226),(222,34456525915544701768908806),(223,124257096343666),(224,1085496718316494962),(225,1121520564311392370),(226,100617327632498),(227,842271545871089778),(228,8671010155020405497970),(229,950361788171845811),(230,837768498751094899),(231,4766908530817115286564888622915607),(235,3948053620326769246214),(236,92487031332919954129707026),(237,100066162573335),(238,1515701),(239,931024605758256128664122351638),(240,109411734719740916720287778),(242,16107970717),(245,136355281272947),(247,9150593986735719546938),(253,1058470171944542394),(254,15052993577442152669209),(266,9187518993483393589420),(267,1013423175587446808),(271,2332729673507765141262236760924182),(272,8671010166567828144242),(280,11585037213481465954335),(283,11437499272096353927190),(284,123707541676090),(287,1585333595798167632),(294,3689623566208507068444),(296,8043618185734217187342),(300,9150512855415328997454),(306,21475328056),(307,2028481148239097785172451578339351),(308,960673812940915499691307376719),(309,8523287566047618203704),(310,11437526317885521584153),(312,203417369329699),(313,1769969634775760968),(316,43985767284767),(319,131953878859832),(320,12618117929806504124441),(322,1117016414861123641),(324,12027736546106405347334),(327,517972787932512298),(329,132506654941329),(330,126458401448070),(333,1288061931906916381),(335,55011954648206590394097694),(337,47834259308566),(338,1080966175754780698),(339,127008157278374),(343,14315123814493904920648),(344,136351656902716),(345,16711647346),(347,136129065503743931046839593349617379590150),(349,5301854234),(353,12765628834200420605963),(354,12175256455500821782538),(355,1080992561147732067),(356,12175328519691929477130),(358,8670987641972487307402),(360,75264524646616315769307288),(364,131956496031859),(368,53332421484570),(372,14295728242),(373,819742553087410230),(375,61484056204830836266097729245289046050),(376,1117025214511390872),(377,1121525514999611506),(378,203424281813093),(382,199018785882147),(383,1504246261309063182),(384,1504246261309030431),(385,1787947744971800582),(395,8080196385067437056042),(397,110025605509579662919589964),(398,132506990534801),(400,3579064714900919205903),(404,16175079629),(405,65894058065284569856688170),(406,1823976541990764550),(407,32989308469263),(408,58830449360938),(409,30226724568576032986357789),(413,1841990940500246534),(415,465522895143708307142464802077541291606022),(417,1121508469750571122),(418,1080963976328306711),(420,424),(423,16175161552),(424,12470512451469814947858),(425,264949393729511753329133477906),(426,120410819158130),(428,9187518981388295790706),(429,120410684416114),(430,30226576990133590396829724),(431,1824012830304206920),(432,1747451636638908488),(433,1837523629186318408),(435,1751918947952836614),(437,112443752355270242096021554),(438,50031738740750),(439,136351656902713),(441,34458075482583139919085586),(444,65289853522526062416937096),(445,1121528813870055576),(446,86447051521488350528864343),(447,3247018815222519611406),(448,123707273191478),(450,1360145915297710094),(452,9187564043226381131891),(453,247606143921320280989574053906),(454,1540279456911474758),(455,1540279456911474710),(456,1540279456911376406),(457,1540278906820018198),(462,9187532506481231732850),(463,936857584748593167),(465,131953878859837),(467,1769933346462318598),(468,94904883147789598147919914),(469,16174768301),(470,136354542641272),(471,15052993577442018517068),(472,19109802627395240610011181250073182242),(473,123709622419609),(476,123707273224246),(478,136354476007576),(480,28723388447),(483,1085491219147604110),(485,15089702383366206349318),(486,299616249814161661050187145245),(487,1558296054712582170),(488,1558295504352788506),(493,175929981108279),(500,1585333595798102089),(501,1121528813870399654),(502,131957100552306),(503,53330340937759),(504,15201202598604197003289),(505,409871001766641678),(506,12322888959833657655327),(507,6510313560),(508,56628540162062),(509,5301854230),(512,193520556802136),(513,3800479667736824397834),(514,14351814606019314769930),(515,50031738830877),(519,194620672491619),(520,194621209395299),(521,134152902312092),(522,129208120270962),(523,15705358563),(524,15436898419),(525,15705333875),(528,1058472916428152946),(531,14351832620417824284678),(532,124258908258418),(535,463919145969901590),(542,416),(547,197919140266056),(548,197920146923592),(555,100059249369111),(556,846816880043695580120248672326),(557,15052993577442286829597),(558,247605841542210358298969980934),(559,1117025214578606248),(560,136903291977842),(567,1010265461218782103424949542941),(568,1080990368231252039),(569,1085496717511106767),(571,8486322015906839584791),(573,24428519500),(576,20106906160968600185674331473817387039),(581,1116994974383554617),(582,1080983769818849307),(583,1053966021890269298),(584,517946396431958042),(585,1121528814138654798),(586,27649343544),(587,1085497268139319441),(590,2080555022),(591,1117025214511390835),(592,517963990832963606),(594,109412029908191688335450154),(599,134705409843314),(600,96723216163139477241561184),(601,981886983817388059),(602,927843788288942102),(603,134155586912370),(604,134155586650226),(605,134154512908402),(606,1017933926604693618),(607,270248416054075421),(611,6937391256114866212516770131591240),(612,846853145309220564801958363154),(613,16712114290),(614,136905641074802),(615,9187564043223428407410),(616,16443416690),(617,16443154546),(618,9150296712870456139806),(621,132506654998697),(623,1121528814138679501),(624,111830102944390724457275474),(627,1693419988130267224),(628,1693419988130267192),(630,120410818691186),(632,30790016974870),(640,136905372819570),(644,16712040562),(645,1116992773615460380),(646,3579064711049407315990),(647,15839436914),(648,127243907139973097386860582),(649,16175161405),(651,1035941727305842822),(654,213311967100962),(655,9187564043225643262066),(658,224856839192610),(659,1117021357562339383),(660,3449143),(661,3481903),(662,3514655),(663,3547451),(664,9187564043226247241842),(666,413),(668,1121528812863414441),(669,75264635367613154807398598),(670,16711876789),(672,132506923581613),(673,3514653),(674,3383583),(677,1121523864255914168),(678,886401339703400408729478545442),(679,3547423),(680,1040445326866129038),(681,123705662578718),(682,132506722246863),(683,3187015),(685,30831297992210755663183878),(687,10402127886),(688,2973999),(689,927827844632526872),(690,3547439),(691,4206308038458818846738),(694,132506923581626),(695,3383607),(696,129207314407563),(697,6510313552),(698,1504245711217672223),(700,3547447),(701,986400482003206258),(702,32989308665882),(703,8634112177563386011744),(704,16174096465),(705,120410818969754),(706,3689623566208439959580),(711,3547457),(712,66528238829624),(713,986372986695770134),(714,3219805),(715,420),(718,3318091),(722,129207784661197),(724,3481935),(725,3514703),(727,8892384605701536342214),(729,48384350765078),(731,916146359274931756155043266610),(734,428),(735,3449175),(737,3514711),(738,48384350666774),(739,120410818732179),(740,113652751966364216383438932),(741,71032878418059848691335303),(742,3514715),(745,1035926881885814886),(746,32438948806682),(748,1085482420772519966),(749,3514721),(750,131951194357894),(752,1116972981198831736),(753,1085494517682217105),(755,136349642858551),(757,3481959),(763,1445714861195280443),(764,134152633868434),(765,132506252378316),(766,3481963),(767,1585333595798208599),(768,1085481323139833991),(770,124259109585010),(773,1053922586415644778),(774,120410818887794),(775,1117021362931564587),(777,1035942277397676171),(778,10552519508142810456086),(779,472934040799182882),(781,132505044361416),(783,8265123232005696979002),(785,1288077325875011610),(788,3449191),(789,2080587798),(791,32989308600346),(792,86446461225662594499076155),(793,3039553),(794,1062978720179503218),(795,8634062631376522936435),(797,124807254859944),(798,819742001720664094),(803,98968060395688),(808,134155653832872),(815,120410751975539),(819,810742502202212376),(824,9187564036628237844594),(831,129207314784371),(838,927827290380279867),(839,1053966022360031346),(846,136355281313907),(849,175925820325917),(861,136355616759923),(864,819735405792378934),(866,837749804301860922),(867,3209985700644520189978),(869,927840490828922958),(871,1067469673812541582),(874,1008886590141939808),(876,16376537293),(880,1747451634826797090),(881,124259378307186),(882,1414162721943052317),(884,1058472920589443186),(888,8265123192968470724630),(895,175925820301337),(906,120407060537458),(915,6510280784),(924,1121520564580032626),(926,981884780364947479),(927,12013895848),(929,1116994972370288697),(930,8043708259925788049435),(932,517972787932479526),(933,67707889516604968001536096),(939,63779392733266),(950,136904365719666),(954,136905036890226),(957,124256962101362),(961,136904768422002),(962,10552519497145680912398),(964,1121520564110164082),(965,1116992773749678110),(966,71032472508611135775236211),(967,1288079525166702614),(968,708176663915671796788658708502),(969,2941215),(970,3449209),(972,8264979067335235330075),(973,8338874179505261527154),(974,2892063),(975,124257364779122),(976,58827899101234),(977,1058472918307479666),(978,16175161545),(979,66527433523256),(980,1013396787307986972),(981,1121520564311597170),(982,1017933374499733618),(984,136355549462585),(985,1121525515335155826),(986,120410416455795),(987,1058466323251191922),(988,53332421509149),(989,977397681265098894),(990,1080983767806124125),(991,3959881757),(993,123155973906528),(994,1288079525166702606),(995,1396182408629731366),(996,8892375601801084911815),(997,3579064711049407315982),(998,132506923630800),(999,120409073803378),(1000,1008919576832638991),(1001,1747463182584586274),(1002,2892097),(1003,131955220013071),(1004,131955221053455),(1005,3579078226249758760989),(1006,3416379),(1007,12147990642),(1008,12618036865563303231567),(1009,120410416455834),(1010,1040450824827379878),(1011,8707921659766699933834),(1012,491576),(1014,102258272624663),(1015,2914837795464362057750),(1017,3247018808625449877526),(1019,1121528813870096557),(1020,846820507706706249576388157522),(1022,1116979579207491614),(1023,1117015865104736310),(1025,1117015865104793657),(1027,16711876722),(1028,128108541304966),(1029,131956831862823),(1030,3579082731498989117471),(1031,132505379938449),(1032,206716307021912),(1033,436899197472727065),(1034,3416411),(1035,16174940269),(1038,1121528813467664568),(1039,136903694557298),(1040,136904768684146),(1041,819734302857355290),(1042,1085481323139809415),(1043,16174940365),(1044,15201202598604196995097),(1045,8892371088853662244999),(1046,58827899101210),(1047,1058472919582482546),(1048,123709689143386),(1049,1035930179346415677),(1050,66526963794000),(1051,8633787858466026315806),(1052,321),(1053,8892389113149185663090),(1054,8043618185727237677083),(1055,1121515066552057970),(1056,16175014089),(1057,15772237997),(1059,131956496015384),(1060,3449203),(1061,132505379938511),(1063,517964540790104090),(1065,136905372819687),(1066,1099007517198532722),(1067,3416435),(1068,1612345298024710199),(1069,1058466322848465038),(1070,129207784038539),(1071,16175161532),(1072,9150670538033914617971),(1073,132506923581610),(1077,16376537323),(1079,1482931),(1080,1666395091361349714),(1081,1414189110893436978),(1082,120410617634963),(1083,1933493),(1084,11585073225236054728730),(1085,1630362445917274171),(1086,1121495274805854322),(1087,9150296712869919252510),(1088,3416427),(1091,136350113439864),(1093,1017933924591100018),(1094,50031738740758),(1095,132506252411087),(1096,16711852220),(1098,120410483581067),(1099,120410617405587),(1100,14564335804),(1101,136904298930380),(1102,11807033183451094679607),(1104,14698496147),(1105,1121525511442636914),(1106,8634112156672665083962),(1109,8634112154473641828406),(1112,132506252378321),(1113,1504253408134668358),(1116,120411087519859),(1118,100954161410918086504693774),(1119,119310837670022),(1120,1585320401255915597),(1122,136905573990569),(1124,1058466323519627468),(1125,432),(1126,981883686357368946),(1127,1999021),(1128,1053962723422486732),(1130,136904365981810),(1133,1121528812595118194),(1134,136905372786896),(1135,7018293135022669957784852675117087),(1136,3579060201952221806617),(1137,7674777888648898789520),(1138,129207784562893),(1139,15101206735),(1141,1085494518957400233),(1142,1288077327485624345),(1143,1441288232415395900),(1144,1116994972370542650),(1145,15101263953),(1146,1630433370859987042),(1147,1288077325875011598),(1148,123705595396120),(1149,114363102478471),(1152,1035942277397692616),(1153,1058473471284396146),(1155,1121523315976634537),(1156,1058472920589369458),(1157,1121523315976364201),(1159,66526963753040),(1160,1040455772629557383),(1161,1121530463808970968),(1163,58827831918618),(1165,1058472370229600461),(1168,12765561280205473407007),(1169,891425031574011810672575840326),(1170,11437373169657520209951),(1171,4026982425),(1173,66526963761232),(1177,132505379930312),(1178,134156526633164),(1180,104576326557677776622018591),(1181,517946396499173398),(1183,1035951616198672408),(1184,132504574460085),(1185,517973337956999210),(1186,9150593986729276547159),(1187,1121528813870391501),(1188,896339319089276680710371368990),(1189,517972786523103285),(1191,1121528812997837007),(1193,517972784979566618),(1194,53332421574685),(1199,1121528264315732168),(1200,14698496027),(1201,14697455643),(1206,59928484413474),(1213,1044962120432017577),(1220,1085496717980950733),(1222,198468560125986),(1225,127008761258150),(1226,15839223963),(1233,14698102859),(1238,1044962122311057576),(1241,12618090908207934595091),(1244,1121523315976560841),(1245,1044962122311344334),(1246,136903761952921),(1250,136904768413877),(1252,15772115117),(1253,16711639221),(1258,15772000413),(1260,1121523315305275561),(1265,16376488141),(1266,1630362445917470779),(1267,9187523510829668040857),(1275,157235464626198),(1276,195170025242658),(1278,1288079526509109279),(1279,1035947225267167434),(1283,13355924648406880313355),(1284,1058470170803519626),(1286,136905641001160),(1288,136905037021384),(1290,16712081633),(1291,132506923475155),(1292,1058470171206344843),(1301,132506923507916),(1304,9150666051479267909830),(1305,1121523315305160857),(1306,1414162721406165018),(1307,16376496189),(1309,1121530463137489065),(1310,936862535436583047),(1312,837756402579759239),(1313,1085487371528036553),(1316,16711647413),(1317,136905372532924),(1319,136905036890293),(1323,1121528812930728141),(1328,75264524637605818181296335),(1334,16174915729),(1335,819754099772031030),(1338,119861331779730),(1340,262466865186225991416331493382),(1343,113260302041103),(1350,936862535235281031),(1352,1062978719843827884),(1355,1040455772025569414),(1356,1085490669526048864),(1362,11437499272096421175334),(1363,445884951620042758),(1366,120410080534685),(1367,16174653597),(1368,1035951071812124711),(1370,7600896314770914394139),(1371,1080966175754780699),(1374,837768498281513018),(1375,810742502202261534),(1376,1040455772562309254),(1382,16175161576),(1387,129207314391179),(1388,1008923428546789520),(1392,1085494518957547689),(1394,136905372827879),(1397,8080619762471717273746),(1398,1639509283148939306),(1401,132506252411092),(1402,896300930898080210301864984610),(1403,1117024664621293736),(1404,136354475475033),(1409,1058472916629209118),(1411,927841589400092687),(1414,1121528814205788361),(1417,129207314800794),(1420,13208386729564038815799),(1422,1116991675178483832),(1426,124806650757288),(1427,98967590600871),(1428,1288061931101593614),(1431,75263934283211826116313222),(1432,8523413688831578546310),(1433,8486430102296889712670),(1437,1121521114201645228),(1439,1053941280395296874),(1442,132505379864764),(1445,9187564043226314096808),(1447,8265123242997524987979),(1449,1053944579600334891),(1451,1008905284121591904),(1454,837756402310529047),(1455,100065758928919),(1456,1630414672786972714),(1457,1630433370859986986),(1458,1117019163639873575),(1459,132506722099345),(1462,11437373169657520111647),(1471,1117027412326547608),(1472,123155839656032),(1475,1040445877024596103),(1479,1058466322915647623),(1482,1121530463808970936),(1484,132506990682257),(1487,8120893496),(1491,15827824379233628250182),(1494,132506923622569),(1498,13283268087715086483494),(1499,767614100285683726121861111835),(1501,132507057684680),(1502,1121531013564604623),(1503,61479228978963046655695383447306911778),(1506,1085497268072161425),(1507,12765664862997775466522),(1509,1085462078800461854),(1510,1121528812259319953),(1511,103915124400186),(1513,136903694655641),(1515,16107970713),(1516,1058470171474780360),(1517,262471398731836522570574807046),(1518,136351656837177),(1521,1080983767805583387),(1528,1121528813870317752),(1530,118477903405421912725274630),(1533,1085481323140030609),(1535,102262702350425),(1538,1117005969499996217),(1539,9150404814659709632569),(1540,1121530463137374361),(1542,131953476337832),(1543,111829881506892948957519927),(1550,131957100331051),(1551,927843788423381007),(1555,708163969013848120577982390350),(1558,1058472371437559947),(1569,136355549806681),(1570,1117015865373171770),(1579,1080966172868272179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19aa0f3c13914fd 0x7d638286a711da 0x3b215fc1390c85 0x1b603682831366) (w 0x281a076cab70549 0xe411642a58582 0x7c4315422b8456 0x1b1c0c041f18afa)) (q (w 0x8b624687130366 0xd9c2d880550629 0xf741ef82af04e6 0xfe169803e84e7) (w 0x10543cd42c1971e 0xc56592819685ab 0x2ca093c1271285 0xa0c0a540b383fa))) (q (q (w 0x7f612a89408297 0xc4417f82e30ae5 0x992171c5bd0b56 0x6e60dc820f03aa) (w 0xaba0d8c1b11069 0xec19d420f86ce 0xc961d38bf48633 0x101413383a106c1)) (q (w 0xd362de852d0092 0x26b21efc4230a39 0x20b43af43e5882a 0x11d62418508886f) (w 0x38c34c812b0d6d 0x36e0c2822f01b6 0xd320c2cb670ef1 0x14d42eb888d1182)))) (q (q (q (w 0x128e068859288ff 0x135e39385810f4d 0x13661af85f3088d 0x1272137c26f0589) (w 0xec19842c58156 0x1a43a844e38072 0xc8424e44e58da2 0x13ae18784988643)) (q (w 0xe3a277c415020d 0x1e5429485bf03be 0x13e630b84e683bf 0xf061e08481174d) (w 0x362240c18b06cd 0xa6400c803305ce 0x18ac24e83f70b86 0x1bc43a685bd0b8a))) (q (q (w 0x36625086d10e9e 0x1c9c39886c902ed 0xcc00c832107ee 0x170c1c7862b093a) (w 0x170c39783910b7a 0x1d7200cc5bd085e 0x5de00c87330642 0xa642638557055d)) (q (w 0xfdc39385c3017e 0xc3c46e44a18b7a 0x5dc59985c4898f 0x13f6161836682ef) (w 0x15408e803b0295 0x22cc18987e1010a 0x2ac2a785bf0b52 0x165c1a483f70e4e))))) (q (q (q (q (w 0x10be141842f1196 0x47228ac7990e99 0x14b41708bc714f2 0x1f2a28cc5bd0b9a) (w 0x2b411b451b81a2 0x148607a85dc846f 0x310c3b9876b085d 0x148e2cb8629028e)) (q (w 0xebc05280ab0675 0x14ce250821f05c2 0x16f429985cd0585 0x1afc21786ee8587) (w 0x14fe05686f7015a 0xabc05280ab09f9 0x1df43738347101a 0x31144a287910d7a))) (q (q (w 0x13f60c083990736 0x151e36f83c10ea9 0x17ba2a4c53f02ed 0x14fc3b9455786ce) (w 0x5040d2453f82ee 0x2456045598286 0x1f6311807c8013 0x73e05681cf0ddd)) (q (w 0x1dba2c0c4751379 0xbe41e745879022 0x84c35142f98ae6 0x95c5d68b1c8ae7) (w 0x3da12bc85f04aa 0x135c24e83a100b6 0x122c38b83e9069a 0x20f4460870d0d86)))) (q (q (q (w 0x176c28a80e701c2 0x162e2de852d0092 0x166655788771649 0x1c5c37583e90699) (w 0x16f42ed88c10e1a 0x99c2028268869b 0x1243b787010efa 0x1da2134c5bd0a5a)) (q (w 0x166e301841d0636 0xfca03ec07d0301 0xaf40e881d7003a 0x12243888abd0656) (w 0x12641a784db08f2 0xd8a195c70d05ee 0xc3c19543f38742 0x145407087170362))) (q (q (w 0xbdc15d86150f8a 0x17c2de85ab0a5a 0x91c0ca816a8363 0x14742ae84470986) (w 0xd9c1d385f506c6 0x15d200dc01b0676 0x167419682c9003a 0x2c60d282290162)) (q (w 0x38c06f801b070a 0xfa417182bb0c2a 0x1d3c3a687090eb2 0x159402f85590362) (w 0x215c29685ab0bb6 0x109421e85bd1196 0xd34385419585ee 0xaf404d83668593)))))) (q (q (q (q (q (w 0x12437b86fb06c2 0x166a1a6c5bd0a5a 0xfa41a6847f080a 0x230417c826907ba) (w 0x18ac024817f0bb6 0x16f4296811d00b6 0x9a61748b4482ff 0x1cf404642f9848a)) (q (w 0x21a1a6c6f30416 0x6044a281870752 0x10f43ee834d03da 0xbdc21284ef0ea6) (w 0x1d64384874f0da2 0x6560ca81b10e9a 0xcaa0d8c13b0c95 0xfec070864b066a))) (q (q (w 0x27f40ca805f0576 0x1e12195c5bd0a5a 0x16f4296805f1062 0x6020cac1950656) (w 0x1b24398832b8a66 0xd8e382836d00a6 0x29fc1b18b990e5d 0x45c382874506da)) (q (w 0x2f3a1b1c47d084a 0x1a2442f864b0bc6 0x1c343618717079a 0x9c45ed43a98e16) (w 0xd1c42780a5178e 0x215c02980590302 0x10f4446836d0b9a 0x118c1d480e70b7a)))) (q (q (q (w 0xc8c51584088753 0x6541b183a90d76 0x6b40d4815086c7 0xdb42978231036e) (w 0x1b2438287351196 0xf02118c1950e62 0x1c5c3858181188a 0xc221d4c70d0d86)) (q (w 0xad429983cd9532 0xbd41a38bc704e2 0x215c02880530302 0x109421e836d102a) (w 0x8c40ca83a901ce 0x6c433544c386c6 0x14ce38b853507e2 0x1445e382b5078d))) (q (q (w 0x60421e836d102a 0x10241ca853301ce 0xd8c11884c30646 0x1cec06086ee8463) (w 0x2a40c5845c86c7 0x1bbc446836d0922 0x1b2438287450e6a 0x16620c5c1170e62)) (q (w 0xc8c1a743c7975a 0x2abc3ef8b248987 0x6ec0d4856a8b37 0x20b405281d50377) (w 0x604446836d122e 0x1d1438286c903da 0x8c42778735022e 0x1fb4046459d832a))))) (q (q (q (q (w 0x1c142ce86ef180a 0x113c4bd459d832a 0x2abc3ef8abc8b47 0x16a624388768b4f) (w 0x19ac09d85a703dd 0x192c19385e31052 0x8c40c087170a6a 0x10542b641ef8b3a)) (q (w 0x1a4c124882c8b5b 0x16c6073880d0ebe 0x20b419881d5154d 0x16ee34c8187122e) (w 0x16ec1f08249086d 0x1640528309056a 0x22342d8805100a6 0x10de0c080e706da))) (q (q (w 0xad42dd819f080d 0xdb402880530612 0x1fcc05280ab01ce 0x39c21b8409072a) (w 0x16b42d7827d0302 0x101e118859d03de 0x7f455784db1199 0x16b42d7828b080e)) (q (w 0x196a203c2310b3a 0x13442818245105a 0x39c20383271096 0x8c42ce85ad03de) (w 0x75403981ba83df 0x45c1304231911a 0xd3c1938652880f 0x5840288384886f)))) (q (q (q (w 0xf9a2cec4410616 0x15740d385950dca 0xd4c0b0816b0406 0xf9e0f682050422) (w 0x9f41c6834109ae 0x25405280ab0b3a 0xfdc48780d905ce 0x19cc09d874d09fa)) (q (w 0x170c2e683271052 0x15942a7852f0ca6 0x1d4c29a88cb0b7a 0x45c0c084370836) (w 0x1c243a786d1084a 0x6540f7872d0eb2 0x2ac1b483e68b2b 0xe441c68095014a))) (q (q (w 0xb9c2d78b9f04fa 0x1d344a283f7121e 0xc9c41486730276 0x14d429786530b86) (w 0x6043a988cb0b7a 0x1b4421285950b5a 0x1cb43ac87090e9e 0x656203819503de)) (q (w 0x7be23e85990ad9 0x1cdc2cac0e70575 0x16c615d872e8b33 0x166638985990ea9) (w 0xe9413345bb832a 0x243c0c0426788fe 0x16fe0ca871288ff 0x10941b680530655))))))) (q (q (q (q (q (q (w 0x1dac195c0e705ee 0x16ec0ca87610dbe 0x6543aa45c18b7e 0x79407645c18b82) (w 0x17042e8c1170b9f 0x1ec411645c1832a 0x1fb4446422d8dfa 0x99e133888c8bbf)) (q (w 0x1c022f4c2bb0e6d 0x4ec34045ed8fda 0x2541bc867c8be3 0x143447088550082) (w 0x9f437484d11206 0x5bc0be81811886 0xc54187830d0d9e 0x286442e882f0c6a))) (q (q (w 0x1e8c48885dd05ae 0x1063b08083082a 0x245c41682310001 0x1b7c24680410ef2) (w 0x6540f684250e26 0x6542e885bb0b82 0x1c02000c1950eaa 0x4d45ee40418bbe)) (q (w 0x60462180fa82fb 0x42e081950ec2 0xe2a07dc5bf01ce 0x1a1c4468249014a) (w 0x84437b86bf0772 0x1a1a0cac0e70416 0xc561dc82318f7e 0x1040c081950bbe)))) (q (q (q (w 0x10600085bf01f6 0x104384834d0eb1 0x6c05840018002 0x16f42d580e301be) (w 0x232c2b28559093a 0x195c1f482e30576 0x29fc32a864f0cc2 0x10f42eb88570c96)) (q (w 0xf0c21281170a6a 0xf5a020c00108c6 0x1e9413d886b06ee 0x1c1415d80d10d76) (w 0x344197811c8163 0x14141bb824507ae 0x11f45e2827b10d6 0x2c4465854f0d76))) (q (q (w 0x1c4c020c0010082 0x54426287568163 0xf2c19685e5081e 0x2b5c19e85dd0026) (w 0x38c06f8ab707ae 0x45c231842501a2 0xaec07a876b0dbe 0x1e0405880410002)) (q (w 0x10602087370082 0x104058c1c10001 0x1f4a07dc71301eb 0x161c2ac8087084e) (w 0x232c05586250aca 0x17c19082bb0a6a 0x10940c080878736 0x3d407d8781032b))))) (q (q (q (q (w 0x3ec07a876081f7 0x3d4058873681eb 0x11cc24c40418082 0x10400080b188fa) (w 0x144187851a81eb 0xc8607a878081f7 0xf645c780fb0f19 0xe6c00882d30a42)) (q (w 0x10407a83210302 0x3d607a87610002 0x88207dc0ad03bd 0x106000804101ea) (w 0xf5207ac9610575 0x2d720efc65f142e 0x1c1408b83fb0362 0x23ca197c0410643))) (q (q (w 0xf5c2fd82ff06ea 0xaec2de80d10b56 0xcd432742ff80be 0xcd424f8408866b) (w 0x19fc0ef82b505fe 0x1a6a0efc0410002 0x35c04f865d01e2 0x77c0c082bb07f6)) (q (w 0x3c60ef8737065e 0x702010c0ad0041 0x29020e0c00101e2 0x15ec19c8b310272) (w 0x102404482ad15ee 0x70420a85a51212 0x3c408b80010082 0xd5421082d48383)))) (q (q (q (w 0xab404441df89da 0x1694484827b0812 0x77e0ef8089882a 0x402080f10382) (w 0x3c447382c081e3 0x1d5a020c0010082 0xc4553836707be 0x80c13881730292)) (q (w 0x212404a80a50156 0x12d40e881dd10de 0xddc0c084130b2e 0x18dc19e800106ae) (w 0x10400086bb11a2 0x3e0fe800e8063 0x2abc00782770c6d 0x106c475841b0d76))) (q (q (w 0x3e00080410062 0x1c0434f81b30dc9 0xbec59440318e2e 0xe34602848b0a16) (w 0x604487839b173e 0xc435d88d1067a 0x14d42c480010962 0x14bc2de85c30a5a)) (q (w 0x3c6020800f1196 0x301c26d8135066d 0x140c12287e906de 0x18dc13b837703fa) (w 0x3c435d8aaf11a2 0x3c60208001001e 0x1dac3bc801b0709 0x156417180e301be)))))) (q (q (q (q (q (w 0x17c15d83fb07d2 0x175c4658565084a 0x1c4c3b087370a6a 0x6e07880410f02) (w 0x3c640180ad1275 0x11a406884790175 0x22841ab82b507ae 0xc9c2ce828b04f6)) (q (w 0x1ed430786610177 0x232c2b2877d0e2e 0x4420d89110bc2 0x104000843d1102) (w 0x38c00b845c82e7 0x60411b862311ee 0x16f42cb852d0a52 0x1b9c38b81730e02))) (q (q (w 0xb140eb41738ede 0x25b40a884690352 0x22845cf82b50422 0xa8426c41c180de) (w 0x7040c041dd89ce 0x1b141fb872705ce 0x1b0c3858711188a 0x106c48880110e1a)) (q (w 0x6a4162836683fb 0x98c0a8851d01b6 0x1b6c305806f0cb6 0x106c48888cb0a5e) (w 0xad417e406f8422 0xcf41a083d507ce 0x17141c680950156 0x1bc2ce827d1366)))) (q (q (q (w 0x106c1e18425173e 0x232c29785650022 0x10f444085bd0b86 0x8442ad835280df) (w 0xc3c173806e812b 0xe6c48785ff0b0e 0x7f429a86250bae 0x6040b9843d1102)) (q (w 0x1be00080410036 0x1ed40c380bb0ca9 0x4448886d50aca 0x106c0fe806f0ebe) (w 0x10f444088cb0002 0x1be020801b02e6 0x16443d384c500d5 0x1c2c622848b0e4e))) (q (q (w 0x11a205dc4250d86 0x1b0445082b512da 0x8445a98649170e 0x17fc1738011173e) (w 0x243c18785350bae 0xe6c07d86fb0d7e 0x1bd206dc5970302 0x2ec0c080db01e2)) (q (w 0x5cc21e888100de 0x1be00d80410002 0x400889110a41 0x10420d801b00de) (w 0xe6414483928177 0xf5c2c9859f067a 0x23dc00b80d10796 0x1c0405682370c46))))) (q (q (q (q (w 0x170c29686e70eca 0x5e2cb85290b7a 0x165c1cd80fb0df9 0x200c0d9892481b7) (w 0x1c4c00b80db0dea 0x6042cb85290176 0xbdc000842500de 0x129448b40178036)) (q (w 0xf5c1ea80d1056a 0xe3400dc33d030e 0x268c235406f84fa 0x10f406888810c1e) (w 0x1cec3be840b0576 0x1a7a05dc0010082 0x6fc06b8b1d155e 0x5c05d88eb0576))) (q (q (w 0x2ee3c0873b0e2e 0x11ac02885610709 0x10fc15a830b02c2 0xa2c226807f063e) (w 0x11e4219849680ff 0x220419389e5060e 0xcc421e8661056a 0x1df438b840b0c1e)) (q (w 0x24442f040db8082 0x1e02078c0111116 0x405d80f101b6 0x7c435140bb802e) (w 0x14d42c480d70492 0x3ee05683fa81b7 0x1cec05d87010302 0x7f606d870083e3)))) (q (q (q (w 0x16e41cc82890991 0x37c1e585930b3e 0x2b4311801301a2 0x170c38a81810bc2) (w 0x7f434f85bd0a5a 0x1c040f882f70022 0x1b9c38b87650176 0x400b83c3084a)) (q (w 0xc4c1f180f68177 0xb8c06980d50156 0xaec1fd890f07ee 0x1a240c08c4500be) (w 0x1c14361870d0176 0x1f242d141f18e16 0x7c40ba85a7089e 0x1c4c0208001002e))) (q (q (w 0x7f6346882c83e3 0x21a13bc735156a 0x10408b8277084a 0x2ec0ca81f084ef) (w 0x1b2c18784da832b 0x1f7c557819504b2 0x2ec0f8818104ee 0xbc32a4195802e)) (q (w 0x2abc0488b570cea 0x35c349802f8fbe 0x6040ca872f0576 0x6560f880bb002e) (w 0x10940c080870e6d 0x1d840ca81f10176 0x185c3d34087832a 0x7c6054811e832b)))))))) (q (q (q (q (q (q (q (w 0x602043c087080d 0x102c25c40218042 0x1b145c3864a84b3 0x1b0c38680110382) (w 0xfdc440830f05ce 0x6041cd843d121e 0x10d40c241c18e22 0x222c0e280b50406)) (q (w 0x19ec32d8b870c16 0x128c31540b58022 0x156408c8916830b 0x81405a8095028a) (w 0x7b42128091173e 0x2ac05288cb0aca 0xc3c2c38185016b 0xe6c29a890f0c4a))) (q (q (w 0x40c080410382 0x61c06b8a348383 0x232c297802f0d26 0x1c2c020875f0302) (w 0x5c05d80870382 0x25403587a6802f 0x1b7c04a83ef048e 0x2ac2c387130ef2)) (q (w 0x14d40c28625014a 0x10940c0839b121e 0x2ec0f680010082 0x5e00b8761002e) (w 0xbe622848b173d 0x140c24484d3180d 0x5c20340878a0a 0xa2c18f8108802f)))) (q (q (q (w 0x2ee1cd8184812b 0x45c08f81e70969 0x1cda084c5bd0a5a 0xc3c084838704f2) (w 0x42600b83950812 0x47c1fd821714fd 0x109c28e41c1822e 0x9de08e8559042f)) (q (w 0x46402f813b0189 0x704055827714fe 0x4242c38b9f0422 0x189408b81810122) (w 0x15942de852d0a6a 0x3c38987811196 0x23b42f8400f802e 0x29fa084c73b0cc2))) (q (q (w 0xc8403d82770276 0x2e7c0e082110156 0x15942c3810907e2 0x16f446586250a5a) (w 0xe540c081170a6a 0x1040ba88b115e6 0x3e000800f002e 0x24403dc8470cb9)) (q (w 0x3c0c080170f02 0x24443d867a801f 0x10f40b985331102 0xecc1ca83230302) (w 0x10445c82b50f6a 0x3c447869d08f2 0x442908001002e 0x10420d89110002))))) (q (q (q (q (w 0x18342fd4109801e 0x4f45c3814f038a 0x4406782cb0766 0x20ac0a741738646) (w 0x440b987150b36 0x4dc09d802c82e7 0x161c4148667016a 0xc8c0c085350c4a)) (q (w 0x6fc47580f1072a 0x222c48886c502aa 0x5c020868f02e6 0x3c0088109022e) (w 0x238c3f2402d8002 0x4dc09c83bf0516 0x12bc2af808a816b 0x8040ff80510292))) (q (q (w 0x1f942a88b871462 0x134c09e80930516 0xb2c49a83b304f6 0x1a3c1f680b5019e) (w 0x4400b8041091e 0x4084800f022e 0x608b8261005a 0x33c09e82cb0765)) (q (w 0x237c385400f8022 0x7f200bc7090e0a 0x2d3c5e3402d8576 0xccc34c40418e9a) (w 0x22e3a9875f0db6 0x26c00983670c05 0xaf402480470636 0x1c4437588a51182)))) (q (q (q (w 0x1b0c38287170e16 0x14b429a85d70e12 0x27f439a40938b7a 0x2d62de852d0ea6) (w 0x45c0bb878f1289 0x83a067c5bd0a5a 0xd1c029829904e2 0x16f42e1836d017e)) (q (w 0x1c9c1fb85971092 0x1d44217872c817f 0x45c27e80bf0da2 0xbd42de85cd0a5a) (w 0x29405585971092 0x33e0008181019e 0x2d406785150081 0x41c0c085bd0b9a))) (q (q (w 0x220404980010832 0x420c8107087a 0x24e12484be8083 0x405ac4190ad9) (w 0x1416e80f4819f 0x1c5c38586eb008e 0x2ad401640f18e0a 0x1472016c1170e6a)) (q (w 0xd9c3b7877d1296 0x15d4002801d008e 0x37c1ec82b505ba 0xfec15d80d101c6) (w 0x212413885bd0b56 0x21c44a140f58b2e 0x1cd43998187081a 0xcf42cb884901ea)))))) (q (q (q (q (q (w 0x59c13b40f591a2 0x1d743e8894b070a 0xcf407a875f0eb6 0x16f4296811711a2) (w 0x33c07888cb0aca 0x3d600080410d76 0x11e44a182290715 0x130428184ff048a)) (q (w 0x12b425381b7035a 0x1bec45588d1067a 0x3d437c86f70d7e 0x33c2cb884901e2) (w 0x10600080410d76 0x1c5c078c8390181 0xc5a084c04101eb 0x60c084886b0982))) (q (q (w 0x420c8863020e 0x1a5413341098082 0x36c34681430d22 0x12c401888790922) (w 0x16240f684b3002e 0x14bc2de85cd0a6a 0x161427840179196 0x1c5c24582c907b6)) (q (w 0x1c2438686c30e0a 0x42c29a858903da 0x39c0bf4017802e 0x1cb2018c5bd0b9a) (w 0x17c014413d8316 0x7b401887510ea6 0x7b400b813d0c62 0x10f444085bd0a5a)))) (q (q (q (w 0x32200bc001022e 0x544292835f08b6 0x75425440298496 0xe84014824d098a) (w 0x22941ed83e9173e 0x1c1438b870b0916 0x16240f6870d0d86 0x165c42485350bae)) (q (w 0x149c20687768053 0x140c12287e907b6 0xcf425684ab0982 0x212429a858911a2) (w 0x1aec01481b30b2e 0x40208109002e 0x240441382de802f 0x1432583270c02))) (q (q (w 0x1262014c717008e 0xc9c300890111ea 0x1c4438b80470c96 0x229421e8881005e) (w 0x5c00087170e16 0x26c0904031819e 0xdb400a833108ca 0x13f43934041911a)) (q (w 0x10415a8309061e 0x14429685cd1102 0x16f4206843d05c2 0x1ddc3be80e706da) (w 0x408b876f0eb2 0xc24187847e8193 0x14412861b05be 0x18c3e286528213))))) (q (q (q (q (w 0x16f4296810900a2 0x5c00080c9008e 0x102090c031019e 0x4f6232892105da) (w 0x220409e82b50799 0xdb421e85cd00a2 0x15fc3a6875f0b7a 0x10ac1e284e0827b)) (q (w 0xc3c13e88351256 0x10415a8309061a 0xb8431488491102 0x9440288597087a) (w 0x1bcc41e86fb1156 0x4f406481210df2 0x33c00b8001022e 0x8406440418062))) (q (q (w 0xc402080cf002e 0x14544a9875e8043 0xc406780410042 0x1df430783308043) (w 0x9f413789228083 0xc0c18685ef0b42 0x294028803706ce 0x2584315811d0156)) (q (w 0xf0c17b82b50302 0x16f429686e70ede 0x103402085970c52 0x10600087770efa) (w 0x19ec19e813515d5 0x9f41cd8829071a 0xc9c031830b0302 0x1bec02380070cb6)))) (q (q (q (w 0x16f42e18535022e 0x147424084688193 0x84405580a512da 0xb9c2c38b9f030a) (w 0x604487839b0bfe 0x14d431285d705fa 0x11c36041218192 0x243c18788fb1142)) (q (w 0x4409082b50302 0x82c49281808243 0x14a444081210366 0x1040008597087a) (w 0x5c06780310042 0x10606880f8802f 0xcc4172860708f5 0x2940c389e50352))) (q (q (w 0x2204369875f0302 0x14b408e862b087a 0x212444080410b7a 0x15fc3af8597087a) (w 0x33c0188021002e 0xea438440178002 0xc600b85988043 0x540c080a50a31)) (q (w 0x1d643c880e706da 0x16f429681170dce 0xe6c2a340f985ee 0x165c424818105ea) (w 0x109c3a7851c8243 0x48407c413d81ce 0x118c00b80310ec2 0x148c0c040318042))))))) (q (q (q (q (q (q (w 0x3e600b80010e6e 0x3e2090c30f0581 0x4018841903f6 0xa8c08c814a8063) (w 0xf5c1ec833d056a 0x1d8207cc28301a2 0x1d52018c0170062 0x3640528021017e)) (q (w 0x4c0c082f509fa 0x16f42e6852d01de 0xc408b85971092 0x5c1168001002e) (w 0x25b2010c0170ec2 0xb941ea833d1296 0x10341988467056a 0x1b7c3b98779183a))) (q (q (w 0x4389843d1102 0x5e01080170062 0x8615d84270225 0x6b4018c40306a5) (w 0x20b43d080e301be 0x2fe3be86e70ede 0x24c34f81390cc1 0x36620c88630306)) (q (w 0x18841b5822515d9 0x212412385250c12 0x1dbc05f80ef8b2e 0x1ddc3be840d0dce) (w 0x1fa205fc71701b2 0x2fa06cc40d01de 0x400b843d1102 0x5401b832c817f)))) (q (q (q (w 0x894315811d0662 0x18841b581b7044e 0x14b4123852502a2 0xde2cb88490b7a) (w 0x60205fc0bf0f01 0x250a0a4c11703ea 0x110c23c80fd033a 0x192c0a48555063a)) (q (w 0x1c442de852d0362 0x406780170e1e 0x10340c38af48293 0x1a5c342869502ab) (w 0x195c0aa41738d32 0x4e432d86590c8a 0x5c124824702e6 0x421e8881019e))) (q (q (w 0xa6c04941558292 0x16f4296817302ef 0x23e20b9c7e90422 0x84c0b9817f8272) (w 0x22040a481550fd2 0x2fc00b8001087a 0x52638980cf819e 0xe8a0aac2130cf9)) (q (w 0x14b40bb417383ca 0x4dc34d41778b7a 0x5cc3f4815502ee 0x52400b80cf017e) (w 0x2fe09d8640802f 0x15f403981ad0715 0xb6c3f340cf8c56 0x526536885f063a))))) (q (q (q (q (w 0x1bac02380050c96 0x14d42c4847d0182 0x20ea0aac717091a 0x2af424681738652) (w 0x55438587df13aa 0x14dc05941558966 0xe9c19d861507ea 0x14b40f680470026)) (q (w 0xaf42c585bd0b56 0x1c5c361870d0e0a 0x1c2407080e50e1e 0xba059c3fd0002) (w 0x438b80b30052 0x55424683fd0e22 0x2e7a014c001002e 0x1c5c09b874311e2))) (q (q (w 0x12cc014870b0167 0x140a486528053 0x11f4060883d008e 0x402070c5350b12) (w 0x61c02f8277048e 0x15940f680470026 0xe84171836081cb 0x2345cf8119080a)) (q (w 0xfa4072883d0416 0x232c3a786d101c6 0x16f429685350bae 0x39607380e10ea6) (w 0x11c08480630ca5 0x2a409e40638eb2 0x82c1ed808d048e 0x14d42c480e70da2)))) (q (q (q (w 0x3940318744811b 0x23441e811701c2 0x39c3aa80e70eb2 0x18c418851480c7) (w 0x4259802901ce 0x9f45464029802e 0x6041fa838d0e0a 0xf5c1ec833d056a)) (q (w 0x2ffc393830f0c96 0x170c2d5870f008e 0x1c5c1fe802f0b7a 0x3c382402f8002) (w 0xe5433587e10276 0xd540c08af30122 0x1c2c05983d7067a 0x1c5c00b8117005e))) (q (q (w 0x42de85c30e1e 0x2fec499400f8e26 0x198439d880f005f 0x16f42d5877707ea) (w 0x1e043ef8aaf163a 0xad41eb83550302 0x35c06889610d3e 0xcf41c7818080c7)) (q (w 0x84413b83d70232 0x4c5ff8b9f0b0e 0x14d431280d1008e 0x15942de85c30a5a) (w 0x1afc10b40139196 0x161c05680ab0422 0x6041cd8593173e 0x14d431280d10026)))))) (q (q (q (q (q (w 0x23649f875c8027 0x24634980bf0cc5 0x2d5c425802f0ca9 0x1f7c557817f0e5e) (w 0x16f42d583f50122 0xa041ec82b5011a 0xf5c19e83550302 0x34400b80010026)) (q (w 0x18c2de85c301ae 0x5c01480d1001e 0x84413b40138002 0xa641ae83710b22) (w 0x2ac1eb833d071a 0x161c2c982e70232 0x6041cd890f0bfe 0x18942eb80d70786))) (q (q (w 0x16f42e1852d0a6a 0x3c03188cb0aca 0x400b802901a2 0x23606b8090805f) (w 0xa04046817f0ec1 0x3441eb833d0302 0x18c01785bd0b86 0x5c01480d1001e)) (q (w 0x1c2a009c0130002 0x172409d8445055e 0x18741a8838316ba 0xc1b383690b6a) (w 0xad404d83cf07a2 0x14c32583270612 0x1b0c3868117183e 0x1442e685350c4a)))) (q (q (q (w 0x16f4296811d002a 0x1c24389870f0c56 0x400980170e2e 0xccc09a869e8053) (w 0x1984340813b0eca 0x1dbc0c0862b013e 0xa400987590dce 0x91c0398030805f)) (q (w 0x474416891700a6 0x1ccc39a87310d92 0x16f431582bb0a5a 0x8fc0c782728063) (w 0x31409d872f101a 0x1cc4364811d0c9e 0x2ac05287330e5a 0xaec2eb852d0c52))) (q (q (w 0x14d42de85970c56 0xc4083840b0302 0x14e275823e8063 0x1d7433c813b0cb1) (w 0x24cc154839e80c7 0x1954191850f0f9a 0x11f4029831d08fa 0x2460848046811b)) (q (w 0x4dc0c380930c81 0x24e32a865b0c7e 0xb7c00288090935 0xc9c2d788270612) (w 0x14404680910126 0x175c296809f023a 0x60429a85bd0c56 0xcfa002c1170062))))) (q (q (q (q (w 0x1bd43ff82e107d2 0x1bbc09d828300aa 0x208c23b86f70d7e 0x60439e81db0c46) (w 0x170c29a85d7022e 0x16f4296811d002a 0x400b80050c56 0x184c14b82728063)) (q (w 0x209c16f85ff047e 0x4ec18486f5069e 0x1bdc35f8649064e 0x1cf40ed8623014a) (w 0x14400a80310302 0x18ac2eb852d023a 0x45c00285350b7a 0x17a4002c0170002))) (q (q (w 0xc60098029005e 0x69c2368a370af9 0xcf426884bb096e 0x9f4146838d04f6) (w 0xc3c48d88fb0616 0x175c0c0839b047e 0x11c2de85c30a6a 0x69c48b8778811b)) (q (w 0x1c04684170f5a 0x14b408e8051008e 0xbc00280310b7a 0x4c00080170052) (w 0x1d845eb837c8063 0x16f42968181022e 0x2461238566811b 0xbc00280310119)))) (q (q (q (w 0x1bf2018c0130052 0x14046c1810c46 0x14b40098029005e 0x24ca002c0310b7a) (w 0x1b14014c4d1147a 0x105c1e9888b096e 0x4419380b10612 0x14408b8c1f0c96)) (q (w 0x16f42968713023a 0x140098001001e 0x8440a8400f802e 0x6a43978bff173e) (w 0x60406280a50276 0x1cc4364811d14fe 0x18ac15d852d0e76 0x762017c1170b7a))) (q (q (w 0x6a448b882d0ad6 0x2ce373877d0063 0x161c48b80911059 0x14d43128bff0192) (w 0x16f4296811d0166 0x2c40c0862b014a 0xa40a6409183da 0x1b52014c429096e)) (q (w 0x24cc1ca828d111e 0xa419e8355071a 0x24c193830b04fa 0x27c08e80510122) (w 0x16f4315852d0b86 0x2c420b888b0302 0x472014c02f0022 0xa42de852d0fb2))))))))) (q (q (q (q (q (q (q (q (w 0x310c1c6402f822e 0x9f43db833d0b96 0xb4c42d851707aa 0x60402885bd0b86) (w 0x1b7c01887788123 0x604052802f0122 0x16f4315852d023a 0x400781ed0052)) (q (w 0x160028013002e 0x3da007c7ed0dd5 0x1fe402a83e906d2 0xa62ff8117180a) (w 0x91417c8bfb010d 0xb9c10880290716 0x1ffc48785ff173e 0x1afc324813b0dea))) (q (q (w 0x76c31180a50dee 0x542e185d70302 0x45c2de852d023a 0x18ac29a800f0bda) (w 0x400b80050026 0x142de852d011a 0x48411f40018026 0x3e4b0811a800b)) (q (w 0x2009c2bd0295 0x106c032401790a6 0x5e00080170053 0x2b6427f82ab1775) (w 0x112c265882111ba 0x2017c001002e 0x1c45f403191ba 0x118429d82150bf2)))) (q (q (q (w 0xdd422584f5119e 0xc440784cd0a3e 0xbe0008017005e 0x20344fe83ff0941) (w 0x1d542de852d0e26 0x165c42482f5084a 0x27f43a640318302 0x14b4018870b0e5e)) (q (w 0x1462018c02f0b7a 0x9c439687450586 0x1c9c1c383830602 0x212417a85ab022e) (w 0x185405280ab0b2e 0x1d840c085bd0a5a 0xc60178031084a 0x21f442a82190739))) (q (q (w 0x201c0cc87df14ea 0x20c0c0880d0f7a 0x1d5438980e70996 0x177c38940658ec2) (w 0x194041c6fd0eaa 0x23602d81f080cb 0x4017803100c9 0xd9c1438574805f)) (q (w 0x2304024831b0c06 0x175c29685ab1102 0x16f415e843d0136 0x1c1445287110a6a) (w 0x33a018c6c30e1e 0x10f4206888101de 0x1cc436487350093 0x19600084dd0e66))))) (q (q (q (q (w 0x41c01880e70576 0x105c08840918832 0x244265880710d6 0x25b2048c001005e) (w 0x21cc4f281ad05c6 0x3bc465852f00be 0x13740838753081a 0x1cb43a786d10e12)) (q (w 0x10f444087510832 0x24e048802f0002 0x19cc10d86d90685 0x132c0c084e5013e) (w 0xbc04880930e5a 0x165438940918002 0x44440340938e6e 0x1d5404880928137))) (q (q (w 0x14542d840918122 0x106408340918122 0x9c415b86ee8127 0x2f1c29f8397014a) (w 0x60417a8347015a 0x22341b680e7002a 0x212404987130eaa 0x45c2de85970b9a)) (q (w 0x200ac091005e 0x1bf200ac0150a02 0x540414093815a 0xc438440158122) (w 0x14b4073807c8063 0x1f601885bd0b9a 0x12b40c0834b02d1 0x6cc20682a50b6e)))) (q (q (q (w 0x1b4439686f30ea6 0x14a4018807d0ea2 0x10f444085971092 0xc600a8091005e) (w 0x5401884170135 0x1a4a00ac02f0002 0x1bd43a580db1702 0x45c04880150e16)) (q (w 0x66451d816c802b 0xa2017c4cf0996 0x3b2014c44b159a 0x23b432e867d026a) (w 0x6042de852d022e 0xc600b8737002e 0x65c1678909100d 0x1f620a890b0f56))) (q (q (w 0x86c1ac80cb0405 0x5d40cc83bb0e7e 0x201c2658a3b00fa 0x9d449a40838002) (w 0x403e84cb0106 0x540188001005e 0x2ac18c83ae8063 0x1c40c0842f07ea)) (q (w 0x307c15d83fb05c6 0x16ac361870d022e 0xe1203ec70f0b7a 0xad40a5877102d6) (w 0x51c1d3855d07b2 0x34407180df0156 0xaec1fd86290aca 0x15b40c085971196)))))) (q (q (q (q (q (w 0x1f420c81ed00be 0x20e1d7842e80fb 0x1f6018807d0029 0x2ac1e5876b0105) (w 0x14b4171849d023a 0xc4402240918b7a 0x1dac01a80830216 0x170c14189b3022e)) (q (w 0x16c02a833b0b7a 0x170c14189b30122 0x18a40a387730b7a 0x1f438981810b2e) (w 0xd601880150786 0x47404f85631569 0x16f42968117093a 0x46400c40458c9e))) (q (q (w 0x10c2b6839500ca 0x1c1439984190002 0xd439b8181008a 0x258c45e40198062) (w 0x16f42d5852d023a 0x52c4b182ba806b 0x1e2410c878280b7 0x70c46d825508aa)) (q (w 0x1404281841702ea 0x17c0c080350996 0x5400c80310002 0xedc10c8104806b) (w 0x2354557867110fa 0x10c20b802d0f56 0x6400087050a02 0x1cdc0188035002a)))) (q (q (q (w 0xa43b04019806a 0x102014c0190002 0x15b415d875f0afe 0x165c42484190e16) (w 0x220400a87610e5e 0xa600c8029087a 0xaea016c02f0ec1 0x1d74397818101f2)) (q (w 0x400a8029005a 0xc4423740198032 0x154036833b010a 0x2341cc89b30546) (w 0xa0c05688f70c46 0x1c3c38286eb0a92 0x175c08b870d0d86 0x16f42e1852d0a6a))) (q (q (w 0x10c1ca85488053 0x82016c1170e66 0xfec17189e50156 0x15b458386fb1156) (w 0xa4016814701f6 0x22042cb86290302 0x6400b8419087a 0x1cda00bc001022e)) (q (w 0x640c086fd01f6 0x642034017802e 0x1db41ad80268043 0x1a40e7841711aa) (w 0x1be437786bf0302 0x5c459340278786 0x3e3ce800e8053 0x12016c16104d5))))) (q (q (q (q (w 0xf92002c2d3001e 0x3e20a844d15c2 0x1cc0ea81bb0239 0x245c416862b0a5a) (w 0x74c0de40318b7a 0x59402c81f903ee 0xcb40c640338066 0x2a408c83f90072)) (q (w 0xcc08f40358146 0xce2a785790236 0x16f42ed85ff0301 0x1db40e588d48073) (w 0x16603c86bc80ab 0x13da032c3470171 0x22034c451141a 0x303c20a4009964a))) (q (q (w 0x9f4016406d8816 0x1e600086b8805b 0x1e400080f10d79 0x1974095827e80fb) (w 0x1f63c0807d0416 0x110c566408381e2 0x2d942cb8629085a 0x7b404180858eee)) (q (w 0x23603e856d0816 0x982048c1330c81 0x2ce0cd80a583da 0x2e6211841d0951) (w 0x132c4f1889b100d 0x31603981f6817f 0x32617b88e50925 0x8e17b80230925)))) (q (q (q (w 0x23428080b50165 0x1f54029408d8166 0x176c02940b58182 0x1a7c5df86a28197) (w 0x1624212846304ae 0x165c42480b90a6a 0x3d407886e70366 0x1c5a03ec07d011a)) (q (w 0x91c0ca40838106 0x82c3f486df1886 0x310c0ab890e819f 0x7b402680cf0ec2) (w 0x10542b684250416 0x20e041808d00fa 0x1f420a856d0f01 0x77a041c083011a))) (q (q (w 0x23404180250442 0x2f4a03ec07d03da 0x1a427d4083937a 0x15c43f34069937a) (w 0x33e24182cf0a0a 0x20c12289270cf9 0x114413d8c0d1122 0x241a06bc1ed135a)) (q (w 0x35a06dc4531376 0x1f40fd80db00ba 0x82433e40d7811a 0x20c38981b3024a) (w 0x35c0f6804d164a 0x36e03e80a5019e 0x13d44de82050249 0x6cc25484c1118a))))))) (q (q (q (q (q (q (w 0x7b42cb88490e26 0x386046807d08a6 0x1304279815309e9 0x6cc50884a908a2) (w 0x36c389815d090a 0x102c2cb80e11092 0x7b4067804d01ae 0x29603e808d014a)) (q (w 0x1d54041834500c9 0x152a032c1ed181a 0x114c21d843902f2 0x20c62b80648107) (w 0x23403e8a910906 0x29402e81ed009a 0x1c4c036875480cb 0x294032808d009a))) (q (q (w 0x214c2cb884903da 0x22032c08d00fa 0x14f4593819705a6 0x169402e889b0106) (w 0xb6c18284088013 0x3459381970882 0x3644d80830a7a 0x2400684831521)) (q (w 0x21dc241889a8013 0x8740b6400d8a7a 0x1b64de8bf11466 0x7b404687b300f9) (w 0xb3413d406580ca 0x1dca005c00b016e 0x5940af407d858e 0x257a041c1b30f42)))) (q (q (q (w 0x78c524408d8f6a 0x227202ac76d00aa 0xb403040a5825e 0x118419e85b2805b) (w 0x2e7c1cd804c80c3 0x1af4067c1ed016f 0x40f686b10f16 0x1a8c3d4864281af)) (q (w 0x1e2c29a858901ae 0x35e00081ed0d4e 0x35c3e1820b019d 0x36e1cd8b9e819f) (w 0x162406780b701e5 0x2de10581ed0a6a 0x221c34f82490149 0x1d9438b80d70cc2))) (q (q (w 0x29605b85350b12 0x96205bc29304d1 0x11e43d089e5034e 0x33e28184ff048a) (w 0x386052823901ad 0x384351812d0121 0x14d42c4820b01ae 0xeb406b4091814a)) (q (w 0x932048c091014a 0x263422440a58356 0x1fa405281f281af 0x1532052c8cb0af2) (w 0xbbc3f480a50496 0x1c3436184dd114a 0x165c424862902ca 0x386032870f0122))))) (q (q (q (q (w 0x1940f6841700aa 0x1a41bd40e58122 0x2b945a5848702f2 0x1c9a034c44b0876) (w 0x20841ca80e7898e 0x39422580690836 0x2cc03281ed0e16 0x4ac06340e58122)) (q (w 0x1a5c12381a104ee 0x1fa40b281630cb2 0x16240ac8aa50d46 0x15e42a785650a6a) (w 0x21240d980b91196 0x24407280b30b2e 0x59411b804c81e7 0x3d6465857903da))) (q (q (w 0x58c36b8aa701dd 0x1e8406f80e3176e 0x3d43b88187122e 0x232c2bc856509ba) (w 0x6cc05c843d1102 0x8aa06fc5971092 0x2bc053836704c6 0x7e436d86e1009a)) (q (w 0x15e40f681650106 0x6cc05c88cb0a5e 0x20ca041c5971092 0x1dc433c87a10252) (w 0x82406f80c70106 0x1940d980f3040e 0x24405980e502b2 0x1940f6841700aa)))) (q (q (q (w 0x33c3af40a78122 0x132c410839501ce 0x29c22580690836 0x7b4072843d1102) (w 0x29e04880b300ca 0x1184153837511b5 0x24945b681a702c2 0x112c3c182051042)) (q (w 0x292a057c1ed009a 0x2cc3f48245022a 0x1e8205cc091014e 0x20c3b8893f0492) (w 0x3840d980b90412 0x105c02a80a700ca 0x196048806503da 0x251c44d806d05a1))) (q (q (w 0x7b405380650896 0x19604880b302b2 0x15e4106802d00ad 0xb62de85c31196) (w 0x15e20d89b90119 0x19437582850629 0x20e26f849280db 0x1bf2048cb290cc5)) (q (w 0x97c03c40a780ca 0x415f4079814e 0x15cc2a986648167 0x1a9c35e80b30d06) (w 0x2ce00085350b12 0x604487830f069d 0x1e405986b10d7a 0x205c23440b98002)))))) (q (q (q (q (q (w 0x243c18788fb056a 0x11c21e88810302 0x1af403c80b30d62 0x1adc0c380650d4a) (w 0x11e00086a70172 0x19403cc12b0c91 0x1ee408784008173 0x92435183e101ba)) (q (w 0x16242de85db0a86 0x4bc33440dd8a6a 0x1a1c124857311de 0x19438086eb0172) (w 0x97c02385350b12 0xf1c3414047808e 0x2c421b83470fb6 0x2ffc0c0856d08fa))) (q (q (w 0x1a9c58186b90d62 0x37e00080470d7a 0x37c00084c30d71 0x167403786ae81bf) (w 0x109417b841b0942 0x15942de85c30d66 0x1adc21e88811196 0x84403584e680df)) (q (w 0x1bc06780db0982 0x14d431286a1084a 0x24ac187843d1102 0x1a9c06f81810d6e) (w 0x435e804717fe 0x1ac05986b080d7 0x1be12f806b8002 0x18cc47740b3814e)))) (q (q (q (w 0x13042f18245094e 0x21ac0f7885f0816 0xd1c1f086870ada 0x60405886f30762) (w 0x1afc231842505ee 0x194380804717fe 0x19437a80470b5a 0x7aa059c06f0166)) (q (w 0x1b042e388a116c6 0x128403386f30022 0x1c9c0c08881061e 0x1bdc21282f7087a) (w 0x1c040238bff00d6 0xd6c44b40df80ca 0x772070c0110d82 0x1bcc1ee80cf0982))) (q (q (w 0xc3c173806701c2 0x10f439386251102 0x1bac21280390a6a 0x1c045ff806b0dee) (w 0x1bec02380df00ca 0x2cc03286f516a6 0x1b4035403980de 0xe6035825f0072)) (q (w 0xad435c89390ea9 0x30b421e8a09102a 0x1c4c20c81fb0302 0x19e23689fe808f) (w 0xc3c01f85090136 0x228c41f83950e4e 0x11c00f876101da 0x1ae01c826102b6))))) (q (q (q (q (w 0x1d84036c32b0ea9 0x1c4c36f876b0d72 0xe4130801f007e 0x5343d6406f80d6) (w 0x1eac005819705ae 0x1054110890b1372 0x98400f806b00de 0xe405f800b8072)) (q (w 0x2cbc1014047808e 0x2cec606816f13b2 0x73416b88430012 0x7c00682d90bba) (w 0x2c01c804704c2 0x98400f803e8013 0x24012400d8072 0x260058047001a))) (q (q (w 0x98401c801f0a41 0xdc117400b8022 0x30743bc807d091a 0x10f43ee86df0ed6) (w 0x1c4c004803909ba 0x1482005c6b90016 0xe400f800d8022 0x307424685d4808f)) (q (w 0x1c4c20b876d034e 0x241308039008e 0xe2005c6b90016 0x1dac036404780ae) (w 0x1b7c3898761008e 0xc4006848c808f 0x1b7c02387130ef2 0x2c01c801f00ca)))) (q (q (q (w 0x201a004c2610012 0xd6c230400b94ea 0x53425c400d838a 0x7c008800d029e) (w 0x2435c400d8996 0x7e20680368013 0x324004c5cf0011 0x612018c0390832)) (q (w 0x295c4de818116ba 0x293c55e4037872a 0xf45578bcf090e 0x192c5e680370c3e) (w 0xc43858727061e 0xe4004804f072a 0x27c0c2403785ee 0x295c4de81810cf6))) (q (q (w 0xe543af8727061e 0x27c1478678808f 0x6044ff8185056a 0x1c9c1878a57137a) (w 0xe4004804f072a 0x7c317405785ee 0x1b4c3ae857f0082 0x11c0c380570eb6)) (q (w 0x137421e888110ae 0xe4004804f0062 0x2cfa00fc03705ee 0x2f34557803d0b52) (w 0x1da432d808b064e 0xbdc027801f006e 0x10601880390012 0x1c9c1878a570079)))))))) (q (q (q (q (q (w 0xe4004804f072a 0x1454024403d85ee 0xf43ad86d30eba 0xe401884dd0082) (w 0x20a00fc01f006e 0x2ef4283403785ee 0x2c9c24488dd0fee 0xdc20d83eb1216)) (q (w 0x7c020c44b138a 0x7e00482610072 0x11e01c80230011 0x11c20b86e311b5) (w 0xbdc027800d1486 0x36004803904c2 0xbc1304047803e 0x7c01c8009008e))) (q (q (w 0xc6018800c803f 0xf458687b51421 0xe4004894308f2 0x1adc0c386b50d62) (w 0x3400f86a70062 0x7c020802e803f 0x7e00482610072 0x10417b8a610345)) (q (w 0xbc191894e805f 0xe41308009003e 0xc8c01c88dd001a 0x29a004c009003e) (w 0x22006c00904be 0x8c01c400984be 0x99423c85f6803f 0x2e54102850905f2)))) (q (q (q (w 0x154205841700fe 0xbdc02180e90996 0x1bec5a986eb0072 0x24006801f00ca) (w 0x19401086a48013 0x2400c400d8012 0x1bf412f86b9001a 0x97c2e7400d80ca)) (q (w 0x242006c00d014e 0x135a00fc8ed00be 0x1af409c86b109aa 0x400681350ffa) (w 0x1ac2011c0010c86 0xc441f9402f8276 0xfa422d883507ee 0x190c292813b0d62))) (q (q (w 0x16f43f485db0422 0x92435986a10d7a 0x2400086ab0d4e 0x1a0c12487e90ffa) (w 0x600086a70046 0x9a011c52508b5 0x6400a86f5002e 0xe0200ac00900ca)) (q (w 0x86c40e401780ca 0x400a83b5002e 0x540004017801a 0x309c0f38044802b) (w 0x662de852d0012 0x14b400f88ed035d 0x14b40fa80190b7a 0x5400480170b7a))))) (q (w 0x74c4b640158302 0x11ac07782b90f42 0x20dc4a4818701b2 0x1374006856d0d6e) (w 0x1aac35986a10d4e 0x2421e88810d6a 0x5e00a80010832 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522142),(1,1805962143481282566),(2,581898014790249665552722419734),(4,1695930),(5,1121516168143847538),(6,1966266),(7,8892389116447519326322),(8,14698537099),(9,3948067152569081389070),(10,126456320737311),(11,126456320737395),(13,13356429060913209434171),(16,123159128260639),(17,30226724577590380274663453),(18,1058472921126355058),(20,1040430481513177223),(21,132506923581645),(22,8522940745993075220505),(23,711652863495634974),(25,130870426294835065087320086),(26,262474420308425724203454652439),(27,136905372819663),(31,129207314800774),(33,136905372663886),(37,1121515066619011186),(38,1491030),(39,1121528812863610958),(41,12987593325152213672023),(44,1116979579207475230),(45,8080137822880460431374),(46,15772434605),(48,9187280252119097729046),(49,126450683084824),(50,1523767),(51,71637525817834145519894735),(52,1121528813870399670),(60,100066229723190),(61,16107970584),(62,1080992568865349731),(64,109412029908202684592807978),(66,74962293205222905319719010),(67,74962292993527333614665785),(68,71032915311551844737204338),(70,75264487762128769931346035),(71,9150287688078612226075),(73,1080963971965771799),(74,8892371093803075444918),(75,544983388365463574),(76,9187564045975429062872),(77,136904366047346),(80,1080990366620385302),(82,284756434321202373324727140380),(87,93700938584176979836592159),(88,132506923524303),(90,72846488553396638080229431),(91,1085494516406952050),(92,102266796499101),(93,8080218893171848110102),(94,132506990575761),(95,136904970084466),(96,1441284387681280055),(98,11437233557519047376915),(99,1121528809910419486),(101,15828391912503484620887),(102,1116992773749702686),(103,1630437213177995323),(107,4427691510631579942946),(109,66526963753016),(110,3689785713937504026653),(115,1121528813869342808),(116,119309226369078),(117,513458190168809503),(120,132506922721335),(126,517972787999858726),(127,8671010166567827783815),(129,1515580),(131,1085496717980942542),(134,14295728309),(137,26039132236),(141,157232243359766),(142,157232243359758),(143,157232243326990),(145,132505849405495),(147,284758551601791832739608313890),(159,11437499269896189689875),(165,463918595677175822),(168,222108060123170),(172,16174653495),(182,9187564043223227007144),(185,1085496717913432178),(189,136355549462559),(190,1116992773683355705),(192,1523798),(194,986336702744485910),(200,1058470170803527819),(201,14943150779228225789974),(204,16711524466),(212,1823976542863245327),(220,96725355237781912846278674),(227,842271545871089778),(228,8671010155020405497970),(235,3948053620326769246214),(237,100066162573335),(240,109411734719740916720287778),(271,2332729673507765141262236760924182),(280,819740898048278582),(299,9150670557278253588600),(306,21475328056),(310,11437526317885521584153),(329,132506654941329),(330,126458401448070),(335,55011954648206590394097694),(344,136351656902716),(345,16711647346),(349,5301854234),(360,75264524646616315769307288),(369,53331616178190),(372,14295728242),(373,819742553087410230),(375,61484056204830836266097729245289046050),(376,1117025214511390872),(377,1121525514999611506),(398,132506990534801),(402,212942008510136900825406062598),(406,1823976541990764550),(408,58830449360938),(418,1080963976328306711),(420,424),(423,16175161552),(431,1824012830304206920),(433,96723216239727610552565838),(435,1751918947952836614),(439,136351656902713),(441,34458075482583139919085586),(447,3247018815222519611406),(452,9187564043226381131891),(454,1540279456911474758),(456,1540279456911376406),(469,16174768301),(476,123707273224246),(478,136354476007576),(480,2454456318477612327352823665934367),(493,175929981108279),(500,1585333595798102089),(507,6510313560),(508,56628540162062),(509,5301854230),(513,3800479667736824397834),(514,14351814606019314769930),(520,194621209395299),(522,129208120270962),(523,15705358563),(524,15436898419),(525,15705333875),(542,416),(547,197919140266056),(555,100059249369111),(556,846816880043695580120248672326),(559,1117025214578606248),(560,136903291977842),(568,1080990368231252039),(570,136904969920626),(583,1053966021890269298),(586,27649343544),(590,2080555022),(605,134154512908402),(606,1017933926604693618),(613,16712114290),(621,132506654998697),(625,58830448975883),(628,1693419988130267192),(631,8892389116448660373618),(632,30790016974870),(636,930967483828753349902627930146),(640,136905372819570),(644,16712040562),(645,1116992773615460380),(647,15839436914),(648,127243907139973097386860582),(649,16175161405),(654,213311967100962),(660,3449143),(661,3481903),(662,3514655),(664,9187564043226247241842),(666,413),(668,1121528812863414441),(672,132506923581613),(674,3383583),(683,1625818158386462726),(690,3547439),(694,132506923581626),(695,3383607),(700,3547447),(701,986400482003206258),(704,1121525514395394162),(705,120410818969754),(711,3547457),(715,420),(727,8892384605701536342214),(734,428),(737,3514711),(745,1035926881885814886),(748,1085482420772519966),(749,3514721),(753,1085494517682217105),(755,136349642858551),(757,3481959),(765,132506252378316),(766,3481963),(767,1585333595798208599),(768,1085481323139833991),(770,124259109585010),(774,120410818887794),(788,3449191),(789,2080587798),(795,8634062631376522936435),(797,124807254859944),(798,819742001720664094),(803,98968060395688),(808,134155653832872),(824,9187564036628237844594),(849,175925820325917),(861,136355616759923),(864,819735405792378934),(869,927840490828922958),(895,175925820301337),(915,6510280784),(924,1121520564580032626),(932,517972787932479526),(950,136904365719666),(954,136905036890226),(957,124256962101362),(964,1121520564110164082),(965,1116992773749678110),(969,2941215),(975,124257364779122),(978,16175161545),(985,1121525515335155826),(989,977397681265098894),(995,1396182408629731366),(999,120409073803378),(1003,131955220013071),(1004,131955221053455),(1007,12147990642),(1009,120410416455834),(1012,491576),(1015,2914837795464362057750),(1019,1121528813870096557),(1023,1117015865104736310),(1027,16711876722),(1029,131956831862823),(1033,436899197472727065),(1039,136903694557298),(1040,136904768684146),(1043,16174940365),(1044,15201202598604196995097),(1051,8633787858466026315806),(1055,1121515066552057970),(1056,16175014089),(1060,3449203),(1061,132505379938511),(1067,3416435),(1068,1612345298024710199),(1071,16175161532),(1072,9150670538033914617971),(1073,132506923581610),(1082,120410617634963),(1087,9150296712869919252510),(1088,3416427),(1095,132506252411087),(1098,120410483581067),(1100,14564335804),(1101,136904298930380),(1109,8634112154473641828406),(1112,132506252378321),(1124,1058466323519627468),(1125,432),(1130,136904365981810),(1134,136905372786896),(1147,1288077325875011598),(1159,66526963753040),(1161,1121530463808970968),(1177,132505379930312),(1178,134156526633164),(1185,517973337956999210),(1187,1121528813870391501),(1194,53332421574685),(1206,59928484413474),(1220,1085496717980950733),(1225,127008761258150),(1226,15839223963),(1244,1121523315976560841),(1250,136904768413877),(1252,15772115117),(1253,16711639221),(1266,1630362445917470779),(1267,9187523510829668040857),(1275,157235464626198),(1276,195170025242658),(1288,136905037021384),(1290,16712081633),(1305,1121523315305160857),(1313,1085487371528036553),(1335,819754099772031030),(1355,1040455772025569414),(1363,445884951620042758),(1366,120410080534685),(1368,1035951071812124711),(1375,810742502202261534),(1394,136905372827879),(1404,136354475475033),(1409,1058472916629209118),(1411,927841589400092687),(1417,129207314800794),(1420,13208386729564038815799),(1428,1288061931101593614),(1439,1053941280395296874),(1449,1053944579600334891),(1455,100065758928919),(1456,1630414672786972714),(1458,1117019163639873575),(1459,132506722099345),(1462,11437373169657520111647),(1471,1117027412326547608),(1475,1040445877024596103),(1482,1121530463808970936),(1487,8120893496),(1494,132506923622569),(1498,13283268087715086483494),(1499,767614100285683726121861111835),(1509,1085462078800461854),(1510,1121528812259319953),(1516,1058470171474780360),(1521,1080983767805583387),(1528,1121528813870317752),(1533,1085481323140030609),(1540,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3400cc199018d 0x5600a80170002 0x125200bc0090041 0x2ca45f88545040a) (w 0x2c1c34380e90492 0x2403286eb0772 0x12240b6401f801a 0x251c44d85390132)) (q (w 0x5c00f844b138a 0x7e0008015001a 0x7c29888b111b9 0x3400a8001002e) (w 0x31c2ec88dc802f 0x5c0008015001a 0x23743fb88988003 0x5622580c71042))) (q (q (w 0x1a8c00bc21112d9 0xad43798aad0d0e 0x2794235808105ca 0x15b445586fb16a6) (w 0x14d41a485890bfa 0x1afc37786f90e02 0x106400680650dd6 0x7e000825f0012)) (q (w 0x12a43ff81ad09f1 0x11f420584ff0982 0x189400f84250ada 0x176c1f485971092) (w 0x2437785350b7a 0x1c0437586bf0dea 0x54200fc00d00ca 0x84431b836506be)))) (q (q (q (w 0x243c2ff80db05ce 0x176c1f486bb0302 0x1bd400486ef0b7a 0x19438086bf0dee) (w 0x412f801f001a 0x37403c8686803f 0x1afc37b86f50de6 0x7c00080650dd6)) (q (w 0x8c200fc00104be 0x19437583b906de 0x400f813104be 0x860948000803f) (w 0x22ac37d8b5303c1 0x8433486ff0ada 0x14d41a485890bfa 0x3435f86eb0832))) (q (q (w 0xe240b6402180ca 0x7a42258a3313ce 0x1940748bf11226 0x8422582d1001a) (w 0x194074800d003e 0x129a010c00104be 0x15b445586fb0036 0x37437984f70982)) (q (w 0x1bdc35f8419001a 0x21241a485fd01d2 0x9243f482050b2e 0x7c37580210d0e) (w 0x19432482eb00ca 0x6e000825f0002 0x1a1c124810317e1 0x3403286eb01d2))))) (q (q (q (q (w 0x7c010801b04be 0x2e4000401b8002 0xfdc1088022803f 0x1c9c18982490fd2) (w 0x1bbc37b86bf0ffe 0x1a1c38086f50012 0x2603286eb003e 0x92400081310561)) (q (w 0x1bac00483b90d0e 0x97c000400980ca 0x6c28080098012 0x132c067400d801a) (w 0x3437d83490bfa 0x194375801b0012 0x88c000c00104be 0x3612780008013))) (q (q (w 0x200dc1c70001 0x90c000401f8476 0x8e12980008043 0x2013c25b0001) (w 0x904000403184ba 0xf611980008073 0x2020c2350001 0x27240004045847a)) (q (w 0x1264e58000808f 0x202ac9950001 0x21d40004057897a 0x1ae39c800080cb) (w 0x2036c79f0001 0x644000406f8f9e 0x1fe31d800080f3 0x2040c6510001)))) (q (q (q (w 0x2407540018756 0x22e00481b88107 0xdca01ac0090069 0x2401940918012) (w 0x2600480a48067 0x1cc03a88ab0959 0x7c15940738146 0x1bcc3ff8954803f)) (q (w 0xe6c1e040758d0e 0x7e00f876c8133 0x47204fc17b0d71 0x8201ac49d006a) (w 0x81c0a84021834e 0x1340568b6d0326 0xd43ec8b130eaa 0x16f42cb852d0a52))) (q (q (w 0x1bf435c876b0dbe 0x296231880b0ee6 0x1cc054824b03ad 0xbbc00480a10fd2) (w 0x1d2442b85eb024e 0x1f43bc843d0692 0x1bf43b9880b014a 0x137436f876b0d72)) (q (w 0x81c0f94009813e 0x104282407d8356 0x2420c886308fa 0x131422384e88083) (w 0x101455383a50bde 0x11a4031803b173e 0x11e4039809d08ce 0x674282849d023a)))))) (q (q (q (q (q (w 0xf6c3b882450342 0x2d940b281630416 0x16242de852d0282 0xd242fe85350c4a) (w 0x6a201dc5971092 0x1da40a887c7036a 0x1b22031c6db0efa 0x107c15a8127061a)) (q (w 0x1d2407e833104fa 0x14402f8063081a 0x165c294807d07f2 0x3f420f81d680c7) (w 0x127401a80730152 0x1f442485bd0a5a 0x67c0a185970a52 0x692031c063006b))) (q (q (w 0x54405481d70352 0x82c3e381f7036a 0x1b5c3b387770ee2 0x14ac01d807d00c6) (w 0xee2cb85290692 0x1414122801704c9 0x250c198847905ca 0x12a200bc5350b12)) (q (w 0xc9426285690116 0x7414181d70006 0x2d9c24e86ef00e6 0x212429a8589033e) (w 0x62435f86490b2e 0x10b422184310df6 0x17ac45586f7033a 0x1bec00b86f90692)))) (q (q (q (w 0x1afc37c88ab0e02 0x60c01040038076 0x59400b81f3048a 0x1adc31e80cd106e) (w 0x1a8435a86a50d7a 0x1042cb85290006 0x1e9450840178012 0x1cd2010c02b08fa)) (q (w 0xae32d8b3f179a 0x11e4364831d0c89 0x1d244a1841f024e 0xfe402f802b1632) (w 0x17ac0b2803502ca 0x115c1fd402b8692 0x174c32c8bcd0e66 0x44a015c1590056))) (q (q (w 0xcc40b382e506ce 0xd2429581a51286 0x2ed41438556806b 0x138c01a819d0e92) (w 0xaec1fd805f00e2 0x3a445586fb0086 0x137401586bf0df2 0x2f2a015c3490bd6)) (q (w 0x8401586a502b2 0x2420c801709ba 0x86051813e802f 0x19e406a81350d2d) (w 0x127408e809d080a 0xae36b85bd0a5a 0xac0d080210351 0x1ad40a8851d0cb2))))) (q (q (q (q (w 0x5c0e886d70ece 0x75a010c5970a52 0x7dc09381b5003a 0x2f2c3c587490f8e) (w 0x18c35086b30d6e 0x57401081650092 0x14a4004801703a2 0x10c2004c0410b2e)) (q (w 0x138c1968403003a 0x14b424e811d00e6 0x21241a485eb0b7a 0x49c21840218b2e) (w 0x54401081a1033e 0x1be435288ab0df6 0x17ac00486bf0dee 0x5c0e880410692))) (q (q (w 0x11f402285048013 0x18aa00bc41910c6 0xae068802188ae 0x3045e540358012) (w 0x14d42c486b90a82 0x1bf201ac419006a 0x5e01a8009002e 0xcb201ac1270e91)) (q (w 0x1f1c0fb81b5003a 0x1f40a880d70416 0xd40c488cb0af2 0x165c3148b19053a) (w 0x1acc35b81650e92 0x2401586b50d42 0x13c001401d802e 0xaec37780e90dfa)))) (q (q (q (w 0x1a9400b800901a2 0x4e43b04003803a 0x1d54004cbe3043e 0x19740bd89b9011a) (w 0x17c20d8425009a 0xc01081190dbe 0x1dbc0a840178fae 0x6840fb807d0416)) (q (w 0x1a446585790352 0x179a00ec1190836 0x34c278850b02fa 0x1a408c801d00ee) (w 0x5045db401d8836 0x8400e8143028a 0x5c46585790aca 0x115c24e40178006))) (q (q (w 0x1ae400bc017003b 0x113c4308abe8057 0xd620d81610876 0x1ab40ed80db005d) (w 0x190c20d80690f16 0xc00b81591796 0xd40fb402f8056 0x1e2c4658579005e)) (q (w 0x1a414980cd048a 0x5c0ac86430836 0xf6200bc02b0006 0x1bcc0eb896d16c2) (w 0xb8c06d80990422 0x2d7c055813b0dea 0x1afc324849d009a 0x34086402b8dee))))))) (q (q (q (q (q (q (w 0x12242438a6f04f6 0xac37785e3063a 0x47414980d100e2 0x1274440852d0c92) (w 0x1a4380843d0b7a 0x1bec352841b0006 0xae00b86fd002e 0x225419e80650d81)) (q (w 0x1ffc13e8459071a 0xc9c5c384090616 0x1924028841b00d2 0x2c1c02685bd0b86) (w 0x5c07480030056 0x2f2a00bc0170dfa 0xae00b815901e2 0x1ae2017c0ff007d))) (q (q (w 0x16241b1402b8056 0x115c08f83fb0a8a 0xee2898264806b 0xd600b80350055) (w 0x217c0068bad0d95 0xac001803500be 0x11f4572801702b2 0xaa01ac003002e)) (q (w 0xd601a87d9003a 0xbdc21280090041 0x19743aa86df015a 0xdc00e8051005e) (w 0xac0018017009a 0x5ec0154009806a 0x95c047401d8012 0x18ac2c780c10eb2)))) (q (q (q (w 0x2b400e80b11196 0xac01a8009009a 0x29ba004c003002e 0x11c5d6885f001a) (w 0x2400180170dfa 0x2616b80788007 0xe01880270005 0x27dc2a285890075)) (q (w 0x9402b8088802f 0x1cda00ec003082a 0x860018b0307f6 0x1e22012c0331195) (w 0x20c377402b8102 0xc02681db07f6 0x6401686bc805f 0xb414f86b4805b))) (q (q (w 0x1ae400c86bd10fe 0x19943558003009a 0xc4013802f0d4a 0xb600180be8033) (w 0xaca017c3450141 0xee2308035807a 0xc2c028837f0d71 0x1c1dd82950556)) (q (w 0x13419e800b06ea 0xe54001802703b6 0x1dd444c8066800f 0x23240038461007a) (w 0x1ecc179880708ea 0x1e00c8003004e 0xa2c4c98029152d 0x1dec302805d17b2))))) (q (q (q (q (w 0x2e0018027082a 0x722014c02f0099 0x17400d86470522 0x1054005806d0012) (w 0xdbc01440098006 0x640048027000e 0xb41b7802e800f 0x24013804d000e)) (q (w 0x2d435e40078032 0x2e23e86a50d62 0xc9c32a88130ca5 0xc7431f401b869e) (w 0x13423e800b0036 0x2c401b82f1111e 0x1e00c8027000e 0x201c1ca803500c1))) (q (q (w 0xc01381db009a 0x1bf404186b88037 0xa60018027009a 0x1eea016c7e31269) (w 0x34413e82450b06 0x46c1c8826500a2 0x14b42e18589023e 0xbe1ca85770ade)) (q (w 0xbc05780e70de9 0x2e541028395004e 0x9c50a804d0996 0xea017c0030032) (w 0xbc52183bb06ea 0x76c0278a15002a 0xa400182f7004e 0xe430640158032)))) (q (q (q (w 0xbe001827b0af6 0xbc24380550fc5 0xd60018082805f 0x19a437988130de9) (w 0x1a9201bc027006a 0xbc01bc03700b2 0xa402683bd012a 0xbe00c8027002a)) (q (w 0xdd4281803d0975 0x102442083bf16fe 0xc00a802f091e 0x560148019000e) (w 0x1af4414856f04d9 0x61433286a50d6a 0x76c02680571096 0x5400384170052))) (q (q (w 0x2be40018019004e 0x6c02680370036 0x15c2fd402f804e 0xbc2478827082e) (w 0x5400c8003000e 0x25c38040158052 0x25c35e40378cd2 0x9f401b80350cca)) (q (w 0xbc24780150b5e 0x1340ed80290036 0xc00c8027000e 0xcc39940078062) (w 0x5600188cb07f6 0x8200cc0030049 0xc58180090126 0x3c13d401b809a)))))) (q (q (q (q (q (w 0xc20a80571312 0x1dd2007c0270036 0x207c41f807f090a 0x6e00380030096) (w 0x1c00182f30b02 0x23dc3c988588043 0x1ae43ec84710ee6 0x104410389f8804b)) (q (w 0x1dac01280ad0fde 0x1ae436f87371016 0x9c01040258006 0x118c012804c8043) (w 0x1e02012c6fd001e 0x1343b080ad000a 0x8401286b90dfa 0x1340568014800b))) (q (q (w 0x14026800b001e 0x2f4324400f8042 0x3c001847d0a1e 0x9c00280b1000a) (w 0x3e00c875c800b 0x1422010c0830099 0x13ba012c47d0006 0x212017c0030012)) (q (w 0xbc01281070816 0x1634065872e8067 0x2b410580c1002e 0xf240a5401788fa) (w 0x2c1c3ff83f70576 0x1bd437986f90dde 0xbc0268033002e 0xc743304017804a)))) (q (q (q (w 0x14c558403388fa 0x16342b785db16da 0x11f410580c10b12 0xd418e8648806b) (w 0x11f400b804d0066 0xa40128005005e 0x14005804c800b 0x242002c029004a)) (q (w 0x14443e3841f028a 0x9c002400b82ca 0xc00d82f2800b 0x5e0028007076a) (w 0x117a004c0090039 0x24001847d02e6 0x1400380c300f6 0xaa002c027002e))) (q (q (w 0xc02484cb1812 0xedc3384009800e 0x1c09188d5107e 0xb200bc00300d6) (w 0x115c00a80030996 0x2420b8003003e 0x140048417002e 0xedc22a8820802b)) (q (w 0x1c00188d50ce2 0x5400484170dfa 0xc04d4015800a 0x1400a8009082e) (w 0x2c1c00986ee8013 0x1ae40ac80c68027 0x82004c0090d4a 0x5e37e80158006))))) (q (q (q (q (w 0x136c537800d010d 0x243c06d830f0002 0x1bd400b8003009a 0x3600a80090e02) (w 0x2b405d80190eed 0x3402680ad001e 0x16c377400f8012 0x13400686f9160e)) (q (w 0x18043604017801e 0x1bf403780571266 0x444878649061e 0x1bd4380804d002e) (w 0x1420b8003001e 0x29ba007c009001a 0x1f7c174893317f6 0x8c37e830f0002))) (q (q (w 0x13403a890f0026 0x1c0437986f90c92 0xc00a86f50df6 0x3c004800d000a) (w 0x14a4001800a8003 0xe00180b6800b 0x59400280c50f8d 0x14a432180030d6a)) (q (w 0x1ae40668597048a 0x4352878b0d7a 0x1922000c0270012 0x4003813b002a) (w 0x4003813b0c86 0x31004e 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h24 h32 h55 h59 h61 h80 h95 h96 h97 h107 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u95 Z1384 95),(R Z2458 u16 16),Z3809⟩,⟨(R u65 Z443 65),Z1754,Z2783,Z3938⟩,⟨Z663,(R Z1983 u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4048⟩,⟨(R Z1021 u88 88),Z2171,Z3594,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z522,(R u34 Z1811 34),Z2920,Z3961⟩,⟨(R u80 Z752 80),Z2044,Z3325,Z4091⟩,⟨(R u24 (R u23 Z1135 23) 24),Z2235,Z3665,(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),(R Z3896 u8 8)⟩,⟨(R Z564 u107 107),Z1868,Z2965,Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),Z2067,Z3451,(R Z4116 u107 107)⟩,⟨Z1268,(R Z2274 u107 107),Z3721,Z1268⟩⟩,⟨⟨Z330,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2699 u114 114),(R Z3916 u8 8)⟩,⟨Z631,(R u34 Z1906 34),Z3085,(R Z4010 u56 56)⟩,⟨Z917,(R (R Z2114 u97 97) u107 107),Z3538,(R Z4137 u56 56)⟩,⟨(R u82 Z1316 82),Z2333,Z3765,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1400 32),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3817⟩,⟨(R u65 Z452 65),Z1769,(R u126 Z2794 126),Z3945⟩,⟨Z670,(R (R Z2008 u111 111) u119 119),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4055⟩,⟨(R u23 Z1039 23),Z2183,Z3614,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z129 65),Z1464,Z2610,Z3861⟩,⟨Z529,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z3967⟩,⟨(R u80 Z804 80),Z2051,Z3333,Z4099⟩,⟨Z1236,Z2242,Z3684,Z1236⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1503 32),(R (R Z2673 u20 20) u56 56),(R Z3901 u8 8)⟩,⟨(R u80 Z597 80),Z1877,(R Z2991 u62 62),Z3993⟩,⟨(R u82 (R u65 Z859 65) 82),Z2077,Z3463,(R Z4121 u107 107)⟩,⟨Z1282,Z2285,Z3735,Z1282⟩⟩,⟨⟨(R Z347 u87 87),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z637,(R u34 Z1917 34),(R Z3093 u59 59),Z4014⟩,⟨Z937,(R u34 Z2122 34),Z3559,Z4143⟩,⟨(R u82 Z1329 82),(R u63 Z2385 63),Z3787,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1407 32),Z2512,Z3835⟩,⟨(R Z509 u66 66),Z1791,Z2897,Z3951⟩,⟨(R Z697 u16 16),Z2013,(R u63 (R u32 Z3271 32) 63),Z4060⟩,⟨Z1069,(R Z2195 u59 59),Z3620,Z1069⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z534,(R u98 Z1841 98),Z2947,Z3972⟩,⟨(R u80 Z810 80),Z2055,Z3341,Z4106⟩,⟨Z1247,Z2266,Z3690,Z1247⟩⟩,⟨⟨Z300,(R u126 Z1535 126),Z2681,(R (R Z3907 u8 8) u107 107)⟩,⟨Z618,Z1887,(R u126 Z2997 126),Z3997⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2088,Z3488,Z4127⟩,⟨Z1288,(R Z2302 u61 61),Z3745,Z1288⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1720 34),(R (R Z2747 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z646,(R u98 Z1937 98),Z3113,(R Z4039 u107 107)⟩,⟨Z953,(R u34 Z2134 34),Z3574,Z4153⟩,⟨Z1344,(R u63 Z2394 63),Z3794,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1429,(R (R Z2538 u97 97) u114 114),Z3841⟩,⟨Z516,(R u34 Z1800 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3956⟩,⟨Z735,Z2040,Z3319,Z4079⟩,⟨(R u82 Z1120 82),Z2228,Z3639,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1478,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z546,Z1855,(R (R Z2960 u123 123) u125 125),(R Z3977 u56 56)⟩,⟨(R u80 Z818 80),Z2060,Z3427,Z4111⟩,⟨Z1256,(R Z2270 u107 107),Z3706,Z1256⟩⟩,⟨⟨(R u23 Z317 23),(R Z1547 u96 96),Z2692,(R Z3912 u8 8)⟩,⟨Z622,Z1898,(R u126 Z3010 126),Z4006⟩,⟨(R u82 Z906 82),Z2100,Z3496,Z4131⟩,⟨(R u18 Z1302 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3760,(R u18 Z1302 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1739 98),Z2753,Z3934⟩,⟨Z654,Z1962,(R Z3121 u123 123),Z4044⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3579,(R Z4158 u56 56)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3803,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1391 u123 123),(R Z2459 u16 16),Z3810⟩,⟨(R u65 Z447 65),Z1763,(R u126 Z2787 126),Z3940⟩,⟨Z664,(R Z1984 u55 55),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4051⟩,⟨Z1023,Z2174,Z3596,Z4165⟩⟩,⟨⟨(R u65 Z126 65),Z1447,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z524,(R u34 Z1813 34),Z2922,Z3962⟩,⟨(R u95 (R u80 Z753 80) 95),Z2045,Z3327,Z4093⟩,⟨(R u23 Z1141 23),Z2236,Z3668,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1498 u125 125),Z2647,(R Z3897 u8 8)⟩,⟨Z565,Z1872,Z2968,Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),Z2070,Z3456,(R Z4118 u107 107)⟩,⟨Z1274,Z2276,Z3722,Z1274⟩⟩,⟨⟨Z333,(R u32 (R u24 Z1617 24) 32),Z2700,Z3918⟩,⟨Z632,(R u34 Z1910 34),Z3087,Z4011⟩,⟨(R u23 Z934 23),(R (R Z2116 u97 97) u107 107),Z3540,Z4138⟩,⟨(R u82 Z1319 82),Z2342,Z3773,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1401 32),Z2488,Z3823⟩,⟨Z455,Z1778,Z2795,Z3947⟩,⟨Z671,(R (R Z2009 u111 111) u119 119),(R u63 Z3235 63),Z4056⟩,⟨Z1043,Z2185,Z3616,Z1043⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1469 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z530,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z3969⟩,⟨(R u80 Z805 80),Z2052,Z3335,(R Z4103 u107 107)⟩,⟨Z1239,Z2261,Z3686,Z1239⟩⟩,⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),(R u32 Z1512 32),Z2678,(R Z3902 u8 8)⟩,⟨(R u80 Z598 80),Z1880,(R u126 Z2992 126),Z3994⟩,⟨(R u82 (R u65 Z862 65) 82),Z2080,Z3464,(R Z4122 u107 107)⟩,⟨Z1283,(R Z2297 u61 61),Z3737,Z1283⟩⟩,⟨⟨(R u80 Z384 80),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z638,(R u34 Z1918 34),(R Z3094 u59 59),Z4034⟩,⟨(R Z941 u20 20),(R u34 Z2125 34),Z3560,(R Z4145 u56 56)⟩,⟨(R u82 Z1332 82),(R u63 Z2388 63),Z3789,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1413 32),Z2513,Z3837⟩,⟨(R Z511 u66 66),(R (R Z1794 u97 97) u107 107),(R (R Z2906 u119 119) u128 128),Z3952⟩,⟨(R u80 Z700 80),Z2016,(R u63 (R u32 Z3274 32) 63),(R Z4061 u56 56)⟩,⟨(R Z1070 u87 87),(R Z2196 u59 59),Z3632,(R Z1070 u87 87)⟩⟩,⟨⟨(R u1 Z205 1),(R u95 Z1474 95),Z2623,Z3881⟩,⟨Z536,Z1850,Z2948,Z3973⟩,⟨(R u80 Z812 80),Z2056,Z3372,Z4108⟩,⟨Z1248,Z2267,Z3697,Z1248⟩⟩,⟨⟨(R u23 Z314 23),(R u126 Z1536 126),Z2682,(R Z3908 u8 8)⟩,⟨Z619,Z1892,(R u126 Z2998 126),Z3999⟩,⟨(R u82 Z901 82),Z2089,Z3489,Z4128⟩,⟨(R u18 Z1290 18),Z2320,Z3747,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z648,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z4040⟩,⟨Z963,(R u34 Z2135 34),Z3575,(R Z4154 u56 56)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3799,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1430,(R (R Z2539 u97 97) u114 114),Z3842⟩,⟨Z517,(R u34 Z1801 34),(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z3957 u56 56)⟩,⟨(R (R Z747 u16 16) u31 31),Z2041,Z3321,(R Z4081 u107 107)⟩,⟨(R u82 Z1121 82),Z2229,Z3641,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1479,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R Z560 u107 107),Z1860,(R (R Z2961 u123 123) u125 125),Z3978⟩,⟨(R u80 Z821 80),Z2063,Z3428,Z4112⟩,⟨Z1259,(R Z2271 u107 107),Z3716,Z1259⟩⟩,⟨⟨Z318,(R u127 (R u95 Z1592 95) 127),Z2693,(R Z3913 u8 8)⟩,⟨Z626,(R Z1900 u97 97),(R Z3015 u114 114),Z4007⟩,⟨(R u82 Z907 82),Z2109,Z3498,Z4133⟩,⟨(R u18 Z1303 18),(R (R Z2327 u110 110) u125 125),Z3762,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2779 u22 22) u56 56) u62 62),Z3935⟩,⟨Z657,Z1965,(R (R Z3122 u123 123) u128 128),Z4045⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3589,Z4159⟩,⟨(R u95 Z1368 95),(R u63 Z2402 63),Z3805,(R u95 Z1368 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R Z2460 u16 16),Z3813⟩,⟨(R u65 Z449 65),Z1764,(R u126 Z2788 126),Z3941⟩,⟨Z665,Z1985,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4053⟩,⟨(R u23 Z1037 23),Z2177,Z3602,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z127 65),Z1452,Z2594,Z3858⟩,⟨Z525,(R u98 Z1826 98),Z2932,Z3964⟩,⟨(R u95 (R u80 Z756 80) 95),Z2046,Z3328,(R Z4095 u56 56)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2240,Z3670,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1500,Z2655,(R Z3898 u8 8)⟩,⟨Z575,Z1874,Z2969,Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),Z2074,Z3460,(R Z4119 u107 107)⟩,⟨Z1277,Z2281,Z3724,Z1277⟩⟩,⟨⟨Z335,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨Z633,(R u34 Z1911 34),Z3088,Z4012⟩,⟨(R u23 Z935 23),Z2117,Z3543,Z4139⟩,⟨(R u82 Z1323 82),Z2344,Z3774,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1404,Z2499,Z3830⟩,⟨Z478,Z1779,(R u126 Z2799 126),Z3949⟩,⟨(R Z694 u16 16),(R (R Z2010 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4057⟩,⟨(R Z1048 u22 22),(R Z2191 u59 59),Z3618,(R Z1048 u22 22)⟩⟩,⟨⟨Z173,(R (R Z1470 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z531,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R Z3970 u107 107)⟩,⟨(R u80 Z807 80),Z2053,Z3337,Z4104⟩,⟨Z1242,Z2262,Z3688,Z1242⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1525 u22 22) u62 62),Z2679,(R Z3904 u8 8)⟩,⟨(R u80 Z603 80),Z1881,Z2994,(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2083,Z3465,Z4124⟩,⟨Z1286,(R Z2299 u61 61),Z3739,Z1286⟩⟩,⟨⟨(R Z402 u88 88),(R u34 (R u1 Z1669 1) 34),Z2732,Z3926⟩,⟨Z643,(R u34 Z1922 34),(R Z3096 u59 59),Z4036⟩,⟨Z951,(R u34 Z2131 34),Z3561,Z4147⟩,⟨Z1341,(R u63 Z2390 63),Z3792,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1424,Z2525,Z3839⟩,⟨Z512,(R (R Z1796 u97 97) u107 107),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3953⟩,⟨(R Z722 u110 110),(R (R Z2034 u8 8) u56 56),Z3317,Z4062⟩,⟨(R u82 Z1107 82),Z2223,Z3633,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u95 Z1475 95),Z2624,Z3882⟩,⟨Z541,Z1852,Z2958,Z3975⟩,⟨(R u80 Z814 80),Z2057,Z3422,Z4109⟩,⟨Z1251,Z2268,Z3703,Z1251⟩⟩,⟨⟨Z315,(R u126 Z1545 126),Z2690,(R Z3909 u8 8)⟩,⟨Z620,Z1893,(R u126 Z3003 126),Z4000⟩,⟨(R u82 Z902 82),Z2096,Z3493,(R Z4129 u56 56)⟩,⟨(R u18 Z1293 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3756,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3931⟩,⟨Z651,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4041⟩,⟨(R Z964 u87 87),(R u98 Z2145 98),Z3577,Z4155⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3800,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1436,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z518,(R u34 Z1802 34),(R (R Z2911 u88 88) u128 128),Z3958⟩,⟨(R (R Z748 u16 16) u31 31),Z2042,Z3323,Z4083⟩,⟨(R u24 (R u23 Z1130 23) 24),Z2230,Z3642,(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨(R u65 Z227 65),Z1481,(R Z2643 u119 119),Z3886⟩,⟨(R Z561 u107 107),Z1866,(R Z2963 u125 125),Z3979⟩,⟨(R (R u80 Z824 80) u96 96),Z2064,Z3432,(R Z4114 u107 107)⟩,⟨Z1260,(R Z2272 u107 107),Z3718,Z1260⟩⟩,⟨⟨(R u23 Z319 23),(R u127 (R u95 Z1595 95) 127),(R Z2696 u114 114),(R (R Z3914 u8 8) u56 56)⟩,⟨Z628,(R Z1901 u97 97),Z3071,Z4008⟩,⟨(R u82 Z910 82),(R (R Z2111 u97 97) u107 107),Z3500,Z4135⟩,⟨(R u18 Z1305 18),Z2330,Z3763,(R u18 Z1305 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1746,(R u126 Z2781 126),(R Z3936 u56 56)⟩,⟨Z659,(R Z1979 u55 55),(R Z3123 u128 128),(R Z4046 u56 56)⟩,⟨(R u82 Z1011 82),(R u98 Z2163 98),Z3591,Z4160⟩,⟨(R u95 Z1372 95),Z2435,Z3806,(R u95 Z1372 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1395 32),(R u80 Z2479 80),Z3816⟩,⟨(R u65 Z450 65),Z1765,(R u126 Z2793 126),Z3944⟩,⟨Z669,(R (R Z2005 u111 111) u119 119),(R u126 (R (R Z3228 u110 110) u125 125) 126),(R Z4054 u107 107)⟩,⟨(R u23 Z1038 23),Z2179,Z3613,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z128 65),Z1453,Z2604,Z3860⟩,⟨Z528,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3965⟩,⟨(R u95 (R u80 Z758 80) 95),Z2047,Z3331,Z4097⟩,⟨Z1235,Z2241,Z3683,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1501 32),(R (R Z2670 u20 20) u56 56),(R Z3899 u8 8)⟩,⟨(R Z588 u16 16),Z1875,(R Z2990 u62 62),Z3991⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,Z3462,(R (R Z4120 u56 56) u107 107)⟩,⟨Z1280,Z2283,Z3733,Z1280⟩⟩,⟨⟨Z344,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨Z634,(R u34 Z1916 34),(R Z3092 u59 59),Z4013⟩,⟨(R u23 Z936 23),(R u34 Z2119 34),Z3553,Z4141⟩,⟨(R u82 Z1325 82),(R Z2354 u62 62),Z3786,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1406 32),Z2511,Z3833⟩,⟨(R Z506 u66 66),Z1782,(R Z2802 u114 114),(R Z3950 u107 107)⟩,⟨(R Z695 u16 16),Z2011,(R u63 Z3270 63),Z4059⟩,⟨Z1059,(R Z2193 u59 59),Z3619,Z1059⟩⟩,⟨⟨Z184,(R (R Z1471 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z532,(R u98 Z1839 98),Z2946,Z3971⟩,⟨(R u80 Z808 80),Z2054,Z3339,Z4105⟩,⟨Z1245,Z2265,Z3689,Z1245⟩⟩,⟨⟨(R Z298 u66 66),(R u126 Z1533 126),Z2680,(R Z3906 u8 8)⟩,⟨Z615,Z1886,Z2995,(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2086,Z3467,Z4125⟩,⟨Z1287,(R Z2300 u61 61),Z3743,Z1287⟩⟩,⟨⟨Z406,(R u34 Z1719 34),Z2736,Z3928⟩,⟨Z645,(R u98 Z1932 98),Z3111,Z4038⟩,⟨Z952,(R u34 Z2132 34),Z3572,Z4149⟩,⟨Z1343,(R u63 Z2392 63),Z3793,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1428,(R (R Z2537 u97 97) u114 114),Z3840⟩,⟨Z513,Z1799,(R (R Z2908 u88 88) u119 119),Z3955⟩,⟨Z724,Z2039,Z3318,Z4063⟩,⟨(R u82 Z1109 82),Z2224,Z3635,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u95 Z1476 95),Z2636,Z3883⟩,⟨Z544,Z1854,(R (R Z2959 u123 123) u125 125),Z3976⟩,⟨(R u80 Z816 80),Z2059,Z3424,(R Z4110 u56 56)⟩,⟨Z1254,Z2269,Z3704,Z1254⟩⟩,⟨⟨(R u23 Z316 23),(R u126 Z1546 126),Z2691,(R Z3910 u8 8)⟩,⟨Z621,Z1894,(R u126 Z3004 126),Z4005⟩,⟨(R u82 Z903 82),Z2097,Z3495,Z4130⟩,⟨(R u18 Z1297 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3758,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨Z653,Z1958,(R (R Z3120 u123 123) u128 128),Z4042⟩,⟨(R Z966 u87 87),(R u98 Z2151 98),Z3578,Z4156⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3801,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1440,(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z519,(R u34 Z1810 34),Z2912,Z3959⟩,⟨(R (R Z749 u16 16) u31 31),Z2043,Z3324,Z4085⟩,⟨(R u24 (R u23 Z1132 23) 24),Z2233,Z3651,(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨(R u65 Z231 65),(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),(R Z3895 u8 8)⟩,⟨(R Z563 u107 107),Z1867,(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨(R (R u80 Z827 80) u96 96),Z2065,Z3445,(R Z4115 u107 107)⟩,⟨Z1265,(R Z2273 u107 107),Z3719,Z1265⟩⟩,⟨⟨(R u23 Z320 23),(R u127 (R u95 Z1598 95) 127),(R Z2697 u114 114),(R Z3915 u8 8)⟩,⟨Z630,(R Z1903 u97 97),Z3083,(R Z4009 u56 56)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2112 u97 97) u107 107),Z3524,Z4136⟩,⟨(R u18 Z1306 18),Z2331,Z3764,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z441 65),Z1751,Z2782,Z3937⟩,⟨Z660,(R Z1982 u55 55),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4047⟩,⟨(R u82 Z1012 82),(R Z2166 u110 110),Z3593,(R Z4162 u56 56)⟩,⟨(R u95 Z1378 95),Z2446,Z3808,(R u95 Z1378 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
