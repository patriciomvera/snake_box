import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577874 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 61026184060967) (lf 7852466261) (lf 3227973)) (node (lf 113811198697611) (lf 12148170901) (lf 15101321423) (lf 15369207836)) (node (lf 119307280490633) (lf 106115557187741) (lf 138004481728683) (lf 123158187999296)) (node (lf 1482915) (lf 5436448843) (lf 4722911483302723125304) (lf 1482915))) (node (node (lf 10134560903) (lf 96218677297294) (lf 396364601467912214) (lf 3187075)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 1013431976714698912) (lf 15704809578)) (node (lf 102814874558611) (lf 106115489988768) (lf 15906709681) (lf 16643981379)) (node (lf 12282306727) (lf 61028331806735) (lf 1007723) (lf 12282306727))) (node (node (lf 1138699) (lf 106114751766673) (lf 123709622493337) (lf 15369109520)) (node (lf 86321931657363) (lf 94300641405253634983526424) (lf 15638225063) (lf 128654538260526)) (node (lf 8117414157133615939732) (lf 1745097) (lf 138005152948403) (lf 16643981398)) (node (lf 15637749897) (lf 999913480378695822) (lf 1007735) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 1810525) (lf 128653061865496)) (node (lf 5838659603) (lf 1126003273486450842) (lf 16712016041) (lf 12214829110)) (node (lf 123705863905425) (lf 14564335817) (lf 136905641074869) (lf 136355683172466)) (node (lf 6862972516324592599178) (lf 14027448465) (lf 3350935) (lf 6862972516324592599178)))) (node (node (node (lf 1597575) (lf 61026049777679) (lf 16443416787) (lf 3162439)) (node (lf 1187857) (lf 1098981675319574676) (lf 70375254491224) (lf 10469998620)) (node (lf 972861642219094152) (lf 106115557073053) (lf 1126029664986939562) (lf 136352327729216)) (node (lf 1482925) (lf 14832738507) (lf 16712106200) (lf 1482925))) (node (node (lf 11208351879) (lf 35737416622097) (lf 1777753) (lf 9663963152)) (node (lf 5570453523) (lf 12282282134) (lf 13060772240729089523746) (lf 1015843)) (node (lf 1286173) (lf 614467) (lf 15839592624) (lf 13825130574)) (node (lf 11745419399) (lf 495439394686681102) (lf 16846315707) (lf 11745419399))) (node (node (lf 13624254603) (lf 12953460905) (lf 136904298930329) (lf 9664692240)) (node (lf 99516339658901) (lf 549472143847800858) (lf 15571108006) (lf 102266795671606)) (node (lf 1745010702) (lf 1876181) (lf 1126034063570518226) (lf 133055940280416)) (node (lf 58827831894059) (lf 53331750412361) (lf 2056415) (lf 58827831894059))) (node (node (lf 1140973575) (lf 102816619585683) (lf 6510321693) (lf 10469269532)) (node (lf 100615582834823) (lf 35738222026805) (lf 61030076801099) (lf 113262180548666)) (node (lf 1008894837687255184) (lf 14564270217) (lf 1117027413064843444) (lf 1008894837687255184)) (node (lf 8633913991695749628042) (lf 15101206729) (lf 3178789) (lf 8633913991695749628042)))) (node (node (node (lf 1335443) (lf 495421800352890894) (lf 14564368533) (lf 3342691)) (node (lf 114909770817679) (lf 65424767508503) (lf 123710025212113) (lf 12482723875)) (node (lf 3959660571) (lf 1581121) (lf 15906726093) (lf 704579)) (node (lf 1368103) (lf 15906513101) (lf 2056315) (lf 1368103))) (node (node (lf 13356032135) (lf 97318524526737) (lf 66526963769431) (lf 102264245534736)) (node (lf 14161191059) (lf 35737953558569) (lf 860261) (lf 105564793733166)) (node (lf 121506572230805) (lf 1663171) (lf 1990771) (lf 133054732320846)) (node (lf 3288670247) (lf 114912858267791) (lf 4722929499901061333084) (lf 3288670247))) (node (node (lf 11476885643) (lf 1466419) (lf 1117012018828214424) (lf 100065759117336)) (node (lf 954862087250813074) (lf 138001394393267) (lf 1908841) (lf 113261912113206)) (node (lf 1745010702) (lf 13893181639) (lf 1126033512673722546) (lf 16242221170)) (node (lf 129204361732267) (lf 123709085573325) (lf 8658067521) (lf 129204361732267))) (node (node (lf 3154239499) (lf 6863008549520194945170) (lf 68725987057741) (lf 102265050841116)) (node (lf 100065692762246) (lf 68723570860085) (lf 4501501009324950503466) (lf 15369453626)) (node (lf 811043) (lf 99740291179273090748661770) (lf 7986896983) (lf 811043)) (node (lf 11611234445) (lf 8265082710607389065360) (lf 3162407) (lf 11611234445)))) (node (node (node (lf 2617319431) (lf 96218744414351) (lf 9003002018649834406036) (lf 3285391)) (node (lf 7674566190327676371080) (lf 531455546046693398) (lf 123710025113761) (lf 13825761358)) (node (lf 221203) (lf 106115557105825) (lf 7449960527) (lf 1876163)) (node (lf 100617059377319) (lf 15906480269) (lf 8389615675) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 11879702697) (lf 66526963769429) (lf 113259361976336)) (node (lf 12013756563) (lf 66524279136281) (lf 1908965) (lf 11677646894)) (node (lf 121506572181645) (lf 1646787) (lf 4501537042520553046066) (lf 827478)) (node (lf 11342766217) (lf 122609439662223) (lf 4612235521360850026556) (lf 11342766217))) (node (node (lf 86321394720907) (lf 92487031301390908245950482) (lf 67076383981642) (lf 113259898847256)) (node (lf 1677910023) (lf 138001260109995) (lf 1908905) (lf 15369420854)) (node (lf 106113677893777) (lf 7047028745) (lf 112434676543674628493180980) (lf 1876092)) (node (lf 102816082649227) (lf 14027448521) (lf 3162371) (lf 102816082649227))) (node (node (lf 113809185431691) (lf 7852171315) (lf 123160135106764) (lf 113260167282716)) (node (lf 88520954929301) (lf 68723839311917) (lf 130307900334251) (lf 12483264570)) (node (lf 1859747) (lf 129206509461643) (lf 66528440393785) (lf 1859747)) (node (lf 12684992653) (lf 133604958691475) (lf 3211577) (lf 12684992653))))) (node (node (node (node (lf 1138823) (lf 61026184060943) (lf 7852433429) (lf 3260741)) (node (lf 113811198697607) (lf 16443154611) (lf 15034212558) (lf 128653330300956)) (node (lf 720660063086346376) (lf 103916399665309) (lf 1126029664987136202) (lf 15369502784)) (node (lf 1417385) (lf 6241787981) (lf 136905641238745) (lf 1417385))) (node (node (lf 11208302727) (lf 1450033) (lf 531473140380483606) (lf 3219847)) (node (lf 3422724115) (lf 12282380454) (lf 1013431976446263456) (lf 16241680498)) (node (lf 102814874558603) (lf 12953452704) (lf 15906513073) (lf 16644595832)) (node (lf 11342766215) (lf 495439944778072134) (lf 8255266875) (lf 11342766215))) (node (node (lf 5033385995) (lf 12953460909) (lf 136903762026649) (lf 128652524994576)) (node (lf 99516071190675) (lf 1531963) (lf 15637995687) (lf 133052584837166)) (node (lf 8117414157133615939724) (lf 1876169) (lf 134706483716307) (lf 1015894)) (node (lf 1400875) (lf 999912930287337614) (lf 1007727) (lf 1400875))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 6510321749) (lf 133051108442136)) (node (lf 5838659591) (lf 1126003273486385306) (lf 1925227) (lf 105565599039546)) (node (lf 123708011454617) (lf 15638077641) (lf 1117027414004498644) (lf 16241361010)) (node (lf 8633913991695816810658) (lf 15101206733) (lf 3178773) (lf 8633913991695816810658)))) (node (node (node (lf 1204363) (lf 495422350444281894) (lf 14295916693) (lf 3162443)) (node (lf 79724190736521) (lf 1499191) (lf 70375254491216) (lf 11678277678)) (node (lf 972865490711134344) (lf 864795044787683500) (lf 1126029114627145898) (lf 12885917760)) (node (lf 1876141) (lf 15906480331) (lf 136905574121688) (lf 1876141))) (node (node (lf 13355835527) (lf 35737416605713) (lf 53332287348821) (lf 10939924496)) (node (lf 10134659219) (lf 100617260679318) (lf 16309379299) (lf 1335420)) (node (lf 88521223397525) (lf 680003) (lf 15839396016) (lf 123159127523406)) (node (lf 12282290311) (lf 114912858300615) (lf 16846250171) (lf 12282290311))) (node (node (lf 10403045515) (lf 11879653521) (lf 136903761928345) (lf 85772107743256)) (node (lf 117108525703317) (lf 549471593488007194) (lf 127558517047462) (lf 105565330604086)) (node (lf 213014) (lf 1026937276964864194) (lf 1126034063570518194) (lf 136354475212896)) (node (lf 58827831861259) (lf 53331750412305) (lf 2048222) (lf 58827831861259))) (node (node (lf 3154255887) (lf 133603213631667) (lf 8389369933) (lf 10940022812)) (node (lf 83573018345606) (lf 35738222026797) (lf 61030076604459) (lf 12482953274)) (node (lf 1008911880453062800) (lf 8560262142083443769480) (lf 8121147507) (lf 1008911880453062800)) (node (lf 7315365933) (lf 123709085524113) (lf 3195173) (lf 7315365933)))) (node (node (node (lf 1597587) (lf 97318524510375) (lf 16443482325) (lf 3211625)) (node (lf 114909770817673) (lf 30239992635415) (lf 123710025212065) (lf 12483584058)) (node (lf 237595) (lf 70373106745400) (lf 15906726061) (lf 1597526)) (node (lf 30239724216359) (lf 14027432077) (lf 8389615731) (lf 30239724216359))) (node (node (lf 7305658333200028598407) (lf 11879702701) (lf 53332287348761) (lf 105562780467216)) (node (lf 10403111059) (lf 35737953558553) (lf 893029) (lf 11677491246)) (node (lf 121506572230797) (lf 1728707) (lf 67627817787443) (lf 136353267253326)) (node (lf 7046832169) (lf 122609573945487) (lf 4722929499901061333052) (lf 7046832169))) (node (node (lf 13624369291) (lf 32439284441139) (lf 6241804363) (lf 102264782405656)) (node (lf 954862087519248530) (lf 103916399583387) (lf 1621353596925313064) (lf 12214517814)) (node (lf 88521223381137) (lf 13893165191) (lf 2007157) (lf 16643981413)) (node (lf 102815948431499) (lf 14027448525) (lf 8658034785) (lf 102815948431499))) (node (node (lf 3154239495) (lf 8929043885775664726162) (lf 68725987057693) (lf 105563585773596)) (node (lf 1253401) (lf 68723570860077) (lf 4501501008774590709802) (lf 128655343566906)) (node (lf 1368227) (lf 129206509478091) (lf 7986896951) (lf 1368227)) (node (lf 15906218155) (lf 1728595) (lf 3162419) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 96768768688294) (lf 65426915254295) (lf 3309941)) (node (lf 7674638247921714299016) (lf 531455546046595094) (lf 123709622460577) (lf 704547)) (node (lf 3959644171) (lf 106115489988768) (lf 7449960495) (lf 15704342595)) (node (lf 96218610196615) (lf 8707854109071898132620) (lf 8255332459) (lf 96218610196615))) (node (node (lf 110511187435657) (lf 106114751783057) (lf 66526963769417) (lf 9664380944)) (node (lf 14161240211) (lf 35737953542169) (lf 1941733) (lf 123156980039726)) (node (lf 121508719730837) (lf 1679555) (lf 4501537042520552914994) (lf 1876054)) (node (lf 15637749927) (lf 999913480378728646) (lf 1056891) (lf 15637749927))) (node (node (lf 95118293082253) (lf 92487031319405306755432466) (lf 67076383981594) (lf 10201251864)) (node (lf 3691192343) (lf 138001260044443) (lf 16712016073) (lf 128655075131446)) (node (lf 123705863938193) (lf 14027399367) (lf 136905641320661) (lf 133056611369066)) (node (lf 129205167055019) (lf 114912858284177) (lf 3187075) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 7852204085) (lf 123160135106716) (lf 10469687324)) (node (lf 84122774184073) (lf 68723839311901) (lf 138004616011979) (lf 13087801408)) (node (lf 10773348927599370633250) (lf 927853687049044106) (lf 4722911483303528562776) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 116562394103954) (lf 3350935) (lf 15906349229))))) (node (node (node (node (lf 1204359) (lf 61026049810471) (lf 14564368595) (lf 3293509)) (node (lf 783705509597364358) (lf 12685058197) (lf 1843297) (lf 133051376877596)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 1126029664987136170) (lf 128655746220096)) (node (lf 1482921) (lf 7315529805) (lf 136905574121688) (lf 1482921))) (node (node (lf 13355786375) (lf 35737416622125) (lf 531473140380385302) (lf 83572547584016)) (node (lf 3422740499) (lf 12282380438) (lf 1013430876934635680) (lf 16643981347)) (node (lf 85772310036618) (lf 1597507) (lf 15638077617) (lf 1015875)) (node (lf 100617059360903) (lf 495439944778072078) (lf 1007675) (lf 100617059360903))) (node (node (lf 10403029131) (lf 11879686289) (lf 136904298930377) (lf 133050571571216)) (node (lf 99516339626131) (lf 549472143847866410) (lf 15235342503) (lf 136351119769646)) (node (lf 8117414155484147122316) (lf 1745101) (lf 134706483716275) (lf 15369764960)) (node (lf 32438747504683) (lf 1712209) (lf 974959) (lf 32438747504683))) (node (node (lf 1171471) (lf 133603213615283) (lf 6510321741) (lf 136349643374616)) (node (lf 5838921751) (lf 1126002723126591642) (lf 61030211084387) (lf 12482797626)) (node (lf 123708011454609) (lf 14027399305) (lf 1117027414004498612) (lf 16644014200)) (node (lf 8633859947400709554314) (lf 123709085556881) (lf 3277077) (lf 8633859947400709554314)))) (node (node (node (lf 1335435) (lf 495422350444281870) (lf 14832836821) (lf 3318163)) (node (lf 114908697059469) (lf 31339772698647) (lf 70375254458448) (lf 12214255651)) (node (lf 972865490711117960) (lf 851282596235411612) (lf 1941613) (lf 13825065027)) (node (lf 1876149) (lf 13758980237) (lf 16712007896) (lf 1876149))) (node (node (lf 11208417415) (lf 35737416572945) (lf 66526426882133) (lf 95667175669776)) (node (lf 10403094675) (lf 35737953558581) (lf 8929278099347788546210) (lf 100067235512366)) (node (lf 103914654638235) (lf 811075) (lf 15570960560) (lf 15369617486)) (node (lf 6715398561535624495238) (lf 122609573945547) (lf 138004951548090) (lf 6715398561535624495238))) (node (node (lf 11476787339) (lf 12953460881) (lf 1117015867454554312) (lf 10939990040)) (node (lf 117110136316053) (lf 103916399648939) (lf 15570878630) (lf 12214362166)) (node (lf 213006) (lf 1630279) (lf 1126034063570387122) (lf 15033401440)) (node (lf 102816082665643) (lf 53331750395921) (lf 8658067577) (lf 102816082665643))) (node (node (lf 5301739535) (lf 133602945163411) (lf 8389369885) (lf 95667980976156)) (node (lf 100065759912082) (lf 35738222026781) (lf 4501501009324950700106) (lf 123157785346106)) (node (lf 319523) (lf 1663051) (lf 8121147479) (lf 319523)) (node (lf 11879686315) (lf 14027399313) (lf 3309861) (lf 11879686315)))) (node (node (node (lf 873787397950750854) (lf 97318524510351) (lf 14832803989) (lf 3244397)) (node (lf 114910844559497) (lf 65424633258023) (lf 123710025179345) (lf 12886237248)) (node (lf 3959660571) (lf 70373106745392) (lf 15906480301) (lf 15033172035)) (node (lf 30239724199943) (lf 15906611405) (lf 8389615723) (lf 30239724199943))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 66526426882121) (lf 9664225296)) (node (lf 12013723795) (lf 66524816023607) (lf 958565) (lf 13087653934)) (node (lf 121506840682645) (lf 1859779) (lf 64329148424243) (lf 13825441870)) (node (lf 7046897705) (lf 122609439695047) (lf 4722929499901061201980) (lf 7046897705))) (node (node (lf 13624500363) (lf 32439284424723) (lf 8255152155) (lf 105563317338136)) (node (lf 1237015) (lf 138001394393259) (lf 2040041) (lf 123157516910646)) (node (lf 106113677893785) (lf 927851487757353094) (lf 68727597867123) (lf 16644874360)) (node (lf 129205167038635) (lf 114912858316945) (lf 8658034753) (lf 129205167038635))) (node (node (lf 5301985295) (lf 8929061900174174208146) (lf 123709890928797) (lf 10469531676)) (node (lf 396347555212083220) (lf 68723570860061) (lf 138004616012003) (lf 133053390143546)) (node (lf 1400995) (lf 113813212455051) (lf 7986667575) (lf 1400995)) (node (lf 12685025453) (lf 7718215763) (lf 3309875) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 65426781003799) (lf 3342709)) (node (lf 7674638256168252850316) (lf 531454995955236886) (lf 1013431976714764496) (lf 1335382)) (node (lf 221195) (lf 12953551024) (lf 7449731119) (lf 15705071722)) (node (lf 11745435815) (lf 1695823) (lf 1007731) (lf 11745435815))) (node (node (lf 900812294115631238) (lf 12953460911) (lf 66526963769369) (lf 123154966773776)) (node (lf 14161436819) (lf 66524816023605) (lf 2007269) (lf 11677769774)) (node (lf 6936696433977169445004) (lf 1745091) (lf 4501537041969656250418) (lf 15704342614)) (node (lf 11879653513) (lf 936862535504150670) (lf 1056887) (lf 11879653513))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 67076383916058) (lf 123155503644696)) (node (lf 5838675991) (lf 846779546229620890) (lf 16712016041) (lf 133053121708086)) (node (lf 123708011454621) (lf 14564270279) (lf 136905641320629) (lf 136355146301546)) (node (lf 129204361715851) (lf 15101206735) (lf 3293443) (lf 129204361715851))) (node (node (lf 113809185431687) (lf 7852236853) (lf 123160135041180) (lf 123155772080156)) (node (lf 119307817394327) (lf 106115557187765) (lf 138004616011947) (lf 113262583201856)) (node (lf 1384611) (lf 1053954476615417994) (lf 4722911483303528562744) (lf 1384611)) (node (lf 15906218125) (lf 133055068520594) (lf 3178821) (lf 15906218125))))) (node (node (node (node (lf 1335431) (lf 61026049810447) (lf 14832804051) (lf 3342661)) (node (lf 927820697673220230) (lf 16443220149) (lf 576514084792107088) (lf 136349911810076)) (node (lf 972865490711134356) (lf 106115557138589) (lf 1062978719843958954) (lf 133053792796736)) (node (lf 1876137) (lf 14027432139) (lf 16712106216) (lf 1876137))) (node (node (lf 10134610055) (lf 35737416622121) (lf 531472590289027094) (lf 85771570872336)) (node (lf 3422773267) (lf 100617260679318) (lf 1859683) (lf 16644333688)) (node (lf 102264984453258) (lf 581699) (lf 15839592656) (lf 1597564)) (node (lf 12282355879) (lf 495439944778039310) (lf 16846315755) (lf 12282355879))) (node (node (lf 11476770955) (lf 106114751733905) (lf 123709622395033) (lf 136349106503696)) (node (lf 117110136283283) (lf 549472143847866394) (lf 15571108038) (lf 11677958190)) (node (lf 8117414157133615890572) (lf 1876173) (lf 138005018599603) (lf 128657893703776)) (node (lf 32438747488267) (lf 53331750412365) (lf 70376932425838) (lf 32438747488267))) (node (node (lf 1140973579) (lf 133602810945683) (lf 8389402717) (lf 10201563160)) (node (lf 100615582834835) (lf 1548349) (lf 61030211084363) (lf 13087752250)) (node (lf 864779649611399312) (lf 15638143177) (lf 1103514964915290292) (lf 864779649611399312)) (node (lf 8633913990596238000266) (lf 14027432081) (lf 3293461) (lf 8633913990596238000266)))) (node (node (node (lf 1597579) (lf 495422350444249102) (lf 16443449557) (lf 3309923)) (node (lf 97317584773263) (lf 65424767508519) (lf 123710025212121) (lf 12215148598)) (node (lf 1269787) (lf 864795044384964764) (lf 13429720636300764741676) (lf 13826023502)) (node (lf 1026919682631073954) (lf 14832771277) (lf 136905574121688) (lf 1026919682631073954))) (node (node (lf 13355901063) (lf 106114751783085) (lf 53332287348809) (lf 100065222246416)) (node (lf 12013707411) (lf 66524279136309) (lf 827491) (lf 102266258800686)) (node (lf 121506840682651) (lf 1630403) (lf 129757943038128) (lf 128656685744206)) (node (lf 1384489) (lf 122609573945543) (lf 68726792364093) (lf 1384489))) (node (node (lf 13624270987) (lf 7084346957107568115856) (lf 1008925627771322520) (lf 95667712540696)) (node (lf 117110136348821) (lf 103916399648923) (lf 15168225446) (lf 13087719478)) (node (lf 180238) (lf 12027628456416746422278) (lf 1099011914909499570) (lf 15705350250)) (node (lf 96218878664843) (lf 53331750363153) (lf 8658067553) (lf 96218878664843))) (node (node (lf 43433863553039) (lf 133603213598867) (lf 68725987057749) (lf 100066027552796)) (node (lf 100065759912070) (lf 68723839311931) (lf 4501501009324950700074) (lf 12483076154)) (node (lf 417827) (lf 7181295691) (lf 8121147447) (lf 417827)) (node (lf 12684992683) (lf 15101206673) (lf 3326245) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 97318524477583) (lf 16443416725) (lf 3309933)) (node (lf 6493974569610265067656) (lf 531455546046693414) (lf 123710025179297) (lf 1597603)) (node (lf 3959644179) (lf 70373106712624) (lf 1067481769849749676) (lf 15033983072)) (node (lf 10846892702916925472774) (lf 14832738445) (lf 1024123) (lf 10846892702916925472774))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 66526426882073) (lf 13087408144)) (node (lf 14161207443) (lf 66524279136297) (lf 1876195) (lf 113261375242286)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 4501537042520553046098) (lf 15033172054)) (node (lf 11879653543) (lf 122609439694991) (lf 4722929499900524331068) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 8255070235) (lf 13087473688)) (node (lf 1677910035) (lf 102816351084699) (lf 1908937) (lf 12214640694)) (node (lf 123705863938201) (lf 1646665) (lf 112434528969722038816768052) (lf 1015909)) (node (lf 129204227498123) (lf 123709085573321) (lf 8657838145) (lf 129204227498123))) (node (node (lf 96216999387275) (lf 3825639475) (lf 123709890863261) (lf 13087506460)) (node (lf 396347555212083208) (lf 68723839311925) (lf 130307900334283) (lf 136351925076026)) (node (lf 1466531) (lf 129206375243915) (lf 2039929) (lf 1466531)) (node (lf 15906250925) (lf 7718232147) (lf 3326259) (lf 15906250925)))) (node (node (node (lf 9597689991) (lf 96768768655502) (lf 531473140380483654) (lf 3252619)) (node (lf 7674638256168252850312) (lf 100617327796375) (lf 1013431976714764448) (lf 15033720928)) (node (lf 483355) (lf 12953551008) (lf 15906709713) (lf 16241942642)) (node (lf 100616656707719) (lf 61028331806795) (lf 8255332411) (lf 100616656707719))) (node (node (lf 900812294652502150) (lf 11879702673) (lf 136904298930389) (lf 9664503824)) (node (lf 10182981059645553156114) (lf 66524816023577) (lf 15638225095) (lf 15369355310)) (node (lf 8117288054694580748428) (lf 1679561) (lf 138005152948451) (lf 16241279062)) (node (lf 15637815465) (lf 999913480378728590) (lf 1056879) (lf 15637815465))) (node (node (lf 112711552966797) (lf 100617462112403) (lf 67075712827418) (lf 15369175064)) (node (lf 47832447000599) (lf 1126003273486450858) (lf 16712016073) (lf 136351656640566)) (node (lf 106113677861009) (lf 15638012103) (lf 134706483601589) (lf 15704490090)) (node (lf 129205167022219) (lf 123709085573265) (lf 3326211) (lf 129205167022219))) (node (node (lf 113811198713999) (lf 12685058227) (lf 121510263619740) (lf 10469810204)) (node (lf 119307817394325) (lf 106115557187757) (lf 130307900137643) (lf 12885606464)) (node (lf 1417379) (lf 1053955576127045770) (lf 4722911483303528431672) (lf 1417379)) (node (lf 1433647) (lf 7852433491) (lf 3195205) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefa3b3c3610695 0x8323b4c3c306b6 0x8a418b476b80d6 0x1dbe08f814a8edb) (w 0xf541df47718dee 0x1dd625584c68ee7 0x15f23bbc5a50b8d 0xe1c3b347798ade)) (q (w 0x76c110477b8782 0x3a40d282a88efb 0x1e06072876e8eff 0xa923c1c0e70549) (w 0x13442bd478581aa 0x1e2608f814c8f0f 0x1e2e362856d0d71 0x1e362b685750dbd))) (q (q (w 0x1e343a0856f0da5 0x1dee3bd83c28f1f 0x523c8c1c90419 0x17ca3c9c17704de) (w 0x9642f485f38c42 0x13c284479582f6 0x36c0a74797843a 0x5540ab87008f33)) (q (w 0x1e760d384c88f37 0x8f4191479f89aa 0x1e8e1ee84a28f43 0x1e96389869d0029) (w 0x12f43aa84490b1d 0x92419147a78972 0x1eae1f484a28f53 0x1c9a3d6c5970df1)))) (q (q (q (w 0x17443a647af8b2e 0x1aac39380148f63 0x1bec34a80148f67 0x1a7c38b80148d2b) (w 0x1b9c34980148d3f 0xc8c0fa830c8d27 0xf441a547b5863e 0x1ee612882c68f6f)) (q (w 0x1eee3a1856d0ec9 0x1ef6399856f0da1 0x1b2a3dfc0b301e1 0x523e0c6ff0aea) (w 0xc82347c6cf0d1e 0xad43a047c3845e 0x1b823e2c6ff0da6 0x69c15547c78aea))) (q (q (w 0x1b4c21886de8f93 0x6ec0c747cb8daa 0x1c0415a874a8f9b 0x15b43a547cf8daa) (w 0x164c2da47d18e6e 0x1cec34e818e8fa7 0x17f62fe83368d3b 0x1aae3ac86ab031d)) (q (w 0x1f56375856d0ded 0x17ba3ebc4490f1d 0xb7a2f0c17b0bc2 0x17be17f831d03da) (w 0x163425e855d0f99 0x152a3e6c1730b12 0x14416f47d9897a 0x76c28447db85c2))))) (q (q (q (q (w 0x15bc38447dd8b56 0x15bc3a547df8d96 0x15c438347e18daa 0x8f418e47e38dfe) (w 0x1f9e25585048fcb 0x1c223f4c4810b95 0x1cd23f5c5d10b9a 0x17343a547ed87ba)) (q (w 0x174c38447ef8b9e 0x17543a547f18e02 0x13323f8c7f10bae 0x63a3f9c19d09b2) (w 0x16242c68287037e 0x90c19047f583ea 0x5cc0bb82a28fef 0x15dc22487a70fea))) (q (q (w 0x1e9e0b1831f0646 0xa1420a813b01a5 0xeec02780848277 0xe241a547f58782) (w 0x1fe625083bb0662 0x1bca3fdc27f0545 0x1fe23fec5a10b4a 0x2ac09d47ff87a2)) (q (w 0x20060d382208157 0x2041df880380aa 0xbbc1768688900b 0x20262c985c6900f) (w 0x1d7a405c1d90441 0x1bf2406c68305f6 0x2046358880f8a3a 0x204e1978335099d)))) (q (q (q (w 0x8cc29581f30435 0x1ad400a481587ba 0x1a6400a48178d16 0xa0406946998e1e) (w 0x2066089867c81a7 0x206e25b84bd0a91 0x207604081d90439 0x14b240fc5150a4d)) (q (w 0x150413a48218376 0x8d410f48238506 0x97416f48258332 0x12f42c3482785fa) (w 0x9a415248298972 0xd9c296482b81ce 0x10c4362482d86c2 0x146c3a3482f8d72))) (q (q (w 0x1d32419c6bb1063 0x142241ac67d08da 0x15fa41bc1ef03f6 0xbec18948398aaa) (w 0xbd40e482c89077 0x20fe17086ec907b 0xb1a420c4370afd 0x10f42bf484384ae)) (q (w 0x211e12b8538908b 0x145a424c3c50781 0x18842ec484b8976 0x21360bd80010bd2) (w 0xf2427c4d10af9 0xbd43e9485186d2 0x176c2ec800090a7 0x176e128829c8bb3)))))) (q (q (q (q (q (w 0xf02422c2b91089 0x95c1624855805e 0x8740e182c890af 0x216e0f681e690b3) (w 0xa6242ec2230629 0xb9c189485f84a2 0x218e0c8829a90c3 0x1992432c223062d)) (q (w 0xc72433c2b3056a 0x60c0c28249061a 0x1bdc0e486c490d3 0x21b615c857e90d7) (w 0x142a437c3d90695 0x142a438c05100a6 0xc5a439c04d009e 0xbb41894875856a))) (q (q (w 0x21e612b829690ef 0x21ee37d82b50e45 0xae443ec0db0531 0x7bc0fa821c90ff) (w 0x220e0db821c9103 0x182a442c2e70629 0x155439a460b8c42 0x22261ee849c910f)) (q (w 0xb82445c4d10b01 0x944152486190c2 0x223e15c8708911b 0xd2a448c2f50ce5) (w 0x11141a54893881a 0x225e1ae834a912b 0x16c244cc5550a6d 0x2276293889b8a1a)))) (q (q (q (w 0x83244fc4070695 0x95c29d48a180de 0x229625384ec9147 0xeea3dbc3d70f6d) (w 0x16ac28148a787ba 0x195c32680149153 0x94c12a884c8c9b 0x5f60be801484a7)) (q (w 0xaaa12ac3e90695 0xe3c24f484d84d6 0xcfc1a284510946 0x22b613582e49157) (w 0xc7a457c2ff05c5 0x16d2458c32303ea 0xd8424f48b38aa6 0x45433d48b58942))) (q (q (w 0x173c2eb870a916f 0x22ee1ae83549173 0x11ee23d834508f9 0x152223ec26b0549) (w 0xbb418a48bd8826 0x1ab4035862e917f 0x230e087814a9183 0x52a422c56f1089)) (q (w 0x9ac2a848c581ba 0x97c15248c78b52 0x232e17782c69193 0x23360b283e50941) (w 0x116a467c56b0b8d 0xd6c26648d187ee 0x12ac2a448d386c6 0x235e08888c491ab))))) (q (q (q (q (w 0xc4a41dc5d11075 0xe5428b48d98baa 0x236e12485288a2f 0x14b2453c481114d) (w 0x106c24448dd89aa 0xc7a470c5bd11bf 0x47c22e48e382aa 0x111c220834a91cb)) (q (w 0x225621f889491cf 0x117212ac3e304a9 0x23a62d0836f0226 0x14b429381f70a2d) (w 0x23b61b784f291d7 0x67400a81cf031d 0x14541a541cf8352 0xb7a477c82d0a52))) (q (q (w 0x532478c283050e 0x4440a548f380da 0x23de2d485ca91eb 0x28404e801f007d) (w 0x165c233845c91f3 0x220e441822091f7 0x23f61e080290fe9 0x160247fc51d0b8d)) (q (w 0x9ac2a54901857e 0xa0c2c685689207 0xd7c1fd85490aa2 0x169c1aa88bb0682) (w 0x144c0c749058956 0x241a484c55f120f 0xd2c484854b04c2 0xfea483c1bb0b4e)))) (q (q (q (w 0xa0c2b4490b8d6a 0x242c486c5490aa2 0x6b4483834109b6 0x1a2c26384cf0376) (w 0x12ac2d386b50d7e 0x14141bc8377120a 0x169c35a86bf0a16 0x9c21bbc00b0956)) (q (w 0x15242a881df0abe 0x169c34584ab06ee 0x93419149058016 0x242e06f8424920f) (w 0xe92487c1130295 0x53a488c06d0796 0x1734363491380da 0x245e0728424922b))) (q (q (w 0xef248cc4670d8d 0x173c363491b87c2 0x247e2348488923b 0x1b1a490c0e50295) (w 0x77c45649238b2e 0x136426449258b4e 0x63c494c1a1124f 0xddc2a481d70abe)) (q (w 0x169c35f868b0956 0xdde21e848883af 0xc8a495c4670911 0xf2c246492d848e) (w 0x75e0eb8904925f 0x171a482c91d0d75 0x119c2d8491d8b2e 0x24ce23984889263))))))) (q (q (q (q (q (q (w 0x142c3c981f303c1 0xa9249ac5a70aa2 0x12ac49a49378166 0x24d634586b503ae) (w 0x166424089310d75 0x1b1c357891506f6 0x154c2ad87930d8a 0x24d427b85490aa2)) (q (w 0x14342d386b503ae 0x67c15441d7868a 0x24d618088e29263 0x171a303c607066d) (w 0x68c49349398b32 0xc42644927831e 0x249c0c189089277 0x169c25585490abe))) (q (q (w 0x75e35f868b03ae 0x172a484c5450545 0x75e0eb893d8b4e 0x121a49fc3c50915) (w 0x77c3c9494188ce 0x2516236866c9287 0xeea4a3c11f1195 0x121a4a4c3bf0056)) (q (w 0x10dc436494b878a 0x253e0b1831e929b 0xaa24a2c94511c9 0x250c0f04951805e) (w 0x3742124953809a 0x10a4224864f12ab 0x2566288834a92af 0x75e35f86b503ae)))) (q (q (q (w 0x252e23385cf1295 0x1222480c9010d61 0x148c191495b905e 0x257e05b82a492bb) (w 0x2586267802f0555 0x142a4b1c4dd0b19 0x684264496583c2 0x9842a5496789ba)) (q (w 0x180419b49698aba 0x132401883548c03 0xd4c267496b898e 0x25be08f82c892db) (w 0x13542c2497185de 0x142c4a983be92e7 0x12ac2d3801506f2 0x133c01483c092a7))) (q (q (w 0x254e255895306a6 0x133a4b2c37b12c9 0x25940018355035a 0x13640c7826104ca) (w 0x259625585a712d6 0x254c35d882f1295 0x144c35a868b1112 0x119c4ad494b8d8e)) (q (w 0x252c24086bb12a7 0x101c2a5897312ca 0xd2c1fc84050812 0x1a2c28985110d8e) (w 0x75c2d386b50d7e 0x10242c2494b8956 0x144426a88950696 0x1b1436385cf0d76))))) (q (q (q (q (w 0x1ad435f894b122a 0x119c22c41d783ae 0x256e087845a9297 0x1abc4b2c11f0595) (w 0x25de06d814a92eb 0x25e62ae82610a99 0x1532302c605066d 0xf9c295497b8aba)) (q (w 0x1224214858892fb 0xc7a4c0c55d12ff 0x10a42444983892e 0x23962d288e4930b) (w 0xdea4c3c0cb0831 0x2626282850300aa 0x262e250840d0945 0x263616681ef03c1))) (q (q (w 0x263e02a86b506f5 0x263c444c4811111 0x15241a2840f0826 0x63c0ea8974931f) (w 0x24342cb896b09ba 0x263c1a583730d8e 0x9440e186b50d7e 0x154428185490506)) (q (w 0x75c2d387e70956 0x254c36349758d16 0x169c25585490ab6 0xb124a9c9750d76) (w 0xc7435786b105de 0x13740c781ed03aa 0x9440e186bf0d16 0x24342cb896b0506)))) (q (q (q (w 0x1544c685490d8e 0xdcc34587e70aa2 0x1afc35a89530696 0x169c0eb84ab0a06) (w 0x254e26a85268d17 0x263c1a58387121a 0x1a2c48286b50d7e 0x169c25587e70a06)) (q (w 0x43c172468b83ae 0x2636089845a92eb 0x1b1c2cb898f8cda 0x264e15983169323) (w 0x2656152802d0545 0x9d2057c0af01a5 0x5cc0d640d382ee 0x9d625e8562835b))) (q (q (w 0x159a1fdc33307f5 0x5e42564563897a 0xd561978354895b 0x782139c17704e5) (w 0x5d40f141e182ea 0x79e0ba81e683c7 0xdea0f2c17503c9 0xccc1fe437b8662)) (q (w 0x159625e856487fb 0x15a2138c17704e1 0x5d40f44567897a 0xdf6198837c83d3) (w 0x208a1bfc33106fd 0x5d442d456982ee 0x216e19788ba9047 0x134a3f3c5a70fcd)))))) (q (q (q (q (q (w 0x12d42ac44d38962 0x22ee2eb848c8ab3 0x155a1b8c32906e1 0x5bc12d44b5896a) (w 0x9660b7825884b7 0x65a259c4b30a1d 0xc9c1a7416d82da 0x5c60b884a8832f)) (q (w 0x24c21a7c5d31089 0x5bc3ca44a981d2 0x143e2cc883c82df 0x12220e7c175039d) (w 0x166446545578bae 0x20f62ba89168f2b 0x1ffa3fcc4810ff1 0x174440447ff867e))) (q (q (w 0x232e219890a908b 0x249a48bc5750b8d 0x17740004927800e 0x62ef80008bbb) (w 0x5ea2efc5e902f5 0x17b40bd45e98bd6 0x17ae2ff833682f7 0x182219bc603066d)) (q (w 0x18842f845ed8c42 0x17a631185e88be3 0x18022f5c6230bd5 0x186419b45ff8c3e) (w 0x179e30685e6866f 0x18122eec60d0bb9 0x17ec2fb46018c1a 0x62fd80008bef)))) (q (q (q (w 0x520b9c1730029 0x5e400a41818302 0x5d60ba801482f3 0x520bbc1770029) (w 0x1a8c00a417f82fe 0x180e33580148bf7 0x52302c6a70029 0x18ac00a46098d42)) (q (w 0x1e003818e802b 0x63a006c00d031d 0x1a5c0c740118022 0x12bc1968170831f) (w 0x12b625b84ac82e3 0x63a0bcc33502f1 0x1c7c2fd418f8e32 0x180e33b86028bf7))) (q (q (w 0x1822302c7230c09 0x18dc00a46098e3a 0x18362e7892a802b 0x247230cc3470ffd) (w 0x15d4465461f8b9e 0x188e25d89268c43 0x10b621a842d0c01 0xfea21ac34d0775)) (q (w 0xa940d6462b817a 0xd5426781bb0cd7 0xfec00280b7017a 0x12044b5837b068a) (w 0x1f9c2818055127a 0x169c0eb868b0956 0x1c0bb46778d6a 0x47c4624697801a))))) (q (q (q (q (w 0x171a351c64f0d43 0x1440f246a78b42 0x232e17783148fff 0x1b12493c11f058d) (w 0xc3418f4931922a 0x1a8e0b186a2932f 0x24824ccc0df0845 0x101c45e499b8226)) (q (w 0x152c2048550917b 0x267e0728298933b 0x171a4d0c5190d4d 0x13c1be49a38a32) (w 0x171a4d2c3c10776 0x7dc42549a78f16 0xc4a4d4c5270a5a 0x11c09f49ab857e))) (q (q (w 0x38c0708000935b 0x268c36040e1829e 0x19b423688e481c7 0x156c4b949a382ba) (w 0x269a4d8c9a7135f 0x1adc28c89b1112a 0x1afc1a586770d82 0x26ce2e585910d6a)) (q (w 0x26a425f87b90a9d 0x104c1b683dd114e 0x45436382f5080e 0x45422e84750cda) (w 0x222423084750cda 0x1ee62c885c68a9f 0x26a426886a31201 0x1b143c583dd0942)))) (q (q (q (w 0x110444a86b90c9e 0x26cc2a78429081a 0x1ad435f834b0cee 0x172c2d486af0b22) (w 0x1a8e23688e88a9f 0x1ad435f89b10695 0x168424086b70a32 0x240633b86c10a9e)) (q (w 0xb1c36385af08b9 0x13b413586af023e 0x129c12889170d5a 0x101420785490a9a) (w 0x14641b785a11202 0x172424086b90d6e 0x1afc35a834b0a9e 0xfea2a7c6770d82))) (q (q (w 0x6ac15445af816e 0x26c62d089a69203 0xf944d9c15b0941 0xbec2db49b588ee) (w 0x25c435749b788da 0x168435384eb11ee 0x25c6432852a89d7 0x340088007102d)) (q (w 0x25ac28688a49373 0x1b02452c4d50a4e 0x14641b788a51362 0xf8c2e584810d6e) (w 0x1b042d0854f0d6a 0xafc2bf49b18cee 0x26f61f1854e9377 0x19b44dfc1131189)))))))) (q (q (q (q (q (q (q (w 0x27060b1815d0c9e 0x16844d384e70b6d 0x11dc33682f508c2 0x45423085a108ba) (w 0x1b042a784770cda 0x16a435786c70cee 0x13ac35849a79362 0x1b043c5845102c6)) (q (w 0x1b1c2a783450cee 0x17244de84a1093a 0x2512275c9a71362 0x1b042d0845102ae) (w 0x127425084eb0d8e 0xd1433b89a7137a 0x16a435785c90a9e 0x135447544eb9362))) (q (q (w 0x251635f84a10a9f 0x14b24d3c0650f11 0xbbc4e1c4d510ba 0x1adc4d383be938b) (w 0x271e360836d06de 0x271c4d189c50d61 0x1abc27589bd128a 0x26c42e485a90d8e)) (q (w 0x3940a744eb8cee 0x268e2ca85c6928b 0x26ba4d8c2e711b1 0x173436289bd887e) (w 0x1ad435f834b0d8e 0x153c36249c589d6 0x19dc35f86c70b9a 0x271e27589c507c6)))) (q (q (q (w 0x1b1248ac91509d5 0x1adc1b78915114a 0x1b0435a85cb0902 0xf8c2df85bb0cee) (w 0x1ae233bc4eb138a 0x1b1c2e886b11382 0x271c33b85c90942 0x13ae27589c507c6)) (q (w 0x263233bc59d11a1 0x118435c88a587ee 0x1b0c2ce84750cda 0x13ac35a86bf0696) (w 0x26362538536922b 0x193a4e2c59d08b5 0x14aa4e3c163137e 0x108a4e4c5b70a1a))) (q (q (w 0x273621b89cb81ba 0xc7a4e7c1570c9e 0xbec2da49d18602 0x274e2aa859d08da) (w 0x143428149d58d8a 0x27662b589ca93af 0x20e24edc02902e5 0x233a41cc2bf0ad6)) (q (w 0x147c4b549dd8b3a 0x1464360898d1312 0x14de2a985368d83 0x1b1c2aa86c113b9) (w 0x129435b86b907ee 0x15ac48a86b51112 0x13ac361859d0d8a 0xfdc21489d88d83))))) (q (q (q (q (w 0x193c27586c30d72 0x1afc1a586c10882 0x532360c6c50d6a 0x277e036898d8226) (w 0x5840ab862d0cda 0x278e21b864f13c3 0x27844f2c9cb0c9d 0x15ac4f0c3f713c6)) (q (w 0x185a4f1c8890d6e 0x7ac30bc4b30c02 0x17a430984d293cf 0x24544f186b893d3) (w 0x1b1a4f1c4eb0d86 0x193c4e086b11072 0x278c21484410d72 0x1ad435f834b0d82))) (q (q (w 0x1b0627586c30d8a 0xe8a41cc59b0b8d 0x18b21d1c51906de 0x1abc08f83ef11e6) (w 0x15ac07186b70b56 0x172424e86b70b22 0x1b0c48a86c50d82 0x18b648a888909d6)) (q (w 0x2762360c46d10a5 0x10a436286b907ee 0xd2c31684410c9e 0x13ac36186b50d7e) (w 0x214e46786c48c5b 0x245615f82ef11b1 0x270612182ff0641 0x24824ecc0dd029d)))) (q (q (q (w 0x144c29449e3821e 0x27b626a858c93d7 0x1ad435f834b087e 0x154c2c4462d8c5a) (w 0x27c62b886b893df 0x263a4f9c0d50295 0x1674316846108ee 0x263e27586c307ee)) (q (w 0x27d6089846d08b5 0x1ae44c783e30949 0x11b44c8498f8c5a 0x278435c49918cda) (w 0x1b0c362856b0d6e 0x11624c7c98f09d6 0x2b406849e18b3a 0x149a4fbc1470286))) (q (q (w 0xe541c787878f0e 0x27e62aa84290ad6 0x18b44fc83e30941 0x1e1a4fcc4eb0d86) (w 0x1e1e2aa856b0a22 0x18b44fc849501c6 0x10a42b5859d0d6e 0x1b1c36284eb0d86)) (q (w 0x1afc4dc49f9931e 0x11641cf84869373 0x167442949fb8b8e 0x6d60da84d290a7) (w 0x12ca269c3f713f5 0x7ae2d887d303d6 0xb82259c4d7098d 0x18540f549fd8506)))))) (q (q (q (q (q (w 0x1acc35e83c70bfe 0x1b1c2aa848b0a32 0x1b1442984390876 0x17fc1fa845893ff) (w 0xf241e381eb0c2a 0x121c2aa8519073e 0x1b1435986bd0d8e 0x7ae48c89ff10a6)) (q (w 0xf1e1af835b0a4d 0xf2629583630a51 0x24321fac24d0a59 0xd042ffc5a70956) (w 0x7ac36186bf03ae 0x38c41789fb07e6 0xcfc255898883af 0xe7435a85a70d16))) (q (q (w 0x38c4fd83f30d86 0x1e2c41781eb03ae 0x7ae255850283af 0x15ec2c0827b0ab1) (w 0x75e48c81d684f7 0x184c2bd81b50afd 0xd0434541b58bd6 0x172a2f5c6bf0bfe)) (q (w 0xd7c26446138b22 0x60c0d64615899e 0x7ac1c489888d17 0x9fc13946bd8956) (w 0x262617282e310a7 0x77c4fdc12305c5 0x75e49181d693ff 0x2792491c2550941)))) (q (q (q (w 0x12944f2c429088e 0x1aec35f86b504aa 0xd043c586b903ae 0x19b44e7839d13f2) (w 0xfdc36385550d82 0x75c35d86b90f16 0x47c4e24a018d8a 0x1ae41fb8a0108c2)) (q (w 0x19aa4e2c6af0d86 0x6dc01880b7017a 0x18543ba83fb0a5a 0xd0425585eb09ae) (w 0x1afc35a82550bd7 0x1aec4e284eb0682 0x19ae3c580e303ae 0x172a44ec4d71139))) (q (q (w 0x38c33589c58b56 0x125c4c7466b8f16 0x273c4c8498f93f2 0x1e2c0eb86bb0d8a) (w 0x22724c8c6b907ee 0x27944c884a508c2 0x19ac1fb898f07d2 0x1b141ce86c30aaa)) (q (w 0x1aec3c586b90d8e 0x17ac4d4466b83ae 0x13ac19f83e909ae 0x165c0eb86bb0cd6) (w 0x2ac08641d78d8e 0x26a2055c31f0216 0x53a2f5c33f09ae 0x9ac151466b81aa))))) (q (q (q (q (w 0x1e2e49f89c28d8b 0x132426380310359 0x263e087814c913b 0xd2a4c8c5110a05) (w 0x10a445d49c389be 0x279626d84c6939f 0x27e6263835d12d5 0x280622584430695)) (q (w 0x1d9a501c2830ac5 0x16321c7c40d071e 0x1444293476789be 0x281e08882c8940b) (w 0xb7c17180b904e5 0x282e4f681d69413 0x1622506c2690555 0x9741704a0f8ac2))) (q (q (w 0xa1c2b14a118606 0xd041a2862c9427 0x167426986b8942b 0x119c50584290d86) (w 0x28662148556942f 0x1b1c36189f1142d 0xbc42d49f18d76 0x286e26a81d6942f)) (q (w 0x2854502c2551409 0x27c435a86bf112a 0x38c50d8a0b03ae 0x1b0c2ce86b90ae2) (w 0x27c62ae858881c7 0x1e2a50ec9631139 0x14fc2c34a1f85de 0x17aa510c1d701c6)))) (q (q (q (w 0x120c2e54a2386c2 0xe7450d89f91442 0x47c47d4a1b8d6a 0x282e50d8a0a91f7) (w 0xb8250dc0e91201 0x9942a64a2184d6 0x18ac2a54a258aba 0xbfc18e4a278a92)) (q (w 0x28ae22287669453 0x75c50580e309d6 0x11641b6843481c7 0xfdc20f41d7883e) (w 0x282e1b9834a886b 0xf0a516c1f303c1 0x182c1b84a2f80f2 0x91429543718bfa))) (q (q (w 0x10cc4cc460b8a26 0x28c605a82e09333 0xa0c519c28705c1 0x107c00e8196946b) (w 0x47c0a8401d8846 0x107e02683be832f 0x264251bc3790a16 0x15543e9499186e6)) (q (w 0x180430d84b48fa7 0x224e1c488929473 0x16c413e84011471 0xdcc3b9427d8b6e) (w 0x1dce1c585268803 0x21ba51cc3730775 0xd14226486f87a6 0x8c01e4a3b867e))))))) (q (q (q (q (q (q (w 0x28fe143831e947b 0x90c29581fb0641 0x1dce3b989a89483 0xb92521c4d911b5) (w 0xd7c4d44a4584de 0xf6419f85a7134a 0x227e1c4889e87b3 0x27b2523c34d0849)) (q (w 0x292e2448a498852 0x20bc3064a4d8d76 0x20be36386bb149a 0x1062526c2510a79) (w 0x6ac4b64a4f8aca 0x6ac1a984cc94a3 0x20bc48c86ba94a7 0x24660db84cc905f))) (q (q (w 0x279252ac5530a75 0x6dc0d649e586a2 0x180430d827a94af 0x180626e858684f7) (w 0x1ae252cc3f70845 0xf0452dc06513b2 0x239c52ec35d0c9e 0x29863c982e094bf)) (q (w 0x12041e0835d08a1 0x1afc4178a150f6e 0x298e07186b70d6a 0x298c35c857112ad) (w 0xd341ae84eb0d86 0x28543db84810782 0x1afc07186b7105e 0x37452c49578d6a)))) (q (q (q (w 0x255a532c57114c7 0x12840ab864f14b6 0x28543db8481093a 0x1afc07186b7105e) (w 0x297c25149578d6a 0x12044ab84770c5a 0x1adc4178a150f6e 0x18b635a86bf01c6)) (q (w 0x11641fb88f70d85 0xdb435c88e50d5e 0x28543db8481077e 0x1ad435f80e30d6e) (w 0x296c3638597105e 0x118431681570c9e 0x75a316c82f12ae 0x10a435c83f70ae2))) (q (q (w 0x1edc24084a303af 0x38c35b882f142a 0x11b42c986b50d7e 0x1abe316866d0d8e) (w 0x28543db848103ad 0x1afc07186b7105e 0x1b1c23685930d6a 0x27520ebc62d0cda)) (q (w 0x1ae44e386b113da 0x19b441786af03ae 0x29720ebc6c70c5a 0x120423f849d088e) (w 0x38c35b8a150f6e 0xcfc31686b50d7e 0x20bc0eb86c309d6 0x75e1ae89a481c7))))) (q (q (q (q (w 0xd2a316c40f0b0d 0x12b44b5466d8826 0x1ad61fb89e08d5f 0x1ade1a583950a4d) (w 0xa72417c39512a5 0x1354263495784ae 0x27561e88894938f 0x13ac3278a630d85)) (q (w 0x10a42de84450892 0x24c407189050d72 0x104c509464f81c6 0x27b2482c589063e) (w 0x38e07189310c9e 0x161c327c40f0ac5 0x278614385869263 0x16d250ac38d00c1))) (q (q (w 0x2dc0b94a5b93de 0x119c3704a5d805a 0x1b6c28c86d094bf 0x299e233855694c7) (w 0x832534c92b0dc1 0x11cc2ab4a6b8386 0x29be15f86de94db 0x1b52538c1db05c9)) (q (w 0x10f43064a73891a 0x29de255850a94eb 0x87253cc2fb0dc1 0x1d40a64a7b90ba) (w 0xaf417b831294fb 0x89411385de857b 0x46408e85dc94ff 0x11dc23a834a9503)))) (q (q (q (w 0x155a542c49d1507 0x9fc1724a8788d2 0x343474a8985c6 0x1b42545c6d90022) (w 0x29e43374a8d925e 0x149c2aa889a951f 0x1b6436788950dbe 0x1b7419f85c30b7e)) (q (w 0x1b6c370835d0eea 0x2a461b383610a32 0x8fc24383cb0c5d 0x1ab42df8429105a) (w 0x2a4654886d50a3a 0x20b411f892f0c5d 0x16fc21484450daa 0x6d2497c51d0d5a))) (q (q (w 0x17142df847108de 0x111c4dd8650836b 0x8f436581b50daa 0x16fc21486d70d9a) (w 0x147435683570b8a 0x24bc36f85551522 0x1b6c3ba86dd0dc2 0x14b41b3835d0a32)) (q (w 0x295a0dac36106ce 0x149a1abc029042e 0x16fc4c2446f89ee 0x13dc265447194be) (w 0xeec296852706ae 0x1b72497c6d10902 0x24bc4d24a5794ca 0x11c436a84810ef6)))))) (q (q (q (q (q (w 0xd741b081b50da2 0x1b3c19f834106ce 0xe2c4d241b58db2 0x133c1ab852b125f) (w 0x2a4e1a289a49523 0xeec36784ad1521 0x1b6c28c86d10782 0x88c2df88ca9523)) (q (w 0x16a437086c90a56 0x14ac11e86cb0b96 0x2a44549834b0716 0x6d436c86cf0776) (w 0x1464368851b0d5a 0x16fc4954a918db6 0x2a56234845a9527 0x120436a8a930dc1))) (q (q (w 0x1b6c28c86d11522 0x1c5454a918852 0x239c4e58650952f 0x1b5436983f70f0e) (w 0x1b6436786df1526 0x2a442e285bf0852 0x225426a8a048f0f 0x272e36c86cf087e)) (q (w 0x1e1c4e5892b0da9 0x1b7454885bf0852 0x10142a447878dc2 0x147435649cb881e) (w 0x14ac3f386d10426 0x272c1a585111322 0x1e1c2d384ab099e 0x2a440da86d90d9e)))) (q (q (q (w 0x2a4611d83228f0f 0x87a549c0650299 0x47c4794a9980f6 0xf142df89409537) (w 0x1f7454d86c89283 0xf9c1c883870c5e 0x2a7628e86ad0f0e 0x125436a89410dc1)) (q (w 0x25062e587870852 0x10a4191849b14e5 0x14a224dc3c50b7e 0x134a539c4c709ea) (w 0x239c36a86d308ce 0x16fc21486d90d9e 0x126a269c5c50b86 0x126e28e86ad047a))) (q (q (w 0x1b7c24d89150d95 0x8fc1f8449b8ca2 0x126c26a843f14e6 0x1b8436486dd09a6) (w 0x1e1c4a085ab0b4e 0xd2c28e86ad073a 0x1b3c36c81b5153a 0x134e11f821c8937)) (q (w 0x232a48ac1db05c5 0x297c24349418452 0x295a243c5bf0852 0x11043698651127a) (w 0x1e1c21484810f6e 0x126c36886cf0db2 0x1e1c1e284868937 0x272a243c49b0daa))))) (q (q (q (q (w 0x1dbc364449b8956 0x29ce119821c94af 0xf142df84290919 0x1e1c54ec3dd0daa) (w 0x121c36d85190da2 0x1e1e04083c2890f 0x1b7254fc40507f5 0x2a741df4aa1886a)) (q (w 0x232c3704aa38102 0x2a9e23886d4954b 0x26a2551caa30902 0xde402a82210986) (w 0x20455183ab06ea 0x29a436a4375890e 0xde42df83bf0902 0x12ac5504a698db6))) (q (q (w 0x1b6c1a685c5146e 0x121c3698a690772 0x10a41ba86ad0a36 0x29a62d38aa0946f) (w 0xd342e28429146e 0x1ab4369851b0db6 0x2a8251bc48706ea 0xd342e284290936)) (q (w 0xf4c1a58a69090e 0x146c36d86d3146e 0x1b6436783750d5a 0xd340da85c50852) (w 0x10d43694375890e 0x121c1a685c50852 0x29a62d38a378dba 0xf4c28884bf0a4d)))) (q (q (q (w 0x2a862438a691322 0x239c36989550ca1 0x171421486d90d9e 0x28da4aac487069a) (w 0x2a841a58a690936 0x28de36786d9036a 0x208e10f88230441 0x19bc550c0651319)) (q (w 0x11342408477077e 0xd2c1ca838912a6 0x1b64367840d071e 0x29e418a4aa3836a) (w 0x1b8253cc52b0446 0x19bc53c850d136e 0x248c0b181570d96 0xd1451d84510902))) (q (q (w 0x170c2df86d90d9e 0x2a9a4dbcaa3036a 0x5124aac9b712aa 0x30c364866f0242) (w 0x113c50f82e705f6 0x16fc24284670f16 0x2a8c1ba868f036a 0x121c1a982391516)) (q (w 0xe641a286e10466 0x8f436589531352 0x2a744aa84d50a5a 0x28dc36d851b0d5a) (w 0x194403289d88187 0x1b542408449077e 0x254c4d4838b0186 0x1b4c54e895509aa))))))))) (q (q (q (q (q (q (q (q (w 0x281444a40c3946e 0xf142464375887e 0x10a4288895312ab 0x13541ba86d50b7e) (w 0x30c36885190db6 0x87a4dbc6cf0db2 0xfc61f88a37847e 0xfc44a984f90441)) (q (w 0xd544b5802b0062 0x1b3c26a8375136e 0x1b6c24381b50db2 0x1b4428e86ad0a32) (w 0x67426443f18186 0x76c55286c8936f 0x88c11e82210d96 0xd54295802b0062))) (q (q (w 0x6d42df85cb092a 0x1ab428c86db090e 0x1b4423886d50a3a 0x29a436d4a3b8186) (w 0x29a606186d10a32 0x87c11e89bb0d95 0x1b7401580310aaa 0x1b8424d83550ca2)) (q (w 0x28ec288834b11ce 0x1b7c23886d514d2 0x147436d86ad07e2 0x121c06186d10a32) (w 0x1b3c2df85c5036a 0x16ba061c4290db2 0xe1c1be41b5880a 0x14141c5837a87e3)))) (q (q (q (w 0x1b6454b44718a16 0x16be183831e890f 0x239a4ddc26f05c1 0x4840a04a3b936a) (w 0x29e62eb85c694d3 0x2a2e1848307090d 0x152a534c0c514d1 0x86a54bc2650aba)) (q (w 0xbf42434a9d833a 0x2e416f4aa385fe 0x15c452c4aa585c6 0x5040fc806094b3) (w 0x4542874aa7827e 0x2aa61b7845c8a1f 0x186c12d85990ab1 0x1d222acc2790bea))) (q (q (w 0x16642c986ed04d6 0x186e0c8820e8beb 0x133a29bc5370b09 0x9fc187486390c6) (w 0x2ab605a81769557 0x15442a4828304e1 0xfc61f883c0955f 0xaa2558c1d91311)) (q (w 0x64414e4ab3834e 0x5d40b98220956b 0x2ae60f98528956f 0x131c26781bb0359) (w 0x8a41f0863c9577 0x142c5168502957b 0x2afe3e28316945b 0x28a2560c8290ea9))))) (q (q (q (q (w 0xac2674ac38486 0x20b41a54ac58052 0x2b2626a84c8958f 0x2872565c2510589) (w 0x11d43db4acd8c5a 0x1941074acf8946 0x2b4e114831495a3 0x149a4acc82d12b1)) (q (w 0xe2c2854ad589be 0x23143124ad78a0a 0x2b6e4e58a2695b3 0x2b7603a806b0c71) (w 0x108a56fc075029d 0x2662570c0e50aea 0x44433c49998aea 0x144c2824ae38dd2))) (q (q (w 0x2b9e2ba891c95cb 0x11fa56dcadb0b11 0x2ba624e84a3025e 0x17ea575c0750df9) (w 0x2bb63a8800d000e 0x2bbe11a822f000d 0x1bc400680070d25 0x5d40b9821a95e3)) (q (w 0x2bce0c7800d000e 0x87410d804b13b5 0x2bc60088af093b7 0xb8c16e85a904e5) (w 0x2bde0c7817495eb 0x2bca57ccaa513b5 0x2be41714af38022 0x14ea57dc1cd15f3)))) (q (q (q (w 0x4434a4afd87ee 0x7340ec800715ff 0x3457f4b018e06 0x212a57fc703000e) (w 0x2c0e294852d0722 0x2c1617281ef05c1 0xd52583c3530065 0x12ac2674b098c2a)) (q (w 0x2c3625584c89617 0x208a587c40707f5 0xb8a588c22103a2 0x1a22589c1cd1102) (w 0xaaa58ac46708d2 0x10f43254b1782e6 0x9542964b198d0e 0x2c762d584709637))) (q (q (w 0xdda58fc91f0ce5 0x16a44dd437788e6 0x221e44387309377 0x792590cb150911) (w 0xbf418f4b238b56 0x5041cb8060964b 0x76c58e4b27827a 0x2ca60ed850a963b)) (q (w 0x2cae19f834108fd 0x22d241acb151069 0x129c27748b59656 0x16a405d854c89df) (w 0x6a410f49bb9376 0x1322596cac51657 0x2cbe2d585a9095a 0xf961f283eb0695)))))) (q (q (q (q (q (w 0x2cc6013802d043d 0x7445724b33955a 0x23c402882e0966b 0x2cde2e48283050e) (w 0xd0419c82550bd5 0x2cee4ce834a9673 0x127259ec4d50a51 0xfb41a54b3f84aa)) (q (w 0x2d0e23085b49683 0x2d161b3835d0ee9 0xfea5a3c4dd0991 0xd525a4c355000a) (w 0x9c25a5c37b0006 0x245a5a6c02f0552 0x135c1a54b4f8b32 0x14c0934b518a22))) (q (q (w 0x1d342e9876496a7 0x1ec438047ef8fde 0x10dc32947b19172 0x10dc32848b98dee) (w 0x10c45604b558dbe 0x10dc32e4b578e8a 0x10cc3a54b598862 0x196a5adcb590cca)) (q (w 0xc8a5aec737087a 0x2d743a04b5f846a 0xa0c1514b5b96b6 0x1d1c219866096c3) (w 0x198c219874896c7 0x2d9e026821a96cb 0xaa415180b501a5 0x1e5e0ee879696d3)))) (q (q (q (w 0x1eaa5b3cb67043d 0x2b723d5c33f11ce 0x25625b5c3dd07de 0x16345818587081e) (w 0x2db62d38ada92b3 0x2dbe5b482d10545 0x2dc60df81bb043d 0x2d6a5b9c4e11605)) (q (w 0x2bca5bac4290b1a 0x2ab25bbc4b7033a 0x2de617082e303b2 0x2dee1248243090d) (w 0xd2a5bec8c10299 0x91c2434b7f8ac2 0x1e3c2e34b818482 0xf25c2c5991707))) (q (q (w 0x4441634b878042 0x3240864b8985ea 0x2e3603a86d09717 0x171a5c7c0d502a1) (w 0x2e4e36d8b918a36 0x2e2a3c8c51b0f21 0xd142274b959402 0xcd42564b97867e)) (q (w 0x29761998a5c895b 0x145a50ac0491429 0x169c0f545178976 0x126e2d3849a83d7) (w 0x24b25ccc1550b5d 0x2d645ae4b9b82be 0x224e198889296b3 0x27fa44fc333113d))))) (q (q (q (q (w 0x174446549ff8b56 0x29162d48a4496bb 0x1a5a534c30314d1 0x16a454b46978022) (w 0x14ce2998558952f 0x10d22acc5cd0fa5 0x173415e44358ae2 0xf662e483d8857b)) (q (w 0x18623e9c4bb16a1 0x206c4864619868a 0xdc619483709037 0x2dca486c5751299) (w 0x6345ca494d8306 0x2dce2e688ce96a3 0x274a477c18b11dd 0x169c35e49d38b9a))) (q (q (w 0x2e562e885b48d7b 0x27724d5c5d31355 0x174c2464b9d8a32 0x2e862ea8970973f) (w 0x14da431c56f10c5 0x1407745378ae6 0x1541bd40ed81da 0x1a5a077c5030a0a)) (q (w 0x165c4fa4697831e 0x26ee13789ba93eb 0x250230cc4810c31 0x2c55849418ba2) (w 0x2dce2c98b729563 0x2732476c51911d9 0x175c46549cd8ada 0x287e2eb8a1e9197)))) (q (q (q (w 0x20e23c5c5d70f15 0x1bc457848398ae2 0x26742b3854a95e3 0x2e9617d8b949747) (w 0x1dd4255893b06a9 0x2d9c0f981e69277 0x4c34a4ba78436 0x64410f4ba9801e)) (q (w 0x2eb61c3837a9757 0x3ba5d7c27f0549 0x12dc5d8c3470976 0x2ed6440831c9767) (w 0x2ede25c84bb0a51 0xaa25dcc3b1099d 0x2ec2a84bbb804e 0xefc1b6845e977b))) (q (q (w 0x140628084ac977f 0x7825e0c8bd144d 0x2f0e282850300aa 0x7ac02a81ed03c1) (w 0x105c0684bc58fce 0x2f1e26a8586882f 0xa925e4c25f0545 0xa8a5e5c5870506)) (q (w 0x4455b4bcd84c2 0x63c577800d156f 0x1812577c22f046a 0x2f3e003800d0022) (w 0x2c242674bd18eaa 0x1d2452c87369613 0x2f562aa874297a7 0xe644d44bd78e7e))))))) (q (q (q (q (q (q (w 0x148c2814bd98a4e 0x2f761b784f097b7 0x1f925efc1d10435 0x2d543694be18602) (w 0x2a8e55187e496ab 0x2f8e1f083dd02d1 0x2c0a04dc07f0135 0xbf45794be58376)) (q (w 0x2fa63f28be785fe 0x103c5094beb8332 0x138418e858d0b0e 0x2c8c1704a138492) (w 0x2c8e00580b305ba 0x62441387ff05c1 0x92418e4bed85fa 0x2fc649b812497df))) (q (q (w 0x15625f9c4f90a51 0x12644104bf588da 0x222e445852c97ef 0x1b125fcc5a905bd) (w 0x11b433b4bfb8342 0x15543ac4bfd8226 0x2bb25ffc7550ea2 0x4430287b30aaa)) (q (w 0x2ffe5ff8007001a 0x1c006801102f1 0x97434b4c01896e 0x301600881729807) (w 0x30260c78c07801a 0xc72605c22f1451 0x14c0924c0d846a 0x2be2607caa505c6)))) (q (q (q (w 0x300a608c5ab03b6 0x304e17282e3060a 0x305612082471805 0xa925fcc26b17f1) (w 0x305e13586c5005a 0x67c60ccc030549 0x2d6c244419f805a 0x307660182a29837)) (q (w 0x296260fc5ab0a09 0xa45dd4c21886e 0xd8c1b0858c9777 0x308e22480ea86c7) (w 0x3096135825d0ac5 0x24de134893705b9 0xa8a613c8730ef9 0x6846014c29834e))) (q (q (w 0x3aa615c2a50552 0x24c42c64c2d81fa 0x13744988962985f 0x30c611a8a9c9263) (w 0x2aa619c4310911 0x58c191849f037a 0x30de0b18322986b 0x30e62d48a331205)) (q (w 0x135450e8acd112d 0x30ee2aa8ba4959b 0x197c00680110c99 0x182232fc65f000e) (w 0x1d3c008800d000e 0x30fe0e68aa4987b 0x3106008800702e9 0x1a62621cc011745))))) (q (q (q (q (w 0x1cb4008800d000e 0x311e26a889c988b 0x1caa624c06b041d 0x168c1644c4b86de) (w 0x210e2cf8842989b 0x196a472c36f11c9 0x1a7a627c0e501b6 0x31460068011000e)) (q (w 0x51c0a0804500c1 0x31562b9887898a7 0x1baa62bc1130ce1 0x1b4a62cc65301ba) (w 0x316e627865101ba 0x314262ec00d0029 0x445764c518e8a 0x3186035898c98bf))) (q (q (w 0x532631c43714c9 0x319e08f8c6580d6 0x1dae28d81c90ed5 0x23aa634c3e10a59) (w 0x4c093446f88de 0x2b4c31e4c6b801e 0x31be072829a98db 0x2fe2638c9210e6d)) (q (w 0xd340194c7383aa 0x31d615983128067 0x5ca63bc19f0551 0xa1c0c48b371646) (w 0xa0c15182a5005a 0x31ee03a820e98f3 0x3543b74c7d8a3a 0x1bb414182a518ff)))) (q (q (q (w 0x1d32640c71718f2 0x20640a54c838b2e 0x47c41f4c8591c6 0x11e241fc5c9021e) (w 0x321e0a0813d00ba 0x1b54141883f18e1 0x1d2241fc2871902 0x53a638c74d1012)) (q (w 0x322631e8c8180d6 0x1872451c3f71145 0x9e412c84b50bee 0x15cc2ba873e84b3) (w 0x147428d872e896b 0x11dc38988e68bef 0xc8230ec73b0cf6 0xcf440d423b8476))) (q (q (w 0x1532645c3350666 0x9041904c8d84d6 0x7f40fb809c8483 0x32460cd821e991f) (w 0x88c0ae8b5d0dfd 0xd7c1ae852d0946 0x1d02649c8a70902 0x16e42e685530b1e)) (q (w 0x324c33d82f50b6e 0x11841e3850d0b32 0xd2c1af835d167e 0x1c4c12a8481114e) (w 0x2f5c2be458f8e76 0x54c41d867a8b73 0x32560fd8af89927 0x325e11882370d39)))))) (q (q (q (q (q (w 0x25b264cc53116d1 0x98c170496d8352 0x6e00d816c9937 0x5b615b82af0bc1) (w 0xb82157c1210f49 0x2f5c42342b78242 0x17863a185990e7e 0x41a423c4ab0969)) (q (w 0x55433d4c9d81d2 0x3286040821c993f 0x2272651cac51611 0x20c4114ca5836e) (w 0x15e62bc8312994f 0x15e62bc85c10b69 0x25ba654cbd70a71 0x1762655c2ef0b32))) (q (q (w 0x88c5ae411b8236 0x32be2248588995b 0x2d1a658c8570e7d 0x32ce2558b47833a) (w 0x32d617785d10625 0x2c0a65bc7d30a55 0x14aa65ccb3d03e6 0x8cc34e4cbb87de)) (q (w 0xdb447d4cbd8472 0x14441b9850891f7 0x249e2cc8926997f 0x128a660c4670f15) (w 0x28ec661c48107be 0x11d41f24a3b8902 0x239c662c4a3093e 0x330439b4cc7936a)))) (q (q (q (w 0x11244f64cc985de 0xacc32d8cc91997 0x1bfc3698cb50f8a 0xfea666c6eb1993) (w 0x32d2667c551133a 0x269c42c4cd1856a 0x1bac08f8599047a 0x316c3b74cd3999a)) (q (w 0xc8466bc15519ab 0xb9c17a867b047a 0x333666686eb19a6 0x1a72669c9bd04a9) (w 0x1e6432d4cd98612 0x3376143830c99b7 0xc8a66fc3dd11b9 0x2d6c4364ce182ba))) (q (q (w 0x33661838cd890db 0x1cf2671c15d063d 0xa441894ce58a32 0x28044d7834a8523) (w 0x339e46e83e707da 0x2e22674c3d111cd 0x9fc3f24b898b32 0x1cdc2eb885c99d7)) (q (w 0x87c1dc84ce90bb 0x33be479872899db 0x41c081802310a1 0x175c18a4851850a) (w 0x33ce3db849c99e3 0xa222f8c5f10bbd 0x28042c64cf58192 0x33e626f8b1a99ef))))) (q (q (q (q (w 0x127a666cccd0e85 0xf9267dc923087e 0x33f624f84a10882 0x25da67fc5a30b8d) (w 0xa5416249778222 0x23ba680c20b058b 0x25642c688ef881e 0x1cec26a8b3d178e)) (q (w 0x33243a14d038e26 0x34162d387e89993 0xdd44a984f51439 0x135439483dd0fd2) (w 0x1cec28d851d0e7a 0x1baa683c6b90e26 0x26f458d4cc99992 0x3426389873b09aa))) (q (q (w 0x12ac3ba89911599 0x14441f38952959b 0x1cec26a858d1402 0x16646804d0b8e26) (w 0x20b41ca834a9a03 0x16645034d0d8a56 0x152c51f8ba29a1f 0x19ea51fc4ab0b4e)) (q (w 0x34463a18d0f19ae 0x28fe2cc8acb147d 0x1cf43a18cc90dd6 0x32c466686b90a36) (w 0x1bac2cc86d31a22 0x29da565c7431992 0x23ee47d8a778b4e 0x21e439f4d118e86)))) (q (q (q (w 0x70c10285c51a22 0x1cdc37586d31596 0x333435c851b0e7a 0x554687867a840b) (w 0x1bac51f874290f3 0x32c435c851b0e7a 0x1bac3a185990da6 0x1d0c43c8ccd1992)) (q (w 0xae432d8cc90dd6 0x21e63698741040a 0x18440b88d110bc1 0x21e40e181c502da) (w 0x1b4c34d8739040a 0x1cf42e287370dd6 0x1d0466686b90a36 0x335c173831e82db))) (q (q (w 0x1d0c0b682f50cf6 0x2b320b6c6eb1992 0x93463442058b4e 0xb9c4718cda8bc3) (w 0x2e2433d86b900d6 0x1cfc12b85e10c76 0x1cec389873d040a 0x95c49387430da6)) (q (w 0x5b426a82050e7e 0x146c28e873d0e52 0x1b4c37587130e76 0x1d0c6648ccd0d72) (w 0x1cdc2e78b8482db 0x18460b686eb0e86 0x1d0c2e789390dd5 0x1664162821090f3)))))))) (q (q (q (q (q (q (q (w 0x135463442c58e86 0x34043948223147f 0xb1403a806b0c76 0x1bac3a18ccd0d72) (w 0x46a162c6d310f2 0x64c2ef82cb022e 0x8440ca8117852a 0x1ae434d87390e22)) (q (w 0xbc417986d30b32 0x82c111831a8237 0x1ce438881168417 0x82c03985990d36) (w 0x46c035863b02b2 0xbd417982f10cf6 0x1b4c43c82c505ce 0x1bac3a18ccd0d72))) (q (q (w 0x173c49c41179992 0x46e37587370e86 0xd2c26d8b451439 0x211c5b6855b15ae) (w 0x72439e85a70236 0x1c4c39d81170386 0x333435c86d30dd6 0x12d42e341178e6e)) (q (w 0x173c0b68611022e 0x1d0c2cc86d30e6e 0x23f426541178dd6 0x93426b835108de) (w 0x11dc68684510b1e 0x262c25184a10c3a 0x1c4c39d867b02ba 0x1ca41ee84810e86)))) (q (q (q (w 0x210a08dc6b90a3a 0x46c0b6c2f50222 0x3414683873f0e86 0x146c28e873d0e52) (w 0xb2208dc6b90da6 0x46c49c420b8b32 0x1d042e6878f199a 0x45c66486eb0e86)) (q (w 0xb162e68938852b 0x834178c2231a11 0x330c4da889485e7 0x1ac394863b0902) (w 0x19ec0ae82f300ea 0x1c4c39d82c905ea 0x83a179c11f0b32 0x64c12942f185e2))) (q (q (w 0x64e0e281c7032a 0xbc20cac1650645 0x1a6c39c87110326 0x316a0c9c9270da6) (w 0x64c1738151129e 0x46c14a82f3023e 0x1bac3a18cc9022e 0x330a0c9cccd0d72)) (q (w 0x12040b28401112a 0x1d403587290c76 0x716389873b00ca 0xbcc0e4873d0326) (w 0x46c3a186b9052a 0x1bac6668cc9022e 0x12d416287428327 0x1d0c2cc8964838f))))) (q (q (q (q (w 0x94e39f86d304ae 0x1e2214ac4810f45 0x1b4c0e38741038a 0x46c12981c90e7a) (w 0x1bac08b81930d72 0x225208bccc9199a 0x46e25084a308ee 0x17720c9c0750421)) (q (w 0x26ca0e2c07300e2 0x103468641c787de 0x94e1ee852c8423 0x1562162c2e71085) (w 0x87a178c73f08ce 0x269c0d382f3995a 0x32ac0e18a7a8803 0x1cdc37582ef0bae))) (q (q (w 0x2c22237c6eb134e 0x15e42e3458f8956 0x23ea30ec4670c23 0x32ac28d873d0386) (w 0x11bc30e86b90dd6 0xbbc2cc87370bae 0x11be3a086eb0e86 0xbc200fc01f0211)) (q (w 0xbbc39b874108de 0x1422178c6eb0e86 0x7dc284446f83a2 0x14544e1461d83da) (w 0x2d023d1c52b0a5a 0x23ee3d1887987ce 0x249e12582450d39 0x1bac3a182ef10b9)))) (q (q (q (w 0x24e602d809c90bb 0x2acc1518b671665 0x1bfa4e1c1a71367 0x1bfc1788d0310ba) (w 0x2176467873e85e3 0xa9250ec1991365 0x15ac39f4acb93e6 0x171c28e8728959b)) (q (w 0x135c1f6852c9667 0x2d064c2858c87db 0x112e26d844b0b19 0x2d745c2c2231385) (w 0x1bfc37587430e26 0x332635c8cb1822e 0x1ca453ec11f14f9 0x169c37582f10fd2))) (q (q (w 0x335e08f86ea999b 0x335c0e482ef0415 0x1bfc3758ccd0e7a 0x1f4a105c7431992) (w 0x14ac29681611316 0x18ec15f83ef0cb6 0x2d744a083130446 0x250617785d10e26)) (q (w 0x15ac4a084811665 0x25062cc85d10e7e 0x15ac4a08b910e79 0x1664178820b0e7e) (w 0x1bfc37587430ba2 0x1632105ccc90e82 0x1cec26a894186ea 0x82c1788cc98e26)))))) (q (q (q (q (q (w 0x1ae40e48caa8417 0x1d0c37f86eb1962 0xdea105c20b0e7a 0x6645b442f1809e) (w 0x333644a849e9963 0x46a66bc16119f9 0xc2a66dc47504aa 0x13c30e4cfd8192)) (q (w 0x61442882a09a03 0x256429442a184fe 0x1d6c28c873090a3 0x15b42b8876092b3) (w 0x1b8415a8c6e9a0b 0x1d92683c4670e16 0x12246838d0988ce 0x341e10f81910f1a))) (q (q (w 0x422430c5c910c1 0x6745e74d0d8046 0x8740e6821f0606 0x176e0c885da9a1f) (w 0xb8409081a90c09 0x1f2c0728d0f0bb6 0x764683843116ae 0x1ec42e4821f043a)) (q (w 0x24aa2edc16b0f1a 0xc142434d0f8f62 0x7345814d118606 0x343c4a286e09a27) (w 0x251436f4d1580ca 0xac4115817a9a2f 0xab61898315055a 0x19468a89450f95)))) (q (q (q (w 0x8a443a42b18bb6 0x346603589449a2b 0x1f2a68dc60d0dc2 0x34760718d1b1a32) (w 0x21d437042b18562 0x88c3068d1f8e16 0x348449587649a43 0x408c89209a43)) (q (w 0x624583cd0c0e 0x2514033806908ce 0x1c843a986a50eca 0x10c4217842b0f96) (w 0xac63d882b11a42 0x348e00481a51365 0x9ec2f683f70039 0x14b426884630bfa))) (q (q (w 0xf141e583cf0706 0x1eec3b28489091a 0x1ec449587250eae 0x9ee0ec89fa803b) (w 0xf2e44283838b92 0x1dfc49587b30e16 0x3821e7c2231056 0x7b460940418082)) (q (w 0x2962070c5c9049e 0x1b14154876301aa 0x1ecc09180e1036e 0x20ac68787591436) (w 0x763d8801d079e 0x6640ec81231825 0x172469189b30c0a 0x10c1b843cf8e46))))) (q (q (q (q (w 0x171c22c845b0a36 0x143413e857107ee 0x122c1e283cd0a56 0x120c1ce84670b2e) (w 0x1d4c390842b085e 0xf3c07180438862 0x181213ec43116ae 0x88c415877f0796)) (q (w 0xf2e1fb895a86e3 0x305c254876101c2 0x384020860481c3 0x165c24583cd0c0e) (w 0x1d4c390882b08ce 0xdc4071806b0d4a 0x38613e80418e12 0x10bc2158b570eca))) (q (q (w 0xac4415801d0862 0x122213ec7b102d6 0x26c417042b1906a 0x248414c810f04a2) (w 0x172431782b501ca 0x18321b8c56d0c66 0x192432383cf8862 0x191a13ec27d08c7)) (q (w 0x3458b437186e2 0x300c0c78011000e 0x304c0f881448bdb 0x31a2303c3050b92) (w 0x7bc187495b89b2 0x17244d8c2e105ca 0x1a1c4cd86de93f7 0x19cc2188932962f)))) (q (q (q (w 0x1a22687c70b0e12 0xf3c692c6e11336 0x9f40a98b171a4f 0xa9416b821c9a53) (w 0x52c0a680d500ca 0x20d42ab4d2b821e 0x29ea696c4310aaf 0x181417d81d900ee)) (q (w 0x1dfc69687650d0e 0xa9203bc82b0f62 0x1ec41584d2d8cd6 0x7cc1714d2f8862) (w 0x146c41c4d3183f6 0x20dc1bc84829073 0x17240ef82e3061e 0x34d628d89a29a67))) (q (q (w 0x305c0b989250eba 0x1d9439180e30d8a 0x1d7428d8844924b 0xb94074817303be) (w 0x20ac2e482a3054a 0x20e43ae48458e46 0x97450d86051a66 0x1ec44928761108a)) (q (w 0x1d9403b80e31056 0x1cca422c1531a5e 0x13403a84c51236 0x34b40b98c3900aa) (w 0x1b1460b89fb05ca 0x17244228d0504d6 0x1c8c03b80e31056 0x2b2a03bc1531a5e))))))) (q (q (q (q (q (q (w 0x1d82422c10f04d6 0x1dc422891b97fa 0x54c69787650d0e 0x54c3d88d291a1e) (w 0x217c430407784fa 0x1f3c4f187d101ca 0x9f638087b10daa 0xc1462881a10545)) (q (w 0x217e2e482e10606 0x17d412887d115f9 0x217c13587490aaa 0x69c58448618e96) (w 0x1d242aa8afc924b 0xa9460b82511873 0x48434f859701d2 0x1f4413e88610246))) (q (q (w 0x343e03b874d0e96 0x5aa3e7c7cf1075 0x1f3c33e4d0f9a1e 0x1d1a3e7c74d0e02) (w 0x7640ef88331346 0xb9415280e90302 0x1c5c3d885c913f6 0x30e2694c82b0e9a)) (q (w 0x30e6128826b0bea 0x2b2a694c74d1a52 0x1d3461c8d37821e 0x54c3e78c399a52) (w 0x1dc3e8874b1a1e 0x22cc50c858880ef 0x109a694c4671a1f 0x34a269cc3270656)))) (q (q (q (w 0xb841738d298b2e 0x13842964d3b8b92 0x158c2a28c469a7b 0x51407f80cb0b12) (w 0x2caa69fc1cd03e2 0x34a403b4b2b8106 0x26144b14d298f62 0x1ec434b84671a83)) (q (w 0xef26a1c0771052 0x291e4a28065148e 0x18421483930906 0x5142c48a15008e) (w 0x1dc6a180c90506 0x172417382e302a6 0x60c69f4d4381ca 0x1dc69d8d430312))) (q (q (w 0x34a417382e30f62 0x30c4b14d3f8b92 0x35160ed894c9a87 0x18326a3cd430b8d) (w 0x2e4c0714d498852 0xa0c34b81cd03aa 0x34fc6a38d490b12 0x165c69482e705c6)) (q (w 0x20a43d885c91a76 0x8c2674b9380ee 0x8e1398545004a 0x8c16f81cd16f9) (w 0x8e08785c9090e 0x8c2ae88d10db9 0x52c06a8109006e 0x119c2cb8d490b12))))) (q (q (q (q (w 0x4ac09689e30d1e 0x2e4c08781230242 0x38a011c07702a6 0x106c0a540258a36) (w 0x43c233812d8912 0x121c50c89628837 0x68c2664b7d860a 0x121c34784dd06a6)) (q (w 0x3fc0a281f1008e 0x9bc5be82e313da 0x68e23385c904ca 0x68c170830316f9) (w 0x106c2e4848308ce 0x8c2ba85710dba 0x1d7a011c0770f62 0x7340ea80e30a36))) (q (q (w 0x106e4f186e08347 0x19403588830d8d 0xb8c1828697128a 0x291a363c7590b92) (w 0x11c50a80610726 0x258c21480ff028a 0x54c3ac81a30d2e 0x171c16680e50aea)) (q (w 0x15d40a986490d8e 0x291e68c80e28347 0x16843af86c703b6 0x68e0a986490346) (w 0x16241fb842915c1 0x68c13282830ec6 0x1a454082ac8347 0xb8417389451242)))) (q (q (q (w 0x1c942e484830346 0x54c32486a90eae 0x1dc011841b0dc2 0x8cc60140238f62) (w 0x38c1548d2b0332 0x5340a5806b01aa 0x17ea0d1c10f1052 0xaa2156c5711436)) (q (w 0x183407484291a1a 0x2b2c41581a3002a 0x54c08781230256 0x6ec3038c028257) (w 0x161c07e80ff0552 0x1a20dc8290b12 0x512363c4a90c0e 0x2b862e482e3008e))) (q (q (w 0xc145c9c4e11805 0x1b1c0bb8ae195c2 0x193c19e80cb0b1a 0x9ac12e841b184a) (w 0x2bda686c82b1052 0x3a42c681bb001a 0xa8c181830501fa 0x343417282e1054a)) (q (w 0x20ac41485c90256 0x1632095c02300ee 0x68c1524af78376 0x20ac09187b301d2) (w 0x1b1c57087b29a1b 0x309432780cb0b1a 0x20a4135825d0836 0x2bdc35546c79056)))))) (q (q (q (q (q (w 0xa8c181830501fa 0x343436382e1054a 0x54c011812b0c92 0x2ba011c0770b92) (w 0x4ae2c481090ab6 0x1b1e2ba85710db9 0xe6a570c0b90249 0xec049834b1136)) (q (w 0x162409585530ab6 0x165c4c2800f1052 0xa0c5e3409384e6 0x3c441a80930257) (w 0x2b840018053008a 0x8c0b587b10172 0x165c2da409380ee 0x226e2e4854d0aa6))) (q (q (w 0x24843378bfd0db9 0x2a7c2a1858895c3 0x2b842e48ccf1136 0x2ec44d4af7821e) (w 0x43c41a8ae115ee 0x1ec42e482df05ce 0x20a40f688fa9137 0xe44c2810895ef)) (q (w 0x4c4148af70022 0x2b842e4854d0ab6 0x49405d80b3015a 0x2b6028810f106a) (w 0x343a57bc2fb0cf1 0x13844284d0d85f6 0x226a695c24b1a53 0x2a7a056c7b1015a)))) (q (q (q (w 0x16245708a250176 0x226e08785c911e2 0x49405d8a2515c1 0x43c2e4889b00a2) (w 0x5ac03b8093015a 0x248437040938046 0x24e0878093015b 0x226e28d87e70d05)) (q (w 0x19444080e30b8e 0xb8c18781fb128a 0x180a187c5750b92 0x71400b80e303b2) (w 0x19d42ef817b0bb2 0x1a0a00bc6690cfe 0x7160ea81cd004a 0x251417c82f7002d))) (q (q (w 0x20a434b8d0f035e 0x5c0e285c6802f 0x15d4132826f061e 0x26044fd811d0232) (w 0x16242a98b94802f 0x343400b430f8852 0x248441a87b10b2e 0x19a62ba853a802f)) (q (w 0x19a41288a3313f5 0x296421485890aa6 0x34342e4868507ee 0x20d400b859701ca) (w 0x1dc01180930f62 0x171c0618a5a802f 0x11cc17d8113025a 0x5c3d885970cde))))) (q (q (q (q (w 0x267a00bc02300ee 0x7d459e40938aea 0x5c692467f83f6 0x234434240178046) (w 0x28ce17382fb17f2 0x171a570c2030629 0x134c0718ae111be 0x144519814b029a)) (q (w 0x43c41a81250096 0x134e3d8816b1056 0x20a40e28d411805 0x9ac34285710b8e) (w 0xb9c17d82e305c2 0x3f44f841c58b92 0x237e13589fb054a 0x16220e2c1c50f15))) (q (q (w 0xb84152828701fa 0x7124fdc5c913f6 0x165c26987b1106a 0x9ac1e58762838b) (w 0x16743b143cb906a 0x34dc13583cb09a7 0x229434443cb838a 0x237c3b188351467)) (q (w 0x8c00b81c50796 0x237c3b1859d00ee 0x8c00b81c50796 0x8e4648401780ee) (w 0x38a011cb010106 0x18cc01181c59902 0x38a011c6cb01ca 0x250c1c187051722)))) (q (q (q (w 0xb8c01186951752 0x3944c088c30b92 0x8e13787c10d96 0x19403588830d61) (w 0xc141668aff128a 0x1b2c31989810046 0x4240e0803c8047 0xd040658005016a)) (q (w 0x1634141856304e6 0x1c1c52c84290b12 0x3943d884830046 0x8e38584670d96) (w 0x1ac45b888b30b0d 0x1b2c4a2806500d6 0xc0c1828aff08ce 0x172401182e105ce))) (q (q (w 0x18cc36580e51186 0x54c2cb87b10e16 0x4260b580238e16 0x7060718aeb029d) (w 0x8c1e5c99b0ce5 0x8e00b80770d96 0xfdc0d18a550835 0x94413587070fc6)) (q (w 0x2cdc3038afe8347 0x162434a81bb0246 0x3f407c80e90b1a 0x20ac38182a50546) (w 0x1c1c2c981a301f3 0x1dc0b580f904d6 0x5c31980230e16 0x9ac452870681f3)))))))))) (q (q (q (q (w 0x1c2c0a9867308e6 0x106e06a88c28347 0x68c303c2a513f6 0x8c07c859702a6) (w 0x5e03b80170e16 0x1aea011c0830441 0x320435d40f99a32 0xc144418c508347)) (q (w 0x68c1c181d90102 0x3f4019883c8d77 0x6f45b8858d0852 0x2c4c6288c910336) (w 0x1aec34f80f90106 0x3942e4826504de 0xe4c1a983bc8067 0x20c0a28a1500c2))) (q (q (w 0x1a7c0c483030192 0x194441419b84e6 0x2a941828c51128a 0xe644a941bd8b92) (w 0x7340a280610726 0x30413181bd059a 0x38c55886d50336 0x172424180331a32)) (q (w 0x1b544f186d50c7a 0x135411c8b028067 0x2b4c07181db0337 0xb9c181830518a2) (w 0x172446182e505c2 0x1ec40b580e50066 0x18f436a870100ee 0x266c33e4033802e)))) (w 0x1b540198153037b 0x33802e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11693128267951996128839837011366879807363113631750),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,4543811938973499925357349646901335),(13,1324083581899038743),(14,22655773365655007220588643691053355210917458665489),(15,7969682573058819350663),(17,932341341542989959),(18,11677851755),(25,4543811938973499925368895056322647),(32,835852151640963734831034449683895884794319786526106871498817678147601),(33,337597330892866068598498226151662383652881),(59,614085967559559686401807294551),(73,47832514355250),(77,62871780364736984255660168),(85,8154433764212744593544),(86,100063880339482),(87,116560246309013),(97,119309226336310),(105,1089973376486105234),(112,56093088371963558354529617018165604478287940481787358142602507255229488627729),(113,1425454),(118,12215058583),(119,9224435015574619799756),(124,8264925024139438645265),(132,2776747707273948810177477944573409637905915968),(139,12483739734),(141,616563056637872157411526312093),(149,16711590067),(150,4722902464557790978074),(157,121508719665298),(182,563013179299782685),(183,282280554095039643588122443794),(184,23757406307),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(201,495439392874512422),(202,123708011577489),(203,3959603214),(205,1121524961821163689),(207,8412557571358731853959),(209,1008901980485238801),(214,819750800968704134),(218,14564352151),(222,1008892084881121335),(224,927847088032055318),(226,11677122577),(227,1013431976714281105),(231,68915929865478613935382674),(235,70730351779220016003121353),(240,837765199746654346),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,1053944579064422538),(245,133606502392010),(258,5050921701201310848920659305087150),(261,12886425686),(264,8412710712440176263344),(285,869298093920878737),(288,869298093786661009),(297,127558450012336),(298,1026944424327389378),(300,36272091640008663909163026),(301,11289920815357093109778),(312,837769598330101906),(313,1089971177462849682),(314,136355885498580),(317,9224218816400803995787),(318,614085967559559686403216113751),(328,4722902446963457187863),(330,123709555335328),(336,57128497300361709953925264),(342,73146764284147059364126807),(343,6899789433930282745942),(344,1008892087028686936),(347,9224218816401005322387),(350,68727597441077),(354,851243555451494426),(376,113263389532303),(377,6457108101410201280571),(391,75260244506518831560663100),(411,14794739153262386675778),(423,544999333096251417),(426,113263121064070),(427,100067437764751),(433,16711819465),(440,614085664184384129426464104464),(442,75264303285685782591512770),(443,4722929499350029803545),(445,113263389532298),(446,128656552321162),(447,128656686538890),(449,8228094636420488208523),(455,1026942225639678146),(465,58829241442374),(483,15839338695),(484,15839338672),(485,864776896201097271),(487,68727597703255),(492,138005018435785),(498,8412728724089973784721),(502,13490323601),(504,70730351734181270345859210),(506,127557309046929),(509,14228807826),(510,16242073746),(512,824254947465371707),(523,1103480874954039442),(525,1269911),(527,8191291231262544846987),(534,122408203798455938494070850),(538,63227824889926),(549,16711753881),(561,1116971878935355408),(567,9224435015573008933037),(568,9224430507025847632010),(573,15034196124),(574,133603213631638),(579,819754099772031030),(589,133606435135701),(596,100616656593031),(598,16242262243),(601,15168250054),(602,16241319991),(617,16241361019),(629,1094498417932353582),(631,8375371309099063795754),(640,138004951490731),(647,563008781253206045),(651,130307833176236),(665,14905523218638552064018),(667,616564265231199967617458257975),(679,1121524965378334928),(683,1008892084948238401),(684,563016481593065532),(689,134706416484532),(690,136355885498548),(691,136355885252788),(692,1130538209128112274),(700,38690238458687543006732348),(711,1094503915893080198),(727,106115020095645),(732,73144734998168367792832568),(748,14351864145614343323654),(749,22655773365655007220586173554184160946135273054295),(750,14942159955973048975366),(751,14315123789751604543522),(752,127557241938065),(755,3318037),(756,14499591230488700059682),(757,15705178313),(758,68915671624575129729958038),(759,1126006022265520301),(760,10884029392041627942946),(761,3186995),(762,8264965602168368226400),(763,128656685785135),(765,1089951383434608754),(766,14315123807345938333762),(767,9150679564477307453650),(768,16712106153),(769,702641815480746012),(770,1116972981198831736),(771,5050872170602126463207837487300761),(772,1053922586415644778),(773,129206576324753),(774,8389402712),(776,316950433490470857555241869372),(777,1818747),(778,15168250022),(779,269902968788159846498022473772),(780,1013423729370775712),(781,752161614132011022),(782,1126029113016328365),(783,68727396483169),(784,436896997308817433),(785,1067477368581750919),(789,14228807859),(790,136904768692437),(806,684627416971264024),(807,134706416525492),(815,810742502202212376),(820,36876517660833081851306034),(821,1237006),(822,9039931538342447481026),(827,63228093325338),(831,16711655597),(837,819750801304248454),(839,819735405792378934),(841,837749804301860922),(842,864771402066083904),(843,1026919683100868776),(844,927821796849270862),(846,98967590600790),(847,1008886590141939808),(848,5838954521),(849,68726658031645),(851,70376663924843),(853,98967590600828),(855,8929278101545402564802),(858,63228093325386),(859,70126110248358183530201282),(862,8966180598542350532802),(864,4722929496602458939421),(866,133603213631654),(867,133053121749079),(947,16711876809),(948,999912930287362190),(949,481917598943272977),(950,576496490189807633),(951,483350),(952,136351925075990),(953,128658431410379),(954,133606435258566),(955,70376663924795),(956,4722911482203211235383),(957,564567761303963822196887404686),(958,1058448728514674830),(959,100617059246215),(960,5838954551),(961,100617260572819),(962,12282380311),(963,8191286724913870004363),(964,483342),(965,1121449639703748668),(966,136351656632407),(967,16644489335),(968,481917598943272974),(969,8965991420966902775942),(970,562985691509047322),(971,9224435015571264102539),(972,3691192334),(973,725165861937872960),(974,127558516924591),(975,136904365760687),(976,12953444512),(977,75264044941185760913391789),(978,80273610948694),(979,1121520015226888345),(980,12953395360),(981,68917073752776663471751321),(982,12483256378),(983,1597563),(984,15033958529),(985,80273610948732),(986,869296994744795292),(987,8412728724089973891266),(988,137997300187246),(989,16644014199),(990,1117005969500332110),(991,100065961238662),(992,105565331054656),(993,869298093920985248),(994,1116998272918667321),(995,100063880601687),(996,100617260753046),(997,1117015865104736310),(998,1121529912374952103),(999,9150593972441799950432),(1000,136354475204704),(1001,1067482319941173442),(1002,136351925067834),(1003,1013429225385042039),(1004,1126033512875180210),(1005,1126003273486450827),(1006,1062978718233223343),(1007,1116998272918937664),(1008,1117015865104982112),(1009,133053792837696),(1010,12953551023),(1011,133606502391978),(1012,16779059407),(1013,136352327803005),(1014,123709084893262),(1015,16644833409),(1016,136354475802753),(1017,13288988841),(1018,67103057766500568564629638),(1019,106115489964192),(1020,564568667813843078033297686688),(1021,103916131229862),(1022,15704998011),(1023,1053937981860438171),(1024,100617059385486),(1025,914331341415366795),(1026,8191291231261269811339),(1027,85766269542459),(1028,576529479699947630),(1029,842269348726947979),(1030,1053928081825734717),(1031,927847083804196911),(1032,927847088032440384),(1033,1597606),(1034,1013423727357304998),(1035,783706608773414958),(1036,123155772080155),(1037,9224489063168194805970),(1038,932347939015483531),(1039,127557309145261),(1040,114361021833383),(1041,8633913992245169733770),(1042,869295345141883022),(1043,9224241334399477915818),(1044,2040037),(1045,102816619372691),(1046,14564270256),(1047,136904030421197),(1048,1053965465556877359),(1049,1053965469784858720),(1050,15033663581),(1051,1126029113016426669),(1052,576523981403381807),(1053,68723839270941),(1054,48384350666807),(1055,9039913525041905909856),(1056,38690090871222504845148185),(1057,517946946456313882),(1058,133603213631643),(1059,129207850950711),(1060,999912930018443345),(1061,130307833036972),(1062,1094477526070509718),(1063,8596759265629327753272),(1064,9187523509178252787884),(1065,1089975025887764626),(1066,8191291231259122057351),(1067,4501523500931586908202),(1068,53199193063047703353057306),(1069,119310837670022),(1070,8928800659506056773718),(1071,554664542114200418897550852192),(1072,41210611681261391589755050361883459671),(1073,8338820100567148716054),(1074,97315369525304),(1075,1116976274834137143),(1076,106115355713692),(1077,9150422825756194070571),(1078,5030592224787118172341285293580313),(1079,1026937277300465858),(1080,1126029114626760843),(1081,1126029114626662539),(1082,576527277119430704),(1083,576496490391207965),(1084,1026937277300359313),(1085,1116999922856960055),(1086,531455546046693401),(1087,545000429789265945),(1088,103915594293390),(1090,103912439291952),(1091,1089984367642452046),(1092,123709823844559),(1093,62870636450401943523360824),(1094,12282150963),(1095,9150449786876590481433),(1096,7084252354570109820987),(1097,1026942225639629000),(1098,9187505493132019597506),(1099,8412692695292619317442),(1100,37783433413511580656353362),(1101,73450951170489219281182748),(1102,1044959370579132584),(1103,1026942225236975816),(1104,4058639506978097152017),(1105,36876591452328369815248951),(1106,549502382632525853),(1107,123708951314630),(1108,1062978719843958971),(1109,9150598492535645274264),(1110,9224466514380846350490),(1111,9224241334398806737050),(1112,12953428128),(1114,1013431975439237276),(1115,85767678812187),(1116,9150422813659485626426),(1117,53332220182593),(1118,1126033512673812693),(1119,576496490391142429),(1120,819750799357165583),(1121,1269782),(1122,5838684185),(1123,1094498968359362743),(1124,100617461874835),(1125,563003284097818672),(1126,8302034753246612430993),(1127,576527830633832558),(1128,549502382632525850),(1129,14027399334),(1130,1126034063570591954),(1131,47832715468825),(1132,66524816048184),(1133,129757942915241),(1134,16711811248),(1136,535981688145764375),(1137,106115489833113),(1138,58830046748731),(1139,8412728726838417309849),(1140,58830046748701),(1141,1053969871456149712),(1142,549497984988602410),(1143,9039949550541262422189),(1144,1126034609567867050),(1145,5301813265),(1146,3959660566),(1147,16309272763),(1148,515043509127709532471063355532),(1149,75264044941178063124013201),(1150,67103057766500568564818064),(1151,576527830432210991),(1152,12282151047),(1153,9224471048769685119159),(1154,9187568541327712329888),(1155,12953321617),(1156,1103515514603757734),(1157,4353827965996116664345),(1158,4722911482202070376473),(1159,237590),(1160,495449290626908177),(1161,5301780497),(1162,9224430486133851676826),(1163,576527829895405623),(1164,127556637827241),(1165,9150675000397291773981),(1166,70377133752430),(1167,70375254458397),(1168,5838921754),(1169,68917073752787110040453280),(1170,1017926777765748870),(1171,98967925956694),(1172,15168102569),(1173,70377133580376),(1174,106114214789265),(1175,71637488888306755050234054),(1176,136905439477929),(1177,576529478290440221),(1178,106115422724249),(1179,846779546565165203),(1180,62870636653085369849487502),(1181,1094503917638238408),(1182,16309379294),(1183,114907555831900),(1184,9187537022178440257730),(1185,73450914385104509913620614),(1186,5838921742),(1187,563017027993165874),(1188,999913480378728583),(1189,563017030140837962),(1190,136904902574249),(1191,123708011675801),(1192,109413689245831),(1193,16712040656),(1194,114907555831896),(1195,4353949547791886106646),(1196,1089999766509469807),(1197,113811266019473),(1198,130306155225248),(1199,116010759110803),(1200,1017914133046411399),(1201,16711876777),(1202,67074169126954),(1203,136904365760681),(1204,9224493566767821938869),(1205,1044959372189958338),(1206,124258706907271),(1207,67074236309546),(1208,1062963869859192888),(1209,16712106200),(1210,1126002723126591515),(1211,32439284244505),(1212,9224493566766748197045),(1213,9224493566766748180658),(1214,129756130836625),(1215,1121530456224571484),(1217,1013432526269063356),(1218,119305602343004),(1219,73752592536779443454320793),(1220,75566792792319196128297106),(1221,1013431976244936864),(1222,237582),(1223,1269774),(1224,1126029114627186893),(1225,576496490122706969),(1226,12282380423),(1227,7121280980950168371356),(1228,436896998114123801),(1229,5838921757),(1230,1126033512673747122),(1231,531472588544073778),(1232,70376663900239),(1233,576529479699906667),(1234,8634076139976448901318),(1235,1171515),(1236,128658431410380),(1237,544988885588344857),(1238,66497229585940075653529739),(1239,136905506881749),(1240,75564948117910726198395034),(1241,873798944836411558),(1242,1013431975707648145),(1243,127558516859049),(1244,810743601982406702),(1245,1099011912359174291),(1246,136905506955477),(1247,5838708761),(1248,106115422855328),(1249,106664910258351),(1250,15772401851),(1251,16711958726),(1252,62870636450404142815084604),(1253,1126033512673779925),(1254,66526292623385),(1255,119303521828929),(1256,106115422748829),(1257,563016481592844317),(1258,75264044999737504878420162),(1259,1126029114627145837),(1260,5838675982),(1261,7158129430352400441490),(1262,70376865292398),(1263,5301837841),(1264,136904768463029),(1265,10402586679),(1266,136904365957321),(1267,269902968788159846498022473789),(1268,31737992437986521172475938),(1269,129208186962093),(1270,2040024),(1271,16711876725),(1272,136905506881717),(1273,1237018),(1274,8389279773),(1275,544757697290793403921059741836),(1276,1044959372928204994),(1278,9224475522130125430938),(1279,1058449279075721355),(1280,9187505488733100589209),(1281,134706416484531),(1282,71032952218554089573294274),(1283,549472143847800861),(1284,75566792796825545340256426),(1285,71032804572534009650282690),(1286,842273746773524627),(1287,136903694917813),(1288,9224214310602556022938),(1289,136905439584425),(1291,119310837670039),(1292,119303521927233),(1293,12282175623),(1294,873798944836411561),(1295,9187041551993266511931),(1296,9224466514930870706330),(1297,15705252041),(1298,9224493566766748229813),(1299,1126034063570518228),(1300,106115422879917),(1301,16711950537),(1302,75566534713553545852207242),(1303,8191286724913869758603),(1304,9224218816399394660499),(1305,5755942664429101613143),(1306,1126034609567867034),(1307,96218408689806),(1308,8670969628123868012742),(1309,564568667629312561060009681041),(1310,900812295659192457),(1311,136903090634897),(1312,114362162716832),(1313,15839273129),(1314,1094477525197996179),(1315,95663350538257),(1316,2039897),(1317,136897788387420),(1318,6604483882421463040082),(1319,614091407615175588478832771220),(1320,124258706972807),(1321,127557241856135),(1323,102266795638806),(1324,63227824889878),(1325,75263601840979988619952188),(1326,116009685147786),(1327,100062068449334),(1328,619043469044415206315850285190),(1329,1053955574717079606),(1330,63227824889881),(1331,68725987016769),(1332,8117409665079062012051),(1333,770176012641493006),(1334,563003285641371677),(1335,9150404751430072582169),(1336,9224430485583491883162),(1337,96218878656654),(1338,68727597703193),(1339,133606435012778),(1340,549504033108009025),(1341,6457126115808912089148),(1342,5302083631),(1343,117269494144196338226946082),(1344,1823994135250690054),(1345,8412728729037172129949),(1346,564568668182813988854263464093),(1347,53332220059677),(1348,1126002723327918234),(1349,7121294492848293650486),(1350,62266394901510317297549329),(1351,819740898450972726),(1352,106114617442449),(1353,1171482),(1354,549492486356312090),(1355,1121529913046163637),(1356,792729752825897095),(1357,5302083601),(1358,96768768688297),(1359,14564352146),(1360,1171485),(1361,7121285485649508761654),(1362,1126003273486385299),(1363,544755278406032920444406988938),(1364,549497984585949210),(1365,864795044317855900),(1366,873796744135131270),(1367,75566829861463123251609746),(1368,75566792792319196463841419),(1369,12282355862),(1370,752166012648308758),(1371,4624869764775942602002249773301894),(1372,127555161399467),(1373,1017922379652120710),(1374,67707557569739948162424879),(1375,74960485185556819997106224),(1376,1876088),(1377,12953542829),(1378,15167774855),(1379,8412692695292619276464),(1380,16711958694),(1381,12282380314),(1382,133049028108374),(1383,4624946529753796700167508703051933),(1384,644075223075119142),(1385,576496490458243089),(1386,136905037054153),(1387,1126029114627170474),(1388,684626314036199440),(1389,1126036812416835810),(1390,113259361722383),(1391,5301985302),(1393,927843788289327131),(1394,1126029114626908330),(1395,576529479162847287),(1396,68010268680585699823026331),(1397,927847080649941007),(1398,8929034874177625145458),(1399,8412584591307564245134),(1400,837768498281513018),(1401,8412526042313250930856),(1402,56826413423925238221193362),(1403,7600761188634916823101),(1404,75565021909394468820607146),(1405,75565021909394468820607149),(1406,4501537042520552955954),(1407,864790096045736000),(1409,128658431148204),(1410,1126002723126616218),(1411,7637699726526800527495),(1412,124258639724678),(1413,133606434980006),(1414,133606435258534),(1415,14832787602),(1416,6862977020473640075402),(1417,9224214306203972616334),(1418,10469777501),(1419,1116992773615976535),(1420,9150287705671201398812),(1421,8560316194625559216304),(1422,8670987641421523443850),(1423,7084252356221592076352),(1424,85770497695832),(1425,56826413405907541311021203),(1426,106115422920864),(1427,465517444485211665817465389194),(1428,9224430507025579335855),(1429,113811266068615),(1430,124256626532487),(1431,1130531062839468198),(1432,96768768532615),(1433,7600635086198767534127),(1434,1126029114626924717),(1435,1103504516803109003),(1436,128658163114185),(1437,619043470298964949462876176562),(1438,16712040624),(1439,68917073752787110309036226),(1440,1121523859154804828),(1441,8154037410059590205500),(1442,133606435135689),(1443,136904365695145),(1444,954879133305340103),(1445,927853687049093319),(1446,60150922525369571753476231),(1447,4722929493302045007927),(1448,616555801939071663091001532552),(1449,111612913737874),(1450,1116992773347287094),(1451,125909114495063),(1452,123155503849561),(1453,136354475475033),(1454,68723839295536),(1455,106114617516192),(1456,134702456807590),(1457,8634085116382599127127),(1458,8929233021562488823895),(1459,96768768655499),(1460,1089973376687440038),(1461,123709084262415),(1462,1121530463943221474),(1463,9261355500028149792934),(1464,128104850071694),(1465,68727597850734),(1466,127558382452825),(1467,8375632554165831827623),(1468,619028659481759488027248484486),(1469,869294795721678902),(1470,41376055207265184168900794230864617526),(1471,75264672202539662455619765),(1472,7121262966551994310710),(1473,1116992771736944750),(1474,106664910250033),(1475,900812294585450633),(1476,68723436568605),(1477,7969808679346547925128),(1478,927841582420713487),(1479,10133651470),(1480,576527830432440367),(1481,75264229480672546436571308),(1482,4612235521359776063548),(1483,123159866613912),(1484,106115020071065),(1485,106114214731921),(1486,576527280475299919),(1487,66526963761232),(1488,1062963869389430840),(1489,9224489063168194543794),(1490,4612235521359776063517),(1491,8744810635517526139046),(1493,96768768458791),(1494,114912791191690),(1495,103916131229846),(1496,1126029114828669134),(1497,137454725931214),(1498,869291496851218574),(1499,1876144),(1500,1017928428643729551),(1501,12282093703),(1502,9224466535820987424915),(1503,67103057766469778748882970),(1504,1126034063570518237),(1505,75566571647587284057178284),(1506,8966180598540001484974),(1507,2040052),(1508,100617462005907),(1509,1121523862846480534),(1510,133602945179814),(1511,9150611980242568675448),(1512,1116991675178483832),(1513,1089994261569142806),(1514,66528306159702),(1515,133049028091990),(1516,128658431410317),(1517,9224430507026049220785),(1518,4501501009324950544426),(1519,1058442681200779430),(1520,106115422871709),(1521,941366132379713688),(1522,1053939081372049575),(1523,68915893012529460567990440),(1524,8412584595155787833512),(1525,68915893003520062289993895),(1526,619040748924423079455949734062),(1527,12953551017),(1528,824256598813925514),(1529,1058473471016042667),(1530,563016481592803357),(1531,8302039232654567858337),(1532,1094478076094898346),(1533,133603213631657),(1534,68727194968093),(1535,9150675030637351862389),(1536,124806650757288),(1537,8412557571359201657000),(1538,564559297457987292910505246854),(1539,68915929865476964466614406),(1540,8412526040113757872262),(1541,106115422871725),(1542,106115489980585),(1543,9224286370945775779996),(1544,8670843516337842946223),(1545,619038935314314707081465405594),(1546,68915893003520062491336849),(1547,133603213631623),(1548,8412557571358731862166),(1549,9150593950447943032924),(1550,8412557571358731862182),(1551,1062978719843836074),(1552,544998782669103126),(1553,9187491977930661314694),(1554,1103498469489172659),(1555,75566534713545298776735883),(1556,12282380463),(1557,1026923531660001430),(1558,977369639960068230),(1559,136905439903924),(1560,106114617524393),(1561,576527279267217495),(1562,8302034751046783672473),(1563,123708011577497),(1564,304930056886229056583066616138907635155031),(1565,37783433413509929845137437),(1566,1053941280395296874),(1567,9224218816400804126867),(1568,68915929865476964667949194),(1569,75567014405448560801054888),(1570,927840490828922958),(1571,1121520564244431016),(1572,495422350444249105),(1573,1008919573410086987),(1574,481918149437243418),(1575,10200997911),(1576,1008905284121591904),(1577,544755279439118145865691332752),(1578,517946396499173414),(1579,102265050841115),(1580,102264782405655),(1581,12215058455),(1582,564555065922452710034360025104),(1583,8929251051358054056050),(1584,3154354193),(1585,66528171712537),(1586,3154329617),(1587,3959808017),(1588,127557241798801),(1589,13087752347),(1590,67705159137225995358535727),(1591,531472588544073766),(1592,8929233008368617898080),(1593,8966176069101918019757),(1594,576496490458308633),(1595,8412557571358731714695),(1596,74054934573054055740252334),(1597,495439392941662246),(1598,43433930907686),(1599,1237051),(1600,3154296849),(1601,15033393248),(1602,8265010643114323083286),(1603,554661217604986372478236524689),(1604,1008885487811026966),(1605,137455598461123),(1606,9224471048768611377335),(1607,8744693534779314937998),(1608,792729753027199111),(1609,48664909596266050622070840),(1610,619041655655681274726556475562),(1611,810745251450986582),(1612,837770148085809267),(1613,9224218816401206624403),(1614,7969817686545534189703),(1615,869283249036902428),(1616,932341891634380939),(1617,124258639724687),(1618,8560307163784455504039),(1619,70729798237268071574225031),(1620,599199855716265853063241842738),(1621,68723839295530),(1622,97315168198715),(1623,136905574064281),(1624,8929061901823508865193),(1625,1121529913650045097),(1626,68723839295544),(1627,8671019169918859362480),(1628,1121524965646401707),(1629,129757473013905),(1630,98967926202454),(1631,1126029113352102058),(1632,1121465033202081852),(1633,1013428677307007121),(1634,564568668182813981154997411985),(1635,564568668182714883271296229521),(1636,136904970084438),(1637,16711950489),(1638,616563056637872164009267445920),(1639,1126033512673460370),(1640,563016478237351991),(1641,9187573048776234508482),(1642,12215058491),(1643,68917073752787108832157841),(1644,869298643206905942),(1645,616563056637872164558351892637),(1646,1103485825038254236),(1647,136904298848432),(1648,123708011577501),(1649,123708011675805),(1650,128650310238287),(1651,75264598415557868448325777),(1652,68917073730263064254103705),(1653,106115020251311),(1654,8338932737844887019686),(1655,113255469236241),(1656,53330676514864),(1657,564568668182832007651624870082),(1658,9002857884217955819673),(1659,9187523509178924023961),(1660,75264044999734755562373296),(1661,75264044999740254395580576),(1662,58035413048526161824653461),(1663,576525630872313915),(1664,9224430480085597937803),(1665,16711549014),(1666,136355683164247),(1667,41209962542639666673680887808590020695),(1668,136347495702621),(1669,1121525510100361302),(1671,616532829802582555947770060860),(1672,6973711533059362496566),(1673,8634121164425769902251),(1674,4722911454162376318993),(1675,1116992771199787022),(1676,47832447180817),(1677,6715051740378482204689),(1678,74961665777202826914226193),(1679,7084369449813715918896),(1680,74960485185583760850821208),(1681,100617126535303),(1682,100066028126295),(1683,819740902209364055),(1684,9187505476086837641385),(1685,9187505476086569181329),(1686,12282380302),(1687,8265006121920362192983),(1688,1126030211521290394),(1689,4766920921400441235502736652583051),(1690,576529479699882031),(1691,12282380443),(1692,64877025058838),(1694,136903157743785),(1697,1121496374115688502),(1698,9187320818606443684009),(1699,75262347647032210360287286),(1700,14563647585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577874,get4 s2577874 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577874 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc29d8553178d 0x94413587490ae2 0x48c074869e8727 0x14ee415885f054a) (w 0xcc03b80170726 0x5c3a6859702d6 0x54c1c986068d77 0x5c3a686bb0b2e)) (q (w 0x2dea00bc03300ee 0xce132814b01ca 0xc74019812b04e5 0xce08780b9059e) (w 0x52c03581130c4d 0x7b4124869680ef 0xb3e41482cd063a 0x22bc34b8d4912c5))) (q (q (w 0x20a42e48265059e 0x1aee49886968c0f 0x172445782e305fa 0x4ac167485f9052) (w 0xce019860710be 0xb3e33788c11319 0x44c072806b0291 0xcc34486e10c92)) (q (w 0x258c34b403381c6 0x20a46a485890506 0x57c0198d251816 0x1514264403382aa) (w 0x1ac3134149978e 0x1222303c99b128a 0x38c303885f8f96 0x1a1a441c8350fde)))) (q (q (q (w 0x1fbc459c99b1866 0x20d442f8155106a 0xce01987ef02aa 0x237e24484310c8d) (w 0xb3e167860701c5 0x76c18c894d17cd 0x248408782e505c2 0x181e2bb8ac10b92)) (q (w 0x26340328b711545 0x19bc3708d490b1a 0xcc16781550c0e 0x34a2019c15502be) (w 0x22cc42f42cf8492 0x55401988350fde 0x16345618b928067 0x181e41484890852))) (q (q (w 0x22ba459c8a50c89 0x181a457ca2903da 0x2cdc00646078b9e 0xb8417e818e9303) (w 0x6ec4c0812502e6 0x3f4074858d0b12 0x172415282a30bde 0x27ee414882b02aa)) (q (w 0x9ac3038a330ec5 0xcc0aa883513f6 0x22be2e488ae8c0f 0x9ac269c59709a5) (w 0x285600b86070066 0x26043d985930bf5 0x16342c487cd0376 0xa8c2f780fd01d2))))) (q (q (q (q (w 0x20a43038a15054a 0x5c019882b0b92 0x10c448d86868c0f 0x2bbc579491b8912) (w 0x1ac0718c0b104a 0x22cc313482580ca 0x1fbc41a891a9167 0x1c644b5491b84d6)) (q (w 0x1c6625b83430972 0x1a2441a84d31149 0x246e135891b0ec6 0x10c44c0c90f0d0d) (w 0x333c5fd8c00942b 0x28542444a298b92 0x20d450ac2a501aa 0x554303891b0fde))) (q (q (w 0x522019c0170066 0x6f436a414989aa 0x3fe07f82888c0f 0x5c0aa80330c0d) (w 0x1d14412898c9467 0x17243ed4a5584ba 0x1d144128d2c8fb7 0x3a434f87db05fa)) (q (w 0x28cc52a882b054a 0x57c019867d0c7a 0x2f1a00bc01702aa 0x311c2568c470a8a) (w 0xce0c181cd03aa 0x8a410689451a85 0x2d02412c1c300d6 0x29560328a3396e2)))) (q (q (q (w 0x1332551c9451a8d 0x6a41a98ae189ba 0x2a8c2ba868f0906 0x209407181d914aa) (w 0x20a4132826f0d2e 0x104c5014aa38066 0x2a8c4c28a038b12 0x2a02551c59708c2)) (q (w 0x248451980e300e6 0xbe417b817b00ca 0x1a5c68781af128a 0x18a431a882904ca) (w 0xce31780330c7e 0xfdc21489ef0cd1 0x944019864514b2 0x165c230862f01ca))) (q (q (w 0x7340e240339546 0x251452a80e2835f 0x20a41328697104a 0x6be37080e5035e) (w 0x1d8c52c84291405 0x1b8432480e5035e 0x1ec423081090066 0x5ac09b812f05c6)) (q (w 0x3472019c5c9002e 0x8e45e74109839a 0x1ec4690843116ae 0x176c598801e835f) (w 0x26140ec8793035e 0x4d43d8846101c6 0x4dc09782e30212 0x1724645816b002e)))))) (q (q (q (q (q (w 0x7e68c82650066 0x341c3c980831519 0x348468d80e303b2 0x1ec4645801f0f96) (w 0x5ac09b812f05c6 0x7e01985c9002e 0x1c843a986a50001 0x3484218842f0856)) (q (w 0x19403480670bb6 0x63d8801708c2 0x44cf82b51a2d 0x10c452c40018f1a) (w 0x291a033c7090e0e 0x217c07280670002 0x9443d88461003e 0xcc1b88033002e))) (q (q (w 0x40a9847a8003 0x4bc1704001802e 0x7e23d85c9026e 0x3092000c0170002) (w 0x11844bf40338826 0x5c00080330f62 0x76218801c8067 0x10ac5ab80e10c8d)) (q (w 0x1ec43068431085e 0x1d92033c00102a6 0x19c00ec649003a 0x9a401981530002) (w 0x7c00b847b0002 0x55423d4001802e 0x600b80010067 0x3142033c1cd0345)))) (q (q (q (w 0x3e40ed819b0256 0x4bc171863d00ce 0x3942e4813702a6 0x5a033c0170002) (w 0xe4a033c06708f6 0x1d3403386d50bea 0x413e40678002 0x38641c874680d3)) (q (w 0x1a423d812f10c1 0x5c000874d00ce 0x5c0198017003e 0x5e1b3844e8003) (w 0xf84270824b0a59 0x734118821c803f 0x219c53786508067 0x219c447865480cf))) (q (q (w 0x3e60ea8ae480d3 0x1d8a084c24511b9 0x103c612412f94ca 0x4d626a8bc70b1a) (w 0x31020b5c4d50409 0x4920cdc18f001a 0x1d6a0d1c011001a 0x282a0d7c59d0b42)) (q (w 0x1b2a102c8a90662 0x259c0cd42318796 0x27fc17184ad03a6 0x20a42e482ad0246) (w 0x9f612e826b1056 0x193c2a28ca50291 0x13545e3858d0506 0xd9e09a81499a06))))) (q (q (q (q (w 0x11a42eb830f1265 0x19ec17d85970e6e 0xd9e0008366861f 0x1e2c173898f05c1) (w 0x17240a9863b00d6 0x1bfc39b830f08ce 0xd9c00080e30e86 0xd9e15a899e861f)) (q (w 0x14221b8c99b0d0d 0x247c34143cb86f2 0x17240ef83ca88f7 0x176e09685c68797) (w 0x1f1468a8c930c75 0x1d0c3a086ff0da6 0xbe427286168beb 0xc542d885390b8e))) (q (q (w 0x9ac39f8bd70ad6 0x1d0c39c871104a2 0x2f5c255890289cb 0x185a314c5c90aa6) (w 0x18a42da85b105f2 0x1ce4388851b0e7a 0x29ac16f46178e86 0x139430b861105ce)) (q (w 0x122c21c843b079a 0x1724114806b0912 0xf363a184670b2e 0x1cf421cc6290b69) (w 0x19ec17d86110a36 0x17d41e6863b02a6 0x1bfc3a1859708ce 0x1fc400087370e82)))) (q (q (q (w 0x792187c0e3061e 0x13962e482df0fb6 0x26122fac75118bd 0xf1445d461188c2) (w 0x18a60b982a28c2f 0x31da31ac007001a 0x122a31fc82901d2 0x119c324466988ce)) (q (w 0x217e2e48d30904b 0x21862e4830313f9 0x223e34b819b05c9 0x1d02454c98d0d11) (w 0x68c17248bb9a2a 0xaa248fc5c90336 0x1922410c24b1042 0x1ac10386311956))) (q (q (w 0x1b2468c8630930b 0x263e07189850f12 0x267e08f85a50bb5 0x27be3648ae70df1) (w 0x1ac072876f0c61 0x251436449fd9182 0x27f607189fd0f12 0x1ac2ba87770c61)) (q (w 0x82a501c0e31182 0x1e2a4fec30f13fa 0x282e37c867105f6 0x1b84519c2071955) (w 0x282c08f8921029a 0x267c4f74a4781c6 0x20d43038a4714ab 0x19c2303c20b0f62))))))) (q (q (q (q (q (q (w 0x54c3034a479336 0x532303c30f13fa 0x2a1c3374a6f8222 0x2a1e3c08a469503) (w 0x2a02546c2030299 0x82c54386d50f96 0xc3c30389fd02a6 0x27f63c086ca8c0f)) (q (w 0x181c1058a818dc6 0x119c5254607861e 0x2a8e18786f9150f 0x38c4c2c9850f11) (w 0x17142e18afc95cf 0x1ac412899e95fb 0x2b9c0718b018f12 0x2b9e551830f0416))) (q (q (w 0xc54546c11f1519 0x2d060718b37900e 0x2d065a08835133d 0xc3c1058ae702a6) (w 0x15c43424aa39546 0x143441a85b695cf 0x8a431e852b02a6 0xbbc18a8223157a)) (q (w 0x1bb407185a50e9a 0x19f25bdc30f1546 0x18f40a98b9394de 0x1d3417783150452) (w 0x38c5bd872b00ea 0x2a8e1878aa30dda 0x14aa5bdc4311255 0x6fc1274ba9875a)))) (q (q (q (w 0x309630686f8979f 0x82c620c6f70862 0xc5262fcaa3061e 0x54c59b4c77900e) (w 0x2c544cf4b37930a 0x2c0659b8b0102a6 0x171a59bc1a116d1 0x2c0462f4c938ffa)) (q (w 0x2c06187820b01c6 0x171c519ca330f11 0x1bb43a68c5f8b4a 0xc3c0718b010fa2) (w 0x3f44f64aa39546 0x1ec45514b01854a 0x340e1da84ce9547 0x1c2a683cc670c65))) (q (q (w 0x19cc58082511712 0x181c0718d0702a6 0x181e1878aa30dc6 0x38c6838153163d) (w 0x181c38484310dc6 0x2a8c380830f0416 0x186c154430f8f62 0x19bc2b786868c0f)) (q (w 0x2c0657587889547 0x240b54b1f8dc6 0x3240608273002a 0xb8417181d5164e) (w 0x9ce32085c913fe 0x9cc17388250f15 0x190c490810f04e7 0x146c460806b0c76))))) (q (q (q (q (w 0x2c9e0a688c181c6 0xb9c17089450291 0x175c18a85c9021e 0x27b20a4c0e30452) (w 0x9cc3214d078186 0x2c9c0878d070292 0x526071851b1182 0x13543248d490b19)) (q (w 0x333c3ed817884e7 0x23062e4826b182e 0xb82593cc6501c5 0x2212683c5c9026a) (w 0x2c9c0878d070bae 0xc3c0a482730452 0x29ac171414981c6 0x43c1148a6b8b92))) (q (q (w 0x2df2593c06b029a 0x394593830314be 0x1d0a593c06b029e 0x2c9c53582e71982) (w 0x1ac0a6810f0452 0x2c9e2cb864894d7 0x18ec317857514f1 0x29ac59380e314d6)) (q (w 0x24743244a6b81c6 0x134c2e34b7d8bae 0x33c61148cf09983 0x20ac13e87db0559) (w 0x9f4543874284fb 0xb9c46084d30b8e 0x2a1e41585d719e2 0x2304593827d0b8d)))) (q (q (q (w 0x32678c63b1056 0x15c400a864517f6 0xc0c1828b7d0c7e 0x20a4543863b19e2) (w 0x38c0a48a6b1056 0x347c3b240158bae 0x25145bd86de8293 0x175c0a4806b0bae)) (q (w 0x22ec36941498452 0x12220a4c5d70292 0x18ec3238431104a 0x1020a4c5d70292) (w 0x10bc21580430eaa 0x175c23384890862 0x1d0200ec01d01c6 0x5242eb801d079a))) (q (q (w 0x18ea00ec0e3002a 0x5600a801d08c6 0x120a00ec5d71239 0x318433d4015802a) (w 0x266c31340418c76 0x175c58a8a4a8087 0xf364c6867a8293 0x175c3438b7b0d11)) (q (w 0xf34071806b131a 0x118e071806b0292 0x189c234827311bd 0x542eb84630c76) (w 0x16d41c289e6802b 0xcac22c42738b62 0x9ce13983858652 0x33da231c5d71495)))))) (q (q (q (q (q (w 0x311c2938511066a 0x13543af83e1003e 0xcbc26348bb8eb2 0x22ea4f3c33511bf) (w 0x38c28d846308ce 0x115622a814a88c7 0x1b8249cc2451271 0x11542444a4b8c1a)) (q (w 0x118e2318a7888ab 0x118c2cb85a11175 0xc0c13284e488c7 0x24e460084ab1177) (w 0x1941f0801f188e 0x53a535c4630d8e 0x15d452f8a6b11c2 0x165c3a1446388c6))) (q (q (w 0x146c685873c91c3 0x16241cb8a0094d7 0xc0c4308141027a 0x29ac2e348618192) (w 0x262535c8e10bae 0x28041ea8a8780ba 0x22ea5bec03912c6 0x28fc0b58927048a)) (q (w 0x29ac25a87130e76 0x52407184630da6 0x1d82231c015061e 0x116435a83f311aa) (w 0x17642a985fd0702 0x122c490811904e6 0x10ac3a986a50eba 0x175c2e48431085e)))) (q (q (q (w 0x119c2448467070a 0x46603880730bae 0x1d92139c5d7062d 0x4641c0c273056a) (w 0x38c2e1851b0406 0x29e42cb87648233 0x11542e343858862 0x3942eb8119070a)) (q (w 0x299c3704385928a 0x118c3c783850f96 0x175c1018316870b 0x7600e87428857) (w 0x32c083442f8856 0x88c634852b0fa6 0x1cf4389842904e6 0x122406a83e10a36))) (q (q (w 0x175c3a18467029e 0xe143e2801d085e 0x1e3c00a80e3061e 0x24743b2401d88c6) (w 0x25121c2c5d71a4e 0x1b7a08cc3850232 0x263208cc1191a4e 0x23842e343858856)) (q (w 0x4643e2867b070a 0x38c231878f003a 0x237a00ec4830bae 0xa8c0bc817309aa) (w 0x7c49c8c030c7e 0x20a4415812307c2 0x7c0cd8c128233 0x4646838303060a))))) (q (q (q (q (w 0x271a08cc8290b92 0x1e45dd83b902f2 0x333a08cc82b0232 0x9ac1c2cc1702f2) (w 0x119c2ed442b8b92 0xe40db8096885f 0xc0c1828c0100b2 0x1b144608ccf0856)) (q (w 0x25e41585c904d6 0xc0c1828b7d15d9 0x15c4156827d001e 0x26213ec8291056) (w 0x42c02d8a0107aa 0x20a401a80e90c7e 0x522156c07d0012 0xc3c00a801d0232))) (q (q (w 0x52609a82a48233 0x10aa231c1d305c5 0x28a2215c1230242 0xc0c2fec3051056) (w 0x1724135842b05c2 0x286c61986048c7f 0x119c50d87b28d4b 0x6ac58346a58d4a)) (q (w 0x1d4e01a80e900fa 0x22ee09181210d49 0xf2a46ac5c91421 0xe40068c3d0976) (w 0x1e41f080991272 0x235441586a500b2 0xaba45dc51b1176 0x217c34e42af8246)))) (q (q (q (w 0x249c634852b09b2 0xf843a982af11aa 0x34142e348bb9176 0x1d0246fc4d30bae) (w 0x175c26988df10ba 0x277439f442b8856 0x17f4170485d8e82 0x17f646a85c904d6)) (q (w 0x175c2fe885d11be 0x175c07188bb0856 0x131401c8c1c8857 0x142c1de8c8f0132) (w 0x11402983e10796 0x1d543ae807900a2 0x17244158d2f024a 0x496071851b061e))) (q (q (w 0x1d0c39e82fb0871 0x2c5409287410cf6 0x7408c842b0bae 0x146c2e1830f002a) (w 0x176c42e412581c6 0xf2e58a85d709a6 0x10ac092810f108a 0xc3c00a801d0232)) (q (w 0x181469787a4824b 0x10ac3a984399056 0x7418780150232 0x1cf4697875c8bfb) (w 0x34cc12e82e4908b 0x17242fe884503be 0x5400e81190856 0x38c28d8125061e)))))))) (q (q (q (q (q (q (q (w 0x40c20880ae8bfb 0xd407489950216 0x131449f83bc815f 0x1b1466782e500aa) (w 0x2c542eb85c904d6 0x2bc21c80791056 0x19ec6978686815f 0x17f405783cb0226)) (q (w 0x5400e81190856 0x11ea00ac125061e 0x247a00ec75d0862 0x5424140af8d2e) (w 0xb8c0f8813c802b 0x118a08cc5c9060a 0x3172092c5c9060a 0x1a5a1e5c0070022))) (q (q (w 0xe74241442b8506 0xc00281268873 0x41c49080c288c7 0x24e22fec0c108f7) (w 0x34093484587c2 0x17f608785fd10bb 0x21142fe80c908f5 0x20a40878065003e)) (q (w 0x17f6008885c88f7 0x118c3df847b0299 0x263c087830f0906 0x53223dc0150416) (w 0x211242ec5d71406 0x17f245dc10f1526 0x22ee41488bb003e 0x2f1c623855d0959)))) (q (q (q (w 0x17240938051197e 0x25ec36348df830a 0x78465f87fd0b8e 0x237c00580b90176) (w 0x28040c4820b0b92 0x20a445d80c9020e 0x118c3df8c6b0bae 0x1b1e105810f10ba)) (q (w 0x17042ba842f0dc1 0x1bc462f8758885f 0x1b1c24147bf8bae 0x11ee23d8015061e) (w 0x2d42363cc01188d 0x22ee0c08035150e 0xcd4198850b0e39 0x22ee2e481e11176))) (q (q (w 0x4fc08384611431 0x22ec001805901e2 0x2dfc2c448bb8192 0x237e5a88a010076) (w 0xee40d68179099d 0x22ee45d807900fa 0x17465f854f027d 0x4c00581e111be)) (q (w 0x32428d85c91176 0x7c1f081090d8e 0x171424187bf01c6 0x9144f5410981c6) (w 0xc3c084898e9177 0x42623d80150416 0x175c42e811f13dd 0xe2402b817e90bb))))) (q (q (q (q (w 0x50c06584790676 0xd40f681f5027a 0x238602d8099013a 0x247e3498c5f0f65) (w 0x175c470807900fa 0x25ee41b8c929273 0x4f40fa809d076e 0x175c2e489390182)) (q (w 0x25ec09e409d80b6 0x187c3d949398b92 0xd2c004800f0182 0xf6c1ea89390196) (w 0x62c2eb809d075a 0x47c364409d80b6 0x10be2ba842f1273 0x175c3558c5f15e1))) (q (q (w 0x247e2eb891e92f7 0x217404e801f12f5 0x175c105842f061e 0x237a04ec0e3002a) (w 0x4f4643805d067a 0xa1c5e3497b8192 0x1efc04e897b131f 0x38c187885d085e)) (q (w 0x27600a820b0bae 0x1ba43688b4f0e69 0x175c23d8109013a 0x311a04ec0150416) (w 0x17409f4109896e 0x11ee1438146885f 0x28043dfc7670695 0x50c67e813e90bb)))) (q (q (q (w 0x27621c809c92f7 0x32c21cc03d0219 0x20a4500885d0682 0xf4c28a895293df) (w 0x31ac0c189ef1407 0x258c4f74a1188c6 0x2da250cc8291402 0x6144b382a30a8a)) (q (w 0x2f1c46e824f036e 0x1e0e05c87829453 0x284450c83d31451 0x11e2508c46318d6) (w 0x11ec5e344798826 0x32446f8cbf0a9e 0x21141f0801f0bfa 0x144022804b1422))) (q (q (w 0x17246358783024e 0x2744148015061e 0x27bc0658c9c808b 0x49e4148a0110ba) (w 0x4b223dc1831406 0x247c3498467023e 0x2400780130f66 0x12a4093412d8bae)) (q (w 0x2f3c29341279432 0xe644bd44a98a56 0x49c1e984a9072a 0x49e071812d08f6) (w 0xd2c1ed803b0141 0x4fc0a180cb03ea 0x28042c4847900b6 0x2eec0bf43db9052)))))) (q (q (q (q (q (w 0x23ea23cc8e100f2 0x11e40608c8703ea 0x20a41ed834507aa 0x5021edc0e3025a) (w 0x112c1a580cb0826 0x237c500830b0b12 0x20bc4bd44139052 0xf6c20983d500ba)) (q (w 0xc3c022812d024e 0x27400a820b01c6 0x8a43b540458906 0x49e34b8634813b) (w 0xaa2096c1770c51 0x2c5450541b98372 0x82c02285d71682 0x2dec37b4045802a))) (q (q (w 0x1d921eac5d70df2 0x38c13982b518be 0x32ac37042738bae 0x81e071820704e6) (w 0x9ce2eb8c5f0dc1 0x38c13982071289 0x81c1018944840f 0x81e07183d504e6)) (q (w 0xf54139c5a514f1 0x81e3c7820b040e 0x1a942068059028d 0xb9c12f803b089a) (w 0xc541528103020e 0x1aaa1edc5d70192 0x317c3af83db0c16 0x31dc3b780d51042)))) (q (q (q (w 0x17141f0851b0bae 0x38c1ea8985151a 0x114103820b061e 0x119c4cf4207802a) (w 0x9ca1edc76507ab 0x175c62083db0ada 0xf6e435875c84e7 0x9ca209c56d14f1)) (q (w 0x54022820b040e 0x165c39a40158906 0x81e1478c7c808b 0x2aea139c56b0e61) (w 0xa3e19a8009065e 0x237a226c5a50f59 0x22ec4a98c510a22 0x1c5c3a283e1003e))) (q (q (w 0x20fc327447989aa 0x322223dcbc70b1a 0x1d3417d867d08f2 0x1d2c2e3883301c6) (w 0x1b542ba80e50f62 0x5439b8483061e 0x5426a847a8953 0x175e4c6867c88f7)) (q (w 0x12a441588c108f5 0x11ee00a874b05ce 0x6f423cc4791065 0x38c569863d0b8e) (w 0xc3c24187b10aea 0x1cdc36a847b0e96 0x9f42e344a9802a 0xab434f8079012e))))) (q (q (q (q (w 0x25e415873708f2 0x25c40c83931595 0x1cdc071830f18da 0x12a400a874b08f6) (w 0x217a04bc7b10906 0x15b41b3427d821e 0x9444f182e0855b 0x256a156c5c9055a)) (q (w 0xc0c62843938496 0x1f3c1568479860a 0x394640863d0726 0x15dc00a80e30daa) (w 0x2bf4128853a855b 0x1d3431f87490aaa 0x1cdc2b685d50b8e 0x38c31e806b0bae))) (q (q (w 0x1cdc04b8483055a 0x9a415b447b802a 0x11e42e489ff0d3e 0xade41987530726) (w 0xb7c3ed899502e9 0xadc2e344798b92 0x120c39b856d0baa 0xadc2b68c38856f)) (q (w 0x25c24182ad08f6 0x1a7a04bc0150e6e 0x320a156c1230242 0x317a04bc097002a) (w 0x2af446e42b78ba2 0xadc3e883150446 0x38c3a685d105de 0x5600a80970dda)))) (q (q (q (w 0x172415280e7199d 0x5600a8482812f 0x1d02238c5c908e1 0x25f223dcd05159a) (w 0x16843af44a98a22 0xe3c09f453b8b2e 0x19e41818c448bfb 0x18fe181869c8c6b)) (q (w 0x1a9636882b50e65 0x1d4e24382b517a1 0x180a3c1c7c70e85 0x1eb600680070022) (w 0x254a3e3cae70cf5 0x20a469547cf8a22 0x95c1fb853c9033 0x14a40fd8b028a7b))) (q (q (w 0x20be233875e9043 0x172428281ef1785 0x3c1988a2c907f 0x15745e34845866a) (w 0x6e60dc810a90bf 0x154466780bb05c1 0x22ee2cb870a90d7 0x161a460c01f188d)) (q (w 0x91457f88df8aba 0x1c0c26a8ce7003e 0x1f04353401f8df6 0x5435887050a36) (w 0x185465283ec91c3 0x280429b48fb89ae 0xf8429384a70a22 0x1c0c1fb84d51182))))))) (q (q (q (q (q (q (w 0x230637f86cb0df6 0xd2c2d8837313ad 0x27942a9855b08ce 0x1c1c2558adb0e16) (w 0x1bec38185c91182 0x247e52c86fe9183 0x434083803501e1 0x126c4ce80cd04ce)) (q (w 0x23ec305834b15fe 0x12ac1c983e11322 0x1c24218891f0e0e 0x1bec38185c91182) (w 0x18cc36586ff01ca 0x1bfa460c6b100d6 0x22ec46086cb128a 0x5438088e10906))) (q (q (w 0x39452c48bb861e 0x22ee3d888ba9183 0x2592470c5450b0d 0x11a433948fb8392) (w 0x1a540e98afe923f 0x1b8c41588611826 0x116c339810f023e 0x12b41fb896713ea)) (q (w 0x1bec38185c90e0e 0x1c142d086ff1436 0x9ac47d86e29057 0x21862d0809704a2) (w 0x18cc2a2806b1a59 0x23ea00fc01f178e 0x7c43048fb84a2 0x1c0438584671056)))) (q (q (q (w 0x1c14358830f1176 0x1f3a00fc0150906 0x110c500830f90de 0x7c221c4d50b1a) (w 0x5437d87030906 0x20ae0fd8528803f 0x1c2a430cba9106d 0x10c43f888bb9256)) (q (w 0x1c0400f87090dfe 0x7b40cd4015802a 0x1d7a3f8c1bf003f 0x333a2cdc5930b36) (w 0x30024adc6970022 0x72450349658486 0x25f60db84c892f7 0x333a4c2c5a10eb9))) (q (q (w 0xa1c2a549d78d2e 0x1a1a2a5c5c904fe 0x1bdc3ae87650a1e 0x172434b8c4293df) (w 0x1b842b7876493ff 0x63c00881269407 0x281e0af8906824f 0x282e2cf85990ec5)) (q (w 0x282c37c85930de9 0x1b242b786f69417 0x2edc18080ae9423 0x24b459289c10642) (w 0xc82496c15f049a 0x2ba50cc30102aa 0x28a660085c91762 0x17242388bb10335))))) (q (q (q (q (w 0x15b43994a3f9802 0x22de45b86ea94d7 0x29e6441898f0619 0x2a1e00a8155022e) (w 0x1be43af897b0d11 0x25ec2e7848a92f7 0x2a1c0fd852b078a 0x38c1918155106a)) (q (w 0x281c17387fd002a 0x7244b74a87802a 0x2a1c4b7c7470dda 0x2a1e07182e70ffa) (w 0x30f42ba85cf1721 0x1ff45cc8a8b0d56 0xa1c4bf88829517 0x20d44bd830d0b9e))) (q (q (w 0xb9c3fe81171516 0x2a1c12681f501c6 0x1ff4071896f002a 0x266c341496f85ce) (w 0x1be43b5864892f7 0x93452a85cf0ebe 0x238c41a831d0446 0x39447a4a55822e)) (q (w 0x146c36d86f30d06 0x295608b88e314aa 0x2e640aa87f718a1 0x19f417a82c88fef) (w 0x1d340e4811f0fee 0x38c52a87470dda 0x1fde4b787fd002a 0x1c28581ad1a05)))) (q (q (q (w 0x300441f84bb0336 0x25be2e48b990612 0x1724121851310c1 0x45c4b78a7890c3) (w 0x120c3fb8861140e 0x2e640de496f802a 0x21844b78c510daa 0x120c00a87f7022e)) (q (w 0x2184471801490c3 0x21bc3e7885c92df 0x20a45e386c70ac2 0x281c18e82431106) (w 0x2114430896f022e 0x5424187f70b92 0x1b540728c848d8f 0x45c00a88610d8e))) (q (q (w 0x2c944e080ae8d8f 0x1f3e0008040815f 0x38c49a8109015e 0x42600a86c7125a) (w 0x24d408488830081 0x1b1c00a80e3125a 0x1fde0af87ce8213 0x217659289c118a1)) (q (w 0x1b1c08487370002 0x1f3c1864109802a 0x924191831d02aa 0x38c5cd8183030a) (w 0xc32084c0150212 0xc8c18e81550002 0x267c62b85da8003 0x15b423486868bb7)))))) (q (q (q (q (q (w 0x30f2363c5c70bb6 0x289c41f847b1a6a 0x12f41a484bb1052 0xc2435581271802) (w 0x17245cc893511c6 0x18ec63386ea8f9f 0x2116422844290c3 0x1a0a441c5c90c86)) (q (w 0x1ac4c685c9108a 0x21842ed851b1106 0x21162268829140e 0x2bc5618c0313f5) (w 0x2be3e78829108a 0x176e22685db10c1 0x2e242558251012d 0x192445986310c86))) (q (q (w 0x19c204bc44d0c4e 0x25c035898d18ce 0x25e43085db0a36 0x10441a891b1429) (w 0x20d450380af012e 0x120c00a81090f9e 0x176e633863a815f 0xc7a3e7c1550f51)) (q (w 0x1b144cb484581fa 0x161c154864f01fa 0x6140df81b70b1a 0x1fdc18648838306) (w 0x614441831d0646 0x246c04b47f78306 0x61400081b70546 0x1fdc5cd88350306)))) (q (q (q (w 0x2bc5cd87cf0082 0x49a000c0150212 0x238c19183090492 0x1ac4548b9902aa) (w 0x173c5608a070c92 0x5408480010ba6 0xaa40358b8e8003 0x31445cd81b70c7a)) (q (w 0xc8c3768309023e 0x2e640aa893511c6 0x18f403585d68083 0x38c0008041140e) (w 0x1b22000c0150212 0x10cc22a40158b4a 0x275a020c0dd0b8e 0x199204bc0111802))) (q (q (w 0x2fc2057c56d01ba 0x5a460a82e10fb6 0x4262e4831d063e 0xc7c18e824d02d1) (w 0x175e2d08aa888ab 0x7aa1e5c6410795 0x18c23fbca7703e6 0x3202441c14f00d6)) (q (w 0x2b8c46248a981ba 0x119c3a148b38cb2 0x2b62496c4891237 0x220a4b7c11f18ce) (w 0x24b44b7c96f18b2 0x2d6c24281ff0002 0x265e24281ff0002 0x90c35584ab12d1))))) (q (q (q (q (w 0x1dac532882f0ec6 0x119c41286f90cce 0x218452482230912 0x7fc00085c9132e) (w 0xc7418f8159090a 0x12140ff800108aa 0x48423c476b97de 0x1c9c3558c0311aa)) (q (w 0x27b45ad49978eb2 0x119c24489d78852 0xc742428243132e 0x199c2198742932f) (w 0xc7c4cb816893f7 0x12140ff80010ed6 0x12245ab873a932f 0x265c0ac8b150212))) (q (q (w 0x12140ff8001063e 0x319431d41098ed6 0x4265f781088ed7 0x306c242883512fd) (w 0x41838287106a 0x25fe084848503fe 0x12242148a5b13f5 0xb9c24281ff0002)) (q (w 0x2f8c29549978212 0xc2441a899693f7 0x4242428829024e 0x2bc24cbc97f089a) (w 0xc2466c865f0d42 0x25fc4cb8b5b1642 0x42424281ff0002 0x1a041bb8ac092ff)))) (q (q (q (w 0xbfc09386ab0cbe 0x44bf82fd0602 0xdde084848503fe 0x15624bfc56d0d39) (w 0x5641914997906a 0x218252ac247142b 0x12140ff800112de 0xddc084830114aa)) (q (w 0x6fc3628c2e8213 0x2dd24b7c185036e 0x20d4244848509c2 0xddc08481ff0002) (w 0x20d460d4377890a 0x7fc000810906ee 0x29ac3944109890a 0x1a1c2b6867a86ef))) (q (q (w 0x19ec287873c94ab 0x1eec3ea89ef0ada 0x22ec21986fe8a1f 0x12140ff80010caa) (w 0x105406841098212 0x1802068c13d0286 0x6ac07544159212 0x1a5a45dc2a3054a)) (q (w 0x56412049099582 0x27be45486428483 0x1be252dc159120d 0x29ae06e892b0ede) (w 0x23f253cc76f0dd1 0xa8c437844f06a2 0x30bc2c682830ac2 0x2a1e5e384d514b6))))))))) (q (q (q (q (q (q (q (q (w 0x1d8a535c43314d5 0xc4408488f71256 0x29ae53585710866 0x2a1a53ccadf14f1) (w 0xa0c22a88bb0026 0x2f1c26a8c2f050e 0x1dbc37944559052 0x102545c51b150f)) (q (w 0x24f45454a8d94d6 0x3741888109151a 0x1224233812e9517 0x23da097c4331516) (w 0x2132545c3110212 0x2a2c097484d804e 0x271452c875a9517 0xc4408485c70a36))) (q (q (w 0x3742198a8b09a6 0x2cda097c12f14d6 0x91c0b44a6b830a 0x614186831f063a) (w 0xc241204a8b8306 0x90c415831c8483 0x91c50a8a8a951b 0x35447d82a4848f)) (q (w 0x1bac49e873d0ede 0x23ee22683110212 0x27ea50ac11f0df1 0xa224fdc30903f6) (w 0x4bc47d4289819e 0x3543b786ea91f7 0x2d6c4954a8b825e 0x2aa607984850e86)))) (q (q (q (w 0x18c255ec5410b95 0x53c0a5806b023e 0x42447b88fa959b 0x5642ed48fb8622) (w 0x1d0c3758b890cf6 0x2b662d685ca8bb7 0x9fc56dc4d5185d 0x9fc2ed831e84ff)) (q (w 0x30ba13fc2a504a2 0x9fc55445db9796 0x9fe09788fb1516 0x1d0c3a08b730e7d) (w 0x1d945c486869517 0x7243af4aa98dee 0xd742274ae38df2 0x2f1c4e3858d081e))) (q (q (w 0x4bc5454ae789aa 0x23ec4e284ad15ce 0x3cc13f83110212 0x146c39e40f3890a) (w 0xc4408489c501e6 0x2fb2079c27f025e 0x9cc399412f84ba 0x9fe0ef850a84e7)) (q (w 0x340c780071809 0x113c1ec845491f7 0x13545e3858d081e 0x136458143d98b96) (w 0x2a2e0c1824908ab 0x2b9e5cc83091879 0x161a314c0110c51 0x68426e82a3157a))))) (q (q (q (q (w 0x3cc4958666957b 0x2c1e4718b2095db 0x2e64184892b0d55 0x2bb458384850562) (w 0x91c64086248563 0x68415480d5090a 0x2c1c3e7830c848f 0xac40c28183048e)) (q (w 0x22dc3b5424781e6 0x1dae184831e8563 0x13541ec89f90b19 0x176c14388448f9f) (w 0x13545e3858d185e 0x211623d85c68bb7 0x2d6a45bc0e71191 0x267c66c48c9890a))) (q (q (w 0x146c57886ab08ce 0x2e644718ae70612 0x1b1c28d875c95cf 0x281c57388610862) (w 0x164449e8a8b1192 0x27b418881090b96 0x2c62363c2470852 0x319c3128a5b0d82)) (q (w 0x199c33186650aaa 0x10c466c48c98ca6 0x2e64471830917a2 0x1ee63dc85ca95cf) (w 0x1a1a576c3110212 0x2182583c64718c2 0x281c5738b070862 0x10a44f680f31192)))) (q (q (q (w 0x91e3638a6b048e 0xc8c18f81f519b9 0x4bc2f7865e8d8f 0x27142d4826b157a) (w 0x218425687ce90c3 0x42424281ff138a 0x3cc32b82470622 0x32023e7c0f30cca)) (q (w 0x281c615864701aa 0x23dc5608ac30bb6 0xc4408482470f9e 0x23dc46786628bb7) (w 0x271433085950a36 0x91c18881090cce 0x11ea079c0f30bb6 0x91c2ed857711ee))) (q (q (w 0x165657683110212 0x165428d801d0e79 0xc440848935138a 0x3cc2ed8577048e) (w 0x3ce0df84c8803b 0x1a043d642478342 0x176e17e831c8b2b 0x113a3d6cc0f0a15)) (q (w 0x151c12347cf881e 0x23265b1873c90c3 0x29ae32984330dd5 0xc8255ec4730ab1) (w 0x1cca415c2431056 0x3232573c64700de 0x48c0924aed8b52 0x2c661a18b38824b)))))) (q (q (q (q (q (w 0x2892481c5a91205 0x16ac6134a258b52 0x23b62d088ec9643 0x2c8a1a3c3471409) (w 0xce43d54a05816a 0x2c8e2ba8c6e8f57 0x24c2420c56d1081 0x16744514931830a)) (q (w 0x28ee0a98a3a9147 0x331a59bc34119f1 0x167429e4b3982a6 0x20660c188188a7b) (w 0x15f25a0c5d30afd 0x62c3d14b4f8b9a 0x15e62de85788f47 0x1522428cbb710a1))) (q (q (w 0xd1a5abc4ab0b4e 0xd0c3d543478676 0x228e2ba88a28f57 0x345219cc339166d) (w 0x15d429e4b378baa 0x21d62ea88748a7b 0xb3a108cbb70421 0x7cc0cd42cf830e)) (q (w 0x2a5608a8a9496c7 0x2dd631d856d0c8d 0x7924bfc97f17a1 0x1b043764b7b83da) (w 0x1d24070873696fb 0x299432e40e1803a 0x1bb4360867d02aa 0x155439b80e1138a)))) (q (q (q (w 0x38600e874d0e92 0x171c41989c516f9 0x3845ad879b0cfa 0x15542c9831103fe) (w 0x11ec3a687490e96 0x22a43a040e1803a 0x198a5bec6470cca 0x199a5bfc6451152)) (q (w 0x19825c7c55514ca 0x199a4f7c51b13de 0x37462c864b0d82 0x2e3c4f789c5159a) (w 0x19244548666971f 0x11ec5c785c70b26 0x1b0445c4b7f96fe 0x202428d8661138a))) (q (q (w 0x192c33186670aaa 0x202623d8b7f086e 0x146c39e89c50561 0x1d0c39f85930b8e) (w 0x2df4404c47b1012 0x3840ae816502c6 0x7fc49e883281c3 0x166447b86ec96fb)) (q (w 0x1f445bfc5c70e9a 0x2e3e00e80e116fa 0x198432188a90e79 0x3843dc851b127a) (w 0x22a65c7816302ca 0x2ea603580af029d 0x2dd45d488f70561 0x5740b281631152))))) (q (q (q (q (w 0x31c2070c0e1171e 0x20cc2e342b1803a 0x1d243a6859303fe 0x110c1ec48a9803a) (w 0x7fc158851d0e56 0xac600e87171052 0x22a21ecc76f0dd9 0x2dfa158c0e10562)) (q (w 0xac600e82b116fa 0x18f403589d90cb9 0x22a43cd8b929153 0x1bb4188863d00d6) (w 0x235c33e479b91ee 0x1e6c0af81590cba 0x15c43a488f70dda 0xac600e87370562))) (q (q (w 0x146c3d389ef0e79 0xa0c00988ba8f37 0x13544f68c2f06ea 0x20a4660879b178e) (w 0xac407087a702ca 0x22a62ce873e8f37 0x24f43418c610c85 0x5940ae87b90a36)) (q (w 0x19123cdc2b10f36 0x318431d47b998c2 0x1f1c0b287b90ae2 0x1e6e158879b02ba) (w 0x150454680111175 0x172c5e384d50aba 0x57447b882910d2 0x38415887a70f36)))) (q (q (q (w 0xac63d4885c81c3 0x11422a0c6c10cf9 0x1e9e251879b9316 0x2fd23dcc8b90dd5) (w 0x454344485d85ea 0x22ee23686709173 0x221c46bc6c10cf1 0xf743f687330dd2)) (q (w 0x1e6a45ac8b50f4e 0x265c3a6479b905a 0x1a224cbc74b0e92 0x21124f7c64918c2) (w 0xbf45e8484589a6 0xbf42fa4b7f85fe 0x239c2514b8f85fe 0x127c22089229727))) (q (q (w 0x2ec6070831e9753 0x2d6c32e80dd17a5 0x1e6c2514bcf8e6e 0x1fd23cdc3ef049a) (w 0x1e9c1a1835d000e 0xc1c622829507ba 0x22d23fac79b0ed6 0x20243b0875d138a)) (q (w 0x2ec45e7879b0fea 0x3843d4801d03fe 0x1e6e422851b0a3a 0x155437683070a81) (w 0x1d243a682b118a2 0x30f2158c7a90e96 0x7d43d482fd138a 0x12822a0c31f0646))))))) (q (q (q (q (q (q (w 0x1ba23fac3dd1686 0x27bc2aa87f511ae 0xac42a082e70b86 0xc7c00e832303ea) (w 0x281c070851d0a36 0x1fea404c8450f36 0xd2c30c83470986 0x202438f87310eb6)) (q (w 0x3a401e810d0882 0xc340c682850542 0x15043d58a070f52 0xc7c19181f50562) (w 0x147428d879b003a 0x3112142c0e1108a 0x2e643558bff0fea 0xa1458342a185ce))) (q (q (w 0xc8c0fa82b10542 0x14743cd8a07063e 0x743d488450b86 0x34314428581c2) (w 0x25bc0c78909000e 0x7d4414857705fa 0xc7c4c78ada8543 0x1e9a142c0e1050a)) (q (w 0x75e45584a303ae 0xac614288f71925 0x6dc15188610b95 0x25fc183850e8883) (w 0x23dc0fa82b10882 0x1c42158c2851762 0x24f414244419a72 0xac607083230562)))) (q (q (q (w 0x3400881731611 0x143e600818f000e 0x150639e84370cc1 0x7d426187fb1879) (w 0x262c10888eb0ff2 0x2c6414a83dd0942 0x2df42fb871d0e9e 0x24f43d482b10a36)) (q (w 0xa14070801d1762 0xa16134817681c3 0xac637584310dd9 0x18660d388131385) (w 0x38a314c06d13b1 0x151c15146eb8f42 0x1d3421887428a8f 0x1f0e18487c28f37))) (q (q (w 0x38c3fac23d0c31 0x190a070c0e10ff3 0xc1c671480980d6 0x21860c28cb0908b) (w 0xc26184822f0639 0x18c229cc5550a71 0xf0a455c67118c2 0xcbc0078331010a)) (q (w 0xac437b48b58012 0x235e1f989cc8563 0x3ac00980b316f1 0x84c16f496f854a) (w 0x281e60189ef8546 0xb8c170826902e9 0xb2e12882ca960f 0x107a456c5a91159))))) (q (q (q (q (w 0x5dc5d1441f80aa 0x2d0e2d381790302 0x86a533ca670ec5 0x257a5bec2390332) (w 0x2ec1fe40bd817a 0x2ec605d83fa92bf 0xb1a5dec0b91779 0x69465342c7911a)) (q (w 0xcbc19883ba911b 0x12e425d8526979f 0x2fb6121819a97a7 0x14b25ffc0650f21) (w 0x19c18b486590ca 0x303e26a89f8980b 0x135426481b71299 0x4c5574c15988e))) (q (q (w 0x1b6a60dc3350666 0x1a43654c278ade 0x2e9e5d3852a80d3 0x1d7261cc06d0c91) (w 0xae44314c27984e 0x310e1f989f49883 0x14aa2ebc5d70e09 0x14643824c5d995a)) (q (w 0x69c5d34c5f8dfa 0x46a635c23f18c3 0x2a6c3244c6d82ba 0xfac0b084a298df) (w 0x31de53e80e298e3 0x12dc0c384b91139 0x1cac28c87469907 0x32360d38a36990b)))) (q (q (q (w 0x8ea1f6c23f07d9 0xad45d0415982b2 0x1d942ea870a991f 0x2bdc39a45d58fd6) (w 0x2bde29d85c68fd7 0x324e13281cd0d2d 0x298222ac18308a9 0x324c1704a6184f6)) (q (w 0x2f4c2a74c9385c6 0x2a660d48a988a9f 0x2884028812102e9 0x173c39a4c9d97f2) (w 0x4840bc4ca78e56 0x2b860ce8ae09957 0x1e4c090817505bd 0x32aa530c27b14c2))) (q (q (w 0x48434c4cab8246 0x4940064cb18246 0x32fe0ec8174824b 0xc4c11182e715f1) (w 0x33761808ce2998f 0x243a671c06d0c61 0x88c43a4ce781b6 0x33e64c285c699e3)) (q (w 0x1982663ccc7062d 0x9245f645a18b42 0x28840288bf897db 0x221e443873299fb) (w 0x15be2b785730ec1 0x15bc36e856b0dbd 0x1ccc28c875c8adf 0x1cd428c875e9a07)))))) (q (q (q (q (q (w 0x11741cf848a9a0f 0x342e087845e873f 0x1cfa686c5cf0ec5 0xdb422e4d0f937e) (w 0x2a841df4d158b76 0xf7424081131a2a 0x1c7c541868508c2 0x343c3424aa18ea2)) (q (w 0x1284224866302ba 0xf7455088890902 0x1c1c2e887629543 0x2a865158aa11a1f) (w 0x1b40b189d90cc5 0x2a8439881650c8a 0x1cfc3b185d10e0e 0x112446286629a2b))) (q (q (w 0x345c48284a49a2f 0x1d8c2e887070e7e 0x17d2482cd150226 0x34563d4876b0b5e) (w 0x1c1c482868502ba 0x343a482c7630ba2 0x5746874d159a2a 0x26343424d0f9a2a)) (q (w 0xfbc322806d1a1e 0x24165508731120a 0x1bfa550c5bd0845 0x1b2a687c7430ba2) (w 0x199a68ac6e10ba2 0x38a68bc6550ba2 0xcbc6074d19847a 0x12dc12a4d1b938e)))) (q (q (q (w 0x174437d4d1d866a 0x16f44854d1f8e4e 0x34961f984229a43 0x347c12a881f1129) (w 0x6dc6034a8d951a 0x13241ee8bcf06a6 0x2a345818d1b138e 0x12f42e485a70a7e)) (q (w 0x2a365e385830aba 0x13ac26481c909dd 0x1c143c886e2980f 0x206412484eb15ba) (w 0x12044fc8c010472 0x88c546855d0b96 0x2f1c2c184451606 0x8e40db8c0689d7))) (q (q (w 0x17443af86f90d56 0x15742df85bb09d6 0x149c28684451606 0x2f1c2c184bd04aa) (w 0xd344858d1489d7 0x1aac0db84cd0d8a 0xc442e88d0f0cce 0x1b2a3c8cb030b7a)) (q (w 0x343c32a834d1a42 0x6dc12484cd0d8a 0x10a42758791012e 0x2a342ae84bd0892) (w 0x207c5e385831606 0x12f44f38255112a 0x172a275cbc70b06 0x316c0a74791892a))))) (q (q (q (q (w 0x2fb43c8852c9033 0xcd41988d1f0a16 0x160c54684eb06ea 0x13ae5e384bd0aba) (w 0xc8a3c8c2430f45 0x13ac4f647a38932 0x1daa275c905137a 0x144c357476b82ba)) (q (w 0x2c6c44a8a0f15e6 0x337c4f3852d0722 0xce426a8931167a 0x147c07746af976e) (w 0x14c4357481f87c6 0xdd456c46af89d6 0x14c44f68829092e 0x241626a89e709d6))) (q (q (w 0x2a360a5876f18ad 0x2812357c23d0d5d 0x3ac00882fd0fca 0x300c15282a3033e) (w 0x2b665618a131052 0x53a5f6c06b0c75 0x316c0b2815d00ee 0x2414071816315b2)) (q (w 0x223a03bc4eb0a62 0x1abc03b41a38346 0x1abe0e6869c80ef 0xe9a3d6c1db0f59) (w 0x16f418b43a7869a 0xefc0c88ad0911f 0x132411186c30902 0x2c6c3b9879d181e)))) (q (q (q (w 0xdd421f83e3095a 0x1c7c3a889ed112a 0x135425a86dd0b8a 0x2b66032814e95a3) (w 0x1622603c2fb0ec5 0xbc1aa4c5796c2 0x258c57084451566 0x271425684ce99bf)) (q (w 0x11ea68ac1ab06a6 0x8442514ad195a2 0x348623387629a3f 0x341621489ed1a09) (w 0x74071823d1385 0x1b742de871f0e0e 0x270e5688749096a 0x270c39f8d0514cd))) (q (q (w 0x2f1a4e1cad10e92 0x2c0754a6796c2 0x11cc5d24ad18006 0x254c0fb88dc96c3) (w 0x34162898b3c974b 0x171a693c8790131 0x32c6934d299386 0x23fc39840fb81f6)) (q (w 0x4fc08080a09a57 0xda401f410180ba 0xda603a83a8807f 0xea60b088e70949) (w 0x13744f2862d0695 0x6960d2877c8c5b 0x5da696c3f315d9 0xb920bbc0230102)))))))) (q (q (q (q (q (q (q (w 0xf0a697c2690166 0x340411043f187e2 0x76414f8c030436 0x2fd4339429f8b56) (w 0x29c62d58a7097eb 0x70c476c4a711d9 0x34b62a98d2c9a03 0xfc2698c1a7099d)) (q (w 0xf745d24d338062 0x2e7e1e28b9e9a73 0x171a084c1090e01 0xe0c3d64d3b8b3a) (w 0x1eb624085c9163a 0x38a4b0c1ab12c1 0xdd44b94d3f8472 0x29942754d4189aa))) (q (q (w 0x112468b8d0f0852 0x17523d8c7b10baa 0xdea2eac7b113da 0x16ac13f47b18712) (w 0x343e3b38a8284ff 0x1e0068007156d 0x2ade1198ab914e5 0x279a553c00b154d)) (q (w 0x19c0344ab989aa 0x345e06a891280d3 0x25aa1d2c06d0749 0x351e26a8d4393ce) (w 0x38a6a5c5d50b8d 0x31d432e4d4d959a 0x353e2ea87010daa 0x3546281838701dd)))) (q (q (q (w 0x171a6a9c23315f5 0x76c6634d5586ee 0x25ac1ad84c69aaf 0x171c240804492d7) (w 0x1a9635286fc808b 0x22042a5819d0019 0x11c43d6804f1642 0x76c24084ab14ee)) (q (w 0x2bbe577821e8f5b 0x17524c1c9830b19 0x17245824b218646 0x107620e814a960b) (w 0xc726accc210ded 0x302c2e48c0d140e 0x30f2503c18d05fa 0x28a42ca846d11d2))) (q (q (w 0x192a2cac48119ba 0x5940b186270c52 0x192e05e80ea8c53 0x16320acc30102b1) (w 0x14aa474c2a9142e 0x16a45104a2987c2 0x13044f5869c99bb 0x76c65e821b153a)) (q (w 0x1e941578c9a9ab7 0x1744738b8a9abb 0x123c21788e69abf 0x4140138098885f) (w 0x1eac5418ba89ac3 0x82c07081168f57 0x238c3d48cd89ac7 0x33ba471c20b02aa))))) (q (q (q (q (w 0x239c250863b07a2 0xf4639d87131672 0x10a41e8892b0e6d 0x1754081810b0262) (w 0x106c1578037021e 0x249c050403791c6 0x24d401b874287a3 0x10a4496403791c6)) (q (w 0x43c4f9810a8837 0x238c20d82af006a 0x1cec3898b390e6e 0x2e6434e441b8baa) (w 0xde01b841b0482 0x106e1b785191221 0x129401381390131 0x32c06083e501e2))) (q (q (w 0xe40a9810d02a6 0x1cec38981530216 0x92c08041398072 0x4e4247849511ce) (w 0x4e60a9873b0e26 0x50c06483050d39 0x2ce42478153085e 0x1c4c39d88e700ba)) (q (w 0x238e5498098885f 0x10bc08782af006a 0x54c24a88e700ba 0x1cec3898b39022e) (w 0x32c4f98104885f 0x1c4c0a984a507ca 0x3582488c0350e76 0x244409981310922)))) (q (q (q (w 0x54c08782af006a 0x4c639d87131672 0xb8409e8281003d 0x18fa099c5c905c6) (w 0x4cc0504281860a 0x16c6af869c8267 0x2a0c248803b0266 0x1cec3898b3902a6)) (q (w 0x32c1f241338502 0xa040998141094a 0x45c0a9842f0262 0x238a099c7130e76) (w 0x4c424a88e700ba 0x4cc01c8139021e 0x54c39d87131672 0x325c6484131822e))) (q (q (w 0xdc241800100fe 0x4c40a98117055e 0x2342fe4133830a 0x1943358104811b) (w 0x304078810a8273 0x4e60a980390272 0x54c09c80270215 0x280455f41398072)) (q (w 0xf1423089270202 0x1cec389848d0912 0x614098873702a6 0x45c49a86ff0baa) (w 0x14b2080c4290266 0xf9c05043e589b2 0x32c43c40a180ba 0x1f144458153011a)))))) (q (q (q (q (q (w 0x28450087410f1e 0xe40a9873b0e26 0x4cc08b89350baa 0x402046c1390852) (w 0x23609c808d0446 0x54c4938617013d 0xe40c281310e6e 0x23408b89350dfe)) (q (w 0xe40a9810c8143 0x21e2080c0a10852 0x404065873b0e26 0xd2c017836a821b) (w 0x16402e810b02fa 0x43404f8099037e 0x10a408080cb0182 0x1cec389808d0142))) (q (q (w 0x2e2a01cc03902a6 0xa040a0808d8c22 0xd446180c9022e 0x8ec2ea81310e6e) (w 0xcc34e828102a6 0x26606a8039022e 0x1c4c04c82af16f1 0x172408b80390502)) (q (w 0x357401a81028133 0xcc34e80c90132 0xa040a985c90706 0x2cc204cc1170072) (w 0x2d44082874119e2 0x4f46438397081a 0xcc34e80c90282 0x4c43698713006a)))) (q (q (q (w 0xe4140823b0dfe 0x54c04c8037022e 0x1ca411f8a28813f 0x50428b861f0a32) (w 0x12d43a1869d0192 0x16ac2d480330e7a 0xa0409887370da6 0x26401b81170072)) (q (w 0x3574357403382a6 0x27c019827b05c6 0xa040a98099006e 0x349a019c1170072) (w 0x15c1c4834b0076 0x32c06087a503a6 0x1c4c02d813d0286 0x45c01c82810e76))) (q (q (w 0x4c40198001006e 0x1646ae403b82a6 0xdc34e80c9027a 0xa040a981310002) (w 0xcc01d81170072 0x1d042e9808c8077 0xe5c02d869d16a2 0x1cdc3898141027a)) (q (w 0xdc08b80390502 0x54c09880330002 0x3ea02bc03b006a 0x15c064869d00b6) (w 0x54c01c873b0e26 0x1a7402d8d2680af 0x1cec38980cb0192 0x174c308405982a6))))) (q (q (q (q (w 0x4141cb8a010e82 0x15c02c8141027a 0x1cec389803b006a 0x45c01c82810e6e) (w 0x4c40198001006e 0x146c30f403b82a6 0x16a439e84b50e86 0xcc35c803b0b56)) (q (w 0x45c09887370da6 0xcc032866a8067 0x4f404581028077 0x45c01c828102a6) (w 0x120a01dc03b0066 0x54c157803700fa 0xde01981170262 0xd424583c507a1))) (q (q (w 0x1e940268af4806b 0x118412085d5006a 0x32434e805b0286 0xcc01b803b0182) (w 0x4c439b80390502 0x1412019c11702a6 0x144c0e685ab1ab6 0x147428c80e30e7a)) (q (w 0x1b6a01ac7290312 0x196a01bc73d0aea 0x81c44740398066 0x44c9865a8077) (w 0xec39487e90b96 0x1b4c25a85a90b7a 0x237201dc1ff022e 0x10a41e289f1197a)))) (q (q (q (w 0x1e3c2de84890916 0xec07186d3096a 0xee39b891b0e6e 0x196a026c9bb153d) (w 0xc5c159858d0892 0x1e3c2de803b09aa 0x8bc57c403b8da6 0xd5202bc1cd05fe)) (q (w 0xd741dc802b8056 0x674570896315de 0x1c4c2e580570d3a 0xb3a02cc5a90e76) (w 0x16e3c781830e26 0x22e2248c5b15bd 0x16e01d805b0dfd 0x2cf462d827d0295))) (q (q (w 0x1e3c2e582430002 0x45c36984b50b52 0xe740458482811b 0x1fa404640998f1e) (w 0x38c2d480990e52 0x237c02c805b0d3a 0x1b4c25a803b0dfe 0x16a42e581170f1e)) (q (w 0x163436984b5022e 0xbfc34e403b8f1e 0x135401d405985fa 0x4227403b8f1e) (w 0x1cec3898b1a80b7 0x20b402d408d89ba 0xec4b18223011a 0x156c2c3405b8f1e))))))) (q (q (q (q (q (w 0x137436984b500b6 0x12d42d485cb0f1e 0x253202dc1170da6 0x12d43c7805b1966) (w 0x16e01d82230da6 0x2b1a046c67f1aa5 0x1a7451289f1080a 0x2cf446e8391011a)) (q (w 0x1e3c2d4873b0e26 0x88c08b86d3096a 0xb7a04cc05b0076 0x2cf433f8b6311c2) (w 0x1cec34e84d5188e 0x1b4c25a85a90f1e 0x16c01d8223022e 0x2784272403b8132))) (q (q (w 0x6242d484d50b96 0x16418e405b84ca 0x2a5c423805a813f 0x1e3c25a80990076) (w 0x201dc6d3022e 0xe9c266405b82c6 0x9942a5886a8133 0x3cc54e40a18b52)) (q (w 0x175455f40c1833a 0xec2e340f38dfe 0x40602c831e81f7 0xe2081c03b1a75) (w 0x1cfa01cc67b0566 0x2cdc3a041038206 0x4362238c708217 0x4c60a680650ef9)))) (q (q (q (w 0x355a099c1a90045 0xec426541398b56 0x27a209ec21f0a5a 0xd6c015417d8366) (w 0x6741f2821f0996 0x2f1c3a041b389b2 0xefc2e482de83a7 0x21443b9821306ae)) (q (w 0x624143828310de 0x27b44fc864f081e 0x1cec389811703a6 0x74e3a084d50992) (w 0x76c34e88f1178d 0x2d1c0e985ab166a 0x1bfa0e9c1170e82 0x8ee11e8207957e))) (q (q (w 0x9f629682418446 0x2be402c87c5169d 0x1c4c08b84d10a42 0x25aa167c5770076) (w 0x172c263827d076a 0x76c2d5850b0e26 0x15dc120427d822e 0xb3c13e42418b9a)) (q (w 0x76c2828241153a 0x17342bb81170b56 0x14a464a8b028483 0xa0413d8d5c84fb) (w 0x8f443a86fe859f 0xe5e369836b8446 0xec1d3c7c50af9 0x1f921e8c5cd0aee))))) (w 0x1d0c1e883e780b2 0x3d1822e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,68915929865478614002499726),(6,1026919682631073931),(8,1026919682631073939),(10,102266796204086),(11,1049461873043996824),(13,1324083581899038743),(14,869295341987176495),(15,1026919682966642856),(17,932341341542989959),(18,11677851755),(21,113263121064079),(25,819741454113054806),(26,927844339186262102),(27,128655075237994),(28,55011474735592309126520860),(29,12214788182),(31,977373488317800582),(32,4722897968105324732441),(33,702640712545918992),(34,8302039206262865772622),(38,9003105601990885343419),(43,9224245841297908555949),(44,869298644482064470),(45,1004408831453962393),(51,1116992773347090489),(52,1116998272919207993),(59,1121520015226708097),(69,9187491977932741140527),(70,9224493539827169747117),(73,47832514355250),(75,9224466536920633409704),(76,8560036908217884336142),(77,62871780364736984255660168),(78,481920898216353809),(79,869297544232239190),(80,1094498969231777973),(85,8154433764212744593544),(86,100063880339482),(87,1116976278458261527),(94,14161469587),(96,124256559382697),(97,119309226336310),(104,465519862336850895076083253388),(105,1089973376486105234),(112,1117014766332076160),(113,1425454),(118,12215058583),(119,9224435015574619799756),(121,1116998272918667312),(124,1126029114627023021),(125,819725509113790550),(127,73752481730196617297141913),(128,869297543695302742),(129,1089971173972623446),(132,67708074011067850603102255),(133,9149972405865710739473),(134,1013431975439179921),(139,12483739734),(140,67404514305009850864844948),(141,616563056637872157411526312093),(146,68916999808162835058630795),(147,1026921332435419304),(149,16711590067),(150,873798942822842502),(151,75566497671438364191400110),(152,1058448728514674714),(153,113811198918791),(154,136901748514995),(156,71031550081329409496195128),(157,121508719665298),(158,8560307177528283750566),(164,136901748514966),(172,869297544165040273),(181,616567590478657614793131081902),(182,563013179299782685),(183,282280554095039643588122443794),(184,23757406307),(185,873790146729820294),(186,873792345753075846),(187,512565815771121345115649622159),(188,124804368777350),(189,14905419600110310195234),(190,31737992437986521508053026),(191,873793445264703622),(192,873797843311214726),(199,107214464712872),(201,495439392874512422),(202,123708011577489),(203,3959603214),(205,1026919682631098536),(207,8412557571358731853959),(209,75566276283484032883556508),(210,8670811988390866698375),(214,819750800968704134),(215,16242262139),(217,1017926777295986857),(218,14564352151),(220,7969817691493806317718),(222,1008892084881121335),(224,927847088032055318),(226,11677122577),(227,1013431976714281105),(231,68915929865478613935382674),(233,8929242045258511876182),(235,614088989948030818806362538136),(240,837765199746654346),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,1053944579064422538),(245,133606502392010),(258,584378731347335076905867608251),(259,9150449851752541503536),(261,12886425686),(264,995414828620726448),(280,864791194482958400),(285,74960116228183189011218480),(288,581900129488339997243623768150),(291,124257096310953),(297,127558450012336),(298,1026944424327389378),(300,36272091640008663909163026),(301,11289920815357093109778),(312,837769598330101906),(313,1117025762320244814),(314,136355885498580),(317,9224218816400803995787),(318,619040750363300644601374040234),(319,1058470170803527819),(320,851283145185796182),(322,7158178974346951868550),(324,9002970478057132277917),(327,13087719598),(328,4722902446963457187863),(330,123709555335328),(335,4766930814040091064588401508540555),(336,9187347847351838892209),(342,8264983604474263158880),(343,842259452384034902),(344,1117015865373171770),(347,563014828969910319),(350,68727597441077),(354,851243555451494426),(355,6752183937996037775386),(357,806211407468380186),(359,619026543603266698350641070166),(376,113263389532303),(377,6457108101410201280571),(388,106114617548957),(391,75264303267662586780950722),(411,14794739153262386675778),(412,1121521666641961136),(419,1058473470882119885),(423,544999333096251417),(426,113263121064070),(427,100067437764751),(433,16711819465),(435,4464643538426859544626),(436,495439394686681135),(437,797233349432885303),(440,1116978477548625975),(442,75264303285685782591512770),(443,136353267245134),(445,113263389532298),(446,128656552321162),(447,128656686538890),(448,9150143560244408016944),(449,8228094636420488208523),(450,75566829685807893840019594),(455,1026942225639678146),(457,13892919441),(459,819752450705530966),(463,38690127733175009847926810),(465,58829241442374),(466,495439944778072081),(467,5030513005691547555113410560327766),(468,564568668108990981562980049041),(483,15839338695),(484,15839338672),(485,810742502202146832),(486,10469687310),(487,68727597703255),(488,55012581909562691429400662),(490,4722929493302716325947),(492,123157785346070),(493,9150639005139001606187),(498,13960085673),(499,869297544165130326),(502,13490315409),(504,8634076139426088599690),(506,127557309046929),(509,14228807826),(510,16242073746),(512,824254947465371707),(521,4501550550019692224577),(522,9187573048223659794598),(523,1103480874954039442),(525,58830382293009),(526,65426781003802),(527,999913480378474635),(533,1103507265045233832),(534,122408203798455938494070850),(538,63227824889926),(540,534850549461091679044518412422),(544,7919394838),(545,9187537019978007462041),(549,16711753881),(550,1523835),(554,15704916137),(561,12483518599),(567,9224435015573008933037),(568,8670987650768647307402),(572,67404772626995722361127058),(573,16644980855),(574,133603213631638),(579,819754099772031030),(589,133606435135701),(596,129206375022737),(598,16242262243),(601,15168250054),(617,1982587),(629,136904298209394),(631,8375371309099063795754),(640,138004951490731),(647,1026933976819138728),(651,130307833176236),(665,14905523218638552064018),(667,616564265231199967617458257975),(668,37783433413511580656353330),(669,1917051),(670,517967839056322615),(672,1053925883809448025),(675,1130537112367980710),(677,1094498969231794357),(679,136904902942928),(683,1008892084948238401),(684,563016481593065532),(689,134706416484532),(690,136355885498548),(691,136355885252788),(692,1130538209128112274),(695,136355683680375),(700,4612231019409416134716),(711,1094503915893080198),(714,4564094340416717814422663802626127),(717,15704481907),(720,128653062004760),(727,106115020095645),(732,73144734998168367792832568),(746,1572993),(747,8633940968207362293786),(748,14351864145614343323654),(749,106115422920880),(750,14942159955973048975366),(751,14315123789751604543522),(752,127557241938065),(755,3318037),(756,14499591230488700059682),(757,15705178313),(758,68915671624575129729958038),(759,1126006022265520301),(760,10884029392041627942946),(761,3186995),(762,1089970077414260850),(763,128656685785135),(765,1089951383434608754),(767,9150679564477307453650),(768,16712106153),(769,702641815480746012),(770,1116972981198831736),(771,6752183931398162604046),(772,1053922586415644778),(773,129206576324753),(774,8389402712),(777,1818747),(778,15168250022),(780,12282364079),(781,752161614132011022),(782,1126029113016328365),(784,436896997308817433),(785,1067477368581750919),(788,68009198521700650716880924),(789,14228807859),(790,616563056674743127011724116137),(794,62266653421680964301078556),(805,950360136890900614),(806,684627416971264024),(815,810742502202212376),(820,70377133580368),(821,1237006),(822,9039931538342447481026),(827,63228093325338),(831,16711655597),(837,819750801304248454),(839,819735405792378934),(841,837749804301860922),(842,864771402066083904),(843,1026919683100868776),(844,927821796849270862),(846,98967590600790),(847,1008886590141939808),(848,5838954521),(849,68726658031645),(850,9150512907648506642489),(851,70376663924843),(853,98967590600828),(858,63228093325386),(859,70126110248358183530201282),(861,9187568545173586993324),(862,8966180598542350532802),(864,4722929496602458939421),(866,133603213631654),(867,1103488024061411484),(885,12953321518),(908,1876174),(937,74960116241692341310070841),(947,16711876809),(948,999912930287362190),(949,123708011552925),(950,576496490189807633),(951,483350),(952,136351925075990),(953,128658431410379),(954,133606435258566),(955,70376663924795),(956,4722911482203211235383),(957,564567761303963822196887404686),(958,1058448728514674830),(959,100617059246215),(960,5838954551),(961,12214829175),(962,12282380311),(963,8191286724913870004363),(964,483342),(965,1121449639703748668),(966,136351656632407),(967,16644489335),(968,9187433426190589239469),(969,8965991420966902775942),(970,562985691509047322),(971,9224435015571264102539),(972,3691192334),(973,123153624801369),(974,127558516924591),(975,136904365760687),(976,12953444512),(977,1013432525732192432),(978,80273610948694),(979,74961702850853658038632600),(980,12953395360),(981,68917073752772812899328153),(982,73450914538247790918066351),(983,1597563),(984,121509860958346),(985,80273610948732),(986,869296994744795292),(987,8412728724089973891266),(988,1116994972370542650),(989,16644014199),(990,1117005969500332110),(991,9187505488183881728194),(992,105565331054656),(993,869290946961080477),(994,1116998272918667321),(995,133051376918556),(996,100617260753046),(997,1117015865104736310),(998,1121529912374952103),(999,1103505068572344472),(1000,136354475204704),(1001,1067482319941173442),(1002,136351925067834),(1003,1013429225385042039),(1004,1126033512875180210),(1005,1004406083547447435),(1006,1062978718233223343),(1007,1116998272918937664),(1008,1117015865104982112),(1009,133053792837696),(1010,12953551023),(1011,133606502391978),(1012,16779059407),(1013,927827290380312637),(1014,123709084893262),(1015,16644833409),(1016,1049464069583937707),(1017,13288988841),(1018,12953510063),(1019,133606435012781),(1020,12953509934),(1021,103916131229862),(1022,15704998011),(1023,1053937981860438171),(1024,100617059385486),(1025,914331341415366795),(1026,8191291231261269811339),(1027,85766269542459),(1028,1053921484755820559),(1029,842269348726947979),(1030,1053928081825734717),(1031,927847083804196911),(1032,927847088032440384),(1033,1597606),(1034,1013423727357304998),(1035,783706608773414958),(1036,12215058446),(1037,9224489063168194805970),(1038,932347939015483531),(1039,75566534745091940000866510),(1040,128658431254704),(1041,8633913992245169733770),(1042,79171347521552),(1043,9224241334399477915818),(1044,2040037),(1045,127556302250144),(1046,14564270256),(1047,128649974784093),(1048,1053965465556877359),(1049,1053965469784858720),(1050,15033663581),(1051,1126029113016426669),(1052,576523981403381807),(1053,68723839270941),(1054,48384350666807),(1055,71335294344913888814252206),(1056,4722911482202070384665),(1057,517946946456313882),(1058,123708011618461),(1060,999912930018443345),(1061,130307833036972),(1062,8965959893569615552647),(1063,8596759265629327753272),(1064,1121523863584637100),(1065,1089975025887764626),(1066,8191291231259122057351),(1067,4501523500931586908202),(1068,53199193063047703353057306),(1069,119310837670022),(1070,563016481592795165),(1071,16712097973),(1072,1089973376687399081),(1073,8338820100567148716054),(1074,1044949471349710904),(1075,1116976274834137143),(1076,106115355713692),(1078,5030592224787118172341285293580313),(1079,1026937277300465858),(1080,1126029114626760843),(1081,1126029114626662539),(1082,66524816007216),(1083,576496490391207965),(1084,1026937277300359313),(1085,1116999922856960055),(1086,531455546046693401),(1087,545000429789265945),(1088,103915594293390),(1089,837748699420811286),(1090,103912439291952),(1091,1117025762320228430),(1092,123709823844559),(1094,70729798237272470224715911),(1096,7084252354570109820987),(1097,1026942225639629000),(1098,9187505493132019597506),(1099,8412692695292619317442),(1100,37783433413511580656353362),(1101,73450951170489219281182748),(1102,1044959370579132584),(1103,1026942225236975816),(1104,4058639506978097152017),(1105,522480784532529207),(1106,549502382632525853),(1107,123708951314630),(1108,16241352790),(1109,837755302262030383),(1110,1094477526070542490),(1111,1004408832326475930),(1112,12953428128),(1113,7600896313671134404686),(1114,999912929817378960),(1115,100617461899411),(1116,85770228949019),(1117,837755300987248698),(1118,1126033512673812693),(1119,576496490391142429),(1120,63227824889911),(1121,1269782),(1122,5838684185),(1123,1094498968359362743),(1124,1053965468308422745),(1125,563003284097818672),(1126,8302034753246612430993),(1127,576527830633832558),(1128,549502382632525850),(1129,14027399334),(1130,8228090130622240235674),(1131,116006597615641),(1132,66524816048184),(1133,129757942915241),(1134,16711811248),(1135,136905507012789),(1138,58830046748731),(1139,8412728726838417309849),(1140,9187523497083960484006),(1141,1053969871456149712),(1142,124801751048234),(1143,9039949550541262422189),(1144,1126034609567867050),(1145,5301813265),(1146,3959660566),(1147,16309272763),(1148,515043509127709532471063355532),(1149,1026919682631073959),(1150,67103057766500568564818064),(1151,576527830432210991),(1152,12282151047),(1153,1099011914909311159),(1154,1121520014756946049),(1155,12953321617),(1156,810746350761476216),(1157,4353827965996116664345),(1158,4722911482202070376473),(1159,237590),(1161,5301780497),(1162,9224430486133851676826),(1163,576527829895405623),(1164,127556637827241),(1166,70377133752430),(1167,864776896872423488),(1168,5838921754),(1169,68917073752787110040453280),(1170,1017926777765748870),(1172,15168102569),(1173,70377133580376),(1175,71637488888306755050234054),(1176,16712089769),(1177,576529478290440221),(1178,106115422724249),(1179,846779546565165203),(1180,102266795638811),(1181,1094503917638238408),(1182,16309379294),(1183,114907555831900),(1184,9187537022178440257730),(1185,73450914385104509913620614),(1186,5838921742),(1187,563017027993165874),(1188,999913480378728583),(1189,563017030140837962),(1190,136904902574249),(1191,123708011675801),(1192,109413689245831),(1193,16712040656),(1194,114907555831896),(1195,4353949547791886106646),(1196,1089999766509469807),(1197,75566829870479118196637864),(1198,130306155225248),(1199,16242073755),(1200,124257096319111),(1201,16711876777),(1202,1022423230366228648),(1203,136904365760681),(1204,9224493566767821938869),(1205,1044959372391334082),(1206,124258706907271),(1207,619026846056118565188234576006),(1208,1062963869859192888),(1209,16712106200),(1210,1126002723126591515),(1211,32439284244505),(1212,9224493566766748197045),(1213,1053928081825914935),(1214,127558516875433),(1215,1116991675178483831),(1216,136349911810070),(1217,9187523507530931642556),(1218,136355146326136),(1219,73752592536779443454320793),(1220,75566792792319196128297106),(1221,1013431976244936864),(1222,237582),(1223,16711655605),(1224,1126029114627186893),(1225,576496490122706969),(1226,12282380423),(1227,9150675054825533341756),(1228,436896998114123801),(1229,5838921757),(1230,1126033512673747122),(1231,4722861932161144643643),(1232,70376663900239),(1233,576529479699906667),(1234,8634076139976448901318),(1235,1171515),(1236,128658431410380),(1237,544988885588344857),(1238,66497229585940075653529739),(1239,136905506881749),(1240,75564948117910726198395034),(1241,873798944836411558),(1242,1013431975707648145),(1243,127558516859049),(1244,810743601982406702),(1246,136905506955477),(1247,5838708761),(1248,106115422855328),(1249,16241320050),(1250,15772401851),(1251,16711958726),(1252,62870636450404142815084604),(1253,1126033512673779925),(1254,66526292623385),(1255,119303521828929),(1256,106115422748829),(1257,563016481592844317),(1258,75264044999737504878420162),(1259,15033630809),(1260,5838675982),(1261,7158129430352400441490),(1262,70376865292398),(1263,5301837841),(1264,136904768463029),(1265,10402586679),(1266,136904365957321),(1267,1900739),(1269,129208186962093),(1270,2040024),(1271,75564800543959785789595823),(1272,136905506881717),(1273,1237018),(1274,8389279773),(1275,544757697290793403921059741836),(1276,1044959372928204994),(1277,62569032459546609885388952),(1278,864791189852258363),(1279,74962366960670154341843112),(1280,9187505488733100589209),(1281,136351656673399),(1282,6936818040514165268627),(1283,8228117154419162128559),(1284,75566792796825545340256426),(1285,16241868923),(1286,842273746773524627),(1287,136903694917813),(1288,1116994974384054330),(1289,136905439584425),(1290,12483264539),(1291,119310837670039),(1292,869297544232149145),(1293,12282175623),(1294,873798944836411561),(1295,9187041551993266511931),(1296,9224466514930870706330),(1297,15705252041),(1298,1121529911972421813),(1299,1126034063570518228),(1301,16711950537),(1302,75566534713553545852207242),(1303,8191286724913869758603),(1304,9224218816399394660499),(1305,563010980679213103),(1306,1126034609567867034),(1307,96218408689806),(1308,8670969628123868012742),(1309,68917073685218818287411345),(1310,900812295659192457),(1311,71032620078056829302931594),(1312,114362162716832),(1313,15839273129),(1314,1094477525197996179),(1315,837755298436825143),(1316,2039897),(1317,100062068408374),(1318,6604483882421463040082),(1319,614091407615175588478832771220),(1320,124258706972807),(1321,127557241856135),(1322,136349911801884),(1323,102266795638806),(1324,63227824889878),(1325,12953297041),(1326,116009685147786),(1327,100062068449334),(1328,619043469044415206317259726982),(1329,1053955574717079606),(1330,63227824889881),(1331,136901480063142),(1332,8117409665079062012051),(1333,837753100084912186),(1334,563003285641371677),(1335,3959660558),(1336,1058448728716075162),(1337,96218878656654),(1338,68727597703193),(1339,133606435012778),(1340,113262180294678),(1341,6457126115808912089148),(1342,5302083631),(1343,117269494144196338226946082),(1344,864793395251044416),(1345,8412728729037172129949),(1346,564568668182813988854263464093),(1347,128655343566870),(1348,1126002723327918234),(1349,15705055401),(1350,12483526678),(1351,819740898450972726),(1352,106114617442449),(1353,1171482),(1354,549492486356557853),(1355,1121529913046163637),(1356,96768768483463),(1357,5302083601),(1358,96768768688297),(1359,14564352146),(1360,581012736281559062),(1361,1116992773615968284),(1362,1126003273486385299),(1363,544755278406032920444407013520),(1364,1116994972639232050),(1365,864795044317855900),(1366,873796744135131270),(1367,75566829861463123251609746),(1368,75566792792319196463841419),(1369,12282355862),(1370,752166012648308758),(1371,127555094290574),(1372,2040003),(1373,1017922379652120710),(1374,4612231017210728382493),(1376,1876088),(1377,12953542829),(1378,15167774855),(1380,16711958694),(1381,12282380314),(1382,102264245444630),(1383,4624946529753796700167508703051933),(1384,10201784459),(1385,576496490458243089),(1386,136905037054153),(1387,1126029114627170474),(1388,1171478),(1389,16712089780),(1390,113259361722383),(1391,5301985302),(1392,136902486646953),(1393,1053944575707963435),(1394,1126029114626908330),(1395,9150512881256066572303),(1396,68010268680585699823026331),(1397,927847080649941007),(1398,1099011913835569335),(1400,837768498281513018),(1401,8412526042313250930856),(1402,56826413423925238221193362),(1403,128651451351150),(1404,75565021909394468820607146),(1405,75565021909394468820607149),(1406,522480786143371314),(1407,864790096045736000),(1408,927847080650039343),(1409,128658431148204),(1410,1004405533187612826),(1411,619028659481759492425294889094),(1412,124258639724678),(1413,133606434980006),(1414,133606435258534),(1415,14832787602),(1416,6862977020473640075402),(1417,9224214306203972616334),(1418,10469777501),(1419,1116992773615976535),(1420,15705317577),(1421,8560316194625559216304),(1422,8670987641421523443850),(1423,927847088837361711),(1424,11812470913),(1425,47832514355238),(1426,106115422920864),(1427,9664684048),(1428,9224430507025579335855),(1429,113811266068615),(1430,124256626532487),(1431,1130531062839468198),(1432,96768768532615),(1433,7600635086198767534127),(1434,1126029114626924717),(1435,544971292731105297),(1437,619043470298964949462876176562),(1438,16712040624),(1439,68917073752787110309036226),(1440,4464643554371925901368),(1441,74962366992179406532853894),(1442,133606435135689),(1443,136904365695145),(1444,954879133305340103),(1445,927853687049093319),(1446,60150922525369571753476231),(1447,4612231018861271253048),(1449,111612913737874),(1450,1116992773347287094),(1451,134156727967954),(1452,123155503849561),(1453,136354475475033),(1454,68723839295536),(1455,106114617516192),(1456,4612235521360111607837),(1457,1067478468093370536),(1458,8929233021562488823895),(1459,96768768655499),(1460,1089973376687440038),(1461,123709084262415),(1462,1121530463943221474),(1463,9261355500028149792934),(1464,128104850071694),(1465,68727597850734),(1466,136349106495504),(1467,8375632554165831827623),(1468,619028659481759488027248484486),(1469,1053939631262097546),(1470,100617059385513),(1471,9150454359204419666040),(1472,7121262966551994310710),(1473,1116992771736944750),(1474,106664910250033),(1475,900812294585450633),(1476,68723436568605),(1477,7969808679346547925128),(1478,927841582420713487),(1479,8929093430319905046642),(1480,576527830432440367),(1481,564568668182777957857818312857),(1482,4612235521359776063548),(1483,123159866613912),(1484,106115020071065),(1485,106114214731921),(1486,576527280475299919),(1487,114907086069848),(1488,1062963869389430840),(1489,9224489063168194543794),(1490,16711811245),(1491,8634013077484957196454),(1492,68917073752787108832215193),(1493,96768768458791),(1494,114912791191690),(1495,103916131229846),(1496,14228807835),(1497,137454725931214),(1498,869291496851218574),(1499,1876144),(1500,1017928428643729551),(1501,12282093703),(1502,1126033512673271955),(1503,67103057766469778748882970),(1504,1126034063570518237),(1505,75566571647587284057178284),(1506,8966180598540001484974),(1507,2040052),(1508,100617462005907),(1509,1121523862846480534),(1510,133602945179814),(1511,122059751022787),(1512,1116991675178483832),(1513,1876176),(1514,66528306159702),(1515,133049028091990),(1516,128658431410317),(1517,9224430507026049220785),(1518,4501501009324950544426),(1519,1058442681200779430),(1520,106115422871709),(1521,941366132379713688),(1522,1053939081372049575),(1523,68915893012529460567990440),(1524,8412584595155787833512),(1525,68915893003520062289993895),(1526,79170608947215),(1527,12953551017),(1528,824256598813925514),(1529,1058473471016042667),(1530,58034195288669679358836796),(1531,8302039232654567858337),(1532,1094478076094898346),(1533,133603213631657),(1534,68727194968093),(1535,644073574545883183),(1536,124806650757288),(1537,8412557571359201657000),(1538,9150404799263593209904),(1539,1089933786349019165),(1540,8412526040113757872262),(1541,106115422871725),(1542,106115489980585),(1543,1121520566593503426),(1544,8670843516337842946223),(1545,619038935314314707081465405594),(1546,1121524965243797678),(1547,133603213631623),(1548,8412557571358731862166),(1549,1126033510593151158),(1550,8412557571358731862182),(1551,1062978719843836074),(1552,544998782669103126),(1553,9187491977930661314694),(1554,102261091663930),(1555,1117021362663121002),(1556,12282380463),(1557,1026923531660001430),(1558,977369639960068230),(1559,136905439903924),(1560,106114617524393),(1561,576527279267217495),(1562,8302034751046783672473),(1563,123708011577497),(1564,79173159346191),(1565,37783433413509929845137437),(1566,1053941280395296874),(1567,9224218816400804126867),(1568,8338820100567081361430),(1569,14160994333),(1570,927840490828922958),(1571,1121520564244431016),(1572,495422350444249105),(1573,1008919573410086987),(1574,481918149437243418),(1575,10200997911),(1576,1008905284121591904),(1577,544755279439118145865691332752),(1578,517946396499173414),(1579,1121515066753458342),(1580,102264782405655),(1581,12215058455),(1582,1062963869657866299),(1583,1053955575388168256),(1584,8634013077485426966703),(1585,66528171712537),(1586,3154329617),(1587,3959808017),(1588,127557241798801),(1589,8634013077485426958481),(1590,616563056637872157411526582429),(1591,79173159346235),(1593,8966176069101918019757),(1594,576496490458308633),(1595,11677589563),(1596,74054934573054055740252334),(1597,495439392941662246),(1598,43433930907686),(1599,1237051),(1600,3154296849),(1601,15369420974),(1602,1053965471932342368),(1604,1008885487811026966),(1605,137455598461123),(1606,100617059180686),(1607,1062963869389430839),(1609,619043470298793803329509327002),(1612,837770148085809267),(1613,9224218816401206624403),(1614,619043469044415206317796597894),(1615,869283249036902428),(1616,932341891634380939),(1617,124258639724687),(1618,8560307163784455504039),(1619,123159127793742),(1620,599199855716265853063241842738),(1621,1022419930287661190),(1622,97315168198715),(1623,136905574064281),(1624,7600900817820719300686),(1625,1121529913650045097),(1626,68723839295544),(1627,8671019169918859362480),(1628,1121524965646401707),(1629,129757473013905),(1630,98967926202454),(1631,7158178969948368552070),(1632,133049497862254),(1633,1013428677307007121),(1634,564568668182813981154997411985),(1635,619028659444811953933776330808),(1636,136904970084438),(1637,16711950489),(1638,616563056637872164009267445920),(1639,1126033512673460370),(1640,563016478237351991),(1641,9187573048776234508482),(1642,12215058491),(1643,68917073752787108832157841),(1645,616563056637872164558351892637),(1646,1094478076094898330),(1647,9187491971885495083177),(1648,123708011577501),(1649,837748700830187535),(1650,128650310238287),(1651,3691225113),(1652,68917073730263064254103705),(1653,106115020251311),(1654,8338932737844887019686),(1656,97314899763255),(1657,564568668182832007651624870082),(1658,9002857884217955819673),(1659,9187523509178924023961),(1660,9150638973249540505710),(1661,75264044999740254395580576),(1662,9224466514930870706315),(1663,576525630872313915),(1664,124806046244943),(1665,1117021364273741935),(1666,136904969683117),(1667,128656685891695),(1668,136347495702621),(1669,85220339105866),(1670,133049564938337),(1671,75264044999739704371331229),(1672,6973711533059362496566),(1673,8634121164425769902251),(1674,8929224044604703563911),(1675,10134085649),(1676,12953460782),(1677,136904366039246),(1678,124809670983889),(1679,68010268703101497996869792),(1680,133048558166109),(1681,100617126535303),(1682,950324398467506198),(1684,1089941486756053102),(1685,73147612721771263837487151),(1686,1094477526070108243),(1687,9224214310601817776275),(1688,124258102993071),(1689,70730351734161475378430087),(1690,576529479699882031),(1691,12282380443),(1692,136904298848429),(1693,70376663965806),(1694,136903157743785),(1695,11879653422),(1696,9187577556224354033858),(1697,127558517113032),(1698,9187320818606443684009),(1699,136904365949128),(1700,14563647585),(1701,105561304514670),(1702,102266259505174),(1703,8265006136216093720636),(1704,9224435015574619824334),(1705,9224245838549129486509),(1706,9150512872460108283982),(1708,74960263522864218580918294),(1709,8670992134575320588374),(1713,1117014765861863510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577874 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b426383b112d5 0x87454e83d109a2 0xdae369836b0e26 0x15dc37f87c51075) (w 0xb3c33d83e707a3 0x45c59584550e86 0xf9e0ab87aa859f 0xb3c16a87e5074d)) (q (w 0x1d0c2e685770076 0x115434e8b0309a2 0x3ea167c117039a 0xe5c16787290a32) (w 0x2f5c120873d06d6 0x22a43a181d30b9a 0x74e1cb874081f7 0x1bfc33d846d1729))) (q (q (w 0x2be417380590502 0x1d0c4548bd703a6 0x2f1c3a081850e26 0x76c6ad85ab11e2) (w 0x3ee08b80fb095a 0x1d04000886d0cb5 0x316c56f872883a7 0x45c2d5894f0fd2)) (q (w 0x2f5c2e685cb03a6 0xec36989530e82 0x12b42d580fb0d72 0x1d020e9c1170e86) (w 0x23c45e382511952 0x1cfc01d84f905be 0x22a425685ab094e 0xae45a04241822e)))) (q (q (q (w 0x19ec5cc865b16b6 0xb3e2bb873708e6 0x122a1b5c3dd1665 0x17341b58737059e) (w 0xf14454874317ae 0x158402d844e859f 0x161c18f898313da 0x1d0426a85cb06c6)) (q (w 0x1b4c12081d3059e 0x16ac07d86b90076 0x1a720e9c117095a 0x28240ea84f91486) (w 0x45c25685ab03a6 0x2f5c2e685b283a7 0x290c498850d0e82 0x45c0e982e700b2))) (q (q (w 0x23620e9c8a90e86 0x2cdc31d4241856a 0x2d045ac80338066 0x3ec35c803b0e6e) (w 0x74c37f86d3056a 0x18ea167c67b17ae 0xb3a1b1c3ef0eda 0x1ae41b1873716c2)) (q (w 0x1754454874301f6 0x74c37f86d3056a 0x33c41f242cf97ae 0xb3c4b885130d3a) (w 0x1bfc2ea84ad056a 0x1d021b1c6d303a6 0x21421b1c36315b6 0x93c389836b89aa))))) (q (q (q (q (w 0x3ec1b18189030a 0x1b4c31d810b03a6 0x74c37f80fb0d72 0x175401d884e8217) (w 0x1f145eb82cf10ca 0x74c37f85d50e82 0xc5c17d8038859f 0x17543a186d3062a)) (q (w 0xe608581d30dfe 0x135401c822310a1 0x1c4c1b18189059e 0x1ae401d8b328073) (w 0xf14334410b81f6 0x42c3a183dd0e6e 0x40a085c73f0b3a 0x3ec35c87290a3a))) (q (q (w 0x3ec124889c83a7 0x258a167c52d0072 0xb3c1038c470c5a 0x146c39e85ab1322) (w 0x45c29682230206 0x3ec35c873b0e26 0xe60e9810b0072 0x134401d87c50b71)) (q (w 0x40e01c84d50e82 0x45c01c84d9013d 0x263464f8c5a813f 0x1ae45f6831f029e) (w 0x27c12684d900b2 0x45c07d80390206 0x1dc3d481008073 0x17342e787410e6e)))) (q (q (q (w 0xe43a1809f8baa 0x1ffc16f4039822e 0x139c22e40fb85c2 0x34d435c41018b6e) (w 0x42e69a873c8207 0x16414083d10cf5 0x45c26a84d90e82 0x74e18e80598e86)) (q (w 0x19ea103c3d10e85 0x1bfc36982070066 0x21f4053825a8067 0x301453f85f30296) (w 0x1a6c39c8c5b057a 0x14c401d82c30da6 0x45c3a1809f0072 0x196c3e286ff0e82))) (q (q (w 0x1cf425580f8814f 0x29a07cc5a90a36 0x87a019c7410066 0x172c05084c11526) (w 0x354c649869d021e 0x1c4c0e9803301c6 0x45c01c85a90e76 0x29e26a84d900b2)) (q (w 0x2820e9c9a30e79 0x99407d85cb0956 0x7fc01982430d3a 0x16408b80390b52) (w 0xce26a80a7037e 0x1354019823b01c5 0x1d0c04f80a70446 0x1345124033822e)))))) (q (q (q (q (q (w 0x3cc026c9f10aba 0xe465e823d0446 0x1d0c04f8885022e 0x8f437f81170446) (w 0x45c04f810300b3 0x29e39e803b0e86 0xcc01c84ab1139 0x25f202cc0a700b2)) (q (w 0xcc01c80590956 0x12ac5814059814e 0x29e0c28189113a 0x1dd4255835b1675) (w 0x16a439d87130216 0x14a41c88743013e 0x144c0e940f38a5a 0x1d0c04f803b01f2))) (q (q (w 0xcc2948039022e 0x250c285409f80b2 0x12ac4b586230756 0x3cc04f8b030eea) (w 0x45c2d4803b0e26 0x7fc053852d0a52 0xee01c803300b2 0xf3204fcd1304f9)) (q (w 0x1e4c3d282e50242 0x8740148065103a 0xcc04f81db0436 0x16438980390b52) (w 0x29e08b803b0d72 0x27c05384ab12d5 0x16401d86b90a5a 0x1c4c01c85a90066)))) (q (q (q (w 0x234c0154033822e 0x2bcc5bb87f3043e 0xc141818af28057 0xee1888d4a8073) (w 0xf0402cc35d1125 0x16425140a7877e 0x1661df83c10942 0x11c2079c8b10ba9)) (q (w 0xdbc1d241038956 0x45e56288008217 0x330a0e9c1a70d89 0x12041ef807f014e) (w 0x1fe24083df0942 0x81e3af846d0d05 0x8ee37b82b50dc5 0x224c1ef84810941))) (q (q (w 0x141a13eccc3088e 0x9141a381e1097e 0x81425f8346857b 0x43413e8a39057a) (w 0x239c1ca83df1316 0x1e42408cd71986 0x274c3ad410d80fe 0x1c143af875d0d06)) (q (w 0x14ec2ea847b1722 0x23dc1ed820c840b 0x358c22484810ada 0x17542408d4b11ee) (w 0xaf629d80e30892 0x310c37985a90aa1 0x4425f82b704ce 0x23ac382875f0c12))))) (q (q (q (q (w 0x146c1dd8393048a 0x81415e85c51136 0x88c1ef810d16f6 0xe542248a3b04fa) (w 0x120466b8cc311ce 0x38c03c807d00ca 0xf7c24083bf00fe 0xbf44a7407d84fa)) (q (w 0x93403e407f8346 0x4364a286dc80fb 0x68e18f82a10645 0x242a102c2391539) (w 0x23fc0714245886e 0xa864e188fe84fb 0x1cfa15ecc330e7d 0x25642e342cf81ca))) (q (q (w 0x1734275876086b7 0xd8e0598a3086bb 0x76c10e81b70ef9 0xace159887c872f) (w 0x8421d3c4810001 0x32bc07543cd871e 0x10be119869687a3 0x12d612e8b7d0436)) (q (w 0x133225fc5cf0e4d 0x15c44e144e589aa 0x33322dcc5c70b3b 0x17f654189b502b6) (w 0x1aea308c5ab15c9 0x26e230bc25d04d6 0x2fbc11e8c51003a 0x1fbc561825d063a)))) (q (q (q (w 0x9ac00e89968c3f 0x38c18082e70fde 0x18b65db8be68c47 0xb34311823d16fa) (w 0x76c60f461f8c3e 0x15dc56086168c47 0x187e561861f0c7f 0x193e5038199024d)) (q (w 0x77c5028ab90301 0x49c41382fd025e 0x15dc560864f0b92 0xa944ca81a1025f) (w 0x187c15185c90bde 0x18142e9801c83bf 0x1f6c502869f102e 0xa942e485ef03be))) (q (q (w 0x49a334c61f132a 0x193c33482fd0342 0x187c15185c90bde 0xc0455e86808c9f) (w 0x12dc48185f505ce 0x61c2e485ef031a 0xc063aa84bd0eb2 0x1afc18089ef0639)) (q (w 0x1d543a285d3003a 0x77c30f85c90c9e 0xc0611e8bb683bf 0x28722e9c5c91781) (w 0x1f0c5e845ef846a 0x1d022d7c5af16be 0x16bc0aa86650d42 0x9622d7c1df0dee))))))) (q (q (q (q (q (q (w 0x16d405483ff0a6a 0xbd42338599152a 0x16bc343828b1552 0x77c37b87ef0eca) (w 0x218464589b28153 0x9662e482350332 0x96612c8301024d 0x19ec5c482511595)) (q (w 0xa92180cc33023e 0x3543b183ff84c2 0x1d0c22d890f07ee 0x2e6408f83010d12) (w 0x77c22680a90fde 0x1fbc5ac84888603 0x38c12c83010152 0x3743a140a983be))) (q (q (w 0x2e64333811f0296 0x9640548467106a 0x1222054c1df01c6 0x2a437c84670fde) (w 0x77c05482b103be 0x12240ef82b08153 0x77c3f786f908ce 0x269c1178bb484b3)) (q (w 0x96607180a904b2 0xc0637c8a6f0d11 0x8bc24583c50a55 0xc0423985cf03f6) (w 0x11ce184888100ca 0x19423987890ce1 0x77c18e83091102 0x1945374473845e)))) (q (q (q (w 0x22042d7c67d0b33 0x1bb4117831d0612 0x120a239c1df08e6 0x8f429580fd17c6) (w 0x187e0ff85890dd6 0x193e06a81df07b1 0x193c334cceb0549 0x11cc38b85ef18a2)) (q (w 0xac449986708c9f 0x77c3f7876f0df2 0x8f418e83070c9e 0x26a34dc66901aa) (w 0x18c30f84830a3e 0x113c0b48ad1068a 0x162426f80fd007e 0x614239869b13c2))) (q (q (w 0xa1c1838d230cd2 0x7fc375823d063a 0x18e4148126807f 0x2a204dc03f08e6) (w 0x11cc0ff8b5f00c6 0x962031c03f0c9e 0x3aa054c64f03fe 0x348c154801302aa)) (q (w 0x8d40cc85ef061a 0x18c054809b181a 0xfe0ef8473007e 0x1bb43b780dd0e6d) (w 0x432e81df00c7 0x2854462409b807e 0x173c33387430153 0xfc00080e3003a))))) (q (q (q (q (w 0x1c3a01fc09b03be 0x10744fa409b979e 0x1445f842358226 0x19c466e8bf904d6) (w 0x214212cc2e705de 0x88c5e389ed11de 0x135455c8259062a 0x1bf420d870084b3)) (q (w 0x21e443782550c66 0x1b8a20dc6fb0e06 0x10142338aed133e 0x26f42ad89af0e02) (w 0x14342ea89530836 0x101c5a981448837 0x2d5c513840b07f2 0x227a1fcc4ab0b4e))) (q (q (w 0x2c4575814513ca 0x1c0c1fd87890176 0x101c1658550880f 0x1b8c08f83f90ab6) (w 0x7540f881ef01c6 0x25a44ad82cb83a2 0x7ac25581c312ce 0x106c38285a70fce)) (q (w 0x16742e085c50a1a 0x8d4339856d0e12 0x101e38185750d96 0x1fdc2e081c30595) (w 0x25a44b3870312b6 0x1b2c2b687090956 0xb2e2ce85a70aea 0x1bf41a6836901c5)))) (q (q (q (w 0x136c4f287750f3a 0x31cc1fc855b0696 0x141456b81fd03f6 0x256c3fb836d0596) (w 0x169c255896712d2 0x15b4384859d0b8a 0x1bec38185750d96 0x17042e284f08597)) (q (w 0x1da42fe863286d3 0xdb43c4806500d6 0x72437e83690902 0x1c0c2b6870914fa) (w 0xf7440243f98df6 0xda41b786fd0902 0x1c1440088230386 0x2a4c2ba86cb034e))) (q (q (w 0xf5438083f90d62 0x17142ea82c3023e 0x13bc66743698e0a 0x28845fc81210386) (w 0x9ac2d485c10b8a 0xc0c57f43f98b3a 0xc141fc441b81f6 0x9ac0e98bfb0836)) (q (w 0x1c141b486e30b52 0x19cc36584070596 0xb2e11a859d0aea 0x288467e81210709) (w 0x167413585a9060a 0xb2c11a85d504b2 0x305c64e42598b3a 0x9643438723060a)))))) (q (q (q (q (q (w 0x16742d482350ada 0x119c49f8ba484b3 0x1b542ea856d0dbe 0x2e921b4c57504b2) (w 0x1b3c1c2c18b19a6 0x16742b685750dbe 0x256a12cc25906d2 0xda62d48a97168e)) (q (w 0x8e42438d110099 0xda425584d51606 0x1b642b686df0b3a 0x316c210404d8aea) (w 0x13b42d884530892 0x1b541f189530a1a 0x288c1a6892b0696 0x13342a9855b0852))) (q (q (w 0x25c0db8bc713da 0x171426a8b0310be 0x1b642b686df0b82 0x12ac36d84a70d9e) (w 0x24ea1b4c5750b3a 0x30544b18b4502d6 0xda454b809709ba 0x1b7c2ce85a9009a)) (q (w 0x15d436786d90ada 0x333a026c5750cde 0x16a41b4c8c7017a 0x74c2ce43f984d6) (w 0x106e255859c880f 0xc0c1438bc70d0d 0x22b436281a10336 0x16a413580fb0ada)))) (q (q (q (w 0x6d42c5441d8b3a 0x1a1c4788baf12f2 0x6842608cab012e 0x107416986c50356) (w 0x15b4203841b01f6 0x12dc2ce826b0b52 0x175412c804d07f2 0x3002026c2350b3a)) (q (w 0x3ee0d084c111be 0x1bc45e68415012d 0x3ee07d854701f6 0x27b41e289cf0dd9) (w 0x167407d8ba5070a 0x1b9c2ba86c90596 0x3ee026856d0dee 0x25ac4f88ba515e1))) (q (q (w 0x24a426a86e7181e 0x2804535895484b3 0x21bc1e986ed135e 0x217c5788ba5070a) (w 0x1bc4373892904b2 0xc5628b1084b3 0x962165c1a71612 0x13436486f701f6)) (q (w 0x15b42ce85750baa 0x9660b28a9081f7 0x103c4168255089d 0x2edc5e389ed11ba) (w 0x101e44a858c85a7 0x105619783310785 0x1dea20dcc810c91 0x10fc0048bbb005e))))) (q (q (q (q (w 0x20a42b4858907a2 0x29ba1e8c0b501c2 0x10760ae867915ba 0x3222180c06b0601) (w 0x934482841b0b9e 0x3543fd831d063e 0x3f44fd441b8552 0x242412180f3063a)) (q (w 0x2d42b485890836 0x172c2bb82a30552 0x1a1c0358a6e81e7 0x5942e686f70c8e) (w 0x192220dc7ef02ba 0x5940ae841b0602 0x1fec18f43018fde 0x10862e686aa8837))) (q (q (w 0x90c20d845397a2 0xc0414a84a10422 0x3cc3f783dd0136 0xc8c12189088137) (w 0x27ec18e40f38836 0x3f42bb89090486 0x172c05a85690b12 0xf44644421181c2)) (q (w 0x8443fd831d049a 0xa8c15480d501e6 0x26c070801d0aee 0x13ec3b9409b8b96) (w 0x2c04280f3877e 0x15844378953185a 0xb455c89ed178e 0x93409582a509aa)))) (q (q (q (w 0xc72042c8290b96 0x3022042c085131e 0x4ae152802d0cfe 0xc74095867f1211) (w 0x23ea095c8290aee 0x4ae414812b0486 0x4ac042898f063d 0x83c03280f2810b)) (q (w 0x93447e84c30a4e 0x6442e580e30446 0x3843f783dd0b7e 0x13ec4d240f3810a) (w 0x14ac26183bb0716 0x1fbc1ee80f304a6 0x172c04d808501c2 0xd743b1408581c6))) (q (q (w 0x3ce3f780e08137 0x3cc498893d1299 0x21a412487a902ba 0x59420e4085810a) (w 0x8462e687328257 0x90c622430181c2 0x1ea418f8323131e 0x38c39a83010256)) (q (w 0x72095c0850dd2 0x214095872b194e 0x22ca042c7f501c6 0x1ca4422832302c6) (w 0xfa095c0850902 0x22ca180c0850f46 0xc0429581fb129e 0xfc240876b0e52)))))))) (q (q (q (q (q (q (q (w 0x5744594301810a 0xc0462287a9186e 0xfc24087290256 0x29bc33c412b810a) (w 0x38c6228add108a 0x8f4121824d0492 0xfc24086e90256 0x4d41514085810a)) (q (w 0x23dc24b81de8257 0x2b0c09581a30f9a 0x3f43e74301810a 0x27b45e38a231846) (w 0xbf44e287e5140a 0xc045098c09025e 0x2b0c30b819f054a 0x21441481a30256))) (q (q (w 0x2dfa0d1c0f3025f 0x3aa180c2fd0842 0xa8c152819f140a 0xc04229818d04ba) (w 0x2dba1aec0e11586 0x6145f7824917ca 0x4bc2e585ab06ba 0x21456181a302c6)) (q (w 0x2df416a85ca8347 0x2b0c0d187e50602 0x68e09780e1010a 0xd764e08301063d) (w 0x21407081a30f52 0xd8c23c41a3825e 0x311460182fd054a 0x1204396870f0b92)))) (q (q (q (w 0x19e21ddc08503be 0x1cc4394876b17fa 0x2140ef84810e6a 0x273432c43d18346) (w 0xf441dd8249186e 0x1ca4398873307ee 0x2140d181df0902 0x2fdc151412f825e)) (q (w 0x14aa0d1c2490f52 0xbfc24c8bf903e6 0x68c1dd89c10486 0x214097826b03be) (w 0x216042812f11ee 0x2132097cad301c5 0x7bc1b140298052 0x30043ec41a39a5e))) (q (q (w 0x5e419988c683bf 0x2fe41b183bb82ea 0x12ec5b143638b52 0x77e0ef819a87a3) (w 0xd1a20ec03f0ba9 0x16a467e4347868a 0x11ce2d589148843 0x2ca203bc0770ba9)) (q (w 0x75430844798b56 0xce61a1833889db 0xe12084c41d0211 0x10841b143439572) (w 0xe162d48a6086c7 0x324a20ec5a91939 0x2ae46a044218b52 0x1f60b0807c89e3))))) (q (q (q (q (w 0xf32046cab90119 0x2f4c47543cd976e 0x14164f389f889f7 0x16d22a3cab90885) (w 0x15c469d458b8b9e 0x17064f3896a8b6b 0x5f2003c18f000d 0x2ae40b5417d8962)) (q (w 0x6ce11c81b282d7 0x24721cfc5bf073d 0x130428344b18a32 0x144c539804f0a52) (w 0x184611981d10436 0x185e18885d50629 0x207a180c3010ba9 0x15c4258461f87ba))) (q (q (w 0x193e4e686668963 0x3ca334c9210dbd 0x18a433d40f3807e 0x2dd42e3462982ba) (w 0x18a234fcb270d37 0x21434f806d131a 0x86a314c0f302ca 0x1a7e11781d1034e)) (q (w 0x17bc09387fb0fc9 0xe7438c81a71026 0x214314851d01c6 0x302c34f8c60824f) (w 0x14740718127045e 0x21407084990c52 0x1a8c3ae412781e6 0x542117c7650d0e)))) (q (q (q (w 0x277c323415180da 0x277c32445ef8d0e 0x2142f785cd0d12 0x49c079816502ba) (w 0x19242e68646824f 0x1a74631865e8bdf 0x2b7437546298bea 0x197e0938085073a)) (q (w 0x96632f825901e5 0x21412c807501c5 0x1bdc2e686f884b3 0x22e42e686868cbf) (w 0x49c458469d822a 0x106c111861a8d3f 0x96418686a18646 0x49c34f86eb0a3a))) (q (q (w 0x1abe093831f010a 0xc7a1fcc3f90c51 0x30041fc4629824e 0x1abc31482fd16fe) (w 0xfe634f81270f52 0x165659285950d55 0x1654186861b0835 0xfe44a783230446)) (q (w 0x1ea412c80f301c2 0x49c34f86eb0a3a 0x1a8422940e1810a 0x14743d4825901c2) (w 0x214093869f0dd6 0x25fc22985c681c3 0x169404286eb0a3a 0x1ea407980e1108a)))))) (q (q (q (q (q (w 0x3212cc69f024e 0x362e48a3f1766 0x384422825915e1 0x1a7c09387a901e6) (w 0x38609380e113a2 0x2aca079c501099d 0x312c1d241278cd6 0x88c5814259873a)) (q (w 0x271404284d518fa 0x2b0c0958191007e 0x8f45f5430d81c2 0x38409585771582) (w 0xe9418680e2874b 0xdae33f836a861b 0x1c9c1d2c0e1063a 0x762e7801c87f3))) (q (q (w 0xfe400e87170749 0x741118c7a803b 0x76042851d0322 0xfc2e58569178d) (w 0x7415182a9016a 0x763fc80e1061a 0x2b7a01fc165120d 0x8f4071808501aa)) (q (w 0x38c28e8add0c0e 0x2141ce8223047a 0xdaa00ec01d007e 0x7418e803f9572) (w 0x14c5d6401d81c2 0x1cac12c863c810b 0x44c1cf40b58e8e 0x21cc1cb40e18b86)))) (q (q (q (w 0x13644db4259963a 0xc362e48b35001a 0x2eb4284436b8956 0x74430882330a56) (w 0x1fc429343a58a26 0x2b5c2888d510a56 0x11c44388af487f3 0x29f437c441b8b92)) (q (w 0x5543e145698e6a 0x181e08f86e88b2b 0x140a308c1d10205 0x186e2e48399071a) (w 0x18a6002800b010d 0x1b2234fc0db15bd 0x354546423b8476 0x1abe5ae874c8d43))) (q (q (w 0x1be235cc4670e69 0xbee403867105f6 0x882217c239085d 0x2ab40ee817782ee) (w 0x2acc61481a701ce 0x140c1e8850a8d77 0x28ac336849c8a07 0xf741a384f106ea)) (q (w 0x4b2278c4d50902 0x2f6a285c8b70efe 0x167c383466d8756 0xe3c35b459f8dc6) (w 0x74019438f881a 0x8e469e420b8416 0x1afe2ae8b6c8d6f 0x8e450e46d38a06))))) (q (q (q (q (w 0x46c1f585fc8e73 0xfae0d788ce8237 0xe3e26a838f0b19 0x11720b3c23d02cd) (w 0x47c33845fd822a 0x234437a47698226 0x8e4015852c8ed7 0x17dc07184d9136e)) (q (w 0xea2015c183030a 0x746a543a987de 0x3428c8c3c8ef7 0x266c36d47a3988a) (w 0x251433747ab8d06 0x151420d47c3931a 0x82a20dc2df154a 0x16762ce847b0256))) (q (q (w 0x7e60fc81f117f1 0x45454680d5058d 0x7438482ed0b4a 0x82a08ac6870dee) (w 0x45436f82c79242 0x45634386f70222 0x23723e2cd1911b9 0xc3a3e6cb3d0722)) (q (w 0x2cc3e4430f868a 0x2a2c4b247cf84da 0x1f6e49086d48fb3 0x1fc62aa825715f9) (w 0x1fd624d8b450695 0x294a3fcc431173d 0x47c22f47fb89aa 0x1ffe130842e88bf)))) (q (q (q (w 0x692403c4670e15 0x12b452841a58106 0x23dc68a4817982e 0x265426c8c02903f) (w 0x205c52984b903aa 0xeb428f85089047 0x230c17145098b92 0x1364295824f03ea)) (q (w 0xef427b85c9003a 0x35401388230a12 0x207c52981a50552 0x294440b81ab06a6) (w 0x1992284c3e1034b 0x207e3a0876114ca 0x205c1c9860b1839 0x6ac52984b90a12))) (q (q (w 0x1abc37641a5834a 0x2a605486668a13 0x2232305c02710a9 0x9ac1b446af8006) (w 0x205e2cb866686d3 0x208e29d84ab06d1 0x209e22684d30b22 0x1882416c5cf0ebd)) (q (w 0x2aac2394621869a 0x33a424f483b94e2 0xfdc55048458942 0x15ac06c82c0908f) (w 0x17a40b785dd0bf2 0x1e54052827702f6 0x1b3434686d70396 0x168c164822b045a))))))) (q (q (q (q (q (q (w 0xc4c177831505de 0x52c2e88cff05de 0x294148814a814b 0x29617785d119fe) (w 0x36647d8c011591 0x5be14585750065 0x140407989511611 0x5ee0ec880081e7)) (q (w 0x2f9a0e5c261199d 0x3564329422b8632 0x9de6058b02845b 0xa465db822b0fc9) (w 0x2dc403287c30065 0x7419181550522 0x2f840b4429184ee 0x2444e441698522))) (q (q (w 0x8ac2708b710fde 0x56441a87e505ce 0x165c13b832302d2 0x3940194091976e) (w 0x5a606d8c8082b3 0x2e3a13bc3530bf5 0x19140af831f1736 0x1a120afc6c318ca)) (q (w 0x57e0af89350226 0x1d22148c09b1a51 0x2e3c53a832102ca 0x13541c987630ec2) (w 0xb0633185e1049a 0x198c00e81690db9 0x1b0c0af82c10c8a 0x1b0c4e184d31a56)))) (q (q (q (w 0x6bc5c8875a82bf 0x26c3a442c19386 0x57e0af83199a1a 0x1cfc4cd8a5b0d09) (w 0x1912190c01d0dba 0x1bd4361832118ce 0xa84361415f82be 0xc862ea8d288543)) (q (w 0xa860af85d50541 0xc86269815f0641 0x12242428b650e7d 0xe4e0af85d51a42) (w 0x1bd2280cd1f0941 0x12044e28763056e 0x270c26982a10e62 0x1c1c1c987490d86))) (q (q (w 0x175436182c102be 0xe5423f42a182be 0x58466b898b0a56 0x8a432283ef07ce) (w 0x1b0c38f87510446 0xb06150815f0e0e 0x335c661807d0799 0x1bd203ec48102c2)) (q (w 0x1c1c2ea88bf138a 0x146c3ad82c102be 0x1cc424083e70d0a 0x1c7c15086c30a3a) (w 0x1d220afc3210ea2 0x57e39f815f079e 0x1d6c28e84430e61 0x1c7c15086c30a36))))) (q (q (q (q (w 0x57c3b142a18ea2 0x57e19082a10ec2 0x262414f8ad9072d 0x2c06a875114e2) (w 0xa7e2d5815f03b2 0x11a43c380e10e61 0x1df434285c7098a 0x14c025812309a6)) (q (w 0x270c2d5829f10e2 0x3c2070cd0d02be 0xa7e040815f1002 0x57c0ec800b0006) (w 0x6bc68689c306b6 0xaf43b040e181c2 0x1d8c38384670f16 0x2cc16e82e7171e))) (q (q (w 0x4cc2fd8aad040a 0x57c38f8d2912b2 0x4f2150c1af1a1a 0x4f626c819d0472) (w 0x2c0a048c23d0121 0x135456482bd8426 0x119c39f8c330ec2 0x7342568d0d0ec6)) (q (w 0xa86070815f0542 0x256430585250995 0x2cc4016802f095a 0x9c3be42c182be) (w 0x2cc5384321805a 0xa8419085fb155a 0x3860af871f01c2 0x2c4e2829f12b1)))) (q (q (q (w 0x1d24148815f03b2 0xa7e4e281af01c2 0xfc41df84c30ee5 0x25641ee8ad90442) (w 0x1d2406a815f0522 0xa7c4e281af01c2 0x3f607e84508523 0x212c44484a1068a)) (q (w 0x854564852b0a2e 0xa8658c83dd0432 0x135449180fd19e5 0xdf43b983450712) (w 0xf7458c82a1077e 0x1d2438f875112b2 0xa7c4e284ad01c2 0x171c0af8291039a))) (q (q (w 0x6bc07087490136 0x34a207ec9c3138a 0xa7e4ac8291835e 0xa4407e89c50581) (w 0x3843a4809b138a 0x256409e85f48137 0x57c0ed81cd095a 0x4f411985f481c3)) (q (w 0x3f60af84ad12b2 0x57a148c5ab1411 0x1a1408882f510b2 0xa8637a87631416) (w 0xb0611182f50629 0x7436e82cf11e9 0x1d8c15082c10e0e 0x166437a86850632)))))) (q (q (q (q (q (w 0x1d4411586f50d0a 0x58c42242a182be 0x29c25142c18902 0xf7402c42cf8902) (w 0x270c18c8cc080b3 0x1a1401c86f485eb 0x57c3a88113023e 0xb8c08f86f48633)) (q (w 0x43c2e481ed03ea 0xc6457d86f483db 0x1c7c0c181ed023e 0x17ea0f6c5c902be) (w 0xb840708b2b04c6 0xd6e0af881d05c6 0xc6418180e11539 0xbd42e4815f06b6))) (q (q (w 0x1bd40898685021e 0x2a7418c40e1823e 0x3844ac847303b6 0xbd40af811f0dea) (w 0x13645f940e1821e 0x1b7218cc1b3040a 0x57c06a80e51566 0x256413b84ce86b7)) (q (w 0x11cc1098263095a 0x235417182e11562 0x47c34286f50606 0xbd42e4815f0226) (w 0x8e42fa80e1021e 0x38607081ed02be 0x10a421889ed0ec1 0x9de1ad814a83db)))) (q (q (q (w 0xc62070c73f01c2 0x1541f8435b8472 0x19408643938786 0xf3626a8cb8821b) (w 0x28321f8c15516bd 0x130c1e04443834e 0x1316296847f843e 0x237426a83b1098d)) (q (w 0x132e07089c48763 0x1cfa2d1c60d0ec5 0x7b439f427784ee 0x323c3b041ed8b46) (w 0x17460df89188b47 0xf8c1ee82f10a0d 0xbc6294852b0982 0x132c37a811f04ed))) (q (q (w 0xc442ea8c7484ef 0xf9c34243118dba 0x38438f875111ea 0xc4433181ed0e92) (w 0xbbc39f86dd01ca 0x2c2440a81e68623 0x69c596821b16ce 0x57c0f687490622)) (q (w 0x1d8c1618277095a 0x110c086847e8623 0x2cac40e83dd0bf6 0xc4437a809b04a6) (w 0x1d240af873f01c2 0x270c01d409b83da 0x26c4ac8277035e 0x574150409b84ee))))) (q (q (q (q (w 0x7b43a48323063a 0x26c383815f033a 0xa84086821e8543 0x26c383873f003a) (w 0x8f40af409b82be 0x301c383410d8136 0x88c18a8685021a 0x26c08687070baa)) (q (w 0x55c4c986628543 0x88c0f687490542 0x26c08687070baa 0x20145e485fa8543) (w 0xa8436e81a714a2 0xbd407e895907ba 0x57c0f6874901c2 0xa8604d8277095a))) (q (q (w 0x3841ee8ac90f4d 0x185415081ed0e92 0x57c13b84ad034e 0x4342ea829e8623) (w 0x20142fd429f84ee 0xbd407e88b707ba 0x38414f8a510622 0x12b40af81ed0e92)) (q (w 0x168a0afc09b04ee 0x1284511838f0a2e 0x25640c483dd052a 0x38438f875101fa) (w 0x26c13b81ed0e92 0x1b74150810d0e0e 0x4342ea85c702be 0x26e4e18277035e)))) (q (q (q (w 0x30a2070c1631725 0x69c00e8703096a 0x296404d40fd83b6 0x43600e86ff01ba) (w 0x2c4403280dd032d 0x258c0698aff0016 0x10a421b870918ae 0x30a437181a7021a)) (q (w 0x43600e80fd0dfe 0x30a40d3825f16d1 0x57e00e86b101fa 0x1c2438584a70a71) (w 0x34c35d8a671612 0x9440d386fb02be 0x1f8c2cf809b1852 0x3f408686550efe))) (q (q (w 0x1f9a069c01d0d62 0x6fc00f8aff03ee 0x1c0c58682610c32 0x34c61481a7003a) (w 0xaa2069c01d0d62 0x1ac40d386e318fe 0x91c59840fd803a 0xb5c60182a916f2)) (q (w 0x3f40e682d9059a 0x12b40d387030df6 0x30a400e86b101a6 0x2c2207ec01d0d62) (w 0x12b408b88010102 0x1ac40d380fd01a6 0x276432a410d803a 0x4340c080e70dfe))))))))) (q (q (q (q (q (q (q (q (w 0x86c37d823315fe 0x12b408b80c1034e 0x3f4400806501a6 0x1ac4559801d0d62) (w 0x1ffc30c40c1803a 0x1ac438180fd9852 0x199a086c01d0182 0x26a08bc6650b9a)) (q (w 0x11b42fe415f87d6 0x8f4410831c832f 0x7b649e809a835f 0x26a12fc23f18d1) (w 0x173c33342779616 0xa86421809a853f 0xbd6317806d0da1 0xc46323806d0e65))) (q (q (w 0xc5619a833108f1 0x194214fc29f0cb9 0x12b460a438f93b2 0x7fc1f5c4eb0a62) (w 0x20b43a385d5003a 0xf6c2e68ae28887 0x30f21edc1ff0886 0x1dc3d489c1164a)) (q (w 0xf6c3af85cd0eba 0xf6e41687470baa 0x72437685cf15c5 0x1734391444387b6) (w 0x61c229447f8e4e 0x84439a44cb831a 0x141e3d485d48423 0x141c1f5835d0ba9)))) (q (q (q (w 0xd762ea81ff003a 0x741ae83eb0cbd 0xf6c0e481ff0baa 0x31442e786aa86bb) (w 0x27043d48b250a0f 0xd761ae84430baa 0x220a29cc5a90135 0x7242ea844302ca)) (q (w 0x26a1edc35d07b6 0x58c08b444391ee 0x28922cfc5d50fde 0x305428384ad0a86) (w 0x1fbc00e8a8b178e 0x18f22a1c5d51586 0x7fc2a145a38b9e 0x168c32443db87b6))) (q (q (w 0x168e17e85068a87 0xf6c0b280770bdd 0xf6e1ae85d51902 0x16a636f85cd0dc1) (w 0x17762ea801d00ee 0x17a636a85cf0dc1 0x17762ea801d0bba 0xd742ee815907b5)) (q (w 0x168a0acc5d5003a 0x1d1a1aec5d505fe 0x742f443db905a 0x177607285a38baa) (w 0x16a2215c4bd0855 0x167c2f78c8101b6 0x17a62ea801d00ee 0x143427745f5863e))))) (q (q (q (q (w 0x167c43e85a889df 0x167e2ea801d0b7a 0x258a2fcc31d0ba9 0xc8a2fdc323092e) (w 0x742d445fd80ee 0x173c37c45a98baa 0x237c256460b8dda 0x191600e84d5182a)) (q (w 0x173e34485cf0cf9 0x19143ec84ef0a51 0x16fc2dd84d5182a 0xf6c3f785d5003a) (w 0x2c821edc15903fe 0x1752277c3db0bd2 0x6561ed84ef032a 0xefa277c1650bd1))) (q (q (w 0xfac1ed464587ba 0xfae2ea81ff003a 0x198e3af85cd0eb9 0xc041ed824d0be9) (w 0x17540ca82430492 0x154404d45f587d6 0x88c2df88a08aa3 0x65412685ef02b2)) (q (w 0x29a0acc3eb0baa 0xf7414a84a117fe 0x197c0ac82110902 0xfac26586630bea) (w 0x88c12682430bd2 0x29e2ea83db032a 0xcbc19888a70e1d 0x656149814e82b3)))) (q (q (q (w 0x7fc2ea801d051d 0xa4e1f783f4851f 0x7426a8c831281 0xa3c05381ff0baa) (w 0x342a5831c851f 0x227407785130a42 0x7fc2ea801d0956 0xca1edc5c9014e)) (q (w 0x175400e83eb928a 0x5a42f743f58b52 0x16a42ea824d0a97 0x84403a83f48beb) (w 0x8421fac28f0902 0x83c032806f00b2 0xc8c111824d0bde 0x6341fa85d50b7e))) (q (q (w 0x176c2ea4059851e 0x1640b2854a8bb7 0xa3c2ea85a9022e 0x152e35e809a80b3) (w 0x1734295869f0fd9 0x198e14781170b52 0x17d614785f5022d 0x198a2f4c5e90941)) (q (w 0x1fb42f445f58bea 0x12ac5e145e980de 0x32ea331c5a711ee 0xb3a342c5d5049a) (w 0x1402358c2110fda 0x1bc2f7824d07de 0x11fc1fa85d50d62 0x1752037c065051e)))))) (q (q (q (q (q (w 0x17a42f744ef89de 0x13bc03784a107de 0x1282037c3f5051e 0x167a277c5d512ba) (w 0xfd42778195832a 0xa3c08b85a90572 0x6342e6806f0bea 0x6560ca85a889df)) (q (w 0x2c3425588bd0fa5 0x148428045e98b4e 0x7444e451f8a3e 0xbf416f46b18baa) (w 0x175412882570cbe 0xcc06f82990b52 0x16a42ea801d0b7a 0x13d404d828f022e))) (q (q (w 0x17a428f86b109f2 0x17d403784ef032a 0xfd40ff85cd0572 0x29c0c8818d08fe) (w 0xa3c02c85a9022e 0x6562148a5880df 0xa3c2d48799022d 0x19141498ae689df)) (q (w 0x13bc03286b109ee 0x29c1fa81ff0baa 0x197a149c06f051e 0x57434389770bb6) (w 0x175414985210a3e 0x45c2d4847f07ea 0x23d2149c28f00de 0x5742cf8687051a)))) (q (q (q (w 0x1282146c5a90baa 0xc1c541831b0a4a 0xfd42ea89770d0e 0x16a40c6828f08fe) (w 0x95c146828f022e 0x26c26b89c50cbe 0xfd40c485a90cc6 0xa3614780a703fe)) (q (w 0xf140c885bf0131 0x149c1ee8ae70422 0xa4c3428059051a 0x16a202cc06f051e) (w 0xf7410881170d3e 0x144c2ea82430a56 0xa3c053805908a6 0xfbc0b2850080b3))) (q (q (w 0x5a42d4406f8baa 0x92403785ef022e 0xfd423f80590baa 0x58c5d44059851e) (w 0x2f14423809a80df 0x2904295800d164a 0x58c0ff8429092a 0x175452180a700b2)) (q (w 0x3204cc5a901ca 0x14f432f89c1164a 0x35441ed84a70136 0x172404c84a507c6) (w 0x74160803300de 0x17540b18a430b52 0x1be053847f00b2 0x58c4e08301129d))))) (q (q (q (q (w 0x2f1415040998baa 0x2e6419182e70d3a 0x197c2d481ff129e 0x29c0b18a430132) (w 0x290c22980590baa 0xb142fc41178baa 0x2a0c35e869d0136 0x90c29583c907ba)) (q (w 0x16a423f806f022e 0x290c04c865f014e 0x132a037c0590baa 0x257407041178316) (w 0x38608b85d502c6 0x253c5cc869d0589 0x175404c84530cbe 0x92461b40998b52))) (q (q (w 0xf6c04c809a82d3 0xa5428980e102d2 0x45c037851111ce 0x1640b180a708fe) (w 0x4ec083406f8baa 0xd9401e80050042 0x127c25180ab012a 0x253c19183f5186a)) (q (w 0x164037844902c6 0x283c3df40218baa 0x27b444b84cc807b 0x312202cc1911572) (w 0x12fc38b406f8b7e 0x26c451860a812b 0xd2c283855b1586 0x168c26f84e1007a)))) (q (q (q (w 0x12f42a98021012a 0xf62ea801d0066 0x2662ea824313d5 0x1ba01ec03d0b19) (w 0x88c126854300b2 0x103c2c1809910a2 0x175404a80a7007a 0x26a01ec4bd0042)) (q (w 0x74019855d032a 0xcc2ee89ed0baa 0x141c2ea8021003a 0x20dc18e40598042) (w 0x1e442b183870b4e 0xd142ea81890486 0x16427088da80df 0x29c01e851100de))) (q (q (w 0x2f1c01085d5012a 0x872010c0210fde 0x84375403d8b32 0x120426240598baa) (w 0x194036821107ba 0x84071823d0fde 0x5942f7814f0baa 0x16a43f78c4f00b2)) (q (w 0x8f43f78c370baa 0x1be01080e30baa 0x2662ea80211a31 0x1f3467b8799053d) (w 0x1945db806f09aa 0x84071823d043a 0x17f404a85a30baa 0x175401080e3047a))))))) (q (q (q (q (q (q (w 0x35141ae40a780de 0x38c2ea823d014e 0x1bc02c80770042 0x13ac04a82d28157) (w 0x182a04ac06f0a62 0xc742e780ab11ea 0x2542d1815501ca 0x14c4037805909d6)) (q (w 0x2642ea801d0066 0x2ac42b860a812b 0x1dc2d1831d05ce 0x1bc2ea85bb00b2) (w 0x25404d80a70386 0x175401080e3047a 0x171a02ccb830043 0x19a43a0406f8042))) (q (q (w 0x43c05980b90f92 0x1c241738a7a80ef 0x25656c802116fe 0x181403b826905b9) (w 0x25440080810106 0x2b6455a82208133 0xb7412880990dbe 0x34cc0114095812a)) (q (w 0x230c04a40238106 0x1b7c0728740812b 0x1d0407280948133 0x1b7c055c205014f) (w 0x1b7a059c2d11852 0x2cc49b80a7814e 0x9a405340b3840a 0x81403b80b305ca)))) (q (q (q (w 0x3284041817e814f 0xb8c5e881f51102 0x29c10287231512 0x35460c80988167) (w 0x8143aa81f5012a 0x25639180a713b6 0x26605588010dbd 0x25416f8177042e)) (q (w 0x1c8c05380b313b6 0x8e0118604812b 0x29c01180810131 0x8e04a85c90b56) (w 0x25604088010f1d 0x291430240998046 0x264011856f0266 0x29e456847a8133))) (q (q (w 0x181204cc0230132 0x26403b8133012a 0x29dc11740238046 0x8c39988010ade) (w 0x12e02981230096 0x11ec3e780290c09 0x12e3c7804b1002 0x12e02580a70f1d)) (q (w 0x171a03bc065024d 0x25601085970096 0x188c5d684c10a5d 0x25468188370f2e) (w 0xb8c0fa81fb0436 0x2c4c5e840958046 0x76c2d58a89072e 0x2f4404a87648133))))) (q (q (q (q (w 0x2562d581db1512 0x18a41908ab310a5 0x16ac17182e5010e 0x6740df8b0d0132) (w 0x8c04a8a9d046e 0x1dc55840a783b6 0x6740df8b0d014e 0x16ac04c8095153a)) (q (w 0x43c549407783b6 0x854596409580ee 0x1c8c02581d902ea 0x5d204cc095095a) (w 0x12c3c681d90052 0x8467c40298e46 0x2640148740814f 0x340c05380890c52))) (q (q (w 0x291404d4029812a 0x8644768b088113 0x1ccc03d804b0386 0xa432380950eba) (w 0x2544c28d030b8e 0x283436f40298042 0x8643a080d501ca 0x20404186050046)) (q (w 0xa6032814f0052 0x2a2447880bb0831 0x14c43f1404b818e 0x2e944f880d880f7) (w 0x29e010891c8133 0x120462f87ad1021 0x2ac0698a808157 0x1bfc38180a70a3a)))) (q (q (q (w 0x175c38584810dfa 0x1c2c089846d046a 0x2ce37f84810dfa 0x2e638280210d4d) (w 0x1f04063c1090219 0x4344cd86ca81c3 0x19cc38280b90a36 0x1bfa05cc0e10dfe)) (q (w 0x42406940e18462 0x19cc05980b901c2 0x2e60ed8a888167 0x1ca2069c02115ed) (w 0x28dc32140e199ca 0x1eac4798065034e 0x14643418113131a 0x44c01081008213))) (q (q (w 0x1fac33c872f08da 0x341c07180e10212 0x120405980d30bee 0x8d439441018a76) (w 0x18ea084c7350cf2 0x1d403680e3191a 0x8d4019814d00ca 0x2f3400f41178226)) (q (w 0x337c0d38801043e 0x1204032807501c6 0x1e0c3dd898d00eb 0x40408481170eb2) (w 0x1d43c441178902 0x1a242ba80fb0cde 0x45c3408a550cf6 0x40624081010212)))))) (q (q (q (q (q (w 0x15b40a680750229 0x82c2408bb30212 0x40425583690ed2 0x8447f41098b92) (w 0x1cd415b86e8822f 0x2582093c44d022e 0x328c5b8809704c2 0x69c3ce82cb0b1e)) (q (w 0xda4084812701c6 0x17242408bb30166 0x3ba084c1010956 0x2c341fd83450a42) (w 0x1459681a9155e 0x87209dc4ab0b92 0x77443980ef0a42 0x99c5138181068a))) (q (q (w 0x12ac2e4836b0506 0x289c141830c82ab 0x17240aa893b0682 0x2ecc58d417f8956) (w 0x32da0cac5c90902 0x40c10981950c3e 0x5fc4ce8ccf0016 0x49c071813b0b1e)) (q (w 0x12ac2e484811836 0x13b426c80968207 0x4ee25580a10b92 0x2c342e081b707c9) (w 0x284276813b012e 0x17242408bb30206 0x8d433741038956 0xcc08185750f06)))) (q (q (q (w 0x40e05981010212 0x1bf2084c6b701c5 0x8424086390eda 0x65624a89ec82ff) (w 0x18220fac021122d 0xcc439385030962 0xcd4004800f0026 0x40a0fdc0210b92)) (q (w 0x106a108c30505fe 0x17240ea821118e6 0x120428742178902 0x1aac2588c3c845f) (w 0x8d60108481001a 0x6542b38d1d144d 0x2e1c08342378b92 0x6145c580c906ca))) (q (q (w 0x8dc0c682548193 0x41e2e481951916 0x1c3c31b8a9b0dcd 0x8d439642378902) (w 0x9260c681870316 0x41c04d823704aa 0x922083c20b0902 0x2ec55342378902)) (q (w 0x314c143841907fa 0x2ee1a28189019e 0xaa124c2570f29 0x38c24082390632) (w 0x92436d424d8a3a 0x8d418483a518be 0x146424085c9049a 0x2ec04d851d01c6))))) (q (q (q (q (w 0xd2424c84950922 0x936105811f020e 0x9a6681885d0d05 0x189c0a8c0e502a1) (w 0xa3608f885d0cde 0xa3436f816d0d0d 0x82c0ca809b049a 0x12643d0810282db)) (q (w 0xa3654d8642849b 0x146424085c9074a 0x1982147c51d01c6 0x157c064841911ae) (w 0xac68189ff019e 0x126424a84910902 0x41c1a4820b032a 0x187c49d42938a32))) (q (q (w 0xa3c149829f8956 0x1474071816d049a 0x120408383410b92 0x82c49086d082db) (w 0x5b6240811f02da 0x1cd43248a1502a1 0x1204105816d0dc2 0x1da445d876a82a3)) (q (w 0xd6c14f8af10176 0x146407186f3074a 0x172437c86e90a3a 0x82c24c84950922) (w 0x12040838341089a 0x9363508ab282db 0x12441ad87a30176 0x5b40a88499092a)))) (q (q (q (w 0x12042e48107074a 0x1e8a147c51d01c6 0x12b413482cb0176 0x120404d828f0056) (w 0x65424c84950922 0x5b40a881070692 0x9a628e80e30a32 0x9a414f85190519)) (q (w 0x120408383410b92 0x269c10f426982da 0xb2a146c2390332 0x2ec62283a5095a) (w 0x172404d885d0cf2 0x1ccc24c84950922 0xadc071828d032a 0x9a400e86fd0b8a))) (q (q (w 0x41c240816d02a2 0xa4e1198618851f 0x15344ca864b0549 0x1e8c2af82610192) (w 0xa3414781030526 0x9a437e82b701c6 0x41c24c84950b92 0x54400e85c50902)) (q (w 0x33421c40c982da 0x8d44e686670efe 0x26c1ad83a507ee 0x341c28e829f01c6) (w 0x54406487650e6a 0x126424a85c902da 0x41c1a0820b032a 0x28f415540c98902)))))))) (q (q (q (q (q (q (w 0x1a6a066c1b9020a 0x65422680c91536 0x3242268d550042 0x4160108481032a) (w 0x65408287d50b8d 0x32601080c9089a 0x8459381951705 0x2ec4fa8626820b)) (q (w 0xe9404d83cb07ee 0xfa412a829f06b6 0x147428c80e30c86 0x19043248637020a) (w 0x124424085c90c72 0x4160198499092a 0x276c29180850fb9 0x12042e4804b1512))) (q (q (w 0x76c18a84950922 0x12c1ad87a28097 0x1c642e48255074a 0x324025c3150902) (w 0x2144a286da810b 0x1464082806d0066 0x134a042c51d01c6 0x2142e383e9053e)) (q (w 0x172424081950f1e 0x1e3c0428af70042 0x38a042c021032a 0x1f62025c51d0096) (w 0x1a94191831f05fa 0x41e0ca84990902 0xa22022c0210089 0x18d40a8c55f04ca)))) (q (q (q (w 0x4041198129188a 0x17dc07187a1013e 0x12642e480450056 0x1c3c12a81950f1e) (w 0x21425684810e5a 0xe40a840458192 0x86c08081cd0336 0x95406484990f42)) (q (w 0xe6240872d0e1e 0xe4071832302fd 0x11426c85250982 0x32424c84ad020e) (w 0x2bec0e24039810a 0x17240508c450422 0xcc36880e50e1e 0x1a943bc40458902))) (q (q (w 0x8424086d10e66 0x270450c807e813f 0x221c4868659013e 0x134426c8525008a) (w 0x12642e480390b82 0x1cb408280330192 0x21436881950e66 0x1bf201cc0210902)) (q (w 0x76c3d086a5198e 0x3240ca84990b92 0xe424080850e1e 0x251436840398042) (w 0x38c5b584810066 0x4ba01cc0850072 0x314c17386350e72 0x32424c84910196))))) (q (q (q (q (w 0xe400e86fd0c72 0x1cb4387825507c6 0x11601081290902 0x26c4e68d2d1081) (w 0x8406e82bf1842 0x19e45fe809a80ff 0x120439487350206 0x7e41fe8a4e810b)) (q (w 0xc140a081470242 0x21402280cb0312 0x1bf412a807f0cb2 0x1c3c39687290e66) (w 0x126424a84910902 0xe400e80c9032a 0x261c4af8140808b 0x124418282550196))) (q (q (w 0x15940648499092a 0x9f2042c1950312 0x17244fa8683074a 0x7ec04280210902) (w 0x11ec26981890306 0x12c41fb8237032a 0x21601080450136 0x9f204fc8f30089)) (q (w 0x1a0c04f810f1076 0x7406489f50c4e 0x65423d84d30072 0x11404d84b107ee) (w 0x39c1fe41058042 0x8d42b284190372 0x125424880bb0196 0x11401c81950932)))) (q (q (q (w 0x187c4f340bb8136 0x2ec12a8d1d0e3a 0x12c411b85c9020a 0x8404280450136) (w 0x32c08c80ba810b 0x27c08781130d12 0x214393864904aa 0x32424c809b046e)) (q (w 0x32ac4d688ac810b 0x33407480e702f2 0x12441f482550196 0x6546458499092a) (w 0x12dc135801d0206 0xe42e480c906d2 0x322042c085013f 0x1cf44ee80450096))) (q (q (w 0x1140428741173a 0x840ca809f0136 0x37456f810c8097 0x21600e86ff0caa) (w 0x38c68b8ab30071 0x189204fc045022e 0x2ee31d864700fe 0x3ec255810b0e79)) (q (w 0x171423d87bb06d2 0x134a065c01d0586 0x2ec065809f1046 0x11404280c90b92) (w 0x12c1e281950072 0x82c1b48032808b 0x2161818c008097 0x2f7a022c3ef0089)))))) (q (q (q (q (q (w 0x12ac35f409f8466 0x326132809a8177 0x26a065c2670135 0x152404d40cd8aba) (w 0x41e2a6809a820b 0x26a085c5a70135 0x14c413a41198956 0x5063c9809a825f)) (q (w 0x26a0a3c5310959 0x14fc04d41518a8a 0x5fe010831682db 0x12220dcc0210919) (w 0x842bf41c58042 0x7ee010858083f3 0x15f211bc0210af5 0x14c41fe42618042))) (q (q (w 0x99e01085b084cb 0x16ca134c0210b6d 0x8424542758042 0xa2629885ac84fb) (w 0x26a135c26b0135 0x9bc04d428d8ab6 0x9b6136809a84df 0x26a147c0210625)) (q (w 0x206c04d4293918e 0xa864bc809a853f 0x26a160c5ff0135 0x26f404d42c5935e) (w 0xb463ba809a8597 0x2682169c0210d81 0x8448642df8042 0xb9645e809a85c7)))) (q (q (q (w 0x26a17ec99d0135 0x289c04d41eb83d6 0xc064f8809a85ff 0x26a186c9cb0135) (w 0x2db404d43138936 0xc662988ab0862f 0x26a18dcba30135 0x305c04d431f9276)) (q (w 0xd76362809a8647 0x26a1b2cbfb0135 0x84420436b9916 0xf26576809a870f) (w 0x26a1e5ca250135 0x333c04d43db955e 0x5ae0b5809a87eb 0x26a1fec0210eed))) (q (q (w 0x32cc04d440f94ee 0x106e01088388833 0x11ea21cc021133d 0x8402044538a62) (w 0x11ee29887c68083 0x9ca23fc7f70135 0x14c450542738a62 0x122e29888608913)) (q (w 0x26a246cb430135 0x14c42b74491977a 0xe161c2809a892b 0x26a24cc0211809) (w 0x108404d441d883a 0x126e60d809a8843 0x16d2255c531110d 0x22b404d44ad8042))))) (q (q (q (w 0x25e04b809a897f 0x26a260c02110ed 0x1eb404d40a18142 0x74e0e9809a898b) (w 0x26a265cb0d0135 0x8425840f981f2 0x138646f809a8963 0x4e2275c0210ef1)) (q (w 0x8469a41398042 0x14c401085b889df 0xf5601083d489eb 0x26a27cc85f0135) (w 0x14c426945018ba6 0x141e2988c2e89a7 0x26a1a1c3430135 0xeec04d41df83be))) (q (q (w 0x11f623e809a8777 0x26221b1c3630135 0x14c42ce450f8a62 0x148e308809a8a3f) (w 0x2e42297c6bf0135 0x1b4c04d453d8042 0x72e0e5809a8a7f 0xa422a1c7f50135)) (q (w 0x14c440f42918a62 0xda61b4809a8a8b 0x34ea079c53101e5 0x14c406045498042) (w 0x3f607e809a8183 0x86298802102bd 0x4cc0990135 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(3,8412526041763293757582),(6,8670974130622171545768),(8,1026919682631073939),(10,102266796204086),(11,1049461873043996824),(13,1324083581899038743),(14,1581239),(15,1026919682966642856),(16,128650981564526),(17,9150517408498885935224),(18,11677851755),(20,1116995523670302840),(21,1053967670956073071),(25,1491030),(26,927844339186262102),(27,128655075237994),(28,1013432525732102288),(29,67078129041473),(30,792729753093627933),(31,16711655600),(32,531485235679518745),(33,702640712545918992),(34,15101321425),(37,137455262777430),(38,864793941181915223),(43,9224245841297908555949),(44,136351656657006),(45,1004408831453962393),(49,123157785346073),(51,1116992773347090489),(52,1116998272919207993),(55,8188248174),(58,616567590220389695757669228559),(59,9150643509288452178040),(61,105561103163456),(62,8412728721340187746449),(63,6899906508825473589273),(66,8375673092609590755485),(68,842266599142613106),(69,9187491977932741140527),(70,1126036808591073453),(72,8634085138928024019069),(73,47832514355250),(74,9150643509288452087928),(75,9224398956537406881906),(76,9187505488183612997746),(77,1982578),(78,481920898216353809),(79,129204361732262),(80,1017936123883069554),(82,450647957290506994339308322833),(83,8389574766),(84,102264782946391),(85,601707776166452088915801006144),(86,100063880339482),(87,1116976278458261527),(89,1094497317883707456),(90,70730425516621524057718864),(92,9224430485583693209754),(93,136905507037365),(94,14161469587),(96,100613031985198),(97,119309226336310),(99,1008928924963889216),(100,102816485367922),(101,99517816004722),(102,136905640812658),(104,465519862336850895076083253388),(105,15704440942),(108,1121521663621824680),(112,128656685785174),(113,1425454),(118,12215058583),(119,9224435015574619799756),(121,9261193367142224150643),(124,6899861468982519971887),(125,864759855918538810),(126,125356607922290),(127,73752481730196617297141913),(128,8966171585845671755932),(129,1094498419476005020),(130,1126034062429536370),(131,1126034061355532402),(132,136903157686318),(133,16846250098),(134,12281446446),(138,136351925371000),(139,67078128787503),(140,15772442738),(141,616563056637872149712663191697),(146,68916999808162835058630795),(147,927843785739083823),(149,136901748514982),(150,873798942822842502),(151,136355885252723),(152,1058448728514674714),(153,113811198918791),(154,136901748514995),(156,8670843515787280916536),(157,8966176093843681435835),(158,124258706907305),(160,7158178972145177116786),(163,15705333875),(164,136901748514966),(168,134705409581170),(170,4929207435933977210005596417679494),(172,15101091918),(179,6530935620549127372944),(180,123708011520153),(181,75264303267659836323905650),(182,138005152817266),(183,974903),(184,23757406307),(185,873790146729820294),(186,873792345753075846),(187,62569069307998211073687698),(188,124804368777350),(189,842273747377438859),(190,3874140543242767532066),(191,4362534960),(192,873797843311214726),(199,107214464712872),(201,495439392874512422),(202,136904298979537),(203,563017028597145629),(205,1026919682631098536),(207,8412557571358731853959),(209,9224214310602019102867),(210,113812004331655),(214,819750800968704134),(215,128658431287471),(217,124258639798441),(218,14564352151),(220,6510280784),(222,1008892084881121335),(224,927847088032055318),(226,6510313560),(227,1013431976714281105),(229,9224389950988023382130),(231,68915929865478613935382674),(233,102816619552882),(235,614088989948030818806362538136),(239,75564505355516162006646898),(240,837765199746654346),(241,1053944579064430763),(242,1053937981860438154),(243,1053944578930204810),(244,1053944579064422538),(245,129758144315506),(246,15772401778),(250,67077591982135),(252,545000433883217976),(253,545000433077911608),(258,11745444009),(259,128653330301021),(261,1523798),(264,8966131052347232051373),(267,606664070164361070590679220397),(277,68915893012529460500824225),(278,74960263689512799902842902),(279,8412728730135341400232),(280,864791194482958400),(282,557140421934467217319137042511),(283,545000433883349080),(285,9150449853955188408377),(288,66524816048183),(290,4464643538427195088921),(291,124257096310953),(292,4612203968122623287322),(294,102266863739036),(297,127558450012336),(298,1026944424327389378),(300,75566534713555744942579881),(301,11289920815357093109778),(303,127557241790609),(304,545000433883349048),(306,14161166451),(307,563017031416119388),(308,563017030879117372),(309,102816619585650),(310,100617327632498),(311,102816350888050),(312,837769598330101906),(313,1117005965272440910),(314,563017031416119356),(315,129205905178738),(317,9224218816400803995787),(318,6510313552),(319,1058470170803527819),(320,851283145185796182),(322,7158178974346951868550),(324,138004414283891),(326,136905641074802),(327,4362567736),(328,71031328720404376762794099),(329,1017928977057505394),(330,123709555335328),(335,9224489053821406429298),(336,9224493548622994382962),(342,8264983604474263158880),(343,842259452384034902),(344,1117015865373171770),(345,531460493849018393),(347,563014828969910319),(350,8634121157828431667367),(352,9150643531830924034162),(354,136903694917746),(355,12482699290),(357,136904298897522),(359,68917073748276913007493262),(360,129208187142258),(361,563013732813725725),(367,7919722575),(369,544999332425162777),(370,1126024166489366642),(376,71335294340384449388404879),(377,6457108101410201280571),(378,927841588460568591),(381,102265050898493),(382,1126024165952209010),(383,1126034062429552754),(384,136903694655602),(388,106114617548957),(390,1126024166220931186),(391,9187537019978007552194),(392,1117005966950203407),(393,129207180632178),(394,129205704024239),(395,1121530463406276722),(396,75564763627949240576204915),(397,9224489053819258683506),(399,1058473469606953074),(400,1058448728514551943),(401,102816619225202),(411,14794739153262386675778),(412,136904298799280),(417,136904298569842),(419,129208187363533),(423,544999333096251417),(426,113263121064070),(427,100067437764751),(429,129206442123433),(430,102816619479154),(433,6936818045460558168178),(434,102816619503730),(435,4464643538426859544626),(436,1126024164207419506),(437,137455598067826),(440,1116978477548625975),(442,75264303285685782591512770),(443,136353267245134),(445,113263389532298),(446,128656552321162),(447,128656686538890),(448,9150143560244408016944),(449,8228094636420488208523),(450,58639839069350577887559794),(451,544999332425170969),(455,819738700904054798),(457,8634076139426088837262),(459,1058448728514699406),(463,4501505506876257329178),(465,58829241442374),(466,1126029113284747437),(467,122609439457433),(468,68917073743771113484394641),(472,1121520565922168975),(477,56524034345510701504708722),(483,15839338695),(484,1098993770350174322),(485,1121511768487010418),(486,136904902574251),(487,68727597703255),(488,130304208887976),(490,563010433071112251),(492,123157785346070),(493,75566202600093828680663154),(498,13960085673),(499,8412728729586524987545),(501,12214263822),(502,13490315409),(504,869290946692620441),(506,1126024163603136626),(508,75566534722573940588912820),(509,14228807826),(510,7919747131),(511,133602945179798),(512,824254947465371707),(515,9187523509180333392066),(519,129206173646962),(521,4501550550019692224577),(522,122059683815566),(523,1103480874954039442),(524,1121525511576952946),(525,63229099958319),(526,58639839069354975934070898),(527,999913480378474635),(528,68915708536074926610923634),(533,134702188298408),(534,122408203798455938494070850),(535,1026919683100909743),(538,63227824889926),(540,495449291499429947),(544,7919394838),(545,14899699826),(549,16711753881),(550,1523835),(553,16643973235),(554,15704916137),(559,67075712827451),(561,12483518599),(567,9224435015573008933037),(568,8670987650768647307402),(569,1058449279075868826),(572,1058470170803527855),(573,85769893863452),(574,102816619348082),(575,129206173671538),(579,819754099772031030),(580,12483256435),(581,837770147750289523),(582,74962071659600253641867378),(584,1126024162059640946),(586,136351656632435),(588,1116992773347090480),(589,1126007121710071922),(596,129206375022737),(597,1117005965138223182),(598,7718420567),(600,563013182521270351),(601,15168250054),(602,68915671624574580175487142),(607,842273747041992818),(608,35738087784477),(610,71032804631089599825174642),(613,129208186880114),(617,1007731),(624,136904768397426),(626,16711729318),(629,544999333566021687),(630,129207784399021),(631,68727396458543),(632,9187537019979215528130),(634,67077927714903),(636,16711590002),(637,128658431516880),(640,1099002568859426930),(641,9224430507025579278504),(642,127558517203150),(643,136904768389235),(644,1008908577555357744),(645,7158160958848662446218),(647,75564763627946491797192819),(651,130307833176236),(655,100616454987891),(657,71032620078054080590725234),(663,1121525514999603314),(665,14905523218638552064018),(667,616564265231199967617458257975),(668,16845856882),(669,1917051),(670,67078129016879),(671,75567051262933201579212914),(672,1053925883809448025),(673,8670996654669233143922),(674,1116976278525599832),(675,1121525515134034073),(676,7919788142),(677,8707921670213201313906),(679,136904902942928),(680,1126024165750882418),(683,1008892084948238401),(684,563016481593065532),(691,136355885252788),(692,113262180925487),(700,4612231019409416134716),(709,4612235521360111829052),(714,869290946961055897),(717,15704481907),(720,128653062004760),(727,1008892088035311675),(736,127558517137614),(744,13289005225),(748,14351864145614343323654),(751,14315123789751604543522),(752,127557241938065),(755,3318037),(757,15705178313),(758,68915671624575129729958038),(760,10884029392041627942946),(761,3186995),(763,128656685785135),(765,9187491981232015016105),(768,16712106153),(769,702641815480746012),(771,113262180548635),(772,1053922586415644778),(774,8389402712),(777,1818747),(778,15168250022),(779,4362567728),(781,1058470172212961421),(782,1126029113016328365),(784,896269657999597593),(789,14228807859),(790,7121294495597609738408),(799,1121499123834839212),(802,1013431975842234510),(806,684627416971264024),(807,684615321202122834),(821,1237006),(822,75566534713557395552395441),(827,63228093325338),(831,16711655597),(837,819750801304248454),(839,819735405792378934),(841,837749804301860922),(842,864771402066083904),(843,1026919683100868776),(844,927821796849270862),(849,68726658031645),(850,9150512907648506642489),(853,98967590600828),(855,8634008573885799587975),(858,63228093325386),(859,136903157735593),(860,113256207982670),(861,71032029728204924537479302),(867,1103488024061411484),(885,12953321518),(937,74960116241692341310070841),(947,16711876809),(948,12483526683),(951,483350),(952,136351925075990),(953,128658431410379),(957,100613502189678),(958,1058448728514674830),(959,100617059246215),(960,5838954551),(961,12214829175),(962,12282380311),(963,8191286724913870004363),(964,483342),(966,136351656632407),(967,16644489335),(973,123153624801369),(974,127558516924591),(975,136904365760687),(976,12953444512),(977,8228175697365288943727),(978,80273610948694),(980,12953395360),(983,1597563),(984,121509860958346),(985,80273610948732),(986,869296994744795292),(987,8412728724089973891266),(988,1116994972370542650),(989,16644014199),(990,1117005969500332110),(993,100066027823118),(994,136903157882926),(996,100617260753046),(997,1117015865104736310),(998,16711786672),(1000,136354475204704),(1002,136351925067834),(1003,1013429225385042039),(1005,1008906378532282394),(1007,1116998272918937664),(1008,1117015865104982112),(1010,12953551023),(1012,16779059407),(1013,927827290380312637),(1016,37783396492997985302962231),(1017,13288988841),(1020,114907086069847),(1021,136903090692231),(1022,15704998011),(1024,100617059385486),(1025,914331341415366795),(1027,105559626588224),(1028,1053921484755820559),(1029,842269348726947979),(1030,1053928081825734717),(1031,927847083804196911),(1032,927847088032440384),(1033,1597606),(1035,10201554968),(1036,12215058446),(1042,79171347521552),(1043,1499259),(1044,2040037),(1045,127556302250144),(1047,128649974784093),(1048,1053965465556877359),(1049,1053965469784858720),(1050,15033663581),(1054,48384350666807),(1055,71335294344913888814252206),(1057,517946946456313882),(1058,564568668182832002702614200473),(1060,999912930018443345),(1061,130307833036972),(1064,1121523863584637100),(1069,119310837670022),(1070,563016481592795165),(1073,8338820100567148716054),(1075,1116976274834137143),(1079,1026937277300465858),(1080,1126029114626760843),(1082,66524816007216),(1084,1026937277300359313),(1085,1116999922856960055),(1086,531455546046693401),(1087,545000429789265945),(1088,103915594293390),(1092,123709823844559),(1096,7084252354570109820987),(1098,9187505493132019597506),(1100,37783433413511580656353362),(1102,1044959370579132584),(1106,549502382632525853),(1107,123708951314630),(1109,837755302262030383),(1111,1004408832326475930),(1114,999912929817378960),(1117,837755300987248698),(1120,63227824889911),(1121,1269782),(1122,5838684185),(1124,1053965468308422745),(1125,563003284097818672),(1126,8302034753246612430993),(1128,549502382632525850),(1130,8228090130622240235674),(1134,16711811248),(1138,58830046748731),(1139,8412728726838417309849),(1140,9187523497083960484006),(1145,5301813265),(1148,515043509127709532471063355532),(1149,1026919682631073959),(1152,12282151047),(1159,237590),(1161,5301780497),(1167,864776896872423488),(1168,5838921754),(1169,68917073752787110040453280),(1170,1017926777765748870),(1172,15168102569),(1175,71637488888306755050234054),(1178,106115422724249),(1180,102266795638811),(1186,5838921742),(1187,563017027993165874),(1188,999913480378728583),(1189,563017030140837962),(1190,136904902574249),(1193,16712040656),(1195,4353949547791886106646),(1201,16711876777),(1203,136904365760681),(1206,124258706907271),(1207,619026846056118565188234576006),(1209,16712106200),(1210,1126002723126591515),(1213,1053928081825914935),(1216,136349911810070),(1222,237582),(1224,1126029114627186893),(1228,436896998114123801),(1229,5838921757),(1234,8634076139976448901318),(1235,1171515),(1236,128658431410380),(1237,544988885588344857),(1240,75564948117910726198395034),(1243,127558516859049),(1247,5838708761),(1250,15772401851),(1251,16711958726),(1254,66526292623385),(1255,119303521828929),(1257,563016481592844317),(1258,75264044999737504878420162),(1259,15033630809),(1264,136904768463029),(1265,10402586679),(1266,136904365957321),(1267,1900739),(1270,2040024),(1273,1237018),(1274,8389279773),(1275,544757697290793403921059741836),(1278,864791189852258363),(1280,9187505488733100589209),(1281,136351656673399),(1288,1116994974384054330),(1290,12483264539),(1291,119310837670039),(1293,12282175623),(1295,9187041551993266511931),(1301,16711950537),(1302,75566534713553545852207242),(1303,8191286724913869758603),(1305,563010980679213103),(1306,1126034609567867034),(1307,96218408689806),(1312,114362162716832),(1315,837755298436825143),(1316,2039897),(1317,100062068408374),(1318,6604483882421463040082),(1320,124258706972807),(1323,102266795638806),(1324,63227824889878),(1326,116009685147786),(1327,100062068449334),(1329,1053955574717079606),(1330,63227824889881),(1331,136901480063142),(1332,8117409665079062012051),(1333,837753100084912186),(1334,563003285641371677),(1336,1058448728716075162),(1337,96218878656654),(1338,68727597703193),(1340,113262180294678),(1342,5302083631),(1345,8412728729037172129949),(1346,564568668182813988854263464093),(1347,128655343566870),(1348,1126002723327918234),(1349,15705055401),(1350,12483526678),(1351,819740898450972726),(1353,1171482),(1356,96768768483463),(1358,96768768688297),(1359,14564352146),(1361,1116992773615968284),(1369,12282355862),(1371,127555094290574),(1372,2040003),(1373,1017922379652120710),(1374,4612231017210728382493),(1376,1876088),(1378,15167774855),(1380,16711958694),(1381,12282380314),(1382,102264245444630),(1383,4624946529753796700167508703051933),(1384,10201784459),(1386,136905037054153),(1387,1126029114627170474),(1388,1171478),(1391,5301985302),(1392,136902486646953),(1394,1126029114626908330),(1396,68010268680585699823026331),(1401,8412526042313250930856),(1407,864790096045736000),(1408,927847080650039343),(1409,128658431148204),(1410,1004405533187612826),(1411,619028659481759492425294889094),(1412,124258639724678),(1415,14832787602),(1417,9224214306203972616334),(1418,10469777501),(1419,1116992773615976535),(1420,15705317577),(1421,8560316194625559216304),(1422,8670987641421523443850),(1423,927847088837361711),(1425,47832514355238),(1426,106115422920864),(1429,113811266068615),(1430,124256626532487),(1431,1130531062839468198),(1432,96768768532615),(1439,68917073752787110309036226),(1440,4464643554371925901368),(1444,954879133305340103),(1445,927853687049093319),(1446,60150922525369571753476231),(1447,4612231018861271253048),(1450,1116992773347287094),(1453,136354475475033),(1454,68723839295536),(1459,96768768655499),(1461,123709084262415),(1464,128104850071694),(1465,68727597850734),(1466,136349106495504),(1472,7121262966551994310710),(1474,106664910250033),(1478,927841582420713487),(1482,4612235521359776063548),(1483,123159866613912),(1484,106115020071065),(1488,1062963869389430840),(1490,16711811245),(1491,8634013077484957196454),(1493,96768768458791),(1496,14228807835),(1499,1876144),(1500,1017928428643729551),(1501,12282093703),(1503,67103057766469778748882970),(1507,2040052),(1509,1121523862846480534),(1511,122059751022787),(1512,1116991675178483832),(1514,66528306159702),(1516,128658431410317),(1518,4501501009324950544426),(1521,941366132379713688),(1524,8412584595155787833512),(1526,79170608947215),(1529,1058473471016042667),(1530,58034195288669679358836796),(1534,68727194968093),(1536,124806650757288),(1537,8412557571359201657000),(1541,106115422871725),(1544,8670843516337842946223),(1545,619038935314314707081465405594),(1546,1121524965243797678),(1552,544998782669103126),(1554,102261091663930),(1555,1117021362663121002),(1556,12282380463),(1557,1026923531660001430),(1560,106114617524393),(1564,79173159346191),(1565,37783433413509929845137437),(1566,1053941280395296874),(1567,9224218816400804126867),(1568,8338820100567081361430),(1574,481918149437243418),(1575,10200997911),(1576,1008905284121591904),(1578,517946396499173414),(1580,102264782405655),(1581,12215058455),(1582,1062963869657866299),(1583,1053955575388168256),(1585,66528171712537),(1586,3154329617),(1588,127557241798801),(1589,8634013077485426958481),(1590,616563056637872157411526582429),(1591,79173159346235),(1595,11677589563),(1596,74054934573054055740252334),(1600,3154296849),(1602,1053965471932342368),(1612,837770148085809267),(1613,9224218816401206624403),(1617,124258639724687),(1618,8560307163784455504039),(1621,1022419930287661190),(1622,97315168198715),(1624,7600900817820719300686),(1626,68723839295544),(1627,8671019169918859362480),(1631,7158178969948368552070),(1634,564568668182813981154997411985),(1636,136904970084438),(1637,16711950489),(1640,563016478237351991),(1642,12215058491),(1645,616563056637872164558351892637),(1648,123708011577501),(1649,837748700830187535),(1651,3691225113),(1654,8338932737844887019686),(1658,9002857884217955819673),(1659,9187523509178924023961),(1661,75264044999740254395580576),(1664,124806046244943),(1665,1117021364273741935),(1666,136904969683117),(1667,128656685891695),(1668,136347495702621),(1669,85220339105866),(1671,75264044999739704371331229),(1672,6973711533059362496566),(1676,12953460782),(1677,136904366039246),(1682,950324398467506198),(1688,124258102993071),(1691,12282380443),(1692,136904298848429),(1695,11879653422),(1697,127558517113032),(1699,136904365949128),(1700,14563647585),(1701,105561304514670),(1702,102266259505174),(1703,8265006136216093720636),(1704,9224435015574619824334),(1705,9224245838549129486509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577874 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a0afc3ff0135 0x2cc04d40ab8156 0x1d603a809a8167 0x26a080c1010135) (w 0x4ec04d415582aa 0x40e081809a8277 0x26a108c2110135 0x12c04d4217842e)) (q (w 0x26e05d809a8097 0xe624f80390949 0xfe11e803f0fc9 0x1ba05dc57300dd) (w 0x183433343ff8a32 0x1ba428c86f28a63 0x3ce0d380f28a9b 0x64a2adc1471611))) (q (q (w 0x38c2fb855b0322 0x70c001828903b2 0x2420c9c4fd0e5e 0x3140a2455b919a) (w 0x1c1415a8b4e818b 0x87c2aa80870ab6 0x1344290875d165a 0x51c2e484c91592)) (q (w 0x15cc425875f0a2e 0x7940f380f30db6 0x21e27e819303e6 0x1554062820704cd) (w 0x5cc1e683d10eba 0x21c109819d0352 0x145c425875f0732 0x79c0f282db05aa)))) (q (q (q (w 0x7cc28685910326 0xf32043c4fd0e3a 0x13220b9cac90426 0x13f41444193857a) (w 0x33e0678144840f 0x1254144c59100dd 0xa260128288857b 0x941448bdd04e5)) (q (w 0x764425833f1a8e 0x70c2868591040e 0x21c27e814703e6 0x3cc0b982bc840f) (w 0x13f4103814703ca 0x1a945a7427383e6 0x341c28c8d030aaa 0x5cc24a808704e6))) (q (q (w 0x7940c984d101e6 0x7cc27e8207028e 0x7940c98521063a 0x81c0f382d5028e) (w 0x3f2043c1f309fa 0x13f429c81e30976 0x2f743de419383e6 0x317a103c5c5184e)) (q (w 0xb2417382ef0fca 0x15340e185910c0e 0x14e40f981e305be 0x9ce27e80871a0e) (w 0xb9c17787e50e09 0x341c139811f0592 0x1644103806f0a9a 0x13f40f181c30a1a))))) (q (q (q (q (w 0x21c0c9853903e6 0x1adc27c83d08327 0x212c1c8853903c6 0x13f404381f30326) (w 0x64e2ba820a810f 0x19ec06a87c90f85 0xf44062898d029e 0xb6c16a82d908aa)) (q (w 0x794032821502ea 0x107c1df894903ce 0xcec1e9838b0732 0x13f42e485171096) (w 0x2122043c08703e6 0x143413a41e380ca 0xcc06184ac840f 0x9d605386e084e7))) (q (q (w 0xc02144c78f0186 0xcc3eb878f0ae2 0x46e08d8288857b 0x2a0a144c78f04e9) (w 0x147425280e307da 0x56c36786d90186 0xb2624086d1008a 0x1b3c36c8d0f0949)) (q (w 0xb24144804502b6 0x2a6442d8ae085b3 0x225402e823f11f2 0x1b6416c8449088a) (w 0x1204022815b0d9e 0x2a0a02ec2c90512 0x1b6404584a50672 0x1b44022815b0d9e)))) (q (q (q (w 0x17435682c90512 0x29f407d408b8902 0x136c2c280cd1702 0x1b3c36c84a51506) (w 0x22c03786d1008a 0xa2402e86ad0902 0x56c37085970592 0x1f5c40c408b8066)) (q (w 0x1ab45c6806f0116 0x1b842cb848100ba 0x165c16484f50592 0x331202ec6e10066) (w 0x56c08d408b82b6 0x1b64367805d0116 0x1b2c0348cb480bb 0x11cc1be89488117))) (q (q (w 0x14e4071827b070a 0xcc62d8c211902 0x1b2208dc6510d9e 0x128c09b811b0116) (w 0x11d437083d715d2 0x1b3c36c8a8308ee 0x120436f805d0c5e 0x30c444408b8186)) (q (w 0xf5c0ae84a28237 0x30c08d8a830116 0xa2424086cf0db2 0x46e03688188117) (w 0x22c368805d0c5e 0x9ee5678038826f 0x2a140ab8a2b0115 0x9cc36786d90946)))))) (q (q (q (q (q (w 0x15c401942898902 0xf9c08d42c98a92 0x17431786cf0db2 0x2e436442d98da2) (w 0x1e8c4798789021e 0xb642e4835b074a 0x1ab402e862f05ea 0x1b4428c851d0db6)) (q (w 0xf7414440b98592 0x275413d40b98172 0xa26240815d18da 0xbd40198449071d) (w 0x258c04c42d980ba 0xb6440c83e7032a 0xbd405c86cf0db2 0x1d9c542419580ba))) (q (q (w 0x29418786da85b3 0x30c44a811f0dc2 0xa241ee86cb05b2 0x17431781950902) (w 0x29636486cf0db2 0x211413d84471505 0x1b6402e808b02ae 0x294045c4810d9e)) (q (w 0x1e2402e82f4814b 0x9d2052c0a50d92 0x17401c80c30fae 0x65616f86da8073) (w 0x4642968ca50995 0x1e3c0ca84d7098a 0x1b4436786d904aa 0x2b540fb8486832b)))) (q (q (q (w 0x65418089630672 0x2941f3829504aa 0x2a0c22384750172 0xe636c86cf0072) (w 0x33ec24082f5029d 0x121a0cac6cf0db2 0x13ec4b18513019a 0xfa426f8ad50b0a)) (q (w 0x316c0ca8a83088a 0x2e436c86cf00ba 0xe601c81370072 0x29405c85390fd1) (w 0x29408d86d0814b 0x174317803902ae 0x176226806e8073 0xca052c3c70965))) (q (q (w 0x340a08dc28b148e 0x1cca09bc06f03f6 0xa5a0fbc6a504c2 0x41a00dc2990036) (w 0x2c42a842758192 0x9ee11f87cc8163 0xb8a144c0df14b1 0x76c0a342958aaa)) (q (w 0xd6c0a381b2852f 0xb660d4877c8367 0x87c0ed81471945 0x34243a542f58436) (w 0x4cc14b896c8673 0xc5618a8c10852f 0x1d9a19dcbf50e15 0x1c2a1c7cd471a36))))) (q (q (q (q (w 0x340a1e3c2fb1122 0x38a1ebc5f70f8a 0xfbc12743e98836 0x62c0c38527176e) (w 0x12dc3ce84bb0972 0x20a43a9441f8972 0x62c0c3818d088b 0x12b62cb8758890f)) (q (w 0x2bfc2438b230e75 0x1b640c5818d030e 0x12dc264441f883e 0x107e20f81910972) (w 0x5fa243c4ad1a95 0x6340c38aff0446 0xa2c2228bb70316 0x62c0c6818715fe))) (q (q (w 0x11143ce86d8888b 0x19b2222c4b9096e 0x1d3c39684c70b56 0x9428e8527176e) (w 0x38c25d84b9096e 0x121c2b58ac0895b 0xbfa222c445095a 0x12f425b84450a72)) (q (w 0x232c3a243498692 0x61c3558aff083e 0x2edc111818d0316 0x22720c5c3490de2) (w 0x61c25b8bb7047a 0x61e0c5801d0972 0x4e004801301d5 0x1ba0c5c2650885)))) (q (q (q (w 0x94543418d904e 0x99413b86af00de 0x133c0bc81a5104e 0x107e3b787d48693) (w 0x5e43fd81a50692 0x297405b80d5099e 0x124029813e8693 0x14e0c380fc8093)) (q (w 0x2b4400080b704ca 0x200a09fc3490902 0x2b32027c349009e 0x38c546804902a6) (w 0x2c3c56880d5009e 0x4fc0c583fb0816 0x2b32024c0b70692 0x1243c380e3145e))) (q (q (w 0xd2406a813f0316 0x944044049816e 0x5ec000404f81c6 0x82c1d48443027f) (w 0x1fa409f4153830e 0x107a09fc4430a72 0x109c09f84090b12 0x54c1f9834d153e)) (q (w 0x9941fd834500f2 0x353203cc333161e 0x4fa07ec18701fa 0x1e407e84430772) (w 0xbc07580d504ca 0x4b203cc049016e 0x12401780790666 0x1e6c3b24049816e))))))) (q (q (q (q (q (q (w 0xf1c17d86e280f3 0x994016827681fb 0x2dc02480f1005e 0x18f4412827c825b) (w 0x2cc429284cc827f 0xdf41e183bd0002 0x9c017802d0006 0x3c40768889025a)) (q (w 0xd145878a9f0092 0x13aa013c0b707f6 0x14f432140498aaa 0x3b61a283fa816f) (w 0x2bca078c1f50065 0x1e2096c1870b2a 0x54e13081fb0aaa 0x5ee4c8818707f1))) (q (q (w 0xd2a0c5c82f0389 0x61c3db4265830e 0x73e0c381ce85f7 0x225212ac18704a9) (w 0x61c4734349830e 0xb060c382c08697 0x248a008c1870021 0x61c50043c7830e)) (q (w 0xdd60c3837487f3 0x2cfa204c1870d2d 0x61c437440b830e 0x109e0c38b1a883f) (w 0x304a222c1871805 0x61c0cf4487830e 0x12b60c38c2a833f 0x17b20b5c18702d5)))) (q (q (q (w 0x61c0cd44b3830e 0x12de0c385468337 0x492210c1870841 0x61c5414125830e) (w 0x12ee0c388788973 0x25a003c187000d 0x61c1d44097830e 0xf9e0c383e68753)) (q (w 0x7a25ec1870989 0x61c5f4401f830e 0x13260c388fa898b 0x33da25ac1870969) (w 0x61c20344df830e 0x13c60c384f0880f 0xc3a217c187085d 0x61c015430f830e))) (q (q (w 0xb3e0c382ce8057 0x36227ec1870a85 0x61c11540d9830e 0x1f60c3807c8457) (w 0x33ea28bc1871089 0x61c09d452d830e 0x8be0c3822e8277 0x26203ac18700e9)) (q (w 0x61c66d4099830e 0x2ae0c380aa8a87 0x1bb20bdc10b02f5 0x302c18488810b5e) (w 0x70c62641878fca 0xc1c33e8111007a 0x2a2c1158c510dda 0xb9c11e87a10e8e))))) (q (q (q (q (w 0x1b5201ec1870fca 0x154c08340f181e2 0xc1e1738240830f 0xc26049825105c2) (w 0x11020cfc19f0255 0xcb444c444181ca 0x11022a3c7250656 0x4b2220c71102de)) (q (w 0x4b611e83f11732 0x136454e8bf3136d 0xc56316831487e3 0x117e195832908bd) (w 0x252a2adc5970e49 0x117a2aec32b0652 0xa34132445f8b4a 0x158e2ae87248abf))) (q (q (w 0x1c52237c51308dd 0x3642cb83430aba 0x159627c89630e4a 0x1c5413e84670e49) (w 0x15be1e2832504aa 0xc9c1d181ed0e35 0x1c541ee80450e1a 0x87a193c3c50ac6)) (q (w 0x15b403743a38472 0x147402986b28af7 0x110436687110af6 0x159438687210ab6) (w 0x12e40cb86748acb 0xc94194849d1632 0x110c372457d8e4a 0x157438a84810afa)))) (q (q (q (w 0x15942ad83270e4a 0x15743f48714864f 0x1594193810b0e4a 0x18ac18d43278ab6) (w 0x254c16081b502be 0x13f418985110ade 0x1b34192810b0232 0x13ca0afc3270882)) (q (w 0x1c6c2ad832d0652 0x14c01241b582be 0x110436681c3036a 0x1b320e1c15f0e36) (w 0x12fa189c44100a6 0x6d40e486e51a16 0x70c18986b3004a 0x1104366832b0652))) (q (q (w 0x57e0af871b0ab6 0x1c520dac0450b95 0x117c37241c38ac6 0xc9e27a815e8627) (w 0x110436688270385 0x1b3441383268387 0xc4a193c7110882 0x1c340e18481138a)) (q (w 0xc9c28d851d0e36 0x15ac2a343278d66 0x1c42194c15f0e42 0x27b2195c15f0ae2) (w 0xdd626a832d86ea 0x70c19285190e36 0x11043bd86cc864b 0x1c341958329064a)))))) (q (q (q (q (q (w 0x27140a3879e864b 0xca418983250902 0x1b3419381c302be 0x57e0af84d30882) (w 0xa0c215821704e1 0xdec09d8a2c8387 0xfd40e182ff068a 0x46408587e90b96)) (q (w 0x6a40d582d10376 0x70e001800504ee 0x126c08c815507e9 0xbf465b41558216) (w 0x11c400682130196 0x126c0aa800b0a46 0x7b40228481097a 0x6ec08c810b1576))) (q (q (w 0x360e1827705a2 0x9b424880b10289 0x13fc0ba861b107e 0x11c4198837b0f62) (w 0x2c60858369145a 0x50c0a28157082d 0x132402a8ae48197 0x2c400581cb0a06)) (q (w 0x46408584810206 0x740e182d10376 0x7b413b800d034e 0x2b5c20382c0801b) (w 0x2c1fd81190216 0x9941a8835f06f6 0x42c08c8ad7081e 0x2d2a02ac00d065e)))) (q (q (q (w 0x2b5c27e840f1112 0xb941a0800d065e 0x15608c810b00aa 0x992058c2fb1aa1) (w 0x556197835106e6 0x70e14381ef0615 0x4141608583063d 0x3408c810b1692)) (q (w 0x140188b4c820b 0x2d241aa82170aa2 0x258c24e809705fe 0x3408c810b0a5e) (w 0x2d241604105820a 0x152c19f8105820a 0x42c058815501de 0x7ac006832f0232))) (q (q (w 0x12041d5849c8163 0xd1418682e501de 0x46408581eb0162 0x87c51640b1801a) (w 0x2b1401885210276 0x12741aa831f0006 0x13fc4448341001a 0xc3417280550162)) (q (w 0x42c0da81190216 0xe541c881048063 0x2c4006832f04ca 0x2c0f041058062) (w 0x10ac44e83f506d2 0x109c17f81b70426 0x464085861506be 0x2c40f9800d065e))))) (q (q (q (q (w 0x7b2006c03100aa 0x3600681050902 0x7a40f283690d15 0x6b442d89628063) (w 0x112c06840559576 0x40c06584930972 0x15400e83690386 0xa0c14f81cf0b96)) (q (w 0x14402383f507f6 0xbfc001800f0016 0x69c0f440038fd2 0x12e4081400f86d2) (w 0x136c13288af0736 0x7cc0f88009113a 0x1140f280310306 0x1082004c00d001e))) (q (q (w 0xb5c1668009033a 0xfd41fd829f07b6 0x3c2e587e906fe 0x77a004c00d0006) (w 0x1244050826f160a 0x7cc4a98566801f 0x67400781e70312 0x11400480050062)) (q (w 0xbfc00680030b96 0x124c36381028007 0x2c6425c40098a02 0x2c2400180890012) (w 0xccc1fd8bb1000a 0xe006848105ca 0x34001854f053d 0x326a001c2e5008a)))) (q (q (q (w 0x16ac0a340058606 0x6741d140098a72 0xc60428420801f 0x1eca023c4dd0a0d) (w 0xc8c09181210b2e 0x32ac1fa405189a6 0xc8c13585390242 0x2160d3813080ab)) (q (w 0xe5c5898a89000d 0x544151408983b6 0x2c64b381a10c02 0x32e00082391299) (w 0xe5c0cc849b10a1 0x60c2e48b71043e 0x1ada065c0010196 0x424180cb0766))) (q (q (w 0x258a065c0010472 0x316a065c0cb0892 0x34a068c0d50552 0x1332082c4810056) (w 0x48e26e81a111d2 0xe401985750209 0x17ec08184810246 0xcc0fa8194820b)) (q (w 0x40c4fb830b06ba 0x10fc3d4824b17b2 0x3442c68497091e 0xac08281b7037e) (w 0x32c0c181850a76 0x3460068481008a 0x165c40b80410e99 0x4c630686d4820b)))))))) (q (q (q (q (q (q (q (w 0x4ee01985750f06 0xa34227836115a9 0x137427e85871096 0x60c6a4871702ab) (w 0x65606580d1172e 0x1c9c5cb818302a9 0x258c06580d1032a 0x5563e58a4a8197)) (q (w 0x1e3c06941838daa 0xd3441e803281a7 0x66608c831a832b 0x25c1cb83b704b1) (w 0x676050847909da 0x10920dac00d0a75 0x317c03741c381aa 0xc0c1828096839f))) (q (q (w 0x2620efc5c9083a 0x10a45ad83c50196 0x119c24281c504fa 0x11bc1db8a7283cf) (w 0x7460e885c9074a 0x172458e88710631 0x194087808883d7 0xa420f7c9451242)) (q (w 0x6e20f8c30503aa 0x111c25c41f38742 0x11d417d42178a2e 0x55c10b84a3093e) (w 0x7be2d581ee842f 0x10b212cca3307a9 0x57c19b426f82be 0x57e0af85d884e3)))) (q (q (q (w 0x82a02ac055097d 0xabc10542778586 0xa06140820a84fb 0x31a01ac0350415) (w 0x16ac04440c7803a 0xa0e29c83688113 0x82a122c56d0489 0x150c29640f981f2)) (q (w 0x6762e4819c8523 0x14fa0f8c18903e1 0x1ef40fb429f8216 0x54e229815283ef) (w 0x1922154cc650c79 0x13d410542af98ca 0xb3607289568583 0x1d7216bc4f50065))) (q (q (w 0x1b6c38286f319a2 0x1e3403742e58ebe 0x192411f8b6685f7 0x39c07489130f66) (w 0x296400640e781aa 0xa8405e8a9e85ff 0x20440040bd8602 0x69c533408183ba)) (q (w 0xa86173828e83bb 0x6241828d371361 0x62600e826b0a72 0x9c22181030905) (w 0x1aac1438303020e 0x14e41ae82a50342 0x6260c4826b003a 0x9ac19183630549))))) (q (q (q (q (w 0x13544d441898312 0x10a421a84fc854b 0x1aaa180c727069a 0xc044b989630ac2) (w 0x2e94393835104ca 0xc2e3358bca8603 0x13dc1de806506ae 0x131c26685d11802)) (q (w 0x254c5d288dd0602 0x38a152c2a509aa 0x6241f78c6b0ad2 0x30e40a64301801a) (w 0x1cd40c48a150602 0x1bc057814a8603 0x286c08f820b089a 0xfdc074864e861b))) (q (q (w 0x12043b283011202 0xbcc08640e98416 0x2042179c1ab01c6 0xbcc0ff8127824e) (w 0x17145dd8481003a 0x8b2074c30d01d2 0x38c480877f01aa 0x82c2a6851d001a)) (q (w 0x1bc07484810dd2 0x3a622680e90faa 0x1392116c5f700dd 0x3a4480802d005e) (w 0x1bfc385804d005b 0x1c2c2cb806f003a 0x120437e810d0a3a 0x45c39a404d803a)))) (q (q (q (w 0xbce269811681d3 0x1fc3998ba5033d 0x11450d82f30cb2 0x136026802d0902) (w 0x120402681170e51 0x1360d5851f09a6 0xbc1908147099d 0x974217402f8356)) (q (w 0x38c17a802f0556 0x6ac0168481009a 0xbc191802c805f 0xbe244806e805b) (w 0x474232853508b5 0x57c138853304b6 0x178c2f285e70be6 0x640518403017e))) (q (q (w 0x9e407b80f506b2 0x21f41a781fb0536 0x38a00cc43d01b6 0x57c2ef404d822e) (w 0x28e600850280ff 0xb7a05fc1db1575 0x105434c87130aea 0x2aec26786090432)) (q (w 0x5e424d85c90216 0x36e0ba832f0d1e 0x64407ac0e50539 0x133a07bc2570ae6) (w 0x5d40bc80f7065e 0xa2c349868f01b6 0x15c415b40f78416 0x1a5407187b30f4a)))))) (q (q (q (q (q (w 0x3dc367801d1a62 0x1a4c0ba832f02f2 0x7a423f81e081ef 0x5e407b80db1a62) (w 0x36e0ba8331065e 0x5e41978d3107d1 0xeec0ea86090f4a 0x2b2a07bc17501b6)) (q (w 0x68406d84450226 0x5d40bc832f099e 0x1c5a08ec60301ee 0x193408b8a7502b2) (w 0x4bc3d9856b19ea 0x38c19e8ab90e46 0x1440bc832f1a62 0x63c08e830305c2))) (q (q (w 0x16ac26781a1088a 0xeec69880f703ca 0x36c0ba832f02f2 0x7340dd84c880a3) (w 0xcbc55d89e7099e 0x1c8c43d804881ef 0x5e405084c51572 0x3242a84049830a)) (q (w 0x15cc16f411d8a72 0x12420a8699023a 0x182426882190426 0x3dc55d89e7099e) (w 0xcbc1998179017e 0x14434780db02ea 0x201c1cf40498f66 0x2fe12b887e80a3)))) (q (q (q (w 0x98206dc2410675 0xf9207bc17f02fa 0x235437b411d8496 0x1b8a0afc10f023e) (w 0xf442434175823e 0x23542e483e50a56 0xbe2b9802e82f3 0x18f20bec10b0331)) (q (w 0x434034418f904a 0x1e043794199857e 0x1cf449a897a833f 0x1cf40cf801d0db6) (w 0x8720cfc01d0db6 0x5ce11e81730762 0x67c24288c90315 0x129423082668317))) (q (q (w 0x1cd40ac83470696 0x55c02285270a1a 0x350a0cfc4810cf2 0x68624081471632) (w 0x27d40cf8c630cb1 0x1ccc39483f70e6a 0x6842e184810956 0x5640d08347080e)) (q (w 0xa1c4b78c7882b3 0x3ec053419f8b92 0x8cc07141ab803a 0x15e02b80e28377) (w 0x23120eac1cd01c5 0x57c08a41e1821e 0x4561058437118a 0x2aca0afc4530a91))))) (q (q (q (q (w 0x47c28e80e313e6 0x57c24081150cb2 0x1ee466a89d70f72 0x79661480e2822b) (w 0x97439481e98a3a 0x9740f4873283f7 0x10dc0f486588467 0x120412e81fb0466)) (q (w 0xb6465541e993ae 0x38c0f58077012a 0x1ccc673851d0d0e 0x25601984371a06) (w 0x146407181ef0a81 0x25433286590a3a 0x4540f48b550066 0x2564eb848102be))) (q (q (w 0x14743d181b301c5 0xd62408729006a 0x4560e8835b0469 0x340c399851d01c6) (w 0x15020d9c0350902 0x147428c80e3022a 0x12040d984370cb2 0x2540af89d7006a)) (q (w 0x172451a8588812b 0x6ce26a81a0822b 0xa8204aca490129 0x40c37f841d057e) (w 0x1d04105801d005a 0x172404a836b0066 0x1dbc3dc41d193ae 0x10dc0d5876483d3)))) (q (q (q (w 0x165c0f482fb0586 0x74421b876501ba 0xb40ef81028357 0xcc1058713003a) (w 0x7a6671814e83a3 0x8ce06880450131 0x2544eb84290356 0x196c2bd86648357)) (q (w 0x10a411981ab102e 0x340a0d5c09513ae 0x340704235801a 0x8d4068809881c3) (w 0x3840228429086e 0x3433040d18902 0x120406886590a32 0xbea04ac09513ae))) (q (q (w 0x2540d540d1803a 0x6ae229806e812b 0x1bfc15f8bd51681 0x114c3a08737003a) (w 0x96e04a85448497 0x37404a8a590495 0x10d2125c0950496 0x1d5c00c4261869a)) (q (w 0x316c61042678d52 0x92e12d824b0066 0x96e12581e70e85 0x96c06e856d0ee1) (w 0x622138c82700de 0x1bc161801d01f6 0x96c125882704e2 0x96e06e87708313))))))) (q (q (q (q (q (q (w 0x162c01385530791 0x1d94684847d05ce 0x1a1c12d81a5083a 0x1d0424180dd121e) (w 0x1be2013c5c30e46 0x82a12dc76f14ea 0x624013825b01ba 0xfcc1e4425b8496)) (q (w 0x2d0422d82718aa6 0x26aa089c4690226 0x44c33d841d05ce 0xcd400e86ff057e) (w 0x9c41c341138506 0x44c138c2bf139a 0x170c2e28483034a 0x624013825b018e))) (q (q (w 0x18c013c0950496 0x1d2c39b824b04e2 0x9e00e80270e02 0x18e019878d00b9) (w 0x37c08c86211881 0x62608c88628227 0x1bbc08d81290031 0x1dbc00cc6c90d22)) (q (w 0x69615c8a568253 0x1e3462d87710252 0x102094c0270066 0x96e01380330f1a) (w 0x4e414d820101c5 0x19c39186df0932 0x80653a86e08273 0x26641a783f3030d)))) (q (q (q (w 0x4e4100809304a2 0x1e3412585c918b6 0x9c03381290066 0x674071409384b6) (w 0x34a09cc51d0232 0x2eaa069c093004e 0xa424c829b0446 0x1e3436f875d004a)) (q (w 0xa662d80670066 0x4a404980d30402 0x11a41334187804e 0x230c184419d88ce) (w 0x172462d8029030e 0x9c03381290066 0x502014c0d30126 0xd4c1da817d04fe))) (q (q (w 0x19e08c81890142 0x292a049c60d0ec9 0x24c0898027012a 0x9c019824b012a) (w 0x1b8404880248127 0x1d92069c6cb0db6 0x1c243ae80250122 0xae40ce81c48123)) (q (w 0x25404980d30122 0xb0c01380330f1a 0xa612d80290252 0x37c21184571241) (w 0x1b5406f83d88123 0x4e439540938066 0x1b54037871700ce 0x19e019878d0e96))))) (q (q (q (q (w 0xf438089e30611 0x1bc04980671066 0x1b5415c80df0122 0x2542e480290e96) (w 0x9c019878d0496 0xa604480e2804f 0xc4033c3050841 0xd60fd80348063)) (q (w 0x1d0c105848116e6 0x1d0400680898066 0x1b845fe866e8123 0x9c52c80908127) (w 0x9c04880dd012a 0x152048c027001a 0x22402581011a02 0x82c394873d003a))) (q (q (w 0x12042e480330e82 0x1d9425887328097 0x37461080558eba 0x9c048804b0902) (w 0x185c5c280e28113 0x77a069c2ef14fa 0x34c37b80df86ca 0x1b7c3b285c906d6)) (q (w 0x120439986df005a 0x8d40fa81010e12 0x12c29d84810112 0x8d406880270122) (w 0x244025853b0902 0x662068c089004e 0x34e15f86fd15be 0x317c0ef8cb50a99)))) (q (q (q (w 0x14ec2bd802b1a0e 0x44e0808481005a 0x23142a6810f0611 0x1bc6838c5f196a) (w 0x120406981130072 0x15b42e4836b0a76 0x224080804b01a2 0x12c06e8091004e)) (q (w 0x1ba044c0270122 0x134409b40d394c6 0x1bc2fb80e3035e 0x14ec24080d30572) (w 0x24402580d10ada 0x9c044801d012a 0x12e04a8530804f 0x9c32e8089804e))) (q (q (w 0x15b4559804c8123 0x316c013865b0cca 0x205c32c82ff01aa 0x196c04a80910902) (w 0x7cc0a7404d804e 0x12041ff86588123 0x19942b680890cba 0x9c2d086610cb6)) (q (w 0x51c1c74027809a 0xe742418cc9009b 0xa040928b068113 0x11ec13e88d5008e) (w 0x22439487fb121e 0x82c01980270b92 0xca044c5710e26 0x2e92068c20b095a)))))) (q (q (q (q (q (w 0x4060138483008a 0x2c1413e8a6d0cf5 0x12043fd8737026a 0x82c0198027012a) (w 0x35406881010e86 0x15242b8807b0112 0x1fec0ef867a8113 0x32c0e88483121e)) (q (w 0x1c4c1058033004e 0xcc105826b0f0a 0x172405e40d18112 0x2a2089c0270203) (w 0xa3420f40a983ce 0x4d65d28129978e 0x34406e80a907b1 0x2f411740a98112))) (q (q (w 0x2a41a180cb0b92 0x2c12054c089004e 0x1724089809703c2 0x9ac01380cb01a2) (w 0x3ea054c0890152 0x1b543c180bd87aa 0xe408141138aea 0x15d40548113026f)) (q (w 0x174054c0d10112 0x101400b85868227 0xf2c462810f022a 0x5e01380cd00ba) (w 0x123c24b8a69153d 0x40c02e82330796 0x3440448027002e 0x2a403740178152)))) (q (q (q (w 0x33605480d1020a 0x17c1a487af00dd 0x123c24b843f13ee 0x40c08982330422) (w 0x32c00b8097019a 0x2a404480270b92 0x171409380e2802f 0x1dbc61286ec80bf)) (q (w 0x22604a820b01ba 0x2994054c4f9004d 0x157a066c0950416 0xd0c04440d186e6) (w 0x299406580cd012e 0x9c04a85c90416 0x3360cf8bc68113 0x1fec12e84ad0026))) (q (q (w 0x3ac2594013804e 0x1fec00980470022 0x68c0754013804e 0x3412075c5c9008f) (w 0xeb426381470c3a 0x4c5d284d5075e 0x22401384830b92 0x2ae4066822e8027)) (q (w 0x18fc01684810246 0x3ac0a440cd804e 0x9c009802d019a 0x25453240138112) (w 0x25a009c0130066 0x4043fd87c9008e 0x9c06585c904d6 0x25469283ca808f))))) (q (q (q (q (w 0x33662d8033004e 0x2ca075c8c30841 0xb9c1828d4f0aae 0x316c066809701d6) (w 0x171404a85c9008e 0x4c0658089002e 0x1a0a023c483004e 0x25c0ef80f9137e)) (q (w 0xa0c08087fb0232 0x9424180cb0b92 0x2ce01380e31572 0x2cc0668135012d) (w 0x17142e480471572 0x4c0658089002e 0xf2a023c483004e 0x1e8c4f081431762))) (q (q (w 0x135424b83490732 0x153c1a18ab90596 0x32c006809912a6 0x40c059c481008a) (w 0x9c0448013008e 0x7409d4017802e 0x5c00e80330082 0x4140784041812a)) (q (w 0xcc02086d50aea 0xb22020c017003a 0x19ba023c017003a 0xdc01c86d10d46) (w 0x1bc01985750f06 0x74240800d036a 0xde0208047002e 0x6b2020c0130151)))) (q (q (q (w 0x1034208814508c6 0x7f42668ab7058a 0xebc1d9841f17c6 0x19fc121882b0a52) (w 0x9c06584d5174a 0x11e00e85c90936 0x5ac044c18b0e8d 0x172400e808d004a)) (q (w 0x10404b8047004e 0x120c01b80170b92 0x10601380130196 0xf5a023ca7301c5) (w 0x1204009808d801a 0x15dc01b8041008a 0x1972009c017004e 0x9a00bc0130096))) (q (q (w 0x12c4330865706ea 0x120432c865b0cce 0x1e2201bc013002e 0x15d407d865100ea) (w 0x1964333865b004e 0x4c01b80170902 0x198428c881700de 0x120432c8037001a)) (q (w 0x1ba020c013002e 0x19442ba8037011a 0x120440b8041003a 0x4c32d8017008a) (w 0x1ba009c0270aee 0x4c00081a70a3e 0x1e5898006802f 0x5e269801705ad))))))))) (q (q (q (q (q (q (q (q (w 0x39415880910dd1 0x2141428974804f 0x142c64c829703b6 0x69c40985c90102) (w 0x296201bc0130002 0x202c10580418562 0x7c559850b01aa 0x33b40df83b91002)) (q (w 0xdc0a3879d1a62 0x4c00081a71026 0xac446086c8806f 0x7bc525404b8066) (w 0x12c0ed80230862 0xdc01980130002 0x144c040758906 0x73465f8bd11186))) (q (q (w 0x10c407287230046 0x4c00085c90f96 0x4f452580818066 0x1d40a3896d0096) (w 0x120c01b80130002 0x2a240028048810b 0x43c18c81c5106a 0x172400980010296)) (q (w 0x25140878065000e 0x20404280e50296 0x25b401985c9027a 0x4c0008075028e) (w 0x1e24180370096 0x69c40986bb0025 0x88c5ae8078806f 0x31c01b814719da)))) (q (q (q (w 0x4c000877f034e 0xd340e18ab28093 0x9dc01b81471a62 0x402480130efe) (w 0x1f2a024c5c50026 0x1d613b804b8f02 0xfc2040c8c104ed 0x20452540858472)) (q (w 0x120c003804900ea 0x1dfc01b4007802e 0x142200bc0130002 0x200400f850b03b2) (w 0x33b41dc8223048e 0x69c00b81471a62 0x5e38b80130002 0xde376807514b1))) (q (q (w 0x394009800103de 0x602024c7370daa 0x19f41568319000a 0x42e4874d13ea) (w 0x1cdc1fb87170026 0x31441838d5280eb 0x4c00085c900ea 0x4f401b86d50e2e)) (q (w 0x394024814712da 0x1d2c38080170daa 0x4c00080070e6e 0x77464c40078906) (w 0x4a00bc1a70256 0xde2418007096e 0x27b2024c7810da9 0x10a4130407584e6))))) (q (q (q (q (w 0x51c26a89ed098e 0x1c00b8033006e 0x12003c0130002 0x135412f40058242) (w 0xde1588c24802f 0x10e2040ca5f08b5 0x33240d5408d905e 0x134c27a800709a6)) (q (w 0x12041c781aa812b 0x2540a3800709a6 0x2a64a28038812b 0x31e37087810df1) (w 0x31a066c4b10db5 0xea2075c6e103de 0x8fc1f684a90972 0xd410540f18026))) (q (q (w 0x25400384810066 0x69c0738ab2806b 0x1cd428e80e30026 0x3ac0038481012a) (w 0x120439a851d01c6 0x39e01a8095000e 0x2c242538a4d0545 0x17142698481034e)) (q (w 0x3ae003802d012a 0x121c46a801f02f1 0x13644fa86791962 0x38c02f851d02b2) (w 0x120402285c901d6 0x39c01a83f7012a 0x2c5a00fc007005a 0xfdc2e284d31132)))) (q (q (q (w 0x394489864681d7 0x3ac07880391132 0x1c2698335094e 0x39c01a83f70b8a) (w 0x25428e80e3003e 0x9bc460866e81f3 0x183c468846b08da 0x3ac3b484af02e2)) (q (w 0x1dc2075c4d3162e 0x3c40f440fb81ca 0x39407d87f10dce 0x3e40f580eb0072) (w 0x138c01a80070902 0x1474071801f01ce 0x1c0098ccb012a 0x135425581f6806b))) (q (q (w 0x120401a815909a2 0x7e00f8095000e 0xd6240802d1249 0xd453182b509d5) (w 0x38c0d0855509a2 0x17dc6838c5f1a06 0x120400f81470366 0x19ba003c095000e)) (q (w 0xbbc42e88430072 0x1b5458a845a803f 0x7401983f709a6 0x740198921000e) (w 0x21418a8769000e 0x1c009812d047a 0x4c0b187a0806b 0xd60038035010b)))))) (q (q (q (q (q (w 0x7441a88d10065 0x4b43b480350b36 0x4f426280070026 0xd40a38007047a) (w 0xd600380850906 0x12ac37482d30e69 0x8bc5cc81170cf2 0x15c40b48ccb1482)) (q (w 0xe9c071801d0066 0x114269800700b6 0x25600980350002 0x39e0b48a41045d) (w 0x25459280450026 0xd4003805b0002 0xd627c80078026 0x402dc00700a5))) (q (q (w 0x46c36440958026 0x13541d98ab681d7 0x1bb2078c097174a 0x18340564037806e) (w 0x12408f820b0096 0xee43f940498416 0x12401b400f801e 0x3c2025c0950093)) (q (w 0x1c06585c9006a 0x2561ea86e0806b 0x4c01ac0350001 0x120a025c4830096) (w 0x74a01ac013006a 0x10c41b840cb800e 0x32c0e280330f96 0x4c000804b106a)))) (q (q (q (w 0xce4218823681e3 0x3b4083855308ba 0x13441de836d06fa 0x2cac0d484cd0a4a) (w 0xe1408783530106 0x464018853b0706 0x3240028303066a 0xcc3c685c90142)) (q (w 0x3c078804b0196 0x4c00080070906 0x30fc4f1868e8107 0x73418281330842) (w 0x3c0418125012e 0x120c06580330b92 0x4c000804b000e 0xc4050408381e2))) (q (q (w 0x20a018c007030a 0x19c04b4035806a 0x1cda033c0070b92 0x12c06586d5037a) (w 0x20e01a80130002 0x1b5407288c30061 0x4c000804b0196 0xc604180350e6e)) (q (w 0x314415681cd0265 0x4c000803100ce 0x20c24180350096 0x120c0098001001e) (w 0x3e0fa820a8003 0x341a00dc5f10035 0x153462f8d0319a2 0x120402d813700c6))))) (q (q (q (q (w 0xc60038001001a 0xddc01aca7d0fa9 0x17dc6a580010902 0x12042268007001a) (w 0xc601880e30002 0x992025c1f5026d 0x11d423b83350896 0xc422484a50006)) (q (w 0x40c0ab80450b92 0xe0008013000e 0x1ed2018c21d01c5 0x82c2ba82bd0072) (w 0x40098163003a 0x38c00685f680b7 0x42408007010a 0xc02d806f00c7))) (q (q (w 0x12c0194003889a 0x40da80030196 0xcd406f404b800e 0x1c000802d0506) (w 0x39401d81c0805b 0xb401981370aea 0xc24081b50096 0xee00380010206)) (q (w 0x4c0b1804501cd 0xec0b18b250002 0xee00180010026 0x14542a98275012d) (w 0x108c5d081f907e6 0xad425284290696 0xac1b58d030972 0x172400685eb0166)))) (q (q (q (w 0x55c05585c5008a 0xb409b80e50026 0x38403180030206 0x1c00084810076) (w 0x19451b83108003 0x31dc1ce81a70f12 0x1bc2b584950dee 0x47c3ea400389a6)) (q (w 0x5340328a36800f 0x28440d388f30c62 0xae00081ec8027 0xbbc3f084670af1) (w 0xb63ef86df1406 0x28dc321818f11c9 0xac0a6806500da 0x1c009802d034e))) (q (q (w 0x38a001c16f0006 0xe02e8003006a 0x1c2436f82490ec9 0x313c39383e6800f) (w 0xb606a8ab28027 0xe41b781971545 0x340298a03184e 0x1ff40b787d518ee)) (q (w 0x1bc001815f001a 0xc0af800d0ffa 0x1d2c19c839e8007 0x1dbc01b40358b86) (w 0xb628e80e3005a 0xbdc17c843b01ed 0x15542338b951682 0x1b8c37b823b0df2))))))) (q (q (q (q (q (q (w 0x17142e186ed0d22 0x31540d8801a806f 0x210c17582e902fe 0x1d5c3708257056a) (w 0x170c1cf84670d52 0x6e08f851d0b8a 0x6c3a682490da9 0x119c1cf401b823e)) (q (w 0x6c02887008077 0xb401b811f006a 0x82a00dc0030b86 0x1bdc3298c591842) (w 0xf9c4e98670805b 0x204c37b86f9005a 0x86a016c001034e 0x31ba01ac1a701e6))) (q (q (w 0xb42008035047e 0x38c1ce80c10b96 0x400d80030a3a 0x194c171820a805b) (w 0xd600086e707ce 0xd433888bb1875 0x1bdc36486f90aaa 0x6c00185c30dc6)) (q (w 0x47c0034035805a 0xad400f86e0800f 0x3f41474037823e 0xa641778012808b) (w 0x11401c82571086 0x1c08f85c5006e 0xf9c33940138002 0x2fc01bc85d0caa)))) (q (q (q (w 0x4c37d86cb0e16 0x17140168035000e 0x4e000801b0006 0xac2a684011a0d) (w 0x82a00dc0e3021a 0x6c36486ed004e 0xe74001851d0026 0x1b5401d86e0804f)) (q (w 0x394105402d8b86 0x11608f82c6806b 0x6c013811f005a 0xe74001851d0026) (w 0x9c00682e4804f 0x147428c839d0036 0x172001c0130006 0x334439a401388a6))) (q (q (w 0x1bf437487330da2 0x9e21887da8037 0x1fe4016c001177d 0x230436a878900ca) (w 0x9e1fb811f004e 0xbbc20088430da1 0x1ba4303873500be 0xac4306404b8dfa)) (q (w 0x316461040518dda 0x19c402882170ca6 0x1b9c10583f713ea 0x12c37c80010dee) (w 0x38a02dc0030026 0x1d94031c2b70802 0xf8415740678e12 0xb455980e300db))))) (q (q (q (q (w 0xf3c52c806501aa 0xfdc08f84310f12 0xabc12680e2805b 0x1c9c333807d07ce) (w 0x47c2e280630e9a 0xdc38540838002 0xb404186fb0e02 0x47c269820b118a)) (q (w 0x18c3af402d8002 0xb403340378e0a 0x4c02585c500b6 0x7c056402d8006) (w 0x82c4fe811f004e 0x12c016805b000e 0x1e00184d30026 0x22d2009c07d015d))) (q (q (w 0x7e0008bcf07c2 0x1bf439a837700c5 0xe00186e90036 0xde40e5847f0145) (w 0x2e08581190016 0x9941a884d705a1 0x2c246826d05fa 0x24a4528899106d6)) (q (w 0x38a005c1190216 0x1bcc3ea805309de 0x1c001800b0df2 0x1d742b680368037) (w 0x19245ba8062804f 0x12e3dd853c805b 0x9643b780130fa1 0x274016804b00c6)))) (q (q (q (w 0xb606e86548027 0x4c384856d07f9 0x14c0718027004a 0x2c226801b0416) (w 0x7a005c0070006 0x2c19a832f1a62 0xe2c5d0400b8006 0x6e00680508027)) (q (w 0xf7445380131349 0x91432940138002 0x4c1a68a8d07ce 0x8ec072801b00a2) (w 0x1b8c37b86f90d92 0x2c1058003000e 0x1e0436f40138002 0x9e3e581308037))) (q (q (w 0x47c056801b19a2 0x139c134401b93fa 0x19bc236819700de 0x1e0417786db0072) (w 0x6c4fe844d018e 0x4c005878f0416 0x1052003c0070056 0xc00386e7134e)) (q (w 0x81c62e40038002 0x1e1ee855505de 0x1922005c4610ced 0x172a009c7351226) (w 0x904370401b8002 0x34c4071404b8ab2 0x14e02980e280a3 0x184a02dc001038d)))))) (q (q (q (q (q (w 0x285447940678002 0xb02041c7350c92 0x144c2644085889a 0x5ec27e80ef12c6) (w 0x26c08c810b0996 0x26204bcab909aa 0x5b42e5409992c6 0x2f1c6a380010137)) (q (w 0x28600180970bd6 0x13544b9809b0b81 0x400180850142 0x2841e280b5139e) (w 0x25e0018085012e 0x47404dc4e101b1 0xc04284d5174a 0xa342c340a1812e))) (q (q (w 0x21404b80a10976 0x25e00184d51572 0x17202cc01d00b1 0x7452b40a18326) (w 0x53c0f181b88147 0x52055c1950002 0x1b5200ac059003a 0x82c62d8ccb012a)) (q (w 0x28c00a801d0d92 0xb32007c44d001e 0xf441940158322 0x121400e815480b3) (w 0x24e41fb8080812b 0x1e04040c20b003a 0x104105800f0b86 0x170c105808101ca)))) (q (q (q (w 0x252020c485001e 0x62040c20b0f02 0x940968653034a 0x3ac072802b0de6) (w 0x82c04086f70d92 0x10400785c5003a 0x1b4401a8a788033 0x2c10540418a3a)) (q (w 0x30c36a89391112 0x643c0800b803a 0x22aa040c20b001e 0xa5432983e700fa) (w 0x1bb410580010df2 0x7c00580810dee 0x2e0718019001e 0x25636a800d0db5))) (q (q (w 0xf741f3815d03ad 0x11437940a38002 0x3c012800b012a 0xf62056c01d0032) (w 0x254056800d006a 0x3c00e80250016 0x2174370400b8032 0x1b5404580358cde)) (q (w 0x22e00e86c90dbe 0x25600082171519 0x25432982950df1 0x1bdc376820b01ca) (w 0x6404580810dce 0x130c49788a68103 0xf741298ba70a56 0x20411e81ed007a))))) (q (q (q (q (w 0x2e00080190016 0x4b43a6885d0cf9 0x147405f80e30cba 0x7439586d50e96) (w 0x2c00c800f0b8a 0x1b7c05c8034807b 0x1da201ac03d003a 0x38c11e814b19c2)) (q (w 0xf400580e514f2 0x2a3201ac20b006a 0x3941718653025a 0x82c2aa801d0d92) (w 0x1ba428e80e30df2 0x2c00780350dee 0x40f68058806b 0x15340228a62807b))) (q (q (w 0x2c01a803d001a 0x2e007801d0032 0x740a381731829 0x137c62d8acc801b) (w 0x38c2f0801d061e 0x2ae426a800d007e 0x74020400d8016 0x6401f80e28033)) (q (w 0x36005800f001a 0x22454583431879 0x138400e802502d6 0x34007803f09aa) (w 0x7b42fb40198016 0xfc012c00101c6 0x3c005800d0032 0x3603580b68017)))) (q (q (q (w 0x28a007c1170dd1 0x66000815d0522 0xf0201ac0010939 0x4250403d8002) (w 0x10600083c2807f 0x110a022c001077d 0x41e340598002 0x22e00089c48103)) (q (w 0xf9a04ac0010815 0x429640a38002 0x2be0008392815b 0x38a000c0010c89) (w 0x86c07140b383b6 0x2de10f80e2816b 0x38a05cc1ff049d 0x76407140bf8442))) (q (q (w 0x31e0d380e28183 0x38a064c21901c5 0x84c07140cb842a 0x3763ce80e281ab) (w 0x305206fc41901c5 0x11cc07140e183fe 0x3ae53880e281cf 0x38a076c20501c5)) (q (w 0x5dc07140ef896a 0x3ce21780e281e3 0x38a07bc13d01c5 0x1dc07140f98456) (w 0x8e01180e280ef 0x38a07dc16701c5 0x32fc071409f813e 0x4064b680e281fb)))))))) (q (q (q (q (q (q (w 0x13a081c27b01c5 0x774071404f83fe 0x5e00b80e2820b 0x17a083cc3101c5) (w 0x7fc00f405f83fe 0x960ff8024803f 0xca071c48b01c5 0x2c001410b8866)) (q (w 0xfe167803e8227 0x29ac144411587be 0x1bb414580330ca6 0x2c04b86e28237) (w 0x3945248090823b 0x24608986ed0dd2 0x46c090c3f913d9 0x46e0898ab9061e))) (q (q (w 0x46c14587810065 0x47404880328237 0xea048c11b0516 0x1c0438586fd02ea) (w 0x40c041403b8016 0xacc33389ed07f2 0x24412b8ab90ae6 0x113408d802f0076)) (q (w 0x119c50f40838226 0xec4a380828207 0x95c08d844d005e 0x2ae4090402f8122) (w 0x15cc22680e88077 0x29a041c11b005e 0x147408e4091901e 0x113400740a78dd2)))) (q (q (q (w 0x1cac35c8a1e801f 0x244007806f0a3a 0x1134005811b0106 0xcb401785730226) (w 0x3e08984d51572 0xbe18b80d1053d 0x2c7a007c00f0055 0x13a429b40838016)) (q (w 0x10a423383f70d6a 0x1be437680e514b2 0xcc05087fd0de6 0x44c26a800f0516) (w 0x51c00a8ac88123 0xcc05085c50122 0x56145800f0226 0x13545d281090135))) (q (q (w 0x44c55c80150252 0x3214081854c802b 0x2c00a8d0718be 0x5608980a1001e) (w 0x1c1437981030ebd 0x2c00a851b1062 0x5608980a1001e 0x2842e28c4f0849)) (q (w 0xd422484290066 0x1dcc453834d0a9e 0xa2c00a83dd09aa 0x2c0a01ac00f0226) (w 0x15340268343195a 0x5401a8d0718be 0x3c050811309aa 0x2794017400f8016))))) (q (q (q (q (w 0x1b3c03a811901be 0x1c0244015801e 0x6c01585910dc2 0x2c36580150dbe) (w 0xa003c00f0d92 0x56007800b00ea 0x1b2436581030dc1 0xbe005800f0006)) (q (w 0x264040844901f5 0xe416582530a9e 0x5c01786d507ba 0x1b3c005800309aa) (w 0x1e00a8007001e 0x3640a381bb1a09 0x44c08280e31592 0x1c0298007018e))) (q (q (w 0x561ee803e800f 0x5e003853d0de5 0x1c10582590dc1 0x3c364800b0d96) (w 0x35c15d807e805f 0x894113807300e2 0x185c0a6814b0982 0x3194317807d0ca2)) (q (w 0xe433782ed0222 0x1b5c367802f0daa 0x2c36586c90d1a 0x1d1a017c007001e) (w 0x1940224035811a 0x5e22680168093 0x1bb462c8a6b14b1 0xb43b740538416)))) (q (q (q (w 0x285403682a4805b 0x18c089820b000e 0x12dc1878053005a 0x1c00f820b0ae2) (w 0xb60058113005e 0x21401bc51b006d 0x82c2b8802d002e 0xb6003802f0016)) (q (w 0x1be400b851b0179 0x1c00586f30dda 0x5c01b805c802f 0xb4015802f0016) (w 0x11201bc20b000e 0x18e1f080538ee6 0x10e404e8065104a 0x2c385874d0f12))) (q (q (w 0x1b600b8035000e 0x832038c3d50e01 0xf4c11187730092 0xaa2024c4d50f9a) (w 0x26a41f08103023e 0x72403680710092 0x5c01b85c5006a 0xb426a820b0056)) (q (w 0x5e08980070016 0x4056808f0171 0x1dcc27d8147048e 0x135469c84f111ba) (w 0x1c00f802f0016 0x600b83dd0226 0x34e427c80b101b1 0x5c089802f0002)))))) (q (q (q (q (q (w 0x25a003c0830003 0x1c00bc0010016 0xae04f8c00800f 0x3c005810d0d95) (w 0x38c0158146805b 0x1d406e8105018e 0x2c02015c4d5001e 0x44c01580a70016)) (q (w 0x17c00b402f8002 0x4005802b005e 0x41406c402f8226 0x6ec4f68d3f0186) (w 0x31c05a4035801e 0x170408c8a63079a 0xb400b803511ba 0x5e26a8001001e))) (q (q (w 0xbc00b8025000d 0x172003c1130002 0xac105857100be 0x5e08980010016) (w 0x3e0078cd50d91 0x17440a88a17054d 0x13e406c8bc7036e 0x2642248505001e)) (q (w 0xb2c1a18255084e 0x13540008007002e 0x2ae400140018226 0x98c000c00b0002) (w 0x1e18180008007 0x2005c5ab0001 0xb6c000400f8166 0x961708000802f)))) (q (q (q (w 0x2015c2dd0001 0x754000402d85aa 0xd60608000805f 0x201bc3050001) (w 0x16400040498526 0x176045800080b3 0x202fcb2f0001 0x39c000406d888a)) (q (w 0x1ce075800080e3 0x203acd110001 0x4ac000405780ae 0x1fe077800080fb) (w 0x2040c50f0001 0x1dc000408381f2 0x216544800080ef 0x2011c0230001))) (q (q (w 0x14000408b81fa 0x260048000800b 0x2014c0290001 0x5c00d400183e2) (w 0xdc00384c8802f 0x20402b8010800f 0xc72008c107010a 0xde3758d190106)) (q (w 0x156202bc00f1516 0x2063858701123e 0x2af436a408d8482 0x23e36f86e10cde) (w 0xdc441a804b0101 0x3dc0cd8005011e 0x51c01982e7005e 0x15c01287e9001e))))) (q (q (q (q (w 0x3c0a381010116 0x2dc26180ae800b 0x3245dc4025801e 0x3c581852b004a) (w 0x20d435a4025805e 0x3fc228404b8066 0x314025803f012a 0xe341a28389025e)) (q (w 0x1494022836d06fa 0x9406580d500be 0x14043802d014a 0xbc07b819b006a) (w 0x3c0a381010116 0x66c080808b0006 0x3c0a3802f01ee 0x9669f8454800b))) (q (q (w 0x1b4201fcd0300dd 0x17e370804b819a 0x341c38584130e99 0x12c437e40818b36) (w 0xad40a9408b8e0a 0x33a048c0810116 0x2e841f1825500c2 0x316c02d80130116)) (q (w 0xcc05184b900d2 0x204048804a8027 0x1faa009c0330026 0x34c06d880d07fe) (w 0x134402a8013039e 0xb405280331a86 0x940cd801b010e 0x51c01a802f092a)))) (q (q (w 0x1402b800f0b36 0xbc4046808e800b 0x3cc000809f0a26 0x21400882e70812) (w 0x1dc014807300e2 0x600280ed0016 0x2fa005c0830dd5 0x1d400380e515b2)) (w 0xf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962071659620045924753454),(1,12148170899),(2,74960558972556758899122222),(3,57128460357338364948176942),(4,2056419),(5,106115557031982),(6,8633724811920540033039),(7,15771983918),(10,123708950970510),(11,1400987),(12,8634089650224702693533),(13,250),(14,1581239),(15,13893132335),(16,128650981564526),(17,1117006518450847790),(19,1117015865105031222),(21,103366039781530),(23,11611234350),(24,96768432914478),(25,1491030),(27,12953387054),(28,123707273224246),(29,16711778457),(30,114363102445710),(31,9150639016130628223094),(32,113813011087502),(33,702640712545918992),(34,114363102478478),(35,95119165472814),(36,124258908299378),(38,136904902819955),(39,1053921485091364879),(40,124258102992942),(41,1053969870113857678),(42,9150639016130493964375),(44,114),(46,235),(47,8634004068082584838198),(49,1053969870046240910),(51,123),(54,100617327837352),(55,8188248174),(60,136354475245657),(61,105561103163456),(62,16711606438),(63,824257149509353518),(68,128657894416490),(69,70729761370774030705680448),(73,819740901806628918),(81,123708078530713),(84,1013409982253293582),(85,7637771754980155777046),(93,67077927714871),(95,93469629595694),(99,12282290222),(105,8634004068083054854198),(112,1121524965243797551),(118,11409891374),(120,62569069307995462026018862),(122,531472588476923942),(133,100062068416537),(138,1013423726350442638),(139,67078128787503),(159,123154966642704),(163,15705333875),(193,136354475720758),(198,12281888878),(226,6510313560),(231,8634004073580612993088),(242,12282380334),(278,1053955570690605103),(280,864791194482958400),(288,66524816048183),(313,119309226369078),(377,64878904205359),(389,1121523862846480398),(391,1121525513724731586),(412,136354475212893),(435,4464643538426859544626),(448,9150143560244408016944),(487,68727597703255),(501,12214263822),(516,98968060395688),(525,63229099958319),(538,63227824889926),(553,16643973235),(586,136351656632435),(631,68727396458543),(643,136904768389235),(672,1053925883809448025),(717,15704481907),(763,128656685785135),(1048,1053965465556877359),(1075,1116976274834137143),(1082,66524816007216),(1092,123709823844559),(1106,549502382632525853),(1159,237590),(1168,5838921754),(1172,15168102569),(1186,5838921742),(1229,5838921757),(1251,16711958726),(1270,2040024),(1274,8389279773),(1330,63227824889881),(1351,819740898450972726),(1353,1171482),(1380,16711958694),(1461,123709084262415),(1526,79170608947215),(1588,127557241798801),(1676,12953460782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577874 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x394120890f0ce5 0x8c02a40118126 0x2c01980070022 0x14076802b05ce) (w 0x3b401b40078002 0x25140c1400b800a 0x11c03280a90066 0x4e01980ed0812)) (q (w 0x3d43708039004d 0x4c00180f10322 0xe0198251092a 0x441188367151d) (w 0x9440118003092a 0x22c38540038066 0x441b3805e8023 0x2c019800300aa))) (q (q (w 0x1424a800704a2 0x60a000c0590002 0x2001c0331242 0x130c0294005802e) (w 0xf7454980bf007a 0x14000810f0006 0xfac069400180ba 0x1254002803100ca)) (q (w 0xe000805d0b36 0x34c0e78875007d 0x88c68c859b092a 0x16402e80010006) (w 0xe004801a8003 0x51c494806d03c9 0x16000800f005e 0x31c002807f03c9)))) (q (q (q (w 0xca000c0590002 0xd344f68429086a 0x16402e8147138e 0x31c03e40058002) (w 0x452000c001000a 0xf8409f400582ca 0xa6a003c3c516d6 0x15cc43380bb0412)) (q (w 0x15cc11680008013 0x1d32005c05d0b36 0x1c22007c70b0702 0x1162008c701079e) (w 0x194003804506da 0x21d419c400780d6 0x3c00883f7000e 0x266c0ad8672800f))) (q (q (w 0x2ac3a6400f8c66 0x4601980e500f2 0x15cc0378203000d 0x58400640078066) (w 0x1c00a800f0012 0x15cc0a7806500d6 0xcc07280e10b36 0x4005805d028e)) (q (w 0x2242778010800f 0x260a380e10ae6 0x19403580050085 0x1c0048019128a) (w 0x2c000805d0066 0x38424a8116800b 0x4368805d028e 0x1e00286e10b26))))) (q (q (q (q (w 0x42c187803b0ca1 0x119c1e781c50dbe 0x2601986e10daa 0x222433784611149) (w 0x1b842c980090072 0x1b6a004c2730066 0x1c01980090836 0x132002c001000a)) (q (w 0xbcc000400780ba 0x82004c00708a6 0x1ccc000805d0bee 0x12003c009000e) (w 0x7403d4009831a 0x8a4634863a8017 0x18c5f6400d8446 0x644006820f00ca))) (q (q (w 0x15c400084d51592 0x1740a380090016 0x141a005c005000e 0x13a006c4d50616) (w 0x174006806500c6 0x2c000800709aa 0x114c0044005800a 0x15045324007800a)) (q (w 0x20c434180a30cc2 0x1d7c1fb83cf13ea 0x146c02e875d0e7a 0x1640008005000e) (w 0x2002c3330003 0xcc40004007865e 0x2e38980008013 0x15d42b880490d9d)))) (q (q (w 0x1bc00180050002 0x1c7428c80670016 0x16000870f00ba 0x2e002801f0001) (w 0x2400380410009 0x2514367400580ca 0x4002871300a2 0x1800b000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h45 h79 h92 h95 h107 h109 h115 h119 h120 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577874 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1136,(R u34 Z2131 34),Z3635⟩,⟨Z342,(R u82 Z1322 82),(R u127 Z2416 127),Z3954⟩,⟨Z606,Z1529,Z2744,Z4070⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),(R Z3096 u188 188),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1181 u95 95) u119 119),(R (R Z2192 u47 47) u171 171),Z3866⟩,⟨Z405,(R (R Z1388 u92 92) u95 95),(R Z2485 u128 128),Z4008⟩,⟨Z650,(R (R Z1656 u95 95) u128 128),(R u120 Z2898 120),Z4099⟩,⟨(R u115 Z952 115),Z1968,(R u63 (R u45 Z3138 45) 63),(R u115 Z952 115)⟩⟩,⟨⟨Z194,Z1222,Z2262,Z3911⟩,⟨Z486,Z1418,(R u115 Z2624 115),Z4029⟩,⟨Z720,(R u98 Z1736 98),Z2945,(R Z4122 u107 107)⟩,⟨(R u82 Z1012 82),(R Z2009 u119 119),(R u63 Z3237 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1265,Z2329,Z3935⟩,⟨(R u15 Z525 15),(R Z1496 u95 95),(R u120 Z2691 120),(R Z4049 u126 126)⟩,⟨Z821,(R u98 Z1836 98),Z3007,Z4165⟩,⟨Z1070,(R u120 Z2047 120),Z3328,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1148,(R u98 Z2151 98),Z3642⟩,⟨Z353,(R Z1337 u92 92),(R (R (R Z2458 u16 16) u47 47) u176 176),(R Z3960 u126 126)⟩,⟨(R Z615 u92 92),Z1540,(R Z2750 u119 119),Z4077⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1190,Z2223,Z3898⟩,⟨(R u1 Z426 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2511 u51 51),(R Z4015 u126 126)⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z4103 u107 107)⟩,⟨(R u115 Z962 115),(R (R Z1984 u47 47) u167 167),(R u127 Z3163 127),(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z227 65),(R u120 Z1226 120),Z2268,(R Z3917 u126 126)⟩,⟨Z497,(R (R Z1471 u31 31) u157 157),(R (R (R u115 Z2642 115) u119 119) u123 123),Z4034⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 Z1742 98),(R Z2959 u123 123),Z4138⟩,⟨Z1038,Z2016,(R u127 Z3255 127),Z1038⟩⟩,⟨⟨(R u15 Z305 15),Z1273,(R u45 Z2333 45),Z3941⟩,⟨Z546,Z1501,Z2712,Z4053⟩,⟨(R Z825 u79 79),(R u98 Z1840 98),(R Z3017 u126 126),(R Z825 u79 79)⟩,⟨Z1075,(R u120 Z2054 120),Z3488,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1155 u31 31) u151 151),(R u98 Z2158 98),Z3774⟩,⟨Z388,Z1351,Z2463,Z3985⟩,⟨(R u15 Z621 15),Z1606,(R u120 Z2782 120),(R Z4081 u107 107)⟩,⟨Z917,(R u98 Z1943 98),Z3124,Z917⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2229,Z3902⟩,⟨(R u65 Z441 65),Z1399,(R u34 (R u18 Z2557 18) 34),Z4019⟩,⟨Z704,(R u98 (R u65 Z1692 65) 98),Z2912,Z4111⟩,⟨(R u18 Z971 18),Z1991,(R Z3198 u190 190),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R Z2273 u107 107),Z3923⟩,⟨(R Z509 u66 66),Z1480,Z2647,Z4038⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u115 Z1778 115),(R Z2964 u123 123),Z4148⟩,⟨Z1053,Z2039,(R u63 Z3268 63),Z1053⟩⟩,⟨⟨(R u15 Z314 15),Z1282,Z2343,Z3945⟩,⟨(R (R Z564 u79 79) u107 107),Z1507,(R Z2724 u181 181),Z4058⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,(R u63 Z3030 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1108 82),Z2059,Z3498,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1167,Z2166,Z3823⟩,⟨Z401,(R (R Z1364 u31 31) u155 155),Z2470,Z3994⟩,⟨(R u45 (R u15 Z631 15) 45),Z1646,(R u63 Z2820 63),Z4090⟩,⟨Z948,(R u98 Z1950 98),(R u63 Z3128 63),Z948⟩⟩,⟨⟨Z184,(R u120 Z1215 120),Z2235,Z3906⟩,⟨(R u65 Z449 65),Z1404,(R u98 (R u82 Z2583 82) 98),(R Z4023 u107 107)⟩,⟨Z715,(R u98 Z1730 98),(R Z2934 u185 185),(R Z4116 u107 107)⟩,⟨(R u82 Z999 82),Z2002,(R Z3202 u190 190),(R u82 Z999 82)⟩⟩,⟨⟨Z275,Z1259,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3928⟩,⟨(R u15 Z517 15),Z1491,(R u120 (R u115 Z2680 115) 120),Z4043⟩,⟨Z817,(R u34 Z1815 34),Z2990,(R Z4152 u126 126)⟩,⟨Z1063,(R u120 Z2043 120),Z3317,Z1063⟩⟩,⟨⟨Z330,(R u18 Z1297 18),(R (R Z2376 u109 109) u126 126),Z3949⟩,⟨Z592,Z1515,Z2733,(R Z4064 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,Z3075,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1119 82),Z2100,Z3582,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1139,(R u34 Z2137 34),Z3637⟩,⟨Z345,(R u82 Z1323 82),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3956⟩,⟨(R Z612 u92 92),Z1532,(R Z2747 u119 119),Z4072⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z3111,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R Z2193 u47 47) u171 171),Z3868⟩,⟨(R u1 Z414 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2486 u128 128),Z4012⟩,⟨Z652,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u120 Z2901 120),Z4100⟩,⟨(R u115 Z953 115),(R (R Z1979 u47 47) u167 167),(R u63 Z3139 63),(R u115 Z953 115)⟩⟩,⟨⟨(R u1 Z212 1),(R u120 Z1223 120),Z2265,Z3913⟩,⟨Z488,Z1447,(R u115 Z2630 115),Z4031⟩,⟨Z721,(R u98 Z1737 98),Z2946,(R (R Z4123 u107 107) u126 126)⟩,⟨Z1023,(R Z2010 u119 119),(R u63 Z3238 63),Z1023⟩⟩,⟨⟨(R Z298 u66 66),Z1267,(R u45 Z2330 45),Z3937⟩,⟨(R u15 Z530 15),(R Z1497 u95 95),Z2700,Z4050⟩,⟨Z822,(R u98 Z1837 98),(R Z3012 u126 126),(R Z4166 u126 126)⟩,⟨Z1071,(R u120 Z2051 120),Z3412,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u31 31) u151 151),(R u98 Z2152 98),Z3661⟩,⟨Z380,Z1341,(R (R (R Z2459 u16 16) u47 47) u176 176),Z3982⟩,⟨(R Z616 u92 92),(R Z1548 u126 126),(R Z2752 u119 119),(R Z4078 u126 126)⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R (R Z3121 u92 92) u123 123),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1196,Z2224,Z3899⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),(R u115 Z2525 115),(R Z4016 u126 126)⟩,⟨Z698,(R u34 (R u1 Z1668 1) 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4105⟩,⟨(R u115 Z963 115),Z1985,(R u127 Z3165 127),(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z231 65),(R u120 Z1227 120),Z2269,Z3918⟩,⟨Z498,(R (R Z1473 u31 31) u157 157),(R (R u115 Z2643 115) u119 119),Z4035⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 (R Z1745 u66 66) 98),(R Z2960 u123 123),Z4139⟩,⟨Z1043,Z2020,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1043⟩⟩,⟨⟨(R u15 Z308 15),Z1274,(R u45 Z2337 45),Z3942⟩,⟨(R (R Z560 u79 79) u107 107),Z1502,Z2716,(R Z4054 u107 107)⟩,⟨(R Z827 u79 79),Z1850,(R u63 Z3019 63),(R Z827 u79 79)⟩,⟨(R u18 Z1094 18),Z2055,Z3489,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1156,(R u98 Z2160 98),Z3794⟩,⟨Z397,Z1355,Z2465,Z3986⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R (R Z1629 u16 16) u31 31) u160 160),(R u120 Z2783 120),(R Z4082 u107 107)⟩,⟨Z922,(R u98 Z1944 98),(R u63 Z3125 63),Z922⟩⟩,⟨⟨Z139,(R u120 Z1212 120),Z2230,Z3903⟩,⟨(R u65 Z443 65),Z1400,(R u34 (R u18 Z2560 18) 34),Z4020⟩,⟨Z706,(R u98 (R u65 Z1694 65) 98),Z2919,Z4112⟩,⟨(R u18 Z983 18),Z1993,(R Z3199 u190 190),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,(R u45 Z2281 45),Z3924⟩,⟨(R Z510 u66 66),Z1481,(R (R Z2670 u51 51) u56 56),(R Z4039 u107 107)⟩,⟨Z814,(R u115 Z1791 115),Z2965,Z4149⟩,⟨Z1057,(R u120 Z2040 120),(R u63 Z3270 63),Z1057⟩⟩,⟨⟨(R u15 Z317 15),Z1285,Z2345,Z3946⟩,⟨Z565,Z1509,(R Z2726 u181 181),Z4060⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,(R u63 Z3031 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1109 82),Z2064,Z3553,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1177 u95 95) u119 119),Z2180,Z3848⟩,⟨Z402,(R (R Z1366 u31 31) u155 155),Z2479,(R Z3995 u107 107)⟩,⟨(R u15 Z632 15),(R (R Z1653 u92 92) u95 95),(R u63 Z2821 63),Z4093⟩,⟨Z949,Z1955,(R u63 Z3135 63),Z949⟩⟩,⟨⟨Z185,Z1216,Z2240,(R Z3907 u107 107)⟩,⟨(R u65 Z450 65),Z1406,(R u98 (R u82 Z2586 82) 98),Z4025⟩,⟨Z716,(R u98 Z1731 98),(R Z2935 u185 185),(R Z4117 u107 107)⟩,⟨(R u82 Z1000 82),(R Z2005 u119 119),(R u63 Z3232 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z287,Z1260,(R (R (R u45 Z2299 45) u47 47) u173 173),(R Z3929 u107 107)⟩,⟨(R u15 Z518 15),Z1493,(R u115 Z2681 115),Z4045⟩,⟨Z818,(R u98 Z1826 98),Z2994,Z4159⟩,⟨Z1064,Z2044,Z3318,Z1064⟩⟩,⟨⟨Z332,(R u18 Z1303 18),(R (R Z2378 u109 109) u126 126),(R Z3950 u107 107)⟩,⟨Z593,Z1516,Z2734,Z4066⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u109 109),(R Z3092 u188 188),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),(R (R Z2112 u107 107) u109 109),Z3613,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1142,(R u98 Z2145 98),Z3639⟩,⟨(R Z347 u79 79),(R u82 Z1331 82),Z2435,Z3958⟩,⟨Z613,Z1534,(R Z2748 u119 119),Z4074⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1184,(R (R Z2195 u47 47) u171 171),Z3895⟩,⟨(R u1 Z420 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2487 u128 128),Z4013⟩,⟨(R (R Z666 u79 79) u109 109),Z1659,(R u120 Z2904 120),(R Z4101 u126 126)⟩,⟨Z960,(R (R Z1982 u47 47) u167 167),(R u63 (R u45 Z3140 45) 63),Z960⟩⟩,⟨⟨(R u65 Z225 65),(R u120 Z1224 120),Z2266,Z3915⟩,⟨Z491,(R (R Z1469 u31 31) u157 157),(R u115 Z2636 115),Z4032⟩,⟨Z722,(R u98 Z1739 98),Z2947,Z4134⟩,⟨Z1025,Z2011,(R u63 Z3241 63),Z1025⟩⟩,⟨⟨Z300,Z1268,(R u45 Z2331 45),Z3938⟩,⟨(R u15 Z531 15),(R Z1499 u95 95),Z2701,Z4051⟩,⟨Z823,(R u98 Z1838 98),(R Z3013 u126 126),(R Z4167 u126 126)⟩,⟨Z1072,Z2052,Z3417,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1153 u31 31) u151 151),(R u98 Z2154 98),Z3756⟩,⟨Z383,Z1349,(R (R (R Z2460 u16 16) u47 47) u176 176),Z3983⟩,⟨(R Z617 u92 92),(R Z1551 u126 126),Z2753,Z4079⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1199,Z2226,Z3900⟩,⟨(R u65 Z437 65),Z1395,Z2539,Z4017⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4107⟩,⟨Z964,Z1986,(R (R Z3175 u109 109) u126 126),Z964⟩⟩,⟨⟨(R u65 Z232 65),(R u120 Z1228 120),(R Z2270 u107 107),Z3921⟩,⟨Z501,Z1478,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4036⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1746,(R Z2961 u123 123),(R Z4140 u126 126)⟩,⟨Z1051,Z2026,(R u63 Z3265 63),Z1051⟩⟩,⟨⟨(R u15 Z309 15),Z1277,(R u45 Z2339 45),Z3943⟩,⟨(R (R Z561 u79 79) u107 107),Z1503,(R Z2721 u181 181),Z4056⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R u63 Z3024 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R u120 Z2056 120),Z3495,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1158,(R u98 Z2161 98),Z3813⟩,⟨Z398,Z1356,Z2466,Z3988⟩,⟨(R u45 Z628 45),(R (R (R Z1630 u16 16) u31 31) u160 160),(R u120 Z2795 120),Z4085⟩,⟨Z934,(R u98 Z1948 98),(R u63 Z3126 63),Z934⟩⟩,⟨⟨Z172,Z1213,Z2231,Z3904⟩,⟨(R u65 Z446 65),Z1401,(R u34 (R u18 Z2561 18) 34),Z4021⟩,⟨Z710,(R u98 (R u65 Z1695 65) 98),Z2922,(R Z4113 u126 126)⟩,⟨(R u18 Z985 18),Z1995,(R Z3200 u190 190),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1247,(R u45 Z2286 45),Z3925⟩,⟨Z512,Z1482,(R u120 (R u115 Z2678 115) 120),Z4041⟩,⟨Z815,(R Z1794 u107 107),Z2966,Z4150⟩,⟨Z1058,Z2041,(R u63 Z3271 63),Z1058⟩⟩,⟨⟨(R u15 Z320 15),Z1286,Z2368,Z3947⟩,⟨(R (R Z588 u16 16) u140 140),Z1510,Z2731,Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R u63 Z3037 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1113 82),(R u45 Z2070 45),Z3560,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),Z2186,Z3849⟩,⟨Z403,(R (R Z1367 u31 31) u155 155),(R Z2482 u128 128),(R Z3996 u107 107)⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u63 Z2826 63),Z4094⟩,⟨(R u115 Z950 115),Z1958,(R u63 (R u45 Z3136 45) 63),(R u115 Z950 115)⟩⟩,⟨⟨(R Z190 u66 66),(R u120 Z1217 120),Z2242,Z3909⟩,⟨(R u65 Z452 65),Z1407,(R u98 (R u82 Z2587 82) 98),Z4026⟩,⟨Z718,(R u98 Z1732 98),(R Z2938 u185 185),(R Z4119 u107 107)⟩,⟨(R u82 Z1008 82),(R Z2007 u119 119),(R u63 Z3233 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z288,Z1262,(R (R (R u45 Z2300 45) u47 47) u173 173),Z3931⟩,⟨(R u15 Z519 15),(R Z1494 u95 95),(R u115 Z2682 115),Z4047⟩,⟨Z819,(R u98 Z1827 98),Z2995,Z4160⟩,⟨Z1065,(R u120 Z2045 120),Z3325,Z1065⟩⟩,⟨⟨Z333,(R u18 Z1306 18),(R (R Z2379 u109 109) u126 126),Z3952⟩,⟨Z598,Z1527,Z2735,Z4067⟩,⟨(R u82 Z901 82),(R Z1903 u109 109),(R Z3093 u188 188),(R u82 Z901 82)⟩,⟨(R u82 Z1121 82),(R (R Z2116 u107 107) u109 109),Z3632,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1145,(R u98 Z2148 98),Z3641⟩,⟨(R Z348 u79 79),(R u82 Z1332 82),(R (R Z2456 u47 47) u176 176),Z3959⟩,⟨(R Z614 u92 92),Z1538,(R Z2749 u119 119),Z4076⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1187,(R (R Z2196 u47 47) u171 171),Z3896⟩,⟨(R u1 Z423 1),(R (R Z1391 u92 92) u123 123),Z2488,Z4014⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 (R u1 Z1663 1) 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z4102 u126 126)⟩,⟨(R u115 Z961 115),(R (R Z1983 u47 47) u167 167),(R u127 Z3161 127),(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1225,Z2267,Z3916⟩,⟨Z495,(R (R Z1470 u31 31) u157 157),(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z4033 u126 126)⟩,⟨Z723,(R u98 Z1740 98),Z2956,Z4136⟩,⟨Z1037,Z2013,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1037⟩⟩,⟨⟨(R u15 Z302 15),Z1271,(R u45 Z2332 45),(R Z3939 u126 126)⟩,⟨Z541,Z1500,Z2703,Z4052⟩,⟨(R Z824 u79 79),(R u98 Z1839 98),(R Z3016 u126 126),(R Z824 u79 79)⟩,⟨Z1074,(R u120 Z2053 120),Z3418,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1154 u31 31) u151 151),(R u98 Z2157 98),Z3773⟩,⟨Z387,Z1350,Z2462,Z3984⟩,⟨Z618,(R Z1552 u126 126),(R Z2776 u56 56),Z4080⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R (R Z3123 u92 92) u128 128),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1210,Z2228,Z3901⟩,⟨(R u65 Z440 65),Z1398,(R u34 (R u18 Z2551 18) 34),Z4018⟩,⟨Z701,(R u98 (R u65 Z1689 65) 98),(R (R u120 Z2911 120) u128 128),Z4109⟩,⟨Z970,Z1989,Z3197,Z970⟩⟩,⟨⟨(R u65 Z233 65),Z1229,(R Z2271 u107 107),Z3922⟩,⟨Z504,Z1479,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4037⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1769 u51 51),(R Z2962 u123 123),Z4144⟩,⟨Z1052,Z2029,(R u63 Z3267 63),Z1052⟩⟩,⟨⟨Z310,Z1280,Z2341,Z3944⟩,⟨(R (R Z563 u79 79) u107 107),Z1504,(R Z2722 u181 181),Z4057⟩,⟨(R u18 (R u1 Z838 1) 18),(R u45 Z1866 45),(R u63 Z3025 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1107 82),(R u120 Z2057 120),Z3496,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1161,(R u98 Z2163 98),Z3816⟩,⟨Z400,(R (R Z1363 u31 31) u155 155),Z2468,Z3992⟩,⟨(R u15 Z630 15),(R (R (R Z1631 u16 16) u31 31) u160 160),(R Z2804 u126 126),Z4086⟩,⟨(R Z940 u51 51),(R u98 Z1949 98),(R u63 (R u45 Z3127 45) 63),(R Z940 u51 51)⟩⟩,⟨⟨Z175,Z1214,Z2233,Z3905⟩,⟨(R u65 Z447 65),Z1403,(R u98 (R u82 Z2577 82) 98),Z4022⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),(R Z2933 u185 185),(R Z4115 u107 107)⟩,⟨(R u82 Z997 82),Z1999,(R Z3201 u190 190),(R u82 Z997 82)⟩⟩,⟨⟨Z244,Z1248,(R u45 Z2295 45),Z3927⟩,⟨(R u15 Z513 15),Z1490,(R u120 (R u115 Z2679 115) 120),Z4042⟩,⟨Z816,Z1799,Z2989,(R Z4151 u126 126)⟩,⟨Z1059,Z2042,(R u63 Z3274 63),Z1059⟩⟩,⟨⟨Z329,(R u18 Z1290 18),Z2370,Z3948⟩,⟨(R (R Z590 u16 16) u140 140),Z1513,Z2732,Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,Z3071,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u45 Z2076 45),Z3561,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1180 u95 95) u119 119),(R (R Z2191 u47 47) u171 171),Z3854⟩,⟨Z404,Z1381,(R Z2484 u128 128),Z4000⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u120 Z2897 120),Z4098⟩,⟨Z951,Z1961,(R u63 Z3137 63),Z951⟩⟩,⟨⟨(R Z191 u66 66),(R u120 Z1218 120),Z2261,Z3910⟩,⟨(R Z484 u2 2),Z1413,(R u115 Z2623 115),Z4027⟩,⟨Z719,(R u98 Z1735 98),Z2943,(R Z4121 u107 107)⟩,⟨(R u82 Z1009 82),(R Z2008 u119 119),(R u63 Z3234 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z293,Z1264,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3933⟩,⟨Z522,(R Z1495 u95 95),(R u120 Z2690 120),Z4048⟩,⟨Z820,(R u98 Z1828 98),Z3001,(R Z4161 u126 126)⟩,⟨Z1069,Z2046,Z3327,Z1069⟩⟩,⟨⟨Z336,(R u82 Z1319 82),(R (R Z2380 u109 109) u126 126),Z3953⟩,⟨Z604,Z1528,Z2736,(R Z4068 u107 107)⟩,⟨(R u82 Z902 82),(R Z1904 u109 109),(R Z3094 u188 188),(R u82 Z902 82)⟩,⟨Z1129,(R u34 Z2125 34),Z3633,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
