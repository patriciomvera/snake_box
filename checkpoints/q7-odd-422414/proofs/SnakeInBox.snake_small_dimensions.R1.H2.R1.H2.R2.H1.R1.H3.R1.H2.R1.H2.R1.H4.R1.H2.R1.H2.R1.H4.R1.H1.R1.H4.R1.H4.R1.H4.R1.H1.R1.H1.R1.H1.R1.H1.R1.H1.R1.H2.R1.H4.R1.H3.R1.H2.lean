import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (lf 56628540153895) (lf 120410282221707) (lf 15906726115)) (node (node (lf 112710479126669) (lf 12214255651) (lf 112710479126669) (lf 112710479126669)) (lf 166029410222094) (lf 133605361377491) (lf 136905641107641)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501828646) (lf 136904298930391) (lf 3309861)) (node (lf 981886983818403978) (lf 12684992669) (lf 15101296856) (lf 3408215))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (lf 6715398561535624495238) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 95667176464522) (lf 15436374118) (lf 95667176464522) (lf 95667176464522)) (lf 1974417) (lf 14832804051) (lf 7852630109)) (node (node (lf 963870386017198226) (lf 16241942642) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524279136297) (lf 1794139) (lf 3522863)) (node (lf 990878240020267148) (lf 1745091) (lf 893029) (lf 3440993))) (node (node (node (lf 13356032135) (lf 102264782405656) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 7583965257) (lf 1666395090623021106)) (node (node (lf 1812127763) (lf 11677769774) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 1540279456911474710) (lf 3227907)) (node (node (lf 119307280507017) (lf 128657491050586) (lf 119307280507017) (lf 119307280507017)) (lf 12416524441) (lf 6241869901) (lf 3440955)) (node (lf 6509830173) (lf 127008023060679) (lf 127008828350631) (lf 3309929))) (node (node (node (lf 2885902347) (lf 100066027552796) (lf 2885902347) (lf 2885902347)) (lf 8633859947400709554314) (lf 1080987069898653840) (lf 8121131061)) (node (node (lf 7748434236364146507923) (lf 128655075131446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93091568025198314593337364) (lf 66526963769431) (lf 3424537)) (node (node (lf 3959644179) (lf 16108003440) (lf 3959644179) (lf 3959644179)) (lf 846779546229620890) (lf 1008927827197329612) (lf 3162443)) (node (lf 1859747) (lf 13490512009) (lf 136905372803303) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 6241755211) (lf 1941613)) (node (node (lf 1140973575) (lf 1597475) (lf 1140973575) (lf 1140973575)) (lf 11745419407) (lf 8043744303020015894674) (lf 136905573990584)) (node (node (lf 5838659591) (lf 15033172035) (lf 5838659591) (lf 5838659591)) (lf 101717107957927) (lf 136903762043033) (lf 3309863)) (node (lf 51129505521691) (lf 1597507) (lf 1859683) (lf 3539287))) (node (node (node (lf 4764917767) (lf 9664503824) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 5436432455) (lf 1657395039200706664)) (node (node (lf 10035172900632860393480) (lf 16107462768) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 63225610018867) (lf 16443449557) (lf 1711438234930348092)) (node (node (lf 48929945346069) (lf 123159664394326) (lf 48929945346069) (lf 48929945346069)) (lf 11511025036863824265240) (lf 1558296054712647754) (lf 3424565)) (node (lf 990895282651824268) (lf 1745101) (lf 1941733) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 119856968712216) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 62127843418129) (lf 134706483716275)) (node (node (lf 5570256915) (lf 131953073193006) (lf 5570256915) (lf 5570256915)) (lf 6863008549520194945170) (lf 119311441748119) (lf 3350935)) (node (node (lf 972861642219094152) (lf 15033213024) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 6510321741) (lf 3244349)) (node (lf 18143888220177) (lf 1035937878814244998) (lf 1044962122311188646) (lf 3539307))) (node (node (node (lf 11476770955) (lf 117658213859356) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 63227757764691) (lf 136905641074869)) (node (node (lf 46731190542357) (lf 12482797626) (lf 46731190542357) (lf 46731190542357)) (lf 16443154611) (lf 66526963769429) (lf 3391773)) (node (node (lf 6107389979) (lf 16644874360) (lf 6107389979) (lf 6107389979)) (lf 33539064438813) (lf 1843297) (lf 3408207)) (node (lf 1417379) (lf 15638143177) (lf 136905372803241) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 5436448781) (lf 7315742765)) (node (node (lf 139279) (lf 14362632278) (lf 139279) (lf 139279)) (lf 1433745) (lf 5973385299) (lf 1990875)) (node (node (lf 118207768879251) (lf 1876163) (lf 118207768879251) (lf 118207768879251)) (lf 101167352135846) (lf 136904298930377) (lf 3244331)) (node (lf 103914386186389) (lf 811075) (lf 106994141370980030466244642) (lf 3440987))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (lf 1384615) (lf 183623811153990) (lf 16175145169)) (node (node (lf 9731940489) (lf 16644333688) (lf 9731940489) (lf 9731940489)) (lf 63225610002451) (lf 16443416725) (lf 1056881)) (node (node (lf 48929945346057) (lf 128657222615126) (lf 48929945346057) (lf 48929945346057)) (lf 136901614297269) (lf 14832853203) (lf 3473719)) (node (lf 1812127759) (lf 1630279) (lf 57731273482279) (lf 3359079))) (node (node (node (lf 110511187435657) (lf 126454038577176) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 132506252353741) (lf 16309182643)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 8929061901273685835922) (lf 972895731106496662) (lf 3547567)) (node (node (lf 972878684850651272) (lf 131956428636256) (lf 972878684850651272) (lf 972878684850651272)) (lf 32439015923739) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 1335331) (lf 7047028807) (lf 66528037642343) (lf 3285391))) (node (node (node (lf 13624369291) (lf 15369207836) (lf 13624369291) (lf 13624369291)) (lf 1548461) (lf 50033618214931) (lf 2039929)) (node (node (lf 954862087250813074) (lf 123157785346106) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058197) (lf 53332287234073) (lf 3408159)) (node (node (lf 102814874558603) (lf 136354877866086) (lf 102814874558603) (lf 102814874558603)) (lf 4094009373) (lf 53332287299617) (lf 3539279)) (node (lf 1876137) (lf 1663051) (lf 1925227) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 14832738507) (lf 110016382146554406048989228)) (node (node (lf 3154239495) (lf 15033720928) (lf 3154239495) (lf 3154239495)) (lf 1974445) (lf 6241853525) (lf 1794235)) (node (node (lf 118209782145171) (lf 15705071722) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 9150593986187843240136) (lf 3408175)) (node (lf 103914386137229) (lf 1859779) (lf 8929278099347788546210) (lf 3244381))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 1384585) (lf 1712209) (lf 64329148424243)) (node (node (lf 936828446616682632) (lf 13087653934) (lf 936828446616682632) (lf 936828446616682632)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 8657969249)) (node (node (lf 84122774184073) (lf 123159932829786) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 53332555817037) (lf 3211577)) (node (lf 157232310435854) (lf 5839052807) (lf 1612345848116068390) (lf 3506535))) (node (node (node (lf 1006739467) (lf 136349643374616) (lf 1006739467) (lf 1006739467)) (lf 102816082665643) (lf 132505178546321) (lf 66528306159669)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 1777753) (lf 3490065)) (node (node (lf 3959660571) (lf 15436914790) (lf 3959660571) (lf 3959660571)) (lf 1414162721943142426) (lf 121510733455517) (lf 3293509)) (node (lf 811043) (lf 99135754527527676485877768) (lf 66528037642313) (lf 3457393))) (node (node (node (lf 86321394720907) (lf 133051376877596) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 102158438002440724053245970) (lf 13872528070710125199416)) (node (node (lf 1677910023) (lf 128655343566906) (lf 1677910023) (lf 1677910023)) (lf 1499191) (lf 123709622509781) (lf 3522847)) (node (node (lf 120409073868939) (lf 133057014022256) (lf 120409073868939) (lf 120409073868939)) (lf 12685107357) (lf 12987084341976047943712) (lf 3293523)) (node (lf 1026919682631073954) (lf 6107521035) (lf 1630362445917470794) (lf 3375485))))) (node (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (lf 30239724199943) (lf 129206375243915) (lf 130307900334251)) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (lf 1360112928808026126) (lf 120410953375891) (lf 136904835801273)) (node (node (lf 3691175955) (lf 14362894422) (lf 3691175955) (lf 3691175955)) (lf 1396146674501828630) (lf 123709622509721) (lf 3326245)) (node (lf 981886983751221386) (lf 851282596235411612) (lf 15101296848) (lf 3424599))) (node (node (node (lf 2617368583) (lf 117657408552976) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 15906611405) (lf 1974385)) (node (node (lf 95667176464518) (lf 15704342563) (lf 95667176464518) (lf 95667176464518)) (lf 1080959579624636560) (lf 16443416787) (lf 7315628093)) (node (node (lf 963870386017198214) (lf 16643981379) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524279136281) (lf 51133398278171) (lf 3277107)) (node (lf 990895282651873428) (lf 1679561) (lf 958565) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 7584096337) (lf 16443662563)) (node (node (lf 3422740499) (lf 15369355310) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 1540279456911376406) (lf 3260675)) (node (node (lf 119309428007063) (lf 131956025983066) (lf 119309428007063) (lf 119309428007063)) (lf 16711622825) (lf 51133398229021) (lf 3473723)) (node (lf 2214797329) (lf 118210990497927) (lf 127558852821190) (lf 3359083))) (node (node (node (lf 5033385995) (lf 102265050841116) (lf 5033385995) (lf 5033385995)) (lf 8633913990596238000266) (lf 1080987069898621072) (lf 112434528969722038816768052)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 12416622771) (lf 53332287348761) (lf 3244315)) (node (node (lf 6107127827) (lf 16241279077) (lf 6107127827) (lf 6107127827)) (lf 1548349) (lf 1008927827197329564) (lf 3244363)) (node (lf 368681) (lf 14564335817) (lf 132506789404873) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 7315497035) (lf 7584194667)) (node (node (lf 25839664226311) (lf 1335363) (lf 25839664226311) (lf 25839664226311)) (lf 96218677297294) (lf 8929188018558074372242) (lf 136904768684216)) (node (node (lf 5838921751) (lf 15033983072) (lf 5838921751) (lf 5838921751)) (lf 101717107859607) (lf 136904298930389) (lf 3326247)) (node (lf 51131384569883) (lf 581699) (lf 63229100089443) (lf 3211609))) (node (node (node (lf 4765048839) (lf 15369109520) (lf 4765048839) (lf 4765048839)) (lf 2751782921) (lf 5436432399) (lf 1657395039200706640)) (node (node (lf 10035389081661512728584) (lf 16241279011) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 63225878454323) (lf 14564368533) (lf 1711438234393477180)) (node (node (lf 31338296188951) (lf 14362124374) (lf 31338296188951) (lf 31338296188951)) (lf 11511308765289616048152) (lf 1558296054712647706) (lf 3359031)) (node (lf 2214813719) (lf 1876173) (lf 2007269) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 123155503644696) (lf 92919001325703) (lf 92919001325703)) (lf 32438747488267) (lf 62128917192777) (lf 134706483585203)) (node (node (lf 5570453523) (lf 133052584837166) (lf 5570453523) (lf 5570453523)) (lf 8929061901273753084066) (lf 119311441649815) (lf 3449251)) (node (node (lf 972878684850667668) (lf 15369764960) (lf 972878684850667668) (lf 972878684850667668)) (lf 33539064487979) (lf 6510321693) (lf 3326269)) (node (lf 53328528777241) (lf 1646665) (lf 127558852591782) (lf 3244397))) (node (node (node (lf 13624254603) (lf 119857237147676) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 47834460741651) (lf 1117027414004498644)) (node (node (lf 86321931657363) (lf 13087752250) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 53332287332377) (lf 3490077)) (node (node (lf 85232590957988797898440714) (lf 128658296356966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4094124077) (lf 53332555800657) (lf 3440975)) (node (lf 1482915) (lf 14564270217) (lf 8855486620552901755048) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 83572547584016) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 7315628109) (lf 7584194637)) (node (node (lf 3154255887) (lf 14630469667) (lf 3154255887) (lf 3154255887)) (lf 1974447) (lf 6241820755) (lf 1990843)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 101167352135830) (lf 123709622395033) (lf 3309867)) (node (lf 121506572230805) (lf 1630403) (lf 133606435250403) (lf 3473755))) (node (node (node (lf 11208302727) (lf 133050571571216) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 183623811153934) (lf 132506990739664)) (node (node (lf 114908697043081) (lf 100067235512366) (lf 114908697043081) (lf 114908697043081)) (lf 63225878437907) (lf 9003002018649834406036) (lf 1056865)) (node (node (lf 31337759285257) (lf 131955757547606) (lf 31337759285257) (lf 31337759285257)) (lf 12416639145) (lf 990912328639266970) (lf 3506487)) (node (lf 1288047087359016974) (lf 5839069255) (lf 57731273252903) (lf 3408231))) (node (node (node (lf 900812294115631238) (lf 128653061865496) (lf 900812294115631238) (lf 900812294115631238)) (lf 90067113590792198824411146) (lf 123709085556881) (lf 1099011914909499570)) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 118761685926038) (lf 3383707)) (node (node (lf 1269787) (lf 133055940280416) (lf 1269787) (lf 1269787)) (lf 1414163272303001642) (lf 123709890978005) (lf 3195205)) (node (lf 319523) (lf 5973352521) (lf 62129454243913) (lf 3375473))) (node (node (node (lf 7453250302387237781643) (lf 126454307012636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417357) (lf 63227757748243) (lf 66528306077785)) (node (node (lf 954862087519248530) (lf 12483076154) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443220149) (lf 66526963769369) (lf 3440927)) (node (node (lf 120407060603019) (lf 131957099724906) (lf 120407060603019) (lf 120407060603019)) (lf 11658617006051033448476) (lf 12987084341976316444752) (lf 3162451)) (node (lf 1482925) (lf 6107537483) (lf 59930565173323) (lf 3449251)))) (node (node (node (node (lf 873787397950750854) (lf 95667175669776) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875364007) (lf 15906480331) (lf 132507057873101)) (node (node (lf 122887) (lf 1876003) (lf 122887) (lf 122887)) (lf 16174653585) (lf 7852433429) (lf 133056612221114)) (node (node (lf 118209782145159) (lf 16107044931) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 8265118743802991411352) (lf 3440943)) (node (lf 121506572181645) (lf 11953940565911115726914) (lf 1876069) (lf 3318163))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (lf 1908905) (lf 6510223437) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 117659421818926) (lf 1204243) (lf 1204243)) (lf 102816619602099) (lf 48934106488855) (lf 3162371)) (node (node (lf 101715094462613) (lf 14630559834) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 6510321755) (lf 3277113)) (node (lf 157231907782670) (lf 6912794631) (lf 1612345298024710182) (lf 3539303))) (node (node (node (lf 1812062219) (lf 10469269532) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 132506252353681) (lf 7852679253)) (node (node (lf 12013756563) (lf 12214640694) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 53332287348821) (lf 3522833)) (node (node (lf 6107144219) (lf 15704342629) (lf 6107144219) (lf 6107144219)) (lf 12685107379) (lf 121510733389981) (lf 3342661)) (node (lf 1368227) (lf 14027399367) (lf 66528037642281) (lf 3482023))) (node (node (node (lf 95118293049483) (lf 136349911810076) (lf 95118293049483) (lf 95118293049483)) (lf 25841409253391) (lf 102158438020455122562727954) (lf 13872528070710125068344)) (node (node (lf 3691192343) (lf 131953878499386) (lf 3691192343) (lf 3691192343)) (lf 31339772796951) (lf 136903762043093) (lf 3178789)) (node (node (lf 837755303000948874) (lf 136355548954736) (lf 837755303000948874) (lf 837755303000948874)) (lf 103916399665309) (lf 106390194929469984315408416) (lf 3342675)) (node (lf 1368103) (lf 7181262859) (lf 1630362445917470762) (lf 3391869))))) (node (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (lf 56628540203047) (lf 1679437) (lf 15772442795)) (node (node (lf 918828891648401546) (lf 12482723875) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745452199) (lf 133605092909203) (lf 136905574121688)) (node (node (lf 5838659603) (lf 14630469699) (lf 5838659603) (lf 5838659603)) (lf 1396146674501730326) (lf 136903762043081) (lf 3211559)) (node (lf 1286173) (lf 1548473) (lf 15101264080) (lf 3473751))) (node (node (node (lf 4764852231) (lf 119856431841296) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 14832738445) (lf 62129722695761)) (node (node (lf 95667109314694) (lf 15704809578) (lf 95667109314694) (lf 95667109314694)) (lf 1466419) (lf 14295916693) (lf 1711438234930479196)) (node (node (lf 963870385950048390) (lf 16644595832) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279119897) (lf 51133398212635) (lf 3309875)) (node (lf 990895282651873420) (lf 1745097) (lf 1876195) (lf 3490145))) (node (node (node (lf 13745036271623) (lf 13087473688) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 6510223377) (lf 16443662547)) (node (node (lf 5570224147) (lf 126455514972206) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 119309428007061) (lf 133055537627226) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 6241869853) (lf 3506491)) (node (lf 6509830169) (lf 127008023044231) (lf 127558852821158) (lf 3391851))) (node (node (node (lf 5033517067) (lf 10469531676) (lf 5033517067) (lf 5033517067)) (lf 1417261) (lf 1728595) (lf 136905641320661)) (node (node (lf 15944596496403) (lf 133053121708086) (lf 15944596496403) (lf 15944596496403)) (lf 12685058227) (lf 66526426882121) (lf 3326235)) (node (node (lf 3959644171) (lf 16242221170) (lf 3959644171) (lf 3959644171)) (lf 33539064504349) (lf 1008927827197264028) (lf 3342667)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 136904835915945) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 6241787981) (lf 62129722712109)) (node (node (lf 1140973575) (lf 1597603) (lf 1140973575) (lf 1140973575)) (lf 1433773) (lf 8929206032956583854226) (lf 1121530463204868280)) (node (node (lf 84023517546404981246148614) (lf 1876035) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 100617327796375) (lf 123709622493337) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 614467) (lf 106993846205060452603936802) (lf 3359067))) (node (node (node (lf 79187223900077411688054791) (lf 126453501706256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7046766631) (lf 5436399631) (lf 1657395039200673872)) (node (node (lf 9731956877) (lf 16241680498) (lf 9731956877) (lf 9731956877)) (lf 32439284424723) (lf 16443482325) (lf 3129472)) (node (node (lf 48930482233367) (lf 15369683030) (lf 48930482233367) (lf 48930482233367)) (lf 12416639157) (lf 1558296054712582170) (lf 3408183)) (node (lf 2214813711) (lf 1876181) (lf 1892455) (lf 3309923))) (node (node (node (lf 110511187370119) (lf 10201374744) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 62127843385361) (lf 16309313747)) (node (node (lf 10134659219) (lf 136351119769646) (lf 10134659219) (lf 10134659219)) (lf 8929043885775664726162) (lf 118211661586583) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 126458870415456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 6241820701) (lf 3350935)) (node (lf 53328528777233) (lf 5436416071) (lf 127008761233574) (lf 3260781))) (node (node (node (lf 10403045515) (lf 123155772080156) (lf 10403045515) (lf 10403045515)) (lf 1417387) (lf 63228026200147) (lf 1103514964915290292)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 66526426865689) (lf 3522845)) (node (node (lf 102814874558611) (lf 131956831289446) (lf 102814874558611) (lf 102814874558611)) (lf 4094124061) (lf 53332555800609) (lf 3457359)) (node (lf 1417385) (lf 15638012041) (lf 9150634525732254580904) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 85771570872336) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 7315496973) (lf 7584194605)) (node (node (lf 3154239499) (lf 14631067738) (lf 3154239499) (lf 3154239499)) (lf 16174669969) (lf 7852433491) (lf 1925339)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 101167352037526) (lf 136904298930329) (lf 3326251)) (node (lf 121506572230797) (lf 1663171) (lf 8634112179769926238370) (lf 3490139))) (node (node (node (lf 13355786375) (lf 136349106503696) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 183623811121166) (lf 1990771)) (node (node (lf 14026940557) (lf 102266258800686) (lf 14026940557) (lf 14026940557)) (lf 92484965266054652776169490) (lf 1761367) (lf 8658034801)) (node (node (lf 84628054252200188107210772) (lf 133055269191766) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639129) (lf 1810525) (lf 3522871)) (node (lf 157232310468630) (lf 6912811079) (lf 1612345848116297798) (lf 3424615))) (node (node (node (lf 900812294652502150) (lf 131951596797976) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884478223274941366282) (lf 132506252353737) (lf 2007157)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 3825639475) (lf 118761685827734) (lf 3522823)) (node (node (lf 1946378259) (lf 136354475212896) (lf 1946378259) (lf 1946378259)) (lf 1414163272303001626) (lf 123709890977997) (lf 3227973)) (node (lf 352291) (lf 7047094345) (lf 66527500755017) (lf 3408241))) (node (node (node (lf 15944059559947) (lf 128653330300956) (lf 15944059559947) (lf 15944059559947)) (lf 1941677) (lf 63228026183699) (lf 66528306077753)) (node (node (lf 1237015) (lf 15369453626) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 66526426767385) (lf 3473695)) (node (node (lf 120409073885339) (lf 133056611369066) (lf 120409073885339) (lf 120409073885339)) (lf 12685107381) (lf 12987084341976316444704) (lf 3195219)) (node (lf 1876141) (lf 7181279307) (lf 59930565173291) (lf 3187075)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 13758980237) (lf 132507057873069)) (node (node (lf 385039) (lf 1335397) (lf 385039) (lf 385039)) (lf 1384593) (lf 102762974726248130400632852) (lf 8658002029)) (node (node (lf 819738705199775878) (lf 16107724912) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136309) (lf 9150562459341049888920) (lf 3457327)) (node (lf 121508719730837) (lf 1646787) (lf 827491) (lf 3375457))) (node (node (node (lf 11208417415) (lf 95667712540696) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 7583965261) (lf 1666395641519816754)) (node (node (lf 1543675923) (lf 119858445107246) (lf 1543675923) (lf 1543675923)) (lf 100617462112403) (lf 47834326425623) (lf 3187075)) (node (node (lf 119307280507029) (lf 15369715802) (lf 119307280507029) (lf 119307280507029)) (lf 16711622837) (lf 53332555816989) (lf 3359035)) (node (lf 2214830105) (lf 56630687883271) (lf 128108608643239) (lf 3178857))) (node (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 1008921229187940496) (lf 7852679221)) (node (node (lf 14161240211) (lf 15369420854) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 66526426882133) (lf 3211543)) (node (node (lf 50029725442067) (lf 15705350250) (lf 50029725442067) (lf 50029725442067)) (lf 12685107371) (lf 123709890928797) (lf 3211591)) (node (lf 1400995) (lf 14564270279) (lf 108807456308923179341512744) (lf 3506545))) (node (node (node (lf 112710479093899) (lf 11677319203) (lf 112710479093899) (lf 112710479093899)) (lf 166029410254886) (lf 120410953392339) (lf 13872528070709319761976)) (node (node (lf 5838675991) (lf 133053390143546) (lf 5838675991) (lf 5838675991)) (lf 31339772698647) (lf 119311441764505) (lf 3195173)) (node (node (lf 981870491076804746) (lf 136355683172466) (lf 981870491076804746) (lf 981870491076804746)) (lf 103916399599773) (lf 123709890961617) (lf 3375445)) (node (lf 30239724216359) (lf 58829979607051) (lf 1630362445917274154) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3383707) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 1171471) (lf 12483584058) (lf 1171471) (lf 1171471)) (lf 11745452175) (lf 8929206034056162730178) (lf 136905574121656)) (node (node (lf 3691175943) (lf 14631329882) (lf 3691175943) (lf 3691175943)) (lf 1396146124410372118) (lf 119311441666201) (lf 3260711)) (node (lf 33537319477275) (lf 1540280) (lf 123709823844560) (lf 3490135))) (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 8707854109071898132620) (lf 13577380161132188991568)) (node (node (lf 1187857) (lf 16107044899) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 14832836821) (lf 1711438234930479164)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 50033349713947) (lf 3326259)) (node (lf 8117414155484147122316) (lf 1876169) (lf 1908965) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 58827026571307) (lf 7583965201) (lf 16443662515)) (node (node (lf 3422773267) (lf 128654538260526) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 119311441748167) (lf 3326211)) (node (node (lf 828746454143238280) (lf 136354072559706) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150418326558640242840) (lf 6510321749) (lf 3522875)) (node (lf 6509830161) (lf 963880284776317062) (lf 1044962122311188646) (lf 3457387))) (node (node (node (lf 10403029131) (lf 13087506460) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 50033618231379) (lf 136905641320629)) (node (node (lf 29139004497941) (lf 136351656640566) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 66526426882073) (lf 3375389)) (node (node (lf 6107127819) (lf 16643981413) (lf 6107127819) (lf 6107127819)) (lf 4094124085) (lf 995415378645057692) (lf 3359055)) (node (lf 1384611) (lf 14027399305) (lf 136905372803273) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 88859811120682653817520134) (lf 7315529805) (lf 7315742797)) (node (node (lf 3154255887) (lf 14362001443) (lf 3154255887) (lf 3154255887)) (lf 1433769) (lf 1744981) (lf 1990891)) (node (node (lf 100615582834835) (lf 1597541) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 136903762026649) (lf 3195179)) (node (lf 85837127663781805736280076) (lf 680003) (lf 106994141352965631956762658) (lf 3391835))) (node (node (node (lf 9597689991) (lf 128652524994576) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 5033746447) (lf 16175177961)) (node (node (lf 9731956873) (lf 16643981347) (lf 9731956873) (lf 9731956873)) (lf 63225878470707) (lf 14832803989) (lf 1056889)) (node (node (lf 31337759301641) (lf 126458199326806) (lf 31337759301641) (lf 31337759301641)) (lf 101717107974297) (lf 1558295504352788506) (lf 3424567)) (node (lf 2214780943) (lf 1026937276964864194) (lf 57731273482311) (lf 3342691))) (node (node (node (lf 92919001391241) (lf 15369175064) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 62128917192721) (lf 16309313715)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 8929061900174174208146) (lf 118761685926086) (lf 3514795)) (node (node (lf 972878684850667656) (lf 128657893703776) (lf 972878684850667656) (lf 972878684850667656)) (lf 33539064422427) (lf 6241755165) (lf 3547567)) (node (lf 53328528744465) (lf 5973286983) (lf 1908841) (lf 3309933))) (node (node (node (lf 11476885643) (lf 10469810204) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 63228026216531) (lf 1117027413064843444)) (node (node (lf 117108525703317) (lf 119859250413626) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 66526963769417) (lf 3359007)) (node (node (lf 120407060603027) (lf 133056342933606) (lf 120407060603027) (lf 120407060603027)) (lf 4094074909) (lf 53332555735073) (lf 3490127)) (node (lf 1482921) (lf 8560262142083443769480) (lf 9150666052578913616040) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 9663963152) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 14027432139) (lf 7315497005)) (node (node (lf 122891) (lf 15033172003) (lf 122891) (lf 122891)) (lf 1417361) (lf 5704933397) (lf 1925307)) (node (node (lf 118209782161559) (lf 15704342595) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 136903761928345) (lf 3359023)) (node (lf 121508719730843) (lf 1728707) (lf 8929260084949279064226) (lf 3539291))) (node (node (node (lf 10134610055) (lf 85772107743256) (lf 10134610055) (lf 10134610055)) (lf 1515689) (lf 183623408467982) (lf 64329148555347)) (node (node (lf 14026940553) (lf 11677491246) (lf 14026940553) (lf 14026940553)) (lf 92487031301390908245950482) (lf 48934106587207) (lf 8658034785)) (node (node (lf 84628054252200188107210760) (lf 136353804124246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16711622839) (lf 53332555817045) (lf 3178809)) (node (lf 157232310468622) (lf 6912925767) (lf 1612345848116297766) (lf 3457383))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 123709085524113) (lf 8121131123)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (lf 4094074931) (lf 118211594469526) (lf 3375377)) (node (node (lf 1946378251) (lf 15435874405) (lf 1946378251) (lf 1946378251)) (lf 1414163272302936090) (lf 123709890977949) (lf 3260741)) (node (lf 417827) (lf 7047159881) (lf 66527500754985) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 131951865233436) (lf 24740957921293) (lf 24740957921293)) (lf 12684992653) (lf 102157552558725185994768402) (lf 13872528070710125199448)) (node (node (lf 1677910035) (lf 126456320278586) (lf 1677910035) (lf 1677910035)) (lf 9002857885867424759956) (lf 103972048106303450790821912) (lf 3490079)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 12685107373) (lf 12987084341976316379168) (lf 3277139)) (node (lf 1876149) (lf 7181393995) (lf 59930564976683) (lf 3219847)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 127005875298439) (lf 14832771277) (lf 1080994218402152620)) (node (node (lf 79174434898054) (lf 15435874339) (lf 79174434898054) (lf 79174434898054)) (lf 1974441) (lf 14564368595) (lf 8658001981)) (node (node (lf 963853893275631750) (lf 16241279043) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772715033) (lf 9150593986187708924056) (lf 3506479)) (node (lf 846763051944411276) (lf 1679555) (lf 860261) (lf 3408225))) (node (node (node (lf 13355901063) (lf 100065759117336) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 6510223433) (lf 1666395641519685682)) (node (node (lf 3422724115) (lf 123156980039726) (lf 3422724115) (lf 3422724115)) (lf 133602945179827) (lf 1540279456911474758) (lf 3195139)) (node (node (lf 101715094462601) (lf 126458467762266) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 6241869909) (lf 3391803)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 128108608413863) (lf 3211625))) (node (node (node (lf 5033287691) (lf 95667980976156) (lf 5033287691) (lf 5033287691)) (lf 8633913991695816810658) (lf 1080978823225868432) (lf 8121131093)) (node (node (lf 14161436819) (lf 126456051843126) (lf 14161436819) (lf 14161436819)) (lf 7852171285) (lf 53332287348809) (lf 3375385)) (node (node (lf 50031738724379) (lf 16107044965) (lf 50031738724379) (lf 50031738724379)) (lf 12550758555) (lf 123709890863261) (lf 3424585)) (node (lf 1466531) (lf 15638012103) (lf 108807751488355205353373736) (lf 3539313))) (node (node (node (lf 95118293082253) (lf 11678277678) (lf 95118293082253) (lf 95118293082253)) (lf 166029410254862) (lf 133605092925651) (lf 136905641238745)) (node (node (lf 30238247673863) (lf 136351925076026) (lf 30238247673863) (lf 30238247673863)) (lf 30239992635415) (lf 123709622509769) (lf 3227941)) (node (lf 981886983818403986) (lf 12685058205) (lf 123709823844560) (lf 3359063)) (node (lf 56628003282983) (lf 99740291233316286277107722) (lf 1630361895557480490) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16d24bfc481099d 0x16da4c0c38b0722 0xeba4c1c1d303b2 0x201c3d8498587c6) (w 0x1bbe40386ee8f63 0x1ed44c3c7f30e35 0x25342e889549313 0x254427988549317)) (q (w 0x5a40da498d92f6 0x26463f987f0931f 0x264e3f887f30fad 0x170a4cac16911e1) (w 0x141c1d749978b26 0x1c5e40387169333 0x15e43f887f30f41 0x1fc62e886768f43))) (q (q (w 0x266e49f816911ed 0x6e44cec6ef0f39 0x1b4c40286ac933f 0x268640387ec8da7) (w 0x1e744d1c8071009 0x269e2bc89a58d5a 0x1e7439ec8070e79 0x25b4227882c9353)) (q (w 0x1ede36687b69357 0x268c3f649ad8b76 0x1caa4d7c6ad1347 0x8d42f749a19342) (w 0x26ce20b89849363 0x20144dac8070fa5 0x1be24dbc6ad0c5a 0x1e9c36c46f98da2)))) (q (q (q (w 0x26e6102827c8db3 0x1ab238bc7170fa5 0x1bdc36789bb901e 0x1ab43688810937b) (w 0x1c743ed86f4937f 0x270e07a83129383 0x271622781cf0af1 0x9fa4e3c169036d)) (q (w 0xd9c35349c9849a 0x18a24e5c6af0cc2 0xf8c26a49cd8bb6 0xf0411149cf87b6) (w 0x264c31449d18082 0x1abc30585d10cfa 0x27564e081b693a7 0x275e0e280fb0371))) (q (q (w 0x1d524ecc2e30591 0x15441cd87990fd6 0x1e66284868a8aa3 0x1e7a4edc51502a1) (w 0x6a3cfc7fb0ffa 0x1e924eec9031122 0x1f6c3b649df8f4e 0x1ab421a880d13c3)) (q (w 0x27961a8830693c7 0x25a41a285150d19 0x1612346c5a70b56 0x1e9c3b749e788aa) (w 0x1cba4f4c71f0edf 0x26742bb46cb8d96 0x5bc0b9801a93d7 0x1e36403878c93db))))) (q (q (q (q (w 0x1b3c3a249ef8f3a 0x27ce3fe873e93e3 0x27c43ca49f58de2 0x221c4f688ee93e3) (w 0x225400d49ed91d6 0x5b40b88895920e 0x1fe24f6c9ed02ea 0x242c00d49f78f1a)) (q (w 0x221c00d48999132 0x9c41c1488791d6 0x1d6a4fdc38713f3 0x1c0c1cd89fd8d92) (w 0x202e40586ac93ff 0x26624dfc9bf0e69 0x1b3438e44fd89fa 0x604008817e9333))) (q (q (w 0x5400c817a82ff 0x606403872a82f7 0xc14395c6cf0e65 0x1fcc3c14a018dee) (w 0x280e26186f30f07 0x1bca502c8070efd 0x1b443ef4a078d96 0x220c00d4a098c5a)) (q (w 0x1f6c406488391a6 0xa04505c6ad0e3a 0x283e3688720941b 0x284e3c48a118502) (w 0xc5a50ac7830ed5 0x13844734a178436 0x1e7250cc8d911aa 0x1ff43fd4a05940a)))) (q (q (q (w 0x287636786f69437 0x7e250fc5090d11 0x8ec3434a21846a 0x1ce43fb86fc9447) (w 0xa3c0fc4a2583ca 0x24b444888bb06ea 0x7e2513c27111da 0x280c0d94a29851a)) (q (w 0xa04367871e8367 0x22440fc46cf8dee 0x1d441cd4891925a 0x79436487029457) (w 0x1c0e3bf84c28d93 0x28823bfc28f1451 0x1a2434585ab0cce 0x77c18b4a2183b6))) (q (q (w 0xe5c26b4a2983b6 0x27cc3964a2d8726 0x28be183872d86aa 0x1e74518c8070ecd) (w 0x1e3a51ac4351467 0x28e63c08a378ffa 0xd144ed4a3b8a56 0x10d44f086f493b7)) (q (w 0x1acc3578954947b 0x29063db8784947f 0x7e2397c9870e5d 0x1a2434582f30476) (w 0x1ac442a498784e2 0x76c0ef83109487 0x14543468987148b 0x1a3619a83870ce2)))))) (q (q (q (q (q (w 0xbc4257819d01e5 0x1b3437a81b8948f 0xb94188471d8e3a 0x280e50181b89493) (w 0x1ca066c0cd148d 0x292e20c855502fe 0x291410d8a490efd 0x25bc237893e8eff)) (q (w 0xe4c1cc85cc948b 0x29362e885b89493 0x293e43f88b90035 0x28a65168a290035) (w 0x24e2528c2e701e5 0xa02529c86d02b6 0x76c111471d8e3a 0x23dc0ac88728447))) (q (q (w 0x203e3d3880e94ab 0x26f40dc46f78dee 0x169c2d5868694af 0x1b3636687d894b3) (w 0x296e45d84e11199 0x297643685451271 0xd5a3e1c8070f85 0xd1a52fc36d049a)) (q (w 0x1f92530c1ed03e6 0x201c3f047e58fe6 0xe4c1cb84d08fc3 0x235c102893e94c7) (w 0x299e2d4862094cb 0x1aea534c72f0505 0x1c37d8a6b8fea 0x91c1278a6d83ca)))) (q (q (q (w 0x29c62e7867894df 0x1f8a539c4f30cf5 0x1ff43d94a758ffa 0xfac02947b38fc6) (w 0x1af435d800694ef 0x1af650d87d48d77 0x19f253cc6570c7d 0x98a53dc3051342)) (q (w 0x1ff438c426384da 0x23fc12688cc94fb 0x1b46368874694ff 0x16ea3a3c32314e5) (w 0x16942cb4a73840a 0x1cf43fc459783c2 0x2a0e2a586a49503 0x18b23b3c9b50ecd))) (q (q (w 0xabc32049b5889e 0x13f408884d0950b 0x29f43f14a878032 0x1f1e3ed87c68fc7) (w 0x17f2544c2af06a9 0x1ff43e24a8b849a 0x2a3e3688352951b 0x1f1238bc71704fd)) (q (w 0x182431947c594fa 0x1dce3fa877294fb 0x1fd43b04a918ea2 0x2a4e30586aa8ec3) (w 0x1ed254ac60b0c55 0x15541d747b58fe6 0xf402084d6952f 0x2a6e25383ae9533))))) (q (q (q (q (w 0x17b6319823b0bd9 0x2a7627c84ff075d 0xeba397c72f04f9 0x12841d74a9f8a22) (w 0x1a2c177866c9543 0x154c54b4aa38d0a 0x2a9e273867a954b 0x17aa554c5cf0d15)) (q (w 0x2aae3428689047e 0x17f2556c23b0d15 0x16c43144aaf8f8e 0x2ace4cc827e9563) (w 0x28243904ab58e86 0xc4c11982228e43 0x20ec00d4a09862e 0x29ac3a8483b908a))) (q (q (w 0x1143a8c39b000e 0x4dc07480e5008e 0xe1a074c1c9026a 0x2764164813585ca) (w 0xa9c1568a6c826f 0x1ec1c0819e94d7 0x2ae62508580956f 0x79c00d4abb89a6)) (q (w 0xe1c11b834683cf 0x2afe22a83ae957b 0x2b0634285ab1545 0x2b0e2c2841f0b01) (w 0x2b161d183a90a3a 0xc64563c5cf0d0d 0xe1a564c3050b6e 0x27fc0f24acb8666)))) (q (q (q (w 0x2b36138838693ff 0x2b3e2c183e30b01 0xf1a2cac5a50b29 0xea42b24ad187ba) (w 0x113c2bc45638ac6 0x2b4e3d387dc8acb 0x2b56342823f0d11 0x2b5e459808f1039)) (q (w 0x6d24cec99d0ae9 0xaf41894ad981fa 0x2b763fe86f095b7 0x19ea56fc4530b05) (w 0x195c4d1c6ad1346 0x2b8e4d2857495c3 0x14a4572ca371011 0x1acc29d8ae78d5a))) (q (q (w 0xfcc1fc875095d3 0x2b644fa835695d7 0x14042694aed82b2 0xc0c50381b895df) (w 0x1886211862095e3 0x2bce2ff83510c81 0x110c2198a330ae5 0x2bde30585f895eb)) (q (w 0x28162618a050af1 0x263c3c7cadd0f1d 0x1d4256ec1690a5a 0x1ab257cc47108ce) (w 0x2bee3ed880d901a 0x2bf6289850d075d 0x2afa54fc50b153d 0x56c2964abf88a2))))))) (q (q (q (q (q (q (w 0x9d43104aff87ee 0x5640da4b018c66 0x13cc3d0867c9607 0x6fc41b47a18ba2) (w 0x14ec2964b059026 0x14ac4f78574960f 0x1ab437b81b693df 0x1f9a584c09d0def)) (q (w 0x2c2e3ca863b0f4e 0x1e92586c23d00a5 0x112c31347a595a6 0x110c2bb444b8ba6) (w 0x26fe4df830295a7 0xc0c395c72b0f0d 0x2c4657d876c961f 0x26f40da4b13886e))) (q (q (w 0xc0a58bc15b162b 0x24452b4a07940e 0x2c6e22186269633 0x15d258ec43f0af1) (w 0x8c41114b1f89e6 0x2c8e40486ac9643 0x2c9e3fd8b258ffa 0x71441e4b298d4e)) (q (w 0x1ab440787869657 0x2b8a596c4c3101f 0x201c3814b2f8a96 0x85419c83148e07) (w 0x2cc629d8ae28673 0x2022599c379070d 0x1a923fdc7fb0ffa 0x1d6c1cd4809964e)))) (q (q (q (w 0x2cd602481468eb7 0x171259bc10b1659 0x1e9c3c34b398082 0x1ab43fd86aa8f0f) (w 0x2cee21c84308ff7 0x1ab41ac86d11021 0x2cfe1e484ce967b 0x26fa39ac74f0e69)) (q (w 0x217a5a0c1010646 0xdb43fd4b4386da 0x133c01f84d2968b 0x2d261b68354968f) (w 0x2d2e31387a50ae5 0x2cfa5a6c735060d 0x2bec3ec4b3f968e 0x2aaa57dc6270fb3))) (q (q (w 0x14042bf4b4f8a02 0x2d4e4d787f096a3 0xc44189803d0445 0x2d5e1db84be96ab) (w 0x19f25acc10b0369 0x17442da4b5b935e 0x2d7e150881a96bb 0xccc1884b61838e)) (q (w 0x1714119868a96c7 0x85c2e24b658bca 0x1d541cd4b678bca 0x189c35e86a48eab) (w 0x171402083c696d3 0x2db62e78b6b8b86 0x26c62e189b10b99 0xd5c39fcb250e7d))))) (q (q (q (q (w 0x2dbe2f08684964b 0x15da5b8c9a50ae5 0x4445954b738f3a 0x2dd645c887f0036) (w 0xe1a5bbc501167d 0x71441e8345130e 0x1e742b9857709b2 0x14ec3568805100e)) (q (w 0x17aa402c8c310fe 0x21fe3458807846a 0x206a4c3c4390b05 0x3f441e4b798122) (w 0x2dee26c85150986 0x161a5bec1690a59 0x1d641cd4b7f8872 0xe6c4fe870a8eb3))) (q (q (w 0x16ec11685de93fb 0x28cc2bb4b818b6a 0x15da5c1c0910866 0x1bd40db4b85934a) (w 0xe6a3b6c76d0fb6 0x1e9c3ca47db9522 0x2a4608583028f2b 0x2e1e4628b531191)) (q (w 0xd525c4c4f9167d 0x14ec5c24b8b8e7e 0x2e3e5888430971b 0x2b963568ae50a55) (w 0x129c2c24b9182be 0xedc2184b938b06 0x2e5e54086a8972b 0x22d25ccc5e10c65)))) (q (q (q (w 0x2440db4b9b9722 0x2e7e0de8ad8973b 0x165a5d0c3370d11 0x34452845978732) (w 0x16560f0859494a3 0x882167c1df059d 0x16ac335422183b6 0x12261cb84888cd7)) (q (w 0x1662336c5ab0cd9 0xe4c1e3459983c2 0xb360ef82cc878f 0x97a246c3970919) (w 0x774130425f83ba 0x121e1cb848684c3 0x892245c3970915 0x77c168422583b6))) (q (q (w 0xf261c983c885a3 0xb22165c1df0595 0x16ac33742c983be 0x26ce1ca89b28cdf) (w 0x17ba2f5c5a70bd5 0x16a430f45ef8b4e 0x27660ef89d88c3f 0x2b42131c1dd04c5)) (q (w 0x75412a4ad18726 0x27460ed89d084ab 0x17723f8c6b50fe1 0xe2c1df45dd8b3e) (w 0xffe1c683fe877f 0x177a12bc1d504ad 0x168c33145df8b3e 0xae60eb82b88cc7)))))) (q (q (q (q (q (w 0xad215bc1d7056d 0x74c10542b583ae 0x18662d086188417 0x11da23dc38f08f5) (w 0xe3c23c4477871e 0x94e0ea825288f3 0x832107c1d3041d 0x7642c7420d83a6)) (q (w 0x16360ec858c8b1f 0x1d1a2c8c1d90b21 0x44c19c47478d6e 0x271635c89c48673) (w 0x4da4e6c6b51399 0x1ae42b2413783be 0x1dfe1c2877e8acb 0x160257ac6b915e9))) (q (q (w 0x157c5254ba38aba 0x29be0ea8a6e9497 0x2be2575c38d15d5 0x1ae45a54af9871e) (w 0x1e8635b87a09697 0x1a5d2c1c3131d 0x1b1c00346c58d8a 0x1afe35f80068d8f)) (q (w 0x1a360c6c1000d 0x1b5401640078d86 0x1b0e37d81e4805b 0x79236ac6fd03c9) (w 0x1c040f246fb8dfe 0xb8639482e083cb 0xe6a37ec7530735 0x1d7c1ec439b8eae)))) (q (q (q (w 0x12763be849c87b3 0x1ba2356c8110d59 0x1fcc37046e98ffa 0xb863f982e08dc3) (w 0x1baa1ecc7f307b1 0x1d3c36d46eb8f4e 0x1bb63a786ec8db7 0x1eaa016c74f0059)) (q (w 0x1fd438646ff8fea 0x1c363fb870e8e03 0x1afa387c7f70ee9 0x1fdc36a46bf8fee) (w 0x1bf63fb86fc8dab 0x1bea360c7eb0d81 0x1fac3aa46fb8fd6 0x1c1e3e887068e53))) (q (q (w 0x1a3a7c7d10f99 0x1f441cd40078fa2 0x1d4e3cd87788737 0x1d62362c79b0d89) (w 0x1d3437247558f36 0x1c2e3a6870a8dcb 0x1c9a38ac74d0e29 0x1d343a547278e9a)) (q (w 0x1b1e3a686c68e97 0x6a0edc1db0035 0x78400d41eb83d6 0x7460e8801a83c3) (w 0x6a0eec1dd0035 0x7a400d41df83be 0x1d36445801a83d3 0x6a3abc89d0035))))) (q (q (q (q (w 0x22b400d47599142 0x1dd6454801a8ebf 0x6a3bcc85d0035 0x229400d477d9162) (w 0x6e40c801a8f37 0x7e2006c00d03f1 0x5c0fc40138026 0x7e644681f8802f)) (q (w 0x16322c7c3910b1d 0xe442c8458d8722 0x163e2ce858e8b23 0x16422c6c59d0b19) (w 0xe642ca45918b3a 0x16662d285988f4f 0x7420f0c39903c1 0xe243a641d19112))) (q (q (w 0x1d5e48787568e9b 0x1d620fcc91103f1 0x24843af4759922a 0x1dd648e87748ebf) (w 0x1df23bcc8670ef1 0x24643cd477d924a 0x6e410801a8f37 0x2bb23d5c4251495)) (q (w 0x1acc59847cd837a 0x1fae3598b8c8fa3 0x1fce27284dd0ea9 0x14bc26281b1086d) (w 0x203451b878313c2 0x2e523facb231016 0x20344f087f787ee 0x204630586268ffb)))) (q (q (q (w 0x206634788c70ba2 0x2e2a42eca370ed1 0x157442f815f06da 0x261c40c488b854a) (w 0x227621c87f6911b 0x17b413ac27514cd 0x2234464889d1143 0x222c40689e10d9a)) (q (w 0x22e446183af119a 0x22d434788c7117a 0x2d22445c8c51176 0x157442f888d82be) (w 0x27844f9889d0afe 0x222c285880d1646 0x230c1d788c51176 0x1a3c46388bd1172))) (q (q (w 0xebc5c488b5054a 0x165434986531186 0xc0a445c68f1172 0x4040af836d0e5a) (w 0x134c2ae88bb10be 0x20f406880d70966 0xd1418c88b313b2 0x23342858689066e)) (q (w 0xa9445a888b0d5e 0xebc2ca86530d26 0x1a3c45e88b91186 0x20344f0889c8967) (w 0x1abc46288bd1176 0x12b44668b3f0afe 0xebc25984a90cca 0x1a3c46388b91186)))))))) (q (q (q (q (q (q (q (w 0x12cc24f8ab88967 0x1a4445c88c3075e 0x4c00681de8967 0x114440c88c88e5b) (w 0x217c2af85830872 0x2c8c36689f3111a 0x1a4c45a82a5101a 0x12cc45c85950ca6)) (q (w 0x2066462868f117a 0x14ba445c5350b05 0x22a60b488a587ee 0x157c295815f10bd) (w 0x1e5445448ad8a6a 0x119434788c71376 0x233440c8693116a 0x22742c14819917a))) (q (q (w 0x223442f855f113b 0x203459189e113e6 0x22d456185011176 0x23143298693054a) (w 0x22f425988b90b2a 0x22c640c868f118e 0x2b9a488ca371645 0x15fc29a8a4b87ee)) (q (w 0x230c555846508a2 0x299e34788c70966 0x13040808a091165 0x36406f89bb0f0e) (w 0x22ec244883d0016 0x299c26c85010a2a 0xea440c88b108ca 0xe0a40cc8bd0966)))) (q (q (q (w 0x1a0c14c838705ca 0x160c228855f1602 0x232446684511586 0x194c34986b10d5e) (w 0x2b0c25948b19186 0x57c37c8b9e94cf 0x157c456885f0f2e 0x2bb61fb8adc95cf)) (q (w 0x23242288ae70b05 0x20f434988b50d62 0x299c28085151176 0x22c423286af119a) (w 0x12cc45c85951032 0x2e1a2cac68f117a 0x13645c3481988a2 0x17542eb89fe9163))) (q (q (w 0x19dc1b5853f0baf 0x286c3f686a70d4a 0x17b43048b230da6 0x22d416988191162) (w 0x299c26c86930cde 0x22dc46088c3119a 0x10141d488c510fa 0x165432a88bd0966)) (q (w 0x2cfc3fe88ba8cdf 0x1c923fec57f0872 0x1d4e15b84790ea6 0xdb4458cb270d51) (w 0x14d42af885f14cf 0x12cc46288b90ffa 0x195434788c7117a 0x1ff634988b50b2a))))) (q (q (q (q (w 0x157c573cb430d51 0x1fe44f0889d0a6a 0x140445d86d3101a 0x19bc34988b50ffa) (w 0x231c45e84b3118a 0x19be2ca86550d1e 0x1ff600580d91411 0x17f244ec7d90c55)) (q (w 0x19143374b31869e 0x1324189466f8b2a 0x2d2635788cc9687 0x157c561868113f5) (w 0x232422886930b06 0x12cc5a486670d62 0x1a063c781b68967 0x19ba5a4c6c50e49))) (q (q (w 0x12ce34885950966 0x165622886b11191 0x2bfa337c76d086d 0x18ca5c3c9bb0f2a) (w 0x1f1c406427584ea 0x2e2646388c915ee 0x57c5c6c9110a59 0x22d429a855d10be)) (q (w 0x27dc2964b9587ee 0xdb42a2815f0d56 0x10c41d889b0973f 0x26ec5c4876f0b12) (w 0x2e8c54f8ba79186 0x182c5cf885f130e 0x2e541fb88b51192 0xebc3498691117a)))) (q (q (q (w 0x231c25988b91186 0x19945b74ba98d1e 0xee41d987508ccb 0x116c5bc84329757) (w 0x26ec3b785830872 0x231c1fb8b951752 0x22e446183af0d1e 0x2de634888bd0d26)) (q (w 0x2e1a57fc54515fd 0x16245b64b878a8a 0x2e5606c848896db 0x2b7a5d4cb110865) (w 0x1af43534bad8abe 0x2ec6363877a975f 0x2ece00b800d149d 0xcec14c8bb58026))) (q (q (w 0x2ede46183870682 0xec42e781fb0b95 0x1dbc04884329773 0x114c40d89bb07ee) (w 0x10ca5ddc8c70872 0x2ef6048876d8eda 0x1db604884470ed9 0x231a5dfc15b15b1)) (q (w 0x1fea5e0c68f07ee 0x231c46487fb8c16 0x14d45e08b8c9787 0x22d42af885f02be) (w 0x2e9a5c6cb790d26 0x12cc21c845107ee 0x160c34788c716f2 0x2eec5bc4b8d971a)))))) (q (q (q (q (q (w 0x17845804ba78d1e 0x182c1fb8b9e9777 0x217c5dd88c91783 0x231c46185830abe) (w 0x1a4c45a8b8d174e 0x2de65bc84b30d1e 0x130244ec60b1139 0x1a4445e4b8d88ca)) (q (w 0x135a5bccb79174f 0x142c3324bc5878a 0x1ac435788c9119a 0x12cc46188b9075e) (w 0x2eec4664bc796f2 0x230c35888c90d5e 0x2f1c2ca84b30d1e 0x2f1c2ca858316f2))) (q (q (w 0x27dc295459596f2 0x2f1e18c838696f3 0x189c29487950fb9 0x1e543dc47dd87ee) (w 0xfdc1db85b50a52 0x2ed23dcc8c70b16 0x2f26461833d0686 0x1aa2533ca671169)) (q (w 0x2de61b6815f16f2 0x14a431d85f30d49 0x1fbc3c687e11436 0x299a3f0c6570fda) (w 0x28dc57f47ef8cae 0x2f2e4f0843694cf 0x1fbc34b8b87118d 0x22f42ae885f0a6a)))) (q (q (q (w 0x165446588cd0aa6 0x1fbe45c88c3075e 0x1f725e6c46f1735 0x161430585350872) (w 0x23245e68697118e 0x1f76237885f0a6a 0x23145cd86970f71 0x22ec23787dd16de)) (q (w 0x22f42ae885f0a6a 0x173c2ca88cb0aa6 0x129c25687ef0d0a 0x1ee645c88c3075e) (w 0x1aa444686390a55 0x1fe44f98a370fbb 0x57c1b686d31646 0x1d9c2184b9b916a))) (q (q (w 0x10e42c24bcd8c4e 0x231c30583f7179a 0x232c4648b9b0d2e 0x1a142e7885f0b2a) (w 0x2dda5cdc4cf0762 0x14d43dc8b9b16de 0x154c45e855d0942 0xebc25384ad0fde)) (q (w 0x6923dcc8b91186 0x13523f7c379016a 0x2dac4624b7781ea 0x2f363e9862a9737) (w 0x270a5e7c5cf1735 0x1e1c26049c3854a 0x136407e89bb17a3 0x11bc2868bd3907a))))) (q (q (q (q (w 0x2baa5eac4f91176 0x19da5ebc3b90766 0x13025b6c63b16da 0x56c37b4bd981fa) (w 0x18643aa87ce8def 0x1e125edc26b0f9f 0x162c25f85f90f8e 0x2f7623783f7076e)) (q (w 0x2aa5efc45f0afd 0x2440d94be1825e 0x182c59441b3876e 0x2f964de8b9c97c7) (w 0x2e3a5f3c1c315b1 0x1ee42c04b8f87ee 0x2de62a28b7897d3 0xa6414f837f1765))) (q (q (w 0x2fa25d9c8c3070e 0x22e446183af17aa 0x27fa5eac5951196 0x18b25f5c6150c26) (w 0x9c415146758cea 0x19d433e4bed870e 0x1fb433b87d30fda 0x2fbe1b183868ceb)) (q (w 0x1754307861113fd 0x2dac1b188c50d4e 0xc9c33b85cf070e 0x1fb43fc8319064a) (w 0x230445c86d31346 0x232c32b887d116e 0x231c2cc88cd0b2a 0x123c5ea88bd0d2a)))) (q (q (q (w 0x20f427c84d90b2a 0x230c1d78be90a1a 0xedc4f14bd59172 0x2fc6368888c97d3) (w 0x134a5f9c0fd14ad 0x142c2c04bf588ca 0x22e446183af17ef 0x134a3dccbd50f72)) (q (w 0x57c3ee4bf98616 0x151429547dd8a8a 0x2b0c3dc4bfb82b6 0x1ff606f87fc97fb) (w 0x2c2c2944bff891a 0x300619a83869617 0x33c0784c0386f2 0x162c5e74c05834a))) (q (q (w 0xfdc3f08b0b0cee 0x22d434b88c70b32 0x22e445d846f16f2 0x135a3f0c8cb0cae) (w 0x2fbc3544b0b8076 0x2c8c5708a1b0632 0x11bc5b64bcf8cae 0x136440c88b91176)) (q (w 0x1ee440589910fca 0x217a40cc5951196 0x160c29a855f0fc2 0x195c26c87b91032) (w 0x2f3a3f0c5951196 0x18544ff48198a6a 0xd8c35486a70a7e 0xc9c19285d9070e))))))) (q (q (q (q (q (q (w 0x2b8433a8a1b0632 0x11444648b230da6 0x20f440c85830872 0x230432b87e10a06) (w 0x1ee4202887d116e 0x13642ca88cb119a 0xefa3f0cbfd117a 0x230c5da48198eba)) (q (w 0x1f6e3ed847896db 0x12fc29484290ae5 0x26ec3c18a3713be 0xefa5dac80b1646) (w 0x26c3a84bcf804a 0x30262218b70980f 0x268c33b822f0bb9 0x30362378bb49817))) (q (q (w 0x14b421981ad0aed 0x26ec51b876f13be 0x231c607c3f71646 0x9040a74c118d1e) (w 0xa6e14d8b6c9827 0x2c8c51b83f716f9 0x10c43ae8bce982b 0x13bc2b586fd0866)) (q (w 0x305e21c85ec979f 0x163260cc5db0c59 0xb6c31e86790ba2 0x1eb460c81e505ae) (w 0x1aa430a86130eaa 0x1b3427784e90d4a 0x30243f289911436 0x195c4058b23101a)))) (q (q (q (w 0x182c3524c1b8886 0x14ec32b8c1b183b 0x21f44668b231436 0x133a60dc8c1116e) (w 0x307e29483b108ca 0x135426780d90919 0x1aa413586189843 0x1ca43e586570d4a)) (q (w 0x23045b085770876 0x2c8c50d88c9116e 0x1f2e46684e909de 0x308e1e085e30b85) (w 0x59c21b809b0d8d 0x21f445b84cf0762 0x1e541fb852d0ede 0x292c23a84651376))) (q (q (w 0x1f2c607843b0eb6 0x136452d84ef09d2 0x277c60d88b71182 0x29f23e5c8cd1376) (w 0x195c33b86a50b9e 0x2c8c50d880b1322 0x26ec4ef85730872 0x306c46488cd0f96)) (q (w 0x306e2c6863c8f97 0x231a3e5c53b0f95 0x30444654c258d1e 0x11e2608c4430f96) (w 0x14b41cd81630eee 0x2c8c6078a370876 0x22dc46083f71496 0x13bc27084e9184a))))) (q (q (q (q (w 0x1a3c46544799196 0x23343e58478981f 0x1f2e5b08ae288f3 0x11e660888c908f2) (w 0xee42618021086d 0x17fc1db858e9823 0x1aec02d8061086e 0x1d5451587ad1822)) (q (w 0x14b42b9843f0876 0x28dc546876f13be 0x202c59189bb0f06 0x119c60788c707ee) (w 0x2ed645d8bb508e2 0x82a23cc53b08f1 0x19f4115801f05fa 0x17541ec84350b72))) (q (q (w 0x2304383839b087e 0x7e4c887b5116e 0x1a9c115c31917dd 0x1ddc23d865715c2) (w 0x286c3048549003e 0x124c4dd876f1646 0x1e0c25f84c3018a 0x10c21ecc3b71016)) (q (w 0x1b1a383c40d0812 0x10c440d805f011a 0x18cc21c8459086a 0x305a22cc87d116e) (w 0x1b1a60bc5ad1186 0x10d4218805f0042 0x309c22c8c16984f 0x296c26184bf018a)))) (q (q (q (w 0x22dc43e88bb076e 0x19dc2e785d50eb6 0x7c3bb847b0cae 0x124c06283d90e0e) (w 0x26443b784bf0986 0xedc40589bb0f06 0x11e446688b71182 0x232a00fca5b1176)) (q (w 0x264460543d9974e 0x1a4446544599016 0x1bf43df8458982f 0x130c0d7843488b3) (w 0x116421f83b30af2 0x23041ec85490cae 0x22ec23c88cd116e 0x1e0c00f862314b6))) (q (q (w 0x26ec4ef876f1016 0x1854315401f8a8e 0x163431e82d503ca 0x19dc2ec87550f5a) (w 0x1f9432b8ae11832 0x2034366880b1322 0x189c350867687b3 0x17c41ec8c0e8f7f)) (q (w 0x303e43e88b71182 0x1b346078a95118d 0x1efc2e888c9101a 0x202c4c885490a8e) (w 0x2324221880d0d9a 0x7e4668a5b003e 0x18f431d80cb08ed 0x296e3d6858c8f7f)))))) (q (q (q (q (q (w 0x4a527c173149d 0xa7c14c8c0f86fe 0x2b8418c8bb3070e 0x22f44668c171186) (w 0x2ece2a5885f08f2 0xffa60bc44516bd 0x162c21a843100be 0x1dcc60b87bf0b5e)) (q (w 0x17543948a2b0ec6 0x22dc46086570cee 0x1dbc40589910fca 0x23242a385491376) (w 0x230421f844308b2 0x195c2a38549116e 0x1fc454a83d888b3 0x195c22c8bb31192))) (q (q (w 0x15242a386911196 0x233443e88b71182 0x7c25a8479117a 0x2034366880b1322) (w 0x2dd408a8b2a87b3 0x16be08d8bc488b3 0x17cc3538363176d 0x1a54463858b179e)) (q (w 0x13a425a88b71182 0x13cc41e86570a92 0x17cc5e64b2b917a 0x15ac25a8bcf0b1a) (w 0x23042a487550f5a 0x17ce27784e9116e 0x162c5bac695118d 0x1efc59588c90be6)))) (q (q (q (w 0x1b4c3f28a1b0ede 0x1dcc4058b231376 0x23042a486571456 0x13bc25a88bd116e) (w 0x7c46683d909d2 0x22f434888cb08f2 0xf04267401f88f2 0x30243e588c887b3)) (q (w 0x1a5445e45f3803e 0x13cc5db883c8f97 0x286c32b86a906c6 0x7c34888cb1646) (w 0x23342f98479117a 0x2cae02b86ba8be7 0x30725d9c4790f95 0x2ecc4638bb78cae))) (q (q (w 0x23245918a1b1196 0x1a44466801f0be6 0x53200fc479117a 0xf7c2e2414d94a2) (w 0x1be40da44798b9a 0x25c3a845f381ea 0x2f161e284d49767 0x6d25e7c2e50599)) (q (w 0x2afc2c14c1793d6 0x14ac1a686a89853 0x1f9451b8a1b0c7e 0xd3629a880b1646) (w 0x230c45c83a91851 0x30b600f88bf1857 0x2b9e29a855715cd 0x15fc617c3e904e9))))) (q (q (q (q (w 0x22fc6168bd508aa 0x18aa5eac695003e 0x2f54464860b130e 0x2034366801f117e) (w 0x2b9c4c3c695118e 0x7c45f8b231436 0x2b9e46688cb0cae 0x11bc3f0834d159d)) (q (w 0x232c32b8ae7117a 0x22ec00f88bf119a 0x2b9e348834d916a 0x16125eac68f0699) (w 0x22e455f83a3185e 0xd342ca83a51186 0x30b65ea801f117e 0xfdc3058b310a59))) (q (q (w 0x22d45ea88c71786 0x2a3451b8ae7117a 0x2b9e61688c91646 0x16545738535159d) (w 0xd3600f88bf069a 0x292a573cc2b0f71 0x14d42aa88bd08de 0x1ee434b88c715ce)) (q (w 0x232c45d801f117e 0x2cc634b834c95cf 0x30a25e1c6990699 0x22f42378a4b0a6a) (w 0xe9459888c71786 0x22fc46188b915ce 0x232c1a688bb003e 0x2cc60848aea95cf)))) (q (q (q (w 0x2b9c5e1c6930699 0x14a40b18b3095cf 0x1f82598c52b098a 0xd3400f88bf0d32) (w 0x2edc34b88c697ab 0x22fc5ea8acf0a6a 0x2c8c50d834d003e 0x23344658ae71192)) (q (w 0x3340a8434d9786 0x1602066c387029e 0x1ee2573cc2909f2 0x2f0e2bf845508a2) (w 0x2f561d283db1841 0x1f84615c4ff13cd 0xe941e08c20985b 0x30c65ea8584985f))) (q (q (w 0x30ce1d185e304e9 0x18fa5fac0f517e9 0x22e45734c3588ca 0x7c45f834d1186) (w 0x30dc2aa8c2c986f 0x7c45f834d0f72 0x7c45f834d1856 0x22fc4c387e09857)) (q (w 0x15543f04987803e 0x7c45f87b9130e 0x7c56788be8fc3 0x2edc5ba49878fc2) (w 0x2c8c50d89870a6a 0x232c4668c2b1192 0xd343f084ff1862 0x26da3f0c01f117e))))))))) (q (q (q (q (q (q (q (q (w 0x292c46349878ba2 0x22f44c388c5132e 0xf6c26784650902 0x14d4464843907ca) (w 0x23342c089e70b0a 0xd343f0859509fe 0x2fea00fc01f117e 0xc421a6c6f1146e)) (q (w 0x25c0dd4481858a 0x156c2ac83ae8fc3 0x2dd62218b848ab3 0x14ca615c6a10bf1) (w 0xea420d8aa3098e 0x30cc319827516d6 0x106e2cc85e10b86 0xdb42bb879f0d55))) (q (q (w 0x10411044c78a96 0xb3a616c5c50b86 0x30c618b831505c6 0x10e42218bbb1191) (w 0x13643444c379186 0x8dc14d845c9873 0x4142624c3b8c66 0x10ec5d94c3d88e6)) (q (w 0x10c421b8469087e 0xedc6088c3d097e 0x141427d83ae9767 0x2f1608d8bc489f7) (w 0x30462a384db0ae5 0x30fe2e183dd16d5 0x143e28b850f075d 0x10dc26d8097180d)))) (q (q (q (w 0x10fc1db8c3d1766 0x136457145178876 0x301e2568aa29767 0x2612620c5e116de) (w 0x2a8a4c2c4a7083e 0x18ca621c3a50bce 0x19b43444c458c36 0x312611b8b6c988f)) (q (w 0x1a2a625c345070d 0x11f45fc4c4d868a 0x2dac34585c5185a 0x17846218b651546) (w 0x2ac09881b897f3 0x31462df8314989f 0x2324629c4431139 0x230c45c8bf918ab))) (q (q (w 0x5bc5274c57803e 0x15e442f84390836 0x1b4c571879d0a96 0x17842e183c51186) (w 0x71400f88b90b32 0x178461f8509107a 0x166462b84d9003e 0x231c62a88c71172)) (q (w 0x31c04b86ba8837 0x1a9a527ca57162a 0x18f430485fb0696 0xea433486551876) (w 0x232c55186850d16 0x2bca1a5c8c31886 0x162c52b8b15085e 0x2c8c546880b0fca))))) (q (q (q (q (w 0x11645958a2a95e7 0x196c159840515e6 0x3d431d8641075e 0x133c26a846508fa) (w 0xedc1dd83b51176 0xd2c2e785b50762 0x22e434c8c43116a 0x21f445b88c11186)) (q (w 0x1b4c3fc858b003e 0x2a3440587e50f6a 0x22fc20d88c51646 0x231a159c8c71196) (w 0x30ac3df434b98aa 0x1dcc5c083b70852 0x151c3aa8a2b0f82 0x15e4571843f0876))) (q (q (w 0x1ed4369879d0b16 0x2c8c546880b0fca 0x188c15984d916c2 0x230420d88c50696) (w 0x232c00f8671116e 0x1f2c46388bf117a 0x1dbc28b84308567 0x1c2220dc3b70f0e)) (q (w 0x8b4013820b0d8a 0x30f459b84c307f6 0xedc20d85b50b76 0x162c43e88b71182) (w 0x2274464420b8f0e 0x7c4618c3717f2 0xfee46388b90b32 0x136c3aa87c11701)))) (q (q (q (w 0x106c10583f509be 0x21f445b88c1076e 0x3d4527420b8b16 0x28ac1d883bb09aa) (w 0x173c202843f0b6a 0x2a8c1d785770cb6 0x12840e0863b0c82 0x156459f885f08ca)) (q (w 0x1f9410588bb1886 0x202c311879d0f6a 0x162c1a586d31376 0x230c45c83fb118a) (w 0x19c443e88b71182 0x14d446388cb003e 0x7c61b8b708697 0x22ea1fac4d90a6a))) (q (q (w 0x714105883d0a12 0x202c5718c090f6a 0x13641fa88c51376 0x232c00f86710696) (w 0x1f2c1598535118e 0x2a8a105c8bf117a 0x82a159c3a507ca 0x1c04129434b8b02)) (q (w 0xacc2c243f58d86 0x22f41a585550f72 0xd2e461801f0416 0xfee40587e50c75) (w 0x28ac35d81650fc1 0xecc20dc46908e6 0x3f45bd84c10772 0x22dc4608699116a)))))) (q (q (q (q (q (w 0x20f420284d910fa 0x26ec3c38a1d0a2a 0x22f445c88c3153e 0x7c1a585011176) (w 0x1312105c8cb0416 0x23241dc8443184e 0x19540638b6f15d6 0x16b42c6863b0c82)) (q (w 0x1eb43ad846f10fa 0x22dc46083f30eaa 0xfce179866c8697 0x14aa214c1531629) (w 0x1e1c3ca87e50696 0x26ec4058ae90ede 0x11bc60684df09b6 0x14ec2f888cb003e))) (q (q (w 0x2db21a5c8bf0416 0x30ec300861d16ca 0x2a8c34586690752 0x116646185e116de) (w 0x145e46484431009 0xd2c45d8c2f08b2 0x22fc1058521003e 0x137c26d8b308697)) (q (w 0x23042378c0d076e 0x26ec3ca878710fa 0x2cfa22cc8cb0416 0x110c23288c91886) (w 0x22ec0b488050a56 0x23144dd879508b2 0x14ec34b88b50696 0x82c00f88c31172)))) (q (q (q (w 0x22b45e1434b917e 0x26ec3ca8697116a 0xd2c4618c430f72 0x82c465846f003e) (w 0xe941d487b888b3 0x14d45bf862c8e03 0x1a5c0b488b48f73 0x1f4c3ca87b90a56)) (q (w 0x23242e786d31376 0x7c46184591546 0x232c237834b0e02 0xf7c5fe44598416) (w 0x148461088c31546 0x7c22c88bb0e02 0x19b21a5c20b0696 0x2da222cc5eb03de))) (q (q (w 0x2e24221860b0c6e 0x14ec52583f71192 0x1ee646388cb0416 0xed4030860f0ea1) (w 0x16d42ff85f90776 0x1ee42f088c50b16 0x1e543da8a8d160e 0x202c591846d08ea)) (q (w 0x22dc4608a4b1376 0xfdc465801f10fa 0x173c105853b118e 0x182c61d88c88f73) (w 0x195433486a50c12 0x1a1434583a50752 0x230c36987f91546 0x82c29d88c7003e))))) (q (q (q (q (w 0x1ee61a588bf0f72 0x1a923e5c53516fd 0x189c3e58a4b0c6e 0x1b4c5c487d30ff2) (w 0x1ee410583f71196 0xd2c46388c90c16 0x230c55185cf0bc2 0x189e3dc8701003e)) (q (w 0xec41db8c211175 0x16d42e78ac08c6f 0x162c40587b50c6e 0x232c2908627118a) (w 0x7c105834b118e 0x2d7a1a5c7b90e02 0x142441e87d1039e 0x302460688c91176))) (q (q (w 0xd2c26c88cb003e 0x135a313c20b0a76 0x189c45f463798a2 0x1ee62378b568c4f) (w 0x2f4a3f0cabf1889 0x140445d846f0a2a 0x232c1a5801f0c4e 0x203c3dc420b8416)) (q (w 0x110c3058b4a8697 0x217e07d81b48c4f 0x6a2527c0f509ad 0x7143e84ac184e6) (w 0x7c284883d15d3 0x82a579c4d9117e 0x2bcc5da4b2b8d1e 0x21f445b88c10a76)))) (q (q (q (w 0x136445f820b0c6a 0x2046221881095e7 0x2bce1058af3174d 0x15cc352843914f9) (w 0x29f629d879d0ff2 0x17845b786550da6 0x2bcc00f8c091192 0x3092598c8bf0a76)) (q (w 0x1b4c46487d31022 0x82c00f85cf0bc2 0xf3c2184b4b917e 0x124406487db087e) (w 0xfdc525860f160e 0x1954352868f118e 0x1fe43b787950d0a 0x22dc46086d31376))) (q (q (w 0x2bcc00f820b0c6a 0x2d2c59888bf0a76 0x2d7e2328b3e9663 0x22fa5b0c8c71496) (w 0x2d8228bc01f0a2e 0x22e428b85e70d1e 0x14ec579801f0416 0x145e59888bb117e)) (q (w 0x22fc2218805003d 0x12441e787da900b 0xa6a598c5730862 0x2cc4222881b046e) (w 0x292c3078b070192 0x232459588c707ee 0x195433386a5100a 0x1e5428b86850d16))))))) (q (q (q (q (q (q (w 0x26ec3ce87f90ede 0x18d445b88c10da6 0x14ec579801f0416 0x8c3a8429b917e) (w 0x11c421f843b00b6 0x1fdc583843708ce 0x1dbc29d83f71496 0x30941db89bb0f2a)) (q (w 0x23143da83b70b72 0x23042e78b4b1016 0x22fc105887d116e 0x2bcc342801e8a2f) (w 0x18cc25b8b3a900b 0x1fe4352860914fa 0x292c30588c90a76 0x1a9459588c707ee))) (q (q (w 0x1fe43b788050caa 0x22fc29d86d31376 0x82c5d3829b0a2e 0x18cc30e8c488537) (w 0x14441f285848a2f 0x7c105829b0b2a 0x182c59588c6900b 0x195436987f90d4a)) (q (w 0x165428888050d0a 0x201600f829b0416 0x1a2c333851704e9 0x232455f85e70d0a) (w 0x1c0446188b9100a 0x82c2ca85110746 0x160228bc01f0536 0x165428885170a6a)))) (q (q (q (w 0x7e00f820b0536 0x1a22105c36d0fb9 0x1e94315429b8cd2 0x165632b86a88a2f) (w 0xe1a380c10b0371 0x106454d47dd866e 0x206e07a8b8c900b 0x21f61d183a90a31)) (q (w 0xb2253ec10b131d 0xbcc1c342c985ca 0x2cae39182b495e7 0x14a1eac3d50b69) (w 0x127c24640af815e 0x2cee3f686769663 0x18b23f3c7870fcd 0x2d2e22785650f4a))) (q (q (w 0x12fa5b0c46f0981 0x27c41ab44bf88de 0x2da6152831096cb 0x22fa5b7c0fb15b9) (w 0xdd445a4b718d66 0x28dc2c18387115a 0x22ec23787b90f02 0x22e426c8a9f0a02)) (q (w 0x12cc46588c51186 0x2db45e485e70bc2 0x232435788cd0bd2 0xa642c2801f0d62) (w 0x1ac44648b71117a 0x2f745cd44b3803e 0x22ec46588c70b32 0x140428586670fc2))))) (q (q (q (q (w 0x1a1c26c8511153e 0xa7c5e48b6d0d16 0x12cc31986090532 0x2dc445e88c31172) (w 0x1abc46686b11192 0x232431884b3803e 0x16023c0c01f0d62 0x23342858685095a)) (q (w 0x2afc3c0801f0d5e 0x22e435888c90966 0x12ce00f8b711186 0x2bfa3c0c0fb15e1) (w 0x108c31946818d02 0xabc51747b9875e 0x22d6359801e915b 0x30a245ec5e10b85))) (q (q (w 0x233454f850b0aaa 0x22e435886af1192 0x7c45a88bf1186 0x1a4455148b58966) (w 0x232446685e716db 0x15541d786b10d5e 0x1acc45f857f0aa6 0x12cc00f88c31172)) (q (w 0x154c2c04b71916a 0x22e435888c9157e 0x22d42598b711186 0x7e00f86b3117e) (w 0xfca259c3430d15 0x22d63448387095a 0x1a1c45cc4a90cd9 0x113c28b8564917f)))) (q (q (q (w 0x159617986868a2f 0x18b2461c1450351 0x8ec2f74b718886 0x197c5f54b7b87d2) (w 0x10740424b818cc2 0x2e26178814a883b 0x76a5c6c15f0a55 0x13525cdc03d01b2)) (q (w 0xdb43554ba78a06 0x2f0e1fb852c976b 0x2f262ec85db17d5 0x2f4e0b081650d8d) (w 0x2f760b181670d89 0x2fe62af855d075d 0x237400b80131105 0x127c2444bfd801a))) (q (q (w 0x12fc2378a3a981b 0x2a5e2538a969477 0x280a131c2630515 0x1f8454f4a0381fa) (w 0x84c2e24c258a16 0x2e5624f8b948427 0x2ff2615c3f70bfd 0xcec1c34bfd91ba)) (q (w 0xe1a61dc37f186f 0xdfc5fe4c3d86fe 0x33c0d44c458702 0x26443f840cf834a) (w 0x314633986a49893 0x31561bb837517f9 0x6840d182770109 0x238434788e498af)))))) (q (q (q (q (q (w 0x316e0af8a5e98b3 0x317619d834117f9 0x2a4a62fc15b036d 0x31861b68a5f1502) (w 0x1a12631c1fb0501 0xabc31e4c07980e 0x2a8c22c8aaa98cb 0x2a8e3d9863a88b3)) (q (w 0x1352633ca0f18c5 0x29ea5cdc4cf1736 0x170c2e685cf03f6 0x1ece3d9863c94f7) (w 0x1c5a390c7210501 0x135238bca95049a 0x35c0ef4c699662 0x31b630886a698d7))) (q (q (w 0x134c637c3dd0791 0x86c18a4c7189ae 0x7740ed828a98e7 0x173411a822098eb) (w 0x9344a742218b86 0x31de34c869511e2 0xeba3e2c7c50bf9 0xb3c1894c798782)) (q (w 0x30c411181ef0466 0x31f663484d698f7 0x7fe10381ff14d9 0x15ee54a87a50af5) (w 0x18fa63fca5912d1 0x283c13e4c8194ea 0x321615783009907 0x321e1c8859d14d9)))) (q (q (q (w 0x32261f483df09a9 0x31ba645c0930501 0x31be26b84d30076 0x323601c803b0b99) (w 0x2da2647c44f12f1 0x1b4413e835303f6 0x8144a64b69941e 0x324e2f085c49923)) (q (w 0xd4a64ac1fb04f9 0x1a9a64bc2a706ce 0x1c141074c998c16 0x1dc5364c9b8d7e) (w 0x3940c6407580ea 0x162c31e407782ba 0x29b62f3863282bb 0x18b264ec3b70869))) (q (q (w 0x282c1414c9f888e 0x328e04e8a569943 0x2362652c2051419 0x111c4134c919922) (w 0x32a608584c0994f 0x32ae47d815910ed 0x10ca578c10b15e1 0x1ae458d4cad8886)) (q (w 0x2a3e54786ac9637 0x233c478868d11fd 0x1b143894caf9082 0xa444194cb184a6) (w 0x4c006875e9967 0xa340064cb592ca 0xa343964cb7851e 0x344434cb9851e))))) (q (q (q (q (w 0x10ca443c8f50026 0x5c4434cbb90ba 0xd8434982cc910f 0x32fe3b38432997b) (w 0x330622383f7152a 0x330e10c8113062d 0xf1a662c48309a1 0x164c2e64cc788f2)) (q (w 0x2de62378b789993 0x522665c3b10b99 0x110c2bc404d809a 0x21ec2798836999b) (w 0x251c2798848999f 0x23c429e886299a3 0x3fe07f80e899a7 0x335636487af0b1d))) (q (q (w 0x10ca66bc3f70861 0xe9422f4cd987ee 0x6a266ec56719b7 0x337e2af85830842) (w 0x1e4a670c48518e1 0x2f2e29483b11796 0x32671c219062d 0x15e2672c33d0686)) (q (w 0x152c4354ce7888a 0x111441a4ce98a76 0x33b632b897499d7 0x2512677c6571065) (w 0x1a4c63e4cf18cae 0x1604561856698fb 0x1c0e1db870299e7 0x33d61b080d71979)))) (q (q (q (w 0xe1a67bc58b11bd 0xa3c0fc4cf986ea 0xdd4160836099f7 0xa1c146828f002e) (w 0x33f626c8584850f 0x336e2c28cdb19e5 0x159a67fc4210b05 0x2972680c3a3074a)) (q (w 0x34045674a5d99d2 0x14d426c858099d3 0x134c5a3811c9a07 0x1a4c2cc85c49a0b) (w 0x115c1d74d078d2e 0xfa44034d0988a6 0x21fa685c6870d12 0x342c33684a9074a))) (q (q (w 0x11841d1846290ff 0x118e2e8862888c3 0xe941ce8abf1865 0x2ea61fb8ba89867) (w 0x34365918a371785 0xf22551caa30b69 0x343e2468c210016 0x2bee358860b15f5)) (q (w 0x17ea688c3e90bdd 0x27a41404d13849a 0x34563e98c9e93d3 0x203268bc3370621) (w 0x21024d6c58b135a 0x20fa68cc8ff09ce 0x2e6a68dc8e709ce 0xf942f74d1d8082)))))))) (q (q (q (q (q (q (q (w 0x20ec273877c9a3f 0x348e19b868a9a43 0x349627084e71095 0x349442c84e312a9) (w 0x24a427988469a4f 0x192c06f82ce9a53 0xedc2dc464b85d2 0xe941d4845e8b73)) (q (w 0x349c69489369a57 0x34b617483109a4f 0x2772697c64b0625 0x10042994d319452) (w 0x138c4294d338aaa 0x35c1674d35929e 0x14a69bc3150622 0x4540a74d3987ce))) (q (q (w 0x2bf44f34d3b8096 0xd6c1884d3d8746 0x6f442f4d3f9a6e 0x4c00b879a90bf) (w 0xd0c19e895d19ca 0x133c1ef868a99cb 0x13643458d269a83 0x351635c8b109a87)) (q (w 0xffc4cc806504fd 0x28ac29d8761101a 0x26941c68c110ae6 0x18b4315859f0c26) (w 0x10d41d987d90d72 0x110c35c8d450866 0x1f661a28b328ec3 0x104608c3e100a5)))) (q (q (q (w 0x1d826a2c4d5029e 0x2ff23b0c443113a 0x238a6a3c29f0532 0x5644304d498886) (w 0x353604e81ba9a97 0x353e14b829d17f9 0x5426a8ca9d0b09 0x2740dc4d5381da)) (q (w 0x355e04e81b69aab 0x35663ad80950d8d 0x143e287833f1aa5 0x166254bc4ff152d) (w 0x13245ca45998732 0x1076035841c8993 0x201a310c5a90c41 0xcd462e48078b4e))) (q (q (w 0x31766928d28972b 0x2a52402c3951009 0x5c3964a958d62 0x165635785948e5b) (w 0x338a549c6b11525 0xf8c5ea4ce38236 0x310e1d38c4297ab 0x321a5dfc1bd177d)) (q (w 0x1ae45694c8783b2 0x34962828d4095a7 0x20423edc38f0fb5 0x1ac463048118d72) (w 0x32c60ea8cb098c3 0x2d4a685ca591a15 0x7dc2874b538d6a 0x2b863578ae08a1f))))) (q (q (q (q (w 0x3062604c6b91811 0x16845f54c198d6a 0x145e35c851697d7 0x2e025e4c59f1791) (w 0x74c0ff4b818b42 0x175e2cf85d683ff 0x2f822bdc6b10af5 0x1ad433a412b8256)) (q (w 0x1d8635887608ceb 0x28605080090145 0x28e090800b0245 0x112a090c1f90e59) (w 0x1a6463e41238d72 0x1cb635a8bb68897 0x1c5a263c6b3098d 0x23d444347178d62))) (q (q (w 0x2c2e01b8b0a910f 0xcf45dbc565070d 0x164c59c83c697c3 0x162c2db43c7932e) (w 0x152c4ef85748b27 0x31f622288149673 0xc4a694ca9f1741 0x2c1114d4185ca)) (q (w 0xb9469f8d5b859e 0x357e01b83149abb 0x76a6b0c21b1a15 0xc526b1c01303f2) (w 0x11e42f74d659ac2 0x1ce419444798b8a 0x12845ef46d58daa 0x2a4a39cc3a50752)))) (q (q (q (w 0x2340554bdf8a8a 0x8c469f408d808a 0x359e1188d369a7f 0xc4a6b4c5e10d0d) (w 0x16526b5c68705d2 0x17444be4d6d86da 0x5c63a4d6f92de 0x35c60fc8cb70026)) (q (w 0x1d626b9c28d051e 0xa3465b8013002e 0x25641968d75851e 0x4c00b877c9aef) (w 0xcdc6bcc969001a 0x35ee11b828d065a 0x145a663ccc70b99 0x2d844944d7d8c16))) (q (q (w 0x1aaa6bfc9531272 0x24d26c0c6a91702 0xfb402a4d838cae 0x361608b831280ab) (w 0x2a726c3c46f0c75 0x174464f4d898abe 0x11362268bea9b17 0x25926c6c37103c9)) (q (w 0x32d26c7c9690cae 0x4c00b877d0cae 0x7826c8cd8f001a 0x16940068013002e) (w 0x365615d81209b27 0x4c6cbc01703b5 0x128c3364d9983f2 0x367622388329b37)))))) (q (q (q (q (q (w 0x251a6cfc65712f1 0x25126d0c87b0a8a 0xfd26d1c8790a8a 0x1d241b943f584ce) (w 0x195c47346fb8df6 0x346e68d88d48e93 0x19e222cc4ad08b1 0x39c03a4da58ba2)) (q (w 0x3960c7818d01ca 0x39e0ab81550d8d 0x15da0aac0f90d8d 0x1af454a4da7889e) (w 0xa746ca46bd9526 0x5b41b04da9852e 0x13646914dab86f2 0x28b41ee8a9a9b5b))) (q (q (w 0x2d826d7c4d309ae 0xe46af4db189ce 0xf941f1868a8073 0x1f9e3f3863e9abf) (w 0x36ce16282bb0cd9 0x16da6dac2190515 0x111c35e47b38f66 0x36e608c83129b6f)) (q (w 0x36526ddc21b0621 0x36f61898315042e 0x16526dfc4e716a5 0x10d26e0c6af164e) (w 0x1e7c2ca4dc38872 0x203c5b0479f8aea 0x371645f8d22901f 0xedc2dd4dc78bd2)))) (q (q (q (w 0x36063fc8d809b93 0x372e34388b90d15 0x3326e6c3430bca 0x19da6e7c5810472) (w 0x1abc5f58bc909ca 0x374e15783029ba3 0x213c00980171075 0x1e6a6eac84f001a)) (q (w 0x257400b8013001a 0x37664de89c69baf 0x340ee4ddb8122 0x24c4e44ddd802e) (w 0x37860ac886a9bbf 0x1b3c6f1c1b7138e 0x9343e289c89bcb 0x379e2f08c2c8f8b))) (q (q (w 0x1f8e31e87e304f9 0x24fa6f4ca0f1391 0xfdc49c4deb8b16 0x37860b48de09bdb) (w 0x2a860078aa1168d 0x37be08580fb108d 0x37c6467824d11c1 0x4c00b800d1131)) (q (w 0x7340e588129be7 0x68c03380849beb 0x1adc4d340858352 0x240078d1c9bef) (w 0x37e60ad88629a3b 0x37ee42080fd11d9 0x37bc41f80fd11a9 0x81407d88509bfb))))) (q (q (q (q (w 0x70c0e288269bff 0x9fc4e089c69c03 0x3816009801a9c07 0x1daa6f9c94b1be5) (w 0x343ac476b8d96 0x381e4ac8013002e 0xd5a65ac0171969 0x2744e44ab5956a)) (q (w 0x382e2658c3e9c13 0x1ab2706c08f1c05 0x37a43564c839906 0x25fa707c08f1bd3) (w 0x267a4bfc3db07c6 0x384e5698e11813a 0x10da70ac6b11019 0x42c1824e17813a))) (q (q (w 0x386e0ac885e9c33 0x10a397c72f0601 0x8143974e1d8762 0x387e04e82808e5f) (w 0x168c11482dd03c9 0x388e2f284b29c43 0x19aa712c09d0e39 0x2042b04e278952)) (q (w 0x35fa714c1a3033e 0x7f41404d7f8f0e 0x19e42d88c849c57 0x1b4c35687ed0e6a) (w 0x198c39387e89c5b 0x792331c2d9056e 0x195461c47278cba 0x16ac2d386848fd3)))) (q (q (q (w 0xedc1fb896a9873 0x25aa717c4350866 0xa044e488e1040a 0x344e3058d129c63) (w 0x38ce438886715f9 0x21a42af890315f9 0x227271ac503125a 0x14b271bc6b1088e)) (q (w 0x23c0db4e3996ca 0x383271ec1691c77 0x26bc33c4e0d849a 0x39062a387549c7f) (w 0x1d6a721c56f1525 0x2c72722c5490a8e 0x15247204b1d89de 0x391e3d6858e9c83))) (q (q (w 0x9f413f8023041d 0x392e013820c9c93 0x1714726c23b08f1 0x314662885729c9f) (w 0x3946190831d0d91 0x2772729ce410d49 0x360c63249dd82da 0x11041cd4c65926a)) (q (w 0x18ac35185769cab 0x395e3e385fa8d47 0x21a272cc53b0aed 0xd8c1bc8a930a96) (w 0x39760b286ba9cb7 0x269a72fc5150d11 0x173c2e24e618886 0x39960ac88689cc7))))))) (q (q (q (q (q (q (w 0x399e3058e571c29 0x39a62c0855d1a11 0x2eb457e8e6b8b0a 0x249c0b48b8a9cdb) (w 0x39c62228b849cdf 0x3d4739c1fb060d 0x30ec0438d729ceb 0x224273bcdfd138e)) (q (w 0x39dc4c74e798702 0xd044484e77925a 0x2b1417680849cf7 0xbcc1c14e7d987a) (w 0x208c22786bc9cff 0x14ec14982911266 0x10e44458a928d7b 0x2c8c44e8a1b1117))) (q (q (w 0x24a414989330d62 0x1a4449389310d7a 0x1ac435646bd8d1e 0x39dc37c82931266) (w 0x249c35e836d10d2 0x24ca35ec8ed0d22 0x3a063588e778526 0xa344484e839cde)) (q (w 0x2c52742cc3b051e 0x21a47428dfd1d02 0x249c0b48e8306da 0x952740c8d5055e) (w 0xf5c30a875b0e2a 0x18ac1a984990a92 0x269c5c28a950c5a 0x113c0b286cd0da2)))) (q (q (q (w 0x24a45c58e150d5a 0x1c56358892b1202 0x113c36689df0d45 0x1ac44948e151376) (w 0x39e61bf8e788d47 0x1b343fc888b1529 0x5641aa87430e7a 0x68a445cc3b10d2)) (q (w 0x39e42ab838705da 0x3a0e0a9815910d2 0xc8c32a8687126d 0x374c35385cf0632) (w 0x1b3436587f90c52 0xd543a187410e7a 0x222c4238dfd1d06 0x2244358860b0e2a))) (q (q (w 0xa4414689331046 0xabc13c8293051e 0x24c4476893511aa 0x1a8c7418b148e2b) (w 0x24cc41188910d62 0xa4c1478291051a 0xdb44348e851bfa 0x24d474086950e2a)) (q (w 0x6ea351c8ed0d7a 0x1c561ab86bd93ea 0x6fc4238c3b10d1 0xa3441188910386) (w 0x1a8e351828f0522 0x113c3a0c54b1709 0x1b3470a488b9252 0x199c19e86889d03))))) (q (q (q (q (w 0x1ac42278e589d07 0x222e358888a9cb3 0x1aea743cd090b09 0xf4c3a84e89820e) (w 0x16424d80bd0042 0x15d42bb86a90822 0x63c0c681b7036a 0x1bac50e89df0ff2)) (q (w 0x152c1aa87450e7a 0x166359836d02b2 0x1acc0b4853b182d 0x10463488926817b) (w 0x9cc0cf449b82d2 0x1cf657e85808dd7 0x52c0a3803314ed 0x268a019c2eb05e2))) (q (q (w 0x195461a4a779a4e 0x30d66848586982f 0x6a2745cbf71851 0x14346844e8d8956) (w 0x2e2a747c5810b06 0x1ad46d24e91855e 0x3a5637c8b9c9d27 0x6e274bc44f1709)) (q (w 0x283c70f4e99820e 0x177a74ec6ad1d37 0x177e2db85bb07a2 0x7942c6865d0c79) (w 0x30436386c50f5e 0x32146e9820303fa 0x26445384e9f855e 0xc840fe830094e3)))) (q (q (q (w 0x3a8e70489309d43 0x2cf2752c24d04f9 0x3a92753c161055a 0x1a3c7514ea983fa) (w 0x1ab450786a31176 0x3a8e47689290d66 0x3aae14181b1060d 0x3aac10181fd190d)) (q (w 0x2cf41a9816506d6 0x1cd45078c971d4e 0x39ba753c6ad0da2 0x41c6434e6f8d2a) (w 0x38b418383210206 0xabc3568735040a 0x1b240fe8c84990f 0x321c2c687af1ca2))) (q (q (w 0x24ac2f88e6f06ce 0x92c3568735111e 0x321e1578ea7048a 0x6ea716c09d04fd) (w 0x3972753c28305fe 0x182c3144e5d82c2 0x3abe34789309d5b 0x38ac3614eb1849a)) (q (w 0x38ae08181070d76 0x223c49589010376 0x3ace1b3834f013a 0x80c0fe8e5d0d85) (w 0xd4c64b8eab06d6 0x1b4439a8a0f167a 0x388460d4c978d5a 0x3a7c5e986c50f5e)))))) (q (q (q (q (q (w 0x27450682050406 0x1b4439a8a8902c2 0x92c40587e50d5a 0xabc64b824d048a) (w 0x2404495888f0d66 0x325c12582451d66 0x26ec3568a1d141e 0x1acc7518935055e)) (q (w 0x223c49589011252 0x23b435188bb11aa 0x23b424d8b249837 0x29aa74fc9370d5e) (w 0x3a9c04a80991d52 0x2874507868f1262 0x24044dd86ad167a 0x22ec46a888f1256))) (q (q (w 0x24dc357849b0d46 0x3a7e4768e9f06d6 0x3a7a744c1031d11 0x23b435188bb1d62) (w 0x1d0c4cc8e2c9d3f 0x28745078ea68e87 0x2242716c9bb0d5a 0x3134333823b0532)) (q (w 0x37f428a83451cbe 0x9fc38f8a1d0376 0x235471686b11266 0x126c3a18359013a) (w 0x80c0fe8a6a8937 0x37f2716c2450496 0x3ac424d4ea39896 0x22ec4768c1b1d3e)))) (q (q (q (w 0x1abc64b449b8d46 0xabc447892b1202 0x155c7454e9f926a 0x5a40ac892710d2) (w 0xd62753c903125a 0xabc4998ea70e86 0x1ac464b435991aa 0x240474f893706b2)) (q (w 0x24d4157888f1256 0x1f94632435991aa 0x1abc49a880b190e 0x3a8c0dd47439b06) (w 0x28747378363069e 0x235449a82af1376 0x312c25883f298cb 0x14541a2814b1cbe))) (q (q (w 0x12c60dd80f51bfa 0x23547518bc71ba5 0x27cc365835506c6 0x3a9c25886f10de6) (w 0xabc63286b11266 0x1d0c49b809d126a 0xd64126893111aa 0x23b460d849b1176)) (q (w 0x13bc2b943598d46 0x12c619e83868937 0x93454746a39122 0x2a3e54f89e68e87) (w 0x2a7a60dca9f0b09 0x31962c185850abe 0x1d0a643c6ff0b19 0x196431e4e6f854a))))) (q (q (q (q (w 0x19663d681e50b1a 0x1b1274fca1d1a99 0x2dc2751c099012a 0x17c2974b718d72) (w 0x3aa622d85829d4f 0x6ea758c2991265 0x1b1432c4eb3937a 0x3ade1a28e5e9d6b)) (q (w 0x37024e0c9c104fd 0x1e2c27b4eb98a76 0x9341a944f78dfa 0x1e2e15f8b548dfb) (w 0xffc1da843f0861 0x399a1dac7650eb6 0x14ec5694ebb8b16 0x342c174887e9d7b))) (q (q (w 0x3b066938e609d7f 0x23b2761c0931045 0x2a342ff4e659cca 0xbac1884ec59646) (w 0x340c5a94ec785ca 0x155c2c14ec99b82 0x3b3604e89c69d97 0xfdc5454ecf8df2)) (q (w 0x3b461088d369517 0xc52769ca9f0b01 0xa0c0dc81fb01ea 0x157455f8c649dab) (w 0x2ad61268ab49daf 0xb940f78033061d 0x14ec4ce8e3c8067 0xa5c448430f8d66)))) (q (q (q (w 0x26761ac832d0666 0x26741c3829d1cf1 0x17841498b54933b 0x195c43c4ed9866e) (w 0x3b762378a789db7 0x251a15ccb490571 0x267c2bc4b498a76 0x3b861d885ca9dbf)) (q (w 0x1b8e36086e302d5 0x11ec0b586e50ef5 0xe3c262416b8192 0x31c15c46e58716) (w 0x281c5ac42b983ae 0xedc5394a078216 0x25c04d86e294e7 0x137c21f8a049dc7))) (q (q (w 0x17844714a058766 0xfb40294ee591be 0x111422188309dcf 0x1784222882c9dd3) (w 0x15d426c8c4d1dd2 0x11bc5fd4eeb8aee 0x17962f28df29ddb 0x22c2777c6b112a1)) (q (w 0x12d46fe48b18a76 0x1a2c2548db29de3 0x35526d9c5e11ad2 0x4c6ee4ef381fa) (w 0x39c3ad4ddd83f2 0x1e5425c852a9deb 0x5c009817c8973 0x101c04c8d5882fb)))))))))) (q (q (q (q (q (w 0x14b462f84750922 0x28dc1e986f90a56 0x2c8c5c286ad15c6 0x2c526acc15b0a7a) (w 0x12e657189bb0972 0x269a65ac9651969 0x24c4194ef79dd2 0x3bee0ed83109df3)) (q (w 0x328a77ec00d0026 0x14ec4124eff81ea 0x21dc0ad89429e03 0x319e63383149e07) (w 0x12e2782c6f918bd 0x5a458a4f0782d2 0x8144f48c9c9e13 0x1ab407a8c6693d3))) (q (q (w 0xa945c54c6794ae 0x3c361268b3c9e17 0x19da787c2171a6d 0x9fa788c5a30b3e) (w 0x17843454f13869e 0x249c08588d69e2b 0x3c660b187509e2f 0x1a94354840f17b5)) (q (w 0xe641c985c297b7 0x3c766ca8b549e37 0x24d24eec17113b9 0x223c49388691ab2) (w 0x52a6acc9011256 0x5c7024f1f824a 0xba40904e05801a 0x2400581829e43)))) (q (q (q (w 0x3c960b488ce9e47 0x3bf2793c05302a1 0x77c77d4efd8242 0x3ca629d8f069df7) (w 0x88253fca7f12ed 0x3cae1cc800f0726 0xa0a086c6dd0219 0x361236ec1d503a6)) (q (w 0x19ba197c32f057e 0x2262796c38b071a 0x18b2797c17102da 0x29a41834f319792) (w 0x2d761db8b5c94d3 0x126a799c1fb1905 0x199c344449b887e 0x8142dc4f35867e))) (q (q (w 0x129c25781488b73 0x21ec27088689e6f 0x3400b87789e73 0x5c3ba4f3b8026) (w 0x27fa79ec013001a 0x3cfe453895f1236 0xfea7a0c53b1281 0x28941954f438cae)) (q (w 0x3d163338686944b 0x27227a3c4690ea1 0x6ac2954f499332 0x14ba0d5c46f16c2) (w 0x37721fec16707fa 0x7044314f4b84da 0x164e10285929e9b 0x1e5a7a7c159036d))))) (q (q (w 0xd143cc4f059e0a 0xfdc0ad876c9ea3 0x2740e08de29ea7 0x23fa7aac8ef10d6) (w 0x3d5e47b88fb1b4a 0x20527acc2991b25 0x251a7adc1c1038e 0x23fc4bb887b18b6)) (q (w 0x3d7e2328a4a9ebb 0x21ec7b0c15914bd 0x2cbc63e4f6391fe 0x317c7aa4c7d934e) (w 0x1ecb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,1425454),(22,130868802688602808906743815),(25,57128534202868601499861136),(28,101167351849095),(38,7969898747490334834823),(42,1049431082355728518),(44,247617326743437667335059800093),(58,16616688715103144019930474951534026758),(59,703177750965524787600633831443),(66,66498447197157976588845200),(70,10035389081662049624071),(80,11678122127),(81,117659959230615),(87,900812294048522374),(94,3579078221850168524822),(102,995414277253963912),(103,990895282651816076),(114,25942769225118331704186684376394212782683042488326),(115,15089733908563463725062),(116,3122240455364105195389349438561857214248787978),(127,25577393810342749760629556947743772732714110763015),(134,118477903405421912725274630),(144,1026919683100868776),(145,13577312604388663763017),(149,82209907469565501607387150),(154,12349513907),(155,102266796662930),(166,534854176828931903333271257224),(170,123615100178949695544115210),(174,13651113095330943262770),(181,282277532887434866873424109578),(189,107214867234971),(190,68916815309192502525001883),(191,119859250954395),(192,3383607),(213,856757874586225719177231654945),(217,31133086873864435642056721),(232,80273610948643),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(255,2089335797133173826439968242941962),(261,940939013525417476616874319901),(262,10847144907794660253702),(263,10847144912192706764806),(265,1044962122311000233),(272,8523413684433464967302),(273,1035923583082487942),(274,1035927981128999046),(277,499769),(297,10994520702001000833034),(298,10994736874783114616842),(299,10994736881380184383498),(303,1053944579064430763),(304,1053937981860438154),(305,8633913992245169733770),(314,1085496168627699916),(323,8412557566959477219471),(333,1121515068766748853),(345,9187568545176003158217),(346,11289668611578937106450),(347,11289920813158069854226),(348,282270278373146871828672757766),(356,851282596369686674),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(360,1089973376620322962),(368,127243722429311588778786836),(391,29319808829425378581020689),(407,1094492919233421465),(412,100616656593031),(421,4722884453457749278807),(422,157786026164253),(428,117660227911766),(461,14794739153262386675778),(474,555396320233986056471815510634630354583562),(479,12027736550504451858438),(483,8966176093294126874824),(484,126457260597382),(490,13208332681419164295238),(492,1040450275608510665),(505,134706416484541),(506,2028392006581302911773276692037642),(509,576524531696156754),(510,1558304301049856011),(511,12175328519691929477130),(520,133605024809046),(525,3189163109895777463400785740506826188129484806),(526,111611974123661),(532,85220741349398),(549,968382784086392978),(550,2292182181531633852519286414000145),(556,5050926655077383331691285249196232),(560,131956429430928),(561,13577380165530571079783),(571,12470404365078758055954),(572,9150666051479267508390),(573,12470512453668838203410),(576,1094477526137757862),(579,1089990970954121427),(580,981902380739747986),(581,1089988771796639890),(582,1089990970819895442),(589,12987084355170791555145),(590,124523639479311455545344020),(600,16711647413),(601,136904768684201),(604,38689205310399632579493914),(607,12618090910408166268998),(611,3984933613069542883357),(612,119861331779735),(635,2434136767347830231678982132613144),(637,9187505488733838868674),(638,8412692696941886718105),(647,75263159416390583672053896),(651,4169450602750334468113),(680,2028478672963555933725056765018140),(684,8412710713539151020189),(689,123160135155868),(690,1121523863249158325),(701,34156102444244795325546528),(710,194620672491619),(711,194621209362531),(712,194621209395299),(713,108203104088588605979025455),(714,1711434386572542012),(715,16242229475),(716,16242262243),(727,1040449725516931207),(732,13208337187767973240879),(747,2454431560583041301546289728946210),(750,13282160193960348811304),(751,891425031574052344718489354278),(754,75264229494203686082412640),(757,1080992019110232232),(758,74962293209726508034818248),(759,1117024664621220008),(761,238054401114138),(780,13429734148749316948012),(783,131957302050988),(784,130307833176236),(787,4169446102999602266200),(795,70428452356703584194584726),(805,134704335896755),(812,549957784193497929607120731413282958934050),(817,36272091640008663909163026),(818,9187573055923462799573),(821,136355885498580),(822,134706416484532),(823,333304857480085518),(826,15200662114420969373776),(832,3948013076934067175438),(838,136904298651801),(849,9187442422393251102806),(854,3539072),(861,14351864145614343323654),(862,173174826385422),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,3481969),(871,157783073013774),(872,3547451),(873,3383424),(874,247605237042488134778759692312),(876,3514641),(877,3547409),(878,166029410197518),(880,3449113),(881,1825580289944514897476308764278790),(882,188022327369750),(884,3416349),(885,846771848238809236),(886,3547421),(887,3383583),(891,576510782230208526),(892,3547423),(893,247606446115881701997610811420),(894,11585037196439035723823),(895,3187043),(896,1288077325875019790),(897,1860043276859138070),(899,183624683593798),(901,3350823),(902,3219755),(903,3219795),(906,2213875024314650247182),(907,4169446089802912227342),(910,211690075355004942),(912,38689795660247136815333390),(915,122105824837159730362515490),(916,14647165200672710262850),(917,2810167),(918,14020070494803673833564),(919,3800281511003225972778),(922,3547447),(924,8855450584058294853776),(926,8412728728487684751513),(927,2580608),(928,576514083986341917),(929,4722848401019082522671),(931,13872496542762679066649),(932,1116992770998689846),(933,3350845),(934,80273610948675),(935,3285357),(936,2028448957264014187361744988487686),(937,282276323961615250046836957202),(938,14942313105852063088706),(939,80273610948709),(940,1035908187906162790),(941,15052993570294320398402),(943,1089951383434608754),(944,4169401058206564081678),(947,3023183),(949,2744631),(950,508947441970790417),(951,3514703),(953,3187027),(954,1080944184179867760),(956,702641815480746012),(958,1116972981198831736),(959,1040456870933225647),(960,2066283061724913541134),(961,3449175),(963,3514711),(965,73450729872625577655386280),(966,3383643),(967,2842911),(970,3514715),(972,1121523864993988761),(973,1053922586415644778),(975,316949224306288729607203422240),(976,299615645461932312132019552281),(978,3023201),(979,15705358563),(981,68010231737543660301041803),(984,3383655),(985,35063091988392191935791142),(986,3449191),(987,3481959),(988,596757225045801650684908077250),(991,916177787583101432530488442964),(993,3383659),(994,3984978645767281827854),(995,3481963),(997,123709554401361),(998,3210003717241516040217),(999,2271899778577775247328590166507564),(1000,53332421574688),(1004,136901748301977),(1005,282280555275775397087943393298),(1006,16711647415),(1008,596758131887771846590951170242),(1009,35063091961341453690814502),(1010,3449203),(1011,1544798451580682290),(1012,136901546647641),(1013,53332421509152),(1015,8117508747569197695121),(1016,13872496542763753201752),(1017,122408203798455938494070850),(1018,4722776358269995270214),(1019,12322906983029065572432),(1021,576522881891795004),(1022,1035943925054292115),(1026,1026942225639629000),(1027,1080992019110232231),(1028,70376529690716),(1029,3440768),(1030,3473536),(1031,4722884446860478177302),(1032,1657386792460812385),(1036,14462706768234112671750),(1037,1540347081171599447),(1053,684627416971264024),(1070,2842959),(1071,1288059731944095769),(1086,1117015867454570701),(1087,616567288431679170616388649127),(1089,819735405792378934),(1091,837768498281513018),(1093,67707741613836820512219153),(1094,1414180314733232157),(1096,963869287847886934),(1098,981864992377716826),(1100,1008886590141939808),(1102,70376328355920),(1104,614091105900292577526392914120),(1106,1558304301049856026),(1108,1558304301049856059),(1110,34758831188952051053969430),(1112,576524530488139836),(1114,1121529362955043000),(1116,134706416525492),(1118,1121528813870399686),(1119,9187568547375093317812),(1121,66498926812511039862808716),(1160,2842752),(1215,1094495120404390089),(1216,196819561537603),(1217,196819561537571),(1218,1026942225639678146),(1219,576527280341049424),(1220,2941231),(1221,9150621011627119288416),(1222,9150666047626010296409),(1223,1288079525166710806),(1224,3449209),(1225,3088753),(1226,1008908577555570715),(1227,1094503917638443206),(1228,3481903),(1229,1035947773545725979),(1230,963872585375948886),(1231,194065949966350),(1232,3088695),(1233,576527280542253112),(1234,2891904),(1235,576514084523606048),(1236,2892091),(1237,8855473062466563088465),(1238,4722884455657577693222),(1239,3088512),(1240,74962256293719262832951494),(1241,1026940026280878283),(1242,13577380161131920498705),(1243,70376328331344),(1244,1360143716006092842),(1245,3506304),(1246,2351232),(1247,576491542320398358),(1248,157783073046542),(1249,101167351095319),(1250,12987016787981636935697),(1251,1288079525166710798),(1252,1360145915297783822),(1253,1711434386102509621),(1254,1657391190910009385),(1255,118211527385238),(1256,7933005284633293947047),(1257,4464621031426389377080),(1258,166578159304718),(1259,1288082823433101326),(1260,837771247731761298),(1261,1121520012542247048),(1262,7896048723000072126550),(1263,3514721),(1264,3481935),(1265,70374113460238),(1266,93693927983656080322551830),(1267,132506252411081),(1268,3800421136335905349646),(1269,10589007612394074669088),(1270,707150362641645626),(1271,316941969902793790644325449754),(1272,2842939),(1273,3416379),(1274,2580767),(1275,3121499),(1276,103916332548252),(1277,102266930888860),(1278,10884029409635961733186),(1279,2028448957264014187371642338213922),(1280,1292563883072208918),(1281,3247018808625516978190),(1282,4722803379867155169302),(1283,3209985700644520198170),(1284,8486326530506415587462),(1285,2482304),(1286,70371898605582),(1287,3547439),(1288,238047421841422),(1289,188569398591502),(1290,2810191),(1291,1040432131183337622),(1292,9150593984536427307062),(1293,3416445),(1294,3514655),(1295,1121530462063755417),(1296,9187573042176412975271),(1297,136905573728425),(1298,297135834677144667480610062360),(1299,963874229877948462),(1300,7932924192900087103622),(1301,14315123807345938333762),(1302,14430003350),(1303,18136064257745605194104854),(1304,3383631),(1305,2892111),(1306,194069171585038),(1307,3416411),(1308,2842967),(1309,34760011924706101771681818),(1310,157785287868430),(1311,16644833409),(1312,2941271),(1313,131951596937240),(1314,8929260079443331440723),(1315,121508719665298),(1316,15503745190),(1317,576519582350270546),(1318,13208413754460270542886),(1319,118211594469399),(1320,116560246309013),(1321,1008926173768187931),(1322,1035930179346415643),(1323,70370891841550),(1324,16711983288),(1325,222108463186019),(1326,123159933321309),(1327,11585037195888474431514),(1328,1116994424628682904),(1329,118761685803158),(1330,8486484158686758821927),(1331,229255355785245),(1332,16624574905800796888285198),(1333,16616688732438838669006218255830958086),(1334,1121528814205796553),(1335,2170465435547780508135207559380998),(1336,15533207919153485086776),(1337,13208332681419566800943),(1338,3416435),(1339,614085967227338116651662868536),(1340,1666398390298755122),(1341,4685796227187843842207020426387478),(1342,10551947485560669921312),(1343,9150639005139001606187),(1344,3121467),(1345,14020102020550485614621),(1346,13651108582383788974135),(1347,68916704763853643288092819),(1348,11585073225236054728730),(1349,13355929156955450859567),(1350,3416427),(1351,75264524628598617919791298),(1352,1396163716999209010),(1353,1711429987989159996),(1354,202317723689040),(1355,68917073748282960992985282),(1356,118211594215559),(1357,8412710712439907877058),(1358,8412728726839155589314),(1359,9187505493132019597506),(1360,68916926151810173283926151),(1361,35063091988392191936053318),(1362,8412728729038447247554),(1363,113643749955257344492765209),(1364,136903694680169),(1365,75264635363109006095352008),(1366,136903694680233),(1367,1914089222441615402),(1368,111225898279994892151971879),(1369,233649375363086),(1370,3947873480190233624590),(1371,779209057533853835),(1372,123709555384531),(1373,1013428677844312214),(1374,1116996073896181912),(1375,8892357587952331268290),(1376,990895283725639828),(1377,15101264077),(1378,1117016417008984216),(1379,136905573728361),(1380,7261870236196289693586831184281622),(1381,12617965737),(1382,1507501),(1383,15101296841),(1384,119311374540934),(1385,1585329197751697440),(1386,136905573990569),(1387,819750799357165583),(1388,1288077324331466777),(1389,828762948898046099),(1390,3394610777814538125334),(1391,123709823754385),(1392,66528171720760),(1393,576514084792107040),(1394,576511335945879578),(1395,8892357587952868188354),(1396,53332421574681),(1397,247615514018863101733507317766),(1398,3948017612971300880406),(1399,1121520016703504534),(1400,3209985700644520198158),(1401,16443179189),(1402,4169401060405654667278),(1403,1630365194696540234),(1404,2028466291749516060052333485178886),(1405,62129588469840),(1406,8412728726838417309849),(1407,190222692999197),(1408,8892384613399460028624),(1409,1288061931168702486),(1410,702645114417455128),(1411,1558298803491651610),(1412,70371898556442),(1413,118211594018951),(1414,900821639964467334),(1415,1544765462205054998),(1416,2744448),(1417,70373710807054),(1418,70370891874326),(1419,576510782230208534),(1420,70370891841553),(1421,1657386792527921249),(1422,12987084355170791399456),(1423,106390195037559124419411993),(1424,126455515504774),(1425,3408000),(1426,576493741612023834),(1427,3121280),(1428,70376529690684),(1429,14757656497436332810258),(1430,576509136654090262),(1431,576514084523212829),(1432,1089990971155439762),(1433,12550865053),(1434,6789090952341408063623),(1435,576509136654090295),(1436,15827882929327318499357),(1437,15200693644017212915800),(1438,576493191252230170),(1439,8486475169637500256450),(1440,4722911466257004249113),(1441,8006855317920656318642),(1442,576520132105822237),(1443,118761685926023),(1444,1117012562409168989),(1445,38689795660256485415583761),(1446,1950088878576943126),(1447,616567892894588977933727752392),(1448,1121520017039089872),(1449,544999334170386520),(1450,8486331036855090659496),(1451,1540287703315832914),(1452,1288077325875019802),(1453,576527279736946744),(1454,13208413754460270772311),(1455,8486475169636829118547),(1456,12618090910408166268950),(1457,100617260703910),(1458,1562782060006162458),(1459,1121523315976364201),(1460,130873009199294454394380330),(1461,8560329705974331408578),(1462,9187523509179930837204),(1463,27808651491856697866321945),(1464,202317723664481),(1465,15200693630821462573088),(1466,576522881220706336),(1467,118761685827607),(1468,38689906390257224972197917),(1469,136355549880537),(1470,1558296054712582203),(1471,123709823844433),(1472,299616854756740847033538379810),(1473,38689205310393584393125905),(1474,576514084792041504),(1475,70375925571613),(1476,7969844721339317035158),(1477,576493741612089370),(1478,12765561280206010277917),(1479,576519582283071558),(1480,4722780864068645773341),(1481,15101239504),(1482,101716369547318),(1483,1418704259151265852),(1484,1121528814205984976),(1485,7969961822627082592394),(1486,157232310468625),(1487,4722852921662146830365),(1488,136905573990583),(1489,123709555384477),(1490,10551947470165225160721),(1491,1013428126947156118),(1492,576519582283071502),(1493,2028456387322249135360833805762570),(1494,123708816728209),(1495,1661898639029403708),(1496,12507189738243388162054),(1497,977351494393888800),(1498,14020102016151365050397),(1499,136904768422069),(1500,127000640020519),(1501,75264524655623515829674192),(1502,360328654267564049),(1503,1288079527045734425),(1504,4722875448457517555741),(1505,1558304301117038618),(1506,1040450275608289415),(1507,1540153),(1508,299615645683329272013247643682),(1509,7342218522535402225678),(1510,1855553422805008464),(1511,1089975025887764626),(1512,1932092624492707862),(1513,15089733922307694616582),(1514,1089990971021205705),(1515,247615514129584100224161562642),(1516,1540279456911474713),(1517,517250467720795867750913541548476402827330),(1518,14942272563556993163270),(1519,14020034461607131578397),(1520,16712007861),(1521,576524531562012732),(1522,70370891874321),(1523,1288077323928805393),(1524,576517382991380494),(1525,279807395206457740615961870370),(1526,1080965077316993168),(1527,1507389),(1528,1950108670390321181),(1529,576508583206920206),(1530,118761684885527),(1531,136904298954965),(1532,8412728729037172129949),(1533,190221619183645),(1534,819754099772031030),(1535,73148498570860252624249006),(1536,12617965721),(1537,102816619405465),(1538,544757697290793402271456731276),(1539,9187568547375831818456),(1540,62128917282904),(1541,7627077366491404415415201427030088),(1542,981904030141407378),(1543,8412566572510404124811),(1544,896308694488260742),(1545,8597155617034575487126),(1546,576519582350270523),(1547,1666466566462398514),(1548,1657391190909780009),(1549,9187505493131415617730),(1550,14020102020550821240924),(1551,104580053358429769665429575),(1552,8929206035155875692742),(1553,1085494518957662409),(1554,616566986015765833424005963970),(1555,1012735900393173226457181380626),(1556,8892357587952868163778),(1557,1630361895557619754),(1558,8560329705972183711912),(1559,8929264583050610270409),(1560,8929061901822569136274),(1561,8892384612849704247497),(1562,68917073743777711762456721),(1563,12617949337),(1564,16711983320),(1565,12147990681),(1566,12349513885),(1567,8560329705974532849858),(1568,75264561580636860640370904),(1569,1121529364297220297),(1570,851280396406726710),(1571,9187568538578664751284),(1572,15532703509397612847192),(1573,16711647385),(1574,136904768684185),(1575,708183912710852062710532808718),(1576,7708187197865382494993946401013840),(1577,70376328355937),(1578,851283146125410358),(1579,66498447057536491931697290),(1580,100063209406518),(1581,11585037213481465929757),(1582,1008923974476701785),(1583,1288079523354746894),(1584,34156102421708652494954522),(1585,166037463359502),(1586,9187505493131415535773),(1587,6789226048228822351886),(1588,73148055835491134084399250),(1589,873796744135131270),(1590,14020102020550418202669),(1591,1035946125889290383),(1592,1035946125889290374),(1593,1040432681274695830),(1594,7158124910807975280774),(1595,1008926719497068587),(1596,69823878766432928203858114),(1597,599232499111764944048062873734),(1598,5756032739718975914016),(1599,15369437304),(1600,1878064824006098994),(1601,70371898638374),(1602,11437499272096421175334),(1603,213862125977699),(1604,128107534688406),(1605,166029410222097),(1606,127008760782983),(1607,8929305058264664907793),(1608,8486511180284925698087),(1609,1121528813870399654),(1610,166037463359530),(1611,2596396037224723877487777549729826),(1612,14020102020550821240892),(1613,2068969203979630533421375311396870),(1614,1504258906229702670),(1615,1657395039200673809),(1616,576486593645559822),(1617,70371898556438),(1618,576517380843626510),(1619,1008885488952279121),(1620,1540279456911474743),(1621,1080966175620202523),(1622,1504264404458881038),(1623,6862729280155688550424),(1624,163425616307353245215308726278),(1625,133052651946000),(1626,1089970077414260850),(1627,125356406595719),(1628,8412589094907325833362),(1629,190770636734478),(1630,56826413423925238221193362),(1631,202865264640014),(1632,4722875448457517211662),(1633,824256600088977543),(1634,8080646800015084404883),(1635,1040455773099180166),(1636,1094503917571063974),(1637,127008760971335),(1638,12987084350772745011232),(1639,9150287705671201398812),(1640,9150566928848098377817),(1641,8264979100320718872634),(1642,282281160255261575416230772770),(1643,1504261105521393734),(1644,1504261105521393678),(1645,72543851193614399494652048),(1646,72543703619657961527541904),(1647,1013422628717961364),(1648,8966153565944704819334),(1649,968374537145409671),(1650,1121524962492252266),(1651,12987084341976047550481),(1652,123709689503900),(1653,1116971880478941265),(1654,1089999760805240938),(1655,1089950282781990928),(1656,1089990964712218714),(1657,1013429777423040668),(1658,56826413423925238221193367),(1659,8486321992267675230262),(1660,12550865077),(1661,107214464737452),(1662,15101198425),(1663,123709823754381),(1664,121510666248348),(1665,15100256345),(1666,7969961829223346929810),(1667,1044962120163614886),(1668,8412728724089973784721),(1669,9187577558973266985127),(1670,576519582350270490),(1671,599232500292505206097327055048),(1672,1117024664621359272),(1673,13355951674954057474095),(1674,1855553422804975633),(1675,136901480038566),(1676,9150422813659485626426),(1677,9150548930945954291766),(1678,118761685573767),(1679,1117024664621293736),(1680,74959009283906837427200087),(1681,136904768684215),(1682,1121514518809747640),(1683,1117015867252736089),(1684,75264635309063060177043639),(1685,131955691233424),(1686,1103483076057931942),(1687,9039854957905986379926),(1688,6752183951195412414550),(1689,8302021236950171861131),(1690,8634085116382599127127),(1691,8929061902373466046630),(1692,941344690761965702),(1693,7969961814928823361671),(1694,8892357587951592947865),(1695,8929075413172348158121),(1696,851281496925184150),(1697,8560298174177856389209),(1698,534855083523247080756565164176),(1699,132503366434870),(1700,1080963972637270070),(1701,819740898048262171),(1702,157233317101590),(1703,100067638911030),(1704,8412728725739174199490),(1705,7969822201690302128264),(1706,157233317150742),(1707,157233317150746),(1708,4908882930624119978442833445380128),(1709,599232499111751435999570624679),(1710,4908912633630383511871285630451880),(1711,136903225057464),(1712,75264635363083714307678375),(1713,68915413320611904489668742),(1714,75264635363083714307678358),(1715,8929061902373466046633),(1716,1121530463808970936),(1717,9187523484988258820246),(1718,14020070494802264154141),(1719,9150675058121249792105),(1720,8412526041763293757582),(1721,125356406595726),(1722,1035953270701809766),(1723,1035929631403139174),(1724,1116991675178483832),(1725,101717107925112),(1726,4169446099150707097617),(1727,1062225701984066208323351543830),(1728,68457838230968079924351673676014616610),(1729,1089988765688963158),(1730,968375087236792473),(1731,13651113095330339184727),(1732,68917073748281861346967709),(1733,13577380165530571038737),(1734,122105197404640455812202525),(1735,136355684065397),(1736,9150675030637351862389),(1737,124806650757288),(1738,8412557571359201657000),(1739,564559297457987292910505246854),(1740,8412526040113757872262),(1741,134706416476340),(1742,1089950282312196177),(1743,1090003059340124272),(1744,1117012564825276509),(1745,1089990967061004381),(1746,113643749955257346237980728),(1747,106390195001530327400448017),(1748,1026923531660058769),(1749,842270998262947987),(1750,136904768413785),(1751,8412710711340798935190),(1752,103367622207080622914215958),(1753,75264524642088524738650291),(1754,824254950485901447),(1755,508965587939459089),(1756,968375087236792467),(1757,1040432681274720431),(1758,69823878640316744065187990),(1759,4464634545523806363673),(1760,66528171753532),(1761,183632468164622),(1762,9187568547372878717108),(1763,75264561580611019096883369),(1764,1612345298024849446),(1765,1121529363692978356),(1766,1121529363625836713),(1767,1013428675763576985),(1768,511804786775567017320404041085301027045410),(1769,11437499272096421175318),(1770,810742502202212376),(1771,1053941280395296874),(1772,576510784042172430),(1773,576510784042172433),(1774,1026919682631098536),(1775,1360145915297783825),(1776,119857236893723),(1777,10552519480646496944142),(1778,65892212818886506490101774),(1779,75264524642109965081100456),(1780,576519580135317518),(1781,8486484121854260568154),(1782,1008926170479853643),(1783,117657945169943),(1784,8633913996085943459883),(1785,1008905284121591904),(1786,684626314707345437),(1787,544988887132012576),(1788,837755298705260571),(1789,963872585039691799),(1790,117659959230487),(1791,8486186851289478258711),(1792,123154966257689),(1793,3357573159634495340558),(1794,8412526040113757683728),(1795,1035926881885814886),(1796,166033436925999),(1797,70126220951343372099403927),(1798,3948013091778682159121),(1799,576519580135317521),(1800,194066956681238),(1801,4169401060402902859798),(1802,3473521),(1803,183623408468015),(1804,1396163716999208998),(1805,1288061932712206361),(1806,6124994650490130194503),(1807,20267261990),(1808,14905496164052754554914),(1809,136904701575337),(1810,25841073651734),(1811,136355885498585),(1812,554663031879285610749623435409),(1813,411077715929216198275269310286771806912522),(1814,2028404386284037923464322595741730),(1815,100953940049925980071526414),(1816,91282533493058972573622286),(1817,8302012226449093894172),(1818,8302030247994227081244),(1819,7584178193),(1820,27808651491857247890653210),(1821,1288055334098911249),(1822,10551947470166701637649),(1823,576527280542384184),(1824,14942313113000029519938),(1825,114852122309488921834651681),(1826,15052993577442286829634),(1827,222109000056931),(1828,91284746525816695866867752),(1829,10847144907794660253719),(1830,9150666052579115155622),(1831,1117024664487215270),(1832,123617129618052973334986786),(1833,8215316762598689769444536159371330),(1834,121198982830933380784816194),(1835,1914089222441812010),(1836,12987016787981838319633),(1837,940899114361949886706298396758),(1838,14351864159359312551942),(1839,1121530462734844057),(1840,576522881220673568),(1841,127008760971369),(1842,963872585308356635),(1843,62129588420650),(1844,68917073725759463754014865),(1845,8412728726287990104209),(1846,8412728714190879137937),(1847,6604510897968222003247),(1848,576514084791648273),(1849,1396207697397170198),(1850,1396207703839662130),(1851,117659489140822),(1852,963874235381686358),(1853,7896039728446342111318),(1854,41210631956251515439571128432574267536),(1855,1103485825038254236),(1856,3022961),(1857,136905506881717),(1858,963866538062061654),(1859,8412728726289198366865),(1860,14351864157160289263626),(1861,9187564041576979857602),(1862,8117544790661948219532),(1863,8412728728487013326993),(1864,4722884429816101527578),(1865,13872496542763753201720),(1866,238046415110161),(1867,4722875442960026304529),(1868,1288059732145324039),(1869,29058523174),(1870,8590319654),(1871,235848398487574),(1872,11437526291494759424041),(1873,14942159963120948363279),(1874,1360145915297783846),(1875,12765556771654822125579),(1876,132506252443793),(1877,767614100285683728870908674075),(1878,1657395039200698472),(1879,133605024940118),(1880,117659354923094),(1881,70370489188366),(1882,276877924064535709366595629264373272119742924759056390),(1883,136905574064281),(1884,544998783340732476),(1885,517976086736068650),(1886,1585329197751689248),(1887,616567288431679170616388640935),(1888,614085967227338116651125841952),(1889,963849490866233359),(1890,576519582752784426),(1891,103916131229862),(1892,68006541987869515066433596),(1893,123709756670109),(1894,1288079525166833696),(1895,1950108670390296608),(1896,73146875104243433854066857),(1897,9187505493132220924098),(1898,747802228713698135723328405518),(1899,75264524628598619060584605),(1900,9187564044322940010664),(1901,1089956879851757596),(1902,13651135613328006242354),(1903,38689205292379183064989710),(1904,127558852329543),(1905,222849156487367541195838472207),(1906,9187527987483609186358),(1907,1049431081818857606),(1908,131951059804241),(1909,7140024720871677947675960406671392),(1910,1558308699096408093),(1911,131956428775520),(1912,100065759387671),(1913,1288077325338148889),(1914,2028448957264014187361745726824454),(1915,8855085744102180585504),(1916,1089950282311655439),(1917,7158165463545855164550),(1918,564559297605610791693488291986),(1919,83021718216736),(1920,981863890114289680),(1921,1080983767806246939),(1922,1562799100624347150),(1923,38689205310399632579715104),(1924,576510784042172438),(1925,806214706070511642),(1926,4722848400468722704410),(1927,73148535320217816925634729),(1928,1693423836756484184),(1929,11142108172536586133518),(1930,1121528813870317752),(1931,981902378725490711),(1932,16617195854582279560451134473835200518),(1933,15571148995),(1934,569521333742904006832356163752),(1935,534854781291855219797137703046),(1936,1103507265045233832),(1937,119859250946183),(1938,837769592356388891),(1939,534850550051423518200243028102),(1940,4722803382067118170144),(1941,127006680727726),(1942,36835787227150),(1943,8264983604474263158880),(1944,61147084254151043250624084243110068258),(1945,91817811238954),(1946,1121529912375025817),(1947,995412625906122888),(1948,9150548916648612143132),(1949,8412526040113757782044),(1950,8855464075063215849584),(1951,594245071879327059109264850984),(1952,1053962166686457949),(1953,576527280475226194),(1954,1121529913448792245),(1955,156546505898354161178027518096747805097990),(1956,1914088669464354830),(1957,125356406562984),(1958,837755299107913761),(1959,1288061931168702478),(1960,136904768675993),(1961,4169446095848414093329),(1962,86446239720617422464172079),(1963,7626800101776549144912080545464376),(1964,132506386333864),(1965,85771571437601),(1966,777501306706093033125370069039),(1967,950329897300754523),(1968,1414189110826229789),(1969,94909827262564250803855407),(1970,5801308944722312600155028415815694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ca7b3c1c7103d 0x1c5a7b4c8fb049a 0x3dae4138ca70126 0x2bfa7b6ce37104d) (w 0x2da43564f6f9e0a 0x3bf27b9c24d1ee3 0x361277ec1f9002e 0xa8a0a6c117029a)) (q (w 0x378a7bac1ef03e6 0x7045814f77937a 0x3d967b288629ef3 0x352c4674f7b9bc6) (w 0x21a444588229a97 0x6fc436488b9266 0x329c3588be89efb 0x3dfe4a88929129a))) (q (q (w 0x12e67838df90971 0x334c29e8e3d1029 0x12e64dd84b9143a 0xc3a669c0f51ef1) (w 0x71c05e430f838e 0x2fc24b86629f03 0x22345fd820b0d52 0x27cc51b8a1b031a)) (q (w 0x6fc62f86f10dd2 0x210205fc36d011e 0x35e224bc8491d9a 0xa5c14e8663865a) (w 0x3444a4f83870e 0x37527c2c0170026 0x7144098f87852e 0x70441b4f89838e)))) (q (q (q (w 0x258479e4f8b838a 0x7ec07a8e249e7b 0x25b27c7c3131f1b 0x3b344124f91876e) (w 0x74c64d4f93903e 0x326e31682810bb6 0x3e5647d8ecd1285 0x23fa3d0c7a11935)) (q (w 0x3e127cbc94702d2 0x13cc47f4f85927a 0x334424b8ecd1f33 0x20d427988129f37) (w 0x3e762ba8577088a 0x313e37c86db189d 0x20527cfc82b1c09 0x37d66fa8837039e))) (q (q (w 0x3d927d0c9a51f39 0x29745714f65813a 0x3e667cc88409f47 0x15d27d2c54b10f5) (w 0x23c0dc4fa78a76 0x3eae2a588769f53 0x3e72767cecf0f51 0xa8479e4fad8a76)) (q (w 0x3f47d44faf852e 0x2b6404788129f63 0x38ec4114fb3836e 0x8ec2408dc49f6b) (w 0x120619981ef0462 0x26327dbcebf0629 0x15a42ba85770886 0x71c0e288129f73))))) (q (q (q (q (w 0x25ec2bd89769f77 0x3ef604988248af7 0x34da7dfcae11969 0x3ef42194fc19d8e) (w 0x360c3544fbd8a5a 0x1e3c5e14fc3926e 0x12bc078478f836e 0x47a7e2c19f034a)) (q (w 0x2d541888313043e 0x3f2663f81209f8f 0x3f2e1c0837f1969 0x264440486250ced) (w 0x7146514fcd9016 0x3e127e8c0fd1f9f 0x3b7a7e9c38106fe 0x250a7eac09d1dd2))) (q (q (w 0x14ec7808f411afa 0x3f5e1db8a029afb 0xa747ecc29f1fa9 0x135c0208c709fb7) (w 0x3b044994fdd862a 0x113c38b4ec18ad2 0xe0c1c34fdf811e 0x3aba7f0c1ed03de)) (q (w 0x3b343788a371786 0x249c47681690a76 0x1a1c28285ea9d5f 0x384a282c3371742) (w 0x14ec56e4fe38a76 0x1ea256ecf85110e 0x3b3c7aa4a119422 0x1ea437c8ecf9eca)))) (q (q (q (w 0x375c1fb8adc9fcb 0x33446734add9f0a 0x339e7ce8fad1e02 0x27cc3ce8b1f1eb9) (w 0x15a452e86f10dde 0x3d540b489ee963f 0x297458f8f9b1eca 0x3d560e281270ad2)) (q (w 0x14ec0b484f313dd 0x106620c807293df 0x3e1444389ef1af1 0xe0437549ef838a) (w 0x2744cf8ce68dd7 0xc4c7c68310933f 0x27477484349ebb 0x18c3d0857a9ecb))) (q (q (w 0x10d42198d7d0716 0x1b347cd81b71f2a 0x3e450786f91462 0x1ea43ce87a301ee) (w 0x2747748ce7133e 0x2e822bdc1c5024e 0x1e8632286511686 0x16f634385bd0ca5)) (q (w 0x2d0e267867f0b85 0x2d0c26585bf1a45 0xc4c68b85bd0c86 0x132c2e645bd8f42) (w 0x2e843438637061a 0x1e842de864f0c8e 0x18de04e8f7a8b7b 0x11e2321c1c51eb9)))))) (q (q (q (q (q (w 0x3d4186899f0542 0x6a2186c1c5024e 0x3ee25a1c38100f6 0x2d0c52e8b1f1d9e) (w 0x12ac25381210532 0x28a41e0851f075a 0x16bc18684d709a6 0xafc163864f0ca2)) (q (w 0x49c2b485bd0c86 0x7147e886911d5e 0x13342e6430d8d1e 0xa5c7b244cd8616) (w 0x1e744d88a310762 0x14d42b08fb90746 0x87c0ed82991686 0x3c40fa84cd062e))) (q (q (w 0x11fc3268f5513de 0x15a41cb8465090a 0x3f443488eaf024e 0xcdc196868f038a) (w 0xa5c56e44cd861a 0x190e0e28127133e 0x170428f84a90ca5 0xc5c26b84d30782)) (q (w 0x3abc0938569099a 0x190c07a81c51fa2 0x1a3c186832d066e 0xa6409044cd8d22) (w 0xc2423c85c50b4e 0xcb419b84cd0c9e 0xa642824309861a 0x2d5415f86471f92)))) (q (q (q (w 0x3abc13c8671066e 0xc240e28fd10d22 0x190c07a8fdc861b 0x9e45aa82bf0ca2) (w 0x7147e886911d5e 0x133618683090d1e 0x3d544f780f10dd5 0x3c8c54c846508fe)) (q (w 0x9e418b8a090016 0x7147e88eaf024e 0xcb432180f50612 0x1a44347830d099a) (w 0xa6414b857a8a0b 0xf0c28f83ad0242 0x194426b84d318e2 0xcb432180f50a0a))) (q (q (w 0xc2418684cd0632 0x49c2b482f90d1e 0x7147e886911d5e 0x16f414e899e8613) (w 0xccc10b831501ea 0x8d43258686861b 0xf0e18983151fba 0xf2426784d91fb1)) (q (w 0x3d408d87a11a4a 0xc34199829d0786 0x2745088ce68787 0xc4c3288fdc8793) (w 0xf0c14e899f01ea 0x3abc1848333061a 0x1a447e881c5024e 0x25dc7ef88348613))))) (q (q (q (q (w 0xc367cc84f3131a 0xa5c1c3837f1ac5 0xc3c14b88228787 0x249c47688911a4e) (w 0x207a266c1270ad2 0x6d4047882502d2 0x1a4c18445058372 0x22547f187748613)) (q (w 0x22f42658d228af7 0x56463045bd8bc2 0x3d47e745c18a96 0x1e860478a568c87) (w 0x3efc6bc48959046 0x27be1c08c0e933f 0xc32504cf6312ed 0x3eaa186c1270ad2))) (q (q (w 0x3712508c5790886 0xcdc1728d5d0bc2 0xcdc18982790fba 0x2a6619b8bec9453) (w 0xcdc18982e50fb9 0x2b7414b8fc895bb 0x19c413c8a291532 0x3712514c3370626)) (q (w 0x283256ec3371ad6 0x190c04e831503f6 0x349c5708934963f 0x13cc4cf4b43926e) (w 0xc6414c8d259af2 0x28a458f8d63865a 0x339a58fc3090c86 0xa5c04e8ee9146a)))) (q (q (q (w 0x1a5426684d70762 0x71409384791b26 0x259c02c887a899b 0x28d647f8923115e) (w 0x23fc4a3830f1069 0x13346388b429afb 0x2c15e80df0632 0x15a46188315062e)) (q (w 0x3f4418486431452 0x249a266cb1f024e 0x2d0e2b48d270fa2 0x3abe1968d41070d) (w 0x147c1d682970241 0x37c26b84d313a2 0x3492167c313059e 0xb3c18c89d1852e))) (q (q (w 0x15a413c83c91d5e 0x190c5148b4303f6 0x49c0e28fd10612 0x25e2266c4cd0d2a) (w 0x28442ba4b4395c2 0x13341868ef69423 0xc243218a29163e 0x3abc167430d838a)) (q (w 0x9e47608569062a 0xc243218a29163e 0xb3e09381c51fa2 0xb3c18c832d13a1) (w 0xc3418486431452 0x25dc7ef897a859f 0x21ca186c8ff106a 0x25ea266cedb0fe2))))))) (q (q (q (q (q (q (w 0x25c44bb8a7f1d76 0x10fc51549d192fa 0x229c4af85470d76 0x2c7e221840d1236) (w 0x3abe1418061036d 0x3aba760ce6112f5 0x26ec3568a1d141e 0xc645704eaf812a)) (q (w 0x7ec0b2831511fa 0x2c7c04a8eaf036e 0x2b8c07b80f9143a 0x3b0465189bb134e) (w 0x10463d4095838a 0x134c26a87fd1862 0x3abe0f78f0e9863 0x252760c29f059d))) (q (q (w 0x3b040f8887f0c86 0xc240f78d371d5e 0x134a04ac2cf0666 0x295c07a8c7b0ffa) (w 0x350c6918835011e 0x9e469b8215046a 0x13641998eaf03de 0xb3c04a84f3053a)) (q (w 0xc240e281270ad2 0xf742de851a812b 0x22f41898d230952 0xcdc6d985e11ad2) (w 0xa840fd83c8846b 0x166411a8699062a 0x339a167c5690d2e 0x349414b83c9934a)))) (q (q (q (w 0x190c1678319065a 0x166411a8699038a 0x49c04a83090d2e 0xa6478e42358ad2) (w 0x2e6a167c33714b2 0xeb400480410a3e 0x7e44488223074e 0xa6418a82bb1b2a)) (q (w 0x190c6b182cf16aa 0xb3c7e881270ad2 0xc2413c8095046a 0x2742218ede846b) (w 0x38442ba43dd9266 0x345c1e1869914ba 0xf7408d81191b52 0x29642b480f51faa))) (q (q (w 0x2d2c499411b866e 0xb0c6d4844b1046 0xc4c18a85cf0b7e 0x46c19b8a5915ba) (w 0xf7613c8bec8237 0xf746d48e6112c1 0xf2228dc3130953 0xcb469282970d32)) (q (w 0x46c321851b0632 0x7147e88309012a 0x25ea08dc235024e 0x3edc5aa43c99686) (w 0x2d5228dc33714b2 0xf22254c2790952 0x146c25483191cc2 0x46c04a8309038a))))) (q (q (q (q (w 0x46e3218279046a 0x17ac1d283e9188d 0xcdc5aa82bb1b8a 0x20c467787f08953) (w 0x371a28dc8351356 0x2c7a2dec33303de 0x269c57180f701f2 0x34c402b81c51946)) (q (w 0xc5418982150586 0x46c14f83331dfe 0x46e0e28fd1012a 0x10d420380630ea1) (w 0x6dc26a83b1086e 0x27407a80f701f2 0x13ac26c81c51946 0x49c2b48d2709e2))) (q (q (w 0x13cc4b388af1246 0x8564dd8a1d0ede 0x190e4938fe31265 0x345c33485bf1841) (w 0x348c52c8d950026 0x1f722dfc3370d12 0x4642bd85bf06ee 0x3d434c8643178a)) (q (w 0x36a45f6457b89b2 0xcdc52c857b0626 0x1a64668457b84f2 0x34c22dfce130a76) (w 0x1b8c66880570906 0x6dc7dc854b0a76 0x1dc451886f90f3a 0x134c26a83b1086a)))) (q (q (q (w 0x16fc07a80f701f2 0x25ec5e2809d0886 0x15ec6938923115e 0xc240e281270ad2) (w 0x13cc26c80950692 0x15e11a8fd10236 0x8d402b84a90429 0x46c04a830904f2)) (q (w 0x15c240821480af 0x365a02bc0950236 0x25600981f9001a 0x46e1d889e119ad) (w 0x1d1210ac5d116b5 0x3f342b942359672 0xb3a184c9bb13be 0x23c55a42cf8b7a))) (q (q (w 0x32ac43b883106da 0x20522bdc8fb12e6 0x182c28b881f0b82 0x30ec1c08f3c8a2f) (w 0x21dc11a8a5e8b7f 0x23ec4b985bf1956 0x30ec1c08dd6846b 0xc4c37c8cd28c87)) (q (w 0x1642ba82a50f52 0x256c32188750a96 0x19a647c89171146 0x1ff600b81db1a2d) (w 0x4c0fc8121001a 0x2b42457cc3b0702 0x204a4d2c03f0996 0x1f740e38f5b115e)))))) (q (q (q (q (q (w 0x37541bf8f8a9357 0x15d44d4835695a3 0x21224d4c53b02d2 0xd8c4d48b1f8d22) (w 0x2104429824d070e 0x26a259cc68f00ae 0xe047e98887049a 0x15a47d183631876)) (q (w 0x1a3c59c83870cd2 0x2ce63a188869353 0x3f6a4d4c6911351 0x26a410b831501ea) (w 0x204c14e8ad09353 0x3812568c38704e2 0x71c7ad882b1876 0x200c7218a949687))) (q (q (w 0x221c1268b690fbe 0xd8c61d86430b7e 0x3cca401c38704e2 0x218c7638b4b849a) (w 0x200a5cdc38310ea 0xe1c1388b430542 0x20bc737881e9007 0x200c10b829d0622)) (q (w 0xd8c1388ad11736 0x26a40e081c7070e 0x21da401c68f00ae 0x246c453895f00b2) (w 0x170443d49a991f6 0xc4a5cdc97b12ee 0xbcc3ee4c479dfe 0x17846b48dc519a3)))) (q (q (q (w 0x28a42f987a899a7 0xc3c0b48ad10aea 0x15c42088490a76 0x28a67328fb48be7) (w 0x3552692c0591029 0x1ea418986f901ea 0x29741c1857505ca 0x15a43ee88af04e2)) (q (w 0x3abc34a85f314b2 0x203c4344d319006 0xb941898d8501ea 0x9c443c8f3b10d6) (w 0x34c40e087dd115e 0x200c7578a590be6 0xa8440945f38d2a 0x2104424830f101f))) (q (q (w 0xd8c29d879e861f 0xe1c1c08fd3196a 0x56c477479f9876 0x3f942ba4d3190c6) (w 0x15a46be879f14ba 0x1a5418785f31d5e 0xe1a6a1c0571006 0x350c7ad8b430702)) (q (w 0x3abc02b830f0542 0xc22187c6951006 0x212432b83098a76 0x350e42c885510ae) (w 0x1e7e61d879f1af1 0x1e7c1c182e5188d 0x15c6a1838704e2 0x36441848d78988f))))) (q (q (q (q (w 0xc2661d85bf1fa6 0x297443d8dc110f1 0xe1c1b182710612 0xc3c6a18c470382) (w 0x15c2b486950be6 0x2b72184c8031d5e 0x22f42f08d231c16 0x173c64a85c4861f)) (q (w 0x1ab43f68a0f0cee 0xc3c42c86570da6 0x210442b8853049a 0x375a2f9c599108a) (w 0x34dc45ec8871696 0x2b7661d83870702 0x205443a8ddf10c5 0x1ab45718a0f0a96))) (q (q (w 0x311e7d28ae29697 0x3d6c56e82a11695 0x15c2f982a115ba 0x17ce18488031d5e) (w 0xa5c64acc3d1ba9 0x3f7c2e08813106e 0x350e420885510a6 0x358e52c88af070d)) (q (w 0xe0c76382e51f1d 0x8d428b8d7d852e 0x350c6b187dd0cd2 0x3abc02b83090be6) (w 0xd8c7b942359006 0x7041c3887510c6 0x17cc6a18d63046a 0x15c4018eaf0612)))) (q (q (q (w 0x350c56e8b4a846b 0x35f41c3451780ae 0x17cc6a18add0a2e 0x200c757830900ae) (w 0x37042b7889c8a2f 0x21ec43a887906c6 0x145c0e0838710ee 0x17cc6a1823515ba)) (q (w 0x200c75780570612 0xc260878ada846b 0x196228bcf310c55 0x1784691456f8556) (w 0x19a60e38e0c8be7 0x21044298849101e 0x20ac0908d849007 0x14ec78386691cf2))) (q (q (w 0xe047e98b43110e 0x2b6e61d83870c86 0x45c6c2865109a5 0x138425c89468ca3) (w 0x19a447644b98ad2 0x12e44988823124e 0xa8456d8f5b0ca2 0x1a3c348829f1006)) (q (w 0x8d426c85f300ae 0x1e745ed85768973 0x38f437886ef1436 0x203c328c53b038e) (w 0x212432b84e909de 0x210c420885710b2 0x3512401c623109a 0x138473c8adb822e)))))))) (q (q (q (q (q (q (q (w 0xe1c69b83811af2 0x18da5a5c4d91876 0x2d2c7ad89bb143a 0xa8426c85f31d5e) (w 0x251c0ac80be8c6f 0x2fe47f883510f6 0x24ac4768d830ca1 0x194641189271202)) (q (w 0x17c434a86371005 0x8d426c85f300ae 0x23c76a46378972 0x2f6e4078803838e) (w 0x26ec3568a1d141e 0x15c4208853049a 0x11f40a64d7d8c6e 0x2f1461184d300a6))) (q (q (w 0x1cfc504414d822e 0x1bc44f98a5e8e7f 0x21a473288ed1413 0x1cfc2708a291262) (w 0xa8456e8f5b029a 0x18dc2cc869b1afa 0x13642f984b91d5e 0x9e454c414d846a)) (q (w 0xa5c5798dd48973 0x12e675786890972 0x92c06080271935 0x200c0db8a570502) (w 0xbe40e3808f089e 0x287436987d30b5a 0x9e3568a0f1376 0x145c2b585711f71)))) (q (q (q (w 0x204c14b8dd505a6 0x1b4c3ce87d3004e 0x3abc25c885909d2 0x20e411a84d90d1e) (w 0x53442a88411086 0x358c5a5402780ae 0x32d475c8d788973 0x30ec34a83631fa6)) (q (w 0x358c25c8297070e 0x39fa25cc68f1d5e 0x1a242f9c7dd04e2 0x8d401384b909b2) (w 0x3e9474b88348c6f 0x70479c469b92f6 0xc4c6c280f51946 0xe1c138838305ca))) (q (q (w 0x129452844b98972 0x45c6c284d30296 0x9c31b84b8894b 0x3f7c4764027846a) (w 0x350c6b185f28973 0x136402b8e230d12 0x17ce013814d046a 0x21544298fdf1025)) (q (w 0x12e449946379082 0x2b6a25cc9311046 0x12e408b8315042e 0x136418684e10c6e) (w 0xc3414e8d42861b 0x8d40a680270be6 0x3dcc44344b980ae 0xe1c1b1829d1bae))))) (q (q (q (q (w 0x23fa401c2971876 0x17044764a519736 0x1384498893310d2 0x12e440184a514a2) (w 0x8d426c8057061a 0x9e2f98027029a 0x1a5442489bd1c79 0x15c4208813038e)) (q (w 0xba45d98ba0829b 0x26ac52e82991f92 0x1a542de8d6316aa 0x296433885690d1e) (w 0xc540fd8e1e846b 0x1ea407a8a0f061b 0x34da25cc5791faa 0x2fb22deca5910fe))) (q (q (w 0x8d434785bd03de 0x9c02b8279029a 0x37541bf87dc846b 0xa9402c8837052e) (w 0x2104568829d16aa 0x29c42688391086 0x17ce1728b548b83 0xa7414b88af0706)) (q (w 0x296411a85c10fba 0x8d6013805704f2 0x21222e0c5d11369 0x2d2c3cf48038d2a) (w 0xe1c1c0829f1686 0x10406f8c7a8f3f 0x361426a84d3062a 0x138432888af822e)))) (q (q (q (w 0x2b8c26c84e909de 0x1e7c7ad8a5d017e 0xbe4311868f0d2a 0x5342f8856904f2) (w 0x12e2328c027046a 0x2fb225ccf5b1dd2 0x26ae61d879f9ace 0x9e4328814d0972)) (q (w 0x138434d44b98d1e 0x22bc4d58f5b1452 0x26ec50e84b909b2 0x53413c86510d1e) (w 0x3de20a6c027046a 0x3e2c41b80591386 0x12e64218839109a 0x194614b829d1929))) (q (q (w 0x21044dd8a1d0972 0x256234dc14d00ae 0x35e40908443130e 0x30ec14e8faf16aa) (w 0xe0a457c279052e 0xe1c566829d0f16 0x8d40138279115e 0x34da11ac14d0d36)) (q (w 0x67a34dcb551ab6 0x1a6a034c06900de 0xa74037cb55026a 0x5340138279046a) (w 0x204c3348b1e826b 0x15c09a884110a6 0x28220a6c0570ca2 0x8d641b84b902b2)))))) (q (q (q (q (q (w 0x28745078bdb10a9 0x162c4dd86ad1cce 0x93411a814d10ae 0x15c420885310a2) (w 0x2ce20a6c027026a 0xe1c1b186430702 0x182c2314235854a 0x8d225cc82f1062)) (q (w 0x190e13c8b55057e 0x194640f8743105d 0x287432881c71f51 0xc4407a82a51376) (w 0xe1c1b18231062a 0x8d45aa46438c86 0x8d613c8c3b053a 0x182c36987d308c5))) (q (q (w 0x48479e8dd712b2 0x9e45aa82bf1f92 0x23fc3a189768cd3 0x22be2e88afa8f17) (w 0x4d401382350c85 0x1644394235829a 0x23dc44f891312ae 0x3f2414c8bec8c87)) (q (w 0x9e45aa82bf0ce2 0x16443849ab804e 0x221c2cd889b121a 0xafc14c82a50242) (w 0x8d47ad827916aa 0x349440f49b5804e 0x17044c189811052 0x1ed44da89a90ba2)))) (q (q (q (w 0x28d4369880b0fa6 0x2d5415286431356 0x9c11a8f5b04f2 0x19a211ac2351fc2) (w 0xa74150838704e2 0x8d609a8027046a 0x25e44b98d9f02b9 0x190e3058cec8b83)) (q (w 0x25bc4b586571931 0x7bc6b3498192da 0x8d40a6813515ba 0x9e47f0806e826b) (w 0x9e09a8235004e 0xccc19682991ba9 0x1be02b8027066a 0x375434782970c6d))) (q (q (w 0xcd40378333065a 0x2faa09ac057004e 0x37043538e410ade 0x29d436987f90cae) (w 0x2fac729414d9646 0x182c0a6423583ca 0x176c11a83671396 0x1fb43fc86790ba2)) (q (w 0x2b8436984e909de 0x215c32b806f10aa 0x20e44268319026a 0x99419b88591086) (w 0x2104199832d1baa 0x9e02b8027066a 0x21aa037c29d1e75 0x2cca09acb03131e))))) (q (q (q (q (w 0x8d6013814d866e 0x152c57187e91011 0x21543058235106e 0x214c3498599061e) (w 0x15c42280270d2e 0x12042544235866e 0x8d434982cf859e 0x9c02b827910b2)) (q (w 0x20d407a87a0846b 0xa6466982a11b7a 0xc3e19a869318fe 0x12a6369879d1421) (w 0x3d41ba8e131f5d 0x3bac6d48313070e 0xcd42b4869914ba 0x1b4c3ce87d90b5a))) (q (q (w 0x12a426c8e23004e 0x2022254c0270fb2 0x2fbc549456f8c16 0x1b4c3fc8b331f4a) (w 0xc3c254897b12ee 0x8d419a869718fe 0x3e94569430f804e 0x18de34980268953)) (q (w 0xb3e0138279059d 0x25ea3d0c2a119d5 0x3e945c287a10886 0x9c5998637059e) (w 0x8d61878235066a 0x5367c5814d10b1 0xdd41bb84811e75 0xcd43ec8a590fba)))) (q (q (q (w 0xb3c599887a859f 0x8d40e0814d066a 0x319a0a6c02700ae 0x2fbc6e04235811e) (w 0x20dc2a5869310ae 0x15c0a680271666 0xec42228434859f 0x13643b780f509aa)) (q (w 0x2b8453b89bb14ae 0x23c34988570cae 0x53433885691026 0x15c01382cf0632) (w 0xcb41998dd5052e 0x3e1a167c057059e 0x9a187c32d0666 0x3e2c409830f1666))) (q (q (w 0x15e02b82cf038e 0x13846ac81170619 0x1a4c3568ae3141e 0x15a434c8a5d029a) (w 0x9c02b83351666 0x85c11d85c4829b 0xc364ea827e859f 0x3eaa187c8711e75)) (q (w 0x2b8c4d3851b089e 0x222a28dc6d30fda 0x19c42b4851b09c2 0x5760ae89588a37) (w 0x53419a8b331eb5 0x1ba31bc02700ae 0x21c41c3837506ee 0x18dc0e08c0300df))))))) (q (q (q (q (q (q (w 0x9c02b8335029a 0x15e599806e804f 0x31f47ce854b199d 0x1be369879d1bea) (w 0x24ca0a6c64f059d 0x21da167c85509c6 0x24c2271c815089e 0x195c5a946379a6a)) (q (w 0x21ac54588748f43 0x1df410a87748fd3 0x82c4a347598eb2 0x1df647f887b12fa) (w 0x152438c0931069 0x74c71040558482 0x260e17c8ef09117 0x2db24d4c29d1f5d))) (q (q (w 0xe9c61949ab9872 0x26f64ac8d74936b 0x35aa3f0c3ab0fc1 0xe7469e49c38662) (w 0x28260f78dcc93ab 0x2a0a508c3411b9d 0x17a476c4a298d66 0x118e35a8462946b)) (q (w 0xaca24dc6b70935 0xbac6a042b3874e 0x1ce624f873894a3 0x1f3a1fac1d507e9) (w 0xbac01947cf8b42 0x2a0e0eb8e2c8067 0x357254cc1bf1ea5 0x70402c4ad186b6)))) (q (q (q (w 0x29ae0eb8a6a80b3 0x3712458c6b31161 0x296443f4adb866e 0x2b7652c8ebe90ff) (w 0x314258fc1c3189d 0x1abc28b4b398d6e 0x3960e480e48a2f 0x27523f0c39f0fc1)) (q (w 0x1adc58e49d5874e 0xace1f182b28d6f 0x10ca44ec6b11139 0x36440ae4b1d888a) (w 0xa940908dd7196a 0xc3c3058a2882bb 0x28a66eb8f3d1b22 0x17064bd85c112d9))) (q (q (w 0x18a4227860b105d 0x367c5534b4b8c5a 0x2db642a897b1266 0xe1c5f683751a7d) (w 0x2c2c01d8c689737 0x2ece7ba8d669617 0x2f1640f81cf1081 0x9825edc9c91261)) (q (w 0x182c4a7426184da 0x19dc5e486a69807 0xc944c88a1b0a9a 0x2b844058b231b82) (w 0x1132611c65706da 0x18b4330865f064e 0x113633b867d0c52 0x24e2619cf6b129d))))) (q (q (q (q (w 0x1ab43688c5b0d22 0x18b43b38c9c989f 0x1be4779884a8ecf 0x3a8c0dc4c518d5a) (w 0xc4c15a80f50e4a 0x18f423982a505aa 0x1ab437c82f907f6 0x316e18c880b0fca)) (q (w 0x20c215ac36f0569 0x2fca634c8551f62 0x205441b8bf3811e 0x1cb40c586a698f7) (w 0x2fcc429418b8c16 0x31ec0c58c7d905e 0x1be432b8c691f66 0x31a636986ad0ff2))) (q (q (w 0x32564168bf310a1 0x1a5c64cc69511dd 0x31ec0ad81591937 0x31a435686f91f66) (w 0x20cc5f9885698d3 0x1d40544c6998d2 0x3dc192832700eb 0x2b8436b812f01f2)) (q (w 0x208c04786d3112a 0x24ac4808869126a 0x2a66348847111e 0x20d442c8bf3126d) (w 0x3462054c0a917e7 0x317c0ac88490d32 0x23c35686f91f66 0x31a627388371026)))) (q (q (q (w 0x3e42248ef51f69 0x1ab444a8b1f0df2 0x24cc27684f5011e 0x24ac48088691046) (w 0x2a46348847111e 0x75c62d40a997e6 0x1f941fd863d071e 0x6c414048959016)) (q (w 0x170c0fd83b10986 0x31f42c58c950b8a 0x1e0c40689990b32 0x1ab437c8fb31016) (w 0x56c0ac88951936 0x19dc2e78c7b1f66 0x195c3f686f91346 0x328a44ac6d30d5a))) (q (q (w 0x225644a885701fa 0x22525bccb791091 0x1b6403a489598d2 0xc9c07c80f7025e) (w 0x2b8452b89bb064a 0x23c480892b111e 0xad47e140759046 0x1c9423b854f0c7e)) (q (w 0x39c362877b0eb6 0x3ed462f815702b2 0x1fe43f284ed09ea 0x1d407c80f7143a) (w 0x295c4dd86d31016 0x21a449a8823011e 0x223c49589011b06 0x1d617c8895108e)))))) (q (q (q (q (q (w 0x2c0a073c6950ef9 0x173c756412f81fa 0x317c34c892682af 0x1b667578bec856b) (w 0x37cc44ac32d19f1 0x24e262dc29f0532 0x2e4c28e4c698416 0x31ee562845f0b0a)) (q (w 0x25e44ba8f491c29 0x2ecc5f64c7d91fa 0x37046818ae09767 0x34645bc8836992b) (w 0x37025bcc65709ce 0x333e1b68c9b8a8a 0x249c73c8c9b10d1 0x118a669c363126e))) (q (q (w 0x15144314ceb8d9a 0x245c28b4ced91de 0x340e70a889d0d9a 0x368447f846f1721) (w 0x139c4d14b91928e 0x37546c88d791122 0x348669087589a4b 0x26ea5c8cb9110f5)) (q (w 0x349c42580fd1afe 0xb0c6d54d359252 0x21640e18bf28587 0x2f9c42b4bf3906a) (w 0x268c6c18cef15c2 0x159c1618fc502a6 0x16142c18b9309b2 0xe1c1968319158a)))) (q (q (q (w 0x20ba5f3c9bb143a 0x117a69ec8530386 0x3eca6a0cac519d2 0x277441d801b0386) (w 0x160241dc17102a6 0x95a6a1c55d1d1a 0x1942fb87050e1a 0x9fc1408fbd041e)) (q (w 0xebc567809d0a6a 0x20ec007801d1a86 0x35041618fc502a6 0x18b431585db0ba2) (w 0x9b45f98be70872 0xa8c0fa826504e6 0x2b141a482f904f2 0x28dc3e9832d0666))) (q (q (w 0x20344f089991646 0x1fb45b689bb143a 0x34d41c383190da6 0x3f46d8420f804e) (w 0x37546bc889104af 0x83c14b8f85196a 0xcb4199880b0f06 0x70c424420f870e)) (q (w 0x2efc43c45f7904a 0x2052386c857126a 0x151441b883b8386 0x2a42fb870d1b82) (w 0x2a64dd8a1d17e6 0x37544488bbf061d 0xdd4054829d1f0a 0x28741b1837706f2))))) (q (q (q (q (w 0x3702107c9bb041e 0x2efe4aa895314ba 0x23c5f3c1bf18bd 0x3506419894510f2) (w 0x83c13c83351735 0x32d477688909737 0x2e6c14e80571f0a 0xddc19a8b23146e)) (q (w 0x83e1078c0106ea 0x20e45cdc4390a2d 0x13741b385851086 0x325426c8d1909ce) (w 0x3f45d24d5995c2 0x249c0e18e3c9ab7 0x3576423882311da 0x20cc47e8d5b1289))) (q (q (w 0x2fcc6ae8d5910ae 0xcb45b68d25052e 0x83c1c383190666 0x1fb43e980271a6a) (w 0x356e4dd8a1d0da6 0x34923cfc2790f3d 0x1e7c6aec3190666 0x83c054837f0702)) (q (w 0x2baa054cd5b06c6 0x30c01483d110b6 0x12fc2a28b8b0a5e 0x1e7e0b4846f16c2) (w 0x241444985d917d5 0x1474247879f1286 0x33b4353822f0b02 0x195c78886770a6a)))) (q (q (q (w 0xb4c5bc8c951b82 0x1fe43f6838319d2 0x28dc40587830da6 0x37523cfc3631646) (w 0x1e7c1bf8fd304ae 0x325212bc80b0f06 0xa5c12b479f8632 0xdfc1c08d7884af)) (q (w 0x95e66982571722 0x95c4a28fcb0e19 0x28746ad80a9053a 0x9c69a820f1376) (w 0xaac1138dd08153 0x1a9c29f8b8b1be6 0x195c6e081691876 0x254449c8bbf11e2))) (q (q (w 0x255444b892912a6 0x1b4c3fc87ed1212 0x1c360b48ab484af 0xcd4482c2791765) (w 0x38ca5bcc20f0152 0x14d42a2858115be 0x14d47474bb39b82 0x7dc5d989071b82)) (q (w 0x160a5d9c3630706 0x226c48682ab1736 0x39b45c585350a7e 0x221c0fc81691b82) (w 0x2ecc2df8c3b1fa6 0x2ece1b186d30fa6 0x25a44928e6d1721 0x2de414e8cd31766))))))))) (q (q (q (q (q (q (q (q (w 0xe1c1b1827104ae 0x9c10780a9066a 0x20cc6b78c9e96f3 0x25e419a86d91723) (w 0xadc72a87229767 0x119c06586130a2e 0x14d41698bfb176a 0x39b47478cb510f2)) (q (w 0x5a45c58bb3053a 0x25f447e8979128a 0x24844558963126a 0x95c5bc891f12ca) (w 0x9e41c3836304e2 0xcd4107802705f2 0x1b4c3fc87d30152 0x21da054cb23146e))) (q (q (w 0x139c448420f837a 0xa5c12bc99f1baa 0xa741c38319065a 0xddc1ba8d7896f3) (w 0xddc1ba8cb499a7 0x356e34c80a89a6b 0x3abc6b1c37f1be5 0x25347008297070e)) (q (w 0x2d4c628886d0632 0x212c32b8c2315c2 0x24a44a888f11a4e 0x9c4848955112e) (w 0x13b41b38b9a9847 0x223c48088ed0b0a 0x2b846ac84d9108e 0xe1c18c8b6d192a)))) (q (q (q (w 0x2fcc36987ed0fa6 0x1e7c6ad890496db 0x308c5f98b6d06c6 0x1d342a8479f9ab6) (w 0x4c00b81850bb2 0x1d361c18f3d001a 0x1b946aa81bd0aa1 0x20e45e4455181fa)) (q (w 0x16842ec85511086 0xecc2a846e58826 0x1b9442a809d086a 0x24ca2a8c4130b42) (w 0x154444789010a2e 0xeb4247874d05a6 0x10e426c851d0cee 0x104c2c18581159e))) (q (q (w 0x370435385350b42 0x1fe43f687d30cae 0x278440587830da6 0xd8c4dd8a1d101a) (w 0x14840138b7904e2 0xa746ad8c230152 0x6f4581448f8f3e 0x1b961bf8d788aa3)) (q (w 0x223e43d874d852e 0x23fc7c180fd0aa2 0xa74247893710b2 0x356c4dd8a1d0f3e) (w 0x2de45608084891f 0x35747578cb48f3f 0x35bc3cf837f0702 0x10e428e86750956))))) (q (q (q (q (w 0x155c2c18581159e 0x139c07e855110f2 0x25f447e8979158a 0x123c4a98857126a) (w 0x287436980a9004e 0x3dfa247cd5b1376 0x9e441386d9011e 0x19e41148e1e8f3f)) (q (w 0x21b42a68dd11792 0xa746f982d306fe 0x195c2ca86a70f3e 0x242444b892912a2) (w 0x1b4c3fc87ed004e 0x9c41b1880d1332 0x3dd469f479f870e 0xcd41c382710546))) (q (q (w 0x2b0634a8dd6920b 0x2db613889a90c16 0x26cc1cb817b0a65 0x2db40fb837f1d1e) (w 0x14d42c185810a1a 0x1fe432b85950d4e 0x2bf42c2417b86c6 0x154c2aa8d0916db)) (q (w 0xa740bd4b799d1e 0x2a413c879f120a 0xcd41c38d5b0da6 0x2de4482417b891e) (w 0x5ec4aa8969124a 0x123c054802704f2 0x1f4c13c8bb282f7 0x5ec2478d5b0da6)))) (q (q (q (w 0x25944a9892116f2 0x2a4013848f02f6 0xcb412b8d788153 0xa8403a417b8632) (w 0xc3c6bc8dd5037a 0x5ec1c3837906ea 0x95e054829f0532 0xa7c1c3829902f5)) (q (w 0x2c140de883a82f7 0x2b0203ac075091f 0x1e7e443809d1392 0x1e7c7e98db11969) (w 0x39e41bf8dd501fa 0xa84138829f00ea 0x1e0c1508bf30152 0x95c40689991016))) (q (q (w 0x2c0a03ac0a902f6 0x3d450e817b837e 0xdfc01989bb10da 0x316c4138df311e2) (w 0xe1c13882a1053e 0x1a647c24257866a 0x32d46bc8dc10a8a 0xd8c5998375061e)) (q (w 0x16042868c289077 0x10d41dc8e5c920b 0x23ac48187370376 0x10e404e83891112) (w 0x8bc2c18c290652 0x370457086770a6a 0x5ec43c43898cae 0x14341c488fd1066)))))) (q (q (q (q (q (w 0x44c029815109b2 0xb4c178803301ea 0x49c17c838303ee 0x1b4c3f689d50542) (w 0x26ec50e880d13c2 0x95c14f82711076 0xcd41c38363004e 0x375a0bdc0a900ea)) (q (w 0x17d412183f10c0e 0x18241fd8b250a5e 0x3e14353846f02d2 0x32d44438d911b26) (w 0x5ec61d8e790f3e 0x28dc36987f906c6 0x20ec40689991646 0x1d419a838704e2))) (q (q (w 0x295a0bdc0a9053e 0x23c43d80f5037e 0x35e441a837f0066 0xa841c3827102f6) (w 0x2a414f8075066a 0xdd42408df280eb 0x1a5449c40a984e2 0x5ee478886d0416)) (q (w 0xdfc56d85e50b79 0x2da4126894f02f6 0x1ab43fc89f3146e 0x2a447886d31646) (w 0x9c41b1802712a6 0x2a603a87dd066e 0x3f2400680130ff9 0x19c41ba848103f2)))) (q (q (q (w 0x5ee138833714b2 0xe260f7823b15b5 0x34dc00680170785 0x29405c44818706) (w 0x34a46848adf084a 0x29647e380190022 0x142c346868700aa 0x2d5410f83370d12)) (q (w 0x120417282f31d8e 0x296413c80a917da 0xe243ee817b04e2 0x1a1a02ac075066e) (w 0xcdc17282f3146a 0x2b6c2f0869a814b 0x5ec1c48055014a 0x9e403a83370fba))) (q (q (w 0x2d841db893e80ab 0x1a3c61940758986 0x25446f988f1052e 0x101c1c889fc8153) (w 0x2a5468985fd1c92 0x375a203c60b049a 0x176432f84070d1e 0x1f1c2cf85db0ba2)) (q (w 0x2d6c4d186cd1332 0x375444384e71c2a 0xbe46bc88911e7a 0xcd4196831900aa) (w 0x176422489fe8903 0x2274330865f0bb6 0x207c47c8aa7089a 0x23a444288fb1a32))))) (q (q (q (q (w 0x23b442088ff11e6 0x179636987ed0fa6 0x17442ec865f080d 0x2d6c4d18f110bb6) (w 0x2a3436987ed0fa6 0x17d640689991646 0x13642c284391139 0x2ac468947fd8bea)) (q (w 0x320c3fe89710c16 0x2a3436987d3049a 0x139c10a47fd9646 0x1ff44bb885312d6) (w 0x20ee30584628ffb 0x1ff449b892f1262 0x33523fec6d30fa6 0x344c4e689cb0b3a))) (q (q (w 0x1fe43e989cb8c16 0x16b45918a8d0da6 0x21c41268c8303a6 0x273640689991392) (w 0x79428b84490ea9 0x198432f85db0bb2 0x256c2738aa716b6 0x20bc451891710a6)) (q (w 0x1ff44e689771262 0x1b4c3f687d305f2 0x20c46ef89728893 0x20344cc85e50892) (w 0x145e2238c9c8893 0x99414b868f0891 0x1a4c05486350902 0xe1c18c832d066a)))) (q (q (q (w 0x2a601380551596 0xc5a224c4470e2d 0x20aa240c6531036 0x27242408121011e) (w 0x19543c1899903f6 0x268c405880d1906 0x221c6eb84e7049a 0x37546bc8d931122)) (q (w 0xc6419683350532 0x1a3c34982a1070e 0x2a602a8acb0152 0x12064a7874311e1) (w 0x36022f2cdb711f1 0x1d0c36988a3122e 0xf2c56785350bca 0x19443c5822718f6))) (q (q (w 0x2d8c1528481053a 0xd8c02a86930462 0x25ca2f2c0270152 0x5aa3c5c8fb0e86) (w 0x130454984930a46 0x34ca0b5c8ed11f2 0x13044a08afd08ca 0x2f6c0b489190f36)) (q (w 0x1840a9816b0e86 0x266450e827f0376 0x26ec04787f90f06 0x1364369880b101a) (w 0x1e2c2f28a110672 0xb1c07a86510902 0x2d8c18a8185054a 0x7c414e82310706))))))) (q (q (q (q (q (q (w 0xd8c31a802703de 0x2a41c2869304e2 0x33b43fd416b80aa 0x221c47c837f0d22) (w 0x2a4349827106c6 0x10ac68142c780aa 0x57c29686a90cbe 0x1a4414089410a8a)) (q (w 0xdfc763887503f6 0x29fc1268dd705a6 0x28dc4cc8b6903aa 0x2c8c40686ad0ff2) (w 0x5ac1b182c70da6 0x9c413c83850d26 0x3dc20b5c0550152 0xd8c0b588fb1ed2))) (q (q (w 0x15405483850d26 0x2ed20b5c0550d1e 0x262c5ad42c78a9e 0x153c3aa433998ba) (w 0x6fc58b448183ca 0x218c34880f511de 0x207c15f837f0626 0x2a413882a1110e)) (q (w 0x1540b5829f0d26 0x322a2f2c0a9070a 0x375c4178ec703f6 0x1ab44cc8b69049a) (w 0xa841388363101a 0x5ac14f868f0152 0x214a02ac5e500aa 0x1520b5c93109ce)))) (q (q (q (w 0x348202ac0a9070a 0x22440068013002e 0x21cc0af893e8153 0x1946147801e8bcb) (w 0x195c23189930fe1 0x86c23c47438c16 0x25443d0894c8f17 0x138447847fb92a6)) (q (w 0x1c59547fd91da 0x24cc27388549037 0x273641d89bc9327 0x27f65ad8ae11add) (w 0x27fe49784e710a1 0x23ec47b84e70e85 0x23e442088ed11fa 0x28d61b689808e87))) (q (q (w 0x28d4231864316a5 0x20ec4ff44cd899a 0x2b62266c4cd02d6 0x296649988551956) (w 0x1fb43fc8a1d099a 0x1d0c36989bb0fa6 0x1d0e0ac8b14899b 0x2b0643d8ab181fa)) (q (w 0x195c3f887030fd9 0x23ec47b8dfb09ce 0x23fc42088ed11fa 0x1b4c68a8cee8e07) (w 0x20b2565c5d116a6 0x2b2c56cca5517ca 0x32ac07e81b295b7 0x25b4499883110aa))))) (q (q (q (q (w 0x35b442b41b395b6 0xdb47e14adb906e 0x14d456d84e710d2 0x1fe431684390afe) (w 0x13642e886d30fa6 0x6cc4ff899315b7 0x2b0442c41b38e06 0x12a44bd4993926e)) (q (w 0x381a254c6d30f3a 0x1a9c3ff89910fe2 0x3cf46ea860b09ce 0xddc6eb88911b22) (w 0x1334560c36306ea 0x334c3a188fe899b 0x24dc43d885901fa 0x13d45f544cd899a))) (q (q (w 0x1c0c0d98992962f 0x25520d9c4cd0d2e 0xdb441b44cd988e 0x23b2381cd1909ce) (w 0x1c0e381886906da 0x1aac35385451db5 0x267a4c9c6a719e2 0xa3c1c38319065a)) (q (w 0x2b046694b2b851a 0xa3c5958ac18d2e 0x13846244b2b9a4e 0x35e46c889bd0ffe) (w 0x289c79e8df31452 0xa3414783750d2e 0x7c5958335070e 0x393468347ff8692)))) (q (q (q (w 0x1a5c10d8a490b32 0x3cf44e98dd6944f 0xa346bb8d270d2e 0xc6419682371af6) (w 0x1ffc1bc83871802 0x1ffe02a801f144e 0xa3c18c832d1a49 0x37d428d4a29851a)) (q (w 0x37d42544b2b8ff6 0x349c1488b2b12aa 0x2e6e19683869657 0x1e2c2d28d930efe) (w 0x2c0a3c5c28d051e 0x26ec43688f1143a 0x3df4413451b8a36 0x146e28d8bb39eb6))) (q (q (w 0x2ecc28d84a912a9 0xe1c1c1803301ea 0xa343c58b2b066a 0x2d4c4de44a98522) (w 0xdfc79e8d791b22 0x12a46938a29070e 0x146e3c5828d051e 0x36444de84e116a5)) (q (w 0x30ec2df8df31af2 0x1e2c28d8c011d0a 0x1ffc254828f051a 0x7a254c055003e) (w 0x139c4e9451b80aa 0x375c6ea8f3d1122 0xc641968d7b1aee 0xa3414783870d2e)))))) (q (q (q (q (q (w 0x1ffe28d828f1582 0x1543ff8a27003d 0x182c5d784628fff 0xd8c4de86971bae) (w 0x9c41ba828f1e7a 0xa3c6698d91144e 0xe1c13883750a36 0x165228dc7ff066a)) (q (w 0x2b6c2c089790a6a 0x6f443947ff89b2 0x6cc582820f1596 0x28a41c3828f0522) (w 0x12a402a801f0f16 0x1ffc68c8fc293a7 0x2c9c26c85810a6a 0xd8c25489d313fe))) (q (q (w 0x7c3c58a29070e 0x6ca3ffc0550a36 0x21ec42c88350392 0xa4414784a90ffe) (w 0x7c3c58a29070e 0x36446df41b380aa 0x26f46ea8f3d1af2 0xe1c0d9837f1cf2)) (q (w 0x1e2c146828f1452 0x2c520d9c055003e 0x20c465587ff837e 0x5424e9cacb10ee) (w 0x1ffa513c5851a72 0x274c439882d14aa 0x3d40898a2709b2 0xa3c1c182f10066)))) (q (q (q (w 0xcd41c3828d0522 0x36447648cb48fff 0x1ffc1bf85bf137a 0x1e2c146828f0952) (w 0xd8c02a851b003e 0x16fe0d98335070e 0x21ec07a81bf0e85 0x35e441a837f0066)) (q (w 0xcd41c385bf195e 0xa4414681b3024e 0x12a42b482f9051e 0xce02a851b003e) (w 0x4ba0d9c9fd0791 0xa4c00f412f837a 0xce02a80330953 0x1f4c3f6898b0899))) (q (q (w 0x225c4a888271096 0x297457186d31212 0x349c00f82910d22 0x250a226c0550066) (w 0x12e447d8855174a 0x2ac4187451b8ba2 0x16fe44388911baa 0x1c0c354813519d9)) (q (w 0x1fe450e851b0cee 0x26ec32a87d30fda 0x3643d386530da6 0x3d408f86910d1e) (w 0xafc18883130432 0x329a10ccad90b7e 0xc462e8862d089e 0x1c0c57d87cb1525))))) (q (q (q (q (w 0x8542e8816b09b2 0x1f4434889428a37 0x113426645bf92a2 0x17445a5444d9a4e) (w 0xa341bf8df3137a 0x13361c3828f0522 0x3904054826503c9 0x227c489895915c6)) (q (w 0xce433085db0bb2 0xccc53b867d042a 0x3c442668319065a 0x349c36987ed0fa6) (w 0xce473089548673 0x15400f868f089a 0xcc2df8d270066 0x262c75643399a4e))) (q (q (w 0x113636987d3129e 0x133418c82151aed 0x133669386d30fa6 0x20d47c1829d0e99) (w 0x3e2c2668859138a 0x1e7402a801f089a 0xcc3478d270da6 0xa4441844cd8672)) (q (w 0x133442a8951039e 0x73e02a801f0672 0xa3c148828d0431 0xcc02a8693003e) (w 0x2ed413284808433 0x23dc4398b810152 0x197c44f891312b2 0x8542ed85d90cc2)))) (q (q (q (w 0xcb4199867d0cf6 0x1fb478882190632 0xcc34986d30ff2 0x2ed43488da08673) (w 0x25dc43d860b0903 0x146c4ff44cd91fe 0x133410c83390632 0x1a4c36987f90d1e)) (q (w 0x375a19cc1cf0066 0xa3c146837f139a 0x10e457d45bf870e 0x85426c816b0b0a) (w 0x16fc18c8d770ba2 0x1b4c3e98055003e 0xa3c14686e482d7 0x1c0e6bd86e5870e))) (q (q (w 0x7c347833902d6 0xce60e7803300aa 0x9942eb860f058d 0x2a433e86610cbe) (w 0xc641968333154e 0x1fe43f688770432 0x258448d88a70da6 0x1a3c4b988fb12da)) (q (w 0x215427380330d26 0x86619c893312f6 0xa3c146837f1e79 0xa3405442c7870e) (w 0xb1c18c832d0666 0xce44b082190153 0x2ae210cc055003e 0x1a4406c8489181a)))))))) (q (q (q (q (q (q (w 0xbcc15f83130ca6 0x1e9c1c3828d0706 0x154349801f0d1e 0x35da19cc1cf0066) (w 0x1fe434784cd0a36 0x154349801f0da6 0xce418c81cf0066 0x83e10788548673)) (q (w 0x73a10cc2190672 0x1a3c10c870302d6 0x5ae02a8033003e 0x8640b589610151) (w 0x3c9a054c055003e 0x1a442448c0d074a 0xbc41848cc30ca6 0xa3c1c382f3057e))) (q (q (w 0x16fa0b5c3350522 0x35e41c18e150d9a 0xa3c146816b1e7a 0x1e9c0548335070e) (w 0x1a4c00f868f0f16 0x12a2019c03300aa 0x2542019c03300aa 0x23c4174055889a)) (q (w 0x18a430580a998ce 0x20d20b5c6d30fa6 0x8d441841cf846a 0x8d611a882c8433) (w 0x182c184c29d1bad 0x1f4c2e8846302d6 0x26a410c416b8da6 0x33f45a9416b82d6)))) (q (q (q (w 0x118c31686430872 0x5ac10cc20f0ba2 0xddc1ba83631302 0x1b4c3fc87d3070e) (w 0xa740de81ce82d7 0x5ac42c8cd310f6 0x5ae0138055070e 0x33cc1d084a1167d)) (q (w 0x13642c0869919d2 0x9c02a80330366 0x2a5c4a341cf8632 0x10e462f85830b0a) (w 0x26ec44e808f143a 0x21ec7c188350392 0x24944bd885912ee 0x5ac1c281cf12d2))) (q (q (w 0x5ae019802700aa 0x8a403282db07e9 0x17e42fd86a70cf2 0x1f0c50d89910b6e) (w 0x1f4c3ea87d70f62 0x182c2c586570c52 0x231446588c70ba2 0x19646488c1119a)) (q (w 0x363c4b0856f12b9 0x2f546108393075e 0x160429a855d0aae 0x337a0e7cac30b0a) (w 0x9b41d782c301e2 0x6cc4cf8969124a 0x73c26c84f909fe 0xe1c18c832d0666))))) (q (q (q (q (w 0x9c0b5805506f2 0x5ae1a4803300ca 0xce632b898b1c7d 0x21cc047818b036d) (w 0x1744339896b105a 0x190c33c43f59ade 0x1fb43e983f50c52 0x26ec50e86d30ff2)) (q (w 0xfec5fa8a5687eb 0x25b4418858b011e 0x11364bc8d9f12e6 0x12266eb8d9117c5) (w 0x2552266c1bd10d9 0xce64a989510672 0x5aa28dc1c31069 0x20020b5c6930d2e))) (q (q (w 0x20ec79e45bf99d6 0x175e14789bd1bae 0xa3436987d319f2 0x70c07a84288c87) (w 0x334c41a831306c2 0x25a414782911b2a 0x162c30585fb0486 0x25ec4b8885912ee)) (q (w 0x5ac146864312fa 0x175a214cb23151a 0x174470345d7851a 0x190e79e8d910cf2) (w 0x10a419687d30bad 0x2dda339c16b0da6 0x19cc6bd47038762 0x1a5c349816b0852)))) (q (q (q (w 0x19401387fa82d7 0x140c6698349058a 0x8c41c384a509b2 0x361408b83151666) (w 0x196019816b066a 0x25642e8858b0f65 0x32d479e8d911b2a 0xa341088d791bae)) (q (w 0x7ec15d82a500ca 0x36141628117062a 0x1a5c019816b066a 0x34dc118869a80cb) (w 0x5ac0f785f282d7 0x3a042eb42bb870e 0xb16146828f1e7a 0x10a647b8a3510e5))) (q (q (w 0x20c22ebcd8b0971 0x3d46c5820f1632 0xdfc4c083130972 0x1fe41c3836305ca) (w 0xa4416286d30fa6 0x20d2339c0650576 0x19cc4bd89771c6e 0x19ce03282bb0522)) (q (w 0x29d421485d70b81 0x1b4c59187d30ff2 0xa9414882c51876 0xcc15d86731b0a) (w 0xb9461b45d780ca 0x19cc6c285d71af2 0xcc15d828f051a 0xfd422642bb80ca)))))) (q (q (w 0x73c14b84290432 0x1fb43fc84d90c86 0x15436981b30fa6 0xcc162801f004e) (w 0xcd4196831900ca 0x274202ac2bb0666 0xaec03280551af6 0x2a742af838280ab)) (w 0xe1c2c2858304e2 0x24644ae862d0872 0x10cc027129e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,1425454),(19,100613904670767),(22,130868802688602808906743815),(25,136353804640384),(28,101167351849095),(38,7969898747490334834823),(42,74962330121231253120671872),(43,102816686415900),(44,30226724455986043375861789),(50,9150666050926894571648),(52,846770748727132299),(55,9150287705674355834977),(58,103371644061172647422779414),(59,703177750965524787600633831443),(66,66498447197157976588845200),(70,10035389081662049624071),(74,1026919682631073959),(80,11678122127),(81,117659959230615),(82,1121528811051475125),(84,579411555725417161294721966112),(87,900812294048522374),(94,3579078221850168524822),(95,41210489895186836158535692127285198895),(102,995414277253963912),(103,990895282651816076),(114,3166841946425577600608726120151796729356886022),(115,63145348291007674442215020610649587832),(116,3122240455364105195389349438561857214248787978),(127,25577393810342749760629556947743772732714110763015),(134,118477903405421912725274630),(141,1914139250220818512),(144,1026919683100868776),(145,13577312604388663763017),(149,82209907469565501607387150),(151,1288077326143430681),(154,10552519480646496944150),(155,102266796662930),(166,1094501715326427305),(170,123615100178949695544115210),(171,1657452764567838827),(174,7505105644759249804315276436930728),(181,73148498426729669506531502),(189,136901882765495),(190,68916815309192502525001883),(191,119859250954395),(192,3383607),(197,7707632598611978024394049550786587),(213,856757874586225719177231654945),(217,614091408353108355086780399672),(231,5030636817228811655724893891436672),(232,80273610948643),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(252,107214464712872),(255,2089335797133173826439968242941962),(261,940939013525417476616874319901),(262,10847144907794660253702),(263,1080949682677350433),(265,1044962122311000233),(266,4722911480553876947000),(268,4103655656551848026967516630460223450803666991),(272,8523413684433464967302),(273,1035923583082487942),(274,1035927981128999046),(277,499769),(282,569508035411134119095260536864),(297,10994520702001000833034),(298,10994736874783114616842),(299,8892339550460117516384),(303,1053944579064430763),(304,128654538793098),(305,8633913992245169733770),(314,1085496168627699916),(323,8412557566959477219471),(333,1121515068766748853),(345,136905439715529),(346,86446092151129945145581582),(347,11289920813158069854226),(348,282270278373146871828672757766),(353,842273747042017427),(354,8855491124149307695225),(355,1080965077384011888),(356,851282596369686674),(357,1089973376620331187),(358,1089971177462849682),(359,8855401009271242760281),(360,1089973376620322962),(368,127243722429311588778786836),(388,1053941280395108458),(390,211692274378293262),(391,810742502202245148),(392,911191574073177122068230889489),(407,1094492919233421465),(412,614091408353108407863808360504),(421,4722884453457749278807),(422,157786026164253),(428,117660227911766),(452,136905439502505),(461,14794739153262386675778),(474,555396320233986056471815510634630354583562),(479,12027736550504451858438),(481,564556274700693874521679208582),(483,8966176093294126874824),(484,9150675063618673508408),(490,13208332681419164295238),(492,1040450275608510665),(494,1080965076914143279),(505,134706416484541),(509,576524531696156754),(510,1558304301049856011),(511,12175328519691929477130),(515,33618574504571577917877892502930971457981759479848),(520,133605024809046),(524,66800715464475091397607563),(525,3189163109895777463400785740506826188129484806),(526,111611974123661),(548,4169446078257234583566),(549,968382784086392978),(556,5050926655077383331691285249196232),(560,131956429430928),(561,1657391190910009447),(571,12470404365078758055954),(572,9150666051479267508390),(573,12470512453668838203410),(576,7707929741095119811982755447136285),(579,1089990970954121427),(580,5030636815413430439225815129268284),(581,1089988771796639890),(582,1089990970819895442),(583,85772108693537),(587,86446239720615220084998168),(589,1585333595798208585),(590,124523639479311455545344020),(594,7969961814929762910361),(596,1974318),(600,16711647413),(601,136904768684201),(604,911196413096941575295514501136),(607,12618090910408166268998),(611,3984933613069542883357),(612,119861331779735),(614,1008892084880678937),(625,8855139796093801996316),(635,2434136767347830231678982132613144),(637,9187505488733838868674),(638,8412692696941886718105),(642,86446239720610822038487062),(647,75263159416390583672053896),(651,12322934004626560786446),(653,1116971880478416921),(680,1288061930967343126),(684,8412710713539151020189),(689,123160135155868),(690,1121523863249158325),(695,576524531562012764),(701,72544183090859548814999599),(710,194620672491619),(711,194621209362531),(712,194621209395299),(713,108203104088588605979025455),(714,1711434386572542012),(715,16242229475),(716,16242262243),(727,1040449725516931207),(732,13208337187767973240879),(734,616567288431679147526644490420),(735,1715937986065825895),(736,916150591401302634678472015922),(750,13282160193960348811304),(751,891425031574052344718489354278),(754,8486484144393913065499),(757,1080992019110232232),(758,74962293209726508034818248),(759,1117024664621220008),(761,69520208325863988654358696),(762,2596448044913023279986028342329391),(763,981868291314892833),(780,13429734148749316948012),(783,131957302050988),(784,130307833176236),(787,4169446102999602266200),(795,8634085150470546735193),(801,511825890825898186263412883142650931126328),(805,134704335896755),(808,1384494),(812,549957784193497929607120731413282958934050),(817,9150418327107859185784),(818,9187573055923462799573),(820,40380168729697154449766769052858974255),(821,136355885498580),(822,134706416484532),(823,333304857480085518),(826,15200662114420969373776),(832,3948013076934067175438),(838,136904298651801),(845,599232499111769452597506064552),(849,9187442422393251102806),(854,3539072),(859,1585333595798052896),(861,14351864145614343323654),(862,173174826385422),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,3481969),(871,157783073013774),(872,3547451),(873,3383424),(874,247605237042488134778759692312),(876,599235523086534463553514356880),(877,3547409),(878,166029410197518),(880,3449113),(881,1825580289944514897476308764278790),(882,1116993874402975864),(884,3416349),(885,95118293155988),(886,3547421),(887,3383583),(891,576510782230208526),(892,3547423),(893,247606446115881701997610811420),(894,11585037196439035723823),(895,3187043),(896,1288077325875019790),(897,118761684787223),(899,183624683593798),(901,3350823),(902,3948013092329243402254),(903,3219795),(906,2213875024314650247182),(907,4169446089802912227342),(910,211690075355004942),(912,38689795660247136815333390),(915,122105824837159730362515490),(916,14647165200672710262850),(917,2810167),(918,14020070494803673833564),(919,3800281511003225972778),(922,3547447),(924,1080987619922960528),(926,8412728728487684751513),(927,74962034730088806090735663),(928,576514083986341917),(929,576493190044164118),(931,13872496542762679066649),(932,1116992770998689846),(933,3350845),(934,9150436333259024638072),(935,3285357),(936,2028448957264014187361744988487686),(937,282276323961615250046836957202),(938,14942313105852063088706),(939,80273610948709),(940,5030631862443092946351995080081464),(941,15052993570294320398402),(943,1089951383434608754),(944,4169401058206564081678),(947,38689795660259783883751438),(949,2744631),(950,508947441970790417),(951,3514703),(953,3187027),(954,1080944184179867760),(956,702641815480746012),(958,63145348291007674442138459416984289400),(959,1040456870933225647),(960,2066283061724913541134),(961,3449175),(963,3514711),(965,1117024664486863023),(966,3383643),(967,3948017612969488891918),(970,3514715),(972,1121523864993988761),(973,1053922586415644778),(975,91281979892577285755437103),(976,544998784414572632),(978,3023201),(979,15705358563),(981,68010231737543660301041803),(986,3449191),(987,3481959),(988,596757225045801650684908077250),(991,916177787583101432530488442964),(994,3984978645767281827854),(995,3481963),(998,3210003717241516040217),(999,277331515939597768003812868140),(1000,53332421574688),(1004,136901748301977),(1005,282280555275775397087943393298),(1006,16711647415),(1008,8892389116998885998797),(1009,35063091961341453690814502),(1010,3449203),(1011,1544798451580682290),(1012,896339318646545811890508259356),(1013,53332421509152),(1015,8117508747569197695121),(1016,13872496542763753201752),(1017,122408203798455938494070850),(1018,4722776358269995270214),(1019,12322906983029065572432),(1022,8265105217604838694970),(1025,129202817548312),(1026,1026942225639629000),(1027,1080992019110232231),(1028,70376529690716),(1029,3440768),(1030,3473536),(1031,132501351890960),(1032,1657386792460812385),(1036,14462706768234112671750),(1037,1338782651207984607975840436797446),(1053,1657391190910001255),(1070,2842959),(1071,1288059731944095769),(1080,1116971880478531599),(1086,1117015867454570701),(1087,75264561576132708304060583),(1089,819735405792378934),(1091,837768498281513018),(1093,1819518574713471015),(1094,1414180314733232157),(1095,9150436333258219126812),(1096,963869287847886934),(1098,12550856885),(1100,1008886590141939808),(1102,7584178256),(1104,614091105900292577526392914120),(1106,1558304301049856026),(1108,1558304301049856059),(1110,34758831188952051053969430),(1111,544997684500291664),(1112,63778184716348),(1114,1121529362955043000),(1116,134706416525492),(1118,579412160077772626950945243183),(1119,9187568547375093317812),(1121,66498926812511039862808716),(1154,8892357587952868016281),(1160,2842752),(1215,1094495120404390089),(1217,83568722632727),(1218,1026942225639678146),(1219,576527280341049424),(1220,2941231),(1222,9150666047626010296409),(1223,1288079525166710806),(1224,3449209),(1225,940907577912458742044503670844),(1226,1008908577555570715),(1227,1094503917638443206),(1228,3481903),(1229,1035947773545725979),(1230,963872585375948886),(1231,74962329850981186456453176),(1232,3088695),(1233,576527280542253112),(1234,14564253847),(1235,576514084523606048),(1236,12080783472),(1237,1121523865262686420),(1238,4722884455657577693222),(1239,3088512),(1240,74962256293719262832951494),(1241,1026940026280878283),(1242,1085496168560730313),(1243,70376328331344),(1244,1360143716006092842),(1245,3506304),(1246,126455918223462),(1247,576491542320398358),(1248,157783073046542),(1249,1121523862846480534),(1251,1288079525166710798),(1252,1360145915297783822),(1253,4237642543514947281423974719777342669803847714),(1255,118211527385238),(1258,132506252288153),(1259,1288082823433101326),(1260,837771247731761298),(1261,1121520012542247048),(1262,7896048723000072126550),(1263,3514721),(1264,3481935),(1265,70374113460238),(1266,93693927983656080322551830),(1267,132506252411081),(1268,3800421136335905349646),(1269,10589007612394074669088),(1270,707150362641645626),(1271,1026924630164873355),(1272,2842939),(1273,3416379),(1274,2580767),(1275,3121499),(1276,103916332548252),(1277,102266930888860),(1278,614091407983714102601770008632),(1279,8486466127797655748697),(1280,1292563883072208918),(1281,3247018808625516978190),(1282,4722803379867155169302),(1283,3209985700644520198170),(1284,136905439895721),(1285,2482304),(1286,70371898605582),(1287,3547439),(1288,123709555024025),(1289,188569398591502),(1290,2810191),(1291,1040432131183337622),(1292,9150593984536427307062),(1293,3416445),(1294,3514655),(1295,1121530462063755417),(1296,9187573042176412975271),(1297,136905573728425),(1298,297135834677144667480610062360),(1299,557138306461838821665126088838),(1301,14315123807345938333762),(1302,14430003350),(1303,18136064257745605194104854),(1304,3383631),(1305,2892111),(1307,3416411),(1308,2842967),(1309,34760011924706101771681818),(1310,157785287868430),(1311,16644833409),(1312,2941271),(1313,131951596937240),(1314,8929260079443331440723),(1315,121508719665298),(1316,15503745190),(1317,576519582350270546),(1318,13208413754460270542886),(1319,118211594469399),(1320,103916131229846),(1321,1008926173768187931),(1322,1035930179346415643),(1323,70370891841550),(1324,708174245916458613843268861984),(1325,222108463186019),(1326,123159933321309),(1327,11585037195888474431514),(1328,1116994424628682904),(1329,118761685803158),(1330,8486484158686758821927),(1331,229255355785245),(1332,16624574905800796888285198),(1333,2028404386284037923462673126735878),(1334,1121528814205796553),(1335,2170465435547780508135207559380998),(1336,15533207919153485086776),(1337,13208332681419566800943),(1338,3416435),(1340,1666398390298755122),(1341,4685796227187843842207020426387478),(1342,10551947485560669921312),(1343,9150639005139001606187),(1344,3121467),(1345,247607957310063223079140941863),(1346,13651108582383788974135),(1347,68916704763853643288092819),(1348,11585073225236054728730),(1349,13355929156955450859567),(1350,3416427),(1351,75264524628598617919791298),(1352,1396163716999209010),(1353,1711429987989159996),(1354,202317723689040),(1356,508965587872096273),(1357,8412710712439907877058),(1358,8412728726839155589314),(1359,9187505493132019597506),(1360,68916926151810173283926151),(1361,35063091988392191936053318),(1362,8412728729038447247554),(1364,136903694680169),(1365,75264635363109006095352008),(1366,136903694680233),(1367,1914089222441615402),(1369,233649375363086),(1370,3947873480190233624590),(1371,779209057533853835),(1373,1013428677844312214),(1374,1116996073896181912),(1375,8892357587952331268290),(1377,15101264077),(1378,1117016417008984216),(1379,136905573728361),(1380,7261870236196289693586831184281622),(1382,1507501),(1383,15101296841),(1384,599232499222449917039696265384),(1385,1585329197751697440),(1386,136905573990569),(1387,819750799357165583),(1390,75264561576132708304052391),(1391,123709823754385),(1392,66528171720760),(1393,576514084792107040),(1394,576511335945879578),(1395,8892357587952868188354),(1396,53332421574681),(1397,247615514018863101733507317766),(1398,3948017612971300880406),(1399,1121520016703504534),(1400,3209985700644520198158),(1401,16443179189),(1402,4169401060405654667278),(1403,1630365194696540234),(1404,2028466291749516060052333485178886),(1405,62129588469840),(1406,8412728726838417309849),(1407,190222692999197),(1408,8892384613399460028624),(1409,1288061931168702486),(1411,1558298803491651610),(1412,70371898556442),(1413,73148055835457595490033799),(1414,900821639964467334),(1415,1544765462205054998),(1416,2744448),(1417,70373710807054),(1418,70370891874326),(1419,20106865618429895479477583801879904281),(1420,70370891841553),(1421,1657386792527921249),(1422,1504255606821888014),(1423,15975281232181450645518),(1424,126455515504774),(1425,3408000),(1426,576493741612023834),(1427,3121280),(1428,70376529690684),(1430,576509136654090262),(1431,576514084523212829),(1432,1089990971155439762),(1433,12550865053),(1434,6789090952341408063623),(1435,576509136654090295),(1436,940940819793613608619046830160),(1437,15200693644017212915800),(1438,576493191252230170),(1439,8486475169637500256450),(1440,4722911466257004249113),(1441,6346436650215787995169),(1442,576520132105822237),(1443,118761685926023),(1444,1117012562409168989),(1446,1950088878576943126),(1447,616567892894588977933727752392),(1448,1121520017039089872),(1449,544999334170386520),(1450,8486331036855090659496),(1451,1540287703315832914),(1452,1288077325875019802),(1453,576527279736946744),(1454,13208413754460270772311),(1455,8486475169636829118547),(1456,12618090910408166268950),(1457,100617260703910),(1458,1562782060006162458),(1459,1121523315976364201),(1460,130873009199294454394380330),(1461,8560329705974331408578),(1462,8412728721890614984857),(1463,27808651491856697866321945),(1464,202317723664481),(1465,15200693630821462573088),(1466,576522881220706336),(1468,8412728727937257513105),(1469,136355549880537),(1470,1558296054712582203),(1471,123709823844433),(1473,38689205310393584393125905),(1474,576514084792041504),(1475,70375925571613),(1476,7969844721339317035158),(1477,576493741612089370),(1478,12765561280206010277917),(1479,576519582283071558),(1480,911198831244116028097733476465),(1481,15101239504),(1482,101716369547318),(1483,1418704259151265852),(1484,1121528814205984976),(1485,12617965749),(1486,157232310468625),(1487,4722852921662146830365),(1488,136905573990583),(1489,123709555384477),(1490,10551947470165225160721),(1491,1013428126947156118),(1492,576519582283071502),(1493,2028456387322249135360833805762570),(1494,123708816728209),(1496,12507189738243388162054),(1497,123155772473377),(1498,14020102016151365050397),(1499,136904768422069),(1500,127000640020519),(1501,75264524655623515829674192),(1502,360328654267564049),(1503,74962330049164858022953020),(1504,4722875448457517555741),(1505,1558304301117038618),(1506,6862873421734660751393),(1507,1540153),(1508,299615645683329272013247643682),(1509,7342218522535402225678),(1510,1855553422805008464),(1511,1089975025887764626),(1512,1932092624492707862),(1513,15089733922307694616582),(1514,1089990971021205705),(1515,247615514129584100224161562642),(1516,1540279456911474713),(1518,14942272563556993163270),(1519,14020034461607131578397),(1520,16712007861),(1522,70370891874321),(1523,1288079523153321998),(1524,576517382991380494),(1526,1080965077316993168),(1527,1507389),(1528,1950108670390321181),(1530,118761684885527),(1531,136904298954965),(1532,8412728729037172129949),(1533,190221619183645),(1534,819754099772031030),(1535,73148498570860252624249006),(1536,12617965721),(1537,1053965465691201632),(1538,544757697290793402271456731276),(1539,9187568547375831818456),(1540,62128917282904),(1541,7627077366491404415415201427030088),(1543,8412566572510404124811),(1544,896308694488260742),(1545,8597155617034575487126),(1546,576519582350270523),(1547,1666466566462398514),(1548,1657391190909780009),(1549,9187505493131415617730),(1550,14020102020550821240924),(1551,104580053358429769665429575),(1552,8929206035155875692742),(1554,616566986015765833424005963970),(1555,1012735900393173226457181380626),(1556,8892357587952868163778),(1557,1630361895557619754),(1558,8560329705972183711912),(1559,8929264583050610270409),(1560,599232500218713710257996415126),(1561,70730425237381303790690351),(1562,68917073743777711762456721),(1563,12617949337),(1564,16711983320),(1565,12147990681),(1566,12349513885),(1567,8560329705974532849858),(1568,75264561580636860640370904),(1569,1121529364297220297),(1570,851280396406726710),(1573,16711647385),(1574,136904768684185),(1575,601706563661441653645049716765),(1577,70376328355937),(1578,851283146125410358),(1579,66498447057536491931697290),(1580,100063209406518),(1581,1085490668049457248),(1583,1288079523354746894),(1584,34156102421708652494954522),(1585,166037463359502),(1586,9187505493131415535773),(1587,6789226048228822351886),(1588,63145348291000420001371693100724346909),(1589,873796744135131270),(1590,14020102020550418202669),(1591,1035946125889290383),(1592,1035946125889290374),(1593,1040432681274695830),(1594,7158124910807975280774),(1595,1008926719497068587),(1596,69823878766432928203858114),(1597,74962256266689966742110352),(1598,73148867577785020691374094),(1599,15369437304),(1600,1878064824006098994),(1601,70371898638374),(1602,11437499272096421175334),(1603,213862125977699),(1604,128107534688406),(1605,166029410222097),(1606,127008760782983),(1607,8929305058264664907793),(1608,8486511180284925698087),(1609,1121528813870399654),(1611,2596396037224723877487777549729826),(1612,129205099249722),(1613,544998782937825309),(1614,1504258906229702670),(1615,1657395039200673809),(1616,576486593645559822),(1617,70371898556438),(1618,576517380843626510),(1619,1008885488952279121),(1620,1540279456911474743),(1621,1080966175620202523),(1622,1504264404458881038),(1624,163425616307353245215308726278),(1625,133052651946000),(1626,1089970077414260850),(1627,125356406595719),(1628,8412589094907325833362),(1629,190770636734478),(1630,56826413423925238221193362),(1631,202865264640014),(1632,4722875448457517211662),(1634,8080646800015084404883),(1635,1040455773099180166),(1636,1094503917571063974),(1637,127008760971335),(1638,12987084350772745011232),(1639,544998782937817117),(1640,136905640829109),(1641,1116996623987441784),(1643,1504261105521393734),(1644,1504261105521393678),(1645,72543851193614399494652048),(1646,72543703619657961527541904),(1647,1013422628717961364),(1648,8966153565944704819334),(1649,968374537145409671),(1650,1121524962492252266),(1651,871584749101188862991967985696),(1652,123709689503900),(1654,981886983817895994),(1655,1089950282781990928),(1657,1013429777423040668),(1658,56826413423925238221193367),(1659,8486321992267675230262),(1660,12550865077),(1661,107214464737452),(1663,123709823754381),(1664,121510666248348),(1666,7969961829223346929810),(1667,1044962120163614886),(1668,8412728724089973784721),(1669,9187577558973266985127),(1670,576519582350270490),(1671,599232500292505206097327055048),(1672,1117024664621359272),(1673,13355951674954057474095),(1675,136901480038566),(1676,9150422813659485626426),(1677,9150548930945954291766),(1678,118761685573767),(1679,1117024664621293736),(1681,136904768684215),(1685,131955691233424),(1686,1103483076057931942),(1687,9039854957905986379926),(1688,981886983817609243),(1690,1089975026223218802),(1691,8929061902373466046630),(1693,7969961814928823361671),(1694,1053925885352951841),(1696,86447125308448151752818735),(1697,1013427026764472460),(1698,534855083523247080756565164176),(1699,132503366434870),(1700,1080963972637270070),(1701,837769596718465051),(1702,157233317101590),(1703,100067638911030),(1704,8412728725739174199490),(1705,7969822201690302128264),(1706,157233317150742),(1707,157233317150746),(1711,136903225057464),(1712,75264635363083714307678375),(1713,8264992619920727711840),(1714,75264635363083714307678358),(1716,1121530463808970936),(1718,14020070494802264154141),(1720,8412526041763293757582),(1721,125356406595726),(1724,1116991675178483832),(1727,1062225701984066208323351543830),(1729,1089988765688963158),(1730,968375087236792473),(1731,13651113095330339184727),(1732,68917073748281861346967709),(1734,122105197404640455812202525),(1735,136355684065397),(1736,9150675030637351862389),(1737,124806650757288),(1740,8412526040113757872262),(1741,134706416476340),(1742,1089950282312196177),(1743,1090003059340124272),(1745,1089990967061004381),(1746,113643749955257346237980728),(1747,106390195001530327400448017),(1750,136904768413785),(1751,8412710711340798935190),(1752,103367622207080622914215958),(1754,824254950485901447),(1756,968375087236792467),(1757,1040432681274720431),(1758,69823878640316744065187990),(1760,66528171753532),(1761,183632468164622),(1764,1612345298024849446),(1765,1121529363692978356),(1769,11437499272096421175318),(1770,810742502202212376),(1771,1053941280395296874),(1772,576510784042172430),(1773,576510784042172433),(1774,1026919682631098536),(1775,1360145915297783825),(1776,119857236893723),(1777,10552519480646496944142),(1778,65892212818886506490101774),(1779,75264524642109965081100456),(1780,576519580135317518),(1781,8486484121854260568154),(1782,1008926170479853643),(1783,117657945169943),(1784,8633913996085943459883),(1785,1008905284121591904),(1787,544988887132012576),(1788,837755298705260571),(1790,117659959230487),(1791,8486186851289478258711),(1792,123154966257689),(1793,3357573159634495340558),(1795,1035926881885814886),(1796,166033436925999),(1798,3948013091778682159121),(1799,576519580135317521),(1802,3473521),(1803,183623408468015),(1804,1396163716999208998),(1805,1288061932712206361),(1806,6124994650490130194503),(1809,136904701575337),(1810,25841073651734),(1811,136355885498585),(1812,554663031879285610749623435409),(1813,411077715929216198275269310286771806912522),(1815,100953940049925980071526414),(1816,91282533493058972573622286),(1818,8302030247994227081244),(1819,7584178193),(1820,27808651491857247890653210),(1821,1288055334098911249),(1824,14942313113000029519938),(1826,15052993577442286829634),(1827,222109000056931),(1829,10847144907794660253719),(1831,1117024664487215270),(1832,123617129618052973334986786),(1835,1914089222441812010),(1836,12987016787981838319633),(1837,940899114361949886706298396758),(1838,14351864159359312551942),(1839,1121530462734844057),(1840,576522881220673568),(1841,127008760971369),(1843,62129588420650),(1844,68917073725759463754014865),(1845,8412728726287990104209),(1846,8412728714190879137937),(1848,576514084791648273),(1849,1396207697397170198),(1850,1396207703839662130),(1851,117659489140822),(1852,963874235381686358),(1853,7896039728446342111318),(1854,41210631956251515439571128432574267536),(1857,136905506881717),(1858,963866538062061654),(1859,8412728726289198366865),(1860,14351864157160289263626),(1861,9187564041576979857602),(1863,8412728728487013326993),(1864,4722884429816101527578),(1865,13872496542763753201720),(1866,238046415110161),(1868,1288059732145324039),(1869,29058523174),(1870,8590319654),(1871,235848398487574),(1872,11437526291494759424041),(1873,14942159963120948363279),(1874,1360145915297783846),(1875,12765556771654822125579),(1876,132506252443793),(1877,767614100285683728870908674075),(1879,8929264565456276480169),(1880,117659354923094),(1881,70370489188366),(1882,276877924064535709366595629264373272119742924759056390),(1883,136905574064281),(1885,517976086736068650),(1886,1585329197751689248),(1889,963849490866233359),(1890,576519582752784426),(1891,103916131229862),(1893,123709756670109),(1894,1288079525166833696),(1896,73146875104243433854066857),(1897,9187505493132220924098),(1899,75264524628598619060584605),(1902,13651135613328006242354),(1904,127558852329543),(1905,222849156487367541195838472207),(1906,9187527987483609186358),(1907,1049431081818857606),(1908,131951059804241),(1910,1558308699096408093),(1911,131956428775520),(1913,1288077325338148889),(1916,1089950282311655439),(1917,7158165463545855164550),(1918,8412544060560386654376),(1920,981863890114289680),(1921,1080983767806246939),(1922,1562799100624347150),(1923,38689205310399632579715104),(1924,576510784042172438),(1925,806214706070511642),(1926,4722848400468722704410),(1928,1693423836756484184),(1929,11142108172536586133518),(1930,1121528813870317752),(1931,981902378725490711),(1932,16617195854582279560451134473835200518),(1933,15571148995),(1935,534854781291855219797137703046),(1936,1103507265045233832),(1937,119859250946183),(1938,837769592356388891),(1940,4722803382067118170144),(1941,127006680727726),(1942,36835787227150),(1943,8264983604474263158880),(1946,1121529912375025817),(1947,995412625906122888),(1950,1080962878159519856),(1951,594245071879327059109264850984),(1952,1053962166686457949),(1953,576527280475226194),(1954,1121529913448792245),(1955,156546505898354161178027518096747805097990),(1957,125356406562984),(1958,837755299107913761),(1959,1288061931168702478),(1960,136904768675993),(1963,7626800101776549144912080545464376),(1964,132506386333864),(1967,950329897300754523),(1968,1414189110826229789),(1971,837748702038147105),(1974,1008885488952369248),(1975,481935190055428110),(1978,131953543463056),(1979,8043483048051938164750),(1980,1288082823701569558),(1984,3579078221850168442897),(1985,1116996073963004024),(1986,981883686357368922),(1987,810740302105157656),(1988,810740302104764449),(1989,85772108308513),(1992,1080990361923018823),(1993,86446239720610822038487056),(1995,1117012566838542363),(1999,810742502202146832),(2000,74959009274894138131316768),(2003,12987084341976249335840),(2004,1288055334098878481),(2008,10551929449170115698705),(2010,86446091957475162175307802),(2013,83572548182049),(2016,8929075414271926919334),(2018,56826155056903920744022156),(2020,6789212565475876470904),(2025,981888633891168346),(2027,3800425643782279733262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c410c81ef0cd1 0x1f4c2e8883b070e 0x3d45d242198da6 0xc4c4a088530577) (w 0xafc348832f0972 0x20ec47c82c50522 0x1be43e98219003e 0x19401986ad0da6)) (q (w 0xdac5b4421980aa 0x21421fac24d1396 0x20b4189893f0576 0xa4415f8691065e) (w 0x18d41fa801f137a 0x1f1c3fc86f9113e 0x385435686d30d9a 0xcc10c88f712d6))) (q (q (w 0x2da210cc05500ca 0x10a600f83f5849a 0xc4c4a182bb10a9 0xafc348832f1062) (w 0xaee47d82c50522 0xaec00f8bef07e9 0x23ec35686f912e6 0x15403280330432)) (q (w 0x10e42c28c028433 0x854231862d09b2 0xaee36987d30ba2 0x13d427681e3080d) (w 0x25ac42885f51396 0xaec44f895711ee 0x283c3e987f9151a 0x9c35686d31646)))) (q (q (q (w 0x19417c82c5003e 0xcb418c80550c6a 0x7a0f1c219066a 0xa5c418828d1bbe) (w 0x23ec79e86ad141e 0xcb419981e312e6 0x21ea0f1c0650432 0xd8c21442198902)) (q (w 0x23fc35683870dca 0x344c2d88c828577 0xa34314801f14fe 0xaec19683331af2) (w 0x1b343e387f90432 0x182c47f8e150da6 0x78c4b8897b12ee 0x2c5a02ac06500aa))) (q (q (w 0x3d5c3f8846d064e 0x1f5c3c6899117f6 0x22144748c9f0fa6 0x23ec47b85d10cae) (w 0x1a920f1c69511de 0x221c16981e30b7e 0x23dc47d828d051e 0x207c34a8ced0cae)) (q (w 0x36145aa88410522 0x9c4118838305ca 0x23f443183871f82 0x78e03280550066) (w 0x8664a98c6910d9 0x336a15dc45f0b09 0x1bc2018219153a 0x1824303839503d6))))) (q (q (q (q (w 0x1b443fc8a371326 0x7dc35686d31646 0x338c14882850d2a 0xb946c28db916aa) (w 0x3f0413882310706 0x154019838706c6 0x1a3c0f180650b2e 0x26bc7ab406f80aa)) (q (w 0x78e18c88fd0cae 0x370210cc5d10c59 0x25bc43982c586da 0x160421c85350432) (w 0x136401383390b0a 0x385436683190366 0xc9e032806f03c6 0xc9c1fac28d003d))) (q (q (w 0xcb436987ed0c86 0xc9e03783190666 0x16041b685351b81 0xc9c4c6897910ee) (w 0xc640f181b309b2 0x1a3c032806f066a 0x7bc768406f80aa 0x14d42c0831083c7)) (q (w 0x38546e0882b0d9a 0x381c5a98d7309b2 0xa3c1448cb51b22 0xe041bf816b0522) (w 0x1bc1c383631f82 0xa346ea431180ca 0x9c00f89fd09e6 0x30841c983ae864f)))) (q (q (q (w 0x155c2ae81f517aa 0x2b0c2c285810c86 0x1b4c19c84d90fda 0xcc037832713fa) (w 0xccc19a832d0632 0xdfc0b543118622 0x1941c382c702d7 0x161421c8b1e858f)) (q (w 0x1ab44a884d9011e 0xa3400f80270366 0x3cf442a82971062 0xc6419683350666) (w 0x1be0378311058e 0x2a742af8c0519bd 0x154347806e8367 0x2740de81b680df))) (q (q (w 0x39c02a42c782b2 0x1b4c3fc86ad0da2 0x1bc0328b23146e 0xc9e34a89468623) (w 0x5ae372816b070d 0x23c0e189c7064d 0xa5c1468835003e 0xcd41998d7910b2)) (q (w 0x1be4188816b065a 0x19447f80550d5a 0x15602a868f00de 0x20bc677818b1029) (w 0x7ec23c40659066 0x1ab4037ca0f0502 0x2efa0c5c09d0b32 0xc4643688f106da)))))) (q (q (q (q (q (w 0x2b84055813110a5 0x19463e84471c6e 0x1be436d87f9036e 0x328c04e86ad0da6) (w 0x3e4c2238b1e80cb 0x1be46a0849715c2 0x3aba098c09d0d5a 0x30cc47843278666)) (q (w 0x101e627894e8673 0x10a61b6815906a9 0x2efa226c08f0619 0xaea240c0270d32) (w 0x17241e084cb1586 0x7c410b823b1b7a 0xaee1c3827117da 0x120415d829d0911))) (q (q (w 0xe1c1ba827106c6 0xcc02a86970b32 0x25444d482ba8903 0x9c240838706ea) (w 0x15434b8599003e 0x6f443c44818066 0x3a7400f448990ae 0xe1c2408fc103f6)) (q (w 0x16144e7845e8903 0x328c26c80f51586 0x62a1e4c9510792 0x1a5c240801f0666) (w 0x14d42b7418b80aa 0x123c03283c8892f 0x12e604e8ab480cb 0x375c443836d02b2)))) (q (q (q (w 0x2aea265c297061e 0x114c5168d09153a 0xccc19684ca88a7 0xc6403284cb803e) (w 0x9c0198481066a 0xf22032c18b003e 0x1a5418c848f0262 0x221c6678f848263)) (q (w 0xa5c276c30f196a 0x1a540988333065a 0x62c00f802700ca 0x1960198481066a) (w 0x4c642081bd1c49 0x38940de84b910a5 0x21da098c13102b2 0x3a6c3e487e90c16))) (q (q (w 0x3d4098886310ea 0x3b1c189869103f6 0x9c41c182bf065e 0x7c347838706c6) (w 0x23e471b881e8263 0xc5c32784788317 0x379218bcca301ea 0x15ec18b818b03f6)) (q (w 0x1a44265809d091e 0x7c09883350666 0xcc032868f0d26 0x19602a878b00aa) (w 0xc5e4a78f6d12a1 0x6c3cd8e370ee9 0xc5c6a1848d0b5e 0xb0c7e2817502e2))))) (q (q (q (q (w 0x3004151827304da 0x7c0138333065a 0x5d61bc8697070e 0x267c6f984d9039d) (w 0x9c0ba8297039f 0xc641968333003e 0x1a5c3498379070e 0x5d603280550066)) (q (w 0x9141a885db1d69 0x9fc0db86790496 0xc6407c80f71392 0x283c37c87ed14ea) (w 0x1b4c5918c6714ae 0x214c07cc6570d5a 0x228c48b895b12ea 0xfdc3e242c39bd2))) (q (q (w 0x17dc69e860b065f 0x62e04e818b0586 0x215441881c30791 0x23f438b89748587) (w 0x160c26c843915c2 0xc5c0c585570b02 0xb0c00f809d004e 0xcc03280270b5a)) (q (w 0x1b6419a8319003e 0xeba0c5c05502ea 0x3e218bcac3185e 0x225c42589531c02) (w 0x7c47889491212 0x350c0d9831681f3 0x16946c9838104e6 0xc5e63184791492)))) (q (q (q (w 0xcb419a85ad01f2 0x7c01383270db2 0xc640138a0b0586 0x62c04e8695066a) (w 0x1940ba801f0db2 0x3f0207cc03300aa 0x62e1c3837f117a 0x62c18c832d039d)) (q (w 0xcc02a8327004e 0x3e414b8175003e 0x7ec74e41cf80ca 0x6ea161c3871f82) (w 0x27437c8ecd025a 0x37544d181690d5a 0xcd44438d911f0a 0x1a541618319065a))) (q (q (w 0xc9c07c8297039e 0x3e60ba801f00aa 0x2fb410b814d16c5 0x207c66088ee829b) (w 0x1c346eb41cf91f2 0xb0e1b183811fa6 0x337c54e83d9075d 0x11e452480f10c9a)) (q (w 0x31e2078c30b0232 0x6cc51684d51586 0x7d46a180f1145a 0x73c16182a304e6) (w 0x27419a832d0672 0x9c0a683330d22 0x7c02a868f0066 0x250c0e18e0c81e3))))))) (q (q (q (q (q (q (w 0x23ec4b988551062 0x53419a869101e2 0x3c602a868f003e 0x221c04e86910585) (w 0x46614b838706fe 0x3e14305809d065d 0x1a444438f3d1bae 0xa7414b8119065a)) (q (w 0x7c07c868f01e2 0x152032c06502ea 0x1f7a032c0650f16 0x111c1998a9500de) (w 0x1a5c4bb88350576 0x1be466809d12f6 0x1bc7c1829d19a5 0x160a037c6970b32))) (q (q (w 0x1c5429a80f508a6 0xd8c447815918c2 0x27422488351f06 0x25ec4b4897714fe) (w 0x1bc47f8327119a 0x266418b877c81e3 0x1bd44f98a371436 0x5a40e181b70de2)) (q (w 0xcb419a808f10b2 0x23fc19386d9106a 0x3c434a894700de 0x154466802712aa) (w 0x129207cc0650066 0x216408cc3350a06 0x21ec04e8f77037a 0xcc013895511fe)))) (q (q (q (w 0x3e47c1874d00ca 0x1bc19380f10d2a 0x9c4aa80550066 0x1122037c065119a) (w 0x132c09840f1811e 0x25dc47f80f1106a 0x194466897b0d1e 0x1d34019806f0d26)) (q (w 0x3c441a8f83053a 0x1a3c349897711fe 0x1944bd88cd00de 0x57202ac0550f16) (w 0x1961c38b5506ea 0x162c1fd89e716bd 0x32d46c88e0709b2 0xcb44cf81f91bae))) (q (q (w 0x29d4032806f8632 0x12a40138c5b1646 0xcc34b829f0532 0x162c054406580aa) (w 0x2c8c53a86570c7a 0x21e421488fc8153 0x2d5415282350152 0x7c35686d1053e)) (q (w 0x355407a8c308153 0x26ec50e8ae109b2 0x3d844ba40f9803e 0x23c2098c87911fa) (w 0xcb461e414d858e 0x21b414c8df302bb 0x95c50e884b029a 0x15414f80271376))))) (q (q (q (q (w 0x2a418c80f8829b 0xa8400f8131091e 0x2a635686d10232 0xcb41c38ad116a9) (w 0x2a434a829909da 0xcc0a68055053e 0x62a054c065003e 0xa6414f803300de)) (q (w 0xdfc34d406f80aa 0x15745ff40f9870e 0x13644f38581167e 0x5340378695133e) (w 0xcb40fc8319003e 0xa64019806501f2 0x19602a829f0152 0xa646698b9b1af1))) (q (q (w 0x39c39f406f853e 0xa64331816a8153 0x1fe43ca86d10152 0x1bc36989bb0d5a) (w 0x15403288cd053e 0x2a653386f080cb 0x23c41888c771649 0x23c4436836d02b2)) (q (w 0x1d4a073c01f004e 0x2fec354865f0cc2 0x1a544a2854500ee 0x28dc50d81310852) (w 0x6dc37886e913e6 0x21e447e836d02b2 0x15146b640f990ae 0xc3c62f8f848263)))) (q (q (q (w 0x26ec6338a1d065a 0x4646ea81bd013a 0xc3c34c802718b6 0x53614f8299112a) (w 0x134c14c853109d9 0xcb457084d90b02 0x295c07a8c670632 0xbe404e848f01f2)) (q (w 0x53408c829f096a 0xcc0a680e70542 0x398c33c40e780aa 0x283c14087ed03f6) (w 0x1ab404e83190da6 0xde42cc8d91070e 0xa6414f8697112a 0xd8c78540f980aa))) (q (q (w 0x37520a6c3870626 0xc6419a8ae1025a 0x271c0dd80f5029a 0x5360b489bb143a) (w 0x534507879f1f09 0xa640ae88870d5a 0x3e40ae8cb5013a 0x19414f80e70532)) (q (w 0x26d41d740e780aa 0x3e634a85530aaa 0x1bc17c82a1017d 0xcc57380f90a6a) (w 0x9c4aa8969124a 0x5746bc406f80aa 0x7c073806f0532 0x19602a8065053e)))))) (q (q (q (q (q (w 0x9c478840710d9 0x23c62f406f803e 0x2fe4778863103e 0x287405f809d1bc5) (w 0x464150848f1376 0x1a3c348801f00de 0xcc03280550d26 0x1ab45078e088067)) (q (w 0xa640ae88871bae 0x1a4c00f829f0066 0xce02a80650d1e 0x218c47c80a9017d) (w 0x1d3c391406591de 0x105416f82b70c32 0x1dc35586a9048a 0x15141ab818f031a))) (q (q (w 0x21d4429836d0852 0x1de3ca8bc280df 0xca054c33303c5 0x2d72019c0550526) (w 0x13844a840558b16 0x23fa05fc97b1266 0x7ec13140e78ffa 0x4662218c9c81f3)) (q (w 0x51a0a6c5351811 0x217466b416b81d6 0x75c0ec864082eb 0x63e2378ea68317) (w 0x30aa0d9c4a7167d 0x11cc7a341cf8b16 0x8d60058b0a83c7 0x133a12bc5011871)))) (q (q (q (w 0x117a151c3970726 0x169c45042bb8566 0x16a431942c384ea 0x162c55142c78b4e) (w 0x25a449283ae85bf 0x374a185c50109fe 0x116455543119342 0x600080fe862f)) (q (w 0x3fe0ed81e708f1 0x23844308a5f119d 0xcbe2f08c3e864f 0x379c2f082310b89) (w 0x12842568652866b 0xf261ed84ce8707 0xf664b0891d075d 0x5240a782ed01e5))) (q (q (w 0x5d60ba8bc281e7 0x133a203c8ef11f2 0xf941ed86850c8a 0x11263578678882b) (w 0x23ec57f86b11221 0x116647788f910c6 0xee01d803709a9 0x250443a8a6b1119)) (q (w 0x9141258f2d12b6 0xc344e4820303fa 0x1bc44f98de10502 0x11ce6f186f51332) (w 0x7a240c6af1221 0x12045e144a5813a 0x1abc03789408903 0x378400f8a7f049a))))) (q (q (q (q (w 0x1abc358897a80df 0x1412276c0330997 0x10e4349809d147a 0x3d427ac4a908b6) (w 0x128426783b109a6 0x3d62298c58519e6 0x28441c18a270676 0x14c42478111026e)) (q (w 0xeb455084af0d26 0x116c25084d31586 0x4de6798d010b0a 0x2741d6c291003d) (w 0x1bd44f084350a63 0x2f04424457b826a 0x165e0de820f10a6 0x3d42988a3d0375))) (q (q (w 0x4dc22f8de10762 0x134c2c284391586 0x33cc68084a1099e 0x218c0ad8406826f) (w 0x123c27a440791de 0x5d443a44f588b6 0x1ac46f0859710d6 0x13d422f857b041e)) (q (w 0x3d42038137022e 0x128426784d30762 0x16145618cf30872 0x1a4c34785351a02) (w 0x25a40b48480822f 0x2afc49e8c3912ba 0x157434785350b0a 0x2bb44ae4137822e)))) (q (q (q (w 0x2444124175927a 0x213a203cf0914ae 0x14aa240c8dd01f6 0x22bc49f44f582d2) (w 0x13d44a08943128e 0x19342e189bb0f2a 0x105426784cb08ca 0x10e434783e507b6)) (q (w 0x25743588c14882b 0x15ee5fc83d9127a 0x1a3c29a8585082a 0x4dc08b855f0aba) (w 0x23d44f38bf8826f 0xf6c7af84ce882b 0x105447d86b10b0a 0x23d447788f917f2))) (q (q (w 0x1a4c3478535026e 0x32fc54a4117822e 0x1e3460f8cd6826f 0x2dba20ac3f71462) (w 0x23644a7884b1bda 0x3ec58c45af9f42 0x16bc46b88251092 0x3e141268e028b5f)) (q (w 0x16ba2d8c29f1bae 0x30ec1c3833d147e 0x27414c85b106fe 0x212a2d7c293003e) (w 0x37ca2dfcfbb1c02 0x16fc61d85c99686 0x5742d745d7853e 0x7c04e85d70b62)))))))) (q (q (q (q (q (q (q (w 0x158c29a82990526 0x16be150868f022e 0x250a2fac41516e5 0x119427a460796ea) (w 0x3d43ce84d30f1a 0x186635980bd0aee 0xeb2321c37f0961 0x1be441386459d9a)) (q (w 0x2df40b487970eda 0x254449c894f1bda 0x1e5c37c86448c9b 0x17d41fb8ee916fa) (w 0x1acc29a86070a6a 0x25cc22186188c0f 0x14d432686071282 0xd0406646078d1e))) (q (q (w 0x182c5e64619809e 0x2a2c1d68ca68c8b 0x1e4c3c687c70c8a 0x37b4358860b16fa) (w 0x193e4a88939129e 0x250a331c6b31829 0x198e359866318a6 0x30ec14b86191bad)) (q (w 0x7140e38853105e 0x14d4303864f0cc6 0x45c2d785630d1e 0x30ec14f88868b5f) (w 0x11142fa8bc50532 0x158c29a82a1103e 0x1acc34788f911de 0x1a4c2d7811711e2)))) (q (q (q (w 0x110c20a86448beb 0x23e435985f511f6 0x45c2d788f111de 0x45e349868f0a6a) (w 0x38e220ac24d003d 0x16be1fb815f06da 0x2d122fac4cb1221 0x132c4a1886b0c16)) (q (w 0x286c239806e8c0f 0x1bc418686e913e6 0x7c04e8de31bc2 0x13fc1638bf90526) (w 0x18d42be85010a06 0x188c08b86930d1e 0x209c74a879680df 0x37b41508b7d02d2))) (q (q (w 0x14d40378939129e 0x2f0c303406f8d1e 0x3c22186cde10bea 0x13b4470847381f6) (w 0xc344a088530996 0x5d427684808beb 0x140c27f85f517f2 0x1bc32685350a02)) (q (w 0x1be08b868f0a6a 0x2fe40bac2a1091d 0x15f428184ff058e 0xa8414c85d68903) (w 0x120624085630baf 0x132c186859710e9 0xc342af857a861b 0x14d4280850309fe))))) (q (q (q (q (w 0x1bc240864f094e 0x1be08b868f0a6a 0xe1a186c6b30ae9 0xdfc61d851f0d06) (w 0xa4c00f809d0b62 0x1a3c2408b010532 0x107c1d583a30ac6 0x129c03785690ac2)) (q (w 0x30544a1451f822e 0x1e8c3668a948ac7 0x158e2b184430ae6 0x14d42b18c0912e5) (w 0x1bc28f86b309b2 0x192037c1170d1e 0x261458083e917f2 0x28cc2ba406591ea))) (q (q (w 0x19447886b3163a 0xa4c40f801f0122 0x136429a84810542 0x1a3c47c88ef07ee) (w 0x1960378693022e 0x23d427f8bf908b1 0x1206148881e88b3 0x158e048851f803e)) (q (w 0x11644788af5013a 0x23e41fb806511f6 0x45c26c806f11de 0x196349868f0a6a) (w 0x1d62037c32314f5 0x220c191806f0586 0x140c35788450066 0x136407a857d0a02)))) (q (q (q (w 0xa8c51685610616 0xe8400a8019073e 0xe64007839d0726 0x3282032c68f00ca) (w 0x2d9427a406f840a 0x34344a7411782d2 0xc2e150881c8587 0xe8620f84230bd9)) (q (w 0x2f0a22cc4570b09 0x2ab22b0ca9313ee 0x300c4a8457b8686 0x16c622189428b2f) (w 0x30ec146828f1b25 0x181e1fb8af68beb 0x30b230ccecd1271 0x19362d281f10b4e))) (q (q (w 0x193e07581110291 0x181a331c1bf0035 0x3c145fd46698b12 0x1a6e0ad885e8ce7) (w 0x1a064b98f030d01 0x2e0a36cc09d00dd 0x3ec65146db888a 0x1ba627487da8dcb)) (q (w 0x134c26a84651795 0xf1410e85cc8e1b 0x1c5e07d8d548e2b 0x1b6a391c8e310aa) (w 0x96c0ee46db838e 0x6ce25081b283bb 0x96e4b6820511c5 0x1b664b686d911c5)))))) (q (q (q (q (q (w 0x302239fc6b31ddd 0x24440f474d89b2 0x1d4e0e288408e9f 0x35523acc13b033d) (w 0xfdc36d476d9402 0xfdc65d85288db7 0x132626483128efb 0x19459f81b31a1d)) (q (w 0x4c4540888c8367 0x2fe46c48c2e8f17 0x1e4e01b8db48f1b 0x56c3cfc6991289) (w 0x1ec655281b28f47 0x14045a88c431882 0x1ece4908965126a 0x232c4b78ef91fad))) (q (q (w 0x215c15082931732 0x136454f85150846 0x24844b285850b06 0x145424447b38f66) (w 0xd1424447c3830a 0x1ecc3e18587116a 0x190c65a47b3830a 0x1ecc43c829f0532)) (q (w 0x12ce2f484b28c87 0x32d214dc33d0535 0x142c259829b0532 0x24844b28643157e) (w 0xd0c45f84b28c87 0x35523d9c1ef0bd2 0x1f0e26087890df2 0x404181876b0869)))) (q (q (q (w 0x213c46e8093076e 0x2afc4158959125a 0x13023b5c43908b6 0x240c61447c5961e) (w 0xafc7e447c9925a 0x1f2c26486528f97 0xcdc34385e90532 0x24f2264c6910ce2)) (q (w 0x10e44ac895d0fee 0x1e144f085831852 0x194c1cb8dfd0982 0x1e9c264851509b2) (w 0x140434887c90d1e 0x160c3b584a88bd3 0x140418c89d90032 0x160a3b5c2a50a2a))) (q (q (w 0x1dac34387858c62 0x132434985e90ed7 0x194a2f4c68f0f4e 0x13242f484650ed6) (w 0x17a6349868f0f4e 0xa646c981f9065d 0x17a46b4829f067a 0x7e4614432f8a02)) (q (w 0x199c2d58299053e 0x284c261432f865e 0x16022f4c101040a 0xcbe3218bf7065e) (w 0x11542f3868f1601 0x1dae3218c39065e 0x7e41c18bf919e5 0x30e414c8d930242))))) (q (q (q (q (w 0xcbc741876b0966 0xe0e32186910c86 0x11946fe848f0f85 0x13644fd82e50ca6) (w 0x12ce00f8359070e 0x12cc5fc837f03f1 0xe1c15082990526 0x1e9c33f86830992)) (q (w 0xb1c14f8bbb1602 0x1404321868f0d26 0xe0c2be85150a22 0x24c2f4432f865e) (w 0x38bc4984383876e 0x327449344b387ee 0x16e446b44c9927e 0x37e22dcc93f124e))) (q (q (w 0x1e5a2f4c1b5131e 0x34bc5d0464397e2 0x1ac479e467f866e 0x1e9e1a1833d0ed7) (w 0x21dc499846f0ce5 0x6e2339c6b11286 0xdc11a47c38122 0x1c0e3818434846b)) (q (w 0x1d6a3c6c5570f19 0x1a223e4c4eb09e2 0x10d2198c3311a5a 0x14e42bb47d5813a) (w 0x32242f547d78876 0x1f7e07b86c68fb7 0x10cc72280630d8d 0x27040dc47e98aee)))) (q (q (q (w 0x1d423fbc08f0fe3 0x25ba249c4930192 0xa7465a47fb9412 0x1ffe1c0837f0ffb) (w 0x54c07a8e9f1375 0xa5c3fe48018d72 0x25e242ec0ed1077 0x32cc46582a11002)) (q (w 0xcec65a48019066 0x15a4714485f8682 0x1a64168488d90f2 0x223433582f701ae) (w 0x354c01381a3094e 0x1ae4076837f0a1e 0x2c44658979196a 0x217c14882a1053a))) (q (q (w 0x21e4490807f0102 0x21743ff819e8a1f 0x542287c8790a1e 0x143a335c1a1130a) (w 0x70442b88331002 0x1ff2287c1c5038e 0x30ec65a47fd81da 0x1ff442f8147009e)) (q (w 0x7044198879052e 0x215a287c50f038e 0x67a287c50f038a 0x2e23fec0ad070a) (w 0x6a20cac57d032a 0x20062c180b5816a 0x6565fc83eb0329 0x160c68484ab1001))))))) (q (q (q (q (q (q (w 0x248428789531cd6 0x39ac0ca87ff12ca 0x2594490850f12a6 0x2cdc70e875e832b) (w 0x32d4165823301c2 0x68c03c80b306fe 0x1fbc255849f0342 0x24d426c85831a12)) (q (w 0x1ad401988e5153a 0x2eb47358a9f12fa 0x143c4a989651242 0x5a40b382b88957) (w 0x28743af81bb003a 0xb8c4dd89bf01c2 0x232c65a809d05a6 0x1e40cd8291053a))) (q (q (w 0xfac4a284870172 0x15f45fc855d0aae 0x28c53081950956 0x247c35a803311ca) (w 0x215c54e893501fa 0x2eb47358a9f12fa 0x2594490850f12a6 0xa844bc401d8632)) (q (w 0x54c0dd401d803a 0xbb44dd87fd143a 0x24d407e829d196a 0x298400e808710ae) (w 0xa844bc86b50066 0x39ac54f897d153a 0x24842878953175a 0x54c759401d92ca)))) (q (q (q (w 0xa7461e8cb4832b 0x25ba00ec01d052e 0x10d40fd85b30b96 0x20cc77c8281193e) (w 0x740e188328957 0xa0200ec48910ae 0x2e2c5928a0f1506 0x247c4b18ef90d5a)) (q (w 0x34d447e815f0913 0x217c465838706c6 0xa8414c829f0526 0x2514357803311ca) (w 0x2fe4552897d10f2 0x25942c285830a2a 0x143c4a989d51242 0x6fc43c47ef803a))) (q (q (w 0x14342c08bf90ffb 0x1fbc22d8abf1066 0x254c490896513aa 0x2ba3f7c01d0a1e) (w 0x32d41788147005e 0x12240b48944805f 0x122c47289b30a66 0x3ac01988fd0b06)) (q (w 0x1ad4599819d0322 0x51c0df897d10f2 0x140c28a850d1196 0x284414782391066) (w 0x25e400e8965053a 0x254c1c383630fde 0x1eac3af40af8a1e 0x5fc59280e10486))))) (q (q (q (q (w 0x3a3c0248555090e 0x144c2868833005e 0x6fc358850315fa 0x21e40a5814702b2) (w 0xdfc17282f111fa 0x9c40578cb51a6a 0x24844b2838706c6 0x25e400e850f12a6)) (q (w 0x1ff4419402f8fde 0x217c1c2829719be 0x254c490896515fa 0xbc00e81450a1e) (w 0x283c3e984aa815f 0x26ec35686d30ede 0x6fc43c8bf907b6 0xa3414b88cb1066))) (q (q (w 0x16042c284391a3e 0x217c4be86b5015e 0x25940178341068a 0x7428789531242) (w 0x6ea017c7ef12f2 0x6540cf40af943a 0x20cc0df808f10f2 0xa3414b82731196)) (q (w 0x4ec42f80f5070a 0xd144be86b5005e 0x6563f78979003a 0x23f44dd81591d3d) (w 0x1ac414e88cb1a6a 0x21e40df88331966 0xbc07a87ef12f2 0x1222245c195070e)))) (q (q (q (w 0x160c210866b02a6 0x232c019855f11ca 0x1ac428a8afd027a 0x32d4508828f0472) (w 0x39b45998c3b11fa 0xe1c1b182710916 0x24844b2802f032a 0x25e400e850f12a6)) (q (w 0x144c22c401d8fde 0x65657e8586805f 0x1732244c68d0065 0x11bc572448b8436) (w 0x143e1d887d48957 0x2be2289c46f0a5d 0x28dc1ab852f04a2 0xee41d9854313e6))) (q (q (w 0x2e74337878f0de2 0x150e1fb815b0122 0x7a335c10b0e39 0x2904260475f8516) (w 0x1e3e10281010b6e 0x1eae10282af0fc5 0xd5a3f1c5e11e35 0x1f123f7c26b04d2)) (q (w 0xa8c48147c5855e 0x1ffe2c587aa8ffb 0x2daa42ecd0f090d 0x6400d488d9e36) (w 0x3294467488f802a 0x131244ace3111ee 0x17a447748a188de 0x139c5ec4135826a)))))) (q (q (q (q (q (w 0x22be28885ea8bd3 0x10ca45ec7870989 0x320459144b38966 0x14bc1fe8f18917f) (w 0xecc51b85410a7e 0x1fd45918a4b0772 0x16741fd43fd87ee 0x7642ff48c18b46)) (q (w 0xe2c1fe45ff83aa 0x17fc23787f51182 0xff61fb8b23151a 0x14bc0dd842f0989) (w 0x16cc2e5892e885f 0xa0464f81fb0b9e 0x211a2ffc3b10122 0x3a144e388c18386))) (q (q (w 0x17fc00f869711da 0x10d421983f71262 0x4da2ffc091088e 0x1a5c498813787ee) (w 0x24a42448846918b 0x21a41ac81c1037a 0xa844ce89330d62 0x24c46c18496918f)) (q (w 0x1ad434b86931002 0x24cc17681bd10d2 0x24dc19d88470542 0x231c1ba8387067a) (w 0x125c0e28928892f 0xdd41c3833b108e 0xa744484497918e 0x203224bc297092e)))) (q (q (q (w 0x71c4944801955e 0x2cca463c4971046 0xcc1ac83791186 0x30a421089330d6a) (w 0x2bf471a89370b06 0x24b448185150a1a 0x3c8a286c185118e 0xd62461c927118a)) (q (w 0x300449988c3197a 0x10e42ab829904da 0x16142c088911cf2 0x22ec761850d1422) (w 0x231c24b8e851876 0x6fc434426d8016 0x125c411826d1187 0x224435a8eb084db))) (q (q (w 0x2302462c9370066 0x9b624b882304da 0x21a4423850d1421 0x125c41181bf0386) (w 0x39e4461450d918e 0x143624b88230a1a 0x1f74199832d1189 0x32f2199c50d070e)) (q (w 0x27741b086eb01a2 0x22447a581bf10d2 0x9b424b8823125a 0xe1c11b833306b2) (w 0x9b419d88c084db 0x9b624b8823070e 0xd6413683791185 0x9b624b88230666))))) (q (q (q (q (w 0xcce4ea8bf91209 0x1ac401384891251 0x22ec73c829f1266 0x12261ac8e851802) (w 0x1b6a24bc3411665 0xbac2b2450d8a76 0x159619e8f4485d7 0x1b6e1ba83771121)) (q (w 0x211e30586b11651 0x2272460c69306b1 0x37f458c48c38886 0x1b6c1c348c59046) (w 0xad443448c7853a 0x1ac435686f91666 0x22ec761835904da 0xb3215ac359118e))) (q (q (w 0x37f43b640df81be 0x16641198c2c8edb 0x39ea119c6971a0e 0x9b43b648cd8676) (w 0x24c652476d91aa 0x22ec14b88231213 0x202c53882329223 0x244449788c11b06)) (q (w 0x1ac418c88d51206 0xd1449b88cd06b2 0x55c49848cd856a 0x240c1ac86970466) (w 0x1ac440686cd056a 0x2354102892f1182 0x22ec466876d1176 0xd620abc2b50632)))) (q (q (q (w 0x39f455e42b58d2e 0x21a47428291051a 0x14d429d85451252 0x24c40ab89370e5a) (w 0x1fe434c8927126a 0x1a4c35882b50da6 0xa34351476d86b2 0x55e0ab876d051e)) (q (w 0x195475b88c71189 0x9b472d86a71252 0x24c430586b106c6 0x55c36d8343056a) (w 0x1db63588b2706b2 0x1a9c2a284111b05 0x24dc36987f91526 0x21a4358860b0eda))) (q (q (w 0x24c40ab836306f2 0x39dc0abc359056a 0x1db615a85988823 0x9fa460c3231345) (w 0x3ed2462c2a11d86 0xac449b8a790192 0x80c4978a6f1bce 0xb4c1408ca503fa)) (q (w 0x231441188910126 0x24ac14c82a1053e 0x24cc46a826d1202 0x283c3b6893502ae) (w 0x202c3f286ad0df2 0xad449884111176 0xa7c36d86a2856b 0xad435789370532))))))))) (q (q (q (q (q (q (q (q (w 0x55e0ab893306b2 0x55a15ac3f71001 0x22920abc3590d26 0xd6646b88e108de) (w 0x1d6a208caa50b01 0x1d6a351c4db09be 0x3d2a36dc441087a 0x1d023b6c387046e)) (q (w 0xedc59647418d66 0x229661588d69003 0x2022210c4210341 0x115455248bb8cae) (w 0x20c414888c8918b 0x2326048809d118f 0x247455285110995 0x140426548cd92c2))) (q (q (w 0x1a04347897891ab 0x14544a1820f0ce6 0x21dc2c18585119a 0x132c25a84391192) (w 0x258448e84cb18ca 0x23542c246738872 0x8ce34982329193 0x10e446486731265)) (q (w 0x14043d8467392a2 0xfdc5de48c996a2 0x233641889731dd2 0x21d246ac3fd1285) (w 0x3c5c26149018a8a 0x5a447d4911897e 0x2d3435649139286 0x26063db8a72925b)))) (q (q (q (w 0x20d24c5c2af1679 0x1f724c6c8130646 0xd3434d417b82f6 0x1a6e4fa8428869b) (w 0x26ea4c9c2af1c36 0x1cac6e9499d8d62 0x56435e499f8986 0xfa42f546bd8852)) (q (w 0x1314248847a9343 0xcbc4be49b38986 0x270635886af12f2 0x271614c829f1969) (w 0x51c0a583eb1535 0x2736047871c9397 0x250a3f3c7e70981 0x2eb476946818d02))) (q (q (w 0xedc45049d197f2 0xb3e16789509143 0x12324e9c78700e9 0x2cc434489d98946) (w 0x3ba4653895093bb 0x27de5468c2a93eb 0x19c419b8c7f1df9 0x209c2df89cc93fb)) (q (w 0x28a661c8e869403 0x1a0643b809d0d01 0x10d2519cabf0c65 0x24440e4a35888e) (w 0x1f8e3f1891c947b 0x3662520c1010985 0x1f2a52fc29d04e2 0xa743ee8fc104e2))))) (q (q (q (q (w 0x298668b83370ce2 0x2a4a34dc69b1605 0x3ec44344a6794ba 0x2fb2538c815106e) (w 0xfa44034a738462 0xafc74185651a2e 0xcb47638386857f 0x29de3578d78900f)) (q (w 0x113253dca3f0065 0x1abc669444d82b2 0x2a2e53b8b9b1503 0x20d254bc4e10ae9) (w 0xea43f04a9b8122 0x2a8e35c8da68fc3 0x3332553c6b31f4d 0x15142d74aab8d72))) (q (q (w 0x29860bd8a608b5f 0x17b2556c2c71601 0xa8c59f42c7858e 0x2abe61c8c068bdb) (w 0xe8252cc20f14b1 0x1ac42b743a18746 0x2ac63598b2e8adf 0x6ca4c3c6b5130d)) (q (w 0xe3c24941b38546 0x244625a89108927 0x29c20f1c38f03c5 0x30e418b4a71891e) (w 0x19163588644862f 0x23d8c2a30f61 0x6fc2a140018006 0x150e35987e88007)))) (q (q (q (w 0x8523d3c7a70995 0xeac1d042158d6a 0x1fa635788ba8743 0x235cc6b91cc1) (w 0xcec0064001800a 0x30ec3b640058682 0x2ad61b58c6c9177 0xe142f9c5f313f5)) (q (w 0x132c14f8a7b136a 0xa6453b4ab98066 0x2aee2658387065a 0x2aea55ec6af0065) (w 0xebc34c829f1572 0x154c55e8969124a 0xcc26585550aae 0xcc265829314f6))) (q (q (w 0x5742f945538d2a 0x12a46bc8279070a 0xa7c55d8cd30532 0x22322f9c0330996) (w 0x1a5434885990c62 0x2b9c2c18acf0be6 0x132c2a98969124a 0xcc3578a7b0066)) (q (w 0x17ce35789468aa7 0x132253dc6af1069 0x12a426544b38966 0x7c1488a7a8993) (w 0x3e7a55cc09d0122 0x2ae40194abd8122 0x2b0653b80329573 0x14b2565c6af11fd)))))) (q (q (q (q (q (w 0x1abc43d4ad19976 0x6ea56cc5f302be 0x3d40fd86cf8d9e 0xcb455c88070626) (w 0x29dc55d82e50952 0xa7c5458acb15b2 0xce2a980330532 0xa64019815d1581)) (q (w 0x3dda019c4ed053e 0x24cc476826d0bfe 0x2ba196c9271046 0x9b46ed40af82d2) (w 0x13b6493882311da 0x20944a18517127d 0x27f40194553924e 0xbcc6b084a48bff))) (q (q (w 0x24c41849fd900e 0x1c7c50e8a589517 0x140400f809d0502 0xbcc0fd8ba11ac2) (w 0x1cfc4fd868d100e 0x614358817b0fba 0x21da346c033066e 0x17fc0ae8a598d62)) (q (w 0xcc19b8acd0462 0x28542614ab98d1a 0x285255dc517142b 0x25b40498c9d076e) (w 0x1ac441886731266 0x1364280864916ce 0xa3c2bd8687003e 0xc5407a8d170476)))) (q (q (q (w 0x57469b8a610ad2 0x5ec39f868d14b2 0x285601983371572 0x57450a8acd0bfd) (w 0xcc19b868d14b2 0x9c44fe85fe8d1b 0x283401987dd066e 0x7ec1798d61003e)) (q (w 0x1f7413885ff100e 0x27f63468033066e 0x2856499880112d9 0x1e1c21985270981) (w 0x38544dd8b8b13c2 0x111c4b58695127e 0x2004416809301e2 0xcc26c87dd06c6))) (q (q (w 0x24c434a84ec9573 0xa7455c882301e2 0x2854152828f003e 0x8ec343864916ce) (w 0xc5407a83891a2e 0x136428083370462 0xcc0bd89fd0af6 0xedc55d44ed8d1a)) (q (w 0x207c47b88ed0126 0x19245b38a1509da 0x345c18a868701ea 0x8ec00f84d90a02) (w 0xa3c2bd82310712 0xcdc0bd89fd053a 0x98a1c4c68d0066 0x13b63c985cd0c0a))))) (q (q (q (q (w 0x209a302c17b0065 0x191c5aa47939916 0x342c0f981ed10fe 0x2b720f6c033066e) (w 0xcdc3388b550f96 0x7b60f682310066 0x44c6518a610b7d 0x345c18a80f518d6)) (q (w 0x242c019833703da 0xe24346801f004e 0x3c453088268227 0x57469b868f129e) (w 0x3d404e86bd10da 0x5ec18a82a511e2 0x254401983371a2e 0xe24346801f004e))) (q (q (w 0xaf4566801682bb 0xcc19b867118fe 0x21b41bf8a5e83db 0x19c463f81bd0fba) (w 0x28046518033066e 0xc4c07a810f1096 0x85c10f889903da 0x9c089815d03f6)) (q (w 0x1a340198337003e 0xfc276410f8712 0x5ec5248c6b0072 0xcdc10d8dbb18e6) (w 0x268434340398066 0x16f405482e90662 0x345c0878039066e 0x32da01fc03302f6)))) (q (q (q (w 0xafc19b867118fe 0xcc0878039007e 0x3bec1468cfa8153 0x35c01f82bf0152) (w 0xcc19b8d17062a 0x131a01fc10f0072 0xa342ff40a98c16 0xfc1088033057e)) (q (w 0x21fa089c10f0072 0xcdc685811319a2 0x43c01f80330072 0xfe58885168073) (w 0x295c07a87db1385 0xcc19b85bd03de 0x5a45de410f8d1a 0x253c34889391bda))) (q (q (w 0xfc494810f0d1e 0x23c44a68ca70122 0xe243468951104e 0x7b6348810e8227) (w 0x3f442842118122 0xcdc2de8c3b14ae 0x87e497868d0066 0x21cc10f82bf1379)) (q (w 0x9c00f80330152 0x288443f42318d1a 0x2e84189831505d2 0x122414684d9023e) (w 0xfc0548869134e 0xcc19b82110462 0x3ba401c80110012 0x1a340898027003e))))))) (q (q (q (q (q (q (w 0x7b449840a98122 0x1a34054896b007e 0xcb2054c6950122 0x278450e821f193a) (w 0x26ec7bb86cd1332 0x3ba4346810f101a 0x2c44259411f8226 0x136433f8c708423)) (q (w 0x1e743e18aab01ea 0xcc3b88a310df2 0x31c43258d64843f 0x2401983370626) (w 0x173c40842318072 0x2a8c26c8f410d16 0x1bbc366879d1556 0x8c407a81b90dea))) (q (q (w 0x2a408f868f0422 0x7c7748033066e 0x2443468113004e 0x244c34788cc8153) (w 0x244089811f1286 0x2fa4499411f8152 0x2a408f81ed12da 0x1a340898ee90122)) (q (w 0x269c2e78dac8153 0x3ba4417803315f6 0x1a54418868d0226 0x3d41188822823f) (w 0x209478080bd1e0e 0x7c77480a9023e 0x2a63468113004e 0x32b447c83f711dd)))) (q (q (q (w 0x43c10f868f0d22 0xe4004803f11da 0x23dc47d868d0226 0x5ec054881f0122) (w 0xbcc6b940a98066 0x44e14880a8821f 0x88a08fca610065 0x2a4089811f053a)) (q (w 0x43a054c0390012 0x31fc6858b210512 0x24a2087c0090ce2 0x24c01f85bf0a12) (w 0x9c4a88827129a 0x32e42ff801f0af6 0x43c68b8a61100e 0x31fc05487dd04e2))) (q (q (w 0x1a3401983370ce2 0xe400880150712 0x5743bf87dc8153 0xcc19b867118fe) (w 0x265c45c410f8152 0x1a1c69183b11eea 0x1c843b785cf086a 0xce43c980930e3e)) (q (w 0xcc19b8827194e 0x7c013895103f6 0x1a34054810f0436 0x56436741138712) (w 0x1f7452880f5013a 0x2410b83c310da 0x19c463f80390022 0x9c4788113066e))))) (q (q (q (q (w 0x2a410d801f0d1a 0xcc1c4810f03f6 0x85c08983c313f6 0x31fc01c80110012) (w 0x43c01983370ce2 0x17fa013c6050152 0x1f7414f8271014a 0x10ca013c0270066)) (q (w 0x133442540338ede 0x3ec46b40399f16 0x19c0d440a59092 0x84a054c18302fe) (w 0xc8c4a3410f8476 0x253c2cb82b48227 0x39c208fc73f1272 0x6b4219415d838e))) (q (q (w 0x295a0bdcbc307ee 0x5aa0bfc1c501f6 0x13f4327416b8222 0x38608880e08307) (w 0x68a0f6c33f143d 0x30ec5d940a98152 0xb6c6c642138b7e 0xb1c27f857e842f)) (q (w 0xc1c39584c48437 0x129c4c287b8843f 0x8c601381568447 0x23ea144ca9f0d15) (w 0x27a44b642bd8886 0x15e421f8e44857f 0x115c4e843138aea 0x2a942c1431598ca)))) (q (q (q (w 0x2a74734432d805e 0x3102198cbad1aa2 0x2a22111c5e10446 0x1e2a19bcb8d13e2) (w 0x14043d84339855e 0xe262e88766867f 0x641e1c6630ef1 0x27a2244c00f002a)) (q (w 0x18c42f544c78126 0x2a6447044cd87ca 0x13b64718861103a 0x13122bacc211269) (w 0x16f62378b8d1472 0x7e22ffcde11a61 0x6fc43a41f9853a 0x2e7440e4605905e))) (q (q (w 0x2c544dd810b143a 0x192e2c683fa8c8f 0x17e2331cf2511ad 0x15449f467f8f8e) (w 0x1564a38941124e 0x1612346ca9d185d 0x16ea35ecd111a3e 0x1922ddc3bd0412)) (q (w 0x2c67046cf8d22 0x1cae31a8c428e43 0x3e7c3b3c33d19f1 0x1ac44188299053e) (w 0x20c23bccb8714f6 0x9342b0801f0526 0x207c2d7836d02be 0x16da2b0c5450ef2)))))) (q (q (q (q (q (w 0x3d622dbc22f0452 0x162c47b4779853e 0x33dc470477f91f2 0x1e4e12689b88f17) (w 0x2c923dccb9706ad 0x381a3e5cb8b1506 0x29b413a861d046e 0x25641d28abf0746)) (q (w 0x1a14333868b122a 0x179e2888c430bce 0x3b9a30ec76f19b1 0x361c495468b8482) (w 0x168c2ce893b12c6 0x209476e88348fbb 0x26ec4d38d7e900f 0x1046017841090d3))) (q (q (w 0x11e243fc21d1c9d 0x17ba45cc5c5047e 0x1fa2120c3ed0482 0x1b4c3ce85730c4a) (w 0x15c1b5886287db 0x189435382db0d92 0x188c42d886f09c6 0x1962271c22f0632)) (q (w 0x18545e482d585aa 0x3904271862b0c16 0x19dc11785d91c8a 0x219442d886f16a6) (w 0x1fb43e985470cae 0x202c3f286d30ff2 0x394443044e38d6a 0x18ac30a88cd804e)))) (q (q (q (w 0x138c277856b1c8a 0x216c43786d30fa6 0x2332271c6b510ca 0x216c437886306d6) (w 0x23b6570887a919b 0x1f943df889d0b19 0x1b4c3f68da51016 0x390451587ad0ee6)) (q (w 0x23b427084ef0ad6 0x14ec2a3854909c6 0x195c35a886510de 0x1962271c86d10f6) (w 0x36942ed8bc905ae 0x185432b86b50cf2 0x23341a483728ad7 0x1d543a5856b05b6))) (q (q (w 0x1f9430a86130eb6 0x21bc4058dc10fd2 0x15bc35a886510b6 0x1b4c3f683738cae) (w 0x21ec35a84e909de 0x2cea2b5c4e310da 0x138c2b586d307da 0x21ec32b86b510da)) (q (w 0x15ae34a886a89c7 0x1ebc2c683fb08da 0xb6c30a8bc90d92 0x216c4378dc10fd2) (w 0x15bc43a86b510ca 0x19ec33b822f0cae 0x26bc32b8b530d6a 0x18b232cc87b0d6a))))) (q (q (q (q (w 0x19ee35a85d907a6 0x1b0c37f82190b19 0x21bc2c284391832 0xfec16b86b510b6) (w 0x19ec1b98491117e 0x1fa43e987ed0c2a 0x196426c86d31b82 0x21ec32b86b50ade)) (q (w 0x14fc2b5421989c6 0x216c3058bc910ea 0x19dc18e862b10ca 0x160c26c843915c2) (w 0x1fb43e985350b02 0x218432b86b50da6 0x21ec10c84e3004e 0x26e47518e468433))) (q (q (w 0xdce689824d1392 0x324a2b5c46f0f89 0x161232cc0951b26 0xf242f6467b8a02) (w 0x20942b088148793 0xdfc1c080168ac3 0x1eb432d864a8dff 0xfe41fb86c515d6)) (q (w 0x63409484c48c97 0x1e5c3c886ed0f06 0x4a62378a3b0a56 0x221a0c6cee10869) (w 0x12b434246ed851a 0x228a342c58119e6 0x1d2e0ea81d91856 0x6e40da80891cb9)))) (q (q (q (w 0x2b9c4628d50836b 0x1efe0488cd88f23 0x1f1629f84671495 0x1fea3fbc0fb0fed) (w 0xe1c1838d35040a 0xc644be86f30d96 0x3ec3c083231aaa 0x14a3c0c02711ca)) (q (w 0x51c0a583eb0472 0x26ec30e894487d7 0x25d434c86b51b3a 0xa6434b897d12f2) (w 0x215c1f5885f068a 0x20cc047801d0f02 0x35c00582a51196 0x35e160883b01a2))) (q (q (w 0xb341718bcf070d 0x1ab206bc02701ae 0xfae37c897d0d5e 0x217c1c3829d1a69) (w 0x7471d461d852e 0x232c1f5861d1066 0xde445d836087d7 0x1e043d188788f03)) (q (w 0x35c1f5815312ca 0x814335893481af 0x282411d896f0f32 0x9c47283871a6a) (w 0x1f6443c81bf068a 0x35c30e8833011e 0x2b7c54f40d79196 0x12c43b643eb8b02)))))))) (q (q (q (q (q (q (w 0x232c00e86e48963 0x35c42b802711ca 0x1acc4e0895281af 0x284206bc0d70c3b) (w 0x74766466b8a2a 0x251447e89bb143a 0x1db630e80d71196 0x1acc013817f11c9)) (q (w 0xf3c515417f813a 0x2b4c3ea84990812 0x27422186b9195a 0x25e461d89c48f47) (w 0x3d3c72e88790f46 0x1dbc4ef8107036e 0x744dd8a57143a 0x1acc04e817f10ae))) (q (q (w 0x23944b1891f1156 0x232c06b88fd004e 0x2754552890482ff 0x25d44e08e0e8f47) (w 0x248474788330d2a 0x1a544ba47fb92ca 0x2a94017883301e2 0x24843d189790ff6)) (q (w 0x1b923fdc8fd12ca 0x1fec42b801d1382 0x35c3b6817f12a6 0x35e465802711ca) (w 0x3a2c2aa8a8f1549 0x14dc21f875a82ff 0x1f5c3e48ae3134e 0x542372c9bb13be)))) (q (q (q (w 0xc8c182476d8336 0x83438787048ff7 0x59c3cf470f88f6 0xae61a4891f0572) (w 0x29023a0c4430e81 0x414217479f89ce 0xa4c647442f88e2 0x1f22238c0d71966)) (q (w 0xb4c5e447c98fbe 0x25e465a862d0c56 0x22ac149828d051e 0x1b4c3e980d7123e) (w 0x1acc4d38b850932 0x2aa2315c97d003a 0x25e465a862d067a 0x35c149828d051e))) (q (q (w 0x269c26c86d30fa6 0x11c4315801d0d66 0x18ae14980d688e3 0x337c3468bf90109) (w 0x32d41bf838705da 0x2594198828d051e 0x11c44a980d71242 0x35423efc695126a)) (q (w 0x4072481588be 0x19d437086e70bb6 0x22ac6ce880b0da6 0x23941918963123e) (w 0x140442b897d004e 0x101456184d90a06 0x25941488cb3102a 0x35c23889531242))))) (q (q (q (q (w 0x33a43158979126a 0x21e46d1815f06da 0x254c34a89450fbe 0x647e861d08e2) (w 0x39644e82911b39 0x35c00086e192ea 0x1b82000c62b12f2 0x44bc80d70d2e)) (q (w 0x287453e40018c56 0x1ad401388e51376 0x251447e801d12fa 0x11ca370c0010d2a) (w 0x1b9e30e8945003a 0x1b9c3efc02711c9 0x23f4370851510ae 0x2b0c23889530d2a))) (q (q (w 0x32d2370c47112a6 0x160445a833d051a 0x24844b28a9f1c46 0x1b8406b847112a6) (w 0x745f246e792f2 0x32cc4bc897d0d6a 0x1b9c47e80d702d2 0x13043878304902b)) (q (w 0x197c1dc82ad0bb6 0x26fc5ad87870e6a 0x26ec35689a3165a 0x2bf442b81010646) (w 0x9e4490896509b2 0x16b4238895301ae 0x327a387c6b50002 0x2ed432f86611792)))) (q (q (q (w 0x2c8c3668a1b0d52 0x21e4419836d1c2a 0x14d4552855708ae 0x251438785810b0a) (w 0x22ac01388e5102a 0x254c4908965123e 0x1ad437088fd08e2 0x1a5c4bc86e712fa)) (q (w 0x1b860fd8e188cbf 0xe1a32fc62b0cbd 0xc6406b828f1a6a 0x21e430e87428dcf) (w 0xe1c387c01d06fe 0x9c47280010216 0x35c147828d196a 0x1b9e37388fd0632))) (q (q (w 0x26fc52b80890571 0x239400e861d162a 0x171a00ec2d3004e 0x1ab41d887350dc2) (w 0x1af427386b5165a 0xe1c42b833d12fa 0x7447e870f186e 0x254c2cc80010216)) (q (w 0x9c4728cb308e2 0x25e4147828d196a 0x1b9c32f80d70526 0x763bd89b28003) (w 0x25e44ba80e501ad 0xfc2ba40e58c56 0x44b780910d2a 0x25e41ed83e3074a)))))) (q (q (q (q (w 0x254c22b883308aa 0x396072861d08e2 0x136415cc3230429 0x25f45b6858510ae) (w 0x39431589791836 0x254c49089650746 0x396000896f08e2 0x1ad470a86cd1721)) (q (w 0x35c148829312f2 0x32d21f1c6710002 0xa3c14685eb17c2 0x39400080d70526) (w 0x63ef83e312fa 0x6ea06bc1c30f85 0x136446040e582d2 0x115e34c88d687c7))) (q (q (w 0x21f1c02707c6 0x136434788590f42 0x86a238c50110a2 0x215455f83a10c36) (w 0x211454e850108e2 0x19da1d0c4f9109e 0x432b86af135e 0x140442c84d90d1e)) (q (w 0x211454e87e10b9e 0x1d5416a4471909e 0x1a9c29f86151792 0x210c41c822b0d52) (w 0x1b4c3fc8657109a 0x8bc35a880b0fca 0x1fb433b88030bb2 0x432b8ae10da6)))) (q (q (w 0x211454e840509b2 0xe842d685f1109e 0x215428088590d6a 0x204a16ac68f08e2) (w 0x385c00f82910122 0x173c2e183b11626 0x20343f689e10cee 0x195c35783f70da6)) (w 0x1a6400085991092 0x140442c84d90d26 0x1d0c2d510a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,2170465443104858211367390416183313),(2,1026922431410020487),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1010262439420710375717817466898),(15,1425454),(19,183),(22,130868802688602808906743815),(23,123708548259985),(25,235850613473294),(28,123155772538913),(29,118761685377159),(31,4722875446258225520654),(38,7969898747490334834823),(42,7261716727097430492021553269448794),(43,102816686415900),(44,30226724455986043375861789),(50,133605495619799),(52,846770748727132299),(55,4722830383870988599310),(58,103371644061172647422779414),(59,1932103070188789786),(66,66498447197157976588845200),(70,10035389081662049624071),(74,1026919682631073959),(80,11678122127),(81,117659959230615),(82,981884784526180375),(84,66498963705999737037684882),(87,1932094271880609806),(90,8117508748118953459857),(94,3579078221850168524822),(95,9150666047630171045977),(102,995414277253963912),(103,990895282651816076),(107,157231840673809),(111,1089987120515678387),(112,64987511238522682488291475),(114,1288079525166628878),(115,9150593984536695742522),(116,3122240455364105195389349438561857214248787978),(120,508965585724760081),(121,65289816381322892860866696),(124,8633913992243559088167),(127,614090803558139176332473483398),(134,118477903405421912725274630),(135,127008761045161),(137,9150566894760553275417),(139,3394610782212651966506),(140,12322934004627232448526),(141,1914139250220818512),(143,8855491120853322301482),(144,1026919683100868776),(145,13577312604388663763017),(148,19109518646423085496001461745950605337),(149,82209907469565501607387150),(151,1288077326143430681),(152,14020070494802197045277),(154,10552519497145680920598),(155,508965587872514062),(166,121503618965592),(170,123615100178949695544115210),(171,14362787926),(174,70375254491153),(181,7932928700348475007112),(186,132501621375009),(189,104584406303642405363646497),(190,68916815309192502525001883),(191,9187564041576979849410),(192,3383607),(193,564565645204083058395279679624),(197,203417369329699),(198,12323470003356264169486),(199,104576326557677773400432651),(202,68917073743773313179074713),(213,856757874586225719177231654945),(217,8486497689285307326664),(218,963203791195364248659031146513),(231,13355960682153648021546),(232,80273610948643),(237,873790146729820294),(238,7158178969948368552070),(239,873796743799586950),(240,124804368777350),(241,2332724718724998253256490438705158),(242,14905419600110310195234),(243,873791246241448070),(244,873793445264703622),(245,873797843311214726),(246,1121530462063730841),(252,107214464712849),(255,2089335797133173826439968242941962),(261,940939013525417476616874319901),(262,10847144907794660253702),(263,1080949682677350433),(264,70730646931632088215584782),(265,123157450194977),(266,544997684231733304),(267,122105197404643204591271965),(268,1116978477213294620),(269,614091105974079552172769075408),(271,26297162157928486757777430),(272,8523413684433464967302),(273,616567288468577162365918314690),(274,1035927981128999046),(277,499769),(280,1753174),(281,70126220807211690409509038),(282,1089990971020664967),(288,136355549880457),(297,10994520702001000833034),(298,10994736874783114616842),(299,136904567431383),(301,8855473083357954695207),(303,1053944579064430763),(304,128654538793098),(305,8633913992245169733770),(310,14362001441),(314,1085496168627699916),(323,8412557566959477219471),(324,75264192587205291147804856),(333,136903694917813),(337,14497276099),(345,136905439715529),(346,576520133112717354),(347,11289920813158069854226),(348,4464621029226359218201),(349,9187568551772603121808),(350,1080966171660525626),(351,594280736224072902791802511374),(353,70730425165314363635752986),(354,544998783004925981),(355,9150670557827942711496),(356,851282596369686674),(357,1089973376620331187),(358,1089971177462849682),(359,8855446079355061403737),(360,1089973376620322962),(362,8670983143871088885784),(367,35063092001903540909523014),(368,127243722429311588778786836),(373,136904768463029),(388,1053941280395108458),(389,132503365402640),(390,1585320401323098144),(391,810742502202245148),(392,13909362977973501091862),(393,1010265462251813287849661841440),(394,9187505493130475708561),(395,75264561576132710787383496),(403,777497073694674804761036185626),(406,68917073739269712880279697),(407,136905372737650),(408,8412728725738234290321),(409,8892357587951122882713),(410,9187564043226314096814),(411,2332704912893258541233834354253850),(412,4464630029826598035485),(415,75264118800228997450621128),(421,4722884453457749278807),(422,409872649758679065),(428,856725237389530740534217719834),(441,492779047970834277275538385201517625098258),(449,31133086873877081435086865),(452,38690090848697359882911758),(461,14794739153262386675778),(464,69823768094977333327495192),(470,1187886),(474,555396320233986056471815510634630354583562),(479,12027736550504451858438),(481,5756041755717075517473),(483,8966176093294126874824),(484,1035946675981140177),(490,13208332681419164295238),(492,1080980472493310064),(494,1080965076914143279),(497,65591125372904480642383897),(501,9187505493132220842129),(502,316949224306360794348671172696),(505,134706416484541),(506,1417262),(509,576524531696156754),(510,576523981403414615),(511,12175328519691929477130),(515,8043429004856409718806),(520,68917073739274110926790801),(522,95664692748331),(524,66800715464475091397607563),(525,3189163109895777463400785740506826188129484806),(526,111611974123661),(528,8117508757464802345108),(532,172627285393437),(535,104584702257691367991099411),(548,1693419988130267192),(549,968382784086392978),(550,2176927492972105408529),(553,8412728725739240865937),(555,102816551747638),(556,123709555286161),(560,131956429430928),(561,1657391190910009447),(569,4722776342875020197913),(571,12470404365078758055954),(572,9150666051479267508390),(573,12470512453668838203410),(576,102266325909520),(579,1089990970954121427),(580,107212853870625),(581,1040455772025577647),(582,1089990970819895442),(583,85772108693537),(585,2028471242300489109506482273075206),(587,102815679881369),(589,1585333595798208585),(590,124523639479311455545344020),(594,1425423),(596,1974318),(597,4722884447410435317786),(600,136904500019371),(601,100953940049995807582715918),(604,481918149437284378),(607,12618090910408166268998),(611,3800421136335905349649),(612,16644055086),(613,16644964481),(614,128108541386920),(625,9150593952646094004252),(630,72544183072845150305345590),(634,1558296054712647739),(635,2434136767347830231678982132613144),(637,9187505488733838868674),(638,8412692696941886718105),(642,86446239720610822038487062),(646,576519582685814801),(647,183631797157935),(649,12765664862997775466522),(651,12322934004626560786446),(653,1116971880478416921),(655,102258474074128),(664,1187855),(673,32156760381857084095141031881339835385907098271750),(680,1288061930967343126),(681,827016490278295077665666449422),(684,8412710713539151020189),(688,981870490338287632),(689,102258474074127),(690,136905507012789),(693,284753715345052498620337020950),(695,63779258589276),(701,16711876777),(710,194620672491619),(711,194621209362531),(712,194621209395299),(713,108203104088588605979025455),(714,1711434386572542012),(715,1080992568462647392),(716,16242262243),(727,481935191867473949),(728,1080983763846643793),(731,1612345298024603689),(732,886434589406704404525478527023),(733,13208332681419566800903),(734,284754017687187872767403073558),(735,123155504037921),(736,916150591401302634678472015922),(740,67706487500997274375421985),(747,132506184818721),(750,13282160193960348811304),(751,891425031574052344718489354278),(754,8486484144393913065499),(755,9187564042676491329638),(756,1540297598853333017),(757,1080992019110232232),(758,1035946675981140168),(759,1117024664621220008),(761,136354072633434),(762,124806315090073),(763,981868291314892833),(767,119859250954267),(770,1053928084376207393),(771,1630365194696540251),(780,86446461225628507155324960),(783,131957302050988),(784,130307833176236),(787,4169446102999602266200),(795,8634085150470546735193),(801,1562799102436458525),(802,226506979500112),(803,6715263431551201050650),(805,1427404239544428925299394564912064938954080262),(806,127008962429102),(807,7969961800084342595720),(808,1384494),(812,75264524642111064458494120),(817,981886985562406939),(818,9187573055923462799573),(820,1630427867262050395),(821,136904298537113),(822,134706416484532),(823,333304857480085518),(825,1080934836585889873),(826,15200662114420969373776),(829,136904298914000),(831,1914089222441812042),(832,72544183234974734742839328),(834,9187523507530596286620),(837,128102769434758),(838,4908915121298927823052200421695682),(845,265739867953274902),(849,123314123386405015691821122),(854,3539072),(859,1585333595798052896),(860,62128917250080),(861,14351864145614343323654),(862,1117024664621424808),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(871,16309264599),(872,3547451),(873,3383424),(874,247605237042488134778759692312),(876,72544035498877165318299690),(877,15053052125886106181698),(878,166029410197518),(881,1825580289944514897476308764278790),(882,1010197761372883686389249736729),(884,20106885878558996460207921833785753618),(885,95118293155988),(886,837768498482839610),(887,3383583),(891,576510782230208526),(892,3547423),(893,247606446115881701997610811420),(894,11585037196439035723823),(895,1026924630164873363),(896,1288077325875019790),(897,12323397936960361390094),(899,183624683593798),(901,3350823),(902,65289927034732198289293326),(906,1040455773166362759),(907,1288059733152104473),(910,211690075355004942),(912,1094501167717859475),(913,86447051359340069157986336),(915,122105824837159730362515490),(916,14647165200672710262850),(917,1121528812863561843),(918,14020070494803673833564),(919,3800281511003225972778),(922,3547447),(924,1080987619922960528),(926,8412728728487684751513),(927,16107962497),(928,62128916791325),(931,13872496542762679066649),(932,1116992770998689846),(933,199027308847139),(934,119304595710044),(935,102264245534735),(936,2028448957264014187361744988487686),(937,837753100084658209),(938,14942313105852063088706),(939,80273610948709),(940,56826339524344657906688140),(941,15052993570294320398402),(943,93469629595694),(944,4169401058206564081678),(947,16711639221),(949,1080962878159519873),(950,66801121355896757796577416),(951,3514703),(953,3187027),(954,1080944184179867760),(956,16175095988),(958,3948017612972844777486),(959,8634112156672665083962),(960,8412557568608946045081),(961,3449175),(962,132506789355740),(963,3514711),(965,8634112154473641828406),(966,599232802892935526924194168989),(967,2109625644049796111800782264066073),(968,72846193360509346443264194),(969,11142315362309506523183),(970,3514715),(972,1121523864993988761),(973,1053922586415644778),(975,12618117929805699014681),(976,544998784414572632),(977,8892357587952800907417),(978,3023201),(979,131953811882113),(981,287236849531992808752303956010),(984,69521647356570215791648968),(985,136905439977641),(986,3449191),(987,3481959),(988,38689906286657389233258522),(991,1504261105521393681),(993,157232310435857),(994,576519582283128917),(995,3481963),(996,16617317561419301641822431885672923142),(997,2596396037224760788993072257359898),(998,3210003717241516040217),(999,277331515939597768003812868140),(1000,53332421574688),(1002,183623811121199),(1003,12987084341976249245728),(1004,136901748301977),(1005,8855486620552029077654),(1006,1666464917665529957),(1009,136904701403248),(1010,3449203),(1011,35063091916325800731099158),(1012,66528171884636),(1013,53332421509152),(1015,1414190210337841178),(1016,211692274378260494),(1017,122408203798455938494070850),(1018,4722776358269995270214),(1019,2029353540382428962833),(1021,11437526291493953937430),(1022,14497112150),(1023,287236849679589279340117221418),(1024,576517383058546710),(1026,1026942225639629000),(1027,916150590515426508145647042576),(1028,70376529690716),(1029,3440768),(1030,3473536),(1031,132501351890960),(1032,1657386792460812385),(1036,14462706768234112671750),(1037,1338782651207984607975840436797446),(1059,63779258589244),(1070,73148498570862451714842824),(1076,4908897787115657044928363512463382),(1080,1116971880478531599),(1086,1117015867454570701),(1087,9150666051479267565703),(1089,819735405792378934),(1091,837768498281513018),(1093,1819518574713471015),(1094,1044962122311319752),(1095,107212048482320),(1096,963869287847886934),(1098,747786514375157185347024445454),(1100,1008886590141939808),(1102,7584178256),(1104,12618090917005437362198),(1106,109415830275254040306040874),(1108,1558304301049856059),(1110,34758831188952051053969430),(1111,75264487757631218826027176),(1112,63778184716348),(1114,1121529362955043000),(1116,9150666051479267647654),(1117,1026924080610386073),(1118,1932092074401251350),(1119,576524531696025650),(1120,4722911482202137485337),(1121,7584178273),(1122,72846193360510446223368386),(1123,131948911902736),(1124,616563661211475943816483635394),(1130,72543592533817869585965143),(1152,1053928081825964123),(1154,8892357587952868016281),(1156,576517380843626513),(1160,103371201177185291808202822),(1161,1080983769819512859),(1174,576490992228941846),(1215,1094495120404390089),(1216,15680196387296646717487),(1217,83568722632727),(1218,1026942225639678146),(1219,66528037625936),(1220,2941231),(1221,4722884429266077171738),(1222,9150269686871960772624),(1223,1288079525166710806),(1224,3449209),(1225,517946396431851545),(1226,1008908577555570715),(1227,1094503917638443206),(1228,3481903),(1229,1035947773545725979),(1230,3506289),(1231,284752808613717738307371589654),(1234,14564253847),(1235,576514084523606048),(1236,12080783472),(1237,1121523865262686420),(1238,4722884455657577693222),(1240,74962256293719262832951494),(1242,1085496168560730313),(1243,70376328331344),(1244,1360143716006092842),(1245,3506304),(1246,126455918223462),(1247,576491542320398358),(1251,1288079525166710798),(1252,1360145915297783822),(1253,564567458592812495182448738452),(1254,211690075355004945),(1255,118211527385238),(1256,75264044999728158022541457),(1257,129665780637790831972638742),(1258,132506252288153),(1259,1288082823433101326),(1260,1103514964244193426),(1261,1121520012542247048),(1262,9187568539678109270162),(1263,3514721),(1264,3481935),(1265,70374113460238),(1266,93693927983656080322551830),(1267,132506252411081),(1268,3800421136335905349646),(1269,10589007612394074669088),(1270,707150362641645626),(1271,1026924630164873355),(1273,3416379),(1274,131956428898385),(1275,1878059875062997034),(1276,103916332548252),(1277,102266930888860),(1279,8486466127797655748697),(1281,3247018808625516978190),(1282,4722803379867155169302),(1283,3209985700644520198170),(1284,136905439895721),(1285,2482304),(1286,70371898605582),(1287,3547439),(1288,123709555024025),(1289,188569398591502),(1291,1040432131183337622),(1292,9150593984536427307062),(1293,3416445),(1294,3514655),(1295,1121530462063755417),(1297,136905573728425),(1298,297135834677144667480610062360),(1299,557138306461838821665126088838),(1300,9187491977384999534737),(1301,14315123807345938333762),(1302,14430003350),(1303,18136064257745605194104854),(1304,3383631),(1305,72846488539944671661162690),(1306,1504264402646474766),(1307,3416411),(1309,34760011924706101771681818),(1310,100065222246415),(1311,16644833409),(1313,131951596937240),(1314,8929260079443331440723),(1315,121508719665298),(1317,576519582350270546),(1318,13208413754460270542886),(1319,118211594469399),(1321,1008926173768187931),(1322,1035930179346415643),(1323,70370891841550),(1324,131951865372700),(1325,222108463186019),(1326,123159933321309),(1329,118761685803158),(1330,8486484158686758821927),(1331,114856217986605281734123580),(1332,16624574905800796888285198),(1333,2028404386284037923462673126735878),(1335,2170465435547780508135207559380998),(1336,86446092011554648097153052),(1337,1080965077316984976),(1338,3416435),(1339,1116991675178483841),(1340,1666398390298755122),(1341,136349106577424),(1343,9150639005139001606187),(1344,1116996623987441793),(1345,247607957310063223079140941863),(1346,13651108582383788974135),(1347,68916704763853643288092819),(1348,11585073225236054728730),(1349,1080943082922696719),(1350,3416427),(1352,1396163716999209010),(1353,1711429987989159996),(1354,202317723689040),(1355,106390195037559124419862560),(1357,136349106503695),(1358,8412728726839155589314),(1360,68916926151810173283926151),(1361,12987016787981905428497),(1362,8412728729038447247554),(1363,1585320401255989280),(1366,1085496168627806416),(1367,1121529363693281496),(1368,53332219789341),(1369,233649375363086),(1370,14020102020550418194477),(1371,779209057533853835),(1374,810742502202146831),(1375,8892357587952331268290),(1377,15101264077),(1378,1117016417008984216),(1379,136905573728361),(1380,7261870236196289693586831184281622),(1381,136351925149754),(1382,1507501),(1383,15101296841),(1384,3394610781114079592462),(1385,1585329197751697440),(1386,136905573990569),(1387,819750799357165583),(1388,9150566931049268863003),(1391,123709823754385),(1392,66528171720760),(1393,576514084792107040),(1394,576511335945879578),(1395,8892357587952868188354),(1396,53332421574681),(1397,247615514018863101733507317766),(1399,1121520016703504534),(1400,3209985700644520198158),(1401,16443179189),(1403,1630365194696540234),(1404,2028466291749516060052333485178886),(1405,62129588469840),(1406,8412728726838417309849),(1407,190222692999197),(1409,1288061931168702486),(1411,1558298803491651610),(1412,70371898556442),(1414,900821639964467334),(1417,70373710807054),(1418,70370891874326),(1420,70370891841553),(1421,1657386792527921249),(1422,1504255606821888014),(1425,3408000),(1430,576509136654090262),(1433,12550865053),(1434,6789090952341408063623),(1435,576509136654090295),(1436,940940819793613608619046830160),(1440,4722911466257004249113),(1441,6346436650215787995169),(1443,118761685926023),(1444,1117012562409168989),(1447,616567892894588977933727752392),(1448,1121520017039089872),(1451,1540287703315832914),(1452,1288077325875019802),(1453,576527279736946744),(1456,12618090910408166268950),(1462,8412728721890614984857),(1464,202317723664481),(1468,8412728727937257513105),(1469,136355549880537),(1470,1558296054712582203),(1471,123709823844433),(1474,576514084792041504),(1476,7969844721339317035158),(1477,576493741612089370),(1479,576519582283071558),(1481,15101239504),(1482,101716369547318),(1484,1121528814205984976),(1486,157232310468625),(1487,4722852921662146830365),(1489,123709555384477),(1490,10551947470165225160721),(1491,1013428126947156118),(1492,576519582283071502),(1493,2028456387322249135360833805762570),(1494,123708816728209),(1496,12507189738243388162054),(1497,123155772473377),(1499,136904768422069),(1500,127000640020519),(1505,1558304301117038618),(1507,1540153),(1508,299615645683329272013247643682),(1512,1932092624492707862),(1513,15089733922307694616582),(1514,1089990971021205705),(1515,247615514129584100224161562642),(1518,14942272563556993163270),(1519,14020034461607131578397),(1520,16712007861),(1522,70370891874321),(1523,1288079523153321998),(1526,1080965077316993168),(1527,1507389),(1530,118761684885527),(1532,8412728729037172129949),(1533,190221619183645),(1534,819754099772031030),(1540,62128917282904),(1541,7627077366491404415415201427030088),(1543,8412566572510404124811),(1544,896308694488260742),(1545,8597155617034575487126),(1547,1666466566462398514),(1550,14020102020550821240924),(1552,8929206035155875692742),(1554,616566986015765833424005963970),(1555,1012735900393173226457181380626),(1556,8892357587952868163778),(1557,1630361895557619754),(1558,8560329705972183711912),(1559,8929264583050610270409),(1562,68917073743777711762456721),(1563,12617949337),(1564,16711983320),(1565,12147990681),(1566,12349513885),(1568,75264561580636860640370904),(1569,1121529364297220297),(1570,851280396406726710),(1573,16711647385),(1574,136904768684185),(1578,851283146125410358),(1579,66498447057536491931697290),(1580,100063209406518),(1586,9187505493131415535773),(1591,1035946125889290383),(1592,1035946125889290374),(1594,7158124910807975280774),(1596,69823878766432928203858114),(1597,74962256266689966742110352),(1599,15369437304),(1601,70371898638374),(1602,11437499272096421175334),(1603,213862125977699),(1604,128107534688406),(1606,127008760782983),(1608,8486511180284925698087),(1611,2596396037224723877487777549729826),(1612,129205099249722),(1613,544998782937825309),(1614,1504258906229702670),(1615,1657395039200673809),(1617,70371898556438),(1618,576517380843626510),(1620,1540279456911474743),(1621,1080966175620202523),(1622,1504264404458881038),(1624,163425616307353245215308726278),(1627,125356406595719),(1630,56826413423925238221193362),(1634,8080646800015084404883),(1635,1040455773099180166),(1636,1094503917571063974),(1637,127008760971335),(1641,1116996623987441784),(1643,1504261105521393734),(1644,1504261105521393678),(1646,72543703619657961527541904),(1647,1013422628717961364),(1650,1121524962492252266),(1651,871584749101188862991967985696),(1652,123709689503900),(1655,1089950282781990928),(1657,1013429777423040668),(1658,56826413423925238221193367),(1660,12550865077),(1663,123709823754381),(1666,7969961829223346929810),(1668,8412728724089973784721),(1672,1117024664621359272),(1676,9150422813659485626426),(1677,9150548930945954291766),(1678,118761685573767),(1685,131955691233424),(1693,7969961814928823361671),(1698,534855083523247080756565164176),(1699,132503366434870),(1700,1080963972637270070),(1701,837769596718465051),(1702,157233317101590),(1703,100067638911030),(1704,8412728725739174199490),(1705,7969822201690302128264),(1706,157233317150742),(1707,157233317150746),(1711,136903225057464),(1713,8264992619920727711840),(1716,1121530463808970936),(1720,8412526041763293757582),(1721,125356406595726),(1724,1116991675178483832),(1735,136355684065397),(1736,9150675030637351862389),(1737,124806650757288),(1741,134706416476340),(1743,1090003059340124272),(1751,8412710711340798935190),(1752,103367622207080622914215958),(1760,66528171753532),(1761,183632468164622),(1764,1612345298024849446),(1765,1121529363692978356),(1769,11437499272096421175318),(1770,810742502202212376),(1771,1053941280395296874),(1772,576510784042172430),(1774,1026919682631098536),(1781,8486484121854260568154),(1782,1008926170479853643),(1783,117657945169943),(1784,8633913996085943459883),(1785,1008905284121591904),(1787,544988887132012576),(1790,117659959230487),(1791,8486186851289478258711),(1795,1035926881885814886),(1803,183623408468015),(1804,1396163716999208998),(1805,1288061932712206361),(1809,136904701575337),(1811,136355885498585),(1813,411077715929216198275269310286771806912522),(1819,7584178193),(1821,1288055334098911249),(1824,14942313113000029519938),(1826,15052993577442286829634),(1829,10847144907794660253719),(1832,123617129618052973334986786),(1835,1914089222441812010),(1836,12987016787981838319633),(1838,14351864159359312551942),(1839,1121530462734844057),(1843,62129588420650),(1845,8412728726287990104209),(1846,8412728714190879137937),(1849,1396207697397170198),(1850,1396207703839662130),(1857,136905506881717),(1860,14351864157160289263626),(1861,9187564041576979857602),(1863,8412728728487013326993),(1864,4722884429816101527578),(1865,13872496542763753201720),(1868,1288059732145324039),(1869,29058523174),(1872,11437526291494759424041),(1873,14942159963120948363279),(1874,1360145915297783846),(1876,132506252443793),(1877,767614100285683728870908674075),(1881,70370489188366),(1883,136905574064281),(1885,517976086736068650),(1886,1585329197751689248),(1890,576519582752784426),(1893,123709756670109),(1894,1288079525166833696),(1899,75264524628598619060584605),(1905,222849156487367541195838472207),(1906,9187527987483609186358),(1910,1558308699096408093),(1913,1288077325338148889),(1921,1080983767806246939),(1924,576510784042172438),(1926,4722848400468722704410),(1928,1693423836756484184),(1929,11142108172536586133518),(1930,1121528813870317752),(1931,981902378725490711),(1935,534854781291855219797137703046),(1936,1103507265045233832),(1937,119859250946183),(1940,4722803382067118170144),(1941,127006680727726),(1943,8264983604474263158880),(1946,1121529912375025817),(1947,995412625906122888),(1950,1080962878159519856),(1951,594245071879327059109264850984),(1952,1053962166686457949),(1953,576527280475226194),(1957,125356406562984),(1958,837755299107913761),(1959,1288061931168702478),(1960,136904768675993),(1971,837748702038147105),(1975,481935190055428110),(1980,1288082823701569558),(1984,3579078221850168442897),(1986,981883686357368922),(1987,810740302105157656),(1988,810740302104764449),(1989,85772108308513),(1992,1080990361923018823),(1995,1117012566838542363),(1999,810742502202146832),(2004,1288055334098878481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173c42a86091465 0x213c33b88470d4e 0x1a440004471908a 0x136423886570aeb) (w 0x1fb4280885909f2 0xb5442986d30ff2 0x30a471b885488e3 0xdb441b83311026)) (q (w 0xb5442984f908e2 0x211455283a11082 0x216435784ff109e 0x46c40644718a02) (w 0x188c35a84471362 0x213c4228ae68237 0x20dc16280008b8f 0x171c29a8bf900ca))) (q (q (w 0x216427f8845109e 0x11c41d088410a02 0x46c3e386688b8f 0xcc440986af101a) (w 0x21543058b9f106e 0x21241fb86af0b8e 0x213c1d0884108e2 0x140442c84ff108a)) (q (w 0x211a08dc2d510a6 0x19456f43a18cae 0x2bec22388130d22 0x214c4278845153a) (w 0x140442c85d105aa 0x11c642a811b10a2 0x216442a84d90f41 0x214423880010a02)))) (q (q (q (w 0xaac36a44718236 0x2ad42db863d055e 0x202c3fc87b50fca 0x1abc57086570da6) (w 0x213441c80010b16 0x2b9a2e3c85910a2 0x171c348861b80ca 0x214c08d84711082)) (q (w 0x1404427884505aa 0xfdc33f45c789b2 0x212440686090b16 0x1a4c34c82c70002) (w 0x2164357885310a2 0xa4c484883c858f 0xb1a30ec027107e 0x11c455f811b09fe))) (q (q (w 0x171c427884509f2 0x2163c50105aa 0x187440942d58d26 0x216442886af0542) (w 0x171e163858088e3 0x171c3d886cf1885 0x11c623882c7109e 0x210230ec2c70b09)) (q (w 0x214c6e0836d0d2e 0x20dc26783b1171e 0x2b9c29a855d0942 0x10e416388590d5e) (w 0x18744278845157e 0x31042c0462b8002 0xb1c238884f0c56 0x212422887908c57))))) (q (q (q (q (w 0x213c422861d0c56 0x1a445c7884888a3 0xec434786af10a6 0x199423f8859099e) (w 0x187421c8abf08a2 0xb1c422884f08e2 0x1944bf8aa488a3 0x11fe2c5860688e3)) (q (w 0x14d430587e905a9 0x215434b88530b8e 0x3e1a267c85908a2 0x11c445a82bb067a) (w 0x213c2c28ac30af6 0x133c22882c7108a 0x24438187c2899f 0xb1c26785808c0f))) (q (q (w 0x18762388580899f 0x18ae1638845109e 0x3a4232fc41f0575 0x2124358836d02be) (w 0x11641988aa5106e 0x18ac00085c70cbe 0x20fc1638845109e 0x21542678841004e)) (q (w 0x171e163858508a2 0x160455283391091 0x213c1d28ba3106e 0x9c41f82c7108a) (w 0x171c42c84cf1082 0x273c73a85ca8673 0x117a332c3db07ca 0xce468486651586)))) (q (q (q (w 0x415786ad0e6a 0x21041638845109e 0x171c42c86b5099e 0x114442a8027107e) (w 0xb1c422884f0c3a 0x18762328a788673 0x210400082af0792 0x133c315880b0fca)) (q (w 0x216435a8027107e 0x114442a83390b8e 0xce61638585058e 0x114629b85391455) (w 0xdca267c24d192d 0x283c3e382af055a 0xab6356880d099e 0x2ce21b9c29d1ba9))) (q (q (w 0x15c42b684e91792 0x1e7432b8ae10cf2 0x1acc36987f90fda 0x133c148883c8a6f) (w 0x44208853055e 0x1acc34886990d2a 0x212c42688431072 0x14e62df8027107e)) (q (w 0x212a2b6c68f0001 0x71c4aa45c78d66 0xcf417b462b906a 0x215408088e28ccb) (w 0x212427389468cd3 0x19e626184c508de 0x22d233fc009198d 0x14541a2832f0c6a)))))) (q (q (q (q (q (w 0x14542c086b3129e 0x55a35ac6b3129e 0xdb419f8a2f0202 0x3b5c43a8ce902be) (w 0x214c4b582051d16 0x166435a8941066a 0xcbc31a82af02fe 0x246401388e104f2)) (q (w 0x25cc359894f12ba 0xcfc3578a7e867f 0x33e235ac27911f2 0xa7c14c8dd719ca) (w 0x25cc35a86af12ee 0x1acc47846b58d62 0x1b8635a824d0d9b 0x2492373c46f0ef9))) (q (q (w 0x7c453b470f8d5e 0x7247b7474383ee 0x29ec357887b10e2 0x157c2aa85f30542) (w 0x1c3c3a18a9d15ce 0x140c16384cb0532 0x2ab2163c6b50a02 0x30dc28e83e987d2)) (q (w 0x14762be84a706ea 0x14743bec29f14ed 0x1e3a28ec4cb0532 0x2ab47c285cf08de) (w 0x3754703858b0d32 0xcbc14f8d471732 0x724340478f804e 0x2a944188a5910aa)))) (q (q (q (w 0x144428a86b1123a 0xe1c1bc82c70a3a 0x1e3c3b581f1053a 0x136435a8acd0c42) (w 0x14542be802702ae 0x8ca310c2c70a3a 0x9c13c86b10fc6 0x1884163851d0d06)) (q (w 0xc140c086de8d03 0x19a412d8a5901d2 0x246c47188551062 0x1e3a0c0c02712be) (w 0x157c21181810532 0x1ad412781d5080a 0x15f4013815709b2 0xc64163851d0a2a))) (q (q (w 0xf620c0c9a90c42 0x15f4253818104ea 0x147431086830a22 0x1d9c34086b1058e) (w 0x25c20c0c2c70a3a 0x1abc473887113d2 0x116c318870f0466 0x160c19e87a70872)) (q (w 0x9c0f98375070e 0xa643be41f384f2 0x260439842758996 0x162c253c3050847) (w 0xcd40808e07040a 0xa646c98dd517fa 0x145413c8027065e 0x20c404982be8a3b))))) (q (q (q (q (w 0x55c358867311c6 0x247411942bf804e 0xa5c15f86b1004e 0x1a0c1a1851d0ed6) (w 0x1ad413c831904ea 0x55c0c081f30ad2 0x127213ac027058e 0x11c79f854d08d6)) (q (w 0x2340558a6f0266 0x246c4af82470dae 0x1c8a023c1c90126 0x11a046c0270dde) (w 0x23436f80e90636 0x20c433484050392 0x246c47188550ce6 0x195435883d912be))) (q (q (w 0x89c11d829d0d0e 0x93c0ea876b14b2 0x9c0ab84d90ad2 0x11e28585110a2a) (w 0x3e7c19a83831c0d 0xa846a38d931baa 0x9e428a8047053e 0x6040f984d90d6a)) (q (w 0x2b3401382c702ae 0x11e13a838706f2 0x2b34023877d0995 0x55c0c081f304ea) (w 0x2023c027058e 0x1a4c04985f30dce 0x14d453d8439118a 0x29dc0f982a10b0a)))) (q (q (q (w 0x23614c870f0e86 0x162c1028101094d 0xd145fe8e071baa 0x2ae0138319067a) (w 0x24c45a8b7f13d1 0xdd462a8f9f1c0e 0x9c05583870542 0xcd419786350532)) (q (w 0x23419786350b32 0x1ad413c8027053e 0x11c4111408d808e 0x2ae3fe8c390f62) (w 0xe1c31882330791 0xa7c38780271502 0x1c3c3a18abf0942 0x16142c089e70156))) (q (q (w 0x9c14c808d02ae 0x1e9a046c04704f2 0x3a615d88b5052e 0x2b0c2c08c3908e2) (w 0x9c0ab87fd0b0a 0x3a426541338996 0x20c2074c585083e 0x1ac447141818d62)) (q (w 0x3a42c041f3804e 0x11e023808d0d26 0x16ec1de802d0f75 0x29bc40f808b008a) (w 0xc6c18f82b10542 0x4042118305060e 0x81412688e911e6 0x24c21c89e8805b))))))) (q (q (q (q (q (q (w 0xa8445a881f0b0e 0xb442083450a2a 0x23dc565832f0c6a 0x279c055402d849a) (w 0x55c2808ae70b0a 0x166419a877f005a 0x1ac447d832f0c6a 0x37c447588f51596)) (q (w 0x93413c8027008e 0x1acc6f9402d8d6a 0xa6414f8767008b 0x1b8439f8a3f008f) (w 0x1ac448e402d805a 0x236358895e8117 0x385a074c6b31299 0x2162111c38b071a))) (q (q (w 0x1a4c2cc42278d5e 0x9d651f8027066a 0x11215dc6b3104d 0x1abc47342bf86ea) (w 0xc6e35988d8858f 0xec434982df0001 0x135432a80e908ca 0x287c13a85cf09a6)) (q (w 0x212c1a287990a12 0xafa13aca3f0d66 0x1acc4a742bf86ee 0x26e44c4859285bf) (w 0xc6e013831a863f 0x3c821c1cac7063d 0x1cbc703438b8b56 0x351c6c98a77066a)))) (q (q (q (w 0x9e4013831905c6 0xa6414f82a5005a 0x3ec19c43bd870e 0x2a44181815707b3) (w 0x23c13f871b0d96 0x1e9c14b8181004e 0x7cc15283870632 0x132c39f802d1896)) (q (w 0x6fc22643bd877a 0x35a432485988847 0x10841d7444d866a 0x10866328d5f17f2) (w 0x34421083a90511 0x9c16489fb01b6 0x37f43f8428985ca 0x1454013808f037e))) (q (q (w 0x604265857b0a02 0x8ec144837914b2 0x22c3b581f1053a 0xb41c282710996) (w 0xb1a144c3bd05ca 0xe0c70342c7804e 0x375c1c5832f089a 0x9c414f8d4714ee)) (q (w 0xb413c8027070a 0xa2614483bd05ca 0x55a1c1c34913f1 0xa7c15f427584ea) (w 0x11215fc289077a 0x1b341c18381053e 0xa241de82e5057e 0x1662144c2890e7e))))) (q (q (q (q (w 0x9c2f083350aca 0x3d407d8274857f 0x9c109871d0e02 0x23c18d82df04f2) (w 0x1acc43642758576 0x16fc07d871c8707 0x1ffc00043858b8e 0x3b433286550cce)) (q (w 0x1b342118383070a 0x1c7c0478a1d04ea 0xa644dc82bb008a 0xb4102829f0542) (w 0xc6c51f82df0512 0xcd415f877884eb 0x108c1c142bf804e 0x11415d86cd06fe))) (q (q (w 0x9c414f82a1008e 0xafc0748275147e 0x11e0168279147e 0x2a0213ac6af12e1) (w 0x364c19a42bf853e 0xdd415f829f1c0e 0x55a15fc02706ee 0x16bc43942df8c36)) (q (w 0x25ac47b838706fe 0xa6414f8e07067a 0x18d42cc8335005a 0x9e40138047065e) (w 0x5fc5328cf90707 0x381c48a8959067a 0x166419a8299053e 0x9c023832f0c6a)))) (q (q (q (w 0x16bc430438584f2 0xe1c1ba837f119e 0x351c0bf833d14ca 0x81446e88d311c2) (w 0x166419a802d070a 0x9c023832f0c6a 0x5fc452438584f2 0x237446988e10f16)) (q (w 0x23e21c5c32f004e 0x375c672833f19f2 0x1d9c6158f84867f 0x1a743d543bd8d32) (w 0x173c1de8be1110e 0xcbc2c5831f0bf6 0xc7e13e8719151a 0x24fc1c182bf070d))) (q (q (w 0x24544ac833d02fe 0xe2c19f831f1c0e 0xe1413e8719151a 0xcbc31a8599066a) (w 0xa7c3118279004e 0x9f601680470532 0xec413080090441 0xfdc0a9843706c2)) (q (w 0x25da15fc0271786 0x1dbc15f431f8d5e 0x9fc38c871f146e 0x18c42c185350126) (w 0x29ec38780270466 0xb41508387063e 0x17cc3498599008e 0x9e414f8a810d32)))))) (q (q (q (q (q (w 0x1c62144c27d0512 0x9d44dc858b13ee 0x1a6400085f30512 0xc7c163802d0d26) (w 0xb7c000428984fa 0x30ac21b858b076e 0xafe013852107ee 0x2b9c21c8c9d02ad)) (q (w 0x161216fc0270b06 0xb7c4628aa507d2 0x1dbc04982bf0be6 0x26e438c871f151a) (w 0x1c3c016804704ea 0x29ec14c8743058e 0xafe13e831f0542 0x2fe42f98ad91785))) (q (q (w 0xb7e3878535154a 0xb1c0b4810b0375 0x1a442cc8c2c867f 0xcfc2f985830c62) (w 0x287416f8ae702ae 0x9fc38c871f146e 0xa7c13c80270126 0xa643a1870f005a)) (q (w 0x2b2c18f82a114f6 0xafc4da827d0512 0x1ac447d4047808e 0xa26358897284fb) (w 0xddc1ba829d0ed5 0xb7e3588942857f 0xc7e01386b10cd1 0x12e219fc08f0301)))) (q (q (q (w 0xa5c3d3838706c6 0xb40ac84230302 0xe1a1c1c0470512 0xa5c15f83858f4e) (w 0x42c28a8132857f 0x6fc3fb87f110aa 0x23ec15f8181067e 0x132c01686b10706)) (q (w 0x4ce023873f03e6 0x2fb215fc1c30fed 0x215428a83450af6 0xb413c80a7057e) (w 0x11c39f81f30996 0xb418a8180805b 0x1cfc04584cb12c2 0x1ac4023813314b2))) (q (q (w 0x7c40fa876a805b 0x11bc10f404783ee 0x17b2045c101076e 0x4ce1cb839d0a02) (w 0x814099808b02ad 0x241c0008915055e 0x1a54347822111d6 0xe4c46988450d2e)) (q (w 0x9e40138399001e 0x1364342421f805a 0x3b5c2dc84c30b9e 0x1ccc74587b70f0e) (w 0x22c183893d0e62 0x434a8205076e 0x55c080802d0d1e 0x190c295408b804e))))) (q (q (q (q (w 0x2fe429a88730bca 0x24fc52285e71d16 0x1a54157808b12b2 0x55c016868f0002) (w 0x4b4094408b804e 0x57c2de836d1476 0xedc29a8ed710c2 0x237446b88df1d16)) (q (w 0x1a3c00086950116 0x22e0138157005a 0x11bc76b834d10c5 0x23d446788ef1d16) (w 0x1a5434b821f0116 0x55c016868f0002 0x3104745408b804e 0x9c2f0864d184a))) (q (q (w 0x4a6016868f04f2 0x1602045c21f0116 0x22c28089e70366 0xb434a821f0252) (w 0x1e9c14b865e8117 0x4a62c08585116a 0x57c52c412d8a02 0x1b4418a836306aa)) (q (w 0xc643c48bed070e 0xabc023856b16c2 0x19b451141b383e6 0x142c0d981ef0686) (w 0xc7c16f812909b2 0x22c13e812d02ae 0x1a5c34a868f0002 0x87c0168279004e)))) (q (q (q (w 0x4a622386728117 0x20dc0af836d066d 0x1a5c29a8ed71082 0x2124237883f1d16) (w 0xce40ab884f02fe 0x87c016832f004e 0x22e0458a430116 0xd52096c99304f9)) (q (w 0x284a0afc3650556 0xd1c566417f840a 0x70c4e641b394ee 0x132c1508a7b01f6) (w 0x7be04582c7044e 0x9c300862f1859 0x81413a802d04f2 0x87e04581ef058e))) (q (q (w 0x264c43d8bf90f09 0xb1c0fb808b0e1e 0x1a5c565808b044e 0x9d434780010bc6) (w 0x22c01682c7040a 0x1b140648354844f 0x914125869f03ca 0x29d413f86410c7a)) (q (w 0x1dc43b48a0f0da2 0x2b2c1578589031a 0x9c61682c70002 0x7f40e981fb05a6) (w 0x1a3c4b389230406 0x9e4163820504ea 0x89c31988710872 0xb410f82a103de)))))))) (q (q (q (q (q (q (q (w 0xb434b86af0116 0x9c0d9808b0996 0x22c265829f0116 0x1c3c26589050117) (w 0x2a0461b8a76831b 0x2d1c51341b38532 0x119423781570a06 0x2a243a287950a56)) (q (w 0xbc456c868f0002 0x9c61b8c3b06c6 0x6cc56582a1058e 0x132c3d185f3053e) (w 0x63429a802d0e1e 0xa7c53b808b0676 0x63626582990996 0x6360c681f50e85))) (q (q (w 0x2c0188a470295 0x33405b83e700a6 0x312c50885810b0a 0x22c0c683450a2a) (w 0x22e15085be8063 0x2bca066c6b31271 0xcf4022418d867a 0x63402241b38686)) (q (w 0x1160188299053e 0x334072c09d01c9 0xabc1838733143a 0x1b34018831b040a) (w 0x35a407486950d2e 0xb402280310366 0x5fa0c6c02d0ada 0xa845ab82bb0126)))) (q (q (q (w 0xc6c013815708de 0x33400084d901d2 0x6cc6b4868f0d2a 0xb6018802d008a) (w 0xb450f80fb0b8d 0xc402281b30636 0xc40d98689031a 0xc439f8299008a)) (q (w 0x37ba016c031147e 0x2d840ab403187b2 0x145a022c4d90a02 0xb426440cd8122) (w 0xe1c179868901d3 0x604359812882ff 0xb400f82930522 0x63601684a88253))) (q (q (w 0x1dac3d38bb701d1 0x7c147818d051a 0x56445641b3805a 0xdfc1ba8a5904fa) (w 0x1e9c0f9838706c6 0x7c147828d0ed6 0x14542808dfd005a 0x9c074818d0e7e)) (q (w 0x278409487be83df 0x9f41448ba50dea 0x1a44349868f05be 0x37f452181ef0002) (w 0x60439f85010a2a 0xb400f818d0522 0x4a607481fb004e 0x1a2414d83f3070d))))) (q (q (q (q (w 0x1dac3d381291d06 0x7c147818d051a 0x33e2094c0e9005a 0x634146876b0f4e) (w 0x7be016801f051e 0x290c0f98001025a 0x1e9c61e412d831a 0xa3c0c6828d0ed6)) (q (w 0x4b210fc02d003e 0x27cc54483631896 0xa2c0438f4f0de2 0xa440c081bf0252) (w 0x87c52c815903e6 0x63400081ef04fa 0x4b6016801f01d2 0xb400f828d0709))) (q (q (w 0x75400141ef831a 0x9f40f783630f9a 0xec466482890d26 0x140452181571406) (w 0x3a0c16f8eb709b2 0x21c09686910cce 0x3a401381290516 0xa343b5808d0e7e)) (q (w 0x87c52c81bf051e 0xb400f82910302 0x22bc7414003831a 0x1dac39f80e90aca) (w 0x7c147818d051a 0x1daa046c003005a 0x14442f5828d05d6 0x7c14780e90e7e)))) (q (q (q (w 0xe1c0c68003005a 0xb400f828d0f4e 0x22d42c34129831a 0x23409481b3099a) (w 0xa3c14687a70006 0xb400f818d0e7e 0x5fc7a5400381d2 0x7c13787a7051e)) (q (w 0x12c40238003005a 0x63400180e9008e 0x29643e6827c811b 0x90c1b1837f06ea) (w 0x290c01381570006 0x3a4046873f0a2a 0xc1478ddd070e 0x1404023828d0f4e))) (q (q (w 0xa4c074808d0e7e 0x2004001c02d003e 0x11e22384c6805b 0x251a046c2911069) (w 0x3a600189771752 0x17e452586a107f5 0xc1fb880d0f8e 0x1ca41ea8b8e8253)) (q (w 0x94c65887110776 0x202c3da83f71d8a 0x10e410d412d8006 0x2c1c074853512aa) (w 0x4b4030805d1786 0x11d4237846d126e 0x182430786110252 0x1f1c23f85f912f6)))))) (q (q (q (q (q (w 0x26ec4068ec50f2a 0x1a642c5894707ee 0x1a4c000869712ee 0xd244b3892312e2) (w 0x2074c00304f2 0x8fc0a841298e42 0x2c22096c2410bde 0x230c47d417f8006)) (q (w 0xc4db418191f2 0x6ce27688d6831b 0x25ca0f7c0031375 0x2c620f9c00311aa) (w 0x122c00f421b8006 0x89e0018be4843f 0x7540eb81d314d1 0x90600189e2847f))) (q (q (w 0x21da129c4dd15d5 0x11bc7a1426f8432 0x184c40442758006 0x14ba13ec0030a82) (w 0x10ba144c16707f2 0x2f5c21942bb82c6 0xb1e04e87d5057f 0xc22289eb0f85)) (q (w 0xabc13d892c85bf 0x3022175c0031316 0x238c43088d90a96 0xa6c3fe8a288637) (w 0x214dc4b50a02 0x194c000431f8cce 0xcde31a8598865f 0x1232166c6350599)))) (q (q (q (w 0xc2bc433f8c6a 0xd96001867c869b 0x121a1c1c0030ced 0x121400043858c6a) (w 0xeee00186a48717 0x18a21dec0030d55 0xc35343d58006 0xfa6001857687b3)) (q (w 0x1aa21f9c0030ae5 0x18d416843f98006 0xb2e31a82ca85a3 0x295a210c0030c59) (w 0xc57144238006 0x113600189be885f 0x2cda235c0031681 0x18d4610446d8006))) (q (q (w 0x12164cb800088eb 0x1b4a243c0030fe9 0xc605448b8006 0x127600186ac891b) (w 0x2c8a253c0031015 0xc40644b18006 0x13260018a4a898f 0x82a265c0031629)) (q (w 0x18d4617420b8006 0xace31a82b2899b 0xd2a285c63517a9 0xc4d3434b8006) (w 0x147631a8aae8a2f 0xfea295c0031359 0xc64f43fb8006 0x15ae31a8cee8a83))))) (q (q (q (q (w 0x2e121e3c3c70001 0x18d46c745738006 0x15e631a8d9e8aef 0x28222bec6351b21) (w 0xc40445938c6a 0x16ae0018b8a8b33 0x320a2d7c0031625 0xc78845b98006)) (q (w 0x16f60018ca48b77 0x28122e3c0031945 0xc74845e58006 0x17ce0018ce68bcf) (w 0x2d6a2e0c6350b81 0xc78446018006 0x8d631a82348c13 0x1ba032c0650001))) (q (q (w 0xc572406f8006 0x101e00184068c1f 0x1b6218bc635062d 0x18d43d946138006) (w 0x188600187d68c37 0x2252255c0030955 0x18d442e46298006 0x18be74180008c5b)) (q (w 0x282a318c6351b35 0xc4c546438006 0x11ce00184728c93 0x1bda1fec00307f9) (w 0x159400046538006 0x19960018ec48acb 0x2a5a15ac0030569 0xc75946678006)))) (q (q (q (w 0x19b60018b2c8cd3 0x389a339c0031e51 0x18d46e546778c6a 0x1a0631a89dc8cfb) (w 0xfa341c003117d 0x18d44ec403f8006 0x1a1e0018ab48d0b 0x1432108c0030421)) (q (w 0xc323450d8006 0x1a3e36780008c8f 0xe22346c6350d19 0xc78643898006) (w 0x1a4e0018c1c8d23 0x376234ec0031181 0xc189469f8006 0x1a8600187ca8627))) (q (q (w 0xfb2161c0030585 0xc0ae43ed8006 0x1a9600187b882bb 0x1b92353c6350fb9) (w 0xc32546a98006 0x37e31a80de8c97 0x21a2355c0030f89 0x1e32356c0030c6a)) (q (w 0xc1f146af8c6a 0x1ac60018a0c87c7 0x197a238c4710001 0xc26746358c6a) (w 0xe00182ac899f 0x129a000cf350001 0x197e18382ad8d96 0xcfa359c3f71201))))))) (q (q (q (q (q (q (w 0x122c3fc433f8e72 0x151403b81ee8d6b 0x1b36157844c80ef 0x1b3e263858b1cad) (w 0x1f1c15a8deb0bf5 0x13844a342b5898e 0x18b42f646d39272 0x18b6284811c8bdb)) (q (w 0xabc36cc10b060d 0x12f426b82308dbf 0x1b8607a84650762 0x23c2372c78703dd) (w 0x2362373c8fb0d72 0x21d237ac8e30d72 0xabc34846f78382 0x1c6604d81ba8e1f))) (q (q (w 0x20fc46c81cb085d 0x136429a85090a02 0x72c558471b90c2 0x2b841158dc08397) (w 0x136429a871b11ce 0x15343aa82168e37 0x1a4c1d085d90a9e 0xa4c471454f845e)) (q (w 0x220446d88e10a9e 0x1fe41c1869711a2 0x1d24570848b0fda 0x153e473886109b2) (w 0x1a4e43084d91561 0x140446c85090072 0x1364217454f8a9e 0x21840e086928e3b)))) (q (q (q (w 0x72456f881c8d27 0x2b5c32984568393 0x140c19c81c915be 0x237434988d9153a) (w 0x153c38d886111a6 0x15341928bc88393 0xb1457083d90706 0x2344440836d0e92)) (q (w 0x1fb4473886109b2 0x238c467848b0ff2 0x140c19c84f91852 0x237438d81c90a02) (w 0x13640e5432591a6 0x72e430832511b2 0x1424473854b0589 0xc9446c81cb107e))) (q (q (w 0x72643081c9119e 0x233a0e5c5151bf9 0x145441f86990aa2 0x2d8446b8a1d10c2) (w 0x55c26c81ef0f0e 0x70455843258392 0x218426c832511b2 0x2074150831a864b)) (q (w 0x136446c8ab1039a 0x72419281cb10c2 0x23841d088e28397 0x235c34a87a30637) (w 0x234c46e85950a8a 0xdbc1b886d4864b 0x236c6fe80fd064a 0x8bc3fc88611102))))) (q (q (q (q (w 0x1d2424587ed0706 0x239c57081c902ae 0x233a1b7c4d90396 0x218441f812f07c6) (w 0x72c4738749143a 0x1a4c46c836f16c2 0x55c26c81ef0f0e 0x85c192412f8392)) (q (w 0x4bc57e84050eaa 0x19b426083d108d2 0x8bc34988d906de 0x239c3a48ae10706) (w 0x1fb43fc87870396 0x7240ab848b03de 0x234444088db10c2 0x4be26c88d311ba))) (q (q (w 0x13041e883b90835 0x7bc3c38a1d0cda 0x207451e8a348393 0x24443d18bad11c6) (w 0x1e1c3b788d311ba 0x1cdc3438c868397 0xfec15583290daa 0x72c25e83b714f2)) (q (w 0x236c59988cf0392 0xc640f788d11102 0x8bc25387e50ff2 0x195c24587ed0706) (w 0x55c09384d915c2 0x2bf4202812f0a06 0x6e20e4c8d311ba 0x2b5c31281c30256)))) (q (q (q (w 0x353c14788e3103a 0xdfc62283d91a8e 0x72441f838706c6 0x1fb43fc8a1d0706) (w 0x122c0f783190dae 0x4bc26c865715c2 0x274406b881c8257 0x37f441f81ef143a)) (q (w 0x239c28085110a2a 0x4bc46988dd0256 0x72651e869e8257 0x4ba0e5c6e516c1) (w 0x63c0db42178fb2 0xf3422886bb02ce 0x4140848df7085e 0x7bc3ca8a1d0396))) (q (q (w 0x63c29d81aa831f 0x1e54488821711ce 0x236c0ab81ef0f0e 0x236426c88d11102) (w 0x23620c7c8d70256 0xe0a0d5c12b0a76 0x238c0d5874907da 0x13640e3881d0542)) (q (w 0x1f44473812b11b2 0x63c284848b0fda 0x235c09588d909b2 0x63c574883e831f) (w 0x236426c869911ae 0x312c41f418f8256 0x1c7446c41ab838a 0x353a10bc5350256)))))) (q (q (q (q (q (w 0x6ac40e82ab86fe 0x23640978217038e 0xd9c36a412f8256 0x37041c1822f06d6) (w 0x220446d874915c2 0x1fb40e288e709b2 0x14d4097848b085e 0x233c09588d909b2)) (q (w 0xa5c5ca412f831e 0x85e0e388d8831f 0x2072117c1c111b1 0x6fc41f88d91d1e) (w 0x234c46e81bd0382 0x8bc430432590c2 0x2dc5ca8150845f 0x161468484af052e))) (q (q (w 0x2de46988dd0a06 0x56c03b84ab18b1 0x23744c2841111ae 0x2dc0ab853511a6) (w 0x6f441f81bf103a 0x8bc1928585016f 0x15b4193432990c2 0xc9c14e8c54864f)) (q (w 0x4ac1c382911166 0xca424e86d102b6 0xc9405b832d11ae 0x20fc0df881d11ba) (w 0x8bc4698861037a 0x2dc19d8d4e816f 0x6f40df883f103a 0x12bc4e540b790c2)))) (q (q (q (w 0x1db42c3422f8752 0x2743b0432595fa 0xa8414888e31166 0x54426c84fd02ae) (w 0xc9e46c88d311ba 0xc9c194c0ed1a9d 0x237405c8081064a 0x2d2192c0b711a6)) (q (w 0x23740a889850556 0xc9419480b711a6 0xaac0cf40b5816e 0x220c06a80ad016e) (w 0x2b605a8147006e 0x4940d0812f0d1d 0x2b4008807900da 0x2dc0a88147006e))) (q (q (w 0xca405b4037816a 0x30d201bc037015b 0xda05ac0ef0336 0x234c7364037831e) (w 0x652155c8dd016e 0x1445fc80810166 0x13c62280b68167 0x1be424e404f806e)) (q (w 0xc9604e8668832b 0xa440cf88b302a6 0x13c07a81390162 0x52a193c037016e) (w 0x4be193812f031e 0x63c0a5822f0a31 0x4bc03288d311ba 0xaac02788d90356))))) (q (q (q (q (w 0x14446e80b70ab2 0x4be19388d3006e 0x2b409780b10351 0xde05b8037009e) (w 0x237c47085cf078d 0x239c1c480f1031a 0x140c28a843902ae 0x160c56788e30256)) (q (w 0x2b5c46c83330b02 0x311414788b3038e 0x23745998387119e 0xdc40e80b711a6) (w 0x71c39e88d8809f 0x2e541c081a90106 0x2dc46988dd009e 0x296a027c037103a))) (q (q (w 0x55c13a827d0fe6 0x1214346874915c2 0x261c09b88df11c2 0x239c14688b30126) (w 0x5444ed8319172a 0xf941ed83e711ae 0x238c230845f0aae 0x207405b88d111b6)) (q (w 0x234c4c28439006e 0x24e027841f11ba 0xf9c0a882991729 0x2dc049833308ba) (w 0x23744698985006e 0x2db2049c04f083e 0x13c04982170abe 0x207405b88d311ba)))) (q (q (q (w 0xfc4568404f806e 0x284467807302d2 0x22ec46b828d197a 0x66c0c9855717fa) (w 0x16045088535033a 0x28f402780eb01da 0x236419988e3088e 0x237446980b7038e)) (q (w 0x3162049c037103a 0x238c049812b1c6e 0x20740e388d90666 0x237446980b7006e) (w 0x10c0fd86b08127 0x4ec14688b30142 0xe1c1ed83e7172a 0x16042c2819d17f2))) (q (q (w 0x234c0e388d9147a 0x220c01b881d11ba 0x2dc02780eb0126 0x22cc0788c588087) (w 0x2ccc62288cf051e 0x10c0958145070e 0x71c46c833311c6 0xdc40e88d311ba)) (q (w 0x52201bc0b7009e 0x10e0408afd016a 0x7ba000c5150001 0x70c40e404f815e) (w 0x20601b883f1a9e 0x24e01b81c5107d 0x207457083311a35 0x20fc46988dd0386))))))))) (q (q (q (q (q (q (q (q (w 0xcf44738319006e 0x20405b837f070e 0x23642798ae0815b 0xc6419e88e7015a) (w 0x20fc05b837f070e 0x2362056c081006e 0x37c473340938126 0xcbc16a8589015f)) (q (w 0x15b42f488e108ca 0xcc40ab81ef0f0e 0x24c05688d311ba 0xcf447382ef05c6) (w 0x22cc15088e3070e 0xdfc0e1881d0522 0x2dc0408037107e 0xdc77983ac806f))) (q (q (w 0x24e54684b08103 0x7bc50e8081107d 0x234c736833102ae 0x6540db408191ba) (w 0x55c1d88474815b 0x28f40668447086a 0x160440e85570aba 0x1dbc471812b0102)) (q (w 0x2d646f88e3133a 0x2de2bf84390c0d 0x42447382530a51 0x1cac15d846f0696) (w 0x28743c3879502ae 0x115446b81ef1aa2 0x157c2ab84230796 0x160451e853517f2)))) (q (q (q (w 0x236c46f80b50102 0xdc46988dd1102 0x1abc05b40b58256 0x20743e183331bfa) (w 0xdc46988dd0102 0x1dbc50e80b50256 0xb6440d40b783de 0x1eb42c6863b0c82)) (q (w 0x59c014852717ba 0x1a7c66c84330182 0x28f43e18b9d146a 0xdc4688881103a) (w 0x1f940f7876f143a 0x20440e8447094e 0x16b446b80b711c6 0x155c2c040b5816a))) (q (q (w 0x181a05ac0b50256 0x19205bc6ef1462 0x20451e40c18aae 0x2064678037138e) (w 0x20446b80b50ae9 0x20605a82d5032a 0x16f2078c50b0bd9 0x2c3479b412f811e)) (q (w 0xef209bc4af0296 0x392c180418d8c2e 0x1a7c46b418f8606 0x640c14193919e) (w 0x1402481508307 0xcec1a080128093 0x22640e3801a8337 0x5463c82208037))))) (q (q (q (q (w 0xbb400941ab8012 0x19a210bc387046e 0x734187422185d6 0x6bc71541cd9f3e) (w 0x1634445863c835f 0x94e3e0848c845f 0xaae22182a111c5 0x145c16cc445103a)) (q (w 0x4ac46c84d9006e 0x39043a4825285d7 0x94e47388d111b6 0xbbe2e788111dc9) (w 0xb2a193c49f0709 0x169c44642e585ca 0xdc37a4329874e 0xdbe1918ae0865b))) (q (q (w 0x129a1b8c7d111b1 0x12c0a343858fca 0xca62d283288097 0x72a1c4c4430ae5) (w 0x2d244aa43c789b2 0x144c1fb879a87a3 0xf9635a8a9287c7 0x7a1f6c48b0ce9)) (q (w 0x1e4c00f44118b8e 0xfcc2278f9f0522 0x122c3ce88f511ba 0x24f429d849d141e) (w 0x15b44ae80270aea 0x106e0fb81f503e2 0x136461c846312d1 0x182c24587d30836)))) (q (q (q (w 0x191220dc56d12ba 0x30b4148882b089e 0x169c2d2841b12b2 0x9c2b6895d0916) (w 0x1e4c703441b83e2 0x2584149801f185a 0x169424e8a0f0836 0x7d447a88dd0b4e)) (q (w 0x25740f881f7004e 0x2f24210441b8ada 0x37041ec844f0a8e 0xe1c14883631056) (w 0xc6463f8657063a 0x1f4c46e890d1136 0x9c20d848b0ff2 0x18f4720872688ab))) (q (q (w 0x3aec2c581230492 0x24f434a895d0c16 0x243444d859b0a76 0x23d424587d3055e) (w 0x80425387e50836 0x169c0fd85c51c0e 0x7dc0f881f50b4a 0x30e2100c02711ba)) (q (w 0x321410084578e9a 0x127439a88dd08aa 0x80647a80270836 0x8044b485771d25) (w 0x32140fd85c51c0e 0x23742d385a508aa 0x106c47a848b0fda 0x9c0fa849d0e6a)))))) (q (q (q (q (q (w 0x29e2100c1f103ee 0xc6463f8a4d0dc2 0x381c1028c85060e 0x1694100801f185a) (w 0x237420d82af0b4e 0x1ed424e873511ea 0x9c0fa84a70fca 0x381a100c1f103ee)) (q (w 0x7c616882b025e 0x8044b082930542 0x9c46e85a70b4a 0x8060fb81f503e2) (w 0xa843f585d70399 0x16a42d386330872 0x80434c893d0ad2 0x7360fb81f503e2))) (q (q (w 0x25842b784570af9 0x24f44ae853b039a 0x80434c82d50d2e 0x7360fb81f503e2) (w 0x7c04e85bd11b9 0x7d4013864d1c0e 0x3e7a100c1f703e2 0xec44f08a350522)) (q (w 0xa4c2e184c712c2 0x7d40f885a503ee 0xfb220dc2010b4e 0x117c223858509b2) (w 0x25a41d583a71056 0x188c0e6894b04ae 0x25a410085d10522 0x381c0e6894b04ae)))) (q (q (q (w 0x7dc0f881f50836 0xe9e149820084af 0x95e1d3825712c1 0x7c40fb82911579) (w 0x95c100c20103ea 0x11b2194c32904af 0xedc46e858509b2 0xca47038c9d0872)) (q (w 0x7c40fb81f51122 0x7344a584c713c2 0x7361008257004e 0x7c60e68b6d091d) (w 0x7ba0fac6e50981 0x3ea441741f7917a 0x95e0e388248403 0x25340e3808f0845))) (q (q (w 0x1e9472c4329905a 0xe1a1d3c44f152a 0x3e0441643ab8eb2 0xfb64a6893f11ee) (w 0xc1c1578f6711e1 0xca42828037040a 0x129c36581ef143a 0x23dc0b482208653)) (q (w 0x233a20dc8df127e 0xdc46c88d7017a 0xa7460780a8817b 0x1f414b80b9083e) (w 0x7340b8817300da 0x109c1c0861e8173 0xca42b640a98152 0x7c53980a90b96))))) (q (q (q (q (w 0xe1c5bd8d73032e 0x5c405c84611876 0x9c036807102e6 0x13f403e85030a12) (w 0x9fa036c1cd002a 0x1cc24e8243141e 0xa3c00f80a1013a 0x4c0d08507100a)) (q (w 0x1f40cf837f0702 0xa740e6801509fa 0x67c1bf83810026 0x50427e807d00da) (w 0x3d44d2813d0286 0x2408e8125002a 0x902036c1cd004e 0x8e40a84071813a))) (q (q (w 0x2e60e689ee8153 0x50611c813d870e 0x9c004811d027e 0x54455b819a827f) (w 0x9c004811d027e 0x20209fc1cd00da 0x133420d83290b7a 0x6ac32186288287)) (q (w 0x5460e6801f066e 0x542035c06b0755 0x97a0a8c07d0d2a 0x1ac0a880730d2a) (w 0xa3c07785750d32 0x73401380ed0026 0x5460138cf480d7 0x65e03e84190349)))) (q (q (q (w 0x5440cb8143075d 0x1274507827f0486 0x73400a80f5004e 0xfbc1d882408287) (w 0x11844fa83af02a3 0x1940d2858100fa 0x28404e806b0286 0xa7411d828f003e)) (q (w 0x49400a8acd0026 0x3b409c813b00da 0x2408e813f01de 0x542035c1cd004e) (w 0x7c04e80b90476 0x4962c089f508c2 0x1a54200825f00e5 0xfc401981ee8287))) (q (q (w 0x274050825f00e6 0x1c2019c9f5003e 0x109c30189b10762 0x388c019840300e6) (w 0x27d423080a1003e 0x16f41f64033839a 0xebc0a180bd0066 0x2742c089f5024a)) (q (w 0x3d4013801f0142 0xde405c8381002a 0x4e4036828f039a 0x9c004811d01de) (w 0x1ac0cc819d0172 0x1ac05c829d027e 0x1ae192801e8067 0x2e40c8819b0151))))))) (q (q (q (q (q (q (w 0x19a2039c1cd0702 0xcc0a980a181ea 0xa340cd83868153 0x27405440bd839a) (w 0xcc03980bd003e 0x9c004811d00da 0x1b60e683308067 0x67c0a9809d0141)) (q (w 0x4f409d819b00f6 0xa4c00f829f0172 0x9c004811d0066 0xa8c0f44033839a) (w 0x7341d74073822a 0x2860e684fc80f7 0x2a72054c1cd150d 0x7344d840bd839a))) (q (q (w 0x4960e68abe81df 0x2bf209cc1cd169d 0x73400b413b839a 0x4e0e68012802f) (w 0x13ea006c1cd0019 0x734573413d839a 0x50e0e68c28827f 0x4820a8c1cd0ab1)) (q (w 0x73465b4121839a 0x65e0e68d088323 0x35ca0ccc1cd050d 0x7346d7419d839a) (w 0x6ae0e68aa0834b 0x5f20f4c1cd1cd9 0x7346ee417d839a 0x97e0e684528483)))) (q (q (q (w 0x2fe2143c1cd1549 0x7346b84329839a 0xeae0e687b08663 0x3192199c1cd0665) (w 0x7346a843af839a 0xfbe0e688c887db 0x252200c1cd1395 0x73445d4095839a)) (q (w 0x160e680048807 0x1e0218ac1cd0629 0x73432c4419839a 0x107e0e686fe8837) (w 0xfaa213c1cd0f45 0x73474543eb839a 0x11560e68b7888a7 0x11c222bc1cd0d5d))) (q (q (w 0x73476b445d839a 0x2ce0e680b288c3 0x39aa021c1cd0085 0x7340c14463839a) (w 0x1260e680488307 0x85a0cdc1cd0335 0xca40a141cd839a 0x50e1cf83a90746)) (q (w 0x358a10bc1010ff5 0xe7e1468387051e 0x1f4c14889f51529 0xa4c4a789510916) (w 0x3245d8847a88e3 0xedc01681f70922 0x108c265805b0136 0xafe15f84348193))))) (q (q (q (q (w 0x88a049c09315ed 0x22da111c1ef0ede 0x68a111c2230526 0x2a1223dc15102de) (w 0x15b41c2838f0722 0xe1434b88e8870b 0xe140498916870b 0x88c48d8391071a)) (q (w 0x24c01388d08127 0x76363801c8127 0x88e04b8167036d 0x3de04980f702a9) (w 0x55616a8697066d 0xe160438c750949 0x2f21c6c4930981 0x824564438f95be))) (q (q (w 0xf3c1c14391820e 0x1d421c1c5d50b6a 0x14a4297805b0e0e 0x139426e8aeb0b5e) (w 0x227a242c09308de 0x12360e981d91b92 0x10fc1118e8908a1 0x7bc28b842f143a)) (q (w 0x149458e449f8126 0x5760f7876f02ba 0x10dc35f843f1031 0x108c3b781070866) (w 0x2eaa25ec09303de 0x71c41844dd8126 0x173c119896c89cb 0x26442248a8b0b7a)))) (q (q (q (w 0xa342538579003e 0x30ec18c8f3d05aa 0x238c4bd8b33092e 0x125e48e80270fb2) (w 0x140c327823d0295 0x264c43b423d81d6 0x6fc5ce44f991f6 0x1d1450e84551062)) (q (w 0x6402c842912a2 0xabc43b895f114e 0x5bc27c885511f6 0x238c049815302ee) (w 0x4a227cc0270853 0x26c00e412981aa 0x1bcc3c18f91012e 0x4a4499810b16b2))) (q (q (w 0x54c29088a70176 0x24c27c802711c6 0x20c200ec153015a 0x7040df895108aa) (w 0x74056c877041e 0x10a200ec16f0032 0x7406d80d5142e 0x4a60bf801e803b)) (q (w 0x2b40a98575003a 0xb7a00ec01902de 0x32ac26542df838e 0x10b428b4429815a) (w 0x2b434d44f98cda 0xb8c1c344fb90ee 0x15d417282cb09fb 0x82436242cb804e)))))) (q (q (q (q (q (w 0x42c54883071116 0x190c4e442098126 0xe1c147841e85cb 0x69608881a48a0b) (w 0x25ca165c6990595 0x2cc02145198b16 0x10c67f8c568087 0x6407585570342)) (q (w 0x7a420e40438022 0x68406c82770a66 0x3ac2ab80430346 0x23ec00e801909f6) (w 0xc5441840438d32 0x11ac50e897b01ae 0x238c157810b03de 0x42c02188550852))) (q (q (w 0x6401388e3055e 0x24cc2ba869911f6 0x65427c89d68087 0x3f40e2802711c6) (w 0x25444998855059e 0xedc38385728167 0x1c24351820d0876 0x26c27c86c50d8e)) (q (w 0x171c265842302ca 0x36604981ef0ede 0x68604e8505003d 0x78c21d8e4507e5) (w 0x229c33684c10766 0x24c0f7878712be 0xcac1698f3c84ef 0x136405f84e11c46)))) (q (q (q (w 0x39745e9873704ee 0x141400f820304b6 0xa5c0d0866902ca 0x8a406c81c71062) (w 0xc647bc830710ee 0x11343ce8a1d0d96 0x2ec24581ef094e 0x49c4a8895f114e)) (q (w 0xabc17c80430166 0x42c2ba869911f6 0x238a021c0931266 0x10e02180b3804e) (w 0x25440e287230759 0x35c43b883100da 0x287442a80fb1c36 0x231a05dc8e303de))) (q (q (w 0x2b46558b9d02fe 0x9c05d80e101d6 0x7400c81ef143a 0x120c165869911f6) (w 0x1dbc15f401d8086 0x172c4b6404383de 0x7ec2e783b10b66 0xc8c10b83650f3e)) (q (w 0x118c499897b09b2 0x1e1c418806d062a 0x7bc0e187ed0e6a 0x23ec239848b093a) (w 0x744a1801905aa 0x2fe22e85808177 0x4441c5850309a5 0xb5448940d99266))))) (q (q (q (q (w 0x20c408580910cd2 0x7405d885501b2 0x6405d885503d2 0x640f440bb8166) (w 0x244c04881ba81b3 0xde40d140e18216 0x1e2437c80e102da 0x24cc2af846f1952)) (q (w 0x6426c85030276 0x9c471801d1286 0x36441880eb0176 0x7434b81f281c3) (w 0x14d4255413b8176 0x4ec48989430176 0x4ee0708581003a 0x14c1d183e707d9))) (q (q (w 0x24cc088864f047a 0x2c06c80e10276 0xc410d40d98032 0x20c40e1802711c6) (w 0xf1a070c0d910aa 0x36401388e30062 0x118c00e89430176 0x24ca05dc0e10032)) (q (w 0x6407080bb00da 0x2ec78184ca8177 0xc941d640d9803a 0x3640df883101c3) (w 0x7405d8f0310ee 0x140c12f858481b3 0x42c499803101ea 0x24432940d981b2)))) (q (q (q (w 0x250c06c8831037e 0x2cc00e80bb10ee 0x2ce0498a6e803b 0x1b0205dc0930fe5) (w 0x24c00340d98126 0x4ee04986c4800f 0xe6a0d0c0930d8d 0x24c51541bb8126)) (q (w 0x8f6049875a842f 0x1afa12dc0930d75 0x24c61342778126 0xb2e0498bdc857f) (w 0x32c2167c09317a5 0x24c0ff43658126 0xe2e04987ce83ff 0x1621cdc0931c89))) (q (q (w 0x24c1da40598126 0xed60498ea28747 0x29aa20ec0931d11 0x24c72e44298126) (w 0x11ae0498a8288bb 0x3b8a260c0930dc5 0x24c2a144fb8126 0x13de04984f68a0b)) (q (w 0x1b6a297c0930d45 0x24c18945438126 0x151e04986a08627 0x192a2a5c0930d51) (w 0x24c40d454d8126 0x6d604981b48a9f 0x1142001c0930005 0x24c3e444518126)))))))) (q (q (q (q (q (q (w 0x14de04985368aa3 0x6ba267c093099d 0x24c06441af8126 0x140c05f85848127) (w 0xce0088032817f 0xfba064c0270615 0x118422941338266 0x2364551881c8617)) (q (w 0xbd431843ef91c6 0x17e4134836485eb 0x5fa134c3f71856 0x18e45e8436582a6) (w 0x40434e844d03de 0x13e421141018646 0x1186304894688a7 0xd5227cc41d0d85))) (q (q (w 0xef21aac35300c2 0x203a1dec36b0fde 0x7bc4ef83f3088a 0x212429d8c0910aa) (w 0xa6414f8b4287e7 0x3e7a2acc5690b7e 0x157661d828d051e 0x15de1c0837f1f3d)) (q (w 0x4722bcc02711a5 0x2baa2bec2a30a06 0xaec24384df09b6 0x28741db834b08de) (w 0x121e0f787950f0e 0x15ca2bfc3b70b5d 0x1dbc21d84330812 0x58c12d458783de)))) (q (q (q (w 0x3dc21184cb0136 0x3de0f78a1d0446 0x941e7825b08a1 0x58c29284310866) (w 0x9dc08644318446 0x149629d87e8821b 0x162610b84e9085d 0x107424f84e9042d)) (q (w 0x166e0f78a1d0446 0x2d0a2d2c0fb0b8d 0x169e1478291051a 0xabc2f3822b0899) (w 0xd9c12581ae8457 0x12742f38649141e 0x6be01380370442 0xdc0d7836b0bcd))) (q (q (w 0xa442df41af804e 0x16be0b481ae8b53 0xa746ea87671082 0x213414b85a9003e) (w 0x16a62df88491072 0x14ec2b6862710a5 0x22c2e784d910aa 0x16a442485650c5e)) (q (w 0xdcc2b481c50a72 0xa5c2b481c50b7e 0x261a2d4c5690b7e 0x15b442945b38886) (w 0x15c43b7879502f6 0x212429d83f303de 0x5ee2b481c50a72 0x16fc0e2829706e5))))) (q (q (q (q (w 0x185437d43738ad2 0x14dc6e085250642 0x61441c884d0a76 0xdc7c5808b10aa) (w 0x7c2d78569004e 0x16fc41c884d0522 0x5ec1b982d30ad2 0x14e442485a910b2)) (q (w 0x212a045c569038a 0x168c361417b8672 0x914125863d04b6 0x23fa1b9c1d5055e) (w 0x142c194436f86de 0x151410c43f38aae 0x302292c6711b82 0x18d21f9c58507e6))) (q (q (w 0x2ae25a82b30156 0x15da29bc1c31041 0x261c4164539851e 0x21421c80c108ae) (w 0xbb441a8cdf07da 0xa4c7cf8831067a 0x70c29c8387051e 0x22c0bd8537051a)) (q (w 0x11c219ec291091e 0xc641cf44578ada 0x1a5c47884570d9a 0xcf401c847101f6) (w 0x22c0bd8027006e 0x6408e8a2c867b 0xe7e013806d001e 0xdfc03c81cd033d)))) (q (q (q (w 0x1a5c1308360839b 0x3cbc0e688990582 0xa5c14e8df306fe 0x344426685ee84c3) (w 0x7ec64883c50b96 0x1a6424e8735060a 0x255419180fb004e 0x1d9c13082d502f6)) (q (w 0x7c150839f1be6 0x253a130c297053a 0x25444a488970006 0x2f1c366856d11e2) (w 0x3ec1bf826111e2 0xa7414b839f1be6 0x5ec01380370542 0x98619e801f0116))) (q (q (w 0x5ec0de82190ad9 0x218a1cfc2610116 0xdc10c800305aa 0xcf400f886f10b6) (w 0x5ec0de8875004e 0x866130839f0116 0x16021cfc4ff08b1 0xa5c187438f871e)) (q (w 0x140414d83ab1c46 0x864433839f071e 0x5ec1308039037a 0xa8410742198116) (w 0xfb2107c2610432 0xca42af85570a16 0x22c0bd85370182 0x86610785bf091e)))))) (q (q (q (q (w 0xefc03182770eb9 0x10cc10a85d90406 0xc0c18280c7086a 0x3ec33488171062) (w 0x1dbc19186010386 0x12d424e873503de 0x140421c851b013a 0x16042c1813f09b2)) (q (w 0x83c2df85370432 0x22c0bd833d003e 0x302045c027006e 0x1602060c3290a16) (w 0x140c151850307e6 0x4fe44e8604818f 0x16042c28ac319b9 0x22c0638503041f))) (q (q (w 0x181434b881e842b 0x20d42b5856f058a 0x2b4055826f037e 0x122429a8585042a) (w 0x22c06385030b02 0x289c0cd83c28157 0xa6450881ab034a 0x12bc25089d51586)) (q (w 0x16140638489024a 0x2ac04585030b02 0x22c0638489017e 0x5541488c2c8157) (w 0x17fc07040bf804e 0xeac22a8a11017e 0x3adc096825f01ea 0x16040cb84af095a)))) (q (q (q (w 0xbc281858508b6 0x140c05582a3005f 0xa5c0fc40bf8116 0x2fc0f481259876) (w 0x79a055c08b0156 0x19a205fc1150066 0x10546eb412d883a 0x1b44544856d0522)) (q (w 0x5a427a81170f2e 0x22e402b4117910e 0x37cc6bc85b31c0e 0xa844d48d93012a) (w 0x45459a4057852e 0x7ac0b881cc832f 0x15c19d80ed032e 0xa740558125030a))) (w 0x15e04587d9052e 0x5b400b82c10831 0xa5c14e808b00ae 0xaf))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121520014421336178),(1,34156102457737450050936866),(2,101716369547399),(3,1805962143481282566),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,8264798949741574537249),(14,131956496031856),(15,1425454),(19,183),(22,56630755123222),(23,8302003213752281014417),(24,123705259122711),(25,10537328779),(27,12214255649),(28,123155772538913),(29,118761685377159),(31,508963388580306958),(33,247615514129584102970457473038),(34,846826250805483333048840445974),(35,4169428079252425007121),(36,7969768143101006848135),(37,6789163011584847675527),(38,7969898747490334834823),(39,50031738667022),(42,7261716727097430492021553269448794),(43,968376734759133217),(44,3689785696344714002461),(50,121510666362994),(52,846770748727132299),(53,11677155350),(54,1013428126678753425),(55,463901001343385614),(56,5369282607),(57,65289927138348528850583690),(58,103371644061172647422779414),(59,58829979230234),(61,116561924391106),(64,123707273224246),(66,66498447197157976588845200),(69,14429650977),(70,136351186878480),(73,34458186293667913147875350),(74,98967590600871),(80,977399330331181209),(81,117659959230615),(82,981884784526180375),(84,7933045819780329840787),(85,15101255713),(86,8855423550362076708897),(87,579412160151293857328032825391),(89,264949393471234821048244518918),(90,1013409982253522998),(91,15237983500606470619153),(92,103915124400267),(93,14942407690241203429452),(94,1013429227600052418),(95,64986920902181576403771538),(96,68010231796106400993132701),(99,123709487816857),(100,16173678608),(102,1504264404861640721),(103,990895282651816076),(107,157231840673809),(108,1787947744971800582),(111,950359589014364275),(112,9730998294),(114,1288079525166833686),(115,9150593984536695742522),(116,1117019163975868536),(119,9150666051479267770566),(120,69521278381153046150914163),(121,65289816381322892860866696),(123,15091188602579521372185),(124,8633913992243559088167),(127,614090803558139176332473483398),(128,4464630028179209642009),(134,212942008510136900825406062598),(135,127008761045161),(137,9150566894760553275417),(139,30908202161630105094254616222156423223),(140,12322934004627232448526),(141,8523409191281412472856),(143,8855491120853322301482),(144,98968060395688),(145,13577312604388663763017),(146,107212921053329),(148,11677204506),(149,1013429225384730678),(150,14351814606018979151882),(151,56628540203025),(152,14020070494802197045277),(153,9187514500331140153544),(154,10552519497145680920598),(155,547234787217611050929297162374),(156,75264635363109005894017224),(157,1823976541990764550),(158,1121515618656944322),(159,8633778867210361110561),(160,101165606985865),(161,132506252320925),(166,121503618965592),(168,995415927595483293),(170,1859771),(171,14362787926),(174,436899193446080526),(175,11585073224685896048666),(181,7932928700348475007112),(186,132501621375009),(189,118207701319704),(190,8043591158639566749851),(191,3154378778),(192,1080992565912412218),(193,7933018772341022417032),(197,203417369329699),(198,1711418441103540269),(199,767611684168065468537604784168),(200,12081029255),(201,8043618185727237685262),(202,287),(203,7932928698149116190855),(204,842269347921682575),(205,101716369547403),(206,12081029262),(208,1841990940500246534),(215,34760306928473549503209498),(217,72544183234989031347585078),(218,117578587760863920963895313),(221,1805998431794724936),(228,6715263411208357068832),(229,517963990832963606),(231,13355960682153648021546),(232,80273610948643),(237,873790146729820294),(238,7158178969948368552070),(239,873796743799586950),(240,124804368777350),(241,2332724718724998253256490438705158),(242,14905419600110310195234),(244,1013416579323601041),(245,873797843311214726),(246,1121530462063730841),(247,428),(248,68009752117698541332332577),(249,8855491117547875336279),(250,48384350765078),(251,47834259308566),(255,255045873156951779398740230154),(256,86446829827249105673650198),(260,51509958133631061579194132508990128138),(261,114860719424482289627127837),(262,10847144907794660253702),(263,8855450585158007357584),(264,8634112174271494750222),(265,123157450194977),(267,1747451636638908488),(269,2147663889),(271,1040455772025577518),(272,4243016879570935824406),(273,157236269940747),(274,1035927981128999046),(275,2147696657),(277,517946396431826966),(279,67133519155187911042231414372339908647),(280,1753174),(281,70126220807211690409509038),(282,981902925864427635),(286,1837523629186318408),(287,247723820377620494),(288,98967590625448),(297,511825889608644089368301604118825305440310),(298,10994736874783114616842),(299,981863890114265121),(301,1751918947952836614),(305,8633913992245169733770),(308,7342497225312351914061631659786246),(310,14362001441),(311,1117024659453141020),(314,544998783407841367),(315,1769933346462318598),(318,63779258458189),(323,1013431426891710658),(324,190221619183627),(337,14497276099),(341,819734853284667446),(342,311),(345,136903225057395),(346,8486484121854327742506),(347,11289920813158069854226),(348,4464621029226359218201),(349,12766687287315840819219),(350,1080966171660525626),(351,123624987840963526472687634),(353,8634085085595334041626),(355,6774572423133787505701353259548690),(356,851282596369686674),(357,1824007879146037254),(358,819754100241612915),(359,1842004685469474822),(360,837769598262722675),(362,1532018),(364,100062068351030),(367,53332488142865),(368,127243722429311588778786836),(370,58827831894030),(373,119309226369078),(375,911199133143313345303431356470),(378,134704335593587),(388,1053941280395108458),(389,1121528813467484317),(390,1585320401323098144),(391,810742502202245148),(392,13909362977973501091862),(393,15054128486197920202784),(394,1121520015293784209),(395,75264487744115471537471603),(397,72544183072825906905448502),(399,136905640812658),(402,3154329622),(403,981904030141407347),(404,1013431425616593053),(406,1080987068085764150),(407,1099002567986659442),(408,810744151738220686),(409,1085491218274820249),(410,9187564043226314096814),(411,15705333875),(412,123709487775768),(415,72543851193611646823170163),(421,517970588104065111),(422,1585320401054597152),(426,1414163272303001611),(428,856725237389530740534217719834),(434,10402258976),(439,74960263522864768336977945),(440,8264961050187745640480),(441,503637012683250568798615480422418822086662),(449,113652235457531251960594505),(450,873778601320824847),(452,62128917282848),(453,33853944816845430664527916),(454,3813563557349565451057300626683036591835922438),(456,886458769066929894236673728519),(461,1837523630058872904),(464,544998784414605372),(465,67797402372312751034157166825516400650),(467,4169446099150908424209),(470,1187886),(471,1121520016233611421),(474,1823983689890152463),(477,208914994790492),(478,14020939676883748233242),(483,977344347165614102),(484,1035946675981140177),(488,1117015867520909405),(490,202317723697256),(492,208914994790460),(494,1080965076914143279),(497,7018293122932747845498288541982746),(498,62129588371516),(500,1585320401323032608),(501,1121520017038917777),(502,1013428127618662594),(503,871582331471045670604538036256),(506,1417262),(508,208914994659388),(509,63779392733266),(510,63229099991127),(511,12175328519691929477130),(512,66800678679089828448092308),(513,103365569912985),(515,981863887563653142),(520,11677204502),(525,9187564043223227007144),(526,1751930493898776586),(527,103915124400275),(528,202317723664464),(529,2147663886),(531,1085491219952844953),(532,247605841542286926641138581510),(535,53332488683552),(536,454664764135704246773196207125195944886299),(548,1693419988130267192),(549,968382784086392978),(550,30790016974870),(552,14315123814493904920648),(553,436897548205293590),(554,1013430325701976209),(556,123709555286161),(558,1751932692922064902),(560,9150566911253361721366),(561,1013428676434567313),(565,30225322453892447301099559),(566,48384350666807),(568,128657894269024),(569,409860005374984217),(570,8043753311868605218931),(571,12470404365078758055954),(572,9150666051479267508390),(573,66196068195332123476000915),(575,13355960685452451438683),(576,102266325909520),(578,3858483556694910338239653052797115670122872838),(579,284757342565278253867430330374),(581,413),(582,196828017123363),(583,85772108693537),(585,2028471242300489109506482273075206),(587,8855279414832834674800),(589,1585333595798208585),(590,432),(591,247617327665905478158510194711),(594,1425423),(595,420),(596,1974318),(597,517964540790104090),(600,416),(601,100953940049995807582715918),(604,481918149437284378),(606,16949624552937285505597928913105960970),(607,12618090910408166268998),(608,222846737750257574251306500102),(611,424),(612,58830046847058),(613,2147696662),(615,32342455289248690274164770),(622,247614305093047990154204168202),(625,9150593952646094004252),(626,1080943082923106337),(630,72544183072845150305345590),(634,1558296054712647739),(635,297135835857889432578000748568),(636,247604632505755320172889169930),(637,27202970916779489044348943),(638,12617949363),(642,3925385788800913585832644312726985958207111174),(645,981902930294153331),(646,58830382391313),(647,183631797157935),(649,12765664862997775466522),(651,53332220182560),(652,8855491060922825105507),(654,1121523865396904051),(655,102258474074128),(658,5755929149781794578492),(661,517972787932479526),(663,15052993577442018517068),(664,1187855),(668,851276547377725456),(672,202317723664401),(673,1837530777085706321),(675,30225359365397192252907546),(677,15052993577442152284185),(678,19109721492803252088451594549830238214),(679,143617366974359995321851920390),(680,2028481147634191950828891317288966),(681,827016490278295077665666449422),(684,132500815618081),(686,788216256721453072),(688,981870490338287632),(689,102258474074127),(690,136904768397426),(694,1925234),(697,53332488618016),(698,1794162),(700,1597494),(701,16711876777),(702,68010010331576579214426246),(703,56630687907854),(707,53331481591822),(708,960678044181284150342656262176),(710,194620672491619),(711,194621209362531),(712,194621209395299),(713,136904701190259),(714,1711434386572542012),(715,1080992568462647392),(716,7785513052),(717,20106601917395091232701871271897726999),(722,30239724142617),(723,96217535881249),(725,32989308665882),(728,1080983763846643793),(731,1612345298024603689),(732,3154460710),(733,206716307021912),(734,56628540203022),(735,123155504037921),(736,916150591327488634579128811570),(739,3154378774),(740,67706487500997274375421985),(750,13282160193960348811304),(751,891425031574052344718489354278),(754,436896997509955606),(755,517946946456313882),(757,1080992019110232232),(761,106394622693016218626695200),(762,124806315090073),(763,981868291314892833),(767,119859250954267),(770,1053928084376207393),(771,100955858448327420332474385),(772,50031738748950),(775,50583642456090),(777,8855473083357954695210),(780,86446461225628507155324960),(781,136905372278899),(782,1666447868724928562),(784,1585320401255899168),(789,1117015862554853409),(790,75263639126312641648279686),(791,136903694655602),(792,134704335847539),(795,8634085150470546735193),(803,819734302857363482),(804,517946396431958042),(808,1384494),(815,30239925518358),(817,981886985562406939),(818,58830449360938),(819,12987052816778924843040),(820,1745010702),(821,136904298537113),(822,48384350666774),(823,333304857480085518),(825,436899197472956448),(827,136355885293683),(828,846825948315481241548315213846),(829,136904298914000),(830,1121523862913581171),(831,1040455773099180171),(832,9187460449436949430387),(833,63779392602162),(834,1103501769634365555),(835,1711431637256331309),(837,128102769434758),(840,481917599077490714),(847,50031738748942),(850,4280058989255642660890),(851,1666451723256750181),(853,58829979705429),(854,554663031952743786333545431062),(857,1053928080953532491),(858,381),(859,1585333595798052896),(860,62128917250080),(862,1117024664621424808),(865,14315123789751604543522),(868,15089887040847405711394),(869,3449143),(870,517946396499173398),(871,517973337956999210),(872,3547451),(873,9150593986729276547159),(876,1396163716932059174),(878,166029410197518),(879,11437499287489785290790),(882,343),(883,8855446063957603205152),(884,20106885878558996460207921833785753618),(885,95118293155988),(886,837768498482839610),(887,3383583),(891,1053928081825996833),(892,3547423),(894,11585037196439035723823),(896,1288077325875019790),(897,12323397936960361390094),(899,183624683593798),(901,3350823),(902,65289927034732198289293326),(903,4243233054552609906714),(906,1040455773166362759),(907,1288059733152104473),(908,157231907782663),(918,14020070494803673833564),(922,3547447),(928,62128916791325),(931,13872496542762679066649),(932,1116992770998689846),(933,199027308847139),(934,119304595710044),(935,102264245534735),(937,837753100084658209),(939,80273610948709),(943,93469629595694),(947,16711639221),(951,3514703),(953,3187027),(954,1080944184179867760),(961,3449175),(963,3514711),(965,8634112154473641828406),(969,11142315362309506523183),(970,3514715),(972,1121523864993988761),(973,1053922586415644778),(976,544998784414572632),(986,3449191),(987,3481959),(993,157232310435857),(995,3481963),(1000,53332421574688),(1002,183623811121199),(1004,136901748301977),(1005,8855486620552029077654),(1010,3449203),(1011,35063091916325800731099158),(1012,66528171884636),(1013,53332421509152),(1022,14497112150),(1027,916150590515426508145647042576),(1032,1657386792460812385),(1086,1117015867454570701),(1087,9150666051479267565703),(1091,837768498281513018),(1093,1819518574713471015),(1095,107212048482320),(1102,7584178256),(1104,12618090917005437362198),(1108,1558304301049856059),(1112,63778184716348),(1116,9150666051479267647654),(1121,7584178273),(1160,103371201177185291808202822),(1161,1080983769819512859),(1217,83568722632727),(1222,9150269686871960772624),(1223,1288079525166710806),(1226,1008908577555570715),(1228,3481903),(1229,1035947773545725979),(1231,284752808613717738307371589654),(1236,12080783472),(1237,1121523865262686420),(1242,1085496168560730313),(1244,1360143716006092842),(1246,126455918223462),(1252,1360145915297783822),(1257,129665780637790831972638742),(1263,3514721),(1264,3481935),(1266,93693927983656080322551830),(1267,132506252411081),(1270,707150362641645626),(1273,3416379),(1274,131956428898385),(1279,8486466127797655748697),(1283,3209985700644520198170),(1287,3547439),(1292,9150593984536427307062),(1293,3416445),(1294,3514655),(1295,1121530462063755417),(1298,297135834677144667480610062360),(1299,557138306461838821665126088838),(1302,14430003350),(1304,3383631),(1306,1504264402646474766),(1310,100065222246415),(1319,118211594469399),(1321,1008926173768187931),(1322,1035930179346415643),(1326,123159933321309),(1329,118761685803158),(1330,8486484158686758821927),(1331,114856217986605281734123580),(1336,86446092011554648097153052),(1338,3416435),(1348,11585073225236054728730),(1349,1080943082922696719),(1350,3416427),(1352,1396163716999209010),(1353,1711429987989159996),(1357,136349106503695),(1363,1585320401255989280),(1369,233649375363086),(1374,810742502202146831),(1377,15101264077),(1378,1117016417008984216),(1382,1507501),(1383,15101296841),(1385,1585329197751697440),(1386,136905573990569),(1392,66528171720760),(1397,247615514018863101733507317766),(1399,1121520016703504534),(1400,3209985700644520198158),(1403,1630365194696540234),(1404,2028466291749516060052333485178886),(1407,190222692999197),(1409,1288061931168702486),(1421,1657386792527921249),(1433,12550865053),(1443,118761685926023),(1448,1121520017039089872),(1451,1540287703315832914),(1452,1288077325875019802),(1464,202317723664481),(1470,1558296054712582203),(1476,7969844721339317035158),(1481,15101239504),(1491,1013428126947156118),(1497,123155772473377),(1500,127000640020519),(1519,14020034461607131578397),(1520,16712007861),(1523,1288079523153321998),(1527,1507389),(1530,118761684885527),(1533,190221619183645),(1534,819754099772031030),(1540,62128917282904),(1544,896308694488260742),(1545,8597155617034575487126),(1547,1666466566462398514),(1558,8560329705972183711912),(1563,12617949337),(1565,12147990681),(1573,16711647385),(1574,136904768684185),(1591,1035946125889290383),(1592,1035946125889290374),(1594,7158124910807975280774),(1597,74962256266689966742110352),(1602,11437499272096421175334),(1604,128107534688406),(1606,127008760782983),(1612,129205099249722),(1613,544998782937825309),(1620,1540279456911474743),(1622,1504264404458881038),(1630,56826413423925238221193362),(1634,8080646800015084404883),(1635,1040455773099180166),(1637,127008760971335),(1641,1116996623987441784),(1643,1504261105521393734),(1644,1504261105521393678),(1657,1013429777423040668),(1658,56826413423925238221193367),(1660,12550865077),(1666,7969961829223346929810),(1676,9150422813659485626426),(1678,118761685573767),(1685,131955691233424),(1693,7969961814928823361671),(1698,534855083523247080756565164176),(1700,1080963972637270070),(1701,837769596718465051),(1702,157233317101590),(1705,7969822201690302128264),(1706,157233317150742),(1707,157233317150746),(1737,124806650757288),(1752,103367622207080622914215958),(1760,66528171753532),(1761,183632468164622),(1769,11437499272096421175318),(1770,810742502202212376),(1771,1053941280395296874),(1782,1008926170479853643),(1785,1008905284121591904),(1787,544988887132012576),(1790,117659959230487),(1791,8486186851289478258711),(1795,1035926881885814886),(1803,183623408468015),(1804,1396163716999208998),(1809,136904701575337),(1821,1288055334098911249),(1832,123617129618052973334986786),(1839,1121530462734844057),(1843,62129588420650),(1849,1396207697397170198),(1868,1288059732145324039),(1869,29058523174),(1872,11437526291494759424041),(1874,1360145915297783846),(1876,132506252443793),(1877,767614100285683728870908674075),(1885,517976086736068650),(1886,1585329197751689248),(1893,123709756670109),(1894,1288079525166833696),(1906,9187527987483609186358),(1910,1558308699096408093),(1921,1080983767806246939),(1929,11142108172536586133518),(1930,1121528813870317752),(1931,981902378725490711),(1935,534854781291855219797137703046),(1937,119859250946183),(1941,127006680727726),(1943,8264983604474263158880),(1947,995412625906122888),(1950,1080962878159519856),(1952,1053962166686457949),(1958,837755299107913761),(1959,1288061931168702478),(1960,136904768675993),(1975,481935190055428110),(1980,1288082823701569558),(1986,981883686357368922),(1988,810740302104764449),(1995,1117012566838542363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c17b867700c9 0x142423d80cf033e 0x5ac0a580510162 0xbda028c0ed0222) (w 0x5cc03282d10cee 0x52c0cf81a90a12 0x1440f5803300f2 0x9c19d80ed032e)) (q (w 0xc34a879a80a3 0x1d5c4438027006e 0x3400b801303a2 0x15b40018dd680f3) (w 0x5c00981d10eae 0x3e140b481af001a 0x5c3ab81d100f2 0x221c4d48013001a))) (q (q (w 0x22c092805700a2 0xa5c14e8027006e 0x1a92028c291003e 0x15b432a8dd7049a) (w 0x6bc08b8465065e 0x7447c281690a76 0x346f980790eae 0xb2444389a91b26)) (q (w 0xde41bf80b9083e 0xa5c00f805106c6 0x9c01b829d0522 0x7046f940518156) (w 0xa7402bc297061e 0x21da03cc0510156 0x1bda08bc9510382 0x287c27180030ada)))) (q (q (q (w 0xcec013803705e6 0xa8408b808b00f2 0x3d34148801f0156 0x1440e0886f10b6) (w 0x22c03c833b070e 0x12742a38e9a822f 0x21b4478815906da 0x9c01b81171292)) (q (w 0xa4400f80ab00a2 0x22c03c833b19f2 0x1b0c22e812c80a3 0x92c12281fd0406) (w 0x1274507827f0502 0x5400c801a80f3 0x71c4174117801e 0x2ecc61d808a824b))) (q (q (w 0x32096c0ab00a2 0x1608a80050096 0x22c08880330035 0x12e05580511766) (w 0x2ecc1c083410b91 0x65e139800482d7 0x6961a08239028d 0x20c0c18c110151)) (q (w 0x6c06e81a5002e 0x6a403381970096 0x1445d9808b0346 0x107a033c12d0156) (w 0x1445d980670472 0x8e405c40a98156 0xe0400280a90036 0x2ac0288bb300ce))))) (q (q (q (q (w 0x51a054c08b025a 0x1402580a902d6 0x2ecc04580670702 0x19e09680ab00a2) (w 0x2ecc0b9816f0035 0x141c08a804c8153 0x6c375819a809b 0x5241f084d10906)) (q (w 0x13402580a90802 0x22c0a8855b0a0e 0x2ac02881171766 0xf8426a404d80ce) (w 0x69402940a98a0e 0x12c028808b0152 0xa642ac8df280a7 0x7c0d780648153))) (q (q (w 0x37cc797828d11e2 0x54c02688971292 0x5240508425033e 0x5ac5d98067022e) (w 0x12c02981470682 0x2ac028812d0116 0x2e460484e48173 0x5241a084d90152)) (q (w 0x22c0258053028e 0x14d409680ab00a2 0x2274092405380ce 0x165a05cc9f50d2e) (w 0x19405c87e90d2e 0x3c8c3ec84970c56 0x14d41398299033e 0x4b40028381009a)))) (q (q (q (w 0x2ac0288bb300ce 0x2a2002c08b00a6 0x4c00d404d853e 0x4b40264053801a) (w 0x1ea033c0ab00a2 0x2fc60940a98782 0x2e62848c4d068a 0x53c26a80350d15)) (q (w 0x2fc0198072817f 0xd1462680b900a6 0x3ac09681170a12 0x1445d9808b000a) (w 0x45402540738156 0x50400d404b8116 0x1445d9800501d6 0x22c025814f0156))) (q (q (w 0x2e656680528037 0x3ac096801b1a76 0x1445d9808b000a 0xd9c170401b8156) (w 0xc7415381158cc2 0x25244788079094e 0x2e208bc08f112e 0x2ecc00280eb025a)) (q (w 0x2e605580510116 0x45208bc117104d 0x207c03c846b063a 0x9fc0ea8281094e) (w 0x2740e3849d141e 0x122c3f685bb022e 0x9c01b84d90c56 0x1407180730036)))))) (q (q (q (q (q (w 0x2ac0288bb31666 0x6e05c828f003e 0x13541d889f500e1 0x7c03381450096) (w 0x6c1a08053051a 0x4b4045800501d6 0x1605580511766 0x6e4a782e511e1)) (q (w 0x12e05e80c10b01 0xfb2028c2291449 0xdfc184404b8096 0x13640a640678702) (w 0x68c0a98d4c80e3 0x7bc07a8a1d00e2 0x7c4b98d53028e 0x3b414882a10162))) (q (q (w 0xa7403f8dd70676 0x12478f407180ce 0x14d43a68297004e 0xa8407689730352) (w 0xa7400282971bae 0x375a024c07100ce 0x124039c33b052e 0xa740394049853a)) (q (w 0xbdc0e5831e80e7 0x52c6eb84d910fa 0x42c03982970802 0x5bc06d80d51282) (w 0x12407580cf033e 0x2464033829d00e2 0x2384002826d0ad2 0x7144294049804e)))) (q (q (q (w 0x12637b81250092 0x375a033c9730d72 0xe1c344857b05e6 0x21d459988f880e3) (w 0x13dc2488bfb09ea 0x16641e9840f0f2a 0x256c3e887eb03de 0x25047a081270092)) (q (w 0x195433884b50aea 0x1a0a039c345143e 0x23e4157860917ea 0x250432a802711c2) (w 0x132c5fa860e80f3 0x21d40ad853d00ff 0x1244a080790fb2 0x1cc2848345143e))) (q (q (w 0xcc43a40798d32 0x3d40888b030f36 0x1a0c23284d3168e 0x287403c88f9055e) (w 0x287c32a807303de 0x23840248509068a 0xcc3cd4073804e 0x18742698b470222)) (q (w 0x23e415784b114ea 0x952019c02711c2 0x4ec36187131d42 0x57c02e8369083a) (w 0x41c08186490bce 0xabc7bc8f4f02b2 0x1e4019887480f3 0x1244ad88a311f2))))) (q (q (q (q (w 0x1cd437c802711c2 0x1cc4bb849d0da2 0x9ac569838a8067 0xeec27784e9081e) (w 0x195c3e887eb1162 0x12434c89411e82 0x1fe43ce807312ee 0x1122019c0330916)) (q (w 0x1d8c1ff40798642 0x59425e810701b2 0x2742e3849f02c2 0x228c149801f02fe) (w 0x9c470804912b6 0x28420284d9096a 0x22e2d689190066 0x23e434c8f41085d))) (q (q (w 0x136402480670116 0xa84417408b8066 0x13640248517088a 0x1e844b940a18066) (w 0x25dc045896b0142 0xce01984d900e6 0x12421785751e81 0xcc16a40738066)) (q (w 0x3d040b4807e8117 0x22c47c85751282 0xcc024807309b2 0xa4c1c489728067) (w 0x1242e3801f1e82 0x238401989310216 0xd9c0284073804e 0x2a241de83070cce)))) (q (q (q (w 0x27cc50d86cb0f3a 0x281c37886f30dde 0x146157810b16b2 0x1cec1b5818d0375) (w 0xfe2045c32b144a 0x22e04582db05ba 0xc3411484db09be 0x1e746e983070cce)) (q (w 0x1bcc3778a1b0d96 0x1f9a050c2af0de2 0x2ae234865b09b6 0x24c408580490bc9) (w 0x2c601388e10066 0x2c404582290cbd 0xabc05581270d6a 0xcc498810b11f2))) (q (q (w 0x228c4ad802711c2 0xc1c011813a8117 0x1ea41b5873503ca 0x199c190831d0b2a) (w 0x28438086b50116 0x49c028816102ca 0x24c408588f9055e 0x12401388e10066)) (q (w 0xabc22688a312b6 0x9c470810b11f2 0x20ba028c0331262 0xb3c0da8099075a) (w 0x228c26f852f042e 0x24c4085804912b6 0x22e01388e10066 0xd341e680250925))))))) (q (q (q (q (q (q (w 0x42c4cf8ca90133 0x1e1c5038af100b6 0xabc548873313be 0x281c3998a1d0116) (w 0x256c4518a9115e2 0x23e415780ab0092 0x24c401388e10216 0x28602885490066)) (q (w 0x2384024808b16b1 0x6540198931004e 0x42c47c82af0156 0xcc498802711c2) (w 0xd32045c0510a92 0x1e0c3ce84c3085a 0x2ae02486f30dde 0x277c65480990985))) (q (q (w 0x2d640b281ef0f0e 0x42c024808b0156 0x256c45180331262 0x152401388e111f2) (w 0xf341a6408b80a2 0x15241cd852f0986 0x25dc14680708133 0x130c00f84d909c2)) (q (w 0x24c4085802b0406 0x1c601388e10066 0x2a241b583670d91 0x8a404c8071059e) (w 0x1b2c3c1879d060e 0x1bc437986ef13e6 0x28418c808b0e02 0x228c47c82af00a2)))) (q (q (q (w 0x24c4085804912b6 0x1a6401388e10066 0x684297403380e6 0x1cc019857480a3) (w 0x347401d82628067 0x26c16740098012 0x108c265823d0077 0x474644807b080a)) (q (w 0x228c682847d1356 0x1a6447c891912b6 0x1c642988e101f6 0x1cd404380f9060d) (w 0x44039c49d0846 0x13ac02480fb00e2 0x15d447c82af09e2 0x1a64004802711c2))) (q (q (w 0x18dc42984f312ee 0x19c26c85690066 0x1243e840098526 0x1142008c0091282) (w 0x110c2a5857301ee 0x2504024895b1146 0x214c149897309e2 0x2600480110066)) (q (w 0x9c47080490b49 0x2400f803310a6 0x460b184ca8013 0xce03080630cc9) (w 0x18608284bb057d 0x1182033c259003d 0x7a038c4e701fa 0xff44bb408b90fe))))) (q (q (q (q (w 0x10341c64099928e 0x1e1c1e6802500b6 0x19b42658423085e 0x24ec356893903de) (w 0x253a050c1cb1126 0x18c2bf40098012 0x2d5c0f18097036e 0x1e0c4f08707087e)) (q (w 0x10bc28b81090df2 0xb424e84a7098e 0x4ec38440ab876e 0x7ec33f40b1841a) (w 0x265449c407380e6 0x25c0b286688173 0xc84106870504ee 0x1cd41578dd3060e))) (q (q (w 0x1f0c40f40bd893a 0x23841fe88d68183 0x235c7768860819f 0x153428940d58102) (w 0x287415d885b0bfe 0x1e542378bfb0f0e 0x20443040db83de 0x3ae50c832c81c7)) (q (w 0x14a076c095198d 0x346634053802e 0x3e65ac835881ef 0x1eba07ec5ff1a99) (w 0x150a082c5910342 0x39447b41118342 0x16ec4b340e5927e 0x45e0b38af8822b)))) (q (q (q (w 0x14b208ec0031281 0x166a092c5730856 0x23cc47f88cf0d6e 0x4b60f789df0c42) (w 0x28740db853b0249 0x1364303412583de 0x4b609688f08283 0x199c24d86e90991)) (q (w 0x2a9c47988ff11f2 0x5a40b186210a76 0xed439241458172 0xb5c0618147856e) (w 0x7bc3ca81248293 0xc64224412582d2 0x4ec1dc84be829b 0xa242c687ad0176))) (q (q (w 0xff413a827d0576 0x1be43c387950cae 0x221447f849d03de 0xfa205dc46f11e6) (w 0x1c4a0a7c43b0a92 0x5020a8c2550276 0x7bc28b86f90ede 0xac427d4141893a)) (q (w 0x506222814082bf 0x5ae2cf85a11635 0x1adc11e84e90625 0x8b40c7414f829e) (w 0x1c2c7288449190a 0x195c34384cf029e 0x133c00f416f855e 0x108c01d84ca82e7)))))) (q (q (q (q (q (w 0x41c08181a08077 0x22140af41838076 0x1b3422684230996 0xb0c49c415f830a) (w 0x63604b81b6830b 0x63e12486110bf5 0x8c20cac0311ba5 0x10c456941978a06)) (q (w 0x136403f419b8886 0x12120cfc53b0fa2 0xedc15d88a10212 0x1e1c3b78a1d0696) (w 0x251a084c1ef0f2a 0x13120d1c9711142 0x6961db857f0a4e 0x6e20d4c09b1d31))) (q (q (w 0x28c43d486f90e06 0x5a40cf41ab8f3a 0x6d60cf8230835f 0x2aa0ddc5350a65) (w 0x18b415140ab8a5e 0x7360078019145a 0x7540ec8e671145 0x654239811283a3)) (q (w 0x129c36585030236 0x12c25085668227 0x3d426985811586 0x12a0f1c4b50ffa) (w 0x1ff40f181351586 0xdbc08d404b896a 0x12c26c85030226 0x101a089c1ef143a)))) (q (q (q (w 0xf1c23141e78522 0x79c47588ef103e 0x355409a801f0f86 0x287408982310216) (w 0x4c4430411383de 0x239c05a88d7119e 0x9c24587f90226 0x101c483806c8227)) (q (w 0x4d400f848108e6 0x46c018871701ae 0x7bc50e85810a06 0x207a032c11300ca) (w 0x1f0c00f8291080e 0x42c0f78a1d1aaa 0x2182032c0650462 0x204470813180ee))) (q (q (w 0x1940fcc8d70cc6 0x19601381130ada 0x2e9c2c083c1050d 0x12d43fe80f50062) (w 0x8a40e980b08227 0xc1c04b81610163 0x171c21184cb1ba6 0x1b2c15785ad0226)) (q (w 0x7bc50e81a9094e 0x7c148898c842b 0xc40ca85a501ae 0x19410a85030236) (w 0x129c36581ef143a 0x171c2b1842281af 0x35c03281130237 0x140c018811a832b))))) (q (q (q (q (w 0x83206bc0d7032a 0x8a413b87050b8e 0x58436f81d30046 0x108c26586cb00b6) (w 0x42c157844d094e 0x210468c8100832b 0x108c048881f08aa 0x65447f88eb0216)) (q (w 0x1942d680d70462 0x160422c828681af 0x28747a78a3d032b 0x234c46781ef10c2) (w 0x35c095c0b50256 0x1942ba8065004e 0x21840ac817e80cb 0x12a06bc8cf0102))) (q (q (w 0x23ac18a404b8a02 0x7c3e181e7103e 0x8c408581351aaa 0x1940f78a1d0096) (w 0x1e54368820a8097 0x122c0f7849d0ff2 0x9c05a886111ae 0x4d6013804b119e)) (q (w 0x4d42b6804b03f1 0x4d62ba804b804e 0x140408982150235 0x19609a804b00ca) (w 0x1b2c15780730dbd 0xcdc118810b094e 0x44e3e1848080e7 0x171c00f869500e6)))) (q (q (q (w 0x287403282310216 0x4ac09a804b03de 0x12e013804b026a 0x1964c782911049) (w 0x18bc7118297110d 0x1be46aa83ac80e7 0x1cc26c8aa70f52 0x23bc29d82df103e)) (q (w 0x207a095c04b11e2 0x2104286850900e6 0x4ac2b680fb0012 0x1ce02588f111de) (w 0x35540538065003d 0x29e0f78a1d080e 0x2947c283451599 0x388c26984651152))) (q (q (w 0x7bc3ca80270c5e 0x1f44425412b81ea 0x4d626c8509014a 0x15b407d80090256) (w 0x12c0138073014e 0x44310805080e7 0x221447784530352 0x16c3ce8a1d11e6)) (q (w 0x122c0f780a70172 0x8c408584230996 0x53a028c04b00e6 0x224c245803b0f3a) (w 0x251c49c86091276 0x16e028804b0c12 0x122c265879d0289 0x12c02d88ef0ada)))))))) (q (q (q (q (q (q (q (w 0x11c400f405b80a2 0x632095c61900e7 0x24ec0a78183059e 0x1e7409289471126) (w 0x5160f78a1d0916 0x2874083856d0256 0x16c028804b03de 0x221409688ee8257)) (q (w 0x12c013805b0256 0x494467405180a2 0x14402dc8d911ae 0x212a028c04b004e) (w 0x1a241a280a5035e 0x134c232863f0caa 0x129c3f28027026a 0x49615780fb01ea))) (q (q (w 0x12c053810b0462 0x1f0c28f40a780a2 0x34c340412b8b8e 0x13641a284d30296) (w 0x3ec24f82311082 0x23bc08d80f50216 0x29c479888511e2 0x2f2053c0510096)) (q (w 0x3e5c0b088930046 0x132c3048d55060e 0x1b2c0f78a1d0846 0x11c2069c2af094e) (w 0x7c12a81450be2 0x99c0f78a1d1d9a 0x17406c87110bce 0x75408181070d3e)))) (q (q (q (w 0x24e209ac1690c92 0x34c0838135028a 0x29c028804b0b5a 0x96c228858880a3) (w 0x6a4111812d0022 0x23c447786b70c42 0x144479888511fe 0x7bc3ce8a1d014e)) (q (w 0x4602580270916 0xb62028c02700b5 0x44028405b804e 0x5cc4a740118096) (w 0x252444b869508e2 0x4402588f1055e 0x2a6c414816e80a3 0x364388829104aa))) (q (q (w 0x6dc0ea826700ba 0x41c08186490bce 0x122c3fc87ed0f3a 0x129c36581ef143a) (w 0x196c10b40a7803e 0x10d422e85a3087e 0x11941d8818b0c7e 0x7bc3b784d309aa)) (q (w 0x229a069c4a70fca 0xb3c1cd40d98526 0x10bc08a843f01b2 0x34c26c86b90a2e) (w 0x7c05381b10b0e 0xabc08380f50b5a 0x29e24587ed0282 0x1d9425e89c907fd))))) (q (q (q (q (w 0x5fc2c382cf02ca 0x29c069c09d0dba 0x14842d6849d141e 0x29e08381030216) (w 0x6dc28282930579 0x23cc0a781a1012e 0xaf206cc6b7110a 0x221447985050542)) (q (w 0x7c04e817f0d6e 0x28743b7881f01b2 0x122c0f781410f3a 0x29c47f81070206) (w 0x44028810b0462 0x135423e80a880a3 0x2f404640a789a6 0x58400f830703a6))) (q (q (w 0x171c36580910136 0xabc25384230996 0x146028811b0b5a 0x144046c5750021) (w 0x287c60b84d280a3 0x212c15783450a12 0x157440940a991e2 0x20da06cc291017b)) (q (w 0x166426883900b2 0x287c26982f50295 0x36402c83450a12 0x164069801e80b3) (w 0x283c29085ad055e 0x7bc50e81a9093a 0x143a02cc2310282 0x3c5426a801f057a)))) (q (q (q (w 0x207c1a285090522 0x2a40a080591082 0x42c08180fb0462 0x1dbc008804b01ea) (w 0x14425387e503de 0x584058830680a3 0x120402cc2af1ba6 0x171c3e18097003e)) (q (w 0x6a402884230996 0x1b2c0f78a1d0b5a 0x1f52028c08d094e 0xec4148801f0556) (w 0xbac0a084d5103a 0x3d401381ef0ede 0x199c3118252811b 0x23411880eb1432))) (q (q (w 0x1e7435b87ed0b5a 0x239c02588d90916 0x53a046c051004e 0x122c3ce808d0076) (w 0x236c02588d911ce 0x9c0288881119e 0xa4405b881c8077 0x173c77288110fa6)) (q (w 0x9c34a88e11356 0xbbc470408d8b5a 0x28c43e986951356 0xec4046801f0faa) (w 0x16b405384d50752 0x23602d802711a6 0x12ec03087070479 0x145c3b784db09be)))))) (q (q (q (q (q (w 0x23411881ef0ae6 0x220446d801101ea 0x236401d805b05d6 0xee02880270096) (w 0x86c2e383ad1039 0x15d401380510076 0xc443a340118022 0x251c42486570646)) (q (w 0xe4c077403b814a 0xc2025c399073a 0x6a028c1e30a06 0x14a00dc9c90092) (w 0xa3c148828d0426 0x27242c683728093 0x283c25387e504fe 0xb7431e4053893a))) (q (q (w 0x1ebc4e480530b1a 0x1b7c10181fd059e 0x1b2c3f28a0f047e 0x127422681ad02c2) (w 0x16b41578325094e 0x9b401380370216 0x124a029c011000a 0xecc1dc8ca90812)) (q (w 0x7bc3c3846d1812 0x1954341405b80c6 0xd1426086890562 0x136407384b70772) (w 0x32b4031805b0faa 0x1d4c19281ef0ede 0x27447884430382 0x14c479888511f6)))) (q (q (q (w 0x9b401380370216 0x42030c011000a 0x136c021408d8092 0x23c415e81cb02c6) (w 0xc944798885013a 0xdc085805300c2 0x44002826d004e 0x10c046801e8087)) (q (w 0x136408088408087 0x14136819508aa 0x1864758027006e 0xa042a08bb91469) (w 0x10c030808d903e 0x1f4c029809d11f6 0x283c0f7876f0916 0x23ba030c011093a))) (q (q (w 0x9b42d680610176 0x23fc47d8011000a 0x1444143406180a6 0x23ea052c19507d6) (w 0x2942ff408d811a 0x1dbc507808d062a 0x122c0f7849d0fa6 0x23ac04e8061064a)) (q (w 0x9c01b810b00a6 0x10c008800504da 0x13646e1858480a7 0x1b7c02c802b0cda) (w 0x1dbc36581ad02ca 0x42c0f784a70456 0x9c01b800504da 0x160c567845e8057))))) (q (q (q (q (w 0x442d6802a80c3 0x1bb2015c0530086 0x2104431828f1876 0x1204021c1c3037e) (w 0x14c00f802b011b 0x1ebc117402b8022 0x58416782450276 0x179c37e835506a6)) (q (w 0x1b4425387e5055e 0x14e10181d3093a 0x14c11081ad1e25 0x1b7c024801f00a7) (w 0x127422686cb141e 0x14136810b094e 0x440138037055e 0xa8440f40a58b5a))) (q (q (w 0x29447880a7838e 0x14a052c0110056 0x42c226849d141e 0x129c36586df055e) (w 0x9c01b800504da 0x442d684a900a7 0x116c76540a98056 0x70c0de881f10c6)) (q (w 0x2c647584271082 0x160419483b901b5 0x7dc26c83cf13ce 0xdc08585ad0396) (w 0x11bc47988eb004e 0xac05280b111de 0x44002826d0152 0x8fc49d811c8057)))) (q (q (q (w 0x42c0d681691226 0x9c01b800504da 0x5a412b80b8814b 0x3642d380388153) (w 0x4423881c5038e 0x2de01585748073 0x287405b80a51a99 0x9c01b810b03de)) (q (w 0x7c008800504da 0x283c0d6801a814b 0x7bc50e8d4d093a 0x9b401380370216) (w 0x15b400f8011000a 0x15b401c401b8056 0x221a00dc02b0036 0x207c14b8c3b053a))) (q (q (w 0x23c47a68753038e 0x16a00dc0110036 0x58c65682c709b6 0x42c0f786690ede) (w 0x14e40e18dd48073 0x3b202dc28d06fe 0xa3461d85f50322 0x9421440b7851e)) (q (w 0xc8426c846d022a 0x7ec10e8305144e 0x90c12882490516 0xd8c17883570b56) (w 0xcec61b86051536 0xa3419882910002 0x2dc2ff8669010e 0xac2ba810b051e))))))) (q (q (q (q (q (q (w 0x129c365848b0fda 0x14136849d0da2 0x6c0138011006e 0xa2c17680688003) (w 0x21c0fd833104c6 0x5a418c86691c32 0xa4402d85f7070e 0x15d4085828d051e)) (q (w 0x9b425386cb0056 0x9c0088037000a 0x94148848e804b 0x15b400880a50002) (w 0xccc07e40018056 0x7c0f78a1d0216 0x3cac2ba803704da 0xac00d8001004e))) (q (q (w 0x17da012c011000a 0xca4754809d009e 0x26d4002826d0216 0x28742ba802501fa) (w 0x42c00f8f2b03de 0x44002826d006e 0x6c01380010056 0xac2b680010526)) (q (w 0x13642338ca88003 0x10f470b858509ba 0x33641fb81670872 0x35342ba88ef0576) (w 0xac085801f013a 0x447c888511e6 0x1e543c3876f143a 0x14136801b03de)))) (q (q (q (w 0x2340138011006e 0x15b400088fb0022 0x26d403d40258056 0x17fc21c81431726) (w 0x23ac04e8d4d19b2 0x1dbc25488f911de 0x2c42b681ef143a 0xac00d8001004a)) (q (w 0x1413680370216 0x238a000c0270022 0x463c588e1015e 0x74c1028957099d) (w 0x6e157870f1d56 0x129c365824d0022 0x1b7a008c49d141e 0x9b401b8053040a))) (q (q (w 0x42012c027000a 0x460048001004e 0x15d2015c9570005 0x25b2027c01f0022) (w 0x1bc11f802b8056 0x1e4c0154053849a 0x14c0d6869103ae 0x9c01b849d141e)) (q (w 0x1a440a484b88057 0x235c44081930c12 0x4400480270cc6 0xa008c04f003e) (w 0x5a448988931276 0x14e12685b88007 0x14a02dc19f1285 0xc265869105fe))))) (q (q (q (q (w 0x13c00f80090022 0xdc085802a8007 0x7c001800504da 0xe0048001004e) (w 0x190454984650375 0x2bdc1a8834f07e2 0x54c46f878b1d76 0x1fe447180090aea)) (q (w 0x2a3425387e50916 0x4601380010962 0xc015c2911479 0x287400881b7004e) (w 0x1fc118401183de 0xdc4339853b09b2 0x235c331800308e2 0x26f2008c0270022))) (q (q (w 0x2fc3cc404f9876 0x14e1a282910a12 0x452a804f10a1 0x18f424a847680d3) (w 0x1a42c5807b8c82 0x41c07d82cf0ef6 0x5a425387e50216 0x1a60e882af02c2)) (q (w 0x222c30682490d9d 0x4ec02c858b0c7a 0x108c6e983070046 0x1b2c13c81d100d2) (w 0x5840b284a70fca 0xe440034059855e 0x195424a84770eee 0x63c320863d0412)))) (q (q (q (w 0x25b445385c10b16 0x1ed436582af00b2 0x12c454684a70fca 0x5840b281690002) (w 0x4400180090aea 0x1a61cd8ad280b3 0x1fe49d848b0f3a 0x41c211808900c9)) (q (w 0x182c091807f059e 0x1644cd89131126 0xc238800902d2 0x7bc50e848b0fa6) (w 0x3d4202cc0010022 0x1e203fc9710fb6 0xa3c03f86570bb6 0x255c42883670d86))) (q (q (w 0x1ec2c5896d0462 0x94412d80070eee 0xabc324826703aa 0x1fb429085750bce) (w 0x1e25387e50916 0x1a203cc19f127d 0x1742fe40698342 0x48c49d806900be)) (q (w 0x1f4c3ce860b033e 0x6dc2588a8d0916 0x240e881ef143a 0x132c083810308e2) (w 0x3ec003807900b6 0x8c407a8103020e 0x2402c8b590996 0x7bc50e800308e2)))))) (q (q (q (q (q (w 0x8aa003c0010022 0x12400340118216 0x1a544cd40038006 0xa003c0030002) (w 0x174c21040598d2a 0x194011844f00d2 0x1e740928423060e 0x7bc50e848b0fa6)) (q (w 0x16e15784a70d96 0xec61d828f1f09 0x24ec449802700b6 0x1c0b08165051a) (w 0x5a402c85ff1226 0x137c0118068800f 0x3c5c05087010dbe 0x224c49d80070462))) (q (q (w 0x5940b480591226 0x2874245879d02c2 0x9c25386cb03de 0x8e34a8662800f) (w 0x15b40018027000e 0x1a5405c40078006 0x1e00180070077 0x75402e826702a1)) (q (w 0x842f386490206 0x23640da88d680b7 0x7bc50e81b700b6 0x9c2f882790996) (w 0x220446c88d7090e 0x8402d88df11b6 0x7bc2658a1d036e 0xc2f88001004e)))) (q (q (q (w 0x15b402c800704f2 0x6c42de40078006 0x266c53283070043 0x1b2c00f802702d2) (w 0x16e1578001094e 0x1c00f805902fe 0x17e1a889b880bb 0x19600080211335)) (q (w 0x2994032805f060d 0x1b2c01381691336 0x424e8a0f094e 0x1960ec810480bf) (w 0x1742ba805f02fd 0x5fa02ec007003e 0x9c011c01f0046 0x1a62ba866280bf))) (q (q (w 0x174001800700bd 0x1760a98010800f 0x17e00f82ad0049 0x1e610289e500dd) (w 0x2a203fc10b0649 0x9400f80110522 0x1b2c02c803704da 0x9c0038005094e)) (q (w 0xa4c001c0030ada 0x1660138068800f 0x129c365824d0035 0x6e000849d141e) (w 0x6c42ba806f127d 0x6c0b485c700d3 0x7c0bf8001049a 0x236752801e8113))))) (q (q (q (q (w 0xc4c05585510219 0x5940b082cf0b8e 0x122c3ce888111b6 0x93446f86cf0816) (w 0x81c0bf8001004e 0x12743328a0f011a 0x237c00f824d0f16 0x23601380010112)) (q (w 0x166046808900b1 0x30c16b8147036d 0x1a4425c84cb143a 0x2204046805903de) (w 0x24003801f0112 0x16f42c64059804e 0xb3c3d7877b00f6 0xabc08381b10dba))) (q (q (w 0x129c3f2816102d2 0x1044085849d141e 0x7c0bf801f0be2 0x177a03dc059000e) (w 0xc042db81e5063a 0x1ef425386cb0f6a 0x4ec0328351048a 0x24fc49d8069083a)) (q (w 0x5942ba8a651126 0x4a4083810302d2 0x17c43118001004e 0x1c03d8411003e) (w 0x1c011800300b2 0x7a011c059004e 0x236400484710036 0x6e011803b004e)))) (q (q (q (w 0x287471d82a1104d 0x6c003801f03de 0x2e200dc0230006 0x6e011801b0aea) (w 0x1e00d80070251 0x1c00dc29300bd 0x6b413f40238006 0x353424e8a0f049a)) (q (w 0xa4c00f81ef143a 0x9b408580030012 0x1c0138037000a 0x9b2001c0230ada) (w 0x1e01b800500fe 0x8e001818111e1 0x16f201dc2270901 0x447b8059813a))) (q (q (w 0x12a40138003119e 0x27425440238046 0x23dc0108d5680bf 0x233c00081ef143a) (w 0xe8a032c003004e 0x66c24c80630342 0x1b9c5698cad0b0e 0x23dc44288f30362)) (q (w 0x23ec01185f111e2 0x1dbc50e848b0f3a 0x40c083800103de 0xec0138003119e) (w 0xee032801f0006 0x25c0db80631959 0x1b9c0cd8c9880c7 0x2214479803b0996))))))))) (q (q (q (q (q (q (q (q (w 0x1e7447d802311e2 0x7bc3b78a1d0916 0x14c408c40238006 0x1413681c7103e) (w 0x23ec0f7876f0046 0xc478800111ee 0x5fa01dc2930047 0xec032c01f0042)) (q (w 0xc467800111ee 0xec2524069804e 0x8c05380690846 0x2e22001c00311e2) (w 0xa344438c370676 0x8c428180f5051e 0x9c46780310216 0x447b80650006))) (q (q (w 0x28740958027119e 0x1c415c402383de 0x244c4cd8f971092 0x3ca01dc4cb0c12) (w 0x117c1f383db198a 0x31c2c28ac31a56 0xc411884550a06 0x19607a80030216)) (q (w 0xc08580510461 0x82c43040698d2a 0x1a5403480b511ae 0x12743fc87950da2) (w 0xc013848b03de 0xd4a034c56d0046 0x7ec145824317de 0xabc6e983070632)))) (q (q (q (w 0x127436884a70d96 0x16a038c423010e 0x9c265866303ce 0x16e01180690d2a) (w 0x224c03680930461 0x101c2ff899b120e 0xc00084cb0c12 0x8c034869500b6)) (q (w 0x13640ca881e8047 0x23dc47d802d019a 0xdc136810b0006 0x9c00281ef0ede) (w 0x2284477405b8002 0x5a42a9406991ee 0x7c0088291035a 0x1cd434a8069004a))) (q (q (w 0x7bc24e876f0f0e 0x14136810b0002 0x1ee0138023006e 0x1a5400d86e500d1) (w 0x9b4085800100f6 0x9c0118037000a 0x10c40f40238ada 0x119c4148aea8087)) (q (w 0x1c643078b7d0122 0x12341e585350cd2 0x31ec03081690576 0x9b40858ac50bee) (w 0x1e543c38a1d000a 0x1a625387b503de 0x118c26c802d01c9 0xb60f78a1d0216))))) (q (q (q (q (w 0x11e47b8047103d 0x287446780650225 0x15d203dc02703de 0x204038c06500e2) (w 0x1fe03d80270006 0x3d3a038c07100f5 0x1fc03888610056 0x9c0f78a1d00f6)) (q (w 0x14cc02e85748057 0x11941488061082e 0x16042c184d91952 0x4fa02ec1ef0f0e) (w 0x2b414881f10872 0x16c02e85550aae 0xac002826d006e 0xae01180270006))) (q (q (w 0xac00f80650b8d 0x7c013800301ae 0x942ba405d8056 0xac00f805d00b6) (w 0x2632012c49d0e6a 0x2c2015c15f0436 0x3aa42ba802b0036 0x2042ab830b0062)) (q (w 0x9421380270a42 0x352c0db401b8006 0x7c2e3809d0062 0x287401284270526) (w 0x6c001802703de 0x94213801b02ea 0xae447f401b8006 0x9647b88fb1082)))) (q (q (q (w 0xae018810b032d 0x37f426c803b0049 0x7a418a84630462 0x9c040801b00da) (w 0x8c2012c0010006 0x204018810b018e 0x30201dc003004e 0x6c012803b080e)) (q (w 0xeb2012c1ef143a 0x9b4000801b005a 0x9c0408025000a 0x11c00f402d8006) (w 0x9b400088fb0086 0x2af401f403b800a 0x2f40278c3b1e7a 0xfe093828d051e))) (q (q (w 0x1ac04e80791335 0x10e24e8735003e 0x11e2bd862f1579 0xa3c0ce85eb0ac9) (w 0x4404380470a22 0x17dc03481690cd2 0xec021828d007e 0x14136810b005a)) (q (w 0xc0138081004a 0x8c2008c0010036 0x132c018810b005e 0x6c00885ff0006) (w 0x238409888d6804b 0x17fc0118027004a 0x83a012c01b0022 0x17fc00184cb0056)))))) (q (q (q (q (q (w 0x6cc012801b0022 0x6c0118027004a 0x42c07040258022 0xdc00285ff04da) (w 0x9400d8011004e 0x18140488560805b 0xdc0858669005a 0x17fc012800504da)) (q (w 0x6c01380230022 0x108c203874e8023 0x6b40d2899a8047 0x19a2012c00504da) (w 0x17dc012802d80be 0xa840f787870046 0x404083330062 0x4400d8003004e))) (q (q (w 0x8e15080108003 0x3cdc09b803509a1 0x16044f38cf30942 0x3d401580310462) (w 0x17fc01384cb0c8e 0xc00d80110002 0x72446b40258046 0x9c0118025119e)) (q (w 0x42c01640238036 0x8c002826d006e 0x42ff8011004e 0x155c29940018036) (w 0x5a40ac890710ce 0x461ca839702a6 0x3d40158a630461 0x7bc50e84cb16b2)))) (q (q (q (w 0x208200dc8eb0022 0x3534048801f0522 0x14136810b0cd2 0x7bc50e80110036) (w 0xc00088eb11a6 0x2f8420d4001804e 0xe14f85e10532 0x3fa008c7eb11ad)) (q (w 0x97400f401b83c2 0x9610e801e8047 0x30b2015c285003d 0x31d400f402d84f2) (w 0xd60c8801e805f 0x7a01dc199003d 0xa5400f403f833a 0x11e13c83348087))) (q (q (w 0x8ca027c715003d 0x43c00f405b84f2 0x17e074801e80bb 0x7a030c1dd003d) (w 0x12400f405380a6 0x126002826c803f 0x18f2032cd9301ed 0xc5a034c5a30b3a)) (q (w 0x19ec2c0806b8566 0x14644b6406d8a02 0x68c4ff807480e3 0x20ba03cc679076e) (w 0xedc4ff407b8f86 0x214203ac67900ea 0x7ba03fc8491142 0xd24000408993a6))))) (q (q (q (q (w 0x24e34c8000811b 0x2050c2c10001 0xdec00040a586ea 0x2a634b8000814f) (w 0x2011c0230001 0x5dc00040ab82f2 0x2be0b88000815b 0x2058c35f0001)) (q (w 0x5b400040b586f2 0x2e61b08000816f 0x205dc2d50001 0x19c00040bd86ba) (w 0x2fe1bb800080cf 0x2060c35b0001 0x2344f640c786fa 0x34e2258000819b))) (q (q (w 0x206bccf50001 0xec00040d9997a 0x36e3ec80008077 0x1302070c1550001) (w 0x334c00040e5811a 0x16e02d800081cf 0x2074c08d0a9d 0x17c00040eb8ece)) (q (w 0x6030800080bf 0x1902030c08d04d1 0x40c06180c50f16 0x1e2c3a4863a811b) (w 0x31675d88de8187 0x47a008cd490021 0x250a076c2430046 0x1ca077c96d039e)))) (q (q (q (w 0x1d2c21840f38152 0x1be422186b915a6 0x1dbc245879d093a 0x5ac26387c703de) (w 0x250207bc48b0fa6 0x3da07ec9431186 0x6a403040ff8152 0x59c07f807112e6)) (q (w 0x1be4054819f02c6 0x1c626387c7093a 0x11bc380842b0a51 0x1fac29d807102ae) (w 0x4437c879501fa 0x2ec054849d03de 0x12a4079801f0126 0x2bc05b81ea8023))) (q (q (w 0x460138010803f 0x1c649f8ebb1281 0xd4079c0a5186d 0x1f0c23f882c806b) (w 0x7bc50e805100f6 0x13b207ec4c70f8e 0xeb407e80ff8102 0x90c000801d00e2)) (q (w 0x40604980110152 0x100c0d18db100fd 0x30c137810b016a 0x55c07c846f02b6) (w 0x1e543c38a1d0202 0x1c425387e503de 0x2a41218001003a 0x1fe25480930022))))))) (q (q (q (q (q (q (w 0x3ba038c0711285 0x3fc018807b01fa 0x7bc50e83ad006a 0x90c03884c70f8e) (w 0x4244b5407b8152 0x55c35383fd12ee 0x1d2c25387e500f6 0x131c3e3824300e2)) (q (w 0x24c03f84a90152 0x8943af40718022 0x3cc6fe407b8ca2 0xcfc04f8c6f0026) (w 0xec1fa8651075a 0x1ec04381b901ea 0x1d201dc1ef143a 0xd406981571bfa))) (q (q (w 0x2c3af803d0082 0x6e401a8dfc807b 0xec01e8087046a 0x1e1c50e807100be) (w 0x12a4049801103de 0x3c5c0ad80e2807b 0x55c21181b70e02 0x2182020c1ef143a)) (q (w 0x235c04088e115fe 0xf601e80ba80bf 0x1c647080c511c5 0x1d64178ebb1059) (w 0x239a03dc0dd0d09 0x1440ab407f8636 0x4407c805f0996 0x1e5450e803d02a6)))) (q (q (q (w 0x2ec04980a903de 0x132c22a8dfc807b 0x17a062c1570c8e 0x7bc3ca8a1d16b2) (w 0x6b425540d382ae 0x10e40f984b300aa 0x13642c085850a6a 0x12a408580930112)) (q (w 0x1401b80490022 0x1edc0f7876f007a 0xf605d80a9098e 0x90201ac035091d) (w 0xf403380eb0ca2 0x3405f80d880ab 0x3ac328803b0016 0xf404980550952))) (q (q (w 0x312006c0bb0022 0xf40a9801100da 0xc201dc4a9001a 0x132c06980f500a6) (w 0x440f7879500be 0x3401d80a902a6 0x4e2006c0bb007a 0x142c1e480f10946)) (q (w 0xf7c23a40318a02 0x4cc5a883a50a3a 0x1612018c5010062 0xf4254858100d6) (w 0x37f4044403b8022 0xec04984d90a2a 0x140248011007a 0x144a006c0bb001a))))) (q (q (q (q (w 0x208a008c4ab0d66 0x111c108403b900e 0x9c006403d8122 0x11bc08581f6801b) (w 0x55c48886d31432 0x22e2029c1ef0f0e 0x3405e83870056 0x15605d80a9066e)) (q (w 0x19e05280bf0129 0x1ae06380a70129 0x38402e806708f1 0x15600680550172) (w 0x5a036c4fd0599 0x30403680a107ea 0x12a405d865100aa 0x21840ad807680ab))) (q (q (w 0x152036c8e111ae 0x13646a240778162 0x27d42f985170676 0xfc51e805100e6) (w 0x3d40f789df075a 0x2bc00d403f810e 0xfa00dc00d016e 0x55c043875f00ba)) (q (w 0x3426580f9036e 0xcdc03b805502a6 0x7bc3ca8a1d0126 0x27c017403f8152) (w 0xfe254803e805f 0x6e006808b0035 0x2b405583ad005d 0x441d6882480ef)))) (q (q (q (w 0x1e540248153037e 0xeb401a401183de 0x6c137801100ee 0x154054803f066e) (w 0x2bc1f180cc8023 0x4200dc153016e 0x4601380bb0952 0x250c66b83ad13e9)) (q (w 0x1dbc3e98b7112e6 0x8c0f7848b01da 0x108421c867a806b 0xd400e848b0fa6) (w 0x173c1d88cc70126 0x401585c50b9a 0x340088023066e 0x250c30583d48003))) (q (q (w 0x42c0fb846f1282 0xec424587d3019e 0x173404981570b9e 0x34012804f0b8a) (w 0x60008023066e 0x1ca00ec0b501b1 0x8e0d38535085e 0x4f428084d90106)) (q (w 0xae063801109a6 0x1cd401ac6d9019d 0x55c66381fb093a 0xa9406f80d10056) (w 0x5c06380b901ae 0x2a419b805d003a 0x760498001001a 0xeb405f8013005d)))))) (q (q (q (q (q (w 0x4c13880168027 0x5e52981848027 0x37c26984d9061a 0x297400980b901ae) (w 0x3419b805d003a 0x2a40f789df0002 0x174009401d8126 0x2bba015c00d066e)) (q (w 0xac05c80d701be 0x2a40008011003a 0x17400980b8803b 0x400680a9066e) (w 0xae15280348027 0x55c66381fb0026 0xcdc24e801d0e6a 0x4e049800d0152))) (q (q (w 0x4f4280807d0045 0x136405c81df0152 0xd200ec0110d12 0x740ab8cc703f6) (w 0xba4171849d0e6a 0x2e415280a105ce 0x384049800d014e 0x7600080130152)) (q (w 0x5e52e842f002d 0x397c6638dfd1ce5 0x1a2426c80170a02 0x2e415282e905c6) (w 0x1b424e8735014a 0x4c00e80a901c2 0x400680110126 0xfdc665866e8027)))) (q (q (q (w 0x3340ed879b070a 0x54c00680b7015e 0x5c1fa817c802f 0x34054833700ba) (w 0x16c200bc0130126 0x29740c28573033e 0xce403d81ec803b 0x3d407d801d15de)) (q (w 0x2d640ab81530996 0x54c03681ef143a 0x24c00b801f0152 0x3232009c0110026) (w 0x5e012875f01c2 0x7ec035802b0171 0x76024849d0e6a 0xa5c0338c4b091d))) (q (q (w 0x331c04a801d003f 0x2a419b805d0126 0x400b8013000a 0x7a00ec00d0022) (w 0x7bc04a87950036 0x2a419b805d198e 0x4c0248005003a 0x340088001002e)) (q (w 0x12a405d801101d6 0x24c15a4001804e 0x274037896b0c16 0x405480710c26) (w 0x23c03a400d8486 0x299c00440119516 0xe8429289408027 0x25c40978834802f))))) (q (q (q (q (w 0x7614e80e68037 0x7400b8c9b1285 0x24c1b180b504de 0xa7414b8120803b) (w 0x7600e801f8172 0x20c200bc0170035 0x2a2c4a1801b97ce 0x2d403f826f002e)) (q (w 0x5e0f78a1d06c6 0x31c42e0803d0075 0x35c15280df0016 0x24c00b80b901b2) (w 0x2a425387e5003a 0x42005c00d0002 0x354020830704f6 0xc3a008cdfd02ae))) (q (q (w 0x5e6eb8f8517be 0x2fc05a8363053a 0x37fc226401d9352 0x8e25386cb0602) (w 0x122c3fc801d003d 0xc9a00ec0930152 0x7e3188ad50a02 0x2092012c0310145)) (q (w 0x151449f88d7025e 0x37f4538820107ca 0x123c00f802515de 0x1fe400b80130cd6) (w 0x2d405f83630916 0x21da00bc1ef143a 0x5c54589430036 0x5e0f78a1d016a)))) (q (q (q (w 0x6e1a1823b0cf9 0x207447083a711c5 0xdc04088d711b2 0x36c1ee83190046) (w 0xe1c18c8022803f 0x7bc4ef8a5d07de 0x2bbc0084023891e 0x1b2c3ca848f0046)) (q (w 0x7c62581ef094e 0x35c15280df0036 0x24c00e80170172 0x4006800b0152) (w 0x108c01081b68017 0xc02006c1ef143a 0x32008c2a9063a 0x5e000800d813a))) (q (q (w 0x11da00dc0590001 0x1ef43e087730596 0x1a0c24883d70bba 0xbf417f8ae10892) (w 0x195c24587ed03fa 0x7e140801d820e 0x108c38081b7011a 0x131c4cc81ef143a)) (q (w 0x27444f84a70fca 0x188c000801b12e2 0xf6420984928037 0x32c07482d71b82) (w 0x81c014852a8043 0x108c0db80330042 0x18f43fc81ef143a 0x1edc1c184a70fca)))))))) (q (q (q (q (q (w 0x27424587ed098e 0x1e2c473874911c2 0x220446d88df0186 0x2a425387e50036) (w 0x1a2200dc00b0002 0x14242698631068a 0x3d407d815710a2 0x7bc50e84230e02)) (q (w 0x6c000809d002e 0x148c04988d6802f 0x18f41fd82d707f2 0x236c13281ff0cba) (w 0x129c3f2848b0ff2 0x8430d8bfc8043 0x6dc04680330502 0x26640f78a1d0846))) (q (q (w 0x237c25387e5098e 0x2a404e88e10f16 0x2c000801b002e 0x402c8036802f) (w 0xa6414f8e068037 0x2e00b800b0036 0x13e200bcab3098d 0x108c123824f03fa)) (q (w 0x131c4cc80170502 0x227c1698001013a 0x2a44b5800b12ae 0x7fa006c001001a) (w 0x108c1278247011a 0x131c4cc80170502 0xb4c04e84a70fca 0x3447088df11b6)))) (q (q (q (w 0x3600580010152 0xcec049898300f1 0x1405280eb070e 0xdc0f787870092) (w 0xd94005c00b001a 0x3dc424400d8002 0xd8c009401782f6 0x1fe400b80db1896)) (q (w 0x36c42a40138916 0x24c02880131e06 0x28743808157036e 0x2a421180fb03de) (w 0x392009c001013a 0x28743a080f700c6 0x44200bc1ef0ede 0x1cb412784330a7e))) (q (q (w 0x47c6f689491272 0x24c028800912aa 0x122c3fc876f002e 0x40c24e8a0f0dba) (w 0x28740db8423020e 0x25ea00bc00103de 0x1b742d68017003e 0x108c081849d141e)) (q (w 0x28740db870102ae 0x4c04e800103de 0x4e0548001001a 0xfdc21784d90e19) (w 0x5e4a383d112aa 0xc8417d80690165 0x7422482830022 0x14400480170cae))))) (q (q (w 0xa7c01685cf0126 0x122c3f687350b5a 0x11c31184a70fca 0x283c00086dd036e) (w 0x41c08180f5093a 0x287438081570846 0x4c04e833703de 0x260548001001a)) (w 0x23646a481ab1d79 0x3dbc0ab88610102 0x238c04988d7019e 0x3605488e105d6)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589294),(1,16712081639),(2,1761313),(3,100058712514586),(4,873798390985973792),(5,1035934579138183283),(6,8855256873738308943886),(19,183),(27,12214255649),(28,18777373921610175765662462631118913550),(33,16174424110),(34,846826250805483333048840445974),(36,704545),(37,136355549864131),(38,1085490667579375649),(41,74961665939354409436602438),(43,8264952085324252717089),(45,8560329688380199059503),(47,12766200865029503762486),(48,896300930824261701660527640582),(50,8523359631341660733606),(66,66498447197157976588845200),(73,219),(74,98967590600871),(76,9150639022727563731031),(84,235),(90,1548445),(93,114),(100,16173678608),(109,16711393433),(112,227),(117,2039989),(121,1482905),(139,2028466291749516060052333485318150),(161,132506252320925),(166,1693455172837998696),(174,436899193446080526),(191,3154378778),(208,1841990940500246534),(230,136903627661494),(247,428),(249,8855491117547875336279),(250,48384350765078),(265,123157450194977),(271,1040455772025577518),(337,14497276099),(345,136903225057395),(349,12766687287315840819219),(394,1121520015293784209),(404,1013431425616593053),(409,1085491218274820249),(411,15705333875),(471,1121520016233611421),(510,63229099991127),(529,2147663886),(575,13355960685452451438683),(581,413),(583,85772108693537),(600,416),(612,58830046847058),(622,247614305093047990154204168202),(700,1597494),(702,68010010331576579214426246),(711,194621209362531),(713,136904701190259),(735,123155504037921),(763,981868291314892833),(820,1745010702),(853,58829979705429),(862,1117024664621424808),(951,3514703),(954,1080944184179867760),(963,3514711),(970,3514715),(1095,107212048482320),(1294,3514655),(1319,118211594469399),(1350,3416427),(1353,1711429987989159996),(1377,15101264077),(1497,123155772473377),(1644,1504261105521393678),(1702,157233317101590),(1785,1008905284121591904),(1787,544988887132012576),(1803,183623408468015),(1988,810740302104764449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576592 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x24c46b815d0191 0x17a008c17f013a 0x1e5400888d90126 0x274054800d03de) (w 0x2601380090002 0x2eca006c43d09b9 0x3e246f9401180ae 0x4406d85bf052e)) (q (w 0xff4435401181d6 0x2a4c4a0401390ea 0x4c0ad81870312 0x7bc50e81f31a9a) (w 0x4e024848b0ff2 0x17dc22f80451585 0xebc06d83150566 0x42c2c980110026))) (q (q (w 0x2a40f78787006e 0x24c00080090092 0xe1c2e7814c8023 0x1fb402983b10b86) (w 0x5e00286570916 0xe1c11b86bd00b5 0x26400980b5002e 0xdc08580930022)) (q (w 0xcdc00080090092 0x84c02640118152 0x25403240138542 0x14247829f01e6) (w 0x178c02d40058532 0xd1c17680850652 0xccc0a18387053e 0x4c1508005016a)))) (q (q (q (w 0x2400082990006 0x1c00040038022 0x24001800b02a6 0x3c000c0bb004e) (w 0x161cb80008007 0x2003c3930001 0x640004009802a 0x3e44480008017)) (q (w 0x12a008c90f0001 0x384000821f039a 0x13646fb4013800e 0x240c0e682a3124a) (w 0x110c17c80390092 0x15e4008800f0002 0x24c48387751216 0x240058001013a))) (q (q (w 0x15f426b40158006 0x1400080030016 0x3470b4017800e 0x24641fb8cd90d56) (w 0x1dbc0b181670152 0x240c08581ef0cd2 0x241c3ba82f9002e 0x240008011001e)) (q (w 0x542bc80030016 0x360008093013a 0x45c264849903e9 0x110421e83b909ba) (w 0x19a466c843702ce 0xaec3b7810b07ee 0x7bc3ca8787143a 0x163a008c011001e))))) (q (q (q (w 0x1840d087af07fa 0xaec00880970136 0x28743c38795151a 0x234c48181ef0962) (w 0x2a410f80131232 0x1dd40498907001a 0xc00780010b5a 0x2c00480e1000e)) (q (w 0x241c23f80ba801b 0x24642588a8d0126 0x3448a87750152 0xc004800b0002) (w 0x2e021888e8013 0x240c0248a4f0845 0x160008007000a 0x400480910015))) (q (w 0x27400240038006 0x261fe80ba800f 0x241c00080a91232 0x1e00080070126) (w 0xe00380030009 0xc0498009120d 0x80a91232 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h62 h79 h80 h88 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,Z926,Z1887,(R u125 Z2731 125)⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2102,Z3113⟩,⟨⟨Z522,Z4081,Z522,Z522⟩,(R (R Z1363 u31 31) u59 59),Z2255,Z3495⟩,⟨(R Z668 u79 79),(R u96 Z1540 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3718⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3905,(R u1 Z99 1),(R u1 Z99 1)⟩,Z964,(R u98 Z1944 98),(R Z2804 u126 126)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4006,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u96 (R u88 Z1228 88) 96),(R u98 Z2148 98),(R u62 Z3194 62)⟩,⟨⟨(R Z561 u79 79),Z4098,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1403,Z2276,Z3543⟩,⟨(R Z719 u80 80),(R u98 Z1732 98),(R u34 (R u18 Z2560 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R u39 Z2017 39),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4026,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨⟨Z600,Z4128,Z600,Z600⟩,(R u96 Z1437 96),(R u62 Z2337 62),Z3593⟩,⟨(R u15 Z781 15),Z1780,Z2636,Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3944,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1072,(R Z2061 u103 103),(R u62 Z2978 62)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,Z1311,Z2229,Z3434⟩,⟨⟨(R u15 Z630 15),Z4146,(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z1494 u95 95),(R Z2376 u126 126),Z3661⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2678,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u34 Z1910 34),Z2753⟩,⟨⟨(R u15 Z305 15),Z3990,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u88 Z1161 88),Z2112,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z530 15),Z4085,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1369,Z2259,Z3505⟩,⟨Z675,Z1659,Z2488,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3910,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u39 Z1959 39),(R (R Z2881 u24 24) u55 55)⟩,⟨⟨(R Z374 u24 24),Z4010,(R Z374 u24 24),(R Z374 u24 24)⟩,Z1239,(R u98 Z2157 98),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨Z569,Z4115,Z569,Z569⟩,(R Z1415 u32 32),(R (R Z2297 u47 47) u61 61),Z3566⟩,⟨(R Z723 u80 80),(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3764⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,Z1032,Z2027,Z2947⟩,⟨⟨(R u1 Z424 1),Z4030,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1282,Z2200,Z3328⟩,⟨⟨(R Z613 u80 80),Z4133,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1447,(R u62 Z2343 62),Z3601⟩,⟨Z788,(R Z1795 u103 103),(R Z2644 u123 123),Z3809⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3950,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),Z2067,Z3007⟩,⟨⟨Z472,Z4051,Z472,Z472⟩,(R u82 Z1323 82),Z2235,Z3452⟩,⟨⟨(R u15 Z634 15),Z4150,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1508,Z2435,Z3682⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2691,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,(R u34 Z1918 34),(R u62 Z2762 62)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3996,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u96 (R u88 Z1216 88) 96),(R u34 Z2119 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z542,Z4090,Z542,Z542⟩,(R (R Z1389 u95 95) u123 123),Z2266,Z3521⟩,⟨Z703,(R u34 (R u1 Z1669 1) 34),Z2513,Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3914,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 (R u82 Z997 82) 88),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u88 Z2904 88)⟩,⟨⟨(R u88 Z391 88),Z4014,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1251,(R u98 Z2163 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z574,Z4119,Z574,Z574⟩,Z1424,(R u125 Z2308 125),Z3577⟩,⟨(R u15 Z735 15),Z1746,Z2598,Z3784⟩⟩,⟨⟨⟨Z185,Z3934,Z185,Z185⟩,Z1043,Z2051,(R u125 Z2957 125)⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1287,(R Z2218 u111 111),Z3339⟩,⟨⟨(R Z617 u80 80),Z4137,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1464,Z2351,Z3632⟩,⟨Z830,(R u34 Z1802 34),Z2652,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3954,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 (R u82 Z1113 82) 88),Z2077,Z3071⟩,⟨⟨(R Z509 u66 66),Z4056,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1331 82),Z2241,Z3462⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,(R u62 Z1520 62),Z2453,Z3688⟩,⟨(R u82 Z909 82),Z1852,Z2700,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3899,(R u65 Z32 65),(R u65 Z32 65)⟩,Z960,(R u98 Z1936 98),Z2776⟩,⟨⟨(R u15 Z317 15),Z4000,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u96 (R u88 Z1223 88) 96),(R u34 Z2128 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z554,Z4094,Z554,Z554⟩,Z1394,Z2270,Z3538⟩,⟨Z714,(R u98 (R u65 Z1695 65) 98),Z2539,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 (R u82 Z1008 82) 88),Z2011,Z2922⟩,⟨⟨(R Z401 u80 80),Z4021,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1260,Z2174,(R u63 Z3272 63)⟩,⟨⟨Z593,Z4124,Z593,Z593⟩,Z1428,Z2331,Z3582⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u39 Z1764 39),(R (R Z2619 u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3938,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1051,Z2056,Z2969⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),Z2223,Z3397⟩,⟨⟨(R u15 Z621 15),Z4142,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1473 u31 31) u61 61),Z2362,Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,Z2664,Z3829⟩⟩,⟨⟨⟨Z275,Z3958,Z275,Z275⟩,Z1129,Z2088,(R Z3093 u59 59)⟩,⟨⟨(R u15 Z517 15),Z4060,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1341,Z2250,Z3467⟩,⟨⟨Z664,Z4162,Z664,Z664⟩,(R u96 Z1529 96),(R Z2460 u47 47),Z3704⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1867 39),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,Z934,Z1888,Z2733⟩,⟨⟨Z293,Z3984,Z293,Z293⟩,(R (R Z1155 u31 31) u55 55),Z2103,Z3117⟩,⟨⟨(R u15 Z524 15),Z4082,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1364 u31 31) u59 59),Z2256,Z3496⟩,⟨(R Z670 u79 79),(R Z1551 u126 126),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,(R u98 Z1948 98),Z2859⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4007,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u88 Z1231 88),(R u98 Z2151 98),(R u62 Z3197 62)⟩,⟨⟨(R Z563 u79 79),Z4099,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1404,Z2283,Z3559⟩,⟨(R Z720 u80 80),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3761⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,Z1023,(R u39 Z2019 39),(R u125 Z2943 125)⟩,⟨⟨(R u1 Z420 1),Z4027,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,(R (R Z2195 u47 47) u59 59),Z3323⟩,⟨⟨Z601,Z4129,Z601,Z601⟩,(R u96 Z1438 96),Z2338,Z3594⟩,⟨(R u15 Z782 15),Z1781,(R (R Z2641 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3945,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1074,(R Z2062 u103 103),Z2989⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,(R u82 Z1316 82),Z2230,Z3445⟩,⟨⟨(R u15 Z631 15),Z4147,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1500,(R Z2378 u126 126),Z3665⟩,⟨(R u18 Z890 18),(R u98 Z1836 98),Z2679,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u34 Z1911 34),(R u62 Z2755 62)⟩,⟨⟨Z306,Z3991,Z306,Z306⟩,(R (R Z1181 u95 95) u119 119),Z2114,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z531 15),Z4086,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1375,Z2261,Z3506⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),Z2499,Z3726⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3911,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z973 18),(R u39 Z1962 39),(R (R Z2883 u24 24) u55 55)⟩,⟨⟨(R Z378 u24 24),Z4011,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1242,(R u98 Z2158 98),(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z571,Z4116,Z571,Z571⟩,(R Z1420 u32 32),(R (R Z2299 u47 47) u61 61),Z3572⟩,⟨(R u15 Z725 15),(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨Z175,Z3931,Z175,Z175⟩,Z1037,Z2028,Z2948⟩,⟨⟨(R u1 Z426 1),Z4031,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1283,Z2205,Z3333⟩,⟨⟨(R Z614 u80 80),Z4134,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1452,(R u62 Z2345 62),Z3604⟩,⟨Z790,Z1799,(R (R Z2645 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3951,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),Z2068,(R Z3012 u126 126)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,(R u82 Z1325 82),Z2236,Z3456⟩,⟨⟨Z643,Z4153,Z643,Z643⟩,(R u62 Z1509 62),Z2446,Z3683⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z2696,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3895,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u34 Z1922 34),(R u62 Z2767 62)⟩,⟨⟨(R u39 Z310 39),Z3997,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u96 (R u88 Z1217 88) 96),(R u34 Z2122 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R (R Z1390 u95 95) u123 123),Z2267,Z3524⟩,⟨Z704,(R u98 (R u65 Z1689 65) 98),Z2525,Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3915,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z392,Z4017,Z392,Z392⟩,Z1254,Z2166,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,(R u96 Z1425 96),(R Z2324 u111 111),Z3578⟩,⟨(R (R u15 Z746 15) u47 47),(R u39 Z1751 39),Z2604,Z3786⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3935,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1044,Z2052,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨⟨Z618,Z4138,Z618,Z618⟩,(R (R Z1469 u31 31) u61 61),Z2356,Z3633⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2653,Z3826⟩⟩,⟨⟨⟨Z244,Z3955,Z244,Z244⟩,(R u88 (R u82 Z1114 82) 88),Z2080,Z3085⟩,⟨⟨(R Z510 u66 66),Z4057,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1332 82),Z2242,Z3463⟩,⟨⟨Z653,Z4158,Z653,Z653⟩,(R Z1521 u32 32),(R Z2456 u47 47),Z3697⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),Z2706,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3900,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z961,(R u98 Z1937 98),Z2782⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4002,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u88 Z1224 88),(R u34 Z2137 34),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,Z1397,Z2271,Z3539⟩,⟨Z715,(R u34 (R Z1729 u2 2) 34),Z2541,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3921,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u82 Z1009 82) 88),(R u39 Z2013 39),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4023,Z406,Z406⟩,Z1262,Z2179,Z3317⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,(R u96 Z1432 96),(R u62 Z2332 62),Z3585⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1765 39),(R (R Z2620 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3941,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,Z2057,(R u62 Z2971 62)⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),Z2224,Z3399⟩,⟨⟨(R u15 Z622 15),Z4143,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u125 Z1480 125),Z2364,Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2665,Z3830⟩⟩,⟨⟨⟨Z281,Z3959,Z281,Z281⟩,Z1141,Z2089,(R Z3094 u59 59)⟩,⟨⟨(R u15 Z518 15),Z4061,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1344,Z2252,Z3488⟩,⟨⟨(R Z665 u79 79),Z4163,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1532,Z2461,Z3706⟩,⟨Z917,(R u39 Z1868 39),(R (R Z2722 u55 55) u61 61),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,Z935,Z1905,(R u125 Z2744 125)⟩,⟨⟨(R Z296 u66 66),Z3985,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1156 88),Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z525 15),Z4083,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1366 u31 31) u59 59),Z2257,Z3500⟩,⟨Z671,(R u96 (R u88 Z1643 88) 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,(R u98 Z1949 98),Z2871⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4008,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1235,(R u98 Z2152 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R Z564 u79 79),Z4100,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1410,Z2285,Z3560⟩,⟨(R Z721 u80 80),(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3762⟩⟩,⟨⟨⟨Z146,Z3927,Z146,Z146⟩,Z1025,(R u39 Z2020 39),(R u125 Z2944 125)⟩,⟨⟨(R u1 Z421 1),Z4028,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R (R Z2196 u47 47) u59 59),Z3325⟩,⟨⟨Z607,Z4130,Z607,Z607⟩,(R u96 Z1439 96),(R u62 Z2339 62),Z3595⟩,⟨(R u15 Z784 15),Z1792,(R (R Z2642 u119 119) u123 123),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3947,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,Z2064,Z2994⟩,⟨⟨Z460,Z4047,Z460,Z460⟩,(R u82 Z1319 82),Z2231,Z3449⟩,⟨⟨(R u15 Z632 15),Z4148,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1506,(R Z2379 u126 126),Z3670⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z2682,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u34 Z1916 34),Z2757⟩,⟨⟨(R u39 Z307 39),Z3992,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u96 (R u88 Z1210 88) 96),Z2115,(R Z3123 u128 128)⟩,⟨⟨Z536,Z4088,Z536,Z536⟩,Z1381,Z2262,Z3517⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),Z2511,Z3733⟩⟩,⟨⟨⟨Z113,Z3912,Z113,Z113⟩,(R u18 Z974 18),(R u39 Z1965 39),(R (R Z2884 u24 24) u55 55)⟩,⟨⟨(R u88 Z382 88),Z4012,(R u88 Z382 88),(R u88 Z382 88)⟩,Z1247,(R u98 Z2160 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z572,Z4117,Z572,Z572⟩,(R u96 Z1421 96),(R (R Z2300 u47 47) u61 61),Z3574⟩,⟨(R u15 Z726 15),(R u98 Z1742 98),Z2594,Z3773⟩⟩,⟨⟨⟨Z176,Z3932,Z176,Z176⟩,Z1038,Z2030,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1285,Z2211,Z3335⟩,⟨⟨Z615,Z4135,Z615,Z615⟩,Z1453,(R u62 Z2348 62),Z3613⟩,⟨Z792,(R u34 Z1800 34),(R (R Z2646 u119 119) u123 123),Z3814⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3952,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 (R u82 Z1103 82) 88),Z2070,(R Z3016 u126 126)⟩,⟨⟨Z497,Z4054,Z497,Z497⟩,(R u82 Z1328 82),Z2239,Z3458⟩,⟨⟨Z650,Z4154,Z650,Z650⟩,(R u62 Z1510 62),Z2448,Z3684⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2697,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3896,(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u34 Z1924 34),(R u62 Z2768 62)⟩,⟨⟨(R u15 Z314 15),Z3998,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u88 Z1218 88),(R u34 Z2125 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z547,Z4092,Z547,Z547⟩,(R (R Z1392 u95 95) u123 123),Z2268,Z3525⟩,⟨Z706,(R u98 (R u65 Z1692 65) 98),Z2537,Z3739⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3916,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2912⟩,⟨⟨(R u88 Z395 88),Z4018,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1256,Z2170,(R u63 Z3269 63)⟩,⟨⟨Z588,Z4121,Z588,Z588⟩,(R u96 Z1426 96),Z2329,Z3579⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z1752 39),(R (R Z2615 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3936,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1046,Z2054,Z2965⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3349⟩,⟨⟨(R u15 Z619 15),Z4139,(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R Z1470 u31 31) u61 61),Z2357,Z3635⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2655,Z3827⟩⟩,⟨⟨⟨Z249,Z3956,Z249,Z249⟩,(R u88 (R u82 Z1115 82) 88),Z2083,Z3086⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,(R u82 Z1334 82),Z2243,Z3464⟩,⟨⟨Z654,Z4159,Z654,Z654⟩,(R u96 Z1527 96),(R Z2458 u47 47),Z3699⟩,⟨(R u82 Z912 82),(R u39 Z1855 39),Z2707,Z3866⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,Z962,(R u98 Z1938 98),Z2783⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4003,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u96 (R u88 Z1225 88) 96),Z2140,(R u62 Z3188 62)⟩,⟨⟨(R Z559 u79 79),Z4096,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1398,Z2273,Z3540⟩,⟨Z716,(R u98 Z1730 98),(R u34 (R u18 Z2551 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R u39 Z2014 39),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1264,Z2185,Z3318⟩,⟨⟨Z595,Z4126,Z595,Z595⟩,(R u96 Z1433 96),Z2333,Z3589⟩,⟨(R u15 Z778 15),Z1766,Z2624,Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3942,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R Z2059 u103 103),(R u62 Z2972 62)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),Z2226,Z3424⟩,⟨⟨Z625,Z4144,Z625,Z625⟩,(R u125 Z1482 125),Z2368,Z3644⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2670,Z3831⟩⟩,⟨⟨⟨Z282,Z3981,Z282,Z282⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2091,(R Z3096 u59 59)⟩,⟨⟨(R u15 Z519 15),Z4062,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1349,Z2253,Z3489⟩,⟨⟨(R Z666 u79 79),Z4165,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1534,Z2472,Z3707⟩,⟨Z922,Z1872,(R (R Z2724 u55 55) u61 61),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3881,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u34 Z1906 34),(R Z2749 u119 119)⟩,⟨⟨Z300,Z3986,Z300,Z300⟩,(R u88 Z1158 88),Z2111,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z529 15),Z4084,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1367 u31 31) u59 59),Z2258,Z3503⟩,⟨Z674,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2487 u80 80) u128 128),Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3909,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z1955,(R Z2880 u55 55)⟩,⟨⟨Z353,Z4009,Z353,Z353⟩,Z1236,(R u98 Z2154 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,Z1414,Z2294,Z3561⟩,⟨Z722,(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3763⟩⟩,⟨⟨⟨Z159,Z3929,Z159,Z159⟩,Z1027,(R u39 Z2021 39),(R u125 Z2945 125)⟩,⟨⟨(R u1 Z423 1),Z4029,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2198,Z3327⟩,⟨⟨(R Z612 u80 80),Z4131,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1444,(R u62 Z2341 62),Z3596⟩,⟨(R u15 Z786 15),(R Z1794 u103 103),(R Z2643 u119 119),Z3806⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3948,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2065,Z2995⟩,⟨⟨Z471,Z4048,Z471,Z471⟩,(R u82 Z1322 82),Z2233,Z3451⟩,⟨⟨(R u15 Z633 15),Z4149,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u62 Z1507 62),(R Z2380 u126 126),Z3680⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z2690,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,(R u34 Z1917 34),(R u62 Z2761 62)⟩,⟨⟨(R u15 Z308 15),Z3995,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 (R u88 Z1213 88) 96),Z2117,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z541,Z4089,Z541,Z541⟩,(R Z1388 u95 95),Z2265,Z3519⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),Z2512,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3913,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),(R u39 Z1971 39),(R u88 Z2898 88)⟩,⟨⟨(R u88 Z385 88),Z4013,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1248,(R u98 Z2161 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z573,Z4118,Z573,Z573⟩,Z1423,(R (R Z2302 u47 47) u61 61),Z3575⟩,⟨(R u15 Z729 15),(R u98 (R Z1745 u66 66) 98),Z2597,Z3774⟩⟩,⟨⟨⟨Z184,Z3933,Z184,Z184⟩,Z1039,Z2031,(R u125 Z2956 125)⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1286,(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨⟨(R Z616 u80 80),Z4136,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1455,(R u62 Z2349 62),Z3620⟩,⟨Z795,(R u34 Z1801 34),Z2647,Z3816⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3953,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),Z2076,(R Z3017 u126 126)⟩,⟨⟨Z498,Z4055,Z498,Z498⟩,(R u82 Z1329 82),Z2240,Z3460⟩,⟨⟨Z651,Z4155,Z651,Z651⟩,(R u62 Z1519 62),Z2450,Z3686⟩,⟨(R u82 Z907 82),Z1850,Z2699,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R u98 Z1932 98),(R u62 Z2773 62)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3999,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u96 (R u88 Z1222 88) 96),(R u34 Z2126 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,(R (R Z1393 u95 95) u123 123),Z2269,Z3536⟩,⟨Z707,(R u98 (R u65 Z1694 65) 98),Z2538,Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3918,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 (R u82 Z1007 82) 88),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2920⟩,⟨⟨(R u88 Z398 88),Z4020,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1259,Z2172,(R u63 Z3270 63)⟩,⟨⟨Z590,Z4122,Z590,Z590⟩,(R u96 Z1427 96),Z2330,Z3581⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u39 Z1763 39),(R (R Z2616 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,Z1048,Z2055,(R u62 Z2966 62)⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3392⟩,⟨⟨(R u15 Z620 15),Z4141,(R u15 Z620 15),(R u15 Z620 15)⟩,(R (R Z1471 u31 31) u61 61),Z2359,Z3637⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2656,Z3828⟩⟩,⟨⟨⟨Z261,Z3957,Z261,Z261⟩,(R u82 Z1119 82),Z2086,(R Z3092 u59 59)⟩,⟨⟨(R u15 Z513 15),Z4059,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1337,Z2247,Z3465⟩,⟨⟨Z663,Z4160,Z663,Z663⟩,(R u96 Z1528 96),(R Z2459 u47 47),Z3703⟩,⟨(R u82 Z914 82),(R u39 Z1866 39),Z2710,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,Z963,(R u98 Z1942 98),(R Z2801 u126 126)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4005,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u96 (R u88 Z1226 88) 96),(R u98 Z2145 98),(R u62 Z3190 62)⟩,⟨⟨(R Z560 u79 79),Z4097,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1402,Z2275,Z3542⟩,⟨(R Z718 u80 80),(R u98 Z1731 98),(R u34 (R u18 Z2557 18) 34),Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R u39 Z2016 39),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z414 1),Z4025,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1265,(R (R Z2191 u47 47) u59 59),Z3319⟩,⟨⟨Z599,Z4127,Z599,Z599⟩,Z1436,(R u62 Z2335 62),Z3591⟩,⟨(R u15 Z779 15),Z1770,Z2630,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3943,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1071,(R Z2060 u103 103),(R u62 Z2977 62)⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1308 18),Z2228,Z3432⟩,⟨⟨Z628,Z4145,Z628,Z628⟩,(R u125 Z1493 125),Z2370,Z3654⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2673,Z3832⟩⟩,⟨⟨⟨Z287,Z3982,Z287,Z287⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2093,Z3111⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,Z1355,Z2254,Z3491⟩,⟨(R Z667 u79 79),(R u96 Z1538 96),(R (R Z2482 u111 111) u128 128),Z3716⟩,⟨Z924,Z1877,(R (R Z2726 u55 55) u61 61),Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
